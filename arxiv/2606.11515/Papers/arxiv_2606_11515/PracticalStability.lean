module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11515.Defs
public import Papers.arxiv_2606_11515.FermiDiracEpiCVaR
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Practical Algorithm Stability, Proximal Stationarity, Stochastic Estimators, and Model Convexity

This module formalizes the practical algorithm analysis and convex optimization models of
Will Asness, Brendan Keith, Boyan Lazarov, Anton Malandii, and Stan Uryasev, *"Exponential
Adaptive Smoothing and Importance Sampling for Optimization of the Conditional Value-at-Risk"*
(`arXiv:2606.11515`), using standard Lean axioms only:

- **Projected-gradient stability under change of measure** (`prop:PG_stability_change_measure`,
  `eq:esssup_grad_bound`, `eq:PG_stability`): equivalence of essential supremum and pointwise
  uniform bounds under `probMeasureOfVec`, Bregman stability of `projectedGradientMap` via
  nonexpansiveness of `Optimization.metricProj` and `generalized_pinsker_chain`;
- **Euclidean ($\ell_2$) stability** (`rem:PG_stability_l2`): Cauchy–Schwarz inequality
  $\|v\|_1 \le \sqrt{n}\,\|v\|_2$ and dimension-dependent $\ell_2$ perturbation bound for
  `projectedGradientMap`;
- **Modified Solodov–Svaiter surrogate bound**: propagation of the simultaneous Bregman and
  projected-gradient stopping tests to the auxiliary problem residual;
- **Proximal stationarity** (`rem:prox_stationarity`): equivalence of `proxStationarityMap = 0`
  with normal-cone inclusion, indicator subdifferential inclusion, and
  `Optimization.criticality_tfae`, identification with `projectedGradientMap`, and optimality
  characterizations for convex expected losses;
- **Stochastic mini-batch and importance-weighted estimators**: definitions of
  `miniBatchGradEstimator`, `importanceGradEstimator`, `stochProjectedGradientMap`, and
  `importanceStochProjectedGradientMap`, and exact unbiasedness under i.i.d. product measures
  `Measure.pi (fun _ ↦ probMeasureOfVec q)`;
- **Convexity of CVaR models** (`eq:cvar_svm_primal`, `eq:min_cvar_port_primal`): general
  convexity of `cvarPrimal` under convex scenario losses, convexity of the regularized CVaR-SVM
  objective `cvarSVMObj`, and convexity of the minimum-CVaR portfolio objective
  `minCVaRPortfolioObj` on the probability simplex `portfolioSimplex`.
-/

public section

namespace Papers.arxiv_2606_11515

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Essential Supremum and Projected-Gradient Stability Under Change of Measure -/

private lemma nonempty_fin_of_sum_eq_one {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) :
    Nonempty (Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp [Finset.univ_eq_empty] at hw

private lemma nonneg_of_forall_norm_le {n d : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    {G : ℝ} (hn : Nonempty (Fin n)) (hG : ∀ i, ‖v i‖ ≤ G) : 0 ≤ G := by
  obtain ⟨i₀⟩ := hn
  exact (norm_nonneg (v i₀)).trans (hG i₀)

/-- For a strictly positive discrete probability vector `p`, the essential supremum of `f` under
`probMeasureOfVec (WithLp.toLp 2 p)` is at most `G` if and only if `f i ≤ G` for every `i`. -/
theorem essSup_probMeasureOfVec_le_iff {n : ℕ} {p : Fin n → ℝ}
    (hp : IsPositiveProbVec p) (f : Fin n → ℝ) (G : ℝ) :
    essSup f (probMeasureOfVec (WithLp.toLp 2 p)) ≤ G ↔ ∀ i, f i ≤ G := by
  have hp' := isPositiveProbVec_iff.mp hp
  have : Nonempty (Fin n) := nonempty_fin_of_sum_eq_one hp'.2
  have hpos : ∀ i : Fin n, probMeasureOfVec (WithLp.toLp 2 p) {i} ≠ 0 := fun i ↦ by
    rw [probMeasureOfVec_singleton]
    exact (ENNReal.ofReal_pos.mpr (hp'.1 i)).ne'
  have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  rw [essSup_eq_ciSup hpos hbdd, ciSup_le_iff hbdd]

/-- Nonexpansiveness bound on the difference of two projected-gradient maps at different weight
vectors `q` and `qTilde`. -/
theorem norm_projectedGradientMap_sub_le {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q qTilde : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖projectedGradientMap X_set gradF q β x - projectedGradientMap X_set gradF qTilde β x‖ ≤
      ‖∑ i : Fin n, (q i - qTilde i) • gradF x i‖ := by
  set gq := ∑ i : Fin n, q i • gradF x i
  set gqT := ∑ i : Fin n, qTilde i • gradF x i
  have hsub : projectedGradientMap X_set gradF q β x -
      projectedGradientMap X_set gradF qTilde β x =
      β⁻¹ • (Optimization.metricProj X_set (x - β • gqT) -
        Optimization.metricProj X_set (x - β • gq)) := by
    rw [projectedGradientMap_def, projectedGradientMap_def, ← smul_sub]
    congr 1
    abel
  have hlip : ‖Optimization.metricProj X_set (x - β • gqT) -
      Optimization.metricProj X_set (x - β • gq)‖ ≤
      ‖(x - β • gqT) - (x - β • gq)‖ := by
    simpa [dist_eq_norm] using
      (Optimization.lipschitzWith_one_metricProj X_set).dist_le_mul (x - β • gqT) (x - β • gq)
  have hdiff : (x - β • gqT) - (x - β • gq) = β • (gq - gqT) := by
    rw [smul_sub]
    abel
  have hsum : gq - gqT = ∑ i : Fin n, (q i - qTilde i) • gradF x i := by
    simp only [gq, gqT, ← Finset.sum_sub_distrib, sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
  calc β⁻¹ * ‖Optimization.metricProj X_set (x - β • gqT) -
          Optimization.metricProj X_set (x - β • gq)‖
      ≤ β⁻¹ * ‖(x - β • gqT) - (x - β • gq)‖ :=
        mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hβ).le
    _ = β⁻¹ * (β * ‖gq - gqT‖) := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    _ = ‖∑ i : Fin n, (q i - qTilde i) • gradF x i‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, hsum]

/-- Bounding the weighted gradient difference by the uniform scenario-gradient bound times the
$\ell_1$ distance between weights. -/
theorem norm_sum_sub_smul_le_mul_l1Norm {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q qTilde : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) {G_X : ℝ}
    (hG : ∀ i, ‖gradF x i‖ ≤ G_X) :
    ‖∑ i : Fin n, (q i - qTilde i) • gradF x i‖ ≤ G_X * l1Norm (q - qTilde) := by
  calc ‖∑ i : Fin n, (q i - qTilde i) • gradF x i‖
      ≤ ∑ i : Fin n, ‖(q i - qTilde i) • gradF x i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |q i - qTilde i| * ‖gradF x i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, |q i - qTilde i| * G_X :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hG i) (abs_nonneg _)
    _ = G_X * l1Norm (q - qTilde) := by
        rw [l1Norm_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply, mul_comm]

/-- Square-root form of Generalized Pinsker's inequality:
$\|q - \tilde{q}\|_1 \le \sqrt{2 D_\psi(q, \tilde{q})}$ for $q \in \mathcal{Q}$ and
$\tilde{q} \in \mathrm{int}\,\mathcal{Q}$. -/
theorem l1Norm_le_sqrt_two_mul_fermiDiracDiv {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q qTilde : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ cvarEnvelope p α) (hqTilde : qTilde ∈ cvarEnvelopeInt p α) :
    l1Norm (q - qTilde) ≤ Real.sqrt (2 * fermiDiracDiv p α q qTilde) := by
  have hchain := generalized_pinsker_chain hq hqTilde
  exact Real.le_sqrt_of_sq_le (by linarith [hchain.1, hchain.2])

/-- Stability of the projected-gradient mapping under a change of probability measure in the CVaR
risk envelope, stated with a pointwise uniform scenario-gradient bound. -/
theorem projectedGradientMap_stability_bregman_of_forall {n d : ℕ}
    {p : Fin n → ℝ} {α β G_X : ℝ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {q qTilde : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hq : q ∈ cvarEnvelope p α) (hqTilde : qTilde ∈ cvarEnvelopeInt p α)
    (hG : ∀ i, ‖gradF x i‖ ≤ G_X) :
    ‖projectedGradientMap X_set gradF q β x‖ ≤
      ‖projectedGradientMap X_set gradF qTilde β x‖ +
        G_X * Real.sqrt (2 * fermiDiracDiv p α q qTilde) := by
  have hG0 : 0 ≤ G_X :=
    nonneg_of_forall_norm_le (nonempty_fin_of_sum_eq_one (mem_cvarEnvelope_iff.mp hq).2) hG
  have htri : ‖projectedGradientMap X_set gradF q β x‖ ≤
      ‖projectedGradientMap X_set gradF qTilde β x‖ +
        ‖projectedGradientMap X_set gradF q β x -
          projectedGradientMap X_set gradF qTilde β x‖ := by
    have hsplit : projectedGradientMap X_set gradF q β x =
        projectedGradientMap X_set gradF qTilde β x +
          (projectedGradientMap X_set gradF q β x -
            projectedGradientMap X_set gradF qTilde β x) := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_le _ _
  have hdiff := (norm_projectedGradientMap_sub_le X_set gradF q qTilde hβ x).trans
    (norm_sum_sub_smul_le_mul_l1Norm gradF q qTilde x hG)
  have hpinsker := mul_le_mul_of_nonneg_left
    (l1Norm_le_sqrt_two_mul_fermiDiracDiv hq hqTilde) hG0
  linarith

/-- Stability of the projected-gradient mapping under a change of probability measure in the CVaR
risk envelope, stated with an essential-supremum bound on the scenario gradients under
`probMeasureOfVec (WithLp.toLp 2 p)`. -/
theorem projectedGradientMap_stability_bregman {n d : ℕ}
    {p : Fin n → ℝ} {α β G_X : ℝ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {q qTilde : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin d)}
    (hp : IsPositiveProbVec p) (hβ : 0 < β)
    (hq : q ∈ cvarEnvelope p α) (hqTilde : qTilde ∈ cvarEnvelopeInt p α)
    (hG : essSup (fun i ↦ ‖gradF x i‖) (probMeasureOfVec (WithLp.toLp 2 p)) ≤ G_X) :
    ‖projectedGradientMap X_set gradF q β x‖ ≤
      ‖projectedGradientMap X_set gradF qTilde β x‖ +
        G_X * Real.sqrt (2 * fermiDiracDiv p α q qTilde) :=
  projectedGradientMap_stability_bregman_of_forall X_set hβ hq hqTilde
    ((essSup_probMeasureOfVec_le_iff hp _ G_X).mp hG)

/-! ### Dimension-Dependent $\ell_2$ Stability Bound -/

/-- Cauchy–Schwarz inequality relating the $\ell_1$ norm and the Euclidean norm on $\mathbb{R}^n$:
$\|v\|_1 \le \sqrt{n}\,\|v\|_2$. -/
theorem l1Norm_le_sqrt_mul_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1Norm v ≤ Real.sqrt n * ‖v‖ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |v i|)
  have hinner : l1Norm v = ⟪u, w⟫_ℝ := by
    rw [l1Norm_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, w]
  have hu : ‖u‖ = Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    simp [u]
  have hw : ‖w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w]
  calc l1Norm v = ⟪u, w⟫_ℝ := hinner
    _ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
    _ = Real.sqrt n * ‖v‖ := by rw [hu, hw]

/-- Euclidean ($\ell_2$) stability of the projected-gradient mapping under a pointwise uniform
scenario-gradient bound. -/
theorem projectedGradientMap_stability_l2_of_forall {n d : ℕ}
    {β G_X : ℝ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {q qTilde : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hG : ∀ i, ‖gradF x i‖ ≤ G_X) :
    ‖projectedGradientMap X_set gradF q β x‖ ≤
      ‖projectedGradientMap X_set gradF qTilde β x‖ +
        G_X * Real.sqrt n * ‖q - qTilde‖ := by
  have htri : ‖projectedGradientMap X_set gradF q β x‖ ≤
      ‖projectedGradientMap X_set gradF qTilde β x‖ +
        ‖projectedGradientMap X_set gradF q β x -
          projectedGradientMap X_set gradF qTilde β x‖ := by
    have hsplit : projectedGradientMap X_set gradF q β x =
        projectedGradientMap X_set gradF qTilde β x +
          (projectedGradientMap X_set gradF q β x -
            projectedGradientMap X_set gradF qTilde β x) := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_le _ _
  have hdiff := (norm_projectedGradientMap_sub_le X_set gradF q qTilde hβ x).trans
    (norm_sum_sub_smul_le_mul_l1Norm gradF q qTilde x hG)
  have hl2 : G_X * l1Norm (q - qTilde) ≤ G_X * Real.sqrt n * ‖q - qTilde‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [l1Norm_apply]
    · have hG0 : 0 ≤ G_X := nonneg_of_forall_norm_le ⟨⟨0, hn⟩⟩ hG
      calc G_X * l1Norm (q - qTilde)
          ≤ G_X * (Real.sqrt n * ‖q - qTilde‖) :=
            mul_le_mul_of_nonneg_left (l1Norm_le_sqrt_mul_norm (q - qTilde)) hG0
        _ = G_X * Real.sqrt n * ‖q - qTilde‖ := (mul_assoc _ _ _).symm
  linarith

/-- Euclidean ($\ell_2$) stability of the projected-gradient mapping under an essential-supremum
scenario-gradient bound. -/
theorem projectedGradientMap_stability_l2 {n d : ℕ}
    {p : Fin n → ℝ} {β G_X : ℝ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {q qTilde : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin d)}
    (hp : IsPositiveProbVec p) (hβ : 0 < β)
    (hG : essSup (fun i ↦ ‖gradF x i‖) (probMeasureOfVec (WithLp.toLp 2 p)) ≤ G_X) :
    ‖projectedGradientMap X_set gradF q β x‖ ≤
      ‖projectedGradientMap X_set gradF qTilde β x‖ +
        G_X * Real.sqrt n * ‖q - qTilde‖ :=
  projectedGradientMap_stability_l2_of_forall X_set hβ
    ((essSup_probMeasureOfVec_le_iff hp _ G_X).mp hG)

/-! ### Modified Solodov–Svaiter Surrogate Bound -/

/-- Propagation of the simultaneous modified Solodov–Svaiter Bregman condition and refined
projected-gradient stationarity test to the auxiliary problem residual at `(x2, q1)`, under a
pointwise scenario-gradient bound. -/
theorem solodovSvaiter_surrogate_projectedGradient_le_of_forall {n d : ℕ}
    {p : Fin n → ℝ} {α β ρ G_X : ℝ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))}
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {q1 q2 qk : EuclideanSpace ℝ (Fin n)} {x2 : EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hq1 : q1 ∈ cvarEnvelope p α) (hq2 : q2 ∈ cvarEnvelopeInt p α)
    (hqk : qk ∈ cvarEnvelopeInt p α)
    (hG : ∀ i, ‖gradF x2 i‖ ≤ G_X)
    (hSS : fermiDiracDiv p α q1 q2 ≤ ρ ^ 2 * fermiDiracDiv p α q1 qk)
    (hgrad : ‖projectedGradientMap X_set gradF q2 β x2‖ ≤
      G_X * ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk)) :
    ‖projectedGradientMap X_set gradF q1 β x2‖ ≤
      2 * G_X * ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk) := by
  have hG0 : 0 ≤ G_X :=
    nonneg_of_forall_norm_le (nonempty_fin_of_sum_eq_one (mem_cvarEnvelope_iff.mp hq1).2) hG
  have hD_nn : 0 ≤ fermiDiracDiv p α q1 qk :=
    fermiDiracDiv_nonneg (cvarEnvelope_subset_cvarBox p α hq1)
      (cvarEnvelopeInt_subset_interior_cvarBox p α hqk)
  have hstab := projectedGradientMap_stability_bregman_of_forall X_set hβ hq1 hq2 hG
  have hsqrt : Real.sqrt (2 * fermiDiracDiv p α q1 q2) ≤
      ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk) := by
    calc Real.sqrt (2 * fermiDiracDiv p α q1 q2)
        ≤ Real.sqrt ((2 * fermiDiracDiv p α q1 qk) * ρ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 * fermiDiracDiv p α q1 qk) * Real.sqrt (ρ ^ 2) :=
          Real.sqrt_mul (by linarith) _
      _ = ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk) := by rw [Real.sqrt_sq hρ, mul_comm]
  have hmul : G_X * Real.sqrt (2 * fermiDiracDiv p α q1 q2) ≤
      G_X * ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk) := by
    calc G_X * Real.sqrt (2 * fermiDiracDiv p α q1 q2)
        ≤ G_X * (ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk)) :=
          mul_le_mul_of_nonneg_left hsqrt hG0
      _ = G_X * ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk) := (mul_assoc _ _ _).symm
  linarith

/-- Propagation of the simultaneous modified Solodov–Svaiter Bregman condition and refined
projected-gradient stationarity test to the auxiliary problem residual at `(x2, q1)`, under an
essential-supremum scenario-gradient bound. -/
theorem solodovSvaiter_surrogate_projectedGradient_le {n d : ℕ}
    {p : Fin n → ℝ} {α β ρ G_X : ℝ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))}
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {q1 q2 qk : EuclideanSpace ℝ (Fin n)} {x2 : EuclideanSpace ℝ (Fin d)}
    (hp : IsPositiveProbVec p) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hq1 : q1 ∈ cvarEnvelope p α) (hq2 : q2 ∈ cvarEnvelopeInt p α)
    (hqk : qk ∈ cvarEnvelopeInt p α)
    (hG : essSup (fun i ↦ ‖gradF x2 i‖) (probMeasureOfVec (WithLp.toLp 2 p)) ≤ G_X)
    (hSS : fermiDiracDiv p α q1 q2 ≤ ρ ^ 2 * fermiDiracDiv p α q1 qk)
    (hgrad : ‖projectedGradientMap X_set gradF q2 β x2‖ ≤
      G_X * ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk)) :
    ‖projectedGradientMap X_set gradF q1 β x2‖ ≤
      2 * G_X * ρ * Real.sqrt (2 * fermiDiracDiv p α q1 qk) :=
  solodovSvaiter_surrogate_projectedGradient_le_of_forall hβ hρ hq1 hq2 hqk
    ((essSup_probMeasureOfVec_le_iff hp _ G_X).mp hG) hSS hgrad

/-! ### Proximal Stationarity Mapping and Convex Optimality -/

/-- When the direction is the expected gradient `∑ i, q i • gradF x i`, the proximal stationarity
mapping coincides with the projected-gradient mapping. -/
theorem proxStationarityMap_eq_projectedGradientMap {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    proxStationarityMap X_set (∑ i : Fin n, q i • gradF x i) β x =
      projectedGradientMap X_set gradF q β x := by
  rw [proxStationarityMap_def, projectedGradientMap_def]

/-- Five-way stationarity equivalence for the proximal stationarity mapping `proxStationarityMap`
on a closed convex feasible set, linking directly to `Optimization.criticality_tfae` and
`Optimization.erealSubdifferential_erealIndicator_eq_normalCone`. -/
theorem proxStationarityMap_zero_tfae {d : ℕ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X_set) (hconv : Convex ℝ X_set)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_set)
    (v : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    List.TFAE
      [ proxStationarityMap X_set v β x = 0,
        ∀ y ∈ X_set, 0 ≤ ⟪v, y - x⟫_ℝ,
        -v ∈ Optimization.normalCone X_set x,
        -v ∈ Optimization.erealSubdifferential (Optimization.erealIndicator X_set) x,
        Optimization.projectedGradient X_set v x = 0 ] := by
  have hcrit_β := Optimization.criticality_tfae hclosed hconv hx (β • v)
  have hcrit_1 := Optimization.criticality_tfae hclosed hconv hx v
  tfae_have 1 ↔ 3 := by
    have hfix : proxStationarityMap X_set v β x = 0 ↔
        Optimization.metricProj X_set (x - β • v) = x := by
      rw [proxStationarityMap_def, smul_eq_zero]
      constructor
      · intro h
        have hsub : x - Optimization.metricProj X_set (x - β • v) = 0 :=
          h.resolve_left (inv_pos.mpr hβ).ne'
        exact (sub_eq_zero.mp hsub).symm
      · intro h
        exact Or.inr (by rw [h, sub_self])
    have h13 := hcrit_β.out 1 3
    rw [hfix, h13]
    constructor
    · intro h
      have hsmul := Optimization.smul_mem_normalCone (inv_pos.mpr hβ).le h
      rwa [smul_neg, inv_smul_smul₀ hβ.ne'] at hsmul
    · intro h
      have hsmul := Optimization.smul_mem_normalCone hβ.le h
      rwa [smul_neg] at hsmul
  tfae_have 2 ↔ 3 := hcrit_1.out 2 3
  tfae_have 3 ↔ 4 := by rw [Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
  tfae_have 3 ↔ 5 := hcrit_1.out 3 4
  tfae_finish

/-- Vanishing of the proximal stationarity mapping is equivalent to `-v ∈ normalCone X_set x`. -/
theorem proxStationarityMap_eq_zero_iff_normalCone {d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X_set) (hconv : Convex ℝ X_set)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_set)
    (v : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    proxStationarityMap X_set v β x = 0 ↔ -v ∈ Optimization.normalCone X_set x :=
  (proxStationarityMap_zero_tfae hclosed hconv hx v hβ).out 1 3

/-- Vanishing of the proximal stationarity mapping is equivalent to `-v` belonging to the
subdifferential of the extended-real indicator `Optimization.erealIndicator X_set` at `x`. -/
theorem proxStationarityMap_eq_zero_iff_erealSubdifferential {d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X_set) (hconv : Convex ℝ X_set)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_set)
    (v : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    proxStationarityMap X_set v β x = 0 ↔
      -v ∈ Optimization.erealSubdifferential (Optimization.erealIndicator X_set) x :=
  (proxStationarityMap_zero_tfae hclosed hconv hx v hβ).out 1 4

/-- A nonnegative combination of convex scenario losses is convex on `X_set`. -/
theorem convexOn_discreteExpectation {n d : ℕ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Convex ℝ X_set) {q : EuclideanSpace ℝ (Fin n)} (hq : ∀ i, 0 ≤ q i)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i)) :
    ConvexOn ℝ X_set (fun x ↦ discreteExpectation q (F x)) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [discreteExpectation_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hF i).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hi
  nlinarith [hq i]

/-- A weighted sum of per-scenario subgradients on `X_set` is a subgradient of the expected loss
`fun y ↦ discreteExpectation q (F y)` on `X_set`. -/
theorem subgradient_discreteExpectation {n d : ℕ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∀ i, 0 ≤ q i)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {g : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i, ∀ y ∈ X_set, F x i + ⟪g i, y - x⟫_ℝ ≤ F y i) :
    ∀ y ∈ X_set, discreteExpectation q (F x) +
      ⟪∑ i : Fin n, q i • g i, y - x⟫_ℝ ≤ discreteExpectation q (F y) := by
  intro y hy
  simp only [discreteExpectation_apply, sum_inner, real_inner_smul_left, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [hq i, hg i y hy]

/-- Sufficiency of proximal stationarity for global optimality of a convex expected loss when `v`
is the `q`-weighted average of per-scenario subgradients on `X_set`. -/
theorem isMinOn_discreteExpectation_of_proxStationarityMap_eq_zero {n d : ℕ}
    {p : Fin n → ℝ} {α β : ℝ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X_set) (hconv : Convex ℝ X_set)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_set) (hβ : 0 < β)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i, ∀ y ∈ X_set, F x i + ⟪g i, y - x⟫_ℝ ≤ F y i)
    (hstat : proxStationarityMap X_set (∑ i : Fin n, q i • g i) β x = 0) :
    IsMinOn (fun y ↦ discreteExpectation q (F y)) X_set x := by
  have hvi := ((proxStationarityMap_zero_tfae hclosed hconv hx
    (∑ i : Fin n, q i • g i) hβ).out 1 2).mp hstat
  have hsub := subgradient_discreteExpectation (fun i ↦ ((mem_cvarEnvelope_iff.mp hq).1 i).1) hg
  intro y hy
  change discreteExpectation q (F x) ≤ discreteExpectation q (F y)
  linarith [hvi y hy, hsub y hy]

/-- For a convex expected loss on a closed convex set `X_set`, `x ∈ X_set` is a global minimizer
if and only if there exists a subgradient `v` of the expected loss on `X_set` at `x` with
vanishing proximal stationarity residual `proxStationarityMap X_set v β x = 0`. -/
theorem exists_subgradient_proxStationarityMap_zero_iff_isMinOn {n d : ℕ} {β : ℝ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X_set) (hconv : Convex ℝ X_set)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_set) (hβ : 0 < β)
    (q : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    (∃ v : EuclideanSpace ℝ (Fin d),
      (∀ y ∈ X_set, discreteExpectation q (F x) + ⟪v, y - x⟫_ℝ ≤ discreteExpectation q (F y)) ∧
      proxStationarityMap X_set v β x = 0) ↔
      IsMinOn (fun y ↦ discreteExpectation q (F y)) X_set x := by
  constructor
  · rintro ⟨v, hv_sub, hv_stat⟩ y hy
    have hvi := ((proxStationarityMap_zero_tfae hclosed hconv hx v hβ).out 1 2).mp hv_stat
    change discreteExpectation q (F x) ≤ discreteExpectation q (F y)
    linarith [hvi y hy, hv_sub y hy]
  · intro hmin
    refine ⟨0, fun y hy ↦ by simpa using hmin hy, ?_⟩
    exact ((proxStationarityMap_zero_tfae hclosed hconv hx 0 hβ).out 1 2).mpr
      fun y _ ↦ by simp

private lemma hasGradientAt_discreteExpectation {n d : ℕ}
    {q : EuclideanSpace ℝ (Fin n)} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : ∀ i, HasGradientAt (fun y ↦ F y i) (gradF x i) x) :
    HasGradientAt (fun y ↦ discreteExpectation q (F y)) (∑ i : Fin n, q i • gradF x i) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun y ↦ discreteExpectation q (F y)) = fun y ↦ ∑ i : Fin n, q i * F y i from
      funext fun y ↦ discreteExpectation_def q (F y)]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, q i * F y i)
      (∑ i : Fin n, q i •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradF x i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hgrad i).hasFDerivAt.const_mul (q i)
  simpa only [map_sum, map_smul] using hsum

private lemma hasDerivAt_line_of_hasGradientAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g x v : EuclideanSpace ℝ (Fin d)}
    (hf : HasGradientAt f g x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪g, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g)
      (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf0.comp_hasDerivAt (0 : ℝ) hline

/-- First-order optimality equivalence for differentiable convex scenario losses: vanishing of
`proxStationarityMap` at the expected gradient `∑ i, q i • gradF x i` is equivalent to `x` being
a global minimizer of `fun y ↦ discreteExpectation q (F y)` on `X_set`. -/
theorem proxStationarityMap_zero_iff_isMinOn_convex {n d : ℕ}
    {p : Fin n → ℝ} {α β : ℝ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X_set) (hconv : Convex ℝ X_set)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_set) (hβ : 0 < β)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i, ConvexOn ℝ X_set (fun y ↦ F y i))
    (hgrad : ∀ i, HasGradientAt (fun y ↦ F y i) (gradF x i) x) :
    proxStationarityMap X_set (∑ i : Fin n, q i • gradF x i) β x = 0 ↔
      IsMinOn (fun y ↦ discreteExpectation q (F y)) X_set x := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ discreteExpectation q (F y)
  set g : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, q i • gradF x i
  have hf_conv : ConvexOn ℝ X_set f :=
    convexOn_discreteExpectation hconv (fun i ↦ ((mem_cvarEnvelope_iff.mp hq).1 i).1) hF
  have hf_grad : HasGradientAt f g x := hasGradientAt_discreteExpectation hgrad
  have htfae := (proxStationarityMap_zero_tfae hclosed hconv hx g hβ).out 1 2
  rw [htfae]
  constructor
  · intro hvi y hy
    have hline := hasDerivAt_line_of_hasGradientAt (v := y - x) hf_grad
    have hslope : Tendsto (fun t : ℝ ↦ slope (fun s ↦ f (x + s • (y - x))) 0 t)
        (𝓝[>] 0) (𝓝 ⟪g, y - x⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦
          Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne')
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, slope (fun s ↦ f (x + s • (y - x))) 0 t ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hcv := hf_conv.2 hx hy (sub_pos.mpr ht.2).le ht.1.le (by ring)
      simp only [smul_eq_mul] at hcv
      rw [slope_def_field, sub_zero, zero_smul, add_zero, hcomb, div_le_iff₀ ht.1]
      nlinarith
    have hsub : ⟪g, y - x⟫_ℝ ≤ f y - f x := le_of_tendsto hslope hle
    change f x ≤ f y
    linarith [hvi y hy, hsub]
  · intro hmin y hy
    have hline := hasDerivAt_line_of_hasGradientAt (v := y - x) hf_grad
    have hslope : Tendsto (fun t : ℝ ↦ slope (fun s ↦ f (x + s • (y - x))) 0 t)
        (𝓝[>] 0) (𝓝 ⟪g, y - x⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦
          Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne')
    have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope (fun s ↦ f (x + s • (y - x))) 0 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hmem : x + t • (y - x) ∈ X_set :=
        hcomb ▸ hconv hx hy (sub_pos.mpr ht.2).le ht.1.le (by ring)
      rw [slope_def_field, sub_zero, zero_smul, add_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
    exact ge_of_tendsto hslope hge

/-! ### Stochastic Mini-Batch and Importance-Weighted Gradient Estimators -/

/-- Mini-batch gradient estimator $\widehat{\nabla} f_q^{(m)}(x) = \frac{1}{m} \sum_{j=1}^m
\nabla F_{\xi_j}(x)$. -/
noncomputable def miniBatchGradEstimator {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ξ : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, gradF x (ξ j)

/-- Definitional unfolding of `miniBatchGradEstimator`. -/
theorem miniBatchGradEstimator_def {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ξ : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    miniBatchGradEstimator gradF m ξ x = (m : ℝ)⁻¹ • ∑ j : Fin m, gradF x (ξ j) := by rfl

/-- Application lemma for `miniBatchGradEstimator`. -/
@[simp] theorem miniBatchGradEstimator_apply {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ξ : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    miniBatchGradEstimator gradF m ξ x = (m : ℝ)⁻¹ • ∑ j : Fin m, gradF x (ξ j) := by rfl

/-- Importance-weighted mini-batch gradient estimator $\widehat{\nabla} f_q^{(m)}(x \mid r) =
\frac{1}{m} \sum_{j=1}^m \frac{q_{\xi_j}}{r_{\xi_j}} \nabla F_{\xi_j}(x)$. -/
noncomputable def importanceGradEstimator {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q r : EuclideanSpace ℝ (Fin n)) (m : ℕ) (ξ : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, (q (ξ j) / r (ξ j)) • gradF x (ξ j)

/-- Definitional unfolding of `importanceGradEstimator`. -/
theorem importanceGradEstimator_def {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q r : EuclideanSpace ℝ (Fin n)) (m : ℕ) (ξ : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    importanceGradEstimator gradF q r m ξ x =
      (m : ℝ)⁻¹ • ∑ j : Fin m, (q (ξ j) / r (ξ j)) • gradF x (ξ j) := by rfl

/-- Application lemma for `importanceGradEstimator`. -/
@[simp] theorem importanceGradEstimator_apply {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q r : EuclideanSpace ℝ (Fin n)) (m : ℕ) (ξ : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    importanceGradEstimator gradF q r m ξ x =
      (m : ℝ)⁻¹ • ∑ j : Fin m, (q (ξ j) / r (ξ j)) • gradF x (ξ j) := by rfl

/-- Mini-batch stochastic projected-gradient mapping
$\widehat{\mathcal{G}}_\beta^{(m)}(x; q) = \frac{1}{\beta}(x - \mathrm{proj}_{\mathcal{X}}(x -
\beta \widehat{\nabla} f_q^{(m)}(x)))$. -/
noncomputable def stochProjectedGradientMap {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ξ : Fin m → Fin n) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  β⁻¹ • (x - Optimization.metricProj X_set (x - β • miniBatchGradEstimator gradF m ξ x))

/-- Definitional unfolding of `stochProjectedGradientMap`. -/
theorem stochProjectedGradientMap_def {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ξ : Fin m → Fin n) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochProjectedGradientMap X_set gradF m ξ β x =
      β⁻¹ • (x - Optimization.metricProj X_set (x - β • miniBatchGradEstimator gradF m ξ x)) := by
  rfl

/-- `stochProjectedGradientMap` equals `proxStationarityMap` at `miniBatchGradEstimator`. -/
theorem stochProjectedGradientMap_eq_proxStationarityMap {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ξ : Fin m → Fin n) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochProjectedGradientMap X_set gradF m ξ β x =
      proxStationarityMap X_set (miniBatchGradEstimator gradF m ξ x) β x := by
  rw [stochProjectedGradientMap_def, proxStationarityMap_def]

/-- Importance-weighted stochastic projected-gradient mapping
$\widehat{\mathcal{G}}_\beta^{(m)}(x; q \mid r) = \frac{1}{\beta}(x -
\mathrm{proj}_{\mathcal{X}}(x - \beta \widehat{\nabla} f_q^{(m)}(x \mid r)))$. -/
noncomputable def importanceStochProjectedGradientMap {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q r : EuclideanSpace ℝ (Fin n)) (m : ℕ) (ξ : Fin m → Fin n) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  β⁻¹ • (x - Optimization.metricProj X_set (x - β • importanceGradEstimator gradF q r m ξ x))

/-- Definitional unfolding of `importanceStochProjectedGradientMap`. -/
theorem importanceStochProjectedGradientMap_def {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q r : EuclideanSpace ℝ (Fin n)) (m : ℕ) (ξ : Fin m → Fin n) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    importanceStochProjectedGradientMap X_set gradF q r m ξ β x =
      β⁻¹ • (x - Optimization.metricProj X_set
        (x - β • importanceGradEstimator gradF q r m ξ x)) := by rfl

/-- `importanceStochProjectedGradientMap` equals `proxStationarityMap` at
`importanceGradEstimator`. -/
theorem importanceStochProjectedGradientMap_eq_proxStationarityMap {n d : ℕ}
    (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q r : EuclideanSpace ℝ (Fin n)) (m : ℕ) (ξ : Fin m → Fin n) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    importanceStochProjectedGradientMap X_set gradF q r m ξ β x =
      proxStationarityMap X_set (importanceGradEstimator gradF q r m ξ x) β x := by
  rw [importanceStochProjectedGradientMap_def, proxStationarityMap_def]

private lemma measurePreserving_eval_pi {n m : ℕ} (μ : Measure (Fin n)) [IsProbabilityMeasure μ]
    (j : Fin m) :
    MeasurePreserving (Function.eval j) (Measure.pi (fun _ : Fin m ↦ μ)) μ where
  measurable := measurable_pi_apply j
  map_eq := by
    ext s _
    rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.of_discrete]
    have hpre : Function.eval j ⁻¹' s =
        Set.univ.pi (fun k : Fin m ↦ if k = j then s else Set.univ) := by
      ext ξ
      simp only [Set.mem_preimage, Function.eval, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro h k
        split_ifs with hk
        · rwa [hk]
        · trivial
      · intro h
        simpa using h j
    rw [hpre, Measure.pi_pi]
    calc ∏ k : Fin m, μ (if k = j then s else Set.univ)
        = ∏ k : Fin m, if k = j then μ s else 1 := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          split_ifs
          · rfl
          · exact measure_univ
      _ = μ s := by simp

private lemma integral_vec_probMeasureOfVec {n d : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ i, g i ∂(probMeasureOfVec q) = ∑ i : Fin n, q i • g i := by
  have : IsProbabilityMeasure (probMeasureOfVec q) := isProbabilityMeasure_probMeasureOfVec hq0 hq1
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [probMeasureOfVec_real_singleton (hq0 i)]

private lemma integral_iid_average {n d m : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1) (hm : 0 < m)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : Fin m → Fin n, (m : ℝ)⁻¹ • ∑ j : Fin m, g (ξ j)
      ∂(Measure.pi (fun _ : Fin m ↦ probMeasureOfVec q)) =
      ∑ i : Fin n, q i • g i := by
  have : IsProbabilityMeasure (probMeasureOfVec q) := isProbabilityMeasure_probMeasureOfVec hq0 hq1
  set μ : Measure (Fin m → Fin n) := Measure.pi (fun _ : Fin m ↦ probMeasureOfVec q)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_int : ∀ s : Finset (Fin m),
      ∫ ξ : Fin m → Fin n, ∑ j ∈ s, g (ξ j) ∂μ = ∑ j ∈ s, ∫ ξ : Fin m → Fin n, g (ξ j) ∂μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
  rw [integral_smul, hsum_int]
  have hterm : ∀ j : Fin m, ∫ ξ : Fin m → Fin n, g (ξ j) ∂μ = ∑ i : Fin n, q i • g i := fun j ↦ by
    have hmp := measurePreserving_eval_pi (probMeasureOfVec q) j
    rw [← integral_vec_probMeasureOfVec hq0 hq1 g, ← hmp.map_eq,
      integral_map (measurable_pi_apply j).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

/-- Unbiasedness of the mini-batch gradient estimator under i.i.d. sampling from
`probMeasureOfVec q`. -/
theorem integral_miniBatchGradEstimator_eq {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin n)} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1)
    {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : Fin m → Fin n, miniBatchGradEstimator gradF m ξ x
      ∂(Measure.pi (fun _ : Fin m ↦ probMeasureOfVec q)) =
      ∑ i : Fin n, q i • gradF x i := by
  simp only [miniBatchGradEstimator_apply]
  exact integral_iid_average hq0 hq1 hm (gradF x)

/-- Unbiasedness of the importance-weighted mini-batch gradient estimator under i.i.d. sampling
from a reference distribution `probMeasureOfVec r` whose support covers `q`. -/
theorem integral_importanceGradEstimator_eq {n d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    {q r : EuclideanSpace ℝ (Fin n)} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i : Fin n, r i = 1)
    (hsupp : ∀ i, q i ≠ 0 → r i ≠ 0) {m : ℕ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : Fin m → Fin n, importanceGradEstimator gradF q r m ξ x
      ∂(Measure.pi (fun _ : Fin m ↦ probMeasureOfVec r)) =
      ∑ i : Fin n, q i • gradF x i := by
  simp only [importanceGradEstimator_apply]
  rw [integral_iid_average hr0 hr1 hm (fun i ↦ (q i / r i) • gradF x i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  by_cases hri : r i = 0
  · have hqi : q i = 0 := by_contra fun hne ↦ hsupp i hne hri
    simp [hri, hqi]
  · exact mul_div_cancel₀ (q i) hri

/-- Unbiasedness of the importance-weighted mini-batch gradient estimator for any interior
reference distribution `r ∈ cvarEnvelopeInt p α`. -/
theorem integral_importanceGradEstimator_eq_of_mem_cvarEnvelopeInt {n d : ℕ}
    {p : Fin n → ℝ} {α : ℝ}
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ cvarEnvelopeInt p α) {m : ℕ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : Fin m → Fin n, importanceGradEstimator gradF q r m ξ x
      ∂(Measure.pi (fun _ : Fin m ↦ probMeasureOfVec r)) =
      ∑ i : Fin n, q i • gradF x i := by
  have hr' := mem_cvarEnvelopeInt_iff.mp hr
  exact integral_importanceGradEstimator_eq gradF
    (fun i ↦ (hr'.1 i).1.le) hr'.2 (fun i _ ↦ (hr'.1 i).1.ne') hm x

/-! ### Convexity of CVaR Objectives and Numerical Experiment Models -/

/-- General convexity of primal CVaR: if each scenario loss `x ↦ F x i` is convex on a convex set
`X_set`, then `x ↦ cvarPrimal p α (F x)` is convex on `X_set`. -/
theorem convexOn_cvarPrimal {n d : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i)) :
    ConvexOn ℝ X_set (fun x ↦ cvarPrimal p α (F x)) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨q, hq_env, hq_eq⟩, _⟩ :=
    isGreatest_discreteExpectation_cvarEnvelope hp hα (F (a • x + b • y))
  have hqx := (isGreatest_discreteExpectation_cvarEnvelope hp hα (F x)).2 ⟨q, hq_env, rfl⟩
  have hqy := (isGreatest_discreteExpectation_cvarEnvelope hp hα (F y)).2 ⟨q, hq_env, rfl⟩
  dsimp only at hq_eq hqx hqy
  have hconv_q := (convexOn_discreteExpectation hX
    (fun i ↦ ((mem_cvarEnvelope_iff.mp hq_env).1 i).1) hF).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconv_q ⊢
  nlinarith

/-- Extended feature vector $\bar{z} = (1, z^\top)^\top \in \mathbb{R}^{d+1}$ for binary
classification. -/
def extendedFeature {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) (WithLp.ofLp z))

/-- Definitional unfolding of `extendedFeature`. -/
theorem extendedFeature_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    extendedFeature z = WithLp.toLp 2 (Fin.cons (1 : ℝ) (WithLp.ofLp z)) := by rfl

/-- Signed margin loss $F_i(x) = -y_i \langle x, \bar{z}_i \rangle$ for the CVaR-SVM model. -/
noncomputable def svmMarginLoss {n d : ℕ} (y : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin n) : ℝ :=
  -(y i) * ⟪x, extendedFeature (z i)⟫_ℝ

/-- Definitional unfolding of `svmMarginLoss`. -/
theorem svmMarginLoss_def {n d : ℕ} (y : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin n) :
    svmMarginLoss y z x i = -(y i) * ⟪x, extendedFeature (z i)⟫_ℝ := by rfl

/-- Regularized CVaR-SVM objective $\mathrm{CVaR}_\alpha(F(x, \omega)) +
\frac{\lambda}{2} \sum_{j=1}^d x_j^2$ on $\mathbb{R}^{d+1}$. -/
noncomputable def cvarSVMObj {n d : ℕ} (p : Fin n → ℝ) (α lam : ℝ)
    (y : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  cvarPrimal p α (svmMarginLoss y z x) + (lam / 2) * ∑ j : Fin d, (x j.succ) ^ 2

/-- Definitional unfolding of `cvarSVMObj`. -/
theorem cvarSVMObj_def {n d : ℕ} (p : Fin n → ℝ) (α lam : ℝ)
    (y : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    cvarSVMObj p α lam y z x =
      cvarPrimal p α (svmMarginLoss y z x) + (lam / 2) * ∑ j : Fin d, (x j.succ) ^ 2 := by rfl

/-- The regularized CVaR-SVM objective `cvarSVMObj` is convex on $\mathbb{R}^{d+1}$ whenever
`lam ≥ 0`. -/
theorem convexOn_cvarSVMObj {n d : ℕ} {p : Fin n → ℝ} {α lam : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hlam : 0 ≤ lam)
    (y : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (cvarSVMObj p α lam y z) := by
  have hloss : ∀ i : Fin n, ConvexOn ℝ Set.univ (fun x ↦ svmMarginLoss y z x i) := fun i ↦
    ⟨convex_univ, fun x _ x' _ a b _ _ _ ↦ by
      simp only [svmMarginLoss_def, inner_add_left, real_inner_smul_left, smul_eq_mul]
      linarith⟩
  have hcvar : ConvexOn ℝ Set.univ (fun x ↦ cvarPrimal p α (svmMarginLoss y z x)) :=
    convexOn_cvarPrimal hp hα convex_univ hloss
  have hreg : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (lam / 2) * ∑ j : Fin d, (x j.succ) ^ 2) := by
    refine ⟨convex_univ, fun x _ x' _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin d, (a * x j.succ + b * x' j.succ) ^ 2 ≤
        a * ∑ j : Fin d, (x j.succ) ^ 2 + b * ∑ j : Fin d, (x' j.succ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : 0 ≤ a * b * (x j.succ - x' j.succ) ^ 2 := by positivity
      have hid : a * (x j.succ) ^ 2 + b * (x' j.succ) ^ 2 -
          (a * x j.succ + b * x' j.succ) ^ 2 =
          a * b * (x j.succ - x' j.succ) ^ 2 +
            (1 - (a + b)) * (a * (x j.succ) ^ 2 + b * (x' j.succ) ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hid
      linarith
    nlinarith
  have heq : cvarSVMObj p α lam y z =
      (fun x ↦ cvarPrimal p α (svmMarginLoss y z x)) +
        (fun x ↦ (lam / 2) * ∑ j : Fin d, (x j.succ) ^ 2) :=
    funext fun x ↦ cvarSVMObj_def p α lam y z x
  rw [heq]
  exact hcvar.add hreg

/-- Probability simplex $\mathcal{X} = \{x \in \mathbb{R}_+^d : \mathbf{1}^\top x = 1\}$ for
minimum-CVaR portfolio optimization. -/
def portfolioSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j : Fin d, x j = 1}

/-- Definitional unfolding of `portfolioSimplex`. -/
theorem portfolioSimplex_def (d : ℕ) :
    portfolioSimplex d = {x | (∀ j, 0 ≤ x j) ∧ ∑ j : Fin d, x j = 1} := by rfl

/-- Membership characterization of `portfolioSimplex`. -/
@[simp] theorem mem_portfolioSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ portfolioSimplex d ↔ (∀ j, 0 ≤ x j) ∧ ∑ j : Fin d, x j = 1 := by exact Iff.rfl

/-- `portfolioSimplex d` is convex. -/
theorem convex_portfolioSimplex (d : ℕ) : Convex ℝ (portfolioSimplex d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_portfolioSimplex_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.1 j, hy.1 j]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Scenario portfolio loss $F_i(x) = -\langle x, z_i \rangle$ for asset return vector $z_i$. -/
noncomputable def portfolioLoss {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  -⟪x, z i⟫_ℝ

/-- Definitional unfolding of `portfolioLoss`. -/
theorem portfolioLoss_def {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    portfolioLoss z x i = -⟪x, z i⟫_ℝ := by rfl

/-- Minimum-CVaR portfolio objective $\mathrm{CVaR}_\alpha(-\langle x, z_\omega \rangle)$. -/
noncomputable def minCVaRPortfolioObj {n d : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cvarPrimal p α (portfolioLoss z x)

/-- Definitional unfolding of `minCVaRPortfolioObj`. -/
theorem minCVaRPortfolioObj_def {n d : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    minCVaRPortfolioObj p α z x = cvarPrimal p α (portfolioLoss z x) := by rfl

/-- The minimum-CVaR portfolio objective `minCVaRPortfolioObj` is convex on the probability simplex
`portfolioSimplex d`. -/
theorem convexOn_minCVaRPortfolioObj {n d : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (portfolioSimplex d) (minCVaRPortfolioObj p α z) := by
  have hloss : ∀ i : Fin n, ConvexOn ℝ (portfolioSimplex d) (fun x ↦ portfolioLoss z x i) :=
    fun i ↦ ⟨convex_portfolioSimplex d, fun x _ y _ a b _ _ _ ↦ by
      simp only [portfolioLoss_def, inner_add_left, real_inner_smul_left, smul_eq_mul]
      linarith⟩
  have heq : minCVaRPortfolioObj p α z = fun x ↦ cvarPrimal p α (portfolioLoss z x) :=
    funext fun x ↦ minCVaRPortfolioObj_def p α z x
  rw [heq]
  exact convexOn_cvarPrimal hp hα (convex_portfolioSimplex d) hloss

end Papers.arxiv_2606_11515

end
