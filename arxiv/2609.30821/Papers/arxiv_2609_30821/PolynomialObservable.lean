module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30821.DiscountedSuperposition
public import Papers.arxiv_2609_30821.MomentHierarchy

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Extreme-Value Recovery for General Polynomial Observables in Original Coordinates

This module formalizes infinite-horizon extreme-value estimation for arbitrary multivariate
polynomial observables `p ∈ ℝ[x₁, …, xₙ]` in original state coordinates once compact ball
confinement of reachable states has been established, following Section 5.2 (lines 1540–1544) and
Section 5.3 of Sehnalová and Korda, *Bounding extreme events in dynamical systems over an infinite
time horizon* (`arXiv:2609.30821v1`), under standard Lean axioms:

1. **Monomial and polynomial norm bounds**: `|x^m| ≤ ‖x‖^{|m|} ≤ R^{|m|}` on
   `Metric.closedBall 0 R` and `-polyBallBound p R ≤ evalEuclid p x ≤ polyBallBound p R`.
2. **Observable extreme value and compact ball confinement**: `observableExtremeValue`,
   equivalence with `IsFiniteTrajectory`, confinement bridge from `momentSOSBound = 0`
   (`R = √(r₀ / (1 - r₀))`), Lipschitz continuity and global forward `[0, ∞)` trajectories on
   `Metric.closedBall 0 R`, and two-sided `[-polyBallBound p R, polyBallBound p R]` bounds.
3. **Observable reachability LP and bisection convergence**: `observableSublevel`,
   `observableSuperlevel`, `IsObservableLPFeasible`, `observableReachabilityLP`, `[0, 1]` bounds,
   exact reachability equivalence, zero-value upper-bound soundness, initialization bounds, and
   geometric convergence of `observableBisectionIter` to `observableExtremeValue`.

## Main declarations

- `Papers.arxiv_2609_30821.abs_evalEuclid_monomial_one_le`,
  `Papers.arxiv_2609_30821.polyBallBound`,
  `Papers.arxiv_2609_30821.evalEuclid_mem_Icc_polyBallBound`
- `Papers.arxiv_2609_30821.observableExtremeValue`,
  `Papers.arxiv_2609_30821.confinement_of_momentSOSBound_eq_zero`,
  `Papers.arxiv_2609_30821.exists_globalTrajectory_closedBall_of_confined`,
  `Papers.arxiv_2609_30821.observableExtremeValue_mem_Icc_polyBallBound`
- `Papers.arxiv_2609_30821.IsObservableLPFeasible`,
  `Papers.arxiv_2609_30821.observableReachabilityLP`,
  `Papers.arxiv_2609_30821.observableReachabilityLP_pos_iff_exists_hit`,
  `Papers.arxiv_2609_30821.observableExtremeValue_le_of_observableReachabilityLP_eq_zero`,
  `Papers.arxiv_2609_30821.observableBisection_convergence`

## Source correspondence

- `main_submitted.tex`, Section 5.2 (lines 1540–1544) and
  Section 5.3 (`\label{sec:peak_general_polynomial}`, lines 1546–1606).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric MvPolynomial Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Explicit Monomial and Polynomial Bounds on Compact Euclidean Balls -/

private theorem abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg x))

/-- Pointwise norm estimate `|x^m| ≤ ‖x‖^{|m|}` for every multi-index `m` and `x ∈ ℝⁿ`. -/
theorem abs_evalEuclid_monomial_one_le_norm_pow {n : ℕ} (m : Fin n →₀ ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    |evalEuclid (MvPolynomial.monomial m (1 : ℝ)) x| ≤ ‖x‖ ^ m.degree := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ hm₁ hm₂ =>
    rw [show MvPolynomial.monomial (m₁ + m₂) (1 : ℝ) =
        MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial m₂ 1 by
      rw [MvPolynomial.monomial_mul_monomial, one_mul], evalEuclid_mul, abs_mul, map_add, pow_add]
    exact mul_le_mul hm₁ hm₂ (abs_nonneg _) (pow_nonneg (norm_nonneg x) _)
  | single i k =>
    rw [← MvPolynomial.X_pow_eq_monomial, evalEuclid_pow, evalEuclid_X, abs_pow,
      Finsupp.degree_single]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm x i) k

/-- Monomial estimate `|x^m| ≤ ‖x‖^{|m|} ≤ R^{|m|}` on `Metric.closedBall 0 R`. -/
theorem abs_evalEuclid_monomial_one_le {n : ℕ} (m : Fin n →₀ ℕ)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : x ∈ Metric.closedBall 0 R) :
    |evalEuclid (MvPolynomial.monomial m (1 : ℝ)) x| ≤ ‖x‖ ^ m.degree ∧
      ‖x‖ ^ m.degree ≤ R ^ m.degree :=
  ⟨abs_evalEuclid_monomial_one_le_norm_pow m x,
    pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) m.degree⟩

/-- Explicit uniform upper bound `∑_{m ∈ p.support} |p.coeff m| * R ^ m.degree` on `|p(x)|` over
`Metric.closedBall 0 R`. -/
noncomputable def polyBallBound {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R : ℝ) : ℝ :=
  ∑ m ∈ p.support, |p.coeff m| * R ^ m.degree

theorem polyBallBound_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R : ℝ) :
    polyBallBound p R = ∑ m ∈ p.support, |p.coeff m| * R ^ m.degree := by rfl
@[simp] theorem polyBallBound_zero {n : ℕ} (R : ℝ) :
    polyBallBound (0 : MvPolynomial (Fin n) ℝ) R = 0 := by simp [polyBallBound_def]
@[simp] theorem polyBallBound_neg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R : ℝ) :
    polyBallBound (-p) R = polyBallBound p R := by
  simp [polyBallBound_def, show (-p).support = p.support by ext; simp]
theorem polyBallBound_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ polyBallBound p R :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR m.degree)

/-- Uniform absolute-value bound `|p(x)| ≤ polyBallBound p R` on `Metric.closedBall 0 R`. -/
theorem abs_evalEuclid_le_polyBallBound {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : x ∈ Metric.closedBall 0 R) :
    |evalEuclid p x| ≤ polyBallBound p R := by
  conv_lhs => rw [p.as_sum]
  rw [evalEuclid_sum, polyBallBound_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [show MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m (1 : ℝ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], evalEuclid_smul, abs_mul]
  have hm := abs_evalEuclid_monomial_one_le m hx
  exact mul_le_mul_of_nonneg_left (hm.1.trans hm.2) (abs_nonneg _)

/-- Two-sided bound `-polyBallBound p R ≤ p(x) ≤ polyBallBound p R` on `Metric.closedBall 0 R`. -/
theorem evalEuclid_mem_Icc_polyBallBound {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : x ∈ Metric.closedBall 0 R) :
    -polyBallBound p R ≤ evalEuclid p x ∧ evalEuclid p x ≤ polyBallBound p R :=
  abs_le.mp (abs_evalEuclid_le_polyBallBound p hx)

/-! ### Part 2: Polynomial Observable Extreme Value and State-Ball Confinement -/

/-- Infinite-horizon extreme value `p^\star = sup {p(x(t)) | x admissible, t ∈ timeInterval τ}` of
a polynomial observable `p` along admissible trajectories of `x' = f(x)` starting in `X₀`. -/
noncomputable def observableExtremeValue {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sSup {v : ℝ | ∃ τ : ℝ≥0∞, ∃ x,
    IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x ∧
    ∃ t ∈ timeInterval τ, v = evalEuclid p (x t)}

theorem observableExtremeValue_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) :
    observableExtremeValue f X₀ p = sSup {v : ℝ | ∃ τ : ℝ≥0∞, ∃ x,
      IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x ∧
      ∃ t ∈ timeInterval τ, v = evalEuclid p (x t)} := by rfl

private theorem isAdmissibleTrajectory_univ_of_finite {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsFiniteTrajectory f X₀ τ x) :
    IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) (ENNReal.ofReal τ) x := by
  obtain ⟨hτ, hc1, hx0, hderiv⟩ := isFiniteTrajectory_iff.mp hx
  rw [isAdmissibleTrajectory_iff, timeInterval_ofReal hτ]
  exact ⟨hc1, hx0, fun _ _ ↦ trivial, hderiv⟩

private theorem ofReal_le_of_mem_timeInterval {τ : ℝ≥0∞} {t : ℝ} (ht : t ∈ timeInterval τ) :
    ENNReal.ofReal t ≤ τ := by
  rcases eq_or_ne τ ⊤ with rfl | htop
  · exact le_top
  · rw [timeInterval_of_ne_top htop] at ht; exact ENNReal.ofReal_le_of_le_toReal ht.2

private theorem isFiniteTrajectory_of_admissible_mem {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {τ : ℝ≥0∞} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAdmissibleTrajectory X X₀ (evalPolyField f) τ x) {t : ℝ} (ht : t ∈ timeInterval τ) :
    IsFiniteTrajectory f X₀ t x := by
  have ht0 : 0 ≤ t := nonneg_of_mem_timeInterval ht
  have hstop := hx.stopAt (ofReal_le_of_mem_timeInterval ht)
  rw [isAdmissibleTrajectory_iff, timeInterval_ofReal ht0] at hstop
  exact isFiniteTrajectory_iff.mpr ⟨ht0, hstop.1, hstop.2.1, hstop.2.2.2⟩

/-- Equivalence of `observableExtremeValue` with the supremum over `IsFiniteTrajectory`. -/
theorem observableExtremeValue_eq_sSup_isFiniteTrajectory {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (p : MvPolynomial (Fin n) ℝ) :
    observableExtremeValue f X₀ p =
      sSup {v : ℝ | ∃ τ : ℝ, ∃ x, IsFiniteTrajectory f X₀ τ x ∧ v = evalEuclid p (x τ)} := by
  rw [observableExtremeValue_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, x, hx, t, ht, hv⟩ ↦ ⟨t, x, isFiniteTrajectory_of_admissible_mem hx ht, hv⟩,
    fun ⟨τ, x, hx, hv⟩ ↦ ?_⟩
  have hτ : 0 ≤ τ := (isFiniteTrajectory_iff.mp hx).1
  exact ⟨ENNReal.ofReal τ, x, isAdmissibleTrajectory_univ_of_finite hx, τ,
    by rw [timeInterval_ofReal hτ]; exact ⟨hτ, le_rfl⟩, hv⟩

private theorem subset_closedBall_of_confined {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) : X₀ ⊆ Metric.closedBall 0 R :=
  fun x₀ hx₀ ↦
    mem_closedBall_zero_iff.mpr (hconf 0 (fun _ ↦ x₀) (isFiniteTrajectory_zero_of_mem f hx₀))

/-- Under norm confinement `‖γ τ‖ ≤ R`, every admissible trajectory on `Set.univ` stays in
`Metric.closedBall 0 R` for all `t ∈ timeInterval τ`. -/
theorem mem_closedBall_of_isAdmissibleTrajectory {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) {τ : ℝ≥0∞}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x)
    {t : ℝ} (ht : t ∈ timeInterval τ) : x t ∈ Metric.closedBall 0 R :=
  mem_closedBall_zero_iff.mpr (hconf t x (isFiniteTrajectory_of_admissible_mem hx ht))

/-- Under norm confinement `‖γ τ‖ ≤ R`, admissibility on `ℝⁿ` is equivalent to admissibility on
`Metric.closedBall 0 R`. -/
theorem isAdmissibleTrajectory_univ_iff_closedBall {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R)
    {τ : ℝ≥0∞} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x ↔
      IsAdmissibleTrajectory (Metric.closedBall 0 R) X₀ (evalPolyField f) τ x :=
  ⟨fun hx ↦ isAdmissibleTrajectory_iff.mpr
    ⟨hx.contDiffOn, hx.init_mem, fun _ ht ↦ mem_closedBall_of_isAdmissibleTrajectory hconf hx ht,
      fun _ ht ↦ hx.hasDerivWithinAt ht⟩,
    fun hx ↦ hx.mono_sets (Set.subset_univ _) Subset.rfl⟩

/-- Confinement bridge from `momentSOSBound f g α k r₀ = 0` (`r₀ ∈ [0, 1)`): every finite-horizon
trajectory starting in `semialgebraicSet g` satisfies `‖γ τ‖ ≤ √(r₀ / (1 - r₀))`. -/
theorem confinement_of_momentSOSBound_eq_zero {n N : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} {K : ℝ} (hball : HasBallConstraint g K) {α : ℝ}
    (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ico (0 : ℝ) 1)
    (hβk : momentSOSBound f g α k r₀ = 0) (τ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : IsFiniteTrajectory f (semialgebraicSet g) τ γ) :
    ‖γ τ‖ ≤ Real.sqrt (r₀ / (1 - r₀)) :=
  mem_closedBall_zero_iff.mp
    (norm_le_of_isFiniteTrajectory_of_momentSOSBound_eq_zero hball hα hk hr₀.1 hr₀.2 hβk hγ
      ⟨(isFiniteTrajectory_iff.mp hγ).1, le_rfl⟩).2

/-- Every polynomial vector field `evalPolyField f` is Lipschitz on `Metric.closedBall 0 R`. -/
theorem exists_lipschitzOnWith_evalPolyField_closedBall {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (evalPolyField f) (Metric.closedBall 0 R) :=
  (((contDiff_evalPolyField f).of_le
    (by simp)).locallyLipschitz).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)

/-- Global forward `[0, ∞)` trajectory existence and uniqueness in `Metric.closedBall 0 R` under
norm confinement `hconf`. -/
theorem exists_globalTrajectory_closedBall_of_confined {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 = x₀ ∧
      IsAdmissibleTrajectory (Metric.closedBall 0 R) X₀ (evalPolyField f) ⊤ x ∧
      ∀ x' : ℝ → EuclideanSpace ℝ (Fin n),
        (x' 0 = x₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x' (evalPolyField f (x' t)) (Set.Ici 0) t) →
        EqOn x' x (Set.Ici 0) := by
  have hv : ContDiffOn ℝ 1 (evalPolyField f) Set.univ :=
    (contDiff_evalPolyField f).contDiffOn.of_le (by simp)
  obtain ⟨J, x, hJ_open, hJ_ord, h0J, hx0_eq, hx_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (Set.mem_univ x₀)
  have hdiff : DifferentiableOn ℝ x J := fun t ht ↦
    (hx_sol t ht).2.differentiableAt.differentiableWithinAt
  have hC1_J : ContDiffOn ℝ 1 x J := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    exact ⟨hdiff, by simp, contDiffOn_zero.mpr <|
      ((continuous_evalPolyField f).comp_continuousOn hdiff.continuousOn).congr
        fun t ht ↦ (hx_sol t ht).2.deriv⟩
  have htrap : ∀ t ∈ J, 0 ≤ t → x t ∈ Metric.closedBall 0 R := fun t ht ht0 ↦ by
    have hsub : Set.Icc 0 t ⊆ J := hJ_ord.out h0J ht
    exact mem_closedBall_zero_iff.mpr (hconf t x (isFiniteTrajectory_iff.mpr
      ⟨ht0, hC1_J.mono hsub, hx0_eq ▸ hx₀, fun s hs ↦ (hx_sol s (hsub hs)).2.hasDerivWithinAt⟩))
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := by
    by_cases hbdd : BddAbove J
    · exfalso
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hb_pos : 0 < sSup J :=
        (half_pos hε).trans_le (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Set.Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
        (hescape hbdd _ (isCompact_closedBall 0 R) (Set.subset_univ _))).exists
      exact ht_notK (htrap t (hIco_sub ⟨ht_Ioo.1.le, ht_Ioo.2⟩) ht_Ioo.1.le)
    · intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hbdd t
      exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨x, hx0_eq, ?_, fun x' ⟨hx'0, hx'd⟩ ↦ ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
    (fun t ht ↦ ⟨Set.mem_univ _, hx'd t ht⟩)
    (fun t ht ↦ ⟨Set.mem_univ _, (hx_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
    (hx'0.trans hx0_eq.symm)⟩
  rw [isAdmissibleTrajectory_iff, timeInterval_top]
  exact ⟨hC1_J.mono hIci_sub, hx0_eq ▸ hx₀, fun t ht ↦ htrap t (hIci_sub ht) ht,
    fun t ht ↦ (hx_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩

private theorem bddAbove_observableFiniteSet {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (p : MvPolynomial (Fin n) ℝ) {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) :
    BddAbove {v : ℝ | ∃ τ : ℝ, ∃ x, IsFiniteTrajectory f X₀ τ x ∧ v = evalEuclid p (x τ)} :=
  ⟨polyBallBound p R, fun _ ⟨τ, x, hx, h⟩ ↦ h ▸
    (evalEuclid_mem_Icc_polyBallBound p (mem_closedBall_zero_iff.mpr (hconf τ x hx))).2⟩

private theorem nonempty_observableFiniteSet {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ) :
    {v : ℝ | ∃ τ : ℝ, ∃ x, IsFiniteTrajectory f X₀ τ x ∧ v = evalEuclid p (x τ)}.Nonempty :=
  let ⟨x₀, hx₀⟩ := hX₀
  ⟨evalEuclid p x₀, 0, fun _ ↦ x₀, isFiniteTrajectory_zero_of_mem f hx₀, rfl⟩

/-- Under norm confinement, `p(x(τ)) ≤ observableExtremeValue f X₀ p` for finite trajectories. -/
theorem le_observableExtremeValue_of_isFiniteTrajectory {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (p : MvPolynomial (Fin n) ℝ) {R : ℝ} (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R)
    {τ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsFiniteTrajectory f X₀ τ x) :
    evalEuclid p (x τ) ≤ observableExtremeValue f X₀ p := by
  rw [observableExtremeValue_eq_sSup_isFiniteTrajectory]
  exact le_csSup (bddAbove_observableFiniteSet p hconf) ⟨τ, x, hx, rfl⟩

/-- Under norm confinement, `p(x(t)) ≤ observableExtremeValue f X₀ p` along every admissible
trajectory. -/
theorem le_observableExtremeValue_of_admissible {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (p : MvPolynomial (Fin n) ℝ) {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) {τ : ℝ≥0∞}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x)
    {t : ℝ} (ht : t ∈ timeInterval τ) : evalEuclid p (x t) ≤ observableExtremeValue f X₀ p :=
  le_observableExtremeValue_of_isFiniteTrajectory p hconf
    (isFiniteTrajectory_of_admissible_mem hx ht)

/-- Under norm confinement and nonempty `X₀`, `observableExtremeValue f X₀ p` lies in
`[-polyBallBound p R, polyBallBound p R]`. -/
theorem observableExtremeValue_mem_Icc_polyBallBound {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ) {R : ℝ}
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) :
    -polyBallBound p R ≤ observableExtremeValue f X₀ p ∧
      observableExtremeValue f X₀ p ≤ polyBallBound p R := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  refine ⟨(evalEuclid_mem_Icc_polyBallBound p (subset_closedBall_of_confined hconf hx₀)).1.trans
    (le_observableExtremeValue_of_isFiniteTrajectory p hconf
      (isFiniteTrajectory_zero_of_mem f hx₀)), ?_⟩
  rw [observableExtremeValue_eq_sSup_isFiniteTrajectory]
  exact csSup_le (nonempty_observableFiniteSet f ⟨x₀, hx₀⟩ p) fun _ ⟨τ, x, hx, hv⟩ ↦ hv ▸
    (evalEuclid_mem_Icc_polyBallBound p (mem_closedBall_zero_iff.mpr (hconf τ x hx))).2

/-! ### Part 3: Original-Coordinate Observable Reachability LP -/

/-- Closed polynomial sublevel set `{x ∈ Metric.closedBall 0 R | p(x) ≤ r}` inside `𝒳_R`. -/
def observableSublevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Metric.closedBall 0 R | evalEuclid p x ≤ r}

theorem observableSublevel_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    observableSublevel p R r = {x ∈ Metric.closedBall 0 R | evalEuclid p x ≤ r} := by rfl
@[simp, grind =] theorem mem_observableSublevel_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {R r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ observableSublevel p R r ↔ x ∈ Metric.closedBall 0 R ∧ evalEuclid p x ≤ r := by rfl
theorem observableSublevel_subset_closedBall {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    observableSublevel p R r ⊆ Metric.closedBall 0 R := fun _ hx ↦ hx.1
theorem isClosed_observableSublevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    IsClosed (observableSublevel p R r) :=
  isClosed_closedBall.inter (isClosed_le (continuous_evalEuclid p) continuous_const)
theorem isCompact_observableSublevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    IsCompact (observableSublevel p R r) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_observableSublevel p R r)
    (observableSublevel_subset_closedBall p R r)

/-- Closed polynomial superlevel set `{x ∈ Metric.closedBall 0 R | r ≤ p(x)}` inside `𝒳_R`. -/
def observableSuperlevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Metric.closedBall 0 R | r ≤ evalEuclid p x}

theorem observableSuperlevel_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    observableSuperlevel p R r = {x ∈ Metric.closedBall 0 R | r ≤ evalEuclid p x} := by rfl
@[simp, grind =] theorem mem_observableSuperlevel_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {R r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ observableSuperlevel p R r ↔ x ∈ Metric.closedBall 0 R ∧ r ≤ evalEuclid p x := by rfl
theorem observableSuperlevel_subset_closedBall {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    observableSuperlevel p R r ⊆ Metric.closedBall 0 R := fun _ hx ↦ hx.1
theorem isClosed_observableSuperlevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    IsClosed (observableSuperlevel p R r) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (continuous_evalEuclid p))
theorem isCompact_observableSuperlevel {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (R r : ℝ) :
    IsCompact (observableSuperlevel p R r) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_observableSuperlevel p R r)
    (observableSuperlevel_subset_closedBall p R r)

private theorem observableSuperlevel_eq_empty_of_gt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {R r : ℝ}
    (hr : polyBallBound p R < r) : observableSuperlevel p R r = ∅ := by
  ext x; simp only [mem_observableSuperlevel_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hge; linarith [(evalEuclid_mem_Icc_polyBallBound p hx).2]

/-- Feasibility of `(μ₀, ν, νT)` for the original-coordinate polynomial observable reachability
linear program on `Metric.closedBall 0 R` at level `r`. -/
def IsObservableLPFeasible {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α r : ℝ)
    (μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClockLiouvilleSolution (Metric.closedBall 0 R) X₀ (evalPolyField f) α μ₀ ν νT ∧
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSublevel p R r) ν ∧
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSuperlevel p R r) νT ∧
    μ₀.real Set.univ = 1

theorem isObservableLPFeasible_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α r : ℝ)
    (μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    IsObservableLPFeasible f X₀ p R α r μ₀ ν νT =
      (IsClockLiouvilleSolution (Metric.closedBall 0 R) X₀ (evalPolyField f) α μ₀ ν νT ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSublevel p R r) ν ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSuperlevel p R r) νT ∧
        μ₀.real Set.univ = 1) := by rfl
@[simp, grind =] theorem isObservableLPFeasible_iff {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ↔
      IsClockLiouvilleSolution (Metric.closedBall 0 R) X₀ (evalPolyField f) α μ₀ ν νT ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSublevel p R r) ν ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSuperlevel p R r) νT ∧
        μ₀.real Set.univ = 1 := by rfl

theorem IsObservableLPFeasible.mass_eq {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsObservableLPFeasible f X₀ p R α r μ₀ ν νT) :
    α * ν.real Set.univ + νT.real Set.univ = 1 := h.1.mass_eq.trans h.2.2.2
theorem IsObservableLPFeasible.isProbSupported_init {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsObservableLPFeasible f X₀ p R α r μ₀ ν νT) :
    IsProbSupported ({(1 : ℝ)} ×ˢ X₀) μ₀ := by
  have _ : IsFiniteMeasure μ₀ := h.1.isFiniteMeasure_init
  exact isProbSupported_iff.mpr ⟨⟨(ENNReal.toReal_eq_one_iff (μ₀ Set.univ)).mp h.2.2.2⟩,
    (isClockLiouvilleSolution_iff.mp h.1).1.compl_eq_zero⟩
theorem IsObservableLPFeasible.term_mass_le_one {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ} (hα : 0 ≤ α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsObservableLPFeasible f X₀ p R α r μ₀ ν νT) : νT.real Set.univ ≤ 1 := by
  linarith [h.mass_eq, mul_nonneg hα (measureReal_nonneg (μ := ν) (s := Set.univ))]

/-- Optimal value of the original-coordinate observable reachability measure LP at level `r`. -/
noncomputable def observableReachabilityLP {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α r : ℝ) : ℝ :=
  sSup {m : ℝ | ∃ μ₀ ν νT, IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ∧ m = νT.real Set.univ}

theorem observableReachabilityLP_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α r : ℝ) :
    observableReachabilityLP f X₀ p R α r = sSup {m : ℝ | ∃ μ₀ ν νT,
      IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ∧ m = νT.real Set.univ} := by rfl
private theorem bddAbove_observableLPSet {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R : ℝ)
    {α : ℝ} (hα : 0 ≤ α) (r : ℝ) :
    BddAbove {m : ℝ | ∃ μ₀ ν νT,
      IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ∧ m = νT.real Set.univ} :=
  ⟨1, fun _ ⟨_, _, _, hfeas, hm⟩ ↦ hm ▸ hfeas.term_mass_le_one hα⟩
theorem le_observableReachabilityLP_of_feasible {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ} (hα : 0 ≤ α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsObservableLPFeasible f X₀ p R α r μ₀ ν νT) :
    νT.real Set.univ ≤ observableReachabilityLP f X₀ p R α r :=
  le_csSup (bddAbove_observableLPSet f X₀ p R hα r) ⟨μ₀, ν, νT, h, rfl⟩

private theorem exists_observableLPFeasible_stopped_at_first_hit {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (p : MvPolynomial (Fin n) ℝ) {R α r : ℝ} (hα : 0 < α) {τ : ℝ≥0∞}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAdmissibleTrajectory (Metric.closedBall 0 R) X₀ (evalPolyField f) τ x)
    {t₁ : ℝ} (ht₁ : t₁ ∈ timeInterval τ) (hhit : r ≤ evalEuclid p (x t₁)) :
    ∃ τ₀ ∈ Set.Icc 0 t₁,
      IsObservableLPFeasible f X₀ p R α r (trajClockInitialMeasure (x 0))
        (trajClockOccupationMeasure α (ENNReal.ofReal τ₀) x)
        (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) x) ∧
      (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) x).real Set.univ = Real.exp (-α * τ₀) := by
  have ht₁_nn : 0 ≤ t₁ := nonneg_of_mem_timeInterval ht₁
  have hofReal_le : ENNReal.ofReal t₁ ≤ τ := ofReal_le_of_mem_timeInterval ht₁
  have hIcc_sub : Set.Icc 0 t₁ ⊆ timeInterval τ :=
    timeInterval_ofReal ht₁_nn ▸ timeInterval_mono hofReal_le
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min t₁ s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 t₁ := fun s ↦
    ⟨le_max_left 0 _, max_le ht₁_nn (min_le_left t₁ s)⟩
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | r ≤ evalEuclid p (x s)}
  have hS_eq : S = Set.Icc 0 t₁ ∩ {s | r ≤ evalEuclid p (x (clamp s))} := by
    ext s; simp only [S, mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hs; dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hφ_cont : Continuous (fun s ↦ evalEuclid p (x (clamp s))) :=
    ((continuous_evalEuclid p).comp_continuousOn
      (hx.continuousOn.mono hIcc_sub)).comp_continuous hclamp_cont hclamp_mem
  have hS_comp : IsCompact S :=
    hS_eq ▸ isCompact_Icc.inter_right (isClosed_le continuous_const hφ_cont)
  let τ₀ : ℝ := sInf S
  obtain ⟨hτ₀_Icc, hτ₀_hit⟩ := hS_comp.sInf_mem ⟨t₁, ⟨ht₁_nn, le_rfl⟩, hhit⟩
  have hx_stop := hx.stopAt ((ENNReal.ofReal_le_ofReal hτ₀_Icc.2).trans hofReal_le)
  have hocc : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSublevel p R r)
      (trajClockOccupationMeasure α (ENNReal.ofReal τ₀) x) := by
    refine isRadonSupported_trajClockOccupationMeasure hα hx_stop.continuousOn fun t ht ↦ ?_
    rw [activeTimeSet_ofReal hτ₀_Icc.1] at ht
    have ht_Icc : t ∈ Set.Icc 0 t₁ := ⟨ht.1, ht.2.le.trans hτ₀_Icc.2⟩
    have hlt : evalEuclid p (x t) < r := by
      by_contra hge; exact not_le_of_gt ht.2 (csInf_le hS_comp.bddBelow ⟨ht_Icc, not_lt.mp hge⟩)
    exact ⟨hx.mem_state (hIcc_sub ht_Icc), hlt.le⟩
  have hterm : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSuperlevel p R r)
      (trajClockTerminalMeasure α (ENNReal.ofReal τ₀) x) := by
    refine isRadonSupported_trajClockTerminalMeasure hα.le fun _ ↦ ?_
    rw [ENNReal.toReal_ofReal hτ₀_Icc.1]; exact ⟨hx.mem_state (hIcc_sub hτ₀_Icc), hτ₀_hit⟩
  refine ⟨τ₀, hτ₀_Icc, ⟨isClockLiouvilleSolution_of_admissible hα hx_stop, hocc, hterm,
    by rw [trajClockInitialMeasure_def]; simp⟩, ?_⟩
  rw [trajClockTerminalMeasure_real_univ_of_ne_top α ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hτ₀_Icc.1]

private theorem exp_neg_mul_le_observableLP_of_hit {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (p : MvPolynomial (Fin n) ℝ) {R α r : ℝ} (hα : 0 < α)
    {τ : ℝ≥0∞} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAdmissibleTrajectory (Metric.closedBall 0 R) X₀ (evalPolyField f) τ x)
    {t₁ : ℝ} (ht₁ : t₁ ∈ timeInterval τ) (hhit : r ≤ evalEuclid p (x t₁)) :
    Real.exp (-α * t₁) ≤ observableReachabilityLP f X₀ p R α r := by
  obtain ⟨τ₀, hτ₀_Icc, hfeas, hmass⟩ :=
    exists_observableLPFeasible_stopped_at_first_hit p hα hx ht₁ hhit
  exact (Real.exp_le_exp.mpr (by nlinarith [hτ₀_Icc.2])).trans
    (hmass ▸ le_observableReachabilityLP_of_feasible hα.le hfeas)

private theorem nonempty_observableLPSet {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ)
    {R α : ℝ} (hα : 0 < α) (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) (r : ℝ) :
    {m : ℝ | ∃ μ₀ ν νT,
      IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ∧ m = νT.real Set.univ}.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  obtain ⟨x, _, hx_adm, -⟩ := exists_globalTrajectory_closedBall_of_confined hconf hx₀
  by_cases hall : ∀ t ≥ 0, evalEuclid p (x t) ≤ r
  · have hocc : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ observableSublevel p R r)
        (trajClockOccupationMeasure α ⊤ x) := by
      refine isRadonSupported_trajClockOccupationMeasure hα hx_adm.continuousOn fun t ht ↦ ?_
      have ht_top : t ∈ timeInterval ⊤ := activeTimeSet_subset_timeInterval ⊤ ht
      rw [activeTimeSet_top] at ht; exact ⟨hx_adm.mem_state ht_top, hall t ht⟩
    exact ⟨(trajClockTerminalMeasure α ⊤ x).real Set.univ, trajClockInitialMeasure (x 0),
      trajClockOccupationMeasure α ⊤ x, trajClockTerminalMeasure α ⊤ x,
      ⟨isClockLiouvilleSolution_of_admissible hα hx_adm, hocc,
        by rw [trajClockTerminalMeasure_top]; exact isRadonSupported_zero _,
        by rw [trajClockInitialMeasure_def]; simp⟩, rfl⟩
  · push Not at hall; obtain ⟨t₁, ht₁_nn, ht₁_gt⟩ := hall
    obtain ⟨τ₀, -, hfeas, hmass⟩ := exists_observableLPFeasible_stopped_at_first_hit p hα hx_adm
      (by rw [timeInterval_top]; exact ht₁_nn) ht₁_gt.le
    exact ⟨Real.exp (-α * τ₀), _, _, _, hfeas, hmass.symm⟩

/-- Under `0 < α`, nonempty `X₀`, and norm confinement, `observableReachabilityLP f X₀ p R α r`
lies in `[0, 1]` for every `r : ℝ`. -/
theorem observableReachabilityLP_mem_Icc {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ)
    {R α : ℝ} (hα : 0 < α) (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) (r : ℝ) :
    observableReachabilityLP f X₀ p R α r ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, μ₀, ν, νT, hfeas, rfl⟩ := nonempty_observableLPSet hX₀ p hα hconf r
  refine ⟨measureReal_nonneg.trans (le_observableReachabilityLP_of_feasible hα.le hfeas), ?_⟩
  rw [observableReachabilityLP_def]
  exact csSup_le ⟨νT.real Set.univ, μ₀, ν, νT, hfeas, rfl⟩ fun _ ⟨_, _, _, hf, hm⟩ ↦
    hm ▸ hf.term_mass_le_one hα.le

private theorem exists_finiteTrajectory_hit_of_pos {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ} (hα : 0 < α)
    (hpos : 0 < observableReachabilityLP f X₀ p R α r) :
    ∃ τ : ℝ, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsFiniteTrajectory f X₀ τ x ∧ r ≤ evalEuclid p (x τ) := by
  let S := {m : ℝ | ∃ μ₀ ν νT,
    IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ∧ m = νT.real Set.univ}
  have hpos_S : 0 < sSup S := by rwa [← observableReachabilityLP_def]
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos_S
  obtain ⟨_, ⟨μ₀, ν, νT, hfeas, rfl⟩, hm_pos⟩ :=
    (lt_csSup_iff (bddAbove_observableLPSet f X₀ p R hα.le r) hS_ne).mp hpos_S
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_evalPolyField_closedBall f R
  obtain ⟨τ, hτ0, x, hx_adm, hx_sup⟩ :=
    exists_admissible_hit_of_clockLiouvilleSolution_pos isClosed_closedBall hL hα
      hfeas.isProbSupported_init hfeas.1 (isClosed_observableSuperlevel p R r).measurableSet
      hfeas.2.2.1.compl_eq_zero hm_pos
  exact ⟨τ, x, isFiniteTrajectory_of_admissible_mem hx_adm
    (by rw [timeInterval_ofReal hτ0]; exact ⟨hτ0, le_rfl⟩), hx_sup.2⟩

/-- **Exact Reachability Equivalence**: under `0 < α` and norm confinement,
`0 < observableReachabilityLP f X₀ p R α r` iff a finite trajectory attains `r ≤ p(x(τ))`. -/
theorem observableReachabilityLP_pos_iff_exists_hit {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (p : MvPolynomial (Fin n) ℝ) {R α : ℝ} (hα : 0 < α)
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) (r : ℝ) :
    0 < observableReachabilityLP f X₀ p R α r ↔
      ∃ τ : ℝ, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsFiniteTrajectory f X₀ τ x ∧ r ≤ evalEuclid p (x τ) := by
  refine ⟨exists_finiteTrajectory_hit_of_pos hα, fun ⟨τ, x, hx, hhit⟩ ↦ ?_⟩
  have hτ : 0 ≤ τ := (isFiniteTrajectory_iff.mp hx).1
  have hx_adm := (isAdmissibleTrajectory_univ_iff_closedBall hconf).mp
    (isAdmissibleTrajectory_univ_of_finite hx)
  exact (Real.exp_pos (-α * τ)).trans_le (exp_neg_mul_le_observableLP_of_hit p hα hx_adm
    (by rw [timeInterval_ofReal hτ]; exact ⟨hτ, le_rfl⟩) hhit)

/-- Trajectory-level upper-bound soundness when `observableReachabilityLP f X₀ p R α r = 0`. -/
theorem evalEuclid_le_of_observableReachabilityLP_eq_zero {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ} (hα : 0 < α)
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R)
    (hLP : observableReachabilityLP f X₀ p R α r = 0)
    {τ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsFiniteTrajectory f X₀ τ x) :
    evalEuclid p (x τ) ≤ r := by
  by_contra hgt; push Not at hgt
  linarith [(observableReachabilityLP_pos_iff_exists_hit p hα hconf r).mpr ⟨τ, x, hx, hgt.le⟩]

/-- **Upper-Bound Soundness**: if `observableReachabilityLP f X₀ p R α r = 0` (`0 < α`, nonempty
`X₀`, under norm confinement), then `observableExtremeValue f X₀ p ≤ r` and `p(x(t)) ≤ r` along
every admissible trajectory. -/
theorem observableExtremeValue_le_of_observableReachabilityLP_eq_zero {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : X₀.Nonempty) {p : MvPolynomial (Fin n) ℝ} {R α r : ℝ} (hα : 0 < α)
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R)
    (hLP : observableReachabilityLP f X₀ p R α r = 0) :
    observableExtremeValue f X₀ p ≤ r ∧
      ∀ τ x, IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x →
        ∀ t ∈ timeInterval τ, evalEuclid p (x t) ≤ r := by
  refine ⟨?_, fun τ x hx t ht ↦ evalEuclid_le_of_observableReachabilityLP_eq_zero hα hconf hLP
    (isFiniteTrajectory_of_admissible_mem hx ht)⟩
  rw [observableExtremeValue_eq_sSup_isFiniteTrajectory]
  exact csSup_le (nonempty_observableFiniteSet f hX₀ p) fun _ ⟨_, _, hx, hv⟩ ↦
    hv ▸ evalEuclid_le_of_observableReachabilityLP_eq_zero hα hconf hLP hx

/-- At `-polyBallBound p R`, stopping at `τ = 0` gives `observableReachabilityLP = 1`. -/
theorem observableReachabilityLP_neg_polyBallBound_eq_one {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ) {R α : ℝ} (hα : 0 < α)
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) :
    observableReachabilityLP f X₀ p R α (-polyBallBound p R) = 1 := by
  apply le_antisymm (observableReachabilityLP_mem_Icc hX₀ p hα hconf _).2
  obtain ⟨x₀, hx₀⟩ := hX₀
  have hsub := subset_closedBall_of_confined hconf
  simpa using exp_neg_mul_le_observableLP_of_hit p hα
    (isAdmissibleTrajectory_zero (evalPolyField f) hsub hx₀) (zero_mem_timeInterval 0)
    (evalEuclid_mem_Icc_polyBallBound p (hsub hx₀)).1

/-- For every `r > polyBallBound p R`, `observableReachabilityLP f X₀ p R α r = 0`. -/
theorem observableReachabilityLP_eq_zero_of_gt_polyBallBound {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (p : MvPolynomial (Fin n) ℝ) {R : ℝ} (α : ℝ) {r : ℝ} (hr : polyBallBound p R < r) :
    observableReachabilityLP f X₀ p R α r = 0 := by
  let S := {m : ℝ | ∃ μ₀ ν νT,
    IsObservableLPFeasible f X₀ p R α r μ₀ ν νT ∧ m = νT.real Set.univ}
  change sSup S = 0
  have hzero : ∀ m ∈ S, m = 0 := by
    rintro _ ⟨_, _, νT, hfeas, rfl⟩
    have hsupp := hfeas.2.2.1.compl_eq_zero
    rw [observableSuperlevel_eq_empty_of_gt p hr, Set.prod_empty, Set.compl_empty] at hsupp
    simp [measureReal_def, hsupp]
  rcases S.eq_empty_or_nonempty with hS | ⟨m₀, hm₀⟩
  · rw [hS, Real.sSup_empty]
  · rw [Set.Subset.antisymm (fun m hm ↦ Set.mem_singleton_iff.mpr (hzero m hm))
      (Set.singleton_subset_iff.mpr (hzero m₀ hm₀ ▸ hm₀)), csSup_singleton]

/-- `observableExtremeValue` equals the supremum of reachable levels `{r | 0 < LP(r)}`. -/
theorem observableExtremeValue_eq_sSup_observableReachabilityLP_pos {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ) {R α : ℝ} (hα : 0 < α)
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) :
    observableExtremeValue f X₀ p =
      sSup {r : ℝ | 0 < observableReachabilityLP f X₀ p R α r} := by
  let S := {r : ℝ | 0 < observableReachabilityLP f X₀ p R α r}
  have hS_ne : S.Nonempty := ⟨-polyBallBound p R, by
    dsimp [S]; rw [observableReachabilityLP_neg_polyBallBound_eq_one hX₀ p hα hconf]
    exact zero_lt_one⟩
  have hS_ub : ∀ r ∈ S, r ≤ observableExtremeValue f X₀ p := fun r hr ↦ by
    obtain ⟨τ, x, hx, hhit⟩ := (observableReachabilityLP_pos_iff_exists_hit p hα hconf r).mp hr
    exact hhit.trans (le_observableExtremeValue_of_isFiniteTrajectory p hconf hx)
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  rw [observableExtremeValue_eq_sSup_isFiniteTrajectory]
  exact csSup_le (nonempty_observableFiniteSet f hX₀ p) fun _ ⟨τ, x, hx, hv⟩ ↦
    hv ▸ le_csSup ⟨observableExtremeValue f X₀ p, hS_ub⟩
      ((observableReachabilityLP_pos_iff_exists_hit p hα hconf _).mpr ⟨τ, x, hx, le_rfl⟩)

/-! ### Part 4: Exact Observable Bisection Procedure and Convergence -/

/-- Single exact bisection update testing reachability of `(ab.1 + ab.2) / 2`. -/
noncomputable def observableBisectionStep {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α : ℝ)
    (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2
  if 0 < observableReachabilityLP f X₀ p R α mid then (mid, ab.2) else (ab.1, mid)

theorem observableBisectionStep_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α : ℝ) (ab : ℝ × ℝ) :
    observableBisectionStep f X₀ p R α ab = (let mid := (ab.1 + ab.2) / 2
      if 0 < observableReachabilityLP f X₀ p R α mid then (mid, ab.2) else (ab.1, mid)) := by rfl

/-- Iterated bisection bracket `(r_min^j, r_max^j)` starting from `(rLow, rHigh)`. -/
noncomputable def observableBisectionIter {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ)
    (R α rLow rHigh : ℝ) : ℕ → ℝ × ℝ
  | 0 => (rLow, rHigh)
  | j + 1 => observableBisectionStep f X₀ p R α (observableBisectionIter f X₀ p R α rLow rHigh j)

@[simp] theorem observableBisectionIter_zero {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ) (R α rLow rHigh : ℝ) :
    observableBisectionIter f X₀ p R α rLow rHigh 0 = (rLow, rHigh) := by rfl
@[simp] theorem observableBisectionIter_succ {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ)
    (R α rLow rHigh : ℝ) (j : ℕ) :
    observableBisectionIter f X₀ p R α rLow rHigh (j + 1) = observableBisectionStep f X₀ p R α
      (observableBisectionIter f X₀ p R α rLow rHigh j) := by rfl

/-- Interval-width halving identity `(r_max^j - r_min^j) = (rHigh - rLow) / 2^j`. -/
theorem observableBisectionIter_sub {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℝ)
    (R α rLow rHigh : ℝ) (j : ℕ) :
    (observableBisectionIter f X₀ p R α rLow rHigh j).2 -
        (observableBisectionIter f X₀ p R α rLow rHigh j).1 =
      (rHigh - rLow) / (2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [observableBisectionIter_succ, observableBisectionStep_def]; dsimp only
    split_ifs <;> · rw [pow_succ, ← div_div, ← ih]; ring

private theorem observableBisectionStep_preserves_bracket {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ) {R α : ℝ} (hα : 0 < α)
    (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R)
    {ab : ℝ × ℝ} (hLow : ab.1 ≤ observableExtremeValue f X₀ p)
    (hHigh : observableExtremeValue f X₀ p ≤ ab.2) :
    (observableBisectionStep f X₀ p R α ab).1 ≤ observableExtremeValue f X₀ p ∧
      observableExtremeValue f X₀ p ≤ (observableBisectionStep f X₀ p R α ab).2 ∧
      ab.1 ≤ (observableBisectionStep f X₀ p R α ab).1 ∧
      (observableBisectionStep f X₀ p R α ab).2 ≤ ab.2 := by
  rw [observableBisectionStep_def]; dsimp only
  have hab : ab.1 ≤ ab.2 := hLow.trans hHigh
  split_ifs with hpos
  · obtain ⟨τ, x, hx, hhit⟩ :=
      (observableReachabilityLP_pos_iff_exists_hit p hα hconf ((ab.1 + ab.2) / 2)).mp hpos
    exact ⟨hhit.trans (le_observableExtremeValue_of_isFiniteTrajectory p hconf hx),
      hHigh, by linarith, le_rfl⟩
  · have hzero : observableReachabilityLP f X₀ p R α ((ab.1 + ab.2) / 2) = 0 :=
      le_antisymm (not_lt.mp hpos) (observableReachabilityLP_mem_Icc hX₀ p hα hconf _).1
    exact ⟨hLow,
      (observableExtremeValue_le_of_observableReachabilityLP_eq_zero hX₀ hα hconf hzero).1,
      le_rfl, by linarith⟩

private theorem observableBisectionIter_invariants {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ)
    {R α : ℝ} (hα : 0 < α) (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) (j : ℕ) :
    let it := observableBisectionIter f X₀ p R α (-polyBallBound p R) (polyBallBound p R) j
    0 < observableReachabilityLP f X₀ p R α it.1 ∧
      it.1 ≤ observableExtremeValue f X₀ p ∧ observableExtremeValue f X₀ p ≤ it.2 := by
  induction j with
  | zero =>
    have hb := observableExtremeValue_mem_Icc_polyBallBound hX₀ p hconf
    refine ⟨?_, hb.1, hb.2⟩
    change 0 < observableReachabilityLP f X₀ p R α (-polyBallBound p R)
    rw [observableReachabilityLP_neg_polyBallBound_eq_one hX₀ p hα hconf]; exact zero_lt_one
  | succ j ih =>
    have hbr := observableBisectionStep_preserves_bracket hX₀ p hα hconf ih.2.1 ih.2.2
    refine ⟨?_, hbr.1, hbr.2.1⟩
    rw [observableBisectionIter_succ, observableBisectionStep_def]; dsimp only
    split_ifs with hmid
    · exact hmid
    · exact ih.1

/-- **Convergence of Observable Bisection**: under `0 < α`, nonempty `X₀`, and norm confinement,
bisection initialized on `[-polyBallBound p R, polyBallBound p R]` produces monotone lower and
antitone upper sequences of width `(2 * polyBallBound p R) / 2^j` converging to
`observableExtremeValue f X₀ p`, with every upper iterate bounding `p(x(t))` along all admissible
trajectories. -/
theorem observableBisection_convergence {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) (p : MvPolynomial (Fin n) ℝ)
    {R α : ℝ} (hα : 0 < α) (hconf : ∀ τ γ, IsFiniteTrajectory f X₀ τ γ → ‖γ τ‖ ≤ R) :
    let iter := observableBisectionIter f X₀ p R α (-polyBallBound p R) (polyBallBound p R)
    Monotone (fun j ↦ (iter j).1) ∧ Antitone (fun j ↦ (iter j).2) ∧
      (∀ j, (iter j).2 - (iter j).1 = (2 * polyBallBound p R) / (2 : ℝ) ^ j) ∧
      (∀ j, 0 < observableReachabilityLP f X₀ p R α (iter j).1 ∧
        (iter j).1 ≤ observableExtremeValue f X₀ p ∧
        observableExtremeValue f X₀ p ≤ (iter j).2) ∧
      Tendsto (fun j ↦ (iter j).1) atTop (𝓝 (observableExtremeValue f X₀ p)) ∧
      Tendsto (fun j ↦ (iter j).2) atTop (𝓝 (observableExtremeValue f X₀ p)) ∧
      ∀ j τ x, IsAdmissibleTrajectory Set.univ X₀ (evalPolyField f) τ x →
        ∀ t ∈ timeInterval τ, evalEuclid p (x t) ≤ (iter j).2 := by
  let iter := observableBisectionIter f X₀ p R α (-polyBallBound p R) (polyBallBound p R)
  have hinv := observableBisectionIter_invariants hX₀ p hα hconf
  have hstep (j : ℕ) :=
    observableBisectionStep_preserves_bracket hX₀ p hα hconf (hinv j).2.1 (hinv j).2.2
  have hwidth : ∀ j, (iter j).2 - (iter j).1 = (2 * polyBallBound p R) / (2 : ℝ) ^ j := fun j ↦ by
    have hsub := observableBisectionIter_sub f X₀ p R α (-polyBallBound p R) (polyBallBound p R) j
    rwa [show polyBallBound p R - -polyBallBound p R = 2 * polyBallBound p R by ring] at hsub
  have hw0 : Tendsto (fun j : ℕ ↦ (2 * polyBallBound p R) / (2 : ℝ) ^ j) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using hpow.const_mul (2 * polyBallBound p R)
  have htend_fst : Tendsto (fun j ↦ (iter j).1) atTop (𝓝 (observableExtremeValue f X₀ p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := observableExtremeValue f X₀ p)).sub hw0)
      tendsto_const_nhds (fun j ↦ by linarith [hwidth j, (hinv j).2.2]) (fun j ↦ (hinv j).2.1)
  have htend_snd : Tendsto (fun j ↦ (iter j).2) atTop (𝓝 (observableExtremeValue f X₀ p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := observableExtremeValue f X₀ p)).add hw0)
      (fun j ↦ (hinv j).2.2) (fun j ↦ by linarith [hwidth j, (hinv j).2.1])
  exact ⟨monotone_nat_of_le_succ fun j ↦ (hstep j).2.2.1,
    antitone_nat_of_succ_le fun j ↦ (hstep j).2.2.2, hwidth, hinv, htend_fst, htend_snd,
    fun j _ _ hx _ ht ↦
      (le_observableExtremeValue_of_admissible p hconf hx ht).trans (hinv j).2.2⟩

end Papers.arxiv_2609_30821
