module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanyuan Cai, Emre Sahinoglu, Shahin
   Shahrampour, "Curvature-Independent Regret Bounds for Distributed Online Optimization on
   Hadamard Manifolds", arXiv:2609.13646 (v1), https://arxiv.org/abs/2609.13646. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13646.ProblemSetup

import Mathlib.Algebra.Order.Chebyshev

/-!
# Regret Decomposition and Curvature-Independent Network Error

This module formalizes the static regret decomposition and the curvature-independent network
error analysis for Distributed Riemannian Online Gradient Descent (D-ROGD) from
`paper.tex` (`arXiv:2609.13646v1`), under standard Lean axioms:

1. **Regret decomposition**: splitting `staticRegret` into the network disagreement error term
   `networkErrorTerm` and the local optimization error term `optimizationErrorTerm`
   (`staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm`).
2. **Curvature-independent network error**: bounding the cumulative agent disagreement
   $\frac{1}{n} \sum_{t=1}^T \sum_{i=1}^n d(x_{i,t}, \bar{x}_t)$ in terms of the Lipschitz
   constant $L$, the spectral gap $1 - \sigma_2(W)$, and the step sizes $\eta_k$
   (`network_error_dist_bound`).
3. **Network error objective bound**: deriving the cumulative objective disagreement bound on
   `networkErrorTerm` (`networkErrorTerm_le`).

## Main declarations

- `Papers.arxiv_2609_13646.networkErrorTerm`,
  `Papers.arxiv_2609_13646.optimizationErrorTerm`,
  `Papers.arxiv_2609_13646.staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm`.
- `Papers.arxiv_2609_13646.network_error_dist_bound`,
  `Papers.arxiv_2609_13646.networkErrorTerm_le`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2609.13646v1`):

- : `networkErrorTerm`, `optimizationErrorTerm`,
  `staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm`.
- , : `network_error_dist_bound`.
- : `networkErrorTerm_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13646

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

/-! ### 1. Regret Decomposition -/

section RegretDecomposition

variable {M : Type*}

/-- The **network error term** in the static regret decomposition:
$\mathrm{(I)} := \frac{1}{n} \sum_{i=1}^n \sum_{t=1}^T
\bigl(f_t(x_{i,t}) - f_{i,t}(x_{i,t})\bigr)$. -/
noncomputable def networkErrorTerm {n : ℕ} (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M)
    (T : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, (globalLoss f t (x i t) - f i t (x i t))

/-- Definitional unfolding identity for `networkErrorTerm`. -/
theorem networkErrorTerm_def {n : ℕ} (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M) (T : ℕ) :
    networkErrorTerm f x T =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T,
        (globalLoss f t (x i t) - f i t (x i t)) := by
  rw [networkErrorTerm]

/-- The **optimization error term** in the static regret decomposition:
$\mathrm{(II)} := \frac{1}{n} \sum_{i=1}^n \sum_{t=1}^T f_{i,t}(x_{i,t}) -
\sum_{t=1}^T f_t(x^\ast)$. -/
noncomputable def optimizationErrorTerm {n : ℕ} (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M)
    (xStar : M) (T : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, f i t (x i t) -
    ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar

/-- Definitional unfolding identity for `optimizationErrorTerm`. -/
theorem optimizationErrorTerm_def {n : ℕ} (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M)
    (xStar : M) (T : ℕ) :
    optimizationErrorTerm f x xStar T =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, f i t (x i t) -
        ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar := by
  rw [optimizationErrorTerm]

/-- Static regret decomposes into the sum of the network error term and the optimization error
term: $\mathrm{Reg}(T) = \mathrm{(I)} + \mathrm{(II)}$. -/
theorem staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm {n : ℕ}
    (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M) (xStar : M) (T : ℕ) :
    staticRegret f x xStar T = networkErrorTerm f x T + optimizationErrorTerm f x xStar T := by
  rw [staticRegret_def, networkErrorTerm_def, optimizationErrorTerm_def]
  have hsum :
      ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, (globalLoss f t (x i t) - f i t (x i t)) =
        (∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, globalLoss f t (x i t)) -
          ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, f i t (x i t) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsum, mul_sub]
  ring

end RegretDecomposition

/-! ### 2. Curvature-Independent Network Error -/

section NetworkError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem frechetVariance_nonneg {n : ℕ} [NeZero n] (z : Fin n → M) :
    0 ≤ Optimization.frechetVariance z := by
  rw [Optimization.frechetVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem frechetVariance_const (hM : RiemannianGeometry.IsHadamardManifold I M)
    {n : ℕ} [NeZero n] (p : M) :
    Optimization.frechetVariance (fun _ : Fin n ↦ p) = 0 := by
  refine le_antisymm ?_ (frechetVariance_nonneg _)
  have hle := Optimization.frechetVariance_le_average_dist_sq hM p (fun _ : Fin n ↦ p)
  simpa only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] using hle

private theorem average_dist_le_sqrt_frechetVariance {n : ℕ} [NeZero n] (z : Fin n → M) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, dist (z i) (Optimization.frechetMean z) ≤
      √(Optimization.frechetVariance z) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcs :
      (∑ i : Fin n, dist (z i) (Optimization.frechetMean z)) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, dist (Optimization.frechetMean z) (z i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun i : Fin n ↦ dist (z i) (Optimization.frechetMean z))
    simpa only [Finset.card_univ, Fintype.card_fin, dist_comm] using h
  have hsq :
      ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (z i) (Optimization.frechetMean z)) ^ 2 ≤
        Optimization.frechetVariance z := by
    rw [Optimization.frechetVariance_def, mul_pow, inv_pow]
    calc ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, dist (z i) (Optimization.frechetMean z)) ^ 2
        ≤ ((n : ℝ) ^ 2)⁻¹ *
            ((n : ℝ) * ∑ i : Fin n, dist (Optimization.frechetMean z) (z i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, dist (Optimization.frechetMean z) (z i) ^ 2 := by
          field_simp [hn_pos.ne']
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, dist (z i) (Optimization.frechetMean z) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, dist (z i) (Optimization.frechetMean z)
      = √(((n : ℝ)⁻¹ * ∑ i : Fin n, dist (z i) (Optimization.frechetMean z)) ^ 2) :=
        (Real.sqrt_sq hnonneg).symm
    _ ≤ √(Optimization.frechetVariance z) := Real.sqrt_le_sqrt hsq

private theorem sqrt_frechetVariance_step
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 ≤ μ) {η : ℕ → ℝ} {x₁ : M} {x y : Fin n → ℕ → M}
    {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (hηt : 0 ≤ η t) :
    √(Optimization.frechetVariance (fun i ↦ x i (t + 1))) ≤
      NetworkAssumptions.sigmaTwo W * √(Optimization.frechetVariance (fun i ↦ x i t)) +
        NetworkAssumptions.sigmaTwo W * L * η t := by
  set σ : ℝ := NetworkAssumptions.sigmaTwo W
  have hσ_nonneg : 0 ≤ σ := NetworkAssumptions.sigmaTwo_nonneg W
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcons : (fun i : Fin n ↦ x i (t + 1)) =
      fun i ↦ Optimization.weightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1)) :=
    funext fun i ↦ hrun.consensus_step i t ht
  have hcontr :
      Optimization.frechetVariance (fun i ↦ x i (t + 1)) ≤
        σ ^ 2 * Optimization.frechetVariance (fun j ↦ y j (t + 1)) := by
    rw [hcons]
    dsimp only [σ]
    rw [NetworkAssumptions.sigmaTwo_def]
    exact Optimization.frechetVariance_weightedFrechetMean_le_sq_mul hM hW.symm
      hW.doublyStochastic (fun j ↦ y j (t + 1))
  have hsqrt_contr :
      √(Optimization.frechetVariance (fun i ↦ x i (t + 1))) ≤
        σ * √(Optimization.frechetVariance (fun j ↦ y j (t + 1))) := by
    calc √(Optimization.frechetVariance (fun i ↦ x i (t + 1)))
        ≤ √(σ ^ 2 * Optimization.frechetVariance (fun j ↦ y j (t + 1))) :=
          Real.sqrt_le_sqrt hcontr
      _ = √(σ ^ 2) * √(Optimization.frechetVariance (fun j ↦ y j (t + 1))) :=
          Real.sqrt_mul (sq_nonneg σ) _
      _ = σ * √(Optimization.frechetVariance (fun j ↦ y j (t + 1))) := by
          rw [Real.sqrt_sq hσ_nonneg]
  set xBar : M := Optimization.frechetMean (fun j ↦ x j t)
  have hvar_y :
      Optimization.frechetVariance (fun j ↦ y j (t + 1)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, dist xBar (y i (t + 1)) ^ 2 :=
    Optimization.frechetVariance_le_average_dist_sq hM xBar (fun j ↦ y j (t + 1))
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ dist xBar (y i (t + 1)))
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ dist xBar (x i t))
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ dist (x i t) (y i (t + 1)))
  have hu_le_vw : ‖u‖ ≤ ‖v + w‖ := by
    have hsq : ‖u‖ ^ 2 ≤ ‖v + w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change |dist xBar (y i (t + 1))| ^ 2 ≤ |dist xBar (x i t) + dist (x i t) (y i (t + 1))| ^ 2
      rw [sq_abs, sq_abs]
      exact pow_le_pow_left₀ dist_nonneg (dist_triangle xBar (x i t) (y i (t + 1))) 2
    exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg (v + w))).mp hsq
  have htri_norm : ‖u‖ ≤ ‖v‖ + ‖w‖ := hu_le_vw.trans (norm_add_le v w)
  have hv_eq : √((n : ℝ)⁻¹) * ‖v‖ = √(Optimization.frechetVariance (fun i ↦ x i t)) := by
    have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin n, dist xBar (x i t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖dist xBar (x i t)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
    calc √((n : ℝ)⁻¹) * ‖v‖
        = √((n : ℝ)⁻¹) * √(‖v‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg v)]
      _ = √((n : ℝ)⁻¹ * ‖v‖ ^ 2) := (Real.sqrt_mul (inv_nonneg.mpr hn_pos.le) _).symm
      _ = √(Optimization.frechetVariance (fun i ↦ x i t)) := by
          rw [hv_sq, Optimization.frechetVariance_def]
  have hw_le : √((n : ℝ)⁻¹) * ‖w‖ ≤ L * η t := by
    have hw_sq : ‖w‖ ^ 2 ≤ (n : ℝ) * (L * η t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖w i‖ ^ 2
          = ∑ i : Fin n, dist (x i t) (y i (t + 1)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ‖dist (x i t) (y i (t + 1))‖ ^ 2 = _
            rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i : Fin n, (L * η t) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ dist_nonneg (hrun.dist_step_le hW hf hμ hηt ht) 2
        _ = (n : ℝ) * (L * η t) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hprod_sq : ((n : ℝ)⁻¹ * ‖w‖ ^ 2) ≤ (L * η t) ^ 2 := by
      calc (n : ℝ)⁻¹ * ‖w‖ ^ 2 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * η t) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq (inv_nonneg.mpr hn_pos.le)
        _ = (L * η t) ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    calc √((n : ℝ)⁻¹) * ‖w‖
        = √((n : ℝ)⁻¹) * √(‖w‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg w)]
      _ = √((n : ℝ)⁻¹ * ‖w‖ ^ 2) := (Real.sqrt_mul (inv_nonneg.mpr hn_pos.le) _).symm
      _ ≤ √((L * η t) ^ 2) := Real.sqrt_le_sqrt hprod_sq
      _ = L * η t := Real.sqrt_sq (mul_nonneg hf.lipschitz_nonneg hηt)
  have hu_eq :
      √((n : ℝ)⁻¹ * ∑ i : Fin n, dist xBar (y i (t + 1)) ^ 2) = √((n : ℝ)⁻¹) * ‖u‖ := by
    have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin n, dist xBar (y i (t + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖dist xBar (y i (t + 1))‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
    rw [← hu_sq, Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_sq (norm_nonneg u)]
  have hsqrt_y :
      √(Optimization.frechetVariance (fun j ↦ y j (t + 1))) ≤
        √(Optimization.frechetVariance (fun i ↦ x i t)) + L * η t := by
    calc √(Optimization.frechetVariance (fun j ↦ y j (t + 1)))
        ≤ √((n : ℝ)⁻¹ * ∑ i : Fin n, dist xBar (y i (t + 1)) ^ 2) := Real.sqrt_le_sqrt hvar_y
      _ = √((n : ℝ)⁻¹) * ‖u‖ := hu_eq
      _ ≤ √((n : ℝ)⁻¹) * (‖v‖ + ‖w‖) :=
          mul_le_mul_of_nonneg_left htri_norm (Real.sqrt_nonneg _)
      _ = √((n : ℝ)⁻¹) * ‖v‖ + √((n : ℝ)⁻¹) * ‖w‖ := mul_add _ _ _
      _ ≤ √(Optimization.frechetVariance (fun i ↦ x i t)) + L * η t := by
          rw [hv_eq]
          gcongr
  calc √(Optimization.frechetVariance (fun i ↦ x i (t + 1)))
      ≤ σ * √(Optimization.frechetVariance (fun j ↦ y j (t + 1))) := hsqrt_contr
    _ ≤ σ * (√(Optimization.frechetVariance (fun i ↦ x i t)) + L * η t) :=
        mul_le_mul_of_nonneg_left hsqrt_y hσ_nonneg
    _ = σ * √(Optimization.frechetVariance (fun i ↦ x i t)) + σ * L * η t := by ring

private theorem sqrt_frechetVariance_le_sum
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 ≤ μ) {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    √(Optimization.frechetVariance (fun i ↦ x i t)) ≤
      L * ∑ k ∈ Finset.Icc 1 (t - 1), NetworkAssumptions.sigmaTwo W ^ (t - k) * η k := by
  induction t, ht1 using Nat.le_induction with
  | base =>
      have hx1 : (fun i : Fin n ↦ x i 1) = fun _ : Fin n ↦ x₁ := funext hrun.init_eq
      rw [hx1, frechetVariance_const hM x₁, Real.sqrt_zero]
      simp
  | succ t ht1 ih =>
      have ht_mem : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, Nat.le_of_succ_le htT⟩
      have iht := ih (Nat.le_of_succ_le htT)
      have hstep := sqrt_frechetVariance_step hM hX hW hf hμ hrun ht_mem (hη t ht_mem)
      set σ : ℝ := NetworkAssumptions.sigmaTwo W
      have hσ_nonneg : 0 ≤ σ := NetworkAssumptions.sigmaTwo_nonneg W
      have hpow_shift :
          ∑ k ∈ Finset.Icc 1 (t - 1), σ * (σ ^ (t - k) * η k) =
            ∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t + 1 - k) * η k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hkt : t + 1 - k = t - k + 1 := by omega
        rw [hkt, pow_succ', mul_assoc]
      have hsum_split :
          ∑ k ∈ Finset.Icc 1 t, σ ^ (t + 1 - k) * η k =
            (∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t + 1 - k) * η k) + σ * η t := by
        have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have ht_not_mem : t ∉ Finset.Icc 1 (t - 1) := by
          simp only [Finset.mem_Icc, not_and]
          intro _
          omega
        rw [hIcc, Finset.sum_insert ht_not_mem, add_comm]
        simp only [Nat.add_sub_cancel_left, pow_one]
      calc √(Optimization.frechetVariance (fun i ↦ x i (t + 1)))
          ≤ σ * √(Optimization.frechetVariance (fun i ↦ x i t)) + σ * L * η t := hstep
        _ ≤ σ * (L * ∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t - k) * η k) + σ * L * η t := by
            gcongr
        _ = L * ((∑ k ∈ Finset.Icc 1 (t - 1), σ * (σ ^ (t - k) * η k)) + σ * η t) := by
            simp only [mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ by ring
            · ring
        _ = L * ∑ k ∈ Finset.Icc 1 ((t + 1) - 1), σ ^ ((t + 1) - k) * η k := by
            rw [hpow_shift, ← hsum_split, Nat.add_sub_cancel]

private theorem sum_pow_Icc_le {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_lt : σ < 1) (k T : ℕ) :
    ∑ t ∈ Finset.Icc (k + 1) T, σ ^ (t - k) ≤ σ / (1 - σ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ_lt
  have hshift :
      ∑ t ∈ Finset.Icc (k + 1) T, σ ^ (t - k) = ∑ m ∈ Finset.range (T - k), σ ^ (m + 1) := by
    have hIcc : Finset.Icc (k + 1) T = Finset.Ico (k + 1) (T + 1) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hsub : T + 1 - (k + 1) = T - k := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    omega
  rw [hshift]
  refine (le_div_iff₀' h1σ).mpr ?_
  have htele :
      (1 - σ) * ∑ m ∈ Finset.range (T - k), σ ^ (m + 1) = σ - σ ^ (T - k + 1) := by
    rw [Finset.mul_sum]
    have hterm :
        ∑ m ∈ Finset.range (T - k), (1 - σ) * σ ^ (m + 1) =
          ∑ m ∈ Finset.range (T - k), (σ ^ (m + 1) - σ ^ (m + 2)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hterm]
    have hs := Finset.sum_range_sub' (fun m ↦ σ ^ (m + 1)) (T - k)
    simpa only [zero_add, pow_one] using hs
  rw [htele]
  linarith [pow_nonneg hσ_nonneg (T - k + 1)]

/-- **Curvature-independent network error**: under the feasible-set, network, and local loss
assumptions, for any nonnegative step-size sequence $\eta_t$, the iterates of D-ROGD satisfy
$\frac{1}{n} \sum_{t=1}^T \sum_{i=1}^n d(x_{i,t}, \bar{x}_t) \le
\frac{L \sigma_2(W)}{1 - \sigma_2(W)} \sum_{k=1}^{T-1} \eta_k$. -/
theorem network_error_dist_bound
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 ≤ μ) {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
        dist (x i t) (Optimization.frechetMean (fun j ↦ x j t)) ≤
      (L * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W)) *
        ∑ k ∈ Finset.Icc 1 (T - 1), η k := by
  set σ : ℝ := NetworkAssumptions.sigmaTwo W
  have hσ_nonneg : 0 ≤ σ := NetworkAssumptions.sigmaTwo_nonneg W
  have hσ_lt : σ < 1 := hW.sigmaTwo_lt_one
  have h1 :
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
          dist (x i t) (Optimization.frechetMean (fun j ↦ x j t)) ≤
        L * ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t - k) * η k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_Icc.mp ht
    exact (average_dist_le_sqrt_frechetVariance (fun j ↦ x j t)).trans
      (sqrt_frechetVariance_le_sum hM hX hW hf hμ hη hrun ht'.1 ht'.2)
  have hswap :
      ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t - k) * η k =
        ∑ k ∈ Finset.Icc 1 (T - 1), (∑ t ∈ Finset.Icc (k + 1) T, σ ^ (t - k)) * η k := by
    have hinner : ∀ t ∈ Finset.Icc 1 T,
        ∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t - k) * η k =
          ∑ k ∈ Finset.Icc 1 (T - 1), if k < t then σ ^ (t - k) * η k else 0 := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  have hgeom :
      ∑ k ∈ Finset.Icc 1 (T - 1), (∑ t ∈ Finset.Icc (k + 1) T, σ ^ (t - k)) * η k ≤
        (σ / (1 - σ)) * ∑ k ∈ Finset.Icc 1 (T - 1), η k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkT : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
    exact mul_le_mul_of_nonneg_right (sum_pow_Icc_le hσ_nonneg hσ_lt k T) (hη k hkT)
  calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
          dist (x i t) (Optimization.frechetMean (fun j ↦ x j t))
      ≤ L * ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 (t - 1), σ ^ (t - k) * η k := h1
    _ = L * ∑ k ∈ Finset.Icc 1 (T - 1), (∑ t ∈ Finset.Icc (k + 1) T, σ ^ (t - k)) * η k := by
        rw [hswap]
    _ ≤ L * ((σ / (1 - σ)) * ∑ k ∈ Finset.Icc 1 (T - 1), η k) :=
        mul_le_mul_of_nonneg_left hgeom hf.lipschitz_nonneg
    _ = (L * σ / (1 - σ)) * ∑ k ∈ Finset.Icc 1 (T - 1), η k := by ring

end NetworkError

/-! ### 3. Network Error Objective Bound -/

section NetworkErrorObjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Network error objective bound**: under the feasible-set, network, and local loss
assumptions, for any nonnegative step-size sequence $\eta_t$, the network error term in the
regret decomposition satisfies
$\mathrm{networkErrorTerm}\, f\, x\, T \le
\frac{2 L^2 \sigma_2(W)}{1 - \sigma_2(W)} \sum_{t=1}^{T-1} \eta_t$. -/
theorem networkErrorTerm_le
    (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : NetworkAssumptions W)
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {μ : ℝ} (hμ : 0 ≤ μ) {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) :
    networkErrorTerm f x T ≤
      (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W)) *
        ∑ t ∈ Finset.Icc 1 (T - 1), η t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hw_nonneg : ∀ _ : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hsub : X ⊆ thickeningSet X r := subset_thickeningSet hf.radius_pos.le
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin n, (globalLoss f t (x i t) - f i t (x i t)) ≤
        ∑ i : Fin n, 2 * L * dist (x i t) (Optimization.frechetMean (fun j ↦ x j t)) := by
    intro t ht
    set xBar : M := Optimization.frechetMean (fun j ↦ x j t)
    have ht_succ : t ∈ Finset.Icc 1 (T + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ T) ht
    have hx_mem : ∀ i : Fin n, x i t ∈ X := fun i ↦ hrun.x_mem hW ht_succ
    have hxBar_mem : xBar ∈ X := by
      dsimp only [xBar]
      rw [Optimization.frechetMean_def]
      exact Optimization.weightedFrechetMean_mem_of_isGeodesicallyConvex hM hw_nonneg hw_sum
        hX.isClosed hX.geodesicallyConvex hx_mem
    have hxBar_thick : xBar ∈ thickeningSet X r := hsub hxBar_mem
    have hzero : ∑ i : Fin n, (globalLoss f t xBar - f i t xBar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        globalLoss_def, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, sub_self]
    have hsplit :
        ∑ i : Fin n, (globalLoss f t (x i t) - f i t (x i t)) =
          ∑ i : Fin n,
            ((globalLoss f t (x i t) - globalLoss f t xBar) +
              (f i t xBar - f i t (x i t))) := by
      have h1 :
          ∑ i : Fin n, (globalLoss f t (x i t) - f i t (x i t)) =
            ∑ i : Fin n,
              ((globalLoss f t (x i t) - globalLoss f t xBar) +
                (globalLoss f t xBar - f i t xBar) +
                (f i t xBar - f i t (x i t))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h1]
      simp only [Finset.sum_add_distrib, hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hx_thick : x i t ∈ thickeningSet X r := hsub (hx_mem i)
    have hg_le : globalLoss f t (x i t) - globalLoss f t xBar ≤ L * dist (x i t) xBar :=
      (le_abs_self _).trans (hf.globalLoss_sub_abs_le ht hx_thick hxBar_thick)
    have hf_le : f i t xBar - f i t (x i t) ≤ L * dist (x i t) xBar := by
      rw [dist_comm (x i t) xBar]
      exact (le_abs_self _).trans (hf.dist_sub_abs_le ht hxBar_thick hx_thick)
    linarith
  have hobj_le :
      networkErrorTerm f x T ≤
        (2 * L) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
          dist (x i t) (Optimization.frechetMean (fun j ↦ x j t))) := by
    rw [networkErrorTerm_def, Finset.sum_comm]
    calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
            (globalLoss f t (x i t) - f i t (x i t))
        ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
            (2 * L * dist (x i t) (Optimization.frechetMean (fun j ↦ x j t))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hround) (inv_nonneg.mpr hn_pos.le)
      _ = (2 * L) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
            dist (x i t) (Optimization.frechetMean (fun j ↦ x j t))) := by
          simp only [← Finset.mul_sum]
          ring
  have hdist := network_error_dist_bound hM hX hW hf hμ hη hrun
  calc networkErrorTerm f x T
      ≤ (2 * L) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin n,
          dist (x i t) (Optimization.frechetMean (fun j ↦ x j t))) := hobj_le
    _ ≤ (2 * L) *
          ((L * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W)) *
            ∑ t ∈ Finset.Icc 1 (T - 1), η t) :=
        mul_le_mul_of_nonneg_left hdist (by linarith [hf.lipschitz_nonneg])
    _ = (2 * L ^ 2 * NetworkAssumptions.sigmaTwo W / (1 - NetworkAssumptions.sigmaTwo W)) *
          ∑ t ∈ Finset.Icc 1 (T - 1), η t := by ring

end NetworkErrorObjective

end Papers.arxiv_2609_13646

end
