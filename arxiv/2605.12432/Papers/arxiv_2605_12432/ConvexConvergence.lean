module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trang H. Tran, Luis Nunes Vicente,
   "Stochastic block coordinate and function alternation for multi-objective optimization and
   learning", arXiv:2605.12432 (v1), https://arxiv.org/abs/2605.12432. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12432.StepDisplacement
public import Papers.arxiv_2605_12432.IterateIntegrability

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Convergence Analysis (Theorem 3.2)

This module formalizes the convex convergence analysis (Section 3.2 and Appendix C) of
Trang H. Tran and Luis Nunes Vicente, *Stochastic block coordinate and function alternation for
multi-objective optimization and learning* (`arXiv:2605.12432v1`), under standard Lean axioms:

- **Single inner-step squared-distance bound** (`convex_step_sq_dist_bound_on`): deriving
  `𝔼[‖x^{t,i,j+1} - x*‖²] ≤ 𝔼[‖x^{t,i,j} - x*‖²] - 2 α_t 𝔼[⟪U_b†(x^{t,i,j} - x*),`
  `U_b† ∇f_{π(j)}(x^{t,i,j})⟫] + α_t² σ²` from Assumption 3.2 and Lemma A.1.
- **Appendix C inner-product discrepancy bound** (`convexGradDiscrepancy`,
  `convex_inner_product_error_bound_on`): bounding the deviation `𝔼[B^t]` between the outer
  inner product `p ⟪x^{t,0,0} - x*, ∇F_m(x^{t,0,0})⟫` and the double sum of blockwise inner
  products at intermediate iterates `x^{t,i,j}` by `(1/2) |α_t| σ (Δ L + σ) s² p²`.
- **Outer-loop recursions** (`convex_outer_inner_product_recursion_on`,
  `convex_outer_gap_recursion_on`): establishing the one-cycle distance-to-minimizer recursions
  first in gradient inner-product form and then in objective-gap form via convexity of `F_m`.
- **Theorem 3.2 (`\label{thm:convex}`, `thm_convex_on`, `thm_convex`)**: proving that for
  `α_t = 1 / √T` and `x̄ = (1 / T) ∑_{t=0}^{T-1} x^{t,0,0}`,
  `𝔼[F_m(x̄) - F_m(x*)] ≤ (𝔼[‖x₀ - x*‖²] + s p σ (σ + (Δ L + σ) s p)) / (2 p √T)` via
  Jensen's inequality, together with GLB specialization (`thm_convex_of_isGLB`), deterministic
  initialization (`thm_convex_deterministic_init`), and Pareto efficiency of `x*`
  (`isEfficient_minimizer_of_hasConvexBoundedIterates`).

## Main declarations

- `Papers.arxiv_2605_12432.convex_step_sq_dist_bound_on`
- `Papers.arxiv_2605_12432.convexGradDiscrepancy`,
  `Papers.arxiv_2605_12432.convexGradDiscrepancy_def`,
  `Papers.arxiv_2605_12432.convex_inner_product_error_bound_on`
- `Papers.arxiv_2605_12432.convex_outer_inner_product_recursion_on`,
  `Papers.arxiv_2605_12432.convex_outer_gap_recursion_on`
- `Papers.arxiv_2605_12432.thm_convex_on`, `Papers.arxiv_2605_12432.thm_convex`,
  `Papers.arxiv_2605_12432.thm_convex_of_isGLB`,
  `Papers.arxiv_2605_12432.thm_convex_deterministic_init`,
  `Papers.arxiv_2605_12432.isEfficient_minimizer_of_hasConvexBoundedIterates`

## Source correspondence

- Section 3.2 (`\label{assump:convex}`, lines 462–516) and Appendix C
  (`\label{sec:convex}`, lines 910–1000).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

/-! ### Measurability, Lipschitz gradient, and integrability helpers -/

section Helpers

private lemma lipschitz_weightedSumGrad {n q : ℕ} (m : Fin q → ℕ) {L : ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L)
    (hgrad : ∀ k : Fin q, ∀ x y : EuclideanSpace ℝ (Fin n), ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖weightedSumGrad m gradF x - weightedSumGrad m gradF y‖ ≤ L * ‖x - y‖ := by
  set S : ℝ := ∑ r : Fin q, (m r : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ Nat.cast_nonneg _
  have hw_nn : ∀ k : Fin q, 0 ≤ (m k : ℝ) / S := fun k ↦ div_nonneg (Nat.cast_nonneg _) hS_nn
  have hsum_le_one : ∑ k : Fin q, (m k : ℝ) / S ≤ 1 := by
    rw [← Finset.sum_div]
    by_cases hS0 : S = 0
    · simp [hS0]
    · rw [div_self hS0]
  have hdiff :
      weightedSumGrad m gradF x - weightedSumGrad m gradF y =
        ∑ k : Fin q, ((m k : ℝ) / S) • (gradF k x - gradF k y) := by
    simp only [weightedSumGrad_def, S, ← Finset.sum_sub_distrib, smul_sub]
  calc ‖weightedSumGrad m gradF x - weightedSumGrad m gradF y‖
      = ‖∑ k : Fin q, ((m k : ℝ) / S) • (gradF k x - gradF k y)‖ := by rw [hdiff]
    _ ≤ ∑ k : Fin q, ‖((m k : ℝ) / S) • (gradF k x - gradF k y)‖ := norm_sum_le _ _
    _ = ∑ k : Fin q, ((m k : ℝ) / S) * ‖gradF k x - gradF k y‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nn k)]
    _ ≤ ∑ k : Fin q, ((m k : ℝ) / S) * (L * ‖x - y‖) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hgrad k x y) (hw_nn k)
    _ = (∑ k : Fin q, (m k : ℝ) / S) * (L * ‖x - y‖) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right hsum_le_one (mul_nonneg hL (norm_nonneg _))
    _ = L * ‖x - y‖ := one_mul _

private lemma continuous_of_lipschitz_diff {n : ℕ} {L : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hL : 0 ≤ L)
    (hφ : ∀ x y : EuclideanSpace ℝ (Fin n), ‖φ x - φ y‖ ≤ L * ‖x - y‖) :
    Continuous φ := by
  have hlip : LipschitzWith (Real.toNNReal L) φ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hφ x y
  exact hlip.continuous

private lemma integrable_norm_sq_sub_step_at {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (xStar : EuclideanSpace ℝ (Fin n)) {t i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (hint : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        xStar‖ ^ 2) P) :
    Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        xStar‖ ^ 2) P := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hsm1 : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        xStar) :=
    ((stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono
      (ℱ.le _)).sub stronglyMeasurable_const
  have hdiff_sq_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2) P := by
    have hg := (integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hj
      hx_in (π t ⟨i, hi⟩ ⟨j, hj⟩)).1
    have hdiff_sm : StronglyMeasurable (fun ω ↦
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) := by
      have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _)
      have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)).mono (ℱ.le _)
      exact h1.sub h0
    refine (hg.const_mul ((α t) ^ 2)).mono' (hdiff_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj
  refine ((hint.add hdiff_sq_int).const_mul 2).mono'
    (hsm1.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖_‖ ^ 2 ≤ 2 * (‖_‖ ^ 2 + ‖_‖ ^ 2)
  let X := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let X1 := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)
  have htri : ‖X1 - xStar‖ ≤ ‖X - xStar‖ + ‖X1 - X‖ := by
    simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub X1 X xStar
  have hsq : ‖X1 - xStar‖ ^ 2 ≤ (‖X - xStar‖ + ‖X1 - X‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (X1 - xStar)]) htri
  nlinarith [sq_nonneg (‖X - xStar‖ - ‖X1 - X‖)]

private lemma integrable_norm_sq_sub_at_outer_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ Δ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ) (hΔ : 0 ≤ Δ)
    (hx0_bd : ∀ᵐ ω ∂P,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ≤ Δ)
    (hx_in : ∀ i j : ℕ, i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∀ i : ℕ, i ≤ s → Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
        xStar‖ ^ 2) P) ∧
    (∀ i j : ℕ, i < s → j ≤ p → Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        xStar‖ ^ 2) P) := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hvalid0 : (0 < s ∧ 0 ≤ p) ∨ (0 = s ∧ 0 = 0) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exact Or.inr ⟨hs0.symm, rfl⟩
    · exact Or.inl ⟨hs_pos, Nat.zero_le p⟩
  have h0_sm : StronglyMeasurable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ^ 2) :=
    (((stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t 0 0 hvalid0).mono (ℱ.le _)).sub
      stronglyMeasurable_const).norm.pow 2
  have h0_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ^ 2) P := by
    refine (integrable_const (Δ ^ 2)).mono' h0_sm.aestronglyMeasurable ?_
    filter_upwards [hx0_bd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq₀ (norm_nonneg _) hΔ |>.mpr hω
  have hinner : ∀ i j : ℕ, i < s → j ≤ p →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 - xStar‖ ^ 2) P →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j - xStar‖ ^ 2) P := by
    intro i j hi hj hi0
    induction j with
    | zero => exact hi0
    | succ j ih =>
      have hjp : j < p := Nat.lt_of_succ_le hj
      exact integrable_norm_sq_sub_step_at hS BP hx₀ α σ_perm π hcond xStar hi hjp
        (hx_in i j hi hjp) (ih hjp.le)
  have hblock : ∀ i : ℕ, i ≤ s →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 - xStar‖ ^ 2) P := by
    intro i hi
    induction i with
    | zero => exact h0_int
    | succ i ih =>
      have his : i < s := Nat.lt_of_succ_le hi
      have heq : (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t (i + 1) 0 - xStar‖ ^ 2) =
          fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i p - xStar‖ ^ 2 := by
        ext ω
        rw [blockSmooIterate_succ_block BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t his]
      rw [heq]
      exact hinner i p his le_rfl (ih his.le)
  exact ⟨hblock, fun i j hi hj ↦ hinner i j hi hj (hblock i hi.le)⟩

private lemma integrable_inner_weightedSumGrad_at_outer {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (m : Fin q → ℕ) (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {Δ : ℝ}
    (hg_meas : ∀ k : Fin q, Measurable (Function.uncurry (g k)))
    (hξ_meas : ∀ (t' : ℕ) (i : Fin s) (j : Fin p),
      Measurable[ℱ (lexStepIndex s p t' i.1 j.1 + 1)] (ξ t' i j))
    (hL : 0 ≤ L)
    (hgrad : ∀ k : Fin q, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖)
    (xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ) (hΔ : 0 ≤ Δ)
    (hx0_bd : ∀ᵐ ω ∂P,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ≤ Δ) :
    Integrable (fun ω ↦
      ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar,
        weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ) P := by
  have hvalid0 : (0 < s ∧ 0 ≤ p) ∨ (0 = s ∧ 0 = 0) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exact Or.inr ⟨hs0.symm, rfl⟩
    · exact Or.inl ⟨hs_pos, Nat.zero_le p⟩
  have hX0_sm : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) :=
    (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas hξ_meas t 0 0
      hvalid0).mono (ℱ.le _)
  have hcont_wgrad : Continuous (weightedSumGrad m gradF) :=
    continuous_of_lipschitz_diff hL (lipschitz_weightedSumGrad m hL hgrad)
  have hsm : StronglyMeasurable (fun ω ↦
      ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar,
        weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ) :=
    (hX0_sm.sub stronglyMeasurable_const).inner (hcont_wgrad.comp_stronglyMeasurable hX0_sm)
  let C : ℝ := Δ * (L * Δ + ‖weightedSumGrad m gradF xStar‖)
  refine (integrable_const C).mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hx0_bd] with ω hω
  let X0 := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
  have hlip := lipschitz_weightedSumGrad m hL hgrad X0 xStar
  have hnorm_wgrad : ‖weightedSumGrad m gradF X0‖ ≤
      L * Δ + ‖weightedSumGrad m gradF xStar‖ := by
    have htri : ‖weightedSumGrad m gradF X0‖ ≤
        ‖weightedSumGrad m gradF X0 - weightedSumGrad m gradF xStar‖ +
          ‖weightedSumGrad m gradF xStar‖ := by
      calc ‖weightedSumGrad m gradF X0‖
          = ‖(weightedSumGrad m gradF X0 - weightedSumGrad m gradF xStar) +
              weightedSumGrad m gradF xStar‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [mul_le_mul_of_nonneg_left hω hL]
  have hcs : |⟪X0 - xStar, weightedSumGrad m gradF X0⟫_ℝ| ≤
      ‖X0 - xStar‖ * ‖weightedSumGrad m gradF X0‖ := abs_real_inner_le_norm _ _
  have hmul : ‖X0 - xStar‖ * ‖weightedSumGrad m gradF X0‖ ≤ C :=
    mul_le_mul hω hnorm_wgrad (norm_nonneg _) hΔ
  exact (Real.norm_eq_abs _).le.trans (hcs.trans hmul)

private lemma integrable_weightedSumObj_sub_at_outer {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (m : Fin q → ℕ) (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {Δ : ℝ}
    (hg_meas : ∀ k : Fin q, Measurable (Function.uncurry (g k)))
    (hξ_meas : ∀ (t' : ℕ) (i : Fin s) (j : Fin p),
      Measurable[ℱ (lexStepIndex s p t' i.1 j.1 + 1)] (ξ t' i j))
    (hL : 0 ≤ L) (hsmooth : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (weightedSumObj m f) Set.univ xStar)
    (t : ℕ) (hΔ : 0 ≤ Δ)
    (hx0_bd : ∀ᵐ ω ∂P,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ≤ Δ) :
    Integrable (fun ω ↦
      weightedSumObj m f
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) -
        weightedSumObj m f xStar) P := by
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL hsmooth
  have hvalid0 : (0 < s ∧ 0 ≤ p) ∨ (0 = s ∧ 0 = 0) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exact Or.inr ⟨hs0.symm, rfl⟩
    · exact Or.inl ⟨hs_pos, Nat.zero_le p⟩
  have hX0_sm : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) :=
    (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas hξ_meas t 0 0
      hvalid0).mono (ℱ.le _)
  have hsm : StronglyMeasurable (fun ω ↦
      weightedSumObj m f
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) -
        weightedSumObj m f xStar) :=
    (hF_smooth.continuous.comp_stronglyMeasurable hX0_sm).sub stronglyMeasurable_const
  refine (integrable_const (L / 2 * Δ ^ 2)).mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hx0_bd] with ω hω
  let X0 := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
  have hnn : 0 ≤ weightedSumObj m f X0 - weightedSumObj m f xStar :=
    sub_nonneg.mpr (hmin (Set.mem_univ X0))
  have hub := hF_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin X0
  have hsq : ‖X0 - xStar‖ ^ 2 ≤ Δ ^ 2 := sq_le_sq₀ (norm_nonneg _) hΔ |>.mpr hω
  rw [Real.norm_of_nonneg hnn]
  exact hub.trans (mul_le_mul_of_nonneg_left hsq (by linarith))

end Helpers

/-! ### Single inner-step bound and Appendix C gradient discrepancy -/

section SingleStepAndDiscrepancy

/-- **Single inner-step squared-distance bound (Appendix C, lines 916–926)**:
for any valid inner step `(t, i, j)` with `x^{t,i,j} ∈ S` a.s. and square-integrable distance
to `xStar`,
`𝔼[‖x^{t,i,j+1} - x*‖²] ≤ 𝔼[‖x^{t,i,j} - x*‖²] - 2 α_t 𝔼[⟪U_b†(x^{t,i,j} - x*),`
`U_b† ∇f_{π(j)}(x^{t,i,j})⟫] + α_t² σ²`. -/
theorem convex_step_sq_dist_bound_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (hx_sq : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        xStar‖ ^ 2) P) :
    (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        xStar‖ ^ 2 ∂P) ≤
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
          xStar‖ ^ 2 ∂P) -
        2 * α t * (∫ ω,
          ⟪BP.blockProj (σ_perm t ⟨i, hi⟩)
              (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
                xStar),
            BP.blockProj (σ_perm t ⟨i, hi⟩)
              (gradF (π t ⟨i, hi⟩ ⟨j, hj⟩)
                (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω)
                  t i j))⟫_ℝ ∂P) +
        (α t) ^ 2 * σ ^ 2 := by
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let X1 : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)
  let V : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X ω - xStar
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hV_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] V :=
    (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)).sub
      stronglyMeasurable_const
  have hs : 0 < s := Nat.zero_lt_of_lt hi
  have hp : 0 < p := Nat.zero_lt_of_lt hj
  have hce := condExp_inner_blockStep_ae_eq_on hS BP hx₀ α σ_perm π hcond hs hp t hi hj hx_in
    hV_sm hx_sq
  have hinner := integral_inner_blockStep_eq_on hS BP hx₀ α σ_perm π hcond hs hp t hi hj hx_in
    hV_sm hx_sq
  have hstep_bd := condExp_and_integral_norm_step_sq_le_on hS BP hx₀ α σ_perm π hcond t hi hj hx_in
  have hdiff_sq_int : Integrable (fun ω ↦ ‖X1 ω - X ω‖ ^ 2) P := by
    have hg := (integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hj
      hx_in (π t ⟨i, hi⟩ ⟨j, hj⟩)).1
    have hdiff_sm : StronglyMeasurable (fun ω ↦ X1 ω - X ω) := by
      have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _)
      have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)).mono (ℱ.le _)
      exact h1.sub h0
    refine (hg.const_mul ((α t) ^ 2)).mono' (hdiff_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj
  have hexpand : (fun ω ↦ ‖X1 ω - xStar‖ ^ 2) =
      fun ω ↦ ‖V ω‖ ^ 2 + 2 * ⟪V ω, X1 ω - X ω⟫_ℝ + ‖X1 ω - X ω‖ ^ 2 := by
    ext ω
    have hsub : X1 ω - xStar = V ω + (X1 ω - X ω) := by dsimp only [V]; abel
    rw [hsub, norm_add_sq_real]
  have hint_sum : Integrable (fun ω ↦ ‖V ω‖ ^ 2 + 2 * ⟪V ω, X1 ω - X ω⟫_ℝ) P :=
    hx_sq.add (hce.1.const_mul 2)
  have hint_eq : (∫ ω, ‖X1 ω - xStar‖ ^ 2 ∂P) =
      (∫ ω, ‖V ω‖ ^ 2 ∂P) + 2 * (∫ ω, ⟪V ω, X1 ω - X ω⟫_ℝ ∂P) +
        (∫ ω, ‖X1 ω - X ω‖ ^ 2 ∂P) := by
    rw [hexpand, integral_add hint_sum hdiff_sq_int, integral_add hx_sq (hce.1.const_mul 2),
      integral_const_mul]
  rw [hint_eq, hinner]
  linarith [hstep_bd.2]

/-- Appendix C inner-product discrepancy `B^t` (`main.tex:937-940`):
`|p ⟪x^{t,0,0} - x*, ∇F_m(x^{t,0,0})⟫ - ∑_{i,j} ⟪U_{σ_t(i)}†(x^{t,i,j} - x*),`
`U_{σ_t(i)}† ∇f_{π_{t,i}(j)}(x^{t,i,j})⟫|`. -/
noncomputable def convexGradDiscrepancy {n s q p : ℕ} {Ξ Ω : Type*}
    (BP : BlockPartition n s) (m : Fin q → ℕ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (xStar : EuclideanSpace ℝ (Fin n))
    (t : ℕ) (ω : Ω) : ℝ :=
  |(p : ℝ) * ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
      xStar,
    weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ -
    ∑ i : Fin s, ∑ j : Fin p,
      ⟪BP.blockProj (σ_perm t i)
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
            xStar),
        BP.blockProj (σ_perm t i)
          (gradF (π t i j)
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ|

/-- Definitional formula for `convexGradDiscrepancy`. -/
theorem convexGradDiscrepancy_def {n s q p : ℕ} {Ξ Ω : Type*}
    (BP : BlockPartition n s) (m : Fin q → ℕ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (xStar : EuclideanSpace ℝ (Fin n))
    (t : ℕ) :
    convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t = fun ω ↦
      |(p : ℝ) * ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
          xStar,
        weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ -
        ∑ i : Fin s, ∑ j : Fin p,
          ⟪BP.blockProj (σ_perm t i)
              (blockSmooIterate BP (x₀ ω) α σ_perm π g
                (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 - xStar),
            BP.blockProj (σ_perm t i)
              (gradF (π t i j)
                (blockSmooIterate BP (x₀ ω) α σ_perm π g
                  (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ| := by rfl

/-- Applied evaluation formula for `convexGradDiscrepancy`. -/
@[simp, grind =]
theorem convexGradDiscrepancy_apply {n s q p : ℕ} {Ξ Ω : Type*}
    (BP : BlockPartition n s) (m : Fin q → ℕ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (xStar : EuclideanSpace ℝ (Fin n))
    (t : ℕ) (ω : Ω) :
    convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω =
      |(p : ℝ) * ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
          xStar,
        weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ -
        ∑ i : Fin s, ∑ j : Fin p,
          ⟪BP.blockProj (σ_perm t i)
              (blockSmooIterate BP (x₀ ω) α σ_perm π g
                (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 - xStar),
            BP.blockProj (σ_perm t i)
              (gradF (π t i j)
                (blockSmooIterate BP (x₀ ω) α σ_perm π g
                  (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ| := by rfl

/-- **Appendix C discrepancy bound (`main.tex:937-970`)**: when `0 ≤ Δ`,
`‖x^{t,0,0} - x*‖ ≤ Δ` a.s., and inner iterates stay in `S` a.s., `convexGradDiscrepancy` is
integrable and `𝔼[B^t] ≤ (1/2) |α_t| σ (Δ L + σ) s² p²`. -/
theorem convex_inner_product_error_bound_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ Δ : ℝ}
    (hL : 0 ≤ L)
    (hgrad : ∀ k : Fin q, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖)
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i))
    (hΔ : 0 ≤ Δ)
    (hx0_bd : ∀ᵐ ω ∂P,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ≤ Δ)
    (hx_in : ∀ i j : ℕ, i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    Integrable (fun ω ↦ convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω) P ∧
      (∫ ω, convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω ∂P) ≤
        (1 / 2 : ℝ) * |α t| * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
  obtain ⟨hσ, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hvalid0 : (0 < s ∧ 0 ≤ p) ∨ (0 = s ∧ 0 = 0) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exact Or.inr ⟨hs0.symm, rfl⟩
    · exact Or.inl ⟨hs_pos, Nat.zero_le p⟩
  have hX0_sm : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) :=
    (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t 0 0 hvalid0).mono (ℱ.le _)
  have hX_sm : ∀ (i : Fin s) (j : Fin p), StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1) :=
    fun i j ↦ (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i.1 j.1 (Or.inl ⟨i.isLt, j.isLt.le⟩)).mono
      (ℱ.le _)
  have hcont_grad : ∀ k : Fin q, Continuous (gradF k) :=
    fun k ↦ continuous_of_lipschitz_diff hL (hgrad k)
  have hcont_wgrad : Continuous (weightedSumGrad m gradF) :=
    continuous_of_lipschitz_diff hL (lipschitz_weightedSumGrad m hL hgrad)
  have hdisc_sm : StronglyMeasurable (fun ω ↦
      convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω) := by
    rw [convexGradDiscrepancy_def]
    have h1 : StronglyMeasurable (fun ω ↦ (p : ℝ) * ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar,
        weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ) :=
      ((hX0_sm.sub stronglyMeasurable_const).inner
        (hcont_wgrad.comp_stronglyMeasurable hX0_sm)).const_mul (p : ℝ)
    have h2 : StronglyMeasurable (fun ω ↦ ∑ i : Fin s, ∑ j : Fin p,
        ⟪BP.blockProj (σ_perm t i) (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 - xStar),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hproj := (BP.blockProj (σ_perm t i)).continuous
      exact (hproj.comp_stronglyMeasurable ((hX_sm i j).sub stronglyMeasurable_const)).inner
        ((hproj.comp (hcont_grad (π t i j))).comp_stronglyMeasurable (hX_sm i j))
    exact (h1.sub h2).norm
  have hlex : ∀ (i : Fin s) (j : Fin p),
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖) P ∧
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P) ≤
        ((i.1 : ℝ) * (p : ℝ) + (j.1 : ℝ)) * |α t| * σ := by
    intro i j
    have hd := integrable_norm_lex_diff_and_le_on hS BP hx₀ α σ_perm π hcond t i.isLt
      j.isLt.le (fun k r hk hr ↦ hx_in k r (lt_trans hk i.isLt) hr)
      (fun r hr ↦ hx_in i.1 r i.isLt (lt_trans hr j.isLt))
    exact ⟨hd.1, hd.2.2⟩
  let maj : Ω → ℝ := fun ω ↦ (Δ * L + σ) * ∑ i : Fin s, ∑ j : Fin p,
    ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖
  have hmaj_int : Integrable maj P := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul (Δ * L + σ)
    exact integrable_finsetSum _ fun j _ ↦ (hlex i j).1
  have hae_in : ∀ᵐ ω ∂P, ∀ (i : Fin s) (j : Fin p),
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 ∈ S :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hx_in i.1 j.1 i.isLt j.isLt
  have hae_le : ∀ᵐ ω ∂P,
      convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω ≤ maj ω := by
    filter_upwards [hx0_bd, hae_in] with ω hω0 hωS
    let X0 := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
    let X : Fin s → Fin p → EuclideanSpace ℝ (Fin n) := fun i j ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1
    have hsplit : (p : ℝ) * ⟪X0 - xStar, weightedSumGrad m gradF X0⟫_ℝ =
        ∑ i : Fin s, ∑ j : Fin p,
          ⟪BP.blockProj (σ_perm t i) (X0 - xStar),
            BP.blockProj (σ_perm t i) (gradF (π t i j) X0)⟫_ℝ := by
      calc (p : ℝ) * ⟪X0 - xStar, weightedSumGrad m gradF X0⟫_ℝ
          = ⟪X0 - xStar, (p : ℝ) • weightedSumGrad m gradF X0⟫_ℝ := by rw [real_inner_smul_right]
        _ = ⟪X0 - xStar, ∑ i : Fin s, BP.blockEmbed (σ_perm t i)
              (BP.blockProj (σ_perm t i) ((p : ℝ) • weightedSumGrad m gradF X0))⟫_ℝ :=
              congrArg (⟪X0 - xStar, ·⟫_ℝ)
                (BP.sum_blockEmbed_blockProj_perm (σ_perm t)
                  ((p : ℝ) • weightedSumGrad m gradF X0)).symm
        _ = ∑ i : Fin s, ⟪X0 - xStar, BP.blockEmbed (σ_perm t i)
              (BP.blockProj (σ_perm t i) (∑ j : Fin p, gradF (π t i j) X0))⟫_ℝ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [nsmul_weightedSumGrad_eq_sum_schedule (hπ i)]
        _ = ∑ i : Fin s, ∑ j : Fin p,
              ⟪BP.blockProj (σ_perm t i) (X0 - xStar),
                BP.blockProj (σ_perm t i) (gradF (π t i j) X0)⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_sum, map_sum, inner_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← BP.inner_blockProj_left]
    rw [convexGradDiscrepancy_apply]
    change |(p : ℝ) * ⟪X0 - xStar, weightedSumGrad m gradF X0⟫_ℝ - ∑ i : Fin s, ∑ j : Fin p,
        ⟪BP.blockProj (σ_perm t i) (X i j - xStar),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j))⟫_ℝ| ≤ _
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin s, |∑ j : Fin p,
            ⟪BP.blockProj (σ_perm t i) (X0 - xStar),
              BP.blockProj (σ_perm t i) (gradF (π t i j) X0)⟫_ℝ -
            ∑ j : Fin p,
              ⟪BP.blockProj (σ_perm t i) (X i j - xStar),
                BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j))⟫_ℝ|
        = ∑ i : Fin s, |∑ j : Fin p,
            (⟪BP.blockProj (σ_perm t i) (X0 - xStar),
                BP.blockProj (σ_perm t i) (gradF (π t i j) X0)⟫_ℝ -
              ⟪BP.blockProj (σ_perm t i) (X i j - xStar),
                BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j))⟫_ℝ)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin s, ∑ j : Fin p,
            |⟪BP.blockProj (σ_perm t i) (X0 - xStar),
                BP.blockProj (σ_perm t i) (gradF (π t i j) X0)⟫_ℝ -
              ⟪BP.blockProj (σ_perm t i) (X i j - xStar),
                BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j))⟫_ℝ| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin s, ∑ j : Fin p, (Δ * L + σ) * ‖X i j - X0‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            let b := σ_perm t i
            let k := π t i j
            have hdiff_id :
                ⟪BP.blockProj b (X0 - xStar), BP.blockProj b (gradF k X0)⟫_ℝ -
                  ⟪BP.blockProj b (X i j - xStar), BP.blockProj b (gradF k (X i j))⟫_ℝ =
                  ⟪BP.blockProj b (X0 - xStar), BP.blockProj b (gradF k X0 - gradF k (X i j))⟫_ℝ +
                  ⟪BP.blockProj b (X0 - X i j), BP.blockProj b (gradF k (X i j))⟫_ℝ := by
              have hsub1 : BP.blockProj b (gradF k X0 - gradF k (X i j)) =
                  BP.blockProj b (gradF k X0) - BP.blockProj b (gradF k (X i j)) := map_sub _ _ _
              have hsub2 : BP.blockProj b (X0 - X i j) =
                  BP.blockProj b (X0 - xStar) - BP.blockProj b (X i j - xStar) := by
                rw [show X0 - X i j = (X0 - xStar) - (X i j - xStar) by abel, map_sub]
              rw [hsub1, hsub2, inner_sub_right, inner_sub_left]
              ring
            have h1 : |⟪BP.blockProj b (X0 - xStar),
                BP.blockProj b (gradF k X0 - gradF k (X i j))⟫_ℝ| ≤ Δ * L * ‖X i j - X0‖ := by
              have hcs := abs_real_inner_le_norm (BP.blockProj b (X0 - xStar))
                (BP.blockProj b (gradF k X0 - gradF k (X i j)))
              have hp1 : ‖BP.blockProj b (X0 - xStar)‖ ≤ Δ :=
                (BP.norm_blockProj_le b _).trans hω0
              have hp2 : ‖BP.blockProj b (gradF k X0 - gradF k (X i j))‖ ≤ L * ‖X i j - X0‖ := by
                refine (BP.norm_blockProj_le b _).trans ?_
                rw [norm_sub_rev (X i j) X0]
                exact hgrad k X0 (X i j)
              exact hcs.trans ((mul_le_mul hp1 hp2 (norm_nonneg _) hΔ).trans_eq (by ring))
            have h2 : |⟪BP.blockProj b (X0 - X i j), BP.blockProj b (gradF k (X i j))⟫_ℝ| ≤
                σ * ‖X i j - X0‖ := by
              have hcs := abs_real_inner_le_norm (BP.blockProj b (X0 - X i j))
                (BP.blockProj b (gradF k (X i j)))
              have hp1 : ‖BP.blockProj b (X0 - X i j)‖ ≤ ‖X i j - X0‖ := by
                rw [norm_sub_rev (X i j) X0]
                exact BP.norm_blockProj_le b _
              have hp2 : ‖BP.blockProj b (gradF k (X i j))‖ ≤ σ :=
                (BP.norm_blockProj_le b _).trans
                  (norm_grad_le_of_assump_on i.pos j.pos hcond k (hωS i j))
              exact hcs.trans ((mul_le_mul hp1 hp2 (norm_nonneg _) (norm_nonneg _)).trans_eq
                (by ring))
            rw [hdiff_id]
            exact (abs_add_le _ _).trans (by linarith)
      _ = maj ω := by
            dsimp only [maj]
            simp only [Finset.mul_sum]
            rfl
  have hdisc_int : Integrable (fun ω ↦
      convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω) P := by
    refine hmaj_int.mono' hdisc_sm.aestronglyMeasurable ?_
    filter_upwards [hae_le] with ω hω
    rw [convexGradDiscrepancy_apply, Real.norm_of_nonneg (abs_nonneg _)]
    rw [← convexGradDiscrepancy_apply]
    exact hω
  refine ⟨hdisc_int, ?_⟩
  calc ∫ ω, convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω ∂P
      ≤ ∫ ω, maj ω ∂P := integral_mono_ae hdisc_int hmaj_int hae_le
    _ = (Δ * L + σ) * ∑ i : Fin s, ∑ j : Fin p, ∫ ω,
          ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
            blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P := by
          dsimp only [maj]
          rw [integral_const_mul, integral_finsetSum]
          · refine congrArg ((Δ * L + σ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            exact integral_finsetSum _ fun j _ ↦ (hlex i j).1
          · intro i _
            exact integrable_finsetSum _ fun j _ ↦ (hlex i j).1
    _ ≤ (Δ * L + σ) * ∑ i : Fin s, ∑ j : Fin p,
          ((i.1 : ℝ) * (p : ℝ) + (j.1 : ℝ)) * |α t| * σ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ (hlex i j).2) (by positivity)
    _ = (Δ * L + σ) * (|α t| * σ) *
          ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range p, ((i : ℝ) * (p : ℝ) + (j : ℝ)) := by
          have hs_eq : ∑ i : Fin s, ∑ j : Fin p, ((i.1 : ℝ) * (p : ℝ) + (j.1 : ℝ)) * |α t| * σ =
              (|α t| * σ) *
                ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range p, ((i : ℝ) * (p : ℝ) + (j : ℝ)) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]
            rw [mul_comm _ (|α t| * σ), ← mul_assoc]
            refine congr_arg ((|α t| * σ) * ·) ?_
            rw [Fin.sum_univ_eq_sum_range (fun i ↦
              ∑ j : Fin p, ((i : ℝ) * (p : ℝ) + (j.1 : ℝ)))]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Fin.sum_univ_eq_sum_range (fun j ↦ ((i : ℝ) * (p : ℝ) + (j : ℝ))) p
          rw [hs_eq]
          ring
    _ ≤ (Δ * L + σ) * (|α t| * σ) * ((s : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (sum_range_mul_add_le s p) (by positivity)
    _ = (1 / 2 : ℝ) * |α t| * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 := by ring

end SingleStepAndDiscrepancy

/-! ### Outer-iteration distance recursions -/

section OuterRecursions

/-- **Outer-loop inner-product recursion (`main.tex:498-502, 929-936, 974-976`)**:
for `0 ≤ α t`, `0 ≤ Δ`, `‖x^{t,0,0} - x*‖ ≤ Δ` a.s., and inner iterates in `S` a.s.,
`𝔼[‖x^{t+1,0,0} - x*‖²] ≤ 𝔼[‖x^{t,0,0} - x*‖²] - 2 α_t p 𝔼[⟪x^{t,0,0} - x*, ∇F_m(x^{t,0,0})⟫]`
`+ α_t² s p σ (σ + (Δ L + σ) s p)`. -/
theorem convex_outer_inner_product_recursion_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ Δ : ℝ}
    (hL : 0 ≤ L)
    (hgrad : ∀ k : Fin q, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖)
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ) (hα : 0 ≤ α t)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i)) (hΔ : 0 ≤ Δ)
    (hx0_bd : ∀ᵐ ω ∂P,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ≤ Δ)
    (hx_in : ∀ i j : ℕ, i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0 - xStar‖ ^ 2 ∂P) ≤
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar‖ ^ 2 ∂P) -
        2 * α t * (p : ℝ) * (∫ ω,
          ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar,
            weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ ∂P) +
        (α t) ^ 2 * (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ)) := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hsq_all := integrable_norm_sq_sub_at_outer_on hS BP hx₀ α σ_perm π hcond xStar t hΔ
    hx0_bd hx_in
  let X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i j ω ↦
    blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let D : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, ‖X i j ω - xStar‖ ^ 2 ∂P
  let gTerm : Fin s → Fin p → Ω → ℝ := fun i j ω ↦
    ⟪BP.blockProj (σ_perm t i) (X i.1 j.1 ω - xStar),
      BP.blockProj (σ_perm t i) (gradF (π t i j) (X i.1 j.1 ω))⟫_ℝ
  have hgTerm_int : ∀ (i : Fin s) (j : Fin p), Integrable (gTerm i j) P := by
    intro i j
    have hV_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i.1 j.1)]
        (fun ω ↦ X i.1 j.1 ω - xStar) :=
      (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i.1 j.1 (Or.inl ⟨i.isLt, j.isLt.le⟩)).sub
        stronglyMeasurable_const
    exact (condExp_inner_blockStep_ae_eq_on hS BP hx₀ α σ_perm π hcond i.pos j.pos t
      i.isLt j.isLt (hx_in i.1 j.1 i.isLt j.isLt) hV_sm
      (hsq_all.2 i.1 j.1 i.isLt j.isLt.le)).2.1
  let G_step : Fin s → ℕ → ℝ := fun i j ↦
    if h : j < p then ∫ ω, gTerm i ⟨j, h⟩ ω ∂P else 0
  have hinner_tel : ∀ (i : Fin s) (j : ℕ), j ≤ p →
      D i.1 j ≤ D i.1 0 - 2 * α t * ∑ r ∈ Finset.range j, G_step i r +
        (j : ℝ) * (α t) ^ 2 * σ ^ 2 := by
    intro i j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjp : j < p := Nat.lt_of_succ_le hj
      have hstep_bd := convex_step_sq_dist_bound_on hS BP hx₀ α σ_perm π hcond xStar t
        i.isLt hjp (hx_in i.1 j i.isLt hjp) (hsq_all.2 i.1 j i.isLt hjp.le)
      have hG : G_step i j = ∫ ω, gTerm i ⟨j, hjp⟩ ω ∂P := by simp [G_step, hjp]
      rw [Finset.sum_range_succ, Nat.cast_succ]
      dsimp only [D, X, gTerm] at hstep_bd hG ⊢
      simp only [Fin.eta] at hstep_bd
      rw [← hG] at hstep_bd
      linarith [ih hjp.le]
  let G_block : ℕ → ℝ := fun i ↦
    if h : i < s then ∑ j : Fin p, ∫ ω, gTerm ⟨i, h⟩ j ω ∂P else 0
  have hblock_tel : ∀ i : ℕ, i ≤ s →
      D i 0 ≤ D 0 0 - 2 * α t * ∑ k ∈ Finset.range i, G_block k +
        (i : ℝ) * (p : ℝ) * (α t) ^ 2 * σ ^ 2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have his : i < s := Nat.lt_of_succ_le hi
      have hsucc : D (i + 1) 0 = D i p := by
        dsimp only [D, X]
        congr 1; ext ω
        rw [blockSmooIterate_succ_block BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t his]
      have hsum_step : ∑ r ∈ Finset.range p, G_step ⟨i, his⟩ r =
          ∑ j : Fin p, ∫ ω, gTerm ⟨i, his⟩ j ω ∂P := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [G_step, j.isLt]
      have hG : G_block i = ∑ j : Fin p, ∫ ω, gTerm ⟨i, his⟩ j ω ∂P := by simp [G_block, his]
      have h1 := hinner_tel ⟨i, his⟩ p le_rfl
      rw [hsum_step, ← hG] at h1
      rw [hsucc, Finset.sum_range_succ, Nat.cast_succ]
      linarith [ih his.le]
  have houter_tel :
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0 - xStar‖ ^ 2 ∂P) ≤
        D 0 0 - 2 * α t * ∑ i : Fin s, ∑ j : Fin p, ∫ ω, gTerm i j ω ∂P +
          (s : ℝ) * (p : ℝ) * (α t) ^ 2 * σ ^ 2 := by
    have heq_next : (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0 - xStar‖ ^ 2 ∂P) = D s 0 := by
      dsimp only [D, X]
      congr 1; ext ω
      rw [blockSmooIterate_succ_outer]
    have hsum_blk : ∑ k ∈ Finset.range s, G_block k =
        ∑ i : Fin s, ∑ j : Fin p, ∫ ω, gTerm i j ω ∂P := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [G_block, i.isLt]
    rw [heq_next, ← hsum_blk]
    exact hblock_tel s le_rfl
  have hw_int := integrable_inner_weightedSumGrad_at_outer BP hx₀ α σ_perm m π hg_meas
    (fun t' i' j' ↦ (hstep t' i' j').1) hL hgrad xStar t hΔ hx0_bd
  have herr := convex_inner_product_error_bound_on hS BP hx₀ α σ_perm π hL hgrad hcond xStar t
    hπ hΔ hx0_bd hx_in
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin s, ∑ j : Fin p, gTerm i j ω) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hgTerm_int i j
  have hdiff_int : (p : ℝ) * (∫ ω, ⟪X 0 0 ω - xStar, weightedSumGrad m gradF (X 0 0 ω)⟫_ℝ ∂P) -
      ∑ i : Fin s, ∑ j : Fin p, ∫ ω, gTerm i j ω ∂P ≤
      (1 / 2 : ℝ) * α t * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
    have hsum_eq : ∑ i : Fin s, ∑ j : Fin p, ∫ ω, gTerm i j ω ∂P =
        ∫ ω, ∑ i : Fin s, ∑ j : Fin p, gTerm i j ω ∂P := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hgTerm_int i j]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hgTerm_int i j).symm
    have hint_comb : (p : ℝ) *
          (∫ ω, ⟪X 0 0 ω - xStar, weightedSumGrad m gradF (X 0 0 ω)⟫_ℝ ∂P) -
        ∑ i : Fin s, ∑ j : Fin p, ∫ ω, gTerm i j ω ∂P =
        ∫ ω, ((p : ℝ) * ⟪X 0 0 ω - xStar, weightedSumGrad m gradF (X 0 0 ω)⟫_ℝ -
          ∑ i : Fin s, ∑ j : Fin p, gTerm i j ω) ∂P := by
      rw [← integral_const_mul, hsum_eq, ← integral_sub (hw_int.const_mul (p : ℝ)) hsum_int]
    have hle_disc : ∫ ω, ((p : ℝ) * ⟪X 0 0 ω - xStar, weightedSumGrad m gradF (X 0 0 ω)⟫_ℝ -
          ∑ i : Fin s, ∑ j : Fin p, gTerm i j ω) ∂P ≤
        ∫ ω, convexGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ xStar t ω ∂P := by
      refine integral_mono ((hw_int.const_mul (p : ℝ)).sub hsum_int) herr.1 fun ω ↦ ?_
      rw [convexGradDiscrepancy_apply]
      exact le_abs_self _
    rw [hint_comb]
    simpa [abs_of_nonneg hα] using hle_disc.trans herr.2
  have hmul_2a : 2 * α t * ((p : ℝ) *
        (∫ ω, ⟪X 0 0 ω - xStar, weightedSumGrad m gradF (X 0 0 ω)⟫_ℝ ∂P) -
      ∑ i : Fin s, ∑ j : Fin p, ∫ ω, gTerm i j ω ∂P) ≤
      (α t) ^ 2 * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_int (mul_nonneg zero_le_two hα)
    linarith [show 2 * α t * ((1 / 2 : ℝ) * α t * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2) =
      (α t) ^ 2 * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 by ring]
  have hcomb : (s : ℝ) * (p : ℝ) * (α t) ^ 2 * σ ^ 2 +
      (α t) ^ 2 * σ * (Δ * L + σ) * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 =
      (α t) ^ 2 * (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ)) := by ring
  dsimp only [D, X] at houter_tel
  linarith

/-- **Outer-loop objective-gap recursion (`main.tex:505-507, 984-986`)**: applying convexity and
`L`-smoothness of `weightedSumObj m f` to `convex_outer_inner_product_recursion_on`,
`𝔼[‖x^{t+1,0,0} - x*‖²] ≤ 𝔼[‖x^{t,0,0} - x*‖²] - 2 α_t p 𝔼[F_m(x^{t,0,0}) - F_m(x*)]`
`+ α_t² s p σ (σ + (Δ L + σ) s p)`. -/
theorem convex_outer_gap_recursion_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ Δ : ℝ}
    (hL : 0 ≤ L)
    (hsmooth : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hconv_f : ∀ k : Fin q, ConvexOn ℝ Set.univ (f k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (weightedSumObj m f) Set.univ xStar)
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (t : ℕ) (hα : 0 ≤ α t)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i)) (hΔ : 0 ≤ Δ)
    (hx0_bd : ∀ᵐ ω ∂P,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 -
        xStar‖ ≤ Δ)
    (hx_in : ∀ i j : ℕ, i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0 - xStar‖ ^ 2 ∂P) ≤
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar‖ ^ 2 ∂P) -
        2 * α t * (p : ℝ) * (∫ ω,
          (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - weightedSumObj m f xStar) ∂P) +
        (α t) ^ 2 * (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ)) := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hgrad : ∀ k : Fin q, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖ := fun k x y ↦ (hsmooth k).lipschitz x y
  have hrec := convex_outer_inner_product_recursion_on hS BP hx₀ α σ_perm π hL hgrad hcond
    xStar t hα hπ hΔ hx0_bd hx_in
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL hsmooth
  have hF_conv : ConvexOn ℝ Set.univ (weightedSumObj m f) :=
    convexOn_weightedSumObj m hconv_f
  have hgap_int := integrable_weightedSumObj_sub_at_outer BP hx₀ α σ_perm m π hg_meas
    (fun t' i' j' ↦ (hstep t' i' j').1) hL hsmooth hmin t hΔ hx0_bd
  have hw_int := integrable_inner_weightedSumGrad_at_outer BP hx₀ α σ_perm m π hg_meas
    (fun t' i' j' ↦ (hstep t' i' j').1) hL hgrad xStar t hΔ hx0_bd
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
      weightedSumObj m f x - weightedSumObj m f xStar ≤
        ⟪x - xStar, weightedSumGrad m gradF x⟫_ℝ := by
    intro x
    have hc := hF_conv.add_inner_le_of_hasFDerivAt (hF_smooth.hasFDerivAt x) xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, real_inner_comm] at hc
    linarith
  have hint_le :
      (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - weightedSumObj m f xStar) ∂P) ≤
        ∫ ω, ⟪blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar,
          weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)⟫_ℝ ∂P :=
    integral_mono hgap_int hw_int fun ω ↦ hpoint _
  have h2ap : 0 ≤ 2 * α t * (p : ℝ) := mul_nonneg (mul_nonneg zero_le_two hα) (Nat.cast_nonneg p)
  have hmul := mul_le_mul_of_nonneg_left hint_le h2ap
  linarith

end OuterRecursions

/-! ### Theorem 3.2 and corollaries -/

section TheoremConvex

/-- **Theorem 3.2, localized (`\label{thm:convex}`, `main.tex:484-494`)**: under Assumptions 3.1,
localized 3.2, and 3.3 with step size `α_t = 1 / √T`, `0 < s`, `0 < p`, `0 < T`, and averaged
iterate `x̄ = (1 / T) ∑_{t=0}^{T-1} x^{t,0,0}`, `F_m(x̄) - F_m(x*)` is integrable and
`𝔼[F_m(x̄) - F_m(x*)] ≤ (𝔼[‖x₀ - x*‖²] + s p σ (σ + (Δ L + σ) s p)) / (2 p √T)`. -/
theorem thm_convex_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar σ Δ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {xStar : EuclideanSpace ℝ (Fin n)}
    (T : ℕ) (hs : 0 < s) (hp : 0 < p) (hT : 0 < T)
    (hπ : ∀ (t : ℕ) (i : Fin s), HasStepBudget m (π t i))
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hconv : HasConvexBoundedIterates P BP f m xStar Δ x₀
      (fun _ ↦ 1 / Real.sqrt T) σ_perm π g ξ T)
    (hx_in : ∀ t i j : ℕ, t < T → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt T
    let xBar : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
    Integrable (fun ω ↦ weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) P ∧
      (∫ ω, (weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) ∂P) ≤
        ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
          (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ))) /
          (2 * (p : ℝ) * Real.sqrt T) := by
  intro α xBar
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  obtain ⟨hL_pos, hsmooth, _⟩ := hasSmoothLowerBoundedObjectives_iff.mp hL
  obtain ⟨hconv_f, hmin, hΔ, hx_bd⟩ := hasConvexBoundedIterates_iff.mp hconv
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_pos.le hsmooth
  have hF_conv : ConvexOn ℝ Set.univ (weightedSumObj m f) :=
    convexOn_weightedSumObj m hconv_f
  have hx₀_bd : ∀ᵐ ω ∂P, ‖x₀ ω - xStar‖ ≤ Δ := by
    filter_upwards [hx_bd 0 hT] with ω hω
    simpa [α, blockSmooIterate_zero_zero_zero] using hω
  have hx₀_sq : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) :=
      ((hx₀.mono (ℱ.le 0)).sub stronglyMeasurable_const).norm.pow 2
    refine (integrable_const (Δ ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hx₀_bd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq₀ (norm_nonneg _) hΔ |>.mpr hω
  have hgap_int : ∀ t : ℕ, t < T → Integrable (fun ω ↦
      weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - weightedSumObj m f xStar) P :=
    fun t ht ↦ integrable_weightedSumObj_sub_at_outer BP hx₀ α σ_perm m π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) hL_pos.le hsmooth hmin t hΔ (hx_bd t ht)
  have hX_sm : ∀ t : ℕ, StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) :=
    fun t ↦ (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t 0 0 (Or.inl ⟨hs, Nat.zero_le p⟩)).mono (ℱ.le _)
  have hxBar_sm : StronglyMeasurable xBar :=
    (Finset.stronglyMeasurable_fun_sum (Finset.range T) fun t _ ↦ hX_sm t).const_smul
      (1 / (T : ℝ))
  have hbar_gap_sm : StronglyMeasurable (fun ω ↦
      weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) :=
    (hF_smooth.continuous.comp_stronglyMeasurable hxBar_sm).sub stronglyMeasurable_const
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hjensen : ∀ ω : Ω, weightedSumObj m f (xBar ω) - weightedSumObj m f xStar ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - weightedSumObj m f xStar) := by
    intro ω
    have hw_nn : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ 1 / (T : ℝ) := fun _ _ ↦ by positivity
    have hw_sum : ∑ _t ∈ Finset.range T, (1 / (T : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hT_pos.ne']
    have hx_eq : xBar ω = ∑ t ∈ Finset.range T,
        (1 / (T : ℝ)) • blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 := by
      dsimp only [xBar]
      rw [Finset.smul_sum]
    have hj := hF_conv.map_sum_le
      (p := fun t ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)
      hw_nn hw_sum fun _ _ ↦ Set.mem_univ _
    rw [← hx_eq] at hj
    have hconst : weightedSumObj m f xStar =
        ∑ _t ∈ Finset.range T, (1 / (T : ℝ)) * weightedSumObj m f xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hj' : weightedSumObj m f (xBar ω) ≤
        ∑ t ∈ Finset.range T, (1 / (T : ℝ)) * weightedSumObj m f
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) := by
      simpa [smul_eq_mul] using hj
    rw [Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← hconst]
    exact sub_le_sub_right hj' _
  let avgGap : Ω → ℝ := fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - weightedSumObj m f xStar)
  have havgGap_int : Integrable avgGap P :=
    (integrable_finsetSum _ fun t ht ↦ hgap_int t (Finset.mem_range.mp ht)).const_mul _
  have hxBar_int : Integrable (fun ω ↦
      weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) P := by
    refine havgGap_int.mono' hbar_gap_sm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ weightedSumObj m f (xBar ω) - weightedSumObj m f xStar :=
      sub_nonneg.mpr (hmin (Set.mem_univ _))
    rw [Real.norm_of_nonneg hnn]
    exact hjensen ω
  refine ⟨hxBar_int, ?_⟩
  let D : ℕ → ℝ := fun t ↦ ∫ ω,
    ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar‖ ^ 2 ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω,
    (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - weightedSumObj m f xStar) ∂P
  let C : ℝ := (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ))
  have hrec : ∀ t : ℕ, t < T →
      2 * (1 / Real.sqrt T) * (p : ℝ) * G t ≤ D t - D (t + 1) + (1 / Real.sqrt T) ^ 2 * C := by
    intro t ht
    have hstep := convex_outer_gap_recursion_on hS BP hx₀ α σ_perm π hL_pos.le hsmooth hconv_f
      hmin hcond t (by positivity) (hπ t) hΔ (hx_bd t ht) (fun i j hi hj ↦ hx_in t i j ht hi hj)
    dsimp only [D, G, C, α] at hstep ⊢
    linarith
  have hsum_rec : 2 * (1 / Real.sqrt T) * (p : ℝ) * ∑ t ∈ Finset.range T, G t ≤
      D 0 - D T + (T : ℝ) * ((1 / Real.sqrt T) ^ 2 * C) := by
    have h1 := Finset.sum_le_sum fun t ht ↦ hrec t (Finset.mem_range.mp ht)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' D T,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  have hD0 : D 0 = ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := by
    dsimp only [D]
    congr 1; ext ω
    rw [blockSmooIterate_zero_zero_zero]
  have hDT_nn : 0 ≤ D T := integral_nonneg fun _ ↦ sq_nonneg _
  have hT_sq : (T : ℝ) * (1 / Real.sqrt T) ^ 2 = 1 := by
    rw [one_div, inv_pow, Real.sq_sqrt hT_pos.le, mul_inv_cancel₀ hT_pos.ne']
  have hsum_bd : 2 * (1 / Real.sqrt T) * (p : ℝ) * ∑ t ∈ Finset.range T, G t ≤ D 0 + C := by
    have hmul : (T : ℝ) * ((1 / Real.sqrt T) ^ 2 * C) = C := by
      rw [← mul_assoc, hT_sq, one_mul]
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hden_pos : 0 < 2 * (p : ℝ) * Real.sqrt T := by positivity
  have havg_bd : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t ≤
      (D 0 + C) / (2 * (p : ℝ) * Real.sqrt T) := by
    rw [le_div_iff₀ hden_pos]
    calc ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t) * (2 * (p : ℝ) * Real.sqrt T)
        = 2 * (1 / Real.sqrt T) * (p : ℝ) * ∑ t ∈ Finset.range T, G t := by
            have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
            have hsqrt_ne : Real.sqrt T ≠ 0 := hsqrt_pos.ne'
            calc ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t) * (2 * (p : ℝ) * Real.sqrt T)
                = 2 * (p : ℝ) * (Real.sqrt T / (T : ℝ)) * ∑ t ∈ Finset.range T, G t := by ring
              _ = 2 * (p : ℝ) * (1 / Real.sqrt T) * ∑ t ∈ Finset.range T, G t := by
                    congr 2
                    rw [div_eq_div_iff hT_ne hsqrt_ne, one_mul, Real.mul_self_sqrt hT_pos.le]
              _ = 2 * (1 / Real.sqrt T) * (p : ℝ) * ∑ t ∈ Finset.range T, G t := by ring
      _ ≤ D 0 + C := hsum_bd
  have hint_xBar : (∫ ω, (weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) ∂P) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t := by
    calc (∫ ω, (weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) ∂P)
        ≤ ∫ ω, avgGap ω ∂P := integral_mono hxBar_int havgGap_int hjensen
      _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t := by
          dsimp only [avgGap, G]
          rw [integral_const_mul,
            integral_finsetSum _ fun t ht ↦ hgap_int t (Finset.mem_range.mp ht)]
  rw [← hD0]
  exact hint_xBar.trans havg_bd

/-- **Theorem 3.2 (`\label{thm:convex}`, `main.tex:484-494`)**: under Assumptions 3.1, 3.2, and
3.3 with step size `α_t = 1 / √T`, `0 < s`, `0 < p`, `0 < T`, and averaged iterate
`x̄ = (1 / T) ∑_{t=0}^{T-1} x^{t,0,0}`, `F_m(x̄) - F_m(x*)` is integrable and
`𝔼[F_m(x̄) - F_m(x*)] ≤ (𝔼[‖x₀ - x*‖²] + s p σ (σ + (Δ L + σ) s p)) / (2 p √T)`. -/
theorem thm_convex {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar σ Δ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {xStar : EuclideanSpace ℝ (Fin n)}
    (T : ℕ) (hs : 0 < s) (hp : 0 < p) (hT : 0 < T)
    (hπ : ∀ (t : ℕ) (i : Fin s), HasStepBudget m (π t i))
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hconv : HasConvexBoundedIterates P BP f m xStar Δ x₀
      (fun _ ↦ 1 / Real.sqrt T) σ_perm π g ξ T) :
    let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt T
    let xBar : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
    Integrable (fun ω ↦ weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) P ∧
      (∫ ω, (weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) ∂P) ≤
        ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
          (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ))) /
          (2 * (p : ℝ) * Real.sqrt T) :=
  thm_convex_on MeasurableSet.univ BP hx₀ σ_perm π T hs hp hT hπ hL
    (hcond.on Set.univ) hconv (fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)

/-- **Theorem 3.2 with explicit infimum `fStar` (`IsGLB`)**: when
`IsGLB (Set.range (weightedSumObj m f)) fStar`, the optimality gap reads literally
`weightedSumObj m f (x̄ ω) - fStar`. -/
theorem thm_convex_of_isGLB {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar σ Δ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {xStar : EuclideanSpace ℝ (Fin n)}
    (T : ℕ) (hs : 0 < s) (hp : 0 < p) (hT : 0 < T)
    (hπ : ∀ (t : ℕ) (i : Fin s), HasStepBudget m (π t i))
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hglb : IsGLB (Set.range (weightedSumObj m f)) fStar)
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hconv : HasConvexBoundedIterates P BP f m xStar Δ x₀
      (fun _ ↦ 1 / Real.sqrt T) σ_perm π g ξ T) :
    let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt T
    let xBar : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
    Integrable (fun ω ↦ weightedSumObj m f (xBar ω) - fStar) P ∧
      (∫ ω, (weightedSumObj m f (xBar ω) - fStar) ∂P) ≤
        ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
          (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ))) /
          (2 * (p : ℝ) * Real.sqrt T) := by
  have hleast : IsLeast (Set.range (weightedSumObj m f)) (weightedSumObj m f xStar) :=
    ⟨⟨xStar, rfl⟩, by
      rintro _ ⟨x, rfl⟩
      exact (hasConvexBoundedIterates_iff.mp hconv).2.1 (Set.mem_univ x)⟩
  have hfStar : weightedSumObj m f xStar = fStar := hleast.isGLB.unique hglb
  simpa [hfStar] using thm_convex BP hx₀ σ_perm π T hs hp hT hπ hL hcond hconv

/-- **Theorem 3.2 with deterministic initialization (`x₀ = fun _ ↦ x₀Val`)**: yields the
deterministic numerator `‖x₀Val - xStar‖ ^ 2` matching `main.tex:491`. -/
theorem thm_convex_deterministic_init {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) (x₀Val : EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s))
    {m : Fin q → ℕ} (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar σ Δ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {xStar : EuclideanSpace ℝ (Fin n)}
    (T : ℕ) (hs : 0 < s) (hp : 0 < p) (hT : 0 < T)
    (hπ : ∀ (t : ℕ) (i : Fin s), HasStepBudget m (π t i))
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hconv : HasConvexBoundedIterates P BP f m xStar Δ (fun _ ↦ x₀Val)
      (fun _ ↦ 1 / Real.sqrt T) σ_perm π g ξ T) :
    let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt T
    let xBar : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
        blockSmooIterate BP x₀Val α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0
    Integrable (fun ω ↦ weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) P ∧
      (∫ ω, (weightedSumObj m f (xBar ω) - weightedSumObj m f xStar) ∂P) ≤
        (‖x₀Val - xStar‖ ^ 2 +
          (s : ℝ) * (p : ℝ) * σ * (σ + (Δ * L + σ) * (s : ℝ) * (p : ℝ))) /
          (2 * (p : ℝ) * Real.sqrt T) := by
  simpa using thm_convex BP (x₀ := fun _ ↦ x₀Val) stronglyMeasurable_const σ_perm π T hs hp hT
    hπ hL hcond hconv

/-- Any minimizer `xStar` from Assumption 3.3 (`HasConvexBoundedIterates`) is Pareto efficient
(`Multiobjective.IsEfficient`) for `(f_1, ..., f_q)` whenever every frequency weight satisfies
`0 < m k`. -/
theorem isEfficient_minimizer_of_hasConvexBoundedIterates {n s q p : ℕ} {Ξ Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {BP : BlockPartition n s}
    {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ} {m : Fin q → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ_perm : ℕ → Equiv.Perm (Fin s)}
    {π : ℕ → Fin s → Fin p → Fin q}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {T : ℕ}
    (hm : ∀ k : Fin q, 0 < m k)
    (hconv : HasConvexBoundedIterates P BP f m xStar Δ x₀ α σ_perm π g ξ T) :
    Multiobjective.IsEfficient Set.univ (fun x k ↦ f k x) xStar :=
  isEfficient_of_isMinOn_weightedSumObj hm (hasConvexBoundedIterates_iff.mp hconv).2.1

end TheoremConvex

end Papers.arxiv_2605_12432
