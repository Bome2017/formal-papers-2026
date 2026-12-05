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

public import Papers.arxiv_2605_12432.NonConvexDescent

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Convex Convergence Analysis (Theorem 3.1)

This module formalizes the `O(1 / √T)` non-convex convergence rate of Block-SMOO (Theorem 3.1,
Section 3.1 lines 411–455, and Appendix B lines 862–880) of Trang H.
Tran and Luis Nunes Vicente, *Stochastic block coordinate and function alternation for
multi-objective optimization and learning* (`arXiv:2605.12432v1`):

- **Average outer-iterate gradient norm bound** (`avg_grad_norm_sq_le_nonconvex_on`,
  `avg_grad_norm_sq_le_nonconvex`): telescoping `outer_descent_bound_nonconvex_on` over
  `t ∈ {0, ..., T - 1}` with constant step size `α_t = 1 / √T`.
- **Theorem 3.1 (`\label{thm:non-convex}`, `thm_nonconvex_on`, `thm_nonconvex`,
  `thm_nonconvex_product`, `thm_nonconvex_deterministic_init`)**: proving that for a uniform random
  output index `τ` independent of `{x^{t,0,0}}_{t < T}`,
  `𝔼[‖∇F_m(x^{τ,0,0})‖^2] ≤ (2 / √T) (𝔼[F_m(x^{0,0,0}) - F^*] + L σ^2 p^2 (s + L s^3 / 3))`.

## Main declarations

- `Papers.arxiv_2605_12432.avg_grad_norm_sq_le_nonconvex_on`,
  `Papers.arxiv_2605_12432.avg_grad_norm_sq_le_nonconvex`
- `Papers.arxiv_2605_12432.thm_nonconvex_on`, `Papers.arxiv_2605_12432.thm_nonconvex`,
  `Papers.arxiv_2605_12432.thm_nonconvex_product`,
  `Papers.arxiv_2605_12432.thm_nonconvex_deterministic_init`

## Source correspondence

- Section 3.1 (`\label{thm:non-convex}`, lines 411–455) and Appendix B (lines 862–880).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

/-! ### `O(1 / √T)` average and randomized convergence (Theorem 3.1) -/

/-- **Localized average squared gradient norm bound** with constant step size `α_t = 1 / √T`. -/
theorem avg_grad_norm_sq_le_nonconvex_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (hx_in : ∀ t i j : ℕ, t < T → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P ≤
      (2 / Real.sqrt T) * ((∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
        L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by
  let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt T := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT1
  have hα_pos : 0 < 1 / Real.sqrt T := div_pos zero_lt_one hsqrt_pos
  have hα_le1 : 1 / Real.sqrt T ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt_ge1
  obtain ⟨hσ, _, _⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  obtain ⟨hL_pos, hL_lip, hfStar⟩ := hasSmoothLowerBoundedObjectives_iff.mp hL
  have hobj_int := integrable_weightedSumObj_blockSmooIterate_on hS BP hx₀ α σ_perm π
    ⟨hL_pos, hL_lip⟩ hcond hs hp T hx₀_int hx_in
  let E : ℕ → ℝ := fun t ↦ ∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
    (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
    (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P
  have hper_t : ∀ t ∈ Finset.range T, G t ≤ (2 * Real.sqrt T) * (E t - E (t + 1)) +
      (2 / Real.sqrt T) * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hdesc := outer_descent_bound_nonconvex_on hS BP hx₀ α σ_perm π hL_lip hcond hs hp t
      hα_pos.le (hπ t ht_lt) hx₀_int
      (fun t' i j ht' hi hj ↦ hx_in t' i j (lt_of_le_of_lt ht' ht_lt) hi hj)
    have hmul : 2 * Real.sqrt T * ((1 / 2 : ℝ) * (1 / Real.sqrt T) * G t) = G t := by
      have hne : Real.sqrt T ≠ 0 := hsqrt_pos.ne'
      field_simp
    have hdesc' : (1 / 2 : ℝ) * (1 / Real.sqrt T) * G t ≤ (E t - E (t + 1)) +
        (1 / Real.sqrt T) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 *
          ((s : ℝ) + L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3) := by
      change E (t + 1) ≤ E t - (1 / 2 : ℝ) * (1 / Real.sqrt T) * G t +
        (1 / Real.sqrt T) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 *
          ((s : ℝ) + L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3) at hdesc
      linarith
    have hmul_le := mul_le_mul_of_nonneg_left hdesc' (by positivity : 0 ≤ 2 * Real.sqrt T)
    rw [hmul, mul_add] at hmul_le
    have hcoeff : 2 * Real.sqrt T * ((1 / Real.sqrt T) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 *
          ((s : ℝ) + L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3)) =
        (2 / Real.sqrt T) * L * σ ^ 2 * (p : ℝ) ^ 2 *
          ((s : ℝ) + L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3) := by
      have hne : Real.sqrt T ≠ 0 := hsqrt_pos.ne'
      field_simp
    have hbracket : (s : ℝ) + L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3 ≤
        (s : ℝ) + L * (s : ℝ) ^ 3 / 3 := by
      have hsub : L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3 ≤ L * (s : ℝ) ^ 3 / 3 := by
        have h1 : L * (1 / Real.sqrt T) ≤ L * 1 := mul_le_mul_of_nonneg_left hα_le1 hL_pos.le
        rw [mul_one] at h1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
          (by positivity)
      linarith
    have htail : (2 / Real.sqrt T) * L * σ ^ 2 * (p : ℝ) ^ 2 *
          ((s : ℝ) + L * (1 / Real.sqrt T) * (s : ℝ) ^ 3 / 3) ≤
        (2 / Real.sqrt T) * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    linarith
  have hsum := Finset.sum_le_sum hper_t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' E T, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (T : ℝ))
  have hE0 : E 0 = ∫ ω, weightedSumObj m f (x₀ ω) ∂P := by
    dsimp only [E]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [blockSmooIterate_zero_zero_zero]
  have hET_ge : fStar ≤ E T := by
    have hpt : ∀ ω : Ω, fStar ≤ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) T 0 0) :=
      fun ω ↦ hfStar _
    simpa using integral_mono (integrable_const fStar) (hobj_int.1 T le_rfl) hpt
  have hdiff_E : E 0 - E T ≤ ∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P := by
    rw [integral_sub hx₀_int (integrable_const fStar), hE0]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hcoeff1 : (1 / (T : ℝ)) * (2 * Real.sqrt T) = 2 / Real.sqrt T := by
    have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hne : Real.sqrt T ≠ 0 := hsqrt_pos.ne'
    calc (1 / (T : ℝ)) * (2 * Real.sqrt T)
        = (1 / (Real.sqrt T * Real.sqrt T)) * (2 * Real.sqrt T) := by rw [hsq]
      _ = 2 / Real.sqrt T := by field_simp
  have hcoeff2 : (1 / (T : ℝ)) * ((T : ℝ) *
      ((2 / Real.sqrt T) * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3))) =
      (2 / Real.sqrt T) * (L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  rw [mul_add, ← mul_assoc (1 / (T : ℝ)), hcoeff1, hcoeff2] at hscaled
  have hfirst : (2 / Real.sqrt T) * (E 0 - E T) ≤
      (2 / Real.sqrt T) * ∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P :=
    mul_le_mul_of_nonneg_left hdiff_E (by positivity)
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t
      ≤ (2 / Real.sqrt T) * (E 0 - E T) + (2 / Real.sqrt T) *
          (L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := hscaled
    _ ≤ (2 / Real.sqrt T) * (∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
          (2 / Real.sqrt T) * (L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by
        linarith
    _ = (2 / Real.sqrt T) * ((∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
          L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by ring

/-- **Global average squared gradient norm bound** with constant step size `α_t = 1 / √T`. -/
theorem avg_grad_norm_sq_le_nonconvex {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P ≤
      (2 / Real.sqrt T) * ((∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
        L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) :=
  avg_grad_norm_sq_le_nonconvex_on MeasurableSet.univ BP hx₀ σ_perm π hL (hcond.on Set.univ)
    hs hp T hT hπ hx₀_int fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _

/-- **Localized Theorem 3.1** for uniform random index `τ : Ω → Fin T`
independent of the outer iterate trajectory `{x^{t,0,0}}_{t < T}`. -/
theorem thm_nonconvex_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (hx_in : ∀ t i j : ℕ, t < T → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ t : Fin T, P (τ ⁻¹' {t}) = ((T : ℝ≥0∞))⁻¹)
    (hτ_indep : IndepFun τ (fun ω (t : Fin T) ↦
      blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t.1 0 0) P) :
    (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T)
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) (τ ω).1 0 0)‖ ^ 2 ∂P) ≤
      (2 / Real.sqrt T) * ((∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
        L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by
  let α : ℕ → ℝ := fun _ ↦ 1 / Real.sqrt T
  obtain ⟨hL_pos, hL_lip, _⟩ := hasSmoothLowerBoundedObjectives_iff.mp hL
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_pos.le hL_lip
  let Y : Ω → Fin T → EuclideanSpace ℝ (Fin n) := fun ω t ↦
    blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t.1 0 0
  have hY_meas : Measurable Y := by
    refine Measurable.of_eval fun t ↦ ?_
    exact (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t.1 0 0
      (Or.inl ⟨hs, Nat.zero_le p⟩)).measurable.mono (ℱ.le _) le_rfl
  let φ : Fin T → (Fin T → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun t y ↦ ‖weightedSumGrad m gradF (y t)‖ ^ 2
  have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
    have heval : Continuous (fun q : Fin T × (Fin T → EuclideanSpace ℝ (Fin n)) ↦ q.2 q.1) :=
      continuous_prod_of_discrete_left.mpr fun t ↦ continuous_apply t
    exact ((hF_smooth.continuous_grad.comp heval).norm.pow 2).stronglyMeasurable
  have hφ_int : ∀ t : Fin T, Integrable (fun ω ↦ φ t (Y ω)) P ∧
      (∫ ω, φ t (Y ω) ∂P) ≤ σ ^ 2 := fun t ↦ by
    have hres := integrable_weightedSumGrad_sq_at_on BP hx₀ α σ_perm π m
      hF_smooth.continuous_grad hcond hs hp (Or.inl ⟨hs, Nat.zero_le p⟩)
      (hx_in t.1 0 0 t.isLt hs hp)
    exact ⟨hres.2.1, hres.2.2⟩
  have hcomp_int : Integrable (fun ω ↦ φ (τ ω) (Y ω)) P :=
    (integrable_comp_of_indepFun_nonneg hτ_meas hY_meas hτ_indep hφ_sm
      (fun _ _ ↦ sq_nonneg _) (fun t ↦ (hφ_int t).1) (fun t ↦ (hφ_int t).2)).1
  have htot := integral_comp_of_indepFun hτ_meas hY_meas hτ_indep hφ_sm hcomp_int
  let G : Fin T → ℝ := fun t ↦ ∫ ω', φ t (Y ω') ∂P
  have hG_eq : (fun ω ↦ G (τ ω)) =
      fun ω ↦ ∑ t : Fin T, (τ ⁻¹' {t}).indicator (fun _ ↦ G t) ω := by
    ext ω
    rw [Finset.sum_eq_single (τ ω)]
    · simp
    · intro t _ hne
      simp [Set.indicator, hne.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (τ ω)))
  have hind_int : ∀ t : Fin T, Integrable ((τ ⁻¹' {t}).indicator (fun _ ↦ G t)) P :=
    fun t ↦ (integrable_const (G t)).indicator (hτ_meas (MeasurableSet.singleton t))
  have hreal_unif : ∀ t : Fin T, P.real (τ ⁻¹' {t}) = 1 / (T : ℝ) := fun t ↦ by
    rw [measureReal_def, hτ_unif t, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have heq : (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) (τ ω).1 0 0)‖ ^ 2 ∂P) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P := by
    calc (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) (τ ω).1 0 0)‖ ^ 2 ∂P)
        = ∫ ω, φ (τ ω) (Y ω) ∂P := rfl
      _ = ∫ ω, G (τ ω) ∂P := htot
      _ = ∫ ω, ∑ t : Fin T, (τ ⁻¹' {t}).indicator (fun _ ↦ G t) ω ∂P := by rw [hG_eq]
      _ = ∑ t : Fin T, ∫ ω, (τ ⁻¹' {t}).indicator (fun _ ↦ G t) ω ∂P :=
          integral_finsetSum Finset.univ fun t _ ↦ hind_int t
      _ = ∑ t : Fin T, (1 / (T : ℝ)) * G t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [integral_indicator (hτ_meas (MeasurableSet.singleton t)), setIntegral_const,
            smul_eq_mul, hreal_unif t]
      _ = (1 / (T : ℝ)) * ∑ t : Fin T, G t := by rw [← Finset.mul_sum]
      _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, ‖weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P)]
  rw [heq]
  exact avg_grad_norm_sq_le_nonconvex_on hS BP hx₀ σ_perm π hL hcond hs hp T hT hπ hx₀_int hx_in

/-- **Theorem 3.1** under global Assumptions 3.1 and 3.2. -/
theorem thm_nonconvex {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ t : Fin T, P (τ ⁻¹' {t}) = ((T : ℝ≥0∞))⁻¹)
    (hτ_indep : IndepFun τ (fun ω (t : Fin T) ↦
      blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t.1 0 0) P) :
    (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T)
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) (τ ω).1 0 0)‖ ^ 2 ∂P) ≤
      (2 / Real.sqrt T) * ((∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
        L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) :=
  thm_nonconvex_on MeasurableSet.univ BP hx₀ σ_perm π hL (hcond.on Set.univ) hs hp T hT hπ
    hx₀_int (fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hτ_meas hτ_unif hτ_indep

/-- **Product-space realization of Theorem 3.1**: adjoining an independent uniform index
distribution `(Q : Measure (Fin T)) [IsProbabilityMeasure Q]` on `Ω × Fin T`. -/
theorem thm_nonconvex_product {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (Q : Measure (Fin T)) [IsProbabilityMeasure Q]
    (hQ : ∀ t : Fin T, Q {t} = ((T : ℝ≥0∞))⁻¹) :
    let xBar : Ω × Fin T → EuclideanSpace ℝ (Fin n) := fun z ↦
      blockSmooIterate BP (x₀ z.1) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' z.1) z.2.1 0 0
    (∫ z, ‖weightedSumGrad m gradF (xBar z)‖ ^ 2 ∂(P.prod Q)) ≤
      (2 / Real.sqrt T) * ((∫ ω, (weightedSumObj m f (x₀ ω) - fStar) ∂P) +
        L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by
  intro xBar
  obtain ⟨hL_pos, hL_lip, _⟩ := hasSmoothLowerBoundedObjectives_iff.mp hL
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGrad_iff.mp hcond
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_pos.le hL_lip
  set f_grad : Ω → Fin T → ℝ := fun ω t ↦
    ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T)
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t.1 0 0)‖ ^ 2 with hf_grad
  have hxBar_sm : StronglyMeasurable xBar := by
    have hY_meas : Measurable (fun ω (t : Fin T) ↦ xBar (ω, t)) :=
      Measurable.of_eval fun t ↦ ((stronglyMeasurable_blockSmooIterate BP hx₀
        (fun _ ↦ 1 / Real.sqrt T) σ_perm π hg_meas (fun t' i' j' ↦ (hstep t' i' j').1)
        t.1 0 0 (Or.inl ⟨hs, Nat.zero_le p⟩)).mono (ℱ.le _)).measurable
    have heval : Continuous (fun q : (Fin T → EuclideanSpace ℝ (Fin n)) × Fin T ↦ q.1 q.2) :=
      continuous_prod_of_discrete_right.mpr fun t ↦ continuous_apply t
    exact (heval.measurable.comp
      (hY_meas.comp measurable_fst |>.prodMk measurable_snd)).stronglyMeasurable
  have hφ_sm : StronglyMeasurable (fun z : Ω × Fin T ↦ f_grad z.1 z.2) :=
    (hF_smooth.continuous_grad.comp_stronglyMeasurable hxBar_sm).norm.pow 2
  have hφ_slice : ∀ t : Fin T, Integrable (fun ω ↦ f_grad ω t) P := fun t ↦
    (integrable_weightedSumGrad_sq_at_on BP hx₀ (fun _ ↦ 1 / Real.sqrt T) σ_perm π m
      hF_smooth.continuous_grad (hcond.on Set.univ) hs hp (Or.inl ⟨hs, Nat.zero_le p⟩)
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)).2.1
  have hφ_prod_int : Integrable (fun z : Ω × Fin T ↦ f_grad z.1 z.2) (P.prod Q) := by
    refine (integrable_finsetSum Finset.univ fun s _ ↦ (hφ_slice s).comp_fst Q).mono'
      hφ_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Finset.single_le_sum (fun s _ ↦ by positivity) (Finset.mem_univ z.2)
  change (∫ z : Ω × Fin T, f_grad z.1 z.2 ∂(P.prod Q)) ≤ _
  rw [integral_prod (fun z : Ω × Fin T ↦ f_grad z.1 z.2) hφ_prod_int]
  have hinner : (fun ω ↦ ∫ t : Fin T, f_grad ω t ∂Q) =
      fun ω ↦ ∑ t : Fin T, (1 / (T : ℝ)) * f_grad ω t := by
    ext ω; rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [measureReal_def, hQ t, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, smul_eq_mul]
  rw [hinner, integral_finsetSum _ fun t _ ↦ (hφ_slice t).const_mul (1 / (T : ℝ))]
  simp_rw [integral_const_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, ‖weightedSumGrad m gradF
    (blockSmooIterate BP (x₀ ω) (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P) T]
  exact avg_grad_norm_sq_le_nonconvex BP hx₀ σ_perm π hL hcond hs hp T hT hπ hx₀_int

/-- **Deterministic-initialization specialization of Theorem 3.1** for constant initial vector
`x₀Val : EuclideanSpace ℝ (Fin n)`. -/
theorem thm_nonconvex_deterministic_init {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) (x₀Val : EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ t : Fin T, P (τ ⁻¹' {t}) = ((T : ℝ≥0∞))⁻¹)
    (hτ_indep : IndepFun τ (fun ω (t : Fin T) ↦
      blockSmooIterate BP x₀Val (fun _ ↦ 1 / Real.sqrt T) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t.1 0 0) P) :
    (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP x₀Val (fun _ ↦ 1 / Real.sqrt T)
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) (τ ω).1 0 0)‖ ^ 2 ∂P) ≤
      (2 / Real.sqrt T) * ((weightedSumObj m f x₀Val - fStar) +
        L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * (s : ℝ) ^ 3 / 3)) := by
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
    thm_nonconvex BP (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ : Ω ↦ x₀Val)
      σ_perm π hL hcond hs hp T hT hπ (integrable_const _) hτ_meas hτ_unif hτ_indep

end Papers.arxiv_2605_12432
