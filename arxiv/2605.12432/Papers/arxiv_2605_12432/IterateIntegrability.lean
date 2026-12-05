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

public import Papers.arxiv_2605_12432.AssumptionsAndBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automatic Iterate Integrability Propagation for Block-SMOO

This module propagates `L¹` integrability of the weighted-sum objective values `F_m(x^{t,i,j})`
and squared distances `‖x^{t,i,j} - x^*‖ ^ 2` along all valid Block-SMOO steps `(t, i, j)` from
initial integrability at `t = 0`, using Lemma A.1 (`AssumptionsAndBounds.lean`), `L`-smoothness of
`F_m`, and bounded-gradient control on a measurable trajectory set `S`.

## Main declarations

- `Papers.arxiv_2605_12432.integrable_weightedSumObj_blockSmooIterate_on`
- `Papers.arxiv_2605_12432.integrable_norm_sq_sub_blockSmooIterate_on`

## Source correspondence

- Appendix B (lines 801–821) and Appendix C (lines 914–936) of `arXiv:2605.12432v1`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

section IterateIntegrability

private lemma integrable_weightedSumObj_step_of_integrable {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hsmooth : 0 < L ∧ ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) {t i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (hint : Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) P) :
    Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1))) P := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hsmooth.1.le hsmooth.2
  have hsm1 : StronglyMeasurable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1))) :=
    hF_smooth.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _))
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
  have hdiff_norm_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖) P := by
    have hdiff_sm : StronglyMeasurable (fun ω ↦
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖) := by
      have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _)
      have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)).mono (ℱ.le _)
      exact (h1.sub h0).norm
    exact (memLp_two_iff_integrable_sq hdiff_sm.aestronglyMeasurable).mpr hdiff_sq_int
      |>.integrable one_le_two
  let maj : Ω → ℝ := fun ω ↦
    |weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j)| +
    σ * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ +
    (L / 2) * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2
  have hmaj_int : Integrable maj P :=
    (hint.norm.add (hdiff_norm_int.const_mul σ)).add (hdiff_sq_int.const_mul (L / 2))
  refine hmaj_int.mono' hsm1.aestronglyMeasurable ?_
  filter_upwards [hx_in] with ω hω_in
  let X := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let X1 := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)
  have hsand := hF_smooth.abs_sub_sub_inner_le X X1
  have hg_bd := norm_weightedSumGrad_le_of_assump_on hs hp hcond m hω_in
  have hcs : |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| ≤ ‖weightedSumGrad m gradF X‖ * ‖X1 - X‖ :=
    abs_real_inner_le_norm _ _
  have h1 : |weightedSumObj m f X1| ≤ |weightedSumObj m f X| + |weightedSumObj m f X1 -
      weightedSumObj m f X| := by
    calc |weightedSumObj m f X1|
        = |weightedSumObj m f X + (weightedSumObj m f X1 - weightedSumObj m f X)| := by
            congr 1; ring
      _ ≤ |weightedSumObj m f X| + |weightedSumObj m f X1 - weightedSumObj m f X| :=
          abs_add_le _ _
  have h2 : |weightedSumObj m f X1 - weightedSumObj m f X| ≤
      |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| +
        |weightedSumObj m f X1 - weightedSumObj m f X - ⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| := by
    calc |weightedSumObj m f X1 - weightedSumObj m f X|
        = |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ + (weightedSumObj m f X1 - weightedSumObj m f X -
            ⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have h3 : ‖weightedSumGrad m gradF X‖ * ‖X1 - X‖ ≤ σ * ‖X1 - X‖ :=
    mul_le_mul_of_nonneg_right hg_bd (norm_nonneg _)
  rw [Real.norm_eq_abs]
  dsimp only [maj]
  change |weightedSumObj m f X1| ≤ |weightedSumObj m f X| + σ * ‖X1 - X‖ + (L / 2) * ‖X1 - X‖ ^ 2
  linarith

/-- **Automatic integrability of `weightedSumObj m f (x^{t,i,j})`** for all valid `(t, i, j)`
with `t ≤ T` whenever `F_m(x₀)` is integrable and iterates stay in `S` a.s. -/
theorem integrable_weightedSumObj_blockSmooIterate_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hsmooth : 0 < L ∧ ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ)
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (hx_in : ∀ t i j : ℕ, t < T → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∀ t : ℕ, t ≤ T → Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)) P) ∧
    (∀ t i j : ℕ, t < T → i < s → j ≤ p → Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) P) := by
  have hinner_prop : ∀ (t i j : ℕ), t < T → i < s → j ≤ p →
      Integrable (fun ω ↦ weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0)) P →
      Integrable (fun ω ↦ weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) P := by
    intro t i j ht hi hj h0
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hjp : j < p := Nat.lt_of_succ_le hj
      exact integrable_weightedSumObj_step_of_integrable hS BP hx₀ α σ_perm π hsmooth hcond
        hs hp hi hjp (hx_in t i j ht hi hjp) (ih hjp.le)
  have hblock_prop : ∀ (t i : ℕ), t < T → i ≤ s →
      Integrable (fun ω ↦ weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)) P →
      Integrable (fun ω ↦ weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0)) P := by
    intro t i ht hi h0
    induction i with
    | zero => exact h0
    | succ i ih =>
      have his : i < s := Nat.lt_of_succ_le hi
      have heq : (fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t (i + 1) 0)) =
          fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i p) := by
        ext ω
        rw [blockSmooIterate_succ_block BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t his]
      rw [heq]
      exact hinner_prop t i p ht his le_rfl (ih his.le)
  have houter_prop : ∀ t : ℕ, t ≤ T → Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)) P := by
    intro t ht
    induction t with
    | zero =>
      have heq : (fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) 0 0 0)) = fun ω ↦ weightedSumObj m f (x₀ ω) := by
        ext ω
        rw [blockSmooIterate_zero_zero_zero]
      rwa [heq]
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      have heq : (fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0)) =
          fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t s 0) := by
        ext ω
        rw [blockSmooIterate_succ_outer]
      rw [heq]
      exact hblock_prop t s ht_lt le_rfl (ih ht_lt.le)
  exact ⟨houter_prop, fun t i j ht hi hj ↦
    hinner_prop t i j ht hi hj (hblock_prop t i ht hi.le (houter_prop t ht.le))⟩

private lemma integrable_norm_sq_sub_step_of_integrable {n s q p : ℕ} {Ξ Ω : Type*}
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
    (hint : Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j - xStar‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) - xStar‖ ^ 2) P := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hsm1 : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) - xStar) :=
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

/-- **Automatic integrability of `‖x^{t,i,j} - xStar‖ ^ 2`** for all valid `(t, i, j)` with
`t ≤ T` whenever `‖x₀ - xStar‖ ^ 2` is integrable and iterates stay in `S` a.s. -/
theorem integrable_norm_sq_sub_blockSmooIterate_on {n s q p : ℕ} {Ξ Ω : Type*}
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
    (xStar : EuclideanSpace ℝ (Fin n)) (T : ℕ)
    (hx₀_sq : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hx_in : ∀ t i j : ℕ, t < T → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∀ t : ℕ, t ≤ T → Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar‖ ^ 2) P) ∧
    (∀ t i j : ℕ, t < T → i < s → j ≤ p → Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j - xStar‖ ^ 2) P) := by
  have hinner_prop : ∀ (t i j : ℕ), t < T → i < s → j ≤ p →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 - xStar‖ ^ 2) P →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j - xStar‖ ^ 2) P := by
    intro t i j ht hi hj h0
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hjp : j < p := Nat.lt_of_succ_le hj
      exact integrable_norm_sq_sub_step_of_integrable hS BP hx₀ α σ_perm π hcond xStar hi hjp
        (hx_in t i j ht hi hjp) (ih hjp.le)
  have hblock_prop : ∀ (t i : ℕ), t < T → i ≤ s →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar‖ ^ 2) P →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 - xStar‖ ^ 2) P := by
    intro t i ht hi h0
    induction i with
    | zero => exact h0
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
      exact hinner_prop t i p ht his le_rfl (ih his.le)
  have houter_prop : ∀ t : ℕ, t ≤ T → Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 - xStar‖ ^ 2) P := by
    intro t ht
    induction t with
    | zero =>
      have heq : (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) 0 0 0 - xStar‖ ^ 2) = fun ω ↦ ‖x₀ ω - xStar‖ ^ 2 := by
        ext ω
        rw [blockSmooIterate_zero_zero_zero]
      rwa [heq]
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      have heq : (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0 - xStar‖ ^ 2) =
          fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t s 0 - xStar‖ ^ 2 := by
        ext ω
        rw [blockSmooIterate_succ_outer]
      rw [heq]
      exact hblock_prop t s ht_lt le_rfl (ih ht_lt.le)
  exact ⟨houter_prop, fun t i j ht hi hj ↦
    hinner_prop t i j ht hi hj (hblock_prop t i ht hi.le (houter_prop t ht.le))⟩

end IterateIntegrability

end Papers.arxiv_2605_12432
