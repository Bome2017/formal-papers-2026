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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Convex Single-Step and Outer-Cycle Descent Bounds (Appendix B)

This module formalizes the one-cycle descent inequalities of Appendix B of Trang H. Tran and
Luis Nunes Vicente, *Stochastic block coordinate and function alternation for multi-objective
optimization and learning* (`arXiv:2605.12432v1`):

- **Single-step and outer-cycle smoothness descent** (`nonconvex_step_descent_on`,
  `nonconvex_outer_block_sum_descent_on`): applying `L`-smoothness of `weightedSumObj m f` and
  step-variance bounds across inner steps `(t, i, j)`.
- **Repaired inner gradient discrepancy bound** (`innerGradDiscrepancy`,
  `repaired_inner_grad_error_bound_on`): bounding the deviation between the `p`-scaled blockwise
  weighted-sum gradient norms at `x^{t,i,0}` and the inner-step partial gradient inner products at
  `x^{t,i,j}` by `|α_t| * L * σ^2 * s * p * (p - 1)`, restoring the missing factor `p` on
  `‖∇_{σ(i+1)} F_m(x^{t,i,0})‖^2` in Appendix B.
- **Outer-iteration descent bound** (`outer_descent_bound_nonconvex_on`,
  `outer_descent_bound_nonconvex`): proving `eq:main_bound2`,
  `𝔼[F_m(x^{t+1,0,0})] ≤ 𝔼[F_m(x^{t,0,0})] - (1/2) α_t 𝔼[‖∇F_m(x^{t,0,0})‖^2] +`
  `α_t^2 L σ^2 p^2 (s + L α_t s^3 / 3)`.

## Main declarations

- `Papers.arxiv_2605_12432.budget_neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq`
- `Papers.arxiv_2605_12432.nonconvex_step_descent_on`,
  `Papers.arxiv_2605_12432.nonconvex_outer_block_sum_descent_on`
- `Papers.arxiv_2605_12432.innerGradDiscrepancy`,
  `Papers.arxiv_2605_12432.repaired_inner_grad_error_bound_on`
- `Papers.arxiv_2605_12432.outer_descent_bound_nonconvex_on`,
  `Papers.arxiv_2605_12432.outer_descent_bound_nonconvex`

## Source correspondence

- Section 3.1 (`\label{eq:main_bound2}`, lines 426–449) and Appendix B
  (`\label{sec:non-convex}`, lines 800–861).

## Formalization Notes

- In Appendix B (`main.tex:824-825, 840`), the factor `p` on
  `∑_{i=0}^{s-1} ‖∇_{σ(i+1)} F_m(x^{t,i,0})‖^2` is omitted; `innerGradDiscrepancy` and
  `repaired_inner_grad_error_bound_on` restore this factor and preserve `eq:main_bound2` via
  `budget_neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq`.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

/-! ### Arithmetic and Lipschitz-gradient helpers -/

/-- Budget-scaled norm comparison: for `0 < p`,
`-(p : ℝ) * ‖u‖ ^ 2 ≤ -(1 / 2 : ℝ) * ‖v‖ ^ 2 + ‖u - v‖ ^ 2`. -/
theorem budget_neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] {p : ℕ} (hp : 0 < p) (u v : E) :
    -(p : ℝ) * ‖u‖ ^ 2 ≤ -(1 / 2 : ℝ) * ‖v‖ ^ 2 + ‖u - v‖ ^ 2 := by
  have hdiff : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
    calc ‖v‖ - ‖u‖ ≤ |‖v‖ - ‖u‖| := le_abs_self _
      _ ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
      _ = ‖u - v‖ := norm_sub_rev v u
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by linarith
  have hsq : ‖v‖ ^ 2 ≤ (‖u‖ + ‖u - v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v)]) htri
  nlinarith [sq_nonneg (‖u‖ - ‖u - v‖), sq_nonneg ‖u‖]

private lemma sum_range_natCast_eq (p : ℕ) :
    ∑ j ∈ Finset.range p, (j : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma lipschitz_weightedSumGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : ℕ} (m : Fin q → ℕ) {L : ℝ} (hL : 0 ≤ L)
    {gradF : Fin q → E → E}
    (hgrad_lip : ∀ k : Fin q, ∀ x y : E, ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖)
    (x y : E) :
    ‖weightedSumGrad m gradF x - weightedSumGrad m gradF y‖ ≤ L * ‖x - y‖ := by
  set S : ℝ := ∑ r : Fin q, (m r : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ Nat.cast_nonneg _
  have hw_nn : ∀ k : Fin q, 0 ≤ (m k : ℝ) / S := fun k ↦ div_nonneg (Nat.cast_nonneg _) hS_nn
  have hsum_le_one : ∑ k : Fin q, (m k : ℝ) / S ≤ 1 := by
    rw [← Finset.sum_div]
    by_cases hS0 : S = 0
    · simp [hS0]
    · rw [div_self hS0]
  have hdiff : weightedSumGrad m gradF x - weightedSumGrad m gradF y =
      ∑ k : Fin q, ((m k : ℝ) / S) • (gradF k x - gradF k y) := by
    simp only [weightedSumGrad_def, S, ← Finset.sum_sub_distrib, smul_sub]
  calc ‖weightedSumGrad m gradF x - weightedSumGrad m gradF y‖
      = ‖∑ k : Fin q, ((m k : ℝ) / S) • (gradF k x - gradF k y)‖ := by rw [hdiff]
    _ ≤ ∑ k : Fin q, ((m k : ℝ) / S) * ‖gradF k x - gradF k y‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw_nn k)])
    _ ≤ (∑ k : Fin q, (m k : ℝ) / S) * (L * ‖x - y‖) :=
          (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hgrad_lip k x y) (hw_nn k)).trans_eq (Finset.sum_mul ..).symm
    _ ≤ 1 * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right hsum_le_one (mul_nonneg hL (norm_nonneg _))
    _ = L * ‖x - y‖ := one_mul _

private lemma continuous_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} (hL : 0 ≤ L) {φ : E → E} (hlip : ∀ x y : E, ‖φ x - φ y‖ ≤ L * ‖x - y‖) :
    Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]; exact hlip x y).continuous

/-! ### Single-step and outer-cycle integrability and smoothness descent -/

/-- Filtration measurability and `L²`-integrability of `weightedSumGrad m gradF (x^{t,i,j})`
whenever `x^{t,i,j} ∈ S` almost surely and `HasUnbiasedBoundedStochGradOn S` holds. -/
theorem integrable_weightedSumGrad_sq_at_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q) {S : Set (EuclideanSpace ℝ (Fin n))}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (m : Fin q → ℕ) (hcont_grad : Continuous (weightedSumGrad m gradF))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) {t i j : ℕ} (hvalid : (i < s ∧ j ≤ p) ∨ (i = s ∧ j = 0))
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    StronglyMeasurable[ℱ (lexStepIndex s p t i j)] (fun ω ↦ weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) ∧
    Integrable (fun ω ↦ ‖weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)‖ ^ 2) P ∧
    (∫ ω, ‖weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j)‖ ^ 2 ∂P) ≤ σ ^ 2 := by
  obtain ⟨hσ, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hX_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) :=
    stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j hvalid
  have hV_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] (fun ω ↦ weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) :=
    hcont_grad.comp_stronglyMeasurable hX_sm
  have hae : ∀ᵐ ω ∂P, ‖weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)‖ ^ 2 ≤
      σ ^ 2 := by
    filter_upwards [hx_in] with ω hω
    have hbd := norm_weightedSumGrad_le_of_assump_on hs hp hcond m hω
    exact sq_le_sq' (le_trans (neg_nonpos.mpr hσ) (norm_nonneg _)) hbd
  have hV_sq : Integrable (fun ω ↦ ‖weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j)‖ ^ 2) P := by
    refine (integrable_const (σ ^ 2)).mono'
      ((hV_sm.mono (ℱ.le _)).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hint_le : (∫ ω, ‖weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j)‖ ^ 2 ∂P) ≤ σ ^ 2 := by
    simpa using integral_mono_ae hV_sq (integrable_const (σ ^ 2)) hae
  exact ⟨hV_sm, hV_sq, hint_le⟩

private lemma integrable_step_diff_sq_on {n s q p : ℕ} {Ξ Ω : Type*}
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
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2) P ∧
    Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖) P := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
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
  have hsq : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2) P := by
    refine (hg.const_mul ((α t) ^ 2)).mono' (hdiff_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj
  exact ⟨hsq, (memLp_two_iff_integrable_sq hdiff_sm.norm.aestronglyMeasurable).mpr hsq
    |>.integrable one_le_two⟩

private lemma integrable_weightedSumObj_step_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ} (hsmooth : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) {t i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (hx_int : Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) P) :
    Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1))) P := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hL_nn : 0 ≤ L := (hsmooth (π t ⟨i, hi⟩ ⟨j, hj⟩)).nonneg
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_nn hsmooth
  have hsm1 : StronglyMeasurable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1))) :=
    hF_smooth.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _))
  obtain ⟨hdiff_sq_int, hdiff_norm_int⟩ :=
    integrable_step_diff_sq_on hS BP hx₀ α σ_perm π hcond t hi hj hx_in
  let maj : Ω → ℝ := fun ω ↦
    |weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j)| +
    σ * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ +
    (L / 2) * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2
  have hmaj_int : Integrable maj P :=
    (hx_int.norm.add (hdiff_norm_int.const_mul σ)).add (hdiff_sq_int.const_mul (L / 2))
  refine hmaj_int.mono' hsm1.aestronglyMeasurable ?_
  filter_upwards [hx_in] with ω hω_in
  let X := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
  let X1 := blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)
  have hsand := hF_smooth.abs_sub_sub_inner_le X X1
  have hg_bd := norm_weightedSumGrad_le_of_assump_on hs hp hcond m hω_in
  have hcs : |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| ≤
      ‖weightedSumGrad m gradF X‖ * ‖X1 - X‖ := abs_real_inner_le_norm _ _
  have h1 : |weightedSumObj m f X1| ≤
      |weightedSumObj m f X| + |weightedSumObj m f X1 - weightedSumObj m f X| := by
    calc |weightedSumObj m f X1|
        = |weightedSumObj m f X + (weightedSumObj m f X1 - weightedSumObj m f X)| := by
            congr 1; ring
      _ ≤ |weightedSumObj m f X| + |weightedSumObj m f X1 - weightedSumObj m f X| :=
            abs_add_le _ _
  have h2 : |weightedSumObj m f X1 - weightedSumObj m f X| ≤
      |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| +
        |weightedSumObj m f X1 - weightedSumObj m f X -
          ⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| := by
    calc |weightedSumObj m f X1 - weightedSumObj m f X|
        = |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ + (weightedSumObj m f X1 -
            weightedSumObj m f X - ⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ)| := by
            congr 1; ring
      _ ≤ |⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| +
            |weightedSumObj m f X1 - weightedSumObj m f X -
              ⟪weightedSumGrad m gradF X, X1 - X⟫_ℝ| := abs_add_le _ _
  have h3 : ‖weightedSumGrad m gradF X‖ * ‖X1 - X‖ ≤ σ * ‖X1 - X‖ :=
    mul_le_mul_of_nonneg_right hg_bd (norm_nonneg _)
  rw [Real.norm_eq_abs]
  change |weightedSumObj m f X1| ≤ |weightedSumObj m f X| + σ * ‖X1 - X‖ + (L / 2) * ‖X1 - X‖ ^ 2
  linarith

/-- **Single-step non-convex smoothness descent**: for any inner step `(t, i, j)` (`i < s`,
`j < p`), assuming `x^{t,i,j} ∈ S` a.s. and `weightedSumObj m f (x^{t,i,j})` is integrable,
`𝔼[F_m(x^{t,i,j+1})] ≤ 𝔼[F_m(x^{t,i,j})] -`
`α_t 𝔼[⟪U_{σ_t(i)}† ∇F_m(x^{t,i,j}), U_{σ_t(i)}† ∇f_{π_{t,i}(j)}(x^{t,i,j})⟫] +`
`α_t^2 (L / 2) σ^2`. -/
theorem nonconvex_step_descent_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hsmooth : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (hx_int : Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) P) :
    (∫ ω, weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)) ∂P) ≤
      (∫ ω, weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) ∂P) -
        α t * (∫ ω, ⟪BP.blockProj (σ_perm t ⟨i, hi⟩) (weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i j)),
          BP.blockProj (σ_perm t ⟨i, hi⟩) (gradF (π t ⟨i, hi⟩ ⟨j, hj⟩)
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i j))⟫_ℝ ∂P) +
        (α t) ^ 2 * (L / 2) * σ ^ 2 := by
  have hL_nn : 0 ≤ L := (hsmooth (π t ⟨i, hi⟩ ⟨j, hj⟩)).nonneg
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_nn hsmooth
  obtain ⟨hV_sm, hV_sq, _⟩ := integrable_weightedSumGrad_sq_at_on BP hx₀ α σ_perm π m
    hF_smooth.continuous_grad hcond hs hp (Or.inl ⟨hi, hj.le⟩) hx_in
  have hinner_id := integral_inner_blockStep_eq_on hS BP hx₀ α σ_perm π hcond hs hp t hi hj
    hx_in hV_sm hV_sq
  have hinner_int := (condExp_inner_blockStep_ae_eq_on hS BP hx₀ α σ_perm π hcond hs hp t hi hj
    hx_in hV_sm hV_sq).1
  obtain ⟨hdiff_sq_int, _⟩ := integrable_step_diff_sq_on hS BP hx₀ α σ_perm π hcond t hi hj hx_in
  have hstep_sq_le := (condExp_and_integral_norm_step_sq_le_on hS BP hx₀ α σ_perm π hcond t hi hj
    hx_in).2
  have hx1_int := integrable_weightedSumObj_step_on hS BP hx₀ α σ_perm π hsmooth hcond hs hp hi hj
    hx_in hx_int
  have hpt : ∀ ω : Ω,
      weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)) ≤
      weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) +
      ⟪weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j),
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i j⟫_ℝ +
      (L / 2) * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2 :=
    fun ω ↦ hF_smooth.apply_le_add_inner_add_div_norm_sq _ _
  have hrhs_int : Integrable (fun ω ↦
      weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) +
      ⟪weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j),
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i j⟫_ℝ +
      (L / 2) * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2) P :=
    (hx_int.add hinner_int).add (hdiff_sq_int.const_mul (L / 2))
  have hint_mono := integral_mono hx1_int hrhs_int hpt
  have hint_a1 := integral_add (hx_int.add hinner_int) (hdiff_sq_int.const_mul (L / 2))
  have hint_a2 := integral_add hx_int hinner_int
  have hint_a3 := integral_const_mul (L / 2) (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
    (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
    blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2) (μ := P)
  dsimp only [Pi.add_apply] at hint_a1 hint_a2
  rw [hint_a1, hint_a2, hint_a3, hinner_id] at hint_mono
  have hquad : (L / 2) * (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j‖ ^ 2 ∂P) ≤
      (α t) ^ 2 * (L / 2) * σ ^ 2 := by
    calc (L / 2) * _ ≤ (L / 2) * ((α t) ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep_sq_le (by linarith)
      _ = (α t) ^ 2 * (L / 2) * σ ^ 2 := by ring
  rw [sub_eq_add_neg, ← neg_mul]
  linarith

/-- **Full outer-cycle block-sum descent bound**: summing `nonconvex_step_descent_on` over all
block passes `i : Fin s` and inner steps `j : Fin p` gives
`𝔼[F_m(x^{t+1,0,0})] ≤ 𝔼[F_m(x^{t,0,0})] -`
`α_t ∑ i, ∑ j, 𝔼[⟪U_{σ_t(i)}† ∇F_m(x^{t,i,j}), U_{σ_t(i)}† ∇f_{π_{t,i}(j)}(x^{t,i,j})⟫] +`
`p s α_t^2 (L / 2) σ^2`. -/
theorem nonconvex_outer_block_sum_descent_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hsmooth : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (t : ℕ)
    (hx_in : ∀ i j : ℕ, i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (hx_int : Integrable (fun ω ↦ weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)) P) :
    (∫ ω, weightedSumObj m f
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) ∂P) ≤
      (∫ ω, weightedSumObj m f
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P) -
        α t * ∑ i : Fin s, ∑ j : Fin p, ∫ ω, ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
          BP.blockProj (σ_perm t i) (gradF (π t i j)
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ ∂P +
        (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 := by
  have hint_inner : ∀ (i j : ℕ) (hi : i < s) (hj : j ≤ p),
      Integrable (fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0)) P →
      Integrable (fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j)) P := by
    intro i j hi hj h0
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hjp : j < p := Nat.lt_of_succ_le hj
      exact integrable_weightedSumObj_step_on hS BP hx₀ α σ_perm π hsmooth hcond hs hp hi hjp
        (hx_in i j hi hjp) (ih hjp.le)
  have hint_block : ∀ (i : ℕ), i ≤ s →
      Integrable (fun ω ↦ weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0)) P := by
    intro i hi
    induction i with
    | zero => exact hx_int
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
      exact hint_inner i p his le_rfl (ih his.le)
  let E : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, weightedSumObj m f
    (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) ∂P
  let I : ∀ i : Fin s, Fin p → ℝ := fun i j ↦ ∫ ω, ⟪BP.blockProj (σ_perm t i)
      (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
    BP.blockProj (σ_perm t i) (gradF (π t i j)
      (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ ∂P
  have hinner_sum : ∀ (i : Fin s) (k : ℕ) (hk : k ≤ p),
      E i.1 k ≤ E i.1 0 - α t * ∑ j ∈ Finset.range k,
        (if hj : j < p then I i ⟨j, hj⟩ else 0) +
        (k : ℝ) * ((α t) ^ 2 * (L / 2) * σ ^ 2) := by
    intro i k hk
    induction k with
    | zero => simp [E]
    | succ k ih =>
      have hkp : k < p := Nat.lt_of_succ_le hk
      have hstep_k := nonconvex_step_descent_on hS BP hx₀ α σ_perm π hsmooth hcond hs hp t i.2 hkp
        (hx_in i.1 k i.2 hkp) (hint_inner i.1 k i.2 hkp.le (hint_block i.1 i.2.le))
      have ihk := ih hkp.le
      simp only [Finset.sum_range_succ, hkp, ↓reduceDIte, Nat.cast_succ]
      change E i.1 (k + 1) ≤ E i.1 k - α t * I i ⟨k, hkp⟩ + (α t) ^ 2 * (L / 2) * σ ^ 2
        at hstep_k
      linarith
  have hblock_sum : ∀ (r : ℕ) (hr : r ≤ s),
      E r 0 ≤ E 0 0 - α t * ∑ i ∈ Finset.range r,
        (if hi : i < s then ∑ j : Fin p, I ⟨i, hi⟩ j else 0) +
        (r : ℝ) * ((p : ℝ) * ((α t) ^ 2 * (L / 2) * σ ^ 2)) := by
    intro r hr
    induction r with
    | zero => simp [E]
    | succ r ih =>
      have hrs : r < s := Nat.lt_of_succ_le hr
      have hsucc_eq : E (r + 1) 0 = E r p := by
        dsimp only [E]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [blockSmooIterate_succ_block BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t hrs]
      have hinner_r := hinner_sum ⟨r, hrs⟩ p le_rfl
      have hsum_fin : ∑ j ∈ Finset.range p, (if hj : j < p then I ⟨r, hrs⟩ ⟨j, hj⟩ else 0) =
          ∑ j : Fin p, I ⟨r, hrs⟩ j := by
        rw [← Fin.sum_univ_eq_sum_range _ p]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hsum_fin] at hinner_r
      have ihr := ih hrs.le
      simp only [Finset.sum_range_succ, hrs, ↓reduceDIte, Nat.cast_succ]
      linarith
  have houter := hblock_sum s le_rfl
  have hlhs : (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) ∂P) = E s 0 := by
    dsimp only [E]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [blockSmooIterate_succ_outer]
  have hsum_fin_s : ∑ i ∈ Finset.range s, (if hi : i < s then ∑ j : Fin p, I ⟨i, hi⟩ j else 0) =
      ∑ i : Fin s, ∑ j : Fin p, I i j := by
    rw [← Fin.sum_univ_eq_sum_range _ s]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum_fin_s] at houter
  rw [hlhs]
  calc E s 0
      ≤ E 0 0 - α t * ∑ i : Fin s, ∑ j : Fin p, I i j +
          (s : ℝ) * ((p : ℝ) * ((α t) ^ 2 * (L / 2) * σ ^ 2)) := houter
    _ = E 0 0 - α t * ∑ i : Fin s, ∑ j : Fin p, I i j +
          (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 := by ring

/-! ### Repaired inner gradient discrepancy bound -/

/-- Repaired inner gradient discrepancy `A^t(ω)` at outer iteration `t`:
`|(p : ℝ) * ∑ i, ‖U_{σ_t(i)}† ∇F_m(x^{t,i,0})‖^2 -`
`∑ i, ∑ j, ⟪U_{σ_t(i)}† ∇F_m(x^{t,i,j}), U_{σ_t(i)}† ∇f_{π_{t,i}(j)}(x^{t,i,j})⟫|`. -/
@[expose] noncomputable def innerGradDiscrepancy {n s q p : ℕ} {Ξ Ω : Type*}
    (BP : BlockPartition n s) (m : Fin q → ℕ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  |(p : ℝ) * ∑ i : Fin s,
      ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 -
    ∑ i : Fin s, ∑ j : Fin p,
      ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
        BP.blockProj (σ_perm t i) (gradF (π t i j)
          (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ|

/-- Unapplied definitional equality for `innerGradDiscrepancy`. -/
theorem innerGradDiscrepancy_def {n s q p : ℕ} {Ξ Ω : Type*}
    (BP : BlockPartition n s) (m : Fin q → ℕ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (t : ℕ) :
    innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t = fun ω ↦
      |(p : ℝ) * ∑ i : Fin s,
          ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 -
        ∑ i : Fin s, ∑ j : Fin p,
          ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
              (blockSmooIterate BP (x₀ ω) α σ_perm π g
                (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
            BP.blockProj (σ_perm t i) (gradF (π t i j)
              (blockSmooIterate BP (x₀ ω) α σ_perm π g
                (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ| := rfl

/-- Applied evaluation formula for `innerGradDiscrepancy`. -/
@[simp, grind =]
theorem innerGradDiscrepancy_apply {n s q p : ℕ} {Ξ Ω : Type*}
    (BP : BlockPartition n s) (m : Fin q → ℕ)
    (gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ω → Ξ) (t : ℕ) (ω : Ω) :
    innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t ω =
      |(p : ℝ) * ∑ i : Fin s,
          ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 -
        ∑ i : Fin s, ∑ j : Fin p,
          ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
              (blockSmooIterate BP (x₀ ω) α σ_perm π g
                (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
            BP.blockProj (σ_perm t i) (gradF (π t i j)
              (blockSmooIterate BP (x₀ ω) α σ_perm π g
                (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ| := rfl

/-- **Repaired inner gradient discrepancy bound**: `innerGradDiscrepancy` is integrable and
satisfies `𝔼[A^t] ≤ |α_t| * L * σ^2 * s * p * (p - 1)`. -/
theorem repaired_inner_grad_error_bound_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ} (hL : 0 ≤ L)
    (hgrad_lip : ∀ k : Fin q, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖gradF k x - gradF k y‖ ≤ L * ‖x - y‖)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (t : ℕ)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i))
    (hx_in : ∀ i j : ℕ, i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    Integrable (innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t) P ∧
    (∫ ω, innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t ω ∂P) ≤
      |α t| * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
  obtain ⟨hσ, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hwm_lip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖weightedSumGrad m gradF x - weightedSumGrad m gradF y‖ ≤ L * ‖x - y‖ :=
    lipschitz_weightedSumGrad m hL hgrad_lip
  have hcont_wm : Continuous (weightedSumGrad m gradF) := continuous_of_lipschitz hL hwm_lip
  have hcont_g : ∀ k : Fin q, Continuous (gradF k) :=
    fun k ↦ continuous_of_lipschitz hL (hgrad_lip k)
  have hX_sm : ∀ (i : Fin s) (j : ℕ), j ≤ p → StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j) :=
    fun i j hj ↦ (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i.1 j (Or.inl ⟨i.2, hj⟩)).mono (ℱ.le _)
  have hdisc_sm : StronglyMeasurable (innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t) := by
    rw [innerGradDiscrepancy_def]
    have h1 : StronglyMeasurable (fun ω ↦ (p : ℝ) * ∑ i : Fin s,
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2) := by
      refine StronglyMeasurable.const_mul
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
      exact (((BP.blockProj (σ_perm t i)).continuous.comp hcont_wm).comp_stronglyMeasurable
        (hX_sm i 0 (Nat.zero_le p))).norm.pow 2
    have h2 : StronglyMeasurable (fun ω ↦ ∑ i : Fin s, ∑ j : Fin p,
        ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
            g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hXij := hX_sm i j.1 j.2.le
      have hl := ((BP.blockProj (σ_perm t i)).continuous.comp hcont_wm).comp_stronglyMeasurable
        hXij
      have hr := ((BP.blockProj (σ_perm t i)).continuous.comp
        (hcont_g (π t i j))).comp_stronglyMeasurable hXij
      exact hl.inner hr
    exact (h1.sub h2).norm
  have hdiff_int : ∀ (i : Fin s) (j : Fin p),
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0‖) P ∧
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0‖ ∂P) ≤ (j.1 : ℝ) * |α t| * σ := by
    intro i j
    have hres := integrable_norm_inner_diff_and_le_on hS BP hx₀ α σ_perm π hcond t i.2 j.2.le
      (fun r hr ↦ hx_in i.1 r i.2 (lt_trans hr j.2))
    exact ⟨hres.1, hres.2.2⟩
  let maj : Ω → ℝ := fun ω ↦ (2 * σ * L) * ∑ i : Fin s, ∑ j : Fin p,
    ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0‖
  have hmaj_int : Integrable maj P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hdiff_int i j).1).const_mul (2 * σ * L)
  have hS_all : ∀ᵐ ω ∂P, ∀ (i : Fin s) (j : Fin p),
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 ∈ S := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact hx_in i.1 j.1 i.2 j.2
  have hae_le : ∀ᵐ ω ∂P, innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t ω ≤ maj ω := by
    filter_upwards [hS_all] with ω hω
    let X : Fin s → ℕ → EuclideanSpace ℝ (Fin n) := fun i j ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j
    have hsplit : (p : ℝ) * ∑ i : Fin s, ‖BP.blockProj (σ_perm t i)
          (weightedSumGrad m gradF (X i 0))‖ ^ 2 =
        ∑ i : Fin s, ∑ j : Fin p, ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i 0)),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (X i 0))⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, ← map_smul,
        nsmul_weightedSumGrad_eq_sum_schedule (hπ i), map_sum, inner_sum]
    rw [innerGradDiscrepancy_apply]
    change |((p : ℝ) * ∑ i : Fin s, ‖BP.blockProj (σ_perm t i)
          (weightedSumGrad m gradF (X i 0))‖ ^ 2) -
        ∑ i : Fin s, ∑ j : Fin p, ⟪BP.blockProj (σ_perm t i)
          (weightedSumGrad m gradF (X i j.1)),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j.1))⟫_ℝ| ≤ maj ω
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin s, |∑ j : Fin p,
          ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i 0)),
            BP.blockProj (σ_perm t i) (gradF (π t i j) (X i 0))⟫_ℝ -
          ∑ j : Fin p, ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i j.1)),
            BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j.1))⟫_ℝ|
        = ∑ i : Fin s, |∑ j : Fin p,
            (⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i 0)),
              BP.blockProj (σ_perm t i) (gradF (π t i j) (X i 0))⟫_ℝ -
            ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i j.1)),
              BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j.1))⟫_ℝ)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin s, ∑ j : Fin p,
            |⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i 0)),
              BP.blockProj (σ_perm t i) (gradF (π t i j) (X i 0))⟫_ℝ -
            ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (X i j.1)),
              BP.blockProj (σ_perm t i) (gradF (π t i j) (X i j.1))⟫_ℝ| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin s, ∑ j : Fin p, (2 * σ * L * ‖X i j.1 - X i 0‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          let b := σ_perm t i
          let k := π t i j
          have hdecomp : ⟪BP.blockProj b (weightedSumGrad m gradF (X i 0)),
                BP.blockProj b (gradF k (X i 0))⟫_ℝ -
              ⟪BP.blockProj b (weightedSumGrad m gradF (X i j.1)),
                BP.blockProj b (gradF k (X i j.1))⟫_ℝ =
              ⟪BP.blockProj b (weightedSumGrad m gradF (X i 0)),
                BP.blockProj b (gradF k (X i 0) - gradF k (X i j.1))⟫_ℝ +
              ⟪BP.blockProj b (weightedSumGrad m gradF (X i 0) -
                weightedSumGrad m gradF (X i j.1)), BP.blockProj b (gradF k (X i j.1))⟫_ℝ := by
            rw [map_sub, map_sub, inner_sub_right, inner_sub_left]
            ring
          rw [hdecomp]
          have h1 : |⟪BP.blockProj b (weightedSumGrad m gradF (X i 0)),
              BP.blockProj b (gradF k (X i 0) - gradF k (X i j.1))⟫_ℝ| ≤
              σ * (L * ‖X i j.1 - X i 0‖) := by
            have hcs := abs_real_inner_le_norm (BP.blockProj b (weightedSumGrad m gradF (X i 0)))
              (BP.blockProj b (gradF k (X i 0) - gradF k (X i j.1)))
            have hA : ‖BP.blockProj b (weightedSumGrad m gradF (X i 0))‖ ≤ σ :=
              (BP.norm_blockProj_le b _).trans
                (norm_weightedSumGrad_le_of_assump_on hs hp hcond m (hω i ⟨0, hp⟩))
            have hB : ‖BP.blockProj b (gradF k (X i 0) - gradF k (X i j.1))‖ ≤
                L * ‖X i j.1 - X i 0‖ :=
              (BP.norm_blockProj_le b _).trans
                ((hgrad_lip k (X i 0) (X i j.1)).trans_eq (by rw [norm_sub_rev]))
            exact hcs.trans (mul_le_mul hA hB (norm_nonneg _) hσ)
          have h2 : |⟪BP.blockProj b (weightedSumGrad m gradF (X i 0) -
                weightedSumGrad m gradF (X i j.1)),
              BP.blockProj b (gradF k (X i j.1))⟫_ℝ| ≤ (L * ‖X i j.1 - X i 0‖) * σ := by
            have hcs := abs_real_inner_le_norm
              (BP.blockProj b (weightedSumGrad m gradF (X i 0) - weightedSumGrad m gradF (X i j.1)))
              (BP.blockProj b (gradF k (X i j.1)))
            have hA : ‖BP.blockProj b (weightedSumGrad m gradF (X i 0) -
                weightedSumGrad m gradF (X i j.1))‖ ≤ L * ‖X i j.1 - X i 0‖ :=
              (BP.norm_blockProj_le b _).trans
                ((hwm_lip (X i 0) (X i j.1)).trans_eq (by rw [norm_sub_rev]))
            have hB : ‖BP.blockProj b (gradF k (X i j.1))‖ ≤ σ :=
              (BP.norm_blockProj_le b _).trans
                (norm_grad_le_of_assump_on hs hp hcond k (hω i j))
            exact hcs.trans (mul_le_mul hA hB (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)))
          calc |⟪BP.blockProj b (weightedSumGrad m gradF (X i 0)),
                  BP.blockProj b (gradF k (X i 0) - gradF k (X i j.1))⟫_ℝ +
                ⟪BP.blockProj b (weightedSumGrad m gradF (X i 0) -
                  weightedSumGrad m gradF (X i j.1)), BP.blockProj b (gradF k (X i j.1))⟫_ℝ|
              ≤ _ := abs_add_le _ _
            _ ≤ σ * (L * ‖X i j.1 - X i 0‖) + (L * ‖X i j.1 - X i 0‖) * σ := add_le_add h1 h2
            _ = 2 * σ * L * ‖X i j.1 - X i 0‖ := by ring
      _ = maj ω := by
          dsimp only [maj, X]
          simp_rw [mul_assoc, ← Finset.mul_sum]
  have hdisc_int : Integrable (innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t) P := by
    refine hmaj_int.mono' hdisc_sm.aestronglyMeasurable ?_
    filter_upwards [hae_le] with ω hω
    rw [innerGradDiscrepancy_apply, Real.norm_of_nonneg (abs_nonneg _),
      ← innerGradDiscrepancy_apply]
    exact hω
  refine ⟨hdisc_int, ?_⟩
  calc ∫ ω, innerGradDiscrepancy BP m gradF σ_perm π x₀ α g ξ t ω ∂P
      ≤ ∫ ω, maj ω ∂P := integral_mono_ae hdisc_int hmaj_int hae_le
    _ = (2 * σ * L) * ∑ i : Fin s, ∑ j : Fin p, ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0‖ ∂P := by
        dsimp only [maj]
        rw [integral_const_mul, integral_finsetSum]
        · refine congrArg ((2 * σ * L) * ·) (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _
            fun j _ ↦ (hdiff_int i j).1)
        · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hdiff_int i j).1
    _ ≤ (2 * σ * L) * ∑ _i : Fin s, ∑ j : Fin p, ((j.1 : ℝ) * |α t| * σ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ (hdiff_int i j).2) (by positivity)
    _ = |α t| * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
        have hsum_j : ∑ j : Fin p, (j.1 : ℝ) * |α t| * σ =
            (|α t| * σ) * ((p : ℝ) * ((p : ℝ) - 1) / 2) := by
          simp_rw [mul_assoc, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ)),
            sum_range_natCast_eq]
          ring
        simp_rw [hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Outer-iteration descent bound (`eq:main_bound2`) -/

/-- **Localized outer-iteration descent bound (`eq:main_bound2`)**: for `0 ≤ α t`, `0 < s`, `0 < p`,
`𝔼[F_m(x^{t+1,0,0})] ≤ 𝔼[F_m(x^{t,0,0})] - (1 / 2) α_t 𝔼[‖∇F_m(x^{t,0,0})‖^2]`
`+ α_t^2 L σ^2 p^2 (s + L α_t s^3 / 3)`. -/
theorem outer_descent_bound_nonconvex_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (t : ℕ) (hα : 0 ≤ α t)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (hx_in : ∀ t' i j : ℕ, t' ≤ t → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun a b c ↦ ξ a b c ω) t' i j ∈ S) :
    (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) ∂P) ≤
      (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P) -
        (1 / 2 : ℝ) * α t * (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm
          π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P) +
        (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) := by
  have hL_nn : 0 ≤ L := (hL (π t ⟨0, hs⟩ ⟨0, hp⟩)).nonneg
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_nn hL
  have hobj_int := integrable_weightedSumObj_blockSmooIterate_on hS BP hx₀ α σ_perm π
    (⟨lt_max_of_lt_right zero_lt_one, fun k ↦ (hL k).mono (le_max_left L 1)⟩)
    hcond hs hp (t + 1) hx₀_int fun t' i j ht' hi hj ↦ hx_in t' i j (Nat.lt_succ_iff.mp ht') hi hj
  have hxt_int := hobj_int.1 t (Nat.le_succ t)
  have hsum_desc := nonconvex_outer_block_sum_descent_on hS BP hx₀ α σ_perm π hL hcond hs hp t
    (fun i j hi hj ↦ hx_in t i j le_rfl hi hj) hxt_int
  obtain ⟨hdisc_int, hdisc_le⟩ := repaired_inner_grad_error_bound_on hS BP hx₀ α σ_perm π hL_nn
    (fun k ↦ (hL k).lipschitz) hcond hs hp t hπ (fun i j hi hj ↦ hx_in t i j le_rfl hi hj)
  rw [abs_of_nonneg hα] at hdisc_le
  have hproj_int : ∀ i : Fin s, Integrable (fun ω ↦
      ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
        g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2) P := by
    intro i
    obtain ⟨hV_sm, hV_sq, _⟩ := integrable_weightedSumGrad_sq_at_on BP hx₀ α σ_perm π m
      hF_smooth.continuous_grad hcond hs hp (Or.inl ⟨i.2, Nat.zero_le p⟩)
      (hx_in t i.1 0 le_rfl i.2 hp)
    have hsm : StronglyMeasurable (fun ω ↦
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2) :=
      ((BP.blockProj (σ_perm t i)).continuous.comp_stronglyMeasurable
        (hV_sm.mono (ℱ.le _))).norm.pow 2
    refine hV_sq.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (BP.norm_blockProj_le _ _)
  have hterm_int : ∀ (i : Fin s) (j : Fin p), Integrable (fun ω ↦
      ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
        BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ) P := by
    intro i j
    obtain ⟨hV_sm, hV_sq, _⟩ := integrable_weightedSumGrad_sq_at_on BP hx₀ α σ_perm π m
      hF_smooth.continuous_grad hcond hs hp (Or.inl ⟨i.2, j.2.le⟩)
      (hx_in t i.1 j.1 le_rfl i.2 j.2)
    exact (condExp_inner_blockStep_ae_eq_on hS BP hx₀ α σ_perm π hcond hs hp t i.2 j.2
      (hx_in t i.1 j.1 le_rfl i.2 j.2) hV_sm hV_sq).2.1
  have hp_sum_int : Integrable (fun ω ↦ (p : ℝ) * ∑ i : Fin s,
      ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
        g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2) P :=
    (integrable_finsetSum _ fun i _ ↦ hproj_int i).const_mul (p : ℝ)
  have hinner_sum_int : Integrable (fun ω ↦ ∑ i : Fin s, ∑ j : Fin p,
      ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
        BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j
  have hdiff_le_disc : (p : ℝ) * (∑ i : Fin s, ∫ ω,
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 ∂P) -
      ∑ i : Fin s, ∑ j : Fin p, ∫ ω,
        ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
            g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ ∂P ≤
      α t * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
    have hlhs_eq : (p : ℝ) * (∑ i : Fin s, ∫ ω,
          ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α
            σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 ∂P) -
        ∑ i : Fin s, ∑ j : Fin p, ∫ ω,
          ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α
              σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
            BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ ∂P =
        ∫ ω, ((p : ℝ) * ∑ i : Fin s, ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
            (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 -
          ∑ i : Fin s, ∑ j : Fin p, ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
              (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
            BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ) ∂P := by
      rw [integral_sub hp_sum_int hinner_sum_int, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ hproj_int i, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hterm_int i j]
      congr 2
      funext i
      exact (integral_finsetSum _ fun j _ ↦ hterm_int i j).symm
    rw [hlhs_eq]
    refine (integral_mono (hp_sum_int.sub hinner_sum_int) hdisc_int fun ω ↦ ?_).trans hdisc_le
    exact le_abs_self _
  have hneg_step1 : -α t * ∑ i : Fin s, ∑ j : Fin p, ∫ ω,
        ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
            g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
          BP.blockProj (σ_perm t i) (gradF (π t i j) (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ ∂P ≤
      α t * (-(p : ℝ) * ∑ i : Fin s, ∫ ω,
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 ∂P) +
      (α t) ^ 2 * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le_disc hα
    linarith
  obtain ⟨_, hwm0_sq_int, _⟩ := integrable_weightedSumGrad_sq_at_on BP hx₀ α σ_perm π m
    hF_smooth.continuous_grad hcond hs hp (Or.inl ⟨hs, Nat.zero_le p⟩)
    (hx_in t 0 0 le_rfl hs hp)
  have hblock_diff : ∀ i : Fin s,
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2) P ∧
      (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ∂P) ≤
        (i.1 : ℝ) ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 := by
    intro i
    have hres := integrable_norm_block_diff_sq_and_le_on hS BP hx₀ α σ_perm π hcond t i.2.le
      fun k r hk hr ↦ hx_in t k r le_rfl (lt_trans hk i.2) hr
    exact ⟨hres.2.1, hres.2.2⟩
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hproj0_int : ∀ i : Fin s, Integrable (fun ω ↦
      ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
        g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0))‖ ^ 2) P := by
    intro i
    have hsm : StronglyMeasurable (fun ω ↦
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0))‖ ^ 2) :=
      (((BP.blockProj (σ_perm t i)).continuous.comp
        hF_smooth.continuous_grad).comp_stronglyMeasurable
        ((stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
          (fun t' i' j' ↦ (hstep t' i' j').1) t 0 0 (Or.inl ⟨hs, Nat.zero_le p⟩)).mono
          (ℱ.le _))).norm.pow 2
    refine hwm0_sq_int.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (BP.norm_blockProj_le _ _)
  have hbudget_pt : ∀ ω : Ω, -(p : ℝ) * ∑ i : Fin s,
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 ≤
      -(1 / 2 : ℝ) * ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 +
        L ^ 2 * ∑ i : Fin s, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 := by
    intro ω
    have hper : ∀ i : Fin s, -(p : ℝ) * ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 ≤
        -(1 / 2 : ℝ) * ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0))‖ ^ 2 +
        L ^ 2 * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 := by
      intro i
      have hb := budget_neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq hp
        (BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α
          σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0)))
        (BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α
          σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)))
      have hdiff_le : ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP
            (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0)) -
          BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α
            σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0))‖ ≤
          L * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
            blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ :=
        (BP.norm_blockProj_sub_le _ _ _).trans (hF_smooth.lipschitz _ _)
      have hsq_le : ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP
            (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0)) -
          BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α
            σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0))‖ ^ 2 ≤
          L ^ 2 * ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
            blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mpr hdiff_le
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      BP.sum_norm_sq_blockProj_perm] at hsum
    exact hsum
  have hbudget_int : -(p : ℝ) * ∑ i : Fin s, ∫ ω,
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2 ∂P ≤
      -(1 / 2 : ℝ) * ∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P +
        L ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3) := by
    have hlhs_int : Integrable (fun ω ↦ -(p : ℝ) * ∑ i : Fin s,
        ‖BP.blockProj (σ_perm t i) (weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π
          g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0))‖ ^ 2) P :=
      (integrable_finsetSum _ fun i _ ↦ hproj_int i).const_mul (-(p : ℝ))
    have hrhs_int : Integrable (fun ω ↦ -(1 / 2 : ℝ) * ‖weightedSumGrad m gradF
          (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 +
        L ^ 2 * ∑ i : Fin s, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2) P :=
      (hwm0_sq_int.const_mul (-(1 / 2 : ℝ))).add
        ((integrable_finsetSum _ fun i _ ↦ (hblock_diff i).1).const_mul (L ^ 2))
    have him := integral_mono hlhs_int hrhs_int hbudget_pt
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hproj_int i,
      integral_add (hwm0_sq_int.const_mul (-(1 / 2 : ℝ)))
        ((integrable_finsetSum _ fun i _ ↦ (hblock_diff i).1).const_mul (L ^ 2)),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (hblock_diff i).1] at him
    have hsum_bd : L ^ 2 * ∑ i : Fin s, ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ∂P ≤
        L ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3) := by
      have h1 : ∑ i : Fin s, ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
            (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 0 -
            blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ∂P ≤
          ∑ i : Fin s, (i.1 : ℝ) ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (hblock_diff i).2
      have h2 : ∑ i : Fin s, (i.1 : ℝ) ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 ≤
          (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3) := by
        simp_rw [mul_assoc, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ) ^ 2)]
        have hcube := sum_range_sq_le_cube_div_three s
        calc (∑ i ∈ Finset.range s, (i : ℝ) ^ 2) * ((p : ℝ) ^ 2 * ((α t) ^ 2 * σ ^ 2))
            ≤ ((s : ℝ) ^ 3 / 3) * ((p : ℝ) ^ 2 * ((α t) ^ 2 * σ ^ 2)) :=
              mul_le_mul_of_nonneg_right hcube (by positivity)
          _ = (p : ℝ) ^ 2 * ((α t) ^ 2 * (σ ^ 2 * ((s : ℝ) ^ 3 / 3))) := by ring
      calc L ^ 2 * ∑ i : Fin s, _
          ≤ L ^ 2 * ((p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg L)
        _ = L ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3) := by ring
    linarith
  have hbudget_scaled := mul_le_mul_of_nonneg_left hbudget_int hα
  rw [mul_add] at hbudget_scaled
  have hp_quad : (p : ℝ) * ((p : ℝ) - 1) + (p : ℝ) / 2 ≤ (p : ℝ) ^ 2 := by
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith
  have hnoise_le : (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 +
      (α t) ^ 2 * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) ≤
      (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * (s : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hp_quad
      (by positivity : 0 ≤ (α t) ^ 2 * L * σ ^ 2 * (s : ℝ))]
  let E0 := ∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
    (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P
  let G0 := ∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm
    π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P
  let S_inner := ∑ i : Fin s, ∑ j : Fin p, ∫ ω,
    ⟪BP.blockProj (σ_perm t i) (weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1)),
      BP.blockProj (σ_perm t i) (gradF (π t i j)
        (blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i.1 j.1))⟫_ℝ ∂P
  have h12 : -α t * S_inner ≤ α t * (-(1 / 2 : ℝ) * G0) +
      α t * (L ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3)) +
      (α t) ^ 2 * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
    linarith [hneg_step1, hbudget_scaled]
  have hstep3 : α t * (-(1 / 2 : ℝ) * G0) +
      α t * (L ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3)) +
      (α t) ^ 2 * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) +
      (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 ≤
      -(1 / 2 : ℝ) * α t * G0 +
      (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) := by
    have hlhs_eq : α t * (-(1 / 2 : ℝ) * G0) +
        α t * (L ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 * ((s : ℝ) ^ 3 / 3)) +
        (α t) ^ 2 * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1) +
        (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 =
        -(1 / 2 : ℝ) * α t * G0 +
        (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) -
        (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * (s : ℝ) +
        ((p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 +
          (α t) ^ 2 * L * σ ^ 2 * (s : ℝ) * (p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith [hlhs_eq, hnoise_le]
  have htot := add_le_add_right
    (le_trans (add_le_add_left h12 ((p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2)) hstep3) E0
  have h1_eq : E0 - α t * S_inner + (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2 =
      E0 + (-α t * S_inner + (p : ℝ) * (s : ℝ) * (α t) ^ 2 * (L / 2) * σ ^ 2) := by ring
  have h2_eq : E0 + (-(1 / 2 : ℝ) * α t * G0 +
      (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3)) =
      E0 - (1 / 2 : ℝ) * α t * G0 +
      (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) := by ring
  exact hsum_desc.trans (h1_eq.trans_le (htot.trans_eq h2_eq))

/-- **Global outer-iteration descent bound (`eq:main_bound2`)** under `HasUnbiasedBoundedStochGrad`.
-/
theorem outer_descent_bound_nonconvex {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (t : ℕ) (hα : 0 ≤ α t)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P) :
    (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) ∂P) ≤
      (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P) -
        (1 / 2 : ℝ) * α t * (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm
          π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P) +
        (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) :=
  outer_descent_bound_nonconvex_on MeasurableSet.univ BP hx₀ α σ_perm π hL (hcond.on Set.univ)
    hs hp t hα hπ hx₀_int fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _


end Papers.arxiv_2605_12432
