module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.TaylorOperators

import Mathlib.Tactic

/-!
# Order-5 Local Convergence of the Multivariate Three-Point Method

Formalizes the sharp local order-5 single-step Taylor remainder bound, error equation, and
convergence theorem for `threePointStep` / `threePointIter` around a simple root `α` in a real
Banach space and in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `threePointStep_sub_root_norm_le_order5`: single-step order-5 error bound
  `‖threePointStep F x - α - threePointErrorOp5 F α (fun _ ↦ x - α)‖ ≤ C * ‖x - α‖ ^ 6`.
* `exists_ball_fixedPointIter_tendsto_of_step_bound`, `threePointIter_hasErrorEquation_five`,
  `threePointIter_convergesOfOrder_five`, `threePointIter_hasErrorEquation_five_euclidean`,
  `threePointIter_convergesOfOrder_five_euclidean`: local order-5 error equation and convergence in
  Banach spaces and `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

* `ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`),
  Section 3, Theorem 1 (lines 166–350):
  - Error equation and local convergence around `α` (lines 167–170, 342–350):
    `threePointStep_sub_root_norm_le_order5`, `threePointIter_hasErrorEquation_five`,
    `threePointIter_convergesOfOrder_five`.

## Formalization notes

* In `arXiv:2601.15323v1`, Section 3, Theorem 1 states that the three-point iteration has order `6`
  for general multivariate systems (with a typo `ℝ^n → ℝ^m` for `ℝ^n → ℝ^n` and no explicit local
  ball hypothesis on `x⁽⁰⁾`). Because the bilinear operator `A₂` fails to be associative on general
  Banach spaces or `ℝ^n` (`n ≥ 2`), the `O(‖e‖⁵)` term `threePointErrorOp5` does not vanish in
  general, so the sharp general convergence order is `5` (order `6` holds when `A₂` is associative
  and in `1D`; see `OrderSixConvergence.lean`).
-/

@[expose] public section

open scoped Topology Ring Nat
open Filter Set Metric Finset

namespace Papers.arxiv_2601_15323

/-! ### Single-step 5th-order error expansion around a simple root -/

section StepOrderFive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma norm_pow_succ_le_of_le_one {e : E} (he : ‖e‖ ≤ 1) (n : ℕ) :
    ‖e‖ ^ (n + 1) ≤ ‖e‖ ^ n := by
  rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) he

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma norm_sq_le_of_le_one {e : E} (he : ‖e‖ ≤ 1) : ‖e‖ ^ 2 ≤ ‖e‖ := by
  simpa only [pow_one] using norm_pow_succ_le_of_le_one he 1

omit [CompleteSpace E] in
private lemma norm_dirOpB_two_le (F : E → E) (α v : E) :
    ‖dirOpB 2 F α v‖ ≤ ‖coeffA2 F α‖ * ‖v‖ := by
  simpa [coeffA2_def] using norm_dirOpB_succ_le 1 F α v

omit [CompleteSpace E] in
private lemma norm_dirOpB_three_le (F : E → E) (α v : E) :
    ‖dirOpB 3 F α v‖ ≤ ‖coeffA3 F α‖ * ‖v‖ ^ 2 := by
  simpa [coeffA3_def] using norm_dirOpB_succ_le 2 F α v

omit [CompleteSpace E] in
private lemma norm_fderiv_taylor_term (j : ℕ) (F : E → E) (α e v : E)
    (hF : ContDiffAt ℝ (j + 1) F α) :
    (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ (j + 1) (normalizedResidual F α) 0
      (Fin.cons v (fun _ ↦ e)) =
    ((j + 1 : ℕ) : ℝ) • coeffA (j + 1) F α (Fin.cons v (fun _ ↦ e)) := by
  rw [iteratedFDeriv_normalizedResidual_zero_eq_factorial_smul_coeffA hF,
    smul_apply, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    mul_comm ((j + 1 : ℕ) : ℝ), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]

private lemma exists_ball_normalizedResidual_bounds
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r)
    (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ e ∈ Metric.ball (0 : E) δ,
        let G := normalizedResidual F α
        ‖G e‖ ≤ C * ‖e‖ ∧ ‖G e - e‖ ≤ C * ‖e‖ ^ 2 ∧
        ‖G e - (e + coeffA2 F α ![e, e])‖ ≤ C * ‖e‖ ^ 3 ∧
        ‖G e - (e + coeffA2 F α ![e, e] + coeffA3 F α ![e, e, e])‖ ≤ C * ‖e‖ ^ 4 ∧
        ‖fderiv ℝ G e - 1‖ ≤ C * ‖e‖ ∧
        ‖fderiv ℝ G e - (1 + (2 : ℝ) • dirOpB 2 F α e)‖ ≤ C * ‖e‖ ^ 2 ∧
        ‖fderiv ℝ G e - (1 + (2 : ℝ) • dirOpB 2 F α e + (3 : ℝ) • dirOpB 3 F α e)‖ ≤
          C * ‖e‖ ^ 3 := by
  have hFα : ContDiffAt ℝ 6 F α :=
    hF.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hG6 := contDiffOn_normalizedResidual hF
  have hG4 := hG6.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)
  have hd2 : iteratedFDeriv ℝ 2 (normalizedResidual F α) 0 = (2 : ℝ) • coeffA2 F α := by
    rw [iteratedFDeriv_normalizedResidual_zero_eq_factorial_smul_coeffA (hFα.of_le (by norm_num)),
      coeffA2_def]; norm_num [Nat.factorial]
  have hd3 : iteratedFDeriv ℝ 3 (normalizedResidual F α) 0 = (6 : ℝ) • coeffA3 F α := by
    rw [iteratedFDeriv_normalizedResidual_zero_eq_factorial_smul_coeffA (hFα.of_le (by norm_num)),
      coeffA3_def]; norm_num [Nat.factorial]
  obtain ⟨δ₂, hδ₂, _, C₂, _, hT₂⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 2) (by norm_num) hr (hG6.of_le (by norm_num))
  obtain ⟨δ₃, hδ₃, _, C₃, _, hT₃⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 3) (by norm_num) hr (hG6.of_le (by norm_num))
  obtain ⟨δ₄, hδ₄, _, C₄, _, hT₄⟩ := exists_ball_taylorPolyEval_sub_le (p := 4) (by norm_num) hr hG4
  obtain ⟨δd₁, hδd₁, _, Cd₁, _, hdT₁⟩ :=
    exists_ball_fderiv_taylor_sub_le (p := 1) (by norm_num) hr (hG6.of_le (by norm_num))
  obtain ⟨δd₂, hδd₂, _, Cd₂, _, hdT₂⟩ :=
    exists_ball_fderiv_taylor_sub_le (p := 2) (by norm_num) hr (hG6.of_le (by norm_num))
  obtain ⟨δd₃, hδd₃, _, Cd₃, _, hdT₃⟩ :=
    exists_ball_fderiv_taylor_sub_le (p := 3) (by norm_num) hr hG4
  let δ : ℝ := min (min (min δ₂ δ₃) (min δ₄ δd₁)) (min (min δd₂ δd₃) (min r 1))
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₂ hδ₃) (lt_min hδ₄ hδd₁))
    (lt_min (lt_min hδd₂ hδd₃) (lt_min hr zero_lt_one))
  let C : ℝ := max (max (C₂ + 1) (max C₃ C₄)) (max Cd₁ (max Cd₂ Cd₃))
  have hC₂1 : C₂ + 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₃ : C₃ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC₄ : C₄ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCd₁ : Cd₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCd₂ : Cd₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCd₃ : Cd₃ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨δ, hδ, ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    C, by positivity, fun e he ↦ ?_⟩
  have he_lt : ‖e‖ < δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp he
  have he_norm : ‖e‖ < 1 := lt_of_lt_of_le he_lt
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hp2 : taylorPolyEval (normalizedResidual F α) 2 0 e = e := by
    rw [taylorPolyEval_two, normalizedResidual_zero hα,
      fderiv_normalizedResidual_zero (hFα.differentiableAt (by norm_num)) hunit,
      sub_zero, zero_add, ContinuousLinearMap.id_apply]
  have hp3 : taylorPolyEval (normalizedResidual F α) 3 0 e = e + coeffA2 F α ![e, e] := by
    rw [taylorPolyEval_succ, hp2, sub_zero, hd2,
      show (fun _ : Fin 2 ↦ e) = ![e, e] by ext i; fin_cases i <;> rfl,
      smul_apply, smul_smul]; norm_num [Nat.factorial]
  have hp4 : taylorPolyEval (normalizedResidual F α) 4 0 e =
      e + coeffA2 F α ![e, e] + coeffA3 F α ![e, e, e] := by
    rw [taylorPolyEval_succ, hp3, sub_zero, hd3,
      show (fun _ : Fin 3 ↦ e) = ![e, e, e] by ext i; fin_cases i <;> rfl,
      smul_apply, smul_smul]; norm_num [Nat.factorial]
  have hT₂e : ‖normalizedResidual F α e - e‖ ≤ C₂ * ‖e‖ ^ 2 := by
    have hb := hT₂ e (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) he)
    rwa [hp2, sub_zero] at hb
  have hG_sub_e : ‖normalizedResidual F α e - e‖ ≤ C * ‖e‖ ^ 2 :=
    hT₂e.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hG_le_e : ‖normalizedResidual F α e‖ ≤ C * ‖e‖ := by
    have h1 := norm_le_norm_sub_add (normalizedResidual F α e) e
    have h2 := mul_le_mul_of_nonneg_right hC₂1 (norm_nonneg e)
    have h3 := mul_le_mul_of_nonneg_left (norm_sq_le_of_le_one he_norm.le) (by positivity : 0 ≤ C₂)
    linarith
  have ht0 : ∀ v : E, (0 ! : ℝ)⁻¹ • iteratedFDeriv ℝ 1 (normalizedResidual F α) 0
      (Fin.cons v (fun _ : Fin 0 ↦ e - 0)) = v := fun v ↦ by
    rw [sub_zero, norm_fderiv_taylor_term 0 F α e v (hFα.of_le (by norm_num))]
    simp only [Nat.reduceAdd, Nat.cast_one, one_smul, coeffA_apply, Nat.factorial_one, inv_one,
      iteratedFDeriv_one_apply, Fin.cons_zero]
    exact (isUnit_iff_isInvertible.mp hunit).inverse_apply_self v
  have ht1 : ∀ v : E, (1 ! : ℝ)⁻¹ • iteratedFDeriv ℝ 2 (normalizedResidual F α) 0
      (Fin.cons v (fun _ : Fin 1 ↦ e - 0)) = (2 : ℝ) • dirOpB 2 F α e v := fun v ↦ by
    rw [sub_zero, norm_fderiv_taylor_term 1 F α e v (hFα.of_le (by norm_num))]; rfl
  have ht2 : ∀ v : E, (2 ! : ℝ)⁻¹ • iteratedFDeriv ℝ 3 (normalizedResidual F α) 0
      (Fin.cons v (fun _ : Fin 2 ↦ e - 0)) = (3 : ℝ) • dirOpB 3 F α e v := fun v ↦ by
    rw [sub_zero, norm_fderiv_taylor_term 2 F α e v (hFα.of_le (by norm_num))]; rfl
  refine ⟨hG_le_e, hG_sub_e, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hT₃ e (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) he)
    rw [hp3, sub_zero] at hb; exact hb.trans (mul_le_mul_of_nonneg_right hC₃ (by positivity))
  · have hb := hT₄ e (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) he)
    rw [hp4, sub_zero] at hb; exact hb.trans (mul_le_mul_of_nonneg_right hC₄ (by positivity))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hb := hdT₁ e (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) he) v
    rw [Finset.sum_range_one, ht0, sub_zero, pow_one] at hb; rw [sub_apply, one_apply_eq_self]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCd₁ (norm_nonneg _)) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hb := hdT₂ e (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) he) v
    rw [Finset.sum_range_succ, Finset.sum_range_one, ht0, ht1, sub_zero] at hb
    rw [sub_apply, add_apply, one_apply_eq_self, smul_apply]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCd₂ (by positivity)) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hb := hdT₃ e (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) he) v
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      ht0, ht1, ht2, sub_zero] at hb
    rw [sub_apply, add_apply, add_apply, one_apply_eq_self, smul_apply, smul_apply]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCd₃ (by positivity)) (norm_nonneg _))

omit [CompleteSpace E] in
private lemma norm_clm_sq_le (T : E →L[ℝ] E) : ‖T ^ 2‖ ≤ ‖T‖ ^ 2 := by
  rw [sq, sq]; exact norm_mul_le T T

omit [CompleteSpace E] in
private lemma norm_clm_cube_le (T : E →L[ℝ] E) : ‖T ^ 3‖ ≤ ‖T‖ ^ 3 := by
  calc ‖T ^ 3‖ = ‖T ^ 2 * T‖ := by rw [pow_succ]
    _ ≤ ‖T ^ 2‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ ‖T‖ ^ 2 * ‖T‖ := mul_le_mul_of_nonneg_right (norm_clm_sq_le T) (norm_nonneg T)
    _ = ‖T‖ ^ 3 := by ring

omit [CompleteSpace E] in
private lemma norm_clm_apply_le_pow {T : E →L[ℝ] E} {v : E} {c₁ c₂ r : ℝ} {k₁ k₂ : ℕ}
    (hT : ‖T‖ ≤ c₁ * r ^ k₁) (hv : ‖v‖ ≤ c₂ * r ^ k₂) (hc₁ : 0 ≤ c₁) (hr : 0 ≤ r) :
    ‖T v‖ ≤ c₁ * c₂ * r ^ (k₁ + k₂) :=
  (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hT hv (norm_nonneg _)
    (mul_nonneg hc₁ (pow_nonneg hr k₁))).trans (by rw [pow_add]; ring_nf; exact le_rfl))

private lemma inverse_one_add_order1_bound
    {T P : E →L[ℝ] E} {e : E} {K₁ K₂ : ℝ} (hT : ‖T‖ ≤ 1 / 2)
    (hTP : ‖T - P‖ ≤ K₁ * ‖e‖ ^ 2) (hT_lin : ‖T‖ ≤ K₂ * ‖e‖)
    (_hK₁ : 0 ≤ K₁) (_hK₂ : 0 ≤ K₂) :
    ‖((1 : E →L[ℝ] E) + T).inverse - (1 - P)‖ ≤ (K₁ + 2 * K₂ ^ 2) * ‖e‖ ^ 2 := by
  have hexp := inverse_one_add_expansion 2 (T := T) (by linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hexp
  have hrem2 : ‖(-T) ^ 2 * ((1 : E →L[ℝ] E) + T).inverse‖ ≤ 2 * K₂ ^ 2 * ‖e‖ ^ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_clm_sq_le _) (norm_inverse_one_add_le hT)
      (norm_nonneg _) (by positivity)).trans (by
      calc ‖-T‖ ^ 2 * 2 ≤ (K₂ * ‖e‖) ^ 2 * 2 := by rw [norm_neg]; gcongr
        _ = _ := by ring))
  have hdiff : ((1 : E →L[ℝ] E) + T).inverse - (1 - P) =
      -(T - P) + (-T) ^ 2 * ((1 : E →L[ℝ] E) + T).inverse := by
    conv_lhs => rw [hexp, neg_sq]
    rw [neg_sq]
    ext v
    simp only [add_apply, sub_apply, neg_apply, one_apply_eq_self, pow_two,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    abel
  rw [hdiff]
  have ht := norm_add_le (-(T - P)) ((-T) ^ 2 * ((1 : E →L[ℝ] E) + T).inverse)
  rw [norm_neg] at ht; linarith

private lemma inverse_one_add_order2_bound
    {T P : E →L[ℝ] E} {e : E} {K₁ K₂ : ℝ} (hT : ‖T‖ ≤ 1 / 2)
    (hTP : ‖T - P‖ ≤ K₁ * ‖e‖ ^ 3) (hP : ‖P‖ ≤ K₂ * ‖e‖)
    (he1 : ‖e‖ ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ‖((1 : E →L[ℝ] E) + T).inverse - (1 - P + P ^ 2)‖ ≤
      (K₁ + (2 * K₂ + K₁) * K₁ + 2 * (K₂ + K₁) ^ 3) * ‖e‖ ^ 3 := by
  have hexp := inverse_one_add_expansion 3 (T := T) (by linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hexp
  have hT_norm : ‖T‖ ≤ (K₂ + K₁) * ‖e‖ := by
    have h1 := norm_le_norm_sub_add T P
    have h2 := mul_le_mul_of_nonneg_left
      ((norm_pow_succ_le_of_le_one he1 2).trans (norm_sq_le_of_le_one he1)) hK₁
    norm_num only [Nat.reduceAdd] at h2
    have hring : (K₂ + K₁) * ‖e‖ = K₁ * ‖e‖ + K₂ * ‖e‖ := by ring
    linarith
  have hP2_sub : ‖T ^ 2 - P ^ 2‖ ≤ (2 * K₂ + K₁) * K₁ * ‖e‖ ^ 3 := by
    rw [show T ^ 2 - P ^ 2 = (T - P) * P + T * (T - P) by noncomm_ring]
    calc _ ≤ (K₁ * ‖e‖ ^ 3) * (K₂ * ‖e‖) + ((K₂ + K₁) * ‖e‖) * (K₁ * ‖e‖ ^ 3) :=
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
            (by gcongr)
      _ = (2 * K₂ + K₁) * K₁ * ‖e‖ ^ 4 := by ring
      _ ≤ (2 * K₂ + K₁) * K₁ * ‖e‖ ^ 3 :=
          mul_le_mul_of_nonneg_left (norm_pow_succ_le_of_le_one he1 3) (by positivity)
  have hrem3 : ‖(-T) ^ 3 * ((1 : E →L[ℝ] E) + T).inverse‖ ≤ 2 * (K₂ + K₁) ^ 3 * ‖e‖ ^ 3 :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_clm_cube_le _) (norm_inverse_one_add_le hT)
      (norm_nonneg _) (by positivity)).trans (by
      calc ‖-T‖ ^ 3 * 2 ≤ ((K₂ + K₁) * ‖e‖) ^ 3 * 2 := by rw [norm_neg]; gcongr
        _ = _ := by ring))
  have hdiff : ((1 : E →L[ℝ] E) + T).inverse - (1 - P + P ^ 2) =
      -(T - P) + (T ^ 2 - P ^ 2) + (-T) ^ 3 * ((1 : E →L[ℝ] E) + T).inverse := by
    have hneg3 : (-T) ^ 3 = -(T ^ 3) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, mul_neg]; rfl
    conv_lhs => rw [hexp, neg_sq, hneg3]
    rw [hneg3]
    ext v
    simp only [add_apply, sub_apply, neg_apply, one_apply_eq_self, pow_succ, pow_zero,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    abel
  rw [hdiff]
  have ht := (norm_add_le (-(T - P) + (T ^ 2 - P ^ 2))
    ((-T) ^ 3 * ((1 : E →L[ℝ] E) + T).inverse)).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_neg] at ht; linarith

omit [CompleteSpace E] in
private lemma poly_quad_rem_bound {B R : E →L[ℝ] E} {e : E} {cB cR : ℝ}
    (hB : ‖B‖ ≤ cB * ‖e‖) (hR : ‖R‖ ≤ cR * ‖e‖ ^ 2)
    (he1 : ‖e‖ ≤ 1) (hcB : 0 ≤ cB) (hcR : 0 ≤ cR) :
    ‖(1 - (B + R) + (B + R) ^ 2) - (1 - B - R + B ^ 2)‖ ≤
      (2 * cB * cR + cR ^ 2) * ‖e‖ ^ 3 := by
  rw [show (1 - (B + R) + (B + R) ^ 2) - (1 - B - R + B ^ 2) = B * R + R * B + R ^ 2 by
    noncomm_ring]
  calc _ ≤ (cB * ‖e‖) * (cR * ‖e‖ ^ 2) + (cR * ‖e‖ ^ 2) * (cB * ‖e‖) + (cR * ‖e‖ ^ 2) ^ 2 :=
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
          (norm_clm_sq_le _))).trans (by gcongr)
    _ = 2 * cB * cR * ‖e‖ ^ 3 + cR ^ 2 * ‖e‖ ^ 4 := by ring
    _ ≤ 2 * cB * cR * ‖e‖ ^ 3 + cR ^ 2 * ‖e‖ ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_left (norm_pow_succ_le_of_le_one he1 3) (sq_nonneg cR)
        norm_num only [Nat.reduceAdd] at h1; linarith
    _ = (2 * cB * cR + cR ^ 2) * ‖e‖ ^ 3 := by ring

private lemma inverse_one_add_split_order2_bound
    {U B R : E →L[ℝ] E} {e : E} {K₁ cB cR : ℝ} (hU : ‖U‖ ≤ 1 / 2)
    (hUR : ‖U - (B + R)‖ ≤ K₁ * ‖e‖ ^ 3) (hB : ‖B‖ ≤ cB * ‖e‖) (hR : ‖R‖ ≤ cR * ‖e‖ ^ 2)
    (he1 : ‖e‖ ≤ 1) (hK₁ : 0 ≤ K₁) (hcB : 0 ≤ cB) (hcR : 0 ≤ cR) :
    ‖((1 : E →L[ℝ] E) + U).inverse - (1 - B - R + B ^ 2)‖ ≤
      ((K₁ + (2 * (cB + cR) + K₁) * K₁ + 2 * (cB + cR + K₁) ^ 3) +
        (2 * cB * cR + cR ^ 2)) * ‖e‖ ^ 3 := by
  have hBR : ‖B + R‖ ≤ (cB + cR) * ‖e‖ := by
    have h1 := norm_add_le B R
    have h2 := hR.trans (mul_le_mul_of_nonneg_left (norm_sq_le_of_le_one he1) hcR); linarith
  rw [show ((1 : E →L[ℝ] E) + U).inverse - (1 - B - R + B ^ 2) =
    (((1 : E →L[ℝ] E) + U).inverse - (1 - (B + R) + (B + R) ^ 2)) +
      ((1 - (B + R) + (B + R) ^ 2) - (1 - B - R + B ^ 2)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (inverse_one_add_order2_bound hU hUR hBR he1 hK₁
    (by positivity)) (poly_quad_rem_bound hB hR he1 hcB hcR)).trans (by rw [← add_mul]))

omit [CompleteSpace E] in
private lemma poly_prod3_rem_norm
    {X Y Z : E →L[ℝ] E} {e : E} {cX cY cZ : ℝ}
    (hX : ‖X‖ ≤ cX * ‖e‖) (hY : ‖Y‖ ≤ cY * ‖e‖ ^ 2) (hZ : ‖Z‖ ≤ cZ * ‖e‖ ^ 2)
    (he1 : ‖e‖ ≤ 1) (hcX : 0 ≤ cX) (hcY : 0 ≤ cY) (hcZ : 0 ≤ cZ) :
    ‖(1 + X + (3 / 2 : ℝ) • Y - (3 : ℝ) • Z + X ^ 2) *
      (1 + X + (3 / 2 : ℝ) • Y + Z) *
      (1 - (2 : ℝ) • X - (3 : ℝ) • Y + (4 : ℝ) • X ^ 2) -
      (1 + ((2 : ℝ) • X ^ 2 - (2 : ℝ) • Z))‖ ≤
    800 * (cX + cY + cZ + 1) ^ 6 * ‖e‖ ^ 3 := by
  let A₂ : E →L[ℝ] E := (3 / 2 : ℝ) • Y - (3 : ℝ) • Z + X ^ 2
  let B₂ : E →L[ℝ] E := (3 / 2 : ℝ) • Y + Z
  let C₂ : E →L[ℝ] E := -(3 : ℝ) • Y + (4 : ℝ) • X ^ 2
  let D₂ : E →L[ℝ] E := (3 : ℝ) • Y - (2 : ℝ) • Z + (2 : ℝ) • X ^ 2
  have hsplit : (1 + X + (3 / 2 : ℝ) • Y - (3 : ℝ) • Z + X ^ 2) *
      (1 + X + (3 / 2 : ℝ) • Y + Z) * (1 - (2 : ℝ) • X - (3 : ℝ) • Y + (4 : ℝ) • X ^ 2) -
      (1 + ((2 : ℝ) • X ^ 2 - (2 : ℝ) • Z)) =
      (2 : ℝ) • (X * C₂) + D₂ * (-(2 : ℝ) • X + C₂) +
        (X * B₂ + A₂ * (X + B₂)) * (1 - (2 : ℝ) • X + C₂) := by
    ext v
    dsimp only [A₂, B₂, C₂, D₂]
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, sq,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul]
    module
  let M : ℝ := cX + cY + cZ + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith
  have he2 : ‖e‖ ^ 2 ≤ ‖e‖ := norm_sq_le_of_le_one he1
  have hMpow : ∀ k : ℕ, M ^ k ≤ M ^ (k + 1) := fun k ↦ by
    rw [pow_succ']; exact le_mul_of_one_le_left (by positivity) hM1
  have hM2 : M ≤ M ^ 2 := by simpa only [pow_one] using hMpow 1
  have hM3 := hMpow 2; have hM4 := hMpow 3; have hM5 := hMpow 4; have hM6 := hMpow 5
  norm_num only [Nat.reduceAdd] at hM3 hM4 hM5 hM6
  have hX1 : ‖X‖ ≤ M * ‖e‖ :=
    hX.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have hY2 : ‖Y‖ ≤ M * ‖e‖ ^ 2 :=
    hY.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity))
  have hZ2 : ‖Z‖ ≤ M * ‖e‖ ^ 2 :=
    hZ.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity))
  have hY2' := hY2.trans (mul_le_mul_of_nonneg_right hM2 (by positivity))
  have hZ2' := hZ2.trans (mul_le_mul_of_nonneg_right hM2 (by positivity))
  have hX2 : ‖X ^ 2‖ ≤ M ^ 2 * ‖e‖ ^ 2 :=
    (norm_clm_sq_le _).trans (by calc ‖X‖ ^ 2 ≤ (M * ‖e‖) ^ 2 := by gcongr
      _ = M ^ 2 * ‖e‖ ^ 2 := by ring)
  have hme2 : 0 ≤ M ^ 2 * ‖e‖ ^ 2 := by positivity
  have hA₂ : ‖A₂‖ ≤ 6 * M ^ 2 * ‖e‖ ^ 2 := by
    have ht := (norm_add_le ((3 / 2 : ℝ) • Y - (3 : ℝ) • Z) (X ^ 2)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_smul, norm_smul] at ht; norm_num at ht
    dsimp only [A₂]; linarith
  have hB₂ : ‖B₂‖ ≤ 3 * M * ‖e‖ ^ 2 := by
    have ht := norm_add_le ((3 / 2 : ℝ) • Y) Z
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
    have hme2' : 0 ≤ M * ‖e‖ ^ 2 := by positivity
    dsimp only [B₂]; linarith
  have hC₂ : ‖C₂‖ ≤ 7 * M ^ 2 * ‖e‖ ^ 2 := by
    dsimp only [C₂]; rw [neg_smul]
    have ht := norm_add_le (-((3 : ℝ) • Y)) ((4 : ℝ) • X ^ 2)
    rw [norm_neg, norm_smul, norm_smul] at ht; norm_num at ht; linarith
  have hD₂ : ‖D₂‖ ≤ 7 * M ^ 2 * ‖e‖ ^ 2 := by
    have ht := (norm_add_le ((3 : ℝ) • Y - (2 : ℝ) • Z) ((2 : ℝ) • X ^ 2)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_smul, norm_smul, norm_smul] at ht; norm_num at ht
    dsimp only [D₂]; linarith
  have t1 : ‖(2 : ℝ) • (X * C₂)‖ ≤ 14 * M ^ 3 * ‖e‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * ‖X * C₂‖ ≤ 2 * (‖X‖ * ‖C₂‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ ≤ 2 * ((M * ‖e‖) * (7 * M ^ 2 * ‖e‖ ^ 2)) := by gcongr
      _ = 14 * M ^ 3 * ‖e‖ ^ 3 := by ring
  have t2 : ‖D₂ * (-(2 : ℝ) • X + C₂)‖ ≤ 63 * M ^ 4 * ‖e‖ ^ 3 := by
    have hC' : ‖-(2 : ℝ) • X + C₂‖ ≤ 9 * M ^ 2 * ‖e‖ := by
      rw [neg_smul]
      have ht := norm_add_le (-((2 : ℝ) • X)) C₂
      rw [norm_neg, norm_smul] at ht; norm_num at ht
      have h1 := hX1.trans (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _))
      have h2 := hC₂.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
      have hme1 : 0 ≤ M ^ 2 * ‖e‖ := by positivity
      linarith
    calc _ ≤ (7 * M ^ 2 * ‖e‖ ^ 2) * (9 * M ^ 2 * ‖e‖) := (norm_mul_le _ _).trans (by gcongr)
      _ = 63 * M ^ 4 * ‖e‖ ^ 3 := by ring
  have t3 : ‖(X * B₂ + A₂ * (X + B₂)) * (1 - (2 : ℝ) • X + C₂)‖ ≤ 270 * M ^ 5 * ‖e‖ ^ 3 := by
    have hXB : ‖X + B₂‖ ≤ 4 * M * ‖e‖ := by
      have h1 := hB₂.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
      have h2 := norm_add_le X B₂; nlinarith only [h1, h2, hX1]
    have hB₂' := hB₂.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by positivity)) (by positivity))
    have hR1 : ‖X * B₂ + A₂ * (X + B₂)‖ ≤ 27 * M ^ 3 * ‖e‖ ^ 3 := by
      calc _ ≤ (M * ‖e‖) * (3 * M ^ 2 * ‖e‖ ^ 2) + (6 * M ^ 2 * ‖e‖ ^ 2) * (4 * M * ‖e‖) :=
            ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
              (by gcongr)
        _ = 27 * M ^ 3 * ‖e‖ ^ 3 := by ring
    have hF3 : ‖(1 : E →L[ℝ] E) - (2 : ℝ) • X + C₂‖ ≤ 10 * M ^ 2 := by
      have hid1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h1M : (1 : ℝ) ≤ M ^ 2 := hM1.trans hM2
      have ht := (norm_add_le ((1 : E →L[ℝ] E) - (2 : ℝ) • X) C₂).trans
        (add_le_add (norm_sub_le _ _) le_rfl)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
      have h1 := (hX1.trans (mul_le_of_le_one_right (by positivity) he1)).trans hM2
      have h2 := hC₂.trans (mul_le_of_le_one_right (by positivity) (he2.trans he1)); linarith
    calc _ ≤ (27 * M ^ 3 * ‖e‖ ^ 3) * (10 * M ^ 2) := (norm_mul_le _ _).trans (by gcongr)
      _ = 270 * M ^ 5 * ‖e‖ ^ 3 := by ring
  rw [hsplit]
  have htri := (norm_add_le ((2 : ℝ) • (X * C₂) + D₂ * (-(2 : ℝ) • X + C₂))
    ((X * B₂ + A₂ * (X + B₂)) * (1 - (2 : ℝ) • X + C₂))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have he3_nn : 0 ≤ ‖e‖ ^ 3 := by positivity
  have ht1 := t1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM4.trans (hM5.trans hM6)) (by positivity)) he3_nn)
  have ht2 := t2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM5.trans hM6) (by positivity)) he3_nn)
  have ht3 := t3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM6 (by positivity)) he3_nn)
  dsimp only [M] at ht1 ht2 ht3
  have hpos : 0 ≤ (cX + cY + cZ + 1) ^ 6 * ‖e‖ ^ 3 := by positivity
  rw [mul_assoc (800 : ℝ)]; linarith

private lemma newton_substep_bounds
    {F : E → E} {α : E} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {e : E} (he1 : ‖e‖ ≤ 1)
    (hGe : ‖normalizedResidual F α e‖ ≤ C₁ * ‖e‖)
    (hGe1 : ‖normalizedResidual F α e - e‖ ≤ C₁ * ‖e‖ ^ 2)
    (hGe2 : ‖normalizedResidual F α e - (e + coeffA2 F α ![e, e])‖ ≤ C₁ * ‖e‖ ^ 3)
    (hd0_1 : ‖fderiv ℝ (normalizedResidual F α) e - 1‖ ≤ C₁ * ‖e‖)
    (hd0_2 : ‖fderiv ℝ (normalizedResidual F α) e - (1 + (2 : ℝ) • dirOpB 2 F α e)‖ ≤
      C₁ * ‖e‖ ^ 2)
    (hd0_half : ‖fderiv ℝ (normalizedResidual F α) e - 1‖ ≤ 1 / 2) :
    let G := normalizedResidual F α; let y := e - (fderiv ℝ G e).inverse (G e)
    let a₂ := ‖coeffA2 F α‖
    ‖(fderiv ℝ G e).inverse‖ ≤ 2 ∧ ‖y‖ ≤ (C₁ + 2 * C₁ ^ 2) * ‖e‖ ^ 2 ∧
    ‖y - coeffA2 F α ![e, e]‖ ≤
      ((1 + 2 * a₂) * C₁ + (C₁ + 2 * C₁ ^ 2) * C₁ + 2 * a₂ ^ 2) * ‖e‖ ^ 3 := by
  set G := normalizedResidual F α; set a₂ := ‖coeffA2 F α‖
  have hd0_eq : fderiv ℝ G e = 1 + (fderiv ℝ G e - 1) := by abel
  have hinv0_norm : ‖(fderiv ℝ G e).inverse‖ ≤ 2 := by
    rw [hd0_eq]; exact norm_inverse_one_add_le hd0_half
  have hinv0_sub1 : ‖(fderiv ℝ G e).inverse - 1‖ ≤ 2 * C₁ * ‖e‖ := by
    have hid : ((1 : E →L[ℝ] E) + (fderiv ℝ G e - 1)).inverse - 1 =
        -((fderiv ℝ G e - 1) * ((1 : E →L[ℝ] E) + (fderiv ℝ G e - 1)).inverse) := by
      have h1 := inverse_one_add_expansion 1 (T := fderiv ℝ G e - 1) (by linarith)
      simp only [Finset.sum_range_one, pow_zero, pow_one] at h1
      conv_lhs => rw [h1, add_sub_cancel_left, neg_mul]
    rw [hd0_eq, hid, norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_mul hd0_1 (norm_inverse_one_add_le hd0_half)
      (norm_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl))
  have hinv0_sub1_approx : ‖(fderiv ℝ G e).inverse - (1 - (2 : ℝ) • dirOpB 2 F α e)‖ ≤
      (C₁ + 2 * C₁ ^ 2) * ‖e‖ ^ 2 := by
    conv_lhs at hd0_2 => rw [hd0_eq]
    rw [sub_add_eq_sub_sub, add_sub_cancel_left] at hd0_2
    rw [hd0_eq]
    exact inverse_one_add_order1_bound hd0_half hd0_2 hd0_1 hC₁ hC₁
  set y : E := e - (fderiv ℝ G e).inverse (G e)
  have hy_norm : ‖y‖ ≤ (C₁ + 2 * C₁ ^ 2) * ‖e‖ ^ 2 := by
    rw [show y = (e - G e) - ((fderiv ℝ G e).inverse - 1) (G e) by
      dsimp only [y]; rw [sub_apply, one_apply_eq_self]; abel]
    calc _ ≤ ‖G e - e‖ + ‖(fderiv ℝ G e).inverse - 1‖ * ‖G e‖ := by
          have ht := (norm_sub_le (e - G e) (((fderiv ℝ G e).inverse - 1) (G e))).trans
            (add_le_add_right (ContinuousLinearMap.le_opNorm
              ((fderiv ℝ G e).inverse - 1) (G e)) ‖e - G e‖)
          rwa [norm_sub_rev e (G e)] at ht
      _ ≤ C₁ * ‖e‖ ^ 2 + (2 * C₁ * ‖e‖) * (C₁ * ‖e‖) := by gcongr
      _ = (C₁ + 2 * C₁ ^ 2) * ‖e‖ ^ 2 := by ring
  have hy_sub_y₂ : ‖y - coeffA2 F α ![e, e]‖ ≤
      ((1 + 2 * a₂) * C₁ + (C₁ + 2 * C₁ ^ 2) * C₁ + 2 * a₂ ^ 2) * ‖e‖ ^ 3 := by
    have hb2e := dirOpB_two_apply F α e e
    have hB2_norm : ‖dirOpB 2 F α e‖ ≤ a₂ * ‖e‖ := norm_dirOpB_two_le F α e
    have h1B_norm : ‖(1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e‖ ≤ 1 + 2 * a₂ := by
      have ht := norm_sub_le (1 : E →L[ℝ] E) ((2 : ℝ) • dirOpB 2 F α e)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
      have h1id : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hb' := hB2_norm.trans (mul_le_of_le_one_right (norm_nonneg _) he1); linarith
    have hy₂_norm : ‖coeffA2 F α ![e, e]‖ ≤ a₂ * ‖e‖ ^ 2 := by
      simpa [a₂, sq, mul_assoc] using norm_coeffA2_pair_le F α e e
    have h3 : ‖(2 : ℝ) • dirOpB 2 F α e (coeffA2 F α ![e, e])‖ ≤
        2 * (‖dirOpB 2 F α e‖ * ‖coeffA2 F α ![e, e]‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    rw [show y - coeffA2 F α ![e, e] =
        -(((1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e) (G e - (e + coeffA2 F α ![e, e]))) -
          ((fderiv ℝ G e).inverse - ((1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e)) (G e) +
          (2 : ℝ) • dirOpB 2 F α e (coeffA2 F α ![e, e]) by
      simp only [y, sub_apply, one_apply_eq_self, smul_apply, map_sub, map_add, hb2e]; module]
    calc _ ≤ ‖(1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e‖ * ‖G e - (e + coeffA2 F α ![e, e])‖ +
            ‖(fderiv ℝ G e).inverse - (1 - (2 : ℝ) • dirOpB 2 F α e)‖ * ‖G e‖ +
            2 * (‖dirOpB 2 F α e‖ * ‖coeffA2 F α ![e, e]‖) := by
          have ht := (norm_add_le
            (-(((1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e) (G e - (e + coeffA2 F α ![e, e]))) -
              ((fderiv ℝ G e).inverse - ((1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e)) (G e))
            ((2 : ℝ) • dirOpB 2 F α e (coeffA2 F α ![e, e]))).trans
            (add_le_add (norm_sub_le _ _) le_rfl)
          rw [norm_neg] at ht
          have h1 := ContinuousLinearMap.le_opNorm
            ((1 : E →L[ℝ] E) - (2 : ℝ) • dirOpB 2 F α e) (G e - (e + coeffA2 F α ![e, e]))
          have h2 := ContinuousLinearMap.le_opNorm
            ((fderiv ℝ G e).inverse - (1 - (2 : ℝ) • dirOpB 2 F α e)) (G e)
          linarith
      _ ≤ (1 + 2 * a₂) * (C₁ * ‖e‖ ^ 3) + ((C₁ + 2 * C₁ ^ 2) * ‖e‖ ^ 2) * (C₁ * ‖e‖) +
            2 * ((a₂ * ‖e‖) * (a₂ * ‖e‖ ^ 2)) := by gcongr
      _ = ((1 + 2 * a₂) * C₁ + (C₁ + 2 * C₁ ^ 2) * C₁ + 2 * a₂ ^ 2) * ‖e‖ ^ 3 := by ring
  exact ⟨hinv0_norm, hy_norm, hy_sub_y₂⟩

omit [CompleteSpace E] in
private lemma fderiv_y_substep_bound
    {F : E → E} {α : E} {C₁ K_y K_y₃ : ℝ} (hC₁ : 0 ≤ C₁)
    {e y : E} (he1 : ‖e‖ ≤ 1)
    (hy_norm : ‖y‖ ≤ K_y * ‖e‖ ^ 2)
    (hy_sub : ‖y - coeffA2 F α ![e, e]‖ ≤ K_y₃ * ‖e‖ ^ 3)
    (hd1_2 : ‖fderiv ℝ (normalizedResidual F α) y - (1 + (2 : ℝ) • dirOpB 2 F α y)‖ ≤
      C₁ * ‖y‖ ^ 2) :
    ‖fderiv ℝ (normalizedResidual F α) y - (1 + (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e]))‖ ≤
      (C₁ * K_y ^ 2 + 2 * ‖coeffA2 F α‖ * K_y₃) * ‖e‖ ^ 3 := by
  set G := normalizedResidual F α; set a₂ := ‖coeffA2 F α‖
  have hB_diff : dirOpB 2 F α y - dirOpB 2 F α (coeffA2 F α ![e, e]) =
      dirOpB 2 F α (y - coeffA2 F α ![e, e]) := by
    ext v; rw [sub_apply, dirOpB_two_apply, dirOpB_two_apply, dirOpB_two_apply,
      ← sub_add_cancel y (coeffA2 F α ![e, e]), coeffA2_add_right]; abel_nf
  have hck := mul_le_mul_of_nonneg_left (norm_pow_succ_le_of_le_one he1 3)
    (by positivity : 0 ≤ C₁ * K_y ^ 2)
  norm_num only [Nat.reduceAdd] at hck
  rw [show fderiv ℝ G y - (1 + (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e])) =
    (fderiv ℝ G y - (1 + (2 : ℝ) • dirOpB 2 F α y)) +
      (2 : ℝ) • (dirOpB 2 F α y - dirOpB 2 F α (coeffA2 F α ![e, e])) by module, hB_diff]
  calc _ ≤ C₁ * ‖y‖ ^ 2 + 2 * (a₂ * ‖y - coeffA2 F α ![e, e]‖) := by
        have ht := norm_add_le (fderiv ℝ G y - (1 + (2 : ℝ) • dirOpB 2 F α y))
          ((2 : ℝ) • dirOpB 2 F α (y - coeffA2 F α ![e, e]))
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
        exact ht.trans (add_le_add hd1_2 (mul_le_mul_of_nonneg_left
          (norm_dirOpB_two_le F α _) (by positivity)))
    _ ≤ C₁ * (K_y * ‖e‖ ^ 2) ^ 2 + 2 * (a₂ * (K_y₃ * ‖e‖ ^ 3)) := by gcongr
    _ = C₁ * K_y ^ 2 * ‖e‖ ^ 4 + 2 * a₂ * K_y₃ * ‖e‖ ^ 3 := by ring
    _ ≤ (C₁ * K_y ^ 2 + 2 * a₂ * K_y₃) * ‖e‖ ^ 3 := by linarith

omit [CompleteSpace E] in
private lemma norm_z3_le (F : E → E) (α e : E) :
    ‖(2⁻¹ : ℝ) • coeffA3 F α ![e, e, e] + coeffA2 F α ![coeffA2 F α ![e, e], e]‖ ≤
      ((1 / 2 : ℝ) * ‖coeffA3 F α‖ + ‖coeffA2 F α‖ ^ 2) * ‖e‖ ^ 3 := by
  have h3 := norm_coeffA3_triple_le F α e e e
  have h2a := norm_coeffA2_pair_le F α e e
  have h2b := norm_coeffA2_pair_le F α (coeffA2 F α ![e, e]) e
  have hsm : ‖(2⁻¹ : ℝ) • coeffA3 F α ![e, e, e]‖ = (1 / 2 : ℝ) * ‖coeffA3 F α ![e, e, e]‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; norm_num
  calc _ ≤ (1 / 2 : ℝ) * ‖coeffA3 F α ![e, e, e]‖ + ‖coeffA2 F α ![coeffA2 F α ![e, e], e]‖ := by
        rw [← hsm]; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖coeffA3 F α‖ * ‖e‖ * ‖e‖ * ‖e‖) +
          ‖coeffA2 F α‖ * (‖coeffA2 F α‖ * ‖e‖ * ‖e‖) * ‖e‖ := by
        gcongr; exact h2b.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2a (norm_nonneg _)) (norm_nonneg _))
    _ = ((1 / 2 : ℝ) * ‖coeffA3 F α‖ + ‖coeffA2 F α‖ ^ 2) * ‖e‖ ^ 3 := by ring

omit [CompleteSpace E] in
private lemma norm_dirOpB2_y2_le (F : E → E) (α e : E) :
    ‖dirOpB 2 F α (coeffA2 F α ![e, e])‖ ≤ ‖coeffA2 F α‖ ^ 2 * ‖e‖ ^ 2 :=
  (norm_dirOpB_two_le F α _).trans (by
    have h2 : ‖coeffA2 F α ![e, e]‖ ≤ ‖coeffA2 F α‖ * ‖e‖ ^ 2 := by
      simpa [sq, mul_assoc] using norm_coeffA2_pair_le F α e e
    calc ‖coeffA2 F α‖ * ‖coeffA2 F α ![e, e]‖ ≤ ‖coeffA2 F α‖ * (‖coeffA2 F α‖ * ‖e‖ ^ 2) := by
          gcongr
      _ = _ := by ring)

omit [CompleteSpace E] in
private lemma norm_dirOpB2_sq_le (F : E → E) (α e : E) :
    ‖(dirOpB 2 F α e) ^ 2‖ ≤ ‖coeffA2 F α‖ ^ 2 * ‖e‖ ^ 2 :=
  (norm_clm_sq_le _).trans (by
    calc ‖dirOpB 2 F α e‖ ^ 2 ≤ (‖coeffA2 F α‖ * ‖e‖) ^ 2 := by
          gcongr; exact norm_dirOpB_two_le F α e
      _ = _ := by ring)

private noncomputable def stepKZ4 (C₁ K_d₁ a₂ a₃ : ℝ) : ℝ :=
  let K_S := (C₁ + K_d₁) / 2; let P_S_norm := a₂ + (3 / 2 : ℝ) * a₃ + a₂ ^ 2
  let K_QS := (K_S + (2 * (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2)) + K_S) * K_S +
    2 * (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) + K_S) ^ 3) +
    (2 * a₂ * ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) ^ 2)
  (1 + P_S_norm + a₂ ^ 2) * C₁ + K_QS * C₁ +
    2 * a₂ * a₃ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * (a₂ + a₃) + a₂ ^ 2 * (a₂ + a₃)

private noncomputable def stepKM3 (C₁ K_d₁ a₂ a₃ : ℝ) : ℝ :=
  let K_QN := ((3 * K_d₁ + C₁) / 2 +
    (2 * (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2)) + (3 * K_d₁ + C₁) / 2) * ((3 * K_d₁ + C₁) / 2) +
    2 * (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) + (3 * K_d₁ + C₁) / 2) ^ 3) +
    (2 * a₂ * ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) ^ 2)
  let K₂ := 2 * a₂ + 3 * a₃
  let K_inv₀ := C₁ + (2 * K₂ + C₁) * C₁ + 2 * (K₂ + C₁) ^ 3 + 12 * a₂ * a₃ + 9 * a₃ ^ 2
  K_QN * 4 + 4 * (C₁ + K_d₁) + 4 * K_inv₀ + 800 * (a₂ + a₃ + a₂ ^ 2 + 1) ^ 6

private lemma stepKZ4_nonneg {C₁ K_d₁ a₂ a₃ : ℝ}
    (hC₁ : 0 ≤ C₁) (hKd₁ : 0 ≤ K_d₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    0 ≤ stepKZ4 C₁ K_d₁ a₂ a₃ := by dsimp only [stepKZ4]; positivity

private lemma stepKM3_nonneg {C₁ K_d₁ a₂ a₃ : ℝ}
    (hC₁ : 0 ≤ C₁) (hKd₁ : 0 ≤ K_d₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    0 ≤ stepKM3 C₁ K_d₁ a₂ a₃ := by dsimp only [stepKM3]; positivity

private lemma inv_two_smul_one_add {U : E →L[ℝ] E} (hU : ‖U‖ ≤ 1 / 2) :
    ((2 : ℝ) • ((1 : E →L[ℝ] E) + U)).inverse = (2⁻¹ : ℝ) • (1 + U).inverse := by
  have hu := isUnit_one_add_of_norm_lt_one (T := U) (by linarith)
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · ext v; rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_smul, (isUnit_iff_isInvertible.mp hu).self_apply_inverse v]; module
  · ext v; rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_smul, (isUnit_iff_isInvertible.mp hu).inverse_apply_self v]; module

omit [CompleteSpace E] in
private lemma fderiv_average_step_bounds
    {F : E → E} {α : E} {C₁ K_d₁ : ℝ} (hC₁ : 0 ≤ C₁) (hKd₁ : 0 ≤ K_d₁) {e y : E} (he1 : ‖e‖ ≤ 1)
    (hd0_3 : ‖fderiv ℝ (normalizedResidual F α) e -
      (1 + (2 : ℝ) • dirOpB 2 F α e + (3 : ℝ) • dirOpB 3 F α e)‖ ≤ C₁ * ‖e‖ ^ 3)
    (hd1_sub : ‖fderiv ℝ (normalizedResidual F α) y -
      (1 + (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e]))‖ ≤ K_d₁ * ‖e‖ ^ 3)
    (hsmall : (C₁ + K_d₁ + ‖coeffA2 F α‖ + (3 / 2 : ℝ) * ‖coeffA3 F α‖ +
      3 * ‖coeffA2 F α‖ ^ 2) * ‖e‖ ≤ 1 / 2) :
    let G := normalizedResidual F α; let B₂ := dirOpB 2 F α e; let B₃ := dirOpB 3 F α e
    let R_S : E →L[ℝ] E := (3 / 2 : ℝ) • B₃ + dirOpB 2 F α (coeffA2 F α ![e, e])
    let U_S : E →L[ℝ] E := (2⁻¹ : ℝ) • ((fderiv ℝ G e - 1) + (fderiv ℝ G y - 1))
    let P_S : E →L[ℝ] E := B₂ + R_S
    let a₂ := ‖coeffA2 F α‖; let a₃ := ‖coeffA3 F α‖
    ‖U_S - P_S‖ ≤ ((C₁ + K_d₁) / 2) * ‖e‖ ^ 3 ∧
    ‖R_S‖ ≤ ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * ‖e‖ ^ 2 ∧
    ‖P_S‖ ≤ (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2)) * ‖e‖ ∧
    ‖U_S‖ ≤ 1 / 2 := by
  set G := normalizedResidual F α; set a₂ := ‖coeffA2 F α‖; set a₃ := ‖coeffA3 F α‖
  set B₂ := dirOpB 2 F α e; set B₃ := dirOpB 3 F α e; set B₂y := dirOpB 2 F α (coeffA2 F α ![e, e])
  have ha₂sq : 0 ≤ a₂ ^ 2 := sq_nonneg a₂
  have he2 : ‖e‖ ^ 2 ≤ ‖e‖ := norm_sq_le_of_le_one he1
  have he3 : ‖e‖ ^ 3 ≤ ‖e‖ := (norm_pow_succ_le_of_le_one he1 2).trans he2
  let K_S := (C₁ + K_d₁) / 2; let R_S : E →L[ℝ] E := (3 / 2 : ℝ) • B₃ + B₂y
  let U_S : E →L[ℝ] E := (2⁻¹ : ℝ) • ((fderiv ℝ G e - 1) + (fderiv ℝ G y - 1))
  let P_S : E →L[ℝ] E := B₂ + R_S
  have hUS_sub : ‖U_S - P_S‖ ≤ K_S * ‖e‖ ^ 3 := by
    rw [show U_S - P_S = (2⁻¹ : ℝ) • ((fderiv ℝ G e - (1 + (2 : ℝ) • B₂ + (3 : ℝ) • B₃)) +
      (fderiv ℝ G y - (1 + (2 : ℝ) • B₂y))) by dsimp only [U_S, P_S, R_S]; module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2⁻¹ * (C₁ * ‖e‖ ^ 3 + K_d₁ * ‖e‖ ^ 3) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add hd0_3 hd1_sub)
      _ = K_S * ‖e‖ ^ 3 := by dsimp only [K_S]; ring
  have hRS_norm : ‖R_S‖ ≤ ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * ‖e‖ ^ 2 := by
    dsimp only [R_S]; have ht := norm_add_le ((3 / 2 : ℝ) • B₃) B₂y
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
    have h1 := mul_le_mul_of_nonneg_left
      (norm_dirOpB_three_le F α e) (by positivity : (0 : ℝ) ≤ 3 / 2)
    have h2 := norm_dirOpB2_y2_le F α e; linarith
  have hPS_norm : ‖P_S‖ ≤ (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2)) * ‖e‖ := by
    dsimp only [P_S]; have h1 := norm_add_le B₂ R_S; have h2 := norm_dirOpB_two_le F α e
    have h3 := hRS_norm.trans (mul_le_mul_of_nonneg_left he2 (by positivity)); linarith
  have hsmall' : (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ≤ 1 / 2 := by
    simpa [a₂, a₃] using hsmall
  have hUS_half : ‖U_S‖ ≤ 1 / 2 := by
    have h1 := norm_le_norm_sub_add U_S P_S
    have h2 := mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ K_S)
    have h3 : K_S + (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2)) ≤
        C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2 := by dsimp only [K_S]; linarith
    linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg e)]
  exact ⟨hUS_sub, hRS_norm, hPS_norm, hUS_half⟩

private lemma z_substep_bound
    {F : E → E} {α : E} (hF2 : ContDiffAt ℝ 2 F α)
    {C₁ K_d₁ : ℝ} (hC₁ : 0 ≤ C₁) (hKd₁ : 0 ≤ K_d₁) {e y : E} (he1 : ‖e‖ ≤ 1)
    (hGe : ‖normalizedResidual F α e‖ ≤ C₁ * ‖e‖)
    (hGe3 : ‖normalizedResidual F α e -
      (e + coeffA2 F α ![e, e] + coeffA3 F α ![e, e, e])‖ ≤ C₁ * ‖e‖ ^ 4)
    (hd0_3 : ‖fderiv ℝ (normalizedResidual F α) e -
      (1 + (2 : ℝ) • dirOpB 2 F α e + (3 : ℝ) • dirOpB 3 F α e)‖ ≤ C₁ * ‖e‖ ^ 3)
    (hd1_sub : ‖fderiv ℝ (normalizedResidual F α) y -
      (1 + (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e]))‖ ≤ K_d₁ * ‖e‖ ^ 3)
    (hsmall : (C₁ + K_d₁ + ‖coeffA2 F α‖ + (3 / 2 : ℝ) * ‖coeffA3 F α‖ +
      3 * ‖coeffA2 F α‖ ^ 2) * ‖e‖ ≤ 1 / 2) :
    let G := normalizedResidual F α
    let z := e - (2 : ℝ) • (fderiv ℝ G e + fderiv ℝ G y).inverse (G e)
    let z₃ := (2⁻¹ : ℝ) • coeffA3 F α ![e, e, e] + coeffA2 F α ![coeffA2 F α ![e, e], e]
    let K_z₄ := stepKZ4 C₁ K_d₁ ‖coeffA2 F α‖ ‖coeffA3 F α‖
    ‖z - z₃‖ ≤ K_z₄ * ‖e‖ ^ 4 ∧
    ‖z‖ ≤ ((1 / 2 : ℝ) * ‖coeffA3 F α‖ + ‖coeffA2 F α‖ ^ 2 + K_z₄) * ‖e‖ ^ 3 := by
  set G := normalizedResidual F α; set a₂ := ‖coeffA2 F α‖; set a₃ := ‖coeffA3 F α‖
  set B₂ := dirOpB 2 F α e; set B₃ := dirOpB 3 F α e
  set y₂ := coeffA2 F α ![e, e]; set B₂y := dirOpB 2 F α y₂
  have he2 : ‖e‖ ^ 2 ≤ ‖e‖ := norm_sq_le_of_le_one he1
  have he3_2 : ‖e‖ ^ 3 ≤ ‖e‖ ^ 2 := norm_pow_succ_le_of_le_one he1 2
  have hB2_norm : ‖B₂‖ ≤ a₂ * ‖e‖ := norm_dirOpB_two_le F α e
  have hy₂_norm : ‖y₂‖ ≤ a₂ * ‖e‖ ^ 2 := by
    simpa [y₂, a₂, sq, mul_assoc] using norm_coeffA2_pair_le F α e e
  obtain ⟨hUS_sub, hRS_norm, _, hUS_half⟩ :=
    fderiv_average_step_bounds hC₁ hKd₁ he1 hd0_3 hd1_sub hsmall
  let K_S := (C₁ + K_d₁) / 2; let R_S : E →L[ℝ] E := (3 / 2 : ℝ) • B₃ + B₂y
  let U_S : E →L[ℝ] E := (2⁻¹ : ℝ) • ((fderiv ℝ G e - 1) + (fderiv ℝ G y - 1))
  have hsum_inv_eq : (2 : ℝ) • (fderiv ℝ G e + fderiv ℝ G y).inverse = (1 + U_S).inverse := by
    rw [show fderiv ℝ G e + fderiv ℝ G y = (2 : ℝ) • (1 + U_S) by dsimp only [U_S]; module,
      inv_two_smul_one_add hUS_half]; module
  let Q_S : E →L[ℝ] E := 1 - B₂ - R_S + B₂ ^ 2
  have hQS_approx := inverse_one_add_split_order2_bound hUS_half hUS_sub hB2_norm hRS_norm
    he1 (by positivity) (by positivity) (by positivity)
  let K_QS : ℝ := (K_S + (2 * (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2)) + K_S) * K_S +
    2 * (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) + K_S) ^ 3) +
    (2 * a₂ * ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) ^ 2)
  let P_S_norm := a₂ + (3 / 2 : ℝ) * a₃ + a₂ ^ 2; let K_z₄ := stepKZ4 C₁ K_d₁ a₂ a₃
  set z := e - (2 : ℝ) • (fderiv ℝ G e + fderiv ℝ G y).inverse (G e)
  set z₃ := (2⁻¹ : ℝ) • coeffA3 F α ![e, e, e] + coeffA2 F α ![coeffA2 F α ![e, e], e]
  let g₃ : E := e + y₂ + coeffA3 F α ![e, e, e]; let w₂ : E := y₂ + coeffA3 F α ![e, e, e]
  have hw₂_norm : ‖w₂‖ ≤ (a₂ + a₃) * ‖e‖ ^ 2 := by
    have h3 : ‖coeffA3 F α ![e, e, e]‖ ≤ a₃ * ‖e‖ ^ 2 := (norm_coeffA3_triple_le F α e e e).trans
      (by calc a₃ * ‖e‖ * ‖e‖ * ‖e‖ = a₃ * ‖e‖ ^ 3 := by ring
        _ ≤ a₃ * ‖e‖ ^ 2 := mul_le_mul_of_nonneg_left he3_2 (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add hy₂_norm h3).trans (by rw [← add_mul]))
  have hQS_g₃ : e - Q_S g₃ - z₃ = B₂ (coeffA3 F α ![e, e, e]) + R_S w₂ - (B₂ ^ 2) w₂ := by
    have hb2e := dirOpB_two_apply F α e e; have hb3e := dirOpB_three_apply F α e e
    have hb2y : B₂y e = coeffA2 F α ![y₂, e] := by
      rw [show B₂y e = dirOpB 2 F α e y₂ from dirOpB_two_symm hF2 y₂ e,
        dirOpB_two_apply, coeffA2_symm hF2]
    have hb2sq : (B₂ ^ 2) e = B₂ y₂ := by change B₂ (B₂ e) = B₂ y₂; rw [hb2e]
    have hQ_expand : Q_S g₃ =
        (e + y₂ + coeffA3 F α ![e, e, e]) - (B₂ e + B₂ y₂ + B₂ (coeffA3 F α ![e, e, e])) -
          (R_S e + R_S w₂) + ((B₂ ^ 2) e + (B₂ ^ 2) w₂) := by
      simp only [Q_S, add_apply, sub_apply, one_apply_eq_self]
      have hm1 : B₂ g₃ = B₂ e + B₂ y₂ + B₂ (coeffA3 F α ![e, e, e]) := by
        change B₂ (e + y₂ + coeffA3 F α ![e, e, e]) = _; rw [map_add, map_add]
      have hg2 : g₃ = e + w₂ := add_assoc _ _ _
      rw [hm1, hg2, map_add R_S, map_add (B₂ ^ 2)]; dsimp only [g₃, w₂]; abel
    have hRSe : R_S e = (3 / 2 : ℝ) • B₃ e + B₂y e := rfl
    rw [hQ_expand, hRSe, hb2e, hb3e, hb2y, hb2sq, show (3 / 2 : ℝ) = 1 + 2⁻¹ by norm_num]
    dsimp only [z₃, y₂]; module
  have hB2sq_norm : ‖B₂ ^ 2‖ ≤ a₂ ^ 2 * ‖e‖ ^ 2 := norm_dirOpB2_sq_le F α e
  have hQS_norm : ‖Q_S‖ ≤ (1 + P_S_norm + a₂ ^ 2) * ‖e‖ ^ 0 := by
    rw [pow_zero, mul_one]
    have htri := (norm_add_le ((1 : E →L[ℝ] E) - B₂ - R_S) (B₂ ^ 2)).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hb := hB2_norm.trans (mul_le_of_le_one_right (norm_nonneg _) he1)
    have hr := hRS_norm.trans (mul_le_of_le_one_right (by positivity) (he2.trans he1))
    have hsq := hB2sq_norm.trans (mul_le_of_le_one_right (by positivity) (he2.trans he1))
    dsimp only [Q_S, P_S_norm]; linarith
  have hz_sub : ‖z - z₃‖ ≤ K_z₄ * ‖e‖ ^ 4 := by
    have hz_eq : z = e - (1 + U_S).inverse (G e) := by
      dsimp only [z]; rw [← smul_apply, hsum_inv_eq]
    rw [show z - z₃ = -Q_S (G e - g₃) - ((1 + U_S).inverse - Q_S) (G e) + (e - Q_S g₃ - z₃) by
      rw [hz_eq, sub_apply, map_sub]; abel, hQS_g₃]
    have h1 := norm_clm_apply_le_pow hQS_norm hGe3 (by positivity) (norm_nonneg e)
    have h2 := norm_clm_apply_le_pow hQS_approx
      (by simpa using hGe : ‖G e‖ ≤ C₁ * ‖e‖ ^ 1) (by positivity) (norm_nonneg e)
    have h3 := norm_clm_apply_le_pow (k₁ := 1) (k₂ := 3)
      (by simpa using hB2_norm : ‖B₂‖ ≤ a₂ * ‖e‖ ^ 1)
      ((norm_coeffA3_triple_le F α e e e).trans (by ring_nf; exact le_rfl))
      (norm_nonneg _) (norm_nonneg e)
    have h4 := norm_clm_apply_le_pow hRS_norm hw₂_norm (by positivity) (norm_nonneg e)
    have h5 := norm_clm_apply_le_pow hB2sq_norm hw₂_norm (by positivity) (norm_nonneg e)
    norm_num only [Nat.zero_add, Nat.reduceAdd] at h1 h2 h3 h4 h5
    have ht := (norm_add_le (-Q_S (G e - g₃) - ((1 + U_S).inverse - Q_S) (G e))
      (B₂ (coeffA3 F α ![e, e, e]) + R_S w₂ - (B₂ ^ 2) w₂)).trans
      (add_le_add (norm_sub_le _ _) ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
    rw [norm_neg] at ht
    have h1' : ‖Q_S (G e - g₃)‖ ≤ (1 + P_S_norm + a₂ ^ 2) * C₁ * ‖e‖ ^ 4 := h1
    have h2' : ‖((1 + U_S).inverse - Q_S) (G e)‖ ≤ K_QS * C₁ * ‖e‖ ^ 4 := by
      simpa only [U_S, G, one_div] using h2
    have h3' : ‖B₂ (coeffA3 F α ![e, e, e])‖ ≤ a₂ * a₃ * ‖e‖ ^ 4 := h3
    have h4' : ‖R_S w₂‖ ≤ ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * (a₂ + a₃) * ‖e‖ ^ 4 := h4
    have h5' : ‖(B₂ ^ 2) w₂‖ ≤ a₂ ^ 2 * (a₂ + a₃) * ‖e‖ ^ 4 := h5
    have hKz_eq : K_z₄ = (1 + P_S_norm + a₂ ^ 2) * C₁ + K_QS * C₁ +
        2 * a₂ * a₃ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * (a₂ + a₃) + a₂ ^ 2 * (a₂ + a₃) := rfl
    rw [hKz_eq]
    have ha23 : 0 ≤ a₂ * a₃ * ‖e‖ ^ 4 := by positivity
    calc _ ≤ (1 + P_S_norm + a₂ ^ 2) * C₁ * ‖e‖ ^ 4 + K_QS * C₁ * ‖e‖ ^ 4 +
              (a₂ * a₃ * ‖e‖ ^ 4 + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * (a₂ + a₃) * ‖e‖ ^ 4 +
                a₂ ^ 2 * (a₂ + a₃) * ‖e‖ ^ 4) := by linarith only [ht, h1', h2', h3', h4', h5']
      _ ≤ ((1 + P_S_norm + a₂ ^ 2) * C₁ + K_QS * C₁ + 2 * a₂ * a₃ +
              ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) * (a₂ + a₃) + a₂ ^ 2 * (a₂ + a₃)) * ‖e‖ ^ 4 := by
            linarith only [ha23]
  refine ⟨hz_sub, ?_⟩
  have hz_sub3 := hz_sub.trans (mul_le_mul_of_nonneg_left (norm_pow_succ_le_of_le_one he1 3)
    (stepKZ4_nonneg hC₁ hKd₁ (norm_nonneg _) (norm_nonneg _)))
  exact (norm_le_norm_sub_add z z₃).trans ((add_le_add hz_sub3 (norm_z3_le F α e)).trans (by
    have hKz_def : K_z₄ = stepKZ4 C₁ K_d₁ a₂ a₃ := rfl
    rw [hKz_def]; ring_nf; exact le_rfl))

private lemma outer_substep_M_bound
    {F : E → E} {α : E} {C₁ K_d₁ : ℝ} (hC₁ : 0 ≤ C₁) (hKd₁ : 0 ≤ K_d₁) {e y : E} (he1 : ‖e‖ ≤ 1)
    (hd0_1 : ‖fderiv ℝ (normalizedResidual F α) e - 1‖ ≤ C₁ * ‖e‖)
    (hd0_3 : ‖fderiv ℝ (normalizedResidual F α) e -
      (1 + (2 : ℝ) • dirOpB 2 F α e + (3 : ℝ) • dirOpB 3 F α e)‖ ≤ C₁ * ‖e‖ ^ 3)
    (hd1_sub : ‖fderiv ℝ (normalizedResidual F α) y -
      (1 + (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e]))‖ ≤ K_d₁ * ‖e‖ ^ 3)
    (hsmall : 4 * (C₁ + K_d₁ + ‖coeffA2 F α‖ + (3 / 2 : ℝ) * ‖coeffA3 F α‖ +
      3 * ‖coeffA2 F α‖ ^ 2) * ‖e‖ ≤ 1) :
    let G := normalizedResidual F α
    let M_op := ((3 : ℝ) • fderiv ℝ G y - fderiv ℝ G e).inverse *
      ((fderiv ℝ G e + fderiv ℝ G y) * (fderiv ℝ G e).inverse)
    let L₂_op := (2 : ℝ) • (dirOpB 2 F α e) ^ 2 -
      (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e])
    let K_M₃ := stepKM3 C₁ K_d₁ ‖coeffA2 F α‖ ‖coeffA3 F α‖
    ‖M_op‖ ≤ 8 ∧ ‖M_op - (1 + L₂_op)‖ ≤ K_M₃ * ‖e‖ ^ 3 ∧
    ‖M_op - 1‖ ≤ (4 * ‖coeffA2 F α‖ ^ 2 + K_M₃) * ‖e‖ ^ 2 := by
  set G := normalizedResidual F α; set a₂ := ‖coeffA2 F α‖; set a₃ := ‖coeffA3 F α‖
  set B₂ := dirOpB 2 F α e; set B₃ := dirOpB 3 F α e; set B₂y := dirOpB 2 F α (coeffA2 F α ![e, e])
  have ha₂ : 0 ≤ a₂ := norm_nonneg _; have ha₃ : 0 ≤ a₃ := norm_nonneg _
  have ha₂sq : 0 ≤ a₂ ^ 2 := sq_nonneg a₂
  have he2 : ‖e‖ ^ 2 ≤ ‖e‖ := norm_sq_le_of_le_one he1
  have he3_2 : ‖e‖ ^ 3 ≤ ‖e‖ ^ 2 := norm_pow_succ_le_of_le_one he1 2
  have hB2_norm : ‖B₂‖ ≤ a₂ * ‖e‖ := norm_dirOpB_two_le F α e
  have hB3_norm : ‖B₃‖ ≤ a₃ * ‖e‖ ^ 2 := norm_dirOpB_three_le F α e
  have hB2y_norm : ‖B₂y‖ ≤ a₂ ^ 2 * ‖e‖ ^ 2 := norm_dirOpB2_y2_le F α e
  have hB2sq_norm : ‖B₂ ^ 2‖ ≤ a₂ ^ 2 * ‖e‖ ^ 2 := norm_dirOpB2_sq_le F α e
  have hsmall_half : (C₁ + K_d₁ + ‖coeffA2 F α‖ + (3 / 2 : ℝ) * ‖coeffA3 F α‖ +
      3 * ‖coeffA2 F α‖ ^ 2) * ‖e‖ ≤ 1 / 2 := by
    have hnn : 0 ≤ (C₁ + K_d₁ + ‖coeffA2 F α‖ + (3 / 2 : ℝ) * ‖coeffA3 F α‖ +
        3 * ‖coeffA2 F α‖ ^ 2) * ‖e‖ := by positivity
    linarith
  obtain ⟨hUS_sub, _, hPS_norm, hUS_half⟩ :=
    fderiv_average_step_bounds hC₁ hKd₁ he1 hd0_3 hd1_sub hsmall_half
  let K_S := (C₁ + K_d₁) / 2; let R_S : E →L[ℝ] E := (3 / 2 : ℝ) • B₃ + B₂y
  let U_S : E →L[ℝ] E := (2⁻¹ : ℝ) • ((fderiv ℝ G e - 1) + (fderiv ℝ G y - 1))
  let P_S : E →L[ℝ] E := B₂ + R_S
  let R_N : E →L[ℝ] E := -(3 / 2 : ℝ) • B₃ + (3 : ℝ) • B₂y
  let U_N : E →L[ℝ] E := (2⁻¹ : ℝ) • ((3 : ℝ) • (fderiv ℝ G y - 1) - (fderiv ℝ G e - 1))
  let P_N : E →L[ℝ] E := -B₂ + R_N
  have hUN_sub : ‖U_N - P_N‖ ≤ ((3 * K_d₁ + C₁) / 2) * ‖e‖ ^ 3 := by
    rw [show U_N - P_N = (2⁻¹ : ℝ) • ((3 : ℝ) • (fderiv ℝ G y - (1 + (2 : ℝ) • B₂y)) -
      (fderiv ℝ G e - (1 + (2 : ℝ) • B₂ + (3 : ℝ) • B₃))) by dsimp only [U_N, P_N, R_N]; module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3s : ‖(3 : ℝ) • (fderiv ℝ G y - (1 + (2 : ℝ) • B₂y))‖ ≤ 3 * (K_d₁ * ‖e‖ ^ 3) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
    calc _ ≤ 2⁻¹ * (3 * (K_d₁ * ‖e‖ ^ 3) + C₁ * ‖e‖ ^ 3) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add h3s hd0_3)
      _ = ((3 * K_d₁ + C₁) / 2) * ‖e‖ ^ 3 := by ring
  have hRN_norm : ‖R_N‖ ≤ ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ^ 2 := by
    dsimp only [R_N]; rw [neg_smul]
    have ht := norm_add_le (-((3 / 2 : ℝ) • B₃)) ((3 : ℝ) • B₂y)
    rw [norm_neg, norm_smul, norm_smul] at ht; norm_num at ht
    have h1 := mul_le_mul_of_nonneg_left hB3_norm (by positivity : (0 : ℝ) ≤ 3 / 2)
    have h2 := mul_le_mul_of_nonneg_left hB2y_norm (by positivity : (0 : ℝ) ≤ 3)
    have hring : ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ^ 2 =
        (3 / 2 : ℝ) * (a₃ * ‖e‖ ^ 2) + 3 * (a₂ ^ 2 * ‖e‖ ^ 2) := by ring
    linarith
  have hPN_norm : ‖P_N‖ ≤ (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2)) * ‖e‖ := by
    dsimp only [P_N]; have h1 := norm_add_le (-B₂) R_N; rw [norm_neg] at h1
    have h2 := hRN_norm.trans (mul_le_mul_of_nonneg_left he2 (by positivity)); linarith
  have hsmall' : (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ≤ 1 / 2 := by
    simpa [a₂, a₃] using hsmall_half
  have hUN_half : ‖U_N‖ ≤ 1 / 2 := by
    have h1 := norm_le_norm_sub_add U_N P_N
    have h2 := mul_le_mul_of_nonneg_left (he3_2.trans he2) (by positivity : 0 ≤ (3 * K_d₁ + C₁) / 2)
    have h3 : (3 * K_d₁ + C₁) / 2 + (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2)) ≤
        2 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) := by linarith
    have h4 : ((3 * K_d₁ + C₁) / 2 + (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2))) * ‖e‖ ≤ 1 / 2 := by
      calc _ ≤ (2 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2)) * ‖e‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg e)
        _ = (4 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖) / 2 := by ring
        _ ≤ 1 / 2 := by
            have h4' : 4 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ≤ 1 := by
              simpa [a₂, a₃] using hsmall
            linarith
    rw [add_mul] at h4; linarith
  have hd0_half : ‖fderiv ℝ G e - 1‖ ≤ 1 / 2 := by
    have hC1_le : C₁ ≤ C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hC1_le (norm_nonneg e)]
  set M_op : E →L[ℝ] E := ((3 : ℝ) • fderiv ℝ G y - fderiv ℝ G e).inverse *
    ((fderiv ℝ G e + fderiv ℝ G y) * (fderiv ℝ G e).inverse)
  have hM_eq : M_op = (1 + U_N).inverse * (1 + U_S) * (fderiv ℝ G e).inverse := by
    dsimp only [M_op]
    rw [show (3 : ℝ) • fderiv ℝ G y - fderiv ℝ G e = (2 : ℝ) • (1 + U_N) by dsimp [U_N]; module,
      inv_two_smul_one_add hUN_half,
      show fderiv ℝ G e + fderiv ℝ G y = (2 : ℝ) • (1 + U_S) by dsimp only [U_S]; module]
    ext v; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, map_smul]; module
  have hd0_eq : fderiv ℝ G e = 1 + (fderiv ℝ G e - 1) := by abel
  have h1US_norm : ‖(1 : E →L[ℝ] E) + U_S‖ ≤ 2 := by
    have h1 := norm_add_le (1 : E →L[ℝ] E) U_S
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    change ‖U_S‖ ≤ 1 / 2 at hUS_half
    linarith
  have hinv0_norm : ‖(fderiv ℝ G e).inverse‖ ≤ 2 := by
    rw [hd0_eq]; exact norm_inverse_one_add_le hd0_half
  have hM_norm : ‖M_op‖ ≤ 8 := by
    rw [hM_eq]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul (norm_inverse_one_add_le hUN_half)
      h1US_norm (norm_nonneg _) (by positivity)) hinv0_norm (norm_nonneg _) (by positivity)).trans
      (by norm_num))
  let Q_N : E →L[ℝ] E := 1 - (-B₂) - R_N + (-B₂) ^ 2; let Q_sum : E →L[ℝ] E := 1 + P_S
  let Q_inv0 : E →L[ℝ] E := 1 - (2 : ℝ) • B₂ - (3 : ℝ) • B₃ + (4 : ℝ) • B₂ ^ 2
  let P₀ : E →L[ℝ] E := (2 : ℝ) • B₂ + (3 : ℝ) • B₃
  have hQN_approx := inverse_one_add_split_order2_bound hUN_half hUN_sub
    (by simpa using hB2_norm : ‖-B₂‖ ≤ a₂ * ‖e‖) hRN_norm he1
    (by positivity) (by positivity) (by positivity)
  let K_QN : ℝ := ((3 * K_d₁ + C₁) / 2 +
    (2 * (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2)) + (3 * K_d₁ + C₁) / 2) * ((3 * K_d₁ + C₁) / 2) +
    2 * (a₂ + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) + (3 * K_d₁ + C₁) / 2) ^ 3) +
    (2 * a₂ * ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) + ((3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) ^ 2)
  let K₂ := 2 * a₂ + 3 * a₃
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let K_inv₀ := C₁ + (2 * K₂ + C₁) * C₁ + 2 * (K₂ + C₁) ^ 3 + 12 * a₂ * a₃ + 9 * a₃ ^ 2
  let K_poly := 800 * (a₂ + a₃ + a₂ ^ 2 + 1) ^ 6; let K_M₃ := stepKM3 C₁ K_d₁ a₂ a₃
  have hinv0_eq_Q : ‖(fderiv ℝ G e).inverse - Q_inv0‖ ≤ K_inv₀ * ‖e‖ ^ 3 := by
    have hP₀_norm : ‖P₀‖ ≤ K₂ * ‖e‖ := by
      have ht := norm_add_le ((2 : ℝ) • B₂) ((3 : ℝ) • B₃)
      rw [norm_smul, norm_smul] at ht; norm_num at ht
      have h1 := hB3_norm.trans (mul_le_mul_of_nonneg_left he2 ha₃); dsimp only [P₀, K₂]; linarith
    have hd0_3' : ‖fderiv ℝ G e - (1 + P₀)‖ ≤ C₁ * ‖e‖ ^ 3 := by
      convert hd0_3 using 2; dsimp only [P₀]; abel
    rw [hd0_eq, sub_add_eq_sub_sub, add_sub_cancel_left] at hd0_3'
    have hB2_2 : ‖(2 : ℝ) • B₂‖ ≤ (2 * a₂) * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    have hB3_3 : ‖(3 : ℝ) • B₃‖ ≤ (3 * a₃) * ‖e‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    have hq_norm := poly_quad_rem_bound hB2_2 hB3_3 he1 (by positivity) (by positivity)
    have hQ_inv0_eq : Q_inv0 = 1 - (2 : ℝ) • B₂ - (3 : ℝ) • B₃ + ((2 : ℝ) • B₂) ^ 2 := by
      ext v
      dsimp only [Q_inv0]
      simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, sq,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_smul]
      module
    rw [← hQ_inv0_eq] at hq_norm
    rw [show (fderiv ℝ G e).inverse - Q_inv0 =
      ((fderiv ℝ G e).inverse - (1 - P₀ + P₀ ^ 2)) + ((1 - P₀ + P₀ ^ 2) - Q_inv0) by abel, hd0_eq]
    have hKinv_eq : K_inv₀ = C₁ + (2 * K₂ + C₁) * C₁ + 2 * (K₂ + C₁) ^ 3 +
        (2 * (2 * a₂) * (3 * a₃) + (3 * a₃) ^ 2) := by dsimp only [K_inv₀]; ring
    clear_value K₂
    rw [hKinv_eq]
    exact (norm_add_le _ _).trans ((add_le_add (inverse_one_add_order2_bound hd0_half hd0_3'
      hP₀_norm he1 hC₁ hK₂_nn) hq_norm).trans (by rw [← add_mul]))
  have hQN_norm : ‖Q_N‖ ≤ 2 := by
    have htri : ‖Q_N‖ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖P_N‖ + ‖B₂ ^ 2‖ := by
      rw [show Q_N = 1 - P_N + B₂ ^ 2 by dsimp only [Q_N, P_N]; simp only [neg_sq]; abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h1 := hPN_norm.trans
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e)).trans hsmall')
    have h2 := (hB2sq_norm.trans (mul_le_mul_of_nonneg_left he2 ha₂sq)).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e)).trans hsmall')
    linarith
  have hQsum_norm : ‖Q_sum‖ ≤ 2 := by
    have h1 := norm_add_le (1 : E →L[ℝ] E) P_S
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    change ‖P_S‖ ≤ (a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2)) * ‖e‖ at hPS_norm
    have hle : a₂ + ((3 / 2 : ℝ) * a₃ + a₂ ^ 2) ≤
        C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2 := by linarith
    have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have h2 : ‖P_S‖ ≤ 1 :=
      (hPS_norm.trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg e)).trans hsmall')).trans
        hhalf1
    linarith
  have h1US_sub_Qsum : ‖(1 + U_S) - Q_sum‖ ≤ (C₁ + K_d₁) * ‖e‖ ^ 3 := by
    rw [show (1 + U_S) - Q_sum = U_S - P_S by dsimp only [Q_sum]; abel]
    have hpos : 0 ≤ (C₁ + K_d₁) * ‖e‖ ^ 3 := by positivity
    exact hUS_sub.trans (by linarith)
  have hpoly : ‖Q_N * Q_sum * Q_inv0 -
      (1 + ((2 : ℝ) • B₂ ^ 2 - (2 : ℝ) • B₂y))‖ ≤ K_poly * ‖e‖ ^ 3 := by
    have hqN : Q_N = 1 + B₂ + (3 / 2 : ℝ) • B₃ - (3 : ℝ) • B₂y + B₂ ^ 2 := by
      dsimp only [Q_N, R_N]; simp only [neg_sq]; module
    have hqS : Q_sum = 1 + B₂ + (3 / 2 : ℝ) • B₃ + B₂y := by dsimp only [Q_sum, P_S, R_S]; abel
    rw [hqN, hqS]; exact poly_prod3_rem_norm hB2_norm hB3_norm hB2y_norm he1 ha₂ ha₃ (by positivity)
  set L₂_op : E →L[ℝ] E := (2 : ℝ) • B₂ ^ 2 - (2 : ℝ) • B₂y
  have hM_sub_L2 : ‖M_op - (1 + L₂_op)‖ ≤ K_M₃ * ‖e‖ ^ 3 := by
    rw [show M_op - (1 + L₂_op) =
      ((1 + U_N).inverse - Q_N) * (1 + U_S) * (fderiv ℝ G e).inverse +
      Q_N * ((1 + U_S) - Q_sum) * (fderiv ℝ G e).inverse +
      Q_N * Q_sum * ((fderiv ℝ G e).inverse - Q_inv0) +
      (Q_N * Q_sum * Q_inv0 - (1 + L₂_op)) by rw [hM_eq]; noncomm_ring]
    have hb_a : ‖((1 + U_N).inverse - Q_N) * (1 + U_S) * (fderiv ℝ G e).inverse‖ ≤
        ‖(1 + U_N).inverse - Q_N‖ * ‖(1 : E →L[ℝ] E) + U_S‖ * ‖(fderiv ℝ G e).inverse‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hb_b : ‖Q_N * ((1 + U_S) - Q_sum) * (fderiv ℝ G e).inverse‖ ≤
        ‖Q_N‖ * ‖(1 + U_S) - Q_sum‖ * ‖(fderiv ℝ G e).inverse‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hb_c : ‖Q_N * Q_sum * ((fderiv ℝ G e).inverse - Q_inv0)‖ ≤
        ‖Q_N‖ * ‖Q_sum‖ * ‖(fderiv ℝ G e).inverse - Q_inv0‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    calc _ ≤ ‖(1 + U_N).inverse - Q_N‖ * ‖(1 : E →L[ℝ] E) + U_S‖ * ‖(fderiv ℝ G e).inverse‖ +
            ‖Q_N‖ * ‖(1 + U_S) - Q_sum‖ * ‖(fderiv ℝ G e).inverse‖ +
            ‖Q_N‖ * ‖Q_sum‖ * ‖(fderiv ℝ G e).inverse - Q_inv0‖ +
            ‖Q_N * Q_sum * Q_inv0 - (1 + L₂_op)‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add hb_a hb_b)) hb_c)) le_rfl)
      _ ≤ (K_QN * ‖e‖ ^ 3) * 2 * 2 + 2 * ((C₁ + K_d₁) * ‖e‖ ^ 3) * 2 +
            2 * 2 * (K_inv₀ * ‖e‖ ^ 3) + K_poly * ‖e‖ ^ 3 := by gcongr
      _ = K_M₃ * ‖e‖ ^ 3 := by
          have hKM_eq : K_M₃ = K_QN * 4 + 4 * (C₁ + K_d₁) + 4 * K_inv₀ + K_poly := rfl
          rw [hKM_eq]; ring
  have hM_sub_1 : ‖M_op - 1‖ ≤ (4 * a₂ ^ 2 + K_M₃) * ‖e‖ ^ 2 := by
    have hL2_norm : ‖L₂_op‖ ≤ 4 * a₂ ^ 2 * ‖e‖ ^ 2 := by
      have ht := norm_sub_le ((2 : ℝ) • B₂ ^ 2) ((2 : ℝ) • B₂y)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at ht
      calc ‖L₂_op‖ ≤ 2 * ‖B₂ ^ 2‖ + 2 * ‖B₂y‖ := ht
        _ ≤ 2 * (a₂ ^ 2 * ‖e‖ ^ 2) + 2 * (a₂ ^ 2 * ‖e‖ ^ 2) := by gcongr
        _ = 4 * a₂ ^ 2 * ‖e‖ ^ 2 := by ring
    have h1 := mul_le_mul_of_nonneg_left he3_2 (stepKM3_nonneg hC₁ hKd₁ ha₂ ha₃)
    rw [show M_op - 1 = (M_op - (1 + L₂_op)) + L₂_op by abel]
    have h2 := norm_add_le (M_op - (1 + L₂_op)) L₂_op; linarith
  exact ⟨hM_norm, hM_sub_L2, hM_sub_1⟩

private lemma threePointStep_normalizedResidual_norm_le
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r) (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0, ∀ e ∈ Metric.ball (0 : E) δ,
      ‖threePointStep (normalizedResidual F α) e - threePointErrorOp5 F α (fun _ ↦ e)‖ ≤
        C * ‖e‖ ^ 6 := by
  have hFα : ContDiffAt ℝ 6 F α :=
    hF.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δ₁, hδ₁, hδ₁r, C₁, hC₁, hb₁⟩ := exists_ball_normalizedResidual_bounds hr hα hunit hF
  set G := normalizedResidual F α; set a₂ : ℝ := ‖coeffA2 F α‖; set a₃ : ℝ := ‖coeffA3 F α‖
  have ha₂ : 0 ≤ a₂ := norm_nonneg _; have ha₃ : 0 ≤ a₃ := norm_nonneg _
  have ha₂sq : 0 ≤ a₂ ^ 2 := sq_nonneg a₂
  let K_y : ℝ := C₁ + 2 * C₁ ^ 2
  let K_y₃ : ℝ := (1 + 2 * a₂) * C₁ + (C₁ + 2 * C₁ ^ 2) * C₁ + 2 * a₂ ^ 2
  let K_d₁ : ℝ := C₁ * K_y ^ 2 + 2 * a₂ * K_y₃
  have hKd₁ : 0 ≤ K_d₁ := by dsimp only [K_d₁, K_y, K_y₃]; positivity
  let K_denom : ℝ := 2 * (C₁ + K_d₁ + a₂ + 2 * a₃ + 3 * a₂ ^ 2 + 1)
  let δ : ℝ := min (min δ₁ 1) (min (1 / (2 * K_denom)) (1 / (K_y + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (lt_min (by positivity) (by positivity))
  have hδr : δ ≤ r := ((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁r
  let K_z₄ : ℝ := stepKZ4 C₁ K_d₁ a₂ a₃; let K_M₃ : ℝ := stepKM3 C₁ K_d₁ a₂ a₃
  let K_z : ℝ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2 + K_z₄
  let δ' : ℝ := min δ (1 / ((K_y + K_z + 1) / δ₁ + 1))
  have hKz₄ : 0 ≤ K_z₄ := stepKZ4_nonneg hC₁ hKd₁ ha₂ ha₃
  have hKM₃ : 0 ≤ K_M₃ := stepKM3_nonneg hC₁ hKd₁ ha₂ ha₃
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  refine ⟨δ', hδ', (min_le_left _ _).trans hδr,
    C₁ * K_z ^ 2 + (4 * a₂ ^ 2 + K_M₃) * (C₁ * K_z ^ 2) + (4 * a₂ ^ 2 + K_M₃) * K_z₄ +
      K_M₃ * ((1 / 2 : ℝ) * a₃ + a₂ ^ 2), by positivity, fun e he' ↦ ?_⟩
  have he : e ∈ Metric.ball 0 δ := Metric.ball_subset_ball (min_le_left _ _) he'
  have he_lt : ‖e‖ < δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp he
  have he1 : ‖e‖ ≤ 1 := le_of_lt (lt_of_lt_of_le he_lt ((min_le_left _ _).trans (min_le_right _ _)))
  have hkd : K_denom * ‖e‖ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * K_denom) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    calc K_denom * ‖e‖ ≤ K_denom * δ := mul_le_mul_of_nonneg_left he_lt.le (by positivity)
      _ ≤ 1 / 2 := by linarith
  obtain ⟨hGe, hGe1, hGe2, hGe3, hd0_1, hd0_2, hd0_3⟩ :=
    hb₁ e (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) he)
  have hd0_half : ‖fderiv ℝ G e - 1‖ ≤ 1 / 2 := hd0_1.trans
    ((mul_le_mul_of_nonneg_right (by dsimp only [K_denom]; linarith) (norm_nonneg e)).trans hkd)
  obtain ⟨_, hy_norm, hy_sub⟩ := newton_substep_bounds hC₁ he1 hGe hGe1 hGe2 hd0_1 hd0_2 hd0_half
  have hball_bound : ∀ c : ℝ, 0 ≤ c → c ≤ K_y + K_z → c * ‖e‖ ^ 2 < δ₁ := by
    intro c hc hcle
    have h1 : δ' ≤ 1 / ((K_y + K_z + 1) / δ₁ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity), mul_comm] at h1
    have he_lt' : ‖e‖ < δ' := by rw [← dist_zero_right]; exact Metric.mem_ball.mp he'
    have he2 : ‖e‖ ^ 2 ≤ δ' := by
      rw [sq]; exact (mul_le_mul he_lt'.le he1 (norm_nonneg _) hδ'.le).trans (by rw [mul_one])
    have hmul : (K_y + K_z + 1 + δ₁) * δ' ≤ δ₁ := by
      have hm := mul_le_mul_of_nonneg_right h1 hδ₁.le
      have hd : ((K_y + K_z + 1) / δ₁ + 1) * δ' * δ₁ = (K_y + K_z + 1 + δ₁) * δ' := by
        field_simp [hδ₁.ne']
      rwa [hd, one_mul] at hm
    have hc3 : (K_y + K_z + 1) * δ' < δ₁ := by
      have hp := lt_add_of_pos_right ((K_y + K_z + 1) * δ') (mul_pos hδ₁ hδ')
      rw [← add_mul] at hp; exact hp.trans_le hmul
    exact (mul_le_mul (by linarith) he2 (by positivity) (by positivity)).trans_lt hc3
  set y : E := e - (fderiv ℝ G e).inverse (G e)
  have hy_δ₁ : y ∈ Metric.ball 0 δ₁ := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hy_norm (hball_bound K_y (by positivity) (by dsimp only [K_z]; linarith))
  obtain ⟨_, _, _, _, _, hd1_2, _⟩ := hb₁ y hy_δ₁
  have hd1_sub := fderiv_y_substep_bound hC₁ he1 hy_norm hy_sub hd1_2
  have hsmall_M : (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K_denom]; linarith) (norm_nonneg e)).trans hkd
  have hsmall_M4 : 4 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ≤ 1 := by
    have h4le : 4 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) ≤ 2 * K_denom := by
      dsimp only [K_denom]; linarith
    calc 4 * (C₁ + K_d₁ + a₂ + (3 / 2 : ℝ) * a₃ + 3 * a₂ ^ 2) * ‖e‖ ≤
          (2 * K_denom) * ‖e‖ := mul_le_mul_of_nonneg_right h4le (norm_nonneg e)
      _ = 2 * (K_denom * ‖e‖) := by ring
      _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hkd zero_le_two
      _ = 1 := by norm_num
  obtain ⟨hz_sub, hz_norm⟩ := z_substep_bound
    (hFα.of_le (by norm_num)) hC₁ hKd₁ he1 hGe hGe3 hd0_3 hd1_sub hsmall_M
  obtain ⟨hM_norm, hM_sub_L2, hM_sub_1⟩ :=
    outer_substep_M_bound hC₁ hKd₁ he1 hd0_1 hd0_3 hd1_sub hsmall_M4
  set z : E := e - (2 : ℝ) • (fderiv ℝ G e + fderiv ℝ G y).inverse (G e)
  set z₃ : E := (2⁻¹ : ℝ) • coeffA3 F α ![e, e, e] + coeffA2 F α ![coeffA2 F α ![e, e], e]
  have hz_δ₁ : z ∈ Metric.ball 0 δ₁ := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (hz_norm.trans (mul_le_mul_of_nonneg_left
      (norm_pow_succ_le_of_le_one he1 2) (by positivity)))
      (hball_bound K_z (by positivity) (le_add_of_nonneg_left (by dsimp only [K_y]; positivity)))
  obtain ⟨_, hGz_1, _, _, _, _, _⟩ := hb₁ z hz_δ₁
  have hGz_sub_z : ‖G z - z‖ ≤ C₁ * K_z ^ 2 * ‖e‖ ^ 6 :=
    hGz_1.trans (by calc C₁ * ‖z‖ ^ 2 ≤ C₁ * (K_z * ‖e‖ ^ 3) ^ 2 := by gcongr
      _ = _ := by ring)
  let M_op : E →L[ℝ] E := ((3 : ℝ) • fderiv ℝ G y - fderiv ℝ G e).inverse *
    ((fderiv ℝ G e + fderiv ℝ G y) * (fderiv ℝ G e).inverse)
  let L₂_op : E →L[ℝ] E := (2 : ℝ) • (dirOpB 2 F α e) ^ 2 -
    (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e])
  have hL2_z3 : -L₂_op z₃ = threePointErrorOp5 F α (fun _ ↦ e) := by
    rw [threePointErrorOp5_diagonal]; dsimp only [L₂_op, z₃]
    change -((2 : ℝ) • dirOpB 2 F α e (dirOpB 2 F α e _) -
      (2 : ℝ) • dirOpB 2 F α (coeffA2 F α ![e, e]) _) = _
    simp only [dirOpB_two_apply]; module
  rw [show threePointStep G e - threePointErrorOp5 F α (fun _ ↦ e) =
    (z - G z) - (M_op - 1) (G z - z) - (M_op - 1) (z - z₃) - (M_op - (1 + L₂_op)) z₃ by
    change z - M_op (G z) - threePointErrorOp5 F α (fun _ ↦ e) = _
    simp only [sub_apply, add_apply, one_apply_eq_self, map_sub]
    rw [← hL2_z3]; module]
  have ha : ‖(M_op - 1) (G z - z)‖ ≤ (4 * a₂ ^ 2 + K_M₃) * (C₁ * K_z ^ 2) * ‖e‖ ^ 6 := by
    have h := norm_clm_apply_le_pow hM_sub_1 hGz_sub_z (by positivity) (norm_nonneg e)
    norm_num only [Nat.reduceAdd] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((norm_pow_succ_le_of_le_one he1 7).trans (norm_pow_succ_le_of_le_one he1 6))
      (by positivity))
  have hb : ‖(M_op - 1) (z - z₃)‖ ≤ (4 * a₂ ^ 2 + K_M₃) * K_z₄ * ‖e‖ ^ 6 := by
    have h := norm_clm_apply_le_pow hM_sub_1 hz_sub (by positivity) (norm_nonneg e)
    norm_num only [Nat.reduceAdd] at h; exact h
  have hc : ‖(M_op - (1 + L₂_op)) z₃‖ ≤ K_M₃ * ((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * ‖e‖ ^ 6 := by
    have hz3' : ‖z₃‖ ≤ ((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * ‖e‖ ^ 3 := by
      simpa only [z₃, a₂, a₃, one_div] using norm_z3_le F α e
    have h := norm_clm_apply_le_pow hM_sub_L2 hz3' (by positivity) (norm_nonneg e)
    norm_num only [Nat.reduceAdd] at h; exact h
  have ht := (norm_sub_le ((z - G z) - (M_op - 1) (G z - z) - (M_op - 1) (z - z₃))
    ((M_op - (1 + L₂_op)) z₃)).trans (add_le_add ((norm_sub_le ((z - G z) - (M_op - 1) (G z - z))
    ((M_op - 1) (z - z₃))).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  rw [norm_sub_rev z (G z)] at ht
  have hring : C₁ * K_z ^ 2 * ‖e‖ ^ 6 + (4 * a₂ ^ 2 + K_M₃) * (C₁ * K_z ^ 2) * ‖e‖ ^ 6 +
      (4 * a₂ ^ 2 + K_M₃) * K_z₄ * ‖e‖ ^ 6 + K_M₃ * ((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * ‖e‖ ^ 6 =
      (C₁ * K_z ^ 2 + (4 * a₂ ^ 2 + K_M₃) * (C₁ * K_z ^ 2) + (4 * a₂ ^ 2 + K_M₃) * K_z₄ +
        K_M₃ * ((1 / 2 : ℝ) * a₃ + a₂ ^ 2)) * ‖e‖ ^ 6 := by ring
  exact ht.trans ((add_le_add (add_le_add (add_le_add hGz_sub_z ha) hb) hc).trans hring.le)

/-- Single-step order-5 error bound for the multivariate three-point method around a simple root
`α` (`F α = 0`, `IsUnit (fderiv ℝ F α)`, `ContDiffOn ℝ 6 F (Metric.ball α r)`): on a sufficiently
small subball `Metric.ball α δ` (`0 < δ ≤ r`),
`‖threePointStep F x - α - threePointErrorOp5 F α (fun _ ↦ x - α)‖ ≤ C * ‖x - α‖ ^ 6`. -/
theorem threePointStep_sub_root_norm_le_order5
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r) (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0, ∀ x ∈ Metric.ball α δ,
      ‖threePointStep F x - α - threePointErrorOp5 F α (fun _ ↦ x - α)‖ ≤ C * ‖x - α‖ ^ 6 := by
  obtain ⟨δ₁, hδ₁, hδ₁r, C, hC, hbound⟩ := threePointStep_normalizedResidual_norm_le hr hα hunit hF
  obtain ⟨δ₂, hδ₂, _, _, _, hadm⟩ :=
    exists_ball_threePointAdmissible hr hα hunit (hF.of_le (by norm_num))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁r, C, hC, fun x hx ↦ ?_⟩
  obtain ⟨hy_r, _, _, _, _⟩ := hadm x (Metric.ball_subset_ball (min_le_right _ _) hx)
  have hinvA : (fderiv ℝ F α).inverse.IsInvertible := (isUnit_iff_isInvertible.mp hunit).inverse
  have hF₀ : DifferentiableAt ℝ F (α + (x - α)) := by
    rw [add_sub_cancel]; exact (hF.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball ((min_le_left _ _).trans hδ₁r) hx))).differentiableAt (by norm_num)
  have hF₁ : DifferentiableAt ℝ F (α + ((x - α) -
      (fderiv ℝ (normalizedResidual F α) (x - α)).inverse (normalizedResidual F α (x - α)))) := by
    have hinv_e : (fderiv ℝ (normalizedResidual F α) (x - α)).inverse =
        (fderiv ℝ F (α + (x - α))).inverse ∘L (fderiv ℝ F α) := by
      rw [fderiv_normalizedResidual hF₀, hinvA.inverse_comp_of_left,
        (isUnit_iff_isInvertible.mp hunit).inverse_inverse]
    rw [show α + ((x - α) -
        (fderiv ℝ (normalizedResidual F α) (x - α)).inverse (normalizedResidual F α (x - α))) =
        x - (fderiv ℝ F x).inverse (F x) by
      rw [hinv_e]
      simp only [normalizedResidual_def, add_sub_cancel, ContinuousLinearMap.comp_apply]
      rw [(isUnit_iff_isInvertible.mp hunit).self_apply_inverse (F x)]; abel]
    exact (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hy_r)).differentiableAt (by norm_num)
  have hconj := threePointStep_add_root_sub_self (e := x - α) hunit hF₀ hF₁
  rw [add_sub_cancel] at hconj; rw [hconj]
  exact hbound (x - α) (by simpa [mem_ball, dist_eq_norm] using
    Metric.ball_subset_ball (min_le_left _ _) hx)

end StepOrderFive

/-! ### Local order-5 error equation and convergence for iterated sequences -/

section IterOrderFive

/-- General basin-of-attraction and error-equation transfer lemma: if `Φ : E → E` satisfies
`‖Φ x - α‖ ≤ K * ‖x - α‖ ^ p` (`p ≥ 2`) on `Metric.ball α δ₀`, then on a smaller ball
`Metric.ball α δ` every iterate `fixedPointIter Φ x₀ k` remains in `Metric.ball α δ` and
converges geometrically to `α`. -/
theorem exists_ball_fixedPointIter_tendsto_of_step_bound
    {E : Type*} [NormedAddCommGroup E] {Φ : E → E} {α : E} {δ₀ K : ℝ} {p : ℕ}
    (hδ₀ : 0 < δ₀) (hK : 0 ≤ K) (hp : 2 ≤ p)
    (hstep : ∀ x ∈ Metric.ball α δ₀, ‖Φ x - α‖ ≤ K * ‖x - α‖ ^ p) :
    ∃ δ > 0, δ ≤ δ₀ ∧ ∀ x₀ ∈ Metric.ball α δ,
      (∀ k : ℕ, fixedPointIter Φ x₀ k ∈ Metric.ball α δ) ∧
      Tendsto (fixedPointIter Φ x₀) atTop (𝓝 α) := by
  let K₁ : ℝ := K + 1; let δ : ℝ := min δ₀ (min (1 / 2) (1 / (2 * K₁)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by norm_num) (by positivity))
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hcontract : ∀ x ∈ Metric.ball α δ, ‖Φ x - α‖ ≤ (1 / 2 : ℝ) * ‖x - α‖ := by
    intro x hx
    have hx_norm : ‖x - α‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
    have hx_one : ‖x - α‖ ≤ 1 :=
      hx_norm.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num))
    have hK₁_bound : K₁ * ‖x - α‖ ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * K₁) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      calc K₁ * ‖x - α‖ ≤ K₁ * δ := mul_le_mul_of_nonneg_left hx_norm.le (by positivity)
        _ ≤ 1 / 2 := by linarith
    exact (hstep x (Metric.ball_subset_ball hδ_le hx)).trans
      ((mul_le_mul (by change K ≤ K + 1; linarith)
        (pow_le_pow_of_le_one (norm_nonneg (x - α)) hx_one hp)
        (by positivity) (by positivity)).trans
        (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hK₁_bound (norm_nonneg _)))
  refine ⟨δ, hδ, hδ_le, fun x₀ hx₀ ↦ ?_⟩
  have hind : ∀ k : ℕ, fixedPointIter Φ x₀ k ∈ Metric.ball α δ ∧
      ‖fixedPointIter Φ x₀ k - α‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - α‖ := by
    intro k; induction k with
    | zero => simpa [fixedPointIter_zero] using hx₀
    | succ k ih =>
      obtain ⟨hk_mem, hk_norm⟩ := ih; have hc := hcontract (fixedPointIter Φ x₀ k) hk_mem
      rw [fixedPointIter_succ]
      have hk_lt : ‖fixedPointIter Φ x₀ k - α‖ < δ := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hk_mem
      refine ⟨by rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (fixedPointIter Φ x₀ k - α)],
        hc.trans
          ((mul_le_mul_of_nonneg_left hk_norm (by positivity)).trans (by ring_nf; exact le_rfl))⟩
  refine ⟨fun k ↦ (hind k).1, ?_⟩
  rw [← tendsto_approxError_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖x₀ - α‖)
    (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa [approxError_apply] using (hind k).2)

/-- Local order-5 error equation for the three-point iteration starting near a simple root `α` in
a real Banach space. -/
theorem threePointIter_hasErrorEquation_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r) (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.ball α δ,
      HasErrorEquation (threePointIter F x₀) α 5 (threePointErrorOp5 F α) := by
  obtain ⟨δ₀, hδ₀, hδ₀r, C, hC, hrem⟩ := threePointStep_sub_root_norm_le_order5 hr hα hunit hF
  let δ₁ : ℝ := min δ₀ 1; have hδ₁ : 0 < δ₁ := lt_min hδ₀ zero_lt_one
  have hstep5 : ∀ x ∈ Metric.ball α δ₁,
      ‖threePointStep F x - α‖ ≤ (‖threePointErrorOp5 F α‖ + C) * ‖x - α‖ ^ 5 := by
    intro x hx
    have hx_one : ‖x - α‖ ≤ 1 := by
      have hx_lt : ‖x - α‖ < δ₁ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
      linarith [min_le_right δ₀ 1]
    have hL5 :
        ‖threePointErrorOp5 F α (fun _ ↦ x - α)‖ ≤ ‖threePointErrorOp5 F α‖ * ‖x - α‖ ^ 5 := by
      have h := (threePointErrorOp5 F α).le_opNorm (fun _ ↦ x - α)
      simp only [Finset.prod_const, Finset.card_fin] at h; exact h
    rw [show threePointStep F x - α =
      (threePointStep F x - α - threePointErrorOp5 F α (fun _ ↦ x - α)) +
        threePointErrorOp5 F α (fun _ ↦ x - α) by abel]
    exact (norm_add_le _ _).trans ((add_le_add ((hrem x (Metric.ball_subset_ball (min_le_left _ _)
      hx)).trans (mul_le_mul_of_nonneg_left (norm_pow_succ_le_of_le_one hx_one 5) hC)) hL5).trans
      (by ring_nf; exact le_rfl))
  obtain ⟨δ, hδ, hδ_le, hbasin⟩ :=
    exists_ball_fixedPointIter_tendsto_of_step_bound hδ₁ (by positivity) (by norm_num) hstep5
  refine ⟨δ, hδ, hδ_le.trans ((min_le_left _ _).trans hδ₀r), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hmem, hlim⟩ := hbasin x₀ hx₀
  refine ⟨hlim, Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [approxError_apply, threePointIter_succ] using
    hrem (threePointIter F x₀ k) (Metric.ball_subset_ball (hδ_le.trans (min_le_left _ _)) (hmem k))

/-- Local order-5 convergence of the three-point iteration near a simple root `α` in a real
Banach space. -/
theorem threePointIter_convergesOfOrder_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r : ℝ} (hr : 0 < r) (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.ball α δ, ConvergesOfOrder (threePointIter F x₀) α 5 := by
  obtain ⟨δ, hδ, hδr, heq⟩ := threePointIter_hasErrorEquation_five hr hα hunit hF
  exact ⟨δ, hδ, hδr, fun x₀ hx₀ ↦ (heq x₀ hx₀).convergesOfOrder⟩

/-- Euclidean specialization of `threePointIter_hasErrorEquation_five` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem threePointIter_hasErrorEquation_five_euclidean {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hα : F α = 0)
    (hunit : IsUnit (fderiv ℝ F α)) (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.ball α δ,
      HasErrorEquation (threePointIter F x₀) α 5 (threePointErrorOp5 F α) :=
  threePointIter_hasErrorEquation_five hr hα hunit hF

/-- Euclidean specialization of `threePointIter_convergesOfOrder_five` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem threePointIter_convergesOfOrder_five_euclidean {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hα : F α = 0)
    (hunit : IsUnit (fderiv ℝ F α)) (hF : ContDiffOn ℝ 6 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.ball α δ, ConvergesOfOrder (threePointIter F x₀) α 5 :=
  threePointIter_convergesOfOrder_five hr hα hunit hF

end IterOrderFive

end Papers.arxiv_2601_15323
