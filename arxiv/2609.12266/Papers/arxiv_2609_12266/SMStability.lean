module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Hashemi, Yuji Nakatsukasa, "Error
   bounds for the Sherman-Morrison formula and its modification with improved stability",
   arXiv:2609.12266, https://arxiv.org/abs/2609.12266. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12266.Defs
public import Papers.arxiv_2609_12266.SMBackwardError
public import Papers.arxiv_2609_12266.SMForwardError

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Relative Forward Error Bounds and Section 4.3 Stability Criteria for SM

Formalizes Section 2.4 computable relative forward error bounds and Section 4.3 growth-factor
stability criteria for the Sherman–Morrison algorithm (`SM:alg`) in
`MSM.tex`:

- Exact perturbation constants `smExactC_B`, `smExactC_F` and relative forward error bounds
  `sm_rel_forward_error_exact`, `sm_rel_forward_error_quad` (`rel-ferr-SM:eq`).
- Option 1 (`SM_relative_ferr0:eq`): `inv_norm_le_opNorm_div_of_toEuclideanLin_eq`,
  `sm_rel_forward_error_b_exact`, `sm_rel_forward_error_b_quad`.
- Option 2 (`solution-norm-bound:eq`, `SM_relative_ferr:eq`): `sm_solution_norm_lower_bound`,
  `sm_rel_forward_error_residual_exact`, `sm_rel_forward_error_residual_quad`.
- Option 3 (`sm-ferr-bnd-option3:eq`): `sm_rel_forward_error_option3_exact`,
  `sm_rel_forward_error_option3_quad`.
- Section 4.3 growth-factor criteria (`SMbackStabCriterion:eq`, `SMforStabCriterion0:eq`,
  `SMforStabCriterion:eq`): `sm_backward_growthFactor_quad`, `sm_backward_growthFactor_isBigO`,
  `sm_forward_growthFactor0_quad`, `sm_residual_lower_bound_cond_footnote`,
  `sm_forward_growthFactor_quad`.
-/

public section

namespace Papers.arxiv_2609_12266

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### Exact perturbation constants `c_B` and `c_F` -/

section ExactConstants
variable {n : ℕ}

/-- Exact non-asymptotic matrix-perturbation bound `c_B` from `sm_forward_error_exact`. -/
noncomputable def smExactC_B (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
  let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
  cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)

/-- Definitional expansion of `smExactC_B`. -/
theorem smExactC_B_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smExactC_B n c_s epsM A u v =
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖) := by rfl

/-- Nonnegativity of `smExactC_B`. -/
theorem smExactC_B_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : (n : ℝ) * epsM < 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ smExactC_B n c_s epsM A u v := by
  rw [smExactC_B_def]
  dsimp only
  have hgam := FloatingPoint.gammaConst_nonneg n heps0 hn_eps
  have hcA : 0 ≤ ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2 :=
    div_nonneg (by nlinarith) (sq_nonneg _)
  have hcv : 0 ≤ (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2 :=
    div_nonneg (by nlinarith) (sq_nonneg _)
  positivity

/-- Exact non-asymptotic right-hand-side perturbation bound `c_F` from `sm_forward_error_exact`. -/
noncomputable def smExactC_F (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ +
    (1 + c_s * epsM) *
      ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
        (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * (‖u‖ * ‖v‖)

/-- Definitional expansion of `smExactC_F`. -/
theorem smExactC_F_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smExactC_F n c_s epsM A u v =
      (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ +
        (1 + c_s * epsM) *
          ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
            (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * (‖u‖ * ‖v‖) := by rfl

/-- Nonnegativity of `smExactC_F`. -/
theorem smExactC_F_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : (n : ℝ) * epsM < 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ smExactC_F n c_s epsM A u v := by
  rw [smExactC_F_def]
  have h1e : 0 ≤ 1 - epsM := by linarith
  have hgam := FloatingPoint.gammaConst_nonneg n heps0 hn_eps
  positivity

end ExactConstants

/-! ### Private arithmetic, singular-value, and monotonicity helpers -/

section Helpers
variable {n : ℕ}

private lemma inv_sub_residual_mul_inv_singularValues_eq [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) (b x_hat : EuclideanSpace ℝ (Fin n)) :
    let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat
    0 < σmin ∧ ‖B⁻¹‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹) = 1 / (‖x_hat‖ * σmin - ‖r‖) ∧
      (0 < ‖x_hat‖ - ‖r‖ * σmin⁻¹ → 0 < ‖x_hat‖ * σmin - ‖r‖) := by
  dsimp only
  set σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
  set r := B.linearResidual b x_hat
  have hσ : ‖B⁻¹‖ = σmin⁻¹ := Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB
  have hσ_pos : 0 < σmin := inv_pos.mp (hσ ▸ l2_opNorm_inv_pos_of_isUnit hB)
  have hid : ‖x_hat‖ * σmin - ‖r‖ = (‖x_hat‖ - ‖r‖ * σmin⁻¹) * σmin := by
    field_simp [hσ_pos.ne']
  have hdiv : ‖B⁻¹‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹) = 1 / (‖x_hat‖ * σmin - ‖r‖) := by
    rw [hσ, hid, div_eq_mul_inv, mul_comm, ← mul_inv, ← one_div]
  exact ⟨hσ_pos, hdiv, fun hpos ↦ hid ▸ mul_pos hpos hσ_pos⟩

private lemma ratio_pert_norm_x_add_b_le [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (b x_hat : EuclideanSpace ℝ (Fin n)) :
    ((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + ‖b‖) / (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖) ≤
      (‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖ := by
  set B := rankOnePerturbed A u v
  have hBpos : 0 < ‖B‖ := l2_opNorm_pos_of_isUnit hB
  have hB_le : ‖B‖ ≤ ‖A‖ + ‖u‖ * ‖v‖ :=
    (one_le_div hBpos).mp (one_le_ratio_norm_add_vecMulVec u v hB)
  by_cases hden : 0 < ‖B‖ * ‖x_hat‖ + ‖b‖
  · rw [div_le_div_iff₀ hden hBpos]
    linarith [mul_le_mul_of_nonneg_right hB_le (norm_nonneg b)]
  · have h0 : ‖B‖ * ‖x_hat‖ + ‖b‖ = 0 := le_antisymm (not_lt.mp hden) (by positivity)
    rw [h0, div_zero]; positivity

private lemma sm_rel_exact_of_inv_le {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM r_inv : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v)) (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hxpos : 0 < ‖x‖) (hxinv : 1 / ‖x‖ ≤ r_inv)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ * smExactC_B n c_s epsM A u v < 1) :
    let B := rankOnePerturbed A u v
    let d := ‖B⁻¹‖ / (1 - ‖B⁻¹‖ * smExactC_B n c_s epsM A u v)
    let k_x := d * (c_s * epsM * ‖B‖ + smExactC_B n c_s epsM A u v)
    let k_y := d * smExactC_F n c_s epsM A u v
    ‖x_hat - x‖ / ‖x‖ ≤ k_x + k_y * (‖y_hat‖ * r_inv) ∧
      ‖x_hat - x‖ / ‖x‖ ≤ max k_x k_y * (1 + ‖y_hat‖ * r_inv) := by
  dsimp only
  set B := rankOnePerturbed A u v
  set cB := smExactC_B n c_s epsM A u v
  set cF := smExactC_F n c_s epsM A u v
  set k_x := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)
  set k_y := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF
  have hfe : ‖x_hat - x‖ ≤
      (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * ((c_s * epsM * ‖B‖ + cB) * ‖x‖ + cF * ‖y_hat‖) :=
    (sm_forward_error_exact hB hx hc_s heps0 heps1 hn_eps hβ hsm hsmall).2
  have hdiv : ‖x_hat - x‖ / ‖x‖ ≤ k_x + k_y * (‖y_hat‖ / ‖x‖) :=
    (div_le_div_of_nonneg_right hfe hxpos.le).trans_eq
      (by dsimp only [k_x, k_y]; field_simp [hxpos.ne'])
  have hcF : 0 ≤ cF := smExactC_F_nonneg hc_s heps0 heps1 hn_eps A u v
  have hden : 0 < 1 - ‖B⁻¹‖ * cB := sub_pos.mpr hsmall
  have hky_nn : 0 ≤ k_y := by dsimp only [k_y]; positivity
  have hy_div : ‖y_hat‖ / ‖x‖ ≤ ‖y_hat‖ * r_inv := by
    have hm := mul_le_mul_of_nonneg_left hxinv (norm_nonneg y_hat)
    rwa [mul_one_div] at hm
  have h1 : ‖x_hat - x‖ / ‖x‖ ≤ k_x + k_y * (‖y_hat‖ * r_inv) :=
    hdiv.trans (by linarith [mul_le_mul_of_nonneg_left hy_div hky_nn])
  have h2 : k_x + k_y * (‖y_hat‖ * r_inv) ≤ max k_x k_y * (1 + ‖y_hat‖ * r_inv) := by
    have hr_nn : 0 ≤ ‖y_hat‖ * r_inv :=
      mul_nonneg (norm_nonneg y_hat) (le_trans (by positivity) hxinv)
    linarith [le_max_left k_x k_y, mul_le_mul_of_nonneg_right (le_max_right k_x k_y) hr_nn,
      show max k_x k_y * (1 + ‖y_hat‖ * r_inv) = max k_x k_y + max k_x k_y * (‖y_hat‖ * r_inv) by
        ring]
  exact ⟨h1, h1.trans h2⟩

private lemma sm_rel_quad_of_inv_le [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM r_inv : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v)) (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hxpos : 0 < ‖x‖) (hxinv : 1 / ‖x‖ ≤ r_inv)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤
      epsM * B.l2CondNumber * smCheckC2 n c_s epsM A u v * (1 + ‖y_hat‖ * r_inv) +
        smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ * r_inv) * epsM ^ 2 := by
  dsimp only
  have h2 := (sm_forward_error_x_quad hB hx hc_s heps0 heps2 hn_eps2 hβ hsm hsmall).2
  have hdiv : ‖x_hat - x‖ / ‖x‖ ≤
      epsM * (rankOnePerturbed A u v).l2CondNumber * smCheckC2 n c_s epsM A u v *
          (1 + ‖y_hat‖ / ‖x‖) +
        smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / ‖x‖) * epsM ^ 2 :=
    (div_le_div_of_nonneg_right h2 hxpos.le).trans_eq (by field_simp [hxpos.ne'])
  have hM_nn : 0 ≤ smQuadM_B n c_s A u v := smQuadM_B_nonneg hc_s A u v
  have hD : 0 ≤ 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ smQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hsmall, this]
  have hchk2_nn := smCheckC2_nonneg (epsM := epsM) hc_s hD
  have hCb_nn := smQuadC_b_nonneg hc_s A u v hsmall
  have hκ_nn := Matrix.l2CondNumber_nonneg (rankOnePerturbed A u v)
  have hy_div : 1 + ‖y_hat‖ / ‖x‖ ≤ 1 + ‖y_hat‖ * r_inv := by
    have hm := mul_le_mul_of_nonneg_left hxinv (norm_nonneg y_hat)
    linarith [show ‖y_hat‖ / ‖x‖ = ‖y_hat‖ * (1 / ‖x‖) by ring]
  have h1 := mul_le_mul_of_nonneg_left hy_div (by positivity :
    0 ≤ epsM * (rankOnePerturbed A u v).l2CondNumber * smCheckC2 n c_s epsM A u v)
  have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_div hCb_nn) (sq_nonneg epsM)
  linarith

end Helpers

/-! ### Relative forward error bounds (`rel-ferr-SM:eq`) and Option 1 (`SM_relative_ferr0:eq`) -/

section RelativeAndOption1
variable {n : ℕ}

/-- Lower bound on `‖x‖` and upper bound on `1 / ‖x‖` from `B x = b` (`‖b‖ ≤ ‖B‖ ‖x‖`):
when `b ≠ 0`, we have `0 < ‖x‖` and `1 / ‖x‖ ≤ ‖B‖ / ‖b‖`. -/
theorem inv_norm_le_opNorm_div_of_toEuclideanLin_eq {B : Matrix (Fin n) (Fin n) ℝ}
    {x b : EuclideanSpace ℝ (Fin n)} (hx : B.toEuclideanLin x = b) (hb : b ≠ 0) :
    0 < ‖x‖ ∧ 1 / ‖x‖ ≤ ‖B‖ / ‖b‖ := by
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hble : ‖b‖ ≤ ‖B‖ * ‖x‖ := by rw [← hx]; exact l2_opNorm_toEuclideanLin_le B x
  have hxpos : 0 < ‖x‖ := by
    by_contra hle
    have hx0 : ‖x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg x)
    rw [hx0, mul_zero] at hble; linarith
  refine ⟨hxpos, ?_⟩
  rw [div_le_div_iff₀ hxpos hbpos]; linarith

/-- Exact non-asymptotic relative forward error bounds (`rel-ferr-SM:eq`): proves both the
`k_x, k_y` bound and the `max k_x k_y` bound on `‖x_hat - x‖ / ‖x‖`. -/
theorem sm_rel_forward_error_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall :
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1) :
    let B := rankOnePerturbed A u v
    let cB := smExactC_B n c_s epsM A u v; let cF := smExactC_F n c_s epsM A u v
    let k_x := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)
    let k_y := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF
    ‖x_hat - x‖ / ‖x‖ ≤ k_x + k_y * (‖y_hat‖ / ‖x‖) ∧
      ‖x_hat - x‖ / ‖x‖ ≤ max k_x k_y * (1 + ‖y_hat‖ / ‖x‖) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  simpa only [div_eq_mul_inv, one_mul] using
    sm_rel_exact_of_inv_le hB hx hxpos le_rfl hc_s heps0 heps1 hn_eps hβ hsm hsmall

/-- First-order relative forward error bounds (`rel-ferr-SM:eq`) with explicit `smQuadC_b`
quadratic remainder: proves both the `smCheckC1`/`smCheckC2` bound and the `smCheckC2` bound. -/
theorem sm_rel_forward_error_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤
        epsM * B.l2CondNumber *
            (smCheckC1 n c_s epsM A u v + smCheckC2 n c_s epsM A u v * (‖y_hat‖ / ‖x‖)) +
          smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / ‖x‖) * epsM ^ 2 ∧
      ‖x_hat - x‖ / ‖x‖ ≤
        epsM * B.l2CondNumber * smCheckC2 n c_s epsM A u v * (1 + ‖y_hat‖ / ‖x‖) +
          smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / ‖x‖) * epsM ^ 2 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  obtain ⟨h1, h2⟩ := sm_forward_error_x_quad hB hx hc_s heps0 heps2 hn_eps2 hβ hsm hsmall
  exact ⟨(div_le_div_of_nonneg_right h1 hxpos.le).trans_eq (by field_simp [hxpos.ne']),
    (div_le_div_of_nonneg_right h2 hxpos.le).trans_eq (by field_simp [hxpos.ne'])⟩

/-- Option 1 computable relative forward error bounds (`SM_relative_ferr0:eq`) in exact
non-asymptotic form, replacing `1 / ‖x‖` via `‖b‖ ≤ ‖B‖ ‖x‖` when `b ≠ 0`. -/
theorem sm_rel_forward_error_b_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall :
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1) :
    let B := rankOnePerturbed A u v
    let cB := smExactC_B n c_s epsM A u v; let cF := smExactC_F n c_s epsM A u v
    let k_x := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)
    let k_y := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF
    ‖x_hat - x‖ / ‖x‖ ≤ k_x + k_y * (‖B‖ * (‖y_hat‖ / ‖b‖)) ∧
      ‖x_hat - x‖ / ‖x‖ ≤ max k_x k_y * (1 + ‖B‖ * (‖y_hat‖ / ‖b‖)) := by
  obtain ⟨hxpos, hxinv⟩ := inv_norm_le_opNorm_div_of_toEuclideanLin_eq hx hb
  have h := sm_rel_exact_of_inv_le hB hx hxpos hxinv hc_s heps0 heps1 hn_eps hβ hsm hsmall
  simpa only [show ∀ r : ℝ, ‖y_hat‖ * (r / ‖b‖) = r * (‖y_hat‖ / ‖b‖) by intro r; ring] using h

/-- Option 1 computable relative forward error bound (`SM_relative_ferr0:eq`) with explicit
`smQuadC_b` quadratic remainder when `b ≠ 0`. -/
theorem sm_rel_forward_error_b_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤
      epsM * B.l2CondNumber * smCheckC2 n c_s epsM A u v * (1 + ‖B‖ * (‖y_hat‖ / ‖b‖)) +
        smQuadC_b n c_s epsM A u v * (1 + ‖B‖ * (‖y_hat‖ / ‖b‖)) * epsM ^ 2 := by
  obtain ⟨hxpos, hxinv⟩ := inv_norm_le_opNorm_div_of_toEuclideanLin_eq hx hb
  have h := sm_rel_quad_of_inv_le hB hx hxpos hxinv hc_s heps0 heps2 hn_eps2 hβ hsm hsmall
  simpa only [show ∀ r : ℝ, ‖y_hat‖ * (r / ‖b‖) = r * (‖y_hat‖ / ‖b‖) by intro r; ring] using h

end RelativeAndOption1

/-! ### Option 2 (`solution-norm-bound:eq`, `SM_relative_ferr:eq`) and Option 3
(`sm-ferr-bnd-option3:eq`) -/

section Option2AndOption3
variable {n : ℕ}

/-- A posteriori solution-norm lower bound (`solution-norm-bound:eq`): when `B` is nonsingular,
`B x = b`, and `0 < ‖x_hat‖ - ‖r‖ * σ_{n-1}(B)⁻¹`, we have `0 < ‖x‖` and
`1 / ‖x‖ ≤ 1 / (‖x_hat‖ - ‖r‖ * σ_{n-1}(B)⁻¹)`. -/
theorem sm_solution_norm_lower_bound [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) {b x x_hat : EuclideanSpace ℝ (Fin n)} (hx : B.toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) :
    0 < ‖x‖ ∧ 1 / ‖x‖ ≤ 1 / (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) :=
  (norm_inv_le_of_residual_lower_bound hB hx).2.2 hpos

/-- Option 2 computable relative forward error bounds (`SM_relative_ferr:eq`) in exact
non-asymptotic form under `0 < ‖x_hat‖ - ‖r‖ * σ_{n-1}(B)⁻¹`. -/
theorem sm_rel_forward_error_residual_exact [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall :
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1) :
    let B := rankOnePerturbed A u v
    let r := B.linearResidual b x_hat; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let cB := smExactC_B n c_s epsM A u v; let cF := smExactC_F n c_s epsM A u v
    let k_x := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)
    let k_y := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF
    ‖x_hat - x‖ / ‖x‖ ≤ k_x + k_y * (‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) ∧
      ‖x_hat - x‖ / ‖x‖ ≤ max k_x k_y * (1 + ‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) := by
  obtain ⟨hxpos, hxinv⟩ := sm_solution_norm_lower_bound hB hx hpos
  simpa only [mul_one_div] using
    sm_rel_exact_of_inv_le hB hx hxpos hxinv hc_s heps0 heps1 hn_eps hβ hsm hsmall

/-- Option 2 computable relative forward error bound (`SM_relative_ferr:eq`) with explicit
`smQuadC_b` quadratic remainder under `0 < ‖x_hat‖ - ‖r‖ * σ_{n-1}(B)⁻¹`. -/
theorem sm_rel_forward_error_residual_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let r := B.linearResidual b x_hat; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    ‖x_hat - x‖ / ‖x‖ ≤
      epsM * B.l2CondNumber * smCheckC2 n c_s epsM A u v *
          (1 + ‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) +
        smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) * epsM ^ 2 := by
  obtain ⟨hxpos, hxinv⟩ := sm_solution_norm_lower_bound hB hx hpos
  simpa only [mul_one_div] using
    sm_rel_quad_of_inv_le hB hx hxpos hxinv hc_s heps0 heps2 hn_eps2 hβ hsm hsmall

/-- Option 3 computable relative forward error bound (`sm-ferr-bnd-option3:eq`) in exact
non-asymptotic form, retaining `‖b‖` rather than replacing it by `‖B‖ ‖x‖`. -/
theorem sm_rel_forward_error_option3_exact [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall :
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1) :
    let B := rankOnePerturbed A u v
    let r := B.linearResidual b x_hat; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let cB := smExactC_B n c_s epsM A u v; let cF := smExactC_F n c_s epsM A u v
    ‖x_hat - x‖ / ‖x‖ ≤ (1 / (1 - ‖B⁻¹‖ * cB)) *
      ((c_s * epsM * ‖b‖ + cF * ‖y_hat‖) / (‖x_hat‖ * σmin - ‖r‖) + ‖B⁻¹‖ * cB) := by
  obtain ⟨hxpos, hxinv⟩ := sm_solution_norm_lower_bound hB hx hpos
  obtain ⟨_, hdiv_eq, _⟩ := inv_sub_residual_mul_inv_singularValues_eq hB b x_hat
  set B := rankOnePerturbed A u v
  set r := B.linearResidual b x_hat
  set σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
  set cB := smExactC_B n c_s epsM A u v
  set cF := smExactC_F n c_s epsM A u v
  have hfe : ‖x_hat - x‖ ≤
      (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖b‖ + cF * ‖y_hat‖ + cB * ‖x‖) :=
    (sm_forward_error_exact hB hx hc_s heps0 heps1 hn_eps hβ hsm hsmall).1
  have hcF : 0 ≤ cF := smExactC_F_nonneg hc_s heps0 heps1 hn_eps A u v
  have hden : 0 < 1 - ‖B⁻¹‖ * cB := sub_pos.mpr hsmall
  have hdiv : ‖x_hat - x‖ / ‖x‖ ≤ (1 / (1 - ‖B⁻¹‖ * cB)) *
      ((c_s * epsM * ‖b‖ + cF * ‖y_hat‖) * (‖B⁻¹‖ * (1 / ‖x‖)) + ‖B⁻¹‖ * cB) :=
    (div_le_div_of_nonneg_right hfe hxpos.le).trans_eq (by field_simp [hxpos.ne'])
  have hbinv_le : ‖B⁻¹‖ * (1 / ‖x‖) ≤ 1 / (‖x_hat‖ * σmin - ‖r‖) := calc
    ‖B⁻¹‖ * (1 / ‖x‖) ≤ ‖B⁻¹‖ * (1 / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) :=
      mul_le_mul_of_nonneg_left hxinv (norm_nonneg B⁻¹)
    _ = ‖B⁻¹‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹) := mul_one_div _ _
    _ = 1 / (‖x_hat‖ * σmin - ‖r‖) := hdiv_eq
  have hnum :=
    mul_le_mul_of_nonneg_left hbinv_le (by positivity : 0 ≤ c_s * epsM * ‖b‖ + cF * ‖y_hat‖)
  have hout := mul_le_mul_of_nonneg_left (add_le_add hnum (le_refl (‖B⁻¹‖ * cB)))
    (div_nonneg zero_le_one hden.le)
  rw [show (c_s * epsM * ‖b‖ + cF * ‖y_hat‖) * (1 / (‖x_hat‖ * σmin - ‖r‖)) =
    (c_s * epsM * ‖b‖ + cF * ‖y_hat‖) / (‖x_hat‖ * σmin - ‖r‖) by ring] at hout
  exact hdiv.trans hout

/-- Option 3 computable relative forward error bounds (`sm-ferr-bnd-option3:eq`) with explicit
`smQuadC_b` quadratic remainder (`MSM.tex` L798 and L813). -/
theorem sm_rel_forward_error_option3_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let r := B.linearResidual b x_hat; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
    ‖x_hat - x‖ / ‖x‖ ≤ (epsM * ‖B⁻¹‖ / D) * (c_s * (‖b‖ / ‖x‖) +
          ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * (‖y_hat‖ / ‖x‖) +
          smTildeC1 n c_s A u v * ‖B‖) +
        smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / ‖x‖) * epsM ^ 2 ∧
      ‖x_hat - x‖ / ‖x‖ ≤ (epsM / D) * ((c_s * ‖b‖ +
            ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖) /
            (‖x_hat‖ * σmin - ‖r‖) + smTildeC1 n c_s A u v * B.l2CondNumber) +
        smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) * epsM ^ 2 := by
  obtain ⟨hxpos, hxinv⟩ := sm_solution_norm_lower_bound hB hx hpos
  obtain ⟨_, hdiv_eq, _⟩ := inv_sub_residual_mul_inv_singularValues_eq hB b x_hat
  have hbq := sm_forward_error_b_quad hB hx hc_s heps0 heps2 hn_eps2 hβ hsm hsmall
  set B := rankOnePerturbed A u v; set r := B.linearResidual b x_hat
  set σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
  set D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
  have hb1 : ‖x_hat - x‖ / ‖x‖ ≤ (epsM * ‖B⁻¹‖ / D) * (c_s * (‖b‖ / ‖x‖) +
        ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * (‖y_hat‖ / ‖x‖) +
        smTildeC1 n c_s A u v * ‖B‖) +
      smQuadC_b n c_s epsM A u v * (1 + ‖y_hat‖ / ‖x‖) * epsM ^ 2 :=
    (div_le_div_of_nonneg_right hbq hxpos.le).trans_eq (by field_simp [hxpos.ne']; ring)
  refine ⟨hb1, ?_⟩
  have hM_nn : 0 ≤ smQuadM_B n c_s A u v := smQuadM_B_nonneg hc_s A u v
  have hD : 0 ≤ D := by
    have : 0 ≤ smQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    dsimp only [D]; linarith only [hsmall, this]
  have hCb_nn := smQuadC_b_nonneg hc_s A u v hsmall
  have hbinv_le : ‖B⁻¹‖ * (1 / ‖x‖) ≤ 1 / (‖x_hat‖ * σmin - ‖r‖) := calc
    ‖B⁻¹‖ * (1 / ‖x‖) ≤ ‖B⁻¹‖ * (1 / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) :=
      mul_le_mul_of_nonneg_left hxinv (norm_nonneg _)
    _ = ‖B⁻¹‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹) := mul_one_div _ _
    _ = 1 / (‖x_hat‖ * σmin - ‖r‖) := hdiv_eq
  have hlin_rew : (epsM * ‖B⁻¹‖ / D) * (c_s * (‖b‖ / ‖x‖) +
        ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * (‖y_hat‖ / ‖x‖) +
        smTildeC1 n c_s A u v * ‖B‖) =
      (epsM / D) * ((c_s * ‖b‖ + ((2 * c_s + 1) * ‖A‖ +
          (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖) * (‖B⁻¹‖ * (1 / ‖x‖)) +
        smTildeC1 n c_s A u v * B.l2CondNumber) := by
    rw [Matrix.l2CondNumber_def]; ring
  have hlin_le : (epsM * ‖B⁻¹‖ / D) * (c_s * (‖b‖ / ‖x‖) +
        ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * (‖y_hat‖ / ‖x‖) +
        smTildeC1 n c_s A u v * ‖B‖) ≤
      (epsM / D) * ((c_s * ‖b‖ + ((2 * c_s + 1) * ‖A‖ +
          (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖) / (‖x_hat‖ * σmin - ‖r‖) +
        smTildeC1 n c_s A u v * B.l2CondNumber) := by
    rw [hlin_rew]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (div_nonneg heps0 hD)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hbinv_le) (by positivity)
  have hy_div : 1 + ‖y_hat‖ / ‖x‖ ≤ 1 + ‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹) := by
    have hm := mul_le_mul_of_nonneg_left hxinv (norm_nonneg y_hat)
    linarith [show ‖y_hat‖ / ‖x‖ = ‖y_hat‖ * (1 / ‖x‖) by ring,
      show ‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹) = ‖y_hat‖ * (1 / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) by ring]
  have hq_le :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_div hCb_nn) (sq_nonneg epsM)
  linarith

end Option2AndOption3

/-! ### Section 4.3 SM backward and forward stability growth-factor criteria -/

section GrowthFactorCriteria
variable {n : ℕ}

/-- Section 4.3 SM backward-stability growth-factor bound (`SMbackStabCriterion:eq`, `MSM.tex`
L1925–1929), separating `(‖A‖ + ‖u‖ * ‖v‖) / ‖B‖` from `smBackwardGrowthFactor`. -/
theorem sm_backward_growthFactor_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) +
        epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * smBackwardGrowthFactor A u v b x_hat y_hat +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          (((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖y_hat‖)) / (‖B‖ * ‖x_hat‖ + ‖b‖)) * epsM ^ 2 := by
  have hbe := sm_backwardError_quad hc_s heps0 heps2 hn_eps2 hβ hsm
  have h1 := mul_le_mul_of_nonneg_left (ratio_pert_norm_x_add_b_le hB b x_hat)
    (by positivity : 0 ≤ epsM * ((n : ℝ) + 2 + c_s))
  rw [smBackwardGrowthFactor_def]; linarith

/-- Asymptotic $O(\varepsilon^2)$ Section 4.3 SM backward-stability criterion
(`SMbackStabCriterion:eq`) when `A` and `B` are nonsingular and `smBackwardGrowthFactor ≤ Γ`. -/
theorem sm_backward_growthFactor_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s Γ : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε)
    (hΓ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), smBackwardGrowthFactor A u v b (x_hat ε) (y_hat ε) ≤ Γ) :
    let B := rankOnePerturbed A u v
    ∃ rem : ℝ → ℝ,
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ), B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ ≤
        ε * (((n : ℝ) + 2 + c_s) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) +
          (2 * (n : ℝ) + 3 + 2 * c_s) * Γ) + rem ε) ∧
        rem =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  set B := rankOnePerturbed A u v
  let lin : ℝ → ℝ := fun ε ↦
    ε * ((n : ℝ) + 2 + c_s) * (((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat ε‖ + ‖b‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) +
      ε * (2 * (n : ℝ) + 3 + 2 * c_s) * (((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat ε‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖))
  let rem : ℝ → ℝ := fun ε ↦ max 0 (B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ - lin ε)
  refine ⟨rem, ?_, sm_backwardError_isBigO hA hB hc_s hsm⟩
  filter_upwards [eventually_mem_nhdsWithin, hΓ] with ε hε0 hγε
  have h0 : 0 ≤ ε := hε0
  have hx_ratio := ratio_pert_norm_x_add_b_le hB b (x_hat ε)
  have hy_ratio : ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat ε‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖) ≤ Γ := by
    simpa [smBackwardGrowthFactor_def] using hγε
  have h1 := mul_le_mul_of_nonneg_left hx_ratio (by positivity : 0 ≤ ε * ((n : ℝ) + 2 + c_s))
  have h2 :=
    mul_le_mul_of_nonneg_left hy_ratio (by positivity : 0 ≤ ε * (2 * (n : ℝ) + 3 + 2 * c_s))
  have hrem_ge : B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ - lin ε ≤ rem ε := le_max_right _ _
  dsimp only [lin] at hrem_ge; linarith

/-- Section 4.3 Option 1 forward-stability growth-factor bound (`SMforStabCriterion0:eq`,
`MSM.tex` L1931–1935). -/
theorem sm_forward_growthFactor0_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
    ‖x_hat - x‖ / ‖x‖ ≤
      epsM * B.l2CondNumber * ((2 * (n : ℝ) + 2 * c_s + 3) / D) *
          ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + smForwardGrowthFactor0 A u v b y_hat) +
        smQuadC_b n c_s epsM A u v * (1 + ‖B‖ * (‖y_hat‖ / ‖b‖)) * epsM ^ 2 := by
  have h := sm_rel_forward_error_b_quad hB hx hb hc_s heps0 heps2 hn_eps2 hβ hsm hsmall
  have hBpos := l2_opNorm_pos_of_isUnit hB
  refine h.trans_eq ?_
  rw [smCheckC2_def, smTildeC2_def, smForwardGrowthFactor0_def]; field_simp [hBpos.ne']

/-- Footnote and growth-factor identities for Option 2 (`SMforStabCriterion:eq`, `MSM.tex`
L1936–1945). -/
theorem sm_residual_lower_bound_cond_footnote [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b x x_hat y_hat : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) :
    let B := rankOnePerturbed A u v
    let r := B.linearResidual b x_hat; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    ‖B‖ * (‖x_hat‖ - ‖r‖ * σmin⁻¹) = ‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ∧
      (0 < ‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ↔ 0 < ‖x_hat‖ - ‖r‖ * σmin⁻¹) ∧
      ‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ≤ ‖B‖ * ‖x‖ ∧
      ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) * (‖y_hat‖ / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) =
        smForwardGrowthFactor A u v b x_hat y_hat := by
  set B := rankOnePerturbed A u v
  have hσ := Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB
  have hBpos := l2_opNorm_pos_of_isUnit hB
  have hc1 : ‖B‖ * (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
        ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) =
      ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber := by
    rw [← hσ, Matrix.l2CondNumber_def]; ring
  have hc2 : 0 < ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber ↔
      0 < ‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
        ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹ := by
    rw [← hc1, mul_pos_iff_of_pos_left hBpos]
  have hc3 := (norm_inv_le_of_residual_lower_bound hB (x_hat := x_hat) hx).2.1
  have hc4 : ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) * (‖y_hat‖ / (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
        ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹)) =
      smForwardGrowthFactor A u v b x_hat y_hat := by
    rw [smForwardGrowthFactor_def, div_mul_div_comm]; dsimp only [B] at hc1 ⊢; rw [hc1]
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- Section 4.3 Option 2 forward-stability growth-factor bound (`SMforStabCriterion:eq`, `MSM.tex`
L1940–1945) under `0 < ‖B‖ * ‖x_hat‖ - ‖r‖ * κ(B)`. -/
theorem sm_forward_growthFactor_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖rankOnePerturbed A u v‖ * ‖x_hat‖ -
      ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ * (rankOnePerturbed A u v).l2CondNumber)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let r := B.linearResidual b x_hat
    let D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
    ‖x_hat - x‖ / ‖x‖ ≤
      epsM * B.l2CondNumber * ((2 * (n : ℝ) + 2 * c_s + 3) / D) *
          ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + smForwardGrowthFactor A u v b x_hat y_hat) +
        smQuadC_b n c_s epsM A u v *
          (1 + (‖B‖ * ‖y_hat‖) / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber)) * epsM ^ 2 := by
  obtain ⟨hc1, hc2, _, hc4⟩ := sm_residual_lower_bound_cond_footnote (y_hat := y_hat) hB hx
  have h := sm_rel_forward_error_residual_quad hB hx (hc2.mp hpos) hc_s heps0 heps2 hn_eps2 hβ hsm
    hsmall
  have hBpos := l2_opNorm_pos_of_isUnit hB
  refine h.trans_eq ?_
  rw [smCheckC2_def, smTildeC2_def]
  set B := rankOnePerturbed A u v
  have hlin : ((2 * (n : ℝ) + 2 * c_s + 3) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) /
        (1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber)) *
        (1 + ‖y_hat‖ / (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
          ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹)) =
      ((2 * (n : ℝ) + 2 * c_s + 3) / (1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber)) *
        ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + smForwardGrowthFactor A u v b x_hat y_hat) := by
    rw [← hc4]; ring
  have hquad : ‖y_hat‖ / (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
        ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) =
      (‖B‖ * ‖y_hat‖) / (‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber) := by
    rw [← hc1]; field_simp [hBpos.ne']
  rw [mul_assoc (epsM * B.l2CondNumber), hlin, hquad]; ring

end GrowthFactorCriteria

end Papers.arxiv_2609_12266
