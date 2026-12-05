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
public import Papers.arxiv_2609_12266.MSMBackwardError
public import Papers.arxiv_2609_12266.MSMForwardError

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Relative Forward Error Bounds and Stability Criteria for MSM

Formalizes Section 4.2 computable relative forward error bounds (`eq:MSM-FerrBnd3`, Options 1–3),
`Corollary 4.4` (`MSM-ferr-bnd-new:eq`), and Section 4.3 backward/forward stability growth-factor
criteria (`MSMbackStabCriterion:eq`, `MSMforStabCriterion1:eq`, `MSMforStabCriterion:eq`) from
`MSM.tex` (`arXiv:2609.12266`).

## Source notes

- `Corollary 4.4` requires `msmTildeC5 c_s A u v ≤ 1 + c_s + msmTildeC4 c_s A u v` (`c_5 ≤ c_6`);
  `msm_corollary44_repaired_quad`, `msm_forward_growthFactor1_repaired_quad`, and
  `msm_forward_growthFactor_repaired_quad` provide unconditional repaired bounds.
-/

public section

open Filter Topology

namespace Papers.arxiv_2609_12266

open scoped Matrix.Norms.L2Operator
open FloatingPoint (gammaConst)

/-! ### Exact non-asymptotic MSM perturbation constants -/

section ExactConstants
variable {n : ℕ}

/-- Exact matrix perturbation bound `c_B` for non-asymptotic relative MSM forward error bounds. -/
noncomputable def msmExactCB (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c_s * epsM + (1 + c_s * epsM) * gammaConst 1 epsM) * ‖A‖ +
    (gammaConst 2 epsM + gammaConst (n + 1) epsM +
      gammaConst 2 epsM * gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)

/-- Definitional expansion of `msmExactCB`. -/
theorem msmExactCB_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : msmExactCB c_s epsM A u v =
    (c_s * epsM + (1 + c_s * epsM) * gammaConst 1 epsM) * ‖A‖ +
      (gammaConst 2 epsM + gammaConst (n + 1) epsM +
        gammaConst 2 epsM * gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖) := by rfl

/-- Exact right-hand-side perturbation coefficient `c_b` for non-asymptotic MSM bounds. -/
noncomputable def msmExactCb (c_s epsM : ℝ) : ℝ := epsM + c_s * epsM * (1 + epsM)

/-- Definitional expansion of `msmExactCb`. -/
theorem msmExactCb_def (c_s epsM : ℝ) :
    msmExactCb c_s epsM = epsM + c_s * epsM * (1 + epsM) := by rfl

/-- Exact `‖p_hat‖` coefficient `c_G` for non-asymptotic relative MSM forward error bounds. -/
noncomputable def msmExactCG (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let c5 := (1 + gammaConst 3 epsM) * (1 + epsM) ^ 2
  (((epsM + (c5 - 1)) + c_s * epsM * (1 + epsM) + c_s * epsM * c5) * ‖A‖ +
    (1 + gammaConst 2 epsM) * (gammaConst (n + 1) epsM + gammaConst (n + 3) epsM) *
      (‖u‖ * ‖v‖)) * (1 / (1 - epsM))

/-- Definitional expansion of `msmExactCG`. -/
theorem msmExactCG_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : msmExactCG c_s epsM A u v =
    (((epsM + ((1 + gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1)) + c_s * epsM * (1 + epsM) +
        c_s * epsM * ((1 + gammaConst 3 epsM) * (1 + epsM) ^ 2)) * ‖A‖ +
      (1 + gammaConst 2 epsM) * (gammaConst (n + 1) epsM + gammaConst (n + 3) epsM) *
        (‖u‖ * ‖v‖)) * (1 / (1 - epsM)) := by rfl

/-- Exact `|θ_hat| + |θ1_hat|` coefficient `c_{g,u}` for non-asymptotic MSM bounds. -/
noncomputable def msmExactCgu (c_s epsM : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c_s * epsM * ((1 + gammaConst 3 epsM) * (1 + epsM) ^ 2) * ‖u‖

/-- Definitional expansion of `msmExactCgu`. -/
theorem msmExactCgu_def (c_s epsM : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    msmExactCgu c_s epsM u =
      c_s * epsM * ((1 + gammaConst 3 epsM) * (1 + epsM) ^ 2) * ‖u‖ := by rfl

end ExactConstants

/-! ### Private norm-ratio, smallness, and scalar helpers -/

section Helpers
variable {n : ℕ}

private lemma div_le_mul_of_one_div_le {a b d : ℝ} (ha : 0 ≤ a) (hinv : 1 / b ≤ d) :
    a / b ≤ d * a := by
  rw [div_eq_mul_inv, ← one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hinv ha

private lemma inv_norm_le_div_b {B : Matrix (Fin n) (Fin n) ℝ} {b x : EuclideanSpace ℝ (Fin n)}
    (hx : B.toEuclideanLin x = b) (hb : b ≠ 0) : x ≠ 0 ∧ 1 / ‖x‖ ≤ ‖B‖ / ‖b‖ := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hb (by rw [← hx, h0, map_zero])
  have hbx : ‖b‖ ≤ ‖B‖ * ‖x‖ := hx ▸ l2_opNorm_toEuclideanLin_le B x
  exact ⟨hx_ne, (div_le_div_iff₀ (norm_pos_iff.mpr hx_ne) (norm_pos_iff.mpr hb)).mpr (by linarith)⟩

private lemma inv_norm_le_div_res [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B)
    {b x x_hat : EuclideanSpace ℝ (Fin n)} (hx : B.toEuclideanLin x = b)
    (hpos : 0 < ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber) :
    x ≠ 0 ∧ 1 / ‖x‖ ≤ ‖B‖ / (‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber) := by
  have hB_pos := l2_opNorm_pos_of_isUnit hB
  have hσ : ‖B‖ * (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) =
      ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber := by
    rw [Matrix.l2CondNumber_def, Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB]; ring
  have hpos' := (mul_pos_iff_of_pos_left hB_pos).mp (hσ.symm ▸ hpos)
  obtain ⟨hx_pos, hinv⟩ := (norm_inv_le_of_residual_lower_bound hB hx).2.2 hpos'
  exact ⟨norm_pos_iff.mp hx_pos, hinv.trans_eq (by rw [← hσ]; field_simp [hB_pos.ne', hpos'.ne'])⟩

private lemma msm_den_pos_of_small {c_s epsM : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hc_s : 0 ≤ c_s)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    0 < 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
  have := mul_nonneg (msmQuadM_B_nonneg hc_s A u v) (sq_nonneg epsM); linarith only [hsmall, this]

private lemma eventually_Ico_nonneg {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ), 0 ≤ ε ∧ ε < c :=
  mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, Set.mem_Iio.mpr hc, fun _ ⟨h1, h0⟩ ↦ ⟨h0, h1⟩⟩

private lemma msm_exact_coeffs_nonneg (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM)
    (heps1 : epsM < 1) (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) :
    0 ≤ msmExactCb c_s epsM ∧ 0 ≤ msmExactCG c_s epsM A u v ∧ 0 ≤ msmExactCgu c_s epsM u := by
  have hlt (k : ℕ) (hk : k ≤ n + 3) : 0 ≤ gammaConst k epsM :=
    FloatingPoint.gammaConst_nonneg k heps0
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk) heps0).trans_lt hn_eps)
  have := hlt 2 (by omega); have hg3 := hlt 3 (by omega)
  have := hlt (n + 1) (by omega); have := hlt (n + 3) le_rfl
  have : 0 ≤ (1 + gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 := by
    nlinarith [show 1 ≤ (1 + epsM) ^ 2 by nlinarith]
  have := sub_pos.mpr heps1
  rw [msmExactCb_def, msmExactCG_def, msmExactCgu_def]
  exact ⟨by positivity, by positivity, by positivity⟩

private lemma rel_exact_of_inv {dx nx Binv cB cb Bnorm cG np cgu nth d : ℝ}
    (hrel : dx / nx ≤ (Binv / (1 - Binv * cB)) * ((cb * Bnorm + cB) + (cG * np + cgu * nth) / nx))
    (hBinv : 0 ≤ Binv) (hden : 0 < 1 - Binv * cB) (hcG : 0 ≤ cG) (hnp : 0 ≤ np)
    (hcgu : 0 ≤ cgu) (hnth : 0 ≤ nth) (hinv : 1 / nx ≤ d) :
    dx / nx ≤ (Binv / (1 - Binv * cB)) * ((cb * Bnorm + cB) + d * (cG * np + cgu * nth)) :=
  hrel.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_mul_of_one_div_le
    (by positivity) hinv)) (div_nonneg hBinv hden.le))

private lemma rel_quad_of_inv {dx nx epsM κ c3 c4 c5 np th1 th2 C2 d : ℝ}
    (hrel : dx / nx ≤ epsM * κ * (c3 + (c4 * np + c5 * (th1 + th2)) / nx) +
      C2 * (1 + (np + th1 + th2) / nx) * epsM ^ 2)
    (heps0 : 0 ≤ epsM) (hκ : 0 ≤ κ) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) (hC2 : 0 ≤ C2)
    (hnp : 0 ≤ np) (hth1 : 0 ≤ th1) (hth2 : 0 ≤ th2) (hinv : 1 / nx ≤ d) :
    dx / nx ≤ epsM * κ * (c3 + d * (c4 * np + c5 * (th1 + th2))) +
      C2 * (1 + d * (np + th1 + th2)) * epsM ^ 2 :=
  hrel.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_mul_of_one_div_le
    (by positivity) hinv)) (mul_nonneg heps0 hκ)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_mul_of_one_div_le
      (by positivity) hinv)) hC2) (sq_nonneg epsM)))

private lemma option10_exact_step {dx nx Binv cB cb nb cG np cgu nth σmin nxh nr : ℝ}
    (h1 : dx ≤ (Binv / (1 - Binv * cB)) * (cb * nb + cG * np + cgu * nth + cB * nx))
    (hσ_inv : Binv = σmin⁻¹) (hσ_pos : 0 < σmin) (hx_pos : 0 < nx)
    (hpos : 0 < nxh - nr * σmin⁻¹) (hlow : nxh - nr * σmin⁻¹ ≤ nx) (hden : 0 < 1 - Binv * cB)
    (hnum : 0 ≤ cb * nb + cG * np + cgu * nth) :
    dx / nx ≤
        (1 / (1 - Binv * cB)) * ((cb * nb + cG * np + cgu * nth) / (nx * σmin) + Binv * cB) ∧
      dx / nx ≤ (1 / (1 - Binv * cB)) *
        ((cb * nb + cG * np + cgu * nth) / (nxh * σmin - nr) + Binv * cB) := by
  have hbd : dx / nx ≤ (1 / (1 - Binv * cB)) *
      ((cb * nb + cG * np + cgu * nth) / (nx * σmin) + Binv * cB) :=
    (div_le_div_of_nonneg_right h1 hx_pos.le).trans_eq
      (by rw [hσ_inv]; field_simp [hx_pos.ne', hσ_pos.ne', hden.ne'])
  have hσ_mul : nxh * σmin - nr = (nxh - nr * σmin⁻¹) * σmin := by field_simp [hσ_pos.ne']
  have hdiv := div_le_div_of_nonneg_left hnum (hσ_mul.symm ▸ mul_pos hpos hσ_pos)
    (hσ_mul.symm ▸ mul_le_mul_of_nonneg_right hlow hσ_pos.le)
  exact ⟨hbd, hbd.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl)
    (one_div_nonneg.mpr hden.le))⟩

private lemma option10_quad_step
    {dx nx epsM Binv D L1 L2 t3 Bnorm nb κ σmin Cb C2 auv np th1 th2 nu nxh nr : ℝ}
    (hbq : dx ≤ (epsM * Binv / D) * (L1 + L2 + t3 * Bnorm * nx) +
      Cb * (nb + auv * (nx + np) + nu * (th1 + th2)) * epsM ^ 2)
    (hb_le : nb ≤ Bnorm * nx) (hκ_eq : Bnorm * Binv = κ) (hσ_inv : Binv = σmin⁻¹)
    (hσ_pos : 0 < σmin) (hC2_eq : C2 = (Bnorm + auv + nu) * Cb) (hx_pos : 0 < nx)
    (hpos : 0 < nxh - nr * σmin⁻¹) (hlow : nxh - nr * σmin⁻¹ ≤ nx)
    (hinv : 1 / nx ≤ 1 / (nxh - nr * σmin⁻¹)) (hD_pos : 0 < D) (heps0 : 0 ≤ epsM)
    (hCb : 0 ≤ Cb) (hC2 : 0 ≤ C2) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hnp : 0 ≤ np)
    (hth1 : 0 ≤ th1) (hth2 : 0 ≤ th2) (hauv : 0 ≤ auv) (hnu : 0 ≤ nu) (hBnorm : 0 ≤ Bnorm) :
    dx / nx ≤ (epsM / D) * (L1 / (nx * σmin) + L2 / (nx * σmin) + t3 * κ) +
        C2 * (1 + (np + th1 + th2) / nx) * epsM ^ 2 ∧
      dx / nx ≤ (epsM / D) * (L1 / (nxh * σmin - nr) + L2 / (nxh * σmin - nr) + t3 * κ) +
        C2 * (1 + (np + th1 + th2) / (nxh - nr * σmin⁻¹)) * epsM ^ 2 := by
  have hlin_eq : ((epsM * Binv / D) * (L1 + L2 + t3 * Bnorm * nx)) / nx =
      (epsM / D) * (L1 / (nx * σmin) + L2 / (nx * σmin) + t3 * κ) := by
    rw [← hκ_eq, hσ_inv]; field_simp [hx_pos.ne', hσ_pos.ne', hD_pos.ne']
  have hsum : nb + auv * (nx + np) + nu * (th1 + th2) ≤
      (Bnorm + auv + nu) * (nx + np + th1 + th2) := by
    nlinarith [hb_le, hx_pos.le, hnp, hth1, hth2, hBnorm, hauv, hnu]
  have hrem_le : (Cb * (nb + auv * (nx + np) + nu * (th1 + th2)) * epsM ^ 2) / nx ≤
      C2 * (1 + (np + th1 + th2) / nx) * epsM ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum hCb) (sq_nonneg epsM)) hx_pos.le).trans_eq
      (by rw [hC2_eq]; field_simp [hx_pos.ne']; ring)
  have hbd : dx / nx ≤ (epsM / D) * (L1 / (nx * σmin) + L2 / (nx * σmin) + t3 * κ) +
      C2 * (1 + (np + th1 + th2) / nx) * epsM ^ 2 := by
    linarith only [(div_le_div_of_nonneg_right hbq hx_pos.le).trans_eq (add_div _ _ _),
      hlin_eq, hrem_le]
  have hσ_mul : nxh * σmin - nr = (nxh - nr * σmin⁻¹) * σmin := by field_simp [hσ_pos.ne']
  have hdp : 0 < nxh * σmin - nr := hσ_mul.symm ▸ mul_pos hpos hσ_pos
  have hdl : nxh * σmin - nr ≤ nx * σmin := hσ_mul.symm ▸ mul_le_mul_of_nonneg_right hlow hσ_pos.le
  refine ⟨hbd, hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (div_le_div_of_nonneg_left hL1 hdp hdl) (div_le_div_of_nonneg_left hL2 hdp hdl)) le_rfl)
    (div_nonneg heps0 hD_pos.le)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((div_le_mul_of_one_div_le (by positivity) hinv).trans_eq
      (one_div_mul_eq_div _ _))) hC2) (sq_nonneg epsM)))⟩

private lemma msm_cor44_of_le {c3 c4 c5 c6 p th1 th2 nx epsM κ remTerm : ℝ}
    (heps0 : 0 ≤ epsM) (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hth : 0 ≤ th1 + th2) (hnx : 0 ≤ nx)
    (h36 : c3 ≤ c6) (h46 : c4 ≤ c6) (h56 : c5 ≤ c6) :
    epsM * κ * (c3 + (c4 * p + c5 * (th1 + th2)) / nx) + remTerm ≤
      epsM * κ * c6 * (1 + (p + th1 + th2) / nx) + remTerm := by
  have hlin : c3 + (c4 * p + c5 * (th1 + th2)) / nx ≤ c6 * (1 + (p + th1 + th2) / nx) := by
    linarith only [h36, mul_le_mul_of_nonneg_right h46 (div_nonneg hp hnx),
      mul_le_mul_of_nonneg_right h56 (div_nonneg hth hnx),
      show (c4 * p + c5 * (th1 + th2)) / nx = c4 * (p / nx) + c5 * ((th1 + th2) / nx) by ring,
      show c6 * (1 + (p + th1 + th2) / nx) = c6 + c6 * (p / nx) + c6 * ((th1 + th2) / nx) by ring]
  linarith only [(mul_le_mul_of_nonneg_left hlin (mul_nonneg heps0 hκ)).trans_eq
    (mul_assoc (epsM * κ) c6 _).symm]

private lemma msm_bw_first_term_le {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b p_hat x_hat : EuclideanSpace ℝ (Fin n)} (hB_pos : 0 < ‖rankOnePerturbed A u v‖)
    (hx_pos : 0 < ‖x_hat‖) :
    ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖)) / (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖) ≤
      ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖) * (1 + ‖p_hat‖ / ‖x_hat‖) := by
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hB_pos hx_pos)
    (le_add_of_nonneg_right (norm_nonneg b))).trans_eq ?_
  field_simp [hB_pos.ne', hx_pos.ne']

private lemma gf_cond_of_rel {dx nx epsM κ c3 c4 c5 c6 D c_s n2 Auv Bnorm np th1 th2 C2 denom : ℝ}
    (hrel : dx / nx ≤ epsM * κ * (c3 + (c4 * np + c5 * (th1 + th2)) / nx) +
      C2 * (1 + (np + th1 + th2) / nx) * epsM ^ 2)
    (hB_pos : 0 < Bnorm) (hden_pos : 0 < denom) (hD_pos : 0 < D) (hinv : 1 / nx ≤ Bnorm / denom)
    (heps0 : 0 ≤ epsM) (hκ : 0 ≤ κ) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) (hC2 : 0 ≤ C2)
    (hnp : 0 ≤ np) (hth1 : 0 ≤ th1) (hth2 : 0 ≤ th2) (h36 : c3 ≤ c6) (h46 : c4 ≤ c6)
    (h56 : c5 ≤ c6) (hc6 : c6 = (1 + c_s + n2 * (Auv / Bnorm)) / D) :
    let S := np + th1 + th2
    dx / nx ≤ epsM * κ * ((1 + c_s) / D * (1 + Bnorm * S / denom) +
        (n2 / D) * (Auv / Bnorm + Auv * (S / denom))) +
      C2 * (1 + Bnorm * S / denom) * epsM ^ 2 := by
  dsimp only; set S := np + th1 + th2
  have hid : c6 * (1 + (Bnorm / denom) * S) = (1 + c_s) / D * (1 + Bnorm * S / denom) +
      (n2 / D) * (Auv / Bnorm + Auv * (S / denom)) := by
    rw [hc6]; field_simp [hB_pos.ne', hD_pos.ne', hden_pos.ne']
  have hlin : c3 + (Bnorm / denom) * (c4 * np + c5 * (th1 + th2)) ≤
      (1 + c_s) / D * (1 + Bnorm * S / denom) + (n2 / D) * (Auv / Bnorm + Auv * (S / denom)) := by
    linarith only [h36, hid, mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      h46 hnp) (mul_le_mul_of_nonneg_right h56 (add_nonneg hth1 hth2)))
      (div_nonneg hB_pos.le hden_pos.le), show c6 * (1 + (Bnorm / denom) * S) =
      c6 + (Bnorm / denom) * (c6 * np + c6 * (th1 + th2)) by dsimp only [S]; ring]
  exact (rel_quad_of_inv hrel heps0 hκ hc4 hc5 hC2 hnp hth1 hth2 hinv).trans (add_le_add
    (mul_le_mul_of_nonneg_left hlin (mul_nonneg heps0 hκ)) (le_of_eq (by rw [div_mul_eq_mul_div])))

private lemma gf_repaired_of_rel
    {dx nx epsM κ c3 c4 c5 t3 t4 D c_s n2 Auv unorm Bnorm np th1 th2 C2 denom : ℝ}
    (hrel : dx / nx ≤ epsM * κ * (c3 + (c4 * np + c5 * (th1 + th2)) / nx) +
      C2 * (1 + (np + th1 + th2) / nx) * epsM ^ 2)
    (hB_pos : 0 < Bnorm) (hden_pos : 0 < denom) (hD_pos : 0 < D) (hinv : 1 / nx ≤ Bnorm / denom)
    (heps0 : 0 ≤ epsM) (hκ : 0 ≤ κ) (hc_s : 0 ≤ c_s) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hC2 : 0 ≤ C2) (hnp : 0 ≤ np) (hth1 : 0 ≤ th1) (hth2 : 0 ≤ th2)
    (hc3_eq : c3 = (1 + c_s + t3) / D) (ht34 : t3 ≤ t4) (hc4_eq : c4 = t4 / D)
    (hc5_eq : c5 = (c_s * unorm / Bnorm) / D) (ht4_eq : t4 = n2 * (Auv / Bnorm)) :
    let S := np + th1 + th2
    dx / nx ≤ epsM * κ * ((1 + c_s) / D * (1 + Bnorm * S / denom) +
        (n2 / D) * (Auv / Bnorm + Auv * (S / denom)) + (c_s * unorm / D) * (S / denom)) +
      C2 * (1 + Bnorm * S / denom) * epsM ^ 2 := by
  dsimp only; set S := np + th1 + th2
  have hid : (1 + c_s + t4) / D + (Bnorm / denom) * (c4 * S + c5 * S) +
      (1 + c_s) / D * ((Bnorm / denom) * S) = (1 + c_s) / D * (1 + Bnorm * S / denom) +
      (n2 / D) * (Auv / Bnorm + Auv * (S / denom)) + (c_s * unorm / D) * (S / denom) := by
    rw [hc4_eq, hc5_eq, ht4_eq]; field_simp [hB_pos.ne', hD_pos.ne', hden_pos.ne']; ring
  have hlin : c3 + (Bnorm / denom) * (c4 * np + c5 * (th1 + th2)) ≤
      (1 + c_s) / D * (1 + Bnorm * S / denom) + (n2 / D) * (Auv / Bnorm + Auv * (S / denom)) +
      (c_s * unorm / D) * (S / denom) := by
    linarith only [hc3_eq ▸ div_le_div_of_nonneg_right (add_le_add le_rfl ht34) hD_pos.le, hid,
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by linarith : np ≤ S) hc4)
        (mul_le_mul_of_nonneg_left (by linarith : th1 + th2 ≤ S) hc5))
        (div_nonneg hB_pos.le hden_pos.le),
      show 0 ≤ (1 + c_s) / D * ((Bnorm / denom) * S) by positivity]
  exact (rel_quad_of_inv hrel heps0 hκ hc4 hc5 hC2 hnp hth1 hth2 hinv).trans (add_le_add
    (mul_le_mul_of_nonneg_left hlin (mul_nonneg heps0 hκ)) (le_of_eq (by rw [div_mul_eq_mul_div])))

end Helpers

/-! ### Relative MSM forward error (`eq:MSM-FerrBnd3`, Options 1–3) -/

section RelativeForwardError
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
  {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}

/-- Relative MSM forward error `(eq:MSM-FerrBnd3)` in exact non-asymptotic form. -/
theorem msm_rel_forward_error_exact (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * gammaConst 1 epsM) * ‖A‖ +
        (gammaConst 2 epsM + gammaConst (n + 1) epsM +
          gammaConst 2 epsM * gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)) < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * msmExactCB c_s epsM A u v)) *
      ((msmExactCb c_s epsM * ‖B‖ + msmExactCB c_s epsM A u v) +
        (msmExactCG c_s epsM A u v * ‖p_hat‖ +
          msmExactCgu c_s epsM u * (|θ_hat| + |θ1_hat|)) / ‖x‖) := by
  dsimp only; rw [msmExactCB_def, msmExactCb_def, msmExactCG_def, msmExactCgu_def]
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  refine (div_le_div_of_nonneg_right (msm_forward_error_exact_sharp hB hx hc_s heps0 heps1 hn_eps
    hβ hmsm hsmall).2 hxp.le).trans_eq ?_; field_simp [hxp.ne']; ring

/-- Relative MSM forward error `(eq:MSM-FerrBnd3)` with explicit $O(\varepsilon_M^2)$ remainder. -/
theorem msm_rel_forward_error_quad [NeZero n] (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * (msmConstC3 c_s epsM A u v +
        (msmConstC4 c_s epsM A u v * ‖p_hat‖ +
          msmConstC5 c_s epsM A u v * (|θ_hat| + |θ1_hat|)) / ‖x‖) +
      msmQuadC_2 n c_s epsM A u v * (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖x‖) * epsM ^ 2 := by
  dsimp only; have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  refine (div_le_div_of_nonneg_right (msm_forward_error_quad_bound2 hB hx hc_s heps0 heps_half
    hn_half hβ hmsm hsmall) hxp.le).trans_eq ?_; field_simp [hxp.ne']; ring

/-- Option 1 `(eq:MSM-computable-FerrBnd-0)` in exact form using `1 / ‖x‖ ≤ ‖B‖ / ‖b‖`. -/
theorem msm_rel_forward_error_b_exact (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * gammaConst 1 epsM) * ‖A‖ +
        (gammaConst 2 epsM + gammaConst (n + 1) epsM +
          gammaConst 2 epsM * gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)) < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * msmExactCB c_s epsM A u v)) *
      ((msmExactCb c_s epsM * ‖B‖ + msmExactCB c_s epsM A u v) +
        (‖B‖ / ‖b‖) * (msmExactCG c_s epsM A u v * ‖p_hat‖ +
          msmExactCgu c_s epsM u * (|θ_hat| + |θ1_hat|))) := by
  obtain ⟨hx_ne, hinv⟩ := inv_norm_le_div_b hx hb
  obtain ⟨_, hcG, hcgu⟩ := msm_exact_coeffs_nonneg A u v hc_s heps0 heps1 hn_eps
  exact rel_exact_of_inv (msm_rel_forward_error_exact hB hx hx_ne hc_s heps0 heps1 hn_eps hβ
    hmsm hsmall) (norm_nonneg _) (sub_pos.mpr (by rwa [msmExactCB_def])) hcG (norm_nonneg _) hcgu
    (by positivity) hinv

/-- Option 1 `(eq:MSM-computable-FerrBnd-0)` with explicit $O(\varepsilon_M^2)$ remainder. -/
theorem msm_rel_forward_error_b_quad [NeZero n] (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * (msmConstC3 c_s epsM A u v +
        (‖B‖ / ‖b‖) * (msmConstC4 c_s epsM A u v * ‖p_hat‖ +
          msmConstC5 c_s epsM A u v * (|θ_hat| + |θ1_hat|))) +
      msmQuadC_2 n c_s epsM A u v * (1 + (‖B‖ / ‖b‖) * (‖p_hat‖ + |θ_hat| + |θ1_hat|)) *
        epsM ^ 2 := by
  obtain ⟨hx_ne, hinv⟩ := inv_norm_le_div_b hx hb
  have hD := (msm_den_pos_of_small hc_s hsmall).le
  exact rel_quad_of_inv (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half hβ
    hmsm hsmall) heps0 (Matrix.l2CondNumber_nonneg _) (msmConstC4_nonneg hc_s hD)
    (msmConstC5_nonneg hc_s hD) (msmQuadC_2_nonneg hc_s A u v hsmall) (norm_nonneg _)
    (abs_nonneg _) (abs_nonneg _) hinv

/-- Option 2 `(eq:MSM-computable-FerrBnd)` in exact form via
`norm_inv_le_of_residual_lower_bound`. -/
theorem msm_rel_forward_error_residual_exact [NeZero n] (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * gammaConst 1 epsM) * ‖A‖ +
        (gammaConst 2 epsM + gammaConst (n + 1) epsM +
          gammaConst 2 epsM * gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)) < 1) :
    let B := rankOnePerturbed A u v; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat
    ‖x_hat - x‖ / ‖x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * msmExactCB c_s epsM A u v)) *
      ((msmExactCb c_s epsM * ‖B‖ + msmExactCB c_s epsM A u v) +
        (msmExactCG c_s epsM A u v * ‖p_hat‖ +
          msmExactCgu c_s epsM u * (|θ_hat| + |θ1_hat|)) / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) := by
  dsimp only; obtain ⟨hx_pos, hinv⟩ := (norm_inv_le_of_residual_lower_bound hB hx).2.2 hpos
  obtain ⟨_, hcG, hcgu⟩ := msm_exact_coeffs_nonneg A u v hc_s heps0 heps1 hn_eps
  exact (rel_exact_of_inv (msm_rel_forward_error_exact hB hx (norm_pos_iff.mp hx_pos)
    hc_s heps0 heps1 hn_eps hβ hmsm hsmall) (norm_nonneg _) (sub_pos.mpr (by rwa [msmExactCB_def]))
    hcG (norm_nonneg _) hcgu (by positivity) hinv).trans_eq (by rw [one_div_mul_eq_div])

/-- Option 2 `(eq:MSM-computable-FerrBnd)` with explicit $O(\varepsilon_M^2)$ remainder. -/
theorem msm_rel_forward_error_residual_quad [NeZero n] (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * (msmConstC3 c_s epsM A u v +
        (msmConstC4 c_s epsM A u v * ‖p_hat‖ +
          msmConstC5 c_s epsM A u v * (|θ_hat| + |θ1_hat|)) / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) +
      msmQuadC_2 n c_s epsM A u v *
        (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) * epsM ^ 2 := by
  dsimp only; obtain ⟨hx_pos, hinv⟩ := (norm_inv_le_of_residual_lower_bound hB hx).2.2 hpos
  have hD := (msm_den_pos_of_small hc_s hsmall).le
  exact (rel_quad_of_inv (msm_rel_forward_error_quad hB hx (norm_pos_iff.mp hx_pos) hc_s heps0
    heps_half hn_half hβ hmsm hsmall) heps0 (Matrix.l2CondNumber_nonneg _)
    (msmConstC4_nonneg hc_s hD) (msmConstC5_nonneg hc_s hD) (msmQuadC_2_nonneg hc_s A u v hsmall)
    (norm_nonneg _) (abs_nonneg _) (abs_nonneg _) hinv).trans_eq
    (by simp only [one_div_mul_eq_div])

/-- Option 3 `(msm-ferr-bnd-option10:eq)` exact form (`‖x‖ * σmin` and `‖x_hat‖ * σmin - ‖r‖`). -/
theorem msm_rel_forward_error_option10_exact [NeZero n] (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * gammaConst 1 epsM) * ‖A‖ +
        (gammaConst 2 epsM + gammaConst (n + 1) epsM +
          gammaConst 2 epsM * gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)) < 1) :
    let B := rankOnePerturbed A u v; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat; let cB := msmExactCB c_s epsM A u v
    ‖x_hat - x‖ / ‖x‖ ≤ (1 / (1 - ‖B⁻¹‖ * cB)) *
        ((msmExactCb c_s epsM * ‖b‖ + msmExactCG c_s epsM A u v * ‖p_hat‖ +
          msmExactCgu c_s epsM u * (|θ_hat| + |θ1_hat|)) / (‖x‖ * σmin) + ‖B⁻¹‖ * cB) ∧
      ‖x_hat - x‖ / ‖x‖ ≤ (1 / (1 - ‖B⁻¹‖ * cB)) *
        ((msmExactCb c_s epsM * ‖b‖ + msmExactCG c_s epsM A u v * ‖p_hat‖ +
          msmExactCgu c_s epsM u * (|θ_hat| + |θ1_hat|)) / (‖x_hat‖ * σmin - ‖r‖) +
          ‖B⁻¹‖ * cB) := by
  dsimp only; obtain ⟨hlow, _, hres⟩ := norm_inv_le_of_residual_lower_bound hB hx
  obtain ⟨hx_pos, _⟩ := hres hpos
  obtain ⟨hcb, hcG, hcgu⟩ := msm_exact_coeffs_nonneg A u v hc_s heps0 heps1 hn_eps
  have h1 := (msm_forward_error_exact_sharp hB hx hc_s heps0 heps1 hn_eps hβ hmsm hsmall).1
  rw [msmExactCB_def, msmExactCb_def, msmExactCG_def, msmExactCgu_def]
  simp only [msmExactCb_def, msmExactCG_def, msmExactCgu_def] at hcb hcG hcgu
  exact option10_exact_step h1 (Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB)
    (Matrix.singularValues_pred_pos_of_isUnit hB) hx_pos hpos hlow (sub_pos.mpr hsmall)
    (by positivity)

/-- Option 3 `(msm-ferr-bnd-option10:eq)` with explicit $O(\varepsilon_M^2)$ remainder (`‖x‖ * σmin`
and `‖x_hat‖ * σmin - ‖r‖`). -/
theorem msm_rel_forward_error_option10_quad [NeZero n] (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖x_hat‖ - ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin (rankOnePerturbed A u v)).singularValues (n - 1))⁻¹)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v; let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat; let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
    ‖x_hat - x‖ / ‖x‖ ≤ (epsM / D) *
        (((1 + c_s) * ‖b‖ + ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) * ‖p_hat‖) /
            (‖x‖ * σmin) + (c_s * ‖u‖ * (|θ_hat| + |θ1_hat|)) / (‖x‖ * σmin) +
          msmTildeC3 c_s A u v * B.l2CondNumber) +
        msmQuadC_2 n c_s epsM A u v * (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖x‖) * epsM ^ 2 ∧
      ‖x_hat - x‖ / ‖x‖ ≤ (epsM / D) *
        (((1 + c_s) * ‖b‖ + ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) * ‖p_hat‖) /
            (‖x_hat‖ * σmin - ‖r‖) + (c_s * ‖u‖ * (|θ_hat| + |θ1_hat|)) /
            (‖x_hat‖ * σmin - ‖r‖) + msmTildeC3 c_s A u v * B.l2CondNumber) +
        msmQuadC_2 n c_s epsM A u v *
          (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / (‖x_hat‖ - ‖r‖ * σmin⁻¹)) * epsM ^ 2 := by
  dsimp only; obtain ⟨hlow, _, hres⟩ := norm_inv_le_of_residual_lower_bound hB hx
  obtain ⟨hx_pos, hinv⟩ := hres hpos
  exact option10_quad_step
    (msm_forward_error_b_quad hB hx hc_s heps0 heps_half hn_half hβ hmsm hsmall)
    (hx ▸ l2_opNorm_toEuclideanLin_le _ _) (Matrix.l2CondNumber_def _).symm
    (Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB)
    (Matrix.singularValues_pred_pos_of_isUnit hB) (by rw [msmQuadC_2_def]; ring) hx_pos hpos
    hlow hinv (msm_den_pos_of_small hc_s hsmall) heps0 (msmQuadC_b_nonneg hc_s A u v hsmall)
    (msmQuadC_2_nonneg hc_s A u v hsmall) (by positivity) (by positivity) (norm_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (by positivity) (norm_nonneg _) (norm_nonneg _)

end RelativeForwardError

/-! ### Corollary 4.4 (`MSM-ferr-bnd-new:eq`) -/

section Corollary44

section
variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
  {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
  {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}

/-- **Corollary 4.4 (`MSM-ferr-bnd-new:eq`, conditional)**: assumes `c_5 ≤ c_6` and `x ≠ 0`. -/
theorem msm_corollary44_cond_quad (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (hc56 : msmTildeC5 c_s A u v ≤ 1 + c_s + msmTildeC4 c_s A u v) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * msmConstC6 c_s epsM A u v *
        (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖x‖) +
      msmQuadC_2 n c_s epsM A u v * (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖x‖) * epsM ^ 2 := by
  dsimp only; have hD := msm_den_pos_of_small hc_s hsmall
  exact (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half hβ hmsm hsmall).trans
    (msm_cor44_of_le heps0 (Matrix.l2CondNumber_nonneg _) (norm_nonneg p_hat) (by positivity)
      (norm_nonneg x) (msmConstC3_le_msmConstC6 hc_s hD.le) (msmConstC4_le_msmConstC6 hc_s hD.le)
      ((msmConstC5_le_msmConstC6_iff hD).mpr hc56))

/-- **Corollary 4.4 (`MSM-ferr-bnd-new:eq`, unconditional repaired)**: uses `msmConstC6Repaired`. -/
theorem msm_corollary44_repaired_quad (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * msmConstC6Repaired c_s epsM A u v *
        (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖x‖) +
      msmQuadC_2 n c_s epsM A u v * (1 + (‖p_hat‖ + |θ_hat| + |θ1_hat|) / ‖x‖) * epsM ^ 2 := by
  dsimp only; have hD := msm_den_pos_of_small hc_s hsmall
  exact (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half hβ hmsm hsmall).trans
    (msm_cor44_of_le heps0 (Matrix.l2CondNumber_nonneg _) (norm_nonneg p_hat) (by positivity)
      (norm_nonneg x) (msmConstC3_le_msmConstC6Repaired hc_s hD.le)
      (msmConstC4_le_msmConstC6Repaired hc_s hD.le)
      (msmConstC5_le_msmConstC6Repaired hc_s hD.le))

end

/-- **Corollary 4.4 (`MSM-ferr-bnd-new:eq`, `IsBigO` remainder)**: bounded `‖p_hat ε‖ + |θ_hat ε| +
|θ1_hat ε|` and `x ≠ 0`. -/
theorem msm_corollary44_repaired_isBigO {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b x : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hx_ne : x ≠ 0)
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ} (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≥] (0 : ℝ))
      (fun ε ↦ ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|)) :
    let B := rankOnePerturbed A u v
    ∃ rem : ℝ → ℝ, (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        ‖x_hat ε - x‖ / ‖x‖ ≤ ε * B.l2CondNumber * msmConstC6Repaired c_s ε A u v *
          (1 + (‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) / ‖x‖) + rem ε) ∧
      rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  dsimp only; obtain ⟨rem2, _, hev, hO2, _⟩ := msm_forward_error_isBigO hB hx hc_s hβ hmsm
  obtain ⟨M, hM⟩ := hbdd; have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let rem : ℝ → ℝ := fun ε ↦ rem2 ε * (1 + (‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) / ‖x‖)
  set p := msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber
  refine ⟨rem, ?_, ?_⟩
  · filter_upwards [eventually_Ico_nonneg (show (0 : ℝ) < 1 / (|p| + 1) by positivity), hev]
      with ε ⟨h0, hlt⟩ ⟨_, _, hb2, _⟩
    have hD' : 0 ≤ 1 - ε * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
      have hD : ε * p ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self p) h0,
          (lt_div_iff₀ (by positivity)).mp hlt]
      simpa [p, mul_assoc] using sub_nonneg.mpr hD
    exact ((div_le_div_of_nonneg_right hb2 hxp.le).trans_eq
      (by dsimp only [rem]; field_simp [hxp.ne']; ring)).trans (msm_cor44_of_le h0
      (Matrix.l2CondNumber_nonneg _) (norm_nonneg _) (by positivity) hxp.le
      (msmConstC3_le_msmConstC6Repaired hc_s hD') (msmConstC4_le_msmConstC6Repaired hc_s hD')
      (msmConstC5_le_msmConstC6Repaired hc_s hD'))
  · have hfac : (fun ε ↦ 1 + (‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) / ‖x‖) =O[𝓝[≥] (0 : ℝ)]
        (fun _ ↦ (1 : ℝ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1 + max M 0 / ‖x‖, ?_⟩
      filter_upwards [hM] with ε hMε
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        ((hMε : _ ≤ M).trans (le_max_left M 0)) hxp.le)
    simpa [rem] using hO2.mul hfac

end Corollary44

/-! ### Section 4.3 MSM backward and forward stability growth factors -/

section GrowthFactors

section
variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
  {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
  {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}

/-- Section 4.3 MSM backward-stability bound (`MSMbackStabCriterion:eq`, `MSM.tex` L1947–1951). -/
theorem msm_backward_growthFactor_bound (hB : IsUnit (rankOnePerturbed A u v))
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) (hx_ne : x_hat ≠ 0) :
    let B := rankOnePerturbed A u v
    let C_res := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296
    let Q := (‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖) + ‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)
    B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤
      epsM * (2 * (n : ℝ) + 4 + 2 * c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) * (1 + ‖p_hat‖ / ‖x_hat‖)) +
        epsM * (1 + c_s) * msmBackwardGrowthFactor A u v b x_hat θ_hat θ1_hat +
        (C_res * Q * epsM ^ 2) / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  dsimp only; rw [msmBackwardGrowthFactor_def]
  have hle := msm_bw_first_term_le (u := u) (v := v) (b := b) (p_hat := p_hat)
    (l2_opNorm_pos_of_isUnit hB) (norm_pos_iff.mpr hx_ne)
  exact (msm_residual_and_backward_error_quad hc_s heps0 heps_half hn_half hβ hmsm).2.trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity)) le_rfl) le_rfl)

/-- First MSM forward growth-factor bound `(MSMforStabCriterion1:eq)` under `c_5 ≤ c_6`. -/
theorem msm_forward_growthFactor1_quad (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (hc56 : msmTildeC5 c_s A u v ≤ 1 + c_s + msmTildeC4 c_s A u v) :
    let B := rankOnePerturbed A u v; let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
    let S := ‖p_hat‖ + |θ_hat| + |θ1_hat|
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * ((1 + c_s) / D * (1 + (‖B‖ / ‖b‖) * S) +
          ((2 * (n : ℝ) + 2 * c_s + 4) / D) *
            ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + msmForwardGrowthFactor1 A u v b p_hat θ_hat θ1_hat)) +
      msmQuadC_2 n c_s epsM A u v * (1 + (‖B‖ / ‖b‖) * S) * epsM ^ 2 := by
  dsimp only; obtain ⟨hx_ne, hinv⟩ := inv_norm_le_div_b hx hb
  have hD := msm_den_pos_of_small hc_s hsmall; rw [msmForwardGrowthFactor1_def]
  exact (gf_cond_of_rel (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half hβ
    hmsm hsmall) (l2_opNorm_pos_of_isUnit hB) (norm_pos_iff.mpr hb) hD hinv heps0
    (Matrix.l2CondNumber_nonneg _) (msmConstC4_nonneg hc_s hD.le) (msmConstC5_nonneg hc_s hD.le)
    (msmQuadC_2_nonneg hc_s A u v hsmall) (norm_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (msmConstC3_le_msmConstC6 hc_s hD.le) (msmConstC4_le_msmConstC6 hc_s hD.le)
    ((msmConstC5_le_msmConstC6_iff hD).mpr hc56)
    (by rw [msmConstC6_def, msmTildeC4_def])).trans_eq (by ring)

/-- Unconditional first MSM forward growth-factor bound `(MSMforStabCriterion1:eq)`. -/
theorem msm_forward_growthFactor1_repaired_quad (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) (hb : b ≠ 0) (hc_s : 0 ≤ c_s)
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v; let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
    let S := ‖p_hat‖ + |θ_hat| + |θ1_hat|
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber * ((1 + c_s) / D * (1 + (‖B‖ / ‖b‖) * S) +
          ((2 * (n : ℝ) + 2 * c_s + 4) / D) *
            ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + msmForwardGrowthFactor1 A u v b p_hat θ_hat θ1_hat) +
          (c_s * ‖u‖ / D) * (S / ‖b‖)) +
      msmQuadC_2 n c_s epsM A u v * (1 + (‖B‖ / ‖b‖) * S) * epsM ^ 2 := by
  dsimp only; obtain ⟨hx_ne, hinv⟩ := inv_norm_le_div_b hx hb
  have hD := msm_den_pos_of_small hc_s hsmall; rw [msmForwardGrowthFactor1_def]
  exact (gf_repaired_of_rel (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half
    hβ hmsm hsmall) (l2_opNorm_pos_of_isUnit hB) (norm_pos_iff.mpr hb) hD hinv heps0
    (Matrix.l2CondNumber_nonneg _) hc_s (msmConstC4_nonneg hc_s hD.le)
    (msmConstC5_nonneg hc_s hD.le) (msmQuadC_2_nonneg hc_s A u v hsmall) (norm_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (msmConstC3_def _ _ _ _ _) (msmTildeC3_le_msmTildeC4 hc_s A u v)
    (msmConstC4_def _ _ _ _ _) (by rw [msmConstC5_def, msmTildeC5_def])
    (msmTildeC4_def _ _ _ _)).trans_eq (by ring)

/-- Second MSM forward growth-factor bound `(MSMforStabCriterion:eq)` under `c_5 ≤ c_6`. -/
theorem msm_forward_growthFactor_quad (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖rankOnePerturbed A u v‖ * ‖x_hat‖ -
      ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ * (rankOnePerturbed A u v).l2CondNumber)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (hc56 : msmTildeC5 c_s A u v ≤ 1 + c_s + msmTildeC4 c_s A u v) :
    let B := rankOnePerturbed A u v; let r := B.linearResidual b x_hat
    let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
    let S := ‖p_hat‖ + |θ_hat| + |θ1_hat|
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber *
        ((1 + c_s) / D * (1 + ‖B‖ * S / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber)) +
          ((2 * (n : ℝ) + 2 * c_s + 4) / D) *
            ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + msmForwardGrowthFactor A u v b x_hat p_hat θ_hat θ1_hat)) +
      msmQuadC_2 n c_s epsM A u v *
        (1 + ‖B‖ * S / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber)) * epsM ^ 2 := by
  dsimp only; obtain ⟨hx_ne, hinv⟩ := inv_norm_le_div_res hB hx hpos
  have hD := msm_den_pos_of_small hc_s hsmall; rw [msmForwardGrowthFactor_def]
  exact gf_cond_of_rel (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half hβ
    hmsm hsmall) (l2_opNorm_pos_of_isUnit hB) hpos hD hinv heps0
    (Matrix.l2CondNumber_nonneg _) (msmConstC4_nonneg hc_s hD.le) (msmConstC5_nonneg hc_s hD.le)
    (msmQuadC_2_nonneg hc_s A u v hsmall) (norm_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (msmConstC3_le_msmConstC6 hc_s hD.le) (msmConstC4_le_msmConstC6 hc_s hD.le)
    ((msmConstC5_le_msmConstC6_iff hD).mpr hc56) (by rw [msmConstC6_def, msmTildeC4_def])

/-- Unconditional second MSM forward growth-factor bound `(MSMforStabCriterion:eq)`. -/
theorem msm_forward_growthFactor_repaired_quad (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hpos : 0 < ‖rankOnePerturbed A u v‖ * ‖x_hat‖ -
      ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ * (rankOnePerturbed A u v).l2CondNumber)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v; let r := B.linearResidual b x_hat
    let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
    let S := ‖p_hat‖ + |θ_hat| + |θ1_hat|
    ‖x_hat - x‖ / ‖x‖ ≤ epsM * B.l2CondNumber *
        ((1 + c_s) / D * (1 + ‖B‖ * S / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber)) +
          ((2 * (n : ℝ) + 2 * c_s + 4) / D) *
            ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ + msmForwardGrowthFactor A u v b x_hat p_hat θ_hat θ1_hat) +
          (c_s * ‖u‖ / D) * (S / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber))) +
      msmQuadC_2 n c_s epsM A u v *
        (1 + ‖B‖ * S / (‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber)) * epsM ^ 2 := by
  dsimp only; obtain ⟨hx_ne, hinv⟩ := inv_norm_le_div_res hB hx hpos
  have hD := msm_den_pos_of_small hc_s hsmall; rw [msmForwardGrowthFactor_def]
  exact gf_repaired_of_rel (msm_rel_forward_error_quad hB hx hx_ne hc_s heps0 heps_half hn_half
    hβ hmsm hsmall) (l2_opNorm_pos_of_isUnit hB) hpos hD hinv heps0
    (Matrix.l2CondNumber_nonneg _) hc_s (msmConstC4_nonneg hc_s hD.le)
    (msmConstC5_nonneg hc_s hD.le) (msmQuadC_2_nonneg hc_s A u v hsmall) (norm_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (msmConstC3_def _ _ _ _ _) (msmTildeC3_le_msmTildeC4 hc_s A u v)
    (msmConstC4_def _ _ _ _ _) (by rw [msmConstC5_def, msmTildeC5_def]) (msmTildeC4_def _ _ _ _)

end

/-- Section 4.3 MSM backward-stability `IsBigO` criterion (`MSMbackStabCriterion:eq`, `MSM.tex`
L1947–1951): `‖p_hat ε‖ / ‖x_hat ε‖ ≤ P` and `msmBackwardGrowthFactor ≤ Γ` near `0⁺`. -/
theorem msm_backward_growthFactor_isBigO {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ} (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε)
    (hx_ne : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), x_hat ε ≠ 0)
    {P Γ : ℝ} (hP : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ‖p_hat ε‖ / ‖x_hat ε‖ ≤ P)
    (hΓ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ),
      msmBackwardGrowthFactor A u v b (x_hat ε) (θ_hat ε) (θ1_hat ε) ≤ Γ) :
    let B := rankOnePerturbed A u v
    ∃ rem : ℝ → ℝ, (∀ᶠ ε in 𝓝[≥] (0 : ℝ), B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ ≤
        ε * ((2 * (n : ℝ) + 4 + 2 * c_s) * (((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) * (1 + P)) +
          (1 + c_s) * Γ) + rem ε) ∧
      rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  dsimp only; set B := rankOnePerturbed A u v
  set C_res : ℝ := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296
  set K : ℝ := ((‖A‖ + ‖u‖ * ‖v‖) / ‖B‖) * (1 + P) + Γ
  refine ⟨fun ε ↦ C_res * K * ε ^ 2, ?_,
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left (C_res * K)⟩
  filter_upwards [eventually_Ico_nonneg
    (show (0 : ℝ) < 1 / (2 * ((n + 3 : ℕ) : ℝ) + 2) by positivity),
    hβ, hmsm, hx_ne, hP, hΓ] with ε ⟨h0, hlt⟩ hβε hmsme hxe hPε hΓε
  have hmul := ((lt_div_iff₀ (by positivity)).mp hlt).le
  have hbd := msm_backward_growthFactor_bound hB hc_s h0
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (n + 3)]) (by nlinarith) hβε hmsme hxe
  have hcoef : 0 ≤ (‖A‖ + ‖u‖ * ‖v‖) / ‖B‖ := by positivity
  have h1 := (msm_bw_first_term_le (u := u) (v := v) (b := b) (p_hat := p_hat ε)
    (l2_opNorm_pos_of_isUnit hB) (norm_pos_iff.mpr hxe)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hPε) hcoef)
  set Q := (‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖) + ‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)
  have hQ_div : Q / (‖B‖ * ‖x_hat ε‖ + ‖b‖) ≤ K := (add_le_add h1 hΓε).trans_eq'
    (by dsimp only [Q]; rw [msmBackwardGrowthFactor_def]; ring)
  have hrem : C_res * Q * ε ^ 2 / (‖B‖ * ‖x_hat ε‖ + ‖b‖) ≤ C_res * K * ε ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_div (by positivity : 0 ≤ C_res))
      (sq_nonneg ε)).trans_eq' (by ring)
  have hl1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hPε) hcoef)
    (by positivity : 0 ≤ ε * (2 * (n : ℝ) + 4 + 2 * c_s))
  exact hbd.trans ((add_le_add (add_le_add hl1 (mul_le_mul_of_nonneg_left hΓε
    (by positivity : 0 ≤ ε * (1 + c_s)))) hrem).trans_eq (by ring))

end GrowthFactors

end Papers.arxiv_2609_12266
