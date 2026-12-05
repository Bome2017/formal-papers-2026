module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03407.TransportModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maximum Ground Speed Bounds, Orthogonal Projection, and Smoothness

Formalization of the uniform upper/lower bounds on `maxGroundSpeed` and its reciprocal, joint
continuity, orthogonal projection derivation of `maxGroundSpeed` and `optPropulsion`, the
all-heading positivity equivalence `‖vc‖ < sMax`, regularity and derivatives in the heading
angle and ocean current, the trajectory equivalence bridge between `IsControlDirectionTrajOn` and
`IsUUVTransportOn`, and non-vacuity/sharpness witnesses from Section 2 (`\label{sec:2}`, Section
2.4 `\label{subsec:max}`) of Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- **Speed bounds & continuity**: `polarTanVec_inner_sq_le_of_norm_le`, `maxGroundSpeed_bounds`,
  `maxGroundSpeed_pos_of_norm_lt`, `inv_maxGroundSpeed_bounds`, `continuous_maxGroundSpeed`.
- **Orthogonal projection & positivity**: `optPropulsion_add_current`,
  `norm_optPropulsion_eq_of_norm_le`, `norm_optPropulsion_eq`,
  `groundSpeed_le_maxGroundSpeed_of_norm_le`, `eq_maxGroundSpeed_iff_eq_optPropulsion`,
  `forall_Ico_maxGroundSpeed_pos_iff`, `forall_maxGroundSpeed_pos_iff`.
- **Smoothness, derivatives & trajectory bridge**: `continuous_maxGroundSpeed_theta`,
  `contDiffAt_maxGroundSpeed_theta`, `contDiff_maxGroundSpeed_theta`,
  `hasDerivAt_maxGroundSpeed_theta`, `hasFDerivAt_maxGroundSpeed_vc`,
  `hasDerivAt_maxGroundSpeed_vc`, `isUUVTransportOn_optPropulsion_of_isControlDirectionTrajOn`,
  `isControlDirectionTrajOn_iff_isUUVTransportOn_optPropulsion`.
- **Witnesses**: `witness_ensembleTransport_and_controlTraj`,
  `witness_not_forall_maxGroundSpeed_pos`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`, Section 2.4 `\label{subsec:max}`,
`\eqref{eqn:speed}`–`\eqref{eq:ODE_ic_rewritten}`).

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open scoped InnerProductSpace

namespace Papers.arxiv_2607_03407

/-! ### 1. Speed bounds and joint continuity -/

section MaxGroundSpeedBounds

/-- When `‖vc‖ ≤ sMax`, the squared cross-track current component obeys
`⟪vc, polarTanVec θ⟫_ℝ ^ 2 ≤ sMax ^ 2`. -/
theorem polarTanVec_inner_sq_le_of_norm_le (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hvc : ‖vc‖ ≤ sMax) :
    ⟪vc, polarTanVec θ⟫_ℝ ^ 2 ≤ sMax ^ 2 := by
  have h1 : ⟪vc, polarTanVec θ⟫_ℝ ^ 2 ≤ ‖vc‖ ^ 2 := by
    linarith [sq_nonneg ⟪vc, polarUnitVec θ⟫_ℝ, inner_polarUnitVec_sq_add_polarTanVec_sq vc θ]
  exact h1.trans (sq_le_sq' (by linarith [norm_nonneg vc]) hvc)

private lemma maxGroundSpeed_bounds_of_norm_le (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hvc : ‖vc‖ ≤ sMax) :
    sMax - ‖vc‖ ≤ maxGroundSpeed θ vc sMax ∧ maxGroundSpeed θ vc sMax ≤ sMax + ‖vc‖ := by
  have hs0 : 0 ≤ sMax := (norm_nonneg vc).trans hvc
  have ha_abs : |⟪vc, polarUnitVec θ⟫_ℝ| ≤ ‖vc‖ := by
    simpa [norm_polarUnitVec, mul_one] using abs_real_inner_le_norm vc (polarUnitVec θ)
  have ha_le : ⟪vc, polarUnitVec θ⟫_ℝ ≤ ‖vc‖ := (le_abs_self _).trans ha_abs
  have ha_ge : -‖vc‖ ≤ ⟪vc, polarUnitVec θ⟫_ℝ := neg_le_of_abs_le ha_abs
  have hrad_le : Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) ≤ sMax := by
    calc
      Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) ≤ Real.sqrt (sMax ^ 2) :=
        Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = sMax := Real.sqrt_sq hs0
  constructor
  · rw [maxGroundSpeed_apply]
    by_cases hsign : sMax - ‖vc‖ - ⟪vc, polarUnitVec θ⟫_ℝ ≤ 0
    · linarith [Real.sqrt_nonneg (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)]
    · push Not at hsign
      have hsq :
          (sMax - ‖vc‖ - ⟪vc, polarUnitVec θ⟫_ℝ) ^ 2 ≤ sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2 := by
        have hparseval := inner_polarUnitVec_sq_add_polarTanVec_sq vc θ
        have hprod : 0 ≤ 2 * (sMax - ‖vc‖) * (‖vc‖ + ⟪vc, polarUnitVec θ⟫_ℝ) := by nlinarith
        linarith [show sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2 -
            (sMax - ‖vc‖ - ⟪vc, polarUnitVec θ⟫_ℝ) ^ 2 =
            2 * (sMax - ‖vc‖) * (‖vc‖ + ⟪vc, polarUnitVec θ⟫_ℝ) by
          linear_combination -hparseval]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hsign.le] at hsqrt
      linarith
  · rw [maxGroundSpeed_apply]
    linarith

/-- Uniform speed bounds `sMax - ‖vc‖ ≤ maxGroundSpeed θ vc sMax ≤ sMax + ‖vc‖` whenever
`‖vc‖ < sMax`. -/
theorem maxGroundSpeed_bounds (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hvc : ‖vc‖ < sMax) :
    sMax - ‖vc‖ ≤ maxGroundSpeed θ vc sMax ∧ maxGroundSpeed θ vc sMax ≤ sMax + ‖vc‖ :=
  maxGroundSpeed_bounds_of_norm_le θ hvc.le

/-- Positivity of `Papers.arxiv_2607_03407.maxGroundSpeed` in every direction whenever
`‖vc‖ < sMax`. -/
theorem maxGroundSpeed_pos_of_norm_lt (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hvc : ‖vc‖ < sMax) :
    0 < maxGroundSpeed θ vc sMax := by
  linarith [(maxGroundSpeed_bounds θ hvc).1]

/-- Uniform bounds on the reciprocal ground speed `(maxGroundSpeed θ v sMax)⁻¹` when
`‖v‖ ≤ r < sMax`. -/
theorem inv_maxGroundSpeed_bounds {θ sMax r : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hr : r < sMax) (hv : ‖v‖ ≤ r) :
    0 < sMax - r ∧ 0 < sMax + r ∧ (sMax + r)⁻¹ ≤ (maxGroundSpeed θ v sMax)⁻¹ ∧
      (maxGroundSpeed θ v sMax)⁻¹ ≤ (sMax - r)⁻¹ := by
  have hr0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hsr_pos : 0 < sMax - r := sub_pos.mpr hr
  have hadd_pos : 0 < sMax + r := by linarith
  obtain ⟨h1, h2⟩ := maxGroundSpeed_bounds θ (hv.trans_lt hr)
  have hspd_pos : 0 < maxGroundSpeed θ v sMax := by linarith
  exact ⟨hsr_pos, hadd_pos,
    (inv_le_inv₀ hadd_pos hspd_pos).mpr (by linarith),
    (inv_le_inv₀ hspd_pos hsr_pos).mpr (by linarith)⟩

/-- Joint continuity of `(θ, vc) ↦ maxGroundSpeed θ vc sMax` on `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
@[continuity, fun_prop]
theorem continuous_maxGroundSpeed (sMax : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ maxGroundSpeed p.1 p.2 sMax) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ maxGroundSpeed p.1 p.2 sMax) =
      fun p ↦ ⟪p.2, polarUnitVec p.1⟫_ℝ + Real.sqrt (sMax ^ 2 - ⟪p.2, polarTanVec p.1⟫_ℝ ^ 2) :=
    funext fun p ↦ maxGroundSpeed_apply p.1 p.2 sMax
  rw [hfun]
  exact (continuous_snd.inner (continuous_polarUnitVec.comp continuous_fst)).add
    (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_snd.inner (continuous_polarTanVec.comp continuous_fst)).pow 2)))

end MaxGroundSpeedBounds

/-! ### 2. Orthogonal projection derivation, positivity equivalence, and smoothness -/

section ProjectionAndCalculus

/-- Adding `Papers.arxiv_2607_03407.optPropulsion θ vc sMax` to the ocean current `vc`
produces the ground velocity `maxGroundSpeed θ vc sMax • polarUnitVec θ`. -/
theorem optPropulsion_add_current (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    optPropulsion θ vc sMax + vc = maxGroundSpeed θ vc sMax • polarUnitVec θ := by
  conv_lhs => rhs; rw [vec_eq_inner_polarUnitVec_add_polarTanVec vc θ]
  simp only [optPropulsion_apply, maxGroundSpeed_apply, add_smul]
  abel

/-- Whenever `‖vc‖ ≤ sMax`, `Papers.arxiv_2607_03407.optPropulsion θ vc sMax` has Euclidean
norm `sMax`. -/
theorem norm_optPropulsion_eq_of_norm_le (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hvc : ‖vc‖ ≤ sMax) :
    ‖optPropulsion θ vc sMax‖ = sMax := by
  have hs0 : 0 ≤ sMax := (norm_nonneg vc).trans hvc
  have hperp : ⟪vc, polarTanVec θ⟫_ℝ ^ 2 ≤ sMax ^ 2 := polarTanVec_inner_sq_le_of_norm_le θ hvc
  have hsq : ‖optPropulsion θ vc sMax‖ ^ 2 = sMax ^ 2 := by
    rw [optPropulsion_apply, sub_eq_add_neg, ← neg_smul, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_polarUnitVec_polarTanVec, inner_polarTanVec_polarUnitVec,
      real_inner_self_eq_norm_sq, norm_polarUnitVec, norm_polarTanVec, one_pow, mul_one, mul_zero,
      add_zero, zero_add]
    rw [← sq, ← sq, Real.sq_sqrt (sub_nonneg.mpr hperp)]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) hs0, hsq]

/-- Whenever `‖vc‖ < sMax`, `Papers.arxiv_2607_03407.optPropulsion θ vc sMax` attains the
maximum propulsion speed `sMax`. -/
theorem norm_optPropulsion_eq (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hvc : ‖vc‖ < sMax) :
    ‖optPropulsion θ vc sMax‖ = sMax :=
  norm_optPropulsion_eq_of_norm_le θ hvc.le

/-- Orthogonal projection derivation of `Papers.arxiv_2607_03407.maxGroundSpeed`: if a
propulsion vector `vw` satisfies `‖vw‖ ≤ sMax` and `vw + vc = s • polarUnitVec θ`, then
`s ≤ maxGroundSpeed θ vc sMax`. -/
theorem groundSpeed_le_maxGroundSpeed_of_norm_le {θ sMax s : ℝ}
    {vw vc : EuclideanSpace ℝ (Fin 2)}
    (hvw : ‖vw‖ ≤ sMax) (hvel : vw + vc = s • polarUnitVec θ) :
    s ≤ maxGroundSpeed θ vc sMax := by
  have hproj_unit : ⟪vw, polarUnitVec θ⟫_ℝ + ⟪vc, polarUnitVec θ⟫_ℝ = s := by
    have h := congrArg (fun x ↦ ⟪x, polarUnitVec θ⟫_ℝ) hvel
    simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_polarUnitVec] using h
  have hproj_perp : ⟪vw, polarTanVec θ⟫_ℝ + ⟪vc, polarTanVec θ⟫_ℝ = 0 := by
    have h := congrArg (fun x ↦ ⟪x, polarTanVec θ⟫_ℝ) hvel
    simpa [inner_add_left, inner_smul_left, inner_polarUnitVec_polarTanVec] using h
  have hvw_sq : ‖vw‖ ^ 2 ≤ sMax ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg vw]) hvw
  have hunit_sq : ⟪vw, polarUnitVec θ⟫_ℝ ^ 2 ≤ sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2 := by
    have hparseval := inner_polarUnitVec_sq_add_polarTanVec_sq vw θ
    have hperp_sq : ⟪vw, polarTanVec θ⟫_ℝ ^ 2 = ⟪vc, polarTanVec θ⟫_ℝ ^ 2 := by
      rw [show ⟪vw, polarTanVec θ⟫_ℝ = -⟪vc, polarTanVec θ⟫_ℝ by linarith]
      ring
    linarith
  have hsqrt : ⟪vw, polarUnitVec θ⟫_ℝ ≤ Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) := by
    calc
      ⟪vw, polarUnitVec θ⟫_ℝ ≤ |⟪vw, polarUnitVec θ⟫_ℝ| := le_abs_self _
      _ = Real.sqrt (⟪vw, polarUnitVec θ⟫_ℝ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) := Real.sqrt_le_sqrt hunit_sq
  rw [maxGroundSpeed_apply]
  linarith

/-- Equality characterization for the orthogonal projection bound: when
`vw + vc = s • polarUnitVec θ`, `s` attains `maxGroundSpeed θ vc sMax` if and only if `vw` equals
`optPropulsion θ vc sMax`. -/
theorem eq_maxGroundSpeed_iff_eq_optPropulsion {θ sMax s : ℝ}
    {vw vc : EuclideanSpace ℝ (Fin 2)} (hvel : vw + vc = s • polarUnitVec θ) :
    s = maxGroundSpeed θ vc sMax ↔ vw = optPropulsion θ vc sMax := by
  constructor
  · intro hs
    subst hs
    have hproj_unit :
        ⟪vw, polarUnitVec θ⟫_ℝ = Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) := by
      have h := congrArg (fun x ↦ ⟪x, polarUnitVec θ⟫_ℝ) hvel
      simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        norm_polarUnitVec, one_pow, mul_one, maxGroundSpeed_apply] at h
      linarith
    have hproj_perp : ⟪vw, polarTanVec θ⟫_ℝ = -⟪vc, polarTanVec θ⟫_ℝ := by
      have h := congrArg (fun x ↦ ⟪x, polarTanVec θ⟫_ℝ) hvel
      simp only [inner_add_left, inner_smul_left, conj_trivial, inner_polarUnitVec_polarTanVec,
        mul_zero] at h
      linarith
    rw [vec_eq_inner_polarUnitVec_add_polarTanVec vw θ, hproj_unit, hproj_perp, optPropulsion_apply,
      neg_smul, ← sub_eq_add_neg]
  · intro hvw
    rw [hvw, optPropulsion_add_current] at hvel
    have h := congrArg (fun x ↦ ⟪x, polarUnitVec θ⟫_ℝ) hvel
    simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_polarUnitVec,
      one_pow, mul_one] at h
    exact h.symm

/-- For `0 < sMax`, `0 < maxGroundSpeed θ vc sMax` holds for all `θ ∈ Set.Ico 0 (2 * Real.pi)`
if and only if `‖vc‖ < sMax`. -/
theorem forall_Ico_maxGroundSpeed_pos_iff {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hs : 0 < sMax) :
    (∀ θ ∈ Set.Ico 0 (2 * Real.pi), 0 < maxGroundSpeed θ vc sMax) ↔ ‖vc‖ < sMax := by
  constructor
  · intro hpos
    by_cases hvc0 : vc = 0
    · simpa [hvc0] using hs
    · have hnorm_pos : 0 < ‖vc‖ := norm_pos_iff.mpr hvc0
      let u : EuclideanSpace ℝ (Fin 2) := -(‖vc‖⁻¹ • vc)
      have hu : ‖u‖ = 1 := by
        simp [u, norm_neg, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_polarUnitVec_eq_of_norm_eq_one hu
      have hvc_eq : vc = -‖vc‖ • polarUnitVec θ := by
        rw [hθ_eq]
        simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      have hunit : ⟪vc, polarUnitVec θ⟫_ℝ = -‖vc‖ := by
        conv_lhs => rw [hvc_eq]
        rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_polarUnitVec]
        ring
      have hperp : ⟪vc, polarTanVec θ⟫_ℝ = 0 := by
        rw [hvc_eq, inner_smul_left, conj_trivial, inner_polarUnitVec_polarTanVec, mul_zero]
      have hspeed : maxGroundSpeed θ vc sMax = sMax - ‖vc‖ := by
        rw [maxGroundSpeed_apply, hunit, hperp]
        simp [Real.sqrt_sq hs.le]
        ring
      have hθ_pos := hpos θ hθ_mem
      linarith
  · exact fun hvc θ _ ↦ maxGroundSpeed_pos_of_norm_lt θ hvc

/-- For `0 < sMax`, `0 < maxGroundSpeed θ vc sMax` holds for all `θ : ℝ` if and only if
`‖vc‖ < sMax`. -/
theorem forall_maxGroundSpeed_pos_iff {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hs : 0 < sMax) :
    (∀ θ : ℝ, 0 < maxGroundSpeed θ vc sMax) ↔ ‖vc‖ < sMax :=
  ⟨fun hpos ↦ (forall_Ico_maxGroundSpeed_pos_iff hs).mp fun θ _ ↦ hpos θ,
    fun hvc θ ↦ maxGroundSpeed_pos_of_norm_lt θ hvc⟩

/-- Continuity of `θ ↦ maxGroundSpeed θ vc sMax` for arbitrary `vc` and `sMax`. -/
@[continuity, fun_prop]
theorem continuous_maxGroundSpeed_theta (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    Continuous (fun θ ↦ maxGroundSpeed θ vc sMax) :=
  (continuous_maxGroundSpeed sMax).comp (continuous_id.prodMk continuous_const)

/-- Local `C^n` smoothness of `φ ↦ maxGroundSpeed φ vc sMax` at any angle `θ` satisfying
`⟪vc, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2`. -/
theorem contDiffAt_maxGroundSpeed_theta {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (θ : ℝ)
    {n : WithTop ℕ∞} (h : ⟪vc, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2) :
    ContDiffAt ℝ n (fun φ ↦ maxGroundSpeed φ vc sMax) θ := by
  have h1 : ContDiffAt ℝ n (fun φ ↦ ⟪vc, polarUnitVec φ⟫_ℝ) θ :=
    contDiffAt_const.inner ℝ contDiff_polarUnitVec.contDiffAt
  have hrad : ContDiffAt ℝ n (fun φ ↦ sMax ^ 2 - ⟪vc, polarTanVec φ⟫_ℝ ^ 2) θ :=
    contDiffAt_const.sub ((contDiffAt_const.inner ℝ contDiff_polarTanVec.contDiffAt).pow 2)
  have hne : sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2 ≠ 0 := (sub_pos.mpr h).ne'
  simpa only [maxGroundSpeed_apply] using h1.add (hrad.sqrt hne)

/-- Global `C^n` smoothness of `θ ↦ maxGroundSpeed θ vc sMax` whenever `‖vc‖ < sMax`. -/
@[fun_prop]
theorem contDiff_maxGroundSpeed_theta {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {n : WithTop ℕ∞} (hvc : ‖vc‖ < sMax) :
    ContDiff ℝ n (fun θ ↦ maxGroundSpeed θ vc sMax) :=
  contDiff_iff_contDiffAt.mpr fun θ ↦
    contDiffAt_maxGroundSpeed_theta θ
      (lt_of_le_of_lt
        (by
          linarith [sq_nonneg ⟪vc, polarUnitVec θ⟫_ℝ,
            inner_polarUnitVec_sq_add_polarTanVec_sq vc θ])
        (sq_lt_sq' (by linarith [norm_nonneg vc]) hvc))

/-- Derivative of `φ ↦ maxGroundSpeed φ vc sMax` at any angle `θ` with
`⟪vc, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2`. -/
theorem hasDerivAt_maxGroundSpeed_theta {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (θ : ℝ)
    (h : ⟪vc, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2) :
    HasDerivAt (fun φ ↦ maxGroundSpeed φ vc sMax)
      (⟪vc, polarTanVec θ⟫_ℝ * maxGroundSpeed θ vc sMax /
        Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)) θ := by
  have h1 : HasDerivAt (fun φ ↦ ⟪vc, polarUnitVec φ⟫_ℝ) ⟪vc, polarTanVec θ⟫_ℝ θ := by
    simpa using (hasDerivAt_const θ vc).inner ℝ (hasDerivAt_polarUnitVec θ)
  have hperp : HasDerivAt (fun φ ↦ ⟪vc, polarTanVec φ⟫_ℝ) (-⟪vc, polarUnitVec θ⟫_ℝ) θ := by
    simpa [inner_neg_right] using (hasDerivAt_const θ vc).inner ℝ (hasDerivAt_polarTanVec θ)
  have hsq : HasDerivAt (fun φ ↦ ⟪vc, polarTanVec φ⟫_ℝ ^ 2)
      (2 * ⟪vc, polarTanVec θ⟫_ℝ * (-⟪vc, polarUnitVec θ⟫_ℝ)) θ := by
    simpa only [pow_one, Function.comp_def, Nat.add_one_sub_one, Nat.cast_ofNat] using!
      (hasDerivAt_pow 2 ⟪vc, polarTanVec θ⟫_ℝ).comp θ hperp
  have hrad : HasDerivAt (fun φ ↦ sMax ^ 2 - ⟪vc, polarTanVec φ⟫_ℝ ^ 2)
      (2 * ⟪vc, polarTanVec θ⟫_ℝ * ⟪vc, polarUnitVec θ⟫_ℝ) θ := by
    have hr := (hasDerivAt_const θ (sMax ^ 2)).fun_sub hsq
    simpa only [zero_sub, mul_neg, neg_neg] using! hr
  have hpos : 0 < sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2 := sub_pos.mpr h
  have hsqrt := hrad.sqrt hpos.ne'
  have hsum := h1.fun_add hsqrt
  have hsqrt_ne : Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have hderiv : ⟪vc, polarTanVec θ⟫_ℝ +
      2 * ⟪vc, polarTanVec θ⟫_ℝ * ⟪vc, polarUnitVec θ⟫_ℝ /
        (2 * Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)) =
      ⟪vc, polarTanVec θ⟫_ℝ * maxGroundSpeed θ vc sMax /
        Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) := by
    rw [maxGroundSpeed_apply]; field_simp; ring
  simpa only [maxGroundSpeed_apply, hderiv] using! hsum

/-- Fréchet derivative of `v ↦ maxGroundSpeed θ v sMax` at `vc` whenever
`⟪vc, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2`. -/
theorem hasFDerivAt_maxGroundSpeed_vc (θ : ℝ) {vc : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (h : ⟪vc, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2) :
    HasFDerivAt (fun v ↦ maxGroundSpeed θ v sMax)
      (innerSL ℝ (polarUnitVec θ -
        (⟪vc, polarTanVec θ⟫_ℝ / Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)) •
          polarTanVec θ)) vc := by
  have h1 : HasFDerivAt (fun v ↦ ⟪v, polarUnitVec θ⟫_ℝ) (innerSL ℝ (polarUnitVec θ)) vc := by
    simpa only [coe_innerSL_apply, real_inner_comm] using (innerSL ℝ (polarUnitVec θ)).hasFDerivAt
  have hperp : HasFDerivAt (fun v ↦ ⟪v, polarTanVec θ⟫_ℝ) (innerSL ℝ (polarTanVec θ)) vc := by
    simpa only [coe_innerSL_apply, real_inner_comm] using (innerSL ℝ (polarTanVec θ)).hasFDerivAt
  have hsq : HasFDerivAt (fun v ↦ ⟪v, polarTanVec θ⟫_ℝ ^ 2)
      ((2 * ⟪vc, polarTanVec θ⟫_ℝ) • innerSL ℝ (polarTanVec θ)) vc := by
    simpa only [pow_one, Function.comp_def, Nat.add_one_sub_one, Nat.cast_ofNat] using!
      (hasDerivAt_pow 2 ⟪vc, polarTanVec θ⟫_ℝ).comp_hasFDerivAt vc hperp
  have hrad : HasFDerivAt (fun v ↦ sMax ^ 2 - ⟪v, polarTanVec θ⟫_ℝ ^ 2)
      (-(2 * ⟪vc, polarTanVec θ⟫_ℝ) • innerSL ℝ (polarTanVec θ)) vc := by
    have hr := (hasFDerivAt_const (sMax ^ 2) vc).fun_sub hsq
    simpa only [zero_sub, neg_smul] using! hr
  have hpos : 0 < sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2 := sub_pos.mpr h
  have hsqrt := hrad.sqrt hpos.ne'
  have hsqrt_ne : Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have hclm : innerSL ℝ (polarUnitVec θ) +
      (1 / (2 * Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2))) •
        (-(2 * ⟪vc, polarTanVec θ⟫_ℝ) • innerSL ℝ (polarTanVec θ)) =
      innerSL ℝ (polarUnitVec θ -
        (⟪vc, polarTanVec θ⟫_ℝ / Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)) •
          polarTanVec θ) := by
    ext w
    simp only [add_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, map_sub, map_smul]
    field_simp; ring
  simpa only [maxGroundSpeed_apply, hclm] using! h1.fun_add hsqrt

/-- Chain-rule derivative of `τ ↦ maxGroundSpeed θ (vc τ) sMax` along any differentiable
current curve `vc : ℝ → EuclideanSpace ℝ (Fin 2)` with `⟪vc t, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2`. -/
theorem hasDerivAt_maxGroundSpeed_vc (θ : ℝ) {vc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {vc' : EuclideanSpace ℝ (Fin 2)} {t sMax : ℝ}
    (hvc : HasDerivAt vc vc' t) (h : ⟪vc t, polarTanVec θ⟫_ℝ ^ 2 < sMax ^ 2) :
    HasDerivAt (fun τ ↦ maxGroundSpeed θ (vc τ) sMax)
      (⟪vc', polarUnitVec θ⟫_ℝ -
        ⟪vc t, polarTanVec θ⟫_ℝ * ⟪vc', polarTanVec θ⟫_ℝ /
          Real.sqrt (sMax ^ 2 - ⟪vc t, polarTanVec θ⟫_ℝ ^ 2)) t := by
  have hcomp := (hasFDerivAt_maxGroundSpeed_vc θ h).comp_hasDerivAt t hvc
  have heq : innerSL ℝ (polarUnitVec θ -
      (⟪vc t, polarTanVec θ⟫_ℝ / Real.sqrt (sMax ^ 2 - ⟪vc t, polarTanVec θ⟫_ℝ ^ 2)) •
        polarTanVec θ) vc' =
      ⟪vc', polarUnitVec θ⟫_ℝ -
        ⟪vc t, polarTanVec θ⟫_ℝ * ⟪vc', polarTanVec θ⟫_ℝ /
          Real.sqrt (sMax ^ 2 - ⟪vc t, polarTanVec θ⟫_ℝ ^ 2) := by
    simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_comm]
    ring
  simpa only [heq] using! hcomp

/-- Bridge from `Papers.arxiv_2607_03407.IsControlDirectionTrajOn` to
`Papers.arxiv_2607_03407.IsUUVTransportOn`: any control-direction trajectory `y` along which
`‖vc (y t) t‖ ≤ sMax` is realized as a UUV transport trajectory with propulsion
`optPropulsion (θ t) (vc (y t) t) sMax`. -/
theorem isUUVTransportOn_optPropulsion_of_isControlDirectionTrajOn
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} {xS : EuclideanSpace ℝ (Fin 2)} {Tf : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hctrl : IsControlDirectionTrajOn vc sMax xS Tf y θ)
    (hvc : ∀ t ∈ Set.Icc 0 Tf, ‖vc (y t) t‖ ≤ sMax) :
    IsUUVTransportOn vc sMax xS Tf y (fun t ↦ optPropulsion (θ t) (vc (y t) t) sMax) := by
  rw [isControlDirectionTrajOn_iff] at hctrl; rw [isUUVTransportOn_iff]
  rcases hctrl with ⟨hTf, hy0, hyCont, hyDeriv⟩
  refine ⟨hTf, hy0, hyCont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [norm_optPropulsion_eq_of_norm_le (θ t) (hvc t ht)]
  · have hd := hyDeriv t ht
    rwa [← optPropulsion_add_current (θ t) (vc (y t) t) sMax] at hd

/-- Equivalence between `Papers.arxiv_2607_03407.IsControlDirectionTrajOn` and
`Papers.arxiv_2607_03407.IsUUVTransportOn` with optimal propulsion
`optPropulsion (θ t) (vc (y t) t) sMax` along any trajectory satisfying
`‖vc (y t) t‖ ≤ sMax`. -/
theorem isControlDirectionTrajOn_iff_isUUVTransportOn_optPropulsion
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} {xS : EuclideanSpace ℝ (Fin 2)} {Tf : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hvc : ∀ t ∈ Set.Icc 0 Tf, ‖vc (y t) t‖ ≤ sMax) :
    IsControlDirectionTrajOn vc sMax xS Tf y θ ↔
      IsUUVTransportOn vc sMax xS Tf y (fun t ↦ optPropulsion (θ t) (vc (y t) t) sMax) := by
  refine ⟨fun hctrl ↦ isUUVTransportOn_optPropulsion_of_isControlDirectionTrajOn hctrl hvc, ?_⟩
  intro huuv; rw [isUUVTransportOn_iff] at huuv; rw [isControlDirectionTrajOn_iff]
  rcases huuv with ⟨hTf, hy0, hyCont, _, hyDeriv⟩
  refine ⟨hTf, hy0, hyCont, fun t ht ↦ ?_⟩
  have hd := hyDeriv t ht
  rwa [optPropulsion_add_current (θ t) (vc (y t) t) sMax] at hd

end ProjectionAndCalculus

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on a two-member ocean current ensemble (`n = 2`, weights `(1/2, 1/2)`,
maximum speed `sMax = 2`, orthogonal unit currents `vc₀ = (1, 0)` and `vc₁ = (0, 1)`, and
heading angle `θ = 0`): verifies `IsProbDist`, `IsControlDirectionTrajOn`, `IsUUVTransportOn`
via `optPropulsion`, and `IsEnsembleTransportOn`. -/
theorem witness_ensembleTransport_and_controlTraj :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let vc : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ _ ↦ WithLp.toLp 2 ![1, 0], fun _ _ ↦ WithLp.toLp 2 ![0, 1]]
    let sMax : ℝ := 2
    let xS : EuclideanSpace ℝ (Fin 2) := 0
    let Tf : ℝ := 1
    let θ : ℝ → ℝ := fun _ ↦ 0
    let y₀ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ t • (maxGroundSpeed 0 (WithLp.toLp 2 ![1, 0]) 2 • polarUnitVec 0)
    let vw : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let yEns : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      ![fun t ↦ t • (vw 0 + WithLp.toLp 2 ![1, 0]),
        fun t ↦ t • (vw 0 + WithLp.toLp 2 ![0, 1])]
    IsProbDist p ∧
      IsControlDirectionTrajOn (vc 0) sMax xS Tf y₀ θ ∧
      IsUUVTransportOn (vc 0) sMax xS Tf y₀
        (fun t ↦ optPropulsion (θ t) (vc 0 (y₀ t) t) sMax) ∧
      IsEnsembleTransportOn vc sMax xS Tf yEns vw := by
  intro p vc sMax xS Tf θ y₀ vw yEns
  have hp : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
    simp [p, Fin.sum_univ_two]; norm_num
  have hunit_y₀ : ∀ t : ℝ, HasDerivAt y₀
      (maxGroundSpeed 0 (WithLp.toLp 2 ![1, 0]) 2 • polarUnitVec 0) t := fun t ↦ by
    simpa only [y₀, one_smul] using! (hasDerivAt_id' t).smul_const
      (maxGroundSpeed 0 (WithLp.toLp 2 ![1, 0]) 2 • polarUnitVec 0)
  have hctrl : IsControlDirectionTrajOn (vc 0) sMax xS Tf y₀ θ := by
    rw [isControlDirectionTrajOn_iff]
    refine ⟨by norm_num, by simp [y₀, xS],
      (continuous_id.smul continuous_const).continuousOn, fun t _ ↦ hunit_y₀ t⟩
  have hvc0_norm : ∀ t ∈ Set.Icc (0 : ℝ) Tf, ‖vc 0 (y₀ t) t‖ ≤ sMax := fun _ _ ↦ by
    have hn : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, euclid2_norm_sq_eq]; norm_num
    simp only [vc, Matrix.cons_val_zero, sMax]; linarith
  have huuv0 := isUUVTransportOn_optPropulsion_of_isControlDirectionTrajOn hctrl hvc0_norm
  have hvw_norm : ∀ t ∈ Set.Icc (0 : ℝ) Tf, ‖vw t‖ ≤ sMax := fun t _ ↦ by
    have hn : ‖vw t‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, euclid2_norm_sq_eq]; simp [vw]
    linarith
  have hens : IsEnsembleTransportOn vc sMax xS Tf yEns vw := by
    rw [isEnsembleTransportOn_iff]
    refine ⟨by norm_num, hvw_norm, fun i ↦ ?_⟩
    rw [isUUVTransportOn_iff]
    fin_cases i
    · refine ⟨by norm_num, by simp [yEns, xS],
        (continuous_id.smul continuous_const).continuousOn, hvw_norm, fun t _ ↦ ?_⟩
      simpa only [yEns, vc, Matrix.cons_val_zero, one_smul] using! (hasDerivAt_id' t).smul_const
        (vw 0 + WithLp.toLp 2 ![1, 0])
    · refine ⟨by norm_num, by simp [yEns, xS],
        (continuous_id.smul continuous_const).continuousOn, hvw_norm, fun t _ ↦ ?_⟩
      simpa only [yEns, vc, Matrix.cons_val_one, Matrix.head_cons, one_smul] using!
        (hasDerivAt_id' t).smul_const (vw 0 + WithLp.toLp 2 ![0, 1])
  exact ⟨hp, hctrl, huuv0, hens⟩

/-- Sharpness witness for `Papers.arxiv_2607_03407.forall_maxGroundSpeed_pos_iff`: when
`vc = (2, 0)` exceeds `sMax = 1`, upstream motion at `θ = π` has negative maximum ground speed
`-1`. -/
theorem witness_not_forall_maxGroundSpeed_pos :
    let vc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let sMax : ℝ := 1
    maxGroundSpeed Real.pi vc sMax = -1 ∧ ¬ (∀ θ : ℝ, 0 < maxGroundSpeed θ vc sMax) := by
  intro vc sMax
  have hval : maxGroundSpeed Real.pi vc sMax = -1 := by
    rw [maxGroundSpeed_apply, euclid2_inner_eq, euclid2_inner_eq]
    simp only [vc, polarUnitVec_apply, polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_pi, Real.sin_pi, neg_zero, mul_zero, add_zero, sMax]
    norm_num
  exact ⟨hval, fun hpos ↦ by linarith [hpos Real.pi]⟩

end Witnesses

end Papers.arxiv_2607_03407
