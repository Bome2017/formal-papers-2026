module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.CausticFoliation
public import Papers.arxiv_2608_07603.NephroidFoliationCalculus

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Exterior Tangency Equivalences and String-Length Gradient for the Nephroid

Formalizes the exterior tangency characterization and the analyticity, smoothness, and exact
gradient of the string-length function on `nephroidExteriorUpper` in Grigoriy Yakovlev,
*"Mathematical Billiards"* (`arXiv:2608.07603`, lines 126–177 and 212–255):

- Tangency equivalence `isTangentToCurve_nephroid_halfClosed_iff_param` between the closed
  convexified boundary `nephroidHalfClosedCurve` and the smooth open arc `nephroidParam` on
  `(-π/2, π/2)`, and collinearity characterization `isTangentToCurve_nephroid_param_iff` and
  `isTangentToCurve_nephroid_exterior_iff` via `nephroidUpperInv`.
- Exterior string-length function `nephroidStringLengthAt`, lower bound
  `nephroidStringLengthAt_gt`, real-analyticity `analyticOnNhd_nephroidStringLength` and
  `analyticOnNhd_nephroidStringLengthAt`, `C^∞` smoothness `contDiffOn_nephroidStringLengthAt`,
  and exact gradient `hasFDerivAt_nephroidStringLengthAt`.

## Main declarations

- `Papers.arxiv_2608_07603.isTangentToCurve_nephroid_halfClosed_iff_param`,
  `Papers.arxiv_2608_07603.isTangentToCurve_nephroid_param_iff`,
  `Papers.arxiv_2608_07603.isTangentToCurve_nephroid_exterior_iff`.
- `Papers.arxiv_2608_07603.nephroidStringLengthAt`,
  `Papers.arxiv_2608_07603.nephroidStringLengthAt_gt`,
  `Papers.arxiv_2608_07603.analyticOnNhd_nephroidStringLength`,
  `Papers.arxiv_2608_07603.analyticOnNhd_nephroidStringLengthAt`,
  `Papers.arxiv_2608_07603.contDiffOn_nephroidStringLengthAt`,
  `Papers.arxiv_2608_07603.hasFDerivAt_nephroidStringLengthAt`,
  `Papers.arxiv_2608_07603.fderiv_nephroidStringLengthAt_apply`.

## Source correspondence

Formalizes `main.tex`, lines 126–177 and 212–255.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology
open scoped ContDiff

/-! ### 3. Exterior tangency equivalences and string-length gradient -/

section TangencyAndGradient

private lemma hasDerivAt_nephroidHalfClosedCurve_segment {t : ℝ} (ht1 : 4 < t) (ht2 : t < 16 / 3) :
    HasDerivAt nephroidHalfClosedCurve (1, (0 : ℝ)) t := by
  have hev : nephroidHalfClosedCurve =ᶠ[𝓝 t] fun s : ℝ ↦ (s - 14 / 3, (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht1, ht2⟩] with s hs
    exact nephroidHalfClosedCurve_segment ⟨hs.1.le, hs.2.le⟩
  exact ((hasDerivAt_prodMk ((hasDerivAt_id' t).sub_const (14 / 3))
    (hasDerivAt_const t (0 : ℝ))).congr_of_eventuallyEq hev)

private lemma periodic_deriv_nephroidHalfClosedCurve :
    Function.Periodic (deriv nephroidHalfClosedCurve) (16 / 3) := fun t ↦ by
  have hdiff := contDiff_one_nephroidHalfClosedCurve.differentiable one_ne_zero (t + 16 / 3)
  have h := hdiff.hasDerivAt.scomp t ((hasDerivAt_id' t).add_const (16 / 3))
  rw [show (nephroidHalfClosedCurve ∘ fun s ↦ s + 16 / 3) = nephroidHalfClosedCurve from
    funext nephroidHalfClosedCurve_periodic, one_smul] at h
  exact h.deriv.symm

private lemma deriv_nephroidHalfClosedCurve_param {τ : ℝ} (hτ1 : 0 < τ) (hτ2 : τ < 4) :
    let u := Real.arcsin (1 - τ / 2)
    u ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      nephroidHalfClosedCurve τ = nephroidParam u ∧
      deriv nephroidHalfClosedCurve τ = (-(2 * Real.cos u)⁻¹) • deriv nephroidParam u := by
  intro u
  have hm1 : -1 < 1 - τ / 2 := by linarith
  have hp1 : 1 - τ / 2 < 1 := by linarith
  have hu_Ioo : u ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arcsin.mpr hm1], Real.arcsin_lt_pi_div_two.mpr hp1⟩
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_Ioo.1], hu_Ioo.2⟩
  have harc_der : HasDerivAt (fun s : ℝ ↦ Real.arcsin (1 - s / 2))
      (-(2 * Real.cos u)⁻¹) τ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) τ :=
      (((hasDerivAt_id' τ).div_const 2).const_sub 1).congr_deriv (by ring)
    have harc := (Real.hasDerivAt_arcsin hm1.ne' hp1.ne).comp τ hlin
    rw [show Real.sqrt (1 - (1 - τ / 2) ^ 2) = Real.cos u by
      simpa [u] using (Real.cos_arcsin (1 - τ / 2)).symm] at harc
    refine harc.congr_deriv ?_
    field_simp [hcos_pos.ne']
  have hev : nephroidHalfClosedCurve =ᶠ[𝓝 τ] fun s ↦ nephroidParam (Real.arcsin (1 - s / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ1, hτ2⟩] with s hs
    exact nephroidHalfClosedCurve_eq_nephroidParam ⟨hs.1.le, hs.2.le⟩
  have hder := ((hasDerivAt_nephroidParam u).scomp τ harc_der).congr_of_eventuallyEq hev
  rw [← (hasDerivAt_nephroidParam u).deriv] at hder
  exact ⟨hu_Ioo, nephroidHalfClosedCurve_eq_nephroidParam ⟨hτ1.le, hτ2.le⟩, hder.deriv⟩

/-- Tangency to `nephroidHalfClosedCurve` at `P ∈ nephroidExteriorUpper` coincides with
tangency to the smooth open upper nephroid arc `nephroidParam` on `(-π/2, π/2)`. -/
theorem isTangentToCurve_nephroid_halfClosed_iff_param {P : ℝ × ℝ}
    (hP : P ∈ nephroidExteriorUpper) (v : ℝ × ℝ) :
    IsTangentToCurve nephroidHalfClosedCurve Set.univ P v ↔
      IsTangentToCurve nephroidParam (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) P v := by
  constructor
  · rintro ⟨hv, t, _, _, _, ⟨k, hk⟩, hdet⟩
    let m : ℤ := ⌊t / (16 / 3 : ℝ)⌋
    let τ : ℝ := t - (16 / 3 : ℝ) * (m : ℝ)
    have hτ_ge : 0 ≤ τ := by
      have := Int.floor_le (t / (16 / 3 : ℝ)); dsimp only [τ, m]; linarith
    have hτ_lt : τ < 16 / 3 := by
      have := Int.lt_floor_add_one (t / (16 / 3 : ℝ)); dsimp only [τ, m]; linarith
    have hcurve_τ : nephroidHalfClosedCurve τ = nephroidHalfClosedCurve t := by
      simpa [τ, zsmul_eq_mul, mul_comm, sub_add_cancel] using
        (nephroidHalfClosedCurve_periodic.zsmul m τ).symm
    have hderiv_τ : deriv nephroidHalfClosedCurve τ = deriv nephroidHalfClosedCurve t := by
      simpa [τ, zsmul_eq_mul, mul_comm, sub_add_cancel] using
        (periodic_deriv_nephroidHalfClosedCurve.zsmul m τ).symm
    have flat_absurd (h0 : (nephroidHalfClosedCurve τ).2 = 0)
        (hd : deriv nephroidHalfClosedCurve τ = (1, 0)) : False := by
      rw [← hderiv_τ, hd, Dynamics.planarDet_apply] at hdet
      have hv2 : v.2 = 0 := by linarith
      have hy := congrArg Prod.snd hk
      rw [← hcurve_τ, h0, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hv2, mul_zero, add_zero] at hy
      linarith [hP.2]
    rcases eq_or_lt_of_le hτ_ge with hτ0 | hτ_pos
    · exact False.elim (flat_absurd (by simp [← hτ0]) (by rw [← hτ0]; exact
        deriv_nephroidHalfClosedCurve_zero))
    · rcases lt_trichotomy τ 4 with hτ4 | hτ4_eq | hτ4
      · obtain ⟨hu_Ioo, hpt_eq, hder_eq⟩ := deriv_nephroidHalfClosedCurve_param hτ_pos hτ4
        have hcos_pos : 0 < Real.cos (Real.arcsin (1 - τ / 2)) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_Ioo.1], hu_Ioo.2⟩
        have hsc_ne : -(2 * Real.cos (Real.arcsin (1 - τ / 2)))⁻¹ ≠ 0 :=
          neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hcos_pos.ne'))
        rw [← hcurve_τ, hpt_eq] at hk
        rw [← hderiv_τ, hder_eq, planarDet_smul_left, mul_eq_zero] at hdet
        refine ⟨hv, Real.arcsin (1 - τ / 2), hu_Ioo,
          (hasDerivAt_nephroidParam _).differentiableAt, ?_, ⟨k, hk⟩,
          hdet.resolve_left hsc_ne⟩
        rw [deriv_nephroidParam_eq_smul]
        exact smul_ne_zero (mul_ne_zero two_ne_zero hcos_pos.ne') (nephroidUnitTangent_ne_zero _)
      · exact False.elim (flat_absurd (by simp [hτ4_eq])
          (by rw [hτ4_eq]; exact deriv_nephroidHalfClosedCurve_four))
      · exact False.elim (flat_absurd
          (by rw [nephroidHalfClosedCurve_segment ⟨hτ4.le, hτ_lt.le⟩])
          (hasDerivAt_nephroidHalfClosedCurve_segment hτ4 hτ_lt).deriv)
  · rintro ⟨hv, u, hu, _, _, ⟨k, hk⟩, hdet⟩
    let τ := 2 * (1 - Real.sin u)
    have hsin_gt : -1 < Real.sin u := by
      simpa [Real.sin_neg, Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by linarith [hu.1], hu.2.le⟩ (by linarith [hu.1])
    have hsin_lt : Real.sin u < 1 := by
      simpa [Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨by linarith [hu.1], hu.2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hu.2
    have hτ1 : 0 < τ := by dsimp [τ]; linarith
    have hτ2 : τ < 4 := by dsimp [τ]; linarith
    obtain ⟨_, hpt_eq, hder_eq⟩ := deriv_nephroidHalfClosedCurve_param hτ1 hτ2
    have harc_eq : Real.arcsin (1 - τ / 2) = u := by
      rw [show 1 - τ / 2 = Real.sin u by dsimp [τ]; ring,
        Real.arcsin_sin (by linarith [hu.1]) hu.2.le]
    rw [harc_eq] at hpt_eq hder_eq
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
    refine ⟨hv, τ, Set.mem_univ τ,
      contDiff_one_nephroidHalfClosedCurve.differentiable one_ne_zero τ, ?_,
      ⟨k, hpt_eq.trans hk⟩, ?_⟩
    · rw [hder_eq, deriv_nephroidParam_eq_smul]
      exact smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hcos_pos.ne')))
        (smul_ne_zero (mul_ne_zero two_ne_zero hcos_pos.ne') (nephroidUnitTangent_ne_zero u))
    · rw [hder_eq, planarDet_smul_left, hdet, mul_zero]

/-- Characterization of tangency to `nephroidParam` on `(-π/2, π/2)` at `P ∈ nephroidExteriorUpper`
via collinearity with `nephroidUnitTangent t₁` and `nephroidUnitTangent t₂` where
`(t₁, t₂) = nephroidUpperInv P`. -/
theorem isTangentToCurve_nephroid_param_iff {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper)
    (v : ℝ × ℝ) :
    IsTangentToCurve nephroidParam (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) P v ↔
      v ≠ 0 ∧ (Dynamics.planarDet (nephroidUnitTangent (nephroidUpperInv P).1) v = 0 ∨
        Dynamics.planarDet (nephroidUnitTangent (nephroidUpperInv P).2) v = 0) := by
  set t₁ := (nephroidUpperInv P).1
  set t₂ := (nephroidUpperInv P).2
  have hq : (t₁, t₂) ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : nephroidTangentPoint t₁ t₂ = P := nephroidTangentPoint_nephroidUpperInv hP
  constructor
  · rintro ⟨hv, t, ht, _, _, ⟨k, hk⟩, hdet⟩
    refine ⟨hv, ?_⟩
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    rw [deriv_nephroidParam_eq_smul, planarDet_smul_left, mul_eq_zero] at hdet
    have hdet_u : Dynamics.planarDet (nephroidUnitTangent t) v = 0 :=
      hdet.resolve_left (mul_ne_zero two_ne_zero hcos.ne')
    have htan : P.1 * Real.sin (2 * t) + P.2 * Real.cos (2 * t) = (4 / 3) * Real.cos t := by
      rw [← nephroid_tangent_iff ht P, deriv_nephroidParam_eq_smul, planarDet_smul_left]
      have hPt : P - nephroidParam t = (-k) • v := by rw [hk]; ext <;> simp
      rw [hPt, planarDet_smul_right, hdet_u, mul_zero, mul_zero]
    rcases nephroidUpperDomain_tangent_roots_unique hP ht htan with rfl | rfl
    · exact Or.inl hdet_u
    · exact Or.inr hdet_u
  · rintro ⟨hv, h1 | h2⟩
    · have hcol : ∀ {t : ℝ}, Dynamics.planarDet (nephroidUnitTangent t) v = 0 →
          nephroidUnitTangent t =
            (Dynamics.planarDot (nephroidUnitTangent t) v / Dynamics.planarNormSq v) • v :=
        fun {t} hdet ↦ by
          have hns : Dynamics.planarNormSq v ≠ 0 :=
            Dynamics.planarNormSq_eq_zero_iff.not.mpr hv
          simp only [Dynamics.planarNormSq_apply] at hns
          simp only [Dynamics.planarDet_apply] at hdet
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Dynamics.planarNormSq_apply, Dynamics.planarDot_apply] <;> field_simp [hns]
          · linear_combination v.2 * hdet
          · linear_combination -v.1 * hdet
      have hcos1 : 0 < Real.cos t₁ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1], by linarith [hq.2.1, hq.2.2.1]⟩
      have hu1 := (nephroidTangentPoint_eq_add_unitTangent'
        (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)).1
      rw [hP_eq] at hu1
      refine ⟨hv, t₁, ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩,
        (hasDerivAt_nephroidParam t₁).differentiableAt, ?_, ?_, ?_⟩
      · rw [deriv_nephroidParam_eq_smul]
        exact smul_ne_zero (mul_ne_zero two_ne_zero hcos1.ne') (nephroidUnitTangent_ne_zero t₁)
      · refine ⟨-(nephroidSignedSeg₁ t₁ t₂ *
          (Dynamics.planarDot (nephroidUnitTangent t₁) v / Dynamics.planarNormSq v)), ?_⟩
        conv_lhs =>
          rw [show nephroidParam t₁ =
            P - nephroidSignedSeg₁ t₁ t₂ • nephroidUnitTangent t₁ by
              rw [hu1, add_sub_cancel_right]]
          rw [hcol h1, smul_smul, sub_eq_add_neg, ← neg_smul]
      · rw [deriv_nephroidParam_eq_smul, planarDet_smul_left, h1, mul_zero]
    · have hcol : nephroidUnitTangent t₂ =
          (Dynamics.planarDot (nephroidUnitTangent t₂) v / Dynamics.planarNormSq v) • v := by
        have hns : Dynamics.planarNormSq v ≠ 0 :=
          Dynamics.planarNormSq_eq_zero_iff.not.mpr hv
        simp only [Dynamics.planarNormSq_apply] at hns
        simp only [Dynamics.planarDet_apply] at h2
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarNormSq_apply,
          Dynamics.planarDot_apply] <;> field_simp [hns]
        · linear_combination v.2 * h2
        · linear_combination -v.1 * h2
      have hcos2 : 0 < Real.cos t₂ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, hq.2.1], hq.2.2.1⟩
      have hu2 := (nephroidTangentPoint_eq_add_unitTangent'
        (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)).2
      rw [hP_eq] at hu2
      refine ⟨hv, t₂, ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩,
        (hasDerivAt_nephroidParam t₂).differentiableAt, ?_, ?_, ?_⟩
      · rw [deriv_nephroidParam_eq_smul]
        exact smul_ne_zero (mul_ne_zero two_ne_zero hcos2.ne') (nephroidUnitTangent_ne_zero t₂)
      · refine ⟨nephroidSignedSeg₂ t₁ t₂ *
          (Dynamics.planarDot (nephroidUnitTangent t₂) v / Dynamics.planarNormSq v), ?_⟩
        conv_lhs =>
          rw [show nephroidParam t₂ =
            P + nephroidSignedSeg₂ t₁ t₂ • nephroidUnitTangent t₂ by rw [hu2, sub_add_cancel]]
          rw [hcol, smul_smul]
      · rw [deriv_nephroidParam_eq_smul, planarDet_smul_left, h2, mul_zero]

/-- Full exterior tangency equivalence at `P ∈ nephroidExteriorUpper` with
`(t₁, t₂) = nephroidUpperInv P`. -/
theorem isTangentToCurve_nephroid_exterior_iff {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper)
    (v : ℝ × ℝ) :
    (IsTangentToCurve nephroidHalfClosedCurve Set.univ P v ↔
        IsTangentToCurve nephroidParam (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) P v) ∧
      (IsTangentToCurve nephroidParam (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) P v ↔
        v ≠ 0 ∧ (Dynamics.planarDet (nephroidUnitTangent (nephroidUpperInv P).1) v = 0 ∨
          Dynamics.planarDet (nephroidUnitTangent (nephroidUpperInv P).2) v = 0)) :=
  ⟨isTangentToCurve_nephroid_halfClosed_iff_param hP v, isTangentToCurve_nephroid_param_iff hP v⟩

/-- String length as a function of the exterior point `P ∈ nephroidExteriorUpper`. -/
def nephroidStringLengthAt (P : ℝ × ℝ) : ℝ :=
  nephroidStringLength (nephroidUpperInv P).1 (nephroidUpperInv P).2

/-- Definitional formula for `nephroidStringLengthAt`. -/
lemma nephroidStringLengthAt_def (P : ℝ × ℝ) :
    nephroidStringLengthAt P =
      nephroidStringLength (nephroidUpperInv P).1 (nephroidUpperInv P).2 := by rfl

/-- Evaluation of `nephroidStringLengthAt` at `nephroidTangentPoint t₁ t₂`. -/
@[simp] lemma nephroidStringLengthAt_nephroidTangentPoint {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidStringLengthAt (nephroidTangentPoint t₁ t₂) = nephroidStringLength t₁ t₂ := by
  rw [nephroidStringLengthAt_def, nephroidUpperInv_nephroidTangentPoint hq]

/-- On `nephroidExteriorUpper`, `nephroidStringLengthAt P` is strictly greater than `16 / 3`. -/
theorem nephroidStringLengthAt_gt {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper) :
    16 / 3 < nephroidStringLengthAt P := by
  rw [nephroidStringLengthAt_def]
  exact nephroidStringLength_gt (nephroidUpperInv_mem hP)

/-- Real-analyticity of `nephroidStringLength` on `nephroidUpperDomain`. -/
theorem analyticOnNhd_nephroidStringLength :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ nephroidStringLength q.1 q.2) nephroidUpperDomain := by
  intro q hq
  have hp1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) q := analyticAt_fst
  have hp2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) q := analyticAt_snd
  have hcos_ne : Real.cos (q.2 - q.1) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.2.1, Real.pi_pos], hq.2.2.2⟩).ne'
  have hsum : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) q :=
    (hp1.add hp2).div_const (c := (2 : ℝ))
  have hdif : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2 - p.1) q := hp2.sub hp1
  have hnum : AnalyticAt ℝ (fun p : ℝ × ℝ ↦
      16 / 3 * Real.cos ((p.1 + p.2) / 2) * Real.sin ((p.2 - p.1) / 2) ^ 3) q :=
    (analyticAt_const.mul (Real.analyticAt_cos.comp hsum)).mul
      ((Real.analyticAt_sin.comp (hdif.div_const (c := (2 : ℝ)))).pow 3)
  have hf_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦
      16 / 3 + 16 / 3 * Real.cos ((p.1 + p.2) / 2) *
        Real.sin ((p.2 - p.1) / 2) ^ 3 / Real.cos (p.2 - p.1)) q :=
    analyticAt_const.add (hnum.div (Real.analyticAt_cos.comp hdif) hcos_ne)
  have hev : (fun p : ℝ × ℝ ↦ 16 / 3 + 16 / 3 * Real.cos ((p.1 + p.2) / 2) *
      Real.sin ((p.2 - p.1) / 2) ^ 3 / Real.cos (p.2 - p.1)) =ᶠ[𝓝 q]
      (fun p : ℝ × ℝ ↦ nephroidStringLength p.1 p.2) := by
    filter_upwards [isOpen_nephroidUpperDomain.mem_nhds hq] with p hp
    exact (nephroidStringLength_eq hp).symm
  exact hf_an.congr hev

/-- Real-analyticity of `nephroidStringLengthAt` on `nephroidExteriorUpper`. -/
theorem analyticOnNhd_nephroidStringLengthAt :
    AnalyticOnNhd ℝ nephroidStringLengthAt nephroidExteriorUpper := by
  intro P hP
  have hcomp := (analyticOnNhd_nephroidStringLength (nephroidUpperInv P)
    (nephroidUpperInv_mem hP)).comp (analyticOnNhd_nephroidUpperInv P hP)
  exact hcomp.congr (Eventually.of_forall fun Q ↦ (nephroidStringLengthAt_def Q).symm)

/-- Smoothness (`C^∞`) of `nephroidStringLengthAt` on `nephroidExteriorUpper`. -/
theorem contDiffOn_nephroidStringLengthAt :
    ContDiffOn ℝ ∞ nephroidStringLengthAt nephroidExteriorUpper :=
  analyticOnNhd_nephroidStringLengthAt.contDiffOn isOpen_nephroidExteriorUpper.uniqueDiffOn

private lemma hasDerivAt_tangentDot_zero {P : ℝ × ℝ} {t c : ℝ}
    (hP : P = nephroidParam t + c • nephroidUnitTangent t) :
    HasDerivAt
      (fun s ↦ 2 * Real.sin s + Dynamics.planarDot (P - nephroidParam s) (nephroidUnitTangent s))
      0 t := by
  have hs := (Real.hasDerivAt_sin t).const_mul 2
  have hsub : HasDerivAt (fun s ↦ P - nephroidParam s) (-deriv nephroidParam t) t :=
    ((hasDerivAt_nephroidParam t).congr_deriv
      (hasDerivAt_nephroidParam t).deriv.symm).const_sub P
  have hu := hasDerivAt_nephroidUnitTangent t
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsub
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsub
  have h3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have h4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hdot : HasDerivAt
      (fun s ↦ Dynamics.planarDot (P - nephroidParam s) (nephroidUnitTangent s))
      ((-deriv nephroidParam t).1 * (nephroidUnitTangent t).1 +
        (P - nephroidParam t).1 * (-2 * Real.sin (2 * t)) +
        ((-deriv nephroidParam t).2 * (nephroidUnitTangent t).2 +
        (P - nephroidParam t).2 * (-2 * Real.cos (2 * t)))) t :=
    (h1.mul h3).add (h2.mul h4)
  refine (hs.add hdot).congr_deriv ?_
  have hPsub : P - nephroidParam t = c • nephroidUnitTangent t := by
    rw [hP, add_sub_cancel_left]
  rw [hPsub, deriv_nephroidParam_eq_smul]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    nephroidUnitTangent_fst, nephroidUnitTangent_snd]
  linear_combination -2 * Real.cos t * Real.cos_sq_add_sin_sq (2 * t)

/-- Exact Fréchet derivative of `nephroidStringLengthAt` at `P ∈ nephroidExteriorUpper`:
`D(nephroidStringLengthAt) P v = planarDot (nephroidUnitTangent t₁ - nephroidUnitTangent t₂) v`. -/
theorem hasFDerivAt_nephroidStringLengthAt {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper) :
    let t₁ := (nephroidUpperInv P).1
    let t₂ := (nephroidUpperInv P).2
    let w := nephroidUnitTangent t₁ - nephroidUnitTangent t₂
    HasFDerivAt nephroidStringLengthAt
      (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) P := by
  intro t₁ t₂ w
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦
    16 / 3 + 2 * (Real.sin x.2.1 - Real.sin x.2.2) +
      Dynamics.planarDot (x.1 - nephroidParam x.2.1) (nephroidUnitTangent x.2.1) -
      Dynamics.planarDot (x.1 - nephroidParam x.2.2) (nephroidUnitTangent x.2.2)
  have hq : (t₁, t₂) ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : nephroidTangentPoint t₁ t₂ = P := nephroidTangentPoint_nephroidUpperInv hP
  have hev_str : (fun Q ↦ Φ (Q, nephroidUpperInv Q)) =ᶠ[𝓝 P] nephroidStringLengthAt := by
    filter_upwards [isOpen_nephroidExteriorUpper.mem_nhds hP] with Q hQ
    have hqQ := nephroidUpperInv_mem hQ
    have hQ_eq := nephroidTangentPoint_nephroidUpperInv hQ
    rw [nephroidStringLengthAt_def, nephroidStringLength_def,
      planarNorm_nephroidTangent_sub_left hqQ, planarNorm_nephroidTangent_sub_right hqQ,
      nephroidSignedSeg₁_def, nephroidSignedSeg₂_def, hQ_eq]
    simp only [Φ, Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub,
      nephroidUnitTangent_fst, nephroidUnitTangent_snd]; ring
  have hinv_diff : DifferentiableAt ℝ nephroidUpperInv P :=
    (contDiffOn_nephroidUpperInv.contDiffAt
      (isOpen_nephroidExteriorUpper.mem_nhds hP)).differentiableAt (by simp)
  have hΦ_diff : DifferentiableAt ℝ Φ (P, (t₁, t₂)) := by
    simp only [Φ, Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub,
      nephroidUnitTangent_fst, nephroidUnitTangent_snd, nephroidParam_fst, nephroidParam_snd]
    fun_prop
  obtain ⟨hu1, hu2⟩ :=
    nephroidTangentPoint_eq_add_unitTangent' (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
  rw [hP_eq] at hu1 hu2
  have h_pt1 : HasDerivAt (fun s ↦ Φ (P, (s, t₂))) 0 t₁ := by
    have hd := (hasDerivAt_tangentDot_zero hu1).const_add
      (16 / 3 - 2 * Real.sin t₂ -
        Dynamics.planarDot (P - nephroidParam t₂) (nephroidUnitTangent t₂))
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only [Φ]; ring)
  have h_pt2 : HasDerivAt (fun s ↦ Φ (P, (t₁, s))) 0 t₂ := by
    have hu2' : P = nephroidParam t₂ + (-nephroidSignedSeg₂ t₁ t₂) • nephroidUnitTangent t₂ := by
      rw [hu2, sub_eq_add_neg, neg_smul]
    have hd0 := (hasDerivAt_tangentDot_zero hu2').const_sub
      (16 / 3 + 2 * Real.sin t₁ +
        Dynamics.planarDot (P - nephroidParam t₁) (nephroidUnitTangent t₁))
    exact (hd0.congr_deriv neg_zero).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Φ]; ring)
  have hQ_fd : HasFDerivAt (fun Q : ℝ × ℝ ↦ Φ (Q, (t₁, t₂)))
      (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) P := by
    have h1 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := P)).sub_const
      (nephroidParam t₁).1).smul_const (nephroidUnitTangent t₁).1
    have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := P)).sub_const
      (nephroidParam t₁).2).smul_const (nephroidUnitTangent t₁).2
    have h3 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := P)).sub_const
      (nephroidParam t₂).1).smul_const (nephroidUnitTangent t₂).1
    have h4 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := P)).sub_const
      (nephroidParam t₂).2).smul_const (nephroidUnitTangent t₂).2
    have hlin := ((h1.add h2).sub (h3.add h4)).const_add
      (16 / 3 + 2 * (Real.sin t₁ - Real.sin t₂))
    exact (hlin.congr_of_eventuallyEq (Eventually.of_forall fun Q ↦ by
      simp [Φ, Dynamics.planarDot_apply]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [w]; ring)
  have hΦ_fd : HasFDerivAt Φ
      ((w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (P, (t₁, t₂)) := by
    have hf := hΦ_diff.hasFDerivAt
    have h_fQ : fderiv ℝ Φ (P, (t₁, t₂)) ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ) =
        w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      have hc : HasFDerivAt (Φ ∘ fun Q ↦ (Q, (t₁, t₂)))
          (fderiv ℝ Φ (P, (t₁, t₂)) ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) P :=
        hf.comp P (hasFDerivAt_prodMk_left P (t₁, t₂))
      exact hc.unique hQ_fd
    have h_ft1 : fderiv ℝ Φ (P, (t₁, t₂)) ((0, 0), (1, 0)) = 0 := by
      have hc : HasDerivAt (Φ ∘ fun s ↦ (P, (s, t₂)))
          (fderiv ℝ Φ (P, (t₁, t₂)) ((0, 0), (1, 0))) t₁ :=
        hf.comp_hasDerivAt t₁ (hasDerivAt_prodMk (hasDerivAt_const t₁ P)
          (hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂)))
      exact hc.unique h_pt1
    have h_ft2 : fderiv ℝ Φ (P, (t₁, t₂)) ((0, 0), (0, 1)) = 0 := by
      have hc : HasDerivAt (Φ ∘ fun s ↦ (P, (t₁, s)))
          (fderiv ℝ Φ (P, (t₁, t₂)) ((0, 0), (0, 1))) t₂ :=
        hf.comp_hasDerivAt t₂ (hasDerivAt_prodMk (hasDerivAt_const t₂ P)
          (hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂)))
      exact hc.unique h_pt2
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hsplit : p = ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ) p.1 +
        p.2.1 • (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) +
        p.2.2 • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_add, map_smul, map_smul, h_ft1, h_ft2, smul_zero,
      smul_zero, add_zero, add_zero]
    exact congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ ↦ f p.1) h_fQ
  have hcomp := hΦ_fd.comp P ((hasFDerivAt_id P).prodMk hinv_diff.hasFDerivAt)
  exact (hcomp.congr_of_eventuallyEq hev_str.symm).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

/-- Pointwise evaluation of `fderiv ℝ nephroidStringLengthAt P` at `P ∈ nephroidExteriorUpper`. -/
lemma fderiv_nephroidStringLengthAt_apply {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper)
    (v : ℝ × ℝ) :
    fderiv ℝ nephroidStringLengthAt P v =
      Dynamics.planarDot
        (nephroidUnitTangent (nephroidUpperInv P).1 - nephroidUnitTangent (nephroidUpperInv P).2)
        v := by
  rw [(hasFDerivAt_nephroidStringLengthAt hP).fderiv]
  simp [Dynamics.planarDot_apply]

end TangencyAndGradient

end Papers.arxiv_2608_07603

end
