module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.NephroidTangency

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Enclosing Billiard Caustic Equivalence for the Nephroid

Formalizes the strict half-plane separation and exact enclosing billiard caustic characterization
on the upper exterior `nephroidExteriorUpper` of the convexified upper-half nephroid in Grigoriy
Yakovlev, *"Mathematical Billiards"* (`arXiv:2608.07603`, lines 126–177 and 212–255):

- Strict separation `planarDet_nephroidUnitTangent_sum_sub_neg` of `P ∈ nephroidExteriorUpper`
  from `nephroidHalfRegion` along `nephroidUnitTangent t₁ + nephroidUnitTangent t₂`.
- Enclosing billiard caustic characterization `isBilliardCausticAt_nephroid_enclosing_iff` for
  `nephroidHalfClosedCurve` and `isBilliardCausticAt_nephroidParam_enclosing_iff` for the open
  smooth arc `nephroidParam` on `(-π/2, π/2)`.

## Main declarations

- `Papers.arxiv_2608_07603.planarDet_nephroidUnitTangent_sum_sub_neg`,
  `Papers.arxiv_2608_07603.isBilliardCausticAt_nephroid_enclosing_iff`,
  `Papers.arxiv_2608_07603.isBilliardCausticAt_nephroidParam_enclosing_iff`.

## Source correspondence

Formalizes `main.tex`, lines 126–177 and 212–255.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology

/-! ### 4. Enclosing billiard caustics for the convexified upper-half nephroid -/

section EnclosingCaustic

/-- At `P ∈ nephroidExteriorUpper` with `(t₁, t₂) = nephroidUpperInv P`, the sum vector
`nephroidUnitTangent t₁ + nephroidUnitTangent t₂` strictly separates `P` from
`nephroidHalfRegion`:
`planarDet (u_N t₁ + u_N t₂) (q - P) < 0` (and `0 < planarDet (u_N t₁ + u_N t₂) (P - q)`) for all
`q ∈ nephroidHalfRegion`. -/
theorem planarDet_nephroidUnitTangent_sum_sub_neg {P : ℝ × ℝ} (hP : P ∈ nephroidExteriorUpper)
    {q : ℝ × ℝ} (hq_reg : q ∈ nephroidHalfRegion) :
    let t₁ := (nephroidUpperInv P).1
    let t₂ := (nephroidUpperInv P).2
    Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (q - P) < 0 ∧
      0 < Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (P - q) := by
  intro t₁ t₂
  have hq : (t₁, t₂) ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : nephroidTangentPoint t₁ t₂ = P := nephroidTangentPoint_nephroidUpperInv hP
  have ht₁_Ioo : t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
  have ht₂_Ioo : t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩
  have htan1 := (nephroid_tangent_iff ht₁_Ioo P).mp ((nephroidTangentPoint_is_unique_intersection
    ht₁_Ioo ht₂_Ioo (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq) P).mpr hP_eq.symm).1
  have htan2 := (nephroid_tangent_iff ht₂_Ioo P).mp ((nephroidTangentPoint_is_unique_intersection
    ht₁_Ioo ht₂_Ioo (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq) P).mpr hP_eq.symm).2
  have hdet_eq : ∀ t : ℝ, Dynamics.planarDet (nephroidUnitTangent t) (q - P) =
      (q.1 * Real.sin (2 * t) + q.2 * Real.cos (2 * t)) -
        (P.1 * Real.sin (2 * t) + P.2 * Real.cos (2 * t)) := fun t ↦ by
    simp only [Dynamics.planarDet_apply, nephroidUnitTangent_fst, nephroidUnitTangent_snd,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have hs1 := nephroidHalfRegion_tangent_strict ht₁_Ioo hq_reg
  have hs2 := nephroidHalfRegion_tangent_strict ht₂_Ioo hq_reg
  have hd1 : Dynamics.planarDet (nephroidUnitTangent t₁) (q - P) ≤ 0 := by
    rw [hdet_eq, htan1]; linarith [hs1.1]
  have hd2 : Dynamics.planarDet (nephroidUnitTangent t₂) (q - P) ≤ 0 := by
    rw [hdet_eq, htan2]; linarith [hs2.1]
  have hnot_both : ¬ (Dynamics.planarDet (nephroidUnitTangent t₁) (q - P) = 0 ∧
      Dynamics.planarDet (nephroidUnitTangent t₂) (q - P) = 0) := by
    rintro ⟨he1, he2⟩
    rw [hdet_eq, htan1, sub_eq_zero] at he1
    rw [hdet_eq, htan2, sub_eq_zero] at he2
    have hq1 := hs1.2.mp he1
    have hq2 := hs2.2.mp he2
    have hcos1 : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₁_Ioo.1], ht₁_Ioo.2⟩
    have hcos2 : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂_Ioo.1], ht₂_Ioo.2⟩
    have hst_pos : 0 < t₂ - t₁ := sub_pos.mpr hq.2.1
    have hst_lt : t₂ - t₁ < Real.pi := by linarith [hq.1, hq.2.2.1]
    have hcos_lt : Real.cos (t₂ - t₁) < 1 := by
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hst_pos.le, hst_lt.le⟩ hst_pos
    have hres := nephroid_tangent_residual_identity t₂ t₁
    rw [← hq1, hq2, show t₁ - t₂ = -(t₂ - t₁) by ring, Real.cos_neg, Real.sin_neg, neg_sq] at hres
    have hsin_sq : 0 < Real.sin (t₂ - t₁) ^ 2 :=
      sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi hst_pos hst_lt).ne'
    nlinarith [nephroidParam_tangent_eval t₂,
      mul_pos hcos2 (sub_pos.mpr hcos_lt), mul_pos hsin_sq hcos1]
  have hsum : Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (q - P) =
      Dynamics.planarDet (nephroidUnitTangent t₁) (q - P) +
        Dynamics.planarDet (nephroidUnitTangent t₂) (q - P) := by
    simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add]; ring
  have hneg :
      Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (q - P) < 0 := by
    rw [hsum]
    rcases lt_or_eq_of_le hd1 with h1 | h1
    · linarith
    · exact lt_of_le_of_ne (by linarith) fun h2 ↦ hnot_both ⟨h1, by linarith⟩
  have hpos :
      0 < Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (P - q) := by
    have hneg_swap :
        Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (P - q) =
          -Dynamics.planarDet (nephroidUnitTangent t₁ + nephroidUnitTangent t₂) (q - P) := by
      simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  exact ⟨hneg, hpos⟩

/-- **Enclosing caustic equivalence**: at `P ∈ nephroidExteriorUpper` with
`(t₁, t₂) = nephroidUpperInv P`, `τ` is an enclosing billiard tangent for
`nephroidHalfClosedCurve` iff `τ ≠ 0` and
`τ ⟂ nephroidUnitTangent t₁ - nephroidUnitTangent t₂`. -/
theorem isBilliardCausticAt_nephroid_enclosing_iff {P : ℝ × ℝ}
    (hP : P ∈ nephroidExteriorUpper) (τ : ℝ × ℝ) :
    (IsBilliardCausticAt nephroidHalfClosedCurve Set.univ P τ ∧
        ∀ q ∈ nephroidHalfRegion, Dynamics.planarDet τ (q - P) ≠ 0) ↔
      (τ ≠ 0 ∧ Dynamics.planarDot τ
        (nephroidUnitTangent (nephroidUpperInv P).1 -
          nephroidUnitTangent (nephroidUpperInv P).2) = 0) := by
  set t₁ := (nephroidUpperInv P).1
  set t₂ := (nephroidUpperInv P).2
  set u₁ := nephroidUnitTangent t₁
  set u₂ := nephroidUnitTangent t₂
  have hq : (t₁, t₂) ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : nephroidTangentPoint t₁ t₂ = P := nephroidTangentPoint_nephroidUpperInv hP
  have hsin_pos : 0 < Real.sin (2 * (t₂ - t₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2])
  have hdet_u12 : Dynamics.planarDet u₁ u₂ ≠ 0 := by
    rw [planarDet_nephroidUnitTangent,
      show 2 * (t₁ - t₂) = -(2 * (t₂ - t₁)) by ring, Real.sin_neg]
    linarith
  have hnorm1 : Dynamics.planarNormSq u₁ = 1 := planarNormSq_nephroidUnitTangent t₁
  have hnorm2 : Dynamics.planarNormSq u₂ = 1 := planarNormSq_nephroidUnitTangent t₂
  have hu_sum_ne : u₁ + u₂ ≠ 0 := fun h0 ↦ hdet_u12 (by
    have h2 : u₂ = -u₁ := eq_neg_of_add_eq_zero_right h0
    rw [h2]; simp [Dynamics.planarDet_apply]; ring)
  have hu_sub_ne : u₁ - u₂ ≠ 0 := fun h0 ↦ hdet_u12 (by
    rw [sub_eq_zero.mp h0, Dynamics.planarDet_self])
  have refl_sum_u1 : Dynamics.planarNormRefl (u₁ + u₂) u₁ = u₂ := by
    have hns : Dynamics.planarNormSq (u₁ + u₂) = 2 * (1 + Dynamics.planarDot u₁ u₂) := by
      simp only [Dynamics.planarNormSq_apply, Dynamics.planarDot_apply, Prod.fst_add,
        Prod.snd_add] at hnorm1 hnorm2 ⊢
      linarith
    have hns_ne : Dynamics.planarNormSq (u₁ + u₂) ≠ 0 :=
      Dynamics.planarNormSq_eq_zero_iff.not.mpr hu_sum_ne
    have hdot_sum : Dynamics.planarDot u₁ (u₁ + u₂) = 1 + Dynamics.planarDot u₁ u₂ := by
      simp only [Dynamics.planarDot_apply, Prod.fst_add, Prod.snd_add,
        Dynamics.planarNormSq_apply] at hnorm1 ⊢
      linarith
    have h1d : 1 + Dynamics.planarDot u₁ u₂ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hns; exact hns_ne hns
    rw [Dynamics.planarNormRefl_def, Dynamics.planarReflVec_def, hns, hdot_sum]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> field_simp [h1d] <;> ring
  have refl_sum_u2 : Dynamics.planarNormRefl (u₁ + u₂) u₂ = u₁ := by
    have h := congrArg (Dynamics.planarNormRefl (u₁ + u₂)) refl_sum_u1
    rw [Dynamics.planarNormRefl_planarNormRefl hu_sum_ne] at h
    exact h.symm
  have htan_iff := fun w ↦ (isTangentToCurve_nephroid_halfClosed_iff_param hP w).trans
    (isTangentToCurve_nephroid_param_iff hP w)
  have col_unit_vec : ∀ {u v : ℝ × ℝ}, Dynamics.planarNormSq u = 1 →
      Dynamics.planarDet u v = 0 → v = Dynamics.planarDot u v • u := fun {u v} hu hd ↦ by
    simp only [Dynamics.planarDet_apply] at hd
    simp only [Dynamics.planarNormSq_apply] at hu
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarDot_apply]
    · linear_combination -u.2 * hd - v.1 * hu
    · linear_combination u.1 * hd - v.2 * hu
  constructor
  · rintro ⟨⟨hτ, hcaus⟩, henc⟩
    refine ⟨hτ, ?_⟩
    have hv1 : IsTangentToCurve nephroidHalfClosedCurve Set.univ P u₁ :=
      (htan_iff u₁).mpr ⟨nephroidUnitTangent_ne_zero t₁, Or.inl (Dynamics.planarDet_self u₁)⟩
    have hv1' := (htan_iff (Dynamics.planarNormRefl τ u₁)).mp (hcaus u₁ hv1)
    have hrfl1_norm : Dynamics.planarNormSq (Dynamics.planarNormRefl τ u₁) = 1 := by
      rw [Dynamics.planarNormSq_planarNormRefl hτ, hnorm1]
    have col_unit {a b : ℝ × ℝ} (ha : Dynamics.planarNormSq a = 1)
        (hb : Dynamics.planarNormSq b = 1) (hd : Dynamics.planarDet b a = 0) :
        a = b ∨ a = -b := by
      have hlag := Dynamics.planarDot_sq_add_planarDet_sq b a
      rw [ha, hb, hd, zero_pow two_ne_zero, add_zero, mul_one] at hlag
      simp only [Dynamics.planarNormSq_apply] at ha hb
      simp only [Dynamics.planarDet_apply] at hd
      rcases sq_eq_one_iff.mp hlag with hdot | hdot
      · left; simp only [Dynamics.planarDot_apply] at hdot
        ext <;> [linear_combination b.1 * hdot - b.2 * hd - a.1 * hb;
          linear_combination b.2 * hdot + b.1 * hd - a.2 * hb]
      · right; simp only [Dynamics.planarDot_apply] at hdot
        ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
          [linear_combination b.1 * hdot - b.2 * hd - a.1 * hb;
           linear_combination b.2 * hdot + b.1 * hd - a.2 * hb]
    have not_para : ∀ {t c : ℝ}, t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) →
        P - nephroidParam t = c • nephroidUnitTangent t →
        Dynamics.planarNormRefl τ (nephroidUnitTangent t) ≠ nephroidUnitTangent t := by
      intro t c ht hsub hfix
      have hns : τ.1 ^ 2 + τ.2 ^ 2 ≠ 0 := by
        simpa [Dynamics.planarNormSq_apply] using Dynamics.planarNormSq_eq_zero_iff.not.mpr hτ
      have hneg_det : Dynamics.planarDet τ (Dynamics.planarNormRefl τ (nephroidUnitTangent t)) =
          -Dynamics.planarDet τ (nephroidUnitTangent t) := by
        simp only [Dynamics.planarDet_apply, Dynamics.planarNormRefl_fst,
          Dynamics.planarNormRefl_snd, Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd,
          Dynamics.planarDot_apply, Dynamics.planarNormSq_apply]
        field_simp [hns]; ring
      have hdot_det : Dynamics.planarDet τ (nephroidUnitTangent t) = 0 := by
        have h0 := congrArg (Dynamics.planarDet τ) hfix; rw [hneg_det] at h0; linarith
      exact henc (nephroidParam t) (nephroidParam_mem_halfRegion ht)
        (by rw [show nephroidParam t - P = -(P - nephroidParam t) by abel, hsub,
          ← neg_smul, planarDet_smul_right, hdot_det, mul_zero])
    obtain ⟨hu1_eq, hu2_eq⟩ := nephroidTangentPoint_eq_add_unitTangent'
      (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
    rw [hP_eq] at hu1_eq hu2_eq
    have not_para_u1 := not_para ⟨hq.1.le, (lt_trans hq.2.1 hq.2.2.1).le⟩
      (by rw [hu1_eq, add_sub_cancel_left])
    have not_para_u2 := not_para ⟨(lt_trans hq.1 hq.2.1).le, hq.2.2.1.le⟩
      (by rw [hu2_eq, sub_sub_cancel_left, neg_smul])
    rcases hv1'.2 with h1 | h2
    · exfalso
      rcases col_unit hrfl1_norm hnorm1 h1 with hpos1 | hneg1
      · exact not_para_u1 hpos1
      · have hv2 : IsTangentToCurve nephroidHalfClosedCurve Set.univ P u₂ :=
          (htan_iff u₂).mpr ⟨nephroidUnitTangent_ne_zero t₂, Or.inr (Dynamics.planarDet_self u₂)⟩
        have hv2' := (htan_iff (Dynamics.planarNormRefl τ u₂)).mp (hcaus u₂ hv2)
        have hrfl2_norm : Dynamics.planarNormSq (Dynamics.planarNormRefl τ u₂) = 1 := by
          rw [Dynamics.planarNormSq_planarNormRefl hτ, hnorm2]
        rcases hv2'.2 with h21 | h22
        · rcases col_unit hrfl2_norm hnorm1 h21 with h2_eq | h2_eq
          · have hinv := congrArg (Dynamics.planarNormRefl τ) h2_eq
            rw [Dynamics.planarNormRefl_planarNormRefl hτ, hneg1] at hinv
            exact hdet_u12 (by rw [hinv, Dynamics.planarDet_apply]; simp; ring)
          · have hinv := congrArg (Dynamics.planarNormRefl τ) h2_eq
            rw [Dynamics.planarNormRefl_planarNormRefl hτ, Dynamics.planarNormRefl_neg,
              hneg1, neg_neg] at hinv
            exact hdet_u12 (by rw [hinv, Dynamics.planarDet_self])
        · rcases col_unit hrfl2_norm hnorm2 h22 with hpos2 | hneg2
          · exact not_para_u2 hpos2
          · have hdot1 : Dynamics.planarDot u₁ τ = 0 := by
              have h := planarDot_planarNormRefl_self hτ (v₁ := u₁)
              rw [hneg1] at h; simp only [Dynamics.planarDot_apply, Prod.fst_neg,
                Prod.snd_neg] at h ⊢; linarith
            have hdot2 : Dynamics.planarDot u₂ τ = 0 := by
              have h := planarDot_planarNormRefl_self hτ (v₁ := u₂)
              rw [hneg2] at h; simp only [Dynamics.planarDot_apply, Prod.fst_neg,
                Prod.snd_neg] at h ⊢; linarith
            simp only [Dynamics.planarDot_apply, Dynamics.planarDet_apply] at hdot1 hdot2 hdet_u12
            exact hτ (Prod.ext
              ((mul_eq_zero.mp (show (u₁.1 * u₂.2 - u₁.2 * u₂.1) * τ.1 = 0 by
                linear_combination u₂.2 * hdot1 - u₁.2 * hdot2)).resolve_left hdet_u12)
              ((mul_eq_zero.mp (show (u₁.1 * u₂.2 - u₁.2 * u₂.1) * τ.2 = 0 by
                linear_combination -u₂.1 * hdot1 + u₁.1 * hdot2)).resolve_left hdet_u12))
    · rcases col_unit hrfl1_norm hnorm2 h2 with hpos2 | hneg2
      · have hdot := planarDot_planarNormRefl_self hτ (v₁ := u₁)
        rw [hpos2] at hdot
        simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at hdot ⊢; linarith
      · exfalso
        have hdot_sum : Dynamics.planarDot τ (u₁ + u₂) = 0 := by
          have hdot := planarDot_planarNormRefl_self hτ (v₁ := u₁)
          rw [hneg2] at hdot
          simp only [Dynamics.planarDot_apply, Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
            Prod.snd_add] at hdot ⊢
          linarith
        have hr1 := nephroidSignedSeg₁_pos hq
        have hr2 := nephroidSignedSeg₂_pos hq
        have hq1_mem : nephroidParam t₁ ∈ nephroidHalfRegion :=
          nephroidParam_mem_halfRegion ⟨hq.1.le, (lt_trans hq.2.1 hq.2.2.1).le⟩
        have hq2_mem : nephroidParam t₂ ∈ nephroidHalfRegion :=
          nephroidParam_mem_halfRegion ⟨(lt_trans hq.1 hq.2.1).le, hq.2.2.1.le⟩
        let lam : ℝ :=
          nephroidSignedSeg₁ t₁ t₂ / (nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂)
        let q := (1 - lam) • nephroidParam t₁ + lam • nephroidParam t₂
        have hq_mem : q ∈ nephroidHalfRegion := convex_nephroidHalfRegion hq1_mem hq2_mem
          (by
            dsimp only [lam]
            rw [sub_nonneg]
            exact div_le_one_of_le₀ (by linarith) (by positivity))
          (by positivity) (by ring)
        have hq_sub : q - P = -(nephroidSignedSeg₁ t₁ t₂ * nephroidSignedSeg₂ t₁ t₂ /
            (nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂)) • (u₁ - u₂) := by
          have h1 : nephroidParam t₁ - P = (-nephroidSignedSeg₁ t₁ t₂) • u₁ := by
            rw [hu1_eq, neg_smul]; abel
          have h2 : nephroidParam t₂ - P = nephroidSignedSeg₂ t₁ t₂ • u₂ := by
            rw [hu2_eq]; abel
          have hsplit : q - P =
              (1 - lam) • (nephroidParam t₁ - P) + lam • (nephroidParam t₂ - P) := by
            dsimp [q]; ext <;> simp <;> ring
          rw [hsplit, h1, h2]
          have hden : nephroidSignedSeg₁ t₁ t₂ + nephroidSignedSeg₂ t₁ t₂ ≠ 0 := by linarith
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul, lam] <;> field_simp [hden] <;> ring
        have hdet_q : Dynamics.planarDet τ (q - P) = 0 := by
          rw [hq_sub, planarDet_smul_right]
          have hdet_sub : Dynamics.planarDet τ (u₁ - u₂) = 0 := by
            have hperp : (u₁.1 + u₂.1) * (u₁.1 - u₂.1) +
                (u₁.2 + u₂.2) * (u₁.2 - u₂.2) = 0 := by
              simp only [Dynamics.planarNormSq_apply] at hnorm1 hnorm2; linarith
            simp only [Dynamics.planarDot_apply, Prod.fst_add, Prod.snd_add] at hdot_sum
            have h0 : (u₁.1 + u₂.1) * Dynamics.planarDet τ (u₁ - u₂) = 0 := by
              simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub]
              linear_combination (u₁.2 - u₂.2) * hdot_sum - τ.2 * hperp
            have h1 : (u₁.2 + u₂.2) * Dynamics.planarDet τ (u₁ - u₂) = 0 := by
              simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub]
              linear_combination -(u₁.1 - u₂.1) * hdot_sum + τ.1 * hperp
            rcases ne_or_eq (u₁.1 + u₂.1) 0 with h | h
            · exact (mul_eq_zero.mp h0).resolve_left h
            · exact (mul_eq_zero.mp h1).resolve_left fun h2 ↦ hu_sum_ne (Prod.ext h h2)
          rw [hdet_sub, mul_zero]
        exact henc q hq_mem hdet_q
  · rintro ⟨hτ, hdot_sub⟩
    set s := u₁ + u₂
    have hperp : s.1 * (u₁.1 - u₂.1) + s.2 * (u₁.2 - u₂.2) = 0 := by
      simp only [s, Prod.fst_add, Prod.snd_add]
      simp only [Dynamics.planarNormSq_apply] at hnorm1 hnorm2; linarith
    have hdet_sum : Dynamics.planarDet s τ = 0 := by
      simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at hdot_sub
      have h0 : (u₁.1 - u₂.1) * Dynamics.planarDet s τ = 0 := by
        simp only [Dynamics.planarDet_apply]; linear_combination -s.2 * hdot_sub + τ.2 * hperp
      have h1 : (u₁.2 - u₂.2) * Dynamics.planarDet s τ = 0 := by
        simp only [Dynamics.planarDet_apply]; linear_combination s.1 * hdot_sub - τ.1 * hperp
      rcases ne_or_eq (u₁.1 - u₂.1) 0 with h | h
      · exact (mul_eq_zero.mp h0).resolve_left h
      · exact (mul_eq_zero.mp h1).resolve_left fun h2 ↦ hu_sub_ne (Prod.ext h h2)
    let c := Dynamics.planarDot s τ / Dynamics.planarNormSq s
    have hτ_eq : τ = c • s := by
      have hns : Dynamics.planarNormSq s ≠ 0 :=
        Dynamics.planarNormSq_eq_zero_iff.not.mpr hu_sum_ne
      simp only [Dynamics.planarNormSq_apply] at hns
      simp only [Dynamics.planarDet_apply] at hdet_sum
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarNormSq_apply,
        Dynamics.planarDot_apply, c] <;> field_simp [hns]
      · linear_combination -s.2 * hdet_sum
      · linear_combination s.1 * hdet_sum
    have hc_ne : c ≠ 0 := fun hc0 ↦ hτ (by rw [hτ_eq, hc0, zero_smul])
    refine ⟨⟨hτ, fun v₁ hv₁ ↦ ?_⟩, fun q hq_reg ↦ ?_⟩
    · rcases (htan_iff v₁).mp hv₁ with ⟨hv1_ne, hdet1 | hdet2⟩
      · have hrefl : Dynamics.planarNormRefl τ v₁ = Dynamics.planarDot u₁ v₁ • u₂ := by
          rw [hτ_eq, planarNormRefl_smul_left hc_ne]
          conv_lhs => rw [col_unit_vec hnorm1 hdet1]
          rw [Dynamics.planarNormRefl_smul, refl_sum_u1]
        rw [hrefl]
        exact (htan_iff _).mpr ⟨hrefl ▸ planarNormRefl_ne_zero hτ hv1_ne,
          Or.inr (by rw [planarDet_smul_right, Dynamics.planarDet_self, mul_zero])⟩
      · have hrefl : Dynamics.planarNormRefl τ v₁ = Dynamics.planarDot u₂ v₁ • u₁ := by
          rw [hτ_eq, planarNormRefl_smul_left hc_ne]
          conv_lhs => rw [col_unit_vec hnorm2 hdet2]
          rw [Dynamics.planarNormRefl_smul, refl_sum_u2]
        rw [hrefl]
        exact (htan_iff _).mpr ⟨hrefl ▸ planarNormRefl_ne_zero hτ hv1_ne,
          Or.inl (by rw [planarDet_smul_right, Dynamics.planarDet_self, mul_zero])⟩
    · rw [hτ_eq, planarDet_smul_left]
      exact mul_ne_zero hc_ne (planarDet_nephroidUnitTangent_sum_sub_neg hP hq_reg).1.ne

/-- **Enclosing caustic equivalence for `nephroidParam` on `(-π/2, π/2)`**: at
`P ∈ nephroidExteriorUpper` with `(t₁, t₂) = nephroidUpperInv P`, `τ` is an enclosing billiard
tangent for `nephroidParam` on `(-π/2, π/2)` iff `τ ≠ 0` and
`τ ⟂ nephroidUnitTangent t₁ - nephroidUnitTangent t₂`. -/
theorem isBilliardCausticAt_nephroidParam_enclosing_iff {P : ℝ × ℝ}
    (hP : P ∈ nephroidExteriorUpper) (τ : ℝ × ℝ) :
    (IsBilliardCausticAt nephroidParam (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) P τ ∧
        ∀ q ∈ nephroidHalfRegion, Dynamics.planarDet τ (q - P) ≠ 0) ↔
      (τ ≠ 0 ∧ Dynamics.planarDot τ
        (nephroidUnitTangent (nephroidUpperInv P).1 -
          nephroidUnitTangent (nephroidUpperInv P).2) = 0) := by
  have htan : ∀ w : ℝ × ℝ,
      IsTangentToCurve nephroidParam (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) P w ↔
        IsTangentToCurve nephroidHalfClosedCurve Set.univ P w := fun w ↦
    (isTangentToCurve_nephroid_halfClosed_iff_param hP w).symm
  rw [← isBilliardCausticAt_nephroid_enclosing_iff hP τ]
  simp only [isBilliardCausticAt_iff, htan]

end EnclosingCaustic

end Papers.arxiv_2608_07603

end
