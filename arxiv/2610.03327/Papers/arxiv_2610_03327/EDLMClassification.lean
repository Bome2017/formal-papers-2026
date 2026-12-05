module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Mathlib.Topology.Perfect
public import Papers.arxiv_2610_03327.CircleRealization
public import Papers.arxiv_2610_03327.CircleBlowUpConj

/-!
# Kneading Classification and Symbolic Identification for Expansive Decreasing Lorenz Maps

This module proves, in Lean with standard axioms, the kneading-pair classification of topologically
expansive decreasing Lorenz maps, the Cantor-set topology of
$K = \mathbb{S}^1 \setminus \bigcup_{n \ge 0} m_{-2}^{-n}((A, B))$ when $A < B$, and the symbolic
characterization of $\Omega(f) = \Omega(k_-, k_+)$ and its two-to-one precritical fibers.

## Main declarations

* `Papers.arxiv_2610_03327.exists_strictMono_homeomorph_of_same_kneading`,
  `Papers.arxiv_2610_03327.exists_orderHomeomorph_of_same_kneading`,
  `Papers.arxiv_2610_03327.exists_Icc_orderIso_of_same_kneading`
* `Papers.arxiv_2610_03327.edlm_kneading_classification`,
  `Papers.arxiv_2610_03327.edlm_kneading_classification_explicit`
* `Papers.arxiv_2610_03327.circleCollapsedComplement`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.cantorSet_circleCollapsedComplement`
* `Papers.arxiv_2610_03327.edlm_kneadingSpace_and_same_point_iff`

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.1 and Section 3.4 (lines
    1608–1643): uniqueness and kneading classification theorems.
  - Section 1.1 and Section 3.4 (lines 1646–1705): `circleCollapsedComplement`
    Cantor-set structure and `edlm_kneadingSpace_and_same_point_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Increasing homeomorphism uniqueness and kneading classification -/

private theorem blowUpUnitCollapse_leftSection {f : ℝ → ℝ} {c x : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c) (hx : x ∈ Icc 0 1) :
    blowUpLeft f c x / blowUpLength f c ∈ Icc 0 1 ∧
      blowUpUnitCollapse f c (blowUpLeft f c x / blowUpLength f c) = x :=
  ⟨⟨div_nonneg (hf.blowUpLeft_mem_Icc hx).1 hf.blowUpLength_pos.le,
    (div_le_one hf.blowUpLength_pos).mpr (hf.blowUpLeft_mem_Icc hx).2⟩, by
    rw [blowUpUnitCollapse_apply, mul_div_cancel₀ _ hf.blowUpLength_pos.ne']
    exact hf.blowUpCollapse_eq_of_mem_Icc hx
      ⟨le_rfl, hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight x⟩⟩
private theorem blowUpUnitCollapse_rightSection {f : ℝ → ℝ} {c x : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c) (hx : x ∈ Icc 0 1) :
    blowUpRight f c x / blowUpLength f c ∈ Icc 0 1 ∧
      blowUpUnitCollapse f c (blowUpRight f c x / blowUpLength f c) = x :=
  ⟨⟨div_nonneg (hf.blowUpRight_mem_Icc hx).1 hf.blowUpLength_pos.le,
    (div_le_one hf.blowUpLength_pos).mpr (hf.blowUpRight_mem_Icc hx).2⟩, by
    rw [blowUpUnitCollapse_apply, mul_div_cancel₀ _ hf.blowUpLength_pos.ne']
    exact hf.blowUpCollapse_eq_of_mem_Icc hx
      ⟨hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight x, le_rfl⟩⟩
private theorem blowUpUnitCollapse_of_eq_full {f : ℝ → ℝ} {c u : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (hu : u ∈ Icc 0 1) :
    blowUpUnitCollapse f c u = u := by
  classical
  rw [blowUpUnitCollapse_apply, blowUpLength_of_eq_full hfull, one_mul, blowUpCollapse_def,
    ite_eq_left hfull, min_eq_right hu.2, max_eq_right hu.1]
private theorem nonfull_left_lift_collapse {f : ℝ → ℝ} {c u : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero))
    (hu : u ∈ Ico 0 (blowUpLeft f c c / blowUpLength f c)) :
    blowUpCircleLift f c u ∈ Icc 0 1 ∧
      blowUpUnitCollapse f c (blowUpCircleLift f c u) = f (blowUpUnitCollapse f c u) := by
  have hD := hf.isDecreasingLorenzMap; have hL_pos := hf.blowUpLength_pos
  have hl := hf.blowUpCircleLift_of_ne_full_mem_Icc hfull
    ⟨hu.1, hu.2.le.trans (blowUpUnitCollapse_leftSection hf hD.c_mem_Icc).1.2⟩
  dsimp only at hl; rw [ite_eq_left hu.2.le] at hl
  have hmul : blowUpLength f c * blowUpCircleLift f c u =
      blowUpExtLeft f c (blowUpLength f c * u) := by
    rw [hl, blowUpExtLeft_of_ne_full hfull]; ring
  have hLu : blowUpLength f c * u ∈ Ico 0 (blowUpLeft f c c) :=
    ⟨mul_nonneg hL_pos.le hu.1, mul_comm u _ ▸ (lt_div_iff₀ hL_pos).mp hu.2⟩
  refine ⟨⟨nonneg_of_mul_nonneg_right (by
      rw [hmul, blowUpExtLeft_of_ne_full hfull]
      nlinarith [hLu.2, hD.blowUpExtLeft_self_eq_blowUpRight_limLeft hfull,
        (hf.blowUpRight_mem_Icc hD.limLeft_mem_Icc).1, blowUpGamma_pos f c]) hL_pos,
    by rw [hl]; linarith [mul_nonneg (blowUpGamma_pos f c).le hu.1]⟩, ?_⟩
  rw [blowUpUnitCollapse_apply, hmul, hf.blowUpCollapse_comp_extBranches.1 _ hLu,
    ← blowUpUnitCollapse_apply]
private theorem nonfull_right_lift_collapse {f : ℝ → ℝ} {c u : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero))
    (hu : u ∈ Ioc (blowUpRight f c c / blowUpLength f c) 1) :
    blowUpCircleLift f c u + 1 ∈ Icc 0 1 ∧
      blowUpUnitCollapse f c (blowUpCircleLift f c u + 1) = f (blowUpUnitCollapse f c u) := by
  have hD := hf.isDecreasingLorenzMap; have hL_pos := hf.blowUpLength_pos
  have huNeg : ¬ u ≤ blowUpLeft f c c / blowUpLength f c := not_le_of_gt <|
    (div_le_div_of_nonneg_right (hD.blowUpLeft_le_blowUpRight c) hL_pos.le).trans_lt hu.1
  have hl := hf.blowUpCircleLift_of_ne_full_mem_Icc hfull
    ⟨(blowUpUnitCollapse_rightSection hf hD.c_mem_Icc).1.1.trans hu.1.le, hu.2⟩
  dsimp only at hl; rw [ite_eq_right huNeg, ite_eq_right (not_le_of_gt hu.1)] at hl
  have hl1 : blowUpCircleLift f c u + 1 = blowUpGamma f c * (1 - u) := by linarith
  have hmul : blowUpLength f c * (blowUpCircleLift f c u + 1) =
      blowUpExtRight f c (blowUpLength f c * u) := by
    rw [hl1, blowUpExtRight_of_ne_full hfull]; ring
  have hLu : blowUpLength f c * u ∈ Ioc (blowUpRight f c c) (blowUpLength f c) :=
    ⟨mul_comm u _ ▸ (div_lt_iff₀ hL_pos).mp hu.1, mul_le_of_le_one_right hL_pos.le hu.2⟩
  refine ⟨⟨by rw [hl1]; exact mul_nonneg (blowUpGamma_pos f c).le (sub_nonneg.mpr hu.2),
    (mul_le_iff_le_one_right hL_pos).mp (by
      rw [hmul, blowUpExtRight_of_ne_full hfull]
      nlinarith [hLu.1, hD.blowUpExtRight_self_eq_blowUpLeft_limRight hfull,
        (hf.blowUpLeft_mem_Icc hD.limRight_mem_Icc).2, blowUpGamma_pos f c])⟩, ?_⟩
  rw [blowUpUnitCollapse_apply, hmul, hf.blowUpCollapse_comp_extBranches.2.2.1 _ hLu,
    ← blowUpUnitCollapse_apply]

/-- **Global increasing homeomorphism conjugacy for maps with the same kneading pair**:
maps $(f, c_f)$ and $(g, c_g)$ with the same kneading pair admit a strictly increasing
homeomorphism $h : \mathbb{R} \simeq_t \mathbb{R}$ fixing $0$ and $1$, mapping $c_f \mapsto c_g$,
conjugating $f$ to $g$ on $[0, 1] \setminus \{c_f\}$, and matching $h(f(c_f\pm)) = g(c_g\pm)$. -/
theorem exists_strictMono_homeomorph_of_same_kneading {f g : ℝ → ℝ} {c_f c_g : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c_f) (hg : IsExpansiveDecreasingLorenzMap g c_g)
    (hkNeg : kneadingNeg f c_f = kneadingNeg g c_g)
    (hkPos : kneadingPos f c_f = kneadingPos g c_g) :
    ∃ h : ℝ ≃ₜ ℝ, StrictMono h ∧ h 0 = 0 ∧ h 1 = 1 ∧ BijOn h (Icc 0 1) (Icc 0 1) ∧
      h c_f = c_g ∧ (∀ x ∈ Icc 0 1, x ≠ c_f → h (f x) = g (h x)) ∧
      h (limLeft f c_f) = limLeft g c_g ∧ h (limRight f c_f) = limRight g c_g := by
  let ef := StrictMono.orderIsoOfSurjective _ hf.strictMono_blowUpConjLift
    hf.bijective_blowUpConjLift.2
  let eg := StrictMono.orderIsoOfSurjective _ hg.strictMono_blowUpConjLift
    hg.bijective_blowUpConjLift.2
  let H : ℝ ≃o ℝ := ef.trans eg.symm
  have hΦg_H (u : ℝ) : blowUpConjLift g c_g (H u) = blowUpConjLift f c_f u := eg.apply_symm_apply _
  have hH_eq {a b : ℝ} (h : blowUpConjLift f c_f a = blowUpConjLift g c_g b) : H a = b :=
    hg.strictMono_blowUpConjLift.injective ((hΦg_H _).trans h)
  have hH_zero : H 0 = 0 := hH_eq (hf.blowUpConjLift_zero.trans hg.blowUpConjLift_zero.symm)
  have hH_one : H 1 = 1 := hH_eq (hf.blowUpConjLift_one.trans hg.blowUpConjLift_one.symm)
  have hH_add_one (u : ℝ) : H (u + 1) = H u + 1 :=
    hH_eq (by rw [hf.blowUpConjLift_add_one, hg.blowUpConjLift_add_one, hΦg_H])
  have hH_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : H u ∈ Icc (0 : ℝ) 1 :=
    ⟨hH_zero ▸ H.monotone hu.1, hH_one ▸ H.monotone hu.2⟩
  have hH_symm_Icc {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : H.symm w ∈ Icc (0 : ℝ) 1 :=
    ⟨(H.symm_apply_eq.mpr hH_zero.symm) ▸ H.symm.monotone hw.1,
      (H.symm_apply_eq.mpr hH_one.symm) ▸ H.symm.monotone hw.2⟩
  have hH_lift (u : ℝ) : H (blowUpCircleLift f c_f u) = blowUpCircleLift g c_g (H u) :=
    hH_eq (by rw [hf.blowUpConjLift_blowUpCircleLift, hg.blowUpConjLift_blowUpCircleLift, hΦg_H])
  have hpair := congrArg₂ Prod.mk hkNeg hkPos
  have hfib_eq {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1) :
      blowUpUnitCollapse f c_f u₁ = blowUpUnitCollapse f c_f u₂ ↔
        blowUpUnitCollapse g c_g (H u₁) = blowUpUnitCollapse g c_g (H u₂) := by
    by_cases hfull : (kneadingNeg f c_f, kneadingPos f c_f) = (ellZero, rZero)
    · rw [blowUpUnitCollapse_of_eq_full hfull hu₁, blowUpUnitCollapse_of_eq_full hfull hu₂,
        blowUpUnitCollapse_of_eq_full (hpair ▸ hfull) (hH_Icc hu₁),
        blowUpUnitCollapse_of_eq_full (hpair ▸ hfull) (hH_Icc hu₂)]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ H.injective h⟩
    · rw [hf.blowUpUnitCollapse_eq_iff_cantorMooreQuotient_eq hfull hu₁ hu₂,
        hg.blowUpUnitCollapse_eq_iff_cantorMooreQuotient_eq (hpair ▸ hfull)
          (hH_Icc hu₁) (hH_Icc hu₂), hΦg_H, hΦg_H, hkNeg, hkPos]
  let sf : ℝ → ℝ := fun x ↦ blowUpLeft f c_f x / blowUpLength f c_f
  let hFun : ℝ → ℝ := fun x ↦
    if x < 0 then x else if 1 < x then x else blowUpUnitCollapse g c_g (H (sf x))
  have hhFun_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      hFun x = blowUpUnitCollapse g c_g (H (sf x)) := by
    dsimp [hFun]; rw [ite_eq_right (not_lt_of_ge hx.1), ite_eq_right (not_lt_of_ge hx.2)]
  have hhFun_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : hFun x ∈ Icc (0 : ℝ) 1 :=
    (hhFun_Icc hx).symm ▸ blowUpCollapse_mem_Icc g c_g _
  have hhFun_factor {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      hFun (blowUpUnitCollapse f c_f u) = blowUpUnitCollapse g c_g (H u) := by
    have hx01 : blowUpUnitCollapse f c_f u ∈ Icc (0 : ℝ) 1 := blowUpCollapse_mem_Icc f c_f _
    exact (hhFun_Icc hx01).trans ((hfib_eq (blowUpUnitCollapse_leftSection hf hx01).1 hu).mp
      (blowUpUnitCollapse_leftSection hf hx01).2)
  have hhFun_zero : hFun 0 = 0 := by
    simpa [blowUpUnitCollapse_apply, hf.blowUpCollapse_zero, hH_zero, hg.blowUpCollapse_zero]
      using hhFun_factor (u := 0) ⟨le_rfl, zero_le_one⟩
  have hhFun_one : hFun 1 = 1 := by
    simpa [blowUpUnitCollapse_apply, hf.blowUpCollapse_blowUpLength, hH_one,
      hg.blowUpCollapse_blowUpLength] using hhFun_factor (u := 1) ⟨zero_le_one, le_rfl⟩
  have hhFun_sm01 : StrictMonoOn hFun (Icc (0 : ℝ) 1) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    rw [hhFun_Icc hx₁, hhFun_Icc hx₂]
    have hsf_lt : sf x₁ < sf x₂ := div_lt_div_of_pos_right
      ((hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight x₁).trans_lt
        (hf.blowUpRight_lt_blowUpLeft_of_lt hx₁ hx₂ hlt)) hf.blowUpLength_pos
    refine lt_of_le_of_ne (monotone_blowUpCollapse g c_g
      (mul_le_mul_of_nonneg_left (H.strictMono hsf_lt).le hg.blowUpLength_pos.le)) fun heq ↦
        hlt.ne ?_
    have hcoll := (hfib_eq (blowUpUnitCollapse_leftSection hf hx₁).1
      (blowUpUnitCollapse_leftSection hf hx₂).1).mpr heq
    rwa [(blowUpUnitCollapse_leftSection hf hx₁).2,
      (blowUpUnitCollapse_leftSection hf hx₂).2] at hcoll
  have hh_lt0 {x : ℝ} (hx : x < 0) : hFun x = x := by dsimp [hFun]; rw [ite_eq_left hx]
  have hh_gt1 {x : ℝ} (hx : 1 < x) : hFun x = x := by
    dsimp [hFun]; rw [ite_eq_right (not_lt_of_ge (zero_le_one.trans hx.le)), ite_eq_left hx]
  have hhFun_sm : StrictMono hFun := fun a b hab ↦ by
    rcases lt_or_ge a 0 with ha0 | ha0
    · rcases lt_or_ge b 0 with hb0 | hb0
      · rwa [hh_lt0 ha0, hh_lt0 hb0]
      · rcases lt_or_ge 1 b with hb1 | hb1
        · linarith [hh_lt0 ha0, hh_gt1 hb1]
        · linarith [hh_lt0 ha0, (hhFun_mem ⟨hb0, hb1⟩).1]
    · rcases lt_or_ge 1 a with ha1 | ha1
      · rwa [hh_gt1 ha1, hh_gt1 (ha1.trans hab)]
      · rcases lt_or_ge 1 b with hb1 | hb1
        · linarith [(hhFun_mem ⟨ha0, ha1⟩).2, hh_gt1 hb1]
        · exact hhFun_sm01 ⟨ha0, ha1⟩ ⟨ha0.trans hab.le, hb1⟩ hab
  have hhFun_surj : Surjective hFun := fun y ↦ by
    rcases lt_or_ge y 0 with hy0 | hy0; · exact ⟨y, hh_lt0 hy0⟩
    rcases lt_or_ge 1 y with hy1 | hy1; · exact ⟨y, hh_gt1 hy1⟩
    obtain ⟨hw01, hw_coll⟩ := blowUpUnitCollapse_leftSection hg ⟨hy0, hy1⟩
    exact ⟨blowUpUnitCollapse f c_f (H.symm _),
      by rw [hhFun_factor (hH_symm_Icc hw01), H.apply_symm_apply, hw_coll]⟩
  let h : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective hFun hhFun_sm hhFun_surj).toHomeomorph
  have hbij01 : BijOn h (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    ⟨fun _ hx ↦ hhFun_mem hx, h.injective.injOn, fun y hy ↦
      let ⟨x, hx⟩ := hhFun_surj y
      ⟨x, ⟨hhFun_sm.le_iff_le.mp (by rw [hhFun_zero, hx]; exact hy.1),
        hhFun_sm.le_iff_le.mp (by rw [hhFun_one, hx]; exact hy.2)⟩, hx⟩⟩
  suffices hconj : hFun c_f = c_g ∧
      (∀ x ∈ Icc (0 : ℝ) 1, x ≠ c_f → hFun (f x) = g (hFun x)) ∧
      hFun (limLeft f c_f) = limLeft g c_g ∧ hFun (limRight f c_f) = limRight g c_g from
    ⟨h, hhFun_sm, hhFun_zero, hhFun_one, hbij01, hconj.1, hconj.2.1, hconj.2.2.1, hconj.2.2.2⟩
  by_cases hfull : (kneadingNeg f c_f, kneadingPos f c_f) = (ellZero, rZero)
  · have hg_full : (kneadingNeg g c_g, kneadingPos g c_g) = (ellZero, rZero) := hpair ▸ hfull
    have hH_cf : H c_f = c_g := hH_eq ((hf.blowUpConjLift_self_of_eq_full hfull).trans
      (hg.blowUpConjLift_self_of_eq_full hg_full).symm)
    have hh_eq_H {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : hFun z = H z :=
      (congr_arg hFun (blowUpUnitCollapse_of_eq_full hfull hz).symm).trans
        ((hhFun_factor hz).trans (blowUpUnitCollapse_of_eq_full hg_full (hH_Icc hz)))
    refine ⟨(hh_eq_H hf.isDecreasingLorenzMap.c_mem_Icc).trans hH_cf, fun x hx hxc ↦ ?_,
      by rw [(hf.limLeft_and_limRight_of_eq_full hfull).1,
        (hg.limLeft_and_limRight_of_eq_full hg_full).1, hhFun_zero],
      by rw [(hf.limLeft_and_limRight_of_eq_full hfull).2,
        (hg.limLeft_and_limRight_of_eq_full hg_full).2, hhFun_one]⟩
    have hHx_ne : H x ≠ c_g := fun he ↦ hxc (H.injective (he.trans hH_cf.symm))
    rw [hh_eq_H (hf.isDecreasingLorenzMap.mapsTo hx), hh_eq_H hx]
    exact hH_eq (by
      rw [hf.blowUpConjLift_apply_eq_negDoublingMap_of_eq_full hfull hx hxc,
        hg.blowUpConjLift_apply_eq_negDoublingMap_of_eq_full hg_full (hH_Icc hx) hHx_ne, hΦg_H])
  · have hg_full : (kneadingNeg g c_g, kneadingPos g c_g) ≠ (ellZero, rZero) := hpair ▸ hfull
    have hDf := hf.isDecreasingLorenzMap; have hDg := hg.isDecreasingLorenzMap
    have hH_uNeg : H (sf c_f) = blowUpLeft g c_g c_g / blowUpLength g c_g := hH_eq (by
      rw [hf.blowUpConjLift_blowUpLeft_self_div hfull, hkNeg,
        hg.blowUpConjLift_blowUpLeft_self_div hg_full])
    have hH_uPos : H (blowUpRight f c_f c_f / blowUpLength f c_f) =
        blowUpRight g c_g c_g / blowUpLength g c_g := hH_eq (by
      rw [hf.blowUpConjLift_blowUpRight_self_div hfull, hkPos,
        hg.blowUpConjLift_blowUpRight_self_div hg_full])
    refine ⟨(hhFun_Icc hDf.c_mem_Icc).trans
        (hH_uNeg ▸ (blowUpUnitCollapse_leftSection hg hDg.c_mem_Icc).2), fun x hx hxc ↦ ?_, ?_, ?_⟩
    · obtain ⟨hsf01, hsf_coll⟩ := blowUpUnitCollapse_leftSection hf hx
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have hsf_lt : sf x < sf c_f := div_lt_div_of_pos_right
          ((hDf.blowUpLeft_le_blowUpRight x).trans_lt
            (hf.blowUpRight_lt_blowUpLeft_of_lt hx hDf.c_mem_Icc hlt)) hf.blowUpLength_pos
        obtain ⟨hf_mem, hf_br⟩ := nonfull_left_lift_collapse hf hfull ⟨hsf01.1, hsf_lt⟩
        obtain ⟨_, hg_br⟩ := nonfull_left_lift_collapse hg hg_full
          ⟨(hH_Icc hsf01).1, hH_uNeg ▸ H.strictMono hsf_lt⟩
        rw [← hsf_coll, ← hf_br, hhFun_factor hf_mem, hH_lift, hg_br, hhFun_factor hsf01]
      · have hsf_gt : blowUpRight f c_f c_f / blowUpLength f c_f < sf x := div_lt_div_of_pos_right
          (hf.blowUpRight_lt_blowUpLeft_of_lt hDf.c_mem_Icc hx hgt) hf.blowUpLength_pos
        obtain ⟨hf_mem, hf_br⟩ := nonfull_right_lift_collapse hf hfull ⟨hsf_gt, hsf01.2⟩
        obtain ⟨_, hg_br⟩ := nonfull_right_lift_collapse hg hg_full
          ⟨hH_uPos ▸ H.strictMono hsf_gt, (hH_Icc hsf01).2⟩
        rw [← hsf_coll, ← hf_br, hhFun_factor hf_mem, hH_add_one, hH_lift, hg_br,
          hhFun_factor hsf01]
    · obtain ⟨huL01, huL_coll⟩ := blowUpUnitCollapse_rightSection hf hDf.limLeft_mem_Icc
      rw [← huL_coll, hhFun_factor huL01, hH_eq
        ((hf.blowUpConjLift_blowUpRight_div hfull hDf.limLeft_mem_Icc).trans <| by
          rw [hDf.upperItinerary_limLeft_eq_shift_kneadingNeg, hkNeg,
            ← hDg.upperItinerary_limLeft_eq_shift_kneadingNeg,
            hg.blowUpConjLift_blowUpRight_div hg_full hDg.limLeft_mem_Icc]),
        (blowUpUnitCollapse_rightSection hg hDg.limLeft_mem_Icc).2]
    · rw [hhFun_Icc hDf.limRight_mem_Icc, hH_eq
        ((hf.blowUpConjLift_blowUpLeft_div hfull hDf.limRight_mem_Icc).trans <| by
          rw [hDf.lowerItinerary_limRight_eq_shift_kneadingPos, hkPos,
            ← hDg.lowerItinerary_limRight_eq_shift_kneadingPos,
            hg.blowUpConjLift_blowUpLeft_div hg_full hDg.limRight_mem_Icc]),
        (blowUpUnitCollapse_leftSection hg hDg.limRight_mem_Icc).2]

/-- **Uniqueness of expansive decreasing Lorenz maps up to increasing homeomorphism on $[0, 1]$**:
maps $(f, c_f)$ and $(g, c_g)$ with the same kneading pair admit an increasing homeomorphism
$h : [0, 1] \to [0, 1]$ sending $c_f \mapsto c_g$, conjugating $f$ to $g$ off $c_f$, and matching
one-sided critical limits. -/
theorem exists_orderHomeomorph_of_same_kneading {f g : ℝ → ℝ} {c_f c_g : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c_f) (hg : IsExpansiveDecreasingLorenzMap g c_g)
    (hkNeg : kneadingNeg f c_f = kneadingNeg g c_g)
    (hkPos : kneadingPos f c_f = kneadingPos g c_g) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧ StrictMonoOn h (Icc 0 1) ∧
      BijOn h (Icc 0 1) (Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧ h c_f = c_g ∧
      (∀ x ∈ Icc 0 1, x ≠ c_f → h (f x) = g (h x)) ∧
      h (limLeft f c_f) = limLeft g c_g ∧ h (limRight f c_f) = limRight g c_g :=
  let ⟨h, hsm, h0, h1, hbij, hc, hbr, hL, hR⟩ :=
    exists_strictMono_homeomorph_of_same_kneading hf hg hkNeg hkPos
  ⟨⇑h, h.continuous.continuousOn, hsm.strictMonoOn _, hbij, h0, h1, hc, hbr, hL, hR⟩

/-- Bundled `OrderIso` / homeomorphism on `Icc (0 : ℝ) 1` conjugating two topologically expansive
decreasing Lorenz maps with the same kneading pair off their critical points. -/
theorem exists_Icc_orderIso_of_same_kneading {f g : ℝ → ℝ} {c_f c_g : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c_f) (hg : IsExpansiveDecreasingLorenzMap g c_g)
    (hkNeg : kneadingNeg f c_f = kneadingNeg g c_g)
    (hkPos : kneadingPos f c_f = kneadingPos g c_g) :
    ∃ e : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1, Continuous e ∧ Continuous e.symm ∧
      (e ⟨c_f, hf.isDecreasingLorenzMap.c_mem_Icc⟩ : ℝ) = c_g ∧
      (∀ x : Icc (0 : ℝ) 1, (x : ℝ) ≠ c_f →
        (e ⟨f x, hf.isDecreasingLorenzMap.mapsTo x.2⟩ : ℝ) = g (e x)) ∧
      (e ⟨limLeft f c_f, hf.isDecreasingLorenzMap.limLeft_mem_Icc⟩ : ℝ) = limLeft g c_g ∧
      (e ⟨limRight f c_f, hf.isDecreasingLorenzMap.limRight_mem_Icc⟩ : ℝ) = limRight g c_g := by
  obtain ⟨h, hsm, _, _, hbij, hc, hbr, hL, hR⟩ :=
    exists_strictMono_homeomorph_of_same_kneading hf hg hkNeg hkPos
  let e : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective
    (fun x : Icc (0 : ℝ) 1 ↦ (⟨h x.1, hbij.mapsTo x.2⟩ : Icc (0 : ℝ) 1))
    (fun _ _ hxy ↦ Subtype.mk_lt_mk.mpr (hsm (Subtype.mk_lt_mk.mp hxy)))
    (fun y ↦ let ⟨x, hx, hxy⟩ := hbij.surjOn y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  exact ⟨e, e.toHomeomorph.continuous, e.toHomeomorph.continuous_symm,
    hc, fun x hxc ↦ hbr x.1 x.2 hxc, hL, hR⟩

/-- **Kneading classification of topologically expansive decreasing Lorenz maps**:
necessity of decreasing-admissibility, realization of every decreasing-admissible kneading pair,
and uniqueness up to an increasing homeomorphism of $[0, 1]$ sending $c_f$ to $c_g$. -/
theorem edlm_kneading_classification :
    (∀ {f : ℝ → ℝ} {c : ℝ}, IsExpansiveDecreasingLorenzMap f c →
      IsDecreasingAdmissible (kneadingNeg f c) (kneadingPos f c)) ∧
    (∀ {kNeg kPos : ℕ → Sym}, IsDecreasingAdmissible kNeg kPos →
      ∃ (f : ℝ → ℝ) (c : ℝ), IsExpansiveDecreasingLorenzMap f c ∧
        kneadingNeg f c = kNeg ∧ kneadingPos f c = kPos) ∧
    (∀ {f g : ℝ → ℝ} {c_f c_g : ℝ},
      IsExpansiveDecreasingLorenzMap f c_f → IsExpansiveDecreasingLorenzMap g c_g →
      kneadingNeg f c_f = kneadingNeg g c_g → kneadingPos f c_f = kneadingPos g c_g →
      ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧ StrictMonoOn h (Icc 0 1) ∧
        BijOn h (Icc 0 1) (Icc 0 1) ∧ h c_f = c_g ∧
        (∀ x ∈ Icc 0 1, x ≠ c_f → h (f x) = g (h x)) ∧
        h (limLeft f c_f) = limLeft g c_g ∧ h (limRight f c_f) = limRight g c_g) :=
  ⟨fun hf ↦ hf.isDecreasingAdmissible,
    fun hadm ↦ let ⟨f, c, hf, hkN, hkP, _⟩ := exists_edlm_of_isDecreasingAdmissible hadm
      ⟨f, c, hf, hkN, hkP⟩,
    fun hf hg hkN hkP ↦ let ⟨h, hcont, hsm, hbij, _, _, hc, hbr, hL, hR⟩ :=
      exists_orderHomeomorph_of_same_kneading hf hg hkN hkP
      ⟨h, hcont, hsm, hbij, hc, hbr, hL, hR⟩⟩

/-- Explicit parity-admissibility characterization of kneading pairs of topologically expansive
decreasing Lorenz maps via heads, $\sigma(k_-) \prec \sigma(k_+)$, and even/odd shift exclusion. -/
theorem edlm_kneading_classification_explicit {kNeg kPos : ℕ → Sym} :
    (∃ (f : ℝ → ℝ) (c : ℝ), IsExpansiveDecreasingLorenzMap f c ∧
      kneadingNeg f c = kNeg ∧ kneadingPos f c = kPos) ↔
    kNeg 0 = .one ∧ kPos 0 = .two ∧ altLt (shift 1 kNeg) (shift 1 kPos) ∧
      ∀ j : ℕ, ¬ inAltIoc kNeg kPos (shift (2 * j) kNeg) ∧
        ¬ inAltIco kNeg kPos (shift (2 * j) kPos) ∧
        ¬ inAltIco kNeg kPos (shift (2 * j + 1) kNeg) ∧
        ¬ inAltIoc kNeg kPos (shift (2 * j + 1) kPos) := by
  rw [← isDecreasingAdmissible_iff]
  exact ⟨fun ⟨_, _, hf, hkN, hkP⟩ ↦ hkN ▸ hkP ▸ hf.isDecreasingAdmissible,
    edlm_kneading_classification.2.1⟩

/-! ### 2. Cantor-set structure of the non-removed circle locus `circleCollapsedComplement` -/

/-- Circle complement $K = \mathbb{S}^1 \setminus \bigcup_{n \ge 0} m_{-2}^{-n}(J_0)$ of all
iterated preimages of the open gap $J_0 = (\pi_{-2}(k_-), \pi_{-2}(k_+))_{\mathbb{S}}$. -/
noncomputable def circleCollapsedComplement (kNeg kPos : ℕ → Sym) : Set UnitAddCircle :=
  (⋃ n : ℕ, (mNegTwo^[n]) ⁻¹' Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos))ᶜ

theorem circleCollapsedComplement_def (kNeg kPos : ℕ → Sym) :
    circleCollapsedComplement kNeg kPos =
      (⋃ n : ℕ, (mNegTwo^[n]) ⁻¹' Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos))ᶜ := rfl

@[simp, grind =]
theorem mem_circleCollapsedComplement_iff {kNeg kPos : ℕ → Sym} {z : UnitAddCircle} :
    z ∈ circleCollapsedComplement kNeg kPos ↔
      ∀ n : ℕ, mNegTwo^[n] z ∉ Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
  simp [circleCollapsedComplement_def]

/-- `circleCollapsedComplement kNeg kPos` is closed in `UnitAddCircle`. -/
theorem isClosed_circleCollapsedComplement (kNeg kPos : ℕ → Sym) :
    IsClosed (circleCollapsedComplement kNeg kPos) :=
  (isOpen_iUnion fun n ↦
    (Dynamics.isOpen_circleIoo _ _).preimage (continuous_mNegTwo.iterate n)).isClosed_compl

/-- `circleCollapsedComplement kNeg kPos` is compact in `UnitAddCircle`. -/
theorem isCompact_circleCollapsedComplement (kNeg kPos : ℕ → Sym) :
    IsCompact (circleCollapsedComplement kNeg kPos) :=
  (isClosed_circleCollapsedComplement kNeg kPos).isCompact

/-- For any decreasing-admissible pair, `0 ∈ circleCollapsedComplement kNeg kPos`. -/
theorem IsDecreasingAdmissible.zero_mem_circleCollapsedComplement {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    (0 : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos :=
  mem_circleCollapsedComplement_iff.mpr fun n hm ↦
    h.zero_notMem_preimage_mNegTwo_iterate_circleIcc n (Dynamics.circleIoo_subset_circleIcc _ _ hm)

/-- For any decreasing-admissible pair, `circleCollapsedComplement kNeg kPos` is nonempty. -/
theorem IsDecreasingAdmissible.circleCollapsedComplement_nonempty {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : (circleCollapsedComplement kNeg kPos).Nonempty :=
  ⟨0, h.zero_mem_circleCollapsedComplement⟩

/-- Every $\omega \in \Omega(k_-, k_+)$ has circle address in `circleCollapsedComplement`. -/
theorem IsDecreasingAdmissible.circleAddr_mem_circleCollapsedComplement {kNeg kPos u : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hu : u ∈ omegaSpace kNeg kPos) :
    circleAddr u ∈ circleCollapsedComplement kNeg kPos :=
  mem_circleCollapsedComplement_iff.mpr fun n ↦ mNegTwo_iterate_circleAddr n u ▸
    h.circleAddr_notMem_circleIoo_of_mem_omegaSpace (mapsTo_shift_omegaSpace kNeg kPos n hu)

private theorem maximalCollapsed_endpoints_and_notMem_Ioo {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) {M : Set ℝ}
    (hM : M ∈ maximalCollapsedIntervals kNeg kPos) :
    ((sInf M : ℝ) : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos ∧
      ((sSup M : ℝ) : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos ∧
      ∀ {x : ℝ}, (x : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos →
        x ∉ Ioo (sInf M) (sSup M) := by
  obtain ⟨ha0, hab, hb1, hMeq, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM
  have hend {p : ℝ} (hpM : p ∈ M) (hp01 : p ∈ Ioo (0 : ℝ) 1) (hpI : p ∉ Ioo (sInf M) (sSup M)) :
      (p : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos :=
    mem_circleCollapsedComplement_iff.mpr fun n hn ↦ hpI <| by
      obtain ⟨m, hp_uv, _, hC⟩ := exists_preimage_interval_of_mem_Ioo
        h.piNegTwo_kNeg_pos hlt h.piNegTwo_kPos_lt_one hp01 hn
      have hpr := preimageLeft_lt_preimageRight hlt n m
      obtain ⟨M', ⟨hM', hKM'⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt
        ⟨n, p, hp01, hn, by rw [hC, closure_Ioo hpr.ne]⟩
      have heqM : M' = M := by_contra fun hne ↦
        Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM' hM hne)
          (hKM' (Ioo_subset_Icc_self hp_uv)) hpM
      have hsub := hMeq ▸ heqM ▸ hKM'
      exact ⟨(hsub ⟨le_rfl, hpr.le⟩).1.trans_lt hp_uv.1,
        hp_uv.2.trans_le (hsub ⟨hpr.le, le_rfl⟩).2⟩
  refine ⟨hend (hMeq.symm.subset ⟨le_rfl, hab.le⟩) ⟨ha0, hab.trans hb1⟩ (fun h ↦ h.1.ne rfl),
    hend (hMeq.symm.subset ⟨hab.le, le_rfl⟩) ⟨ha0.trans hab, hb1⟩ (fun h ↦ h.2.ne rfl),
    fun {x} hxK hx_in ↦ ?_⟩
  obtain ⟨n, y₀, hy₀_01, hy₀_arc, hMeq'⟩ := hM.1
  obtain ⟨m, _, _, hC⟩ := exists_preimage_interval_of_mem_Ioo
    h.piNegTwo_kNeg_pos hlt h.piNegTwo_kPos_lt_one hy₀_01 hy₀_arc
  have hpr := preimageLeft_lt_preimageRight hlt n m
  have hcl : M = Icc (preimageLeft (piNegTwo kNeg) (piNegTwo kPos) n m)
      (preimageRight (piNegTwo kNeg) (piNegTwo kPos) n m) := by rw [hMeq', hC, closure_Ioo hpr.ne]
  rw [hcl, csInf_Icc hpr.le, csSup_Icc hpr.le] at hx_in
  exact mem_circleCollapsedComplement_iff.mp hxK n (mNegTwo_iterate_coe n x ▸
    (Dynamics.mem_circleIoo_iff _ _ _).mpr ⟨(-2 : ℝ) ^ n * x - m,
      (mem_Ioo_preimage_iff _ _ n m x).mp hx_in, UnitAddCircle.coe_sub_int _ m⟩)
private theorem exists_maximal_inter_Ioo {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    ∃ M ∈ maximalCollapsedIntervals kNeg kPos,
      0 < sInf M ∧ sInf M < sSup M ∧ sSup M < 1 ∧ M = Icc (sInf M) (sSup M) ∧
      ∃ y ∈ Icc (sInf M) (sSup M), y ∈ Ioo u v ∧
        ∃ n : ℕ, mNegTwo^[n] (y : UnitAddCircle) ∈
          Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
  obtain ⟨C, hC, hC_sub⟩ := h.exists_collapsedIntervals_subset_Ioo hlt hu0 huv hv1
  obtain ⟨M, ⟨hM, hCM⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt hC
  obtain ⟨n, y₀, hy₀_01, hy₀_arc, hCeq⟩ := hC
  have hy₀_C : y₀ ∈ C := hCeq ▸ subset_closure (mem_connectedComponentIn ⟨hy₀_01, hy₀_arc⟩)
  obtain ⟨ha0, hab, hb1, hMeq, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM
  exact ⟨M, hM, ha0, hab, hb1, hMeq, y₀, hMeq ▸ hCM hy₀_C, hC_sub hy₀_C, n, hy₀_arc⟩
private theorem dist_coe_lt_of_abs_sub_lt {a x ε : ℝ} {z : UnitAddCircle}
    (hx_coe : (x : UnitAddCircle) = z) (habs : |a - x| < ε) : dist (a : UnitAddCircle) z < ε :=
  hx_coe ▸ (UnitAddCircle.dist_coe_le_abs_add_int_sub a x 0).trans_lt (by simpa using habs)

/-- When $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `circleCollapsedComplement` has empty interior. -/
theorem IsDecreasingAdmissible.interior_circleCollapsedComplement_eq_empty {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    interior (circleCollapsedComplement kNeg kPos) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hx_Ico : x ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have huv : max 0 (x - ε / 2) < min 1 (x + ε / 2) :=
    max_lt (lt_min zero_lt_one (by linarith [hx_Ico.1]))
      (lt_min (by linarith [hx_Ico.2]) (by linarith))
  obtain ⟨_, _, _, _, _, _, y₀, _, hy₀_uv, n, hy₀_arc⟩ :=
    exists_maximal_inter_Ioo h hlt (le_max_left _ _) huv (min_le_left _ _)
  exact mem_circleCollapsedComplement_iff.mp (hball (dist_coe_lt_of_abs_sub_lt
    AddCircle.coe_equivIco (abs_lt.mpr ⟨by linarith [hy₀_uv.1, le_max_right 0 (x - ε / 2)],
      by linarith [hy₀_uv.2, min_le_right 1 (x + ε / 2)]⟩))) n hy₀_arc

/-- When $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `circleCollapsedComplement kNeg kPos` is `Preperfect`. -/
theorem IsDecreasingAdmissible.preperfect_circleCollapsedComplement {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Preperfect (circleCollapsedComplement kNeg kPos) := by
  rw [preperfect_iff_nhds]; intro z hz U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hx_Ico : x ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hxK : (x : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos := hx_coe ▸ hz
  have mk_wit {p : ℝ} (hp01 : p ∈ Ioo (0 : ℝ) 1)
      (hpK : (p : UnitAddCircle) ∈ circleCollapsedComplement kNeg kPos) (hne : p ≠ x)
      (habs : |p - x| < ε) : ∃ w ∈ U ∩ circleCollapsedComplement kNeg kPos, w ≠ z :=
    ⟨p, ⟨hball (dist_coe_lt_of_abs_sub_lt hx_coe habs), hpK⟩, fun heq ↦
      hne ((coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo ⟨hx_Ico.1, hx_Ico.2.le⟩ hp01).mp
        (hx_coe.trans heq.symm)).symm⟩
  let δR : ℝ := min (ε / 2) ((1 - x) / 2)
  have hδR_pos : 0 < δR := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx_Ico.2))
  obtain ⟨M₂, hM₂, ha₂, hab₂, hb₂, hM₂eq, y₂, hy₂_M₂, hy₂_uv, _⟩ :=
    exists_maximal_inter_Ioo h hlt hx_Ico.1 (by linarith : x < x + δR)
      (by linarith [min_le_right (ε / 2) ((1 - x) / 2)])
  obtain ⟨hinf₂_K, _, hnot₂⟩ := maximalCollapsed_endpoints_and_notMem_Ioo h hlt hM₂
  rcases (by_contra fun h' : ¬ x ≤ sInf M₂ ↦
      hnot₂ hxK ⟨not_le.mp h', hy₂_uv.1.trans_le hy₂_M₂.2⟩).eq_or_lt with heq_inf | hx_lt_inf₂
  · let δL : ℝ := min (ε / 2) (x / 2)
    have hδL_pos : 0 < δL := lt_min (half_pos hε) (half_pos (heq_inf ▸ ha₂))
    obtain ⟨M₁, hM₁, ha₁, hab₁, hb₁, hM₁eq, y₁, hy₁_M₁, hy₁_uv, _⟩ :=
      exists_maximal_inter_Ioo h hlt (by linarith [min_le_right (ε / 2) (x / 2)])
        (by linarith : x - δL < x) hx_Ico.2.le
    obtain ⟨_, hsup₁_K, hnot₁⟩ := maximalCollapsed_endpoints_and_notMem_Ioo h hlt hM₁
    have hsup₁_lt : sSup M₁ < x := lt_of_le_of_ne
      (by_contra fun hgt ↦ hnot₁ hxK ⟨hy₁_M₁.1.trans_lt hy₁_uv.2, not_le.mp hgt⟩) fun hsup₁_eq ↦
        Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM₁ hM₂
          fun hMeq ↦ by rw [hMeq] at hsup₁_eq; linarith)
          (hsup₁_eq ▸ hM₁eq.symm.subset ⟨hab₁.le, le_rfl⟩)
          (heq_inf ▸ hM₂eq.symm.subset ⟨le_rfl, hab₂.le⟩)
    exact mk_wit ⟨ha₁.trans hab₁, hb₁⟩ hsup₁_K hsup₁_lt.ne (by
      rw [abs_of_neg (sub_neg.mpr hsup₁_lt)]
      linarith [hy₁_uv.1.trans_le hy₁_M₁.2,
        (min_le_left (ε / 2) (x / 2)).trans_lt (half_lt_self hε)])
  · exact mk_wit ⟨ha₂, hab₂.trans hb₂⟩ hinf₂_K hx_lt_inf₂.ne' (by
      rw [abs_of_pos (sub_pos.mpr hx_lt_inf₂)]
      linarith [hy₂_M₂.1.trans_lt hy₂_uv.2,
        (min_le_left (ε / 2) ((1 - x) / 2)).trans_lt (half_lt_self hε)])

/-- When $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `circleCollapsedComplement kNeg kPos` is `Perfect`. -/
theorem IsDecreasingAdmissible.perfect_circleCollapsedComplement {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Perfect (circleCollapsedComplement kNeg kPos) :=
  ⟨isClosed_circleCollapsedComplement kNeg kPos, h.preperfect_circleCollapsedComplement hlt⟩

/-- When $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `circleCollapsedComplement` is totally disconnected. -/
theorem IsDecreasingAdmissible.isTotallyDisconnected_circleCollapsedComplement
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) :
    IsTotallyDisconnected (circleCollapsedComplement kNeg kPos) := by
  intro t ht_sub ht_pre z₁ hz₁ z₂ hz₂; by_contra hne
  have hgap {a b : ℝ} (hab : a < b) :
      ∃ r ∈ Ioo a b, (r : UnitAddCircle) ∉ circleCollapsedComplement kNeg kPos := by
    obtain ⟨p, hp_in, hp_not⟩ := not_subset.mp fun hsub ↦ notMem_empty
      (((a + b) / 2 : ℝ) : UnitAddCircle) (h.interior_circleCollapsedComplement_eq_empty hlt ▸
        interior_maximal hsub (Dynamics.isOpen_circleIoo a b)
          ((Dynamics.mem_circleIoo_iff a b _).mpr ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩))
    obtain ⟨r, hr, rfl⟩ := (Dynamics.mem_circleIoo_iff a b p).mp hp_in
    exact ⟨r, hr, hp_not⟩
  let x₁ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z₁ : ℝ)
  have hx₁_coe : (x₁ : UnitAddCircle) = z₁ := AddCircle.coe_equivIco
  let x₂ : ℝ := (AddCircle.equivIco (1 : ℝ) x₁ z₂ : ℝ)
  have hx₂_Ico : x₂ ∈ Ico x₁ (x₁ + 1) := (AddCircle.equivIco (1 : ℝ) x₁ z₂).2
  have hx₂_coe : (x₂ : UnitAddCircle) = z₂ := AddCircle.coe_equivIco
  obtain ⟨r₁, hr₁, hp₁_not⟩ :=
    hgap (lt_of_le_of_ne hx₂_Ico.1 fun heq ↦ hne (by rw [← hx₁_coe, ← hx₂_coe, heq]))
  obtain ⟨r₂, hr₂, hp₂_not⟩ := hgap hx₂_Ico.2
  have hcov : t ⊆ Dynamics.circleIoo r₁ r₂ ∪ Dynamics.circleIoo r₂ (r₁ + 1) := fun w hw ↦ by
    let rw : ℝ := (AddCircle.equivIco (1 : ℝ) r₁ w : ℝ)
    have hrw_Ico : rw ∈ Ico r₁ (r₁ + 1) := (AddCircle.equivIco (1 : ℝ) r₁ w).2
    have hrw_coe : (rw : UnitAddCircle) = w := AddCircle.coe_equivIco
    have hne₁ : rw ≠ r₁ := fun heq ↦ hp₁_not (heq ▸ hrw_coe ▸ ht_sub hw)
    rcases lt_or_gt_of_ne (fun heq : rw = r₂ ↦ hp₂_not (heq ▸ hrw_coe ▸ ht_sub hw)) with h2 | h2
    · exact Or.inl ((Dynamics.mem_circleIoo_iff r₁ r₂ w).mpr
        ⟨rw, ⟨lt_of_le_of_ne hrw_Ico.1 hne₁.symm, h2⟩, hrw_coe⟩)
    · exact Or.inr ((Dynamics.mem_circleIoo_iff r₂ (r₁ + 1) w).mpr ⟨rw, ⟨h2, hrw_Ico.2⟩, hrw_coe⟩)
  obtain ⟨q, _, hq₁, hq₂⟩ := ht_pre _ _ (Dynamics.isOpen_circleIoo r₁ r₂)
    (Dynamics.isOpen_circleIoo r₂ (r₁ + 1)) hcov
    ⟨z₂, hz₂, (Dynamics.mem_circleIoo_iff r₁ r₂ z₂).mpr ⟨x₂, ⟨hr₁.2, hr₂.1⟩, hx₂_coe⟩⟩
    ⟨z₁, hz₁, (Dynamics.mem_circleIoo_iff r₂ (r₁ + 1) z₁).mpr
      ⟨x₁ + 1, ⟨hr₂.2, by linarith [hr₁.1]⟩, by rw [AddCircle.coe_add_period 1 x₁, hx₁_coe]⟩⟩
  obtain ⟨s₁, hs₁, rfl⟩ := (Dynamics.mem_circleIoo_iff r₁ r₂ q).mp hq₁
  obtain ⟨s₂, hs₂, hs_eq⟩ := (Dynamics.mem_circleIoo_iff r₂ (r₁ + 1) _).mp hq₂
  have := UnitAddCircle.injOn_coe_Ico r₁
    ⟨hs₁.1.le, hs₁.2.trans (hr₂.2.trans (by linarith [hr₁.1]))⟩
    ⟨(hr₁.2.trans hr₂.1).le.trans hs₂.1.le, hs₂.2⟩ hs_eq.symm
  linarith [hs₁.2, hs₂.1]

/-- **Cantor-set summary for `circleCollapsedComplement kNeg kPos`**:
for any decreasing-admissible pair with $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, $K$ is compact, nonempty,
has empty interior, is preperfect (`Perfect`), and is totally disconnected. -/
theorem IsDecreasingAdmissible.cantorSet_circleCollapsedComplement {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    IsCompact (circleCollapsedComplement kNeg kPos) ∧
      (circleCollapsedComplement kNeg kPos).Nonempty ∧
      interior (circleCollapsedComplement kNeg kPos) = ∅ ∧
      Preperfect (circleCollapsedComplement kNeg kPos) ∧
      Perfect (circleCollapsedComplement kNeg kPos) ∧
      IsTotallyDisconnected (circleCollapsedComplement kNeg kPos) :=
  ⟨isCompact_circleCollapsedComplement kNeg kPos, h.circleCollapsedComplement_nonempty,
    h.interior_circleCollapsedComplement_eq_empty hlt, h.preperfect_circleCollapsedComplement hlt,
    h.perfect_circleCollapsedComplement hlt, h.isTotallyDisconnected_circleCollapsedComplement hlt⟩

/-! ### 3. Symbolic characterization of the kneading space and precritical identifications -/

/-- For any decreasing Lorenz map, $\tau_f(x-) \ne \tau_f(x+) \iff x \in C(f)$ on $[0, 1]$. -/
theorem IsDecreasingLorenzMap.lowerItinerary_ne_upperItinerary_iff_mem_precriticalSet
    {f : ℝ → ℝ} {c x : ℝ} (hf : IsDecreasingLorenzMap f c) (hx : x ∈ Icc 0 1) :
    lowerItinerary f c x ≠ upperItinerary f c x ↔ x ∈ precriticalSet f c := by
  refine ⟨fun hne ↦ by_contra fun hx_not ↦ hne ?_, fun hxC heq ↦ ?_⟩
  · rw [hf.lowerItinerary_eq_itinerary ⟨hx, hx_not⟩, hf.upperItinerary_eq_itinerary ⟨hx, hx_not⟩]
  · obtain ⟨r, hr⟩ := mem_precriticalSet_iff.mp hxC
    have hLU := hf.lower_upper_itinerary_of_mem_precriticalLevel r hr
    have h0 := congr_fun (congr_arg (shift r) heq) 0
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨hL, hU⟩ := hLU.1 he
      simp only [hL, hU, shift_prependWord, hf.kneadingNeg_zero, hf.kneadingPos_zero,
        reduceCtorEq] at h0
    · obtain ⟨hL, hU⟩ := hLU.2 ho
      simp only [hL, hU, shift_prependWord, hf.kneadingNeg_zero, hf.kneadingPos_zero,
        reduceCtorEq] at h0

/-- For any expansive decreasing Lorenz map, $\tau_f(x-) \ne \tau_f(x+) \iff x \in C(f)$ on
$[0, 1]$. -/
theorem IsExpansiveDecreasingLorenzMap.lowerItinerary_ne_upperItinerary_iff_mem_precriticalSet
    {f : ℝ → ℝ} {c x : ℝ} (hf : IsExpansiveDecreasingLorenzMap f c) (hx : x ∈ Icc 0 1) :
    lowerItinerary f c x ≠ upperItinerary f c x ↔ x ∈ precriticalSet f c :=
  hf.isDecreasingLorenzMap.lowerItinerary_ne_upperItinerary_iff_mem_precriticalSet hx

private theorem exists_omega_altLt_between_of_lt {f : ℝ → ℝ} {c p q : ℝ} {up vq : ℕ → Sym}
    (hf : IsExpansiveDecreasingLorenzMap f c) (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hp_it : up = lowerItinerary f c p ∨ up = upperItinerary f c p)
    (hq_it : vq = lowerItinerary f c q ∨ vq = upperItinerary f c q) (hpq : p < q) :
    ∃ z ∈ omegaSpace (kneadingNeg f c) (kneadingPos f c), altLt up z ∧ altLt z vq := by
  have hD := hf.isDecreasingLorenzMap; let m := (p + q) / 2
  have hm01 : m ∈ Icc 0 1 := ⟨by dsimp [m]; linarith [hp.1], by dsimp [m]; linarith [hq.2]⟩
  refine ⟨lowerItinerary f c m,
    hD.kneadingSpace_eq_omegaSpace ▸ hD.lowerItinerary_mem_kneadingSpace hm01,
    altLt_of_altLe_of_altLt (hp_it.elim (· ▸ hD.altLe_lower_upper hp) (· ▸ altLe_refl _))
      (hf.altLt_upper_lower_of_lt hp hm01 (by dsimp [m]; linarith)),
    altLt_of_altLe_of_altLt (hD.altLe_lower_upper hm01)
      (altLt_of_altLt_of_altLe (hf.altLt_upper_lower_of_lt hm01 hq (by dsimp [m]; linarith))
        (hq_it.elim (· ▸ altLe_refl _) (· ▸ hD.altLe_lower_upper hq)))⟩

/-- Each sequence $\omega \in \{1, 2\}^{\mathbb{N}}$ is the lower or upper itinerary of at most one
point $x \in [0, 1]$. -/
theorem IsExpansiveDecreasingLorenzMap.eq_of_mem_kneadingSpace_point {f : ℝ → ℝ} {c x y : ℝ}
    {ω : ℕ → Sym} (hf : IsExpansiveDecreasingLorenzMap f c) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hωx : ω = lowerItinerary f c x ∨ ω = upperItinerary f c x)
    (hωy : ω = lowerItinerary f c y ∨ ω = upperItinerary f c y) : x = y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact let ⟨_, _, h1, h2⟩ := exists_omega_altLt_between_of_lt hf hx hy hωx hωy hxy
      (altLt_asymm h1 h2).elim
  · rfl
  · exact let ⟨_, _, h1, h2⟩ := exists_omega_altLt_between_of_lt hf hy hx hωy hωx hyx
      (altLt_asymm h1 h2).elim

/-- Every $\omega \in \Omega(f)$ is the lower or upper itinerary of a unique $x \in [0, 1]$. -/
theorem IsExpansiveDecreasingLorenzMap.existsUnique_point_of_mem_kneadingSpace
    {f : ℝ → ℝ} {c : ℝ} {ω : ℕ → Sym} (hf : IsExpansiveDecreasingLorenzMap f c)
    (hω : ω ∈ kneadingSpace f c) :
    ∃! x : ℝ, x ∈ Icc 0 1 ∧ (ω = lowerItinerary f c x ∨ ω = upperItinerary f c x) :=
  let ⟨x, hx, hωx⟩ := hω
  ⟨x, ⟨hx, hωx⟩, fun _ ⟨hy, hωy⟩ ↦ hf.eq_of_mem_kneadingSpace_point hy hx hωy hωx⟩

private theorem pair_eq_or {α : Type*} {a b c d : α} (h : ({a, b} : Set α) = {c, d}) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) :=
  ⟨by simpa using (h ▸ mem_insert a {b} : a ∈ ({c, d} : Set α)),
    by simpa using (h ▸ mem_insert_of_mem a (mem_singleton b) : b ∈ ({c, d} : Set α))⟩
private theorem not_mem_omegaSpace_of_altLt_between_prependWord {a b z : ℕ → Sym} {n : ℕ}
    (hab : altLt a b) (w : Fin n → Sym)
    (hbtw : (altLt (prependWord w a) z ∧ altLt z (prependWord w b)) ∨
      (altLt (prependWord w b) z ∧ altLt z (prependWord w a))) :
    z ∉ omegaSpace a b := fun hz ↦ by
  have hord {p q : ℕ → Sym} (hpz : altLt (prependWord w p) z) (hzq : altLt z (prependWord w q)) :
      (altLt p (shift n z) ∧ altLt (shift n z) q) ∨
        (altLt q (shift n z) ∧ altLt (shift n z) p) := by
    have hw_eq : prefixWord z n = w := altWordLe_antisymm
      (by simpa using altWordLe_prefixWord_of_altLe (altLe_of_altLt hzq) n)
      (by simpa using altWordLe_prefixWord_of_altLe (altLe_of_altLt hpz) n)
    rw [← prependWord_prefixWord_shift z n, hw_eq] at hpz hzq
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl ⟨(altLt_prependWord_iff_of_even he w _ _).mp hpz,
        (altLt_prependWord_iff_of_even he w _ _).mp hzq⟩
    · exact Or.inr ⟨(altLt_prependWord_iff_of_odd ho w _ _).mp hzq,
        (altLt_prependWord_iff_of_odd ho w _ _).mp hpz⟩
  exact (hbtw.elim (fun ⟨h1, h2⟩ ↦ hord h1 h2) fun ⟨h1, h2⟩ ↦ (hord h1 h2).symm).elim
    (mem_omegaSpace_iff.mp hz n) fun ⟨h1, h2⟩ ↦
      altLt_irrefl a (altLt_trans hab (altLt_trans h1 h2))

/-- Two distinct sequences $\omega_1, \omega_2$ correspond to the same point $x \in [0, 1]$ iff
they form $\{\tau_f(x-), \tau_f(x+)\}$ at some precritical point $x \in C(f)$. -/
theorem IsExpansiveDecreasingLorenzMap.same_point_iff_mem_precriticalSet {f : ℝ → ℝ} {c : ℝ}
    {ω₁ ω₂ : ℕ → Sym} (hf : IsExpansiveDecreasingLorenzMap f c) (hne : ω₁ ≠ ω₂) :
    (∃ x ∈ Icc 0 1, (ω₁ = lowerItinerary f c x ∨ ω₁ = upperItinerary f c x) ∧
      (ω₂ = lowerItinerary f c x ∨ ω₂ = upperItinerary f c x)) ↔
    (∃ x ∈ precriticalSet f c,
      ({ω₁, ω₂} : Set (ℕ → Sym)) = {lowerItinerary f c x, upperItinerary f c x}) := by
  refine ⟨fun ⟨x, hx, h1, h2⟩ ↦ ?_, fun ⟨x, hxC, hpair⟩ ↦ ?_⟩
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨x, (hf.lowerItinerary_ne_upperItinerary_iff_mem_precriticalSet hx).mp hne, rfl⟩
    · exact ⟨x, (hf.lowerItinerary_ne_upperItinerary_iff_mem_precriticalSet hx).mp hne.symm,
        Set.pair_comm _ _⟩
    · exact (hne rfl).elim
  · obtain ⟨_, hk⟩ := mem_precriticalSet_iff.mp hxC
    exact ⟨x, hk.1, pair_eq_or hpair⟩

/-- Two distinct sequences correspond to the same point in $[0, 1]$ iff there exists a unique
$x \in C(f)$ with $\{\omega_1, \omega_2\} = \{\tau_f(x-), \tau_f(x+)\}$. -/
theorem IsExpansiveDecreasingLorenzMap.same_point_iff_existsUnique_mem_precriticalSet
    {f : ℝ → ℝ} {c : ℝ} {ω₁ ω₂ : ℕ → Sym} (hf : IsExpansiveDecreasingLorenzMap f c)
    (hne : ω₁ ≠ ω₂) :
    (∃ x ∈ Icc 0 1, (ω₁ = lowerItinerary f c x ∨ ω₁ = upperItinerary f c x) ∧
      (ω₂ = lowerItinerary f c x ∨ ω₂ = upperItinerary f c x)) ↔
    (∃! x : ℝ, x ∈ precriticalSet f c ∧
      ({ω₁, ω₂} : Set (ℕ → Sym)) = {lowerItinerary f c x, upperItinerary f c x}) := by
  rw [hf.same_point_iff_mem_precriticalSet hne]
  refine ⟨fun ⟨x, hxC, hpair⟩ ↦ ⟨x, ⟨hxC, hpair⟩, fun y ⟨hyC, hpair_y⟩ ↦ ?_⟩,
    fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩⟩
  obtain ⟨_, hkx⟩ := mem_precriticalSet_iff.mp hxC; obtain ⟨_, hky⟩ := mem_precriticalSet_iff.mp hyC
  exact hf.eq_of_mem_kneadingSpace_point hky.1 hkx.1 (pair_eq_or hpair_y).1 (pair_eq_or hpair).1

/-- Two distinct sequences $\omega_1, \omega_2 \in \Omega(f)$ correspond to the same point
$x \in [0, 1]$ iff $\{\omega_1, \omega_2\} = \{w k_-, w k_+\}$ for some finite word $w$. -/
theorem IsExpansiveDecreasingLorenzMap.same_point_iff_prependWord_kneading
    {f : ℝ → ℝ} {c : ℝ} {ω₁ ω₂ : ℕ → Sym} (hf : IsExpansiveDecreasingLorenzMap f c)
    (hω₁ : ω₁ ∈ kneadingSpace f c) (hω₂ : ω₂ ∈ kneadingSpace f c) (hne : ω₁ ≠ ω₂) :
    (∃ x ∈ Icc 0 1, (ω₁ = lowerItinerary f c x ∨ ω₁ = upperItinerary f c x) ∧
      (ω₂ = lowerItinerary f c x ∨ ω₂ = upperItinerary f c x)) ↔
    (∃ (n : ℕ) (w : Fin n → Sym), ({ω₁, ω₂} : Set (ℕ → Sym)) =
      {prependWord w (kneadingNeg f c), prependWord w (kneadingPos f c)}) := by
  have hD := hf.isDecreasingLorenzMap
  refine ⟨fun hsame ↦ ?_, fun ⟨n, w, hpair⟩ ↦ ?_⟩
  · obtain ⟨x, hxC, hpair⟩ := (hf.same_point_iff_mem_precriticalSet hne).mp hsame
    obtain ⟨n, hn⟩ := mem_precriticalSet_iff.mp hxC
    have hLU := hD.lower_upper_itinerary_of_mem_precriticalLevel n hn
    refine ⟨n, prefixWord (itinerary f c x) n, ?_⟩
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨hL, hU⟩ := hLU.1 he; rw [hpair, hL, hU]
    · obtain ⟨hL, hU⟩ := hLU.2 ho; rw [hpair, hL, hU, Set.pair_comm]
  · obtain ⟨hu_or, hv_or⟩ := pair_eq_or hpair.symm
    obtain ⟨x, hx, hux⟩ : prependWord w (kneadingNeg f c) ∈ kneadingSpace f c :=
      hu_or.elim (· ▸ hω₁) (· ▸ hω₂)
    obtain ⟨y, hy, hvy⟩ : prependWord w (kneadingPos f c) ∈ kneadingSpace f c :=
      hv_or.elim (· ▸ hω₁) (· ▸ hω₂)
    have hab := altLt_of_head_one_two hD.kneadingNeg_zero hD.kneadingPos_zero
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · obtain ⟨z, hz, h1, h2⟩ := exists_omega_altLt_between_of_lt hf hx hy hux hvy hlt
        exact (not_mem_omegaSpace_of_altLt_between_prependWord hab w (Or.inl ⟨h1, h2⟩) hz).elim
      · rfl
      · obtain ⟨z, hz, h1, h2⟩ := exists_omega_altLt_between_of_lt hf hy hx hvy hux hgt
        exact (not_mem_omegaSpace_of_altLt_between_prependWord hab w (Or.inr ⟨h1, h2⟩) hz).elim
    subst hxy; obtain ⟨hω₁_uv, hω₂_uv⟩ := pair_eq_or hpair
    exact ⟨x, hx, hω₁_uv.elim (· ▸ hux) (· ▸ hvy), hω₂_uv.elim (· ▸ hux) (· ▸ hvy)⟩

/-- **Kneading-space equality and two-to-one fiber theorem for expansive decreasing Lorenz maps**:
$\Omega(f) = \Omega(k_-, k_+)$ with unique point realization, $\tau_f(x-) \ne \tau_f(x+) \iff x \in
C(f)$, and two distinct sequences in $\Omega(f)$ represent the same point of $[0, 1]$ iff they form
$\{w k_-, w k_+\}$ for a finite word $w$, iff they form $\{\tau_f(x-), \tau_f(x+)\}$ at a unique
$x \in C(f)$. -/
theorem edlm_kneadingSpace_and_same_point_iff {f : ℝ → ℝ} {c : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c) :
    let kNeg := kneadingNeg f c; let kPos := kneadingPos f c
    kneadingSpace f c = omegaSpace kNeg kPos ∧
    (∀ ω ∈ omegaSpace kNeg kPos,
      ∃ x ∈ Icc 0 1, ω = lowerItinerary f c x ∨ ω = upperItinerary f c x) ∧
    (∀ ω ∈ omegaSpace kNeg kPos,
      ∃! x : ℝ, x ∈ Icc 0 1 ∧ (ω = lowerItinerary f c x ∨ ω = upperItinerary f c x)) ∧
    (∀ {x : ℝ}, x ∈ Icc 0 1 →
      (lowerItinerary f c x ≠ upperItinerary f c x ↔ x ∈ precriticalSet f c)) ∧
    (∀ {ω₁ ω₂ : ℕ → Sym}, ω₁ ∈ kneadingSpace f c → ω₂ ∈ kneadingSpace f c → ω₁ ≠ ω₂ →
      ((∃ x ∈ Icc 0 1, (ω₁ = lowerItinerary f c x ∨ ω₁ = upperItinerary f c x) ∧
          (ω₂ = lowerItinerary f c x ∨ ω₂ = upperItinerary f c x)) ↔
        (∃ (n : ℕ) (w : Fin n → Sym),
          ({ω₁, ω₂} : Set (ℕ → Sym)) = {prependWord w kNeg, prependWord w kPos})) ∧
      ((∃ x ∈ Icc 0 1, (ω₁ = lowerItinerary f c x ∨ ω₁ = upperItinerary f c x) ∧
          (ω₂ = lowerItinerary f c x ∨ ω₂ = upperItinerary f c x)) ↔
        (∃ x ∈ precriticalSet f c,
          ({ω₁, ω₂} : Set (ℕ → Sym)) = {lowerItinerary f c x, upperItinerary f c x})) ∧
      ((∃ x ∈ Icc 0 1, (ω₁ = lowerItinerary f c x ∨ ω₁ = upperItinerary f c x) ∧
          (ω₂ = lowerItinerary f c x ∨ ω₂ = upperItinerary f c x)) ↔
        (∃! x : ℝ, x ∈ precriticalSet f c ∧
          ({ω₁, ω₂} : Set (ℕ → Sym)) = {lowerItinerary f c x, upperItinerary f c x}))) := by
  have hks := hf.isDecreasingLorenzMap.kneadingSpace_eq_omegaSpace
  refine ⟨hks, fun ω hω ↦ by rwa [← hks] at hω,
    fun ω hω ↦ hf.existsUnique_point_of_mem_kneadingSpace (by rwa [← hks] at hω),
    fun hx ↦ hf.lowerItinerary_ne_upperItinerary_iff_mem_precriticalSet hx,
    fun hω₁ hω₂ hne ↦ ⟨hf.same_point_iff_prependWord_kneading hω₁ hω₂ hne,
      hf.same_point_iff_mem_precriticalSet hne,
      hf.same_point_iff_existsUnique_mem_precriticalSet hne⟩⟩

/-- Non-vacuity benchmark: $(\ell_0, 2\ell_0)$ simultaneously witnesses the Cantor-set theorem on
`circleCollapsedComplement` and the full kneading-space classification on the realized map. -/
theorem edlm_classification_nonvacuity_benchmark :
    IsExpansiveDecreasingLorenzMap (realizedEDLM ellZero (consSym .two ellZero))
        (realizedCrit ellZero (consSym .two ellZero)) ∧
      Perfect (circleCollapsedComplement ellZero (consSym .two ellZero)) ∧
      interior (circleCollapsedComplement ellZero (consSym .two ellZero)) = ∅ ∧
      IsTotallyDisconnected (circleCollapsedComplement ellZero (consSym .two ellZero)) ∧
      kneadingSpace (realizedEDLM ellZero (consSym .two ellZero))
        (realizedCrit ellZero (consSym .two ellZero)) =
        omegaSpace ellZero (consSym .two ellZero) :=
  let ⟨hadm, hlt⟩ := isDecreasingAdmissible_ellZero_consSym_two_ellZero
  ⟨hadm.isExpansiveDecreasingLorenzMap_realizedEDLM, hadm.perfect_circleCollapsedComplement hlt,
    hadm.interior_circleCollapsedComplement_eq_empty hlt,
    hadm.isTotallyDisconnected_circleCollapsedComplement hlt, hadm.kneadingSpace_realizedEDLM⟩

end Papers.arxiv_2610_03327
