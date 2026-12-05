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

public import Papers.arxiv_2610_03327.CircleBlowUpDefs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hubbard–Sparrow Exterior Branch Coordinates, Separation, and Collapse Fibers

This module establishes, in Lean with standard axioms, the analytic and geometric properties of
the Hubbard–Sparrow interval-insertion blow-up for topologically expansive decreasing Lorenz maps
$f$ on $[0, 1]$: exterior branch coordinate formulas and critical endpoint limits on $[0, L]$,
strict separation $e_+(x) < e_-(y)$ for $x < y$ in $[0, 1]$, one-sided continuity of $e_\pm$, and
fiber characterization, surjectivity, continuity, and exterior branch semiconjugacies of the
monotone collapse $\pi : [0, L] \to [0, 1]$.

## Main declarations

* `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.blowUpExtLeft_coord`,
  `IsDecreasingLorenzMap.blowUpExtLeft_self_eq_blowUpRight_limLeft`,
  `IsDecreasingLorenzMap.blowUpExtRight_coord`,
  `IsDecreasingLorenzMap.blowUpExtRight_self_eq_blowUpLeft_limRight`: exterior affine branch
  coordinate identities and critical endpoint limits.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.blowUpRight_lt_blowUpLeft_of_lt`,
  `IsExpansiveDecreasingLorenzMap.tendsto_blowUpLeft_nhdsLT`,
  `IsExpansiveDecreasingLorenzMap.tendsto_blowUpRight_nhdsGT`: strict separation and one-sided
  limits of cumulative inserted coordinates.
* `IsExpansiveDecreasingLorenzMap.inter_preimage_blowUpCollapse_singleton`,
  `IsExpansiveDecreasingLorenzMap.image_blowUpCollapse_Icc`,
  `IsExpansiveDecreasingLorenzMap.continuous_blowUpCollapse`,
  `IsExpansiveDecreasingLorenzMap.blowUpCollapse_comp_extBranches`: exact fibers, surjectivity,
  continuity, and exterior branch semiconjugacies of `blowUpCollapse`.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 3.3: exterior branch coordinate
    identities, strict separation of inserted intervals, continuity and fiber geometry of $\pi$,
    and cut-interval branch semiconjugacies.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

private theorem exists_left_preimage_of_mem_Ioo (hf : IsDecreasingLorenzMap f c) {w : ℝ}
    (hw : w ∈ Ioo (limLeft f c) 1) : ∃! z : ℝ, z ∈ Ioo 0 c ∧ f z = w := by
  have hw1 : sInf (f '' Ico 0 c) < w := by simpa [limLeft_def] using hw.1
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hft₀⟩ :=
    exists_lt_of_csInf_lt (⟨f 0, ⟨0, ⟨le_rfl, hf.c_pos⟩, rfl⟩⟩ : (f '' Ico 0 c).Nonempty) hw1
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by
    rw [← h0, hf.map_zero] at hft₀; exact hw.2.not_ge hft₀.le
  obtain ⟨z, hzIcc, hfz⟩ := intermediate_value_Icc' ht₀_pos.le
    (hf.continuousOn_left.mono (Icc_subset_Ico_right ht₀.2))
    ⟨hft₀.le, hf.map_zero.symm ▸ hw.2.le⟩
  have hz_pos : 0 < z := lt_of_le_of_ne hzIcc.1 fun h0 ↦ hw.2.ne (by rw [← hfz, ← h0, hf.map_zero])
  have hz_lt : z < c := hzIcc.2.trans_lt ht₀.2
  refine ⟨z, ⟨⟨hz_pos, hz_lt⟩, hfz⟩, fun z' ⟨hz'Ioo, hfz'⟩ ↦ ?_⟩
  exact hf.strictAntiOn_left.injOn ⟨hz'Ioo.1.le, hz'Ioo.2⟩ ⟨hz_pos.le, hz_lt⟩ (hfz'.trans hfz.symm)

private theorem exists_right_preimage_of_mem_Ioo (hf : IsDecreasingLorenzMap f c) {w : ℝ}
    (hw : w ∈ Ioo 0 (limRight f c)) : ∃! z : ℝ, z ∈ Ioo c 1 ∧ f z = w := by
  have hw2 : w < sSup (f '' Ioc c 1) := by simpa [limRight_def] using hw.2
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hft₀⟩ :=
    exists_lt_of_lt_csSup (⟨f 1, ⟨1, ⟨hf.c_lt_one, le_rfl⟩, rfl⟩⟩ : (f '' Ioc c 1).Nonempty) hw2
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h1 ↦ by
    rw [h1, hf.map_one] at hft₀; exact hw.1.not_ge hft₀.le
  obtain ⟨z, hzIcc, hfz⟩ := intermediate_value_Icc' ht₀_lt.le
    (hf.continuousOn_right.mono (Icc_subset_Ioc_left ht₀.1))
    ⟨hf.map_one.symm ▸ hw.1.le, hft₀.le⟩
  have hz_gt : c < z := ht₀.1.trans_le hzIcc.1
  have hz_lt : z < 1 := lt_of_le_of_ne hzIcc.2 fun h1 ↦ hw.1.ne' (by rw [← hfz, h1, hf.map_one])
  refine ⟨z, ⟨⟨hz_gt, hz_lt⟩, hfz⟩, fun z' ⟨hz'Ioo, hfz'⟩ ↦ ?_⟩
  exact hf.strictAntiOn_right.injOn ⟨hz'Ioo.1, hz'Ioo.2.le⟩ ⟨hz_gt, hz_lt.le⟩ (hfz'.trans hfz.symm)

private theorem gamma_mul_weight_of_ne (hf : IsDecreasingLorenzMap f c) {z : precriticalSet f c}
    (hzc : z.1 ≠ c) :
    blowUpGamma f c * ((blowUpGamma f c)⁻¹ ^ firstVisitTime f c z.1) =
      (blowUpGamma f c)⁻¹ ^ firstVisitTime f c (f z.1) := by
  have hγ_ne : blowUpGamma f c ≠ 0 := (blowUpGamma_pos f c).ne'
  rw [(hf.firstVisitTime_eq_succ_of_ne z.2 hzc).2, pow_succ', ← mul_assoc, mul_inv_cancel₀ hγ_ne,
    one_mul]

/-- Exterior left-branch coordinate formula for `x ∈ [0, c)`:
`L - γ * blowUpRight f c x = blowUpLeft f c (f x)` and
`L - γ * blowUpLeft f c x = blowUpRight f c (f x)`. -/
theorem blowUpExtLeft_coord (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ} (hx : x ∈ Ico 0 c) :
    blowUpLength f c - blowUpGamma f c * blowUpRight f c x = blowUpLeft f c (f x) ∧
      blowUpLength f c - blowUpGamma f c * blowUpLeft f c x = blowUpRight f c (f x) := by
  set γ := blowUpGamma f c
  have h1 : γ * blowUpRight f c x =
      ∑' w : {w : precriticalSet f c // f x ≤ w.1}, γ⁻¹ ^ firstVisitTime f c w.1 := by
    rw [blowUpRight_of_ne_full hfull, ← tsum_mul_left]
    let e : {z : precriticalSet f c // z.1 ≤ x} ≃ {w : precriticalSet f c // f x ≤ w.1} :=
      Equiv.ofBijective
        (fun z ↦ ⟨⟨f z.1.1, (hf.firstVisitTime_eq_succ_of_ne z.1.2 (z.2.trans_lt hx.2).ne).1⟩,
          hf.strictAntiOn_left.antitoneOn
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z.1.2).1.le, z.2.trans_lt hx.2⟩ hx z.2⟩)
        ⟨fun z₁ z₂ heq ↦ Subtype.ext (Subtype.ext (hf.strictAntiOn_left.injOn
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z₁.1.2).1.le, z₁.2.trans_lt hx.2⟩
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z₂.1.2).1.le, z₂.2.trans_lt hx.2⟩
            (congr_arg (fun u ↦ u.1.1) heq))),
         fun w ↦ by
           have hwIoo : w.1.1 ∈ Ioo (limLeft f c) 1 :=
             ⟨(hf.limLeft_lt_apply hx).trans_le w.2, (hf.mem_Ioo_of_mem_precriticalSet w.1.2).2⟩
           obtain ⟨z, ⟨hzIoo, hfz⟩, _⟩ := hf.exists_left_preimage_of_mem_Ioo hwIoo
           have hzC : z ∈ precriticalSet f c :=
             (hf.mem_precriticalSet_iff_of_ne ⟨hzIoo.1.le, hzIoo.2.le.trans hf.c_lt_one.le⟩
               hzIoo.2.ne).mpr (hfz ▸ w.1.2)
           have hzx : z ≤ x := by
             by_contra! hxz
             have := hf.strictAntiOn_left hx ⟨hzIoo.1.le, hzIoo.2⟩ hxz
             linarith [w.2, hfz]
           exact ⟨⟨⟨z, hzC⟩, hzx⟩, Subtype.ext (Subtype.ext hfz)⟩⟩
    rw [← e.tsum_eq]
    congr 1; ext z
    exact hf.gamma_mul_weight_of_ne (z.2.trans_lt hx.2).ne
  have h2 : γ * blowUpLeft f c x =
      ∑' w : {w : precriticalSet f c // f x < w.1}, γ⁻¹ ^ firstVisitTime f c w.1 := by
    rw [blowUpLeft_of_ne_full hfull, ← tsum_mul_left]
    let e : {z : precriticalSet f c // z.1 < x} ≃ {w : precriticalSet f c // f x < w.1} :=
      Equiv.ofBijective
        (fun z ↦ ⟨⟨f z.1.1, (hf.firstVisitTime_eq_succ_of_ne z.1.2 (z.2.trans hx.2).ne).1⟩,
          hf.strictAntiOn_left ⟨(hf.mem_Ioo_of_mem_precriticalSet z.1.2).1.le, z.2.trans hx.2⟩
            hx z.2⟩)
        ⟨fun z₁ z₂ heq ↦ Subtype.ext (Subtype.ext (hf.strictAntiOn_left.injOn
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z₁.1.2).1.le, z₁.2.trans hx.2⟩
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z₂.1.2).1.le, z₂.2.trans hx.2⟩
            (congr_arg (fun u ↦ u.1.1) heq))),
         fun w ↦ by
           have hwIoo : w.1.1 ∈ Ioo (limLeft f c) 1 :=
             ⟨(hf.limLeft_lt_apply hx).trans w.2, (hf.mem_Ioo_of_mem_precriticalSet w.1.2).2⟩
           obtain ⟨z, ⟨hzIoo, hfz⟩, _⟩ := hf.exists_left_preimage_of_mem_Ioo hwIoo
           have hzC : z ∈ precriticalSet f c :=
             (hf.mem_precriticalSet_iff_of_ne ⟨hzIoo.1.le, hzIoo.2.le.trans hf.c_lt_one.le⟩
               hzIoo.2.ne).mpr (hfz ▸ w.1.2)
           have hzx : z < x := by
             by_contra! hxz
             have := hf.strictAntiOn_left.antitoneOn hx ⟨hzIoo.1.le, hzIoo.2⟩ hxz
             linarith [w.2, hfz]
           exact ⟨⟨⟨z, hzC⟩, hzx⟩, Subtype.ext (Subtype.ext hfz)⟩⟩
    rw [← e.tsum_eq]
    congr 1; ext z
    exact hf.gamma_mul_weight_of_ne (z.2.trans hx.2).ne
  exact ⟨by linarith [hf.blowUpLength_sub_blowUpLeft_eq hfull (f x)],
    by linarith [hf.blowUpLength_sub_blowUpRight_eq hfull (f x)]⟩

/-- Exterior left-branch critical endpoint identity:
`L - γ * blowUpLeft f c c = blowUpRight f c (limLeft f c)`. -/
theorem blowUpExtLeft_self_eq_blowUpRight_limLeft (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpLength f c - blowUpGamma f c * blowUpLeft f c c = blowUpRight f c (limLeft f c) := by
  set γ := blowUpGamma f c
  have h1 : γ * blowUpLeft f c c =
      ∑' w : {w : precriticalSet f c // limLeft f c < w.1}, γ⁻¹ ^ firstVisitTime f c w.1 := by
    rw [blowUpLeft_of_ne_full hfull, ← tsum_mul_left]
    let e : {z : precriticalSet f c // z.1 < c} ≃
        {w : precriticalSet f c // limLeft f c < w.1} :=
      Equiv.ofBijective
        (fun z ↦ ⟨⟨f z.1.1, (hf.firstVisitTime_eq_succ_of_ne z.1.2 z.2.ne).1⟩,
          hf.limLeft_lt_apply ⟨(hf.mem_Ioo_of_mem_precriticalSet z.1.2).1.le, z.2⟩⟩)
        ⟨fun z₁ z₂ heq ↦ Subtype.ext (Subtype.ext (hf.strictAntiOn_left.injOn
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z₁.1.2).1.le, z₁.2⟩
            ⟨(hf.mem_Ioo_of_mem_precriticalSet z₂.1.2).1.le, z₂.2⟩
            (congr_arg (fun u ↦ u.1.1) heq))),
         fun w ↦ by
           have hwIoo : w.1.1 ∈ Ioo (limLeft f c) 1 :=
             ⟨w.2, (hf.mem_Ioo_of_mem_precriticalSet w.1.2).2⟩
           obtain ⟨z, ⟨hzIoo, hfz⟩, _⟩ := hf.exists_left_preimage_of_mem_Ioo hwIoo
           have hzC : z ∈ precriticalSet f c :=
             (hf.mem_precriticalSet_iff_of_ne ⟨hzIoo.1.le, hzIoo.2.le.trans hf.c_lt_one.le⟩
               hzIoo.2.ne).mpr (hfz ▸ w.1.2)
           exact ⟨⟨⟨z, hzC⟩, hzIoo.2⟩, Subtype.ext (Subtype.ext hfz)⟩⟩
    rw [← e.tsum_eq]
    congr 1; ext z
    exact hf.gamma_mul_weight_of_ne z.2.ne
  linarith [hf.blowUpLength_sub_blowUpRight_eq hfull (limLeft f c)]

/-- Exterior right-branch coordinate formula for `x ∈ (c, 1]`:
`γ * (L - blowUpRight f c x) = blowUpLeft f c (f x)` and
`γ * (L - blowUpLeft f c x) = blowUpRight f c (f x)`. -/
theorem blowUpExtRight_coord (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x : ℝ} (hx : x ∈ Ioc c 1) :
    blowUpGamma f c * (blowUpLength f c - blowUpRight f c x) = blowUpLeft f c (f x) ∧
      blowUpGamma f c * (blowUpLength f c - blowUpLeft f c x) = blowUpRight f c (f x) := by
  set γ := blowUpGamma f c
  have h1 : γ * (blowUpLength f c - blowUpRight f c x) = blowUpLeft f c (f x) := by
    rw [hf.blowUpLength_sub_blowUpRight_eq hfull x, blowUpLeft_of_ne_full hfull, ← tsum_mul_left]
    let e : {z : precriticalSet f c // x < z.1} ≃ {w : precriticalSet f c // w.1 < f x} :=
      Equiv.ofBijective
        (fun z ↦ ⟨⟨f z.1.1, (hf.firstVisitTime_eq_succ_of_ne z.1.2 (hx.1.trans z.2).ne').1⟩,
          hf.strictAntiOn_right hx
            ⟨hx.1.trans z.2, (hf.mem_Ioo_of_mem_precriticalSet z.1.2).2.le⟩ z.2⟩)
        ⟨fun z₁ z₂ heq ↦ Subtype.ext (Subtype.ext (hf.strictAntiOn_right.injOn
            ⟨hx.1.trans z₁.2, (hf.mem_Ioo_of_mem_precriticalSet z₁.1.2).2.le⟩
            ⟨hx.1.trans z₂.2, (hf.mem_Ioo_of_mem_precriticalSet z₂.1.2).2.le⟩
            (congr_arg (fun u ↦ u.1.1) heq))),
         fun w ↦ by
           have hwIoo : w.1.1 ∈ Ioo 0 (limRight f c) :=
             ⟨(hf.mem_Ioo_of_mem_precriticalSet w.1.2).1, w.2.trans (hf.apply_lt_limRight hx)⟩
           obtain ⟨z, ⟨hzIoo, hfz⟩, _⟩ := hf.exists_right_preimage_of_mem_Ioo hwIoo
           have hzC : z ∈ precriticalSet f c :=
             (hf.mem_precriticalSet_iff_of_ne ⟨hf.c_pos.le.trans hzIoo.1.le, hzIoo.2.le⟩
               hzIoo.1.ne').mpr (hfz ▸ w.1.2)
           have hxz : x < z := by
             by_contra! hzx
             have := hf.strictAntiOn_right.antitoneOn ⟨hzIoo.1, hzIoo.2.le⟩ hx hzx
             linarith [w.2, hfz]
           exact ⟨⟨⟨z, hzC⟩, hxz⟩, Subtype.ext (Subtype.ext hfz)⟩⟩
    rw [← e.tsum_eq]
    congr 1; ext z
    exact hf.gamma_mul_weight_of_ne (hx.1.trans z.2).ne'
  have h2 : γ * (blowUpLength f c - blowUpLeft f c x) = blowUpRight f c (f x) := by
    rw [hf.blowUpLength_sub_blowUpLeft_eq hfull x, blowUpRight_of_ne_full hfull, ← tsum_mul_left]
    let e : {z : precriticalSet f c // x ≤ z.1} ≃ {w : precriticalSet f c // w.1 ≤ f x} :=
      Equiv.ofBijective
        (fun z ↦ ⟨⟨f z.1.1,
            (hf.firstVisitTime_eq_succ_of_ne z.1.2 (hx.1.trans_le z.2).ne').1⟩,
          hf.strictAntiOn_right.antitoneOn hx
            ⟨hx.1.trans_le z.2, (hf.mem_Ioo_of_mem_precriticalSet z.1.2).2.le⟩ z.2⟩)
        ⟨fun z₁ z₂ heq ↦ Subtype.ext (Subtype.ext (hf.strictAntiOn_right.injOn
            ⟨hx.1.trans_le z₁.2, (hf.mem_Ioo_of_mem_precriticalSet z₁.1.2).2.le⟩
            ⟨hx.1.trans_le z₂.2, (hf.mem_Ioo_of_mem_precriticalSet z₂.1.2).2.le⟩
            (congr_arg (fun u ↦ u.1.1) heq))),
         fun w ↦ by
           have hwIoo : w.1.1 ∈ Ioo 0 (limRight f c) :=
             ⟨(hf.mem_Ioo_of_mem_precriticalSet w.1.2).1, w.2.trans_lt (hf.apply_lt_limRight hx)⟩
           obtain ⟨z, ⟨hzIoo, hfz⟩, _⟩ := hf.exists_right_preimage_of_mem_Ioo hwIoo
           have hzC : z ∈ precriticalSet f c :=
             (hf.mem_precriticalSet_iff_of_ne ⟨hf.c_pos.le.trans hzIoo.1.le, hzIoo.2.le⟩
               hzIoo.1.ne').mpr (hfz ▸ w.1.2)
           have hxz : x ≤ z := by
             by_contra! hzx
             have := hf.strictAntiOn_right ⟨hzIoo.1, hzIoo.2.le⟩ hx hzx
             linarith [w.2, hfz]
           exact ⟨⟨⟨z, hzC⟩, hxz⟩, Subtype.ext (Subtype.ext hfz)⟩⟩
    rw [← e.tsum_eq]
    congr 1; ext z
    exact hf.gamma_mul_weight_of_ne (hx.1.trans_le z.2).ne'
  exact ⟨h1, h2⟩

/-- Exterior right-branch critical endpoint identity:
`γ * (L - blowUpRight f c c) = blowUpLeft f c (limRight f c)`. -/
theorem blowUpExtRight_self_eq_blowUpLeft_limRight (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpGamma f c * (blowUpLength f c - blowUpRight f c c) = blowUpLeft f c (limRight f c) := by
  set γ := blowUpGamma f c
  rw [hf.blowUpLength_sub_blowUpRight_eq hfull c, blowUpLeft_of_ne_full hfull, ← tsum_mul_left]
  let e : {z : precriticalSet f c // c < z.1} ≃
      {w : precriticalSet f c // w.1 < limRight f c} :=
    Equiv.ofBijective
      (fun z ↦ ⟨⟨f z.1.1, (hf.firstVisitTime_eq_succ_of_ne z.1.2 z.2.ne').1⟩,
        hf.apply_lt_limRight ⟨z.2, (hf.mem_Ioo_of_mem_precriticalSet z.1.2).2.le⟩⟩)
      ⟨fun z₁ z₂ heq ↦ Subtype.ext (Subtype.ext (hf.strictAntiOn_right.injOn
          ⟨z₁.2, (hf.mem_Ioo_of_mem_precriticalSet z₁.1.2).2.le⟩
          ⟨z₂.2, (hf.mem_Ioo_of_mem_precriticalSet z₂.1.2).2.le⟩
          (congr_arg (fun u ↦ u.1.1) heq))),
       fun w ↦ by
         have hwIoo : w.1.1 ∈ Ioo 0 (limRight f c) :=
           ⟨(hf.mem_Ioo_of_mem_precriticalSet w.1.2).1, w.2⟩
         obtain ⟨z, ⟨hzIoo, hfz⟩, _⟩ := hf.exists_right_preimage_of_mem_Ioo hwIoo
         have hzC : z ∈ precriticalSet f c :=
           (hf.mem_precriticalSet_iff_of_ne ⟨hf.c_pos.le.trans hzIoo.1.le, hzIoo.2.le⟩
             hzIoo.1.ne').mpr (hfz ▸ w.1.2)
         exact ⟨⟨⟨z, hzC⟩, hzIoo.1⟩, Subtype.ext (Subtype.ext hfz)⟩⟩
  rw [← e.tsum_eq]
  congr 1; ext z
  exact hf.gamma_mul_weight_of_ne z.2.ne'

end IsDecreasingLorenzMap

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

private noncomputable def blowUpWeightAux (f : ℝ → ℝ) (c : ℝ) (y : precriticalSet f c) : ℝ :=
  (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1

private theorem blowUpWeightAux_pos (f : ℝ → ℝ) (c : ℝ) (y : precriticalSet f c) :
    0 < blowUpWeightAux f c y := by
  dsimp [blowUpWeightAux]; have := blowUpGamma_pos f c; positivity

/-- Strict separation of cumulative coordinates: for `x < y` in `[0, 1]`,
`blowUpRight f c x < blowUpLeft f c y`. -/
theorem blowUpRight_lt_blowUpLeft_of_lt (hf : IsExpansiveDecreasingLorenzMap f c) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    blowUpRight f c x < blowUpLeft f c y := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rwa [blowUpRight_of_eq_full hfull hx, blowUpLeft_of_eq_full hfull hy]
  · have hD := hf.isDecreasingLorenzMap
    have hdiff := hD.blowUpLeft_sub_blowUpRight_eq hfull hxy
    obtain ⟨w, hwIoo, hwC⟩ := hf.nonempty_Ioo_inter_precriticalSet hx.1 hxy hy.2
    let w₀ : {z : precriticalSet f c // x < z.1 ∧ z.1 < y} := ⟨⟨w, hwC⟩, hwIoo⟩
    have hsum_sub : Summable (fun u : {z : precriticalSet f c // x < z.1 ∧ z.1 < y} ↦
        blowUpWeightAux f c u.1) :=
      (hD.summable_and_blowUpLength_eq_tsum_level hfull).1.comp_injective Subtype.val_injective
    have hpos : 0 < ∑' u : {z : precriticalSet f c // x < z.1 ∧ z.1 < y},
        blowUpWeightAux f c u.1 := by
      have hle := hsum_sub.sum_le_tsum ({w₀} : Finset _)
        (fun u _ ↦ (blowUpWeightAux_pos f c u.1).le)
      rw [Finset.sum_singleton] at hle
      exact lt_of_lt_of_le (blowUpWeightAux_pos f c w₀.1) hle
    dsimp [blowUpWeightAux] at hpos
    linarith

theorem blowUpLeft_mem_Icc (hf : IsExpansiveDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) : blowUpLeft f c x ∈ Icc 0 (blowUpLength f c) := by
  have hD := hf.isDecreasingLorenzMap
  refine ⟨?_, ?_⟩
  · rcases hx.1.eq_or_lt with rfl | hpos
    · rw [hD.blowUpLeft_zero]
    · exact hD.blowUpRight_zero ▸
        (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨le_rfl, zero_le_one⟩ hx hpos).le
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rw [hD.blowUpLeft_one]
    · exact hD.blowUpLeft_one ▸ (hD.blowUpLeft_le_blowUpRight x).trans
        (hf.blowUpRight_lt_blowUpLeft_of_lt hx ⟨zero_le_one, le_rfl⟩ hlt).le

theorem blowUpRight_mem_Icc (hf : IsExpansiveDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) : blowUpRight f c x ∈ Icc 0 (blowUpLength f c) := by
  have hD := hf.isDecreasingLorenzMap
  refine ⟨(hf.blowUpLeft_mem_Icc hx).1.trans (hD.blowUpLeft_le_blowUpRight x), ?_⟩
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [hD.blowUpRight_one]
  · exact hD.blowUpLeft_one ▸
      (hf.blowUpRight_lt_blowUpLeft_of_lt hx ⟨zero_le_one, le_rfl⟩ hlt).le

theorem blowUpLeft_c_pos (hf : IsExpansiveDecreasingLorenzMap f c) :
    0 < blowUpLeft f c c := by
  have hD := hf.isDecreasingLorenzMap
  simpa [hD.blowUpRight_zero] using
    hf.blowUpRight_lt_blowUpLeft_of_lt ⟨le_rfl, zero_le_one⟩ hD.c_mem_Icc hD.c_pos

theorem blowUpRight_c_lt_blowUpLength (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpRight f c c < blowUpLength f c := by
  have hD := hf.isDecreasingLorenzMap
  simpa [hD.blowUpLeft_one] using
    hf.blowUpRight_lt_blowUpLeft_of_lt hD.c_mem_Icc ⟨zero_le_one, le_rfl⟩ hD.c_lt_one

/-- Left-continuity of `blowUpLeft f c` on `(0, 1]`. -/
theorem tendsto_blowUpLeft_nhdsLT (hf : IsExpansiveDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioc 0 1) :
    Tendsto (blowUpLeft f c) (𝓝[<] x) (𝓝 (blowUpLeft f c x)) := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · have hcont : Continuous (fun y : ℝ ↦ max (0 : ℝ) (min 1 y)) := by fun_prop
    have heq : blowUpLeft f c = fun y : ℝ ↦ max 0 (min 1 y) := by
      ext y; classical rw [blowUpLeft_def, ite_eq_left hfull]
    rw [heq]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hD := hf.isDecreasingLorenzMap
    have hsum_all : Summable (blowUpWeightAux f c) :=
      (hD.summable_and_blowUpLength_eq_tsum_level hfull).1
    rw [Metric.tendsto_nhds]; intro ε hε
    have hsum : HasSum (fun u : {z : precriticalSet f c // z.1 < x} ↦
        blowUpWeightAux f c u.1) (blowUpLeft f c x) := by
      rw [blowUpLeft_of_ne_full hfull]
      exact (hsum_all.comp_injective Subtype.val_injective).hasSum
    obtain ⟨F, hF⟩ :=
      ((tendsto_order.mp hsum).1 (blowUpLeft f c x - ε) (by linarith)).exists
    by_cases hFne : F.Nonempty
    · let m : ℝ := F.sup' hFne fun u ↦ u.1.1
      have hm_lt : m < x := (Finset.sup'_lt_iff hFne).mpr fun u _ ↦ u.2
      have hm_pos : 0 < m := by
        obtain ⟨u₀, hu₀⟩ := hFne
        exact (hD.mem_Ioo_of_mem_precriticalSet u₀.1.2).1.trans_le
          (Finset.le_sup' (fun u : {z : precriticalSet f c // z.1 < x} ↦ u.1.1) hu₀)
      filter_upwards [Ioo_mem_nhdsLT hm_lt] with y hy
      have hyIcc : y ∈ Icc 0 1 := ⟨hm_pos.le.trans hy.1.le, hy.2.le.trans hx.2⟩
      have hle_yx : blowUpLeft f c y ≤ blowUpLeft f c x :=
        (hD.blowUpLeft_le_blowUpRight y).trans
          (hf.blowUpRight_lt_blowUpLeft_of_lt hyIcc ⟨hx.1.le, hx.2⟩ hy.2).le
      have hge_y : ∑ u ∈ F, blowUpWeightAux f c u.1 ≤ blowUpLeft f c y := by
        rw [blowUpLeft_of_ne_full hfull]
        let emb : ∀ u ∈ F, {z : precriticalSet f c // z.1 < y} := fun u hu ↦
          ⟨u.1, (Finset.le_sup' (fun v : {z : precriticalSet f c // z.1 < x} ↦ v.1.1) hu
            ).trans_lt hy.1⟩
        have hsum_y : Summable (fun v : {z : precriticalSet f c // z.1 < y} ↦
            blowUpWeightAux f c v.1) :=
          hsum_all.comp_injective Subtype.val_injective
        let Fy : Finset {z : precriticalSet f c // z.1 < y} :=
          F.attach.image fun u ↦ emb u.1 u.2
        have hinj : InjOn (fun u : {u // u ∈ F} ↦ emb u.1 u.2) F.attach := fun u₁ _ u₂ _ heq ↦
          Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun v ↦ v.1.1) heq)))
        have heq_sum : ∑ v ∈ Fy, blowUpWeightAux f c v.1 =
            ∑ u ∈ F, blowUpWeightAux f c u.1 := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_attach F fun u ↦ blowUpWeightAux f c u.1
        exact heq_sum ▸ hsum_y.sum_le_tsum Fy
          fun v _ ↦ (blowUpWeightAux_pos f c v.1).le
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      rw [hFne, Finset.sum_empty] at hF
      filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
      have hyIcc : y ∈ Icc 0 1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
      have h0 : 0 ≤ blowUpLeft f c y := (hf.blowUpLeft_mem_Icc hyIcc).1
      have hle_yx : blowUpLeft f c y ≤ blowUpLeft f c x :=
        (hD.blowUpLeft_le_blowUpRight y).trans
          (hf.blowUpRight_lt_blowUpLeft_of_lt hyIcc ⟨hx.1.le, hx.2⟩ hy.2).le
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩

/-- Right-continuity of `blowUpRight f c` on `[0, 1)`. -/
theorem tendsto_blowUpRight_nhdsGT (hf : IsExpansiveDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ico 0 1) :
    Tendsto (blowUpRight f c) (𝓝[>] x) (𝓝 (blowUpRight f c x)) := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · have hcont : Continuous (fun y : ℝ ↦ max (0 : ℝ) (min 1 y)) := by fun_prop
    have heq : blowUpRight f c = fun y : ℝ ↦ max 0 (min 1 y) := by
      ext y; classical rw [blowUpRight_def, ite_eq_left hfull]
    rw [heq]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hD := hf.isDecreasingLorenzMap
    have hsum_all : Summable (blowUpWeightAux f c) :=
      (hD.summable_and_blowUpLength_eq_tsum_level hfull).1
    rw [Metric.tendsto_nhds]; intro ε hε
    have hsum : HasSum (fun u : {z : precriticalSet f c // x < z.1} ↦
        blowUpWeightAux f c u.1)
        (blowUpLength f c - blowUpRight f c x) := by
      rw [hD.blowUpLength_sub_blowUpRight_eq hfull x]
      exact (hsum_all.comp_injective Subtype.val_injective).hasSum
    obtain ⟨F, hF⟩ := ((tendsto_order.mp hsum).1
      (blowUpLength f c - blowUpRight f c x - ε) (by linarith)).exists
    by_cases hFne : F.Nonempty
    · let m : ℝ := F.inf' hFne fun u ↦ u.1.1
      have hm_gt : x < m := (Finset.lt_inf'_iff hFne).mpr fun u _ ↦ u.2
      have hm_lt1 : m < 1 := by
        obtain ⟨u₀, hu₀⟩ := hFne
        exact (Finset.inf'_le (fun u : {z : precriticalSet f c // x < z.1} ↦ u.1.1) hu₀
          ).trans_lt (hD.mem_Ioo_of_mem_precriticalSet u₀.1.2).2
      filter_upwards [Ioo_mem_nhdsGT hm_gt] with y hy
      have hyIcc : y ∈ Icc 0 1 := ⟨hx.1.trans hy.1.le, hy.2.le.trans hm_lt1.le⟩
      have hge_xy : blowUpRight f c x ≤ blowUpRight f c y :=
        (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hx.1, hx.2.le⟩ hyIcc hy.1).le.trans
          (hD.blowUpLeft_le_blowUpRight y)
      have hge_sub : ∑ u ∈ F, blowUpWeightAux f c u.1 ≤
          blowUpLength f c - blowUpRight f c y := by
        rw [hD.blowUpLength_sub_blowUpRight_eq hfull y]
        let emb : ∀ u ∈ F, {z : precriticalSet f c // y < z.1} := fun u hu ↦
          ⟨u.1, hy.2.trans_le
            (Finset.inf'_le (fun v : {z : precriticalSet f c // x < z.1} ↦ v.1.1) hu)⟩
        have hsum_y : Summable (fun v : {z : precriticalSet f c // y < z.1} ↦
            blowUpWeightAux f c v.1) :=
          hsum_all.comp_injective Subtype.val_injective
        let Fy : Finset {z : precriticalSet f c // y < z.1} :=
          F.attach.image fun u ↦ emb u.1 u.2
        have hinj : InjOn (fun u : {u // u ∈ F} ↦ emb u.1 u.2) F.attach := fun u₁ _ u₂ _ heq ↦
          Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun v ↦ v.1.1) heq)))
        have heq_sum : ∑ v ∈ Fy, blowUpWeightAux f c v.1 =
            ∑ u ∈ F, blowUpWeightAux f c u.1 := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_attach F fun u ↦ blowUpWeightAux f c u.1
        exact heq_sum ▸ hsum_y.sum_le_tsum Fy
          fun v _ ↦ (blowUpWeightAux_pos f c v.1).le
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      rw [hFne, Finset.sum_empty] at hF
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      have hyIcc : y ∈ Icc 0 1 := ⟨hx.1.trans hy.1.le, hy.2.le⟩
      have hge_xy : blowUpRight f c x ≤ blowUpRight f c y :=
        (hf.blowUpRight_lt_blowUpLeft_of_lt ⟨hx.1, hx.2.le⟩ hyIcc hy.1).le.trans
          (hD.blowUpLeft_le_blowUpRight y)
      have hle_L : blowUpRight f c y ≤ blowUpLength f c := (hf.blowUpRight_mem_Icc hyIcc).2
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩

private theorem le_blowUpCollapse_of_blowUpLeft_le {x t : ℝ} (hx : x ∈ Icc 0 1)
    (ht : blowUpLeft f c x ≤ t) : x ≤ blowUpCollapse f c t := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rw [blowUpLeft_of_eq_full hfull hx] at ht
    classical rw [blowUpCollapse_def, ite_eq_left hfull]
    exact le_max_of_le_right (le_min hx.2 ht)
  · classical
    rw [blowUpCollapse_def, ite_eq_right hfull]
    have hbdd : BddAbove ({(0 : ℝ)} ∪ {y ∈ Icc 0 1 | blowUpLeft f c y ≤ t}) := by
      refine ⟨1, ?_⟩; rintro r (rfl | ⟨hr, _⟩); exacts [zero_le_one, hr.2]
    exact le_csSup hbdd (Or.inr ⟨hx, ht⟩)

private theorem blowUpCollapse_le_of_le_blowUpRight (hf : IsExpansiveDecreasingLorenzMap f c)
    {x t : ℝ} (hx : x ∈ Icc 0 1) (ht : t ≤ blowUpRight f c x) :
    blowUpCollapse f c t ≤ x := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rw [blowUpRight_of_eq_full hfull hx] at ht
    classical rw [blowUpCollapse_def, ite_eq_left hfull]
    exact max_le hx.1 ((min_le_right 1 t).trans ht)
  · classical
    rw [blowUpCollapse_def, ite_eq_right hfull]
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro y (rfl | ⟨hy, hyt⟩)
    · exact hx.1
    · by_contra! hxy
      exact (hf.blowUpRight_lt_blowUpLeft_of_lt hx hy hxy).not_ge (hyt.trans ht)

/-- Any `t ∈ [blowUpLeft f c x, blowUpRight f c x]` collapses under `blowUpCollapse f c` to `x`. -/
theorem blowUpCollapse_eq_of_mem_Icc (hf : IsExpansiveDecreasingLorenzMap f c) {x t : ℝ}
    (hx : x ∈ Icc 0 1) (ht : t ∈ Icc (blowUpLeft f c x) (blowUpRight f c x)) :
    blowUpCollapse f c t = x :=
  le_antisymm (hf.blowUpCollapse_le_of_le_blowUpRight hx ht.2)
    (le_blowUpCollapse_of_blowUpLeft_le hx ht.1)

@[simp]
theorem blowUpCollapse_zero (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpCollapse f c 0 = 0 :=
  hf.blowUpCollapse_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩
    ⟨hf.isDecreasingLorenzMap.blowUpLeft_zero.le, hf.isDecreasingLorenzMap.blowUpRight_zero.ge⟩

@[simp]
theorem blowUpCollapse_blowUpLength (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpCollapse f c (blowUpLength f c) = 1 :=
  hf.blowUpCollapse_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩
    ⟨hf.isDecreasingLorenzMap.blowUpLeft_one.le, hf.isDecreasingLorenzMap.blowUpRight_one.ge⟩

/-- Exact fiber characterization of `blowUpCollapse f c` on `[0, L]`:
for every `x ∈ [0, 1]`, `Icc 0 L ∩ π ⁻¹' {x} = Icc (blowUpLeft f c x) (blowUpRight f c x)`. -/
theorem inter_preimage_blowUpCollapse_singleton (hf : IsExpansiveDecreasingLorenzMap f c)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    Icc 0 (blowUpLength f c) ∩ (blowUpCollapse f c) ⁻¹' {x} =
      Icc (blowUpLeft f c x) (blowUpRight f c x) := by
  ext t; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc]
  refine ⟨fun ⟨htL, hπt⟩ ↦ ⟨?_, ?_⟩, fun ht ↦
    ⟨⟨(hf.blowUpLeft_mem_Icc hx).1.trans ht.1, ht.2.trans (hf.blowUpRight_mem_Icc hx).2⟩,
      hf.blowUpCollapse_eq_of_mem_Icc hx ht⟩⟩
  · by_contra! hlt
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 fun h0 ↦ by
      rw [← h0, hf.isDecreasingLorenzMap.blowUpLeft_zero] at hlt
      exact htL.1.not_gt hlt
    have hev := (hf.tendsto_blowUpLeft_nhdsLT ⟨hx_pos, hx.2⟩).eventually (isOpen_Ioi.mem_nhds hlt)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp hev
    let a := max 0 u
    have hax : a < x := max_lt hx_pos hu
    let y := (a + x) / 2
    have hy_in' : y ∈ Ioo u x := ⟨by dsimp [y, a]; linarith [le_max_right 0 u],
      by dsimp [y]; linarith⟩
    have hy_Icc : y ∈ Icc 0 1 :=
      ⟨by dsimp [y, a]; linarith [le_max_left 0 u], hy_in'.2.le.trans hx.2⟩
    have hlt_y : t < blowUpLeft f c y := hsub hy_in'
    have hπ_le : blowUpCollapse f c t ≤ y := hf.blowUpCollapse_le_of_le_blowUpRight hy_Icc
      (hlt_y.le.trans (hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight y))
    linarith [hy_in'.2]
  · by_contra! hgt
    have hx_lt : x < 1 := lt_of_le_of_ne hx.2 fun h1 ↦ by
      rw [h1, hf.isDecreasingLorenzMap.blowUpRight_one] at hgt
      exact htL.2.not_gt hgt
    have hev := (hf.tendsto_blowUpRight_nhdsGT ⟨hx.1, hx_lt⟩).eventually (isOpen_Iio.mem_nhds hgt)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt).mp hev
    let b := min 1 u
    have hxb : x < b := lt_min hx_lt hu
    let y := (x + b) / 2
    have hy_in' : y ∈ Ioo x u := ⟨by dsimp [y]; linarith,
      by dsimp [y, b]; linarith [min_le_right 1 u]⟩
    have hy_Icc : y ∈ Icc 0 1 :=
      ⟨hx.1.trans hy_in'.1.le, by dsimp [y, b]; linarith [min_le_left 1 u]⟩
    have hgt_y : blowUpRight f c y < t := hsub hy_in'
    have hπ_ge : y ≤ blowUpCollapse f c t := le_blowUpCollapse_of_blowUpLeft_le hy_Icc
      ((hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight y).trans hgt_y.le)
    linarith [hy_in'.1]

/-- `blowUpCollapse f c` maps `[0, L]` surjectively onto `[0, 1]`. -/
theorem image_blowUpCollapse_Icc (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpCollapse f c '' Icc 0 (blowUpLength f c) = Icc 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨t, _, rfl⟩; exact blowUpCollapse_mem_Icc f c t) fun x hx ↦ ?_
  exact ⟨blowUpLeft f c x, hf.blowUpLeft_mem_Icc hx,
    hf.blowUpCollapse_eq_of_mem_Icc hx
      ⟨le_rfl, hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight x⟩⟩

/-- `blowUpCollapse f c` is continuous on `ℝ` (hence `ContinuousOn` on `[0, L]`). -/
theorem continuous_blowUpCollapse (hf : IsExpansiveDecreasingLorenzMap f c) :
    Continuous (blowUpCollapse f c) := by
  set π := blowUpCollapse f c
  have hmono := monotone_blowUpCollapse f c
  rw [continuous_iff_continuousAt]; intro t₀
  rw [Metric.continuousAt_iff']; intro ε hε
  have hlow : ∀ᶠ t in 𝓝 t₀, π t₀ - ε < π t := by
    by_cases h0 : π t₀ ≤ 0
    · exact Eventually.of_forall fun t ↦ by linarith [(blowUpCollapse_mem_Icc f c t).1]
    · push Not at h0
      let a := max 0 (π t₀ - ε / 2)
      have ha_Icc : a ∈ Icc 0 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [(blowUpCollapse_mem_Icc f c t₀).2])⟩
      have ha_lt : a < π t₀ := max_lt h0 (by linarith)
      obtain ⟨t₁, _, ht₁⟩ := hf.image_blowUpCollapse_Icc.symm ▸ ha_Icc
      have ht₁_lt : t₁ < t₀ := lt_of_not_ge fun hge ↦ (ht₁ ▸ ha_lt).not_ge (hmono hge)
      filter_upwards [isOpen_Ioi.mem_nhds ht₁_lt] with t ht
      have := hmono ht.le
      linarith [le_max_right 0 (π t₀ - ε / 2)]
  have hhigh : ∀ᶠ t in 𝓝 t₀, π t < π t₀ + ε := by
    by_cases h1 : 1 ≤ π t₀
    · exact Eventually.of_forall fun t ↦ by linarith [(blowUpCollapse_mem_Icc f c t).2]
    · push Not at h1
      let b := min 1 (π t₀ + ε / 2)
      have hb_Icc : b ∈ Icc 0 1 :=
        ⟨le_min zero_le_one (by linarith [(blowUpCollapse_mem_Icc f c t₀).1]), min_le_left _ _⟩
      have hb_gt : π t₀ < b := lt_min h1 (by linarith)
      obtain ⟨t₂, _, ht₂⟩ := hf.image_blowUpCollapse_Icc.symm ▸ hb_Icc
      have ht₂_gt : t₀ < t₂ := lt_of_not_ge fun hle ↦ (ht₂ ▸ hb_gt).not_ge (hmono hle)
      filter_upwards [isOpen_Iio.mem_nhds ht₂_gt] with t ht
      have := hmono ht.le
      linarith [min_le_right 1 (π t₀ + ε / 2)]
  filter_upwards [hlow, hhigh] with t ht1 ht2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Exterior branch semiconjugacies and critical endpoint identities on `[0, L]`. -/
theorem blowUpCollapse_comp_extBranches (hf : IsExpansiveDecreasingLorenzMap f c) :
    (∀ t ∈ Ico 0 (blowUpLeft f c c),
      blowUpCollapse f c (blowUpExtLeft f c t) = f (blowUpCollapse f c t)) ∧
    blowUpCollapse f c (blowUpExtLeft f c (blowUpLeft f c c)) = limLeft f c ∧
    (∀ t ∈ Ioc (blowUpRight f c c) (blowUpLength f c),
      blowUpCollapse f c (blowUpExtRight f c t) = f (blowUpCollapse f c t)) ∧
    blowUpCollapse f c (blowUpExtRight f c (blowUpRight f c c)) = limRight f c := by
  have hD := hf.isDecreasingLorenzMap
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · have hπ_id : ∀ y ∈ Icc (0 : ℝ) 1, blowUpCollapse f c y = y := fun y hy ↦ by
      classical rw [blowUpCollapse_def, ite_eq_left hfull, min_eq_right hy.2, max_eq_right hy.1]
    have heL : blowUpLeft f c c = c := blowUpLeft_of_eq_full hfull hD.c_mem_Icc
    have heR : blowUpRight f c c = c := blowUpRight_of_eq_full hfull hD.c_mem_Icc
    have hL1 : blowUpLength f c = 1 := blowUpLength_of_eq_full hfull
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
    · rw [heL] at ht
      have ht01 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.le.trans hD.c_lt_one.le⟩
      classical rw [blowUpExtLeft_def, ite_eq_left hfull, leftCompletedMap_of_ne f ht.2.ne,
        hπ_id (f t) (hD.mapsTo ht01), hπ_id t ht01]
    · rw [heL]
      classical rw [blowUpExtLeft_def, ite_eq_left hfull, leftCompletedMap_self,
        hπ_id _ hD.limLeft_mem_Icc]
    · rw [heR, hL1] at ht
      have ht01 : t ∈ Icc 0 1 := ⟨hD.c_pos.le.trans ht.1.le, ht.2⟩
      classical rw [blowUpExtRight_def, ite_eq_left hfull, rightCompletedMap_of_ne f ht.1.ne',
        hπ_id (f t) (hD.mapsTo ht01), hπ_id t ht01]
    · rw [heR]
      classical rw [blowUpExtRight_def, ite_eq_left hfull, rightCompletedMap_self,
        hπ_id _ hD.limRight_mem_Icc]
  · refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
    · let x := blowUpCollapse f c t
      have htL : t ∈ Icc 0 (blowUpLength f c) :=
        ⟨ht.1, ht.2.le.trans (hf.blowUpLeft_mem_Icc hD.c_mem_Icc).2⟩
      have hx01 : x ∈ Icc 0 1 := blowUpCollapse_mem_Icc f c t
      have ht_fib : t ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) := by
        rw [← hf.inter_preimage_blowUpCollapse_singleton hx01]; exact ⟨htL, rfl⟩
      have hxc : x < c := by
        by_contra! hcx
        rcases hcx.eq_or_lt with hEq | hgt
        · exact ht.2.not_ge (hEq ▸ ht_fib.1)
        · exact ht.2.not_ge ((hD.blowUpLeft_le_blowUpRight c).trans
            ((hf.blowUpRight_lt_blowUpLeft_of_lt hD.c_mem_Icc hx01 hgt).le.trans ht_fib.1))
      obtain ⟨hc1, hc2⟩ := hD.blowUpExtLeft_coord hfull ⟨hx01.1, hxc⟩
      have hγ_pos := blowUpGamma_pos f c
      rw [blowUpExtLeft_of_ne_full hfull]
      exact hf.blowUpCollapse_eq_of_mem_Icc (hD.mapsTo hx01)
        ⟨by nlinarith [ht_fib.2], by nlinarith [ht_fib.1]⟩
    · rw [blowUpExtLeft_of_ne_full hfull, hD.blowUpExtLeft_self_eq_blowUpRight_limLeft hfull]
      exact hf.blowUpCollapse_eq_of_mem_Icc hD.limLeft_mem_Icc
        ⟨hD.blowUpLeft_le_blowUpRight _, le_rfl⟩
    · let x := blowUpCollapse f c t
      have htL : t ∈ Icc 0 (blowUpLength f c) :=
        ⟨(hf.blowUpRight_mem_Icc hD.c_mem_Icc).1.trans ht.1.le, ht.2⟩
      have hx01 : x ∈ Icc 0 1 := blowUpCollapse_mem_Icc f c t
      have ht_fib : t ∈ Icc (blowUpLeft f c x) (blowUpRight f c x) := by
        rw [← hf.inter_preimage_blowUpCollapse_singleton hx01]; exact ⟨htL, rfl⟩
      have hcx : c < x := by
        by_contra! hxc
        rcases hxc.eq_or_lt with hEq | hlt
        · exact ht.1.not_ge (hEq ▸ ht_fib.2)
        · exact ht.1.not_ge (ht_fib.2.trans
            ((hf.blowUpRight_lt_blowUpLeft_of_lt hx01 hD.c_mem_Icc hlt).le.trans
              (hD.blowUpLeft_le_blowUpRight c)))
      obtain ⟨hc1, hc2⟩ := hD.blowUpExtRight_coord hfull ⟨hcx, hx01.2⟩
      have hγ_pos := blowUpGamma_pos f c
      rw [blowUpExtRight_of_ne_full hfull]
      exact hf.blowUpCollapse_eq_of_mem_Icc (hD.mapsTo hx01)
        ⟨by nlinarith [ht_fib.2], by nlinarith [ht_fib.1]⟩
    · rw [blowUpExtRight_of_ne_full hfull, hD.blowUpExtRight_self_eq_blowUpLeft_limRight hfull]
      exact hf.blowUpCollapse_eq_of_mem_Icc hD.limRight_mem_Icc
        ⟨le_rfl, hD.blowUpLeft_le_blowUpRight _⟩

end IsExpansiveDecreasingLorenzMap

end Papers.arxiv_2610_03327
