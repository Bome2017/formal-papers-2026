module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10575.HyperbolicAutomorphism
public import Papers.arxiv_2603_10575.HyperbolicNonAutomorphism
public import Papers.arxiv_2603_10575.ParabolicAndFixedPoint

/-!
# Main Characterization of Positive Shadowing on $H^2(\mathbb{D})$

This module combines the case-by-case analyses of fixed-point, parabolic, hyperbolic
automorphism, and hyperbolic type I composition operators under standard Lean axioms to prove the
main theorem of `arXiv:2603.10575`: a linear fractional composition operator `lftCompOp φ` on
`TauCeti.HardySpace` (`H²(𝔻)`) has the positive shadowing property if and only if `φ` is a
hyperbolic automorphism (`IsHA`) or a hyperbolic non-automorphism of type I (`IsHNAI`).

## Main declarations

- `not_hasPositiveShadowing_lftCompOp_of_isIdentityOnDisk`: the identity self-map fails positive
  shadowing.
- `hasPositiveShadowing_lftCompOp_iff`: full characterization of
  `HasPositiveShadowing (lftCompOp φ)` on `TauCeti.HardySpace`.
- `areSimilar_lftDiskHardyCompOp_two_lftCompOp`,
  `hasPositiveShadowing_lftDiskHardyCompOp_two_iff`: equivalent characterization on
  `Complex.DiskHardySpace 2`.
- Canonical-form classification lemmas and concrete domain witnesses across all eight classes of
  linear fractional self-maps.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`):
- Table 1 (`Arquivo_corrigido.tex:59-96`): positive shadowing summary across canonical forms.
- Theorem 2.6 (`\label{Theorem}`, `Arquivo_corrigido.tex:222-223`):
  `hasPositiveShadowing_lftCompOp_iff` and `hasPositiveShadowing_lftDiskHardyCompOp_two_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Metric Set
open scoped OnePoint

private lemma not_isIdentityOnDisk_of_mem_ball_ne {φ : LinearFractionalSelfMap} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : φ z ≠ z) : ¬ φ.IsIdentityOnDisk :=
  fun hid ↦ hne (φ.isIdentityOnDisk_iff.mp hid hz)

private lemma not_isIdentityOnDisk_of_fixedPoints_eq {φ : LinearFractionalSelfMap}
    (hfix : φ.fixedPoints = {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)} ∨
      φ.fixedPoints = {((1 : ℂ) : OnePoint ℂ)} ∨
      φ.fixedPoints = {((1 : ℂ) : OnePoint ℂ), ∞}) :
    ¬ φ.IsIdentityOnDisk := fun hid ↦ by
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hmem : ((1 / 2 : ℂ) : OnePoint ℂ) ∈ φ.fixedPoints :=
    (φ.coe_mem_fixedPoints_disk_iff hz).mpr (φ.isIdentityOnDisk_iff.mp hid hz)
  rcases hfix with h | h | h
  · rw [h] at hmem
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe] at hmem
    norm_num at hmem
  · rw [h] at hmem
    simp only [mem_singleton_iff, OnePoint.coe_eq_coe] at hmem
    norm_num at hmem
  · rw [h] at hmem
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe,
      OnePoint.coe_ne_infty, or_false] at hmem
    norm_num at hmem

/-- A linear fractional self-map equal to the identity on the open unit disk fixes `0`, so its
induced composition operator on `TauCeti.HardySpace` fails positive shadowing. -/
theorem not_hasPositiveShadowing_lftCompOp_of_isIdentityOnDisk {φ : LinearFractionalSelfMap}
    (hφ : φ.IsIdentityOnDisk) : ¬ HasPositiveShadowing (lftCompOp φ) :=
  lftCompOp_not_hasPositiveShadowing_of_fixedPt φ (mem_ball_self zero_lt_one)
    (φ.isIdentityOnDisk_iff.mp hφ (mem_ball_self zero_lt_one))

/-- Main characterization of positive shadowing for linear fractional composition operators on
`TauCeti.HardySpace`: `lftCompOp φ` has the positive shadowing property if and only if `φ` is a
hyperbolic automorphism or a hyperbolic non-automorphism of type I. -/
theorem hasPositiveShadowing_lftCompOp_iff (φ : LinearFractionalSelfMap) :
    HasPositiveShadowing (lftCompOp φ) ↔ φ.IsHA ∨ φ.IsHNAI := by
  constructor
  · intro hshad
    rcases φ.classification_exhaustive with
        hid | hea | hlox | hpa | hpna | hha | hhnai | hhnaii
    · exact (not_hasPositiveShadowing_lftCompOp_of_isIdentityOnDisk hid hshad).elim
    · exact (not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX φ
        (Or.inl hea) hshad).elim
    · exact (not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX φ
        (Or.inr (Or.inr hlox)) hshad).elim
    · exact (IsParabolic.not_hasPositiveShadowing φ
        (φ.isParabolic_iff_isPA_or_isPNA.mpr (Or.inl hpa)) hshad).elim
    · exact (IsParabolic.not_hasPositiveShadowing φ
        (φ.isParabolic_iff_isPA_or_isPNA.mpr (Or.inr hpna)) hshad).elim
    · exact Or.inl hha
    · exact Or.inr hhnai
    · exact (not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX φ
        (Or.inr (Or.inl hhnaii)) hshad).elim
  · rintro (hha | hhnai)
    · exact hha.hasPositiveShadowing
    · exact hhnai.hasPositiveShadowing

/-- The composition operator `lftDiskHardyCompOp 2 φ` on `Complex.DiskHardySpace 2` is similar to
`lftCompOp φ` on `TauCeti.HardySpace` via `diskHardySpaceTwoEquiv`. -/
theorem areSimilar_lftDiskHardyCompOp_two_lftCompOp (φ : LinearFractionalSelfMap) :
    AreSimilar (lftDiskHardyCompOp 2 φ) (lftCompOp φ) := by
  refine ⟨diskHardySpaceTwoEquiv.toContinuousLinearEquiv, ContinuousLinearMap.ext fun f ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  change lftDiskHardyCompOp 2 φ f =
    diskHardySpaceTwoEquiv.symm (lftCompOp φ (diskHardySpaceTwoEquiv f))
  rw [← diskHardySpaceTwoEquiv_lftDiskHardyCompOp, diskHardySpaceTwoEquiv.symm_apply_apply]

/-- Characterization of positive shadowing for linear fractional composition operators on
`Complex.DiskHardySpace 2`: `lftDiskHardyCompOp 2 φ` has the positive shadowing property if and
only if `φ` is a hyperbolic automorphism or a hyperbolic non-automorphism of type I. -/
theorem hasPositiveShadowing_lftDiskHardyCompOp_two_iff (φ : LinearFractionalSelfMap) :
    HasPositiveShadowing (lftDiskHardyCompOp 2 φ) ↔ φ.IsHA ∨ φ.IsHNAI :=
  (areSimilar_lftDiskHardyCompOp_two_lftCompOp φ).hasPositiveShadowing_iff.trans
    (hasPositiveShadowing_lftCompOp_iff φ)

/-! ### Canonical-form classification membership and concrete witnesses -/

/-- Every canonical hyperbolic automorphism `hyperbolicAutForm r` (`0 < r < 1`) satisfies `IsHA`.
-/
theorem hyperbolicAutForm_isHA (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicAutForm r hr0 hr1).IsHA := by
  have hnot : ¬ (hyperbolicAutForm r hr0 hr1).IsIdentityOnDisk :=
    not_isIdentityOnDisk_of_mem_ball_ne (mem_ball_self zero_lt_one) (by
      rw [hyperbolicAutForm_apply]
      simpa using hr0.ne')
  exact ((hyperbolicAutForm r hr0 hr1).isHA_iff).mpr
    ⟨hnot, 1, -1, by norm_num, by norm_num, by norm_num,
      hyperbolicAutForm_fixedPoints r hr0 hr1⟩

/-- Every canonical hyperbolic non-automorphism of type I `hyperbolicTypeIForm r` (`0 < r < 1`)
satisfies `IsHNAI`. -/
theorem hyperbolicTypeIForm_isHNAI (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicTypeIForm r hr0 hr1).IsHNAI :=
  ((hyperbolicTypeIForm r hr0 hr1).isHNAI_iff).mpr
    ⟨not_isIdentityOnDisk_of_fixedPoints_eq
      (Or.inr (Or.inr (hyperbolicTypeIForm_fixedPoints r hr0 hr1))),
      1, ∞, by norm_num, Or.inl rfl, hyperbolicTypeIForm_fixedPoints r hr0 hr1⟩

/-- Every canonical hyperbolic non-automorphism of type II `hyperbolicTypeIIForm r` (`0 < r < 1`)
satisfies `IsHNAII`. -/
theorem hyperbolicTypeIIForm_isHNAII (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (hyperbolicTypeIIForm r hr0 hr1).IsHNAII :=
  ((hyperbolicTypeIIForm r hr0 hr1).isHNAII_iff).mpr
    ⟨not_isIdentityOnDisk_of_fixedPoints_eq
      (Or.inl (hyperbolicTypeIIForm_fixedPoints r hr0 hr1)),
      1, 0, by norm_num, by norm_num, by
        rw [hyperbolicTypeIIForm_fixedPoints r hr0 hr1, Set.pair_comm]⟩

/-- Every canonical parabolic form `parabolicForm a` with `a.re = 0` and `a ≠ 0` is a parabolic
automorphism (`IsPA`). -/
theorem parabolicForm_isPA (a : ℂ) (ha_re : a.re = 0) (ha_ne : a ≠ 0) :
    (parabolicForm a ha_re.ge ha_ne).IsPA :=
  ((parabolicForm a ha_re.ge ha_ne).isPA_iff).mpr
    ⟨((parabolicForm a ha_re.ge ha_ne).isParabolic_iff).mpr
      ⟨not_isIdentityOnDisk_of_fixedPoints_eq
        (Or.inr (Or.inl (parabolicForm_fixedPoints a ha_re.ge ha_ne))),
        1, by norm_num, parabolicForm_fixedPoints a ha_re.ge ha_ne⟩,
      (parabolicForm_isDiskAutomorphism_iff a ha_re.ge ha_ne).mpr ha_re⟩

/-- Every canonical parabolic form `parabolicForm a` with `0 < a.re` is a parabolic
non-automorphism (`IsPNA`). -/
theorem parabolicForm_isPNA (a : ℂ) (ha_re : 0 < a.re) :
    (parabolicForm a ha_re.le
      (fun h0 ↦ by rw [h0, Complex.zero_re] at ha_re; exact lt_irrefl 0 ha_re)).IsPNA := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha_re; exact lt_irrefl 0 ha_re
  exact ((parabolicForm a ha_re.le ha_ne).isPNA_iff).mpr
    ⟨((parabolicForm a ha_re.le ha_ne).isParabolic_iff).mpr
      ⟨not_isIdentityOnDisk_of_fixedPoints_eq
        (Or.inr (Or.inl (parabolicForm_fixedPoints a ha_re.le ha_ne))),
        1, by norm_num, parabolicForm_fixedPoints a ha_re.le ha_ne⟩,
      fun haut ↦ ha_re.ne' ((parabolicForm_isDiskAutomorphism_iff a ha_re.le ha_ne).mp haut)⟩

/-- Every canonical elliptic form `ellipticForm ω` (`‖ω‖ = 1`, `ω ≠ 1`) satisfies `IsEA`. -/
theorem ellipticForm_isEA (ω : ℂ) (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) :
    (ellipticForm ω hω hω1).IsEA := by
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hnot : ¬ (ellipticForm ω hω hω1).IsIdentityOnDisk :=
    not_isIdentityOnDisk_of_mem_ball_ne hz fun heq ↦ by
      rw [ellipticForm_apply] at heq
      have hne0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact hω1 (mul_right_cancel₀ hne0 (by simpa using heq))
  exact ((ellipticForm ω hω hω1).isEA_iff).mpr
    ⟨hnot, ellipticForm_isDiskAutomorphism ω hω hω1, 0, ∞, by norm_num, Or.inl rfl,
      ellipticForm_fixedPoints ω hω hω1⟩

/-- Every canonical loxodromic form `loxodromicForm a c` satisfies `IsLOX`. -/
theorem loxodromicForm_isLOX (a c : ℂ) (hc : ‖c‖ < 1) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hac : ‖a‖ + ‖1 - a‖ * ‖c‖ ≤ 1) :
    (loxodromicForm a c hc ha0 ha1 hac).IsLOX := by
  have hnot : ¬ (loxodromicForm a c hc ha0 ha1 hac).IsIdentityOnDisk := fun hid ↦ by
    have hmap := (loxodromicForm a c hc ha0 ha1 hac).toRiemannSphere_congr
      (show Set.EqOn (loxodromicForm a c hc ha0 ha1 hac) idLFT (Metric.ball (0 : ℂ) 1) from
        fun z hzm ↦ (LinearFractionalSelfMap.isIdentityOnDisk_iff _ |>.mp hid hzm).trans
          (idLFT_apply z).symm)
    have hfp : (loxodromicForm a c hc ha0 ha1 hac).fixedPoints = idLFT.fixedPoints := by
      ext p; simp [LinearFractionalSelfMap.mem_fixedPoints_iff, hmap]
    have hm : (((if c = 0 then (1 / 2 : ℂ) else (0 : ℂ)) : ℂ) : OnePoint ℂ) ∈
        (loxodromicForm a c hc ha0 ha1 hac).fixedPoints := by
      rw [hfp]
      rw [LinearFractionalSelfMap.coe_mem_fixedPoints_disk_iff]
      · simp [idLFT_apply]
      · split_ifs <;> rw [mem_ball_zero_iff] <;> norm_num
    rw [loxodromicForm_fixedPoints a c hc ha0 ha1 hac] at hm
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe,
      OnePoint.coe_ne_infty, or_false] at hm
    split_ifs at hm with hc0
    · rw [hc0] at hm; norm_num at hm
    · exact hc0 hm.symm
  exact ((loxodromicForm a c hc ha0 ha1 hac).isLOX_iff).mpr
    ⟨hnot, loxodromicForm_not_isDiskAutomorphism a c hc ha0 ha1 hac, c, ∞, hc, Or.inl rfl,
      loxodromicForm_fixedPoints a c hc ha0 ha1 hac⟩

/-- Joint non-vacuity and Table 1 witness check: explicit `LinearFractionalSelfMap` members
realize both positive-shadowing classes (`HA` and `HNA I`) and all non-shadowing classes (`id`,
`EA`, `LOX`, `PA`, `PNA`, `HNA II`) with exact agreement on `HasPositiveShadowing`. -/
theorem canonical_table_witnesses :
    HasPositiveShadowing (lftCompOp (hyperbolicAutForm (1 / 2) (by norm_num) (by norm_num))) ∧
      HasPositiveShadowing (lftCompOp (hyperbolicTypeIForm (1 / 2) (by norm_num) (by norm_num))) ∧
      ¬ HasPositiveShadowing (lftCompOp idLFT) ∧
      ¬ HasPositiveShadowing (lftCompOp (ellipticForm (-1) (by norm_num) (by norm_num))) ∧
      ¬ HasPositiveShadowing (lftCompOp (loxodromicForm (1 / 2) 0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))) ∧
      ¬ HasPositiveShadowing
          (lftCompOp (hyperbolicTypeIIForm (1 / 2) (by norm_num) (by norm_num))) ∧
      ¬ HasPositiveShadowing (lftCompOp (parabolicForm Complex.I (by simp) Complex.I_ne_zero)) ∧
      ¬ HasPositiveShadowing (lftCompOp (parabolicForm 1 (by norm_num) one_ne_zero)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hyperbolicAutForm_isHA (1 / 2) (by norm_num) (by norm_num)).hasPositiveShadowing
  · exact (hyperbolicTypeIForm_isHNAI (1 / 2) (by norm_num) (by norm_num)).hasPositiveShadowing
  · exact not_hasPositiveShadowing_lftCompOp_of_isIdentityOnDisk
      (idLFT.isIdentityOnDisk_iff.mpr fun z _ ↦ idLFT_apply z)
  · exact not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX _
      (Or.inl (ellipticForm_isEA (-1) (by norm_num) (by norm_num)))
  · exact not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX _
      (Or.inr (Or.inr (loxodromicForm_isLOX (1 / 2) 0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))))
  · exact not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX _
      (Or.inr (Or.inl (hyperbolicTypeIIForm_isHNAII (1 / 2) (by norm_num) (by norm_num))))
  · exact IsParabolic.not_hasPositiveShadowing _
      ((LinearFractionalSelfMap.isPA_iff _).mp
        (parabolicForm_isPA Complex.I (by simp) Complex.I_ne_zero)).1
  · exact IsParabolic.not_hasPositiveShadowing _
      ((LinearFractionalSelfMap.isPNA_iff _).mp
        (parabolicForm_isPNA 1 (by norm_num : (0 : ℝ) < (1 : ℂ).re))).1

end Papers.arxiv_2603_10575
