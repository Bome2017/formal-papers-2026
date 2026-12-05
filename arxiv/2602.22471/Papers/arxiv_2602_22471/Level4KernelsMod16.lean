module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhide Matsuda, "Analogue of the theta
   group $\Gamma_\theta$", arXiv:2602.22471, https://arxiv.org/abs/2602.22471v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2602_22471.Level4Kernels

import Mathlib.Data.ZMod.Basic

/-!
# Kernels of `\nu_{G^k}` Modulo 16 and Remainder Cases (Sections 4.6, 4.9)

This module formalizes Sections 4.6 and 4.9 of Kazuhide Matsuda, "Analogue of the theta group
$\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

It characterizes `kerNuGPow k` and its coset decomposition modulo `ModularGroup.T ^ (4 * (j : ℤ))`
for $k \equiv \pm 3 \pmod{12}$ (via both modulo-$4$ congruence conditions and the explicit
$4 \times 32 = 128$ modulo-$16$ matrix classes of `lem:level4-mod4`) and for
$k \equiv \pm 1, \pm 5 \pmod{12}$ (as $\ker \nu_{G^3} \cap \ker \nu_{G^4}$).

## Main declarations

- `mod16KerCase1Rep`, `mod16KerCase2Rep`, `mod16KerCase3Rep`, `mod16KerCase4Rep`: the four
  families of $32$ modulo-$16$ matrices in `lem:level4-mod4`.
- `dvd_four_gExponent_case1`, `dvd_four_gExponent_case2`, `dvd_four_gExponent_case3`,
  `dvd_four_gExponent_case4`: exact equivalences `4 ∣ gExponent M` in each of the four modulo-$4$
  sign classes of `gammaThetaLevel 4` (`lem:level4-mod4`).
- `kerNuGPow_of_mod_twelve_eq_pm_three`, `kerNuGPow_of_mod_twelve_eq_pm_three_lambdaHom`,
  `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_three`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_three`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_three`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_pm_three`: congruence and modulo-$16$ characterizations and
  $4$-coset decomposition for $k \equiv \pm 3 \pmod{12}$ (`thmk=3-level4`).
- `kerNuGPow_of_mod_twelve_eq_pm_one_or_pm_five`,
  `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_one_or_pm_five`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_one_or_pm_five`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_one_or_pm_five`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_pm_one_or_pm_five`: intersection characterization and
  $12$-coset decomposition for $k \equiv \pm 1, \pm 5 \pmod{12}$ (`thmk=1and5-level4`).

## Source correspondence

- Section 4.6 (`lem:level4-mod4`, `thmk=3-level4`, $k \equiv \pm 3 \bmod 12$):
  `mod16KerCase1Rep`, `mod16KerCase2Rep`, `mod16KerCase3Rep`, `mod16KerCase4Rep`,
  `dvd_four_gExponent_case1`, `dvd_four_gExponent_case2`, `dvd_four_gExponent_case3`,
  `dvd_four_gExponent_case4`, `kerNuGPow_of_mod_twelve_eq_pm_three`,
  `kerNuGPow_of_mod_twelve_eq_pm_three_lambdaHom`,
  `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_three`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_three`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_three`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_pm_three`.
- Section 4.9 (`thmk=1and5-level4`, $k \equiv \pm 1, \pm 5 \bmod 12$):
  `kerNuGPow_of_mod_twelve_eq_pm_one_or_pm_five`,
  `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_one_or_pm_five`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_one_or_pm_five`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_one_or_pm_five`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_pm_one_or_pm_five`.

## Formalization notes

None for the theorem statements of Sections 4.6 and 4.9.
-/

public section

open Matrix Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups Real

namespace Papers.arxiv_2602_22471

/-! ### 1. Section 4.6: Modulo-16 Representative Families (`lem:level4-mod4`) -/

section ModThreeFour

/-- Construct a modulo-`16` special linear matrix from an entry quadruple `(a, b, c, d)`. -/
@[expose]
def mkKer16Rep (t : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16)
    (h : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1) : SL(2, ZMod 16) :=
  mkSLZMod 16 t.1 t.2.1 t.2.2.1 t.2.2.2 h

/-- Definitional formula for `mkKer16Rep`. -/
theorem mkKer16Rep_def (t : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16)
    (h : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1) :
    mkKer16Rep t h = mkSLZMod 16 t.1 t.2.1 t.2.2.1 t.2.2.2 h := rfl

/-- Entry quadruples `(a, b, c, d)` for the `32` modulo-`16` matrices in `lem:level4-mod4` (1). -/
@[expose]
def case1Entries (i : Fin 32) : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16 :=
  match i.1 with
  | 0 => (1, 0, 0, 1)
  | 1 => (1, 4, 4, 1)
  | 2 => (1, -4, -4, 1)
  | 3 => (1, 8, 8, 1)
  | 4 => (5, 0, 0, -3)
  | 5 => (5, 4, 4, -3)
  | 6 => (5, -4, -4, -3)
  | 7 => (5, 8, 8, -3)
  | 8 => (-7, 0, 0, -7)
  | 9 => (-7, 4, 4, -7)
  | 10 => (-7, -4, -4, -7)
  | 11 => (-7, 8, 8, -7)
  | 12 => (-3, 0, 0, 5)
  | 13 => (-3, 4, 4, 5)
  | 14 => (-3, -4, -4, 5)
  | 15 => (-3, 8, 8, 5)
  | 16 => (-1, 0, 8, -1)
  | 17 => (-1, 4, -4, -1)
  | 18 => (-1, 8, 0, -1)
  | 19 => (-1, -4, 4, -1)
  | 20 => (3, 0, 8, -5)
  | 21 => (3, 4, -4, -5)
  | 22 => (3, 8, 0, -5)
  | 23 => (3, -4, 4, -5)
  | 24 => (7, 0, 8, 7)
  | 25 => (7, 4, -4, 7)
  | 26 => (7, 8, 0, 7)
  | 27 => (7, -4, 4, 7)
  | 28 => (-5, 0, 8, 3)
  | 29 => (-5, 4, -4, 3)
  | 30 => (-5, 8, 0, 3)
  | _ => (-5, -4, 4, 3)

/-- Each quadruple in `case1Entries` has determinant `1` in `ZMod 16`. -/
theorem case1Entries_det (i : Fin 32) :
    (case1Entries i).1 * (case1Entries i).2.2.2 -
      (case1Entries i).2.1 * (case1Entries i).2.2.1 = 1 := by
  revert i; decide

/-- The `32` modulo-`16` representatives in `SL(2, ZMod 16)` for `lem:level4-mod4` (1)
(`lambdaHom 4 M = ±1`). -/
@[expose]
def mod16KerCase1Rep (i : Fin 32) : SL(2, ZMod 16) :=
  mkKer16Rep (case1Entries i) (case1Entries_det i)

/-- Definitional formula for `mod16KerCase1Rep`. -/
theorem mod16KerCase1Rep_def (i : Fin 32) :
    mod16KerCase1Rep i = mkKer16Rep (case1Entries i) (case1Entries_det i) := rfl

/-- Entry quadruples `(a, b, c, d)` for the `32` modulo-`16` matrices in `lem:level4-mod4` (2). -/
@[expose]
def case2Entries (i : Fin 32) : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16 :=
  match i.1 with
  | 0 => (1, 2, 2, 5)
  | 1 => (5, 2, 2, 1)
  | 2 => (-7, 2, 2, -3)
  | 3 => (-3, 2, 2, -7)
  | 4 => (1, 6, 6, 5)
  | 5 => (5, 6, 6, 1)
  | 6 => (-7, 6, 6, -3)
  | 7 => (-3, 6, 6, -7)
  | 8 => (1, -6, -6, 5)
  | 9 => (5, -6, -6, 1)
  | 10 => (-7, -6, -6, -3)
  | 11 => (-3, -6, -6, -7)
  | 12 => (1, -2, -2, 5)
  | 13 => (5, -2, -2, 1)
  | 14 => (-7, -2, -2, -3)
  | 15 => (-3, -2, -2, -7)
  | 16 => (3, 2, -6, 7)
  | 17 => (7, 2, -6, 3)
  | 18 => (-5, 2, -6, -1)
  | 19 => (-1, 2, -6, -5)
  | 20 => (3, 6, -2, 7)
  | 21 => (7, 6, -2, 3)
  | 22 => (-5, 6, -2, -1)
  | 23 => (-1, 6, -2, -5)
  | 24 => (3, -6, 2, 7)
  | 25 => (7, -6, 2, 3)
  | 26 => (-5, -6, 2, -1)
  | 27 => (-1, -6, 2, -5)
  | 28 => (3, -2, 6, 7)
  | 29 => (7, -2, 6, 3)
  | 30 => (-5, -2, 6, -1)
  | _ => (-1, -2, 6, -5)

/-- Each quadruple in `case2Entries` has determinant `1` in `ZMod 16`. -/
theorem case2Entries_det (i : Fin 32) :
    (case2Entries i).1 * (case2Entries i).2.2.2 -
      (case2Entries i).2.1 * (case2Entries i).2.2.1 = 1 := by
  revert i; decide

/-- The `32` modulo-`16` representatives in `SL(2, ZMod 16)` for `lem:level4-mod4` (2)
(`lambdaHom 4 M = ±A4_1221`). -/
@[expose]
def mod16KerCase2Rep (i : Fin 32) : SL(2, ZMod 16) :=
  mkKer16Rep (case2Entries i) (case2Entries_det i)

/-- Definitional formula for `mod16KerCase2Rep`. -/
theorem mod16KerCase2Rep_def (i : Fin 32) :
    mod16KerCase2Rep i = mkKer16Rep (case2Entries i) (case2Entries_det i) := rfl

/-- Entry quadruples `(a, b, c, d)` for the `32` modulo-`16` matrices in `lem:level4-mod4` (3). -/
@[expose]
def case3Entries (i : Fin 32) : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16 :=
  match i.1 with
  | 0 => (0, 3, 5, -4)
  | 1 => (0, 7, -7, -4)
  | 2 => (0, -5, -3, -4)
  | 3 => (0, -1, 1, -4)
  | 4 => (4, 3, 5, 8)
  | 5 => (4, 7, -7, 8)
  | 6 => (4, -5, -3, 8)
  | 7 => (4, -1, 1, 8)
  | 8 => (8, 3, 5, 4)
  | 9 => (8, 7, -7, 4)
  | 10 => (8, -5, -3, 4)
  | 11 => (8, -1, 1, 4)
  | 12 => (-4, 3, 5, 0)
  | 13 => (-4, 7, -7, 0)
  | 14 => (-4, -5, -3, 0)
  | 15 => (-4, -1, 1, 0)
  | 16 => (0, 1, -1, -4)
  | 17 => (0, 5, 3, -4)
  | 18 => (0, -7, 7, -4)
  | 19 => (0, -3, -5, -4)
  | 20 => (4, 1, -1, 8)
  | 21 => (4, 5, 3, 8)
  | 22 => (4, -7, 7, 8)
  | 23 => (4, -3, -5, 8)
  | 24 => (8, 1, -1, 4)
  | 25 => (8, 5, 3, 4)
  | 26 => (8, -7, 7, 4)
  | 27 => (8, -3, -5, 4)
  | 28 => (-4, 1, -1, 0)
  | 29 => (-4, 5, 3, 0)
  | 30 => (-4, -7, 7, 0)
  | _ => (-4, -3, -5, 0)

/-- Each quadruple in `case3Entries` has determinant `1` in `ZMod 16`. -/
theorem case3Entries_det (i : Fin 32) :
    (case3Entries i).1 * (case3Entries i).2.2.2 -
      (case3Entries i).2.1 * (case3Entries i).2.2.1 = 1 := by
  revert i; decide

/-- The `32` modulo-`16` representatives in `SL(2, ZMod 16)` for `lem:level4-mod4` (3)
(`lambdaHom 4 M = ±S`). -/
@[expose]
def mod16KerCase3Rep (i : Fin 32) : SL(2, ZMod 16) :=
  mkKer16Rep (case3Entries i) (case3Entries_det i)

/-- Definitional formula for `mod16KerCase3Rep`. -/
theorem mod16KerCase3Rep_def (i : Fin 32) :
    mod16KerCase3Rep i = mkKer16Rep (case3Entries i) (case3Entries_det i) := rfl

/-- Entry quadruples `(a, b, c, d)` for the `32` modulo-`16` matrices in `lem:level4-mod4` (4). -/
@[expose]
def case4Entries (i : Fin 32) : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16 :=
  match i.1 with
  | 0 => (2, 3, 1, -6)
  | 1 => (6, 3, 1, 6)
  | 2 => (-6, 3, 1, 2)
  | 3 => (-2, 3, 1, -2)
  | 4 => (2, 7, 5, -6)
  | 5 => (6, 7, 5, 6)
  | 6 => (-6, 7, 5, 2)
  | 7 => (-2, 7, 5, -2)
  | 8 => (2, -5, -7, -6)
  | 9 => (6, -5, -7, 6)
  | 10 => (-6, -5, -7, 2)
  | 11 => (-2, -5, -7, -2)
  | 12 => (2, -1, -3, -6)
  | 13 => (6, -1, -3, 6)
  | 14 => (-6, -1, -3, 2)
  | 15 => (-2, -1, -3, -2)
  | 16 => (2, -7, -5, -6)
  | 17 => (6, -7, -5, 6)
  | 18 => (-6, -7, -5, 2)
  | 19 => (-2, -7, -5, -2)
  | 20 => (2, -3, -1, -6)
  | 21 => (6, -3, -1, 6)
  | 22 => (-6, -3, -1, 2)
  | 23 => (-2, -3, -1, -2)
  | 24 => (2, 1, 3, -6)
  | 25 => (6, 1, 3, 6)
  | 26 => (-6, 1, 3, 2)
  | 27 => (-2, 1, 3, -2)
  | 28 => (2, 5, 7, -6)
  | 29 => (6, 5, 7, 6)
  | 30 => (-6, 5, 7, 2)
  | _ => (-2, 5, 7, -2)

/-- Each quadruple in `case4Entries` has determinant `1` in `ZMod 16`. -/
theorem case4Entries_det (i : Fin 32) :
    (case4Entries i).1 * (case4Entries i).2.2.2 -
      (case4Entries i).2.1 * (case4Entries i).2.2.1 = 1 := by
  revert i; decide

/-- The `32` modulo-`16` representatives in `SL(2, ZMod 16)` for `lem:level4-mod4` (4)
(`lambdaHom 4 M = ±A4_2n112`). -/
@[expose]
def mod16KerCase4Rep (i : Fin 32) : SL(2, ZMod 16) :=
  mkKer16Rep (case4Entries i) (case4Entries_det i)

/-- Definitional formula for `mod16KerCase4Rep`. -/
theorem mod16KerCase4Rep_def (i : Fin 32) :
    mod16KerCase4Rep i = mkKer16Rep (case4Entries i) (case4Entries_det i) := rfl

private lemma sl_det_zmod16 (M : SL(2, ℤ)) :
    (M 0 0 : ZMod 16) * (M 1 1 : ZMod 16) - (M 0 1 : ZMod 16) * (M 1 0 : ZMod 16) = 1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe
    rwa [Matrix.det_fin_two] at hm
  have hc := congrArg (Int.cast : ℤ → ZMod 16) h
  simpa using hc

private lemma dvd_sub_diag_four {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (4 : ℤ) ∣ M 0 0 - M 1 1 := by
  rw [mem_gammaThetaLevel_iff] at hM
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (M 1 1) (M 0 0) 4).mp hM.1.symm

private lemma dvd_add_offDiag_four {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (4 : ℤ) ∣ M 0 1 + M 1 0 := by
  rw [mem_gammaThetaLevel_iff] at hM
  have h0 : ((M 0 1 + M 1 0 : ℤ) : ZMod 4) = 0 := by
    push_cast; rw [hM.2, neg_add_cancel]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0

private lemma dvd_sub_offDiag_four_of_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) : (4 : ℤ) ∣ M 0 1 - M 1 0 := by
  obtain ⟨k, hk⟩ := hc
  have h2 : M 0 1 - M 1 0 = (M 0 1 + M 1 0) - 4 * k := by linarith
  rw [h2]
  exact dvd_sub (dvd_add_offDiag_four hM) (dvd_mul_right 4 k)

private lemma dvd_add_diag_four_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) : (4 : ℤ) ∣ M 0 0 + M 1 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  obtain ⟨qa, hqa⟩ := dvd_sub_diag_four hM
  obtain ⟨qb, hqb⟩ := dvd_add_offDiag_four hM
  have hd_even : Even (M 1 1) := by
    rcases Int.even_or_odd (M 1 1) with hd | hd
    · exact hd
    · exfalso
      have ha_odd : Odd (M 0 0) := by obtain ⟨kd, hkd⟩ := hd; exact ⟨kd + 2 * qa, by linarith⟩
      have hb_odd : Odd (M 0 1) := by obtain ⟨kc, hkc⟩ := hc; exact ⟨2 * qb - kc - 1, by linarith⟩
      have hev : Even (M 0 0 * M 1 1 - M 0 1 * M 1 0) := (ha_odd.mul hd).sub_odd (hb_odd.mul hc)
      rw [hdet] at hev
      exact (by decide : ¬Even (1 : ℤ)) hev
  obtain ⟨kd, hkd⟩ := hd_even
  have heq : M 0 0 + M 1 1 = (M 0 0 - M 1 1) + 4 * kd := by linarith
  rw [heq]
  exact dvd_add (dvd_sub_diag_four hM) (dvd_mul_right 4 kd)

private lemma dvd_four_iff_four_mul_zmod16 (x : ℤ) :
    (4 : ℤ) ∣ x ↔ ((4 * x : ℤ) : ZMod 16) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
  · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩

private lemma mod4_ediv4_eq_cast_iff (u y : ℤ) (hu : (4 : ℤ) ∣ u) :
    ((u / 4 : ℤ) : ZMod 4) = (y : ZMod 4) ↔ (u : ZMod 16) = ((4 * y : ℤ) : ZMod 16) := by
  obtain ⟨qu, rfl⟩ := hu
  rw [Int.mul_ediv_cancel_left _ (by decide), ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hsub : 4 * y - 4 * qu = 4 * (y - qu) := by ring
  rw [hsub]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, by linear_combination 4 * ht⟩
  · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩

private lemma four_mul_gExponent_even_zmod16 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    ((4 * gExponent M : ℤ) : ZMod 16) =
      12 * ((M 1 1 : ZMod 16) - M 1 0 - 1) + ((M 0 1 : ZMod 16) - M 1 0) * M 1 1 +
        ((M 0 0 : ZMod 16) - M 1 1) * M 1 0 := by
  have h4eq : 4 * gExponent M =
      12 * (M 1 1 - M 1 0 - 1) + (M 0 1 - M 1 0) * M 1 1 +
        (M 0 0 - M 1 1) * M 1 0 + 4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
    rw [gExponent_of_even hc]
    obtain ⟨q₁, hq₁⟩ := four_dvd_gExponent_even_num₁ hM hc
    obtain ⟨q₂, hq₂⟩ := four_dvd_gExponent_even_num₂ hM
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hb_even : Even (M 0 1) := by
    obtain ⟨q, hq⟩ := dvd_add_offDiag_four hM
    obtain ⟨kc, hkc⟩ := hc
    exact ⟨2 * q - kc, by linarith⟩
  have h4c : (16 : ℤ) ∣ 4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
    obtain ⟨kc, hkc⟩ := hc
    obtain ⟨kb, hkb⟩ := hb_even
    have h1ad : 1 - M 0 0 * M 1 1 = -(M 0 1 * M 1 0) := by linarith
    rw [h1ad, hkc, hkb]
    exact ⟨-(2 * kb * kc * kc * M 1 1), by ring⟩
  have h4cz : ((4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) : ℤ) : ZMod 16) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr h4c
  rw [h4eq]
  push_cast
  rw [show ((4 : ZMod 16) * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1)) =
      ((4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) : ℤ) : ZMod 16) by push_cast; ring, h4cz, add_zero]

private lemma dvd_four_gExponent_case1_alg {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h1 : lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1) :
    (4 : ℤ) ∣ gExponent M ↔
      (((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((-M 1 1 + 1 : ℤ) : ZMod 4) := by
  have hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = -1) := by
    rw [← lambdaHom_eq_one_iff, ← lambdaHom_eq_neg_one_iff]
    exact h1
  have hc4 : (4 : ℤ) ∣ M 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by
    rcases hpm with ⟨_, _, h10, _⟩ | ⟨_, _, h10, _⟩ <;> exact h10)
  obtain ⟨qc, hqc⟩ := hc4
  have hev : Even (M 1 0) := ⟨2 * qc, by linarith⟩
  have hbc4 : (4 : ℤ) ∣ M 0 1 - M 1 0 := dvd_sub_offDiag_four_of_even hM hev
  have had4 : (4 : ℤ) ∣ M 0 0 - M 1 1 := dvd_sub_diag_four hM
  rw [dvd_four_iff_four_mul_zmod16, four_mul_gExponent_even_zmod16 hM hev,
    mod4_ediv4_eq_cast_iff _ _ hbc4]
  obtain ⟨qbc, hqbc⟩ := hbc4
  obtain ⟨qad, hqad⟩ := had4
  have h12c : (12 : ZMod 16) * (M 1 0 : ZMod 16) = 0 := by
    have h16 : (16 : ℤ) ∣ 12 * M 1 0 := ⟨3 * qc, by rw [hqc]; ring⟩
    simpa [Int.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr h16
  have hdiag : ((M 0 0 : ZMod 16) - M 1 1) * M 1 0 = 0 := by
    have h16 : (16 : ℤ) ∣ (M 0 0 - M 1 1) * M 1 0 := ⟨qad * qc, by rw [hqad, hqc]; ring⟩
    simpa [Int.cast_mul, Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr h16
  have hbcZ : ((M 0 1 - M 1 0 : ℤ) : ZMod 16) = ((4 * qbc : ℤ) : ZMod 16) :=
    congrArg (Int.cast : ℤ → ZMod 16) hqbc
  have heq : 12 * ((M 1 1 : ZMod 16) - M 1 0 - 1) + ((M 0 1 : ZMod 16) - M 1 0) * M 1 1 +
      ((M 0 0 : ZMod 16) - M 1 1) * M 1 0 =
      ((4 * (qbc * M 1 1 + M 1 1 - 1) : ℤ) : ZMod 16) := by
    have h12 : (12 : ZMod 16) * ((M 1 1 : ZMod 16) - 1) =
        4 * (-1 + (M 1 1 : ZMod 16)) := by
      have h12' : (12 : ZMod 16) = 4 + 8 := by decide
      have hd_odd : Odd (M 1 1) := by
        rcases hpm with ⟨_, _, _, h11⟩ | ⟨_, _, _, h11⟩
        · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M 1 1) 4).mp
            (by simpa using h11.symm)
          exact ⟨2 * k, by norm_num at hk; linarith⟩
        · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (M 1 1) 4).mp
            (by simpa using h11.symm)
          exact ⟨2 * k - 1, by norm_num at hk; linarith⟩
      obtain ⟨k, hk⟩ := hd_odd
      have h8 : ((8 * (M 1 1 - 1) : ℤ) : ZMod 16) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr ⟨k, by rw [hk]; ring⟩
      push_cast at h8
      calc (12 : ZMod 16) * ((M 1 1 : ZMod 16) - 1)
        _ = (4 + 8) * ((M 1 1 : ZMod 16) - 1) := by rw [h12']
        _ = 4 * ((M 1 1 : ZMod 16) - 1) + 8 * ((M 1 1 : ZMod 16) - 1) := by ring
        _ = 4 * (-1 + (M 1 1 : ZMod 16)) + 0 := by rw [h8]; ring
        _ = 4 * (-1 + (M 1 1 : ZMod 16)) := add_zero _
    have hbcZ' : ((M 0 1 : ZMod 16) - M 1 0) = ((4 * qbc : ℤ) : ZMod 16) := by
      simpa [Int.cast_sub] using hbcZ
    calc 12 * ((M 1 1 : ZMod 16) - M 1 0 - 1) + ((M 0 1 : ZMod 16) - M 1 0) * M 1 1 +
          ((M 0 0 : ZMod 16) - M 1 1) * M 1 0
      _ = 12 * ((M 1 1 : ZMod 16) - 1) - 12 * M 1 0 + ((M 0 1 : ZMod 16) - M 1 0) * M 1 1 +
            ((M 0 0 : ZMod 16) - M 1 1) * M 1 0 := by ring
      _ = 4 * (-1 + (M 1 1 : ZMod 16)) - 0 + ((4 * qbc : ℤ) : ZMod 16) * M 1 1 + 0 := by
          rw [h12, h12c, hbcZ', hdiag]
      _ = ((4 * (qbc * M 1 1 + M 1 1 - 1) : ℤ) : ZMod 16) := by push_cast; ring
  have h16iff : ((16 : ℕ) : ℤ) ∣ 4 * (qbc * M 1 1 + M 1 1 - 1) ↔
      (4 : ℤ) ∣ qbc * M 1 1 + M 1 1 - 1 := by
    rw [show ((16 : ℕ) : ℤ) = (16 : ℤ) from rfl]
    constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by linarith⟩
  have h4eq : ((4 * qbc : ℤ) : ZMod 16) = ((4 * (-M 1 1 + 1) : ℤ) : ZMod 16) ↔
      (4 : ℤ) ∣ qbc - (-M 1 1 + 1) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, show ((16 : ℕ) : ℤ) = (16 : ℤ) from rfl]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨-t, by linarith⟩
    · rintro ⟨t, ht⟩; exact ⟨-t, by linarith⟩
  rw [heq, ZMod.intCast_zmod_eq_zero_iff_dvd, hbcZ, h16iff, h4eq]
  rcases hpm with ⟨_, _, _, h11⟩ | ⟨_, _, _, h11⟩
  · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M 1 1) 4).mp (by simpa using h11.symm)
    have hd : M 1 1 = 1 + 4 * k := by norm_num at hk; linarith
    have hdiff : qbc * M 1 1 + M 1 1 - 1 - (qbc - (-M 1 1 + 1)) = 4 * (k * qbc) := by
      rw [hd]; ring
    exact Int.dvd_iff_dvd_of_dvd_sub ⟨k * qbc, hdiff⟩
  · obtain ⟨k, hk⟩ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (M 1 1) 4).mp (by simpa using h11.symm)
    have hd : M 1 1 = -1 + 4 * k := by norm_num at hk; linarith
    have hsum : qbc * M 1 1 + M 1 1 - 1 + (qbc - (-M 1 1 + 1)) = 4 * (k * qbc + 2 * k - 1) := by
      rw [hd]; ring
    constructor <;> intro h
    · have := dvd_sub ⟨k * qbc + 2 * k - 1, hsum⟩ h
      simpa [add_sub_cancel_left] using this
    · have := dvd_sub ⟨k * qbc + 2 * k - 1, hsum⟩ h
      simpa [add_sub_cancel_right] using this

private lemma dvd_four_gExponent_case2_alg {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h2 : lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221) :
    (4 : ℤ) ∣ gExponent M ↔
      (((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((M 1 1 - 1 : ℤ) : ZMod 4) := by
  have hA : A4_1221 = mkSLZMod 4 1 2 2 1 (by decide) := by
    rw [A4_1221_eq_mk]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = -2 ∧
        (M 1 0 : ZMod 4) = -2 ∧ (M 1 1 : ZMod 4) = -1) := by
    rw [← lambdaHom_eq_pm_mkSLZMod_iff (h := by decide), ← hA]; exact h2
  have hc_mod : (M 1 0 : ZMod 4) = 2 := by
    rcases hpm with ⟨_, _, h10, _⟩ | ⟨_, _, h10, _⟩
    · exact h10
    · rw [h10]; decide
  obtain ⟨kc', hkc'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 2 (M 1 0) 4).mp
    (by simpa using hc_mod.symm)
  have hkc : M 1 0 = 2 + 4 * kc' := by norm_num at hkc'; linarith
  have hev : Even (M 1 0) := ⟨1 + 2 * kc', by linarith⟩
  have hbc4 : (4 : ℤ) ∣ M 0 1 - M 1 0 := dvd_sub_offDiag_four_of_even hM hev
  have had4 : (4 : ℤ) ∣ M 0 0 - M 1 1 := dvd_sub_diag_four hM
  rw [dvd_four_iff_four_mul_zmod16, four_mul_gExponent_even_zmod16 hM hev,
    mod4_ediv4_eq_cast_iff _ _ hbc4]
  obtain ⟨qbc, hqbc⟩ := hbc4
  obtain ⟨qad, hqad⟩ := had4
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hbc_even2 : M 0 1 * M 1 0 ≡ 4 [ZMOD 8] := by
    have hb2 : M 0 1 = 2 + 4 * (kc' + qbc) := by linarith
    rw [hb2, hkc]
    exact Int.modEq_iff_dvd.mpr
      ⟨-(2 * kc' + qbc + 2 * (kc' + qbc) * kc'), by ring⟩
  have had_mod8 : M 0 0 * M 1 1 ≡ 5 [ZMOD 8] := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hbc_even2.symm
    exact Int.modEq_iff_dvd.mpr ⟨-t, by linarith [hdet, ht]⟩
  have hqad_odd : Odd qad := by
    rcases Int.even_or_odd qad with ⟨m, hm⟩ | hodd
    · exfalso
      have ha_eq : M 0 0 = M 1 1 + 8 * m := by linarith
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp had_mod8.symm
      have hd_odd : Odd (M 1 1) := by
        rcases Int.even_or_odd (M 1 1) with ⟨kd, hkd⟩ | hd
        · exfalso
          have ha_d : M 0 0 * M 1 1 = 4 * kd * (kd + 4 * m) := by
            rw [ha_eq, hkd]; ring
          have h2 : (2 : ℤ) ∣ 1 := ⟨2 * kd * (kd + 4 * m) - 2 - 4 * t, by linarith [ha_d, ht]⟩
          omega
        · exact hd
      obtain ⟨kd, hkd⟩ := hd_odd
      obtain ⟨r, hr⟩ := Int.even_mul_succ_self kd
      have hsq : M 1 1 * M 1 1 = 1 + 8 * r := by
        calc M 1 1 * M 1 1 = 4 * (kd * (kd + 1)) + 1 := by rw [hkd]; ring
          _ = 1 + 8 * r := by rw [hr]; ring
      have ha_d : M 0 0 * M 1 1 = M 1 1 * M 1 1 + 8 * (m * M 1 1) := by rw [ha_eq]; ring
      have h8 : (8 : ℤ) ∣ 4 := ⟨r + m * M 1 1 - t, by linarith [ha_d, hsq, ht]⟩
      omega
    · exact hodd
  have h12c : (12 : ZMod 16) * (M 1 0 : ZMod 16) = 8 := by
    have h16 : (16 : ℤ) ∣ 12 * M 1 0 - 8 := ⟨3 * kc' + 1, by rw [hkc]; ring⟩
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub 8 (12 * M 1 0) 16).mpr h16).symm
    simpa [Int.cast_mul] using hz
  have hdiag : ((M 0 0 : ZMod 16) - M 1 1) * M 1 0 = 8 := by
    obtain ⟨m, hm⟩ := hqad_odd
    have h16 : (16 : ℤ) ∣ (M 0 0 - M 1 1) * M 1 0 - 8 :=
      ⟨m + 2 * m * kc' + kc', by rw [hqad, hm, hkc]; ring⟩
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub 8 ((M 0 0 - M 1 1) * M 1 0) 16).mpr h16).symm
    simpa [Int.cast_mul, Int.cast_sub] using hz
  have hbcZ : ((M 0 1 - M 1 0 : ℤ) : ZMod 16) = ((4 * qbc : ℤ) : ZMod 16) :=
    congrArg (Int.cast : ℤ → ZMod 16) hqbc
  have heq : 12 * ((M 1 1 : ZMod 16) - M 1 0 - 1) + ((M 0 1 : ZMod 16) - M 1 0) * M 1 1 +
      ((M 0 0 : ZMod 16) - M 1 1) * M 1 0 =
      ((4 * (qbc * M 1 1 - M 1 1 + 1) : ℤ) : ZMod 16) := by
    have h12 : (12 : ZMod 16) * ((M 1 1 : ZMod 16) - 1) =
        4 * (1 - (M 1 1 : ZMod 16)) := by
      have h12' : (12 : ZMod 16) = -4 := by decide
      rw [h12']
      ring
    have hsub16 : 12 * ((M 1 1 : ZMod 16) - M 1 0 - 1) =
        12 * ((M 1 1 : ZMod 16) - 1) - 12 * M 1 0 := by ring
    have hbcZ' : ((M 0 1 : ZMod 16) - M 1 0) = ((4 * qbc : ℤ) : ZMod 16) := by
      simpa [Int.cast_sub] using hbcZ
    rw [hsub16, h12, h12c, hdiag, hbcZ']
    push_cast
    ring
  have h16iff : ((16 : ℕ) : ℤ) ∣ 4 * (qbc * M 1 1 - M 1 1 + 1) ↔
      (4 : ℤ) ∣ qbc * M 1 1 - M 1 1 + 1 := by
    rw [show ((16 : ℕ) : ℤ) = (16 : ℤ) from rfl]
    constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by linarith⟩
  have h4eq : ((4 * qbc : ℤ) : ZMod 16) = ((4 * (M 1 1 - 1) : ℤ) : ZMod 16) ↔
      (4 : ℤ) ∣ qbc - (M 1 1 - 1) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, show ((16 : ℕ) : ℤ) = (16 : ℤ) from rfl]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨-t, by linarith⟩
    · rintro ⟨t, ht⟩; exact ⟨-t, by linarith⟩
  rw [heq, ZMod.intCast_zmod_eq_zero_iff_dvd, hbcZ, h16iff, h4eq]
  rcases hpm with ⟨_, _, _, h11⟩ | ⟨_, _, _, h11⟩
  · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M 1 1) 4).mp (by simpa using h11.symm)
    have hd : M 1 1 = 1 + 4 * k := by norm_num at hk; linarith
    have hdiff : qbc * M 1 1 - M 1 1 + 1 - (qbc - (M 1 1 - 1)) = 4 * (k * qbc) := by
      rw [hd]; ring
    exact Int.dvd_iff_dvd_of_dvd_sub ⟨k * qbc, hdiff⟩
  · obtain ⟨k, hk⟩ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (M 1 1) 4).mp (by simpa using h11.symm)
    have hd : M 1 1 = -1 + 4 * k := by norm_num at hk; linarith
    have hsum : qbc * M 1 1 - M 1 1 + 1 + (qbc - (M 1 1 - 1)) = 4 * (k * qbc + 1 - 2 * k) := by
      rw [hd]; ring
    constructor <;> intro h
    · have := dvd_sub ⟨k * qbc + 1 - 2 * k, hsum⟩ h
      simpa [add_sub_cancel_left] using this
    · have := dvd_sub ⟨k * qbc + 1 - 2 * k, hsum⟩ h
      simpa [add_sub_cancel_right] using this

private lemma dvd_four_gExponent_odd_alg {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    (4 : ℤ) ∣ gExponent M ↔
      (((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4) := by
  have ha_sub_d : (4 : ℤ) ∣ M 0 0 - M 1 1 := dvd_sub_diag_four hM
  have hb_add_c : (4 : ℤ) ∣ M 0 1 + M 1 0 := dvd_add_offDiag_four hM
  have ha_add_d : (4 : ℤ) ∣ M 0 0 + M 1 1 := dvd_add_diag_four_of_odd hM hc
  obtain ⟨qad, hqad⟩ := ha_add_d
  obtain ⟨qbc, hqbc⟩ := hb_add_c
  obtain ⟨qsub, hqsub⟩ := ha_sub_d
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hd_even : Even (M 1 1) := by
    rcases Int.even_or_odd (M 1 1) with hd | hd
    · exact hd
    · exfalso
      have ha_odd : Odd (M 0 0) := by
        obtain ⟨kd, hkd⟩ := hd; exact ⟨kd + 2 * qsub, by linarith⟩
      have hb_odd : Odd (M 0 1) := by
        obtain ⟨kc, hkc⟩ := hc; exact ⟨2 * qbc - kc - 1, by linarith⟩
      have hev : Even (M 0 0 * M 1 1 - M 0 1 * M 1 0) := (ha_odd.mul hd).sub_odd (hb_odd.mul hc)
      rw [hdet] at hev
      exact (by decide : ¬Even (1 : ℤ)) hev
  obtain ⟨kd, hkd⟩ := hd_even
  have ha_even : Even (M 0 0) := ⟨kd + 2 * qsub, by linarith⟩
  obtain ⟨ka, hka⟩ := ha_even
  have hc' := hc
  obtain ⟨kc, hkc⟩ := hc'
  have hk_ev : Even (kc * (kc + 1)) := Int.even_mul_succ_self kc
  obtain ⟨m, hm⟩ := hk_ev
  have hkdd_ev : Even (kd * (kd - 1)) := by
    obtain ⟨w, hw⟩ := Int.even_mul_succ_self (kd - 1)
    exact ⟨w, by linear_combination hw⟩
  obtain ⟨w, hw⟩ := hkdd_ev
  have hk_det : qbc + kd = 2 * (qad * kd - qbc * kc - w + m) := by
    have heq4 : 4 * (qad * (2 * kd) - kd * kd - qbc * (2 * kc + 1) + kc * (kc + 1)) = 0 := by
      have ha_eq : M 0 0 = 4 * qad - M 1 1 := by linarith
      have hb_eq : M 0 1 = 4 * qbc - M 1 0 := by linarith
      calc 4 * (qad * (2 * kd) - kd * kd - qbc * (2 * kc + 1) + kc * (kc + 1))
        _ = (4 * qad - (kd + kd)) * (kd + kd) - (4 * qbc - (2 * kc + 1)) * (2 * kc + 1) - 1 := by
            ring
        _ = M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1 := by rw [← hkd, ← ha_eq, ← hkc, ← hb_eq]
        _ = 0 := sub_eq_zero.mpr hdet
    have heq4' : 4 * (2 * qad * kd - (w + w + kd) - (2 * (qbc * kc) + qbc) + (m + m)) = 0 := by
      calc 4 * (2 * qad * kd - (w + w + kd) - (2 * (qbc * kc) + qbc) + (m + m))
        _ = 4 * (qad * (2 * kd) - kd * kd - qbc * (2 * kc + 1) + kc * (kc + 1)) := by
            rw [← hw, ← hm]; ring
        _ = 0 := heq4
    linarith [heq4']
  have h16_prod : (16 : ℤ) ∣ 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
    have h1bc : 1 + M 0 1 * M 1 0 = M 0 0 * M 1 1 := by linarith
    rw [h1bc, hka, hkd]
    exact ⟨2 * ka * kd * M 1 0 * kd, by ring⟩
  have h4eq : 4 * gExponent M =
      12 * (M 1 0 + M 1 1 - 2) + (M 0 0 + M 1 1) * M 1 0 +
        (M 0 1 + M 1 0) * M 1 1 - 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
    rw [gExponent_of_odd hc]
    obtain ⟨q₁, hq₁⟩ := four_dvd_gExponent_odd_num₁ hM hc
    obtain ⟨q₂, hq₂⟩ := four_dvd_gExponent_odd_num₂ hM
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  set r : ℤ := qad * kd - qbc * kc - w + m
  have hqbc_eq : qbc = 2 * r - kd := by linarith [hk_det]
  obtain ⟨v, hv⟩ := h16_prod
  have h4diff : 4 * gExponent M - 4 * (qad + 1) * (2 * kc + 1) =
      16 * (kc + kd + r * kd - w - v - 1) := by
    have hmul := h4eq
    rw [hv] at hmul
    have h00eq : M 0 0 + M 1 1 = 4 * qad := hqad
    have h01eq : M 0 1 + M 1 0 = 4 * qbc := hqbc
    rw [h00eq, h01eq, hkc, hkd, hqbc_eq] at hmul
    linear_combination hmul - 8 * hw
  have h16_dvd : (16 : ℤ) ∣ 4 * gExponent M - 4 * (qad + 1) * (2 * kc + 1) :=
    ⟨kc + kd + r * kd - w - v - 1, h4diff⟩
  have hg4_iff : (4 : ℤ) ∣ gExponent M ↔ (4 : ℤ) ∣ (qad + 1) * (2 * kc + 1) := by
    rw [dvd_four_iff_four_mul_zmod16, ZMod.intCast_zmod_eq_zero_iff_dvd,
      show ((16 : ℕ) : ℤ) = (16 : ℤ) from rfl]
    constructor
    · intro h
      have h' := dvd_sub h h16_dvd
      change (16 : ℤ) ∣ _ at h'
      rcases h' with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    · rintro ⟨t, ht⟩
      have hmul : (16 : ℤ) ∣ 4 * (qad + 1) * (2 * kc + 1) := ⟨t, by linarith⟩
      exact (Int.dvd_iff_dvd_of_dvd_sub h16_dvd).mpr hmul
  have hcop : IsCoprime (2 * kc + 1) (4 : ℤ) := ⟨2 * kc + 1, -(kc * kc + kc), by ring⟩
  have hqad_div : (M 0 0 + M 1 1) / 4 = qad := by
    rw [hqad, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hg4_iff, hqad_div]
  constructor
  · intro h
    have hd4 : (4 : ℤ) ∣ qad + 1 := hcop.symm.dvd_of_dvd_mul_right h
    have hz : ((qad + 1 : ℤ) : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd4
    push_cast at hz
    exact eq_neg_iff_add_eq_zero.mpr hz
  · intro h
    have hz : ((qad + 1 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h, neg_add_cancel]
    have hd4 : (4 : ℤ) ∣ qad + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz
    exact dvd_mul_of_dvd_left hd4 _

private lemma dvd_four_gExponent_case3_alg {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h3 : lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
      lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S)) :
    (4 : ℤ) ∣ gExponent M ↔
      (((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4) := by
  have hodd : Odd (M 1 0) := (odd_one_zero_iff_lambdaHom hM).mpr (by
    rcases h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  exact dvd_four_gExponent_odd_alg hM hodd

private lemma dvd_four_gExponent_case4_alg {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h4 : lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112) :
    (4 : ℤ) ∣ gExponent M ↔
      (((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4) := by
  have hodd : Odd (M 1 0) := (odd_one_zero_iff_lambdaHom hM).mpr (by
    rcases h4 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  exact dvd_four_gExponent_odd_alg hM hodd

private lemma zmod16_lift_fin4 {x c : ℤ} (hx : (x : ZMod 4) = (c : ZMod 4)) :
    ∃ e : Fin 4, (x : ZMod 16) = (c : ZMod 16) + 4 * (e.1 : ZMod 16) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c x 4).mp hx.symm
  have hx' : x = c + 4 * t := by norm_num at ht; linarith
  have hrem_nn : 0 ≤ t % 4 := Int.emod_nonneg _ (by decide)
  have hrem_lt : t % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨⟨(t % 4).toNat, by omega⟩, ?_⟩
  have he : ((t % 4).toNat : ℤ) = t % 4 := Int.toNat_of_nonneg hrem_nn
  have h16 : (16 : ℤ) ∣ x - (c + 4 * ((t % 4).toNat : ℤ)) := by
    have hmod := Int.mul_ediv_add_emod t 4
    exact ⟨t / 4, by linarith⟩
  have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub
    (c + 4 * ((t % 4).toNat : ℤ)) x 16).mpr h16).symm
  push_cast at hz
  exact hz

private def pmMatch16 (t : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16)
    (a b c d : ZMod 16) : Bool :=
  (a == t.1) && (b == t.2.1) && (c == t.2.2.1) && (d == t.2.2.2)

private lemma pmMatch16_eq_true_iff (t : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16)
    (h : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1) (M : SL(2, ℤ)) :
    pmMatch16 t (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ↔
      lambdaHom 16 M = mkKer16Rep t h := by
  rw [mkKer16Rep, lambdaHom_eq_mkSLZMod_iff]
  simp [pmMatch16, Bool.and_eq_true, beq_iff_eq, and_assoc]

private def anyFin32 (f : Fin 32 → Bool) : Bool :=
  (List.finRange 32).any f

private lemma anyFin32_eq_true_iff (f : Fin 32 → Bool) :
    anyFin32 f = true ↔ ∃ i : Fin 32, f i = true := by
  simp [anyFin32]

private def checkPairFin4 (q : Fin 4 → Fin 4 → Bool) : Bool :=
  (q 0 0 && q 0 1 && q 0 2 && q 0 3) &&
  (q 1 0 && q 1 1 && q 1 2 && q 1 3) &&
  (q 2 0 && q 2 1 && q 2 2 && q 2 3) &&
  (q 3 0 && q 3 1 && q 3 2 && q 3 3)

private lemma checkPairFin4_apply {q : Fin 4 → Fin 4 → Bool}
    (h : checkPairFin4 q = true) (x y : Fin 4) : q x y = true := by
  fin_cases x <;> fin_cases y <;> simp_all [checkPairFin4]

private def liftCheck16 (r00 r01 r10 r11 : ℤ)
    (P : ZMod 16 → ZMod 16 → ZMod 16 → ZMod 16 → Bool)
    (x w y z : Fin 4) : Bool :=
  let a := (r00 : ZMod 16) + 4 * (x.1 : ZMod 16)
  let d := (r11 : ZMod 16) + 4 * (w.1 : ZMod 16)
  let b := (r01 : ZMod 16) + 4 * (y.1 : ZMod 16)
  let c := (r10 : ZMod 16) + 4 * (z.1 : ZMod 16)
  !(a * d - b * c == 1) || P a b c d

private lemma zmod16_lift_branch {M : SL(2, ℤ)} {r00 r01 r10 r11 : ℤ}
    {P : ZMod 16 → ZMod 16 → ZMod 16 → ZMod 16 → Bool}
    (hbr : (M 0 0 : ZMod 4) = (r00 : ZMod 4) ∧ (M 0 1 : ZMod 4) = (r01 : ZMod 4) ∧
      (M 1 0 : ZMod 4) = (r10 : ZMod 4) ∧ (M 1 1 : ZMod 4) = (r11 : ZMod 4))
    (hall : checkPairFin4 (fun x w ↦
      checkPairFin4 (fun y z ↦ liftCheck16 r00 r01 r10 r11 P x w y z)) = true) :
    P (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true := by
  have hdet := sl_det_zmod16 M
  rcases hbr with ⟨h00, h01, h10, h11⟩
  obtain ⟨x, hx⟩ := zmod16_lift_fin4 h00
  obtain ⟨y, hy⟩ := zmod16_lift_fin4 h01
  obtain ⟨z, hz⟩ := zmod16_lift_fin4 h10
  obtain ⟨w, hw⟩ := zmod16_lift_fin4 h11
  rw [hx, hy, hz, hw] at hdet ⊢
  have hc := checkPairFin4_apply (checkPairFin4_apply hall x w) y z
  simp only [liftCheck16, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
  exact hc.resolve_left (not_not.mpr hdet)

private lemma zmod16_pm_lift_bool {M : SL(2, ℤ)} {r00 r01 r10 r11 : ℤ}
    {P : ZMod 16 → ZMod 16 → ZMod 16 → ZMod 16 → Bool}
    (hpm : ((M 0 0 : ZMod 4) = (r00 : ZMod 4) ∧ (M 0 1 : ZMod 4) = (r01 : ZMod 4) ∧
        (M 1 0 : ZMod 4) = (r10 : ZMod 4) ∧ (M 1 1 : ZMod 4) = (r11 : ZMod 4)) ∨
      ((M 0 0 : ZMod 4) = ((-r00 : ℤ) : ZMod 4) ∧
        (M 0 1 : ZMod 4) = ((-r01 : ℤ) : ZMod 4) ∧
        (M 1 0 : ZMod 4) = ((-r10 : ℤ) : ZMod 4) ∧
        (M 1 1 : ZMod 4) = ((-r11 : ℤ) : ZMod 4)))
    (hPos : checkPairFin4 (fun x w ↦
      checkPairFin4 (fun y z ↦ liftCheck16 r00 r01 r10 r11 P x w y z)) = true)
    (hNeg : checkPairFin4 (fun x w ↦
      checkPairFin4 (fun y z ↦ liftCheck16 (-r00) (-r01) (-r10) (-r11) P x w y z)) = true) :
    P (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true := by
  rcases hpm with hbr | hbr
  · exact zmod16_lift_branch hbr hPos
  · exact zmod16_lift_branch hbr hNeg

private def condCase1Pred (a b c d : ZMod 16) : Bool :=
  (b - c == 4 * (-d + 1)) == anyFin32 (fun i ↦ pmMatch16 (case1Entries i) a b c d)

private def condCase2Pred (a b c d : ZMod 16) : Bool :=
  (b - c == 4 * (d - 1)) == anyFin32 (fun i ↦ pmMatch16 (case2Entries i) a b c d)

private def condCase3Pred (a b c d : ZMod 16) : Bool :=
  (a + d == 12) == anyFin32 (fun i ↦ pmMatch16 (case3Entries i) a b c d)

private def condCase4Pred (a b c d : ZMod 16) : Bool :=
  (a + d == 12) == anyFin32 (fun i ↦ pmMatch16 (case4Entries i) a b c d)

private lemma case1_pos_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 1 0 0 1 condCase1Pred x w y z)) = true := by
  decide

private lemma case1_neg_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 (-1) 0 0 (-1) condCase1Pred x w y z)) = true := by
  decide

private lemma case2_pos_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 1 2 2 1 condCase2Pred x w y z)) = true := by
  decide

private lemma case2_neg_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 (-1) (-2) (-2) (-1) condCase2Pred x w y z)) = true := by
  decide

private lemma case3_pos_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 0 (-1) 1 0 condCase3Pred x w y z)) = true := by
  decide

private lemma case3_neg_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 0 1 (-1) 0 condCase3Pred x w y z)) = true := by
  decide

private lemma case4_pos_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 2 (-1) 1 2 condCase4Pred x w y z)) = true := by
  decide

private lemma case4_neg_ok : checkPairFin4 (fun x w ↦
    checkPairFin4 (fun y z ↦ liftCheck16 (-2) 1 (-1) (-2) condCase4Pred x w y z)) = true := by
  decide

private lemma case_zmod16_iff_of_bool {P Q : Bool} (h : (P == Q) = true) :
    P = true ↔ Q = true := by
  rw [beq_iff_eq.mp h]

/-- `lem:level4-mod4` (1): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±1`,
`4 ∣ gExponent M` iff `(b - c) / 4 ≡ -d + 1 (mod 4)` iff `lambdaHom 16 M` belongs to the
32 modulo-`16` matrices `mod16KerCase1Rep i` (`i : Fin 32`). -/
theorem dvd_four_gExponent_case1 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h1 : lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1) :
    ((4 : ℤ) ∣ gExponent M ↔
        (((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((-M 1 1 + 1 : ℤ) : ZMod 4)) ∧
      ((((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((-M 1 1 + 1 : ℤ) : ZMod 4) ↔
        ∃ i : Fin 32, lambdaHom 16 M = mod16KerCase1Rep i) := by
  refine ⟨dvd_four_gExponent_case1_alg hM h1, ?_⟩
  have hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = -1) := by
    rw [← lambdaHom_eq_one_iff, ← lambdaHom_eq_neg_one_iff]
    exact h1
  have hb := case_zmod16_iff_of_bool (zmod16_pm_lift_bool (by simpa using hpm)
    case1_pos_ok case1_neg_ok)
  have hc4 : (4 : ℤ) ∣ M 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by
    rcases hpm with ⟨_, _, h10, _⟩ | ⟨_, _, h10, _⟩ <;> exact h10)
  have hbc4 : (4 : ℤ) ∣ M 0 1 - M 1 0 := dvd_sub_offDiag_four_of_even hM (by
    obtain ⟨q, hq⟩ := hc4; exact ⟨2 * q, by linarith⟩)
  rw [mod4_ediv4_eq_cast_iff _ _ hbc4]
  simp only [beq_iff_eq, anyFin32_eq_true_iff, pmMatch16_eq_true_iff _ (case1Entries_det _)] at hb
  simp_rw [mod16KerCase1Rep_def]
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg] using hb

/-- `lem:level4-mod4` (2): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±A4_1221`,
`4 ∣ gExponent M` iff `(b - c) / 4 ≡ d - 1 (mod 4)` iff `lambdaHom 16 M` belongs to the
32 modulo-`16` matrices `mod16KerCase2Rep i` (`i : Fin 32`). -/
theorem dvd_four_gExponent_case2 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h2 : lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221) :
    ((4 : ℤ) ∣ gExponent M ↔
        (((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((M 1 1 - 1 : ℤ) : ZMod 4)) ∧
      ((((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((M 1 1 - 1 : ℤ) : ZMod 4) ↔
        ∃ i : Fin 32, lambdaHom 16 M = mod16KerCase2Rep i) := by
  refine ⟨dvd_four_gExponent_case2_alg hM h2, ?_⟩
  have hA : A4_1221 = mkSLZMod 4 1 2 2 1 (by decide) := by
    rw [A4_1221_eq_mk]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = -2 ∧
        (M 1 0 : ZMod 4) = -2 ∧ (M 1 1 : ZMod 4) = -1) := by
    rw [← lambdaHom_eq_pm_mkSLZMod_iff (h := by decide), ← hA]
    exact h2
  have hb := case_zmod16_iff_of_bool (zmod16_pm_lift_bool (by simpa using hpm)
    case2_pos_ok case2_neg_ok)
  have hc_mod : (M 1 0 : ZMod 4) = 2 := by
    rcases hpm with ⟨_, _, h10, _⟩ | ⟨_, _, h10, _⟩
    · exact h10
    · rw [h10]; decide
  obtain ⟨kc', hkc'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 2 (M 1 0) 4).mp
    (by simpa using hc_mod.symm)
  have hev : Even (M 1 0) := ⟨1 + 2 * kc', by norm_num at hkc'; linarith⟩
  have hbc4 : (4 : ℤ) ∣ M 0 1 - M 1 0 := dvd_sub_offDiag_four_of_even hM hev
  rw [mod4_ediv4_eq_cast_iff _ _ hbc4]
  simp only [beq_iff_eq, anyFin32_eq_true_iff, pmMatch16_eq_true_iff _ (case2Entries_det _)] at hb
  simp_rw [mod16KerCase2Rep_def]
  simpa [Int.cast_sub, Int.cast_mul] using hb

/-- `lem:level4-mod4` (3): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±S`,
`4 ∣ gExponent M` iff `(a + d) / 4 ≡ -1 (mod 4)` iff `lambdaHom 16 M` belongs to the
32 modulo-`16` matrices `mod16KerCase3Rep i` (`i : Fin 32`). -/
theorem dvd_four_gExponent_case3 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h3 : lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
      lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S)) :
    ((4 : ℤ) ∣ gExponent M ↔
        (((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4)) ∧
      ((((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4) ↔
        ∃ i : Fin 32, lambdaHom 16 M = mod16KerCase3Rep i) := by
  refine ⟨dvd_four_gExponent_case3_alg hM h3, ?_⟩
  have hodd : Odd (M 1 0) := (odd_one_zero_iff_lambdaHom hM).mpr (by
    rcases h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have hS : lambdaHom 4 ModularGroup.S = mkSLZMod 4 0 (-1) 1 0 (by decide) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lambdaHom, ModularGroup.coe_S]
  have hpm : ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 0) ∨
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 0) := by
    have h := (lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)).mp (hS ▸ h3)
    simpa only [neg_zero, neg_neg] using h
  have hb := case_zmod16_iff_of_bool (zmod16_pm_lift_bool (by simpa using hpm)
    case3_pos_ok case3_neg_ok)
  have had4 : (4 : ℤ) ∣ M 0 0 + M 1 1 := dvd_add_diag_four_of_odd hM hodd
  rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) from by norm_num, mod4_ediv4_eq_cast_iff _ (-1) had4]
  simp only [beq_iff_eq, anyFin32_eq_true_iff, pmMatch16_eq_true_iff _ (case3Entries_det _)] at hb
  simp_rw [mod16KerCase3Rep_def]
  have h12 : (12 : ZMod 16) = ((4 * (-1 : ℤ) : ℤ) : ZMod 16) := by decide
  rw [h12] at hb
  simpa [Int.cast_add] using hb

/-- `lem:level4-mod4` (4): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±A4_2n112`,
`4 ∣ gExponent M` iff `(a + d) / 4 ≡ -1 (mod 4)` iff `lambdaHom 16 M` belongs to the
32 modulo-`16` matrices `mod16KerCase4Rep i` (`i : Fin 32`). -/
theorem dvd_four_gExponent_case4 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h4 : lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112) :
    ((4 : ℤ) ∣ gExponent M ↔
        (((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4)) ∧
      ((((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4) ↔
        ∃ i : Fin 32, lambdaHom 16 M = mod16KerCase4Rep i) := by
  refine ⟨dvd_four_gExponent_case4_alg hM h4, ?_⟩
  have hodd : Odd (M 1 0) := (odd_one_zero_iff_lambdaHom hM).mpr (by
    rcases h4 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  have hA : A4_2n112 = mkSLZMod 4 2 (-1) 1 2 (by decide) := by
    rw [A4_2n112_eq_mk]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpm : ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 2) ∨
      ((M 0 0 : ZMod 4) = -2 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = -2) := by
    have h := (lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)).mp (hA ▸ h4)
    simpa only [neg_neg] using h
  have hb := case_zmod16_iff_of_bool (zmod16_pm_lift_bool (by simpa using hpm)
    case4_pos_ok case4_neg_ok)
  have had4 : (4 : ℤ) ∣ M 0 0 + M 1 1 := dvd_add_diag_four_of_odd hM hodd
  rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) from by norm_num, mod4_ediv4_eq_cast_iff _ (-1) had4]
  simp only [beq_iff_eq, anyFin32_eq_true_iff, pmMatch16_eq_true_iff _ (case4Entries_det _)] at hb
  simp_rw [mod16KerCase4Rep_def]
  have h12 : (12 : ZMod 16) = ((4 * (-1 : ℤ) : ℤ) : ZMod 16) := by decide
  rw [h12] at hb
  simpa [Int.cast_add] using hb

private lemma gcd_twelve_pm_three {k : ℤ} (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    Int.gcd k 12 = 3 := by
  rcases hk with hk | hk <;> exact (gcd_twelve_of_modEq_level4 hk).trans (by decide)

private lemma zmod4_odd_iff (x : ℤ) : Odd x ↔ (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
  have hmod : (x : ZMod 4) = ((x % 4 : ℤ) : ZMod 4) :=
    ((ZMod.intCast_eq_intCast_iff (x % 4) x 4).mpr (Int.mod_modEq x 4)).symm
  rw [Int.odd_iff, hmod]
  have h04 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h04 with h | h | h | h <;> rw [h]
  · exact ⟨fun h2 ↦ by omega, fun h2 ↦ absurd h2 (by decide)⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by omega⟩
  · exact ⟨fun h2 ↦ by omega, fun h2 ↦ absurd h2 (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by omega⟩

private lemma mod4_odd_of_mod_eq_one_or_three {M : SL(2, ℤ)} {i : Fin 2} {j : Fin 2}
    (h : (M i j : ZMod 4) = 1 ∨ (M i j : ZMod 4) = 3) : Odd (M i j) :=
  (zmod4_odd_iff _).mpr h

private lemma mod4_ne_of_odd {x : ℤ} (hx : Odd x) :
    (x : ZMod 4) ≠ 0 ∧ (x : ZMod 4) ≠ 2 := by
  rcases (zmod4_odd_iff x).mp hx with h | h <;> rw [h] <;> decide

/-- Kernel characterization when `k ≡ ±3 [ZMOD 12]` (`thmk=3-level4`, congruence form). -/
theorem kerNuGPow_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔
      M ∈ gammaThetaLevel 4 ∧
        ((((M 0 1 : ZMod 4) = 0 ∧ (M 1 0 : ZMod 4) = 0) ∧
            (((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((-M 1 1 + 1 : ℤ) : ZMod 4)) ∨
          (((M 0 1 : ZMod 4) = 2 ∧ (M 1 0 : ZMod 4) = 2) ∧
            (((M 0 1 - M 1 0) / 4 : ℤ) : ZMod 4) = ((M 1 1 - 1 : ℤ) : ZMod 4)) ∨
          ((Odd (M 0 1) ∧ Odd (M 1 0)) ∧
            (((M 0 0 + M 1 1) / 4 : ℤ) : ZMod 4) = (-1 : ZMod 4))) := by
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 3) (m := 4) (by decide)
    (gcd_twelve_pm_three hk)]
  refine and_congr_right fun hM ↦ ?_
  rw [show ((4 : ℕ) : ℤ) = (4 : ℤ) from rfl]
  rcases mem_gammaThetaLevel_four_iff_lambdaHom.mp hM with
    h | h | h | h | h | h | h | h
  · have h1 := dvd_four_gExponent_case1 hM (Or.inl h)
    have h01 : (M 0 1 : ZMod 4) = 0 := by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h
    have h10 : (M 1 0 : ZMod 4) = 0 := by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h
    rw [h1.1]
    exact ⟨fun heq ↦ Or.inl ⟨⟨h01, h10⟩, heq⟩, by
      rintro (⟨_, heq⟩ | ⟨⟨h2, _⟩, _⟩ | ⟨⟨_, hodd⟩, _⟩)
      · exact heq
      · exact absurd (h01.symm.trans h2) (by decide)
      · exact absurd h10 (mod4_ne_of_odd hodd).1⟩
  · have h1 := dvd_four_gExponent_case1 hM (Or.inr h)
    have h01 : (M 0 1 : ZMod 4) = 0 := by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h
    have h10 : (M 1 0 : ZMod 4) = 0 := by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h
    rw [h1.1]
    exact ⟨fun heq ↦ Or.inl ⟨⟨h01, h10⟩, heq⟩, by
      rintro (⟨_, heq⟩ | ⟨⟨h2, _⟩, _⟩ | ⟨⟨_, hodd⟩, _⟩)
      · exact heq
      · exact absurd (h01.symm.trans h2) (by decide)
      · exact absurd h10 (mod4_ne_of_odd hodd).1⟩
  · have h2 := dvd_four_gExponent_case2 hM (Or.inl h)
    have h01 : (M 0 1 : ZMod 4) = 2 := by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h
    have h10 : (M 1 0 : ZMod 4) = 2 := by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h
    rw [h2.1]
    exact ⟨fun heq ↦ Or.inr (Or.inl ⟨⟨h01, h10⟩, heq⟩), by
      rintro (⟨⟨h0, _⟩, _⟩ | ⟨_, heq⟩ | ⟨⟨_, hodd⟩, _⟩)
      · exact absurd (h01.symm.trans h0) (by decide)
      · exact heq
      · exact absurd h10 (mod4_ne_of_odd hodd).2⟩
  · have h2 := dvd_four_gExponent_case2 hM (Or.inr h)
    have h01 : (M 0 1 : ZMod 4) = 2 := by
      have ha : (M 0 1 : ZMod 4) = -2 := by
        simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h
      rw [ha]; decide
    have h10 : (M 1 0 : ZMod 4) = 2 := by
      have hc : (M 1 0 : ZMod 4) = -2 := by
        simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h
      rw [hc]; decide
    rw [h2.1]
    exact ⟨fun heq ↦ Or.inr (Or.inl ⟨⟨h01, h10⟩, heq⟩), by
      rintro (⟨⟨h0, _⟩, _⟩ | ⟨_, heq⟩ | ⟨⟨_, hodd⟩, _⟩)
      · exact absurd (h01.symm.trans h0) (by decide)
      · exact heq
      · exact absurd h10 (mod4_ne_of_odd hodd).2⟩
  · have h3 := dvd_four_gExponent_case3 hM (Or.inl h)
    have h01 : Odd (M 0 1) := mod4_odd_of_mod_eq_one_or_three (Or.inr (by
      have hm : (M 0 1 : ZMod 4) = -1 := by
        simpa [coe_lambdaHom, ModularGroup.coe_S] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h
      exact hm.trans (by decide)))
    have h10 : Odd (M 1 0) := mod4_odd_of_mod_eq_one_or_three (Or.inl (by
      simpa [coe_lambdaHom, ModularGroup.coe_S] using
        congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h))
    rw [h3.1]
    exact ⟨fun heq ↦ Or.inr (Or.inr ⟨⟨h01, h10⟩, heq⟩), by
      rintro (⟨⟨h0, _⟩, _⟩ | ⟨⟨h2, _⟩, _⟩ | ⟨_, heq⟩)
      · exact absurd h0 (mod4_ne_of_odd h01).1
      · exact absurd h2 (mod4_ne_of_odd h01).2
      · exact heq⟩
  · have h3 := dvd_four_gExponent_case3 hM (Or.inr h)
    have h01 : Odd (M 0 1) := mod4_odd_of_mod_eq_one_or_three (Or.inl (by
      simpa [coe_lambdaHom, ModularGroup.coe_S] using
        congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h))
    have h10 : Odd (M 1 0) := mod4_odd_of_mod_eq_one_or_three (Or.inr (by
      have hm : (M 1 0 : ZMod 4) = -1 := by
        simpa [coe_lambdaHom, ModularGroup.coe_S] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h
      exact hm.trans (by decide)))
    rw [h3.1]
    exact ⟨fun heq ↦ Or.inr (Or.inr ⟨⟨h01, h10⟩, heq⟩), by
      rintro (⟨⟨h0, _⟩, _⟩ | ⟨⟨h2, _⟩, _⟩ | ⟨_, heq⟩)
      · exact absurd h0 (mod4_ne_of_odd h01).1
      · exact absurd h2 (mod4_ne_of_odd h01).2
      · exact heq⟩
  · have h4 := dvd_four_gExponent_case4 hM (Or.inl h)
    have h01 : Odd (M 0 1) := mod4_odd_of_mod_eq_one_or_three (Or.inr (by
      have hm : (M 0 1 : ZMod 4) = -1 := by
        simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h
      exact hm.trans (by decide)))
    have h10 : Odd (M 1 0) := mod4_odd_of_mod_eq_one_or_three (Or.inl (by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h))
    rw [h4.1]
    exact ⟨fun heq ↦ Or.inr (Or.inr ⟨⟨h01, h10⟩, heq⟩), by
      rintro (⟨⟨h0, _⟩, _⟩ | ⟨⟨h2, _⟩, _⟩ | ⟨_, heq⟩)
      · exact absurd h0 (mod4_ne_of_odd h01).1
      · exact absurd h2 (mod4_ne_of_odd h01).2
      · exact heq⟩
  · have h4 := dvd_four_gExponent_case4 hM (Or.inr h)
    have h01 : Odd (M 0 1) := mod4_odd_of_mod_eq_one_or_three (Or.inl (by
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 0 1) h))
    have h10 : Odd (M 1 0) := mod4_odd_of_mod_eq_one_or_three (Or.inr (by
      have hm : (M 1 0 : ZMod 4) = -1 := by
        simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X 1 0) h
      exact hm.trans (by decide)))
    rw [h4.1]
    exact ⟨fun heq ↦ Or.inr (Or.inr ⟨⟨h01, h10⟩, heq⟩), by
      rintro (⟨⟨h0, _⟩, _⟩ | ⟨⟨h2, _⟩, _⟩ | ⟨_, heq⟩)
      · exact absurd h0 (mod4_ne_of_odd h01).1
      · exact absurd h2 (mod4_ne_of_odd h01).2
      · exact heq⟩

private lemma mod4_eq_of_mod16_eq {M : SL(2, ℤ)} {r : SL(2, ZMod 16)}
    (h : lambdaHom 16 M = r) (u v : Fin 2) :
    (M u v : ZMod 4) = ((r u v).val : ZMod 4) := by
  have h16 : (M u v : ZMod 16) = r u v := by
    simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 16) ↦ X u v) h
  have hdvd : (16 : ℤ) ∣ M u v - ((r u v).val : ℤ) := by
    rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using h16.symm
  have hdvd4 : (4 : ℤ) ∣ M u v - ((r u v).val : ℤ) := dvd_trans (by decide : (4 : ℤ) ∣ 16) hdvd
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub ((r u v).val : ℤ) (M u v) 4).mpr hdvd4).symm

private lemma mod4_pm_of_mod16 {M : SL(2, ℤ)} {r : SL(2, ZMod 16)} (h : lambdaHom 16 M = r)
    {a b c d : ZMod 4}
    (hr : (((r 0 0).val : ZMod 4) = a ∧ ((r 0 1).val : ZMod 4) = b ∧
        ((r 1 0).val : ZMod 4) = c ∧ ((r 1 1).val : ZMod 4) = d) ∨
      (((r 0 0).val : ZMod 4) = -a ∧ ((r 0 1).val : ZMod 4) = -b ∧
        ((r 1 0).val : ZMod 4) = -c ∧ ((r 1 1).val : ZMod 4) = -d)) :
    ((M 0 0 : ZMod 4) = a ∧ (M 0 1 : ZMod 4) = b ∧
        (M 1 0 : ZMod 4) = c ∧ (M 1 1 : ZMod 4) = d) ∨
      ((M 0 0 : ZMod 4) = -a ∧ (M 0 1 : ZMod 4) = -b ∧
        (M 1 0 : ZMod 4) = -c ∧ (M 1 1 : ZMod 4) = -d) := by
  rw [mod4_eq_of_mod16_eq h 0 0, mod4_eq_of_mod16_eq h 0 1,
    mod4_eq_of_mod16_eq h 1 0, mod4_eq_of_mod16_eq h 1 1]
  exact hr

private lemma case1_lambda4 {M : SL(2, ℤ)} {i : Fin 32}
    (h : lambdaHom 16 M = mod16KerCase1Rep i) :
    lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1 := by
  have hchk : ∀ j : Fin 32,
      (((mod16KerCase1Rep j 0 0).val : ZMod 4) = 1 ∧
        ((mod16KerCase1Rep j 0 1).val : ZMod 4) = 0 ∧
        ((mod16KerCase1Rep j 1 0).val : ZMod 4) = 0 ∧
        ((mod16KerCase1Rep j 1 1).val : ZMod 4) = 1) ∨
      (((mod16KerCase1Rep j 0 0).val : ZMod 4) = -1 ∧
        ((mod16KerCase1Rep j 0 1).val : ZMod 4) = 0 ∧
        ((mod16KerCase1Rep j 1 0).val : ZMod 4) = 0 ∧
        ((mod16KerCase1Rep j 1 1).val : ZMod 4) = -1) := by
    decide
  rw [lambdaHom_eq_one_iff, lambdaHom_eq_neg_one_iff]
  exact mod4_pm_of_mod16 h (hchk i)

private lemma case2_lambda4 {M : SL(2, ℤ)} {i : Fin 32}
    (h : lambdaHom 16 M = mod16KerCase2Rep i) :
    lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221 := by
  have hchk : ∀ j : Fin 32,
      (((mod16KerCase2Rep j 0 0).val : ZMod 4) = 1 ∧
        ((mod16KerCase2Rep j 0 1).val : ZMod 4) = 2 ∧
        ((mod16KerCase2Rep j 1 0).val : ZMod 4) = 2 ∧
        ((mod16KerCase2Rep j 1 1).val : ZMod 4) = 1) ∨
      (((mod16KerCase2Rep j 0 0).val : ZMod 4) = -1 ∧
        ((mod16KerCase2Rep j 0 1).val : ZMod 4) = -2 ∧
        ((mod16KerCase2Rep j 1 0).val : ZMod 4) = -2 ∧
        ((mod16KerCase2Rep j 1 1).val : ZMod 4) = -1) := by
    decide
  have hA : A4_1221 = mkSLZMod 4 1 2 2 1 (by decide) := by
    rw [A4_1221_eq_mk]; ext u v; fin_cases u <;> fin_cases v <;> rfl
  rw [hA, lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)]
  exact mod4_pm_of_mod16 h (hchk i)

private lemma case3_lambda4 {M : SL(2, ℤ)} {i : Fin 32}
    (h : lambdaHom 16 M = mod16KerCase3Rep i) :
    lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
      lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S) := by
  have hchk : ∀ j : Fin 32,
      (((mod16KerCase3Rep j 0 0).val : ZMod 4) = 0 ∧
        ((mod16KerCase3Rep j 0 1).val : ZMod 4) = -1 ∧
        ((mod16KerCase3Rep j 1 0).val : ZMod 4) = 1 ∧
        ((mod16KerCase3Rep j 1 1).val : ZMod 4) = 0) ∨
      (((mod16KerCase3Rep j 0 0).val : ZMod 4) = -0 ∧
        ((mod16KerCase3Rep j 0 1).val : ZMod 4) = -(-1) ∧
        ((mod16KerCase3Rep j 1 0).val : ZMod 4) = -1 ∧
        ((mod16KerCase3Rep j 1 1).val : ZMod 4) = -0) := by
    decide
  have hS : lambdaHom 4 ModularGroup.S = mkSLZMod 4 0 (-1) 1 0 (by decide) := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [coe_lambdaHom, ModularGroup.coe_S]
  rw [hS, lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)]
  exact mod4_pm_of_mod16 h (hchk i)

private lemma case4_lambda4 {M : SL(2, ℤ)} {i : Fin 32}
    (h : lambdaHom 16 M = mod16KerCase4Rep i) :
    lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112 := by
  have hchk : ∀ j : Fin 32,
      (((mod16KerCase4Rep j 0 0).val : ZMod 4) = 2 ∧
        ((mod16KerCase4Rep j 0 1).val : ZMod 4) = -1 ∧
        ((mod16KerCase4Rep j 1 0).val : ZMod 4) = 1 ∧
        ((mod16KerCase4Rep j 1 1).val : ZMod 4) = 2) ∨
      (((mod16KerCase4Rep j 0 0).val : ZMod 4) = -2 ∧
        ((mod16KerCase4Rep j 0 1).val : ZMod 4) = -(-1) ∧
        ((mod16KerCase4Rep j 1 0).val : ZMod 4) = -1 ∧
        ((mod16KerCase4Rep j 1 1).val : ZMod 4) = -2) := by
    decide
  have hA : A4_2n112 = mkSLZMod 4 2 (-1) 1 2 (by decide) := by
    rw [A4_2n112_eq_mk]; ext u v; fin_cases u <;> fin_cases v <;> rfl
  rw [hA, lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)]
  exact mod4_pm_of_mod16 h (hchk i)

/-- Modulo-`16` matrix classification of `kerNuGPow k` when `k ≡ ±3 [ZMOD 12]`
(`thmk=3-level4`, matrix form). -/
theorem kerNuGPow_of_mod_twelve_eq_pm_three_lambdaHom {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔
      M ∈ gammaThetaLevel 4 ∧
        ((∃ i : Fin 32, lambdaHom 16 M = mod16KerCase1Rep i) ∨
          (∃ i : Fin 32, lambdaHom 16 M = mod16KerCase2Rep i) ∨
          (∃ i : Fin 32, lambdaHom 16 M = mod16KerCase3Rep i) ∨
          (∃ i : Fin 32, lambdaHom 16 M = mod16KerCase4Rep i)) := by
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 3) (m := 4) (by decide)
    (gcd_twelve_pm_three hk)]
  refine and_congr_right fun hM ↦ ?_
  rw [show ((4 : ℕ) : ℤ) = (4 : ℤ) from rfl]
  constructor
  · intro hdvd
    rcases mem_gammaThetaLevel_four_iff_lambdaHom.mp hM with
      h | h | h | h | h | h | h | h
    · exact Or.inl ((dvd_four_gExponent_case1 hM (Or.inl h)).2.mp
        ((dvd_four_gExponent_case1 hM (Or.inl h)).1.mp hdvd))
    · exact Or.inl ((dvd_four_gExponent_case1 hM (Or.inr h)).2.mp
        ((dvd_four_gExponent_case1 hM (Or.inr h)).1.mp hdvd))
    · exact Or.inr (Or.inl ((dvd_four_gExponent_case2 hM (Or.inl h)).2.mp
        ((dvd_four_gExponent_case2 hM (Or.inl h)).1.mp hdvd)))
    · exact Or.inr (Or.inl ((dvd_four_gExponent_case2 hM (Or.inr h)).2.mp
        ((dvd_four_gExponent_case2 hM (Or.inr h)).1.mp hdvd)))
    · exact Or.inr (Or.inr (Or.inl ((dvd_four_gExponent_case3 hM (Or.inl h)).2.mp
        ((dvd_four_gExponent_case3 hM (Or.inl h)).1.mp hdvd))))
    · exact Or.inr (Or.inr (Or.inl ((dvd_four_gExponent_case3 hM (Or.inr h)).2.mp
        ((dvd_four_gExponent_case3 hM (Or.inr h)).1.mp hdvd))))
    · exact Or.inr (Or.inr (Or.inr ((dvd_four_gExponent_case4 hM (Or.inl h)).2.mp
        ((dvd_four_gExponent_case4 hM (Or.inl h)).1.mp hdvd))))
    · exact Or.inr (Or.inr (Or.inr ((dvd_four_gExponent_case4 hM (Or.inr h)).2.mp
        ((dvd_four_gExponent_case4 hM (Or.inr h)).1.mp hdvd))))
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
    · have h4 := case1_lambda4 hi
      have hiff := dvd_four_gExponent_case1 hM h4
      exact hiff.1.mpr (hiff.2.mpr ⟨i, hi⟩)
    · have h4 := case2_lambda4 hi
      have hiff := dvd_four_gExponent_case2 hM h4
      exact hiff.1.mpr (hiff.2.mpr ⟨i, hi⟩)
    · have h4 := case3_lambda4 hi
      have hiff := dvd_four_gExponent_case3 hM h4
      exact hiff.1.mpr (hiff.2.mpr ⟨i, hi⟩)
    · have h4 := case4_lambda4 hi
      have hiff := dvd_four_gExponent_case4 hM h4
      exact hiff.1.mpr (hiff.2.mpr ⟨i, hi⟩)

/-- Unique coset representative `ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 4`,
`n = 0, 4, 8, 12`) of `gammaThetaLevel 4` modulo `kerNuGPow k` when `k ≡ ±3 [ZMOD 12]`. -/
theorem existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    ∃! j : Fin 4, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹ ∈ kerNuGPow k :=
  existsUnique_kerNuGPow_T_zpow_four (d := 3) (m := 4) (by decide) (gcd_twelve_pm_three hk) hM

/-- Coset decomposition of `gammaThetaLevel 4` modulo `kerNuGPow k` using
`ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 4`) when `k ≡ ±3 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    (gammaThetaLevel 4 : Set SL(2, ℤ)) =
      ⋃ j : Fin 4,
        (fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_four_right_coset_decomp_kerNuGPow (d := 3) (m := 4) (by decide)
    (gcd_twelve_pm_three hk)

/-- Pairwise disjointness of the `4` cosets when `k ≡ ±3 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (4 * (i : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow (d := 3) (m := 4) (by decide)
    (gcd_twelve_pm_three hk)

/-- The relative index of `kerNuGPow k` in `gammaThetaLevel 4` is `4` when `k ≡ ±3 [ZMOD 12]`. -/
theorem relIndex_kerNuGPow_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    (kerNuGPow k).relIndex (gammaThetaLevel 4) = 4 :=
  relIndex_kerNuGPow_gammaThetaLevel_four (d := 3) (m := 4) (by decide) (gcd_twelve_pm_three hk)

end ModThreeFour

/-! ### 2. Section 4.9: The Case `k ≡ ±1, ±5 [ZMOD 12]` (`thmk=1and5-level4`) -/

section ModOneOrFive

private lemma gcd_twelve_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    Int.gcd k 12 = 1 := by
  rcases hk with hk | hk | hk | hk <;>
    exact (gcd_twelve_of_modEq_level4 hk).trans (by decide)

/-- Kernel equality `kerNuGPow k = kerNuGPow 3 ⊓ kerNuGPow 4` when `k ≡ ±1, ±5 [ZMOD 12]`
(`thmk=1and5-level4`). -/
theorem kerNuGPow_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    kerNuGPow k = kerNuGPow 3 ⊓ kerNuGPow 4 := by
  ext M
  simp only [Subgroup.mem_inf]
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 1) (m := 12) (by decide)
      (gcd_twelve_pm_one_or_pm_five hk),
    mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 3) (m := 4) (by decide) (by decide),
    mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 4) (m := 3) (by decide) (by decide)]
  have hcop43 : IsCoprime (4 : ℤ) (3 : ℤ) := ⟨1, -1, by ring⟩
  constructor
  · rintro ⟨hM, h12⟩
    exact ⟨⟨hM, dvd_trans (by decide : (4 : ℤ) ∣ 12) h12⟩,
      ⟨hM, dvd_trans (by decide : (3 : ℤ) ∣ 12) h12⟩⟩
  · rintro ⟨⟨hM, h4⟩, ⟨_, h3⟩⟩
    exact ⟨hM, hcop43.mul_dvd h4 h3⟩

/-- Unique coset representative `ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 12`,
`n = 0, 4, ..., 44`) of `gammaThetaLevel 4` modulo `kerNuGPow k` when
`k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12])
    {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    ∃! j : Fin 12, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹ ∈ kerNuGPow k :=
  existsUnique_kerNuGPow_T_zpow_four (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk) hM

/-- Coset decomposition of `gammaThetaLevel 4` modulo `kerNuGPow k` using
`ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 12`) when `k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    (gammaThetaLevel 4 : Set SL(2, ℤ)) =
      ⋃ j : Fin 12,
        (fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_four_right_coset_decomp_kerNuGPow (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk)

/-- Pairwise disjointness of the `12` cosets when `k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    Pairwise fun i j : Fin 12 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (4 * (i : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk)

/-- The relative index of `kerNuGPow k` in `gammaThetaLevel 4` is `12` when
`k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem relIndex_kerNuGPow_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    (kerNuGPow k).relIndex (gammaThetaLevel 4) = 12 :=
  relIndex_kerNuGPow_gammaThetaLevel_four (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk)

end ModOneOrFive

end Papers.arxiv_2602_22471

