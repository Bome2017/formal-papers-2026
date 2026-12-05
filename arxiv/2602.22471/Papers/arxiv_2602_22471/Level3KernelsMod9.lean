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

public import Papers.arxiv_2602_22471.Level3Kernels

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Defs

/-!
# Kernels of `\nu_{F^k}` and Coset Decompositions in `\Gamma_{\theta, 3}` (Sections 3.9–3.11)

This module formalizes Sections 3.9–3.11 of Kazuhide Matsuda, "Analogue of the theta group
$\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

It characterizes `kerNuFPow k` and its coset decomposition modulo `ModularGroup.T ^ (3 * (j : ℤ))`
for the remaining residue classes $k \equiv \pm 4$, $k \equiv \pm 2$, and $k \equiv \pm 1, \pm 5
\pmod{12}$, including the explicit $18$ modulo-$9$ sign classes in `lem:level3-mod3` and
`thmk=4-level3`.

## Main declarations

- `mod9KerIRep`, `mod9KerSRep`, `dvd_three_fExponent_of_dvd_odd`,
  `dvd_three_fExponent_of_dvd_even`, `dvd_three_fExponent_of_not_dvd_odd`,
  `dvd_three_fExponent_of_not_dvd_even`, `kerNuFPow_of_mod_twelve_eq_pm_four`,
  `kerNuFPow_of_mod_twelve_eq_pm_four_lambdaHom`: modulo-$9$ classifications and coset
  decomposition for $k \equiv \pm 4 \pmod{12}$.
- `kerNuFPow_of_mod_twelve_eq_pm_two`: intersection characterization and coset decomposition for
  $k \equiv \pm 2 \pmod{12}$.
- `kerNuFPow_of_mod_twelve_eq_pm_one_or_pm_five`: intersection characterization and coset
  decomposition for $k \equiv \pm 1, \pm 5 \pmod{12}$.

## Source correspondence

- Section 3.9 (`lem:level3-mod3`, `thmk=4-level3`, $k \equiv \pm 4 \bmod 12$):
  `mod9KerIRep`, `mod9KerSRep`, `dvd_three_fExponent_of_dvd_odd`,
  `dvd_three_fExponent_of_dvd_even`, `dvd_three_fExponent_of_not_dvd_odd`,
  `dvd_three_fExponent_of_not_dvd_even`, `kerNuFPow_of_mod_twelve_eq_pm_four`,
  `kerNuFPow_of_mod_twelve_eq_pm_four_lambdaHom`,
  `existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_four`,
  `gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_four`,
  `gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_four`,
  `relIndex_kerNuFPow_of_mod_twelve_eq_pm_four`.
- Section 3.10 (`thmk=2-level3`, $k \equiv \pm 2 \bmod 12$):
  `kerNuFPow_of_mod_twelve_eq_pm_two`,
  `existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_two`,
  `gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_two`,
  `gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_two`,
  `relIndex_kerNuFPow_of_mod_twelve_eq_pm_two`.
- Section 3.11 (`thmk=1and5`, $k \equiv \pm 1, \pm 5 \bmod 12$):
  `kerNuFPow_of_mod_twelve_eq_pm_one_or_pm_five`,
  `existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_one_or_pm_five`,
  `gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_one_or_pm_five`,
  `gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_one_or_pm_five`,
  `relIndex_kerNuFPow_of_mod_twelve_eq_pm_one_or_pm_five`.

## Formalization notes

None for Sections 3.9–3.11 formalized in this module.
-/

public section

open Matrix Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups

namespace Papers.arxiv_2602_22471

/-! ### 1. Section 3.9: The Case `k ≡ ±4 [ZMOD 12]` -/

section ModFourThree

/-- The `9` modulo-`9` matrix representatives (up to sign `±`) corresponding to `3 ∣ c` and
`b / 3 ≡ c / 3 (mod 3)` in `gammaThetaLevel 3`. -/
@[expose]
def mod9KerIRep (i : Fin 9) : SL(2, ZMod 9) :=
  match i with
  | 0 => mkSLZMod 9 1 0 0 1 (by decide)
  | 1 => mkSLZMod 9 1 3 3 1 (by decide)
  | 2 => mkSLZMod 9 1 (-3) (-3) 1 (by decide)
  | 3 => mkSLZMod 9 4 0 0 (-2) (by decide)
  | 4 => mkSLZMod 9 4 3 3 (-2) (by decide)
  | 5 => mkSLZMod 9 4 (-3) (-3) (-2) (by decide)
  | 6 => mkSLZMod 9 (-2) 0 0 4 (by decide)
  | 7 => mkSLZMod 9 (-2) 3 3 4 (by decide)
  | 8 => mkSLZMod 9 (-2) (-3) (-3) 4 (by decide)

/-- Definitional formula for `mod9KerIRep`. -/
theorem mod9KerIRep_def (i : Fin 9) :
    mod9KerIRep i = match i with
      | 0 => mkSLZMod 9 1 0 0 1 (by decide)
      | 1 => mkSLZMod 9 1 3 3 1 (by decide)
      | 2 => mkSLZMod 9 1 (-3) (-3) 1 (by decide)
      | 3 => mkSLZMod 9 4 0 0 (-2) (by decide)
      | 4 => mkSLZMod 9 4 3 3 (-2) (by decide)
      | 5 => mkSLZMod 9 4 (-3) (-3) (-2) (by decide)
      | 6 => mkSLZMod 9 (-2) 0 0 4 (by decide)
      | 7 => mkSLZMod 9 (-2) 3 3 4 (by decide)
      | 8 => mkSLZMod 9 (-2) (-3) (-3) 4 (by decide) := by
  fin_cases i <;> rfl

/-- The `9` modulo-`9` matrix representatives (up to sign `±`) corresponding to `¬(3 ∣ c)` and
`a / 3 ≡ -d / 3 (mod 3)` in `gammaThetaLevel 3`. -/
@[expose]
def mod9KerSRep (i : Fin 9) : SL(2, ZMod 9) :=
  match i with
  | 0 => mkSLZMod 9 0 (-1) 1 0 (by decide)
  | 1 => mkSLZMod 9 0 2 4 0 (by decide)
  | 2 => mkSLZMod 9 0 (-4) (-2) 0 (by decide)
  | 3 => mkSLZMod 9 3 (-1) 1 (-3) (by decide)
  | 4 => mkSLZMod 9 3 2 4 (-3) (by decide)
  | 5 => mkSLZMod 9 3 (-4) (-2) (-3) (by decide)
  | 6 => mkSLZMod 9 (-3) (-1) 1 3 (by decide)
  | 7 => mkSLZMod 9 (-3) 2 4 3 (by decide)
  | 8 => mkSLZMod 9 (-3) (-4) (-2) 3 (by decide)

/-- Definitional formula for `mod9KerSRep`. -/
theorem mod9KerSRep_def (i : Fin 9) :
    mod9KerSRep i = match i with
      | 0 => mkSLZMod 9 0 (-1) 1 0 (by decide)
      | 1 => mkSLZMod 9 0 2 4 0 (by decide)
      | 2 => mkSLZMod 9 0 (-4) (-2) 0 (by decide)
      | 3 => mkSLZMod 9 3 (-1) 1 (-3) (by decide)
      | 4 => mkSLZMod 9 3 2 4 (-3) (by decide)
      | 5 => mkSLZMod 9 3 (-4) (-2) (-3) (by decide)
      | 6 => mkSLZMod 9 (-3) (-1) 1 3 (by decide)
      | 7 => mkSLZMod 9 (-3) 2 4 3 (by decide)
      | 8 => mkSLZMod 9 (-3) (-4) (-2) 3 (by decide) := by
  fin_cases i <;> rfl

private lemma sl_det_zmod (N : ℕ) (M : SL(2, ℤ)) :
    (M 0 0 : ZMod N) * (M 1 1 : ZMod N) - (M 0 1 : ZMod N) * (M 1 0 : ZMod N) = 1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe
    rwa [Matrix.det_fin_two] at hm
  have hc := congrArg (Int.cast : ℤ → ZMod N) h
  simpa using hc

private lemma mod9KerIRep_offdiag_eq (i : Fin 9) :
    mod9KerIRep i 0 1 = mod9KerIRep i 1 0 := by
  fin_cases i <;> rfl

private lemma mod9KerIRep_three_mul_offdiag (i : Fin 9) :
    (3 : ZMod 9) * mod9KerIRep i 1 0 = 0 := by
  fin_cases i <;> decide

private lemma mod9KerSRep_diag_eq_neg (i : Fin 9) :
    mod9KerSRep i 0 0 = -(mod9KerSRep i 1 1) := by
  fin_cases i <;> rfl

private lemma mod9KerSRep_three_mul_diag (i : Fin 9) :
    (3 : ZMod 9) * mod9KerSRep i 0 0 = 0 := by
  fin_cases i <;> decide

private lemma zmod9_mul_eq_one_cases (a d : ZMod 9) (h : a * d = 1) :
    (a = 1 ∧ d = 1) ∨ (a = 4 ∧ d = -2) ∨ (a = -2 ∧ d = 4) ∨
      (a = -1 ∧ d = -1) ∨ (a = -4 ∧ d = 2) ∨ (a = 2 ∧ d = -4) := by
  revert a d h
  decide

private lemma zmod9_mul_eq_neg_one_cases (b c : ZMod 9) (h : b * c = -1) :
    (b = -1 ∧ c = 1) ∨ (b = -4 ∧ c = -2) ∨ (b = 2 ∧ c = 4) ∨
      (b = 1 ∧ c = -1) ∨ (b = 4 ∧ c = 2) ∨ (b = -2 ∧ c = -4) := by
  revert b c h
  decide

private lemma zmod9_three_mul_eq_zero (x : ZMod 9) (h : (3 : ZMod 9) * x = 0) :
    x = 0 ∨ x = 3 ∨ x = -3 := by
  revert x h
  decide

private lemma mod3_div_eq_iff_mod9_of_dvd {x y : ℤ} (hx : (3 : ℤ) ∣ x) (hy : (3 : ℤ) ∣ y) :
    ((x / 3 : ℤ) : ZMod 3) = ((y / 3 : ℤ) : ZMod 3) ↔ (x : ZMod 9) = (y : ZMod 9) := by
  obtain ⟨q₁, rfl⟩ := hx
  obtain ⟨q₂, rfl⟩ := hy
  rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
    ← sub_eq_zero, ← sub_eq_zero (b := ((3 * q₂ : ℤ) : ZMod 9)), ← Int.cast_sub, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsub : 3 * q₁ - 3 * q₂ = 3 * (q₁ - q₂) := by ring
  rw [hsub]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by linear_combination 3 * ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by omega⟩

private lemma mod3_div_eq_neg_iff_mod9_of_dvd {x y : ℤ} (hx : (3 : ℤ) ∣ x) (hy : (3 : ℤ) ∣ y) :
    ((x / 3 : ℤ) : ZMod 3) = -((y / 3 : ℤ) : ZMod 3) ↔ (x : ZMod 9) = -(y : ZMod 9) := by
  obtain ⟨q₁, rfl⟩ := hx
  obtain ⟨q₂, rfl⟩ := hy
  rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
    ← sub_eq_zero, sub_neg_eq_add, ← sub_eq_zero (b := -((3 * q₂ : ℤ) : ZMod 9)), sub_neg_eq_add,
    ← Int.cast_add, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hadd : 3 * q₁ + 3 * q₂ = 3 * (q₁ + q₂) := by ring
  rw [hadd]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by linear_combination 3 * ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by omega⟩

private lemma dvd_three_zero_one_of_dvd_one_zero' {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) : (3 : ℤ) ∣ M 0 1 := by
  rw [mem_gammaThetaLevel_iff] at hM
  have hc0 : (M 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hc
  have hb0 : (M 0 1 : ZMod 3) = 0 := by rw [hM.2, hc0, neg_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hb0

private lemma dvd_three_diag_of_not_dvd_one_zero' {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) : (3 : ℤ) ∣ M 0 0 ∧ (3 : ℤ) ∣ M 1 1 := by
  have hlam := (not_dvd_three_one_zero_iff_lambdaHom_pm_S hM).mp hc
  constructor <;> refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
  · rcases hlam with h | h <;>
      simpa [ModularGroup.coe_S] using congrArg (fun A : SL(2, ZMod 3) ↦ A 0 0) h
  · rcases hlam with h | h <;>
      simpa [ModularGroup.coe_S] using congrArg (fun A : SL(2, ZMod 3) ↦ A 1 1) h

private lemma zmod3_unit_mul_eq_zero_iff {x y : ZMod 3} (hx : x ≠ 0) :
    x * y = 0 ↔ y = 0 := by
  revert x y hx
  decide

private lemma dvd_three_unit_mul_one_one_ne_zero {M : SL(2, ℤ)} (hdvd : (3 : ℤ) ∣ M 1 0) :
    (M 1 1 : ZMod 3) ≠ 0 := by
  have hdet := sl_det_zmod 3 M
  have hc3 : (M 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd
  rw [hc3, mul_zero, sub_zero] at hdet
  intro hd0
  rw [hd0, mul_zero] at hdet
  exact (by decide : (0 : ZMod 3) ≠ 1) hdet

private lemma zmod3_eq_zero_iff_dvd (x : ℤ) : (x : ZMod 3) = 0 ↔ (3 : ℤ) ∣ x := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x 3

private lemma dvd_three_fExponent_iff_of_dvd_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    (3 : ℤ) ∣ fExponent M ↔ ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3) := by
  obtain ⟨b', hb'⟩ := dvd_three_zero_one_of_dvd_one_zero' hM hdvd
  obtain ⟨c', hc'⟩ := hdvd
  have hbdiv : M 0 1 / 3 = b' := by rw [hb', Int.mul_ediv_cancel_left _ (by decide)]
  have hcdiv : M 1 0 / 3 = c' := by rw [hc', Int.mul_ediv_cancel_left _ (by decide)]
  have hd_ne : (M 1 1 : ZMod 3) ≠ 0 := dvd_three_unit_mul_one_one_ne_zero ⟨c', hc'⟩
  rw [hbdiv, hcdiv, ← zmod3_eq_zero_iff_dvd (fExponent M),
    fExponent_of_dvd_even ⟨c', hc'⟩ hc, hb', hc']
  have hq : ((3 * b' - 3 * c') * M 1 1) / 3 = (b' - c') * M 1 1 := by
    rw [show (3 * b' - 3 * c') * M 1 1 = 3 * ((b' - c') * M 1 1) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  rw [hq]
  have hcast : ((3 * (M 1 1 - 1) + (b' - c') * M 1 1 : ℤ) : ZMod 3) =
      (M 1 1 : ZMod 3) * ((b' : ZMod 3) - (c' : ZMod 3)) := by
    push_cast
    have h30 : (3 : ZMod 3) = 0 := rfl
    rw [h30, zero_mul, zero_add]
    ring
  rw [hcast, zmod3_unit_mul_eq_zero_iff hd_ne, sub_eq_zero]

private lemma dvd_three_fExponent_iff_of_dvd_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    (3 : ℤ) ∣ fExponent M ↔ ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3) := by
  obtain ⟨b', hb'⟩ := dvd_three_zero_one_of_dvd_one_zero' hM hdvd
  obtain ⟨c', hc'⟩ := hdvd
  have hbdiv : M 0 1 / 3 = b' := by rw [hb', Int.mul_ediv_cancel_left _ (by decide)]
  have hcdiv : M 1 0 / 3 = c' := by rw [hc', Int.mul_ediv_cancel_left _ (by decide)]
  have hd_ne : (M 1 1 : ZMod 3) ≠ 0 := dvd_three_unit_mul_one_one_ne_zero ⟨c', hc'⟩
  have had : (M 0 0 : ZMod 3) = (M 1 1 : ZMod 3) := (mem_gammaThetaLevel_iff.mp hM).1
  rw [hbdiv, hcdiv, ← zmod3_eq_zero_iff_dvd (fExponent M),
    fExponent_of_dvd_odd ⟨c', hc'⟩ hc, hb', hc']
  have hq1 : ((M 0 0 + M 1 1) * (3 * c')) / 3 = (M 0 0 + M 1 1) * c' := by
    rw [show (M 0 0 + M 1 1) * (3 * c') = 3 * ((M 0 0 + M 1 1) * c') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hq2 : (4 * (3 * b') * M 1 1) / 3 = 4 * b' * M 1 1 := by
    rw [show 4 * (3 * b') * M 1 1 = 3 * (4 * b' * M 1 1) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  rw [hq1, hq2]
  have hcast : ((3 * (3 * c') + (M 0 0 + M 1 1) * c' + 4 * b' * M 1 1 : ℤ) : ZMod 3) =
      (M 1 1 : ZMod 3) * ((b' : ZMod 3) - (c' : ZMod 3)) := by
    push_cast
    rw [had]
    have h30 : (3 : ZMod 3) = 0 := rfl
    have h41 : (4 : ZMod 3) = 1 := rfl
    have h2m1 : ((1 : ZMod 3) + 1) = -1 := by decide
    rw [h30, zero_mul, zero_add, h41]
    calc ((M 1 1 : ZMod 3) + (M 1 1 : ZMod 3)) * (c' : ZMod 3) +
          1 * (b' : ZMod 3) * (M 1 1 : ZMod 3)
        = (M 1 1 : ZMod 3) * (b' : ZMod 3) +
            ((1 : ZMod 3) + 1) * (M 1 1 : ZMod 3) * (c' : ZMod 3) := by ring
      _ = (M 1 1 : ZMod 3) * ((b' : ZMod 3) - (c' : ZMod 3)) := by rw [h2m1]; ring
  rw [hcast, zmod3_unit_mul_eq_zero_iff hd_ne, sub_eq_zero]

private lemma dvd_three_fExponent_iff_of_not_dvd_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    (3 : ℤ) ∣ fExponent M ↔ ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3) := by
  obtain ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ := dvd_three_diag_of_not_dvd_one_zero' hM hndvd
  have hadiv : M 0 0 / 3 = a' := by rw [ha', Int.mul_ediv_cancel_left _ (by decide)]
  have hddiv : M 1 1 / 3 = d' := by rw [hd', Int.mul_ediv_cancel_left _ (by decide)]
  have hc_ne : (M 1 0 : ZMod 3) ≠ 0 := fun h0 ↦
    hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)
  have hbc : (M 0 1 : ZMod 3) = -(M 1 0 : ZMod 3) := (mem_gammaThetaLevel_iff.mp hM).2
  rw [hadiv, hddiv, ← zmod3_eq_zero_iff_dvd (fExponent M),
    fExponent_of_not_dvd_even hndvd hc, ha', hd']
  have hq1 : ((M 0 1 - M 1 0) * (3 * d')) / 3 = (M 0 1 - M 1 0) * d' := by
    rw [show (M 0 1 - M 1 0) * (3 * d') = 3 * ((M 0 1 - M 1 0) * d') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hq2 : (4 * (3 * a') * M 1 0) / 3 = 4 * a' * M 1 0 := by
    rw [show 4 * (3 * a') * M 1 0 = 3 * (4 * a' * M 1 0) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  rw [hq1, hq2]
  have hcast : ((3 * (3 * d' + 1) + (M 0 1 - M 1 0) * d' + 4 * a' * M 1 0 : ℤ) : ZMod 3) =
      (M 1 0 : ZMod 3) * ((a' : ZMod 3) + (d' : ZMod 3)) := by
    push_cast
    rw [hbc]
    have h30 : (3 : ZMod 3) = 0 := rfl
    have h41 : (4 : ZMod 3) = 1 := rfl
    have hm2 : (-(2 : ZMod 3)) = 1 := by decide
    rw [h30, zero_mul, zero_add, h41]
    calc (-(M 1 0 : ZMod 3) - (M 1 0 : ZMod 3)) * (d' : ZMod 3) +
          1 * (a' : ZMod 3) * (M 1 0 : ZMod 3)
        = (-(2 : ZMod 3)) * (M 1 0 : ZMod 3) * (d' : ZMod 3) +
            (M 1 0 : ZMod 3) * (a' : ZMod 3) := by ring
      _ = (M 1 0 : ZMod 3) * ((a' : ZMod 3) + (d' : ZMod 3)) := by rw [hm2]; ring
  rw [hcast, zmod3_unit_mul_eq_zero_iff hc_ne, add_eq_zero_iff_eq_neg]

private lemma dvd_three_fExponent_iff_of_not_dvd_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    (3 : ℤ) ∣ fExponent M ↔ ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3) := by
  obtain ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ := dvd_three_diag_of_not_dvd_one_zero' hM hndvd
  have hadiv : M 0 0 / 3 = a' := by rw [ha', Int.mul_ediv_cancel_left _ (by decide)]
  have hddiv : M 1 1 / 3 = d' := by rw [hd', Int.mul_ediv_cancel_left _ (by decide)]
  have hc_ne : (M 1 0 : ZMod 3) ≠ 0 := fun h0 ↦
    hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)
  rw [hadiv, hddiv, ← zmod3_eq_zero_iff_dvd (fExponent M),
    fExponent_of_not_dvd_odd hndvd hc, ha', hd']
  have hq : ((3 * a' + 3 * d') * M 1 0) / 3 = (a' + d') * M 1 0 := by
    rw [show (3 * a' + 3 * d') * M 1 0 = 3 * ((a' + d') * M 1 0) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  rw [hq]
  have hcast : ((3 * (M 1 0 + 2) + (a' + d') * M 1 0 : ℤ) : ZMod 3) =
      (M 1 0 : ZMod 3) * ((a' : ZMod 3) + (d' : ZMod 3)) := by
    push_cast
    have h30 : (3 : ZMod 3) = 0 := rfl
    rw [h30, zero_mul, zero_add]
    ring
  rw [hcast, zmod3_unit_mul_eq_zero_iff hc_ne, add_eq_zero_iff_eq_neg]

private def mod9KerIFind (a c : ZMod 9) : Fin 9 :=
  ((List.finRange 9).find? fun i : Fin 9 ↦
    let r := mod9KerIRep i
    (a == r 0 0 && c == r 1 0) || (a == -(r 0 0) && c == -(r 1 0))).getD 0

private def mod9KerSFind (a c : ZMod 9) : Fin 9 :=
  ((List.finRange 9).find? fun i : Fin 9 ↦
    let r := mod9KerSRep i
    (a == r 0 0 && c == r 1 0) || (a == -(r 0 0) && c == -(r 1 0))).getD 0

private lemma lambdaHom_eq_of_entries {N : ℕ} {M : SL(2, ℤ)} {A : SL(2, ZMod N)}
    (h00 : (M 0 0 : ZMod N) = A 0 0) (h01 : (M 0 1 : ZMod N) = A 0 1)
    (h10 : (M 1 0 : ZMod N) = A 1 0) (h11 : (M 1 1 : ZMod N) = A 1 1) :
    lambdaHom N M = A := by
  ext r s
  rcases r with ⟨_ | _ | _, hr⟩ <;> rcases s with ⟨_ | _ | _, hs⟩
  · simpa [coe_lambdaHom] using h00
  · simpa [coe_lambdaHom] using h01
  · exact absurd hs (by omega)
  · simpa [coe_lambdaHom] using h10
  · simpa [coe_lambdaHom] using h11
  · exact absurd hs (by omega)
  · exact absurd hr (by omega)
  · exact absurd hr (by omega)
  · exact absurd hr (by omega)

private lemma mod9_pmI_iff_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) :
    ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3) ↔
      ∃ i : Fin 9, lambdaHom 9 M = mod9KerIRep i ∨ lambdaHom 9 M = -(mod9KerIRep i) := by
  have hb3 : (3 : ℤ) ∣ M 0 1 := dvd_three_zero_one_of_dvd_one_zero' hM hdvd
  rw [mod3_div_eq_iff_mod9_of_dvd hb3 hdvd]
  constructor
  · intro heq
    have hdet := sl_det_zmod 9 M
    have hbc0 : (M 0 1 : ZMod 9) * (M 1 0 : ZMod 9) = 0 := by
      obtain ⟨q₁, hq₁⟩ := hb3
      obtain ⟨q₂, hq₂⟩ := hdvd
      have h0 : ((M 0 1 * M 1 0 : ℤ) : ZMod 9) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ⟨q₁ * q₂, by rw [hq₁, hq₂]; ring⟩
      simpa using h0
    rw [hbc0, sub_zero] at hdet
    have had := zmod9_mul_eq_one_cases _ _ hdet
    have hc9 : (3 : ZMod 9) * (M 1 0 : ZMod 9) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have h0 : ((3 * M 1 0 : ℤ) : ZMod 9) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ⟨q, by rw [hq]; ring⟩
      simpa using h0
    have hccases := zmod9_three_mul_eq_zero _ hc9
    refine ⟨mod9KerIFind (M 0 0) (M 1 0), ?_⟩
    have hmatch : ∀ a c d : ZMod 9,
        ((a = 1 ∧ d = 1) ∨ (a = 4 ∧ d = -2) ∨ (a = -2 ∧ d = 4) ∨
          (a = -1 ∧ d = -1) ∨ (a = -4 ∧ d = 2) ∨ (a = 2 ∧ d = -4)) →
        (c = 0 ∨ c = 3 ∨ c = -3) →
        (let r := mod9KerIRep (mod9KerIFind a c)
        (a = r 0 0 ∧ c = r 0 1 ∧ c = r 1 0 ∧ d = r 1 1) ∨
          (a = -(r 0 0) ∧ c = -(r 0 1) ∧ c = -(r 1 0) ∧ d = -(r 1 1))) := by
      rintro a c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          (rfl | rfl | rfl) <;> decide
    rcases hmatch (M 0 0) (M 1 0) (M 1 1) had hccases with h | h
    · left
      exact lambdaHom_eq_of_entries h.1 (heq.trans h.2.1) h.2.2.1 h.2.2.2
    · right
      exact lambdaHom_eq_of_entries (by simpa using h.1) (by simpa [heq] using h.2.1)
        (by simpa using h.2.2.1) (by simpa using h.2.2.2)
  · rintro ⟨i, h | h⟩
    · have h01 := congrArg (fun X : SL(2, ZMod 9) ↦ X 0 1) h
      have h10 := congrArg (fun X : SL(2, ZMod 9) ↦ X 1 0) h
      simp only [coe_lambdaHom] at h01 h10
      rw [h01, h10, mod9KerIRep_offdiag_eq i]
    · have h01 := congrArg (fun X : SL(2, ZMod 9) ↦ X 0 1) h
      have h10 := congrArg (fun X : SL(2, ZMod 9) ↦ X 1 0) h
      simp only [coe_lambdaHom, coe_neg, Matrix.neg_apply] at h01 h10
      rw [h01, h10, mod9KerIRep_offdiag_eq i]

private lemma mod9_pmS_iff_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) :
    ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3) ↔
      ∃ i : Fin 9, lambdaHom 9 M = mod9KerSRep i ∨ lambdaHom 9 M = -(mod9KerSRep i) := by
  obtain ⟨ha3, hd3⟩ := dvd_three_diag_of_not_dvd_one_zero' hM hndvd
  rw [mod3_div_eq_neg_iff_mod9_of_dvd ha3 hd3]
  constructor
  · intro heq
    have hdet := sl_det_zmod 9 M
    have had0 : (M 0 0 : ZMod 9) * (M 1 1 : ZMod 9) = 0 := by
      obtain ⟨q₁, hq₁⟩ := ha3
      obtain ⟨q₂, hq₂⟩ := hd3
      have h0 : ((M 0 0 * M 1 1 : ℤ) : ZMod 9) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ⟨q₁ * q₂, by rw [hq₁, hq₂]; ring⟩
      simpa using h0
    rw [had0, zero_sub, neg_eq_iff_eq_neg] at hdet
    have hbc := zmod9_mul_eq_neg_one_cases _ _ hdet
    have ha9 : (3 : ZMod 9) * (M 0 0 : ZMod 9) = 0 := by
      obtain ⟨q, hq⟩ := ha3
      have h0 : ((3 * M 0 0 : ℤ) : ZMod 9) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ⟨q, by rw [hq]; ring⟩
      simpa using h0
    have hacases := zmod9_three_mul_eq_zero _ ha9
    have hd_eq : (M 1 1 : ZMod 9) = -(M 0 0 : ZMod 9) := by rw [heq, neg_neg]
    refine ⟨mod9KerSFind (M 0 0) (M 1 0), ?_⟩
    have hmatch : ∀ a b c : ZMod 9,
        ((b = -1 ∧ c = 1) ∨ (b = -4 ∧ c = -2) ∨ (b = 2 ∧ c = 4) ∨
          (b = 1 ∧ c = -1) ∨ (b = 4 ∧ c = 2) ∨ (b = -2 ∧ c = -4)) →
        (a = 0 ∨ a = 3 ∨ a = -3) →
        (let r := mod9KerSRep (mod9KerSFind a c)
        (a = r 0 0 ∧ b = r 0 1 ∧ c = r 1 0 ∧ -a = r 1 1) ∨
          (a = -(r 0 0) ∧ b = -(r 0 1) ∧ c = -(r 1 0) ∧ -a = -(r 1 1))) := by
      rintro a b c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          (rfl | rfl | rfl) <;> decide
    rcases hmatch (M 0 0) (M 0 1) (M 1 0) hbc hacases with h | h
    · left
      exact lambdaHom_eq_of_entries h.1 h.2.1 h.2.2.1 (hd_eq.trans h.2.2.2)
    · right
      exact lambdaHom_eq_of_entries (by simpa using h.1) (by simpa using h.2.1)
        (by simpa using h.2.2.1) (by simpa [hd_eq] using h.2.2.2)
  · rintro ⟨i, h | h⟩
    · have h00 := congrArg (fun X : SL(2, ZMod 9) ↦ X 0 0) h
      have h11 := congrArg (fun X : SL(2, ZMod 9) ↦ X 1 1) h
      simp only [coe_lambdaHom] at h00 h11
      rw [h00, h11, mod9KerSRep_diag_eq_neg i]
    · have h00 := congrArg (fun X : SL(2, ZMod 9) ↦ X 0 0) h
      have h11 := congrArg (fun X : SL(2, ZMod 9) ↦ X 1 1) h
      simp only [coe_lambdaHom, coe_neg, Matrix.neg_apply] at h00 h11
      rw [h00, h11, mod9KerSRep_diag_eq_neg i, neg_neg]

/-- Modulo-`9` characterization of `3 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`, `3 ∣ M 1 0`,
and `Odd (M 1 0)`. -/
theorem dvd_three_fExponent_of_dvd_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    ((3 : ℤ) ∣ fExponent M ↔ ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3)) ∧
      (((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3) ↔
        ∃ i : Fin 9, lambdaHom 9 M = mod9KerIRep i ∨ lambdaHom 9 M = -(mod9KerIRep i)) :=
  ⟨dvd_three_fExponent_iff_of_dvd_odd hM hdvd hc, mod9_pmI_iff_of_dvd hM hdvd⟩

/-- Modulo-`9` characterization of `3 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`, `3 ∣ M 1 0`,
and `Even (M 1 0)`. -/
theorem dvd_three_fExponent_of_dvd_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    ((3 : ℤ) ∣ fExponent M ↔ ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3)) ∧
      (((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3) ↔
        ∃ i : Fin 9, lambdaHom 9 M = mod9KerIRep i ∨ lambdaHom 9 M = -(mod9KerIRep i)) :=
  ⟨dvd_three_fExponent_iff_of_dvd_even hM hdvd hc, mod9_pmI_iff_of_dvd hM hdvd⟩

/-- Modulo-`9` characterization of `3 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`,
`¬(3 ∣ M 1 0)`, and `Odd (M 1 0)`. -/
theorem dvd_three_fExponent_of_not_dvd_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    ((3 : ℤ) ∣ fExponent M ↔ ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3)) ∧
      (((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3) ↔
        ∃ i : Fin 9, lambdaHom 9 M = mod9KerSRep i ∨ lambdaHom 9 M = -(mod9KerSRep i)) :=
  ⟨dvd_three_fExponent_iff_of_not_dvd_odd hM hndvd hc, mod9_pmS_iff_of_not_dvd hM hndvd⟩

/-- Modulo-`9` characterization of `3 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`,
`¬(3 ∣ M 1 0)`, and `Even (M 1 0)`. -/
theorem dvd_three_fExponent_of_not_dvd_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    ((3 : ℤ) ∣ fExponent M ↔ ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3)) ∧
      (((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3) ↔
        ∃ i : Fin 9, lambdaHom 9 M = mod9KerSRep i ∨ lambdaHom 9 M = -(mod9KerSRep i)) :=
  ⟨dvd_three_fExponent_iff_of_not_dvd_even hM hndvd hc, mod9_pmS_iff_of_not_dvd hM hndvd⟩

private lemma gcd_twelve_pm_four {k : ℤ} (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    Int.gcd k 12 = 4 := by
  rcases hk with hk | hk <;> exact (gcd_twelve_of_modEq hk).trans (by decide)

private lemma dvd_three_of_zmod9_three_mul_eq_zero {x : ℤ} (h : (3 : ZMod 9) * (x : ZMod 9) = 0) :
    (3 : ℤ) ∣ x := by
  have h0 : ((3 * x : ℤ) : ZMod 9) = 0 := by simpa using h
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h0
  exact ⟨t, by omega⟩

private lemma not_dvd_three_of_both_dvd (M : SL(2, ℤ)) (ha : (3 : ℤ) ∣ M 0 0) :
    ¬(3 : ℤ) ∣ M 1 0 := by
  intro hc3
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe; rwa [Matrix.det_fin_two] at hm
  obtain ⟨q₁, hq₁⟩ := ha
  obtain ⟨q₂, hq₂⟩ := hc3
  have h31 : (3 : ℤ) ∣ 1 := ⟨q₁ * M 1 1 - M 0 1 * q₂, by
    linear_combination -hdet + M 1 1 * hq₁ - M 0 1 * hq₂⟩
  omega

private lemma not_dvd_three_of_mod9KerSRep {M : SL(2, ℤ)}
    (h : ∃ i : Fin 9, lambdaHom 9 M = mod9KerSRep i ∨ lambdaHom 9 M = -(mod9KerSRep i)) :
    ¬(3 : ℤ) ∣ M 1 0 := by
  rcases h with ⟨i, hi | hi⟩
  · have h00 := congrArg (fun X : SL(2, ZMod 9) ↦ X 0 0) hi
    simp only [coe_lambdaHom] at h00
    exact not_dvd_three_of_both_dvd M
      (dvd_three_of_zmod9_three_mul_eq_zero (by rw [h00, mod9KerSRep_three_mul_diag i]))
  · have h00 := congrArg (fun X : SL(2, ZMod 9) ↦ X 0 0) hi
    simp only [coe_lambdaHom, coe_neg, Matrix.neg_apply] at h00
    exact not_dvd_three_of_both_dvd M (dvd_three_of_zmod9_three_mul_eq_zero (by
      rw [h00, mul_neg, mod9KerSRep_three_mul_diag i, neg_zero]))

private lemma dvd_three_of_mod9KerIRep {M : SL(2, ℤ)}
    (h : ∃ i : Fin 9, lambdaHom 9 M = mod9KerIRep i ∨ lambdaHom 9 M = -(mod9KerIRep i)) :
    (3 : ℤ) ∣ M 1 0 := by
  rcases h with ⟨i, hi | hi⟩
  · have h10 := congrArg (fun X : SL(2, ZMod 9) ↦ X 1 0) hi
    simp only [coe_lambdaHom] at h10
    exact dvd_three_of_zmod9_three_mul_eq_zero (by rw [h10, mod9KerIRep_three_mul_offdiag i])
  · have h10 := congrArg (fun X : SL(2, ZMod 9) ↦ X 1 0) hi
    simp only [coe_lambdaHom, coe_neg, Matrix.neg_apply] at h10
    exact dvd_three_of_zmod9_three_mul_eq_zero
      (by rw [h10, mul_neg, mod9KerIRep_three_mul_offdiag i, neg_zero])

private lemma dvd_three_fExponent_iff {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ((3 : ℤ) ∣ fExponent M) ↔
      if (3 : ℤ) ∣ M 1 0 then ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3)
      else ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3) := by
  by_cases hc : (3 : ℤ) ∣ M 1 0
  · rw [ite_eq_left hc]
    rcases Int.even_or_odd (M 1 0) with hev | hodd
    · exact dvd_three_fExponent_iff_of_dvd_even hM hc hev
    · exact dvd_three_fExponent_iff_of_dvd_odd hM hc hodd
  · rw [ite_eq_right hc]
    rcases Int.even_or_odd (M 1 0) with hev | hodd
    · exact dvd_three_fExponent_iff_of_not_dvd_even hM hc hev
    · exact dvd_three_fExponent_iff_of_not_dvd_odd hM hc hodd

/-- Kernel characterization when `k ≡ ±4 [ZMOD 12]` in terms of `b / 3 ≡ c / 3 (mod 3)` or
`a / 3 ≡ -d / 3 (mod 3)`. -/
theorem kerNuFPow_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔
      M ∈ gammaThetaLevel 3 ∧
        (((3 : ℤ) ∣ M 0 1 ∧ (3 : ℤ) ∣ M 1 0 ∧
            ((M 0 1 / 3 : ℤ) : ZMod 3) = ((M 1 0 / 3 : ℤ) : ZMod 3)) ∨
          ((3 : ℤ) ∣ M 0 0 ∧ (3 : ℤ) ∣ M 1 1 ∧
            ((M 0 0 / 3 : ℤ) : ZMod 3) = -((M 1 1 / 3 : ℤ) : ZMod 3))) := by
  rw [mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 4) (m := 3) (by decide) (gcd_twelve_pm_four hk)]
  refine and_congr_right fun hM ↦ ?_
  rw [show ((3 : ℕ) : ℤ) = (3 : ℤ) from rfl, dvd_three_fExponent_iff hM]
  by_cases hc : (3 : ℤ) ∣ M 1 0
  · have hb : (3 : ℤ) ∣ M 0 1 := dvd_three_zero_one_of_dvd_one_zero' hM hc
    have hna : ¬(3 : ℤ) ∣ M 0 0 := fun ha ↦ not_dvd_three_of_both_dvd M ha hc
    rw [ite_eq_left hc]
    exact ⟨fun heq ↦ Or.inl ⟨hb, hc, heq⟩,
      fun h ↦ match h with
        | Or.inl ⟨_, _, heq⟩ => heq
        | Or.inr ⟨ha, _⟩ => absurd ha hna⟩
  · obtain ⟨ha, hd⟩ := dvd_three_diag_of_not_dvd_one_zero' hM hc
    rw [ite_eq_right hc]
    exact ⟨fun heq ↦ Or.inr ⟨ha, hd, heq⟩,
      fun h ↦ match h with
        | Or.inl ⟨_, hc', _⟩ => absurd hc' hc
        | Or.inr ⟨_, _, heq⟩ => heq⟩

/-- Modulo-`9` matrix characterization of `kerNuFPow k` when `k ≡ ±4 [ZMOD 12]`. -/
theorem kerNuFPow_of_mod_twelve_eq_pm_four_lambdaHom {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔
      M ∈ gammaThetaLevel 3 ∧
        ((∃ i : Fin 9, lambdaHom 9 M = mod9KerIRep i ∨ lambdaHom 9 M = -(mod9KerIRep i)) ∨
          (∃ i : Fin 9, lambdaHom 9 M = mod9KerSRep i ∨ lambdaHom 9 M = -(mod9KerSRep i))) := by
  rw [kerNuFPow_of_mod_twelve_eq_pm_four hk]
  refine and_congr_right fun hM ↦ ?_
  by_cases hc : (3 : ℤ) ∣ M 1 0
  · have hb : (3 : ℤ) ∣ M 0 1 := dvd_three_zero_one_of_dvd_one_zero' hM hc
    have hna : ¬(3 : ℤ) ∣ M 0 0 := fun ha ↦ not_dvd_three_of_both_dvd M ha hc
    constructor
    · rintro (⟨_, _, heq⟩ | ⟨ha, _⟩)
      · exact Or.inl ((mod9_pmI_iff_of_dvd hM hc).mp heq)
      · exact absurd ha hna
    · rintro (hI | hS)
      · exact Or.inl ⟨hb, hc, (mod9_pmI_iff_of_dvd hM hc).mpr hI⟩
      · exact absurd hc (not_dvd_three_of_mod9KerSRep hS)
  · obtain ⟨ha, hd⟩ := dvd_three_diag_of_not_dvd_one_zero' hM hc
    constructor
    · rintro (⟨_, hc', _⟩ | ⟨_, _, heq⟩)
      · exact absurd hc' hc
      · exact Or.inr ((mod9_pmS_iff_of_not_dvd hM hc).mp heq)
    · rintro (hI | hS)
      · exact absurd (dvd_three_of_mod9KerIRep hI) hc
      · exact Or.inr ⟨ha, hd, (mod9_pmS_iff_of_not_dvd hM hc).mpr hS⟩

/-- Unique coset representative `ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 3`, `n = 0, 3, 6`)
of `gammaThetaLevel 3` modulo `kerNuFPow k` when `k ≡ ±4 [ZMOD 12]`. -/
theorem existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ∃! j : Fin 3, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹ ∈ kerNuFPow k :=
  existsUnique_kerNuFPow_T_pow_three (d := 4) (m := 3) (by decide) (gcd_twelve_pm_four hk) hM

/-- Coset decomposition of `gammaThetaLevel 3` modulo `kerNuFPow k` using
`ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 3`) when `k ≡ ±4 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    (gammaThetaLevel 3 : Set SL(2, ℤ)) =
      ⋃ j : Fin 3,
        (fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_three_right_coset_decomp_kerNuFPow (d := 4) (m := 3) (by decide)
    (gcd_twelve_pm_four hk)

/-- Pairwise disjointness of the `3` cosets when `k ≡ ±4 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    Pairwise fun i j : Fin 3 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (3 * (i : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow (d := 4) (m := 3) (by decide)
    (gcd_twelve_pm_four hk)

/-- The relative index of `kerNuFPow k` in `gammaThetaLevel 3` is `3` when `k ≡ ±4 [ZMOD 12]`. -/
theorem relIndex_kerNuFPow_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    (kerNuFPow k).relIndex (gammaThetaLevel 3) = 3 :=
  relIndex_kerNuFPow_gammaThetaLevel_three (d := 4) (m := 3) (by decide) (gcd_twelve_pm_four hk)

end ModFourThree

/-! ### 2. Section 3.10: The Case `k ≡ ±2 [ZMOD 12]` -/

section ModTwo

private lemma gcd_twelve_pm_two {k : ℤ} (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    Int.gcd k 12 = 2 := by
  rcases hk with hk | hk <;> exact (gcd_twelve_of_modEq hk).trans (by decide)

/-- Kernel equality `kerNuFPow k = kerNuFPow 6 ⊓ kerNuFPow 4` when `k ≡ ±2 [ZMOD 12]`. -/
theorem kerNuFPow_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    kerNuFPow k = kerNuFPow 6 ⊓ kerNuFPow 4 := by
  ext M
  simp only [Subgroup.mem_inf]
  rw [mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 2) (m := 6) (by decide) (gcd_twelve_pm_two hk),
    mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 6) (m := 2) (by decide) (by decide),
    mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 4) (m := 3) (by decide) (by decide)]
  have hcop23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by ring⟩
  constructor
  · rintro ⟨hM, h6⟩
    exact ⟨⟨hM, dvd_trans (by decide : (2 : ℤ) ∣ 6) h6⟩,
      ⟨hM, dvd_trans (by decide : (3 : ℤ) ∣ 6) h6⟩⟩
  · rintro ⟨⟨hM, h2⟩, ⟨_, h3⟩⟩
    exact ⟨hM, hcop23.mul_dvd h2 h3⟩

/-- Unique coset representative `ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 6`, `n = 0, 3, ..., 15`)
of `gammaThetaLevel 3` modulo `kerNuFPow k` when `k ≡ ±2 [ZMOD 12]`. -/
theorem existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ∃! j : Fin 6, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹ ∈ kerNuFPow k :=
  existsUnique_kerNuFPow_T_pow_three (d := 2) (m := 6) (by decide) (gcd_twelve_pm_two hk) hM

/-- Coset decomposition of `gammaThetaLevel 3` modulo `kerNuFPow k` using
`ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 6`) when `k ≡ ±2 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    (gammaThetaLevel 3 : Set SL(2, ℤ)) =
      ⋃ j : Fin 6,
        (fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_three_right_coset_decomp_kerNuFPow (d := 2) (m := 6) (by decide)
    (gcd_twelve_pm_two hk)

/-- Pairwise disjointness of the `6` cosets when `k ≡ ±2 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    Pairwise fun i j : Fin 6 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (3 * (i : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow (d := 2) (m := 6) (by decide)
    (gcd_twelve_pm_two hk)

/-- The relative index of `kerNuFPow k` in `gammaThetaLevel 3` is `6` when `k ≡ ±2 [ZMOD 12]`. -/
theorem relIndex_kerNuFPow_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    (kerNuFPow k).relIndex (gammaThetaLevel 3) = 6 :=
  relIndex_kerNuFPow_gammaThetaLevel_three (d := 2) (m := 6) (by decide) (gcd_twelve_pm_two hk)

end ModTwo

/-! ### 3. Section 3.11: The Case `k ≡ ±1, ±5 [ZMOD 12]` -/

section ModOneFive

private lemma gcd_twelve_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    Int.gcd k 12 = 1 := by
  rcases hk with hk | hk | hk | hk <;> exact (gcd_twelve_of_modEq hk).trans (by decide)

/-- Kernel equality `kerNuFPow k = kerNuFPow 3 ⊓ kerNuFPow 4` when `k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem kerNuFPow_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    kerNuFPow k = kerNuFPow 3 ⊓ kerNuFPow 4 := by
  ext M
  simp only [Subgroup.mem_inf]
  rw [mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 1) (m := 12) (by decide)
      (gcd_twelve_pm_one_or_pm_five hk),
    mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 3) (m := 4) (by decide) (by decide),
    mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 4) (m := 3) (by decide) (by decide)]
  have hcop43 : IsCoprime (4 : ℤ) (3 : ℤ) := ⟨1, -1, by ring⟩
  constructor
  · rintro ⟨hM, h12⟩
    exact ⟨⟨hM, dvd_trans (by decide : (4 : ℤ) ∣ 12) h12⟩,
      ⟨hM, dvd_trans (by decide : (3 : ℤ) ∣ 12) h12⟩⟩
  · rintro ⟨⟨hM, h4⟩, ⟨_, h3⟩⟩
    exact ⟨hM, hcop43.mul_dvd h4 h3⟩

/-- Unique coset representative `ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 12`,
`n = 0, 3, ..., 33`) of `gammaThetaLevel 3` modulo `kerNuFPow k` when `k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12])
    {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ∃! j : Fin 12, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹ ∈ kerNuFPow k :=
  existsUnique_kerNuFPow_T_pow_three (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk) hM

/-- Coset decomposition of `gammaThetaLevel 3` modulo `kerNuFPow k` using
`ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 12`) when `k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    (gammaThetaLevel 3 : Set SL(2, ℤ)) =
      ⋃ j : Fin 12,
        (fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_three_right_coset_decomp_kerNuFPow (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk)

/-- Pairwise disjointness of the `12` cosets when `k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    Pairwise fun i j : Fin 12 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (3 * (i : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk)

/-- The relative index of `kerNuFPow k` in `gammaThetaLevel 3` is `12` when
`k ≡ ±1, ±5 [ZMOD 12]`. -/
theorem relIndex_kerNuFPow_of_mod_twelve_eq_pm_one_or_pm_five {k : ℤ}
    (hk : k ≡ 1 [ZMOD 12] ∨ k ≡ -1 [ZMOD 12] ∨ k ≡ 5 [ZMOD 12] ∨ k ≡ -5 [ZMOD 12]) :
    (kerNuFPow k).relIndex (gammaThetaLevel 3) = 12 :=
  relIndex_kerNuFPow_gammaThetaLevel_three (d := 1) (m := 12) (by decide)
    (gcd_twelve_pm_one_or_pm_five hk)

end ModOneFive

end Papers.arxiv_2602_22471
