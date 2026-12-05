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

public import Papers.arxiv_2602_22471.Basic
public import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Basic
public import Mathlib.NumberTheory.ModularForms.SlashInvariantForms

import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Transform
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Level-4 Modular Form `G(τ) = η((τ - 1)/4) η((τ + 1)/4)` and Its Multiplier System

This module formalizes Sections 4 and 4.1–4.3 of Kazuhide Matsuda, "Analogue of the theta
group $\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms, together with
canonical Mathlib `SlashInvariantForm` bridges for `etaPairLevel4`.

For `M ∈ gammaThetaLevel 4`, we characterize membership via `lambdaHom 4` into `SL(2, ZMod 4)`,
define the eta-product `etaPairLevel4 τ = η ((τ - 1)/4) * η ((τ + 1)/4)` of weight `1`, construct
the associated lifts `level4Lift₁` and `level4Lift₂`, prove the transformation law
`etaPairLevel4_smul` showing that `nuG` restricts to a multiplicative character
`nuGHom : gammaThetaLevel 4 →* ℂˣ` (`etaPairLevel4_character`), prove the signed Jacobi symbol
identity `jacobiSub_mul_sub_add_of_odd_even` (and its rational integer-exponent form
`jacobiSub_mul_sub_add_of_odd_even_zpow`), establish explicit formulas for `nuG M` in both the
odd-`c` and even-`c` cases (both parity-based and via `lambdaHom 4` coset classes), formalize
`nuG_summary` and `gExponent`, and package `etaPairLevel4 ^ (12 * m)` and `etaPairLevel4 ^ 12` as
`SlashInvariantForm`s on `gammaThetaLevel 4` (with `kerNuGPow` and
`etaPairLevel4ZPowSlashInvariant` developed in `Papers.arxiv_2602_22471.Level4Kernels`).

## Main declarations

- `mat1221`, `mat2n112`, `A4_1221`, `A4_2n112`, `mem_gammaThetaLevel_four_iff_lambdaHom`,
  `even_one_zero_iff_lambdaHom`, `odd_one_zero_iff_lambdaHom`: modulo-4 characterization of
  `gammaThetaLevel 4` and parity split on the `(1, 0)` entry.
- `etaPairLevel4`, `etaPairLevel4_def`, `etaPairLevel4_eq`, `etaPairLevel4_ne_zero`,
  `etaPairLevel4_mdifferentiable`: the modular form `G(τ) = η ((τ - 1)/4) * η ((τ + 1)/4)` on
  `gammaThetaLevel 4`.
- `level4Lift₁`, `level4Lift₂`, `nuG`, `etaPairLevel4_smul`, `norm_nuG`, `nuG_one`, `nuG_mul`,
  `nuGHom`, `etaPairLevel4_character`: weight-1 transformation law and character property of `nuG`.
- `jacobiSub_mul_sub_add_of_odd_even`, `jacobiSub_mul_sub_add_of_odd_even_zpow`: extended Jacobi
  symbol identity `(c / (d - c))_* * (c / (d + c))_* = (-1) ^ ((c - 1) / 2)` for odd `c`,
  even `d`, and `IsCoprime c d`.
- `nuG_of_odd`, `nuG_of_lambdaHom_pm_S_or_pm_A4_2n112`, `nuG_S`, `nuG_of_even`,
  `nuG_of_lambdaHom_pm_one_or_pm_A4_1221`, `nuG_summary`: odd-`c` multiplier formula, even-`c`
  multiplier formula, and combined summary theorem.
- `gExponent`, `nuG_eq_exp_gExponent`, `nuGPow_eq_exp_gExponent`, `etaPairLevel4_zpow_smul`,
  `nuG_pow_twelve`, `etaPairLevel4_zpow_slash_of_nuG_eq_one`,
  `etaPairLevel4PowTwelveMulSlashInvariant`, `etaPairLevel4PowTwelveSlashInvariant`,
  `etaPairLevel4PowTwelveSlashInvariant_ne_zero`: integer exponent function `g(M)`, power
  transformation laws, and Mathlib `SlashInvariantForm` bridges.

## Source correspondence

- Section 4 (`prop:character-level4`): `mem_gammaThetaLevel_four_iff_lambdaHom`,
  `etaPairLevel4`, `etaPairLevel4_eq`, `level4Lift₁`, `level4Lift₂`, `nuG`, `etaPairLevel4_smul`,
  `nuG_mul`, `nuGHom`, `etaPairLevel4_character`.
- Section 4.1 (`lem:(c/d)^*`, `thm:M:c-odd-level4`): `jacobiSub_mul_sub_add_of_odd_even`,
  `jacobiSub_mul_sub_add_of_odd_even_zpow`, `nuG_of_odd`, `nuG_of_lambdaHom_pm_S_or_pm_A4_2n112`,
  `nuG_S`.
- Section 4.2 (`thm:M:c-even-level4`): `nuG_of_even`, `nuG_of_lambdaHom_pm_one_or_pm_A4_1221`.
- Section 4.3 (`summary-level4`, definition of `g(M)`): `nuG_summary`, `gExponent`,
  `nuG_eq_exp_gExponent`, `nuGPow_eq_exp_gExponent`, `etaPairLevel4_zpow_smul`,
  `etaPairLevel4_zpow_slash_of_nuG_eq_one`, `etaPairLevel4PowTwelveMulSlashInvariant`,
  `etaPairLevel4PowTwelveSlashInvariant`, `etaPairLevel4PowTwelveSlashInvariant_ne_zero`.

## Formalization notes

None.
-/

public section

open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup Complex
open ModularForm (jacobiSub jacobiSub_def etaMultiplier etaMultiplier_def etaMultiplier_one
  norm_etaMultiplier eta_smul_eq_etaMultiplier eta_ne_zero
  differentiableAt_eta_of_mem_upperHalfPlaneSet)
open scoped MatrixGroups ModularForm Real Manifold

namespace Papers.arxiv_2602_22471

/-! ### Modulo-4 Characterization of `gammaThetaLevel 4` -/

section ModFour

/-- Explicit lift `[[1, 2], [2, 5]] ∈ SL(2, ℤ)` reducing to `[[1, 2], [2, 1]]` modulo `4`. -/
@[expose]
def mat1221 : SL(2, ℤ) := ⟨!![1, 2; 2, 5], by decide⟩

/-- Definitional formula for `mat1221`. -/
theorem mat1221_def : mat1221 = ⟨!![1, 2; 2, 5], by decide⟩ := rfl

/-- Explicit lift `[[2, -1], [-3, 2]] ∈ SL(2, ℤ)` reducing to `[[2, -1], [1, 2]]` modulo `4`. -/
@[expose]
def mat2n112 : SL(2, ℤ) := ⟨!![2, -1; -3, 2], by decide⟩

/-- Definitional formula for `mat2n112`. -/
theorem mat2n112_def : mat2n112 = ⟨!![2, -1; -3, 2], by decide⟩ := rfl

/-- The modulo-`4` special linear matrix `[[1, 2], [2, 1]] ∈ SL(2, ZMod 4)`. -/
@[expose]
def A4_1221 : SL(2, ZMod 4) := lambdaHom 4 mat1221

/-- Definitional formula for `A4_1221`. -/
theorem A4_1221_def : A4_1221 = lambdaHom 4 mat1221 := rfl

/-- Explicit `SL(2, ZMod 4)` matrix representation of `A4_1221`. -/
theorem A4_1221_eq_mk : A4_1221 = ⟨!![(1 : ZMod 4), 2; 2, 1], by decide⟩ := by
  ext i j
  rw [A4_1221_def, coe_lambdaHom]
  fin_cases i <;> fin_cases j <;> decide

/-- The modulo-`4` special linear matrix `[[2, -1], [1, 2]] ∈ SL(2, ZMod 4)`. -/
@[expose]
def A4_2n112 : SL(2, ZMod 4) := lambdaHom 4 mat2n112

/-- Definitional formula for `A4_2n112`. -/
theorem A4_2n112_def : A4_2n112 = lambdaHom 4 mat2n112 := rfl

/-- Explicit `SL(2, ZMod 4)` matrix representation of `A4_2n112`. -/
theorem A4_2n112_eq_mk : A4_2n112 = ⟨!![(2 : ZMod 4), -1; 1, 2], by decide⟩ := by
  ext i j
  rw [A4_2n112_def, coe_lambdaHom]
  fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem A4_1221_zero_zero : A4_1221 0 0 = 1 := by
  rw [A4_1221_def, coe_lambdaHom]; decide

@[simp]
theorem A4_1221_zero_one : A4_1221 0 1 = 2 := by
  rw [A4_1221_def, coe_lambdaHom]; decide

@[simp]
theorem A4_1221_one_zero : A4_1221 1 0 = 2 := by
  rw [A4_1221_def, coe_lambdaHom]; decide

@[simp]
theorem A4_1221_one_one : A4_1221 1 1 = 1 := by
  rw [A4_1221_def, coe_lambdaHom]; decide

@[simp]
theorem A4_2n112_zero_zero : A4_2n112 0 0 = 2 := by
  rw [A4_2n112_def, coe_lambdaHom]; decide

@[simp]
theorem A4_2n112_zero_one : A4_2n112 0 1 = -1 := by
  rw [A4_2n112_def, coe_lambdaHom]; decide

@[simp]
theorem A4_2n112_one_zero : A4_2n112 1 0 = 1 := by
  rw [A4_2n112_def, coe_lambdaHom]; decide

@[simp]
theorem A4_2n112_one_one : A4_2n112 1 1 = 2 := by
  rw [A4_2n112_def, coe_lambdaHom]; decide

private lemma lambdaHom_four_eq_iff (M : SL(2, ℤ)) (A : SL(2, ZMod 4)) :
    lambdaHom 4 M = A ↔
      (M 0 0 : ZMod 4) = A 0 0 ∧ (M 0 1 : ZMod 4) = A 0 1 ∧
        (M 1 0 : ZMod 4) = A 1 0 ∧ (M 1 1 : ZMod 4) = A 1 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 4) ↦ X _ _) h
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simpa [coe_lambdaHom]

private def isGammaThetaEvenZMod4 (a b c d : ZMod 4) : Bool :=
  (a == 1 && b == 0 && c == 0 && d == 1) ||
  (a == -1 && b == 0 && c == 0 && d == -1) ||
  (a == 1 && b == 2 && c == 2 && d == 1) ||
  (a == -1 && b == -2 && c == -2 && d == -1)

private def isGammaThetaOddZMod4 (a b c d : ZMod 4) : Bool :=
  (a == 0 && b == -1 && c == 1 && d == 0) ||
  (a == 0 && b == 1 && c == -1 && d == 0) ||
  (a == 2 && b == -1 && c == 1 && d == 2) ||
  (a == -2 && b == 1 && c == -1 && d == -2)

private lemma zmod4_gammaTheta_bool (a b c d : ZMod 4) :
    ((a * d - b * c == 1) && (a == d && b == -c)) =
      ((a * d - b * c == 1) &&
        (isGammaThetaEvenZMod4 a b c d || isGammaThetaOddZMod4 a b c d)) := by
  fin_cases a <;> revert b c d <;> decide

private lemma zmod4_even_bool (a b c d : ZMod 4) :
    ((a * d - b * c == 1) && (a == d && b == -c) && (c == 0 || c == 2)) =
      ((a * d - b * c == 1) && (a == d && b == -c) && isGammaThetaEvenZMod4 a b c d) := by
  fin_cases a <;> revert b c d <;> decide

private lemma zmod4_odd_bool (a b c d : ZMod 4) :
    ((a * d - b * c == 1) && (a == d && b == -c) && (c == 1 || c == 3)) =
      ((a * d - b * c == 1) && (a == d && b == -c) && isGammaThetaOddZMod4 a b c d) := by
  fin_cases a <;> revert b c d <;> decide

private lemma zmod4_even_diag_of_odd_bool (a b c d : ZMod 4) :
    !((a * d - b * c == 1) && (a == d && b == -c) && (c == 1 || c == 3)) ||
      (a == 0 || a == 2) = true := by
  fin_cases a <;> revert b c d <;> decide

private lemma sl_det_zmod4 (M : SL(2, ℤ)) :
    (M 0 0 : ZMod 4) * (M 1 1 : ZMod 4) - (M 0 1 : ZMod 4) * (M 1 0 : ZMod 4) = 1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe
    rwa [Matrix.det_fin_two] at hm
  have hc := congrArg (Int.cast : ℤ → ZMod 4) h
  simpa using hc

private lemma even_iff_zmod4 (n : ℤ) :
    Even n ↔ (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 2 := by
  have hmod : (n : ZMod 4) = ((n % 4 : ℤ) : ZMod 4) :=
    ((ZMod.intCast_eq_intCast_iff (n % 4) n 4).mpr (Int.mod_modEq n 4)).symm
  rw [Int.even_iff, hmod]
  have h04 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h04 with h | h | h | h <;> rw [h]
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by omega⟩
  · exact ⟨fun h2 ↦ by omega, fun h2 ↦ absurd h2 (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by omega⟩
  · exact ⟨fun h2 ↦ by omega, fun h2 ↦ absurd h2 (by decide)⟩

private lemma odd_iff_zmod4 (n : ℤ) :
    Odd n ↔ (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
  have hmod : (n : ZMod 4) = ((n % 4 : ℤ) : ZMod 4) :=
    ((ZMod.intCast_eq_intCast_iff (n % 4) n 4).mpr (Int.mod_modEq n 4)).symm
  rw [Int.odd_iff, hmod]
  have h04 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h04 with h | h | h | h <;> rw [h]
  · exact ⟨fun h2 ↦ by omega, fun h2 ↦ absurd h2 (by decide)⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by omega⟩
  · exact ⟨fun h2 ↦ by omega, fun h2 ↦ absurd h2 (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by omega⟩

/-- Modulo-4 classification of elements of `gammaThetaLevel 4` via `lambdaHom 4`. -/
theorem mem_gammaThetaLevel_four_iff_lambdaHom {M : SL(2, ℤ)} :
    M ∈ gammaThetaLevel 4 ↔
      lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1 ∨
        lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221 ∨
        lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
        lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S) ∨
        lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112 := by
  have hdet : ((M 0 0 : ZMod 4) * (M 1 1 : ZMod 4) -
      (M 0 1 : ZMod 4) * (M 1 0 : ZMod 4) == 1) = true := beq_iff_eq.mpr (sl_det_zmod4 M)
  have hbool := congrArg (· = true) (zmod4_gammaTheta_bool (M 0 0) (M 0 1) (M 1 0) (M 1 1))
  simp only [hdet, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    isGammaThetaEvenZMod4, isGammaThetaOddZMod4, or_assoc] at hbool
  rw [mem_gammaThetaLevel_iff]
  simp only [lambdaHom_four_eq_iff, coe_one, Matrix.one_apply, Fin.isValue, coe_neg,
    Matrix.neg_apply, A4_1221_zero_zero, A4_1221_zero_one, A4_1221_one_zero, A4_1221_one_one,
    coe_lambdaHom, ModularGroup.coe_S, A4_2n112_zero_zero, A4_2n112_zero_one, A4_2n112_one_zero,
    A4_2n112_one_one]
  simpa [or_assoc, and_assoc] using hbool

/-- For `M ∈ gammaThetaLevel 4`, `Even (M 1 0)` holds iff `lambdaHom 4 M` lies in
`{±1, ±A4_1221}`. -/
theorem even_one_zero_iff_lambdaHom {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    Even (M 1 0) ↔
      lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1 ∨
        lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221 := by
  rw [mem_gammaThetaLevel_iff] at hM
  have hdet : ((M 0 0 : ZMod 4) * (M 1 1 : ZMod 4) -
      (M 0 1 : ZMod 4) * (M 1 0 : ZMod 4) == 1) = true := beq_iff_eq.mpr (sl_det_zmod4 M)
  have heq1 : ((M 0 0 : ZMod 4) == (M 1 1 : ZMod 4)) = true := beq_iff_eq.mpr hM.1
  have heq2 : ((M 0 1 : ZMod 4) == -(M 1 0 : ZMod 4)) = true := beq_iff_eq.mpr hM.2
  have hbool := congrArg (· = true) (zmod4_even_bool (M 0 0) (M 0 1) (M 1 0) (M 1 1))
  simp only [hdet, heq1, heq2, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    isGammaThetaEvenZMod4, or_assoc] at hbool
  rw [even_iff_zmod4]
  simp only [lambdaHom_four_eq_iff, coe_one, Matrix.one_apply, Fin.isValue, coe_neg,
    Matrix.neg_apply, A4_1221_zero_zero, A4_1221_zero_one, A4_1221_one_zero, A4_1221_one_one]
  simpa [or_assoc, and_assoc] using hbool

/-- For `M ∈ gammaThetaLevel 4`, `Odd (M 1 0)` holds iff `lambdaHom 4 M` lies in
`{±lambdaHom 4 ModularGroup.S, ±A4_2n112}`. -/
theorem odd_one_zero_iff_lambdaHom {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    Odd (M 1 0) ↔
      lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
        lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S) ∨
        lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112 := by
  rw [mem_gammaThetaLevel_iff] at hM
  have hdet : ((M 0 0 : ZMod 4) * (M 1 1 : ZMod 4) -
      (M 0 1 : ZMod 4) * (M 1 0 : ZMod 4) == 1) = true := beq_iff_eq.mpr (sl_det_zmod4 M)
  have heq1 : ((M 0 0 : ZMod 4) == (M 1 1 : ZMod 4)) = true := beq_iff_eq.mpr hM.1
  have heq2 : ((M 0 1 : ZMod 4) == -(M 1 0 : ZMod 4)) = true := beq_iff_eq.mpr hM.2
  have hbool := congrArg (· = true) (zmod4_odd_bool (M 0 0) (M 0 1) (M 1 0) (M 1 1))
  simp only [hdet, heq1, heq2, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    isGammaThetaOddZMod4, or_assoc] at hbool
  rw [odd_iff_zmod4]
  simp only [lambdaHom_four_eq_iff, coe_neg, Matrix.neg_apply, coe_lambdaHom, ModularGroup.coe_S,
    A4_2n112_zero_zero, A4_2n112_zero_one, A4_2n112_one_zero, A4_2n112_one_one]
  simpa [or_assoc, and_assoc] using hbool

end ModFour

/-! ### Level-4 Eta-Product `etaPairLevel4` and Modular Transformation -/

section EtaPair

/-- The level-4 eta product `G(τ) = η((τ - 1)/4) η((τ + 1)/4)` on the upper half-plane. -/
noncomputable def etaPairLevel4 (τ : ℍ) : ℂ :=
  η (shiftDiv (-1) (by norm_num : 0 < 4) τ) * η (shiftDiv 1 (by norm_num : 0 < 4) τ)

/-- Definitional formula for `etaPairLevel4`. -/
theorem etaPairLevel4_def (τ : ℍ) :
    etaPairLevel4 τ =
      η (shiftDiv (-1) (by norm_num : 0 < 4) τ) * η (shiftDiv 1 (by norm_num : 0 < 4) τ) := by
  rfl

/-- Explicit formula `etaPairLevel4 τ = η ((τ - 1)/4) * η ((τ + 1)/4)`. -/
theorem etaPairLevel4_eq (τ : ℍ) :
    etaPairLevel4 τ = η (((τ : ℂ) - 1) / 4) * η (((τ : ℂ) + 1) / 4) := by
  rw [etaPairLevel4_def, coe_shiftDiv, coe_shiftDiv]
  congr 2 <;> · push_cast; ring

/-- `etaPairLevel4 τ` is nonzero at every `τ ∈ ℍ`. -/
theorem etaPairLevel4_ne_zero (τ : ℍ) : etaPairLevel4 τ ≠ 0 := by
  rw [etaPairLevel4_def]
  exact mul_ne_zero (eta_ne_zero (shiftDiv (-1) (by norm_num : 0 < 4) τ).im_pos)
    (eta_ne_zero (shiftDiv 1 (by norm_num : 0 < 4) τ).im_pos)

/-- `etaPairLevel4` is complex-differentiable on the upper half-plane `ℍ`. -/
theorem etaPairLevel4_mdifferentiable : MDiff etaPairLevel4 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hdiff (k : ℤ) : DifferentiableAt ℂ (fun w : ℂ ↦ η ((w + k) / 4)) z := by
    have him : ((z + k) / 4 : ℂ) ∈ upperHalfPlaneSet := by
      change 0 < ((z + k) / 4 : ℂ).im
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.intCast_im, add_zero]
      linarith [show 0 < z.im from hz]
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet him).comp z
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (w + k) / 4) z)
  have heq : Set.EqOn (etaPairLevel4 ∘ UpperHalfPlane.ofComplex)
      (fun w : ℂ ↦ η ((w + (-1 : ℤ)) / 4) * η ((w + (1 : ℤ)) / 4)) {w | 0 < w.im} := by
    intro w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw, etaPairLevel4_def]
  exact ((hdiff (-1)).mul (hdiff 1)).differentiableWithinAt.congr heq (heq hz)

private lemma four_dvd_sub_diag_of_mem {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (4 : ℤ) ∣ M 0 0 - M 1 1 := by
  rw [mem_gammaThetaLevel_iff] at hM
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (M 1 1) (M 0 0) 4).mp hM.1.symm

private lemma four_dvd_add_offDiag_of_mem {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (4 : ℤ) ∣ M 0 1 + M 1 0 := by
  rw [mem_gammaThetaLevel_iff] at hM
  have h0 : ((M 0 1 + M 1 0 : ℤ) : ZMod 4) = 0 := by
    push_cast; rw [hM.2, neg_add_cancel]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0

private lemma four_dvd_sub_offDiag_of_mem_of_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) : (4 : ℤ) ∣ M 0 1 - M 1 0 := by
  obtain ⟨k, hk⟩ := hc
  have h2 : M 0 1 - M 1 0 = (M 0 1 + M 1 0) - 4 * k := by linarith
  rw [h2]
  exact dvd_sub (four_dvd_add_offDiag_of_mem hM) (dvd_mul_right 4 k)

private lemma even_diag_of_mem_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) : Even (M 0 0) ∧ Even (M 1 1) := by
  have hM' := mem_gammaThetaLevel_iff.mp hM
  have hbool := zmod4_even_diag_of_odd_bool (M 0 0) (M 0 1) (M 1 0) (M 1 1)
  have hdet : ((M 0 0 : ZMod 4) * (M 1 1 : ZMod 4) -
      (M 0 1 : ZMod 4) * (M 1 0 : ZMod 4) == 1) = true := beq_iff_eq.mpr (sl_det_zmod4 M)
  have heq1 : ((M 0 0 : ZMod 4) == (M 1 1 : ZMod 4)) = true := beq_iff_eq.mpr hM'.1
  have heq2 : ((M 0 1 : ZMod 4) == -(M 1 0 : ZMod 4)) = true := beq_iff_eq.mpr hM'.2
  have hc_z : ((M 1 0 : ZMod 4) == 1 || (M 1 0 : ZMod 4) == 3) = true := by
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    exact (odd_iff_zmod4 (M 1 0)).mp hc
  rw [hdet, heq1, heq2, hc_z] at hbool
  have h00 : (M 0 0 : ZMod 4) = 0 ∨ (M 0 0 : ZMod 4) = 2 := by
    simpa [Bool.or_eq_true, beq_iff_eq] using hbool
  have ha : Even (M 0 0) := (even_iff_zmod4 (M 0 0)).mpr h00
  obtain ⟨k, hk⟩ := four_dvd_sub_diag_of_mem hM
  obtain ⟨ka, hka⟩ := ha
  exact ⟨⟨ka, hka⟩, ⟨ka - 2 * k, by linarith⟩⟩

private lemma four_dvd_add_diag_of_mem_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) : (4 : ℤ) ∣ M 0 0 + M 1 1 := by
  obtain ⟨ka, hka⟩ := (even_diag_of_mem_of_odd hM hc).1
  have heq : M 0 0 + M 1 1 = 4 * ka - (M 0 0 - M 1 1) := by linarith
  rw [heq]
  exact dvd_sub (dvd_mul_right 4 ka) (four_dvd_sub_diag_of_mem hM)

private lemma even_entries_dvd_four {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    (4 : ℤ) ∣ M 0 1 - M 1 1 + M 0 0 - M 1 0 ∧
      (4 : ℤ) ∣ M 0 1 + M 1 1 - M 0 0 - M 1 0 := by
  have h1 := four_dvd_sub_diag_of_mem hM
  have h2 := four_dvd_sub_offDiag_of_mem_of_even hM hc
  refine ⟨?_, ?_⟩
  · rw [show M 0 1 - M 1 1 + M 0 0 - M 1 0 = (M 0 0 - M 1 1) + (M 0 1 - M 1 0) by ring]
    exact dvd_add h1 h2
  · rw [show M 0 1 + M 1 1 - M 0 0 - M 1 0 = -(M 0 0 - M 1 1) + (M 0 1 - M 1 0) by ring]
    exact dvd_add h1.neg_right h2

private lemma odd_entries_dvd_four {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    (4 : ℤ) ∣ M 0 1 - M 1 1 - M 0 0 + M 1 0 ∧
      (4 : ℤ) ∣ M 0 1 + M 1 1 + M 0 0 + M 1 0 := by
  have h1 := four_dvd_add_diag_of_mem_of_odd hM hc
  have h2 := four_dvd_add_offDiag_of_mem hM
  refine ⟨?_, ?_⟩
  · rw [show M 0 1 - M 1 1 - M 0 0 + M 1 0 = (M 0 1 + M 1 0) - (M 0 0 + M 1 1) by ring]
    exact dvd_sub h2 h1
  · rw [show M 0 1 + M 1 1 + M 0 0 + M 1 0 = (M 0 1 + M 1 0) + (M 0 0 + M 1 1) by ring]
    exact dvd_add h2 h1

private lemma level4Lift₁_det {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (if Even (M 1 0) then
      !![M 0 0 - M 1 0, (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 4; 4 * M 1 0, M 1 1 + M 1 0]
    else
      !![M 0 0 - M 1 0, (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 4; 4 * M 1 0, M 1 1 - M 1 0]).det =
      1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  by_cases hc : Even (M 1 0)
  · rw [ite_eq_left hc, Matrix.det_fin_two_of]
    obtain ⟨q, hq⟩ := (even_entries_dvd_four hM hc).1
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    linear_combination hdet + M 1 0 * hq
  · have hc_odd : Odd (M 1 0) := Int.not_even_iff_odd.mp hc
    rw [ite_eq_right hc, Matrix.det_fin_two_of]
    obtain ⟨q, hq⟩ := (odd_entries_dvd_four hM hc_odd).1
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    linear_combination hdet + M 1 0 * hq

private lemma level4Lift₂_det {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (if Even (M 1 0) then
      !![M 0 0 + M 1 0, (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 4; 4 * M 1 0, M 1 1 - M 1 0]
    else
      !![M 0 0 + M 1 0, (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 4; 4 * M 1 0, M 1 1 + M 1 0]).det =
      1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  by_cases hc : Even (M 1 0)
  · rw [ite_eq_left hc, Matrix.det_fin_two_of]
    obtain ⟨q, hq⟩ := (even_entries_dvd_four hM hc).2
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    linear_combination hdet + M 1 0 * hq
  · have hc_odd : Odd (M 1 0) := Int.not_even_iff_odd.mp hc
    rw [ite_eq_right hc, Matrix.det_fin_two_of]
    obtain ⟨q, hq⟩ := (odd_entries_dvd_four hM hc_odd).2
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    linear_combination hdet + M 1 0 * hq

/-- First `SL(2, ℤ)` lift `M₁` associated with `M ∈ gammaThetaLevel 4`. -/
noncomputable def level4Lift₁ (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 4) : SL(2, ℤ) := by
  classical
  exact ⟨if Even (M 1 0) then
      !![M 0 0 - M 1 0, (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 4; 4 * M 1 0, M 1 1 + M 1 0]
    else
      !![M 0 0 - M 1 0, (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 4; 4 * M 1 0, M 1 1 - M 1 0],
    level4Lift₁_det hM⟩

/-- Second `SL(2, ℤ)` lift `M₂` associated with `M ∈ gammaThetaLevel 4`. -/
noncomputable def level4Lift₂ (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 4) : SL(2, ℤ) := by
  classical
  exact ⟨if Even (M 1 0) then
      !![M 0 0 + M 1 0, (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 4; 4 * M 1 0, M 1 1 - M 1 0]
    else
      !![M 0 0 + M 1 0, (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 4; 4 * M 1 0, M 1 1 + M 1 0],
    level4Lift₂_det hM⟩

/-- Definitional formula for `level4Lift₁`. -/
theorem level4Lift₁_def (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 4) :
    (level4Lift₁ M hM : Matrix (Fin 2) (Fin 2) ℤ) = by
      classical
      exact if Even (M 1 0) then
        !![M 0 0 - M 1 0, (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 4; 4 * M 1 0, M 1 1 + M 1 0]
      else
        !![M 0 0 - M 1 0, (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 4; 4 * M 1 0, M 1 1 - M 1 0] := by
  rfl

/-- Definitional formula for `level4Lift₂`. -/
theorem level4Lift₂_def (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 4) :
    (level4Lift₂ M hM : Matrix (Fin 2) (Fin 2) ℤ) = by
      classical
      exact if Even (M 1 0) then
        !![M 0 0 + M 1 0, (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 4; 4 * M 1 0, M 1 1 - M 1 0]
      else
        !![M 0 0 + M 1 0, (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 4; 4 * M 1 0, M 1 1 + M 1 0] := by
  rfl

private lemma level4Lift₁_of_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    level4Lift₁ M hM 0 0 = M 0 0 - M 1 0 ∧
      level4Lift₁ M hM 0 1 = (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 4 ∧
      level4Lift₁ M hM 1 0 = 4 * M 1 0 ∧
      level4Lift₁ M hM 1 1 = M 1 1 + M 1 0 := by
  classical
  have h := level4Lift₁_def M hM
  rw [ite_eq_left hc] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h]

private lemma level4Lift₂_of_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    level4Lift₂ M hM 0 0 = M 0 0 + M 1 0 ∧
      level4Lift₂ M hM 0 1 = (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 4 ∧
      level4Lift₂ M hM 1 0 = 4 * M 1 0 ∧
      level4Lift₂ M hM 1 1 = M 1 1 - M 1 0 := by
  classical
  have h := level4Lift₂_def M hM
  rw [ite_eq_left hc] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h]

private lemma level4Lift₁_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    level4Lift₁ M hM 0 0 = M 0 0 - M 1 0 ∧
      level4Lift₁ M hM 0 1 = (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 4 ∧
      level4Lift₁ M hM 1 0 = 4 * M 1 0 ∧
      level4Lift₁ M hM 1 1 = M 1 1 - M 1 0 := by
  classical
  have h := level4Lift₁_def M hM
  rw [ite_eq_right (Int.not_even_iff_odd.mpr hc)] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h]

private lemma level4Lift₂_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    level4Lift₂ M hM 0 0 = M 0 0 + M 1 0 ∧
      level4Lift₂ M hM 0 1 = (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 4 ∧
      level4Lift₂ M hM 1 0 = 4 * M 1 0 ∧
      level4Lift₂ M hM 1 1 = M 1 1 + M 1 0 := by
  classical
  have h := level4Lift₂_def M hM
  rw [ite_eq_right (Int.not_even_iff_odd.mpr hc)] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h]

/-- The level-4 multiplier `ν_G(M)` of `etaPairLevel4` for `M ∈ gammaThetaLevel 4`, extended by `1`
outside `gammaThetaLevel 4`. -/
noncomputable def nuG (M : SL(2, ℤ)) : ℂ := by
  classical
  exact if h : M ∈ gammaThetaLevel 4 then
    etaMultiplier (level4Lift₁ M h) * etaMultiplier (level4Lift₂ M h)
  else 1

/-- Definitional formula for `nuG` on `M ∈ gammaThetaLevel 4`. -/
theorem nuG_def_of_mem {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    nuG M = etaMultiplier (level4Lift₁ M hM) * etaMultiplier (level4Lift₂ M hM) := by
  classical
  change (if h : M ∈ gammaThetaLevel 4 then _ else 1) = _
  rw [dite_eq_left hM]

/-- Value of `nuG` outside `gammaThetaLevel 4`. -/
theorem nuG_of_notMem {M : SL(2, ℤ)} (hM : M ∉ gammaThetaLevel 4) : nuG M = 1 := by
  classical
  change (if h : M ∈ gammaThetaLevel 4 then _ else 1) = _
  rw [dite_eq_right hM]

private lemma csqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    rw [Nat.cast_ofNat, show (2 : ℂ) * (Complex.log z * 2⁻¹) = Complex.log z by ring,
      Complex.exp_log hz]

private lemma shiftDiv_smul_aux (M L : SL(2, ℤ)) (k₁ k₂ : ℤ) (τ : ℍ)
    (hL00 : L 0 0 = M 0 0 + k₁ * M 1 0)
    (hL01 : 4 * L 0 1 = M 0 1 + k₁ * M 1 1 - k₂ * (M 0 0 + k₁ * M 1 0))
    (hL10 : L 1 0 = 4 * M 1 0)
    (hL11 : L 1 1 = M 1 1 - k₂ * M 1 0) :
    shiftDiv k₁ (by norm_num : 0 < 4) (M • τ) = L • shiftDiv k₂ (by norm_num : 0 < 4) τ ∧
      UpperHalfPlane.denom L (shiftDiv k₂ (by norm_num : 0 < 4) τ) =
        UpperHalfPlane.denom M τ := by
  have hden0 : (M 1 0 : ℂ) * τ + M 1 1 ≠ 0 := by
    simpa [ModularGroup.denom_apply] using UpperHalfPlane.denom_ne_zero M τ
  have hden :
      UpperHalfPlane.denom L (shiftDiv k₂ (by norm_num : 0 < 4) τ) =
        UpperHalfPlane.denom M τ := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hL10, hL11, coe_shiftDiv]
    push_cast
    ring
  refine ⟨?_, hden⟩
  ext
  rw [coe_shiftDiv, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_shiftDiv]
  have hcast (n : ℤ) : ((algebraMap ℤ ℝ n : ℝ) : ℂ) = (n : ℂ) := by simp
  have h4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  simp only [hcast, h4, hL00, hL10, hL11]
  have h01C : (4 : ℂ) * (L 0 1 : ℂ) =
      (M 0 1 : ℂ) + (k₁ : ℂ) * M 1 1 - (k₂ : ℂ) * ((M 0 0 : ℂ) + (k₁ : ℂ) * M 1 0) := by
    exact_mod_cast hL01
  have h4den :
      ((4 * M 1 0 : ℤ) : ℂ) * (((τ : ℂ) + k₂) / 4) + ((M 1 1 - k₂ * M 1 0 : ℤ) : ℂ) =
        (M 1 0 : ℂ) * τ + M 1 1 := by
    push_cast; ring
  have hnum :
      ((M 0 0 + k₁ * M 1 0 : ℤ) : ℂ) * (((τ : ℂ) + k₂) / 4) + (L 0 1 : ℂ) =
        (((M 0 0 : ℂ) * τ + M 0 1) + (k₁ : ℂ) * ((M 1 0 : ℂ) * τ + M 1 1)) / 4 := by
    push_cast
    linear_combination h01C / 4
  have hden0' : (τ : ℂ) * M 1 0 + M 1 1 ≠ 0 := by
    rw [mul_comm]; exact hden0
  rw [h4den, hnum]
  field_simp [hden0, hden0']

private lemma shiftDiv_smul_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) (τ : ℍ) :
    shiftDiv (-1) (by norm_num : 0 < 4) (M • τ) =
        level4Lift₁ M hM • shiftDiv (-1) (by norm_num : 0 < 4) τ ∧
      shiftDiv 1 (by norm_num : 0 < 4) (M • τ) =
        level4Lift₂ M hM • shiftDiv 1 (by norm_num : 0 < 4) τ ∧
      UpperHalfPlane.denom (level4Lift₁ M hM) (shiftDiv (-1) (by norm_num : 0 < 4) τ) =
        UpperHalfPlane.denom M τ ∧
      UpperHalfPlane.denom (level4Lift₂ M hM) (shiftDiv 1 (by norm_num : 0 < 4) τ) =
        UpperHalfPlane.denom M τ := by
  obtain ⟨h100, h101, h110, h111⟩ := level4Lift₁_of_even hM hc
  obtain ⟨h200, h201, h210, h211⟩ := level4Lift₂_of_even hM hc
  obtain ⟨q₁, hq₁⟩ := (even_entries_dvd_four hM hc).1
  obtain ⟨q₂, hq₂⟩ := (even_entries_dvd_four hM hc).2
  have s1 := shiftDiv_smul_aux M (level4Lift₁ M hM) (-1) (-1) τ
    (by linarith) (by rw [h101, hq₁, Int.mul_ediv_cancel_left _ (by norm_num)]; linarith)
    h110 (by linarith)
  have s2 := shiftDiv_smul_aux M (level4Lift₂ M hM) 1 1 τ
    (by linarith) (by rw [h201, hq₂, Int.mul_ediv_cancel_left _ (by norm_num)]; linarith)
    h210 (by linarith)
  exact ⟨s1.1, s2.1, s1.2, s2.2⟩

private lemma shiftDiv_smul_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) (τ : ℍ) :
    shiftDiv (-1) (by norm_num : 0 < 4) (M • τ) =
        level4Lift₁ M hM • shiftDiv 1 (by norm_num : 0 < 4) τ ∧
      shiftDiv 1 (by norm_num : 0 < 4) (M • τ) =
        level4Lift₂ M hM • shiftDiv (-1) (by norm_num : 0 < 4) τ ∧
      UpperHalfPlane.denom (level4Lift₁ M hM) (shiftDiv 1 (by norm_num : 0 < 4) τ) =
        UpperHalfPlane.denom M τ ∧
      UpperHalfPlane.denom (level4Lift₂ M hM) (shiftDiv (-1) (by norm_num : 0 < 4) τ) =
        UpperHalfPlane.denom M τ := by
  obtain ⟨h100, h101, h110, h111⟩ := level4Lift₁_of_odd hM hc
  obtain ⟨h200, h201, h210, h211⟩ := level4Lift₂_of_odd hM hc
  obtain ⟨q₁, hq₁⟩ := (odd_entries_dvd_four hM hc).1
  obtain ⟨q₂, hq₂⟩ := (odd_entries_dvd_four hM hc).2
  have s1 := shiftDiv_smul_aux M (level4Lift₁ M hM) (-1) 1 τ
    (by linarith) (by rw [h101, hq₁, Int.mul_ediv_cancel_left _ (by norm_num)]; linarith)
    h110 (by linarith)
  have s2 := shiftDiv_smul_aux M (level4Lift₂ M hM) 1 (-1) τ
    (by linarith) (by rw [h201, hq₂, Int.mul_ediv_cancel_left _ (by norm_num)]; linarith)
    h210 (by linarith)
  exact ⟨s1.1, s2.1, s1.2, s2.2⟩

/-- Weight-1 modular transformation law for `etaPairLevel4` under `M ∈ gammaThetaLevel 4`
(`prop:character-level4`). -/
theorem etaPairLevel4_smul {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) (τ : ℍ) :
    etaPairLevel4 (M • τ) = nuG M * UpperHalfPlane.denom M τ * etaPairLevel4 τ := by
  rw [etaPairLevel4_def, etaPairLevel4_def, nuG_def_of_mem hM]
  have hsq : Complex.sqrt (UpperHalfPlane.denom M τ) *
      Complex.sqrt (UpperHalfPlane.denom M τ) = UpperHalfPlane.denom M τ := by
    rw [← pow_two]; exact csqrt_sq _
  by_cases hc : Even (M 1 0)
  · obtain ⟨hs1, hs2, hd1, hd2⟩ := shiftDiv_smul_even hM hc τ
    rw [hs1, hs2, eta_smul_eq_etaMultiplier, eta_smul_eq_etaMultiplier, hd1, hd2]
    calc (etaMultiplier (level4Lift₁ M hM) * Complex.sqrt (UpperHalfPlane.denom M τ) *
            η (shiftDiv (-1) (by norm_num : 0 < 4) τ)) *
          (etaMultiplier (level4Lift₂ M hM) * Complex.sqrt (UpperHalfPlane.denom M τ) *
            η (shiftDiv 1 (by norm_num : 0 < 4) τ))
      _ = (etaMultiplier (level4Lift₁ M hM) * etaMultiplier (level4Lift₂ M hM)) *
            (Complex.sqrt (UpperHalfPlane.denom M τ) *
              Complex.sqrt (UpperHalfPlane.denom M τ)) *
            (η (shiftDiv (-1) (by norm_num : 0 < 4) τ) *
              η (shiftDiv 1 (by norm_num : 0 < 4) τ)) := by ring
      _ = _ := by rw [hsq]
  · have hc_odd : Odd (M 1 0) := Int.not_even_iff_odd.mp hc
    obtain ⟨hs1, hs2, hd1, hd2⟩ := shiftDiv_smul_odd hM hc_odd τ
    rw [hs1, hs2, eta_smul_eq_etaMultiplier, eta_smul_eq_etaMultiplier, hd1, hd2]
    calc (etaMultiplier (level4Lift₁ M hM) * Complex.sqrt (UpperHalfPlane.denom M τ) *
            η (shiftDiv 1 (by norm_num : 0 < 4) τ)) *
          (etaMultiplier (level4Lift₂ M hM) * Complex.sqrt (UpperHalfPlane.denom M τ) *
            η (shiftDiv (-1) (by norm_num : 0 < 4) τ))
      _ = (etaMultiplier (level4Lift₁ M hM) * etaMultiplier (level4Lift₂ M hM)) *
            (Complex.sqrt (UpperHalfPlane.denom M τ) *
              Complex.sqrt (UpperHalfPlane.denom M τ)) *
            (η (shiftDiv (-1) (by norm_num : 0 < 4) τ) *
              η (shiftDiv 1 (by norm_num : 0 < 4) τ)) := by ring
      _ = _ := by rw [hsq]

/-- Every `nuG M` has unit modulus. -/
@[simp]
theorem norm_nuG (M : SL(2, ℤ)) : ‖nuG M‖ = 1 := by
  by_cases hM : M ∈ gammaThetaLevel 4
  · rw [nuG_def_of_mem hM, norm_mul, norm_etaMultiplier, norm_etaMultiplier, mul_one]
  · rw [nuG_of_notMem hM, norm_one]

private lemma nuG_ne_zero (M : SL(2, ℤ)) : nuG M ≠ 0 := by
  intro h0
  have hnorm := norm_nuG M
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- `nuG` evaluates to `1` at the identity matrix. -/
@[simp]
theorem nuG_one : nuG 1 = 1 := by
  have h1 : (1 : SL(2, ℤ)) ∈ gammaThetaLevel 4 := (gammaThetaLevel 4).one_mem
  have h00 : (1 : SL(2, ℤ)) 0 0 = 1 := rfl
  have h01 : (1 : SL(2, ℤ)) 0 1 = 0 := rfl
  have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
  have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
  have hev : Even ((1 : SL(2, ℤ)) 1 0) := by rw [h10]; decide
  obtain ⟨h100, h101, h110, h111⟩ := level4Lift₁_of_even h1 hev
  obtain ⟨h200, h201, h210, h211⟩ := level4Lift₂_of_even h1 hev
  have hl1 : level4Lift₁ 1 h1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h100, h101, h110, h111, h00, h01, h10, h11]
  have hl2 : level4Lift₂ 1 h1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h200, h201, h210, h211, h00, h01, h10, h11]
  rw [nuG_def_of_mem h1, hl1, hl2, etaMultiplier_one, mul_one]

private lemma denom_SL_mul (A B : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (A * B : SL(2, ℤ)) τ =
      UpperHalfPlane.denom A ((B • τ : ℍ) : ℂ) * UpperHalfPlane.denom B τ := by
  have hdenB : (B 1 0 : ℂ) * τ + B 1 1 ≠ 0 := by
    simpa [ModularGroup.denom_apply] using UpperHalfPlane.denom_ne_zero B τ
  have hcast (n : ℤ) : ((algebraMap ℤ ℝ n : ℝ) : ℂ) = (n : ℂ) := by simp
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, ModularGroup.denom_apply,
    coe_specialLinearGroup_apply]
  simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hcast]
  field_simp [hdenB]
  ring

/-- Multiplicativity of `nuG` on `gammaThetaLevel 4` (`prop:character-level4`). -/
theorem nuG_mul {A B : SL(2, ℤ)} (hA : A ∈ gammaThetaLevel 4)
    (hB : B ∈ gammaThetaLevel 4) : nuG (A * B) = nuG A * nuG B := by
  let τ : ℍ := ⟨Complex.I, by norm_num⟩
  have hAB : A * B ∈ gammaThetaLevel 4 := (gammaThetaLevel 4).mul_mem hA hB
  have h1 := etaPairLevel4_smul hAB τ
  have h2 := etaPairLevel4_smul hA (B • τ)
  have h3 := etaPairLevel4_smul hB τ
  rw [mul_smul, h2, h3, denom_SL_mul] at h1
  have hdenA : UpperHalfPlane.denom A ((B • τ : ℍ) : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero A (B • τ)
  have hdenB : UpperHalfPlane.denom B τ ≠ 0 := UpperHalfPlane.denom_ne_zero B τ
  have hG : etaPairLevel4 τ ≠ 0 := etaPairLevel4_ne_zero τ
  have hne :
      UpperHalfPlane.denom A ((B • τ : ℍ) : ℂ) * UpperHalfPlane.denom B τ *
        etaPairLevel4 τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdenA hdenB) hG
  exact mul_right_cancel₀ hne (by linear_combination -h1)

/-- `nuG` as a multiplicative character `gammaThetaLevel 4 →* ℂˣ` (`prop:character-level4`). -/
noncomputable def nuGHom : gammaThetaLevel 4 →* ℂˣ where
  toFun M := Units.mk0 (nuG M.1) (nuG_ne_zero M.1)
  map_one' := by ext; simp [nuG_one]
  map_mul' A B := by ext; simp [nuG_mul A.2 B.2]

/-- Definitional formula for `nuGHom`. -/
@[simp]
theorem coe_nuGHom_apply (M : gammaThetaLevel 4) : (nuGHom M : ℂ) = nuG M.1 := by
  simp [nuGHom]

/-- Full statement of `prop:character-level4`: `etaPairLevel4` equals
`η((τ - 1)/4) η((τ + 1)/4)` on `ℍ` and transforms under `gammaThetaLevel 4` with the unitary
multiplicative character `nuG` (`nuGHom`). -/
theorem etaPairLevel4_character :
    (∀ τ : ℍ, etaPairLevel4 τ = η (((τ : ℂ) - 1) / 4) * η (((τ : ℂ) + 1) / 4)) ∧
      (∀ {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) (τ : ℍ),
        etaPairLevel4 (M • τ) =
          (nuGHom ⟨M, hM⟩ : ℂ) * UpperHalfPlane.denom M τ * etaPairLevel4 τ ∧
        etaPairLevel4 (M • τ) = nuG M * UpperHalfPlane.denom M τ * etaPairLevel4 τ) ∧
      (∀ M : SL(2, ℤ), ‖nuG M‖ = 1) ∧
      nuG 1 = 1 ∧
      ∀ {A B : SL(2, ℤ)}, A ∈ gammaThetaLevel 4 → B ∈ gammaThetaLevel 4 →
        nuG (A * B) = nuG A * nuG B :=
  ⟨etaPairLevel4_eq, fun hM τ ↦
    ⟨by rw [coe_nuGHom_apply]; exact etaPairLevel4_smul hM τ, etaPairLevel4_smul hM τ⟩,
    norm_nuG, nuG_one, fun hA hB ↦ nuG_mul hA hB⟩

end EtaPair

/-! ### Extended Jacobi Symbol Lemma and Odd-`c` Multiplier Formula -/

section OddCase

private lemma isOdd_sub_of_odd_even {c d : ℤ} (hc : Odd c) (hd : Even d) : Odd (d - c) := by
  obtain ⟨kc, rfl⟩ := hc
  obtain ⟨kd, rfl⟩ := hd
  exact ⟨kd - kc - 1, by ring⟩

private lemma isOdd_add_of_odd_even {c d : ℤ} (hc : Odd c) (hd : Even d) : Odd (d + c) := by
  obtain ⟨kc, rfl⟩ := hc
  obtain ⟨kd, rfl⟩ := hd
  exact ⟨kd + kc, by ring⟩

private lemma jacobiSub_sign_prod_of_odd_even {c d : ℤ} (hc : Odd c) (hd : Even d) :
    (if c < 0 ∧ d - c < 0 then (-1 : ℤ) else 1) *
        (if c < 0 ∧ d + c < 0 then (-1 : ℤ) else 1) =
      if c < 0 ∧ d.natAbs < c.natAbs then -1 else 1 := by
  by_cases hcn : c < 0
  · by_cases hdc : d.natAbs < c.natAbs
    · simp [hcn, hdc, show d + c < 0 by omega, show ¬(d - c < 0) by omega]
    · have hne : d.natAbs ≠ c.natAbs := by
        intro heq
        have hd_even : Even d.natAbs := Int.natAbs_even.mpr hd
        rw [heq] at hd_even
        exact (Nat.not_even_iff_odd.mpr (Int.natAbs_odd.mpr hc)) hd_even
      have hgt : c.natAbs < d.natAbs := by omega
      rcases (by omega : d - c < 0 ∧ d + c < 0 ∨ 0 < d - c ∧ 0 < d + c) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [hcn, hdc, h1, h2]
      · simp [hcn, hdc, show ¬(d - c < 0) by omega, show ¬(d + c < 0) by omega]
  · simp [hcn]

private lemma chi4_int_eq_neg_one_pow {c : ℤ} (hc : Odd c) :
    (ZMod.χ₄ c : ℤ) = (-1 : ℤ) ^ ((c - 1) / 2).natAbs := by
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by obtain ⟨k, hk⟩ := hc; omega
  have hc2 : c % 2 ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  rw [ZMod.χ₄_int_eq_if_mod_four, ite_eq_right hc2]
  rcases hc4 with h1 | h3
  · rw [ite_eq_left h1]
    exact (Int.natAbs_even.mpr (Int.even_iff.mpr (by omega))).neg_one_pow.symm
  · rw [ite_eq_right (by omega : c % 4 ≠ 1)]
    exact (Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))).neg_one_pow.symm

private lemma chi4_int_eq_sign_mul_natAbs {c : ℤ} (hc : Odd c) :
    (ZMod.χ₄ c : ℤ) = (if c < 0 then -1 else 1) * (ZMod.χ₄ c.natAbs : ℤ) := by
  have hc_ne : c ≠ 0 := by intro h0; rw [h0] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  rcases lt_or_gt_of_ne hc_ne with hneg | hpos
  · rw [ite_eq_left hneg, neg_one_mul]
    have habs : (c.natAbs : ℤ) = -c := by omega
    have hcast : (ZMod.χ₄ c.natAbs : ℤ) = ZMod.χ₄ ((-c : ℤ) : ZMod 4) := by
      rw [← Int.cast_natCast (R := ZMod 4) c.natAbs, habs]
    rw [hcast, Int.cast_neg, ZMod.χ₄_neg, neg_neg]
  · rw [ite_eq_right (by omega : ¬c < 0), one_mul]
    have habs : (c.natAbs : ℤ) = c := by omega
    rw [← Int.cast_natCast (R := ZMod 4) c.natAbs, habs]

/-- Extended Jacobi symbol identity: for odd `c`, even `d`, and `IsCoprime c d`,
`jacobiSub c (d - c) * jacobiSub c (d + c) = (-1 : ℤ) ^ ((c - 1) / 2).natAbs`. -/
theorem jacobiSub_mul_sub_add_of_odd_even {c d : ℤ} (hc : Odd c) (hd : Even d)
    (hcop : IsCoprime c d) :
    jacobiSub c (d - c) * jacobiSub c (d + c) = (-1 : ℤ) ^ ((c - 1) / 2).natAbs := by
  have hc_ne : c ≠ 0 := by intro h0; rw [h0] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  have hd_sub_odd : Odd (d - c) := isOdd_sub_of_odd_even hc hd
  have hd_add_odd : Odd (d + c) := isOdd_add_of_odd_even hc hd
  have hsub_ne : (d - c).natAbs ≠ 0 := by
    intro h0; exact (by decide : ¬Odd (0 : ℕ)) (h0 ▸ Int.natAbs_odd.mpr hd_sub_odd)
  have hadd_ne : (d + c).natAbs ≠ 0 := by
    intro h0; exact (by decide : ¬Odd (0 : ℕ)) (h0 ▸ Int.natAbs_odd.mpr hd_add_odd)
  have hm_eq : (d - c).natAbs * (d + c).natAbs = (d ^ 2 - c ^ 2).natAbs := by
    rw [← Int.natAbs_mul, show (d - c) * (d + c) = d ^ 2 - c ^ 2 by ring]
  have hm_odd : Odd (d ^ 2 - c ^ 2).natAbs := by
    rw [← hm_eq]; exact (Int.natAbs_odd.mpr hd_sub_odd).mul (Int.natAbs_odd.mpr hd_add_odd)
  have hc_nat_odd : Odd c.natAbs := Int.natAbs_odd.mpr hc
  have hsq_c : (4 : ℤ) ∣ c ^ 2 - 1 := by obtain ⟨k, rfl⟩ := hc; exact ⟨k * (k + 1), by ring⟩
  have hsq_d : (4 : ℤ) ∣ d ^ 2 := by obtain ⟨k, rfl⟩ := hd; exact ⟨k ^ 2, by ring⟩
  have hsub_mod : (d ^ 2 - c ^ 2) % 4 = 3 := by
    obtain ⟨qc, hqc⟩ := hsq_c; obtain ⟨qd, hqd⟩ := hsq_d
    have heq : d ^ 2 - c ^ 2 = 4 * (qd - qc - 1) + 3 := by linarith
    rw [heq]; omega
  have hcop_dc : IsCoprime d c.natAbs := by
    have hs := hcop.symm
    rcases Int.natAbs_eq c with h | h
    · rwa [← h]
    · rw [h] at hs; simpa using hs.neg_right
  have hqr := jacobiSym.quadratic_reciprocity hc_nat_odd hm_odd
  have hjac_prod :
      jacobiSym c (d - c).natAbs * jacobiSym c (d + c).natAbs =
        jacobiSym c (d ^ 2 - c ^ 2).natAbs := by
    rw [← jacobiSym.mul_right' c hsub_ne hadd_ne, hm_eq]
  rw [jacobiSub_def, jacobiSub_def]
  calc (jacobiSym c (d - c).natAbs * if c < 0 ∧ d - c < 0 then -1 else 1) *
        (jacobiSym c (d + c).natAbs * if c < 0 ∧ d + c < 0 then -1 else 1)
    _ = (jacobiSym c (d - c).natAbs * jacobiSym c (d + c).natAbs) *
          ((if c < 0 ∧ d - c < 0 then -1 else 1) *
            (if c < 0 ∧ d + c < 0 then -1 else 1)) := by ring
    _ = jacobiSym c (d ^ 2 - c ^ 2).natAbs *
          (if c < 0 ∧ d.natAbs < c.natAbs then -1 else 1) := by
        rw [hjac_prod, jacobiSub_sign_prod_of_odd_even hc hd]
    _ = (-1 : ℤ) ^ ((c - 1) / 2).natAbs := by
        rw [← chi4_int_eq_neg_one_pow hc, chi4_int_eq_sign_mul_natAbs hc]
        by_cases hdc : d.natAbs < c.natAbs
        · have hneg_sq : d ^ 2 - c ^ 2 < 0 := by
            have hlt : (d.natAbs : ℤ) < (c.natAbs : ℤ) := by omega
            have h1 := Int.natAbs_sq d; have h2 := Int.natAbs_sq c; nlinarith
          have hm_val : ((d ^ 2 - c ^ 2).natAbs : ℤ) = c ^ 2 - d ^ 2 := by omega
          have hm4 : (d ^ 2 - c ^ 2).natAbs % 4 = 1 := by omega
          have hev_prod : Even (c.natAbs / 2 * ((d ^ 2 - c ^ 2).natAbs / 2)) :=
            Nat.even_mul.mpr (Or.inr (Nat.even_iff.mpr (by omega)))
          have hmod_c : ((d ^ 2 - c ^ 2).natAbs : ℤ) % c.natAbs = (-d ^ 2) % c.natAbs := by
            rw [hm_val]
            refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
            have hc_dvd : (c.natAbs : ℤ) ∣ c ^ 2 :=
              dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) (dvd_pow_self c two_ne_zero)
            rw [sub_neg_eq_add, show c ^ 2 - d ^ 2 + d ^ 2 = c ^ 2 by ring]
            exact hc_dvd
          have hjac_m : jacobiSym ((d ^ 2 - c ^ 2).natAbs : ℤ) c.natAbs = ZMod.χ₄ c.natAbs := by
            rw [jacobiSym.mod_left' hmod_c, show -d ^ 2 = d ^ 2 * (-1) by ring,
              TauCeti.jacobiSym_sq_mul_of_isCoprime hcop_dc (-1),
              jacobiSym.at_neg_one hc_nat_odd]
          rcases lt_or_gt_of_ne hc_ne with hcn | hcp
          · have hc_abs : c = -(c.natAbs : ℤ) := by omega
            have hjc : jacobiSym c (d ^ 2 - c ^ 2).natAbs =
                ZMod.χ₄ (d ^ 2 - c ^ 2).natAbs *
                  jacobiSym (c.natAbs : ℤ) (d ^ 2 - c ^ 2).natAbs := by
              conv_lhs => arg 1; rw [hc_abs]
              exact jacobiSym.neg (c.natAbs : ℤ) hm_odd
            rw [hjc, hqr, hev_prod.neg_one_pow, one_mul, hjac_m,
              ZMod.χ₄_nat_one_mod_four hm4, ite_eq_left ⟨hcn, hdc⟩, ite_eq_left hcn]
            ring
          · have hc_abs : c = (c.natAbs : ℤ) := by omega
            have hjc : jacobiSym c (d ^ 2 - c ^ 2).natAbs =
                jacobiSym (c.natAbs : ℤ) (d ^ 2 - c ^ 2).natAbs := by
              conv_lhs => arg 1; rw [hc_abs]
            rw [hjc, hqr, hev_prod.neg_one_pow, one_mul, hjac_m,
              ite_eq_right (by omega : ¬(c < 0 ∧ d.natAbs < c.natAbs)),
              ite_eq_right (by omega : ¬c < 0)]
            ring
        · have hne : d.natAbs ≠ c.natAbs := by
            intro heq
            have hd_even : Even d.natAbs := Int.natAbs_even.mpr hd
            rw [heq] at hd_even
            exact (Nat.not_even_iff_odd.mpr hc_nat_odd) hd_even
          have hpos_sq : 0 < d ^ 2 - c ^ 2 := by
            have hlt : (c.natAbs : ℤ) < (d.natAbs : ℤ) := by omega
            have h1 := Int.natAbs_sq d; have h2 := Int.natAbs_sq c; nlinarith
          have hm_val : ((d ^ 2 - c ^ 2).natAbs : ℤ) = d ^ 2 - c ^ 2 := by omega
          have hm4 : (d ^ 2 - c ^ 2).natAbs % 4 = 3 := by omega
          have hodd_m : Odd ((d ^ 2 - c ^ 2).natAbs / 2) := Nat.odd_iff.mpr (by omega)
          have hpow_m : (-1 : ℤ) ^ (c.natAbs / 2 * ((d ^ 2 - c ^ 2).natAbs / 2)) =
              ZMod.χ₄ c.natAbs := by
            rw [pow_mul', hodd_m.neg_one_pow, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hc_nat_odd)]
          have hmod_c : ((d ^ 2 - c ^ 2).natAbs : ℤ) % c.natAbs = d ^ 2 % c.natAbs := by
            rw [hm_val]
            refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
            have hc_dvd : (c.natAbs : ℤ) ∣ -c ^ 2 :=
              dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) (dvd_neg.mpr (dvd_pow_self c two_ne_zero))
            rw [show d ^ 2 - c ^ 2 - d ^ 2 = -c ^ 2 by ring]
            exact hc_dvd
          have hjac_m : jacobiSym ((d ^ 2 - c ^ 2).natAbs : ℤ) c.natAbs = 1 := by
            rw [jacobiSym.mod_left' hmod_c, show d ^ 2 = d ^ 2 * 1 by ring,
              TauCeti.jacobiSym_sq_mul_of_isCoprime hcop_dc 1, jacobiSym.one_left]
          rcases lt_or_gt_of_ne hc_ne with hcn | hcp
          · have hc_abs : c = -(c.natAbs : ℤ) := by omega
            have hjc : jacobiSym c (d ^ 2 - c ^ 2).natAbs =
                ZMod.χ₄ (d ^ 2 - c ^ 2).natAbs *
                  jacobiSym (c.natAbs : ℤ) (d ^ 2 - c ^ 2).natAbs := by
              conv_lhs => arg 1; rw [hc_abs]
              exact jacobiSym.neg (c.natAbs : ℤ) hm_odd
            rw [hjc, hqr, hpow_m, hjac_m, mul_one, ZMod.χ₄_nat_three_mod_four hm4,
              ite_eq_right (by omega : ¬(c < 0 ∧ d.natAbs < c.natAbs)),
              ite_eq_left hcn]
            ring
          · have hc_abs : c = (c.natAbs : ℤ) := by omega
            have hjc : jacobiSym c (d ^ 2 - c ^ 2).natAbs =
                jacobiSym (c.natAbs : ℤ) (d ^ 2 - c ^ 2).natAbs := by
              conv_lhs => arg 1; rw [hc_abs]
            rw [hjc, hqr, hpow_m, hjac_m, mul_one,
              ite_eq_right (by omega : ¬(c < 0 ∧ d.natAbs < c.natAbs)),
              ite_eq_right (by omega : ¬c < 0)]
            ring

private lemma neg_one_pow_natAbs_cast {K : Type*} [DivisionRing K] (m : ℤ) :
    ((-1 : ℤ) ^ m.natAbs : K) = (-1 : K) ^ m := by
  rw [Int.cast_neg, Int.cast_one]
  rcases Nat.even_or_odd m.natAbs with hev | hodd
  · rw [hev.neg_one_pow, (Int.natAbs_even.mp hev).neg_one_zpow]
  · rw [hodd.neg_one_pow, (Int.natAbs_odd.mp hodd).neg_one_zpow]

/-- Extended Jacobi symbol identity with integer exponent `(c - 1) / 2` (`lem:(c/d)^*`):
`(jacobiSub c (d - c) * jacobiSub c (d + c) : ℚ) = (-1 : ℚ) ^ ((c - 1) / 2)`. -/
theorem jacobiSub_mul_sub_add_of_odd_even_zpow {c d : ℤ} (hc : Odd c) (hd : Even d)
    (hcop : IsCoprime c d) :
    (jacobiSub c (d - c) * jacobiSub c (d + c) : ℚ) = (-1 : ℚ) ^ ((c - 1) / 2) := by
  have h1 : (jacobiSub c (d - c) * jacobiSub c (d + c) : ℚ) =
      ((-1 : ℤ) ^ ((c - 1) / 2).natAbs : ℚ) := by
    exact_mod_cast jacobiSub_mul_sub_add_of_odd_even hc hd hcop
  rw [h1, neg_one_pow_natAbs_cast]

private lemma jacobiSub_four_mul {c x : ℤ} (hx : Odd x) :
    jacobiSub (4 * c) x = jacobiSub c x := by
  have hx_odd : Odd x.natAbs := Int.natAbs_odd.mpr hx
  have hcop2 : IsCoprime (2 : ℤ) x.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact Nat.Coprime.symm (Nat.coprime_two_right.mpr hx_odd)
  have hjac : jacobiSym (4 * c) x.natAbs = jacobiSym c x.natAbs := by
    rw [show 4 * c = 2 ^ 2 * c by ring, TauCeti.jacobiSym_sq_mul_of_isCoprime hcop2 c]
  have hsgn : (4 * c < 0 ↔ c < 0) := by omega
  simp only [jacobiSub_def, hjac, hsgn]

private lemma exp_pi_I_div_12_mul_int_eq {k l : ℤ} (hkl : (24 : ℤ) ∣ k - l) :
    Complex.exp (π * I / 12 * (k : ℂ)) = Complex.exp (π * I / 12 * (l : ℂ)) := by
  obtain ⟨m, hm⟩ := hkl
  have hdiff : Complex.exp (π * I / 12 * ((k - l : ℤ) : ℂ)) = 1 := by
    have harg : (π : ℂ) * I / 12 * ((k - l : ℤ) : ℂ) = (m : ℤ) * (2 * (π : ℂ) * I) := by
      rw [hm]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum : (π : ℂ) * I / 12 * (k : ℂ) =
      π * I / 12 * ((k - l : ℤ) : ℂ) + π * I / 12 * (l : ℂ) := by
    push_cast; ring
  rw [hsum, Complex.exp_add, hdiff, one_mul]

private lemma neg_one_pow_eq_exp_six_sub {c : ℤ} (hc : Odd c) :
    (((-1 : ℤ) ^ ((c - 1) / 2).natAbs : ℤ) : ℂ) =
      Complex.exp (π * I / 12 * ((6 * (c - 1) : ℤ) : ℂ)) := by
  obtain ⟨k, rfl⟩ := hc
  have hnat : ((2 * k + 1 - 1) / 2).natAbs = k.natAbs := by
    rw [show (2 * k + 1 - 1) / 2 = k by omega]
  have harg : (π : ℂ) * I / 12 * ((6 * (2 * k + 1 - 1) : ℤ) : ℂ) = (k : ℂ) * (π * I) := by
    push_cast; ring
  rw [hnat, harg]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnat_ev : Even (m + m).natAbs := Int.natAbs_even.mpr ⟨m, rfl⟩
    rw [hnat_ev.neg_one_pow, Int.cast_one, show ((m + m : ℤ) : ℂ) * (π * I) =
      (m : ℤ) * (2 * (π : ℂ) * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  · have hnat_odd : Odd (2 * m + 1).natAbs := Int.natAbs_odd.mpr ⟨m, rfl⟩
    rw [hnat_odd.neg_one_pow, Int.cast_neg, Int.cast_one,
      show ((2 * m + 1 : ℤ) : ℂ) * (π * I) = π * I + (m : ℤ) * (2 * (π : ℂ) * I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Multiplier formula for `M ∈ gammaThetaLevel 4` with `Odd (M 1 0)`. -/
theorem nuG_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) (hc : Odd (M 1 0)) :
    nuG M = Complex.exp (π * I / 6 *
      (3 * ((M 1 0 : ℂ) + M 1 1 - 2) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 4 +
        ((M 0 1 + M 1 0) * M 1 1 : ℂ) / 4 - M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0))) := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hd_even : Even d := (even_diag_of_mem_of_odd hM hc).2
  have hcop : IsCoprime c d := by
    have hdet : a * d - b * c = 1 := by
      have h := M.det_coe; rwa [Matrix.det_fin_two] at h
    exact ⟨-b, a, by linear_combination hdet⟩
  have hc4_even : ¬Odd (4 * c) := by
    rw [Int.not_odd_iff_even]; exact ⟨2 * c, by ring⟩
  obtain ⟨h100, h101, h110, h111⟩ := level4Lift₁_of_odd hM hc
  obtain ⟨h200, h201, h210, h211⟩ := level4Lift₂_of_odd hM hc
  obtain ⟨q, hq⟩ := four_dvd_add_diag_of_mem_of_odd hM hc
  obtain ⟨p, hp⟩ := four_dvd_add_offDiag_of_mem hM
  have hb1 : (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 4 = p - q := by
    have h4 : b - d - a + c = 4 * (p - q) := by linarith
    rw [show M 0 1 - M 1 1 - M 0 0 + M 1 0 = 4 * (p - q) from h4,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb2 : (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 4 = p + q := by
    have h4 : b + d + a + c = 4 * (p + q) := by linarith
    rw [show M 0 1 + M 1 1 + M 0 0 + M 1 0 = 4 * (p + q) from h4,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have hjac : jacobiSub (4 * c) (d - c) * jacobiSub (4 * c) (d + c) =
      (-1 : ℤ) ^ ((c - 1) / 2).natAbs := by
    rw [jacobiSub_four_mul (isOdd_sub_of_odd_even hc hd_even),
      jacobiSub_four_mul (isOdd_add_of_odd_even hc hd_even)]
    exact jacobiSub_mul_sub_add_of_odd_even hc hd_even hcop
  set E₁ : ℤ := ((a - c) + (d - c)) * (4 * c) - (p - q) * (d - c) * ((4 * c) ^ 2 - 1) +
    3 * (d - c) - 3 - 3 * (4 * c) * (d - c)
  set E₂ : ℤ := ((a + c) + (d + c)) * (4 * c) - (p + q) * (d + c) * ((4 * c) ^ 2 - 1) +
    3 * (d + c) - 3 - 3 * (4 * c) * (d + c)
  set G : ℤ := 3 * (c + d - 2) + q * c + p * d - c * d * (1 + b * c)
  have hΔ24 : (24 : ℤ) ∣ (E₁ + E₂ + 6 * (c - 1)) - 2 * G := by
    have hdiff : (E₁ + E₂ + 6 * (c - 1)) - 2 * G =
        32 * q * c * (1 - c ^ 2) - 6 * b * c ^ 2 * d - 8 * c ^ 3 * d - 22 * c * d := by
      simp only [E₁, E₂, G]
      linear_combination 8 * c * hq + 8 * c ^ 2 * d * hp
    have hc_sq8 : (8 : ℤ) ∣ c ^ 2 - 1 := by
      obtain ⟨k, hk⟩ := hc
      rw [show c ^ 2 - 1 = 4 * (k * (k + 1)) by rw [hk]; ring]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hc3 : (3 : ℤ) ∣ c * (c ^ 2 - 1) := by
      have hmod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases hmod with h | h | h
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _
      · have hc1 : c = 3 * (c / 3) + 1 := by omega
        exact dvd_mul_of_dvd_right ⟨(c / 3) * (3 * (c / 3) + 2), by nth_rw 1 [hc1]; ring⟩ _
      · have hc2 : c = 3 * (c / 3) + 2 := by omega
        exact dvd_mul_of_dvd_right ⟨(c / 3 + 1) * (3 * (c / 3) + 1), by nth_rw 1 [hc2]; ring⟩ _
    have h8 : (8 : ℤ) ∣ (E₁ + E₂ + 6 * (c - 1)) - 2 * G := by
      rw [hdiff, show 32 * q * c * (1 - c ^ 2) - 6 * b * c ^ 2 * d - 8 * c ^ 3 * d - 22 * c * d =
          8 * (4 * q * c * (1 - c ^ 2) - c ^ 3 * d - 2 * c * d) -
            6 * b * d * (c ^ 2 - 1) - 6 * ((b + c) * d) by ring]
      obtain ⟨kd, hkd⟩ := hd_even
      have hbc_d : (8 : ℤ) ∣ (b + c) * d := by rw [hp, hkd]; exact ⟨p * kd, by ring⟩
      exact dvd_sub (dvd_sub (dvd_mul_right 8 _) (dvd_mul_of_dvd_right hc_sq8 _))
        (dvd_mul_of_dvd_right hbc_d 6)
    have h3 : (3 : ℤ) ∣ (E₁ + E₂ + 6 * (c - 1)) - 2 * G := by
      rw [hdiff, show 32 * q * c * (1 - c ^ 2) - 6 * b * c ^ 2 * d - 8 * c ^ 3 * d - 22 * c * d =
          (-32 * q + d) * (c * (c ^ 2 - 1)) -
            3 * (2 * b * c ^ 2 * d + 3 * c ^ 3 * d + 7 * c * d) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hc3 _) (dvd_mul_right 3 _)
    obtain ⟨a8, ha8⟩ := h8
    obtain ⟨a3, ha3⟩ := h3
    exact ⟨3 * a8 - a3, by linarith⟩
  have hnu : nuG M = Complex.exp (π * I / 12 * ((2 * G : ℤ) : ℂ)) := by
    rw [nuG_def_of_mem hM, etaMultiplier_def, etaMultiplier_def]
    simp only [h100, h101, h110, h111, h200, h201, h210, h211, hb1, hb2]
    dsimp only [a, b, c, d] at hc4_even hjac E₁ E₂ G hΔ24 ⊢
    simp only [hc4_even, ↓reduceIte]
    change ((jacobiSub (4 * c) (d - c) : ℂ) * Complex.exp (π * I / 12 * (E₁ : ℂ))) *
        ((jacobiSub (4 * c) (d + c) : ℂ) * Complex.exp (π * I / 12 * (E₂ : ℂ))) = _
    calc ((jacobiSub (4 * c) (d - c) : ℂ) * Complex.exp (π * I / 12 * (E₁ : ℂ))) *
          ((jacobiSub (4 * c) (d + c) : ℂ) * Complex.exp (π * I / 12 * (E₂ : ℂ)))
      _ = ((jacobiSub (4 * c) (d - c) * jacobiSub (4 * c) (d + c) : ℤ) : ℂ) *
            (Complex.exp (π * I / 12 * (E₁ : ℂ)) * Complex.exp (π * I / 12 * (E₂ : ℂ))) := by
          push_cast; ring
      _ = Complex.exp (π * I / 12 * ((6 * (c - 1) : ℤ) : ℂ)) *
            Complex.exp (π * I / 12 * ((E₁ + E₂ : ℤ) : ℂ)) := by
          rw [hjac, neg_one_pow_eq_exp_six_sub hc, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = Complex.exp (π * I / 12 * ((E₁ + E₂ + 6 * (c - 1) : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = Complex.exp (π * I / 12 * ((2 * G : ℤ) : ℂ)) := exp_pi_I_div_12_mul_int_eq hΔ24
  rw [hnu]
  congr 1
  have hqC : (q : ℂ) = ((a : ℂ) + d) / 4 := by
    have hqC' : (4 : ℂ) * (q : ℂ) = (a : ℂ) + d := by exact_mod_cast hq.symm
    linear_combination hqC' / 4
  have hpC : (p : ℂ) = ((b : ℂ) + c) / 4 := by
    have hpC' : (4 : ℂ) * (p : ℂ) = (b : ℂ) + c := by exact_mod_cast hp.symm
    linear_combination hpC' / 4
  simp only [G]
  push_cast
  rw [hqC, hpC]
  change (π : ℂ) * I / 12 * (2 * (3 * ((c : ℂ) + d - 2) + ((a : ℂ) + d) / 4 * c +
      ((b : ℂ) + c) / 4 * d - c * d * (1 + b * c))) = _
  ring

/-- Multiplier formula for `M : SL(2, ℤ)` with `lambdaHom 4 M` in
`{±lambdaHom 4 ModularGroup.S, ±A4_2n112}` (`thm:M:c-odd-level4`). -/
theorem nuG_of_lambdaHom_pm_S_or_pm_A4_2n112 {M : SL(2, ℤ)}
    (hlam : lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
      lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S) ∨
      lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112) :
    nuG M = Complex.exp (π * I / 6 *
      (3 * ((M 1 0 : ℂ) + M 1 1 - 2) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 4 +
        ((M 0 1 + M 1 0) * M 1 1 : ℂ) / 4 - M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0))) := by
  have hM : M ∈ gammaThetaLevel 4 :=
    mem_gammaThetaLevel_four_iff_lambdaHom.mpr (Or.inr (Or.inr (Or.inr (Or.inr hlam))))
  exact nuG_of_odd hM ((odd_one_zero_iff_lambdaHom hM).mpr hlam)

/-- Evaluation of `nuG` at `ModularGroup.S = [[0, -1], [1, 0]]`: `nuG ModularGroup.S = -I`. -/
@[simp]
theorem nuG_S : nuG ModularGroup.S = -I := by
  have hS : ModularGroup.S ∈ gammaThetaLevel 4 := S_mem_gammaThetaLevel 4
  have hodd : Odd (ModularGroup.S 1 0) := by simp [ModularGroup.coe_S]
  rw [nuG_of_odd hS hodd]
  simp only [ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one, Int.cast_neg]
  rw [show (π : ℂ) * I / 6 * (3 * (1 + 0 - 2) + (0 + 0) * 1 / 4 + (-1 + 1) * 0 / 4 -
      1 * 0 * (1 + -1 * 1)) = -π / 2 * I by ring, Complex.exp_neg_pi_div_two_mul_I]

end OddCase

/-! ### Even-`c` Multiplier Formula, Summary Theorem, and Integer Exponent `g(M)` -/

section EvenCaseAndSummary

/-- Multiplier formula for `M ∈ gammaThetaLevel 4` with `Even (M 1 0)`. -/
theorem nuG_of_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) (hc : Even (M 1 0)) :
    nuG M = Complex.exp (π * I / 6 *
      (3 * ((M 1 1 : ℂ) - M 1 0 - 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 4 +
        ((M 0 0 - M 1 1) * M 1 0 : ℂ) / 4 + M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1))) := by
  have hS : ModularGroup.S ∈ gammaThetaLevel 4 := S_mem_gammaThetaLevel 4
  have hMS : M * ModularGroup.S ∈ gammaThetaLevel 4 := (gammaThetaLevel 4).mul_mem hM hS
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hMS_00 : (M * ModularGroup.S) 0 0 = M 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  have hMS_01 : (M * ModularGroup.S) 0 1 = -M 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  have hMS_10 : (M * ModularGroup.S) 1 0 = M 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  have hMS_11 : (M * ModularGroup.S) 1 1 = -M 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  have hd_odd : Odd (M 1 1) := by
    obtain ⟨kc, hkc⟩ := hc
    rcases Int.even_or_odd (M 1 1) with ⟨kd, hkd⟩ | hd
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 := ⟨M 0 0 * kd - M 0 1 * kc, by
        linear_combination -hdet + M 0 0 * hkd - M 0 1 * hkc⟩
      omega
    · exact hd
  have hMS_odd : Odd ((M * ModularGroup.S) 1 0) := by rw [hMS_10]; exact hd_odd
  have hmul := nuG_mul hM hS
  rw [nuG_S, nuG_of_odd hMS hMS_odd] at hmul
  have hI : nuG M = I * (nuG M * (-I)) := by
    calc nuG M = nuG M * 1 := (mul_one _).symm
      _ = nuG M * (I * (-I)) := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      _ = I * (nuG M * (-I)) := by ring
  rw [hI, ← hmul]
  have hIexp : I = Complex.exp (π / 2 * I) := Complex.exp_pi_div_two_mul_I.symm
  conv_lhs => arg 1; rw [hIexp]
  conv_lhs => rw [← Complex.exp_add]
  congr 1
  rw [hMS_00, hMS_01, hMS_10, hMS_11]
  push_cast
  ring

/-- Multiplier formula for `M : SL(2, ℤ)` with `lambdaHom 4 M` in `{±1, ±A4_1221}`
(`thm:M:c-even-level4`). -/
theorem nuG_of_lambdaHom_pm_one_or_pm_A4_1221 {M : SL(2, ℤ)}
    (hlam : lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1 ∨
      lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221) :
    nuG M = Complex.exp (π * I / 6 *
      (3 * ((M 1 1 : ℂ) - M 1 0 - 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 4 +
        ((M 0 0 - M 1 1) * M 1 0 : ℂ) / 4 + M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1))) := by
  have hM : M ∈ gammaThetaLevel 4 := by
    rw [mem_gammaThetaLevel_four_iff_lambdaHom]
    rcases hlam with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  exact nuG_of_even hM ((even_one_zero_iff_lambdaHom hM).mpr hlam)

/-- Summary multiplier formula for `M ∈ gammaThetaLevel 4` split by parity of `M 1 0`
(`summary-level4`). -/
theorem nuG_summary {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (Odd (M 1 0) → nuG M = Complex.exp (π * I / 6 *
      (3 * ((M 1 0 : ℂ) + M 1 1 - 2) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 4 +
        ((M 0 1 + M 1 0) * M 1 1 : ℂ) / 4 - M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0)))) ∧
    (Even (M 1 0) → nuG M = Complex.exp (π * I / 6 *
      (3 * ((M 1 1 : ℂ) - M 1 0 - 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 4 +
        ((M 0 0 - M 1 1) * M 1 0 : ℂ) / 4 + M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1)))) :=
  ⟨nuG_of_odd hM, nuG_of_even hM⟩

/-- The integer exponent function `g(M)` of `nuG` on `gammaThetaLevel 4`. -/
@[expose]
def gExponent (M : SL(2, ℤ)) : ℤ :=
  if Odd (M 1 0) then
    3 * (M 1 0 + M 1 1 - 2) + ((M 0 0 + M 1 1) * M 1 0) / 4 +
      ((M 0 1 + M 1 0) * M 1 1) / 4 - M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0)
  else
    3 * (M 1 1 - M 1 0 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 4 +
      ((M 0 0 - M 1 1) * M 1 0) / 4 + M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1)

/-- Definitional formula for `gExponent`. -/
theorem gExponent_def (M : SL(2, ℤ)) :
    gExponent M =
      if Odd (M 1 0) then
        3 * (M 1 0 + M 1 1 - 2) + ((M 0 0 + M 1 1) * M 1 0) / 4 +
          ((M 0 1 + M 1 0) * M 1 1) / 4 - M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0)
      else
        3 * (M 1 1 - M 1 0 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 4 +
          ((M 0 0 - M 1 1) * M 1 0) / 4 + M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
  rfl

/-- Exact divisibility by `4` in the first quotient term of `gExponent` when `Odd (M 1 0)`. -/
theorem four_dvd_gExponent_odd_num₁ {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) : (4 : ℤ) ∣ (M 0 0 + M 1 1) * M 1 0 :=
  dvd_mul_of_dvd_left (four_dvd_add_diag_of_mem_of_odd hM hc) _

/-- Exact divisibility by `4` in the second quotient term of `gExponent` when `Odd (M 1 0)`. -/
theorem four_dvd_gExponent_odd_num₂ {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (4 : ℤ) ∣ (M 0 1 + M 1 0) * M 1 1 :=
  dvd_mul_of_dvd_left (four_dvd_add_offDiag_of_mem hM) _

/-- Exact divisibility by `4` in the first quotient term of `gExponent` when `Even (M 1 0)`. -/
theorem four_dvd_gExponent_even_num₁ {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) : (4 : ℤ) ∣ (M 0 1 - M 1 0) * M 1 1 :=
  dvd_mul_of_dvd_left (four_dvd_sub_offDiag_of_mem_of_even hM hc) _

/-- Exact divisibility by `4` in the second quotient term of `gExponent` when `Even (M 1 0)`. -/
theorem four_dvd_gExponent_even_num₂ {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    (4 : ℤ) ∣ (M 0 0 - M 1 1) * M 1 0 :=
  dvd_mul_of_dvd_left (four_dvd_sub_diag_of_mem hM) _

/-- Unfolding `gExponent` in the `Odd (M 1 0)` case. -/
theorem gExponent_of_odd {M : SL(2, ℤ)} (hc : Odd (M 1 0)) :
    gExponent M =
      3 * (M 1 0 + M 1 1 - 2) + ((M 0 0 + M 1 1) * M 1 0) / 4 +
        ((M 0 1 + M 1 0) * M 1 1) / 4 - M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
  rw [gExponent_def, ite_eq_left hc]

/-- Unfolding `gExponent` in the `Even (M 1 0)` case. -/
theorem gExponent_of_even {M : SL(2, ℤ)} (hc : Even (M 1 0)) :
    gExponent M =
      3 * (M 1 1 - M 1 0 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 4 +
        ((M 0 0 - M 1 1) * M 1 0) / 4 + M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
  rw [gExponent_def, ite_eq_right (Int.not_odd_iff_even.mpr hc)]

@[simp]
theorem gExponent_one : gExponent 1 = 0 := by
  rw [gExponent_of_even (by simp)]
  simp

@[simp]
theorem gExponent_S : gExponent ModularGroup.S = -3 := by
  rw [gExponent_of_odd (by simp [ModularGroup.coe_S])]
  simp [ModularGroup.coe_S]

@[simp]
theorem gExponent_neg_one : gExponent (-1) = -6 := by
  rw [gExponent_of_even (by simp)]
  simp

@[simp]
theorem gExponent_T_zpow_four (m : ℤ) : gExponent (ModularGroup.T ^ (4 * m)) = m := by
  rw [gExponent_of_even (by simp [ModularGroup.coe_T_zpow])]
  simp [ModularGroup.coe_T_zpow]

private lemma complex_cast_ediv_four {x : ℤ} (hx : (4 : ℤ) ∣ x) :
    ((x / 4 : ℤ) : ℂ) = (x : ℂ) / 4 := by
  obtain ⟨k, rfl⟩ := hx
  rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast
  ring

/-- Summary formula for `nuG` in terms of `gExponent`. -/
theorem nuG_eq_exp_gExponent {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    nuG M = Complex.exp (π * I / 6 * (gExponent M : ℂ)) := by
  by_cases hc : Odd (M 1 0)
  · rw [nuG_of_odd hM hc, gExponent_of_odd hc]
    congr 2
    push_cast
    rw [complex_cast_ediv_four (four_dvd_gExponent_odd_num₁ hM hc),
      complex_cast_ediv_four (four_dvd_gExponent_odd_num₂ hM)]
    push_cast
    ring
  · have hev : Even (M 1 0) := Int.not_odd_iff_even.mp hc
    rw [nuG_of_even hM hev, gExponent_of_even hev]
    congr 2
    push_cast
    rw [complex_cast_ediv_four (four_dvd_gExponent_even_num₁ hM hev),
      complex_cast_ediv_four (four_dvd_gExponent_even_num₂ hM)]
    push_cast
    ring

/-- Evaluation of `nuG` at `-1`: `nuG (-1) = -1`. -/
@[simp]
theorem nuG_neg_one : nuG (-1) = -1 := by
  rw [nuG_eq_exp_gExponent (neg_one_mem_gammaThetaLevel 4), gExponent_neg_one]
  simp only [Int.cast_neg, Int.cast_ofNat]
  rw [show (π : ℂ) * I / 6 * -6 = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I,
    inv_neg, inv_one]

/-- Power multiplier formula for `nuG M ^ k` (`k : ℤ`) in terms of `gExponent M`. -/
theorem nuGPow_eq_exp_gExponent (k : ℤ) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    nuG M ^ k = Complex.exp ((k : ℂ) * (π * I / 6) * (gExponent M : ℂ)) := by
  rw [nuG_eq_exp_gExponent hM, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Weight-`k` (`k : ℤ`) transformation law for `etaPairLevel4 τ ^ k` under `gammaThetaLevel 4`. -/
theorem etaPairLevel4_zpow_smul (k : ℤ) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) (τ : ℍ) :
    etaPairLevel4 (M • τ) ^ k =
      nuG M ^ k * UpperHalfPlane.denom M τ ^ k * etaPairLevel4 τ ^ k := by
  rw [etaPairLevel4_smul hM τ, mul_zpow, mul_zpow]

/-- Every `nuG M` is a `12`-th root of unity. -/
@[simp] theorem nuG_pow_twelve (M : SL(2, ℤ)) : nuG M ^ 12 = 1 := by
  by_cases hM : M ∈ gammaThetaLevel 4
  · rw [← zpow_ofNat, nuGPow_eq_exp_gExponent 12 hM,
      show ((12 : ℤ) : ℂ) * (π * I / 6) * (gExponent M : ℂ) = (gExponent M : ℤ) * (2 * π * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  · rw [nuG_of_notMem hM, one_pow]

end EvenCaseAndSummary

/-! ### Slash-Invariant Forms -/

/-- Weight-`k` slash invariance of `etaPairLevel4 ^ k` under `M ∈ gammaThetaLevel 4`
when `nuG M ^ k = 1`. -/
theorem etaPairLevel4_zpow_slash_of_nuG_eq_one {k : ℤ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaThetaLevel 4) (hnu : nuG M ^ k = 1) :
    (fun τ ↦ etaPairLevel4 τ ^ k) ∣[k] mapGL ℝ M = fun τ ↦ etaPairLevel4 τ ^ k := by
  rw [show (fun τ ↦ etaPairLevel4 τ ^ k) ∣[k] mapGL ℝ M =
    (fun τ ↦ etaPairLevel4 τ ^ k) ∣[k] M from (ModularForm.SL_slash _ M).symm]
  funext τ
  rw [ModularForm.SL_slash_apply, etaPairLevel4_zpow_smul k hM τ, hnu, one_mul, mul_right_comm,
    ← zpow_add₀ (UpperHalfPlane.denom_ne_zero M τ), add_neg_cancel, zpow_zero, one_mul]

/-- Weight-`12 * m` slash-invariant form `etaPairLevel4 ^ (12 * m)` for `gammaThetaLevel 4`. -/
noncomputable def etaPairLevel4PowTwelveMulSlashInvariant (m : ℤ) :
    SlashInvariantForm ((gammaThetaLevel 4).map (mapGL ℝ)) (12 * m) where
  toFun τ := etaPairLevel4 τ ^ (12 * m)
  slash_action_eq' := fun _ ⟨M, hM, h⟩ ↦
    h ▸ etaPairLevel4_zpow_slash_of_nuG_eq_one hM (by rw [zpow_mul]; simp)

/-- Evaluation of `etaPairLevel4PowTwelveMulSlashInvariant` on `ℍ`. -/
@[simp] theorem coe_etaPairLevel4PowTwelveMulSlashInvariant (m : ℤ) (τ : ℍ) :
    etaPairLevel4PowTwelveMulSlashInvariant m τ = etaPairLevel4 τ ^ (12 * m) := by
  simp [etaPairLevel4PowTwelveMulSlashInvariant]

/-- Weight-`12` slash-invariant form `etaPairLevel4 ^ 12` for `gammaThetaLevel 4`. -/
noncomputable def etaPairLevel4PowTwelveSlashInvariant :
    SlashInvariantForm ((gammaThetaLevel 4).map (mapGL ℝ)) 12 where
  toFun τ := etaPairLevel4 τ ^ 12
  slash_action_eq' := fun _ ⟨M, hM, h⟩ ↦
    h ▸ etaPairLevel4_zpow_slash_of_nuG_eq_one (k := 12) hM (by simp)

/-- Evaluation of `etaPairLevel4PowTwelveSlashInvariant` on `ℍ`. -/
@[simp] theorem coe_etaPairLevel4PowTwelveSlashInvariant (τ : ℍ) :
    etaPairLevel4PowTwelveSlashInvariant τ = etaPairLevel4 τ ^ 12 := by
  simp [etaPairLevel4PowTwelveSlashInvariant]

/-- Non-vanishing witness `etaPairLevel4PowTwelveSlashInvariant UpperHalfPlane.I ≠ 0`. -/
theorem etaPairLevel4PowTwelveSlashInvariant_ne_zero :
    etaPairLevel4PowTwelveSlashInvariant UpperHalfPlane.I ≠ 0 := by
  rw [coe_etaPairLevel4PowTwelveSlashInvariant]
  exact pow_ne_zero 12 (etaPairLevel4_ne_zero UpperHalfPlane.I)

end Papers.arxiv_2602_22471
