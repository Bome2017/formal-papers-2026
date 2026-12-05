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
# Level-Three Modular Form and Explicit Multiplier System on `\Gamma_{\theta, 3}`

This module formalizes Sections 3.1–3.5 of Kazuhide Matsuda, "Analogue of the theta group
$\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

For the level-three theta group $\Gamma_{\theta, 3}$, we characterize membership modulo $3$ via
`lambdaHom 3`, define the weight-$1$ eta pair
$F(\tau) = \eta((\tau - 1)/3) \, \eta((\tau + 1)/3)$ (`etaPairLevel3`), construct the lifted
$\mathrm{SL}_2(\mathbb{Z})$ matrices `level3Lift₁` and `level3Lift₂`, prove the transformation law
$F(M \cdot \tau) = \nu_F(M) (c\tau + d) F(\tau)$ with unitary character `nuFHom`, establish the
4-way summary `nuF_summary` and exponent `fExponent`, and construct slash-invariant modular forms
for $F^{12m}$ and $F^{12}$ (with the kernel subgroup `kerNuFPow` and weight-$k$ slash-invariant
form `etaPairLevel3ZPowSlashInvariant` developed in `Papers.arxiv_2602_22471.Level3Kernels`).

## Main declarations

- Modulo-$3$ classification & eta pair: `mem_gammaThetaLevel_three_iff_lambdaHom`,
  `dvd_three_one_zero_iff_lambdaHom_pm_one`, `not_dvd_three_one_zero_iff_lambdaHom_pm_S`,
  `etaPairLevel3`, `etaPairLevel3_def`, `etaPairLevel3_ne_zero`, `etaPairLevel3_mdifferentiable`.
- Lifted matrices & multiplier character: `level3Lift₁`, `level3Lift₂`, `nuF`,
  `etaPairLevel3_smul`, `norm_nuF`, `nuF_one`, `nuF_mul`, `nuFHom`.
- Four-case formulas, summary, & witnesses: `nuF_of_lambdaHom_pm_one_odd`,
  `nuF_of_lambdaHom_pm_S_odd`, `nuF_S`, `nuF_of_lambdaHom_pm_one_even`,
  `nuF_of_lambdaHom_pm_S_even`, `nuF_summary`, `nuF_of_lambdaHom_pm_one_odd_witness`,
  `nuF_of_lambdaHom_pm_S_even_witness`.
- Exponent function $f(M)$ & powers: `fExponent`, `fExponent_def`,
  `fExponent_of_lambdaHom_pm_one_odd`, `fExponent_of_lambdaHom_pm_one_even`,
  `fExponent_of_lambdaHom_pm_S_odd`, `fExponent_of_lambdaHom_pm_S_even`, `nuF_eq_exp_fExponent`,
  `nuFPow_eq_exp_fExponent`, `etaPairLevel3_zpow_smul`.
- Slash-invariant forms: `etaPairLevel3_zpow_slash_of_nuF_eq_one`,
  `etaPairLevel3PowTwelveMulSlashInvariant`, `coe_etaPairLevel3PowTwelveMulSlashInvariant`,
  `etaPairLevel3PowTwelveSlashInvariant`, `coe_etaPairLevel3PowTwelveSlashInvariant`,
  `etaPairLevel3PowTwelveSlashInvariant_ne_zero`.

## Source correspondence

- Section 3 (Opening): `mem_gammaThetaLevel_three_iff_lambdaHom`, `etaPairLevel3`, `level3Lift₁`,
  `level3Lift₂`, `nuF`, `etaPairLevel3_smul`, `nuF_mul`, `nuFHom`.
- Sections 3.1–3.4 (Four cases): `nuF_of_lambdaHom_pm_one_odd`,
  `nuF_of_lambdaHom_pm_one_odd_witness`, `nuF_of_lambdaHom_pm_S_odd`, `nuF_S`,
  `nuF_of_lambdaHom_pm_one_even`, `nuF_of_lambdaHom_pm_S_even`,
  `nuF_of_lambdaHom_pm_S_even_witness`.
- Section 3.5 (Summary & powers): `nuF_summary`, `fExponent`, `fExponent_of_lambdaHom_pm_one_odd`,
  `fExponent_of_lambdaHom_pm_one_even`, `fExponent_of_lambdaHom_pm_S_odd`,
  `fExponent_of_lambdaHom_pm_S_even`, `nuF_eq_exp_fExponent`, `nuFPow_eq_exp_fExponent`,
  `etaPairLevel3_zpow_smul`, `etaPairLevel3_zpow_slash_of_nuF_eq_one`,
  `etaPairLevel3PowTwelveMulSlashInvariant`, `etaPairLevel3PowTwelveSlashInvariant`.

## Formalization notes

None.
-/

public section

open Matrix Matrix.SpecialLinearGroup Complex ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real Manifold

namespace Papers.arxiv_2602_22471

/-! ### 1. Modulo-3 Characterization of `gammaThetaLevel 3` -/

section ModThree

private lemma zmod3_gammaThetaLevel_cases (a b c d : ZMod 3)
    (hdet : a * d - b * c = 1) :
    (a = d ∧ b = -c) ↔
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨
        (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
        (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0) := by
  revert a b c d hdet
  decide

private lemma zmod3_gammaThetaLevel_dvd_one_zero (a b c d : ZMod 3)
    (h1 : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
      (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨
      (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0)) :
    c = 0 ↔
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by
  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

private lemma zmod3_gammaThetaLevel_not_dvd_one_zero (a b c d : ZMod 3)
    (h1 : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
      (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨
      (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0)) :
    c ≠ 0 ↔
      (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0) := by
  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

private lemma eq_lambdaHom_three_cases_iff (M : SL(2, ℤ)) :
    (lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1 ∨
        lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
        lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) ↔
      (lambdaHom 3 M 0 0 = 1 ∧ lambdaHom 3 M 0 1 = 0 ∧
        lambdaHom 3 M 1 0 = 0 ∧ lambdaHom 3 M 1 1 = 1) ∨
      (lambdaHom 3 M 0 0 = -1 ∧ lambdaHom 3 M 0 1 = 0 ∧
        lambdaHom 3 M 1 0 = 0 ∧ lambdaHom 3 M 1 1 = -1) ∨
      (lambdaHom 3 M 0 0 = 0 ∧ lambdaHom 3 M 0 1 = -1 ∧
        lambdaHom 3 M 1 0 = 1 ∧ lambdaHom 3 M 1 1 = 0) ∨
      (lambdaHom 3 M 0 0 = 0 ∧ lambdaHom 3 M 0 1 = 1 ∧
        lambdaHom 3 M 1 0 = -1 ∧ lambdaHom 3 M 1 1 = 0) := by
  constructor
  · rintro (h | h | h | h)
    · left; simp [h]
    · right; left; simp [h]
    · right; right; left; simp [h, ModularGroup.coe_S]
    · right; right; right; simp [h, ModularGroup.coe_S]
  · rintro (⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ |
        ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩)
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · right; right; left; ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, ModularGroup.coe_S]
    · right; right; right; ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, ModularGroup.coe_S]

/-- Characterization of `gammaThetaLevel 3` by its image under `lambdaHom 3`: a matrix
`M ∈ SL(2, ℤ)` lies in `gammaThetaLevel 3` if and only if `lambdaHom 3 M` is `±1` or
`±lambdaHom 3 ModularGroup.S`. -/
theorem mem_gammaThetaLevel_three_iff_lambdaHom {M : SL(2, ℤ)} :
    M ∈ gammaThetaLevel 3 ↔
      lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1 ∨
        lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
        lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S) := by
  have hdet : lambdaHom 3 M 0 0 * lambdaHom 3 M 1 1 -
      lambdaHom 3 M 0 1 * lambdaHom 3 M 1 0 = 1 := by
    have h := (lambdaHom 3 M).det_coe
    rwa [Matrix.det_fin_two] at h
  rw [mem_gammaThetaLevel_iff_lambdaHom, eq_lambdaHom_three_cases_iff]
  exact zmod3_gammaThetaLevel_cases _ _ _ _ hdet

/-- For `M ∈ gammaThetaLevel 3`, `3 ∣ M 1 0` if and only if `lambdaHom 3 M` equals `1` or `-1`. -/
theorem dvd_three_one_zero_iff_lambdaHom_pm_one {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    (3 : ℤ) ∣ M 1 0 ↔ lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1 := by
  have hcases := (eq_lambdaHom_three_cases_iff M).mp
    (mem_gammaThetaLevel_three_iff_lambdaHom.mp hM)
  have hzdvd : (3 : ℤ) ∣ M 1 0 ↔ lambdaHom 3 M 1 0 = 0 := by
    simpa [coe_lambdaHom] using (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) 3).symm
  rw [hzdvd, zmod3_gammaThetaLevel_dvd_one_zero _ _ _ _ hcases]
  constructor
  · rintro (⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩)
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro (h | h)
    · left; simp [h]
    · right; simp [h]

/-- For `M ∈ gammaThetaLevel 3`, `¬(3 ∣ M 1 0)` if and only if `lambdaHom 3 M` equals
`±lambdaHom 3 ModularGroup.S`. -/
theorem not_dvd_three_one_zero_iff_lambdaHom_pm_S {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ¬(3 : ℤ) ∣ M 1 0 ↔
      lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
        lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S) := by
  have hcases := (eq_lambdaHom_three_cases_iff M).mp
    (mem_gammaThetaLevel_three_iff_lambdaHom.mp hM)
  have hzdvd : ¬(3 : ℤ) ∣ M 1 0 ↔ lambdaHom 3 M 1 0 ≠ 0 := by
    simpa [coe_lambdaHom] using (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) 3).symm.not
  rw [hzdvd, zmod3_gammaThetaLevel_not_dvd_one_zero _ _ _ _ hcases]
  constructor
  · rintro (⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩)
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, ModularGroup.coe_S]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, ModularGroup.coe_S]
  · rintro (h | h)
    · left; simp [h, ModularGroup.coe_S]
    · right; simp [h, ModularGroup.coe_S]

private lemma dvd_three_of_zmod3_eq_zero {n : ℤ} (hn : (n : ZMod 3) = 0) : (3 : ℤ) ∣ n :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn

private lemma dvd_three_zero_one_of_dvd_one_zero {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) : (3 : ℤ) ∣ M 0 1 := by
  have hlam := (dvd_three_one_zero_iff_lambdaHom_pm_one hM).mp hc
  refine dvd_three_of_zmod3_eq_zero ?_
  rcases hlam with h | h <;>
    simpa using congrArg (fun A : SL(2, ZMod 3) ↦ A 0 1) h

private lemma dvd_three_diag_of_not_dvd_one_zero {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) : (3 : ℤ) ∣ M 0 0 ∧ (3 : ℤ) ∣ M 1 1 := by
  have hlam := (not_dvd_three_one_zero_iff_lambdaHom_pm_S hM).mp hc
  constructor <;> refine dvd_three_of_zmod3_eq_zero ?_
  · rcases hlam with h | h <;>
      simpa [ModularGroup.coe_S] using congrArg (fun A : SL(2, ZMod 3) ↦ A 0 0) h
  · rcases hlam with h | h <;>
      simpa [ModularGroup.coe_S] using congrArg (fun A : SL(2, ZMod 3) ↦ A 1 1) h

private lemma dvd_three_lift₁_num_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    (3 : ℤ) ∣ M 0 1 - M 1 1 + M 0 0 - M 1 0 := by
  have hc0 : (M 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hc
  rw [mem_gammaThetaLevel_iff] at hM
  refine dvd_three_of_zmod3_eq_zero ?_
  push_cast
  rw [hM.1, hM.2, hc0]
  ring

private lemma dvd_three_lift₂_num_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    (3 : ℤ) ∣ M 0 1 + M 1 1 - M 0 0 - M 1 0 := by
  have hc0 : (M 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hc
  rw [mem_gammaThetaLevel_iff] at hM
  refine dvd_three_of_zmod3_eq_zero ?_
  push_cast
  rw [hM.1, hM.2, hc0]
  ring

private lemma dvd_three_lift₁_num_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    (3 : ℤ) ∣ M 0 1 - M 1 1 - M 0 0 + M 1 0 := by
  have hd := dvd_three_diag_of_not_dvd_one_zero hM hc
  rw [mem_gammaThetaLevel_iff] at hM
  refine dvd_three_of_zmod3_eq_zero ?_
  push_cast
  have ha0 : (M 0 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd.1
  have hd0 : (M 1 1 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd.2
  rw [hM.2, ha0, hd0]
  ring

private lemma dvd_three_lift₂_num_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    (3 : ℤ) ∣ M 0 1 + M 1 1 + M 0 0 + M 1 0 := by
  have hd := dvd_three_diag_of_not_dvd_one_zero hM hc
  rw [mem_gammaThetaLevel_iff] at hM
  refine dvd_three_of_zmod3_eq_zero ?_
  push_cast
  have ha0 : (M 0 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd.1
  have hd0 : (M 1 1 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd.2
  rw [hM.2, ha0, hd0]
  ring

end ModThree

/-! ### 2. The Level-Three Eta Pair `etaPairLevel3` -/

section EtaPairLevel3

/-- The level-three eta product `F(τ) = η((τ - 1) / 3) * η((τ + 1) / 3)` on the upper
half-plane `ℍ`. -/
noncomputable def etaPairLevel3 (τ : ℍ) : ℂ :=
  η (shiftDiv (N := 3) (-1) (by decide) τ) * η (shiftDiv (N := 3) 1 (by decide) τ)

/-- Defining formula for `etaPairLevel3`. -/
theorem etaPairLevel3_def (τ : ℍ) :
    etaPairLevel3 τ =
      η (shiftDiv (N := 3) (-1) (by decide) τ) * η (shiftDiv (N := 3) 1 (by decide) τ) := by
  rw [etaPairLevel3]

/-- Coordinate expression `η(((τ : ℂ) - 1) / 3) * η(((τ : ℂ) + 1) / 3)` for `etaPairLevel3`. -/
theorem etaPairLevel3_eq (τ : ℍ) :
    etaPairLevel3 τ = η (((τ : ℂ) - 1) / 3) * η (((τ : ℂ) + 1) / 3) := by
  rw [etaPairLevel3_def, coe_shiftDiv, coe_shiftDiv]
  simp only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  rw [← sub_eq_add_neg]

/-- `etaPairLevel3` is everywhere nonzero on `ℍ`. -/
theorem etaPairLevel3_ne_zero (τ : ℍ) : etaPairLevel3 τ ≠ 0 := by
  rw [etaPairLevel3_def]
  exact mul_ne_zero
    (ModularForm.eta_ne_zero (shiftDiv (N := 3) (-1) (by decide) τ).im_pos)
    (ModularForm.eta_ne_zero (shiftDiv (N := 3) 1 (by decide) τ).im_pos)

private lemma eta_shiftDiv_mdifferentiable (k : ℤ) :
    MDiff (fun τ : ℍ ↦ η (shiftDiv (N := 3) k (by decide) τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have heq : {z : ℂ | 0 < z.im}.EqOn
      ((fun τ : ℍ ↦ η (shiftDiv (N := 3) k (by decide) τ)) ∘ ofComplex)
      (fun z : ℂ ↦ η ((z + k) / 3)) := by
    intro z hz
    simp only [Function.comp_apply, coe_shiftDiv, ofComplex_apply_of_im_pos hz]
    norm_num
  refine DifferentiableOn.congr (fun z hz ↦ ?_) heq
  have him : ((z + k) / 3 : ℂ) ∈ upperHalfPlaneSet := by
    change 0 < ((z + k) / (3 : ℝ)).im
    rw [Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im, add_zero]
    exact div_pos hz (by norm_num)
  have h1 : DifferentiableAt ℂ η ((z + k) / 3) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet him
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w + k) / 3) z :=
    ((differentiableAt_id.add_const (k : ℂ)).div_const (3 : ℂ))
  exact (h1.comp z h2).differentiableWithinAt

/-- `etaPairLevel3` is holomorphic (`MDifferentiable`) on `ℍ`. -/
theorem etaPairLevel3_mdifferentiable : MDiff etaPairLevel3 := by
  change MDiff (fun τ : ℍ ↦
    η (shiftDiv (N := 3) (-1) (by decide) τ) * η (shiftDiv (N := 3) 1 (by decide) τ))
  exact (eta_shiftDiv_mdifferentiable (-1)).mul (eta_shiftDiv_mdifferentiable 1)

end EtaPairLevel3

/-! ### 3. Lifted Matrices, Multiplier `nuF`, and Character Property -/

section Level3Multiplier

private lemma SL_det_entries (M : SL(2, ℤ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.det_coe
  rwa [Matrix.det_fin_two] at h

private lemma level3Lift₁_det_dvd (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 - M 1 0
      | 0, 1 => (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 + M 1 0) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  obtain ⟨q, hq⟩ := dvd_three_lift₁_num_of_dvd hM hc
  have hdiv : (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 3 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hdet := SL_det_entries M
  linear_combination hdet + M 1 0 * hq

private lemma level3Lift₂_det_dvd (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 + M 1 0
      | 0, 1 => (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 - M 1 0) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  obtain ⟨q, hq⟩ := dvd_three_lift₂_num_of_dvd hM hc
  have hdiv : (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 3 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hdet := SL_det_entries M
  linear_combination hdet + M 1 0 * hq

private lemma level3Lift₁_det_not_dvd (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 - M 1 0
      | 0, 1 => (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 - M 1 0) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  obtain ⟨q, hq⟩ := dvd_three_lift₁_num_of_not_dvd hM hc
  have hdiv : (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 3 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hdet := SL_det_entries M
  linear_combination hdet + M 1 0 * hq

private lemma level3Lift₂_det_not_dvd (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 + M 1 0
      | 0, 1 => (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 + M 1 0) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  obtain ⟨q, hq⟩ := dvd_three_lift₂_num_of_not_dvd hM hc
  have hdiv : (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 3 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hdet := SL_det_entries M
  linear_combination hdet + M 1 0 * hq

/-- First lifted `SL(2, ℤ)` matrix `M₁` associated with `M ∈ gammaThetaLevel 3` for the action on
`((τ ∓ 1) / 3)`. -/
def level3Lift₁ (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 3) : SL(2, ℤ) :=
  if hc : (3 : ℤ) ∣ M 1 0 then
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 - M 1 0
      | 0, 1 => (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 + M 1 0, level3Lift₁_det_dvd M hM hc⟩
  else
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 - M 1 0
      | 0, 1 => (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 - M 1 0, level3Lift₁_det_not_dvd M hM hc⟩

/-- Second lifted `SL(2, ℤ)` matrix `M₂` associated with `M ∈ gammaThetaLevel 3` for the action on
`((τ ± 1) / 3)`. -/
def level3Lift₂ (M : SL(2, ℤ)) (hM : M ∈ gammaThetaLevel 3) : SL(2, ℤ) :=
  if hc : (3 : ℤ) ∣ M 1 0 then
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 + M 1 0
      | 0, 1 => (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 - M 1 0, level3Lift₂_det_dvd M hM hc⟩
  else
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => M 0 0 + M 1 0
      | 0, 1 => (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 3
      | 1, 0 => 3 * M 1 0
      | 1, 1 => M 1 1 + M 1 0, level3Lift₂_det_not_dvd M hM hc⟩

/-- Entry formulas for `level3Lift₁` when `3 ∣ M 1 0`. -/
theorem level3Lift₁_apply_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    level3Lift₁ M hM 0 0 = M 0 0 - M 1 0 ∧
      level3Lift₁ M hM 0 1 = (M 0 1 - M 1 1 + M 0 0 - M 1 0) / 3 ∧
      level3Lift₁ M hM 1 0 = 3 * M 1 0 ∧
      level3Lift₁ M hM 1 1 = M 1 1 + M 1 0 := by
  simp [level3Lift₁, hc]

/-- Entry formulas for `level3Lift₁` when `¬(3 ∣ M 1 0)`. -/
theorem level3Lift₁_apply_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    level3Lift₁ M hM 0 0 = M 0 0 - M 1 0 ∧
      level3Lift₁ M hM 0 1 = (M 0 1 - M 1 1 - M 0 0 + M 1 0) / 3 ∧
      level3Lift₁ M hM 1 0 = 3 * M 1 0 ∧
      level3Lift₁ M hM 1 1 = M 1 1 - M 1 0 := by
  simp [level3Lift₁, hc]

/-- Entry formulas for `level3Lift₂` when `3 ∣ M 1 0`. -/
theorem level3Lift₂_apply_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    level3Lift₂ M hM 0 0 = M 0 0 + M 1 0 ∧
      level3Lift₂ M hM 0 1 = (M 0 1 + M 1 1 - M 0 0 - M 1 0) / 3 ∧
      level3Lift₂ M hM 1 0 = 3 * M 1 0 ∧
      level3Lift₂ M hM 1 1 = M 1 1 - M 1 0 := by
  simp [level3Lift₂, hc]

/-- Entry formulas for `level3Lift₂` when `¬(3 ∣ M 1 0)`. -/
theorem level3Lift₂_apply_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    level3Lift₂ M hM 0 0 = M 0 0 + M 1 0 ∧
      level3Lift₂ M hM 0 1 = (M 0 1 + M 1 1 + M 0 0 + M 1 0) / 3 ∧
      level3Lift₂ M hM 1 0 = 3 * M 1 0 ∧
      level3Lift₂ M hM 1 1 = M 1 1 + M 1 0 := by
  simp [level3Lift₂, hc]

/-- Denominator identity for `level3Lift₁` when `3 ∣ M 1 0`. -/
theorem denom_level3Lift₁_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    UpperHalfPlane.denom (level3Lift₁ M hM) (shiftDiv (N := 3) (-1) (by decide) τ) =
      UpperHalfPlane.denom M τ := by
  obtain ⟨_, _, h10, h11⟩ := level3Lift₁_apply_of_dvd hM hc
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, h10, h11, coe_shiftDiv]
  push_cast
  ring

/-- Denominator identity for `level3Lift₂` when `3 ∣ M 1 0`. -/
theorem denom_level3Lift₂_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    UpperHalfPlane.denom (level3Lift₂ M hM) (shiftDiv (N := 3) 1 (by decide) τ) =
      UpperHalfPlane.denom M τ := by
  obtain ⟨_, _, h10, h11⟩ := level3Lift₂_apply_of_dvd hM hc
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, h10, h11, coe_shiftDiv]
  push_cast
  ring

/-- Denominator identity for `level3Lift₁` when `¬(3 ∣ M 1 0)`. -/
theorem denom_level3Lift₁_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    UpperHalfPlane.denom (level3Lift₁ M hM) (shiftDiv (N := 3) 1 (by decide) τ) =
      UpperHalfPlane.denom M τ := by
  obtain ⟨_, _, h10, h11⟩ := level3Lift₁_apply_of_not_dvd hM hc
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, h10, h11, coe_shiftDiv]
  push_cast
  ring

/-- Denominator identity for `level3Lift₂` when `¬(3 ∣ M 1 0)`. -/
theorem denom_level3Lift₂_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    UpperHalfPlane.denom (level3Lift₂ M hM) (shiftDiv (N := 3) (-1) (by decide) τ) =
      UpperHalfPlane.denom M τ := by
  obtain ⟨_, _, h10, h11⟩ := level3Lift₂_apply_of_not_dvd hM hc
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, h10, h11, coe_shiftDiv]
  push_cast
  ring

private lemma level3Lift_smul_aux (M L : SL(2, ℤ)) (s₁ s₂ : ℤ)
    (h00 : L 0 0 = M 0 0 + s₂ * M 1 0) (h10 : L 1 0 = 3 * M 1 0)
    (h11 : L 1 1 = M 1 1 - s₁ * M 1 0)
    (h01 : 3 * L 0 1 = M 0 1 + s₂ * M 1 1 - s₁ * (M 0 0 + s₂ * M 1 0)) (τ : ℍ) :
    L • shiftDiv (N := 3) s₁ (by decide) τ = shiftDiv (N := 3) s₂ (by decide) (M • τ) := by
  have hden : (M 1 0 : ℂ) * τ + M 1 1 ≠ 0 := by
    rw [← ModularGroup.denom_apply]; exact UpperHalfPlane.denom_ne_zero M τ
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_shiftDiv, coe_shiftDiv,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Nat.cast_ofNat, algebraMap_int_eq, eq_intCast]
  rw [h00, h10, h11]
  push_cast
  have hdenL : (3 * (M 1 0 : ℂ)) * ((τ + s₁) / 3) + ((M 1 1 : ℂ) - s₁ * M 1 0) =
      (M 1 0 : ℂ) * τ + M 1 1 := by ring
  have h01C : 3 * (L 0 1 : ℂ) =
      M 0 1 + s₂ * M 1 1 - s₁ * (M 0 0 + s₂ * M 1 0) := by exact_mod_cast h01
  rw [hdenL]
  field_simp [hden]
  linear_combination h01C

/-- Action identity `M₁ • ((τ - 1)/3) = (M • τ - 1)/3` when `3 ∣ M 1 0`. -/
theorem level3Lift₁_smul_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    level3Lift₁ M hM • shiftDiv (N := 3) (-1) (by decide) τ =
      shiftDiv (N := 3) (-1) (by decide) (M • τ) := by
  obtain ⟨h00, h01, h10, h11⟩ := level3Lift₁_apply_of_dvd hM hc
  obtain ⟨q, hq⟩ := dvd_three_lift₁_num_of_dvd hM hc
  refine level3Lift_smul_aux M (level3Lift₁ M hM) (-1) (-1)
    (by rw [h00]; ring) h10 (by rw [h11]; ring) ?_ τ
  rw [h01, hq, Int.mul_ediv_cancel_left _ (by decide)]
  linarith

/-- Action identity `M₂ • ((τ + 1)/3) = (M • τ + 1)/3` when `3 ∣ M 1 0`. -/
theorem level3Lift₂_smul_of_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    level3Lift₂ M hM • shiftDiv (N := 3) 1 (by decide) τ =
      shiftDiv (N := 3) 1 (by decide) (M • τ) := by
  obtain ⟨h00, h01, h10, h11⟩ := level3Lift₂_apply_of_dvd hM hc
  obtain ⟨q, hq⟩ := dvd_three_lift₂_num_of_dvd hM hc
  refine level3Lift_smul_aux M (level3Lift₂ M hM) 1 1
    (by rw [h00]; ring) h10 (by rw [h11]; ring) ?_ τ
  rw [h01, hq, Int.mul_ediv_cancel_left _ (by decide)]
  linarith

/-- Action identity `M₁ • ((τ + 1)/3) = (M • τ - 1)/3` when `¬(3 ∣ M 1 0)`. -/
theorem level3Lift₁_smul_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    level3Lift₁ M hM • shiftDiv (N := 3) 1 (by decide) τ =
      shiftDiv (N := 3) (-1) (by decide) (M • τ) := by
  obtain ⟨h00, h01, h10, h11⟩ := level3Lift₁_apply_of_not_dvd hM hc
  obtain ⟨q, hq⟩ := dvd_three_lift₁_num_of_not_dvd hM hc
  refine level3Lift_smul_aux M (level3Lift₁ M hM) 1 (-1)
    (by rw [h00]; ring) h10 (by rw [h11]; ring) ?_ τ
  rw [h01, hq, Int.mul_ediv_cancel_left _ (by decide)]
  linarith

/-- Action identity `M₂ • ((τ - 1)/3) = (M • τ + 1)/3` when `¬(3 ∣ M 1 0)`. -/
theorem level3Lift₂_smul_of_not_dvd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) (τ : ℍ) :
    level3Lift₂ M hM • shiftDiv (N := 3) (-1) (by decide) τ =
      shiftDiv (N := 3) 1 (by decide) (M • τ) := by
  obtain ⟨h00, h01, h10, h11⟩ := level3Lift₂_apply_of_not_dvd hM hc
  obtain ⟨q, hq⟩ := dvd_three_lift₂_num_of_not_dvd hM hc
  refine level3Lift_smul_aux M (level3Lift₂ M hM) (-1) 1
    (by rw [h00]; ring) h10 (by rw [h11]; ring) ?_ τ
  rw [h01, hq, Int.mul_ediv_cancel_left _ (by decide)]
  linarith

/-- Decidability of membership in `gammaThetaLevel N`. -/
scoped instance instDecidableMemGammaThetaLevel (N : ℕ) (M : SL(2, ℤ)) :
    Decidable (M ∈ gammaThetaLevel N) :=
  decidable_of_iff _ mem_gammaThetaLevel_iff.symm

/-- Multiplier system `ν_F(M)` of `etaPairLevel3` on `gammaThetaLevel 3`, defined as
`etaMultiplier (level3Lift₁ M hM) * etaMultiplier (level3Lift₂ M hM)` for
`M ∈ gammaThetaLevel 3` (and `1` outside `gammaThetaLevel 3`). -/
noncomputable def nuF (M : SL(2, ℤ)) : ℂ :=
  if h : M ∈ gammaThetaLevel 3 then
    etaMultiplier (level3Lift₁ M h) * etaMultiplier (level3Lift₂ M h)
  else 1

/-- Explicit defining formula for `nuF`. -/
theorem nuF_def (M : SL(2, ℤ)) :
    nuF M = if h : M ∈ gammaThetaLevel 3 then
      etaMultiplier (level3Lift₁ M h) * etaMultiplier (level3Lift₂ M h)
    else 1 := by
  rw [nuF]

/-- Evaluation of `nuF` for `M ∈ gammaThetaLevel 3`. -/
theorem nuF_of_mem {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    nuF M = etaMultiplier (level3Lift₁ M hM) * etaMultiplier (level3Lift₂ M hM) := by
  rw [nuF_def]
  split_ifs
  rfl

private lemma csqrt_mul_self (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
    rw [show Complex.log z * 2⁻¹ + Complex.log z * 2⁻¹ = Complex.log z by ring,
      Complex.exp_log hz]

/-- Weight-`1` modular transformation law for `etaPairLevel3` under `gammaThetaLevel 3`:
`etaPairLevel3 (M • τ) = nuF M * UpperHalfPlane.denom M τ * etaPairLevel3 τ`. -/
theorem etaPairLevel3_smul {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) (τ : ℍ) :
    etaPairLevel3 (M • τ) = nuF M * UpperHalfPlane.denom M τ * etaPairLevel3 τ := by
  rw [nuF_of_mem hM, etaPairLevel3_def, etaPairLevel3_def]
  by_cases hc : (3 : ℤ) ∣ M 1 0
  · rw [← level3Lift₁_smul_of_dvd hM hc τ, ← level3Lift₂_smul_of_dvd hM hc τ,
      ModularForm.eta_smul_eq_etaMultiplier, ModularForm.eta_smul_eq_etaMultiplier,
      denom_level3Lift₁_of_dvd hM hc τ, denom_level3Lift₂_of_dvd hM hc τ]
    conv_rhs => rw [← csqrt_mul_self (UpperHalfPlane.denom M τ)]
    ring
  · rw [← level3Lift₁_smul_of_not_dvd hM hc τ, ← level3Lift₂_smul_of_not_dvd hM hc τ,
      ModularForm.eta_smul_eq_etaMultiplier, ModularForm.eta_smul_eq_etaMultiplier,
      denom_level3Lift₁_of_not_dvd hM hc τ, denom_level3Lift₂_of_not_dvd hM hc τ]
    conv_rhs => rw [← csqrt_mul_self (UpperHalfPlane.denom M τ)]
    ring

/-- Every value of `nuF` has complex norm `1`. -/
@[simp]
theorem norm_nuF (M : SL(2, ℤ)) : ‖nuF M‖ = 1 := by
  rw [nuF_def]
  split_ifs with h
  · rw [norm_mul, ModularForm.norm_etaMultiplier, ModularForm.norm_etaMultiplier, mul_one]
  · simp

/-- `nuF M` is everywhere nonzero. -/
theorem nuF_ne_zero (M : SL(2, ℤ)) : nuF M ≠ 0 := by
  intro h0
  have hn := norm_nuF M
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- Evaluation of `nuF` at the identity matrix `1`. -/
@[simp]
theorem nuF_one : nuF 1 = 1 := by
  have h1 : (1 : SL(2, ℤ)) ∈ gammaThetaLevel 3 := (gammaThetaLevel 3).one_mem
  have hdvd : (3 : ℤ) ∣ (1 : SL(2, ℤ)) 1 0 := by simp
  have hL1 : level3Lift₁ 1 h1 = 1 := by
    obtain ⟨h00, h01, h10, h11⟩ := level3Lift₁_apply_of_dvd h1 hdvd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hL2 : level3Lift₂ 1 h1 = 1 := by
    obtain ⟨h00, h01, h10, h11⟩ := level3Lift₂_apply_of_dvd h1 hdvd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [nuF_of_mem h1, hL1, hL2, ModularForm.etaMultiplier_one, mul_one]

/-- Multiplicativity of `nuF` on `gammaThetaLevel 3`. -/
theorem nuF_mul {M₁ M₂ : SL(2, ℤ)} (h₁ : M₁ ∈ gammaThetaLevel 3)
    (h₂ : M₂ ∈ gammaThetaLevel 3) :
    nuF (M₁ * M₂) = nuF M₁ * nuF M₂ := by
  have h₁₂ : M₁ * M₂ ∈ gammaThetaLevel 3 := (gammaThetaLevel 3).mul_mem h₁ h₂
  have hlhs := etaPairLevel3_smul h₁₂ UpperHalfPlane.I
  have hrhs1 := etaPairLevel3_smul h₁ (M₂ • UpperHalfPlane.I)
  have hrhs2 := etaPairLevel3_smul h₂ UpperHalfPlane.I
  have hsmul : (M₁ * M₂) • UpperHalfPlane.I = M₁ • (M₂ • UpperHalfPlane.I) :=
    mul_smul M₁ M₂ UpperHalfPlane.I
  have hcoc : UpperHalfPlane.denom ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I =
      UpperHalfPlane.denom M₁ ((M₂ • UpperHalfPlane.I : ℍ) : ℂ) *
        UpperHalfPlane.denom M₂ UpperHalfPlane.I := by
    have hc := UpperHalfPlane.denom_cocycle (M₁ : GL (Fin 2) ℝ) (M₂ : GL (Fin 2) ℝ)
      UpperHalfPlane.I.im_ne_zero
    have hm : ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) =
        (M₁ : GL (Fin 2) ℝ) * (M₂ : GL (Fin 2) ℝ) :=
      map_mul (SpecialLinearGroup.mapGL ℝ) M₁ M₂
    have hsm : ((M₂ • UpperHalfPlane.I : ℍ) : ℂ) =
        UpperHalfPlane.num (M₂ : GL (Fin 2) ℝ) (UpperHalfPlane.I : ℂ) /
          UpperHalfPlane.denom (M₂ : GL (Fin 2) ℝ) (UpperHalfPlane.I : ℂ) := by
      rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    rw [hm, hc, ← hsm]
  rw [hsmul, hrhs1, hrhs2] at hlhs
  have heq : nuF (M₁ * M₂) *
        UpperHalfPlane.denom ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I *
        etaPairLevel3 UpperHalfPlane.I =
      (nuF M₁ * nuF M₂) *
        UpperHalfPlane.denom ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I *
        etaPairLevel3 UpperHalfPlane.I := by
    rw [← hlhs, hcoc]
    ring
  have hne : UpperHalfPlane.denom ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I *
      etaPairLevel3 UpperHalfPlane.I ≠ 0 :=
    mul_ne_zero (UpperHalfPlane.denom_ne_zero _ _) (etaPairLevel3_ne_zero _)
  have heq' : nuF (M₁ * M₂) *
        (UpperHalfPlane.denom ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I *
          etaPairLevel3 UpperHalfPlane.I) =
      (nuF M₁ * nuF M₂) *
        (UpperHalfPlane.denom ((M₁ * M₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I *
          etaPairLevel3 UpperHalfPlane.I) := by
    simpa [mul_assoc] using heq
  exact mul_right_cancel₀ hne heq'

/-- The multiplier `nuF` packaged as a multiplicative character `gammaThetaLevel 3 →* ℂˣ`. -/
noncomputable def nuFHom : gammaThetaLevel 3 →* ℂˣ where
  toFun M := Units.mk0 (nuF M.1) (nuF_ne_zero M.1)
  map_one' := Units.ext nuF_one
  map_mul' M₁ M₂ := Units.ext (nuF_mul M₁.2 M₂.2)

/-- Evaluation of the character `nuFHom` in `ℂ`. -/
@[simp, grind =]
theorem nuFHom_apply (M : gammaThetaLevel 3) : (nuFHom M : ℂ) = nuF M.1 := by
  simp only [nuFHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]

end Level3Multiplier

/-! ### 4. Explicit Formulas for `nuF` -/

section ExplicitMultiplier

private lemma exp_pi_I_div_12_mul_int_dvd_24 {k : ℤ} (hk : (24 : ℤ) ∣ k) :
    Complex.exp (π * I / 12 * (k : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have harg : (π : ℂ) * I / 12 * ((24 * m : ℤ) : ℂ) = (m : ℤ) * (2 * (π : ℂ) * I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_pi_I_div_12_mul_int_eq {k l : ℤ} (hkl : (24 : ℤ) ∣ k - l) :
    Complex.exp (π * I / 12 * (k : ℂ)) = Complex.exp (π * I / 12 * (l : ℂ)) := by
  have hdiff : Complex.exp (π * I / 12 * ((k - l : ℤ) : ℂ)) = 1 :=
    exp_pi_I_div_12_mul_int_dvd_24 hkl
  have hsum : (π : ℂ) * I / 12 * (k : ℂ) =
      π * I / 12 * ((k - l : ℤ) : ℂ) + π * I / 12 * (l : ℂ) := by
    push_cast
    ring
  rw [hsum, Complex.exp_add, hdiff, one_mul]

private lemma dvd_eight_sq_sub_one_of_odd {x : ℤ} (hx : Odd x) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hx
  have h : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
  rw [h]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma isCoprime_d_three_mul_c {M : SL(2, ℤ)} (hdvd : (3 : ℤ) ∣ M 1 0) :
    IsCoprime (M 1 1) (3 * M 1 0) := by
  have hdet := SL_det_entries M
  have hdc : IsCoprime (M 1 1) (M 1 0) := ⟨M 0 0, -M 0 1, by linarith⟩
  have hd3 : IsCoprime (M 1 1) 3 := by
    obtain ⟨c', hc'⟩ := hdvd
    have hmod : M 1 1 % 3 = 1 ∨ M 1 1 % 3 = 2 := by
      have hnot : ¬(3 : ℤ) ∣ M 1 1 := by
        intro h3
        obtain ⟨d', hd'⟩ := h3
        have h31 : (3 : ℤ) ∣ 1 := ⟨M 0 0 * d' - M 0 1 * c', by
          linear_combination -hdet + M 0 0 * hd' - M 0 1 * hc'⟩
        omega
      omega
    rcases hmod with h1 | h2
    · exact ⟨1, -(M 1 1 / 3), by omega⟩
    · exact ⟨-1, M 1 1 / 3 + 1, by omega⟩
  exact hd3.mul_right hdc

private lemma gcd_natAbs_eq_one_of_isCoprime {x y : ℤ} (h : IsCoprime x y) :
    x.gcd y.natAbs = 1 := by
  have h1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp h
  change x.natAbs.gcd (y.natAbs : ℤ).natAbs = 1
  rwa [Int.natAbs_natCast]

/-- Explicit formula for `nuF M` when `M ∈ gammaThetaLevel 3`, `lambdaHom 3 M = ±1`, and
`Odd (M 1 0)`. -/
theorem nuF_of_lambdaHom_pm_one_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) (hc : Odd (M 1 0)) :
    nuF M = Complex.exp (π * I / 6 *
      (3 * (M 1 0 : ℂ) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 3 + 4 * (M 0 1 * M 1 1 : ℂ) / 3)) := by
  have hdvd : (3 : ℤ) ∣ M 1 0 := (dvd_three_one_zero_iff_lambdaHom_pm_one hM).mpr hlam
  have h3b : (3 : ℤ) ∣ M 0 1 := dvd_three_zero_one_of_dvd_one_zero hM hdvd
  have h3ad : (3 : ℤ) ∣ M 0 0 - M 1 1 := by
    rw [mem_gammaThetaLevel_iff] at hM
    refine dvd_three_of_zmod3_eq_zero ?_
    push_cast
    rw [hM.1, sub_self]
  obtain ⟨e₁, he₁⟩ := level3Lift₁_apply_of_dvd hM hdvd
  obtain ⟨e₂, he₂⟩ := level3Lift₂_apply_of_dvd hM hdvd
  obtain ⟨c', hc'⟩ := hdvd
  obtain ⟨b', hb'⟩ := h3b
  obtain ⟨k, hk⟩ := h3ad
  have ha_eq : M 0 0 = M 1 1 + 3 * k := by linarith
  have hodd3c : Odd (3 * M 1 0) := (by decide : Odd (3 : ℤ)).mul hc
  have hL1_00 : level3Lift₁ M hM 0 0 = M 1 1 + 3 * k - 3 * c' := by rw [e₁, ha_eq, hc']
  have hL1_01 : level3Lift₁ M hM 0 1 = b' + k - c' := by
    rw [he₁.1, ha_eq, hb', hc']
    rw [show 3 * b' - M 1 1 + (M 1 1 + 3 * k) - 3 * c' = 3 * (b' + k - c') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hL1_10 : level3Lift₁ M hM 1 0 = 3 * M 1 0 := he₁.2.1
  have hL1_11 : level3Lift₁ M hM 1 1 = M 1 1 + 3 * c' := by rw [he₁.2.2, hc']
  have hL2_00 : level3Lift₂ M hM 0 0 = M 1 1 + 3 * k + 3 * c' := by rw [e₂, ha_eq, hc']
  have hL2_01 : level3Lift₂ M hM 0 1 = b' - k - c' := by
    rw [he₂.1, ha_eq, hb', hc']
    rw [show 3 * b' + M 1 1 - (M 1 1 + 3 * k) - 3 * c' = 3 * (b' - k - c') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hL2_10 : level3Lift₂ M hM 1 0 = 3 * M 1 0 := he₂.2.1
  have hL2_11 : level3Lift₂ M hM 1 1 = M 1 1 - 3 * c' := by rw [he₂.2.2, hc']
  have hjac :
      jacobiStar (M 1 1 + M 1 0) (3 * M 1 0) * jacobiStar (M 1 1 - M 1 0) (3 * M 1 0) = 1 := by
    rw [jacobiStar_def, jacobiStar_def, ← jacobiSym.mul_left]
    have hdvd_c2 : ((3 * M 1 0).natAbs : ℤ) ∣ M 1 0 ^ 2 := by
      refine dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) ⟨c', ?_⟩
      rw [hc']; ring
    have hmod : ((M 1 1 + M 1 0) * (M 1 1 - M 1 0)) % ((3 * M 1 0).natAbs : ℤ) =
        (M 1 1 ^ 2) % ((3 * M 1 0).natAbs : ℤ) := by
      rw [show (M 1 1 + M 1 0) * (M 1 1 - M 1 0) = M 1 1 ^ 2 - M 1 0 ^ 2 by ring]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd (by simpa using hdvd_c2.neg_right))
    rw [jacobiSym.mod_left' hmod]
    exact jacobiSym.sq_one' (gcd_natAbs_eq_one_of_isCoprime (isCoprime_d_three_mul_c ⟨c', hc'⟩))
  rw [nuF_of_mem hM, ModularForm.etaMultiplier_def, ModularForm.etaMultiplier_def,
    hL1_10, hL2_10]
  simp only [hodd3c, ↓reduceIte]
  rw [he₁.2.2, he₂.2.2]
  have hjacC :
      (jacobiStar (M 1 1 + M 1 0) (3 * M 1 0) : ℂ) *
        (jacobiStar (M 1 1 - M 1 0) (3 * M 1 0) : ℂ) = 1 := by
    exact_mod_cast hjac
  rw [mul_mul_mul_comm (jacobiStar (M 1 1 + M 1 0) (3 * M 1 0) : ℂ), hjacC, one_mul,
    ← Complex.exp_add, ← mul_add, ← Int.cast_add]
  have hrhs :
      Complex.exp (π * I / 6 *
          (3 * (M 1 0 : ℂ) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 3 +
            4 * (M 0 1 * M 1 1 : ℂ) / 3)) =
        Complex.exp (π * I / 12 *
          ((2 * (9 * c' + (2 * M 1 1 + 3 * k) * c' + 4 * b' * M 1 1) : ℤ) : ℂ)) := by
    congr 1
    have haC : (M 0 0 : ℂ) = M 1 1 + 3 * k := by exact_mod_cast ha_eq
    have hbC : (M 0 1 : ℂ) = 3 * b' := by exact_mod_cast hb'
    have hcC : (M 1 0 : ℂ) = 3 * c' := by exact_mod_cast hc'
    rw [haC, hbC, hcC]
    push_cast
    ring
  rw [hrhs, hL1_00, hL1_01, hL2_00, hL2_01, hc']
  refine exp_pi_I_div_12_mul_int_eq ?_
  have hc8 : (8 : ℤ) ∣ (3 * c') ^ 2 - 1 := dvd_eight_sq_sub_one_of_odd (hc' ▸ hc)
  obtain ⟨t, ht⟩ := hc8
  have ht9 : (3 * (3 * c')) ^ 2 - 1 = 72 * t + 8 := by linear_combination 9 * ht
  refine ⟨2 * M 1 1 * c' - 3 * c' - b' * M 1 1 -
    3 * t * ((b' + k - c') * (M 1 1 + 3 * c') + (b' - k - c') * (M 1 1 - 3 * c')), ?_⟩
  rw [ht9]
  ring

private lemma jacobiSym_neg_one_three : jacobiSym (-1) 3 = -1 := by
  rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four rfl]

/-- Explicit formula for `nuF M` when `M ∈ gammaThetaLevel 3`,
`lambdaHom 3 M = ±lambdaHom 3 ModularGroup.S`, and `Odd (M 1 0)`. -/
theorem nuF_of_lambdaHom_pm_S_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
      lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) (hc : Odd (M 1 0)) :
    nuF M = Complex.exp (π * I / 6 *
      (3 * ((M 1 0 : ℂ) + 2) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 3)) := by
  have hndvd : ¬(3 : ℤ) ∣ M 1 0 := (not_dvd_three_one_zero_iff_lambdaHom_pm_S hM).mpr hlam
  obtain ⟨h3a, h3d⟩ := dvd_three_diag_of_not_dvd_one_zero hM hndvd
  have h3bc : (3 : ℤ) ∣ M 0 1 + M 1 0 := by
    rw [mem_gammaThetaLevel_iff] at hM
    refine dvd_three_of_zmod3_eq_zero ?_
    push_cast
    rw [hM.2, neg_add_cancel]
  obtain ⟨a', ha'⟩ := h3a
  obtain ⟨d', hd'⟩ := h3d
  obtain ⟨s, hs⟩ := h3bc
  have hb_eq : M 0 1 = 3 * s - M 1 0 := by linarith
  have hodd3c : Odd (3 * M 1 0) := (by decide : Odd (3 : ℤ)).mul hc
  obtain ⟨e₁, he₁⟩ := level3Lift₁_apply_of_not_dvd hM hndvd
  obtain ⟨e₂, he₂⟩ := level3Lift₂_apply_of_not_dvd hM hndvd
  have hL1_00 : level3Lift₁ M hM 0 0 = 3 * a' - M 1 0 := by rw [e₁, ha']
  have hL1_01 : level3Lift₁ M hM 0 1 = s - d' - a' := by
    rw [he₁.1, ha', hd', hb_eq]
    rw [show 3 * s - M 1 0 - 3 * d' - 3 * a' + M 1 0 = 3 * (s - d' - a') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hL1_10 : level3Lift₁ M hM 1 0 = 3 * M 1 0 := he₁.2.1
  have hL1_11 : level3Lift₁ M hM 1 1 = 3 * d' - M 1 0 := by rw [he₁.2.2, hd']
  have hL2_00 : level3Lift₂ M hM 0 0 = 3 * a' + M 1 0 := by rw [e₂, ha']
  have hL2_01 : level3Lift₂ M hM 0 1 = s + d' + a' := by
    rw [he₂.1, ha', hd', hb_eq]
    rw [show 3 * s - M 1 0 + 3 * d' + 3 * a' + M 1 0 = 3 * (s + d' + a') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hL2_10 : level3Lift₂ M hM 1 0 = 3 * M 1 0 := he₂.2.1
  have hL2_11 : level3Lift₂ M hM 1 1 = 3 * d' + M 1 0 := by rw [he₂.2.2, hd']
  have hc_ne : M 1 0 ≠ 0 := by
    intro h0
    rw [h0] at hc
    exact (by decide : ¬Odd (0 : ℤ)) hc
  have hcnat_ne : (M 1 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc_ne
  have hjac :
      jacobiStar (M 1 1 - M 1 0) (3 * M 1 0) * jacobiStar (M 1 1 + M 1 0) (3 * M 1 0) = -1 := by
    rw [jacobiStar_def, jacobiStar_def, ← jacobiSym.mul_left]
    have hnat_mul : (3 * M 1 0).natAbs = 3 * (M 1 0).natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [hnat_mul, jacobiSym.mul_right' _ (by decide) hcnat_ne]
    have hmod3 : ((M 1 1 - M 1 0) * (M 1 1 + M 1 0)) % (3 : ℕ) = (-1 : ℤ) % (3 : ℕ) := by
      rw [hd']
      have hc3 : M 1 0 % 3 = 1 ∨ M 1 0 % 3 = 2 := by omega
      rcases hc3 with h1 | h2
      · have h3 : (3 * d' - M 1 0) * (3 * d' + M 1 0) =
            3 * (3 * d' ^ 2 - (M 1 0 / 3) * (3 * (M 1 0 / 3) + 2)) - 1 := by
          have hc' : M 1 0 = 3 * (M 1 0 / 3) + 1 := by omega
          nth_rw 1 2 [hc']; ring
        omega
      · have h3 : (3 * d' - M 1 0) * (3 * d' + M 1 0) =
            3 * (3 * d' ^ 2 - (M 1 0 / 3 + 1) * (3 * (M 1 0 / 3) + 1)) - 1 := by
          have hc' : M 1 0 = 3 * (M 1 0 / 3) + 2 := by omega
          nth_rw 1 2 [hc']; ring
        omega
    have hj3 : jacobiSym ((M 1 1 - M 1 0) * (M 1 1 + M 1 0)) 3 = -1 := by
      rw [jacobiSym.mod_left' hmod3, jacobiSym_neg_one_three]
    have hmodc : ((M 1 1 - M 1 0) * (M 1 1 + M 1 0)) % ((M 1 0).natAbs : ℤ) =
        (M 1 1 ^ 2) % ((M 1 0).natAbs : ℤ) := by
      rw [show (M 1 1 - M 1 0) * (M 1 1 + M 1 0) = M 1 1 ^ 2 - M 1 0 ^ 2 by ring]
      have hdvd_c2 : ((M 1 0).natAbs : ℤ) ∣ M 1 1 ^ 2 - M 1 0 ^ 2 - M 1 1 ^ 2 :=
        dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) ⟨-M 1 0, by ring⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_c2)
    have hcop_dc : IsCoprime (M 1 1) (M 1 0) := ⟨M 0 0, -M 0 1, by
      have hdet := SL_det_entries M; linarith⟩
    have hjc : jacobiSym ((M 1 1 - M 1 0) * (M 1 1 + M 1 0)) (M 1 0).natAbs = 1 := by
      rw [jacobiSym.mod_left' hmodc]
      exact jacobiSym.sq_one' (gcd_natAbs_eq_one_of_isCoprime hcop_dc)
    rw [hj3, hjc]; norm_num
  rw [nuF_of_mem hM, ModularForm.etaMultiplier_def, ModularForm.etaMultiplier_def,
    hL1_10, hL2_10]
  simp only [hodd3c, ↓reduceIte]
  rw [he₁.2.2, he₂.2.2]
  have hjacC :
      (jacobiStar (M 1 1 - M 1 0) (3 * M 1 0) : ℂ) *
        (jacobiStar (M 1 1 + M 1 0) (3 * M 1 0) : ℂ) = -1 := by
    exact_mod_cast hjac
  have hneg1 : (-1 : ℂ) = Complex.exp (π * I / 12 * ((12 : ℤ) : ℂ)) := by
    rw [show (π : ℂ) * I / 12 * ((12 : ℤ) : ℂ) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [mul_mul_mul_comm (jacobiStar (M 1 1 - M 1 0) (3 * M 1 0) : ℂ), hjacC, hneg1,
    ← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← Int.cast_add,
    ← mul_add, ← Int.cast_add]
  have hrhs :
      Complex.exp (π * I / 6 *
          (3 * ((M 1 0 : ℂ) + 2) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 3)) =
        Complex.exp (π * I / 12 *
          ((6 * M 1 0 + 12 + 2 * (a' + d') * M 1 0 : ℤ) : ℂ)) := by
    congr 1
    have haC : (M 0 0 : ℂ) = 3 * a' := by exact_mod_cast ha'
    have hdC : (M 1 1 : ℂ) = 3 * d' := by exact_mod_cast hd'
    rw [haC, hdC]
    push_cast
    ring
  rw [hrhs, hL1_00, hL1_01, hL2_00, hL2_01, hd']
  refine exp_pi_I_div_12_mul_int_eq ?_
  have hc8 : (8 : ℤ) ∣ M 1 0 ^ 2 - 1 := dvd_eight_sq_sub_one_of_odd hc
  obtain ⟨t, ht⟩ := hc8
  have ht9 : (3 * M 1 0) ^ 2 - 1 = 72 * t + 8 := by linear_combination 9 * ht
  refine ⟨-M 1 0 - 2 * s * d' -
    3 * t * ((s - d' - a') * (3 * d' - M 1 0) + (s + d' + a') * (3 * d' + M 1 0)), ?_⟩
  rw [ht9]
  ring

/-- Explicit value `nuF ModularGroup.S = -I` at `S = [[0, -1], [1, 0]]`. -/
@[simp]
theorem nuF_S : nuF ModularGroup.S = -I := by
  have hS := nuF_of_lambdaHom_pm_S_odd (S_mem_gammaThetaLevel 3) (Or.inl rfl)
    (by simp [ModularGroup.coe_S])
  rw [hS]
  have harg : (π : ℂ) * I / 6 *
      (3 * ((ModularGroup.S 1 0 : ℂ) + 2) +
        ((ModularGroup.S 0 0 + ModularGroup.S 1 1) * ModularGroup.S 1 0 : ℂ) / 3) =
      -π / 2 * I + (1 : ℤ) * (2 * π * I) := by
    simp only [ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_neg_pi_div_two_mul_I]

private lemma odd_one_one_of_even_one_zero {M : SL(2, ℤ)} (hc : Even (M 1 0)) :
    Odd (M 1 1) := by
  have hdet := SL_det_entries M
  obtain ⟨k, hk⟩ := hc
  rcases Int.even_or_odd (M 1 1) with ⟨l, hl⟩ | hd
  · exfalso
    have h2 : (2 : ℤ) ∣ 1 := ⟨M 0 0 * l - M 0 1 * k, by
      linear_combination -hdet + M 0 0 * hl - M 0 1 * hk⟩
    omega
  · exact hd

private lemma mul_S_entries (M : SL(2, ℤ)) :
    (M * ModularGroup.S) 0 0 = M 0 1 ∧ (M * ModularGroup.S) 0 1 = -M 0 0 ∧
      (M * ModularGroup.S) 1 0 = M 1 1 ∧ (M * ModularGroup.S) 1 1 = -M 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

/-- Explicit formula for `nuF M` when `M ∈ gammaThetaLevel 3`, `lambdaHom 3 M = ±1`, and
`Even (M 1 0)`. -/
theorem nuF_of_lambdaHom_pm_one_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) (hc : Even (M 1 0)) :
    nuF M = Complex.exp (π * I / 6 *
      (3 * ((M 1 1 : ℂ) - 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 3)) := by
  have hS : ModularGroup.S ∈ gammaThetaLevel 3 := S_mem_gammaThetaLevel 3
  have hMS : M * ModularGroup.S ∈ gammaThetaLevel 3 := (gammaThetaLevel 3).mul_mem hM hS
  have hlamMS : lambdaHom 3 (M * ModularGroup.S) = lambdaHom 3 ModularGroup.S ∨
      lambdaHom 3 (M * ModularGroup.S) = -(lambdaHom 3 ModularGroup.S) := by
    rw [map_mul]
    rcases hlam with h | h
    · left; rw [h, one_mul]
    · right; rw [h, neg_one_mul]
  obtain ⟨h00, _, h10, h11⟩ := mul_S_entries M
  have hd : Odd ((M * ModularGroup.S) 1 0) := by
    rw [h10]
    exact odd_one_one_of_even_one_zero hc
  have hnuMS := nuF_of_lambdaHom_pm_S_odd hMS hlamMS hd
  have hnuM : nuF M = I * nuF (M * ModularGroup.S) := by
    rw [nuF_mul hM hS, nuF_S]
    calc nuF M
      _ = nuF M * ((-I) * I) := by simp
      _ = I * (nuF M * (-I)) := by ring
  rw [hnuM, hnuMS, h00, h10, h11]
  have hI : I = Complex.exp (π * I / 6 * 3) := by
    rw [show (π : ℂ) * I / 6 * 3 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  nth_rw 1 [hI]
  rw [← Complex.exp_add]
  have hexp :
      π * I / 6 * 3 +
          π * I / 6 * (3 * ((M 1 1 : ℂ) + 2) + ((M 0 1 + (-M 1 0 : ℤ)) * M 1 1 : ℂ) / 3) =
        π * I / 6 * (3 * ((M 1 1 : ℂ) - 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 3) +
          2 * π * I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Explicit formula for `nuF M` when `M ∈ gammaThetaLevel 3`,
`lambdaHom 3 M = ±lambdaHom 3 ModularGroup.S`, and `Even (M 1 0)`. -/
theorem nuF_of_lambdaHom_pm_S_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
      lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) (hc : Even (M 1 0)) :
    nuF M = Complex.exp (π * I / 6 *
      (3 * ((M 1 1 : ℂ) + 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 3 +
        4 * (M 0 0 * M 1 0 : ℂ) / 3)) := by
  have hS : ModularGroup.S ∈ gammaThetaLevel 3 := S_mem_gammaThetaLevel 3
  have hMS : M * ModularGroup.S ∈ gammaThetaLevel 3 := (gammaThetaLevel 3).mul_mem hM hS
  have hSS : ModularGroup.S * ModularGroup.S = (-1 : SL(2, ℤ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hlamMS : lambdaHom 3 (M * ModularGroup.S) = 1 ∨
      lambdaHom 3 (M * ModularGroup.S) = -1 := by
    rw [map_mul]
    have hlamSS : lambdaHom 3 ModularGroup.S * lambdaHom 3 ModularGroup.S = -1 := by
      rw [← map_mul, hSS]
      simp
    rcases hlam with h | h
    · right; rw [h, hlamSS]
    · left; rw [h, neg_mul, hlamSS, neg_neg]
  obtain ⟨h00, h01, h10, h11⟩ := mul_S_entries M
  have hd : Odd ((M * ModularGroup.S) 1 0) := by
    rw [h10]
    exact odd_one_one_of_even_one_zero hc
  have hnuMS := nuF_of_lambdaHom_pm_one_odd hMS hlamMS hd
  have hnuM : nuF M = I * nuF (M * ModularGroup.S) := by
    rw [nuF_mul hM hS, nuF_S]
    calc nuF M
      _ = nuF M * ((-I) * I) := by simp
      _ = I * (nuF M * (-I)) := by ring
  rw [hnuM, hnuMS, h00, h01, h10, h11]
  have hI : I = Complex.exp (π * I / 6 * 3) := by
    rw [show (π : ℂ) * I / 6 * 3 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  nth_rw 1 [hI]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end ExplicitMultiplier

/-! ### 5. Summary and Integer Exponent `fExponent` -/

section ExponentSummary

/-- Integer exponent function `f(M)` for `M ∈ gammaThetaLevel 3`, satisfying
`nuF M = Complex.exp (π * I / 6 * (fExponent M : ℂ))`. -/
def fExponent (M : SL(2, ℤ)) : ℤ :=
  if (3 : ℤ) ∣ M 1 0 then
    if Odd (M 1 0) then 3 * M 1 0 + ((M 0 0 + M 1 1) * M 1 0) / 3 + (4 * M 0 1 * M 1 1) / 3
    else 3 * (M 1 1 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 3
  else
    if Odd (M 1 0) then 3 * (M 1 0 + 2) + ((M 0 0 + M 1 1) * M 1 0) / 3
    else 3 * (M 1 1 + 1) + ((M 0 1 - M 1 0) * M 1 1) / 3 + (4 * M 0 0 * M 1 0) / 3

/-- Defining formula for `fExponent`. -/
theorem fExponent_def (M : SL(2, ℤ)) :
    fExponent M =
      if (3 : ℤ) ∣ M 1 0 then
        if Odd (M 1 0) then 3 * M 1 0 + ((M 0 0 + M 1 1) * M 1 0) / 3 + (4 * M 0 1 * M 1 1) / 3
        else 3 * (M 1 1 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 3
      else
        if Odd (M 1 0) then 3 * (M 1 0 + 2) + ((M 0 0 + M 1 1) * M 1 0) / 3
        else 3 * (M 1 1 + 1) + ((M 0 1 - M 1 0) * M 1 1) / 3 + (4 * M 0 0 * M 1 0) / 3 := by
  rw [fExponent]

/-- For every `M ∈ gammaThetaLevel 3`, `3 ∣ (M 0 0 + M 1 1) * M 1 0`. -/
theorem dvd_three_add_diag_mul_one_zero {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    (3 : ℤ) ∣ (M 0 0 + M 1 1) * M 1 0 := by
  by_cases hc : (3 : ℤ) ∣ M 1 0
  · exact dvd_mul_of_dvd_right hc _
  · obtain ⟨h3a, h3d⟩ := dvd_three_diag_of_not_dvd_one_zero hM hc
    exact dvd_mul_of_dvd_left (dvd_add h3a h3d) _

/-- For `M ∈ gammaThetaLevel 3` with `3 ∣ M 1 0`, `3 ∣ 4 * M 0 1 * M 1 1`. -/
theorem dvd_three_four_zero_one_mul_one_one {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : (3 : ℤ) ∣ M 1 0) :
    (3 : ℤ) ∣ 4 * M 0 1 * M 1 1 := by
  have hb : (3 : ℤ) ∣ M 0 1 := dvd_three_zero_one_of_dvd_one_zero hM hc
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hb _) _

/-- For every `M ∈ gammaThetaLevel 3`, `3 ∣ (M 0 1 - M 1 0) * M 1 1`. -/
theorem dvd_three_offdiag_sub_mul_one_one {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    (3 : ℤ) ∣ (M 0 1 - M 1 0) * M 1 1 := by
  by_cases hc : (3 : ℤ) ∣ M 1 0
  · have hb : (3 : ℤ) ∣ M 0 1 := dvd_three_zero_one_of_dvd_one_zero hM hc
    exact dvd_mul_of_dvd_left (dvd_sub hb hc) _
  · obtain ⟨_, h3d⟩ := dvd_three_diag_of_not_dvd_one_zero hM hc
    exact dvd_mul_of_dvd_right h3d _

/-- For `M ∈ gammaThetaLevel 3` with `¬(3 ∣ M 1 0)`, `3 ∣ 4 * M 0 0 * M 1 0`. -/
theorem dvd_three_four_zero_zero_mul_one_zero {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hc : ¬(3 : ℤ) ∣ M 1 0) :
    (3 : ℤ) ∣ 4 * M 0 0 * M 1 0 := by
  obtain ⟨h3a, _⟩ := dvd_three_diag_of_not_dvd_one_zero hM hc
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3a _) _

/-- Evaluation of `fExponent` when `3 ∣ M 1 0` and `Odd (M 1 0)`. -/
theorem fExponent_of_dvd_odd {M : SL(2, ℤ)} (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    fExponent M = 3 * M 1 0 + ((M 0 0 + M 1 1) * M 1 0) / 3 + (4 * M 0 1 * M 1 1) / 3 := by
  rw [fExponent_def]
  simp [hdvd, hc]

/-- Evaluation of `fExponent` when `3 ∣ M 1 0` and `Even (M 1 0)`. -/
theorem fExponent_of_dvd_even {M : SL(2, ℤ)} (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    fExponent M = 3 * (M 1 1 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 3 := by
  rw [fExponent_def]; simp [hdvd, Int.not_odd_iff_even.mpr hc]

/-- Evaluation of `fExponent` when `¬(3 ∣ M 1 0)` and `Odd (M 1 0)`. -/
theorem fExponent_of_not_dvd_odd {M : SL(2, ℤ)} (hdvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    fExponent M = 3 * (M 1 0 + 2) + ((M 0 0 + M 1 1) * M 1 0) / 3 := by
  rw [fExponent_def]; simp [hdvd, hc]

/-- Evaluation of `fExponent` when `¬(3 ∣ M 1 0)` and `Even (M 1 0)`. -/
theorem fExponent_of_not_dvd_even {M : SL(2, ℤ)} (hdvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    fExponent M = 3 * (M 1 1 + 1) + ((M 0 1 - M 1 0) * M 1 1) / 3 + (4 * M 0 0 * M 1 0) / 3 := by
  rw [fExponent_def]; simp [hdvd, Int.not_odd_iff_even.mpr hc]

/-- `fExponent 1 = 0`. -/
@[simp] theorem fExponent_one : fExponent 1 = 0 := by
  rw [fExponent_of_dvd_even (by simp) (by simp)]; simp

/-- `fExponent ModularGroup.S = 9`. -/
@[simp] theorem fExponent_S : fExponent ModularGroup.S = 9 := by
  rw [fExponent_of_not_dvd_odd (by simp [ModularGroup.coe_S]) (by simp [ModularGroup.coe_S])]
  simp [ModularGroup.coe_S]

/-- `fExponent (-1) = -6`. -/
@[simp] theorem fExponent_neg_one : fExponent (-1) = -6 := by
  rw [fExponent_of_dvd_even (by simp) (by simp)]; simp

/-- `fExponent (ModularGroup.T ^ (3 : ℤ)) = 1`. -/
theorem fExponent_T_pow_three : fExponent (ModularGroup.T ^ (3 : ℤ)) = 1 := by
  have h01 : (ModularGroup.T ^ (3 : ℤ)) 0 1 = 3 :=
    congrFun (congrFun (ModularGroup.coe_T_zpow 3) 0) 1
  have h10 : (ModularGroup.T ^ (3 : ℤ)) 1 0 = 0 :=
    congrFun (congrFun (ModularGroup.coe_T_zpow 3) 1) 0
  have h11 : (ModularGroup.T ^ (3 : ℤ)) 1 1 = 1 :=
    congrFun (congrFun (ModularGroup.coe_T_zpow 3) 1) 1
  rw [fExponent_of_dvd_even (by rw [h10]; simp) (by rw [h10]; simp), h01, h10, h11]; norm_num

private lemma cast_ediv_three_eq {n : ℤ} (hn : (3 : ℤ) ∣ n) : ((n / 3 : ℤ) : ℂ) = (n : ℂ) / 3 := by
  obtain ⟨q, rfl⟩ := hn; rw [Int.mul_ediv_cancel_left _ (by decide)]; push_cast; ring

/-- Summary formula for `nuF`: for every `M ∈ gammaThetaLevel 3`,
`nuF M = Complex.exp (π * I / 6 * (fExponent M : ℂ))`. -/
theorem nuF_eq_exp_fExponent {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    nuF M = Complex.exp (π * I / 6 * (fExponent M : ℂ)) := by
  by_cases hdvd : (3 : ℤ) ∣ M 1 0
  · have hlam := (dvd_three_one_zero_iff_lambdaHom_pm_one hM).mp hdvd
    rcases Int.even_or_odd (M 1 0) with hc | hc
    · rw [nuF_of_lambdaHom_pm_one_even hM hlam hc, fExponent_of_dvd_even hdvd hc]
      congr 2; push_cast
      rw [cast_ediv_three_eq (dvd_three_offdiag_sub_mul_one_one hM)]; push_cast; ring
    · rw [nuF_of_lambdaHom_pm_one_odd hM hlam hc, fExponent_of_dvd_odd hdvd hc]
      congr 2; push_cast
      rw [cast_ediv_three_eq (dvd_three_add_diag_mul_one_zero hM),
        cast_ediv_three_eq (dvd_three_four_zero_one_mul_one_one hM hdvd)]; push_cast; ring
  · have hlam := (not_dvd_three_one_zero_iff_lambdaHom_pm_S hM).mp hdvd
    rcases Int.even_or_odd (M 1 0) with hc | hc
    · rw [nuF_of_lambdaHom_pm_S_even hM hlam hc, fExponent_of_not_dvd_even hdvd hc]
      congr 2; push_cast
      rw [cast_ediv_three_eq (dvd_three_offdiag_sub_mul_one_one hM),
        cast_ediv_three_eq (dvd_three_four_zero_zero_mul_one_zero hM hdvd)]; push_cast; ring
    · rw [nuF_of_lambdaHom_pm_S_odd hM hlam hc, fExponent_of_not_dvd_odd hdvd hc]
      congr 2; push_cast
      rw [cast_ediv_three_eq (dvd_three_add_diag_mul_one_zero hM)]; push_cast; ring

/-- Evaluation of `nuF (-1) = -1`. -/
@[simp]
theorem nuF_neg_one : nuF (-1) = -1 := by
  rw [nuF_eq_exp_fExponent (neg_one_mem_gammaThetaLevel 3), fExponent_neg_one]
  rw [show (π : ℂ) * I / 6 * ((-6 : ℤ) : ℂ) = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Evaluation of `nuF (ModularGroup.T ^ (3 : ℤ)) = exp (π * I / 6)`. -/
theorem nuF_T_pow_three : nuF (ModularGroup.T ^ (3 : ℤ)) = Complex.exp (π * I / 6) := by
  have hmem : ModularGroup.T ^ (3 : ℤ) ∈ gammaThetaLevel 3 :=
    T_zpow_mem_gammaThetaLevel_iff.mpr dvd_rfl
  rw [nuF_eq_exp_fExponent hmem, fExponent_T_pow_three]
  simp

/-- Integer-power formula for `nuF`: for any `k : ℤ` and `M ∈ gammaThetaLevel 3`,
`nuF M ^ k = Complex.exp (π * I * k / 6 * (fExponent M : ℂ))`. -/
theorem nuFPow_eq_exp_fExponent (k : ℤ) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    nuF M ^ k = Complex.exp (π * I * k / 6 * (fExponent M : ℂ)) := by
  rw [nuF_eq_exp_fExponent hM, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Every `nuF M` is a `12`-th root of unity. -/
@[simp]
theorem nuF_pow_twelve (M : SL(2, ℤ)) : nuF M ^ 12 = 1 := by
  by_cases hM : M ∈ gammaThetaLevel 3
  · rw [← zpow_natCast, nuFPow_eq_exp_fExponent ((12 : ℕ) : ℤ) hM]
    have harg : (π : ℂ) * I * (((12 : ℕ) : ℤ) : ℂ) / 6 * (fExponent M : ℂ) =
        (fExponent M : ℤ) * (2 * π * I) := by
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · rw [nuF_def]
    split_ifs
    norm_num

/-- Weight-`k` modular transformation law for integer powers `etaPairLevel3 ^ k` under
`gammaThetaLevel 3`. -/
theorem etaPairLevel3_zpow_smul (k : ℤ) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) (τ : ℍ) :
    etaPairLevel3 (M • τ) ^ k =
      nuF M ^ k * UpperHalfPlane.denom M τ ^ k * etaPairLevel3 τ ^ k := by
  rw [etaPairLevel3_smul hM τ, mul_zpow, mul_zpow]

end ExponentSummary

/-! ### 6. Four-Case Summary, Slash-Invariant Powers, and Kernel Congruence Subgroups -/

section SlashInvariantAndKernels

/-- Four-case summary theorem for the multiplier `nuF` on `gammaThetaLevel 3`. -/
theorem nuF_summary {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ((lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) → Odd (M 1 0) →
      nuF M = Complex.exp (π * I / 6 *
        (3 * (M 1 0 : ℂ) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 3 +
          4 * (M 0 1 * M 1 1 : ℂ) / 3))) ∧
    ((lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) → Even (M 1 0) →
      nuF M = Complex.exp (π * I / 6 *
        (3 * ((M 1 1 : ℂ) - 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 3))) ∧
    ((lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
        lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) → Odd (M 1 0) →
      nuF M = Complex.exp (π * I / 6 *
        (3 * ((M 1 0 : ℂ) + 2) + ((M 0 0 + M 1 1) * M 1 0 : ℂ) / 3))) ∧
    ((lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
        lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) → Even (M 1 0) →
      nuF M = Complex.exp (π * I / 6 *
        (3 * ((M 1 1 : ℂ) + 1) + ((M 0 1 - M 1 0) * M 1 1 : ℂ) / 3 +
          4 * (M 0 0 * M 1 0 : ℂ) / 3))) :=
  ⟨nuF_of_lambdaHom_pm_one_odd hM, nuF_of_lambdaHom_pm_one_even hM,
    nuF_of_lambdaHom_pm_S_odd hM, nuF_of_lambdaHom_pm_S_even hM⟩

/-- Evaluation of `fExponent` when `M ∈ gammaThetaLevel 3`, `lambdaHom 3 M = ±1`, and
`Odd (M 1 0)`. -/
theorem fExponent_of_lambdaHom_pm_one_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) (hc : Odd (M 1 0)) :
    fExponent M = 3 * M 1 0 + ((M 0 0 + M 1 1) * M 1 0) / 3 + (4 * M 0 1 * M 1 1) / 3 :=
  fExponent_of_dvd_odd ((dvd_three_one_zero_iff_lambdaHom_pm_one hM).mpr hlam) hc

/-- Evaluation of `fExponent` when `M ∈ gammaThetaLevel 3`, `lambdaHom 3 M = ±1`, and
`Even (M 1 0)`. -/
theorem fExponent_of_lambdaHom_pm_one_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) (hc : Even (M 1 0)) :
    fExponent M = 3 * (M 1 1 - 1) + ((M 0 1 - M 1 0) * M 1 1) / 3 :=
  fExponent_of_dvd_even ((dvd_three_one_zero_iff_lambdaHom_pm_one hM).mpr hlam) hc

/-- Evaluation of `fExponent` when `M ∈ gammaThetaLevel 3`,
`lambdaHom 3 M = ±lambdaHom 3 ModularGroup.S`, and `Odd (M 1 0)`. -/
theorem fExponent_of_lambdaHom_pm_S_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
      lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) (hc : Odd (M 1 0)) :
    fExponent M = 3 * (M 1 0 + 2) + ((M 0 0 + M 1 1) * M 1 0) / 3 :=
  fExponent_of_not_dvd_odd ((not_dvd_three_one_zero_iff_lambdaHom_pm_S hM).mpr hlam) hc

/-- Evaluation of `fExponent` when `M ∈ gammaThetaLevel 3`,
`lambdaHom 3 M = ±lambdaHom 3 ModularGroup.S`, and `Even (M 1 0)`. -/
theorem fExponent_of_lambdaHom_pm_S_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hlam : lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
      lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) (hc : Even (M 1 0)) :
    fExponent M = 3 * (M 1 1 + 1) + ((M 0 1 - M 1 0) * M 1 1) / 3 + (4 * M 0 0 * M 1 0) / 3 :=
  fExponent_of_not_dvd_even ((not_dvd_three_one_zero_iff_lambdaHom_pm_S hM).mpr hlam) hc

/-- Non-vacuity witness for the branch `lambdaHom 3 M = ±1` and `Odd (M 1 0)`. -/
theorem nuF_of_lambdaHom_pm_one_odd_witness :
    ∃ M : SL(2, ℤ), M ∈ gammaThetaLevel 3 ∧
      (lambdaHom 3 M = 1 ∨ lambdaHom 3 M = -1) ∧ Odd (M 1 0) := by
  let M : SL(2, ℤ) := ⟨!![2, -3; -3, 5], by decide⟩
  have hlam : lambdaHom 3 M = -1 :=
    lambdaHom_eq_neg_one_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨M, mem_gammaThetaLevel_three_iff_lambdaHom.mpr (Or.inr (Or.inl hlam)),
    Or.inr hlam, ⟨-2, by decide⟩⟩

/-- Non-vacuity witness for the branch `lambdaHom 3 M = ±lambdaHom 3 ModularGroup.S` and
`Even (M 1 0)`. -/
theorem nuF_of_lambdaHom_pm_S_even_witness :
    ∃ M : SL(2, ℤ), M ∈ gammaThetaLevel 3 ∧
      (lambdaHom 3 M = lambdaHom 3 ModularGroup.S ∨
        lambdaHom 3 M = -(lambdaHom 3 ModularGroup.S)) ∧ Even (M 1 0) := by
  let M : SL(2, ℤ) := ⟨!![3, 5; -2, -3], by decide⟩
  have hlam : lambdaHom 3 M = lambdaHom 3 ModularGroup.S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [coe_lambdaHom, ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one] <;> decide
  exact ⟨M, mem_gammaThetaLevel_three_iff_lambdaHom.mpr (Or.inr (Or.inr (Or.inl hlam))),
    Or.inl hlam, ⟨-1, by decide⟩⟩

/-- Weight-`k` slash invariance of `etaPairLevel3 ^ k` under any `M ∈ gammaThetaLevel 3`
satisfying `nuF M ^ k = 1`. -/
theorem etaPairLevel3_zpow_slash_of_nuF_eq_one {k : ℤ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaThetaLevel 3) (hnu : nuF M ^ k = 1) :
    (fun τ ↦ etaPairLevel3 τ ^ k) ∣[k] SpecialLinearGroup.mapGL ℝ M =
      fun τ ↦ etaPairLevel3 τ ^ k := by
  change (fun τ ↦ etaPairLevel3 τ ^ k) ∣[k] (M : GL (Fin 2) ℝ) = _
  rw [← ModularForm.SL_slash]
  funext τ
  rw [ModularForm.SL_slash_apply, etaPairLevel3_zpow_smul k hM τ, hnu, one_mul, mul_right_comm,
    ← zpow_add₀ (UpperHalfPlane.denom_ne_zero M τ), add_neg_cancel, zpow_zero, one_mul]

/-- For any integer `m : ℤ`, `etaPairLevel3 ^ (12 * m)` is a slash-invariant form of weight
`12 * m` for `gammaThetaLevel 3`. -/
noncomputable def etaPairLevel3PowTwelveMulSlashInvariant (m : ℤ) :
    SlashInvariantForm ((gammaThetaLevel 3).map (SpecialLinearGroup.mapGL ℝ)) (12 * m) where
  toFun τ := etaPairLevel3 τ ^ (12 * m)
  slash_action_eq' := by
    rintro _ ⟨M, hM, rfl⟩
    exact etaPairLevel3_zpow_slash_of_nuF_eq_one hM (by rw [_root_.zpow_mul]; simp)

/-- Evaluation of `etaPairLevel3PowTwelveMulSlashInvariant` on `ℍ`. -/
@[simp] theorem coe_etaPairLevel3PowTwelveMulSlashInvariant (m : ℤ) (τ : ℍ) :
    etaPairLevel3PowTwelveMulSlashInvariant m τ = etaPairLevel3 τ ^ (12 * m) := by
  simp [etaPairLevel3PowTwelveMulSlashInvariant]

/-- `etaPairLevel3 ^ 12` packaged as a weight-`12` slash-invariant form for
`gammaThetaLevel 3`. -/
noncomputable def etaPairLevel3PowTwelveSlashInvariant :
    SlashInvariantForm ((gammaThetaLevel 3).map (SpecialLinearGroup.mapGL ℝ)) 12 where
  toFun τ := etaPairLevel3 τ ^ 12
  slash_action_eq' := by
    rintro _ ⟨M, hM, rfl⟩
    have h12 : (fun τ ↦ etaPairLevel3 τ ^ (12 : ℤ)) = fun τ ↦ etaPairLevel3 τ ^ 12 :=
      funext fun τ ↦ zpow_natCast _ 12
    rw [← h12]; exact etaPairLevel3_zpow_slash_of_nuF_eq_one hM (by simp)

/-- Evaluation of `etaPairLevel3PowTwelveSlashInvariant` on `ℍ`. -/
@[simp] theorem coe_etaPairLevel3PowTwelveSlashInvariant (τ : ℍ) :
    etaPairLevel3PowTwelveSlashInvariant τ = etaPairLevel3 τ ^ 12 := by
  simp [etaPairLevel3PowTwelveSlashInvariant]

/-- Non-vanishing witness `etaPairLevel3PowTwelveSlashInvariant UpperHalfPlane.I ≠ 0`. -/
theorem etaPairLevel3PowTwelveSlashInvariant_ne_zero :
    etaPairLevel3PowTwelveSlashInvariant UpperHalfPlane.I ≠ 0 := by
  rw [coe_etaPairLevel3PowTwelveSlashInvariant]
  exact pow_ne_zero 12 (etaPairLevel3_ne_zero UpperHalfPlane.I)

end SlashInvariantAndKernels

end Papers.arxiv_2602_22471

end
