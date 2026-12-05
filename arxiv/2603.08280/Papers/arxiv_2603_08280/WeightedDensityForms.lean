module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280, https://arxiv.org/abs/2603.08280v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.NumberTheory.ModularForms.SlashInvariantForms

/-!
# Weighted Densities vs. Modular Forms

Formalization of Section 1 (`\label{Intro}`, eqs. `\eqref{vvol1}`, `\eqref{1}`, `\eqref{confuse}`,
`\eqref{lf}`, `\eqref{wden}`, `\eqref{2prob}`, `\eqref{2probl}`, `\eqref{dim}`) of V. Bovdi and
D. Leites, *Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension
$1\vert 1$* (`arXiv:2603.08280`), proved under standard Lean axioms.

## Main declarations

- `mobiusTransform`, `mobiusTransform_denom_mul`, `mobiusTransform_mul`,
  `hasDerivAt_mobiusTransform`, `deriv_mobiusTransform`: linear fractional coordinate changes
  $\tilde{z} = (az+b)/(cz+d)$ under $\mathrm{SL}(2; K)$, guarded composition and denominator
  cocycles, and the Jacobian derivative $\partial\tilde{z}/\partial z = (cz+d)^{-2}$.
- `weightedDensityAct`, `weightedDensityAct_mul`, `weightedHalfDensityAct`,
  `weightedHalfDensityAct_two_mul`, `weightedHalfDensityAct_neg`: contravariant $\mathrm{SL}(2; K)$
  transformation laws for integer-weight densities $f(z)\,(dz)^w$ and half-integer-weight
  densities $f(z)\,(dz)^{m/2}$ (including $w = -k/2$ for all $k \in \mathbb{Z}$, even or odd).
- `IsWeightKModularLaw`, `isWeightKModularLaw_iff_slash_eq`, `isWeightKModularLaw_of_modularForm`,
  `upperHalfDensityAct`, `upperHalfHalfDensityAct`,
  `upperHalfHalfDensityAct_eq_of_isWeightKModularLaw`, `modular_vs_density_coord_change_ne`,
  `finrank_modularForm_levelOne`, `finrank_modularForm_levelOne_nat`: comparison of
  $\mathrm{SL}(2;\mathbb{Z})$-transformation laws for modular forms of weight $k$ and half-integer
  densities $\varphi\,\mathrm{vol}^{k/2}$ on the upper half-plane, a concrete witness separating
  modular automorphy multiplication from density coordinate change, and the level-$1$ dimension
  formula `\eqref{dim}` for `ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08280

open scoped MatrixGroups UpperHalfPlane ModularForm

/-! ### Section 1: Weighted Densities vs. Modular Forms (`\eqref{vvol1}`–`\eqref{2probl}`) -/

section LinearFractionalAndDensities

/-- Linear fractional transformation `z ↦ (a * z + b) / (c * z + d)` for `g ∈ SL(2, K)`. -/
def mobiusTransform {K : Type*} [Field K] (g : Matrix.SpecialLinearGroup (Fin 2) K) (z : K) : K :=
  (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)

theorem mobiusTransform_def {K : Type*} [Field K] (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (z : K) : mobiusTransform g z = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := rfl

@[simp]
theorem mobiusTransform_apply {K : Type*} [Field K] (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (z : K) : mobiusTransform g z = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := rfl

/-- Identity matrix `1 ∈ SL(2, K)` acts as the identity under `mobiusTransform`. -/
theorem mobiusTransform_one {K : Type*} [Field K] (z : K) :
    mobiusTransform (1 : Matrix.SpecialLinearGroup (Fin 2) K) z = z := by
  simp [mobiusTransform_apply]

/-- Automorphy-factor cocycle for `g₁, g₂ ∈ SL(2, K)` away from the pole of `g₂`:
`((g₁ * g₂) 1 0 * z + (g₁ * g₂) 1 1) =
(g₁ 1 0 * mobiusTransform g₂ z + g₁ 1 1) * (g₂ 1 0 * z + g₂ 1 1)`. -/
theorem mobiusTransform_denom_mul {K : Type*} [Field K]
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) {z : K}
    (hz₂ : g₂ 1 0 * z + g₂ 1 1 ≠ 0) :
    (g₁ * g₂) 1 0 * z + (g₁ * g₂) 1 1 =
      (g₁ 1 0 * mobiusTransform g₂ z + g₁ 1 1) * (g₂ 1 0 * z + g₂ 1 1) := by
  simp only [mobiusTransform_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue]
  field_simp
  ring

/-- Guarded group-action law for linear fractional transformations on `K`: away from the poles of
`g₂` and `g₁ * g₂` at `z`, `mobiusTransform (g₁ * g₂) z =
mobiusTransform g₁ (mobiusTransform g₂ z)`. -/
theorem mobiusTransform_mul {K : Type*} [Field K]
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) {z : K}
    (hz₂ : g₂ 1 0 * z + g₂ 1 1 ≠ 0)
    (hz₁₂ : (g₁ * g₂) 1 0 * z + (g₁ * g₂) 1 1 ≠ 0) :
    mobiusTransform (g₁ * g₂) z = mobiusTransform g₁ (mobiusTransform g₂ z) := by
  have hcoc := mobiusTransform_denom_mul g₁ g₂ hz₂
  have hz₁ : g₁ 1 0 * mobiusTransform g₂ z + g₁ 1 1 ≠ 0 :=
    left_ne_zero_of_mul (hcoc ▸ hz₁₂)
  rw [mobiusTransform_apply, mobiusTransform_apply, div_eq_div_iff hz₁₂ hz₁]
  have hnum : (g₁ * g₂) 0 0 * z + (g₁ * g₂) 0 1 =
      (g₁ 0 0 * mobiusTransform g₂ z + g₁ 0 1) * (g₂ 1 0 * z + g₂ 1 1) := by
    simp only [mobiusTransform_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue]
    field_simp
    ring
  rw [hcoc, hnum]
  ring

/-- Algebraic difference-quotient identity for `mobiusTransform g` using `det g = 1`. -/
theorem mobiusTransform_sub_eq {K : Type*} [Field K] (g : Matrix.SpecialLinearGroup (Fin 2) K)
    {z₁ z₂ : K} (hz₁ : g 1 0 * z₁ + g 1 1 ≠ 0) (hz₂ : g 1 0 * z₂ + g 1 1 ≠ 0) :
    mobiusTransform g z₁ - mobiusTransform g z₂ =
      (z₁ - z₂) / ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  simp only [mobiusTransform_apply]
  rw [div_sub_div _ _ hz₁ hz₂, div_eq_div_iff (mul_ne_zero hz₁ hz₂) (mul_ne_zero hz₁ hz₂)]
  calc
    ((g 0 0 * z₁ + g 0 1) * (g 1 0 * z₂ + g 1 1) -
        (g 1 0 * z₁ + g 1 1) * (g 0 0 * z₂ + g 0 1)) *
      ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1))
      = (g 0 0 * g 1 1 - g 0 1 * g 1 0) * (z₁ - z₂) *
          ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1)) := by ring
    _ = (z₁ - z₂) * ((g 1 0 * z₁ + g 1 1) * (g 1 0 * z₂ + g 1 1)) := by rw [hdet, one_mul]

/-- Jacobian derivative `∂(g • z)/∂z = (c * z + d)⁻²` for `g ∈ SL(2, K)`. -/
theorem hasDerivAt_mobiusTransform {K : Type*} [NontriviallyNormedField K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {z : K} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    HasDerivAt (mobiusTransform g) (((g 1 0 * z + g 1 1) ^ 2)⁻¹) z := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hnum : HasDerivAt (fun w : K ↦ g 0 0 * w + g 0 1) (g 0 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (g 0 0)).add_const (g 0 1)
  have hden : HasDerivAt (fun w : K ↦ g 1 0 * w + g 1 1) (g 1 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (g 1 0)).add_const (g 1 1)
  have hquot : HasDerivAt (mobiusTransform g)
      ((g 0 0 * (g 1 0 * z + g 1 1) - (g 0 0 * z + g 0 1) * g 1 0) /
        (g 1 0 * z + g 1 1) ^ 2) z := hnum.div hden hz
  have hval : (g 0 0 * (g 1 0 * z + g 1 1) - (g 0 0 * z + g 0 1) * g 1 0) /
      (g 1 0 * z + g 1 1) ^ 2 = ((g 1 0 * z + g 1 1) ^ 2)⁻¹ := by
    have htop : g 0 0 * (g 1 0 * z + g 1 1) - (g 0 0 * z + g 0 1) * g 1 0 = 1 := by
      linear_combination hdet
    rw [htop, one_div]
  rwa [hval] at hquot

/-- Derivative formula `deriv (mobiusTransform g) z = (c * z + d)⁻²`. -/
theorem deriv_mobiusTransform {K : Type*} [NontriviallyNormedField K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {z : K} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    deriv (mobiusTransform g) z = ((g 1 0 * z + g 1 1) ^ 2)⁻¹ :=
  (hasDerivAt_mobiusTransform g hz).deriv

/-- Action of `g ∈ SL(2, K)` on the coefficient of a weighted density `f(z) (dz)^w` of integer
weight `w`, transforming `(dz)^w` by `(∂(g • z)/∂z)^w = ((c * z + d)²)⁻¹ ^ w`. -/
def weightedDensityAct {K : Type*} [Field K] (w : ℤ) (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (f : K → K) (z : K) : K :=
  f (mobiusTransform g z) * (((g 1 0 * z + g 1 1) ^ 2)⁻¹) ^ w

theorem weightedDensityAct_def {K : Type*} [Field K] (w : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) :
    weightedDensityAct w g f z = f (mobiusTransform g z) * (((g 1 0 * z + g 1 1) ^ 2)⁻¹) ^ w :=
  rfl

/-- Explicit power formula `(g •_{den, w} f)(z) = f((az+b)/(cz+d)) * (cz + d)^(-2w)`. -/
theorem weightedDensityAct_eq_zpow {K : Type*} [Field K] (w : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) :
    weightedDensityAct w g f z = f (mobiusTransform g z) * (g 1 0 * z + g 1 1) ^ (-2 * w) := by
  rw [weightedDensityAct_def, inv_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
  congr 2; omega

/-- Identity element `1 ∈ SL(2, K)` acts trivially on integer-weight densities. -/
@[simp]
theorem weightedDensityAct_one {K : Type*} [Field K] (w : ℤ) (f : K → K) (z : K) :
    weightedDensityAct w (1 : Matrix.SpecialLinearGroup (Fin 2) K) f z = f z := by
  simp [weightedDensityAct_def]

/-- Guarded contravariant group-action cocycle for integer-weight densities under `SL(2, K)`:
pulling back along `g₁ * g₂` agrees with pulling back along `g₁` followed by `g₂`. -/
theorem weightedDensityAct_mul {K : Type*} [Field K] (w : ℤ)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) {z : K}
    (hz₂ : g₂ 1 0 * z + g₂ 1 1 ≠ 0)
    (hz₁₂ : (g₁ * g₂) 1 0 * z + (g₁ * g₂) 1 1 ≠ 0) :
    weightedDensityAct w (g₁ * g₂) f z =
      weightedDensityAct w g₂ (weightedDensityAct w g₁ f) z := by
  rw [weightedDensityAct_eq_zpow, weightedDensityAct_eq_zpow, weightedDensityAct_eq_zpow,
    mobiusTransform_mul g₁ g₂ hz₂ hz₁₂, mobiusTransform_denom_mul g₁ g₂ hz₂, mul_zpow, mul_assoc]

/-- Transformation law for densities of weight `-k / 2` (for even `k`): replacing `z ↦ g • z`
in `f(z) vol(z)^(-k/2)` multiplies `f(g • z)` by `(c * z + d)^k`. -/
theorem weightedDensityAct_neg_half_even {K : Type*} [Field K] {k : ℤ} (hk : Even k)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) :
    weightedDensityAct (-(k / 2)) g f z =
      f (mobiusTransform g z) * (g 1 0 * z + g 1 1) ^ k := by
  rw [weightedDensityAct_eq_zpow]
  obtain ⟨m, rfl⟩ := hk
  congr 2; omega

/-- Action of `g ∈ SL(2, K)` on the coefficient of a half-integer density `f(z) (dz)^(m/2)` of
weight `w = m / 2` (`m : ℤ`): `(g • f)(z) = f(g • z) * (c * z + d)^(-m)`. -/
def weightedHalfDensityAct {K : Type*} [Field K] (m : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) : K :=
  f (mobiusTransform g z) * (g 1 0 * z + g 1 1) ^ (-m)

theorem weightedHalfDensityAct_def {K : Type*} [Field K] (m : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) :
    weightedHalfDensityAct m g f z = f (mobiusTransform g z) * (g 1 0 * z + g 1 1) ^ (-m) :=
  rfl

/-- For even `m = 2 * w`, `weightedHalfDensityAct (2 * w)` coincides with `weightedDensityAct w`. -/
theorem weightedHalfDensityAct_two_mul {K : Type*} [Field K] (w : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) :
    weightedHalfDensityAct (2 * w) g f z = weightedDensityAct w g f z := by
  rw [weightedHalfDensityAct_def, weightedDensityAct_eq_zpow]
  congr 2; omega

/-- Unconditional half-density transformation law of weight `-k / 2` for all `k : ℤ` (even or
odd): replacing `z ↦ g • z` in `f(z) vol(z)^(-k/2)` yields `f(g • z) * (c * z + d)^k`. -/
theorem weightedHalfDensityAct_neg {K : Type*} [Field K] (k : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) (z : K) :
    weightedHalfDensityAct (-k) g f z =
      f (mobiusTransform g z) * (g 1 0 * z + g 1 1) ^ k := by
  rw [weightedHalfDensityAct_def, neg_neg]

/-- Guarded contravariant group-action cocycle for half-integer densities of any weight `m / 2`
(`m : ℤ`) under `SL(2, K)`. -/
theorem weightedHalfDensityAct_mul {K : Type*} [Field K] (m : ℤ)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) (f : K → K) {z : K}
    (hz₂ : g₂ 1 0 * z + g₂ 1 1 ≠ 0)
    (hz₁₂ : (g₁ * g₂) 1 0 * z + (g₁ * g₂) 1 1 ≠ 0) :
    weightedHalfDensityAct m (g₁ * g₂) f z =
      weightedHalfDensityAct m g₂ (weightedHalfDensityAct m g₁ f) z := by
  rw [weightedHalfDensityAct_def, weightedHalfDensityAct_def, weightedHalfDensityAct_def,
    mobiusTransform_mul g₁ g₂ hz₂ hz₁₂, mobiusTransform_denom_mul g₁ g₂ hz₂, mul_zpow, mul_assoc]

end LinearFractionalAndDensities

section ModularFormsVsDensities

/-- The `SL(2, ℤ)` weight-`k` automorphy law `φ(γ • τ) = φ(τ) * (c * τ + d)^k`. -/
def IsWeightKModularLaw (φ : ℍ → ℂ) (k : ℤ) : Prop :=
  ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ),
    φ (γ • τ) = φ τ * UpperHalfPlane.denom γ τ ^ k

theorem isWeightKModularLaw_def (φ : ℍ → ℂ) (k : ℤ) :
    IsWeightKModularLaw φ k =
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ),
        φ (γ • τ) = φ τ * UpperHalfPlane.denom γ τ ^ k) := rfl

/-- `IsWeightKModularLaw φ k` is equivalent to `SL(2, ℤ)`-invariance under the weight-`k` slash
action `φ ∣[k] γ = φ`. -/
theorem isWeightKModularLaw_iff_slash_eq (φ : ℍ → ℂ) (k : ℤ) :
    IsWeightKModularLaw φ k ↔ ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, φ ∣[k] γ = φ := by
  refine ⟨fun h γ ↦ funext fun τ ↦ ?_, fun h γ τ ↦ ?_⟩
  · rw [ModularForm.SL_slash_apply, h γ τ, mul_assoc,
      ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ),
      add_neg_cancel, zpow_zero, mul_one]
  · have hτ := congrFun (h γ) τ
    rw [ModularForm.SL_slash_apply] at hτ
    calc
      φ (γ • τ) = (φ (γ • τ) * UpperHalfPlane.denom γ τ ^ (-k)) * UpperHalfPlane.denom γ τ ^ k := by
        rw [mul_assoc, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), neg_add_cancel, zpow_zero,
          mul_one]
      _ = φ τ * UpperHalfPlane.denom γ τ ^ k := by rw [hτ]

/-- Every bundled slash-invariant form (hence every modular form) on `SL(2, ℤ)` satisfies
`IsWeightKModularLaw`. -/
theorem isWeightKModularLaw_of_slashInvariantFormClass {F : Type*} {k : ℤ} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) k] (f : F) :
    IsWeightKModularLaw (f : ℍ → ℂ) k := fun γ τ ↦ by
  rw [mul_comm]
  exact SlashInvariantForm.slash_action_eqn_SL'' f (Subgroup.mem_top γ) τ

/-- Every level-$1$ modular form
`f : ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k`
satisfies `IsWeightKModularLaw`. -/
theorem isWeightKModularLaw_of_modularForm {k : ℤ}
    (f : ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k) :
    IsWeightKModularLaw (f : ℍ → ℂ) k := fun γ τ ↦ by
  have : SlashInvariantFormClass
      (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k)
      (CongruenceSubgroup.Gamma 1) k :=
    CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  rw [mul_comm]
  exact SlashInvariantForm.slash_action_eqn_SL'' f (CongruenceSubgroup.mem_Gamma_one γ) τ

/-- Action of `γ ∈ SL(2, ℤ)` on the coefficient `φ` of a weighted density `φ(τ) (dτ)^w` of
integer weight `w` on the upper half-plane: `(γ •_{den, w} φ)(τ) = φ(γ • τ) * (c * τ + d)^(-2w)`. -/
noncomputable def upperHalfDensityAct (w : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : ℍ → ℂ) (τ : ℍ) : ℂ :=
  φ (γ • τ) * UpperHalfPlane.denom γ τ ^ (-2 * w)

theorem upperHalfDensityAct_def (w : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (φ : ℍ → ℂ)
    (τ : ℍ) : upperHalfDensityAct w γ φ τ = φ (γ • τ) * UpperHalfPlane.denom γ τ ^ (-2 * w) := rfl

/-- If `φ` satisfies the weight-`2w` modular transformation law, then the weighted density
`φ vol^w` (`= φ vol^(k/2)` for `k = 2w`) is `SL(2, ℤ)`-invariant. -/
theorem upperHalfDensityAct_eq_of_isWeightKModularLaw {w : ℤ} {φ : ℍ → ℂ}
    (hφ : IsWeightKModularLaw φ (2 * w)) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    upperHalfDensityAct w γ φ = φ := by
  funext τ
  rw [upperHalfDensityAct_def, hφ γ τ, mul_assoc, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ),
    show 2 * w + -2 * w = 0 by omega, zpow_zero, mul_one]

/-- Contrast between the modular-form and weighted-density transformation laws: a density
`f vol^(-w)` (weight `-k/2` with `k = 2w`) is `SL(2, ℤ)`-invariant iff `f` transforms with weight
`-2w` (`= -k`), opposite in sign to a weight-`k` modular form. -/
theorem upperHalfDensityAct_neg_invariant_iff (w : ℤ) (f : ℍ → ℂ) :
    (∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, upperHalfDensityAct (-w) γ f = f) ↔
      IsWeightKModularLaw f (-2 * w) := by
  refine ⟨fun h γ τ ↦ ?_, fun h γ ↦ funext fun τ ↦ ?_⟩
  · have hτ := congrFun (h γ) τ
    rw [upperHalfDensityAct_def, show -2 * -w = 2 * w by omega] at hτ
    calc
      f (γ • τ) = (f (γ • τ) * UpperHalfPlane.denom γ τ ^ (2 * w)) *
          UpperHalfPlane.denom γ τ ^ (-2 * w) := by
        rw [mul_assoc, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ),
          show 2 * w + -2 * w = 0 by omega, zpow_zero, mul_one]
      _ = f τ * UpperHalfPlane.denom γ τ ^ (-2 * w) := by rw [hτ]
  · rw [upperHalfDensityAct_def, show -2 * -w = 2 * w by omega, h γ τ, mul_assoc,
      ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), show -2 * w + 2 * w = 0 by omega,
      zpow_zero, mul_one]

/-- Action of `γ ∈ SL(2, ℤ)` on the coefficient `φ` of a half-integer density `φ(τ) vol^(k/2)`
of weight `k / 2` (`k : ℤ`) on the upper half-plane:
`upperHalfHalfDensityAct k γ φ τ = φ(γ • τ) * (c * τ + d)^(-k)`. -/
noncomputable def upperHalfHalfDensityAct (k : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : ℍ → ℂ) (τ : ℍ) : ℂ :=
  φ (γ • τ) * UpperHalfPlane.denom γ τ ^ (-k)

theorem upperHalfHalfDensityAct_def (k : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : ℍ → ℂ) (τ : ℍ) :
    upperHalfHalfDensityAct k γ φ τ = φ (γ • τ) * UpperHalfPlane.denom γ τ ^ (-k) := rfl

/-- For even weight `k = 2 * w`, `upperHalfHalfDensityAct (2 * w)` coincides with
`upperHalfDensityAct w`. -/
theorem upperHalfHalfDensityAct_two_mul (w : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : ℍ → ℂ) (τ : ℍ) :
    upperHalfHalfDensityAct (2 * w) γ φ τ = upperHalfDensityAct w γ φ τ := by
  rw [upperHalfHalfDensityAct_def, upperHalfDensityAct_def]
  congr 2; omega

/-- If `φ` satisfies the weight-`k` modular transformation law (`k : ℤ`, even or odd), then the
half-integer density `φ vol^(k/2)` is `SL(2, ℤ)`-invariant. -/
theorem upperHalfHalfDensityAct_eq_of_isWeightKModularLaw {k : ℤ} {φ : ℍ → ℂ}
    (hφ : IsWeightKModularLaw φ k) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    upperHalfHalfDensityAct k γ φ = φ := by
  funext τ
  rw [upperHalfHalfDensityAct_def, hφ γ τ, mul_assoc,
    ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), add_neg_cancel, zpow_zero, mul_one]

/-- For every `k : ℤ` (even or odd), a half-integer density `f vol^(-k/2)` is `SL(2, ℤ)`-invariant
if and only if `f` satisfies `IsWeightKModularLaw f (-k)`. -/
theorem upperHalfHalfDensityAct_neg_invariant_iff (k : ℤ) (f : ℍ → ℂ) :
    (∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, upperHalfHalfDensityAct (-k) γ f = f) ↔
      IsWeightKModularLaw f (-k) := by
  refine ⟨fun h γ τ ↦ ?_, fun h γ ↦ funext fun τ ↦ ?_⟩
  · have hτ := congrFun (h γ) τ
    rw [upperHalfHalfDensityAct_def, neg_neg] at hτ
    calc
      f (γ • τ) = (f (γ • τ) * UpperHalfPlane.denom γ τ ^ k) *
          UpperHalfPlane.denom γ τ ^ (-k) := by
        rw [mul_assoc, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), add_neg_cancel,
          zpow_zero, mul_one]
      _ = f τ * UpperHalfPlane.denom γ τ ^ (-k) := by rw [hτ]
  · rw [upperHalfHalfDensityAct_def, neg_neg, h γ τ, mul_assoc,
      ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), neg_add_cancel, zpow_zero, mul_one]

/-- Concrete separation between multiplying a holomorphic function on `ℍ` by the automorphy factor
`(c * τ + d)^k` and applying the coordinate change in the half-density coefficient: for
`φ τ = (τ : ℂ)` and the unit translation `ModularGroup.T ∈ SL(2, ℤ)`, the two operations differ at
every `τ : ℍ` and for every weight `k : ℤ`. -/
theorem modular_vs_density_coord_change_ne (k : ℤ) (τ : ℍ) :
    (τ : ℂ) * UpperHalfPlane.denom ModularGroup.T τ ^ k ≠
      ((ModularGroup.T • τ : ℍ) : ℂ) * UpperHalfPlane.denom ModularGroup.T τ ^ k ∧
    (fun z : ℍ ↦ (z : ℂ) * UpperHalfPlane.denom ModularGroup.T z ^ k) ≠
      upperHalfHalfDensityAct (-k) ModularGroup.T (fun z : ℍ ↦ (z : ℂ)) := by
  have hden : ∀ z : ℍ, UpperHalfPlane.denom ModularGroup.T z = 1 := fun z ↦ by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]
  have hsmul : ∀ z : ℍ, ((ModularGroup.T • z : ℍ) : ℂ) = 1 + (z : ℂ) := fun z ↦ by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    simp
  have hpt : (τ : ℂ) * UpperHalfPlane.denom ModularGroup.T τ ^ k ≠
      ((ModularGroup.T • τ : ℍ) : ℂ) * UpperHalfPlane.denom ModularGroup.T τ ^ k := by
    rw [hden τ, hsmul τ, one_zpow, mul_one, mul_one]
    intro h
    exact one_ne_zero (by linear_combination h.symm)
  refine ⟨hpt, fun hfun ↦ hpt ?_⟩
  have hτ := congrFun hfun τ
  rwa [upperHalfHalfDensityAct_def, neg_neg] at hτ

/-- Dimension formula (`\eqref{dim}`) for the space of level-$1$ modular forms of natural weight
`k : ℕ`: `0` when `Odd k`, `k / 12` when `Even k` and `k % 12 = 2`, and `k / 12 + 1` otherwise. -/
theorem finrank_modularForm_levelOne_nat (k : ℕ) :
    Module.finrank ℂ (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range (k : ℤ)) =
      if Odd k then 0 else if k % 12 = 2 then k / 12 else k / 12 + 1 := by
  have hfin : Module.finrank ℂ
      (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range (k : ℤ)) =
      Cardinal.toNat (Module.rank ℂ
        (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range (k : ℤ))) := rfl
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    rw [hfin, ModularForm.levelOne_odd_weight_rank_zero ((Int.odd_natCast k).mpr hodd),
      map_zero]
  · have heven : Even k := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte]
    rw [hfin, ModularForm.dimension_level_one k heven, Cardinal.toNat_natCast]
    simp only [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 2 < 12)]

/-- Dimension formula (`\eqref{dim}`) for the space of level-$1$ modular forms of integer weight
`k : ℤ`: `0` when `k < 0` or `Odd k`, `k.toNat / 12` when `0 ≤ k`, `Even k`, and `k % 12 = 2`,
and `k.toNat / 12 + 1` otherwise. -/
theorem finrank_modularForm_levelOne (k : ℤ) :
    Module.finrank ℂ (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k) =
      if k < 0 ∨ Odd k then 0
      else if k % 12 = 2 then k.toNat / 12 else k.toNat / 12 + 1 := by
  by_cases hneg : k < 0
  · have hfin : Module.finrank ℂ
        (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k) =
        Cardinal.toNat (Module.rank ℂ
          (ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range k)) := rfl
    simp only [hneg, true_or, ↓reduceIte]
    rw [hfin, ModularForm.levelOne_neg_weight_rank_zero hneg, map_zero]
  · lift k to ℕ using Int.not_lt.mp hneg
    have hk_nonneg : ¬((k : ℤ) < 0) := by omega
    have hodd_iff : Odd (k : ℤ) ↔ Odd k := Int.odd_natCast k
    have hmod_iff : (k : ℤ) % 12 = 2 ↔ k % 12 = 2 := by norm_cast
    simp only [hk_nonneg, false_or, hodd_iff, hmod_iff, Int.toNat_natCast]
    exact finrank_modularForm_levelOne_nat k

end ModularFormsVsDensities

end Papers.arxiv_2603_08280
