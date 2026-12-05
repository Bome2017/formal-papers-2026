module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BoundaryEquilibrium.Basic
public import PaperLib.Analysis.ODE.BoundaryEquilibrium.Linearized
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Papers.arxiv_2603_00779.SwitchingManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonsmooth Biochemical Ca²⁺–NO Dynamics: Boundary Equilibrium Bifurcations

This module formalizes Section 3.4 of Jaszczak-Dyka and Płociniczak (`arXiv:2603.00779v1`),
covering non-degenerate boundary equilibrium bifurcations for `fieldMinus` (`activePos = false`)
and `fieldPlus` (`activePos = true`), linearized Jacobian/parameter/jump derivative
identifications and branch bridges, linearized persistence versus non-smooth fold criteria, and the
complete four-regime `(β, γ)` equilibrium classification.

## Main declarations

1. **Boundary equilibrium bifurcations**:
   - `paramFieldMinus`, `paramFieldPlus`, `paramSwitchingFn`,
     `boundaryEquilibriumBifurcation_fieldMinus`,
     `boundaryEquilibriumBifurcation_fieldMinus_of_pos`,
     `boundaryEquilibriumBifurcation_fieldPlus`, and
     `boundaryEquilibriumBifurcation_fieldPlus_of_pos`.
2. **Linearized BEB matrices, derivative identifications, and branch bridges**:
   - `bebLinN`, `bebLinM`, `bebLinC`, `bebLinD`, `bebLinE`, `bebLinN_det`, `isUnit_bebLinN_det`,
     `bebLinN_inv_mulVec`, `bebLin_transversality`, `bebLin_bifurcationSign`, and
     `bebLinC_dotProduct_bebLinE`.
   - `bebLinN_fderiv_eq`, `bebLinN_fderiv_apply`, `bebLinM_deriv_eq`, `bebLinC_fderiv_eq`,
     `bebLinD_deriv_eq`, `bebLinE_sub_eq`, `linearizedRegularShift_bebLin_eq_eqMinus`,
     `linearizedAdmissibility_bebLin_eq_switchingFn_eqMinus`, and
     `linearizedPseudoShift_bebLin_eq_pseudoEq`.
3. **Persistence vs. non-smooth fold and four-regime `(β, γ)` classification**:
   - `linearizedPseudoWeight_bebLin_eq`, `linearizedPseudoWeight_bebLin_eq_pseudoEqWeight`,
     `linearizedAdmissibility_bebLin_eq`, `bebLin_persistence_Ioo`,
     `OscillationRegime.of_persistence_Ioo`, `bebLin_fold_Ioo`, and `bistable_of_fold_Ioo`.
   - `RegimeOneDiagram`, `RegimeTwoDiagram`, `RegimeThreeDiagram`, `RegimeFourDiagram`,
     `equilibria_regime_one`, `equilibria_regime_two`, `equilibria_regime_three`,
     `equilibria_regime_four`, `equilibria_regime_classification`, and instantiations on
     `bifurcationDemoParams_0_5`, `bifurcationDemoParams_0_6`, `bifurcationDemoParams_0_8`,
     and `bifurcationDemoParams_1_0`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Section 3.4.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2603_00779

/-! ### 1. Boundary Equilibrium Bifurcations for `fieldMinus` and `fieldPlus` -/

section BoundaryEquilibriumBifurcations

/-- Parameterized sub-threshold vector field `F₁(N, C; β) = (-N, -α (N + 1) C + β)`. -/
def paramFieldMinus (α : ℝ) (x : ℝ × ℝ) (β : ℝ) : ℝ × ℝ := (-x.1, -α * (x.1 + 1) * x.2 + β)

theorem paramFieldMinus_def (α : ℝ) :
    paramFieldMinus α = fun (x : ℝ × ℝ) (β : ℝ) ↦ (-x.1, -α * (x.1 + 1) * x.2 + β) := rfl

@[simp, grind =] theorem paramFieldMinus_apply (α : ℝ) (x : ℝ × ℝ) (β : ℝ) :
    paramFieldMinus α x β = (-x.1, -α * (x.1 + 1) * x.2 + β) := rfl

/-- Parameterized supra-threshold vector field `F₂(N, C; β) = (-N + ζ, -α (N + 1) C + β + γ)`. -/
def paramFieldPlus (α γ ζ : ℝ) (x : ℝ × ℝ) (β : ℝ) : ℝ × ℝ :=
  (-x.1 + ζ, -α * (x.1 + 1) * x.2 + β + γ)

theorem paramFieldPlus_def (α γ ζ : ℝ) :
    paramFieldPlus α γ ζ = fun (x : ℝ × ℝ) (β : ℝ) ↦ (-x.1 + ζ, -α * (x.1 + 1) * x.2 + β + γ) :=
  rfl

@[simp, grind =] theorem paramFieldPlus_apply (α γ ζ : ℝ) (x : ℝ × ℝ) (β : ℝ) :
    paramFieldPlus α γ ζ x β = (-x.1 + ζ, -α * (x.1 + 1) * x.2 + β + γ) := rfl

/-- Parameterized switching function `H(x, β) = switchingFn x = C - 1`. -/
def paramSwitchingFn (x : ℝ × ℝ) (_ : ℝ) : ℝ := switchingFn x

theorem paramSwitchingFn_def : paramSwitchingFn = fun (x : ℝ × ℝ) (_ : ℝ) ↦ switchingFn x := rfl

@[simp, grind =] theorem paramSwitchingFn_apply (x : ℝ × ℝ) (β : ℝ) :
    paramSwitchingFn x β = switchingFn x := rfl

private noncomputable def prodFinTwoCLE : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
    (fun x ↦ Prod.ext (by simp) (by simp))
    (fun v ↦ funext fun i ↦ by fin_cases i <;> simp)

private theorem prodFinTwoCLE_apply (x : ℝ × ℝ) (i : Fin 2) :
    prodFinTwoCLE x i = if i = 0 then x.1 else x.2 := by
  fin_cases i <;> simp [prodFinTwoCLE]

private theorem prodFinTwoCLE_symm_apply (v : Fin 2 → ℝ) :
    prodFinTwoCLE.symm v = (v 0, v 1) := rfl

private lemma hasFDerivAt_quadratic_component (α c x₁ x₂ : ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ -α * (y.1 + 1) * y.2 + c)
      ((-α * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-α * (x₁ + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₁, x₂) := by
  let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ -α * (y.1 + 1)) ((-α) • π₁) (x₁, x₂) :=
    (π₁.hasFDerivAt.add_const (1 : ℝ)).const_mul (-α)
  refine ((h1.mul π₂.hasFDerivAt).add_const c).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [π₁, π₂]
  ring

private lemma affine_prod_hasFDerivAt (α c₁ c₂ x₁ x₂ : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ (-x.1 + c₁, -α * (x.1 + 1) * x.2 + c₂))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-α * x₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-α * (x₁ + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x₁, x₂) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_neg.add_const c₁ |>.prodMk
    (hasFDerivAt_quadratic_component α c₂ x₁ x₂)

private lemma deriv_paramSwitchingFn_eq_zero (xStar : ℝ × ℝ) (μStar : ℝ) :
    deriv (fun μ ↦ paramSwitchingFn xStar μ) μStar = 0 := by
  have h : (fun μ ↦ paramSwitchingFn xStar μ) = fun _ ↦ switchingFn xStar := rfl
  rw [h, deriv_const']

private lemma fderiv_paramSwitchingFn_eq (xStar : ℝ × ℝ) (μStar : ℝ) :
    fderiv ℝ (fun x ↦ paramSwitchingFn x μStar) xStar = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (switchingFn_hasFDerivAt xStar).fderiv

private def bebPlusN (α ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then -α else -α * (ζ + 1))

private theorem bebPlusN_det (α ζ : ℝ) : (bebPlusN α ζ).det = α * (ζ + 1) := by
  rw [Matrix.det_fin_two]
  simp [bebPlusN]

private theorem bebPlusN_inv_mulVec_one {α ζ : ℝ} (hα : α ≠ 0) (hζ1 : ζ + 1 ≠ 0) :
    (bebPlusN α ζ)⁻¹ *ᵥ (fun i : Fin 2 ↦ if i = 0 then 0 else 1) =
      fun i : Fin 2 ↦ if i = 0 then 0 else -(1 / (α * (ζ + 1))) := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -(1 / (α * (ζ + 1)))
  let rhs : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hdet : IsUnit (bebPlusN α ζ).det := by
    rw [bebPlusN_det]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hα hζ1)
  have hmul : bebPlusN α ζ *ᵥ w = rhs := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bebPlusN, w, rhs]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bebPlusN, w, rhs]
      field_simp [hα, hζ1]
  calc
    (bebPlusN α ζ)⁻¹ *ᵥ rhs = (bebPlusN α ζ)⁻¹ *ᵥ (bebPlusN α ζ *ᵥ w) := by rw [hmul]
    _ = ((bebPlusN α ζ)⁻¹ * bebPlusN α ζ) *ᵥ w := by rw [← Matrix.mulVec_mulVec]
    _ = w := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Boundary equilibrium bifurcation of `fieldMinus` (active on `H < 0`, `activePos = false`) at
`(N*, C*) = (0, 1)` and `β* = α` when `0 < α` and `ζ ≠ 0 ∨ γ ≠ 0`. -/
theorem boundaryEquilibriumBifurcation_fieldMinus {α γ ζ : ℝ}
    (hα : 0 < α) (hζγ : ζ ≠ 0 ∨ γ ≠ 0) :
    ODE.IsBoundaryEquilibriumBifurcation
      (paramFieldPlus α γ ζ) (paramFieldMinus α) paramSwitchingFn false (0, 1) α := by
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then -1 else 0) else -α
  let M : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1
  let C : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1
  have hN_det : N.det = α := by
    rw [Matrix.det_fin_two]
    simp [N]
  have hN : IsUnit N.det := by rw [hN_det]; exact isUnit_iff_ne_zero.mpr hα.ne'
  have hC_ne : C ≠ 0 := by
    intro hc; have h1 : C 1 = 0 := congrFun hc 1; simp [C] at h1
  have hact : paramFieldMinus α (0, 1) α = 0 := by ext <;> simp [paramFieldMinus_apply]
  have hopp : paramFieldPlus α γ ζ (0, 1) α ≠ 0 := by
    intro hopp
    have h1 : ζ = 0 := by simpa [paramFieldPlus_apply] using congrArg Prod.fst hopp
    have h2 : γ = 0 := by
      have hsnd := congrArg Prod.snd hopp
      simp only [paramFieldPlus_apply, zero_add, mul_one, Prod.snd_zero] at hsnd
      linarith
    exact hζγ.elim (· h1) (· h2)
  have hH : paramSwitchingFn (0, 1) α = 0 := by simp [paramSwitchingFn_apply, switchingFn_apply]
  have hFx : HasFDerivAt (fun x : ℝ × ℝ ↦ paramFieldMinus α x α)
      ((prodFinTwoCLE.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).comp
        (N.mulVecLin.toContinuousLinearMap.comp (prodFinTwoCLE : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))))
      (0, 1) := by
    have hfn : (fun x : ℝ × ℝ ↦ paramFieldMinus α x α) =
        fun x : ℝ × ℝ ↦ (-x.1 + 0, -α * (x.1 + 1) * x.2 + α) := by
      ext x <;> simp [paramFieldMinus_apply]
    rw [hfn]
    refine (affine_prod_hasFDerivAt α 0 α 0 1).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
    · simp [N, Matrix.mulVec, dotProduct, prodFinTwoCLE_apply, prodFinTwoCLE_symm_apply]
    · simp [N, Matrix.mulVec, dotProduct, prodFinTwoCLE_apply, prodFinTwoCLE_symm_apply]
  have hFμ : HasDerivAt (fun μ : ℝ ↦ paramFieldMinus α (0, 1) μ) (prodFinTwoCLE.symm M) α := by
    have hfn : (fun μ : ℝ ↦ paramFieldMinus α (0, 1) μ) = fun μ ↦ ((0 : ℝ), -α + μ) := by
      ext μ <;> simp [paramFieldMinus_apply]
    rw [hfn, prodFinTwoCLE_symm_apply]
    exact (hasDerivAt_const α (0 : ℝ)).prodMk ((hasDerivAt_id α).const_add (-α))
  have hHx : HasFDerivAt (fun x : ℝ × ℝ ↦ paramSwitchingFn x α)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := switchingFn_hasFDerivAt (0, 1)
  have hC : ∀ v : ℝ × ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ v = C ⬝ᵥ prodFinTwoCLE v := fun v ↦ by
    rw [dotProduct, Fin.sum_univ_two]
    simp [C, prodFinTwoCLE_apply]
  have hHμ : HasDerivAt (fun μ : ℝ ↦ paramSwitchingFn (0, 1) μ) 0 α := by
    have hfn : (fun μ : ℝ ↦ paramSwitchingFn (0, 1) μ) = fun _ ↦ 0 := by
      ext μ; simp [paramSwitchingFn_apply]
    rw [hfn]; exact hasDerivAt_const α 0
  have hinvM : N⁻¹ *ᵥ M = fun i : Fin 2 ↦ if i = 0 then 0 else -(1 / α) := by
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -(1 / α)
    have hmul : N *ᵥ w = M := by
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, N, w, M]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, N, w, M]
        field_simp [hα.ne']
    calc
      N⁻¹ *ᵥ M = N⁻¹ *ᵥ (N *ᵥ w) := by rw [hmul]
      _ = (N⁻¹ * N) *ᵥ w := by rw [← Matrix.mulVec_mulVec]
      _ = w := by rw [Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
  have hTrans : (0 : ℝ) - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0 := by
    have hval : (0 : ℝ) - C ⬝ᵥ (N⁻¹ *ᵥ M) = 1 / α := by
      rw [hinvM, dotProduct, Fin.sum_univ_two]
      simp [C]
    rw [hval]
    exact one_div_ne_zero hα.ne'
  exact ODE.IsBoundaryEquilibriumBifurcation.of_equiv_matrix_hasFDerivAt prodFinTwoCLE
    N M C 0 hN hC_ne hact hopp hH hFx hFμ (ContinuousLinearMap.snd ℝ ℝ ℝ) hHx hC hHμ hTrans

/-- Boundary equilibrium bifurcation of `fieldMinus` (`activePos = false`) at `(0, 1)` and
`β* = α` for `0 < α, 0 < ζ`. -/
theorem boundaryEquilibriumBifurcation_fieldMinus_of_pos {α γ ζ : ℝ}
    (hα : 0 < α) (hζ : 0 < ζ) :
    ODE.IsBoundaryEquilibriumBifurcation
      (paramFieldPlus α γ ζ) (paramFieldMinus α) paramSwitchingFn false (0, 1) α :=
  boundaryEquilibriumBifurcation_fieldMinus hα (Or.inl hζ.ne')

/-- Boundary equilibrium bifurcation of `fieldPlus` (active on `H > 0`, `activePos = true`) at
`(N*, C*) = (ζ, 1)` and `β* = α * (ζ + 1) - γ` when `0 < α`, `ζ + 1 ≠ 0`, and
`ζ ≠ 0 ∨ γ ≠ 0`. -/
theorem boundaryEquilibriumBifurcation_fieldPlus {α γ ζ : ℝ}
    (hα : 0 < α) (hζ1 : ζ + 1 ≠ 0) (hζγ : ζ ≠ 0 ∨ γ ≠ 0) :
    ODE.IsBoundaryEquilibriumBifurcation
      (paramFieldPlus α γ ζ) (paramFieldMinus α) paramSwitchingFn true (ζ, 1)
      (α * (ζ + 1) - γ) := by
  let μStar : ℝ := α * (ζ + 1) - γ
  let M : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1
  let C : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1
  have hN : IsUnit (bebPlusN α ζ).det := by
    rw [bebPlusN_det]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hα.ne' hζ1)
  have hC_ne : C ≠ 0 := by
    intro hc; have h1 : C 1 = 0 := congrFun hc 1; simp [C] at h1
  have hact : paramFieldPlus α γ ζ (ζ, 1) μStar = 0 := by
    ext
    · simp [paramFieldPlus_apply]
    · simp only [paramFieldPlus_apply, Prod.snd_zero, μStar]; ring
  have hopp : paramFieldMinus α (ζ, 1) μStar ≠ 0 := by
    intro hopp
    have h1 : ζ = 0 := by
      have hfst := congrArg Prod.fst hopp
      simp only [paramFieldMinus_apply, Prod.fst_zero, neg_eq_zero] at hfst
      exact hfst
    have h2 : γ = 0 := by
      have hsnd := congrArg Prod.snd hopp
      simp only [paramFieldMinus_apply, Prod.snd_zero, μStar] at hsnd
      linarith
    exact hζγ.elim (· h1) (· h2)
  have hH : paramSwitchingFn (ζ, 1) μStar = 0 := by
    simp [paramSwitchingFn_apply, switchingFn_apply]
  have hFx : HasFDerivAt (fun x : ℝ × ℝ ↦ paramFieldPlus α γ ζ x μStar)
      ((prodFinTwoCLE.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((bebPlusN α ζ).mulVecLin.toContinuousLinearMap.comp
          (prodFinTwoCLE : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))))
      (ζ, 1) := by
    have hfn : (fun x : ℝ × ℝ ↦ paramFieldPlus α γ ζ x μStar) =
        fun x : ℝ × ℝ ↦ (-x.1 + ζ, -α * (x.1 + 1) * x.2 + (μStar + γ)) := by
      ext x <;> simp [paramFieldPlus_apply]; ring
    rw [hfn]
    refine (affine_prod_hasFDerivAt α ζ (μStar + γ) ζ 1).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
    · simp [bebPlusN, Matrix.mulVec, dotProduct, prodFinTwoCLE_apply, prodFinTwoCLE_symm_apply]
    · simp [bebPlusN, Matrix.mulVec, dotProduct, prodFinTwoCLE_apply, prodFinTwoCLE_symm_apply]
  have hFμ : HasDerivAt (fun μ : ℝ ↦ paramFieldPlus α γ ζ (ζ, 1) μ)
      (prodFinTwoCLE.symm M) μStar := by
    have hfn : (fun μ : ℝ ↦ paramFieldPlus α γ ζ (ζ, 1) μ) =
        fun μ ↦ ((0 : ℝ), -α * (ζ + 1) * 1 + γ + μ) := by
      ext μ
      · simp [paramFieldPlus_apply]
      · simp only [paramFieldPlus_apply]; ring
    rw [hfn, prodFinTwoCLE_symm_apply]
    exact (hasDerivAt_const μStar (0 : ℝ)).prodMk
      ((hasDerivAt_id μStar).const_add (-α * (ζ + 1) * 1 + γ))
  have hHx : HasFDerivAt (fun x : ℝ × ℝ ↦ paramSwitchingFn x μStar)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (ζ, 1) := switchingFn_hasFDerivAt (ζ, 1)
  have hC : ∀ v : ℝ × ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ v = C ⬝ᵥ prodFinTwoCLE v := fun v ↦ by
    rw [dotProduct, Fin.sum_univ_two]
    simp [C, prodFinTwoCLE_apply]
  have hHμ : HasDerivAt (fun μ : ℝ ↦ paramSwitchingFn (ζ, 1) μ) 0 μStar := by
    have hfn : (fun μ : ℝ ↦ paramSwitchingFn (ζ, 1) μ) = fun _ ↦ 0 := by
      ext μ; simp [paramSwitchingFn_apply]
    rw [hfn]; exact hasDerivAt_const μStar 0
  have hTrans : (0 : ℝ) - C ⬝ᵥ ((bebPlusN α ζ)⁻¹ *ᵥ M) ≠ 0 := by
    have hval : (0 : ℝ) - C ⬝ᵥ ((bebPlusN α ζ)⁻¹ *ᵥ M) = 1 / (α * (ζ + 1)) := by
      rw [bebPlusN_inv_mulVec_one hα.ne' hζ1, dotProduct, Fin.sum_univ_two]
      simp [C]
    rw [hval]
    exact one_div_ne_zero (mul_ne_zero hα.ne' hζ1)
  exact ODE.IsBoundaryEquilibriumBifurcation.of_equiv_matrix_hasFDerivAt prodFinTwoCLE
    (bebPlusN α ζ) M C 0 hN hC_ne hact hopp hH hFx hFμ (ContinuousLinearMap.snd ℝ ℝ ℝ) hHx hC
    hHμ hTrans

/-- Boundary equilibrium bifurcation of `fieldPlus` (`activePos = true`) at `(ζ, 1)` and
`β* = α * (ζ + 1) - γ` for `0 < α, 0 < ζ`. -/
theorem boundaryEquilibriumBifurcation_fieldPlus_of_pos {α γ ζ : ℝ}
    (hα : 0 < α) (hζ : 0 < ζ) :
    ODE.IsBoundaryEquilibriumBifurcation
      (paramFieldPlus α γ ζ) (paramFieldMinus α) paramSwitchingFn true (ζ, 1)
      (α * (ζ + 1) - γ) :=
  boundaryEquilibriumBifurcation_fieldPlus hα (by linarith) (Or.inl hζ.ne')

end BoundaryEquilibriumBifurcations

/-! ### 2. Linearized BEB Matrices, Derivative Identifications, and Branch Bridges -/

section LinearizedBEBData

/-- Linearized spatial Jacobian matrix `N = [[-1, 0], [-α, -α]]` at `(0, 1)` for `β* = α`. -/
def bebLinN (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then -1 else 0) else -α

theorem bebLinN_def (α : ℝ) : bebLinN α =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then -1 else 0) else -α := rfl
@[simp, grind =] theorem bebLinN_00 (α : ℝ) : bebLinN α 0 0 = -1 := rfl
@[simp, grind =] theorem bebLinN_01 (α : ℝ) : bebLinN α 0 1 = 0 := rfl
@[simp, grind =] theorem bebLinN_10 (α : ℝ) : bebLinN α 1 0 = -α := rfl
@[simp, grind =] theorem bebLinN_11 (α : ℝ) : bebLinN α 1 1 = -α := rfl

/-- Parameter derivative vector `M = ∂_β F₁(0, 1; α) = (0, 1)ᵀ`. -/
def bebLinM : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1

theorem bebLinM_def : bebLinM = fun i : Fin 2 ↦ if i = 0 then 0 else 1 := rfl
@[simp, grind =] theorem bebLinM_0 : bebLinM 0 = 0 := rfl
@[simp, grind =] theorem bebLinM_1 : bebLinM 1 = 1 := rfl

/-- Switching surface normal covector `C = ∇_x H(0, 1) = (0, 1)ᵀ`. -/
def bebLinC : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1

theorem bebLinC_def : bebLinC = fun i : Fin 2 ↦ if i = 0 then 0 else 1 := rfl
@[simp, grind =] theorem bebLinC_0 : bebLinC 0 = 0 := rfl
@[simp, grind =] theorem bebLinC_1 : bebLinC 1 = 1 := rfl

/-- Switching surface parameter derivative `D = ∂_β H(0, 1; α) = 0`. -/
def bebLinD : ℝ := 0

theorem bebLinD_def : bebLinD = 0 := rfl
@[simp, grind =] theorem bebLinD_eq : bebLinD = 0 := rfl

/-- Jump vector `E = F₂(0, 1; α) - F₁(0, 1; α) = (ζ, γ)ᵀ`. -/
def bebLinE (γ ζ : ℝ) : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then ζ else γ

theorem bebLinE_def (γ ζ : ℝ) : bebLinE γ ζ = fun i : Fin 2 ↦ if i = 0 then ζ else γ := rfl
@[simp, grind =] theorem bebLinE_0 (γ ζ : ℝ) : bebLinE γ ζ 0 = ζ := rfl
@[simp, grind =] theorem bebLinE_1 (γ ζ : ℝ) : bebLinE γ ζ 1 = γ := rfl

/-- Identification of the spatial Jacobian `N = F₁,x(0, 1; α)` as
`ODE.prodMatrixCLM (bebLinN α)`. -/
theorem bebLinN_fderiv_eq (α : ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ ↦ paramFieldMinus α x α) (0, 1) =
      ODE.prodMatrixCLM (bebLinN α) := by
  have hfd : HasFDerivAt (fun x : ℝ × ℝ ↦ paramFieldMinus α x α)
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-α) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-α) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) := by
    simpa only [paramFieldMinus_apply, add_zero, mul_one, zero_add] using
      affine_prod_hasFDerivAt α 0 α 0 1
  rw [hfd.fderiv]
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;>
    simp [ODE.prodMatrixCLM_apply]

/-- Coordinate-wise action of `F₁,x(0, 1; α)` on `(v 0, v 1)` coincides with
`bebLinN α *ᵥ v`. -/
theorem bebLinN_fderiv_apply (α : ℝ) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ ↦ paramFieldMinus α x α) (0, 1) (v 0, v 1) =
      ((bebLinN α *ᵥ v) 0, (bebLinN α *ᵥ v) 1) := by
  rw [bebLinN_fderiv_eq, ODE.prodMatrixCLM_apply, Matrix.mulVec, Matrix.mulVec]
  simp only [dotProduct, Fin.sum_univ_two, bebLinN_00, bebLinN_01, bebLinN_10, bebLinN_11]

/-- Identification of the parameter derivative `M = ∂_β F₁(0, 1; α) = (0, 1)ᵀ`. -/
theorem bebLinM_deriv_eq (α : ℝ) :
    deriv (fun μ : ℝ ↦ paramFieldMinus α (0, 1) μ) α = (bebLinM 0, bebLinM 1) := by
  have hfn : (fun μ : ℝ ↦ paramFieldMinus α (0, 1) μ) = fun μ ↦ ((0 : ℝ), -α + μ) := by
    ext μ <;> simp [paramFieldMinus_apply]
  have hd : HasDerivAt (fun μ : ℝ ↦ ((0 : ℝ), -α + μ)) (0, 1) α :=
    (hasDerivAt_const α (0 : ℝ)).prodMk ((hasDerivAt_id α).const_add (-α))
  rw [hfn, hd.deriv]
  rfl

/-- Identification of the switching normal covector `Cᵀ = H_x(0, 1; α)` as `bebLinC ⬝ᵥ v`. -/
theorem bebLinC_fderiv_eq (α : ℝ) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ ↦ paramSwitchingFn x α) (0, 1) (v 0, v 1) = bebLinC ⬝ᵥ v := by
  rw [fderiv_paramSwitchingFn_eq, dotProduct, Fin.sum_univ_two, bebLinC_0, bebLinC_1]
  simp

/-- Identification of the switching parameter derivative `D = ∂_β H(0, 1; α) = 0`. -/
theorem bebLinD_deriv_eq (α : ℝ) :
    deriv (fun μ : ℝ ↦ paramSwitchingFn (0, 1) μ) α = bebLinD :=
  deriv_paramSwitchingFn_eq_zero (0, 1) α

/-- Identification of the jump vector `E = F₂(0, 1; α) - F₁(0, 1; α) = (ζ, γ)ᵀ`. -/
theorem bebLinE_sub_eq (α γ ζ : ℝ) :
    paramFieldPlus α γ ζ (0, 1) α - paramFieldMinus α (0, 1) α =
      (bebLinE γ ζ 0, bebLinE γ ζ 1) := by
  ext <;> simp [paramFieldPlus_apply, paramFieldMinus_apply]

/-- Determinant `(bebLinN α).det = α`. -/
@[simp] theorem bebLinN_det (α : ℝ) : (bebLinN α).det = α := by
  rw [Matrix.det_fin_two, bebLinN_00, bebLinN_01, bebLinN_10, bebLinN_11]; ring

theorem isUnit_bebLinN_det {α : ℝ} (hα : α ≠ 0) : IsUnit (bebLinN α).det := by
  rw [bebLinN_det]; exact isUnit_iff_ne_zero.mpr hα

/-- Explicit action `(bebLinN α)⁻¹ *ᵥ v = (-v₀, v₀ - v₁ / α)` when `α ≠ 0`. -/
theorem bebLinN_inv_mulVec {α : ℝ} (hα : α ≠ 0) (v : Fin 2 → ℝ) :
    (bebLinN α)⁻¹ *ᵥ v = fun i : Fin 2 ↦ if i = 0 then -v 0 else v 0 - v 1 / α := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then -v 0 else v 0 - v 1 / α
  have hmul : bebLinN α *ᵥ w = v := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w]
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change bebLinN α 1 0 * w 0 + bebLinN α 1 1 * w 1 = v 1
      simp only [bebLinN_10, bebLinN_11, w, ↓reduceIte, one_ne_zero]
      field_simp [hα]; ring
  calc
    (bebLinN α)⁻¹ *ᵥ v = (bebLinN α)⁻¹ *ᵥ (bebLinN α *ᵥ w) := by rw [hmul]
    _ = ((bebLinN α)⁻¹ * bebLinN α) *ᵥ w := by rw [← Matrix.mulVec_mulVec]
    _ = w := by rw [Matrix.nonsing_inv_mul _ (isUnit_bebLinN_det hα), Matrix.one_mulVec]

/-- Exact transversality invariant `D - C ⬝ᵥ (N⁻¹ *ᵥ M) = 1 / α` when `α ≠ 0`. -/
theorem bebLin_transversality {α : ℝ} (hα : α ≠ 0) :
    bebLinD - bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinM) = 1 / α := by
  rw [bebLinN_inv_mulVec hα, bebLinD_def, dotProduct, Fin.sum_univ_two]
  simp [bebLinC_0, bebLinC_1, bebLinM_0, bebLinM_1]

/-- Exact persistence / non-smooth fold invariant `C ⬝ᵥ (N⁻¹ *ᵥ E) = ζ - γ / α` when
`α ≠ 0`. -/
theorem bebLin_bifurcationSign {α : ℝ} (hα : α ≠ 0) (γ ζ : ℝ) :
    bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinE γ ζ) = ζ - γ / α := by
  rw [bebLinN_inv_mulVec hα, dotProduct, Fin.sum_univ_two]
  simp [bebLinC_0, bebLinC_1, bebLinE_0, bebLinE_1]

/-- Direct normal jump `C ⬝ᵥ E = γ`. -/
theorem bebLinC_dotProduct_bebLinE (γ ζ : ℝ) : bebLinC ⬝ᵥ bebLinE γ ζ = γ := by
  rw [dotProduct, Fin.sum_univ_two]; simp [bebLinC_0, bebLinC_1, bebLinE_0, bebLinE_1]

/-- Closed-form formula for `ODE.linearizedPseudoWeight` on the biochemical BEB data under the
non-degeneracy assumptions `α ≠ 0` and `γ ≠ α * ζ`. -/
theorem linearizedPseudoWeight_bebLin_eq (α β γ ζ : ℝ) (hα : α ≠ 0) (hγζ : γ ≠ α * ζ) :
    ODE.linearizedPseudoWeight (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β =
      (α - β) / (γ - α * ζ) := by
  rw [ODE.linearizedPseudoWeight_def, bebLin_transversality hα, bebLin_bifurcationSign hα]
  have h1 : ζ - γ / α ≠ 0 := fun hz ↦ hγζ (by
    have hz' : γ / α = ζ := by linarith
    rw [div_eq_iff hα] at hz'; linarith)
  have h2 : γ - α * ζ ≠ 0 := sub_ne_zero.mpr hγζ
  field_simp [hα, h1, h2]; ring

/-- Exact identification of `ODE.linearizedPseudoWeight` at `(bebLinN, ..., bebLinE)` with
`pseudoEqWeight p` when `p.γ ≠ p.α * p.ζ`. -/
theorem linearizedPseudoWeight_bebLin_eq_pseudoEqWeight (p : BiochemicalParams)
    (h : p.γ ≠ p.α * p.ζ) :
    ODE.linearizedPseudoWeight (bebLinN p.α) bebLinM bebLinC bebLinD
      (bebLinE p.γ p.ζ) p.α p.β = pseudoEqWeight p := by
  rw [linearizedPseudoWeight_bebLin_eq p.α p.β p.γ p.ζ p.α_ne_zero h, pseudoEqWeight_apply]

/-- Closed-form formula for `ODE.linearizedAdmissibility` on the biochemical BEB data. -/
theorem linearizedAdmissibility_bebLin_eq (α β : ℝ) (hα : α ≠ 0) :
    ODE.linearizedAdmissibility (bebLinN α) bebLinM bebLinC bebLinD α β = (β - α) / α := by
  rw [ODE.linearizedAdmissibility_def, bebLin_transversality hα]; ring

/-- The linearized regular state shift `ODE.linearizedRegularShift` about `(0, 1)` at `μ* = α`
recovers the exact displacement `eqMinus p - (0, 1)` of the sub-threshold equilibrium
`eqMinus p = (0, β / α)`. -/
theorem linearizedRegularShift_bebLin_eq_eqMinus (p : BiochemicalParams) :
    (ODE.linearizedRegularShift (bebLinN p.α) bebLinM p.α p.β 0,
      ODE.linearizedRegularShift (bebLinN p.α) bebLinM p.α p.β 1) = eqMinus p - (0, 1) := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  simp only [ODE.linearizedRegularShift_apply, bebLinN_inv_mulVec hα, bebLinM_0, bebLinM_1,
    eqMinus_def]
  ext <;> dsimp only
  · simp
  · simp only [↓reduceIte, one_ne_zero, zero_sub, Prod.snd_sub]
    field_simp [hα]

/-- The linearized regular admissibility scalar `ODE.linearizedAdmissibility` coincides exactly
with `switchingFn (eqMinus p) = p.β / p.α - 1`. -/
theorem linearizedAdmissibility_bebLin_eq_switchingFn_eqMinus (p : BiochemicalParams) :
    ODE.linearizedAdmissibility (bebLinN p.α) bebLinM bebLinC bebLinD p.α p.β =
      switchingFn (eqMinus p) := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [linearizedAdmissibility_bebLin_eq p.α p.β hα, switchingFn_apply, eqMinus_snd]
  field_simp [hα]

/-- Under the transversality non-degeneracy hypothesis `p.γ ≠ p.α * p.ζ`, the linearized
pseudo-equilibrium state shift `ODE.linearizedPseudoShift` about `(0, 1)` at `μ* = α` recovers
the exact displacement `pseudoEq p - (0, 1)` of `pseudoEq p = (ζ * α_P, 1)`. -/
theorem linearizedPseudoShift_bebLin_eq_pseudoEq (p : BiochemicalParams) (h : p.γ ≠ p.α * p.ζ) :
    (ODE.linearizedPseudoShift (bebLinN p.α) bebLinM bebLinC bebLinD (bebLinE p.γ p.ζ) p.α p.β 0,
      ODE.linearizedPseudoShift (bebLinN p.α) bebLinM bebLinC bebLinD
        (bebLinE p.γ p.ζ) p.α p.β 1) = pseudoEq p - (0, 1) := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  have hden : p.γ - p.α * p.ζ ≠ 0 := sub_ne_zero.mpr h
  simp only [ODE.linearizedPseudoShift_apply, bebLinN_inv_mulVec hα, bebLinM_0, bebLinM_1,
    bebLinE_0, bebLinE_1, linearizedPseudoWeight_bebLin_eq_pseudoEqWeight p h, pseudoEq_def,
    pseudoEqWeight_apply]
  ext <;> dsimp only
  · simp; ring
  · simp only [↓reduceIte, one_ne_zero, zero_sub, Prod.snd_sub, sub_self]
    field_simp [hα, hden]; ring

end LinearizedBEBData

/-! ### 3. Persistence vs. Non-Smooth Fold Criteria and Four-Regime Classification -/

section BifurcationClassification

private lemma bebLin_endpoint_eq {α γ ζ : ℝ} (hα : α ≠ 0) :
    α + (bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinE γ ζ)) /
      (bebLinD - bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinM)) = α * (ζ + 1) - γ := by
  rw [bebLin_transversality hα, bebLin_bifurcationSign hα]; field_simp [hα]; ring

/-- Switching surface normal covector as a linear functional `(Fin 2 → ℝ) →ₗ[ℝ] ℝ`. -/
def bebLinNormal : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun v ↦ bebLinC ⬝ᵥ v, map_add' := dotProduct_add bebLinC,
    map_smul' := fun r v ↦ dotProduct_smul r bebLinC v }

theorem bebLinNormal_def :
    bebLinNormal =
      { toFun := fun v ↦ bebLinC ⬝ᵥ v, map_add' := dotProduct_add bebLinC,
        map_smul' := fun r v ↦ dotProduct_smul r bebLinC v } := rfl

@[simp, grind =] theorem bebLinNormal_apply (v : Fin 2 → ℝ) : bebLinNormal v = v 1 := by
  change bebLinC ⬝ᵥ v = v 1
  rw [dotProduct, Fin.sum_univ_two, bebLinC_0, bebLinC_1]
  simp

private lemma bebLin_sliding_bridge {α γ ζ β : ℝ} (hγ : γ ≠ 0)
    (h0 : 0 < ODE.linearizedPseudoWeight (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β)
    (h1 : ODE.linearizedPseudoWeight (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β < 1) :
    let α_P := ODE.linearizedPseudoWeight (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β
    let v_pos : Fin 2 → ℝ := bebLinE γ ζ
    let v_neg : Fin 2 → ℝ := -(α_P / (1 - α_P)) • bebLinE γ ζ
    ODE.IsFilippovSliding bebLinNormal v_pos v_neg ∧
    ODE.filippovWeight bebLinNormal v_pos v_neg = α_P ∧
    ODE.filippovSlidingVec bebLinNormal v_pos v_neg = 0 ∧
    (0 < γ → ODE.IsFilippovEscaping bebLinNormal v_pos v_neg) := by
  have hCE_dir : bebLinC ⬝ᵥ bebLinE γ ζ ≠ 0 := by rw [bebLinC_dotProduct_bebLinE]; exact hγ
  obtain ⟨hslid, hwt, hvec, _, hesc⟩ := ODE.linearizedPseudoWeight_filippovSliding false
    (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β h0 h1 hCE_dir
  simp only [Bool.false_eq_true, ↓reduceIte] at hslid hwt hvec hesc
  refine ⟨hslid, hwt, hvec, fun hγ_pos ↦ hesc.mpr ?_⟩
  rw [bebLinC_dotProduct_bebLinE]
  linarith

/-- **Persistence bifurcation theorem (`γ < α * ζ`)** for the `{H < 0}` branch
(`activePos = false`): for `β ∈ (α, α * (ζ + 1) - γ)`, `0 < α_P < 1`, the regular equilibrium on
`{H < 0}` becomes virtual (`ODE.isRegularVirtual false lam₁`, i.e., `0 < lam₁`), and the
negative-side Filippov sliding bridge (`v_pos = E`, `v_neg = -(α_P / (1 - α_P)) • E`) places the
flow in sliding (escaping when `0 < γ`). -/
theorem bebLin_persistence_Ioo {α γ ζ β : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) (hpers : γ < α * ζ)
    (hβ : β ∈ Set.Ioo α (α * (ζ + 1) - γ)) :
    let α_P := ODE.linearizedPseudoWeight (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β
    let lam₁ := ODE.linearizedAdmissibility (bebLinN α) bebLinM bebLinC bebLinD α β
    let v_pos : Fin 2 → ℝ := bebLinE γ ζ
    let v_neg : Fin 2 → ℝ := -(α_P / (1 - α_P)) • bebLinE γ ζ
    0 < α_P ∧ α_P < 1 ∧ ODE.isRegularVirtual false lam₁ ∧
    ODE.IsFilippovSliding bebLinNormal v_pos v_neg ∧
    ODE.filippovWeight bebLinNormal v_pos v_neg = α_P ∧
    ODE.filippovSlidingVec bebLinNormal v_pos v_neg = 0 ∧
    (0 < γ → ODE.IsFilippovEscaping bebLinNormal v_pos v_neg) := by
  have hCE : 0 < (if false then (-1 : ℝ) else 1) *
      (bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinE γ ζ)) := by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, bebLin_bifurcationSign hα.ne']
    have hlt : γ / α < ζ := (div_lt_iff₀ hα).mpr (by linarith)
    linarith
  have hTrans : 0 < (if false then (-1 : ℝ) else 1) *
      (bebLinD - bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinM)) := by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, bebLin_transversality hα.ne']
    exact div_pos one_pos hα
  have hβ' : β ∈ Set.Ioo α (α + (bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinE γ ζ)) /
      (bebLinD - bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinM))) := by rwa [bebLin_endpoint_eq hα.ne']
  obtain ⟨h0, h1, hlam⟩ := ODE.linearizedBEB_persistence_Ioo_right false hCE hTrans hβ'
  obtain ⟨hslid, hwt, hvec, hesc⟩ := bebLin_sliding_bridge hγ h0 h1
  exact ⟨h0, h1, hlam, hslid, hwt, hvec, hesc⟩

/-- In the persistence regime `p.γ < p.α * p.ζ`, any `p : BiochemicalParams` with
`p.β ∈ (p.α, p.α * (p.ζ + 1) - p.γ)` enters `OscillationRegime p`, renders `eqMinus p` a virtual
equilibrium (`ODE.isRegularVirtual false lam₁`), and admits `pseudoEq p` as an admissible
Filippov pseudo-equilibrium. -/
theorem OscillationRegime.of_persistence_Ioo {p : BiochemicalParams}
    (hpers : p.γ < p.α * p.ζ) (hβ : p.β ∈ Set.Ioo p.α (p.α * (p.ζ + 1) - p.γ)) :
    OscillationRegime p ∧ 0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p) := by
  obtain ⟨h0, h1, hlam, _⟩ := bebLin_persistence_Ioo p.α_pos p.γ_ne_zero hpers hβ
  have hlam_pos : 0 < switchingFn (eqMinus p) := by
    rwa [← linearizedAdmissibility_bebLin_eq_switchingFn_eqMinus]
  have hα_lt_β : p.α < p.β := by
    rw [switchingFn_apply, eqMinus_snd, sub_pos, one_lt_div p.α_pos] at hlam_pos
    exact hlam_pos
  have hosc : OscillationRegime p := oscillationRegime_iff_algebraic.mpr ⟨hα_lt_β, hβ.2⟩
  rw [linearizedPseudoWeight_bebLin_eq_pseudoEqWeight p hpers.ne] at h0 h1
  exact ⟨hosc, h0, h1, (isVirtualEquilibrium_eqMinus_iff p).mpr hα_lt_β,
    hosc.isFilippovPseudoEquilibrium_pseudoEq⟩

/-- **Non-smooth fold bifurcation theorem (`α * ζ < γ`)** for the `{H < 0}` branch
(`activePos = false`): for `β ∈ (α * (ζ + 1) - γ, α)`, `0 < α_P < 1`, the regular equilibrium on
`{H < 0}` persists as admissible (`ODE.isRegularAdmissible false lam₁`, i.e., `lam₁ < 0`), and the
Filippov sliding bridge holds (escaping when `0 < γ`). -/
theorem bebLin_fold_Ioo {α γ ζ β : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) (hfold : α * ζ < γ)
    (hβ : β ∈ Set.Ioo (α * (ζ + 1) - γ) α) :
    let α_P := ODE.linearizedPseudoWeight (bebLinN α) bebLinM bebLinC bebLinD (bebLinE γ ζ) α β
    let lam₁ := ODE.linearizedAdmissibility (bebLinN α) bebLinM bebLinC bebLinD α β
    let v_pos : Fin 2 → ℝ := bebLinE γ ζ
    let v_neg : Fin 2 → ℝ := -(α_P / (1 - α_P)) • bebLinE γ ζ
    0 < α_P ∧ α_P < 1 ∧ ODE.isRegularAdmissible false lam₁ ∧
    ODE.IsFilippovSliding bebLinNormal v_pos v_neg ∧
    ODE.filippovWeight bebLinNormal v_pos v_neg = α_P ∧
    ODE.filippovSlidingVec bebLinNormal v_pos v_neg = 0 ∧
    (0 < γ → ODE.IsFilippovEscaping bebLinNormal v_pos v_neg) := by
  have hCE : (if false then (-1 : ℝ) else 1) *
      (bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinE γ ζ)) < 0 := by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, bebLin_bifurcationSign hα.ne']
    have hlt : ζ < γ / α := (lt_div_iff₀ hα).mpr (by linarith)
    linarith
  have hTrans : 0 < (if false then (-1 : ℝ) else 1) *
      (bebLinD - bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinM)) := by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, bebLin_transversality hα.ne']
    exact div_pos one_pos hα
  have hβ' : β ∈ Set.Ioo (α + (bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinE γ ζ)) /
      (bebLinD - bebLinC ⬝ᵥ ((bebLinN α)⁻¹ *ᵥ bebLinM))) α := by rwa [bebLin_endpoint_eq hα.ne']
  obtain ⟨h0, h1, hlam⟩ := ODE.linearizedBEB_fold_Ioo_left false hCE hTrans hβ'
  obtain ⟨hslid, hwt, hvec, hesc⟩ := bebLin_sliding_bridge hγ h0 h1
  exact ⟨h0, h1, hlam, hslid, hwt, hvec, hesc⟩

/-- In the non-smooth fold regime `p.α * p.ζ < p.γ`, any `p : BiochemicalParams` with
`p.β ∈ (p.α * (p.ζ + 1) - p.γ, p.α)` exhibits bistable coexistence of regular equilibria
`eqMinus p` (`ODE.isRegularAdmissible false lam₁`) and `eqPlus p` separated by the admissible
pseudo-equilibrium `pseudoEq p`. -/
theorem bistable_of_fold_Ioo {p : BiochemicalParams}
    (hfold : p.α * p.ζ < p.γ) (hβ : p.β ∈ Set.Ioo (p.α * (p.ζ + 1) - p.γ) p.α) :
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
    0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p) := by
  obtain ⟨h0, h1, hlam, _⟩ := bebLin_fold_Ioo p.α_pos p.γ_ne_zero hfold hβ
  have hlam_neg : switchingFn (eqMinus p) < 0 := by
    rwa [← linearizedAdmissibility_bebLin_eq_switchingFn_eqMinus]
  have hβ_lt_α : p.β < p.α := by
    rw [switchingFn_apply, eqMinus_snd, sub_neg, div_lt_one p.α_pos] at hlam_neg
    exact hlam_neg
  rw [linearizedPseudoWeight_bebLin_eq_pseudoEqWeight p hfold.ne'] at h0 h1
  exact ⟨(isRegularEquilibrium_eqMinus_iff p).mpr hβ_lt_α,
    (isRegularEquilibrium_eqPlus_iff p).mpr hβ.1, h0, h1,
    isFilippovPseudoEquilibrium_pseudoEq_of_bistable hβ.1 hβ_lt_α⟩

private lemma pseudoEqWeight_lt_zero_of_neg_den {p : BiochemicalParams}
    (hden : p.γ < p.α * p.ζ) (hβ : p.β < p.α) : pseudoEqWeight p < 0 := by
  rw [pseudoEqWeight_apply]; exact div_neg_of_pos_of_neg (sub_pos.mpr hβ) (sub_neg.mpr hden)

private lemma pseudoEqWeight_eq_zero_of_eq {p : BiochemicalParams} (hβ : p.β = p.α) :
    pseudoEqWeight p = 0 := by rw [pseudoEqWeight_apply, hβ, sub_self, zero_div]

private lemma pseudoEqWeight_eq_one_of_eq {p : BiochemicalParams}
    (hne : p.γ ≠ p.α * p.ζ) (hβ : p.β = p.α * (p.ζ + 1) - p.γ) :
    pseudoEqWeight p = 1 := by
  have hden : p.γ - p.α * p.ζ ≠ 0 := sub_ne_zero.mpr hne
  rw [pseudoEqWeight_apply, div_eq_one_iff_eq hden]; linarith

private lemma one_lt_pseudoEqWeight_of_neg_den {p : BiochemicalParams}
    (hden : p.γ < p.α * p.ζ) (hβ : p.α * (p.ζ + 1) - p.γ < p.β) : 1 < pseudoEqWeight p := by
  have hd : p.γ - p.α * p.ζ < 0 := sub_neg.mpr hden
  rw [pseudoEqWeight_apply, one_lt_div_of_neg hd]; linarith

private lemma one_lt_pseudoEqWeight_of_pos_den {p : BiochemicalParams}
    (hden : p.α * p.ζ < p.γ) (hβ : p.β < p.α * (p.ζ + 1) - p.γ) : 1 < pseudoEqWeight p := by
  have hd : 0 < p.γ - p.α * p.ζ := sub_pos.mpr hden
  rw [pseudoEqWeight_apply, one_lt_div hd]; linarith

private lemma pseudoEqWeight_lt_zero_of_pos_den {p : BiochemicalParams}
    (hden : p.α * p.ζ < p.γ) (hβ : p.α < p.β) :
    pseudoEqWeight p < 0 := by
  rw [pseudoEqWeight_apply]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hβ) (sub_pos.mpr hden)

/-- Regime 1 (`0 < γ < α * ζ`) five-phase equilibrium classification as `β` varies across
`α < α * (ζ + 1) - γ`. -/
def RegimeOneDiagram (p : BiochemicalParams) : Prop :=
  p.α < p.α * (p.ζ + 1) - p.γ ∧
  (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ pseudoEqWeight p < 0) ∧
  (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ pseudoEqWeight p = 0) ∧
  (p.α < p.β → p.β < p.α * (p.ζ + 1) - p.γ →
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ 0 < pseudoEqWeight p ∧
    pseudoEqWeight p < 1 ∧ ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
  (p.β = p.α * (p.ζ + 1) - p.γ →
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ∧ pseudoEqWeight p = 1) ∧
  (p.α * (p.ζ + 1) - p.γ < p.β →
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ 1 < pseudoEqWeight p)

theorem regimeOneDiagram_def (p : BiochemicalParams) :
    RegimeOneDiagram p = (p.α < p.α * (p.ζ + 1) - p.γ ∧
      (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p < 0) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 0) ∧
      (p.α < p.β → p.β < p.α * (p.ζ + 1) - p.γ →
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
        ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
      (p.β = p.α * (p.ζ + 1) - p.γ →
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 1) ∧
      (p.α * (p.ζ + 1) - p.γ < p.β →
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        1 < pseudoEqWeight p)) := rfl

@[simp, grind =] theorem regimeOneDiagram_iff {p : BiochemicalParams} :
    RegimeOneDiagram p ↔ (p.α < p.α * (p.ζ + 1) - p.γ ∧
      (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p < 0) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 0) ∧
      (p.α < p.β → p.β < p.α * (p.ζ + 1) - p.γ →
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
        ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
      (p.β = p.α * (p.ζ + 1) - p.γ →
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 1) ∧
      (p.α * (p.ζ + 1) - p.γ < p.β →
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        1 < pseudoEqWeight p)) := Iff.rfl

/-- Regime 2 (`γ = α * ζ`) three-phase transition with simultaneous boundary equilibria at
`β = α`. -/
def RegimeTwoDiagram (p : BiochemicalParams) : Prop :=
  p.α * (p.ζ + 1) - p.γ = p.α ∧
  (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p)) ∧
  (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
    ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p)) ∧
  (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p))

theorem regimeTwoDiagram_def (p : BiochemicalParams) :
    RegimeTwoDiagram p = (p.α * (p.ζ + 1) - p.γ = p.α ∧
      (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p)) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p)) ∧
      (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p))) := rfl

@[simp, grind =] theorem regimeTwoDiagram_iff {p : BiochemicalParams} :
    RegimeTwoDiagram p ↔ (p.α * (p.ζ + 1) - p.γ = p.α ∧
      (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p)) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p)) ∧
      (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p))) := Iff.rfl

/-- Regime 3 (`α * ζ < γ < α * (ζ + 1)`) five-phase equilibrium classification across
`0 < α * (ζ + 1) - γ < α`. -/
def RegimeThreeDiagram (p : BiochemicalParams) : Prop :=
  0 < p.α * (p.ζ + 1) - p.γ ∧ p.α * (p.ζ + 1) - p.γ < p.α ∧
  (p.β < p.α * (p.ζ + 1) - p.γ →
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ 1 < pseudoEqWeight p) ∧
  (p.β = p.α * (p.ζ + 1) - p.γ →
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ∧ pseudoEqWeight p = 1) ∧
  (p.α * (p.ζ + 1) - p.γ < p.β → p.β < p.α →
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ 0 < pseudoEqWeight p ∧
    pseudoEqWeight p < 1 ∧ ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
  (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ pseudoEqWeight p = 0) ∧
  (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧ pseudoEqWeight p < 0)

theorem regimeThreeDiagram_def (p : BiochemicalParams) :
    RegimeThreeDiagram p = (0 < p.α * (p.ζ + 1) - p.γ ∧ p.α * (p.ζ + 1) - p.γ < p.α ∧
      (p.β < p.α * (p.ζ + 1) - p.γ →
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        1 < pseudoEqWeight p) ∧
      (p.β = p.α * (p.ζ + 1) - p.γ →
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 1) ∧
      (p.α * (p.ζ + 1) - p.γ < p.β → p.β < p.α →
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
        ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 0) ∧
      (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p < 0)) := rfl

@[simp, grind =] theorem regimeThreeDiagram_iff {p : BiochemicalParams} :
    RegimeThreeDiagram p ↔ (0 < p.α * (p.ζ + 1) - p.γ ∧ p.α * (p.ζ + 1) - p.γ < p.α ∧
      (p.β < p.α * (p.ζ + 1) - p.γ →
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        1 < pseudoEqWeight p) ∧
      (p.β = p.α * (p.ζ + 1) - p.γ →
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 1) ∧
      (p.α * (p.ζ + 1) - p.γ < p.β → p.β < p.α →
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
        ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p = 0) ∧
      (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
        pseudoEqWeight p < 0)) := Iff.rfl

/-- Regime 4 (`α * (ζ + 1) ≤ γ`) three-phase equilibrium classification on `β > 0`. -/
def RegimeFourDiagram (p : BiochemicalParams) : Prop :=
  p.α * (p.ζ + 1) - p.γ ≤ 0 ∧ ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
  (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧ ODE.IsFilippovPseudoEquilibrium sigmaBoundary
      (fun _ ↦ switchingNormal) (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
  (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
    pseudoEqWeight p = 0) ∧
  (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    pseudoEqWeight p < 0)

theorem regimeFourDiagram_def (p : BiochemicalParams) :
    RegimeFourDiagram p = (p.α * (p.ζ + 1) - p.γ ≤ 0 ∧
      ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
      (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
        ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        pseudoEqWeight p = 0) ∧
      (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        pseudoEqWeight p < 0)) := rfl

@[simp, grind =] theorem regimeFourDiagram_iff {p : BiochemicalParams} :
    RegimeFourDiagram p ↔ (p.α * (p.ζ + 1) - p.γ ≤ 0 ∧
      ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
      (p.β < p.α → ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 ∧
        ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) (pseudoEq p)) ∧
      (p.β = p.α → ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ∧
        pseudoEqWeight p = 0) ∧
      (p.α < p.β → ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
        pseudoEqWeight p < 0)) := Iff.rfl

/-- Regime 1 equilibrium diagram theorem (`γ < α * ζ`). -/
theorem equilibria_regime_one {p : BiochemicalParams} (h : p.γ < p.α * p.ζ) :
    RegimeOneDiagram p := by
  have hord : p.α < p.α * (p.ζ + 1) - p.γ := by linarith
  refine ⟨hord, fun hβ ↦ ⟨(isRegularEquilibrium_eqMinus_iff p).mpr hβ,
    (isVirtualEquilibrium_eqPlus_iff p).mpr (hβ.trans hord),
    pseudoEqWeight_lt_zero_of_neg_den h hβ⟩, fun hβ ↦ ?_, fun hβ1 hβ2 ↦ ?_,
    fun hβ ↦ ⟨(isVirtualEquilibrium_eqMinus_iff p).mpr (hβ ▸ hord),
      (isBoundaryEquilibrium_eqPlus_iff p).mpr hβ, pseudoEqWeight_eq_one_of_eq h.ne hβ⟩,
    fun hβ ↦ ⟨(isVirtualEquilibrium_eqMinus_iff p).mpr (hord.trans hβ),
      (isRegularEquilibrium_eqPlus_iff p).mpr hβ, one_lt_pseudoEqWeight_of_neg_den h hβ⟩⟩
  · exact ⟨(isBoundaryEquilibrium_eqMinus_iff p).mpr hβ,
      (isVirtualEquilibrium_eqPlus_iff p).mpr (hβ ▸ hord), pseudoEqWeight_eq_zero_of_eq hβ⟩
  · obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_oscillatory hβ1 hβ2
    exact ⟨(isVirtualEquilibrium_eqMinus_iff p).mpr hβ1,
      (isVirtualEquilibrium_eqPlus_iff p).mpr hβ2,
      hw0, hw1, isFilippovPseudoEquilibrium_pseudoEq_of_oscillatory hβ1 hβ2⟩

/-- Regime 2 equilibrium diagram theorem (`γ = α * ζ`). -/
theorem equilibria_regime_two {p : BiochemicalParams} (h : p.γ = p.α * p.ζ) :
    RegimeTwoDiagram p := by
  have heq : p.α * (p.ζ + 1) - p.γ = p.α := by linarith
  refine ⟨heq, fun hβ ↦ ⟨(isRegularEquilibrium_eqMinus_iff p).mpr hβ,
    (isVirtualEquilibrium_eqPlus_iff p).mpr (by linarith)⟩,
    fun hβ ↦ ⟨(isBoundaryEquilibrium_eqMinus_iff p).mpr hβ,
      (isBoundaryEquilibrium_eqPlus_iff p).mpr (hβ.trans heq.symm)⟩,
    fun hβ ↦ ⟨(isVirtualEquilibrium_eqMinus_iff p).mpr hβ,
      (isRegularEquilibrium_eqPlus_iff p).mpr (by linarith)⟩⟩

/-- Regime 3 equilibrium diagram theorem (`α * ζ < γ < α * (ζ + 1)`). -/
theorem equilibria_regime_three {p : BiochemicalParams}
    (h1 : p.α * p.ζ < p.γ) (h2 : p.γ < p.α * (p.ζ + 1)) :
    RegimeThreeDiagram p := by
  have hpos : 0 < p.α * (p.ζ + 1) - p.γ := sub_pos.mpr h2
  have hord : p.α * (p.ζ + 1) - p.γ < p.α := by linarith
  refine ⟨hpos, hord, fun hβ ↦ ⟨(isRegularEquilibrium_eqMinus_iff p).mpr (hβ.trans hord),
    (isVirtualEquilibrium_eqPlus_iff p).mpr hβ, one_lt_pseudoEqWeight_of_pos_den h1 hβ⟩,
    fun hβ ↦ ⟨(isRegularEquilibrium_eqMinus_iff p).mpr (hβ ▸ hord),
      (isBoundaryEquilibrium_eqPlus_iff p).mpr hβ, pseudoEqWeight_eq_one_of_eq h1.ne' hβ⟩,
    fun hβ1 hβ2 ↦ ?_,
    fun hβ ↦ ⟨(isBoundaryEquilibrium_eqMinus_iff p).mpr hβ,
      (isRegularEquilibrium_eqPlus_iff p).mpr (hβ ▸ hord), pseudoEqWeight_eq_zero_of_eq hβ⟩,
    fun hβ ↦ ⟨(isVirtualEquilibrium_eqMinus_iff p).mpr hβ,
      (isRegularEquilibrium_eqPlus_iff p).mpr (hord.trans hβ),
      pseudoEqWeight_lt_zero_of_pos_den h1 hβ⟩⟩
  obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_bistable hβ1 hβ2
  exact ⟨(isRegularEquilibrium_eqMinus_iff p).mpr hβ2,
    (isRegularEquilibrium_eqPlus_iff p).mpr hβ1,
    hw0, hw1, isFilippovPseudoEquilibrium_pseudoEq_of_bistable hβ1 hβ2⟩

/-- Regime 4 equilibrium diagram theorem (`α * (ζ + 1) ≤ γ`). -/
theorem equilibria_regime_four {p : BiochemicalParams} (h : p.α * (p.ζ + 1) ≤ p.γ) :
    RegimeFourDiagram p := by
  have hnonpos : p.α * (p.ζ + 1) - p.γ ≤ 0 := sub_nonpos.mpr h
  have hgt : p.α * p.ζ < p.γ := by linarith [p.α_pos]
  have hplus_reg : ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) :=
    (isRegularEquilibrium_eqPlus_iff p).mpr (hnonpos.trans_lt p.β_pos)
  refine ⟨hnonpos, hplus_reg, fun hβ ↦ ?_,
    fun hβ ↦ ⟨(isBoundaryEquilibrium_eqMinus_iff p).mpr hβ, pseudoEqWeight_eq_zero_of_eq hβ⟩,
    fun hβ ↦ ⟨(isVirtualEquilibrium_eqMinus_iff p).mpr hβ,
      pseudoEqWeight_lt_zero_of_pos_den hgt hβ⟩⟩
  have hβ1 : p.α * (p.ζ + 1) - p.γ < p.β := hnonpos.trans_lt p.β_pos
  obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_bistable hβ1 hβ
  exact ⟨(isRegularEquilibrium_eqMinus_iff p).mpr hβ, hw0, hw1,
    isFilippovPseudoEquilibrium_pseudoEq_of_bistable hβ1 hβ⟩

/-- **Four-Regime `(β, γ)` Equilibria Diagram**:
partitions `(0, ∞)` into four exhaustive `γ`-regimes
(`γ < α * ζ`, `γ = α * ζ`, `α * ζ < γ < α * (ζ + 1)`, and `α * (ζ + 1) ≤ γ`) and establishes
the complete equilibrium and pseudo-equilibrium taxonomy in each regime. -/
theorem equilibria_regime_classification (p : BiochemicalParams) :
    (p.γ < p.α * p.ζ ∨ p.γ = p.α * p.ζ ∨
      (p.α * p.ζ < p.γ ∧ p.γ < p.α * (p.ζ + 1)) ∨ p.α * (p.ζ + 1) ≤ p.γ) ∧
    (p.γ < p.α * p.ζ → RegimeOneDiagram p) ∧
    (p.γ = p.α * p.ζ → RegimeTwoDiagram p) ∧
    (p.α * p.ζ < p.γ → p.γ < p.α * (p.ζ + 1) → RegimeThreeDiagram p) ∧
    (p.α * (p.ζ + 1) ≤ p.γ → RegimeFourDiagram p) := by
  refine ⟨?_, equilibria_regime_one, equilibria_regime_two, equilibria_regime_three,
    equilibria_regime_four⟩
  rcases lt_trichotomy p.γ (p.α * p.ζ) with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_or_ge p.γ (p.α * (p.ζ + 1)) with h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr h2))

private lemma demo_params_summary (γ : ℝ) (hγ : 0 < γ) :
    let p := bifurcationDemoParams γ hγ
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ∧
    (γ < 0.6 → 1 < pseudoEqWeight p) ∧
    (0.6 < γ → pseudoEqWeight p < 0) := by
  intro p
  have hα : p.α = 0.3 := bifurcationDemoParams_α γ hγ
  have hβ : p.β = 1 := bifurcationDemoParams_β γ hγ
  have hγ' : p.γ = γ := bifurcationDemoParams_γ γ hγ
  have hζ : p.ζ = 2 := bifurcationDemoParams_ζ γ hγ
  rw [isVirtualEquilibrium_eqMinus_iff, isRegularEquilibrium_eqPlus_iff,
    pseudoEqWeight_apply, hα, hβ, hγ', hζ]
  refine ⟨by norm_num, by linarith, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [one_lt_div_of_neg (by linarith)]; linarith
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- Instantiation on `bifurcationDemoParams_0_5` (`γ = 0.5`): `bifurcationParams β 0.5` traverses
`RegimeOneDiagram` (`0.3 < β < 0.4`), and at `β = 1` `eqMinus` is virtual, `eqPlus` is regular,
and `1 < pseudoEqWeight`. -/
theorem bifurcationDemoParams_0_5_classification :
    (∀ β : ℝ, ∀ hβ : 0 < β, RegimeOneDiagram (bifurcationParams β 0.5 hβ (by norm_num))) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair bifurcationDemoParams_0_5)
      (eqMinus bifurcationDemoParams_0_5) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair bifurcationDemoParams_0_5)
      (eqPlus bifurcationDemoParams_0_5) ∧
    1 < pseudoEqWeight bifurcationDemoParams_0_5 := by
  obtain ⟨hv, hr, hpw, _⟩ := demo_params_summary 0.5 (by norm_num)
  exact ⟨fun β hβ ↦ equilibria_regime_one (by simp; norm_num), hv, hr, hpw (by norm_num)⟩

/-- Instantiation on `bifurcationDemoParams_0_6` (`γ = 0.6`): `bifurcationParams β 0.6` traverses
`RegimeTwoDiagram` (simultaneous boundary equilibria at `β = 0.3`), and at `β = 1` `eqMinus` is
virtual and `eqPlus` is regular. -/
theorem bifurcationDemoParams_0_6_classification :
    (∀ β : ℝ, ∀ hβ : 0 < β, RegimeTwoDiagram (bifurcationParams β 0.6 hβ (by norm_num))) ∧
    (let p0 := bifurcationParams 0.3 0.6 (by norm_num) (by norm_num)
     ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p0) (eqMinus p0) ∧
     ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p0) (eqPlus p0)) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair bifurcationDemoParams_0_6)
      (eqMinus bifurcationDemoParams_0_6) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair bifurcationDemoParams_0_6)
      (eqPlus bifurcationDemoParams_0_6) := by
  obtain ⟨hv, hr, _⟩ := demo_params_summary 0.6 (by norm_num)
  refine ⟨fun β hβ ↦ equilibria_regime_two (by simp; norm_num), ?_, hv, hr⟩
  exact (equilibria_regime_two (p := bifurcationParams 0.3 0.6 (by norm_num) (by norm_num))
    (by simp; norm_num)).2.2.1 (by simp)

/-- Instantiation on `bifurcationDemoParams_0_8` (`γ = 0.8`): `bifurcationParams β 0.8` traverses
`RegimeThreeDiagram` (`0.1 < β < 0.3`), and at `β = 1` `eqMinus` is virtual, `eqPlus` is regular,
and `pseudoEqWeight < 0`. -/
theorem bifurcationDemoParams_0_8_classification :
    (∀ β : ℝ, ∀ hβ : 0 < β, RegimeThreeDiagram (bifurcationParams β 0.8 hβ (by norm_num))) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair bifurcationDemoParams_0_8)
      (eqMinus bifurcationDemoParams_0_8) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair bifurcationDemoParams_0_8)
      (eqPlus bifurcationDemoParams_0_8) ∧
    pseudoEqWeight bifurcationDemoParams_0_8 < 0 := by
  obtain ⟨hv, hr, _, hpw⟩ := demo_params_summary 0.8 (by norm_num)
  exact ⟨fun β hβ ↦ equilibria_regime_three (by simp; norm_num) (by simp; norm_num),
    hv, hr, hpw (by norm_num)⟩

/-- Instantiation on `bifurcationDemoParams_1_0` (`γ = 1.0`): `bifurcationParams β 1` traverses
`RegimeFourDiagram` (`0 < β < 0.3`), and at `β = 1` `eqMinus` is virtual, `eqPlus` is regular,
and `pseudoEqWeight < 0`. -/
theorem bifurcationDemoParams_1_0_classification :
    (∀ β : ℝ, ∀ hβ : 0 < β, RegimeFourDiagram (bifurcationParams β 1 hβ (by norm_num))) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair bifurcationDemoParams_1_0)
      (eqMinus bifurcationDemoParams_1_0) ∧
    ODE.IsRegularEquilibrium regionPartition (fieldPair bifurcationDemoParams_1_0)
      (eqPlus bifurcationDemoParams_1_0) ∧
    pseudoEqWeight bifurcationDemoParams_1_0 < 0 := by
  obtain ⟨hv, hr, _, hpw⟩ := demo_params_summary 1 (by norm_num)
  exact ⟨fun β hβ ↦ equilibria_regime_four (by simp; norm_num), hv, hr, hpw (by norm_num)⟩

end BifurcationClassification

end Papers.arxiv_2603_00779

end
