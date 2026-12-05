module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.ModelAlgebra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The GPR Continuum Model and Constitutive Closures

This module formalizes the continuum Godunov–Peshkov–Romenski (GPR) unified continuum mechanics
state spaces, Boscheri fixed-grid density-recovered reduction, normed real vector-space structures
on `ConsBlock` and `ReducedGPRState`, standard stiffened-gas and Barton–Romenski hyperelastic
constitutive closures, thermodynamic pressure and temperature potential derivatives, and universal
isochoricity of the distortion relaxation source for `arXiv:2610.34755` in Lean under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_34755.CompleteGPRState`, `Papers.arxiv_2610_34755.ConsBlock`,
  `Papers.arxiv_2610_34755.ReducedGPRState`, `Papers.arxiv_2610_34755.GPRClosure`:
  complete and reduced GPR state spaces with `NormedAddCommGroup` and `NormedSpace ℝ` instances,
  isometric product equivalences, algebraic density/velocity recovery, physical fluxes, and
  constitutive closure records.
* `Papers.arxiv_2610_34755.IsIsochoricSource`,
  `Papers.arxiv_2610_34755.frobeniusInner_cofactor_mul_distortionDev`,
  `Papers.arxiv_2610_34755.stiffenedGas_eos_iff`,
  `Papers.arxiv_2610_34755.hasDerivAt_stiffenedGasEnergy_density`,
  `Papers.arxiv_2610_34755.StiffenedGasEOS`,
  `Papers.arxiv_2610_34755.stiffenedGasGPRClosure`,
  `Papers.arxiv_2610_34755.barton_invariant_identity`,
  `Papers.arxiv_2610_34755.hasDerivAt_bartonEnergy_entropy`,
  `Papers.arxiv_2610_34755.hasDerivAt_bartonEnergy_density`,
  `Papers.arxiv_2610_34755.BartonRomenskiEOS`,
  `Papers.arxiv_2610_34755.bartonRomenskiGPRClosure`: universal isochoricity of standard
  relaxation sources, thermodynamic pressure/temperature derivative laws, and concrete
  stiffened-gas and Barton–Romenski closures with admissibility witnesses.

## Source correspondence

* Section 2.1–2.2 (`\label{sec:model}`, `\label{eq:full-GPR-energy-state}`–
  `\label{eq:J-thermal-relaxation}`, Remark `\label{rem:model-EOS-scope}`):
  `CompleteGPRState`, `shearStress`, `thermalStress`, `IsIsochoricSource`, `distortionMetric`,
  `distortionDev`, `shearInvariant`, `frobeniusInner_cofactor_mul_distortionDev`,
  `energyRelaxationSourceA`, `standardDistortionSource`, `stiffenedGas_eos_iff`,
  `hasDerivAt_stiffenedGasEnergy_density`, `StiffenedGasEOS`, `stiffenedGasGPRClosure`,
  `barton_invariant_identity`, `hasDerivAt_bartonEnergy_entropy`,
  `hasDerivAt_bartonEnergy_density`, `BartonRomenskiEOS`, `bartonRomenskiGPRClosure`.
* Section 3.1.1 (`\label{sec:Boscheri-reduction}`, `\label{eq:model-state}`–`\label{eq:gpr}`):
  `ConsBlock`, `ReducedGPRState`, `recoveredDet`, `recoveredDensity`, `recoveredVelocity`,
  `physMassFlux`, `GPRClosure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix

/-! ### 1. Complete & Reduced GPR States, Physical Fluxes, and Closures -/

section GPRStatesAndClosures

/-- Complete three-dimensional energy-primary GPR state `Q_E = (ρ, m, E, A, J)`. -/
@[ext]
structure CompleteGPRState where
  /-- Mass density `ρ`. -/
  ρ : ℝ
  /-- Momentum density `m = ρ v`. -/
  m : Fin 3 → ℝ
  /-- Total energy density `\mathcal{E}`. -/
  totalEnergy : ℝ
  /-- Distortion tensor `A`. -/
  A : Matrix (Fin 3) (Fin 3) ℝ
  /-- Thermal impulse vector `J`. -/
  J : Fin 3 → ℝ

/-- Conservative momentum-energy block `Y = (m, \mathcal{E})^T` of the reduced GPR system. -/
@[ext]
structure ConsBlock where
  /-- Momentum density vector `m ∈ ℝ^3`. -/
  m : Fin 3 → ℝ
  /-- Total energy density `\mathcal{E} ∈ ℝ`. -/
  totalEnergy : ℝ

namespace ConsBlock

/-- Zero conservative block. -/
instance : Zero ConsBlock := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `ConsBlock`. -/
instance : Add ConsBlock := ⟨fun X Y ↦ ⟨X.m + Y.m, X.totalEnergy + Y.totalEnergy⟩⟩

/-- Componentwise negation on `ConsBlock`. -/
instance : Neg ConsBlock := ⟨fun X ↦ ⟨-X.m, -X.totalEnergy⟩⟩

/-- Componentwise subtraction on `ConsBlock`. -/
instance : Sub ConsBlock := ⟨fun X Y ↦ ⟨X.m - Y.m, X.totalEnergy - Y.totalEnergy⟩⟩

/-- Natural-number scalar multiplication on `ConsBlock`. -/
instance : SMul ℕ ConsBlock := ⟨fun n X ↦ ⟨n • X.m, n • X.totalEnergy⟩⟩

/-- Integer scalar multiplication on `ConsBlock`. -/
instance : SMul ℤ ConsBlock := ⟨fun z X ↦ ⟨z • X.m, z • X.totalEnergy⟩⟩

/-- Real scalar multiplication on `ConsBlock`. -/
instance : SMul ℝ ConsBlock := ⟨fun c X ↦ ⟨c • X.m, c * X.totalEnergy⟩⟩

@[simp, grind =] theorem zero_m : (0 : ConsBlock).m = 0 := rfl
@[simp, grind =] theorem zero_totalEnergy : (0 : ConsBlock).totalEnergy = 0 := rfl
@[simp, grind =] theorem add_m (X Y : ConsBlock) : (X + Y).m = X.m + Y.m := rfl
@[simp, grind =] theorem add_totalEnergy (X Y : ConsBlock) :
    (X + Y).totalEnergy = X.totalEnergy + Y.totalEnergy := rfl
@[simp, grind =] theorem neg_m (X : ConsBlock) : (-X).m = -X.m := rfl
@[simp, grind =] theorem neg_totalEnergy (X : ConsBlock) : (-X).totalEnergy = -X.totalEnergy := rfl
@[simp, grind =] theorem sub_m (X Y : ConsBlock) : (X - Y).m = X.m - Y.m := rfl
@[simp, grind =] theorem sub_totalEnergy (X Y : ConsBlock) :
    (X - Y).totalEnergy = X.totalEnergy - Y.totalEnergy := rfl
@[simp, grind =] theorem smul_m (c : ℝ) (X : ConsBlock) : (c • X).m = c • X.m := rfl
@[simp, grind =] theorem smul_totalEnergy (c : ℝ) (X : ConsBlock) :
    (c • X).totalEnergy = c * X.totalEnergy := rfl
@[simp, grind =] theorem nsmul_m (n : ℕ) (X : ConsBlock) : (n • X).m = n • X.m := rfl
@[simp, grind =] theorem nsmul_totalEnergy (n : ℕ) (X : ConsBlock) :
    (n • X).totalEnergy = n • X.totalEnergy := rfl
@[simp, grind =] theorem zsmul_m (z : ℤ) (X : ConsBlock) : (z • X).m = z • X.m := rfl
@[simp, grind =] theorem zsmul_totalEnergy (z : ℤ) (X : ConsBlock) :
    (z • X).totalEnergy = z • X.totalEnergy := rfl

/-- Abelian group structure on `ConsBlock`. -/
instance : AddCommGroup ConsBlock where
  add_assoc X Y Z := by ext <;> simp [add_assoc]
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  nsmul n X := n • X
  nsmul_zero X := by ext <;> simp
  nsmul_succ n X := by ext <;> simp [add_smul]
  zsmul z X := z • X
  zsmul_zero' X := by ext <;> simp
  zsmul_succ' n X := by ext <;> simp [Nat.cast_add, add_smul]
  zsmul_neg' n X := by ext <;> simp [Int.negSucc_eq, add_smul]
  neg_add_cancel X := by ext <;> simp
  sub_eq_add_neg X Y := by ext <;> simp [sub_eq_add_neg]
  add_comm X Y := by ext <;> simp [add_comm]

/-- Real vector space structure on `ConsBlock`. -/
instance : Module ℝ ConsBlock where
  one_smul X := by ext <;> simp
  mul_smul a b X := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a X Y := by ext <;> simp [mul_add]
  add_smul a b X := by ext <;> simp [add_mul]
  zero_smul X := by ext <;> simp

/-- Canonical componentwise supremum norm on `ConsBlock`. -/
noncomputable instance : Norm ConsBlock := ⟨fun X ↦ ‖(X.m, X.totalEnergy)‖⟩

/-- Definitional equation for the norm on `ConsBlock`. -/
theorem norm_def (X : ConsBlock) : ‖X‖ = ‖(X.m, X.totalEnergy)‖ := rfl

/-- Normed-space core axioms for `ConsBlock`. -/
theorem normSpaceCore : NormedSpace.Core ℝ ConsBlock where
  norm_nonneg X := norm_nonneg (X.m, X.totalEnergy)
  norm_smul c X := norm_smul c (X.m, X.totalEnergy)
  norm_triangle X Y := norm_add_le (X.m, X.totalEnergy) (Y.m, Y.totalEnergy)
  norm_eq_zero_iff X := by
    rw [norm_def, norm_eq_zero, Prod.mk_eq_zero]
    exact ⟨fun ⟨hm, hE⟩ ↦ by ext <;> [exact congrFun hm _; exact hE],
      fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Canonical normed abelian group structure on `ConsBlock`. -/
noncomputable instance : NormedAddCommGroup ConsBlock :=
  NormedAddCommGroup.ofCore normSpaceCore

/-- Canonical real normed vector space structure on `ConsBlock`. -/
noncomputable instance : NormedSpace ℝ ConsBlock :=
  NormedSpace.ofCore normSpaceCore

/-- Linear isometric equivalence between `ConsBlock` and `(Fin 3 → ℝ) × ℝ`. -/
noncomputable def equivProd : ConsBlock ≃ₗᵢ[ℝ] (Fin 3 → ℝ) × ℝ where
  toFun X := (X.m, X.totalEnergy)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c X := by simp
  norm_map' _ := rfl

/-- Evaluation of `ConsBlock.equivProd`. -/
@[simp] theorem equivProd_apply (X : ConsBlock) : equivProd X = (X.m, X.totalEnergy) := rfl

/-- Evaluation of `ConsBlock.equivProd.symm`. -/
@[simp] theorem equivProd_symm_apply (p : (Fin 3 → ℝ) × ℝ) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

end ConsBlock

/-- Boscheri reduced GPR state `U = (Y, A, J)^T`, evolving `Y = (m, \mathcal{E})^T`, distortion `A`,
and thermal impulse `J`, while recovering density algebraically via `ρ = ρ₀ \det A`. -/
@[ext]
structure ReducedGPRState where
  /-- Conservative momentum-energy block `Y = (m, \mathcal{E})^T`. -/
  Y : ConsBlock
  /-- `3 × 3` distortion matrix `A`. -/
  A : Matrix (Fin 3) (Fin 3) ℝ
  /-- Thermal impulse vector `J ∈ ℝ^3`. -/
  J : Fin 3 → ℝ

namespace ReducedGPRState

/-- Zero reduced state. -/
instance : Zero ReducedGPRState := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `ReducedGPRState`. -/
instance : Add ReducedGPRState := ⟨fun U V ↦ ⟨U.Y + V.Y, U.A + V.A, U.J + V.J⟩⟩

/-- Componentwise negation on `ReducedGPRState`. -/
instance : Neg ReducedGPRState := ⟨fun U ↦ ⟨-U.Y, -U.A, -U.J⟩⟩

/-- Componentwise subtraction on `ReducedGPRState`. -/
instance : Sub ReducedGPRState := ⟨fun U V ↦ ⟨U.Y - V.Y, U.A - V.A, U.J - V.J⟩⟩

/-- Natural-number scalar multiplication on `ReducedGPRState`. -/
instance : SMul ℕ ReducedGPRState := ⟨fun n U ↦ ⟨n • U.Y, n • U.A, n • U.J⟩⟩

/-- Integer scalar multiplication on `ReducedGPRState`. -/
instance : SMul ℤ ReducedGPRState := ⟨fun z U ↦ ⟨z • U.Y, z • U.A, z • U.J⟩⟩

/-- Real scalar multiplication on `ReducedGPRState`. -/
instance : SMul ℝ ReducedGPRState := ⟨fun c U ↦ ⟨c • U.Y, c • U.A, c • U.J⟩⟩

@[simp, grind =] theorem zero_Y : (0 : ReducedGPRState).Y = 0 := rfl
@[simp, grind =] theorem zero_A : (0 : ReducedGPRState).A = 0 := rfl
@[simp, grind =] theorem zero_J : (0 : ReducedGPRState).J = 0 := rfl
@[simp, grind =] theorem add_Y (U V : ReducedGPRState) : (U + V).Y = U.Y + V.Y := rfl
@[simp, grind =] theorem add_A (U V : ReducedGPRState) : (U + V).A = U.A + V.A := rfl
@[simp, grind =] theorem add_J (U V : ReducedGPRState) : (U + V).J = U.J + V.J := rfl
@[simp, grind =] theorem neg_Y (U : ReducedGPRState) : (-U).Y = -U.Y := rfl
@[simp, grind =] theorem neg_A (U : ReducedGPRState) : (-U).A = -U.A := rfl
@[simp, grind =] theorem neg_J (U : ReducedGPRState) : (-U).J = -U.J := rfl
@[simp, grind =] theorem sub_Y (U V : ReducedGPRState) : (U - V).Y = U.Y - V.Y := rfl
@[simp, grind =] theorem sub_A (U V : ReducedGPRState) : (U - V).A = U.A - V.A := rfl
@[simp, grind =] theorem sub_J (U V : ReducedGPRState) : (U - V).J = U.J - V.J := rfl
@[simp, grind =] theorem smul_Y (c : ℝ) (U : ReducedGPRState) : (c • U).Y = c • U.Y := rfl
@[simp, grind =] theorem smul_A (c : ℝ) (U : ReducedGPRState) : (c • U).A = c • U.A := rfl
@[simp, grind =] theorem smul_J (c : ℝ) (U : ReducedGPRState) : (c • U).J = c • U.J := rfl
@[simp, grind =] theorem nsmul_Y (n : ℕ) (U : ReducedGPRState) : (n • U).Y = n • U.Y := rfl
@[simp, grind =] theorem nsmul_A (n : ℕ) (U : ReducedGPRState) : (n • U).A = n • U.A := rfl
@[simp, grind =] theorem nsmul_J (n : ℕ) (U : ReducedGPRState) : (n • U).J = n • U.J := rfl
@[simp, grind =] theorem zsmul_Y (z : ℤ) (U : ReducedGPRState) : (z • U).Y = z • U.Y := rfl
@[simp, grind =] theorem zsmul_A (z : ℤ) (U : ReducedGPRState) : (z • U).A = z • U.A := rfl
@[simp, grind =] theorem zsmul_J (z : ℤ) (U : ReducedGPRState) : (z • U).J = z • U.J := rfl

/-- Abelian group structure on `ReducedGPRState`. -/
instance : AddCommGroup ReducedGPRState where
  add_assoc U V W := by ext <;> simp [add_assoc]
  zero_add U := by ext <;> simp
  add_zero U := by ext <;> simp
  nsmul n U := n • U
  nsmul_zero U := by ext <;> simp
  nsmul_succ n U := by ext <;> simp [add_smul, -nsmul_eq_mul]
  zsmul z U := z • U
  zsmul_zero' U := by ext <;> simp
  zsmul_succ' n U := by ext <;> simp [Nat.cast_add, add_smul, -zsmul_eq_mul, -nsmul_eq_mul]
  zsmul_neg' n U := by ext <;> simp [Int.negSucc_eq, add_smul, -zsmul_eq_mul, -nsmul_eq_mul]
  neg_add_cancel U := by ext <;> simp
  sub_eq_add_neg U V := by ext <;> simp [sub_eq_add_neg]
  add_comm U V := by ext <;> simp [add_comm]

/-- Real vector space structure on `ReducedGPRState`. -/
instance : Module ℝ ReducedGPRState where
  one_smul U := by ext <;> simp
  mul_smul a b U := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a U V := by ext <;> simp [mul_add]
  add_smul a b U := by ext <;> simp [add_mul]
  zero_smul U := by ext <;> simp

/-- Canonical componentwise supremum norm on `ReducedGPRState`. -/
noncomputable instance : Norm ReducedGPRState :=
  ⟨fun U ↦ ‖(U.Y, ((fun i j ↦ U.A i j), U.J))‖⟩

/-- Definitional equation for the norm on `ReducedGPRState`. -/
theorem norm_def (U : ReducedGPRState) :
    ‖U‖ = ‖(U.Y, ((fun i j ↦ U.A i j), U.J))‖ := rfl

/-- Normed-space core axioms for `ReducedGPRState`. -/
theorem normSpaceCore : NormedSpace.Core ℝ ReducedGPRState where
  norm_nonneg U := norm_nonneg (U.Y, ((fun i j ↦ U.A i j), U.J))
  norm_smul c U := norm_smul c (U.Y, ((fun i j ↦ U.A i j), U.J))
  norm_triangle U V :=
    norm_add_le (U.Y, ((fun i j ↦ U.A i j), U.J)) (V.Y, ((fun i j ↦ V.A i j), V.J))
  norm_eq_zero_iff U := by
    rw [norm_def, norm_eq_zero, Prod.mk_eq_zero, Prod.mk_eq_zero]
    refine ⟨fun ⟨hY, hA, hJ⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
    ext i j
    · exact congrArg (fun Y ↦ Y.m i) hY
    · exact congrArg ConsBlock.totalEnergy hY
    · exact congrFun (congrFun hA i) j
    · exact congrFun hJ i

/-- Canonical normed abelian group structure on `ReducedGPRState`. -/
noncomputable instance : NormedAddCommGroup ReducedGPRState :=
  NormedAddCommGroup.ofCore normSpaceCore

/-- Canonical real normed vector space structure on `ReducedGPRState`. -/
noncomputable instance : NormedSpace ℝ ReducedGPRState :=
  NormedSpace.ofCore normSpaceCore

/-- Linear isometric equivalence between `ReducedGPRState` and
`ConsBlock × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ))`. -/
noncomputable def equivProd :
    ReducedGPRState ≃ₗᵢ[ℝ] ConsBlock × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun U := (U.Y, ((fun i j ↦ U.A i j), U.J))
  invFun p := ⟨p.1, Matrix.of p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by ext <;> simp
  norm_map' _ := rfl

/-- Evaluation of `ReducedGPRState.equivProd`. -/
@[simp] theorem equivProd_apply (U : ReducedGPRState) :
    equivProd U = (U.Y, ((fun i j ↦ U.A i j), U.J)) := rfl

/-- Evaluation of `ReducedGPRState.equivProd.symm`. -/
@[simp] theorem equivProd_symm_apply (p : ConsBlock × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ))) :
    equivProd.symm p = ⟨p.1, Matrix.of p.2.1, p.2.2⟩ := rfl

/-- Projection from `CompleteGPRState` to `ReducedGPRState` discarding the independent density
component. -/
def ofComplete (Q : CompleteGPRState) : ReducedGPRState :=
  ⟨⟨Q.m, Q.totalEnergy⟩, Q.A, Q.J⟩

/-- Definitional equation for `ReducedGPRState.ofComplete`. -/
theorem ofComplete_def (Q : CompleteGPRState) :
    ofComplete Q = ⟨⟨Q.m, Q.totalEnergy⟩, Q.A, Q.J⟩ := rfl

/-- Reconstruction of a `CompleteGPRState` from a `ReducedGPRState` via `ρ = ρ₀ \det A`. -/
noncomputable def toComplete (ρ₀ : ℝ) (U : ReducedGPRState) : CompleteGPRState :=
  ⟨ρ₀ * U.A.det, U.Y.m, U.Y.totalEnergy, U.A, U.J⟩

/-- Definitional equation for `ReducedGPRState.toComplete`. -/
theorem toComplete_def (ρ₀ : ℝ) (U : ReducedGPRState) :
    toComplete ρ₀ U = ⟨ρ₀ * U.A.det, U.Y.m, U.Y.totalEnergy, U.A, U.J⟩ := rfl

@[simp, grind =]
theorem ofComplete_toComplete (ρ₀ : ℝ) (U : ReducedGPRState) :
    ofComplete (toComplete ρ₀ U) = U := rfl

end ReducedGPRState

/-- Recovered determinant `g(U) = \det A` of a reduced GPR state `U`. -/
def recoveredDet (U : ReducedGPRState) : ℝ := U.A.det

/-- Definitional equation for `recoveredDet`. -/
@[simp, grind =]
theorem recoveredDet_def (U : ReducedGPRState) : recoveredDet U = U.A.det := rfl

/-- Algebraically recovered mass density `ρ(U) = ρ₀ \det A` of a reduced GPR state `U`. -/
def recoveredDensity (ρ₀ : ℝ) (U : ReducedGPRState) : ℝ := ρ₀ * U.A.det

/-- Definitional equation for `recoveredDensity`. -/
@[simp, grind =]
theorem recoveredDensity_def (ρ₀ : ℝ) (U : ReducedGPRState) :
    recoveredDensity ρ₀ U = ρ₀ * U.A.det := rfl

/-- Recovered material velocity `v(U) = m / ρ` of a reduced GPR state `U`. -/
noncomputable def recoveredVelocity (ρ₀ : ℝ) (U : ReducedGPRState) : Fin 3 → ℝ :=
  (recoveredDensity ρ₀ U)⁻¹ • U.Y.m

/-- Definitional equation for `recoveredVelocity`. -/
theorem recoveredVelocity_def (ρ₀ : ℝ) (U : ReducedGPRState) :
    recoveredVelocity ρ₀ U = (recoveredDensity ρ₀ U)⁻¹ • U.Y.m := rfl

/-- Physical normal mass flux `ρ (v ⬝ᵥ n)` associated with a reduced GPR state `U`. -/
noncomputable def physMassFlux (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  recoveredDensity ρ₀ U * (recoveredVelocity ρ₀ U ⬝ᵥ n)

/-- Definitional equation for `physMassFlux`. -/
theorem physMassFlux_def (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    physMassFlux ρ₀ U n = recoveredDensity ρ₀ U * (recoveredVelocity ρ₀ U ⬝ᵥ n) := rfl

/-- On states with `ρ₀ ≠ 0` and `\det A ≠ 0`, the physical normal mass flux equals the normal
momentum `m ⬝ᵥ n`. -/
theorem physMassFlux_eq_mul_det_pos {ρ₀ : ℝ} {U : ReducedGPRState} (hρ₀ : ρ₀ ≠ 0)
    (hA : U.A.det ≠ 0) (n : Fin 3 → ℝ) :
    physMassFlux ρ₀ U n = U.Y.m ⬝ᵥ n := by
  have hρ : recoveredDensity ρ₀ U ≠ 0 := mul_ne_zero hρ₀ hA
  rw [physMassFlux_def, recoveredVelocity_def, smul_dotProduct, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hρ, one_mul]

/-- Exact proportionality `physMassFlux ρ₀ U n = ρ₀ * physDetFlux U.A (recoveredVelocity ρ₀ U) n`
between physical mass flux and physical determinant flux. -/
theorem physMassFlux_eq_rho0_mul_physDetFlux (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    physMassFlux ρ₀ U n = ρ₀ * physDetFlux U.A (recoveredVelocity ρ₀ U) n := by
  rw [physMassFlux_def, recoveredDensity_def, physDetFlux_def, mul_assoc]

/-- GPR flux-convention shear stress tensor `σ = A^T α_A`, i.e. `σ_{ik} = ∑_j A_{ji} α_{A,jk}`. -/
def shearStress (A alphaA : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Aᵀ * alphaA

/-- Entrywise formula `σ_{ik} = ∑_j A_{ji} α_{A,jk}` for `shearStress`. -/
@[simp, grind =]
theorem shearStress_apply (A alphaA : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) :
    shearStress A alphaA i k = ∑ j : Fin 3, A j i * alphaA j k := by
  simp [shearStress, Matrix.mul_apply, Matrix.transpose_apply]

/-- GPR flux-convention thermal stress tensor `φ = J ⊗ β_J`, i.e. `φ_{ik} = J_i β_{J,k}`. -/
def thermalStress (J betaJ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vecOuter J betaJ

/-- Entrywise formula `φ_{ik} = J_i β_{J,k}` for `thermalStress`. -/
@[simp, grind =]
theorem thermalStress_apply (J betaJ : Fin 3 → ℝ) (i k : Fin 3) :
    thermalStress J betaJ i k = J i * betaJ k := rfl

/-- Constitutive closure for the reduced GPR system, bundling the reference density `ρ₀`, pressure
`p`, temperature `T`, thermodynamic dual variables `α_A` and `β_J`, and relaxation sources `S_A`
and `S_J`. -/
@[ext]
structure GPRClosure where
  /-- Constant positive reference density `ρ₀`. -/
  ρ₀ : ℝ
  /-- Constitutive pressure `p(U)`. -/
  pressure : ReducedGPRState → ℝ
  /-- Constitutive temperature `T(U)`. -/
  temperature : ReducedGPRState → ℝ
  /-- Distortion thermodynamic dual tensor `α_A(U) = ∂_A \mathcal{E}`. -/
  alphaA : ReducedGPRState → Matrix (Fin 3) (Fin 3) ℝ
  /-- Thermal-impulse thermodynamic dual vector `β_J(U) = ∂_J \mathcal{E}`. -/
  betaJ : ReducedGPRState → (Fin 3 → ℝ)
  /-- Algebraic distortion relaxation source `S_A(U)`. -/
  sourceA : ReducedGPRState → Matrix (Fin 3) (Fin 3) ℝ
  /-- Algebraic thermal-impulse relaxation source `S_J(U) = -β_J / θ_2`. -/
  sourceJ : ReducedGPRState → (Fin 3 → ℝ)

namespace GPRClosure

/-- Physical admissibility predicate for a reduced GPR state `U` under closure `C`: positive
reference density `ρ₀ > 0`, positive distortion determinant `\det A > 0` (hence `ρ > 0`), and
positive temperature `T(U) > 0`. -/
def IsAdmissible (C : GPRClosure) (U : ReducedGPRState) : Prop :=
  0 < C.ρ₀ ∧ 0 < U.A.det ∧ 0 < C.temperature U

/-- Definitional characterization of `GPRClosure.IsAdmissible`. -/
theorem isAdmissible_iff (C : GPRClosure) (U : ReducedGPRState) :
    C.IsAdmissible U ↔ 0 < C.ρ₀ ∧ 0 < U.A.det ∧ 0 < C.temperature U := Iff.rfl

/-- On an admissible state, the algebraically recovered mass density `ρ = ρ₀ \det A` is strictly
positive. -/
theorem recoveredDensity_pos {C : GPRClosure} {U : ReducedGPRState} (h : C.IsAdmissible U) :
    0 < recoveredDensity C.ρ₀ U :=
  mul_pos h.1 h.2.1

/-- Momentum-flux tensor `f_m(U) = ρ v ⊗ v + p I_3 + σ + φ`. -/
noncomputable def momentumFluxTensor (C : GPRClosure) (U : ReducedGPRState) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := recoveredDensity C.ρ₀ U
  let v := recoveredVelocity C.ρ₀ U
  ρ • vecOuter v v + C.pressure U • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    shearStress U.A (C.alphaA U) + thermalStress U.J (C.betaJ U)

/-- Definitional equation for `GPRClosure.momentumFluxTensor`. -/
theorem momentumFluxTensor_def (C : GPRClosure) (U : ReducedGPRState) :
    C.momentumFluxTensor U =
      recoveredDensity C.ρ₀ U • vecOuter (recoveredVelocity C.ρ₀ U) (recoveredVelocity C.ρ₀ U) +
        C.pressure U • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        shearStress U.A (C.alphaA U) + thermalStress U.J (C.betaJ U) := rfl

/-- Energy-flux vector
`(f_E(U))_k = (\mathcal{E} + p) v_k + ∑_i v_i (σ_{ik} + φ_{ik}) + T β_{J,k}`. -/
noncomputable def energyFluxVec (C : GPRClosure) (U : ReducedGPRState) : Fin 3 → ℝ :=
  let v := recoveredVelocity C.ρ₀ U
  let S := shearStress U.A (C.alphaA U) + thermalStress U.J (C.betaJ U)
  (U.Y.totalEnergy + C.pressure U) • v + Sᵀ *ᵥ v + C.temperature U • C.betaJ U

/-- Componentwise expansion of `energyFluxVec`. -/
@[simp, grind =]
theorem energyFluxVec_apply (C : GPRClosure) (U : ReducedGPRState) (k : Fin 3) :
    C.energyFluxVec U k =
      (U.Y.totalEnergy + C.pressure U) * recoveredVelocity C.ρ₀ U k +
        (∑ i : Fin 3, recoveredVelocity C.ρ₀ U i *
          (shearStress U.A (C.alphaA U) i k + thermalStress U.J (C.betaJ U) i k)) +
        C.temperature U * C.betaJ U k := by
  simp only [energyFluxVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.add_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Physical conservative-block normal flux `f_Y(U; n) = (f_m(U) n, f_E(U) ⬝ᵥ n)^T`. -/
noncomputable def physFluxY (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) : ConsBlock :=
  ⟨C.momentumFluxTensor U *ᵥ n, C.energyFluxVec U ⬝ᵥ n⟩

/-- Definitional equation for `GPRClosure.physFluxY`. -/
theorem physFluxY_def (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    C.physFluxY U n = ⟨C.momentumFluxTensor U *ᵥ n, C.energyFluxVec U ⬝ᵥ n⟩ := rfl

@[simp, grind =]
theorem physFluxY_m (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    (C.physFluxY U n).m = C.momentumFluxTensor U *ᵥ n := rfl

@[simp, grind =]
theorem physFluxY_totalEnergy (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    (C.physFluxY U n).totalEnergy = C.energyFluxVec U ⬝ᵥ n := rfl

/-- Linearity of `physFluxY` in the normal vector `n` (addition). -/
@[simp]
theorem physFluxY_add_normal (C : GPRClosure) (U : ReducedGPRState) (n₁ n₂ : Fin 3 → ℝ) :
    C.physFluxY U (n₁ + n₂) = C.physFluxY U n₁ + C.physFluxY U n₂ := by
  ext <;> simp [Matrix.mulVec_add, dotProduct_add]

/-- Linearity of `physFluxY` in the normal vector `n` (scalar multiplication). -/
@[simp]
theorem physFluxY_smul_normal (C : GPRClosure) (U : ReducedGPRState) (c : ℝ) (n : Fin 3 → ℝ) :
    C.physFluxY U (c • n) = c • C.physFluxY U n := by
  ext <;> simp [Matrix.mulVec_smul, dotProduct_smul]

/-- Orientation oddness `f_Y(U; -n) = -f_Y(U; n)` of `physFluxY`. -/
@[simp]
theorem physFluxY_neg_normal (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    C.physFluxY U (-n) = -C.physFluxY U n := by
  rw [← neg_one_smul ℝ n, C.physFluxY_smul_normal, neg_one_smul]

/-- Physical normal flux `(J ⬝ᵥ v + T) • n` of the conservative part of the thermal-impulse
equation. -/
noncomputable def physFluxJ (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (U.J ⬝ᵥ recoveredVelocity C.ρ₀ U + C.temperature U) • n

/-- Definitional equation for `GPRClosure.physFluxJ`. -/
theorem physFluxJ_def (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    C.physFluxJ U n = (U.J ⬝ᵥ recoveredVelocity C.ρ₀ U + C.temperature U) • n := rfl

/-- Full algebraic relaxation source vector `S(U) = (0, S_A(U), S_J(U))^T` on `ReducedGPRState`. -/
def sourceU (C : GPRClosure) (U : ReducedGPRState) : ReducedGPRState :=
  ⟨0, C.sourceA U, C.sourceJ U⟩

/-- Definitional equation for `GPRClosure.sourceU`. -/
theorem sourceU_def (C : GPRClosure) (U : ReducedGPRState) :
    C.sourceU U = ⟨0, C.sourceA U, C.sourceJ U⟩ := rfl

@[simp, grind =] theorem sourceU_Y (C : GPRClosure) (U : ReducedGPRState) :
    (C.sourceU U).Y = 0 := rfl
@[simp, grind =] theorem sourceU_A (C : GPRClosure) (U : ReducedGPRState) :
    (C.sourceU U).A = C.sourceA U := rfl
@[simp, grind =] theorem sourceU_J (C : GPRClosure) (U : ReducedGPRState) :
    (C.sourceU U).J = C.sourceJ U := rfl

end GPRClosure

end GPRStatesAndClosures

/-! ### 2. Isochoric Source Condition & Standard GPR Closures -/

section StandardClosures

/-- Constitutive isochoricity predicate `\mathrm{cof}(A) : S_A(U) = 0` ensuring that distortion
relaxation does not enter the determinant companion conservation law. -/
def IsIsochoricSource (sourceA : ReducedGPRState → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ U : ReducedGPRState, frobeniusInner U.A.cofactor (sourceA U) = 0

/-- Definitional characterization of `IsIsochoricSource`. -/
theorem isIsochoricSource_iff (sourceA : ReducedGPRState → Matrix (Fin 3) (Fin 3) ℝ) :
    IsIsochoricSource sourceA ↔
      ∀ U : ReducedGPRState, frobeniusInner U.A.cofactor (sourceA U) = 0 :=
  Iff.rfl

/-- Finger/Cauchy-type distortion metric tensor `G = A^T A`. -/
def distortionMetric (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Aᵀ * A

/-- Definitional equation for `distortionMetric`. -/
theorem distortionMetric_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    distortionMetric A = Aᵀ * A := rfl

/-- Symmetry of `distortionMetric A = A^T A`. -/
theorem isSymm_distortionMetric (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (distortionMetric A).IsSymm := by
  rw [Matrix.IsSymm, distortionMetric, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Determinant identity `\det(A^T A) = (\det A)^2`. -/
theorem det_distortionMetric (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (distortionMetric A).det = A.det ^ 2 := by
  rw [distortionMetric, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Deviatoric distortion metric `D = \mathring{G} = \mathrm{dev}(A^T A)` built on canonical
`Elasticity.deviatoric`. -/
noncomputable def distortionDev (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.deviatoric (distortionMetric A)

/-- Definitional equation for `distortionDev`. -/
theorem distortionDev_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    distortionDev A = Elasticity.deviatoric (distortionMetric A) := rfl

/-- Trace-free property `\mathrm{tr}(D) = 0` of `distortionDev A`. -/
@[simp]
theorem trace_distortionDev (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (distortionDev A).trace = 0 :=
  Elasticity.trace_deviatoric (distortionMetric A)

/-- Symmetry of `distortionDev A`. -/
theorem isSymm_distortionDev (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (distortionDev A).IsSymm :=
  Elasticity.isSymm_deviatoric (isSymm_distortionMetric A)

/-- Quadratic shear invariant `Ψ(A) = D : D = ‖\mathrm{dev}(A^T A)‖_F^2`. -/
noncomputable def shearInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobeniusNormSq (distortionDev A)

/-- Definitional equation for `shearInvariant`. -/
theorem shearInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
  shearInvariant A = frobeniusNormSq (distortionDev A) := rfl

/-- Nonnegativity `0 ≤ Ψ(A)` of the shear invariant. -/
theorem shearInvariant_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ shearInvariant A :=
  frobeniusNormSq_nonneg (distortionDev A)

/-- **Universal algebraic isochoricity identity**:
`\mathrm{cof}(A) : (A \, \mathrm{dev}(A^T A)) = 0` for every `3 × 3` real matrix `A`. -/
theorem frobeniusInner_cofactor_mul_distortionDev (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A.cofactor (A * distortionDev A) = 0 := by
  rw [frobeniusInner_cofactor_mul, trace_distortionDev, mul_zero]

/-- Energy-form GPR distortion relaxation source `S_A = -α_A / θ_1 = -(θ_1⁻¹ * ρ * b^2) • (A D)`. -/
noncomputable def energyRelaxationSourceA (θ₁ ρ b : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -(θ₁⁻¹ * (ρ * b ^ 2)) • (A * distortionDev A)

/-- Definitional equation for `energyRelaxationSourceA`. -/
theorem energyRelaxationSourceA_def (θ₁ ρ b : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    energyRelaxationSourceA θ₁ ρ b A = -(θ₁⁻¹ * (ρ * b ^ 2)) • (A * distortionDev A) := rfl

/-- Standard GPR computational distortion relaxation source
`S_A = -(3 / τ₁ * (\det A)^{5/3}) • (A D)`. -/
noncomputable def standardDistortionSource (τ₁ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -(3 / τ₁ * A.det ^ (5 / 3 : ℝ)) • (A * distortionDev A)

/-- Definitional equation for `standardDistortionSource`. -/
theorem standardDistortionSource_def (τ₁ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    standardDistortionSource τ₁ A = -(3 / τ₁ * A.det ^ (5 / 3 : ℝ)) • (A * distortionDev A) := rfl

/-- Standard strain-relaxation coefficient `θ₁ = ρ τ₁ b^2 / (3 (\det A)^{5/3})`. -/
noncomputable def standardTheta1 (ρ τ₁ b : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ρ * τ₁ * b ^ 2 / (3 * A.det ^ (5 / 3 : ℝ))

/-- Definitional equation for `standardTheta1`. -/
theorem standardTheta1_def (ρ τ₁ b : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    standardTheta1 ρ τ₁ b A = ρ * τ₁ * b ^ 2 / (3 * A.det ^ (5 / 3 : ℝ)) := rfl

/-- Isochoricity of `energyRelaxationSourceA` for arbitrary state-dependent coefficients
`θ₁, ρ, b`. -/
theorem isIsochoricSource_energyRelaxationSourceA
    (θ₁ ρ b : ReducedGPRState → ℝ) :
    IsIsochoricSource (fun U ↦ energyRelaxationSourceA (θ₁ U) (ρ U) (b U) U.A) := by
  intro U
  unfold energyRelaxationSourceA
  rw [frobeniusInner_smul_right, frobeniusInner_cofactor_mul_distortionDev, mul_zero]

/-- Isochoricity of `standardDistortionSource` for any relaxation time `τ₁`. -/
theorem isIsochoricSource_standardDistortionSource (τ₁ : ReducedGPRState → ℝ) :
    IsIsochoricSource (fun U ↦ standardDistortionSource (τ₁ U) U.A) := by
  intro U
  unfold standardDistortionSource
  rw [frobeniusInner_smul_right, frobeniusInner_cofactor_mul_distortionDev, mul_zero]

/-- Consistency between `energyRelaxationSourceA` and `standardDistortionSource` when `θ₁` is
given by `standardTheta1` (for nonzero `ρ`, `τ₁`, `b`, and positive `\det A`). -/
theorem energyRelaxationSourceA_eq_standardDistortionSource {ρ τ₁ b : ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hρ : ρ ≠ 0) (hτ₁ : τ₁ ≠ 0) (hb : b ≠ 0) (hA : 0 < A.det) :
    energyRelaxationSourceA (standardTheta1 ρ τ₁ b A) ρ b A =
      standardDistortionSource τ₁ A := by
  have hg : A.det ^ (5 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA (5 / 3 : ℝ)).ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [energyRelaxationSourceA, standardDistortionSource, standardTheta1]
  congr 1
  field_simp

/-- Standard thermal-relaxation coefficient `θ₂ = ρ z₂ τ₂ c_h^2` with `z₂ = (ρ₀ T₀) / (ρ T)`. -/
noncomputable def standardTheta2 (ρ₀ T₀ ρ T τ₂ c_h : ℝ) : ℝ :=
  ρ * (ρ₀ * T₀ / (ρ * T)) * τ₂ * c_h ^ 2

/-- Definitional equation for `standardTheta2`. -/
theorem standardTheta2_def (ρ₀ T₀ ρ T τ₂ c_h : ℝ) :
    standardTheta2 ρ₀ T₀ ρ T τ₂ c_h = ρ * (ρ₀ * T₀ / (ρ * T)) * τ₂ * c_h ^ 2 := rfl

/-- Simplification `θ₂ = (ρ₀ T₀ / T) τ₂ c_h^2` for `ρ ≠ 0`. -/
theorem standardTheta2_eq {ρ₀ T₀ ρ T τ₂ c_h : ℝ} (hρ : ρ ≠ 0) :
    standardTheta2 ρ₀ T₀ ρ T τ₂ c_h = (ρ₀ * T₀ / T) * τ₂ * c_h ^ 2 := by
  rw [standardTheta2]
  field_simp

/-- Specific kinetic + mesoscopic energy `(1/2)|v|^2 + (1/4) b^2 Ψ(A) + (1/2) c_h^2 |J|^2`. -/
noncomputable def nonHydroSpecificEnergy (v : Fin 3 → ℝ) (b c_h : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (J : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ v) + (1 / 4 : ℝ) * b ^ 2 * shearInvariant A +
    (1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J)

/-- Definitional equation for `nonHydroSpecificEnergy`. -/
theorem nonHydroSpecificEnergy_def (v : Fin 3 → ℝ) (b c_h : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (J : Fin 3 → ℝ) :
    nonHydroSpecificEnergy v b c_h A J =
      (1 / 2 : ℝ) * (v ⬝ᵥ v) + (1 / 4 : ℝ) * b ^ 2 * shearInvariant A +
        (1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J) := rfl

/-- Exact equivalence between the thermal and caloric stiffened-gas equations of state: for
`e_h = c_v T + p_∞ / ρ` and `ρ ≠ 0`, `p + p_∞ = (γ - 1) ρ c_v T ↔ p = (γ - 1) ρ e_h - γ p_∞`. -/
theorem stiffenedGas_eos_iff {ρ T p c_v γ p_inf : ℝ} (hρ : ρ ≠ 0) :
    let e_h := c_v * T + p_inf / ρ
    (p + p_inf = (γ - 1) * ρ * c_v * T ↔ p = (γ - 1) * ρ * e_h - γ * p_inf) := by
  intro e_h
  have hident : (γ - 1) * ρ * e_h - γ * p_inf = (γ - 1) * ρ * c_v * T - p_inf := by
    dsimp [e_h]
    field_simp
    ring
  rw [hident]
  constructor <;> intro h <;> linarith

/-- Stiffened-gas specific hydrodynamic internal energy potential in `(ρ, s)` coordinates:
`e_h^{\mathrm{SG}}(ρ, s) = c_v T₀ (ρ / ρ₀)^{γ - 1} e^{s / c_v} + p_∞ / ρ`. -/
noncomputable def stiffenedGasVolumetricEnergy (ρ₀ T₀ c_v γ p_inf ρ s : ℝ) : ℝ :=
  c_v * T₀ * (ρ / ρ₀) ^ (γ - 1) * Real.exp (s / c_v) + p_inf / ρ

/-- Definitional equation for `stiffenedGasVolumetricEnergy`. -/
theorem stiffenedGasVolumetricEnergy_def (ρ₀ T₀ c_v γ p_inf ρ s : ℝ) :
    stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ s =
      c_v * T₀ * (ρ / ρ₀) ^ (γ - 1) * Real.exp (s / c_v) + p_inf / ρ := rfl

/-- Thermodynamic pressure derivative law `p = ρ^2 ∂_ρ(e_h + e_s + e_J)|_{s,A,J}` for the
constant-wave-speed stiffened-gas GPR potential: for `0 < ρ₀` and `0 < ρ`, `ρ^2` times the
`ρ`-derivative equals `(γ - 1) ρ e_h^{\mathrm{SG}}(ρ, s) - γ p_∞`. -/
theorem hasDerivAt_stiffenedGasEnergy_density {ρ₀ T₀ c_v γ p_inf c_s c_h ρ s : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (A : Matrix (Fin 3) (Fin 3) ℝ) (J : Fin 3 → ℝ) :
    ∃ de : ℝ,
      HasDerivAt
        (fun ρ' ↦ stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ' s +
          (1 / 4 : ℝ) * c_s ^ 2 * shearInvariant A + (1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J)) de ρ ∧
      ρ ^ 2 * de =
        (γ - 1) * ρ * stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ s - γ * p_inf := by
  have hν_pos : 0 < ρ / ρ₀ := div_pos hρ hρ₀
  have hν_d : HasDerivAt (fun ρ' ↦ ρ' / ρ₀) (1 / ρ₀) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).div_const ρ₀
  have hrpow : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ (γ - 1))
      ((γ - 1) * (ρ / ρ₀) ^ (γ - 1 - 1) * (1 / ρ₀)) ρ :=
    (hν_d.rpow_const (Or.inl hν_pos.ne')).congr_deriv (by ring)
  have hterm1 : HasDerivAt
      (fun ρ' ↦ c_v * T₀ * (ρ' / ρ₀) ^ (γ - 1) * Real.exp (s / c_v))
      (c_v * T₀ * ((γ - 1) * (ρ / ρ₀) ^ (γ - 1 - 1) * (1 / ρ₀)) * Real.exp (s / c_v)) ρ := by
    simpa [mul_assoc] using (hrpow.const_mul (c_v * T₀)).mul_const (Real.exp (s / c_v))
  have hterm2 : HasDerivAt (fun ρ' ↦ p_inf / ρ') (-p_inf / ρ ^ 2) ρ := by
    simpa [div_eq_mul_inv, sq] using ((hasDerivAt_inv hρ.ne').const_mul p_inf)
  have htot := ((hterm1.fun_add hterm2).add_const
    ((1 / 4 : ℝ) * c_s ^ 2 * shearInvariant A)).add_const ((1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J))
  refine ⟨c_v * T₀ * ((γ - 1) * (ρ / ρ₀) ^ (γ - 1 - 1) * (1 / ρ₀)) * Real.exp (s / c_v) +
    -p_inf / ρ ^ 2, ?_, ?_⟩
  · simpa [stiffenedGasVolumetricEnergy_def, add_assoc] using htot
  · have hpow : (ρ / ρ₀) ^ (γ - 1 - 1) * (ρ / ρ₀) = (ρ / ρ₀) ^ (γ - 1) := by
      rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
    have hρ0_ne : ρ₀ ≠ 0 := hρ₀.ne'
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    rw [stiffenedGasVolumetricEnergy_def]
    calc
      ρ ^ 2 * (c_v * T₀ * ((γ - 1) * (ρ / ρ₀) ^ (γ - 1 - 1) * (1 / ρ₀)) * Real.exp (s / c_v) +
          -p_inf / ρ ^ 2)
        = (γ - 1) * ρ * (c_v * T₀ * ((ρ / ρ₀) ^ (γ - 1 - 1) * (ρ / ρ₀)) * Real.exp (s / c_v)) -
            p_inf := by
          field_simp; ring
      _ = (γ - 1) * ρ * (c_v * T₀ * (ρ / ρ₀) ^ (γ - 1) * Real.exp (s / c_v) + p_inf / ρ) -
            γ * p_inf := by
          rw [hpow]; field_simp; ring

/-- Equation-of-state and relaxation parameters for the constant-shear stiffened-gas (and `p_∞ = 0`
ideal-gas) GPR closure. -/
@[ext]
structure StiffenedGasEOS where
  /-- Reference density `ρ₀`. -/
  ρ₀ : ℝ
  /-- Reference temperature `T₀` for thermal relaxation. -/
  T₀ : ℝ
  /-- Specific heat at constant volume `c_v`. -/
  c_v : ℝ
  /-- Heat-capacity ratio `γ = c_p / c_v`. -/
  γ : ℝ
  /-- Stiffening pressure `p_∞` (`0` for an ideal gas). -/
  p_inf : ℝ
  /-- Constant shear-wave speed `c_s`. -/
  c_s : ℝ
  /-- Constant heat-wave speed `c_h`. -/
  c_h : ℝ
  /-- Strain relaxation time `τ₁`. -/
  τ₁ : ℝ
  /-- Thermal relaxation time `τ₂`. -/
  τ₂ : ℝ

/-- Concrete `GPRClosure` for a stiffened or ideal gas with constant wave speeds `c_s, c_h`. -/
noncomputable def stiffenedGasGPRClosure (P : StiffenedGasEOS) : GPRClosure where
  ρ₀ := P.ρ₀
  pressure U :=
    let ρ := recoveredDensity P.ρ₀ U
    let v := recoveredVelocity P.ρ₀ U
    let e_h := U.Y.totalEnergy / ρ - nonHydroSpecificEnergy v P.c_s P.c_h U.A U.J
    (P.γ - 1) * ρ * e_h - P.γ * P.p_inf
  temperature U :=
    let ρ := recoveredDensity P.ρ₀ U
    let v := recoveredVelocity P.ρ₀ U
    let e_h := U.Y.totalEnergy / ρ - nonHydroSpecificEnergy v P.c_s P.c_h U.A U.J
    (e_h - P.p_inf / ρ) / P.c_v
  alphaA U :=
    let ρ := recoveredDensity P.ρ₀ U
    (ρ * P.c_s ^ 2) • (U.A * distortionDev U.A)
  betaJ U :=
    let ρ := recoveredDensity P.ρ₀ U
    (ρ * P.c_h ^ 2) • U.J
  sourceA U := standardDistortionSource P.τ₁ U.A
  sourceJ U :=
    let ρ := recoveredDensity P.ρ₀ U
    let v := recoveredVelocity P.ρ₀ U
    let e_h := U.Y.totalEnergy / ρ - nonHydroSpecificEnergy v P.c_s P.c_h U.A U.J
    let T := (e_h - P.p_inf / ρ) / P.c_v
    let θ₂ := standardTheta2 P.ρ₀ P.T₀ ρ T P.τ₂ P.c_h
    (-θ₂⁻¹) • ((ρ * P.c_h ^ 2) • U.J)

@[simp]
theorem stiffenedGasGPRClosure_rho0 (P : StiffenedGasEOS) :
    (stiffenedGasGPRClosure P).ρ₀ = P.ρ₀ := rfl

@[simp]
theorem stiffenedGasGPRClosure_sourceA (P : StiffenedGasEOS) :
    (stiffenedGasGPRClosure P).sourceA = fun U ↦ standardDistortionSource P.τ₁ U.A := rfl

@[simp]
theorem stiffenedGasGPRClosure_temperature (P : StiffenedGasEOS) (U : ReducedGPRState) :
    (stiffenedGasGPRClosure P).temperature U =
      ((U.Y.totalEnergy / recoveredDensity P.ρ₀ U -
        nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ U) P.c_s P.c_h U.A U.J) -
        P.p_inf / recoveredDensity P.ρ₀ U) / P.c_v := rfl

/-- The stiffened-gas GPR closure satisfies the isochoric source condition `w : S_A = 0`. -/
theorem isIsochoricSource_stiffenedGasGPRClosure (P : StiffenedGasEOS) :
    IsIsochoricSource (stiffenedGasGPRClosure P).sourceA := by
  rw [stiffenedGasGPRClosure_sourceA]
  exact isIsochoricSource_standardDistortionSource (fun _ ↦ P.τ₁)

/-- Concrete non-vacuity witness: a quiescent unit-strain state `A = I_3`, `m = 0`, `J = 0`,
`\mathcal{E} = ρ₀ c_v T₀ + p_∞` is physically admissible for `stiffenedGasGPRClosure` with
recovered temperature `T₀` and pressure `(γ - 1) ρ₀ c_v T₀ - p_∞`. -/
theorem isAdmissible_stiffenedGas_equilibrium (P : StiffenedGasEOS)
    (hρ₀ : 0 < P.ρ₀) (hT₀ : 0 < P.T₀) (hcv : 0 < P.c_v) :
    let U : ReducedGPRState := ⟨⟨0, P.ρ₀ * P.c_v * P.T₀ + P.p_inf⟩, 1, 0⟩
    (stiffenedGasGPRClosure P).IsAdmissible U ∧
      (stiffenedGasGPRClosure P).temperature U = P.T₀ := by
  intro U
  have hdet : U.A.det = 1 := Matrix.det_one
  have hdev : distortionDev U.A = 0 := by
    change Elasticity.deviatoric ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) = 0
    rw [Matrix.transpose_one, Matrix.mul_one, Elasticity.deviatoric_one]
  have hnh : nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ U) P.c_s P.c_h U.A U.J = 0 := by
    have hv : recoveredVelocity P.ρ₀ U = 0 := by simp [recoveredVelocity, U]
    have hpsi : shearInvariant U.A = 0 := by simp [shearInvariant, hdev]
    simp [nonHydroSpecificEnergy, hv, hpsi, U]
  have hT : (stiffenedGasGPRClosure P).temperature U = P.T₀ := by
    rw [stiffenedGasGPRClosure_temperature, recoveredDensity_def, hdet, mul_one, hnh, sub_zero]
    change ((P.ρ₀ * P.c_v * P.T₀ + P.p_inf) / P.ρ₀ - P.p_inf / P.ρ₀) / P.c_v = P.T₀
    have hρne : P.ρ₀ ≠ 0 := hρ₀.ne'
    have hcvne : P.c_v ≠ 0 := hcv.ne'
    field_simp
    ring
  refine ⟨⟨?_, ?_, ?_⟩, hT⟩
  · rw [stiffenedGasGPRClosure_rho0]; exact hρ₀
  · rw [hdet]; exact one_pos
  · rw [hT]; exact hT₀

/-- Barton–Romenski volumetric specific internal energy
`e_h^{\mathrm{BR}}(ρ, s) = \frac{K_0}{2 α_B^2}((ρ/ρ₀)^{α_B}-1)^2 +
c_v T₀ (ρ/ρ₀)^{γ_B}(e^{s/c_v}-1)`. -/
noncomputable def bartonVolumetricEnergy (ρ₀ K₀ α_B c_v T₀ γ_B ρ s : ℝ) : ℝ :=
  let ν := ρ / ρ₀
  K₀ / (2 * α_B ^ 2) * (ν ^ α_B - 1) ^ 2 +
    c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1)

/-- Definitional equation for `bartonVolumetricEnergy`. -/
theorem bartonVolumetricEnergy_def (ρ₀ K₀ α_B c_v T₀ γ_B ρ s : ℝ) :
    bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ s =
      K₀ / (2 * α_B ^ 2) * ((ρ / ρ₀) ^ α_B - 1) ^ 2 +
        c_v * T₀ * (ρ / ρ₀) ^ γ_B * (Real.exp (s / c_v) - 1) := rfl

/-- Barton–Romenski shear specific internal energy
`e_s^{\mathrm{BR}}(ρ, A) = \frac{1}{4} b_0^2 (ρ/ρ₀)^{β_B} Ψ(A)`. -/
noncomputable def bartonShearEnergy (ρ₀ b₀ β_B ρ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 4 : ℝ) * b₀ ^ 2 * (ρ / ρ₀) ^ β_B * shearInvariant A

/-- Definitional equation for `bartonShearEnergy`. -/
theorem bartonShearEnergy_def (ρ₀ b₀ β_B ρ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    bartonShearEnergy ρ₀ b₀ β_B ρ A =
      (1 / 4 : ℝ) * b₀ ^ 2 * (ρ / ρ₀) ^ β_B * shearInvariant A := rfl

/-- Algebraic invariant identity `I_1^2 / 3 - I_2 = Ψ(A) / 2` for `G = A^T A`, where
`I_1 = \mathrm{tr}\, G` and `I_2 = \frac{1}{2}((\mathrm{tr}\, G)^2 - \mathrm{tr}(G^2))`. -/
theorem barton_invariant_identity (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (distortionMetric A).trace ^ 2 / 3 -
        (1 / 2 : ℝ) * ((distortionMetric A).trace ^ 2 - (distortionMetric A ^ 2).trace) =
      shearInvariant A / 2 := by
  have htr : (distortionMetric A ^ 2).trace = frobeniusNormSq (distortionMetric A) := by
    rw [sq, frobeniusNormSq_def, frobeniusInner_eq_trace_transpose_mul,
      (isSymm_distortionMetric A).eq]
  rw [shearInvariant, distortionDev, frobeniusInner_deviatoric_self, htr]
  ring

/-- Thermodynamic temperature relation
`∂_s (e_h^{\mathrm{BR}} + e_s^{\mathrm{BR}}) = T₀ (ρ/ρ₀)^{γ_B} e^{s/c_v}` for `c_v ≠ 0`. -/
theorem hasDerivAt_bartonEnergy_entropy (ρ₀ K₀ α_B c_v T₀ γ_B b₀ β_B ρ s : ℝ) (hcv : c_v ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt
      (fun s' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ s' +
        bartonShearEnergy ρ₀ b₀ β_B ρ A)
      (T₀ * (ρ / ρ₀) ^ γ_B * Real.exp (s / c_v)) s := by
  have hexp : HasDerivAt (fun s' ↦ Real.exp (s' / c_v) - 1)
      (Real.exp (s / c_v) * (1 / c_v)) s := by
    have hlin : HasDerivAt (fun s' ↦ s' / c_v) (1 / c_v) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const c_v
    simpa using hlin.exp.sub_const 1
  have hvol : HasDerivAt (fun s' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ s')
      (c_v * T₀ * (ρ / ρ₀) ^ γ_B * (Real.exp (s / c_v) * (1 / c_v))) s := by
    simpa [bartonVolumetricEnergy] using
      (hexp.const_mul (c_v * T₀ * (ρ / ρ₀) ^ γ_B)).const_add
        (K₀ / (2 * α_B ^ 2) * ((ρ / ρ₀) ^ α_B - 1) ^ 2)
  refine (hvol.add_const (bartonShearEnergy ρ₀ b₀ β_B ρ A)).congr_deriv ?_
  field_simp

/-- Thermodynamic pressure derivative law
`p^{\mathrm{BR}} = ρ^2 ∂_ρ(e_h^{\mathrm{BR}} + e_s^{\mathrm{BR}} + e_J)|_{s,A,J}` for the
Barton–Romenski nonlinear hyperelastic energy potential (`0 < ρ₀`, `0 < ρ`, `α_B ≠ 0`), showing
explicitly how both volumetric cold/thermal compression and density-dependent shear wave speed
`b^2(ρ) = b_0^2 (ρ / ρ₀)^{β_B}` contribute to the pressure. -/
theorem hasDerivAt_bartonEnergy_density {ρ₀ K₀ α_B c_v T₀ γ_B b₀ β_B c_h ρ s : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (hα : α_B ≠ 0) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (J : Fin 3 → ℝ) :
    let ν := ρ / ρ₀
    let e_th := c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1)
    let p_BR := ρ * (K₀ / α_B * ν ^ α_B * (ν ^ α_B - 1) + γ_B * e_th +
      (1 / 4 : ℝ) * β_B * (b₀ ^ 2 * ν ^ β_B) * shearInvariant A)
    HasDerivAt
      (fun ρ' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ' s +
        bartonShearEnergy ρ₀ b₀ β_B ρ' A + (1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J))
      (p_BR / ρ ^ 2) ρ := by
  intro ν e_th p_BR
  have hν_pos : 0 < ν := div_pos hρ hρ₀
  have hν_d : HasDerivAt (fun ρ' ↦ ρ' / ρ₀) (1 / ρ₀) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).div_const ρ₀
  have hr_α : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ α_B - 1) (α_B * ν ^ (α_B - 1) * (1 / ρ₀)) ρ :=
    ((hν_d.rpow_const (Or.inl hν_pos.ne')).sub_const 1).congr_deriv (by dsimp [ν]; ring)
  have hcold : HasDerivAt (fun ρ' ↦ K₀ / (2 * α_B ^ 2) * ((ρ' / ρ₀) ^ α_B - 1) ^ 2)
      (K₀ / (2 * α_B ^ 2) * (2 * (ν ^ α_B - 1) * (α_B * ν ^ (α_B - 1) * (1 / ρ₀)))) ρ := by
    have hsq : HasDerivAt (fun ρ' ↦ ((ρ' / ρ₀) ^ α_B - 1) ^ 2)
        (2 * (ν ^ α_B - 1) * (α_B * ν ^ (α_B - 1) * (1 / ρ₀))) ρ :=
      (hr_α.pow 2).congr_deriv (by dsimp [ν]; ring)
    exact hsq.const_mul (K₀ / (2 * α_B ^ 2))
  have hth : HasDerivAt (fun ρ' ↦ c_v * T₀ * (ρ' / ρ₀) ^ γ_B * (Real.exp (s / c_v) - 1))
      (c_v * T₀ * (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) * (Real.exp (s / c_v) - 1)) ρ := by
    have hr_γ : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ γ_B) (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) ρ :=
      (hν_d.rpow_const (Or.inl hν_pos.ne')).congr_deriv (by dsimp [ν]; ring)
    exact (hr_γ.const_mul (c_v * T₀)).mul_const (Real.exp (s / c_v) - 1)
  have hsh : HasDerivAt (fun ρ' ↦ bartonShearEnergy ρ₀ b₀ β_B ρ' A)
      ((1 / 4 : ℝ) * b₀ ^ 2 * (β_B * ν ^ (β_B - 1) * (1 / ρ₀)) * shearInvariant A) ρ := by
    have hr_β : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ β_B) (β_B * ν ^ (β_B - 1) * (1 / ρ₀)) ρ :=
      (hν_d.rpow_const (Or.inl hν_pos.ne')).congr_deriv (by dsimp [ν]; ring)
    have hmul := ((hr_β.const_mul ((1 / 4 : ℝ) * b₀ ^ 2)).mul_const (shearInvariant A))
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    exact Filter.Eventually.of_forall fun ρ' ↦ by dsimp only; rw [bartonShearEnergy_def]
  have hsum : HasDerivAt
      (fun ρ' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ' s +
        bartonShearEnergy ρ₀ b₀ β_B ρ' A + (1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J))
      ((K₀ / (2 * α_B ^ 2) * (2 * (ν ^ α_B - 1) * (α_B * ν ^ (α_B - 1) * (1 / ρ₀))) +
          c_v * T₀ * (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) * (Real.exp (s / c_v) - 1)) +
        (1 / 4 : ℝ) * b₀ ^ 2 * (β_B * ν ^ (β_B - 1) * (1 / ρ₀)) * shearInvariant A) ρ := by
    simpa [bartonVolumetricEnergy_def] using
      ((hcold.fun_add hth).fun_add hsh).add_const ((1 / 2 : ℝ) * c_h ^ 2 * (J ⬝ᵥ J))
  refine hsum.congr_deriv ?_
  have hp_α : ν ^ (α_B - 1) * ν = ν ^ α_B := by rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
  have hp_γ : ν ^ (γ_B - 1) * ν = ν ^ γ_B := by rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
  have hp_β : ν ^ (β_B - 1) * ν = ν ^ β_B := by rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
  have hν_eq : (1 / ρ₀ : ℝ) = ν / ρ := by dsimp [ν]; have := hρ.ne'; have := hρ₀.ne'; field_simp
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  dsimp [p_BR, e_th]
  rw [hν_eq]
  calc
    (K₀ / (2 * α_B ^ 2) * (2 * (ν ^ α_B - 1) * (α_B * ν ^ (α_B - 1) * (ν / ρ))) +
        c_v * T₀ * (γ_B * ν ^ (γ_B - 1) * (ν / ρ)) * (Real.exp (s / c_v) - 1)) +
      1 / 4 * b₀ ^ 2 * (β_B * ν ^ (β_B - 1) * (ν / ρ)) * shearInvariant A
      = (K₀ / (2 * α_B ^ 2) * (2 * α_B * (ν ^ (α_B - 1) * ν) * (ν ^ α_B - 1)) +
          γ_B * (c_v * T₀ * (ν ^ (γ_B - 1) * ν) * (Real.exp (s / c_v) - 1)) +
          1 / 4 * β_B * (b₀ ^ 2 * (ν ^ (β_B - 1) * ν)) * shearInvariant A) / ρ := by
        field_simp
    _ = ρ * (K₀ / α_B * ν ^ α_B * (ν ^ α_B - 1) +
          γ_B * (c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1)) +
          1 / 4 * β_B * (b₀ ^ 2 * ν ^ β_B) * shearInvariant A) / ρ ^ 2 := by
        rw [hp_α, hp_γ, hp_β]; field_simp

/-- Equation-of-state and relaxation parameters for the Barton–Romenski nonlinear hyperelastic GPR
closure. -/
@[ext]
structure BartonRomenskiEOS where
  /-- Reference density `ρ₀`. -/
  ρ₀ : ℝ
  /-- Reference bulk-wave-speed squared `K₀ = c_{L,0}^2 - \frac{4}{3} b_0^2`. -/
  K₀ : ℝ
  /-- Reference shear-wave speed `b₀`. -/
  b₀ : ℝ
  /-- Constant heat-wave speed `c_h`. -/
  c_h : ℝ
  /-- Specific heat at constant volume `c_v`. -/
  c_v : ℝ
  /-- Reference temperature `T₀`. -/
  T₀ : ℝ
  /-- Cold compression nonlinearity exponent `α_B`. -/
  α_B : ℝ
  /-- Shear density-dependence exponent `β_B`. -/
  β_B : ℝ
  /-- Thermal Grüneisen exponent `γ_B`. -/
  γ_B : ℝ
  /-- Strain relaxation time `τ₁`. -/
  τ₁ : ℝ
  /-- Thermal relaxation time `τ₂`. -/
  τ₂ : ℝ

/-- Concrete `GPRClosure` for the Barton–Romenski nonlinear hyperelastic solid model. -/
noncomputable def bartonRomenskiGPRClosure (P : BartonRomenskiEOS) : GPRClosure where
  ρ₀ := P.ρ₀
  pressure U :=
    let ρ := recoveredDensity P.ρ₀ U
    let ν := ρ / P.ρ₀
    let v := recoveredVelocity P.ρ₀ U
    let bSq := P.b₀ ^ 2 * ν ^ P.β_B
    let e_cold := P.K₀ / (2 * P.α_B ^ 2) * (ν ^ P.α_B - 1) ^ 2
    let e_th := U.Y.totalEnergy / ρ - nonHydroSpecificEnergy v 0 P.c_h U.A U.J -
      bartonShearEnergy P.ρ₀ P.b₀ P.β_B ρ U.A - e_cold
    ρ * (P.K₀ / P.α_B * ν ^ P.α_B * (ν ^ P.α_B - 1) + P.γ_B * e_th +
      (1 / 4 : ℝ) * P.β_B * bSq * shearInvariant U.A)
  temperature U :=
    let ρ := recoveredDensity P.ρ₀ U
    let ν := ρ / P.ρ₀
    let v := recoveredVelocity P.ρ₀ U
    let e_cold := P.K₀ / (2 * P.α_B ^ 2) * (ν ^ P.α_B - 1) ^ 2
    let e_th := U.Y.totalEnergy / ρ - nonHydroSpecificEnergy v 0 P.c_h U.A U.J -
      bartonShearEnergy P.ρ₀ P.b₀ P.β_B ρ U.A - e_cold
    P.T₀ * ν ^ P.γ_B + e_th / P.c_v
  alphaA U :=
    let ρ := recoveredDensity P.ρ₀ U
    let ν := ρ / P.ρ₀
    (ρ * (P.b₀ ^ 2 * ν ^ P.β_B)) • (U.A * distortionDev U.A)
  betaJ U :=
    let ρ := recoveredDensity P.ρ₀ U
    (ρ * P.c_h ^ 2) • U.J
  sourceA U := standardDistortionSource P.τ₁ U.A
  sourceJ U :=
    let ρ := recoveredDensity P.ρ₀ U
    let ν := ρ / P.ρ₀
    let v := recoveredVelocity P.ρ₀ U
    let e_cold := P.K₀ / (2 * P.α_B ^ 2) * (ν ^ P.α_B - 1) ^ 2
    let e_th := U.Y.totalEnergy / ρ - nonHydroSpecificEnergy v 0 P.c_h U.A U.J -
      bartonShearEnergy P.ρ₀ P.b₀ P.β_B ρ U.A - e_cold
    let T := P.T₀ * ν ^ P.γ_B + e_th / P.c_v
    let θ₂ := standardTheta2 P.ρ₀ P.T₀ ρ T P.τ₂ P.c_h
    (-θ₂⁻¹) • ((ρ * P.c_h ^ 2) • U.J)

@[simp]
theorem bartonRomenskiGPRClosure_rho0 (P : BartonRomenskiEOS) :
    (bartonRomenskiGPRClosure P).ρ₀ = P.ρ₀ := rfl

@[simp]
theorem bartonRomenskiGPRClosure_sourceA (P : BartonRomenskiEOS) :
    (bartonRomenskiGPRClosure P).sourceA = fun U ↦ standardDistortionSource P.τ₁ U.A := rfl

@[simp]
theorem bartonRomenskiGPRClosure_temperature (P : BartonRomenskiEOS) (U : ReducedGPRState) :
    (bartonRomenskiGPRClosure P).temperature U =
      P.T₀ * (recoveredDensity P.ρ₀ U / P.ρ₀) ^ P.γ_B +
        (U.Y.totalEnergy / recoveredDensity P.ρ₀ U -
          nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ U) 0 P.c_h U.A U.J -
          bartonShearEnergy P.ρ₀ P.b₀ P.β_B (recoveredDensity P.ρ₀ U) U.A -
          P.K₀ / (2 * P.α_B ^ 2) *
            ((recoveredDensity P.ρ₀ U / P.ρ₀) ^ P.α_B - 1) ^ 2) / P.c_v := rfl

@[simp]
theorem bartonRomenskiGPRClosure_pressure (P : BartonRomenskiEOS) (U : ReducedGPRState) :
    (bartonRomenskiGPRClosure P).pressure U =
      recoveredDensity P.ρ₀ U *
        (P.K₀ / P.α_B * (recoveredDensity P.ρ₀ U / P.ρ₀) ^ P.α_B *
            ((recoveredDensity P.ρ₀ U / P.ρ₀) ^ P.α_B - 1) +
          P.γ_B * (U.Y.totalEnergy / recoveredDensity P.ρ₀ U -
            nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ U) 0 P.c_h U.A U.J -
            bartonShearEnergy P.ρ₀ P.b₀ P.β_B (recoveredDensity P.ρ₀ U) U.A -
            P.K₀ / (2 * P.α_B ^ 2) *
              ((recoveredDensity P.ρ₀ U / P.ρ₀) ^ P.α_B - 1) ^ 2) +
          (1 / 4 : ℝ) * P.β_B * (P.b₀ ^ 2 * (recoveredDensity P.ρ₀ U / P.ρ₀) ^ P.β_B) *
            shearInvariant U.A) := rfl

/-- Exact bridge confirming that `(bartonRomenskiGPRClosure P).pressure U` equals `ρ^2` times the
thermodynamic density derivative `hasDerivAt_bartonEnergy_density` whenever `U`'s total energy
matches the Barton–Romenski decomposition at specific entropy `s`. -/
theorem bartonRomenskiGPRClosure_pressure_eq_density_deriv (P : BartonRomenskiEOS)
    (U : ReducedGPRState) (s : ℝ) (hρ₀ : 0 < P.ρ₀) (hdet : 0 < U.A.det) (hα : P.α_B ≠ 0)
    (hE : U.Y.totalEnergy / recoveredDensity P.ρ₀ U =
      bartonVolumetricEnergy P.ρ₀ P.K₀ P.α_B P.c_v P.T₀ P.γ_B (recoveredDensity P.ρ₀ U) s +
        bartonShearEnergy P.ρ₀ P.b₀ P.β_B (recoveredDensity P.ρ₀ U) U.A +
        nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ U) 0 P.c_h U.A U.J) :
    HasDerivAt
      (fun ρ' ↦ bartonVolumetricEnergy P.ρ₀ P.K₀ P.α_B P.c_v P.T₀ P.γ_B ρ' s +
        bartonShearEnergy P.ρ₀ P.b₀ P.β_B ρ' U.A + (1 / 2 : ℝ) * P.c_h ^ 2 * (U.J ⬝ᵥ U.J))
      ((bartonRomenskiGPRClosure P).pressure U / recoveredDensity P.ρ₀ U ^ 2)
      (recoveredDensity P.ρ₀ U) := by
  have hρ : 0 < recoveredDensity P.ρ₀ U := mul_pos hρ₀ hdet
  have hd := hasDerivAt_bartonEnergy_density (K₀ := P.K₀) (c_v := P.c_v) (T₀ := P.T₀)
    (γ_B := P.γ_B) (b₀ := P.b₀) (β_B := P.β_B) (c_h := P.c_h) (s := s) hρ₀ hρ hα U.A U.J
  refine hd.congr_deriv ?_
  rw [bartonRomenskiGPRClosure_pressure, hE, bartonVolumetricEnergy_def]
  ring

/-- The Barton–Romenski GPR closure satisfies the isochoric source condition `w : S_A = 0`. -/
theorem isIsochoricSource_bartonRomenskiGPRClosure (P : BartonRomenskiEOS) :
    IsIsochoricSource (bartonRomenskiGPRClosure P).sourceA := by
  rw [bartonRomenskiGPRClosure_sourceA]
  exact isIsochoricSource_standardDistortionSource (fun _ ↦ P.τ₁)

/-- Concrete non-vacuity witness: the reference unstressed state `A = I_3`, `m = 0`, `J = 0`,
`\mathcal{E} = 0` (`s = 0`, `ρ = ρ₀`) is physically admissible for `bartonRomenskiGPRClosure` with
recovered temperature `T₀` and zero reference pressure. -/
theorem isAdmissible_bartonRomenski_reference (P : BartonRomenskiEOS)
    (hρ₀ : 0 < P.ρ₀) (hT₀ : 0 < P.T₀) :
    let U : ReducedGPRState := ⟨⟨0, 0⟩, 1, 0⟩
    (bartonRomenskiGPRClosure P).IsAdmissible U ∧
      (bartonRomenskiGPRClosure P).temperature U = P.T₀ ∧
      (bartonRomenskiGPRClosure P).pressure U = 0 := by
  intro U
  have hdet : U.A.det = 1 := Matrix.det_one
  have hdev : distortionDev U.A = 0 := by
    change Elasticity.deviatoric ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) = 0
    rw [Matrix.transpose_one, Matrix.mul_one, Elasticity.deviatoric_one]
  have hpsi : shearInvariant U.A = 0 := by simp [shearInvariant, hdev]
  have hv : recoveredVelocity P.ρ₀ U = 0 := by simp [recoveredVelocity, U]
  have hnh : nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ U) 0 P.c_h U.A U.J = 0 := by
    simp [nonHydroSpecificEnergy, hv, hpsi, U]
  have hρ : recoveredDensity P.ρ₀ U = P.ρ₀ := by simp [recoveredDensity, hdet]
  have hν : recoveredDensity P.ρ₀ U / P.ρ₀ = 1 := by rw [hρ, div_self hρ₀.ne']
  have hsh : bartonShearEnergy P.ρ₀ P.b₀ P.β_B (recoveredDensity P.ρ₀ U) U.A = 0 := by
    simp [bartonShearEnergy, hpsi]
  have hT : (bartonRomenskiGPRClosure P).temperature U = P.T₀ := by
    rw [bartonRomenskiGPRClosure_temperature, hν, hnh, hsh]
    simp [U]
  have hp : (bartonRomenskiGPRClosure P).pressure U = 0 := by
    rw [bartonRomenskiGPRClosure_pressure, hν, hnh, hsh, hpsi]
    simp [U]
  refine ⟨⟨?_, ?_, ?_⟩, hT, hp⟩
  · rw [bartonRomenskiGPRClosure_rho0]; exact hρ₀
  · rw [hdet]; exact one_pos
  · rw [hT]; exact hT₀

end StandardClosures

end Papers.arxiv_2610_34755
