module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Core Definitions for "The 27-qubit Counterexample to the LU-LC Conjecture is Minimal"

This module provides the core quantum-information, graph-theoretic, and binary-coding definitions
and abstraction-preserving APIs for the Lean 4 formalization of Nathan Claudet,
*The 27-qubit Counterexample to the LU-LC Conjecture is Minimal* (`arXiv:2603.25219`).

## Main definitions

* Single-qubit gates and Clifford group: `hadamardMat`, `hadamard`, `zRotMat`, `zRot`, `xRot`,
  `phaseGate`, `clifford1`.
* Local unitary and local Clifford equivalence: `tensorMatrix`, `tensorUnitary`, `tensorLin`,
  `LUEquiv`, `LCEquiv`.
* Graph states and stabilizer states: `graphState`, `LULCHolds`, `IsStabilizerState`,
  `LULCHoldsStabilizer`.
* Graph complementations: `localComp` ($G \star u$), `localCompSet` ($G \star^1 A$),
  `pivot` ($G \wedge uv$), `LCRelated`, `IsTwoIncident`, `twoLocalComp` ($G \star^2 S$),
  `LU2LCRelated`.
* Bipartite reductions and unital triorthogonal subspaces: `IsBipartiteOn`, `IsTwin`,
  `Props2to4`, `Prop5`, `graphMatrix`, `IsUnitalTriorthogonal`, `BipartiteTriGraph`,
  `PivotPermStep`, `PivotPermRel`.
* Concrete graphs from Figures 1–4: `ce27Graph`, `ce28Graph`, `candidate16Graph`,
  `candidate24Graph`.
-/

public section

noncomputable section

open Complex Matrix
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

/-! ### 1. Single-qubit gates, Clifford group, and tensor product unitaries -/

/-- The single-qubit Hadamard matrix
$H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ over `ZMod 2`. -/
def hadamardMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j ↦
    ((Real.sqrt 2 : ℂ)⁻¹) * (if i = 1 ∧ j = 1 then -1 else 1)

/-- Entrywise formula for `hadamardMat`. -/
theorem hadamardMat_apply (i j : ZMod 2) :
    hadamardMat i j = ((Real.sqrt 2 : ℂ)⁻¹) * (if i = 1 ∧ j = 1 then -1 else 1) := by rfl

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-- `hadamardMat` is self-adjoint: `hadamardMatᴴ = hadamardMat`. -/
@[simp] theorem hadamardMat_conjTranspose : hadamardMat.conjTranspose = hadamardMat := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  ext i j
  simp only [Matrix.conjTranspose_apply, hadamardMat, Matrix.of_apply, star_mul', hstar]
  rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl <;> simp [h01]

/-- `hadamardMat` squares to the identity matrix. -/
@[simp] theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  ext i j
  rw [Matrix.mul_apply, sum_zmod_two]
  simp only [hadamardMat, Matrix.of_apply, Matrix.one_apply]
  rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl <;> simp [h01, h01.symm] <;>
    linear_combination 2 * h2

/-- The single-qubit Hadamard gate as an element of `Matrix.unitaryGroup (ZMod 2) ℂ`. -/
def hadamard : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨hadamardMat, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamardMat_conjTranspose,
      hadamardMat_mul_self]⟩

/-- Underlying matrix of `hadamard`. -/
@[simp] theorem coe_hadamard : (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) = hadamardMat := by rfl

/-- The Hadamard gate is an involution: `hadamard * hadamard = 1`. -/
@[simp] theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  ext i j
  exact congrFun (congrFun hadamardMat_mul_self i) j

/-- The Hadamard gate equals its inverse. -/
@[simp] theorem hadamard_inv : hadamard⁻¹ = hadamard :=
  inv_eq_of_mul_eq_one_right hadamard_mul_self

/-- The single-qubit $Z$-rotation matrix
$Z(\alpha) = |0\rangle\langle 0| + e^{i\alpha}|1\rangle\langle 1|$. -/
def zRotMat (α : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun i ↦ if i = 0 then 1 else Complex.exp (Complex.I * α)

/-- Entrywise formula for `zRotMat`. -/
theorem zRotMat_apply (α : ℝ) (i j : ZMod 2) :
    zRotMat α i j = if i = j then (if i = 0 then 1 else Complex.exp (Complex.I * α)) else 0 := by
  by_cases h : i = j
  · subst h; simp [zRotMat]
  · simp [zRotMat, h]

private lemma zRotMat_conjTranspose_mul_self (α : ℝ) :
    (zRotMat α).conjTranspose * zRotMat α = 1 := by
  ext i j
  rw [zRotMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf
      simp
  · simp [hij]

/-- The single-qubit $Z$-rotation gate $Z(\alpha)$ as an element of
`Matrix.unitaryGroup (ZMod 2) ℂ`. -/
def zRot (α : ℝ) : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨zRotMat α, Matrix.mem_unitaryGroup_iff'.mpr (zRotMat_conjTranspose_mul_self α)⟩

/-- Underlying matrix of `zRot α`. -/
@[simp] theorem coe_zRot (α : ℝ) : (zRot α : Matrix (ZMod 2) (ZMod 2) ℂ) = zRotMat α := by rfl

/-- `zRot 0 = 1`. -/
@[simp] theorem zRot_zero : zRot 0 = 1 := by
  ext i j
  simp only [coe_zRot, zRotMat_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0 <;> simp [hi]
  · simp [hij]

/-- Additivity of $Z$-rotations: `zRot (α + β) = zRot α * zRot β`. -/
theorem zRot_add (α β : ℝ) : zRot (α + β) = zRot α * zRot β := by
  ext i j
  change zRotMat (α + β) i j = (zRotMat α * zRotMat β) i j
  rw [zRotMat, zRotMat, zRotMat, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, ← Complex.exp_add, Complex.ofReal_add, mul_add]
  · simp [hij]

/-- Inverse of a $Z$-rotation: `(zRot α)⁻¹ = zRot (-α)`. -/
@[simp] theorem zRot_inv (α : ℝ) : (zRot α)⁻¹ = zRot (-α) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← zRot_add, add_neg_cancel, zRot_zero]

/-- $Z$-rotations are $2\pi$-periodic. -/
theorem zRot_add_two_pi (α : ℝ) : zRot (α + 2 * Real.pi) = zRot α := by
  ext i j
  simp only [coe_zRot, zRotMat_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        mul_add]
      have h2pi : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
      rw [h2pi, Complex.exp_add_mul_I]
      simp
  · simp [hij]

/-- The single-qubit $X$-rotation gate $X(\alpha) = H Z(\alpha) H$. -/
def xRot (α : ℝ) : Matrix.unitaryGroup (ZMod 2) ℂ :=
  hadamard * zRot α * hadamard

/-- Definition equality `xRot α = hadamard * zRot α * hadamard`. -/
theorem xRot_eq (α : ℝ) : xRot α = hadamard * zRot α * hadamard := by rfl

/-- `xRot 0 = 1`. -/
@[simp] theorem xRot_zero : xRot 0 = 1 := by
  rw [xRot_eq, zRot_zero, mul_one, hadamard_mul_self]

/-- Additivity of $X$-rotations: `xRot (α + β) = xRot α * xRot β`. -/
theorem xRot_add (α β : ℝ) : xRot (α + β) = xRot α * xRot β := by
  rw [xRot_eq, xRot_eq, xRot_eq, zRot_add]
  simp only [mul_assoc]
  rw [← mul_assoc hadamard hadamard, hadamard_mul_self, one_mul]

/-- Inverse of an $X$-rotation: `(xRot α)⁻¹ = xRot (-α)`. -/
@[simp] theorem xRot_inv (α : ℝ) : (xRot α)⁻¹ = xRot (-α) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← xRot_add, add_neg_cancel, xRot_zero]

/-- The single-qubit scalar phase matrix $e^{i\theta} I_2$ as a unitary gate. -/
def phaseGate (θ : ℝ) : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨Complex.exp (Complex.I * θ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', star_smul, star_one, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, smul_smul]
    have hmul : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have h0 : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [hmul, one_smul]⟩

/-- Underlying matrix of `phaseGate θ`. -/
@[simp] theorem coe_phaseGate (θ : ℝ) :
    (phaseGate θ : Matrix (ZMod 2) (ZMod 2) ℂ) = Complex.exp (Complex.I * θ) • 1 := by rfl

/-- `phaseGate 0 = 1`. -/
@[simp] theorem phaseGate_zero : phaseGate 0 = 1 := by
  ext i j; simp

/-- Additivity of global phase gates. -/
theorem phaseGate_add (θ₁ θ₂ : ℝ) : phaseGate (θ₁ + θ₂) = phaseGate θ₁ * phaseGate θ₂ := by
  apply Subtype.ext
  change Complex.exp (Complex.I * ↑(θ₁ + θ₂)) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) =
    (Complex.exp (Complex.I * θ₁) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *
      (Complex.exp (Complex.I * θ₂) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ))
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Inverse of a global phase gate. -/
@[simp] theorem phaseGate_inv (θ : ℝ) : (phaseGate θ)⁻¹ = phaseGate (-θ) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← phaseGate_add, add_neg_cancel, phaseGate_zero]

/-- The single-qubit Clifford group: the subgroup of `Matrix.unitaryGroup (ZMod 2) ℂ` generated
by `hadamard`, `zRot (Real.pi / 2)`, and global phases `phaseGate θ`. -/
def clifford1 : Subgroup (Matrix.unitaryGroup (ZMod 2) ℂ) :=
  Subgroup.closure ({hadamard, zRot (Real.pi / 2)} ∪ Set.range phaseGate)

/-- Explicit closure presentation of `clifford1`. -/
theorem clifford1_eq_closure :
    clifford1 = Subgroup.closure ({hadamard, zRot (Real.pi / 2)} ∪ Set.range phaseGate) := by
  rfl

/-- `hadamard` belongs to `clifford1`. -/
theorem hadamard_mem_clifford1 : hadamard ∈ clifford1 :=
  Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))

/-- `zRot (Real.pi / 2)` belongs to `clifford1`. -/
theorem zRot_pi_div_two_mem_clifford1 : zRot (Real.pi / 2) ∈ clifford1 :=
  Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Every global phase gate belongs to `clifford1`. -/
theorem phaseGate_mem_clifford1 (θ : ℝ) : phaseGate θ ∈ clifford1 :=
  Subgroup.subset_closure (Or.inr ⟨θ, rfl⟩)

/-- `xRot (Real.pi / 2)` belongs to `clifford1`. -/
theorem xRot_pi_div_two_mem_clifford1 : xRot (Real.pi / 2) ∈ clifford1 :=
  clifford1.mul_mem (clifford1.mul_mem hadamard_mem_clifford1 zRot_pi_div_two_mem_clifford1)
    hadamard_mem_clifford1

/-- Every integer multiple of $\pi/2$ gives a Clifford $Z$-rotation. -/
theorem zRot_int_mul_pi_div_two_mem_clifford1 (k : ℤ) :
    zRot ((k : ℝ) * (Real.pi / 2)) ∈ clifford1 := by
  have hpow : zRot ((k : ℝ) * (Real.pi / 2)) = zRot (Real.pi / 2) ^ k := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [_root_.zpow_add_one, ← ih, ← zRot_add]; congr 1; push_cast; ring
    | pred n ih =>
      rw [_root_.zpow_sub_one, ← ih, zRot_inv, ← zRot_add]; congr 1; push_cast; ring
  rw [hpow]
  exact clifford1.zpow_mem zRot_pi_div_two_mem_clifford1 k

/-- Every integer multiple of $\pi/2$ gives a Clifford $X$-rotation. -/
theorem xRot_int_mul_pi_div_two_mem_clifford1 (k : ℤ) :
    xRot ((k : ℝ) * (Real.pi / 2)) ∈ clifford1 :=
  clifford1.mul_mem
    (clifford1.mul_mem hadamard_mem_clifford1 (zRot_int_mul_pi_div_two_mem_clifford1 k))
    hadamard_mem_clifford1

section TensorAndStates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tensor-product matrix $\bigotimes_{v \in V} A_v$ acting on the computational basis
`V → ZMod 2`. -/
def tensorMatrix (A : V → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  Matrix.of fun y x ↦ ∏ v : V, A v (y v) (x v)

omit [DecidableEq V] in
/-- Entrywise formula for `tensorMatrix`. -/
theorem tensorMatrix_apply (A : V → Matrix (ZMod 2) (ZMod 2) ℂ) (y x : V → ZMod 2) :
    tensorMatrix A y x = ∏ v : V, A v (y v) (x v) := by rfl

/-- Multiplicativity of `tensorMatrix`. -/
theorem tensorMatrix_mul (A B : V → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun v ↦ A v * B v) := by
  ext y x
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply]
  have hprod : (∏ v : V, ∑ z : ZMod 2, A v (y v) z * B v z (x v)) =
      ∑ z : V → ZMod 2, ∏ v : V, A v (y v) (z v) * B v (z v) (x v) :=
    Fintype.prod_sum fun v z ↦ A v (y v) z * B v z (x v)
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

omit [DecidableEq V] in
/-- Identity tensor product equals the identity matrix. -/
@[simp] theorem tensorMatrix_one :
    tensorMatrix (fun _ : V ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  classical
  ext y x
  simp only [tensorMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

omit [DecidableEq V] in
/-- Conjugate transpose commutes with `tensorMatrix`. -/
@[simp] theorem tensorMatrix_conjTranspose (A : V → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorMatrix A).conjTranspose = tensorMatrix (fun v ↦ (A v).conjTranspose) := by
  ext y x
  simp [tensorMatrix]

/-- Tensor product of single-qubit unitaries $\bigotimes_{v \in V} U_v$ as a unitary matrix on
`V → ZMod 2`. -/
def tensorUnitary (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    Matrix.unitaryGroup (V → ZMod 2) ℂ :=
  ⟨tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
      tensorMatrix_mul]
    rw [← tensorMatrix_one (V := V)]
    congr 1
    ext v : 1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U v).2⟩

/-- Underlying matrix of `tensorUnitary`. -/
@[simp] theorem coe_tensorUnitary (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    (tensorUnitary U : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) =
      tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) := by rfl

/-- Multiplicativity of `tensorUnitary`. -/
theorem tensorUnitary_mul (U W : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    tensorUnitary U * tensorUnitary W = tensorUnitary (fun v ↦ U v * W v) := by
  ext y x
  exact congrFun (congrFun (tensorMatrix_mul _ _) y) x

/-- Identity of `tensorUnitary`. -/
@[simp] theorem tensorUnitary_one :
    tensorUnitary (fun _ : V ↦ (1 : Matrix.unitaryGroup (ZMod 2) ℂ)) = 1 := by
  ext y x
  exact congrFun (congrFun (tensorMatrix_one (V := V)) y) x

/-- Inverse of `tensorUnitary`. -/
@[simp] theorem tensorUnitary_inv (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    (tensorUnitary U)⁻¹ = tensorUnitary (fun v ↦ (U v)⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [tensorUnitary_mul]
  simp

/-- Linear operator $\bigotimes_{v \in V} U_v$ on `QubitHilbert V`. -/
def tensorLin (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    QubitHilbert V →ₗ[ℂ] QubitHilbert V :=
  Matrix.toEuclideanLin (tensorUnitary U : Matrix (V → ZMod 2) (V → ZMod 2) ℂ)

/-- Coordinate action of `tensorLin U`. -/
theorem tensorLin_ofLp (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (ψ : QubitHilbert V)
    (y : V → ZMod 2) :
    (tensorLin U ψ).ofLp y =
      ∑ x : V → ZMod 2, (∏ v : V, (U v : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) * ψ.ofLp x := by
  rfl

/-- Composition of `tensorLin` equals `tensorLin` of the pointwise product. -/
theorem tensorLin_comp (U W : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    tensorLin U ∘ₗ tensorLin W = tensorLin (fun v ↦ U v * W v) := by
  let b := (EuclideanSpace.basisFun (V → ZMod 2) ℂ).toBasis
  have heq :=
    Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := V → ZMod 2) (n := V → ZMod 2)
  rw [tensorLin, tensorLin, tensorLin, heq, ← Matrix.toLin_mul b b b]
  congr 1
  exact congrArg Subtype.val (tensorUnitary_mul U W)

/-- `tensorLin` applied to the identity is `LinearMap.id`. -/
@[simp] theorem tensorLin_one :
    tensorLin (fun _ : V ↦ (1 : Matrix.unitaryGroup (ZMod 2) ℂ)) = LinearMap.id := by
  have heq :=
    Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := V → ZMod 2) (n := V → ZMod 2)
  rw [tensorLin, tensorUnitary_one, OneMemClass.coe_one, heq, Matrix.toLin_one]

/-- The graph state $|G\rangle = (\prod_{\{u,v\} \in E} CZ_{uv}) |+\rangle_V$ in
`QubitHilbert V`, with computational-basis amplitude
$\langle x | G \rangle = 2^{-|V|/2} (-1)^{|\{e \in E(G) \mid \forall v \in e,\, x_v = 1\}|}$. -/
def graphState (G : SimpleGraph V) : QubitHilbert V :=
  WithLp.toLp 2 fun x : V → ZMod 2 ↦
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) *
      ∏ e ∈ G.edgeFinset, if ∀ v ∈ e, x v = 1 then (-1 : ℂ) else 1

/-- Computational-basis amplitude of `graphState G`. -/
theorem graphState_ofLp (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod 2) :
    (graphState G).ofLp x =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) *
        ∏ e ∈ G.edgeFinset, if ∀ v ∈ e, x v = 1 then (-1 : ℂ) else 1 := by
  simp only [graphState, WithLp.ofLp_toLp]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext e; simp

/-- Two quantum states on `V` are local unitary (LU) equivalent if they are related by a tensor
product of single-qubit unitary operators up to global phase. -/
def LUEquiv (ψ φ : QubitHilbert V) : Prop :=
  ∃ (θ : ℝ) (U : V → Matrix.unitaryGroup (ZMod 2) ℂ),
    Complex.exp (Complex.I * θ) • tensorLin U ψ = φ

/-- Unfolding characterization of `LUEquiv`. -/
theorem luEquiv_iff (ψ φ : QubitHilbert V) :
    LUEquiv ψ φ ↔
      ∃ (θ : ℝ) (U : V → Matrix.unitaryGroup (ZMod 2) ℂ),
        Complex.exp (Complex.I * θ) • tensorLin U ψ = φ := Iff.rfl

/-- Two quantum states on `V` are local Clifford (LC) equivalent if they are related by a tensor
product of single-qubit Clifford operators up to global phase. -/
def LCEquiv (ψ φ : QubitHilbert V) : Prop :=
  ∃ (θ : ℝ) (U : V → Matrix.unitaryGroup (ZMod 2) ℂ),
    (∀ v, U v ∈ clifford1) ∧ Complex.exp (Complex.I * θ) • tensorLin U ψ = φ

/-- Unfolding characterization of `LCEquiv`. -/
theorem lcEquiv_iff (ψ φ : QubitHilbert V) :
    LCEquiv ψ φ ↔
      ∃ (θ : ℝ) (U : V → Matrix.unitaryGroup (ZMod 2) ℂ),
        (∀ v, U v ∈ clifford1) ∧ Complex.exp (Complex.I * θ) • tensorLin U ψ = φ := Iff.rfl

/-- `LCEquiv` implies `LUEquiv`. -/
theorem LCEquiv.toLUEquiv {ψ φ : QubitHilbert V} (h : LCEquiv ψ φ) : LUEquiv ψ φ := by
  obtain ⟨θ, U, _, hU⟩ := h
  exact ⟨θ, U, hU⟩

/-- Reflexivity of `LUEquiv`. -/
theorem LUEquiv.refl (ψ : QubitHilbert V) : LUEquiv ψ ψ :=
  ⟨0, fun _ ↦ 1, by simp⟩

/-- Symmetry of `LUEquiv`. -/
theorem LUEquiv.symm {ψ φ : QubitHilbert V} (h : LUEquiv ψ φ) : LUEquiv φ ψ := by
  obtain ⟨θ, U, rfl⟩ := h
  refine ⟨-θ, fun v ↦ (U v)⁻¹, ?_⟩
  rw [map_smul, smul_smul, ← Complex.exp_add]
  have h0 : Complex.I * ↑(-θ) + Complex.I * ↑θ = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]
  have hcomp := LinearMap.congr_fun (tensorLin_comp (fun v ↦ (U v)⁻¹) U) ψ
  simpa using hcomp

/-- Transitivity of `LUEquiv`. -/
theorem LUEquiv.trans {ψ φ χ : QubitHilbert V} (h₁ : LUEquiv ψ φ) (h₂ : LUEquiv φ χ) :
    LUEquiv ψ χ := by
  obtain ⟨θ₁, U₁, rfl⟩ := h₁
  obtain ⟨θ₂, U₂, rfl⟩ := h₂
  refine ⟨θ₂ + θ₁, fun v ↦ U₂ v * U₁ v, ?_⟩
  have hcomp := LinearMap.congr_fun (tensorLin_comp U₂ U₁) ψ
  rw [← hcomp, LinearMap.comp_apply, map_smul, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Reflexivity of `LCEquiv`. -/
theorem LCEquiv.refl (ψ : QubitHilbert V) : LCEquiv ψ ψ :=
  ⟨0, fun _ ↦ 1, fun _ ↦ clifford1.one_mem, by simp⟩

/-- Symmetry of `LCEquiv`. -/
theorem LCEquiv.symm {ψ φ : QubitHilbert V} (h : LCEquiv ψ φ) : LCEquiv φ ψ := by
  obtain ⟨θ, U, hC, rfl⟩ := h
  refine ⟨-θ, fun v ↦ (U v)⁻¹, fun v ↦ clifford1.inv_mem (hC v), ?_⟩
  rw [map_smul, smul_smul, ← Complex.exp_add]
  have h0 : Complex.I * ↑(-θ) + Complex.I * ↑θ = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]
  have hcomp := LinearMap.congr_fun (tensorLin_comp (fun v ↦ (U v)⁻¹) U) ψ
  simpa using hcomp

/-- Transitivity of `LCEquiv`. -/
theorem LCEquiv.trans {ψ φ χ : QubitHilbert V} (h₁ : LCEquiv ψ φ) (h₂ : LCEquiv φ χ) :
    LCEquiv ψ χ := by
  obtain ⟨θ₁, U₁, hC₁, rfl⟩ := h₁
  obtain ⟨θ₂, U₂, hC₂, rfl⟩ := h₂
  refine ⟨θ₂ + θ₁, fun v ↦ U₂ v * U₁ v, fun v ↦ clifford1.mul_mem (hC₂ v) (hC₁ v), ?_⟩
  have hcomp := LinearMap.congr_fun (tensorLin_comp U₂ U₁) ψ
  rw [← hcomp, LinearMap.comp_apply, map_smul, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- LU=LC holds for a graph state $|G\rangle$ if every graph state LU-equivalent to $|G\rangle$
is also LC-equivalent to $|G\rangle$. -/
def LULCHolds (G : SimpleGraph V) : Prop :=
  ∀ G' : SimpleGraph V, LUEquiv (graphState G) (graphState G') →
    LCEquiv (graphState G) (graphState G')

/-- Unfolding characterization of `LULCHolds`. -/
theorem lulcHolds_iff (G : SimpleGraph V) :
    LULCHolds G ↔
      ∀ G' : SimpleGraph V, LUEquiv (graphState G) (graphState G') →
        LCEquiv (graphState G) (graphState G') := Iff.rfl

/-- A pure stabilizer state on `V`: a unit vector belonging to the `1`-dimensional code subspace
of a maximal stabilizer code (`C.numLogicalQubits = 0`). -/
def IsStabilizerState (ψ : QubitHilbert V) : Prop :=
  ‖ψ‖ = 1 ∧ ∃ C : StabilizerCode V, C.numLogicalQubits = 0 ∧ ψ ∈ C.codeSubspace

/-- Unfolding characterization of `IsStabilizerState`. -/
theorem isStabilizerState_iff (ψ : QubitHilbert V) :
    IsStabilizerState ψ ↔
      ‖ψ‖ = 1 ∧ ∃ C : StabilizerCode V, C.numLogicalQubits = 0 ∧ ψ ∈ C.codeSubspace := Iff.rfl

/-- LU=LC holds for a stabilizer state $|\psi\rangle$ if every stabilizer state LU-equivalent to
$|\psi\rangle$ is also LC-equivalent to $|\psi\rangle$. -/
def LULCHoldsStabilizer (ψ : QubitHilbert V) : Prop :=
  IsStabilizerState ψ → ∀ φ : QubitHilbert V, IsStabilizerState φ →
    LUEquiv ψ φ → LCEquiv ψ φ

/-- Unfolding characterization of `LULCHoldsStabilizer`. -/
theorem lulcHoldsStabilizer_iff (ψ : QubitHilbert V) :
    LULCHoldsStabilizer ψ ↔
      IsStabilizerState ψ → ∀ φ : QubitHilbert V, IsStabilizerState φ →
        LUEquiv ψ φ → LCEquiv ψ φ := Iff.rfl

end TensorAndStates

/-! ### 2. Local complementation, pivoting, 2-incidence, and 2-local complementation -/

section GraphOperations

variable {V : Type*}

/-- Local complementation $G \star u$ on vertex `u`: complements the subgraph induced by the
neighborhood of `u`. -/
def localComp (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ¬ (G.Adj v w ↔ (G.Adj u v ∧ G.Adj u w))
  symm := ⟨fun v w h ↦ ⟨h.1.symm, by
    rw [G.adj_comm w v, and_comm]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `localComp G u`. -/
theorem localComp_adj (G : SimpleGraph V) (u v w : V) :
    (localComp G u).Adj v w ↔ v ≠ w ∧ ¬ (G.Adj v w ↔ (G.Adj u v ∧ G.Adj u w)) := Iff.rfl

/-- Local complementation is an involution: `(G ⋆ u) ⋆ u = G`. -/
@[simp] theorem localComp_localComp (G : SimpleGraph V) (u : V) :
    localComp (localComp G u) u = G := by
  ext v w
  by_cases hvw : v = w
  · subst hvw; simp
  · have huv : (localComp G u).Adj u v ↔ G.Adj u v := by
      simp only [localComp_adj, G.loopless.irrefl, false_and, iff_false, not_not]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
    have huw : (localComp G u).Adj u w ↔ G.Adj u w := by
      simp only [localComp_adj, G.loopless.irrefl, false_and, iff_false, not_not]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
    rw [localComp_adj, huv, huw, localComp_adj]
    simp only [hvw, ne_eq, not_false_eq_true, true_and]
    tauto

/-- 1-local complementation $G \star^1 A$ on an independent set `A`: toggles edge `{v, w}` iff
the number of common neighbors of `v` and `w` in `A` is odd. -/
def localCompSet (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ¬ (G.Adj v w ↔ Odd (Set.ncard {a ∈ A | G.Adj a v ∧ G.Adj a w}))
  symm := ⟨fun v w h ↦ ⟨h.1.symm, by
    have hset : {a ∈ A | G.Adj a w ∧ G.Adj a v} = {a ∈ A | G.Adj a v ∧ G.Adj a w} := by
      ext a; exact ⟨fun ⟨ha, h1, h2⟩ ↦ ⟨ha, h2, h1⟩, fun ⟨ha, h1, h2⟩ ↦ ⟨ha, h2, h1⟩⟩
    rw [G.adj_comm w v, hset]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `localCompSet G A`. -/
theorem localCompSet_adj (G : SimpleGraph V) (A : Set V) (v w : V) :
    (localCompSet G A).Adj v w ↔
      v ≠ w ∧ ¬ (G.Adj v w ↔ Odd (Set.ncard {a ∈ A | G.Adj a v ∧ G.Adj a w})) := Iff.rfl

/-- `localCompSet G ∅ = G`. -/
@[simp] theorem localCompSet_empty (G : SimpleGraph V) : localCompSet G ∅ = G := by
  ext v w
  simp only [localCompSet_adj]
  have hemp : {a ∈ (∅ : Set V) | G.Adj a v ∧ G.Adj a w} = ∅ := by ext a; simp
  rw [hemp, Set.ncard_empty]
  have hnot : ¬ Odd (0 : ℕ) := by decide
  simp only [hnot, iff_false, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- Pivoting $G \wedge uv = G \star u \star v \star u$ on a pair of vertices `u, v`. -/
def pivot (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  localComp (localComp (localComp G u) v) u

/-- Definition equality for `pivot`. -/
theorem pivot_eq (G : SimpleGraph V) (u v : V) :
    pivot G u v = localComp (localComp (localComp G u) v) u := by rfl

/-- Two graphs are LC-related if one can be obtained from the other by a finite sequence of
local complementations. -/
def LCRelated : SimpleGraph V → SimpleGraph V → Prop :=
  Relation.ReflTransGen fun G₁ G₂ ↦ ∃ u : V, G₂ = localComp G₁ u

/-- Unfolding characterization of `LCRelated`. -/
theorem lcRelated_iff (G₁ G₂ : SimpleGraph V) :
    LCRelated G₁ G₂ ↔ Relation.ReflTransGen (fun H₁ H₂ ↦ ∃ u : V, H₂ = localComp H₁ u) G₁ G₂ :=
  Iff.rfl

/-- Reflexivity of `LCRelated`. -/
theorem LCRelated.refl (G : SimpleGraph V) : LCRelated G G :=
  Relation.ReflTransGen.refl

/-- Single local complementation step in `LCRelated`. -/
theorem LCRelated.localComp (G : SimpleGraph V) (u : V) : LCRelated G (localComp G u) :=
  Relation.ReflTransGen.single ⟨u, rfl⟩

/-- Transitivity of `LCRelated`. -/
theorem LCRelated.trans {G₁ G₂ G₃ : SimpleGraph V}
    (h₁ : LCRelated G₁ G₂) (h₂ : LCRelated G₂ G₃) : LCRelated G₁ G₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Symmetry of `LCRelated` (since local complementation is an involution). -/
theorem LCRelated.symm {G₁ G₂ : SimpleGraph V} (h : LCRelated G₁ G₂) : LCRelated G₂ G₁ := by
  induction h with
  | refl => exact LCRelated.refl _
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨u, rfl⟩
    refine LCRelated.trans ?_ ih
    have hinv := LCRelated.localComp (Papers.arxiv_2603_25219.localComp b u) u
    rwa [localComp_localComp] at hinv

/-- Pivoting is an LC-related operation. -/
theorem LCRelated.pivot (G : SimpleGraph V) (u v : V) : LCRelated G (pivot G u v) :=
  ((LCRelated.localComp G u).trans (LCRelated.localComp _ v)).trans (LCRelated.localComp _ u)

/-- Definition 1 (`claudet2024local`): an independent set `S` is 2-incident in `G` if every pair
and every triplet of distinct vertices in `V \ S` has an even number of common neighbors in `S`. -/
def IsTwoIncident (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧
  (∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, u ≠ v →
    Even (Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v})) ∧
  (∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ∀ w ∈ Sᶜ, u ≠ v → u ≠ w → v ≠ w →
    Even (Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w}))

/-- Unfolding characterization of `IsTwoIncident`. -/
theorem isTwoIncident_iff (G : SimpleGraph V) (S : Set V) :
    IsTwoIncident G S ↔
      G.IsIndepSet S ∧
      (∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, u ≠ v →
        Even (Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v})) ∧
      (∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ∀ w ∈ Sᶜ, u ≠ v → u ≠ w → v ≠ w →
        Even (Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w})) := Iff.rfl

/-- Definition 2 (`claudet2024local`): 2-local complementation $G \star^2 S$ toggles edges
between vertices whose number of common neighbors in `S` is $2 \bmod 4$. -/
def twoLocalComp (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ (G.Adj u v ↔ Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v} % 4 = 2)
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by
    have hset : {a ∈ S | G.Adj a v ∧ G.Adj a u} = {a ∈ S | G.Adj a u ∧ G.Adj a v} := by
      ext a; exact ⟨fun ⟨ha, h1, h2⟩ ↦ ⟨ha, h2, h1⟩, fun ⟨ha, h1, h2⟩ ↦ ⟨ha, h2, h1⟩⟩
    rw [G.adj_comm v u, hset]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `twoLocalComp G S`. -/
theorem twoLocalComp_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (twoLocalComp G S).Adj u v ↔
      u ≠ v ∧ ¬ (G.Adj u v ↔ Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v} % 4 = 2) := Iff.rfl

/-- Two graphs are related by a sequence of local complementations containing at most one
2-local complementation (Proposition 2, `prop:lulc_less_than_31_qubits`). -/
def LU2LCRelated (G₁ G₂ : SimpleGraph V) : Prop :=
  LCRelated G₁ G₂ ∨
    ∃ (G : SimpleGraph V) (S : Set V),
      LCRelated G₁ G ∧ IsTwoIncident G S ∧ LCRelated (twoLocalComp G S) G₂

/-- Unfolding characterization of `LU2LCRelated`. -/
theorem lu2lcRelated_iff (G₁ G₂ : SimpleGraph V) :
    LU2LCRelated G₁ G₂ ↔
      LCRelated G₁ G₂ ∨
        ∃ (G : SimpleGraph V) (S : Set V),
          LCRelated G₁ G ∧ IsTwoIncident G S ∧ LCRelated (twoLocalComp G S) G₂ := Iff.rfl

/-! ### 3. Bipartite graphs, twins, reduction properties, and unital triorthogonal subspaces -/

/-- A graph `G` is bipartite with respect to the bipartition `(S, Sᶜ)`. -/
def IsBipartiteOn (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ G.IsIndepSet Sᶜ

/-- Unfolding characterization of `IsBipartiteOn`. -/
theorem isBipartiteOn_iff (G : SimpleGraph V) (S : Set V) :
    IsBipartiteOn G S ↔ G.IsIndepSet S ∧ G.IsIndepSet Sᶜ := Iff.rfl

/-- Two vertices `u` and `v` are twins in `G` if
$N_G(u) \setminus \{v\} = N_G(v) \setminus \{u\}$. -/
def IsTwin (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u \ {v} = G.neighborSet v \ {u}

/-- Unfolding characterization of `IsTwin`. -/
theorem isTwin_iff (G : SimpleGraph V) (u v : V) :
    IsTwin G u v ↔ G.neighborSet u \ {v} = G.neighborSet v \ {u} := Iff.rfl

/-- Properties 2–4 of Lemma 1 (`lemma:reduction`): every vertex has odd degree at least 3,
no two distinct vertices are twins, and `S` is 2-incident. -/
def Props2to4 (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ v : V, Odd (Set.ncard (G.neighborSet v)) ∧ 3 ≤ Set.ncard (G.neighborSet v)) ∧
  (∀ u v : V, u ≠ v → ¬ IsTwin G u v) ∧
  IsTwoIncident G S

/-- Unfolding characterization of `Props2to4`. -/
theorem props2to4_iff (G : SimpleGraph V) (S : Set V) :
    Props2to4 G S ↔
      (∀ v : V, Odd (Set.ncard (G.neighborSet v)) ∧ 3 ≤ Set.ncard (G.neighborSet v)) ∧
      (∀ u v : V, u ≠ v → ¬ IsTwin G u v) ∧
      IsTwoIncident G S := Iff.rfl

/-- Property 5 of Lemma 1 (`lemma:reduction`): there exists no subset $A \subseteq S$ such that
$G \star^2 S = G \star^1 A$. -/
def Prop5 (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ ∃ A ⊆ S, twoLocalComp G S = localCompSet G A

/-- Unfolding characterization of `Prop5`. -/
theorem prop5_iff (G : SimpleGraph V) (S : Set V) :
    Prop5 G S ↔ ¬ ∃ A ⊆ S, twoLocalComp G S = localCompSet G A := Iff.rfl

/-- The $|V \setminus S| \times |V|$ binary matrix $M_G = [I \mid A]$ associated to a bipartite
graph `G` with bipartition `(S, Sᶜ)`. -/
def graphMatrix (G : SimpleGraph V) (S : Set V) : Matrix (↥Sᶜ) V (ZMod 2) :=
  let : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  let : DecidableEq V := Classical.decEq V
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  Matrix.of fun b v ↦
    if v = b.1 then 1 else if v ∈ S ∧ G.Adj b.1 v then 1 else 0

/-- Entry of `graphMatrix G S` at a column `v ∈ Sᶜ` equals the Kronecker delta. -/
theorem graphMatrix_apply_not_mem (G : SimpleGraph V) (S : Set V) (b : ↥Sᶜ) {v : V}
    (hv : v ∉ S) [Decidable (v = b.1)] :
    graphMatrix G S b v = if v = b.1 then 1 else 0 := by
  simp only [graphMatrix, Matrix.of_apply]
  by_cases h : v = b.1
  · simp [h]
  · simp [h, hv]

/-- Entry of `graphMatrix G S` at a column `a ∈ S` indicates adjacency to `b`. -/
theorem graphMatrix_apply_mem (G : SimpleGraph V) (S : Set V) (b : ↥Sᶜ) {a : V}
    (ha : a ∈ S) [Decidable (G.Adj b.1 a)] :
    graphMatrix G S b a = if G.Adj b.1 a then 1 else 0 := by
  have hne : a ≠ b.1 := fun h ↦ b.2 (h ▸ ha)
  simp only [graphMatrix, Matrix.of_apply, hne, ↓reduceIte, ha, true_and]

/-- A binary linear code $W \subseteq \mathbb{F}_2^V$ is a *unital triorthogonal subspace*
(`nezami2022`, Lemma 2–3) if it contains the all-ones vector, every triple of codewords has even
triple-product weight, and `W` separates coordinates (no repeated columns in a generator matrix). -/
def IsUnitalTriorthogonal [Fintype V] (W : TauCeti.LinearCode (ZMod 2) V) : Prop :=
  (fun _ : V ↦ (1 : ZMod 2)) ∈ W ∧
  (∀ r₁ ∈ W, ∀ r₂ ∈ W, ∀ r₃ ∈ W, ∑ v : V, r₁ v * r₂ v * r₃ v = 0) ∧
  (∀ u v : V, u ≠ v → ∃ r ∈ W, r u ≠ r v)

/-- Unfolding characterization of `IsUnitalTriorthogonal`. -/
theorem isUnitalTriorthogonal_iff [Fintype V] (W : TauCeti.LinearCode (ZMod 2) V) :
    IsUnitalTriorthogonal W ↔
      (fun _ : V ↦ (1 : ZMod 2)) ∈ W ∧
      (∀ r₁ ∈ W, ∀ r₂ ∈ W, ∀ r₃ ∈ W, ∑ v : V, r₁ v * r₂ v * r₃ v = 0) ∧
      (∀ u v : V, u ≠ v → ∃ r ∈ W, r u ≠ r v) := Iff.rfl

/-- A bipartite graph `(G, S)` on `V` satisfying Properties 2–4. -/
@[ext]
structure BipartiteTriGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The designated independent part `S`. -/
  part : Set V
  /-- `graph` is bipartite with respect to `(part, partᶜ)`. -/
  isBipartite : IsBipartiteOn graph part
  /-- `(graph, part)` satisfies Properties 2–4. -/
  props2to4 : Props2to4 graph part

/-- Single-step pivoting or vertex-permutation relation between bipartite graphs on `V`
satisfying Properties 2–4. -/
def PivotPermStep (X Y : BipartiteTriGraph V) : Prop :=
  (∃ a ∈ X.part, ∃ b ∈ X.partᶜ, X.graph.Adj a b ∧
    Y.graph = pivot X.graph a b ∧ Y.part = symmDiff X.part {a, b}) ∨
  (∃ σ : Equiv.Perm V,
    (∀ u v : V, Y.graph.Adj (σ u) (σ v) ↔ X.graph.Adj u v) ∧
    Y.part = σ '' X.part)

/-- Unfolding characterization of `PivotPermStep`. -/
theorem pivotPermStep_iff (X Y : BipartiteTriGraph V) :
    PivotPermStep X Y ↔
      (∃ a ∈ X.part, ∃ b ∈ X.partᶜ, X.graph.Adj a b ∧
        Y.graph = pivot X.graph a b ∧ Y.part = symmDiff X.part {a, b}) ∨
      (∃ σ : Equiv.Perm V,
        (∀ u v : V, Y.graph.Adj (σ u) (σ v) ↔ X.graph.Adj u v) ∧
        Y.part = σ '' X.part) := Iff.rfl

/-- Equivalence relation generated by pivoting and vertex permutations on `BipartiteTriGraph V`. -/
def PivotPermRel : BipartiteTriGraph V → BipartiteTriGraph V → Prop :=
  Relation.EqvGen PivotPermStep

/-- Unfolding characterization of `PivotPermRel`. -/
theorem pivotPermRel_iff (X Y : BipartiteTriGraph V) :
    PivotPermRel X Y ↔ Relation.EqvGen PivotPermStep X Y := Iff.rfl

end GraphOperations

/-! ### 4. Concrete graphs from Figures 1–4 -/

/-- Helper: build a bipartite `SimpleGraph (Fin k ⊕ Fin m)` from a family of top-vertex
neighborhoods in `Finset (Fin k)`. -/
def bipartiteOfTopList {k m : ℕ} (nbrs : Fin m → Finset (Fin k)) :
    SimpleGraph (Fin k ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | Sum.inl b, Sum.inr t => b ∈ nbrs t
    | Sum.inr t, Sum.inl b => b ∈ nbrs t
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Adjacency in `bipartiteOfTopList` between bottom and top vertices. -/
@[simp] theorem bipartiteOfTopList_adj_inl_inr {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (b : Fin k) (t : Fin m) :
    (bipartiteOfTopList nbrs).Adj (Sum.inl b) (Sum.inr t) ↔ b ∈ nbrs t := Iff.rfl

/-- Adjacency in `bipartiteOfTopList` between top and bottom vertices. -/
@[simp] theorem bipartiteOfTopList_adj_inr_inl {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (t : Fin m) (b : Fin k) :
    (bipartiteOfTopList nbrs).Adj (Sum.inr t) (Sum.inl b) ↔ b ∈ nbrs t := Iff.rfl

/-- Bottom vertices are non-adjacent in `bipartiteOfTopList`. -/
@[simp] theorem bipartiteOfTopList_adj_inl_inl {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (b₁ b₂ : Fin k) :
    ¬ (bipartiteOfTopList nbrs).Adj (Sum.inl b₁) (Sum.inl b₂) := id

/-- Top vertices are non-adjacent in `bipartiteOfTopList`. -/
@[simp] theorem bipartiteOfTopList_adj_inr_inr {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (t₁ t₂ : Fin m) :
    ¬ (bipartiteOfTopList nbrs).Adj (Sum.inr t₁) (Sum.inr t₂) := id

/-- The top-vertex neighborhoods of the 16-vertex graph (Figure 3, `fig:candidate16`):
5 bottom vertices and 11 top vertices (all 10 subsets of size 3 plus `{0,1,2,3,4}`). -/
@[expose] def candidate16TopNbrs : Fin 11 → Finset (Fin 5) :=
  ![{0, 1, 2, 3, 4},
    {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
    {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}]

/-- The 16-vertex bipartite graph of Figure 3 (`fig:candidate16`), corresponding to the unique
unital triorthogonal subspace in $\mathbb{F}_2^{16}$. -/
@[expose] def candidate16Graph : SimpleGraph (Fin 5 ⊕ Fin 11) :=
  bipartiteOfTopList candidate16TopNbrs

/-- The top-vertex set `S` of `candidate16Graph`. -/
@[expose] def candidate16Part : Set (Fin 5 ⊕ Fin 11) := Set.range Sum.inr

/-- The top-vertex neighborhoods of the 24-vertex graph (Figure 4, `fig:candidate24`):
7 bottom vertices (`0..6` for `1..7`) and 17 top vertices (`1` of degree 7, `3` of degree 5,
and `13` of degree 3 with at least 2 neighbors in `{4, 5, 6}`). -/
@[expose] def candidate24TopNbrs : Fin 17 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6},
    {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 3, 6},
    {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5},
    {0, 4, 6}, {1, 4, 6}, {2, 4, 6}, {3, 4, 6},
    {0, 5, 6}, {1, 5, 6}, {2, 5, 6}, {3, 5, 6},
    {4, 5, 6}]

/-- The 24-vertex bipartite graph of Figure 4 (`fig:candidate24`), corresponding to the unique
unital triorthogonal subspace in $\mathbb{F}_2^{24}$. -/
@[expose] def candidate24Graph : SimpleGraph (Fin 7 ⊕ Fin 17) :=
  bipartiteOfTopList candidate24TopNbrs

/-- The top-vertex set `S` of `candidate24Graph`. -/
@[expose] def candidate24Part : Set (Fin 7 ⊕ Fin 17) := Set.range Sum.inr

/-- The top-vertex neighborhoods of the 27-qubit counterexample (Figure 1, `fig:ce27`):
6 bottom vertices and 21 top vertices (all 6 subsets of size 5 and all 15 subsets of size 4). -/
@[expose] def ce27TopNbrs : Fin 21 → Finset (Fin 6) :=
  ![{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 5},
    {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5},
    {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5},
    {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5},
    {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}]

/-- The 27-vertex bipartite graph of Figure 1 (`fig:ce27`, leftmost graph). -/
@[expose] def ce27Graph : SimpleGraph (Fin 6 ⊕ Fin 21) :=
  bipartiteOfTopList ce27TopNbrs

/-- The top-vertex set `S` of `ce27Graph`. -/
@[expose] def ce27Part : Set (Fin 6 ⊕ Fin 21) := Set.range Sum.inr

/-- The top-vertex neighborhoods of the 28-qubit counterexample (Figure 2, `fig:ce28`):
7 bottom vertices and 21 top vertices (all $\binom{7}{5} = 21$ subsets of size 5). -/
@[expose] def ce28TopNbrs : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 3, 6}, {0, 1, 2, 4, 5}, {0, 1, 2, 4, 6},
    {0, 1, 2, 5, 6}, {0, 1, 3, 4, 5}, {0, 1, 3, 4, 6}, {0, 1, 3, 5, 6}, {0, 1, 4, 5, 6},
    {0, 2, 3, 4, 5}, {0, 2, 3, 4, 6}, {0, 2, 3, 5, 6}, {0, 2, 4, 5, 6}, {0, 3, 4, 5, 6},
    {1, 2, 3, 4, 5}, {1, 2, 3, 4, 6}, {1, 2, 3, 5, 6}, {1, 2, 4, 5, 6}, {1, 3, 4, 5, 6},
    {2, 3, 4, 5, 6}]

/-- The 28-vertex bipartite graph of Figure 2 (`fig:ce28`, leftmost graph). -/
@[expose] def ce28Graph : SimpleGraph (Fin 7 ⊕ Fin 21) :=
  bipartiteOfTopList ce28TopNbrs

/-- The top-vertex set `S` of `ce28Graph`. -/
@[expose] def ce28Part : Set (Fin 7 ⊕ Fin 21) := Set.range Sum.inr

end Papers.arxiv_2603_25219

end
