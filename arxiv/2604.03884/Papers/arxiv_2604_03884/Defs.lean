module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrun Zhao, Nengkun Yu, "Formalizing CHSH
   Rigidity in Lean 4", arXiv:2604.03884, https://arxiv.org/abs/2604.03884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Core Definitions for Robust CHSH Rigidity (`arXiv:2604.03884`)

This module defines the single-qubit Hilbert space `Qubit = EuclideanSpace ℂ (Fin 2)`, binary
observables (`IsBinaryObservable`), abstract bipartite CHSH strategies (`CHSHStrategy`), the
canonical Pauli/Hadamard/rotation operators built on `TauCeti.pauli`, the orthonormal Bell basis
`{|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩}` on `Qubit ⊗[ℂ] Qubit`, the canonical two-qubit CHSH operator `K`, its
spectral decomposition in the Bell basis, and the optimal canonical two-qubit CHSH strategy
(`main.tex`, Sections 3.1–3.2 and 5, `arXiv:2604.03884`).

## Main definitions

* `Papers.arxiv_2604_03884.Qubit`, `ket0`, `ket1`, `proj0`, `proj1`: single-qubit space and basis.
* `Papers.arxiv_2604_03884.IsBinaryObservable`: self-adjoint involutions on complex inner product
  spaces.
* `Papers.arxiv_2604_03884.CHSHStrategy`, `chshOp`, `chshBias`: abstract bipartite CHSH strategy,
  operator, and bias.
* `Papers.arxiv_2604_03884.pauliZ`, `pauliX`, `hadamard`, `hadamardPrime`, `rotation`,
  `auxState`: canonical single-qubit observables and Bob's rotation gate `R`.
* `Papers.arxiv_2604_03884.bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`,
  `bellBasis`: standard Bell states and orthonormal Bell basis of `Qubit ⊗[ℂ] Qubit`.
* `Papers.arxiv_2604_03884.canonicalK`, `canonicalCHSHStrategy`: canonical two-qubit CHSH
  operator and optimal EPR strategy.

## Main results

* `Papers.arxiv_2604_03884.IsBinaryObservable.isometry`: every binary observable is a linear
  isometry (valid on arbitrary, possibly infinite-dimensional inner product spaces).
* `Papers.arxiv_2604_03884.rotation_conj_pauliZ`, `rotation_conj_pauliX`: `R Z R† = H` and
  `R X R† = H'`.
* `Papers.arxiv_2604_03884.canonicalK_eq_sqrt_two_smul`: `K = √2 (Z ⊗ Z + X ⊗ X)`.
* `Papers.arxiv_2604_03884.canonicalK_spectral_decomposition`:
  `K = 2√2 |Φ⁺⟩⟨Φ⁺| - 2√2 |Ψ⁻⟩⟨Ψ⁻|`.
* `Papers.arxiv_2604_03884.chshBias_canonicalCHSHStrategy`: the canonical strategy attains
  Tsirelson's bound `2√2`.
-/

public section

namespace Papers.arxiv_2604_03884

open scoped TensorProduct InnerProductSpace

/-! ### Single-qubit space and computational basis -/

/-- The single-qubit complex Hilbert space `ℂ²`. -/
abbrev Qubit : Type := EuclideanSpace ℂ (Fin 2)

/-- Computational basis state `|0⟩` in `Qubit`. -/
noncomputable def ket0 : Qubit := EuclideanSpace.basisFun (Fin 2) ℂ 0

/-- Computational basis state `|1⟩` in `Qubit`. -/
noncomputable def ket1 : Qubit := EuclideanSpace.basisFun (Fin 2) ℂ 1

/-- Rank-one projector `|0⟩⟨0|` on `Qubit`. -/
noncomputable def proj0 : Qubit →ₗ[ℂ] Qubit :=
  (InnerProductSpace.rankOne ℂ ket0 ket0).toLinearMap

/-- Rank-one projector `|1⟩⟨1|` on `Qubit`. -/
noncomputable def proj1 : Qubit →ₗ[ℂ] Qubit :=
  (InnerProductSpace.rankOne ℂ ket1 ket1).toLinearMap

@[simp] theorem norm_ket0 : ‖ket0‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0

@[simp] theorem norm_ket1 : ‖ket1‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 1

theorem inner_ket0_ket0 : ⟪ket0, ket0⟫_ℂ = 1 := by
  simp [ket0]

theorem inner_ket1_ket1 : ⟪ket1, ket1⟫_ℂ = 1 := by
  simp [ket1]

@[simp] theorem inner_ket0_ket1 : ⟪ket0, ket1⟫_ℂ = 0 := by
  have h := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal 0 1
  simpa [ket0, ket1] using h

@[simp] theorem inner_ket1_ket0 : ⟪ket1, ket0⟫_ℂ = 0 := by
  have h := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal 1 0
  simpa [ket0, ket1] using h

@[simp] theorem proj0_apply (v : Qubit) : proj0 v = ⟪ket0, v⟫_ℂ • ket0 := by
  simp [proj0, InnerProductSpace.rankOne_apply]

@[simp] theorem proj1_apply (v : Qubit) : proj1 v = ⟪ket1, v⟫_ℂ • ket1 := by
  simp [proj1, InnerProductSpace.rankOne_apply]

theorem proj0_ket0 : proj0 ket0 = ket0 := by simp

theorem proj0_ket1 : proj0 ket1 = 0 := by simp

theorem proj1_ket0 : proj1 ket0 = 0 := by simp

theorem proj1_ket1 : proj1 ket1 = ket1 := by simp

/-- Computational-basis expansion of any qubit vector `v = ⟨0|v⟩|0⟩ + ⟨1|v⟩|1⟩`. -/
theorem qubit_decomp (v : Qubit) : v = ⟪ket0, v⟫_ℂ • ket0 + ⟪ket1, v⟫_ℂ • ket1 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr' v
  simpa [Fin.sum_univ_two, ket0, ket1] using h.symm

/-- `|0⟩⟨0| + |1⟩⟨1| = I` on `Qubit`. -/
theorem proj0_add_proj1 : proj0 + proj1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.add_apply, proj0_apply, proj1_apply, LinearMap.id_apply]
  exact (qubit_decomp v).symm

/-- Extensionality for linear maps out of `Qubit` on `{|0⟩, |1⟩}`. -/
theorem qubit_linearMap_ext {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : Qubit →ₗ[ℂ] E} (h0 : f ket0 = g ket0) (h1 : f ket1 = g ket1) : f = g := by
  apply LinearMap.ext
  intro v
  conv_lhs => rw [qubit_decomp v]
  conv_rhs => rw [qubit_decomp v]
  simp [h0, h1]

/-! ### Binary observables -/

/-- A binary observable is a self-adjoint (symmetric) involution `A : H →ₗ[ℂ] H`. -/
class IsBinaryObservable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) : Prop where
  /-- Symmetry (self-adjointness): `⟨A x, y⟩ = ⟨x, A y⟩`. -/
  symm : A.IsSymmetric
  /-- Involution property: `A² = I`. -/
  sq_one : A ∘ₗ A = LinearMap.id

namespace IsBinaryObservable

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Applying a binary observable twice returns the original vector. -/
@[simp] theorem apply_apply (A : H →ₗ[ℂ] H) [hA : IsBinaryObservable A] (x : H) :
    A (A x) = x := by
  have h := LinearMap.congr_fun hA.sq_one x
  simpa using h

/-- Every binary observable preserves inner products. -/
theorem inner_map_map (A : H →ₗ[ℂ] H) [hA : IsBinaryObservable A] (x y : H) :
    ⟪A x, A y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [hA.symm x (A y), apply_apply]

/-- Every binary observable preserves norms. -/
theorem norm_map (A : H →ₗ[ℂ] H) [IsBinaryObservable A] (x : H) :
    ‖A x‖ = ‖x‖ := by
  have h : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_map_map A x x]
  nlinarith [norm_nonneg (A x), norm_nonneg x]

/-- Every binary observable is a metric isometry. -/
theorem isometry (A : H →ₗ[ℂ] H) [IsBinaryObservable A] : Isometry A :=
  AddMonoidHomClass.isometry_of_norm A (norm_map A)

/-- Bundle a binary observable as a `LinearIsometry`. -/
noncomputable def toLinearIsometry (A : H →ₗ[ℂ] H) [IsBinaryObservable A] :
    H →ₗᵢ[ℂ] H :=
  { toLinearMap := A
    norm_map' := norm_map A }

/-- Bundle a binary observable as a unitary `LinearIsometryEquiv` (its own inverse). -/
noncomputable def toLinearIsometryEquiv (A : H →ₗ[ℂ] H) [IsBinaryObservable A] :
    H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofLinearIsometry (toLinearIsometry A) (toLinearIsometry A)
    (by ext x; exact apply_apply A x) (by ext x; exact apply_apply A x)

@[simp] theorem toLinearIsometry_apply (A : H →ₗ[ℂ] H) [IsBinaryObservable A] (x : H) :
    toLinearIsometry A x = A x := by
  simp [toLinearIsometry]

@[simp] theorem toLinearIsometryEquiv_apply (A : H →ₗ[ℂ] H) [IsBinaryObservable A] (x : H) :
    toLinearIsometryEquiv A x = A x := by
  simp [toLinearIsometryEquiv]

/-- The identity operator is a binary observable. -/
theorem id : IsBinaryObservable (LinearMap.id : H →ₗ[ℂ] H) where
  symm _ _ := rfl
  sq_one := rfl

/-- The tensor product of two symmetric linear maps is symmetric. -/
theorem isSymmetric_tensorMap {A : H →ₗ[ℂ] H} {B : H' →ₗ[ℂ] H'}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (TensorProduct.map A B).IsSymmetric := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [TensorProduct.map_tmul, TensorProduct.inner_tmul, hA a c, hB b d]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, inner_add_left, hx₁, hx₂]

/-- The tensor product of two binary observables is a binary observable. -/
theorem tensorMap (A : H →ₗ[ℂ] H) (B : H' →ₗ[ℂ] H')
    [hA : IsBinaryObservable A] [hB : IsBinaryObservable B] :
    IsBinaryObservable (TensorProduct.map A B) where
  symm := isSymmetric_tensorMap hA.symm hB.symm
  sq_one := by
    rw [← TensorProduct.map_comp, hA.sq_one, hB.sq_one, TensorProduct.map_id]

/-- Tensoring a binary observable on the right with `id` gives a binary observable. -/
theorem rTensor (A : H →ₗ[ℂ] H) [IsBinaryObservable A] :
    IsBinaryObservable (TensorProduct.map A (LinearMap.id : H' →ₗ[ℂ] H')) :=
  have : IsBinaryObservable (LinearMap.id : H' →ₗ[ℂ] H') := IsBinaryObservable.id
  tensorMap A LinearMap.id

/-- Tensoring a binary observable on the left with `id` gives a binary observable. -/
theorem lTensor (B : H' →ₗ[ℂ] H') [IsBinaryObservable B] :
    IsBinaryObservable (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) B) :=
  have : IsBinaryObservable (LinearMap.id : H →ₗ[ℂ] H) := IsBinaryObservable.id
  tensorMap LinearMap.id B

end IsBinaryObservable

/-! ### Tensor-product linear map helpers -/

section TensorHelpers

variable {E₁ E₂ F₁ F₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]

/-- Subtraction on the left factor of `TensorProduct.map`. -/
theorem tensorMap_sub_left (f₁ f₂ : E₁ →ₗ[ℂ] F₁) (g : E₂ →ₗ[ℂ] F₂) :
    TensorProduct.map (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g := by
  apply TensorProduct.ext'
  intro a b
  simp [TensorProduct.sub_tmul]

/-- Subtraction on the right factor of `TensorProduct.map`. -/
theorem tensorMap_sub_right (f : E₁ →ₗ[ℂ] F₁) (g₁ g₂ : E₂ →ₗ[ℂ] F₂) :
    TensorProduct.map f (g₁ - g₂) = TensorProduct.map f g₁ - TensorProduct.map f g₂ := by
  apply TensorProduct.ext'
  intro a b
  simp [TensorProduct.tmul_sub]

/-- Scalar multiplication on the left factor of `TensorProduct.map`. -/
theorem tensorMap_smul_left (c : ℂ) (f : E₁ →ₗ[ℂ] F₁) (g : E₂ →ₗ[ℂ] F₂) :
    TensorProduct.map (c • f) g = c • TensorProduct.map f g := by
  apply TensorProduct.ext'
  intro a b
  simp [← TensorProduct.smul_tmul']

/-- Scalar multiplication on the right factor of `TensorProduct.map`. -/
theorem tensorMap_smul_right (c : ℂ) (f : E₁ →ₗ[ℂ] F₁) (g : E₂ →ₗ[ℂ] F₂) :
    TensorProduct.map f (c • g) = c • TensorProduct.map f g := by
  apply TensorProduct.ext'
  intro a b
  simp [TensorProduct.tmul_smul]

/-- The tensor product of two isometric linear maps preserves inner products. -/
theorem inner_tensorMap_of_isometry {f : E₁ →ₗ[ℂ] F₁} {g : E₂ →ₗ[ℂ] F₂}
    (hf : Isometry f) (hg : Isometry g) (x y : E₁ ⊗[ℂ] E₂) :
    ⟪TensorProduct.map f g x, TensorProduct.map f g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let f' : E₁ →ₗᵢ[ℂ] F₁ :=
    { toLinearMap := f
      norm_map' := fun v ↦ by simpa [dist_zero_right] using hf.dist_eq v 0 }
  let g' : E₂ →ₗᵢ[ℂ] F₂ :=
    { toLinearMap := g
      norm_map' := fun v ↦ by simpa [dist_zero_right] using hg.dist_eq v 0 }
  exact TensorProduct.inner_map_map f' g' x y

/-- The tensor product of two isometric linear maps preserves norms. -/
theorem norm_tensorMap_of_isometry {f : E₁ →ₗ[ℂ] F₁} {g : E₂ →ₗ[ℂ] F₂}
    (hf : Isometry f) (hg : Isometry g) (x : E₁ ⊗[ℂ] E₂) :
    ‖TensorProduct.map f g x‖ = ‖x‖ := by
  let f' : E₁ →ₗᵢ[ℂ] F₁ :=
    { toLinearMap := f
      norm_map' := fun v ↦ by simpa [dist_zero_right] using hf.dist_eq v 0 }
  let g' : E₂ →ₗᵢ[ℂ] F₂ :=
    { toLinearMap := g
      norm_map' := fun v ↦ by simpa [dist_zero_right] using hg.dist_eq v 0 }
  exact TensorProduct.norm_map f' g' x

end TensorHelpers

/-! ### Abstract CHSH strategies and operators -/

/-- An abstract bipartite CHSH strategy `S = (|ψ⟩, A₀, A₁, B₀, B₁)` on complex inner product
spaces `H_A` and `H_B` (`main.tex`, Section 3.2 & Section 5). -/
structure CHSHStrategy (H_A H_B : Type*)
    [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
    [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B] where
  /-- Shared bipartite quantum state `|ψ⟩ ∈ H_A ⊗ H_B`. -/
  psi : H_A ⊗[ℂ] H_B
  /-- Normalization condition `‖ψ‖ = 1`. -/
  psi_norm : ‖psi‖ = 1
  /-- Alice's first binary observable `A₀`. -/
  A0 : H_A →ₗ[ℂ] H_A
  /-- Alice's second binary observable `A₁`. -/
  A1 : H_A →ₗ[ℂ] H_A
  /-- Bob's first binary observable `B₀`. -/
  B0 : H_B →ₗ[ℂ] H_B
  /-- Bob's second binary observable `B₁`. -/
  B1 : H_B →ₗ[ℂ] H_B
  /-- `A₀` is a binary observable. -/
  A0_bin : IsBinaryObservable A0
  /-- `A₁` is a binary observable. -/
  A1_bin : IsBinaryObservable A1
  /-- `B₀` is a binary observable. -/
  B0_bin : IsBinaryObservable B0
  /-- `B₁` is a binary observable. -/
  B1_bin : IsBinaryObservable B1

section StrategyDefs

variable {H_A H_B : Type*} [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
  [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B]

/-- Local action `A ⊗ I` of an Alice-side operator on `H_A ⊗ H_B`. -/
noncomputable def applyAlice (A : H_A →ₗ[ℂ] H_A) :
    (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
  TensorProduct.map A (LinearMap.id : H_B →ₗ[ℂ] H_B)

/-- Local action `I ⊗ B` of a Bob-side operator on `H_A ⊗ H_B`. -/
noncomputable def applyBob (B : H_B →ₗ[ℂ] H_B) :
    (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
  TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) B

/-- Characterization of `applyAlice A` as `A ⊗ₗ id`. -/
theorem applyAlice_eq (A : H_A →ₗ[ℂ] H_A) :
    applyAlice (H_B := H_B) A = TensorProduct.map A (LinearMap.id : H_B →ₗ[ℂ] H_B) := by
  simp [applyAlice]

/-- Characterization of `applyBob B` as `id ⊗ₗ B`. -/
theorem applyBob_eq (B : H_B →ₗ[ℂ] H_B) :
    applyBob (H_A := H_A) B = TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) B := by
  simp [applyBob]

@[simp] theorem applyAlice_tmul (A : H_A →ₗ[ℂ] H_A) (a : H_A) (b : H_B) :
    applyAlice A (a ⊗ₜ[ℂ] b) = A a ⊗ₜ[ℂ] b := by
  simp [applyAlice]

@[simp] theorem applyBob_tmul (B : H_B →ₗ[ℂ] H_B) (a : H_A) (b : H_B) :
    applyBob B (a ⊗ₜ[ℂ] b) = a ⊗ₜ[ℂ] B b := by
  simp [applyBob]

/-- Composition law for `applyAlice`. -/
theorem applyAlice_comp (A₁ A₂ : H_A →ₗ[ℂ] H_A) :
    applyAlice (H_B := H_B) (A₁ ∘ₗ A₂) = applyAlice A₁ ∘ₗ applyAlice A₂ := by
  simp [applyAlice, ← TensorProduct.map_comp]

/-- Composition law for `applyBob`. -/
theorem applyBob_comp (B₁ B₂ : H_B →ₗ[ℂ] H_B) :
    applyBob (H_A := H_A) (B₁ ∘ₗ B₂) = applyBob B₁ ∘ₗ applyBob B₂ := by
  simp [applyBob, ← TensorProduct.map_comp]

/-- Additivity of `applyAlice`. -/
theorem applyAlice_add (A₁ A₂ : H_A →ₗ[ℂ] H_A) :
    applyAlice (H_B := H_B) (A₁ + A₂) = applyAlice A₁ + applyAlice A₂ := by
  simp [applyAlice, TensorProduct.map_add_left]

/-- Additivity of `applyBob`. -/
theorem applyBob_add (B₁ B₂ : H_B →ₗ[ℂ] H_B) :
    applyBob (H_A := H_A) (B₁ + B₂) = applyBob B₁ + applyBob B₂ := by
  simp [applyBob, TensorProduct.map_add_right]

/-- Local Alice and Bob operators commute: `(A ⊗ I)(I ⊗ B) = (I ⊗ B)(A ⊗ I)`. -/
theorem applyAlice_applyBob_comm (A : H_A →ₗ[ℂ] H_A) (B : H_B →ₗ[ℂ] H_B) (v : H_A ⊗[ℂ] H_B) :
    applyAlice A (applyBob B v) = applyBob B (applyAlice A v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, applyAlice, applyBob,
    ← TensorProduct.map_comp, ← TensorProduct.map_comp,
    LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- `applyAlice A` is symmetric whenever `A` is symmetric. -/
theorem isSymmetric_applyAlice {A : H_A →ₗ[ℂ] H_A} (hA : A.IsSymmetric) :
    (applyAlice (H_B := H_B) A).IsSymmetric :=
  IsBinaryObservable.isSymmetric_tensorMap hA (fun _ _ ↦ rfl)

/-- `applyBob B` is symmetric whenever `B` is symmetric. -/
theorem isSymmetric_applyBob {B : H_B →ₗ[ℂ] H_B} (hB : B.IsSymmetric) :
    (applyBob (H_A := H_A) B).IsSymmetric :=
  IsBinaryObservable.isSymmetric_tensorMap (fun _ _ ↦ rfl) hB

/-- `applyAlice A` is a binary observable whenever `A` is. -/
theorem isBinaryObservable_applyAlice (A : H_A →ₗ[ℂ] H_A) [IsBinaryObservable A] :
    IsBinaryObservable (applyAlice (H_B := H_B) A) :=
  IsBinaryObservable.rTensor A

/-- `applyBob B` is a binary observable whenever `B` is. -/
theorem isBinaryObservable_applyBob (B : H_B →ₗ[ℂ] H_B) [IsBinaryObservable B] :
    IsBinaryObservable (applyBob (H_A := H_A) B) :=
  IsBinaryObservable.lTensor B

/-- General CHSH operator `A₀ ⊗ B₀ + A₀ ⊗ B₁ + A₁ ⊗ B₀ - A₁ ⊗ B₁`. -/
noncomputable def chshOp (A0 A1 : H_A →ₗ[ℂ] H_A) (B0 B1 : H_B →ₗ[ℂ] H_B) :
    (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
  TensorProduct.map A0 B0 + TensorProduct.map A0 B1 +
    TensorProduct.map A1 B0 - TensorProduct.map A1 B1

/-- Explicit expansion of `chshOp`. -/
theorem chshOp_eq (A0 A1 : H_A →ₗ[ℂ] H_A) (B0 B1 : H_B →ₗ[ℂ] H_B) :
    chshOp A0 A1 B0 B1 =
      TensorProduct.map A0 B0 + TensorProduct.map A0 B1 +
        TensorProduct.map A1 B0 - TensorProduct.map A1 B1 := by
  simp [chshOp]

/-- The CHSH bias `β(S) = Re⟨ψ | CHSH | ψ⟩` of a strategy `S`. -/
noncomputable def chshBias (S : CHSHStrategy H_A H_B) : ℝ :=
  Complex.re ⟪S.psi, chshOp S.A0 S.A1 S.B0 S.B1 S.psi⟫_ℂ

/-- Explicit expansion of `chshBias`. -/
theorem chshBias_eq (S : CHSHStrategy H_A H_B) :
    chshBias S = Complex.re ⟪S.psi, chshOp S.A0 S.A1 S.B0 S.B1 S.psi⟫_ℂ := by
  simp [chshBias]

/-- The CHSH operator is symmetric when all four observables are symmetric. -/
theorem isSymmetric_chshOp {A0 A1 : H_A →ₗ[ℂ] H_A} {B0 B1 : H_B →ₗ[ℂ] H_B}
    (hA0 : A0.IsSymmetric) (hA1 : A1.IsSymmetric)
    (hB0 : B0.IsSymmetric) (hB1 : B1.IsSymmetric) :
    (chshOp A0 A1 B0 B1).IsSymmetric := by
  intro x y
  simp only [chshOp, LinearMap.sub_apply, LinearMap.add_apply,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  rw [IsBinaryObservable.isSymmetric_tensorMap hA0 hB0 x y,
    IsBinaryObservable.isSymmetric_tensorMap hA0 hB1 x y,
    IsBinaryObservable.isSymmetric_tensorMap hA1 hB0 x y,
    IsBinaryObservable.isSymmetric_tensorMap hA1 hB1 x y]

/-- `⟨ψ | CHSH | ψ⟩` is real, so its complex value equals `(chshBias S : ℂ)`. -/
theorem inner_chshOp_eq_ofReal_chshBias (S : CHSHStrategy H_A H_B) :
    ⟪S.psi, chshOp S.A0 S.A1 S.B0 S.B1 S.psi⟫_ℂ = (chshBias S : ℂ) := by
  have hsym := isSymmetric_chshOp S.A0_bin.symm S.A1_bin.symm S.B0_bin.symm S.B1_bin.symm
  have hconj : starRingEnd ℂ ⟪S.psi, chshOp S.A0 S.A1 S.B0 S.B1 S.psi⟫_ℂ =
      ⟪S.psi, chshOp S.A0 S.A1 S.B0 S.B1 S.psi⟫_ℂ := by
    rw [inner_conj_symm, hsym S.psi S.psi]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

end StrategyDefs

/-! ### Canonical single-qubit observables via `TauCeti.pauli` -/

/-- Helper turning a real Bloch vector `x ∈ ℝ³` into the linear map `(TauCeti.pauli x)` on `Qubit`.
-/
noncomputable def blochOp (x : Fin 3 → ℝ) : Qubit →ₗ[ℂ] Qubit :=
  Matrix.toEuclideanLin (TauCeti.pauli x)

/-- Every Bloch operator `blochOp x` is symmetric on `Qubit`. -/
theorem isSymmetric_blochOp (x : Fin 3 → ℝ) : (blochOp x).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_pauli x)

private theorem blochOp_apply_ket0 (x : Fin 3 → ℝ) :
    blochOp x ket0 = (x 2 : ℂ) • ket0 + ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) • ket1 := by
  have h0 : ket0 = (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis 0 := by simp [ket0]
  have h1 : ket1 = (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis 1 := by simp [ket1]
  rw [blochOp, Matrix.toEuclideanLin_eq_toLin_orthonormal, h0, Matrix.toLin_self]
  rw [Fin.sum_univ_two, ← h0, ← h1]
  simp [TauCeti.pauli_apply]

private theorem blochOp_apply_ket1 (x : Fin 3 → ℝ) :
    blochOp x ket1 = ((x 0 : ℂ) - (x 1 : ℂ) * Complex.I) • ket0 + (-(x 2 : ℂ)) • ket1 := by
  have h0 : ket0 = (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis 0 := by simp [ket0]
  have h1 : ket1 = (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis 1 := by simp [ket1]
  rw [blochOp, Matrix.toEuclideanLin_eq_toLin_orthonormal, h1, Matrix.toLin_self]
  rw [Fin.sum_univ_two, ← h0, ← h1]
  simp [TauCeti.pauli_apply]

/-- For a unit Bloch vector `x ⬝ᵥ x = 1`, `blochOp x` is a binary observable. -/
theorem isBinaryObservable_blochOp {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    IsBinaryObservable (blochOp x) where
  symm := isSymmetric_blochOp x
  sq_one := by
    have hmul := Matrix.toLin_mul (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (TauCeti.pauli x) (TauCeti.pauli x)
    rw [blochOp, Matrix.toEuclideanLin_eq_toLin_orthonormal, ← hmul, TauCeti.pauli_mul_self, hx]
    simp

/-- Pauli `Z` observable `σ_z` on `Qubit`. -/
noncomputable def pauliZ : Qubit →ₗ[ℂ] Qubit := blochOp ![0, 0, 1]

/-- Pauli `X` observable `σ_x` on `Qubit`. -/
noncomputable def pauliX : Qubit →ₗ[ℂ] Qubit := blochOp ![1, 0, 0]

/-- Hadamard observable `H = (Z + X) / √2` on `Qubit`. -/
noncomputable def hadamard : Qubit →ₗ[ℂ] Qubit :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZ + pauliX)

/-- Rotated Hadamard observable `H' = (Z - X) / √2 = Z H Z` on `Qubit`. -/
noncomputable def hadamardPrime : Qubit →ₗ[ℂ] Qubit :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZ - pauliX)

/-- Explicit formula `H' = (1/√2)(Z - X)`. -/
theorem hadamardPrime_eq :
    hadamardPrime = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZ - pauliX) := by
  simp [hadamardPrime]

/-- Single-qubit rotation `R = sin(π/8) X + cos(π/8) Z` conjugating `(Z, X)` to `(H, H')`. -/
noncomputable def rotation : Qubit →ₗ[ℂ] Qubit :=
  ((Real.sin (Real.pi / 8) : ℝ) : ℂ) • pauliX +
    ((Real.cos (Real.pi / 8) : ℝ) : ℂ) • pauliZ

/-- Bob's rotated ancilla state `|aux⟩ = R |0⟩`. -/
noncomputable def auxState : Qubit := rotation ket0

/-- Explicit formula `|aux⟩ = R |0⟩`. -/
theorem auxState_eq : auxState = rotation ket0 := by
  simp [auxState]

@[simp] theorem pauliZ_ket0 : pauliZ ket0 = ket0 := by
  simp [pauliZ, blochOp_apply_ket0]

@[simp] theorem pauliZ_ket1 : pauliZ ket1 = -ket1 := by
  simp [pauliZ, blochOp_apply_ket1]

@[simp] theorem pauliX_ket0 : pauliX ket0 = ket1 := by
  simp [pauliX, blochOp_apply_ket0]

@[simp] theorem pauliX_ket1 : pauliX ket1 = ket0 := by
  simp [pauliX, blochOp_apply_ket1]

@[simp] theorem hadamard_ket0 :
    hadamard ket0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 + ket1) := by
  simp [hadamard]

@[simp] theorem hadamard_ket1 :
    hadamard ket1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 - ket1) := by
  simp [hadamard, sub_eq_add_neg, add_comm]

@[simp] theorem hadamardPrime_ket0 :
    hadamardPrime ket0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 - ket1) := by
  simp [hadamardPrime]

@[simp] theorem hadamardPrime_ket1 :
    hadamardPrime ket1 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 + ket1) := by
  simp only [hadamardPrime, LinearMap.smul_apply, LinearMap.sub_apply, pauliZ_ket1, pauliX_ket1]
  module

/-- `pauliZ` is a binary observable. -/
theorem isBinaryObservable_pauliZ : IsBinaryObservable pauliZ :=
  isBinaryObservable_blochOp (by simp [dotProduct, Fin.sum_univ_three])

/-- `pauliX` is a binary observable. -/
theorem isBinaryObservable_pauliX : IsBinaryObservable pauliX :=
  isBinaryObservable_blochOp (by simp [dotProduct, Fin.sum_univ_three])

/-- `Z` and `X` anticommute: `Z X + X Z = 0`. -/
theorem pauliZ_comp_pauliX_add : pauliZ ∘ₗ pauliX + pauliX ∘ₗ pauliZ = 0 := by
  apply qubit_linearMap_ext <;> simp

/-- `Z X = -(X Z)`. -/
theorem pauliZ_comp_pauliX : pauliZ ∘ₗ pauliX = -(pauliX ∘ₗ pauliZ) := by
  apply qubit_linearMap_ext <;> simp

private theorem hadamard_eq_blochOp :
    hadamard = blochOp ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] := by
  apply qubit_linearMap_ext
  · simp [blochOp_apply_ket0, smul_add]
  · simp [hadamard_ket1, blochOp_apply_ket1, sub_eq_add_neg]

private theorem hadamardPrime_eq_blochOp :
    hadamardPrime = blochOp ![-(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] := by
  apply qubit_linearMap_ext
  · simp [blochOp_apply_ket0, sub_eq_add_neg]
  · simp only [hadamardPrime_ket1, blochOp_apply_ket1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, sub_zero]
    module

private theorem rotation_eq_blochOp :
    rotation = blochOp ![Real.sin (Real.pi / 8), 0, Real.cos (Real.pi / 8)] := by
  apply qubit_linearMap_ext
  · simp [rotation, blochOp_apply_ket0, add_comm]
  · simp [rotation, blochOp_apply_ket1]

private theorem inv_sqrt_two_mul_self_real :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two]

/-- `hadamard` is a binary observable. -/
theorem isBinaryObservable_hadamard : IsBinaryObservable hadamard := by
  rw [hadamard_eq_blochOp]
  refine isBinaryObservable_blochOp ?_
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero,
    inv_sqrt_two_mul_self_real]
  norm_num

/-- `hadamardPrime` is a binary observable. -/
theorem isBinaryObservable_hadamardPrime : IsBinaryObservable hadamardPrime := by
  rw [hadamardPrime_eq_blochOp]
  refine isBinaryObservable_blochOp ?_
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul_neg, zero_mul, add_zero,
    inv_sqrt_two_mul_self_real]
  norm_num

/-- `rotation` is a binary observable (in particular, Hermitian and unitary: `R† = R` and `R² = I`).
-/
theorem isBinaryObservable_rotation : IsBinaryObservable rotation := by
  rw [rotation_eq_blochOp]
  refine isBinaryObservable_blochOp ?_
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, zero_mul, add_zero]
  simpa [sq] using Real.sin_sq_add_cos_sq (Real.pi / 8)

/-- `R† = R` for the single-qubit rotation `R`. -/
theorem rotation_adjoint : rotation.adjoint = rotation :=
  isBinaryObservable_rotation.symm.adjoint_eq

/-- `|aux⟩ = R |0⟩` is a unit vector. -/
@[simp] theorem norm_auxState : ‖auxState‖ = 1 := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  rw [auxState, IsBinaryObservable.norm_map rotation ket0, norm_ket0]

private theorem two_mul_sin_cos_pi_div_eight :
    2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
  have h := Real.sin_two_mul (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.sin_pi_div_four] at h
  rw [← h, div_eq_mul_inv]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  linarith [hsq]

private theorem cos_sq_sub_sin_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = (Real.sqrt 2)⁻¹ := by
  have h := Real.cos_two_mul' (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.cos_pi_div_four] at h
  rw [← h, div_eq_mul_inv]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  linarith [hsq]

private theorem coeff_sin_cos_complex :
    ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * ((Real.cos (Real.pi / 8) : ℝ) : ℂ) +
      ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h := two_mul_sin_cos_pi_div_eight
  exact_mod_cast (by linarith :
    Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) +
      Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = (Real.sqrt 2)⁻¹)

private theorem coeff_cos_sq_sub_sin_sq_complex :
    ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * ((Real.cos (Real.pi / 8) : ℝ) : ℂ) -
      ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h := cos_sq_sub_sin_sq_pi_div_eight
  exact_mod_cast (by simpa [sq] using h :
    Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) -
      Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) = (Real.sqrt 2)⁻¹)

private theorem rot_conj_pauliZ_ket0 (s c : ℂ) :
    ((s • pauliX + c • pauliZ) ∘ₗ pauliZ ∘ₗ (s • pauliX + c • pauliZ)) ket0 =
      (c * c - s * s) • ket0 + (s * c + c * s) • ket1 := by
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pauliX_ket0, pauliZ_ket0, map_add, map_smul, map_neg, pauliX_ket1, pauliZ_ket1]
  module

private theorem rot_conj_pauliZ_ket1 (s c : ℂ) :
    ((s • pauliX + c • pauliZ) ∘ₗ pauliZ ∘ₗ (s • pauliX + c • pauliZ)) ket1 =
      (s * c + c * s) • ket0 - (c * c - s * s) • ket1 := by
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pauliX_ket0, pauliZ_ket0, map_add, map_smul, map_neg, pauliX_ket1, pauliZ_ket1]
  module

private theorem rot_conj_pauliX_ket0 (s c : ℂ) :
    ((s • pauliX + c • pauliZ) ∘ₗ pauliX ∘ₗ (s • pauliX + c • pauliZ)) ket0 =
      (s * c + c * s) • ket0 - (c * c - s * s) • ket1 := by
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pauliX_ket0, pauliZ_ket0, map_add, map_smul, pauliX_ket1, pauliZ_ket1]
  module

private theorem rot_conj_pauliX_ket1 (s c : ℂ) :
    ((s • pauliX + c • pauliZ) ∘ₗ pauliX ∘ₗ (s • pauliX + c • pauliZ)) ket1 =
      -(c * c - s * s) • ket0 - (s * c + c * s) • ket1 := by
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pauliX_ket0, pauliZ_ket0, map_add, map_smul, map_neg, pauliX_ket1, pauliZ_ket1]
  module

/-- `R Z R† = H` (`main.tex`, Section 4). -/
theorem rotation_conj_pauliZ :
    rotation ∘ₗ pauliZ ∘ₗ rotation.adjoint = hadamard := by
  rw [rotation_adjoint]
  apply qubit_linearMap_ext
  · rw [rotation, rot_conj_pauliZ_ket0, coeff_cos_sq_sub_sin_sq_complex, coeff_sin_cos_complex,
      hadamard_ket0, smul_add]
  · rw [rotation, rot_conj_pauliZ_ket1, coeff_sin_cos_complex, coeff_cos_sq_sub_sin_sq_complex,
      hadamard_ket1, smul_sub]

/-- `R X R† = H'` (`main.tex`, Section 4). -/
theorem rotation_conj_pauliX :
    rotation ∘ₗ pauliX ∘ₗ rotation.adjoint = hadamardPrime := by
  rw [rotation_adjoint]
  apply qubit_linearMap_ext
  · rw [rotation, rot_conj_pauliX_ket0, coeff_sin_cos_complex, coeff_cos_sq_sub_sin_sq_complex,
      hadamardPrime_ket0, smul_sub]
  · rw [rotation, rot_conj_pauliX_ket1, coeff_cos_sq_sub_sin_sq_complex, coeff_sin_cos_complex,
      hadamardPrime_ket1]
    module

/-- `H + H' = √2 Z`. -/
theorem hadamard_add_hadamardPrime :
    hadamard + hadamardPrime = ((Real.sqrt 2 : ℝ) : ℂ) • pauliZ := by
  have h2 : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    exact_mod_cast (show (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 by
      field_simp; rw [Real.sq_sqrt zero_le_two])
  apply LinearMap.ext
  intro v
  simp only [hadamard, hadamardPrime, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  rw [← h2]
  module

/-- `H - H' = √2 X`. -/
theorem hadamard_sub_hadamardPrime :
    hadamard - hadamardPrime = ((Real.sqrt 2 : ℝ) : ℂ) • pauliX := by
  have h2 : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    exact_mod_cast (show (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 by
      field_simp; rw [Real.sq_sqrt zero_le_two])
  apply LinearMap.ext
  intro v
  simp only [hadamard, hadamardPrime, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  rw [← h2]
  module

/-- `(H + H') / √2 = Z`. -/
theorem pauliZ_eq_hadamard_add :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (hadamard + hadamardPrime) = pauliZ := by
  rw [hadamard_add_hadamardPrime, smul_smul]
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)
  rw [h, one_smul]

/-- `(H - H') / √2 = X`. -/
theorem pauliX_eq_hadamard_sub :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (hadamard - hadamardPrime) = pauliX := by
  rw [hadamard_sub_hadamardPrime, smul_smul]
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)
  rw [h, one_smul]

/-- `H' = Z H Z` (matching `pauliZHZ` in `main.tex`, Section 5). -/
theorem hadamardPrime_eq_pauliZHZ :
    hadamardPrime = pauliZ ∘ₗ hadamard ∘ₗ pauliZ := by
  apply qubit_linearMap_ext <;> simp [smul_add, smul_sub] <;> module

/-! ### Bell states, orthonormal Bell basis, and canonical two-qubit CHSH operator `K` -/

/-- Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellPhiPlus : Qubit ⊗[ℂ] Qubit :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket0 + ket1 ⊗ₜ[ℂ] ket1)

/-- Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩) / √2`. -/
noncomputable def bellPhiMinus : Qubit ⊗[ℂ] Qubit :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket0 - ket1 ⊗ₜ[ℂ] ket1)

/-- Bell state `|Ψ⁺⟩ = (|01⟩ + |10⟩) / √2`. -/
noncomputable def bellPsiPlus : Qubit ⊗[ℂ] Qubit :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket1 + ket1 ⊗ₜ[ℂ] ket0)

/-- Bell state `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2`. -/
noncomputable def bellPsiMinus : Qubit ⊗[ℂ] Qubit :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket1 - ket1 ⊗ₜ[ℂ] ket0)

/-- Indexed family of the four Bell states `0 ↦ |Φ⁺⟩, 1 ↦ |Φ⁻⟩, 2 ↦ |Ψ⁺⟩, 3 ↦ |Ψ⁻⟩`. -/
noncomputable def bellVec : Fin 4 → Qubit ⊗[ℂ] Qubit
  | 0 => bellPhiPlus
  | 1 => bellPhiMinus
  | 2 => bellPsiPlus
  | 3 => bellPsiMinus

private theorem inv_sqrt_two_sq_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← Complex.ofReal_mul, inv_sqrt_two_mul_self_real]
  push_cast
  rfl

/-- The four Bell states form an orthonormal family in `Qubit ⊗[ℂ] Qubit`. -/
theorem orthonormal_bellVec : Orthonormal ℂ bellVec := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [bellVec, bellPhiPlus, bellPhiMinus, bellPsiPlus, bellPsiMinus,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, TensorProduct.inner_tmul,
      inner_ket0_ket0, inner_ket1_ket1, inner_ket0_ket1, inner_ket1_ket0,
      Complex.conj_ofReal] <;>
    split_ifs with h
  · ring_nf; rw [inv_sqrt_two_sq_complex]; norm_num
  · exact absurd trivial h
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · ring_nf; rw [inv_sqrt_two_sq_complex]; norm_num
  · exact absurd trivial h
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · ring_nf; rw [inv_sqrt_two_sq_complex]; norm_num
  · exact absurd trivial h
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · exact absurd h (by decide)
  · ring
  · ring_nf; rw [inv_sqrt_two_sq_complex]; norm_num
  · exact absurd trivial h

/-- The Bell orthonormal basis of `Qubit ⊗[ℂ] Qubit` (`main.tex`, Section 3.1). -/
noncomputable def bellBasis : OrthonormalBasis (Fin 4) ℂ (Qubit ⊗[ℂ] Qubit) :=
  OrthonormalBasis.mkOfOrthogonalEqBot orthonormal_bellVec (by
    have hfin : Module.finrank ℂ (Qubit ⊗[ℂ] Qubit) = Fintype.card (Fin 4) := by
      rw [Module.finrank_tensorProduct, finrank_euclideanSpace_fin, Fintype.card_fin]
    have hli := orthonormal_bellVec.linearIndependent
    have htop := hli.span_eq_top_of_card_eq_finrank hfin.symm
    rw [htop, Submodule.top_orthogonal_eq_bot])

@[simp] theorem bellBasis_zero : bellBasis 0 = bellPhiPlus := by
  simp [bellBasis, bellVec]

@[simp] theorem bellBasis_one : bellBasis 1 = bellPhiMinus := by
  simp [bellBasis, bellVec]

@[simp] theorem bellBasis_two : bellBasis 2 = bellPsiPlus := by
  simp [bellBasis, bellVec]

@[simp] theorem bellBasis_three : bellBasis 3 = bellPsiMinus := by
  simp [bellBasis, bellVec]

/-- Orthonormality inner product table for `bellBasis`. -/
theorem inner_bellBasis (i j : Fin 4) :
    ⟪bellBasis i, bellBasis j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp bellBasis.orthonormal i j

@[simp] theorem norm_bellPhiPlus : ‖bellPhiPlus‖ = 1 :=
  orthonormal_bellVec.1 0

@[simp] theorem norm_bellPhiMinus : ‖bellPhiMinus‖ = 1 :=
  orthonormal_bellVec.1 1

@[simp] theorem norm_bellPsiPlus : ‖bellPsiPlus‖ = 1 :=
  orthonormal_bellVec.1 2

@[simp] theorem norm_bellPsiMinus : ‖bellPsiMinus‖ = 1 :=
  orthonormal_bellVec.1 3

@[simp] theorem inner_bellPhiPlus_self : ⟪bellPhiPlus, bellPhiPlus⟫_ℂ = 1 := by
  rw [← bellBasis_zero, inner_bellBasis]
  simp

@[simp] theorem inner_bellPsiMinus_self : ⟪bellPsiMinus, bellPsiMinus⟫_ℂ = 1 := by
  rw [← bellBasis_three, inner_bellBasis]
  simp

/-- Canonical two-qubit CHSH operator `K = Z ⊗ H + Z ⊗ H' + X ⊗ H - X ⊗ H'`
(`main.tex`, Section 3.2). -/
noncomputable def canonicalK : (Qubit ⊗[ℂ] Qubit) →ₗ[ℂ] (Qubit ⊗[ℂ] Qubit) :=
  chshOp pauliZ pauliX hadamard hadamardPrime

/-- Explicit formula `K = chshOp Z X H H'`. -/
theorem canonicalK_eq :
    canonicalK = chshOp pauliZ pauliX hadamard hadamardPrime := by
  simp [canonicalK]

/-- Algebraic simplification `K = √2 (Z ⊗ Z + X ⊗ X)` (`main.tex`, Section 3.2). -/
theorem canonicalK_eq_sqrt_two_smul :
    canonicalK =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (TensorProduct.map pauliZ pauliZ + TensorProduct.map pauliX pauliX) := by
  apply TensorProduct.ext'
  intro a b
  have hadd := LinearMap.congr_fun hadamard_add_hadamardPrime b
  have hsub := LinearMap.congr_fun hadamard_sub_hadamardPrime b
  simp only [canonicalK, chshOp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul]
  calc
    pauliZ a ⊗ₜ[ℂ] hadamard b + pauliZ a ⊗ₜ[ℂ] hadamardPrime b +
        pauliX a ⊗ₜ[ℂ] hadamard b - pauliX a ⊗ₜ[ℂ] hadamardPrime b
      = pauliZ a ⊗ₜ[ℂ] (hadamard b + hadamardPrime b) +
          pauliX a ⊗ₜ[ℂ] (hadamard b - hadamardPrime b) := by
        rw [TensorProduct.tmul_add, TensorProduct.tmul_sub]
        abel
    _ = pauliZ a ⊗ₜ[ℂ] (((Real.sqrt 2 : ℝ) : ℂ) • pauliZ b) +
          pauliX a ⊗ₜ[ℂ] (((Real.sqrt 2 : ℝ) : ℂ) • pauliX b) := by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply] at hadd hsub
        rw [hadd, hsub]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) •
          (pauliZ a ⊗ₜ[ℂ] pauliZ b + pauliX a ⊗ₜ[ℂ] pauliX b) := by
        rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← smul_add]

@[simp] theorem pauliZ_tensor_pauliZ_bellPhiPlus :
    TensorProduct.map pauliZ pauliZ bellPhiPlus = bellPhiPlus := by
  simp [bellPhiPlus, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

@[simp] theorem pauliZ_tensor_pauliZ_bellPhiMinus :
    TensorProduct.map pauliZ pauliZ bellPhiMinus = bellPhiMinus := by
  simp [bellPhiMinus, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

@[simp] theorem pauliZ_tensor_pauliZ_bellPsiPlus :
    TensorProduct.map pauliZ pauliZ bellPsiPlus = -bellPsiPlus := by
  simp only [bellPsiPlus, map_smul, map_add, TensorProduct.map_tmul,
    pauliZ_ket0, pauliZ_ket1, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  module

@[simp] theorem pauliZ_tensor_pauliZ_bellPsiMinus :
    TensorProduct.map pauliZ pauliZ bellPsiMinus = -bellPsiMinus := by
  simp only [bellPsiMinus, map_smul, map_sub, TensorProduct.map_tmul,
    pauliZ_ket0, pauliZ_ket1, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  module

@[simp] theorem pauliX_tensor_pauliX_bellPhiPlus :
    TensorProduct.map pauliX pauliX bellPhiPlus = bellPhiPlus := by
  simp [bellPhiPlus, add_comm]

@[simp] theorem pauliX_tensor_pauliX_bellPhiMinus :
    TensorProduct.map pauliX pauliX bellPhiMinus = -bellPhiMinus := by
  simp only [bellPhiMinus, map_smul, map_sub, TensorProduct.map_tmul,
    pauliX_ket0, pauliX_ket1]
  module

@[simp] theorem pauliX_tensor_pauliX_bellPsiPlus :
    TensorProduct.map pauliX pauliX bellPsiPlus = bellPsiPlus := by
  simp [bellPsiPlus, add_comm]

@[simp] theorem pauliX_tensor_pauliX_bellPsiMinus :
    TensorProduct.map pauliX pauliX bellPsiMinus = -bellPsiMinus := by
  simp only [bellPsiMinus, map_smul, map_sub, TensorProduct.map_tmul,
    pauliX_ket0, pauliX_ket1]
  module

/-- `K |Φ⁺⟩ = 2√2 |Φ⁺⟩`. -/
@[simp] theorem canonicalK_bellPhiPlus :
    canonicalK bellPhiPlus = ((2 * Real.sqrt 2 : ℝ) : ℂ) • bellPhiPlus := by
  rw [canonicalK_eq_sqrt_two_smul]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, pauliZ_tensor_pauliZ_bellPhiPlus,
    pauliX_tensor_pauliX_bellPhiPlus]
  push_cast
  module

/-- `K |Φ⁻⟩ = 0`. -/
@[simp] theorem canonicalK_bellPhiMinus :
    canonicalK bellPhiMinus = 0 := by
  rw [canonicalK_eq_sqrt_two_smul]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, pauliZ_tensor_pauliZ_bellPhiMinus,
    pauliX_tensor_pauliX_bellPhiMinus, add_neg_cancel, smul_zero]

/-- `K |Ψ⁺⟩ = 0`. -/
@[simp] theorem canonicalK_bellPsiPlus :
    canonicalK bellPsiPlus = 0 := by
  rw [canonicalK_eq_sqrt_two_smul]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, pauliZ_tensor_pauliZ_bellPsiPlus,
    pauliX_tensor_pauliX_bellPsiPlus, neg_add_cancel, smul_zero]

/-- `K |Ψ⁻⟩ = -2√2 |Ψ⁻⟩`. -/
@[simp] theorem canonicalK_bellPsiMinus :
    canonicalK bellPsiMinus = (-(2 * Real.sqrt 2 : ℝ) : ℂ) • bellPsiMinus := by
  rw [canonicalK_eq_sqrt_two_smul]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, pauliZ_tensor_pauliZ_bellPsiMinus,
    pauliX_tensor_pauliX_bellPsiMinus]
  push_cast
  module

/-- Spectral decomposition of the canonical CHSH operator in the Bell basis
(`main.tex`, Section 3.2): `K = 2√2 |Φ⁺⟩⟨Φ⁺| - 2√2 |Ψ⁻⟩⟨Ψ⁻|`. -/
theorem canonicalK_spectral_decomposition :
    canonicalK =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ bellPhiPlus bellPhiPlus).toLinearMap -
        ((2 * Real.sqrt 2 : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ bellPsiMinus bellPsiMinus).toLinearMap := by
  apply bellBasis.toBasis.ext
  intro i
  change canonicalK (bellBasis i) = _
  fin_cases i <;> dsimp only
  · have h30 : ⟪bellPsiMinus, bellPhiPlus⟫_ℂ = 0 := by
      simpa [bellBasis_zero, bellBasis_three] using inner_bellBasis 3 0
    simp [bellBasis_zero, InnerProductSpace.rankOne_apply, h30]
  · have h01 : ⟪bellPhiPlus, bellPhiMinus⟫_ℂ = 0 := by
      simpa [bellBasis_zero, bellBasis_one] using inner_bellBasis 0 1
    have h31 : ⟪bellPsiMinus, bellPhiMinus⟫_ℂ = 0 := by
      simpa [bellBasis_three, bellBasis_one] using inner_bellBasis 3 1
    simp [bellBasis_one, InnerProductSpace.rankOne_apply, h01, h31]
  · have h02 : ⟪bellPhiPlus, bellPsiPlus⟫_ℂ = 0 := by
      simpa [bellBasis_zero, bellBasis_two] using inner_bellBasis 0 2
    have h32 : ⟪bellPsiMinus, bellPsiPlus⟫_ℂ = 0 := by
      simpa [bellBasis_three, bellBasis_two] using inner_bellBasis 3 2
    simp [bellBasis_two, InnerProductSpace.rankOne_apply, h02, h32]
  · have h03 : ⟪bellPhiPlus, bellPsiMinus⟫_ℂ = 0 := by
      simpa [bellBasis_zero, bellBasis_three] using inner_bellBasis 0 3
    simp [bellBasis_three, InnerProductSpace.rankOne_apply, h03]

/-- `|Φ⁺⟩` spans the entire `2√2`-eigenspace of `K` (`main.tex`, Section 3.2). -/
theorem canonicalK_top_eigenspace_eq_span {v : Qubit ⊗[ℂ] Qubit}
    (hv : canonicalK v = ((2 * Real.sqrt 2 : ℝ) : ℂ) • v) :
    v = ⟪bellPhiPlus, v⟫_ℂ • bellPhiPlus := by
  have hdecomp : v = ∑ i : Fin 4, ⟪bellBasis i, v⟫_ℂ • bellBasis i :=
    (bellBasis.sum_repr' v).symm
  have hK : canonicalK v =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) • (⟪bellPhiPlus, v⟫_ℂ • bellPhiPlus) -
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • (⟪bellPsiMinus, v⟫_ℂ • bellPsiMinus) := by
    rw [canonicalK_spectral_decomposition]
    simp [InnerProductSpace.rankOne_apply]
  have hne : ((2 * Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.sqrt 2 : ℝ) ≠ 0)
  have hcoord : ∀ j : Fin 4, j ≠ 0 → ⟪bellBasis j, v⟫_ℂ = 0 := by
    intro j hj
    have hinner := congrArg (fun w ↦ ⟪bellBasis j, w⟫_ℂ) hv
    rw [hK] at hinner
    simp only [inner_sub_right, inner_smul_right] at hinner
    have hj0 : ⟪bellBasis j, bellPhiPlus⟫_ℂ = 0 := by
      rw [← bellBasis_zero, inner_bellBasis]
      simp [hj]
    rw [hj0, mul_zero, mul_zero, zero_sub] at hinner
    by_cases h3 : j = 3
    · subst h3
      have hj3 : ⟪bellBasis 3, bellPsiMinus⟫_ℂ = 1 := by
        rw [← bellBasis_three, inner_bellBasis]
        simp
      rw [hj3, mul_one, ← bellBasis_three] at hinner
      have h2 : ((2 * Real.sqrt 2 : ℝ) : ℂ) * (2 * ⟪bellBasis 3, v⟫_ℂ) = 0 := by
        linear_combination -hinner
      have h0 : 2 * ⟪bellBasis 3, v⟫_ℂ = 0 := (mul_eq_zero.mp h2).resolve_left hne
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
    · have hj3 : ⟪bellBasis j, bellPsiMinus⟫_ℂ = 0 := by
        rw [← bellBasis_three, inner_bellBasis]
        simp [h3]
      rw [hj3, mul_zero, mul_zero, neg_zero] at hinner
      exact (mul_eq_zero.mp hinner.symm).resolve_left hne
  calc
    v = ∑ i : Fin 4, ⟪bellBasis i, v⟫_ℂ • bellBasis i := hdecomp
    _ = ⟪bellBasis 0, v⟫_ℂ • bellBasis 0 + ⟪bellBasis 1, v⟫_ℂ • bellBasis 1 +
          ⟪bellBasis 2, v⟫_ℂ • bellBasis 2 + ⟪bellBasis 3, v⟫_ℂ • bellBasis 3 := by
        rw [Fin.sum_univ_four]
    _ = ⟪bellPhiPlus, v⟫_ℂ • bellPhiPlus := by
        rw [hcoord 1 (by decide), hcoord 2 (by decide), hcoord 3 (by decide)]
        simp [bellBasis_zero]

/-- The canonical two-qubit CHSH strategy `(|Φ⁺⟩, Z, X, H, H')` (`main.tex`, Section 3.2). -/
noncomputable def canonicalCHSHStrategy : CHSHStrategy Qubit Qubit where
  psi := bellPhiPlus
  psi_norm := norm_bellPhiPlus
  A0 := pauliZ
  A1 := pauliX
  B0 := hadamard
  B1 := hadamardPrime
  A0_bin := isBinaryObservable_pauliZ
  A1_bin := isBinaryObservable_pauliX
  B0_bin := isBinaryObservable_hadamard
  B1_bin := isBinaryObservable_hadamardPrime

@[simp] theorem canonicalCHSHStrategy_psi : canonicalCHSHStrategy.psi = bellPhiPlus := by
  simp [canonicalCHSHStrategy]

@[simp] theorem canonicalCHSHStrategy_A0 : canonicalCHSHStrategy.A0 = pauliZ := by
  simp [canonicalCHSHStrategy]

@[simp] theorem canonicalCHSHStrategy_A1 : canonicalCHSHStrategy.A1 = pauliX := by
  simp [canonicalCHSHStrategy]

@[simp] theorem canonicalCHSHStrategy_B0 : canonicalCHSHStrategy.B0 = hadamard := by
  simp [canonicalCHSHStrategy]

@[simp] theorem canonicalCHSHStrategy_B1 : canonicalCHSHStrategy.B1 = hadamardPrime := by
  simp [canonicalCHSHStrategy]

/-- Explicit expansion of `bellPhiPlus` and `bellPsiMinus`. -/
theorem bellPhiPlus_eq :
    bellPhiPlus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket0 + ket1 ⊗ₜ[ℂ] ket1) := by
  simp [bellPhiPlus]

theorem bellPsiMinus_eq :
    bellPsiMinus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket1 - ket1 ⊗ₜ[ℂ] ket0) := by
  simp [bellPsiMinus]

/-- The canonical two-qubit CHSH strategy achieves Tsirelson's bound `2√2`. -/
theorem chshBias_canonicalCHSHStrategy :
    chshBias canonicalCHSHStrategy = 2 * Real.sqrt 2 := by
  change Complex.re ⟪bellPhiPlus, canonicalK bellPhiPlus⟫_ℂ = 2 * Real.sqrt 2
  rw [canonicalK_bellPhiPlus, inner_smul_right, inner_bellPhiPlus_self, mul_one]
  simp

end Papers.arxiv_2604_03884
