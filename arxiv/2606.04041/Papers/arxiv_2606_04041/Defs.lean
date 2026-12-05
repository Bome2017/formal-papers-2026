module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Core Definitions for $A$-Generalized Hessian Pre-Lie Algebras and Yang--Baxter Equations

This file collects the core algebraic definitions and tensor/duality APIs used throughout the
formalization of Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`).

We build directly on the canonical carriers `LinearMap.IsLeftSymmetric`, `LinearMap.leftMul`,
`LinearMap.rightMul`, `LinearMap.commBracket`, `LinearMap.IsSymplecticLieAlgebra`, and
`LinearMap.IsChuProduct` from `PaperLib`, together with Mathlib's `LinearMap.BilinForm`,
`Module.Dual`, and `TensorProduct`.
-/

public section

namespace Papers.arxiv_2606_04041

open TensorProduct LinearMap

/-! ### 1. Tensor Pairings, Contractions, and Linear Map Identification -/

section TensorDuality

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- Canonical pairing of two dual functionals `a, b : Module.Dual F A` against `A ⊗[F] A`,
sending `x ⊗ₜ y ↦ a x * b y`. -/
noncomputable def pair2 (a b : Module.Dual F A) : (A ⊗[F] A) →ₗ[F] F :=
  TensorProduct.lift (a.smulRight b)

/-- Definitional unfolding of `pair2`. -/
theorem pair2_def (a b : Module.Dual F A) :
    pair2 a b = TensorProduct.lift (a.smulRight b) := by rfl

@[simp]
theorem pair2_tmul (a b : Module.Dual F A) (x y : A) :
    pair2 a b (x ⊗ₜ[F] y) = a x * b y := by
  simp [pair2_def, smul_eq_mul]

@[simp]
theorem pair2_zero_left (b : Module.Dual F A) : pair2 (0 : Module.Dual F A) b = 0 := by
  apply TensorProduct.ext'; intro x y; simp

@[simp]
theorem pair2_zero_right (a : Module.Dual F A) : pair2 a (0 : Module.Dual F A) = 0 := by
  apply TensorProduct.ext'; intro x y; simp

theorem pair2_add_left (a₁ a₂ b : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 (a₁ + a₂) b r = pair2 a₁ b r + pair2 a₂ b r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [add_mul]
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]; ring

theorem pair2_add_right (a b₁ b₂ : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 a (b₁ + b₂) r = pair2 a b₁ r + pair2 a b₂ r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_add]
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]; ring

theorem pair2_smul_left (c : F) (a b : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 (c • a) b r = c * pair2 a b r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂, mul_add]

theorem pair2_smul_right (c : F) (a b : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 a (c • b) r = c * pair2 a b r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp; ring
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂, mul_add]

@[simp]
theorem pair2_comm (a b : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 a b (TensorProduct.comm F A A r) = pair2 b a r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]

/-- Canonical pairing of three dual functionals `a, b, c : Module.Dual F A` against
`(A ⊗[F] A) ⊗[F] A`, sending `(x ⊗ₜ y) ⊗ₜ z ↦ a x * b y * c z`. -/
noncomputable def pair3 (a b c : Module.Dual F A) : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] F :=
  TensorProduct.lift ((pair2 a b).smulRight c)

/-- Definitional unfolding of `pair3`. -/
theorem pair3_def (a b c : Module.Dual F A) :
    pair3 a b c = TensorProduct.lift ((pair2 a b).smulRight c) := by rfl

theorem pair3_tmul (a b c : Module.Dual F A) (x y z : A) :
    pair3 a b c ((x ⊗ₜ[F] y) ⊗ₜ[F] z) = a x * b y * c z := by
  simp [pair3_def, smul_eq_mul]

@[simp]
theorem pair3_tmul_left (a b c : Module.Dual F A) (r : A ⊗[F] A) (z : A) :
    pair3 a b c (r ⊗ₜ[F] z) = pair2 a b r * c z := by
  simp [pair3_def, smul_eq_mul]

/-- Contraction of the first and third tensor factors of `(A ⊗[F] A) ⊗[F] A` by `ξ, η ∈ A*`,
sending `(x ⊗ₜ y) ⊗ₜ z ↦ (ξ x * η z) • y`. -/
noncomputable def contract13 (ξ η : Module.Dual F A) : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] A :=
  let c1 : (A ⊗[F] A) →ₗ[F] A :=
    TensorProduct.lift (LinearMap.mk₂ F (fun x y => ξ x • y)
      (fun x₁ x₂ y => by simp [add_smul])
      (fun c x y => by simp [mul_smul])
      (fun x y₁ y₂ => by simp [smul_add])
      (fun c x y => by rw [smul_comm]))
  TensorProduct.lift (LinearMap.mk₂ F (fun t z => η z • c1 t)
    (fun t₁ t₂ z => by simp [smul_add])
    (fun c t z => by rw [map_smul, smul_comm])
    (fun t z₁ z₂ => by simp [add_smul])
    (fun c t z => by simp [mul_smul]))

@[simp]
theorem contract13_tmul (ξ η : Module.Dual F A) (x y z : A) :
    contract13 ξ η ((x ⊗ₜ[F] y) ⊗ₜ[F] z) = (ξ x * η z) • y := by
  change η z • (ξ x • y) = (ξ x * η z) • y
  rw [smul_smul, mul_comm]

@[simp]
theorem apply_contract13 (ξ ζ η : Module.Dual F A) (t : (A ⊗[F] A) ⊗[F] A) :
    ζ (contract13 ξ η t) = pair3 ξ ζ η t := by
  induction t using TensorProduct.inductionOn with
  | tmul r z =>
    induction r using TensorProduct.inductionOn with
    | tmul x y => simp; ring
    | add r₁ r₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

/-- The map `r_+ : A* →ₗ[F] A` associated to `r = ∑ xᵢ ⊗ yᵢ ∈ A ⊗ A`, given by
`r_+(ξ) = ∑ ⟨ξ, xᵢ⟩ yᵢ`. -/
noncomputable def rPlus : (A ⊗[F] A) →ₗ[F] (Module.Dual F A →ₗ[F] A) :=
  TensorProduct.lift (LinearMap.mk₂ F
    (fun x y => (Module.Dual.eval F A x).smulRight y)
    (fun x₁ x₂ y => by ext ξ; simp [add_smul])
    (fun c x y => by ext ξ; simp [mul_smul])
    (fun x y₁ y₂ => by ext ξ; simp [smul_add])
    (fun c x y => by ext ξ; simp only [LinearMap.smulRight_apply, Module.Dual.eval_apply,
      LinearMap.smul_apply]; rw [smul_comm]))

@[simp]
theorem rPlus_tmul_apply (x y : A) (ξ : Module.Dual F A) :
    rPlus (x ⊗ₜ[F] y) ξ = ξ x • y := by rfl

/-- The map `r_- : A* →ₗ[F] A` (also denoted `r^♯` in Section 3) associated to
`r = ∑ xᵢ ⊗ yᵢ ∈ A ⊗ A`, given by `r_-(ξ) = ∑ ⟨ξ, yᵢ⟩ xᵢ`. -/
noncomputable def rMinus : (A ⊗[F] A) →ₗ[F] (Module.Dual F A →ₗ[F] A) :=
  rPlus.comp (TensorProduct.comm F A A).toLinearMap

/-- Definitional unfolding of `rMinus`. -/
theorem rMinus_def : rMinus (F := F) (A := A) = rPlus.comp (TensorProduct.comm F A A).toLinearMap :=
  by rfl

@[simp]
theorem rMinus_tmul_apply (x y : A) (ξ : Module.Dual F A) :
    rMinus (x ⊗ₜ[F] y) ξ = ξ y • x := by rfl

@[simp]
theorem rPlus_comm (r : A ⊗[F] A) : rPlus (TensorProduct.comm F A A r) = rMinus r := by rfl

@[simp]
theorem rMinus_comm (r : A ⊗[F] A) : rMinus (TensorProduct.comm F A A r) = rPlus r := by
  simp [rMinus_def]

/-- The skew difference map `I = r_+ - r_- : A* →ₗ[F] A`. -/
noncomputable def rDiff (r : A ⊗[F] A) : Module.Dual F A →ₗ[F] A :=
  rPlus r - rMinus r

/-- Definitional unfolding of `rDiff`. -/
theorem rDiff_def (r : A ⊗[F] A) : rDiff r = rPlus r - rMinus r := by rfl

@[simp]
theorem rDiff_apply (r : A ⊗[F] A) (ξ : Module.Dual F A) :
    rDiff r ξ = rPlus r ξ - rMinus r ξ := by rfl

theorem pair2_eq_apply_rMinus (a b : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 a b r = a (rMinus r b) := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]

theorem pair2_eq_apply_rPlus (a b : Module.Dual F A) (r : A ⊗[F] A) :
    pair2 a b r = b (rPlus r a) := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]

theorem apply_rDiff_eq_pair2 (a b : Module.Dual F A) (r : A ⊗[F] A) :
    a (rDiff r b) = pair2 b a (r - TensorProduct.comm F A A r) := by
  rw [rDiff_apply, map_sub, map_sub, pair2_comm, pair2_eq_apply_rPlus, pair2_eq_apply_rMinus]

/-- A 2-tensor `r ∈ A ⊗[F] A` is *symmetric* if `σ(r) = r`. -/
def IsSymmetricTensor (r : A ⊗[F] A) : Prop :=
  TensorProduct.comm F A A r = r

/-- Definitional unfolding of `IsSymmetricTensor`. -/
theorem isSymmetricTensor_def (r : A ⊗[F] A) :
    IsSymmetricTensor r = (TensorProduct.comm F A A r = r) := by rfl

@[simp]
theorem isSymmetricTensor_iff (r : A ⊗[F] A) :
    IsSymmetricTensor r ↔ TensorProduct.comm F A A r = r := by exact Iff.rfl

theorem IsSymmetricTensor.rPlus_eq_rMinus {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    rPlus r = rMinus r := by
  rw [← rPlus_comm, (isSymmetricTensor_iff r).mp hr]

theorem IsSymmetricTensor.apply_rMinus_symm {r : A ⊗[F] A} (hr : IsSymmetricTensor r)
    (ξ η : Module.Dual F A) : ξ (rMinus r η) = η (rMinus r ξ) := by
  rw [← pair2_eq_apply_rMinus, ← pair2_eq_apply_rMinus, ← pair2_comm,
    (isSymmetricTensor_iff r).mp hr]

/-- The tensor `r = ∑ᵢ T(eⁱ) ⊗ eᵢ ∈ A ⊗[F] A` associated to a linear map `T : A* →ₗ[F] A`
relative to a finite basis `b`. -/
noncomputable def tensorOfLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F A) (T : Module.Dual F A →ₗ[F] A) : A ⊗[F] A :=
  ∑ i : ι, T (b.dualBasis i) ⊗ₜ[F] b i

@[simp]
theorem rMinus_tensorOfLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F A) (T : Module.Dual F A →ₗ[F] A) :
    rMinus (tensorOfLinearMap b T) = T := by
  ext ξ
  simp only [tensorOfLinearMap, map_sum, LinearMap.sum_apply, rMinus_tmul_apply]
  have hξ : ξ = ∑ i : ι, ξ (b i) • b.dualBasis i := by
    ext x
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Module.Basis.dualBasis_apply]
  conv_rhs => rw [hξ]
  simp only [map_sum, map_smul]

@[simp]
theorem tensorOfLinearMap_rMinus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F A) (r : A ⊗[F] A) :
    tensorOfLinearMap b (rMinus r) = r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [tensorOfLinearMap, rMinus_tmul_apply, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    congr 1
    simp
  | add r₁ r₂ h₁ h₂ =>
    simp only [tensorOfLinearMap, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
      Finset.sum_add_distrib] at h₁ h₂ ⊢
    rw [h₁, h₂]

theorem tensorOfLinearMap_eq_of_basis {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (b₁ : Module.Basis ι₁ F A) (b₂ : Module.Basis ι₂ F A)
    (T : Module.Dual F A →ₗ[F] A) :
    tensorOfLinearMap b₁ T = tensorOfLinearMap b₂ T := by
  have h := tensorOfLinearMap_rMinus b₂ (tensorOfLinearMap b₁ T)
  rw [rMinus_tensorOfLinearMap] at h
  exact h.symm

end TensorDuality

section FieldTensorDuality

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

/-- Nondegeneracy of the canonical pairing `pair2` on a finite-dimensional vector space. -/
theorem tensor2_eq_zero_of_pair2_eq_zero {r : A ⊗[F] A}
    (h : ∀ a b : Module.Dual F A, pair2 a b r = 0) : r = 0 := by
  let b := Module.finBasis F A
  rw [← tensorOfLinearMap_rMinus b r]
  have hr : rMinus r = 0 := by
    ext ξ
    have h0 : ∀ a : Module.Dual F A, a (rMinus r ξ) = 0 := fun a => by
      rw [← pair2_eq_apply_rMinus]; exact h a ξ
    rw [← b.sum_repr (rMinus r ξ)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := h0 (b.dualBasis i)
    simp only [Module.Basis.dualBasis_apply] at hi
    simp [hi]
  simp [tensorOfLinearMap, hr]

/-- Nondegeneracy of the canonical pairing `pair3` on a finite-dimensional vector space. -/
theorem tensor3_eq_zero_of_pair3_eq_zero {t : (A ⊗[F] A) ⊗[F] A}
    (h : ∀ a b c : Module.Dual F A, pair3 a b c t = 0) : t = 0 := by
  let b := Module.finBasis F A
  let b₂ := b.tensorProduct b
  let b₃ := b₂.tensorProduct b
  rw [← b₃.sum_repr t]
  refine Finset.sum_eq_zero fun ijk _ => ?_
  rcases ijk with ⟨⟨i, j⟩, k⟩
  have hijk := h (b.dualBasis i) (b.dualBasis j) (b.dualBasis k)
  conv_lhs at hijk => rw [← b₃.sum_repr t]
  simp only [map_sum, map_smul, smul_eq_mul] at hijk
  have hterm : ∀ x : (Fin (Module.finrank F A) × Fin (Module.finrank F A)) ×
      Fin (Module.finrank F A),
      (b₃.repr t) x * pair3 (b.dualBasis i) (b.dualBasis j) (b.dualBasis k) (b₃ x) =
      if x = ((i, j), k) then (b₃.repr t) ((i, j), k) else 0 := by
    rintro ⟨⟨i', j'⟩, k'⟩
    simp only [b₃, b₂, Module.Basis.tensorProduct_apply, pair3_tmul,
      Module.Basis.dualBasis_apply_self]
    by_cases h1 : i = i'
    · subst h1
      by_cases h2 : j = j'
      · subst h2
        by_cases h3 : k = k'
        · subst h3; simp
        · simp [Ne.symm h3]
      · simp [Ne.symm h2]
    · simp [Ne.symm h1]
  simp_rw [hterm] at hijk
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hijk
  simp [hijk]

/-- Nondegeneracy of the contraction `contract13` on a finite-dimensional vector space. -/
theorem tensor3_eq_zero_of_contract13_eq_zero {t : (A ⊗[F] A) ⊗[F] A}
    (h : ∀ ξ η : Module.Dual F A, contract13 ξ η t = 0) : t = 0 := by
  refine tensor3_eq_zero_of_pair3_eq_zero fun a b c => ?_
  rw [← apply_contract13, h a c, map_zero]

/-- Symmetry of a 2-tensor `r` is equivalent to `r_+ = r_-` (Section 2, lines 400-410). -/
theorem isSymmetricTensor_iff_rPlus_eq_rMinus (r : A ⊗[F] A) :
    IsSymmetricTensor r ↔ rPlus r = rMinus r := by
  refine ⟨IsSymmetricTensor.rPlus_eq_rMinus, fun h => ?_⟩
  rw [isSymmetricTensor_iff, ← sub_eq_zero]
  refine tensor2_eq_zero_of_pair2_eq_zero fun a b => ?_
  rw [map_sub, pair2_comm, pair2_eq_apply_rPlus, pair2_eq_apply_rMinus, h, sub_self]

/-- Symmetry of `tensorOfLinearMap b T` is equivalent to symmetry of `T` with respect to
the canonical pairing (Theorem 3.6, line 780). -/
theorem isSymmetricTensor_tensorOfLinearMap_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F A) (T : Module.Dual F A →ₗ[F] A) :
    IsSymmetricTensor (tensorOfLinearMap b T) ↔
      ∀ ξ η : Module.Dual F A, ξ (T η) = η (T ξ) := by
  refine ⟨fun h ξ η => ?_, fun h => ?_⟩
  · have := h.apply_rMinus_symm ξ η
    simpa [rMinus_tensorOfLinearMap] using this
  · rw [isSymmetricTensor_iff, ← sub_eq_zero]
    refine tensor2_eq_zero_of_pair2_eq_zero fun a b' => ?_
    rw [map_sub, pair2_comm, pair2_eq_apply_rMinus, pair2_eq_apply_rMinus,
      rMinus_tensorOfLinearMap, h b' a, sub_self]

end FieldTensorDuality

/-! ### 2. `ω`-Pre-Lie Algebras, Annihilators, and Generalized Yang--Baxter Equations -/

section Section2Defs

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- Definition 2.2 (`\cite{ChenWu2023}`): `(A, mul, ω)` is an *`ω`-pre-Lie algebra* if
`(x·y)·z - x·(y·z) - (y·x)·z + y·(x·z) = ω(x, y) • z` for all `x, y, z ∈ A`. -/
def IsOmegaPreLie (mul : A →ₗ[F] A →ₗ[F] A) (ω : LinearMap.BilinForm F A) : Prop :=
  ∀ x y z : A,
    mul (mul x y) z - mul x (mul y z) - mul (mul y x) z + mul y (mul x z) = ω x y • z

/-- Definitional unfolding of `IsOmegaPreLie`. -/
theorem isOmegaPreLie_def (mul : A →ₗ[F] A →ₗ[F] A) (ω : LinearMap.BilinForm F A) :
    IsOmegaPreLie mul ω =
      ∀ x y z : A,
        mul (mul x y) z - mul x (mul y z) - mul (mul y x) z + mul y (mul x z) = ω x y • z := by
  rfl

@[simp]
theorem isOmegaPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {ω : LinearMap.BilinForm F A} :
    IsOmegaPreLie mul ω ↔
      ∀ x y z : A,
        mul (mul x y) z - mul x (mul y z) - mul (mul y x) z + mul y (mul x z) = ω x y • z := by
  exact Iff.rfl

/-- Remark 2.3 (`\cite{Nurowski2007}`): `(A, bracket, ω)` is an *`ω`-Lie algebra* if
`bracket` is alternating and `[[x, y], z] + [[y, z], x] + [[z, x], y] = ω(x, y) z + ω(y, z) x +
ω(z, x) y` for all `x, y, z ∈ A`. -/
def IsOmegaLie (bracket : A →ₗ[F] A →ₗ[F] A) (ω : LinearMap.BilinForm F A) : Prop :=
  (∀ x : A, bracket x x = 0) ∧
    ∀ x y z : A,
      bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y =
        ω x y • z + ω y z • x + ω z x • y

/-- Definitional unfolding of `IsOmegaLie`. -/
theorem isOmegaLie_iff {bracket : A →ₗ[F] A →ₗ[F] A} {ω : LinearMap.BilinForm F A} :
    IsOmegaLie bracket ω ↔
      (∀ x : A, bracket x x = 0) ∧
        ∀ x y z : A,
          bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y =
            ω x y • z + ω y z • x + ω z x • y := by
  exact Iff.rfl

/-- The bilinear form `(x, y) ↦ θ(x · y) - θ(y · x)` induced by `θ ∈ A*`. -/
def multOmegaForm (mul : A →ₗ[F] A →ₗ[F] A) (θ : Module.Dual F A) : LinearMap.BilinForm F A :=
  (commBracket mul).compr₂ θ

@[simp]
theorem multOmegaForm_apply (mul : A →ₗ[F] A →ₗ[F] A) (θ : Module.Dual F A) (x y : A) :
    multOmegaForm mul θ x y = θ (mul x y) - θ (mul y x) := by
  simp [multOmegaForm, commBracket_apply]

/-- Definition 2.4: `(A, mul, θ)` is a *multiplicative `ω`-pre-Lie algebra* if it is an
`ω`-pre-Lie algebra for `ω(x, y) = θ(x · y) - θ(y · x)`. -/
def IsMultiplicativeOmegaPreLie (mul : A →ₗ[F] A →ₗ[F] A) (θ : Module.Dual F A) : Prop :=
  IsOmegaPreLie mul (multOmegaForm mul θ)

/-- Definitional unfolding of `IsMultiplicativeOmegaPreLie`. -/
theorem isMultiplicativeOmegaPreLie_def (mul : A →ₗ[F] A →ₗ[F] A) (θ : Module.Dual F A) :
    IsMultiplicativeOmegaPreLie mul θ = IsOmegaPreLie mul (multOmegaForm mul θ) := by rfl

@[simp]
theorem isMultiplicativeOmegaPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {θ : Module.Dual F A} :
    IsMultiplicativeOmegaPreLie mul θ ↔
      ∀ x y z : A,
        mul (mul x y) z - mul x (mul y z) - mul (mul y x) z + mul y (mul x z) =
          (θ (mul x y) - θ (mul y x)) • z := by
  simp only [isMultiplicativeOmegaPreLie_def, isOmegaPreLie_iff, multOmegaForm_apply]

/-- Remark 2.5 (`\cite{Zusmanovich2010}`): multiplicative `ω`-Lie algebra with `ω(x, y) =
θ([x, y])`. -/
def IsMultiplicativeOmegaLie (bracket : A →ₗ[F] A →ₗ[F] A) (θ : Module.Dual F A) : Prop :=
  IsOmegaLie bracket (bracket.compr₂ θ)

theorem isMultiplicativeOmegaLie_iff {bracket : A →ₗ[F] A →ₗ[F] A} {θ : Module.Dual F A} :
    IsMultiplicativeOmegaLie bracket θ ↔ IsOmegaLie bracket (bracket.compr₂ θ) := by
  exact Iff.rfl

/-- Definition 2.14: the *right annihilator* `Ann_R(A) = {a ∈ A | ∀ x ∈ A, x · a = 0}`. -/
def rightAnnihilator (mul : A →ₗ[F] A →ₗ[F] A) : Submodule F A where
  carrier := {a : A | ∀ x : A, mul x a = 0}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' x := by simp
  smul_mem' c a ha x := by simp [ha x]

@[simp]
theorem mem_rightAnnihilator {mul : A →ₗ[F] A →ₗ[F] A} {a : A} :
    a ∈ rightAnnihilator mul ↔ ∀ x : A, mul x a = 0 := by exact Iff.rfl

/-- Definition 2.14: the *annihilator* `Ann(A) = {a ∈ A | ∀ x ∈ A, a · x = 0 ∧ x · a = 0}`. -/
def annihilator (mul : A →ₗ[F] A →ₗ[F] A) : Submodule F A where
  carrier := {a : A | ∀ x : A, mul a x = 0 ∧ mul x a = 0}
  add_mem' ha hb x := ⟨by simp [(ha x).1, (hb x).1], by simp [(ha x).2, (hb x).2]⟩
  zero_mem' x := ⟨by simp, by simp⟩
  smul_mem' c a ha x := ⟨by simp [(ha x).1], by simp [(ha x).2]⟩

@[simp]
theorem mem_annihilator {mul : A →ₗ[F] A →ₗ[F] A} {a : A} :
    a ∈ annihilator mul ↔ ∀ x : A, mul a x = 0 ∧ mul x a = 0 := by exact Iff.rfl

theorem annihilator_le_rightAnnihilator (mul : A →ₗ[F] A →ₗ[F] A) :
    annihilator mul ≤ rightAnnihilator mul :=
  fun _ ha x => (ha x).2

/-- The center `C(g) = {a ∈ g | ∀ x ∈ g, [a, x] = 0}` of a Lie bracket `bracket`. -/
def lieCenter (bracket : A →ₗ[F] A →ₗ[F] A) : Submodule F A where
  carrier := {a : A | ∀ x : A, bracket a x = 0}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' x := by simp
  smul_mem' c a ha x := by simp [ha x]

@[simp]
theorem mem_lieCenter {bracket : A →ₗ[F] A →ₗ[F] A} {a : A} :
    a ∈ lieCenter bracket ↔ ∀ x : A, bracket a x = 0 := by exact Iff.rfl

theorem annihilator_le_lieCenter (mul : A →ₗ[F] A →ₗ[F] A) :
    annihilator mul ≤ lieCenter (commBracket mul) := by
  intro a ha x
  rw [commBracket_apply, (ha x).1, (ha x).2, sub_self]

/-- The operator `α_r : A →ₗ[F] A ⊗[F] A` defined in Theorem 2.8 by
`α_r(x) = (L_x ⊗ id + id ⊗ ad_x)(r)`. -/
noncomputable def alphaMap (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) : A →ₗ[F] A ⊗[F] A where
  toFun x :=
    TensorProduct.map (leftMul mul x) (LinearMap.id (R := F) (M := A)) r +
      TensorProduct.map (LinearMap.id (R := F) (M := A)) (commBracket mul x) r
  map_add' x y := by
    have h1 : leftMul mul (x + y) = leftMul mul x + leftMul mul y := leftMul_add mul x y
    have h2 : commBracket mul (x + y) = commBracket mul x + commBracket mul y := by
      ext z; simp [commBracket_apply]
    rw [h1, h2, TensorProduct.map_add_left, TensorProduct.map_add_right]
    simp only [LinearMap.add_apply]; abel
  map_smul' c x := by
    have h1 : leftMul mul (c • x) = c • leftMul mul x := leftMul_smul mul c x
    have h2 : commBracket mul (c • x) = c • commBracket mul x := by
      ext z; simp [commBracket_apply]
    rw [h1, h2, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    simp only [LinearMap.smul_apply, RingHom.id_apply, smul_add]

@[simp]
theorem alphaMap_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x y z : A) :
    alphaMap mul (x ⊗ₜ[F] y) z = (mul z x) ⊗ₜ[F] y + x ⊗ₜ[F] (commBracket mul z y) := by rfl

theorem alphaMap_add_r (mul : A →ₗ[F] A →ₗ[F] A) (r₁ r₂ : A ⊗[F] A) (x : A) :
    alphaMap mul (r₁ + r₂) x = alphaMap mul r₁ x + alphaMap mul r₂ x := by
  simp only [alphaMap, LinearMap.coe_mk, AddHom.coe_mk, map_add]; abel

theorem alphaMap_sub_r (mul : A →ₗ[F] A →ₗ[F] A) (r₁ r₂ : A ⊗[F] A) (x : A) :
    alphaMap mul (r₁ - r₂) x = alphaMap mul r₁ x - alphaMap mul r₂ x := by
  simp only [alphaMap, LinearMap.coe_mk, AddHom.coe_mk, map_sub]; abel

/-- The dual product `a ∘ b` on `A*` from Theorem 2.8: `⟨a ∘ b, x⟩ = ⟨a ⊗ b, α_r(x)⟩`. -/
noncomputable def dualMul (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    Module.Dual F A →ₗ[F] Module.Dual F A →ₗ[F] Module.Dual F A where
  toFun a :=
    { toFun := fun b => (pair2 a b).comp (alphaMap mul r)
      map_add' := fun b₁ b₂ => by
        ext x; exact pair2_add_right a b₁ b₂ (alphaMap mul r x)
      map_smul' := fun c b => by
        ext x; exact pair2_smul_right c a b (alphaMap mul r x) }
  map_add' a₁ a₂ := by
    ext b x; exact pair2_add_left a₁ a₂ b (alphaMap mul r x)
  map_smul' c a := by
    ext b x; exact pair2_smul_left c a b (alphaMap mul r x)

@[simp]
theorem dualMul_apply (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A)
    (a b : Module.Dual F A) (x : A) :
    dualMul mul r a b x = pair2 a b (alphaMap mul r x) := by rfl

/-- The linear functional `θ^* : A* →ₗ[F] F` given by `θ^*(a) = ⟨a, u⟩` (Theorem 2.18). -/
def thetaStar (u : A) : Module.Dual F (Module.Dual F A) where
  toFun a := a u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem thetaStar_apply (u : A) (a : Module.Dual F A) : thetaStar u a = a u := by rfl

/-- The `u`-deformed dual product on `A*` from Theorem 2.18 (`\label{2.12}`):
`⟨a ∘_u b, x⟩ = ⟨a ⊗ b, α_r(x)⟩ + ⟨a, u⟩ ⟨b, x⟩`. -/
noncomputable def dualMulGen (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) :
    Module.Dual F A →ₗ[F] Module.Dual F A →ₗ[F] Module.Dual F A where
  toFun a :=
    { toFun := fun b => dualMul mul r a b + a u • b
      map_add' := fun b₁ b₂ => by ext x; simp; ring
      map_smul' := fun c b => by ext x; simp; ring }
  map_add' a₁ a₂ := by ext b x; simp; ring
  map_smul' c a := by ext b x; simp; ring

@[simp]
theorem dualMulGen_apply (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A)
    (a b : Module.Dual F A) (x : A) :
    dualMulGen mul u r a b x = pair2 a b (alphaMap mul r x) + a u * b x := by rfl

@[simp]
theorem dualMulGen_zero (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    dualMulGen mul 0 r = dualMul mul r := by
  ext a b x; simp

/-- The operator `P(x) = L_x ⊗ id + id ⊗ L_x` on `A ⊗[F] A` (Theorem 2.8). -/
noncomputable def P_op (mul : A →ₗ[F] A →ₗ[F] A) (x : A) : Module.End F (A ⊗[F] A) :=
  TensorProduct.map (leftMul mul x) (LinearMap.id (R := F) (M := A)) +
    TensorProduct.map (LinearMap.id (R := F) (M := A)) (leftMul mul x)

@[simp]
theorem P_op_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x a b : A) :
    P_op mul x (a ⊗ₜ[F] b) = (mul x a) ⊗ₜ[F] b + a ⊗ₜ[F] (mul x b) := by rfl

/-- The operator `Q(x) = L_x ⊗ id ⊗ id + id ⊗ L_x ⊗ id + id ⊗ id ⊗ ad_x` on
`(A ⊗[F] A) ⊗[F] A` (Theorem 2.8). -/
noncomputable def Q_op (mul : A →ₗ[F] A →ₗ[F] A) (x : A) :
    Module.End F ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.map (P_op mul x) (LinearMap.id (R := F) (M := A)) +
    TensorProduct.map (LinearMap.id (R := F) (M := A ⊗[F] A)) (commBracket mul x)

@[simp]
theorem Q_op_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x a b c : A) :
    Q_op mul x ((a ⊗ₜ[F] b) ⊗ₜ[F] c) =
      ((mul x a) ⊗ₜ[F] b) ⊗ₜ[F] c + (a ⊗ₜ[F] (mul x b)) ⊗ₜ[F] c +
        (a ⊗ₜ[F] b) ⊗ₜ[F] (commBracket mul x c) := by
  change (P_op mul x (a ⊗ₜ[F] b)) ⊗ₜ[F] c + (a ⊗ₜ[F] b) ⊗ₜ[F] (commBracket mul x c) = _
  simp [P_op_tmul, TensorProduct.add_tmul]

/-- Bilinear form of the pre-Lie classical Yang--Baxter bracket `[[r₁, r₂]]` (Definition 2.6). -/
noncomputable def preLieCYBEBilin (mul : A →ₗ[F] A →ₗ[F] A) :
    (A ⊗[F] A) →ₗ[F] (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.lift <| LinearMap.mk₂ F
    (fun x₁ y₁ =>
      TensorProduct.lift <| LinearMap.mk₂ F
        (fun x₂ y₂ =>
          (mul x₁ x₂ ⊗ₜ[F] y₂) ⊗ₜ[F] y₁ - (y₂ ⊗ₜ[F] mul x₁ x₂) ⊗ₜ[F] y₁ +
            (x₂ ⊗ₜ[F] commBracket mul x₁ y₂) ⊗ₜ[F] y₁ -
            (commBracket mul x₁ y₂ ⊗ₜ[F] x₂) ⊗ₜ[F] y₁ -
            (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂)
        (fun u v y₂ => by
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
        (fun c u y₂ => by
          simp only [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_add, smul_sub])
        (fun x₂ u v => by
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
        (fun c x₂ u => by
          simp only [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_add, smul_sub]))
    (fun u v y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel)
    (fun c u y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_sub])
    (fun x₁ u v => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.tmul_add]
      abel)
    (fun c x₁ u => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_sub])

@[simp]
theorem preLieCYBEBilin_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x₁ y₁ x₂ y₂ : A) :
    preLieCYBEBilin mul (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) =
      (mul x₁ x₂ ⊗ₜ[F] y₂) ⊗ₜ[F] y₁ - (y₂ ⊗ₜ[F] mul x₁ x₂) ⊗ₜ[F] y₁ +
        (x₂ ⊗ₜ[F] commBracket mul x₁ y₂) ⊗ₜ[F] y₁ -
        (commBracket mul x₁ y₂ ⊗ₜ[F] x₂) ⊗ₜ[F] y₁ -
        (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂ := by rfl

/-- Definition 2.6 (`\cite{Bai2008}`): the classical Yang--Baxter expression `[[r, r]] ∈ A⊗A⊗A`
of a pre-Lie algebra `(A, mul)`. -/
noncomputable def preLieCYBE (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) : (A ⊗[F] A) ⊗[F] A :=
  preLieCYBEBilin mul r r

/-- Definitional unfolding of `preLieCYBE`. -/
theorem preLieCYBE_def (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    preLieCYBE mul r = preLieCYBEBilin mul r r := by rfl

/-- The linear `u`-correction term `T_u(r) = ∑ᵢ (u ⊗ xᵢ ⊗ yᵢ - xᵢ ⊗ u ⊗ yᵢ)` (Definition 2.15). -/
noncomputable def uTerm (u : A) : (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.lift <| LinearMap.mk₂ F
    (fun x y => (u ⊗ₜ[F] x) ⊗ₜ[F] y - (x ⊗ₜ[F] u) ⊗ₜ[F] y)
    (fun x₁ x₂ y => by simp [TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
    (fun c x y => by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_sub])
    (fun x y₁ y₂ => by simp [TensorProduct.tmul_add]; abel)
    (fun c x y => by simp [TensorProduct.tmul_smul, smul_sub])

@[simp]
theorem uTerm_tmul (u x y : A) :
    uTerm (F := F) u (x ⊗ₜ[F] y) = (u ⊗ₜ[F] x) ⊗ₜ[F] y - (x ⊗ₜ[F] u) ⊗ₜ[F] y := by rfl

@[simp]
theorem uTerm_zero (r : A ⊗[F] A) : uTerm (F := F) (0 : A) r = 0 := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]

/-- Definition 2.15 (`\label{eq:AYBE}`): the `$A$-generalized` (`u`-generalized) Yang--Baxter
expression `[[r, r]]_u = [[r, r]] + T_u(r)`. -/
noncomputable def genCYBE (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) :
    (A ⊗[F] A) ⊗[F] A :=
  preLieCYBE mul r + uTerm u r

/-- Definitional unfolding of `genCYBE`. -/
theorem genCYBE_def (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) :
    genCYBE mul u r = preLieCYBE mul r + uTerm u r := by rfl

@[simp]
theorem genCYBE_zero (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    genCYBE mul 0 r = preLieCYBE mul r := by
  simp [genCYBE_def]

/-- Bilinear form of the classical `S`-equation expression `-r₁₂·r₁₃ + r₁₂·r₂₃ + [r₁₃, r₂₃]`
(Remark 2.9 and equation `eq:u-S-expanded-type`). -/
noncomputable def classicalSEqBilin (mul : A →ₗ[F] A →ₗ[F] A) :
    (A ⊗[F] A) →ₗ[F] (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.lift <| LinearMap.mk₂ F
    (fun x₁ y₁ =>
      TensorProduct.lift <| LinearMap.mk₂ F
        (fun x₂ y₂ =>
          -(mul x₁ x₂ ⊗ₜ[F] y₁) ⊗ₜ[F] y₂ +
            (x₁ ⊗ₜ[F] mul y₁ x₂) ⊗ₜ[F] y₂ +
            (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂)
        (fun u v y₂ => by
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
        (fun c u y₂ => by
          simp only [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_add, smul_neg])
        (fun x₂ u v => by
          simp only [map_add, TensorProduct.tmul_add]; abel)
        (fun c x₂ u => by
          simp only [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_add, smul_neg]))
    (fun u v y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.add_tmul]
      abel)
    (fun c u y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.smul_tmul', smul_add, smul_neg])
    (fun x₁ u v => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel)
    (fun c x₁ u => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_neg])

@[simp]
theorem classicalSEqBilin_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x₁ y₁ x₂ y₂ : A) :
    classicalSEqBilin mul (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) =
      -(mul x₁ x₂ ⊗ₜ[F] y₁) ⊗ₜ[F] y₂ + (x₁ ⊗ₜ[F] mul y₁ x₂) ⊗ₜ[F] y₂ +
        (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂ := by rfl

/-- Remark 2.9: the classical `S`-equation tensor `-r₁₂·r₁₃ + r₁₂·r₂₃ + [r₁₃, r₂₃]`. -/
noncomputable def classicalSEq (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) : (A ⊗[F] A) ⊗[F] A :=
  classicalSEqBilin mul r r

/-- Definitional unfolding of `classicalSEq`. -/
theorem classicalSEq_def (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    classicalSEq mul r = classicalSEqBilin mul r r := by rfl

/-- Remark 2.19 and equation `eq:u-S-expanded-type`: the `u`-generalized `S`-equation tensor
`-r₁₂·r₁₃ + r₁₂·r₂₃ + [r₁₃, r₂₃] - (u ⊗ 1 ⊗ 1) r₂₃ + (1 ⊗ u ⊗ 1) r₁₃`. -/
noncomputable def genSEq (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) : (A ⊗[F] A) ⊗[F] A :=
  classicalSEq mul r - uTerm u r

/-- Definitional unfolding of `genSEq`. -/
theorem genSEq_def (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) :
    genSEq mul u r = classicalSEq mul r - uTerm u r := by rfl

@[simp]
theorem genSEq_zero (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    genSEq mul 0 r = classicalSEq mul r := by
  simp [genSEq_def]

/-- Bilinear form of the skew-symmetry correction term `skewCorrectionBilin mul x s r`,
sending `s` and `a ⊗ₜ b` to `((P(x·a) - P(x)P(a))(s)) ⊗ₜ b`. -/
noncomputable def skewCorrectionBilin (mul : A →ₗ[F] A →ₗ[F] A) (x : A) (s : A ⊗[F] A) :
    (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.lift <| LinearMap.mk₂ F
    (fun a b => ((P_op mul (mul x a) - (P_op mul x).comp (P_op mul a)) s) ⊗ₜ[F] b)
    (fun a₁ a₂ b => by
      have hP1 : P_op mul (mul x (a₁ + a₂)) = P_op mul (mul x a₁) + P_op mul (mul x a₂) := by
        apply TensorProduct.ext'; intro u v
        simp [P_op_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel
      have hP2 : P_op mul (a₁ + a₂) = P_op mul a₁ + P_op mul a₂ := by
        apply TensorProduct.ext'; intro u v
        simp [P_op_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel
      simp only [hP1, hP2, LinearMap.comp_add, LinearMap.sub_apply, LinearMap.add_apply,
        TensorProduct.add_tmul, TensorProduct.sub_tmul]
      abel)
    (fun c a b => by
      have hP1 : P_op mul (mul x (c • a)) = c • P_op mul (mul x a) := by
        apply TensorProduct.ext'; intro u v
        simp [P_op_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add]
      have hP2 : P_op mul (c • a) = c • P_op mul a := by
        apply TensorProduct.ext'; intro u v
        simp [P_op_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add]
      simp only [hP1, hP2, LinearMap.comp_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        ← smul_sub, TensorProduct.smul_tmul'])
    (fun a b₁ b₂ => by simp [TensorProduct.tmul_add])
    (fun c a b => by simp [TensorProduct.tmul_smul])

@[simp]
theorem skewCorrectionBilin_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x : A) (s : A ⊗[F] A) (a b : A) :
    skewCorrectionBilin mul x s (a ⊗ₜ[F] b) =
      ((P_op mul (mul x a) - (P_op mul x).comp (P_op mul a)) s) ⊗ₜ[F] b := by rfl

@[simp]
theorem skewCorrectionBilin_zero (mul : A →ₗ[F] A →ₗ[F] A) (x : A) (r : A ⊗[F] A) :
    skewCorrectionBilin mul x 0 r = 0 := by
  induction r using TensorProduct.inductionOn with
  | tmul a b => simp
  | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]

/-- The skew-symmetry correction term
`∑ᵢ ((P(x · xᵢ) - P(x) P(xᵢ))(r - σ(r))) ⊗ yᵢ` appearing in Theorems 2.8, 2.18, 2.22 and
Lemma 2.17. -/
noncomputable def skewCorrection (mul : A →ₗ[F] A →ₗ[F] A) (x : A) (r : A ⊗[F] A) :
    (A ⊗[F] A) ⊗[F] A :=
  skewCorrectionBilin mul x (r - TensorProduct.comm F A A r) r

/-- Definitional unfolding of `skewCorrection`. -/
theorem skewCorrection_def (mul : A →ₗ[F] A →ₗ[F] A) (x : A) (r : A ⊗[F] A) :
    skewCorrection mul x r = skewCorrectionBilin mul x (r - TensorProduct.comm F A A r) r := by
  rfl

theorem skewCorrection_eq_zero_of_symm (mul : A →ₗ[F] A →ₗ[F] A) (x : A) {r : A ⊗[F] A}
    (hr : IsSymmetricTensor r) : skewCorrection mul x r = 0 := by
  rw [skewCorrection_def, (isSymmetricTensor_iff r).mp hr, sub_self, skewCorrectionBilin_zero]

/-- The operator `J_∂^u : A →ₗ[F] (A ⊗[F] A) ⊗[F] A` from Section 2 (lines 494-507):
`J_∂^u(x) = (id - σ ⊗ id)((∂ ⊗ id)∂(x) - (id ⊗ ∂)∂(x) + u ⊗ ∂(x))`. -/
noncomputable def jacobiOp (u : A) (d : A →ₗ[F] A ⊗[F] A) : A →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  let flip12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    TensorProduct.map (TensorProduct.comm F A A).toLinearMap (LinearMap.id (R := F) (M := A))
  let assocSymm : (A ⊗[F] (A ⊗[F] A)) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    (TensorProduct.assoc F A A A).symm.toLinearMap
  let uL : (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    assocSymm.comp (TensorProduct.mk F A (A ⊗[F] A) u)
  let raw : A →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    (TensorProduct.map d (LinearMap.id (R := F) (M := A))).comp d -
      (assocSymm.comp (TensorProduct.map (LinearMap.id (R := F) (M := A)) d)).comp d +
      uL.comp d
  (LinearMap.id (R := F) (M := (A ⊗[F] A) ⊗[F] A) - flip12).comp raw

/-- Evaluation formula for `jacobiOp u d x`. -/
theorem jacobiOp_apply (u : A) (d : A →ₗ[F] A ⊗[F] A) (x : A) :
    jacobiOp u d x =
      (LinearMap.id (R := F) (M := (A ⊗[F] A) ⊗[F] A) -
        TensorProduct.map (TensorProduct.comm F A A).toLinearMap
          (LinearMap.id (R := F) (M := A)))
        (TensorProduct.map d (LinearMap.id (R := F) (M := A)) (d x) -
          (TensorProduct.assoc F A A A).symm
            (TensorProduct.map (LinearMap.id (R := F) (M := A)) d (d x)) +
          (TensorProduct.assoc F A A A).symm (u ⊗ₜ[F] d x)) := by rfl

theorem jacobiOp_eq_zero_add (u : A) (d : A →ₗ[F] A ⊗[F] A) (x : A) :
    jacobiOp u d x = jacobiOp 0 d x + uTerm u (d x) := by
  let flip12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    TensorProduct.map (TensorProduct.comm F A A).toLinearMap (LinearMap.id (R := F) (M := A))
  let P : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    LinearMap.id (R := F) (M := (A ⊗[F] A) ⊗[F] A) - flip12
  have h1 : ∀ t : A ⊗[F] A,
      P ((TensorProduct.assoc F A A A).symm (u ⊗ₜ[F] t)) = uTerm u t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp [P, flip12]
    | add t₁ t₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂, map_add]
  have h0 : ∀ t : A ⊗[F] A,
      ((TensorProduct.assoc F A A A).symm ((0 : A) ⊗ₜ[F] t)) = 0 := fun t => by simp
  change P ((TensorProduct.map d (LinearMap.id (R := F) (M := A))) (d x) -
      (TensorProduct.assoc F A A A).symm
        (TensorProduct.map (LinearMap.id (R := F) (M := A)) d (d x)) +
      (TensorProduct.assoc F A A A).symm (u ⊗ₜ[F] d x)) = _
  rw [map_add, h1 (d x)]
  congr 1
  change _ = P ((TensorProduct.map d (LinearMap.id (R := F) (M := A))) (d x) -
      (TensorProduct.assoc F A A A).symm
        (TensorProduct.map (LinearMap.id (R := F) (M := A)) d (d x)) +
      (TensorProduct.assoc F A A A).symm ((0 : A) ⊗ₜ[F] d x))
  rw [h0 (d x), add_zero]

/-- Definition 2.11 (`\cite{WangBaiLiuSheng2024}`): an element `s ∈ A ⊗[F] A` is
*`(L, ad)`-invariant* if `(L_x ⊗ id + id ⊗ ad_x)(s) = 0` for all `x ∈ A`. -/
def IsLAdInvariant (mul : A →ₗ[F] A →ₗ[F] A) (s : A ⊗[F] A) : Prop :=
  ∀ x : A, alphaMap mul s x = 0

/-- Definitional unfolding of `IsLAdInvariant`. -/
theorem isLAdInvariant_def (mul : A →ₗ[F] A →ₗ[F] A) (s : A ⊗[F] A) :
    IsLAdInvariant mul s = ∀ x : A, alphaMap mul s x = 0 := by rfl

@[simp]
theorem isLAdInvariant_iff {mul : A →ₗ[F] A →ₗ[F] A} {s : A ⊗[F] A} :
    IsLAdInvariant mul s ↔ ∀ x : A, alphaMap mul s x = 0 := by exact Iff.rfl

/-- Definition 2.11: `r ∈ A ⊗[F] A` is a *factorizable solution of the classical Yang--Baxter
equation* if `[[r, r]] = 0`, `r - σ(r)` is `(L, ad)`-invariant, and `r_+ - r_-` is a linear
isomorphism. -/
def IsFactorizableCYBESolution (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) : Prop :=
  preLieCYBE mul r = 0 ∧
    IsLAdInvariant mul (r - TensorProduct.comm F A A r) ∧
    Function.Bijective (rDiff r)

theorem isFactorizableCYBESolution_iff {mul : A →ₗ[F] A →ₗ[F] A} {r : A ⊗[F] A} :
    IsFactorizableCYBESolution mul r ↔
      preLieCYBE mul r = 0 ∧
        IsLAdInvariant mul (r - TensorProduct.comm F A A r) ∧
        Function.Bijective (rDiff r) := by exact Iff.rfl

/-- Section 2 (lines 641-643): `r ∈ A ⊗[F] A` is a *factorizable solution of the `u`-generalized
Yang--Baxter equation* if `[[r, r]]_u = 0`, `r - σ(r)` is `(L, ad)`-invariant, and `r_+ - r_-` is
a linear isomorphism. -/
def IsFactorizableGenCYBESolution (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A) : Prop :=
  genCYBE mul u r = 0 ∧
    IsLAdInvariant mul (r - TensorProduct.comm F A A r) ∧
    Function.Bijective (rDiff r)

theorem isFactorizableGenCYBESolution_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A} :
    IsFactorizableGenCYBESolution mul u r ↔
      genCYBE mul u r = 0 ∧
        IsLAdInvariant mul (r - TensorProduct.comm F A A r) ∧
        Function.Bijective (rDiff r) := by exact Iff.rfl

@[simp]
theorem isFactorizableGenCYBESolution_zero (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    IsFactorizableGenCYBESolution mul 0 r ↔ IsFactorizableCYBESolution mul r := by
  simp [isFactorizableGenCYBESolution_iff, isFactorizableCYBESolution_iff]

/-! ### 3. Generalized Hessian Pre-Lie Algebras, Quadratic Pre-Lie Algebras, and Isomorphisms -/

/-- Definition 3.8 (`\label{def:generalized-Hessian-LSA}`): a symmetric bilinear form `γ` on `A`
is a *`u`-generalized 2-cocycle* if
`γ(x·y, z) - γ(x, y·z) - γ(y·x, z) + γ(y, x·z) - γ(x, u) γ(y, z) + γ(y, u) γ(x, z) = 0`. -/
def IsGenHessianCocycle (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (γ : LinearMap.BilinForm F A) : Prop :=
  ∀ x y z : A,
    γ (mul x y) z - γ x (mul y z) - γ (mul y x) z + γ y (mul x z) -
      γ x u * γ y z + γ y u * γ x z = 0

/-- Definitional unfolding of `IsGenHessianCocycle`. -/
theorem isGenHessianCocycle_def (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    (γ : LinearMap.BilinForm F A) :
    IsGenHessianCocycle mul u γ =
      ∀ x y z : A,
        γ (mul x y) z - γ x (mul y z) - γ (mul y x) z + γ y (mul x z) -
          γ x u * γ y z + γ y u * γ x z = 0 := by rfl

@[simp]
theorem isGenHessianCocycle_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {γ : LinearMap.BilinForm F A} :
    IsGenHessianCocycle mul u γ ↔
      ∀ x y z : A,
        γ (mul x y) z - γ x (mul y z) - γ (mul y x) z + γ y (mul x z) -
          γ x u * γ y z + γ y u * γ x z = 0 := by exact Iff.rfl

/-- Definition 3.8: `(A, mul, γ, u)` is a *`u`-generalized Hessian pre-Lie algebra* if
`(A, mul)` is a pre-Lie algebra, `u ∈ Ann(A)`, and `γ` is a nondegenerate symmetric
`u`-generalized 2-cocycle. -/
def IsGenHessianPreLie (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (γ : LinearMap.BilinForm F A) : Prop :=
  IsLeftSymmetric mul ∧ u ∈ annihilator mul ∧ γ.IsSymm ∧ γ.Nondegenerate ∧
    IsGenHessianCocycle mul u γ

theorem isGenHessianPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {γ : LinearMap.BilinForm F A} :
    IsGenHessianPreLie mul u γ ↔
      IsLeftSymmetric mul ∧ u ∈ annihilator mul ∧ γ.IsSymm ∧ γ.Nondegenerate ∧
        IsGenHessianCocycle mul u γ := by exact Iff.rfl

/-- An ordinary *Hessian pre-Lie algebra* `(A, mul, γ)` (the case `u = 0`). -/
def IsHessianPreLie (mul : A →ₗ[F] A →ₗ[F] A) (γ : LinearMap.BilinForm F A) : Prop :=
  IsLeftSymmetric mul ∧ γ.IsSymm ∧ γ.Nondegenerate ∧ IsGenHessianCocycle mul 0 γ

theorem isHessianPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {γ : LinearMap.BilinForm F A} :
    IsHessianPreLie mul γ ↔
      IsLeftSymmetric mul ∧ γ.IsSymm ∧ γ.Nondegenerate ∧
        ∀ x y z : A, γ (mul x y) z - γ x (mul y z) - γ (mul y x) z + γ y (mul x z) = 0 := by
  simp [IsHessianPreLie, isGenHessianCocycle_iff]

/-- Section 3.4 (`\cite{WangBaiLiuSheng2024}`): a *quadratic pre-Lie algebra* `(A, mul, S)` is
a pre-Lie algebra equipped with a nondegenerate skew-symmetric (alternating) bilinear form `S`
satisfying Chu's invariance identity `S(x · y, z) = -S(y, [x, z])`. -/
def IsQuadraticPreLie (mul : A →ₗ[F] A →ₗ[F] A) (S : LinearMap.BilinForm F A) : Prop :=
  IsLeftSymmetric mul ∧ S.IsAlt ∧ S.Nondegenerate ∧ IsChuProduct (commBracket mul) S mul

theorem isQuadraticPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {S : LinearMap.BilinForm F A} :
    IsQuadraticPreLie mul S ↔
      IsLeftSymmetric mul ∧ S.IsAlt ∧ S.Nondegenerate ∧ IsChuProduct (commBracket mul) S mul := by
  exact Iff.rfl

/-- Definition 4.6 (`\label{def:GHLSA-isomorphism}`): an isomorphism of `u`-generalized Hessian
pre-Lie algebras `(A₁, mul₁, γ₁, u₁) ≃ (A₂, mul₂, γ₂, u₂)` is a linear equivalence preserving
the product, the distinguished annihilator element `u`, and the bilinear form `γ`. -/
structure GenHessianPreLieEquiv {A₁ A₂ : Type*} [AddCommGroup A₁] [Module F A₁]
    [AddCommGroup A₂] [Module F A₂]
    (mul₁ : A₁ →ₗ[F] A₁ →ₗ[F] A₁) (u₁ : A₁) (γ₁ : LinearMap.BilinForm F A₁)
    (mul₂ : A₂ →ₗ[F] A₂ →ₗ[F] A₂) (u₂ : A₂) (γ₂ : LinearMap.BilinForm F A₂) where
  /-- Underlying linear equivalence `A₁ ≃ₗ[F] A₂`. -/
  toLinearEquiv : A₁ ≃ₗ[F] A₂
  /-- Preservation of the pre-Lie product. -/
  map_mul' : ∀ x y : A₁, toLinearEquiv (mul₁ x y) = mul₂ (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of the distinguished annihilator element `u`. -/
  map_u' : toLinearEquiv u₁ = u₂
  /-- Isometric preservation of the bilinear form `γ`. -/
  map_gamma' : ∀ x y : A₁, γ₂ (toLinearEquiv x) (toLinearEquiv y) = γ₁ x y

/-- Identity isomorphism of a `u`-generalized Hessian pre-Lie algebra. -/
def GenHessianPreLieEquiv.refl (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    (γ : LinearMap.BilinForm F A) : GenHessianPreLieEquiv mul u γ mul u γ where
  toLinearEquiv := LinearEquiv.refl F A
  map_mul' _ _ := rfl
  map_u' := rfl
  map_gamma' _ _ := rfl

/-- Inverse of an isomorphism of `u`-generalized Hessian pre-Lie algebras. -/
def GenHessianPreLieEquiv.symm {A₁ A₂ : Type*} [AddCommGroup A₁] [Module F A₁]
    [AddCommGroup A₂] [Module F A₂]
    {mul₁ : A₁ →ₗ[F] A₁ →ₗ[F] A₁} {u₁ : A₁} {γ₁ : LinearMap.BilinForm F A₁}
    {mul₂ : A₂ →ₗ[F] A₂ →ₗ[F] A₂} {u₂ : A₂} {γ₂ : LinearMap.BilinForm F A₂}
    (e : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂) :
    GenHessianPreLieEquiv mul₂ u₂ γ₂ mul₁ u₁ γ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mul' x y := by
    apply e.toLinearEquiv.injective
    simp [e.map_mul']
  map_u' := by
    apply e.toLinearEquiv.injective
    simp [e.map_u']
  map_gamma' x y := by
    simpa using (e.map_gamma' (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)).symm

/-- Composition of isomorphisms of `u`-generalized Hessian pre-Lie algebras. -/
def GenHessianPreLieEquiv.trans {A₁ A₂ A₃ : Type*} [AddCommGroup A₁] [Module F A₁]
    [AddCommGroup A₂] [Module F A₂] [AddCommGroup A₃] [Module F A₃]
    {mul₁ : A₁ →ₗ[F] A₁ →ₗ[F] A₁} {u₁ : A₁} {γ₁ : LinearMap.BilinForm F A₁}
    {mul₂ : A₂ →ₗ[F] A₂ →ₗ[F] A₂} {u₂ : A₂} {γ₂ : LinearMap.BilinForm F A₂}
    {mul₃ : A₃ →ₗ[F] A₃ →ₗ[F] A₃} {u₃ : A₃} {γ₃ : LinearMap.BilinForm F A₃}
    (e₁ : GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₂ u₂ γ₂)
    (e₂ : GenHessianPreLieEquiv mul₂ u₂ γ₂ mul₃ u₃ γ₃) :
    GenHessianPreLieEquiv mul₁ u₁ γ₁ mul₃ u₃ γ₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' x y := by simp [e₁.map_mul', e₂.map_mul']
  map_u' := by simp [e₁.map_u', e₂.map_u']
  map_gamma' x y := by simp [e₂.map_gamma', e₁.map_gamma']

end Section2Defs

end Papers.arxiv_2606_04041
