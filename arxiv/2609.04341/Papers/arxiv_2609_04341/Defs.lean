module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.RepresentationTheory.ClassicalGroups.Standard
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Shared definitions for Schatten norms and determinants of tensor-power combinations

Shared definitions, canonical Hilbert-space Schatten functionals, polynomial matrix extensions,
and the Grothendieck group of finite-dimensional polynomial representations of `GL(d, ℂ)` for
the formalization of `arXiv:2609.04341`.

## Main declarations

* `linCombTensorPower`, `tensorPowerMap`, `linCombTensorPowerMap`: linear combinations of matrix
  tensor powers `X_n = ∑_i t_i A_i^{⊗n}` and their endomorphism counterparts.
* `opSchattenRpow`, `coreOfHermitianForm`, `schattenRpowWithCore`: Schatten `p`-th power
  functionals on finite-dimensional Hilbert spaces and `InnerProductSpace.Core` carriers.
* `spechtDim`, `weylModuleAction`, `symDim`: Specht dimensions `f^λ`, Weyl module endomorphisms
  `𝕊_λ(A)` for arbitrary `A ∈ M_d(ℂ)`, and symmetric-power dimensions `D_{d,k}`.
* `polyRepProp`, `PolyRep`, `polyRepK0`, `mkPolyRep`: the category and split Grothendieck group
  `K₀(Rep_poly GL(d, ℂ))`.
* `polyExtension`: canonical extension of a polynomial representation of `GL(d, ℂ)` to all
  `d × d` matrices `M_d(ℂ)`.
* `IsUnitaryCore`, `exists_isUnitaryCore`, `Phi_p`, `Delta`, `charpolyDelta`: invariant Hermitian
  inner products, the additive Schatten functional `Φ_p`, and the multiplicative determinant and
  characteristic-polynomial invariants `Δ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Module
open scoped ComplexOrder DirectSum InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2609_04341

section TensorPowers

/-- Linear combination of matrix tensor powers `∑ i, t i • (A i)^{⊗ n}` (`X_n`). -/
noncomputable def linCombTensorPower {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ i : Fin s, t i • (A i).kroneckerPower (Fin n)

/-- Definitional expansion of `linCombTensorPower`. -/
theorem linCombTensorPower_def {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    linCombTensorPower A t n = ∑ i : Fin s, t i • (A i).kroneckerPower (Fin n) :=
  (rfl)

/-- Entry formula for `linCombTensorPower`. -/
@[simp]
theorem linCombTensorPower_apply {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ)
    (u v : Fin n → Fin d) :
    linCombTensorPower A t n u v = ∑ i : Fin s, t i * ∏ k : Fin n, A i (u k) (v k) := by
  simp only [linCombTensorPower_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerPower_apply]

/-- Endomorphism action `A^{⊗ n}` on `(ℂ^d)^{⊗ n}` for any matrix `A ∈ M_d(ℂ)`. -/
noncomputable def tensorPowerMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Module.End ℂ (⨂[ℂ]^n (Fin d → ℂ)) :=
  PiTensorProduct.map (fun _ : Fin n ↦ A.mulVecLin)

/-- Definitional expansion of `tensorPowerMap`. -/
theorem tensorPowerMap_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMap A n = PiTensorProduct.map (fun _ : Fin n ↦ A.mulVecLin) :=
  (rfl)

/-- Action of `tensorPowerMap` on pure tensors. -/
@[simp]
theorem tensorPowerMap_tprod {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (v : Fin n → Fin d → ℂ) :
    tensorPowerMap A n (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i ↦ A.mulVecLin (v i)) :=
  PiTensorProduct.map_tprod _ v

/-- `tensorPowerMap 1 n` is the identity endomorphism. -/
@[simp]
theorem tensorPowerMap_one (d n : ℕ) : tensorPowerMap (1 : Matrix (Fin d) (Fin d) ℂ) n = 1 := by
  ext v
  simp [tensorPowerMap_def]

/-- Multiplicativity of `tensorPowerMap` in the matrix argument. -/
@[simp]
theorem tensorPowerMap_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    tensorPowerMap (A * B) n = tensorPowerMap A n * tensorPowerMap B n := by
  refine (TauCeti.tensorPowerBasis ℂ d n).ext fun u ↦ ?_
  simp [tensorPowerMap_def, TauCeti.tensorPowerBasis_apply, Matrix.mulVecLin_mul]

/-- Matrix of `tensorPowerMap A n` in `TauCeti.tensorPowerBasis ℂ d n`. -/
@[simp]
theorem toMatrix_tensorPowerMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (tensorPowerMap A n) =
      A.kroneckerPower (Fin n) :=
  Matrix.toMatrix_piTensorProductMap_tensorPowerBasis A

/-- For invertible `g : GL (Fin d) ℂ`, `tensorPowerMap g n` agrees with `tensorPowerRep`. -/
@[simp]
theorem tensorPowerMap_coe_gl {d : ℕ} (g : GL (Fin d) ℂ) (n : ℕ) :
    tensorPowerMap (g : Matrix (Fin d) (Fin d) ℂ) n = TauCeti.tensorPowerRep ℂ d n g := by
  rw [tensorPowerMap_def, Representation.tensorPower_apply]
  congr 1
  ext i v
  simp [TauCeti.stdRep_apply]

/-- Operator version of `X_n = ∑ i, t i • A_i^{⊗ n}` on `(ℂ^d)^{⊗ n}`. -/
noncomputable def linCombTensorPowerMap {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    Module.End ℂ (⨂[ℂ]^n (Fin d → ℂ)) :=
  ∑ i : Fin s, t i • tensorPowerMap (A i) n

/-- Definitional expansion of `linCombTensorPowerMap`. -/
theorem linCombTensorPowerMap_def {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    linCombTensorPowerMap A t n = ∑ i : Fin s, t i • tensorPowerMap (A i) n :=
  (rfl)

/-- Matrix of `linCombTensorPowerMap A t n` in `TauCeti.tensorPowerBasis ℂ d n`. -/
@[simp]
theorem toMatrix_linCombTensorPowerMap {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (linCombTensorPowerMap A t n) =
      linCombTensorPower A t n := by
  simp [linCombTensorPowerMap_def, linCombTensorPower_def, map_sum, map_smul]

end TensorPowers

section SchattenOperators

/-- The `p`-th power of the Schatten `p`-functional `∑_i σ_i(T)^p` for an operator `T` on a
finite-dimensional complex inner product space. -/
noncomputable def opSchattenRpow (p : ℝ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ E), (T.singularValues i) ^ p

/-- Definitional expansion of `opSchattenRpow`. -/
theorem opSchattenRpow_def (p : ℝ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    opSchattenRpow p T = ∑ i : Fin (Module.finrank ℂ E), (T.singularValues i) ^ p :=
  (rfl)

/-- `opSchattenRpow` is nonnegative for all `p : ℝ`. -/
theorem opSchattenRpow_nonneg (p : ℝ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    0 ≤ opSchattenRpow p T :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (T.singularValues_nonneg i) p

/-- For `p > 0`, `opSchattenRpow p 0 = 0`. -/
@[simp]
theorem opSchattenRpow_zero {p : ℝ} (hp : 0 < p) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    opSchattenRpow p (0 : E →ₗ[ℂ] E) = 0 := by
  simp [opSchattenRpow_def, Real.zero_rpow hp.ne']

/-- For a matrix `A : Matrix m m ℂ` and `0 < p`, `opSchattenRpow p A.toEuclideanLin` equals
`Matrix.schattenNorm p A ^ p`. -/
theorem opSchattenRpow_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    {p : ℝ} (hp : 0 < p) (A : Matrix m m ℂ) :
    opSchattenRpow p A.toEuclideanLin = Matrix.schattenNorm p A ^ p := by
  rw [Matrix.schattenNorm_def, ← Real.rpow_mul, one_div_mul_cancel hp.ne', Real.rpow_one]
  · rw [opSchattenRpow_def]
    exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp
  · exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p

/-- Conjugating an operator by a linear isometry equivalence preserves `opSchattenRpow`. -/
theorem opSchattenRpow_conj_linearIsometryEquiv (p : ℝ) {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (T : E →ₗ[ℂ] E) :
    opSchattenRpow p ((e : E →ₗ[ℂ] F) ∘ₗ T ∘ₗ (e.symm : F →ₗ[ℂ] E)) = opSchattenRpow p T := by
  rw [opSchattenRpow_def, opSchattenRpow_def]
  refine Fintype.sum_equiv (finCongr e.toLinearEquiv.finrank_eq.symm) _ _ fun i ↦ ?_
  rw [LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]
  simp

/-- Construct a Mathlib `InnerProductSpace.Core` from a positive-definite Hermitian sesquilinear
form `B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ`. -/
@[instance_reducible]
noncomputable def coreOfHermitianForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hsymm : B.IsSymm)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) : InnerProductSpace.Core ℂ V where
  inner x y := B x y
  conj_inner_symm x y := by
    change starRingEnd ℂ (B y x) = B x y
    exact hsymm.eq y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst hx; simp
    · exact (Complex.le_def.mp (hpos x hx).le).1
  definite x hx := by
    by_contra hne
    exact (hpos x hne).ne' hx
  add_left x y z := by
    change B (x + y) z = B x z + B y z
    rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change B (r • x) y = starRingEnd ℂ r * B x y
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-- Evaluation of `coreOfHermitianForm` inner product. -/
@[simp]
theorem coreOfHermitianForm_inner {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hsymm : B.IsSymm) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (x y : V) :
    (coreOfHermitianForm B hsymm hpos).inner x y = B x y :=
  (rfl)

/-- The Schatten `p`-th power functional on a finite-dimensional complex vector space equipped
with an `InnerProductSpace.Core ℂ V`. -/
noncomputable def schattenRpowWithCore (p : ℝ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) (T : V →ₗ[ℂ] V) : ℝ :=
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  opSchattenRpow p T

/-- `schattenRpowWithCore` is nonnegative. -/
theorem schattenRpowWithCore_nonneg (p : ℝ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) (T : V →ₗ[ℂ] V) :
    0 ≤ schattenRpowWithCore p c T := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  exact opSchattenRpow_nonneg p T

/-- For `p > 0`, `schattenRpowWithCore p c 0 = 0`. -/
@[simp]
theorem schattenRpowWithCore_zero {p : ℝ} (hp : 0 < p) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) :
    schattenRpowWithCore p c (0 : V →ₗ[ℂ] V) = 0 := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  exact opSchattenRpow_zero hp

/-- An inner-product-preserving linear equivalence identifies `schattenRpowWithCore` with
`opSchattenRpow` on the target inner product space. -/
theorem schattenRpowWithCore_eq_opSchattenRpow (p : ℝ) {V E : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (e : V ≃ₗ[ℂ] E) (he : ∀ x y : V, ⟪e x, e y⟫_ℂ = c.inner x y) (T : V →ₗ[ℂ] V) :
    schattenRpowWithCore p c T =
      opSchattenRpow p ((e : V →ₗ[ℂ] E) ∘ₗ T ∘ₗ (e.symm : E →ₗ[ℂ] V)) := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  let eIso : V ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv := e
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), he x x] }
  exact (opSchattenRpow_conj_linearIsometryEquiv p eIso T).symm

end SchattenOperators

section RepresentationsAndDimensions

/-- The Specht module dimension `f^λ = dim_ℂ [λ]` for a partition `λ ⊢ n`. -/
noncomputable def spechtDim {n : ℕ} (μ : n.Partition) : ℕ :=
  Module.finrank ℂ (TauCeti.spechtModuleℂ μ)

/-- Definitional expansion of `spechtDim`. -/
theorem spechtDim_def {n : ℕ} (μ : n.Partition) :
    spechtDim μ = Module.finrank ℂ (TauCeti.spechtModuleℂ μ) :=
  (rfl)

/-- `spechtDim μ` equals the count `standardCount (ofPartition μ)` of standard Young tableaux. -/
@[simp]
theorem spechtDim_eq_standardCount {n : ℕ} (μ : n.Partition) :
    spechtDim μ = TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
  rw [spechtDim_def, TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]

/-- Every partition has strictly positive Specht dimension `0 < f^μ`. -/
theorem spechtDim_pos {n : ℕ} (μ : n.Partition) : 0 < spechtDim μ := by
  rw [spechtDim_eq_standardCount]
  exact Nat.pos_of_ne_zero (TauCeti.standardCount_ne_zero _)

/-- The Weyl module `𝕊_μ(ℂ^d)` is preserved by `A^{⊗ |μ|}` for every `A ∈ M_d(ℂ)`. -/
theorem tensorPowerMap_mem_weylModuleOfShape {d : ℕ} (μ : YoungDiagram)
    (A : Matrix (Fin d) (Fin d) ℂ) {x : ⨂[ℂ]^μ.card (Fin d → ℂ)}
    (hx : x ∈ (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule) :
    tensorPowerMap A μ.card x ∈ (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule := by
  rw [TauCeti.weylModuleOfShape_toSubmodule, LinearMap.mem_range] at hx ⊢
  obtain ⟨v, rfl⟩ := hx
  refine ⟨tensorPowerMap A μ.card v, ?_⟩
  have hcomm := PiTensorProduct.commute_reindexRepresentation_asAlgebraHom_map ℂ (Fin d → ℂ)
    (Fin μ.card) (TauCeti.YoungTableau.youngSymmetrizerOver ℂ
      (TauCeti.StandardYoungTableau.rowSuperstandard μ).toTableau) A.mulVecLin
  change (TauCeti.permTensorActionAlgHom ℂ d μ.card _ * tensorPowerMap A μ.card) v =
    (tensorPowerMap A μ.card * TauCeti.permTensorActionAlgHom ℂ d μ.card _) v
  rw [TauCeti.permTensorActionAlgHom_def, TauCeti.permTensorAction_def, tensorPowerMap_def]
  exact LinearMap.congr_fun hcomm.eq v

/-- Action `𝕊_μ(A)` of an arbitrary complex matrix `A ∈ M_d(ℂ)` on the Weyl module
`TauCeti.weylModuleOfShape ℂ d μ`, obtained by restricting `A^{⊗ |μ|}`. -/
noncomputable def weylModuleAction {d : ℕ} (μ : YoungDiagram)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Module.End ℂ (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule :=
  (tensorPowerMap A μ.card).restrict fun _ hx ↦ tensorPowerMap_mem_weylModuleOfShape μ A hx

/-- Coercion of `weylModuleAction μ A x` to the ambient tensor power. -/
@[simp]
theorem weylModuleAction_apply_coe {d : ℕ} (μ : YoungDiagram)
    (A : Matrix (Fin d) (Fin d) ℂ) (x : (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule) :
    ((weylModuleAction μ A x : (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule) :
        ⨂[ℂ]^μ.card (Fin d → ℂ)) =
      tensorPowerMap A μ.card x :=
  (rfl)

/-- For invertible `g : GL (Fin d) ℂ`, `weylModuleAction μ g` agrees with `weylRepOfShape`. -/
@[simp]
theorem weylModuleAction_coe_gl {d : ℕ} (μ : YoungDiagram) (g : GL (Fin d) ℂ) :
    weylModuleAction μ (g : Matrix (Fin d) (Fin d) ℂ) = TauCeti.weylRepOfShape ℂ d μ g := by
  ext x
  simp [TauCeti.weylRepOfShape_apply_coe]

/-- `weylModuleAction μ 1 = 1`. -/
@[simp]
theorem weylModuleAction_one {d : ℕ} (μ : YoungDiagram) :
    weylModuleAction μ (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x
  simp

/-- Multiplicativity of `weylModuleAction` in the matrix argument. -/
@[simp]
theorem weylModuleAction_mul {d : ℕ} (μ : YoungDiagram) (A B : Matrix (Fin d) (Fin d) ℂ) :
    weylModuleAction μ (A * B) = weylModuleAction μ A * weylModuleAction μ B := by
  ext x
  simp [mul_apply_eq_comp]

/-- Symmetric-power dimension `D_{d,k} = Nat.choose (k + d - 1) (d - 1)` for `1 ≤ d`. -/
def symDim (d k : ℕ) : ℕ :=
  Nat.choose (k + d - 1) (d - 1)

/-- Definitional expansion of `symDim`. -/
theorem symDim_def (d k : ℕ) : symDim d k = Nat.choose (k + d - 1) (d - 1) :=
  (rfl)

/-- For `1 ≤ d`, `symDim d k` equals `Module.finrank ℂ (Sym[ℂ]^k (Fin d → ℂ))`. -/
@[simp]
theorem symDim_eq_finrank {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    symDim d k = Module.finrank ℂ (Sym[ℂ]^k (Fin d → ℂ)) := by
  rw [_root_.SymmetricPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Nat.multichoose_eq, symDim_def]
  have h1 : d + k - 1 = k + d - 1 := by omega
  have h2 : Nat.choose (k + d - 1) k = Nat.choose (k + d - 1) (d - 1) := by
    have hk : k ≤ k + d - 1 := by omega
    rw [← Nat.choose_symm hk]
    congr 1
    omega
  rw [h1, h2]

end RepresentationsAndDimensions

section PolynomialRepresentations

open MonoidalCategory ZeroObject

private theorem isPolynomialRep_of_equiv {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (e : Representation.Equiv ρ σ) :
    TauCeti.IsPolynomialRep σ :=
  hρ.of_surjective e.toIntertwiningMap e.toEquiv.surjective

private theorem isPolynomialRep_zero {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Subsingleton W] (ρ : Representation ℂ (GL (Fin d) ℂ) W) : TauCeti.IsPolynomialRep ρ := by
  have : Module.Finite ℂ W := Module.Finite.of_basis (Module.Basis.empty (ι := Empty) W)
  refine (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Module.Basis.empty (ι := Empty) W)).mpr fun i ↦ Empty.elim i

private theorem isPolynomialRep_prod {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ) :
    TauCeti.IsPolynomialRep (Representation.prod ρ σ) := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  have hbV := (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions bV).mp hρ
  have hbW := (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions bW).mp hσ
  refine (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions (bV.prod bW)).mpr
    fun i j ↦ ?_
  have hentry : (fun g : GL (Fin d) ℂ ↦ LinearMap.toMatrix (bV.prod bW) (bV.prod bW)
      (Representation.prod ρ σ g) i j) =
      match i, j with
      | Sum.inl i₁, Sum.inl j₁ => fun g ↦ LinearMap.toMatrix bV bV (ρ g) i₁ j₁
      | Sum.inr i₂, Sum.inr j₂ => fun g ↦ LinearMap.toMatrix bW bW (σ g) i₂ j₂
      | _, _ => 0 := by
    ext g
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr]
  rw [hentry]
  cases i <;> cases j
  · exact hbV _ _
  · exact zero_mem _
  · exact zero_mem _
  · exact hbW _ _

private theorem isPolynomialRep_biprod {d : ℕ} (X Y : FDRep ℂ (GL (Fin d) ℂ))
    (hX : TauCeti.IsPolynomialRep X.ρ) (hY : TauCeti.IsPolynomialRep Y.ρ) :
    TauCeti.IsPolynomialRep (X ⊞ Y).ρ := by
  let f : ↥X × ↥Y →ₗ[ℂ] ↥(X ⊞ Y) :=
    (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom.coprod (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom
  have htot : (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom ∘ₗ (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom
      + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom ∘ₗ (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom
      = LinearMap.id := by
    have h := congrArg (fun t : (X ⊞ Y) ⟶ (X ⊞ Y) ↦ t.hom.hom.hom)
      (biprod.total (X := X) (Y := Y))
    simp only [Action.id_hom] at h
    exact h
  have hf : Function.Surjective f := fun z ↦ by
    refine ⟨((biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom z, (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom z),
      ?_⟩
    simpa [f] using LinearMap.congr_fun htot z
  let fi : Representation.IntertwiningMap (Representation.prod X.ρ Y.ρ) (X ⊞ Y).ρ :=
    { toLinearMap := f
      isIntertwining' := fun g ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by
        have h1 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.inl : X ⟶ X ⊞ Y) g) x
        have h2 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.inr : Y ⟶ X ⊞ Y) g) y
        simp only [f, LinearMap.coprod_apply, map_add, LinearMap.comp_apply] at h1 h2 ⊢
        rw [← h1, ← h2]
        rfl }
  exact (isPolynomialRep_prod hX hY).of_surjective fi hf

/-- The object property selecting finite-dimensional polynomial representations of `GL(d, ℂ)`. -/
def polyRepProp (d : ℕ) : ObjectProperty (FDRep ℂ (GL (Fin d) ℂ)) :=
  fun V ↦ TauCeti.IsPolynomialRep V.ρ

/-- Membership characterization for `polyRepProp`. -/
@[simp]
theorem mem_polyRepProp {d : ℕ} (V : FDRep ℂ (GL (Fin d) ℂ)) :
    polyRepProp d V ↔ TauCeti.IsPolynomialRep V.ρ :=
  Iff.rfl

scoped instance instIsClosedUnderIsomorphismsPolyRepProp (d : ℕ) :
    (polyRepProp d).IsClosedUnderIsomorphisms where
  of_iso e h := isPolynomialRep_of_equiv h (FDRep.isoToEquiv e)

scoped instance instContainsZeroPolyRepProp (d : ℕ) : (polyRepProp d).ContainsZero where
  exists_zero :=
    ⟨FDRep.of (Representation.trivial ℂ (GL (Fin d) ℂ) PUnit),
      (IsZero.iff_id_eq_zero _).mpr (by ext ⟨⟩),
      isPolynomialRep_zero _⟩

scoped instance instIsClosedUnderBinaryProductsPolyRepProp (d : ℕ) :
    (polyRepProp d).IsClosedUnderBinaryProducts :=
  (polyRepProp d).isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦
    isPolynomialRep_biprod _ _ hX hY

scoped instance instIsClosedUnderFiniteProductsPolyRepProp (d : ℕ) :
    (polyRepProp d).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

scoped instance instIsMonoidalPolyRepProp (d : ℕ) : (polyRepProp d).IsMonoidal where
  prop_unit := by
    rw [mem_polyRepProp]
    have h := TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (m := 0) le_rfl
    have e : Representation.Equiv (TauCeti.detPowerRep ℂ d 0)
        (𝟙_ (FDRep ℂ (GL (Fin d) ℂ))).ρ := by
      refine Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun g ↦ LinearMap.ext fun x ↦ ?_
      change _ = (𝟙_ (FDRep ℂ (GL (Fin d) ℂ))).ρ g x
      rw [FDRep.tensorUnit_ρ]
      simp
    exact isPolynomialRep_of_equiv h e
  prop_tensor X Y hX hY := by
    rw [mem_polyRepProp] at hX hY ⊢
    have heq : (X ⊗ Y : FDRep ℂ (GL (Fin d) ℂ)).ρ = Representation.tprod X.ρ Y.ρ := by
      ext g v
      rw [FDRep.tensor_ρ]
      rfl
    rw [heq]
    exact hX.tprod hY

/-- The category of finite-dimensional polynomial representations of `GL(d, ℂ)`. -/
abbrev PolyRep (d : ℕ) : Type 1 :=
  (polyRepProp d).FullSubcategory

/-- The Grothendieck ring `K₀(Rep_poly GL(d, ℂ))` of finite-dimensional polynomial
representations. -/
abbrev polyRepK0 (d : ℕ) : Type :=
  TauCeti.SplitK0.{0} (PolyRep d)

/-- Bundle an arbitrary polynomial representation of `GL(d, ℂ)` as an object of `PolyRep d`. -/
noncomputable def mkPolyRep {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) : PolyRep d :=
  have : Module.Finite ℂ V := hρ.finite
  ⟨FDRep.ofShrink ρ, isPolynomialRep_of_equiv hρ (FDRep.ofShrinkEquiv ρ).symm⟩

/-- An equivalence of polynomial representations induces an isomorphism in `PolyRep d`. -/
noncomputable def mkPolyRep_iso_of {d : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (e : Representation.Equiv ρ σ) : mkPolyRep hρ ≅ mkPolyRep hσ := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  have he : Representation.Equiv (FDRep.ofShrink ρ).ρ (FDRep.ofShrink σ).ρ :=
    ((FDRep.ofShrinkEquiv ρ).trans e).trans (FDRep.ofShrinkEquiv σ).symm
  refine (polyRepProp d).isoMk (LinearEquiv.toFDRepIso he.toLinearEquiv fun g x ↦ ?_)
  exact LinearMap.congr_fun (he.isIntertwining' g) x

/-- Every `PolyRep d` object satisfies `IsPolynomialRep`. -/
theorem polyRep_isPolynomialRep {d : ℕ} (X : PolyRep d) : TauCeti.IsPolynomialRep X.obj.ρ :=
  X.property

end PolynomialRepresentations

end Papers.arxiv_2609_04341
