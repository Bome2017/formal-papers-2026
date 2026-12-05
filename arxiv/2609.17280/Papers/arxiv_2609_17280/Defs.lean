module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
import PaperLib.AlgebraicGeometry.Variety.GenericSequence
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Core definitions for concise tensors with maximal symmetries

Canonical carriers and foundational definitions for ambient cubic 3-tensors over `ℂ`, the
`GL_n(ℂ)^3` action, orbits, Zariski degenerations, algebraic-group stabilizers, orbit dimension,
and stabilizer Lie algebras, built on Mathlib, TauCeti, and PaperLib under standard Lean axioms.

## Main declarations

* `CubeTensor`, `TensorGroup`, `tensorCoord`, `tensorCoordEquiv`, `basisTensor`, `tensorAction`,
  `permuteTensor`, `AreTensorIso`, `tensorOrbit`, `DegeneratesTo`, `stabilizerSubgroup`,
  `castCubeTensor`.
* `glOneHopfAlgebra`, `glTwoHopfAlgebra`, `glThreeHopfAlgebra`, `glTwoInclLeft`,
  `glTwoInclRight`, `glThreeIncl`, `glThreePointsEquiv`, `cubeTensorEquivTensor`,
  `cubeTensorComodule`, `basePointsRepresentation_transport`,
  `basePointsRepresentation_corestrict_gl`, `basePointsRepresentation_cubeTensorComodule`.
* `stabHopfIdeal`, `mem_quotientPointsSubgroup_stabHopfIdeal_iff`, `stabDim`,
  `ringKrullDim_quotient_stabHopfIdeal_eq`, `orbitDim`, `topologicalKrullDim_tensorOrbit_eq`,
  `infinitesimalAction`, `tensorCoord_infinitesimalAction`, `stabLie`.

## Source correspondence

Formalizes the foundational tensor, group-action, stabilizer, orbit-dimension, and Lie-algebra
definitions in `arXiv:2609.17280v1`, Sections 1.1–1.2.

-/

public section

open scoped TensorProduct Matrix
open WithConv

namespace Papers.arxiv_2609_17280

/-! ### Ambient 3-tensors, coordinates, group action, orbits, and degenerations -/

/-- Ambient space of cubic 3-tensors `ℂ^n ⊗ ℂ^n ⊗ ℂ^n`. -/
abbrev CubeTensor (n : ℕ) : Type := ⨂[ℂ] _ : Fin 3, (Fin n → ℂ)

/-- The ambient symmetry group `GL_n(ℂ)^3` acting on `CubeTensor n`. -/
abbrev TensorGroup (n : ℕ) : Type := Fin 3 → Matrix.GeneralLinearGroup (Fin n) ℂ

section TensorBasics

variable {n : ℕ}

/-- Coordinate access `(i, j, k) ↦ T_{i, j, k}` on `CubeTensor n`. -/
noncomputable def tensorCoord (T : CubeTensor n) (i j k : Fin n) : ℂ :=
  PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n) T ![i, j, k]
theorem tensorCoord_def (T : CubeTensor n) (i j k : Fin n) : tensorCoord T i j k =
    PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n) T ![i, j, k] := by rfl

/-- Canonical `ℂ`-linear equivalence `CubeTensor n ≃ₗ[ℂ] (Fin n → Fin n → Fin n → ℂ)`. -/
noncomputable def tensorCoordEquiv (n : ℕ) :
    CubeTensor n ≃ₗ[ℂ] (Fin n → Fin n → Fin n → ℂ) :=
  (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n)).trans
    { toFun := fun f i j k ↦ f ![i, j, k], map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, invFun := fun g x ↦ g (x 0) (x 1) (x 2)
      left_inv := fun f ↦ by
        ext x; have hx : ![x 0, x 1, x 2] = x := by ext m; fin_cases m <;> rfl
        simp [hx]
      right_inv := fun _ ↦ rfl }
@[simp, grind =] theorem tensorCoordEquiv_apply (T : CubeTensor n) (i j k : Fin n) :
    tensorCoordEquiv n T i j k = tensorCoord T i j k := by rfl
@[simp, grind =] theorem tensorCoord_symm_tensorCoordEquiv (f : Fin n → Fin n → Fin n → ℂ)
    (i j k : Fin n) : tensorCoord ((tensorCoordEquiv n).symm f) i j k = f i j k := by
  rw [← tensorCoordEquiv_apply, LinearEquiv.apply_symm_apply]
@[simp, grind =] theorem tensorCoord_zero (i j k : Fin n) :
    tensorCoord (0 : CubeTensor n) i j k = 0 := by simp [tensorCoord]
@[simp, grind =] theorem tensorCoord_add (S T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (S + T) i j k = tensorCoord S i j k + tensorCoord T i j k := by simp [tensorCoord]
@[simp, grind =] theorem tensorCoord_sub (S T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (S - T) i j k = tensorCoord S i j k - tensorCoord T i j k := by simp [tensorCoord]
@[simp, grind =] theorem tensorCoord_neg (T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (-T) i j k = -tensorCoord T i j k := by simp [tensorCoord]
@[simp, grind =] theorem tensorCoord_smul (c : ℂ) (T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (c • T) i j k = c * tensorCoord T i j k := by simp [tensorCoord]
@[simp, grind =] theorem tensorCoord_sum {ι : Type*} (s : Finset ι) (f : ι → CubeTensor n)
    (i j k : Fin n) : tensorCoord (∑ a ∈ s, f a) i j k = ∑ a ∈ s, tensorCoord (f a) i j k := by
  simp [tensorCoord]
@[simp, grind =] theorem tensorCoord_tprod (v : Fin 3 → Fin n → ℂ) (i j k : Fin n) :
    tensorCoord (⨂ₜ[ℂ] m, v m) i j k = v 0 i * v 1 j * v 2 k := by
  simp [tensorCoord, PiTensorProduct.piFunEquiv_tprod_apply, Fin.prod_univ_three]

/-- Extensionality for `CubeTensor n` via coordinates `tensorCoord`. -/
theorem tensorCoord_ext {S T : CubeTensor n}
    (h : ∀ i j k : Fin n, tensorCoord S i j k = tensorCoord T i j k) : S = T :=
  (tensorCoordEquiv n).injective <| by ext i j k; exact h i j k

/-- Standard basis pure tensor `e_i ⊗ e_j ⊗ e_k` in `CubeTensor n`. -/
noncomputable def basisTensor (i j k : Fin n) : CubeTensor n :=
  ⨂ₜ[ℂ] m : Fin 3, Pi.single (![i, j, k] m) (1 : ℂ)
theorem basisTensor_def (i j k : Fin n) :
    basisTensor i j k = ⨂ₜ[ℂ] m : Fin 3, Pi.single (![i, j, k] m) (1 : ℂ) := by rfl
@[simp, grind =] theorem tensorCoord_basisTensor (i j k a b c : Fin n) :
    tensorCoord (basisTensor i j k) a b c = if a = i ∧ b = j ∧ c = k then 1 else 0 := by
  simp only [basisTensor, tensorCoord_tprod, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply]
  split_ifs <;> simp_all

/-- Expansion of any tensor in the standard basis `basisTensor`. -/
theorem eq_sum_tensorCoord_smul_basisTensor (T : CubeTensor n) :
    T = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, tensorCoord T i j k • basisTensor i j k := by
  apply tensorCoord_ext; intro a b c
  simp only [tensorCoord_sum, tensorCoord_smul, tensorCoord_basisTensor,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
      · simp
      · intro k _ hkc; simp [Ne.symm hkc]
    · intro j _ hjb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hjb]
  · intro i _ hia
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hia]

/-- Natural linear action of `g : TensorGroup n` on `CubeTensor n` as `g₀ ⊗ g₁ ⊗ g₂`. -/
noncomputable def tensorAction (g : TensorGroup n) : CubeTensor n ≃ₗ[ℂ] CubeTensor n :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.map fun m : Fin 3 ↦ Matrix.mulVecLin (g m : Matrix (Fin n) (Fin n) ℂ))
    (PiTensorProduct.map fun m : Fin 3 ↦ Matrix.mulVecLin ((g m)⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (by rw [← PiTensorProduct.map_comp]
        convert PiTensorProduct.map_id (R := ℂ) (s := fun _ : Fin 3 ↦ Fin n → ℂ)
        apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec])
    (by rw [← PiTensorProduct.map_comp]
        convert PiTensorProduct.map_id (R := ℂ) (s := fun _ : Fin 3 ↦ Fin n → ℂ)
        apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec])
theorem tensorAction_def (g : TensorGroup n) :
    (tensorAction g : CubeTensor n →ₗ[ℂ] CubeTensor n) =
      PiTensorProduct.map fun m : Fin 3 ↦ Matrix.mulVecLin (g m : Matrix (Fin n) (Fin n) ℂ) := by
  rfl
@[simp, grind =] theorem tensorAction_tprod (g : TensorGroup n) (v : Fin 3 → Fin n → ℂ) :
    tensorAction g (⨂ₜ[ℂ] m, v m) = ⨂ₜ[ℂ] m, (g m : Matrix (Fin n) (Fin n) ℂ) *ᵥ v m := by
  simp [tensorAction]
@[simp, grind =] theorem tensorAction_one :
    tensorAction (1 : TensorGroup n) = LinearEquiv.refl ℂ (CubeTensor n) := by
  ext T; induction T using PiTensorProduct.induction_on with
  | smul_tprod _ _ => simp
  | add _ _ hx hy => simp [hx, hy]
@[simp, grind =] theorem tensorAction_mul (g h : TensorGroup n) (T : CubeTensor n) :
    tensorAction (g * h) T = tensorAction g (tensorAction h T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod _ _ => simp [Matrix.mulVec_mulVec]
  | add _ _ hx hy => simp [hx, hy]
@[simp, grind =] theorem tensorAction_symm (g : TensorGroup n) :
    (tensorAction g).symm = tensorAction g⁻¹ := by
  ext T; apply (tensorAction g).injective
  rw [LinearEquiv.apply_symm_apply, ← tensorAction_mul, mul_inv_cancel, tensorAction_one]; rfl

/-- Explicit coordinate expansion of `tensorAction g T`. -/
theorem tensorCoord_tensorAction (g : TensorGroup n) (T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (tensorAction g T) i j k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (g 0 : Matrix (Fin n) (Fin n) ℂ) i a * (g 1 : Matrix (Fin n) (Fin n) ℂ) j b *
          (g 2 : Matrix (Fin n) (Fin n) ℂ) k c * tensorCoord T a b c := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, tensorAction_tprod, tensorCoord_smul, tensorCoord_tprod,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  | add _ _ hx hy => simp only [map_add, tensorCoord_add, hx, hy, mul_add, Finset.sum_add_distrib]

/-- Mode permutation `σ ∈ S_3` acting on `CubeTensor n` by reindexing the three tensor factors. -/
noncomputable def permuteTensor (σ : Equiv.Perm (Fin 3)) : CubeTensor n ≃ₗ[ℂ] CubeTensor n :=
  PiTensorProduct.reindex ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) σ
theorem permuteTensor_def (σ : Equiv.Perm (Fin 3)) :
    permuteTensor (n := n) σ = PiTensorProduct.reindex ℂ (fun _ : Fin 3 ↦ Fin n → ℂ) σ := by rfl
@[simp, grind =] theorem permuteTensor_tprod (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n → ℂ) :
    permuteTensor σ (⨂ₜ[ℂ] m, v m) = ⨂ₜ[ℂ] m, v (σ.symm m) := by
  simp [permuteTensor, PiTensorProduct.reindex_tprod]
@[simp, grind =] theorem permuteTensor_one :
    permuteTensor (n := n) (1 : Equiv.Perm (Fin 3)) = LinearEquiv.refl ℂ (CubeTensor n) := by
  ext T; induction T using PiTensorProduct.induction_on with
  | smul_tprod _ _ => simp only [map_smul, permuteTensor_tprod, LinearEquiv.refl_apply]; rfl
  | add _ _ hx hy => simp [hx, hy]
@[simp, grind =] theorem permuteTensor_mul (σ τ : Equiv.Perm (Fin 3)) (T : CubeTensor n) :
    permuteTensor (σ * τ) T = permuteTensor σ (permuteTensor τ T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod _ _ => simp only [map_smul, permuteTensor_tprod]; rfl
  | add _ _ hx hy => simp [hx, hy]
@[simp, grind =] theorem permuteTensor_symm (σ : Equiv.Perm (Fin 3)) :
    (permuteTensor (n := n) σ).symm = permuteTensor σ⁻¹ := by
  ext T; apply (permuteTensor σ).injective
  rw [LinearEquiv.apply_symm_apply, ← permuteTensor_mul, mul_inv_cancel, permuteTensor_one]; rfl
@[simp, grind =] theorem tensorCoord_permuteTensor (σ : Equiv.Perm (Fin 3)) (T : CubeTensor n)
    (i j k : Fin n) :
    tensorCoord (permuteTensor σ T) i j k =
      tensorCoord T (![i, j, k] (σ 0)) (![i, j, k] (σ 1)) (![i, j, k] (σ 2)) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul, tensorCoord_smul, tensorCoord_smul, permuteTensor_tprod, tensorCoord_def,
      tensorCoord_def, PiTensorProduct.piFunEquiv_tprod_apply,
      PiTensorProduct.piFunEquiv_tprod_apply]
    congr 1; rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun m _ ↦ by
      simp only [Equiv.symm_apply_apply]; fin_cases m <;> rfl
  | add _ _ hx hy => simp [hx, hy]

/-- Intertwining of mode permutations and the `GL_n(ℂ)^3` action. -/
theorem permuteTensor_tensorAction (σ : Equiv.Perm (Fin 3)) (g : TensorGroup n)
    (T : CubeTensor n) : permuteTensor σ (tensorAction g T) =
      tensorAction (fun m ↦ g (σ.symm m)) (permuteTensor σ T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod _ _ => simp
  | add _ _ hx hy => simp [hx, hy]

/-- Tensor isomorphism `S ≅ T` (`S ∈ G · T`). -/
def AreTensorIso (S T : CubeTensor n) : Prop := ∃ g : TensorGroup n, tensorAction g T = S
@[grind =] theorem areTensorIso_iff {S T : CubeTensor n} :
    AreTensorIso S T ↔ ∃ g : TensorGroup n, tensorAction g T = S := Iff.rfl
theorem AreTensorIso.refl (T : CubeTensor n) : AreTensorIso T T := ⟨1, by simp⟩
theorem AreTensorIso.symm {S T : CubeTensor n} (h : AreTensorIso S T) : AreTensorIso T S :=
  let ⟨g, hg⟩ := h
  ⟨g⁻¹, by rw [← hg, ← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl⟩
theorem AreTensorIso.trans {R S T : CubeTensor n}
    (hRS : AreTensorIso R S) (hST : AreTensorIso S T) : AreTensorIso R T :=
  let ⟨g₁, h₁⟩ := hRS; let ⟨g₂, h₂⟩ := hST
  ⟨g₁ * g₂, by rw [tensorAction_mul, h₂, h₁]⟩

/-- The `GL_n(ℂ)^3`-orbit `G · T` of a tensor `T : CubeTensor n`. -/
noncomputable def tensorOrbit (T : CubeTensor n) : Set (CubeTensor n) :=
  Set.range (fun g : TensorGroup n ↦ tensorAction g T)
theorem tensorOrbit_def (T : CubeTensor n) :
    tensorOrbit T = Set.range (fun g : TensorGroup n ↦ tensorAction g T) := by rfl
@[simp, grind =] theorem mem_tensorOrbit_iff {S T : CubeTensor n} :
    S ∈ tensorOrbit T ↔ ∃ g : TensorGroup n, tensorAction g T = S := Iff.rfl
theorem mem_tensorOrbit_iff_areTensorIso {S T : CubeTensor n} :
    S ∈ tensorOrbit T ↔ AreTensorIso S T := Iff.rfl
theorem self_mem_tensorOrbit (T : CubeTensor n) : T ∈ tensorOrbit T := ⟨1, by simp⟩

/-- Zariski degeneration `S ⊴ T`, meaning `S` lies in the Zariski closure of `G · T`. -/
def DegeneratesTo (S T : CubeTensor n) : Prop :=
  S ∈ @closure (CubeTensor n) (Module.zariskiTopology ℂ (CubeTensor n)) (tensorOrbit T)
@[grind =] theorem degeneratesTo_iff {S T : CubeTensor n} : DegeneratesTo S T ↔
    S ∈ @closure (CubeTensor n) (Module.zariskiTopology ℂ (CubeTensor n)) (tensorOrbit T) :=
  Iff.rfl
theorem DegeneratesTo.of_areTensorIso {S T : CubeTensor n} (h : AreTensorIso S T) :
    DegeneratesTo S T := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  exact subset_closure h
theorem DegeneratesTo.refl (T : CubeTensor n) : DegeneratesTo T T :=
  DegeneratesTo.of_areTensorIso (AreTensorIso.refl T)

/-- The rational stabilizer subgroup `G_T = {g ∈ GL_n(ℂ)^3 | g · T = T}`. -/
def stabilizerSubgroup (T : CubeTensor n) : Subgroup (TensorGroup n) where
  carrier := {g | tensorAction g T = T}
  one_mem' := by simp
  mul_mem' := fun ha hb ↦ by change tensorAction (_ * _) T = T; rw [tensorAction_mul, hb, ha]
  inv_mem' := fun {g} ha ↦ by
    change tensorAction g⁻¹ T = T
    calc tensorAction g⁻¹ T = tensorAction g⁻¹ (tensorAction g T) := by rw [ha]
      _ = T := by rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl
theorem stabilizerSubgroup_def (T : CubeTensor n) :
    (stabilizerSubgroup T : Set (TensorGroup n)) = {g | tensorAction g T = T} := by rfl
@[simp, grind =] theorem mem_stabilizerSubgroup_iff {T : CubeTensor n} {g : TensorGroup n} :
    g ∈ stabilizerSubgroup T ↔ tensorAction g T = T := Iff.rfl

end TensorBasics

/-- Canonical linear equivalence `CubeTensor n ≃ₗ[ℂ] CubeTensor m` along `h : n = m`. -/
def castCubeTensor {n m : ℕ} (h : n = m) : CubeTensor n ≃ₗ[ℂ] CubeTensor m :=
  h ▸ LinearEquiv.refl ℂ (CubeTensor n)

@[simp] theorem castCubeTensor_rfl {n : ℕ} :
    castCubeTensor (rfl : n = n) = LinearEquiv.refl ℂ (CubeTensor n) := by rfl

@[simp] theorem castCubeTensor_symm {n m : ℕ} (h : n = m) :
    (castCubeTensor h).symm = castCubeTensor h.symm := by
  subst h; rfl

@[simp] theorem castCubeTensor_trans {n m k : ℕ} (h₁ : n = m) (h₂ : m = k)
    (T : CubeTensor n) :
    castCubeTensor h₂ (castCubeTensor h₁ T) = castCubeTensor (h₁.trans h₂) T := by
  subst h₁ h₂; rfl

@[simp, grind =] theorem tensorCoord_castCubeTensor {n m : ℕ} (h : n = m) (T : CubeTensor n)
    (i j k : Fin m) :
    tensorCoord (castCubeTensor h T) i j k =
      tensorCoord T (Fin.cast h.symm i) (Fin.cast h.symm j) (Fin.cast h.symm k) := by
  subst h; rfl

/-- Casting a tensor along `h : n = m` intertwines the `GL_n(ℂ)^3` action. -/
theorem castCubeTensor_tensorAction {n m : ℕ} (h : n = m) (g : TensorGroup n)
    (T : CubeTensor n) :
    castCubeTensor h (tensorAction g T) = tensorAction (h ▸ g) (castCubeTensor h T) := by
  subst h; rfl

/-- Casting along `h : n = m` preserves tensor isomorphism. -/
theorem areTensorIso_castCubeTensor_iff {n m : ℕ} (h : n = m) (S T : CubeTensor n) :
    AreTensorIso (castCubeTensor h S) (castCubeTensor h T) ↔ AreTensorIso S T := by
  subst h; simp

/-! ### Algebraic-group stabilizer, Krull dimension, orbit dimension, and Lie algebra -/

/-- Coordinate Hopf algebra of `GL_n(ℂ)`. -/
noncomputable abbrev glOneHopfAlgebra (n : ℕ) : Type :=
  TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ n

/-- Coordinate Hopf algebra of `GL_n(ℂ) × GL_n(ℂ)`. -/
noncomputable abbrev glTwoHopfAlgebra (n : ℕ) : Type :=
  glOneHopfAlgebra n ⊗[ℂ] glOneHopfAlgebra n

/-- Coordinate Hopf algebra of `GL_n(ℂ)^3`. -/
noncomputable abbrev glThreeHopfAlgebra (n : ℕ) : Type :=
  glTwoHopfAlgebra n ⊗[ℂ] glOneHopfAlgebra n
theorem algebraFiniteType_glTwoHopfAlgebra (n : ℕ) :
    Algebra.FiniteType ℂ (glTwoHopfAlgebra n) :=
  TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct_finiteType
    (R := ℂ) (glOneHopfAlgebra n) (glOneHopfAlgebra n)
theorem algebraFiniteType_glThreeHopfAlgebra (n : ℕ) :
    Algebra.FiniteType ℂ (glThreeHopfAlgebra n) :=
  let _ := algebraFiniteType_glTwoHopfAlgebra n
  TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct_finiteType
    (R := ℂ) (glTwoHopfAlgebra n) (glOneHopfAlgebra n)

/-- Left coordinate bialgebra inclusion `𝒪(GL_n) → 𝒪(GL_n × GL_n)`. -/
noncomputable def glTwoInclLeft (n : ℕ) : glOneHopfAlgebra n →ₐc[ℂ] glTwoHopfAlgebra n :=
  TauCeti.Bialgebra.TensorProduct.includeLeft

/-- Right coordinate bialgebra inclusion `𝒪(GL_n) → 𝒪(GL_n × GL_n)`. -/
noncomputable def glTwoInclRight (n : ℕ) : glOneHopfAlgebra n →ₐc[ℂ] glTwoHopfAlgebra n :=
  TauCeti.Bialgebra.TensorProduct.includeRight
theorem glTwoInclLeft_def (n : ℕ) :
    glTwoInclLeft n = TauCeti.Bialgebra.TensorProduct.includeLeft
      (R := ℂ) (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n) := by rfl
theorem glTwoInclRight_def (n : ℕ) :
    glTwoInclRight n = TauCeti.Bialgebra.TensorProduct.includeRight
      (R := ℂ) (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n) := by rfl
@[simp, grind =] theorem glTwoInclLeft_apply {n : ℕ} (x : glOneHopfAlgebra n) :
    glTwoInclLeft n x = x ⊗ₜ[ℂ] (1 : glOneHopfAlgebra n) := by
  rw [glTwoInclLeft_def, TauCeti.Bialgebra.TensorProduct.includeLeft_apply]
@[simp, grind =] theorem glTwoInclRight_apply {n : ℕ} (x : glOneHopfAlgebra n) :
    glTwoInclRight n x = (1 : glOneHopfAlgebra n) ⊗ₜ[ℂ] x := by
  rw [glTwoInclRight_def, TauCeti.Bialgebra.TensorProduct.includeRight_apply]

/-- The three coordinate bialgebra inclusions `𝒪(GL_n) → 𝒪(GL_n^3)`. -/
noncomputable def glThreeIncl (n : ℕ) : Fin 3 → (glOneHopfAlgebra n →ₐc[ℂ] glThreeHopfAlgebra n)
  | ⟨0, _⟩ => (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
      (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).comp (glTwoInclLeft n)
  | ⟨1, _⟩ => (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
      (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).comp (glTwoInclRight n)
  | ⟨2, _⟩ => TauCeti.Bialgebra.TensorProduct.includeRight (R := ℂ)
      (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)
theorem glThreeIncl_zero_def (n : ℕ) :
    glThreeIncl n 0 = (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
      (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).comp (glTwoInclLeft n) := by rfl
theorem glThreeIncl_one_def (n : ℕ) :
    glThreeIncl n 1 = (TauCeti.Bialgebra.TensorProduct.includeLeft (R := ℂ)
      (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).comp (glTwoInclRight n) := by rfl
theorem glThreeIncl_two_def (n : ℕ) :
    glThreeIncl n 2 = TauCeti.Bialgebra.TensorProduct.includeRight (R := ℂ)
      (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n) := by rfl
@[simp, grind =] theorem glThreeIncl_zero_apply {n : ℕ} (x : glOneHopfAlgebra n) :
    glThreeIncl n 0 x = (x ⊗ₜ[ℂ] (1 : glOneHopfAlgebra n)) ⊗ₜ[ℂ] (1 : glOneHopfAlgebra n) := by
  rw [glThreeIncl_zero_def, BialgHom.comp_apply, glTwoInclLeft_apply,
    TauCeti.Bialgebra.TensorProduct.includeLeft_apply]
@[simp, grind =] theorem glThreeIncl_one_apply {n : ℕ} (x : glOneHopfAlgebra n) :
    glThreeIncl n 1 x = ((1 : glOneHopfAlgebra n) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] (1 : glOneHopfAlgebra n) := by
  rw [glThreeIncl_one_def, BialgHom.comp_apply, glTwoInclRight_apply,
    TauCeti.Bialgebra.TensorProduct.includeLeft_apply]
@[simp, grind =] theorem glThreeIncl_two_apply {n : ℕ} (x : glOneHopfAlgebra n) :
    glThreeIncl n 2 x =
      ((1 : glOneHopfAlgebra n) ⊗ₜ[ℂ] (1 : glOneHopfAlgebra n)) ⊗ₜ[ℂ] x := by
  rw [glThreeIncl_two_def, TauCeti.Bialgebra.TensorProduct.includeRight_apply]; rfl

/-- Identification of the `ℂ`-points of `glThreeHopfAlgebra n` with `TensorGroup n`. -/
noncomputable def glThreePointsEquiv (n : ℕ) :
    WithConv (glThreeHopfAlgebra n →ₐ[ℂ] ℂ) ≃* TensorGroup n :=
  let e12 := TauCeti.AffineGroup.Product.pointsMulEquiv
    (R := ℂ) (A := ℂ) (H₁ := glTwoHopfAlgebra n) (H₂ := glOneHopfAlgebra n)
  let e01 := TauCeti.AffineGroup.Product.pointsMulEquiv
    (R := ℂ) (A := ℂ) (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n)
  let eGL := TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n
  let ePair :
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) ×
        Matrix.GeneralLinearGroup (Fin n) ℂ ≃* TensorGroup n :=
    { toFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      invFun := fun g ↦ ((g 0, g 1), g 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun g ↦ by ext m; fin_cases m <;> rfl
      map_mul' := fun _ _ ↦ by ext m; fin_cases m <;> rfl }
  (e12.trans ((e01.trans (MulEquiv.prodCongr eGL eGL)).prodCongr eGL)).trans ePair
@[simp, grind =] theorem glThreePointsEquiv_apply {n : ℕ}
    (f : WithConv (glThreeHopfAlgebra n →ₐ[ℂ] ℂ)) (m : Fin 3) :
    glThreePointsEquiv n f m =
      TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n
        (BialgHom.mapDomain (glThreeIncl n m) f) := by
  fin_cases m
  · change TauCeti.GeneralLinear.pointsMulEquiv n (TauCeti.AffineGroup.Product.pointsMulEquiv
      (TauCeti.AffineGroup.Product.pointsMulEquiv f).1).1 = _
    simp [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, glThreeIncl_zero_def,
      glTwoInclLeft_def, BialgHom.mapDomain_comp]
  · change TauCeti.GeneralLinear.pointsMulEquiv n (TauCeti.AffineGroup.Product.pointsMulEquiv
      (TauCeti.AffineGroup.Product.pointsMulEquiv f).1).2 = _
    simp [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, glThreeIncl_one_def,
      glTwoInclRight_def, BialgHom.mapDomain_comp]
  · change TauCeti.GeneralLinear.pointsMulEquiv n
      (TauCeti.AffineGroup.Product.pointsMulEquiv f).2 = _
    simp [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, glThreeIncl_two_def]

/-- Canonical `ℂ`-linear equivalence `((ℂ^n ⊗ ℂ^n) ⊗ ℂ^n) ≃ₗ[ℂ] CubeTensor n`. -/
noncomputable def cubeTensorEquivTensor (n : ℕ) :
    (((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] CubeTensor n :=
  ((TensorProduct.assoc ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).trans
    (LinearEquiv.lTensor (Fin n → ℂ)
      (PiTensorProduct.finTwoEquiv ℂ (fun _ : Fin 2 ↦ Fin n → ℂ)).symm)).trans
    (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin 3 ↦ Fin n → ℂ))
theorem cubeTensorEquivTensor_def (n : ℕ) :
    cubeTensorEquivTensor n =
      ((TensorProduct.assoc ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).trans
        (LinearEquiv.lTensor (Fin n → ℂ)
          (PiTensorProduct.finTwoEquiv ℂ (fun _ : Fin 2 ↦ Fin n → ℂ)).symm)).trans
        (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin 3 ↦ Fin n → ℂ)) := by rfl
@[simp, grind =] theorem cubeTensorEquivTensor_tmul {n : ℕ} (v₀ v₁ v₂ : Fin n → ℂ) :
    cubeTensorEquivTensor n ((v₀ ⊗ₜ[ℂ] v₁) ⊗ₜ[ℂ] v₂) = ⨂ₜ[ℂ] m : Fin 3, ![v₀, v₁, v₂] m := by
  simp only [cubeTensorEquivTensor, LinearEquiv.trans_apply, TensorProduct.assoc_tmul,
    LinearEquiv.lTensor_tmul, PiTensorProduct.finTwoEquiv_symm_tmul,
    PiTensorProduct.finConsEquiv_tmul]
  congr 1
@[simp, grind =] theorem cubeTensorEquivTensor_symm_tprod {n : ℕ} (v : Fin 3 → Fin n → ℂ) :
    (cubeTensorEquivTensor n).symm (⨂ₜ[ℂ] m, v m) = (v 0 ⊗ₜ[ℂ] v 1) ⊗ₜ[ℂ] v 2 := by
  apply (cubeTensorEquivTensor n).injective
  rw [LinearEquiv.apply_symm_apply, cubeTensorEquivTensor_tmul]
  congr 1; funext m; fin_cases m <;> rfl

/-- Canonical right `glThreeHopfAlgebra n`-comodule structure on `CubeTensor n`. -/
@[instance_reducible]
noncomputable def cubeTensorComodule (n : ℕ) :
    TauCeti.Comodule ℂ (glThreeHopfAlgebra n) (CubeTensor n) :=
  let c₀ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 0)
  let c₁ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 1)
  let c₂ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 2)
  let c₀₁ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
    _ _ _ _ _ c₀ _ _ c₁
  let _ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n)
    ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂
  TauCeti.Comodule.Transport (cubeTensorEquivTensor n)
theorem cubeTensorComodule_def (n : ℕ) :
    cubeTensorComodule n =
      (let c₀ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 0)
       let c₁ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 1)
       let c₂ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 2)
       let c₀₁ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
         _ _ _ _ _ c₀ _ _ c₁
       let _ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n)
         ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂
       TauCeti.Comodule.Transport (cubeTensorEquivTensor n)) := by rfl
/-- Transporting a comodule along a linear equivalence intertwines the base-points
representation. -/
theorem basePointsRepresentation_transport {R H M N : Type*}
    [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid M] [Module R M]
    [TauCeti.Comodule R H M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N)
    (f : WithConv (H →ₐ[R] R)) (m : M) :
    (let _ : TauCeti.Comodule R H N := TauCeti.Comodule.Transport e
     TauCeti.Comodule.basePointsRepresentation (H := H) N f (e m)) =
      e (TauCeti.Comodule.basePointsRepresentation (H := H) M f m) := by
  let _ : TauCeti.Comodule R H N := TauCeti.Comodule.Transport e
  rw [TauCeti.Comodule.basePointsRepresentation_apply,
    TauCeti.Comodule.basePointsRepresentation_apply, TauCeti.Comodule.endOfPoint_tmul,
    TauCeti.Comodule.endOfPoint_tmul, one_smul, one_smul,
    TauCeti.Comodule.transport_coact_apply, LinearEquiv.symm_apply_apply]
  generalize TauCeti.Comodule.coact (R := R) (C := H) m = z
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

/-- On `ℂ`-points, corestricting the standard `GL_n(ℂ)` comodule along a bialgebra morphism `φ`
acts by left multiplication by the image matrix of `φ`. -/
theorem basePointsRepresentation_corestrict_gl {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (n : ℕ) (φ : glOneHopfAlgebra n →ₐc[ℂ] H) (f : WithConv (H →ₐ[ℂ] ℂ)) (w : Fin n → ℂ) :
    (let _ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n φ
     TauCeti.Comodule.basePointsRepresentation (H := H) (Fin n → ℂ) f w) =
      (TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n (BialgHom.mapDomain φ f) :
        Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by
  let _ := TauCeti.GeneralLinear.standardComodule ℂ n
  simpa only [TauCeti.GeneralLinear.basePointsRepresentation_eq_mulVec,
    TauCeti.GeneralLinear.pointsMulEquiv_apply] using congrArg (fun ψ ↦ ψ w)
    (TauCeti.Comodule.basePointsRepresentation_corestrict (R := ℂ) (M := Fin n → ℂ) φ f)

/-- On `ℂ`-points, `cubeTensorComodule n` agrees with `tensorAction`. -/
theorem basePointsRepresentation_cubeTensorComodule (n : ℕ)
    (f : WithConv (glThreeHopfAlgebra n →ₐ[ℂ] ℂ)) (T : CubeTensor n) :
    (let _ := cubeTensorComodule n
     TauCeti.Comodule.basePointsRepresentation (H := glThreeHopfAlgebra n) (CubeTensor n) f T) =
      tensorAction (glThreePointsEquiv n f) T := by
  let c₀ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 0)
  let c₁ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 1)
  let c₂ := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glThreeIncl n 2)
  let c₀₁ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
    _ _ _ _ _ c₀ _ _ c₁
  let c₀₁₂ := @TauCeti.Comodule.tensor ℂ (glThreeHopfAlgebra n)
    ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul, tensorAction_tprod]; congr 1
    have hrep : (⨂ₜ[ℂ] m, v m) = cubeTensorEquivTensor n ((v 0 ⊗ₜ[ℂ] v 1) ⊗ₜ[ℂ] v 2) := by
      rw [cubeTensorEquivTensor_tmul]; congr 1; funext m; fin_cases m <;> rfl
    rw [hrep]
    let _ := c₀₁₂
    have htr := basePointsRepresentation_transport (R := ℂ) (H := glThreeHopfAlgebra n)
      (cubeTensorEquivTensor n) f ((v 0 ⊗ₜ[ℂ] v 1) ⊗ₜ[ℂ] v 2)
    have h1 := @TauCeti.Comodule.basePointsRepresentation_tensor_tmul ℂ (glThreeHopfAlgebra n)
      ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (Fin n → ℂ) _ _ _ _ _ c₀₁ _ _ c₂ f (v 0 ⊗ₜ[ℂ] v 1) (v 2)
    have h2 := @TauCeti.Comodule.basePointsRepresentation_tensor_tmul ℂ (glThreeHopfAlgebra n)
      (Fin n → ℂ) (Fin n → ℂ) _ _ _ _ _ c₀ _ _ c₁ f (v 0) (v 1)
    rw [show cubeTensorComodule n = TauCeti.Comodule.Transport (cubeTensorEquivTensor n) from rfl,
      htr, h1, h2, basePointsRepresentation_corestrict_gl n (glThreeIncl n 0),
      basePointsRepresentation_corestrict_gl n (glThreeIncl n 1),
      basePointsRepresentation_corestrict_gl n (glThreeIncl n 2), cubeTensorEquivTensor_tmul]
    congr 1; funext m; fin_cases m <;> simp [glThreePointsEquiv_apply]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

section StabOrbitLie

variable {n : ℕ}

/-- Stabilizer Hopf ideal of `T : CubeTensor n` in `glThreeHopfAlgebra n`. -/
noncomputable def stabHopfIdeal (T : CubeTensor n) : TauCeti.HopfIdeal ℂ (glThreeHopfAlgebra n) :=
  let _ := cubeTensorComodule n
  TauCeti.Comodule.stabilizerHopfIdeal ℂ (glThreeHopfAlgebra n) T
theorem stabHopfIdeal_def (T : CubeTensor n) :
    stabHopfIdeal T = (let _ := cubeTensorComodule n
      TauCeti.Comodule.stabilizerHopfIdeal ℂ (glThreeHopfAlgebra n) T) := by rfl

/-- The `ℂ`-points of `𝒪(GL_n^3) / I(G_T)` correspond to `stabilizerSubgroup T`. -/
theorem mem_quotientPointsSubgroup_stabHopfIdeal_iff (T : CubeTensor n)
    (f : WithConv (glThreeHopfAlgebra n →ₐ[ℂ] ℂ)) :
    f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (CommHopfAlgCat.of ℂ (glThreeHopfAlgebra n)) (stabHopfIdeal T) (CommAlgCat.of ℂ ℂ) ↔
      glThreePointsEquiv n f ∈ stabilizerSubgroup T := by
  let _ := cubeTensorComodule n
  rw [stabHopfIdeal_def, TauCeti.Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff,
    basePointsRepresentation_cubeTensorComodule, mem_stabilizerSubgroup_iff]

/-- Algebraic-group stabilizer dimension `dim G_T` via Krull dimension of `𝒪(GL_n^3) / I(G_T)`. -/
noncomputable def stabDim (T : CubeTensor n) : ℕ :=
  ((ringKrullDim (glThreeHopfAlgebra n ⧸ (stabHopfIdeal T).toIdeal)).unbotD 0).toNat
theorem stabDim_def (T : CubeTensor n) : stabDim T =
    ((ringKrullDim (glThreeHopfAlgebra n ⧸ (stabHopfIdeal T).toIdeal)).unbotD 0).toNat := by rfl

/-- The Krull dimension of the coordinate ring of `G_T` equals `stabDim T`. -/
theorem ringKrullDim_quotient_stabHopfIdeal_eq (T : CubeTensor n) :
    ringKrullDim (glThreeHopfAlgebra n ⧸ (stabHopfIdeal T).toIdeal) =
      (stabDim T : WithBot ℕ∞) := by
  let _ := cubeTensorComodule n
  have _ : Algebra.FiniteType ℂ (glThreeHopfAlgebra n) := algebraFiniteType_glThreeHopfAlgebra n
  have h := TauCeti.Comodule.ringKrullDim_quotient_stabilizerHopfIdeal
    (k := ℂ) (H := glThreeHopfAlgebra n) (M := CubeTensor n) T
  change ringKrullDim (glThreeHopfAlgebra n ⧸ (stabHopfIdeal T).toIdeal) = _ at h
  rw [stabDim_def, h]; simp

/-- Orbit dimension `dim (G · T)`, defined as the Zariski topological Krull dimension of
`tensorOrbit T` in `Module.zariskiTopology ℂ (CubeTensor n)`. -/
noncomputable def orbitDim (T : CubeTensor n) : ℕ :=
  ((@topologicalKrullDim {S // S ∈ tensorOrbit T}
    (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (CubeTensor n)))).unbotD 0).toNat
theorem orbitDim_def (T : CubeTensor n) : orbitDim T =
    ((@topologicalKrullDim {S // S ∈ tensorOrbit T} (@instTopologicalSpaceSubtype _ _
      (Module.zariskiTopology ℂ (CubeTensor n)))).unbotD 0).toNat := by rfl

/-- The Zariski topological Krull dimension of `tensorOrbit T` equals `orbitDim T`. -/
theorem topologicalKrullDim_tensorOrbit_eq (T : CubeTensor n) :
    @topologicalKrullDim {S // S ∈ tensorOrbit T}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (CubeTensor n))) =
      (orbitDim T : WithBot ℕ∞) := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  let _ : TopologicalSpace ((Fin 3 → Fin n) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n)
  have _ : Nonempty (TopologicalSpace.IrreducibleCloseds {S // S ∈ tensorOrbit T}) :=
    ⟨⟨closure ({⟨T, self_mem_tensorOrbit T⟩} : Set {S // S ∈ tensorOrbit T}),
      isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hge : (0 : WithBot ℕ∞) ≤ topologicalKrullDim {S // S ∈ tensorOrbit T} :=
    Order.krullDim_nonneg
  have hlt_top : topologicalKrullDim {S // S ∈ tensorOrbit T} < ⊤ :=
    lt_of_le_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_eq
      (Module.isHomeomorph_zariski_of_linearEquiv
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n))).topologicalKrullDim_eq)
      (AlgebraicGeometry.topologicalKrullDim_affineZariski_lt_top (K := ℂ) (σ := Fin 3 → Fin n))
  rw [orbitDim_def]
  cases h : topologicalKrullDim {S // S ∈ tensorOrbit T} with
  | bot => rw [h] at hge; exact absurd hge (by decide)
  | coe a =>
    cases a with
    | top => rw [h] at hlt_top; exact absurd hlt_top (lt_irrefl _)
    | coe _ => simp
private lemma update_id_apply (m : Fin 3) (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (v : Fin 3 → Fin n → ℂ) :
    (fun k ↦ Function.update (fun _ : Fin 3 ↦ LinearMap.id) m L k (v k)) =
      Function.update v m (L (v m)) := by
  funext k; by_cases hkm : k = m <;> simp [hkm]
private noncomputable def modeActionLin (m : Fin 3) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CubeTensor n →ₗ[ℂ] CubeTensor n where
  toFun A := PiTensorProduct.map
    (Function.update (fun _ : Fin 3 ↦ (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
      m (Matrix.mulVecLin A))
  map_add' A B := by
    apply LinearMap.ext; intro T
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [LinearMap.add_apply, map_smul, PiTensorProduct.map_tprod, Matrix.mulVecLin_add]
      apply congrArg (r • ·)
      rw [update_id_apply, update_id_apply, update_id_apply]
      change (PiTensorProduct.tprod ℂ)
        (Function.update v m (Matrix.mulVecLin A (v m) + Matrix.mulVecLin B (v m))) = _
      exact (PiTensorProduct.tprod ℂ).map_update_add v m _ _
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]
  map_smul' c A := by
    apply LinearMap.ext; intro T
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [LinearMap.smul_apply, RingHom.id_apply, map_smul, PiTensorProduct.map_tprod]
      rw [update_id_apply, update_id_apply, show (c • Matrix.mulVecLin A) (v m) =
        c • Matrix.mulVecLin A (v m) from rfl, (PiTensorProduct.tprod ℂ).map_update_smul,
        RingHom.id_apply, smul_comm]
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.smul_apply, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]

/-- Infinitesimal action `(X, Y, Z) ↦ (X ⊗ I ⊗ I + I ⊗ Y ⊗ I + I ⊗ I ⊗ Z)` of `(ℂ^{n × n})^3`
on `CubeTensor n`. -/
noncomputable def infinitesimalAction :
    (Fin 3 → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] CubeTensor n →ₗ[ℂ] CubeTensor n :=
  ∑ m : Fin 3, (modeActionLin m).comp (LinearMap.proj m)
theorem infinitesimalAction_def (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    infinitesimalAction X =
      ∑ m : Fin 3, PiTensorProduct.map (Function.update
        (fun _ : Fin 3 ↦ (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
        m (Matrix.mulVecLin (X m))) := by
  simp [infinitesimalAction, modeActionLin]
@[simp, grind =] theorem infinitesimalAction_tprod (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (v : Fin 3 → Fin n → ℂ) :
    infinitesimalAction X (⨂ₜ[ℂ] m, v m) =
      (⨂ₜ[ℂ] m : Fin 3, ![X 0 *ᵥ v 0, v 1, v 2] m) +
        (⨂ₜ[ℂ] m : Fin 3, ![v 0, X 1 *ᵥ v 1, v 2] m) +
        (⨂ₜ[ℂ] m : Fin 3, ![v 0, v 1, X 2 *ᵥ v 2] m) := by
  rw [infinitesimalAction_def, LinearMap.sum_apply, Fin.sum_univ_three]
  simp only [PiTensorProduct.map_tprod]
  congr 1
  · congr 1 <;> (congr 1; funext m; fin_cases m <;> simp)
  · congr 1; funext m; fin_cases m <;> simp

/-- Coordinate formula for `infinitesimalAction X T`. -/
theorem tensorCoord_infinitesimalAction (X : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (infinitesimalAction X T) i j k =
      (∑ p : Fin n, X 0 i p * tensorCoord T p j k) +
        (∑ p : Fin n, X 1 j p * tensorCoord T i p k) +
        (∑ p : Fin n, X 2 k p * tensorCoord T i j p) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, infinitesimalAction_tprod, tensorCoord_smul, tensorCoord_add,
      tensorCoord_tprod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct, mul_add, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | add _ _ hx hy =>
    simp only [map_add, tensorCoord_add, hx, hy, mul_add, Finset.sum_add_distrib]; ring

/-- Stabilizer Lie algebra `𝔤_T = {X ∈ (ℂ^{n × n})^3 | infinitesimalAction X T = 0}`. -/
noncomputable def stabLie (T : CubeTensor n) :
    Submodule ℂ (Fin 3 → Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.ker (infinitesimalAction.flip T)
theorem stabLie_def (T : CubeTensor n) :
    stabLie T = LinearMap.ker (infinitesimalAction.flip T) := by rfl
@[simp, grind =] theorem mem_stabLie_iff {T : CubeTensor n}
    {X : Fin 3 → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ stabLie T ↔ infinitesimalAction X T = 0 := Iff.rfl

end StabOrbitLie

end Papers.arxiv_2609_17280
