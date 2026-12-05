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

public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# Matrix tuple stabilizers, rank profiles, and good bases

Left-right `GL_n(ℂ) × GL_n(ℂ)` action on tuples of `n × n` matrices, algebraic-group tuple
stabilizers and Krull dimension, infinitesimal action and stabilizer Lie algebra, column/row
spaces and prefix filtrations, rank profiles, good bases, and matrix-tuple max-rank, built on
Mathlib, TauCeti, and PaperLib under standard Lean axioms.

## Main declarations

* `MatrixTupleGroup`, `tupleAction`, `tupleStabilizerSubgroup`, `glTwoPointsEquiv`,
  `tupleEquivTensor`, `matrixTupleComodule`, `basePointsRepresentation_matrixTupleComodule`,
  `tupleStabHopfIdeal`, `mem_quotientPointsSubgroup_tupleStabHopfIdeal_iff`, `tupleStabDim`,
  `ringKrullDim_quotient_tupleStabHopfIdeal_eq`, `tupleInfinitesimalAction`, `tupleStabLie`.
* `colSpace`, `rowSpace`, `prefixColSpace`, `prefixRowSpace`, `range_mulVecLin_horizConcat`,
  `range_mulVecLin_vertConcat_transpose`, `rank_horizConcat`, `rank_vertConcat`, `colProfile`,
  `rowProfile`, `tensorColProfile`, `tensorRowProfile`, `IsInGoodBasis`, `tupleMaxRank`.

## Source correspondence

Formalizes the definitions in `arXiv:2609.17280v1`: Section 1.4 (`subsec:matrix-tuples`) and
Section 4 (`sec:profiles`).

-/

public section

open scoped TensorProduct Matrix
open WithConv

namespace Papers.arxiv_2609_17280

/-! ### Matrix tuple stabilizers and rank profiles -/

/-- The group `GL_n(ℂ) × GL_n(ℂ)` acting on tuples of `n × n` matrices. -/
abbrev MatrixTupleGroup (n : ℕ) : Type :=
  Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ

section MatrixTuples

variable {n d : ℕ}

/-- Left-right linear action `(P, Q) · (M_i) = (P M_i Qᵀ)` on matrix tuples. -/
noncomputable def tupleAction (g : MatrixTupleGroup n) :
    (Fin d → Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ] (Fin d → Matrix (Fin n) (Fin n) ℂ) where
  toFun M i := (g.1 : Matrix (Fin n) (Fin n) ℂ) * M i * (g.2 : Matrix (Fin n) (Fin n) ℂ)ᵀ
  map_add' _ _ := by ext i a b; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by ext i a b; simp
  invFun M i := ((g.1)⁻¹ : Matrix (Fin n) (Fin n) ℂ) * M i * ((g.2)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᵀ
  left_inv M := by
    ext i; simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]; simp [← Matrix.mul_assoc]
  right_inv M := by
    ext i; simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]; simp [← Matrix.mul_assoc]
@[simp, grind =] theorem tupleAction_apply (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (i : Fin d) : tupleAction g M i =
      (g.1 : Matrix (Fin n) (Fin n) ℂ) * M i * (g.2 : Matrix (Fin n) (Fin n) ℂ)ᵀ := by rfl
@[simp, grind =] theorem tupleAction_one :
    tupleAction (n := n) (d := d) (1 : MatrixTupleGroup n) =
      LinearEquiv.refl ℂ (Fin d → Matrix (Fin n) (Fin n) ℂ) := by ext M i a b; simp
@[simp, grind =] theorem tupleAction_mul (g h : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleAction (g * h) M = tupleAction g (tupleAction h M) := by
  ext i; simp only [tupleAction_apply, Prod.fst_mul, Prod.snd_mul, Units.val_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

/-- The rational stabilizer subgroup `G_{M_1, ..., M_d} ≤ GL_n(ℂ) × GL_n(ℂ)`. -/
noncomputable def tupleStabilizerSubgroup (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Subgroup (MatrixTupleGroup n) where
  carrier := {g | tupleAction g M = M}
  one_mem' := by simp
  mul_mem' := fun ha hb ↦ by change tupleAction (_ * _) M = M; rw [tupleAction_mul, hb, ha]
  inv_mem' := fun {g} ha ↦ by
    change tupleAction g⁻¹ M = M
    calc tupleAction g⁻¹ M = tupleAction g⁻¹ (tupleAction g M) := by rw [ha]
      _ = M := by rw [← tupleAction_mul, inv_mul_cancel, tupleAction_one]; rfl
@[simp, grind =] theorem mem_tupleStabilizerSubgroup_iff {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {g : MatrixTupleGroup n} :
    g ∈ tupleStabilizerSubgroup M ↔ ∀ i : Fin d,
      (g.1 : Matrix (Fin n) (Fin n) ℂ) * M i * (g.2 : Matrix (Fin n) (Fin n) ℂ)ᵀ = M i := by
  change tupleAction g M = M ↔ _; simp [funext_iff]

/-- Identification of the `ℂ`-points of `glTwoHopfAlgebra n` with `MatrixTupleGroup n`. -/
noncomputable def glTwoPointsEquiv (n : ℕ) :
    WithConv (glTwoHopfAlgebra n →ₐ[ℂ] ℂ) ≃* MatrixTupleGroup n :=
  (TauCeti.AffineGroup.Product.pointsMulEquiv
    (R := ℂ) (A := ℂ) (H₁ := glOneHopfAlgebra n) (H₂ := glOneHopfAlgebra n)).trans
    (MulEquiv.prodCongr
      (TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n)
      (TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n))
@[simp, grind =] theorem glTwoPointsEquiv_fst (f : WithConv (glTwoHopfAlgebra n →ₐ[ℂ] ℂ)) :
    (glTwoPointsEquiv n f).1 = TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n
      (BialgHom.mapDomain (glTwoInclLeft n) f) := by
  change TauCeti.GeneralLinear.pointsMulEquiv n
    (TauCeti.AffineGroup.Product.pointsMulEquiv f).1 = _
  simp [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, glTwoInclLeft_def]
@[simp, grind =] theorem glTwoPointsEquiv_snd (f : WithConv (glTwoHopfAlgebra n →ₐ[ℂ] ℂ)) :
    (glTwoPointsEquiv n f).2 = TauCeti.GeneralLinear.pointsMulEquiv (R := ℂ) (A := ℂ) n
      (BialgHom.mapDomain (glTwoInclRight n) f) := by
  change TauCeti.GeneralLinear.pointsMulEquiv n
    (TauCeti.AffineGroup.Product.pointsMulEquiv f).2 = _
  simp [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, glTwoInclRight_def]

/-- Canonical `ℂ`-linear equivalence `(ℂ^d ⊗ (ℂ^n ⊗ ℂ^n)) ≃ₗ[ℂ]
(Fin d → Matrix (Fin n) (Fin n) ℂ)` sending `w ⊗ (u ⊗ v)` to `k ↦ w k • vecMulVec u v`. -/
noncomputable def tupleEquivTensor (n d : ℕ) :
    ((Fin d → ℂ) ⊗[ℂ] ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ))) ≃ₗ[ℂ]
      (Fin d → Matrix (Fin n) (Fin n) ℂ) :=
  let b := ((Pi.basisFun ℂ (Fin d)).tensorProduct
    ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n))))
  let e : ((Fin d × (Fin n × Fin n)) → ℂ) ≃ₗ[ℂ] (Fin d → Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun f k ↦ Matrix.of fun i j ↦ f (k, i, j), map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, invFun := fun M p ↦ M p.1 p.2.1 p.2.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  b.equivFun.trans e
@[simp, grind =] theorem tupleEquivTensor_tmul (w : Fin d → ℂ) (u v : Fin n → ℂ)
    (k : Fin d) (i j : Fin n) :
    tupleEquivTensor n d (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v)) k i j = w k * u i * v j := by
  change (((Pi.basisFun ℂ (Fin d)).tensorProduct
    ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n)))).equivFun
      (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v))) (k, i, j) = w k * u i * v j
  rw [Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_repr,
    Pi.basisFun_repr, smul_eq_mul, smul_eq_mul]
  ring

/-- Right `glTwoHopfAlgebra n`-comodule structure on `Fin d → Matrix (Fin n) (Fin n) ℂ`
representing `(P, Q) · (M_k) = (P M_k Qᵀ)`. -/
@[instance_reducible]
noncomputable def matrixTupleComodule (n d : ℕ) :
    TauCeti.Comodule ℂ (glTwoHopfAlgebra n) (Fin d → Matrix (Fin n) (Fin n) ℂ) :=
  let cTriv := TauCeti.Comodule.trivial (R := ℂ) (C := glTwoHopfAlgebra n) (M := Fin d → ℂ)
  let cL := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclLeft n)
  let cR := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclRight n)
  let cLR := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
    _ _ _ _ _ cL _ _ cR
  let _ := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n)
    (Fin d → ℂ) ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) _ _ _ _ _ cTriv _ _ cLR
  TauCeti.Comodule.Transport (tupleEquivTensor n d)
theorem matrixTupleComodule_def (n d : ℕ) :
    matrixTupleComodule n d =
      (let cTriv := TauCeti.Comodule.trivial (R := ℂ) (C := glTwoHopfAlgebra n) (M := Fin d → ℂ)
       let cL := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclLeft n)
       let cR := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclRight n)
       let cLR := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
         _ _ _ _ _ cL _ _ cR
       let _ := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n)
         (Fin d → ℂ) ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) _ _ _ _ _ cTriv _ _ cLR
       TauCeti.Comodule.Transport (tupleEquivTensor n d)) := by rfl

/-- On `ℂ`-points, `matrixTupleComodule n d` agrees with `tupleAction`. -/
theorem basePointsRepresentation_matrixTupleComodule (n d : ℕ)
    (f : WithConv (glTwoHopfAlgebra n →ₐ[ℂ] ℂ)) (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    (let _ := matrixTupleComodule n d
     TauCeti.Comodule.basePointsRepresentation (H := glTwoHopfAlgebra n)
       (Fin d → Matrix (Fin n) (Fin n) ℂ) f M) = tupleAction (glTwoPointsEquiv n f) M := by
  let cTriv := TauCeti.Comodule.trivial (R := ℂ) (C := glTwoHopfAlgebra n) (M := Fin d → ℂ)
  let cL := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclLeft n)
  let cR := TauCeti.GeneralLinear.corestrictStandardComodule ℂ n (glTwoInclRight n)
  let cLR := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n) (Fin n → ℂ) (Fin n → ℂ)
    _ _ _ _ _ cL _ _ cR
  let cAll := @TauCeti.Comodule.tensor ℂ (glTwoHopfAlgebra n)
    (Fin d → ℂ) ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) _ _ _ _ _ cTriv _ _ cLR
  have hT (w : Fin d → ℂ) : (let _ := cTriv
      TauCeti.Comodule.basePointsRepresentation (H := glTwoHopfAlgebra n) (Fin d → ℂ) f w) = w :=
    @TauCeti.Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one ℂ (glTwoHopfAlgebra n)
      (Fin d → ℂ) _ _ _ _ _ cTriv w rfl f
  suffices h : ∀ z : (Fin d → ℂ) ⊗[ℂ] ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)),
      (let _ := matrixTupleComodule n d
       TauCeti.Comodule.basePointsRepresentation (H := glTwoHopfAlgebra n)
         (Fin d → Matrix (Fin n) (Fin n) ℂ) f (tupleEquivTensor n d z)) =
        tupleAction (glTwoPointsEquiv n f) (tupleEquivTensor n d z) from
    by simpa only [LinearEquiv.apply_symm_apply] using h ((tupleEquivTensor n d).symm M)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul w t =>
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      let _ := cAll
      have htr := basePointsRepresentation_transport (R := ℂ) (H := glTwoHopfAlgebra n)
        (tupleEquivTensor n d) f (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v))
      have h1 := @TauCeti.Comodule.basePointsRepresentation_tensor_tmul ℂ (glTwoHopfAlgebra n)
        (Fin d → ℂ) ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) _ _ _ _ _ cTriv _ _ cLR f w (u ⊗ₜ[ℂ] v)
      have h2 := @TauCeti.Comodule.basePointsRepresentation_tensor_tmul ℂ (glTwoHopfAlgebra n)
        (Fin n → ℂ) (Fin n → ℂ) _ _ _ _ _ cL _ _ cR f u v
      have hC : matrixTupleComodule n d = TauCeti.Comodule.Transport (tupleEquivTensor n d) := rfl
      rw [hC, htr, h1, h2, hT w, basePointsRepresentation_corestrict_gl n (glTwoInclLeft n),
        basePointsRepresentation_corestrict_gl n (glTwoInclRight n)]
      ext k i j
      simp only [tupleEquivTensor_tmul, tupleAction_apply, glTwoPointsEquiv_fst,
        glTwoPointsEquiv_snd, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
  | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

/-- Stabilizer Hopf ideal of a matrix tuple `M` in `glTwoHopfAlgebra n`. -/
noncomputable def tupleStabHopfIdeal (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.HopfIdeal ℂ (glTwoHopfAlgebra n) :=
  let _ := matrixTupleComodule n d
  TauCeti.Comodule.stabilizerHopfIdeal ℂ (glTwoHopfAlgebra n) M
theorem tupleStabHopfIdeal_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleStabHopfIdeal M = (let _ := matrixTupleComodule n d
      TauCeti.Comodule.stabilizerHopfIdeal ℂ (glTwoHopfAlgebra n) M) := by rfl

/-- The `ℂ`-points of `𝒪(GL_n × GL_n) / I(G_M)` correspond to `tupleStabilizerSubgroup M`. -/
theorem mem_quotientPointsSubgroup_tupleStabHopfIdeal_iff (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (f : WithConv (glTwoHopfAlgebra n →ₐ[ℂ] ℂ)) :
    f ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (CommHopfAlgCat.of ℂ (glTwoHopfAlgebra n)) (tupleStabHopfIdeal M) (CommAlgCat.of ℂ ℂ) ↔
      glTwoPointsEquiv n f ∈ tupleStabilizerSubgroup M := by
  let _ := matrixTupleComodule n d
  rw [tupleStabHopfIdeal_def, TauCeti.Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff,
    basePointsRepresentation_matrixTupleComodule]
  simp [mem_tupleStabilizerSubgroup_iff, funext_iff]

/-- Algebraic-group stabilizer dimension `dim G_{M_1, ..., M_d}` via Krull dimension of
`𝒪(GL_n × GL_n) / I(G_M)`. -/
noncomputable def tupleStabDim (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  ((ringKrullDim (glTwoHopfAlgebra n ⧸ (tupleStabHopfIdeal M).toIdeal)).unbotD 0).toNat
theorem tupleStabDim_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : tupleStabDim M =
    ((ringKrullDim (glTwoHopfAlgebra n ⧸ (tupleStabHopfIdeal M).toIdeal)).unbotD 0).toNat := by
  rfl

/-- The Krull dimension of the coordinate ring of the tuple stabilizer equals `tupleStabDim M`. -/
theorem ringKrullDim_quotient_tupleStabHopfIdeal_eq (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ringKrullDim (glTwoHopfAlgebra n ⧸ (tupleStabHopfIdeal M).toIdeal) =
      (tupleStabDim M : WithBot ℕ∞) := by
  let _ := matrixTupleComodule n d
  have _ : Algebra.FiniteType ℂ (glTwoHopfAlgebra n) := algebraFiniteType_glTwoHopfAlgebra n
  have h := TauCeti.Comodule.ringKrullDim_quotient_stabilizerHopfIdeal
    (k := ℂ) (H := glTwoHopfAlgebra n) (M := Fin d → Matrix (Fin n) (Fin n) ℂ) M
  change ringKrullDim (glTwoHopfAlgebra n ⧸ (tupleStabHopfIdeal M).toIdeal) = _ at h
  rw [tupleStabDim_def, h]; simp

/-- Infinitesimal left-right action `(X, Y) · (M_i) = (X M_i + M_i Yᵀ)`. -/
def tupleInfinitesimalAction :
    (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
      (Fin d → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] (Fin d → Matrix (Fin n) (Fin n) ℂ) where
  toFun XY :=
    { toFun := fun M i ↦ XY.1 * M i + M i * XY.2ᵀ
      map_add' := fun _ _ ↦ by ext i a b; simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun _ _ ↦ by ext i a b; simp; ring }
  map_add' _ _ := by
    apply LinearMap.ext; intro M; ext i a b; simp [Matrix.add_mul, Matrix.mul_add]; ring
  map_smul' _ _ := by apply LinearMap.ext; intro M; ext i a b; simp; ring
@[simp, grind =] theorem tupleInfinitesimalAction_apply
    (XY : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (i : Fin d) :
    tupleInfinitesimalAction XY M i = XY.1 * M i + M i * XY.2ᵀ := by rfl

/-- Stabilizer Lie algebra `{(X, Y) | ∀ i, X M_i + M_i Yᵀ = 0}` of a matrix tuple `M`. -/
def tupleStabLie (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.ker (tupleInfinitesimalAction.flip M)
theorem tupleStabLie_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleStabLie M = LinearMap.ker (tupleInfinitesimalAction.flip M) := by rfl
@[simp, grind =] theorem mem_tupleStabLie_iff {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {XY : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ} :
    XY ∈ tupleStabLie M ↔ ∀ i : Fin d, XY.1 * M i + M i * XY.2ᵀ = 0 := by
  change tupleInfinitesimalAction XY M = 0 ↔ _; simp [funext_iff]

/-- Column space `col(A) = im(A)` of a square matrix `A`. -/
def colSpace (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- Row space `row(A) = im(Aᵀ)` of a square matrix `A`. -/
def rowSpace (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.range (Matrix.mulVecLin Aᵀ)
theorem colSpace_def (A : Matrix (Fin n) (Fin n) ℂ) :
    colSpace A = LinearMap.range (Matrix.mulVecLin A) := by rfl
theorem rowSpace_def (A : Matrix (Fin n) (Fin n) ℂ) :
    rowSpace A = LinearMap.range (Matrix.mulVecLin Aᵀ) := by rfl
theorem rowSpace_eq_colSpace_transpose (A : Matrix (Fin n) (Fin n) ℂ) :
    rowSpace A = colSpace Aᵀ := by rfl
@[simp] theorem finrank_colSpace (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (colSpace A) = A.rank := by rfl
@[simp] theorem finrank_rowSpace (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (rowSpace A) = A.rank := by
  rw [rowSpace_def, ← Matrix.rank, Matrix.rank_transpose]

/-- Prefix column-space sum `U_k = ∑_{i < k} col(M_i)`. -/
def prefixColSpace (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ (i : Fin d) (_ : (i : ℕ) < k), colSpace (M i)

/-- Prefix row-space sum `V_k = ∑_{i < k} row(M_i)`. -/
def prefixRowSpace (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ (i : Fin d) (_ : (i : ℕ) < k), rowSpace (M i)
theorem prefixColSpace_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    prefixColSpace M k = ⨆ (i : Fin d) (_ : (i : ℕ) < k), colSpace (M i) := by rfl
theorem prefixRowSpace_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    prefixRowSpace M k = ⨆ (i : Fin d) (_ : (i : ℕ) < k), rowSpace (M i) := by rfl
theorem prefixRowSpace_eq_prefixColSpace_transpose (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) : prefixRowSpace M k = prefixColSpace (fun i ↦ (M i)ᵀ) k := by rfl
@[simp, grind =] theorem prefixColSpace_zero (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    prefixColSpace M 0 = ⊥ := by simp [prefixColSpace]
@[simp, grind =] theorem prefixRowSpace_zero (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    prefixRowSpace M 0 = ⊥ := by simp [prefixRowSpace]
theorem prefixColSpace_succ (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    prefixColSpace M (k.1 + 1) = prefixColSpace M k.1 ⊔ colSpace (M k) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_sup_of_le_left (le_iSup₂_of_le i hlt le_rfl)
    · exact (Fin.ext heq : i = k) ▸ le_sup_right
  · exact sup_le (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Nat.lt_succ_of_lt hi) le_rfl)
      (le_iSup₂_of_le k (Nat.lt_succ_self _) le_rfl)
theorem prefixRowSpace_succ (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    prefixRowSpace M (k.1 + 1) = prefixRowSpace M k.1 ⊔ rowSpace (M k) :=
  prefixColSpace_succ (fun i ↦ (M i)ᵀ) k
theorem prefixColSpace_mono (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Monotone (prefixColSpace M) := fun _ _ h ↦
  iSup₂_le fun i hi ↦ le_iSup₂_of_le i (lt_of_lt_of_le hi h) le_rfl
theorem prefixRowSpace_mono (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Monotone (prefixRowSpace M) := prefixColSpace_mono (fun i ↦ (M i)ᵀ)
theorem prefixColSpace_eq_iSup_of_le (M : Fin d → Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : d ≤ k) :
    prefixColSpace M k = ⨆ i : Fin d, colSpace (M i) :=
  le_antisymm (iSup₂_le fun i _ ↦ le_iSup (fun j ↦ colSpace (M j)) i)
    (iSup_le fun i ↦ le_iSup₂_of_le i (lt_of_lt_of_le i.2 hk) le_rfl)
theorem prefixRowSpace_eq_iSup_of_le (M : Fin d → Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : d ≤ k) :
    prefixRowSpace M k = ⨆ i : Fin d, rowSpace (M i) :=
  prefixColSpace_eq_iSup_of_le (fun i ↦ (M i)ᵀ) hk

/-- The column space of `horizConcat M` equals the sum of column spaces of the `M_i`. -/
theorem range_mulVecLin_horizConcat (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.range (Matrix.mulVecLin (horizConcat M)) = ⨆ i : Fin d, colSpace (M i) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hsum : Matrix.mulVecLin (horizConcat M) v =
        ∑ k : Fin d, Matrix.mulVecLin (M k) (fun j ↦ v (k, j)) := by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k ⟨fun j ↦ v (k, j), rfl⟩
  · refine iSup_le fun k ↦ ?_; rintro _ ⟨w, rfl⟩
    refine ⟨fun p ↦ if p.1 = k then w p.2 else 0, ?_⟩; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, horizConcat_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp
    · intro k' _ hk'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk']

/-- The row space of `vertConcat M` equals the sum of row spaces of the `M_i`. -/
theorem range_mulVecLin_vertConcat_transpose (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.range (Matrix.mulVecLin (vertConcat M)ᵀ) = ⨆ i : Fin d, rowSpace (M i) := by
  have htr : (vertConcat M)ᵀ = horizConcat (fun i ↦ (M i)ᵀ) := by ext i p; simp
  rw [htr, range_mulVecLin_horizConcat]; rfl
theorem rank_horizConcat (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : (horizConcat M).rank =
    Module.finrank ℂ (⨆ i : Fin d, colSpace (M i) : Submodule ℂ (Fin n → ℂ)) := by
  rw [Matrix.rank, range_mulVecLin_horizConcat]
theorem rank_vertConcat (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : (vertConcat M).rank =
    Module.finrank ℂ (⨆ i : Fin d, rowSpace (M i) : Submodule ℂ (Fin n → ℂ)) := by
  rw [← Matrix.rank_transpose, Matrix.rank, range_mulVecLin_vertConcat_transpose]

/-- Column rank profile `c_k = dim U_{k+1} - dim U_k` of a matrix tuple `M`. -/
noncomputable def colProfile (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) : ℕ :=
  Module.finrank ℂ (prefixColSpace M (k.1 + 1)) - Module.finrank ℂ (prefixColSpace M k.1)

/-- Row rank profile `r_k = dim V_{k+1} - dim V_k` of a matrix tuple `M`. -/
noncomputable def rowProfile (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) : ℕ :=
  Module.finrank ℂ (prefixRowSpace M (k.1 + 1)) - Module.finrank ℂ (prefixRowSpace M k.1)
theorem colProfile_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) : colProfile M k =
    Module.finrank ℂ (prefixColSpace M (k.1 + 1)) - Module.finrank ℂ (prefixColSpace M k.1) := by
  rfl
theorem rowProfile_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) : rowProfile M k =
    Module.finrank ℂ (prefixRowSpace M (k.1 + 1)) - Module.finrank ℂ (prefixRowSpace M k.1) := by
  rfl
@[simp, grind =] theorem colProfile_zero (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : 0 < d) :
    colProfile M ⟨0, hd⟩ = (M ⟨0, hd⟩).rank := by
  rw [colProfile_def, prefixColSpace_succ, prefixColSpace_zero, bot_sup_eq, finrank_bot,
    Nat.sub_zero, finrank_colSpace]
@[simp, grind =] theorem rowProfile_zero (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : 0 < d) :
    rowProfile M ⟨0, hd⟩ = (M ⟨0, hd⟩).rank := by
  rw [rowProfile_def, prefixRowSpace_succ, prefixRowSpace_zero, bot_sup_eq, finrank_bot,
    Nat.sub_zero, finrank_rowSpace]

/-- Column profile of a tensor `T : CubeTensor n` (with respect to direction-2 slices). -/
noncomputable def tensorColProfile (T : CubeTensor n) : Fin n → ℕ := colProfile (slice 2 T)

/-- Row profile of a tensor `T : CubeTensor n` (with respect to direction-2 slices). -/
noncomputable def tensorRowProfile (T : CubeTensor n) : Fin n → ℕ := rowProfile (slice 2 T)
theorem tensorColProfile_def (T : CubeTensor n) :
    tensorColProfile T = colProfile (slice 2 T) := by rfl
theorem tensorRowProfile_def (T : CubeTensor n) :
    tensorRowProfile T = rowProfile (slice 2 T) := by rfl
@[simp, grind =] theorem tensorColProfile_apply (T : CubeTensor n) (k : Fin n) :
    tensorColProfile T k = colProfile (slice 2 T) k := by rfl
@[simp, grind =] theorem tensorRowProfile_apply (T : CubeTensor n) (k : Fin n) :
    tensorRowProfile T k = rowProfile (slice 2 T) k := by rfl

/-- Predicate expressing that `T : CubeTensor n` is in a good basis: its column and row profiles
are non-increasing and (when `0 < n`) both start at `maxRank 2 T`. -/
def IsInGoodBasis (T : CubeTensor n) : Prop :=
  Antitone (tensorColProfile T) ∧ Antitone (tensorRowProfile T) ∧ ∀ hn : 0 < n,
    tensorColProfile T ⟨0, hn⟩ = maxRank 2 T ∧ tensorRowProfile T ⟨0, hn⟩ = maxRank 2 T
@[grind =] theorem isInGoodBasis_iff {T : CubeTensor n} : IsInGoodBasis T ↔
    Antitone (tensorColProfile T) ∧ Antitone (tensorRowProfile T) ∧ ∀ hn : 0 < n,
      tensorColProfile T ⟨0, hn⟩ = maxRank 2 T ∧ tensorRowProfile T ⟨0, hn⟩ = maxRank 2 T :=
  Iff.rfl

/-- The max-rank `max { rk A | A ∈ span(M_0, ..., M_{d-1}) }` of a matrix tuple `M`. -/
noncomputable def tupleMaxRank (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  sSup ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
    (Submodule.span ℂ (Set.range M) : Set (Matrix (Fin n) (Fin n) ℂ)))
theorem tupleMaxRank_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : tupleMaxRank M =
    sSup ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
      (Submodule.span ℂ (Set.range M) : Set (Matrix (Fin n) (Fin n) ℂ))) := by rfl
private lemma bddAbove_rank_span (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    BddAbove ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
      (Submodule.span ℂ (Set.range M) : Set (Matrix (Fin n) (Fin n) ℂ))) :=
  ⟨n, by rintro _ ⟨A, _, rfl⟩; exact Matrix.rank_le_height A⟩
private lemma nonempty_rank_span (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ((Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
      (Submodule.span ℂ (Set.range M) : Set (Matrix (Fin n) (Fin n) ℂ))).Nonempty :=
  ⟨0, 0, Submodule.zero_mem _, Matrix.rank_zero⟩
theorem rank_le_tupleMaxRank {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ Submodule.span ℂ (Set.range M)) :
    A.rank ≤ tupleMaxRank M :=
  le_csSup (bddAbove_rank_span M) ⟨A, hA, rfl⟩
theorem tupleMaxRank_le (M : Fin d → Matrix (Fin n) (Fin n) ℂ) : tupleMaxRank M ≤ n :=
  csSup_le (nonempty_rank_span M) fun _ ⟨A, _, hA⟩ ↦ hA ▸ Matrix.rank_le_height A
theorem exists_mem_span_rank_eq_tupleMaxRank (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ A ∈ Submodule.span ℂ (Set.range M), A.rank = tupleMaxRank M := by
  simpa only [Set.mem_image, SetLike.mem_coe, ← tupleMaxRank_def] using
    Nat.sSup_mem (nonempty_rank_span M) (bddAbove_rank_span M)
theorem tupleMaxRank_slice (m : Fin 3) (T : CubeTensor n) :
    tupleMaxRank (slice m T) = maxRank m T := by
  rw [tupleMaxRank_def, maxRank_def, sliceSpan_def]
@[simp, grind =] theorem tupleMaxRank_slice_two (T : CubeTensor n) :
    tupleMaxRank (slice 2 T) = maxRank 2 T :=
  tupleMaxRank_slice 2 T

end MatrixTuples

end Papers.arxiv_2609_17280
