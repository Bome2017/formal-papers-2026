module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "From Matrices to
   Morphisms II: Examples of Computational Categories in MATLAB and Octave", arXiv:2609.04982,
   https://arxiv.org/abs/2609.04982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2609_04982.ComputationalCategories
public import Papers.arxiv_2609_04982.MatrixCategories

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Computational Category Examples (`FinSet`, `Vect^{fd}`, `Idx + ∞`, and Quaternionic Subsets)

Formalizes the concrete examples of Section 4 and Section 5 of Nelson Martins-Ferreira,
*From Matrices to Morphisms II: Examples of Computational Categories in MATLAB and Octave*
(`arXiv:2609.04982v1`, lines 711–1043):
1. Example 4.1 (`FintypeCat.{0}` and `Idx`);
2. Example 4.2 (`FGModuleCat K` and `M1Obj K`);
3. Example 4.4 (`Idx + ∞`, `Aut (∞ + m) ≃* GL_m(K)`, and equivalence with `FinVecObj K`);
4. Section 5 (subsets of `ℍ[ℝ]`, embedding `Fin(C) ⥤ RowsObj ℝ`, `Rep(C) ≌ Idx`, and hom-sets
   of `Rep(C, ℍ)`).

## Main declarations

- `Papers.arxiv_2609_04982.finSetEmb`, `Papers.arxiv_2609_04982.repFinSetEquivIdx`,
  `Papers.arxiv_2609_04982.repFinSetEquivFintypeCat`: finite-set representative equivalences.
- `Papers.arxiv_2609_04982.vectFdEmb`, `Papers.arxiv_2609_04982.repVectFdEquivM1`,
  `Papers.arxiv_2609_04982.m1EquivFGModuleCat`: finite-dimensional vector-space equivalences.
- `Papers.arxiv_2609_04982.IdxInfObj`, `Papers.arxiv_2609_04982.FinVecObj`,
  `Papers.arxiv_2609_04982.idxInfEquivFinVec`,
  `Papers.arxiv_2609_04982.IdxInfObj.autVecMulEquiv`: mixed category `Idx + ∞`.
- `Papers.arxiv_2609_04982.QuatSubsetCat`, `Papers.arxiv_2609_04982.quatEmb`,
  `Papers.arxiv_2609_04982.quatV_nonfinite`, `Papers.arxiv_2609_04982.repQuatEquivIdx`,
  `Papers.arxiv_2609_04982.finQuatToRows`,
  `Papers.arxiv_2609_04982.repQuatWithHomFinInfEquivMatrix`,
  `Papers.arxiv_2609_04982.repQuatWithAutInfMulEquiv`: quaternionic representative categories.

## Source correspondence

- `matrix2morphismII.tex`, Examples 4.1–4.2 (lines 711–739),
  Example 4.4 ("Finite Sets and Vector Spaces", lines 748–878), and Section 5 (lines 884–1043).

## Formalization Notes

None (see `ComputationalCategories.lean` for the general `SeparatesDimensions` condition).
-/

public section

namespace Papers.arxiv_2609_04982

open CategoryTheory
open scoped Matrix Quaternion

universe u

/-! ### 1. Examples 4.1 & 4.2: Finite Sets and Finite-Dimensional Vector Spaces -/

section Examples41_42

/-- Example 4.1 (`matrix2morphismII.tex`, lines 711–724): `n ↦ Fin n` in `FintypeCat.{0}`. -/
abbrev finSetEmb (n : ℕ) : FintypeCat.{0} := FintypeCat.of (Fin n)

theorem separatesDimensions_finSetEmb : SeparatesDimensions finSetEmb := fun _ _ ⟨e⟩ => by
  simpa using Fintype.card_congr
    ⟨e.hom, e.inv, FintypeCat.hom_inv_id_apply e, FintypeCat.inv_hom_id_apply e⟩

theorem isComputationalOfFiniteType_finSetEmb : IsComputationalOfFiniteType finSetEmb := by
  refine ⟨separatesDimensions_finSetEmb, fun X => ?_⟩
  let _ : Fintype X := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  exact ⟨Fintype.card X, ⟨⟨FintypeCat.homMk e, FintypeCat.homMk e.symm,
    FintypeCat.hom_ext _ _ e.symm_apply_apply, FintypeCat.hom_ext _ _ e.apply_symm_apply⟩⟩⟩

/-- Functor `Rep(Ens_f) ⥤ Idx` identifying morphisms `Fin n ⟶ Fin m` with indexing vectors. -/
@[expose] def repFinSetToIdx : RepCatObj finSetEmb ⥤ Idx where
  obj a := Idx.mk a.dim
  map {a b} f := Idx.hom
    (fun i => (f : FintypeCat.of (Fin a.dim) ⟶ FintypeCat.of (Fin b.dim)).hom i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse functor `Idx ⥤ Rep(Ens_f)`. -/
@[expose] def idxToRepFinSet : Idx ⥤ RepCatObj finSetEmb where
  obj X := RepCatObj.of X.len
  map u := FintypeCat.homMk (Idx.toFun u)
  map_id _ := FintypeCat.hom_ext _ _ (fun _ => rfl)
  map_comp _ _ := FintypeCat.hom_ext _ _ (fun _ => rfl)

theorem repFinSetToIdx_comp_idxToRepFinSet :
    repFinSetToIdx ⋙ idxToRepFinSet = 𝟭 (RepCatObj finSetEmb) :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (by apply FintypeCat.hom_ext; intro _; rfl)

theorem idxToRepFinSet_comp_repFinSetToIdx :
    idxToRepFinSet ⋙ repFinSetToIdx = 𝟭 Idx :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (by apply Idx.hom_ext; intro _; rfl)

/-- Strict equivalence `Rep(Ens_f) ≌ Idx` (`matrix2morphismII.tex`, line 723). -/
def repFinSetEquivIdx : RepCatObj finSetEmb ≌ Idx :=
  CategoryTheory.Equivalence.mk repFinSetToIdx idxToRepFinSet
    (eqToIso repFinSetToIdx_comp_idxToRepFinSet).symm
    (eqToIso idxToRepFinSet_comp_repFinSetToIdx)

/-- Equivalence `Rep(Ens_f) ≌ FintypeCat.{0}`. -/
noncomputable def repFinSetEquivFintypeCat : RepCatObj finSetEmb ≌ FintypeCat.{0} :=
  equivOfComputationalOfFiniteType isComputationalOfFiniteType_finSetEmb

/-- Example 4.2 (`matrix2morphismII.tex`, lines 726–739): `n ↦ K^n` in `FGModuleCat.{u} K`. -/
abbrev vectFdEmb (K : Type u) [Field K] (n : ℕ) : FGModuleCat.{u} K :=
  FGModuleCat.of K (Fin n → K)

theorem separatesDimensions_vectFdEmb (K : Type u) [Field K] :
    SeparatesDimensions (vectFdEmb K) := by
  intro n m ⟨e⟩
  let eLin : (Fin n → K) ≃ₗ[K] (Fin m → K) :=
    { toLinearMap := e.hom.hom.hom, invFun := e.inv.hom.hom,
      left_inv := fun v => congrArg (fun f : vectFdEmb K n ⟶ vectFdEmb K n => f.hom.hom v)
        e.hom_inv_id,
      right_inv := fun v => congrArg (fun f : vectFdEmb K m ⟶ vectFdEmb K m => f.hom.hom v)
        e.inv_hom_id }
  simpa [Module.finrank_fin_fun] using eLin.finrank_eq

theorem isComputationalOfFiniteType_vectFdEmb (K : Type u) [Field K] :
    IsComputationalOfFiniteType (vectFdEmb K) := by
  refine ⟨separatesDimensions_vectFdEmb K, fun V => ?_⟩
  let e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V := (Module.finBasis K V).equivFun.symm
  exact ⟨Module.finrank K V, ⟨⟨FGModuleCat.ofHom e.toLinearMap,
    FGModuleCat.ofHom e.symm.toLinearMap,
    FGModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply),
    FGModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply)⟩⟩⟩

/-- Functor `Rep(Vect^{fd}_K) ⥤ M1Obj K` sending a linear map `K^n →ₗ K^m` to its matrix. -/
@[expose] def repVectFdToM1 (K : Type u) [Field K] : RepCatObj (vectFdEmb K) ⥤ M1Obj K where
  obj a := M1Obj.of a.dim
  map f := M1Obj.ofMatrix (LinearMap.toMatrix' f.hom.hom)
  map_id a := by
    change LinearMap.toMatrix' (LinearMap.id : (Fin a.dim → K) →ₗ[K] Fin a.dim → K) = 1
    exact LinearMap.toMatrix'_id
  map_comp f g := by
    change LinearMap.toMatrix' (g.hom.hom.comp f.hom.hom) =
      LinearMap.toMatrix' g.hom.hom * LinearMap.toMatrix' f.hom.hom
    exact LinearMap.toMatrix'_comp g.hom.hom f.hom.hom

/-- Inverse functor `M1Obj K ⥤ Rep(Vect^{fd}_K)` sending a matrix to left multiplication. -/
@[expose] def m1ToRepVectFd (K : Type u) [Field K] : M1Obj K ⥤ RepCatObj (vectFdEmb K) where
  obj X := RepCatObj.of X.dim
  map A := FGModuleCat.ofHom (Matrix.toLin' (M1Obj.toMatrix A))
  map_id _ := FGModuleCat.hom_ext Matrix.toLin'_one
  map_comp A B := FGModuleCat.hom_ext (Matrix.toLin'_mul (M1Obj.toMatrix B) (M1Obj.toMatrix A))

theorem repVectFdToM1_comp_m1ToRepVectFd (K : Type u) [Field K] :
    repVectFdToM1 K ⋙ m1ToRepVectFd K = 𝟭 (RepCatObj (vectFdEmb K)) :=
  Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (FGModuleCat.hom_ext (Matrix.toLin'_toMatrix' f.hom.hom))

theorem m1ToRepVectFd_comp_repVectFdToM1 (K : Type u) [Field K] :
    m1ToRepVectFd K ⋙ repVectFdToM1 K = 𝟭 (M1Obj K) :=
  Functor.hext (fun _ => rfl) fun _ _ A =>
    heq_of_eq (LinearMap.toMatrix'_toLin' (M1Obj.toMatrix A))

/-- Strict equivalence `Rep(Vect^{fd}_K) ≌ M1Obj K` (`matrix2morphismII.tex`, line 738). -/
def repVectFdEquivM1 (K : Type u) [Field K] : RepCatObj (vectFdEmb K) ≌ M1Obj K :=
  CategoryTheory.Equivalence.mk (repVectFdToM1 K) (m1ToRepVectFd K)
    (eqToIso (repVectFdToM1_comp_m1ToRepVectFd K)).symm
    (eqToIso (m1ToRepVectFd_comp_repVectFdToM1 K))

/-- Equivalence `M1Obj K ≌ FGModuleCat.{u} K`. -/
noncomputable def m1EquivFGModuleCat (K : Type u) [Field K] : M1Obj K ≌ FGModuleCat.{u} K :=
  (repVectFdEquivM1 K).symm.trans
    (equivOfComputationalOfFiniteType (isComputationalOfFiniteType_vectFdEmb K))

end Examples41_42

/-! ### 2. Example 4.4: The Mixed Category `Idx + ∞` -/

section IdxPlusInfty

/-- Objects of `Idx + ∞` over `K` (`matrix2morphismII.tex`, lines 771–808): finite cardinalities
`fin n` and canonical vector spaces `vec m` representing `∞ + m` (i.e. `K^m`). -/
inductive IdxInfObj (K : Type u) : Type
  | fin (n : ℕ)
  | vec (m : ℕ)

namespace IdxInfObj
section CommSemiring
variable {K : Type u} [CommSemiring K]

/-- Morphisms in `Idx + ∞`: indexing vectors `n → p`, row matrices `n × m` for `n → ∞ + m`, empty
from `∞ + m` to `p`, and invertible matrices `GL_m(K)` for `∞ + m → ∞ + m`. -/
abbrev Hom : IdxInfObj K → IdxInfObj K → Type u
  | fin n, fin p => ULift.{u} (Fin n → Fin p)
  | fin n, vec m => Matrix (Fin n) (Fin m) K
  | vec _, fin _ => PEmpty.{u + 1}
  | vec m, vec p => { _A : Matrix.GeneralLinearGroup (Fin m) K // m = p }

/-- Identity morphism in `Idx + ∞`. -/
abbrev idHom : (X : IdxInfObj K) → Hom X X
  | fin _ => ULift.up id
  | vec _ => ⟨1, rfl⟩

/-- Composition in `Idx + ∞`: row selection `F ∘ u = F(u, :)`, transposed right action
`A ∘ F = F Aᵀ`, and matrix multiplication `B ∘ A = B * A`. -/
abbrev compHom : {X Y Z : IdxInfObj K} → Hom X Y → Hom Y Z → Hom X Z
  | fin _, fin _, fin _, u, v => ULift.up (v.down ∘ u.down)
  | fin _, fin _, vec _, u, F => F.submatrix u.down id
  | fin _, vec _, fin _, _, g => PEmpty.elim g
  | fin _, vec _, vec _, F, ⟨A, hmp⟩ => by subst hmp; exact F * A.valᵀ
  | vec _, fin _, _, f, _ => PEmpty.elim f
  | vec _, vec _, fin _, _, g => PEmpty.elim g
  | vec _, vec _, vec _, ⟨A, hmp⟩, ⟨B, hpq⟩ => by subst hmp; exact ⟨B * A, hpq⟩

instance instCategory : Category.{u, 0} (IdxInfObj K) where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp {X Y} f := by
    cases X <;> cases Y
    · rfl
    · ext i j; rfl
    · exact PEmpty.elim f
    · rcases f with ⟨A, rfl⟩; exact Subtype.ext (mul_one A)
  comp_id {X Y} f := by
    cases X <;> cases Y
    · rfl
    · change f * (1 : Matrix _ _ K)ᵀ = f; rw [Matrix.transpose_one, Matrix.mul_one]
    · exact PEmpty.elim f
    · rcases f with ⟨A, rfl⟩; exact Subtype.ext (one_mul A)
  assoc {X Y Z W} f g h := by
    cases X <;> cases Y <;> cases Z <;> cases W <;>
      try first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
    · rcases h with ⟨A, rfl⟩; ext i j; simp [Matrix.mul_apply]
    · rcases g with ⟨A, rfl⟩; rcases h with ⟨B, rfl⟩
      change (f * A.valᵀ) * B.valᵀ = f * (B * A).valᵀ
      rw [Matrix.mul_assoc, Units.val_mul, Matrix.transpose_mul]
    · rcases f with ⟨A, rfl⟩; rcases g with ⟨B, rfl⟩; rcases h with ⟨C, rfl⟩
      exact Subtype.ext (mul_assoc C B A).symm

/-- Explicit row-selection law `u ≫ F = F.submatrix u.down id` (`F ∘ u = F(u, :)`). -/
theorem comp_fin_vec {p n m : ℕ} (u : fin (K := K) p ⟶ fin n) (F : fin (K := K) n ⟶ vec m) :
    u ≫ F = F.submatrix u.down id := rfl

/-- Explicit automorphism action law `F ≫ ⟨A, rfl⟩ = F * Aᵀ` (`A ∘ F = F A'`). -/
theorem comp_vec_action {n m : ℕ} (F : Matrix (Fin n) (Fin m) K)
    (A : Matrix.GeneralLinearGroup (Fin m) K) :
    CategoryStruct.comp (X := fin (K := K) n) (Y := vec m) (Z := vec m) F ⟨A, rfl⟩ =
      F * A.valᵀ := rfl

/-- Explicit group isomorphism `Aut (vec m) ≃* GL_m(K)` (`matrix2morphismII.tex`, lines 826–830). -/
def autVecMulEquiv (m : ℕ) :
    Aut (vec (K := K) m) ≃* Matrix.GeneralLinearGroup (Fin m) K where
  toFun e := e.asIso.hom.val
  invFun A := Aut.of
    ⟨⟨A, rfl⟩, ⟨A⁻¹, rfl⟩, Subtype.ext (inv_mul_cancel A), Subtype.ext (mul_inv_cancel A)⟩
  left_inv _ := by ext; exact Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end CommSemiring
end IdxInfObj

/-- Concrete category corresponding to `Idx + ∞`: finite sets `Fin n` and vector spaces `Fin m → K`,
with arbitrary maps `Fin n → (Fin m → K)` and linear isomorphisms `(Fin m → K) ≃ₗ[K] (Fin p → K)`.
-/
inductive FinVecObj (K : Type u) : Type
  | fin (n : ℕ)
  | vec (m : ℕ)

namespace FinVecObj
variable {K : Type u} [Field K]

/-- Morphisms in the concrete finite-sets-plus-vector-spaces category `FinVecObj K`. -/
abbrev Hom : FinVecObj K → FinVecObj K → Type u
  | fin n, fin p => ULift.{u} (Fin n → Fin p)
  | fin n, vec m => Fin n → (Fin m → K)
  | vec _, fin _ => PEmpty.{u + 1}
  | vec m, vec p => (Fin m → K) ≃ₗ[K] (Fin p → K)

/-- Identity morphism in `FinVecObj K`. -/
abbrev idHom : (X : FinVecObj K) → Hom X X
  | fin _ => ULift.up id
  | vec m => LinearEquiv.refl K (Fin m → K)

/-- Composition in `FinVecObj K`. -/
abbrev compHom : {X Y Z : FinVecObj K} → Hom X Y → Hom Y Z → Hom X Z
  | fin _, fin _, fin _, u, v => ULift.up (v.down ∘ u.down)
  | fin _, fin _, vec _, u, f => f ∘ u.down
  | fin _, vec _, fin _, _, g => PEmpty.elim g
  | fin _, vec _, vec _, f, e => fun i => e (f i)
  | vec _, fin _, _, f, _ => PEmpty.elim f
  | vec _, vec _, fin _, _, g => PEmpty.elim g
  | vec _, vec _, vec _, e₁, e₂ => e₁.trans e₂

instance instCategory : Category.{u, 0} (FinVecObj K) where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp {X Y} f := by cases X <;> cases Y <;> first | rfl | exact PEmpty.elim f
  comp_id {X Y} f := by cases X <;> cases Y <;> first | rfl | exact PEmpty.elim f
  assoc {X Y Z W} f g h := by
    cases X <;> cases Y <;> cases Z <;> cases W <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
end FinVecObj

section IdxInfEquiv
variable (K : Type u) [Field K]

private def glToLinearEquiv {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) K) :
    (Fin m → K) ≃ₗ[K] (Fin m → K) :=
  { toLinearMap := Matrix.toLin' A.val
    invFun := Matrix.toLin' (A⁻¹).val
    left_inv := fun v => by
      change (A⁻¹).val *ᵥ (A.val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    right_inv := fun v => by
      change A.val *ᵥ ((A⁻¹).val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] }

private def linearEquivToGL {m : ℕ} (e : (Fin m → K) ≃ₗ[K] (Fin m → K)) :
    Matrix.GeneralLinearGroup (Fin m) K :=
  { val := LinearMap.toMatrix' e.toLinearMap
    inv := LinearMap.toMatrix' e.symm.toLinearMap
    val_inv := by rw [← LinearMap.toMatrix'_comp]; convert LinearMap.toMatrix'_id; ext v; simp
    inv_val := by rw [← LinearMap.toMatrix'_comp]; convert LinearMap.toMatrix'_id; ext v; simp }

/-- Functor `Idx + ∞ ⥤ FinVecObj K` interpreting each row matrix `F` as `i ↦ F i` and each
invertible matrix `A ∈ GL_m(K)` as left multiplication on `K^m`. -/
def idxInfToFinVec : IdxInfObj K ⥤ FinVecObj K where
  obj X := match X with | .fin n => .fin n | .vec m => .vec m
  map {X Y} f := match X, Y, f with
    | .fin _, .fin _, u => u
    | .fin _, .vec _, F => fun i => F i
    | .vec _, .fin _, f => PEmpty.elim f
    | .vec _, .vec _, ⟨A, hmp⟩ => by subst hmp; exact glToLinearEquiv K A
  map_id X := by
    cases X with
    | fin _ => rfl
    | vec _ =>
      apply LinearEquiv.ext; intro v; funext j
      change ((1 : Matrix _ _ K) *ᵥ v) j = v j; rw [Matrix.one_mulVec]
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z <;>
      try first | rfl | exact PEmpty.elim f | exact PEmpty.elim g
    · rcases g with ⟨A, rfl⟩; let F : Matrix (Fin _) (Fin _) K := f
      funext i j; change (F * A.valᵀ) i j = (A.val *ᵥ F i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm]
    · rcases f with ⟨A, rfl⟩; rcases g with ⟨B, rfl⟩
      apply LinearEquiv.ext; intro v
      change (B * A).val *ᵥ v = B.val *ᵥ (A.val *ᵥ v); rw [Units.val_mul, Matrix.mulVec_mulVec]

/-- Inverse functor `FinVecObj K ⥤ Idx + ∞`. -/
def finVecToIdxInf : FinVecObj K ⥤ IdxInfObj K where
  obj X := match X with | .fin n => .fin n | .vec m => .vec m
  map {X Y} f := match X, Y, f with
    | .fin _, .fin _, u => u
    | .fin _, .vec _, f => Matrix.of f
    | .vec _, .fin _, f => PEmpty.elim f
    | .vec m, .vec p, e => by
        have hmp : m = p := by simpa [Module.finrank_fin_fun] using e.finrank_eq
        subst hmp; exact ⟨linearEquivToGL K e, rfl⟩
  map_id X := by
    cases X with
    | fin _ => rfl
    | vec _ => exact Subtype.ext (Units.ext LinearMap.toMatrix'_id)
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z <;>
      try first | rfl | exact PEmpty.elim f | exact PEmpty.elim g
    · rename_i n m p
      let f' : Fin n → (Fin m → K) := f; let g' : (Fin m → K) ≃ₗ[K] (Fin p → K) := g
      have hmp : m = p := by simpa [Module.finrank_fin_fun] using g'.finrank_eq
      subst hmp; dsimp only; apply Matrix.ext; intro i j
      change g' (f' i) j = (Matrix.of f' * (LinearMap.toMatrix' g'.toLinearMap)ᵀ) i j
      have hg : LinearMap.toMatrix' g'.toLinearMap *ᵥ f' i = g' (f' i) :=
        LinearMap.toMatrix'_mulVec g'.toLinearMap (f' i)
      rw [← hg]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, mul_comm]
    · rename_i m p q
      let f' : (Fin m → K) ≃ₗ[K] (Fin p → K) := f; let g' : (Fin p → K) ≃ₗ[K] (Fin q → K) := g
      have hmp : m = p := by simpa [Module.finrank_fin_fun] using f'.finrank_eq
      have hpq : p = q := by simpa [Module.finrank_fin_fun] using g'.finrank_eq
      subst hmp; subst hpq
      exact Subtype.ext (Units.ext (LinearMap.toMatrix'_comp g'.toLinearMap f'.toLinearMap))

theorem idxInfToFinVec_comp_finVecToIdxInf :
    idxInfToFinVec K ⋙ finVecToIdxInf K = 𝟭 (IdxInfObj K) := by
  refine Functor.hext (fun X => by cases X <;> rfl) fun X Y f => ?_
  cases X <;> cases Y <;> try first | exact heq_of_eq rfl | exact PEmpty.elim f
  rcases f with ⟨A, rfl⟩
  exact heq_of_eq (Subtype.ext (Units.ext (LinearMap.toMatrix'_toLin' A.val)))

theorem finVecToIdxInf_comp_idxInfToFinVec :
    finVecToIdxInf K ⋙ idxInfToFinVec K = 𝟭 (FinVecObj K) := by
  refine Functor.hext (fun X => by cases X <;> rfl) fun X Y f => ?_
  cases X <;> cases Y <;> try first | exact heq_of_eq rfl | exact PEmpty.elim f
  rename_i m p; let e : (Fin m → K) ≃ₗ[K] (Fin p → K) := f
  have hmp : m = p := by simpa [Module.finrank_fin_fun] using e.finrank_eq
  subst hmp; refine heq_of_eq (LinearEquiv.ext fun v => ?_)
  change LinearMap.toMatrix' e.toLinearMap *ᵥ v = e v
  exact LinearMap.toMatrix'_mulVec e.toLinearMap v

/-- Equivalence `Idx + ∞ ≌ FinVecObj K` (`matrix2morphismII.tex`, lines 760–878). -/
def idxInfEquivFinVec : IdxInfObj K ≌ FinVecObj K :=
  CategoryTheory.Equivalence.mk (idxInfToFinVec K) (finVecToIdxInf K)
    (eqToIso (idxInfToFinVec_comp_finVecToIdxInf K)).symm
    (eqToIso (finVecToIdxInf_comp_idxInfToFinVec K))

end IdxInfEquiv
end IdxPlusInfty

/-! ### 3. Section 5: A Quaternionic Example -/

section QuaternionicExample

/-- Objects of the category of subsets of `ℍ[ℝ]` (`matrix2morphismII.tex`, lines 892–897). -/
@[ext]
structure QuatSubsetCat : Type where
  /-- Underlying subset `A ⊆ ℍ[ℝ]`. -/
  carrier : Set ℍ[ℝ]

namespace QuatSubsetCat
/-- Construct an object of `QuatSubsetCat` from a subset `A ⊆ ℍ[ℝ]`. -/
abbrev of (A : Set ℍ[ℝ]) : QuatSubsetCat := ⟨A⟩

instance instCategory : Category.{0, 0} QuatSubsetCat where
  Hom A B := A.carrier → B.carrier
  id _ := id
  comp f g := g ∘ f

/-- The full set `ℍ[ℝ]` viewed as an object of `QuatSubsetCat`. -/
abbrev univ : QuatSubsetCat := of Set.univ

/-- An isomorphism in `QuatSubsetCat` induces a bijection between the underlying subsets. -/
@[expose] def isoToEquiv {A B : QuatSubsetCat} (e : A ≅ B) : A.carrier ≃ B.carrier :=
  ⟨e.hom, e.inv, fun x => congrFun e.hom_inv_id x, fun y => congrFun e.inv_hom_id y⟩
end QuatSubsetCat

private theorem real_natSucc_quat_injective :
    Function.Injective (fun k : ℕ => ((k + 1 : ℝ) : ℍ[ℝ])) :=
  fun _ _ h => by simpa using congrArg QuaternionAlgebra.re h

/-- Canonical embedding `emb(n) = {1, ..., n} ⊆ ℍ[ℝ]` (`matrix2morphismII.tex`, lines 899–909). -/
abbrev quatEmb (n : ℕ) : QuatSubsetCat :=
  QuatSubsetCat.of (Set.range fun i : Fin n => ((i.1 + 1 : ℝ) : ℍ[ℝ]))

/-- Canonical bijection `Fin n ≃ (quatEmb n).carrier`. -/
noncomputable def quatEmbEquiv (n : ℕ) : Fin n ≃ (quatEmb n).carrier :=
  Equiv.ofInjective (fun i : Fin n => ((i.1 + 1 : ℝ) : ℍ[ℝ])) fun _ _ h =>
    Fin.ext (real_natSucc_quat_injective h)

@[simp] theorem quatEmbEquiv_apply_val (n : ℕ) (i : Fin n) :
    (quatEmbEquiv n i).val = ((i.1 + 1 : ℝ) : ℍ[ℝ]) := by rfl

theorem separatesDimensions_quatEmb : SeparatesDimensions quatEmb := fun n m ⟨e⟩ => by
  simpa using Fintype.card_congr
    ((quatEmbEquiv n).trans ((QuatSubsetCat.isoToEquiv e).trans (quatEmbEquiv m).symm))

/-- `ℍ[ℝ]` is not finite relative to `quatEmb` (`dim(ℍ) = NaN`, lines 957–967). -/
theorem quatV_nonfinite : ∀ n : ℕ, IsEmpty (quatEmb n ≅ QuatSubsetCat.univ) := fun n =>
  ⟨fun e =>
    have : Finite ℍ[ℝ] := Finite.of_equiv (Fin n)
      ((quatEmbEquiv n).trans ((QuatSubsetCat.isoToEquiv e).trans (Equiv.Set.univ ℍ[ℝ])))
    have : Finite ℕ := Finite.of_injective _ real_natSucc_quat_injective
    not_finite ℕ⟩

/-- Functor `Rep(QuatSubsetCat) ⥤ Idx` (`matrix2morphismII.tex`, lines 941–955). -/
@[expose] noncomputable def repQuatToIdx : RepCatObj quatEmb ⥤ Idx where
  obj a := Idx.mk a.dim
  map {a b} f := Idx.hom ((quatEmbEquiv b.dim).symm ∘ f ∘ (quatEmbEquiv a.dim))
  map_id a := Idx.hom_ext fun i => (quatEmbEquiv a.dim).symm_apply_apply i
  map_comp {_ b c} _ g := Idx.hom_ext fun _ =>
    congrArg (fun x => (quatEmbEquiv c.dim).symm (g x))
      ((quatEmbEquiv b.dim).apply_symm_apply _).symm

/-- Inverse functor `Idx ⥤ Rep(QuatSubsetCat)`. -/
@[expose] noncomputable def idxToRepQuat : Idx ⥤ RepCatObj quatEmb where
  obj X := RepCatObj.of X.len
  map {X Y} u := (quatEmbEquiv Y.len) ∘ (Idx.toFun u) ∘ (quatEmbEquiv X.len).symm
  map_id X := funext fun x => (quatEmbEquiv X.len).apply_symm_apply x
  map_comp {_ Y Z} _ v := funext fun _ =>
    congrArg (fun i => quatEmbEquiv Z.len (Idx.toFun v i))
      ((quatEmbEquiv Y.len).symm_apply_apply _).symm

theorem repQuatToIdx_comp_idxToRepQuat :
    repQuatToIdx ⋙ idxToRepQuat = 𝟭 (RepCatObj quatEmb) :=
  Functor.hext (fun _ => rfl) fun a b f => heq_of_eq (funext fun x =>
    ((quatEmbEquiv b.dim).apply_symm_apply _).trans
      (congrArg f ((quatEmbEquiv a.dim).apply_symm_apply x)))

theorem idxToRepQuat_comp_repQuatToIdx :
    idxToRepQuat ⋙ repQuatToIdx = 𝟭 Idx :=
  Functor.hext (fun _ => rfl) fun X Y u => heq_of_eq (Idx.hom_ext fun i =>
    ((quatEmbEquiv Y.len).symm_apply_apply _).trans
      (congrArg (Idx.toFun u) ((quatEmbEquiv X.len).symm_apply_apply i)))

/-- Strict equivalence `Rep(QuatSubsetCat) ≌ Idx` (`matrix2morphismII.tex`, line 954). -/
noncomputable def repQuatEquivIdx : RepCatObj quatEmb ≌ Idx :=
  CategoryTheory.Equivalence.mk repQuatToIdx idxToRepQuat
    (eqToIso repQuatToIdx_comp_idxToRepQuat).symm
    (eqToIso idxToRepQuat_comp_repQuatToIdx)

/-! #### Fully Faithful Embedding `Fin(QuatSubsetCat) ⥤ RowsObj ℝ` -/

/-- Lexicographically ordered 4-tuple coordinates of elements of `X : FinCatObj quatEmb`. -/
@[expose] noncomputable def finQuatLexMap (X : FinCatObj quatEmb) : Fin X.n → Lex (Fin 4 → ℝ) :=
  fun i => toLex (Quaternion.equivTuple ℝ ((QuatSubsetCat.isoToEquiv X.θ (quatEmbEquiv X.n i)).1))

theorem finQuatLexMap_injective (X : FinCatObj quatEmb) : Function.Injective (finQuatLexMap X) :=
  fun _ _ h => (quatEmbEquiv X.n).injective ((QuatSubsetCat.isoToEquiv X.θ).injective
    (Subtype.ext ((Quaternion.equivTuple ℝ).injective (toLex.injective h))))

/-- Finite set of lexicographically ordered 4-tuples corresponding to `X : FinCatObj quatEmb`. -/
@[expose] noncomputable def finQuatFinset (X : FinCatObj quatEmb) : Finset (Lex (Fin 4 → ℝ)) :=
  Finset.univ.image (finQuatLexMap X)

theorem finQuatFinset_card (X : FinCatObj quatEmb) : (finQuatFinset X).card = X.n := by
  rw [finQuatFinset, Finset.card_image_of_injective _ (finQuatLexMap_injective X),
    Finset.card_univ, Fintype.card_fin]

/-- Lexicographically sorted `X.n × 4` row matrix representing `X : FinCatObj quatEmb`. -/
@[expose] noncomputable def finQuatSortedRows (X : FinCatObj quatEmb) : RowsObj ℝ where
  m := X.n
  k := 4
  A := Matrix.of fun i => ofLex ((finQuatFinset X).orderIsoOfFin (finQuatFinset_card X) i).val
  hLex _ _ hij := ((finQuatFinset X).orderIsoOfFin (finQuatFinset_card X)).strictMono hij

/-- Canonical bijection `Fin X.n ≃ X.X.carrier` ordered lexicographically by `(a, b, c, d)`. -/
noncomputable def finQuatSortedEquiv (X : FinCatObj quatEmb) : Fin X.n ≃ X.X.carrier := by
  let eFin : Fin X.n ≃ finQuatFinset X :=
    ((finQuatFinset X).orderIsoOfFin (finQuatFinset_card X)).toEquiv
  let eImg : Fin X.n ≃ finQuatFinset X :=
    { toFun := fun i => ⟨finQuatLexMap X i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun y => Classical.choose (Finset.mem_image.mp y.property)
      left_inv := fun i => finQuatLexMap_injective X
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (finQuatLexMap X) (Finset.mem_univ i)))).2
      right_inv := fun y => Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp y.property)).2 }
  exact (eFin.trans eImg.symm).trans ((quatEmbEquiv X.n).trans (QuatSubsetCat.isoToEquiv X.θ))

/-- The `i`-th row of `finQuatSortedRows X` is the 4-tuple of `finQuatSortedEquiv X i`. -/
theorem finQuatSortedRows_row (X : FinCatObj quatEmb) (i : Fin X.n) :
    (finQuatSortedRows X).A i = Quaternion.equivTuple ℝ (finQuatSortedEquiv X i).1 := by
  ext c
  change ofLex (((finQuatFinset X).orderIsoOfFin (finQuatFinset_card X) i).val) c = _
  have hval := (Classical.choose_spec (Finset.mem_image.mp
    (((finQuatFinset X).orderIsoOfFin (finQuatFinset_card X) i).property))).2
  simpa [finQuatSortedEquiv, finQuatLexMap] using congrFun (congrArg ofLex hval.symm) c

/-- Fully faithful embedding `Fin(QuatSubsetCat) ⥤ RowsObj ℝ` (`matrix2morphismII.tex`,
lines 919–939) sending each finite subset of `ℍ[ℝ]` to its lexicographically sorted `n × 4`
coordinate matrix. -/
@[expose] noncomputable def finQuatToRows : FinCatObj quatEmb ⥤ RowsObj ℝ where
  obj := finQuatSortedRows
  map {X Y} f := (finQuatSortedEquiv Y).symm ∘ f ∘ (finQuatSortedEquiv X)
  map_id X := funext fun i => (finQuatSortedEquiv X).symm_apply_apply i
  map_comp {_ Y Z} _ g := funext fun _ =>
    congrArg (fun y => (finQuatSortedEquiv Z).symm (g y))
      ((finQuatSortedEquiv Y).apply_symm_apply _).symm

/-- `finQuatToRows` is fully faithful. -/
noncomputable def finQuatToRowsFullyFaithful : finQuatToRows.FullyFaithful where
  preimage {X Y} v := (finQuatSortedEquiv Y) ∘ v ∘ (finQuatSortedEquiv X).symm
  map_preimage {X Y} v := funext fun i =>
    ((finQuatSortedEquiv Y).symm_apply_apply _).trans
      (congrArg (v : Fin X.n → Fin Y.n) ((finQuatSortedEquiv X).symm_apply_apply i))
  preimage_map {X Y} f := funext fun x =>
    ((finQuatSortedEquiv Y).apply_symm_apply _).trans
      (congrArg f ((finQuatSortedEquiv X).apply_symm_apply x))

/-- Row-selection compatibility: `RowsObj.rowAction (finQuatToRows.map f) i` equals the 4-tuple
coordinates of `f (finQuatSortedEquiv X i)`. -/
theorem finQuatToRows_rowAction {X Y : FinCatObj quatEmb} (f : X ⟶ Y) (i : Fin X.n) :
    RowsObj.rowAction (finQuatToRows.map f) i =
      Quaternion.equivTuple ℝ (f (finQuatSortedEquiv X i)).1 := by
  ext c
  exact (RowsObj.rowAction_apply (finQuatToRows.map f) i c).trans (by
    change (finQuatSortedRows Y).A ((finQuatSortedEquiv Y).symm (f (finQuatSortedEquiv X i))) c = _
    rw [finQuatSortedRows_row, Equiv.apply_symm_apply])

/-! #### Hom-sets of `Rep(QuatSubsetCat, ℍ)` (`matrix2morphismII.tex`, lines 980–1035) -/

/-- Morphisms `n ⟶ ℍ` in `Rep(QuatSubsetCat, ℍ)` are arbitrary functions `Fin n → ℍ[ℝ]`. -/
noncomputable def repQuatWithHomFinInfEquivFun (n : ℕ) :
    (RepWithObj.fin (emb := quatEmb) (V := QuatSubsetCat.univ) n ⟶ RepWithObj.inf) ≃
      (Fin n → ℍ[ℝ]) :=
  (RepWithObj.homFinInfEquiv n).trans
    (Equiv.arrowCongr (quatEmbEquiv n).symm (Equiv.Set.univ ℍ[ℝ]))

/-- Morphisms `n ⟶ ℍ` in `Rep(QuatSubsetCat, ℍ)` are arbitrary `n × 4` real matrices
(`matrix2morphismII.tex`, lines 992–1022). -/
noncomputable def repQuatWithHomFinInfEquivMatrix (n : ℕ) :
    (RepWithObj.fin (emb := quatEmb) (V := QuatSubsetCat.univ) n ⟶ RepWithObj.inf) ≃
      Matrix (Fin n) (Fin 4) ℝ :=
  (repQuatWithHomFinInfEquivFun n).trans
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (Quaternion.equivTuple ℝ))

/-- Morphisms `ℍ ⟶ ℍ` in `Rep(QuatSubsetCat, ℍ)` correspond to `Equiv.Perm ℍ[ℝ]`
(`matrix2morphismII.tex`, lines 1024–1034). -/
def repQuatWithHomInfEquivPerm :
    (RepWithObj.inf (emb := quatEmb) (V := QuatSubsetCat.univ) ⟶ RepWithObj.inf) ≃
      Equiv.Perm ℍ[ℝ] where
  toFun e := (Equiv.Set.univ ℍ[ℝ]).symm.trans
    ((QuatSubsetCat.isoToEquiv e).trans (Equiv.Set.univ ℍ[ℝ]))
  invFun σ :=
    { hom := fun x => ⟨σ x.1, trivial⟩, inv := fun x => ⟨σ.symm x.1, trivial⟩,
      hom_inv_id := funext fun x => Subtype.ext (σ.symm_apply_apply x.1),
      inv_hom_id := funext fun x => Subtype.ext (σ.apply_symm_apply x.1) }
  left_inv _ := Iso.ext (funext fun _ => Subtype.ext rfl)
  right_inv _ := Equiv.ext fun _ => rfl

/-- Group isomorphism `Aut (RepWithObj.inf) ≃* Equiv.Perm ℍ[ℝ]`. -/
def repQuatWithAutInfMulEquiv :
    Aut (RepWithObj.inf (emb := quatEmb) (V := QuatSubsetCat.univ)) ≃* Equiv.Perm ℍ[ℝ] where
  toFun e := repQuatWithHomInfEquivPerm e.asIso.hom
  invFun σ := Aut.of
    ⟨repQuatWithHomInfEquivPerm.symm σ, repQuatWithHomInfEquivPerm.symm σ⁻¹,
      Iso.ext (funext fun x => Subtype.ext (σ.symm_apply_apply x.1)),
      Iso.ext (funext fun x => Subtype.ext (σ.apply_symm_apply x.1))⟩
  left_inv _ := by ext; exact Iso.ext (funext fun _ => Subtype.ext rfl)
  right_inv _ := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Compatibility of the action of `Aut(ℍ)` on morphisms `n ⟶ ℍ` in `Rep(QuatSubsetCat, ℍ)`. -/
theorem repQuatWith_comp_inf_action (n : ℕ)
    (f : RepWithObj.fin (emb := quatEmb) (V := QuatSubsetCat.univ) n ⟶ RepWithObj.inf)
    (e : RepWithObj.inf (emb := quatEmb) (V := QuatSubsetCat.univ) ⟶ RepWithObj.inf)
    (i : Fin n) :
    repQuatWithHomFinInfEquivFun n (f ≫ e) i =
      repQuatWithHomInfEquivPerm e (repQuatWithHomFinInfEquivFun n f i) := by rfl

/-- Equivalence `Rep(QuatSubsetCat, ℍ) ≌ Fin(QuatSubsetCat, ℍ)` (`matrix2morphismII.tex`,
lines 969–985). -/
noncomputable def repQuatWithEquivFinQuatWith :
    RepWithObj quatEmb QuatSubsetCat.univ ≌
      FinWithObj quatEmb QuatSubsetCat.univ quatV_nonfinite :=
  repWithEquivFinWith quatEmb QuatSubsetCat.univ quatV_nonfinite

/-- `Fin(QuatSubsetCat, ℍ)` is computational of type `ℍ` relative to `quatEmb`. -/
theorem isComputationalOfType_finQuatWith :
    IsComputationalOfType
      (fun n : ℕ => FinWithObj.fin (emb := quatEmb) (V := QuatSubsetCat.univ)
        (hV := quatV_nonfinite) (quatEmb n) n (Iso.refl (quatEmb n)))
      (FinWithObj.inf (emb := quatEmb) (V := QuatSubsetCat.univ)
        (hV := quatV_nonfinite) QuatSubsetCat.univ (Iso.refl QuatSubsetCat.univ)) :=
  isComputationalOfType_finWith quatV_nonfinite separatesDimensions_quatEmb

end QuaternionicExample

end Papers.arxiv_2609_04982
