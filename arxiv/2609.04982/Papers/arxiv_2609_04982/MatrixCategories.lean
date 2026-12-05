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

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.PiLex

import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Examples of Computational Categories (`M1`, `M2`, `Idx`, `Cols`, `Rows`)

Formalizes Section 3 ("Examples of Computational Categories") of Nelson Martins-Ferreira,
*From Matrices to Morphisms II: Examples of Computational Categories in MATLAB and Octave*
(`arXiv:2609.04982v1`, lines 189–523, together with lines 741–745 and Appendix A lines
1642–1675): `Idx` (bridged to `FintypeCat.Skeleton.{0}`), `M1Obj R` and `M2Obj R` (with duality
and transpose equivalences), `ColsRawObj K` (with the counterexample for `!![1, 0; 0, 1; 0, 0]`)
and repaired `ColsObj K ≌ M1Obj K`, and `RowsObj α ≌ Idx`.
-/

public section

namespace Papers.arxiv_2609_04982

open CategoryTheory
open scoped Matrix

universe u

/-! ### 1. The Category `Idx` (`FintypeCat.Skeleton.{0}` bridge) -/

/-- The computational category `Idx` of finite sets represented by natural numbers and indexing
vectors, realized canonically as `FintypeCat.Skeleton.{0}`. -/
abbrev Idx : Type := FintypeCat.Skeleton.{0}

namespace Idx

/-- Construct the object of `Idx` corresponding to `n : ℕ`. -/
abbrev mk (n : ℕ) : Idx := FintypeCat.Skeleton.mk n

/-- The underlying natural number (length) of an object of `Idx`. -/
abbrev len (X : Idx) : ℕ := FintypeCat.Skeleton.len X

theorem mk_def (n : ℕ) : mk n = FintypeCat.Skeleton.mk n := rfl
theorem len_def (X : Idx) : len X = FintypeCat.Skeleton.len X := rfl
@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl
@[simp] theorem mk_len (X : Idx) : mk X.len = X := rfl
theorem ext {X Y : Idx} (h : X.len = Y.len) : X = Y := FintypeCat.Skeleton.ext X Y h

/-- Build a morphism in `Idx` from an indexing function `Fin X.len → Fin Y.len`. -/
@[expose] def hom {X Y : Idx} (f : Fin X.len → Fin Y.len) : X ⟶ Y :=
  fun i => ULift.up (f i.down)

/-- Extract the indexing function `Fin X.len → Fin Y.len` from a morphism in `Idx`. -/
@[expose] def toFun {X Y : Idx} (u : X ⟶ Y) : Fin X.len → Fin Y.len :=
  fun i => (u (ULift.up i)).down

theorem hom_def {X Y : Idx} (f : Fin X.len → Fin Y.len) (i : ULift (Fin X.len)) :
    hom f i = ULift.up (f i.down) := rfl
theorem toFun_def {X Y : Idx} (u : X ⟶ Y) (i : Fin X.len) :
    toFun u i = (u (ULift.up i)).down := rfl
@[simp] theorem toFun_hom {X Y : Idx} (f : Fin X.len → Fin Y.len) (i : Fin X.len) :
    toFun (hom f) i = f i := rfl
@[simp] theorem hom_toFun {X Y : Idx} (u : X ⟶ Y) : hom (toFun u) = u := rfl
@[simp] theorem toFun_id (X : Idx) (i : Fin X.len) : toFun (𝟙 X) i = i := rfl
@[simp] theorem toFun_comp {X Y Z : Idx} (u : X ⟶ Y) (v : Y ⟶ Z) (i : Fin X.len) :
    toFun (u ≫ v) i = toFun v (toFun u i) := rfl
theorem hom_id (X : Idx) : hom (id : Fin X.len → Fin X.len) = 𝟙 X := rfl
theorem hom_comp {X Y Z : Idx} (u : Fin X.len → Fin Y.len) (v : Fin Y.len → Fin Z.len) :
    hom u ≫ hom v = hom (v ∘ u) := rfl

theorem hom_ext {X Y : Idx} {u v : X ⟶ Y} (h : ∀ i, toFun u i = toFun v i) : u = v :=
  funext fun ⟨i⟩ => congrArg ULift.up (h i)

/-- Equivalence between morphisms `X ⟶ Y` in `Idx` and indexing vectors `Fin X.len → Fin Y.len`. -/
def homEquiv (X Y : Idx) : (X ⟶ Y) ≃ (Fin X.len → Fin Y.len) where
  toFun := toFun
  invFun := hom
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem homEquiv_apply {X Y : Idx} (u : X ⟶ Y) (i : Fin X.len) :
    homEquiv X Y u i = toFun u i := by rfl
@[simp] theorem homEquiv_symm_apply {X Y : Idx} (f : Fin X.len → Fin Y.len) :
    (homEquiv X Y).symm f = hom f := by rfl

end Idx

/-- Appendix A indexing example (`matrix2morphismII.tex`, lines 1642–1675): for 1-based
`u = [2; 1; 3; 3] : (1:4) → (1:3)` and `v = [3; 1; 2] : (1:3) → (1:3)`, `v(u) = [1; 3; 2; 2]`. -/
theorem appendixA_indexing_example :
    Idx.hom (X := Idx.mk 4) (Y := Idx.mk 3) (![1, 0, 2, 2] : Fin 4 → Fin 3) ≫
      Idx.hom (X := Idx.mk 3) (Y := Idx.mk 3) (![2, 0, 1] : Fin 3 → Fin 3) =
    Idx.hom (X := Idx.mk 4) (Y := Idx.mk 3) (![0, 2, 1, 1] : Fin 4 → Fin 3) := by
  apply Idx.hom_ext; intro i; fin_cases i <;> rfl

/-! ### 2. The Categories `M1` and `M2` -/

/-- Objects of `M1` over a semiring `R`: dimensions `n : ℕ`, with morphisms `n ⟶ m` given by
`m × n` matrices acting on column vectors. -/
@[ext]
structure M1Obj (R : Type u) : Type where
  /-- Dimension of an object in `M1`. -/
  dim : ℕ

namespace M1Obj

/-- Construct an object of `M1` of dimension `n`. -/
abbrev of {R : Type u} (n : ℕ) : M1Obj R := ⟨n⟩

@[simp] theorem of_dim {R : Type u} (n : ℕ) : (of (R := R) n).dim = n := rfl
@[simp] theorem of_eta {R : Type u} (X : M1Obj R) : of X.dim = X := rfl

section
variable {R : Type u} [Semiring R]

instance instCategory : Category.{u, 0} (M1Obj R) where
  Hom X Y := Matrix (Fin Y.dim) (Fin X.dim) R
  id X := (1 : Matrix (Fin X.dim) (Fin X.dim) R)
  comp A B := B * A
  id_comp _ := Matrix.mul_one _
  comp_id _ := Matrix.one_mul _
  assoc _ _ _ := (Matrix.mul_assoc _ _ _).symm

/-- View a morphism `X ⟶ Y` in `M1Obj R` as an `Y.dim × X.dim` matrix. -/
@[expose] def toMatrix {X Y : M1Obj R} (A : X ⟶ Y) : Matrix (Fin Y.dim) (Fin X.dim) R := A

/-- View an `Y.dim × X.dim` matrix as a morphism `X ⟶ Y` in `M1Obj R`. -/
@[expose] def ofMatrix {X Y : M1Obj R} (A : Matrix (Fin Y.dim) (Fin X.dim) R) : X ⟶ Y := A

@[simp] theorem toMatrix_ofMatrix {X Y : M1Obj R} (A : Matrix (Fin Y.dim) (Fin X.dim) R) :
    toMatrix (ofMatrix (X := X) (Y := Y) A) = A := rfl
@[simp] theorem ofMatrix_toMatrix {X Y : M1Obj R} (A : X ⟶ Y) : ofMatrix (toMatrix A) = A := rfl
theorem id_def (X : M1Obj R) : toMatrix (𝟙 X) = (1 : Matrix (Fin X.dim) (Fin X.dim) R) := rfl
theorem comp_def {X Y Z : M1Obj R} (A : X ⟶ Y) (B : Y ⟶ Z) :
    toMatrix (A ≫ B) = toMatrix B * toMatrix A := rfl
@[simp] theorem id_apply (X : M1Obj R) (i j : Fin X.dim) :
    toMatrix (𝟙 X) i j = if i = j then 1 else 0 := by rw [id_def, Matrix.one_apply]
@[simp] theorem comp_apply {X Y Z : M1Obj R} (A : X ⟶ Y) (B : Y ⟶ Z)
    (i : Fin Z.dim) (j : Fin X.dim) :
    toMatrix (A ≫ B) i j = (toMatrix B * toMatrix A) i j := rfl

end
end M1Obj

/-- Convenient constructor alias `M1.of n` for `M1Obj.of n`. -/
abbrev M1.of {R : Type u} (n : ℕ) : M1Obj R := M1Obj.of n

/-- Objects of `M2` over a semiring `R`: dimensions `n : ℕ`, with morphisms `n ⟶ m` given by
`n × m` matrices acting on row vectors. -/
@[ext]
structure M2Obj (R : Type u) : Type where
  /-- Dimension of an object in `M2`. -/
  dim : ℕ

namespace M2Obj

/-- Construct an object of `M2` of dimension `n`. -/
abbrev of {R : Type u} (n : ℕ) : M2Obj R := ⟨n⟩

@[simp] theorem of_dim {R : Type u} (n : ℕ) : (of (R := R) n).dim = n := rfl
@[simp] theorem of_eta {R : Type u} (X : M2Obj R) : of X.dim = X := rfl

section
variable {R : Type u} [Semiring R]

instance instCategory : Category.{u, 0} (M2Obj R) where
  Hom X Y := Matrix (Fin X.dim) (Fin Y.dim) R
  id X := (1 : Matrix (Fin X.dim) (Fin X.dim) R)
  comp A B := A * B
  id_comp _ := Matrix.one_mul _
  comp_id _ := Matrix.mul_one _
  assoc _ _ _ := Matrix.mul_assoc _ _ _

/-- View a morphism `X ⟶ Y` in `M2Obj R` as an `X.dim × Y.dim` matrix. -/
@[expose] def toMatrix {X Y : M2Obj R} (A : X ⟶ Y) : Matrix (Fin X.dim) (Fin Y.dim) R := A

/-- View an `X.dim × Y.dim` matrix as a morphism `X ⟶ Y` in `M2Obj R`. -/
@[expose] def ofMatrix {X Y : M2Obj R} (A : Matrix (Fin X.dim) (Fin Y.dim) R) : X ⟶ Y := A

@[simp] theorem toMatrix_ofMatrix {X Y : M2Obj R} (A : Matrix (Fin X.dim) (Fin Y.dim) R) :
    toMatrix (ofMatrix (X := X) (Y := Y) A) = A := rfl
@[simp] theorem ofMatrix_toMatrix {X Y : M2Obj R} (A : X ⟶ Y) : ofMatrix (toMatrix A) = A := rfl
theorem id_def (X : M2Obj R) : toMatrix (𝟙 X) = (1 : Matrix (Fin X.dim) (Fin X.dim) R) := rfl
theorem comp_def {X Y Z : M2Obj R} (A : X ⟶ Y) (B : Y ⟶ Z) :
    toMatrix (A ≫ B) = toMatrix A * toMatrix B := rfl
@[simp] theorem id_apply (X : M2Obj R) (i j : Fin X.dim) :
    toMatrix (𝟙 X) i j = if i = j then 1 else 0 := by rw [id_def, Matrix.one_apply]
@[simp] theorem comp_apply {X Y Z : M2Obj R} (A : X ⟶ Y) (B : Y ⟶ Z)
    (i : Fin X.dim) (j : Fin Z.dim) :
    toMatrix (A ≫ B) i j = (toMatrix A * toMatrix B) i j := rfl

end
end M2Obj

/-- Bounded-dimension overflow observation (`matrix2morphismII.tex`, line 225): in double-precision
arithmetic, dimensions up to `2 ^ 53` are exact, yet `2 ^ 32 * 2 ^ 32 > 2 ^ 53`. -/
theorem bounded_dim_product_overflow : 2 ^ 32 * 2 ^ 32 > 2 ^ 53 := by norm_num

section M1M2Duality
variable (R : Type u) [Semiring R]

/-- Canonical functor `M2Obj R ⥤ (M1Obj R)ᵒᵖ`. -/
@[expose] def m2ToM1Op : M2Obj R ⥤ (M1Obj R)ᵒᵖ where
  obj X := Opposite.op (M1Obj.of X.dim)
  map A := Opposite.op A
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical inverse functor `(M1Obj R)ᵒᵖ ⥤ M2Obj R`. -/
@[expose] def m1OpToM2 : (M1Obj R)ᵒᵖ ⥤ M2Obj R where
  obj X := M2Obj.of X.unop.dim
  map f := f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem m2ToM1Op_obj (X : M2Obj R) :
    (m2ToM1Op R).obj X = Opposite.op (M1Obj.of X.dim) := rfl
@[simp] theorem m2ToM1Op_map {X Y : M2Obj R} (A : X ⟶ Y) :
    (m2ToM1Op R).map A = Opposite.op A := rfl
@[simp] theorem m1OpToM2_obj (X : (M1Obj R)ᵒᵖ) :
    (m1OpToM2 R).obj X = M2Obj.of X.unop.dim := rfl
@[simp] theorem m1OpToM2_map {X Y : (M1Obj R)ᵒᵖ} (f : X ⟶ Y) :
    (m1OpToM2 R).map f = f.unop := rfl
theorem m2ToM1Op_comp_m1OpToM2 : m2ToM1Op R ⋙ m1OpToM2 R = 𝟭 (M2Obj R) := rfl
theorem m1OpToM2_comp_m2ToM1Op : m1OpToM2 R ⋙ m2ToM1Op R = 𝟭 (M1Obj R)ᵒᵖ := rfl

/-- Exact duality `M2Obj R ≌ (M1Obj R)ᵒᵖ`. -/
def m2EquivM1Op : M2Obj R ≌ (M1Obj R)ᵒᵖ :=
  CategoryTheory.Equivalence.mk (m2ToM1Op R) (m1OpToM2 R)
    (eqToIso (m2ToM1Op_comp_m1OpToM2 R)).symm (eqToIso (m1OpToM2_comp_m2ToM1Op R))

end M1M2Duality

section M1M2Transpose
variable (R : Type u) [CommSemiring R]

/-- Covariant transpose functor `(-)' : M1Obj R ⥤ M2Obj R` over a commutative semiring `R`. -/
@[expose] def transposeM1ToM2 : M1Obj R ⥤ M2Obj R where
  obj X := M2Obj.of X.dim
  map A := (M1Obj.toMatrix A)ᵀ
  map_id _ := Matrix.transpose_one
  map_comp A B := Matrix.transpose_mul (M1Obj.toMatrix B) (M1Obj.toMatrix A)

/-- Covariant transpose functor `(-)' : M2Obj R ⥤ M1Obj R` over a commutative semiring `R`. -/
@[expose] def transposeM2ToM1 : M2Obj R ⥤ M1Obj R where
  obj X := M1Obj.of X.dim
  map A := (M2Obj.toMatrix A)ᵀ
  map_id _ := Matrix.transpose_one
  map_comp A B := Matrix.transpose_mul (M2Obj.toMatrix A) (M2Obj.toMatrix B)

@[simp] theorem transposeM1ToM2_obj (X : M1Obj R) :
    (transposeM1ToM2 R).obj X = M2Obj.of X.dim := rfl
@[simp] theorem transposeM1ToM2_map {X Y : M1Obj R} (A : X ⟶ Y) :
    (transposeM1ToM2 R).map A = (M1Obj.toMatrix A)ᵀ := rfl
@[simp] theorem transposeM2ToM1_obj (X : M2Obj R) :
    (transposeM2ToM1 R).obj X = M1Obj.of X.dim := rfl
@[simp] theorem transposeM2ToM1_map {X Y : M2Obj R} (A : X ⟶ Y) :
    (transposeM2ToM1 R).map A = (M2Obj.toMatrix A)ᵀ := rfl

theorem transposeM1ToM2_comp_transposeM2ToM1 :
    transposeM1ToM2 R ⋙ transposeM2ToM1 R = 𝟭 (M1Obj R) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ A =>
    heq_of_eq (Matrix.transpose_transpose (M1Obj.toMatrix A))

theorem transposeM2ToM1_comp_transposeM1ToM2 :
    transposeM2ToM1 R ⋙ transposeM1ToM2 R = 𝟭 (M2Obj R) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ A =>
    heq_of_eq (Matrix.transpose_transpose (M2Obj.toMatrix A))

/-- Equivalence `M1Obj R ≌ M2Obj R` induced by matrix transposition. -/
def m1EquivM2 : M1Obj R ≌ M2Obj R :=
  CategoryTheory.Equivalence.mk (transposeM1ToM2 R) (transposeM2ToM1 R)
    (eqToIso (transposeM1ToM2_comp_transposeM2ToM1 R)).symm
    (eqToIso (transposeM2ToM1_comp_transposeM1ToM2 R))

/-- Contravariant transpose functor `(M1Obj R)ᵒᵖ ⥤ M1Obj R`. -/
@[expose] def transposeM1Op : (M1Obj R)ᵒᵖ ⥤ M1Obj R where
  obj X := X.unop
  map f := (M1Obj.toMatrix f.unop)ᵀ
  map_id _ := Matrix.transpose_one
  map_comp f g := Matrix.transpose_mul (M1Obj.toMatrix f.unop) (M1Obj.toMatrix g.unop)

/-- Inverse contravariant transpose functor `M1Obj R ⥤ (M1Obj R)ᵒᵖ`. -/
@[expose] def transposeM1ToM1Op : M1Obj R ⥤ (M1Obj R)ᵒᵖ where
  obj X := Opposite.op X
  map A := Opposite.op (M1Obj.toMatrix A)ᵀ
  map_id _ := congrArg Opposite.op Matrix.transpose_one
  map_comp A B := congrArg Opposite.op (Matrix.transpose_mul (M1Obj.toMatrix B) (M1Obj.toMatrix A))

@[simp] theorem transposeM1Op_obj (X : (M1Obj R)ᵒᵖ) : (transposeM1Op R).obj X = X.unop := rfl
@[simp] theorem transposeM1Op_map {X Y : (M1Obj R)ᵒᵖ} (f : X ⟶ Y) :
    (transposeM1Op R).map f = (M1Obj.toMatrix f.unop)ᵀ := rfl
@[simp] theorem transposeM1ToM1Op_obj (X : M1Obj R) :
    (transposeM1ToM1Op R).obj X = Opposite.op X := rfl
@[simp] theorem transposeM1ToM1Op_map {X Y : M1Obj R} (A : X ⟶ Y) :
    (transposeM1ToM1Op R).map A = Opposite.op (M1Obj.toMatrix A)ᵀ := rfl

theorem transposeM1Op_comp_transposeM1ToM1Op :
    transposeM1Op R ⋙ transposeM1ToM1Op R = 𝟭 (M1Obj R)ᵒᵖ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg Opposite.op (Matrix.transpose_transpose (M1Obj.toMatrix f.unop)))

theorem transposeM1ToM1Op_comp_transposeM1Op :
    transposeM1ToM1Op R ⋙ transposeM1Op R = 𝟭 (M1Obj R) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ A =>
    heq_of_eq (Matrix.transpose_transpose (M1Obj.toMatrix A))

/-- Self-duality `(M1Obj R)ᵒᵖ ≌ M1Obj R` induced by matrix transposition. -/
def m1OpEquivM1 : (M1Obj R)ᵒᵖ ≌ M1Obj R :=
  CategoryTheory.Equivalence.mk (transposeM1Op R) (transposeM1ToM1Op R)
    (eqToIso (transposeM1Op_comp_transposeM1ToM1Op R)).symm
    (eqToIso (transposeM1ToM1Op_comp_transposeM1Op R))

end M1M2Transpose

/-! ### 3. Full-Column-Rank Matrices: `ColsRaw K` (Counterexample) and Repaired `Cols K` -/

/-- Over a field `K`, an `m × n` matrix has rank `n` iff its columns are linearly independent. -/
theorem rank_eq_ncols_iff_linearIndependent_col {K : Type u} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    A.rank = n ↔ LinearIndependent K A.col := by
  rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- Objects of `Cols` over a field `K`: `m × n` matrices of full column rank `n`. -/
structure ColsObj (K : Type u) [Field K] : Type u where
  /-- Number of rows (ambient dimension). -/
  m : ℕ
  /-- Number of columns (column-space dimension). -/
  n : ℕ
  /-- Underlying `m × n` matrix whose columns form a basis of its column space. -/
  A : Matrix (Fin m) (Fin n) K
  /-- Full column rank condition `rank(A) = n`. -/
  hRank : A.rank = n

namespace ColsObj

/-- The `n × n` identity matrix viewed as an object of `ColsObj K`. -/
abbrev ofId (K : Type u) [Field K] (n : ℕ) : ColsObj K where
  m := n
  n := n
  A := (1 : Matrix (Fin n) (Fin n) K)
  hRank := by simp

section
variable {K : Type u} [Field K]

@[simp] theorem ofId_m (n : ℕ) : (ofId K n).m = n := rfl
@[simp] theorem ofId_n (n : ℕ) : (ofId K n).n = n := rfl
@[simp] theorem ofId_A (n : ℕ) : (ofId K n).A = (1 : Matrix (Fin n) (Fin n) K) := rfl

theorem linearIndependent_col (X : ColsObj K) : LinearIndependent K X.A.col :=
  (rank_eq_ncols_iff_linearIndependent_col X.A).mp X.hRank

theorem mulVec_injective (X : ColsObj K) : Function.Injective X.A.mulVec := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]; exact X.hRank

/-- Full column rank implies left-cancellation for matrix multiplication. -/
theorem mul_left_cancel (X : ColsObj K) {k : ℕ} {F₁ F₂ : Matrix (Fin X.n) (Fin k) K}
    (h : X.A * F₁ = X.A * F₂) : F₁ = F₂ := by
  ext i j
  have hcol : X.A *ᵥ (fun r => F₁ r j) = X.A *ᵥ (fun r => F₂ r j) := funext fun r => by
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun h r) j
  exact congrFun (X.mulVec_injective hcol) i

/-- Every full-column-rank matrix `X.A` over a field admits a left inverse `L` with
`L * X.A = 1`. -/
theorem exists_left_inv (X : ColsObj K) : ∃ L : Matrix (Fin X.n) (Fin X.m) K, L * X.A = 1 := by
  have hsurj : Function.Surjective X.A.vecMul := by
    rw [Matrix.vecMul_surjective_iff_rank_eq_card, Fintype.card_fin]; exact X.hRank
  choose row hrow using fun i : Fin X.n => hsurj ((1 : Matrix (Fin X.n) (Fin X.n) K) i)
  refine ⟨Matrix.of row, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (hrow i) j

/-- Canonical coordinate isomorphism `(Fin X.n → K) ≃ₗ[K] Col(X.A)` (`matrix2morphismII.tex`,
line 743). -/
noncomputable def colSpaceEquiv (X : ColsObj K) :
    (Fin X.n → K) ≃ₗ[K] Submodule.span K (Set.range X.A.col) :=
  (LinearEquiv.ofInjective X.A.mulVecLin X.mulVec_injective).trans
    (LinearEquiv.ofEq _ _ (Matrix.range_mulVecLin X.A))

@[simp] theorem colSpaceEquiv_apply (X : ColsObj K) (v : Fin X.n → K) :
    (X.colSpaceEquiv v : Fin X.m → K) = X.A *ᵥ v := by rfl

end
end ColsObj

/-- A raw morphism `T : A ⟶ B` in `ColsRaw`: a `B.m × A.m` matrix `T` such that there exists
`F : Matrix (Fin B.n) (Fin A.n) K` with `B.A * F = T * A.A`. -/
abbrev ColsRawHom {K : Type u} [Field K] (A B : ColsObj K) : Type u :=
  { T : Matrix (Fin B.m) (Fin A.m) K //
    ∃ F : Matrix (Fin B.n) (Fin A.n) K, B.A * F = T * A.A }

/-- Composition of raw morphisms in `ColsRaw` and `Cols`. -/
@[expose] def ColsRawHom.comp {K : Type u} [Field K] {A B C : ColsObj K}
    (T : ColsRawHom A B) (S : ColsRawHom B C) : ColsRawHom A C :=
  ⟨S.val * T.val, by
    obtain ⟨F, hF⟩ := T.property
    obtain ⟨G, hG⟩ := S.property
    exact ⟨G * F, by rw [← Matrix.mul_assoc, hG, Matrix.mul_assoc, hF, ← Matrix.mul_assoc]⟩⟩

/-- Canonical raw morphism `ColsObj.ofId K n.dim ⟶ ColsObj.ofId K m.dim` from `F : n ⟶ m`. -/
@[expose] def ColsRawHom.ofIdMap {K : Type u} [Field K] {n m : M1Obj K} (F : n ⟶ m) :
    ColsRawHom (ColsObj.ofId K n.dim) (ColsObj.ofId K m.dim) :=
  ⟨M1Obj.toMatrix F, ⟨M1Obj.toMatrix F, by
    change (1 : Matrix _ _ K) * M1Obj.toMatrix F = M1Obj.toMatrix F * 1
    rw [Matrix.one_mul, Matrix.mul_one]⟩⟩

/-- The unique coordinate matrix `F` determined by `B.A * F = T.val * A.A`. -/
noncomputable def colsRawFactor {K : Type u} [Field K] {A B : ColsObj K}
    (T : ColsRawHom A B) : Matrix (Fin B.n) (Fin A.n) K :=
  Classical.choose T.property

theorem colsRawFactor_spec {K : Type u} [Field K] {A B : ColsObj K} (T : ColsRawHom A B) :
    B.A * colsRawFactor T = T.val * A.A :=
  Classical.choose_spec T.property

theorem colsRawFactor_unique {K : Type u} [Field K] {A B : ColsObj K}
    (T : ColsRawHom A B) {F : Matrix (Fin B.n) (Fin A.n) K} (h : B.A * F = T.val * A.A) :
    colsRawFactor T = F :=
  B.mul_left_cancel ((colsRawFactor_spec T).trans h.symm)

/-- Objects of the unquotiented category `ColsRaw` over a field `K`. -/
@[ext]
structure ColsRawObj (K : Type u) [Field K] : Type u where
  /-- The underlying full-column-rank matrix object. -/
  toCols : ColsObj K

namespace ColsRawObj
variable {K : Type u} [Field K]

instance instCategory : Category.{u, u} (ColsRawObj K) where
  Hom A B := ColsRawHom A.toCols B.toCols
  id A := ⟨1, ⟨1, by simp⟩⟩
  comp := ColsRawHom.comp
  id_comp T := Subtype.ext (Matrix.mul_one T.val)
  comp_id T := Subtype.ext (Matrix.one_mul T.val)
  assoc T S U := Subtype.ext (Matrix.mul_assoc U.val S.val T.val).symm

theorem id_val (A : ColsRawObj K) : (𝟙 A : A ⟶ A).val = 1 := rfl
theorem comp_val {A B C : ColsRawObj K} (T : A ⟶ B) (S : B ⟶ C) :
    (T ≫ S).val = S.val * T.val := rfl

end ColsRawObj

/-- Functor `QRaw : ColsRawObj K ⥤ M1Obj K` sending `A` to `A.n` and `T` to its unique factor. -/
@[expose] noncomputable def QRaw (K : Type u) [Field K] : ColsRawObj K ⥤ M1Obj K where
  obj A := M1Obj.of A.toCols.n
  map T := colsRawFactor T
  map_id A := colsRawFactor_unique (𝟙 A) (by
    change A.toCols.A * (1 : Matrix (Fin A.toCols.n) (Fin A.toCols.n) K) = 1 * A.toCols.A; simp)
  map_comp {A B C} T S := colsRawFactor_unique (T ≫ S) (by
    change C.toCols.A * (colsRawFactor S * colsRawFactor T) = (S.val * T.val) * A.toCols.A
    rw [← Matrix.mul_assoc, colsRawFactor_spec S, Matrix.mul_assoc, colsRawFactor_spec T,
      ← Matrix.mul_assoc])

/-- Functor `IRaw : M1Obj K ⥤ ColsRawObj K` sending `n` to the `n × n` identity matrix. -/
@[expose] def IRaw (K : Type u) [Field K] : M1Obj K ⥤ ColsRawObj K where
  obj n := ⟨ColsObj.ofId K n.dim⟩
  map F := ColsRawHom.ofIdMap F
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem QRaw_obj {K : Type u} [Field K] (A : ColsRawObj K) :
    (QRaw K).obj A = M1Obj.of A.toCols.n := rfl
@[simp] theorem QRaw_map {K : Type u} [Field K] {A B : ColsRawObj K} (T : A ⟶ B) :
    (QRaw K).map T = colsRawFactor T := rfl
@[simp] theorem IRaw_obj {K : Type u} [Field K] (n : M1Obj K) :
    (IRaw K).obj n = ⟨ColsObj.ofId K n.dim⟩ := rfl
@[simp] theorem IRaw_map_val {K : Type u} [Field K] {n m : M1Obj K} (F : n ⟶ m) :
    ((IRaw K).map F).val = M1Obj.toMatrix F := rfl

theorem IRaw_comp_QRaw (K : Type u) [Field K] : IRaw K ⋙ QRaw K = 𝟭 (M1Obj K) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun n m F =>
    heq_of_eq (colsRawFactor_unique (ColsRawHom.ofIdMap F) (by
      change (1 : Matrix (Fin m.dim) (Fin m.dim) K) * M1Obj.toMatrix F = M1Obj.toMatrix F * 1
      rw [Matrix.one_mul, Matrix.mul_one]))

/-! #### Counterexample on Unquotiented `ColsRaw` -/

/-- Counterexample matrix `A = !![1, 0; 0, 1; 0, 0]` of size `3 × 2` and rank `2` over `K`. -/
@[expose] def colsCounterexampleMat (K : Type u) [Field K] : Matrix (Fin 3) (Fin 2) K :=
  !![1, 0; 0, 1; 0, 0]

theorem colsCounterexampleMat_rank (K : Type u) [Field K] :
    (colsCounterexampleMat K).rank = 2 := by
  have hinj : Function.Injective (colsCounterexampleMat K).mulVec := by
    intro v w h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [colsCounterexampleMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext i; fin_cases i
    · exact h0
    · exact h1
  simpa [Fintype.card_fin] using
    (Matrix.rank_eq_card_iff_mulVec_injective (colsCounterexampleMat K)).mpr hinj

/-- The rank-2 matrix `!![1, 0; 0, 1; 0, 0]` as an object of `ColsObj K`. -/
abbrev colsCounterexampleObj (K : Type u) [Field K] : ColsObj K where
  m := 3
  n := 2
  A := colsCounterexampleMat K
  hRank := colsCounterexampleMat_rank K

/-- The rank-2 matrix `!![1, 0; 0, 1; 0, 0]` as an object of `ColsRawObj K`. -/
abbrev colsRawCounterexampleObj (K : Type u) [Field K] : ColsRawObj K :=
  ⟨colsCounterexampleObj K⟩

/-- Counterexample (i): `QRaw` is not faithful on unquotiented `ColsRawObj K`, since
`I_3` and `diag(1, 1, 0)` are distinct endomorphisms of `!![1, 0; 0, 1; 0, 0]` with the same
image `I_2` under `QRaw`. -/
theorem QRaw_not_faithful_witness (K : Type u) [Field K] :
    ∃ T₁ T₂ : colsRawCounterexampleObj K ⟶ colsRawCounterexampleObj K,
      T₁ ≠ T₂ ∧ (QRaw K).map T₁ = (QRaw K).map T₂ := by
  let T₁ : colsRawCounterexampleObj K ⟶ colsRawCounterexampleObj K :=
    𝟙 (colsRawCounterexampleObj K)
  let M₂ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  have hM₂ : colsCounterexampleMat K * (1 : Matrix (Fin 2) (Fin 2) K) =
      M₂ * colsCounterexampleMat K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [colsCounterexampleMat, M₂, Matrix.mul_apply, Fin.sum_univ_three]
  let T₂ : colsRawCounterexampleObj K ⟶ colsRawCounterexampleObj K := ⟨M₂, ⟨1, hM₂⟩⟩
  refine ⟨T₁, T₂, ?_, ?_⟩
  · intro h
    have h22 := congrArg
      (fun f : colsRawCounterexampleObj K ⟶ colsRawCounterexampleObj K => f.val 2 2) h
    simp [T₁, T₂, M₂, ColsRawObj.id_val] at h22
  · have hQ₁ : colsRawFactor T₁ = (1 : Matrix (Fin 2) (Fin 2) K) :=
      colsRawFactor_unique T₁ (by
        change colsCounterexampleMat K * (1 : Matrix (Fin 2) (Fin 2) K) =
          (1 : Matrix (Fin 3) (Fin 3) K) * colsCounterexampleMat K; simp)
    exact hQ₁.trans (colsRawFactor_unique T₂ hM₂).symm

/-- `QRaw K` is not faithful for any field `K`. -/
theorem QRaw_not_faithful (K : Type u) [Field K] : ¬ (QRaw K).Faithful := by
  intro hF
  obtain ⟨T₁, T₂, hne, heq⟩ := QRaw_not_faithful_witness K
  exact hne (hF.map_injective heq)

/-- Counterexample (ii): in unquotiented `ColsRawObj K`, `IRaw (QRaw A)` is not
isomorphic to `A = !![1, 0; 0, 1; 0, 0]`, since no `3 × 2` and `2 × 3` matrices multiply
to `I_3` (rank `3 ≤ 2`). -/
theorem IRaw_QRaw_iso_isEmpty (K : Type u) [Field K] :
    IsEmpty ((IRaw K).obj ((QRaw K).obj (colsRawCounterexampleObj K)) ≅
      colsRawCounterexampleObj K) := by
  refine ⟨fun e => ?_⟩
  let P : Matrix (Fin 3) (Fin 2) K := e.hom.val
  let R : Matrix (Fin 2) (Fin 3) K := e.inv.val
  have hprod : P * R = (1 : Matrix (Fin 3) (Fin 3) K) := congrArg Subtype.val e.inv_hom_id
  have hrank : (3 : ℕ) ≤ 2 := calc
    3 = (1 : Matrix (Fin 3) (Fin 3) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (P * R).rank := congrArg Matrix.rank hprod.symm
    _ ≤ P.rank := Matrix.rank_mul_le_left P R
    _ ≤ 2 := Matrix.rank_le_width P
  omega

/-- Consequently, `QRaw K ⋙ IRaw K` is not naturally isomorphic to `𝟭 (ColsRawObj K)`. -/
theorem QRaw_comp_IRaw_iso_id_isEmpty (K : Type u) [Field K] :
    IsEmpty (QRaw K ⋙ IRaw K ≅ 𝟭 (ColsRawObj K)) :=
  ⟨fun η => (IRaw_QRaw_iso_isEmpty K).false (η.app (colsRawCounterexampleObj K))⟩

/-! #### Repaired Category `Cols K` (Morphisms Modulo Action on `Col(A)`) -/

/-- Equivalence relation on raw morphisms `A ⟶ B` identifying ambient matrices with the same
restriction to the column space `Col(A)` (`T₁ * A = T₂ * A`). -/
@[expose] def colsHomSetoid {K : Type u} [Field K] (A B : ColsObj K) :
    Setoid (ColsRawHom A B) where
  r T₁ T₂ := T₁.val * A.A = T₂.val * A.A
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Morphisms in repaired `Cols K`: raw morphisms modulo agreement on `Col(A)`. -/
abbrev ColsHom {K : Type u} [Field K] (A B : ColsObj K) : Type u :=
  Quotient (colsHomSetoid A B)

/-- Two raw morphisms agree on `Col(A)` iff they induce the same coordinate matrix `F`. -/
theorem colsHom_rel_iff_factor_eq {K : Type u} [Field K] {A B : ColsObj K}
    (T₁ T₂ : ColsRawHom A B) :
    (colsHomSetoid A B).r T₁ T₂ ↔ colsRawFactor T₁ = colsRawFactor T₂ := by
  change T₁.val * A.A = T₂.val * A.A ↔ colsRawFactor T₁ = colsRawFactor T₂
  exact ⟨fun h => B.mul_left_cancel
      ((colsRawFactor_spec T₁).trans (h.trans (colsRawFactor_spec T₂).symm)),
    fun h => by rw [← colsRawFactor_spec T₁, ← colsRawFactor_spec T₂, h]⟩

namespace ColsObj
variable {K : Type u} [Field K]

instance instCategory : Category.{u, u} (ColsObj K) where
  Hom A B := ColsHom A B
  id A := Quotient.mk (colsHomSetoid A A) ⟨1, ⟨1, by simp⟩⟩
  comp {A B C} := Quotient.map₂ (ColsRawHom.comp (A := A) (B := B) (C := C))
    (fun T₁ T₂ hT S₁ S₂ hS => by
      change (S₁.val * T₁.val) * A.A = (S₂.val * T₂.val) * A.A
      obtain ⟨F₁, hF₁⟩ := T₁.property
      calc
        (S₁.val * T₁.val) * A.A = S₁.val * (T₁.val * A.A) := Matrix.mul_assoc _ _ _
        _ = (S₁.val * B.A) * F₁ := by rw [← hF₁, Matrix.mul_assoc]
        _ = (S₂.val * B.A) * F₁ := by rw [hS]
        _ = S₂.val * (T₂.val * A.A) := by rw [Matrix.mul_assoc, hF₁, hT]
        _ = (S₂.val * T₂.val) * A.A := (Matrix.mul_assoc _ _ _).symm)
  id_comp {A B} f := Quotient.inductionOn f fun T => (Quotient.eq (r := colsHomSetoid A B)).mpr
    (by
      change (T.val * (1 : Matrix (Fin A.m) (Fin A.m) K)) * A.A = T.val * A.A
      rw [Matrix.mul_one])
  comp_id {A B} f := Quotient.inductionOn f fun T => (Quotient.eq (r := colsHomSetoid A B)).mpr
    (by
      change ((1 : Matrix (Fin B.m) (Fin B.m) K) * T.val) * A.A = T.val * A.A
      rw [Matrix.one_mul])
  assoc {A B C D} f g h := Quotient.inductionOn₃ f g h fun T S U =>
    (Quotient.eq (r := colsHomSetoid A D)).mpr (by
      change (U.val * (S.val * T.val)) * A.A = ((U.val * S.val) * T.val) * A.A
      simp only [Matrix.mul_assoc])

/-- Quotient constructor sending a raw morphism `T : ColsRawHom A B` to its class in `Cols K`. -/
@[expose] def homMk {A B : ColsObj K} (T : ColsRawHom A B) : A ⟶ B :=
  Quotient.mk (colsHomSetoid A B) T

theorem homMk_eq_iff {A B : ColsObj K} {T₁ T₂ : ColsRawHom A B} :
    homMk T₁ = homMk T₂ ↔ T₁.val * A.A = T₂.val * A.A :=
  Quotient.eq (r := colsHomSetoid A B)

theorem id_def (A : ColsObj K) : (𝟙 A : A ⟶ A) = homMk ⟨1, ⟨1, by simp⟩⟩ := rfl

theorem comp_homMk {A B C : ColsObj K} (T : ColsRawHom A B) (S : ColsRawHom B C) :
    homMk T ≫ homMk S = homMk (ColsRawHom.comp T S) := rfl

end ColsObj

/-- Well-defined functor `colsQ : ColsObj K ⥤ M1Obj K` on the repaired category `Cols K`. -/
@[expose] noncomputable def colsQ (K : Type u) [Field K] : ColsObj K ⥤ M1Obj K where
  obj A := M1Obj.of A.n
  map {A B} := Quotient.lift (colsRawFactor (A := A) (B := B)) fun T₁ T₂ h =>
    (colsHom_rel_iff_factor_eq T₁ T₂).mp h
  map_id A := colsRawFactor_unique ⟨1, ⟨1, by simp⟩⟩ (by
    change A.A * (1 : Matrix (Fin A.n) (Fin A.n) K) = 1 * A.A; simp)
  map_comp {A B C} f g := Quotient.inductionOn₂ f g fun T S =>
    colsRawFactor_unique (ColsRawHom.comp T S) (by
      change C.A * (colsRawFactor S * colsRawFactor T) = (S.val * T.val) * A.A
      rw [← Matrix.mul_assoc, colsRawFactor_spec S, Matrix.mul_assoc, colsRawFactor_spec T,
        ← Matrix.mul_assoc])

/-- Functor `colsI : M1Obj K ⥤ ColsObj K` sending `n` to the `n × n` identity matrix. -/
@[expose] def colsI (K : Type u) [Field K] : M1Obj K ⥤ ColsObj K where
  obj n := ColsObj.ofId K n.dim
  map F := ColsObj.homMk (ColsRawHom.ofIdMap F)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem colsQ_obj {K : Type u} [Field K] (A : ColsObj K) :
    (colsQ K).obj A = M1Obj.of A.n := rfl
@[simp] theorem colsQ_map_homMk {K : Type u} [Field K] {A B : ColsObj K} (T : ColsRawHom A B) :
    (colsQ K).map (ColsObj.homMk T) = colsRawFactor T := rfl
@[simp] theorem colsI_obj {K : Type u} [Field K] (n : M1Obj K) :
    (colsI K).obj n = ColsObj.ofId K n.dim := rfl
@[simp] theorem colsI_map {K : Type u} [Field K] {n m : M1Obj K} (F : n ⟶ m) :
    (colsI K).map F = ColsObj.homMk (ColsRawHom.ofIdMap F) := rfl

theorem colsQ_map_injective {K : Type u} [Field K] {A B : ColsObj K} {f g : A ⟶ B}
    (h : (colsQ K).map f = (colsQ K).map g) : f = g :=
  Quotient.inductionOn₂ f g (fun T₁ T₂ h =>
    ColsObj.homMk_eq_iff.mpr ((colsHom_rel_iff_factor_eq T₁ T₂).mpr h)) h

/-- Compatibility of `ColsObj.colSpaceEquiv` with morphisms in `Cols K`. -/
theorem colsQ_colSpaceEquiv_compat {K : Type u} [Field K] {A B : ColsObj K}
    (T : ColsRawHom A B) (v : Fin A.n → K) :
    T.val *ᵥ (A.colSpaceEquiv v : Fin A.m → K) =
      (B.colSpaceEquiv (M1Obj.toMatrix ((colsQ K).map (ColsObj.homMk T)) *ᵥ v) :
        Fin B.m → K) := by
  change T.val *ᵥ (A.A *ᵥ v) = B.A *ᵥ (colsRawFactor T *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, colsRawFactor_spec T]

/-- Exact composite identity `colsI ⋙ colsQ = 𝟭 (M1Obj K)`. -/
theorem colsI_comp_colsQ (K : Type u) [Field K] : colsI K ⋙ colsQ K = 𝟭 (M1Obj K) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun n m F =>
    heq_of_eq (colsRawFactor_unique (ColsRawHom.ofIdMap F) (by
      change (1 : Matrix (Fin m.dim) (Fin m.dim) K) * M1Obj.toMatrix F = M1Obj.toMatrix F * 1
      rw [Matrix.one_mul, Matrix.mul_one]))

/-- Canonical isomorphism `ColsObj.ofId K A.n ≅ A` (i.e. `colsI (colsQ A) ≅ A`) in `Cols K`. -/
noncomputable def colsUnitComponent {K : Type u} [Field K] (A : ColsObj K) :
    ColsObj.ofId K A.n ≅ A := by
  let L : Matrix (Fin A.n) (Fin A.m) K := Classical.choose A.exists_left_inv
  have hL : L * A.A = 1 := Classical.choose_spec A.exists_left_inv
  refine
    { hom := ColsObj.homMk ⟨A.A, ⟨1, by simp⟩⟩
      inv := ColsObj.homMk ⟨L, ⟨1, by simpa using hL.symm⟩⟩
      hom_inv_id := ColsObj.homMk_eq_iff.mpr (by
        change (L * A.A) * (1 : Matrix (Fin A.n) (Fin A.n) K) = 1 * 1; rw [hL])
      inv_hom_id := ColsObj.homMk_eq_iff.mpr (by
        change (A.A * L) * A.A = (1 : Matrix (Fin A.m) (Fin A.m) K) * A.A
        rw [Matrix.mul_assoc, hL, Matrix.mul_one, Matrix.one_mul]) }

/-- Natural isomorphism `colsQ K ⋙ colsI K ≅ 𝟭 (ColsObj K)` in the repaired category `Cols K`. -/
noncomputable def colsQ_comp_colsI_iso (K : Type u) [Field K] :
    colsQ K ⋙ colsI K ≅ 𝟭 (ColsObj K) :=
  NatIso.ofComponents (fun A => colsUnitComponent A) fun {A B} f =>
    Quotient.inductionOn f fun T => by
      change ColsObj.homMk
          (ColsRawHom.ofIdMap (n := M1Obj.of A.n) (m := M1Obj.of B.n) (colsRawFactor T)) ≫
          ColsObj.homMk (A := ColsObj.ofId K B.n) (B := B) ⟨B.A, _⟩ =
        ColsObj.homMk (A := ColsObj.ofId K A.n) (B := A) ⟨A.A, _⟩ ≫ ColsObj.homMk T
      apply ColsObj.homMk_eq_iff.mpr
      change (B.A * colsRawFactor T) * (1 : Matrix (Fin A.n) (Fin A.n) K) = (T.val * A.A) * 1
      rw [Matrix.mul_one, Matrix.mul_one, colsRawFactor_spec T]

/-- The equivalence of categories `ColsObj K ≌ M1Obj K` on repaired `Cols K`. -/
noncomputable def colsEquivM1 (K : Type u) [Field K] : ColsObj K ≌ M1Obj K :=
  CategoryTheory.Equivalence.mk (colsQ K) (colsI K)
    (colsQ_comp_colsI_iso K).symm (eqToIso (colsI_comp_colsQ K))

/-! ### 4. The Category `Rows α` -/

/-- Objects of `Rows α` over a linearly ordered type `α`: `m × k` matrices with strictly
lexicographically increasing (hence pairwise distinct) rows. -/
structure RowsObj (α : Type u) [LinearOrder α] : Type u where
  /-- Number of rows (cardinality of the represented finite set). -/
  m : ℕ
  /-- Number of columns (tuple length of each row entry). -/
  k : ℕ
  /-- Underlying `m × k` matrix. -/
  A : Matrix (Fin m) (Fin k) α
  /-- Strictly lexicographically increasing rows. -/
  hLex : ∀ i j : Fin m, i < j → Pi.Lex (· < ·) (· < ·) (A i) (A j)

namespace RowsObj
variable {α : Type u} [LinearOrder α]

/-- Strictly lexicographically increasing rows are pairwise distinct. -/
theorem rows_injective (X : RowsObj α) : Function.Injective X.A := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, _, hltc⟩ := X.hLex i j hlt; exact (ne_of_lt hltc) (congrFun hij c)
  · obtain ⟨c, _, hltc⟩ := X.hLex j i hgt; exact (ne_of_lt hltc) (congrFun hij.symm c)

instance instCategory : Category.{0, u} (RowsObj α) where
  Hom A B := Fin A.m → Fin B.m
  id _ := id
  comp u v := v ∘ u
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem id_def (A : RowsObj α) : (𝟙 A : Fin A.m → Fin A.m) = id := rfl
theorem comp_def {A B C : RowsObj α} (u : A ⟶ B) (v : B ⟶ C) :
    (u ≫ v : Fin A.m → Fin C.m) = v ∘ u := rfl
@[simp] theorem id_apply (A : RowsObj α) (i : Fin A.m) : (𝟙 A : A ⟶ A) i = i := rfl
@[simp] theorem comp_apply {A B C : RowsObj α} (u : A ⟶ B) (v : B ⟶ C) (i : Fin A.m) :
    (u ≫ v) i = v (u i) := rfl

/-- Row-selection action `A(i, :) ↦ B(v(i), :)` of `v : A ⟶ B` in `Rows α`
(`matrix2morphismII.tex`, line 434). -/
def rowAction {A B : RowsObj α} (v : A ⟶ B) (i : Fin A.m) : Fin B.k → α := B.A (v i)

@[simp] theorem rowAction_apply {A B : RowsObj α} (v : A ⟶ B) (i : Fin A.m) (c : Fin B.k) :
    rowAction v i c = B.A (v i) c := by rfl

/-- Canonical `n × 1` column matrix `[e(1); e(2); ...; e(n)]` in `Rows α` from `e : ℕ ↪o α`. -/
@[expose] def ofCol (e : ℕ ↪o α) (n : ℕ) : RowsObj α where
  m := n
  k := 1
  A := Matrix.of fun (i : Fin n) (_ : Fin 1) => e (i.1 + 1)
  hLex _ _ hij := ⟨0, fun c hc => absurd hc (not_lt_of_ge (Fin.zero_le c)),
    e.strictMono (Nat.add_lt_add_right hij 1)⟩

@[simp] theorem ofCol_m (e : ℕ ↪o α) (n : ℕ) : (ofCol e n).m = n := rfl
@[simp] theorem ofCol_k (e : ℕ ↪o α) (n : ℕ) : (ofCol e n).k = 1 := rfl
@[simp] theorem ofCol_A (e : ℕ ↪o α) (n : ℕ) (i : Fin n) (c : Fin 1) :
    (ofCol e n).A i c = e (i.1 + 1) := rfl

end RowsObj

/-- Functor `rowsQ : RowsObj α ⥤ Idx` sending `A` to `size(A, 1)` and each indexing vector to
itself in `Idx`. -/
@[expose] def rowsQ (α : Type u) [LinearOrder α] : RowsObj α ⥤ Idx where
  obj A := Idx.mk A.m
  map v := Idx.hom v
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functor `rowsIWith e : Idx ⥤ RowsObj α` sending `n` to `[e(1); ...; e(n)]`. -/
@[expose] def rowsIWith {α : Type u} [LinearOrder α] (e : ℕ ↪o α) : Idx ⥤ RowsObj α where
  obj X := RowsObj.ofCol e X.len
  map u := Idx.toFun u
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem rowsQ_obj {α : Type u} [LinearOrder α] (A : RowsObj α) :
    (rowsQ α).obj A = Idx.mk A.m := rfl
@[simp] theorem rowsQ_map {α : Type u} [LinearOrder α] {A B : RowsObj α} (v : A ⟶ B) :
    (rowsQ α).map v = Idx.hom (X := Idx.mk A.m) (Y := Idx.mk B.m) v := rfl
@[simp] theorem rowsIWith_obj {α : Type u} [LinearOrder α] (e : ℕ ↪o α) (X : Idx) :
    (rowsIWith e).obj X = RowsObj.ofCol e X.len := rfl
@[simp] theorem rowsIWith_map {α : Type u} [LinearOrder α] (e : ℕ ↪o α) {X Y : Idx}
    (u : X ⟶ Y) : (rowsIWith e).map u = Idx.toFun u := rfl
theorem rowsIWith_comp_rowsQ {α : Type u} [LinearOrder α] (e : ℕ ↪o α) :
    rowsIWith e ⋙ rowsQ α = 𝟭 Idx := rfl

/-- Natural isomorphism `rowsQ α ⋙ rowsIWith e ≅ 𝟭 (RowsObj α)`. -/
def rowsQ_comp_rowsIWith_iso {α : Type u} [LinearOrder α] (e : ℕ ↪o α) :
    rowsQ α ⋙ rowsIWith e ≅ 𝟭 (RowsObj α) :=
  NatIso.ofComponents (fun _ => ⟨id, id, rfl, rfl⟩) fun _ => rfl

/-- Equivalence `RowsObj α ≌ Idx` for any linearly ordered type `α` with `e : ℕ ↪o α`. -/
def rowsEquivIdxWith {α : Type u} [LinearOrder α] (e : ℕ ↪o α) : RowsObj α ≌ Idx :=
  CategoryTheory.Equivalence.mk (rowsQ α) (rowsIWith e)
    (rowsQ_comp_rowsIWith_iso e).symm (eqToIso (rowsIWith_comp_rowsQ e))

section RowsOrderedRing
variable (α : Type u) [Semiring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Canonical functor `rowsI : Idx ⥤ RowsObj α` sending `n` to `[1; 2; ...; n]` for any strictly
ordered semiring `α` (such as `ℕ`, `ℤ`, `ℚ`, or `ℝ`). -/
@[expose] def rowsI : Idx ⥤ RowsObj α := rowsIWith (Nat.castOrderEmbedding : ℕ ↪o α)

@[simp] theorem rowsI_obj (X : Idx) :
    (rowsI α).obj X = RowsObj.ofCol (Nat.castOrderEmbedding : ℕ ↪o α) X.len := rfl
@[simp] theorem rowsI_map {X Y : Idx} (u : X ⟶ Y) : (rowsI α).map u = Idx.toFun u := rfl
theorem rowsI_comp_rowsQ : rowsI α ⋙ rowsQ α = 𝟭 Idx := rfl

/-- Canonical natural isomorphism `rowsQ α ⋙ rowsI α ≅ 𝟭 (RowsObj α)`. -/
def rowsQ_comp_rowsI_iso : rowsQ α ⋙ rowsI α ≅ 𝟭 (RowsObj α) :=
  rowsQ_comp_rowsIWith_iso (Nat.castOrderEmbedding : ℕ ↪o α)

/-- Canonical equivalence `RowsObj α ≌ Idx` over a strictly ordered semiring `α`. -/
def rowsEquivIdx : RowsObj α ≌ Idx :=
  rowsEquivIdxWith (Nat.castOrderEmbedding : ℕ ↪o α)

end RowsOrderedRing

end Papers.arxiv_2609_04982
