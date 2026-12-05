module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.LoewyForm

import Mathlib.Tactic.FinCases

/-!
# Three-Layer Block Matrix Algebra and Binary Stack Construction

Formalizes the three-layer lower block-triangular matrix calculus, centralizer block structure,
generated three-layer algebras, and the binary stack construction `A₁ ⋆ A₂` of Ma\l{}gorzata
Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, Sections 2.2--2.3
and Section 3, lines 373--575 and 681--954):

1. Three-layer index partition `Matrix.threeLayerIdx`, block equivalence `Matrix.threeLayerEquiv`,
   layer embeddings `Matrix.threeLayerIn0`, `Matrix.threeLayerIn1`, `Matrix.threeLayerIn2`, and
   `Matrix.threeLayerMatrix` (`_mul`, `_add`, `_smul`, `_one`, `_zero`, `_injective`,
   `_sub_scalar_cube_eq_zero`).
2. Ambient and socle three-layer subalgebras (`Matrix.threeLayerSocleSubalgebra`,
   `Matrix.threeLayerAmbientSubalgebra`), middle diagonal blocks `Matrix.threeLayerMidMatrix`, and
   centralizer characterization (`Matrix.exists_threeLayer_blocks_of_commute_socle`,
   `Matrix.commute_threeLayer_add_mid_iff`).
3. Generated three-layer subalgebras `Matrix.threeLayerGenSubalgebra` (commutativity, locality,
   dimension `1 + d + n₁ n₃`, and Loewy signature `(n₁, s, n₃)`).
4. Binary stack algebra `Matrix.stackSubalgebra` (`A₁ ⋆ A₂`): commutativity, locality, and
   dimension `\dim(A₁ ⋆ A₂) = \dim A₁ + \dim A₂ - (1 + n₁ n₃)`.

## Main declarations

- `Matrix.threeLayerIdx`, `Matrix.threeLayerIdx_def`, `Matrix.threeLayerEquiv`,
  `Matrix.threeLayerIn0`, `Matrix.threeLayerIn1`, `Matrix.threeLayerIn2`,
  `Matrix.threeLayerMatrix`, `Matrix.threeLayerMatrix_def`, `Matrix.threeLayerMatrix_mul`,
  `Matrix.threeLayerMatrix_injective`, `Matrix.threeLayerMatrix_eq_iff`,
  `Matrix.threeLayerMatrix_sub_scalar_cube_eq_zero`.
- `Matrix.threeLayerFromRows`, `Matrix.threeLayerFromCols`,
  `Matrix.threeLayerSocleSubalgebra`, `Matrix.threeLayerAmbientSubalgebra`,
  `Matrix.threeLayerMidMatrix`, `Matrix.exists_threeLayer_blocks_of_commute_socle`,
  `Matrix.commute_threeLayer_add_mid_iff`.
- `Matrix.threeLayerGenSubalgebra`, `Matrix.isMulCommutative_threeLayerGen`,
  `Matrix.isLocalRing_threeLayerGen`, `Matrix.finrank_threeLayerGen`,
  `Matrix.nilpotencyDegree_threeLayerGen`, `Matrix.loewySig_threeLayerGen`.
- `Matrix.stackSubalgebra`, `Matrix.mem_stackSubalgebra_iff`,
  `Matrix.stackSubalgebra_le_threeLayerAmbient`,
  `Matrix.threeLayerSocleSubalgebra_le_stackSubalgebra`, `Matrix.isMulCommutative_stackSubalgebra`,
  `Matrix.isLocalRing_stackSubalgebra`, `Matrix.finrank_stackSubalgebra`.

## Source correspondence

Corresponds to `Stack_simplified.tex` (`arXiv:2605.01387v4`):
- Lines 373--462 (Section 2.2, The cube-zero case): `Matrix.threeLayerIdx`,
  `Matrix.threeLayerMatrix`, `Matrix.threeLayerGenSubalgebra`, `Matrix.finrank_threeLayerGen`,
  `Matrix.nilpotencyDegree_and_loewySig_threeLayerGen`.
- Lines 496--575 (Proposition, Reduced centralizer criterion):
  `Matrix.exists_threeLayer_blocks_of_commute_socle`, `Matrix.commute_threeLayer_add_mid_iff`.
- Lines 681--954 (Section 3, Stack algebras): `Matrix.stackSubalgebra`,
  `Matrix.isMulCommutative_stackSubalgebra`, `Matrix.isLocalRing_stackSubalgebra`,
  `Matrix.finrank_stackSubalgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2605_01387

open _root_.Subalgebra _root_.Matrix _root_.IsLocalRing
open scoped Matrix

namespace Matrix

/-! ### 1. Three-Layer Block Matrices -/

section ThreeLayer

/-- Three-layer block partition index `Fin (n₁ + s + n₃) → Fin 3`. -/
def threeLayerIdx (n₁ s n₃ : ℕ) (i : Fin (n₁ + s + n₃)) : Fin 3 :=
  if i.1 < n₁ then 0 else if i.1 < n₁ + s then 1 else 2

/-- Definitional equation for `Matrix.threeLayerIdx`. -/
theorem threeLayerIdx_def (n₁ s n₃ : ℕ) (i : Fin (n₁ + s + n₃)) :
    threeLayerIdx n₁ s n₃ i = if i.1 < n₁ then 0 else if i.1 < n₁ + s then 1 else 2 := rfl

/-- Canonical equivalence `(Fin n₁ ⊕ Fin s) ⊕ Fin n₃ ≃ Fin (n₁ + s + n₃)`. -/
def threeLayerEquiv (n₁ s n₃ : ℕ) : (Fin n₁ ⊕ Fin s) ⊕ Fin n₃ ≃ Fin (n₁ + s + n₃) :=
  (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Embedding of layer `0` (`Fin n₁`) into `Fin (n₁ + s + n₃)`. -/
def threeLayerIn0 (n₁ s n₃ : ℕ) (i : Fin n₁) : Fin (n₁ + s + n₃) :=
  threeLayerEquiv n₁ s n₃ (Sum.inl (Sum.inl i))

/-- Embedding of layer `1` (`Fin s`) into `Fin (n₁ + s + n₃)`. -/
def threeLayerIn1 (n₁ s n₃ : ℕ) (i : Fin s) : Fin (n₁ + s + n₃) :=
  threeLayerEquiv n₁ s n₃ (Sum.inl (Sum.inr i))

/-- Embedding of layer `2` (`Fin n₃`) into `Fin (n₁ + s + n₃)`. -/
def threeLayerIn2 (n₁ s n₃ : ℕ) (i : Fin n₃) : Fin (n₁ + s + n₃) :=
  threeLayerEquiv n₁ s n₃ (Sum.inr i)

@[simp] theorem val_threeLayerIn0 (n₁ s n₃ : ℕ) (i : Fin n₁) :
    (threeLayerIn0 n₁ s n₃ i).1 = i.1 := by simp [threeLayerIn0, threeLayerEquiv]
@[simp] theorem val_threeLayerIn1 (n₁ s n₃ : ℕ) (i : Fin s) :
    (threeLayerIn1 n₁ s n₃ i).1 = n₁ + i.1 := by simp [threeLayerIn1, threeLayerEquiv]
@[simp] theorem val_threeLayerIn2 (n₁ s n₃ : ℕ) (i : Fin n₃) :
    (threeLayerIn2 n₁ s n₃ i).1 = n₁ + s + i.1 := by simp [threeLayerIn2, threeLayerEquiv]
@[simp] theorem threeLayerIn0_inj (n₁ s n₃ : ℕ) {i j : Fin n₁} :
    threeLayerIn0 n₁ s n₃ i = threeLayerIn0 n₁ s n₃ j ↔ i = j := by simp [threeLayerIn0]
@[simp] theorem threeLayerIn1_inj (n₁ s n₃ : ℕ) {i j : Fin s} :
    threeLayerIn1 n₁ s n₃ i = threeLayerIn1 n₁ s n₃ j ↔ i = j := by simp [threeLayerIn1]
@[simp] theorem threeLayerIn2_inj (n₁ s n₃ : ℕ) {i j : Fin n₃} :
    threeLayerIn2 n₁ s n₃ i = threeLayerIn2 n₁ s n₃ j ↔ i = j := by simp [threeLayerIn2]

/-- Partition a sum over `Fin (n₁ + s + n₃)` into layers `0`, `1`, and `2`. -/
theorem sum_threeLayer {M : Type*} [AddCommMonoid M] (n₁ s n₃ : ℕ)
    (f : Fin (n₁ + s + n₃) → M) :
    ∑ k : Fin (n₁ + s + n₃), f k = (∑ k : Fin n₁, f (threeLayerIn0 n₁ s n₃ k)) +
      (∑ k : Fin s, f (threeLayerIn1 n₁ s n₃ k)) + (∑ k : Fin n₃, f (threeLayerIn2 n₁ s n₃ k)) := by
  rw [← Equiv.sum_comp (threeLayerEquiv n₁ s n₃), Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

/-- Blockwise extensionality for matrices on `Fin (n₁ + s + n₃)`. -/
theorem threeLayer_mat_ext {K : Type*} {n₁ s n₃ : ℕ}
    {M N : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K}
    (h00 : ∀ i j, M (threeLayerIn0 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j) =
      N (threeLayerIn0 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j))
    (h01 : ∀ i j, M (threeLayerIn0 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) =
      N (threeLayerIn0 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j))
    (h02 : ∀ i j, M (threeLayerIn0 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j) =
      N (threeLayerIn0 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j))
    (h10 : ∀ i j, M (threeLayerIn1 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j) =
      N (threeLayerIn1 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j))
    (h11 : ∀ i j, M (threeLayerIn1 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) =
      N (threeLayerIn1 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j))
    (h12 : ∀ i j, M (threeLayerIn1 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j) =
      N (threeLayerIn1 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j))
    (h20 : ∀ i j, M (threeLayerIn2 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j) =
      N (threeLayerIn2 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j))
    (h21 : ∀ i j, M (threeLayerIn2 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) =
      N (threeLayerIn2 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j))
    (h22 : ∀ i j, M (threeLayerIn2 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j) =
      N (threeLayerIn2 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j)) : M = N := by
  ext x y; obtain ⟨(i | i) | i, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x <;>
    obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective y
  exacts [h00 i j, h01 i j, h02 i j, h10 i j, h11 i j, h12 i j, h20 i j, h21 i j, h22 i j]

/-- Three-layer lower block-triangular matrix with scalar diagonal `α • 1` and lower blocks `A`
in `(1, 0)`, `B` in `(2, 1)`, and `S` in `(2, 0)`. -/
def threeLayerMatrix {K : Type*} [Zero K] (n₁ s n₃ : ℕ) (α : K) (A : Matrix (Fin s) (Fin n₁) K)
    (B : Matrix (Fin n₃) (Fin s) K) (S : Matrix (Fin n₃) (Fin n₁) K) :
    Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K :=
  Matrix.of fun x y ↦ match (threeLayerEquiv n₁ s n₃).symm x, (threeLayerEquiv n₁ s n₃).symm y with
    | .inl (.inl i), .inl (.inl j) => if i = j then α else 0
    | .inl (.inr i), .inl (.inl j) => A i j
    | .inl (.inr i), .inl (.inr j) => if i = j then α else 0
    | .inr i,        .inl (.inl j) => S i j
    | .inr i,        .inl (.inr j) => B i j
    | .inr i,        .inr j        => if i = j then α else 0
    | _,             _             => 0

/-- Definitional entry formula for `Matrix.threeLayerMatrix`. -/
theorem threeLayerMatrix_def {K : Type*} [Zero K] (n₁ s n₃ : ℕ) (α : K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) (x y : Fin (n₁ + s + n₃)) :
    threeLayerMatrix n₁ s n₃ α A B S x y =
      match (threeLayerEquiv n₁ s n₃).symm x, (threeLayerEquiv n₁ s n₃).symm y with
      | .inl (.inl i), .inl (.inl j) => if i = j then α else 0
      | .inl (.inr i), .inl (.inl j) => A i j
      | .inl (.inr i), .inl (.inr j) => if i = j then α else 0
      | .inr i,        .inl (.inl j) => S i j
      | .inr i,        .inl (.inr j) => B i j
      | .inr i,        .inr j        => if i = j then α else 0
      | _,             _             => 0 := rfl

section ThreeLayerEval
variable {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (α : K)
  (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K) (S : Matrix (Fin n₃) (Fin n₁) K)
@[simp, grind =] theorem threeLayerMatrix_apply_00 (i j : Fin n₁) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn0 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j) =
      if i = j then α else 0 := by simp [threeLayerMatrix_def, threeLayerIn0]
@[simp, grind =] theorem threeLayerMatrix_apply_01 (i : Fin n₁) (j : Fin s) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn0 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) = 0 :=
  by simp [threeLayerMatrix_def, threeLayerIn0, threeLayerIn1]
@[simp, grind =] theorem threeLayerMatrix_apply_02 (i : Fin n₁) (j : Fin n₃) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn0 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j) = 0 :=
  by simp [threeLayerMatrix_def, threeLayerIn0, threeLayerIn2]
@[simp, grind =] theorem threeLayerMatrix_apply_10 (i : Fin s) (j : Fin n₁) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn1 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j) = A i j :=
  by simp [threeLayerMatrix_def, threeLayerIn1, threeLayerIn0]
@[simp, grind =] theorem threeLayerMatrix_apply_11 (i j : Fin s) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn1 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) =
      if i = j then α else 0 := by simp [threeLayerMatrix_def, threeLayerIn1]
@[simp, grind =] theorem threeLayerMatrix_apply_12 (i : Fin s) (j : Fin n₃) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn1 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j) = 0 :=
  by simp [threeLayerMatrix_def, threeLayerIn1, threeLayerIn2]
@[simp, grind =] theorem threeLayerMatrix_apply_20 (i : Fin n₃) (j : Fin n₁) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn2 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j) = S i j :=
  by simp [threeLayerMatrix_def, threeLayerIn2, threeLayerIn0]
@[simp, grind =] theorem threeLayerMatrix_apply_21 (i : Fin n₃) (j : Fin s) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn2 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) = B i j :=
  by simp [threeLayerMatrix_def, threeLayerIn2, threeLayerIn1]
@[simp, grind =] theorem threeLayerMatrix_apply_22 (i j : Fin n₃) :
    threeLayerMatrix n₁ s n₃ α A B S (threeLayerIn2 n₁ s n₃ i) (threeLayerIn2 n₁ s n₃ j) =
      if i = j then α else 0 := by simp [threeLayerMatrix_def, threeLayerIn2]
@[simp, grind =] theorem threeLayerMatrix_apply_diag (x : Fin (n₁ + s + n₃)) :
    threeLayerMatrix n₁ s n₃ α A B S x x = α := by
  obtain ⟨(i | i) | i, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x <;>
    simp [threeLayerMatrix_def]
end ThreeLayerEval

@[simp] theorem threeLayerMatrix_zero {K : Type*} [Zero K] (n₁ s n₃ : ℕ) :
    threeLayerMatrix n₁ s n₃ (0 : K) 0 0 0 = 0 := by apply threeLayer_mat_ext <;> intro i j <;> simp
@[simp] theorem threeLayerMatrix_one {K : Type*} [Zero K] [One K] (n₁ s n₃ : ℕ) :
    threeLayerMatrix n₁ s n₃ (1 : K) 0 0 0 = 1 := by
  apply threeLayer_mat_ext <;> intro i j <;>
    simp [threeLayerMatrix_def, threeLayerIn0, threeLayerIn1, threeLayerIn2, Matrix.one_apply]
@[simp] theorem threeLayerMatrix_add {K : Type*} [AddZeroClass K] (n₁ s n₃ : ℕ) (α α' : K)
    (A A' : Matrix (Fin s) (Fin n₁) K) (B B' : Matrix (Fin n₃) (Fin s) K)
    (S S' : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerMatrix n₁ s n₃ α A B S + threeLayerMatrix n₁ s n₃ α' A' B' S' =
      threeLayerMatrix n₁ s n₃ (α + α') (A + A') (B + B') (S + S') := by
  apply threeLayer_mat_ext <;> intro i j <;> simp <;> split_ifs <;> simp
@[simp] theorem threeLayerMatrix_neg {K : Type*} [AddGroup K] (n₁ s n₃ : ℕ) (α : K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) :
    -threeLayerMatrix n₁ s n₃ α A B S = threeLayerMatrix n₁ s n₃ (-α) (-A) (-B) (-S) := by
  apply threeLayer_mat_ext <;> intro i j <;> simp <;> split_ifs <;> simp
@[simp] theorem threeLayerMatrix_sub {K : Type*} [AddGroup K] (n₁ s n₃ : ℕ) (α α' : K)
    (A A' : Matrix (Fin s) (Fin n₁) K) (B B' : Matrix (Fin n₃) (Fin s) K)
    (S S' : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerMatrix n₁ s n₃ α A B S - threeLayerMatrix n₁ s n₃ α' A' B' S' =
      threeLayerMatrix n₁ s n₃ (α - α') (A - A') (B - B') (S - S') := by
  apply threeLayer_mat_ext <;> intro i j <;> simp [sub_eq_add_neg] <;> split_ifs <;> simp
@[simp] theorem threeLayerMatrix_smul {R K : Type*} [Zero K] [SMulZeroClass R K] (n₁ s n₃ : ℕ)
    (c : R) (α : K) (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) : c • threeLayerMatrix n₁ s n₃ α A B S =
      threeLayerMatrix n₁ s n₃ (c • α) (c • A) (c • B) (c • S) := by
  apply threeLayer_mat_ext <;> intro i j <;> simp

/-- Scalar matrices equal `threeLayerMatrix n₁ s n₃ r 0 0 0`. -/
theorem algebraMap_eq_threeLayerMatrix {K : Type*} [CommSemiring K] (n₁ s n₃ : ℕ) (r : K) :
    algebraMap K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) r =
      threeLayerMatrix n₁ s n₃ r 0 0 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← threeLayerMatrix_one, threeLayerMatrix_smul,
    smul_eq_mul, mul_one]; simp

@[simp] theorem threeLayerMatrix_mul {K : Type*} [CommSemiring K] (n₁ s n₃ : ℕ) (α α' : K)
    (A A' : Matrix (Fin s) (Fin n₁) K) (B B' : Matrix (Fin n₃) (Fin s) K)
    (S S' : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerMatrix n₁ s n₃ α A B S * threeLayerMatrix n₁ s n₃ α' A' B' S' =
      threeLayerMatrix n₁ s n₃ (α * α') (α • A' + α' • A) (α • B' + α' • B)
        (α • S' + α' • S + B * A') := by
  apply threeLayer_mat_ext <;> intro i j <;>
    simp only [Matrix.mul_apply, sum_threeLayer, threeLayerMatrix_apply_00,
      threeLayerMatrix_apply_01, threeLayerMatrix_apply_02, threeLayerMatrix_apply_10,
      threeLayerMatrix_apply_11, threeLayerMatrix_apply_12, threeLayerMatrix_apply_20,
      threeLayerMatrix_apply_21, threeLayerMatrix_apply_22, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, ite_mul, mul_ite, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] <;> ac_rfl

/-- Extract the `(1, 0)` block of a three-layer matrix. -/
def threeLayerBlock10 {K : Type*} {n₁ s n₃ : ℕ}
    (M : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) : Matrix (Fin s) (Fin n₁) K :=
  Matrix.of fun i j ↦ M (threeLayerIn1 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j)

/-- Extract the `(2, 1)` block of a three-layer matrix. -/
def threeLayerBlock21 {K : Type*} {n₁ s n₃ : ℕ}
    (M : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) : Matrix (Fin n₃) (Fin s) K :=
  Matrix.of fun i j ↦ M (threeLayerIn2 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j)

/-- Extract the `(2, 0)` socle block of a three-layer matrix. -/
def threeLayerBlock20 {K : Type*} {n₁ s n₃ : ℕ}
    (M : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) : Matrix (Fin n₃) (Fin n₁) K :=
  Matrix.of fun i j ↦ M (threeLayerIn2 n₁ s n₃ i) (threeLayerIn0 n₁ s n₃ j)

@[simp] theorem threeLayerBlock10_threeLayerMatrix {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (α : K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerBlock10 (threeLayerMatrix n₁ s n₃ α A B S) = A := by ext i j; simp [threeLayerBlock10]
@[simp] theorem threeLayerBlock21_threeLayerMatrix {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (α : K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerBlock21 (threeLayerMatrix n₁ s n₃ α A B S) = B := by ext i j; simp [threeLayerBlock21]
@[simp] theorem threeLayerBlock20_threeLayerMatrix {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (α : K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerBlock20 (threeLayerMatrix n₁ s n₃ α A B S) = S := by ext i j; simp [threeLayerBlock20]

/-- Injectivity of `Matrix.threeLayerMatrix n₁ s n₃` whenever `1 ≤ n₁ + s + n₃`. -/
theorem threeLayerMatrix_injective {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (hn : 1 ≤ n₁ + s + n₃) :
    Function.Injective (fun p : K × Matrix (Fin s) (Fin n₁) K ×
      Matrix (Fin n₃) (Fin s) K × Matrix (Fin n₃) (Fin n₁) K ↦
      threeLayerMatrix n₁ s n₃ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨α, A, B, S⟩ ⟨α', A', B', S'⟩ h
  have hα : α = α' := by
    simpa only [threeLayerMatrix_apply_diag] using congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simp [hα, by simpa using congrArg threeLayerBlock10 h,
    by simpa using congrArg threeLayerBlock21 h, by simpa using congrArg threeLayerBlock20 h]

/-- Equality criterion for `Matrix.threeLayerMatrix` when `1 ≤ n₁ + s + n₃`. -/
@[simp] theorem threeLayerMatrix_eq_iff {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (hn : 1 ≤ n₁ + s + n₃)
    {α α' : K} {A A' : Matrix (Fin s) (Fin n₁) K} {B B' : Matrix (Fin n₃) (Fin s) K}
    {S S' : Matrix (Fin n₃) (Fin n₁) K} :
    threeLayerMatrix n₁ s n₃ α A B S = threeLayerMatrix n₁ s n₃ α' A' B' S' ↔
      α = α' ∧ A = A' ∧ B = B' ∧ S = S' :=
  ⟨fun h ↦ by simpa [Prod.ext_iff] using
      @threeLayerMatrix_injective K _ n₁ s n₃ hn (α, A, B, S) (α', A', B', S') h,
    fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩

/-- Every three-layer matrix minus its scalar diagonal is nilpotent of degree at most `3`. -/
theorem threeLayerMatrix_sub_scalar_cube_eq_zero {K : Type*} [CommRing K] (n₁ s n₃ : ℕ) (α : K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) :
    (threeLayerMatrix n₁ s n₃ α A B S - algebraMap K _ α) ^ 3 = 0 := by
  rw [algebraMap_eq_threeLayerMatrix, threeLayerMatrix_sub, sub_self, sub_zero, sub_zero, sub_zero,
    pow_three, ← mul_assoc]; simp

/-- Vertical block concatenation `Fin (s₁ + s₂) × Fin n` for stacked middle layers. -/
def threeLayerFromRows {R : Type*} {s₁ s₂ n : ℕ} (A₁ : Matrix (Fin s₁) (Fin n) R)
    (A₂ : Matrix (Fin s₂) (Fin n) R) : Matrix (Fin (s₁ + s₂)) (Fin n) R :=
  Matrix.of fun i j ↦ (finSumFinEquiv.symm i).elim (A₁ · j) (A₂ · j)

/-- Horizontal block concatenation `Fin n × Fin (s₁ + s₂)` for stacked middle layers. -/
def threeLayerFromCols {R : Type*} {n s₁ s₂ : ℕ} (B₁ : Matrix (Fin n) (Fin s₁) R)
    (B₂ : Matrix (Fin n) (Fin s₂) R) : Matrix (Fin n) (Fin (s₁ + s₂)) R :=
  Matrix.of fun i j ↦ (finSumFinEquiv.symm j).elim (B₁ i) (B₂ i)

section ThreeLayerConcat
variable {R M : Type*} {s₁ s₂ n m : ℕ}
@[simp] theorem threeLayerFromRows_zero [Zero R] :
    threeLayerFromRows (0 : Matrix (Fin s₁) (Fin n) R) (0 : Matrix (Fin s₂) (Fin n) R) = 0 := by
  ext i j; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp [threeLayerFromRows]
@[simp] theorem threeLayerFromCols_zero [Zero R] :
    threeLayerFromCols (0 : Matrix (Fin n) (Fin s₁) R) (0 : Matrix (Fin n) (Fin s₂) R) = 0 := by
  ext i j; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [threeLayerFromCols]
@[simp] theorem threeLayerFromRows_add [Add R] (A₁ A₁' : Matrix (Fin s₁) (Fin n) R)
    (A₂ A₂' : Matrix (Fin s₂) (Fin n) R) : threeLayerFromRows A₁ A₂ + threeLayerFromRows A₁' A₂' =
      threeLayerFromRows (A₁ + A₁') (A₂ + A₂') := by
  ext i j; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp [threeLayerFromRows]
@[simp] theorem threeLayerFromCols_add [Add R] (B₁ B₁' : Matrix (Fin n) (Fin s₁) R)
    (B₂ B₂' : Matrix (Fin n) (Fin s₂) R) : threeLayerFromCols B₁ B₂ + threeLayerFromCols B₁' B₂' =
      threeLayerFromCols (B₁ + B₁') (B₂ + B₂') := by
  ext i j; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [threeLayerFromCols]
@[simp] theorem threeLayerFromRows_smul [SMul R M] (c : R) (A₁ : Matrix (Fin s₁) (Fin n) M)
    (A₂ : Matrix (Fin s₂) (Fin n) M) :
    c • threeLayerFromRows A₁ A₂ = threeLayerFromRows (c • A₁) (c • A₂) := by
  ext i j; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp [threeLayerFromRows]
@[simp] theorem threeLayerFromCols_smul [SMul R M] (c : R) (B₁ : Matrix (Fin n) (Fin s₁) M)
    (B₂ : Matrix (Fin n) (Fin s₂) M) :
    c • threeLayerFromCols B₁ B₂ = threeLayerFromCols (c • B₁) (c • B₂) := by
  ext i j; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [threeLayerFromCols]
@[simp] theorem threeLayerFromRows_castAdd (A₁ : Matrix (Fin s₁) (Fin n) R)
    (A₂ : Matrix (Fin s₂) (Fin n) R) (i : Fin s₁) (j : Fin n) :
    threeLayerFromRows A₁ A₂ (Fin.castAdd s₂ i) j = A₁ i j :=
  by simp [threeLayerFromRows, ← finSumFinEquiv_apply_left]
@[simp] theorem threeLayerFromRows_natAdd (A₁ : Matrix (Fin s₁) (Fin n) R)
    (A₂ : Matrix (Fin s₂) (Fin n) R) (i : Fin s₂) (j : Fin n) :
    threeLayerFromRows A₁ A₂ (Fin.natAdd s₁ i) j = A₂ i j :=
  by simp [threeLayerFromRows, ← finSumFinEquiv_apply_right]
@[simp] theorem threeLayerFromCols_castAdd (B₁ : Matrix (Fin n) (Fin s₁) R)
    (B₂ : Matrix (Fin n) (Fin s₂) R) (i : Fin n) (j : Fin s₁) :
    threeLayerFromCols B₁ B₂ i (Fin.castAdd s₂ j) = B₁ i j :=
  by simp [threeLayerFromCols, ← finSumFinEquiv_apply_left]
@[simp] theorem threeLayerFromCols_natAdd (B₁ : Matrix (Fin n) (Fin s₁) R)
    (B₂ : Matrix (Fin n) (Fin s₂) R) (i : Fin n) (j : Fin s₂) :
    threeLayerFromCols B₁ B₂ i (Fin.natAdd s₁ j) = B₂ i j :=
  by simp [threeLayerFromCols, ← finSumFinEquiv_apply_right]
@[simp] theorem threeLayerFromCols_mul_threeLayerFromRows [NonUnitalNonAssocSemiring R]
    (B₁ : Matrix (Fin n) (Fin s₁) R) (B₂ : Matrix (Fin n) (Fin s₂) R)
    (A₁ : Matrix (Fin s₁) (Fin m) R) (A₂ : Matrix (Fin s₂) (Fin m) R) :
    threeLayerFromCols B₁ B₂ * threeLayerFromRows A₁ A₂ = B₁ * A₁ + B₂ * A₂ := by
  ext i j; rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [threeLayerFromCols, threeLayerFromRows, Matrix.mul_apply]
end ThreeLayerConcat

/-- The minimal three-layer subalgebra `K I + \Sigma` generated by scalars and the socle block. -/
def threeLayerSocleSubalgebra (K : Type*) [CommSemiring K] (n₁ s n₃ : ℕ) :
    Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) where
  carrier := {M | ∃ α S, M = threeLayerMatrix n₁ s n₃ α 0 0 S}
  mul_mem' := by rintro _ _ ⟨α, S, rfl⟩ ⟨α', S', rfl⟩; exact ⟨α * α', α • S' + α' • S, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨α, S, rfl⟩ ⟨α', S', rfl⟩; exact ⟨α + α', S + S', by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' r := by exact ⟨r, 0, algebraMap_eq_threeLayerMatrix n₁ s n₃ r⟩
@[simp, grind =] theorem mem_threeLayerSocleSubalgebra_iff {K : Type*} [CommSemiring K]
    {n₁ s n₃ : ℕ} {M : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K} :
    M ∈ threeLayerSocleSubalgebra K n₁ s n₃ ↔ ∃ α S, M = threeLayerMatrix n₁ s n₃ α 0 0 S := Iff.rfl
@[simp] theorem threeLayerSocleSubalgebra_le_iff {K : Type*} [CommSemiring K] {n₁ s n₃ : ℕ}
    {A : Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K)} :
    threeLayerSocleSubalgebra K n₁ s n₃ ≤ A ↔
      ∀ S : Matrix (Fin n₃) (Fin n₁) K, threeLayerMatrix n₁ s n₃ 0 0 0 S ∈ A := by
  refine ⟨fun h S ↦ @h _ ⟨0, S, rfl⟩, fun h M ⟨α, S, hM⟩ ↦ ?_⟩; subst hM
  have hsum := A.add_mem (algebraMap_eq_threeLayerMatrix n₁ s n₃ α ▸ A.algebraMap_mem α) (h S)
  simpa only [threeLayerMatrix_add, add_zero, zero_add] using hsum

/-- The ambient (noncommutative) subalgebra of all three-layer matrices with equal scalar
diagonal blocks. -/
def threeLayerAmbientSubalgebra (K : Type*) [CommSemiring K] (n₁ s n₃ : ℕ) :
    Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) where
  carrier := {M | ∃ α A B S, M = threeLayerMatrix n₁ s n₃ α A B S}
  mul_mem' := by rintro _ _ ⟨α, A, B, S, rfl⟩ ⟨α', A', B', S', rfl⟩
                 exact ⟨α * α', α • A' + α' • A, α • B' + α' • B, α • S' + α' • S + B * A', by simp⟩
  one_mem' := ⟨1, 0, 0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨α, A, B, S, rfl⟩ ⟨α', A', B', S', rfl⟩
                 exact ⟨α + α', A + A', B + B', S + S', by simp⟩
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  algebraMap_mem' r := by exact ⟨r, 0, 0, 0, algebraMap_eq_threeLayerMatrix n₁ s n₃ r⟩
@[simp, grind =] theorem mem_threeLayerAmbientSubalgebra_iff {K : Type*} [CommSemiring K]
    {n₁ s n₃ : ℕ} {M : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K} :
    M ∈ threeLayerAmbientSubalgebra K n₁ s n₃ ↔
      ∃ α A B S, M = threeLayerMatrix n₁ s n₃ α A B S := Iff.rfl

/-- Any commutative subalgebra contained in `threeLayerAmbientSubalgebra` is local. -/
theorem isLocalRing_of_le_threeLayerAmbient {K : Type*} [Field K] {n₁ s n₃ : ℕ}
    (A : Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K)) [IsMulCommutative A]
    (hamb : A ≤ threeLayerAmbientSubalgebra K n₁ s n₃) (hn : 1 ≤ n₁ + s + n₃) : IsLocalRing A := by
  rw [Subalgebra.isLocalRing_iff_forall_isUnit_or_isNilpotent]; refine ⟨by omega, fun M hM ↦ ?_⟩
  obtain ⟨α, A', B', S, rfl⟩ := hamb hM
  have hnil : IsNilpotent (threeLayerMatrix n₁ s n₃ (0 : K) A' B' S) :=
    ⟨3, by simpa using threeLayerMatrix_sub_scalar_cube_eq_zero n₁ s n₃ (0 : K) A' B' S⟩
  by_cases hα : α = 0
  · subst hα; exact Or.inr hnil
  · left
    have h1 : threeLayerMatrix n₁ s n₃ α 0 0 0 ∈ A :=
      algebraMap_eq_threeLayerMatrix n₁ s n₃ α ▸ A.algebraMap_mem α
    have hmem : 1 + α⁻¹ • threeLayerMatrix n₁ s n₃ 0 A' B' S ∈ A :=
      A.add_mem A.one_mem (A.smul_mem (by simpa using A.sub_mem hM h1) α⁻¹)
    have hmul : IsUnit ((algebraMap K A α *
        ⟨1 + α⁻¹ • threeLayerMatrix n₁ s n₃ 0 A' B' S, hmem⟩ : A).1) :=
      ((RingHom.isUnit_map (algebraMap K A) (Ne.isUnit hα)).mul
        ((Subalgebra.isUnit_coe_iff_isUnit A ⟨_, hmem⟩).mp
          (hnil.smul α⁻¹).isUnit_one_add)).map A.val.toRingHom
    have hval : (algebraMap K A α * ⟨1 + α⁻¹ • threeLayerMatrix n₁ s n₃ 0 A' B' S, hmem⟩ : A).1 =
        threeLayerMatrix n₁ s n₃ α A' B' S := by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_eq_threeLayerMatrix]
      rw [mul_add, mul_one, threeLayerMatrix_smul, threeLayerMatrix_mul, threeLayerMatrix_add]
      simp [smul_smul, mul_inv_cancel₀ hα]
    rw [hval] at hmul; exact hmul

/-- Matrix supported strictly in the `(1, 1)` middle diagonal block `Fin s × Fin s`. -/
def threeLayerMidMatrix {K : Type*} [Zero K] (n₁ s n₃ : ℕ) (M : Matrix (Fin s) (Fin s) K) :
    Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K :=
  Matrix.of fun x y ↦ match (threeLayerEquiv n₁ s n₃).symm x, (threeLayerEquiv n₁ s n₃).symm y with
    | .inl (.inr i), .inl (.inr j) => M i j
    | _,             _             => 0

section ThreeLayerMid
variable {K : Type*} [Zero K] {n₁ s n₃ : ℕ} (M : Matrix (Fin s) (Fin s) K)
@[simp, grind =] theorem threeLayerMidMatrix_apply_11 (i j : Fin s) :
    threeLayerMidMatrix n₁ s n₃ M (threeLayerIn1 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) = M i j :=
  by simp [threeLayerMidMatrix, threeLayerIn1]
@[simp] theorem threeLayerMidMatrix_apply_row0 (i : Fin n₁) (y : Fin (n₁ + s + n₃)) :
    threeLayerMidMatrix n₁ s n₃ M (threeLayerIn0 n₁ s n₃ i) y = 0 :=
  by simp [threeLayerMidMatrix, threeLayerIn0]
@[simp] theorem threeLayerMidMatrix_apply_row2 (i : Fin n₃) (y : Fin (n₁ + s + n₃)) :
    threeLayerMidMatrix n₁ s n₃ M (threeLayerIn2 n₁ s n₃ i) y = 0 :=
  by simp [threeLayerMidMatrix, threeLayerIn2]
@[simp] theorem threeLayerMidMatrix_apply_col0 (x : Fin (n₁ + s + n₃)) (j : Fin n₁) :
    threeLayerMidMatrix n₁ s n₃ M x (threeLayerIn0 n₁ s n₃ j) = 0 := by
  obtain ⟨(a | a) | a, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x <;>
    simp [threeLayerMidMatrix, threeLayerIn0]
@[simp] theorem threeLayerMidMatrix_apply_col2 (x : Fin (n₁ + s + n₃)) (j : Fin n₃) :
    threeLayerMidMatrix n₁ s n₃ M x (threeLayerIn2 n₁ s n₃ j) = 0 := by
  obtain ⟨(a | a) | a, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x <;>
    simp [threeLayerMidMatrix, threeLayerIn2]
@[simp] theorem threeLayerMidMatrix_zero :
    threeLayerMidMatrix n₁ s n₃ (0 : Matrix (Fin s) (Fin s) K) = 0 := by
  apply threeLayer_mat_ext <;> intro i j <;> simp
end ThreeLayerMid

private lemma threeLayerMidMatrix_mul_threeLayer {K : Type*} [CommSemiring K] (n₁ s n₃ : ℕ)
    (M : Matrix (Fin s) (Fin s) K) (A : Matrix (Fin s) (Fin n₁) K)
    (B : Matrix (Fin n₃) (Fin s) K) (S : Matrix (Fin n₃) (Fin n₁) K) :
    threeLayerMidMatrix n₁ s n₃ M * threeLayerMatrix n₁ s n₃ 0 A B S =
      threeLayerMatrix n₁ s n₃ 0 (M * A) 0 0 ∧
    threeLayerMatrix n₁ s n₃ 0 A B S * threeLayerMidMatrix n₁ s n₃ M =
      threeLayerMatrix n₁ s n₃ 0 0 (B * M) 0 := by
  constructor <;> apply threeLayer_mat_ext <;> intro i j <;> simp [Matrix.mul_apply, sum_threeLayer]

/-- Every matrix commuting with the socle block has the lower block-triangular three-layer form
plus a middle `(1, 1)` block, with equal scalar diagonals on layers `0` and `2`. -/
theorem exists_threeLayer_blocks_of_commute_socle {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₃ : 1 ≤ n₃) (X : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K)
    (hX : ∀ S : Matrix (Fin n₃) (Fin n₁) K,
      X * threeLayerMatrix n₁ s n₃ 0 0 0 S = threeLayerMatrix n₁ s n₃ 0 0 0 S * X) :
    ∃ (α : K) (X₁₁ : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin s) (Fin n₁) K)
      (V : Matrix (Fin n₃) (Fin s) K) (S₀ : Matrix (Fin n₃) (Fin n₁) K),
      X = threeLayerMatrix n₁ s n₃ α U V S₀ + threeLayerMidMatrix n₁ s n₃ X₁₁ := by
  let i₀ : Fin n₁ := ⟨0, hn₁⟩; let k₀ : Fin n₃ := ⟨0, hn₃⟩
  let α : K := X (threeLayerIn2 n₁ s n₃ k₀) (threeLayerIn2 n₁ s n₃ k₀)
  let X₁₁ : Matrix (Fin s) (Fin s) K := Matrix.of fun i j ↦
    X (threeLayerIn1 n₁ s n₃ i) (threeLayerIn1 n₁ s n₃ j) - if i = j then α else 0
  have hL (x) (r : Fin n₃) (c b : Fin n₁) : (X * threeLayerMatrix n₁ s n₃ 0 0 0
      (Matrix.single r c (1 : K))) x (threeLayerIn0 n₁ s n₃ b) =
      if c = b then X x (threeLayerIn2 n₁ s n₃ r) else 0 := by
    rw [Matrix.mul_apply, sum_threeLayer]; simp only [threeLayerMatrix_apply_00,
      threeLayerMatrix_apply_10, threeLayerMatrix_apply_20, ite_self, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases h : c = b <;> simp [h]
  have hL1 (x) (r : Fin n₃) (c : Fin n₁) (b : Fin s) : (X * threeLayerMatrix n₁ s n₃ 0 0 0
      (Matrix.single r c (1 : K))) x (threeLayerIn1 n₁ s n₃ b) = 0 := by
    simp [Matrix.mul_apply, sum_threeLayer]
  have hR (r : Fin n₃) (c : Fin n₁) (a : Fin n₃) (y) : (threeLayerMatrix n₁ s n₃ 0 0 0
      (Matrix.single r c (1 : K)) * X) (threeLayerIn2 n₁ s n₃ a) y =
      if r = a then X (threeLayerIn0 n₁ s n₃ c) y else 0 := by
    simp only [Matrix.mul_apply, sum_threeLayer, threeLayerMatrix_apply_20,
      threeLayerMatrix_apply_21, threeLayerMatrix_apply_22, zero_mul, Finset.sum_const_zero,
      add_zero, ite_self]
    rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    by_cases h : r = a <;> simp [h]
  have hX02 (a r) : X (threeLayerIn0 n₁ s n₃ a) (threeLayerIn2 n₁ s n₃ r) = 0 := by
    simpa [Matrix.mul_apply, sum_threeLayer, hL] using congrFun (congrFun
      (hX (Matrix.single r i₀ 1)) (threeLayerIn0 n₁ s n₃ a)) (threeLayerIn0 n₁ s n₃ i₀)
  have hX12 (a r) : X (threeLayerIn1 n₁ s n₃ a) (threeLayerIn2 n₁ s n₃ r) = 0 := by
    simpa [Matrix.mul_apply, sum_threeLayer, hL] using congrFun (congrFun
      (hX (Matrix.single r i₀ 1)) (threeLayerIn1 n₁ s n₃ a)) (threeLayerIn0 n₁ s n₃ i₀)
  have hX01 (c b) : X (threeLayerIn0 n₁ s n₃ c) (threeLayerIn1 n₁ s n₃ b) = 0 := by
    simpa [hL1, hR] using (congrFun (congrFun (hX (Matrix.single k₀ c 1))
      (threeLayerIn2 n₁ s n₃ k₀)) (threeLayerIn1 n₁ s n₃ b)).symm
  have hX00 (c b) : X (threeLayerIn0 n₁ s n₃ c) (threeLayerIn0 n₁ s n₃ b) =
      if c = b then α else 0 := by
    simpa [hL, hR, eq_comm] using (congrFun (congrFun (hX (Matrix.single k₀ c 1))
      (threeLayerIn2 n₁ s n₃ k₀)) (threeLayerIn0 n₁ s n₃ b)).symm
  have hX22 (a r) : X (threeLayerIn2 n₁ s n₃ a) (threeLayerIn2 n₁ s n₃ r) =
      if a = r then α else 0 := by
    simpa [hL, hR, hX00, eq_comm] using congrFun (congrFun
      (hX (Matrix.single r i₀ 1)) (threeLayerIn2 n₁ s n₃ a)) (threeLayerIn0 n₁ s n₃ i₀)
  refine ⟨α, X₁₁, threeLayerBlock10 X, threeLayerBlock21 X, threeLayerBlock20 X, ?_⟩
  apply threeLayer_mat_ext <;> intro i j <;> simp [threeLayerBlock10, threeLayerBlock21,
    threeLayerBlock20, hX00, hX01, hX02, hX12, hX22, X₁₁]

/-- Commutation criterion between `threeLayerMatrix α U V S₀ + threeLayerMidMatrix M` and a
strict three-layer generator `threeLayerMatrix 0 A B 0`. -/
theorem commute_threeLayer_add_mid_iff {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    (α : K) (M : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin s) (Fin n₁) K)
    (V : Matrix (Fin n₃) (Fin s) K) (S₀ : Matrix (Fin n₃) (Fin n₁) K)
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K) :
    (threeLayerMatrix n₁ s n₃ α U V S₀ + threeLayerMidMatrix n₁ s n₃ M) *
        threeLayerMatrix n₁ s n₃ 0 A B 0 =
      threeLayerMatrix n₁ s n₃ 0 A B 0 *
        (threeLayerMatrix n₁ s n₃ α U V S₀ + threeLayerMidMatrix n₁ s n₃ M) ↔
      M * A = 0 ∧ B * M = 0 ∧ V * A = B * U := by
  have hmul := threeLayerMidMatrix_mul_threeLayer n₁ s n₃ M A B 0
  rw [add_mul, mul_add, hmul.1, hmul.2, threeLayerMatrix_mul, threeLayerMatrix_mul]
  simp only [mul_zero, zero_mul, zero_smul, add_zero, zero_add, threeLayerMatrix_add]
  exact ⟨fun h ↦ ⟨by simpa using congrArg threeLayerBlock10 h,
      by simpa using (congrArg threeLayerBlock21 h).symm,
      by simpa using congrArg threeLayerBlock20 h⟩,
    fun ⟨hMA, hBM, hVA⟩ ↦ by simp [hMA, hBM, hVA]⟩

/-! ### 2. Generated Three-Layer Subalgebras and Loewy Invariants -/

/-- Three-layer subalgebra generated by scalars, the full socle, and `(A k, B k)`. -/
def threeLayerGenSubalgebra {K : Type*} [CommRing K] {n₁ s n₃ d : ℕ}
    (A : Fin d → Matrix (Fin s) (Fin n₁) K) (B : Fin d → Matrix (Fin n₃) (Fin s) K) :
    Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K) where
  carrier := {M | ∃ (α : K) (c : Fin d → K) (S : Matrix (Fin n₃) (Fin n₁) K),
    M = threeLayerMatrix n₁ s n₃ α (∑ k, c k • A k) (∑ k, c k • B k) S}
  mul_mem' := by rintro _ _ ⟨α, c, S, rfl⟩ ⟨α', c', S', rfl⟩; exact ⟨α * α',
    fun k ↦ α * c' k + α' * c k, α • S' + α' • S + (∑ k, c k • B k) * (∑ k, c' k • A k),
    by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
  one_mem' := ⟨1, 0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨α, c, S, rfl⟩ ⟨α', c', S', rfl⟩; exact ⟨α + α', c + c', S + S',
    by simp [add_smul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  algebraMap_mem' r := by exact ⟨r, 0, 0, by simp [algebraMap_eq_threeLayerMatrix]⟩
@[simp, grind =] theorem mem_threeLayerGenSubalgebra_iff {K : Type*} [CommRing K] {n₁ s n₃ d : ℕ}
    {A : Fin d → Matrix (Fin s) (Fin n₁) K} {B : Fin d → Matrix (Fin n₃) (Fin s) K}
    {M : Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K} :
    M ∈ threeLayerGenSubalgebra A B ↔ ∃ (α : K) (c : Fin d → K) (S : Matrix (Fin n₃) (Fin n₁) K),
      M = threeLayerMatrix n₁ s n₃ α (∑ k, c k • A k) (∑ k, c k • B k) S := Iff.rfl

/-- Every `threeLayerGenSubalgebra` lies inside `threeLayerAmbientSubalgebra`. -/
theorem threeLayerGenSubalgebra_le_threeLayerAmbient {K : Type*} [CommRing K] {n₁ s n₃ d : ℕ}
    (A : Fin d → Matrix (Fin s) (Fin n₁) K) (B : Fin d → Matrix (Fin n₃) (Fin s) K) :
    threeLayerGenSubalgebra A B ≤ threeLayerAmbientSubalgebra K n₁ s n₃ :=
  fun _ ⟨α, _, S, h⟩ ↦ ⟨α, _, _, S, h⟩
/-- Every `threeLayerGenSubalgebra` contains `threeLayerSocleSubalgebra`. -/
theorem threeLayerSocleSubalgebra_le_threeLayerGenSubalgebra {K : Type*} [CommRing K]
    {n₁ s n₃ d : ℕ} (A : Fin d → Matrix (Fin s) (Fin n₁) K)
    (B : Fin d → Matrix (Fin n₃) (Fin s) K) :
    threeLayerSocleSubalgebra K n₁ s n₃ ≤ threeLayerGenSubalgebra A B :=
  threeLayerSocleSubalgebra_le_iff.mpr fun S ↦ ⟨0, 0, S, by simp⟩

/-- Commutativity of `threeLayerGenSubalgebra A B` from `B_i A_j = B_j A_i`. -/
theorem isMulCommutative_threeLayerGen {K : Type*} [CommRing K] {n₁ s n₃ d : ℕ}
    {A : Fin d → Matrix (Fin s) (Fin n₁) K} {B : Fin d → Matrix (Fin n₃) (Fin s) K}
    (hcomm : ∀ i j, B i * A j = B j * A i) : IsMulCommutative (threeLayerGenSubalgebra A B) := by
  refine IsMulCommutative.of_comm fun x y ↦ ?_
  obtain ⟨α, c, S, hx⟩ := x.2; obtain ⟨α', c', S', hy⟩ := y.2
  apply Subtype.ext; simp only [Subalgebra.coe_mul, hx, hy, threeLayerMatrix_mul]
  have hBA : (∑ i, c i • B i) * (∑ j, c' j • A j) = (∑ j, c' j • B j) * (∑ i, c i • A i) := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
      smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm (c' i), hcomm]
  rw [mul_comm α α', hBA]; congr 1 <;> [exact add_comm _ _; exact add_comm _ _; abel]

/-- Locality of `threeLayerGenSubalgebra A B` over any field `K` when `1 ≤ n₁ + s + n₃`. -/
theorem isLocalRing_threeLayerGen {K : Type*} [Field K] (n₁ s n₃ : ℕ) {d : ℕ}
    {A : Fin d → Matrix (Fin s) (Fin n₁) K} {B : Fin d → Matrix (Fin n₃) (Fin s) K}
    (hcomm : ∀ i j, B i * A j = B j * A i) (hn : 1 ≤ n₁ + s + n₃) :
    IsLocalRing (threeLayerGenSubalgebra A B) := by
  have : IsMulCommutative (threeLayerGenSubalgebra A B) := isMulCommutative_threeLayerGen hcomm
  exact isLocalRing_of_le_threeLayerAmbient _ (threeLayerGenSubalgebra_le_threeLayerAmbient A B) hn

private def threeLayerMiddleSubmodule {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    (A : Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K)) :
    Submodule K (Matrix (Fin s) (Fin n₁) K × Matrix (Fin n₃) (Fin s) K) where
  carrier := {p | threeLayerMatrix n₁ s n₃ 0 p.1 p.2 0 ∈ A}
  add_mem' ha hb := by simpa using A.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c _ ha := by simpa using A.smul_mem ha c

private lemma finrank_threeLayerSubalgebra {K : Type*} [Field K] {n₁ s n₃ : ℕ}
    (A : Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K))
    (hamb : A ≤ threeLayerAmbientSubalgebra K n₁ s n₃)
    (hsoc : threeLayerSocleSubalgebra K n₁ s n₃ ≤ A) (hn : 1 ≤ n₁ + s + n₃) :
    Module.finrank K A = 1 + Module.finrank K (threeLayerMiddleSubmodule A) + n₁ * n₃ := by
  let e : (K × threeLayerMiddleSubmodule A × Matrix (Fin n₃) (Fin n₁) K) ≃ₗ[K] A :=
    { toFun := fun x ↦ ⟨threeLayerMatrix n₁ s n₃ x.1 x.2.1.1.1 x.2.1.1.2 x.2.2, by
        simpa using A.add_mem (A.add_mem (hsoc ⟨x.1, 0, rfl⟩) x.2.1.2) (hsoc ⟨0, x.2.2, rfl⟩)⟩
      invFun := fun M ↦ ⟨M.1 ⟨0, hn⟩ ⟨0, hn⟩, ⟨(threeLayerBlock10 M.1, threeLayerBlock21 M.1), by
          obtain ⟨α', _, _, S', hM⟩ := hamb M.2; have hsub := A.sub_mem M.2 (hsoc ⟨α', S', rfl⟩)
          rw [hM] at hsub; simpa [threeLayerMiddleSubmodule, hM] using hsub⟩, threeLayerBlock20 M.1⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext <;> simp [threeLayerMatrix_apply_diag]
      right_inv := fun ⟨_, hM⟩ ↦ by
        obtain ⟨α', A', B', S', hM_eq⟩ := hamb hM; apply Subtype.ext; dsimp only; rw [hM_eq]; simp
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin]
  simp only [Module.finrank_self, mul_one, mul_comm n₃ n₁, add_assoc]

/-- Dimension `1 + d + n₁ * n₃` for `threeLayerGenSubalgebra` when `A_0, ..., A_{d-1}` admit a
linear coordinate left-inverse. -/
theorem finrank_threeLayerGen {K : Type*} [Field K] (n₁ s n₃ : ℕ) {d : ℕ}
    {A : Fin d → Matrix (Fin s) (Fin n₁) K} {B : Fin d → Matrix (Fin n₃) (Fin s) K}
    (hn : 1 ≤ n₁ + s + n₃) (coord : Matrix (Fin s) (Fin n₁) K →ₗ[K] (Fin d → K))
    (hcoord : ∀ c, coord (∑ k, c k • A k) = c) :
    Module.finrank K (threeLayerGenSubalgebra A B) = 1 + d + n₁ * n₃ := by
  let eMid : (Fin d → K) ≃ₗ[K] threeLayerMiddleSubmodule (threeLayerGenSubalgebra A B) :=
    { toFun := fun c ↦ ⟨(∑ k, c k • A k, ∑ k, c k • B k), ⟨0, c, 0, rfl⟩⟩
      invFun := fun p ↦ coord p.1.1
      left_inv := fun c ↦ hcoord c
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, hp⟩⟩ ↦ by
        dsimp only at hp; obtain ⟨_, hU, hV, _⟩ := (threeLayerMatrix_eq_iff hn).mp hp
        apply Subtype.ext; dsimp only; rw [hU, hcoord, ← hU, ← hV]
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp [Finset.smul_sum, smul_smul]) }
  rw [finrank_threeLayerSubalgebra (threeLayerGenSubalgebra A B)
    (threeLayerGenSubalgebra_le_threeLayerAmbient A B)
    (threeLayerSocleSubalgebra_le_threeLayerGenSubalgebra A B) hn,
    ← eMid.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma threeLayerMatrix_zero_mulVec_apply_0 {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) (v : Fin (n₁ + s + n₃) → K) (i : Fin n₁) :
    (threeLayerMatrix n₁ s n₃ 0 A B S *ᵥ v) (threeLayerIn0 n₁ s n₃ i) = 0 := by
  simp [Matrix.mulVec, dotProduct, sum_threeLayer]

private lemma threeLayerMatrix_zero_mulVec_apply_1 {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) (v : Fin (n₁ + s + n₃) → K) (i : Fin s) :
    (threeLayerMatrix n₁ s n₃ 0 A B S *ᵥ v) (threeLayerIn1 n₁ s n₃ i) =
      (A *ᵥ fun j ↦ v (threeLayerIn0 n₁ s n₃ j)) i := by
  simp [Matrix.mulVec, dotProduct, sum_threeLayer]

private lemma threeLayerMatrix_zero_mulVec_apply_2 {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    (A : Matrix (Fin s) (Fin n₁) K) (B : Matrix (Fin n₃) (Fin s) K)
    (S : Matrix (Fin n₃) (Fin n₁) K) (v : Fin (n₁ + s + n₃) → K) (i : Fin n₃) :
    (threeLayerMatrix n₁ s n₃ 0 A B S *ᵥ v) (threeLayerIn2 n₁ s n₃ i) =
      (S *ᵥ fun j ↦ v (threeLayerIn0 n₁ s n₃ j)) i +
        (B *ᵥ fun j ↦ v (threeLayerIn1 n₁ s n₃ j)) i := by
  simp [Matrix.mulVec, dotProduct, sum_threeLayer]

private lemma threeLayerEquiv_inl_inl {n₁ s n₃ : ℕ} (i : Fin n₁) :
    threeLayerEquiv n₁ s n₃ (Sum.inl (Sum.inl i)) = threeLayerIn0 n₁ s n₃ i := rfl

private lemma threeLayerEquiv_inl_inr {n₁ s n₃ : ℕ} (i : Fin s) :
    threeLayerEquiv n₁ s n₃ (Sum.inl (Sum.inr i)) = threeLayerIn1 n₁ s n₃ i := rfl

private lemma threeLayerEquiv_inr {n₁ s n₃ : ℕ} (i : Fin n₃) :
    threeLayerEquiv n₁ s n₃ (Sum.inr i) = threeLayerIn2 n₁ s n₃ i := rfl

/-- When `threeLayerGenSubalgebra A B` is commutative over a field `K` and its images span the
middle layer `K^s` and bottom layer `K^{n₃}`, it has nilpotency degree `3` and Loewy signature
`![n₁, s, n₃]`. -/
theorem nilpotencyDegree_and_loewySig_threeLayerGen {K : Type*} [Field K]
    {n₁ s n₃ d : ℕ} (hn₁ : 1 ≤ n₁) (hn₃ : 1 ≤ n₃)
    {A : Fin d → Matrix (Fin s) (Fin n₁) K} {B : Fin d → Matrix (Fin n₃) (Fin s) K}
    (hcomm : ∀ i j, B i * A j = B j * A i)
    (hspan1 : ∀ i : Fin s, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin n₁ → K) })
    (hspan2 : ∀ i : Fin n₃, Pi.single i (1 : K) ∈
      Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin n₁ → K) }) :
    let G := threeLayerGenSubalgebra A B
    Subalgebra.nilpotencyDegree G = 3 ∧
      ∀ (hdeg : Subalgebra.nilpotencyDegree G = 3),
        (fun i : Fin 3 ↦ Subalgebra.loewySig G (Fin.cast hdeg.symm i)) = ![n₁, s, n₃] := by
  intro G
  have hcommG : IsMulCommutative G := isMulCommutative_threeLayerGen hcomm
  let : CommRing G := { (inferInstance : Ring G) with mul_comm := hcommG.is_comm.comm }
  have hlocG : IsLocalRing G := isLocalRing_threeLayerGen n₁ s n₃ hcomm (by omega)
  let in0 : (Fin n₁ → K) →ₗ[K] (Fin (n₁ + s + n₃) → K) :=
    { toFun := fun u x ↦ match (threeLayerEquiv n₁ s n₃).symm x with
        | .inl (.inl i) => u i
        | _ => 0
      map_add' := fun u v ↦ by
        ext x; rcases h : (threeLayerEquiv n₁ s n₃).symm x with (i | i) | i <;> simp [h]
      map_smul' := fun c u ↦ by
        ext x; rcases h : (threeLayerEquiv n₁ s n₃).symm x with (i | i) | i <;> simp [h] }
  let in1 : (Fin s → K) →ₗ[K] (Fin (n₁ + s + n₃) → K) :=
    { toFun := fun u x ↦ match (threeLayerEquiv n₁ s n₃).symm x with
        | .inl (.inr i) => u i
        | _ => 0
      map_add' := fun u v ↦ by
        ext x; rcases h : (threeLayerEquiv n₁ s n₃).symm x with (i | i) | i <;> simp [h]
      map_smul' := fun c u ↦ by
        ext x; rcases h : (threeLayerEquiv n₁ s n₃).symm x with (i | i) | i <;> simp [h] }
  let in2 : (Fin n₃ → K) →ₗ[K] (Fin (n₁ + s + n₃) → K) :=
    { toFun := fun u x ↦ match (threeLayerEquiv n₁ s n₃).symm x with
        | .inr i => u i
        | _ => 0
      map_add' := fun u v ↦ by
        ext x; rcases h : (threeLayerEquiv n₁ s n₃).symm x with (i | i) | i <;> simp [h]
      map_smul' := fun c u ↦ by
        ext x; rcases h : (threeLayerEquiv n₁ s n₃).symm x with (i | i) | i <;> simp [h] }
  have hinj0 : Function.Injective in0 := fun u v h ↦ by
    ext i; simpa [in0, threeLayerIn0] using congrFun h (threeLayerIn0 n₁ s n₃ i)
  have hinj1 : Function.Injective in1 := fun u v h ↦ by
    ext i; simpa [in1, threeLayerIn1] using congrFun h (threeLayerIn1 n₁ s n₃ i)
  have hinj2 : Function.Injective in2 := fun u v h ↦ by
    ext i; simpa [in2, threeLayerIn2] using congrFun h (threeLayerIn2 n₁ s n₃ i)
  let L1 : Submodule K (Fin (n₁ + s + n₃) → K) := LinearMap.range in1 ⊔ LinearMap.range in2
  let L2 : Submodule K (Fin (n₁ + s + n₃) → K) := LinearMap.range in2
  have hjac_alpha : ∀ R ∈ Ring.jacobson G, ∃ (c : Fin d → K) (S : Matrix (Fin n₃) (Fin n₁) K),
      (R : Matrix _ _ K) = threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k) (∑ k, c k • B k) S := by
    intro R hR; obtain ⟨α, c, S, hM⟩ := R.2
    have hα : α = 0 := by
      by_contra hα0
      have h1 : threeLayerMatrix n₁ s n₃ α 0 0 0 ∈ G :=
        algebraMap_eq_threeLayerMatrix n₁ s n₃ α ▸ G.algebraMap_mem α
      have hN_mem : threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k) (∑ k, c k • B k) S ∈ G := by
        simpa [hM] using G.sub_mem R.2 h1
      let N : G := ⟨threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k) (∑ k, c k • B k) S, hN_mem⟩
      have hN3 : N ^ 3 = 0 := by
        apply Subtype.ext
        simpa [N] using threeLayerMatrix_sub_scalar_cube_eq_zero n₁ s n₃ (0 : K)
          (∑ k, c k • A k) (∑ k, c k • B k) S
      have hR_decomp : R = algebraMap K G α + N := by
        apply Subtype.ext; simp [N, hM, algebraMap_eq_threeLayerMatrix]
      have hunitG : IsUnit R := by
        let M_nil : G := algebraMap K G α⁻¹ * N
        have hM3 : M_nil ^ 3 = 0 := by
          dsimp [M_nil]; rw [mul_pow, hN3, mul_zero]
        refine ⟨⟨R, algebraMap K G α⁻¹ * (1 - M_nil + M_nil ^ 2), ?_, ?_⟩, rfl⟩
        · rw [hR_decomp]
          calc (algebraMap K G α + N) * (algebraMap K G α⁻¹ * (1 - M_nil + M_nil ^ 2))
              = (algebraMap K G α * algebraMap K G α⁻¹ + M_nil) * (1 - M_nil + M_nil ^ 2) := by
                  dsimp [M_nil]; ring
            _ = (1 + M_nil) * (1 - M_nil + M_nil ^ 2) := by
                  rw [← map_mul, mul_inv_cancel₀ hα0, map_one]
            _ = 1 + M_nil ^ 3 := by ring
            _ = 1 := by rw [hM3, add_zero]
        · rw [hR_decomp]
          calc (algebraMap K G α⁻¹ * (1 - M_nil + M_nil ^ 2)) * (algebraMap K G α + N)
              = (algebraMap K G α⁻¹ * algebraMap K G α + M_nil) * (1 - M_nil + M_nil ^ 2) := by
                  dsimp [M_nil]; ring
            _ = (1 + M_nil) * (1 - M_nil + M_nil ^ 2) := by
                  rw [← map_mul, inv_mul_cancel₀ hα0, map_one]
            _ = 1 + M_nil ^ 3 := by ring
            _ = 1 := by rw [hM3, add_zero]
      rw [← @IsLocalRing.maximalIdeal_eq_jacobson G _ hlocG,
        @IsLocalRing.mem_maximalIdeal G _ hlocG] at hR
      exact hR hunitG
    exact ⟨c, S, by simpa [hα] using hM⟩
  have hgen_mem (k : Fin d) : threeLayerMatrix n₁ s n₃ 0 (A k) (B k) 0 ∈ G :=
    mem_threeLayerGenSubalgebra_iff.mpr ⟨0, Pi.single k 1, 0, by
      simp only [Pi.single_apply, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]⟩
  have hsoc_mem (S : Matrix (Fin n₃) (Fin n₁) K) : threeLayerMatrix n₁ s n₃ 0 0 0 S ∈ G :=
    mem_threeLayerGenSubalgebra_iff.mpr ⟨0, 0, S, by simp⟩
  have hgen_jac (k : Fin d) :
      (⟨threeLayerMatrix n₁ s n₃ 0 (A k) (B k) 0, hgen_mem k⟩ : G) ∈ Ring.jacobson G := by
    rw [← @IsLocalRing.maximalIdeal_eq_jacobson G _ hlocG, @IsLocalRing.mem_maximalIdeal G _ hlocG]
    rintro ⟨u, hu⟩
    have h0 := congrFun (congrFun (congrArg Subtype.val u.mul_inv)
      (threeLayerIn0 n₁ s n₃ ⟨0, hn₁⟩)) (threeLayerIn0 n₁ s n₃ ⟨0, hn₁⟩)
    rw [hu] at h0
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, Matrix.mul_apply, sum_threeLayer,
      threeLayerMatrix_apply_00, threeLayerMatrix_apply_01, threeLayerMatrix_apply_02,
      Matrix.one_apply, ↓reduceIte, ite_self, zero_mul, Finset.sum_const_zero, add_zero] at h0
    exact zero_ne_one h0
  have hsoc_jac (S : Matrix (Fin n₃) (Fin n₁) K) :
      (⟨threeLayerMatrix n₁ s n₃ 0 0 0 S, hsoc_mem S⟩ : G) ∈ Ring.jacobson G := by
    rw [← @IsLocalRing.maximalIdeal_eq_jacobson G _ hlocG, @IsLocalRing.mem_maximalIdeal G _ hlocG]
    rintro ⟨u, hu⟩
    have h0 := congrFun (congrFun (congrArg Subtype.val u.mul_inv)
      (threeLayerIn0 n₁ s n₃ ⟨0, hn₁⟩)) (threeLayerIn0 n₁ s n₃ ⟨0, hn₁⟩)
    rw [hu] at h0
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, Matrix.mul_apply, sum_threeLayer,
      threeLayerMatrix_apply_00, threeLayerMatrix_apply_01, threeLayerMatrix_apply_02,
      Matrix.one_apply, ↓reduceIte, ite_self, zero_mul, Finset.sum_const_zero, add_zero] at h0
    exact zero_ne_one h0
  have hL1_eq : Subalgebra.loewySubmodule G 1 = L1 := by
    refine le_antisymm ?_ ?_
    · rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R, hR, v, -, rfl⟩
      obtain ⟨c, S, hR_eq⟩ := hjac_alpha R hR; rw [hR_eq]
      let u₁ : Fin s → K := fun i ↦ (threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k)
        (∑ k, c k • B k) S *ᵥ v) (threeLayerIn1 n₁ s n₃ i)
      let u₂ : Fin n₃ → K := fun i ↦ (threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k)
        (∑ k, c k • B k) S *ᵥ v) (threeLayerIn2 n₁ s n₃ i)
      have hv_eq : threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k) (∑ k, c k • B k) S *ᵥ v =
          in1 u₁ + in2 u₂ := by
        ext x; obtain ⟨(i | i) | i, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x
        · rw [threeLayerEquiv_inl_inl, threeLayerMatrix_zero_mulVec_apply_0]
          simp [in1, in2, threeLayerIn0]
        · rw [threeLayerEquiv_inl_inr]
          simp [in1, in2, threeLayerIn1, u₁]
        · rw [threeLayerEquiv_inr]
          simp [in1, in2, threeLayerIn2, u₂]
      rw [hv_eq]; exact Submodule.add_mem_sup ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨u, rfl⟩
        rw [show u = ∑ i : Fin s, u i • Pi.single i (1 : K) by ext j; simp [Pi.single_apply],
          map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (Subalgebra.loewySubmodule G 1).add_mem hx hy)
          (fun c _ _ hx ↦ by rw [map_smul]; exact (Subalgebra.loewySubmodule G 1).smul_mem c hx)
          (hspan1 i)
        rcases h with ⟨k, v, rfl⟩
        have hvec : in1 (A k *ᵥ v) =
            threeLayerMatrix n₁ s n₃ 0 (A k) (B k) 0 *ᵥ in0 v := by
          ext x; obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x
          · rw [threeLayerEquiv_inl_inl, threeLayerMatrix_zero_mulVec_apply_0]
            dsimp [in0, in1, threeLayerIn0]; simp
          · rw [threeLayerEquiv_inl_inr, threeLayerMatrix_zero_mulVec_apply_1]
            dsimp [in0, in1, threeLayerIn0, threeLayerIn1]; simp
          · rw [threeLayerEquiv_inr, threeLayerMatrix_zero_mulVec_apply_2]
            dsimp [in0, in1, threeLayerIn0, threeLayerIn1, threeLayerIn2]
            simp [Matrix.mulVec, dotProduct]
        rw [hvec]
        exact Subalgebra.mulVec_mem_loewySubmodule_succ G (hgen_jac k) Submodule.mem_top
      · rintro _ ⟨u, rfl⟩
        have hS : in2 u = threeLayerMatrix n₁ s n₃ 0 0 0
            (Matrix.of fun r (_ : Fin n₁) ↦ u r) *ᵥ in0 (Pi.single ⟨0, hn₁⟩ 1) := by
          ext x; obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x
          · rw [threeLayerEquiv_inl_inl, threeLayerMatrix_zero_mulVec_apply_0]
            dsimp [in0, in2, threeLayerIn0]; simp
          · rw [threeLayerEquiv_inl_inr, threeLayerMatrix_zero_mulVec_apply_1]
            dsimp [in0, in2, threeLayerIn0, threeLayerIn1]; simp
          · rw [threeLayerEquiv_inr, threeLayerMatrix_zero_mulVec_apply_2]
            dsimp [in0, in2, threeLayerIn0, threeLayerIn1, threeLayerIn2]
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hS]; exact Subalgebra.mulVec_mem_loewySubmodule_succ G (hsoc_jac _) Submodule.mem_top
  have hL2_eq : Subalgebra.loewySubmodule G 2 = L2 := by
    refine le_antisymm ?_ ?_
    · rw [Subalgebra.loewySubmodule_succ, hL1_eq, Submodule.span_le]
      rintro _ ⟨R, hR, v, hv, rfl⟩; obtain ⟨c, S, hR_eq⟩ := hjac_alpha R hR; rw [hR_eq]
      obtain ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
      let w : Fin n₃ → K := fun i ↦ ((∑ k, c k • B k) *ᵥ u₁) i
      have hv_eq : threeLayerMatrix n₁ s n₃ 0 (∑ k, c k • A k) (∑ k, c k • B k) S *ᵥ
          (in1 u₁ + in2 u₂) = in2 w := by
        ext x; obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x
        · rw [threeLayerEquiv_inl_inl, threeLayerMatrix_zero_mulVec_apply_0]
          dsimp [in1, in2, threeLayerIn0]; simp
        · rw [threeLayerEquiv_inl_inr, threeLayerMatrix_zero_mulVec_apply_1]
          dsimp [in1, in2, threeLayerIn0, threeLayerIn1]; simp [Matrix.mulVec, dotProduct]
        · rw [threeLayerEquiv_inr, threeLayerMatrix_zero_mulVec_apply_2]
          dsimp [in1, in2, threeLayerIn0, threeLayerIn1, threeLayerIn2]
          simp [w, Matrix.mulVec, dotProduct]
      rw [hv_eq]; exact ⟨w, rfl⟩
    · rintro _ ⟨u, rfl⟩
      rw [show u = ∑ i : Fin n₃, u i • Pi.single i (1 : K) by ext j; simp [Pi.single_apply],
        map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (Subalgebra.loewySubmodule G 2).add_mem hx hy)
        (fun c _ _ hx ↦ by rw [map_smul]; exact (Subalgebra.loewySubmodule G 2).smul_mem c hx)
        (hspan2 i)
      rcases h with ⟨k₁, k₂, v, rfl⟩
      have hvec : in2 ((B k₁ * A k₂) *ᵥ v) =
          threeLayerMatrix n₁ s n₃ 0 (A k₁) (B k₁) 0 *ᵥ
            (threeLayerMatrix n₁ s n₃ 0 (A k₂) (B k₂) 0 *ᵥ in0 v) := by
        ext x; obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x
        · rw [threeLayerEquiv_inl_inl, threeLayerMatrix_zero_mulVec_apply_0]
          dsimp [in0, in2, threeLayerIn0]; simp
        · rw [threeLayerEquiv_inl_inr, threeLayerMatrix_zero_mulVec_apply_1]
          simp only [threeLayerMatrix_zero_mulVec_apply_0]
          dsimp [in0, in2, threeLayerIn0, threeLayerIn1]; simp [Matrix.mulVec, dotProduct]
        · rw [threeLayerEquiv_inr, threeLayerMatrix_zero_mulVec_apply_2]
          simp only [threeLayerMatrix_zero_mulVec_apply_0, threeLayerMatrix_zero_mulVec_apply_1]
          dsimp [in0, in2, threeLayerIn0, threeLayerIn1, threeLayerIn2]
          simp [Matrix.mulVec_mulVec]
      rw [hvec]
      exact Subalgebra.mulVec_mem_loewySubmodule_succ G (hgen_jac k₁)
        (Subalgebra.mulVec_mem_loewySubmodule_succ G (hgen_jac k₂) Submodule.mem_top)
  have hL3_eq : Subalgebra.loewySubmodule G 3 = ⊥ := by
    rw [Subalgebra.loewySubmodule_succ, hL2_eq, Submodule.span_eq_bot]
    rintro _ ⟨R, hR, _, ⟨u₂, rfl⟩, rfl⟩; obtain ⟨c, S, hR_eq⟩ := hjac_alpha R hR; rw [hR_eq]
    ext x; obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective x
    · rw [threeLayerEquiv_inl_inl, threeLayerMatrix_zero_mulVec_apply_0]
      dsimp [in2, threeLayerIn0]
    · rw [threeLayerEquiv_inl_inr, threeLayerMatrix_zero_mulVec_apply_1]
      dsimp [in2, threeLayerIn0, threeLayerIn1]; simp [Matrix.mulVec, dotProduct]
    · rw [threeLayerEquiv_inr, threeLayerMatrix_zero_mulVec_apply_2]
      dsimp [in2, threeLayerIn0, threeLayerIn1, threeLayerIn2]; simp [Matrix.mulVec, dotProduct]
  have hL2_ne : Subalgebra.loewySubmodule G 2 ≠ ⊥ := by
    intro hbot; rw [hL2_eq] at hbot
    have h0 : in2 (Pi.single ⟨0, hn₃⟩ 1) = in2 0 := by
      rw [in2.map_zero, ← Submodule.mem_bot (R := K), ← hbot]
      exact ⟨Pi.single ⟨0, hn₃⟩ 1, rfl⟩
    have h1 := congrFun (hinj2 h0) ⟨0, hn₃⟩
    simp at h1
  have hdeg3 : Subalgebra.nilpotencyDegree G = 3 :=
    (Subalgebra.nilpotencyDegree_eq_succ_iff G).mpr ⟨hL3_eq, hL2_ne⟩
  refine ⟨hdeg3, fun hdeg ↦ ?_⟩
  have hdisj12 : Disjoint (LinearMap.range in1) (LinearMap.range in2) :=
    Submodule.disjoint_def.mpr fun x ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ by
      rw [← hu₁] at hu₂ ⊢; ext y
      obtain ⟨(j | j) | j, rfl⟩ := (threeLayerEquiv n₁ s n₃).surjective y
      · rw [threeLayerEquiv_inl_inl]; simp [in1, threeLayerIn0]
      · rw [threeLayerEquiv_inl_inr]
        simpa [in1, in2, threeLayerIn1] using congrFun hu₂.symm (threeLayerIn1 n₁ s n₃ j)
      · rw [threeLayerEquiv_inr]; simp [in1, threeLayerIn2]
  have hdimL2 : Module.finrank K L2 = n₃ :=
    (LinearEquiv.ofInjective in2 hinj2).symm.finrank_eq.trans (Module.finrank_fin_fun K)
  have hdimL1 : Module.finrank K L1 = s + n₃ := by
    have hf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range in1) (LinearMap.range in2)
    rw [hdisj12.eq_bot, _root_.finrank_bot, add_zero,
      (LinearEquiv.ofInjective in1 hinj1).symm.finrank_eq,
      (LinearEquiv.ofInjective in2 hinj2).symm.finrank_eq,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hf; exact hf
  have hdim0 : Module.finrank K (Subalgebra.loewySubmodule G 0) = n₁ + s + n₃ := by
    rw [Subalgebra.loewySubmodule_zero, _root_.finrank_top, Module.finrank_fin_fun]
  have hdim1 : Module.finrank K (Subalgebra.loewySubmodule G 1) = s + n₃ := by rw [hL1_eq, hdimL1]
  have hdim2 : Module.finrank K (Subalgebra.loewySubmodule G 2) = n₃ := by rw [hL2_eq, hdimL2]
  have hs0 : Subalgebra.loewySig G (Fin.cast hdeg.symm 0) = n₁ := by
    have hq := Submodule.finrank_quotient_add_finrank
      ((Subalgebra.loewySubmodule G 1).comap (Subalgebra.loewySubmodule G 0).subtype)
    have hsub : Module.finrank K ((Subalgebra.loewySubmodule G 1).comap
        (Subalgebra.loewySubmodule G 0).subtype) =
        Module.finrank K (Subalgebra.loewySubmodule G 1) :=
      (Submodule.comapSubtypeEquivOfLe (Subalgebra.loewySubmodule_succ_le G 0)).finrank_eq
    have hsig : Subalgebra.loewySig G (Fin.cast hdeg.symm 0) = Module.finrank K
        (Subalgebra.loewySubmodule G 0 ⧸
          (Subalgebra.loewySubmodule G 1).comap (Subalgebra.loewySubmodule G 0).subtype) := rfl
    omega
  have hs1 : Subalgebra.loewySig G (Fin.cast hdeg.symm 1) = s := by
    have hq := Submodule.finrank_quotient_add_finrank
      ((Subalgebra.loewySubmodule G 2).comap (Subalgebra.loewySubmodule G 1).subtype)
    have hsub : Module.finrank K ((Subalgebra.loewySubmodule G 2).comap
        (Subalgebra.loewySubmodule G 1).subtype) =
        Module.finrank K (Subalgebra.loewySubmodule G 2) :=
      (Submodule.comapSubtypeEquivOfLe (Subalgebra.loewySubmodule_succ_le G 1)).finrank_eq
    have hsig : Subalgebra.loewySig G (Fin.cast hdeg.symm 1) = Module.finrank K
        (Subalgebra.loewySubmodule G 1 ⧸
          (Subalgebra.loewySubmodule G 2).comap (Subalgebra.loewySubmodule G 1).subtype) := rfl
    omega
  have hs2 : Subalgebra.loewySig G (Fin.cast hdeg.symm 2) = n₃ := by
    have hq := Submodule.finrank_quotient_add_finrank
      ((Subalgebra.loewySubmodule G 3).comap (Subalgebra.loewySubmodule G 2).subtype)
    have hsub : Module.finrank K ((Subalgebra.loewySubmodule G 3).comap
        (Subalgebra.loewySubmodule G 2).subtype) = 0 := by
      rw [hL3_eq, Submodule.comap_bot, Submodule.ker_subtype, _root_.finrank_bot]
    have hsig : Subalgebra.loewySig G (Fin.cast hdeg.symm 2) = Module.finrank K
        (Subalgebra.loewySubmodule G 2 ⧸
          (Subalgebra.loewySubmodule G 3).comap (Subalgebra.loewySubmodule G 2).subtype) := rfl
    omega
  ext i; fin_cases i <;> simp [hs0, hs1, hs2]

/-! ### 3. The Stack Construction `A₁ ⋆ A₂` -/

/-- The stack algebra `A₁ ⋆ A₂ ≤ M_{n₁ + (s₁ + s₂) + n₃}(K)`. -/
def stackSubalgebra {K : Type*} [CommRing K] {n₁ s₁ s₂ n₃ : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K))
    (A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K)) :
    Subalgebra K (Matrix (Fin (n₁ + (s₁ + s₂) + n₃)) (Fin (n₁ + (s₁ + s₂) + n₃)) K) where
  carrier := {M | ∃ α A₁' B₁' A₂' B₂' S,
    threeLayerMatrix n₁ s₁ n₃ 0 A₁' B₁' 0 ∈ A₁ ∧ threeLayerMatrix n₁ s₂ n₃ 0 A₂' B₂' 0 ∈ A₂ ∧
    M = threeLayerMatrix n₁ (s₁ + s₂) n₃ α
      (threeLayerFromRows A₁' A₂') (threeLayerFromCols B₁' B₂') S}
  mul_mem' := by
    rintro _ _ ⟨α, A₁', B₁', A₂', B₂', S, h1, h2, rfl⟩
      ⟨α', A₁'', B₁'', A₂'', B₂'', S', h1', h2', rfl⟩
    exact ⟨α * α', α • A₁'' + α' • A₁', α • B₁'' + α' • B₁',
      α • A₂'' + α' • A₂', α • B₂'' + α' • B₂', α • S' + α' • S + (B₁' * A₁'' + B₂' * A₂''),
      by simpa using A₁.add_mem (A₁.smul_mem h1' α) (A₁.smul_mem h1 α'),
      by simpa using A₂.add_mem (A₂.smul_mem h2' α) (A₂.smul_mem h2 α'), by simp⟩
  one_mem' := ⟨1, 0, 0, 0, 0, 0, by simp [A₁.zero_mem], by simp [A₂.zero_mem], by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, A₁', B₁', A₂', B₂', S, h1, h2, rfl⟩
      ⟨α', A₁'', B₁'', A₂'', B₂'', S', h1', h2', rfl⟩
    exact ⟨α + α', A₁' + A₁'', B₁' + B₁'', A₂' + A₂'', B₂' + B₂'', S + S',
      by simpa using A₁.add_mem h1 h1', by simpa using A₂.add_mem h2 h2', by simp⟩
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, by simp [A₁.zero_mem], by simp [A₂.zero_mem], by simp⟩
  algebraMap_mem' r := by exact ⟨r, 0, 0, 0, 0, 0, by simp [A₁.zero_mem], by simp [A₂.zero_mem],
    by simp [algebraMap_eq_threeLayerMatrix]⟩
@[simp, grind =] theorem mem_stackSubalgebra_iff {K : Type*} [CommRing K] {n₁ s₁ s₂ n₃ : ℕ}
    {A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K)}
    {A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K)}
    {M : Matrix (Fin (n₁ + (s₁ + s₂) + n₃)) (Fin (n₁ + (s₁ + s₂) + n₃)) K} :
    M ∈ stackSubalgebra A₁ A₂ ↔ ∃ α A₁' B₁' A₂' B₂' S,
      threeLayerMatrix n₁ s₁ n₃ 0 A₁' B₁' 0 ∈ A₁ ∧ threeLayerMatrix n₁ s₂ n₃ 0 A₂' B₂' 0 ∈ A₂ ∧
      M = threeLayerMatrix n₁ (s₁ + s₂) n₃ α
        (threeLayerFromRows A₁' A₂') (threeLayerFromCols B₁' B₂') S := Iff.rfl

/-- Every stacked algebra lies in `Matrix.threeLayerAmbientSubalgebra`. -/
theorem stackSubalgebra_le_threeLayerAmbient {K : Type*} [CommRing K] {n₁ s₁ s₂ n₃ : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K))
    (A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K)) :
    stackSubalgebra A₁ A₂ ≤ threeLayerAmbientSubalgebra K n₁ (s₁ + s₂) n₃ :=
  fun _ ⟨α, _, _, _, _, S, _, _, h⟩ ↦ ⟨α, _, _, S, h⟩
/-- Every stacked algebra contains the common socle subalgebra. -/
theorem threeLayerSocleSubalgebra_le_stackSubalgebra {K : Type*} [CommRing K] {n₁ s₁ s₂ n₃ : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K))
    (A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K)) :
    threeLayerSocleSubalgebra K n₁ (s₁ + s₂) n₃ ≤ stackSubalgebra A₁ A₂ :=
  threeLayerSocleSubalgebra_le_iff.mpr fun S ↦
    ⟨0, 0, 0, 0, 0, S, by simp [A₁.zero_mem], by simp [A₂.zero_mem], by simp⟩

private lemma mul_comm_threeLayer_block {K : Type*} [CommRing K] {n₁ s n₃ : ℕ}
    {A : Subalgebra K (Matrix (Fin (n₁ + s + n₃)) (Fin (n₁ + s + n₃)) K)}
    [IsMulCommutative A] {A₁ A₂ : Matrix (Fin s) (Fin n₁) K} {B₁ B₂ : Matrix (Fin n₃) (Fin s) K}
    (h1 : threeLayerMatrix n₁ s n₃ 0 A₁ B₁ 0 ∈ A)
    (h2 : threeLayerMatrix n₁ s n₃ 0 A₂ B₂ 0 ∈ A) : B₁ * A₂ = B₂ * A₁ := by
  have hcomm := setLike_mul_comm h1 h2
  simp only [threeLayerMatrix_mul, zero_mul, zero_smul, add_zero] at hcomm
  simpa using congrArg threeLayerBlock20 hcomm

/-- Stacking two commutative subalgebras yields a commutative subalgebra. -/
theorem isMulCommutative_stackSubalgebra {K : Type*} [CommRing K] {n₁ s₁ s₂ n₃ : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K))
    (A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K))
    [IsMulCommutative A₁] [IsMulCommutative A₂] : IsMulCommutative (stackSubalgebra A₁ A₂) := by
  refine IsMulCommutative.of_comm fun x y ↦ ?_
  obtain ⟨α, A₁', B₁', A₂', B₂', S, hx1, hx2, hx_eq⟩ := (mem_stackSubalgebra_iff).mp x.2
  obtain ⟨α', A₁'', B₁'', A₂'', B₂'', S', hy1, hy2, hy_eq⟩ := (mem_stackSubalgebra_iff).mp y.2
  apply Subtype.ext; simp only [Subalgebra.coe_mul, hx_eq, hy_eq, threeLayerMatrix_mul,
    threeLayerFromCols_mul_threeLayerFromRows]
  rw [mul_comm α α', mul_comm_threeLayer_block hx1 hy1, mul_comm_threeLayer_block hx2 hy2]
  congr 1 <;> [exact add_comm _ _; exact add_comm _ _; abel]

/-- When `1 ≤ n₁ + (s₁ + s₂) + n₃`, the stack of two commutative subalgebras is local. -/
theorem isLocalRing_stackSubalgebra {K : Type*} [Field K] {n₁ s₁ s₂ n₃ : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K))
    (A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K))
    [IsMulCommutative A₁] [IsMulCommutative A₂] (hn : 1 ≤ n₁ + (s₁ + s₂) + n₃) :
    IsLocalRing (stackSubalgebra A₁ A₂) := by
  have : IsMulCommutative (stackSubalgebra A₁ A₂) := isMulCommutative_stackSubalgebra A₁ A₂
  exact isLocalRing_of_le_threeLayerAmbient _ (stackSubalgebra_le_threeLayerAmbient A₁ A₂) hn

/-- Dimension formula for the stack algebra `A₁ ⋆ A₂`:
`\dim(A₁ ⋆ A₂) = \dim A₁ + \dim A₂ - (1 + n₁ n₃)`. -/
theorem finrank_stackSubalgebra {K : Type*} [Field K] {n₁ s₁ s₂ n₃ : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (n₁ + s₁ + n₃)) (Fin (n₁ + s₁ + n₃)) K))
    (A₂ : Subalgebra K (Matrix (Fin (n₁ + s₂ + n₃)) (Fin (n₁ + s₂ + n₃)) K))
    (hamb₁ : A₁ ≤ threeLayerAmbientSubalgebra K n₁ s₁ n₃)
    (hsoc₁ : threeLayerSocleSubalgebra K n₁ s₁ n₃ ≤ A₁)
    (hamb₂ : A₂ ≤ threeLayerAmbientSubalgebra K n₁ s₂ n₃)
    (hsoc₂ : threeLayerSocleSubalgebra K n₁ s₂ n₃ ≤ A₂) (hn₁ : 1 ≤ n₁) (hn₃ : 1 ≤ n₃) :
    Module.finrank K (stackSubalgebra A₁ A₂) =
      Module.finrank K A₁ + Module.finrank K A₂ - (1 + n₁ * n₃) := by
  have hn : 1 ≤ n₁ + (s₁ + s₂) + n₃ := by omega
  let projL (q : threeLayerMiddleSubmodule (stackSubalgebra A₁ A₂)) :
      threeLayerMiddleSubmodule A₁ := ⟨(Matrix.of fun i j ↦ q.1.1 (Fin.castAdd s₂ i) j,
    Matrix.of fun i j ↦ q.1.2 i (Fin.castAdd s₂ j)), by
    obtain ⟨_, _, _, _, _, _, h1, _, hq⟩ := q.2; obtain ⟨_, hA, hB, _⟩ :=
      (threeLayerMatrix_eq_iff hn).mp hq
    change threeLayerMatrix n₁ s₁ n₃ 0 _ _ 0 ∈ A₁
    convert h1 using 2 <;> ext i j <;> simp [hA, hB]⟩
  let projR (q : threeLayerMiddleSubmodule (stackSubalgebra A₁ A₂)) :
      threeLayerMiddleSubmodule A₂ := ⟨(Matrix.of fun i j ↦ q.1.1 (Fin.natAdd s₁ i) j,
    Matrix.of fun i j ↦ q.1.2 i (Fin.natAdd s₁ j)), by
    obtain ⟨_, _, _, _, _, _, _, h2, hq⟩ := q.2; obtain ⟨_, hA, hB, _⟩ :=
      (threeLayerMatrix_eq_iff hn).mp hq
    change threeLayerMatrix n₁ s₂ n₃ 0 _ _ 0 ∈ A₂
    convert h2 using 2 <;> ext i j <;> simp [hA, hB]⟩
  let eMid : (threeLayerMiddleSubmodule A₁ × threeLayerMiddleSubmodule A₂) ≃ₗ[K]
      threeLayerMiddleSubmodule (stackSubalgebra A₁ A₂) :=
    { toFun := fun p ↦ ⟨(threeLayerFromRows p.1.1.1 p.2.1.1, threeLayerFromCols p.1.1.2 p.2.1.2),
        ⟨0, p.1.1.1, p.1.1.2, p.2.1.1, p.2.1.2, 0, p.1.2, p.2.2, rfl⟩⟩
      invFun := fun q ↦ (projL q, projR q)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ by ext i j <;> simp [projL, projR]
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _, _, _, _, _, hq_eq⟩⟩ ↦ by
        obtain ⟨_, hA, hB, _⟩ := (threeLayerMatrix_eq_iff hn).mp hq_eq; apply Subtype.ext; ext i j
        · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp [projL, projR]
        · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [projL, projR]
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  have hd1 := finrank_threeLayerSubalgebra A₁ hamb₁ hsoc₁ (by omega)
  have hd2 := finrank_threeLayerSubalgebra A₂ hamb₂ hsoc₂ (by omega)
  have hds := finrank_threeLayerSubalgebra (stackSubalgebra A₁ A₂)
    (stackSubalgebra_le_threeLayerAmbient A₁ A₂)
    (threeLayerSocleSubalgebra_le_stackSubalgebra A₁ A₂) hn
  rw [← eMid.finrank_eq, Module.finrank_prod] at hds; omega

end ThreeLayer

end Matrix

end Papers.arxiv_2605_01387

end
