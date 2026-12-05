module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "On a Quadratic Relation
   Between Stanley-Wilf Limits and Füredi-Hajnal Limits", arXiv:2602.17401 (v2),
   https://arxiv.org/abs/2602.17401v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.MarcusTardos
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort

/-!
# Matrix Pattern Avoidance, Block Contraction, and Permutation Lifts

This module develops the matrix formulation of permutation pattern containment and avoidance,
together with the block contraction and permutation-lifting estimates from Mohamed Omar's
*On a Quadratic Relation Between Stanley-Wilf limits and Füredi-Hajnal limits*
(`arXiv:2602.17401v2`), formalized under standard Lean axioms.

## Main declarations

- `IsZeroOneMatrix`, `zeroOneMatrices`, `matrixOnes`: `0`–`1` matrices `{0, 1}^{n × n}` of size
  `n × n`, their finset enumeration of cardinality `2 ^ (n ^ 2)`, and the `1`-entry count `|A|`
  with row-sum decompositions.
- `IsPermMatrix`, `permMatrices`: `n × n` permutation matrices `π.permMatrix ℕ`, injectivity of
  `σ ↦ σ.permMatrix ℕ`, and enumeration of cardinality `n!`.
- `toBoolMatrix`, `ofBoolMatrix`, `weight_toBoolMatrix_eq_matrixOnes`,
  `toBoolMatrix_permMatrix`, `matrixContains_iff_boolMatrix_containsPattern`,
  `matrixAvoids_iff_boolMatrix_avoidsPattern`: canonical bridge between `Matrix (Fin m) (Fin n) ℕ`
  and `PatternPerm.BoolMatrix m n`.
- `MatrixContains`, `MatrixAvoids`, `matrixContains_iff_submatrix_le`,
  `matrixContains_permMatrix_iff`, `matrixAvoids_permMatrix_iff`,
  `matrixContains_permMatrix_iff_orderIso`, `matrixAvoids_permMatrix_iff_orderIso`: pattern
  containment and avoidance on matrices, entrywise submatrix dominance characterization, and exact
  equivalences with `Equiv.Perm.ContainsPattern`, `Equiv.Perm.AvoidsPattern`, and order-isomorphic
  restrictions on `Equiv.Perm`.
- `avoidingZeroOneMatrices`, `avoidingPermMatrices`, `stanleyWilfCount`, `extremalOnes`,
  `stanleyWilfCount_permMatrix_eq_card_avoidsFinset`: pattern-avoiding matrix finsets, the
  Stanley–Wilf count `S_P(n) = |\mathrm{Av}_n(\pi)|`, and the Füredi–Hajnal extremal function
  `\mathrm{ex}(n, P)`.
- `blockInterval`, `blockContract`, `blockContract_apply_eq_one_iff_contractBlocks`,
  `toBoolMatrix_blockContract`, `matrixAvoids_blockContract`,
  `matrixContains_of_matrixContains_blockContract`: uniform `t × t` block contraction
  `\mathrm{cont}_t(A)` of `(t * n) × (t * n)` matrices, canonical bridge to
  `PatternPerm.BoolMatrix.contractBlocks`, and preservation of avoidance for permutation patterns.
- `permLifts`, `stanleyWilfCount_le_sum_card_permLifts`, `rowOnesFinset`,
  `card_permLifts_le_rowOnes_prod`, `card_permLifts_le`: the finset `\mathcal{L}_t(B)` of
  `(t * n) × (t * n)` permutation matrices supported on the `1`-blocks of `B`, the contraction
  union bound on `S_P(t * n)`, and the upper bound
  `|\mathcal{L}_t(B)| ≤ (t!)^n (|B| / n)^{t n}`.

## Source correspondence

Corresponds to Sections 1–3 of `main__8_.tex`
(`arXiv:2602.17401v2`):
- Section 1 (lines 38–58): `IsZeroOneMatrix`, `zeroOneMatrices`, `matrixOnes`, `IsPermMatrix`,
  `permMatrices`, `toBoolMatrix`, `ofBoolMatrix`, `MatrixContains`, `MatrixAvoids`,
  `matrixContains_iff_submatrix_le`, `matrixContains_permMatrix_iff`, `matrixAvoids_permMatrix_iff`,
  `matrixContains_permMatrix_iff_orderIso`, `matrixAvoids_permMatrix_iff_orderIso`,
  `avoidingZeroOneMatrices`, `avoidingPermMatrices`, `stanleyWilfCount`,
  `stanleyWilfCount_permMatrix_eq_card_avoidsFinset`, `extremalOnes`.
- Section 2 (lines 105–113) and Section 3 (lines 151–154): `blockInterval`, `blockContract`,
  `isZeroOneMatrix_blockContract`, `blockContract_apply_eq_one_iff_contractBlocks`,
  `toBoolMatrix_blockContract`, `matrixAvoids_blockContract`,
  `matrixContains_of_matrixContains_blockContract`, `permLifts`, `mem_permLifts_blockContract`,
  `stanleyWilfCount_le_sum_card_permLifts`.
- Section 2, `\label{prop:lifts}` (lines 115–136): `rowOnesFinset`,
  `card_permLifts_le_rowOnes_prod`, `card_permLifts_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17401

open Finset

/-! ### `0`–`1` Matrices and Permutation Matrices -/

/-- An `n × n` natural-number matrix `A` is a `0`–`1` matrix when every entry is `0` or `1`. -/
def IsZeroOneMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional unfolding of `IsZeroOneMatrix`. -/
theorem isZeroOneMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsZeroOneMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 :=
  Iff.rfl

/-- The `n × n` zero matrix is a `0`–`1` matrix. -/
@[simp]
theorem isZeroOneMatrix_zero {n : ℕ} :
    IsZeroOneMatrix (0 : Matrix (Fin n) (Fin n) ℕ) :=
  fun _ _ ↦ Or.inl rfl

/-- Every entry of a `0`–`1` matrix is at most `1`. -/
theorem IsZeroOneMatrix.le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (i j : Fin n) : A i j ≤ 1 := by
  rcases hA i j with h | h <;> omega

/-- An entry of a `0`–`1` matrix equals `1` if and only if it is nonzero. -/
theorem IsZeroOneMatrix.eq_one_iff_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (i j : Fin n) : A i j = 1 ↔ A i j ≠ 0 := by
  rcases hA i j with h | h <;> simp [h]

private def boolToZeroOneMatrix (n : ℕ) :
    (Fin n → Fin n → Bool) ↪ Matrix (Fin n) (Fin n) ℕ where
  toFun b := Matrix.of fun i j ↦ if b i j then 1 else 0
  inj' b₁ b₂ h := by
    ext i j
    have hij : (if b₁ i j then (1 : ℕ) else 0) = (if b₂ i j then 1 else 0) :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M i j) h
    cases hb₁ : b₁ i j <;> cases hb₂ : b₂ i j <;> rw [hb₁, hb₂] at hij <;> simp at hij ⊢

/-- The finset of all `n × n` `0`–`1` matrices `{0, 1}^{n × n}`. -/
def zeroOneMatrices (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  Finset.univ.map (boolToZeroOneMatrix n)

/-- A matrix belongs to `zeroOneMatrices n` if and only if it is a `0`–`1` matrix. -/
@[simp] theorem mem_zeroOneMatrices {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ zeroOneMatrices n ↔ IsZeroOneMatrix A := by
  simp only [zeroOneMatrices, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩ i j
    change (if b i j = true then 1 else 0) = 0 ∨ (if b i j = true then 1 else 0) = 1
    cases b i j <;> simp
  · intro hA
    refine ⟨fun i j ↦ decide (A i j = 1), ?_⟩
    ext i j
    change (if decide (A i j = 1) = true then 1 else 0) = A i j
    rcases hA i j with h | h <;> simp [h]

/-- There are `2 ^ (n ^ 2)` matrices in `zeroOneMatrices n`. -/
@[simp] theorem card_zeroOneMatrices (n : ℕ) : #(zeroOneMatrices n) = 2 ^ (n ^ 2) := by
  simp [zeroOneMatrices, sq, pow_mul]

/-- The number of `1`-entries `|A|` in an `n × n` natural-number matrix `A`. -/
def matrixOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  #{p : Fin n × Fin n | A p.1 p.2 = 1}

/-- Definitional unfolding of `matrixOnes`. -/
theorem matrixOnes_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    matrixOnes A = #{p : Fin n × Fin n | A p.1 p.2 = 1} := by rfl

/-- The zero matrix has zero `1`-entries. -/
@[simp] theorem matrixOnes_zero {n : ℕ} : matrixOnes (0 : Matrix (Fin n) (Fin n) ℕ) = 0 := by
  simp [matrixOnes]

/-- For a `0`–`1` matrix `A`, the sum of all entries equals `matrixOnes A`. -/
theorem IsZeroOneMatrix.sum_eq_matrixOnes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : (∑ i : Fin n, ∑ j : Fin n, A i j) = matrixOnes A := by
  rw [← Fintype.sum_prod_type' (fun i j ↦ A i j), matrixOnes_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases hA p.1 p.2 with h | h <;> simp [h]

/-- Decomposition of `matrixOnes A` as the sum of row `1`-counts. -/
theorem matrixOnes_eq_sum_rowOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    matrixOnes A = ∑ i : Fin n, #{j : Fin n | A i j = 1} := by
  simp only [matrixOnes_def, Finset.card_filter]
  exact Fintype.sum_prod_type' (fun i j ↦ if A i j = 1 then 1 else 0)

private theorem permMatrix_nat_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    π.permMatrix ℕ i j = if π i = j then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]

private theorem permMatrix_nat_apply_eq_one_iff {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    π.permMatrix ℕ i j = 1 ↔ π i = j := by
  rw [permMatrix_nat_apply]; split_ifs with h <;> simp [h]

/-- A `k × k` natural-number matrix `P` is a permutation matrix when `P = π.permMatrix ℕ` for some
permutation `π : Equiv.Perm (Fin k)`. -/
def IsPermMatrix {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin k), P = π.permMatrix ℕ

/-- Definitional unfolding of `IsPermMatrix`. -/
theorem isPermMatrix_def {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) :
    IsPermMatrix P ↔ ∃ π : Equiv.Perm (Fin k), P = π.permMatrix ℕ := Iff.rfl

/-- Every `π.permMatrix ℕ` is a permutation matrix. -/
@[simp] theorem isPermMatrix_permMatrix {k : ℕ} (π : Equiv.Perm (Fin k)) :
    IsPermMatrix (π.permMatrix ℕ) := ⟨π, rfl⟩

/-- Every permutation matrix is a `0`–`1` matrix. -/
theorem IsPermMatrix.isZeroOneMatrix {k : ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    (hP : IsPermMatrix P) : IsZeroOneMatrix P := by
  rcases hP with ⟨π, rfl⟩; intro i j; rw [permMatrix_nat_apply]; split_ifs <;> simp

/-- An `n × n` permutation matrix `π.permMatrix ℕ` has exactly `n` ones. -/
@[simp] theorem matrixOnes_permMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) :
    matrixOnes (π.permMatrix ℕ) = n := by
  rw [matrixOnes_eq_sum_rowOnes]
  have hrow : ∀ i : Fin n, #{j : Fin n | π.permMatrix ℕ i j = 1} = 1 := fun i ↦ by
    have hset : ({j : Fin n | π.permMatrix ℕ i j = 1} : Finset (Fin n)) = {π i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton, permMatrix_nat_apply_eq_one_iff]
      simp [eq_comm]
    rw [hset, Finset.card_singleton]
  simp_rw [hrow]; simp

/-- Every `n × n` permutation matrix has exactly `n` ones. -/
theorem IsPermMatrix.matrixOnes_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℕ}
    (hP : IsPermMatrix P) : matrixOnes P = n := by
  rcases hP with ⟨π, rfl⟩; exact matrixOnes_permMatrix π

/-- Sending a permutation `σ : Equiv.Perm (Fin n)` to its natural-number permutation matrix
`σ.permMatrix ℕ` is injective. -/
theorem permMatrix_nat_injective (n : ℕ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℕ) := by
  intro σ τ h; ext i
  have hi : τ.permMatrix ℕ i (σ i) = 1 := by
    have hentry : σ.permMatrix ℕ i (σ i) = τ.permMatrix ℕ i (σ i) :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M i (σ i)) h
    rw [← hentry, permMatrix_nat_apply_eq_one_iff]
  exact congrArg Fin.val ((permMatrix_nat_apply_eq_one_iff τ i (σ i)).mp hi).symm

/-- The finset of all `n × n` permutation matrices. -/
def permMatrices (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  Finset.univ.map ⟨fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℕ, permMatrix_nat_injective n⟩

/-- Membership in `permMatrices n` characterizes `IsPermMatrix`. -/
@[simp] theorem mem_permMatrices {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ permMatrices n ↔ IsPermMatrix A := by
  simp [permMatrices, IsPermMatrix, eq_comm]

/-- There are `n!` permutation matrices of size `n × n`. -/
@[simp] theorem card_permMatrices (n : ℕ) : #(permMatrices n) = n.factorial := by
  simp [permMatrices, Fintype.card_perm]

/-! ### Matrix Pattern Containment, Avoidance, and Equivalence with Permutation Patterns -/

/-- An `n × n` matrix `A` contains a `k × k` pattern matrix `P` when there exist strictly
increasing row and column selections `r, c : Fin k ↪o Fin n` such that `A (r i) (c j) = 1`
whenever `P i j = 1`. -/
def MatrixContains {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (P : Matrix (Fin k) (Fin k) ℕ) :
    Prop :=
  ∃ r c : Fin k ↪o Fin n, ∀ i j : Fin k, P i j = 1 → A (r i) (c j) = 1

/-- An `n × n` matrix `A` avoids a `k × k` pattern matrix `P` when `A` does not contain `P`. -/
def MatrixAvoids {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (P : Matrix (Fin k) (Fin k) ℕ) : Prop :=
  ¬ MatrixContains A P

/-- Definitional unfolding of `MatrixContains`. -/
theorem matrixContains_def {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (P : Matrix (Fin k) (Fin k) ℕ) :
    MatrixContains A P ↔
      ∃ r c : Fin k ↪o Fin n, ∀ i j : Fin k, P i j = 1 → A (r i) (c j) = 1 := Iff.rfl

/-- Definitional unfolding of `MatrixAvoids`. -/
theorem matrixAvoids_def {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (P : Matrix (Fin k) (Fin k) ℕ) : MatrixAvoids A P ↔ ¬ MatrixContains A P := Iff.rfl

/-- Negating `MatrixContains` yields `MatrixAvoids`. -/
@[simp] theorem not_matrixContains_iff {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} : ¬ MatrixContains A P ↔ MatrixAvoids A P := Iff.rfl

/-- Negating `MatrixAvoids` yields `MatrixContains`. -/
@[simp] theorem not_matrixAvoids_iff {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} : ¬ MatrixAvoids A P ↔ MatrixContains A P := Classical.not_not

/-- For `0`–`1` matrices `P` and `A`, pattern containment `MatrixContains A P` is equivalent to
the existence of a `k × k` submatrix of `A` dominating `P` entrywise. -/
theorem matrixContains_iff_submatrix_le {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsZeroOneMatrix P) (hA : IsZeroOneMatrix A) :
    MatrixContains A P ↔
      ∃ r c : Fin k ↪o Fin n, ∀ i j : Fin k, P i j ≤ A (r i) (c j) := by
  rw [matrixContains_def]
  refine exists_congr fun r ↦ exists_congr fun c ↦ ?_
  constructor
  · intro h i j
    rcases hP i j with hp0 | hp1
    · simp [hp0]
    · simp [hp1, h i j hp1]
  · intro h i j hp1
    have hle : 1 ≤ A (r i) (c j) := hp1 ▸ h i j
    have hle1 : A (r i) (c j) ≤ 1 := hA.le_one (r i) (c j)
    omega

/-- Matrix pattern containment between permutation matrices coincides with permutation pattern
containment `Equiv.Perm.ContainsPattern`. -/
theorem matrixContains_permMatrix_iff (π : PatternPerm) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MatrixContains (σ.permMatrix ℕ) (π.perm.permMatrix ℕ) ↔ σ.ContainsPattern π := by
  rw [matrixContains_def, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨r, c, hrc⟩
    refine ⟨r, fun i₁ i₂ ↦ ?_⟩
    have hσ : ∀ i : Fin π.size, σ (r i) = c (π.perm i) := fun i ↦
      (permMatrix_nat_apply_eq_one_iff σ (r i) (c (π.perm i))).mp
        (hrc i (π.perm i) ((permMatrix_nat_apply_eq_one_iff π.perm i (π.perm i)).mpr rfl))
    change σ (r i₁) < σ (r i₂) ↔ π.perm i₁ < π.perm i₂
    rw [hσ i₁, hσ i₂, c.lt_iff_lt]
  · rintro ⟨r, hiso⟩
    have hc_mono : StrictMono (fun j : Fin π.size ↦ σ (r (π.perm.symm j))) := by
      intro j₁ j₂ hj
      refine (hiso (π.perm.symm j₁) (π.perm.symm j₂)).mpr ?_
      simpa using hj
    refine ⟨r, OrderEmbedding.ofStrictMono _ hc_mono, fun i j hp ↦ ?_⟩
    have hij : π.perm i = j := (permMatrix_nat_apply_eq_one_iff π.perm i j).mp hp
    rw [permMatrix_nat_apply_eq_one_iff]
    change σ (r i) = σ (r (π.perm.symm j))
    rw [← hij, Equiv.symm_apply_apply]

/-- Matrix pattern avoidance between permutation matrices coincides with permutation pattern
avoidance `Equiv.Perm.AvoidsPattern`. -/
theorem matrixAvoids_permMatrix_iff (π : PatternPerm) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MatrixAvoids (σ.permMatrix ℕ) (π.perm.permMatrix ℕ) ↔ σ.AvoidsPattern π := by
  rw [matrixAvoids_def, Equiv.Perm.avoidsPattern_iff, matrixContains_permMatrix_iff]

/-- Direct order-embedding characterization of permutation matrix containment: `σ.permMatrix ℕ`
contains `π.permMatrix ℕ` if and only if there exists a strictly increasing map `e : Fin k ↪o Fin n`
on which `σ` induces the same relative order as `π`. -/
theorem matrixContains_permMatrix_iff_orderIso {k n : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin n)) :
    MatrixContains (σ.permMatrix ℕ) (π.permMatrix ℕ) ↔
      ∃ e : Fin k ↪o Fin n, ∀ a b : Fin k, σ (e a) < σ (e b) ↔ π a < π b := by
  rw [matrixContains_def]
  constructor
  · rintro ⟨r, c, hrc⟩
    refine ⟨r, fun a b ↦ ?_⟩
    have hσ : ∀ i : Fin k, σ (r i) = c (π i) := fun i ↦
      (permMatrix_nat_apply_eq_one_iff σ (r i) (c (π i))).mp
        (hrc i (π i) ((permMatrix_nat_apply_eq_one_iff π i (π i)).mpr rfl))
    rw [hσ a, hσ b, c.lt_iff_lt]
  · rintro ⟨e, hiso⟩
    have hc_mono : StrictMono (fun j : Fin k ↦ σ (e (π.symm j))) := by
      intro j₁ j₂ hj
      refine (hiso (π.symm j₁) (π.symm j₂)).mpr ?_
      simpa using hj
    refine ⟨e, OrderEmbedding.ofStrictMono _ hc_mono, fun i j hp ↦ ?_⟩
    have hij : π i = j := (permMatrix_nat_apply_eq_one_iff π i j).mp hp
    rw [permMatrix_nat_apply_eq_one_iff]
    change σ (e i) = σ (e (π.symm j))
    rw [← hij, Equiv.symm_apply_apply]

/-- Direct order-embedding characterization of permutation matrix avoidance: `σ.permMatrix ℕ`
avoids `π.permMatrix ℕ` if and only if no strictly increasing map `e : Fin k ↪o Fin n` preserves
the relative order of `π` under `σ`. -/
theorem matrixAvoids_permMatrix_iff_orderIso {k n : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin n)) :
    MatrixAvoids (σ.permMatrix ℕ) (π.permMatrix ℕ) ↔
      ∀ e : Fin k ↪o Fin n, ¬ ∀ a b : Fin k, σ (e a) < σ (e b) ↔ π a < π b := by
  rw [matrixAvoids_def, matrixContains_permMatrix_iff_orderIso, not_exists]

/-! ### Canonical Bridge with `PatternPerm.BoolMatrix` -/

/-- Convert a natural-number matrix `A : Matrix (Fin m) (Fin n) ℕ` to a Boolean matrix
`PatternPerm.BoolMatrix m n` by testing whether each entry equals `1`. -/
def toBoolMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : PatternPerm.BoolMatrix m n :=
  fun i j ↦ decide (A i j = 1)

/-- Definitional unfolding of `toBoolMatrix`. -/
theorem toBoolMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    toBoolMatrix A = fun i j ↦ decide (A i j = 1) := by
  rfl

/-- Entrywise evaluation of `toBoolMatrix`. -/
@[simp]
theorem toBoolMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    toBoolMatrix A i j = decide (A i j = 1) := by
  rfl

/-- Convert a Boolean matrix `B : PatternPerm.BoolMatrix m n` to a `{0, 1}`-valued matrix
`Matrix (Fin m) (Fin n) ℕ`. -/
def ofBoolMatrix {m n : ℕ} (B : PatternPerm.BoolMatrix m n) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if B i j then 1 else 0

/-- Definitional unfolding of `ofBoolMatrix`. -/
theorem ofBoolMatrix_def {m n : ℕ} (B : PatternPerm.BoolMatrix m n) :
    ofBoolMatrix B = Matrix.of fun i j ↦ if B i j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `ofBoolMatrix`. -/
@[simp]
theorem ofBoolMatrix_apply {m n : ℕ} (B : PatternPerm.BoolMatrix m n) (i : Fin m) (j : Fin n) :
    ofBoolMatrix B i j = if B i j then 1 else 0 := by
  rfl

/-- Every square matrix `ofBoolMatrix B` is a `0`–`1` matrix. -/
theorem isZeroOneMatrix_ofBoolMatrix {n : ℕ} (B : PatternPerm.BoolMatrix n n) :
    IsZeroOneMatrix (ofBoolMatrix B) := by
  intro i j
  change (if B i j = true then 1 else 0) = 0 ∨ (if B i j = true then 1 else 0) = 1
  cases B i j <;> simp

/-- Converting a Boolean matrix to `Matrix (Fin m) (Fin n) ℕ` and back recovers the original
Boolean matrix. -/
@[simp]
theorem toBoolMatrix_ofBoolMatrix {m n : ℕ} (B : PatternPerm.BoolMatrix m n) :
    toBoolMatrix (ofBoolMatrix B) = B := by
  funext i j
  change decide ((if B i j = true then 1 else 0) = 1) = B i j
  by_cases h : B i j <;> simp [h]

/-- Converting a `{0, 1}`-valued matrix to `PatternPerm.BoolMatrix m n` and back recovers the
original matrix. -/
theorem ofBoolMatrix_toBoolMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ofBoolMatrix (toBoolMatrix A) = A := by
  ext i j
  change (if decide (A i j = 1) = true then 1 else 0) = A i j
  rcases hA i j with h | h <;> simp [h]

/-- The Boolean matrix weight `(toBoolMatrix A).weight` equals `matrixOnes A`. -/
theorem weight_toBoolMatrix_eq_matrixOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    (toBoolMatrix A).weight = matrixOnes A := by
  rw [PatternPerm.BoolMatrix.weight_def, matrixOnes_def]
  congr 1

/-- `toBoolMatrix` sends `π.permMatrix ℕ` to `PatternPerm.BoolMatrix.permMatrix π`. -/
theorem toBoolMatrix_permMatrix {k : ℕ} (π : Equiv.Perm (Fin k)) :
    toBoolMatrix (π.permMatrix ℕ) = PatternPerm.BoolMatrix.permMatrix π := by
  funext i j
  rw [Bool.eq_iff_iff, PatternPerm.BoolMatrix.permMatrix_apply_eq_true]
  change decide (π.permMatrix ℕ i j = 1) = true ↔ π i = j
  rw [decide_eq_true_eq, permMatrix_nat_apply_eq_one_iff]

/-- For a `0`–`1` pattern matrix `P`, matrix containment `MatrixContains A P` agrees with
`PatternPerm.BoolMatrix.ContainsPattern` on `toBoolMatrix A` and `toBoolMatrix P`. -/
theorem matrixContains_iff_boolMatrix_containsPattern {k n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    (hP : IsZeroOneMatrix P) :
    MatrixContains A P ↔ (toBoolMatrix A).ContainsPattern (toBoolMatrix P) := by
  rw [matrixContains_def, PatternPerm.BoolMatrix.containsPattern_def]
  refine exists_congr fun r ↦ exists_congr fun c ↦ ?_
  refine forall₂_congr fun i j ↦ ?_
  rcases hP i j with hp0 | hp1
  · simp [hp0]
  · simp [hp1]

/-- For a `0`–`1` pattern matrix `P`, matrix avoidance `MatrixAvoids A P` agrees with
`PatternPerm.BoolMatrix.AvoidsPattern` on `toBoolMatrix A` and `toBoolMatrix P`. -/
theorem matrixAvoids_iff_boolMatrix_avoidsPattern {k n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    (hP : IsZeroOneMatrix P) :
    MatrixAvoids A P ↔ (toBoolMatrix A).AvoidsPattern (toBoolMatrix P) := by
  rw [matrixAvoids_def, PatternPerm.BoolMatrix.avoidsPattern_iff,
    matrixContains_iff_boolMatrix_containsPattern hP]

/-- The finset `T_n(P)` of all `n × n` `0`–`1` matrices avoiding `P`. -/
noncomputable def avoidingZeroOneMatrices {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) ℕ) := by
  classical exact (zeroOneMatrices n).filter (MatrixAvoids · P)

/-- A matrix belongs to `avoidingZeroOneMatrices P n` if and only if it is a `0`–`1` matrix
avoiding `P`. -/
@[simp]
theorem mem_avoidingZeroOneMatrices {k n : ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ avoidingZeroOneMatrices P n ↔ IsZeroOneMatrix A ∧ MatrixAvoids A P := by
  simp [avoidingZeroOneMatrices]

/-- For every nonempty permutation matrix `P` (`1 ≤ k`), the `n × n` zero matrix avoids `P` and
therefore belongs to `avoidingZeroOneMatrices P n`. -/
theorem zero_mem_avoidingZeroOneMatrices {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℕ) ∈ avoidingZeroOneMatrices P n := by
  rw [mem_avoidingZeroOneMatrices]
  refine ⟨isZeroOneMatrix_zero, ?_⟩
  rcases hP with ⟨π, rfl⟩
  rintro ⟨r, c, hrc⟩
  let i₀ : Fin k := ⟨0, hk⟩
  have h1 : (0 : Matrix (Fin n) (Fin n) ℕ) (r i₀) (c (π i₀)) = 1 :=
    hrc i₀ (π i₀) ((permMatrix_nat_apply_eq_one_iff π i₀ (π i₀)).mpr rfl)
  simp at h1

/-- For every nonempty permutation matrix `P` (`1 ≤ k`), `avoidingZeroOneMatrices P n` is
nonempty. -/
theorem avoidingZeroOneMatrices_nonempty {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    (avoidingZeroOneMatrices P n).Nonempty :=
  ⟨0, zero_mem_avoidingZeroOneMatrices hk hP n⟩

/-- The finset of all `n × n` permutation matrices avoiding `P`. -/
noncomputable def avoidingPermMatrices {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) ℕ) := by
  classical exact (permMatrices n).filter (MatrixAvoids · P)

/-- A matrix belongs to `avoidingPermMatrices P n` if and only if it is a permutation matrix
avoiding `P`. -/
@[simp]
theorem mem_avoidingPermMatrices {k n : ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ avoidingPermMatrices P n ↔ IsPermMatrix A ∧ MatrixAvoids A P := by
  simp [avoidingPermMatrices]

/-- Every `P`-avoiding permutation matrix is a `P`-avoiding `0`–`1` matrix. -/
theorem avoidingPermMatrices_subset_avoidingZeroOneMatrices {k : ℕ}
    (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) :
    avoidingPermMatrices P n ⊆ avoidingZeroOneMatrices P n := by
  intro A hA
  rw [mem_avoidingPermMatrices] at hA
  exact mem_avoidingZeroOneMatrices.mpr ⟨hA.1.isZeroOneMatrix, hA.2⟩

/-- The Stanley–Wilf count `S_P(n)`: the number of `n × n` permutation matrices avoiding `P`. -/
noncomputable def stanleyWilfCount {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) : ℕ :=
  #(avoidingPermMatrices P n)

/-- Definitional unfolding of `stanleyWilfCount`. -/
theorem stanleyWilfCount_def {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) :
    stanleyWilfCount P n = #(avoidingPermMatrices P n) := by
  rfl

/-- The number of `P`-avoiding `n × n` permutation matrices is at most the number of `P`-avoiding
`n × n` `0`–`1` matrices. -/
theorem stanleyWilfCount_le_card_avoidingZeroOneMatrices {k : ℕ}
    (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) :
    stanleyWilfCount P n ≤ #(avoidingZeroOneMatrices P n) :=
  Finset.card_le_card (avoidingPermMatrices_subset_avoidingZeroOneMatrices P n)

/-- For a nonempty permutation pattern `π : PatternPerm` with permutation matrix
`P = π.perm.permMatrix ℕ`, the matrix Stanley–Wilf count `S_P(n)` equals the permutation
avoidance cardinality `#(Equiv.Perm.avoidsFinset n π)` (`|\mathrm{Av}_n(\pi)|`). -/
theorem stanleyWilfCount_permMatrix_eq_card_avoidsFinset (π : PatternPerm) (n : ℕ) :
    stanleyWilfCount (π.perm.permMatrix ℕ) n = #(Equiv.Perm.avoidsFinset n π) := by
  have heq : avoidingPermMatrices (π.perm.permMatrix ℕ) n =
      (Equiv.Perm.avoidsFinset n π).image (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℕ) := by
    ext A
    simp only [mem_avoidingPermMatrices, IsPermMatrix, Finset.mem_image,
      Equiv.Perm.mem_avoidsFinset]
    constructor
    · rintro ⟨⟨σ, rfl⟩, hav⟩
      exact ⟨σ, (matrixAvoids_permMatrix_iff π σ).mp hav, rfl⟩
    · rintro ⟨σ, hav, rfl⟩
      exact ⟨⟨σ, rfl⟩, (matrixAvoids_permMatrix_iff π σ).mpr hav⟩
  rw [stanleyWilfCount_def, heq, Finset.card_image_of_injective _ (permMatrix_nat_injective n)]

/-- The Füredi–Hajnal extremal function `\mathrm{ex}(n, P)`: the maximum number of `1`-entries in
an `n × n` `0`–`1` matrix avoiding `P`. -/
noncomputable def extremalOnes {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) : ℕ :=
  (avoidingZeroOneMatrices P n).sup matrixOnes

/-- Definitional unfolding of `extremalOnes`. -/
theorem extremalOnes_def {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) :
    extremalOnes P n = (avoidingZeroOneMatrices P n).sup matrixOnes := by
  rfl

/-- Every `P`-avoiding `0`–`1` matrix `A` has at most `extremalOnes P n` ones. -/
theorem matrixOnes_le_extremalOnes {k n : ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ avoidingZeroOneMatrices P n) :
    matrixOnes A ≤ extremalOnes P n :=
  Finset.le_sup hA

/-- Whenever `P` is a nonempty permutation matrix (`1 ≤ k`), the maximum `extremalOnes P n` is
attained by some matrix in `avoidingZeroOneMatrices P n`. -/
theorem exists_mem_avoidingZeroOneMatrices_matrixOnes_eq {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    ∃ A ∈ avoidingZeroOneMatrices P n, matrixOnes A = extremalOnes P n := by
  obtain ⟨A, hA, hmax⟩ :=
    (avoidingZeroOneMatrices P n).exists_max_image matrixOnes
      (avoidingZeroOneMatrices_nonempty hk hP n)
  exact ⟨A, hA, le_antisymm (Finset.le_sup hA) (Finset.sup_le hmax)⟩

/-! ### Block Contraction, Permutation Lifts, and the Lift Counting Bound -/

/-- The `a`-th contiguous block interval `I_a = [a t, (a + 1) t)` inside `Fin (t * n)`. -/
def blockInterval (t n : ℕ) (a : Fin n) : Finset (Fin (t * n)) :=
  Finset.univ.filter fun r : Fin (t * n) ↦ a.val * t ≤ r.val ∧ r.val < (a.val + 1) * t

/-- Definitional unfolding of `blockInterval`. -/
theorem blockInterval_def (t n : ℕ) (a : Fin n) :
    blockInterval t n a =
      Finset.univ.filter fun r : Fin (t * n) ↦ a.val * t ≤ r.val ∧ r.val < (a.val + 1) * t := by
  rfl

/-- Membership characterization for `blockInterval t n a`. -/
theorem mem_blockInterval {t n : ℕ} {a : Fin n} {r : Fin (t * n)} :
    r ∈ blockInterval t n a ↔ a.val * t ≤ r.val ∧ r.val < (a.val + 1) * t := by
  simp [blockInterval]

private theorem lt_of_mem_blockInterval_of_lt {t n : ℕ} {a₁ a₂ : Fin n}
    {r₁ r₂ : Fin (t * n)} (ha : a₁ < a₂)
    (hr₁ : r₁ ∈ blockInterval t n a₁) (hr₂ : r₂ ∈ blockInterval t n a₂) :
    r₁ < r₂ := by
  rw [mem_blockInterval] at hr₁ hr₂
  have hle : (a₁.val + 1) * t ≤ a₂.val * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt ha)
  exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hr₁.2 (hle.trans hr₂.1))

private def blockSplitEquiv {t n : ℕ} (ht : 1 ≤ t) : Fin (t * n) ≃ Fin n × Fin t where
  toFun r :=
    (⟨r.val / t, (Nat.div_lt_iff_lt_mul ht).mpr (lt_of_lt_of_eq r.isLt (Nat.mul_comm t n))⟩,
     ⟨r.val % t, Nat.mod_lt r.val ht⟩)
  invFun p :=
    ⟨p.1.val * t + p.2.val, by
      calc p.1.val * t + p.2.val
        _ < p.1.val * t + t := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * t := by ring
        _ ≤ n * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt p.1.isLt)
        _ = t * n := Nat.mul_comm n t⟩
  left_inv r := by
    ext
    dsimp
    rw [Nat.mul_comm (r.val / t) t]
    exact Nat.div_add_mod r.val t
  right_inv p := by
    rcases p with ⟨a, u⟩
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt u.isLt, zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem mem_blockInterval_iff_split_fst {t n : ℕ} (ht : 1 ≤ t)
    {a : Fin n} {r : Fin (t * n)} :
    r ∈ blockInterval t n a ↔ (blockSplitEquiv ht r).1 = a := by
  rw [mem_blockInterval, Fin.ext_iff]
  change (a.val * t ≤ r.val ∧ r.val < (a.val + 1) * t) ↔ r.val / t = a.val
  rw [← Nat.le_div_iff_mul_le ht, ← Nat.div_lt_iff_lt_mul ht]
  omega

/-- Each block interval `blockInterval t n a` has cardinality `t`. -/
theorem card_blockInterval (t n : ℕ) (a : Fin n) :
    #(blockInterval t n a) = t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hemp : blockInterval 0 n a = ∅ := by
      ext r
      exact Fin.elim0 (Fin.cast (Nat.zero_mul n) r)
    simp [hemp]
  · let f : Fin t → Fin (t * n) := fun u ↦ (blockSplitEquiv ht).symm (a, u)
    have hf : Function.Injective f := fun u₁ u₂ h ↦ by
      have h' := congrArg (blockSplitEquiv ht) h
      simpa [f] using h'
    have heq : blockInterval t n a = Finset.univ.image f := by
      ext r
      simp only [mem_blockInterval_iff_split_fst ht, Finset.mem_image, Finset.mem_univ,
        true_and, f]
      constructor
      · intro ha
        refine ⟨(blockSplitEquiv ht r).2, ?_⟩
        calc (blockSplitEquiv ht).symm (a, (blockSplitEquiv ht r).2)
          _ = (blockSplitEquiv ht).symm (blockSplitEquiv ht r) := by
            congr 1; exact Prod.ext ha.symm rfl
          _ = r := Equiv.symm_apply_apply _ _
      · rintro ⟨u, rfl⟩
        rw [Equiv.apply_symm_apply]
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- The `t`-block contraction `\mathrm{cont}_t(A)` of a `(t * n) × (t * n)` matrix `A`, whose
`(a, b)` entry is `1` if and only if `A` has at least one `1`-entry in
`blockInterval t n a × blockInterval t n b`. -/
noncomputable def blockContract (t n : ℕ) (A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ) :
    Matrix (Fin n) (Fin n) ℕ := by
  classical exact Matrix.of fun a b ↦
    if ∃ r ∈ blockInterval t n a, ∃ c ∈ blockInterval t n b, A r c = 1 then 1 else 0

/-- Every block contraction `blockContract t n A` is a `0`–`1` matrix. -/
theorem isZeroOneMatrix_blockContract (t n : ℕ)
    (A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ) :
    IsZeroOneMatrix (blockContract t n A) := by
  classical
  intro a b
  dsimp [blockContract]
  split_ifs <;> simp

/-- Entry `1` characterization of `blockContract t n A`. -/
theorem blockContract_apply_eq_one_iff {t n : ℕ}
    {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ} {a b : Fin n} :
    blockContract t n A a b = 1 ↔
      ∃ r ∈ blockInterval t n a, ∃ c ∈ blockInterval t n b, A r c = 1 := by
  classical
  simp [blockContract]

/-- Entry `0` characterization of `blockContract t n A`. -/
theorem blockContract_apply_eq_zero_iff {t n : ℕ}
    {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ} {a b : Fin n} :
    blockContract t n A a b = 0 ↔
      ∀ r ∈ blockInterval t n a, ∀ c ∈ blockInterval t n b, A r c ≠ 1 := by
  classical
  simp [blockContract]

private theorem blockCoord_cast_eq_blockSplitEquiv_symm {t n : ℕ} (ht : 0 < t)
    (a : Fin n) (u : Fin t) :
    PatternPerm.BoolMatrix.blockCoord (a.cast (Nat.mul_div_right n ht).symm) u =
      (blockSplitEquiv ht).symm (a, u) := by
  ext
  rfl

/-- For `0 < t`, `blockContract t n A a b = 1` if and only if
`(toBoolMatrix A).contractBlocks t` has entry `true` at the corresponding block `(a, b)`. -/
theorem blockContract_apply_eq_one_iff_contractBlocks {t n : ℕ} (ht : 0 < t)
    (A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ) (a b : Fin n) :
    blockContract t n A a b = 1 ↔
      (toBoolMatrix A).contractBlocks t
        (a.cast (Nat.mul_div_right n ht).symm)
        (b.cast (Nat.mul_div_right n ht).symm) = true := by
  rw [blockContract_apply_eq_one_iff, PatternPerm.BoolMatrix.contractBlocks_apply_eq_true]
  constructor
  · rintro ⟨r, hr, c, hc, hrc⟩
    refine ⟨(blockSplitEquiv ht r).2, (blockSplitEquiv ht c).2, ?_⟩
    have hra : (blockSplitEquiv ht r).1 = a := (mem_blockInterval_iff_split_fst ht).mp hr
    have hcb : (blockSplitEquiv ht c).1 = b := (mem_blockInterval_iff_split_fst ht).mp hc
    have hr' : PatternPerm.BoolMatrix.blockCoord
        (a.cast (Nat.mul_div_right n ht).symm) (blockSplitEquiv ht r).2 = r := by
      rw [blockCoord_cast_eq_blockSplitEquiv_symm ht, ← hra, Prod.mk.eta, Equiv.symm_apply_apply]
    have hc' : PatternPerm.BoolMatrix.blockCoord
        (b.cast (Nat.mul_div_right n ht).symm) (blockSplitEquiv ht c).2 = c := by
      rw [blockCoord_cast_eq_blockSplitEquiv_symm ht, ← hcb, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [hr', hc', toBoolMatrix_apply, decide_eq_true_eq]
    exact hrc
  · rintro ⟨i, j, hij⟩
    refine ⟨PatternPerm.BoolMatrix.blockCoord (a.cast (Nat.mul_div_right n ht).symm) i, ?_,
      PatternPerm.BoolMatrix.blockCoord (b.cast (Nat.mul_div_right n ht).symm) j, ?_, ?_⟩
    · rw [mem_blockInterval_iff_split_fst ht, blockCoord_cast_eq_blockSplitEquiv_symm ht,
        Equiv.apply_symm_apply]
    · rw [mem_blockInterval_iff_split_fst ht, blockCoord_cast_eq_blockSplitEquiv_symm ht,
        Equiv.apply_symm_apply]
    · simpa [toBoolMatrix_apply] using hij

/-- For `0 < t`, the Boolean matrix `toBoolMatrix (blockContract t n A)` agrees entrywise with
`PatternPerm.BoolMatrix.contractBlocks t (toBoolMatrix A)` under the size identification
`t * n / t = n`. -/
theorem toBoolMatrix_blockContract {t n : ℕ} (ht : 0 < t)
    (A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ) (a b : Fin n) :
    toBoolMatrix (blockContract t n A) a b =
      (toBoolMatrix A).contractBlocks t
        (a.cast (Nat.mul_div_right n ht).symm)
        (b.cast (Nat.mul_div_right n ht).symm) := by
  rw [Bool.eq_iff_iff, toBoolMatrix_apply, decide_eq_true_eq]
  exact blockContract_apply_eq_one_iff_contractBlocks ht A a b

/-- Block contraction preserves pattern avoidance for every permutation matrix pattern `P`. -/
theorem matrixAvoids_blockContract {k t n : ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    (hP : IsPermMatrix P) {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ}
    (hA : MatrixAvoids A P) :
    MatrixAvoids (blockContract t n A) P := by
  rcases hP with ⟨π, rfl⟩
  rintro ⟨rBlk, cBlk, hBlk⟩
  apply hA
  have hwit : ∀ i : Fin k, ∃ r ∈ blockInterval t n (rBlk i),
      ∃ c ∈ blockInterval t n (cBlk (π i)), A r c = 1 := fun i ↦
    blockContract_apply_eq_one_iff.mp
      (hBlk i (π i) ((permMatrix_nat_apply_eq_one_iff π i (π i)).mpr rfl))
  choose rWit hrWit hwitCol using hwit
  choose cWit hcWit hAwit using hwitCol
  have hr_mono : StrictMono rWit := fun i₁ i₂ hi ↦
    lt_of_mem_blockInterval_of_lt (rBlk.lt_iff_lt.mpr hi) (hrWit i₁) (hrWit i₂)
  have hc_mono : StrictMono (fun j : Fin k ↦ cWit (π.symm j)) := by
    intro j₁ j₂ hj
    have hmem₁ : cWit (π.symm j₁) ∈ blockInterval t n (cBlk j₁) := by
      simpa using hcWit (π.symm j₁)
    have hmem₂ : cWit (π.symm j₂) ∈ blockInterval t n (cBlk j₂) := by
      simpa using hcWit (π.symm j₂)
    exact lt_of_mem_blockInterval_of_lt (cBlk.lt_iff_lt.mpr hj) hmem₁ hmem₂
  refine ⟨OrderEmbedding.ofStrictMono rWit hr_mono,
    OrderEmbedding.ofStrictMono (fun j ↦ cWit (π.symm j)) hc_mono, fun i j hp ↦ ?_⟩
  have hij : π i = j := (permMatrix_nat_apply_eq_one_iff π i j).mp hp
  change A (rWit i) (cWit (π.symm j)) = 1
  rw [← hij, Equiv.symm_apply_apply]
  exact hAwit i

/-- Contrapositive of `matrixAvoids_blockContract`: if `blockContract t n A` contains a
permutation matrix `P`, then `A` itself contains `P`. -/
theorem matrixContains_of_matrixContains_blockContract {k t n : ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P)
    {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ}
    (hcon : MatrixContains (blockContract t n A) P) :
    MatrixContains A P := by
  by_contra hA
  exact matrixAvoids_blockContract hP hA hcon

/-- If `A` avoids a permutation matrix `P`, then `blockContract t n A` belongs to
`avoidingZeroOneMatrices P n`. -/
theorem blockContract_mem_avoidingZeroOneMatrices {k t n : ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P)
    {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ} (hA : MatrixAvoids A P) :
    blockContract t n A ∈ avoidingZeroOneMatrices P n :=
  mem_avoidingZeroOneMatrices.mpr
    ⟨isZeroOneMatrix_blockContract t n A, matrixAvoids_blockContract hP hA⟩

/-- The finset `\mathcal{L}_t(B)` of `(t * n) × (t * n)` permutation matrices `A` whose nonzero
entries are supported in the union of blocks `blockInterval t n a × blockInterval t n b` with
`B a b = 1`. -/
noncomputable def permLifts (t n : ℕ) (B : Matrix (Fin n) (Fin n) ℕ) :
    Finset (Matrix (Fin (t * n)) (Fin (t * n)) ℕ) := by
  classical exact (permMatrices (t * n)).filter fun A ↦
    ∀ r c : Fin (t * n), A r c ≠ 0 →
      ∃ a b : Fin n, B a b = 1 ∧ r ∈ blockInterval t n a ∧ c ∈ blockInterval t n b

/-- Membership characterization for `permLifts t n B`. -/
@[simp]
theorem mem_permLifts {t n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
    {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ} :
    A ∈ permLifts t n B ↔
      IsPermMatrix A ∧
        ∀ r c : Fin (t * n), A r c ≠ 0 →
          ∃ a b : Fin n, B a b = 1 ∧ r ∈ blockInterval t n a ∧ c ∈ blockInterval t n b := by
  classical
  simp [permLifts]

/-- Every `(t * n) × (t * n)` permutation matrix `A` (with `1 ≤ t`) is a permutation lift of its
own `t`-block contraction `blockContract t n A`. -/
theorem mem_permLifts_blockContract {t n : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin (t * n)) (Fin (t * n)) ℕ} (hA : IsPermMatrix A) :
    A ∈ permLifts t n (blockContract t n A) := by
  rw [mem_permLifts]
  refine ⟨hA, fun r c hrc ↦ ?_⟩
  have h1 : A r c = 1 := (hA.isZeroOneMatrix.eq_one_iff_ne_zero r c).mpr hrc
  let a : Fin n := (blockSplitEquiv ht r).1
  let b : Fin n := (blockSplitEquiv ht c).1
  have hr : r ∈ blockInterval t n a := (mem_blockInterval_iff_split_fst ht).mpr rfl
  have hc : c ∈ blockInterval t n b := (mem_blockInterval_iff_split_fst ht).mpr rfl
  exact ⟨a, b, blockContract_apply_eq_one_iff.mpr ⟨r, hr, c, hc, h1⟩, hr, hc⟩

/-- Contraction union bound: for `1 ≤ t` and any permutation matrix `P`, the number of `P`-avoiding
`(t * n) × (t * n)` permutation matrices is bounded by the sum of `#(permLifts t n B)` over all
`B ∈ avoidingZeroOneMatrices P n`. -/
theorem stanleyWilfCount_le_sum_card_permLifts {k t n : ℕ} (ht : 1 ≤ t)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    stanleyWilfCount P (t * n) ≤
      ∑ B ∈ avoidingZeroOneMatrices P n, #(permLifts t n B) := by
  have hsub : avoidingPermMatrices P (t * n) ⊆
      (avoidingZeroOneMatrices P n).biUnion (permLifts t n) := by
    intro A hA
    rw [mem_avoidingPermMatrices] at hA
    exact Finset.mem_biUnion.mpr
      ⟨blockContract t n A, blockContract_mem_avoidingZeroOneMatrices hP hA.2,
        mem_permLifts_blockContract ht hA.1⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-! #### Fiber-bijection proof of the lift cardinality bound -/

private noncomputable def liftPermFinset (t n : ℕ) (B : Matrix (Fin n) (Fin n) ℕ) :
    Finset (Equiv.Perm (Fin (t * n))) := by
  classical exact Finset.univ.filter fun σ : Equiv.Perm (Fin (t * n)) ↦
    σ.permMatrix ℕ ∈ permLifts t n B

private theorem card_permLifts_eq_card_liftPermFinset (t n : ℕ)
    (B : Matrix (Fin n) (Fin n) ℕ) :
    #(permLifts t n B) = #(liftPermFinset t n B) := by
  have heq : permLifts t n B =
      (liftPermFinset t n B).image (fun σ : Equiv.Perm (Fin (t * n)) ↦ σ.permMatrix ℕ) := by
    ext A
    simp only [liftPermFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hA
      rcases (mem_permLifts.mp hA).1 with ⟨σ, rfl⟩
      exact ⟨σ, hA, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact hσ
  rw [heq, Finset.card_image_of_injective _ (permMatrix_nat_injective (t * n))]

private theorem entry_eq_one_of_mem_liftPermFinset {t n : ℕ} (ht : 1 ≤ t)
    {B : Matrix (Fin n) (Fin n) ℕ} {σ : Equiv.Perm (Fin (t * n))}
    (hσ : σ ∈ liftPermFinset t n B) (r : Fin (t * n)) :
    B (blockSplitEquiv ht r).1 (blockSplitEquiv ht (σ r)).1 = 1 := by
  simp only [liftPermFinset, Finset.mem_filter, Finset.mem_univ, true_and, mem_permLifts] at hσ
  have hne : σ.permMatrix ℕ r (σ r) ≠ 0 := by
    rw [(permMatrix_nat_apply_eq_one_iff σ r (σ r)).mpr rfl]
    exact one_ne_zero
  obtain ⟨a, b, hab, hr, hc⟩ := hσ.2 r (σ r) hne
  have ha : (blockSplitEquiv ht r).1 = a := (mem_blockInterval_iff_split_fst ht).mp hr
  have hb : (blockSplitEquiv ht (σ r)).1 = b := (mem_blockInterval_iff_split_fst ht).mp hc
  rwa [ha, hb]

private def colBlockFiber {t n : ℕ} (ht : 1 ≤ t) (σ : Equiv.Perm (Fin (t * n)))
    (b : Fin n) : Finset (Fin (t * n)) :=
  Finset.univ.filter fun r : Fin (t * n) ↦ (blockSplitEquiv ht (σ r)).1 = b

private theorem card_colBlockFiber {t n : ℕ} (ht : 1 ≤ t)
    (σ : Equiv.Perm (Fin (t * n))) (b : Fin n) :
    #(colBlockFiber ht σ b) = t := by
  let g : Fin t → Fin (t * n) := fun u ↦ σ.symm ((blockSplitEquiv ht).symm (b, u))
  have hg : Function.Injective g := fun u₁ u₂ h ↦ by
    have h' := congrArg (fun x ↦ blockSplitEquiv ht (σ x)) h
    simpa [g] using h'
  have heq : colBlockFiber ht σ b = Finset.univ.image g := by
    ext r
    simp only [colBlockFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    constructor
    · intro hb
      refine ⟨(blockSplitEquiv ht (σ r)).2, ?_⟩
      apply σ.injective
      rw [Equiv.apply_symm_apply]
      calc (blockSplitEquiv ht).symm (b, (blockSplitEquiv ht (σ r)).2)
        _ = (blockSplitEquiv ht).symm (blockSplitEquiv ht (σ r)) := by
          congr 1; exact Prod.ext hb.symm rfl
        _ = σ r := Equiv.symm_apply_apply _ _
    · rintro ⟨u, rfl⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [heq, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]

private noncomputable def colFiberPerm {t n : ℕ} (ht : 1 ≤ t)
    (σ : Equiv.Perm (Fin (t * n))) (b : Fin n) : Equiv.Perm (Fin t) := by
  let emb := (colBlockFiber ht σ b).orderEmbOfFin (card_colBlockFiber ht σ b)
  let toU : Fin t → Fin t := fun i ↦ (blockSplitEquiv ht (σ (emb i))).2
  have hinj : Function.Injective toU := by
    intro i₁ i₂ h₂
    have h₁a : (blockSplitEquiv ht (σ (emb i₁))).1 = b :=
      (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem (colBlockFiber ht σ b) (card_colBlockFiber ht σ b) i₁)).2
    have h₁b : (blockSplitEquiv ht (σ (emb i₂))).1 = b :=
      (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem (colBlockFiber ht σ b) (card_colBlockFiber ht σ b) i₂)).2
    have hprod : blockSplitEquiv ht (σ (emb i₁)) = blockSplitEquiv ht (σ (emb i₂)) :=
      Prod.ext (h₁a.trans h₁b.symm) h₂
    exact emb.injective (σ.injective ((blockSplitEquiv ht).injective hprod))
  exact Equiv.ofBijective toU (Finite.injective_iff_bijective.mp hinj)

private theorem colFiberPerm_apply {t n : ℕ} (ht : 1 ≤ t)
    (σ : Equiv.Perm (Fin (t * n))) (b : Fin n) (i : Fin t) :
    colFiberPerm ht σ b i =
      (blockSplitEquiv ht
        (σ ((colBlockFiber ht σ b).orderEmbOfFin (card_colBlockFiber ht σ b) i))).2 :=
  rfl

private theorem orderEmbOfFin_congr_apply {α : Type*} [LinearOrder α]
    {s₁ s₂ : Finset α} {k : ℕ} (hs : s₁ = s₂) (h₁ : #s₁ = k) (h₂ : #s₂ = k) (i : Fin k) :
    s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ i := by
  cases hs
  rfl

/-- The finset of column indices `b` in row `a` where `B a b = 1`. -/
def rowOnesFinset {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) : Finset (Fin n) :=
  {b : Fin n | B a b = 1}

/-- Definitional unfolding of `rowOnesFinset`. -/
theorem rowOnesFinset_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) (a : Fin n) :
    rowOnesFinset B a = ({b : Fin n | B a b = 1} : Finset (Fin n)) := by
  rfl

/-- Membership characterization for `rowOnesFinset B a`. -/
@[simp]
theorem mem_rowOnesFinset {n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ} {a b : Fin n} :
    b ∈ rowOnesFinset B a ↔ B a b = 1 := by
  simp [rowOnesFinset]

private noncomputable def encodeLiftPerm {t n : ℕ} (ht : 1 ≤ t)
    (B : Matrix (Fin n) (Fin n) ℕ)
    (σ : {σ : Equiv.Perm (Fin (t * n)) // σ ∈ liftPermFinset t n B}) :
    (∀ a : Fin n, Fin t → {b : Fin n // b ∈ rowOnesFinset B a}) ×
      (Fin n → Equiv.Perm (Fin t)) :=
  (fun a u ↦
    ⟨(blockSplitEquiv ht (σ.1 ((blockSplitEquiv ht).symm (a, u)))).1, by
      simp only [rowOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hent := entry_eq_one_of_mem_liftPermFinset ht σ.2 ((blockSplitEquiv ht).symm (a, u))
      simpa using hent⟩,
   colFiberPerm ht σ.1)

private theorem encodeLiftPerm_injective {t n : ℕ} (ht : 1 ≤ t)
    (B : Matrix (Fin n) (Fin n) ℕ) :
    Function.Injective (encodeLiftPerm ht B) := by
  rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ henc
  have hf := congrArg Prod.fst henc
  have hτ := congrArg Prod.snd henc
  have hfst : ∀ r : Fin (t * n),
      (blockSplitEquiv ht (σ₁ r)).1 = (blockSplitEquiv ht (σ₂ r)).1 := by
    intro r
    let a := (blockSplitEquiv ht r).1
    let u := (blockSplitEquiv ht r).2
    have hr : (blockSplitEquiv ht).symm (a, u) = r := by
      dsimp [a, u]
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
    have hval := congrArg Subtype.val (congrFun (congrFun hf a) u)
    dsimp [encodeLiftPerm] at hval
    rwa [hr] at hval
  have hfib : ∀ b : Fin n, colBlockFiber ht σ₁ b = colBlockFiber ht σ₂ b := by
    intro b
    ext r
    simp [colBlockFiber, hfst r]
  apply Subtype.ext
  ext r
  have hsnd : (blockSplitEquiv ht (σ₁ r)).2 = (blockSplitEquiv ht (σ₂ r)).2 := by
    let b := (blockSplitEquiv ht (σ₁ r)).1
    have hr_mem : r ∈ colBlockFiber ht σ₁ b := by simp [colBlockFiber, b]
    rw [← Finset.image_orderEmbOfFin_univ (colBlockFiber ht σ₁ b)
      (card_colBlockFiber ht σ₁ b), Finset.mem_image] at hr_mem
    obtain ⟨i, -, hi₁⟩ := hr_mem
    have hi₂ : (colBlockFiber ht σ₂ b).orderEmbOfFin (card_colBlockFiber ht σ₂ b) i = r := by
      rw [← orderEmbOfFin_congr_apply (hfib b) (card_colBlockFiber ht σ₁ b)
        (card_colBlockFiber ht σ₂ b) i, hi₁]
    have hτbi : colFiberPerm ht σ₁ b i = colFiberPerm ht σ₂ b i :=
      congrFun (congrArg (fun g ↦ g b) hτ) i
    rw [colFiberPerm_apply, colFiberPerm_apply, hi₁, hi₂] at hτbi
    exact hτbi
  have hprod : blockSplitEquiv ht (σ₁ r) = blockSplitEquiv ht (σ₂ r) :=
    Prod.ext (hfst r) hsnd
  exact congrArg Fin.val ((blockSplitEquiv ht).injective hprod)

/-- Row-product upper bound on the number of `t`-lifts of `B`: for `1 ≤ t`,
`#(permLifts t n B) ≤ (t!)^n * ∏ a, #(rowOnesFinset B a)^t`. -/
theorem card_permLifts_le_rowOnes_prod {t n : ℕ} (ht : 1 ≤ t)
    (B : Matrix (Fin n) (Fin n) ℕ) :
    #(permLifts t n B) ≤
      t.factorial ^ n * ∏ a : Fin n, (#(rowOnesFinset B a)) ^ t := by
  rw [card_permLifts_eq_card_liftPermFinset, ← Fintype.card_coe]
  have hcard := Fintype.card_le_of_injective (encodeLiftPerm ht B) (encodeLiftPerm_injective ht B)
  simpa [-mem_rowOnesFinset, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun,
    Fintype.card_perm, Nat.mul_comm] using hcard

private theorem prod_natCast_le_pow_mean {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    (∏ a : Fin n, (r a : ℝ)) ≤ ((∑ a : Fin n, (r a : ℝ)) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ : Fin n ↦ 1 / (n : ℝ)) (fun a : Fin n ↦ (r a : ℝ))
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
    (fun a _ ↦ Nat.cast_nonneg (r a))
  have harith : (∑ a : Fin n, (1 / (n : ℝ)) * (r a : ℝ)) =
      (∑ a : Fin n, (r a : ℝ)) / (n : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [harith] at hgm
  have hpow : (∏ a : Fin n, (r a : ℝ) ^ (1 / (n : ℝ))) ^ n ≤
      ((∑ a : Fin n, (r a : ℝ)) / (n : ℝ)) ^ n :=
    pow_le_pow_left₀
      (Finset.prod_nonneg fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg (r a)) _) hgm n
  have hlhs : (∏ a : Fin n, (r a : ℝ) ^ (1 / (n : ℝ))) ^ n = ∏ a : Fin n, (r a : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (r a)),
      one_div_mul_cancel hn_ne, Real.rpow_one]
  rwa [hlhs] at hpow

/-- Upper bound on the number of `t`-lifts of an `n × n` `0`–`1` matrix `B`: for `1 ≤ t` and
`1 ≤ n`, the finset `permLifts t n B` satisfies
`#(permLifts t n B) ≤ (t!)^n * (|B| / n)^(t * n)`. -/
theorem card_permLifts_le {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℕ} (hB : IsZeroOneMatrix B) :
    (#(permLifts t n B) : ℝ) ≤
      ((t.factorial : ℝ) ^ n) * (((matrixOnes B : ℝ) / (n : ℝ)) ^ (t * n)) := by
  have hnat : (#(permLifts t n B) : ℝ) ≤
      ((t.factorial : ℝ) ^ n) * ((∏ a : Fin n, (#(rowOnesFinset B a) : ℝ)) ^ t) := by
    have h1 : (#(permLifts t n B) : ℝ) ≤
        ((t.factorial ^ n * ∏ a : Fin n, (#(rowOnesFinset B a)) ^ t : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_permLifts_le_rowOnes_prod ht B)
    simpa [Finset.prod_pow] using h1
  have hsum_nat : (∑ a : Fin n, #(rowOnesFinset B a)) = matrixOnes B := by
    have hrow : ∀ a : Fin n, #(rowOnesFinset B a) = ∑ b : Fin n, B a b := fun a ↦ by
      rw [rowOnesFinset, Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases hB a b with h | h <;> simp [h]
    simp_rw [hrow]
    exact hB.sum_eq_matrixOnes
  have hsum : (∑ a : Fin n, (#(rowOnesFinset B a) : ℝ)) = (matrixOnes B : ℝ) := by
    exact_mod_cast hsum_nat
  have hamgm : (∏ a : Fin n, (#(rowOnesFinset B a) : ℝ)) ≤
      ((matrixOnes B : ℝ) / (n : ℝ)) ^ n := by
    simpa [hsum] using prod_natCast_le_pow_mean hn (fun a ↦ #(rowOnesFinset B a))
  have hamgm_pow : (∏ a : Fin n, (#(rowOnesFinset B a) : ℝ)) ^ t ≤
      ((matrixOnes B : ℝ) / (n : ℝ)) ^ (t * n) := by
    calc (∏ a : Fin n, (#(rowOnesFinset B a) : ℝ)) ^ t
      _ ≤ (((matrixOnes B : ℝ) / (n : ℝ)) ^ n) ^ t :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun a _ ↦ Nat.cast_nonneg _) hamgm t
      _ = ((matrixOnes B : ℝ) / (n : ℝ)) ^ (t * n) := by
        rw [← pow_mul, Nat.mul_comm]
  exact hnat.trans (mul_le_mul_of_nonneg_left hamgm_pow (by positivity))

end Papers.arxiv_2602_17401
