module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Counting
   anticommuting Pauli pairs in linear time", arXiv:2605.11016,
   https://arxiv.org/abs/2605.11016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Phase-Free Multi-Qubit Pauli Strings, Conflict Sets, and Sparse Representation

This module formalizes Sections 2 and 3 of Hyunho Cha and Jungwoo Lee,
*Counting anticommuting Pauli pairs in linear time* (`arXiv:2605.11016`), building on the
single-qubit Pauli matrices `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and
`Cslib.Quantum.pauliZ` and the step-accounting monad `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `PauliLetter`, `NonIdPauli`, `PauliLetter.toMatrix`: the four one-qubit Pauli letters
  `I, X, Y, Z` and their `2 × 2` complex unitary matrices.
* `tensorMatrix`, `PauliString`, `PauliString.toMatrix`: iterated tensor products of single-qubit
  matrices and phase-free `n`-qubit Pauli strings.
* `PauliString.support`, `PauliString.weight`, `PauliString.IsKLocal`, `conflictSet`:
  support, Pauli weight, `k`-locality, and pairwise conflict sets.
* `PauliLetter.toSymplectic`, `symplecticInner`: the binary symplectic representation in
  `ZMod 2 × ZMod 2` (Section 2.4).
* `Anticommutes`, `anticommCount`, `AllCommute`: anticommutation count `A(P⁽¹⁾, ..., P⁽ᵐ⁾)` and
  commutation certification predicate (Section 3).
* `SparsePauliString`, `sparseConflictCountM`: strictly sorted sparse representation of Pauli
  strings and a linear-time two-pointer merge computing `|conf(P, Q)|`.

## Main results

* `tensorMatrix_mul`, `tensorMatrix_succ_reindex`: multiplicativity of iterated tensor products
  `(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)` and equivalence with iterated Kronecker products.
* `PauliString.toMatrix_mul_comm` (`lem:conflict-sign`): `P Q = (-1)^{|conf(P, Q)|} Q P`.
* `PauliString.commute_toMatrix_iff`, `PauliString.anticommute_toMatrix_iff`: commutation iff
  `|conf(P, Q)|` is even and anticommutation iff `|conf(P, Q)|` is odd.
* `anticommute_iff_symplecticInner_eq_one`: equivalence with the binary symplectic pairing.
* `anticommCount_eq_card_sym2`, `anticommCount_eq_zero_iff_allCommute`: unordered-pair
  characterization and certification equivalence.
* `sparseConflictCountM_ret_eq`, `sparseConflictCountM_time_le`: correctness and `O(w_P + w_Q)`
  time bound for the sparse conflict-parity test.
-/

public section

namespace Papers.arxiv_2605_11016

open Cslib.Algorithms.Lean Cslib.Quantum Finset Matrix
open scoped BigOperators Kronecker

/-! ### 1. One-qubit Pauli letters and matrices -/

/-- The four one-qubit Pauli letters `I`, `X`, `Y`, `Z`. -/
inductive PauliLetter : Type
  | /-- Identity gate `I`. -/ I
  | /-- Pauli bit-flip gate `X`. -/ X
  | /-- Pauli combined gate `Y`. -/ Y
  | /-- Pauli phase-flip gate `Z`. -/ Z
  deriving DecidableEq, Repr

/-- The three non-identity one-qubit Pauli letters `X`, `Y`, `Z`. -/
inductive NonIdPauli : Type
  | /-- Pauli bit-flip gate `X`. -/ X
  | /-- Pauli combined gate `Y`. -/ Y
  | /-- Pauli phase-flip gate `Z`. -/ Z
  deriving DecidableEq, Repr

namespace NonIdPauli

/-- Embedding of a non-identity Pauli letter into `PauliLetter`. -/
@[expose] def toPauliLetter : NonIdPauli → PauliLetter
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Bijection between `NonIdPauli` and `Fin 3`. -/
def equivFin3 : NonIdPauli ≃ Fin 3 where
  toFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  invFun
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .Z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype NonIdPauli :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

@[simp]
theorem toPauliLetter_ne_I (a : NonIdPauli) : a.toPauliLetter ≠ .I := by
  cases a <;> decide

theorem toPauliLetter_injective : Function.Injective toPauliLetter := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Extract a `NonIdPauli` from a `PauliLetter` proved unequal to `.I`. -/
@[expose] def ofNeI : (l : PauliLetter) → l ≠ .I → NonIdPauli
  | .I, h => absurd rfl h
  | .X, _ => .X
  | .Y, _ => .Y
  | .Z, _ => .Z

@[simp]
theorem toPauliLetter_ofNeI (l : PauliLetter) (hl : l ≠ .I) :
    (ofNeI l hl).toPauliLetter = l := by
  cases l with
  | I => exact absurd rfl hl
  | X => rfl
  | Y => rfl
  | Z => rfl

@[simp]
theorem ofNeI_toPauliLetter (a : NonIdPauli) :
    ofNeI a.toPauliLetter a.toPauliLetter_ne_I = a := by
  cases a <;> rfl

@[simp]
theorem card_nonIdPauli : Fintype.card NonIdPauli = 3 := by
  rw [Fintype.ofEquiv_card equivFin3.symm, Fintype.card_fin]

/-- The two non-identity Pauli letters distinct from a given `l : PauliLetter` (or all three
when `l = .I`), as a finite set. -/
def conflictingLetters (l : PauliLetter) : Finset NonIdPauli :=
  Finset.univ.filter fun a ↦ a.toPauliLetter ≠ l

@[simp]
theorem mem_conflictingLetters {l : PauliLetter} {a : NonIdPauli} :
    a ∈ conflictingLetters l ↔ a.toPauliLetter ≠ l := by
  simp [conflictingLetters]

/-- Every non-identity Pauli letter has exactly `2` conflicting non-identity Pauli letters. -/
theorem card_conflictingLetters {l : PauliLetter} (hl : l ≠ .I) :
    (conflictingLetters l).card = 2 := by
  cases l with
  | I => exact absurd rfl hl
  | X => decide
  | Y => decide
  | Z => decide

end NonIdPauli

namespace PauliLetter

/-- Bijection between `PauliLetter` and `Fin 4`. -/
def equivFin4 : PauliLetter ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype PauliLetter :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

@[simp]
theorem card_pauliLetter : Fintype.card PauliLetter = 4 := by
  rw [Fintype.ofEquiv_card equivFin4.symm, Fintype.card_fin]

/-- The `2 × 2` complex matrix of a single-qubit Pauli letter, reusing
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`. -/
noncomputable def toMatrix : PauliLetter → Matrix Bool Bool ℂ
  | .I => 1
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

@[simp] theorem toMatrix_I : PauliLetter.I.toMatrix = 1 := by rfl
@[simp] theorem toMatrix_X : PauliLetter.X.toMatrix = pauliX := by rfl
@[simp] theorem toMatrix_Y : PauliLetter.Y.toMatrix = pauliY := by rfl
@[simp] theorem toMatrix_Z : PauliLetter.Z.toMatrix = pauliZ := by rfl

/-- Every one-qubit Pauli matrix squares to the identity: `I² = X² = Y² = Z² = I`. -/
@[simp]
theorem toMatrix_mul_self (l : PauliLetter) : l.toMatrix * l.toMatrix = 1 := by
  cases l with
  | I => simp
  | X => exact pauliX_mul_self
  | Y => exact pauliY_mul_self
  | Z => exact pauliZ_mul_self

/-- Every one-qubit Pauli matrix is Hermitian. -/
theorem toMatrix_isHermitian (l : PauliLetter) : l.toMatrix.IsHermitian := by
  cases l with
  | I => exact Matrix.isHermitian_one
  | X => exact pauliX_isHermitian
  | Y => exact pauliY_isHermitian
  | Z => exact pauliZ_isHermitian

/-- Every one-qubit Pauli matrix is unitary. -/
theorem toMatrix_mem_unitaryGroup (l : PauliLetter) :
    l.toMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  cases l with
  | I => exact OneMemClass.one_mem _
  | X => exact pauliX_mem_unitaryGroup
  | Y => exact pauliY_mem_unitaryGroup
  | Z => exact pauliZ_mem_unitaryGroup

/-- Distinct non-identity Pauli matrices anticommute: `X Y = - Y X`. -/
theorem pauliX_mul_pauliY_eq_neg :
    PauliLetter.X.toMatrix * PauliLetter.Y.toMatrix =
      -(PauliLetter.Y.toMatrix * PauliLetter.X.toMatrix) :=
  pauliX_mul_pauliY

/-- Distinct non-identity Pauli matrices anticommute: `Y Z = - Z Y`. -/
theorem pauliY_mul_pauliZ_eq_neg :
    PauliLetter.Y.toMatrix * PauliLetter.Z.toMatrix =
      -(PauliLetter.Z.toMatrix * PauliLetter.Y.toMatrix) := by
  simp only [toMatrix_Y, toMatrix_Z]
  have h := congrArg Neg.neg pauliZ_mul_pauliY
  simpa using h.symm

/-- Distinct non-identity Pauli matrices anticommute: `Z X = - X Z`. -/
theorem pauliZ_mul_pauliX_eq_neg :
    PauliLetter.Z.toMatrix * PauliLetter.X.toMatrix =
      -(PauliLetter.X.toMatrix * PauliLetter.Z.toMatrix) :=
  pauliZ_mul_pauliX

/-- Single-qubit commutation / anticommutation relation:
`a b = (-1)^{1[a ≠ I, b ≠ I, a ≠ b]} b a`. -/
theorem toMatrix_mul_comm (a b : PauliLetter) :
    a.toMatrix * b.toMatrix =
      (if a ≠ .I ∧ b ≠ .I ∧ a ≠ b then (-1 : ℂ) else 1) • (b.toMatrix * a.toMatrix) := by
  cases a <;> cases b
  all_goals
    simp only [toMatrix_I, toMatrix_X, toMatrix_Y, toMatrix_Z, ne_eq, not_true_eq_false,
      and_false, not_false_eq_true, and_true, ↓reduceIte, one_smul, neg_smul,
      one_mul, mul_one, reduceCtorEq]
  · exact pauliX_mul_pauliY
  · rw [pauliZ_mul_pauliX, neg_neg]
  · rw [pauliX_mul_pauliY, neg_neg]
  · rw [pauliZ_mul_pauliY, neg_neg]
  · exact pauliZ_mul_pauliX
  · exact pauliZ_mul_pauliY

/-- Binary symplectic bijection `I ↔ (0, 0)`, `X ↔ (1, 0)`, `Z ↔ (0, 1)`, `Y ↔ (1, 1)`
in `ZMod 2 × ZMod 2` (Section 2.4). -/
def toSymplectic : PauliLetter ≃ ZMod 2 × ZMod 2 where
  toFun
    | .I => (0, 0)
    | .X => (1, 0)
    | .Z => (0, 1)
    | .Y => (1, 1)
  invFun
    | (⟨0, _⟩, ⟨0, _⟩) => .I
    | (⟨1, _⟩, ⟨0, _⟩) => .X
    | (⟨0, _⟩, ⟨1, _⟩) => .Z
    | (⟨1, _⟩, ⟨1, _⟩) => .Y
  left_inv l := by cases l <;> rfl
  right_inv p := by
    rcases p with ⟨x, z⟩
    fin_cases x <;> fin_cases z <;> rfl

@[simp]
theorem toSymplectic_I : PauliLetter.I.toSymplectic = (0, 0) := by rfl

@[simp]
theorem toSymplectic_X : PauliLetter.X.toSymplectic = (1, 0) := by rfl

@[simp]
theorem toSymplectic_Z : PauliLetter.Z.toSymplectic = (0, 1) := by rfl

@[simp]
theorem toSymplectic_Y : PauliLetter.Y.toSymplectic = (1, 1) := by rfl

/-- Single-qubit symplectic pairing equals `1` in `ZMod 2` iff the two letters conflict. -/
theorem symplectic_pair_eq_conflict (a b : PauliLetter) :
    (a.toSymplectic.1 * b.toSymplectic.2 + a.toSymplectic.2 * b.toSymplectic.1 : ZMod 2) =
      if a ≠ .I ∧ b ≠ .I ∧ a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> decide

end PauliLetter

/-! ### 2. Tensor products of single-qubit matrices -/

section TensorMatrix

/-- Iterated tensor product of single-qubit `2 × 2` complex matrices indexed by a finite type `ι`,
acting on the `2 ^ |ι|`-dimensional computational basis `ι → Bool`. -/
noncomputable def tensorMatrix {ι : Type*} [Fintype ι] (M : ι → Matrix Bool Bool ℂ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.of fun u v ↦ ∏ j : ι, M j (u j) (v j)

@[simp]
theorem tensorMatrix_apply {ι : Type*} [Fintype ι] (M : ι → Matrix Bool Bool ℂ)
    (u v : ι → Bool) :
    tensorMatrix M u v = ∏ j : ι, M j (u j) (v j) := by
  rfl

/-- Tensor product of identity matrices is the identity matrix. -/
@[simp]
theorem tensorMatrix_one {ι : Type*} [Fintype ι] :
    tensorMatrix (fun _ : ι ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext u v
  simp only [tensorMatrix_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    have hex : ∃ j : ι, u j ≠ v j := by
      by_contra h
      push Not at h
      exact huv (funext h)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Multi-factor tensor product multiplication law `(⨂ A_j)(⨂ B_j) = ⨂ (A_j B_j)`
(Section 2.1). -/
theorem tensorMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun j ↦ A j * B j) := by
  ext u w
  simp only [Matrix.mul_apply, tensorMatrix_apply]
  trans ∑ v : ι → Bool, ∏ j : ι, A j (u j) (v j) * B j (v j) (w j)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum (fun j b ↦ A j (u j) b * B j b (w j))).symm

/-- Scalar factors pull out of `tensorMatrix` as their product. -/
theorem tensorMatrix_smul {ι : Type*} [Fintype ι] (c : ι → ℂ) (A : ι → Matrix Bool Bool ℂ) :
    tensorMatrix (fun j ↦ c j • A j) = (∏ j : ι, c j) • tensorMatrix A := by
  ext u v
  simp [tensorMatrix_apply, Finset.prod_mul_distrib]

/-- Conjugate transpose distributes over `tensorMatrix`. -/
@[simp]
theorem tensorMatrix_conjTranspose {ι : Type*} [Fintype ι] (A : ι → Matrix Bool Bool ℂ) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun j ↦ (A j)ᴴ) := by
  ext u v
  simp [Matrix.conjTranspose_apply, tensorMatrix_apply]

/-- Tensor product of unitary single-qubit gates is unitary. -/
theorem tensorMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix Bool Bool ℂ} (hA : ∀ j, A j ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorMatrix A ∈ Matrix.unitaryGroup (ι → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
    tensorMatrix_mul]
  have hmul : (fun j ↦ (A j)ᴴ * A j) = fun _ ↦ (1 : Matrix Bool Bool ℂ) := by
    funext j
    exact (Matrix.mem_unitaryGroup_iff'.mp (hA j))
  rw [hmul, tensorMatrix_one]

/-- Reindexing `tensorMatrix` on `Fin (n + 1)` recovers the binary Kronecker product
`A 0 ⊗ₖ tensorMatrix (A ∘ Fin.succ)` with Mathlib's `Matrix.kronecker`. -/
theorem tensorMatrix_succ_reindex {n : ℕ} (A : Fin (n + 1) → Matrix Bool Bool ℂ) :
    (tensorMatrix A).reindex (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm =
      A 0 ⊗ₖ tensorMatrix (fun j : Fin n ↦ A j.succ) := by
  ext ⟨b, u⟩ ⟨c, v⟩
  simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, tensorMatrix_apply, Fin.prod_univ_succ]

end TensorMatrix

/-! ### 3. Phase-free `n`-qubit Pauli strings and Lemma 1 (`lem:conflict-sign`) -/

/-- A phase-free `n`-qubit Pauli string `P = (P₁, ..., Pₙ) ∈ {I, X, Y, Z}ⁿ`. -/
abbrev PauliString (n : ℕ) := Fin n → PauliLetter

namespace PauliString

/-- The `2ⁿ × 2ⁿ` complex matrix `P₁ ⊗ P₂ ⊗ ... ⊗ Pₙ` of a phase-free `n`-qubit Pauli string. -/
noncomputable def toMatrix {n : ℕ} (P : PauliString n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorMatrix (fun j ↦ (P j).toMatrix)

/-- Every phase-free Pauli string matrix is Hermitian. -/
theorem toMatrix_isHermitian {n : ℕ} (P : PauliString n) : P.toMatrix.IsHermitian := by
  change (tensorMatrix fun j ↦ (P j).toMatrix)ᴴ = _
  rw [tensorMatrix_conjTranspose]
  congr 1
  funext j
  exact (P j).toMatrix_isHermitian

/-- Every phase-free Pauli string matrix squares to the identity. -/
@[simp]
theorem toMatrix_mul_self {n : ℕ} (P : PauliString n) : P.toMatrix * P.toMatrix = 1 := by
  rw [toMatrix, tensorMatrix_mul]
  have h : (fun j : Fin n ↦ (P j).toMatrix * (P j).toMatrix) = fun _ ↦ 1 := by
    funext j
    exact (P j).toMatrix_mul_self
  rw [h, tensorMatrix_one]

/-- Every phase-free Pauli string matrix is a quantum gate (unitary). -/
theorem toMatrix_mem_unitaryGroup {n : ℕ} (P : PauliString n) :
    P.toMatrix ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  tensorMatrix_mem_unitaryGroup fun j ↦ (P j).toMatrix_mem_unitaryGroup

/-- The support `supp(P) = {j : P_j ≠ I}` of an `n`-qubit Pauli string. -/
def support {n : ℕ} (P : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ P j ≠ .I

@[simp]
theorem mem_support {n : ℕ} {P : PauliString n} {j : Fin n} :
    j ∈ P.support ↔ P j ≠ .I := by
  simp [support]

/-- The Pauli weight `wt(P) = |supp(P)|`. -/
def weight {n : ℕ} (P : PauliString n) : ℕ :=
  P.support.card

/-- Semantic equation for Pauli weight. -/
theorem weight_eq_card_support {n : ℕ} (P : PauliString n) :
    P.weight = P.support.card := by
  rfl

/-- A Pauli string `P` is `k`-local if `wt(P) ≤ k`. -/
def IsKLocal {n : ℕ} (k : ℕ) (P : PauliString n) : Prop :=
  P.weight ≤ k

/-- Characterization of `k`-locality. -/
theorem isKLocal_iff {n : ℕ} {k : ℕ} {P : PauliString n} :
    P.IsKLocal k ↔ P.weight ≤ k :=
  Iff.rfl

/-- The conflict set `conf(P, Q) = {j : P_j ≠ I, Q_j ≠ I, P_j ≠ Q_j}`. -/
def conflictSet {n : ℕ} (P Q : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ P j ≠ .I ∧ Q j ≠ .I ∧ P j ≠ Q j

@[simp]
theorem mem_conflictSet {n : ℕ} {P Q : PauliString n} {j : Fin n} :
    j ∈ conflictSet P Q ↔ P j ≠ .I ∧ Q j ≠ .I ∧ P j ≠ Q j := by
  simp [conflictSet]

/-- The conflict set is symmetric in `P` and `Q`. -/
theorem conflictSet_comm {n : ℕ} (P Q : PauliString n) :
    conflictSet P Q = conflictSet Q P := by
  ext j
  simp only [mem_conflictSet]
  tauto

/-- A Pauli string has no conflicts with itself. -/
@[simp]
theorem conflictSet_self {n : ℕ} (P : PauliString n) : conflictSet P P = ∅ := by
  ext j
  simp

/-- The conflict set is contained in the support of the first string. -/
theorem conflictSet_subset_support_left {n : ℕ} (P Q : PauliString n) :
    conflictSet P Q ⊆ P.support := by
  intro j hj
  rw [mem_conflictSet] at hj
  exact mem_support.mpr hj.1

/-- The conflict set is contained in the support of the second string. -/
theorem conflictSet_subset_support_right {n : ℕ} (P Q : PauliString n) :
    conflictSet P Q ⊆ Q.support := by
  rw [conflictSet_comm]
  exact conflictSet_subset_support_left Q P

/-- **Lemma 1 (`lem:conflict-sign`)**: For any two phase-free `n`-qubit Pauli strings `P, Q`,
`P Q = (-1)^{|conf(P, Q)|} Q P`. -/
theorem toMatrix_mul_comm {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix =
      ((-1 : ℂ) ^ (conflictSet P Q).card) • (Q.toMatrix * P.toMatrix) := by
  rw [toMatrix, toMatrix, tensorMatrix_mul, tensorMatrix_mul]
  have hfac :
      (fun j : Fin n ↦ (P j).toMatrix * (Q j).toMatrix) =
        fun j : Fin n ↦
          (if j ∈ conflictSet P Q then (-1 : ℂ) else 1) • ((Q j).toMatrix * (P j).toMatrix) := by
    funext j
    simpa [mem_conflictSet] using (P j).toMatrix_mul_comm (Q j)
  rw [hfac, tensorMatrix_smul]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext j
  simp

private theorem toMatrix_mul_ne_zero {n : ℕ} (P Q : PauliString n) :
    Q.toMatrix * P.toMatrix ≠ 0 := by
  intro h
  have h1 : (Q.toMatrix * P.toMatrix) * (P.toMatrix * Q.toMatrix) = 1 := by
    calc (Q.toMatrix * P.toMatrix) * (P.toMatrix * Q.toMatrix)
        = Q.toMatrix * (P.toMatrix * P.toMatrix) * Q.toMatrix := by
          simp only [Matrix.mul_assoc]
      _ = Q.toMatrix * 1 * Q.toMatrix := by rw [toMatrix_mul_self]
      _ = 1 := by rw [Matrix.mul_one, toMatrix_mul_self]
  rw [h, Matrix.zero_mul] at h1
  have hentry := congrArg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦
    M (fun _ ↦ false) (fun _ ↦ false)) h1
  simp at hentry

/-- **Lemma 1 (commutation characterization)**: `P` and `Q` commute iff `|conf(P, Q)|` is even. -/
theorem commute_toMatrix_iff {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix ↔ Even (conflictSet P Q).card := by
  rw [toMatrix_mul_comm P Q]
  constructor
  · intro h
    have hdiff : (((-1 : ℂ) ^ (conflictSet P Q).card) - 1) • (Q.toMatrix * P.toMatrix) = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    have hscal : ((-1 : ℂ) ^ (conflictSet P Q).card) - 1 = 0 :=
      (smul_eq_zero.mp hdiff).resolve_right (toMatrix_mul_ne_zero P Q)
    have hpow : (-1 : ℂ) ^ (conflictSet P Q).card = 1 := sub_eq_zero.mp hscal
    rcases Nat.even_or_odd (conflictSet P Q).card with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hpow
      norm_num at hpow
  · intro hev
    rw [hev.neg_one_pow, one_smul]

/-- **Lemma 1 (anticommutation characterization)**: `P` and `Q` anticommute iff `|conf(P, Q)|`
is odd. -/
theorem anticommute_toMatrix_iff {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) ↔ Odd (conflictSet P Q).card := by
  rw [toMatrix_mul_comm P Q]
  constructor
  · intro h
    have hsum : (((-1 : ℂ) ^ (conflictSet P Q).card) + 1) • (Q.toMatrix * P.toMatrix) = 0 := by
      rw [add_smul, one_smul, h, neg_add_cancel]
    have hscal : ((-1 : ℂ) ^ (conflictSet P Q).card) + 1 = 0 :=
      (smul_eq_zero.mp hsum).resolve_right (toMatrix_mul_ne_zero P Q)
    have hpow : (-1 : ℂ) ^ (conflictSet P Q).card = -1 := eq_neg_of_add_eq_zero_left hscal
    rcases Nat.even_or_odd (conflictSet P Q).card with hev | hodd
    · rw [hev.neg_one_pow] at hpow
      norm_num at hpow
    · exact hodd
  · intro hodd
    rw [hodd.neg_one_pow, neg_one_smul]

/-- Two Pauli strings either commute or anticommute. -/
theorem commute_or_anticommute {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix ∨
      P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
  rw [commute_toMatrix_iff, anticommute_toMatrix_iff]
  exact Nat.even_or_odd (conflictSet P Q).card

/-- Two Pauli strings cannot simultaneously commute and anticommute. -/
theorem not_commute_and_anticommute {n : ℕ} (P Q : PauliString n) :
    ¬ (P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix ∧
        P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix)) := by
  rw [commute_toMatrix_iff, anticommute_toMatrix_iff]
  intro ⟨hev, hodd⟩
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-! ### 4. Binary symplectic representation (Section 2.4) -/

/-- The `X`-part binary vector `x ∈ (ZMod 2)ⁿ` of a Pauli string. -/
def xVec {n : ℕ} (P : PauliString n) : Fin n → ZMod 2 :=
  fun j ↦ (P j).toSymplectic.1

/-- The `Z`-part binary vector `z ∈ (ZMod 2)ⁿ` of a Pauli string. -/
def zVec {n : ℕ} (P : PauliString n) : Fin n → ZMod 2 :=
  fun j ↦ (P j).toSymplectic.2

/-- The binary symplectic form `x · z' + z · x' ∈ ZMod 2` of two `n`-qubit Pauli strings. -/
def symplecticInner {n : ℕ} (P Q : PauliString n) : ZMod 2 :=
  ∑ j : Fin n, (P.xVec j * Q.zVec j + P.zVec j * Q.xVec j)

/-- The binary symplectic inner product equals the conflict count modulo `2`. -/
theorem symplecticInner_eq_card_conflictSet {n : ℕ} (P Q : PauliString n) :
    symplecticInner P Q = ((conflictSet P Q).card : ZMod 2) := by
  rw [symplecticInner]
  have hterm :
      (fun j : Fin n ↦ P.xVec j * Q.zVec j + P.zVec j * Q.xVec j) =
        fun j : Fin n ↦ if j ∈ conflictSet P Q then (1 : ZMod 2) else 0 := by
    funext j
    simpa [xVec, zVec, mem_conflictSet] using (P j).symplectic_pair_eq_conflict (Q j)
  rw [hterm, Finset.sum_boole]
  simp [conflictSet]

/-- Two Pauli strings anticommute iff their binary symplectic inner product equals `1` in
`ZMod 2` (Section 2.4). -/
theorem anticommute_iff_symplecticInner_eq_one {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) ↔ symplecticInner P Q = 1 := by
  rw [anticommute_toMatrix_iff, symplecticInner_eq_card_conflictSet]
  rw [ZMod.natCast_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [ZMod.val_one]
    omega
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [ZMod.val_one] at hk
    omega

/-- Two Pauli strings commute iff their binary symplectic inner product equals `0` in `ZMod 2`. -/
theorem commute_iff_symplecticInner_eq_zero {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix ↔ symplecticInner P Q = 0 := by
  rw [commute_toMatrix_iff, symplecticInner_eq_card_conflictSet, ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd

/-! ### 5. Problem formulation: anticommutation count and certification (Section 3) -/

/-- Two Pauli strings anticommute as `2ⁿ × 2ⁿ` matrices (`P Q = - Q P`). -/
def Anticommutes {n : ℕ} (P Q : PauliString n) : Prop :=
  P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix)

/-- Characterization of `Anticommutes` as matrix anticommutation. -/
theorem anticommutes_iff {n : ℕ} (P Q : PauliString n) :
    Anticommutes P Q ↔ P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) :=
  Iff.rfl

theorem anticommutes_iff_odd_conflict {n : ℕ} (P Q : PauliString n) :
    Anticommutes P Q ↔ Odd (conflictSet P Q).card :=
  anticommute_toMatrix_iff P Q

instance instDecidableAnticommutes {n : ℕ} (P Q : PauliString n) :
    Decidable (Anticommutes P Q) :=
  decidable_of_iff (Odd (conflictSet P Q).card) (anticommutes_iff_odd_conflict P Q).symm

theorem anticommutes_comm {n : ℕ} {P Q : PauliString n} :
    Anticommutes P Q ↔ Anticommutes Q P := by
  simp only [anticommutes_iff_odd_conflict, conflictSet_comm]

theorem not_anticommutes_self {n : ℕ} (P : PauliString n) : ¬ Anticommutes P P := by
  rw [anticommutes_iff_odd_conflict, conflictSet_self, Finset.card_empty]
  decide

/-- The anticommutation count `A(P⁽¹⁾, ..., P⁽ᵐ⁾)` of a sequence of `m` Pauli strings: the number
of pairs `i < j` with `|conf(P⁽ⁱ⁾, P⁽ʲ⁾)| ≡ 1 (mod 2)`. -/
def anticommCount {n m : ℕ} (P : Fin m → PauliString n) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter
    fun p ↦ p.1 < p.2 ∧ Odd (conflictSet (P p.1) (P p.2)).card).card

/-- Empty sequence has anticommutation count `0`. -/
@[simp]
theorem anticommCount_zero {n : ℕ} (P : Fin 0 → PauliString n) :
    anticommCount P = 0 := by
  simp [anticommCount]

/-- `anticommCount P` equals the count of ordered pairs `i < j` whose matrices anticommute. -/
theorem anticommCount_eq_card_anticommutes {n m : ℕ} (P : Fin m → PauliString n) :
    anticommCount P =
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        fun p ↦ p.1 < p.2 ∧ Anticommutes (P p.1) (P p.2)).card := by
  rw [anticommCount]
  apply congrArg Finset.card
  ext p
  simp [anticommutes_iff_odd_conflict]

/-- Predicate on unordered pairs `Sym2 (Fin m)` stating that the two distinct indices carry
anticommuting Pauli strings. -/
def sym2Anticommutes {n m : ℕ} (P : Fin m → PauliString n) (e : Sym2 (Fin m)) : Prop :=
  ¬e.IsDiag ∧ Sym2.lift ⟨fun i j ↦ Anticommutes (P i) (P j), fun _ _ ↦ propext anticommutes_comm⟩ e

theorem sym2Anticommutes_iff {n m : ℕ} (P : Fin m → PauliString n) (e : Sym2 (Fin m)) :
    sym2Anticommutes P e ↔
      ¬e.IsDiag ∧
        Sym2.lift ⟨fun i j ↦ Anticommutes (P i) (P j), fun _ _ ↦ propext anticommutes_comm⟩ e :=
  Iff.rfl

/-- Computable boolean test for `sym2Anticommutes`. -/
def sym2AnticommutesBool {n m : ℕ} (P : Fin m → PauliString n) (e : Sym2 (Fin m)) : Bool :=
  Sym2.lift ⟨fun i j ↦ decide (i ≠ j ∧ Anticommutes (P i) (P j)), fun i j ↦ by
    rw [Bool.eq_iff_iff]
    simp [ne_comm, anticommutes_comm]⟩ e

/-- Characterization of `sym2Anticommutes` via `sym2AnticommutesBool`. -/
theorem sym2Anticommutes_iff_bool {n m : ℕ} (P : Fin m → PauliString n)
    (e : Sym2 (Fin m)) :
    sym2Anticommutes P e ↔ sym2AnticommutesBool P e = true := by
  induction e using Sym2.ind with
  | _ i j =>
    simp [sym2Anticommutes, sym2AnticommutesBool, Sym2.mk_isDiag_iff]

instance instDecidableSym2Anticommutes {n m : ℕ} (P : Fin m → PauliString n) (e : Sym2 (Fin m)) :
    Decidable (sym2Anticommutes P e) :=
  decidable_of_iff (sym2AnticommutesBool P e = true) (sym2Anticommutes_iff_bool P e).symm

/-- `anticommCount P` equals the number of unordered anticommuting pairs
`{{i, j} : i ≠ j, P⁽ⁱ⁾ P⁽ʲ⁾ = - P⁽ʲ⁾ P⁽ⁱ⁾}` (Section 3, eq. `A(P⁽¹⁾, ..., P⁽ᵐ⁾)`). -/
theorem anticommCount_eq_card_sym2 {n m : ℕ} (P : Fin m → PauliString n) :
    anticommCount P =
      ((Finset.univ : Finset (Sym2 (Fin m))).filter (sym2Anticommutes P)).card := by
  rw [anticommCount_eq_card_anticommutes]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [sym2Anticommutes_iff]
    exact ⟨by simp [Sym2.mk_isDiag_iff, ne_of_lt hp.1], hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt : p₁.1 < p₁.2 := hp₁.1
      rw [h1, h2] at hlt
      exact lt_asymm hlt hp₂.1
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sym2Anticommutes_iff] at he
    induction e using Sym2.ind with
    | _ i j =>
      have hne : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he.1
      have hanti : Anticommutes (P i) (P j) := by simpa using he.2
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact ⟨(i, j), by simp [hij, hanti], rfl⟩
      · exact ⟨(j, i), by simp [hji, anticommutes_comm.mp hanti], Sym2.eq_swap⟩

/-- All `m` Pauli strings in a sequence commute pairwise. -/
def AllCommute {n m : ℕ} (P : Fin m → PauliString n) : Prop :=
  ∀ i j : Fin m, (P i).toMatrix * (P j).toMatrix = (P j).toMatrix * (P i).toMatrix

/-- Characterization of `AllCommute` as pairwise matrix commutation. -/
theorem allCommute_iff {n m : ℕ} (P : Fin m → PauliString n) :
    AllCommute P ↔
      ∀ i j : Fin m, (P i).toMatrix * (P j).toMatrix = (P j).toMatrix * (P i).toMatrix :=
  Iff.rfl

/-- Certification equivalence: `A(P⁽¹⁾, ..., P⁽ᵐ⁾) = 0` iff all input strings commute pairwise. -/
theorem anticommCount_eq_zero_iff_allCommute {n m : ℕ} (P : Fin m → PauliString n) :
    anticommCount P = 0 ↔ AllCommute P := by
  rw [anticommCount_eq_card_anticommutes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hna : ¬ Anticommutes (P i) (P j) := fun ha ↦ h (Finset.mem_univ (i, j)) ⟨hij, ha⟩
      exact (commute_or_anticommute (P i) (P j)).resolve_right hna
    · rfl
    · have hna : ¬ Anticommutes (P j) (P i) := fun ha ↦ h (Finset.mem_univ (j, i)) ⟨hji, ha⟩
      exact ((commute_or_anticommute (P j) (P i)).resolve_right hna).symm
  · intro h p _ hp
    have hcomm := h p.1 p.2
    exact not_commute_and_anticommute (P p.1) (P p.2) ⟨hcomm, hp.2⟩

end PauliString

/-! ### 6. Sparse Pauli strings and `O(k)` two-pointer conflict counting -/

/-- Sparse representation of a phase-free `n`-qubit Pauli string: a strictly index-sorted list of
pairs `(j, P_j)` for `j ∈ supp(P)` with `P_j ∈ {X, Y, Z}` (Section 2.2 & Section 6). -/
@[ext]
structure SparsePauliString (n : ℕ) where
  /-- Strictly ascending list of `(qubit index, non-identity letter)` pairs. -/
  entries : List (Fin n × NonIdPauli)
  /-- Qubit indices appear in strictly increasing order (hence without duplicates). -/
  sorted : entries.Pairwise fun a b ↦ a.1 < b.1
  deriving DecidableEq

namespace SparsePauliString

/-- Look up the Pauli letter at qubit `j` in a sparse entry list. -/
def lookupEntries {n : ℕ} : List (Fin n × NonIdPauli) → Fin n → PauliLetter
  | [], _ => .I
  | (i, a) :: rest, j => if i = j then a.toPauliLetter else lookupEntries rest j

@[simp]
theorem lookupEntries_nil {n : ℕ} (j : Fin n) :
    lookupEntries ([] : List (Fin n × NonIdPauli)) j = .I := by
  rfl

@[simp]
theorem lookupEntries_cons {n : ℕ} (i : Fin n) (a : NonIdPauli) (rest : List (Fin n × NonIdPauli))
    (j : Fin n) :
    lookupEntries ((i, a) :: rest) j = if i = j then a.toPauliLetter else lookupEntries rest j := by
  rfl

/-- Convert a `SparsePauliString n` to its full `PauliString n`. -/
def toPauliString {n : ℕ} (s : SparsePauliString n) : PauliString n :=
  lookupEntries s.entries

/-- Evaluation equation for `SparsePauliString.toPauliString`. -/
theorem toPauliString_apply {n : ℕ} (s : SparsePauliString n) (j : Fin n) :
    s.toPauliString j = lookupEntries s.entries j := by
  rfl

private theorem lookupEntries_eq_I_of_forall_ne {n : ℕ} {l : List (Fin n × NonIdPauli)}
    {j : Fin n} (h : ∀ p ∈ l, p.1 ≠ j) :
    lookupEntries l j = .I := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [lookupEntries]
    have hne : hd.1 ≠ j := h hd List.mem_cons_self
    rw [ite_eq_right hne]
    exact ih fun p hp ↦ h p (List.mem_cons_of_mem hd hp)

private theorem lookupEntries_eq_of_mem {n : ℕ} {l : List (Fin n × NonIdPauli)}
    (hl : l.Pairwise fun a b ↦ a.1 < b.1) {j : Fin n} {a : NonIdPauli} (hmem : (j, a) ∈ l) :
    lookupEntries l j = a.toPauliLetter := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [lookupEntries]
    · have hlt : hd.1 < j := hl.1 (j, a) htl
      simp only [lookupEntries, ite_eq_right (ne_of_lt hlt)]
      exact ih hl.2 htl

theorem mem_support_toPauliString_iff {n : ℕ} (s : SparsePauliString n) (j : Fin n) :
    j ∈ s.toPauliString.support ↔ ∃ a : NonIdPauli, (j, a) ∈ s.entries := by
  rw [PauliString.mem_support, toPauliString]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    have hI : lookupEntries s.entries j = .I :=
      lookupEntries_eq_I_of_forall_ne fun p hp hEq ↦ hall p.2 (by rwa [← hEq])
    exact hne hI
  · rintro ⟨a, ha⟩
    rw [lookupEntries_eq_of_mem s.sorted ha]
    exact a.toPauliLetter_ne_I

/-- The number of stored entries of a sparse Pauli string equals its Pauli weight `wt(P)`. -/
theorem entries_length_eq_weight {n : ℕ} (s : SparsePauliString n) :
    s.entries.length = s.toPauliString.weight := by
  rw [PauliString.weight]
  have hnodup : (s.entries.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (s.sorted.imp fun h ↦ ne_of_lt h)
  have hset : s.toPauliString.support = (s.entries.map Prod.fst).toFinset := by
    ext j
    rw [mem_support_toPauliString_iff, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨(j, a), ha, rfl⟩
    · rintro ⟨⟨i, a⟩, ha, rfl⟩; exact ⟨a, ha⟩
  rw [hset, List.toFinset_card_of_nodup hnodup, List.length_map]

private theorem pairwise_filterMap_entry {n : ℕ} (P : PauliString n) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.filterMap fun j ↦
        if h : P j ≠ .I then some (j, NonIdPauli.ofNeI (P j) h) else none).Pairwise
        fun a b ↦ a.1 < b.1
  | [], _ => List.Pairwise.nil
  | j :: rest, hl => by
    rw [List.pairwise_cons] at hl
    have ih := pairwise_filterMap_entry P rest hl.2
    simp only [List.filterMap_cons]
    by_cases hj : P j ≠ .I
    · rw [dite_eq_left hj, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro p hp
      rw [List.mem_filterMap] at hp
      rcases hp with ⟨k, hk, hfk⟩
      by_cases hkn : P k ≠ .I
      · rw [dite_eq_left hkn] at hfk
        cases hfk
        exact hl.1 k hk
      · rw [dite_eq_right hkn] at hfk
        cases hfk
    · rw [dite_eq_right hj]
      exact ih

/-- Convert any `PauliString n` to its canonical strictly sorted `SparsePauliString n`. -/
def ofPauliString {n : ℕ} (P : PauliString n) : SparsePauliString n where
  entries := (List.finRange n).filterMap fun j ↦
    if h : P j ≠ .I then some (j, NonIdPauli.ofNeI (P j) h) else none
  sorted := pairwise_filterMap_entry P (List.finRange n) (List.pairwise_lt_finRange n)

@[simp]
theorem toPauliString_ofPauliString {n : ℕ} (P : PauliString n) :
    (ofPauliString P).toPauliString = P := by
  funext j
  by_cases hj : P j = .I
  · rw [hj]
    apply lookupEntries_eq_I_of_forall_ne
    intro p hp hEq
    simp only [ofPauliString, List.mem_filterMap, List.mem_finRange, true_and] at hp
    rcases hp with ⟨i, hi⟩
    by_cases hne : P i ≠ .I
    · rw [dite_eq_left hne] at hi
      cases hi
      have hij : i = j := hEq
      exact hne (hij ▸ hj)
    · rw [dite_eq_right hne] at hi
      cases hi
  · have hmem : (j, NonIdPauli.ofNeI (P j) hj) ∈ (ofPauliString P).entries := by
      simp only [ofPauliString, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨j, by simp [hj]⟩
    rw [toPauliString, lookupEntries_eq_of_mem (ofPauliString P).sorted hmem,
      NonIdPauli.toPauliLetter_ofNeI]

/-- Two-pointer merge computing `|conf(P, Q)|` on two strictly sorted sparse lists, instrumented
in `TimeM ℕ` (charging `1` step per loop iteration). -/
def sparseConflictCountM {n : ℕ} :
    List (Fin n × NonIdPauli) → List (Fin n × NonIdPauli) → TimeM ℕ ℕ
  | [], _ => do
    TimeM.tick 1
    pure 0
  | _, [] => do
    TimeM.tick 1
    pure 0
  | (i, a) :: xs, (j, b) :: ys => do
    TimeM.tick 1
    if i < j then
      sparseConflictCountM xs ((j, b) :: ys)
    else if j < i then
      sparseConflictCountM ((i, a) :: xs) ys
    else do
      let rest ← sparseConflictCountM xs ys
      pure (if a ≠ b then rest + 1 else rest)

/-- Time complexity of `sparseConflictCountM`: at most `|xs| + |ys| + 1` steps. -/
theorem sparseConflictCountM_time_le {n : ℕ}
    (xs ys : List (Fin n × NonIdPauli)) :
    (sparseConflictCountM xs ys).time ≤ xs.length + ys.length + 1 := by
  match xs, ys with
  | [], _ => simp [sparseConflictCountM]
  | _ :: _, [] => simp [sparseConflictCountM]
  | (i, a) :: xs, (j, b) :: ys =>
    simp only [sparseConflictCountM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases h1 : i < j
    · simp only [h1, ↓reduceIte]
      have ih := sparseConflictCountM_time_le xs ((j, b) :: ys)
      simp only [List.length_cons] at ih
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j < i
      · simp only [h2, ↓reduceIte]
        have ih := sparseConflictCountM_time_le ((i, a) :: xs) ys
        simp only [List.length_cons] at ih
        omega
      · simp only [h2, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero]
        have ih := sparseConflictCountM_time_le xs ys
        omega
termination_by xs.length + ys.length

private def listConflictCard {n : ℕ} (xs ys : List (Fin n × NonIdPauli)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun k ↦
    lookupEntries xs k ≠ .I ∧ lookupEntries ys k ≠ .I ∧
      lookupEntries xs k ≠ lookupEntries ys k).card

private theorem lookupEntries_cons_lt {n : ℕ} {i k : Fin n} {a : NonIdPauli}
    {xs : List (Fin n × NonIdPauli)} (hxs : ((i, a) :: xs).Pairwise fun u v ↦ u.1 < v.1)
    (hk : k < i) :
    lookupEntries ((i, a) :: xs) k = .I := by
  rw [List.pairwise_cons] at hxs
  apply lookupEntries_eq_I_of_forall_ne
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hmem
  · exact ne_of_gt hk
  · exact ne_of_gt (lt_trans hk (hxs.1 p hmem))

private theorem listConflictCard_nil_left {n : ℕ} (ys : List (Fin n × NonIdPauli)) :
    listConflictCard [] ys = 0 := by
  simp [listConflictCard, lookupEntries]

private theorem listConflictCard_nil_right {n : ℕ} (xs : List (Fin n × NonIdPauli)) :
    listConflictCard xs [] = 0 := by
  simp [listConflictCard, lookupEntries]

private theorem sparseConflictCountM_ret_eq_aux {n : ℕ}
    (xs ys : List (Fin n × NonIdPauli))
    (hxs : xs.Pairwise fun u v ↦ u.1 < v.1)
    (hys : ys.Pairwise fun u v ↦ u.1 < v.1) :
    (sparseConflictCountM xs ys).ret = listConflictCard xs ys := by
  match xs, ys with
  | [], ys =>
    simp [sparseConflictCountM, listConflictCard_nil_left]
  | (i, a) :: xs, [] =>
    simp [sparseConflictCountM, listConflictCard_nil_right]
  | (i, a) :: xs, (j, b) :: ys =>
    have hxs' : xs.Pairwise fun u v ↦ u.1 < v.1 := (List.pairwise_cons.mp hxs).2
    have hys' : ys.Pairwise fun u v ↦ u.1 < v.1 := (List.pairwise_cons.mp hys).2
    have hxs_gt : ∀ p ∈ xs, i < p.1 := (List.pairwise_cons.mp hxs).1
    have hys_gt : ∀ p ∈ ys, j < p.1 := (List.pairwise_cons.mp hys).1
    simp only [sparseConflictCountM, TimeM.ret_bind]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      rw [sparseConflictCountM_ret_eq_aux xs ((j, b) :: ys) hxs' hys]
      unfold listConflictCard
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki
        have hyI : lookupEntries ((j, b) :: ys) k = .I := lookupEntries_cons_lt hys hij
        have hxI : lookupEntries xs k = .I :=
          lookupEntries_eq_I_of_forall_ne fun p hp ↦ ne_of_gt (hxs_gt p hp)
        simp [hyI, hxI]
      · simp [lookupEntries, Ne.symm hki]
    · simp only [hij, ↓reduceIte]
      by_cases hji : j < i
      · simp only [hji, ↓reduceIte]
        rw [sparseConflictCountM_ret_eq_aux ((i, a) :: xs) ys hxs hys']
        unfold listConflictCard
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hkj : k = j
        · subst hkj
          have hxI : lookupEntries ((i, a) :: xs) k = .I := lookupEntries_cons_lt hxs hji
          have hyI : lookupEntries ys k = .I :=
            lookupEntries_eq_I_of_forall_ne fun p hp ↦ ne_of_gt (hys_gt p hp)
          simp [hxI, hyI]
        · simp [lookupEntries, Ne.symm hkj]
      · simp only [hji, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq
        rw [sparseConflictCountM_ret_eq_aux xs ys hxs' hys']
        unfold listConflictCard
        set S₁ := (Finset.univ : Finset (Fin n)).filter fun k ↦
          lookupEntries ((i, a) :: xs) k ≠ .I ∧ lookupEntries ((i, b) :: ys) k ≠ .I ∧
            lookupEntries ((i, a) :: xs) k ≠ lookupEntries ((i, b) :: ys) k
        set S₀ := (Finset.univ : Finset (Fin n)).filter fun k ↦
          lookupEntries xs k ≠ .I ∧ lookupEntries ys k ≠ .I ∧
            lookupEntries xs k ≠ lookupEntries ys k
        have hi_not_S₀ : i ∉ S₀ := by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          have hxI : lookupEntries xs i = .I :=
            lookupEntries_eq_I_of_forall_ne fun p hp ↦ ne_of_gt (hxs_gt p hp)
          simp [hxI]
        have hdiff_ne : ∀ k, k ≠ i → (k ∈ S₁ ↔ k ∈ S₀) := fun k hki ↦ by
          have hik : i ≠ k := Ne.symm hki
          dsimp only [S₁, S₀]
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, lookupEntries, ite_eq_right hik]
        by_cases hab : a ≠ b
        · rw [ite_eq_left hab]
          have hS₁ : S₁ = insert i S₀ := by
            ext k
            by_cases hki : k = i
            · subst hki
              dsimp only [S₁]
              rw [Finset.mem_filter, Finset.mem_insert]
              simp only [Finset.mem_univ, true_and, true_or, iff_true, lookupEntries, ↓reduceIte]
              exact ⟨a.toPauliLetter_ne_I, b.toPauliLetter_ne_I,
                NonIdPauli.toPauliLetter_injective.ne hab⟩
            · rw [Finset.mem_insert]
              simp only [hki, false_or]
              exact hdiff_ne k hki
          rw [hS₁, Finset.card_insert_of_notMem hi_not_S₀]
        · rw [ite_eq_right hab]
          push Not at hab
          subst hab
          have hS₁ : S₁ = S₀ := by
            ext k
            by_cases hki : k = i
            · subst hki
              have hnot₁ : k ∉ S₁ := by
                dsimp only [S₁]
                rw [Finset.mem_filter]
                simp only [Finset.mem_univ, true_and, lookupEntries, ↓reduceIte, not_and, not_not]
                intro _ _; trivial
              exact iff_of_false hnot₁ hi_not_S₀
            · exact hdiff_ne k hki
          rw [hS₁]
termination_by xs.length + ys.length

/-- Correctness of the two-pointer sparse conflict counter: it returns `|conf(P, Q)|`. -/
theorem sparseConflictCountM_ret_eq {n : ℕ} (s t : SparsePauliString n) :
    (sparseConflictCountM s.entries t.entries).ret =
      (PauliString.conflictSet s.toPauliString t.toPauliString).card := by
  rw [sparseConflictCountM_ret_eq_aux s.entries t.entries s.sorted t.sorted]
  rfl

/-- Sparse anticommutation check using Lemma 1 and the two-pointer merge in `TimeM ℕ`. -/
def sparseAnticommutesM {n : ℕ} (s t : SparsePauliString n) : TimeM ℕ Bool := do
  let c ← sparseConflictCountM s.entries t.entries
  pure (c % 2 == 1)

theorem sparseAnticommutesM_ret_eq {n : ℕ} (s t : SparsePauliString n) :
    (sparseAnticommutesM s t).ret =
      decide (PauliString.Anticommutes s.toPauliString t.toPauliString) := by
  simp only [sparseAnticommutesM, TimeM.ret_bind, TimeM.ret_pure, sparseConflictCountM_ret_eq]
  rw [Bool.eq_iff_iff]
  simp [PauliString.Anticommutes, PauliString.anticommute_toMatrix_iff, Nat.odd_iff]

theorem sparseAnticommutesM_time_le {n : ℕ} (s t : SparsePauliString n) :
    (sparseAnticommutesM s t).time ≤ s.toPauliString.weight + t.toPauliString.weight + 1 := by
  simp only [sparseAnticommutesM, TimeM.time_bind, TimeM.time_pure, add_zero]
  rw [← entries_length_eq_weight s, ← entries_length_eq_weight t]
  exact sparseConflictCountM_time_le s.entries t.entries

end SparsePauliString

end Papers.arxiv_2605_11016
