module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Euclidean Distance Matrices, Dimensions, and Three-Block Basis Indexing

Foundational definitions for Euclidean distance matrices `D`, entrywise Hadamard natural powers
`D^{(n)}`, polynomial-space dimension combinatorics, and the three-block homogeneous basis
indexing and ordering for the polynomial space `V`.

## Main declarations

* **Euclidean distance matrices and Hadamard natural powers**:
  `Papers.«arxiv-2607.09671».edm`, `Papers.«arxiv-2607.09671».hadamardNatPow`,
  `Papers.«arxiv-2607.09671».edmHadamardPow`,
  `Papers.«arxiv-2607.09671».euclidean_norm_sq_eq`,
  `Papers.«arxiv-2607.09671».euclidean_norm_sub_sq_eq`.
* **Dimensions and combinatorics**:
  `Papers.«arxiv-2607.09671».dimH`, `Papers.«arxiv-2607.09671».dimP`,
  `Papers.«arxiv-2607.09671».blockACard`, `Papers.«arxiv-2607.09671».rankBound`,
  `Papers.«arxiv-2607.09671».dimH_eq_multichoose`,
  `Papers.«arxiv-2607.09671».blockACard_add_dimH`,
  `Papers.«arxiv-2607.09671».blockACard_eq_sum_dimH`,
  `Papers.«arxiv-2607.09671».rankBound_eq_blockCards`.
* **Three-block index partition and ordering**:
  `Papers.«arxiv-2607.09671».HomogIdx`, `Papers.«arxiv-2607.09671».BlockAIdx`,
  `Papers.«arxiv-2607.09671».BlockBIdx`, `Papers.«arxiv-2607.09671».BlockCIdx`,
  `Papers.«arxiv-2607.09671».BasisIdx`, `Papers.«arxiv-2607.09671».basisDeg`,
  `Papers.«arxiv-2607.09671».basisIdxOrderKey`, `Papers.«arxiv-2607.09671».basisOrderEquiv`.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\label{sec:intro}`): `Papers.«arxiv-2607.09671».edm`,
    `Papers.«arxiv-2607.09671».hadamardNatPow`, `Papers.«arxiv-2607.09671».edmHadamardPow`,
    `Papers.«arxiv-2607.09671».rankBound`.
  - Section 2 (`\label{sec:prelim}`): `Papers.«arxiv-2607.09671».dimH`,
    `Papers.«arxiv-2607.09671».dimP`.
  - Section 3.1 (`\label{sec:basis}`, `\label{def:blocks}`):
    `Papers.«arxiv-2607.09671».BlockAIdx`, `Papers.«arxiv-2607.09671».BlockBIdx`,
    `Papers.«arxiv-2607.09671».BlockCIdx`, `Papers.«arxiv-2607.09671».BasisIdx`,
    `Papers.«arxiv-2607.09671».basisOrderEquiv`.
-/

public section

namespace Papers.arxiv_2607_09671

open scoped Matrix

section EDM

/-- The Euclidean distance matrix `D` of a point configuration
`X : Fin m → EuclideanSpace ℝ (Fin d)`, with entries `D_{ij} = ‖X i - X j‖ ^ 2`. -/
noncomputable def edm {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ‖X i - X j‖ ^ 2

theorem edm_def {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    edm X = Matrix.of fun i j ↦ ‖X i - X j‖ ^ 2 :=
  (rfl)

@[simp]
theorem edm_apply {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (i j : Fin m) :
    edm X i j = ‖X i - X j‖ ^ 2 :=
  (rfl)

/-- Diagonal entries of a Euclidean distance matrix vanish. -/
theorem edm_diag {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    edm X i i = 0 := by
  simp

/-- A Euclidean distance matrix equals its transpose. -/
theorem edm_transpose {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edm X)ᵀ = edm X := by
  ext i j
  simp [norm_sub_rev]

/-- A Euclidean distance matrix is symmetric. -/
theorem edm_isSymm {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edm X).IsSymm :=
  edm_transpose X

/-- Entrywise `n`-th Hadamard natural power of a matrix `A` over a monoid. -/
def hadamardNatPow {α β R : Type*} [Monoid R] (A : Matrix α β R) (n : ℕ) : Matrix α β R :=
  Matrix.of fun i j ↦ A i j ^ n

theorem hadamardNatPow_def {α β R : Type*} [Monoid R] (A : Matrix α β R) (n : ℕ) :
    hadamardNatPow A n = Matrix.of fun i j ↦ A i j ^ n :=
  (rfl)

@[simp]
theorem hadamardNatPow_apply {α β R : Type*} [Monoid R] (A : Matrix α β R) (n : ℕ)
    (i : α) (j : β) :
    hadamardNatPow A n i j = A i j ^ n :=
  (rfl)

/-- Transposing commutes with taking entrywise Hadamard natural powers. -/
theorem hadamardNatPow_transpose {α β R : Type*} [Monoid R] (A : Matrix α β R) (n : ℕ) :
    (hadamardNatPow A n)ᵀ = hadamardNatPow Aᵀ n := by
  ext i j
  simp

/-- The zeroth Hadamard natural power is the all-ones matrix. -/
theorem hadamardNatPow_zero {α β R : Type*} [Monoid R] (A : Matrix α β R) :
    hadamardNatPow A 0 = Matrix.of fun _ _ ↦ (1 : R) := by
  ext i j
  simp

/-- The first Hadamard natural power is the matrix itself. -/
theorem hadamardNatPow_one {α β R : Type*} [Monoid R] (A : Matrix α β R) :
    hadamardNatPow A 1 = A := by
  ext i j
  simp

/-- Successor recurrence for `hadamardNatPow` in terms of Mathlib's Hadamard product `⊙`. -/
theorem hadamardNatPow_succ {α β R : Type*} [Monoid R] (A : Matrix α β R) (n : ℕ) :
    hadamardNatPow A (n + 1) = hadamardNatPow A n ⊙ A := by
  ext i j
  simp [Matrix.hadamard_apply, pow_succ]

/-- Additivity of exponents for `hadamardNatPow` via Mathlib's Hadamard product `⊙`. -/
theorem hadamardNatPow_add {α β R : Type*} [Monoid R] (A : Matrix α β R) (m n : ℕ) :
    hadamardNatPow A (m + n) = hadamardNatPow A m ⊙ hadamardNatPow A n := by
  ext i j
  simp [Matrix.hadamard_apply, pow_add]

/-- The `n`-th Hadamard power `D^{(n)}` of the Euclidean distance matrix of `X`. -/
noncomputable def edmHadamardPow {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  hadamardNatPow (edm X) n

theorem edmHadamardPow_def {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    edmHadamardPow X n = hadamardNatPow (edm X) n :=
  (rfl)

@[simp]
theorem edmHadamardPow_apply {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (i j : Fin m) :
    edmHadamardPow X n i j = (‖X i - X j‖ ^ 2) ^ n :=
  (rfl)

/-- Entrywise expansion of `edmHadamardPow X n` as `‖X i - X j‖ ^ (2 * n)`. -/
theorem edmHadamardPow_apply_pow_two_mul {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i j : Fin m) :
    edmHadamardPow X n i j = ‖X i - X j‖ ^ (2 * n) := by
  rw [edmHadamardPow_apply, ← pow_mul]

/-- The Hadamard power of a Euclidean distance matrix equals its transpose. -/
theorem edmHadamardPow_transpose {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (edmHadamardPow X n)ᵀ = edmHadamardPow X n := by
  rw [edmHadamardPow_def, hadamardNatPow_transpose, edm_transpose]

/-- The Hadamard power of a Euclidean distance matrix is symmetric. -/
theorem edmHadamardPow_isSymm {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (edmHadamardPow X n).IsSymm :=
  edmHadamardPow_transpose X n

/-- Squared Euclidean norm as a coordinate sum of squares. -/
theorem euclidean_norm_sq_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq x

/-- Expansion of `‖x - y‖ ^ 2` into `‖x‖ ^ 2 - 2 * ∑ i, x i * y i + ‖y‖ ^ 2`. -/
theorem euclidean_norm_sub_sq_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (∑ i : Fin d, x i * y i) + ‖y‖ ^ 2 := by
  simp only [euclidean_norm_sq_eq, PiLp.sub_apply]
  have hterm : ∀ i : Fin d, (x i - y i) ^ 2 = x i ^ 2 - 2 * (x i * y i) + y i ^ 2 := fun i ↦ by
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end EDM

section Dimensions

/-- Dimension `(k + d - 1 choose d - 1)` of degree-`k` homogeneous polynomials in `d` variables
for `d > 0`. -/
def dimH (d k : ℕ) : ℕ :=
  (k + d - 1).choose (d - 1)

/-- Dimension `(n + d choose d)` of polynomials of degree at most `n` in `d` variables. -/
def dimP (d n : ℕ) : ℕ :=
  (n + d).choose d

/-- Cardinality `(n + d - 1 choose d)` of Block A (and Block C) for `d > 0`. -/
def blockACard (d n : ℕ) : ℕ :=
  (n + d - 1).choose d

/-- Upper rank bound `R_d^n = (d + n choose d) + (d + n - 1 choose d)` for `D^{(n)}`. -/
def rankBound (d n : ℕ) : ℕ :=
  (d + n).choose d + (d + n - 1).choose d

theorem dimH_def (d k : ℕ) : dimH d k = (k + d - 1).choose (d - 1) :=
  (rfl)

theorem dimP_def (d n : ℕ) : dimP d n = (n + d).choose d :=
  (rfl)

theorem blockACard_def (d n : ℕ) : blockACard d n = (n + d - 1).choose d :=
  (rfl)

theorem rankBound_def (d n : ℕ) : rankBound d n = (d + n).choose d + (d + n - 1).choose d :=
  (rfl)

/-- For `d > 0`, `dimH d k` equals `d.multichoose k`. -/
theorem dimH_eq_multichoose {d k : ℕ} (hd : 0 < d) : dimH d k = d.multichoose k := by
  rw [dimH_def, Nat.multichoose_eq, add_comm k d]
  have hle : d - 1 ≤ d + k - 1 := by omega
  rw [← Nat.choose_symm hle]
  have hsub : d + k - 1 - (d - 1) = k := by omega
  rw [hsub]

/-- Pascal identity `blockACard d n + dimH d n = dimP d n` for `d > 0`. -/
theorem blockACard_add_dimH {d n : ℕ} (hd : 0 < d) :
    blockACard d n + dimH d n = dimP d n := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [blockACard_def, dimH_def, dimP_def]
  have h1 : n + d'.succ - 1 = n + d' := by omega
  rw [h1, add_comm (Nat.choose _ _) (Nat.choose _ _)]
  exact (Nat.choose_succ_succ (n + d') d').symm

/-- For `d > 0`, `blockACard d n` equals the sum of `dimH d k` over `k < n`. -/
theorem blockACard_eq_sum_dimH {d n : ℕ} (hd : 0 < d) :
    blockACard d n = ∑ k ∈ Finset.range n, dimH d k := by
  induction n with
  | zero =>
    rw [blockACard_def, Finset.range_zero, Finset.sum_empty]
    have hlt : 0 + d - 1 < d := by omega
    exact Nat.choose_eq_zero_of_lt hlt
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, blockACard_add_dimH hd]
    rw [dimP_def, blockACard_def]
    have h1 : n + 1 + d - 1 = n + d := by omega
    rw [h1]

/-- Decomposition `rankBound d n = blockACard d n + dimH d n + blockACard d n` for `d > 0`. -/
theorem rankBound_eq_blockCards {d n : ℕ} (hd : 0 < d) :
    rankBound d n = blockACard d n + dimH d n + blockACard d n := by
  rw [rankBound_def, add_comm d n, ← dimP_def, ← blockACard_add_dimH hd, blockACard_def]

/-- In dimension `d = 1`, `dimH 1 k = 1`. -/
theorem dimH_one (k : ℕ) : dimH 1 k = 1 := by
  simp [dimH_def]

/-- In dimension `d = 1`, `blockACard 1 n = n`. -/
theorem blockACard_one (n : ℕ) : blockACard 1 n = n := by
  simp [blockACard_def]

/-- In dimension `d = 1`, `rankBound 1 n = 2 * n + 1`. -/
theorem rankBound_one (n : ℕ) : rankBound 1 n = 2 * n + 1 := by
  rw [rankBound_def]
  simp
  omega

/-- The rank bound `rankBound d n` is strictly positive for `d > 0`. -/
theorem rankBound_pos (d n : ℕ) (hd : 0 < d) : 0 < rankBound d n := by
  rw [rankBound_eq_blockCards hd]
  have hpos : 0 < dimH d n := by
    rw [dimH_def]
    exact Nat.choose_pos (by omega)
  omega

end Dimensions

section BasisOrdering

/-- Exponent multi-indices of homogeneous degree `k` in `d` variables. -/
abbrev HomogIdx (d k : ℕ) : Type :=
  {α : Fin d →₀ ℕ // α.degree = k}

/-- For `d > 0`, `HomogIdx d k` has cardinality `dimH d k`. -/
theorem card_homogIdx (d k : ℕ) (hd : 0 < d) : Fintype.card (HomogIdx d k) = dimH d k := by
  have hcard := TauCeti.finrank_homogeneousSubmodule_eq_multichoose (Fin d) ℝ k
  rw [Fintype.card_fin] at hcard
  rw [dimH_eq_multichoose hd, ← hcard,
    Module.finrank_eq_card_basis (TauCeti.homogeneousMonomialBasis (R := ℝ) k)]

/-- Block A indices: pairs `(k, α)` with `k < n` and `|α| = k`. -/
abbrev BlockAIdx (d n : ℕ) : Type :=
  (k : Fin n) × HomogIdx d k

/-- Block B indices: multi-indices `α` with `|α| = n`. -/
abbrev BlockBIdx (d n : ℕ) : Type :=
  HomogIdx d n

/-- Block C indices: pairs `(k, α)` with `k < n` and `|α| = k`
(representing `‖x‖^{2(n-k)} x^α`). -/
abbrev BlockCIdx (d n : ℕ) : Type :=
  (k : Fin n) × HomogIdx d k

/-- Three-block index type (`BlockA`, `BlockB`, `BlockC`) for the basis of `V`. -/
inductive BasisIdx (d n : ℕ) : Type
  | blockA (k : Fin n) (α : HomogIdx d k)
  | blockB (α : BlockBIdx d n)
  | blockC (k : Fin n) (α : HomogIdx d k)
  deriving DecidableEq

/-- Canonical equivalence between `BasisIdx d n` and
`BlockAIdx d n ⊕ BlockBIdx d n ⊕ BlockCIdx d n`. -/
def BasisIdx.sumEquiv (d n : ℕ) :
    BasisIdx d n ≃ BlockAIdx d n ⊕ BlockBIdx d n ⊕ BlockCIdx d n where
  toFun
    | .blockA k α => Sum.inl ⟨k, α⟩
    | .blockB α => Sum.inr (Sum.inl α)
    | .blockC k α => Sum.inr (Sum.inr ⟨k, α⟩)
  invFun
    | Sum.inl ⟨k, α⟩ => .blockA k α
    | Sum.inr (Sum.inl α) => .blockB α
    | Sum.inr (Sum.inr ⟨k, α⟩) => .blockC k α
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, α⟩ | (α | ⟨k, α⟩) <;> rfl

@[simp]
theorem BasisIdx.sumEquiv_blockA {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    BasisIdx.sumEquiv d n (.blockA k α) = Sum.inl ⟨k, α⟩ :=
  (rfl)

@[simp]
theorem BasisIdx.sumEquiv_blockB {d n : ℕ} (α : BlockBIdx d n) :
    BasisIdx.sumEquiv d n (.blockB α) = Sum.inr (Sum.inl α) :=
  (rfl)

@[simp]
theorem BasisIdx.sumEquiv_blockC {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    BasisIdx.sumEquiv d n (.blockC k α) = Sum.inr (Sum.inr ⟨k, α⟩) :=
  (rfl)

@[simp]
theorem BasisIdx.sumEquiv_symm_inl {d n : ℕ} (a : BlockAIdx d n) :
    (BasisIdx.sumEquiv d n).symm (Sum.inl a) = .blockA a.1 a.2 :=
  (rfl)

@[simp]
theorem BasisIdx.sumEquiv_symm_inr_inl {d n : ℕ} (b : BlockBIdx d n) :
    (BasisIdx.sumEquiv d n).symm (Sum.inr (Sum.inl b)) = .blockB b :=
  (rfl)

@[simp]
theorem BasisIdx.sumEquiv_symm_inr_inr {d n : ℕ} (c : BlockCIdx d n) :
    (BasisIdx.sumEquiv d n).symm (Sum.inr (Sum.inr c)) = .blockC c.1 c.2 :=
  (rfl)

/-- Fintype instance on `BasisIdx d n` induced from `BasisIdx.sumEquiv d n`. -/
noncomputable instance instFintypeBasisIdx (d n : ℕ) : Fintype (BasisIdx d n) :=
  Fintype.ofEquiv _ (BasisIdx.sumEquiv d n).symm

/-- For `d > 0`, `BlockAIdx d n` has cardinality `blockACard d n`. -/
theorem card_blockAIdx (d n : ℕ) (hd : 0 < d) :
    Fintype.card (BlockAIdx d n) = blockACard d n := by
  rw [Fintype.card_sigma, blockACard_eq_sum_dimH hd]
  simp_rw [card_homogIdx d _ hd]
  exact Fin.sum_univ_eq_sum_range (dimH d) n

/-- For `d > 0`, `BlockBIdx d n` has cardinality `dimH d n`. -/
theorem card_blockBIdx (d n : ℕ) (hd : 0 < d) :
    Fintype.card (BlockBIdx d n) = dimH d n :=
  card_homogIdx d n hd

/-- For `d > 0`, `BlockCIdx d n` has cardinality `blockACard d n`. -/
theorem card_blockCIdx (d n : ℕ) (hd : 0 < d) :
    Fintype.card (BlockCIdx d n) = blockACard d n :=
  card_blockAIdx d n hd

/-- For `d > 0`, `BasisIdx d n` has cardinality `rankBound d n`. -/
theorem card_basisIdx (d n : ℕ) (hd : 0 < d) :
    Fintype.card (BasisIdx d n) = rankBound d n := by
  rw [Fintype.card_congr (BasisIdx.sumEquiv d n), Fintype.card_sum, Fintype.card_sum,
    card_blockAIdx d n hd, card_blockBIdx d n hd, rankBound_eq_blockCards hd]
  ring

/-- Sum decomposition over `BasisIdx d n` into Block A, Block B, and Block C. -/
theorem sum_basisIdx {M : Type*} [AddCommMonoid M] (d n : ℕ) (f : BasisIdx d n → M) :
    ∑ i : BasisIdx d n, f i =
      (∑ k : Fin n, ∑ α : HomogIdx d k, f (.blockA k α)) +
        (∑ α : BlockBIdx d n, f (.blockB α)) +
        (∑ k : Fin n, ∑ α : HomogIdx d k, f (.blockC k α)) := by
  rw [Fintype.sum_equiv (BasisIdx.sumEquiv d n) f
    (fun x ↦ f ((BasisIdx.sumEquiv d n).symm x)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, BasisIdx.sumEquiv_symm_inl,
    BasisIdx.sumEquiv_symm_inr_inl, BasisIdx.sumEquiv_symm_inr_inr]
  rw [add_assoc]

/-- Homogeneous degree assigned to each basis index: `k` on Block A, `n` on Block B, and
`2 * n - k` on Block C. -/
def basisDeg (d n : ℕ) : BasisIdx d n → ℕ
  | .blockA k _ => k.1
  | .blockB _ => n
  | .blockC k _ => 2 * n - k.1

theorem basisDeg_def (d n : ℕ) (i : BasisIdx d n) :
    basisDeg d n i = match i with
      | .blockA k _ => k.1
      | .blockB _ => n
      | .blockC k _ => 2 * n - k.1 :=
  (rfl)

@[simp]
theorem basisDeg_blockA {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    basisDeg d n (.blockA k α) = k.1 :=
  (rfl)

@[simp]
theorem basisDeg_blockB {d n : ℕ} (α : BlockBIdx d n) :
    basisDeg d n (.blockB α) = n :=
  (rfl)

@[simp]
theorem basisDeg_blockC {d n : ℕ} (k : Fin n) (α : HomogIdx d k) :
    basisDeg d n (.blockC k α) = 2 * n - k.1 :=
  (rfl)

/-- Lexicographic order key on `BasisIdx d n`: `(block, parameter k, coordinate vector α)`. -/
def basisIdxOrderKey (d n : ℕ) : BasisIdx d n → Fin 3 ×ₗ ℕ ×ₗ Lex (Fin d → ℕ)
  | .blockA k α => toLex (0, toLex (k.1, toLex (α.1 : Fin d → ℕ)))
  | .blockB α => toLex (1, toLex (n, toLex (α.1 : Fin d → ℕ)))
  | .blockC k α => toLex (2, toLex (k.1, toLex (α.1 : Fin d → ℕ)))

theorem basisIdxOrderKey_def (d n : ℕ) (i : BasisIdx d n) :
    basisIdxOrderKey d n i = match i with
      | .blockA k α => toLex (0, toLex (k.1, toLex (α.1 : Fin d → ℕ)))
      | .blockB α => toLex (1, toLex (n, toLex (α.1 : Fin d → ℕ)))
      | .blockC k α => toLex (2, toLex (k.1, toLex (α.1 : Fin d → ℕ))) :=
  (rfl)

theorem basisIdxOrderKey_injective (d n : ℕ) : Function.Injective (basisIdxOrderKey d n) := by
  intro a b h
  cases a with
  | blockA k₁ α₁ =>
    cases b with
    | blockA k₂ α₂ =>
      simp only [basisIdxOrderKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨_, hk, hα⟩ := h
      have hk' : k₁ = k₂ := Fin.ext hk
      subst hk'
      exact congrArg (BasisIdx.blockA k₁) (Subtype.ext (DFunLike.coe_injective hα))
    | blockB α₂ => simp [basisIdxOrderKey] at h
    | blockC k₂ α₂ => simp [basisIdxOrderKey] at h
  | blockB α₁ =>
    cases b with
    | blockA k₂ α₂ => simp [basisIdxOrderKey] at h
    | blockB α₂ =>
      simp only [basisIdxOrderKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨_, _, hα⟩ := h
      exact congrArg BasisIdx.blockB (Subtype.ext (DFunLike.coe_injective hα))
    | blockC k₂ α₂ => simp [basisIdxOrderKey] at h
  | blockC k₁ α₁ =>
    cases b with
    | blockA k₂ α₂ => simp [basisIdxOrderKey] at h
    | blockB α₂ => simp [basisIdxOrderKey] at h
    | blockC k₂ α₂ =>
      simp only [basisIdxOrderKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨_, hk, hα⟩ := h
      have hk' : k₁ = k₂ := Fin.ext hk
      subst hk'
      exact congrArg (BasisIdx.blockC k₁) (Subtype.ext (DFunLike.coe_injective hα))

/-- Non-instance linear order on `BasisIdx d n` grouping by block `(A, B, C)`, ascending `k`
within Blocks A and C, and lexicographically on multi-indices of equal degree. -/
@[instance_reducible]
noncomputable def basisIdxLinearOrder (d n : ℕ) : LinearOrder (BasisIdx d n) :=
  LinearOrder.lift' (basisIdxOrderKey d n) (basisIdxOrderKey_injective d n)

/-- Order-preserving bijection `BasisIdx d n ≃ Fin (rankBound d n)` for `d > 0`. -/
noncomputable def basisOrderEquiv (d n : ℕ) (hd : 0 < d) :
    BasisIdx d n ≃ Fin (rankBound d n) :=
  let _ : LinearOrder (BasisIdx d n) := basisIdxLinearOrder d n
  (Fintype.orderIsoFinOfCardEq (BasisIdx d n) (card_basisIdx d n hd)).symm.toEquiv

/-- The bijection `basisOrderEquiv d n hd` strictly preserves the lexicographic block order
given by `basisIdxOrderKey d n`. -/
theorem basisOrderEquiv_lt_iff_orderKey (d n : ℕ) (hd : 0 < d) (i j : BasisIdx d n) :
    basisOrderEquiv d n hd i < basisOrderEquiv d n hd j ↔
      basisIdxOrderKey d n i < basisIdxOrderKey d n j := by
  let _ : LinearOrder (BasisIdx d n) := basisIdxLinearOrder d n
  unfold basisOrderEquiv
  rw [RelIso.coe_fn_toEquiv, OrderIso.lt_iff_lt]
  exact Iff.rfl

/-- Non-strict order preservation for `basisOrderEquiv d n hd` with respect to
`basisIdxOrderKey d n`. -/
theorem basisOrderEquiv_le_iff_orderKey (d n : ℕ) (hd : 0 < d) (i j : BasisIdx d n) :
    basisOrderEquiv d n hd i ≤ basisOrderEquiv d n hd j ↔
      basisIdxOrderKey d n i ≤ basisIdxOrderKey d n j := by
  let _ : LinearOrder (BasisIdx d n) := basisIdxLinearOrder d n
  unfold basisOrderEquiv
  rw [RelIso.coe_fn_toEquiv, OrderIso.le_iff_le]
  exact Iff.rfl

/-- Every Block A index precedes every Block B index under `basisOrderEquiv`. -/
theorem basisOrderEquiv_lt_of_blockA_blockB {d n : ℕ} (hd : 0 < d) (k : Fin n)
    (α : HomogIdx d k) (β : BlockBIdx d n) :
    basisOrderEquiv d n hd (.blockA k α) < basisOrderEquiv d n hd (.blockB β) := by
  rw [basisOrderEquiv_lt_iff_orderKey]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show (0 : Fin 3) < 1 by decide))

/-- Every Block B index precedes every Block C index under `basisOrderEquiv`. -/
theorem basisOrderEquiv_lt_of_blockB_blockC {d n : ℕ} (hd : 0 < d) (β : BlockBIdx d n)
    (k : Fin n) (γ : HomogIdx d k) :
    basisOrderEquiv d n hd (.blockB β) < basisOrderEquiv d n hd (.blockC k γ) := by
  rw [basisOrderEquiv_lt_iff_orderKey]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show (1 : Fin 3) < 2 by decide))

/-- Within Block A, `basisOrderEquiv` respects ascending homogeneous degree. -/
theorem basisOrderEquiv_blockA_mono_deg {d n : ℕ} (hd : 0 < d) {k₁ k₂ : Fin n}
    {α₁ : HomogIdx d k₁} {α₂ : HomogIdx d k₂}
    (h : basisOrderEquiv d n hd (.blockA k₁ α₁) ≤ basisOrderEquiv d n hd (.blockA k₂ α₂)) :
    basisDeg d n (.blockA k₁ α₁) ≤ basisDeg d n (.blockA k₂ α₂) := by
  rw [basisOrderEquiv_le_iff_orderKey] at h
  simp only [basisDeg_blockA]
  rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨_, h2⟩
  · exact absurd hlt (lt_irrefl _)
  · exact Prod.Lex.monotone_fst _ _ h2

/-- Within Block C, `basisOrderEquiv` respects descending homogeneous degree `2 * n - k`. -/
theorem basisOrderEquiv_blockC_antitone_deg {d n : ℕ} (hd : 0 < d) {k₁ k₂ : Fin n}
    {α₁ : HomogIdx d k₁} {α₂ : HomogIdx d k₂}
    (h : basisOrderEquiv d n hd (.blockC k₁ α₁) ≤ basisOrderEquiv d n hd (.blockC k₂ α₂)) :
    basisDeg d n (.blockC k₂ α₂) ≤ basisDeg d n (.blockC k₁ α₁) := by
  rw [basisOrderEquiv_le_iff_orderKey] at h
  simp only [basisDeg_blockC]
  have hk : k₁.1 ≤ k₂.1 := by
    rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨_, h2⟩
    · exact absurd hlt (lt_irrefl _)
    · exact Prod.Lex.monotone_fst _ _ h2
  omega

end BasisOrdering

end Papers.arxiv_2607_09671
