module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Multiparameter Quantum Matrices, Universal Algebras, and Cayley Determinants

This module formalizes multiparameter $\mathbf{q}$-parameters, word inversion products, matrix
biword weights, Cartier–Foata and right-quantum matrix classes together with their universal
quotient algebras and two-sided relation ideals, noncommutative Cayley determinants and Cayley
permanents, and the equal-columns vanishing theorem under standard Lean axioms.

Following `arXiv:2607.13186v1`, a matrix `M : Matrix (Fin n) (Fin n) A` is indexed with column `c`
first and row `r` second (`M c r`), so a directed arc `i → j` carries entry `M i j`.

## Main declarations

- `StrictPair`, `constParam`, `oneParam`, `negOneParam`, `NonzeroParam`, `pullbackParam`:
  strictly ordered index pairs `i < j` in `Fin n` and multiparameter arrays.
- `bqInvProd`, `matrixWordProd`, `biwordProd`, `bqWordWeight`, `biparamWordWeight`:
  multiparameter word inversion products $\mathbf{q}^{\mathrm{INV}(\nu)}$ with `cons`, `append`,
  `snoc`, strictly monotone pullback, and adjacent-swap rules, together with matrix word weights.
- `IsCFMatrix`, `IsSingleQCFMatrix`, `IsQCFMatrix`, `IsRQMatrix`, `IsSingleQRQMatrix`,
  `IsARQMatrix`, `IsQRQMatrix`, `IsBiparamRQMatrix`: quantum matrix commutation predicates,
  specialization equivalences, and `IsQCFMatrix.isQRQMatrix`.
- `FreeMatrixAlg`, `freeGenMatrix`, `QCFRel`, `QRQRel`, `QCFAlgebra`, `QRQAlgebra`,
  `SingleQCFAlgebra`, `CFAlgebra`, `SingleQRQAlgebra`, `RQAlgebra`, `ARQAlgebra`, `qcfIdeal`,
  `qrqIdeal`, `qcfGenMatrix`, `qrqGenMatrix`, `liftQCF`, `liftQRQ`: universal quantum matrix
  algebras, defining two-sided ideals, generator matrices, and universal algebra lifts.
- `cdet`, `cdetSingle`, `cdetQ`, `cper`: noncommutative Cayley determinants and permanent, with
  `cdet_eq_zero_of_equal_cols`, `cdetQ_eq_zero_of_equal_cols`,
  `cdetQ_eq_zero_of_biparam_equal_cols`, and `exists_qrqMatrix_equal_cols_cdet_ne_zero`.

## Source correspondence

- `arXiv:2607.13186v1` (`main.tex`):
  - `\label{ss:def-basic}`: `StrictPair`, `constParam`, `oneParam`, `negOneParam`, `NonzeroParam`,
    `pullbackParam`.
  - `\label{eq:CF}`, `\label{ss:def-matrices}`: `IsCFMatrix`,
    `IsSingleQCFMatrix`, `IsQCFMatrix`, `IsRQMatrix`, `IsSingleQRQMatrix`, `IsARQMatrix`,
    `IsQRQMatrix`, `FreeMatrixAlg`, `QCFAlgebra`, `QRQAlgebra`, `qcfIdeal`, `qrqIdeal`.
  - `\label{ss:def-inv}`, `\label{eq:bq-weight-word}`: `bqInvProd`,
    `matrixWordProd`, `biwordProd`, `bqWordWeight`, `cdet`, `cdetSingle`, `cdetQ`, `cper`.
  - `\label{lem:equal-columns}`: `cdet_eq_zero_of_equal_cols`, `cdetQ_eq_zero_of_equal_cols`,
    `cdetQ_eq_zero_of_biparam_equal_cols`.

## Formalization Notes

In `arXiv:2607.13186v1` (`\label{lem:equal-columns}`, `main.tex:1488-1492`), the first sentence
states `Cdet(A) = 0` for an RQ matrix with two equal columns (`cdet_eq_zero_of_equal_cols`), while
the second sentence prints `Cdet(A) = 0` in place of `Cdet_q(A) = 0` for a $\mathbf{q}$-RQ matrix
with two equal columns. The $\mathbf{q}$-deformed vanishing holds (`cdetQ_eq_zero_of_equal_cols`),
whereas the un-deformed `cdet` is nonzero on a $2 \times 2$ $\mathbf{q}$-RQ matrix with two equal
columns whenever $q \notin \{0, 1\}$ (`exists_qrqMatrix_equal_cols_cdet_ne_zero`).
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### Strictly ordered index pairs and multiparameter arrays -/

/-- Strictly ordered index pairs `(i, j)` in `Fin n × Fin n` with `i < j`. -/
abbrev StrictPair (n : ℕ) : Type := {ij : Fin n × Fin n // ij.1 < ij.2}

section Params

variable {R : Type*}

/-- Constant multiparameter array assigning `q` to every strictly ordered pair in `Fin n`. -/
def constParam (n : ℕ) (q : R) : StrictPair n → R := fun _ ↦ q

lemma constParam_def (n : ℕ) (q : R) : constParam n q = fun _ ↦ q := by rfl

@[simp] theorem constParam_apply (n : ℕ) (q : R) (p : StrictPair n) :
    constParam n q p = q := by rfl

/-- Constant multiparameter array equal to `1` at every strictly ordered pair in `Fin n`. -/
def oneParam [One R] (n : ℕ) : StrictPair n → R := constParam n 1

lemma oneParam_def [One R] (n : ℕ) : (oneParam n : StrictPair n → R) = constParam n 1 := by rfl

@[simp] theorem oneParam_apply [One R] (n : ℕ) (p : StrictPair n) :
    (oneParam n : StrictPair n → R) p = 1 := by rfl

/-- Constant multiparameter array equal to `-1` at every strictly ordered pair in `Fin n`. -/
def negOneParam [One R] [Neg R] (n : ℕ) : StrictPair n → R := constParam n (-1)

lemma negOneParam_def [One R] [Neg R] (n : ℕ) :
    (negOneParam n : StrictPair n → R) = constParam n (-1) := by rfl

@[simp] theorem negOneParam_apply [One R] [Neg R] (n : ℕ) (p : StrictPair n) :
    (negOneParam n : StrictPair n → R) p = -1 := by rfl

/-- Predicate that a multiparameter array `q : StrictPair n → R` is everywhere nonzero. -/
def NonzeroParam [Zero R] {n : ℕ} (q : StrictPair n → R) : Prop := ∀ p, q p ≠ 0

lemma nonzeroParam_def [Zero R] {n : ℕ} (q : StrictPair n → R) :
    NonzeroParam q = ∀ p, q p ≠ 0 := by rfl

@[simp] theorem nonzeroParam_iff [Zero R] {n : ℕ} {q : StrictPair n → R} :
    NonzeroParam q ↔ ∀ p, q p ≠ 0 := by rfl

/-- A constant parameter array `constParam n q` is everywhere nonzero when `q ≠ 0`. -/
theorem nonzeroParam_constParam [Zero R] (n : ℕ) {q : R} (hq : q ≠ 0) :
    NonzeroParam (constParam n q) := fun _ ↦ hq

/-- Over a nontrivial ring with zero-one, `oneParam n` is everywhere nonzero. -/
theorem nonzeroParam_oneParam [MulZeroOneClass R] [Nontrivial R] (n : ℕ) :
    NonzeroParam (oneParam n : StrictPair n → R) := nonzeroParam_constParam n one_ne_zero

/-- Over a nontrivial ring, `negOneParam n` is everywhere nonzero. -/
theorem nonzeroParam_negOneParam [Ring R] [Nontrivial R] (n : ℕ) :
    NonzeroParam (negOneParam n : StrictPair n → R) :=
  nonzeroParam_constParam n (neg_ne_zero.mpr one_ne_zero)

/-- Pullback of a multiparameter array along an order embedding `ι : Fin m ↪o Fin n`. -/
def pullbackParam {m n : ℕ} (ι : Fin m ↪o Fin n) (q : StrictPair n → R) : StrictPair m → R :=
  fun p ↦ q ⟨(ι p.1.1, ι p.1.2), ι.strictMono p.2⟩

lemma pullbackParam_def {m n : ℕ} (ι : Fin m ↪o Fin n) (q : StrictPair n → R) :
    pullbackParam ι q = fun p ↦ q ⟨(ι p.1.1, ι p.1.2), ι.strictMono p.2⟩ := by rfl

@[simp] theorem pullbackParam_apply {m n : ℕ} (ι : Fin m ↪o Fin n) (q : StrictPair n → R)
    (p : StrictPair m) : pullbackParam ι q p = q ⟨(ι p.1.1, ι p.1.2), ι.strictMono p.2⟩ := by rfl

/-- Pulling back an everywhere-nonzero parameter array preserves nonvanishing. -/
theorem NonzeroParam.pullbackParam [Zero R] {m n : ℕ} {q : StrictPair n → R}
    (hq : NonzeroParam q) (ι : Fin m ↪o Fin n) :
    NonzeroParam (Papers.arxiv_2607_13186.pullbackParam ι q) :=
  fun p ↦ hq ⟨(ι p.1.1, ι p.1.2), ι.strictMono p.2⟩

end Params

/-! ### Word inversion products and matrix word weights -/

section InvProd

variable {R : Type*} [CommMonoid R]

/-- Multiparameter inversion product $\mathbf{q}^{\mathrm{INV}(\nu)}$ of a word `ν`,
multiplying `q ⟨(ν.get j, ν.get i), _⟩` over all position inversions `(i, j)` of `ν`. -/
def bqInvProd {n : ℕ} (q : StrictPair n → R) (ν : List (Fin n)) : R :=
  ∏ p ∈ ν.wordInversions.attach,
    q ⟨(ν.get p.1.2, ν.get p.1.1), (List.mem_wordInversions.mp p.2).2⟩

lemma bqInvProd_def {n : ℕ} (q : StrictPair n → R) (ν : List (Fin n)) :
    bqInvProd q ν = ∏ p ∈ ν.wordInversions.attach,
      q ⟨(ν.get p.1.2, ν.get p.1.1), (List.mem_wordInversions.mp p.2).2⟩ := by rfl

private def invFactor {n : ℕ} (q : StrictPair n → R) (x y : Fin n) : R :=
  if h : y < x then q ⟨(y, x), h⟩ else 1

private lemma bqInvProd_eq_prod_univ {n : ℕ} (q : StrictPair n → R) (ν : List (Fin n)) :
    bqInvProd q ν = ∏ ij : Fin ν.length × Fin ν.length,
      if ij.1 < ij.2 then invFactor q (ν.get ij.1) (ν.get ij.2) else 1 := by
  let f : Fin ν.length × Fin ν.length → R := fun ij ↦
    if ij.1 < ij.2 then invFactor q (ν.get ij.1) (ν.get ij.2) else 1
  have hsub : ∏ ij ∈ ν.wordInversions, f ij = ∏ ij : Fin ν.length × Fin ν.length, f ij := by
    refine Finset.prod_subset (Finset.subset_univ _) fun ij _ hnot ↦ ?_
    simp only [List.mem_wordInversions, not_and] at hnot
    by_cases hlt : ij.1 < ij.2
    · simp only [f, invFactor, hlt, ↓reduceIte, hnot hlt, ↓reduceDIte]
    · simp [f, hlt]
  rw [← hsub, ← Finset.prod_attach ν.wordInversions f, bqInvProd_def]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  obtain ⟨hij, hgt⟩ := List.mem_wordInversions.mp p.2
  simp only [f, invFactor, hij, ↓reduceIte, hgt, ↓reduceDIte]

/-- A non-decreasing word has multiparameter inversion product equal to `1`. -/
theorem bqInvProd_of_pairwise_le {n : ℕ} (q : StrictPair n → R) {ν : List (Fin n)}
    (h : ν.Pairwise (· ≤ ·)) : bqInvProd q ν = 1 := by
  have hempty : ν.wordInversions = ∅ :=
    Finset.card_eq_zero.mp (List.wordInvCount_eq_zero_iff.mpr h)
  rw [bqInvProd_def]
  exact Finset.prod_eq_one fun p _ ↦ absurd p.2 (by simp [hempty])

@[simp] theorem bqInvProd_nil {n : ℕ} (q : StrictPair n → R) : bqInvProd q [] = 1 :=
  bqInvProd_of_pairwise_le q List.Pairwise.nil

@[simp] theorem bqInvProd_singleton {n : ℕ} (q : StrictPair n → R) (a : Fin n) :
    bqInvProd q [a] = 1 := bqInvProd_of_pairwise_le q (List.pairwise_singleton _ a)

@[simp] theorem bqInvProd_finRange {n : ℕ} (q : StrictPair n → R) :
    bqInvProd q (List.finRange n) = 1 :=
  bqInvProd_of_pairwise_le q ((List.pairwise_lt_finRange n).imp le_of_lt)

@[simp] theorem bqInvProd_constParam {n : ℕ} (c : R) (ν : List (Fin n)) :
    bqInvProd (constParam n c) ν = c ^ ν.wordInvCount := by
  simp [bqInvProd_def, List.wordInvCount_def]

@[simp] theorem bqInvProd_oneParam {n : ℕ} (ν : List (Fin n)) :
    bqInvProd (oneParam n : StrictPair n → R) ν = 1 := by
  rw [oneParam_def, bqInvProd_constParam, one_pow]

/-- Prepending a letter `a` to `w` multiplies `bqInvProd q w` by `q ⟨(x, a), _⟩` for each letter
`x` in `w` strictly smaller than `a`. -/
theorem bqInvProd_cons {n : ℕ} (q : StrictPair n → R) (a : Fin n) (w : List (Fin n)) :
    bqInvProd q (a :: w) =
      (w.map fun x ↦ if h : x < a then q ⟨(x, a), h⟩ else 1).prod * bqInvProd q w := by
  rw [bqInvProd_eq_prod_univ q (a :: w), bqInvProd_eq_prod_univ q w,
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  change (∏ i : Fin (w.length + 1), ∏ j : Fin (w.length + 1),
    if i < j then invFactor q ((a :: w).get i) ((a :: w).get j) else 1) = _
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    have hhead : (a :: w).get 0 = a := rfl
    have hsucc : ∀ j : Fin w.length, (a :: w).get j.succ = w.get j := fun _ ↦ rfl
    simp only [lt_self_iff_false, ↓reduceIte, Fin.succ_pos, hhead, hsucc, one_mul]
    conv_rhs => rw [← List.ofFn_get w]
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_succ]; simp

/-- Concatenation formula for `bqInvProd`: internal inversions of `u` and `v` multiply with
cross-inversions `(x, y)` where `x ∈ u`, `y ∈ v`, and `y < x`. -/
theorem bqInvProd_append {n : ℕ} (q : StrictPair n → R) (u v : List (Fin n)) :
    bqInvProd q (u ++ v) =
      bqInvProd q u * bqInvProd q v *
        (u.map fun x ↦ (v.map fun y ↦ if h : y < x then q ⟨(y, x), h⟩ else 1).prod).prod := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, bqInvProd_cons, ih, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons]
    ac_rfl

/-- Appending a single letter `a` at the end of `w` multiplies `bqInvProd q w` by `q ⟨(a, x), _⟩`
for each `x` in `w` with `a < x`. -/
theorem bqInvProd_snoc {n : ℕ} (q : StrictPair n → R) (w : List (Fin n)) (a : Fin n) :
    bqInvProd q (w ++ [a]) =
      bqInvProd q w * (w.map fun x ↦ if h : a < x then q ⟨(a, x), h⟩ else 1).prod := by
  simp [bqInvProd_append]

/-- Mapping a word along an order embedding pulls back `bqInvProd` via `pullbackParam`. -/
theorem bqInvProd_map_orderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (q : StrictPair n → R)
    (ν : List (Fin m)) : bqInvProd q (ν.map ι) = bqInvProd (pullbackParam ι q) ν := by
  induction ν with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, bqInvProd_cons, bqInvProd_cons, ih, List.map_map]
    congr 2
    refine List.map_congr_left fun x _ ↦ ?_
    by_cases hxa : x < a
    · simp [hxa, ι.strictMono hxa]
    · have hι : ¬ ι x < ι a := by rwa [ι.lt_iff_lt]
      simp [hxa, hι]

/-- Swapping two adjacent letters `y` and `x` with `x < y` inside any word multiplies `bqInvProd`
by `q ⟨(x, y), hxy⟩`. -/
theorem bqInvProd_swap_adj {n : ℕ} (q : StrictPair n → R) (u v : List (Fin n))
    {x y : Fin n} (hxy : x < y) :
    bqInvProd q (u ++ y :: x :: v) = q ⟨(x, y), hxy⟩ * bqInvProd q (u ++ x :: y :: v) := by
  have hyx : ¬ y < x := asymm hxy
  have hhead : bqInvProd q (y :: x :: v) = q ⟨(x, y), hxy⟩ * bqInvProd q (x :: y :: v) := by
    simp only [bqInvProd_cons, List.map_cons, List.prod_cons, hxy, ↓reduceDIte, hyx, one_mul]
    ac_rfl
  have hcross :
      (u.map fun z ↦
        ((y :: x :: v).map fun w ↦ if h : w < z then q ⟨(w, z), h⟩ else 1).prod) =
      (u.map fun z ↦
        ((x :: y :: v).map fun w ↦ if h : w < z then q ⟨(w, z), h⟩ else 1).prod) := by
    refine List.map_congr_left fun z _ ↦ ?_
    simp only [List.map_cons, List.prod_cons]; ac_rfl
  rw [bqInvProd_append, bqInvProd_append, hhead, hcross]; ac_rfl

private lemma finRange_split_adj {d : ℕ} (c : Fin d) :
    ∃ u₀ v₀ : List (Fin (d + 1)),
      List.finRange (d + 1) = u₀ ++ c.castSucc :: c.succ :: v₀ ∧
      (∀ i ∈ u₀, i ≠ c.castSucc ∧ i ≠ c.succ) ∧
      (∀ i ∈ v₀, i ≠ c.castSucc ∧ i ≠ c.succ) := by
  refine ⟨(List.finRange (d + 1)).take c.val,
    (List.finRange (d + 1)).drop (c.val + 1 + 1), ?_, ?_, ?_⟩
  · have hc1 : c.val < (List.finRange (d + 1)).length := by simp
    have hc2 : c.val + 1 < (List.finRange (d + 1)).length := by simp
    have hget1 : (List.finRange (d + 1))[c.val] = c.castSucc := Fin.ext (by simp)
    have hget2 : (List.finRange (d + 1))[c.val + 1] = c.succ := Fin.ext (by simp)
    conv_lhs =>
      rw [← List.take_append_drop c.val (List.finRange (d + 1)),
        List.drop_eq_getElem_cons hc1, List.drop_eq_getElem_cons hc2, hget1, hget2]
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    simp only [List.length_take, List.length_finRange, lt_inf_iff] at hk
    simp only [List.getElem_take, List.getElem_finRange]
    exact ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    simp only [List.length_drop, List.length_finRange] at hk
    simp only [List.getElem_drop, List.getElem_finRange]
    exact ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩

/-- Right-multiplying `σ` by `swap c.castSucc c.succ` when `σ c.castSucc < σ c.succ` multiplies
`bqInvProd q (List.ofFn σ)` by `q ⟨(σ c.castSucc, σ c.succ), h⟩`. -/
theorem bqInvProd_ofFn_perm_mul_swap_succ {d : ℕ} (q : StrictPair (d + 1) → R)
    (σ : Equiv.Perm (Fin (d + 1))) (c : Fin d) (h : σ c.castSucc < σ c.succ) :
    bqInvProd q (List.ofFn (σ * Equiv.swap c.castSucc c.succ)) =
      q ⟨(σ c.castSucc, σ c.succ), h⟩ * bqInvProd q (List.ofFn σ) := by
  obtain ⟨u₀, v₀, hsplit, hu₀, hv₀⟩ := finRange_split_adj c
  have hu : u₀.map (σ * Equiv.swap c.castSucc c.succ) = u₀.map σ :=
    List.map_congr_left fun i hi ↦ by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hu₀ i hi).1 (hu₀ i hi).2]
  have hv : v₀.map (σ * Equiv.swap c.castSucc c.succ) = v₀.map σ :=
    List.map_congr_left fun i hi ↦ by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hv₀ i hi).1 (hv₀ i hi).2]
  rw [List.ofFn_eq_map, List.ofFn_eq_map, hsplit]
  simp only [List.map_append, List.map_cons, hu, hv, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact bqInvProd_swap_adj q (u₀.map σ) (v₀.map σ) h

end InvProd

/-- Specialization of `bqInvProd` to `negOneParam n` gives `(-1) ^ ν.wordInvCount`. -/
theorem bqInvProd_negOneParam {R : Type*} [CommRing R] {n : ℕ} (ν : List (Fin n)) :
    bqInvProd (negOneParam n : StrictPair n → R) ν = (-1 : R) ^ ν.wordInvCount := by
  rw [negOneParam_def, bqInvProd_constParam]

/-- Over a commutative group with zero, `bqInvProd q ν` is nonzero whenever `q` is everywhere
nonzero. -/
theorem NonzeroParam.bqInvProd_ne_zero {𝕜 : Type*} [CommGroupWithZero 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (ν : List (Fin n)) : bqInvProd q ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hq _

section WordWeights

section Semiring

variable {A : Type*} [Semiring A] {n : ℕ}

/-- Ordered product of matrix entries `M e.1 e.2` along a list of directed arcs `e = (c, r)`. -/
def matrixWordProd (M : Matrix (Fin n) (Fin n) A) (arcs : List (Fin n × Fin n)) : A :=
  (arcs.map fun e ↦ M e.1 e.2).prod

lemma matrixWordProd_def (M : Matrix (Fin n) (Fin n) A) (arcs : List (Fin n × Fin n)) :
    matrixWordProd M arcs = (arcs.map fun e ↦ M e.1 e.2).prod := by rfl

@[simp] theorem matrixWordProd_nil (M : Matrix (Fin n) (Fin n) A) :
    matrixWordProd M [] = 1 := by rfl

theorem matrixWordProd_singleton (M : Matrix (Fin n) (Fin n) A) (e : Fin n × Fin n) :
    matrixWordProd M [e] = M e.1 e.2 := by simp [matrixWordProd]

@[simp] theorem matrixWordProd_cons (M : Matrix (Fin n) (Fin n) A) (e : Fin n × Fin n)
    (arcs : List (Fin n × Fin n)) :
    matrixWordProd M (e :: arcs) = M e.1 e.2 * matrixWordProd M arcs := by simp [matrixWordProd]

@[simp] theorem matrixWordProd_append (M : Matrix (Fin n) (Fin n) A)
    (u v : List (Fin n × Fin n)) :
    matrixWordProd M (u ++ v) = matrixWordProd M u * matrixWordProd M v := by
  simp [matrixWordProd]

/-- Ordered matrix biword product $a_{\lambda,\mu} = a_{\lambda_1\mu_1} a_{\lambda_2\mu_2} \cdots$
formed by zipping `lam` and `mu`. -/
def biwordProd (M : Matrix (Fin n) (Fin n) A) (lam mu : List (Fin n)) : A :=
  matrixWordProd M (List.zip lam mu)

lemma biwordProd_def (M : Matrix (Fin n) (Fin n) A) (lam mu : List (Fin n)) :
    biwordProd M lam mu = matrixWordProd M (List.zip lam mu) := by rfl

@[simp] theorem biwordProd_nil_left (M : Matrix (Fin n) (Fin n) A) (mu : List (Fin n)) :
    biwordProd M [] mu = 1 := by simp [biwordProd]

@[simp] theorem biwordProd_nil_right (M : Matrix (Fin n) (Fin n) A) (lam : List (Fin n)) :
    biwordProd M lam [] = 1 := by simp [biwordProd]

@[simp] theorem biwordProd_cons (M : Matrix (Fin n) (Fin n) A) (a b : Fin n)
    (lam mu : List (Fin n)) :
    biwordProd M (a :: lam) (b :: mu) = M a b * biwordProd M lam mu := by simp [biwordProd]

/-- Multiplicativity of `biwordProd` under concatenation of equal-length prefixes. -/
theorem biwordProd_append (M : Matrix (Fin n) (Fin n) A) {lam₁ lam₂ mu₁ mu₂ : List (Fin n)}
    (h : lam₁.length = mu₁.length) :
    biwordProd M (lam₁ ++ lam₂) (mu₁ ++ mu₂) =
      biwordProd M lam₁ mu₁ * biwordProd M lam₂ mu₂ := by simp [biwordProd, List.zip_append h]

end Semiring

/-- Ring and algebra homomorphisms commute with `matrixWordProd`. -/
theorem map_matrixWordProd {A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B]
    [RingHomClass F A B] (φ : F) {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (arcs : List (Fin n × Fin n)) :
    φ (matrixWordProd M arcs) = matrixWordProd (M.map φ) arcs := by
  induction arcs with | nil => simp | cons e arcs ih => simp [ih]

/-- Ring and algebra homomorphisms commute with `biwordProd`. -/
theorem map_biwordProd {A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B]
    [RingHomClass F A B] (φ : F) {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) : φ (biwordProd M lam mu) = biwordProd (M.map φ) lam mu :=
  map_matrixWordProd φ M (List.zip lam mu)

section FieldWeights

variable {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Ring B] [Algebra 𝕜 A] [Algebra 𝕜 B] {n : ℕ}

/-- Multiparameter $\mathbf{q}$-weight $\mathbf{q}^{\mathrm{INV}(\lambda)}
\mathbf{q}^{-\mathrm{INV}(\mu)} a_{\lambda,\mu}$ of a matrix biword `(lam, mu)`. -/
def bqWordWeight (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) : A :=
  (bqInvProd q lam * (bqInvProd q mu)⁻¹) • biwordProd M lam mu

lemma bqWordWeight_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) :
    bqWordWeight q M lam mu = (bqInvProd q lam * (bqInvProd q mu)⁻¹) • biwordProd M lam mu := by
  rfl

/-- Biparameter $(\mathbf{p}, \mathbf{q})$-weight $\mathbf{p}^{\mathrm{INV}(\lambda)}
\mathbf{q}^{-\mathrm{INV}(\mu)} a_{\lambda,\mu}$ separating column and row parameters. -/
def biparamWordWeight (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) : A :=
  (bqInvProd p lam * (bqInvProd q mu)⁻¹) • biwordProd M lam mu

lemma biparamWordWeight_def (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) :
    biparamWordWeight p q M lam mu =
      (bqInvProd p lam * (bqInvProd q mu)⁻¹) • biwordProd M lam mu := by rfl

@[simp] theorem biparamWordWeight_self (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) : biparamWordWeight q q M lam mu = bqWordWeight q M lam mu := by rfl

/-- Algebra homomorphisms commute with `bqWordWeight`. -/
theorem map_bqWordWeight (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (lam mu : List (Fin n)) :
    φ (bqWordWeight q M lam mu) = bqWordWeight q (M.map φ) lam mu := by
  simp [bqWordWeight_def, map_biwordProd]

/-- Algebra homomorphisms commute with `biparamWordWeight`. -/
theorem map_biparamWordWeight (φ : A →ₐ[𝕜] B) (p q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (lam mu : List (Fin n)) :
    φ (biparamWordWeight p q M lam mu) = biparamWordWeight p q (M.map φ) lam mu := by
  simp [biparamWordWeight_def, map_biwordProd]

end FieldWeights

end WordWeights

/-! ### Quantum matrix classes and specialization equivalences -/

section MatrixPredicates

section RingPreds

variable {A : Type*} [Ring A] {n : ℕ}

/-- Cartier–Foata (CF) matrix: entries in distinct rows commute (`M ℓ j * M k i = M k i * M ℓ j`
whenever `i ≠ j`, with column index first and row index second). -/
def IsCFMatrix (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ k ℓ i j : Fin n, i ≠ j → M ℓ j * M k i = M k i * M ℓ j

lemma isCFMatrix_def (M : Matrix (Fin n) (Fin n) A) :
    IsCFMatrix M = ∀ k ℓ i j : Fin n, i ≠ j → M ℓ j * M k i = M k i * M ℓ j := by rfl

/-- Right-quantum (RQ) matrix: column entries commute and $2 \times 2$ cross-minors satisfy
`M k i * M ℓ j - M k j * M ℓ i = M ℓ j * M k i - M ℓ i * M k j` for `i < j` and `k < ℓ`. -/
def IsRQMatrix (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k i j : Fin n, i < j → M k j * M k i = M k i * M k j) ∧
  (∀ k ℓ i j : Fin n, i < j → k < ℓ →
    M k i * M ℓ j - M k j * M ℓ i = M ℓ j * M k i - M ℓ i * M k j)

lemma isRQMatrix_def (M : Matrix (Fin n) (Fin n) A) :
    IsRQMatrix M = ((∀ k i j : Fin n, i < j → M k j * M k i = M k i * M k j) ∧
      ∀ k ℓ i j : Fin n, i < j → k < ℓ →
        M k i * M ℓ j - M k j * M ℓ i = M ℓ j * M k i - M ℓ i * M k j) := by rfl

/-- Antisymmetric right-quantum (ARQ) matrix: column entries anticommute (`M k j * M k i =
-(M k i * M k j)` for `i < j`) and $2 \times 2$ cross-minors satisfy
`M k j * M ℓ i + M k i * M ℓ j = M ℓ i * M k j + M ℓ j * M k i` for `i < j` and `k < ℓ`. -/
def IsARQMatrix (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k i j : Fin n, i < j → M k j * M k i = -(M k i * M k j)) ∧
  (∀ k ℓ i j : Fin n, i < j → k < ℓ →
    M k j * M ℓ i + M k i * M ℓ j = M ℓ i * M k j + M ℓ j * M k i)

lemma isARQMatrix_def (M : Matrix (Fin n) (Fin n) A) :
    IsARQMatrix M = ((∀ k i j : Fin n, i < j → M k j * M k i = -(M k i * M k j)) ∧
      ∀ k ℓ i j : Fin n, i < j → k < ℓ →
        M k j * M ℓ i + M k i * M ℓ j = M ℓ i * M k j + M ℓ j * M k i) := by rfl

end RingPreds

section AlgPreds

variable {𝕜 A B : Type*} [CommRing 𝕜] [Ring A] [Ring B] [Algebra 𝕜 A] [Algebra 𝕜 B] {n : ℕ}

/-- Single-parameter $q$-Cartier–Foata ($q$-CF) matrix over a `𝕜`-algebra `A`. -/
def IsSingleQCFMatrix (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k ℓ i j : Fin n, i < j → k < ℓ → M ℓ j * M k i = M k i * M ℓ j) ∧
  (∀ k ℓ i j : Fin n, i < j → ℓ < k → M ℓ j * M k i = (q ^ 2) • (M k i * M ℓ j)) ∧
  (∀ k i j : Fin n, i < j → M k j * M k i = q • (M k i * M k j))

lemma isSingleQCFMatrix_def (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsSingleQCFMatrix q M =
      ((∀ k ℓ i j : Fin n, i < j → k < ℓ → M ℓ j * M k i = M k i * M ℓ j) ∧
       (∀ k ℓ i j : Fin n, i < j → ℓ < k → M ℓ j * M k i = (q ^ 2) • (M k i * M ℓ j)) ∧
       ∀ k i j : Fin n, i < j → M k j * M k i = q • (M k i * M k j)) := by rfl

/-- Multiparameter $\mathbf{q}$-Cartier–Foata ($\mathbf{q}$-CF) matrix over a `𝕜`-algebra `A`. -/
def IsQCFMatrix (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k ℓ i j : Fin n, (hij : i < j) → (hkℓ : k < ℓ) →
    q ⟨(k, ℓ), hkℓ⟩ • (M ℓ j * M k i) = q ⟨(i, j), hij⟩ • (M k i * M ℓ j)) ∧
  (∀ k ℓ i j : Fin n, (hij : i < j) → (hℓk : ℓ < k) →
    M ℓ j * M k i = (q ⟨(i, j), hij⟩ * q ⟨(ℓ, k), hℓk⟩) • (M k i * M ℓ j)) ∧
  (∀ k i j : Fin n, (hij : i < j) → M k j * M k i = q ⟨(i, j), hij⟩ • (M k i * M k j))

lemma isQCFMatrix_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsQCFMatrix q M =
      ((∀ k ℓ i j : Fin n, (hij : i < j) → (hkℓ : k < ℓ) →
        q ⟨(k, ℓ), hkℓ⟩ • (M ℓ j * M k i) = q ⟨(i, j), hij⟩ • (M k i * M ℓ j)) ∧
       (∀ k ℓ i j : Fin n, (hij : i < j) → (hℓk : ℓ < k) →
        M ℓ j * M k i = (q ⟨(i, j), hij⟩ * q ⟨(ℓ, k), hℓk⟩) • (M k i * M ℓ j)) ∧
       ∀ k i j : Fin n, (hij : i < j) → M k j * M k i = q ⟨(i, j), hij⟩ • (M k i * M k j)) := by
  rfl

/-- Single-parameter $q$-right-quantum ($q$-RQ) matrix over a `𝕜`-algebra `A`. -/
def IsSingleQRQMatrix (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k i j : Fin n, i < j → M k j * M k i = q • (M k i * M k j)) ∧
  (∀ k ℓ i j : Fin n, i < j → k < ℓ →
    M k j * M ℓ i - q • (M k i * M ℓ j) = (q ^ 2) • (M ℓ i * M k j) - q • (M ℓ j * M k i))

lemma isSingleQRQMatrix_def (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsSingleQRQMatrix q M = ((∀ k i j : Fin n, i < j → M k j * M k i = q • (M k i * M k j)) ∧
      ∀ k ℓ i j : Fin n, i < j → k < ℓ →
        M k j * M ℓ i - q • (M k i * M ℓ j) =
          (q ^ 2) • (M ℓ i * M k j) - q • (M ℓ j * M k i)) := by rfl

/-- Multiparameter $\mathbf{q}$-right-quantum ($\mathbf{q}$-RQ) matrix over a `𝕜`-algebra `A`. -/
def IsQRQMatrix (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k i j : Fin n, (hij : i < j) → M k j * M k i = q ⟨(i, j), hij⟩ • (M k i * M k j)) ∧
  (∀ k ℓ i j : Fin n, (hij : i < j) → (hkℓ : k < ℓ) →
    M k j * M ℓ i - q ⟨(i, j), hij⟩ • (M k i * M ℓ j) =
      (q ⟨(k, ℓ), hkℓ⟩ * q ⟨(i, j), hij⟩) • (M ℓ i * M k j) -
        q ⟨(k, ℓ), hkℓ⟩ • (M ℓ j * M k i))

lemma isQRQMatrix_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsQRQMatrix q M =
      ((∀ k i j : Fin n, (hij : i < j) → M k j * M k i = q ⟨(i, j), hij⟩ • (M k i * M k j)) ∧
       ∀ k ℓ i j : Fin n, (hij : i < j) → (hkℓ : k < ℓ) →
        M k j * M ℓ i - q ⟨(i, j), hij⟩ • (M k i * M ℓ j) =
          (q ⟨(k, ℓ), hkℓ⟩ * q ⟨(i, j), hij⟩) • (M ℓ i * M k j) -
            q ⟨(k, ℓ), hkℓ⟩ • (M ℓ j * M k i)) := by rfl

/-- Biparameter $(\mathbf{p}, \mathbf{q})$-right-quantum matrix, with column parameter array `p`
and row parameter array `q`. -/
def IsBiparamRQMatrix (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ k i j : Fin n, (hij : i < j) → M k j * M k i = q ⟨(i, j), hij⟩ • (M k i * M k j)) ∧
  (∀ k ℓ i j : Fin n, (hij : i < j) → (hkℓ : k < ℓ) →
    M k j * M ℓ i - q ⟨(i, j), hij⟩ • (M k i * M ℓ j) =
      (p ⟨(k, ℓ), hkℓ⟩ * q ⟨(i, j), hij⟩) • (M ℓ i * M k j) -
        p ⟨(k, ℓ), hkℓ⟩ • (M ℓ j * M k i))

lemma isBiparamRQMatrix_def (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsBiparamRQMatrix p q M =
      ((∀ k i j : Fin n, (hij : i < j) → M k j * M k i = q ⟨(i, j), hij⟩ • (M k i * M k j)) ∧
       ∀ k ℓ i j : Fin n, (hij : i < j) → (hkℓ : k < ℓ) →
        M k j * M ℓ i - q ⟨(i, j), hij⟩ • (M k i * M ℓ j) =
          (p ⟨(k, ℓ), hkℓ⟩ * q ⟨(i, j), hij⟩) • (M ℓ i * M k j) -
            p ⟨(k, ℓ), hkℓ⟩ • (M ℓ j * M k i)) := by rfl

@[simp] theorem isBiparamRQMatrix_self_iff (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsBiparamRQMatrix q q M ↔ IsQRQMatrix q M := by rfl

/-- Setting `q = 1` in `IsSingleQCFMatrix` recovers Cartier–Foata matrices. -/
theorem isSingleQCFMatrix_one_iff (M : Matrix (Fin n) (Fin n) A) :
    IsSingleQCFMatrix (1 : 𝕜) M ↔ IsCFMatrix M := by
  simp only [isSingleQCFMatrix_def, isCFMatrix_def, one_pow, one_smul]
  refine ⟨fun ⟨h1, h2, h3⟩ k ℓ i j hij ↦ ?_, fun h ↦
    ⟨fun k ℓ i j hij _ ↦ h k ℓ i j hij.ne, fun k ℓ i j hij _ ↦ h k ℓ i j hij.ne,
      fun k i j hij ↦ h k k i j hij.ne⟩⟩
  have hlt : ∀ a b u v : Fin n, u < v → M b v * M a u = M a u * M b v := fun a b u v huv ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact h1 a b u v huv hab
    · exact h3 a u v huv
    · exact h2 a b u v huv hba
  exact (lt_or_gt_of_ne hij).elim (hlt k ℓ i j) fun h ↦ (hlt ℓ k j i h).symm

/-- Setting `q = oneParam n` in `IsQCFMatrix` recovers Cartier–Foata matrices. -/
theorem isQCFMatrix_oneParam_iff (M : Matrix (Fin n) (Fin n) A) :
    IsQCFMatrix (oneParam n : StrictPair n → 𝕜) M ↔ IsCFMatrix M := by
  rw [← isSingleQCFMatrix_one_iff (𝕜 := 𝕜)]; simp [isQCFMatrix_def, isSingleQCFMatrix_def]

/-- `constParam n q`-RQ matrices coincide with single-parameter $q$-RQ matrices. -/
theorem isQRQMatrix_constParam_iff (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    IsQRQMatrix (constParam n q) M ↔ IsSingleQRQMatrix q M := by
  simp [isQRQMatrix_def, isSingleQRQMatrix_def, sq]

/-- Setting `q = 1` in `IsSingleQRQMatrix` recovers right-quantum (RQ) matrices. -/
theorem isSingleQRQMatrix_one_iff (M : Matrix (Fin n) (Fin n) A) :
    IsSingleQRQMatrix (1 : 𝕜) M ↔ IsRQMatrix M := by
  simp only [isSingleQRQMatrix_def, isRQMatrix_def, one_pow, one_smul]
  refine and_congr Iff.rfl (forall₄_congr fun k ℓ i j ↦ forall₂_congr fun _ _ ↦ ?_)
  constructor <;> intro h <;> simpa [neg_sub] using congrArg Neg.neg h

/-- Setting `q = oneParam n` in `IsQRQMatrix` recovers right-quantum (RQ) matrices. -/
theorem isQRQMatrix_oneParam_iff (M : Matrix (Fin n) (Fin n) A) :
    IsQRQMatrix (oneParam n : StrictPair n → 𝕜) M ↔ IsRQMatrix M := by
  rw [oneParam_def, isQRQMatrix_constParam_iff, isSingleQRQMatrix_one_iff]

/-- Setting `q = -1` in `IsSingleQRQMatrix` recovers antisymmetric right-quantum matrices. -/
theorem isSingleQRQMatrix_neg_one_iff (M : Matrix (Fin n) (Fin n) A) :
    IsSingleQRQMatrix (-1 : 𝕜) M ↔ IsARQMatrix M := by
  simp [isSingleQRQMatrix_def, isARQMatrix_def, sub_eq_add_neg]

/-- Setting `q = negOneParam n` in `IsQRQMatrix` recovers antisymmetric right-quantum matrices. -/
theorem isQRQMatrix_negOneParam_iff (M : Matrix (Fin n) (Fin n) A) :
    IsQRQMatrix (negOneParam n : StrictPair n → 𝕜) M ↔ IsARQMatrix M := by
  rw [negOneParam_def, isQRQMatrix_constParam_iff, isSingleQRQMatrix_neg_one_iff]

/-- Every $\mathbf{q}$-Cartier–Foata matrix is a $\mathbf{q}$-right-quantum matrix. -/
theorem IsQCFMatrix.isQRQMatrix {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) : IsQRQMatrix q M := by
  refine ⟨hM.2.2, fun k ℓ i j hij hkℓ ↦ ?_⟩
  have h2 := hM.2.1 ℓ k i j hij hkℓ
  rw [mul_comm (q ⟨(i, j), hij⟩)] at h2
  rw [h2, (hM.1 k ℓ i j hij hkℓ).symm]

/-- Algebra homomorphisms preserve `IsSingleQCFMatrix`. -/
theorem IsSingleQCFMatrix.map {q : 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsSingleQCFMatrix q M) (φ : A →ₐ[𝕜] B) : IsSingleQCFMatrix q (M.map φ) :=
  ⟨fun k ℓ i j hij hkℓ ↦ by
    simpa only [Matrix.map_apply, ← map_mul] using congrArg φ (hM.1 k ℓ i j hij hkℓ),
   fun k ℓ i j hij hℓk ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using
      congrArg φ (hM.2.1 k ℓ i j hij hℓk),
   fun k i j hij ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using congrArg φ (hM.2.2 k i j hij)⟩

/-- Algebra homomorphisms preserve `IsQCFMatrix`. -/
theorem IsQCFMatrix.map {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (φ : A →ₐ[𝕜] B) : IsQCFMatrix q (M.map φ) :=
  ⟨fun k ℓ i j hij hkℓ ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using congrArg φ (hM.1 k ℓ i j hij hkℓ),
   fun k ℓ i j hij hℓk ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using
      congrArg φ (hM.2.1 k ℓ i j hij hℓk),
   fun k i j hij ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using congrArg φ (hM.2.2 k i j hij)⟩

/-- Algebra homomorphisms preserve `IsSingleQRQMatrix`. -/
theorem IsSingleQRQMatrix.map {q : 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsSingleQRQMatrix q M) (φ : A →ₐ[𝕜] B) : IsSingleQRQMatrix q (M.map φ) :=
  ⟨fun k i j hij ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using congrArg φ (hM.1 k i j hij),
   fun k ℓ i j hij hkℓ ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul, ← map_sub] using
      congrArg φ (hM.2 k ℓ i j hij hkℓ)⟩

/-- Algebra homomorphisms preserve `IsBiparamRQMatrix`. -/
theorem IsBiparamRQMatrix.map {p q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsBiparamRQMatrix p q M) (φ : A →ₐ[𝕜] B) : IsBiparamRQMatrix p q (M.map φ) :=
  ⟨fun k i j hij ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul] using congrArg φ (hM.1 k i j hij),
   fun k ℓ i j hij hkℓ ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_smul, ← map_sub] using
      congrArg φ (hM.2 k ℓ i j hij hkℓ)⟩

/-- Algebra homomorphisms preserve `IsQRQMatrix`. -/
theorem IsQRQMatrix.map {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQRQMatrix q M) (φ : A →ₐ[𝕜] B) : IsQRQMatrix q (M.map φ) :=
  IsBiparamRQMatrix.map hM φ

/-- Extracting a submatrix along order embeddings `ι₁` (columns) and `ι₂` (rows) pulls back
`IsBiparamRQMatrix` via `pullbackParam`. -/
theorem IsBiparamRQMatrix.submatrix_orderEmb {m : ℕ} {p q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsBiparamRQMatrix p q M) (ι₁ ι₂ : Fin m ↪o Fin n) :
    IsBiparamRQMatrix (pullbackParam ι₁ p) (pullbackParam ι₂ q) (M.submatrix ι₁ ι₂) :=
  ⟨fun k i j hij ↦ hM.1 (ι₁ k) (ι₂ i) (ι₂ j) (ι₂.strictMono hij),
   fun k ℓ i j hij hkℓ ↦ hM.2 (ι₁ k) (ι₁ ℓ) (ι₂ i) (ι₂ j) (ι₂.strictMono hij) (ι₁.strictMono hkℓ)⟩

/-- Extracting a principal submatrix along `ι : Fin m ↪o Fin n` pulls back `IsQRQMatrix`. -/
theorem IsQRQMatrix.submatrix_orderEmb {m : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (ι : Fin m ↪o Fin n) :
    IsQRQMatrix (pullbackParam ι q) (M.submatrix ι ι) :=
  IsBiparamRQMatrix.submatrix_orderEmb hM ι ι

/-- Extracting a principal submatrix along `ι : Fin m ↪o Fin n` pulls back `IsQCFMatrix`. -/
theorem IsQCFMatrix.submatrix_orderEmb {m : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQCFMatrix q M) (ι : Fin m ↪o Fin n) :
    IsQCFMatrix (pullbackParam ι q) (M.submatrix ι ι) :=
  ⟨fun k ℓ i j hij hkℓ ↦ hM.1 (ι k) (ι ℓ) (ι i) (ι j) (ι.strictMono hij) (ι.strictMono hkℓ),
   fun k ℓ i j hij hℓk ↦ hM.2.1 (ι k) (ι ℓ) (ι i) (ι j) (ι.strictMono hij) (ι.strictMono hℓk),
   fun k i j hij ↦ hM.2.2 (ι k) (ι i) (ι j) (ι.strictMono hij)⟩

end AlgPreds

/-- Over a field `𝕜` with `q ≠ 0`, `constParam n q`-CF matrices coincide with $q$-CF matrices. -/
theorem isQCFMatrix_constParam_iff {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : 𝕜} (hq : q ≠ 0) (M : Matrix (Fin n) (Fin n) A) :
    IsQCFMatrix (constParam n q) M ↔ IsSingleQCFMatrix q M := by
  simp only [isQCFMatrix_def, isSingleQCFMatrix_def, constParam_apply, ← sq]
  refine and_congr (forall₄_congr fun k ℓ i j ↦ forall₂_congr fun _ _ ↦ ?_) Iff.rfl
  exact ⟨fun h ↦ by simpa [inv_smul_smul₀ hq] using congrArg (q⁻¹ • ·) h,
    fun h ↦ congrArg (q • ·) h⟩

/-- Every Cartier–Foata matrix is a right-quantum matrix. -/
theorem IsCFMatrix.isRQMatrix {A : Type*} [Ring A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsCFMatrix M) : IsRQMatrix M :=
  (isQRQMatrix_oneParam_iff (𝕜 := ℤ) M).mp
    ((isQCFMatrix_oneParam_iff (𝕜 := ℤ) M).mpr hM).isQRQMatrix

/-- Ring and algebra homomorphisms preserve `IsCFMatrix`. -/
theorem IsCFMatrix.map {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) (φ : F) : IsCFMatrix (M.map φ) :=
  fun k ℓ i j hij ↦ by simpa only [Matrix.map_apply, ← map_mul] using congrArg φ (hM k ℓ i j hij)

/-- Ring and algebra homomorphisms preserve `IsRQMatrix`. -/
theorem IsRQMatrix.map {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsRQMatrix M) (φ : F) : IsRQMatrix (M.map φ) :=
  ⟨fun k i j hij ↦ by simpa only [Matrix.map_apply, ← map_mul] using congrArg φ (hM.1 k i j hij),
   fun k ℓ i j hij hkℓ ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_sub] using congrArg φ (hM.2 k ℓ i j hij hkℓ)⟩

/-- Ring and algebra homomorphisms preserve `IsARQMatrix`. -/
theorem IsARQMatrix.map {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsARQMatrix M) (φ : F) : IsARQMatrix (M.map φ) :=
  ⟨fun k i j hij ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_neg] using congrArg φ (hM.1 k i j hij),
   fun k ℓ i j hij hkℓ ↦ by
    simpa only [Matrix.map_apply, ← map_mul, ← map_add] using congrArg φ (hM.2 k ℓ i j hij hkℓ)⟩

end MatrixPredicates

/-! ### Universal quantum matrix algebras, two-sided ideals, and universal lifts -/

section UniversalAlgebras

/-- Free associative `𝕜`-algebra $\mathcal{F}_n = \mathbb{k}\langle a_{cr} : 1 \le c, r \le n
\rangle$ on $n \times n$ noncommuting matrix indeterminates. -/
abbrev FreeMatrixAlg (𝕜 : Type*) [CommSemiring 𝕜] (n : ℕ) := FreeAlgebra 𝕜 (Fin n × Fin n)

/-- Universal $n \times n$ generator matrix in `FreeMatrixAlg 𝕜 n`. -/
def freeGenMatrix (𝕜 : Type*) [CommSemiring 𝕜] (n : ℕ) :
    Matrix (Fin n) (Fin n) (FreeMatrixAlg 𝕜 n) := fun c r ↦ FreeAlgebra.ι 𝕜 (c, r)

lemma freeGenMatrix_def (𝕜 : Type*) [CommSemiring 𝕜] (n : ℕ) :
    freeGenMatrix 𝕜 n = fun c r ↦ FreeAlgebra.ι 𝕜 (c, r) := by rfl

@[simp] theorem freeGenMatrix_apply (𝕜 : Type*) [CommSemiring 𝕜] (n : ℕ) (c r : Fin n) :
    freeGenMatrix 𝕜 n c r = FreeAlgebra.ι 𝕜 (c, r) := by rfl

/-- Generating binary relation on `FreeMatrixAlg 𝕜 n` cutting out $\mathcal{A}_n^{\mathbf{q}}$. -/
inductive QCFRel (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    FreeMatrixAlg 𝕜 n → FreeMatrixAlg 𝕜 n → Prop
  | row_col_lt (k ℓ i j : Fin n) (hij : i < j) (hkℓ : k < ℓ) :
      QCFRel 𝕜 n q (q ⟨(k, ℓ), hkℓ⟩ • (freeGenMatrix 𝕜 n ℓ j * freeGenMatrix 𝕜 n k i))
        (q ⟨(i, j), hij⟩ • (freeGenMatrix 𝕜 n k i * freeGenMatrix 𝕜 n ℓ j))
  | row_lt_col_gt (k ℓ i j : Fin n) (hij : i < j) (hℓk : ℓ < k) :
      QCFRel 𝕜 n q (freeGenMatrix 𝕜 n ℓ j * freeGenMatrix 𝕜 n k i)
        ((q ⟨(i, j), hij⟩ * q ⟨(ℓ, k), hℓk⟩) • (freeGenMatrix 𝕜 n k i * freeGenMatrix 𝕜 n ℓ j))
  | same_col (k i j : Fin n) (hij : i < j) :
      QCFRel 𝕜 n q (freeGenMatrix 𝕜 n k j * freeGenMatrix 𝕜 n k i)
        (q ⟨(i, j), hij⟩ • (freeGenMatrix 𝕜 n k i * freeGenMatrix 𝕜 n k j))

/-- Generating binary relation on `FreeMatrixAlg 𝕜 n` cutting out $\mathcal{B}_n^{\mathbf{q}}$. -/
inductive QRQRel (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    FreeMatrixAlg 𝕜 n → FreeMatrixAlg 𝕜 n → Prop
  | same_col (k i j : Fin n) (hij : i < j) :
      QRQRel 𝕜 n q (freeGenMatrix 𝕜 n k j * freeGenMatrix 𝕜 n k i)
        (q ⟨(i, j), hij⟩ • (freeGenMatrix 𝕜 n k i * freeGenMatrix 𝕜 n k j))
  | cross_minor (k ℓ i j : Fin n) (hij : i < j) (hkℓ : k < ℓ) :
      QRQRel 𝕜 n q
        (freeGenMatrix 𝕜 n k j * freeGenMatrix 𝕜 n ℓ i -
          q ⟨(i, j), hij⟩ • (freeGenMatrix 𝕜 n k i * freeGenMatrix 𝕜 n ℓ j))
        ((q ⟨(k, ℓ), hkℓ⟩ * q ⟨(i, j), hij⟩) • (freeGenMatrix 𝕜 n ℓ i * freeGenMatrix 𝕜 n k j) -
          q ⟨(k, ℓ), hkℓ⟩ • (freeGenMatrix 𝕜 n ℓ j * freeGenMatrix 𝕜 n k i))

/-- Universal $\mathbf{q}$-Cartier–Foata quotient `𝕜`-algebra $\mathcal{A}_n^{\mathbf{q}}$. -/
abbrev QCFAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :=
  RingQuot (QCFRel 𝕜 n q)

/-- Universal $\mathbf{q}$-right-quantum quotient `𝕜`-algebra $\mathcal{B}_n^{\mathbf{q}}$. -/
abbrev QRQAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :=
  RingQuot (QRQRel 𝕜 n q)

/-- Universal single-parameter $q$-Cartier–Foata `𝕜`-algebra $\mathcal{A}_n^q$. -/
abbrev SingleQCFAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : 𝕜) :=
  QCFAlgebra 𝕜 n (constParam n q)

/-- Universal Cartier–Foata `𝕜`-algebra $\mathcal{A}_n^{\mathrm{cf}}$. -/
abbrev CFAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) := QCFAlgebra 𝕜 n (oneParam n)

/-- Universal single-parameter $q$-right-quantum `𝕜`-algebra $\mathcal{B}_n^q$. -/
abbrev SingleQRQAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : 𝕜) :=
  QRQAlgebra 𝕜 n (constParam n q)

/-- Universal right-quantum `𝕜`-algebra $\mathcal{B}_n$. -/
abbrev RQAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) := QRQAlgebra 𝕜 n (oneParam n)

/-- Universal antisymmetric right-quantum `𝕜`-algebra $\mathcal{B}_n^- = \mathcal{B}_n^{-1}$. -/
abbrev ARQAlgebra (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) := QRQAlgebra 𝕜 n (negOneParam n)

/-- Defining two-sided ideal $I_{\mathrm{cf}}^{\mathbf{q}} \subseteq \mathcal{F}_n$, realized as
the kernel of `RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q)`. -/
def qcfIdeal (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    TwoSidedIdeal (FreeMatrixAlg 𝕜 n) :=
  TwoSidedIdeal.ker (RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q))

lemma qcfIdeal_def (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    qcfIdeal 𝕜 n q = TwoSidedIdeal.ker (RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q)) := by rfl

/-- Two elements of `FreeMatrixAlg 𝕜 n` are equal in `QCFAlgebra 𝕜 n q` iff their difference lies
in `qcfIdeal 𝕜 n q`. -/
theorem sub_mem_qcfIdeal_iff {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    {u v : FreeMatrixAlg 𝕜 n} :
    u - v ∈ qcfIdeal 𝕜 n q ↔
      RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q) u = RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q) v := by
  rw [qcfIdeal_def, TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]

/-- Defining two-sided ideal $I_{\mathrm{rq}}^{\mathbf{q}} \subseteq \mathcal{F}_n$, realized as
the kernel of `RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q)`. -/
def qrqIdeal (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    TwoSidedIdeal (FreeMatrixAlg 𝕜 n) :=
  TwoSidedIdeal.ker (RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q))

lemma qrqIdeal_def (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    qrqIdeal 𝕜 n q = TwoSidedIdeal.ker (RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q)) := by rfl

/-- Two elements of `FreeMatrixAlg 𝕜 n` are equal in `QRQAlgebra 𝕜 n q` iff their difference lies
in `qrqIdeal 𝕜 n q`. -/
theorem sub_mem_qrqIdeal_iff {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    {u v : FreeMatrixAlg 𝕜 n} :
    u - v ∈ qrqIdeal 𝕜 n q ↔
      RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q) u = RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q) v := by
  rw [qrqIdeal_def, TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]

/-- Universal generator matrix in `QCFAlgebra 𝕜 n q`. -/
def qcfGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    Matrix (Fin n) (Fin n) (QCFAlgebra 𝕜 n q) :=
  (freeGenMatrix 𝕜 n).map (RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q))

lemma qcfGenMatrix_def (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    qcfGenMatrix 𝕜 n q = (freeGenMatrix 𝕜 n).map (RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q)) := by rfl

theorem qcfGenMatrix_apply (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜)
    (c r : Fin n) :
    qcfGenMatrix 𝕜 n q c r = RingQuot.mkAlgHom 𝕜 (QCFRel 𝕜 n q) (FreeAlgebra.ι 𝕜 (c, r)) := by rfl

/-- Universal generator matrix in `QRQAlgebra 𝕜 n q`. -/
def qrqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    Matrix (Fin n) (Fin n) (QRQAlgebra 𝕜 n q) :=
  (freeGenMatrix 𝕜 n).map (RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q))

lemma qrqGenMatrix_def (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    qrqGenMatrix 𝕜 n q = (freeGenMatrix 𝕜 n).map (RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q)) := by rfl

theorem qrqGenMatrix_apply (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜)
    (c r : Fin n) :
    qrqGenMatrix 𝕜 n q c r = RingQuot.mkAlgHom 𝕜 (QRQRel 𝕜 n q) (FreeAlgebra.ι 𝕜 (c, r)) := by rfl

/-- Universal generator matrix in `CFAlgebra 𝕜 n`. -/
abbrev cfGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) : Matrix (Fin n) (Fin n) (CFAlgebra 𝕜 n) :=
  qcfGenMatrix 𝕜 n (oneParam n)

/-- Universal generator matrix in `RQAlgebra 𝕜 n`. -/
abbrev rqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) : Matrix (Fin n) (Fin n) (RQAlgebra 𝕜 n) :=
  qrqGenMatrix 𝕜 n (oneParam n)

/-- Universal generator matrix in `ARQAlgebra 𝕜 n`. -/
abbrev arqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) : Matrix (Fin n) (Fin n) (ARQAlgebra 𝕜 n) :=
  qrqGenMatrix 𝕜 n (negOneParam n)

/-- The universal generator matrix `qcfGenMatrix 𝕜 n q` is a $\mathbf{q}$-CF matrix. -/
theorem isQCFMatrix_qcfGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    IsQCFMatrix q (qcfGenMatrix 𝕜 n q) :=
  ⟨fun k ℓ i j hij hkℓ ↦ by
    simpa only [qcfGenMatrix_apply, ← map_mul, ← map_smul, ← freeGenMatrix_apply] using
      RingQuot.mkAlgHom_rel 𝕜 (QCFRel.row_col_lt k ℓ i j hij hkℓ),
   fun k ℓ i j hij hℓk ↦ by
    simpa only [qcfGenMatrix_apply, ← map_mul, ← map_smul, ← freeGenMatrix_apply] using
      RingQuot.mkAlgHom_rel 𝕜 (QCFRel.row_lt_col_gt k ℓ i j hij hℓk),
   fun k i j hij ↦ by
    simpa only [qcfGenMatrix_apply, ← map_mul, ← map_smul, ← freeGenMatrix_apply] using
      RingQuot.mkAlgHom_rel 𝕜 (QCFRel.same_col k i j hij)⟩

/-- The universal generator matrix `cfGenMatrix 𝕜 n` is a Cartier–Foata matrix. -/
theorem isCFMatrix_cfGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    IsCFMatrix (cfGenMatrix 𝕜 n) :=
  (isQCFMatrix_oneParam_iff _).mp (isQCFMatrix_qcfGenMatrix 𝕜 n (oneParam n))

/-- The universal generator matrix `qrqGenMatrix 𝕜 n q` is a $\mathbf{q}$-RQ matrix. -/
theorem isQRQMatrix_qrqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    IsQRQMatrix q (qrqGenMatrix 𝕜 n q) :=
  ⟨fun k i j hij ↦ by
    simpa only [qrqGenMatrix_apply, ← map_mul, ← map_smul, ← freeGenMatrix_apply] using
      RingQuot.mkAlgHom_rel 𝕜 (QRQRel.same_col k i j hij),
   fun k ℓ i j hij hkℓ ↦ by
    simpa only [qrqGenMatrix_apply, ← map_mul, ← map_smul, ← map_sub, ← freeGenMatrix_apply] using
      RingQuot.mkAlgHom_rel 𝕜 (QRQRel.cross_minor k ℓ i j hij hkℓ)⟩

/-- The universal generator matrix `rqGenMatrix 𝕜 n` is a right-quantum matrix. -/
theorem isRQMatrix_rqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    IsRQMatrix (rqGenMatrix 𝕜 n) :=
  (isQRQMatrix_oneParam_iff _).mp (isQRQMatrix_qrqGenMatrix 𝕜 n (oneParam n))

/-- The universal generator matrix `arqGenMatrix 𝕜 n` is an antisymmetric right-quantum matrix. -/
theorem isARQMatrix_arqGenMatrix (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) :
    IsARQMatrix (arqGenMatrix 𝕜 n) :=
  (isQRQMatrix_negOneParam_iff _).mp (isQRQMatrix_qrqGenMatrix 𝕜 n (negOneParam n))

section Lifts

variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ} {q : StrictPair n → 𝕜}

/-- Universal `𝕜`-algebra homomorphism out of `QCFAlgebra 𝕜 n q` sending `qcfGenMatrix 𝕜 n q c r`
to `M c r` for any $\mathbf{q}$-CF matrix `M`. -/
def liftQCF (M : Matrix (Fin n) (Fin n) A) (hM : IsQCFMatrix q M) : QCFAlgebra 𝕜 n q →ₐ[𝕜] A :=
  RingQuot.liftAlgHom 𝕜
    ⟨FreeAlgebra.lift 𝕜 (fun cr : Fin n × Fin n ↦ M cr.1 cr.2), by
      rintro _ _ (⟨k, ℓ, i, j, hij, hkℓ⟩ | ⟨k, ℓ, i, j, hij, hℓk⟩ | ⟨k, i, j, hij⟩)
      · simpa [freeGenMatrix_apply] using hM.1 k ℓ i j hij hkℓ
      · simpa [freeGenMatrix_apply] using hM.2.1 k ℓ i j hij hℓk
      · simpa [freeGenMatrix_apply] using hM.2.2 k i j hij⟩

@[simp] theorem liftQCF_qcfGenMatrix (M : Matrix (Fin n) (Fin n) A) (hM : IsQCFMatrix q M)
    (c r : Fin n) : liftQCF M hM (qcfGenMatrix 𝕜 n q c r) = M c r := by
  simp [liftQCF, qcfGenMatrix_apply]

@[simp] theorem map_liftQCF_qcfGenMatrix (M : Matrix (Fin n) (Fin n) A) (hM : IsQCFMatrix q M) :
    (qcfGenMatrix 𝕜 n q).map (liftQCF M hM) = M := by ext c r; simp

/-- Universal `𝕜`-algebra homomorphism out of `QRQAlgebra 𝕜 n q` sending `qrqGenMatrix 𝕜 n q c r`
to `M c r` for any $\mathbf{q}$-RQ matrix `M`. -/
def liftQRQ (M : Matrix (Fin n) (Fin n) A) (hM : IsQRQMatrix q M) : QRQAlgebra 𝕜 n q →ₐ[𝕜] A :=
  RingQuot.liftAlgHom 𝕜
    ⟨FreeAlgebra.lift 𝕜 (fun cr : Fin n × Fin n ↦ M cr.1 cr.2), by
      rintro _ _ (⟨k, i, j, hij⟩ | ⟨k, ℓ, i, j, hij, hkℓ⟩)
      · simpa [freeGenMatrix_apply] using hM.1 k i j hij
      · simpa [freeGenMatrix_apply] using hM.2 k ℓ i j hij hkℓ⟩

@[simp] theorem liftQRQ_qrqGenMatrix (M : Matrix (Fin n) (Fin n) A) (hM : IsQRQMatrix q M)
    (c r : Fin n) : liftQRQ M hM (qrqGenMatrix 𝕜 n q c r) = M c r := by
  simp [liftQRQ, qrqGenMatrix_apply]

@[simp] theorem map_liftQRQ_qrqGenMatrix (M : Matrix (Fin n) (Fin n) A) (hM : IsQRQMatrix q M) :
    (qrqGenMatrix 𝕜 n q).map (liftQRQ M hM) = M := by ext c r; simp

end Lifts

end UniversalAlgebras

/-! ### Cayley determinants, Cayley permanent, and specializations -/

section Determinants

/-- Noncommutative Cayley (column) determinant
$\mathrm{Cdet}(M) = \sum_{\sigma \in S_n} \mathrm{sign}(\sigma)\, M_{1,\sigma(1)} \cdots
M_{n,\sigma(n)}$. -/
def cdet {A : Type*} [Ring A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun c ↦ M c (σ c)).prod

lemma cdet_def {A : Type*} [Ring A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    cdet M = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun c ↦ M c (σ c)).prod := by rfl

/-- Noncommutative Cayley (column) permanent
$\mathrm{Cper}(M) = \sum_{\sigma \in S_n} M_{1,\sigma(1)} \cdots M_{n,\sigma(n)}$. -/
def cper {A : Type*} [Semiring A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n), ((List.finRange n).map fun c ↦ M c (σ c)).prod

lemma cper_def {A : Type*} [Semiring A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    cper M = ∑ σ : Equiv.Perm (Fin n), ((List.finRange n).map fun c ↦ M c (σ c)).prod := by rfl

/-- Inversion-power expansion of the Cayley determinant:
$\mathrm{Cdet}(M) = \sum_{\sigma \in S_n} (-1)^{\mathrm{inv}(\sigma)} M_{1,\sigma(1)} \cdots
M_{n,\sigma(n)}$. -/
theorem cdet_eq_sum_neg_one_pow_inv {A : Type*} [Ring A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    cdet M = ∑ σ : Equiv.Perm (Fin n),
      ((-1 : ℤ) ^ (Finset.univ.inversions σ).card) •
        ((List.finRange n).map fun c ↦ M c (σ c)).prod := by
  rw [cdet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, Units.val_pow_eq_pow_val]; simp

/-- Ring and algebra homomorphisms commute with `cper`. -/
theorem map_cper {A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : φ (cper M) = cper (M.map φ) := by
  simp only [cper_def, map_sum, map_list_prod, List.map_map]; rfl

/-- Ring and algebra homomorphisms commute with `cdet`. -/
theorem map_cdet {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : φ (cdet M) = cdet (M.map φ) := by
  simp only [cdet_def, map_sum, map_zsmul, map_list_prod, List.map_map]; rfl

private lemma wordInvCount_ofFn_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn σ).wordInvCount = (Finset.univ.inversions σ).card := by
  let e : Fin (List.ofFn σ).length ≃ Fin n := finCongr (List.length_ofFn (f := σ))
  rw [List.wordInvCount_def]
  refine Finset.card_equiv (Equiv.prodCongr e e) fun ⟨i, j⟩ ↦ ?_
  simp only [List.mem_wordInversions, Finset.mem_inversions, Finset.mem_univ, true_and,
    Equiv.prodCongr_apply, List.get_ofFn, e]
  exact Iff.rfl

private lemma biwordProd_finRange_ofFn {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (σ : Equiv.Perm (Fin n)) :
    biwordProd M (List.finRange n) (List.ofFn σ) =
      ((List.finRange n).map fun c ↦ M c (σ c)).prod := by
  have hzip : ∀ l : List (Fin n), l.zip (l.map σ) = l.map fun c ↦ (c, σ c) := fun l ↦ by
    induction l with | nil => rfl | cons a l ih => simp [ih]
  rw [biwordProd_def, matrixWordProd_def, List.ofFn_eq_map, hzip, List.map_map]; rfl

section FieldDets

variable {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Ring B] [Algebra 𝕜 A] [Algebra 𝕜 B] {n : ℕ}

/-- Single-parameter $q$-Cayley determinant
$\mathrm{Cdet}_q(M) = \sum_{\sigma \in S_n} (-q)^{-\mathrm{inv}(\sigma)}\, M_{1,\sigma(1)}
\cdots M_{n,\sigma(n)}$. -/
def cdetSingle (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n),
    ((-q)⁻¹ ^ (Finset.univ.inversions σ).card) • ((List.finRange n).map fun c ↦ M c (σ c)).prod

lemma cdetSingle_def (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    cdetSingle q M = ∑ σ : Equiv.Perm (Fin n),
      ((-q)⁻¹ ^ (Finset.univ.inversions σ).card) •
        ((List.finRange n).map fun c ↦ M c (σ c)).prod := by rfl

/-- Multiparameter $\mathbf{q}$-Cayley determinant
$\mathrm{Cdet}_{\mathbf{q}}(M) = \sum_{\sigma \in S_n} \mathrm{sign}(\sigma)\,
\mathbf{q}^{-\mathrm{INV}(\sigma)}\, M_{1,\sigma(1)} \cdots M_{n,\sigma(n)}$. -/
def cdetQ (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) • (bqInvProd q (List.ofFn σ))⁻¹) •
      ((List.finRange n).map fun c ↦ M c (σ c)).prod

lemma cdetQ_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    cdetQ q M = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) • (bqInvProd q (List.ofFn σ))⁻¹) •
        ((List.finRange n).map fun c ↦ M c (σ c)).prod := by rfl

/-- Word-weight expansion of the $\mathbf{q}$-Cayley determinant in terms of `bqWordWeight`. -/
theorem cdetQ_eq_sum_bqWordWeight (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    cdetQ q M = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • bqWordWeight q M (List.finRange n) (List.ofFn σ) := by
  rw [cdetQ_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [bqWordWeight_def, bqInvProd_finRange, one_mul, biwordProd_finRange_ofFn,
    ← Int.cast_smul_eq_zsmul 𝕜, ← Int.cast_smul_eq_zsmul 𝕜, smul_assoc]

@[simp] theorem cdetQ_constParam (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    cdetQ (constParam n q) M = cdetSingle q M := by
  rw [cdetQ_def, cdetSingle_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [bqInvProd_constParam, wordInvCount_ofFn_perm, TauCeti.sign_eq_neg_one_pow_card_inversion,
    Units.val_pow_eq_pow_val, ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul]
  simp only [Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← inv_neg_one, ← inv_pow, ← mul_pow, ← mul_inv, neg_one_mul]

@[simp] theorem cdetSingle_one (M : Matrix (Fin n) (Fin n) A) :
    cdetSingle (1 : 𝕜) M = cdet M := by
  rw [cdetSingle_def, cdet_eq_sum_neg_one_pow_inv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [inv_neg_one, ← Int.cast_smul_eq_zsmul 𝕜]; simp

@[simp] theorem cdetQ_oneParam (M : Matrix (Fin n) (Fin n) A) :
    cdetQ (oneParam n : StrictPair n → 𝕜) M = cdet M := by
  rw [oneParam_def, cdetQ_constParam, cdetSingle_one]

/-- Evaluating `cdetSingle` at `q = -1` recovers the Cayley permanent `cper`. -/
theorem cper_eq_cdetSingle_neg_one (M : Matrix (Fin n) (Fin n) A) :
    cper M = cdetSingle (-1 : 𝕜) M := by simp [cper_def, cdetSingle_def]

/-- Evaluating `cdetQ` at `negOneParam n` recovers the Cayley permanent `cper`. -/
theorem cper_eq_cdetQ_negOneParam (M : Matrix (Fin n) (Fin n) A) :
    cper M = cdetQ (negOneParam n : StrictPair n → 𝕜) M := by
  rw [negOneParam_def, cdetQ_constParam, ← cper_eq_cdetSingle_neg_one]

/-- Algebra homomorphisms commute with `cdetSingle`. -/
theorem map_cdetSingle (φ : A →ₐ[𝕜] B) (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (cdetSingle q M) = cdetSingle q (M.map φ) := by
  simp only [cdetSingle_def, map_sum, map_smul, map_list_prod, List.map_map]; rfl

/-- Algebra homomorphisms commute with `cdetQ`. -/
theorem map_cdetQ (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (cdetQ q M) = cdetQ q (M.map φ) := by
  simp only [cdetQ_def, map_sum, map_smul, map_list_prod, List.map_map]; rfl

end FieldDets

end Determinants

/-! ### Equal-columns vanishing theorem and counterexample -/

section EqualColumns

private lemma sum_perm_pair_adj {M : Type*} [AddCommMonoid M] {d : ℕ} (c : Fin d)
    (f : Equiv.Perm (Fin (d + 1)) → M) :
    (∑ σ : Equiv.Perm (Fin (d + 1)), f σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ c.castSucc < σ c.succ),
        (f σ + f (σ * Equiv.swap c.castSucc c.succ)) := by
  set τ₀ : Equiv.Perm (Fin (d + 1)) := Equiv.swap c.castSucc c.succ
  set Spos := Finset.univ.filter fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ c.castSucc < σ c.succ
  set Sneg := Finset.univ.filter fun σ : Equiv.Perm (Fin (d + 1)) ↦ ¬ σ c.castSucc < σ c.succ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ c.castSucc < σ c.succ)]
  have hbij : ∑ π ∈ Sneg, f π = ∑ σ ∈ Spos, f (σ * τ₀) := by
    symm
    refine Finset.sum_nbij (· * τ₀) ?_ (fun _ _ _ _ hmul ↦ mul_right_cancel hmul) ?_ fun _ _ ↦ rfl
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [τ₀, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact asymm (Finset.mem_filter.mp hσ).2
    · intro π hπ
      have hlt : π c.succ < π c.castSucc := lt_of_le_of_ne
        (le_of_not_gt (Finset.mem_filter.mp hπ).2) (π.injective.ne c.castSucc_lt_succ.ne.symm)
      exact ⟨π * τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ₀, hlt]⟩, by simp [τ₀]⟩
  rw [hbij, ← Finset.sum_add_distrib]

private lemma prod_finRange_split_adj_pair {A : Type*} [Semiring A] {d : ℕ} (c : Fin d)
    (M N : Matrix (Fin (d + 1)) (Fin (d + 1)) A) (σ : Equiv.Perm (Fin (d + 1)))
    (hN : ∀ k : Fin (d + 1), k ≠ c.castSucc → k ≠ c.succ → ∀ r, N k r = M k r) :
    ∃ PL PR : A,
      ((List.finRange (d + 1)).map fun k ↦ M k (σ k)).prod =
        PL * (M c.castSucc (σ c.castSucc) * M c.succ (σ c.succ)) * PR ∧
      ((List.finRange (d + 1)).map fun k ↦ M k ((σ * Equiv.swap c.castSucc c.succ) k)).prod =
        PL * (M c.castSucc (σ c.succ) * M c.succ (σ c.castSucc)) * PR ∧
      ((List.finRange (d + 1)).map fun k ↦ N k (σ k)).prod =
        PL * (N c.castSucc (σ c.castSucc) * N c.succ (σ c.succ)) * PR ∧
      ((List.finRange (d + 1)).map fun k ↦ N k ((σ * Equiv.swap c.castSucc c.succ) k)).prod =
        PL * (N c.castSucc (σ c.succ) * N c.succ (σ c.castSucc)) * PR := by
  obtain ⟨u₀, v₀, hsplit, hu₀, hv₀⟩ := finRange_split_adj c
  let PL := (u₀.map fun k ↦ M k (σ k)).prod
  let PR := (v₀.map fun k ↦ M k (σ k)).prod
  have hgen : ∀ (P : Matrix (Fin (d + 1)) (Fin (d + 1)) A) (π : Equiv.Perm (Fin (d + 1))),
      (∀ k ∈ u₀, P k (π k) = M k (σ k)) → (∀ k ∈ v₀, P k (π k) = M k (σ k)) →
      ((List.finRange (d + 1)).map fun k ↦ P k (π k)).prod =
        PL * (P c.castSucc (π c.castSucc) * P c.succ (π c.succ)) * PR := by
    intro P π huP hvP
    rw [hsplit, List.map_append, List.prod_append, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, List.map_congr_left huP, List.map_congr_left hvP]
    simp only [PL, PR, mul_assoc]
  refine ⟨PL, PR, hgen M σ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), ?_,
    hgen N σ (fun k hk ↦ hN k (hu₀ k hk).1 (hu₀ k hk).2 _)
      (fun k hk ↦ hN k (hv₀ k hk).1 (hv₀ k hk).2 _), ?_⟩
  · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      hgen M (σ * Equiv.swap c.castSucc c.succ)
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hu₀ k hk).1 (hu₀ k hk).2])
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hv₀ k hk).1 (hv₀ k hk).2])
  · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      hgen N (σ * Equiv.swap c.castSucc c.succ)
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hu₀ k hk).1 (hu₀ k hk).2,
          hN k (hu₀ k hk).1 (hu₀ k hk).2])
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hv₀ k hk).1 (hv₀ k hk).2,
          hN k (hv₀ k hk).1 (hv₀ k hk).2])

/-- Updated column parameter array after swapping adjacent columns `c.castSucc` and `c.succ`. -/
def swapAdjParam {R : Type*} [Inv R] {d : ℕ} (c : Fin d)
    (p : StrictPair (d + 1) → R) : StrictPair (d + 1) → R := fun kl ↦
  if h : Equiv.swap c.castSucc c.succ kl.1.1 < Equiv.swap c.castSucc c.succ kl.1.2 then
    p ⟨(Equiv.swap c.castSucc c.succ kl.1.1, Equiv.swap c.castSucc c.succ kl.1.2), h⟩
  else (p ⟨(c.castSucc, c.succ), c.castSucc_lt_succ⟩)⁻¹

/-- `swapAdjParam` preserves everywhere-nonvanishing of parameters over a group with zero. -/
theorem NonzeroParam.swapAdjParam {𝕜 : Type*} [GroupWithZero 𝕜] {d : ℕ}
    {p : StrictPair (d + 1) → 𝕜} (hp : NonzeroParam p) (c : Fin d) :
    NonzeroParam (Papers.arxiv_2607_13186.swapAdjParam c p) := fun _ ↦ by
  simp only [Papers.arxiv_2607_13186.swapAdjParam]; split_ifs; exacts [hp _, inv_ne_zero (hp _)]

private lemma eq_castSucc_succ_of_not_swap_lt {d : ℕ} (c : Fin d) {k ℓ : Fin (d + 1)}
    (hkℓ : k < ℓ) (hnot : ¬ Equiv.swap c.castSucc c.succ k < Equiv.swap c.castSucc c.succ ℓ) :
    k = c.castSucc ∧ ℓ = c.succ := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at hnot
  split_ifs at hnot <;> simp_all [Fin.ext_iff, Fin.lt_def] <;> omega

section FieldEqualCols

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- If adjacent columns `c.castSucc` and `c.succ` of `M` are equal and column `c.castSucc`
satisfies single-column $\mathbf{q}$-commutation with everywhere-nonzero `q`, then
`cdetQ q M = 0`. -/
theorem cdetQ_eq_zero_of_adj_equal_cols {d : ℕ} {q : StrictPair (d + 1) → 𝕜}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) A} (c : Fin d)
    (hcol : ∀ i j : Fin (d + 1), (hij : i < j) →
      M c.castSucc j * M c.castSucc i = q ⟨(i, j), hij⟩ • (M c.castSucc i * M c.castSucc j))
    (hq : NonzeroParam q) (heq : ∀ r : Fin (d + 1), M c.castSucc r = M c.succ r) :
    cdetQ q M = 0 := by
  rw [cdetQ_def, sum_perm_pair_adj c]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hlt : σ c.castSucc < σ c.succ := (Finset.mem_filter.mp hσ).2
  obtain ⟨PL, PR, hMσ, hMστ, -, -⟩ := prod_finRange_split_adj_pair c M M σ (fun _ _ _ _ ↦ rfl)
  have hsign : Equiv.Perm.sign (σ * Equiv.swap c.castSucc c.succ) = -Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap c.castSucc_lt_succ.ne, mul_neg_one]
  rw [hMσ, hMστ, hsign, bqInvProd_ofFn_perm_mul_swap_succ q σ c hlt, mul_inv, Units.val_neg,
    neg_smul, ← heq (σ c.succ), ← heq (σ c.castSucc), hcol _ _ hlt, mul_smul_comm, smul_mul_assoc,
    smul_smul]
  have hcancel :
      (-((Equiv.Perm.sign σ : ℤ) •
        ((q ⟨(σ c.castSucc, σ c.succ), hlt⟩)⁻¹ * (bqInvProd q (List.ofFn σ))⁻¹))) *
        q ⟨(σ c.castSucc, σ c.succ), hlt⟩ =
      -((Equiv.Perm.sign σ : ℤ) • (bqInvProd q (List.ofFn σ))⁻¹) := by
    rw [← Int.cast_smul_eq_zsmul 𝕜, ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, smul_eq_mul,
      neg_mul, mul_assoc, mul_right_comm _ _ (q _), inv_mul_cancel₀ (hq _), one_mul]
  rw [hcancel, neg_smul, add_neg_cancel]

private lemma biparam_adj_pair_eq {p₀ q₀ : 𝕜} (hp₀ : p₀ ≠ 0) (hq₀ : q₀ ≠ 0) (w₀ : 𝕜)
    (PL PR a0 a1 b0 b1 : A)
    (hrel : a1 * b0 - q₀ • (a0 * b1) = (p₀ * q₀) • (b0 * a1) - p₀ • (b1 * a0)) :
    w₀ • (PL * (b0 * a1) * PR) + (-(q₀⁻¹ * w₀)) • (PL * (b1 * a0) * PR) =
      (-p₀⁻¹) • (w₀ • (PL * (a0 * b1) * PR) + (-(q₀⁻¹ * w₀)) • (PL * (a1 * b0) * PR)) := by
  have hmid : q₀ • (b0 * a1) - b1 * a0 = p₀⁻¹ • (a1 * b0 - q₀ • (a0 * b1)) := by
    have h1 : p₀ • (q₀ • (b0 * a1) - b1 * a0) = a1 * b0 - q₀ • (a0 * b1) := by
      simpa only [smul_sub, smul_smul] using hrel.symm
    simpa only [inv_smul_smul₀ hp₀] using congrArg (p₀⁻¹ • ·) h1
  have hq_inv : q₀⁻¹ * w₀ * q₀ = w₀ := by rw [mul_right_comm, inv_mul_cancel₀ hq₀, one_mul]
  have hlhs : w₀ • (PL * (b0 * a1) * PR) + (-(q₀⁻¹ * w₀)) • (PL * (b1 * a0) * PR) =
      (q₀⁻¹ * w₀) • (PL * (q₀ • (b0 * a1) - b1 * a0) * PR) := by
    rw [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hq_inv,
      sub_eq_add_neg, ← neg_smul]
  have hq_neg : -(q₀⁻¹ * w₀) * q₀ = -w₀ := by rw [neg_mul, hq_inv]
  have hrhs : w₀ • (PL * (a0 * b1) * PR) + (-(q₀⁻¹ * w₀)) • (PL * (a1 * b0) * PR) =
      (-(q₀⁻¹ * w₀)) • (PL * (a1 * b0 - q₀ • (a0 * b1)) * PR) := by
    rw [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hq_neg,
      neg_smul w₀, sub_neg_eq_add, add_comm]
  rw [hlhs, hrhs, hmid, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  congr 1; ring

/-- Swapping adjacent columns `c.castSucc` and `c.succ` in a biparameter
$(\mathbf{p},\mathbf{q})$-RQ matrix produces a `(swapAdjParam c p, q)`-RQ matrix and multiplies
`cdetQ q` by `-(p ⟨(c.castSucc, c.succ), c.castSucc_lt_succ⟩)⁻¹`. -/
theorem cdetQ_swap_adj_cols_of_biparam {d : ℕ} {p q : StrictPair (d + 1) → 𝕜}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) A} (c : Fin d)
    (hM : IsBiparamRQMatrix p q M) (hp : NonzeroParam p) (hq : NonzeroParam q) :
    IsBiparamRQMatrix (swapAdjParam c p) q (M.submatrix (Equiv.swap c.castSucc c.succ) id) ∧
    cdetQ q (M.submatrix (Equiv.swap c.castSucc c.succ) id) =
      -(p ⟨(c.castSucc, c.succ), c.castSucc_lt_succ⟩)⁻¹ • cdetQ q M := by
  let p₀ : 𝕜 := p ⟨(c.castSucc, c.succ), c.castSucc_lt_succ⟩
  have hp₀ : p₀ ≠ 0 := hp _
  refine ⟨⟨fun k i j hij ↦ hM.1 (Equiv.swap c.castSucc c.succ k) i j hij,
      fun k ℓ i j hij hkℓ ↦ ?_⟩, ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq, swapAdjParam]
    split_ifs with hτ
    · exact hM.2 _ _ i j hij hτ
    · obtain ⟨rfl, rfl⟩ := eq_castSucc_succ_of_not_swap_lt c hkℓ hτ
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hrel := hM.2 c.castSucc c.succ i j hij c.castSucc_lt_succ
      have hsub : p₀ • (M c.succ j * M c.castSucc i -
            q ⟨(i, j), hij⟩ • (M c.succ i * M c.castSucc j)) =
          q ⟨(i, j), hij⟩ • (M c.castSucc i * M c.succ j) - M c.castSucc j * M c.succ i := by
        rw [smul_sub, smul_smul, ← neg_sub (M c.castSucc j * M c.succ i), hrel, neg_sub]
      have hinv := congrArg (p₀⁻¹ • ·) hsub
      rw [inv_smul_smul₀ hp₀, smul_sub, smul_smul] at hinv
      exact hinv
  · rw [cdetQ_def, cdetQ_def, sum_perm_pair_adj c, sum_perm_pair_adj c, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hlt : σ c.castSucc < σ c.succ := (Finset.mem_filter.mp hσ).2
    obtain ⟨PL, PR, hMσ, hMστ, hNσ, hNστ⟩ :=
      prod_finRange_split_adj_pair c M (M.submatrix (Equiv.swap c.castSucc c.succ) id) σ
        fun k hk1 hk2 r ↦ by simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    let q₀ : 𝕜 := q ⟨(σ c.castSucc, σ c.succ), hlt⟩
    let w₀ : 𝕜 := (Equiv.Perm.sign σ : ℤ) • (bqInvProd q (List.ofFn σ))⁻¹
    have hsign : Equiv.Perm.sign (σ * Equiv.swap c.castSucc c.succ) = -Equiv.Perm.sign σ := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap c.castSucc_lt_succ.ne, mul_neg_one]
    have hcoeff : ((Equiv.Perm.sign (σ * Equiv.swap c.castSucc c.succ) : ℤ) •
        (bqInvProd q (List.ofFn (σ * Equiv.swap c.castSucc c.succ)))⁻¹) = -(q₀⁻¹ * w₀) := by
      rw [hsign, bqInvProd_ofFn_perm_mul_swap_succ q σ c hlt, mul_inv, Units.val_neg, neg_smul]
      dsimp only [w₀, q₀]
      rw [← Int.cast_smul_eq_zsmul 𝕜, ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, smul_eq_mul]; ring
    have hsub0 : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.castSucc r = M c.succ r :=
      fun _ ↦ by rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_left]
    have hsub1 : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.succ r = M c.castSucc r :=
      fun _ ↦ by rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right]
    rw [hMσ, hMστ, hNσ, hNστ, hcoeff, hsub0, hsub0, hsub1, hsub1]
    exact biparam_adj_pair_eq hp₀ (hq _) w₀ PL PR _ _ _ _
      (hM.2 c.castSucc c.succ _ _ hlt c.castSucc_lt_succ)

/-- Biparameter equal-columns theorem: if `M` is a $(\mathbf{p},\mathbf{q})$-RQ matrix with
everywhere-nonzero `p` and `q` and two distinct equal columns `c₁ ≠ c₂`, then `cdetQ q M = 0`. -/
theorem cdetQ_eq_zero_of_biparam_equal_cols {n : ℕ} {p q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsBiparamRQMatrix p q M) (hp : NonzeroParam p)
    (hq : NonzeroParam q) {c₁ c₂ : Fin n} (hc : c₁ ≠ c₂) (heq : ∀ r : Fin n, M c₁ r = M c₂ r) :
    cdetQ q M = 0 := by
  suffices hlt : ∀ (δ : ℕ) {p : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
      {c₁ c₂ : Fin n}, IsBiparamRQMatrix p q M → NonzeroParam p → c₁ < c₂ →
      c₂.val - c₁.val = δ → (∀ r : Fin n, M c₁ r = M c₂ r) → cdetQ q M = 0 by
    exact (lt_or_gt_of_ne hc).elim (fun h ↦ hlt _ hM hp h rfl heq)
      fun h ↦ hlt _ hM hp h rfl fun r ↦ (heq r).symm
  intro δ; induction δ with
  | zero => intro _ _ _ _ _ _ hlt hδ _; omega
  | succ k ih =>
    intro p M c₁ c₂ hM hp hlt hδ heq
    rcases n with _ | d
    · exact Fin.elim0 c₁
    let c : Fin d := ⟨c₁.val, by omega⟩
    have hc_cast : c.castSucc = c₁ := Fin.ext rfl
    rcases eq_or_ne k 0 with rfl | hk
    · have hc_succ : c.succ = c₂ := Fin.ext (by simp [c]; omega)
      exact cdetQ_eq_zero_of_adj_equal_cols c (hM.1 c.castSucc) hq fun r ↦ by
        rw [hc_cast, hc_succ, heq r]
    · have hc_succ_lt : c.succ < c₂ := Fin.mk_lt_mk.mpr (by omega)
      have hc₂_ne₁ : c₂ ≠ c.castSucc := Fin.ne_of_val_ne (by simp [c]; omega)
      obtain ⟨hM', hdet⟩ := cdetQ_swap_adj_cols_of_biparam c hM hp hq
      have heq' : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.succ r =
          M.submatrix (Equiv.swap c.castSucc c.succ) id c₂ r := fun r ↦ by
        simp only [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hc₂_ne₁ hc_succ_lt.ne.symm]
        rw [hc_cast, heq r]
      have hzero := ih hM' (hp.swapAdjParam c) hc_succ_lt (by simp [c]; omega) heq'
      let s₀ : 𝕜 := -(p ⟨(c.castSucc, c.succ), c.castSucc_lt_succ⟩)⁻¹
      have hs₀ : s₀ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hp _))
      simpa only [s₀, inv_smul_smul₀ hs₀, smul_zero] using
        congrArg (s₀⁻¹ • ·) (hdet.symm.trans hzero)

/-- Multiparameter equal-columns theorem: if `M` is a $\mathbf{q}$-RQ matrix with
everywhere-nonzero `q` and two distinct equal columns, then `cdetQ q M = 0`. -/
theorem cdetQ_eq_zero_of_equal_cols {n : ℕ} {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQRQMatrix q M) (hq : NonzeroParam q) {c₁ c₂ : Fin n} (hc : c₁ ≠ c₂)
    (heq : ∀ r : Fin n, M c₁ r = M c₂ r) : cdetQ q M = 0 :=
  cdetQ_eq_zero_of_biparam_equal_cols hM hq hq hc heq

end FieldEqualCols

section RingEqualCols

variable {A : Type*} [Ring A]

private lemma cdet_eq_zero_of_adj_equal_cols {d : ℕ} {M : Matrix (Fin (d + 1)) (Fin (d + 1)) A}
    (c : Fin d) (hcol : ∀ i j : Fin (d + 1), i < j →
      M c.castSucc j * M c.castSucc i = M c.castSucc i * M c.castSucc j)
    (heq : ∀ r : Fin (d + 1), M c.castSucc r = M c.succ r) : cdet M = 0 := by
  rw [cdet_def, sum_perm_pair_adj c]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hlt : σ c.castSucc < σ c.succ := (Finset.mem_filter.mp hσ).2
  obtain ⟨PL, PR, hMσ, hMστ, -, -⟩ := prod_finRange_split_adj_pair c M M σ (fun _ _ _ _ ↦ rfl)
  have hsign : Equiv.Perm.sign (σ * Equiv.swap c.castSucc c.succ) = -Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap c.castSucc_lt_succ.ne, mul_neg_one]
  rw [hMσ, hMστ, hsign, Units.val_neg, neg_smul, ← heq (σ c.succ), ← heq (σ c.castSucc),
    hcol _ _ hlt, add_neg_cancel]

private lemma rq_adj_pair_eq (s : ℤ) (PL PR a0 a1 b0 b1 : A)
    (hrel : a0 * b1 - a1 * b0 = b1 * a0 - b0 * a1) :
    s • (PL * (b0 * a1) * PR) + (-s) • (PL * (b1 * a0) * PR) =
      -(s • (PL * (a0 * b1) * PR) + (-s) • (PL * (a1 * b0) * PR)) := by
  have hrel' : b0 * a1 - b1 * a0 = a1 * b0 - a0 * b1 := by
    simpa only [neg_sub] using congrArg Neg.neg hrel.symm
  rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← smul_sub, ← smul_sub, ← smul_neg,
    neg_sub, ← sub_mul, ← mul_sub, ← sub_mul, ← mul_sub, hrel']

private lemma cdet_swap_adj_cols {d : ℕ} {M : Matrix (Fin (d + 1)) (Fin (d + 1)) A} (c : Fin d)
    (hM : IsRQMatrix M) :
    IsRQMatrix (M.submatrix (Equiv.swap c.castSucc c.succ) id) ∧
    cdet (M.submatrix (Equiv.swap c.castSucc c.succ) id) = -cdet M := by
  refine ⟨⟨fun k i j hij ↦ hM.1 (Equiv.swap c.castSucc c.succ k) i j hij,
      fun k ℓ i j hij hkℓ ↦ ?_⟩, ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq]
    by_cases hτ : Equiv.swap c.castSucc c.succ k < Equiv.swap c.castSucc c.succ ℓ
    · exact hM.2 _ _ i j hij hτ
    · obtain ⟨rfl, rfl⟩ := eq_castSucc_succ_of_not_swap_lt c hkℓ hτ
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      simpa only [neg_sub] using
        congrArg Neg.neg (hM.2 c.castSucc c.succ i j hij c.castSucc_lt_succ).symm
  · rw [cdet_def, cdet_def, sum_perm_pair_adj c, sum_perm_pair_adj c, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hlt : σ c.castSucc < σ c.succ := (Finset.mem_filter.mp hσ).2
    obtain ⟨PL, PR, hMσ, hMστ, hNσ, hNστ⟩ :=
      prod_finRange_split_adj_pair c M (M.submatrix (Equiv.swap c.castSucc c.succ) id) σ
        fun k hk1 hk2 r ↦ by simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    have hsign : Equiv.Perm.sign (σ * Equiv.swap c.castSucc c.succ) = -Equiv.Perm.sign σ := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap c.castSucc_lt_succ.ne, mul_neg_one]
    have hsub0 : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.castSucc r = M c.succ r :=
      fun _ ↦ by rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_left]
    have hsub1 : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.succ r = M c.castSucc r :=
      fun _ ↦ by rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right]
    rw [hMσ, hMστ, hNσ, hNστ, hsub0, hsub0, hsub1, hsub1, hsign, Units.val_neg]
    exact rq_adj_pair_eq (Equiv.Perm.sign σ : ℤ) PL PR _ _ _ _
      (hM.2 c.castSucc c.succ _ _ hlt c.castSucc_lt_succ)

/-- Equal-columns theorem for right-quantum matrices over an arbitrary ring `A`: if `M` is an RQ
matrix with two distinct equal columns `c₁ ≠ c₂`, then `cdet M = 0`. -/
theorem cdet_eq_zero_of_equal_cols {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) {c₁ c₂ : Fin n} (hc : c₁ ≠ c₂) (heq : ∀ r : Fin n, M c₁ r = M c₂ r) :
    cdet M = 0 := by
  suffices hlt : ∀ (δ : ℕ) {M : Matrix (Fin n) (Fin n) A} {c₁ c₂ : Fin n},
      IsRQMatrix M → c₁ < c₂ → c₂.val - c₁.val = δ → (∀ r, M c₁ r = M c₂ r) → cdet M = 0 by
    exact (lt_or_gt_of_ne hc).elim (fun h ↦ hlt _ hM h rfl heq)
      fun h ↦ hlt _ hM h rfl fun r ↦ (heq r).symm
  intro δ; induction δ with
  | zero => intro _ _ _ _ hlt hδ _; omega
  | succ k ih =>
    intro M c₁ c₂ hM hlt hδ heq
    rcases n with _ | d
    · exact Fin.elim0 c₁
    let c : Fin d := ⟨c₁.val, by omega⟩
    have hc_cast : c.castSucc = c₁ := Fin.ext rfl
    rcases eq_or_ne k 0 with rfl | hk
    · have hc_succ : c.succ = c₂ := Fin.ext (by simp [c]; omega)
      exact cdet_eq_zero_of_adj_equal_cols c (hM.1 c.castSucc) fun r ↦ by
        rw [hc_cast, hc_succ, heq r]
    · have hc_succ_lt : c.succ < c₂ := Fin.mk_lt_mk.mpr (by omega)
      have hc₂_ne₁ : c₂ ≠ c.castSucc := Fin.ne_of_val_ne (by simp [c]; omega)
      obtain ⟨hM', hdet⟩ := cdet_swap_adj_cols c hM
      have heq' : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.succ r =
          M.submatrix (Equiv.swap c.castSucc c.succ) id c₂ r := fun r ↦ by
        simp only [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hc₂_ne₁ hc_succ_lt.ne.symm]
        rw [hc_cast, heq r]
      have hzero := ih hM' hc_succ_lt (by simp [c]; omega) heq'
      rwa [hdet, neg_eq_zero] at hzero

private lemma cdet_fin2 (M : Matrix (Fin 2) (Fin 2) A) :
    cdet M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; fin_cases σ <;> decide
  rw [cdet_def, huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    (by decide : List.finRange 2 = [0, 1]), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp [sub_eq_add_neg]

end RingEqualCols

/-- Over any field `𝕜` and any parameter `q : 𝕜` with `q ≠ 0` and `q ≠ 1`, there exists a
$2 \times 2$ `constParam 2 q`-RQ matrix `Q` in `QRQAlgebra 𝕜 2 (constParam 2 q)` with two equal
columns satisfying `cdetQ (constParam 2 q) Q = 0` while `cdet Q ≠ 0`. -/
theorem exists_qrqMatrix_equal_cols_cdet_ne_zero {𝕜 : Type*} [Field 𝕜] {q : 𝕜}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) (QRQAlgebra 𝕜 2 (constParam 2 q)),
      IsQRQMatrix (constParam 2 q) Q ∧ (∀ r : Fin 2, Q 0 r = Q 1 r) ∧
      cdetQ (constParam 2 q) Q = 0 ∧ cdet Q ≠ 0 := by
  let Q : Matrix (Fin 2) (Fin 2) (QRQAlgebra 𝕜 2 (constParam 2 q)) :=
    Matrix.of fun _ r ↦ qrqGenMatrix 𝕜 2 (constParam 2 q) 0 r
  have hgen := isQRQMatrix_qrqGenMatrix 𝕜 2 (constParam 2 q)
  have hQ : IsQRQMatrix (constParam 2 q) Q := by
    refine ⟨fun _ i j hij ↦ hgen.1 0 i j hij, fun _ _ i j hij _ ↦ ?_⟩
    have h1 := hgen.1 0 i j hij
    simp only [constParam_apply] at h1 ⊢
    simp only [Q, Matrix.of_apply, h1, sub_self, smul_smul]
  have heq : ∀ r : Fin 2, Q 0 r = Q 1 r := fun _ ↦ rfl
  have hcdetQ : cdetQ (constParam 2 q) Q = 0 :=
    cdetQ_eq_zero_of_equal_cols hQ (nonzeroParam_constParam 2 hq0) (by decide) heq
  refine ⟨Q, hQ, heq, hcdetQ, ?_⟩
  let E01 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0
  let Dq : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun u v ↦ if u = 0 ∧ v = 0 then q else if u = 1 ∧ v = 1 then 1 else 0
  let N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) 𝕜) :=
    Matrix.of fun _ r ↦ if r = 0 then E01 else Dq
  have hDE : Dq * E01 = q • E01 := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [Dq, E01, Matrix.mul_apply]
  have hED : E01 * Dq = E01 := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [Dq, E01, Matrix.mul_apply]
  have hNcol : ∀ i j : Fin 2, (hij : i < j) →
      N 0 j * N 0 i = constParam 2 q ⟨(i, j), hij⟩ • (N 0 i * N 0 j) := by
    intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩
    simp [N, hDE, hED]
  have hN : IsQRQMatrix (constParam 2 q) N := by
    refine ⟨fun _ i j hij ↦ hNcol i j hij, fun _ _ i j hij _ ↦ ?_⟩
    have h1 := hNcol i j hij
    simp only [constParam_apply, N, Matrix.of_apply] at h1 ⊢
    rw [h1, sub_self, smul_smul, sub_self]
  let φ : QRQAlgebra 𝕜 2 (constParam 2 q) →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 := liftQRQ N hN
  intro hzero
  have hcdet : cdet (Q.map φ) = 0 := by rw [← map_cdet, hzero, map_zero]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hQ0 : (Q.map φ) 0 0 = E01 := by simp [Q, φ, N]
  have hQ1 : (Q.map φ) 0 1 = Dq := by simp [Q, φ, N, h10]
  have hQ2 : (Q.map φ) 1 0 = E01 := by simp [Q, φ, N]
  have hQ3 : (Q.map φ) 1 1 = Dq := by simp [Q, φ, N, h10]
  rw [cdet_fin2, hQ0, hQ1, hQ2, hQ3, hED, hDE] at hcdet
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) hcdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, E01, Matrix.of_apply,
    and_self, ↓reduceIte, smul_eq_mul, mul_one] at hentry
  exact sub_ne_zero.mpr hq1.symm hentry

/-- Concrete specialization over `ℚ` at `q = 2` witnessing a $2 \times 2$ $2$-RQ matrix `Q` in
`QRQAlgebra ℚ 2 (constParam 2 2)` with equal columns, `cdetQ (constParam 2 2) Q = 0`, and
`cdet Q ≠ 0`. -/
theorem exists_qrqMatrix_equal_cols_cdet_ne_zero_rat :
    ∃ Q : Matrix (Fin 2) (Fin 2) (QRQAlgebra ℚ 2 (constParam 2 (2 : ℚ))),
      IsQRQMatrix (constParam 2 (2 : ℚ)) Q ∧ (∀ r : Fin 2, Q 0 r = Q 1 r) ∧
      cdetQ (constParam 2 (2 : ℚ)) Q = 0 ∧ cdet Q ≠ 0 :=
  exists_qrqMatrix_equal_cols_cdet_ne_zero (by norm_num) (by norm_num)

end EqualColumns

end Papers.arxiv_2607_13186
