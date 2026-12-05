module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyrière, "Fast tensor transforms
   and ring-valued orthogonal matrices: an application to cryptography", arXiv:2609.14782,
   https://arxiv.org/abs/2609.14782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Fast Tensor Product

This module formalizes the Fast Tensor Product (FTP) algorithm for applying the tensor product
$R_1 \otimes R_2 \otimes \cdots \otimes R_n$ of $n$ square $q \times q$ matrices over a
commutative semiring $R$ to a vector indexed by words of length $n$ over $\mathrm{Fin}\ q$,
together with orthogonal-group preservation over commutative rings and exact arithmetic operation
counts.

## Main declarations

* `Matrix.ofWord`, `Matrix.toWord`, `Matrix.wordIndexEquiv`, `Matrix.ofWord_reverse`:
  bijection between length-$n$ words over `Fin q` and multi-indices `Fin n → Fin q`.
* `Matrix.tensorProductMatrix`, `Matrix.tensorProductMatrix_mul`,
  `Matrix.tensorProductMatrix_mulVec_eq_multilinearContract`,
  `Matrix.tensorProductMatrix_const`, `Matrix.tensorProductMatrix_finTwo_eq_reindex_kronecker`,
  `Matrix.tensorProductMatrix_mem_orthogonalGroup`,
  `Matrix.tensorProductMatrix_transpose_mulVec_mulVec`,
  `Matrix.tensorProductMatrix_mulVec_transpose_mulVec`: $n$-factor matrix tensor product,
  bridges to `Matrix.multilinearContract`, `Matrix.kroneckerPower`, and `⊗ₖ`, and orthogonal-group
  invariance.
* `Matrix.wordPrefixWeight`, `Matrix.wordPrefixWeight_succ_snoc`,
  `Matrix.wordPrefixWeight_self`: partial prefix products $\prod_{j=1}^m R_{j, v_j, w_j}$.
* `Matrix.ftpInsertHead`, `Matrix.fastTensorStep`, `Matrix.fastTensorSeq`,
  `Matrix.fastTensorSeq_step_ofWord`, `Matrix.fastTensorSeq_eq_sum_wordPrefixWeight`,
  `Matrix.fastTensorSeq_reverse`, `Matrix.fastTensorSeq_ofWord_reverse`,
  `Matrix.fastTensorSeq_reverse_eq_multilinearContract`,
  `Matrix.fastTensorSeq_transpose_reverse_eq_self`: FTP stage recurrence, prefix-expansion
  invariant for $0 \le m \le n$, final evaluation theorem, and orthogonal decryption.
* `Matrix.ftpMulCount`, `Matrix.ftpAddCount`, `Matrix.naiveMulCount`, `Matrix.naiveAddCount`,
  `Matrix.sum_stage_ftpMulCount`, `Matrix.sum_stage_ftpAddCount`,
  `Matrix.naiveMulCount_eq_card_mul`, `Matrix.naiveAddCount_eq_card_mul`,
  `Matrix.ftpMulCount_le_naiveMulCount`, `Matrix.ftpMulCount_lt_naiveMulCount`,
  `Matrix.paper_ftpMulCount_ne_true`, `Matrix.ftpMulCount_two_two_counterexample`,
  `Matrix.ftpMulCount_four_two_counterexample`, `Matrix.ftpMulCount_four_three_counterexample`:
  exact FTP vs. naive arithmetic counts and resolution of the stated multiplication complexity.

## Source correspondence

Formalizes Section 2 (`Fast Tensor Product`, lines 100–181) and the FTP complexity claims
(Abstract lines 64–65, 74–75; Section 4.1 lines 357–359) of Jacques Peyrière,
*Fast Tensor Transforms and Ring-Valued Orthogonal Matrices: An Application to Cryptography*
(`tensors_cryptosystem.tex`):
* Word indexing and tensor matrix (`R₁ ⊗ ⋯ ⊗ R_n`): `Matrix.ofWord`, `Matrix.toWord`,
  `Matrix.wordIndexEquiv`, `Matrix.tensorProductMatrix`, `Matrix.wordPrefixWeight`.
* Fast Tensor Product lemma and formula `\eqref{f1}`: `Matrix.fastTensorSeq`,
  `Matrix.fastTensorSeq_step_ofWord`, `Matrix.fastTensorSeq_eq_sum_wordPrefixWeight`,
  `Matrix.fastTensorSeq_ofWord_reverse`, `Matrix.fastTensorSeq_reverse`.

-/

public section

namespace Papers.arxiv_2609_14782

open Matrix

/-! ### 1. Words over `Fin q` and multi-index equivalence -/

section Words

/-- Converts a list `w : List (Fin q)` of length `n` into a multi-index `Fin n → Fin q`. -/
def ofWord {q : ℕ} (w : List (Fin q)) {n : ℕ} (hw : w.length = n) : Fin n → Fin q :=
  fun k ↦ w[k.1]'(hw ▸ k.2)

/-- Definitional expansion of `Matrix.ofWord`. -/
theorem ofWord_def {q : ℕ} (w : List (Fin q)) {n : ℕ} (hw : w.length = n) :
    ofWord w hw = fun k ↦ w[k.1]'(hw ▸ k.2) := by rfl

/-- Coordinate evaluation of `Matrix.ofWord` at `k : Fin n`. -/
@[simp, grind =] theorem ofWord_apply {q : ℕ} (w : List (Fin q)) {n : ℕ} (hw : w.length = n)
    (k : Fin n) : ofWord w hw k = w[k.1]'(hw ▸ k.2) := by rfl

/-- Equal lists induce identical multi-indices under `Matrix.ofWord`, independent of length
proofs. -/
theorem ofWord_congr {q : ℕ} {w₁ w₂ : List (Fin q)} (h : w₁ = w₂) {n : ℕ}
    (hw₁ : w₁.length = n) (hw₂ : w₂.length = n) :
    ofWord w₁ hw₁ = ofWord w₂ hw₂ := by subst h; rfl

/-- Converts a multi-index `f : Fin n → Fin q` into a word `List (Fin q)` via `List.ofFn`. -/
def toWord {n q : ℕ} (f : Fin n → Fin q) : List (Fin q) := List.ofFn f

/-- Definitional expansion of `Matrix.toWord`. -/
theorem toWord_def {n q : ℕ} (f : Fin n → Fin q) : toWord f = List.ofFn f := by rfl

/-- The length of `Matrix.toWord f` is `n`. -/
@[simp, grind =] theorem toWord_length {n q : ℕ} (f : Fin n → Fin q) :
    (toWord f).length = n := List.length_ofFn

/-- Converting `Matrix.toWord f` back via `Matrix.ofWord` recovers `f`. -/
@[simp, grind =] theorem ofWord_toWord {n q : ℕ} (f : Fin n → Fin q)
    (h : (toWord f).length = n) : ofWord (toWord f) h = f := by
  ext k; simp [ofWord_apply, toWord_def]

/-- Converting `Matrix.ofWord w hw` back via `Matrix.toWord` recovers `w`. -/
@[simp, grind =] theorem toWord_ofWord {q : ℕ} (w : List (Fin q)) {n : ℕ}
    (hw : w.length = n) : toWord (ofWord w hw) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi _ ↦ ?_
  simp [toWord_def, ofWord_apply]

/-- Appending two tuples corresponds to concatenating their words under `Matrix.toWord`. -/
theorem toWord_fin_append {m n q : ℕ} (f : Fin m → Fin q) (g : Fin n → Fin q) :
    toWord (Fin.append f g) = toWord f ++ toWord g :=
  List.ofFn_fin_append f g

/-- Appending a single letter at the end of a tuple appends `[a]` under `Matrix.toWord`. -/
theorem toWord_snoc {m q : ℕ} (f : Fin m → Fin q) (a : Fin q) :
    toWord (Fin.snoc f a) = toWord f ++ [a] := by
  rw [toWord_def, List.ofFn_succ', List.concat_eq_append]
  simp [toWord_def]

/-- Appending a single letter `[a]` to `w` corresponds to `Fin.snoc` under `Matrix.ofWord`. -/
theorem ofWord_snoc {q m : ℕ} (w : List (Fin q)) (a : Fin q) (hw : w.length = m)
    (hwa : (w ++ [a]).length = m + 1) :
    ofWord (w ++ [a]) hwa = Fin.snoc (ofWord w hw) a := by
  ext k; cases k using Fin.lastCases with
  | last => simp [ofWord_apply, hw]
  | cast k =>
    have hk : k.1 < w.length := hw ▸ k.2
    simp [ofWord_apply, List.getElem_append_left hk]

/-- Reversing a word corresponds to precomposing `Matrix.ofWord` with `Fin.rev`. -/
theorem ofWord_reverse {q n : ℕ} (w : List (Fin q)) (hw : w.length = n)
    (hrev : w.reverse.length = n) :
    ofWord w.reverse hrev = ofWord w hw ∘ Fin.rev := by
  ext k
  have hk : k.1 < w.length := hw ▸ k.2
  simp only [ofWord_apply, Function.comp_apply, List.getElem_reverse, hw, Fin.val_rev]
  congr 2
  omega

/-- Canonical bijection between length-`n` words over `Fin q` and multi-indices
`Fin n → Fin q`. -/
def wordIndexEquiv (n q : ℕ) : {w : List (Fin q) // w.length = n} ≃ (Fin n → Fin q) where
  toFun w := ofWord w.1 w.2
  invFun f := ⟨toWord f, toWord_length f⟩
  left_inv w := Subtype.ext (toWord_ofWord w.1 w.2)
  right_inv f := ofWord_toWord f (toWord_length f)

/-- Definitional expansion of `Matrix.wordIndexEquiv`. -/
theorem wordIndexEquiv_def (n q : ℕ) : wordIndexEquiv n q =
    { toFun := fun w ↦ ofWord w.1 w.2
      invFun := fun f ↦ ⟨toWord f, toWord_length f⟩
      left_inv := fun w ↦ Subtype.ext (toWord_ofWord w.1 w.2)
      right_inv := fun f ↦ ofWord_toWord f (toWord_length f) } := by rfl

/-- Forward evaluation of `Matrix.wordIndexEquiv`. -/
@[simp, grind =] theorem wordIndexEquiv_apply (n q : ℕ)
    (w : {w : List (Fin q) // w.length = n}) :
    wordIndexEquiv n q w = ofWord w.1 w.2 := by rfl

/-- Inverse evaluation of `Matrix.wordIndexEquiv`. -/
@[simp, grind =] theorem wordIndexEquiv_symm_apply (n q : ℕ) (f : Fin n → Fin q) :
    (wordIndexEquiv n q).symm f = ⟨toWord f, toWord_length f⟩ := by rfl

end Words

/-! ### 2. Tensor product of `n` square matrices (`R₁ ⊗ ⋯ ⊗ R_n`) -/

section TensorProductMatrix

/-- Tensor product `R₁ ⊗ ⋯ ⊗ R_n` of `n` square `q × q` matrices over a commutative semiring
`R`, with `(v, w)`-entry `∏ k : Fin n, M k (v k) (w k)`. -/
def tensorProductMatrix {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) R :=
  Matrix.of fun v w ↦ ∏ k : Fin n, M k (v k) (w k)

/-- Definitional expansion of `Matrix.tensorProductMatrix`. -/
theorem tensorProductMatrix_def {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) :
    tensorProductMatrix M = Matrix.of fun v w ↦ ∏ k : Fin n, M k (v k) (w k) := by rfl

/-- Entrywise evaluation of `Matrix.tensorProductMatrix`. -/
@[simp, grind =] theorem tensorProductMatrix_apply {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (v w : Fin n → Fin q) :
    tensorProductMatrix M v w = ∏ k : Fin n, M k (v k) (w k) := by rfl

/-- The tensor product of identity matrices in every mode is the identity matrix. -/
@[simp, grind =] theorem tensorProductMatrix_one {n q : ℕ} {R : Type*} [CommSemiring R] :
    tensorProductMatrix (fun _ : Fin n ↦ (1 : Matrix (Fin q) (Fin q) R)) = 1 := by
  ext v w
  simp [Matrix.one_apply, Fintype.prod_boole, ← funext_iff]

/-- Transposing `Matrix.tensorProductMatrix M` transposes each factor `M k`. -/
@[simp, grind =] theorem transpose_tensorProductMatrix {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) :
    (tensorProductMatrix M)ᵀ = tensorProductMatrix (fun k ↦ (M k)ᵀ) := by
  ext v w; simp

/-- Factorwise matrix multiplication distributes across `Matrix.tensorProductMatrix`. -/
theorem tensorProductMatrix_mul {n q : ℕ} {R : Type*} [CommSemiring R]
    (A B : Fin n → Matrix (Fin q) (Fin q) R) :
    tensorProductMatrix (fun k ↦ A k * B k) = tensorProductMatrix A * tensorProductMatrix B := by
  ext v w
  simp only [tensorProductMatrix_apply, Matrix.mul_apply, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]

/-- Applying `Matrix.tensorProductMatrix M` to `X` coincides with
`Matrix.multilinearContract M X`. -/
theorem tensorProductMatrix_mulVec_eq_multilinearContract {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R) :
    tensorProductMatrix M *ᵥ X = multilinearContract M X := by
  ext v
  simp [Matrix.mulVec, dotProduct, multilinearContract_apply]

/-- The tensor product of a constant matrix family equals `Matrix.kroneckerPower`. -/
theorem tensorProductMatrix_const {n q : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin q) (Fin q) R) :
    tensorProductMatrix (fun _ : Fin n ↦ A) = A.kroneckerPower (Fin n) := by
  ext v w; simp

open scoped Kronecker in
/-- For `n = 2`, `Matrix.tensorProductMatrix M` is the binary Kronecker product `M 0 ⊗ₖ M 1`
reindexed along `(finTwoArrowEquiv (Fin q)).symm`. -/
theorem tensorProductMatrix_finTwo_eq_reindex_kronecker {q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin 2 → Matrix (Fin q) (Fin q) R) :
    tensorProductMatrix M =
      Matrix.reindex (finTwoArrowEquiv (Fin q)).symm (finTwoArrowEquiv (Fin q)).symm
        (M 0 ⊗ₖ M 1) := by
  ext v w
  simp [Fin.prod_univ_two]

/-- Over a commutative ring, the tensor product of orthogonal matrices lies in the orthogonal
group. -/
theorem tensorProductMatrix_mem_orthogonalGroup {n q : ℕ} {R : Type*} [CommRing R]
    {M : Fin n → Matrix (Fin q) (Fin q) R}
    (hM : ∀ k : Fin n, M k ∈ orthogonalGroup (Fin q) R) :
    tensorProductMatrix M ∈ orthogonalGroup (Fin n → Fin q) R := by
  rw [mem_orthogonalGroup_iff, transpose_tensorProductMatrix, ← tensorProductMatrix_mul]
  have hprod : (fun k : Fin n ↦ M k * (M k)ᵀ) = fun _ ↦ 1 :=
    funext fun k ↦ (mem_orthogonalGroup_iff (Fin q) R).mp (hM k)
  rw [hprod, tensorProductMatrix_one]

/-- Left-inversion of `(tensorProductMatrix M) *ᵥ X` by `(tensorProductMatrix M)ᵀ *ᵥ ·` when all
factors belong to `orthogonalGroup (Fin q) R`. -/
theorem tensorProductMatrix_transpose_mulVec_mulVec {n q : ℕ} {R : Type*} [CommRing R]
    {M : Fin n → Matrix (Fin q) (Fin q) R}
    (hM : ∀ k : Fin n, M k ∈ orthogonalGroup (Fin q) R) (X : (Fin n → Fin q) → R) :
    (tensorProductMatrix M)ᵀ *ᵥ (tensorProductMatrix M *ᵥ X) = X := by
  rw [mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin n → Fin q) R).mp (tensorProductMatrix_mem_orthogonalGroup hM),
    one_mulVec]

/-- Right-inversion of `(tensorProductMatrix M)ᵀ *ᵥ X` by `tensorProductMatrix M *ᵥ ·` when all
factors belong to `orthogonalGroup (Fin q) R`. -/
theorem tensorProductMatrix_mulVec_transpose_mulVec {n q : ℕ} {R : Type*} [CommRing R]
    {M : Fin n → Matrix (Fin q) (Fin q) R}
    (hM : ∀ k : Fin n, M k ∈ orthogonalGroup (Fin q) R) (X : (Fin n → Fin q) → R) :
    tensorProductMatrix M *ᵥ ((tensorProductMatrix M)ᵀ *ᵥ X) = X := by
  rw [mulVec_mulVec,
    (mem_orthogonalGroup_iff (Fin n → Fin q) R).mp (tensorProductMatrix_mem_orthogonalGroup hM),
    one_mulVec]

end TensorProductMatrix

/-! ### 3. Partial prefix products (`wordPrefixWeight`) -/

section PrefixWeight

/-- Partial prefix tensor weight `∏ k : Fin m, M k (v k) (w k)` for `0 ≤ m ≤ n`. -/
def wordPrefixWeight {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (m : ℕ) (hm : m ≤ n)
    (v w : Fin m → Fin q) : R :=
  ∏ k : Fin m, M ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ (v k) (w k)

/-- Definitional expansion of `Matrix.wordPrefixWeight`. -/
theorem wordPrefixWeight_def {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (m : ℕ) (hm : m ≤ n)
    (v w : Fin m → Fin q) :
    wordPrefixWeight M m hm v w =
      ∏ k : Fin m, M ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ (v k) (w k) := by rfl

/-- At prefix length `0`, `Matrix.wordPrefixWeight` is `1`. -/
@[simp, grind =] theorem wordPrefixWeight_zero {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (h0 : 0 ≤ n) (v w : Fin 0 → Fin q) :
    wordPrefixWeight M 0 h0 v w = 1 := by
  simp [wordPrefixWeight]

/-- Appending one letter `a` to `v` and `b` to `w` multiplies `Matrix.wordPrefixWeight` by
`M ⟨m, hm⟩ a b`. -/
theorem wordPrefixWeight_succ_snoc {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) {m : ℕ} (hm : m + 1 ≤ n)
    (v w : Fin m → Fin q) (a b : Fin q) :
    wordPrefixWeight M (m + 1) hm (Fin.snoc v a) (Fin.snoc w b) =
      wordPrefixWeight M m (Nat.le_of_succ_le hm) v w * M ⟨m, hm⟩ a b := by
  rw [wordPrefixWeight_def, Fin.prod_univ_castSucc]
  simp [wordPrefixWeight_def]

/-- At full length `m = n`, `Matrix.wordPrefixWeight` equals `Matrix.tensorProductMatrix`. -/
theorem wordPrefixWeight_self {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (v w : Fin n → Fin q) :
    wordPrefixWeight M n le_rfl v w = tensorProductMatrix M v w := by
  simp [wordPrefixWeight_def, tensorProductMatrix_apply]

end PrefixWeight

/-! ### 4. Fast Tensor Product sequence (`X_m`) and evaluation theorem -/

section FastTensorProduct

/-- Inserts `j` at coordinate `0`, shifts coordinates `1, …, p` down by one, and keeps
coordinates strictly past `p` unchanged. On a word `v ++ [i] ++ w` with `|v| = p`, this
produces `[j] ++ v ++ w`. -/
def ftpInsertHead {n q : ℕ} (p : Fin n) (j : Fin q) (z : Fin n → Fin q) : Fin n → Fin q :=
  fun r ↦ if r.1 = 0 then j else if r.1 ≤ p.1 then z ⟨r.1 - 1, by omega⟩ else z r

/-- Definitional expansion of `Matrix.ftpInsertHead`. -/
theorem ftpInsertHead_def {n q : ℕ} (p : Fin n) (j : Fin q) (z : Fin n → Fin q) :
    ftpInsertHead p j z = fun r ↦
      if r.1 = 0 then j else if r.1 ≤ p.1 then z ⟨r.1 - 1, by omega⟩ else z r := by rfl

/-- Coordinate evaluation of `Matrix.ftpInsertHead`. -/
@[simp, grind =] theorem ftpInsertHead_apply {n q : ℕ} (p : Fin n) (j : Fin q)
    (z : Fin n → Fin q) (r : Fin n) :
    ftpInsertHead p j z r =
      if r.1 = 0 then j else if r.1 ≤ p.1 then z ⟨r.1 - 1, by omega⟩ else z r := by rfl

/-- Single Fast Tensor Product update step applying `A` at pivot coordinate `p`. -/
def fastTensorStep {n q : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin q) (Fin q) R) (p : Fin n) (Y : (Fin n → Fin q) → R) :
    (Fin n → Fin q) → R :=
  fun z ↦ ∑ j : Fin q, A (z p) j * Y (ftpInsertHead p j z)

/-- Definitional expansion of `Matrix.fastTensorStep`. -/
theorem fastTensorStep_def {n q : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin q) (Fin q) R) (p : Fin n) (Y : (Fin n → Fin q) → R) :
    fastTensorStep A p Y =
      fun z ↦ ∑ j : Fin q, A (z p) j * Y (ftpInsertHead p j z) := by rfl

/-- Coordinate evaluation of `Matrix.fastTensorStep`. -/
@[simp, grind =] theorem fastTensorStep_apply {n q : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin q) (Fin q) R) (p : Fin n) (Y : (Fin n → Fin q) → R)
    (z : Fin n → Fin q) :
    fastTensorStep A p Y z = ∑ j : Fin q, A (z p) j * Y (ftpInsertHead p j z) := by rfl

/-- Sequence of intermediate vectors `X_m` computed by the Fast Tensor Product algorithm. -/
def fastTensorSeq {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R) :
    ℕ → ((Fin n → Fin q) → R)
  | 0 => X
  | m + 1 =>
    if hm : m < n then
      fastTensorStep (M ⟨m, hm⟩) ⟨n - 1 - m, by omega⟩ (fastTensorSeq M X m)
    else fastTensorSeq M X m

/-- Definitional expansion of `Matrix.fastTensorSeq`. -/
theorem fastTensorSeq_def {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R) :
    fastTensorSeq M X = fun
      | 0 => X
      | m + 1 =>
        if hm : m < n then
          fastTensorStep (M ⟨m, hm⟩) ⟨n - 1 - m, by omega⟩ (fastTensorSeq M X m)
        else fastTensorSeq M X m := by
  funext m; cases m <;> rfl

/-- Base case `m = 0` of `Matrix.fastTensorSeq`. -/
@[simp, grind =] theorem fastTensorSeq_zero {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R) :
    fastTensorSeq M X 0 = X := by rfl

/-- Active stage recurrence `m + 1` (`m < n`) of `Matrix.fastTensorSeq`. -/
theorem fastTensorSeq_succ_of_lt {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R)
    {m : ℕ} (hm : m < n) :
    fastTensorSeq M X (m + 1) =
      fastTensorStep (M ⟨m, hm⟩) ⟨n - 1 - m, by omega⟩ (fastTensorSeq M X m) :=
  dite_eq_left hm

private lemma ofWord_pivot_eq {q n : ℕ} (v w : List (Fin q)) (i : Fin q)
    (hp : v.length < n) (hviw : (v ++ [i] ++ w).length = n) :
    ofWord (v ++ [i] ++ w) hviw ⟨v.length, hp⟩ = i := by
  simp only [ofWord_apply, List.append_assoc]
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

private lemma ftpInsertHead_ofWord {q n : ℕ} (v w : List (Fin q)) (i j : Fin q)
    (hp : v.length < n) (hviw : (v ++ [i] ++ w).length = n)
    (hjvw : ([j] ++ v ++ w).length = n) :
    ftpInsertHead ⟨v.length, hp⟩ j (ofWord (v ++ [i] ++ w) hviw) =
      ofWord ([j] ++ v ++ w) hjvw := by
  ext r
  simp only [ftpInsertHead_apply, ofWord_apply]
  by_cases hr0 : r.1 = 0
  · simp [hr0]
  · simp only [hr0, ↓reduceIte]
    have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
    by_cases hrp : r.1 ≤ v.length
    · have hrp' : r.1 - 1 < v.length := by omega
      have hr_lt_jv : r.1 < ([j] ++ v).length := by simp; omega
      simp only [hrp, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hrp',
        List.getElem_append_left hr_lt_jv, List.getElem_append_right
          (by simp only [List.length_cons, List.length_nil, zero_add]; exact hr1)]
      simp
    · have hr_ge_vi : (v ++ [i]).length ≤ r.1 := by simp; omega
      have hr_ge_jv : ([j] ++ v).length ≤ r.1 := by simp; omega
      simp only [hrp, ↓reduceIte]
      rw [List.getElem_append_right hr_ge_vi, List.getElem_append_right hr_ge_jv]
      simp

/-- Literal word recurrence for `Matrix.fastTensorSeq` at stage `1 ≤ m ≤ n`:
`X_m(viw) = ∑ j, R_{m,i}^j X_{m-1}(jvw)` for `|v| = n - m` and `|w| = m - 1`. -/
theorem fastTensorSeq_step_ofWord {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {v w : List (Fin q)}
    (hv : v.length = n - m) (hw : w.length = m - 1) (i : Fin q)
    {hviw : (v ++ [i] ++ w).length = n} :
    fastTensorSeq M X m (ofWord (v ++ [i] ++ w) hviw) =
      ∑ j : Fin q, M ⟨m - 1, by omega⟩ i j *
        fastTensorSeq M X (m - 1)
          (ofWord ([j] ++ v ++ w) (by simp [hv, hw]; omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm1)
  have hkn : k < n := hmn
  have hv_len : v.length = n - 1 - k := by rw [hv]; omega
  rw [fastTensorSeq_succ_of_lt M X hkn, fastTensorStep_apply]
  have hp_eq : (⟨n - 1 - k, by omega⟩ : Fin n) = ⟨v.length, by omega⟩ :=
    Fin.ext hv_len.symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hp_eq, ofWord_pivot_eq v w i (by omega) hviw,
    ftpInsertHead_ofWord v w i j (by omega) hviw (by simp [hv, hw]; omega)]
  rfl

private def snocEquiv (α : Type*) (m : ℕ) : (Fin m → α) × α ≃ (Fin (m + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last m))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv u := Fin.snoc_init_self u

private lemma snocEquiv_apply {α : Type*} {m : ℕ} (p : (Fin m → α) × α) :
    snocEquiv α m p = Fin.snoc p.1 p.2 := rfl

/-- Prefix-expansion invariant for the Fast Tensor Product sequence for all `0 ≤ m ≤ n`:
`X_m(v ++ w.reverse) = ∑ u, wordPrefixWeight M m hm (ofWord w hw) u * X (toWord u ++ v)`. -/
theorem fastTensorSeq_eq_sum_wordPrefixWeight {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R) :
    ∀ {m : ℕ} (hm : m ≤ n) {v w : List (Fin q)}
      (hv : v.length = n - m) (hw : w.length = m)
      {hvw : (v ++ w.reverse).length = n},
      fastTensorSeq M X m (ofWord (v ++ w.reverse) hvw) =
        ∑ u : Fin m → Fin q,
          wordPrefixWeight M m hm (ofWord w hw) u *
            X (ofWord (toWord u ++ v) (by simp [hv]; omega))
  | 0, hm, v, w, hv, hw, hvw => by
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hw
    rw [fastTensorSeq_zero, Fintype.sum_unique]
    simp only [wordPrefixWeight_zero, one_mul]
    congr 1
    exact ofWord_congr (by simp [toWord_def]) hvw _
  | m + 1, hm, v, w, hv, hw, hvw => by
    obtain ⟨w', i, rfl⟩ : ∃ w' i, w = w' ++ [i] := by
      rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
      · simp at hw
      · exact ⟨w', i, List.concat_eq_append⟩
    have hw' : w'.length = m := by simpa using hw
    have hrev_eq : v ++ (w' ++ [i]).reverse = v ++ [i] ++ w'.reverse := by
      simp [List.reverse_append, List.append_assoc]
    have hviw : (v ++ [i] ++ w'.reverse).length = n := by
      simpa [hrev_eq] using hvw
    rw [ofWord_congr hrev_eq hvw hviw,
      fastTensorSeq_step_ofWord M X (Nat.succ_pos m) hm hv (by simpa using hw') i]
    have hm_sub : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (Nat.add_sub_cancel m 1)
    have ih_step : ∀ j : Fin q,
        fastTensorSeq M X m (ofWord ([j] ++ v ++ w'.reverse) (by simp [hv, hw']; omega)) =
          ∑ u' : Fin m → Fin q,
            wordPrefixWeight M m (Nat.le_of_succ_le hm) (ofWord w' hw') u' *
              X (ofWord (toWord u' ++ ([j] ++ v)) (by simp [hv]; omega)) := fun j ↦ by
      have hlen_jv : ([j] ++ v).length = n - m := by simp [hv]; omega
      have h_assoc : [j] ++ v ++ w'.reverse = ([j] ++ v) ++ w'.reverse :=
        List.append_assoc [j] v w'.reverse
      have h_len2 : (([j] ++ v) ++ w'.reverse).length = n := by simp [hv, hw']; omega
      rw [ofWord_congr h_assoc (by simp [hv, hw']; omega) h_len2]
      exact fastTensorSeq_eq_sum_wordPrefixWeight M X (Nat.le_of_succ_le hm) hlen_jv hw'
    calc (∑ j : Fin q, M ⟨m + 1 - 1, by omega⟩ i j *
          fastTensorSeq M X (m + 1 - 1)
            (ofWord ([j] ++ v ++ w'.reverse) (by simp [hv, hw']; omega)))
        = ∑ j : Fin q, ∑ u' : Fin m → Fin q,
            M ⟨m, hm⟩ i j * (wordPrefixWeight M m (Nat.le_of_succ_le hm) (ofWord w' hw') u' *
              X (ofWord (toWord u' ++ ([j] ++ v)) (by simp [hv]; omega))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hm_sub, Nat.add_sub_cancel, ih_step j, Finset.mul_sum]
      _ = ∑ p : (Fin m → Fin q) × Fin q,
            M ⟨m, hm⟩ i p.2 * (wordPrefixWeight M m (Nat.le_of_succ_le hm) (ofWord w' hw') p.1 *
              X (ofWord (toWord p.1 ++ ([p.2] ++ v)) (by simp [hv]; omega))) := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      _ = ∑ u : Fin (m + 1) → Fin q,
            wordPrefixWeight M (m + 1) hm (ofWord (w' ++ [i]) hw) u *
              X (ofWord (toWord u ++ v) (by simp [hv]; omega)) := by
          rw [← (snocEquiv (Fin q) m).sum_comp]
          refine Finset.sum_congr rfl fun ⟨u', j⟩ _ ↦ ?_
          rw [snocEquiv_apply, ofWord_snoc w' i hw' hw, wordPrefixWeight_succ_snoc]
          have hword : toWord (Fin.snoc u' j) ++ v = toWord u' ++ ([j] ++ v) := by
            rw [toWord_snoc, List.append_assoc]
          rw [mul_left_comm, mul_assoc]
          congr 2
          exact congrArg X (ofWord_congr hword.symm (by simp [hv]; omega) (by simp [hv]; omega))

/-- Final Fast Tensor Product evaluation at `m = n` in word coordinates:
`X_n(w.reverse) = (tensorProductMatrix M *ᵥ X)(w)`. -/
theorem fastTensorSeq_ofWord_reverse {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R)
    (w : List (Fin q)) (hw : w.length = n) {hrev : w.reverse.length = n} :
    fastTensorSeq M X n (ofWord w.reverse hrev) =
      (tensorProductMatrix M *ᵥ X) (ofWord w hw) := by
  have hnil : ([] : List (Fin q)).length = n - n := by simp
  have hconc : ([] ++ w.reverse).length = n := by simpa using hrev
  have h1 := fastTensorSeq_eq_sum_wordPrefixWeight M X le_rfl hnil hw (hvw := hconc)
  have hlhs : ofWord ([] ++ w.reverse) hconc = ofWord w.reverse hrev :=
    ofWord_congr (List.nil_append _) hconc hrev
  rw [hlhs] at h1
  rw [h1]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [wordPrefixWeight_self]
  congr 1
  exact congrArg X (ofWord_congr (List.append_nil (toWord u)) (by simp) (toWord_length u) ▸
    ofWord_toWord u (toWord_length u))

/-- Final Fast Tensor Product evaluation at `m = n` in multi-index coordinates:
`X_n(w ∘ Fin.rev) = (tensorProductMatrix M *ᵥ X) w`. -/
theorem fastTensorSeq_reverse {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R)
    (w : Fin n → Fin q) :
    fastTensorSeq M X n (w ∘ Fin.rev) = (tensorProductMatrix M *ᵥ X) w := by
  have hw : (toWord w).length = n := toWord_length w
  have hrev : (toWord w).reverse.length = n := by simp [hw]
  have heq : w ∘ Fin.rev = ofWord (toWord w).reverse hrev := by
    rw [ofWord_reverse (toWord w) hw hrev, ofWord_toWord w hw]
  rw [heq, fastTensorSeq_ofWord_reverse M X (toWord w) hw, ofWord_toWord w hw]

/-- Final output of `Matrix.fastTensorSeq` equals `Matrix.multilinearContract M X` up to word
reversal `Fin.rev`. -/
theorem fastTensorSeq_reverse_eq_multilinearContract {n q : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin n → Matrix (Fin q) (Fin q) R) (X : (Fin n → Fin q) → R)
    (w : Fin n → Fin q) :
    fastTensorSeq M X n (w ∘ Fin.rev) = multilinearContract M X w := by
  rw [fastTensorSeq_reverse, tensorProductMatrix_mulVec_eq_multilinearContract]

/-- Applying the Fast Tensor Product first with `M` and then with `(M ·)ᵀ` (each composed with
word reversal `Fin.rev`) recovers `X` whenever every factor belongs to
`orthogonalGroup (Fin q) R`. -/
theorem fastTensorSeq_transpose_reverse_eq_self {n q : ℕ} {R : Type*} [CommRing R]
    {M : Fin n → Matrix (Fin q) (Fin q) R}
    (hM : ∀ k : Fin n, M k ∈ orthogonalGroup (Fin q) R) (X : (Fin n → Fin q) → R)
    (w : Fin n → Fin q) :
    fastTensorSeq (fun k ↦ (M k)ᵀ)
      (fun u ↦ fastTensorSeq M X n (u ∘ Fin.rev)) n (w ∘ Fin.rev) = X w := by
  have hY : (fun u ↦ fastTensorSeq M X n (u ∘ Fin.rev)) = tensorProductMatrix M *ᵥ X :=
    funext (fastTensorSeq_reverse M X)
  rw [hY, fastTensorSeq_reverse, ← transpose_tensorProductMatrix,
    tensorProductMatrix_transpose_mulVec_mulVec hM X]

end FastTensorProduct

/-! ### 5. Exact arithmetic operation counts and complexity erratum -/

section Complexity

/-- Exact number of scalar multiplications performed by the `n`-stage Fast Tensor Product
algorithm on `q × q` matrices: `n * q ^ (n + 1)`. -/
def ftpMulCount (q n : ℕ) : ℕ := n * q ^ (n + 1)

/-- Definitional expansion of `Matrix.ftpMulCount`. -/
theorem ftpMulCount_def (q n : ℕ) : ftpMulCount q n = n * q ^ (n + 1) := by rfl

/-- For `n = 0`, `Matrix.ftpMulCount q 0 = 0`. -/
@[simp, grind =] theorem ftpMulCount_zero_right (q : ℕ) : ftpMulCount q 0 = 0 := by
  simp [ftpMulCount_def]

/-- Exact number of scalar additions performed by the `n`-stage Fast Tensor Product algorithm on
`q × q` matrices (for `q ≥ 1`): `n * (q - 1) * q ^ n`. -/
def ftpAddCount (q n : ℕ) : ℕ := n * (q - 1) * q ^ n

/-- Definitional expansion of `Matrix.ftpAddCount`. -/
theorem ftpAddCount_def (q n : ℕ) : ftpAddCount q n = n * (q - 1) * q ^ n := by rfl

/-- For `n = 0`, `Matrix.ftpAddCount q 0 = 0`. -/
@[simp, grind =] theorem ftpAddCount_zero_right (q : ℕ) : ftpAddCount q 0 = 0 := by
  simp [ftpAddCount_def]

/-- For `q = 1`, `Matrix.ftpAddCount 1 n = 0`. -/
@[simp, grind =] theorem ftpAddCount_one_left (n : ℕ) : ftpAddCount 1 n = 0 := by
  simp [ftpAddCount_def]

/-- Exact number of scalar multiplications in naive multiplication of a `q^n × q^n` matrix by
a vector of length `q^n`: `q ^ (2 * n)`. -/
def naiveMulCount (q n : ℕ) : ℕ := q ^ (2 * n)

/-- Definitional expansion of `Matrix.naiveMulCount`. -/
theorem naiveMulCount_def (q n : ℕ) : naiveMulCount q n = q ^ (2 * n) := by rfl

/-- For `n = 0`, `Matrix.naiveMulCount q 0 = 1`. -/
@[simp, grind =] theorem naiveMulCount_zero_right (q : ℕ) : naiveMulCount q 0 = 1 := by
  simp [naiveMulCount_def]

/-- Exact number of scalar additions in naive multiplication of a `q^n × q^n` matrix by a
vector of length `q^n`: `q ^ n * (q ^ n - 1)`. -/
def naiveAddCount (q n : ℕ) : ℕ := q ^ n * (q ^ n - 1)

/-- Definitional expansion of `Matrix.naiveAddCount`. -/
theorem naiveAddCount_def (q n : ℕ) : naiveAddCount q n = q ^ n * (q ^ n - 1) := by rfl

/-- For `n = 0`, `Matrix.naiveAddCount q 0 = 0`. -/
@[simp, grind =] theorem naiveAddCount_zero_right (q : ℕ) : naiveAddCount q 0 = 0 := by
  simp [naiveAddCount_def]

/-- Summing the per-entry `q` multiplications over all `q^n` coordinates and `n` stages gives
`Matrix.ftpMulCount q n`. -/
theorem sum_stage_ftpMulCount (q n : ℕ) :
    (∑ _ : Fin n, Fintype.card (Fin n → Fin q) * Fintype.card (Fin q)) =
      ftpMulCount q n := by
  simp [ftpMulCount_def, pow_succ]

/-- For `1 ≤ q`, summing the per-entry `q - 1` additions over all `q^n` coordinates and `n`
stages gives `Matrix.ftpAddCount q n`. -/
theorem sum_stage_ftpAddCount {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (∑ _ : Fin n, Fintype.card (Fin n → Fin q) * (Fintype.card (Fin q) - 1)) =
      ftpAddCount q n := by
  have hsub : (∑ _ : Fin n, Fintype.card (Fin n → Fin q) * (Fintype.card (Fin q) - 1)) +
      n * q ^ n = ftpAddCount q n + n * q ^ n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      smul_eq_mul, ftpAddCount_def]
    calc n * (q ^ n * (q - 1)) + n * q ^ n
        = n * q ^ n * (q - 1 + 1) := by ring
      _ = n * q ^ n * q := by rw [Nat.sub_add_cancel hq]
      _ = n * q * q ^ n := by ring
      _ = n * (q - 1 + 1) * q ^ n := by nth_rw 1 [← Nat.sub_add_cancel hq]
      _ = n * (q - 1) * q ^ n + n * q ^ n := by ring
  exact Nat.add_right_cancel hsub

/-- The naive multiplication count equals `Fintype.card (Fin n → Fin q) ^ 2`. -/
theorem naiveMulCount_eq_card_mul (q n : ℕ) :
    Fintype.card (Fin n → Fin q) * Fintype.card (Fin n → Fin q) = naiveMulCount q n := by
  simp [naiveMulCount_def, ← pow_add, two_mul]

/-- The naive addition count equals
`Fintype.card (Fin n → Fin q) * (Fintype.card (Fin n → Fin q) - 1)`. -/
theorem naiveAddCount_eq_card_mul (q n : ℕ) :
    Fintype.card (Fin n → Fin q) * (Fintype.card (Fin n → Fin q) - 1) = naiveAddCount q n := by
  simp [naiveAddCount_def]

/-- For all `2 ≤ q` and `1 ≤ n`, FTP uses at most as many multiplications as naive
matrix-vector multiplication. -/
theorem ftpMulCount_le_naiveMulCount {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ftpMulCount q n ≤ naiveMulCount q n := by
  rw [ftpMulCount_def, naiveMulCount_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hpow : k + 1 ≤ q ^ k := hk.trans (Nat.pow_le_pow_left hq k)
  have hexp : 2 * (k + 1) = (k + 2) + k := by omega
  rw [hexp, pow_add q (k + 2) k, mul_comm (q ^ (k + 2)) (q ^ k)]
  exact Nat.mul_le_mul_right (q ^ (k + 2)) hpow

private lemma add_two_lt_three_pow_succ (k : ℕ) : k + 2 < 3 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    calc k + 1 + 2 < 3 ^ (k + 1) + 1 := by omega
      _ ≤ 3 ^ (k + 1) + 2 * 3 ^ (k + 1) := by omega
      _ = 3 ^ (k + 2) := by ring

private lemma add_three_lt_two_pow_add_two (k : ℕ) : k + 3 < 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
    calc k + 1 + 3 < 2 ^ (k + 2) + 1 := by omega
      _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := by omega
      _ = 2 ^ (k + 3) := by ring

/-- FTP uses strictly fewer multiplications than naive matrix-vector multiplication whenever
`(3 ≤ q ∧ 2 ≤ n) ∨ (q = 2 ∧ 3 ≤ n)`. -/
theorem ftpMulCount_lt_naiveMulCount {q n : ℕ}
    (h : (3 ≤ q ∧ 2 ≤ n) ∨ (q = 2 ∧ 3 ≤ n)) :
    ftpMulCount q n < naiveMulCount q n := by
  rw [ftpMulCount_def, naiveMulCount_def]
  rcases h with ⟨hq, hn⟩ | ⟨rfl, hn⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hlt : k + 2 < q ^ (k + 1) :=
      (add_two_lt_three_pow_succ k).trans_le (Nat.pow_le_pow_left hq (k + 1))
    have hpos : 0 < q ^ (k + 3) := Nat.pow_pos (by omega)
    have hexp : 2 * (k + 2) = (k + 3) + (k + 1) := by omega
    rw [hexp, pow_add q (k + 3) (k + 1), mul_comm (q ^ (k + 3)) (q ^ (k + 1))]
    exact Nat.mul_lt_mul_of_pos_right hlt hpos
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hlt : k + 3 < 2 ^ (k + 2) := add_three_lt_two_pow_add_two k
    have hpos : 0 < 2 ^ (k + 4) := Nat.pow_pos (by omega)
    have hexp : 2 * (k + 3) = (k + 4) + (k + 2) := by omega
    rw [hexp, pow_add 2 (k + 4) (k + 2), mul_comm (2 ^ (k + 4)) (2 ^ (k + 2))]
    exact Nat.mul_lt_mul_of_pos_right hlt hpos

/-- For every `2 ≤ q` and `1 ≤ n`, the stated count `n * q ^ n` is strictly smaller than the
true FTP multiplication count `Matrix.ftpMulCount q n`. -/
theorem paper_ftpMulCount_ne_true {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    n * q ^ n < ftpMulCount q n := by
  rw [ftpMulCount_def, pow_succ, ← mul_assoc]
  have hpos : 0 < n * q ^ n := Nat.mul_pos hn (Nat.pow_pos (by omega))
  exact lt_mul_of_one_lt_right hpos (by omega)

/-- Concrete counterexample at `(q, n) = (2, 2)`: FTP requires `16` multiplications, matching
naive `2 ^ 4 = 16`, rather than `2 * 2 ^ 2 = 8`. -/
theorem ftpMulCount_two_two_counterexample :
    ftpMulCount 2 2 = naiveMulCount 2 2 ∧ ftpMulCount 2 2 ≠ 2 * 2 ^ 2 := by
  rw [ftpMulCount_def, naiveMulCount_def]
  constructor <;> norm_num

/-- Concrete counterexample at `(q, n) = (4, 2)`: FTP requires `128` multiplications rather than
`2 * 4 ^ 2 = 32`. -/
theorem ftpMulCount_four_two_counterexample : ftpMulCount 4 2 ≠ 2 * 4 ^ 2 := by
  rw [ftpMulCount_def]; norm_num

/-- Concrete counterexample at `(q, n) = (4, 3)`: FTP requires `768` multiplications rather than
`3 * 4 ^ 3 = 192`. -/
theorem ftpMulCount_four_three_counterexample : ftpMulCount 4 3 ≠ 3 * 4 ^ 3 := by
  rw [ftpMulCount_def]; norm_num

end Complexity

end Papers.arxiv_2609_14782
