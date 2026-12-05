module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavan Kumar, Shayan Srinivasa Garani,
   "Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance", arXiv:2608.16761 (v1),
   https://arxiv.org/abs/2608.16761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Non-Binary QC-LDPC Circulant-Shift Matrices, Parity-Check Arrays, and Tanner Graph Cycles

This module formalizes Section II (part 1, `main.tex:109-238`) of
*Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance* (`arXiv:2608.16761v1`) by
Pavan Kumar and Shayan Srinivasa Garani:

1. **Circulant-shift diagonal matrices $D^{(i)}$ (`main.tex:110-123`)**:
   - `circShiftDiag a s`: the $n \times n$ matrix $D^{(s)}$ obtained by cyclically shifting each row
     of $D^{(0)} = \mathrm{diag}(a_0, \ldots, a_{n-1})$ to the right by $s \pmod{n}$ positions.
   - `sum_inv_smul_row_circShiftDiag_sub_eq_zero`: Equation (1) (`\label{sumofrowzero}`,
     `main.tex:112-115`), $\sum_{k=0}^{n-1} a_k^{-1} R_k = \mathbf{0}$ for $D^{(i)} - D^{(j)}$.
   - `circShiftOp`, `circShiftGamma`, `circShiftOp_circShiftDiag`, `circShiftGamma_circShiftDiag`:
     Equation (2) (`\label{matrix_product}`, `main.tex:116-119`),
     $D^{(i)} \circ D^{(j)} = D^{((i+j) \bmod n)}$ and $(D^{(i)})^\Gamma = D^{(n-i)}$.
2. **QC-LDPC parity-check matrices and model matrices (`main.tex:124-155`)**:
   - `qcParityCheckMatrix a M`: the block parity-check matrix $H = [D^{(a_{i,j})}]$ (Equation
     (3)) associated with a model matrix $M = [a_{i,j}]$ (Equation (4)).
   - `IsClosedBlockPath`: a closed block path
     $(i_0, j_0), (i_0, j_1); (i_1, j_1), (i_1, j_2); \ldots; (i_{k-1}, j_{k-1}), (i_{k-1}, j_0)$
     of length $2k$ with $i_\ell \ne i_{\ell+1}$ and $j_\ell \ne j_{\ell+1}$ (`main.tex:150`).
3. **Theorem 1 (`\label{2k-cycletheorem}`, `main.tex:157-165`) and Corollary 1
   (`\label{4-cyclecoro}`, `main.tex:233-238`)**:
   - `IsClosedNonBacktrackingTannerWalk` and `theorem_2k_cycle`: sharp necessary and sufficient
     condition (Equation (5)) for the existence of a closed
     non-backtracking alternating walk of length $2k$ in `(qcParityCheckMatrix a M).tannerGraph`,
     paired with `theorem_2k_cycle_simple_counterexample_k4` witnessing that the backward
     implication fails for literal simple $8$-cycles (`w.IsCycle ∧ w.length = 8`) at $k = 4$ (see
     `README.md#formalization-notes`).
   - `corollary_4_cycle_free` and `corollary_4_cycle_free_ordered`: absence of $4$-cycles in the
     Tanner graph `(qcParityCheckMatrix a M).tannerGraph` (as simple $4$-cycles
     `w.IsCycle ∧ w.length = 4` in `Matrix.tannerGraph`, yielding extended girth
     `4 < (qcParityCheckMatrix a M).tannerGraph.egirth`) if and only if
     $(a_{i_1, j_0} - a_{i_0, j_0}) \ne (a_{i_1, j_1} - a_{i_0, j_1}) \pmod{n}$ for all distinct
     block-rows $i_0 < i_1$ and block-columns $j_0 < j_1$.
-/

public section

namespace Papers.arxiv_2608_16761

open Finset Matrix SimpleGraph TauCeti

/-! ### 1. Circulant-Shift Diagonal Matrices $D^{(i)}$ and Equations (1)–(2) -/

section CircShiftDiag

variable {n : ℕ} {F : Type*}

/-- The $n \times n$ circulant-shift diagonal matrix $D^{(s)}$ (`main.tex:110-111`), obtained by
cyclically shifting each row $u \in \mathbb{Z}_n$ of $D^{(0)} = \mathrm{diag}(a_0, \ldots, a_{n-1})$
to the right by $s$ positions modulo $n$. -/
def circShiftDiag [Zero F] (a : ZMod n → F) (s : ZMod n) :
    Matrix (ZMod n) (ZMod n) F :=
  Matrix.of fun u v ↦ if v = u + s then a u else 0

/-- Definitional unfolding of `circShiftDiag`. -/
theorem circShiftDiag_def [Zero F] (a : ZMod n → F) (s : ZMod n) :
    circShiftDiag a s = Matrix.of fun u v ↦ if v = u + s then a u else 0 := by
  rfl

/-- Matrix entry of `circShiftDiag a s` at `(u, v)`. -/
@[simp]
theorem circShiftDiag_apply [Zero F] (a : ZMod n → F) (s u v : ZMod n) :
    circShiftDiag a s u v = if v = u + s then a u else 0 := by
  rfl

/-- At column `u + s`, row `u` of `circShiftDiag a s` has value `a u`. -/
theorem circShiftDiag_apply_add_self [Zero F] (a : ZMod n → F) (s u : ZMod n) :
    circShiftDiag a s u (u + s) = a u := by
  simp

/-- For shift $s = 0$, $D^{(0)}$ is the diagonal matrix $\mathrm{diag}(a_0, \ldots, a_{n-1})$
(`main.tex:110`). -/
@[simp]
theorem circShiftDiag_zero [Zero F] (a : ZMod n → F) :
    circShiftDiag a 0 = Matrix.diagonal a := by
  ext u v
  simp [Matrix.diagonal, eq_comm]

/-- When all diagonal entries $a_u$ are nonzero, entry $(u, v)$ of $D^{(s)}$ is nonzero if and only
if $v = u + s$ in $\mathbb{Z}_n$. -/
theorem circShiftDiag_ne_zero_iff [Zero F] {a : ZMod n → F} (ha : ∀ u, a u ≠ 0)
    (s u v : ZMod n) :
    circShiftDiag a s u v ≠ 0 ↔ v = u + s := by
  rw [circShiftDiag_apply]
  split_ifs with h
  · exact iff_of_true (ha u) h
  · exact ⟨fun h0 ↦ False.elim (h0 rfl), fun hv ↦ False.elim (h hv)⟩

/-- When $a_0 \ne 0$, the shift index $s \in \mathbb{Z}_n$ is uniquely determined by the matrix
$D^{(s)}$. -/
theorem circShiftDiag_inj [Zero F] {a : ZMod n → F} (ha0 : a 0 ≠ 0)
    {s₁ s₂ : ZMod n} :
    circShiftDiag a s₁ = circShiftDiag a s₂ ↔ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : circShiftDiag a s₁ 0 s₁ = circShiftDiag a s₂ 0 s₁ := by rw [h]
  simp only [circShiftDiag_apply, zero_add, ↓reduceIte] at h0
  split_ifs at h0 with hs
  · exact hs
  · exact False.elim (ha0 h0)

/-- The weighted sum $\sum_{k=0}^{n-1} a_k^{-1} R_k$ of the rows of any single circulant-shift
matrix $D^{(s)}$ equals the all-ones vector $(1, 1, \ldots, 1)$. -/
theorem sum_inv_smul_row_circShiftDiag [NeZero n] [Field F] {a : ZMod n → F}
    (ha : ∀ k, a k ≠ 0) (s : ZMod n) :
    (∑ k : ZMod n, (a k)⁻¹ • (circShiftDiag a s).row k) = fun _ ↦ 1 := by
  ext v
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, circShiftDiag_apply,
    smul_eq_mul, mul_ite, mul_zero]
  have hsub : ∀ k : ZMod n, (v = k + s) ↔ (k = v - s) := fun k ↦ by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp_rw [hsub, inv_mul_cancel₀ (ha _)]
  simp

/-- **Equation (1)** (`\label{sumofrowzero}`, `main.tex:112-115`):
For the difference matrix $D^{(i)} - D^{(j)}$, the weighted row sum vanishes:
$$\sum_{k=0}^{n-1} a_k^{-1} R_k = \mathbf{0}.$$ -/
theorem sum_inv_smul_row_circShiftDiag_sub_eq_zero [NeZero n] [Field F] {a : ZMod n → F}
    (ha : ∀ k, a k ≠ 0) (i j : ZMod n) :
    (∑ k : ZMod n, (a k)⁻¹ • (circShiftDiag a i - circShiftDiag a j).row k) = 0 := by
  have hsplit :
      (∑ k : ZMod n, (a k)⁻¹ • (circShiftDiag a i - circShiftDiag a j).row k) =
        (∑ k : ZMod n, (a k)⁻¹ • (circShiftDiag a i).row k) -
          (∑ k : ZMod n, (a k)⁻¹ • (circShiftDiag a j).row k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext v
    simp [sub_eq_add_neg, mul_add]
  rw [hsplit, sum_inv_smul_row_circShiftDiag ha i, sum_inv_smul_row_circShiftDiag ha j, sub_self]

/-- The matrix composition operation $A \circ B := A (D^{(0)})^{-1} B$ on $n \times n$ matrices
realizing $D^{(i)} \circ D^{(j)} = D^{((i+j) \bmod n)}$ in Equation (2)
(`\label{matrix_product}`, `main.tex:117`). -/
def circShiftOp [NeZero n] [Field F] (a : ZMod n → F)
    (A B : Matrix (ZMod n) (ZMod n) F) : Matrix (ZMod n) (ZMod n) F :=
  A * Matrix.diagonal (fun k ↦ (a k)⁻¹) * B

/-- Definitional unfolding of `circShiftOp`. -/
theorem circShiftOp_def [NeZero n] [Field F] (a : ZMod n → F)
    (A B : Matrix (ZMod n) (ZMod n) F) :
    circShiftOp a A B = A * Matrix.diagonal (fun k ↦ (a k)⁻¹) * B := by
  rfl

/-- The matrix inversion operation $A^\Gamma := D^{(0)} ((D^{(0)})^{-1} A)^T$ on $n \times n$
matrices realizing $(D^{(i)})^\Gamma = D^{(n-i)}$ in Equation (2)
(`\label{matrix_product}`, `main.tex:118`). -/
def circShiftGamma [NeZero n] [Field F] (a : ZMod n → F)
    (A : Matrix (ZMod n) (ZMod n) F) : Matrix (ZMod n) (ZMod n) F :=
  Matrix.diagonal a * (Matrix.diagonal (fun k ↦ (a k)⁻¹) * A)ᵀ

/-- Definitional unfolding of `circShiftGamma`. -/
theorem circShiftGamma_def [NeZero n] [Field F] (a : ZMod n → F)
    (A : Matrix (ZMod n) (ZMod n) F) :
    circShiftGamma a A = Matrix.diagonal a * (Matrix.diagonal (fun k ↦ (a k)⁻¹) * A)ᵀ := by
  rfl

/-- **Equation (2), first identity** (`\label{matrix_product}`, `main.tex:117`):
$$D^{(i)} \circ D^{(j)} = D^{((i+j) \bmod n)}.$$ -/
@[simp]
theorem circShiftOp_circShiftDiag [NeZero n] [Field F] {a : ZMod n → F}
    (ha : ∀ k, a k ≠ 0) (i j : ZMod n) :
    circShiftOp a (circShiftDiag a i) (circShiftDiag a j) = circShiftDiag a (i + j) := by
  rw [circShiftOp_def]
  ext u w
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, circShiftDiag_apply]
  rw [Finset.sum_eq_single (u + i)]
  · simp only [↓reduceIte, add_assoc]
    split_ifs
    · rw [mul_assoc, inv_mul_cancel₀ (ha (u + i)), mul_one]
    · rw [mul_zero]
  · intro v _ hv
    simp [hv]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- **Equation (2), second identity** (`\label{matrix_product}`, `main.tex:118`):
$$(D^{(i)})^\Gamma = D^{(n - i)} = D^{(-i)}.$$ -/
@[simp]
theorem circShiftGamma_circShiftDiag [NeZero n] [Field F] {a : ZMod n → F}
    (ha : ∀ k, a k ≠ 0) (i : ZMod n) :
    circShiftGamma a (circShiftDiag a i) = circShiftDiag a (-i) := by
  rw [circShiftGamma_def]
  ext u v
  rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.diagonal_mul,
    circShiftDiag_apply, circShiftDiag_apply]
  split_ifs with h1 h2 h2
  · rw [inv_mul_cancel₀ (ha v), mul_one]
  · exfalso
    apply h2
    rw [h1]
    ring
  · exfalso
    apply h1
    rw [h2]
    ring
  · rw [mul_zero, mul_zero]

/-- Combining the two operations in Equation (2):
$$D^{(i)} \circ (D^{(j)})^\Gamma = D^{(i - j)}.$$ -/
theorem circShiftOp_circShiftGamma_circShiftDiag [NeZero n] [Field F] {a : ZMod n → F}
    (ha : ∀ k, a k ≠ 0) (i j : ZMod n) :
    circShiftOp a (circShiftDiag a i) (circShiftGamma a (circShiftDiag a j)) =
      circShiftDiag a (i - j) := by
  rw [circShiftGamma_circShiftDiag ha, circShiftOp_circShiftDiag ha, sub_eq_add_neg]

end CircShiftDiag

/-! ### 2. QC-LDPC Parity-Check Matrix $H$, Model Matrix $M$, and Closed Block Paths -/

section ParityCheckAndCycles

variable {n : ℕ} {ρ κ F : Type*}

/-- The QC-LDPC block parity-check matrix $H = [D^{(a_{i,j})}]$ (Equation (3),
`main.tex:132-139`) associated to a model matrix $M = [a_{i,j}]$
(Equation (4), `main.tex:140-146`) and diagonal entries
$a : \mathbb{Z}_n \to F$. Rows are indexed by `(blockRow, rowInBlock) : ρ × ZMod n` and columns by
`(blockCol, colInBlock) : κ × ZMod n`. -/
def qcParityCheckMatrix [Zero F] (a : ZMod n → F) (M : Matrix ρ κ (ZMod n)) :
    Matrix (ρ × ZMod n) (κ × ZMod n) F :=
  Matrix.of fun p q ↦ circShiftDiag a (M p.1 q.1) p.2 q.2

/-- Definitional unfolding of `qcParityCheckMatrix`. -/
theorem qcParityCheckMatrix_def [Zero F] (a : ZMod n → F) (M : Matrix ρ κ (ZMod n)) :
    qcParityCheckMatrix a M = Matrix.of fun p q ↦ circShiftDiag a (M p.1 q.1) p.2 q.2 := by
  rfl

/-- Entry of `qcParityCheckMatrix a M` at row `(i, u)` and column `(j, v)`. -/
@[simp]
theorem qcParityCheckMatrix_apply [Zero F] (a : ZMod n → F) (M : Matrix ρ κ (ZMod n))
    (i : ρ) (u : ZMod n) (j : κ) (v : ZMod n) :
    qcParityCheckMatrix a M (i, u) (j, v) = if v = u + M i j then a u else 0 := by
  rfl

/-- Adjacency in the Tanner graph `(qcParityCheckMatrix a M).tannerGraph` between variable node
`(j, v)` and check node `(i, u)` when all $a_u \ne 0$: they are adjacent if and only if
$v = u + M_{i,j}$ in $\mathbb{Z}_n$ (`main.tex:110-111, 132-139`). -/
theorem qcParityCheckMatrix_tannerGraph_adj_iff [Zero F] {a : ZMod n → F} (ha : ∀ u, a u ≠ 0)
    (M : Matrix ρ κ (ZMod n)) (j : κ) (v : ZMod n) (i : ρ) (u : ZMod n) :
    (qcParityCheckMatrix a M).tannerGraph.Adj (.inl (j, v)) (.inr (i, u)) ↔
      v = u + M i j := by
  rw [Matrix.tannerGraph_adj_inl_inr]
  exact circShiftDiag_ne_zero_iff ha (M i j) u v

/-- The classical non-binary QC-LDPC linear code $\mathcal{C} = \ker(H)$ defined by the
parity-check matrix `qcParityCheckMatrix a M` (`main.tex:132-158`). -/
noncomputable def qcLDPCCode [Field F] [Fintype κ] [Fintype (ZMod n)]
    (a : ZMod n → F) (M : Matrix ρ κ (ZMod n)) : LinearCode F (κ × ZMod n) :=
  (qcParityCheckMatrix a M).checkedBy

/-- Definitional unfolding of `qcLDPCCode`. -/
theorem qcLDPCCode_def [Field F] [Fintype κ] [Fintype (ZMod n)]
    (a : ZMod n → F) (M : Matrix ρ κ (ZMod n)) :
    qcLDPCCode a M = (qcParityCheckMatrix a M).checkedBy := by
  rfl

/-- Cyclic successor index $(t + 1) \bmod k$ on `Fin k` for $k > 0$. -/
def cycNext {k : ℕ} [NeZero k] (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Definitional unfolding of `cycNext`. -/
theorem cycNext_def {k : ℕ} [NeZero k] (t : Fin k) :
    cycNext t = ⟨(t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
  rfl

/-- Cyclic predecessor index $(t + k - 1) \bmod k$ on `Fin k` for $k > 0$. -/
def cycPrev {k : ℕ} [NeZero k] (t : Fin k) : Fin k :=
  ⟨(t.val + k - 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- `cycNext` and `cycPrev` are two-sided inverses on `Fin k`. -/
@[simp]
theorem cycPrev_cycNext {k : ℕ} [NeZero k] (t : Fin k) :
    cycPrev (cycNext t) = t := by
  have hk : 0 < k := NeZero.pos k
  ext
  simp only [cycPrev, cycNext]
  by_cases h : t.val + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : t.val + 1 + k - 1 = t.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  · have h_eq : t.val + 1 = k := by omega
    rw [h_eq, Nat.mod_self]
    have h2 : 0 + k - 1 = t.val := by omega
    rw [h2, Nat.mod_eq_of_lt t.isLt]

/-- `cycNext` applied to `cycPrev t` is `t`. -/
@[simp]
theorem cycNext_cycPrev {k : ℕ} [NeZero k] (t : Fin k) :
    cycNext (cycPrev t) = t := by
  have hk : 0 < k := NeZero.pos k
  ext
  simp only [cycPrev, cycNext]
  by_cases h0 : t.val = 0
  · rw [h0]
    have h1 : 0 + k - 1 = k - 1 := by omega
    have hlt : k - 1 < k := by omega
    rw [h1, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hk, Nat.mod_self]
  · have hlt : t.val - 1 < k := by omega
    have hrew : t.val + k - 1 = (t.val - 1) + k := by omega
    have hadd : t.val - 1 + 1 = t.val := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, hadd, Nat.mod_eq_of_lt t.isLt]

/-- The bijection `Fin k ≃ Fin k` given by cyclic shift `cycNext`. -/
def cycNextEquiv (k : ℕ) [NeZero k] : Fin k ≃ Fin k where
  toFun := cycNext
  invFun := cycPrev
  left_inv := cycPrev_cycNext
  right_inv := cycNext_cycPrev

/-- In any additive commutative group, a telescopic cyclic sum
$\sum_{t \in \mathrm{Fin}\ k} (f(t + 1) - f(t))$ vanishes. -/
theorem sum_cycNext_sub_self {k : ℕ} [NeZero k] {A : Type*} [AddCommGroup A]
    (f : Fin k → A) :
    (∑ t : Fin k, (f (cycNext t) - f t)) = 0 := by
  rw [Finset.sum_sub_distrib, ← Equiv.sum_comp (cycNextEquiv k) f]
  exact sub_self _

/-- A **closed path of length $2k$** in the block array of $H$ (`main.tex:150`) is a sequence of
block-row indices $i_0, \ldots, i_{k-1}$ and block-column indices $j_0, \ldots, j_{k-1}$ defining
the pairs $(i_0, j_0), (i_0, j_1); (i_1, j_1), (i_1, j_2); \ldots; (i_{k-1}, j_{k-1}),
(i_{k-1}, j_0)$ such that $i_t \ne i_{t+1}$ and $j_t \ne j_{t+1}$ for all $t \pmod{k}$. -/
def IsClosedBlockPath {k : ℕ} [NeZero k] (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) : Prop :=
  (∀ t : Fin k, rowSeq t ≠ rowSeq (cycNext t)) ∧
    (∀ t : Fin k, colSeq t ≠ colSeq (cycNext t))

/-- Definitional unfolding of `IsClosedBlockPath`. -/
theorem isClosedBlockPath_def {k : ℕ} [NeZero k] (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) :
    IsClosedBlockPath rowSeq colSeq ↔
      (∀ t : Fin k, rowSeq t ≠ rowSeq (cycNext t)) ∧
        (∀ t : Fin k, colSeq t ≠ colSeq (cycNext t)) :=
  Iff.rfl

/-- Iterated $\circ$-product of a list of $n \times n$ matrices (`main.tex:120-123`), with identity
$D^{(0)} = \mathrm{diag}(a_0, \ldots, a_{n-1})$. -/
def circShiftListProd [NeZero n] [Field F] (a : ZMod n → F) :
    List (Matrix (ZMod n) (ZMod n) F) → Matrix (ZMod n) (ZMod n) F
  | [] => circShiftDiag a 0
  | A :: L => circShiftOp a A (circShiftListProd a L)

/-- The $\circ$-product of $D^{(s)}$ over a list of shifts `L : List (ZMod n)` equals
$D^{(\mathrm{sum}(L))}$. -/
@[simp]
theorem circShiftListProd_map_circShiftDiag [NeZero n] [Field F] {a : ZMod n → F}
    (ha : ∀ u, a u ≠ 0) (L : List (ZMod n)) :
    circShiftListProd a (L.map (circShiftDiag a)) = circShiftDiag a L.sum := by
  induction L with
  | nil => simp [circShiftListProd]
  | cons s L ih =>
    simp only [List.map_cons, circShiftListProd, ih, circShiftOp_circShiftDiag ha, List.sum_cons]

/-- The cyclic block product
$$\prod_{t=0}^{k-1} \left(D^{(a_{i_t, j_t})} \circ (D^{(a_{i_t, j_{t+1}})})^\Gamma\right)$$
from Equation (5) (`\label{cyclcondition.1}`, `main.tex:160`). -/
def blockCycleProd [NeZero n] [Field F] {k : ℕ} [NeZero k]
    (a : ZMod n → F) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) : Matrix (ZMod n) (ZMod n) F :=
  circShiftListProd a <|
    (List.finRange k).map fun t ↦
      circShiftOp a (circShiftDiag a (M (rowSeq t) (colSeq t)))
        (circShiftGamma a (circShiftDiag a (M (rowSeq t) (colSeq (cycNext t)))))

/-- Definitional unfolding of `blockCycleProd`. -/
theorem blockCycleProd_def [NeZero n] [Field F] {k : ℕ} [NeZero k]
    (a : ZMod n → F) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) :
    blockCycleProd a M rowSeq colSeq =
      circShiftListProd a
        ((List.finRange k).map fun t ↦
          circShiftOp a (circShiftDiag a (M (rowSeq t) (colSeq t)))
            (circShiftGamma a (circShiftDiag a (M (rowSeq t) (colSeq (cycNext t)))))) := by
  rfl

/-- The cyclic block product in Equation (5) evaluates to
$D^{(\sum_{t=0}^{k-1} (a_{i_t, j_t} - a_{i_t, j_{t+1}}))}$. -/
theorem blockCycleProd_eq_circShiftDiag_sum [NeZero n] [Field F] {k : ℕ} [NeZero k]
    {a : ZMod n → F} (ha : ∀ u, a u ≠ 0) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) :
    blockCycleProd a M rowSeq colSeq =
      circShiftDiag a (∑ t : Fin k, (M (rowSeq t) (colSeq t) -
        M (rowSeq t) (colSeq (cycNext t)))) := by
  rw [blockCycleProd_def]
  have hmap :
      ((List.finRange k).map fun t ↦
        circShiftOp a (circShiftDiag a (M (rowSeq t) (colSeq t)))
          (circShiftGamma a (circShiftDiag a (M (rowSeq t) (colSeq (cycNext t)))))) =
      ((List.finRange k).map fun t ↦
        M (rowSeq t) (colSeq t) - M (rowSeq t) (colSeq (cycNext t))).map (circShiftDiag a) := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp [circShiftOp_circShiftGamma_circShiftDiag ha]
  rw [hmap, circShiftListProd_map_circShiftDiag ha, Fin.sum_univ_def]

/-- Equation (5) (`\label{cyclcondition.1}`, `main.tex:160`) holds if and only if the alternating
model-matrix sum $\sum_{t=0}^{k-1} (a_{i_t, j_t} - a_{i_t, j_{t+1}})$ vanishes in $\mathbb{Z}_n$. -/
theorem blockCycleProd_eq_circShiftDiag_zero_iff [NeZero n] [Field F] {k : ℕ} [NeZero k]
    {a : ZMod n → F} (ha : ∀ u, a u ≠ 0) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) :
    blockCycleProd a M rowSeq colSeq = circShiftDiag a 0 ↔
      (∑ t : Fin k, (M (rowSeq t) (colSeq t) - M (rowSeq t) (colSeq (cycNext t)))) = 0 := by
  rw [blockCycleProd_eq_circShiftDiag_sum ha, circShiftDiag_inj (ha 0)]

/-- A **closed non-backtracking alternating walk** of length $2k$ in the Tanner graph
`(qcParityCheckMatrix a M).tannerGraph` (`main.tex:150, 157-165`) consists of a sequence of check
nodes `(rowSeq t, rSeq t)` and variable nodes `(colSeq t, cSeq t)` for $t \in \mathrm{Fin}\ k$ such
that at each step $t$:
- check node `(rowSeq t, rSeq t)` is adjacent in `(qcParityCheckMatrix a M).tannerGraph` to both
  variable node `(colSeq t, cSeq t)` and variable node `(colSeq (cycNext t), cSeq (cycNext t))`,
- consecutive variable nodes are distinct:
  `(colSeq t, cSeq t) ≠ (colSeq (cycNext t), cSeq (cycNext t))`, and
- consecutive check nodes are distinct:
  `(rowSeq t, rSeq t) ≠ (rowSeq (cycNext t), rSeq (cycNext t))`. -/
def IsClosedNonBacktrackingTannerWalk [Zero F] {k : ℕ} [NeZero k]
    (a : ZMod n → F) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (rSeq : Fin k → ZMod n)
    (colSeq : Fin k → κ) (cSeq : Fin k → ZMod n) : Prop :=
  (∀ t : Fin k,
    (qcParityCheckMatrix a M).tannerGraph.Adj (.inl (colSeq t, cSeq t))
      (.inr (rowSeq t, rSeq t))) ∧
  (∀ t : Fin k,
    (qcParityCheckMatrix a M).tannerGraph.Adj (.inl (colSeq (cycNext t), cSeq (cycNext t)))
      (.inr (rowSeq t, rSeq t))) ∧
  (∀ t : Fin k, (colSeq t, cSeq t) ≠ (colSeq (cycNext t), cSeq (cycNext t))) ∧
  (∀ t : Fin k, (rowSeq t, rSeq t) ≠ (rowSeq (cycNext t), rSeq (cycNext t)))

/-- Definitional unfolding of `IsClosedNonBacktrackingTannerWalk`. -/
theorem isClosedNonBacktrackingTannerWalk_def [Zero F] {k : ℕ} [NeZero k]
    (a : ZMod n → F) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (rSeq : Fin k → ZMod n)
    (colSeq : Fin k → κ) (cSeq : Fin k → ZMod n) :
    IsClosedNonBacktrackingTannerWalk a M rowSeq rSeq colSeq cSeq ↔
      (∀ t : Fin k,
        (qcParityCheckMatrix a M).tannerGraph.Adj (.inl (colSeq t, cSeq t))
          (.inr (rowSeq t, rSeq t))) ∧
      (∀ t : Fin k,
        (qcParityCheckMatrix a M).tannerGraph.Adj (.inl (colSeq (cycNext t), cSeq (cycNext t)))
          (.inr (rowSeq t, rSeq t))) ∧
      (∀ t : Fin k, (colSeq t, cSeq t) ≠ (colSeq (cycNext t), cSeq (cycNext t))) ∧
      (∀ t : Fin k, (rowSeq t, rSeq t) ≠ (rowSeq (cycNext t), rSeq (cycNext t))) :=
  Iff.rfl

private theorem fin_telescope_exists {k : ℕ} [NeZero k] {A : Type*} [AddCommGroup A]
    (d : Fin k → A) (hd : (∑ t : Fin k, d t) = 0) :
    ∃ c : Fin k → A, ∀ t : Fin k, c (cycNext t) - c t = d t := by
  refine ⟨fun t ↦ ∑ s : Fin k, if s.val < t.val then d s else 0, fun t ↦ ?_⟩
  dsimp only
  have hk : 0 < k := NeZero.pos k
  by_cases hlt : t.val + 1 < k
  · have hnext : (cycNext t).val = t.val + 1 := by
      simp [cycNext, Nat.mod_eq_of_lt hlt]
    rw [hnext, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
      by_cases hs : s.val < t.val
      · have hs1 : s.val < t.val + 1 := by omega
        simp [hs, hs1]
      · have hs1 : ¬ s.val < t.val + 1 := by omega
        simp [hs, hs1]
    · intro h
      exact False.elim (h (Finset.mem_univ t))
  · have h_eq : t.val + 1 = k := by omega
    have hnext : (cycNext t).val = 0 := by
      simp [cycNext, h_eq]
    rw [hnext]
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_sub]
    have hsplit :
        (∑ s : Fin k, d s) =
          (∑ s : Fin k, if s.val < t.val then d s else 0) + d t := by
      have hterm :
          ∀ s : Fin k, d s = (if s.val < t.val then d s else 0) + (if s = t then d s else 0) := by
        intro s
        by_cases hst : s = t
        · subst hst
          simp
        · have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
          have hslt : s.val < t.val := by omega
          simp [hst, hslt]
      conv_lhs =>
        arg 2
        ext s
        rw [hterm s]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t]
      simp
    have hsum : (∑ s : Fin k, if s.val < t.val then d s else 0) = -d t := by
      rw [eq_neg_iff_add_eq_zero, ← hsplit, hd]
    rw [hsum, neg_neg]

/-- **Theorem 1** (`\label{2k-cycletheorem}`, Equation (5) `\label{cyclcondition.1}`,
`main.tex:157-165`, sharp closed-non-backtracking-walk form; see `README.md#formalization-notes`):
Let $H = \mathrm{qcParityCheckMatrix}\ a\ M$ be a parity-check matrix of a non-binary QC-LDPC code
$\mathcal{C}$ with $a_u \ne 0$ for all $u \in \mathbb{Z}_n$. For any $k \ge 1$, block-row sequence
$i_0, \ldots, i_{k-1}$, and block-column sequence $j_0, \ldots, j_{k-1}$, there exists a closed
non-backtracking alternating walk of length $2k$ in `(qcParityCheckMatrix a M).tannerGraph` along
$(i_t, j_t)$ if and only if $(i_t, j_t)$ is a closed block path in $H$ satisfying
$$\prod_{t=0}^{k-1} \left(D^{(a_{i_t, j_t})} \circ (D^{(a_{i_t, j_{t+1}})})^\Gamma\right) =
  D^{(0)}.$$
For $k \ge 4$, this condition does not imply existence of a *simple* $2k$-cycle (`Walk.IsCycle`),
as witnessed by `theorem_2k_cycle_simple_counterexample_k4`. -/
theorem theorem_2k_cycle [NeZero n] [Field F] {k : ℕ} [NeZero k]
    {a : ZMod n → F} (ha : ∀ u, a u ≠ 0) (M : Matrix ρ κ (ZMod n))
    (rowSeq : Fin k → ρ) (colSeq : Fin k → κ) :
    (∃ (rSeq : Fin k → ZMod n) (cSeq : Fin k → ZMod n),
      IsClosedNonBacktrackingTannerWalk a M rowSeq rSeq colSeq cSeq) ↔
    (IsClosedBlockPath rowSeq colSeq ∧
      blockCycleProd a M rowSeq colSeq = circShiftDiag a 0) := by
  constructor
  · rintro ⟨rSeq, cSeq, hadj1, hadj2, hcolNe, hrowNe⟩
    have h1 : ∀ t : Fin k, cSeq t = rSeq t + M (rowSeq t) (colSeq t) := fun t ↦
      (qcParityCheckMatrix_tannerGraph_adj_iff ha M _ _ _ _).mp (hadj1 t)
    have h2 : ∀ t : Fin k,
        cSeq (cycNext t) = rSeq t + M (rowSeq t) (colSeq (cycNext t)) := fun t ↦
      (qcParityCheckMatrix_tannerGraph_adj_iff ha M _ _ _ _).mp (hadj2 t)
    refine ⟨⟨fun t hrow ↦ ?_, fun t hcol ↦ ?_⟩, ?_⟩
    · apply hrowNe t
      ext
      · exact hrow
      · have hc1 := h2 t
        have hc2 := h1 (cycNext t)
        rw [hrow] at hc1
        exact add_right_cancel (hc1.symm.trans hc2)
    · apply hcolNe t
      ext
      · exact hcol
      · have hc1 := h1 t
        have hc2 := h2 t
        rw [← hcol] at hc2
        exact hc1.trans hc2.symm
    · rw [blockCycleProd_eq_circShiftDiag_zero_iff ha]
      have hdiff : ∀ t : Fin k,
          M (rowSeq t) (colSeq t) - M (rowSeq t) (colSeq (cycNext t)) =
            -(cSeq (cycNext t) - cSeq t) := fun t ↦ by
        rw [h1 t, h2 t]
        ring
      simp_rw [hdiff, Finset.sum_neg_distrib, sum_cycNext_sub_self, neg_zero]
  · rintro ⟨⟨hrowNe, hcolNe⟩, hprod⟩
    rw [blockCycleProd_eq_circShiftDiag_zero_iff ha] at hprod
    have hsum_neg :
        (∑ t : Fin k, (M (rowSeq t) (colSeq (cycNext t)) - M (rowSeq t) (colSeq t))) = 0 := by
      have : (∑ t : Fin k, (M (rowSeq t) (colSeq (cycNext t)) - M (rowSeq t) (colSeq t))) =
          -(∑ t : Fin k, (M (rowSeq t) (colSeq t) - M (rowSeq t) (colSeq (cycNext t)))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [this, hprod, neg_zero]
    obtain ⟨cSeq, hcSeq⟩ := fin_telescope_exists
      (fun t ↦ M (rowSeq t) (colSeq (cycNext t)) - M (rowSeq t) (colSeq t)) hsum_neg
    refine ⟨fun t ↦ cSeq t - M (rowSeq t) (colSeq t), cSeq, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [qcParityCheckMatrix_tannerGraph_adj_iff ha]
      ring
    · intro t
      rw [qcParityCheckMatrix_tannerGraph_adj_iff ha]
      dsimp only
      have hct : cSeq (cycNext t) = cSeq t + (cSeq (cycNext t) - cSeq t) := by ring
      rw [hct, hcSeq t]
      ring
    · intro t h
      exact hcolNe t (congrArg Prod.fst h)
    · intro t h
      exact hrowNe t (congrArg Prod.fst h)

/-- **Counterexample to the literal simple-$2k$-cycle reading of Theorem 1**
(`\label{2k-cycletheorem}`, `main.tex:157-162`, `arXiv:2608.16761v1`; see
`README.md#formalization-notes`):
For $n = 3 \ge 3$, $m = 1 < t = 2$ (the $2 \times 3$ zero model matrix $M = 0$ over $\mathbb{Z}_3$),
any field $F$, and nonzero diagonal entries $a_u = 1$, there exists a length-$8$ ($k = 4$) closed
block path satisfying Equation (5) (`blockCycleProd = D^{(0)}`), yet every connected component of
`(qcParityCheckMatrix a M).tannerGraph` has only $5$ vertices ($K_{2,3}$), so no simple $8$-cycle
(`w.IsCycle ∧ w.length = 8`) exists in `(qcParityCheckMatrix a M).tannerGraph`. -/
theorem theorem_2k_cycle_simple_counterexample_k4 [Field F] :
    let a : ZMod 3 → F := fun _ ↦ 1
    let M : Matrix (Fin 2) (Fin 3) (ZMod 3) := 0
    (∀ u, a u ≠ 0) ∧
      (∃ (rowSeq : Fin 4 → Fin 2) (colSeq : Fin 4 → Fin 3),
        IsClosedBlockPath rowSeq colSeq ∧
        blockCycleProd a M rowSeq colSeq = circShiftDiag a 0) ∧
      ¬ ∃ (v : (Fin 3 × ZMod 3) ⊕ (Fin 2 × ZMod 3))
          (w : (qcParityCheckMatrix a M).tannerGraph.Walk v v),
          w.IsCycle ∧ w.length = 8 := by
  dsimp only
  let a : ZMod 3 → F := fun _ ↦ 1
  let M : Matrix (Fin 2) (Fin 3) (ZMod 3) := 0
  have ha : ∀ u : ZMod 3, a u ≠ 0 := fun _ ↦ one_ne_zero
  refine ⟨ha, ?_, ?_⟩
  · refine ⟨fun t ↦ if t.val % 2 = 0 then 0 else 1,
      fun t ↦ if t.val % 2 = 0 then 0 else 1, ?_, ?_⟩
    · refine ⟨fun t ↦ by fin_cases t <;> decide, fun t ↦ by fin_cases t <;> decide⟩
    · rw [blockCycleProd_eq_circShiftDiag_zero_iff ha]
      simp
  · let coord : (Fin 3 × ZMod 3) ⊕ (Fin 2 × ZMod 3) → ZMod 3 := Sum.elim Prod.snd Prod.snd
    have hadj_coord : ∀ {x y : (Fin 3 × ZMod 3) ⊕ (Fin 2 × ZMod 3)},
        (qcParityCheckMatrix a M).tannerGraph.Adj x y → coord x = coord y := by
      intro x y hxy
      rcases x with ⟨j, c⟩ | ⟨i, r⟩ <;> rcases y with ⟨j', c'⟩ | ⟨i', r'⟩
      · exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ _ _).mp hxy)
      · have h := (qcParityCheckMatrix_tannerGraph_adj_iff ha M j c i' r').mp hxy
        simpa [coord, M] using h
      · have h := (qcParityCheckMatrix_tannerGraph_adj_iff ha M j' c' i r).mp hxy.symm
        simpa [coord, M] using h.symm
      · exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ _ _).mp hxy)
    have hsupp_coord : ∀ {x y : (Fin 3 × ZMod 3) ⊕ (Fin 2 × ZMod 3)}
        (p : (qcParityCheckMatrix a M).tannerGraph.Walk x y) {u},
        u ∈ p.support → coord u = coord x := by
      intro x y p
      induction p with
      | nil =>
        intro u hu
        simp only [Walk.support_nil, List.mem_singleton] at hu
        rw [hu]
      | cons hxy _ ih =>
        intro u hu
        simp only [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · rfl
        · exact (ih hu').trans (hadj_coord hxy).symm
    rintro ⟨v, w, hw, hlen⟩
    have hsub :
        w.support.tail.toFinset ⊆ Finset.univ.filter (fun u ↦ coord u = coord v) := by
      intro u hu
      rw [List.mem_toFinset] at hu
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ u, hsupp_coord w (List.mem_of_mem_tail hu)⟩
    have hcard_le := Finset.card_le_card hsub
    have hcard_tail : w.support.tail.toFinset.card = 8 := by
      rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, Walk.length_support, hlen]
    have hcard_fiber :
        ∀ z : ZMod 3,
          (Finset.univ.filter
            (fun u : (Fin 3 × ZMod 3) ⊕ (Fin 2 × ZMod 3) ↦ coord u = z)).card = 5 := by
      decide
    rw [hcard_tail, hcard_fiber (coord v)] at hcard_le
    omega

end ParityCheckAndCycles

/-! ### 3. Corollary 1: 4-Cycle Freeness in `Matrix.tannerGraph` -/

section FourCycleCorollary

variable {n : ℕ} {ρ κ F : Type*}

/-- Every simple $4$-cycle (`w.IsCycle ∧ w.length = 4`) in the Tanner graph
`(qcParityCheckMatrix a M).tannerGraph` induces two distinct block-rows $i_0 \ne i_1$ and two
distinct block-columns $j_0 \ne j_1$ satisfying
$M_{i_1, j_0} - M_{i_0, j_0} = M_{i_1, j_1} - M_{i_0, j_1}$ in $\mathbb{Z}_n$. -/
theorem exists_fourCycle_eq_of_tannerGraph_isCycle [Zero F] {a : ZMod n → F}
    (ha : ∀ u, a u ≠ 0) (M : Matrix ρ κ (ZMod n))
    {v₀ : (κ × ZMod n) ⊕ (ρ × ZMod n)}
    {w : (qcParityCheckMatrix a M).tannerGraph.Walk v₀ v₀}
    (hw : w.IsCycle) (hlen : w.length = 4) :
    ∃ (i₀ i₁ : ρ) (j₀ j₁ : κ),
      i₀ ≠ i₁ ∧ j₀ ≠ j₁ ∧ M i₁ j₀ - M i₀ j₀ = M i₁ j₁ - M i₀ j₁ := by
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, p⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rename_i v₁ v₂ v₃
    have hnodup : ([v₁, v₂, v₃, v₀] : List ((κ × ZMod n) ⊕ (ρ × ZMod n))).Nodup := by
      simpa [Walk.support] using hw.support_nodup
    have hv₀_ne_v₂ : v₀ ≠ v₂ := by
      intro h
      subst h
      simp at hnodup
    have hv₁_ne_v₃ : v₁ ≠ v₃ := by
      intro h
      subst h
      simp at hnodup
    rcases v₀ with ⟨j₀, c₀⟩ | ⟨i₀, r₀⟩
    · rcases v₁ with ⟨_, _⟩ | ⟨i₀, r₀⟩
      · exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ _ _).mp h₁)
      · rcases v₂ with ⟨j₁, c₁⟩ | ⟨_, _⟩
        · rcases v₃ with ⟨_, _⟩ | ⟨i₁, r₁⟩
          · exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ _ _).mp h₃)
          · have hadj₁ : c₀ = r₀ + M i₀ j₀ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₀ c₀ i₀ r₀).mp h₁
            have hadj₂ : c₁ = r₀ + M i₀ j₁ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₁ c₁ i₀ r₀).mp h₂.symm
            have hadj₃ : c₁ = r₁ + M i₁ j₁ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₁ c₁ i₁ r₁).mp h₃
            have hadj₄ : c₀ = r₁ + M i₁ j₀ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₀ c₀ i₁ r₁).mp h₄.symm
            have hi : i₀ ≠ i₁ := by
              intro h
              apply hv₁_ne_v₃
              congr 1
              ext
              · exact h
              · subst h
                exact add_right_cancel (hadj₂.symm.trans hadj₃)
            have hj : j₀ ≠ j₁ := by
              intro h
              apply hv₀_ne_v₂
              congr 1
              ext
              · exact h
              · subst h
                exact hadj₁.trans hadj₂.symm
            refine ⟨i₀, i₁, j₀, j₁, hi, hj, ?_⟩
            have h₀ : r₀ - r₁ = M i₁ j₀ - M i₀ j₀ := by
              have : (r₀ + M i₀ j₀) - (r₁ + M i₁ j₀) = 0 := by rw [← hadj₁, ← hadj₄, sub_self]
              calc
                r₀ - r₁ = ((r₀ + M i₀ j₀) - (r₁ + M i₁ j₀)) + (M i₁ j₀ - M i₀ j₀) := by ring
                _ = M i₁ j₀ - M i₀ j₀ := by rw [this, zero_add]
            have h₁' : r₀ - r₁ = M i₁ j₁ - M i₀ j₁ := by
              have : (r₀ + M i₀ j₁) - (r₁ + M i₁ j₁) = 0 := by rw [← hadj₂, ← hadj₃, sub_self]
              calc
                r₀ - r₁ = ((r₀ + M i₀ j₁) - (r₁ + M i₁ j₁)) + (M i₁ j₁ - M i₀ j₁) := by ring
                _ = M i₁ j₁ - M i₀ j₁ := by rw [this, zero_add]
            exact h₀.symm.trans h₁'
        · exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ _ _).mp h₂)
    · rcases v₁ with ⟨j₀, c₀⟩ | ⟨_, _⟩
      · rcases v₂ with ⟨_, _⟩ | ⟨i₁, r₁⟩
        · exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ _ _).mp h₂)
        · rcases v₃ with ⟨j₁, c₁⟩ | ⟨_, _⟩
          · have hadj₁ : c₀ = r₀ + M i₀ j₀ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₀ c₀ i₀ r₀).mp h₁.symm
            have hadj₂ : c₀ = r₁ + M i₁ j₀ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₀ c₀ i₁ r₁).mp h₂
            have hadj₃ : c₁ = r₁ + M i₁ j₁ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₁ c₁ i₁ r₁).mp h₃.symm
            have hadj₄ : c₁ = r₀ + M i₀ j₁ :=
              (qcParityCheckMatrix_tannerGraph_adj_iff ha M j₁ c₁ i₀ r₀).mp h₄
            have hi : i₀ ≠ i₁ := by
              intro h
              apply hv₀_ne_v₂
              congr 1
              ext
              · exact h
              · subst h
                exact add_right_cancel (hadj₁.symm.trans hadj₂)
            have hj : j₀ ≠ j₁ := by
              intro h
              apply hv₁_ne_v₃
              congr 1
              ext
              · exact h
              · subst h
                exact hadj₂.trans hadj₃.symm
            refine ⟨i₀, i₁, j₀, j₁, hi, hj, ?_⟩
            have h₀ : r₀ - r₁ = M i₁ j₀ - M i₀ j₀ := by
              have : (r₀ + M i₀ j₀) - (r₁ + M i₁ j₀) = 0 := by rw [← hadj₁, ← hadj₂, sub_self]
              calc
                r₀ - r₁ = ((r₀ + M i₀ j₀) - (r₁ + M i₁ j₀)) + (M i₁ j₀ - M i₀ j₀) := by ring
                _ = M i₁ j₀ - M i₀ j₀ := by rw [this, zero_add]
            have h₁' : r₀ - r₁ = M i₁ j₁ - M i₀ j₁ := by
              have : (r₀ + M i₀ j₁) - (r₁ + M i₁ j₁) = 0 := by rw [← hadj₄, ← hadj₃, sub_self]
              calc
                r₀ - r₁ = ((r₀ + M i₀ j₁) - (r₁ + M i₁ j₁)) + (M i₁ j₁ - M i₀ j₁) := by ring
                _ = M i₁ j₁ - M i₀ j₁ := by rw [this, zero_add]
            exact h₀.symm.trans h₁'
          · exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ _ _).mp h₃)
      · exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ _ _).mp h₁)
  · simp only [Walk.length_cons] at hlen
    omega

/-- Conversely, any pair of distinct block-rows $i_0 \ne i_1$ and distinct block-columns
$j_0 \ne j_1$ satisfying $M_{i_1, j_0} - M_{i_0, j_0} = M_{i_1, j_1} - M_{i_0, j_1}$ in
$\mathbb{Z}_n$ yields a simple $4$-cycle (`w.IsCycle ∧ w.length = 4`) in the Tanner graph
`(qcParityCheckMatrix a M).tannerGraph`. -/
theorem exists_tannerGraph_fourCycle_of_eq [Zero F] {a : ZMod n → F}
    (ha : ∀ u, a u ≠ 0) (M : Matrix ρ κ (ZMod n))
    {i₀ i₁ : ρ} {j₀ j₁ : κ} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hM : M i₁ j₀ - M i₀ j₀ = M i₁ j₁ - M i₀ j₁) :
    ∃ (v : (κ × ZMod n) ⊕ (ρ × ZMod n))
      (w : (qcParityCheckMatrix a M).tannerGraph.Walk v v),
      w.IsCycle ∧ w.length = 4 := by
  let r₀ : ZMod n := 0
  let r₁ : ZMod n := M i₀ j₀ - M i₁ j₀
  let c₀ : ZMod n := M i₀ j₀
  let c₁ : ZMod n := M i₀ j₁
  let v₀ : (κ × ZMod n) ⊕ (ρ × ZMod n) := .inl (j₀, c₀)
  let v₁ : (κ × ZMod n) ⊕ (ρ × ZMod n) := .inr (i₀, r₀)
  let v₂ : (κ × ZMod n) ⊕ (ρ × ZMod n) := .inl (j₁, c₁)
  let v₃ : (κ × ZMod n) ⊕ (ρ × ZMod n) := .inr (i₁, r₁)
  have h₁ : (qcParityCheckMatrix a M).tannerGraph.Adj v₀ v₁ := by
    rw [qcParityCheckMatrix_tannerGraph_adj_iff ha]
    simp [c₀, r₀]
  have h₂ : (qcParityCheckMatrix a M).tannerGraph.Adj v₁ v₂ := by
    rw [adj_comm, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    simp [c₁, r₀]
  have h₃ : (qcParityCheckMatrix a M).tannerGraph.Adj v₂ v₃ := by
    rw [qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₁, r₁]
    calc
      M i₀ j₁ = M i₁ j₁ - (M i₁ j₁ - M i₀ j₁) := by ring
      _ = M i₁ j₁ - (M i₁ j₀ - M i₀ j₀) := by rw [← hM]
      _ = M i₀ j₀ - M i₁ j₀ + M i₁ j₁ := by ring
  have h₄ : (qcParityCheckMatrix a M).tannerGraph.Adj v₃ v₀ := by
    rw [adj_comm, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₀, r₁]
    ring
  let w : (qcParityCheckMatrix a M).tannerGraph.Walk v₀ v₀ :=
    .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))
  refine ⟨v₀, w, ?_, rfl⟩
  have hnodup : w.support.tail.Nodup := by
    dsimp [w, Walk.support, v₀, v₁, v₂, v₃]
    simp [hi, hj.symm]
  have hcircuit : w.IsCircuit :=
    { ne_nil := by simp [w]
      edges_nodup := by
        dsimp [w, Walk.edges, v₀, v₁, v₂, v₃]
        simp [hi, hj, hj.symm] }
  exact ⟨hcircuit, hnodup⟩

/-- **Corollary 1** (`\label{4-cyclecoro}`, `main.tex:233-238`, general index version):
There does not exist a $4$-cycle in the Tanner graph of $H = \mathrm{qcParityCheckMatrix}\ a\ M$
if and only if
$$(a_{i_1, j_0} - a_{i_0, j_0}) \ne (a_{i_1, j_1} - a_{i_0, j_1}) \pmod{n}$$
for all distinct block-rows $i_0 \ne i_1$ and distinct block-columns $j_0 \ne j_1$. -/
theorem corollary_4_cycle_free [Zero F] {a : ZMod n → F} (ha : ∀ u, a u ≠ 0)
    (M : Matrix ρ κ (ZMod n)) :
    (¬ ∃ (v : (κ × ZMod n) ⊕ (ρ × ZMod n))
        (w : (qcParityCheckMatrix a M).tannerGraph.Walk v v),
        w.IsCycle ∧ w.length = 4) ↔
    (∀ (i₀ i₁ : ρ) (j₀ j₁ : κ),
      i₀ ≠ i₁ → j₀ ≠ j₁ → M i₁ j₀ - M i₀ j₀ ≠ M i₁ j₁ - M i₀ j₁) := by
  constructor
  · intro hno i₀ i₁ j₀ j₁ hi hj hM
    exact hno (exists_tannerGraph_fourCycle_of_eq ha M hi hj hM)
  · rintro hcond ⟨v, w, hw, hlen⟩
    obtain ⟨i₀, i₁, j₀, j₁, hi, hj, hM⟩ :=
      exists_fourCycle_eq_of_tannerGraph_isCycle ha M hw hlen
    exact hcond i₀ i₁ j₀ j₁ hi hj hM

/-- **Corollary 1** (`\label{4-cyclecoro}`, `main.tex:233-238`, ordered index version
$0 \le i_0 < i_1 \le m$ and $0 \le j_0 < j_1 \le t$):
For linearly ordered block-row and block-column index types (such as `Fin (m + 1)` and
`Fin (t + 1)`), there does not exist a $4$-cycle in the Tanner graph of
$H = \mathrm{qcParityCheckMatrix}\ a\ M$ if and only if
$$(a_{i_1, j_0} - a_{i_0, j_0}) \ne (a_{i_1, j_1} - a_{i_0, j_1}) \pmod{n}$$
for all $i_0 < i_1$ and $j_0 < j_1$. -/
theorem corollary_4_cycle_free_ordered [Zero F] [LinearOrder ρ] [LinearOrder κ]
    {a : ZMod n → F} (ha : ∀ u, a u ≠ 0) (M : Matrix ρ κ (ZMod n)) :
    (¬ ∃ (v : (κ × ZMod n) ⊕ (ρ × ZMod n))
        (w : (qcParityCheckMatrix a M).tannerGraph.Walk v v),
        w.IsCycle ∧ w.length = 4) ↔
    (∀ (i₀ i₁ : ρ) (j₀ j₁ : κ),
      i₀ < i₁ → j₀ < j₁ → M i₁ j₀ - M i₀ j₀ ≠ M i₁ j₁ - M i₀ j₁) := by
  rw [corollary_4_cycle_free ha M]
  constructor
  · intro h i₀ i₁ j₀ j₁ hi hj
    exact h i₀ i₁ j₀ j₁ (ne_of_lt hi) (ne_of_lt hj)
  · intro h i₀ i₁ j₀ j₁ hi hj
    rcases lt_or_gt_of_ne hi with hi' | hi' <;> rcases lt_or_gt_of_ne hj with hj' | hj'
    · exact h i₀ i₁ j₀ j₁ hi' hj'
    · intro hM
      exact h i₀ i₁ j₁ j₀ hi' hj' hM.symm
    · intro hM
      apply h i₁ i₀ j₀ j₁ hi' hj'
      have : -(M i₁ j₀ - M i₀ j₀) = -(M i₁ j₁ - M i₀ j₁) := congrArg Neg.neg hM
      calc
        M i₀ j₀ - M i₁ j₀ = -(M i₁ j₀ - M i₀ j₀) := by ring
        _ = -(M i₁ j₁ - M i₀ j₁) := this
        _ = M i₀ j₁ - M i₁ j₁ := by ring
    · intro hM
      apply h i₁ i₀ j₁ j₀ hi' hj'
      have : -(M i₁ j₁ - M i₀ j₁) = -(M i₁ j₀ - M i₀ j₀) := congrArg Neg.neg hM.symm
      calc
        M i₀ j₁ - M i₁ j₁ = -(M i₁ j₁ - M i₀ j₁) := by ring
        _ = -(M i₁ j₀ - M i₀ j₀) := this
        _ = M i₀ j₀ - M i₁ j₀ := by ring

/-- Since `H.tannerGraph` is bipartite, it contains no closed walk of length $3$. -/
theorem tannerGraph_walk_length_ne_three [Zero F] {α β : Type*}
    (H : Matrix α β F) {v : β ⊕ α} (w : H.tannerGraph.Walk v v) :
    w.length ≠ 3 := by
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, p⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · rename_i v₁ v₂
    rcases v with i | j <;> rcases v₁ with i₁ | j₁ <;> rcases v₂ with i₂ | j₂
    · exact False.elim ((Matrix.tannerGraph_adj_inl_inl H _ _).mp h₁)
    · exact False.elim ((Matrix.tannerGraph_adj_inl_inl H _ _).mp h₁)
    · exact False.elim ((Matrix.tannerGraph_adj_inl_inl H _ _).mp h₃)
    · exact False.elim ((Matrix.tannerGraph_adj_inr_inr H _ _).mp h₂)
    · exact False.elim ((Matrix.tannerGraph_adj_inl_inl H _ _).mp h₂)
    · exact False.elim ((Matrix.tannerGraph_adj_inr_inr H _ _).mp h₃)
    · exact False.elim ((Matrix.tannerGraph_adj_inr_inr H _ _).mp h₁)
    · exact False.elim ((Matrix.tannerGraph_adj_inr_inr H _ _).mp h₁)
  · simp only [Walk.length_cons]
    omega

/-- In any bipartite Tanner graph `H.tannerGraph`, the absence of $4$-cycles implies that every
cycle has length at least $5$ (in fact $6$), so the extended girth satisfies
`4 < H.tannerGraph.egirth`. -/
theorem four_lt_egirth_tannerGraph_of_no_fourCycle [Zero F] {α β : Type*}
    (H : Matrix α β F)
    (hno4 : ¬ ∃ (v : β ⊕ α) (w : H.tannerGraph.Walk v v), w.IsCycle ∧ w.length = 4) :
    4 < H.tannerGraph.egirth := by
  have hle : (5 : ℕ∞) ≤ H.tannerGraph.egirth := by
    rw [SimpleGraph.le_egirth]
    intro v w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := tannerGraph_walk_length_ne_three H w
    have hne4 : w.length ≠ 4 := fun h4 ↦ hno4 ⟨v, w, hw, h4⟩
    have h5 : 5 ≤ w.length := by omega
    exact_mod_cast h5
  exact lt_of_lt_of_le (by decide : (4 : ℕ∞) < 5) hle

/-- If `H.tannerGraph` has no $4$-cycles and is not acyclic, then its girth (`SimpleGraph.girth`)
satisfies `4 < H.tannerGraph.girth`. -/
theorem four_lt_girth_tannerGraph_of_no_fourCycle [Zero F] {α β : Type*}
    (H : Matrix α β F)
    (hno4 : ¬ ∃ (v : β ⊕ α) (w : H.tannerGraph.Walk v v), w.IsCycle ∧ w.length = 4)
    (hacyc : ¬ H.tannerGraph.IsAcyclic) :
    4 < H.tannerGraph.girth := by
  obtain ⟨v, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hacyc
  rw [hlen]
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hne3 : w.length ≠ 3 := tannerGraph_walk_length_ne_three H w
  have hne4 : w.length ≠ 4 := fun h4 ↦ hno4 ⟨v, w, hw, h4⟩
  omega

end FourCycleCorollary

end Papers.arxiv_2608_16761
