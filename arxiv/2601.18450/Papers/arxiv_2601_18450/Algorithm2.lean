module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamolidin K. Abdurakhmanov, "On the
   existence of heavy columns in binary matrices with distinct rows", arXiv:2601.18450v1,
   https://arxiv.org/abs/2601.18450v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18450.Algorithm1
public import Papers.arxiv_2601_18450.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Algorithm $A_2$, Base Cases, and Formal Disproof of Theorem 2

This module formalizes Section 6 (`main.tex:280-423`) of Jamolidin K. Abdurakhmanov,
*On the Existence of Heavy Columns in Binary Matrices with Distinct Rows* (`arXiv:2601.18450v1`).

We formalize Algorithm $A_2$ (`main.tex:285-327`) faithfully line-by-line, prove every sound
base-case and structural lemma from Section 6 (Base Cases 1--3, the top-level bound
`|M_k^0| ≥ 2`, the sequential-reduction evaluation `A_2(S) = false`, and the concrete
observations from the Remark at `main.tex:416-423`), and formally refute Theorem 2
(Section 6, `main.tex:330-332`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2601_18450.algA2Loop`, `algA2`: faithful computable formalization of
  Algorithm 2 (`A_2(M, m, n)`, `main.tex:285-327`).
* `Papers.arxiv_2601_18450.counterexampleMatrix`: minimal `5 × 4` counterexample to
  Theorem 2.
* `Papers.arxiv_2601_18450.counterexampleMatrixNoZeroRow`: `5 × 5` cyclic counterexample to
  Theorem 2 having neither all-zero columns nor all-zero rows.
* `Papers.arxiv_2601_18450.algA2NoLine0`, `counterexampleMatrixNoLine0`: diagnostic variant
  showing that removing lines 0--1 (`m = 1 and n > 1`) still leaves Theorem 2 false due to
  recursive triggering of lines 13--15 (`|M_k^0| = 1`).

## Main results

* `algA2_one_col_eq_true_iff`: Base Case 1 (`n = 1`, `main.tex:337`).
* `hasHeavyCol_of_one_row_no_all_zero_col`: Base Case 2 (`m = 1`, `main.tex:339`).
* `isHeavyCol_of_colCount_zero_eq_one`: Base Case 3 (`|M_k^0| = 1`, `main.tex:341-347`).
* `two_le_colCount_zero_of_not_hasHeavyCol`: top-level bound (`main.tex:349-351`).
* `algA2_seqReductionResult_eq_false_of_unpaired`: sequential reduction returns `false`
  (`main.tex:381`).
* `counterexample_theorem_2`, `counterexample_theorem_2_all_col_perms`, `theorem_2_false`:
  formal refutation of Theorem 2 (Section 6, `main.tex:330-332`) under all standing
  and local hypotheses.
* `theorem_2_hypotheses_nonvacuity`: unconditional non-degenerate joint-hypothesis witness.
* `remark_one_row_all_zero_algA2_true`, `remark_conjugate_lemma_requires_distinct_rows`:
  formal verification of concrete examples in the Remark (`main.tex:416-423`).
-/

public section

namespace Papers.arxiv_2601_18450

/-- Helper implementing the ordered `for k = 1 to n` loop of Algorithm 2 (lines 10--32,
`main.tex:303-325`): for each column `k` in `ks`, if `|M_k^0| = 1` it immediately returns
`true` (lines 13--15); otherwise it returns `false` if any non-empty `K ∈ S_k` has no heavy
column (lines 19--23) or fails the recursive call (lines 24--30), continuing to the remaining
columns and returning `true` if all iterations pass (line 32). -/
@[expose] def algA2Loop {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) (Fin 2))
    (recCall : ∀ {d : ℕ}, Matrix (Fin d) (Fin (n + 1)) (Fin 2) → Bool) :
    List (Fin (n + 2)) → Bool
  | [] => true
  | k :: ks =>
    if colCount M k 0 = 1 then true
    else if (if colCount M k 0 = 0 then false else !hasHeavyColBool (reduce M k 0)) ||
            (if colCount M k 1 = 0 then false else !hasHeavyColBool (reduce M k 1)) then false
    else if (if colCount M k 0 = 0 then false else !recCall (reduce M k 0)) ||
            (if colCount M k 1 = 0 then false else !recCall (reduce M k 1)) then false
    else algA2Loop M recCall ks

/-- Algorithm 2 (`A_2(M, m, n)`, `main.tex:285-327`):
- Lines 0--2: if `m = 1` and `n > 1`, return `true`.
- Lines 3--9: if `n = 1`, return `true` iff the single column is heavy.
- Lines 10--32: run `algA2Loop` over `k = 0, ..., n - 1`. -/
@[expose] def algA2 : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) (Fin 2) → Bool
  | _, 0, _ => false
  | _, 1, M => decide (IsHeavyCol M 0)
  | m, n + 2, M =>
    if m = 1 then true
    else algA2Loop M (fun K ↦ algA2 K) (List.finRange (n + 2))

/-- Base Case 1 of Section 6 (`main.tex:337`): when `n = 1`, `algA2 M = true` iff the unique
column is heavy. -/
theorem algA2_one_col_eq_true_iff {m : ℕ} (M : Matrix (Fin m) (Fin 1) (Fin 2)) :
    algA2 M = true ↔ IsHeavyCol M 0 := by
  simp [algA2]

/-- Lines 0--2 of Algorithm 2 (`main.tex:293-295`): when `m = 1` and `n ≥ 2`, `algA2` returns
`true`. -/
theorem algA2_one_row_eq_true {n : ℕ} (M : Matrix (Fin 1) (Fin n) (Fin 2)) (hn : 2 ≤ n) :
    algA2 M = true := by
  match n, hn with
  | n' + 2, _ => simp [algA2]

/-- Base Case 2 of Section 6 (`main.tex:339`): a `1 × n` (`n ≥ 1`) binary matrix with no
all-zero columns has a heavy column (indeed every column equals `[1]`). -/
theorem hasHeavyCol_of_one_row_no_all_zero_col {n : ℕ} (M : Matrix (Fin 1) (Fin n) (Fin 2))
    (hn : 1 ≤ n) (hnozero : HasNoAllZeroCol M) :
    HasHeavyCol M := by
  let k : Fin n := ⟨0, hn⟩
  rcases hnozero k with ⟨i, hi⟩
  have h1pos : 0 < colCount M k 1 := (colCount_pos_iff M k 1).mpr ⟨i, hi⟩
  have hsum := colCount_zero_add_one M k
  refine ⟨k, ?_⟩
  rw [isHeavyCol_iff]
  omega

/-- Base Case 3 of Section 6 (`main.tex:341-347`): if `m ≥ 2` and exactly one row has `0` in
column `k` (`|M_k^0| = 1`), then column `k` has `m - 1 ≥ ⌈m/2⌉` ones and is therefore
heavy. -/
theorem isHeavyCol_of_colCount_zero_eq_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hm : 2 ≤ m) (k : Fin n) (h1 : colCount M k 0 = 1) :
    IsHeavyCol M k := by
  have hsum := colCount_zero_add_one M k
  rw [isHeavyCol_iff]
  omega

/-- General-case top-level bound (`main.tex:349-351`): if `m ≥ 2` and `M` has no heavy column,
then every column has at least `2` zeros (`|M_k^0| ≥ 2`), so lines 13--15 do not trigger at
the top level. -/
theorem two_le_colCount_zero_of_not_hasHeavyCol {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin 2)) (hm : 2 ≤ m) (hno : ¬ HasHeavyCol M) (k : Fin n) :
    2 ≤ colCount M k 0 := by
  have hnot : ¬ IsHeavyCol M k := fun h ↦ hno ⟨k, h⟩
  have hsum := colCount_zero_add_one M k
  rw [isHeavyCol_iff] at hnot
  omega

/-- Base-case evaluation of sequential reduction under Algorithm 2 (`main.tex:381`): if row
`r` is unpaired with respect to column `l`, then `algA2` returns `false` on the `m' × 1`
sequential reduction result `M^{(n)}`. -/
theorem algA2_seqReductionResult_eq_false_of_unpaired {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) (Fin 2)} {l : Fin (n + 1)} {r : Fin m}
    (hunp : IsUnpairedRow M l r) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    algA2 (seqReductionResult M r l ord).mat = false := by
  have hnot := seqReductionResult_not_heavy_of_unpaired hunp ord
  cases h : algA2 (seqReductionResult M r l ord).mat
  · rfl
  · exact absurd ((algA2_one_col_eq_true_iff _).mp h) hnot

/-- Minimal `5 × 4` counterexample to Theorem 2 (`thm:main2`, `main.tex:330-332`):
rows `1100`, `0110`, `0011`, `1001`, `0000`. All 5 rows are distinct, all 4 columns are
distinct, every column has weight `2` (hence no all-zero column and no heavy column since
`2 < 3 = ⌈5/2⌉`), yet `algA2 counterexampleMatrix = true`. -/
@[expose] def counterexampleMatrix : Matrix (Fin 5) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- Concrete counterexample refuting Theorem 2 (`thm:main2`, `main.tex:330-332`):
`counterexampleMatrix` (`5 × 4`) satisfies all hypotheses of Theorem 2 (`m ≥ 1`, `n ≥ 1`,
distinct rows, distinct columns, no all-zero columns, and `algA2 = true`) while having no
heavy column. -/
theorem counterexample_theorem_2 :
    Function.Injective counterexampleMatrix ∧
    Function.Injective counterexampleMatrix.transpose ∧
    HasNoAllZeroCol counterexampleMatrix ∧
    algA2 counterexampleMatrix = true ∧
    ¬ HasHeavyCol counterexampleMatrix :=
  ⟨matrix_injective_of_all counterexampleMatrix (by decide),
   matrix_injective_of_all counterexampleMatrix.transpose (by decide),
   hasNoAllZeroCol_of_all counterexampleMatrix (by decide),
   by decide,
   by decide⟩

/-- Column-order independence of the counterexample: for every column permutation `σ` of
`Fin 4`, `algA2` still returns `true` on `counterexampleMatrix` with columns permuted by `σ`.
Thus the refutation of Theorem 2 is independent of column processing order in line 10. -/
theorem counterexample_theorem_2_all_col_perms (σ : Equiv.Perm (Fin 4)) :
    algA2 (counterexampleMatrix.submatrix id σ) = true := by
  have hall :
      (List.finRange 4).all (fun a ↦
        ((List.finRange 4).filter (· != a)).all fun b ↦
          ((List.finRange 4).filter fun x ↦ x != a && x != b).all fun c ↦
            ((List.finRange 4).filter fun x ↦ x != a && x != b && x != c).all fun d ↦
              algA2 (counterexampleMatrix.submatrix id fun j : Fin 4 ↦
                match j.1 with
                | 0 => a
                | 1 => b
                | 2 => c
                | _ => d)) = true := by
    decide
  have hmem_a : σ 0 ∈ List.finRange 4 := List.mem_finRange _
  have hmem_b : σ 1 ∈ (List.finRange 4).filter (· != σ 0) := by
    simp only [List.mem_filter, List.mem_finRange, bne_iff_ne, true_and]
    exact fun h ↦ absurd (σ.injective h) (by decide)
  have hmem_c : σ 2 ∈ (List.finRange 4).filter (fun x ↦ x != σ 0 && x != σ 1) := by
    simp only [List.mem_filter, List.mem_finRange, Bool.and_eq_true, bne_iff_ne, true_and]
    exact ⟨fun h ↦ absurd (σ.injective h) (by decide),
      fun h ↦ absurd (σ.injective h) (by decide)⟩
  have hmem_d : σ 3 ∈ (List.finRange 4).filter (fun x ↦ x != σ 0 && x != σ 1 && x != σ 2) := by
    simp only [List.mem_filter, List.mem_finRange, Bool.and_eq_true, bne_iff_ne, true_and]
    exact ⟨⟨fun h ↦ absurd (σ.injective h) (by decide),
      fun h ↦ absurd (σ.injective h) (by decide)⟩,
      fun h ↦ absurd (σ.injective h) (by decide)⟩
  have hres :=
    List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp
          (List.all_eq_true.mp hall (σ 0) hmem_a)
          (σ 1) hmem_b)
        (σ 2) hmem_c)
      (σ 3) hmem_d
  have hfun :
      (fun j : Fin 4 ↦ match j.1 with | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | _ => σ 3) =
        (σ : Fin 4 → Fin 4) := by
    funext ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  rwa [hfun] at hres

/-- Formal disproof of Theorem 2 (`thm:main2`, `main.tex:330-332`, `arXiv:2601.18450v1`) under
standard Lean axioms: the exact literal universally quantified statement of Theorem 2,
retaining all standing and local hypotheses (`m ≥ 1`, `n ≥ 1`, distinct rows, distinct
columns, no all-zero columns, and `algA2 M = true`), is false. -/
theorem theorem_2_false :
    ¬ (∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)),
        1 ≤ m → 1 ≤ n →
        Function.Injective M →
        Function.Injective M.transpose →
        HasNoAllZeroCol M →
        algA2 M = true →
        HasHeavyCol M) := by
  intro hthm
  rcases counterexample_theorem_2 with ⟨hrows, hcols, hnozero, hA2, hnoheavy⟩
  exact hnoheavy (hthm counterexampleMatrix (by omega) (by omega) hrows hcols hnozero hA2)

/-- Alternative `5 × 5` cyclic counterexample to Theorem 2 (`11000`, `01100`, `00110`,
`00011`, `10001`) demonstrating that Theorem 2 remains false even when all-zero rows are
also forbidden. -/
@[expose] def counterexampleMatrixNoZeroRow : Matrix (Fin 5) (Fin 5) (Fin 2) :=
  Matrix.of fun i j ↦
    if j.1 = i.1 ∨ j.1 = (i.1 + 1) % 5 then 1 else 0

/-- `counterexampleMatrixNoZeroRow` (`5 × 5`) satisfies all hypotheses of Theorem 2 plus the
additional requirement of having no all-zero rows, yet `algA2 = true` and it has no heavy
column. -/
theorem counterexample_theorem_2_no_zero_row :
    Function.Injective counterexampleMatrixNoZeroRow ∧
    Function.Injective counterexampleMatrixNoZeroRow.transpose ∧
    HasNoAllZeroCol counterexampleMatrixNoZeroRow ∧
    (∀ i : Fin 5, ∃ j : Fin 5, counterexampleMatrixNoZeroRow i j = 1) ∧
    algA2 counterexampleMatrixNoZeroRow = true ∧
    ¬ HasHeavyCol counterexampleMatrixNoZeroRow :=
  ⟨matrix_injective_of_all counterexampleMatrixNoZeroRow (by decide),
   matrix_injective_of_all counterexampleMatrixNoZeroRow.transpose (by decide),
   hasNoAllZeroCol_of_all counterexampleMatrixNoZeroRow (by decide),
   hasNoAllZeroCol_of_all counterexampleMatrixNoZeroRow.transpose (by decide),
   by decide,
   by decide⟩

/-- Diagnostic variant of Algorithm 2 omitting lines 0--2 (`if m = 1 and n > 1 then return True`)
while retaining the key condition in lines 13--15 (`if |M_k^0| = 1 then return True`). -/
@[expose] def algA2NoLine0 : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) (Fin 2) → Bool
  | _, 0, _ => false
  | _, 1, M => decide (IsHeavyCol M 0)
  | _, n + 2, M => algA2Loop M (fun K ↦ algA2NoLine0 K) (List.finRange (n + 2))

/-- `5 × 4` matrix (`0000`, `0101`, `0110`, `1001`, `1010`) demonstrating that lines 13--15
(`|M_k^0| = 1 → return True`) alone invalidate Theorem 2 even when lines 0--2 are removed. -/
@[expose] def counterexampleMatrixNoLine0 : Matrix (Fin 5) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 1 => 1
    | 1, 3 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | 3, 3 => 1
    | 4, 0 => 1
    | 4, 2 => 1
    | _, _ => 0

/-- Even without lines 0--2 (`m = 1 and n > 1`), Algorithm 2's key condition `|M_k^0| = 1`
in lines 13--15 produces a false positive on `counterexampleMatrixNoLine0`. -/
theorem theorem_2_no_line0_false :
    Function.Injective counterexampleMatrixNoLine0 ∧
    Function.Injective counterexampleMatrixNoLine0.transpose ∧
    HasNoAllZeroCol counterexampleMatrixNoLine0 ∧
    algA2NoLine0 counterexampleMatrixNoLine0 = true ∧
    ¬ HasHeavyCol counterexampleMatrixNoLine0 :=
  ⟨matrix_injective_of_all counterexampleMatrixNoLine0 (by decide),
   matrix_injective_of_all counterexampleMatrixNoLine0.transpose (by decide),
   hasNoAllZeroCol_of_all counterexampleMatrixNoLine0 (by decide),
   by decide,
   by decide⟩

/-- Unconditional non-degenerate standing-hypothesis non-vacuity witness for Theorem 2:
`positiveWitnessMatrix` (`4 × 3`) satisfies `m ≥ 2`, `n ≥ 2`, distinct rows, distinct columns,
no all-zero columns, `algA2 = true`, and `HasHeavyCol`. -/
theorem theorem_2_hypotheses_nonvacuity :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) (Fin 2)),
      2 ≤ m ∧ 2 ≤ n ∧
      Function.Injective M ∧
      Function.Injective M.transpose ∧
      HasNoAllZeroCol M ∧
      algA2 M = true ∧
      HasHeavyCol M :=
  ⟨4, 3, positiveWitnessMatrix, by omega, by omega,
    matrix_injective_of_all positiveWitnessMatrix (by decide),
    matrix_injective_of_all positiveWitnessMatrix.transpose (by decide),
    hasNoAllZeroCol_of_all positiveWitnessMatrix (by decide),
    by decide,
    ⟨0, by decide⟩⟩

/-- Remark (`main.tex:419`): for `m = 1` and `n ≥ 2`, the `1 × n` all-zero matrix has no
heavy column, yet `algA2` returns `true` at lines 0--1. -/
theorem remark_one_row_all_zero_algA2_true {n : ℕ} (hn : 2 ≤ n) :
    let M : Matrix (Fin 1) (Fin n) (Fin 2) := Matrix.of fun _ _ ↦ 0
    algA2 M = true ∧ ¬ HasHeavyCol M := by
  dsimp only
  set M : Matrix (Fin 1) (Fin n) (Fin 2) := Matrix.of fun _ _ ↦ 0
  refine ⟨algA2_one_row_eq_true M hn, ?_⟩
  rintro ⟨k, hk⟩
  have h1 : colCount M k 1 = 0 := by
    rw [colCount_eq_zero_iff]
    intro _
    simp [M]
  have hsum := colCount_zero_add_one M k
  rw [isHeavyCol_iff] at hk
  omega

/-- Remark (`main.tex:421`): distinctness of rows is essential in Lemma 1 (`lem:conjugate`):
the `3 × 1` matrix with rows `[0], [0], [1]` has a conjugate row for every `0`-row, yet
has more zeros (`2`) than ones (`1`). -/
theorem remark_conjugate_lemma_requires_distinct_rows :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) (Fin 2)),
      (∀ (k : Fin n) (t : Fin m), M t k = 0 → ∃ s : Fin m, IsConjugateRow M k t s) ∧
      ∃ k : Fin n, ¬ IsHeavyCol M k := by
  let M : Matrix (Fin 3) (Fin 1) (Fin 2) :=
    Matrix.of fun i _ ↦ if i.1 = 2 then 1 else 0
  refine ⟨3, 1, M, ?_, 0, ?_⟩
  · intro k t ht0
    rw [Fin.eq_zero k] at ht0 ⊢
    refine ⟨⟨2, by omega⟩, (isConjugateRow_iff M 0 t ⟨2, by omega⟩).mpr ⟨?_, ?_, ?_⟩⟩
    · intro heq
      rw [heq] at ht0
      simp [M] at ht0
    · rw [ht0]
      simp [M]
    · intro j hj
      exact absurd (Fin.eq_zero j) hj
  · decide

end Papers.arxiv_2601_18450

end
