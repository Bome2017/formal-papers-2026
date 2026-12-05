module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_21390.AtomicCount

import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot

/-!
# Computational Complexity of Evaluating $d_{\mathfrak{N}}$

Formalization of the generator-matrix row-space characterization and the $O(n^3)$
field-operation complexity bound for evaluating the $\mathfrak{N}$-induced distance
$d_{\mathfrak{N}}(S, T)$:

1. **Generator matrix row space and stacking identity (`Section 5.4`)**:
   `Papers.arxiv_2603_21390.rowSpace` and `Papers.arxiv_2603_21390.stackRows`, proving
   $\dim_F(\mathrm{rowSpace}\,A) = \mathrm{rk}(A)$ (`finrank_rowSpace_eq_rank`),
   $\mathrm{rowSpace}\binom{A_S}{A_T} = \mathrm{rowSpace}\,A_S \sqcup \mathrm{rowSpace}\,A_T$
   (`rowSpace_stackRows`), the intersection dimension formula
   $\dim_F(S \cap T) = \mathrm{rk}(A_S) + \mathrm{rk}(A_T) - \mathrm{rk}\binom{A_S}{A_T}$
   (`finrank_inf_rowSpace_eq`), and the rank-based formula for $d_{\mathfrak{N}}(S, T)$
   (`atomicDist_rowSpace_eq`).
2. **Instrumented Gauss–Jordan rank algorithm (`Section 5.4`)**: computable Gauss–Jordan
   elimination `Papers.arxiv_2603_21390.rowReduceCounted` and
   `Papers.arxiv_2603_21390.rankWithOps`, verified against `Matrix.IsPivotedBy` and
   `Matrix.IsReducedRowEchelon` to return `A.rank` (`rankWithOps_fst_eq_rank`) in at most
   $7 m n \min\{m, n\}$ field operations (`rankWithOps_snd_le`, sharpening
   $6 m n \min\{m, n\} + m n$ via `rankWithOps_snd_le_add`).
3. **Iterative evaluation of $f(d)$ and $d_{\mathfrak{N}}(S, T)$ in $O(n^3)$ operations
   (`Section 5.4`)**: `Papers.arxiv_2603_21390.evalAtomicCount` computing `atomicDecompCount q d`
   in $O(d)$ arithmetic steps (`evalAtomicCount_fst_eq`, `evalAtomicCount_snd_le`,
   `evalAtomicCount_isBigO`), and `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators`
   computing $d_{\mathfrak{N}}(S, T)$ from generator matrices
   (`evalAtomicDistFromGenerators_fst_eq`)
   in at most $60 n^3$ operations whenever $1 \le n$ and $m_S, m_T \le n$
   (`evalAtomicDistFromGenerators_snd_le`), yielding $O(n^3)$ worst-case complexity
   (`worstCaseEvalOps_isBigO`, `evalAtomicDistFromGenerators_isBigO`).

## Main declarations

- `Papers.arxiv_2603_21390.rowSpace`, `Papers.arxiv_2603_21390.rowSpace_def`,
  `Papers.arxiv_2603_21390.stackRows`,
  `Papers.arxiv_2603_21390.stackRows_def`, `Papers.arxiv_2603_21390.stackRows_castAdd`,
  `Papers.arxiv_2603_21390.stackRows_natAdd`,
  `Papers.arxiv_2603_21390.finrank_rowSpace_eq_rank`,
  `Papers.arxiv_2603_21390.rowSpace_stackRows`,
  `Papers.arxiv_2603_21390.finrank_inf_rowSpace_eq`,
  `Papers.arxiv_2603_21390.atomicDist_rowSpace_eq`:
  generator-matrix row spaces, vertical stacking, and rank-based formula for $d_{\mathfrak{N}}$.
- `Papers.arxiv_2603_21390.rowReduceCounted`, `Papers.arxiv_2603_21390.rowReduceCounted_def`,
  `Papers.arxiv_2603_21390.span_rowReduceCounted`,
  `Papers.arxiv_2603_21390.length_rowReduceCounted_ofFn`,
  `Papers.arxiv_2603_21390.rankWithOps`, `Papers.arxiv_2603_21390.rankWithOps_def`,
  `Papers.arxiv_2603_21390.rankWithOps_fst_eq_rank`,
  `Papers.arxiv_2603_21390.rankWithOps_snd_le_add`,
  `Papers.arxiv_2603_21390.rankWithOps_snd_le`:
  instrumented Gauss–Jordan elimination, rank correctness, and $O(mn\min\{m,n\})$ bound.
- `Papers.arxiv_2603_21390.evalAtomicCount`, `Papers.arxiv_2603_21390.evalAtomicCount_def`,
  `Papers.arxiv_2603_21390.evalAtomicCount_fst_eq`,
  `Papers.arxiv_2603_21390.evalAtomicCount_snd_eq`,
  `Papers.arxiv_2603_21390.evalAtomicCount_snd_le`,
  `Papers.arxiv_2603_21390.evalAtomicCount_isBigO`,
  `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators`,
  `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators_def`,
  `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators_fst_eq`,
  `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators_snd_le`,
  `Papers.arxiv_2603_21390.worstCaseEvalOps`, `Papers.arxiv_2603_21390.worstCaseEvalOps_def`,
  `Papers.arxiv_2603_21390.le_worstCaseEvalOps`, `Papers.arxiv_2603_21390.worstCaseEvalOps_le`,
  `Papers.arxiv_2603_21390.worstCaseEvalOps_isBigO`,
  `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators_isBigO`:
  $O(d)$ iterative evaluator for $f(d)$ and $O(n^3)$ evaluator for $d_{\mathfrak{N}}(S, T)$.
- `Papers.arxiv_2603_21390.exists_evalAtomicDistFromGenerators_fin_three_zmod_two`:
  concrete non-vacuity witness over $\mathbb{F}_2^3$.

## Source correspondence

- `arXiv:2603.21390`:
  - Section 5.4 (lines 622–662): `rowSpace`, `stackRows`, `finrank_rowSpace_eq_rank`,
    `rowSpace_stackRows`, `finrank_inf_rowSpace_eq`, `atomicDist_rowSpace_eq`,
    `rowReduceCounted`, `rankWithOps`, `rankWithOps_fst_eq_rank`, `rankWithOps_snd_le`,
    `evalAtomicCount`, `evalAtomicDistFromGenerators`, `evalAtomicDistFromGenerators_fst_eq`,
    `evalAtomicDistFromGenerators_snd_le`, `worstCaseEvalOps_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section RowSpaceAndStacking

/-- The row space of an $m \times n$ matrix $A$ over $F$, defined as the $F$-linear span of the
rows of $A$ in $F^n$. -/
def rowSpace {F : Type*} {m n : ℕ} [Semiring F] (A : Matrix (Fin m) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range A.row)

/-- Definitional expansion of `Papers.arxiv_2603_21390.rowSpace`. -/
theorem rowSpace_def {F : Type*} {m n : ℕ} [Semiring F] (A : Matrix (Fin m) (Fin n) F) :
    rowSpace A = Submodule.span F (Set.range A.row) := rfl

/-- Vertical concatenation $\binom{A_S}{A_T}$ of two generator matrices with $n$ columns. -/
def stackRows {F : Type*} {mS mT n : ℕ}
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    Matrix (Fin (mS + mT)) (Fin n) F :=
  Matrix.of (Fin.addCases A_S A_T)

/-- Definitional expansion of `Papers.arxiv_2603_21390.stackRows`. -/
theorem stackRows_def {F : Type*} {mS mT n : ℕ}
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    stackRows A_S A_T = Matrix.of (Fin.addCases A_S A_T) := rfl

/-- Entries in the top block of `stackRows A_S A_T` agree with `A_S`. -/
@[simp, grind =]
theorem stackRows_castAdd {F : Type*} {mS mT n : ℕ}
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F)
    (i : Fin mS) (j : Fin n) :
    stackRows A_S A_T (Fin.castAdd mT i) j = A_S i j := by
  rw [stackRows_def, Matrix.of_apply]
  change Fin.addCases (fun r ↦ A_S r) (fun r ↦ A_T r) (Fin.castAdd mT i) j = A_S i j
  rw [Fin.addCases_left]

/-- Entries in the bottom block of `stackRows A_S A_T` agree with `A_T`. -/
@[simp, grind =]
theorem stackRows_natAdd {F : Type*} {mS mT n : ℕ}
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F)
    (i : Fin mT) (j : Fin n) :
    stackRows A_S A_T (Fin.natAdd mS i) j = A_T i j := by
  rw [stackRows_def, Matrix.of_apply]
  change Fin.addCases (fun r ↦ A_S r) (fun r ↦ A_T r) (Fin.natAdd mS i) j = A_T i j
  rw [Fin.addCases_right]

/-- The dimension of the row space of a matrix over a field equals its rank:
$\dim_F(\mathrm{rowSpace}\,A) = \mathrm{rk}(A)$. -/
theorem finrank_rowSpace_eq_rank {F : Type*} {m n : ℕ} [Field F]
    (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (rowSpace A) = A.rank := by
  rw [rowSpace_def, Matrix.rank_eq_finrank_span_row]

/-- Stacking two generator matrices spans the sum of their row spaces:
$\mathrm{rowSpace}\binom{A_S}{A_T} = \mathrm{rowSpace}\,A_S \sqcup \mathrm{rowSpace}\,A_T$. -/
theorem rowSpace_stackRows {F : Type*} {mS mT n : ℕ} [Semiring F]
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    rowSpace (stackRows A_S A_T) = rowSpace A_S ⊔ rowSpace A_T := by
  have hrange : Set.range (stackRows A_S A_T).row = Set.range A_S.row ∪ Set.range A_T.row := by
    ext v
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i₁ => exact Or.inl ⟨i₁, by ext j; simp⟩
      | right i₂ => exact Or.inr ⟨i₂, by ext j; simp⟩
    · rintro (⟨i₁, rfl⟩ | ⟨i₂, rfl⟩)
      · exact ⟨Fin.castAdd mT i₁, by ext j; simp⟩
      · exact ⟨Fin.natAdd mS i₂, by ext j; simp⟩
  rw [rowSpace_def, rowSpace_def, rowSpace_def, hrange, Submodule.span_union]

/-- Grassmann intersection dimension identity in terms of matrix ranks:
$\dim_F(\mathrm{rowSpace}\,A_S \cap \mathrm{rowSpace}\,A_T) =
\mathrm{rk}(A_S) + \mathrm{rk}(A_T) - \mathrm{rk}\binom{A_S}{A_T}$. -/
theorem finrank_inf_rowSpace_eq {F : Type*} {mS mT n : ℕ} [Field F]
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    Module.finrank F ↥(rowSpace A_S ⊓ rowSpace A_T) =
      A_S.rank + A_T.rank - (stackRows A_S A_T).rank := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace A_S) (rowSpace A_T)
  rw [← rowSpace_stackRows, finrank_rowSpace_eq_rank, finrank_rowSpace_eq_rank,
    finrank_rowSpace_eq_rank] at hgrass
  omega

/-- Closed-form expression for the $\mathfrak{N}$-induced distance between generator-matrix row
spaces over a finite field:
$d_{\mathfrak{N}}(\mathrm{rowSpace}\,A_S, \mathrm{rowSpace}\,A_T) =
f(\mathrm{rk}\,A_S) + f(\mathrm{rk}\,A_T) -
2\,f\bigl(\mathrm{rk}\,A_S + \mathrm{rk}\,A_T - \mathrm{rk}\binom{A_S}{A_T}\bigr)$. -/
theorem atomicDist_rowSpace_eq {F : Type*} {mS mT n : ℕ} [Field F] [Finite F]
    (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    atomicDist (rowSpace A_S) (rowSpace A_T) =
      (atomicDecompCount (Nat.card F) A_S.rank : ℝ) +
        (atomicDecompCount (Nat.card F) A_T.rank : ℝ) -
        2 * (atomicDecompCount (Nat.card F)
          (A_S.rank + A_T.rank - (stackRows A_S A_T).rank) : ℝ) := by
  rw [atomicDist_def, minAtomicCount_eq_atomicDecompCount, minAtomicCount_eq_atomicDecompCount,
    minAtomicCount_eq_atomicDecompCount, finrank_rowSpace_eq_rank, finrank_rowSpace_eq_rank,
    finrank_inf_rowSpace_eq]

end RowSpaceAndStacking

section InstrumentedGaussJordan

/-- Computable Gauss–Jordan elimination on a list of rows `L : List (Fin n → F)`, returning the
reduced pivot rows `(pivot column, reduced row)` together with the total count of field operations
(zero-tests, inversions, row scalings, and row eliminations). -/
def rowReduceCounted {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) : List (Fin n × (Fin n → F)) × ℕ :=
  let step : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ → Fin n →
      (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ :=
    fun s j ↦
      let pivs := s.1.1
      let rows := s.1.2
      let ops := s.2
      match rows.find? fun w ↦ decide (w j ≠ 0) with
      | none => ((pivs, rows), ops + rows.length)
      | some v =>
        let p := (v j)⁻¹ • v
        let stepOps := rows.length + 1 + n + 2 * n * pivs.length + 2 * n * rows.length
        ((pivs.map (fun q ↦ (q.1, q.2 - q.2 j • p)) ++ [(j, p)],
          rows.map fun w ↦ w - w j • p), ops + stepOps)
  let res := (List.finRange n).foldl step (([], L), 0)
  (res.1.1, res.2)

/-- Definitional expansion of `Papers.arxiv_2603_21390.rowReduceCounted`. -/
theorem rowReduceCounted_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) :
    rowReduceCounted L =
      let step : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ → Fin n →
          (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ :=
        fun s j ↦
          let pivs := s.1.1
          let rows := s.1.2
          let ops := s.2
          match rows.find? fun w ↦ decide (w j ≠ 0) with
          | none => ((pivs, rows), ops + rows.length)
          | some v =>
            let p := (v j)⁻¹ • v
            let stepOps := rows.length + 1 + n + 2 * n * pivs.length + 2 * n * rows.length
            ((pivs.map (fun q ↦ (q.1, q.2 - q.2 j • p)) ++ [(j, p)],
              rows.map fun w ↦ w - w j • p), ops + stepOps)
      let res := (List.finRange n).foldl step (([], L), 0)
      (res.1.1, res.2) := rfl

private def rowReduceCountedStep {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (j : Fin n) (s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ) :
    (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ :=
  let pivs := s.1.1
  let rows := s.1.2
  let ops := s.2
  match rows.find? fun w ↦ decide (w j ≠ 0) with
  | none => ((pivs, rows), ops + rows.length)
  | some v =>
    let p := (v j)⁻¹ • v
    let stepOps := rows.length + 1 + n + 2 * n * pivs.length + 2 * n * rows.length
    ((pivs.map (fun q ↦ (q.1, q.2 - q.2 j • p)) ++ [(j, p)],
      rows.map fun w ↦ w - w j • p), ops + stepOps)

private def rowReduceCountedAux {F : Type*} [Field F] [DecidableEq F] {n : ℕ} :
    List (Fin n) →
    (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ →
    (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ
  | [], s => s
  | j :: cs, s => rowReduceCountedAux cs (rowReduceCountedStep j s)

private lemma foldl_rowReduceCountedStep_eq_aux {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (cs : List (Fin n)) (s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ) :
    cs.foldl (fun st j ↦ rowReduceCountedStep j st) s = rowReduceCountedAux cs s := by
  induction cs generalizing s with
  | nil => rfl
  | cons j cs ih => exact ih _

private lemma rowReduceCountedStep_of_find?_eq_none {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {j : Fin n} {s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ}
    (h : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) = none) :
    rowReduceCountedStep j s = (s.1, s.2 + s.1.2.length) := by
  unfold rowReduceCountedStep
  dsimp only
  rw [h]

private lemma rowReduceCountedStep_of_find?_eq_some {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {j : Fin n} {s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ}
    {v : Fin n → F} (h : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) = some v) :
    rowReduceCountedStep j s =
      ((s.1.1.map (fun q ↦ (q.1, q.2 - q.2 j • (v j)⁻¹ • v)) ++ [(j, (v j)⁻¹ • v)],
        s.1.2.map fun w ↦ w - w j • (v j)⁻¹ • v),
       s.2 + (s.1.2.length + 1 + n + 2 * n * s.1.1.length + 2 * n * s.1.2.length)) := by
  unfold rowReduceCountedStep
  dsimp only
  rw [h]

private lemma rowReduceCounted_eq_aux {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) :
    rowReduceCounted L =
      ((rowReduceCountedAux (List.finRange n) (([], L), 0)).1.1,
        (rowReduceCountedAux (List.finRange n) (([], L), 0)).2) := by
  rw [rowReduceCounted_def]
  exact congrArg (fun r ↦ (r.1.1, r.2))
    (foldl_rowReduceCountedStep_eq_aux (List.finRange n) (([], L), 0))

private def IsRowReduceState {F : Type*} [Zero F] [One F] {n : ℕ} (cs : List (Fin n))
    (s : List (Fin n × (Fin n → F)) × List (Fin n → F)) : Prop :=
  (∀ q ∈ s.1, ∀ j ∈ cs, q.1 < j) ∧
  (s.1.map Prod.fst).Pairwise (· < ·) ∧
  (∀ q ∈ s.1, q.2 q.1 = 1) ∧
  (∀ q ∈ s.1, ∀ d, d < q.1 → q.2 d = 0) ∧
  (∀ q ∈ s.1, ∀ q' ∈ s.1, q'.1 ≠ q.1 → q.2 q'.1 = 0) ∧
  (∀ w ∈ s.2, ∀ d, d ∉ cs → w d = 0)

private lemma isRowReduceState_nil {F : Type*} [Zero F] [One F] {n : ℕ}
    (L : List (Fin n → F)) :
    IsRowReduceState (List.finRange n) (([], L) : List (Fin n × (Fin n → F)) × List (Fin n → F)) :=
  ⟨by simp, by simp, by simp, by simp, by simp, fun w _ d hd ↦ absurd (List.mem_finRange d) hd⟩

private lemma isRowReduceState_append_pivot {F : Type*} [NonAssocRing F] {n : ℕ}
    {cs : List (Fin n)} {j : Fin n} {s : List (Fin n × (Fin n → F)) × List (Fin n → F)}
    {p : Fin n → F} (hs : IsRowReduceState (j :: cs) s) (hgt : ∀ c ∈ cs, j < c)
    (hpj : p j = 1) (hp0 : ∀ d, d ∉ j :: cs → p d = 0) :
    IsRowReduceState cs
      (s.1.map (fun q ↦ (q.1, q.2 - q.2 j • p)) ++ [(j, p)], s.2.map fun w ↦ w - w j • p) := by
  obtain ⟨hpivot_lt, hpivot_pw, hself, hlt0, hne0, htodo0⟩ := hs
  have hplow : ∀ d : Fin n, d < j → p d = 0 := fun d hd ↦
    hp0 d fun h ↦ (List.mem_cons.mp h).elim hd.ne fun h ↦ (hgt d h).asymm hd
  have hppivot : ∀ q ∈ s.1, p q.1 = 0 := fun q hq ↦
    hplow q.1 (hpivot_lt q hq j List.mem_cons_self)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl) c hc
    exacts [hpivot_lt q hq c (List.mem_cons_of_mem _ hc), hgt c hc]
  · rw [List.map_append, List.map_map]
    refine List.pairwise_append.mpr ⟨hpivot_pw, by simp, ?_⟩
    simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton, Function.comp_apply]
    rintro _ ⟨q, hq, rfl⟩ _ rfl
    exact hpivot_lt q hq _ List.mem_cons_self
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl)
    exacts [by simp [hself q hq, hppivot q hq], hpj]
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl) d hd
    · simp [hlt0 q hq d hd, hplow d (hd.trans (hpivot_lt q hq j List.mem_cons_self))]
    · exact hplow d hd
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨a, ha, rfl⟩ | rfl) _ (⟨b, hb, rfl⟩ | rfl) hne
    · simp [hne0 a ha b hb hne, hppivot b hb]
    · simp [hpj]
    · exact hppivot b hb
    · exact absurd rfl hne
  · simp only [List.mem_map]
    rintro _ ⟨w, hw, rfl⟩ d hd
    rcases eq_or_ne d j with rfl | hne
    · simp [hpj]
    · have hdmem : d ∉ j :: cs := by simp [hne, hd]
      simp [htodo0 w hw d hdmem, hp0 d hdmem]

private lemma isRowReduceState_rowReduceCountedStep {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {cs : List (Fin n)} {j : Fin n}
    {s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ}
    (hs : IsRowReduceState (j :: cs) s.1) (hcs : (j :: cs).Pairwise (· < ·)) :
    IsRowReduceState cs (rowReduceCountedStep j s).1 := by
  rcases hfind : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) with _ | v
  · have hzero : ∀ w ∈ s.1.2, w j = 0 := by
      intro w hw
      simpa using List.find?_eq_none.mp hfind w hw
    rw [rowReduceCountedStep_of_find?_eq_none hfind]
    obtain ⟨hpivot_lt, hpivot_pw, hself, hlt0, hne0, htodo0⟩ := hs
    refine ⟨fun q hq c hc ↦ hpivot_lt q hq c (List.mem_cons_of_mem _ hc),
      hpivot_pw, hself, hlt0, hne0, fun w hw d hd ↦ ?_⟩
    rcases eq_or_ne d j with rfl | hne
    · exact hzero w hw
    · exact htodo0 w hw d (by simp [hne, hd])
  · have hv : v ∈ s.1.2 := List.mem_of_find?_eq_some hfind
    have hvj : v j ≠ 0 := by simpa using List.find?_some hfind
    rw [rowReduceCountedStep_of_find?_eq_some hfind]
    exact isRowReduceState_append_pivot hs (List.pairwise_cons.mp hcs).1
      (by simp [inv_mul_cancel₀ hvj]) fun d hd ↦ by simp [hs.2.2.2.2.2 v hv d hd]

private lemma isRowReduceState_rowReduceCountedAux {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {cs : List (Fin n)} {s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ}
    (hcs : cs.Pairwise (· < ·)) (hs : IsRowReduceState cs s.1) :
    IsRowReduceState [] (rowReduceCountedAux cs s).1 := by
  induction cs generalizing s with
  | nil => exact hs
  | cons j cs ih =>
    rw [rowReduceCountedAux]
    exact ih (List.pairwise_cons.mp hcs).2 (isRowReduceState_rowReduceCountedStep hs hcs)

private lemma isRowReduceState_rowReduceCountedAux_finRange {F : Type*} [Field F]
    [DecidableEq F] {n : ℕ} (L : List (Fin n → F)) :
    IsRowReduceState [] (rowReduceCountedAux (List.finRange n) (([], L), 0)).1 :=
  isRowReduceState_rowReduceCountedAux (List.pairwise_lt_finRange n) (isRowReduceState_nil L)

private lemma rowReduceCountedAux_snd_eq_zero {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) {w : Fin n → F}
    (hw : w ∈ (rowReduceCountedAux (List.finRange n) (([], L), 0)).1.2) : w = 0 := by
  funext d
  exact (isRowReduceState_rowReduceCountedAux_finRange L).2.2.2.2.2 w hw d (by simp)

private def countedRowSpan {F : Type*} [Semiring F] {n : ℕ}
    (s : List (Fin n × (Fin n → F)) × List (Fin n → F)) : Submodule F (Fin n → F) :=
  Submodule.span F {v | v ∈ s.1.map Prod.snd ++ s.2}

private lemma mem_countedRowSpan_of_mem_fst {F : Type*} [Semiring F] {n : ℕ}
    {s : List (Fin n × (Fin n → F)) × List (Fin n → F)} {q : Fin n × (Fin n → F)}
    (hq : q ∈ s.1) : q.2 ∈ countedRowSpan s :=
  Submodule.subset_span (List.mem_append_left _ (List.mem_map_of_mem hq))

private lemma mem_countedRowSpan_of_mem_snd {F : Type*} [Semiring F] {n : ℕ}
    {s : List (Fin n × (Fin n → F)) × List (Fin n → F)} {w : Fin n → F} (hw : w ∈ s.2) :
    w ∈ countedRowSpan s :=
  Submodule.subset_span (List.mem_append_right _ hw)

private lemma countedRowSpan_le {F : Type*} [Semiring F] {n : ℕ}
    {s : List (Fin n × (Fin n → F)) × List (Fin n → F)} {p : Submodule F (Fin n → F)}
    (h₁ : ∀ q ∈ s.1, q.2 ∈ p) (h₂ : ∀ w ∈ s.2, w ∈ p) : countedRowSpan s ≤ p := by
  refine Submodule.span_le.mpr fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hv
  obtain ⟨q, hq, rfl⟩ | hv := hv
  exacts [h₁ q hq, h₂ v hv]

private lemma countedRowSpan_append_pivot {F : Type*} [Ring F] {n : ℕ}
    {s : List (Fin n × (Fin n → F)) × List (Fin n → F)} {j : Fin n} {p : Fin n → F}
    (hp : p ∈ countedRowSpan s) :
    countedRowSpan ((s.1.map (fun q ↦ (q.1, q.2 - q.2 j • p)) ++ [(j, p)],
      s.2.map fun w ↦ w - w j • p)) = countedRowSpan s := by
  set s' : List (Fin n × (Fin n → F)) × List (Fin n → F) :=
    (s.1.map (fun q ↦ (q.1, q.2 - q.2 j • p)) ++ [(j, p)], s.2.map fun w ↦ w - w j • p)
  have hp' : p ∈ countedRowSpan s' := mem_countedRowSpan_of_mem_fst (q := (j, p)) (by simp [s'])
  refine le_antisymm (countedRowSpan_le ?_ ?_) (countedRowSpan_le (fun q hq ↦ ?_) fun w hw ↦ ?_)
  · simp only [s', List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl)
    exacts [sub_mem (mem_countedRowSpan_of_mem_fst hq) (Submodule.smul_mem _ _ hp), hp]
  · simp only [s', List.mem_map]
    rintro _ ⟨w, hw, rfl⟩
    exact sub_mem (mem_countedRowSpan_of_mem_snd hw) (Submodule.smul_mem _ _ hp)
  · have hq_sub : q.2 - q.2 j • p ∈ countedRowSpan s' :=
      mem_countedRowSpan_of_mem_fst (s := s') (List.mem_append_left _ (List.mem_map_of_mem hq))
    simpa using add_mem hq_sub (Submodule.smul_mem _ (q.2 j) hp')
  · have hw_sub : w - w j • p ∈ countedRowSpan s' :=
      mem_countedRowSpan_of_mem_snd (s := s') (List.mem_map_of_mem hw)
    simpa using add_mem hw_sub (Submodule.smul_mem _ (w j) hp')

private lemma countedRowSpan_rowReduceCountedStep {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (j : Fin n) (s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ) :
    countedRowSpan (rowReduceCountedStep j s).1 = countedRowSpan s.1 := by
  rcases hfind : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) with _ | v
  · rw [rowReduceCountedStep_of_find?_eq_none hfind]
  · rw [rowReduceCountedStep_of_find?_eq_some hfind]
    exact countedRowSpan_append_pivot
      (Submodule.smul_mem _ _ (mem_countedRowSpan_of_mem_snd (List.mem_of_find?_eq_some hfind)))

private lemma countedRowSpan_rowReduceCountedAux {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (cs : List (Fin n)) (s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ) :
    countedRowSpan (rowReduceCountedAux cs s).1 = countedRowSpan s.1 := by
  induction cs generalizing s with
  | nil => rfl
  | cons j cs ih => rw [rowReduceCountedAux, ih, countedRowSpan_rowReduceCountedStep]

/-- Instrumented Gauss–Jordan elimination preserves the row space: the reduced pivot rows span the
same subspace as the input list of rows `L`. -/
theorem span_rowReduceCounted {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) :
    Submodule.span F {v | v ∈ (rowReduceCounted L).1.map Prod.snd} =
      Submodule.span F {v | v ∈ L} := by
  rw [rowReduceCounted_eq_aux]
  dsimp only
  have hend : countedRowSpan (rowReduceCountedAux (List.finRange n) (([], L), 0)).1 =
      Submodule.span F {v | v ∈ L} := by
    rw [countedRowSpan_rowReduceCountedAux]
    simp [countedRowSpan]
  rw [← hend]
  refine le_antisymm
    (Submodule.span_le.mpr fun v hv ↦ Submodule.subset_span (List.mem_append_left _ hv))
    (countedRowSpan_le (fun q hq ↦ Submodule.subset_span (List.mem_map_of_mem hq)) fun w hw ↦ ?_)
  rw [rowReduceCountedAux_snd_eq_zero L hw]
  exact zero_mem _

private def rowReduceCountedMatrix {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) : Matrix (Fin (rowReduceCounted L).1.length) (Fin n) F :=
  Matrix.of fun i ↦ ((rowReduceCounted L).1.get i).2

private def rowReduceCountedPivot {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) : Fin (rowReduceCounted L).1.length → WithTop (Fin n) :=
  fun i ↦ (((rowReduceCounted L).1.get i).1 : WithTop (Fin n))

private lemma rowReduceCountedMatrix_apply {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) (i : Fin (rowReduceCounted L).1.length) :
    rowReduceCountedMatrix L i = ((rowReduceCounted L).1.get i).2 := rfl

private lemma strictMono_fst_get_rowReduceCounted {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (L : List (Fin n → F)) :
    StrictMono fun i : Fin (rowReduceCounted L).1.length ↦ ((rowReduceCounted L).1.get i).1 := by
  have hpw : ((rowReduceCounted L).1.map Prod.fst).Pairwise (· < ·) := by
    rw [rowReduceCounted_eq_aux]
    exact (isRowReduceState_rowReduceCountedAux_finRange L).2.1
  exact List.pairwise_iff_get.mp (List.pairwise_map.mp hpw)

private lemma rowReduceCounted_self {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) {q : Fin n × (Fin n → F)} (hq : q ∈ (rowReduceCounted L).1) :
    q.2 q.1 = 1 := by
  rw [rowReduceCounted_eq_aux] at hq
  exact (isRowReduceState_rowReduceCountedAux_finRange L).2.2.1 q hq

private lemma rowReduceCounted_eq_zero_of_lt {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) {q : Fin n × (Fin n → F)} (hq : q ∈ (rowReduceCounted L).1)
    {d : Fin n} (hd : d < q.1) : q.2 d = 0 := by
  rw [rowReduceCounted_eq_aux] at hq
  exact (isRowReduceState_rowReduceCountedAux_finRange L).2.2.2.1 q hq d hd

private lemma rowReduceCounted_eq_zero_of_ne {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) {q q' : Fin n × (Fin n → F)} (hq : q ∈ (rowReduceCounted L).1)
    (hq' : q' ∈ (rowReduceCounted L).1) (hne : q'.1 ≠ q.1) : q.2 q'.1 = 0 := by
  rw [rowReduceCounted_eq_aux] at hq hq'
  exact (isRowReduceState_rowReduceCountedAux_finRange L).2.2.2.2.1 q hq q' hq' hne

private lemma isLeadingEntry_rowReduceCountedMatrix {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (L : List (Fin n → F)) (i : Fin (rowReduceCounted L).1.length) :
    (rowReduceCountedMatrix L).IsLeadingEntry i ((rowReduceCounted L).1.get i).1 :=
  ⟨fun _ hd ↦ rowReduceCounted_eq_zero_of_lt L (List.get_mem _ _) hd, by
    rw [rowReduceCountedMatrix_apply, rowReduceCounted_self L (List.get_mem _ _)]
    exact one_ne_zero⟩

private lemma isPivotedBy_rowReduceCountedMatrix {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (L : List (Fin n → F)) :
    (rowReduceCountedMatrix L).IsPivotedBy (rowReduceCountedPivot L) := by
  refine Matrix.isPivotedBy_iff'.mpr ⟨?_, ?_, fun i ↦ Or.inr ⟨_, rfl, ?_⟩⟩
  · exact fun _ _ hii' ↦
      WithTop.coe_le_coe.mpr ((strictMono_fst_get_rowReduceCounted L).monotone hii')
  · exact fun _ _ _ _ hii' ↦
      WithTop.coe_lt_coe.mpr (strictMono_fst_get_rowReduceCounted L hii')
  · exact isLeadingEntry_rowReduceCountedMatrix L i

private lemma isReducedRowEchelon_rowReduceCountedMatrix {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (L : List (Fin n → F)) :
    (rowReduceCountedMatrix L).IsReducedRowEchelon where
  isRowEchelon := (isPivotedBy_rowReduceCountedMatrix L).isRowEchelon
  eq_one i c hc := by
    obtain rfl := (isLeadingEntry_rowReduceCountedMatrix L i).unique hc
    rw [rowReduceCountedMatrix_apply]
    exact rowReduceCounted_self L (List.get_mem _ _)
  eq_zero i i' c hii' hc := by
    obtain rfl := (isLeadingEntry_rowReduceCountedMatrix L i').unique hc
    rw [rowReduceCountedMatrix_apply]
    exact rowReduceCounted_eq_zero_of_ne L (List.get_mem _ _) (List.get_mem _ _)
      ((strictMono_fst_get_rowReduceCounted L).injective.ne hii'.ne')

private lemma rank_rowReduceCountedMatrix {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) :
    (rowReduceCountedMatrix L).rank = (rowReduceCounted L).1.length := by
  rw [(isPivotedBy_rowReduceCountedMatrix L).rank_eq]
  simp [rowReduceCountedPivot]

private lemma range_row_rowReduceCountedMatrix {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List (Fin n → F)) :
    Set.range (rowReduceCountedMatrix L).row = {v | v ∈ (rowReduceCounted L).1.map Prod.snd} := by
  ext v
  simp only [Set.mem_range, Matrix.row_apply', rowReduceCountedMatrix_apply, Set.mem_ofPred_eq,
    List.mem_map]
  simp [List.mem_iff_get]

/-- The number of pivots returned by `rowReduceCounted (List.ofFn A)` equals `A.rank`. -/
theorem length_rowReduceCounted_ofFn {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (rowReduceCounted (List.ofFn A)).1.length = A.rank := by
  have hrows : Set.range A.row = {v | v ∈ List.ofFn A} :=
    Set.ext fun v ↦ (List.mem_ofFn' A v).symm
  rw [← rank_rowReduceCountedMatrix, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row, range_row_rowReduceCountedMatrix, hrows,
    span_rowReduceCounted]

/-- Rank computation paired with its exact field-operation count via instrumented Gauss–Jordan
elimination on `List.ofFn A`. -/
def rankWithOps {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : ℕ × ℕ :=
  ((rowReduceCounted (List.ofFn A)).1.length, (rowReduceCounted (List.ofFn A)).2)

/-- Definitional expansion of `Papers.arxiv_2603_21390.rankWithOps`. -/
theorem rankWithOps_def {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    rankWithOps A =
      ((rowReduceCounted (List.ofFn A)).1.length, (rowReduceCounted (List.ofFn A)).2) := rfl

/-- The first component of `rankWithOps A` equals the matrix rank `A.rank`. -/
@[simp, grind =]
theorem rankWithOps_fst_eq_rank {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (rankWithOps A).1 = A.rank :=
  length_rowReduceCounted_ofFn A

private lemma rowReduceCountedAux_fst_length_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (cs : List (Fin n)) (s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ) :
    s.1.1.length ≤ (rowReduceCountedAux cs s).1.1.length := by
  induction cs generalizing s with
  | nil => exact le_rfl
  | cons j cs ih =>
    rw [rowReduceCountedAux]
    refine le_trans ?_ (ih _)
    rcases hfind : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) with _ | v
    · rw [rowReduceCountedStep_of_find?_eq_none hfind]
    · rw [rowReduceCountedStep_of_find?_eq_some hfind]
      simp

private lemma rowReduceCountedAux_ops_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (cs : List (Fin n)) (s : (List (Fin n × (Fin n → F)) × List (Fin n → F)) × ℕ) :
    (rowReduceCountedAux cs s).2 ≤
      s.2 + cs.length * s.1.2.length +
        ((rowReduceCountedAux cs s).1.1.length - s.1.1.length) *
          (1 + n + 2 * n * ((rowReduceCountedAux cs s).1.1.length + s.1.2.length)) := by
  induction cs generalizing s with
  | nil => simp [rowReduceCountedAux]
  | cons j cs ih =>
    rw [rowReduceCountedAux]
    have ih' := ih (rowReduceCountedStep j s)
    have hlen2 : (rowReduceCountedStep j s).1.2.length = s.1.2.length := by
      rcases hfind : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) with _ | v
      · rw [rowReduceCountedStep_of_find?_eq_none hfind]
      · rw [rowReduceCountedStep_of_find?_eq_some hfind]
        simp
    rw [hlen2] at ih'
    have hle_r : (rowReduceCountedStep j s).1.1.length ≤
        (rowReduceCountedAux cs (rowReduceCountedStep j s)).1.1.length :=
      rowReduceCountedAux_fst_length_le cs (rowReduceCountedStep j s)
    rcases hfind : s.1.2.find? (fun w ↦ decide (w j ≠ 0)) with _ | v
    · rw [rowReduceCountedStep_of_find?_eq_none hfind] at ih' ⊢
      dsimp only at ih' ⊢
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rw [rowReduceCountedStep_of_find?_eq_some hfind] at ih' hle_r ⊢
      dsimp only at ih' hle_r ⊢
      simp only [List.length_append, List.length_map, List.length_singleton] at ih' hle_r
      set r := (rowReduceCountedAux cs
        ((s.1.1.map (fun q ↦ (q.1, q.2 - q.2 j • (v j)⁻¹ • v)) ++ [(j, (v j)⁻¹ • v)],
          s.1.2.map fun w ↦ w - w j • (v j)⁻¹ • v),
         s.2 + (s.1.2.length + 1 + n + 2 * n * s.1.1.length + 2 * n * s.1.2.length))).1.1.length
      set m := s.1.2.length
      have hr_ge : s.1.1.length + 1 ≤ r := hle_r
      have hsub : r - s.1.1.length = 1 + (r - (s.1.1.length + 1)) := by omega
      have hstep_bound :
          1 + n + 2 * n * s.1.1.length + 2 * n * m ≤ 1 + n + 2 * n * (r + m) := by
        nlinarith
      calc (rowReduceCountedAux cs _).2
          ≤ s.2 + (m + 1 + n + 2 * n * s.1.1.length + 2 * n * m) +
              cs.length * m + (r - (s.1.1.length + 1)) * (1 + n + 2 * n * (r + m)) := ih'
        _ ≤ s.2 + m + (1 + n + 2 * n * (r + m)) + cs.length * m +
              (r - (s.1.1.length + 1)) * (1 + n + 2 * n * (r + m)) := by omega
        _ = s.2 + (cs.length + 1) * m +
              (1 + (r - (s.1.1.length + 1))) * (1 + n + 2 * n * (r + m)) := by ring
        _ = s.2 + (j :: cs).length * m +
              (r - s.1.1.length) * (1 + n + 2 * n * (r + m)) := by
            rw [List.length_cons, hsub]

/-- Additive $O(m n \min\{m, n\})$ operation bound for `rankWithOps A`:
`(rankWithOps A).2 ≤ 6 * m * n * min m n + m * n`. -/
theorem rankWithOps_snd_le_add {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (rankWithOps A).2 ≤ 6 * m * n * min m n + m * n := by
  have haux := rowReduceCountedAux_ops_le (List.finRange n) ((([] : List (Fin n × (Fin n → F))),
    List.ofFn A), 0)
  have hr_eq : (rowReduceCountedAux (List.finRange n) (([], List.ofFn A), 0)).1.1.length =
      A.rank := by
    have h1 := length_rowReduceCounted_ofFn A
    rw [rowReduceCounted_eq_aux] at h1
    exact h1
  have hops_eq : (rankWithOps A).2 =
      (rowReduceCountedAux (List.finRange n) (([], List.ofFn A), 0)).2 := by
    rw [rankWithOps_def, rowReduceCounted_eq_aux]
  have hlen_ofFn : (List.ofFn A).length = m := List.length_ofFn
  simp only [List.length_finRange, List.length_nil, Nat.sub_zero, zero_add] at haux
  rw [hr_eq, ← hops_eq, hlen_ofFn] at haux
  have hr_m : A.rank ≤ m := Matrix.rank_le_height A
  have hr_n : A.rank ≤ n := Matrix.rank_le_width A
  have hr_min : A.rank ≤ min m n := le_min hr_m hr_n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hr0 : A.rank = 0 := Nat.eq_zero_of_le_zero hr_m
    simpa [hr0] using haux
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hr0 : A.rank = 0 := Nat.eq_zero_of_le_zero hr_n
      simpa [hr0] using haux
    · have h1_mn : 1 ≤ m * n := Nat.mul_pos hm hn
      have hn_mn : n ≤ m * n := Nat.le_mul_of_pos_left n hm
      have hterm : 1 + n + 2 * n * (A.rank + m) ≤ 6 * m * n := by
        nlinarith
      calc (rankWithOps A).2
          ≤ n * m + A.rank * (1 + n + 2 * n * (A.rank + m)) := haux
        _ ≤ m * n + (min m n) * (6 * m * n) := by
            rw [mul_comm n m]
            exact Nat.add_le_add_left (Nat.mul_le_mul hr_min hterm) (m * n)
        _ = 6 * m * n * min m n + m * n := by ring

/-- Exact cubic-type $O(m n \min\{m, n\})$ operation bound for `rankWithOps A`:
`(rankWithOps A).2 ≤ 7 * m * n * min m n` for all dimensions `m, n : ℕ`. -/
theorem rankWithOps_snd_le {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (rankWithOps A).2 ≤ 7 * m * n * min m n := by
  have hadd := rankWithOps_snd_le_add A
  rcases Nat.eq_zero_or_pos (min m n) with hmin0 | hmin_pos
  · have hmn : m = 0 ∨ n = 0 := by omega
    rcases hmn with rfl | rfl <;> simpa using hadd
  · have hmn_le : m * n ≤ m * n * min m n := Nat.le_mul_of_pos_right (m * n) hmin_pos
    calc (rankWithOps A).2
        ≤ 6 * m * n * min m n + m * n := hadd
      _ ≤ 6 * m * n * min m n + m * n * min m n := Nat.add_le_add_left hmn_le _
      _ = 7 * m * n * min m n := by ring

end InstrumentedGaussJordan

section IterativeEvaluators

/-- Iterative $O(d)$ evaluator for the closed-form atomic decomposition count $f(d)$ over a
finite field of order $q$, returning `(atomicDecompCount q d, ops)` in `7 * d + 2` arithmetic
operations. -/
def evalAtomicCount (q d : ℕ) : ℕ × ℕ :=
  let qm1 := q - 1
  let qdRes : ℕ × ℕ := Nat.rec (1, 0) (fun _ acc ↦ (acc.1 * q, acc.2 + 1)) d
  let loopRes : ℕ × ℕ × ℕ × ℕ :=
    Nat.rec (1, 1, 1, 0)
      (fun k acc ↦
        (acc.1 * q, acc.2.1 * (qdRes.1 - acc.1),
          acc.2.2.1 * ((k + 1) * qm1), acc.2.2.2 + 6)) d
  (loopRes.2.1 / loopRes.2.2.1, 1 + qdRes.2 + loopRes.2.2.2 + 1)

/-- Definitional expansion of `Papers.arxiv_2603_21390.evalAtomicCount`. -/
theorem evalAtomicCount_def (q d : ℕ) :
    evalAtomicCount q d =
      let qm1 := q - 1
      let qdRes : ℕ × ℕ := Nat.rec (1, 0) (fun _ acc ↦ (acc.1 * q, acc.2 + 1)) d
      let loopRes : ℕ × ℕ × ℕ × ℕ :=
        Nat.rec (1, 1, 1, 0)
          (fun k acc ↦
            (acc.1 * q, acc.2.1 * (qdRes.1 - acc.1),
              acc.2.2.1 * ((k + 1) * qm1), acc.2.2.2 + 6)) d
      (loopRes.2.1 / loopRes.2.2.1, 1 + qdRes.2 + loopRes.2.2.2 + 1) := rfl

private lemma pow_rec_eq (q d : ℕ) :
    (Nat.rec (1, 0) (fun _ acc ↦ (acc.1 * q, acc.2 + 1)) d : ℕ × ℕ) = (q ^ d, d) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    change ((Nat.rec (1, 0) (fun _ acc ↦ (acc.1 * q, acc.2 + 1)) k : ℕ × ℕ).1 * q,
      (Nat.rec (1, 0) (fun _ acc ↦ (acc.1 * q, acc.2 + 1)) k : ℕ × ℕ).2 + 1) =
        (q ^ (k + 1), k + 1)
    rw [ih, pow_succ]

private lemma atomicLoop_rec_eq (q qd d : ℕ) :
    (Nat.rec (1, 1, 1, 0)
      (fun k acc ↦
        (acc.1 * q, acc.2.1 * (qd - acc.1),
          acc.2.2.1 * ((k + 1) * (q - 1)), acc.2.2.2 + 6)) d : ℕ × ℕ × ℕ × ℕ) =
      (q ^ d, ∏ i ∈ Finset.range d, (qd - q ^ i), d.factorial * (q - 1) ^ d, 6 * d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    change
      let prev : ℕ × ℕ × ℕ × ℕ :=
        Nat.rec (1, 1, 1, 0)
          (fun i acc ↦
            (acc.1 * q, acc.2.1 * (qd - acc.1),
              acc.2.2.1 * ((i + 1) * (q - 1)), acc.2.2.2 + 6)) k
      (prev.1 * q, prev.2.1 * (qd - prev.1),
        prev.2.2.1 * ((k + 1) * (q - 1)), prev.2.2.2 + 6) = _
    rw [ih]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (pow_succ q k).symm
    · exact (Finset.prod_range_succ _ k).symm
    · rw [Nat.factorial_succ, pow_succ (q - 1) k]
      ring
    · dsimp only
      omega

/-- The first component of `evalAtomicCount q d` equals `atomicDecompCount q d`. -/
@[simp, grind =]
theorem evalAtomicCount_fst_eq (q d : ℕ) :
    (evalAtomicCount q d).1 = atomicDecompCount q d := by
  rw [evalAtomicCount_def, pow_rec_eq]
  dsimp only
  rw [atomicLoop_rec_eq, atomicDecompCount_def]

/-- Exact operation count of `evalAtomicCount q d`: `7 * d + 2`. -/
theorem evalAtomicCount_snd_eq (q d : ℕ) :
    (evalAtomicCount q d).2 = 7 * d + 2 := by
  rw [evalAtomicCount_def, pow_rec_eq]
  dsimp only
  rw [atomicLoop_rec_eq]
  dsimp only
  omega

/-- Linear $O(d)$ operation bound for `evalAtomicCount q d`. -/
theorem evalAtomicCount_snd_le (q d : ℕ) :
    (evalAtomicCount q d).2 ≤ 12 * d + 4 := by
  rw [evalAtomicCount_snd_eq]
  omega

/-- Asymptotic $O(d)$ complexity of `evalAtomicCount q d` as $d \to \infty$. -/
theorem evalAtomicCount_isBigO (q : ℕ) :
    (fun d : ℕ ↦ ((evalAtomicCount q d).2 : ℝ)) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 9 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hle : (evalAtomicCount q d).2 ≤ 9 * d := by
    rw [evalAtomicCount_snd_eq]
    omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

/-- Algorithm evaluating the $\mathfrak{N}$-induced distance $d_{\mathfrak{N}}(S, T)$ from
generator matrices $A_S \in F^{m_S \times n}$ and $A_T \in F^{m_T \times n}$ over a finite field
of order $q$, returning `(value, ops)` where `ops` counts all field and arithmetic operations. -/
def evalAtomicDistFromGenerators {F : Type*} [Field F] [DecidableEq F] {mS mT n : ℕ}
    (q : ℕ) (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) : ℝ × ℕ :=
  let rS := rankWithOps A_S
  let rT := rankWithOps A_T
  let rPlus := rankWithOps (stackRows A_S A_T)
  let dI := rS.1 + rT.1 - rPlus.1
  let eS := evalAtomicCount q rS.1
  let eT := evalAtomicCount q rT.1
  let eI := evalAtomicCount q dI
  ((eS.1 : ℝ) + (eT.1 : ℝ) - 2 * (eI.1 : ℝ),
    rS.2 + rT.2 + rPlus.2 + eS.2 + eT.2 + eI.2 + 5)

/-- Definitional expansion of `Papers.arxiv_2603_21390.evalAtomicDistFromGenerators`. -/
theorem evalAtomicDistFromGenerators_def {F : Type*} [Field F] [DecidableEq F] {mS mT n : ℕ}
    (q : ℕ) (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    evalAtomicDistFromGenerators q A_S A_T =
      let rS := rankWithOps A_S
      let rT := rankWithOps A_T
      let rPlus := rankWithOps (stackRows A_S A_T)
      let dI := rS.1 + rT.1 - rPlus.1
      let eS := evalAtomicCount q rS.1
      let eT := evalAtomicCount q rT.1
      let eI := evalAtomicCount q dI
      ((eS.1 : ℝ) + (eT.1 : ℝ) - 2 * (eI.1 : ℝ),
        rS.2 + rT.2 + rPlus.2 + eS.2 + eT.2 + eI.2 + 5) := rfl

/-- Correctness of `evalAtomicDistFromGenerators`: when `q = Nat.card F`, the first component
equals `atomicDist (rowSpace A_S) (rowSpace A_T)`. -/
@[simp, grind =]
theorem evalAtomicDistFromGenerators_fst_eq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {mS mT n : ℕ} (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F) :
    (evalAtomicDistFromGenerators (Nat.card F) A_S A_T).1 =
      atomicDist (rowSpace A_S) (rowSpace A_T) := by
  rw [evalAtomicDistFromGenerators_def]
  dsimp only
  rw [rankWithOps_fst_eq_rank, rankWithOps_fst_eq_rank, rankWithOps_fst_eq_rank,
    evalAtomicCount_fst_eq, evalAtomicCount_fst_eq, evalAtomicCount_fst_eq,
    ← atomicDist_rowSpace_eq]

private lemma evalAtomicDistFromGenerators_snd_le_general {F : Type*} [Field F] [DecidableEq F]
    {mS mT n : ℕ} (q : ℕ) (A_S : Matrix (Fin mS) (Fin n) F)
    (A_T : Matrix (Fin mT) (Fin n) F) (hmS : mS ≤ n) (hmT : mT ≤ n) :
    (evalAtomicDistFromGenerators q A_S A_T).2 ≤ 28 * n ^ 3 + 21 * n + 11 := by
  rw [evalAtomicDistFromGenerators_def]
  dsimp only
  have hrS_n : (rankWithOps A_S).1 ≤ n := by
    rw [rankWithOps_fst_eq_rank]; exact Matrix.rank_le_width A_S
  have hrT_n : (rankWithOps A_T).1 ≤ n := by
    rw [rankWithOps_fst_eq_rank]; exact Matrix.rank_le_width A_T
  have hdI_n : (rankWithOps A_S).1 + (rankWithOps A_T).1 -
      (rankWithOps (stackRows A_S A_T)).1 ≤ n := by
    rw [rankWithOps_fst_eq_rank, rankWithOps_fst_eq_rank, rankWithOps_fst_eq_rank,
      ← finrank_inf_rowSpace_eq]
    exact (Submodule.finrank_le (rowSpace A_S ⊓ rowSpace A_T)).trans_eq (Module.finrank_fin_fun F)
  have hops_S : (rankWithOps A_S).2 ≤ 7 * n ^ 3 :=
    calc (rankWithOps A_S).2 ≤ 7 * mS * n * min mS n := rankWithOps_snd_le A_S
      _ ≤ 7 * n * n * n := by gcongr; exact min_le_right mS n
      _ = 7 * n ^ 3 := by ring
  have hops_T : (rankWithOps A_T).2 ≤ 7 * n ^ 3 :=
    calc (rankWithOps A_T).2 ≤ 7 * mT * n * min mT n := rankWithOps_snd_le A_T
      _ ≤ 7 * n * n * n := by gcongr; exact min_le_right mT n
      _ = 7 * n ^ 3 := by ring
  have hops_plus : (rankWithOps (stackRows A_S A_T)).2 ≤ 14 * n ^ 3 :=
    calc (rankWithOps (stackRows A_S A_T)).2
        ≤ 7 * (mS + mT) * n * min (mS + mT) n := rankWithOps_snd_le (stackRows A_S A_T)
      _ ≤ 7 * (2 * n) * n * n := by
          gcongr
          · omega
          · exact min_le_right (mS + mT) n
      _ = 14 * n ^ 3 := by ring
  rw [evalAtomicCount_snd_eq, evalAtomicCount_snd_eq, evalAtomicCount_snd_eq]
  calc (rankWithOps A_S).2 + (rankWithOps A_T).2 + (rankWithOps (stackRows A_S A_T)).2 +
        (7 * (rankWithOps A_S).1 + 2) + (7 * (rankWithOps A_T).1 + 2) +
        (7 * ((rankWithOps A_S).1 + (rankWithOps A_T).1 -
          (rankWithOps (stackRows A_S A_T)).1) + 2) + 5
      ≤ 7 * n ^ 3 + 7 * n ^ 3 + 14 * n ^ 3 + (7 * n + 2) + (7 * n + 2) + (7 * n + 2) + 5 := by
        gcongr
    _ = 28 * n ^ 3 + 21 * n + 11 := by ring

/-- Explicit cubic bound for `evalAtomicDistFromGenerators`: whenever `1 ≤ n`, `mS ≤ n`, and
`mT ≤ n`, evaluating $d_{\mathfrak{N}}(S, T)$ from generator matrices costs at most `60 * n ^ 3`
operations. -/
theorem evalAtomicDistFromGenerators_snd_le {F : Type*} [Field F] [DecidableEq F] {mS mT n : ℕ}
    (q : ℕ) (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F)
    (hn : 1 ≤ n) (hmS : mS ≤ n) (hmT : mT ≤ n) :
    (evalAtomicDistFromGenerators q A_S A_T).2 ≤ 60 * n ^ 3 := by
  have hgen := evalAtomicDistFromGenerators_snd_le_general q A_S A_T hmS hmT
  have hn3 : n ≤ n ^ 3 := by
    calc n = n * 1 * 1 := by ring
      _ ≤ n * n * n := by gcongr
      _ = n ^ 3 := by ring
  have h1n3 : 1 ≤ n ^ 3 := Nat.pow_pos hn
  calc (evalAtomicDistFromGenerators q A_S A_T).2
      ≤ 28 * n ^ 3 + 21 * n + 11 := hgen
    _ ≤ 28 * n ^ 3 + 21 * n ^ 3 + 11 * n ^ 3 := by omega
    _ = 60 * n ^ 3 := by ring

/-- Worst-case operation count of `evalAtomicDistFromGenerators` across all generator-matrix
pairs `(A_S, A_T)` of ambient dimension `n` with `mS ≤ n` and `mT ≤ n`. -/
noncomputable def worstCaseEvalOps (F : Type*) [Field F] [DecidableEq F] (q n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ mS ≤ n, ∃ mT ≤ n,
    ∃ (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F),
      k = (evalAtomicDistFromGenerators q A_S A_T).2}

/-- Definitional expansion of `Papers.arxiv_2603_21390.worstCaseEvalOps`. -/
theorem worstCaseEvalOps_def (F : Type*) [Field F] [DecidableEq F] (q n : ℕ) :
    worstCaseEvalOps F q n =
      sSup {k : ℕ | ∃ mS ≤ n, ∃ mT ≤ n,
        ∃ (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F),
          k = (evalAtomicDistFromGenerators q A_S A_T).2} := rfl

private lemma bddAbove_evalOps_set (F : Type*) [Field F] [DecidableEq F] (q n : ℕ) :
    BddAbove {k : ℕ | ∃ mS ≤ n, ∃ mT ≤ n,
      ∃ (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F),
        k = (evalAtomicDistFromGenerators q A_S A_T).2} := by
  refine ⟨28 * n ^ 3 + 21 * n + 11, ?_⟩
  rintro k ⟨mS, hmS, mT, hmT, A_S, A_T, rfl⟩
  exact evalAtomicDistFromGenerators_snd_le_general q A_S A_T hmS hmT

private lemma nonempty_evalOps_set (F : Type*) [Field F] [DecidableEq F] (q n : ℕ) :
    {k : ℕ | ∃ mS ≤ n, ∃ mT ≤ n,
      ∃ (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F),
        k = (evalAtomicDistFromGenerators q A_S A_T).2}.Nonempty :=
  ⟨_, 0, Nat.zero_le n, 0, Nat.zero_le n, 0, 0, rfl⟩

/-- Any pair of generator matrices with `mS ≤ n` and `mT ≤ n` has evaluation cost bounded by
`worstCaseEvalOps F q n`. -/
theorem le_worstCaseEvalOps {F : Type*} [Field F] [DecidableEq F] {mS mT n : ℕ}
    (q : ℕ) (A_S : Matrix (Fin mS) (Fin n) F) (A_T : Matrix (Fin mT) (Fin n) F)
    (hmS : mS ≤ n) (hmT : mT ≤ n) :
    (evalAtomicDistFromGenerators q A_S A_T).2 ≤ worstCaseEvalOps F q n := by
  rw [worstCaseEvalOps_def]
  exact le_csSup (bddAbove_evalOps_set F q n) ⟨mS, hmS, mT, hmT, A_S, A_T, rfl⟩

/-- Explicit cubic bound `worstCaseEvalOps F q n ≤ 60 * n ^ 3` for all `1 ≤ n`. -/
theorem worstCaseEvalOps_le (F : Type*) [Field F] [DecidableEq F] (q : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    worstCaseEvalOps F q n ≤ 60 * n ^ 3 := by
  rw [worstCaseEvalOps_def]
  refine csSup_le (nonempty_evalOps_set F q n) ?_
  rintro k ⟨mS, hmS, mT, hmT, A_S, A_T, rfl⟩
  exact evalAtomicDistFromGenerators_snd_le q A_S A_T hn hmS hmT

/-- Asymptotic $O(n^3)$ worst-case complexity for evaluating $d_{\mathfrak{N}}(S, T)$ from
generator matrices as $n \to \infty$. -/
theorem worstCaseEvalOps_isBigO (F : Type*) [Field F] [DecidableEq F] (q : ℕ) :
    (fun n : ℕ ↦ (worstCaseEvalOps F q n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 3 := by
  refine Asymptotics.IsBigO.of_bound 60 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast worstCaseEvalOps_le F q hn

/-- Asymptotic $O(n^3)$ complexity for any family of generator-matrix pairs `(A_S n, A_T n)` with
`mS n ≤ n` and `mT n ≤ n`. -/
theorem evalAtomicDistFromGenerators_isBigO {F : Type*} [Field F] [DecidableEq F] (q : ℕ)
    (mS mT : ℕ → ℕ) (hmS : ∀ n, mS n ≤ n) (hmT : ∀ n, mT n ≤ n)
    (A_S : ∀ n, Matrix (Fin (mS n)) (Fin n) F)
    (A_T : ∀ n, Matrix (Fin (mT n)) (Fin n) F) :
    (fun n : ℕ ↦ ((evalAtomicDistFromGenerators q (A_S n) (A_T n)).2 : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 3 := by
  refine Asymptotics.IsBigO.of_bound 60 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast evalAtomicDistFromGenerators_snd_le q (A_S n) (A_T n) hn (hmS n) (hmT n)

end IterativeEvaluators

section ConcreteWitness

/-- Concrete inhabitation witness on $\mathbb{F}_2^3$: evaluating $d_{\mathfrak{N}}$ on two
explicit $2 \times 3$ generator matrices whose row spaces intersect in a $1$-dimensional line
returns `atomicDist (rowSpace A_S) (rowSpace A_T) = 4` in at most `60 * 3 ^ 3` operations. -/
theorem exists_evalAtomicDistFromGenerators_fin_three_zmod_two :
    ∃ (A_S A_T : Matrix (Fin 2) (Fin 3) (ZMod 2)),
      (evalAtomicDistFromGenerators (Nat.card (ZMod 2)) A_S A_T).1 =
        atomicDist (rowSpace A_S) (rowSpace A_T) ∧
      (evalAtomicDistFromGenerators (Nat.card (ZMod 2)) A_S A_T).1 = 4 ∧
      (evalAtomicDistFromGenerators (Nat.card (ZMod 2)) A_S A_T).2 ≤ 60 * 3 ^ 3 := by
  let A_S : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then 1 else 0
  let A_T : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 2 then 1 else 0
  refine ⟨A_S, A_T, evalAtomicDistFromGenerators_fst_eq A_S A_T, ?_,
    evalAtomicDistFromGenerators_snd_le (Nat.card (ZMod 2)) A_S A_T (by decide) (by decide)
      (by decide)⟩
  rw [evalAtomicDistFromGenerators_def]
  dsimp only
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  rw [hcard]
  have hrS : (rankWithOps A_S).1 = 2 := by rw [rankWithOps_def, rowReduceCounted_def]; decide
  have hrT : (rankWithOps A_T).1 = 2 := by rw [rankWithOps_def, rowReduceCounted_def]; decide
  have hrP : (rankWithOps (stackRows A_S A_T)).1 = 3 := by
    rw [rankWithOps_def, rowReduceCounted_def, stackRows_def]; decide
  rw [hrS, hrT, hrP]
  have he2 : (evalAtomicCount 2 2).1 = 3 := by
    rw [evalAtomicCount_fst_eq, atomicDecompCount_def]; decide
  have he1 : (evalAtomicCount 2 1).1 = 1 := by
    rw [evalAtomicCount_fst_eq, atomicDecompCount_one (by decide)]
  rw [he2, he1]
  norm_num

end ConcreteWitness

end Papers.arxiv_2603_21390
