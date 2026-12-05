module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_07816.Defs

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Nat

/-!
# Rauzy Graphs, Flow Matrices, and Kernel Conservation Laws

This module develops the theory of Rauzy graphs, right- and left-extension matrices, signed
incidence flow matrices, kernel dimension formulas, rational-to-real basis extension, and the
Kirchhoff conservation law for subsequential factor frequencies from Chapter 3 of Mélodie
Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an introduction to
Combinatorics on Words* (`arXiv:2603.07816`), proved under standard Lean axioms.

## Main declarations

* Concrete example `w = 2(010)^ω`: `word2010`, `oneSidedLanguageOfLength_word2010_one`,
  `oneSidedLanguageOfLength_word2010_two`, `rauzyDigraph_word2010_one_adj`,
  `word2010VertEquiv`, `word2010EdgeEquiv`, `flowMatrix_word2010_one`.
* Rauzy graph connectivity and recurrence: `rauzyDigraph_reflTransGen_of_le`,
  `isSemiConnected_rauzyDigraph`, `not_isStronglyConnected_rauzyDigraph_word2010`,
  `exists_prefixWord_unique_occ_of_not_isRecurrent`,
  `forall_isStronglyConnected_rauzyDigraph_iff_isRecurrent`,
  `isUniformlyRecurrent_iff_rauzy_window_visits_all`.
* Right- and left-extension matrices: `rightExtMatrix_apply_eq_one_iff`,
  `leftExtMatrix_apply_eq_one_iff`, `existsUnique_rightExtMatrix_eq_one`,
  `existsUnique_leftExtMatrix_eq_one`, `exists_rightExtMatrix_eq_one`,
  `exists_leftExtMatrix_eq_one_of_isRecurrent`,
  `exists_unique_zero_row_leftExtMatrix_of_not_isRecurrent`,
  `isRightSpecial_iff_exists_two_rightExtMatrix_eq_one`,
  `isLeftSpecial_iff_exists_two_leftExtMatrix_eq_one`.
* General semi-connected incidence flow-matrix kernel theorem and specialization to Rauzy graphs:
  `incidenceFlowMatrix_map`, `flowMatrix_map`, `incidenceFlowMatrix_transpose_mulVec`,
  `ker_transpose_incidenceFlowMatrix_eq_span_ones`, `finrank_ker_transpose_incidenceFlowMatrix`,
  `finrank_ker_incidenceFlowMatrix_add_card`, `ker_transpose_flowMatrix_eq_span_ones`,
  `finrank_ker_flowMatrix_add_complexity`, `finrank_ker_flowMatrix_eq`.
* Rational-to-real linear algebra annex: `linearIndependent_map_of_ringHom`,
  `linearIndependent_real_of_rat`, `finrank_ker_map_ringHom`, `finrank_ker_map_rat_real`,
  `ker_real_basis_of_rat_basis`.
* Factor counting, Kirchhoff conservation law, and repaired Andrieu–Cassaigne theorem:
  `factorCountInPrefix_eq_sum_right`, `factorCountInPrefix_eq_sum_left`,
  `letterCountInPrefix_eq_sum_head_add`, `letterCountInPrefix_le_sum_head_add`,
  `tendsto_factorFreq_right`, `tendsto_factorFreq_left`,
  `sum_right_eq_sum_left_of_tendsto_factorFreq`, `mem_ker_flowMatrix_of_tendsto_factorFreq`,
  `mem_ker_flowMatrix_of_hasFactorFreq`, `tendsto_letterFreq_of_tendsto_factorFreq`,
  `letterFreq_eq_sum_head_of_tendsto_factorFreq`, `andrieu_cassaigne_flowMatrix_theorem`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`), Chapter 3:
* §1.1 (Example `ex:Rauzy_graph`, Remark `rk:semi_connected`, Exercise 1): `word2010`,
  `oneSidedLanguageOfLength_word2010_{one,two}`, `rauzyDigraph_word2010_one_adj`,
  `isSemiConnected_rauzyDigraph`, `not_isStronglyConnected_rauzyDigraph_word2010`,
  `forall_isStronglyConnected_rauzyDigraph_iff_isRecurrent`,
  `isUniformlyRecurrent_iff_rauzy_window_visits_all`.
* §1.2 (Example `ex:flow_matrix`, Remark `rk:extension_matrix`): `flowMatrix_word2010_one`,
  `existsUnique_{right,left}ExtMatrix_eq_one`, `exists_rightExtMatrix_eq_one`,
  `exists_leftExtMatrix_eq_one_of_isRecurrent`,
  `exists_unique_zero_row_leftExtMatrix_of_not_isRecurrent`,
  `is{Right,Left}Special_iff_exists_two_{right,left}ExtMatrix_eq_one`.
* §2.2–§2.3 (Lemma `lemma:eigenvector`, equations `(eq:pattern_counting_estimate)`,
  `(eq:pattern_counting_estimate2)`, `(eq:double_conservation_law)`, letter marginalization, and
  kernel dimension calculation in the proof of Lemma `lemma:kerM`):
  `factorCountInPrefix_eq_sum_{right,left}`, `letterCountInPrefix_eq_sum_head_add`,
  `mem_ker_flowMatrix_of_tendsto_factorFreq`, `letterFreq_eq_sum_head_of_tendsto_factorFreq`,
  `ker_transpose_incidenceFlowMatrix_eq_span_ones`, `finrank_ker_incidenceFlowMatrix_add_card`,
  `finrank_ker_flowMatrix_eq`.
* §2.5 Annex (Lemma `lemma:linear_algebra`): `linearIndependent_real_of_rat`,
  `finrank_ker_map_rat_real`, `ker_real_basis_of_rat_basis`.
* §3 (Theorem of Andrieu and Cassaigne): `andrieu_cassaigne_flowMatrix_theorem`.

## Formalization Notes

In `Valpo_Lecture.tex` (`arXiv:2603.07816`, Chapter 3 §3, Theorem
of Andrieu and Cassaigne), the final clause writes `(f_v)_{v ∈ L_{n+1}(w)} ∈ ker_K(M)` for
`K ∈ {ℚ, ℝ}`. Because empirical factor frequencies may converge to irrational real numbers
(for example, in Sturmian words), the frequency vector `(f_v)` belongs to `ker_ℝ(M)` rather than
`ℚ^{L_{n+1}(w)}`. Accordingly, `andrieu_cassaigne_flowMatrix_theorem` states parts (1)–(2) over
an arbitrary field `K` (including `ℚ` and `ℝ`) and part (3) in `ker_ℝ(M)`.
-/

public section

open Filter InfiniteWord Matrix Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Example `w = 2(010)^ω`: Rauzy Graph and Flow Matrix -/

section Word2010Example

/-- The eventually periodic word `w = 2(010)^ω = 2 0 1 0 0 1 0 0 1 0 ...` on `Fin 3`. -/
def word2010 : ℕ → Fin 3
  | 0 => 2
  | n + 1 => if n % 3 = 1 then 1 else 0

@[simp]
theorem word2010_zero : word2010 0 = 2 := by rfl

@[simp]
theorem word2010_succ (n : ℕ) :
    word2010 (n + 1) = if n % 3 = 1 then 1 else 0 := by rfl

private lemma infSlice_two {α : Type*} (w : ℕ → α) (i : ℕ) :
    InfiniteWord.infSlice w i 2 = [w i, w (i + 1)] := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hj
  interval_cases j <;> simp

/-- Length-1 factors of `word2010`: `L_1(w) = {[0], [1], [2]}`. -/
theorem oneSidedLanguageOfLength_word2010_one :
    InfiniteWord.oneSidedLanguageOfLength word2010 1 = {[0], [1], [2]} := by
  ext u
  simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, InfiniteWord.infSlice_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inr (Or.inr (by simp))
    | succ n =>
      rw [word2010_succ]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩

/-- Length-2 factors of `word2010`: `L_2(w) = {[0, 0], [0, 1], [1, 0], [2, 0]}`. -/
theorem oneSidedLanguageOfLength_word2010_two :
    InfiniteWord.oneSidedLanguageOfLength word2010 2 = {[0, 0], [0, 1], [1, 0], [2, 0]} := by
  ext u
  simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, infSlice_two,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inr (Or.inr (Or.inr (by decide)))
    | succ n =>
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · exact Or.inr (Or.inl (by simp [word2010_succ, Nat.add_mod, h]))
      · exact Or.inr (Or.inr (Or.inl (by simp [word2010_succ, Nat.add_mod, h])))
      · exact Or.inl (by simp [word2010_succ, Nat.add_mod, h])
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩

/-- Exact directed edges of the length-1 Rauzy graph of `word2010`:
`0 → 0`, `0 → 1`, `1 → 0`, `2 → 0`. -/
theorem rauzyDigraph_word2010_one_adj
    (u v : InfiniteWord.oneSidedLanguageOfLength word2010 1) :
    (rauzyDigraph word2010 1).Adj u v ↔
      (u.1 = [0] ∧ v.1 = [0]) ∨ (u.1 = [0] ∧ v.1 = [1]) ∨
      (u.1 = [1] ∧ v.1 = [0]) ∨ (u.1 = [2] ∧ v.1 = [0]) := by
  rw [rauzyDigraph_adj, show (1 : ℕ) + 1 = 2 from rfl, oneSidedLanguageOfLength_word2010_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl, h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨[0, 0], Or.inl rfl, by simp [h1], by simp [h2]⟩
    · exact ⟨[0, 1], Or.inr (Or.inl rfl), by simp [h1], by simp [h2]⟩
    · exact ⟨[1, 0], Or.inr (Or.inr (Or.inl rfl)), by simp [h1], by simp [h2]⟩
    · exact ⟨[2, 0], Or.inr (Or.inr (Or.inr rfl)), by simp [h1], by simp [h2]⟩

/-- Lexicographic enumeration `0 ↦ [0], 1 ↦ [1], 2 ↦ [2]` of `L_1(word2010)`. -/
def word2010VertEquiv : Fin 3 ≃ InfiniteWord.oneSidedLanguageOfLength word2010 1 where
  toFun
    | 0 => ⟨[0], oneSidedLanguageOfLength_word2010_one.symm ▸ Or.inl rfl⟩
    | 1 => ⟨[1], oneSidedLanguageOfLength_word2010_one.symm ▸ Or.inr (Or.inl rfl)⟩
    | 2 => ⟨[2], oneSidedLanguageOfLength_word2010_one.symm ▸ Or.inr (Or.inr rfl)⟩
  invFun u :=
    match u.1 with
    | [0] => 0
    | [1] => 1
    | _ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    have hu : u.1 ∈ ({[0], [1], [2]} : Set (List (Fin 3))) :=
      oneSidedLanguageOfLength_word2010_one ▸ u.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with h | h | h <;> exact Subtype.ext (by simp [h])

/-- Lexicographic enumeration `0 ↦ [0,0], 1 ↦ [0,1], 2 ↦ [1,0], 3 ↦ [2,0]` of `L_2(word2010)`. -/
def word2010EdgeEquiv : Fin 4 ≃ InfiniteWord.oneSidedLanguageOfLength word2010 2 where
  toFun
    | 0 => ⟨[0, 0], oneSidedLanguageOfLength_word2010_two.symm ▸ Or.inl rfl⟩
    | 1 => ⟨[0, 1], oneSidedLanguageOfLength_word2010_two.symm ▸ Or.inr (Or.inl rfl)⟩
    | 2 => ⟨[1, 0], oneSidedLanguageOfLength_word2010_two.symm ▸ Or.inr (Or.inr (Or.inl rfl))⟩
    | 3 => ⟨[2, 0], oneSidedLanguageOfLength_word2010_two.symm ▸ Or.inr (Or.inr (Or.inr rfl))⟩
  invFun e :=
    match e.1 with
    | [0, 0] => 0
    | [0, 1] => 1
    | [1, 0] => 2
    | _ => 3
  left_inv j := by fin_cases j <;> rfl
  right_inv e := by
    have he : e.1 ∈ ({[0, 0], [0, 1], [1, 0], [2, 0]} : Set (List (Fin 3))) :=
      oneSidedLanguageOfLength_word2010_two ▸ e.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h | h | h | h <;> exact Subtype.ext (by simp [h])

/-- Explicit `3 × 4` flow matrix of `word2010` for length `1` in lexicographic order
(Example `ex:flow_matrix`). -/
theorem flowMatrix_word2010_one (K : Type*) [Ring K] :
    (flowMatrix K word2010 1).submatrix word2010VertEquiv word2010EdgeEquiv =
      !![(0 : K), 1, -1, -1; 0, -1, 1, 0; 0, 0, 0, 1] := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, flowMatrix_apply, rightExtMatrix_apply, leftExtMatrix_apply,
      word2010VertEquiv, word2010EdgeEquiv]

end Word2010Example

/-! ### 2. Semi-Connectivity, Strong Connectivity, and Recurrence -/

section RauzyConnectivity

variable {α : Type*}

/-- Sliding a length-`n` window from position `i` to `j ≥ i` along `w` traces a directed walk in
`rauzyDigraph w n`. -/
theorem rauzyDigraph_reflTransGen_of_le (w : ℕ → α) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    Relation.ReflTransGen (rauzyDigraph w n).Adj
      ⟨InfiniteWord.infSlice w i n, ⟨i, rfl⟩⟩
      ⟨InfiniteWord.infSlice w j n, ⟨j, rfl⟩⟩ := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ k _ ih =>
    refine ih.tail ?_
    rw [rauzyDigraph_adj]
    refine ⟨InfiniteWord.infSlice w k (n + 1), ⟨k, rfl⟩, ?_, ?_⟩
    · rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n)]
    · rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel]

/-- Remark `rk:semi_connected`: the length-`n` Rauzy graph of every infinite word is
semi-connected. -/
theorem isSemiConnected_rauzyDigraph (w : ℕ → α) (n : ℕ) :
    IsSemiConnected (rauzyDigraph w n) := by
  rw [isSemiConnected_iff]
  intro u v
  obtain ⟨i, hi⟩ := u.2
  obtain ⟨j, hj⟩ := v.2
  rcases le_total i j with hij | hji
  · refine Or.inl ?_
    convert rauzyDigraph_reflTransGen_of_le w n hij using 1
    · exact Subtype.ext hi.symm
    · exact Subtype.ext hj.symm
  · refine Or.inr ?_
    convert rauzyDigraph_reflTransGen_of_le w n hji using 1
    · exact Subtype.ext hj.symm
    · exact Subtype.ext hi.symm

/-- Exercise (Ch. 3 §1.1, part 1): not every Rauzy graph is strongly connected, witnessed by
`word2010` at length `1` (no directed walk goes from `[0]` to `[2]`). -/
theorem not_isStronglyConnected_rauzyDigraph_word2010 :
    ¬ (rauzyDigraph word2010 1).IsStronglyConnected := by
  intro hconn
  rcases Relation.ReflTransGen.cases_tail (hconn (word2010VertEquiv 0) (word2010VertEquiv 2)) with
    h | ⟨_, _, hadj⟩
  · have hval := congrArg Subtype.val h
    simp [word2010VertEquiv] at hval
  · rw [rauzyDigraph_word2010_one_adj] at hadj
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [word2010VertEquiv] at h

/-- If `w` is not recurrent, then for all sufficiently large `n`, its prefix `prefixWord w n`
occurs only at position `0`. -/
theorem exists_prefixWord_unique_occ_of_not_isRecurrent {w : ℕ → α}
    (hw : ¬ InfiniteWord.IsRecurrentOneSided w) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, InfiniteWord.infSlice w j n = prefixWord w n → j = 0 := by
  classical
  rw [InfiniteWord.isRecurrentOneSided_iff] at hw
  push Not at hw
  obtain ⟨u, hu, M, hM⟩ := hw
  obtain ⟨i₀, hi₀⟩ := hu
  have hi₀M : i₀ < M := by
    by_contra hge
    exact hM i₀ (Nat.le_of_not_lt hge) hi₀
  let S : Finset ℕ := (Finset.range M).filter fun i ↦ InfiniteWord.infSlice w i u.length = u
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀M, hi₀⟩⟩
  let imax : ℕ := S.max' hSne
  have himax_eq : InfiniteWord.infSlice w imax u.length = u :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hmax : ∀ k > imax, InfiniteWord.infSlice w k u.length ≠ u := by
    intro k hk hkeq
    by_cases hkM : k < M
    · have hle : k ≤ imax :=
        Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkM, hkeq⟩)
      omega
    · exact hM k (Nat.le_of_not_lt hkM) hkeq
  refine ⟨imax + u.length, fun n hn j hj ↦ ?_⟩
  by_contra hj0
  have hdrop := congrArg (fun l : List α ↦ (l.drop imax).take u.length) hj
  rw [prefixWord_def, InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take,
    InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take, Nat.zero_add,
    Nat.min_eq_left (by omega), himax_eq] at hdrop
  exact hmax (j + imax) (by omega) hdrop

/-- Exercise (Ch. 3 §1.1, part 2): all Rauzy graphs of `w` are strongly connected if and only if
`w` is recurrent. -/
theorem forall_isStronglyConnected_rauzyDigraph_iff_isRecurrent (w : ℕ → α) :
    (∀ n : ℕ, (rauzyDigraph w n).IsStronglyConnected) ↔ InfiniteWord.IsRecurrentOneSided w := by
  constructor
  · intro hconn
    by_contra hnot
    obtain ⟨N, hN⟩ := exists_prefixWord_unique_occ_of_not_isRecurrent hnot
    let p0 : InfiniteWord.oneSidedLanguageOfLength w N :=
      ⟨prefixWord w N, ⟨0, (prefixWord_def w N).symm⟩⟩
    let p1 : InfiniteWord.oneSidedLanguageOfLength w N :=
      ⟨InfiniteWord.infSlice w 1 N, ⟨1, rfl⟩⟩
    rcases Relation.ReflTransGen.cases_tail (hconn N p1 p0) with h | ⟨_, _, hadj⟩
    · have h0 := hN N le_rfl 1 (congrArg Subtype.val h).symm
      omega
    · rw [rauzyDigraph_adj] at hadj
      obtain ⟨e, ⟨i, rfl⟩, -, hdrop⟩ := hadj
      rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel] at hdrop
      have h0 := hN N le_rfl (i + 1) hdrop
      omega
  · intro hrec n u v
    obtain ⟨i, hi⟩ := u.2
    have hv_len : v.1.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
    have hv_fac : v.1 ∈ InfiniteWord.oneSidedWordFactors w := by
      rw [InfiniteWord.mem_oneSidedWordFactors_iff, hv_len]
      exact v.2
    obtain ⟨j, hji, hj⟩ := hrec v.1 hv_fac i
    rw [hv_len] at hj
    convert rauzyDigraph_reflTransGen_of_le w n hji using 1
    · exact Subtype.ext hi.symm
    · exact Subtype.ext hj.symm

/-- Exercise (Ch. 3 §1.1, part 3): over a finite alphabet, `w` is uniformly recurrent iff for every
length `n`, there is a uniform walk length `L` such that sliding the length-`n` window from any
starting position `i` for `L` steps visits every vertex of `rauzyDigraph w n`. -/
theorem isUniformlyRecurrent_iff_rauzy_window_visits_all [Finite α] (w : ℕ → α) :
    InfiniteWord.IsUniformlyRecurrentOneSided w ↔
      ∀ n : ℕ, ∃ L : ℕ, ∀ i : ℕ, ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
        ∃ j : ℕ, i ≤ j ∧ j ≤ i + L ∧ InfiniteWord.infSlice w j n = u := by
  classical
  constructor
  · intro hur n
    have hfin := InfiniteWord.oneSidedLanguageOfLength_finite w n
    have hex : ∀ u : List α, u ∈ InfiniteWord.oneSidedLanguageOfLength w n →
        ∃ R : ℕ, ∀ i : ℕ, ∃ j : ℕ,
          i ≤ j ∧ j + n ≤ i + R ∧ InfiniteWord.infSlice w j n = u := by
      intro u hu
      have hlen : u.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
      have hfac : u ∈ InfiniteWord.oneSidedWordFactors w := by
        rw [InfiniteWord.mem_oneSidedWordFactors_iff, hlen]
        exact hu
      simpa only [hlen] using hur u hfac
    let rad : List α → ℕ := fun u ↦ if h : u ∈ InfiniteWord.oneSidedLanguageOfLength w n then
      (hex u h).choose else 0
    refine ⟨hfin.toFinset.sup rad, fun i u hu ↦ ?_⟩
    have hle : rad u ≤ hfin.toFinset.sup rad := Finset.le_sup (hfin.mem_toFinset.mpr hu)
    have hrad : rad u = (hex u hu).choose := by simp only [rad, hu, ↓reduceDIte]
    obtain ⟨j, hij, hjR, hjeq⟩ := (hex u hu).choose_spec i
    exact ⟨j, hij, by omega, hjeq⟩
  · intro h u hu
    have huL : u ∈ InfiniteWord.oneSidedLanguageOfLength w u.length := hu
    obtain ⟨L, hL⟩ := h u.length
    refine ⟨L + u.length, fun i ↦ ?_⟩
    obtain ⟨j, hij, hjL, hjeq⟩ := hL i u huL
    exact ⟨j, hij, by omega, hjeq⟩

end RauzyConnectivity

/-! ### 3. Right- and Left-Extension Matrices (Remark `rk:extension_matrix`) -/

section ExtensionMatrices

variable {α K : Type*}

/-- Over a nontrivial ring `K`, entry `(u, v)` of `rightExtMatrix K w n` equals `1` iff
`u = rauzySrc w n v`. -/
theorem rightExtMatrix_apply_eq_one_iff [Ring K] [Nontrivial K] (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    rightExtMatrix K w n u v = 1 ↔ u = rauzySrc w n v := by
  classical
  rw [rightExtMatrix_apply, Subtype.ext_iff, val_rauzySrc]
  by_cases h : v.1.take n = u.1
  · simp [h]
  · simp [h, zero_ne_one, Ne.symm h]

/-- Over a nontrivial ring `K`, entry `(u, v)` of `leftExtMatrix K w n` equals `1` iff
`u = rauzyTgt w n v`. -/
theorem leftExtMatrix_apply_eq_one_iff [Ring K] [Nontrivial K] (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    leftExtMatrix K w n u v = 1 ↔ u = rauzyTgt w n v := by
  classical
  rw [leftExtMatrix_apply, Subtype.ext_iff, val_rauzyTgt]
  by_cases h : v.1.drop 1 = u.1
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, zero_ne_one, false_iff]
    exact Ne.symm h

/-- Remark `rk:extension_matrix` (1a): every column of `rightExtMatrix K w n` has a unique entry
equal to `1` (at row `rauzySrc w n v`). -/
theorem existsUnique_rightExtMatrix_eq_one [Ring K] [Nontrivial K] (w : ℕ → α) (n : ℕ)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    ∃! u : InfiniteWord.oneSidedLanguageOfLength w n, rightExtMatrix K w n u v = 1 :=
  ⟨rauzySrc w n v, (rightExtMatrix_apply_eq_one_iff w n _ v).mpr rfl,
    fun _ hu ↦ (rightExtMatrix_apply_eq_one_iff w n _ v).mp hu⟩

/-- Remark `rk:extension_matrix` (1b): every column of `leftExtMatrix K w n` has a unique entry
equal to `1` (at row `rauzyTgt w n v`). -/
theorem existsUnique_leftExtMatrix_eq_one [Ring K] [Nontrivial K] (w : ℕ → α) (n : ℕ)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    ∃! u : InfiniteWord.oneSidedLanguageOfLength w n, leftExtMatrix K w n u v = 1 :=
  ⟨rauzyTgt w n v, (leftExtMatrix_apply_eq_one_iff w n _ v).mpr rfl,
    fun _ hu ↦ (leftExtMatrix_apply_eq_one_iff w n _ v).mp hu⟩

/-- Remark `rk:extension_matrix` (2a): every row of `rightExtMatrix K w n` contains at least one
`1`. -/
theorem exists_rightExtMatrix_eq_one [Ring K] (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    ∃ v : InfiniteWord.oneSidedLanguageOfLength w (n + 1), rightExtMatrix K w n u v = 1 := by
  classical
  obtain ⟨i, hi⟩ := u.2
  refine ⟨⟨InfiniteWord.infSlice w i (n + 1), ⟨i, rfl⟩⟩, ?_⟩
  rw [rightExtMatrix_apply]
  have ht : (InfiniteWord.infSlice w i (n + 1)).take n = u.1 := by
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n), hi]
  simp [ht]

/-- Remark `rk:extension_matrix` (2b): if `w` is recurrent, every row of `leftExtMatrix K w n`
contains at least one `1`. -/
theorem exists_leftExtMatrix_eq_one_of_isRecurrent [Ring K] {w : ℕ → α}
    (hw : InfiniteWord.IsRecurrentOneSided w) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    ∃ v : InfiniteWord.oneSidedLanguageOfLength w (n + 1), leftExtMatrix K w n u v = 1 := by
  classical
  have hlen : u.1.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  have hfac : u.1 ∈ InfiniteWord.oneSidedWordFactors w := by
    rw [InfiniteWord.mem_oneSidedWordFactors_iff, hlen]; exact u.2
  obtain ⟨i, hi1, hi⟩ := hw u.1 hfac 1
  rw [hlen] at hi
  refine ⟨⟨InfiniteWord.infSlice w (i - 1) (n + 1), ⟨i - 1, rfl⟩⟩, ?_⟩
  rw [leftExtMatrix_apply]
  have hd : (InfiniteWord.infSlice w (i - 1) (n + 1)).drop 1 = u.1 := by
    rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel, show i - 1 + 1 = i by omega, hi]
  simp [hd]

/-- Remark `rk:extension_matrix` (2c): if `w` is not recurrent, then for all sufficiently large
`n`, `leftExtMatrix K w n` has a unique identically zero row (namely `prefixWord w n`). -/
theorem exists_unique_zero_row_leftExtMatrix_of_not_isRecurrent [Ring K] [Nontrivial K]
    {w : ℕ → α} (hw : ¬ InfiniteWord.IsRecurrentOneSided w) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃! u : InfiniteWord.oneSidedLanguageOfLength w n, ∀ v, leftExtMatrix K w n u v = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_prefixWord_unique_occ_of_not_isRecurrent hw
  refine ⟨N, fun n hn ↦ ⟨⟨prefixWord w n, ⟨0, (prefixWord_def w n).symm⟩⟩, ?_, ?_⟩⟩
  · intro v
    rw [leftExtMatrix_apply]
    obtain ⟨i, hi⟩ := v.2
    have hne : v.1.drop 1 ≠ prefixWord w n := by
      intro heq
      rw [← hi, InfiniteWord.infSlice_drop, Nat.add_sub_cancel] at heq
      have h0 := hN n hn (i + 1) heq
      omega
    simp only [hne, ↓reduceIte]
  · intro u hu
    apply Subtype.ext
    obtain ⟨i, hi⟩ := u.2
    by_cases hi0 : i = 0
    · dsimp only
      rw [← hi, hi0, prefixWord_def]
    · have hv : leftExtMatrix K w n u ⟨InfiniteWord.infSlice w (i - 1) (n + 1), ⟨i - 1, rfl⟩⟩ =
          1 := by
        rw [leftExtMatrix_apply]
        have hd : (InfiniteWord.infSlice w (i - 1) (n + 1)).drop 1 = u.1 := by
          rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel, show i - 1 + 1 = i by omega, hi]
        simp [hd]
      exact (one_ne_zero (hv.symm.trans (hu _))).elim

private lemma take_append_getElem_eq_self {l : List α} {n : ℕ} (hl : l.length = n + 1) :
    l.take n ++ [l[n]'(by omega)] = l := by
  refine List.ext_getElem (by simp [hl]) fun j hj _ ↦ ?_
  rw [List.getElem_append]
  split_ifs with hlt
  · simp
  · have hjn : j = n := by simp [hl] at hlt hj; omega
    subst hjn
    simp [hl]

/-- Remark `rk:extension_matrix` (3a): a length-`n` factor `u` is right-special iff its row in
`rightExtMatrix K w n` contains at least two entries equal to `1`. -/
theorem isRightSpecial_iff_exists_two_rightExtMatrix_eq_one [Ring K] [Nontrivial K]
    (w : ℕ → α) (n : ℕ) (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    IsRightSpecial w u.1 ↔
      ∃ v₁ v₂ : InfiniteWord.oneSidedLanguageOfLength w (n + 1),
        v₁ ≠ v₂ ∧ rightExtMatrix K w n u v₁ = 1 ∧ rightExtMatrix K w n u v₂ = 1 := by
  have hlen : u.1.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  rw [isRightSpecial_iff]
  constructor
  · rintro ⟨-, a, b, hab, ha, hb⟩
    rw [mem_rightExtensions_iff, InfiniteWord.mem_oneSidedWordFactors_iff,
      List.length_append, List.length_singleton, hlen] at ha hb
    refine ⟨⟨u.1 ++ [a], ha⟩, ⟨u.1 ++ [b], hb⟩, ?_, ?_, ?_⟩
    · intro heq
      have := congrArg Subtype.val heq
      simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at this
      exact hab this
    · rw [rightExtMatrix_apply_eq_one_iff]
      exact Subtype.ext (by simp [val_rauzySrc, List.take_append_of_le_length hlen.ge, hlen])
    · rw [rightExtMatrix_apply_eq_one_iff]
      exact Subtype.ext (by simp [val_rauzySrc, List.take_append_of_le_length hlen.ge, hlen])
  · rintro ⟨v₁, v₂, hne, hv₁, hv₂⟩
    rw [rightExtMatrix_apply_eq_one_iff] at hv₁ hv₂
    have hv₁_len : v₁.1.length = n + 1 :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v₁.2
    have hv₂_len : v₂.1.length = n + 1 :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v₂.2
    have ht₁ : v₁.1.take n = u.1 := by rw [← val_rauzySrc w n v₁, ← hv₁]
    have ht₂ : v₂.1.take n = u.1 := by rw [← val_rauzySrc w n v₂, ← hv₂]
    have h1 : u.1 ++ [v₁.1[n]'(by omega)] = v₁.1 := ht₁ ▸ take_append_getElem_eq_self hv₁_len
    have h2 : u.1 ++ [v₂.1[n]'(by omega)] = v₂.1 := ht₂ ▸ take_append_getElem_eq_self hv₂_len
    refine ⟨by rw [InfiniteWord.mem_oneSidedWordFactors_iff, hlen]; exact u.2,
      v₁.1[n]'(by omega), v₂.1[n]'(by omega), ?_, ?_, ?_⟩
    · intro hab; exact hne (Subtype.ext (by rw [← h1, ← h2, hab]))
    · rw [mem_rightExtensions_iff, h1, InfiniteWord.mem_oneSidedWordFactors_iff, hv₁_len]
      exact v₁.2
    · rw [mem_rightExtensions_iff, h2, InfiniteWord.mem_oneSidedWordFactors_iff, hv₂_len]
      exact v₂.2

/-- Remark `rk:extension_matrix` (3b): a length-`n` factor `u` is left-special iff its row in
`leftExtMatrix K w n` contains at least two entries equal to `1`. -/
theorem isLeftSpecial_iff_exists_two_leftExtMatrix_eq_one [Ring K] [Nontrivial K]
    (w : ℕ → α) (n : ℕ) (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    IsLeftSpecial w u.1 ↔
      ∃ v₁ v₂ : InfiniteWord.oneSidedLanguageOfLength w (n + 1),
        v₁ ≠ v₂ ∧ leftExtMatrix K w n u v₁ = 1 ∧ leftExtMatrix K w n u v₂ = 1 := by
  have hlen : u.1.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  rw [isLeftSpecial_iff]
  constructor
  · rintro ⟨-, a, b, hab, ha, hb⟩
    rw [mem_leftExtensions_iff, InfiniteWord.mem_oneSidedWordFactors_iff,
      List.length_cons, hlen] at ha hb
    refine ⟨⟨a :: u.1, ha⟩, ⟨b :: u.1, hb⟩, ?_, ?_, ?_⟩
    · intro heq; exact hab (List.cons.inj (congrArg Subtype.val heq)).1
    · rw [leftExtMatrix_apply_eq_one_iff]; exact Subtype.ext (by rw [val_rauzyTgt]; rfl)
    · rw [leftExtMatrix_apply_eq_one_iff]; exact Subtype.ext (by rw [val_rauzyTgt]; rfl)
  · rintro ⟨v₁, v₂, hne, hv₁, hv₂⟩
    rw [leftExtMatrix_apply_eq_one_iff] at hv₁ hv₂
    have hv₁_len : v₁.1.length = n + 1 :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v₁.2
    have hv₂_len : v₂.1.length = n + 1 :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v₂.2
    obtain ⟨a, t₁, hv₁_eq⟩ := List.exists_cons_of_length_eq_add_one hv₁_len
    obtain ⟨b, t₂, hv₂_eq⟩ := List.exists_cons_of_length_eq_add_one hv₂_len
    have ht₁ : t₁ = u.1 := by
      have hd : v₁.1.drop 1 = u.1 := by rw [← val_rauzyTgt w n v₁, ← hv₁]
      simpa [hv₁_eq] using hd
    have ht₂ : t₂ = u.1 := by
      have hd : v₂.1.drop 1 = u.1 := by rw [← val_rauzyTgt w n v₂, ← hv₂]
      simpa [hv₂_eq] using hd
    subst ht₁ ht₂
    refine ⟨by rw [InfiniteWord.mem_oneSidedWordFactors_iff, hlen]; exact u.2, a, b, ?_, ?_, ?_⟩
    · intro hab; exact hne (Subtype.ext (by rw [hv₁_eq, hv₂_eq, hab]))
    · rw [mem_leftExtensions_iff, ← hv₁_eq, InfiniteWord.mem_oneSidedWordFactors_iff, hv₁_len]
      exact v₁.2
    · rw [mem_leftExtensions_iff, ← hv₂_eq, InfiniteWord.mem_oneSidedWordFactors_iff, hv₂_len]
      exact v₂.2

end ExtensionMatrices

/-! ### 4. General Semi-Connected Incidence Flow-Matrix Kernel Theorem -/

section IncidenceFlowKernel

variable {K K₁ K₂ V E α : Type*}

/-- Mapping an `incidenceFlowMatrix` along a ring homomorphism changes only the scalar ring. -/
theorem incidenceFlowMatrix_map [Ring K₁] [Ring K₂] (f : K₁ →+* K₂) (src tgt : E → V) :
    (incidenceFlowMatrix K₁ src tgt).map f = incidenceFlowMatrix K₂ src tgt := by
  classical
  ext u e
  simp only [Matrix.map_apply, incidenceFlowMatrix_apply, map_sub]
  split_ifs <;> simp

/-- Mapping a Rauzy `flowMatrix` along a ring homomorphism changes only the scalar ring. -/
theorem flowMatrix_map [Ring K₁] [Ring K₂] (f : K₁ →+* K₂) (w : ℕ → α) (n : ℕ) :
    (flowMatrix K₁ w n).map f = flowMatrix K₂ w n := by
  rw [flowMatrix_eq_incidenceFlowMatrix, flowMatrix_eq_incidenceFlowMatrix,
    incidenceFlowMatrix_map]

/-- Action of the transpose of an incidence flow matrix: `(Mᵀ *ᵥ x) e = x (src e) - x (tgt e)`. -/
theorem incidenceFlowMatrix_transpose_mulVec [Ring K] [Fintype V]
    (src tgt : E → V) (x : V → K) (e : E) :
    ((incidenceFlowMatrix K src tgt)ᵀ *ᵥ x) e = x (src e) - x (tgt e) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceFlowMatrix_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- For any semi-connected directed multigraph `(src, tgt)` on a nonempty finite vertex type `V`,
the kernel of the transpose of its incidence flow matrix over any field `K` is the 1-dimensional
line spanned by the all-ones vector. -/
theorem ker_transpose_incidenceFlowMatrix_eq_span_ones (K : Type*) [Field K]
    [Fintype V] [Nonempty V] (src tgt : E → V)
    (hconn : IsSemiConnected (incidenceDigraph src tgt)) :
    LinearMap.ker (incidenceFlowMatrix K src tgt)ᵀ.mulVecLin =
      Submodule.span K {fun _ : V ↦ (1 : K)} := by
  rw [isSemiConnected_iff] at hconn
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hadj : ∀ u v : V, (incidenceDigraph src tgt).Adj u v → x u = x v := by
      intro u v h
      rw [incidenceDigraph_adj] at h
      rcases h with ⟨e, rfl, rfl⟩
      have he := congrFun hx e
      rw [incidenceFlowMatrix_transpose_mulVec, Pi.zero_apply] at he
      exact sub_eq_zero.mp he
    have hwalk : ∀ u v : V, Relation.ReflTransGen (incidenceDigraph src tgt).Adj u v →
        x u = x v := by
      intro u v h
      induction h with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hadj _ _ hstep)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨x v₀, funext fun u ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rcases hconn v₀ u with h | h
    · exact hwalk v₀ u h
    · exact (hwalk u v₀ h).symm
  · rintro ⟨c, rfl⟩
    ext e
    rw [incidenceFlowMatrix_transpose_mulVec, Pi.zero_apply]
    simp

/-- For any semi-connected directed multigraph on a nonempty finite vertex type `V`, the transpose
of its incidence flow matrix has 1-dimensional kernel over any field `K`. -/
theorem finrank_ker_transpose_incidenceFlowMatrix (K : Type*) [Field K]
    [Fintype V] [Nonempty V] (src tgt : E → V)
    (hconn : IsSemiConnected (incidenceDigraph src tgt)) :
    Module.finrank K (LinearMap.ker (incidenceFlowMatrix K src tgt)ᵀ.mulVecLin) = 1 := by
  rw [ker_transpose_incidenceFlowMatrix_eq_span_ones K src tgt hconn]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine finrank_span_singleton fun h0 ↦ ?_
  have := congrFun h0 v₀
  simp at this

/-- **General flow-matrix kernel dimension theorem**: for any semi-connected directed multigraph
with finite vertex set `V` (nonempty) and finite edge set `E`,
`dim ker_K(M) + |V| = |E| + 1`. -/
theorem finrank_ker_incidenceFlowMatrix_add_card (K : Type*) [Field K]
    [Fintype V] [Fintype E] [Nonempty V] (src tgt : E → V)
    (hconn : IsSemiConnected (incidenceDigraph src tgt)) :
    Module.finrank K (LinearMap.ker (incidenceFlowMatrix K src tgt).mulVecLin) + Fintype.card V =
      Fintype.card E + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (incidenceFlowMatrix K src tgt).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (incidenceFlowMatrix K src tgt)ᵀ.mulVecLin
  have hr : (incidenceFlowMatrix K src tgt)ᵀ.rank = (incidenceFlowMatrix K src tgt).rank :=
    Matrix.rank_transpose _
  have hk : Module.finrank K (LinearMap.ker (incidenceFlowMatrix K src tgt)ᵀ.mulVecLin) = 1 :=
    finrank_ker_transpose_incidenceFlowMatrix K src tgt hconn
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  change (incidenceFlowMatrix K src tgt).rank +
    Module.finrank K (LinearMap.ker (incidenceFlowMatrix K src tgt).mulVecLin) = Fintype.card E
    at h1
  change (incidenceFlowMatrix K src tgt)ᵀ.rank +
    Module.finrank K (LinearMap.ker (incidenceFlowMatrix K src tgt)ᵀ.mulVecLin) = Fintype.card V
    at h2
  omega

private lemma rauzySrc_surjective (w : ℕ → α) (n : ℕ) :
    Function.Surjective (rauzySrc w n) := by
  intro u
  obtain ⟨i, hi⟩ := u.2
  refine ⟨⟨InfiniteWord.infSlice w i (n + 1), ⟨i, rfl⟩⟩, Subtype.ext ?_⟩
  rw [val_rauzySrc, InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n), hi]

/-- Specialization to Rauzy graphs: `ker_K(Mᵀ) = Span_K((1, ..., 1))`. -/
theorem ker_transpose_flowMatrix_eq_span_ones (K : Type*) [Field K] (w : ℕ → α) (n : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w n)] :
    LinearMap.ker (flowMatrix K w n)ᵀ.mulVecLin =
      Submodule.span K {fun _ : InfiniteWord.oneSidedLanguageOfLength w n ↦ (1 : K)} := by
  have : Nonempty (InfiniteWord.oneSidedLanguageOfLength w n) :=
    ⟨⟨InfiniteWord.infSlice w 0 n, ⟨0, rfl⟩⟩⟩
  rw [flowMatrix_eq_incidenceFlowMatrix]
  exact ker_transpose_incidenceFlowMatrix_eq_span_ones K (rauzySrc w n) (rauzyTgt w n)
    (by rw [incidenceDigraph_rauzy_eq]; exact isSemiConnected_rauzyDigraph w n)

/-- Specialization to Rauzy graphs: `dim ker_K(M) + p_w(n) = p_w(n + 1) + 1`. -/
theorem finrank_ker_flowMatrix_add_complexity (K : Type*) [Field K] (w : ℕ → α) (n : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (n + 1))] :
    Module.finrank K (LinearMap.ker (flowMatrix K w n).mulVecLin) +
        InfiniteWord.oneSidedComplexity w n =
      InfiniteWord.oneSidedComplexity w (n + 1) + 1 := by
  have hfinV : Finite (InfiniteWord.oneSidedLanguageOfLength w n) :=
    Finite.of_surjective (rauzySrc w n) (rauzySrc_surjective w n)
  cases nonempty_fintype (InfiniteWord.oneSidedLanguageOfLength w n)
  have : Nonempty (InfiniteWord.oneSidedLanguageOfLength w n) :=
    ⟨⟨InfiniteWord.infSlice w 0 n, ⟨0, rfl⟩⟩⟩
  have hcardV : Fintype.card (InfiniteWord.oneSidedLanguageOfLength w n) =
      InfiniteWord.oneSidedComplexity w n := by
    rw [InfiniteWord.oneSidedComplexity_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcardE : Fintype.card (InfiniteWord.oneSidedLanguageOfLength w (n + 1)) =
      InfiniteWord.oneSidedComplexity w (n + 1) := by
    rw [InfiniteWord.oneSidedComplexity_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [flowMatrix_eq_incidenceFlowMatrix, ← hcardV, ← hcardE]
  exact finrank_ker_incidenceFlowMatrix_add_card K (rauzySrc w n) (rauzyTgt w n)
    (by rw [incidenceDigraph_rauzy_eq]; exact isSemiConnected_rauzyDigraph w n)

/-- Specialization to Rauzy graphs: `dim ker_K(M) = p_w(n + 1) - p_w(n) + 1`. -/
theorem finrank_ker_flowMatrix_eq (K : Type*) [Field K] (w : ℕ → α) (n : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (n + 1))] :
    Module.finrank K (LinearMap.ker (flowMatrix K w n).mulVecLin) =
      InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n + 1 := by
  have hfinV : Finite (InfiniteWord.oneSidedLanguageOfLength w n) :=
    Finite.of_surjective (rauzySrc w n) (rauzySrc_surjective w n)
  cases nonempty_fintype (InfiniteWord.oneSidedLanguageOfLength w n)
  have hle : InfiniteWord.oneSidedComplexity w n ≤ InfiniteWord.oneSidedComplexity w (n + 1) := by
    rw [InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective (rauzySrc w n) (rauzySrc_surjective w n)
  have hadd := finrank_ker_flowMatrix_add_complexity K w n
  omega

end IncidenceFlowKernel

/-! ### 5. Annex: Rational-to-Real Linear Independence and Kernel Basis (`lemma:linear_algebra`) -/

section LinearAlgebraAnnex

variable {F K ι m n : Type*}

/-- Annex Lemma `lemma:linear_algebra` (i), general field-extension form: any `F`-linearly
independent family of vectors in `F^n` remains `K`-linearly independent under any field
homomorphism `f : F →+* K`. -/
theorem linearIndependent_map_of_ringHom [Field F] [Field K] [Finite n]
    (f : F →+* K) {v : ι → n → F} (hv : LinearIndependent F v) :
    LinearIndependent K (fun i j ↦ f (v i j)) := by
  cases nonempty_fintype n
  classical
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  let b := Module.Basis.span hv
  let φ₀ : Submodule.span F (Set.range v) →ₗ[F] F :=
    b.constr F fun i ↦ if i = i₀ then (1 : F) else 0
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend φ₀
  have hφ_v : ∀ i : ι, φ (v i) = if i = i₀ then 1 else 0 := by
    intro i
    have hbi : (Submodule.span F (Set.range v)).subtype (b i) = v i := by simp [b]
    rw [← hbi, ← LinearMap.comp_apply, hφ]
    simp [φ₀]
  let a : n → F := fun j ↦ φ (Pi.single j 1)
  have hφ_dot : ∀ x : n → F, φ x = ∑ j : n, x j * a j := by
    intro x
    have hx : x = ∑ j : n, x j • Pi.single j (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, a]
  have hsum : ∑ j : n, (∑ i ∈ s, c i • (fun k ↦ f (v i k))) j * f (a j) = 0 := by
    rw [hc]; simp
  have hlhs :
      ∑ j : n, (∑ i ∈ s, c i • (fun k ↦ f (v i k))) j * f (a j) = c i₀ := by
    calc
      ∑ j : n, (∑ i ∈ s, c i • (fun k ↦ f (v i k))) j * f (a j)
          = ∑ j : n, ∑ i ∈ s, c i * (f (v i j) * f (a j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
      _ = ∑ i ∈ s, c i * ∑ j : n, f (v i j) * f (a j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ i ∈ s, c i * f (φ (v i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hφ_dot, map_sum]; simp [map_mul]
      _ = ∑ i ∈ s, if i = i₀ then c i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hφ_v i]; split_ifs <;> simp
      _ = c i₀ := by simp [hi₀]
  exact hlhs.symm.trans hsum

/-- Annex Lemma `lemma:linear_algebra` (i): `ℚ`-linearly independent vectors in `ℚ^n` are
`ℝ`-linearly independent in `ℝ^n`. -/
theorem linearIndependent_real_of_rat [Finite n] {v : ι → n → ℚ}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i j ↦ (v i j : ℝ)) := by
  simpa using linearIndependent_map_of_ringHom (algebraMap ℚ ℝ) hv

private lemma mulVec_map_comp [Field F] [Field K] [Fintype n] (f : F →+* K)
    (M : Matrix m n F) (x : n → F) :
    (M.map f) *ᵥ (fun j ↦ f (x j)) = fun i ↦ f ((M *ᵥ x) i) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Kernel dimension is invariant under extending a matrix along any field homomorphism
`f : F →+* K`. -/
theorem finrank_ker_map_ringHom [Field F] [Field K] [Finite m] [Fintype n]
    (f : F →+* K) (M : Matrix m n F) :
    Module.finrank K (LinearMap.ker (M.map f).mulVecLin) =
      Module.finrank F (LinearMap.ker M.mulVecLin) := by
  cases nonempty_fintype m
  let bK := Module.finBasis F (LinearMap.ker M.mulVecLin)
  let bR := Module.finBasis F (LinearMap.range M.mulVecLin)
  have hliK : LinearIndependent K (fun i j ↦ f ((bK i : n → F) j)) :=
    linearIndependent_map_of_ringHom f
      (bK.linearIndependent.map' (LinearMap.ker M.mulVecLin).subtype (Submodule.ker_subtype _))
  have hsubK : Submodule.span K (Set.range fun i j ↦ f ((bK i : n → F) j)) ≤
      LinearMap.ker (M.map f).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_map_comp]
    have hi : M *ᵥ (bK i : n → F) = 0 := (bK i).2
    ext r; simp [hi]
  have hleK : Module.finrank F (LinearMap.ker M.mulVecLin) ≤
      Module.finrank K (LinearMap.ker (M.map f).mulVecLin) := by
    have hcard : Module.finrank K (Submodule.span K (Set.range fun i j ↦ f ((bK i : n → F) j))) =
        Module.finrank F (LinearMap.ker M.mulVecLin) := by
      rw [finrank_span_eq_card hliK, Fintype.card_fin]
    exact hcard ▸ Submodule.finrank_mono hsubK
  have hliR : LinearIndependent K (fun i j ↦ f ((bR i : m → F) j)) :=
    linearIndependent_map_of_ringHom f
      (bR.linearIndependent.map' (LinearMap.range M.mulVecLin).subtype (Submodule.ker_subtype _))
  have hsubR : Submodule.span K (Set.range fun i j ↦ f ((bR i : m → F) j)) ≤
      LinearMap.range (M.map f).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := (bR i).2
    refine ⟨fun j ↦ f (w j), ?_⟩
    rw [Matrix.mulVecLin_apply, mulVec_map_comp]
    ext r; exact congrArg f (congrFun hw r)
  have hleR : Module.finrank F (LinearMap.range M.mulVecLin) ≤
      Module.finrank K (LinearMap.range (M.map f).mulVecLin) := by
    have hcard : Module.finrank K (Submodule.span K (Set.range fun i j ↦ f ((bR i : m → F) j))) =
        Module.finrank F (LinearMap.range M.mulVecLin) := by
      rw [finrank_span_eq_card hliR, Fintype.card_fin]
    exact hcard ▸ Submodule.finrank_mono hsubR
  have hrnF := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrnK := LinearMap.finrank_range_add_finrank_ker (M.map f).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrnF hrnK
  omega

/-- Kernel dimension of a rational matrix is the same over `ℝ` and over `ℚ`. -/
theorem finrank_ker_map_rat_real [Finite m] [Fintype n] (M : Matrix m n ℚ) :
    Module.finrank ℝ (LinearMap.ker (M.map (algebraMap ℚ ℝ)).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker M.mulVecLin) :=
  finrank_ker_map_ringHom (algebraMap ℚ ℝ) M

/-- Annex Lemma `lemma:linear_algebra` (ii): any `ℚ`-basis of `ker_ℚ(M)` for a rational matrix
`M` is also an `ℝ`-basis of `ker_ℝ(M)`. -/
theorem ker_real_basis_of_rat_basis [Finite m] [Fintype n] {d : ℕ}
    (M : Matrix m n ℚ) (b : Fin d → n → ℚ)
    (hli : LinearIndependent ℚ b)
    (hspan : Submodule.span ℚ (Set.range b) = LinearMap.ker M.mulVecLin) :
    LinearIndependent ℝ (fun i j ↦ (b i j : ℝ)) ∧
      Submodule.span ℝ (Set.range fun i j ↦ (b i j : ℝ)) =
        LinearMap.ker (M.map (algebraMap ℚ ℝ)).mulVecLin := by
  have hliR : LinearIndependent ℝ (fun i j ↦ (b i j : ℝ)) := linearIndependent_real_of_rat hli
  refine ⟨hliR, ?_⟩
  have hle : Submodule.span ℝ (Set.range fun i j ↦ (b i j : ℝ)) ≤
      LinearMap.ker (M.map (algebraMap ℚ ℝ)).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hbi : b i ∈ LinearMap.ker M.mulVecLin := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hbi
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hcomp := mulVec_map_comp (algebraMap ℚ ℝ) M (b i)
    ext r
    simpa [hbi] using congrFun hcomp r
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card hliR, Fintype.card_fin, finrank_ker_map_rat_real,
    ← hspan, finrank_span_eq_card hli, Fintype.card_fin]

end LinearAlgebraAnnex

/-! ### 6. Counting Identities, Kirchhoff Conservation Law, and Andrieu–Cassaigne Theorem -/

section FactorCountingAndConservation

variable {α : Type*}

private lemma factorCountInPrefix_eq_card_filter_infSlice [DecidableEq α]
    (w : ℕ → α) {k : ℕ} (hk : 1 ≤ k) {u : List α} (hu : u.length = k) (N : ℕ) :
    factorCountInPrefix w u N =
      ((Finset.range (N + 1 - k)).filter fun i ↦ InfiniteWord.infSlice w i k = u).card := by
  rw [factorCountInPrefix_def, @InfiniteWord.wordOccurrenceCount_def _ (Classical.decEq α),
    length_prefixWord, hu]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hiN, hik, heq⟩
    refine ⟨by omega, ?_⟩
    rw [prefixWord_def, InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take,
      Nat.zero_add, Nat.min_eq_left (by omega)] at heq
    exact heq
  · rintro ⟨hi, heq⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [prefixWord_def, InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take,
      Nat.zero_add, Nat.min_eq_left (by omega)]
    exact heq

/-- Equation `(eq:pattern_counting_estimate2)`: counting occurrences of `u ∈ L_m(w)` in
`pref_N(w)` by grouping according to the following letter (right extension), for `1 ≤ m ≤ N`. -/
theorem factorCountInPrefix_eq_sum_right [DecidableEq α] (w : ℕ → α) {m N : ℕ}
    (hm : 1 ≤ m) (hN : m ≤ N)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    (u : InfiniteWord.oneSidedLanguageOfLength w m) :
    factorCountInPrefix w u.1 N =
      (∑ v ∈ Finset.univ.filter
          (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.take m = u.1),
          factorCountInPrefix w v.1 N) +
        if InfiniteWord.infSlice w (N - m) m = u.1 then 1 else 0 := by
  have hu_len : u.1.length = m := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  rw [factorCountInPrefix_eq_card_filter_infSlice w hm hu_len N,
    show N + 1 - m = (N - m) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
  have hsplit :
      (if InfiniteWord.infSlice w (N - m) m = u.1 then
        insert (N - m) ((Finset.range (N - m)).filter fun i ↦ InfiniteWord.infSlice w i m = u.1)
      else (Finset.range (N - m)).filter fun i ↦ InfiniteWord.infSlice w i m = u.1).card =
      ((Finset.range (N - m)).filter fun i ↦ InfiniteWord.infSlice w i m = u.1).card +
        if InfiniteWord.infSlice w (N - m) m = u.1 then 1 else 0 := by
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  rw [hsplit]
  congr 1
  let A : Finset ℕ := (Finset.range (N - m)).filter fun i ↦ InfiniteWord.infSlice w i m = u.1
  let T : Finset (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    Finset.univ.filter fun v ↦ v.1.take m = u.1
  let g : ℕ → InfiniteWord.oneSidedLanguageOfLength w (m + 1) :=
    fun i ↦ ⟨InfiniteWord.infSlice w i (m + 1), ⟨i, rfl⟩⟩
  have hmaps : ∀ i ∈ A, g i ∈ T := by
    intro i hi
    simp only [T, g, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ m), (Finset.mem_filter.mp hi).2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_take : v.1.take m = u.1 := (Finset.mem_filter.mp hv).2
  have hv_len : v.1.length = m + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
  rw [factorCountInPrefix_eq_card_filter_infSlice w (Nat.succ_pos m) hv_len N,
    show N + 1 - (m + 1) = N - m by omega]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [A, g, Finset.mem_filter, Finset.mem_range, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨hi, -⟩, heq⟩; exact ⟨hi, heq⟩
  · rintro ⟨hi, heq⟩
    refine ⟨⟨hi, ?_⟩, heq⟩
    rw [← hv_take, ← heq, InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ m)]

/-- Equation `(eq:pattern_counting_estimate)`: counting occurrences of `u ∈ L_m(w)` in
`pref_N(w)` by grouping according to the preceding letter (left extension), for `1 ≤ m ≤ N`. -/
theorem factorCountInPrefix_eq_sum_left [DecidableEq α] (w : ℕ → α) {m N : ℕ}
    (hm : 1 ≤ m) (hN : m ≤ N)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    (u : InfiniteWord.oneSidedLanguageOfLength w m) :
    factorCountInPrefix w u.1 N =
      (∑ v ∈ Finset.univ.filter
          (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.drop 1 = u.1),
          factorCountInPrefix w v.1 N) +
        if prefixWord w m = u.1 then 1 else 0 := by
  have hu_len : u.1.length = m := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  rw [factorCountInPrefix_eq_card_filter_infSlice w hm hu_len N]
  let B : Finset ℕ := (Finset.range (N - m)).filter fun j ↦ InfiniteWord.infSlice w (j + 1) m = u.1
  let Bimg : Finset ℕ := B.image (· + 1)
  have hset : (Finset.range (N + 1 - m)).filter (fun i ↦ InfiniteWord.infSlice w i m = u.1) =
      if prefixWord w m = u.1 then insert 0 Bimg else Bimg := by
    ext i
    split_ifs with hpref
    · rw [prefixWord_def] at hpref
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Bimg, Finset.mem_image, B]
      constructor
      · rintro ⟨hi, heq⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j, ⟨by omega, heq⟩, rfl⟩
      · rintro (rfl | ⟨j, ⟨hj, heq⟩, rfl⟩)
        · exact ⟨by omega, hpref⟩
        · exact ⟨by omega, heq⟩
    · rw [prefixWord_def] at hpref
      simp only [Finset.mem_filter, Finset.mem_range, Bimg, Finset.mem_image, B]
      constructor
      · rintro ⟨hi, heq⟩
        cases i with
        | zero => exact (hpref heq).elim
        | succ j => exact ⟨j, ⟨by omega, heq⟩, rfl⟩
      · rintro ⟨j, ⟨hj, heq⟩, rfl⟩
        exact ⟨by omega, heq⟩
  rw [hset]
  have hcard_split :
      (if prefixWord w m = u.1 then insert 0 Bimg else Bimg).card =
        B.card + if prefixWord w m = u.1 then 1 else 0 := by
    have hcard_img : Bimg.card = B.card := Finset.card_image_of_injective B Nat.succ_injective
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp [Bimg]), hcard_img]
    · rw [hcard_img, Nat.add_zero]
  rw [hcard_split]
  congr 1
  let T : Finset (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    Finset.univ.filter fun v ↦ v.1.drop 1 = u.1
  let g : ℕ → InfiniteWord.oneSidedLanguageOfLength w (m + 1) :=
    fun j ↦ ⟨InfiniteWord.infSlice w j (m + 1), ⟨j, rfl⟩⟩
  have hmaps : ∀ j ∈ B, g j ∈ T := by
    intro j hj
    simp only [T, g, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel, (Finset.mem_filter.mp hj).2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_drop : v.1.drop 1 = u.1 := (Finset.mem_filter.mp hv).2
  have hv_len : v.1.length = m + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
  rw [factorCountInPrefix_eq_card_filter_infSlice w (Nat.succ_pos m) hv_len N,
    show N + 1 - (m + 1) = N - m by omega]
  refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  simp only [B, g, Finset.mem_filter, Finset.mem_range, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨hj, -⟩, heq⟩; exact ⟨hj, heq⟩
  · rintro ⟨hj, heq⟩
    refine ⟨⟨hj, ?_⟩, heq⟩
    rw [← hv_drop, ← heq, InfiniteWord.infSlice_drop, Nat.succ_sub_one]

/-- Exact letter-prefix counting identity: for every letter `a` and lengths `m, N`,
`|pref_N(w)|_a` equals the sum of `|pref_N(w)|_v` over `v ∈ L_{m+1}(w)` starting with `a`, plus
the count of boundary positions `i ∈ [N - m, N)` with `w i = a`. -/
theorem letterCountInPrefix_eq_sum_head_add [DecidableEq α] (w : ℕ → α) (m N : ℕ) (a : α)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))] :
    letterCountInPrefix w a N =
      (∑ v ∈ Finset.univ.filter
          (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.head? = some a),
          factorCountInPrefix w v.1 N) +
        ((Finset.Ico (N - m) N).filter (w · = a)).card := by
  have hletter : letterCountInPrefix w a N = ((Finset.range N).filter (w · = a)).card := by
    rw [letterCountInPrefix_eq_card_filter]
    exact congrArg Finset.card (Finset.ext fun i ↦ by simp)
  have hrange : Finset.range N = Finset.range (N - m) ∪ Finset.Ico (N - m) N := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.range (N - m)).filter (w · = a))
      ((Finset.Ico (N - m) N).filter (w · = a)) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi2).1).1
      omega
  rw [hletter, hrange, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  let A : Finset ℕ := (Finset.range (N - m)).filter (w · = a)
  let T : Finset (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    Finset.univ.filter fun v ↦ v.1.head? = some a
  let g : ℕ → InfiniteWord.oneSidedLanguageOfLength w (m + 1) :=
    fun i ↦ ⟨InfiniteWord.infSlice w i (m + 1), ⟨i, rfl⟩⟩
  have hhead : ∀ i : ℕ, (InfiniteWord.infSlice w i (m + 1)).head? = some (w i) := fun i ↦ by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp),
      InfiniteWord.getElem_infSlice, Nat.add_zero]
  have hmaps : ∀ i ∈ A, g i ∈ T := fun i hi ↦ by
    simp only [T, g, Finset.mem_filter, Finset.mem_univ, true_and, hhead,
      (Finset.mem_filter.mp hi).2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_head : v.1.head? = some a := (Finset.mem_filter.mp hv).2
  have hv_len : v.1.length = m + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
  rw [factorCountInPrefix_eq_card_filter_infSlice w (Nat.succ_pos m) hv_len N,
    show N + 1 - (m + 1) = N - m by omega]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [A, g, Finset.mem_filter, Finset.mem_range, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨hi, -⟩, heq⟩; exact ⟨hi, heq⟩
  · rintro ⟨hi, heq⟩
    refine ⟨⟨hi, Option.some.inj ((hhead i).symm.trans (by rw [heq, hv_head]))⟩, heq⟩

/-- Upper bound for `letterCountInPrefix` via length-`(m + 1)` factors starting with `a`
(boundary error at most `m`). -/
theorem letterCountInPrefix_le_sum_head_add [DecidableEq α] (w : ℕ → α) (m N : ℕ) (a : α)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))] :
    letterCountInPrefix w a N ≤
      (∑ v ∈ Finset.univ.filter
          (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.head? = some a),
          factorCountInPrefix w v.1 N) + m := by
  rw [letterCountInPrefix_eq_sum_head_add w m N a]
  have hrem : ((Finset.Ico (N - m) N).filter (w · = a)).card ≤ m :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  omega

private lemma sum_factorCountInPrefix_one (w : ℕ → α)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w 1)] (N : ℕ) :
    ∑ v : InfiniteWord.oneSidedLanguageOfLength w 1, factorCountInPrefix w v.1 N = N := by
  classical
  let g : ℕ → InfiniteWord.oneSidedLanguageOfLength w 1 :=
    fun i ↦ ⟨InfiniteWord.infSlice w i 1, ⟨i, rfl⟩⟩
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := Finset.range N) (t := (Finset.univ : Finset _)) (f := g) fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_range] at hcard
  refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hcard.symm
  have hv_len : v.1.length = 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
  rw [factorCountInPrefix_eq_card_filter_infSlice w le_rfl hv_len N, Nat.add_sub_cancel]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp [g, Subtype.ext_iff])

private lemma tendsto_sum_finset_real {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (g i))) :
    Tendsto (fun l ↦ ∑ i ∈ s, u i l) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_div_of_count_bounds {ι : Type*} (T : Finset ι) (c : ι → ℕ → ℕ)
    (b : ℕ → ℕ) (K : ℕ) {φ : ℕ → ℕ} (hφ : StrictMono φ) (f : ι → ℝ)
    (hf : ∀ v ∈ T, Tendsto (fun l ↦ (c v (φ l) : ℝ) / (φ l : ℝ)) atTop (𝓝 (f v)))
    (hlo : ∀ᶠ l in atTop, ∑ v ∈ T, c v (φ l) ≤ b (φ l))
    (hhi : ∀ᶠ l in atTop, b (φ l) ≤ (∑ v ∈ T, c v (φ l)) + K) :
    Tendsto (fun l ↦ (b (φ l) : ℝ) / (φ l : ℝ)) atTop (𝓝 (∑ v ∈ T, f v)) := by
  have hsum : Tendsto (fun l ↦ ∑ v ∈ T, (c v (φ l) : ℝ) / (φ l : ℝ)) atTop (𝓝 (∑ v ∈ T, f v)) :=
    tendsto_sum_finset_real T _ f hf
  have hzero : Tendsto (fun l : ℕ ↦ (K : ℝ) / (φ l : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).comp hφ.tendsto_atTop
  have hupper : Tendsto (fun l ↦ (∑ v ∈ T, (c v (φ l) : ℝ) / (φ l : ℝ)) + (K : ℝ) / (φ l : ℝ))
      atTop (𝓝 (∑ v ∈ T, f v)) := by
    simpa only [add_zero] using hsum.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hupper ?_ ?_
  · filter_upwards [hlo] with l hl
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)
  · filter_upwards [hhi] with l hl
    rw [← Finset.sum_div, ← Nat.cast_sum, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)

/-- Right-extension conservation limit: if length-`(m + 1)` empirical frequencies converge along
`φ` to `f`, then every length-`m` factor `u` has subsequential frequency equal to the sum of `f v`
over right extensions `v` of `u`. -/
theorem tendsto_factorFreq_right [DecidableEq α] (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f v)))
    (u : InfiniteWord.oneSidedLanguageOfLength w m) :
    Tendsto (fun l ↦ (factorCountInPrefix w u.1 (φ l) : ℝ) / (φ l : ℝ)) atTop
      (𝓝 (∑ v ∈ Finset.univ.filter
        (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.take m = u.1), f v)) := by
  let T : Finset (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    Finset.univ.filter fun v ↦ v.1.take m = u.1
  cases m with
  | zero =>
    have hu : u.1 = [] :=
      Set.mem_singleton_iff.mp (InfiniteWord.oneSidedLanguageOfLength_zero w ▸ u.2)
    have hT : T = Finset.univ := by ext v; simp [T, hu]
    refine (tendsto_sum_finset_real T _ f fun v _ ↦ hf v).congr fun l ↦ ?_
    rw [hT, ← Finset.sum_div, ← Nat.cast_sum, sum_factorCountInPrefix_one, hu,
      factorCountInPrefix_def, @InfiniteWord.wordOccurrenceCount_nil _ (Classical.decEq α),
      length_prefixWord]
  | succ m' =>
    refine tendsto_div_of_count_bounds T (fun v N ↦ factorCountInPrefix w v.1 N)
      (fun N ↦ factorCountInPrefix w u.1 N) 1 hφ f (fun v _ ↦ hf v) ?_ ?_
    · filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (m' + 1))] with l hl
      rw [factorCountInPrefix_eq_sum_right w (Nat.succ_pos m') hl u]
      exact Nat.le_add_right _ _
    · filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (m' + 1))] with l hl
      rw [factorCountInPrefix_eq_sum_right w (Nat.succ_pos m') hl u]
      have h1 : (if InfiniteWord.infSlice w (φ l - (m' + 1)) (m' + 1) = u.1 then 1 else 0) ≤ 1 :=
        by split_ifs <;> omega
      exact Nat.add_le_add_left h1 _

/-- Left-extension conservation limit: if length-`(m + 1)` empirical frequencies converge along
`φ` to `f`, then every length-`m` factor `u` has subsequential frequency equal to the sum of `f v`
over left extensions `v` of `u`. -/
theorem tendsto_factorFreq_left [DecidableEq α] (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f v)))
    (u : InfiniteWord.oneSidedLanguageOfLength w m) :
    Tendsto (fun l ↦ (factorCountInPrefix w u.1 (φ l) : ℝ) / (φ l : ℝ)) atTop
      (𝓝 (∑ v ∈ Finset.univ.filter
        (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.drop 1 = u.1), f v)) := by
  let T : Finset (InfiniteWord.oneSidedLanguageOfLength w (m + 1)) :=
    Finset.univ.filter fun v ↦ v.1.drop 1 = u.1
  cases m with
  | zero =>
    have hu : u.1 = [] :=
      Set.mem_singleton_iff.mp (InfiniteWord.oneSidedLanguageOfLength_zero w ▸ u.2)
    have hT : T = Finset.univ := by
      ext v
      have hv_len : v.1.length = 1 :=
        InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hu, iff_true]
      exact List.drop_eq_nil_of_le (by omega)
    refine (tendsto_sum_finset_real T _ f fun v _ ↦ hf v).congr fun l ↦ ?_
    rw [hT, ← Finset.sum_div, ← Nat.cast_sum, sum_factorCountInPrefix_one, hu,
      factorCountInPrefix_def, @InfiniteWord.wordOccurrenceCount_nil _ (Classical.decEq α),
      length_prefixWord]
  | succ m' =>
    refine tendsto_div_of_count_bounds T (fun v N ↦ factorCountInPrefix w v.1 N)
      (fun N ↦ factorCountInPrefix w u.1 N) 1 hφ f (fun v _ ↦ hf v) ?_ ?_
    · filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (m' + 1))] with l hl
      rw [factorCountInPrefix_eq_sum_left w (Nat.succ_pos m') hl u]
      exact Nat.le_add_right _ _
    · filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (m' + 1))] with l hl
      rw [factorCountInPrefix_eq_sum_left w (Nat.succ_pos m') hl u]
      have h1 : (if prefixWord w (m' + 1) = u.1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      exact Nat.add_le_add_left h1 _

/-- Double conservation law `(eq:double_conservation_law)` (Kirchhoff's junction rule): for every
vertex `u ∈ L_m(w)`, total outgoing frequency equals total incoming frequency. -/
theorem sum_right_eq_sum_left_of_tendsto_factorFreq [DecidableEq α] (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f v)))
    (u : InfiniteWord.oneSidedLanguageOfLength w m) :
    ∑ v ∈ Finset.univ.filter
        (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.take m = u.1), f v =
      ∑ v ∈ Finset.univ.filter
        (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.drop 1 = u.1), f v :=
  tendsto_nhds_unique (tendsto_factorFreq_right w m hφ hf u) (tendsto_factorFreq_left w m hφ hf u)

/-- Lemma `lemma:eigenvector`: every subsequential limit of length-`(m + 1)` empirical factor
frequencies lies in `ker_ℝ(flowMatrix ℝ w m)`. -/
theorem mem_ker_flowMatrix_of_tendsto_factorFreq (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f v))) :
    f ∈ LinearMap.ker (flowMatrix ℝ w m).mulVecLin := by
  classical
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext u
  simp only [Matrix.mulVec, dotProduct, flowMatrix_apply, rightExtMatrix_apply, leftExtMatrix_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Pi.zero_apply,
    ← Finset.sum_filter]
  exact sub_eq_zero.mpr (sum_right_eq_sum_left_of_tendsto_factorFreq w m hφ hf u)

/-- Specialization of Lemma `lemma:eigenvector` when all length-`(m + 1)` factor frequencies
exist. -/
theorem mem_ker_flowMatrix_of_hasFactorFreq (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, HasFactorFreq w v.1 (f v)) :
    f ∈ LinearMap.ker (flowMatrix ℝ w m).mulVecLin :=
  mem_ker_flowMatrix_of_tendsto_factorFreq w m strictMono_id fun v ↦ hasFactorFreq_iff.mp (hf v)

/-- Letter-frequency convergence from length-`(m + 1)` factor frequencies: empirical frequency of
letter `a` converges along `φ` to `∑_{v starts with a} f v`. -/
theorem tendsto_letterFreq_of_tendsto_factorFreq [DecidableEq α] (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f v)))
    (a : α) :
    Tendsto (fun l ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ)) atTop
      (𝓝 (∑ v ∈ Finset.univ.filter
        (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.head? = some a), f v)) :=
  tendsto_div_of_count_bounds
    (Finset.univ.filter fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦
      v.1.head? = some a)
    (fun v N ↦ factorCountInPrefix w v.1 N) (fun N ↦ letterCountInPrefix w a N) m hφ f
    (fun v _ ↦ hf v)
    (Eventually.of_forall fun l ↦ by
      rw [letterCountInPrefix_eq_sum_head_add w m (φ l) a]
      exact Nat.le_add_right _ _)
    (Eventually.of_forall fun l ↦ letterCountInPrefix_le_sum_head_add w m (φ l) a)

/-- Letter-frequency marginalization (Ch. 3 §2.4): if letter `a` has subsequential frequency `f_a`
along `φ`, then `f_a = ∑_{v starts with a} f v`. -/
theorem letterFreq_eq_sum_head_of_tendsto_factorFreq [DecidableEq α] (w : ℕ → α) (m : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (m + 1))]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : InfiniteWord.oneSidedLanguageOfLength w (m + 1) → ℝ}
    (hf : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f v)))
    {a : α} {f_a : ℝ}
    (ha : Tendsto (fun l ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ)) atTop (𝓝 f_a)) :
    f_a = ∑ v ∈ Finset.univ.filter
      (fun v : InfiniteWord.oneSidedLanguageOfLength w (m + 1) ↦ v.1.head? = some a), f v :=
  tendsto_nhds_unique ha (tendsto_letterFreq_of_tendsto_factorFreq w m hφ hf a)

/-- **Theorem of Andrieu and Cassaigne** (Ch. 3 §3, repaired): for any infinite word `w`, length
`n`, and field `K` (in particular `ℚ` or `ℝ`), the flow matrix `M` of `w` for length `n`
satisfies:
1. `ker_K(Mᵀ) = Span_K((1, ..., 1))`;
2. `dim ker_K(M) = p_w(n + 1) - p_w(n) + 1`;
3. any subsequential limit `(f_v)_{v ∈ L_{n+1}(w)}` of empirical length-`(n + 1)` factor
   frequencies (in particular, the factor frequency vector when it exists) lies in `ker_ℝ(M)`. -/
theorem andrieu_cassaigne_flowMatrix_theorem (K : Type*) [Field K] (w : ℕ → α) (n : ℕ)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w n)]
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w (n + 1))] :
    LinearMap.ker (flowMatrix K w n)ᵀ.mulVecLin =
        Submodule.span K {fun _ : InfiniteWord.oneSidedLanguageOfLength w n ↦ (1 : K)} ∧
      Module.finrank K (LinearMap.ker (flowMatrix K w n).mulVecLin) =
        InfiniteWord.oneSidedComplexity w (n + 1) - InfiniteWord.oneSidedComplexity w n + 1 ∧
      ∀ (φ : ℕ → ℕ) (f : InfiniteWord.oneSidedLanguageOfLength w (n + 1) → ℝ),
        StrictMono φ →
        (∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
          atTop (𝓝 (f v))) →
        f ∈ LinearMap.ker (flowMatrix ℝ w n).mulVecLin :=
  ⟨ker_transpose_flowMatrix_eq_span_ones K w n,
    finrank_ker_flowMatrix_eq K w n,
    fun _ _ hφ hf ↦ mem_ker_flowMatrix_of_tendsto_factorFreq w n hφ hf⟩

end FactorCountingAndConservation

end Papers.arxiv_2603_07816
