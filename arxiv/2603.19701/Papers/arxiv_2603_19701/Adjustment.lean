module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Shibatani, Yutaro Yamaguchi,
   "Envy-Free School Redistricting Between Two Groups", arXiv:2603.19701,
   https://arxiv.org/abs/2603.19701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19701.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2603_19701.EasyAndSwapped
import Papers.arxiv_2603_19701.NetworkCirculation

/-!
# Adjustment Algorithm (Algorithm 1), Lemmas 4–7, and Theorem 1 (Existence)

Formalizes Algorithm 1 (`alg:adjustment`, `main.tex:393-411`), Lemma 4 (`lem:e`,
`main.tex:375-416`), Lemma 5 (`lem:f`, `main.tex:419-462`), Lemma 6 (`lem:g`,
`main.tex:464-475`), Lemma 7 (`lem:h`, `main.tex:477-513`), and the existence half of
Theorem 1 (`thm:a`, `main.tex:141-144`) of Daisuke Shibatani and Yutaro Yamaguchi,
*"Envy-Free School Redistricting Between Two Groups"* (`arXiv:2603.19701`).

## Main definitions

* `Papers.arxiv_2603_19701.AdjustInvariant`: loop invariant maintained by Algorithm 1.
* `Papers.arxiv_2603_19701.SimpleStudentPath`: a simple directed path `P` in `G_X` from an
  excess school `s` to a deficient school `t`, together with the group-1 students moved along
  its edges.
* `Papers.arxiv_2603_19701.updateAlongPath`: Step 2(c) update `X(j) ← A'(j)` along a simple
  path `P`.

## Main results

* `Papers.arxiv_2603_19701.exists_deficient_reachable`: Lemma 5 (`lem:f`).
* `Papers.arxiv_2603_19701.adjustment_terminates_and_spec`: Algorithm 1 (`alg:adjustment`),
  Lemma 6 (`lem:g`), and Lemma 7 (`lem:h`), showing termination in `Φ_A / 2 ≤ |M| / 2`
  iterations with a balanced, 1-relaxed envy-free output.
* `Papers.arxiv_2603_19701.isOneRelaxedEnvyFree_of_equal_group_counts`: core envy-freeness
  criterion of Lemma 7 (`lem:h`).
* `Papers.arxiv_2603_19701.exists_adjusted_allocation`: Lemma 4 (`lem:e`).
* `Papers.arxiv_2603_19701.exists_oneRelaxedEnvyFree`: Theorem 1 (`thm:a`, existence).
-/

public section

namespace Papers.arxiv_2603_19701

open Cslib.Algorithms.Lean.MaxFlow

section Invariant

variable {N M R : Type*} [Fintype N] [DecidableEq M]
  {I : SchoolRedistrictingInstance N M (Fin 2) R}

/-- Loop invariant maintained by Algorithm 1 (`alg:adjustment`, `main.tex:393-411`): group-2
students are never moved from `A`, and every school's discrepancy either retains its initial
value `Δ_{A, k}` or has been resolved to `0`. -/
structure AdjustInvariant (A X : Allocation I) : Prop where
  /-- Group-2 students are never moved during Algorithm 1. -/
  group2_eq : ∀ j : N, I.group j = 1 → X j = A j
  /-- Each school's discrepancy either equals `Δ_{A, k}` or has been resolved to `0`. -/
  discrepancy_eq_or_zero : ∀ k : M, X.discrepancy k = A.discrepancy k ∨ X.discrepancy k = 0

theorem adjustInvariant_refl (A : Allocation I) : AdjustInvariant A A where
  group2_eq _ _ := rfl
  discrepancy_eq_or_zero _ := Or.inl rfl

theorem AdjustInvariant.group2_card_eq {A X : Allocation I} (hinv : AdjustInvariant A X) (k : M) :
    (X.groupSchoolStudents 1 k).card = (A.groupSchoolStudents 1 k).card := by
  congr 1
  ext j
  simp only [Allocation.mem_groupSchoolStudents]
  constructor
  · rintro ⟨hXk, hg⟩
    exact ⟨(hinv.group2_eq j hg).symm.trans hXk, hg⟩
  · rintro ⟨hAk, hg⟩
    exact ⟨(hinv.group2_eq j hg).trans hAk, hg⟩

theorem AdjustInvariant.isBalanced {A X : Allocation I} (hbal : A.IsBalanced)
    (hinv : AdjustInvariant A X) : X.IsBalanced := by
  rw [Allocation.isBalanced_iff]
  intro k
  rcases hinv.discrepancy_eq_or_zero k with h | h
  · rw [h]; exact (Allocation.isBalanced_iff).mp hbal k
  · simp [h]

theorem AdjustInvariant.capacityDevAt_le_one {A X : Allocation I}
    (hA : A.IsAmountPreserving) (hbal : A.IsBalanced) (hinv : AdjustInvariant A X) (k : M) :
    X.capacityDevAt k ≤ 1 := by
  rw [Allocation.capacityDevAt_eq_natAbs, X.card_schoolStudents_two,
    ← (Allocation.isAmountPreserving_iff).mp hA k, A.card_schoolStudents_two,
    hinv.group2_card_eq k]
  have hdX := X.discrepancy_eq_sub k
  have hdA := A.discrepancy_eq_sub k
  have hg2 := hinv.group2_card_eq k
  have hbA := (Allocation.isBalanced_iff).mp hbal k
  rcases hinv.discrepancy_eq_or_zero k with h | h <;> omega

end Invariant

section Paths

variable {N M R : Type*} {I : SchoolRedistrictingInstance N M (Fin 2) R}

/-- A simple directed path `P = (v_0, v_1, ..., v_ℓ)` in `G_X` from `s` to `t`, paired with a
group-1 student `j_r ∈ N_1` realizing each directed edge `(v_r, v_{r+1})` (`main.tex:404-405`). -/
structure SimpleStudentPath (X A' : Allocation I) (s t : M) where
  /-- Sequence of distinct schools `v_0, v_1, ..., v_ℓ`. -/
  nodes : List M
  /-- Group-1 students `j_0, ..., j_{ℓ-1}` moved along the edges of `P`. -/
  students : List N
  /-- Distinctness of vertices along `P` (simple path). -/
  nodes_nodup : nodes.Nodup
  /-- Path starts at `s`. -/
  head_eq : nodes.head? = some s
  /-- Path ends at `t`. -/
  last_eq : nodes.getLast? = some t
  /-- Length relation `|nodes| = |students| + 1`. -/
  len_eq : nodes.length = students.length + 1
  /-- Each student `students[r]` belongs to group 1 and realizes edge `(nodes[r], nodes[r + 1])`. -/
  edge_spec : ∀ (r : ℕ) (hr : r < students.length),
    I.group (students[r]'hr) = 0 ∧
    X (students[r]'hr) = nodes[r]'(by omega) ∧
    A' (students[r]'hr) = nodes[r + 1]'(by omega)

/-- Extract a `SimpleStudentPath` from any reachability witness `s ⇝ t` in `G_X`. -/
theorem exists_simpleStudentPath {X A' : Allocation I} {s t : M}
    (hreach : Allocation.Reachable X A' s t) :
    Nonempty (SimpleStudentPath X A' s t) := by
  classical
  obtain ⟨nodes, hnd, hhead, hlast, harcs⟩ :=
    exists_nodup_list_of_reflTransGen ((Allocation.reachable_iff).mp hreach)
  have hne : nodes ≠ [] := by
    intro h; simp [h] at hhead
  have hlen_arcs : (pathArcs nodes).length + 1 = nodes.length := length_pathArcs_add_one hne
  have hex : ∀ e : M × M, e ∈ pathArcs nodes → ∃ j : N, I.group j = 0 ∧ X j = e.1 ∧ A' j = e.2 :=
    fun e he ↦ (Allocation.adjRel_iff).mp (harcs e he)
  have hget_arcs : ∀ (l : List M) (r : ℕ) (hr : r < (pathArcs l).length),
      (pathArcs l)[r]'hr = (l[r]'(by
          have hne' : l ≠ [] := by intro h; simp [h] at hr
          have := length_pathArcs_add_one hne'; omega),
        l[r + 1]'(by
          have hne' : l ≠ [] := by intro h; simp [h] at hr
          have := length_pathArcs_add_one hne'; omega)) := by
    intro l
    induction l with
    | nil => intro r hr; simp at hr
    | cons u rest ih =>
      cases rest with
      | nil => intro r hr; simp at hr
      | cons v tail =>
        intro r hr
        cases r with
        | zero => simp [pathArcs]
        | succ r' =>
          simp only [pathArcs_cons_cons, List.getElem_cons_succ]
          exact ih r' (by simpa [pathArcs_cons_cons] using hr)
  let students : List N :=
    (List.finRange (pathArcs nodes).length).map fun idx ↦
      Classical.choose (hex ((pathArcs nodes)[idx.1]'idx.2) (List.getElem_mem idx.2))
  refine ⟨{
    nodes := nodes
    students := students
    nodes_nodup := hnd
    head_eq := hhead
    last_eq := hlast
    len_eq := by simp [students, hlen_arcs]
    edge_spec := fun r hr ↦ by
      have hr' : r < (pathArcs nodes).length := by simpa [students] using hr
      have hspec :=
        Classical.choose_spec (hex ((pathArcs nodes)[r]'hr') (List.getElem_mem hr'))
      have hstu_eq : students[r]'hr =
          Classical.choose (hex ((pathArcs nodes)[r]'hr') (List.getElem_mem hr')) := by
        simp [students]
      have harc_eq := hget_arcs nodes r hr'
      rw [hstu_eq]
      refine ⟨hspec.1, ?_, ?_⟩
      · rw [hspec.2.1, harc_eq]
      · rw [hspec.2.2, harc_eq]
  }⟩

/-- Step 2(c) update of Algorithm 1 (`main.tex:405`): reassign each student `j` on `P` to `A'(j)`
while keeping all other students unchanged. -/
def updateAlongPath [DecidableEq N] {X A' : Allocation I} {s t : M}
    (P : SimpleStudentPath X A' s t) : Allocation I where
  toFun j := if j ∈ P.students then A' j else X j
  accessible j := by
    split_ifs
    · exact A'.accessible j
    · exact X.accessible j

theorem updateAlongPath_apply [DecidableEq N] {X A' : Allocation I} {s t : M}
    (P : SimpleStudentPath X A' s t) (j : N) :
    updateAlongPath P j = if j ∈ P.students then A' j else X j := by
  rfl

private theorem nodes_getElem_inj {X A' : Allocation I} {s t : M}
    (P : SimpleStudentPath X A' s t) {i j : ℕ} (hi : i < P.nodes.length) (hj : j < P.nodes.length)
    (heq : P.nodes[i]'hi = P.nodes[j]'hj) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp P.nodes_nodup
  have hfin : (⟨i, hi⟩ : Fin P.nodes.length) = ⟨j, hj⟩ := hinj heq
  exact congrArg Fin.val hfin

/-- Every student moved along a simple path `P` belongs to group 1 and strictly changes school
(fixed students with `X(j) = A'(j)` are never moved, `main.tex:390`). -/
theorem SimpleStudentPath.mem_students_spec {X A' : Allocation I} {s t : M}
    (P : SimpleStudentPath X A' s t) {j : N} (hj : j ∈ P.students) :
    I.group j = 0 ∧ X j ≠ A' j := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hj
  obtain ⟨hg, hx, ha⟩ := P.edge_spec r hr
  refine ⟨hg, ?_⟩
  rw [hx, ha]
  intro heq
  have := nodes_getElem_inj P (by have := P.len_eq; omega) (by have := P.len_eq; omega) heq
  omega

/-- The students moved along a simple path `P` are pairwise distinct. -/
theorem SimpleStudentPath.students_nodup {X A' : Allocation I} {s t : M}
    (P : SimpleStudentPath X A' s t) : P.students.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  dsimp only at heq
  have hx1 := (P.edge_spec i.1 i.2).2.1
  have hx2 := (P.edge_spec j.1 j.2).2.1
  rw [heq] at hx1
  have hnodes : P.nodes[i.1]'(by have := P.len_eq; omega) =
      P.nodes[j.1]'(by have := P.len_eq; omega) := hx1.symm.trans hx2
  exact Fin.ext (nodes_getElem_inj P (by have := P.len_eq; omega)
    (by have := P.len_eq; omega) hnodes)

/-- Exact group-1 school count update for Step 2(c) of Algorithm 1 (`main.tex:471-473`):
`|X'⁻¹_1(s)| = |X⁻¹_1(s)| - 1`, `|X'⁻¹_1(t)| = |X⁻¹_1(t)| + 1`, and `|X'⁻¹_1(k)| = |X⁻¹_1(k)|`
for all `k ≠ s, t`. -/
theorem card_groupSchoolStudents_updateAlongPath [Fintype N] [DecidableEq N] [DecidableEq M]
    {X A' : Allocation I} {s t : M} (hst : s ≠ t) (P : SimpleStudentPath X A' s t) (k : M) :
    (((updateAlongPath P).groupSchoolStudents 0 k).card : ℤ) =
      ((X.groupSchoolStudents 0 k).card : ℤ) +
        (if k = t then 1 else 0) - (if k = s then 1 else 0) := by
  classical
  let moved : Finset N := P.students.toFinset
  let outAt : Finset N := moved.filter fun j ↦ X j = k
  let inAt : Finset N := moved.filter fun j ↦ A' j = k
  have hout_sub : outAt ⊆ X.groupSchoolStudents 0 k := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjm, hXk⟩
    have hjP : j ∈ P.students := List.mem_toFinset.mp hjm
    exact Allocation.mem_groupSchoolStudents.mpr ⟨hXk, (P.mem_students_spec hjP).1⟩
  have hdisj : Disjoint (X.groupSchoolStudents 0 k \ outAt) inAt := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_sdiff.mp hj1 with ⟨hjX, hjnot⟩
    rcases Finset.mem_filter.mp hj2 with ⟨hjm, _⟩
    exact hjnot (Finset.mem_filter.mpr ⟨hjm, (Allocation.mem_groupSchoolStudents.mp hjX).1⟩)
  have hset : (updateAlongPath P).groupSchoolStudents 0 k =
      (X.groupSchoolStudents 0 k \ outAt) ∪ inAt := by
    ext j
    simp only [Allocation.mem_groupSchoolStudents, updateAlongPath_apply, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_filter, moved, outAt, inAt, List.mem_toFinset]
    by_cases hj : j ∈ P.students
    · simp only [hj, ↓reduceIte, true_and]
      constructor
      · rintro ⟨hAk, _⟩; exact Or.inr hAk
      · rintro (⟨⟨hXk, _⟩, hnot⟩ | hAk)
        · exact absurd hXk hnot
        · exact ⟨hAk, (P.mem_students_spec hj).1⟩
    · simp [hj]
  have hcard_eq : (((updateAlongPath P).groupSchoolStudents 0 k).card : ℤ) =
      ((X.groupSchoolStudents 0 k).card : ℤ) + (inAt.card : ℤ) - (outAt.card : ℤ) := by
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hout_sub]
    have hle : outAt.card ≤ (X.groupSchoolStudents 0 k).card := Finset.card_le_card hout_sub
    omega
  have hnodes_len : P.nodes.length = P.students.length + 1 := P.len_eq
  have h0_eq : P.nodes[0]'(by omega) = s := by
    have := P.head_eq
    rw [List.head?_eq_some_iff] at this
    rcases this with ⟨tail, htail⟩
    simp [htail]
  have hlast_eq : P.nodes[P.students.length]'(by omega) = t := by
    have := P.last_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    simpa [hnodes_len] using this
  have hlen_pos : 0 < P.students.length := by
    by_contra h0
    have hz : P.students.length = 0 := by omega
    have hidx : P.nodes[0]'(by omega) = P.nodes[P.students.length]'(by omega) := by
      congr 1
      exact hz.symm
    exact hst (h0_eq.symm.trans (hidx.trans hlast_eq))
  let Pout : Prop := ∃ (r : ℕ) (hr : r < P.students.length), P.nodes[r]'(by omega) = k
  let Pin : Prop := ∃ (r : ℕ) (hr : r < P.students.length), P.nodes[r + 1]'(by omega) = k
  have hout_card : outAt.card = if Pout then 1 else 0 := by
    split_ifs with hex
    · rcases hex with ⟨r, hr, hrk⟩
      have huniq : outAt = {P.students[r]'hr} := by
        ext j
        simp only [outAt, moved, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hjP, hXk⟩
          obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hjP
          have hr'k : P.nodes[r']'(by omega) = k := (P.edge_spec r' hr').2.1.symm.trans hXk
          have hidx := nodes_getElem_inj P (by omega) (by omega) (hr'k.trans hrk.symm)
          subst hidx; rfl
        · rintro rfl
          exact ⟨List.getElem_mem hr, (P.edge_spec r hr).2.1.trans hrk⟩
      rw [huniq, Finset.card_singleton]
    · apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjm, hXk⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hjm)
      exact hex ⟨r, hr, (P.edge_spec r hr).2.1.symm.trans hXk⟩
  have hin_card : inAt.card = if Pin then 1 else 0 := by
    split_ifs with hex
    · rcases hex with ⟨r, hr, hrk⟩
      have huniq : inAt = {P.students[r]'hr} := by
        ext j
        simp only [inAt, moved, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hjP, hAk⟩
          obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hjP
          have hr'k : P.nodes[r' + 1]'(by omega) = k := (P.edge_spec r' hr').2.2.symm.trans hAk
          have hidx := nodes_getElem_inj P (by omega) (by omega) (hr'k.trans hrk.symm)
          have hidx' : r' = r := by omega
          subst hidx'; rfl
        · rintro rfl
          exact ⟨List.getElem_mem hr, (P.edge_spec r hr).2.2.trans hrk⟩
      rw [huniq, Finset.card_singleton]
    · apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjm, hAk⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hjm)
      exact hex ⟨r, hr, (P.edge_spec r hr).2.2.symm.trans hAk⟩
  rw [hcard_eq, hout_card, hin_card]
  by_cases hks : k = s
  · subst hks
    have hout1 : Pout := ⟨0, hlen_pos, h0_eq⟩
    have hin0 : ¬ Pin := by
      rintro ⟨r, hr, hrk⟩
      have := nodes_getElem_inj P (by omega) (by omega) (hrk.trans h0_eq.symm)
      omega
    simp only [hout1, hin0, hst, ↓reduceIte]
    omega
  · by_cases hkt : k = t
    · subst hkt
      have hin1 : Pin := ⟨P.students.length - 1, by omega, by
        convert hlast_eq using 2
        omega⟩
      have hout0 : ¬ Pout := by
        rintro ⟨r, hr, hrk⟩
        have := nodes_getElem_inj P (by omega) (by omega) (hrk.trans hlast_eq.symm)
        omega
      simp only [hin1, hout0, Ne.symm hst, ↓reduceIte]
      omega
    · have hiff : Pout ↔ Pin := by
        constructor
        · rintro ⟨r, hr, hrk⟩
          have hrpos : 0 < r := by
            by_contra h0
            have hz : r = 0 := by omega
            subst hz
            exact hks (hrk.symm.trans h0_eq)
          refine ⟨r - 1, by omega, ?_⟩
          convert hrk using 2
          omega
        · rintro ⟨r, hr, hrk⟩
          have hrlt : r + 1 < P.students.length := by
            by_contra hge
            have heq : r + 1 = P.students.length := by omega
            have : P.nodes[P.students.length]'(by omega) = k := by
              convert hrk using 2
              exact heq.symm
            exact hkt (this.symm.trans hlast_eq)
          exact ⟨r + 1, hrlt, hrk⟩
      simp only [hks, hkt, ↓reduceIte]
      by_cases h : Pout
      · simp only [h, hiff.mp h, ↓reduceIte]; omega
      · simp only [h, show ¬ Pin from fun hp ↦ h (hiff.mpr hp), ↓reduceIte]; omega

end Paths

section AlgorithmLoop

variable {N M R : Type*} [Fintype N] [Fintype M] [DecidableEq M]
  {I : SchoolRedistrictingInstance N M (Fin 2) R}

/-- **Lemma 5 (`lem:f`, `main.tex:419-462`)**: let `X` be an allocation during an iteration of
Algorithm 1 (`AdjustInvariant A X`, where `A` is balanced and `A'` is perfectly-swapped with
respect to `A`). For any excess school `s ∈ S_X`, the set `R = {k ∈ M | s ⇝ k}` of schools
reachable from `s` in `G_X` contains at least one deficient school `t ∈ T_X`. -/
theorem exists_deficient_reachable {A A' X : Allocation I}
    (hbal : A.IsBalanced) (hswap : A.IsPerfectlySwapped A') (hinv : AdjustInvariant A X)
    {s : M} (hs : s ∈ X.excessSchools) :
    ∃ t : M, Allocation.Reachable X A' s t ∧ t ∈ X.deficientSchools := by
  classical
  let R : Finset M := Finset.univ.filter fun k ↦ Allocation.Reachable X A' s k
  have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Allocation.reachable_refl X A' s⟩
  by_contra hno
  push Not at hno
  -- No school in `R` is deficient, so `Δ_{X, k} ≥ 0` on `R` and `Δ_{X, s} = 1`.
  have hnonneg : ∀ k ∈ R, (0 : ℤ) ≤ X.discrepancy k := by
    intro k hk
    have hmem : Allocation.Reachable X A' s k := (Finset.mem_filter.mp hk).2
    have hnotdef : k ∉ X.deficientSchools := hno k hmem
    rw [Allocation.mem_deficientSchools] at hnotdef
    rcases (hinv.isBalanced hbal).discrepancy_mem k with h | h | h <;> omega
  have hsum_pos : (1 : ℤ) ≤ ∑ k ∈ R, X.discrepancy k := by
    have hsplit : ∑ k ∈ R, X.discrepancy k =
        X.discrepancy s + ∑ k ∈ R.erase s, X.discrepancy k :=
      (Finset.add_sum_erase R X.discrepancy hsR).symm
    have hrest : 0 ≤ ∑ k ∈ R.erase s, X.discrepancy k :=
      Finset.sum_nonneg fun k hk ↦ hnonneg k (Finset.mem_of_mem_erase hk)
    have hds : X.discrepancy s = 1 := Allocation.mem_excessSchools.mp hs
    omega
  -- Express `Δ_{X, k} = |X⁻¹_1(k)| - |A'⁻¹_1(k)|` using `|A'⁻¹_1(k)| = |A⁻¹_2(k)| = |X⁻¹_2(k)|`.
  have hdiff : ∀ k : M, X.discrepancy k =
      ((X.groupSchoolStudents 0 k).card : ℤ) - ((A'.groupSchoolStudents 0 k).card : ℤ) := by
    intro k
    rw [Allocation.discrepancy_eq_sub, hinv.group2_card_eq k,
      ← ((Allocation.isPerfectlySwapped_iff).mp hswap k).1]
  have hstrict :
      ∑ k ∈ R, (A'.groupSchoolStudents 0 k).card < ∑ k ∈ R, (X.groupSchoolStudents 0 k).card := by
    have hsum_eq : ∑ k ∈ R, X.discrepancy k =
        (∑ k ∈ R, ((X.groupSchoolStudents 0 k).card : ℤ)) -
        (∑ k ∈ R, ((A'.groupSchoolStudents 0 k).card : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hdiff k
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hsum_eq
    omega
  -- No edge of `G_X` leaves `R`, so `{j ∈ N_1 | X(j) ∈ R} ⊆ {j ∈ N_1 | A'(j) ∈ R}`.
  have hsub : (I.groupStudents 0).filter (fun j ↦ X j ∈ R) ⊆
      (I.groupStudents 0).filter (fun j ↦ A' j ∈ R) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj0, hjR⟩
    refine Finset.mem_filter.mpr ⟨hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hreach_x : Allocation.Reachable X A' s (X j) := (Finset.mem_filter.mp hjR).2
    have hadj : Allocation.adjRel X A' (X j) (A' j) :=
      (Allocation.adjRel_iff).mpr ⟨j, (I.mem_groupStudents).mp hj0, rfl, rfl⟩
    exact hreach_x.step hadj
  have hcount_X :
      ∑ k ∈ R, (X.groupSchoolStudents 0 k).card =
        ((I.groupStudents 0).filter (fun j ↦ X j ∈ R)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun j ↦ X j) (s := (I.groupStudents 0).filter fun j ↦ X j ∈ R) (t := R)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card ?_
    ext j
    simp only [Allocation.mem_groupSchoolStudents, Finset.mem_filter,
      SchoolRedistrictingInstance.mem_groupStudents]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1 ▸ hk⟩, h1⟩, fun ⟨⟨h2, _⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hcount_A' :
      ∑ k ∈ R, (A'.groupSchoolStudents 0 k).card =
        ((I.groupStudents 0).filter (fun j ↦ A' j ∈ R)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun j ↦ A' j) (s := (I.groupStudents 0).filter fun j ↦ A' j ∈ R) (t := R)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card ?_
    ext j
    simp only [Allocation.mem_groupSchoolStudents, Finset.mem_filter,
      SchoolRedistrictingInstance.mem_groupStudents]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1 ▸ hk⟩, h1⟩, fun ⟨⟨h2, _⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hle : ∑ k ∈ R, (X.groupSchoolStudents 0 k).card ≤
      ∑ k ∈ R, (A'.groupSchoolStudents 0 k).card := by
    rw [hcount_X, hcount_A']
    exact Finset.card_le_card hsub
  omega

/-- One iteration of Step 2 of Algorithm 1 preserves `AdjustInvariant A`, keeps `|Δ| ≤ 1`,
and strictly decreases the potential `Φ_X` by `2` (`main.tex:470-473`). -/
theorem updateAlongPath_spec [DecidableEq N] {A A' X : Allocation I}
    (hinv : AdjustInvariant A X)
    {s t : M} (hs : s ∈ X.excessSchools) (ht : t ∈ X.deficientSchools)
    (P : SimpleStudentPath X A' s t) :
    AdjustInvariant A (updateAlongPath P) ∧
      (updateAlongPath P).potential + 2 = X.potential := by
  have hds : X.discrepancy s = 1 := Allocation.mem_excessSchools.mp hs
  have hdt : X.discrepancy t = -1 := Allocation.mem_deficientSchools.mp ht
  have hst : s ≠ t := fun h ↦ by subst h; omega
  have hg2 : ∀ j : N, I.group j = 1 → updateAlongPath P j = A j := by
    intro j hg
    rw [updateAlongPath_apply]
    have hnot : j ∉ P.students := fun hj ↦ by
      have := (P.mem_students_spec hj).1
      omega
    simp [hnot, hinv.group2_eq j hg]
  have hg2_card : ∀ k : M, ((updateAlongPath P).groupSchoolStudents 1 k).card =
      (X.groupSchoolStudents 1 k).card := by
    intro k
    congr 1
    ext j
    simp only [Allocation.mem_groupSchoolStudents]
    constructor
    · rintro ⟨h1, hg⟩
      exact ⟨(hinv.group2_eq j hg).trans ((hg2 j hg).symm.trans h1), hg⟩
    · rintro ⟨h1, hg⟩
      exact ⟨(hg2 j hg).trans ((hinv.group2_eq j hg).symm.trans h1), hg⟩
  have hdisc : ∀ k : M, (updateAlongPath P).discrepancy k =
      X.discrepancy k + (if k = t then 1 else 0) - (if k = s then 1 else 0) := by
    intro k
    rw [Allocation.discrepancy_eq_sub, Allocation.discrepancy_eq_sub,
      card_groupSchoolStudents_updateAlongPath hst P k, hg2_card k]
    omega
  refine ⟨⟨hg2, fun k ↦ ?_⟩, ?_⟩
  · by_cases hks : k = s
    · subst hks; right; rw [hdisc k]; simp [hst, hds]
    · by_cases hkt : k = t
      · subst hkt; right; rw [hdisc k]; simp [Ne.symm hst, hdt]
      · have hsame : (updateAlongPath P).discrepancy k = X.discrepancy k := by
          rw [hdisc k]; simp [hks, hkt]
        rw [hsame]
        exact hinv.discrepancy_eq_or_zero k
  · -- Compute `Φ_{X'} + 2 = Φ_X` by splitting the sum at `s` and `t`.
    have hpot_diff : ∀ k : M, ((updateAlongPath P).discrepancy k).natAbs +
        (if k = s then 1 else 0) + (if k = t then 1 else 0) = (X.discrepancy k).natAbs := by
      intro k
      by_cases hks : k = s
      · subst hks; rw [hdisc k]; simp [hst, hds]
      · by_cases hkt : k = t
        · subst hkt; rw [hdisc k]; simp [Ne.symm hst, hdt]
        · have hsame : (updateAlongPath P).discrepancy k = X.discrepancy k := by
            rw [hdisc k]; simp [hks, hkt]
          simp [hsame, hks, hkt]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset M)) rfl fun k _ ↦ hpot_diff k
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    rw [Allocation.potential_eq_sum, Allocation.potential_eq_sum]
    omega

/-- **Lemma 7 (`lem:h`, envy-freeness step, `main.tex:487-513`)**: any allocation `X` with
per-school capacity deviation at most `1` and equal group counts `|X⁻¹_1(k)| = |X⁻¹_2(k)|`
at every school `k ∈ M` is 1-relaxed envy-free. -/
theorem isOneRelaxedEnvyFree_of_equal_group_counts [AddCommMonoid R] [LinearOrder R]
    {X : Allocation I} (hcap : ∀ k : M, X.capacityDevAt k ≤ 1)
    (heq_school : ∀ k : M, (X.groupSchoolStudents 0 k).card = (X.groupSchoolStudents 1 k).card) :
    X.IsOneRelaxedEnvyFree := by
  rw [Allocation.isOneRelaxedEnvyFree_iff]
  refine ⟨(X.maxCapacityDev_le_iff 1).mpr hcap, fun i₁ i₂ henv ↦ ?_⟩
  have hne : i₁ ≠ i₂ := fun h ↦ X.not_envies_self i₁ (h ▸ henv)
  rcases (Allocation.envies_iff).mp henv with ⟨X', _, hutil, hle⟩
  have hgroup_eq : (I.groupStudents 0).card = (I.groupStudents 1).card := by
    rw [← X.sum_card_groupSchoolStudents 0, ← X.sum_card_groupSchoolStudents 1]
    exact Finset.sum_congr rfl fun k _ ↦ heq_school k
  have hgrp_pair : (I.groupStudents i₁).card = (I.groupStudents i₂).card := by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  have hsum : ∑ k : M, (X'.groupSchoolStudents i₁ k).card =
      ∑ k : M, (X.groupSchoolStudents i₂ k).card := by
    rw [X'.sum_card_groupSchoolStudents, X.sum_card_groupSchoolStudents, hgrp_pair]
  have hpt : ∀ k : M, (X'.groupSchoolStudents i₁ k).card = (X.groupSchoolStudents i₂ k).card :=
    Allocation.eq_of_le_of_sum_eq hle hsum
  have hsame_i : ∀ k : M,
      (X.groupSchoolStudents i₂ k).card = (X.groupSchoolStudents i₁ k).card := by
    intro k
    have hcases : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 1 ∧ i₂ = 0) := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (heq_school k).symm
    · exact heq_school k
  have hu : X'.utility i₁ = X.utility i₁ := by
    rw [X'.utility_eq_sum_card_nsmul, X.utility_eq_sum_card_nsmul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hpt k, hsame_i k]
  exact (ne_of_gt hutil) hu

/-- **Algorithm 1 (`alg:adjustment`), Lemma 6 (`lem:g`), Lemma 7 (`lem:h`), and Lemma 4 (`lem:e`)**
(`main.tex:375-513`): starting from `X = A`, executing `Φ_A / 2 ≤ |M| / 2` path-update
iterations produces an allocation `X` satisfying `||X⁻¹(k)| - c_k| ≤ 1` and
`|X⁻¹_1(k)| = |X⁻¹_2(k)|` for all `k ∈ M`, which is 1-relaxed envy-free. -/
theorem adjustment_terminates_and_spec [AddCommMonoid R] [LinearOrder R]
    {A A' : Allocation I} (hA : A.IsAmountPreserving) (hbal : A.IsBalanced)
    (hswap : A.IsPerfectlySwapped A') :
    ∃ (X : Allocation I) (steps : ℕ),
      steps = A.potential / 2 ∧
      steps ≤ Fintype.card M / 2 ∧
      (∀ k : M, X.capacityDevAt k ≤ 1) ∧
      (∀ k : M, (X.groupSchoolStudents 0 k).card = (X.groupSchoolStudents 1 k).card) ∧
      X.IsOneRelaxedEnvyFree := by
  classical
  have hgroup_eq : (I.groupStudents 0).card = (I.groupStudents 1).card := hswap.card_groups_eq
  -- Induct on the potential `p = X.potential` to execute Algorithm 1 until `S_X = ∅`.
  have hloop : ∀ (p : ℕ) (X : Allocation I), X.potential = p → AdjustInvariant A X →
      ∃ (X_out : Allocation I) (steps : ℕ),
        2 * steps = p ∧ AdjustInvariant A X_out ∧ X_out.excessSchools = ∅ := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro X hp hinv
      by_cases hS : X.excessSchools = ∅
      · have hzero : ∀ k : M, X.discrepancy k = 0 :=
          Allocation.discrepancy_eq_zero_of_excessSchools_eq_empty hgroup_eq
            (hinv.isBalanced hbal) hS
        have hp0 : p = 0 := by
          rw [← hp, Allocation.potential_eq_sum]
          exact Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
        exact ⟨X, 0, by omega, hinv, hS⟩
      · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        obtain ⟨t, hreach, ht⟩ := exists_deficient_reachable hbal hswap hinv hs
        obtain ⟨P⟩ := exists_simpleStudentPath hreach
        obtain ⟨hinv', hdec⟩ := updateAlongPath_spec hinv hs ht P
        obtain ⟨X_out, steps', hsteps', hinv_out, hS_out⟩ :=
          ih (updateAlongPath P).potential (by omega) (updateAlongPath P) rfl hinv'
        exact ⟨X_out, steps' + 1, by omega, hinv_out, hS_out⟩
  obtain ⟨X, steps, h2steps, hinvX, hSX⟩ :=
    hloop A.potential A rfl (adjustInvariant_refl A)
  have hzero : ∀ k : M, X.discrepancy k = 0 :=
    Allocation.discrepancy_eq_zero_of_excessSchools_eq_empty hgroup_eq
      (hinvX.isBalanced hbal) hSX
  have heq_school : ∀ k : M,
      (X.groupSchoolStudents 0 k).card = (X.groupSchoolStudents 1 k).card := by
    intro k
    have hk := hzero k
    rw [Allocation.discrepancy_eq_sub] at hk
    omega
  have hcap : ∀ k : M, X.capacityDevAt k ≤ 1 := hinvX.capacityDevAt_le_one hA hbal
  have hpot_le : A.potential ≤ Fintype.card M := Allocation.potential_le_card hbal
  exact ⟨X, steps, by omega, by omega, hcap, heq_school,
    isOneRelaxedEnvyFree_of_equal_group_counts hcap heq_school⟩

/-- **Lemma 4 (`lem:e`, `main.tex:375-377`)**: given an amount-preserving allocation `A` and a
perfectly-swapped allocation `A'` such that
`||A⁻¹_1(k)| - |A⁻¹_2(k)|| = ||A'⁻¹_1(k)| - |A'⁻¹_2(k)|| ≤ 1` for all `k ∈ M`, there exists an
allocation `X` such that `||X⁻¹(k)| - c_k| ≤ 1` and `|X⁻¹_1(k)| = |X⁻¹_2(k)|` for all `k ∈ M`,
which is 1-relaxed envy-free. -/
theorem exists_adjusted_allocation [AddCommMonoid R] [LinearOrder R]
    {A A' : Allocation I} (hA : A.IsAmountPreserving) (hbal : A.IsBalanced)
    (hswap : A.IsPerfectlySwapped A') :
    ∃ X : Allocation I,
      (∀ k : M, X.capacityDevAt k ≤ 1) ∧
      (∀ k : M, (X.groupSchoolStudents 0 k).card = (X.groupSchoolStudents 1 k).card) ∧
      X.IsOneRelaxedEnvyFree := by
  obtain ⟨X, _, _, _, hcap, heq, hef⟩ := adjustment_terminates_and_spec hA hbal hswap
  exact ⟨X, hcap, heq, hef⟩

/-- **Theorem 1 (`thm:a`, existence part, `main.tex:141-144`)**: for any finite instance of the
school redistricting problem with two groups (over any linearly ordered additive monoid `R` of
school values), a 1-relaxed envy-free allocation always exists. -/
theorem exists_oneRelaxedEnvyFree [AddCommMonoid R] [LinearOrder R]
    (I : SchoolRedistrictingInstance N M (Fin 2) R) :
    ∃ X : Allocation I, X.IsOneRelaxedEnvyFree := by
  by_cases hne : (I.groupStudents 0).card ≠ (I.groupStudents 1).card
  · obtain ⟨A, _, hef⟩ := exists_oneRelaxedEnvyFree_of_ne_card I hne
    exact ⟨A, hef⟩
  · push Not at hne
    by_cases hB : ∃ B' : Allocation I, I.initialAllocation.IsPerfectlySwapped B'
    · rcases hB with ⟨B', hB'⟩
      obtain ⟨A, hA, hbal, _⟩ := exists_balanced_amountPreserving_of_perfectlySwapped hB'
      by_cases hAswap : ∃ A' : Allocation I, A.IsPerfectlySwapped A'
      · rcases hAswap with ⟨A', hA'⟩
        obtain ⟨X, _, _, hef⟩ := exists_adjusted_allocation hA hbal hA'
        exact ⟨X, hef⟩
      · exact ⟨A, isOneRelaxedEnvyFree_of_no_perfectlySwapped hne hA hAswap⟩
    · exact ⟨I.initialAllocation,
        isOneRelaxedEnvyFree_of_no_perfectlySwapped hne Allocation.isAmountPreserving_initial hB⟩

end AlgorithmLoop

end Papers.arxiv_2603_19701
