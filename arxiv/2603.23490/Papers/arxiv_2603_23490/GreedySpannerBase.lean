module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.MetricDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Spanner, Kruskal MST, Cycle Property, and Scale-Slice Packing

This module builds the foundational greedy-spanner and Kruskal-MST machinery used in our
unconditional proof of the doubling-metric greedy spanner lightness bound ([BLW19]) and in
Lemma 2.10 (`lem:inv-implies-light`):

* `sortedEdgeList`: nondecreasing enumeration of all edges of `(⊤ : SimpleGraph V)` by `distWeight`.
* `kruskalPrefix`, `kruskalMST`, `greedyPrefix`, `greedySpanner`: simultaneous Kruskal and greedy
  `(1 + ε)`-spanner constructions along any sorted edge list `es`.
* `kruskalMST_isMST`: `kruskalMST es` is a minimum spanning tree of `(⊤, distWeight)`.
* `greedySpanner_isMetricSpanner` and `greedy_cycle_property`: every non-MST edge `e = (u, v)`
  added at step `k` satisfies `δ_{T ⊔ H_{< k}}(u, v) > (1 + ε) · dist u v`.
* `card_scale_slice_in_ball_le`: at most `(64 * R / (ε * L)) ^ (2 * d)` edges of `greedySpanner`
  in `[L, (1 + ε / 16) * L)` can have both endpoints inside a ball `B(x, R)`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

section Helpers

private theorem simpleGraph_edge_comm {V : Type*} (u v : V) :
    SimpleGraph.edge u v = SimpleGraph.edge v u := by
  ext a b
  simp [SimpleGraph.edge_adj, or_comm, eq_comm]

private theorem nodup_getElem_inj {α : Type*} {es : List α} (hnd : es.Nodup)
    {i j : ℕ} (hi : i < es.length) (hj : j < es.length) (heq : es[i] = es[j]) : i = j := by
  have h := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
  exact congrArg Fin.val h

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {es : List α} (hnd : es.Nodup)
    {i : ℕ} (hi : i < es.length) : es.idxOf es[i] = i := by
  have hlt : es.idxOf es[i] < es.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact nodup_getElem_inj hnd hlt hi (List.getElem_idxOf hlt)

end Helpers

section GreedyAndKruskal

variable {V : Type*}

/-! ### Sorted Edge List of `(⊤ : SimpleGraph V)` -/

/-- Predicate asserting that `es` is a nodup, nondecreasing enumeration of all undirected edges of
the complete graph `(⊤ : SimpleGraph V)`. -/
@[expose] def IsSortedEdgeList [MetricSpace V] (es : List (Sym2 V)) : Prop :=
  es.Nodup ∧
  es.Pairwise (fun e₁ e₂ ↦ distWeight e₁ ≤ distWeight e₂) ∧
  ∀ e : Sym2 V, e ∈ es ↔ e ∈ (⊤ : SimpleGraph V).edgeSet

/-- Canonical nondecreasing enumeration of all edges of `(⊤ : SimpleGraph V)`. -/
noncomputable def sortedEdgeList (V : Type*) [Fintype V] [MetricSpace V] : List (Sym2 V) := by
  classical
  exact ((⊤ : SimpleGraph V).edgeFinset.toList).mergeSort
    (fun e₁ e₂ ↦ decide (distWeight e₁ ≤ distWeight e₂))

theorem sortedEdgeList_isSorted [Fintype V] [MetricSpace V] :
    IsSortedEdgeList (sortedEdgeList V) := by
  classical
  let raw := (⊤ : SimpleGraph V).edgeFinset.toList
  have hperm : (sortedEdgeList V).Perm raw := List.mergeSort_perm raw _
  refine ⟨hperm.nodup_iff.mpr (Finset.nodup_toList _), ?_, fun e ↦ ?_⟩
  · have hp := List.pairwise_mergeSort (l := raw)
      (le := fun e₁ e₂ : Sym2 V ↦ decide (distWeight e₁ ≤ distWeight e₂))
      (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (distWeight a) (distWeight b) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
    exact hp.imp fun h ↦ of_decide_eq_true h
  · rw [hperm.mem_iff, Finset.mem_toList, SimpleGraph.mem_edgeFinset]

/-! ### Single-Step Kruskal and Greedy Operators -/

/-- One step of Kruskal's algorithm: keep `G` if `u` and `v` are already reachable, else add
`SimpleGraph.edge u v`. -/
noncomputable def stepKruskal (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V := by
  classical
  exact Sym2.lift
    ⟨fun u v ↦ if G.Reachable u v then G else G ⊔ SimpleGraph.edge u v,
     fun u v ↦ by
      have hreach : G.Reachable u v ↔ G.Reachable v u := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      simp only [hreach, simpleGraph_edge_comm u v]⟩ e

/-- One step of the greedy `(1 + ε)`-spanner algorithm: add `SimpleGraph.edge u v` iff
`geoDist G u v > (1 + ε) · dist u v`. -/
noncomputable def stepGreedy [MetricSpace V] (ε : ℝ) (G : SimpleGraph V) (e : Sym2 V) :
    SimpleGraph V := by
  classical
  exact Sym2.lift
    ⟨fun u v ↦
        if ENNReal.ofReal ((1 + ε) * dist u v) < geoDist G u v then G ⊔ SimpleGraph.edge u v
        else G,
     fun u v ↦ by
      dsimp only
      rw [dist_comm u v, geoDist_comm G u v, simpleGraph_edge_comm u v]⟩ e

theorem stepKruskal_mk (G : SimpleGraph V) (u v : V) [Decidable (G.Reachable u v)] :
    stepKruskal G s(u, v) = if G.Reachable u v then G else G ⊔ SimpleGraph.edge u v := by
  by_cases h : G.Reachable u v <;> simp [stepKruskal, h]

theorem stepGreedy_mk [MetricSpace V] (ε : ℝ) (G : SimpleGraph V) (u v : V)
    [Decidable (ENNReal.ofReal ((1 + ε) * dist u v) < geoDist G u v)] :
    stepGreedy ε G s(u, v) =
      if ENNReal.ofReal ((1 + ε) * dist u v) < geoDist G u v then G ⊔ SimpleGraph.edge u v
      else G := by
  by_cases h : ENNReal.ofReal ((1 + ε) * dist u v) < geoDist G u v <;> simp [stepGreedy, h]

theorem le_stepKruskal (G : SimpleGraph V) (e : Sym2 V) : G ≤ stepKruskal G e := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [stepKruskal_mk]; split_ifs
    · exact le_rfl
    · exact le_sup_left

theorem le_stepGreedy [MetricSpace V] (ε : ℝ) (G : SimpleGraph V) (e : Sym2 V) :
    G ≤ stepGreedy ε G e := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [stepGreedy_mk]; split_ifs
    · exact le_sup_left
    · exact le_rfl

theorem stepKruskal_edgeSet_subset (G : SimpleGraph V) (e : Sym2 V) :
    (stepKruskal G e).edgeSet ⊆ insert e G.edgeSet := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [stepKruskal_mk]; split_ifs
    · exact Set.subset_insert _ _
    · intro f hf
      rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hf
      rcases hf with hfG | hfe
      · exact Set.mem_insert_of_mem _ hfG
      · rw [SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff] at hfe
        exact Set.mem_insert_iff.mpr (Or.inl hfe.1)

theorem stepGreedy_edgeSet_subset [MetricSpace V] (ε : ℝ) (G : SimpleGraph V) (e : Sym2 V) :
    (stepGreedy ε G e).edgeSet ⊆ insert e G.edgeSet := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [stepGreedy_mk]; split_ifs
    · intro f hf
      rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hf
      rcases hf with hfG | hfe
      · exact Set.mem_insert_of_mem _ hfG
      · rw [SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff] at hfe
        exact Set.mem_insert_iff.mpr (Or.inl hfe.1)
    · exact Set.subset_insert _ _

/-- Prefix `k` of Kruskal's algorithm along `es`. -/
noncomputable def kruskalPrefix (es : List (Sym2 V)) (k : ℕ) : SimpleGraph V :=
  (es.take k).foldl stepKruskal ⊥

/-- Final Kruskal spanning forest / tree along `es`. -/
noncomputable def kruskalMST (es : List (Sym2 V)) : SimpleGraph V :=
  kruskalPrefix es es.length

/-- Prefix `k` of the greedy `(1 + ε)`-spanner along `es`. -/
noncomputable def greedyPrefix [MetricSpace V] (ε : ℝ) (es : List (Sym2 V)) (k : ℕ) :
    SimpleGraph V :=
  (es.take k).foldl (stepGreedy ε) ⊥

/-- Final greedy `(1 + ε)`-spanner along `es`. -/
noncomputable def greedySpanner [MetricSpace V] (ε : ℝ) (es : List (Sym2 V)) : SimpleGraph V :=
  greedyPrefix ε es es.length

@[simp]
theorem kruskalPrefix_zero (es : List (Sym2 V)) : kruskalPrefix es 0 = ⊥ := by
  rfl

@[simp]
theorem greedyPrefix_zero [MetricSpace V] (ε : ℝ) (es : List (Sym2 V)) :
    greedyPrefix ε es 0 = ⊥ := by
  rfl

theorem kruskalPrefix_succ {es : List (Sym2 V)} {k : ℕ} (hk : k < es.length) :
    kruskalPrefix es (k + 1) = stepKruskal (kruskalPrefix es k) es[k] := by
  unfold kruskalPrefix
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem greedyPrefix_succ [MetricSpace V] (ε : ℝ) {es : List (Sym2 V)} {k : ℕ}
    (hk : k < es.length) :
    greedyPrefix ε es (k + 1) = stepGreedy ε (greedyPrefix ε es k) es[k] := by
  unfold greedyPrefix
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem kruskalPrefix_mono {es : List (Sym2 V)} {j k : ℕ} (hjk : j ≤ k) :
    kruskalPrefix es j ≤ kruskalPrefix es k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hlt : m < es.length
    · rw [kruskalPrefix_succ hlt]
      exact ih.trans (le_stepKruskal _ _)
    · have heq : es.take (m + 1) = es.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [kruskalPrefix, heq] using ih

theorem greedyPrefix_mono [MetricSpace V] (ε : ℝ) {es : List (Sym2 V)} {j k : ℕ} (hjk : j ≤ k) :
    greedyPrefix ε es j ≤ greedyPrefix ε es k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hlt : m < es.length
    · rw [greedyPrefix_succ ε hlt]
      exact ih.trans (le_stepGreedy ε _ _)
    · have heq : es.take (m + 1) = es.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [greedyPrefix, heq] using ih

theorem greedyPrefix_le_greedySpanner [MetricSpace V] (ε : ℝ) {es : List (Sym2 V)} {k : ℕ}
    (hk : k ≤ es.length) : greedyPrefix ε es k ≤ greedySpanner ε es :=
  greedyPrefix_mono ε hk

theorem kruskalPrefix_edgeSet_subset (es : List (Sym2 V)) (k : ℕ) :
    ∀ e ∈ (kruskalPrefix es k).edgeSet, e ∈ es.take k := by
  induction k with
  | zero => intro e he; simp at he
  | succ k ih =>
    by_cases hk : k < es.length
    · intro e he
      rw [kruskalPrefix_succ hk] at he
      have hsub := stepKruskal_edgeSet_subset (kruskalPrefix es k) es[k] he
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
      rcases Set.mem_insert_iff.mp hsub with rfl | he'
      · exact Or.inr rfl
      · exact Or.inl (ih e he')
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [kruskalPrefix, heq] using ih

theorem greedyPrefix_edgeSet_subset [MetricSpace V] (ε : ℝ) (es : List (Sym2 V)) (k : ℕ) :
    ∀ e ∈ (greedyPrefix ε es k).edgeSet, e ∈ es.take k := by
  induction k with
  | zero => intro e he; simp at he
  | succ k ih =>
    by_cases hk : k < es.length
    · intro e he
      rw [greedyPrefix_succ ε hk] at he
      have hsub := stepGreedy_edgeSet_subset ε (greedyPrefix ε es k) es[k] he
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
      rcases Set.mem_insert_iff.mp hsub with rfl | he'
      · exact Or.inr rfl
      · exact Or.inl (ih e he')
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [greedyPrefix, heq] using ih

/-- If `es` is nodup and `e = es[i]` belongs to `kruskalMST es`, then `e` is already present in
`kruskalPrefix es k` for every `k > i`. -/
theorem mem_kruskalPrefix_of_idx_lt {es : List (Sym2 V)} (hnd : es.Nodup)
    {i k : ℕ} (hi : i < es.length) (hik : i < k)
    (hmem : es[i] ∈ (kruskalMST es).edgeSet) :
    es[i] ∈ (kruskalPrefix es k).edgeSet := by
  by_contra hnot
  have hnever : ∀ m, k ≤ m → m ≤ es.length → es[i] ∉ (kruskalPrefix es m).edgeSet := by
    intro m
    induction m with
    | zero => omega
    | succ m ihm =>
      intro hkm hm_le hm_in
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact hnot hm_in
      · rw [kruskalPrefix_succ (by omega)] at hm_in
        rcases Set.mem_insert_iff.mp (stepKruskal_edgeSet_subset _ _ hm_in) with hEq | hp
        · have := nodup_getElem_inj hnd hi (by omega) hEq
          omega
        · exact ihm (by omega) (by omega) hp
  by_cases hk_le : k ≤ es.length
  · exact hnever es.length hk_le le_rfl hmem
  · have htake : es.take k = es.take es.length := by
      rw [List.take_of_length_le (by omega), List.take_length]
    exact hnot (by simpa [kruskalPrefix, kruskalMST, htake] using hmem)

/-- If `es` is nodup and `e = es[i]` belongs to `greedySpanner ε es`, then `e` is already present
in `greedyPrefix ε es k` for every `k > i`. -/
theorem mem_greedyPrefix_of_idx_lt [MetricSpace V] {ε : ℝ} {es : List (Sym2 V)} (hnd : es.Nodup)
    {i k : ℕ} (hi : i < es.length) (hik : i < k)
    (hmem : es[i] ∈ (greedySpanner ε es).edgeSet) :
    es[i] ∈ (greedyPrefix ε es k).edgeSet := by
  by_contra hnot
  have hnever : ∀ m, k ≤ m → m ≤ es.length → es[i] ∉ (greedyPrefix ε es m).edgeSet := by
    intro m
    induction m with
    | zero => omega
    | succ m ihm =>
      intro hkm hm_le hm_in
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact hnot hm_in
      · rw [greedyPrefix_succ ε (by omega)] at hm_in
        rcases Set.mem_insert_iff.mp (stepGreedy_edgeSet_subset ε _ _ hm_in) with hEq | hp
        · have := nodup_getElem_inj hnd hi (by omega) hEq
          omega
        · exact ihm (by omega) (by omega) hp
  by_cases hk_le : k ≤ es.length
  · exact hnever es.length hk_le le_rfl hmem
  · have htake : es.take k = es.take es.length := by
      rw [List.take_of_length_le (by omega), List.take_length]
    exact hnot (by simpa [greedyPrefix, greedySpanner, htake] using hmem)

/-- Simultaneous prefix invariant: `kruskalPrefix es k ≤ greedyPrefix ε es k` and both graphs
have identical connected components (`Reachable` relations) for every `k`. -/
theorem kruskalPrefix_le_and_reachable_iff [MetricSpace V] (ε : ℝ) (es : List (Sym2 V)) (k : ℕ) :
    kruskalPrefix es k ≤ greedyPrefix ε es k ∧
      ∀ x y : V, (kruskalPrefix es k).Reachable x y ↔ (greedyPrefix ε es k).Reachable x y := by
  classical
  induction k with
  | zero => exact ⟨le_rfl, fun _ _ ↦ Iff.rfl⟩
  | succ k ih =>
    by_cases hk : k < es.length
    · obtain ⟨hle, hreach⟩ := ih
      rw [kruskalPrefix_succ hk, greedyPrefix_succ ε hk]
      generalize es[k] = e
      induction e using Sym2.ind with
      | _ u v =>
        rw [stepKruskal_mk, stepGreedy_mk]
        by_cases hr : (kruskalPrefix es k).Reachable u v
        · simp only [hr, ↓reduceIte]
          split_ifs with hlt
          · refine ⟨hle.trans le_sup_left, fun x y ↦ ⟨fun h ↦ (h.mono hle).mono le_sup_left, ?_⟩⟩
            rintro ⟨p⟩
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons hadj _ ihr =>
              rcases (SimpleGraph.sup_adj _ _ _ _).mp hadj with hH | he
              · exact ((hreach _ _).mpr hH.reachable).trans ihr
              · rcases (SimpleGraph.edge_adj u v _ _).mp he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                · exact hr.trans ihr
                · exact hr.symm.trans ihr
          · exact ⟨hle, hreach⟩
        · have hnrH : ¬ (greedyPrefix ε es k).Reachable u v := fun h ↦ hr ((hreach u v).mpr h)
          have htop : geoDist (greedyPrefix ε es k) u v = ⊤ :=
            graphDist_eq_top_of_not_reachable _ hnrH
          have hlt : ENNReal.ofReal ((1 + ε) * dist u v) < geoDist (greedyPrefix ε es k) u v := by
            rw [htop]; exact ENNReal.ofReal_lt_top
          simp only [hr, hlt, ↓reduceIte]
          refine ⟨sup_le_sup_right hle _, fun x y ↦ ⟨fun h ↦ h.mono (sup_le_sup_right hle _), ?_⟩⟩
          rintro ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hadj _ ihr =>
            rcases (SimpleGraph.sup_adj _ _ _ _).mp hadj with hH | he
            · exact ((hreach _ _).mpr hH.reachable).mono le_sup_left |>.trans ihr
            · exact (SimpleGraph.Adj.reachable ((SimpleGraph.sup_adj _ _ _ _).mpr
                (Or.inr he))).trans ihr
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [kruskalPrefix, greedyPrefix, heq] using ih

theorem kruskalMST_le_greedySpanner [MetricSpace V] (ε : ℝ) (es : List (Sym2 V)) :
    kruskalMST es ≤ greedySpanner ε es :=
  (kruskalPrefix_le_and_reachable_iff ε es es.length).1

/-- Kruskal maintains acyclicity at every prefix `k`. -/
theorem kruskalPrefix_isAcyclic (es : List (Sym2 V)) (k : ℕ) :
    (kruskalPrefix es k).IsAcyclic := by
  classical
  induction k with
  | zero =>
    intro u p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons h _ => exact h
  | succ k ih =>
    by_cases hk : k < es.length
    · rw [kruskalPrefix_succ hk]
      generalize es[k] = e
      induction e using Sym2.ind with
      | _ u v =>
        rw [stepKruskal_mk]
        split_ifs with hr
        · exact ih
        · intro x p hp
          by_cases huse : s(u, v) ∈ p.edges
          · have hwalk_avoid :
                ∀ {a b : V} (q : (kruskalPrefix es k ⊔ SimpleGraph.edge u v).Walk a b),
                  s(u, v) ∉ q.edges → (kruskalPrefix es k).Reachable a b := by
              intro a b q hq
              induction q with
              | nil => exact SimpleGraph.Reachable.refl _
              | cons hadj rest ihq =>
                rename_i a' b' _
                have hne_e : s(a', b') ≠ s(u, v) := fun heq ↦ hq (by simp [heq])
                have hT_adj : (kruskalPrefix es k).Adj a' b' := by
                  rcases (SimpleGraph.sup_adj _ _ a' b').mp hadj with hT | he
                  · exact hT
                  · rcases (SimpleGraph.edge_adj u v a' b').mp he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                    · exact (hne_e rfl).elim
                    · exact (hne_e Sym2.eq_swap).elim
                exact hT_adj.reachable.trans (ihq fun hm ↦ hq (List.mem_cons_of_mem _ hm))
            have hsplit :
                ∀ {a b : V} (q : (kruskalPrefix es k ⊔ SimpleGraph.edge u v).Walk a b),
                  q.edges.Nodup → s(u, v) ∈ q.edges →
                  ∃ c₁ c₂ : V, s(c₁, c₂) = s(u, v) ∧
                    (kruskalPrefix es k).Reachable a c₁ ∧ (kruskalPrefix es k).Reachable c₂ b := by
              intro a b q hnd hmem
              induction q with
              | nil => simp at hmem
              | cons hadj rest ihq =>
                rename_i a' b' _
                rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
                rcases hmem with heq | hrest
                · refine ⟨a', b', heq.symm, SimpleGraph.Reachable.refl _,
                    hwalk_avoid rest (heq ▸ hnd.1)⟩
                · obtain ⟨c₁, c₂, hcs, hr1, hr2⟩ := ihq hnd.2 hrest
                  have hne_e : s(a', b') ≠ s(u, v) := fun heq ↦ hnd.1 (heq ▸ hrest)
                  have hT_adj : (kruskalPrefix es k).Adj a' b' := by
                    rcases (SimpleGraph.sup_adj _ _ a' b').mp hadj with hT | he
                    · exact hT
                    · rcases (SimpleGraph.edge_adj u v a' b').mp he with
                          ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                      · exact (hne_e rfl).elim
                      · exact (hne_e Sym2.eq_swap).elim
                  exact ⟨c₁, c₂, hcs, hT_adj.reachable.trans hr1, hr2⟩
            obtain ⟨c₁, c₂, hcs, hr1, hr2⟩ := hsplit p hp.edges_nodup huse
            have hr12 : (kruskalPrefix es k).Reachable c₁ c₂ := hr1.symm.trans hr2.symm
            rcases Sym2.eq_iff.mp hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hr hr12
            · exact hr hr12.symm
          · have hT_walk :
                ∀ {a b : V} (q : (kruskalPrefix es k ⊔ SimpleGraph.edge u v).Walk a b),
                  s(u, v) ∉ q.edges →
                  ∃ q' : (kruskalPrefix es k).Walk a b,
                    q'.support = q.support ∧ q'.edges = q.edges := by
              intro a b q hq
              induction q with
              | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
              | cons hadj rest ihq =>
                rename_i a' b' _
                have hne_e : s(a', b') ≠ s(u, v) := fun heq ↦ hq (by simp [heq])
                have hT_adj : (kruskalPrefix es k).Adj a' b' := by
                  rcases (SimpleGraph.sup_adj _ _ a' b').mp hadj with hT | he
                  · exact hT
                  · rcases (SimpleGraph.edge_adj u v a' b').mp he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                    · exact (hne_e rfl).elim
                    · exact (hne_e Sym2.eq_swap).elim
                obtain ⟨q', hsup, hed⟩ := ihq fun hm ↦ hq (List.mem_cons_of_mem _ hm)
                exact ⟨SimpleGraph.Walk.cons hT_adj q', by simp [hsup], by simp [hed]⟩
            obtain ⟨q', hsup, hed⟩ := hT_walk p huse
            have hq'_cyc : q'.IsCycle := by
              refine ⟨⟨⟨by rw [hed]; exact hp.edges_nodup⟩, ?_⟩, ?_⟩
              · intro hnil
                have hlen : q'.edges.length = 0 := by rw [hnil]; simp
                rw [hed] at hlen
                cases p with
                | nil => exact hp.ne_nil rfl
                | cons _ _ => simp at hlen
              · rw [show q'.support.tail = p.support.tail by rw [hsup]]
                exact hp.support_nodup
            exact ih q' hq'_cyc
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa [kruskalPrefix, heq] using ih

/-- Every edge `e = s(u, v)` appearing in `es.take k` has `u` and `v` reachable in
`kruskalPrefix es k`. -/
theorem kruskalPrefix_reachable_of_mem_take {es : List (Sym2 V)} {k : ℕ} {u v : V}
    (hmem : s(u, v) ∈ es.take k) (hne : u ≠ v) :
    (kruskalPrefix es k).Reachable u v := by
  classical
  induction k with
  | zero => simp at hmem
  | succ k ih =>
    by_cases hk : k < es.length
    · rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at hmem
      rw [kruskalPrefix_succ hk]
      rcases hmem with hprev | heq
      · exact (ih hprev).mono (le_stepKruskal _ _)
      · rw [← heq, stepKruskal_mk]
        split_ifs with hr
        · exact hr
        · exact SimpleGraph.Adj.reachable ((SimpleGraph.sup_adj _ _ u v).mpr
            (Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)))
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [heq] at hmem
      simpa [kruskalPrefix, heq] using ih hmem

/-- **Kruskal MST optimality**: for any `[Finite V] [Nonempty V]` and sorted edge list `es` of
`(⊤ : SimpleGraph V)`, `kruskalMST es` is a minimum spanning tree of `(⊤, distWeight)`. -/
theorem kruskalMST_isMST [Finite V] [Nonempty V] [MetricSpace V] {es : List (Sym2 V)}
    (hes : IsSortedEdgeList es) :
    SimpleGraph.IsMST (⊤ : SimpleGraph V) distWeight (kruskalMST es) := by
  have := Fintype.ofFinite V
  classical
  have hconn : (kruskalMST es).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · have hmem : s(u, v) ∈ es.take es.length := by
        rw [List.take_length]
        exact (hes.2.2 s(u, v)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr huv)
      exact kruskalPrefix_reachable_of_mem_take hmem huv
  have htree : (kruskalMST es).IsTree := ⟨hconn, kruskalPrefix_isAcyclic es es.length⟩
  have hex_mst : ∀ k ≤ es.length,
      ∃ T_opt : SimpleGraph V,
        SimpleGraph.IsMST (⊤ : SimpleGraph V) distWeight T_opt ∧ kruskalPrefix es k ≤ T_opt := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨T₀, hT₀⟩ := SimpleGraph.exists_isMST (SimpleGraph.connected_top (V := V)) distWeight
      exact ⟨T₀, hT₀, bot_le⟩
    | succ k ih =>
      intro hk_le
      have hk : k < es.length := Nat.lt_of_succ_le hk_le
      obtain ⟨T_opt, hMST, hle⟩ := ih hk.le
      rw [kruskalPrefix_succ hk]
      have he_mem : es[k] ∈ (⊤ : SimpleGraph V).edgeSet := (hes.2.2 es[k]).mp (List.getElem_mem hk)
      generalize he_eq : es[k] = e at he_mem
      induction e using Sym2.ind with
      | _ u v =>
        rw [stepKruskal_mk]
        split_ifs with hr
        · exact ⟨T_opt, hMST, hle⟩
        · by_cases hin : s(u, v) ∈ T_opt.edgeSet
          · refine ⟨T_opt, hMST, sup_le hle ((SimpleGraph.edge_le_iff _).2
              (Or.inr (T_opt.mem_edgeSet.mp hin)))⟩
          · let S : Finset V := Finset.univ.filter fun z ↦ (kruskalPrefix es k).Reachable u z
            have huS : u ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
            have hvS : v ∉ S := fun hv ↦ hr (Finset.mem_filter.mp hv).2
            have huv : u ≠ v := (⊤ : SimpleGraph V).mem_edgeSet.mp he_mem
            obtain ⟨e', houtT, hne_e, hST', hsum⟩ :=
              hMST.1.swap_edge huS hvS (show (⊤ : SimpleGraph V).Adj u v from huv) hin distWeight
            obtain ⟨he'T, a, haS, b, hbS, rfl⟩ := houtT
            have hnr_ab : ¬ (kruskalPrefix es k).Reachable a b := fun hr' ↦
              hbS (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp haS).2.trans hr'⟩)
            have hab_ne : a ≠ b := fun h ↦ hnr_ab (h ▸ SimpleGraph.Reachable.refl _)
            have he'_not_take : s(a, b) ∉ es.take k := fun hmem ↦
              hnr_ab (kruskalPrefix_reachable_of_mem_take hmem hab_ne)
            have he'_in_es : s(a, b) ∈ es :=
              (hes.2.2 s(a, b)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr hab_ne)
            obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem he'_in_es
            have hkj : k ≤ j := by
              by_contra hlt; push Not at hlt
              exact he'_not_take (by
                rw [← hj_eq]
                exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)
            have hw_le : distWeight s(u, v) ≤ distWeight s(a, b) := by
              rcases eq_or_lt_of_le hkj with rfl | hlt
              · rw [← he_eq, hj_eq]
              · have := List.pairwise_iff_getElem.mp hes.2.1 k j hk hj_lt hlt
                rwa [he_eq, hj_eq] at this
            let T' := (T_opt ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)}
            have hT'_le : SimpleGraph.edgeWeightSum T' distWeight ≤
                SimpleGraph.edgeWeightSum T_opt distWeight := by linarith
            have hMST' : SimpleGraph.IsMST (⊤ : SimpleGraph V) distWeight T' :=
              ⟨hST', fun T'' hT'' ↦ hT'_le.trans (hMST.2 T'' hT'')⟩
            have hle' : kruskalPrefix es k ⊔ SimpleGraph.edge u v ≤ T' := by
              intro x y hxy
              rw [SimpleGraph.deleteEdges_adj]
              rcases (SimpleGraph.sup_adj _ _ x y).mp hxy with hK | he
              · refine ⟨(SimpleGraph.sup_adj _ _ x y).mpr (Or.inl (hle hK)), fun hEq ↦ ?_⟩
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnr_ab hK.reachable
                · exact hnr_ab hK.reachable.symm
              · refine ⟨(SimpleGraph.sup_adj _ _ x y).mpr (Or.inr he), fun hEq ↦ ?_⟩
                rcases (SimpleGraph.edge_adj u v x y).mp he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                · exact hne_e hEq.symm
                · exact hne_e (by rw [← hEq, Sym2.eq_swap])
            exact ⟨T', hMST', hle'⟩
  obtain ⟨T_opt, hMST, hle⟩ := hex_mst es.length le_rfl
  have heq : kruskalMST es = T_opt := by
    have hsub : (kruskalMST es).edgeFinset ⊆ T_opt.edgeFinset := fun e he ↦
      SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))
    have hcard_eq : (kruskalMST es).edgeFinset.card = T_opt.edgeFinset.card := by
      have h1 := htree.card_edgeFinset
      have h2 := hMST.1.2.card_edgeFinset
      omega
    have hfin_eq : (kruskalMST es).edgeFinset = T_opt.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    ext x y
    rw [← (kruskalMST es).mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hfin_eq,
      SimpleGraph.mem_edgeFinset, T_opt.mem_edgeSet]
  rwa [heq]

/-! ### Greedy Spanner Stretch and MST-Greedy Cycle Property -/

/-- After processing step `k`, every pair `(u, v)` with `s(u, v) ∈ es.take k` satisfies
`geoDist (greedyPrefix ε es k) u v ≤ (1 + ε) · dist u v`. -/
theorem greedyPrefix_stretch_of_mem_take [MetricSpace V] {ε : ℝ} (hε : 0 ≤ ε)
    {es : List (Sym2 V)} {k : ℕ} {u v : V} (hmem : s(u, v) ∈ es.take k) (hne : u ≠ v) :
    geoDist (greedyPrefix ε es k) u v ≤ ENNReal.ofReal ((1 + ε) * dist u v) := by
  classical
  induction k with
  | zero => simp at hmem
  | succ k ih =>
    by_cases hk : k < es.length
    · rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at hmem
      rw [greedyPrefix_succ ε hk]
      rcases hmem with hprev | heq
      · exact (graphDist_anti (le_stepGreedy ε _ _) _ u v).trans (ih hprev)
      · rw [← heq, stepGreedy_mk]
        split_ifs with hlt
        · have hadj : (greedyPrefix ε es k ⊔ SimpleGraph.edge u v).Adj u v :=
            (SimpleGraph.sup_adj _ _ u v).mpr
              (Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
          refine (graphDist_adj_le _ hadj).trans ?_
          rw [distWeight_mk]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)])
        · push Not at hlt; exact hlt
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [heq] at hmem
      simpa [greedyPrefix, heq] using ih hmem

/-- `greedySpanner ε es` is a `(1 + ε)`-spanner of the full finite metric space `V`. -/
theorem greedySpanner_isMetricSpanner [Fintype V] [MetricSpace V] {ε : ℝ} (hε : 0 ≤ ε)
    {es : List (Sym2 V)} (hes : IsSortedEdgeList es) :
    IsMetricSpanner (Finset.univ : Finset V) (1 + ε) (greedySpanner ε es) := by
  refine ⟨fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  · have hmem : s(u, v) ∈ es.take es.length := by
      rw [List.take_length]; exact (hes.2.2 s(u, v)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr huv)
    exact greedyPrefix_stretch_of_mem_take hε hmem huv

/-- Every edge `s(u, v)` present in `greedySpanner ε es` was added at its unique index `k` in `es`,
where `ENNReal.ofReal ((1 + ε) * dist u v) < geoDist (greedyPrefix ε es k) u v`. -/
theorem greedySpanner_edge_witness [MetricSpace V] {ε : ℝ} {es : List (Sym2 V)}
    (hes : IsSortedEdgeList es) {u v : V} (hadj : (greedySpanner ε es).Adj u v) :
    ∃ (k : ℕ) (hk : k < es.length), es[k] = s(u, v) ∧
      ENNReal.ofReal ((1 + ε) * dist u v) < geoDist (greedyPrefix ε es k) u v := by
  classical
  have hmem : s(u, v) ∈ es := (hes.2.2 s(u, v)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr hadj.ne)
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
  refine ⟨k, hk, hkeq, ?_⟩
  have hnot_before : s(u, v) ∉ (greedyPrefix ε es k).edgeSet := fun hm ↦ by
    have htake := greedyPrefix_edgeSet_subset ε es k s(u, v) hm
    obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem htake
    have hj_lt : j < k := by simp at hj_len; omega
    have hget : es[j]'(lt_trans hj_lt hk) = es[k] := by
      rw [hkeq]; simpa using hj_eq
    have := nodup_getElem_inj hes.1 (lt_trans hj_lt hk) hk hget
    omega
  have hin_after : s(u, v) ∈ (greedyPrefix ε es (k + 1)).edgeSet := by
    rw [← hkeq]
    exact mem_greedyPrefix_of_idx_lt hes.1 hk (Nat.lt_succ_self k)
      (hkeq ▸ (greedySpanner ε es).mem_edgeSet.mpr hadj)
  rw [greedyPrefix_succ ε hk, hkeq, stepGreedy_mk] at hin_after
  by_contra hle
  simp only [hle, ↓reduceIte] at hin_after
  exact hnot_before hin_after

/-- **MST-Greedy Cycle Property**: for any non-MST edge `e = s(u, v)` of `greedySpanner ε es`
appearing at index `k`, `geoDist (kruskalMST es ⊔ greedyPrefix ε es k) u v > (1 + ε) · dist u v`. -/
theorem greedy_cycle_property [Finite V] [MetricSpace V] {ε : ℝ} {es : List (Sym2 V)}
    (hes : IsSortedEdgeList es) {k : ℕ} (hk : k < es.length) {u v : V} (hkeq : es[k] = s(u, v))
    (hinH : (greedySpanner ε es).Adj u v) (hnotT : ¬ (kruskalMST es).Adj u v) :
    ENNReal.ofReal ((1 + ε) * dist u v) <
      geoDist (kruskalMST es ⊔ greedyPrefix ε es k) u v := by
  classical
  have hwit : ENNReal.ofReal ((1 + ε) * dist u v) < geoDist (greedyPrefix ε es k) u v := by
    obtain ⟨k', hk', hk'eq, hlt⟩ := greedySpanner_edge_witness hes hinH
    have heq : k' = k := nodup_getElem_inj hes.1 hk' hk (hk'eq.trans hkeq.symm)
    subst heq; exact hlt
  -- Either `u` and `v` are disconnected in `T ⊔ H_k`, or `exists_isPath_walkLength_eq_vertexDist`
  -- gives a shortest simple path `q` whose edges all lie in `H_k`!
  by_cases hreach : (kruskalMST es ⊔ greedyPrefix ε es k).Reachable u v
  · rw [geoDist_eq_graphDist,
      graphDist_eq_ofReal_vertexDist (fun _ _ _ ↦ distWeight_nonneg _) hreach]
    obtain ⟨q, hq_path, hq_len⟩ :=
      SimpleGraph.exists_isPath_walkLength_eq_vertexDist (w := distWeight)
        (fun _ _ _ ↦ distWeight_nonneg _) hreach
    have hq_in_Hk : ∀ e ∈ q.edges, e ∈ (greedyPrefix ε es k).edgeSet := by
      by_contra hnot
      push Not at hnot
      have he_in_es : ∀ e ∈ q.edges, e ∈ es := fun e he ↦
        (hes.2.2 e).mpr (SimpleGraph.edgeSet_mono le_top (q.edges_subset_edgeSet he))
      let qEdges := q.edges.toFinset
      have hq_ne : qEdges.Nonempty := by
        obtain ⟨e, he, _⟩ := hnot
        exact ⟨e, List.mem_toFinset.mpr he⟩
      obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image qEdges (fun e ↦ es.idxOf e) hq_ne
      have hf_edges : f ∈ q.edges := List.mem_toFinset.mp hf_mem
      let j := es.idxOf f
      have hj_lt : j < es.length := List.idxOf_lt_length_iff.mpr (he_in_es f hf_edges)
      have hfj : es[j] = f := List.getElem_idxOf hj_lt
      have hkj : k < j := by
        obtain ⟨e₀, he₀_q, he₀_not⟩ := hnot
        have he₀_le : es.idxOf e₀ ≤ j := hf_max e₀ (List.mem_toFinset.mpr he₀_q)
        have he₀_lt_len : es.idxOf e₀ < es.length :=
          List.idxOf_lt_length_iff.mpr (he_in_es e₀ he₀_q)
        have he₀_get : es[es.idxOf e₀] = e₀ := List.getElem_idxOf he₀_lt_len
        have he₀_ge_k : k ≤ es.idxOf e₀ := by
          by_contra hlt; push Not at hlt
          have he₀_sup := q.edges_subset_edgeSet he₀_q
          rw [SimpleGraph.edgeSet_sup, Set.mem_union] at he₀_sup
          rcases he₀_sup with hT | hHk
          · have hT_k : e₀ ∈ (kruskalPrefix es k).edgeSet := by
              rw [← he₀_get]
              exact mem_kruskalPrefix_of_idx_lt hes.1 he₀_lt_len hlt (by rwa [he₀_get])
            exact he₀_not (SimpleGraph.edgeSet_mono (kruskalPrefix_le_and_reachable_iff ε es k).1
              hT_k)
          · exact he₀_not hHk
        have he₀_ne_k : es.idxOf e₀ ≠ k := by
          intro heq
          have he₀_eq : e₀ = s(u, v) := by rw [← he₀_get, ← hkeq]; simp [heq]
          have he₀_sup := q.edges_subset_edgeSet he₀_q
          rw [he₀_eq, SimpleGraph.edgeSet_sup, Set.mem_union] at he₀_sup
          rcases he₀_sup with hT | hHk
          · exact hnotT ((kruskalMST es).mem_edgeSet.mp hT)
          · exact he₀_not (he₀_eq ▸ hHk)
        omega
      have hf_in_T : f ∈ (kruskalMST es).edgeSet := by
        have hf_sup := q.edges_subset_edgeSet hf_edges
        rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hf_sup
        rcases hf_sup with hT | hHk
        · exact hT
        · have htake := greedyPrefix_edgeSet_subset ε es k f hHk
          obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem htake
          have hi_lt : i < k := by simp at hi_len; omega
          have := nodup_getElem_inj hes.1 (lt_trans hi_lt hk) hj_lt (by rw [hfj]; simpa using hi_eq)
          omega
      have hsplit : ∀ {x y : V} (w : (kruskalMST es ⊔ greedyPrefix ε es k).Walk x y),
          w.edges.Nodup → f ∈ w.edges →
          (∀ e ∈ w.edges, e ≠ f → e ∈ (greedyPrefix ε es j).edgeSet) →
          ∃ a b : V, s(a, b) = f ∧
            (greedyPrefix ε es j).Reachable x a ∧ (greedyPrefix ε es j).Reachable b y := by
        intro x y w hnd hf_w hall
        induction w with
        | nil => simp at hf_w
        | cons hadj rest ihw =>
          rename_i a' b' _
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hf_w
          have hrest_reach : ∀ {p₁ p₂ : V} (r : (kruskalMST es ⊔ greedyPrefix ε es k).Walk p₁ p₂),
              (∀ e ∈ r.edges, e ∈ (greedyPrefix ε es j).edgeSet) →
              (greedyPrefix ε es j).Reachable p₁ p₂ := by
            intro p₁ p₂ r hr
            induction r with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons _ _ ihr =>
              exact (SimpleGraph.Adj.reachable ((greedyPrefix ε es j).mem_edgeSet.mp
                (hr _ (by simp)))).trans (ihr fun e he ↦ hr e (List.mem_cons_of_mem _ he))
          rcases hf_w with heq | hrest
          · refine ⟨a', b', heq.symm, SimpleGraph.Reachable.refl _,
              hrest_reach rest fun e he ↦ hall e (List.mem_cons_of_mem _ he)
                (fun hEf ↦ hnd.1 (by rw [← heq, ← hEf]; exact he))⟩
          · have hne_f : s(a', b') ≠ f := fun h ↦ hnd.1 (h ▸ hrest)
            have hstep : (greedyPrefix ε es j).Adj a' b' :=
              (greedyPrefix ε es j).mem_edgeSet.mp (hall s(a', b') (by simp) hne_f)
            obtain ⟨a, b, hab, hr1, hr2⟩ :=
              ihw hnd.2 hrest fun e he hne ↦ hall e (List.mem_cons_of_mem _ he) hne
            exact ⟨a, b, hab, hstep.reachable.trans hr1, hr2⟩
      have hall_lt : ∀ e ∈ q.edges, e ≠ f → e ∈ (greedyPrefix ε es j).edgeSet := by
        intro e he hne
        have he_le : es.idxOf e ≤ j := hf_max e (List.mem_toFinset.mpr he)
        have he_lt_len : es.idxOf e < es.length := List.idxOf_lt_length_iff.mpr (he_in_es e he)
        have he_get : es[es.idxOf e] = e := List.getElem_idxOf he_lt_len
        have he_ne_j : es.idxOf e ≠ j := fun heq ↦ hne (by rw [← he_get, ← hfj]; simp [heq])
        have he_in_H : e ∈ (greedySpanner ε es).edgeSet :=
          SimpleGraph.edgeSet_mono (sup_le (kruskalMST_le_greedySpanner ε es)
            (greedyPrefix_mono ε hk.le)) (q.edges_subset_edgeSet he)
        rw [← he_get]
        exact mem_greedyPrefix_of_idx_lt hes.1 he_lt_len (Nat.lt_of_le_of_ne he_le he_ne_j)
          (by rwa [he_get])
      obtain ⟨a, b, hab_eq, hru_a, hrb_v⟩ := hsplit q hq_path.edges_nodup hf_edges hall_lt
      have huv_in_Hj : (greedyPrefix ε es j).Adj u v := by
        have hmem := mem_greedyPrefix_of_idx_lt hes.1 hk hkj
          (hkeq ▸ (greedySpanner ε es).mem_edgeSet.mpr hinH)
        exact (greedyPrefix ε es j).mem_edgeSet.mp (hkeq ▸ hmem)
      have hrT_ab : (kruskalPrefix es j).Reachable a b :=
        ((kruskalPrefix_le_and_reachable_iff ε es j).2 a b).mpr
          (hru_a.symm.trans (huv_in_Hj.reachable.trans hrb_v.symm))
      have hf_not_j : f ∉ (kruskalPrefix es j).edgeSet := fun hm ↦ by
        have htake := kruskalPrefix_edgeSet_subset es j f hm
        obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem htake
        have hi_lt : i < j := by simp at hi_len; omega
        have := nodup_getElem_inj hes.1 (lt_trans hi_lt hj_lt) hj_lt
          (by rw [hfj]; simpa using hi_eq)
        omega
      have hf_in_j1 : f ∈ (kruskalPrefix es (j + 1)).edgeSet := by
        rw [← hfj]
        exact mem_kruskalPrefix_of_idx_lt hes.1 hj_lt (Nat.lt_succ_self j) (hfj ▸ hf_in_T)
      rw [kruskalPrefix_succ hj_lt, hfj, ← hab_eq, stepKruskal_mk] at hf_in_j1
      simp only [hrT_ab, ↓reduceIte] at hf_in_j1
      exact hf_not_j (hab_eq ▸ hf_in_j1)
    have hlift : ∀ {a b : V} (w : (kruskalMST es ⊔ greedyPrefix ε es k).Walk a b),
        (∀ e ∈ w.edges, e ∈ (greedyPrefix ε es k).edgeSet) →
        ∃ w' : (greedyPrefix ε es k).Walk a b,
          walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) w' =
            walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) w := by
      intro a b w hw
      induction w with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
      | @cons u' v' _ _ _ ihw =>
        have hH_adj : (greedyPrefix ε es k).Adj u' v' :=
          (greedyPrefix ε es k).mem_edgeSet.mp (hw s(u', v') (by simp))
        obtain ⟨w', hweq⟩ := ihw fun e he ↦ hw e (List.mem_cons_of_mem _ he)
        exact ⟨SimpleGraph.Walk.cons hH_adj w', by simp [hweq]⟩
    obtain ⟨q', hq'_eq⟩ := hlift q hq_in_Hk
    refine hwit.trans_le ((graphDist_le_walkWeightENN _ q').trans ?_)
    rw [hq'_eq, walkWeightENN_ofReal_eq (fun _ _ _ ↦ distWeight_nonneg _), hq_len]
  · rw [geoDist_eq_graphDist, graphDist_eq_top_of_not_reachable _ hreach]
    exact ENNReal.ofReal_lt_top

/-! ### Ball-Incident Scale-Slice Packing Bound -/

/-- **Scale-slice ball packing bound**: in a metric space `(V, dist)` of doubling dimension `d`,
for `0 < L`, `0 < ε ≤ 1 / 2`, `L ≤ R`, and any center `x : V`, the greedy `(1 + ε)`-spanner
contains at most `(64 * R / (ε * L)) ^ (2 * d)` edges of length in `[L, (1 + ε / 16) * L)` with
both endpoints inside `B(x, R)`. -/
theorem card_scale_slice_in_ball_le [MetricSpace V] {d : ℕ} (hd : HasDoublingDim V d)
    {ε L R : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hL : 0 < L) (hLR : L ≤ R)
    {es : List (Sym2 V)} (hes : IsSortedEdgeList es) (x : V)
    [Fintype (greedySpanner ε es).edgeSet]
    [DecidablePred fun e : Sym2 V ↦
      L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L ∧ ∀ y ∈ e, dist y x ≤ R] :
    ((((greedySpanner ε es).edgeFinset.filter fun e ↦
        L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L ∧
        ∀ y ∈ e, dist y x ≤ R).card : ℕ) : ℝ) ≤
      (64 * R / (ε * L)) ^ (2 * d) := by
  let E_ball := (greedySpanner ε es).edgeFinset.filter fun e ↦
    L ≤ distWeight e ∧ distWeight e < (1 + ε / 16) * L ∧ ∀ y ∈ e, dist y x ≤ R
  classical
  let t : ℕ := Nat.clog 2 ⌈20 * R / (ε * L)⌉₊
  have hR_pos : 0 < R := hL.trans_le hLR
  obtain ⟨C, hC_card, hC_cov⟩ := hd.exists_cover_div_two_pow x hR_pos t
  have h2t_ge : 20 * R / (ε * L) ≤ (2 : ℝ) ^ t := by
    have h1 : 20 * R / (ε * L) ≤ (⌈20 * R / (ε * L)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈20 * R / (ε * L)⌉₊ : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈20 * R / (ε * L)⌉₊
    linarith
  have hrad_le : R / (2 : ℝ) ^ t ≤ (ε / 20) * L := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h2t_ge (by positivity : 0 ≤ (ε / 20) * L)
    have h2 : (ε / 20) * L * (20 * R / (ε * L)) = R := by field_simp
    linarith
  have h2t_le : (2 : ℝ) ^ t ≤ 64 * R / (ε * L) := by
    have hratio_gt : 1 < ⌈20 * R / (ε * L)⌉₊ := by
      have h1 : (20 : ℝ) < 20 * R / (ε * L) := by
        rw [lt_div_iff₀ (mul_pos hε0 hL)]; nlinarith
      have h2 : (20 : ℝ) < (⌈20 * R / (ε * L)⌉₊ : ℝ) := h1.trans_le (Nat.le_ceil _)
      have h3 : 20 < ⌈20 * R / (ε * L)⌉₊ := by exact_mod_cast h2
      omega
    have hpred := Nat.pow_pred_clog_lt_self (b := 2) hratio_gt
    have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈20 * R / (ε * L)⌉₊
      change ⌈20 * R / (ε * L)⌉₊ ≤ 2 ^ t at hle
      rw [h0, pow_zero] at hle; omega
    have h1 : ((⌈20 * R / (ε * L)⌉₊ - 1 : ℕ) : ℝ) < 20 * R / (ε * L) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌈20 * R / (ε * L)⌉₊), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * R / (ε * L))]
    have h2 : (2 : ℝ) ^ (t - 1) ≤ 20 * R / (ε * L) := by
      have hle_p : 2 ^ (t - 1) ≤ ⌈20 * R / (ε * L)⌉₊ - 1 := Nat.le_sub_one_of_lt hpred
      have : ((2 ^ (t - 1) : ℕ) : ℝ) ≤ 20 * R / (ε * L) := (Nat.cast_le.mpr hle_p).trans h1.le
      simpa using this
    have heq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    have hpos_r : 0 < R / (ε * L) := div_pos hR_pos (mul_pos hε0 hL)
    have h64 : 2 * (20 * R / (ε * L)) ≤ 64 * R / (ε * L) := by
      have : 2 * (20 * R / (ε * L)) = 40 * (R / (ε * L)) := by ring
      have : 64 * R / (ε * L) = 64 * (R / (ε * L)) := by ring
      linarith
    linarith
  have hsep_pair : ∀ (e₁ e₂ : Sym2 V) (u₁ v₁ u₂ v₂ : V),
      e₁ ∈ E_ball → e₂ ∈ E_ball → e₁ = s(u₁, v₁) → e₂ = s(u₂, v₂) → e₁ ≠ e₂ →
      ¬ (dist u₁ u₂ ≤ (ε / 10) * L ∧ dist v₁ v₂ ≤ (ε / 10) * L) := by
    intro e₁ e₂ u₁ v₁ u₂ v₂ he₁ he₂ h1eq h2eq hne ⟨hdu, hdv⟩
    have order_contrad : ∀ (a₁ b₁ a₂ b₂ : V),
        s(a₁, b₁) ∈ E_ball → s(a₂, b₂) ∈ E_ball →
        es.idxOf s(a₁, b₁) < es.idxOf s(a₂, b₂) →
        dist a₁ a₂ ≤ (ε / 10) * L → dist b₁ b₂ ≤ (ε / 10) * L → False := by
      intro a₁ b₁ a₂ b₂ ha hb hidx hda hdb
      have ha_adj : (greedySpanner ε es).Adj a₁ b₁ :=
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp ha).1
      have hb_adj : (greedySpanner ε es).Adj a₂ b₂ :=
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hb).1
      obtain ⟨ha_lo, ha_hi, _⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hb_lo, hb_hi, _⟩ := (Finset.mem_filter.mp hb).2
      rw [distWeight_mk] at ha_lo ha_hi hb_lo hb_hi
      obtain ⟨k₂, hk₂, hk₂_eq, hk₂_lt⟩ := greedySpanner_edge_witness hes hb_adj
      have hk₂_idx : es.idxOf s(a₂, b₂) = k₂ := by
        rw [← hk₂_eq]; exact idxOf_getElem_of_nodup hes.1 hk₂
      rw [hk₂_idx] at hidx
      have ha_es : s(a₁, b₁) ∈ es :=
        (hes.2.2 s(a₁, b₁)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr ha_adj.ne)
      have ha_lt_len : es.idxOf s(a₁, b₁) < es.length := List.idxOf_lt_length_iff.mpr ha_es
      have ha_get : es[es.idxOf s(a₁, b₁)] = s(a₁, b₁) := List.getElem_idxOf ha_lt_len
      have ha_in_k₂ : (greedyPrefix ε es k₂).Adj a₁ b₁ := by
        have hmem := mem_greedyPrefix_of_idx_lt hes.1 ha_lt_len hidx
          (ha_get ▸ (greedySpanner ε es).mem_edgeSet.mpr ha_adj)
        exact (greedyPrefix ε es k₂).mem_edgeSet.mp (ha_get ▸ hmem)
      have hshort : ∀ x y : V, dist x y ≤ (ε / 10) * L →
          geoDist (greedyPrefix ε es k₂) x y ≤ ENNReal.ofReal ((1 + ε) * ((ε / 10) * L)) := by
        intro x y hxy
        by_cases heq : x = y
        · subst heq; simp
        · have hmem_xy : s(x, y) ∈ es :=
            (hes.2.2 s(x, y)).mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr heq)
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_xy
          have hjk₂ : j < k₂ := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · have hdw : dist x y = dist a₂ b₂ := by
                have := congrArg distWeight (hjeq.symm.trans hk₂_eq)
                simpa [distWeight_mk] using this
              nlinarith
            · have hle_w := List.pairwise_iff_getElem.mp hes.2.1 k₂ j hk₂ hj hlt
              rw [hk₂_eq, hjeq, distWeight_mk, distWeight_mk] at hle_w
              nlinarith
          have htake : s(x, y) ∈ es.take k₂ :=
            List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simpa using hjeq⟩
          exact (greedyPrefix_stretch_of_mem_take hε0.le htake heq).trans
            (ENNReal.ofReal_le_ofReal (by nlinarith))
      have hd1 := hshort a₂ a₁ (by rwa [dist_comm])
      have hd2 : geoDist (greedyPrefix ε es k₂) a₁ b₁ ≤ ENNReal.ofReal ((1 + ε / 16) * L) :=
        (graphDist_adj_le _ ha_in_k₂).trans
          (by rw [distWeight_mk]; exact ENNReal.ofReal_le_ofReal ha_hi.le)
      have hd3 := hshort b₁ b₂ hdb
      have htri : geoDist (greedyPrefix ε es k₂) a₂ b₂ ≤
          geoDist (greedyPrefix ε es k₂) a₂ a₁ +
            (geoDist (greedyPrefix ε es k₂) a₁ b₁ + geoDist (greedyPrefix ε es k₂) b₁ b₂) :=
        (graphDist_triangle _ _ a₂ a₁ b₂).trans
          (add_le_add le_rfl (graphDist_triangle _ _ a₁ b₁ b₂))
      have htot : geoDist (greedyPrefix ε es k₂) a₂ b₂ ≤
          ENNReal.ofReal ((1 + ε) * dist a₂ b₂) := by
        refine htri.trans ((add_le_add hd1 (add_le_add hd2 hd3)).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      exact not_lt_of_ge htot hk₂_lt
    have h1es : e₁ ∈ es :=
      (hes.2.2 e₁).mpr (SimpleGraph.edgeSet_mono le_top
        (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1))
    have h2es : e₂ ∈ es :=
      (hes.2.2 e₂).mpr (SimpleGraph.edgeSet_mono le_top
        (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1))
    have hidx_ne : es.idxOf e₁ ≠ es.idxOf e₂ := fun heq ↦ hne (by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h1es)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2es)
      rw [← h1, ← h2]; simp [heq])
    subst h1eq h2eq
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact order_contrad u₁ v₁ u₂ v₂ he₁ he₂ hlt hdu hdv
    · exact order_contrad u₂ v₂ u₁ v₁ he₂ he₁ hgt (by rwa [dist_comm]) (by rwa [dist_comm])
  have hmap_ex : ∀ e ∈ E_ball, ∃ p ∈ C ×ˢ C,
      ∃ u v : V, e = s(u, v) ∧ dist u p.1 ≤ R / (2 : ℝ) ^ t ∧ dist v p.2 ≤ R / (2 : ℝ) ^ t := by
    intro e he
    obtain ⟨_, _, _, hball⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨c₁, hc₁C, huc₁⟩ := Set.mem_iUnion₂.mp
        (hC_cov (Metric.mem_closedBall.mpr (hball u (Sym2.mem_mk_left u v))))
      obtain ⟨c₂, hc₂C, hvc₂⟩ := Set.mem_iUnion₂.mp
        (hC_cov (Metric.mem_closedBall.mpr (hball v (Sym2.mem_mk_right u v))))
      exact ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁C, hc₂C⟩, u, v, rfl,
        Metric.mem_closedBall.mp huc₁, Metric.mem_closedBall.mp hvc₂⟩
  choose f hf_mem fu fv hfeq hfu hfv using hmap_ex
  have hinj : Set.InjOn (fun q : { e // e ∈ E_ball } ↦ f q.1 q.2)
      (E_ball.attach : Set { e // e ∈ E_ball }) := by
    intro q₁ _ q₂ _ heq
    dsimp only at heq
    by_contra hne
    have hne_e : q₁.1 ≠ q₂.1 := fun h ↦ hne (Subtype.ext h)
    have hdu : dist (fu q₁.1 q₁.2) (fu q₂.1 q₂.2) ≤ (ε / 10) * L := by
      have h1 := dist_triangle (fu q₁.1 q₁.2) (f q₁.1 q₁.2).1 (fu q₂.1 q₂.2)
      have h2 := hfu q₁.1 q₁.2
      have h3 := hfu q₂.1 q₂.2
      rw [← heq] at h3
      rw [dist_comm (f q₁.1 q₁.2).1] at h1
      linarith
    have hdv : dist (fv q₁.1 q₁.2) (fv q₂.1 q₂.2) ≤ (ε / 10) * L := by
      have h1 := dist_triangle (fv q₁.1 q₁.2) (f q₁.1 q₁.2).2 (fv q₂.1 q₂.2)
      have h2 := hfv q₁.1 q₁.2
      have h3 := hfv q₂.1 q₂.2
      rw [← heq] at h3
      rw [dist_comm (f q₁.1 q₁.2).2] at h1
      linarith
    exact hsep_pair q₁.1 q₂.1 (fu q₁.1 q₁.2) (fv q₁.1 q₁.2) (fu q₂.1 q₂.2) (fv q₂.1 q₂.2)
      q₁.2 q₂.2 (hfeq q₁.1 q₁.2) (hfeq q₂.1 q₂.2) hne_e ⟨hdu, hdv⟩
  have hcard_le : E_ball.card ≤ (C ×ˢ C).card := by
    rw [← Finset.card_attach (s := E_ball)]
    exact Finset.card_le_card_of_injOn (fun q ↦ f q.1 q.2)
      (fun q _ ↦ hf_mem q.1 q.2) hinj
  have hC_cast : (C.card : ℝ) ≤ (64 * R / (ε * L)) ^ d := by
    have h1 : (C.card : ℝ) ≤ ((2 : ℝ) ^ t) ^ d := by
      have hcast : (C.card : ℝ) ≤ (((2 ^ d) ^ t : ℕ) : ℝ) := by exact_mod_cast hC_card
      have heq_pow : (((2 ^ d) ^ t : ℕ) : ℝ) = ((2 : ℝ) ^ t) ^ d := by
        push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
      linarith
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2t_le d)
  have hE_cast : (E_ball.card : ℝ) ≤ (C.card : ℝ) * (C.card : ℝ) := by
    have : (E_ball.card : ℝ) ≤ ((C ×ˢ C).card : ℝ) := by exact_mod_cast hcard_le
    simpa [Finset.card_product] using this
  calc
    (E_ball.card : ℝ) ≤ (C.card : ℝ) * (C.card : ℝ) := hE_cast
    _ ≤ (64 * R / (ε * L)) ^ d * (64 * R / (ε * L)) ^ d :=
      mul_le_mul hC_cast hC_cast (by positivity) (by positivity)
    _ = (64 * R / (ε * L)) ^ (2 * d) := by rw [← pow_add, two_mul]

end GreedyAndKruskal

end Papers.arxiv_2603_23490
