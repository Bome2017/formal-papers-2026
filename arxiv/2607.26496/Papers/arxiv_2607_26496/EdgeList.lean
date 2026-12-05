module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Alex Dumitrescu, Paul Flavian Diac,
   "An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time",
   arXiv:2607.26496, https://arxiv.org/abs/2607.26496, DOI:
   https://doi.org/10.1109/INISTA62901.2024.10683840. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import Papers.arxiv_2607_26496.Defs
import Mathlib.Data.List.Sort

/-!
# Weighted Edge Lists, Maximum Parallel-Edge Weights, and Descending Weight Order

This module develops helper APIs for weighted multigraph edge lists `List (WeightedEdge n ℤ)`
built on `Cslib.Algorithms.Lean.Kruskal`:

- `EdgeListHeightBounded`: height-boundedness of every edge in a weighted edge list.
- `maxEdgeWeight`: effective simple-graph edge weight taking the maximum over parallel edges
  (used both for single-tile edge lists and for glued tile trees sharing seam edges in Section V.A
  of `arXiv:2607.26496`).
- `sortEdgesDesc`: descending-weight merge sort and threshold-splitting characterization
  (`toSimpleGraph_filter_ge_eq_thresholdGraph`, `split_sorted_at_threshold`,
  `thresholdGraph_append`).
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph Cslib.Algorithms.Lean.Kruskal

/-- An edge list `es` is height-bounded with respect to `h` if every edge's weight is at most
both endpoints' elevations. -/
@[expose] def EdgeListHeightBounded {n : ℕ} (h : Fin n → ℤ) (es : List (WeightedEdge n ℤ)) : Prop :=
  ∀ e ∈ es, e.weight ≤ min (h e.u) (h e.v)

/-- Effective simple-graph edge weight induced by a weighted edge list `es`: the maximum weight
among edges in `es` connecting `u` and `v` (or `0` when no such edge exists). Handles parallel
edges arising when gluing two tile trees along a shared seam. -/
def maxEdgeWeight {n : ℕ} (es : List (WeightedEdge n ℤ)) (z : Sym2 (Fin n)) : ℤ :=
  match es.filter (fun e ↦ decide (e.sym2 = z)) with
  | [] => 0
  | e :: rest => rest.foldl (fun acc f ↦ max acc f.weight) e.weight

private theorem foldl_max_ge_init {n : ℕ} (init : ℤ) (l : List (WeightedEdge n ℤ)) :
    init ≤ l.foldl (fun acc f ↦ max acc f.weight) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact (le_max_left init a.weight).trans (ih (max init a.weight))

private theorem foldl_max_ge_mem {n : ℕ} (init : ℤ) (l : List (WeightedEdge n ℤ))
    {e : WeightedEdge n ℤ} (he : e ∈ l) :
    e.weight ≤ l.foldl (fun acc f ↦ max acc f.weight) init := by
  induction l generalizing init with
  | nil => cases he
  | cons a t ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · exact (le_max_right init e.weight).trans (foldl_max_ge_init _ t)
    · exact ih (max init a.weight) ht

private theorem foldl_max_mem {n : ℕ} (init : ℤ) (l : List (WeightedEdge n ℤ)) :
    l.foldl (fun acc f ↦ max acc f.weight) init = init ∨
      ∃ e ∈ l, l.foldl (fun acc f ↦ max acc f.weight) init = e.weight := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (max init a.weight) with h | ⟨e, he, h⟩
    · rcases le_total init a.weight with hle | hle
      · rw [max_eq_right hle] at h ⊢
        exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · rw [max_eq_left hle] at h ⊢
        exact Or.inl h
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩

/-- Every edge in `es` has weight at most `maxEdgeWeight es e.sym2`. -/
theorem weight_le_maxEdgeWeight {n : ℕ} {es : List (WeightedEdge n ℤ)}
    {e : WeightedEdge n ℤ} (he : e ∈ es) :
    e.weight ≤ maxEdgeWeight es e.sym2 := by
  unfold maxEdgeWeight
  have hmem : e ∈ es.filter (fun f ↦ decide (f.sym2 = e.sym2)) :=
    List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩
  cases hfilt : es.filter (fun f ↦ decide (f.sym2 = e.sym2)) with
  | nil => rw [hfilt] at hmem; cases hmem
  | cons a t =>
    rw [hfilt] at hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact foldl_max_ge_init _ t
    · exact foldl_max_ge_mem _ t ht

/-- For every edge of `toSimpleGraph es`, there is an edge in `es` achieving `maxEdgeWeight`. -/
theorem exists_mem_eq_maxEdgeWeight {n : ℕ} {es : List (WeightedEdge n ℤ)} {u v : Fin n}
    (hadj : (toSimpleGraph es).Adj u v) :
    ∃ e ∈ es, e.sym2 = s(u, v) ∧ e.weight = maxEdgeWeight es s(u, v) := by
  have hmem_map : s(u, v) ∈ es.map WeightedEdge.sym2 := ((toSimpleGraph_adj es u v).mp hadj).1
  rw [List.mem_map] at hmem_map
  obtain ⟨e₀, he₀, hsym₀⟩ := hmem_map
  have hmem0 : e₀ ∈ es.filter (fun f ↦ decide (f.sym2 = s(u, v))) :=
    List.mem_filter.mpr ⟨he₀, decide_eq_true hsym₀⟩
  unfold maxEdgeWeight
  cases hfilt : es.filter (fun f ↦ decide (f.sym2 = s(u, v))) with
  | nil => rw [hfilt] at hmem0; cases hmem0
  | cons a t =>
    rcases foldl_max_mem a.weight t with h | ⟨e, he, h⟩
    · have ha : a ∈ es.filter (fun f ↦ decide (f.sym2 = s(u, v))) := by
        rw [hfilt]; exact List.mem_cons_self
      rw [List.mem_filter] at ha
      exact ⟨a, ha.1, of_decide_eq_true ha.2, h.symm⟩
    · have he' : e ∈ es.filter (fun f ↦ decide (f.sym2 = s(u, v))) := by
        rw [hfilt]; exact List.mem_cons_of_mem _ he
      rw [List.mem_filter] at he'
      exact ⟨e, he'.1, of_decide_eq_true he'.2, h.symm⟩

/-- `maxEdgeWeight es` is height-bounded on `toSimpleGraph es` whenever `es` is height-bounded. -/
theorem heightBounded_maxEdgeWeight {n : ℕ} {h : Fin n → ℤ} {es : List (WeightedEdge n ℤ)}
    (hb : EdgeListHeightBounded h es) :
    HeightBounded (toSimpleGraph es) h (maxEdgeWeight es) := by
  rw [heightBounded_iff]
  intro u v hadj
  obtain ⟨e, he, hsym, hwe⟩ := exists_mem_eq_maxEdgeWeight hadj
  rw [← hwe]
  have hbe := hb e he
  rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbe
  · simpa only [min_comm] using hbe

/-- On a simple graph without parallel edges (`graphEdges G w`), `maxEdgeWeight` recovers `w`. -/
theorem maxEdgeWeight_graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℤ) {u v : Fin n} (hadj : G.Adj u v) :
    maxEdgeWeight (graphEdges G w) s(u, v) = w s(u, v) := by
  have hadj' : (toSimpleGraph (graphEdges G w)).Adj u v := by
    rwa [toSimpleGraph_graphEdges]
  obtain ⟨e, he, hsym, hwe⟩ := exists_mem_eq_maxEdgeWeight hadj'
  rw [← hwe, ((mem_graphEdges G w e).mp he).2.2]
  exact congrArg w hsym

/-- Filtering `es` to edges of weight `≥ t` produces the exact threshold graph
`thresholdGraph (toSimpleGraph es) (maxEdgeWeight es) t`. -/
theorem toSimpleGraph_filter_ge_eq_thresholdGraph {n : ℕ} (es : List (WeightedEdge n ℤ)) (t : ℤ) :
    toSimpleGraph (es.filter fun e ↦ decide (t ≤ e.weight)) =
      thresholdGraph (toSimpleGraph es) (maxEdgeWeight es) t := by
  ext u v
  rw [toSimpleGraph_adj, thresholdGraph_adj_iff, toSimpleGraph_adj]
  constructor
  · rintro ⟨hmem, hne⟩
    rw [List.mem_map] at hmem
    obtain ⟨e, he, hsym⟩ := hmem
    rw [List.mem_filter] at he
    refine ⟨⟨List.mem_map.mpr ⟨e, he.1, hsym⟩, hne⟩, ?_⟩
    exact (of_decide_eq_true he.2).trans (hsym ▸ weight_le_maxEdgeWeight he.1)
  · rintro ⟨⟨hmem, hne⟩, ht⟩
    have hadj : (toSimpleGraph es).Adj u v := (toSimpleGraph_adj es u v).mpr ⟨hmem, hne⟩
    obtain ⟨e, he, hsym, hwe⟩ := exists_mem_eq_maxEdgeWeight hadj
    refine ⟨List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true ?_⟩, hsym⟩, hne⟩
    omega

/-- Permuting `es` does not change `maxEdgeWeight es`. -/
theorem maxEdgeWeight_eq_of_perm {n : ℕ} {es₁ es₂ : List (WeightedEdge n ℤ)}
    (hp : es₁.Perm es₂) (z : Sym2 (Fin n)) :
    maxEdgeWeight es₁ z = maxEdgeWeight es₂ z := by
  by_cases h : ∃ e ∈ es₁, e.sym2 = z
  · obtain ⟨e₀, he₀, hsym₀⟩ := h
    have hle : ∀ (a b : List (WeightedEdge n ℤ)), a.Perm b →
        (∃ f ∈ a, f.sym2 = z) → maxEdgeWeight a z ≤ maxEdgeWeight b z := by
      intro a b hab ⟨f₀, hf₀, hf₀s⟩
      cases hfa : a.filter (fun f ↦ decide (f.sym2 = z)) with
      | nil =>
        have : f₀ ∈ a.filter (fun f ↦ decide (f.sym2 = z)) :=
          List.mem_filter.mpr ⟨hf₀, decide_eq_true hf₀s⟩
        rw [hfa] at this; cases this
      | cons x xs =>
        have h1 : maxEdgeWeight a z = xs.foldl (fun acc f ↦ max acc f.weight) x.weight := by
          unfold maxEdgeWeight; rw [hfa]
        have hpick : ∃ e ∈ a, e.sym2 = z ∧ e.weight = maxEdgeWeight a z := by
          rcases foldl_max_mem x.weight xs with hm | ⟨e, he, hm⟩
          · have hxmem : x ∈ a.filter (fun f ↦ decide (f.sym2 = z)) := by
              rw [hfa]; exact List.mem_cons_self
            rw [List.mem_filter] at hxmem
            exact ⟨x, hxmem.1, of_decide_eq_true hxmem.2, (h1.trans hm).symm⟩
          · have hemem : e ∈ a.filter (fun f ↦ decide (f.sym2 = z)) := by
              rw [hfa]; exact List.mem_cons_of_mem _ he
            rw [List.mem_filter] at hemem
            exact ⟨e, hemem.1, of_decide_eq_true hemem.2, (h1.trans hm).symm⟩
        obtain ⟨e, he, hes, hew⟩ := hpick
        rw [← hew]
        simpa only [hes] using weight_le_maxEdgeWeight (hab.subset he)
    exact le_antisymm (hle es₁ es₂ hp ⟨e₀, he₀, hsym₀⟩)
      (hle es₂ es₁ hp.symm ⟨e₀, hp.subset he₀, hsym₀⟩)
  · have h1 : es₁.filter (fun f ↦ decide (f.sym2 = z)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hsym ↦ h ⟨e, he, hsym⟩
    have h2 : es₂.filter (fun f ↦ decide (f.sym2 = z)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hsym ↦ h ⟨e, hp.symm.subset he, hsym⟩
    unfold maxEdgeWeight
    rw [h1, h2]

/-- Sort weighted edges in nonincreasing order of weight for the water sweep (Section III.B & V.A).
-/
def sortEdgesDesc {n : ℕ} (es : List (WeightedEdge n ℤ)) : List (WeightedEdge n ℤ) :=
  es.mergeSort (fun e₁ e₂ ↦ decide (e₂.weight ≤ e₁.weight))

/-- `sortEdgesDesc es` is a permutation of `es`. -/
theorem sortEdgesDesc_perm {n : ℕ} (es : List (WeightedEdge n ℤ)) :
    (sortEdgesDesc es).Perm es :=
  List.mergeSort_perm es _

/-- `sortEdgesDesc es` is sorted in nonincreasing order of edge weight. -/
theorem sortEdgesDesc_pairwise {n : ℕ} (es : List (WeightedEdge n ℤ)) :
    (sortEdgesDesc es).Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := by
  have hpw := List.pairwise_mergeSort (le := fun e₁ e₂ : WeightedEdge n ℤ ↦
    decide (e₂.weight ≤ e₁.weight))
    (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h2).trans (of_decide_eq_true h1)))
    (fun a b ↦ by
      rw [Bool.or_eq_true]
      rcases le_total a.weight b.weight with h | h
      · exact Or.inr (decide_eq_true h)
      · exact Or.inl (decide_eq_true h))
    es
  exact hpw.imp (fun h ↦ of_decide_eq_true h)

/-- Sorting edges preserves the underlying simple graph. -/
theorem toSimpleGraph_sortEdgesDesc {n : ℕ} (es : List (WeightedEdge n ℤ)) :
    toSimpleGraph (sortEdgesDesc es) = toSimpleGraph es :=
  Cslib.Algorithms.Lean.Kruskal.Perm.toSimpleGraph_eq (sortEdgesDesc_perm es)

/-- Sorting edges preserves effective maximum edge weights. -/
theorem maxEdgeWeight_sortEdgesDesc {n : ℕ} (es : List (WeightedEdge n ℤ)) :
    maxEdgeWeight (sortEdgesDesc es) = maxEdgeWeight es :=
  funext (maxEdgeWeight_eq_of_perm (sortEdgesDesc_perm es))

/-- Prefix/suffix split of a nonincreasing-weight edge list at threshold `t`. -/
theorem split_sorted_at_threshold {n : ℕ} {es : List (WeightedEdge n ℤ)}
    (hsort : es.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight)) (t : ℤ) :
    ∃ pref suff : List (WeightedEdge n ℤ),
      es = pref ++ suff ∧
      pref = es.filter (fun e ↦ decide (t ≤ e.weight)) ∧
      (∀ e ∈ pref, t ≤ e.weight) ∧
      (∀ e ∈ suff, e.weight < t) := by
  induction es with
  | nil => exact ⟨[], [], rfl, rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at hsort
    by_cases ha : t ≤ a.weight
    · obtain ⟨pref, suff, hsplit, hfilt, hpref, hsuff⟩ := ih hsort.2
      refine ⟨a :: pref, suff, by simp [hsplit], ?_, ?_, hsuff⟩
      · simp [ha, hfilt]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ha
        · exact hpref e he'
    · have hlt : a.weight < t := not_le.mp ha
      have hall_lt : ∀ e ∈ a :: l, e.weight < t := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hlt
        · exact (hsort.1 e he').trans_lt hlt
      have hfilt : (a :: l).filter (fun e ↦ decide (t ≤ e.weight)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [decide_eq_true_eq, not_le]
        exact hall_lt e he
      exact ⟨[], a :: l, rfl, hfilt.symm, (fun _ h ↦ by cases h), hall_lt⟩

/-- Threshold graph of concatenated edge lists is the union of their threshold graphs. -/
theorem thresholdGraph_append {n : ℕ} (es₁ es₂ : List (WeightedEdge n ℤ)) (t : ℤ) :
    thresholdGraph (toSimpleGraph (es₁ ++ es₂)) (maxEdgeWeight (es₁ ++ es₂)) t =
      thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t ⊔
        thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t := by
  rw [← toSimpleGraph_filter_ge_eq_thresholdGraph,
    ← toSimpleGraph_filter_ge_eq_thresholdGraph,
    ← toSimpleGraph_filter_ge_eq_thresholdGraph,
    List.filter_append, toSimpleGraph_append]

end Papers.arxiv_2607_26496
