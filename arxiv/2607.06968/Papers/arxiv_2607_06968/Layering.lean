module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Dist

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Graph Layerings, BFS Layerings, and BFS Width

This module formalizes graph layerings, layer width, BFS layerings, and BFS width from Sections 1
and 2.1 of Chiu, Eppstein, Goodrich, and Liu, *Layer-Respecting Linear Graph Layouts*
(`arXiv:2607.06968`, `main.tex`).

## Main definitions

- `Layering G`: a partition of the vertex set of a simple graph `G` into nonempty layers
  `L_0, ..., L_{H-1}` such that every edge has span at most `1`.
- `Layering.width`, `Layering.layerFinset`, `Layering.edgeSpan`, `Layering.IsIntralayer`,
  `Layering.IsInterlayer`: width, layer vertex sets, edge spans, and intralayer or interlayer
  predicates.
- `bfsLayering`: the BFS layering of a finite connected graph rooted at a vertex `r`.
- `bfsWidth`: the BFS width `bfsw(G)` of a finite simple graph `G`.

## Main results

- `Layering.height_le_card`, `Layering.one_le_width`: basic bounds `H ≤ |V|` and `1 ≤ w`.
- `Layering.maxDegree_le_three_mul_width_sub_one`, `Layering.two_mul_card_edgeFinset_le`:
  degree and edge-count bounds for arbitrary layerings of width `w`.
- `lemma_maxDegree_and_edgeCount_bfsWidth` (Section 2.1, Lemma 1, `main.tex:332-335`):
  `Δ(G) ≤ 3 * bfsw(G) - 1` and `|E| ≤ (3 * bfsw(G) - 1) * |V| / 2` (in both `ℕ` and `ℝ`).
-/

public section

namespace Papers.arxiv_2607_06968

section LayeringDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A layering of a simple graph `G` (`main.tex:94-99`): a partition of `V` into `height` nonempty
disjoint layers indexed by `Fin height` such that adjacent vertices lie in the same layer or
consecutive layers (`Nat.dist (layer u) (layer v) ≤ 1`). -/
@[ext]
structure Layering (G : SimpleGraph V) where
  /-- The number of layers `H`. -/
  height : ℕ
  /-- Assignment of each vertex to its layer index in `Fin height`. -/
  layer : V → Fin height
  /-- Every layer in the partition is nonempty. -/
  surjective : Function.Surjective layer
  /-- Every edge has span at most `1`. -/
  span_le_one : ∀ ⦃u v : V⦄, G.Adj u v → Nat.dist (layer u).val (layer v).val ≤ 1

/-- The span `|i - j|` of an edge `(u, v)` with respect to a layering `L` (`main.tex:324`). -/
def Layering.edgeSpan (L : Layering G) (u v : V) : ℕ :=
  Nat.dist (L.layer u).val (L.layer v).val

/-- Two vertices form an intralayer pair if they belong to the same layer (`main.tex:361`). -/
def Layering.IsIntralayer (L : Layering G) (u v : V) : Prop :=
  L.layer u = L.layer v

/-- Two vertices form an interlayer pair if they belong to different layers (`main.tex:361`). -/
def Layering.IsInterlayer (L : Layering G) (u v : V) : Prop :=
  L.layer u ≠ L.layer v

/-- The set of vertices in layer `i` of a finite layered graph. -/
noncomputable def Layering.layerFinset [Fintype V] (L : Layering G) (i : Fin L.height) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun v ↦ L.layer v = i)

/-- The width of a layered graph: the maximum cardinality of a layer (`main.tex:99`). -/
noncomputable def Layering.width [Fintype V] (L : Layering G) : ℕ :=
  Finset.univ.sup (fun i : Fin L.height ↦ (L.layerFinset i).card)

/-- Membership characterization for `Layering.layerFinset`. -/
theorem Layering.mem_layerFinset_iff [Fintype V] (L : Layering G) (i : Fin L.height) (v : V) :
    v ∈ L.layerFinset i ↔ L.layer v = i := by
  classical
  simp [Layering.layerFinset]

/-- Every layer of a `Layering` is nonempty. -/
theorem Layering.layerFinset_nonempty [Fintype V] (L : Layering G) (i : Fin L.height) :
    (L.layerFinset i).Nonempty := by
  obtain ⟨v, hv⟩ := L.surjective i
  exact ⟨v, (L.mem_layerFinset_iff i v).mpr hv⟩

/-- Every layer has cardinality at least `1`. -/
theorem Layering.one_le_card_layerFinset [Fintype V] (L : Layering G) (i : Fin L.height) :
    1 ≤ (L.layerFinset i).card :=
  Finset.one_le_card.mpr (L.layerFinset_nonempty i)

/-- Every layer has cardinality at most `L.width`. -/
theorem Layering.card_layerFinset_le_width [Fintype V] (L : Layering G) (i : Fin L.height) :
    (L.layerFinset i).card ≤ L.width :=
  Finset.le_sup (f := fun j : Fin L.height ↦ (L.layerFinset j).card) (Finset.mem_univ i)

/-- Distinct layers are disjoint. -/
theorem Layering.layerFinset_disjoint [Fintype V] (L : Layering G) {i j : Fin L.height}
    (hij : i ≠ j) : Disjoint (L.layerFinset i) (L.layerFinset j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [L.mem_layerFinset_iff] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- The union of all layers equals `Finset.univ`. -/
theorem Layering.biUnion_layerFinset [Fintype V] [DecidableEq V] (L : Layering G) :
    Finset.univ.biUnion L.layerFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, L.mem_layerFinset_iff, iff_true]
  exact ⟨L.layer v, rfl⟩

/-- The layer cardinalities sum to `Fintype.card V`. -/
theorem Layering.sum_card_layerFinset [Fintype V] (L : Layering G) :
    ∑ i : Fin L.height, (L.layerFinset i).card = Fintype.card V := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.height))) L.layerFinset := by
    intro i _ j _ hij
    exact L.layerFinset_disjoint hij
  rw [← Finset.card_biUnion hdisj, L.biUnion_layerFinset, Finset.card_univ]

/-- The number of layers `H` is at most the number of vertices `|V|` (`main.tex:576`). -/
theorem Layering.height_le_card [Fintype V] (L : Layering G) : L.height ≤ Fintype.card V := by
  have h1 : L.height = ∑ _i : Fin L.height, 1 := by simp
  rw [h1, ← L.sum_card_layerFinset]
  exact Finset.sum_le_sum (fun i _ ↦ L.one_le_card_layerFinset i)

/-- Every layering of a nonempty graph has positive height. -/
theorem Layering.height_pos [Nonempty V] (L : Layering G) : 0 < L.height := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (L.layer v).pos

/-- Every layering of a nonempty finite graph has width at least `1`. -/
theorem Layering.one_le_width [Fintype V] [Nonempty V] (L : Layering G) : 1 ≤ L.width := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (L.one_le_card_layerFinset (L.layer v)).trans (L.card_layerFinset_le_width (L.layer v))

/-- Every edge has span at most `1` under `L.edgeSpan`. -/
theorem Layering.edgeSpan_le_one (L : Layering G) {u v : V} (h : G.Adj u v) :
    L.edgeSpan u v ≤ 1 :=
  L.span_le_one h

/-- For any layering `L` of width `w`, every vertex has degree at most `3 * w - 1`. -/
theorem Layering.degree_le_three_mul_width_sub_one [Fintype V] [DecidableRel G.Adj]
    (L : Layering G) (v : V) : G.degree v ≤ 3 * L.width - 1 := by
  classical
  let i := L.layer v
  let S_same := (L.layerFinset i).erase v
  let S_prev := if h : 0 < i.val then L.layerFinset ⟨i.val - 1, by omega⟩ else ∅
  let S_next := if h : i.val + 1 < L.height then L.layerFinset ⟨i.val + 1, h⟩ else ∅
  have hsub : G.neighborFinset v ⊆ S_prev ∪ (S_same ∪ S_next) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hne : u ≠ v := (G.ne_of_adj hu).symm
    have hspan : Nat.dist (L.layer v).val (L.layer u).val ≤ 1 := L.span_le_one hu
    rw [Nat.dist] at hspan
    have hcases : (L.layer u).val = i.val ∨ (L.layer u).val + 1 = i.val ∨
        (L.layer u).val = i.val + 1 := by
      omega
    simp only [Finset.mem_union]
    rcases hcases with heq | hlt | hgt
    · right; left
      refine Finset.mem_erase.mpr ⟨hne, (L.mem_layerFinset_iff i u).mpr (Fin.ext heq)⟩
    · left
      have hi : 0 < i.val := by omega
      simp only [S_prev, hi, ↓reduceDIte, L.mem_layerFinset_iff]
      exact Fin.ext (by dsimp only; omega)
    · right; right
      have hi : i.val + 1 < L.height := by
        have := (L.layer u).isLt
        omega
      simp only [S_next, hi, ↓reduceDIte, L.mem_layerFinset_iff]
      exact Fin.ext hgt
  have hcard_same : S_same.card ≤ L.width - 1 := by
    have hv : v ∈ L.layerFinset i := (L.mem_layerFinset_iff i v).mpr rfl
    rw [Finset.card_erase_of_mem hv]
    exact Nat.sub_le_sub_right (L.card_layerFinset_le_width i) 1
  have hcard_prev : S_prev.card ≤ L.width := by
    dsimp only [S_prev]
    split_ifs with h
    · exact L.card_layerFinset_le_width _
    · simp
  have hcard_next : S_next.card ≤ L.width := by
    dsimp only [S_next]
    split_ifs with h
    · exact L.card_layerFinset_le_width _
    · simp
  have hw1 : 1 ≤ L.width := by
    have : Nonempty V := ⟨v⟩
    exact L.one_le_width
  calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree (v := v)).symm
    _ ≤ (S_prev ∪ (S_same ∪ S_next)).card := Finset.card_le_card hsub
    _ ≤ S_prev.card + (S_same ∪ S_next).card := Finset.card_union_le _ _
    _ ≤ S_prev.card + (S_same.card + S_next.card) := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ L.width + ((L.width - 1) + L.width) := by omega
    _ = 3 * L.width - 1 := by omega

/-- For any layering `L` of width `w`, the maximum degree is at most `3 * w - 1`. -/
theorem Layering.maxDegree_le_three_mul_width_sub_one [Fintype V] [DecidableRel G.Adj]
    (L : Layering G) : G.maxDegree ≤ 3 * L.width - 1 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le G _ (fun v ↦ L.degree_le_three_mul_width_sub_one v)

/-- For any layering `L` of width `w`, `2 * |E| ≤ (3 * w - 1) * |V|`. -/
theorem Layering.two_mul_card_edgeFinset_le [Fintype V] [DecidableRel G.Adj]
    (L : Layering G) : 2 * G.edgeFinset.card ≤ (3 * L.width - 1) * Fintype.card V := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v ≤ ∑ _v : V, (3 * L.width - 1) :=
        Finset.sum_le_sum (fun v _ ↦ L.degree_le_three_mul_width_sub_one v)
    _ = (3 * L.width - 1) * Fintype.card V := by
        simp [mul_comm]

end LayeringDefs

section BFSWidth

private lemma exists_pred_dist {V : Type*} {G : SimpleGraph V} {r w : V} {k : ℕ}
    (hr : G.Reachable r w) (hdist : G.dist r w = k + 1) :
    ∃ u : V, G.Reachable r u ∧ G.dist r u = k ∧ G.Adj u w := by
  have hr' : G.Reachable w r := hr.symm
  obtain ⟨p, hp⟩ := hr'.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil =>
      simp only [SimpleGraph.Walk.length_nil] at hp
      omega
  | cons hadj q =>
      rename_i u
      simp only [SimpleGraph.Walk.length_cons] at hp
      have hru : G.Reachable r u := q.reachable.symm
      have hle1 : G.dist r u ≤ k := by
        rw [SimpleGraph.dist_comm]
        have := SimpleGraph.dist_le q
        omega
      have hle2 : G.dist r w ≤ G.dist r u + 1 := by
        have htri := hru.dist_triangle_left w
        have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      exact ⟨u, hru, by omega, hadj.symm⟩

private lemma exists_dist_eq_of_le_dist {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {m : ℕ} {w : V}, G.Reachable r w → G.dist r w = m → ∀ {d : ℕ}, d ≤ m →
      ∃ u : V, G.dist r u = d
  | 0, w, _, hdist, d, hd => by
      have hd0 : d = 0 := by omega
      exact ⟨w, by omega⟩
  | k + 1, w, hr, hdist, d, hd => by
      by_cases heq : d = k + 1
      · exact ⟨w, by omega⟩
      · obtain ⟨u, hru, hdu, _⟩ := exists_pred_dist hr hdist
        exact exists_dist_eq_of_le_dist hru hdu (by omega)

variable {V : Type*} [Fintype V]

/-- Vertices reachable from `r` at exact shortest-path distance `d` in `G`. -/
noncomputable def bfsLayerFinset (G : SimpleGraph V) (r : V) (d : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun u ↦ G.Reachable r u ∧ G.dist r u = d)

/-- Membership characterization for `bfsLayerFinset`. -/
theorem mem_bfsLayerFinset_iff (G : SimpleGraph V) (r : V) (d : ℕ) (u : V) :
    u ∈ bfsLayerFinset G r d ↔ G.Reachable r u ∧ G.dist r u = d := by
  classical
  simp [bfsLayerFinset]

/-- The shortest-path distance between any two reachable vertices in a finite graph is strictly
less than `|V|`. -/
theorem dist_lt_card_of_reachable (G : SimpleGraph V) {r u : V} (hr : G.Reachable r u) :
    G.dist r u < Fintype.card V := by
  obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
  rw [← hp_len]
  exact hp_path.length_lt

/-- The maximum distance from `r` in a connected graph plus `1` gives the BFS layering height. -/
noncomputable def bfsHeight (G : SimpleGraph V) (r : V) : ℕ :=
  Finset.univ.sup (fun u : V ↦ G.dist r u) + 1

/-- The BFS layering of a finite connected graph `G` starting from vertex `r`
(`main.tex:100-106`, `327-330`). Layer index `d : Fin (bfsHeight G r)` corresponds to BFS layer
`L_{d+1}` consisting of all vertices at distance `d` from `r`. -/
noncomputable def bfsLayering (G : SimpleGraph V) (hconn : G.Connected) (r : V) : Layering G where
  height := bfsHeight G r
  layer u := ⟨G.dist r u, Nat.lt_succ_of_le (Finset.le_sup (f := fun v ↦ G.dist r v)
    (Finset.mem_univ u))⟩
  surjective d := by
    have : Nonempty V := hconn.nonempty
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun u : V ↦ G.dist r u)
    have hd : d.val ≤ G.dist r w := by
      have hlt : d.val < Finset.univ.sup (fun u : V ↦ G.dist r u) + 1 := d.isLt
      omega
    obtain ⟨u, hu⟩ := exists_dist_eq_of_le_dist (hconn r w) rfl hd
    exact ⟨u, Fin.ext hu⟩
  span_le_one u v hadj := by
    have h := SimpleGraph.Adj.diff_dist_adj (u := r) hadj
    rw [Nat.dist]
    dsimp only
    rcases h with h | h | h <;> omega

/-- The layer index of `u` in `bfsLayering G hconn r` is its graph distance `G.dist r u`. -/
theorem bfsLayering_layer_val (G : SimpleGraph V) (hconn : G.Connected) (r u : V) :
    ((bfsLayering G hconn r).layer u).val = G.dist r u := by
  rfl

/-- Each layer finset of `bfsLayering G hconn r` equals `bfsLayerFinset G r d.val`. -/
theorem bfsLayering_layerFinset_eq (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (d : Fin (bfsLayering G hconn r).height) :
    (bfsLayering G hconn r).layerFinset d = bfsLayerFinset G r d.val := by
  ext u
  simp only [Layering.mem_layerFinset_iff, mem_bfsLayerFinset_iff, Fin.ext_iff,
    bfsLayering_layer_val, hconn r u, true_and]

/-- The BFS width `bfsw(G)` of a finite simple graph `G`: the maximum cardinality of a BFS layer
over all starting vertices `r ∈ V` and all distances `d` (`main.tex:330`). -/
noncomputable def bfsWidth (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun r : V ↦
    Finset.univ.sup (fun d : Fin (Fintype.card V) ↦ (bfsLayerFinset G r d.val).card))

/-- Every BFS layer finset has cardinality at most `bfsWidth G`. -/
theorem card_bfsLayerFinset_le_bfsWidth (G : SimpleGraph V) (r : V) (d : ℕ) :
    (bfsLayerFinset G r d).card ≤ bfsWidth G := by
  by_cases h : d < Fintype.card V
  · refine le_trans ?_ (Finset.le_sup (f := fun r' : V ↦
      Finset.univ.sup (fun d' : Fin (Fintype.card V) ↦ (bfsLayerFinset G r' d'.val).card))
      (Finset.mem_univ r))
    exact Finset.le_sup (f := fun d' : Fin (Fintype.card V) ↦ (bfsLayerFinset G r d'.val).card)
      (Finset.mem_univ ⟨d, h⟩)
  · have hempty : bfsLayerFinset G r d = ∅ := by
      ext u
      simp only [mem_bfsLayerFinset_iff, Finset.notMem_empty, iff_false, not_and]
      intro hr hdist
      have := dist_lt_card_of_reachable G hr
      omega
    simp [hempty]

/-- Every BFS layering of a connected graph has width at most `bfsWidth G` (`main.tex:502`). -/
theorem bfsLayering_width_le_bfsWidth (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    (bfsLayering G hconn r).width ≤ bfsWidth G := by
  unfold Layering.width
  refine Finset.sup_le (fun d _ ↦ ?_)
  rw [bfsLayering_layerFinset_eq]
  exact card_bfsLayerFinset_le_bfsWidth G r d.val

/-- For a connected graph, `bfsWidth G` equals the maximum width over all BFS layerings. -/
theorem bfsWidth_eq_sup_bfsLayering_width (G : SimpleGraph V) (hconn : G.Connected) :
    bfsWidth G = Finset.univ.sup (fun r : V ↦ (bfsLayering G hconn r).width) := by
  apply le_antisymm
  · unfold bfsWidth
    refine Finset.sup_le (fun r _ ↦ Finset.sup_le (fun d _ ↦ ?_))
    by_cases hd : d.val < (bfsLayering G hconn r).height
    · refine le_trans ?_ (Finset.le_sup (f := fun r' : V ↦ (bfsLayering G hconn r').width)
        (Finset.mem_univ r))
      have heq := bfsLayering_layerFinset_eq G hconn r ⟨d.val, hd⟩
      rw [← heq]
      exact Layering.card_layerFinset_le_width (bfsLayering G hconn r) ⟨d.val, hd⟩
    · have hempty : bfsLayerFinset G r d.val = ∅ := by
        ext u
        simp only [mem_bfsLayerFinset_iff, Finset.notMem_empty, iff_false, not_and]
        intro _ hdist
        have hle : ((bfsLayering G hconn r).layer u).val < (bfsLayering G hconn r).height :=
          ((bfsLayering G hconn r).layer u).isLt
        rw [bfsLayering_layer_val] at hle
        omega
      simp [hempty]
  · exact Finset.sup_le (fun r _ ↦ bfsLayering_width_le_bfsWidth G hconn r)

/-- Any nonempty finite graph has `1 ≤ bfsWidth G`. -/
theorem one_le_bfsWidth [Nonempty V] (G : SimpleGraph V) : 1 ≤ bfsWidth G := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have hmem : r ∈ bfsLayerFinset G r 0 := by
    rw [mem_bfsLayerFinset_iff]
    exact ⟨SimpleGraph.Reachable.refl r, SimpleGraph.dist_self⟩
  have h1 : 1 ≤ (bfsLayerFinset G r 0).card := Finset.one_le_card.mpr ⟨r, hmem⟩
  exact h1.trans (card_bfsLayerFinset_le_bfsWidth G r 0)

/-- Every vertex degree is at most `bfsWidth G` (neighbors of `v` lie in BFS layer 1 from `v`). -/
theorem degree_le_bfsWidth (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ bfsWidth G := by
  have hsub : G.neighborFinset v ⊆ bfsLayerFinset G v 1 := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rw [mem_bfsLayerFinset_iff]
    exact ⟨hu.reachable, SimpleGraph.dist_eq_one_iff_adj.mpr hu⟩
  calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree (v := v)).symm
    _ ≤ (bfsLayerFinset G v 1).card := Finset.card_le_card hsub
    _ ≤ bfsWidth G := card_bfsLayerFinset_le_bfsWidth G v 1

/-- **Lemma 1** (`main.tex:332-335`): For any finite simple graph `G`, its maximum degree satisfies
`Δ(G) ≤ 3 * bfsw(G) - 1`, and its edge count satisfies `2 * |E| ≤ (3 * bfsw(G) - 1) * |V|`,
equivalently `(|E| : ℝ) ≤ (3 * bfsw(G) - 1) * |V| / 2`. -/
theorem lemma_maxDegree_and_edgeCount_bfsWidth (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ 3 * bfsWidth G - 1 ∧
    2 * G.edgeFinset.card ≤ (3 * bfsWidth G - 1) * Fintype.card V ∧
    (G.edgeFinset.card : ℝ) ≤ (3 * (bfsWidth G : ℝ) - 1) * (Fintype.card V : ℝ) / 2 := by
  by_cases hV : IsEmpty V
  · have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hdeg : G.maxDegree = 0 := SimpleGraph.maxDegree_of_subsingleton G
    have hedges : G.edgeFinset.card = 0 := by
      have : IsEmpty (Sym2 V) := inferInstance
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [hcard, hdeg, hedges]
    simp
  · rw [not_isEmpty_iff] at hV
    have hb : 1 ≤ bfsWidth G := one_le_bfsWidth G
    have hdeg_all : ∀ v : V, G.degree v ≤ 3 * bfsWidth G - 1 := fun v ↦ by
      have := degree_le_bfsWidth G v
      omega
    have hmax : G.maxDegree ≤ 3 * bfsWidth G - 1 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le G _ hdeg_all
    have hedge_nat : 2 * G.edgeFinset.card ≤ (3 * bfsWidth G - 1) * Fintype.card V := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      calc ∑ v : V, G.degree v ≤ ∑ _v : V, (3 * bfsWidth G - 1) :=
            Finset.sum_le_sum (fun v _ ↦ hdeg_all v)
        _ = (3 * bfsWidth G - 1) * Fintype.card V := by simp [mul_comm]
    have hedge_real :
        (G.edgeFinset.card : ℝ) ≤ (3 * (bfsWidth G : ℝ) - 1) * (Fintype.card V : ℝ) / 2 := by
      have hcast : (2 * G.edgeFinset.card : ℝ) ≤
          ((3 * bfsWidth G - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
        exact_mod_cast hedge_nat
      have hsub : ((3 * bfsWidth G - 1 : ℕ) : ℝ) = 3 * (bfsWidth G : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [hsub] at hcast
      linarith
    exact ⟨hmax, hedge_nat, hedge_real⟩

end BFSWidth

end Papers.arxiv_2607_06968
