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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2607_26496.Defs
public import Papers.arxiv_2607_26496.EdgeList
public import Papers.arxiv_2607_26496.WaterSweep
import Mathlib.Tactic.Linarith

/-!
# Tile Peak Classification, Outside-Peak Sufficiency, and Weighted Tile Tree (Section IV)

This module formalizes Section IV of Dumitrescu and Diac, *An Efficient Algorithm for Computing
Mountain Prominence in Almost Linear Time* (`arXiv:2607.26496`,
`main.tex`):

- **Section IV.A (`TileEmbedding`, `waterSweep_tile_inside_exact`,
  `waterSweep_tile_outside_upper_bound`)**: peak classification into inside and outside peaks when
  applying the water sweep inside a single tile embedded in a larger surface separated by the tile
  boundary `B`.
- **Section IV.B (`outside_peaks_sufficient`)**: proof of sufficiency of outside peaks — inside
  peaks can be discarded without changing the key col or prominence of outside peaks or peaks in
  other tiles.
- **Section IV.C (`tileTreeGraph`, `tileTree_isTree`, `tileTree_minimax_colHeight`,
  `tileTree_colHeight_eq`, `tileTree_interior_nodes_are_peaks`)**: the saved weighted graph on
  boundary areas and outside peaks is a tree (`SimpleGraph.IsTree`), the minimum edge weight on
  the unique path between any two distinct tree nodes equals their exact tile `colHeight`, and on
  a plateau graph every interior tree node is a genuine peak (`IsPeak`).
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal

/-- **Section IV.A Tile Embedding Specification**: an order-preserving embedding `emb : Fin n ↪o V`
of a tile `(toSimpleGraph es, h, maxEdgeWeight es)` with boundary mask `B : Fin n → Bool` into a
larger global elevation surface `(G_glob, h_glob, w_glob)` such that `B` separates the interior of
the tile from the exterior `V \ range emb`. -/
structure TileEmbedding {n : ℕ} {V : Type*} [LinearOrder V]
    (es : List (WeightedEdge n ℤ)) (h : Fin n → ℤ) (B : Fin n → Bool)
    (G_glob : SimpleGraph V) (h_glob : V → ℤ) (w_glob : Sym2 V → ℤ) where
  /-- Order-preserving vertex embedding (preserving the tie-breaking order on vertices). -/
  emb : Fin n ↪o V
  /-- Tile elevations agree with global elevations. -/
  height_eq : ∀ x, h_glob (emb x) = h x
  /-- Every tile edge exists in `G_glob` with at least its tile weight. -/
  edge_le : ∀ ⦃x y : Fin n⦄, (toSimpleGraph es).Adj x y →
    G_glob.Adj (emb x) (emb y) ∧ maxEdgeWeight es s(x, y) ≤ w_glob s(emb x, emb y)
  /-- Boundary separation: every global edge incident to an interior tile vertex (`B x = false`)
  leads to another tile vertex `emb y` with matching tile edge and weight at most the tile weight.
  -/
  interior_edge : ∀ ⦃x : Fin n⦄ ⦃z : V⦄, B x = false → G_glob.Adj (emb x) z →
    ∃ y : Fin n, z = emb y ∧ (toSimpleGraph es).Adj x y ∧
      w_glob s(emb x, emb y) ≤ maxEdgeWeight es s(x, y)

/-- Lift superlevel reachability across a `TileEmbedding`. -/
private theorem TileEmbedding.superlevelReach_lift {n : ℕ} {V : Type*} [LinearOrder V]
    {es : List (WeightedEdge n ℤ)} {h : Fin n → ℤ} {B : Fin n → Bool}
    {G_glob : SimpleGraph V} {h_glob : V → ℤ} {w_glob : Sym2 V → ℤ}
    (hb : EdgeListHeightBounded h es) (hb_glob : HeightBounded G_glob h_glob w_glob)
    (tile : TileEmbedding es h B G_glob h_glob w_glob) {t : ℤ} {a b : Fin n}
    (hsr : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t a b) :
    SuperlevelReach G_glob h_glob w_glob t (tile.emb a) (tile.emb b) := by
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb)] at hsr
  rw [superlevelReach_iff_thresholdReachable hb_glob, tile.height_eq, tile.height_eq]
  refine ⟨hsr.1, hsr.2.1, ?_⟩
  obtain ⟨q⟩ := hsr.2.2
  clear hsr
  induction q with
  | nil => exact Reachable.refl _
  | @cons u v z hadj _ ih =>
    rw [thresholdGraph_adj_iff] at hadj
    obtain ⟨hga, hgw⟩ := tile.edge_le hadj.1
    have hadj' : (thresholdGraph G_glob w_glob t).Adj (tile.emb u) (tile.emb v) :=
      (thresholdGraph_adj_iff _ _ _ _ _).mpr ⟨hga, hadj.2.trans hgw⟩
    exact hadj'.reachable.trans ih

/-- A `TileEmbedding` preserves and reflects `DomLt`. -/
private theorem TileEmbedding.domLt_iff {n : ℕ} {V : Type*} [LinearOrder V]
    {es : List (WeightedEdge n ℤ)} {h : Fin n → ℤ} {B : Fin n → Bool}
    {G_glob : SimpleGraph V} {h_glob : V → ℤ} {w_glob : Sym2 V → ℤ}
    (tile : TileEmbedding es h B G_glob h_glob w_glob) (a b : Fin n) :
    DomLt h a b ↔ DomLt h_glob (tile.emb a) (tile.emb b) := by
  constructor
  · rintro (hlt | ⟨heq, hab⟩)
    · exact Or.inl (by rw [tile.height_eq, tile.height_eq]; exact hlt)
    · exact Or.inr ⟨by rw [tile.height_eq, tile.height_eq, heq], tile.emb.lt_iff_lt.mpr hab⟩
  · rintro (hlt | ⟨heq, hab⟩)
    · exact Or.inl (by rw [tile.height_eq, tile.height_eq] at hlt; exact hlt)
    · exact Or.inr ⟨by rw [tile.height_eq, tile.height_eq] at heq; exact heq,
        tile.emb.lt_iff_lt.mp hab⟩

/-- Helper: combined height-boundedness, sortedness, graph, and weight properties of
`sortEdgesDesc es`. -/
private theorem sortedDesc_spec {n : ℕ} {h : Fin n → ℤ} {es : List (WeightedEdge n ℤ)}
    (hb : EdgeListHeightBounded h es) :
    EdgeListHeightBounded h (sortEdgesDesc es) ∧
      (sortEdgesDesc es).Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) ∧
      toSimpleGraph (sortEdgesDesc es) = toSimpleGraph es ∧
      maxEdgeWeight (sortEdgesDesc es) = maxEdgeWeight es :=
  ⟨fun e he ↦ hb e ((sortEdgesDesc_perm es).subset he), sortEdgesDesc_pairwise es,
    toSimpleGraph_sortEdgesDesc es, maxEdgeWeight_sortEdgesDesc es⟩

/-- Helper: splitting `sortEdgesDesc es` at threshold `t` yields prefix `pref` and suffix `suff`
such that `waterSweepRun h B pref` satisfies `SweepInv` and `toSimpleGraph pref` is the exact
threshold graph of `sortEdgesDesc es` at `t`. -/
private theorem split_threshold_sweepInv {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es) (t : ℤ) :
    ∃ pref suff,
      sortEdgesDesc es = pref ++ suff ∧
      (∀ e ∈ pref, t ≤ e.weight) ∧
      toSimpleGraph pref =
        thresholdGraph (toSimpleGraph (sortEdgesDesc es)) (maxEdgeWeight (sortEdgesDesc es)) t ∧
      SweepInv h B pref (waterSweepRun h B pref) := by
  obtain ⟨hb_s, hsort_s, _, _⟩ := sortedDesc_spec hb
  obtain ⟨pref, suff, hsplit, hfilt, hpref_ge, _⟩ := split_sorted_at_threshold hsort_s t
  have hb_pref : EdgeListHeightBounded h pref := fun f hf ↦
    hb_s f (by rw [hsplit]; exact List.mem_append_left _ hf)
  have hsort_pref : pref.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := by
    rw [hsplit] at hsort_s
    exact (List.pairwise_append.mp hsort_s).1
  refine ⟨pref, suff, hsplit, hpref_ge, ?_, sweepInv_waterSweepRun h B pref hb_pref hsort_pref⟩
  rw [hfilt]
  exact toSimpleGraph_filter_ge_eq_thresholdGraph (sortEdgesDesc es) t

/-- **Section IV.A Cases (i) & (iii.1) — Inside Peak Exactness**:
Every inside peak `x` finalized by `waterSweep h B es` at saddle height `s` has its **exact**
global key col `s` and **exact** global prominence `h x - s` in any connected larger surface
`(G_glob, h_glob, w_glob)` separated by `B`. -/
theorem waterSweep_tile_inside_exact {n : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {es : List (WeightedEdge n ℤ)} {h : Fin n → ℤ} {B : Fin n → Bool}
    {G_glob : SimpleGraph V} {h_glob : V → ℤ} {w_glob : Sym2 V → ℤ}
    (hb : EdgeListHeightBounded h es)
    (hb_glob : HeightBounded G_glob h_glob w_glob)
    (hconn_glob : G_glob.Connected)
    (tile : TileEmbedding es h B G_glob h_glob w_glob)
    {x : Fin n} {s : ℤ} (hfin : (waterSweep h B es).finalized x = some s) :
    keyCol G_glob h_glob w_glob hconn_glob (tile.emb x) = s ∧
      prominence G_glob h_glob w_glob hconn_glob (tile.emb x) = h x - s := by
  have hb_s : EdgeListHeightBounded h (sortEdgesDesc es) :=
    fun e he ↦ hb e ((sortEdgesDesc_perm es).subset he)
  rw [waterSweep_eq_waterSweepRun] at hfin
  have hspec := waterSweepRun_finalized_spec hb_s (sortEdgesDesc_pairwise es) hfin
  rw [toSimpleGraph_sortEdgesDesc, maxEdgeWeight_sortEdgesDesc] at hspec
  have hdom_lift : ∀ a b, DomLt h a b ↔ DomLt h_glob (tile.emb a) (tile.emb b) :=
    tile.domLt_iff
  obtain ⟨y, hxy, hsry⟩ := hspec.1
  have hhigher_glob : ∃ z, DomLt h_glob (tile.emb x) z :=
    ⟨tile.emb y, (hdom_lift x y).mp hxy⟩
  have hkc : keyCol G_glob h_glob w_glob hconn_glob (tile.emb x) = s := by
    apply le_antisymm
    · by_contra hgt
      have hst : s < keyCol G_glob h_glob w_glob hconn_glob (tile.emb x) := not_le.mp hgt
      set t := keyCol G_glob h_glob w_glob hconn_glob (tile.emb x)
      obtain ⟨z, hxz, hrz⟩ :=
        (le_keyCol_iff G_glob h_glob w_glob hconn_glob hhigher_glob t).mp le_rfl
      rw [superlevelReach_iff_thresholdReachable hb_glob] at hrz
      obtain ⟨q⟩ := hrz.2.2
      suffices ∀ {a c : V} (p : (thresholdGraph G_glob w_glob t).Walk a c),
          (∃ u : Fin n, a = tile.emb u ∧
            SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x u) →
          ∃ v : Fin n, c = tile.emb v ∧
            SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x v by
        obtain ⟨u, rfl, hru⟩ := this q
          ⟨x, rfl, superlevelReach_refl _ _ _ (tile.height_eq x ▸ hrz.1)⟩
        exact hspec.2.1 t hst u hru ((hdom_lift x u).mpr hxz)
      intro a c p
      induction p with
      | nil => exact id
      | @cons a b c hadj r ih =>
        rintro ⟨u, rfl, hru⟩
        have hBu : B u = false := by
          by_contra hBu
          exact hspec.2.2 t hst u (Bool.eq_true_of_not_eq_false hBu) hru
        rw [thresholdGraph_adj_iff] at hadj
        obtain ⟨v, rfl, hadj_uv, hw_uv⟩ := tile.interior_edge hBu hadj.1
        have htw : t ≤ maxEdgeWeight es s(u, v) := hadj.2.trans hw_uv
        have hsr_uv : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t u v := by
          rw [superlevelReach_iff]
          refine ⟨Walk.cons hadj_uv Walk.nil, ?_⟩
          rw [walkMinWeight_cons, walkMinWeight_nil, le_min_iff]
          exact ⟨htw, htw.trans ((heightBounded_maxEdgeWeight hb).le_right hadj_uv)⟩
        exact ih ⟨v, rfl, hru.trans (heightBounded_maxEdgeWeight hb) hsr_uv⟩
    · rw [le_keyCol_iff G_glob h_glob w_glob hconn_glob hhigher_glob]
      exact ⟨tile.emb y, (hdom_lift x y).mp hxy, tile.superlevelReach_lift hb hb_glob hsry⟩
  exact ⟨hkc, by rw [prominence_eq, tile.height_eq, hkc]⟩

/-- **Section IV.A Cases (ii) & (iii.2) — Provisional Tile Prominence Upper Bound**:
For any vertex `x` inside a connected tile embedded in a larger connected global surface, whenever
`x` has a higher vertex inside the tile, the provisional tile-only prominence is an upper bound on
its true global prominence. -/
theorem waterSweep_tile_outside_upper_bound {n : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {es : List (WeightedEdge n ℤ)} {h : Fin n → ℤ} {B : Fin n → Bool}
    {G_glob : SimpleGraph V} {h_glob : V → ℤ} {w_glob : Sym2 V → ℤ}
    (hb : EdgeListHeightBounded h es)
    (hb_glob : HeightBounded G_glob h_glob w_glob)
    (hconn_tile : (toSimpleGraph es).Connected)
    (hconn_glob : G_glob.Connected)
    (tile : TileEmbedding es h B G_glob h_glob w_glob)
    {x : Fin n} (hhigher : ∃ y : Fin n, DomLt h x y) :
    prominence G_glob h_glob w_glob hconn_glob (tile.emb x) ≤
      prominence (toSimpleGraph es) h (maxEdgeWeight es) hconn_tile x := by
  have hdom_lift : ∀ a b, DomLt h a b ↔ DomLt h_glob (tile.emb a) (tile.emb b) :=
    tile.domLt_iff
  obtain ⟨y0, hy0⟩ := hhigher
  have hhigher_glob : ∃ z, DomLt h_glob (tile.emb x) z := ⟨tile.emb y0, (hdom_lift x y0).mp hy0⟩
  have hkc_le : keyCol (toSimpleGraph es) h (maxEdgeWeight es) hconn_tile x ≤
      keyCol G_glob h_glob w_glob hconn_glob (tile.emb x) := by
    rw [le_keyCol_iff G_glob h_glob w_glob hconn_glob hhigher_glob]
    obtain ⟨y, hy, hsr⟩ :=
      (le_keyCol_iff (toSimpleGraph es) h (maxEdgeWeight es) hconn_tile ⟨y0, hy0⟩ _).mp le_rfl
    exact ⟨tile.emb y, (hdom_lift x y).mp hy, tile.superlevelReach_lift hb hb_glob hsr⟩
  rw [prominence_eq, prominence_eq, tile.height_eq]
  omega

/-- **Section IV.B — Sufficiency of Outside Peaks**:
For any non-tree (inside) vertex `x` (`(waterSweep h B es).treeNode x = false`) and any boundary
vertex `b` (`B b = true`) reachable from `x`, there exists a tree node `y` (an outside peak or
boundary vertex, `(waterSweep h B es).treeNode y = true`) strictly dominating `x` (`DomLt h x y`)
with `colHeight x b ≤ colHeight y b`. Consequently, inside peaks can be discarded without affecting
the prominence of any outside peak or any peak in another tile. -/
theorem outside_peaks_sufficient {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    {x b : Fin n} (hx : (waterSweep h B es).treeNode x = false) (hbB : B b = true)
    (hreach : (toSimpleGraph es).Reachable x b) :
    ∃ y : Fin n, (waterSweep h B es).treeNode y = true ∧ DomLt h x y ∧
      ∃ hyb : (toSimpleGraph es).Reachable y b,
        colHeight (toSimpleGraph es) h (maxEdgeWeight es) x b hreach ≤
          colHeight (toSimpleGraph es) h (maxEdgeWeight es) y b hyb := by
  obtain ⟨hb_s, _, hG, hW⟩ := sortedDesc_spec hb
  let t := colHeight (toSimpleGraph es) h (maxEdgeWeight es) x b hreach
  obtain ⟨pref, suff, hsplit, _, hpref_graph, inv_pref⟩ := split_threshold_sweepInv h B es hb t
  set esS := sortEdgesDesc es
  have hsr_xb : SuperlevelReach (toSimpleGraph esS) h (maxEdgeWeight esS) t x b := by
    rw [hG, hW]
    exact (le_colHeight_iff (toSimpleGraph es) h (maxEdgeWeight es) hreach t).mp le_rfl
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_s)] at hsr_xb
  have hrel_xb : (waterSweepRun h B pref).part.rel x b = true := by
    rw [inv_pref.part_eq, rel_edgePartition_iff_reachable, hpref_graph]
    exact hsr_xb.2.2
  have htb_x : (waterSweepRun h B pref).touchesB x = true :=
    (inv_pref.touchesB_iff x).mpr ⟨b, hrel_xb, hbB⟩
  let y := (waterSweepRun h B pref).dom x
  have hty_pref : (waterSweepRun h B pref).treeNode y = true :=
    inv_pref.dom_treeNode_of_touchesB x htb_x
  have hty_final : (waterSweep h B es).treeNode y = true := by
    rw [waterSweep_eq_waterSweepRun]
    change (waterSweepRun h B esS).treeNode y = true
    rw [hsplit, waterSweepRun_append]
    exact foldl_sweepStep_treeNode_mono h suff _ hty_pref
  have hxy_ne : x ≠ y := by
    intro heq
    rw [heq, hty_final] at hx
    cases hx
  have hxy_lt : DomLt h x y := by
    rcases inv_pref.dom_max x x ((waterSweepRun h B pref).part.refl x) with heq | hlt
    · exact absurd heq hxy_ne
    · exact hlt
  have hrel_yb : (waterSweepRun h B pref).part.rel y b = true :=
    (waterSweepRun h B pref).part.trans ((waterSweepRun h B pref).part.symm (inv_pref.dom_rel x))
      hrel_xb
  have hreach_yb_pref :
      (thresholdGraph (toSimpleGraph esS) (maxEdgeWeight esS) t).Reachable y b := by
    rw [← hpref_graph, ← rel_edgePartition_iff_reachable, ← inv_pref.part_eq]
    exact hrel_yb
  have hreach_yb : (toSimpleGraph es).Reachable y b := by
    rw [← hG]
    exact hreach_yb_pref.mono (fun _ _ hadj ↦ ((thresholdGraph_adj_iff _ _ _ _ _).mp hadj).1)
  have hty_le_hy : t ≤ h y := hsr_xb.1.trans hxy_lt.height_le
  have hsr_yb : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t y b := by
    rw [← hG, ← hW, superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_s)]
    exact ⟨hty_le_hy, hsr_xb.2.1, hreach_yb_pref⟩
  exact ⟨y, hty_final, hxy_lt, hreach_yb,
    (le_colHeight_iff (toSimpleGraph es) h (maxEdgeWeight es) hreach_yb t).mpr hsr_yb⟩

/-- Generalized Section IV.B sufficiency for any target tree node `w` (boundary vertex or outside
peak) and any superlevel threshold `t`: if a non-tree vertex `x` is superlevel-reachable from `w`
at threshold `t`, then some tree node `y` strictly dominates `x` and is also superlevel-reachable
from `w` at threshold `t`. -/
theorem outside_peaks_sufficient_node {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    {x w : Fin n} (hx : (waterSweep h B es).treeNode x = false)
    (hw : (waterSweep h B es).treeNode w = true) {t : ℤ}
    (hsr : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x w) :
    ∃ y : Fin n, (waterSweep h B es).treeNode y = true ∧ DomLt h x y ∧
      SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t y w := by
  obtain ⟨hb_s, hsort_s, hG, hW⟩ := sortedDesc_spec hb
  have inv_final := sweepInv_waterSweep h B es hb
  obtain ⟨pref, suff, hsplit, _, hpref_graph, inv_pref⟩ := split_threshold_sweepInv h B es hb t
  set esS := sortEdgesDesc es
  let st_pref := waterSweepRun h B pref
  have hsr' : SuperlevelReach (toSimpleGraph esS) h (maxEdgeWeight esS) t x w := by
    rwa [hG, hW]
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_s)] at hsr'
  have hrel_xw : st_pref.part.rel x w = true := by
    rw [inv_pref.part_eq, rel_edgePartition_iff_reachable, hpref_graph]
    exact hsr'.2.2
  by_cases htb : st_pref.touchesB x = true
  · let y := st_pref.dom x
    have hty_pref : st_pref.treeNode y = true := inv_pref.dom_treeNode_of_touchesB x htb
    have hty_final : (waterSweep h B es).treeNode y = true := by
      rw [waterSweep_eq_waterSweepRun]
      change (waterSweepRun h B esS).treeNode y = true
      rw [hsplit, waterSweepRun_append]
      exact foldl_sweepStep_treeNode_mono h suff _ hty_pref
    have hxy_ne : x ≠ y := fun heq ↦ by rw [heq, hty_final] at hx; cases hx
    have hxy_lt : DomLt h x y := by
      rcases inv_pref.dom_max x x (st_pref.part.refl x) with heq | hlt
      · exact absurd heq hxy_ne
      · exact hlt
    have hrel_yw : st_pref.part.rel y w = true :=
      st_pref.part.trans (st_pref.part.symm (inv_pref.dom_rel x)) hrel_xw
    have hreach_yw : (thresholdGraph (toSimpleGraph esS) (maxEdgeWeight esS) t).Reachable y w := by
      rw [← hpref_graph, ← rel_edgePartition_iff_reachable, ← inv_pref.part_eq]
      exact hrel_yw
    refine ⟨y, hty_final, hxy_lt, ?_⟩
    rw [← hG, ← hW, superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_s)]
    exact ⟨hsr'.1.trans hxy_lt.height_le, hsr'.2.1, hreach_yw⟩
  · have htb_f : st_pref.touchesB x = false := Bool.eq_false_iff.mpr htb
    have htb_w : st_pref.touchesB w = false :=
      (inv_pref.touchesB_eq_of_rel hrel_xw).symm.trans htb_f
    have hw_not_fin : st_pref.finalized w = none := by
      cases hf : st_pref.finalized w with
      | none => rfl
      | some s =>
        exfalso
        have hf_final : (waterSweep h B es).finalized w = some s := by
          rw [waterSweep_eq_waterSweepRun]
          change (waterSweepRun h B esS).finalized w = some s
          rw [hsplit]
          exact foldl_sweepStep_finalized_mono (hsplit ▸ hb_s) (hsplit ▸ hsort_s) hf
        have hnone := inv_final.treeNode_not_finalized w hw
        rw [hf_final] at hnone
        cases hnone
    have hw_dom : w = st_pref.dom w := by
      rcases inv_pref.not_finalized_imp w hw_not_fin with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact h1
      · rw [htb_w] at h2; cases h2
    have hxw_ne : x ≠ w := fun heq ↦ by rw [heq, hw] at hx; cases hx
    have hxw_lt : DomLt h x w := by
      rcases inv_pref.dom_max w x (st_pref.part.symm hrel_xw) with heq | hlt
      · exact absurd (heq.trans hw_dom.symm) hxw_ne
      · exact hw_dom ▸ hlt
    exact ⟨w, hw, hxw_lt, superlevelReach_refl _ _ _ hsr'.2.1⟩

/-- The induced graph of the saved weighted tree on its active node set
`{v : Fin n // st.treeNode v = true}` (Section IV.C). -/
@[expose] def tileTreeGraph {n : ℕ} (st : SweepState n) :
    SimpleGraph {v : Fin n // st.treeNode v = true} :=
  (toSimpleGraph st.treeEdges).induce {v : Fin n | st.treeNode v = true}

/-- **Section IV.C — Tree Structure**:
When the tile graph is connected and has at least one boundary vertex, the saved graph
`tileTreeGraph (waterSweep h B es)` on boundary nodes and outside peaks is a tree
(`SimpleGraph.IsTree`). -/
theorem tileTree_isTree {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    (hconn : (toSimpleGraph es).Connected) (hb_ne : ∃ b, B b = true) :
    (tileTreeGraph (waterSweep h B es)).IsTree := by
  let st := waterSweep h B es
  have inv := sweepInv_waterSweep h B es hb
  have hG : toSimpleGraph (sortEdgesDesc es) = toSimpleGraph es := toSimpleGraph_sortEdgesDesc es
  obtain ⟨b₀, hb₀⟩ := hb_ne
  have : Nonempty {v : Fin n // st.treeNode v = true} :=
    ⟨⟨b₀, inv.boundary_treeNode b₀ hb₀⟩⟩
  have hconn_tree : (tileTreeGraph st).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hrel_uv : st.part.rel u.1 v.1 = true := by
      rw [inv.part_eq, rel_edgePartition_iff_reachable, hG]
      exact hconn u.1 v.1
    obtain ⟨p⟩ := (inv.treeEdges_conn u.1 v.1 u.2 v.2).mpr hrel_uv
    suffices ∀ {a c : Fin n} (q : (toSimpleGraph st.treeEdges).Walk a c)
        (ha : st.treeNode a = true) (hc : st.treeNode c = true),
        (tileTreeGraph st).Reachable ⟨a, ha⟩ ⟨c, hc⟩ by
      exact this p u.2 v.2
    intro a c q
    induction q with
    | nil => intro ha hc; exact Reachable.refl _
    | @cons x y z hxy r ih =>
      intro hx hz
      have hy : st.treeNode y = true := by
        have hm := ((toSimpleGraph_adj st.treeEdges x y).mp hxy).1
        rw [List.mem_map] at hm
        obtain ⟨f, hf, hfs⟩ := hm
        have hfv := inv.treeEdges_valid f hf
        rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
        rcases hfs with ⟨_, hfy⟩ | ⟨hfx, _⟩
        · exact hfy ▸ hfv.2.1
        · exact hfx ▸ hfv.1
      have hxy' : (tileTreeGraph st).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact hxy'.reachable.trans (ih hy hz)
  have hacyc_full : (toSimpleGraph st.treeEdges).IsAcyclic :=
    ((isAcyclic_iff_toSimpleGraph st.treeEdges).mp inv.treeEdges_acyclic).1
  have hacyc_tree : (tileTreeGraph st).IsAcyclic := by
    intro v c hc
    let emb := Embedding.induce (G := toSimpleGraph st.treeEdges) {x : Fin n | st.treeNode x = true}
    exact hacyc_full (c.map emb.toHom) (hc.map emb.injective)
  exact ⟨hconn_tree, hacyc_tree⟩

/-- **Section IV.C — Exact Minimax Path Property (line 187)**:
For any two distinct tree nodes `u ≠ v` in `tileTreeGraph (waterSweep h B es)`, the minimum edge
weight along the **unique simple path** `p` between `u` and `v` in the saved tree equals the exact
tile col height `colHeight (toSimpleGraph es) h (maxEdgeWeight es) u v`. -/
theorem tileTree_minimax_colHeight {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    (hconn : (toSimpleGraph es).Connected) (hb_ne : ∃ b, B b = true)
    (u v : {x : Fin n // (waterSweep h B es).treeNode x = true}) (huv : u ≠ v)
    (p : (tileTreeGraph (waterSweep h B es)).Walk u v) (hp : p.IsPath) :
    walkMinWeight (fun x ↦ h x.1)
        (fun e ↦ maxEdgeWeight (waterSweep h B es).treeEdges (Sym2.map Subtype.val e)) p =
      colHeight (toSimpleGraph es) h (maxEdgeWeight es) u.1 v.1 (hconn u.1 v.1) := by
  let st := waterSweep h B es
  obtain ⟨hb_s, hsort_s, hG, hW⟩ := sortedDesc_spec hb
  set esS := sortEdgesDesc es
  have inv := sweepInv_waterSweep h B es hb
  have hTree := tileTree_isTree h B es hb hconn hb_ne
  have hb_te : EdgeListHeightBounded h st.treeEdges := fun f hf ↦ (inv.treeEdges_valid f hf).2.2.2.1
  have hb_ind : HeightBounded (tileTreeGraph st) (fun x ↦ h x.1)
      (fun e ↦ maxEdgeWeight st.treeEdges (Sym2.map Subtype.val e)) := by
    rw [heightBounded_iff]
    intro a b hab
    exact (heightBounded_iff _ _ _).mp (heightBounded_maxEdgeWeight hb_te) hab
  apply le_antisymm
  · rw [le_colHeight_iff]
    let m := walkMinWeight (fun x ↦ h x.1)
      (fun e ↦ maxEdgeWeight st.treeEdges (Sym2.map Subtype.val e)) p
    have hmem := (le_walkMinWeight_iff hb_ind p m).mp le_rfl
    have hstep : ∀ {a b : {x : Fin n // st.treeNode x = true}}
        (q : (tileTreeGraph st).Walk a b),
        (∀ e ∈ q.edges, m ≤ maxEdgeWeight st.treeEdges (Sym2.map Subtype.val e)) →
        m ≤ h a.1 →
        SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) m a.1 b.1 := by
      intro a b q
      induction q with
      | nil => intro _ ha; exact superlevelReach_refl _ _ _ ha
      | @cons x y z hxy r ih =>
        intro hedges hx
        have hm_xy : m ≤ maxEdgeWeight st.treeEdges s(x.1, y.1) :=
          hedges s(x, y) List.mem_cons_self
        have hadj_xy : (toSimpleGraph st.treeEdges).Adj x.1 y.1 := hxy
        obtain ⟨f, hf, hfs, hfw⟩ := exists_mem_eq_maxEdgeWeight hadj_xy
        have hfv := inv.treeEdges_valid f hf
        have hsr_f : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) f.weight f.u f.v := by
          rw [← hG, ← hW]; exact hfv.2.2.2.2
        have hsr_xy : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) m x.1 y.1 := by
          have hmf : m ≤ f.weight := hfw ▸ hm_xy
          rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
          rcases hfs with ⟨hfu, hfv'⟩ | ⟨hfu, hfv'⟩
          · rw [← hfu, ← hfv']; exact hsr_f.mono hmf
          · rw [← hfu, ← hfv']; exact (hsr_f.symm (heightBounded_maxEdgeWeight hb)).mono hmf
        have hmy : m ≤ h y.1 :=
          ((superlevelReach_iff_thresholdReachable
            (heightBounded_maxEdgeWeight hb) m x.1 y.1).mp hsr_xy).2.1
        exact hsr_xy.trans (heightBounded_maxEdgeWeight hb)
          (ih (fun e he ↦ hedges e (List.mem_cons_of_mem _ he)) hmy)
    exact hstep p hmem.2.2 hmem.1
  · let t := colHeight (toSimpleGraph es) h (maxEdgeWeight es) u.1 v.1 (hconn u.1 v.1)
    obtain ⟨pref, suff, hsplit, hpref_ge, hpref_graph, inv_pref⟩ :=
      split_threshold_sweepInv h B es hb t
    change esS = pref ++ suff at hsplit
    let st_pref := waterSweepRun h B pref
    have hsr_uv : SuperlevelReach (toSimpleGraph esS) h (maxEdgeWeight esS) t u.1 v.1 := by
      rw [hG, hW]
      exact (le_colHeight_iff (toSimpleGraph es) h (maxEdgeWeight es) (hconn u.1 v.1) t).mp le_rfl
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_s)] at hsr_uv
    have hrel_uv : st_pref.part.rel u.1 v.1 = true := by
      rw [inv_pref.part_eq, rel_edgePartition_iff_reachable, hpref_graph]
      exact hsr_uv.2.2
    have hnot_fin_pref : ∀ x : Fin n, st.treeNode x = true → st_pref.finalized x = none := by
      intro x hx
      cases hf : st_pref.finalized x with
      | none => rfl
      | some s =>
        exfalso
        have hf_final : st.finalized x = some s := by
          dsimp only [st]
          rw [waterSweep_eq_waterSweepRun]
          change (waterSweepRun h B esS).finalized x = some s
          rw [hsplit]
          exact foldl_sweepStep_finalized_mono (hsplit ▸ hb_s) (hsplit ▸ hsort_s) hf
        have hnone := inv.treeNode_not_finalized x hx
        rw [hf_final] at hnone
        cases hnone
    have htb_u : st_pref.touchesB u.1 = true := by
      by_contra htb
      have htb_f : st_pref.touchesB u.1 = false := Bool.eq_false_iff.mpr htb
      have htb_v : st_pref.touchesB v.1 = false :=
        (inv_pref.touchesB_eq_of_rel hrel_uv).symm.trans htb_f
      have hu_eq : u.1 = st_pref.dom u.1 := by
        rcases inv_pref.not_finalized_imp u.1 (hnot_fin_pref u.1 u.2) with ⟨_, h1⟩ | ⟨h2, _⟩
        · exact h1
        · rw [htb_f] at h2; cases h2
      have hv_eq : v.1 = st_pref.dom v.1 := by
        rcases inv_pref.not_finalized_imp v.1 (hnot_fin_pref v.1 v.2) with ⟨_, h1⟩ | ⟨h2, _⟩
        · exact h1
        · rw [htb_v] at h2; cases h2
      have heq : u.1 = v.1 := hu_eq.trans ((inv_pref.dom_eq_of_rel hrel_uv).trans hv_eq.symm)
      exact huv (Subtype.ext heq)
    have htb_v : st_pref.touchesB v.1 = true :=
      (inv_pref.touchesB_eq_of_rel hrel_uv).symm.trans htb_u
    have hu_pref : st_pref.treeNode u.1 = true := by
      rcases inv_pref.not_finalized_imp u.1 (hnot_fin_pref u.1 u.2) with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [htb_u] at h1; cases h1
      · exact h2
    have hv_pref : st_pref.treeNode v.1 = true := by
      rcases inv_pref.not_finalized_imp v.1 (hnot_fin_pref v.1 v.2) with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [htb_v] at h1; cases h1
      · exact h2
    have hte_sub : ∀ f ∈ st_pref.treeEdges, f ∈ st.treeEdges := by
      intro f hf
      dsimp only [st]
      rw [waterSweep_eq_waterSweepRun]
      change f ∈ (waterSweepRun h B esS).treeEdges
      rw [hsplit, waterSweepRun_append]
      exact foldl_sweepStep_treeEdges_subset h suff st_pref hf
    have hte_ge : ∀ f ∈ st_pref.treeEdges, t ≤ f.weight :=
      waterSweepRun_treeEdges_weight_ge h B pref t hpref_ge
    obtain ⟨q₀⟩ := (inv_pref.treeEdges_conn u.1 v.1 hu_pref hv_pref).mpr hrel_uv
    have hsub_walk : ∀ {a c : Fin n} (q : (toSimpleGraph st_pref.treeEdges).Walk a c)
        (ha : st.treeNode a = true) (hc : st.treeNode c = true),
        ∃ q' : (tileTreeGraph st).Walk ⟨a, ha⟩ ⟨c, hc⟩,
          ∀ e ∈ q'.edges, t ≤ maxEdgeWeight st.treeEdges (Sym2.map Subtype.val e) := by
      intro a c q
      induction q with
      | nil => intro ha hc; exact ⟨Walk.nil, fun _ h ↦ by cases h⟩
      | @cons x y z hxy r ih =>
        intro hx hz
        have hm := ((toSimpleGraph_adj st_pref.treeEdges x y).mp hxy).1
        rw [List.mem_map] at hm
        obtain ⟨f, hf, hfs⟩ := hm
        have hf_final : f ∈ st.treeEdges := hte_sub f hf
        have hfv := inv.treeEdges_valid f hf_final
        have hy : st.treeNode y = true := by
          rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
          rcases hfs with ⟨_, hfy⟩ | ⟨hfx, _⟩
          · exact hfy ▸ hfv.2.1
          · exact hfx ▸ hfv.1
        have hxy' : (tileTreeGraph st).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
          (toSimpleGraph_adj st.treeEdges x y).mpr ⟨List.mem_map.mpr ⟨f, hf_final, hfs⟩, hxy.ne⟩
        obtain ⟨r', hr'⟩ := ih hy hz
        refine ⟨Walk.cons hxy' r', fun e he ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · have hmap : Sym2.map Subtype.val
              (s(⟨x, hx⟩, ⟨y, hy⟩) : Sym2 {v // st.treeNode v = true}) = f.sym2 :=
            hfs.symm
          rw [hmap]
          exact (hte_ge f hf).trans (weight_le_maxEdgeWeight hf_final)
        · exact hr' e he'
    obtain ⟨q', hq'⟩ := hsub_walk q₀ u.2 v.2
    classical
    have huniq : (q'.toPath : (tileTreeGraph st).Walk u v) = p :=
      (hTree.existsUnique_path u v).unique q'.toPath.2 hp
    rw [le_walkMinWeight_iff_edges_of_ne hb_ind huv p t]
    intro e he
    rw [← huniq] at he
    exact hq' e (Walk.edges_toPath_subset_edges q' he)

/-- Corollary: on the ambient tree graph `toSimpleGraph (waterSweep h B es).treeEdges`, the
pairwise col height between any two tree nodes equals their exact tile col height. -/
theorem tileTree_colHeight_eq {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    (hconn : (toSimpleGraph es).Connected) (hb_ne : ∃ b, B b = true)
    {u v : Fin n} (hu : (waterSweep h B es).treeNode u = true)
    (hv : (waterSweep h B es).treeNode v = true) :
    ∃ hreach : (toSimpleGraph (waterSweep h B es).treeEdges).Reachable u v,
      colHeight (toSimpleGraph (waterSweep h B es).treeEdges) h
          (maxEdgeWeight (waterSweep h B es).treeEdges) u v hreach =
        colHeight (toSimpleGraph es) h (maxEdgeWeight es) u v (hconn u v) := by
  let st := waterSweep h B es
  have inv := sweepInv_waterSweep h B es hb
  have hG : toSimpleGraph (sortEdgesDesc es) = toSimpleGraph es := toSimpleGraph_sortEdgesDesc es
  have hreach : (toSimpleGraph st.treeEdges).Reachable u v := by
    rw [inv.treeEdges_conn u v hu hv, inv.part_eq, rel_edgePartition_iff_reachable, hG]
    exact hconn u v
  refine ⟨hreach, ?_⟩
  have hb_te : EdgeListHeightBounded h st.treeEdges := fun f hf ↦ (inv.treeEdges_valid f hf).2.2.2.1
  by_cases huv : u = v
  · subst huv
    rw [colHeight_self (heightBounded_maxEdgeWeight hb_te),
      colHeight_self (heightBounded_maxEdgeWeight hb)]
  · have hTree := tileTree_isTree h B es hb hconn hb_ne
    obtain ⟨p, hp, _⟩ := hTree.existsUnique_path ⟨u, hu⟩ ⟨v, hv⟩
    have hmin := tileTree_minimax_colHeight h B es hb hconn hb_ne ⟨u, hu⟩ ⟨v, hv⟩
      (fun heq ↦ huv (congrArg Subtype.val heq)) p hp
    apply le_antisymm
    · obtain ⟨q, hq⟩ := exists_walk_eq_colHeight (toSimpleGraph st.treeEdges) h
        (maxEdgeWeight st.treeEdges) hreach
      rw [← hq, le_colHeight_iff]
      let m := walkMinWeight h (maxEdgeWeight st.treeEdges) q
      have hmem := (le_walkMinWeight_iff (heightBounded_maxEdgeWeight hb_te) q m).mp le_rfl
      have hstep : ∀ {a b : Fin n} (r : (toSimpleGraph st.treeEdges).Walk a b),
          (∀ e ∈ r.edges, m ≤ maxEdgeWeight st.treeEdges e) → m ≤ h a →
          SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) m a b := by
        intro a b r
        induction r with
        | nil => intro _ ha; exact superlevelReach_refl _ _ _ ha
        | @cons x y z hxy r' ih =>
          intro hedges hx
          have hm_xy : m ≤ maxEdgeWeight st.treeEdges s(x, y) := hedges s(x, y) List.mem_cons_self
          obtain ⟨f, hf, hfs, hfw⟩ := exists_mem_eq_maxEdgeWeight hxy
          have hfv := inv.treeEdges_valid f hf
          have hsr_f :
              SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) f.weight f.u f.v := by
            rw [← hG, ← maxEdgeWeight_sortEdgesDesc es]; exact hfv.2.2.2.2
          have hsr_xy : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) m x y := by
            have hmf : m ≤ f.weight := hfw ▸ hm_xy
            rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
            rcases hfs with ⟨hfu, hfv'⟩ | ⟨hfu, hfv'⟩
            · rw [← hfu, ← hfv']; exact hsr_f.mono hmf
            · rw [← hfu, ← hfv']; exact (hsr_f.symm (heightBounded_maxEdgeWeight hb)).mono hmf
          have hmy : m ≤ h y :=
            ((superlevelReach_iff_thresholdReachable
              (heightBounded_maxEdgeWeight hb) m x y).mp hsr_xy).2.1
          exact hsr_xy.trans (heightBounded_maxEdgeWeight hb)
            (ih (fun e he ↦ hedges e (List.mem_cons_of_mem _ he)) hmy)
      exact hstep q hmem.2.2 hmem.1
    · rw [← hmin]
      have hwalk_lift : ∀ {a b : {x : Fin n // st.treeNode x = true}}
          (q : (tileTreeGraph st).Walk a b),
          ∃ q' : (toSimpleGraph st.treeEdges).Walk a.1 b.1,
            walkMinWeight h (maxEdgeWeight st.treeEdges) q' =
              walkMinWeight (fun x ↦ h x.1)
                (fun e ↦ maxEdgeWeight st.treeEdges (Sym2.map Subtype.val e)) q := by
        intro a b q
        induction q with
        | nil => exact ⟨Walk.nil, by simp only [walkMinWeight_nil]⟩
        | @cons x y z hxy r ih =>
          obtain ⟨r', hr'⟩ := ih
          have hxy' : (toSimpleGraph st.treeEdges).Adj x.1 y.1 := hxy
          refine ⟨Walk.cons hxy' r', ?_⟩
          rw [walkMinWeight_cons, walkMinWeight_cons, hr']
          rfl
      obtain ⟨p', hp'⟩ := hwalk_lift p
      rw [← hp']
      exact walkMinWeight_le_colHeight _ _ _ p'

/-- **Section IV.C — Interior Tree Nodes Are Peaks (line 178)**:
On a plateau graph (`∀ {u v}, (toSimpleGraph es).Adj u v → h u ≠ h v`) with surface edge weights
(`∀ e ∈ es, e.weight = min (h e.u) (h e.v)`), every non-boundary vertex included in the saved tree
(`st.treeNode x = true ∧ B x = false`) is a genuine peak (`IsPeak (toSimpleGraph es) h x`). -/
theorem tileTree_interior_nodes_are_peaks {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ))
    (hsurf : ∀ e ∈ es, e.weight = min (h e.u) (h e.v))
    (hsep : ∀ ⦃u v : Fin n⦄, (toSimpleGraph es).Adj u v → h u ≠ h v)
    {x : Fin n} (htn : (waterSweep h B es).treeNode x = true) (hBx : B x = false) :
    IsPeak (toSimpleGraph es) h x := by
  let esS := sortEdgesDesc es
  have hsurf_s : ∀ e ∈ esS, e.weight = min (h e.u) (h e.v) :=
    fun e he ↦ hsurf e ((sortEdgesDesc_perm es).subset he)
  have hb_s : EdgeListHeightBounded h esS := fun e he ↦ le_of_eq (hsurf_s e he)
  have hsort_s : esS.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := sortEdgesDesc_pairwise es
  have hG : toSimpleGraph esS = toSimpleGraph es := toSimpleGraph_sortEdgesDesc es
  have hexists_add : ∃ (pre : List (WeightedEdge n ℤ)) (e : WeightedEdge n ℤ)
      (post : List (WeightedEdge n ℤ)),
      esS = pre ++ [e] ++ post ∧
      (waterSweepRun h B pre).treeNode x = false ∧
      (sweepStep h (waterSweepRun h B pre) e).treeNode x = true := by
    have hfin : (waterSweepRun h B esS).treeNode x = true := by
      rwa [waterSweep_eq_waterSweepRun] at htn
    suffices ∀ (l : List (WeightedEdge n ℤ)), (waterSweepRun h B l).treeNode x = true →
        ∃ (pre : List (WeightedEdge n ℤ)) (e : WeightedEdge n ℤ) (post : List (WeightedEdge n ℤ)),
          l = pre ++ [e] ++ post ∧
          (waterSweepRun h B pre).treeNode x = false ∧
          (sweepStep h (waterSweepRun h B pre) e).treeNode x = true by
      exact this esS hfin
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      rw [waterSweepRun_nil, sweepState_init_treeNode, hBx] at hl
      cases hl
    | append_singleton pre e ih =>
      rw [waterSweepRun_snoc] at hl
      cases hpre : (waterSweepRun h B pre).treeNode x with
      | false => exact ⟨pre, e, [], by simp, hpre, hl⟩
      | true =>
        obtain ⟨pre', e', post', hsp, h1, h2⟩ := ih hpre
        exact ⟨pre', e', post' ++ [e], by rw [hsp]; simp [List.append_assoc], h1, h2⟩
  obtain ⟨pre, e, post, hsplit, htn_pre, htn_step⟩ := hexists_add
  have hb_pre : EdgeListHeightBounded h pre := fun f hf ↦
    hb_s f (by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_left _ hf))
  have hsort_pre : pre.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := by
    rw [hsplit] at hsort_s
    exact (List.pairwise_append.mp (List.pairwise_append.mp hsort_s).1).1
  let st := waterSweepRun h B pre
  have inv_pre := sweepInv_waterSweepRun h B pre hb_pre hsort_pre
  have hrel_false : st.part.rel e.u e.v = false := by
    by_contra hr
    have ht : st.part.rel e.u e.v = true := Bool.eq_true_of_not_eq_false hr
    rw [sweepStep_of_rel h st e ht] at htn_step
    rw [htn_pre] at htn_step
    cases htn_step
  set d₁ := st.dom e.u
  set d₂ := st.dom e.v
  set b₁ := st.touchesB e.u
  set b₂ := st.touchesB e.v
  set dLo := if DomLt h d₁ d₂ then d₁ else d₂
  set dHi := if DomLt h d₁ d₂ then d₂ else d₁
  set bLo := if DomLt h d₁ d₂ then b₁ else b₂
  have hcond : (bLo && (x == dLo || x == dHi)) = true := by
    rw [sweepStep_treeNode_of_not_rel h st e hrel_false x] at htn_step
    change (if bLo && (x == dLo || x == dHi) then true else st.treeNode x) = true at htn_step
    by_contra hc
    have hcf : (bLo && (x == dLo || x == dHi)) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at htn_step
    rw [htn_pre] at htn_step
    cases htn_step
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  have hdLo_tn : st.treeNode dLo = true := by
    by_cases h12 : DomLt h d₁ d₂
    · simp only [dLo, bLo, h12, ↓reduceIte] at hcond ⊢
      exact inv_pre.dom_treeNode_of_touchesB e.u hcond.1
    · simp only [dLo, bLo, h12, ↓reduceIte] at hcond ⊢
      exact inv_pre.dom_treeNode_of_touchesB e.v hcond.1
  have hx_eq_hi : x = dHi := by
    rcases hcond.2 with rfl | rfl
    · rw [hdLo_tn] at htn_pre; cases htn_pre
    · rfl
  have hd_ne : d₁ ≠ d₂ := by
    intro heq
    have h1 : st.part.rel e.u d₁ = true := inv_pre.dom_rel e.u
    have h2 : st.part.rel e.v d₂ = true := inv_pre.dom_rel e.v
    have := st.part.trans h1 (heq ▸ st.part.symm h2)
    rw [hrel_false] at this
    cases this
  have hlt_lo_hi : DomLt h dLo dHi := by
    by_cases h12 : DomLt h d₁ d₂
    · simp only [dLo, dHi, h12, ↓reduceIte]
    · simp only [dLo, dHi, h12, ↓reduceIte]
      rcases domLt_trichotomous h d₁ d₂ with hlt | heq | hgt
      · exact absurd hlt h12
      · exact absurd heq hd_ne
      · exact hgt
  have hx_dom : st.dom x = x := by
    rw [hx_eq_hi]
    by_cases h12 : DomLt h d₁ d₂
    · simp only [dHi, h12, ↓reduceIte]; exact (inv_pre.dom_eq_of_rel (inv_pre.dom_rel e.v)).symm
    · simp only [dHi, h12, ↓reduceIte]; exact (inv_pre.dom_eq_of_rel (inv_pre.dom_rel e.u)).symm
  rw [isPeak_iff]
  intro y hadj_xy
  by_contra hnot
  have hxy_lt : h x < h y := lt_of_le_of_ne (not_lt.mp hnot) (hsep hadj_xy)
  have hadj_s : (toSimpleGraph esS).Adj x y := hG ▸ hadj_xy
  obtain ⟨f, hf, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hadj_s
  have hfw : f.weight = h x := by
    have := hsurf_s f hf
    rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
    rcases hfs with ⟨hfu, hfv'⟩ | ⟨hfu, hfv'⟩
    · rw [hfu, hfv'] at this; omega
    · rw [hfu, hfv'] at this; omega
  have hf_not_pre : f ∉ pre := by
    intro hfpre
    have hadj_pre : (toSimpleGraph pre).Adj x y :=
      (toSimpleGraph_adj pre x y).mpr ⟨List.mem_map.mpr ⟨f, hfpre, hfs⟩, hadj_xy.ne⟩
    have hrel_xy : st.part.rel x y = true := by
      rw [inv_pre.part_eq, rel_edgePartition_iff_reachable]
      exact hadj_pre.reachable
    rcases inv_pre.dom_max x y hrel_xy with heq | hlt
    · rw [hx_dom] at heq; exact hadj_xy.ne heq.symm
    · rw [hx_dom] at hlt; exact DomLt.asymm (Or.inl hxy_lt) hlt
  have hxw_le : h x ≤ e.weight := by
    rw [hsplit, List.mem_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hfpre | rfl) | hfpost
    · exact absurd hfpre hf_not_pre
    · exact le_of_eq hfw.symm
    · rw [hsplit] at hsort_s
      have hge := (List.pairwise_append.mp hsort_s).2.2 e
        (List.mem_append_right _ List.mem_cons_self) f hfpost
      omega
  have hcomp_singleton : ∀ z, st.part.rel x z = true → z = x := by
    intro z hrel_xz
    rw [inv_pre.part_eq, rel_edgePartition_iff_reachable] at hrel_xz
    obtain ⟨q⟩ := hrel_xz
    cases q with
    | nil => rfl
    | @cons a b c hab _ =>
      exfalso
      obtain ⟨g, hg, hgs, _⟩ := exists_mem_eq_maxEdgeWeight hab
      have hgw_ge : h x ≤ g.weight := by
        rw [hsplit] at hsort_s
        have h1 := (List.pairwise_append.mp (List.pairwise_append.mp hsort_s).1).2.2 g hg e
          List.mem_cons_self
        omega
      have hg_s : g ∈ esS := by
        rw [hsplit]; exact List.mem_append_left _ (List.mem_append_left _ hg)
      have hgsurf := hsurf_s g hg_s
      have hab_es : (toSimpleGraph es).Adj x b := by
        rw [← hG]
        exact (toSimpleGraph_adj esS x b).mpr ⟨List.mem_map.mpr ⟨g, hg_s, hgs⟩, hab.ne⟩
      have hne_hb : h x ≠ h b := hsep hab_es
      have hxb_lt : h x < h b := by
        rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hgs
        rcases hgs with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩
        · rw [hgu, hgv] at hgsurf; omega
        · rw [hgu, hgv] at hgsurf; omega
      have hrel_xb : st.part.rel x b = true := by
        rw [inv_pre.part_eq, rel_edgePartition_iff_reachable]
        exact hab.reachable
      rcases inv_pre.dom_max x b hrel_xb with heq | hlt
      · rw [hx_dom] at heq; exact hab.ne heq.symm
      · rw [hx_dom] at hlt; exact DomLt.asymm (Or.inl hxb_lt) hlt
  have he_mem : e ∈ esS := by
    rw [hsplit]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have he_surf := hsurf_s e he_mem
  have he_ne : e.u ≠ e.v := fun heq ↦ by
    rw [heq, st.part.rel_refl] at hrel_false; cases hrel_false
  have he_adj : (toSimpleGraph es).Adj e.u e.v := by
    rw [← hG]
    exact (toSimpleGraph_adj esS e.u e.v).mpr ⟨List.mem_map.mpr ⟨e, he_mem, rfl⟩, he_ne⟩
  have he_hsep : h e.u ≠ h e.v := hsep he_adj
  by_cases h12 : DomLt h d₁ d₂
  · have hx_v : e.v = x := hcomp_singleton e.v (by
      rw [hx_eq_hi]
      simp only [dHi, h12, ↓reduceIte]
      exact st.part.symm (inv_pre.dom_rel e.v))
    rw [hx_v] at he_surf he_hsep
    have hxu_lt : h x < h e.u := by omega
    have hu_le_dLo : h e.u ≤ h dLo := by
      simp only [dLo, h12, ↓reduceIte]
      rcases inv_pre.dom_max e.u e.u (st.part.refl e.u) with heq | hlt
      · exact le_of_eq (congrArg h heq)
      · exact hlt.height_le
    have hhi_le : h dLo ≤ h x := hx_eq_hi ▸ hlt_lo_hi.height_le
    omega
  · have hx_u : e.u = x := hcomp_singleton e.u (by
      rw [hx_eq_hi]
      simp only [dHi, h12, ↓reduceIte]
      exact st.part.symm (inv_pre.dom_rel e.u))
    rw [hx_u] at he_surf he_hsep
    have hxv_lt : h x < h e.v := by omega
    have hv_le_dLo : h e.v ≤ h dLo := by
      simp only [dLo, h12, ↓reduceIte]
      rcases inv_pre.dom_max e.v e.v (st.part.refl e.v) with heq | hlt
      · exact le_of_eq (congrArg h heq)
      · exact hlt.height_le
    have hhi_le : h dLo ≤ h x := hx_eq_hi ▸ hlt_lo_hi.height_le
    omega

end Papers.arxiv_2607_26496
