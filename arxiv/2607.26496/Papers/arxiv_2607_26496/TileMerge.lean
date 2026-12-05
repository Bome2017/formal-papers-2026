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
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import Papers.arxiv_2607_26496.Defs
public import Papers.arxiv_2607_26496.EdgeList
public import Papers.arxiv_2607_26496.WaterSweep
public import Papers.arxiv_2607_26496.TileTree
import Mathlib.Tactic.Linarith

/-!
# Merging Neighboring Tile Trees (Section V.A)

This module formalizes Section V.A of Dumitrescu and Diac, *An Efficient Algorithm for Computing
Mountain Prominence in Almost Linear Time* (`arXiv:2607.26496`,
`main.tex`):

- `TileSummary`, `buildTileSummary`, `mergeSummaries`, `finalizeRoot`, `finalizeRootProminence`:
  executable summary representation of a tile (or merged tile group) storing only its active tree
  nodes (outer boundary + outside peaks), weighted tree edges, and already-finalized inside peak
  key cols.
- `ValidRegion`, `ValidSummary`, `GluingSpec`: compositional invariant for any connected subgraph
  supported on a subset of vertices inside an ambient elevation surface `Fin n`.
- `validSummary_buildTileSummary`: single-tile water sweep establishes `ValidSummary`.
- `gluedTrees_superlevel_iff`, `gluedTrees_outside_sufficient`, `validSummary_mergeSummaries`:
  gluing two neighboring tile trees along their shared seam preserves exact pairwise superlevel
  reachability (and col heights) across all surviving nodes, discards newly interior peaks with
  their exact global key cols, and maintains `ValidSummary` inductively.
- `finalizeRootProminence_exact`: running the final empty-boundary sweep on the root summary yields
  the exact global `keyCol` and `prominence` of every vertex on the full surface.
- `tileSummary_treeEdges_length_le`, `merge_treeEdges_length_le`: each tile tree has fewer edges
  than active nodes, so merging two tile trees processes at most `2 * N` edges where `N` is the
  number of nodes in the merged graph (Section V.B, line 249).
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal

/-! ### Unconditional Superlevel Equivalence of Saved Tile Trees -/

/-- For any height-bounded edge list `es` on `Fin n` (without requiring global connectedness on all
of `Fin n`), two tree nodes of `waterSweep h B es` are superlevel-reachable at threshold `t` in the
saved tree `treeEdges` if and only if they are superlevel-reachable at threshold `t` in `es`. -/
theorem waterSweep_tree_superlevel_iff {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    {u v : Fin n} (hu : (waterSweep h B es).treeNode u = true)
    (hv : (waterSweep h B es).treeNode v = true) (t : ℤ) :
    SuperlevelReach (toSimpleGraph (waterSweep h B es).treeEdges) h
        (maxEdgeWeight (waterSweep h B es).treeEdges) t u v ↔
      SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t u v := by
  let st := waterSweep h B es
  let esS := sortEdgesDesc es
  have hb_s : EdgeListHeightBounded h esS := fun e he ↦ hb e ((sortEdgesDesc_perm es).subset he)
  have hsort_s : esS.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := sortEdgesDesc_pairwise es
  have hG : toSimpleGraph esS = toSimpleGraph es := toSimpleGraph_sortEdgesDesc es
  have hW : maxEdgeWeight esS = maxEdgeWeight es := maxEdgeWeight_sortEdgesDesc es
  have inv := sweepInv_waterSweep h B es hb
  have hb_te : EdgeListHeightBounded h st.treeEdges := fun f hf ↦ (inv.treeEdges_valid f hf).2.2.2.1
  constructor
  · intro hsr
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_te)] at hsr
    obtain ⟨htu, htv, ⟨q⟩⟩ := hsr
    clear hu hv
    induction q with
    | nil => exact superlevelReach_refl _ _ _ htu
    | @cons x y z hxy r ih =>
      rw [thresholdGraph_adj_iff] at hxy
      obtain ⟨f, hf, hfs, hfw⟩ := exists_mem_eq_maxEdgeWeight hxy.1
      have hfv := inv.treeEdges_valid f hf
      have hsr_f : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) f.weight f.u f.v := by
        rw [← hG, ← hW]; exact hfv.2.2.2.2
      have htf : t ≤ f.weight := hfw ▸ hxy.2
      have hsr_xy : SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x y := by
        rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
        rcases hfs with ⟨hfu, hfv'⟩ | ⟨hfu, hfv'⟩
        · rw [← hfu, ← hfv']; exact hsr_f.mono htf
        · rw [← hfu, ← hfv']; exact (hsr_f.symm (heightBounded_maxEdgeWeight hb)).mono htf
      have hty : t ≤ h y :=
        ((superlevelReach_iff_thresholdReachable
          (heightBounded_maxEdgeWeight hb) t x y).mp hsr_xy).2.1
      exact hsr_xy.trans (heightBounded_maxEdgeWeight hb) (ih hty htv)
  · intro hsr
    have hsr' : SuperlevelReach (toSimpleGraph esS) h (maxEdgeWeight esS) t u v := by
      rwa [hG, hW]
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_s)] at hsr'
    by_cases huv : u = v
    · subst huv; exact superlevelReach_refl _ _ _ hsr'.1
    · obtain ⟨pref, suff, hsplit, hfilt, hpref_ge, _⟩ := split_sorted_at_threshold hsort_s t
      have hb_pref : EdgeListHeightBounded h pref := fun f hf ↦
        hb_s f (by rw [hsplit]; exact List.mem_append_left _ hf)
      have hsort_pref : pref.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := by
        rw [hsplit] at hsort_s
        exact (List.pairwise_append.mp hsort_s).1
      let st_pref := waterSweepRun h B pref
      have inv_pref := sweepInv_waterSweepRun h B pref hb_pref hsort_pref
      have hpref_graph : toSimpleGraph pref =
          thresholdGraph (toSimpleGraph esS) (maxEdgeWeight esS) t := by
        rw [hfilt]; exact toSimpleGraph_filter_ge_eq_thresholdGraph esS t
      have hrel_uv : st_pref.part.rel u v = true := by
        rw [inv_pref.part_eq, rel_edgePartition_iff_reachable, hpref_graph]
        exact hsr'.2.2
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
      have htb_u : st_pref.touchesB u = true := by
        by_contra htb
        have htb_f : st_pref.touchesB u = false := Bool.eq_false_iff.mpr htb
        have htb_v : st_pref.touchesB v = false :=
          (inv_pref.touchesB_eq_of_rel hrel_uv).symm.trans htb_f
        have hu_eq : u = st_pref.dom u := by
          rcases inv_pref.not_finalized_imp u (hnot_fin_pref u hu) with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact h1
          · rw [htb_f] at h2; cases h2
        have hv_eq : v = st_pref.dom v := by
          rcases inv_pref.not_finalized_imp v (hnot_fin_pref v hv) with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact h1
          · rw [htb_v] at h2; cases h2
        exact huv (hu_eq.trans ((inv_pref.dom_eq_of_rel hrel_uv).trans hv_eq.symm))
      have htb_v : st_pref.touchesB v = true :=
        (inv_pref.touchesB_eq_of_rel hrel_uv).symm.trans htb_u
      have hu_pref : st_pref.treeNode u = true := by
        rcases inv_pref.not_finalized_imp u (hnot_fin_pref u hu) with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [htb_u] at h1; cases h1
        · exact h2
      have hv_pref : st_pref.treeNode v = true := by
        rcases inv_pref.not_finalized_imp v (hnot_fin_pref v hv) with ⟨h1, _⟩ | ⟨_, h2⟩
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
      have hreach_pref : (toSimpleGraph st_pref.treeEdges).Reachable u v :=
        (inv_pref.treeEdges_conn u v hu_pref hv_pref).mpr hrel_uv
      have hle : toSimpleGraph st_pref.treeEdges ≤
          thresholdGraph (toSimpleGraph st.treeEdges) (maxEdgeWeight st.treeEdges) t := by
        intro a b hab
        rw [thresholdGraph_adj_iff]
        have hm := ((toSimpleGraph_adj st_pref.treeEdges a b).mp hab).1
        rw [List.mem_map] at hm
        obtain ⟨f, hf, hfs⟩ := hm
        have hf_final := hte_sub f hf
        refine ⟨(toSimpleGraph_adj st.treeEdges a b).mpr
          ⟨List.mem_map.mpr ⟨f, hf_final, hfs⟩, hab.ne⟩, ?_⟩
        exact (hte_ge f hf).trans (hfs ▸ weight_le_maxEdgeWeight hf_final)
      rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_te)]
      exact ⟨hsr'.1, hsr'.2.1, hreach_pref.mono hle⟩

/-! ### Tile Summaries and Merging Algorithm (Section V.A) -/

/-- Compressed summary of a tile or merged group of tiles inside an ambient `Fin n` surface:
stores only the active tree nodes (outer boundary + outside peaks), the weighted tree edges
between them, and the exact key cols already finalized for eliminated inside peaks. -/
@[ext]
structure TileSummary (n : ℕ) where
  /-- Indicator of vertices retained in the saved weighted tree (outer boundary + outside peaks).
  -/
  treeNode : Fin n → Bool
  /-- Weighted edges of the saved tree on active nodes. -/
  treeEdges : List (WeightedEdge n ℤ)
  /-- Exact key cols finalized for inside peaks eliminated in this tile group. -/
  finalized : Fin n → Option ℤ

/-- Build the summary of a single tile by running the water sweep with boundary `B` (Section IV).
-/
def buildTileSummary {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) : TileSummary n :=
  let st := waterSweep h B es
  { treeNode := st.treeNode
    treeEdges := st.treeEdges
    finalized := st.finalized }

/-- Merge the summaries of two neighboring tile groups (Section V.A): glue their saved weighted
trees `s₁.treeEdges ++ s₂.treeEdges`, run the edge-sorted water sweep with the new outer boundary
`B_out`, finalize newly interior peaks, and retain only the remaining outside peaks and outer
boundary in the merged tree. -/
def mergeSummaries {n : ℕ} (h : Fin n → ℤ) (B_out : Fin n → Bool)
    (s₁ s₂ : TileSummary n) : TileSummary n :=
  let st := waterSweep h B_out (s₁.treeEdges ++ s₂.treeEdges)
  { treeNode := st.treeNode
    treeEdges := st.treeEdges
    finalized := fun x ↦
      if s₁.treeNode x || s₂.treeNode x then st.finalized x
      else s₁.finalized x <|> s₂.finalized x }

/-- Final top-level pass (empty outer boundary): run the water sweep on the root summary's tree
edges to compute the key cols of all remaining global outside peaks. -/
def finalizeRoot {n : ℕ} (h : Fin n → ℤ) (root : TileSummary n) : Fin n → Option ℤ :=
  let st := waterSweep h (fun _ ↦ false) root.treeEdges
  fun x ↦ if root.treeNode x then st.finalized x else root.finalized x

/-- Final prominence output from the root summary: `h x - k` for finalized key col `some k`, and
`h x` for the global maximum (`none`) (Section III.A, line 92). -/
def finalizeRootProminence {n : ℕ} (h : Fin n → ℤ) (root : TileSummary n) (x : Fin n) : ℤ :=
  match finalizeRoot h root x with
  | some k => h x - k
  | none => h x

/-! ### Compositional Region and Summary Invariants -/

/-- A valid tile region `(V_sub, B_sub, es_sub)` inside an ambient `Fin n` surface:
`es_sub` is height-bounded, supported on `V_sub`, and connected on `V_sub`, with nonempty boundary
`B_sub ⊆ V_sub`. -/
structure ValidRegion {n : ℕ} (h : Fin n → ℤ) (V_sub B_sub : Fin n → Bool)
    (es_sub : List (WeightedEdge n ℤ)) : Prop where
  /-- All edges in `es_sub` are height-bounded. -/
  hb : EdgeListHeightBounded h es_sub
  /-- Every edge in `es_sub` connects vertices inside `V_sub`. -/
  edges_in : ∀ e ∈ es_sub, V_sub e.u = true ∧ V_sub e.v = true
  /-- Boundary vertices lie inside `V_sub`. -/
  boundary_in : ∀ x, B_sub x = true → V_sub x = true
  /-- The region has at least one boundary vertex. -/
  boundary_nonempty : ∃ b, B_sub b = true
  /-- The region is internally connected via `es_sub`. -/
  connected : ∀ u v, V_sub u = true → V_sub v = true → (toSimpleGraph es_sub).Reachable u v

/-- Inductive correctness invariant `ValidSummary h V_sub B_sub es_sub sum` for a tile or merged
tile-group summary `sum`. -/
structure ValidSummary {n : ℕ} (h : Fin n → ℤ) (V_sub B_sub : Fin n → Bool)
    (es_sub : List (WeightedEdge n ℤ)) (sum : TileSummary n) : Prop where
  /-- Every active tree node belongs to `V_sub`. -/
  nodes_sub : ∀ x, sum.treeNode x = true → V_sub x = true
  /-- Every boundary vertex is an active tree node. -/
  boundary_sub : ∀ x, B_sub x = true → sum.treeNode x = true
  /-- Every saved tree edge connects two distinct active tree nodes and is height-bounded. -/
  edges_valid : ∀ e ∈ sum.treeEdges,
    sum.treeNode e.u = true ∧ sum.treeNode e.v = true ∧ e.u ≠ e.v ∧
      e.weight ≤ min (h e.u) (h e.v)
  /-- Saved tree edges form an acyclic forest. -/
  edges_acyclic : Cslib.Algorithms.Lean.Kruskal.IsAcyclic sum.treeEdges
  /-- Exact minimax / col-height equivalence on all active tree nodes. -/
  tree_superlevel_iff : ∀ u v, sum.treeNode u = true → sum.treeNode v = true → ∀ t : ℤ,
    SuperlevelReach (toSimpleGraph sum.treeEdges) h (maxEdgeWeight sum.treeEdges) t u v ↔
      SuperlevelReach (toSimpleGraph es_sub) h (maxEdgeWeight es_sub) t u v
  /-- Outside-peak sufficiency (Section IV.B): any eliminated vertex superlevel-reachable from an
  active node `w` is dominated by an active node `y` also superlevel-reachable from `w`. -/
  outside_sufficient : ∀ x w, V_sub x = true → sum.treeNode x = false → sum.treeNode w = true →
    ∀ t : ℤ, SuperlevelReach (toSimpleGraph es_sub) h (maxEdgeWeight es_sub) t x w →
      ∃ y, sum.treeNode y = true ∧ DomLt h x y ∧
        SuperlevelReach (toSimpleGraph es_sub) h (maxEdgeWeight es_sub) t y w
  /-- Vertices outside `V_sub` are never finalized. -/
  finalized_in : ∀ x s, sum.finalized x = some s → V_sub x = true
  /-- Active tree nodes are never finalized. -/
  treeNode_not_finalized : ∀ x, sum.treeNode x = true → sum.finalized x = none
  /-- Every non-tree vertex inside `V_sub` is finalized. -/
  non_treeNode_finalized : ∀ x, V_sub x = true → sum.treeNode x = false →
    ∃ s, sum.finalized x = some s
  /-- Every finalized vertex `x` (`finalized x = some s`) has its exact key col `s` within
  `es_sub` and cannot reach any boundary vertex `b ∈ B_sub` above height `s`. -/
  finalized_spec : ∀ x s, sum.finalized x = some s →
    (∃ y, V_sub y = true ∧ DomLt h x y ∧
      SuperlevelReach (toSimpleGraph es_sub) h (maxEdgeWeight es_sub) s x y) ∧
    (∀ t, s < t → ∀ y, SuperlevelReach (toSimpleGraph es_sub) h (maxEdgeWeight es_sub) t x y →
      ¬ DomLt h x y) ∧
    (∀ t, s < t → ∀ b, B_sub b = true →
      ¬ SuperlevelReach (toSimpleGraph es_sub) h (maxEdgeWeight es_sub) t x b)

/-- Helper: if `x` has no incident edge in `es` and `B x = false`, then `waterSweep h B es` leaves
`x` isolated with `treeNode x = false` and `finalized x = none`. -/
private theorem waterSweep_isolated {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es)
    {x : Fin n} (hBx : B x = false) (hno : ∀ e ∈ es, e.u ≠ x ∧ e.v ≠ x) :
    (waterSweep h B es).treeNode x = false ∧ (waterSweep h B es).finalized x = none := by
  have inv := sweepInv_waterSweep h B es hb
  have hG := toSimpleGraph_sortEdgesDesc es
  have hno_adj : ∀ y, ¬ (toSimpleGraph es).Adj x y := by
    intro y hadj
    obtain ⟨f, hf, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hadj
    have hneq := hno f hf
    rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
    rcases hfs with ⟨hfu, _⟩ | ⟨_, hfv⟩
    · exact hneq.1 hfu
    · exact hneq.2 hfv
  have hpart_iso : ∀ y, (waterSweep h B es).part.rel x y = true → y = x := by
    intro y hrel
    rw [inv.part_eq, rel_edgePartition_iff_reachable, hG] at hrel
    obtain ⟨p⟩ := hrel
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hno_adj _)
  have htb : (waterSweep h B es).touchesB x = false := by
    by_contra ht
    obtain ⟨b, hrel, hbB⟩ := (inv.touchesB_iff x).mp (Bool.eq_true_of_not_eq_false ht)
    rw [hpart_iso b hrel, hBx] at hbB
    cases hbB
  have htn : (waterSweep h B es).treeNode x = false := by
    by_contra ht
    have := inv.treeNode_touchesB x (Bool.eq_true_of_not_eq_false ht)
    rw [htb] at this
    cases this
  have hfin : (waterSweep h B es).finalized x = none := by
    cases hf : (waterSweep h B es).finalized x with
    | none => rfl
    | some s =>
      exfalso
      have hlt := inv.finalized_domLt x s hf
      have heq := hpart_iso _ (inv.dom_rel x)
      rw [heq] at hlt
      exact domLt_irrefl h x hlt
  exact ⟨htn, hfin⟩

/-- Base case: running `buildTileSummary h B es` on a valid single tile region produces a
`ValidSummary`. -/
theorem validSummary_buildTileSummary {n : ℕ} {h : Fin n → ℤ} {V_sub B_sub : Fin n → Bool}
    {es_sub : List (WeightedEdge n ℤ)} (reg : ValidRegion h V_sub B_sub es_sub) :
    ValidSummary h V_sub B_sub es_sub (buildTileSummary h B_sub es_sub) := by
  let st := waterSweep h B_sub es_sub
  have inv := sweepInv_waterSweep h B_sub es_sub reg.hb
  have hb_s : EdgeListHeightBounded h (sortEdgesDesc es_sub) :=
    fun e he ↦ reg.hb e ((sortEdgesDesc_perm es_sub).subset he)
  have hG := toSimpleGraph_sortEdgesDesc es_sub
  have hW := maxEdgeWeight_sortEdgesDesc es_sub
  have hiso : ∀ x, V_sub x = false → st.treeNode x = false ∧ st.finalized x = none := by
    intro x hx
    have hBx : B_sub x = false := by
      by_contra hbt
      have := reg.boundary_in x (Bool.eq_true_of_not_eq_false hbt)
      rw [hx] at this; cases this
    refine waterSweep_isolated h B_sub es_sub reg.hb hBx fun e he ↦ ?_
    have ⟨hu, hv⟩ := reg.edges_in e he
    exact ⟨(fun h1 ↦ by rw [h1, hx] at hu; cases hu), (fun h2 ↦ by rw [h2, hx] at hv; cases hv)⟩
  dsimp only [buildTileSummary]
  refine
    { nodes_sub := fun x hx ↦ by
        dsimp only at hx
        by_contra hxf
        have := (hiso x (Bool.eq_false_iff.mpr hxf)).1
        rw [this] at hx; cases hx
      boundary_sub := inv.boundary_treeNode
      edges_valid := fun e he ↦ by
        obtain ⟨h1, h2, h3, h4, _⟩ := inv.treeEdges_valid e he
        exact ⟨h1, h2, h3, h4⟩
      edges_acyclic := inv.treeEdges_acyclic
      tree_superlevel_iff := fun u v hu hv t ↦
        waterSweep_tree_superlevel_iff h B_sub es_sub reg.hb hu hv t
      outside_sufficient := fun x w _ hx hw t hsr ↦
        outside_peaks_sufficient_node h B_sub es_sub reg.hb hx hw hsr
      finalized_in := fun x s hfin ↦ by
        dsimp only at hfin
        by_contra hxf
        have := (hiso x (Bool.eq_false_iff.mpr hxf)).2
        rw [this] at hfin; cases hfin
      treeNode_not_finalized := inv.treeNode_not_finalized
      non_treeNode_finalized := fun x hx hntn ↦ by
        dsimp only at hntn ⊢
        cases hfin : st.finalized x with
        | some s => exact ⟨s, rfl⟩
        | none =>
          exfalso
          obtain ⟨b₀, hb₀⟩ := reg.boundary_nonempty
          have hrel : st.part.rel x b₀ = true := by
            rw [inv.part_eq, rel_edgePartition_iff_reachable, hG]
            exact reg.connected x b₀ hx (reg.boundary_in b₀ hb₀)
          have htb : st.touchesB x = true := (inv.touchesB_iff x).mpr ⟨b₀, hrel, hb₀⟩
          rcases inv.not_finalized_imp x hfin with ⟨hf, _⟩ | ⟨_, htn⟩
          · rw [htb] at hf; cases hf
          · rw [hntn] at htn; cases htn
      finalized_spec := fun x s hfin ↦ by
        have hfin' : (waterSweepRun h B_sub (sortEdgesDesc es_sub)).finalized x = some s := by
          rwa [← waterSweep_eq_waterSweepRun]
        have hspec := waterSweepRun_finalized_spec hb_s (sortEdgesDesc_pairwise es_sub) hfin'
        rw [hG, hW] at hspec
        obtain ⟨y, hxy, hsr_xy⟩ := hspec.1
        have hy_in : V_sub y = true := by
          by_contra hyf
          have hy_f : V_sub y = false := Bool.eq_false_iff.mpr hyf
          have hsr' := (superlevelReach_iff_thresholdReachable
            (heightBounded_maxEdgeWeight reg.hb) s x y).mp hsr_xy
          obtain ⟨q⟩ := hsr'.2.2
          cases q.reverse with
          | nil => exact hxy.ne rfl
          | cons hpq _ =>
            rw [thresholdGraph_adj_iff] at hpq
            obtain ⟨f, hf, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hpq.1
            have ⟨hfu_in, hfv_in⟩ := reg.edges_in f hf
            rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
            rcases hfs with ⟨hfu, _⟩ | ⟨_, hfv⟩
            · rw [hfu, hy_f] at hfu_in; cases hfu_in
            · rw [hfv, hy_f] at hfv_in; cases hfv_in
        exact ⟨⟨y, hy_in, hxy, hsr_xy⟩, hspec.2.1, hspec.2.2⟩ }

/-! ### Gluing Two Neighboring Tile Groups (Section V.A) -/

/-- Specification for gluing two neighboring valid tile regions `(V₁, B₁, es₁)` and `(V₂, B₂, es₂)`
along their shared boundary seam into the merged region `(V₁ ∪ V₂, B₁₂, es₁ ++ es₂)`. -/
structure GluingSpec {n : ℕ} (h : Fin n → ℤ)
    (V₁ B₁ : Fin n → Bool) (es₁ : List (WeightedEdge n ℤ))
    (V₂ B₂ : Fin n → Bool) (es₂ : List (WeightedEdge n ℤ))
    (B₁₂ : Fin n → Bool) : Prop where
  /-- Left tile region is valid. -/
  reg₁ : ValidRegion h V₁ B₁ es₁
  /-- Right tile region is valid. -/
  reg₂ : ValidRegion h V₂ B₂ es₂
  /-- Shared vertices lie on both tile boundaries (seam separator). -/
  seam_in_B₁ : ∀ x, V₁ x = true → V₂ x = true → B₁ x = true
  /-- Shared vertices lie on both tile boundaries (seam separator). -/
  seam_in_B₂ : ∀ x, V₁ x = true → V₂ x = true → B₂ x = true
  /-- At least one vertex is shared along the common seam. -/
  seam_nonempty : ∃ s, V₁ s = true ∧ V₂ s = true
  /-- Every outer boundary vertex of the merged region belonged to `B₁` or `B₂`. -/
  outer_sub : ∀ x, B₁₂ x = true → B₁ x = true ∨ B₂ x = true
  /-- The merged region has at least one outer boundary vertex. -/
  outer_nonempty : ∃ b, B₁₂ b = true

/-- The union of two glued regions is itself a `ValidRegion`. -/
theorem GluingSpec.validRegion_union {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)}
    {B₁₂ : Fin n → Bool} (g : GluingSpec h V₁ B₁ es₁ V₂ B₂ es₂ B₁₂) :
    ValidRegion h (fun x ↦ V₁ x || V₂ x) B₁₂ (es₁ ++ es₂) where
  hb e he := by
    rw [List.mem_append] at he
    exact he.elim (g.reg₁.hb e) (g.reg₂.hb e)
  edges_in e he := by
    rw [List.mem_append] at he
    rcases he with h1 | h2
    · have ⟨hu, hv⟩ := g.reg₁.edges_in e h1
      exact ⟨by simp [hu], by simp [hv]⟩
    · have ⟨hu, hv⟩ := g.reg₂.edges_in e h2
      exact ⟨by simp [hu], by simp [hv]⟩
  boundary_in x hx := by
    rw [Bool.or_eq_true]
    exact (g.outer_sub x hx).imp (g.reg₁.boundary_in x) (g.reg₂.boundary_in x)
  boundary_nonempty := g.outer_nonempty
  connected u v hu hv := by
    obtain ⟨s, hs1, hs2⟩ := g.seam_nonempty
    have hle1 : toSimpleGraph es₁ ≤ toSimpleGraph (es₁ ++ es₂) := by
      rw [toSimpleGraph_append]; exact le_sup_left
    have hle2 : toSimpleGraph es₂ ≤ toSimpleGraph (es₁ ++ es₂) := by
      rw [toSimpleGraph_append]; exact le_sup_right
    have hus : (toSimpleGraph (es₁ ++ es₂)).Reachable u s := by
      rcases Bool.or_eq_true _ _ |>.mp hu with hu1 | hu2
      · exact (g.reg₁.connected u s hu1 hs1).mono hle1
      · exact (g.reg₂.connected u s hu2 hs2).mono hle2
    have hvs : (toSimpleGraph (es₁ ++ es₂)).Reachable v s := by
      rcases Bool.or_eq_true _ _ |>.mp hv with hv1 | hv2
      · exact (g.reg₁.connected v s hv1 hs1).mono hle1
      · exact (g.reg₂.connected v s hv2 hs2).mono hle2
    exact hus.trans hvs.symm

/-- Helper: lift `SuperlevelReach` from `es₁` or `es₂` into `es₁ ++ es₂`. -/
private theorem superlevelReach_append_inl {n : ℕ} {h : Fin n → ℤ}
    {es₁ es₂ : List (WeightedEdge n ℤ)}
    (hb₁ : EdgeListHeightBounded h es₁) (hb₂ : EdgeListHeightBounded h es₂)
    {t : ℤ} {u v : Fin n}
    (hr : SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t u v) :
    SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u v := by
  have hb12 : EdgeListHeightBounded h (es₁ ++ es₂) := fun e he ↦
    (List.mem_append.mp he).elim (hb₁ e) (hb₂ e)
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb₁)] at hr
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb12),
    thresholdGraph_append]
  exact ⟨hr.1, hr.2.1, hr.2.2.mono le_sup_left⟩

private theorem superlevelReach_append_inr {n : ℕ} {h : Fin n → ℤ}
    {es₁ es₂ : List (WeightedEdge n ℤ)}
    (hb₁ : EdgeListHeightBounded h es₁) (hb₂ : EdgeListHeightBounded h es₂)
    {t : ℤ} {u v : Fin n}
    (hr : SuperlevelReach (toSimpleGraph es₂) h (maxEdgeWeight es₂) t u v) :
    SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u v := by
  have hb12 : EdgeListHeightBounded h (es₁ ++ es₂) := fun e he ↦
    (List.mem_append.mp he).elim (hb₁ e) (hb₂ e)
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb₂)] at hr
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb12),
    thresholdGraph_append]
  exact ⟨hr.1, hr.2.1, hr.2.2.mono le_sup_right⟩

/-- Helper: peel the maximal prefix of a walk in `G₁ ⊔ G₂` whose edges all lie in `G₁`. -/
private theorem peel_sup_prefix {V : Type*} {G₁ G₂ : SimpleGraph V} {u v : V}
    (p : (G₁ ⊔ G₂).Walk u v) :
    ∃ (w : V) (q₁ : G₁.Walk u w) (q₂ : (G₁ ⊔ G₂).Walk w v),
      q₁.length + q₂.length = p.length ∧
      (w = v ∨ ∃ y : V, G₂.Adj w y ∧ q₂.length ≥ 1) := by
  induction p with
  | @nil a => exact ⟨a, Walk.nil, Walk.nil, rfl, Or.inl rfl⟩
  | @cons a b c hab r ih =>
    rcases hab with hab1 | hab2
    · obtain ⟨w, q₁, q₂, hlen, hend⟩ := ih
      exact ⟨w, Walk.cons hab1 q₁, q₂, by simp; omega, hend⟩
    · exact ⟨a, Walk.nil, Walk.cons (Or.inr hab2) r, by simp, Or.inr ⟨b, hab2, by simp⟩⟩

/-- Helper: endpoints of any edge in `toSimpleGraph es` belong to `V_sub` when `edges_in` holds. -/
private theorem adj_endpoints_in {n : ℕ} {V_sub : Fin n → Bool} {es : List (WeightedEdge n ℤ)}
    (hin : ∀ e ∈ es, V_sub e.u = true ∧ V_sub e.v = true)
    {u v : Fin n} (hadj : (toSimpleGraph es).Adj u v) :
    V_sub u = true ∧ V_sub v = true := by
  obtain ⟨e, he, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hadj
  have ⟨hu, hv⟩ := hin e he
  rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
  rcases hfs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hu, h2 ▸ hv⟩
  · exact ⟨h2 ▸ hv, h1 ▸ hu⟩

/-- **Section V.A Key Lemma 1 — Exact Superlevel Equivalence of Glued Tile Trees**:
For any two vertices `u, v` belonging to the union of active tree nodes `N₁ ∪ N₂`, superlevel
reachability in the glued tree graph `s₁.treeEdges ++ s₂.treeEdges` is identical to superlevel
reachability in the full merged region `es₁ ++ es₂`. -/
theorem gluedTrees_superlevel_iff {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)} {s₂ : TileSummary n}
    {B₁₂ : Fin n → Bool} (g : GluingSpec h V₁ B₁ es₁ V₂ B₂ es₂ B₁₂)
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁) (hs₂ : ValidSummary h V₂ B₂ es₂ s₂)
    {u v : Fin n} (hu : (s₁.treeNode u || s₂.treeNode u) = true)
    (hv : (s₁.treeNode v || s₂.treeNode v) = true) (t : ℤ) :
    SuperlevelReach (toSimpleGraph (s₁.treeEdges ++ s₂.treeEdges)) h
        (maxEdgeWeight (s₁.treeEdges ++ s₂.treeEdges)) t u v ↔
      SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u v := by
  have hb_t1 : EdgeListHeightBounded h s₁.treeEdges := fun e he ↦ (hs₁.edges_valid e he).2.2.2
  have hb_t2 : EdgeListHeightBounded h s₂.treeEdges := fun e he ↦ (hs₂.edges_valid e he).2.2.2
  have hb_t12 : EdgeListHeightBounded h (s₁.treeEdges ++ s₂.treeEdges) := fun e he ↦
    (List.mem_append.mp he).elim (hb_t1 e) (hb_t2 e)
  have hb_12 : EdgeListHeightBounded h (es₁ ++ es₂) := (g.validRegion_union).hb
  have hmem_N1_of_V1 : ∀ x, (s₁.treeNode x || s₂.treeNode x) = true → V₁ x = true →
      s₁.treeNode x = true := by
    intro x hx hx1
    rcases Bool.or_eq_true _ _ |>.mp hx with h1 | h2
    · exact h1
    · exact hs₁.boundary_sub x (g.seam_in_B₁ x hx1 (hs₂.nodes_sub x h2))
  have hmem_N2_of_V2 : ∀ x, (s₁.treeNode x || s₂.treeNode x) = true → V₂ x = true →
      s₂.treeNode x = true := by
    intro x hx hx2
    rcases Bool.or_eq_true _ _ |>.mp hx with h1 | h2
    · exact hs₂.boundary_sub x (g.seam_in_B₂ x (hs₁.nodes_sub x h1) hx2)
    · exact h2
  constructor
  · intro hsr
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_t12),
      thresholdGraph_append] at hsr
    obtain ⟨htu, htv, ⟨q⟩⟩ := hsr
    clear hu hv
    induction q with
    | nil => exact superlevelReach_refl _ _ _ htu
    | @cons x y z hxy r ih =>
      have hsr_xy : SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂))
          t x y := by
        rcases hxy with hxy1 | hxy2
        · rw [thresholdGraph_adj_iff] at hxy1
          have ⟨f, hf, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hxy1.1
          have hfv := hs₁.edges_valid f hf
          have ⟨htx, hty⟩ : s₁.treeNode x = true ∧ s₁.treeNode y = true := by
            rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
            rcases hfs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hfv.1, h2 ▸ hfv.2.1⟩
            · exact ⟨h2 ▸ hfv.2.1, h1 ▸ hfv.1⟩
          have hsr_t1 : SuperlevelReach (toSimpleGraph s₁.treeEdges) h
              (maxEdgeWeight s₁.treeEdges) t x y := by
            rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_t1)]
            exact ⟨hxy1.2.trans ((heightBounded_maxEdgeWeight hb_t1).le_left hxy1.1),
              hxy1.2.trans ((heightBounded_maxEdgeWeight hb_t1).le_right hxy1.1),
              ((thresholdGraph_adj_iff _ _ _ _ _).mpr hxy1).reachable⟩
          exact superlevelReach_append_inl g.reg₁.hb g.reg₂.hb
            ((hs₁.tree_superlevel_iff x y htx hty t).mp hsr_t1)
        · rw [thresholdGraph_adj_iff] at hxy2
          have ⟨f, hf, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hxy2.1
          have hfv := hs₂.edges_valid f hf
          have ⟨htx, hty⟩ : s₂.treeNode x = true ∧ s₂.treeNode y = true := by
            rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
            rcases hfs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hfv.1, h2 ▸ hfv.2.1⟩
            · exact ⟨h2 ▸ hfv.2.1, h1 ▸ hfv.1⟩
          have hsr_t2 : SuperlevelReach (toSimpleGraph s₂.treeEdges) h
              (maxEdgeWeight s₂.treeEdges) t x y := by
            rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_t2)]
            exact ⟨hxy2.2.trans ((heightBounded_maxEdgeWeight hb_t2).le_left hxy2.1),
              hxy2.2.trans ((heightBounded_maxEdgeWeight hb_t2).le_right hxy2.1),
              ((thresholdGraph_adj_iff _ _ _ _ _).mpr hxy2).reachable⟩
          exact superlevelReach_append_inr g.reg₁.hb g.reg₂.hb
            ((hs₂.tree_superlevel_iff x y htx hty t).mp hsr_t2)
      have hty : t ≤ h y :=
        ((superlevelReach_iff_thresholdReachable
          (heightBounded_maxEdgeWeight hb_12) t x y).mp hsr_xy).2.1
      exact hsr_xy.trans (heightBounded_maxEdgeWeight hb_12) (ih hty htv)
  · intro hsr
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_12),
      thresholdGraph_append] at hsr
    obtain ⟨htu, htv, ⟨q⟩⟩ := hsr
    -- Strong induction on walk length `k`, peeling maximal single-tile prefixes!
    suffices ∀ (k : ℕ) {a b : Fin n}
        (p : (thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t ⊔
              thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t).Walk a b),
        p.length ≤ k →
        (s₁.treeNode a || s₂.treeNode a) = true →
        (s₁.treeNode b || s₂.treeNode b) = true →
        t ≤ h a → t ≤ h b →
        SuperlevelReach (toSimpleGraph (s₁.treeEdges ++ s₂.treeEdges)) h
          (maxEdgeWeight (s₁.treeEdges ++ s₂.treeEdges)) t a b by
      exact this q.length q le_rfl hu hv htu htv
    intro k
    induction k with
    | zero =>
      intro a b p hlen _ _ hta _
      cases p with
      | nil => exact superlevelReach_refl _ _ _ hta
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a b p hlen ha hb' hta htb
      cases p with
      | nil => exact superlevelReach_refl _ _ _ hta
      | @cons a x b hax r =>
        rcases hax with hax1 | hax2
        · -- First edge lies in tile 1; peel maximal prefix in tile 1!
          obtain ⟨w, q₁, q₂, hlen_eq, hend⟩ := peel_sup_prefix r
          let q₁_full := Walk.cons hax1 q₁
          have ha_V1 : V₁ a = true :=
            (adj_endpoints_in g.reg₁.edges_in ((thresholdGraph_adj_iff _ _ _ _ _).mp hax1).1).1
          have ha_N1 : s₁.treeNode a = true := hmem_N1_of_V1 a ha ha_V1
          have hw_V1 : V₁ w = true := by
            cases q₁_full.reverse with
            | nil => exact ha_V1
            | cons hlast _ =>
              exact (adj_endpoints_in g.reg₁.edges_in
                ((thresholdGraph_adj_iff _ _ _ _ _).mp hlast).1).1
          have hw_N1 : s₁.treeNode w = true := by
            rcases hend with rfl | ⟨y, hwy2, _⟩
            · exact hmem_N1_of_V1 w hb' hw_V1
            · have hw_V2 := (adj_endpoints_in g.reg₂.edges_in
                ((thresholdGraph_adj_iff _ _ _ _ _).mp hwy2).1).1
              exact hs₁.boundary_sub w (g.seam_in_B₁ w hw_V1 hw_V2)
          have hw_N12 : (s₁.treeNode w || s₂.treeNode w) = true := by simp [hw_N1]
          have htw : t ≤ h w := by
            have hrev := q₁_full.reverse
            cases hrev with
            | nil => exact hta
            | cons hlast _ =>
              rw [thresholdGraph_adj_iff] at hlast
              exact hlast.2.trans ((heightBounded_maxEdgeWeight g.reg₁.hb).le_left hlast.1)
          have hsr_aw_1 : SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t a w := by
            rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight g.reg₁.hb)]
            exact ⟨hta, htw, ⟨q₁_full⟩⟩
          have hsr_aw_t : SuperlevelReach (toSimpleGraph (s₁.treeEdges ++ s₂.treeEdges)) h
              (maxEdgeWeight (s₁.treeEdges ++ s₂.treeEdges)) t a w :=
            superlevelReach_append_inl hb_t1 hb_t2
              ((hs₁.tree_superlevel_iff a w ha_N1 hw_N1 t).mpr hsr_aw_1)
          have hq2_len : q₂.length ≤ k := by simp only [Walk.length_cons] at hlen; omega
          have hsr_wb := ih q₂ hq2_len hw_N12 hb' htw htb
          exact hsr_aw_t.trans (heightBounded_maxEdgeWeight hb_t12) hsr_wb
        · -- Symmetric: first edge lies in tile 2; peel maximal prefix in tile 2!
          have hcomm :
              thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t ⊔
                thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t =
              thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t ⊔
                thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t := sup_comm _ _
          let r' : (thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t ⊔
                    thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t).Walk x b :=
            r.map (Hom.ofLE (le_of_eq hcomm))
          obtain ⟨w, q₂, q₁_rest, hlen_eq, hend⟩ := peel_sup_prefix r'
          let q₂_full := Walk.cons hax2 q₂
          have ha_V2 : V₂ a = true :=
            (adj_endpoints_in g.reg₂.edges_in ((thresholdGraph_adj_iff _ _ _ _ _).mp hax2).1).1
          have ha_N2 : s₂.treeNode a = true := hmem_N2_of_V2 a ha ha_V2
          have hw_V2 : V₂ w = true := by
            have hrev := q₂_full.reverse
            cases hrev with
            | nil => exact ha_V2
            | cons hlast _ =>
              exact (adj_endpoints_in g.reg₂.edges_in
                ((thresholdGraph_adj_iff _ _ _ _ _).mp hlast).1).1
          have hw_N2 : s₂.treeNode w = true := by
            rcases hend with rfl | ⟨y, hwy1, _⟩
            · exact hmem_N2_of_V2 w hb' hw_V2
            · have hw_V1 := (adj_endpoints_in g.reg₁.edges_in
                ((thresholdGraph_adj_iff _ _ _ _ _).mp hwy1).1).1
              exact hs₂.boundary_sub w (g.seam_in_B₂ w hw_V1 hw_V2)
          have hw_N12 : (s₁.treeNode w || s₂.treeNode w) = true := by simp [hw_N2]
          have htw : t ≤ h w := by
            have hrev := q₂_full.reverse
            cases hrev with
            | nil => exact hta
            | cons hlast _ =>
              rw [thresholdGraph_adj_iff] at hlast
              exact hlast.2.trans ((heightBounded_maxEdgeWeight g.reg₂.hb).le_left hlast.1)
          have hsr_aw_2 : SuperlevelReach (toSimpleGraph es₂) h (maxEdgeWeight es₂) t a w := by
            rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight g.reg₂.hb)]
            exact ⟨hta, htw, ⟨q₂_full⟩⟩
          have hsr_aw_t : SuperlevelReach (toSimpleGraph (s₁.treeEdges ++ s₂.treeEdges)) h
              (maxEdgeWeight (s₁.treeEdges ++ s₂.treeEdges)) t a w :=
            superlevelReach_append_inr hb_t1 hb_t2
              ((hs₂.tree_superlevel_iff a w ha_N2 hw_N2 t).mpr hsr_aw_2)
          let q_rest_back := q₁_rest.map (Hom.ofLE (le_of_eq hcomm.symm))
          have hq_len : q_rest_back.length ≤ k := by
            have hr'_len : r'.length = r.length := Walk.length_map _ _
            have hback_len : q_rest_back.length = q₁_rest.length := Walk.length_map _ _
            simp only [Walk.length_cons] at hlen
            omega
          have hsr_wb := ih q_rest_back hq_len hw_N12 hb' htw htb
          exact hsr_aw_t.trans (heightBounded_maxEdgeWeight hb_t12) hsr_wb

/-- **Section V.A Key Lemma 2 — Lifting Eliminated Vertices to Active Tree Nodes**:
If a vertex `z ∈ V₁ ∪ V₂` is NOT in `N₁ ∪ N₂` and is superlevel-reachable in `es₁ ++ es₂` from an
active node `u ∈ N₁ ∪ N₂` at threshold `t`, then there exists an active node `y ∈ N₁ ∪ N₂`
strictly dominating `z` (`DomLt h z y`) that is also superlevel-reachable from `u` at threshold `t`.
-/
theorem gluedTrees_outside_sufficient {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)} {s₂ : TileSummary n}
    {B₁₂ : Fin n → Bool} (g : GluingSpec h V₁ B₁ es₁ V₂ B₂ es₂ B₁₂)
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁) (hs₂ : ValidSummary h V₂ B₂ es₂ s₂)
    {u z : Fin n} (hu : (s₁.treeNode u || s₂.treeNode u) = true)
    (hz_in : (V₁ z || V₂ z) = true) (hz_out : (s₁.treeNode z || s₂.treeNode z) = false)
    {t : ℤ}
    (hsr : SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h
      (maxEdgeWeight (es₁ ++ es₂)) t u z) :
    ∃ y : Fin n, (s₁.treeNode y || s₂.treeNode y) = true ∧ DomLt h z y ∧
      SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u y := by
  have hb_12 : EdgeListHeightBounded h (es₁ ++ es₂) := (g.validRegion_union).hb
  have ⟨hz1_f, hz2_f⟩ : s₁.treeNode z = false ∧ s₂.treeNode z = false := by
    simpa [Bool.or_eq_false_iff] using hz_out
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_12),
    thresholdGraph_append] at hsr
  obtain ⟨htu, htz, ⟨q⟩⟩ := hsr
  -- Work from `z` backwards along `q.reverse` to the first step hitting `N₁` or `N₂`!
  rcases Bool.or_eq_true _ _ |>.mp hz_in with hzV1 | hzV2
  · -- `z ∈ V₁ \ N₁` (and `z ∉ V₂` since `V₁ ∩ V₂ ⊆ B₁ ⊆ N₁`).
    have hz_not_V2 : V₂ z = false := by
      by_contra h2
      have := hs₁.boundary_sub z (g.seam_in_B₁ z hzV1 (Bool.eq_true_of_not_eq_false h2))
      rw [hz1_f] at this; cases this
    obtain ⟨w, q₁, q₂, _, hend⟩ := peel_sup_prefix q.reverse
    have hw_V1 : V₁ w = true := by
      cases q₁.reverse with
      | nil => exact hzV1
      | cons hlast _ =>
        exact (adj_endpoints_in g.reg₁.edges_in
          ((thresholdGraph_adj_iff _ _ _ _ _).mp hlast).1).1
    have hw_N1 : s₁.treeNode w = true := by
      rcases hend with rfl | ⟨y, hwy2, _⟩
      · rcases Bool.or_eq_true _ _ |>.mp hu with hu1 | hu2
        · exact hu1
        · exact hs₁.boundary_sub w (g.seam_in_B₁ w hw_V1 (hs₂.nodes_sub w hu2))
      · have hw_V2 := (adj_endpoints_in g.reg₂.edges_in
          ((thresholdGraph_adj_iff _ _ _ _ _).mp hwy2).1).1
        exact hs₁.boundary_sub w (g.seam_in_B₁ w hw_V1 hw_V2)
    have htw : t ≤ h w := by
      cases q₁.reverse with
      | nil => exact htz
      | cons hlast _ =>
        rw [thresholdGraph_adj_iff] at hlast
        exact hlast.2.trans ((heightBounded_maxEdgeWeight g.reg₁.hb).le_left hlast.1)
    have hsr_zw_1 : SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t z w := by
      rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight g.reg₁.hb)]
      exact ⟨htz, htw, ⟨q₁⟩⟩
    obtain ⟨y, hyN1, hzy, hsr_yw_1⟩ := hs₁.outside_sufficient z w hzV1 hz1_f hw_N1 t hsr_zw_1
    have hsr_uw :
        SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u w := by
      rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_12),
        thresholdGraph_append]
      exact ⟨htu, htw, ⟨q₂.reverse⟩⟩
    have hsr_wy :
        SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t w y :=
      superlevelReach_append_inl g.reg₁.hb g.reg₂.hb
        (hsr_yw_1.symm (heightBounded_maxEdgeWeight g.reg₁.hb))
    exact ⟨y, by simp [hyN1], hzy, hsr_uw.trans (heightBounded_maxEdgeWeight hb_12) hsr_wy⟩
  · -- Symmetric: `z ∈ V₂ \ N₂`.
    have hcomm :
        thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t ⊔
          thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t =
        thresholdGraph (toSimpleGraph es₂) (maxEdgeWeight es₂) t ⊔
          thresholdGraph (toSimpleGraph es₁) (maxEdgeWeight es₁) t := sup_comm _ _
    let qr := q.reverse.map (Hom.ofLE (le_of_eq hcomm))
    obtain ⟨w, q₂, q₁, _, hend⟩ := peel_sup_prefix qr
    have hw_V2 : V₂ w = true := by
      cases q₂.reverse with
      | nil => exact hzV2
      | cons hlast _ =>
        exact (adj_endpoints_in g.reg₂.edges_in
          ((thresholdGraph_adj_iff _ _ _ _ _).mp hlast).1).1
    have hw_N2 : s₂.treeNode w = true := by
      rcases hend with rfl | ⟨y, hwy1, _⟩
      · rcases Bool.or_eq_true _ _ |>.mp hu with hu1 | hu2
        · exact hs₂.boundary_sub w (g.seam_in_B₂ w (hs₁.nodes_sub w hu1) hw_V2)
        · exact hu2
      · have hw_V1 := (adj_endpoints_in g.reg₁.edges_in
          ((thresholdGraph_adj_iff _ _ _ _ _).mp hwy1).1).1
        exact hs₂.boundary_sub w (g.seam_in_B₂ w hw_V1 hw_V2)
    have htw : t ≤ h w := by
      cases q₂.reverse with
      | nil => exact htz
      | cons hlast _ =>
        rw [thresholdGraph_adj_iff] at hlast
        exact hlast.2.trans ((heightBounded_maxEdgeWeight g.reg₂.hb).le_left hlast.1)
    have hsr_zw_2 : SuperlevelReach (toSimpleGraph es₂) h (maxEdgeWeight es₂) t z w := by
      rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight g.reg₂.hb)]
      exact ⟨htz, htw, ⟨q₂⟩⟩
    obtain ⟨y, hyN2, hzy, hsr_yw_2⟩ := hs₂.outside_sufficient z w hzV2 hz2_f hw_N2 t hsr_zw_2
    have hsr_uw :
        SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u w := by
      rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_12),
        thresholdGraph_append]
      exact ⟨htu, htw, ⟨q₁.reverse.map (Hom.ofLE (le_of_eq hcomm.symm))⟩⟩
    have hsr_wy :
        SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t w y :=
      superlevelReach_append_inr g.reg₁.hb g.reg₂.hb
        (hsr_yw_2.symm (heightBounded_maxEdgeWeight g.reg₂.hb))
    exact ⟨y, by simp [hyN2], hzy, hsr_uw.trans (heightBounded_maxEdgeWeight hb_12) hsr_wy⟩

/-- Helper: a vertex already finalized inside tile 1 (`s₁.finalized x = some s`) cannot reach any
vertex outside tile 1 above height `s` in `es₁ ++ es₂`, so its `finalized_spec` lifts intact. -/
private theorem lift_finalized_left {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)}
    {B₁₂ : Fin n → Bool} (g : GluingSpec h V₁ B₁ es₁ V₂ B₂ es₂ B₁₂)
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁)
    {x : Fin n} {s : ℤ} (hfin : s₁.finalized x = some s) :
    (∃ y, (V₁ y || V₂ y) = true ∧ DomLt h x y ∧
      SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) s x y) ∧
    (∀ t, s < t → ∀ y,
      SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t x y →
      ¬ DomLt h x y) ∧
    (∀ t, s < t → ∀ b, B₁₂ b = true →
      ¬ SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t x b) := by
  have hb_12 : EdgeListHeightBounded h (es₁ ++ es₂) := (g.validRegion_union).hb
  have hspec := hs₁.finalized_spec x s hfin
  have hx_V1 : V₁ x = true := hs₁.finalized_in x s hfin
  -- Any superlevel walk from `x` at threshold `t > s` in `es₁ ++ es₂` cannot reach `B₁`, hence
  -- cannot leave `es₁`!
  have hstays_in_1 : ∀ {t : ℤ}, s < t → ∀ {y : Fin n},
      SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t x y →
      SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t x y := by
    intro t hst y hsr
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_12),
      thresholdGraph_append] at hsr
    obtain ⟨htx, hty, ⟨q⟩⟩ := hsr
    obtain ⟨w, q₁, q₂, _, hend⟩ := peel_sup_prefix q
    have hw_V1 : V₁ w = true := by
      cases q₁.reverse with
      | nil => exact hx_V1
      | cons hlast _ =>
        exact (adj_endpoints_in g.reg₁.edges_in
          ((thresholdGraph_adj_iff _ _ _ _ _).mp hlast).1).1
    have htw : t ≤ h w := by
      cases q₁.reverse with
      | nil => exact htx
      | cons hlast _ =>
        rw [thresholdGraph_adj_iff] at hlast
        exact hlast.2.trans ((heightBounded_maxEdgeWeight g.reg₁.hb).le_left hlast.1)
    have hsr_xw_1 : SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t x w := by
      rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight g.reg₁.hb)]
      exact ⟨htx, htw, ⟨q₁⟩⟩
    rcases hend with rfl | ⟨z, hwz2, _⟩
    · exact hsr_xw_1
    · exfalso
      have hw_V2 := (adj_endpoints_in g.reg₂.edges_in
        ((thresholdGraph_adj_iff _ _ _ _ _).mp hwz2).1).1
      exact hspec.2.2 t hst w (g.seam_in_B₁ w hw_V1 hw_V2) hsr_xw_1
  obtain ⟨y, hy1, hxy, hsr_xy⟩ := hspec.1
  refine ⟨⟨y, by simp [hy1], hxy, superlevelReach_append_inl g.reg₁.hb g.reg₂.hb hsr_xy⟩, ?_, ?_⟩
  · intro t hst z hrz
    exact hspec.2.1 t hst z (hstays_in_1 hst hrz)
  · intro t hst b hb12 hrb
    have hrb1 := hstays_in_1 hst hrb
    rcases g.outer_sub b hb12 with hb1 | hb2
    · exact hspec.2.2 t hst b hb1 hrb1
    · have hb_V1 : V₁ b = true := by
        rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight g.reg₁.hb)] at hrb1
        obtain ⟨q⟩ := hrb1.2.2
        cases q.reverse with
        | nil => exact hx_V1
        | cons hlast _ =>
          exact (adj_endpoints_in g.reg₁.edges_in
            ((thresholdGraph_adj_iff _ _ _ _ _).mp hlast).1).1
      exact hspec.2.2 t hst b (g.seam_in_B₁ b hb_V1 (g.reg₂.boundary_in b hb2)) hrb1

/-- **Section V.A Main Theorem — Merge Preserves `ValidSummary`**:
Merging two valid summaries of neighboring tile groups along a shared seam produces a valid
summary for the union region with the new outer boundary `B₁₂`. -/
theorem validSummary_mergeSummaries {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)} {s₂ : TileSummary n}
    {B₁₂ : Fin n → Bool} (g : GluingSpec h V₁ B₁ es₁ V₂ B₂ es₂ B₁₂)
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁) (hs₂ : ValidSummary h V₂ B₂ es₂ s₂) :
    ValidSummary h (fun x ↦ V₁ x || V₂ x) B₁₂ (es₁ ++ es₂) (mergeSummaries h B₁₂ s₁ s₂) := by
  let es_tr := s₁.treeEdges ++ s₂.treeEdges
  let st := waterSweep h B₁₂ es_tr
  have hb_t1 : EdgeListHeightBounded h s₁.treeEdges := fun e he ↦ (hs₁.edges_valid e he).2.2.2
  have hb_t2 : EdgeListHeightBounded h s₂.treeEdges := fun e he ↦ (hs₂.edges_valid e he).2.2.2
  have hb_tr : EdgeListHeightBounded h es_tr := fun e he ↦
    (List.mem_append.mp he).elim (hb_t1 e) (hb_t2 e)
  have hb_12 : EdgeListHeightBounded h (es₁ ++ es₂) := (g.validRegion_union).hb
  have hB12_N : ∀ x, B₁₂ x = true → (s₁.treeNode x || s₂.treeNode x) = true := by
    intro x hx
    rw [Bool.or_eq_true]
    exact (g.outer_sub x hx).imp (hs₁.boundary_sub x) (hs₂.boundary_sub x)
  have hN_V : ∀ x, (s₁.treeNode x || s₂.treeNode x) = true → (V₁ x || V₂ x) = true := by
    intro x hx
    rw [Bool.or_eq_true] at hx ⊢
    exact hx.imp (hs₁.nodes_sub x) (hs₂.nodes_sub x)
  -- The glued tree region `(N₁ ∪ N₂, B₁₂, es_tr)` is itself a `ValidRegion`!
  have reg_tr : ValidRegion h (fun x ↦ s₁.treeNode x || s₂.treeNode x) B₁₂ es_tr :=
    { hb := hb_tr
      edges_in := fun e he ↦ by
        rcases List.mem_append.mp he with h1 | h2
        · have hv := hs₁.edges_valid e h1
          exact ⟨by simp [hv.1], by simp [hv.2.1]⟩
        · have hv := hs₂.edges_valid e h2
          exact ⟨by simp [hv.1], by simp [hv.2.1]⟩
      boundary_in := hB12_N
      boundary_nonempty := g.outer_nonempty
      connected := fun u v hu hv ↦ by
        have hreach12 := g.validRegion_union.connected u v (hN_V u hu) (hN_V v hv)
        obtain ⟨p⟩ := hreach12
        have hsr12 : SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂))
            (walkMinWeight h (maxEdgeWeight (es₁ ++ es₂)) p) u v :=
          (superlevelReach_iff _ _ _ _ _ _).mpr ⟨p, le_rfl⟩
        have hsr_tr := (gluedTrees_superlevel_iff g hs₁ hs₂ hu hv _).mpr hsr12
        obtain ⟨q, _⟩ := (superlevelReach_iff _ _ _ _ _ _).mp hsr_tr
        exact ⟨q⟩ }
  have hsum_tr : ValidSummary h (fun x ↦ s₁.treeNode x || s₂.treeNode x) B₁₂ es_tr
      (buildTileSummary h B₁₂ es_tr) := validSummary_buildTileSummary reg_tr
  -- Symmetry helper for right tile finalization.
  have g_symm : GluingSpec h V₂ B₂ es₂ V₁ B₁ es₁ B₁₂ :=
    { reg₁ := g.reg₂
      reg₂ := g.reg₁
      seam_in_B₁ := fun x h2 h1 ↦ g.seam_in_B₂ x h1 h2
      seam_in_B₂ := fun x h2 h1 ↦ g.seam_in_B₁ x h1 h2
      seam_nonempty := by obtain ⟨s, h1, h2⟩ := g.seam_nonempty; exact ⟨s, h2, h1⟩
      outer_sub := fun x hx ↦ (g.outer_sub x hx).symm
      outer_nonempty := g.outer_nonempty }
  have hperm_es : (es₂ ++ es₁).Perm (es₁ ++ es₂) := List.perm_append_comm
  have hG_comm : toSimpleGraph (es₂ ++ es₁) = toSimpleGraph (es₁ ++ es₂) :=
    Cslib.Algorithms.Lean.Kruskal.Perm.toSimpleGraph_eq hperm_es
  have hW_comm : maxEdgeWeight (es₂ ++ es₁) = maxEdgeWeight (es₁ ++ es₂) :=
    funext (maxEdgeWeight_eq_of_perm hperm_es)
  refine
    { nodes_sub := fun x hx ↦ hN_V x (hsum_tr.nodes_sub x hx)
      boundary_sub := hsum_tr.boundary_sub
      edges_valid := hsum_tr.edges_valid
      edges_acyclic := hsum_tr.edges_acyclic
      tree_superlevel_iff := fun u v hu hv t ↦
        (hsum_tr.tree_superlevel_iff u v hu hv t).trans
          (gluedTrees_superlevel_iff g hs₁ hs₂ (hsum_tr.nodes_sub u hu)
            (hsum_tr.nodes_sub v hv) t)
      outside_sufficient := fun x w hxV hx_nt hw t hsr ↦ by
        have hwN : (s₁.treeNode w || s₂.treeNode w) = true := hsum_tr.nodes_sub w hw
        by_cases hxN : (s₁.treeNode x || s₂.treeNode x) = true
        · have hsr_tr := (gluedTrees_superlevel_iff g hs₁ hs₂ hxN hwN t).mpr hsr
          obtain ⟨y, hy, hxy, hsr_yw_tr⟩ :=
            hsum_tr.outside_sufficient x w hxN hx_nt hw t hsr_tr
          exact ⟨y, hy, hxy,
            (gluedTrees_superlevel_iff g hs₁ hs₂ (hsum_tr.nodes_sub y hy) hwN t).mp hsr_yw_tr⟩
        · have hxN_f : (s₁.treeNode x || s₂.treeNode x) = false := Bool.eq_false_iff.mpr hxN
          obtain ⟨x', hx'N, hxx', hsr_wx'⟩ := gluedTrees_outside_sufficient g hs₁ hs₂ hwN hxV hxN_f
            (hsr.symm (heightBounded_maxEdgeWeight hb_12))
          by_cases hx'st : st.treeNode x' = true
          · exact ⟨x', hx'st, hxx', hsr_wx'.symm (heightBounded_maxEdgeWeight hb_12)⟩
          · have hx'st_f : st.treeNode x' = false := Bool.eq_false_iff.mpr hx'st
            have hsr_x'w_tr := (gluedTrees_superlevel_iff g hs₁ hs₂ hx'N hwN t).mpr
              (hsr_wx'.symm (heightBounded_maxEdgeWeight hb_12))
            obtain ⟨y, hy, hx'y, hsr_yw_tr⟩ :=
              hsum_tr.outside_sufficient x' w hx'N hx'st_f hw t hsr_x'w_tr
            exact ⟨y, hy, hxx'.trans hx'y,
              (gluedTrees_superlevel_iff g hs₁ hs₂ (hsum_tr.nodes_sub y hy) hwN t).mp hsr_yw_tr⟩
      finalized_in := fun x s hfin ↦ by
        dsimp only [mergeSummaries] at hfin
        by_cases hxN : (s₁.treeNode x || s₂.treeNode x) = true
        · exact hN_V x hxN
        · simp only [Bool.eq_false_iff.mpr hxN, Bool.false_eq_true, ↓reduceIte] at hfin
          cases h1 : s₁.finalized x with
          | some s' =>
            have hx1 := hs₁.finalized_in x s' h1
            simp [hx1]
          | none =>
            rw [h1] at hfin
            change s₂.finalized x = some s at hfin
            have hx2 := hs₂.finalized_in x s hfin
            simp [hx2]
      treeNode_not_finalized := fun x hx ↦ by
        have hxN := hsum_tr.nodes_sub x hx
        dsimp only [mergeSummaries]
        simp only [hxN, ↓reduceIte]
        exact hsum_tr.treeNode_not_finalized x hx
      non_treeNode_finalized := fun x hxV hx_nt ↦ by
        dsimp only [mergeSummaries]
        by_cases hxN : (s₁.treeNode x || s₂.treeNode x) = true
        · simp only [hxN, ↓reduceIte]
          exact hsum_tr.non_treeNode_finalized x hxN hx_nt
        · simp only [Bool.eq_false_iff.mpr hxN, Bool.false_eq_true, ↓reduceIte]
          have ⟨hx1_nt, hx2_nt⟩ : s₁.treeNode x = false ∧ s₂.treeNode x = false := by
            simpa [Bool.or_eq_false_iff] using Bool.eq_false_iff.mpr hxN
          rcases Bool.or_eq_true _ _ |>.mp hxV with hx1 | hx2
          · obtain ⟨s, hs⟩ := hs₁.non_treeNode_finalized x hx1 hx1_nt
            exact ⟨s, by simp [hs]⟩
          · obtain ⟨s, hs⟩ := hs₂.non_treeNode_finalized x hx2 hx2_nt
            cases h1 : s₁.finalized x with
            | some s' => exact ⟨s', by simp⟩
            | none => exact ⟨s, by change s₂.finalized x = some s; exact hs⟩
      finalized_spec := fun x s hfin ↦ by
        dsimp only [mergeSummaries] at hfin
        by_cases hxN : (s₁.treeNode x || s₂.treeNode x) = true
        · simp only [hxN, ↓reduceIte] at hfin
          have hspec := hsum_tr.finalized_spec x s hfin
          obtain ⟨y, hyN, hxy, hsr_tr⟩ := hspec.1
          refine ⟨⟨y, hN_V y hyN, hxy,
            (gluedTrees_superlevel_iff g hs₁ hs₂ hxN hyN s).mp hsr_tr⟩, ?_, ?_⟩
          · intro t hst z hrz hxz
            by_cases hzN : (s₁.treeNode z || s₂.treeNode z) = true
            · exact hspec.2.1 t hst z ((gluedTrees_superlevel_iff g hs₁ hs₂ hxN hzN t).mpr hrz) hxz
            · have hzN_f : (s₁.treeNode z || s₂.treeNode z) = false := Bool.eq_false_iff.mpr hzN
              have hzV : (V₁ z || V₂ z) = true := by
                have hrz' := (superlevelReach_iff_thresholdReachable
                  (heightBounded_maxEdgeWeight hb_12) t x z).mp hrz
                obtain ⟨q⟩ := hrz'.2.2
                cases q.reverse with
                | nil => exact hN_V x hxN
                | cons hlast _ =>
                  rw [thresholdGraph_adj_iff] at hlast
                  exact (adj_endpoints_in (V_sub := fun y ↦ V₁ y || V₂ y)
                    g.validRegion_union.edges_in hlast.1).1
              obtain ⟨y', hy'N, hzy', hsr_xy'⟩ :=
                gluedTrees_outside_sufficient g hs₁ hs₂ hxN hzV hzN_f hrz
              exact hspec.2.1 t hst y'
                ((gluedTrees_superlevel_iff g hs₁ hs₂ hxN hy'N t).mpr hsr_xy') (hxz.trans hzy')
          · intro t hst b hb12 hrb
            exact hspec.2.2 t hst b hb12
              ((gluedTrees_superlevel_iff g hs₁ hs₂ hxN (hB12_N b hb12) t).mpr hrb)
        · simp only [Bool.eq_false_iff.mpr hxN, Bool.false_eq_true, ↓reduceIte] at hfin
          cases h1 : s₁.finalized x with
          | some s' =>
            rw [h1] at hfin
            change some s' = some s at hfin
            cases hfin
            exact lift_finalized_left g hs₁ h1
          | none =>
            rw [h1] at hfin
            change s₂.finalized x = some s at hfin
            have hright := lift_finalized_left g_symm hs₂ hfin
            rw [hG_comm, hW_comm] at hright
            obtain ⟨⟨y, hy21, hxy, hsr⟩, h2, h3⟩ := hright
            exact ⟨⟨y, by rw [Bool.or_comm]; exact hy21, hxy, hsr⟩, h2, h3⟩ }

/-! ### Top-Level Finalization and Exact Global Prominence -/

/-- **Section V.B Root Finalization Exactness**:
Given any `ValidSummary` covering the entire surface `V_all = fun _ ↦ true` of a connected
height-bounded elevation graph `(es_all, h)`, running `finalizeRootProminence h root` computes the
**exact global prominence** of EVERY vertex `x : Fin n`! -/
theorem finalizeRootProminence_exact {n : ℕ} {h : Fin n → ℤ} {B_all : Fin n → Bool}
    {es_all : List (WeightedEdge n ℤ)} {root : TileSummary n}
    (hb : EdgeListHeightBounded h es_all)
    (hconn : (toSimpleGraph es_all).Connected)
    (hvalid : ValidSummary h (fun _ ↦ true) B_all es_all root) (x : Fin n) :
    finalizeRootProminence h root x =
      prominence (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn x := by
  have hb_tr : EdgeListHeightBounded h root.treeEdges := fun e he ↦ (hvalid.edges_valid e he).2.2.2
  have hb_trs : EdgeListHeightBounded h (sortEdgesDesc root.treeEdges) :=
    fun e he ↦ hb_tr e ((sortEdgesDesc_perm root.treeEdges).subset he)
  have hG_tr := toSimpleGraph_sortEdgesDesc root.treeEdges
  have hW_tr := maxEdgeWeight_sortEdgesDesc root.treeEdges
  have inv_tr := sweepInv_waterSweep h (fun _ ↦ false) root.treeEdges hb_tr
  unfold finalizeRootProminence finalizeRoot
  by_cases hxN : root.treeNode x = true
  · simp only [hxN, ↓reduceIte]
    cases hfin : (waterSweep h (fun _ ↦ false) root.treeEdges).finalized x with
    | some s =>
      have hfin' : (waterSweepRun h (fun _ ↦ false) (sortEdgesDesc root.treeEdges)).finalized x =
          some s := by rwa [← waterSweep_eq_waterSweepRun]
      have hspec :=
        waterSweepRun_finalized_spec hb_trs (sortEdgesDesc_pairwise root.treeEdges) hfin'
      rw [hG_tr, hW_tr] at hspec
      obtain ⟨y, hxy, hsr_tr⟩ := hspec.1
      have hyN : root.treeNode y = true := by
        have hsr' := (superlevelReach_iff_thresholdReachable
          (heightBounded_maxEdgeWeight hb_tr) s x y).mp hsr_tr
        obtain ⟨q⟩ := hsr'.2.2
        cases q.reverse with
        | nil => exact hxN
        | cons hlast _ =>
          rw [thresholdGraph_adj_iff] at hlast
          exact (adj_endpoints_in (fun e he ↦ ⟨(hvalid.edges_valid e he).1,
            (hvalid.edges_valid e he).2.1⟩) hlast.1).1
      have hsr_all := (hvalid.tree_superlevel_iff x y hxN hyN s).mp hsr_tr
      have hkc : keyCol (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn x = s := by
        apply le_antisymm
        · by_contra hgt
          have hst : s < keyCol (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn x :=
            not_le.mp hgt
          set t := keyCol (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn x
          obtain ⟨z, hxz, hrz⟩ := (le_keyCol_iff (toSimpleGraph es_all) h (maxEdgeWeight es_all)
            hconn ⟨y, hxy⟩ t).mp le_rfl
          by_cases hzN : root.treeNode z = true
          · exact hspec.2.1 t hst z ((hvalid.tree_superlevel_iff x z hxN hzN t).mpr hrz) hxz
          · obtain ⟨y', hy'N, hzy', hsr_y'x⟩ := hvalid.outside_sufficient z x rfl
              (Bool.eq_false_iff.mpr hzN) hxN t (hrz.symm (heightBounded_maxEdgeWeight hb))
            exact hspec.2.1 t hst y'
              ((hvalid.tree_superlevel_iff x y' hxN hy'N t).mpr
                (hsr_y'x.symm (heightBounded_maxEdgeWeight hb))) (hxz.trans hzy')
        · rw [le_keyCol_iff (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn ⟨y, hxy⟩]
          exact ⟨y, hxy, hsr_all⟩
      rw [prominence_eq, hkc]
    | none =>
      -- `x` is unfinalized in the empty-boundary sweep on `root.treeEdges`, so `x` dominates every
      -- node in `root.treeNode`, and by `outside_sufficient`, every vertex in `Fin n`!
      have hmax_all : ∀ z : Fin n, ¬ DomLt h x z := by
        intro z hxz
        have hdom_N : ∀ y : Fin n, root.treeNode y = true → ¬ DomLt h x y := by
          intro y hyN hxy
          have hreach_all := hconn x y
          obtain ⟨p⟩ := hreach_all
          have hsr_all : SuperlevelReach (toSimpleGraph es_all) h (maxEdgeWeight es_all)
              (walkMinWeight h (maxEdgeWeight es_all) p) x y :=
            (superlevelReach_iff _ _ _ _ _ _).mpr ⟨p, le_rfl⟩
          have hsr_tr := (hvalid.tree_superlevel_iff x y hxN hyN _).mpr hsr_all
          obtain ⟨q, _⟩ := (superlevelReach_iff _ _ _ _ _ _).mp hsr_tr
          have hrel : (waterSweep h (fun _ ↦ false) root.treeEdges).part.rel x y = true := by
            rw [inv_tr.part_eq, rel_edgePartition_iff_reachable, hG_tr]
            exact ⟨q⟩
          rcases inv_tr.not_finalized_imp x hfin with ⟨_, hxd⟩ | ⟨htb, _⟩
          · rcases inv_tr.dom_max x y hrel with rfl | hlt
            · rw [← hxd] at hxy; exact domLt_irrefl h x hxy
            · rw [← hxd] at hlt; exact hxy.asymm hlt
          · obtain ⟨b, _, hbB⟩ := (inv_tr.touchesB_iff x).mp htb
            cases hbB
        by_cases hzN : root.treeNode z = true
        · exact hdom_N z hzN hxz
        · obtain ⟨p⟩ := hconn z x
          have hsr_zx : SuperlevelReach (toSimpleGraph es_all) h (maxEdgeWeight es_all)
              (walkMinWeight h (maxEdgeWeight es_all) p) z x :=
            (superlevelReach_iff _ _ _ _ _ _).mpr ⟨p, le_rfl⟩
          obtain ⟨y, hyN, hzy, _⟩ := hvalid.outside_sufficient z x rfl
            (Bool.eq_false_iff.mpr hzN) hxN _ hsr_zx
          exact hdom_N y hyN (hxz.trans hzy)
      exact (prominence_eq_height_of_globalMax _ _ _ hconn hmax_all).symm
  · -- `x` was already finalized as an inside peak in an earlier leaf or merge step!
    simp only [Bool.eq_false_iff.mpr hxN, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s, hs⟩ := hvalid.non_treeNode_finalized x rfl (Bool.eq_false_iff.mpr hxN)
    rw [hs]
    have hspec := hvalid.finalized_spec x s hs
    obtain ⟨y, _, hxy, hsr_xy⟩ := hspec.1
    have hkc : keyCol (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn x = s := by
      apply le_antisymm
      · by_contra hgt
        have hst : s < keyCol (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn x :=
          not_le.mp hgt
        obtain ⟨z, hxz, hrz⟩ := (le_keyCol_iff (toSimpleGraph es_all) h (maxEdgeWeight es_all)
          hconn ⟨y, hxy⟩ _).mp le_rfl
        exact hspec.2.1 _ hst z hrz hxz
      · rw [le_keyCol_iff (toSimpleGraph es_all) h (maxEdgeWeight es_all) hconn ⟨y, hxy⟩]
        exact ⟨y, hxy, hsr_xy⟩
    rw [prominence_eq, hkc]

/-! ### Active-Node & Edge-Count Bounds for Merging (Section V.B, line 249) -/

/-- Number of active nodes retained in a `TileSummary`. -/
def TileSummary.numNodes {n : ℕ} (s : TileSummary n) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ s.treeNode x = true).card

/-- A valid tile tree on `k` active nodes has at most `k - 1` edges (exact forest bound: every
non-active vertex is an isolated component in `edgePartition sum.treeEdges`). -/
theorem tileSummary_treeEdges_length_le {n : ℕ} {h : Fin n → ℤ} {V_sub B_sub : Fin n → Bool}
    {es_sub : List (WeightedEdge n ℤ)} {sum : TileSummary n}
    (hvalid : ValidSummary h V_sub B_sub es_sub sum) :
    sum.treeEdges.length ≤ sum.numNodes := by
  have hacyc := hvalid.edges_acyclic
  unfold Cslib.Algorithms.Lean.Kruskal.IsAcyclic IsAcyclicFrom at hacyc
  rw [Partition.numComponents_discrete] at hacyc
  change (edgePartition sum.treeEdges).numComponents + sum.treeEdges.length = n at hacyc
  -- Every vertex `x` with `sum.treeNode x = false` is isolated in `edgePartition sum.treeEdges`,
  -- contributing its own singleton component `{x}`!
  let nonNodes := Finset.univ.filter fun x : Fin n ↦ sum.treeNode x = false
  have hclass_sing : ∀ x ∈ nonNodes, (edgePartition sum.treeEdges).classOf x = {x} := by
    intro x hx
    have hxf : sum.treeNode x = false := (Finset.mem_filter.mp hx).2
    ext y
    rw [Partition.mem_classOf, Finset.mem_singleton, rel_edgePartition_iff_reachable]
    constructor
    · intro hreach
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => rfl
      | cons hadj _ =>
        exfalso
        obtain ⟨f, hf, hfs, _⟩ := exists_mem_eq_maxEdgeWeight hadj
        have hfv := hvalid.edges_valid f hf
        rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
        rcases hfs with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [h1, hxf] at hfv; cases hfv.1
        · rw [h2, hxf] at hfv; cases hfv.2.1
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  have hsub : nonNodes.image (fun x ↦ ({x} : Finset (Fin n))) ⊆
      (edgePartition sum.treeEdges).components := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [← hclass_sing x hx]
    exact Partition.classOf_mem_components _ x
  have hcard_ge : nonNodes.card ≤ (edgePartition sum.treeEdges).numComponents := by
    have hinj : Set.InjOn (fun x : Fin n ↦ ({x} : Finset (Fin n))) (nonNodes : Set (Fin n)) :=
      fun _ _ _ _ h ↦ Finset.singleton_injective h
    calc
      nonNodes.card = (nonNodes.image (fun x ↦ ({x} : Finset (Fin n)))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (edgePartition sum.treeEdges).components.card := Finset.card_le_card hsub
      _ = (edgePartition sum.treeEdges).numComponents := rfl
  have hpart_card : sum.numNodes + nonNodes.card = n := by
    unfold TileSummary.numNodes
    have hdisj : Disjoint (Finset.univ.filter fun x : Fin n ↦ sum.treeNode x = true) nonNodes := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun x : Fin n ↦ sum.treeNode x = true) ∪ nonNodes =
        Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, nonNodes]
      cases sum.treeNode x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Merging two valid tile trees with `N` total distinct nodes processes at most `2 * N` edges
(Section V.B, line 249). -/
theorem merge_treeEdges_length_le {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)} {s₂ : TileSummary n}
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁) (hs₂ : ValidSummary h V₂ B₂ es₂ s₂) :
    (s₁.treeEdges ++ s₂.treeEdges).length ≤
      2 * (Finset.univ.filter fun x : Fin n ↦ (s₁.treeNode x || s₂.treeNode x) = true).card := by
  have h1 := tileSummary_treeEdges_length_le hs₁
  have h2 := tileSummary_treeEdges_length_le hs₂
  have hsub1 : s₁.numNodes ≤
      (Finset.univ.filter fun x : Fin n ↦ (s₁.treeNode x || s₂.treeNode x) = true).card :=
    Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [hx]
  have hsub2 : s₂.numNodes ≤
      (Finset.univ.filter fun x : Fin n ↦ (s₁.treeNode x || s₂.treeNode x) = true).card :=
    Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [hx]
  rw [List.length_append]
  omega

/-- The active nodes surviving a merge are a subset of the union of input active nodes, so
`(mergeSummaries h B₁₂ s₁ s₂).numNodes ≤ s₁.numNodes + s₂.numNodes`. -/
theorem mergeSummaries_numNodes_le {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)} {s₂ : TileSummary n}
    {B₁₂ : Fin n → Bool} (g : GluingSpec h V₁ B₁ es₁ V₂ B₂ es₂ B₁₂)
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁) (hs₂ : ValidSummary h V₂ B₂ es₂ s₂) :
    (mergeSummaries h B₁₂ s₁ s₂).numNodes ≤ s₁.numNodes + s₂.numNodes := by
  have hB12_N : ∀ x, B₁₂ x = true → (s₁.treeNode x || s₂.treeNode x) = true := fun x hx ↦
    Bool.or_eq_true _ _ |>.mpr ((g.outer_sub x hx).imp (hs₁.boundary_sub x) (hs₂.boundary_sub x))
  have hb_tr : EdgeListHeightBounded h (s₁.treeEdges ++ s₂.treeEdges) := fun e he ↦
    (List.mem_append.mp he).elim (fun h1 ↦ (hs₁.edges_valid e h1).2.2.2)
      (fun h2 ↦ (hs₂.edges_valid e h2).2.2.2)
  have hsub : (Finset.univ.filter fun x : Fin n ↦ (mergeSummaries h B₁₂ s₁ s₂).treeNode x = true) ⊆
      (Finset.univ.filter fun x : Fin n ↦ s₁.treeNode x = true) ∪
      (Finset.univ.filter fun x : Fin n ↦ s₂.treeNode x = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_contra hnot
    push Not at hnot
    have h1 : s₁.treeNode x = false := Bool.eq_false_iff.mpr hnot.1
    have h2 : s₂.treeNode x = false := Bool.eq_false_iff.mpr hnot.2
    have hBx : B₁₂ x = false := by
      by_contra hbt
      have := hB12_N x (Bool.eq_true_of_not_eq_false hbt)
      simp [h1, h2] at this
    have hno : ∀ e ∈ s₁.treeEdges ++ s₂.treeEdges, e.u ≠ x ∧ e.v ≠ x := by
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · have hv := hs₁.edges_valid e he1
        exact ⟨(fun hu ↦ by rw [hu, h1] at hv; cases hv.1),
          (fun hv' ↦ by rw [hv', h1] at hv; cases hv.2.1)⟩
      · have hv := hs₂.edges_valid e he2
        exact ⟨(fun hu ↦ by rw [hu, h2] at hv; cases hv.1),
          (fun hv' ↦ by rw [hv', h2] at hv; cases hv.2.1)⟩
    have hiso := (waterSweep_isolated h B₁₂ (s₁.treeEdges ++ s₂.treeEdges) hb_tr hBx hno).1
    change (waterSweep h B₁₂ (s₁.treeEdges ++ s₂.treeEdges)).treeNode x = true at hx
    rw [hiso] at hx
    cases hx
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end Papers.arxiv_2607_26496
