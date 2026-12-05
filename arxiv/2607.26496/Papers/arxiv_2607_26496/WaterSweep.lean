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
import Mathlib.Tactic.Linarith

/-!
# Water Sweep Algorithm and Global Prominence Correctness (Section III)

This module formalizes the water sweep algorithm and its core loop invariants from Section III of
Dumitrescu and Diac, *An Efficient Algorithm for Computing Mountain Prominence in Almost Linear
Time* (`arXiv:2607.26496`, `main.tex`):

- Executable water sweep state (`SweepState`), single-edge merge step (`sweepStep`), and unified
  global/tiled sweep (`waterSweepRun`, `waterSweep`) built on
  `Cslib.DataStructure.DisjointSet.Partition` and `Cslib.Algorithms.Lean.Kruskal.WeightedEdge`.
- Structural loop invariant (`SweepInv`, `sweepInv_waterSweepRun`, `sweepInv_waterSweep`) and
  monotonicity across sweep suffixes (`foldl_sweepStep_treeNode_mono`,
  `foldl_sweepStep_treeEdges_subset`, `foldl_sweepStep_finalized_mono`).
- Exact characterization of finalized inside peaks (`waterSweepRun_finalized_spec`).
- **Section III correctness (`waterSweep_global_correct`)**: on a connected surface with empty
  boundary, the water sweep computes the exact `keyCol` and `prominence` of every non-global peak,
  leaving the unique global maximum unfinalized with prominence equal to its height.
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal

/-! ### Water Sweep Algorithm -/

section Algorithm

/-- State of the water sweep algorithm on `Fin n` (Sections III.B, IV.A, IV.C, V.A):
tracks the disjoint-set island partition, dominant peak and boundary-touching flag of each island,
finalized key cols of inside peaks, weighted edges of the saved tile tree, and tree-node mask. -/
@[ext]
structure SweepState (n : ℕ) where
  /-- Current connected-component partition of islands. -/
  part : Partition n
  /-- Dominant vertex (maximum under `DomLt h`) of each vertex's current island. -/
  dom : Fin n → Fin n
  /-- Whether each vertex's current island touches the tile boundary `B`. -/
  touchesB : Fin n → Bool
  /-- Key col recorded for finalized peaks (`none` if still active or global max). -/
  finalized : Fin n → Option ℤ
  /-- Weighted tree edges accumulated for boundary vertices and outside peaks. -/
  treeEdges : List (WeightedEdge n ℤ)
  /-- Indicator of vertices included in the tile tree (boundary vertices and outside peaks). -/
  treeNode : Fin n → Bool

/-- Initial water sweep state: every vertex is a singleton island, with boundary mask `B`. -/
def SweepState.init {n : ℕ} (B : Fin n → Bool) : SweepState n where
  part := Partition.discrete n
  dom := id
  touchesB := B
  finalized := fun _ ↦ none
  treeEdges := []
  treeNode := B

/-- One step of the water sweep algorithm processing a single weighted edge `e` (Sections III.B,
IV.A, IV.C): if `e.u` and `e.v` lie in distinct islands, merge them, finalize the lower dominant
peak if its island does not touch the boundary, or emit a weighted tree edge otherwise. -/
def sweepStep {n : ℕ} (h : Fin n → ℤ) (st : SweepState n) (e : WeightedEdge n ℤ) :
    SweepState n :=
  if st.part.rel e.u e.v then
    st
  else
    let d₁ := st.dom e.u
    let d₂ := st.dom e.v
    let b₁ := st.touchesB e.u
    let b₂ := st.touchesB e.v
    let dLo := if DomLt h d₁ d₂ then d₁ else d₂
    let dHi := if DomLt h d₁ d₂ then d₂ else d₁
    let bLo := if DomLt h d₁ d₂ then b₁ else b₂
    let bHi := if DomLt h d₁ d₂ then b₂ else b₁
    let inMerged (x : Fin n) : Bool := st.part.rel x e.u || st.part.rel x e.v
    { part := st.part.merge e.u e.v
      dom := fun x ↦ if inMerged x then dHi else st.dom x
      touchesB := fun x ↦ if inMerged x then (bLo || bHi) else st.touchesB x
      finalized := fun x ↦
        if !bLo && x == dLo then some e.weight else st.finalized x
      treeEdges :=
        if bLo then ⟨dLo, dHi, e.weight⟩ :: st.treeEdges else st.treeEdges
      treeNode := fun x ↦
        if bLo && (x == dLo || x == dHi) then true else st.treeNode x }

/-- Run the water sweep over an already-ordered list of weighted edges. -/
def waterSweepRun {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) : SweepState n :=
  es.foldl (sweepStep h) (SweepState.init B)

/-- Run the full water sweep algorithm: sort `es` in nonincreasing weight order, then fold
`sweepStep` starting from `SweepState.init B`. -/
def waterSweep {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) : SweepState n :=
  waterSweepRun h B (sortEdgesDesc es)

/-- `waterSweep` executes `waterSweepRun` on the descending-weight sorted edge list. -/
theorem waterSweep_eq_waterSweepRun {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) :
    waterSweep h B es = waterSweepRun h B (sortEdgesDesc es) := by
  rfl

/-- Initial `treeNode` mask equals the tile boundary `B`. -/
theorem sweepState_init_treeNode {n : ℕ} (B : Fin n → Bool) (x : Fin n) :
    (SweepState.init B).treeNode x = B x := by
  rfl

/-- Initial `part` is the discrete partition on `Fin n`. -/
theorem sweepState_init_part {n : ℕ} (B : Fin n → Bool) :
    (SweepState.init B).part = Partition.discrete n := by
  rfl

/-- Running `waterSweepRun` on the empty edge list returns `SweepState.init B`. -/
theorem waterSweepRun_nil {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool) :
    waterSweepRun h B [] = SweepState.init B := by
  rfl

/-- Running `waterSweepRun` on `es₁ ++ es₂` folds `es₂` over the state after `es₁`. -/
theorem waterSweepRun_append {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es₁ es₂ : List (WeightedEdge n ℤ)) :
    waterSweepRun h B (es₁ ++ es₂) = es₂.foldl (sweepStep h) (waterSweepRun h B es₁) := by
  unfold waterSweepRun
  exact List.foldl_append

/-- Appending one edge `e` to `waterSweepRun` applies one `sweepStep`. -/
theorem waterSweepRun_snoc {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (e : WeightedEdge n ℤ) :
    waterSweepRun h B (es ++ [e]) = sweepStep h (waterSweepRun h B es) e := by
  rw [waterSweepRun_append]
  rfl

/-- `sweepStep` ignores edges whose endpoints are already in the same component. -/
theorem sweepStep_of_rel {n : ℕ} (h : Fin n → ℤ) (st : SweepState n) (e : WeightedEdge n ℤ)
    (hrel : st.part.rel e.u e.v = true) :
    sweepStep h st e = st := by
  unfold sweepStep
  simp [hrel]

/-- When `e.u` and `e.v` lie in distinct components, `sweepStep` merges their partition classes. -/
theorem sweepStep_part_of_not_rel {n : ℕ} (h : Fin n → ℤ) (st : SweepState n)
    (e : WeightedEdge n ℤ) (hrel : st.part.rel e.u e.v = false) :
    (sweepStep h st e).part = st.part.merge e.u e.v := by
  unfold sweepStep
  simp [hrel]

/-- Exact update of `treeNode` during a merging `sweepStep`. -/
theorem sweepStep_treeNode_of_not_rel {n : ℕ} (h : Fin n → ℤ) (st : SweepState n)
    (e : WeightedEdge n ℤ) (hrel : st.part.rel e.u e.v = false) (x : Fin n) :
    (sweepStep h st e).treeNode x =
      let d₁ := st.dom e.u
      let d₂ := st.dom e.v
      let dLo := if DomLt h d₁ d₂ then d₁ else d₂
      let dHi := if DomLt h d₁ d₂ then d₂ else d₁
      let bLo := if DomLt h d₁ d₂ then st.touchesB e.u else st.touchesB e.v
      if bLo && (x == dLo || x == dHi) then true else st.treeNode x := by
  unfold sweepStep
  simp [hrel]

/-- Every saved tree edge emitted during `waterSweepRun h B l` has weight at least any lower bound
`t` on the weights of edges in `l`. -/
theorem waterSweepRun_treeEdges_weight_ge {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (l : List (WeightedEdge n ℤ)) (t : ℤ) (hl : ∀ g ∈ l, t ≤ g.weight) :
    ∀ g ∈ (waterSweepRun h B l).treeEdges, t ≤ g.weight := by
  induction l using List.reverseRecOn with
  | nil => intro g hg; cases hg
  | append_singleton l' a ih =>
    rw [waterSweepRun_snoc]
    intro g hg
    have hl' : ∀ x ∈ l', t ≤ x.weight := fun x hx ↦ hl x (List.mem_append_left _ hx)
    have ha : t ≤ a.weight := hl a (List.mem_append_right _ List.mem_cons_self)
    unfold sweepStep at hg
    split at hg
    · exact ih hl' g hg
    · dsimp only at hg
      by_cases hcond :
          (if DomLt h ((waterSweepRun h B l').dom a.u) ((waterSweepRun h B l').dom a.v)
            then (waterSweepRun h B l').touchesB a.u
            else (waterSweepRun h B l').touchesB a.v) = true
      · simp only [hcond, ↓reduceIte, List.mem_cons] at hg
        rcases hg with rfl | hg'
        · exact ha
        · exact ih hl' g hg'
      · simp only [hcond] at hg
        exact ih hl' g hg

end Algorithm

/-! ### Core Loop Invariants of the Water Sweep -/

section Invariants

private theorem edgePartition_cons_eq_merge {n : ℕ} (e : WeightedEdge n ℤ)
    (fs : List (WeightedEdge n ℤ)) :
    edgePartition (e :: fs) = (edgePartition fs).merge e.u e.v := by
  have hperm : (e :: fs).Perm (fs ++ [e]) := (List.perm_append_singleton e fs).symm
  have h1 : edgePartition (e :: fs) = edgePartition (fs ++ [e]) := by
    rw [edgePartition_eq_iff_reachable_eq,
      Cslib.Algorithms.Lean.Kruskal.Perm.toSimpleGraph_eq hperm]
  rw [h1]
  simp [edgePartition, edgePartitionFrom]

private theorem exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (hreach : G.Reachable u v) (hne : u ≠ v) : ∃ w : V, G.Adj u w := by
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Comprehensive structural invariant maintained by `waterSweepRun h B pre` after processing a
prefix `pre` of weighted edges from a height-bounded list. -/
structure SweepInv {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (pre : List (WeightedEdge n ℤ)) (st : SweepState n) : Prop where
  /-- Component partition matches `edgePartition pre`. -/
  part_eq : st.part = edgePartition pre
  /-- `dom x` belongs to `x`'s current component. -/
  dom_rel : ∀ x, st.part.rel x (st.dom x) = true
  /-- `dom x` is the unique `DomLt h`-maximum of `x`'s current component. -/
  dom_max : ∀ x y, st.part.rel x y = true → y = st.dom x ∨ DomLt h y (st.dom x)
  /-- `touchesB x` is true iff `x`'s current component contains a boundary vertex. -/
  touchesB_iff : ∀ x, st.touchesB x = true ↔ ∃ b, st.part.rel x b = true ∧ B b = true
  /-- Every boundary vertex is a tree node. -/
  boundary_treeNode : ∀ x, B x = true → st.treeNode x = true
  /-- Every tree node lies in a boundary-touching component. -/
  treeNode_touchesB : ∀ x, st.treeNode x = true → st.touchesB x = true
  /-- Every boundary-touching component's dominant vertex is a tree node. -/
  dom_treeNode_of_touchesB : ∀ x, st.touchesB x = true → st.treeNode (st.dom x) = true
  /-- Tree nodes are never finalized as inside peaks. -/
  treeNode_not_finalized : ∀ x, st.treeNode x = true → st.finalized x = none
  /-- Golden partition invariant: every non-finalized vertex is either its component's dominant
  vertex (when interior) or a tree node (when touching the boundary). -/
  not_finalized_imp : ∀ x, st.finalized x = none →
    (st.touchesB x = false ∧ x = st.dom x) ∨ (st.touchesB x = true ∧ st.treeNode x = true)
  /-- Finalized vertices are strictly dominated by their current component's dominant vertex. -/
  finalized_domLt : ∀ x s, st.finalized x = some s → DomLt h x (st.dom x)
  /-- Every tree edge connects two distinct tree nodes, is height-bounded, and is witnessed by a
  superlevel walk in `pre`. -/
  treeEdges_valid : ∀ e ∈ st.treeEdges,
    st.treeNode e.u = true ∧ st.treeNode e.v = true ∧ e.u ≠ e.v ∧
      e.weight ≤ min (h e.u) (h e.v) ∧
      SuperlevelReach (toSimpleGraph pre) h (maxEdgeWeight pre) e.weight e.u e.v
  /-- Tree edges are acyclic (simple-graph forest with no duplicates or loops). -/
  treeEdges_acyclic : IsAcyclic st.treeEdges
  /-- Two tree nodes are connected in the saved tree iff they lie in the same island of `part`. -/
  treeEdges_conn : ∀ u v, st.treeNode u = true → st.treeNode v = true →
    ((toSimpleGraph st.treeEdges).Reachable u v ↔ st.part.rel u v = true)

private theorem sweepInv_init {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool) :
    SweepInv h B [] (SweepState.init B) where
  part_eq := rfl
  dom_rel x := by simp [SweepState.init]
  dom_max x y hxy := by
    simp only [SweepState.init, Partition.rel_discrete_eq_true] at hxy ⊢
    exact Or.inl hxy.symm
  touchesB_iff x := by
    simp only [SweepState.init, Partition.rel_discrete_eq_true]
    exact ⟨fun hx ↦ ⟨x, rfl, hx⟩, fun ⟨b, hxb, hb⟩ ↦ hxb ▸ hb⟩
  boundary_treeNode _ hx := hx
  treeNode_touchesB _ hx := hx
  dom_treeNode_of_touchesB _ hx := hx
  treeNode_not_finalized _ _ := rfl
  not_finalized_imp x _ := by
    cases hx : B x
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨hx, hx⟩
  finalized_domLt _ _ hs := by cases hs
  treeEdges_valid _ he := by cases he
  treeEdges_acyclic := by simp [SweepState.init, Cslib.Algorithms.Lean.Kruskal.IsAcyclic]
  treeEdges_conn u v _ _ := by
    simp [SweepState.init, toSimpleGraph_nil]

/-- `dom` is constant on equivalence classes of `st.part`. -/
theorem SweepInv.dom_eq_of_rel {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {pre : List (WeightedEdge n ℤ)} {st : SweepState n} (inv : SweepInv h B pre st)
    {x y : Fin n} (hxy : st.part.rel x y = true) :
    st.dom x = st.dom y := by
  have h1 : st.part.rel x (st.dom y) = true := st.part.trans hxy (inv.dom_rel y)
  have h2 : st.part.rel y (st.dom x) = true := st.part.trans (st.part.symm hxy) (inv.dom_rel x)
  rcases inv.dom_max x (st.dom y) h1 with heq | hlt1
  · exact heq.symm
  · rcases inv.dom_max y (st.dom x) h2 with heq | hlt2
    · exact heq
    · exact absurd hlt1 hlt2.asymm

/-- `touchesB` is constant on equivalence classes of `st.part`. -/
theorem SweepInv.touchesB_eq_of_rel {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {pre : List (WeightedEdge n ℤ)} {st : SweepState n} (inv : SweepInv h B pre st)
    {x y : Fin n} (hxy : st.part.rel x y = true) :
    st.touchesB x = st.touchesB y := by
  apply Bool.eq_iff_iff.mpr
  rw [inv.touchesB_iff, inv.touchesB_iff]
  exact ⟨fun ⟨b, hxb, hb⟩ ↦ ⟨b, st.part.trans (st.part.symm hxy) hxb, hb⟩,
    fun ⟨b, hyb, hb⟩ ↦ ⟨b, st.part.trans hxy hyb, hb⟩⟩

private theorem treeNode_of_treeEdges_adj {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {pre : List (WeightedEdge n ℤ)} {st : SweepState n} (inv : SweepInv h B pre st)
    {u v : Fin n} (hadj : (toSimpleGraph st.treeEdges).Adj u v) :
    st.treeNode u = true := by
  have hm := ((toSimpleGraph_adj st.treeEdges u v).mp hadj).1
  rw [List.mem_map] at hm
  obtain ⟨f, hf, hfs⟩ := hm
  have hfv := inv.treeEdges_valid f hf
  rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hfs
  rcases hfs with ⟨hfu, _⟩ | ⟨_, hfv'⟩
  · exact hfu ▸ hfv.1
  · exact hfv' ▸ hfv.2.1

/-- Appending an edge `e` preserves superlevel reachability in `toSimpleGraph`. -/
private theorem superlevelReach_snoc {n : ℕ} {h : Fin n → ℤ}
    {pre : List (WeightedEdge n ℤ)} {e : WeightedEdge n ℤ}
    (hb : EdgeListHeightBounded h (pre ++ [e]))
    {t : ℤ} {u v : Fin n}
    (hr : SuperlevelReach (toSimpleGraph pre) h (maxEdgeWeight pre) t u v) :
    SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e])) t u v := by
  have hb_pre : EdgeListHeightBounded h pre := fun f hf ↦ hb f (List.mem_append_left _ hf)
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb_pre)] at hr
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb)]
  refine ⟨hr.1, hr.2.1, ?_⟩
  have hle : thresholdGraph (toSimpleGraph pre) (maxEdgeWeight pre) t ≤
      thresholdGraph (toSimpleGraph (pre ++ [e])) (maxEdgeWeight (pre ++ [e])) t := by
    intro a b hab
    rw [thresholdGraph_adj_iff] at hab ⊢
    obtain ⟨f, hf, hfs, hfw⟩ := exists_mem_eq_maxEdgeWeight hab.1
    have hf' : f ∈ pre ++ [e] := List.mem_append_left _ hf
    refine ⟨(toSimpleGraph_adj _ _ _).mpr
      ⟨List.mem_map.mpr ⟨f, hf', hfs⟩, hab.1.ne⟩, ?_⟩
    exact hab.2.trans (hfw ▸ hfs ▸ weight_le_maxEdgeWeight hf')
  exact hr.2.2.mono hle

/-- Every edge `e ∈ es` gives superlevel reachability between its endpoints at weight `e.weight`. -/
private theorem superlevelReach_of_mem {n : ℕ} {h : Fin n → ℤ}
    {es : List (WeightedEdge n ℤ)} (hb : EdgeListHeightBounded h es)
    {e : WeightedEdge n ℤ} (he : e ∈ es) :
    SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) e.weight e.u e.v := by
  by_cases huv : e.u = e.v
  · rw [huv]
    exact superlevelReach_refl _ _ _ ((hb e he).trans (min_le_right _ _))
  · have hadj : (toSimpleGraph es).Adj e.u e.v :=
      (toSimpleGraph_adj es e.u e.v).mpr ⟨List.mem_map.mpr ⟨e, he, rfl⟩, huv⟩
    rw [superlevelReach_iff]
    refine ⟨Walk.cons hadj Walk.nil, ?_⟩
    rw [walkMinWeight_cons, walkMinWeight_nil, le_min_iff]
    exact ⟨weight_le_maxEdgeWeight he, (hb e he).trans (min_le_right _ _)⟩

/-- Vertices in the same component of `edgePartition pre` are superlevel-reachable at any lower
bound `t` of all edge weights in `pre`. -/
private theorem superlevelReach_of_part_rel {n : ℕ} {h : Fin n → ℤ}
    {pre : List (WeightedEdge n ℤ)} (hb : EdgeListHeightBounded h pre)
    {t : ℤ} (hge : ∀ f ∈ pre, t ≤ f.weight)
    {u v : Fin n} (hrel : (edgePartition pre).rel u v = true) (hu : t ≤ h u) (hv : t ≤ h v) :
    SuperlevelReach (toSimpleGraph pre) h (maxEdgeWeight pre) t u v := by
  rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb)]
  refine ⟨hu, hv, ?_⟩
  have hreach : (toSimpleGraph pre).Reachable u v :=
    (rel_edgePartition_iff_reachable pre u v).mp hrel
  have hle : toSimpleGraph pre ≤ thresholdGraph (toSimpleGraph pre) (maxEdgeWeight pre) t := by
    intro a b hab
    rw [thresholdGraph_adj_iff]
    obtain ⟨f, hf, hfs, hfw⟩ := exists_mem_eq_maxEdgeWeight hab
    exact ⟨hab, (hge f hf).trans (le_of_eq hfw)⟩
  exact hreach.mono hle

/-- Step preservation for `SweepInv` when processing the next edge `e` of a nonincreasing-weight
edge list. -/
private theorem sweepInv_step {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {pre : List (WeightedEdge n ℤ)} {e : WeightedEdge n ℤ} {st : SweepState n}
    (inv : SweepInv h B pre st)
    (hb : EdgeListHeightBounded h (pre ++ [e]))
    (hge : ∀ f ∈ pre, e.weight ≤ f.weight) :
    SweepInv h B (pre ++ [e]) (sweepStep h st e) := by
  have hb_pre : EdgeListHeightBounded h pre := fun f hf ↦ hb f (List.mem_append_left _ hf)
  have hbe : e.weight ≤ min (h e.u) (h e.v) := hb e (List.mem_append_right _ List.mem_cons_self)
  have hpart_snoc : edgePartition (pre ++ [e]) = st.part.merge e.u e.v := by
    rw [inv.part_eq]
    simp [edgePartition, edgePartitionFrom]
  by_cases hrel : st.part.rel e.u e.v = true
  · rw [sweepStep_of_rel h st e hrel]
    have hpeq : st.part = edgePartition (pre ++ [e]) := by
      rw [hpart_snoc, Partition.merge_of_rel hrel]
    exact
      { part_eq := hpeq
        dom_rel := inv.dom_rel
        dom_max := inv.dom_max
        touchesB_iff := inv.touchesB_iff
        boundary_treeNode := inv.boundary_treeNode
        treeNode_touchesB := inv.treeNode_touchesB
        dom_treeNode_of_touchesB := inv.dom_treeNode_of_touchesB
        treeNode_not_finalized := inv.treeNode_not_finalized
        not_finalized_imp := inv.not_finalized_imp
        finalized_domLt := inv.finalized_domLt
        treeEdges_valid := fun f hf ↦ by
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.treeEdges_valid f hf
          exact ⟨h1, h2, h3, h4, superlevelReach_snoc hb h5⟩
        treeEdges_acyclic := inv.treeEdges_acyclic
        treeEdges_conn := inv.treeEdges_conn }
  · have hrel_false : st.part.rel e.u e.v = false := Bool.eq_false_iff.mpr hrel
    set d₁ := st.dom e.u
    set d₂ := st.dom e.v
    set b₁ := st.touchesB e.u
    set b₂ := st.touchesB e.v
    set dLo := if DomLt h d₁ d₂ then d₁ else d₂
    set dHi := if DomLt h d₁ d₂ then d₂ else d₁
    set bLo := if DomLt h d₁ d₂ then b₁ else b₂
    set bHi := if DomLt h d₁ d₂ then b₂ else b₁
    set inMerged : Fin n → Bool := fun x ↦ st.part.rel x e.u || st.part.rel x e.v
    have hd_ne : d₁ ≠ d₂ := by
      intro heq
      have h1 : st.part.rel e.u d₁ = true := inv.dom_rel e.u
      have h2 : st.part.rel e.v d₂ = true := inv.dom_rel e.v
      exact hrel (st.part.trans h1 (heq ▸ st.part.symm h2))
    have hlt_lo_hi : DomLt h dLo dHi := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, dHi, h12, ↓reduceIte]
      · simp only [dLo, dHi, h12, ↓reduceIte]
        rcases domLt_trichotomous h d₁ d₂ with hlt | heq | hgt
        · exact absurd hlt h12
        · exact absurd heq hd_ne
        · exact hgt
    have hdLo_in : inMerged dLo = true := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, h12, ↓reduceIte, inMerged, Bool.or_eq_true]
        exact Or.inl (st.part.symm (inv.dom_rel e.u))
      · simp only [dLo, h12, ↓reduceIte, inMerged, Bool.or_eq_true]
        exact Or.inr (st.part.symm (inv.dom_rel e.v))
    have hdHi_in : inMerged dHi = true := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dHi, h12, ↓reduceIte, inMerged, Bool.or_eq_true]
        exact Or.inr (st.part.symm (inv.dom_rel e.v))
      · simp only [dHi, h12, ↓reduceIte, inMerged, Bool.or_eq_true]
        exact Or.inl (st.part.symm (inv.dom_rel e.u))
    have hdLo_not_rel_hi : st.part.rel dLo dHi = false := by
      by_contra hnr
      have ht : st.part.rel dLo dHi = true := Bool.eq_true_of_not_eq_false hnr
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, dHi, h12, ↓reduceIte] at ht
        exact hrel (st.part.trans (inv.dom_rel e.u)
          (st.part.trans ht (st.part.symm (inv.dom_rel e.v))))
      · simp only [dLo, dHi, h12, ↓reduceIte] at ht
        exact hrel (st.part.trans (inv.dom_rel e.u)
          (st.part.trans (st.part.symm ht) (st.part.symm (inv.dom_rel e.v))))
    have hinMerged_iff : ∀ x,
        inMerged x = true ↔ st.part.rel x e.u = true ∨ st.part.rel x e.v = true := by
      intro x; simp [inMerged]
    have hmerge_iff : ∀ x y, (st.part.merge e.u e.v).rel x y = true ↔
        st.part.rel x y = true ∨ (inMerged x = true ∧ inMerged y = true) := by
      intro x y
      rw [Partition.rel_merge_eq_true, hinMerged_iff, hinMerged_iff]
      constructor
      · rintro (hxy | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩)
        · exact Or.inl hxy
        · exact Or.inr ⟨Or.inl hxu, Or.inr (st.part.symm hyv)⟩
        · exact Or.inr ⟨Or.inr hxv, Or.inl (st.part.symm hyu)⟩
      · rintro (hxy | ⟨hxu | hxv, hyu | hyv⟩)
        · exact Or.inl hxy
        · exact Or.inl (st.part.trans hxu (st.part.symm hyu))
        · exact Or.inr (Or.inl ⟨hxu, st.part.symm hyv⟩)
        · exact Or.inr (Or.inr ⟨hxv, st.part.symm hyu⟩)
        · exact Or.inl (st.part.trans hxv (st.part.symm hyv))
    have hst_eq : sweepStep h st e =
        { part := st.part.merge e.u e.v
          dom := fun x ↦ if inMerged x then dHi else st.dom x
          touchesB := fun x ↦ if inMerged x then (bLo || bHi) else st.touchesB x
          finalized := fun x ↦
            if !bLo && x == dLo then some e.weight else st.finalized x
          treeEdges :=
            if bLo then ⟨dLo, dHi, e.weight⟩ :: st.treeEdges else st.treeEdges
          treeNode := fun x ↦
            if bLo && (x == dLo || x == dHi) then true else st.treeNode x } := by
      unfold sweepStep
      simp [hrel_false, d₁, d₂, b₁, b₂, dLo, dHi, bLo, bHi, inMerged]
    have hdLo_dom : st.dom dLo = dLo := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, h12, ↓reduceIte]
        exact (inv.dom_eq_of_rel (inv.dom_rel e.u)).symm
      · simp only [dLo, h12, ↓reduceIte]
        exact (inv.dom_eq_of_rel (inv.dom_rel e.v)).symm
    have hdHi_dom : st.dom dHi = dHi := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dHi, h12, ↓reduceIte]
        exact (inv.dom_eq_of_rel (inv.dom_rel e.v)).symm
      · simp only [dHi, h12, ↓reduceIte]
        exact (inv.dom_eq_of_rel (inv.dom_rel e.u)).symm
    have hbLo_eq : st.touchesB dLo = bLo := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, bLo, h12, ↓reduceIte]
        exact (inv.touchesB_eq_of_rel (inv.dom_rel e.u)).symm
      · simp only [dLo, bLo, h12, ↓reduceIte]
        exact (inv.touchesB_eq_of_rel (inv.dom_rel e.v)).symm
    have hbHi_eq : st.touchesB dHi = bHi := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dHi, bHi, h12, ↓reduceIte]
        exact (inv.touchesB_eq_of_rel (inv.dom_rel e.v)).symm
      · simp only [dHi, bHi, h12, ↓reduceIte]
        exact (inv.touchesB_eq_of_rel (inv.dom_rel e.u)).symm
    have hdom_in_eq : ∀ x, inMerged x = true → st.dom x = dLo ∨ st.dom x = dHi := by
      intro x hx
      rw [hinMerged_iff] at hx
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, dHi, h12, ↓reduceIte]
        exact hx.imp (fun h1 ↦ inv.dom_eq_of_rel h1) (fun h2 ↦ inv.dom_eq_of_rel h2)
      · simp only [dLo, dHi, h12, ↓reduceIte]
        exact (hx.imp (fun h1 ↦ inv.dom_eq_of_rel h1) (fun h2 ↦ inv.dom_eq_of_rel h2)).symm
    have hdom_le_hi : ∀ x, inMerged x = true → x = dHi ∨ DomLt h x dHi := by
      intro x hx
      rcases inv.dom_max x x (st.part.refl x) with hxd | hxd
      · rcases hdom_in_eq x hx with heq | heq
        · exact Or.inr (hxd ▸ heq ▸ hlt_lo_hi)
        · exact Or.inl (hxd.trans heq)
      · rcases hdom_in_eq x hx with heq | heq
        · exact Or.inr ((heq ▸ hxd).trans hlt_lo_hi)
        · exact Or.inr (heq ▸ hxd)
    have hheight_lo : e.weight ≤ h dLo := by
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, h12, ↓reduceIte]
        have hu : h e.u ≤ h d₁ := by
          rcases inv.dom_max e.u e.u (st.part.refl e.u) with heq | hlt
          · exact le_of_eq (congrArg h heq)
          · exact hlt.height_le
        exact (hbe.trans (min_le_left _ _)).trans hu
      · simp only [dLo, h12, ↓reduceIte]
        have hv : h e.v ≤ h d₂ := by
          rcases inv.dom_max e.v e.v (st.part.refl e.v) with heq | hlt
          · exact le_of_eq (congrArg h heq)
          · exact hlt.height_le
        exact (hbe.trans (min_le_right _ _)).trans hv
    have hheight_hi : e.weight ≤ h dHi := hheight_lo.trans hlt_lo_hi.height_le
    have hreach_lo_hi :
        SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight dLo dHi := by
      have hsr_e : SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight e.u e.v := superlevelReach_of_mem hb (List.mem_append_right _ List.mem_cons_self)
      have hsr_u : SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight d₁ e.u :=
        superlevelReach_snoc hb (superlevelReach_of_part_rel hb_pre hge
          (inv.part_eq ▸ st.part.symm (inv.dom_rel e.u))
          (by
            have hu : h e.u ≤ h d₁ := by
              rcases inv.dom_max e.u e.u (st.part.refl e.u) with heq | hlt
              · exact le_of_eq (congrArg h heq)
              · exact hlt.height_le
            exact (hbe.trans (min_le_left _ _)).trans hu)
          (hbe.trans (min_le_left _ _)))
      have hsr_v : SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight e.v d₂ :=
        superlevelReach_snoc hb (superlevelReach_of_part_rel hb_pre hge
          (inv.part_eq ▸ inv.dom_rel e.v)
          (hbe.trans (min_le_right _ _))
          (by
            have hv : h e.v ≤ h d₂ := by
              rcases inv.dom_max e.v e.v (st.part.refl e.v) with heq | hlt
              · exact le_of_eq (congrArg h heq)
              · exact hlt.height_le
            exact (hbe.trans (min_le_right _ _)).trans hv))
      have hsr_12 := (hsr_u.trans (heightBounded_maxEdgeWeight hb) hsr_e).trans
        (heightBounded_maxEdgeWeight hb) hsr_v
      by_cases h12 : DomLt h d₁ d₂
      · simp only [dLo, dHi, h12, ↓reduceIte]; exact hsr_12
      · simp only [dLo, dHi, h12, ↓reduceIte]
        exact hsr_12.symm (heightBounded_maxEdgeWeight hb)
    rw [hst_eq]
    refine
      { part_eq := hpart_snoc.symm
        dom_rel := fun x ↦ ?_
        dom_max := fun x y hxy ↦ ?_
        touchesB_iff := fun x ↦ ?_
        boundary_treeNode := fun x hx ↦ ?_
        treeNode_touchesB := fun x hx ↦ ?_
        dom_treeNode_of_touchesB := fun x hx ↦ ?_
        treeNode_not_finalized := fun x hx ↦ ?_
        not_finalized_imp := fun x hx ↦ ?_
        finalized_domLt := fun x s hx ↦ ?_
        treeEdges_valid := fun f hf ↦ ?_
        treeEdges_acyclic := ?_
        treeEdges_conn := fun u v hu hv ↦ ?_ }
    · -- dom_rel
      dsimp only
      by_cases hx : inMerged x = true
      · simp only [hx, ↓reduceIte]
        exact (hmerge_iff x dHi).mpr (Or.inr ⟨hx, hdHi_in⟩)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact (hmerge_iff x (st.dom x)).mpr (Or.inl (inv.dom_rel x))
    · -- dom_max
      dsimp only
      rw [hmerge_iff] at hxy
      by_cases hx : inMerged x = true
      · simp only [hx, ↓reduceIte]
        have hy : inMerged y = true := by
          rcases hxy with hxy | ⟨_, hy⟩
          · rw [hinMerged_iff] at hx ⊢
            exact hx.imp (fun h1 ↦ st.part.trans (st.part.symm hxy) h1)
              (fun h2 ↦ st.part.trans (st.part.symm hxy) h2)
          · exact hy
        exact hdom_le_hi y hy
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        rcases hxy with hxy | ⟨hx', _⟩
        · exact inv.dom_max x y hxy
        · exact absurd hx' hx
    · -- touchesB_iff
      dsimp only
      by_cases hx : inMerged x = true
      · simp only [hx, ↓reduceIte, Bool.or_eq_true]
        constructor
        · rintro (hbLo | hbHi)
          · rw [← hbLo_eq, inv.touchesB_iff] at hbLo
            obtain ⟨b, hdb, hbB⟩ := hbLo
            have hb_in : inMerged b = true := by
              rw [hinMerged_iff] at hdLo_in ⊢
              exact hdLo_in.imp (fun h1 ↦ st.part.trans (st.part.symm hdb) h1)
                (fun h2 ↦ st.part.trans (st.part.symm hdb) h2)
            exact ⟨b, (hmerge_iff x b).mpr (Or.inr ⟨hx, hb_in⟩), hbB⟩
          · rw [← hbHi_eq, inv.touchesB_iff] at hbHi
            obtain ⟨b, hdb, hbB⟩ := hbHi
            have hb_in : inMerged b = true := by
              rw [hinMerged_iff] at hdHi_in ⊢
              exact hdHi_in.imp (fun h1 ↦ st.part.trans (st.part.symm hdb) h1)
                (fun h2 ↦ st.part.trans (st.part.symm hdb) h2)
            exact ⟨b, (hmerge_iff x b).mpr (Or.inr ⟨hx, hb_in⟩), hbB⟩
        · rintro ⟨b, hxb, hbB⟩
          rw [hmerge_iff] at hxb
          have hb_in : inMerged b = true := by
            rcases hxb with hxb | ⟨_, hb'⟩
            · rw [hinMerged_iff] at hx ⊢
              exact hx.imp (fun h1 ↦ st.part.trans (st.part.symm hxb) h1)
                (fun h2 ↦ st.part.trans (st.part.symm hxb) h2)
            · exact hb'
          have hbt : st.touchesB b = true := (inv.touchesB_iff b).mpr ⟨b, st.part.refl b, hbB⟩
          rcases hdom_in_eq b hb_in with heq | heq
          · left
            rw [← hbLo_eq, ← heq, ← inv.touchesB_eq_of_rel (inv.dom_rel b)]
            exact hbt
          · right
            rw [← hbHi_eq, ← heq, ← inv.touchesB_eq_of_rel (inv.dom_rel b)]
            exact hbt
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        rw [inv.touchesB_iff]
        constructor
        · rintro ⟨b, hxb, hbB⟩
          exact ⟨b, (hmerge_iff x b).mpr (Or.inl hxb), hbB⟩
        · rintro ⟨b, hxb, hbB⟩
          rw [hmerge_iff] at hxb
          rcases hxb with hxb | ⟨hx', _⟩
          · exact ⟨b, hxb, hbB⟩
          · exact absurd hx' hx
    · -- boundary_treeNode
      dsimp only
      split
      · rfl
      · exact inv.boundary_treeNode x hx
    · -- treeNode_touchesB
      dsimp only at hx ⊢
      by_cases hcond : (bLo && (x == dLo || x == dHi)) = true
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hbLo, rfl | rfl⟩
        · simp [hdLo_in, hbLo]
        · simp [hdHi_in, hbLo]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hx
        have htx := inv.treeNode_touchesB x hx
        by_cases hxin : inMerged x = true
        · simp only [hxin, ↓reduceIte, Bool.or_eq_true]
          rcases hdom_in_eq x hxin with heq | heq
          · left; rw [← hbLo_eq, ← heq, ← inv.touchesB_eq_of_rel (inv.dom_rel x)]; exact htx
          · right; rw [← hbHi_eq, ← heq, ← inv.touchesB_eq_of_rel (inv.dom_rel x)]; exact htx
        · simp [hxin, htx]
    · -- dom_treeNode_of_touchesB
      dsimp only at hx ⊢
      by_cases hxin : inMerged x = true
      · simp only [hxin, ↓reduceIte] at hx ⊢
        simp only [Bool.or_eq_true] at hx
        rcases hx with hbLo | hbHi
        · simp [hbLo]
        · by_cases hbLo' : bLo = true
          · simp [hbLo']
          · simp only [hbLo', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have := inv.dom_treeNode_of_touchesB dHi (hbHi_eq.trans hbHi)
            rwa [hdHi_dom] at this
      · simp only [hxin, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        split
        · rfl
        · exact inv.dom_treeNode_of_touchesB x hx
    · -- treeNode_not_finalized
      dsimp only at hx ⊢
      by_cases hbLo' : bLo = true
      · simp only [hbLo', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hxd : x = dLo ∨ x = dHi
        · rcases hxd with rfl | rfl
          · have ht := inv.dom_treeNode_of_touchesB dLo (hbLo_eq.trans hbLo')
            rw [hdLo_dom] at ht
            exact inv.treeNode_not_finalized dLo ht
          · cases hf : st.finalized dHi with
            | none => rfl
            | some s =>
              have hlt := inv.finalized_domLt dHi s hf
              rw [hdHi_dom] at hlt
              exact absurd hlt (domLt_irrefl h dHi)
        · simp only [hbLo', Bool.true_and, Bool.or_eq_true, beq_iff_eq, hxd, ↓reduceIte] at hx
          exact inv.treeNode_not_finalized x hx
      · have hbLo_f : bLo = false := Bool.eq_false_iff.mpr hbLo'
        simp only [hbLo_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
        simp only [hbLo_f, Bool.not_false, Bool.true_and, beq_iff_eq]
        have hne_lo : x ≠ dLo := by
          intro hxeq
          subst hxeq
          have ht := inv.treeNode_touchesB dLo hx
          rw [hbLo_eq] at ht
          exact hbLo' ht
        simp [hne_lo, inv.treeNode_not_finalized x hx]
    · -- not_finalized_imp
      dsimp only at hx ⊢
      by_cases hxin : inMerged x = true
      · simp only [hxin, ↓reduceIte]
        have hfin_old : st.finalized x = none := by
          by_cases hc : (!bLo && x == dLo) = true
          · simp [hc] at hx
          · simpa [hc] using hx
        have hnot_dLo_if_int : bLo = false → x ≠ dLo := by
          intro hbLo_f hxeq
          subst hxeq
          simp [hbLo_f] at hx
        rcases inv.not_finalized_imp x hfin_old with ⟨htf, hxd⟩ | ⟨htt, htn⟩
        · rcases hdom_in_eq x hxin with heq | heq
          · have hxeq : x = dLo := hxd.trans heq
            have hbLo_f : bLo = false := by rw [← hbLo_eq, ← hxeq]; exact htf
            exact absurd hxeq (hnot_dLo_if_int hbLo_f)
          · have hxeq : x = dHi := hxd.trans heq
            have hbHi_f : bHi = false := by rw [← hbHi_eq, ← hxeq]; exact htf
            cases hbLo_val : bLo
            · exact Or.inl ⟨by simp [hbHi_f], hxeq⟩
            · exact Or.inr ⟨by simp, by simp [hxeq]⟩
        · have hbh : (bLo || bHi) = true := by
            rcases hdom_in_eq x hxin with heq | heq
            · rw [Bool.or_eq_true]; left
              rw [← hbLo_eq, ← heq, ← inv.touchesB_eq_of_rel (inv.dom_rel x)]; exact htt
            · rw [Bool.or_eq_true]; right
              rw [← hbHi_eq, ← heq, ← inv.touchesB_eq_of_rel (inv.dom_rel x)]; exact htt
          refine Or.inr ⟨hbh, ?_⟩
          split
          · rfl
          · exact htn
      · simp only [hxin, Bool.false_eq_true, ↓reduceIte]
        have hne_lo : x ≠ dLo := fun hxeq ↦ hxin (hxeq ▸ hdLo_in)
        have hfin_old : st.finalized x = none := by
          simpa [hne_lo] using hx
        rcases inv.not_finalized_imp x hfin_old with ⟨htf, hxd⟩ | ⟨htt, htn⟩
        · exact Or.inl ⟨htf, hxd⟩
        · refine Or.inr ⟨htt, ?_⟩
          split
          · rfl
          · exact htn
    · -- finalized_domLt
      dsimp only at hx ⊢
      by_cases hcond : (!bLo && x == dLo) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨_, rfl⟩
        simp [hdLo_in, hlt_lo_hi]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hx
        have hlt_old := inv.finalized_domLt x s hx
        by_cases hxin : inMerged x = true
        · simp only [hxin, ↓reduceIte]
          rcases hdom_in_eq x hxin with heq | heq
          · exact (heq ▸ hlt_old).trans hlt_lo_hi
          · exact heq ▸ hlt_old
        · simp [hxin, hlt_old]
    · -- treeEdges_valid
      dsimp only at hf ⊢
      by_cases hbLo' : bLo = true
      · simp only [hbLo', ↓reduceIte, List.mem_cons] at hf
        rcases hf with rfl | hf
        · refine ⟨by simp [hbLo'], by simp [hbLo'], hlt_lo_hi.ne,
            le_min hheight_lo hheight_hi, hreach_lo_hi⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := inv.treeEdges_valid f hf
          refine ⟨?_, ?_, h3, h4, superlevelReach_snoc hb h5⟩
          · split <;> [rfl; exact h1]
          · split <;> [rfl; exact h2]
      · simp only [hbLo', Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨h1, h2, h3, h4, h5⟩ := inv.treeEdges_valid f hf
        refine ⟨?_, ?_, h3, h4, superlevelReach_snoc hb h5⟩
        · split <;> [rfl; exact h1]
        · split <;> [rfl; exact h2]
    · -- treeEdges_acyclic
      dsimp only
      by_cases hbLo' : bLo = true
      · simp only [hbLo', ↓reduceIte]
        have hnot_reach : ¬ (toSimpleGraph st.treeEdges).Reachable dLo dHi := by
          intro hreach
          have htdLo : st.treeNode dLo = true := by
            have := inv.dom_treeNode_of_touchesB dLo (hbLo_eq.trans hbLo')
            rwa [hdLo_dom] at this
          by_cases htdHi : st.treeNode dHi = true
          · have hrel_lh := (inv.treeEdges_conn dLo dHi htdLo htdHi).mp hreach
            rw [hdLo_not_rel_hi] at hrel_lh
            cases hrel_lh
          · obtain ⟨y, hxy⟩ := exists_adj_of_reachable_ne hreach.symm hlt_lo_hi.ne.symm
            exact htdHi (treeNode_of_treeEdges_adj inv hxy)
        have hnr : (edgePartition st.treeEdges).rel dLo dHi = false := by
          by_contra htr
          exact hnot_reach ((rel_edgePartition_iff_reachable st.treeEdges dLo dHi).mp
            (Bool.eq_true_of_not_eq_false htr))
        have hold := inv.treeEdges_acyclic
        unfold Cslib.Algorithms.Lean.Kruskal.IsAcyclic IsAcyclicFrom at hold ⊢
        change (edgePartition st.treeEdges).numComponents + st.treeEdges.length =
          (Partition.discrete n).numComponents at hold
        change (edgePartition (⟨dLo, dHi, e.weight⟩ :: st.treeEdges)).numComponents +
          (⟨dLo, dHi, e.weight⟩ :: st.treeEdges).length = (Partition.discrete n).numComponents
        have hnc := Partition.numComponents_merge_of_not_rel hnr
        rw [edgePartition_cons_eq_merge, List.length_cons]
        dsimp only
        omega
      · simp only [hbLo', Bool.false_eq_true, ↓reduceIte]
        exact inv.treeEdges_acyclic
    · -- treeEdges_conn
      dsimp only at hu hv ⊢
      by_cases hbLo' : bLo = true
      · simp only [hbLo', ↓reduceIte]
        have htdLo : st.treeNode dLo = true := by
          have := inv.dom_treeNode_of_touchesB dLo (hbLo_eq.trans hbLo')
          rwa [hdLo_dom] at this
        have hnode_class : ∀ x,
            (if bLo && (x == dLo || x == dHi) then true else st.treeNode x) = true →
            st.treeNode x = true ∨ x = dHi := by
          intro x hx
          by_cases hcond : (bLo && (x == dLo || x == dHi)) = true
          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
            rcases hcond.2 with rfl | rfl
            · exact Or.inl htdLo
            · exact Or.inr rfl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hx
            exact Or.inl hx
        have hrel_new : ∀ a b,
            (toSimpleGraph (⟨dLo, dHi, e.weight⟩ :: st.treeEdges)).Reachable a b ↔
            (toSimpleGraph st.treeEdges).Reachable a b ∨
              ((toSimpleGraph st.treeEdges).Reachable a dLo ∧
                (toSimpleGraph st.treeEdges).Reachable dHi b) ∨
              ((toSimpleGraph st.treeEdges).Reachable a dHi ∧
                (toSimpleGraph st.treeEdges).Reachable dLo b) := by
          intro a b
          rw [← rel_edgePartition_iff_reachable, edgePartition_cons_eq_merge,
            Partition.rel_merge_eq_true, rel_edgePartition_iff_reachable,
            rel_edgePartition_iff_reachable, rel_edgePartition_iff_reachable,
            rel_edgePartition_iff_reachable, rel_edgePartition_iff_reachable]
        have h_old_or_hi : ∀ x, st.treeNode x = true ∨ x = dHi →
            (st.part.rel x dHi = true → (toSimpleGraph st.treeEdges).Reachable x dHi) ∧
            (st.part.rel x dLo = true → (toSimpleGraph st.treeEdges).Reachable x dLo) := by
          intro x hx
          rcases hx with htx | rfl
          · constructor
            · intro hrel_hi
              have htb : st.touchesB dHi = true :=
                (inv.touchesB_eq_of_rel hrel_hi).symm.trans (inv.treeNode_touchesB x htx)
              have htdHi : st.treeNode dHi = true := by
                have := inv.dom_treeNode_of_touchesB dHi htb
                rwa [hdHi_dom] at this
              exact (inv.treeEdges_conn x dHi htx htdHi).mpr hrel_hi
            · intro hrel_lo
              exact (inv.treeEdges_conn x dLo htx htdLo).mpr hrel_lo
          · constructor
            · intro _; exact Reachable.refl dHi
            · intro hrel_lo
              rw [st.part.rel_comm, hdLo_not_rel_hi] at hrel_lo
              cases hrel_lo
        have h_tree_imp_part : ∀ a b,
            (st.treeNode a = true ∨ a = dHi) → (st.treeNode b = true ∨ b = dHi) →
            (toSimpleGraph st.treeEdges).Reachable a b → st.part.rel a b = true := by
          intro a b ha hb' hab
          rcases ha with hta | rfl
          · rcases hb' with htb | rfl
            · exact (inv.treeEdges_conn a b hta htb).mp hab
            · by_cases htdHi : st.treeNode dHi = true
              · exact (inv.treeEdges_conn a dHi hta htdHi).mp hab
              · by_cases ha_eq : a = dHi
                · exact ha_eq ▸ st.part.refl dHi
                · exfalso
                  obtain ⟨y, hxy⟩ := exists_adj_of_reachable_ne hab.symm (Ne.symm ha_eq)
                  exact htdHi (treeNode_of_treeEdges_adj inv hxy)
          · rcases hb' with htb | rfl
            · by_cases htdHi : st.treeNode dHi = true
              · exact (inv.treeEdges_conn dHi b htdHi htb).mp hab
              · by_cases hb_eq : dHi = b
                · exact hb_eq ▸ st.part.refl dHi
                · exfalso
                  obtain ⟨y, hxy⟩ := exists_adj_of_reachable_ne hab hb_eq
                  exact htdHi (treeNode_of_treeEdges_adj inv hxy)
            · exact st.part.refl dHi
        have hu' := hnode_class u hu
        have hv' := hnode_class v hv
        rw [hrel_new u v, hmerge_iff u v]
        constructor
        · rintro (huv | ⟨hul, hhv⟩ | ⟨huh, hlv⟩)
          · exact Or.inl (h_tree_imp_part u v hu' hv' huv)
          · have h1 := h_tree_imp_part u dLo hu' (Or.inl htdLo) hul
            have h2 := h_tree_imp_part dHi v (Or.inr rfl) hv' hhv
            refine Or.inr ⟨?_, ?_⟩
            · rw [hinMerged_iff] at hdLo_in ⊢
              exact hdLo_in.imp (fun h' ↦ st.part.trans h1 h') (fun h' ↦ st.part.trans h1 h')
            · rw [hinMerged_iff] at hdHi_in ⊢
              exact hdHi_in.imp (fun h' ↦ st.part.trans (st.part.symm h2) h')
                (fun h' ↦ st.part.trans (st.part.symm h2) h')
          · have h1 := h_tree_imp_part u dHi hu' (Or.inr rfl) huh
            have h2 := h_tree_imp_part dLo v (Or.inl htdLo) hv' hlv
            refine Or.inr ⟨?_, ?_⟩
            · rw [hinMerged_iff] at hdHi_in ⊢
              exact hdHi_in.imp (fun h' ↦ st.part.trans h1 h') (fun h' ↦ st.part.trans h1 h')
            · rw [hinMerged_iff] at hdLo_in ⊢
              exact hdLo_in.imp (fun h' ↦ st.part.trans (st.part.symm h2) h')
                (fun h' ↦ st.part.trans (st.part.symm h2) h')
        · rintro (huv | ⟨huin, hvin⟩)
          · left
            rcases hu' with htu | rfl
            · rcases hv' with htv | rfl
              · exact (inv.treeEdges_conn u v htu htv).mpr huv
              · exact (h_old_or_hi u (Or.inl htu)).1 huv
            · exact ((h_old_or_hi v hv').1 (st.part.symm huv)).symm
          · rcases hdom_in_eq u huin with hul | huh <;>
              rcases hdom_in_eq v hvin with hvl | hvh
            · left
              have h1 := (h_old_or_hi u hu').2 (hul ▸ inv.dom_rel u)
              have h2 := (h_old_or_hi v hv').2 (hvl ▸ inv.dom_rel v)
              exact h1.trans h2.symm
            · right; left
              exact ⟨(h_old_or_hi u hu').2 (hul ▸ inv.dom_rel u),
                ((h_old_or_hi v hv').1 (hvh ▸ inv.dom_rel v)).symm⟩
            · right; right
              exact ⟨(h_old_or_hi u hu').1 (huh ▸ inv.dom_rel u),
                ((h_old_or_hi v hv').2 (hvl ▸ inv.dom_rel v)).symm⟩
            · left
              have h1 := (h_old_or_hi u hu').1 (huh ▸ inv.dom_rel u)
              have h2 := (h_old_or_hi v hv').1 (hvh ▸ inv.dom_rel v)
              exact h1.trans h2.symm
      · simp only [hbLo', Bool.false_eq_true, ↓reduceIte]
        simp only [hbLo', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hu hv
        rw [inv.treeEdges_conn u v hu hv, hmerge_iff]
        refine ⟨Or.inl, fun h ↦ h.elim id ?_⟩
        rintro ⟨huin, hvin⟩
        have h_in_hi : ∀ x,
            st.treeNode x = true → inMerged x = true → st.part.rel x dHi = true := by
          intro x htx hxin
          rcases hdom_in_eq x hxin with heq | heq
          · have hxt := inv.treeNode_touchesB x htx
            have := inv.touchesB_eq_of_rel (inv.dom_rel x)
            rw [heq, hbLo_eq, hxt] at this
            exact absurd this.symm hbLo'
          · exact heq ▸ inv.dom_rel x
        exact st.part.trans (h_in_hi u hu huin) (st.part.symm (h_in_hi v hv hvin))

/-- `waterSweepRun` maintains `SweepInv` on every height-bounded nonincreasing-weight edge list. -/
theorem sweepInv_waterSweepRun {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ))
    (hb : EdgeListHeightBounded h es)
    (hsort : es.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight)) :
    SweepInv h B es (waterSweepRun h B es) := by
  induction es using List.reverseRecOn with
  | nil => exact sweepInv_init h B
  | append_singleton pre e ih =>
    rw [waterSweepRun_snoc]
    have hb_pre : EdgeListHeightBounded h pre := fun f hf ↦ hb f (List.mem_append_left _ hf)
    have hsort_pre : pre.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) :=
      (List.pairwise_append.mp hsort).1
    have hge : ∀ f ∈ pre, e.weight ≤ f.weight := fun f hf ↦
      (List.pairwise_append.mp hsort).2.2 f hf e List.mem_cons_self
    exact sweepInv_step (ih hb_pre hsort_pre) hb hge

/-- `waterSweep` maintains `SweepInv` on `sortEdgesDesc es` for any height-bounded edge list `es`.
-/
theorem sweepInv_waterSweep {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) (hb : EdgeListHeightBounded h es) :
    SweepInv h B (sortEdgesDesc es) (waterSweep h B es) :=
  sweepInv_waterSweepRun h B (sortEdgesDesc es)
    (fun e he ↦ hb e ((sortEdgesDesc_perm es).subset he))
    (sortEdgesDesc_pairwise es)

/-! ### Monotonicity Across Suffixes of the Water Sweep -/

private theorem sweepStep_treeNode_mono {n : ℕ} (h : Fin n → ℤ) (st : SweepState n)
    (e : WeightedEdge n ℤ) {x : Fin n} (hx : st.treeNode x = true) :
    (sweepStep h st e).treeNode x = true := by
  unfold sweepStep
  split
  · exact hx
  · dsimp only
    by_cases hcond :
        ((if DomLt h (st.dom e.u) (st.dom e.v) then st.touchesB e.u else st.touchesB e.v) &&
          (x == (if DomLt h (st.dom e.u) (st.dom e.v) then st.dom e.u else st.dom e.v) ||
           x == (if DomLt h (st.dom e.u) (st.dom e.v) then st.dom e.v else st.dom e.u))) = true
    · simp [hcond]
    · simp [hcond, hx]

private theorem sweepStep_treeEdges_subset {n : ℕ} (h : Fin n → ℤ) (st : SweepState n)
    (e : WeightedEdge n ℤ) {f : WeightedEdge n ℤ} (hf : f ∈ st.treeEdges) :
    f ∈ (sweepStep h st e).treeEdges := by
  unfold sweepStep
  split
  · exact hf
  · dsimp only
    by_cases hcond :
        (if DomLt h (st.dom e.u) (st.dom e.v) then st.touchesB e.u else st.touchesB e.v) = true
    · simp only [hcond, ↓reduceIte]; exact List.mem_cons_of_mem _ hf
    · simp only [hcond]; exact hf

private theorem sweepStep_finalized_mono {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {pre : List (WeightedEdge n ℤ)} {st : SweepState n} (inv : SweepInv h B pre st)
    (e : WeightedEdge n ℤ) {x : Fin n} {s : ℤ} (hx : st.finalized x = some s) :
    (sweepStep h st e).finalized x = some s := by
  unfold sweepStep
  split
  · exact hx
  · dsimp only
    by_cases hcond :
        (!(if DomLt h (st.dom e.u) (st.dom e.v) then st.touchesB e.u else st.touchesB e.v) &&
          x == (if DomLt h (st.dom e.u) (st.dom e.v) then st.dom e.u else st.dom e.v)) = true
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hdom_x : st.dom x = x := by
        rw [hcond.2]
        split
        · exact (inv.dom_eq_of_rel (inv.dom_rel e.u)).symm
        · exact (inv.dom_eq_of_rel (inv.dom_rel e.v)).symm
      have hlt := inv.finalized_domLt x s hx
      rw [hdom_x] at hlt
      exact domLt_irrefl h x hlt
    · simp only [hcond]; exact hx

/-- Tree-node membership is monotone under folding additional sweep steps. -/
theorem foldl_sweepStep_treeNode_mono {n : ℕ} (h : Fin n → ℤ)
    (suff : List (WeightedEdge n ℤ)) (st : SweepState n) {x : Fin n} (hx : st.treeNode x = true) :
    (suff.foldl (sweepStep h) st).treeNode x = true := by
  induction suff generalizing st with
  | nil => exact hx
  | cons e t ih => exact ih (sweepStep h st e) (sweepStep_treeNode_mono h st e hx)

/-- Saved tree edges are monotone under folding additional sweep steps. -/
theorem foldl_sweepStep_treeEdges_subset {n : ℕ} (h : Fin n → ℤ)
    (suff : List (WeightedEdge n ℤ)) (st : SweepState n) {f : WeightedEdge n ℤ}
    (hf : f ∈ st.treeEdges) :
    f ∈ (suff.foldl (sweepStep h) st).treeEdges := by
  induction suff generalizing st with
  | nil => exact hf
  | cons e t ih => exact ih (sweepStep h st e) (sweepStep_treeEdges_subset h st e hf)

/-- Finalized peak key-col assignments are never overwritten by later sweep steps. -/
theorem foldl_sweepStep_finalized_mono {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {pre suff : List (WeightedEdge n ℤ)}
    (hb : EdgeListHeightBounded h (pre ++ suff))
    (hsort : (pre ++ suff).Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight))
    {x : Fin n} {s : ℤ} (hx : (waterSweepRun h B pre).finalized x = some s) :
    (waterSweepRun h B (pre ++ suff)).finalized x = some s := by
  induction suff using List.reverseRecOn with
  | nil => simpa using hx
  | append_singleton mid e ih =>
    have hassoc : pre ++ (mid ++ [e]) = (pre ++ mid) ++ [e] := (List.append_assoc _ _ _).symm
    rw [hassoc, waterSweepRun_snoc]
    have hb' : EdgeListHeightBounded h (pre ++ mid) := fun f hf ↦
      hb f (by rw [hassoc]; exact List.mem_append_left _ hf)
    have hsort' : (pre ++ mid).Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := by
      rw [hassoc] at hsort
      exact (List.pairwise_append.mp hsort).1
    have hinv := sweepInv_waterSweepRun h B (pre ++ mid) hb' hsort'
    exact sweepStep_finalized_mono hinv e (ih hb' hsort')

/-- If `x` is finalized in `waterSweepRun h B es` with value `s`, then `es` splits at the exact
merge step `e` of weight `s` where `x` was the dominant vertex of a non-boundary-touching island
that merged with a strictly higher island. -/
private theorem exists_finalized_step {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {es : List (WeightedEdge n ℤ)}
    (hb : EdgeListHeightBounded h es)
    (hsort : es.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight))
    {x : Fin n} {s : ℤ} (hfin : (waterSweepRun h B es).finalized x = some s) :
    ∃ (pre post : List (WeightedEdge n ℤ)) (e : WeightedEdge n ℤ),
      es = pre ++ [e] ++ post ∧ e.weight = s ∧
        (waterSweepRun h B pre).dom x = x ∧
        (waterSweepRun h B pre).touchesB x = false ∧
        ∃ y, DomLt h x y ∧
          SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e])) s x y := by
  induction es using List.reverseRecOn with
  | nil => cases hfin
  | append_singleton pre e ih =>
    rw [waterSweepRun_snoc] at hfin
    have hb_pre : EdgeListHeightBounded h pre := fun f hf ↦ hb f (List.mem_append_left _ hf)
    have hsort_pre : pre.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) :=
      (List.pairwise_append.mp hsort).1
    have hge : ∀ f ∈ pre, e.weight ≤ f.weight := fun f hf ↦
      (List.pairwise_append.mp hsort).2.2 f hf e List.mem_cons_self
    have inv := sweepInv_waterSweepRun h B pre hb_pre hsort_pre
    cases hpre : (waterSweepRun h B pre).finalized x with
    | some s₀ =>
      have heq := sweepStep_finalized_mono inv e hpre
      rw [hfin] at heq
      cases heq
      obtain ⟨pre', post', e', hsplit, hw, hdom, htb, y, hxy, hsr⟩ := ih hb_pre hsort_pre hpre
      refine ⟨pre', post' ++ [e], e', ?_, hw, hdom, htb, y, hxy, hsr⟩
      rw [hsplit]
      simp [List.append_assoc]
    | none =>
      -- `x` was finalized at step `e`!
      set st := waterSweepRun h B pre
      have hrel_false : st.part.rel e.u e.v = false := by
        by_contra hr
        have ht : st.part.rel e.u e.v = true := Bool.eq_true_of_not_eq_false hr
        rw [sweepStep_of_rel h st e ht] at hfin
        change st.finalized x = some s at hfin
        rw [hpre] at hfin
        cases hfin
      unfold sweepStep at hfin
      simp only [hrel_false, Bool.false_eq_true, ↓reduceIte] at hfin
      set d₁ := st.dom e.u
      set d₂ := st.dom e.v
      set b₁ := st.touchesB e.u
      set b₂ := st.touchesB e.v
      set dLo := if DomLt h d₁ d₂ then d₁ else d₂
      set dHi := if DomLt h d₁ d₂ then d₂ else d₁
      set bLo := if DomLt h d₁ d₂ then b₁ else b₂
      have hcond : (!bLo && x == dLo) = true := by
        by_contra hc
        simp only [hc, ↓reduceIte] at hfin
        change st.finalized x = some s at hfin
        rw [hpre] at hfin
        cases hfin
      simp only [hcond, ↓reduceIte, Option.some.injEq] at hfin
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases hcond with ⟨hbLo_f, rfl⟩
      have hd_ne : d₁ ≠ d₂ := by
        intro heq
        have h1 : st.part.rel e.u d₁ = true := inv.dom_rel e.u
        have h2 : st.part.rel e.v d₂ = true := inv.dom_rel e.v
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
      have hdLo_dom : st.dom dLo = dLo := by
        by_cases h12 : DomLt h d₁ d₂
        · simp only [dLo, h12, ↓reduceIte]
          exact (inv.dom_eq_of_rel (inv.dom_rel e.u)).symm
        · simp only [dLo, h12, ↓reduceIte]
          exact (inv.dom_eq_of_rel (inv.dom_rel e.v)).symm
      have htb_lo : st.touchesB dLo = false := by
        rw [← hbLo_f]
        by_cases h12 : DomLt h d₁ d₂
        · simp only [dLo, bLo, h12, ↓reduceIte]
          exact (inv.touchesB_eq_of_rel (inv.dom_rel e.u)).symm
        · simp only [dLo, bLo, h12, ↓reduceIte]
          exact (inv.touchesB_eq_of_rel (inv.dom_rel e.v)).symm
      have hbe : e.weight ≤ min (h e.u) (h e.v) := hb e (List.mem_append_right _ List.mem_cons_self)
      have hsr_e : SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight e.u e.v := superlevelReach_of_mem hb (List.mem_append_right _ List.mem_cons_self)
      have hsr_u : SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight d₁ e.u :=
        superlevelReach_snoc hb (superlevelReach_of_part_rel hb_pre hge
          (inv.part_eq ▸ st.part.symm (inv.dom_rel e.u))
          (by
            have hu : h e.u ≤ h d₁ := by
              rcases inv.dom_max e.u e.u (st.part.refl e.u) with heq | hlt
              · exact le_of_eq (congrArg h heq)
              · exact hlt.height_le
            exact (hbe.trans (min_le_left _ _)).trans hu)
          (hbe.trans (min_le_left _ _)))
      have hsr_v : SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
          e.weight e.v d₂ :=
        superlevelReach_snoc hb (superlevelReach_of_part_rel hb_pre hge
          (inv.part_eq ▸ inv.dom_rel e.v)
          (hbe.trans (min_le_right _ _))
          (by
            have hv : h e.v ≤ h d₂ := by
              rcases inv.dom_max e.v e.v (st.part.refl e.v) with heq | hlt
              · exact le_of_eq (congrArg h heq)
              · exact hlt.height_le
            exact (hbe.trans (min_le_right _ _)).trans hv))
      have hsr_12 := (hsr_u.trans (heightBounded_maxEdgeWeight hb) hsr_e).trans
        (heightBounded_maxEdgeWeight hb) hsr_v
      have hsr_lo_hi :
          SuperlevelReach (toSimpleGraph (pre ++ [e])) h (maxEdgeWeight (pre ++ [e]))
            e.weight dLo dHi := by
        by_cases h12 : DomLt h d₁ d₂
        · simp only [dLo, dHi, h12, ↓reduceIte]; exact hsr_12
        · simp only [dLo, dHi, h12, ↓reduceIte]
          exact hsr_12.symm (heightBounded_maxEdgeWeight hb)
      refine ⟨pre, [], e, by simp, hfin, hdLo_dom, htb_lo, dHi, hlt_lo_hi, hfin ▸ hsr_lo_hi⟩

/-- Helper: superlevel reachability is monotone under adding edges to an edge list. -/
private theorem superlevelReach_append_left {n : ℕ} {h : Fin n → ℤ}
    {es₁ es₂ : List (WeightedEdge n ℤ)} (hb : EdgeListHeightBounded h (es₁ ++ es₂))
    {t : ℤ} {u v : Fin n}
    (hr : SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t u v) :
    SuperlevelReach (toSimpleGraph (es₁ ++ es₂)) h (maxEdgeWeight (es₁ ++ es₂)) t u v := by
  induction es₂ using List.reverseRecOn with
  | nil => simpa using hr
  | append_singleton mid e ih =>
    have hassoc : es₁ ++ (mid ++ [e]) = (es₁ ++ mid) ++ [e] := (List.append_assoc _ _ _).symm
    rw [hassoc]
    have hb' : EdgeListHeightBounded h (es₁ ++ mid) := fun f hf ↦
      hb f (by rw [hassoc]; exact List.mem_append_left _ hf)
    exact superlevelReach_snoc (hassoc ▸ hb) (ih hb')

/-- Every vertex finalized by `waterSweepRun h B es` at value `s` has:
1. a superlevel walk at height `s` to a strictly higher vertex;
2. no superlevel walk at height `> s` to any higher vertex in `es`;
3. no superlevel walk at height `> s` to any boundary vertex `b` (`B b = true`). -/
theorem waterSweepRun_finalized_spec {n : ℕ} {h : Fin n → ℤ} {B : Fin n → Bool}
    {es : List (WeightedEdge n ℤ)}
    (hb : EdgeListHeightBounded h es)
    (hsort : es.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight))
    {x : Fin n} {s : ℤ} (hfin : (waterSweepRun h B es).finalized x = some s) :
    (∃ y, DomLt h x y ∧ SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) s x y) ∧
    (∀ t, s < t → ∀ y, SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x y →
      ¬ DomLt h x y) ∧
    (∀ t, s < t → ∀ b, B b = true →
      ¬ SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x b) := by
  obtain ⟨pre, post, e, hsplit, hwe, hdom, htb, y, hxy, hsr⟩ :=
    exists_finalized_step hb hsort hfin
  have hb_pre : EdgeListHeightBounded h pre := fun f hf ↦
    hb f (by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_left _ hf))
  have hsort_pre : pre.Pairwise (fun e₁ e₂ ↦ e₂.weight ≤ e₁.weight) := by
    rw [hsplit] at hsort
    exact (List.pairwise_append.mp (List.pairwise_append.mp hsort).1).1
  have inv_pre := sweepInv_waterSweepRun h B pre hb_pre hsort_pre
  have hreach_pre_of_gt : ∀ t, s < t → ∀ z,
      SuperlevelReach (toSimpleGraph es) h (maxEdgeWeight es) t x z →
      (waterSweepRun h B pre).part.rel x z = true := by
    intro t hst z hrz
    rw [superlevelReach_iff_thresholdReachable (heightBounded_maxEdgeWeight hb)] at hrz
    have hle : thresholdGraph (toSimpleGraph es) (maxEdgeWeight es) t ≤ toSimpleGraph pre := by
      intro a b hab
      rw [thresholdGraph_adj_iff] at hab
      obtain ⟨f, hf, hfs, hfw⟩ := exists_mem_eq_maxEdgeWeight hab.1
      have htf : t ≤ f.weight := hfw ▸ hab.2
      rw [hsplit] at hf
      have hf_pre : f ∈ pre := by
        rw [List.mem_append, List.mem_append, List.mem_singleton] at hf
        rcases hf with (hf | rfl) | hf
        · exact hf
        · omega
        · rw [hsplit] at hsort
          have hge_ep : ∀ g ∈ post, g.weight ≤ e.weight := fun g hg ↦
            (List.pairwise_append.mp hsort).2.2 e (List.mem_append_right _ List.mem_cons_self) g hg
          have := hge_ep f hf
          omega
      exact (toSimpleGraph_adj pre a b).mpr ⟨List.mem_map.mpr ⟨f, hf_pre, hfs⟩, hab.1.ne⟩
    rw [inv_pre.part_eq, rel_edgePartition_iff_reachable]
    exact hrz.2.2.mono hle
  refine ⟨⟨y, hxy, ?_⟩, ?_, ?_⟩
  · rw [hsplit]
    exact superlevelReach_append_left (hsplit ▸ hb) hsr
  · intro t hst z hrz
    have hrel := hreach_pre_of_gt t hst z hrz
    rcases inv_pre.dom_max x z hrel with rfl | hlt
    · rw [hdom]; exact domLt_irrefl h x
    · rw [hdom] at hlt; exact hlt.asymm
  · intro t hst b hbB hrb
    have hrel := hreach_pre_of_gt t hst b hrb
    have htb_true : (waterSweepRun h B pre).touchesB x = true :=
      (inv_pre.touchesB_iff x).mpr ⟨b, hrel, hbB⟩
    rw [htb] at htb_true
    cases htb_true

end Invariants

/-! ### Main Theorem for Section III -/

section MainTheorems

/-- **Section III Correctness Theorem**: on any connected height-bounded surface `(es, h)` with
empty boundary `B = fun _ ↦ false`:
1. Every vertex `x` strictly below some higher vertex is finalized with its exact `keyCol`, so
   `h x - s = prominence (toSimpleGraph es) h (maxEdgeWeight es) hconn x`.
2. The unique global maximum `x` is left unfinalized (`finalized x = none`) and has prominence
   equal to its height `h x` (Section III.A, line 92). -/
theorem waterSweep_global_correct {n : ℕ} (h : Fin n → ℤ) (es : List (WeightedEdge n ℤ))
    (hb : EdgeListHeightBounded h es) (hconn : (toSimpleGraph es).Connected) (x : Fin n) :
    ((∃ y, DomLt h x y) →
      (waterSweep h (fun _ ↦ false) es).finalized x =
        some (keyCol (toSimpleGraph es) h (maxEdgeWeight es) hconn x) ∧
      h x - keyCol (toSimpleGraph es) h (maxEdgeWeight es) hconn x =
        prominence (toSimpleGraph es) h (maxEdgeWeight es) hconn x) ∧
    ((∀ y, ¬ DomLt h x y) →
      (waterSweep h (fun _ ↦ false) es).finalized x = none ∧
      prominence (toSimpleGraph es) h (maxEdgeWeight es) hconn x = h x) := by
  have inv := sweepInv_waterSweep h (fun _ ↦ false) es hb
  have hb_s : EdgeListHeightBounded h (sortEdgesDesc es) :=
    fun e he ↦ hb e ((sortEdgesDesc_perm es).subset he)
  have hG : toSimpleGraph (sortEdgesDesc es) = toSimpleGraph es := toSimpleGraph_sortEdgesDesc es
  have hW : maxEdgeWeight (sortEdgesDesc es) = maxEdgeWeight es := maxEdgeWeight_sortEdgesDesc es
  constructor
  · intro hhigher
    cases hfin : (waterSweep h (fun _ ↦ false) es).finalized x with
    | none =>
      exfalso
      rcases inv.not_finalized_imp x hfin with ⟨_, hxd⟩ | ⟨htb, _⟩
      · obtain ⟨y, hxy⟩ := hhigher
        have hrel : (waterSweep h (fun _ ↦ false) es).part.rel x y = true := by
          rw [inv.part_eq, rel_edgePartition_iff_reachable, hG]
          exact hconn x y
        rcases inv.dom_max x y hrel with rfl | hlt
        · rw [← hxd] at hxy; exact domLt_irrefl h x hxy
        · rw [← hxd] at hlt; exact hxy.asymm hlt
      · obtain ⟨b, _, hbB⟩ := (inv.touchesB_iff x).mp htb
        cases hbB
    | some s =>
      have hspec := waterSweepRun_finalized_spec hb_s (sortEdgesDesc_pairwise es) hfin
      rw [hG, hW] at hspec
      have hkc : keyCol (toSimpleGraph es) h (maxEdgeWeight es) hconn x = s := by
        apply le_antisymm
        · by_contra hgt
          have hlt : s < keyCol (toSimpleGraph es) h (maxEdgeWeight es) hconn x := not_le.mp hgt
          obtain ⟨y, hy, hsr⟩ := (le_keyCol_iff (toSimpleGraph es) h (maxEdgeWeight es) hconn
            hhigher _).mp le_rfl
          exact hspec.2.1 _ hlt y hsr hy
        · rw [le_keyCol_iff (toSimpleGraph es) h (maxEdgeWeight es) hconn hhigher]
          exact hspec.1
      exact ⟨by rw [hkc], (prominence_eq _ _ _ hconn x).symm⟩
  · intro hmax
    refine ⟨?_, prominence_eq_height_of_globalMax _ _ _ hconn hmax⟩
    cases hfin : (waterSweep h (fun _ ↦ false) es).finalized x with
    | none => rfl
    | some s =>
      exfalso
      exact hmax _ (inv.finalized_domLt x s hfin)

end MainTheorems

end Papers.arxiv_2607_26496
