module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20752.BasicGraphClasses
public import Papers.arxiv_2604_20752.TreeCutDP

/-!
# Linear-Time Tree Algorithm for Majority C-Coloring

This module formalizes the computable linear-time postorder dynamic-programming and preorder
cut/coloring reconstruction algorithm for trees from Section 5.2 (`sec:tree`, lines 1003–1057) of
Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring
of graphs"* (`arXiv:2604.20752`), together with machine-checked counterexamples for the preorder
typo in lines 1052–1053.

## Main declarations

- `DPTree`, `buildDPTree`, `treeRootVal`, `DPTree.reconstructEdges`, `reconstructTreeCut`,
  `DPTree.assignColors`, `treePreorderColoring`, `treeMajorityCColoring`:
  computable postorder DP with 2-bucket $O(d)$ sorting (`h = 1` before `h = 0`), repaired
  preorder edge-cut reconstruction, and $O(|V|)$ component coloring.
- `treeRootVal_eq_majorityCChromaticNum`, `reconstructTreeCut_isCutSLeSubgraph`,
  `treePreorderColoring_isMajorityCKColoring`, `treeMajorityCColoring_isMax`,
  `treeAlgorithmOps_le_linear`, `linear_time_tree_algorithm`:
  full correctness, optimality ($\overline{\chi}_{\geqslant}(T)$ and a
  $\overline{\chi}_{\geqslant}$-coloring), and $O(|V|)$ elementary operation bound.
- `DPTree.literalPaperPreorderEdges`, `literalPaperPreorderCut`,
  `erratum_line1052_path7_degree_violation`, `erratum_line1052_path6_missed_cut`:
  literal formalization of lines 1052–1053 and counterexamples on `pathGraph 7` and `pathGraph 6`.

## Source correspondence

Corresponds to Section 5.2 (`sec:tree`, theorem on lines 1003–1005 and proof lines 1006–1057)
of `arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Computable Postorder DP and Preorder Reconstruction -/

section TreeAlgorithm

variable {V : Type*}

/-- Validated postorder DP node storing the subtree root, degree, `fVal`, `gVal`, `hVal`,
elementary DP operation count, leaf children, and `hVal`-sorted non-leaf child DP trees. -/
inductive DPTree (V : Type*) where
  | node (root : V) (deg fVal gVal hVal ops : ℕ)
      (leafChildren : List V) (nonLeafChildren : List (DPTree V)) : DPTree V

/-- Root vertex, degree, `fVal`, `gVal`, `hVal`, `ops`, `leafChildren`, and `nonLeafChildren`
projections on `DPTree V`. -/
def DPTree.root : DPTree V → V | .node r _ _ _ _ _ _ _ => r
/-- Vertex degree stored at a `DPTree` node. -/
def DPTree.deg : DPTree V → ℕ | .node _ d _ _ _ _ _ _ => d
/-- DP value `f` stored at a `DPTree` node. -/
def DPTree.fVal : DPTree V → ℕ | .node _ _ f _ _ _ _ _ => f
/-- DP value `g` stored at a `DPTree` node. -/
def DPTree.gVal : DPTree V → ℕ | .node _ _ _ g _ _ _ _ => g
/-- DP margin `h` stored at a `DPTree` node. -/
def DPTree.hVal : DPTree V → ℕ | .node _ _ _ _ h _ _ _ => h
/-- Elementary bottom-up DP operation count accumulated over the subtree of a `DPTree` node. -/
def DPTree.ops : DPTree V → ℕ | .node _ _ _ _ _ o _ _ => o
/-- List of leaf children stored at a `DPTree` node. -/
def DPTree.leafChildren : DPTree V → List V | .node _ _ _ _ _ _ ls _ => ls
/-- Sorted list of non-leaf child DP trees stored at a `DPTree` node. -/
def DPTree.nonLeafChildren : DPTree V → List (DPTree V) | .node _ _ _ _ _ _ _ cs => cs

/-- Elementary work per node in the preorder cut/coloring pass. -/
def DPTree.preorderOps : DPTree V → ℕ
  | .node _ _ _ _ _ _ ls cs => 1 + ls.length + cs.length + (cs.map (·.preorderOps)).sum

/-- Bottom-up computable postorder DP builder from an adjacency-list oracle `nbrs : V → List V`,
bounded by recursion fuel `fuel`, parent `parent`, and current vertex `x`. Non-leaf children are
partitioned into `h = 1` followed by `h = 0` in `O(d)` steps without comparison sorting. -/
def buildDPTree [DecidableEq V] (nbrs : V → List V) : ℕ → Option V → V → DPTree V
  | 0, _, x => .node x (nbrs x).length 1 1 1 1 [] []
  | fuel + 1, parent, x =>
    let adj := nbrs x; let deg := adj.length
    let kids := match parent with | none => adj | some p => adj.filter (· != p)
    let childTrees := kids.map (buildDPTree nbrs fuel (some x))
    let leaves := (childTrees.filter (·.deg ≤ 1)).map (·.root)
    let nonLeaves := childTrees.filter (1 < ·.deg)
    let sorted := nonLeaves.filter (·.hVal == 1) ++ nonLeaves.filter (·.hVal != 1)
    let cf := min sorted.length (deg / 2); let cg := min sorted.length (deg / 2 - 1)
    let fVal := 1 + ((sorted.take cf).map (·.gVal)).sum +
      ((sorted.drop cf).map (fun t ↦ t.fVal - 1)).sum
    let gVal := 1 + ((sorted.take cg).map (·.gVal)).sum +
      ((sorted.drop cg).map (fun t ↦ t.fVal - 1)).sum
    let nodeOps := 1 + adj.length + kids.length + nonLeaves.length + sorted.length +
      (childTrees.map (·.ops)).sum
    .node x deg fVal gVal (gVal + 1 - fVal) nodeOps leaves sorted

/-- Computable root DP optimum `s` from adjacency lists `nbrs`, fuel `n`, and root `r`. -/
def treeRootVal [DecidableEq V] (nbrs : V → List V) (n : ℕ) (r : V) : ℕ :=
  (buildDPTree nbrs n none r).fVal

private lemma sizeOf_take_le {α : Type*} [SizeOf α] (l : List α) (k : ℕ) :
    sizeOf (l.take k) ≤ sizeOf l := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp; omega
    | succ k' => simp only [List.take_succ_cons, List.cons.sizeOf_spec]; have := ih k'; omega

private lemma sizeOf_drop_le {α : Type*} [SizeOf α] (l : List α) (k : ℕ) :
    sizeOf (l.drop k) ≤ sizeOf l := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' => simp only [List.drop_succ_cons, List.cons.sizeOf_spec]; have := ih k'; omega

/-- Repaired preorder edge-cut reconstruction on `t : DPTree V`: if `cutFromParent` is `false`
(covering both the root `r` and non-root vertices with `p(x)x ∉ S`), cut the first
`min d (deg(x)/2)` non-leaf child edges; if `cutFromParent` is `true` (`p(x)x ∈ S`), cut the
first `min d (deg(x)/2 - 1)`. -/
def DPTree.reconstructEdges : DPTree V → Bool → List (Sym2 V)
  | .node r deg _ _ _ _ _ cs, cutFromParent =>
    let k := min cs.length (if cutFromParent then deg / 2 - 1 else deg / 2)
    ((cs.take k).attach.map (fun c ↦ s(r, c.1.root))) ++
      ((cs.take k).attach.map (fun c ↦ c.1.reconstructEdges true)).flatten ++
      ((cs.drop k).attach.map (fun c ↦ c.1.reconstructEdges false)).flatten
  termination_by t _ => sizeOf t
  decreasing_by
    · exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.take_sublist _ _).mem c.2))
        (by simp only [DPTree.node.sizeOf_spec]; omega)
    · exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.drop_sublist _ _).mem c.2))
        (by simp only [DPTree.node.sizeOf_spec]; omega)

private lemma reconstructEdges_eq_split :
    ∀ (r : V) (deg f g h o : ℕ) (ls : List V) (cs : List (DPTree V)) (cutFromParent : Bool),
      DPTree.reconstructEdges (.node r deg f g h o ls cs) cutFromParent =
        let k := min cs.length (if cutFromParent then deg / 2 - 1 else deg / 2)
        (cs.take k).map (fun c ↦ s(r, c.root)) ++
          ((cs.take k).map (fun c ↦ c.reconstructEdges true)).flatten ++
          ((cs.drop k).map (fun c ↦ c.reconstructEdges false)).flatten := by
  intro r deg f g h o ls cs cutFromParent
  rw [DPTree.reconstructEdges]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Repaired computable cut edge set for `(nbrs, n, r)`. -/
def reconstructTreeCut [DecidableEq V] (nbrs : V → List V) (n : ℕ) (r : V) : Set (Sym2 V) :=
  {e : Sym2 V | e ∈ (buildDPTree nbrs n none r).reconstructEdges false}

mutual

/-- Computable preorder component-color assignment on a `DPTree V`, propagating `myColor`
across uncut edges and allocating fresh colors starting at `nextColor` across cut edges. -/
def DPTree.assignColors [DecidableEq V] : DPTree V → Bool → ℕ → ℕ → (V → ℕ) → (V → ℕ) × ℕ
  | .node r deg _ _ _ _ ls cs, cutFromParent, myColor, nextColor, col =>
    let col0 : V → ℕ := fun v ↦ if v = r ∨ v ∈ ls then myColor else col v
    let k := min cs.length (if cutFromParent then deg / 2 - 1 else deg / 2)
    let (col1, next1) := DPTree.assignColorsList (cs.take k) true myColor nextColor col0
    DPTree.assignColorsList (cs.drop k) false myColor next1 col1
  termination_by t _ _ _ _ => sizeOf t
  decreasing_by
    · exact Nat.lt_of_le_of_lt (sizeOf_take_le cs _) (by simp only [DPTree.node.sizeOf_spec]; omega)
    · exact Nat.lt_of_le_of_lt (sizeOf_drop_le cs _) (by simp only [DPTree.node.sizeOf_spec]; omega)

/-- Preorder coloring helper for a list of child subtrees (`isCut = true` allocates fresh colors
from `nextColor`; `isCut = false` propagates `myColor`). -/
def DPTree.assignColorsList [DecidableEq V] :
    List (DPTree V) → Bool → ℕ → ℕ → (V → ℕ) → (V → ℕ) × ℕ
  | [], _, _, nextColor, col => (col, nextColor)
  | c :: cs, isCut, myColor, nextColor, col =>
    let (col1, next1) :=
      if isCut then c.assignColors true nextColor (nextColor + 1) col
      else c.assignColors false myColor nextColor col
    DPTree.assignColorsList cs isCut myColor next1 col1
  termination_by l _ _ _ _ => sizeOf l
  decreasing_by all_goals (simp only [List.cons.sizeOf_spec]; omega)

end

/-- Total number of elementary operations performed by the computable tree DP and preorder
cut/coloring reconstruction. -/
def treeAlgorithmOps [DecidableEq V] (nbrs : V → List V) (n : ℕ) (r : V) : ℕ :=
  let t := buildDPTree nbrs n none r; t.ops + t.preorderOps

/-- Every `treeRootVal` computed by `buildDPTree` is at least `1`. -/
theorem one_le_treeRootVal [DecidableEq V] (nbrs : V → List V) (n : ℕ) (r : V) :
    1 ≤ treeRootVal nbrs n r := by
  cases n <;> simp only [treeRootVal, buildDPTree, DPTree.fVal] <;> omega

/-- Computable `Fin (treeRootVal nbrs n r)` majority $C$-coloring computed by the linear-time
preorder pass. -/
def treePreorderColoring [DecidableEq V] (nbrs : V → List V) (n : ℕ) (r : V) :
    V → Fin (treeRootVal nbrs n r) :=
  let t := buildDPTree nbrs n none r; let col := (t.assignColors false 0 1 (fun _ ↦ 0)).1
  fun v ↦ ⟨col v % treeRootVal nbrs n r, Nat.mod_lt _ (one_le_treeRootVal nbrs n r)⟩

/-! ### Validation of `buildDPTree` Against Semantic Tree DP -/

private def DPTree.Matches [Fintype V] [DecidableEq V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) : DPTree V → Prop
  | .node x deg fVal gVal hVal ops ls cs =>
    deg = T.degree x ∧ fVal = (if x = r then treeCutRoot T hT r else treeCutF T hT r x) ∧
    (x ≠ r → 1 < T.degree x → gVal = treeCutG T hT r x) ∧
    (x ≠ r → 1 < T.degree x → hVal = treeCutH T hT r x) ∧ ls.Nodup ∧
    (∀ y, y ∈ ls ↔ y ∈ hT.childrenFinset r x ∧ y ∉ nonLeafChildrenFinset T hT r x) ∧
    (cs.map (·.root)).Nodup ∧ (∀ y, y ∈ cs.map (·.root) ↔ y ∈ nonLeafChildrenFinset T hT r x) ∧
    cs.Pairwise (fun a b ↦ treeCutH T hT r b.root ≤ treeCutH T hT r a.root) ∧
    ops ≤ ∑ v ∈ sectorFinset T hT r x, (1 + 4 * T.degree v) ∧ (∀ c ∈ cs, c.Matches hT r)

private lemma DPTree.matches_node_iff [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r x : V) (deg fVal gVal hVal ops : ℕ)
    (ls : List V) (cs : List (DPTree V)) :
    (DPTree.node x deg fVal gVal hVal ops ls cs).Matches hT r ↔
      deg = T.degree x ∧ fVal = (if x = r then treeCutRoot T hT r else treeCutF T hT r x) ∧
      (x ≠ r → 1 < T.degree x → gVal = treeCutG T hT r x) ∧
      (x ≠ r → 1 < T.degree x → hVal = treeCutH T hT r x) ∧ ls.Nodup ∧
      (∀ y, y ∈ ls ↔ y ∈ hT.childrenFinset r x ∧ y ∉ nonLeafChildrenFinset T hT r x) ∧
      (cs.map (·.root)).Nodup ∧
      (∀ y, y ∈ cs.map (·.root) ↔ y ∈ nonLeafChildrenFinset T hT r x) ∧
      cs.Pairwise (fun a b ↦ treeCutH T hT r b.root ≤ treeCutH T hT r a.root) ∧
      ops ≤ ∑ v ∈ sectorFinset T hT r x, (1 + 4 * T.degree v) ∧ (∀ c ∈ cs, c.Matches hT r) := by
  rw [DPTree.Matches]

private lemma DPTree.matches_iff [Fintype V] [DecidableEq V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) (t : DPTree V) :
    t.Matches hT r ↔ t.deg = T.degree t.root ∧
      t.fVal = (if t.root = r then treeCutRoot T hT r else treeCutF T hT r t.root) ∧
      (t.root ≠ r → 1 < T.degree t.root → t.gVal = treeCutG T hT r t.root) ∧
      (t.root ≠ r → 1 < T.degree t.root → t.hVal = treeCutH T hT r t.root) ∧
      t.leafChildren.Nodup ∧ (∀ y, y ∈ t.leafChildren ↔
        y ∈ hT.childrenFinset r t.root ∧ y ∉ nonLeafChildrenFinset T hT r t.root) ∧
      (t.nonLeafChildren.map (·.root)).Nodup ∧
      (∀ y, y ∈ t.nonLeafChildren.map (·.root) ↔ y ∈ nonLeafChildrenFinset T hT r t.root) ∧
      t.nonLeafChildren.Pairwise (fun a b ↦ treeCutH T hT r b.root ≤ treeCutH T hT r a.root) ∧
      t.ops ≤ ∑ v ∈ sectorFinset T hT r t.root, (1 + 4 * T.degree v) ∧
      (∀ c ∈ t.nonLeafChildren, c.Matches hT r) := by
  cases t; exact DPTree.matches_node_iff hT r _ _ _ _ _ _ _ _

private lemma buildDPTree_root_eq [DecidableEq V] (nbrs : V → List V) (fuel : ℕ)
    (parent : Option V) (x : V) : (buildDPTree nbrs fuel parent x).root = x := by
  cases fuel <;> simp [buildDPTree, DPTree.root]

private lemma buildDPTree_deg_eq [DecidableEq V] (nbrs : V → List V) (fuel : ℕ)
    (parent : Option V) (x : V) : (buildDPTree nbrs fuel parent x).deg = (nbrs x).length := by
  cases fuel <;> simp [buildDPTree, DPTree.deg]

private lemma perm_filter_append_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter (fun a ↦ !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.not_false, List.cons_append]
    · exact List.perm_middle.trans (ih.cons a)
    · exact ih.cons a

private lemma buildDPTree_matches [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    ∀ (k : ℕ) (x : V) (fuel : ℕ),
      (sectorFinset T hT r x).card = k → (sectorFinset T hT r x).card ≤ fuel →
      (buildDPTree nbrs fuel (if x = r then none else some (hT.treeParent r x)) x).Matches
        hT r := by
  intro k
  refine Nat.strongRecOn (motive := fun m ↦ ∀ x fuel,
      (sectorFinset T hT r x).card = m → (sectorFinset T hT r x).card ≤ fuel →
      (buildDPTree nbrs fuel (if x = r then none else some (hT.treeParent r x)) x).Matches
        hT r) k ?_
  intro m ih x fuel hcard hfuel
  have hcard_pos : 1 ≤ (sectorFinset T hT r x).card :=
    Finset.card_pos.mpr ⟨x, mem_sectorFinset_iff.mpr (hT.self_mem_sector r x)⟩
  obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hdeg_eq : ∀ v, (nbrs v).length = T.degree v := fun v ↦ by
    have hfin : (nbrs v).toFinset = T.neighborFinset v := by
      ext u; rw [List.mem_toFinset, SimpleGraph.mem_neighborFinset, (hnbrs v).2]
    rw [← List.toFinset_card_of_nodup (hnbrs v).1, hfin, SimpleGraph.card_neighborFinset_eq_degree]
  let parent := if x = r then none else some (hT.treeParent r x); let adj := nbrs x
  let kids := match parent with | none => adj | some p => adj.filter (· != p)
  have hkids_nd : kids.Nodup := by
    dsimp only [kids]; cases parent
    · exact (hnbrs x).1
    · exact (hnbrs x).1.filter _
  have hkids_mem : ∀ y, y ∈ kids ↔ y ∈ hT.childrenFinset r x := fun y ↦ by
    dsimp only [kids, parent]; split_ifs with hxr
    · subst hxr; rw [childrenFinset_root, SimpleGraph.mem_neighborFinset, (hnbrs x).2]
    · rw [childrenFinset_eq_erase hT hxr, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        List.mem_filter, bne_iff_ne, ne_comm, (hnbrs x).2, and_comm]
  have hchild_matches : ∀ y ∈ kids, (buildDPTree nbrs fuel' (some x) y).Matches hT r :=
    fun y hy ↦ by
      have hc : hT.IsChild r x y := (hT.mem_childrenFinset_iff).mp ((hkids_mem y).mp hy)
      have hlt : (sectorFinset T hT r y).card < m := hcard ▸ card_sectorFinset_lt_of_isChild hc
      have hle_f : (sectorFinset T hT r y).card ≤ fuel' := by
        have := card_sectorFinset_lt_of_isChild hc; omega
      have hy_par : (if y = r then none else some (hT.treeParent r y)) = some x := by
        simp only [eq_false hc.ne_root, ite_false, hT.isAncestor_treeParent_of_isChild hc]
      rw [← hy_par]; exact ih _ hlt y fuel' rfl hle_f
  let childTrees := kids.map (buildDPTree nbrs fuel' (some x))
  let leaves := (childTrees.filter (·.deg ≤ 1)).map (·.root)
  let nonLeaves := childTrees.filter (1 < ·.deg)
  let ones := nonLeaves.filter (·.hVal == 1); let zeros := nonLeaves.filter (·.hVal != 1)
  let sorted := ones ++ zeros
  have hct_roots : childTrees.map (·.root) = kids := by
    rw [List.map_map]; convert List.map_id kids using 2
    ext y; exact buildDPTree_root_eq nbrs fuel' (some x) y
  have hct_deg : ∀ c ∈ childTrees, c.deg = T.degree c.root := fun c hc ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
    rw [buildDPTree_root_eq, buildDPTree_deg_eq, hdeg_eq y]
  have hleaves_nd : leaves.Nodup := by
    have hsub : List.Sublist ((childTrees.filter (·.deg ≤ 1)).map (·.root))
        (childTrees.map (·.root)) := List.Sublist.map _ List.filter_sublist
    rw [hct_roots] at hsub; exact hkids_nd.sublist hsub
  have hleaves_mem : ∀ y,
      y ∈ leaves ↔ y ∈ hT.childrenFinset r x ∧ y ∉ nonLeafChildrenFinset T hT r x := fun y ↦ by
    dsimp only [leaves]; simp only [List.mem_map, List.mem_filter, decide_eq_true_eq,
      mem_nonLeafChildrenFinset_iff, hT.mem_childrenFinset_iff, not_and, not_lt]; constructor
    · rintro ⟨c, ⟨hc_mem, hc_deg⟩, rfl⟩; obtain ⟨z, hz_kids, rfl⟩ := List.mem_map.mp hc_mem
      have hz_ch : hT.IsChild r x z := (hT.mem_childrenFinset_iff).mp ((hkids_mem z).mp hz_kids)
      have hz_deg : T.degree (buildDPTree nbrs fuel' (some x) z).root ≤ 1 := by
        rwa [← hct_deg _ hc_mem]
      rw [buildDPTree_root_eq] at hz_deg ⊢; exact ⟨hz_ch, fun _ ↦ hz_deg⟩
    · rintro ⟨hy_ch, hy_le⟩
      have hy_kids := (hkids_mem y).mpr ((hT.mem_childrenFinset_iff (o := r) (w := x)).mpr hy_ch)
      refine ⟨buildDPTree nbrs fuel' (some x) y, ⟨List.mem_map.mpr ⟨y, hy_kids, rfl⟩, ?_⟩,
        buildDPTree_root_eq ..⟩
      rw [hct_deg _ (List.mem_map.mpr ⟨y, hy_kids, rfl⟩), buildDPTree_root_eq]; exact hy_le hy_ch
  have hnl_matches : ∀ c ∈ nonLeaves, c.Matches hT r := fun c hc ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1; exact hchild_matches y hy
  have hnl_info : ∀ c ∈ nonLeaves,
      c.root ∈ nonLeafChildrenFinset T hT r x ∧ c.root ≠ r ∧ 1 < T.degree c.root ∧
      c.fVal = treeCutF T hT r c.root ∧ c.gVal = treeCutG T hT r c.root ∧
      c.hVal = treeCutH T hT r c.root ∧
      (treeCutH T hT r c.root = 0 ∨ treeCutH T hT r c.root = 1) := fun c hc ↦ by
    have hcm := hnl_matches c hc; have hc_ct := (List.mem_filter.mp hc).1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc_ct
    have hy_ch : hT.IsChild r x (buildDPTree nbrs fuel' (some x) y).root := by
      rw [buildDPTree_root_eq]; exact (hT.mem_childrenFinset_iff).mp ((hkids_mem y).mp hy)
    have hy_deg : 1 < T.degree (buildDPTree nbrs fuel' (some x) y).root := by
      have : 1 < (buildDPTree nbrs fuel' (some x) y).deg := by simpa using (List.mem_filter.mp hc).2
      rwa [← hct_deg _ hc_ct]
    rw [DPTree.matches_iff] at hcm; rcases hcm with ⟨_, hf, hg, hh, _⟩; have hzr := hy_ch.ne_root
    have hf' : (buildDPTree nbrs fuel' (some x) y).fVal =
        treeCutF T hT r (buildDPTree nbrs fuel' (some x) y).root := by simpa [hzr] using hf
    exact ⟨mem_nonLeafChildrenFinset_iff.mpr ⟨hy_ch, hy_deg⟩, hzr, hy_deg, hf',
      hg hzr hy_deg, hh hzr hy_deg, treeCutH_eq_zero_or_one hT hzr hy_deg⟩
  have hsorted_sub : ∀ c ∈ sorted, c ∈ nonLeaves := fun c hc ↦ by
    rcases List.mem_append.mp hc with h1 | h0
    · exact (List.mem_filter.mp h1).1
    · exact (List.mem_filter.mp h0).1
  have hnonLeaves_to_sorted : ∀ c ∈ nonLeaves, c ∈ sorted := fun c hc ↦ by
    by_cases h1 : c.hVal = 1
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hc, by simp [h1]⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hc, by simp [h1]⟩)
  have hsorted_perm : sorted.Perm nonLeaves := by
    dsimp only [sorted, ones, zeros]
    have hfn : (fun t : DPTree V ↦ t.hVal != 1) = (fun t : DPTree V ↦ !(t.hVal == 1)) := rfl
    rw [hfn]; exact perm_filter_append_not nonLeaves (fun t ↦ t.hVal == 1)
  have hsorted_nd : (sorted.map (·.root)).Nodup := by
    have hnl_nd : (nonLeaves.map (·.root)).Nodup := by
      have hsub : List.Sublist (nonLeaves.map (·.root)) (childTrees.map (·.root)) :=
        List.Sublist.map _ List.filter_sublist
      rw [hct_roots] at hsub; exact hkids_nd.sublist hsub
    exact hnl_nd.perm (hsorted_perm.symm.map _)
  have hsorted_mem : ∀ y, y ∈ sorted.map (·.root) ↔ y ∈ nonLeafChildrenFinset T hT r x := fun y ↦ by
    constructor
    · intro hm; obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hm; rw [← hcr]
      exact (hnl_info c (hsorted_sub c hc)).1
    · intro hy; obtain ⟨hy_ch, hy_deg⟩ := mem_nonLeafChildrenFinset_iff.mp hy
      have hy_kids := (hkids_mem y).mpr ((hT.mem_childrenFinset_iff (o := r) (w := x)).mpr hy_ch)
      let c := buildDPTree nbrs fuel' (some x) y
      have hc_ct : c ∈ childTrees := List.mem_map.mpr ⟨y, hy_kids, rfl⟩
      have hc_nl : c ∈ nonLeaves := List.mem_filter.mpr ⟨hc_ct, by
        simp only [decide_eq_true_eq]; rw [hct_deg c hc_ct, buildDPTree_root_eq]; exact hy_deg⟩
      exact List.mem_map.mpr ⟨c, hnonLeaves_to_sorted c hc_nl, buildDPTree_root_eq ..⟩
  have hsorted_pw : sorted.Pairwise (fun a b ↦ treeCutH T hT r b.root ≤ treeCutH T hT r a.root) :=
    by
      have h1_val : ∀ a ∈ ones, treeCutH T hT r a.root = 1 := fun a ha ↦ by
        have ha_eq : a.hVal = 1 := by simpa using (List.mem_filter.mp ha).2
        rw [← (hnl_info a (List.mem_filter.mp ha).1).2.2.2.2.2.1, ha_eq]
      have h0_val : ∀ a ∈ zeros, treeCutH T hT r a.root = 0 := fun a ha ↦ by
        have ha_nl := (List.mem_filter.mp ha).1
        have ha_ne : a.hVal ≠ 1 := by simpa using (List.mem_filter.mp ha).2
        rcases (hnl_info a ha_nl).2.2.2.2.2.2 with h0 | h1
        · exact h0
        · exfalso; apply ha_ne; rw [(hnl_info a ha_nl).2.2.2.2.2.1, h1]
      rw [List.pairwise_append]; refine ⟨?_, ?_, fun a ha b hb ↦ ?_⟩
      · rw [List.pairwise_iff_getElem]; intro i j hi hj _
        rw [h1_val _ (List.getElem_mem hi), h1_val _ (List.getElem_mem hj)]
      · rw [List.pairwise_iff_getElem]; intro i j hi hj _
        rw [h0_val _ (List.getElem_mem hi), h0_val _ (List.getElem_mem hj)]
      · rw [h1_val a ha, h0_val b hb]; omega
  have hsorted_pw_root : (sorted.map (·.root)).Pairwise
      (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a) := by
    rw [List.pairwise_map]; exact hsorted_pw
  have htake_map_g : ∀ k, ((sorted.take k).map (·.gVal)).sum =
      (((sorted.map (·.root)).take k).map (treeCutG T hT r)).sum := fun k ↦ by
    rw [← List.map_take, List.map_map]; congr 1
    exact List.map_congr_left fun c hc ↦
      (hnl_info c (hsorted_sub c (List.mem_of_mem_take hc))).2.2.2.2.1
  have hdrop_map_f : ∀ k, ((sorted.drop k).map (fun t ↦ t.fVal - 1)).sum =
      (((sorted.map (·.root)).drop k).map (fun y ↦ treeCutF T hT r y - 1)).sum := fun k ↦ by
    rw [← List.map_drop, List.map_map]; congr 1
    refine List.map_congr_left fun c hc ↦ ?_; dsimp only [Function.comp_apply]
    rw [(hnl_info c (hsorted_sub c ((List.drop_sublist k sorted).mem hc))).2.2.2.1]
  have hlen_sorted : sorted.length = (sorted.map (·.root)).length := (List.length_map _).symm
  let cf := min sorted.length (adj.length / 2); let cg := min sorted.length (adj.length / 2 - 1)
  let fVal := 1 + ((sorted.take cf).map (·.gVal)).sum +
    ((sorted.drop cf).map (fun t ↦ t.fVal - 1)).sum
  let gVal := 1 + ((sorted.take cg).map (·.gVal)).sum +
    ((sorted.drop cg).map (fun t ↦ t.fVal - 1)).sum
  have hf_eq : fVal = if x = r then treeCutRoot T hT r else treeCutF T hT r x := by
    dsimp only [fVal, cf]; rw [htake_map_g, hdrop_map_f, hdeg_eq x, hlen_sorted]
    by_cases hxr : x = r
    · subst hxr; simp only [ite_true]
      exact (treeCutRoot_eq_dp hT x hsorted_nd hsorted_mem hsorted_pw_root).symm
    · simp only [eq_false hxr, ite_false]
      exact (treeCutF_eq_dp hT hxr hsorted_nd hsorted_mem hsorted_pw_root).symm
  have hg_eq : x ≠ r → 1 < T.degree x → gVal = treeCutG T hT r x := fun hxr hdeg1 ↦ by
    dsimp only [gVal, cg]; rw [htake_map_g, hdrop_map_f, hdeg_eq x, hlen_sorted]
    exact (treeCutG_eq_dp hT hxr hdeg1 hsorted_nd hsorted_mem hsorted_pw_root).symm
  have hh_eq : x ≠ r → 1 < T.degree x → gVal + 1 - fVal = treeCutH T hT r x := fun hxr hdeg1 ↦ by
    rw [hf_eq, hg_eq hxr hdeg1]; split_ifs
    · exact (hxr ‹_›).elim
    · rw [treeCutH_def]
  have hops_le : 1 + adj.length + kids.length + nonLeaves.length + sorted.length +
      (childTrees.map (·.ops)).sum ≤ ∑ v ∈ sectorFinset T hT r x, (1 + 4 * T.degree v) := by
    have hkids_len : kids.length ≤ adj.length := by
      dsimp only [kids]; cases parent
      · exact le_rfl
      · exact List.length_filter_le _ _
    have hnl_len : nonLeaves.length ≤ kids.length := by
      dsimp only [nonLeaves, childTrees]
      rw [← List.length_map (buildDPTree nbrs fuel' (some x))]; exact List.length_filter_le _ _
    have hperm_len : sorted.length = nonLeaves.length := hsorted_perm.length_eq
    have hx_deg : adj.length = T.degree x := hdeg_eq x
    have hchild_sum : (childTrees.map (·.ops)).sum ≤
        ∑ c ∈ hT.childrenFinset r x, ∑ v ∈ sectorFinset T hT r c, (1 + 4 * T.degree v) := by
      have hmap_sum : (childTrees.map (·.ops)).sum =
          ∑ y ∈ kids.toFinset, (buildDPTree nbrs fuel' (some x) y).ops := by
        dsimp only [childTrees]; rw [List.map_map, ← List.sum_toFinset _ hkids_nd]; rfl
      have hkids_fin : kids.toFinset = hT.childrenFinset r x := by
        ext y; rw [List.mem_toFinset, hkids_mem]
      rw [hmap_sum, hkids_fin]; refine Finset.sum_le_sum fun c hc ↦ ?_
      have hcm := hchild_matches c ((hkids_mem c).mpr hc)
      have hcr : (buildDPTree nbrs fuel' (some x) c).root = c := buildDPTree_root_eq ..
      rw [DPTree.matches_iff, hcr] at hcm; exact hcm.2.2.2.2.2.2.2.2.2.1
    have hsplit : ∑ v ∈ sectorFinset T hT r x, (1 + 4 * T.degree v) =
        (1 + 4 * T.degree x) + ∑ v ∈ (sectorFinset T hT r x).erase x, (1 + 4 * T.degree v) :=
      (Finset.add_sum_erase _ _ (mem_sectorFinset_iff.mpr (hT.self_mem_sector r x))).symm
    have hsub := sum_sectorFinset_children_le hT r x (fun v ↦ 1 + 4 * T.degree v); omega
  change DPTree.Matches hT r (.node x adj.length fVal gVal (gVal + 1 - fVal)
    (1 + adj.length + kids.length + nonLeaves.length + sorted.length +
      (childTrees.map (·.ops)).sum) leaves sorted)
  rw [DPTree.matches_node_iff]
  exact ⟨hdeg_eq x, hf_eq, hg_eq, hh_eq, hleaves_nd, hleaves_mem, hsorted_nd, hsorted_mem,
    hsorted_pw, hops_le, fun c hc ↦ hnl_matches c (hsorted_sub c hc)⟩

/-! ### Correctness, Optimality, and Linear-Time Complexity Bounds -/

private lemma sum_preorderOps_list_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r x : V) (L : List (DPTree V))
    (hnd : (L.map (·.root)).Nodup) (hsub : ∀ c ∈ L, c.root ∈ hT.childrenFinset r x)
    (hrec : ∀ c ∈ L, c.preorderOps ≤ ∑ v ∈ sectorFinset T hT r c.root, (1 + T.degree v)) :
    (L.map (·.preorderOps)).sum ≤
      ∑ c ∈ (L.map (·.root)).toFinset, ∑ v ∈ sectorFinset T hT r c, (1 + T.degree v) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.nodup_cons] at hnd ⊢
    have ih' := ih hnd.2 (fun c hc ↦ hsub c (List.mem_cons_of_mem a hc))
      (fun c hc ↦ hrec c (List.mem_cons_of_mem a hc))
    have ha_rec := hrec a (List.mem_cons_self ..)
    have ha_not : a.root ∉ (t.map (·.root)).toFinset := by simpa [List.mem_toFinset] using hnd.1
    have hfin : (a.root :: t.map (·.root)).toFinset = insert a.root (t.map (·.root)).toFinset := by
      ext y; simp
    rw [hfin, Finset.sum_insert ha_not]; omega

private lemma preorderOps_le_of_matches [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r : V} :
    ∀ t : DPTree V, t.Matches hT r →
      t.preorderOps ≤ ∑ v ∈ sectorFinset T hT r t.root, (1 + T.degree v)
  | .node x deg f g h o ls cs, hm => by
    rw [DPTree.matches_node_iff] at hm
    rcases hm with ⟨hdeg, _, _, _, hls_nd, hls_mem, hcs_nd, hcs_mem, _, _, hcs_m⟩
    have hdisj_ls_cs : Disjoint ls.toFinset (cs.map (·.root)).toFinset := by
      rw [Finset.disjoint_left]; intro y hyl hyc
      rw [List.mem_toFinset] at hyl hyc; exact (hls_mem y).mp hyl |>.2 ((hcs_mem y).mp hyc)
    have hsub_ch : ls.toFinset ∪ (cs.map (·.root)).toFinset ⊆ hT.childrenFinset r x := by
      intro y hy; rcases Finset.mem_union.mp hy with hyl | hyc
      · exact ((hls_mem y).mp (List.mem_toFinset.mp hyl)).1
      · exact nonLeafChildrenFinset_subset_childrenFinset hT r x
          ((hcs_mem y).mp (List.mem_toFinset.mp hyc))
    have hlen_le : ls.length + cs.length ≤ T.degree x := by
      rw [← List.toFinset_card_of_nodup hls_nd, ← List.length_map (·.root),
        ← List.toFinset_card_of_nodup hcs_nd, ← Finset.card_union_of_disjoint hdisj_ls_cs]
      exact (Finset.card_le_card hsub_ch).trans (by
        by_cases hxr : x = r
        · subst hxr; rw [card_childrenFinset_root]
        · have := card_childrenFinset_ne hT hxr; omega)
    have hcs_sub : ∀ c ∈ cs, c.root ∈ hT.childrenFinset r x := fun c hc ↦
      nonLeafChildrenFinset_subset_childrenFinset hT r x
        ((hcs_mem c.root).mp (List.mem_map.mpr ⟨c, hc, rfl⟩))
    have hcs_sum := sum_preorderOps_list_le hT r x cs hcs_nd hcs_sub
      (fun c hc ↦ preorderOps_le_of_matches c (hcs_m c hc))
    have hsub_ch_sum :
        (∑ c ∈ (cs.map (·.root)).toFinset, ∑ v ∈ sectorFinset T hT r c, (1 + T.degree v)) ≤
          ∑ c ∈ hT.childrenFinset r x, ∑ v ∈ sectorFinset T hT r c, (1 + T.degree v) :=
      Finset.sum_le_sum_of_subset fun y hy ↦ nonLeafChildrenFinset_subset_childrenFinset
        hT r x ((hcs_mem y).mp (List.mem_toFinset.mp hy))
    have hsec_sum := sum_sectorFinset_children_le hT r x (fun v ↦ 1 + T.degree v)
    have hsplit : ∑ v ∈ sectorFinset T hT r x, (1 + T.degree v) =
        (1 + T.degree x) + ∑ v ∈ (sectorFinset T hT r x).erase x, (1 + T.degree v) :=
      (Finset.add_sum_erase _ _ (mem_sectorFinset_iff.mpr (hT.self_mem_sector r x))).symm
    rw [DPTree.preorderOps]; dsimp only [DPTree.root]; omega

private lemma nodup_root_mem_eq {cs : List (DPTree V)} (hnd : (cs.map (·.root)).Nodup)
    {c₁ c₂ : DPTree V} (h₁ : c₁ ∈ cs) (h₂ : c₂ ∈ cs) (heq : c₁.root = c₂.root) : c₁ = c₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  have hinj : ∀ {a b : Fin (cs.map (·.root)).length},
      (cs.map (·.root))[a] = (cs.map (·.root))[b] → a = b :=
    fun h ↦ List.nodup_iff_injective_getElem.mp hnd h
  have hij : i = j := Fin.ext_iff.mp (hinj (a := ⟨i, by simpa using hi⟩)
    (b := ⟨j, by simpa using hj⟩) (by simpa using heq))
  subst hij; rfl

private lemma nodup_root_take_drop_disjoint {cs : List (DPTree V)} (hnd : (cs.map (·.root)).Nodup)
    {k : ℕ} {c₁ c₂ : DPTree V} (h₁ : c₁ ∈ cs.take k) (h₂ : c₂ ∈ cs.drop k) :
    c₁.root ≠ c₂.root := by
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h₂
  rw [List.getElem_take] at hi_eq; rw [List.getElem_drop] at hj_eq
  have hi_cs : i < cs.length := by simp only [List.length_take, lt_min_iff] at hi; exact hi.2
  have hj_cs : k + j < cs.length := by simp only [List.length_drop] at hj; omega
  have hne_idx : i ≠ k + j := by simp only [List.length_take, lt_min_iff] at hi; omega
  intro heq; apply hne_idx
  have hinj : ∀ {a b : Fin (cs.map (·.root)).length},
      (cs.map (·.root))[a] = (cs.map (·.root))[b] → a = b :=
    fun h ↦ List.nodup_iff_injective_getElem.mp hnd h
  exact Fin.ext_iff.mp (hinj (a := ⟨i, by simpa using hi_cs⟩)
    (b := ⟨k + j, by simpa using hj_cs⟩) (by simpa using by rw [hi_eq, hj_eq, heq]))

private lemma cut_transport [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r a b : V}
    (hab : a = b) (k : V → ℕ) (F : Set (Sym2 (hT.sector r a)))
    (hF : IsSubtreeBoundedCut T hT r a (k a) F) :
    IsSubtreeBoundedCut T hT r b (k b) (hab ▸ F) := by subst hab; exact hF

private lemma card_transport_eq {T : SimpleGraph V} {hT : T.IsTree} {r a b : V} (hab : a = b)
    (F : Set (Sym2 (hT.sector r a))) (g : V → ℕ)
    (h : Nat.card ((T.induce (hT.sector r a)).deleteEdges F).ConnectedComponent = g a) :
    Nat.card ((T.induce (hT.sector r b)).deleteEdges (hab ▸ F)).ConnectedComponent = g b := by
  subst hab; exact h

private lemma img_transport_self {T : SimpleGraph V} {hT : T.IsTree} {r a : V} (h : a = a)
    (F : Set (Sym2 (hT.sector r a))) :
    Sym2.map Subtype.val '' (h ▸ F) = Sym2.map Subtype.val '' F := by cases h; rfl

private lemma reconstructEdges_correct [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r : V} :
    ∀ (t : DPTree V), t.Matches hT r →
      ∀ (cutFromParent : Bool), (cutFromParent = true → t.root ≠ r ∧ 1 < T.degree t.root) →
        ∃ F : Set (Sym2 (hT.sector r t.root)),
          Sym2.map Subtype.val '' F = {e : Sym2 V | e ∈ t.reconstructEdges cutFromParent} ∧
          IsSubtreeBoundedCut T hT r t.root
            (if cutFromParent then T.degree t.root / 2 - 1 else T.degree t.root / 2) F ∧
          Nat.card ((T.induce (hT.sector r t.root)).deleteEdges F).ConnectedComponent =
            1 + (t.reconstructEdges cutFromParent).length ∧
          Nat.card ((T.induce (hT.sector r t.root)).deleteEdges F).ConnectedComponent =
            if cutFromParent then treeCutG T hT r t.root
            else (if t.root = r then treeCutRoot T hT r else treeCutF T hT r t.root)
  | .node x deg fVal gVal hVal ops ls cs, hm, cutFromParent, hcut_pre => by
    classical
    rw [DPTree.matches_node_iff] at hm
    rcases hm with ⟨hdeg, _, _, _, _, _, hcs_nd, hcs_mem, hcs_pw, _, hcs_m⟩
    dsimp only [DPTree.root] at hcut_pre ⊢
    let cap := if cutFromParent then T.degree x / 2 - 1 else T.degree x / 2
    have hcap_eq : (if cutFromParent then deg / 2 - 1 else deg / 2) = cap := by simp [cap, hdeg]
    let k := min cs.length cap; let cutKids := cs.take k; let keepKids := cs.drop k
    let L := cs.map (·.root); have hL_len : L.length = cs.length := List.length_map _
    have hL_pw : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a) := by
      rw [List.pairwise_map]; exact hcs_pw
    have hchild_ih_dp : ∀ c ∈ nonLeafChildrenFinset T hT r x,
        1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
          treeCutF T hT r c ≤ treeCutG T hT r c + 1 := fun c hc ↦ by
      obtain ⟨hc_ch, hc_deg⟩ := mem_nonLeafChildrenFinset_iff.mp hc
      exact ⟨(treeCutF_le_treeCutG_add_one hT hc_ch.ne_root hc_deg).1,
        treeCutG_le_treeCutF hT r c, (treeCutF_le_treeCutG_add_one hT hc_ch.ne_root hc_deg).2⟩
    have hcs_ih : ∀ c ∈ cs,
        ∃ (Ft Ff : Set (Sym2 (hT.sector r c.root))),
          (Sym2.map Subtype.val '' Ft = {e | e ∈ c.reconstructEdges true} ∧
           IsSubtreeBoundedCut T hT r c.root (T.degree c.root / 2 - 1) Ft ∧
           Nat.card ((T.induce (hT.sector r c.root)).deleteEdges Ft).ConnectedComponent =
             1 + (c.reconstructEdges true).length ∧
           Nat.card ((T.induce (hT.sector r c.root)).deleteEdges Ft).ConnectedComponent =
             treeCutG T hT r c.root) ∧
          (Sym2.map Subtype.val '' Ff = {e | e ∈ c.reconstructEdges false} ∧
           IsSubtreeBoundedCut T hT r c.root (T.degree c.root / 2) Ff ∧
           Nat.card ((T.induce (hT.sector r c.root)).deleteEdges Ff).ConnectedComponent =
             1 + (c.reconstructEdges false).length ∧
           Nat.card ((T.induce (hT.sector r c.root)).deleteEdges Ff).ConnectedComponent =
             treeCutF T hT r c.root) := fun c hc ↦ by
      have hc_nl := (hcs_mem c.root).mp (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hc_ne := (mem_nonLeafChildrenFinset_iff.mp hc_nl).1.ne_root
      have hc_deg := (mem_nonLeafChildrenFinset_iff.mp hc_nl).2
      obtain ⟨Ft, hFt⟩ := reconstructEdges_correct c (hcs_m c hc) true (fun _ ↦ ⟨hc_ne, hc_deg⟩)
      obtain ⟨Ff, hFf⟩ := reconstructEdges_correct c (hcs_m c hc) false (fun h ↦ by cases h)
      simp only [ite_true, ite_false, eq_false hc_ne] at hFt hFf; exact ⟨Ft, Ff, hFt, hFf⟩
    let I := (L.take k).toFinset
    have hI_sub : I ⊆ nonLeafChildrenFinset T hT r x := fun y hy ↦
      (hcs_mem y).mp (List.mem_of_mem_take (List.mem_toFinset.mp hy))
    have hI_card : I.card ≤ cap := by
      rw [List.toFinset_card_of_nodup (hcs_nd.sublist (List.take_sublist k L)), List.length_take]
      omega
    have hL_take_eq : L.take k = (cutKids.map (·.root)) := by dsimp [L, cutKids]; rw [List.map_take]
    have hL_drop_eq : L.drop k = (keepKids.map (·.root)) := by
      dsimp [L, keepKids]; rw [List.map_drop]
    have hex_child : ∀ y, y ∈ nonLeafChildrenFinset T hT r x → ∃ c ∈ cs, c.root = y :=
      fun y hy ↦ List.mem_map.mp ((hcs_mem y).mpr hy)
    let Fc (y : V) (_ : hT.IsChild r x y) : Set (Sym2 (hT.sector r y)) :=
      if hy : y ∈ nonLeafChildrenFinset T hT r x then
        let c := (hex_child y hy).choose; let hc_cs := (hex_child y hy).choose_spec.1
        (hex_child y hy).choose_spec.2 ▸
          (if y ∈ I then (hcs_ih c hc_cs).choose else (hcs_ih c hc_cs).choose_spec.choose)
      else ∅
    have hFc_cut : ∀ y (hy : hT.IsChild r x y),
        if y ∈ nonLeafChildrenFinset T hT r x then
          IsSubtreeBoundedCut T hT r y (if y ∈ I then T.degree y / 2 - 1 else T.degree y / 2)
            (Fc y hy)
        else Fc y hy = ∅ := fun y hy ↦ by
      dsimp only [Fc]; split_ifs with hnl hyI
      · exact cut_transport _ (fun v ↦ T.degree v / 2 - 1) _
          (hcs_ih _ (hex_child y hnl).choose_spec.1).choose_spec.choose_spec.1.2.1
      · exact cut_transport _ (fun v ↦ T.degree v / 2) _
          (hcs_ih _ (hex_child y hnl).choose_spec.1).choose_spec.choose_spec.2.2.1
      · rfl
    have hFc_card : ∀ y (hy : hT.IsChild r x y), y ∈ nonLeafChildrenFinset T hT r x →
        Nat.card ((T.induce (hT.sector r y)).deleteEdges (Fc y hy)).ConnectedComponent =
          if y ∈ (L.take (min L.length cap)).toFinset then treeCutG T hT r y
          else treeCutF T hT r y := fun y hy hnl ↦ by
      rw [show min L.length cap = k by rw [hL_len]]; simp only [Fc, hnl, ↓reduceDIte]
      by_cases hyI : y ∈ I
      · have hyI' : y ∈ (L.take k).toFinset := hyI; simp only [hyI, hyI', ↓reduceIte]
        exact card_transport_eq _ _ (treeCutG T hT r)
          (hcs_ih _ (hex_child y hnl).choose_spec.1).choose_spec.choose_spec.1.2.2.2
      · have hyI' : y ∉ (L.take k).toFinset := hyI; simp only [hyI, hyI', ↓reduceIte]
        exact card_transport_eq _ _ (treeCutF T hT r)
          (hcs_ih _ (hex_child y hnl).choose_spec.1).choose_spec.choose_spec.2.2.2.2
    have hFc_img : ∀ c ∈ cs, ∃ y, ∃ hy : hT.IsChild r x y, y = c.root ∧
        (c ∈ cutKids → Sym2.map Subtype.val '' Fc y hy = {e | e ∈ c.reconstructEdges true}) ∧
        (c ∈ keepKids →
          Sym2.map Subtype.val '' Fc y hy = {e | e ∈ c.reconstructEdges false}) := by
      intro c hc_cs; have hy_nl := (hcs_mem c.root).mp (List.mem_map.mpr ⟨c, hc_cs, rfl⟩)
      refine ⟨c.root, (mem_nonLeafChildrenFinset_iff.mp hy_nl).1, rfl, ?_⟩
      have hgen : ∀ (c' : DPTree V) (hc' : c' ∈ cs) (heq : c'.root = c.root),
          (c ∈ cutKids → Sym2.map Subtype.val '' (heq ▸ if c.root ∈ I then
            (hcs_ih c' hc').choose else (hcs_ih c' hc').choose_spec.choose) =
              {e | e ∈ c.reconstructEdges true}) ∧
          (c ∈ keepKids → Sym2.map Subtype.val '' (heq ▸ if c.root ∈ I then
            (hcs_ih c' hc').choose else (hcs_ih c' hc').choose_spec.choose) =
              {e | e ∈ c.reconstructEdges false}) := by
        intro c' hc' heq; obtain rfl := nodup_root_mem_eq hcs_nd hc' hc_cs heq
        rw [img_transport_self heq]; constructor <;> intro hmem
        · have hy_I : c'.root ∈ I := by
            rw [List.mem_toFinset, hL_take_eq]; exact List.mem_map.mpr ⟨c', hmem, rfl⟩
          simp only [hy_I, ↓reduceIte]; exact (hcs_ih c' hc').choose_spec.choose_spec.1.1
        · have hy_nI : c'.root ∉ I := fun hm ↦ by
            rw [List.mem_toFinset, hL_take_eq, List.mem_map] at hm; obtain ⟨c₀, hc₀, h0⟩ := hm
            exact nodup_root_take_drop_disjoint hcs_nd hc₀ hmem h0
          simp only [hy_nI, ↓reduceIte]; exact (hcs_ih c' hc').choose_spec.choose_spec.2.1
      simp only [Fc, hy_nl, ↓reduceDIte]
      exact hgen (hex_child c.root hy_nl).choose (hex_child c.root hy_nl).choose_spec.1
        (hex_child c.root hy_nl).choose_spec.2
    let F := assembleSectorEdges I Fc
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · ext e; simp only [Set.mem_ofPred_eq]; rw [reconstructEdges_eq_split]; dsimp only
      rw [hcap_eq]; simp only [List.mem_append, List.mem_flatten, List.mem_map]; constructor
      · rintro ⟨e', (⟨y, hy, hyI, rfl⟩ | ⟨y, hy, e'', he'', rfl⟩), rfl⟩
        · left; left; rw [List.mem_toFinset, hL_take_eq, List.mem_map] at hyI
          obtain ⟨c, hc, rfl⟩ := hyI; exact ⟨c, hc, rfl⟩
        · have he_sub : Sym2.map Subtype.val (Sym2.map (sectorEmb hy) e'') =
              Sym2.map Subtype.val e'' := by rcases e'' with ⟨a, b⟩; rfl
          rw [he_sub]; by_cases hnl : y ∈ nonLeafChildrenFinset T hT r x
          · obtain ⟨c, hc_cs, hcy⟩ := List.mem_map.mp ((hcs_mem y).mpr hnl)
            obtain ⟨y', hy', hy'_eq, himg_cut, himg_keep⟩ := hFc_img c hc_cs
            have hy_eq : y' = y := hy'_eq.trans hcy; cases hy_eq
            have he_img : Sym2.map Subtype.val e'' ∈ Sym2.map Subtype.val '' Fc y hy :=
              ⟨e'', he'', rfl⟩
            rcases List.mem_append.mp ((List.take_append_drop k cs).symm ▸ hc_cs) with
              hc_cut | hc_keep
            · rw [himg_cut hc_cut] at he_img
              exact Or.inl (Or.inr ⟨c.reconstructEdges true, ⟨c, hc_cut, rfl⟩, he_img⟩)
            · rw [himg_keep hc_keep] at he_img
              exact Or.inr ⟨c.reconstructEdges false, ⟨c, hc_keep, rfl⟩, he_img⟩
          · exfalso; dsimp only [Fc] at he''; split_ifs at he''; exact Set.notMem_empty e'' he''
      · rintro ((⟨c, hc, rfl⟩ | ⟨l, ⟨c, hc, rfl⟩, hel⟩) | ⟨l, ⟨c, hc, rfl⟩, hel⟩)
        · have hc_cs := (List.take_sublist k cs).mem hc
          have hy_ch := (mem_nonLeafChildrenFinset_iff.mp ((hcs_mem c.root).mp
            (List.mem_map.mpr ⟨c, hc_cs, rfl⟩))).1
          have hy_I : c.root ∈ I := by
            rw [List.mem_toFinset, hL_take_eq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
          exact ⟨s(⟨x, hT.self_mem_sector r x⟩, ⟨c.root, hy_ch.isAncestor⟩),
            (mem_assembleSectorEdges_top Fc hy_ch).mpr hy_I, rfl⟩
        · obtain ⟨y, hy, _, himg_cut, _⟩ := hFc_img c ((List.take_sublist k cs).mem hc)
          obtain ⟨e'', he'', rfl⟩ : e ∈ Sym2.map Subtype.val '' Fc y hy := by
            rw [himg_cut hc]; exact hel
          exact ⟨Sym2.map (sectorEmb hy) e'', Or.inr ⟨y, hy, e'', he'', rfl⟩,
            by rcases e'' with ⟨a, b⟩; rfl⟩
        · obtain ⟨y, hy, _, _, himg_keep⟩ := hFc_img c ((List.drop_sublist k cs).mem hc)
          obtain ⟨e'', he'', rfl⟩ : e ∈ Sym2.map Subtype.val '' Fc y hy := by
            rw [himg_keep hc]; exact hel
          exact ⟨Sym2.map (sectorEmb hy) e'', Or.inr ⟨y, hy, e'', he'', rfl⟩,
            by rcases e'' with ⟨a, b⟩; rfl⟩
    · refine isSubtreeBoundedCut_assemble hT hI_sub hI_card Fc fun y hy ↦ ?_
      have hc := hFc_cut y hy; convert hc
    · have hcard_dp := card_components_assemble_dp hT cap hchild_ih_dp hcs_nd hcs_mem Fc hFc_card
      dsimp only at hcard_dp; rw [show min L.length cap = k by rw [hL_len]] at hcard_dp
      have hlen_rec : 1 + (DPTree.reconstructEdges (.node x deg fVal gVal hVal ops ls cs)
          cutFromParent).length =
          1 + ((L.take k).map (treeCutG T hT r)).sum +
            ((L.drop k).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
        rw [reconstructEdges_eq_split]; dsimp only; rw [hcap_eq]
        simp only [List.length_append, List.length_map, List.length_flatten, List.map_map]
        have hcut_len : cutKids.length +
            (cutKids.map (List.length ∘ fun c ↦ c.reconstructEdges true)).sum =
            ((L.take k).map (treeCutG T hT r)).sum := by
          rw [hL_take_eq, List.map_map, ← list_sum_map_one_add]; congr 1
          refine List.map_congr_left fun c hc ↦ ?_; dsimp only [Function.comp_apply]
          have hsp := (hcs_ih c ((List.take_sublist k cs).mem hc)).choose_spec.choose_spec.1.2.2
          exact hsp.1.symm.trans hsp.2
        have hkeep_len : (keepKids.map (List.length ∘ fun c ↦ c.reconstructEdges false)).sum =
            ((L.drop k).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
          rw [hL_drop_eq, List.map_map]; congr 1
          refine List.map_congr_left fun c hc ↦ ?_; dsimp only [Function.comp_apply]
          have hsp := (hcs_ih c ((List.drop_sublist k cs).mem hc)).choose_spec.choose_spec.2.2.2
          have hF1 : 1 ≤ treeCutF T hT r c.root := treeCutF_ge_one hT r c.root; omega
        have hk1 : cs.take (min cs.length cap) = cutKids := rfl
        have hk2 : cs.drop (min cs.length cap) = keepKids := rfl
        rw [hk1, hk2]; omega
      exact hcard_dp.trans hlen_rec.symm
    · have hcard_dp := card_components_assemble_dp hT cap hchild_ih_dp hcs_nd hcs_mem Fc hFc_card
      dsimp only at hcard_dp; have hk_eq : min L.length cap = k := by rw [hL_len]
      rw [hk_eq] at hcard_dp; rw [hcard_dp, ← hk_eq]
      cases cutFromParent
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hxr : x = r
        · subst hxr; simp only [↓reduceIte]
          exact (treeCutRoot_eq_dp hT x hcs_nd hcs_mem hL_pw).symm
        · simp only [eq_false hxr, ↓reduceIte]
          exact (treeCutF_eq_dp hT hxr hcs_nd hcs_mem hL_pw).symm
      · simp only [↓reduceIte]; obtain ⟨hxr, hdeg1⟩ := hcut_pre rfl
        exact (treeCutG_eq_dp hT hxr hdeg1 hcs_nd hcs_mem hL_pw).symm

private lemma reconstructEdges_root_correct [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r : V} (t : DPTree V) (ht : t.Matches hT r)
    (hroot : t.root = r) :
    ∃ F : Set (Sym2 (hT.sector r r)),
      Sym2.map (rootSectorEquiv hT r) '' F = {e : Sym2 V | e ∈ t.reconstructEdges false} ∧
      IsSubtreeBoundedCut T hT r r (T.degree r / 2) F ∧
      Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent =
        1 + (t.reconstructEdges false).length ∧
      Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent =
        treeCutRoot T hT r := by
  classical
  obtain ⟨F, hF⟩ := reconstructEdges_correct t ht false (fun h ↦ by cases h)
  cases hroot; simp only [Bool.false_eq_true, ↓reduceIte] at hF; exact ⟨F, hF⟩

/-! ### Correctness of Preorder Component Coloring `assignColors` -/

private lemma mem_reconstructEdges_sector [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r : V} :
    ∀ t : DPTree V, t.Matches hT r → ∀ cutFromParent u v,
      s(u, v) ∈ t.reconstructEdges cutFromParent →
      u ∈ sectorFinset T hT r t.root ∧ v ∈ sectorFinset T hT r t.root
  | .node x deg f g h o ls cs, hm, cutFromParent, u, v, he => by
    rw [DPTree.matches_node_iff] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, hcs_mem, _, _, hcs_m⟩
    have hcs_child : ∀ c ∈ cs, hT.IsChild r x c.root := fun c hc ↦
      (mem_nonLeafChildrenFinset_iff.mp ((hcs_mem c.root).mp (List.mem_map.mpr ⟨c, hc, rfl⟩))).1
    dsimp only [DPTree.root]; rw [reconstructEdges_eq_split] at he; dsimp only at he
    simp only [List.mem_append, List.mem_flatten, List.mem_map] at he
    rcases he with (⟨c, hc, heq⟩ | ⟨_, ⟨c, hc, rfl⟩, hel⟩) | ⟨_, ⟨c, hc, rfl⟩, hel⟩
    · have hc_ch := hcs_child c ((List.take_sublist _ cs).mem hc)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨mem_sectorFinset_iff.mpr (hT.self_mem_sector r x),
          mem_sectorFinset_iff.mpr hc_ch.isAncestor⟩
      · exact ⟨mem_sectorFinset_iff.mpr hc_ch.isAncestor,
          mem_sectorFinset_iff.mpr (hT.self_mem_sector r x)⟩
    · have hc_cs := (List.take_sublist _ cs).mem hc
      obtain ⟨hu, hv⟩ := mem_reconstructEdges_sector c (hcs_m c hc_cs) true u v hel
      simp only [mem_sectorFinset_iff] at hu hv ⊢
      exact ⟨hT.isAncestor_trans (hcs_child c hc_cs).isAncestor hu,
        hT.isAncestor_trans (hcs_child c hc_cs).isAncestor hv⟩
    · have hc_cs := (List.drop_sublist _ cs).mem hc
      obtain ⟨hu, hv⟩ := mem_reconstructEdges_sector c (hcs_m c hc_cs) false u v hel
      simp only [mem_sectorFinset_iff] at hu hv ⊢
      exact ⟨hT.isAncestor_trans (hcs_child c hc_cs).isAncestor hu,
        hT.isAncestor_trans (hcs_child c hc_cs).isAncestor hv⟩

private def AssignColorsSpec [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (t : DPTree V)
    (cutFromParent : Bool) (myColor nextColor : ℕ) (col : V → ℕ) : Prop :=
  let res := t.assignColors cutFromParent myColor nextColor col
  let col' := res.1; let endNext := res.2
  endNext = nextColor + (t.reconstructEdges cutFromParent).length ∧
  (∀ v ∉ sectorFinset T hT r t.root, col' v = col v) ∧ col' t.root = myColor ∧
  (∀ v ∈ sectorFinset T hT r t.root,
    col' v = myColor ∨ (nextColor ≤ col' v ∧ col' v < endNext)) ∧
  (∀ k, nextColor ≤ k → k < endNext → ∃ v ∈ sectorFinset T hT r t.root, col' v = k) ∧
  (∀ u ∈ sectorFinset T hT r t.root, ∀ v ∈ sectorFinset T hT r t.root, T.Adj u v →
    (col' u = col' v ↔ s(u, v) ∉ t.reconstructEdges cutFromParent))

private lemma assignColorsList_spec [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) (xs : List (DPTree V)) (isCut : Bool)
    (hnd : (xs.map (·.root)).Nodup) (hsub : ∀ c ∈ xs, hT.IsChild r x c.root)
    (hih : ∀ c ∈ xs, ∀ myC nextC col, myC < nextC → AssignColorsSpec hT r c isCut myC nextC col) :
    ∀ (myColor nextColor : ℕ) (col : V → ℕ), myColor < nextColor →
      let res := DPTree.assignColorsList xs isCut myColor nextColor col
      let col' := res.1; let endNext := res.2
      endNext = nextColor + (if isCut then xs.length else 0) +
        (xs.map (fun c ↦ (c.reconstructEdges isCut).length)).sum ∧
      (∀ v, (∀ c ∈ xs, v ∉ sectorFinset T hT r c.root) → col' v = col v) ∧
      (∀ c ∈ xs, if isCut then nextColor ≤ col' c.root ∧ col' c.root < endNext
        else col' c.root = myColor) ∧
      (∀ c ∈ xs, ∀ v ∈ sectorFinset T hT r c.root,
        if isCut then nextColor ≤ col' v ∧ col' v < endNext
        else col' v = myColor ∨ (nextColor ≤ col' v ∧ col' v < endNext)) ∧
      (∀ k, nextColor ≤ k → k < endNext →
        ∃ c ∈ xs, ∃ v ∈ sectorFinset T hT r c.root, col' v = k) ∧
      (∀ c ∈ xs, ∀ u ∈ sectorFinset T hT r c.root, ∀ v ∈ sectorFinset T hT r c.root,
        T.Adj u v → (col' u = col' v ↔ s(u, v) ∉ c.reconstructEdges isCut)) := by
  induction xs with
  | nil => intro myColor nextColor col _; dsimp only; rw [DPTree.assignColorsList]; simp
  | cons c cs ih =>
    intro myColor nextColor col hmy; dsimp only; rw [DPTree.assignColorsList]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hc_ih := hih c (List.mem_cons_self ..) (if isCut then nextColor else myColor)
      (if isCut then nextColor + 1 else nextColor) col
      (by cases isCut
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hmy
          · simp only [↓reduceIte]; exact Nat.lt_succ_self _)
    dsimp only [AssignColorsSpec] at hc_ih
    set res1 := if isCut then c.assignColors true nextColor (nextColor + 1) col
      else c.assignColors false myColor nextColor col
    have hres1_eq : res1 = c.assignColors isCut (if isCut then nextColor else myColor)
        (if isCut then nextColor + 1 else nextColor) col := by cases isCut <;> rfl
    rw [← hres1_eq] at hc_ih; set col1 := res1.1; set next1 := res1.2
    have hmy1 : myColor < next1 := by
      have h1 := hc_ih.1; cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> omega
    have hcs_ih := ih hnd.2 (fun d hd ↦ hsub d (List.mem_cons_of_mem c hd))
      (fun d hd ↦ hih d (List.mem_cons_of_mem c hd)) myColor next1 col1 hmy1
    dsimp only at hcs_ih
    set res2 := DPTree.assignColorsList cs isCut myColor next1 col1
    set col2 := res2.1; set endNext := res2.2
    have hdisj : ∀ d ∈ cs, ∀ v ∈ sectorFinset T hT r c.root, v ∉ sectorFinset T hT r d.root := by
      intro d hd v hv hvd
      have hne : c.root ≠ d.root := fun heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
      rw [mem_sectorFinset_iff] at hv hvd
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        (hsub c (List.mem_cons_self ..)) (hsub d (List.mem_cons_of_mem c hd)) hne) hv hvd
    have hc_pres : ∀ v ∈ sectorFinset T hT r c.root, col2 v = col1 v := fun v hv ↦
      hcs_ih.2.1 v (fun d hd ↦ hdisj d hd v hv)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hc_ih.1; have h2 := hcs_ih.1
      cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega
    · intro v hv; rw [hcs_ih.2.1 v (fun d hd ↦ hv d (List.mem_cons_of_mem c hd)),
        hc_ih.2.1 v (hv c (List.mem_cons_self ..))]
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hd_cs
      · rw [hc_pres d.root (mem_sectorFinset_iff.mpr (hT.self_mem_sector r d.root)), hc_ih.2.2.1]
        have h1 := hc_ih.1; have h2 := hcs_ih.1; cases isCut
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        · simp only [↓reduceIte] at h1 h2 ⊢; omega
      · have hd_bd := hcs_ih.2.2.1 d hd_cs; have h1 := hc_ih.1; have h2 := hcs_ih.1
        cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 hd_bd ⊢ <;> omega
    · intro d hd v hv; rcases List.mem_cons.mp hd with rfl | hd_cs
      · rw [hc_pres v hv]; have h1 := hc_ih.1; have h2 := hcs_ih.1; cases isCut
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc_ih h1 h2 ⊢
          exact (hc_ih.2.2.2.1 v hv).imp id fun hbd ↦ ⟨hbd.1, by omega⟩
        · simp only [↓reduceIte] at hc_ih h1 h2 ⊢
          rcases hc_ih.2.2.2.1 v hv with heq | hbd <;> omega
      · have hd_bd := hcs_ih.2.2.2.1 d hd_cs v hv; have h1 := hc_ih.1; have h2 := hcs_ih.1
        cases isCut
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 hd_bd ⊢
          exact hd_bd.imp id fun h1' ↦ ⟨by omega, h1'.2⟩
        · simp only [↓reduceIte] at h1 h2 hd_bd ⊢; omega
    · intro k hk1 hk2; by_cases hk_lt : k < next1
      · cases isCut
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc_ih
          obtain ⟨v, hv, hvk⟩ := hc_ih.2.2.2.2.1 k hk1 hk_lt
          refine ⟨c, List.mem_cons_self .., v, hv, ?_⟩; rw [hc_pres v hv, hvk]
        · simp only [↓reduceIte] at hc_ih; by_cases hk_eq : k = nextColor
          · refine ⟨c, List.mem_cons_self .., c.root,
              mem_sectorFinset_iff.mpr (hT.self_mem_sector r c.root), ?_⟩
            rw [hc_pres c.root (mem_sectorFinset_iff.mpr (hT.self_mem_sector r c.root)),
              hc_ih.2.2.1, hk_eq]
          · obtain ⟨v, hv, hvk⟩ := hc_ih.2.2.2.2.1 k (by omega) hk_lt
            refine ⟨c, List.mem_cons_self .., v, hv, ?_⟩; rw [hc_pres v hv, hvk]
      · have h1 := hc_ih.1
        have hnext1_ge : nextColor ≤ next1 := by
          cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> omega
        obtain ⟨d, hd, v, hv, hvk⟩ := hcs_ih.2.2.2.2.1 k (by omega) hk2
        exact ⟨d, List.mem_cons_of_mem c hd, v, hv, hvk⟩
    · intro d hd u hu v hv hadj; rcases List.mem_cons.mp hd with rfl | hd_cs
      · rw [hc_pres u hu, hc_pres v hv]; exact hc_ih.2.2.2.2.2 u hu v hv hadj
      · exact hcs_ih.2.2.2.2.2 d hd_cs u hu v hv hadj

private lemma assignColors_spec [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r : V} :
    ∀ (t : DPTree V), t.Matches hT r →
      ∀ (cutFromParent : Bool) (myColor nextColor : ℕ) (col : V → ℕ), myColor < nextColor →
        AssignColorsSpec hT r t cutFromParent myColor nextColor col
  | .node x deg f g h o ls cs, hm, cutFromParent, myColor, nextColor, col, hmy => by
    classical
    rw [DPTree.matches_node_iff] at hm
    rcases hm with ⟨hdeg, _, _, _, hls_nd, hls_mem, hcs_nd, hcs_mem, _, _, hcs_m⟩
    have hcs_ih : ∀ c ∈ cs, ∀ b myC nextC col', myC < nextC →
        AssignColorsSpec hT r c b myC nextC col' := fun c hc ↦ assignColors_spec c (hcs_m c hc)
    dsimp only [AssignColorsSpec, DPTree.root]; rw [DPTree.assignColors]
    set col0 : V → ℕ := fun v ↦ if v = x ∨ v ∈ ls then myColor else col v
    set cap := if cutFromParent then deg / 2 - 1 else deg / 2
    set k := min cs.length cap; set cutKids := cs.take k; set keepKids := cs.drop k
    have hcs_child : ∀ c ∈ cs, hT.IsChild r x c.root := fun c hc ↦
      (mem_nonLeafChildrenFinset_iff.mp ((hcs_mem c.root).mp (List.mem_map.mpr ⟨c, hc, rfl⟩))).1
    have hcut_spec := assignColorsList_spec hT r x cutKids true
      (by dsimp only [cutKids]; rw [List.map_take]; exact hcs_nd.sublist (List.take_sublist k _))
      (fun c hc ↦ hcs_child c ((List.take_sublist k cs).mem hc))
      (fun c hc ↦ hcs_ih c ((List.take_sublist k cs).mem hc) true) myColor nextColor col0 hmy
    dsimp only at hcut_spec
    set res1 := DPTree.assignColorsList cutKids true myColor nextColor col0
    set col1 := res1.1; set next1 := res1.2; have hmy1 : myColor < next1 := by omega
    have hkeep_spec := assignColorsList_spec hT r x keepKids false
      (by dsimp only [keepKids]; rw [List.map_drop]; exact hcs_nd.sublist (List.drop_sublist k _))
      (fun c hc ↦ hcs_child c ((List.drop_sublist k cs).mem hc))
      (fun c hc ↦ hcs_ih c ((List.drop_sublist k cs).mem hc) false) myColor next1 col1 hmy1
    dsimp only at hkeep_spec
    set res2 := DPTree.assignColorsList keepKids false myColor next1 col1
    set col2 := res2.1; set endNext := res2.2
    have hdisj_cut_keep : ∀ c ∈ cutKids, ∀ d ∈ keepKids,
        ∀ v ∈ sectorFinset T hT r c.root, v ∉ sectorFinset T hT r d.root :=
      fun c hc d hd v hvc hvd ↦ by
        rw [mem_sectorFinset_iff] at hvc hvd
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
          (hcs_child c ((List.take_sublist k cs).mem hc))
          (hcs_child d ((List.drop_sublist k cs).mem hd))
          (nodup_root_take_drop_disjoint hcs_nd hc hd)) hvc hvd
    have hcut_pres : ∀ c ∈ cutKids, ∀ v ∈ sectorFinset T hT r c.root, col2 v = col1 v :=
      fun c hc v hv ↦ hkeep_spec.2.1 v (fun d hd ↦ hdisj_cut_keep c hc d hd v hv)
    have hnot_child_x : ∀ c ∈ cs, x ∉ sectorFinset T hT r c.root := fun c hc hx ↦ by
      rw [mem_sectorFinset_iff] at hx; exact hT.notMem_sector_of_isChild (hcs_child c hc) hx
    have hnot_child_leaf : ∀ ℓ ∈ ls, ∀ c ∈ cs, ℓ ∉ sectorFinset T hT r c.root :=
      fun ℓ hℓ c hc hmem ↦ by
        have hℓ_ch : hT.IsChild r x ℓ := (hT.mem_childrenFinset_iff).mp ((hls_mem ℓ).mp hℓ).1
        have hne : ℓ ≠ c.root := fun heq ↦ ((hls_mem ℓ).mp hℓ).2
          (heq ▸ (hcs_mem c.root).mp (List.mem_map.mpr ⟨c, hc, rfl⟩))
        rw [mem_sectorFinset_iff] at hmem
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hℓ_ch (hcs_child c hc) hne)
          (hT.self_mem_sector r ℓ) hmem
    have hx_col : col2 x = myColor := by
      rw [hkeep_spec.2.1 x (fun d hd ↦ hnot_child_x d ((List.drop_sublist k cs).mem hd)),
        hcut_spec.2.1 x (fun d hd ↦ hnot_child_x d ((List.take_sublist k cs).mem hd))]; simp [col0]
    have hls_col : ∀ ℓ ∈ ls, col2 ℓ = myColor := fun ℓ hℓ ↦ by
      rw [hkeep_spec.2.1 ℓ (fun d hd ↦ hnot_child_leaf ℓ hℓ d ((List.drop_sublist k cs).mem hd)),
        hcut_spec.2.1 ℓ (fun d hd ↦ hnot_child_leaf ℓ hℓ d ((List.take_sublist k cs).mem hd))]
      simp [col0, hℓ]
    have hrec_len : (DPTree.reconstructEdges (.node x deg f g h o ls cs) cutFromParent).length =
        cutKids.length + (cutKids.map (fun c ↦ (c.reconstructEdges true).length)).sum +
        (keepKids.map (fun c ↦ (c.reconstructEdges false).length)).sum := by
      rw [reconstructEdges_eq_split]; dsimp only
      simp only [List.length_append, List.length_map, List.length_flatten, List.map_map]; rfl
    have hmem_sec_cases : ∀ v ∈ sectorFinset T hT r x,
        v = x ∨ (v ∈ ls) ∨ (∃ c ∈ cutKids, v ∈ sectorFinset T hT r c.root) ∨
          (∃ c ∈ keepKids, v ∈ sectorFinset T hT r c.root) := fun v hv ↦ by
      by_cases hvx : v = x
      · exact Or.inl hvx
      · right; rw [mem_sectorFinset_iff] at hv
        obtain ⟨y, ⟨hy_ch, hvy⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := v)).mp ⟨hv, hvx⟩
        by_cases hnl : y ∈ nonLeafChildrenFinset T hT r x
        · right; obtain ⟨c, hc_cs, rfl⟩ := List.mem_map.mp ((hcs_mem y).mpr hnl)
          rcases List.mem_append.mp ((List.take_append_drop k cs).symm ▸ hc_cs) with hc | hc
          · exact Or.inl ⟨c, hc, mem_sectorFinset_iff.mpr hvy⟩
          · exact Or.inr ⟨c, hc, mem_sectorFinset_iff.mpr hvy⟩
        · left; rw [leaf_sector_eq_singleton hT hy_ch hnl, Set.mem_singleton_iff] at hvy; subst hvy
          exact (hls_mem v).mpr ⟨(hT.mem_childrenFinset_iff).mpr hy_ch, hnl⟩
    refine ⟨?_, ?_, hx_col, ?_, ?_, ?_⟩
    · rw [hrec_len]; simp only [↓reduceIte, Bool.false_eq_true] at hcut_spec hkeep_spec; omega
    · intro v hv
      have hnot_cut : ∀ c ∈ cutKids, v ∉ sectorFinset T hT r c.root := fun c hc hmem ↦ by
        rw [mem_sectorFinset_iff] at hmem
        exact hv (mem_sectorFinset_iff.mpr (hT.isAncestor_trans
          (hcs_child c ((List.take_sublist k cs).mem hc)).isAncestor hmem))
      have hnot_keep : ∀ c ∈ keepKids, v ∉ sectorFinset T hT r c.root := fun c hc hmem ↦ by
        rw [mem_sectorFinset_iff] at hmem
        exact hv (mem_sectorFinset_iff.mpr (hT.isAncestor_trans
          (hcs_child c ((List.drop_sublist k cs).mem hc)).isAncestor hmem))
      have hvx : v ≠ x := fun heq ↦
        hv (by rw [heq]; exact mem_sectorFinset_iff.mpr (hT.self_mem_sector r x))
      have hvls : v ∉ ls := fun hmem ↦ hv (mem_sectorFinset_iff.mpr
        ((hT.mem_childrenFinset_iff).mp ((hls_mem v).mp hmem).1).isAncestor)
      rw [hkeep_spec.2.1 v hnot_keep, hcut_spec.2.1 v hnot_cut]; simp [col0, hvx, hvls]
    · intro v hv
      rcases hmem_sec_cases v hv with rfl | hvls | ⟨c, hc, hvc⟩ | ⟨c, hc, hvc⟩
      · exact Or.inl hx_col
      · exact Or.inl (hls_col v hvls)
      · rw [hcut_pres c hc v hvc]
        have hbd := hcut_spec.2.2.2.1 c hc v hvc; simp only [↓reduceIte] at hbd
        exact Or.inr ⟨hbd.1, by omega⟩
      · have hbd := hkeep_spec.2.2.2.1 c hc v hvc
        simp only [Bool.false_eq_true, ↓reduceIte] at hbd
        rcases hbd with heq | hbd'
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hbd'.2⟩
    · intro m hm1 hm2; by_cases hm_lt : m < next1
      · obtain ⟨c, hc, v, hv, hvm⟩ := hcut_spec.2.2.2.2.1 m hm1 hm_lt
        refine ⟨v, mem_sectorFinset_iff.mpr (hT.isAncestor_trans
          (hcs_child c ((List.take_sublist k cs).mem hc)).isAncestor
          (mem_sectorFinset_iff.mp hv)), ?_⟩; rw [hcut_pres c hc v hv, hvm]
      · obtain ⟨c, hc, v, hv, hvm⟩ := hkeep_spec.2.2.2.2.1 m (by omega) hm2
        exact ⟨v, mem_sectorFinset_iff.mpr (hT.isAncestor_trans
          (hcs_child c ((List.drop_sublist k cs).mem hc)).isAncestor
          (mem_sectorFinset_iff.mp hv)), hvm⟩
    · intro u hu v hv hadj
      have hnot_sub : ∀ d ∈ cs, ∀ b : Bool, ∀ y, s(x, y) ∉ d.reconstructEdges b :=
        fun d hd b y hmem ↦
          hnot_child_x d hd (mem_reconstructEdges_sector d (hcs_m d hd) b x y hmem).1
      have hnot_top_of : ∀ y, (∀ d ∈ cutKids, y ≠ d.root) →
          s(x, y) ∉ cutKids.map (fun c ↦ s(x, c.root)) ++
            (cutKids.map (fun c ↦ c.reconstructEdges true)).flatten ++
            (keepKids.map (fun c ↦ c.reconstructEdges false)).flatten := by
        intro y hy_ne; simp only [List.mem_append, List.mem_flatten, List.mem_map]
        rintro ((⟨d, hd, heq⟩ | ⟨_, ⟨d, hd, rfl⟩, hed⟩) | ⟨_, ⟨d, hd, rfl⟩, hed⟩)
        · rcases Sym2.eq_iff.mp heq with ⟨_, hd_eq⟩ | ⟨_, hd_eq⟩
          · exact hy_ne d hd hd_eq.symm
          · exact hT.notMem_sector_of_isChild (hcs_child d ((List.take_sublist k cs).mem hd))
              (by rw [← hd_eq]; exact hT.self_mem_sector r d.root)
        · exact hnot_sub d ((List.take_sublist k cs).mem hd) true y hed
        · exact hnot_sub d ((List.drop_sublist k cs).mem hd) false y hed
      have htop_adj : ∀ y ∈ hT.childrenFinset r x, (col2 x = col2 y ↔
          s(x, y) ∉ DPTree.reconstructEdges (.node x deg f g h o ls cs) cutFromParent) :=
        fun y hy ↦ by
          by_cases hnl : y ∈ nonLeafChildrenFinset T hT r x
          · obtain ⟨c, hc_cs, rfl⟩ := List.mem_map.mp ((hcs_mem y).mpr hnl)
            rcases List.mem_append.mp ((List.take_append_drop k cs).symm ▸ hc_cs) with
              hc_cut | hc_keep
            · have hmem_top : s(x, c.root) ∈
                  DPTree.reconstructEdges (.node x deg f g h o ls cs) cutFromParent := by
                rw [reconstructEdges_eq_split]; dsimp only
                exact List.mem_append_left _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨c, hc_cut, rfl⟩))
              have hcol_c : nextColor ≤ col2 c.root := by
                rw [hcut_pres c hc_cut c.root
                  (mem_sectorFinset_iff.mpr (hT.self_mem_sector r c.root))]
                have hb := hcut_spec.2.2.1 c hc_cut; simp only [↓reduceIte] at hb; exact hb.1
              rw [hx_col]; exact iff_of_false (by omega) (not_not.mpr hmem_top)
            · have hnot_top := hnot_top_of c.root fun d hd heq ↦
                nodup_root_take_drop_disjoint hcs_nd hd hc_keep heq.symm
              have hcol_c := hkeep_spec.2.2.1 c hc_keep
              simp only [Bool.false_eq_true, ↓reduceIte] at hcol_c
              rw [reconstructEdges_eq_split]; dsimp only; rw [hx_col, hcol_c]
              exact iff_of_true rfl hnot_top
          · have hy_ls : y ∈ ls := (hls_mem y).mpr ⟨hy, hnl⟩
            have hnot_top := hnot_top_of y fun d hd heq ↦ hnl (heq ▸ (hcs_mem d.root).mp
              (List.mem_map.mpr ⟨d, (List.take_sublist k cs).mem hd, rfl⟩))
            rw [reconstructEdges_eq_split]; dsimp only; rw [hx_col, hls_col y hy_ls]
            exact iff_of_true rfl hnot_top
      have hsec_child_adj : ∀ c ∈ cs, ∀ a ∈ sectorFinset T hT r c.root,
          ∀ b ∈ sectorFinset T hT r c.root,
          (s(a, b) ∈ DPTree.reconstructEdges (.node x deg f g h o ls cs) cutFromParent ↔
            if c ∈ cutKids then s(a, b) ∈ c.reconstructEdges true
            else s(a, b) ∈ c.reconstructEdges false) := fun c hc a ha b hb ↦ by
        have ha_ne : a ≠ x := fun heq ↦ hnot_child_x c hc (heq ▸ ha)
        have hb_ne : b ≠ x := fun heq ↦ hnot_child_x c hc (heq ▸ hb)
        have hdisj_mem : ∀ d ∈ cs, ∀ bd : Bool, s(a, b) ∈ d.reconstructEdges bd → d = c :=
          fun d hd bd hed ↦ by
            obtain ⟨ha_d, _⟩ := mem_reconstructEdges_sector d (hcs_m d hd) bd a b hed
            by_contra hdc
            have hne_r : d.root ≠ c.root := fun heq_r ↦ hdc (nodup_root_mem_eq hcs_nd hd hc heq_r)
            rw [mem_sectorFinset_iff] at ha ha_d
            exact Set.disjoint_left.mp
              (hT.disjoint_sector_of_isChild_ne (hcs_child d hd) (hcs_child c hc) hne_r) ha_d ha
        have hnot_top_edge : ∀ d ∈ cutKids, s(a, b) ≠ s(x, d.root) := fun d _ heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha_ne h1
          · exact hb_ne h2
        rw [reconstructEdges_eq_split]; dsimp only
        simp only [List.mem_append, List.mem_flatten, List.mem_map]; constructor
        · rintro ((⟨d, hd, heq⟩ | ⟨_, ⟨d, hd, rfl⟩, hed⟩) | ⟨_, ⟨d, hd, rfl⟩, hed⟩)
          · exact (hnot_top_edge d hd heq.symm).elim
          · obtain rfl := hdisj_mem d ((List.take_sublist k cs).mem hd) true hed
            have hd' : d ∈ cutKids := hd; simp only [hd', ↓reduceIte]; exact hed
          · obtain rfl := hdisj_mem d ((List.drop_sublist k cs).mem hd) false hed
            have hd_not : d ∉ cutKids := fun hcut ↦ nodup_root_take_drop_disjoint hcs_nd hcut hd rfl
            simp only [hd_not, ↓reduceIte]; exact hed
        · intro hmem; split_ifs at hmem with hcut
          · exact Or.inl (Or.inr ⟨c.reconstructEdges true, ⟨c, hcut, rfl⟩, hmem⟩)
          · exact Or.inr ⟨c.reconstructEdges false,
              ⟨c, (List.mem_append.mp ((List.take_append_drop k cs).symm ▸ hc)).resolve_left hcut,
                rfl⟩, hmem⟩
      by_cases hux : u = x
      · subst hux; exact htop_adj v (by
          rw [hT.mem_childrenFinset_iff]
          rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
          · exact h
          · exact (hT.notMem_sector_of_isChild h (mem_sectorFinset_iff.mp hv)).elim)
      · by_cases hvx : v = x
        · subst hvx; rw [eq_comm, Sym2.eq_swap]; exact htop_adj u (by
            rw [hT.mem_childrenFinset_iff]
            rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj.symm with h | h
            · exact h
            · exact (hT.notMem_sector_of_isChild h (mem_sectorFinset_iff.mp hu)).elim)
        · rw [mem_sectorFinset_iff] at hu hv
          obtain ⟨y₁, ⟨hy₁_ch, huy₁⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := u)).mp ⟨hu, hux⟩
          obtain ⟨y₂, ⟨hy₂_ch, hvy₂⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := v)).mp ⟨hv, hvx⟩
          have hy_eq : y₁ = y₂ := by
            by_contra hne
            exact hvx (adj_sector_boundary hy₁_ch huy₁ ((Set.disjoint_left.mp
              (hT.disjoint_sector_of_isChild_ne hy₁_ch hy₂_ch hne).symm) hvy₂) hadj).2
          subst hy_eq
          by_cases hnl : y₁ ∈ nonLeafChildrenFinset T hT r x
          · obtain ⟨c, hc_cs, rfl⟩ := List.mem_map.mp ((hcs_mem y₁).mpr hnl)
            have hu_c : u ∈ sectorFinset T hT r c.root := mem_sectorFinset_iff.mpr huy₁
            have hv_c : v ∈ sectorFinset T hT r c.root := mem_sectorFinset_iff.mpr hvy₂
            have hedge := hsec_child_adj c hc_cs u hu_c v hv_c
            rcases List.mem_append.mp ((List.take_append_drop k cs).symm ▸ hc_cs) with
              hc_cut | hc_keep
            · have hc_cut' : c ∈ cutKids := hc_cut; simp only [hc_cut', ↓reduceIte] at hedge
              rw [hedge, hcut_pres c hc_cut u hu_c, hcut_pres c hc_cut v hv_c]
              exact hcut_spec.2.2.2.2.2 c hc_cut u hu_c v hv_c hadj
            · have hc_not : c ∉ cutKids := fun hcut ↦
                nodup_root_take_drop_disjoint hcs_nd hcut hc_keep rfl
              simp only [hc_not, ↓reduceIte] at hedge
              rw [hedge]; exact hkeep_spec.2.2.2.2.2 c hc_keep u hu_c v hv_c hadj
          · exfalso
            rw [leaf_sector_eq_singleton hT hy₁_ch hnl, Set.mem_singleton_iff] at huy₁ hvy₂
            exact hadj.ne (huy₁.trans hvy₂.symm)

/-! ### Main Linear-Time Tree Algorithm Theorems -/

/-- Canonical finite-graph adjacency list representation `(T.neighborFinset v).toList`. -/
noncomputable def treeNeighborList (T : SimpleGraph V) [T.LocallyFinite] (v : V) :
    List V :=
  (T.neighborFinset v).toList

/-- Specification of `treeNeighborList`: each adjacency list is duplicate-free and enumerates
`T.Adj v`. -/
theorem treeNeighborList_spec (T : SimpleGraph V) [T.LocallyFinite] (v : V) :
    (treeNeighborList T v).Nodup ∧ ∀ u, u ∈ treeNeighborList T v ↔ T.Adj v u :=
  ⟨Finset.nodup_toList _, fun _ ↦ by simp [treeNeighborList, SimpleGraph.mem_neighborFinset]⟩

private lemma buildDPTree_root_matches [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    (buildDPTree nbrs (Fintype.card V) none r).Matches hT r ∧
    (buildDPTree nbrs (Fintype.card V) none r).root = r := by
  have hcard_le : (sectorFinset T hT r r).card ≤ Fintype.card V := by
    rw [sectorFinset_root_eq_univ hT r, Finset.card_univ]
  have hm := buildDPTree_matches hT nbrs r hnbrs (sectorFinset T hT r r).card r
    (Fintype.card V) rfl hcard_le
  simp only [ite_true] at hm
  exact ⟨hm, buildDPTree_root_eq nbrs (Fintype.card V) none r⟩

/-- The computable DP optimum `treeRootVal nbrs (Fintype.card V) r` equals
`majorityCChromaticNum T` for every finite tree `(T, r)` and valid adjacency lists `nbrs`. -/
theorem treeRootVal_eq_majorityCChromaticNum [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    treeRootVal nbrs (Fintype.card V) r = majorityCChromaticNum T := by
  obtain ⟨hm, hroot⟩ := buildDPTree_root_matches hT nbrs r hnbrs
  rw [DPTree.matches_iff] at hm; rw [treeRootVal, hm.2.1, hroot]
  simp only [↓reduceIte, treeCutRoot_eq_majorityCChromaticNum]

/-- The computable preorder reconstruction `reconstructTreeCut nbrs (Fintype.card V) r` yields a
valid cut-$(s, \leqslant)$ subgraph of `T` with `s = treeRootVal nbrs (Fintype.card V) r`
connected components. -/
theorem reconstructTreeCut_isCutSLeSubgraph [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    IsCutSLeSubgraph T (treeRootVal nbrs (Fintype.card V) r)
      (reconstructTreeCut nbrs (Fintype.card V) r) ∧
    Nat.card (T.deleteEdges (reconstructTreeCut nbrs (Fintype.card V) r)).ConnectedComponent =
      treeRootVal nbrs (Fintype.card V) r := by
  obtain ⟨hm, ht_root⟩ := buildDPTree_root_matches hT nbrs r hnbrs
  set t := buildDPTree nbrs (Fintype.card V) none r
  obtain ⟨F, hF_img, hF_bnd, _, hF_root⟩ := reconstructEdges_root_correct t hm ht_root
  have hcard_T :
      Nat.card (T.deleteEdges (reconstructTreeCut nbrs (Fintype.card V) r)).ConnectedComponent =
        treeCutRoot T hT r := by
    change Nat.card (T.deleteEdges {e | e ∈ t.reconstructEdges false}).ConnectedComponent = _
    rw [← hF_img, ← card_deleteEdges_map_rootSectorEquiv hT r F, hF_root]
  have hcut := isCutSLeSubgraph_of_rootBoundedCut hT hF_bnd; rw [hF_img, hF_root] at hcut
  have hval_eq : treeRootVal nbrs (Fintype.card V) r = treeCutRoot T hT r := by
    rw [treeRootVal_eq_majorityCChromaticNum T hT nbrs r hnbrs,
      treeCutRoot_eq_majorityCChromaticNum]
  change IsCutSLeSubgraph T _ (reconstructTreeCut nbrs (Fintype.card V) r) at hcut
  rw [← hval_eq] at hcut hcard_T; exact ⟨hcut, hcard_T⟩

/-- The computable preorder coloring `treePreorderColoring nbrs (Fintype.card V) r` is a valid
surjective majority $C$-coloring of `T` using `treeRootVal nbrs (Fintype.card V) r` colors. -/
theorem treePreorderColoring_isMajorityCKColoring [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    IsMajorityCKColoring T (treeRootVal nbrs (Fintype.card V) r)
      (treePreorderColoring nbrs (Fintype.card V) r) := by
  classical
  obtain ⟨hm, ht_root⟩ := buildDPTree_root_matches hT nbrs r hnbrs
  set t := buildDPTree nbrs (Fintype.card V) none r
  obtain ⟨_, _, _, hF_len, hF_root⟩ := reconstructEdges_root_correct t hm ht_root
  have hval_root : treeRootVal nbrs (Fintype.card V) r = treeCutRoot T hT r := by
    rw [treeRootVal_eq_majorityCChromaticNum T hT nbrs r hnbrs,
      treeCutRoot_eq_majorityCChromaticNum]
  have hcol := assignColors_spec t hm false 0 1 (fun _ ↦ 0) (by omega)
  dsimp only [AssignColorsSpec] at hcol
  set col' := (t.assignColors false 0 1 (fun _ ↦ 0)).1
  set endNext := (t.assignColors false 0 1 (fun _ ↦ 0)).2
  have hend_eq : endNext = treeRootVal nbrs (Fintype.card V) r := by
    rw [hcol.1, ← hF_len, hF_root, hval_root]
  have hcol_lt : ∀ v : V, col' v < treeRootVal nbrs (Fintype.card V) r := fun v ↦ by
    have hv_mem : v ∈ sectorFinset T hT r t.root := by
      rw [ht_root, sectorFinset_root_eq_univ]; exact Finset.mem_univ v
    rcases hcol.2.2.2.1 v hv_mem with h0 | ⟨_, hlt⟩ <;> omega
  have hcol_val : ∀ v : V, (treePreorderColoring nbrs (Fintype.card V) r v).val = col' v :=
    fun v ↦ by dsimp only [treePreorderColoring]; rw [Nat.mod_eq_of_lt (hcol_lt v)]
  rw [isMajorityCKColoring_iff]; constructor
  · intro c; by_cases hc0 : c.val = 0
    · refine ⟨r, Fin.ext ?_⟩; rw [hcol_val r, hc0, ← ht_root, hcol.2.2.1]
    · obtain ⟨v, _, hv_eq⟩ := hcol.2.2.2.2.1 c.val (by omega) (by omega)
      exact ⟨v, Fin.ext ((hcol_val v).trans hv_eq)⟩
  · rw [isMajorityCColoring_iff_compl_le]; intro v
    have hcut := (reconstructTreeCut_isCutSLeSubgraph T hT nbrs r hnbrs).1
    rw [isCutSLeSubgraph_iff] at hcut
    have hsub : {u ∈ T.neighborFinset v | treePreorderColoring nbrs (Fintype.card V) r u ≠
          treePreorderColoring nbrs (Fintype.card V) r v} ⊆
        (T.deleteEdges (reconstructTreeCut nbrs (Fintype.card V) r)ᶜ).neighborFinset v := by
      intro u hu; obtain ⟨hu_adj, hu_ne⟩ := Finset.mem_filter.mp hu
      have hadj : T.Adj v u := (SimpleGraph.mem_neighborFinset T v u).mp hu_adj
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
      refine ⟨hadj, ?_⟩
      have hv_sec : v ∈ sectorFinset T hT r t.root := by
        rw [ht_root, sectorFinset_root_eq_univ]; exact Finset.mem_univ v
      have hu_sec : u ∈ sectorFinset T hT r t.root := by
        rw [ht_root, sectorFinset_root_eq_univ]; exact Finset.mem_univ u
      have hedge := hcol.2.2.2.2.2 v hv_sec u hu_sec hadj
      have hne' : col' v ≠ col' u := fun heq ↦
        hu_ne (Fin.ext ((hcol_val u).trans (heq.symm.trans (hcol_val v).symm)))
      by_contra hnot; exact hne' (hedge.mpr hnot)
    have hcard_le_cut : #{u ∈ T.neighborFinset v | treePreorderColoring nbrs (Fintype.card V) r u ≠
          treePreorderColoring nbrs (Fintype.card V) r v} ≤
        (T.deleteEdges (reconstructTreeCut nbrs (Fintype.card V) r)ᶜ).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
    have hcompl_deg : 2 * (T.deleteEdges (reconstructTreeCut nbrs (Fintype.card V) r)ᶜ).degree v ≤
        T.degree v := by
      by_cases hinc : ∃ e ∈ reconstructTreeCut nbrs (Fintype.card V) r, v ∈ e
      · have hbd := hcut.2 ⟨v, hinc⟩; dsimp only at hbd
        rw [ncard_cutEdgeSubgraph_eq_deleteEdges_compl, SimpleGraph.ncard_neighborSet,
          SimpleGraph.ncard_neighborSet] at hbd; exact hbd
      · have hdeg0 :
            (T.deleteEdges (reconstructTreeCut nbrs (Fintype.card V) r)ᶜ).neighborFinset v = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false, SimpleGraph.mem_neighborFinset,
            SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
          rintro ⟨_, hw⟩; exact hinc ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hdeg0, Finset.card_empty]; omega
    have hsum := Finset.card_filter_add_card_filter_not (s := T.neighborFinset v)
      (p := fun u ↦ treePreorderColoring nbrs (Fintype.card V) r u =
        treePreorderColoring nbrs (Fintype.card V) r v)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum; simp only [← ne_eq] at hsum
    have hgoal : #{u ∈ T.neighborFinset v | treePreorderColoring nbrs (Fintype.card V) r u ≠
        treePreorderColoring nbrs (Fintype.card V) r v} ≤
        #{u ∈ T.neighborFinset v | treePreorderColoring nbrs (Fintype.card V) r u =
          treePreorderColoring nbrs (Fintype.card V) r v} := by omega
    convert hgoal

/-- Maximum majority $C$-coloring of a finite tree `T` produced by the linear-time algorithm,
cast to `Fin (majorityCChromaticNum T)`. -/
noncomputable def treeMajorityCColoring [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    V → Fin (majorityCChromaticNum T) :=
  fun v ↦ (treePreorderColoring nbrs (Fintype.card V) r v).cast
    (treeRootVal_eq_majorityCChromaticNum T hT nbrs r hnbrs)

/-- The coloring `treeMajorityCColoring` is a maximum majority $C$-coloring of `T`. -/
theorem treeMajorityCColoring_isMax [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    IsMaxMajorityCColoring T (treeMajorityCColoring T hT nbrs r hnbrs) := by
  have hck := treePreorderColoring_isMajorityCKColoring T hT nbrs r hnbrs
  have hcast_eq : treeRootVal nbrs (Fintype.card V) r = majorityCChromaticNum T :=
    treeRootVal_eq_majorityCChromaticNum T hT nbrs r hnbrs
  rw [isMaxMajorityCColoring_iff, isMajorityCKColoring_iff]; constructor
  · intro c; obtain ⟨v, hv⟩ := hck.1 (c.cast hcast_eq.symm)
    refine ⟨v, Fin.ext ?_⟩; simpa [treeMajorityCColoring] using congrArg Fin.val hv
  · rw [isMajorityCColoring_iff]; intro v; have hmaj := (isMajorityCKColoring_iff.mp hck).2 v
    have hsub_eq : (T.neighborSet v ∩ {u : V | treeMajorityCColoring T hT nbrs r hnbrs u =
          treeMajorityCColoring T hT nbrs r hnbrs v}) =
        (T.neighborSet v ∩ {u : V | treePreorderColoring nbrs (Fintype.card V) r u =
          treePreorderColoring nbrs (Fintype.card V) r v}) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, treeMajorityCColoring, Fin.ext_iff,
        Fin.val_cast]
    rwa [hsub_eq]

/-- Linear-time operation bound: the postorder DP plus preorder reconstruction/coloring
performs at most `12 * Fintype.card V` elementary operations on any finite tree `T`. -/
theorem treeAlgorithmOps_le_linear [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    treeAlgorithmOps nbrs (Fintype.card V) r ≤ 12 * Fintype.card V := by
  classical
  obtain ⟨hm, ht_root⟩ := buildDPTree_root_matches hT nbrs r hnbrs
  set t := buildDPTree nbrs (Fintype.card V) none r
  have hops1 : t.ops ≤ ∑ v : V, (1 + 4 * T.degree v) := by
    have hm' := hm; rw [DPTree.matches_iff, ht_root, sectorFinset_root_eq_univ] at hm'
    exact hm'.2.2.2.2.2.2.2.2.2.1
  have hops2 : t.preorderOps ≤ ∑ v : V, (1 + T.degree v) := by
    have hp := preorderOps_le_of_matches t hm; rwa [ht_root, sectorFinset_root_eq_univ hT r] at hp
  have hsum_deg : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
    have h1 := hT.card_edgeFinset; have h2 := T.sum_degrees_eq_twice_card_edges
    have h3 : ∀ v : V, T.degree v = (T.neighborSet v).ncard := fun v ↦
      (SimpleGraph.ncard_neighborSet T v).symm
    have h2' : ∑ v : V, (T.neighborSet v).ncard = 2 * T.edgeFinset.card := by
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h2
      convert SimpleGraph.ncard_neighborSet T v
    simp only [h3]; omega
  have hsum1 : ∑ v : V, (1 + 4 * T.degree v) = Fintype.card V + 4 * ∑ v : V, T.degree v := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum2 : ∑ v : V, (1 + T.degree v) = Fintype.card V + ∑ v : V, T.degree v := by
    simp [Finset.sum_add_distrib]
  dsimp only [treeAlgorithmOps]; change t.ops + t.preorderOps ≤ 12 * Fintype.card V; omega

/-- Linear-time optimal majority $C$-coloring theorem for finite trees: for any finite tree `T`
with root `r` and adjacency lists `nbrs`, the postorder/preorder algorithm computes
`majorityCChromaticNum T`, a cut-$(s, \leqslant)$ subgraph realizing it, and a maximum majority
$C$-coloring in at most `12 * Fintype.card V` elementary operations. -/
theorem linear_time_tree_algorithm [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hT : T.IsTree) (nbrs : V → List V) (r : V)
    (hnbrs : ∀ v, (nbrs v).Nodup ∧ ∀ u, u ∈ nbrs v ↔ T.Adj v u) :
    treeRootVal nbrs (Fintype.card V) r = majorityCChromaticNum T ∧
    IsCutSLeSubgraph T (treeRootVal nbrs (Fintype.card V) r)
      (reconstructTreeCut nbrs (Fintype.card V) r) ∧
    IsMaxMajorityCColoring T (treeMajorityCColoring T hT nbrs r hnbrs) ∧
    treeAlgorithmOps nbrs (Fintype.card V) r ≤ 12 * Fintype.card V :=
  ⟨treeRootVal_eq_majorityCChromaticNum T hT nbrs r hnbrs,
   (reconstructTreeCut_isCutSLeSubgraph T hT nbrs r hnbrs).1,
   treeMajorityCColoring_isMax T hT nbrs r hnbrs,
   treeAlgorithmOps_le_linear T hT nbrs r hnbrs⟩

end TreeAlgorithm

/-! ### Source Erratum Formalization (Preorder Rule on Lines 1052–1053) -/

section PreorderErratum
variable {V : Type*}

mutual
/-- Literal formalization of the preorder edge-cut rules on lines 1052–1053 of
`arXiv:2604.20752`: (1) if `x = r` or `p(x)x ∈ S`, cut the first `T.degree x / 2` non-leaf child
edges; (2) otherwise, no child edges are selected. -/
def DPTree.literalPaperPreorderEdges : DPTree V → Bool → Bool → List (Sym2 V)
  | .node r deg _ _ _ _ _ cs, isRoot, cutFromParent =>
    let k := if isRoot || cutFromParent then min cs.length (deg / 2) else 0
    let (top, sub1, sub2) := DPTree.literalPaperSplit r k cs; top ++ sub1 ++ sub2

/-- Structural list-splitting helper for `DPTree.literalPaperPreorderEdges`. -/
def DPTree.literalPaperSplit :
    V → ℕ → List (DPTree V) → List (Sym2 V) × List (Sym2 V) × List (Sym2 V)
  | _, _, [] => ([], [], [])
  | r, 0, c :: cs => let (t, s1, s2) := DPTree.literalPaperSplit r 0 cs
    (t, s1, c.literalPaperPreorderEdges false false ++ s2)
  | r, rem + 1, c :: cs => let (t, s1, s2) := DPTree.literalPaperSplit r rem cs
    (s(r, c.root) :: t, c.literalPaperPreorderEdges false true ++ s1, s2)
end

/-- Edge set produced by the literal preorder rule on lines 1052–1053 from `(nbrs, n, r)`. -/
def literalPaperPreorderCut [DecidableEq V] (nbrs : V → List V) (n : ℕ) (r : V) : Set (Sym2 V) :=
  {e : Sym2 V | e ∈ (buildDPTree nbrs n none r).literalPaperPreorderEdges true false}

/-- Every finite path graph `pathGraph (n + 1)` is a tree. -/
theorem isTree_pathGraph (n : ℕ) : (pathGraph (n + 1)).IsTree :=
  ⟨connected_pathGraph_add_one n, isAcyclic_hasse_of_linearOrder (Fin (n + 1))⟩

/-- Computable adjacency list for `pathGraph n` using arithmetic comparison on `Fin n`. -/
def pathNbrs (n : ℕ) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u ↦ (v.val + 1 == u.val) || (u.val + 1 == v.val))

/-- Specification of `pathNbrs n`: duplicate-free enumeration of `(pathGraph n).Adj v`. -/
theorem pathNbrs_spec (n : ℕ) (v : Fin n) :
    (pathNbrs n v).Nodup ∧ ∀ u, u ∈ pathNbrs n v ↔ (pathGraph n).Adj v u :=
  ⟨(List.nodup_finRange n).filter _, fun _ ↦ by
    simp [pathNbrs, List.mem_filter, SimpleGraph.pathGraph_adj]⟩

/-- First counterexample to the literal preorder rule on lines 1052–1053: on the 7-vertex path
`pathGraph 7` rooted at `3` (`isTree_pathGraph 6`), vertex `2` receives cut edges to both `3` and
`1`, giving cut-degree `2 > 1 = deg(2) / 2` and violating `IsCutSLeSubgraph` for every `s`. -/
theorem erratum_line1052_path7_degree_violation :
    ∀ s : ℕ, ¬ IsCutSLeSubgraph (pathGraph 7) s (literalPaperPreorderCut (pathNbrs 7) 7 3) := by
  classical
  intro s hcut; let F := literalPaperPreorderCut (pathNbrs 7) 7 3
  have he23 : s((2 : Fin 7), (3 : Fin 7)) ∈ F := by
    change s(2, 3) ∈ (buildDPTree (pathNbrs 7) 7 none 3).literalPaperPreorderEdges true false
    decide
  have he21 : s((2 : Fin 7), (1 : Fin 7)) ∈ F := by
    change s(2, 1) ∈ (buildDPTree (pathNbrs 7) 7 none 3).literalPaperPreorderEdges true false
    decide
  rw [isCutSLeSubgraph_iff] at hcut
  have hbd := hcut.2 ⟨2, ⟨s(2, 3), he23, Sym2.mem_mk_left 2 3⟩⟩; dsimp only at hbd
  rw [ncard_cutEdgeSubgraph_eq_deleteEdges_compl, SimpleGraph.ncard_neighborSet,
    SimpleGraph.ncard_neighborSet] at hbd
  change 2 * ((pathGraph 7).deleteEdges Fᶜ).degree 2 ≤ (pathGraph 7).degree 2 at hbd
  have hdeg2 : (pathGraph 7).degree 2 = 2 := by
    have hfin : (pathNbrs 7 2).toFinset = (pathGraph 7).neighborFinset 2 := by
      ext u; rw [List.mem_toFinset, SimpleGraph.mem_neighborFinset, (pathNbrs_spec 7 2).2]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hfin,
      List.toFinset_card_of_nodup (pathNbrs_spec 7 2).1]; decide
  have hsub : ({(1 : Fin 7), (3 : Fin 7)} : Finset (Fin 7)) ⊆
      ((pathGraph 7).deleteEdges Fᶜ).neighborFinset 2 := by
    intro u hu; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_compl_iff, not_not]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨(SimpleGraph.pathGraph_adj).mpr (Or.inr rfl), he21⟩
    · rw [Finset.mem_singleton] at hu'; subst hu'
      exact ⟨(SimpleGraph.pathGraph_adj).mpr (Or.inl rfl), he23⟩
  have h2_le : 2 ≤ ((pathGraph 7).deleteEdges Fᶜ).degree 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (by decide : 2 ≤ ({(1 : Fin 7), (3 : Fin 7)} : Finset (Fin 7)).card).trans
      (Finset.card_le_card hsub)
  omega

/-- Second counterexample to the literal preorder rule on lines 1052–1053: on the 6-vertex path
`pathGraph 6` rooted at `0` (`isTree_pathGraph 5`), the literal rule selects `∅`, leaving 1
connected component instead of `majorityCChromaticNum (pathGraph 6) = 3`. -/
theorem erratum_line1052_path6_missed_cut :
    literalPaperPreorderCut (pathNbrs 6) 6 0 = ∅ ∧
    ¬ IsCutSubgraph (pathGraph 6) (majorityCChromaticNum (pathGraph 6))
      (literalPaperPreorderCut (pathNbrs 6) 6 0) ∧
    ¬ IsCutSLeSubgraph (pathGraph 6) (majorityCChromaticNum (pathGraph 6))
      (literalPaperPreorderCut (pathNbrs 6) 6 0) := by
  have hempty : literalPaperPreorderCut (pathNbrs 6) 6 0 = ∅ := by
    ext e
    simp only [literalPaperPreorderCut, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hnil :
        (buildDPTree (pathNbrs 6) 6 none 0).literalPaperPreorderEdges true false = [] := by decide
    rw [hnil]; exact List.not_mem_nil
  have hnot_sub : ¬ IsCutSubgraph (pathGraph 6) (majorityCChromaticNum (pathGraph 6))
      (literalPaperPreorderCut (pathNbrs 6) 6 0) := by
    intro hsub; rw [hempty, isCutSubgraph_iff] at hsub
    have hmc : majorityCChromaticNum (pathGraph 6) = 3 :=
      majorityCChromaticNum_pathGraph (by decide : 3 ≤ 6)
    have hdel : (pathGraph 6).deleteEdges (∅ : Set (Sym2 (Fin 6))) = pathGraph 6 := by
      ext u v; simp
    have hcomp1 :
        Nat.card ((pathGraph 6).deleteEdges (∅ : Set (Sym2 (Fin 6)))).ConnectedComponent = 1 := by
      rw [hdel]; have hconn := (isTree_pathGraph 5).connected
      refine Nat.card_eq_one_iff_exists.mpr ⟨(pathGraph 6).connectedComponentMk 0, fun K ↦ ?_⟩
      obtain ⟨v, rfl⟩ := K.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected v 0)
    have hle := hsub.2.2; rw [hmc] at hle; omega
  refine ⟨hempty, hnot_sub, fun hcut ↦ hnot_sub (isCutSLeSubgraph_iff.mp hcut).1⟩

end PreorderErratum

end Papers.arxiv_2604_20752
