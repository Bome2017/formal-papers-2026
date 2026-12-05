module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03897.Invariant
public import Papers.arxiv_2601_03897.NodeTreeOps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Core GP 2 Rule Transition Lemmas on `GraphState`

This module characterizes applicability, exact pushout effects, and `GraphState` preservation for
the core non-deletion rules (`make_root`, `insert`, `search`, `delete`, `next_op`, `root`,
`unroot_grey`) and provides shared pushout helpers (`PushoutResult.of_reRootOnly`,
`GraphState.of_sameGraph`, `GraphState.of_addGreyLeaf`, `GraphState.grey_child_edge_cases`).

## Main definitions

- `SearchDashedSpec`: exact specification of outgoing dashed search edges for processed
  instructions.

## Main results

- `ruleMakeRoot_step`, `ruleMakeRoot_applicable`: initialization from `IsValidInput`.
- `ruleInsert_spec`, `ruleSearch_spec`, `ruleDelete_spec`, `ruleNextOp_spec`: instruction dispatch
  and list traversal.
- `ruleRoot_spec`, `ruleUnrootGrey_spec`: BST root management and cursor unrooting.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Helper Lemmas on `GraphState` -/

/-- Exact search-result invariant for processed instructions `j < processed`:
an instruction node `instIds[j]` has an outgoing dashed edge to a grey node labelled `[.int k]`
iff `ops[j] = .search k` and the reference execution `execOps .nil ops` reported `some k` at `j`.
Unprocessed instructions (`j ≥ processed`) have no outgoing dashed edges. -/
@[expose] public def SearchDashedSpec (G : HostGraph) (instIds : List ℕ) (ops : List Op)
    (processed : ℕ) (hLen : instIds.length = ops.length) : Prop :=
  ∀ (j : ℕ) (hj : j < ops.length),
    let v := instIds[j]'(hLen.symm ▸ hj)
    if j < processed then
      match (execOps .nil ops).2[j]? with
      | some (some k) =>
        ∃ e ∈ G.edges, G.src e = v ∧ G.edgeMark e = .dashed ∧
          G.tgt e ∈ G.nodes ∧ G.nodeMark (G.tgt e) = .grey ∧ G.nodeLabel (G.tgt e) = [.int k]
      | _ => ∀ e ∈ G.edges, G.src e = v → G.edgeMark e ≠ .dashed
    else
      ∀ e ∈ G.edges, G.src e = v → G.edgeMark e ≠ .dashed

/-- In any `GraphState`, the unique rooted unmarked vertex is `instIds[idx]`. -/
public theorem GraphState.rooted_none_eq {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) {v : ℕ}
    (hr : v ∈ G.roots) (hmk : G.nodeMark v = .none) : v = instIds[idx]'hs.idx_lt := by
  have hp := hs.phase_spec
  cases phase with
  | quiescent =>
    rw [hp.1] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [hs.green_mem.2.1] at hmk; cases hmk
    · rfl
  | cursor u =>
    rw [hp.2.1] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hs.green_mem.2.1] at hmk; cases hmk
    · rfl
    · rw [(hs.bst_nodes v hp.1).2.1] at hmk; cases hmk
  | saved s u r =>
    rw [hp.2.2.2.2.2.2.2] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs.green_mem.2.1] at hmk; cases hmk
    · rfl
    · rw [(hs.bst_nodes v hp.2.1).2.1] at hmk; cases hmk
    · rw [hp.2.2.2.1] at hmk; cases hmk

/-- In a `.cursor u` or `.saved s u r` `GraphState`, the unique rooted grey vertex is `u`. -/
public theorem GraphState.rooted_grey_eq {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hph : phase = .cursor u ∨ ∃ s r, phase = .saved s u r) {v : ℕ}
    (hr : v ∈ G.roots) (hmk : G.nodeMark v = .grey) : v = u := by
  have hcurNone : G.nodeMark (instIds[idx]'hs.idx_lt) = .none :=
    (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
  rcases hph with rfl | ⟨s, r, rfl⟩
  · have hp := hs.phase_spec
    rw [hp.2.1] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hs.green_mem.2.1] at hmk; cases hmk
    · rw [hcurNone] at hmk; cases hmk
    · rfl
  · have hp := hs.phase_spec
    rw [hp.2.2.2.2.2.2.2] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs.green_mem.2.1] at hmk; cases hmk
    · rw [hcurNone] at hmk; cases hmk
    · rfl
    · rw [hp.2.2.2.1] at hmk; cases hmk

/-- In any `GraphState`, a grey node `v ∈ NodeTree.ids nt` has `outDeg` equal to the number of
its children in `NodeTree.subtreeAt v nt`. -/
public theorem GraphState.outDeg_of_subtreeAt {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {k : ℤ} {nt l r : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, k) l r)) :
    G.outDeg u = (if l = .nil then 0 else 1) + (if r = .nil then 0 else 1) := by
  classical
  have huMem : u ∈ NodeTree.ids nt := (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
  have huGrey : G.nodeMark u = .grey := (hs.bst_nodes u huMem).2.1
  have huNotInst : u ∉ instIds := fun h ↦ by
    have := (hs.inst.mem_nodes u h).2; rw [huGrey] at this; cases this
  have houtUnmarked : ∀ e ∈ G.outEdges u, G.edgeMark e = .none := by
    intro e he
    simp only [HostGraph.mem_outEdges] at he
    rcases hs.edge_marks e he.1 with h1 | h2 | h3
    · exact h1
    · exact absurd (he.2 ▸ (hs.dashed_spec e he.1 h2).2.1) huNotInst
    · have hp := hs.phase_spec
      cases phase with
      | quiescent => exact absurd h3 (hp.2.2 e he.1)
      | cursor _ => exact absurd h3 (hp.2.2.2 e he.1)
      | saved s _ rn =>
        obtain ⟨er, _, hsrc, _, _, _, huniq⟩ := hp.2.2.2.2.2.2.1
        have heq := huniq e he.1 h3
        subst heq
        have hrMark := hp.2.2.2.1
        rw [← hsrc, he.2, huGrey] at hrMark; cases hrMark
  have hbij : (G.outEdges u).image G.tgt =
      (NodeTree.topId l).toFinset ∪ (NodeTree.topId r).toFinset := by
    ext w
    simp only [Finset.mem_image, HostGraph.mem_outEdges, Finset.mem_union,
      Option.mem_toFinset]
    constructor
    · rintro ⟨e, ⟨he, hsrc⟩, rfl⟩
      have hmk := houtUnmarked e (by simp [HostGraph.mem_outEdges, he, hsrc])
      have hpair := (hs.unmarked_mem e he hmk).2
      have hnotList : (G.src e, G.tgt e) ∉ listEdgePairs instIds := fun hli ↦
        huNotInst (hsrc ▸ (mem_of_mem_listEdgePairs hli).1)
      have hbst : (u, G.tgt e) ∈ bstEdgePairs g nt :=
        hsrc ▸ (Finset.mem_union.mp hpair).resolve_left hnotList
      exact (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub _).mp hbst
    · intro hchild
      have hbst : (u, w) ∈ bstEdgePairs g nt :=
        (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub w).mpr hchild
      obtain ⟨e, he, hsrc, htgt, _, _⟩ :=
        hs.unmarked_complete (u, w) (Finset.mem_union_right _ hbst)
      exact ⟨e, ⟨he, hsrc⟩, htgt⟩
  have hinj : Set.InjOn G.tgt (G.outEdges u : Set ℕ) := by
    intro e₁ h₁ e₂ h₂ htgt
    simp only [Finset.mem_coe, HostGraph.mem_outEdges] at h₁ h₂
    exact hs.unmarked_unique e₁ h₁.1 e₂ h₂.1
      (houtUnmarked e₁ (by simp [HostGraph.mem_outEdges, h₁.1, h₁.2]))
      (houtUnmarked e₂ (by simp [HostGraph.mem_outEdges, h₂.1, h₂.2]))
      (h₁.2.trans h₂.2.symm) htgt
  have hdisjLR : Disjoint (NodeTree.topId l).toFinset (NodeTree.topId r).toFinset := by
    have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
    rw [Finset.disjoint_left]
    intro w hwl hwr
    simp only [Option.mem_toFinset] at hwl hwr
    exact Finset.disjoint_left.mp hndSub.2.2.2.2
      (NodeTree.mem_ids_of_topId hwl) (NodeTree.mem_ids_of_topId hwr)
  have hcardL : (NodeTree.topId l).toFinset.card = if l = .nil then 0 else 1 := by
    cases l <;> simp
  have hcardR : (NodeTree.topId r).toFinset.card = if r = .nil then 0 else 1 := by
    cases r <;> simp
  calc G.outDeg u = ((G.outEdges u).image G.tgt).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((NodeTree.topId l).toFinset ∪ (NodeTree.topId r).toFinset).card := by rw [hbij]
    _ = (NodeTree.topId l).toFinset.card + (NodeTree.topId r).toFinset.card :=
        Finset.card_union_of_disjoint hdisjLR
    _ = (if l = .nil then 0 else 1) + (if r = .nil then 0 else 1) := by rw [hcardL, hcardR]

/-- Helper for rules that preserve all vertices, edges, labels, and marks, changing only `roots`
(and possibly `idx` or `phase`). -/
public theorem GraphState.of_sameGraph {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx idx' g : ℕ} {nt : NodeTree} {phase phase' : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hidx' : idx' < instIds.length)
    (hnodes : H.nodes = G.nodes) (hedges : H.edges = G.edges)
    (hsrc : ∀ e ∈ G.edges, H.src e = G.src e) (htgt : ∀ e ∈ G.edges, H.tgt e = G.tgt e)
    (hnlbl : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v)
    (hnmk : ∀ v ∈ G.nodes, H.nodeMark v = G.nodeMark v)
    (helbl : ∀ e ∈ G.edges, H.edgeLabel e = G.edgeLabel e)
    (hemk : ∀ e ∈ G.edges, H.edgeMark e = G.edgeMark e)
    (hphase' : match phase' with
      | .quiescent =>
        H.roots = {g, instIds[idx']'hidx'} ∧
        (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧
        (∀ e ∈ H.edges, H.edgeMark e ≠ .red)
      | .cursor u =>
        u ∈ NodeTree.ids nt ∧
        H.roots = {g, instIds[idx']'hidx', u} ∧
        (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧
        (∀ e ∈ H.edges, H.edgeMark e ≠ .red)
      | .saved s u r =>
        s ∈ NodeTree.ids nt ∧ u ∈ NodeTree.ids nt ∧
        r ∈ H.nodes ∧ H.nodeMark r = .red ∧ H.nodeLabel r = [] ∧
        (∀ v ∈ H.nodes, H.nodeMark v = .red → v = r) ∧
        (∃ er ∈ H.edges, H.src er = r ∧ H.tgt er = s ∧ H.edgeMark er = .red ∧
          H.edgeLabel er = [] ∧ ∀ e ∈ H.edges, H.edgeMark e = .red → e = er) ∧
        H.roots = {g, instIds[idx']'hidx', u, r}) :
    GraphState H instIds ops idx' g nt phase' := by
  refine
    { inst :=
        { nodup := hs.inst.nodup
          len_eq := hs.inst.len_eq
          nonempty := hs.inst.nonempty
          mem_nodes := fun v hv ↦ by
            have hm := hs.inst.mem_nodes v hv
            exact ⟨hnodes ▸ hm.1, (hnmk v hm.1).trans hm.2⟩
          only_none := fun v hv hmk ↦ by
            have hvG : v ∈ G.nodes := hnodes ▸ hv
            exact hs.inst.only_none v hvG ((hnmk v hvG).symm.trans hmk)
          labels := fun i hi ↦ by
            have hm := hs.inst.mem_nodes _ (List.getElem_mem (hs.inst.len_eq.symm ▸ hi))
            exact (hnlbl _ hm.1).trans (hs.inst.labels i hi) }
      idx_lt := hidx'
      green_mem := ⟨hnodes ▸ hs.green_mem.1, (hnmk g hs.green_mem.1).trans hs.green_mem.2.1,
        (hnlbl g hs.green_mem.1).trans hs.green_mem.2.2⟩
      green_unique := fun v hv hmk ↦ by
        have hvG : v ∈ G.nodes := hnodes ▸ hv
        exact hs.green_unique v hvG ((hnmk v hvG).symm.trans hmk)
      nt_distinct := hs.nt_distinct
      green_notMem_nt := hs.green_notMem_nt
      bst_nodes := fun v hv ↦ by
        have hb := hs.bst_nodes v hv
        exact ⟨hnodes ▸ hb.1, (hnmk v hb.1).trans hb.2.1, (hnlbl v hb.1).trans hb.2.2⟩
      no_blue_nodes := fun v hv ↦ by
        have hvG : v ∈ G.nodes := hnodes ▸ hv
        rw [hnmk v hvG]; exact hs.no_blue_nodes v hvG
      edge_marks := fun e he ↦ by
        have heG : e ∈ G.edges := hedges ▸ he
        rw [hemk e heG]; exact hs.edge_marks e heG
      unmarked_mem := fun e he hmk ↦ by
        have heG : e ∈ G.edges := hedges ▸ he
        have hmkG : G.edgeMark e = .none := (hemk e heG).symm.trans hmk
        rw [helbl e heG, hsrc e heG, htgt e heG]
        exact hs.unmarked_mem e heG hmkG
      unmarked_unique := fun e₁ h₁ e₂ h₂ hm₁ hm₂ hsr htg ↦ by
        have h₁G : e₁ ∈ G.edges := hedges ▸ h₁
        have h₂G : e₂ ∈ G.edges := hedges ▸ h₂
        exact hs.unmarked_unique e₁ h₁G e₂ h₂G
          ((hemk e₁ h₁G).symm.trans hm₁) ((hemk e₂ h₂G).symm.trans hm₂)
          ((hsrc e₁ h₁G).symm.trans (hsr.trans (hsrc e₂ h₂G)))
          ((htgt e₁ h₁G).symm.trans (htg.trans (htgt e₂ h₂G)))
      unmarked_complete := fun p hp ↦ by
        obtain ⟨e, he, hsr, htg, hmk, hlb⟩ := hs.unmarked_complete p hp
        exact ⟨e, hedges ▸ he, (hsrc e he).trans hsr, (htgt e he).trans htg,
          (hemk e he).trans hmk, (helbl e he).trans hlb⟩
      dashed_spec := fun e he hmk ↦ by
        have heG : e ∈ G.edges := hedges ▸ he
        have hds := hs.dashed_spec e heG ((hemk e heG).symm.trans hmk)
        refine ⟨(helbl e heG).trans hds.1, (hsrc e heG).symm ▸ hds.2.1,
          hnodes ▸ ((htgt e heG).symm ▸ hds.2.2.1), ?_⟩
        rw [htgt e heG, hnmk _ hds.2.2.1]; exact hds.2.2.2
      phase_spec := hphase' }

/-- `SearchDashedSpec` is preserved whenever dashed edges and grey node marks/labels are
preserved. -/
public theorem SearchDashedSpec.preserve {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {processed : ℕ} {hLen : instIds.length = ops.length}
    (hsd : SearchDashedSpec G instIds ops processed hLen)
    (hkeep : ∀ e ∈ G.edges, G.edgeMark e = .dashed →
      e ∈ H.edges ∧ H.src e = G.src e ∧ H.tgt e = G.tgt e ∧ H.edgeMark e = .dashed ∧
      H.tgt e ∈ H.nodes ∧ H.nodeMark (H.tgt e) = G.nodeMark (G.tgt e) ∧
      H.nodeLabel (H.tgt e) = G.nodeLabel (G.tgt e))
    (hnoNew : ∀ e ∈ H.edges, H.edgeMark e = .dashed →
      e ∈ G.edges ∧ G.src e = H.src e ∧ G.edgeMark e = .dashed) :
    SearchDashedSpec H instIds ops processed hLen := by
  intro j hj
  have hj' := hsd j hj
  dsimp only at hj' ⊢
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hj'
    cases hm : (execOps .nil ops).2[j]? with
    | none =>
      rw [hm] at hj'
      intro e he hsrc hmk
      obtain ⟨heG, hsrcG, hmkG⟩ := hnoNew e he hmk
      exact hj' e heG (hsrcG.trans hsrc) hmkG
    | some opt =>
      cases opt with
      | none =>
        rw [hm] at hj'
        intro e he hsrc hmk
        obtain ⟨heG, hsrcG, hmkG⟩ := hnoNew e he hmk
        exact hj' e heG (hsrcG.trans hsrc) hmkG
      | some k =>
        rw [hm] at hj'
        obtain ⟨e, he, hsrc, hmk, htMem, htMk, htLbl⟩ := hj'
        obtain ⟨heH, hsrcH, htgtH, hmkH, htMemH, htMkH, htLblH⟩ := hkeep e he hmk
        exact ⟨e, heH, hsrcH.trans hsrc, hmkH, htgtH ▸ htMemH,
          htgtH ▸ (htMkH.trans htMk), htgtH ▸ (htLblH.trans htLbl)⟩
  · simp only [hlt, ↓reduceIte] at hj'
    intro e he hsrc hmk
    obtain ⟨heG, hsrcG, hmkG⟩ := hnoNew e he hmk
    exact hj' e heG (hsrcG.trans hsrc) hmkG

/-- Any rule that neither creates nor deletes nodes or edges and preserves all interface node/edge
labels, marks, and endpoints yields a pushout graph with identical vertex set, edge set, and
vertex/edge attributes (changing only `roots`), and preserves `SearchDashedSpec`. -/
public theorem PushoutResult.of_reRootOnly {r : Rule} {G H : HostGraph} {m : Match}
    {alloc : FreshAlloc r G} (hvm : ValidMatch r G m) (hpo : PushoutResult r G H m alloc)
    (hN : ∀ uL ∈ r.lhsNodes, ∃ uR ∈ r.rhsNodes,
      uL.id = uR.id ∧ uR.label = uL.label ∧ uR.mark = uL.mark)
    (hNR : ∀ uR ∈ r.rhsNodes, uR.id ∈ r.lhsNodeIds)
    (hE : ∀ eL ∈ r.lhsEdges, ∃ eR ∈ r.rhsEdges,
      eL.id = eR.id ∧ eR.src = eL.src ∧ eR.tgt = eL.tgt ∧
      eR.label = eL.label ∧ eR.mark = eL.mark)
    (hER : ∀ eR ∈ r.rhsEdges, eR.id ∈ r.lhsEdgeIds)
    (hLhsSrc : ∀ eL ∈ r.lhsEdges, eL.src ∈ r.lhsNodeIds)
    (hLhsTgt : ∀ eL ∈ r.lhsEdges, eL.tgt ∈ r.lhsNodeIds) :
    H.nodes = G.nodes ∧ H.edges = G.edges ∧
    (∀ e ∈ G.edges, H.src e = G.src e) ∧ (∀ e ∈ G.edges, H.tgt e = G.tgt e) ∧
    (∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v) ∧
    (∀ v ∈ G.nodes, H.nodeMark v = G.nodeMark v) ∧
    (∀ e ∈ G.edges, H.edgeLabel e = G.edgeLabel e) ∧
    (∀ e ∈ G.edges, H.edgeMark e = G.edgeMark e) := by
  have hnodes : H.nodes = G.nodes := by
    ext v
    rw [hpo.nodes_eq]
    constructor
    · rintro (⟨hv, _⟩ | ⟨uR, huR, hnotL, _⟩)
      · exact hv
      · exact absurd (hNR uR huR) hnotL
    · intro hv
      refine Or.inl ⟨hv, fun uL huL hnotR ↦ ?_⟩
      obtain ⟨uR, huR, hid, _, _⟩ := hN uL huL
      exact absurd (hid ▸ List.mem_map.mpr ⟨uR, huR, rfl⟩) hnotR
  have hedges : H.edges = G.edges := by
    ext e
    rw [hpo.edges_eq]
    constructor
    · rintro (⟨he, _⟩ | ⟨eR, heR, hnotL, _⟩)
      · exact he
      · exact absurd (hER eR heR) hnotL
    · intro he
      refine Or.inl ⟨he, fun eL heL hnotR ↦ ?_⟩
      obtain ⟨eR, heR, hid, _, _, _, _⟩ := hE eL heL
      exact absurd (hid ▸ List.mem_map.mpr ⟨eR, heR, rfl⟩) hnotR
  have hNodeAttr : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v := by
    intro v hv
    by_cases hhit : ∃ uL ∈ r.lhsNodes, m.nodeMap uL.id = v
    · rcases hhit with ⟨uL, huL, rfl⟩
      obtain ⟨uR, huR, hid, hlbl, hmk⟩ := hN uL huL
      have hi := hpo.interface_node uL huL uR huR hid
      refine ⟨hi.1.trans (hlbl ▸ (hvm.nodeLabel uL huL).symm), hi.2.1.trans ?_⟩
      rw [hmk]
      have hmatch := hvm.nodeMark uL huL
      cases hpat : uL.mark with
      | any => rfl
      | exact mk =>
        rw [hpat] at hmatch
        simpa using hmatch.symm
    · push Not at hhit
      have hp := hpo.preserved_node v hv hhit
      exact ⟨hp.1, hp.2.1⟩
  have hEdgeAttr : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
      H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e := by
    intro e he
    by_cases hhit : ∃ eL ∈ r.lhsEdges, m.edgeMap eL.id = e
    · rcases hhit with ⟨eL, heL, rfl⟩
      obtain ⟨eR, heR, hid, hsrc, htgt, hlbl, hmk⟩ := hE eL heL
      have hi := hpo.interface_edge eL heL eR heR hid
      have hsr : rhsNodeImg r m alloc eR.src = m.nodeMap eL.src := by
        rw [hsrc]; simp [hLhsSrc eL heL]
      have htg : rhsNodeImg r m alloc eR.tgt = m.nodeMap eL.tgt := by
        rw [htgt]; simp [hLhsTgt eL heL]
      exact ⟨hi.1.trans (hsr.trans (hvm.edgeSrc eL heL).symm),
        hi.2.1.trans (htg.trans (hvm.edgeTgt eL heL).symm),
        hi.2.2.1.trans (hlbl ▸ (hvm.edgeLabel eL heL).symm),
        hi.2.2.2.trans (hmk ▸ (hvm.edgeMark eL heL).symm)⟩
    · push Not at hhit
      exact hpo.preserved_edge e he hhit
  exact ⟨hnodes, hedges, fun e he ↦ (hEdgeAttr e he).1, fun e he ↦ (hEdgeAttr e he).2.1,
    fun v hv ↦ (hNodeAttr v hv).1, fun v hv ↦ (hNodeAttr v hv).2,
    fun e he ↦ (hEdgeAttr e he).2.2.1, fun e he ↦ (hEdgeAttr e he).2.2.2⟩

/-- `SearchDashedSpec` is automatically preserved by any `of_reRootOnly` pushout. -/
public theorem SearchDashedSpec.of_sameGraph {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {processed : ℕ} {hLen : instIds.length = ops.length}
    (hsd : SearchDashedSpec G instIds ops processed hLen)
    (hnodes : H.nodes = G.nodes) (hedges : H.edges = G.edges)
    (hsrc : ∀ e ∈ G.edges, H.src e = G.src e) (htgt : ∀ e ∈ G.edges, H.tgt e = G.tgt e)
    (hnlbl : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v)
    (hnmk : ∀ v ∈ G.nodes, H.nodeMark v = G.nodeMark v)
    (hemk : ∀ e ∈ G.edges, H.edgeMark e = G.edgeMark e) :
    SearchDashedSpec H instIds ops processed hLen := by
  apply hsd.preserve
  · intro e he hmk
    have htG : G.tgt e ∈ G.nodes := G.tgt_mem e he
    refine ⟨hedges ▸ he, hsrc e he, htgt e he, (hemk e he).trans hmk, ?_, ?_, ?_⟩
    · rw [htgt e he, hnodes]; exact htG
    · rw [htgt e he]; exact hnmk _ htG
    · rw [htgt e he]; exact hnlbl _ htG
  · intro e he hmk
    have heG : e ∈ G.edges := hedges ▸ he
    exact ⟨heG, (hsrc e heG).symm, (hemk e heG).symm.trans hmk⟩

/-! ### Rule 1: `make_root` (Initialization from `IsValidInput`) -/

/-- `ruleMakeRoot` is always applicable to any valid input graph. -/
public theorem ruleMakeRoot_applicable {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    (_h : IsValidInput G instIds ops) : RuleApplicable ruleMakeRoot G := by
  have hvm : ValidMatch ruleMakeRoot G ⟨Env.default, fun _ ↦ 0, fun _ ↦ 0⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      intro x hx <;> simp at hx
  exact RuleApplicable.of_validMatch
    (wellFormed_repairedRules ruleMakeRoot (by simp)) hvm

/-- Applying `ruleMakeRoot` to a valid input graph produces a quiescent `GraphState` at index `0`
with an empty BST `.nil` and an empty search-dashed history (`processed = 0`). -/
public theorem ruleMakeRoot_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    (hin : IsValidInput G instIds ops) (hstep : RuleStep ruleMakeRoot G H) :
    ∃ g, GraphState H instIds ops 0 g .nil .quiescent ∧
      SearchDashedSpec H instIds ops 0 hin.inst.len_eq := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  let g := alloc.newNode 1
  have hgFresh : g ∉ G.nodes :=
    alloc.newNode_fresh (rNode 1 [] (.exact .green) true) (by simp)
      (by simp [Rule.mem_lhsNodeIds])
  have hgSpec := hpo.created_node (rNode 1 [] (.exact .green) true) (by simp)
    (by simp [Rule.mem_lhsNodeIds])
  have hnodes : ∀ v, v ∈ H.nodes ↔ v ∈ G.nodes ∨ v = g := by
    intro v
    rw [hpo.nodes_eq]
    simp [Rule.mem_lhsNodeIds, eq_comm]; rfl
  have hedges : ∀ e, e ∈ H.edges ↔ e ∈ G.edges := by
    intro e; rw [hpo.edges_eq]; simp
  have hpresN : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v ∧
      (v ∈ H.roots ↔ v ∈ G.roots) := fun v hv ↦
    hpo.preserved_node v hv (fun u hu ↦ by simp at hu)
  have hpresE : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
      H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e := fun e he ↦
    hpo.preserved_edge e he (fun re hre ↦ by simp at hre)
  have hlenPos : 0 < instIds.length := List.length_pos_of_ne_nil hin.inst.nonempty
  refine ⟨g, ?_, ?_⟩
  · refine
      { inst :=
          { nodup := hin.inst.nodup
            len_eq := hin.inst.len_eq
            nonempty := hin.inst.nonempty
            mem_nodes := fun v hv ↦ by
              have hm := hin.inst.mem_nodes v hv
              exact ⟨(hnodes v).mpr (Or.inl hm.1), (hpresN v hm.1).2.1.trans hm.2⟩
            only_none := fun v hv hmk ↦ by
              rcases (hnodes v).mp hv with hvG | rfl
              · exact hin.inst.only_none v hvG ((hpresN v hvG).2.1.symm.trans hmk)
              · rw [hgSpec.2.1] at hmk; cases hmk
            labels := fun i hi ↦ by
              have hm := hin.inst.mem_nodes _ (List.getElem_mem (hin.inst.len_eq.symm ▸ hi))
              exact (hpresN _ hm.1).1.trans (hin.inst.labels i hi) }
        idx_lt := hlenPos
        green_mem := ⟨(hnodes g).mpr (Or.inr rfl), hgSpec.2.1, hgSpec.1⟩
        green_unique := fun v hv hmk ↦ by
          rcases (hnodes v).mp hv with hvG | rfl
          · have := (hpresN v hvG).2.1.symm.trans hmk
            rw [hin.all_none v hvG] at this; cases this
          · rfl
        nt_distinct := trivial
        green_notMem_nt := by simp
        bst_nodes := fun v hv ↦ by simp at hv
        no_blue_nodes := fun v hv hmk ↦ by
          rcases (hnodes v).mp hv with hvG | rfl
          · have := (hpresN v hvG).2.1.symm.trans hmk
            rw [hin.all_none v hvG] at this; cases this
          · rw [hgSpec.2.1] at hmk; cases hmk
        edge_marks := fun e he ↦ by
          have heG := (hedges e).mp he
          exact Or.inl ((hpresE e heG).2.2.2.trans (hin.edges_unmarked e heG).1)
        unmarked_mem := fun e he _ ↦ by
          have heG := (hedges e).mp he
          have hp := hpresE e heG
          have hu := hin.edges_unmarked e heG
          exact ⟨hp.2.2.1.trans hu.2.1, Finset.mem_union_left _ (hp.1 ▸ hp.2.1 ▸ hu.2.2)⟩
        unmarked_unique := fun e₁ h₁ e₂ h₂ _ _ hsr htg ↦ by
          have h₁G := (hedges e₁).mp h₁
          have h₂G := (hedges e₂).mp h₂
          exact hin.edges_unique e₁ h₁G e₂ h₂G
            ((hpresE e₁ h₁G).1.symm.trans (hsr.trans (hpresE e₂ h₂G).1))
            ((hpresE e₁ h₁G).2.1.symm.trans (htg.trans (hpresE e₂ h₂G).2.1))
        unmarked_complete := fun p hp ↦ by
          simp only [bstEdgePairs_nil, Finset.union_empty] at hp
          obtain ⟨e, he, hsr, htg⟩ := hin.edges_complete p hp
          have hpr := hpresE e he
          have hu := hin.edges_unmarked e he
          exact ⟨e, (hedges e).mpr he, hpr.1.trans hsr, hpr.2.1.trans htg,
            hpr.2.2.2.trans hu.1, hpr.2.2.1.trans hu.2.1⟩
        dashed_spec := fun e he hmk ↦ by
          have heG := (hedges e).mp he
          have := (hpresE e heG).2.2.2.trans (hin.edges_unmarked e heG).1
          rw [this] at hmk; cases hmk
        phase_spec := by
          refine ⟨?_, ?_, ?_⟩
          · ext v
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hvr
              rcases (hnodes v).mp (H.roots_sub hvr) with hvG | rfl
              · right
                have hvrG := (hpresN v hvG).2.2.mp hvr
                rw [hin.roots_eq, Finset.mem_singleton] at hvrG
                exact hvrG
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact hgSpec.2.2.mpr rfl
              · have hm := hin.inst.mem_nodes _ (List.getElem_mem hlenPos)
                exact (hpresN _ hm.1).2.2.mpr
                  (by rw [hin.roots_eq]; exact Finset.mem_singleton_self _)
          · intro v hv hmk
            rcases (hnodes v).mp hv with hvG | rfl
            · have := (hpresN v hvG).2.1.symm.trans hmk
              rw [hin.all_none v hvG] at this; cases this
            · rw [hgSpec.2.1] at hmk; cases hmk
          · intro e he hmk
            have heG := (hedges e).mp he
            have := (hpresE e heG).2.2.2.trans (hin.edges_unmarked e heG).1
            rw [this] at hmk; cases hmk }
  · intro j hj
    dsimp only
    simp only [Nat.not_lt_zero j, ↓reduceIte]
    intro e he _ hmk
    have heG := (hedges e).mp he
    have := (hpresE e heG).2.2.2.trans (hin.edges_unmarked e heG).1
    rw [this] at hmk; cases hmk

/-! ### Rules 2–4: `insert`, `search`, `delete` (Instruction Dispatch) -/

private theorem dispatch_rule_spec (r : Rule) (c : Char)
    (hr : r = { name := r.name
                lhsNodes := [rNode 1 [.litChar c, .intVar "n"] (.exact .none) true]
                lhsEdges := []
                rhsNodes := [rNode 1 [.litChar c, .intVar "n"] (.exact .none) true]
                rhsEdges := [] })
    (hwf : WellFormedRule r)
    {G : HostGraph} {instIds : List ℕ} {ops : List Op} {idx g : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent) :
    (RuleApplicable r G ↔ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag = c) ∧
    (∀ H, RuleStep r G H →
      GraphState H instIds ops idx g nt .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) := by
  have hcur : G.nodeLabel (instIds[idx]'hs.idx_lt) =
      (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).toLabel :=
    hs.inst.labels idx (hs.inst.len_eq ▸ hs.idx_lt)
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩
      have hu : rNode 1 [.litChar c, .intVar "n"] (.exact .none) true ∈ r.lhsNodes := by
        rw [hr]; simp
      have hrt := hvm.nodeRoot _ hu rfl
      have hmk := hvm.nodeMark _ hu
      have h1 : m.nodeMap 1 = instIds[idx]'hs.idx_lt := hs.rooted_none_eq hrt hmk
      have hlb := hvm.nodeLabel _ hu
      rw [h1, hcur, Op.toLabel_eq] at hlb
      simp only [evalLabelExpr_cons, evalLabelExpr_nil, evalLabelItem_litChar,
        evalLabelItem_intVar, List.cons_append, List.nil_append, List.cons.injEq,
        Atom.char.injEq] at hlb
      exact hlb.1
    · intro htag
      let k := (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key
      let m : Match := ⟨{ Env.default with intVal := fun _ ↦ k },
        fun _ ↦ instIds[idx]'hs.idx_lt, fun _ ↦ 0⟩
      have hvm : ValidMatch r G m := by
        rw [hr]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
        · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hcurMem.1
        · intro u hu v hv _; simp only [List.mem_singleton] at hu hv; subst hu; subst hv; rfl
        · intro u hu; simp only [List.mem_singleton] at hu; subst hu
          dsimp only [m]
          rw [hcur, Op.toLabel_eq, htag]
          rfl
        · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hcurMem.2
        · intro u hu _; simp only [List.mem_singleton] at hu; subst hu
          rw [hs.phase_spec.1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro u hu hnotR; simp only [List.mem_singleton] at hu; subst hu
          simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch hwf hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          rw [hr] at huL ⊢; simp only [List.mem_singleton] at huL; subst huL
          exact ⟨_, by simp, rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          rw [hr] at huR ⊢; simp only [List.mem_singleton] at huR; subst huR
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by rw [hr] at heL; simp at heL)
        (fun eR heR ↦ by rw [hr] at heR; simp at heR)
        (fun eL heL ↦ by rw [hr] at heL; simp at heL)
        (fun eL heL ↦ by rw [hr] at heL; simp at heL)
    have huL : rNode 1 [.litChar c, .intVar "n"] (.exact .none) true ∈ r.lhsNodes := by
      rw [hr]; simp
    have huR : rNode 1 [.litChar c, .intVar "n"] (.exact .none) true ∈ r.rhsNodes := by
      rw [hr]; simp
    have hroots : H.roots = G.roots := by
      ext v
      by_cases hv : v = m.nodeMap 1
      · subst hv
        have hi := (hpo.interface_node _ huL _ huR rfl).2.2
        have hrt := hvm.nodeRoot _ huL rfl
        simpa [hrt] using hi
      · by_cases hvG : v ∈ G.nodes
        · exact (hpo.preserved_node v hvG (fun u hu ↦ by
            rw [hr] at hu; simp only [List.mem_singleton] at hu; subst hu; exact Ne.symm hv)).2.2
        · constructor
          · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
          · intro h; exact absurd (G.roots_sub h) hvG
    refine ⟨hs.of_sameGraph hs.idx_lt hnodes hedges hsrc htgt hnlbl hnmk helbl hemk ?_,
      fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
    refine ⟨hroots.trans hs.phase_spec.1, ?_, ?_⟩
    · intro v hv; have hvG : v ∈ G.nodes := hnodes ▸ hv
      rw [hnmk v hvG]; exact hs.phase_spec.2.1 v hvG
    · intro e he; have heG : e ∈ G.edges := hedges ▸ he
      rw [hemk e heG]; exact hs.phase_spec.2.2 e heG

/-- Exact applicability and state preservation of `ruleInsert` in a quiescent state. -/
public theorem ruleInsert_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op} {idx g : ℕ}
    {nt : NodeTree} (hs : GraphState G instIds ops idx g nt .quiescent) :
    (RuleApplicable ruleInsert G ↔ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag = 'i') ∧
    (∀ H, RuleStep ruleInsert G H →
      GraphState H instIds ops idx g nt .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) :=
  dispatch_rule_spec ruleInsert 'i' rfl
    (wellFormed_repairedRules ruleInsert (by simp)) hs

/-- Exact applicability and state preservation of `ruleSearch` in a quiescent state. -/
public theorem ruleSearch_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op} {idx g : ℕ}
    {nt : NodeTree} (hs : GraphState G instIds ops idx g nt .quiescent) :
    (RuleApplicable ruleSearch G ↔ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag = 's') ∧
    (∀ H, RuleStep ruleSearch G H →
      GraphState H instIds ops idx g nt .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) :=
  dispatch_rule_spec ruleSearch 's' rfl
    (wellFormed_repairedRules ruleSearch (by simp)) hs

/-- Exact applicability and state preservation of `ruleDelete` in a quiescent state. -/
public theorem ruleDelete_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op} {idx g : ℕ}
    {nt : NodeTree} (hs : GraphState G instIds ops idx g nt .quiescent) :
    (RuleApplicable ruleDelete G ↔ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag = 'd') ∧
    (∀ H, RuleStep ruleDelete G H →
      GraphState H instIds ops idx g nt .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) :=
  dispatch_rule_spec ruleDelete 'd' rfl
    (wellFormed_repairedRules ruleDelete (by simp)) hs

/-! ### Child-Edge and Shared Pushout Helpers -/

/-- Every subtree of a strictly ordered `NodeTree` is strictly ordered. -/
public theorem NodeTree.ordered_of_subtreeAt {nt s : NodeTree} {u : ℕ}
    (ho : SearchTree.Ordered (NodeTree.keys nt)) (hsub : NodeTree.subtreeAt u nt = some s) :
    SearchTree.Ordered (NodeTree.keys s) := by
  induction nt generalizing s with
  | nil => simp at hsub
  | node q a b iha ihb =>
    have ⟨hoa, hob, _, _⟩ := ho
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub
    · simp only [Option.some.injEq] at hsub; subst hsub; exact ho
    · cases ha : NodeTree.subtreeAt u a with
      | some sa =>
        rw [ha] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        exact iha hoa ha
      | none =>
        rw [ha] at hsub; simp only [Option.or] at hsub
        exact ihb hob hsub

/-- Transitivity of `NodeTree.subtreeAt` on an ID-distinct tree. -/
public theorem NodeTree.subtreeAt_trans {nt s t : NodeTree} {u v : ℕ}
    (hnd : NodeTree.IdsDistinct nt) (h1 : NodeTree.subtreeAt u nt = some s)
    (h2 : NodeTree.subtreeAt v s = some t) : NodeTree.subtreeAt v nt = some t := by
  induction nt generalizing s with
  | nil => simp at h1
  | node q a b iha ihb =>
    obtain ⟨hnda, hndb, hqa, hqb, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at h1
    split_ifs at h1 with hqu
    · simp only [Option.some.injEq] at h1; subst h1; exact h2
    · cases ha : NodeTree.subtreeAt u a with
      | some sa =>
        rw [ha] at h1; simp only [Option.or, Option.some.injEq] at h1; subst h1
        have hvt := iha hnda ha h2
        have hvInA : v ∈ NodeTree.ids a := by
          by_contra hnot
          rw [NodeTree.subtreeAt_eq_none_of_notMem hnot] at hvt; cases hvt
        have hqv : q.1 ≠ v := fun h ↦ hqa (h ▸ hvInA)
        simp only [NodeTree.subtreeAt_node, hqv, ↓reduceIte, hvt, Option.or]
      | none =>
        rw [ha] at h1; simp only [Option.or] at h1
        have hvt := ihb hndb h1 h2
        have hvInB : v ∈ NodeTree.ids b := by
          by_contra hnot
          rw [NodeTree.subtreeAt_eq_none_of_notMem hnot] at hvt; cases hvt
        have hqv : q.1 ≠ v := fun h ↦ hqb (h ▸ hvInB)
        have hvNotA : v ∉ NodeTree.ids a := Finset.disjoint_right.mp hdisj hvInB
        simp only [NodeTree.subtreeAt_node, hqv, ↓reduceIte,
          NodeTree.subtreeAt_eq_none_of_notMem hvNotA, Option.or, hvt]

/-- Any unmarked host edge exiting a BST node `(u, a)` goes to its left child (with key `< a`)
or its right child (with key `> a`). -/
public theorem GraphState.grey_child_edge_cases {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u e : ℕ} {a : ℤ} {nt l r : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r))
    (he : e ∈ G.edges) (hsrc : G.src e = u) (hmk : G.edgeMark e = .none) :
    (NodeTree.topId l = some (G.tgt e) ∧
      ∃ b, NodeTree.keyAt (G.tgt e) nt = some b ∧ b < a) ∨
    (NodeTree.topId r = some (G.tgt e) ∧
      ∃ b, NodeTree.keyAt (G.tgt e) nt = some b ∧ a < b) := by
  have huMem : u ∈ NodeTree.ids nt :=
    (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
  have huGrey : G.nodeMark u = .grey := (hs.bst_nodes u huMem).2.1
  have huNotInst : u ∉ instIds := fun h ↦ by
    have := (hs.inst.mem_nodes u h).2; rw [huGrey] at this; cases this
  have hpair := (hs.unmarked_mem e he hmk).2
  have hnotList : (G.src e, G.tgt e) ∉ listEdgePairs instIds := fun hli ↦
    huNotInst (hsrc ▸ (mem_of_mem_listEdgePairs hli).1)
  have hbst : (u, G.tgt e) ∈ bstEdgePairs g nt :=
    hsrc ▸ (Finset.mem_union.mp hpair).resolve_left hnotList
  have hch :=
    (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub (G.tgt e)).mp hbst
  have hordSub := NodeTree.ordered_of_subtreeAt ho hsub
  simp only [NodeTree.keys_node, SearchTree.Ordered] at hordSub
  rcases hch with htopL | htopR
  · left
    cases l with
    | nil => simp at htopL
    | node pl ll lr =>
      simp only [NodeTree.topId_node, Option.some.injEq] at htopL
      have hmemL : pl.1 ∈ NodeTree.ids nt :=
        (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
      have hsubChild : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) := by
        have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
        have huNePl : u ≠ pl.1 := fun h ↦ hndSub.2.2.1 (h ▸ by simp)
        have hsub1 : NodeTree.subtreeAt pl.1 (.node (u, a) (.node pl ll lr) r) =
            some (.node pl ll lr) := by
          simp [NodeTree.subtreeAt_node, huNePl]
        exact NodeTree.subtreeAt_trans hs.nt_distinct hsub hsub1
      have hlt : pl.2 < a := hordSub.2.2.1 pl.2 (by simp [SearchTree.elements])
      exact ⟨by simp [htopL], pl.2,
        htopL ▸ NodeTree.keyAt_of_subtreeAt_node hsubChild, hlt⟩
  · right
    cases r with
    | nil => simp at htopR
    | node pr rl rr =>
      simp only [NodeTree.topId_node, Option.some.injEq] at htopR
      have hsubChild : NodeTree.subtreeAt pr.1 nt = some (.node pr rl rr) := by
        have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
        have huNePr : u ≠ pr.1 := fun h ↦ hndSub.2.2.2.1 (h ▸ by simp)
        have hprNotL : pr.1 ∉ NodeTree.ids l :=
          Finset.disjoint_right.mp hndSub.2.2.2.2 (by simp)
        have hsub1 : NodeTree.subtreeAt pr.1 (.node (u, a) l (.node pr rl rr)) =
            some (.node pr rl rr) := by
          simp [NodeTree.subtreeAt_node, huNePr, NodeTree.subtreeAt_eq_none_of_notMem hprNotL,
            Option.or]
        exact NodeTree.subtreeAt_trans hs.nt_distinct hsub hsub1
      have hgt : a < pr.2 := hordSub.2.2.2 pr.2 (by simp [SearchTree.elements])
      exact ⟨by simp [htopR], pr.2,
        htopR ▸ NodeTree.keyAt_of_subtreeAt_node hsubChild, hgt⟩

/-- Existence of the unmarked host edge to a nonempty left child `(vl, b)` with `b < a`. -/
public theorem GraphState.exists_left_child_edge {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt l r : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r)) (hl : l ≠ .nil) :
    ∃ vl b e, NodeTree.topId l = some vl ∧ vl ∈ NodeTree.ids nt ∧ vl ≠ u ∧
      NodeTree.keyAt vl nt = some b ∧ b < a ∧
      e ∈ G.edges ∧ G.src e = u ∧ G.tgt e = vl ∧ G.edgeMark e = .none ∧ G.edgeLabel e = [] := by
  cases l with
  | nil => exact absurd rfl hl
  | node pl ll lr =>
    have hbst : (u, pl.1) ∈ bstEdgePairs g nt :=
      (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub pl.1).mpr
        (Or.inl rfl)
    obtain ⟨e, he, hsrc, htgt, hmk, hlb⟩ :=
      hs.unmarked_complete (u, pl.1) (Finset.mem_union_right _ hbst)
    have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
    have hne : pl.1 ≠ u := fun h ↦ hndSub.2.2.1 (h.symm ▸ by simp)
    have hmem : pl.1 ∈ NodeTree.ids nt :=
      (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
    rcases hs.grey_child_edge_cases ho hsub he hsrc hmk with ⟨_, b, hkb, hlt⟩ | ⟨htopR, _⟩
    · dsimp only at htgt
      exact ⟨pl.1, b, e, rfl, hmem, hne, htgt ▸ hkb, hlt, he, hsrc, htgt, hmk, hlb⟩
    · rw [htgt] at htopR
      exact absurd (NodeTree.mem_ids_of_topId htopR)
        (Finset.disjoint_left.mp hndSub.2.2.2.2 (by simp))

/-- Existence of the unmarked host edge to a nonempty right child `(vr, b)` with `a < b`. -/
public theorem GraphState.exists_right_child_edge {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt l r : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r)) (hr : r ≠ .nil) :
    ∃ vr b e, NodeTree.topId r = some vr ∧ vr ∈ NodeTree.ids nt ∧ vr ≠ u ∧
      NodeTree.keyAt vr nt = some b ∧ a < b ∧
      e ∈ G.edges ∧ G.src e = u ∧ G.tgt e = vr ∧ G.edgeMark e = .none ∧ G.edgeLabel e = [] := by
  cases r with
  | nil => exact absurd rfl hr
  | node pr rl rr =>
    have hbst : (u, pr.1) ∈ bstEdgePairs g nt :=
      (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub pr.1).mpr
        (Or.inr rfl)
    obtain ⟨e, he, hsrc, htgt, hmk, hlb⟩ :=
      hs.unmarked_complete (u, pr.1) (Finset.mem_union_right _ hbst)
    have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
    have hne : pr.1 ≠ u := fun h ↦ hndSub.2.2.2.1 (h.symm ▸ by simp)
    have hmem : pr.1 ∈ NodeTree.ids nt :=
      (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
    rcases hs.grey_child_edge_cases ho hsub he hsrc hmk with ⟨htopL, _⟩ | ⟨_, b, hkb, hgt⟩
    · rw [htgt] at htopL
      exact absurd (NodeTree.mem_ids_of_topId htopL)
        (Finset.disjoint_right.mp hndSub.2.2.2.2 (by simp))
    · dsimp only at htgt
      exact ⟨pr.1, b, e, rfl, hmem, hne, htgt ▸ hkb, hgt, he, hsrc, htgt, hmk, hlb⟩

/-- Shared `GraphState` builder for adding one fresh unrooted grey leaf `(w, x)` attached by one
fresh unmarked unlabelled edge `(p, w)` to `G`, yielding `nt'`. -/
public theorem GraphState.of_addGreyLeaf {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g p w eNew : ℕ} {x : ℤ} {nt nt' : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hwFresh : w ∉ G.nodes) (heFresh : eNew ∉ G.edges)
    (hnodes : H.nodes = insert w G.nodes) (hedges : H.edges = insert eNew G.edges)
    (hpresN : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v)
    (hpresE : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
      H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e)
    (hwSpec : H.nodeLabel w = [.int x] ∧ H.nodeMark w = .grey)
    (heSpec : H.src eNew = p ∧ H.tgt eNew = w ∧ H.edgeLabel eNew = [] ∧ H.edgeMark eNew = .none)
    (hnd' : NodeTree.IdsDistinct nt') (hids' : NodeTree.ids nt' = insert w (NodeTree.ids nt))
    (hbst' : bstEdgePairs g nt' = insert (p, w) (bstEdgePairs g nt))
    (hkey' : ∀ v ∈ NodeTree.ids nt',
      NodeTree.keyAt v nt' = if v = w then some x else NodeTree.keyAt v nt)
    (hroots' : H.roots = {g, instIds[idx]'hs.idx_lt})
    (hnoRedN : ∀ v ∈ G.nodes, G.nodeMark v ≠ .red)
    (hnoRedE : ∀ e ∈ G.edges, G.edgeMark e ≠ .red) :
    GraphState H instIds ops idx g nt' .quiescent ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  have hwNotNt : w ∉ NodeTree.ids nt := fun h ↦ hwFresh (hs.bst_nodes w h).1
  have hwNotInst : w ∉ instIds := fun h ↦ hwFresh (hs.inst.mem_nodes w h).1
  have hgw : g ≠ w := fun h ↦ hwFresh (h ▸ hs.green_mem.1)
  have hpwNotOld : (p, w) ∉ listEdgePairs instIds ∪ bstEdgePairs g nt := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hli | hbst
    · exact hwNotInst (mem_of_mem_listEdgePairs hli).2
    · exact hwNotNt (mem_bstEdgePairs_endpoints hbst).2
  constructor
  · refine
      { inst :=
          { nodup := hs.inst.nodup
            len_eq := hs.inst.len_eq
            nonempty := hs.inst.nonempty
            mem_nodes := fun v hv ↦ by
              have hm := hs.inst.mem_nodes v hv
              exact ⟨hnodes ▸ Finset.mem_insert_of_mem hm.1, (hpresN v hm.1).2.trans hm.2⟩
            only_none := fun v hv hmk ↦ by
              rw [hnodes, Finset.mem_insert] at hv
              rcases hv with rfl | hvG
              · rw [hwSpec.2] at hmk; cases hmk
              · exact hs.inst.only_none v hvG ((hpresN v hvG).2.symm.trans hmk)
            labels := fun i hi ↦ by
              have hm := hs.inst.mem_nodes _ (List.getElem_mem (hs.inst.len_eq.symm ▸ hi))
              exact (hpresN _ hm.1).1.trans (hs.inst.labels i hi) }
        idx_lt := hs.idx_lt
        green_mem := ⟨hnodes ▸ Finset.mem_insert_of_mem hs.green_mem.1,
          (hpresN g hs.green_mem.1).2.trans hs.green_mem.2.1,
          (hpresN g hs.green_mem.1).1.trans hs.green_mem.2.2⟩
        green_unique := fun v hv hmk ↦ by
          rw [hnodes, Finset.mem_insert] at hv
          rcases hv with rfl | hvG
          · rw [hwSpec.2] at hmk; cases hmk
          · exact hs.green_unique v hvG ((hpresN v hvG).2.symm.trans hmk)
        nt_distinct := hnd'
        green_notMem_nt := by
          rw [hids', Finset.mem_insert]; push Not; exact ⟨hgw, hs.green_notMem_nt⟩
        bst_nodes := fun v hv ↦ by
          have hk := hkey' v hv
          rw [hids', Finset.mem_insert] at hv
          rcases hv with rfl | hvOld
          · simp only [↓reduceIte] at hk
            exact ⟨hnodes ▸ Finset.mem_insert_self _ _, hwSpec.2, by rw [hk]; exact hwSpec.1⟩
          · have hvw : v ≠ w := fun h ↦ hwNotNt (h ▸ hvOld)
            simp only [hvw, ↓reduceIte] at hk
            have hb := hs.bst_nodes v hvOld
            exact ⟨hnodes ▸ Finset.mem_insert_of_mem hb.1, (hpresN v hb.1).2.trans hb.2.1,
              (hpresN v hb.1).1.trans (by rw [hk]; exact hb.2.2)⟩
        no_blue_nodes := fun v hv hmk ↦ by
          rw [hnodes, Finset.mem_insert] at hv
          rcases hv with rfl | hvG
          · rw [hwSpec.2] at hmk; cases hmk
          · exact hs.no_blue_nodes v hvG ((hpresN v hvG).2.symm.trans hmk)
        edge_marks := fun e he ↦ by
          rw [hedges, Finset.mem_insert] at he
          rcases he with rfl | heG
          · exact Or.inl heSpec.2.2.2
          · rw [(hpresE e heG).2.2.2]; exact hs.edge_marks e heG
        unmarked_mem := fun e he hmk ↦ by
          rw [hedges, Finset.mem_insert] at he
          rcases he with rfl | heG
          · refine ⟨heSpec.2.2.1, Finset.mem_union_right _ ?_⟩
            rw [hbst', heSpec.1, heSpec.2.1]; exact Finset.mem_insert_self _ _
          · have hp := hpresE e heG
            have hu := hs.unmarked_mem e heG (hp.2.2.2.symm.trans hmk)
            refine ⟨hp.2.2.1.trans hu.1, ?_⟩
            rw [hp.1, hp.2.1, hbst']
            rcases Finset.mem_union.mp hu.2 with hli | hbst
            · exact Finset.mem_union_left _ hli
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hbst)
        unmarked_unique := fun e₁ h₁ e₂ h₂ hm₁ hm₂ hsr htg ↦ by
          rw [hedges, Finset.mem_insert] at h₁ h₂
          rcases h₁ with rfl | h₁G <;> rcases h₂ with rfl | h₂G
          · rfl
          · exfalso
            have hp2 := hpresE e₂ h₂G
            have hu2 := (hs.unmarked_mem e₂ h₂G (hp2.2.2.2.symm.trans hm₂)).2
            rw [← hp2.1, ← hp2.2.1, ← hsr, ← htg, heSpec.1, heSpec.2.1] at hu2
            exact hpwNotOld hu2
          · exfalso
            have hp1 := hpresE e₁ h₁G
            have hu1 := (hs.unmarked_mem e₁ h₁G (hp1.2.2.2.symm.trans hm₁)).2
            rw [← hp1.1, ← hp1.2.1, hsr, htg, heSpec.1, heSpec.2.1] at hu1
            exact hpwNotOld hu1
          · have hp1 := hpresE e₁ h₁G
            have hp2 := hpresE e₂ h₂G
            exact hs.unmarked_unique e₁ h₁G e₂ h₂G
              (hp1.2.2.2.symm.trans hm₁) (hp2.2.2.2.symm.trans hm₂)
              (hp1.1.symm.trans (hsr.trans hp2.1)) (hp1.2.1.symm.trans (htg.trans hp2.2.1))
        unmarked_complete := fun q hq ↦ by
          rw [hbst'] at hq
          rcases Finset.mem_union.mp hq with hli | hbst
          · obtain ⟨e, he, hsr, htg, hmk, hlb⟩ :=
              hs.unmarked_complete q (Finset.mem_union_left _ hli)
            have hp := hpresE e he
            exact ⟨e, hedges ▸ Finset.mem_insert_of_mem he, hp.1.trans hsr, hp.2.1.trans htg,
              hp.2.2.2.trans hmk, hp.2.2.1.trans hlb⟩
          · rcases Finset.mem_insert.mp hbst with rfl | hbstOld
            · exact ⟨eNew, hedges ▸ Finset.mem_insert_self _ _,
                heSpec.1, heSpec.2.1, heSpec.2.2.2, heSpec.2.2.1⟩
            · obtain ⟨e, he, hsr, htg, hmk, hlb⟩ :=
                hs.unmarked_complete q (Finset.mem_union_right _ hbstOld)
              have hp := hpresE e he
              exact ⟨e, hedges ▸ Finset.mem_insert_of_mem he, hp.1.trans hsr, hp.2.1.trans htg,
                hp.2.2.2.trans hmk, hp.2.2.1.trans hlb⟩
        dashed_spec := fun e he hmk ↦ by
          rw [hedges, Finset.mem_insert] at he
          rcases he with rfl | heG
          · rw [heSpec.2.2.2] at hmk; cases hmk
          · have hp := hpresE e heG
            have hd := hs.dashed_spec e heG (hp.2.2.2.symm.trans hmk)
            refine ⟨hp.2.2.1.trans hd.1, hp.1.symm ▸ hd.2.1,
              hnodes ▸ Finset.mem_insert_of_mem (hp.2.1.symm ▸ hd.2.2.1), ?_⟩
            rw [hp.2.1, (hpresN _ hd.2.2.1).2]; exact hd.2.2.2
        phase_spec := by
          refine ⟨hroots', ?_, ?_⟩
          · intro v hv hmk
            rw [hnodes, Finset.mem_insert] at hv
            rcases hv with rfl | hvG
            · rw [hwSpec.2] at hmk; cases hmk
            · exact hnoRedN v hvG ((hpresN v hvG).2.symm.trans hmk)
          · intro e he hmk
            rw [hedges, Finset.mem_insert] at he
            rcases he with rfl | heG
            · rw [heSpec.2.2.2] at hmk; cases hmk
            · exact hnoRedE e heG ((hpresE e heG).2.2.2.symm.trans hmk) }
  · intro processed hLen hsd
    apply hsd.preserve
    · intro e he hmk
      have hp := hpresE e he
      have htG : G.tgt e ∈ G.nodes := G.tgt_mem e he
      refine ⟨hedges ▸ Finset.mem_insert_of_mem he, hp.1, hp.2.1, hp.2.2.2.trans hmk,
        hnodes ▸ Finset.mem_insert_of_mem (hp.2.1.symm ▸ htG), ?_, ?_⟩
      · rw [hp.2.1]; exact (hpresN _ htG).2
      · rw [hp.2.1]; exact (hpresN _ htG).1
    · intro e he hmk
      rw [hedges, Finset.mem_insert] at he
      rcases he with rfl | heG
      · rw [heSpec.2.2.2] at hmk; cases hmk
      · have hp := hpresE e heG
        exact ⟨heG, hp.1.symm, hp.2.2.2.symm.trans hmk⟩

/-! ### Rules 5–8: `next_op`, `root`, `add_root`, `unroot_grey` -/

/-- Exact applicability and state transition of `ruleNextOp` in a quiescent state. -/
public theorem ruleNextOp_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op} {idx g : ℕ}
    {nt : NodeTree} (hs : GraphState G instIds ops idx g nt .quiescent) :
    (RuleApplicable ruleNextOp G ↔ idx + 1 < instIds.length) ∧
    (∀ H, RuleStep ruleNextOp G H →
      idx + 1 < instIds.length ∧
        GraphState H instIds ops (idx + 1) g nt .quiescent ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  have hStepNode : ∀ m, ValidMatch ruleNextOp G m →
      m.nodeMap 1 = instIds[idx]'hs.idx_lt ∧
      ∃ hnext : idx + 1 < instIds.length, m.nodeMap 2 = instIds[idx + 1]'hnext := by
    intro m hvm
    have h1 : m.nodeMap 1 = instIds[idx]'hs.idx_lt :=
      hs.rooted_none_eq
        (hvm.nodeRoot (rNode 1 [.listVar "x"] (.exact .none) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.listVar "x"] (.exact .none) true) (by simp))
    have heMem := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have heMk := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have heSrc := hvm.edgeSrc (rEdge 1 1 2) (by simp)
    have heTgt := hvm.edgeTgt (rEdge 1 1 2) (by simp)
    have hpair := (hs.unmarked_mem _ heMem heMk).2
    have hnotBst : (G.src (m.edgeMap 1), G.tgt (m.edgeMap 1)) ∉ bstEdgePairs g nt := by
      intro hbst
      have hs1 := (mem_bstEdgePairs_endpoints hbst).1
      rw [heSrc, h1] at hs1
      rcases hs1 with hEq | hInNt
      · have := hs.green_mem.2.1; rw [← hEq, hcurMem.2] at this; cases this
      · have := (hs.bst_nodes _ hInNt).2.1; rw [hcurMem.2] at this; cases this
    have hli : (instIds[idx]'hs.idx_lt, m.nodeMap 2) ∈ listEdgePairs instIds := by
      rw [← h1, ← heSrc, ← heTgt]
      exact (Finset.mem_union.mp hpair).resolve_right hnotBst
    obtain ⟨j, hj, hj1, hj2⟩ := mem_listEdgePairs_iff.mp hli
    have hji : j = idx := (List.Nodup.getElem_inj_iff hs.inst.nodup).mp hj1
    subst hji
    exact ⟨h1, hj, hj2.symm⟩
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩
      exact (hStepNode m hvm).2.1
    · intro hnext
      have hpair : (instIds[idx]'hs.idx_lt, instIds[idx + 1]'hnext) ∈ listEdgePairs instIds :=
        mem_listEdgePairs_iff.mpr ⟨idx, hnext, rfl, rfl⟩
      obtain ⟨e, he, hsrc, htgt, hmk, hlb⟩ :=
        hs.unmarked_complete _ (Finset.mem_union_left _ hpair)
      have hnxtMem := hs.inst.mem_nodes _ (List.getElem_mem hnext)
      have hne : instIds[idx]'hs.idx_lt ≠ instIds[idx + 1]'hnext := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hs.inst.nodup).mp h; omega
      let env : Env :=
        { Env.default with
          listVal := fun s ↦ if s = "x" then G.nodeLabel (instIds[idx]'hs.idx_lt)
            else G.nodeLabel (instIds[idx + 1]'hnext) }
      let m : Match := ⟨env,
        fun id ↦ if id = 1 then instIds[idx]'hs.idx_lt else instIds[idx + 1]'hnext,
        fun _ ↦ e⟩
      have hvm : ValidMatch ruleNextOp G m := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
        · intro u hu; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl <;> [exact hcurMem.1; exact hnxtMem.1]
        · intro u hu v hv heq
          simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · rfl
          · exact absurd heq hne
          · exact absurd heq.symm hne
          · rfl
        · intro u hu; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl <;> simp [m, env]
        · intro u hu; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl <;> [exact hcurMem.2; exact hnxtMem.2]
        · intro u hu hrt; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl
          · rw [hs.phase_spec.1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp at hrt
        · intro re hre; simp only [ruleNextOp_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact he
        · intro e1 h1 e2 h2 _; simp only [ruleNextOp_lhsEdges, List.mem_singleton] at h1 h2
          subst h1; subst h2; rfl
        · intro re hre; simp only [ruleNextOp_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hsrc
        · intro re hre; simp only [ruleNextOp_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact htgt
        · intro re hre; simp only [ruleNextOp_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hlb
        · intro re hre; simp only [ruleNextOp_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hmk
        · intro u hu hnotR; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleNextOp (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, hnext, h2⟩ := hStepNode m hvm
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
          rcases huL with rfl | rfl
          · exact ⟨rNode 1 [.listVar "x"] (.exact .none) false, by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 2 [.listVar "y"] (.exact .none) true, by simp, rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleNextOp_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleNextOp_lhsEdges, List.mem_singleton] at heL; subst heL
          exact ⟨_, by simp, rfl, rfl, rfl, rfl, rfl⟩)
        (fun eR heR ↦ by
          simp only [ruleNextOp_rhsEdges, List.mem_singleton] at heR; subst heR
          simp [Rule.mem_lhsEdgeIds])
        (fun eL heL ↦ by
          simp only [ruleNextOp_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleNextOp_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
    have hgNe1 : g ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
      have := hs.green_mem.2.1; rw [h, hcurMem.2] at this; cases this
    have hgNe2 : g ≠ instIds[idx + 1]'hnext := fun h ↦ by
      have := hs.green_mem.2.1
      rw [h, (hs.inst.mem_nodes _ (List.getElem_mem hnext)).2] at this; cases this
    have hroots : H.roots = {g, instIds[idx + 1]'hnext} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [.listVar "x"] (.exact .none) true)
          (by simp) (rNode 1 [.listVar "x"] (.exact .none) false)
          (by simp) rfl).2.2
        simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        have hne12 : instIds[idx]'hs.idx_lt ≠ instIds[idx + 1]'hnext := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hs.inst.nodup).mp h; omega
        simp [h1, hi, Ne.symm hgNe1, hne12]
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.listVar "y"] (.exact .none) false)
            (by simp) (rNode 2 [.listVar "y"] (.exact .none) true)
            (by simp) rfl).2.2
          simp only [h2, ↓reduceIte, iff_true] at hi
          simp [h2, hi]
        · by_cases hvG : v ∈ G.nodes
          · have hp := (hpo.preserved_node v hvG (fun u hu ↦ by
              simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
            rw [hp, hs.phase_spec.1, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact absurd h1.symm hv1
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact absurd h2.symm hv2
          · constructor
            · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
            · rintro (rfl | rfl)
              · exact absurd hs.green_mem.1 hvG
              · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hnext)).1 hvG
    refine ⟨hnext, hs.of_sameGraph hnext hnodes hedges hsrc htgt hnlbl hnmk helbl hemk ?_,
      fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
    refine ⟨hroots, ?_, ?_⟩
    · intro v hv; have hvG : v ∈ G.nodes := hnodes ▸ hv
      rw [hnmk v hvG]; exact hs.phase_spec.2.1 v hvG
    · intro e he; have heG : e ∈ G.edges := hedges ▸ he
      rw [hemk e heG]; exact hs.phase_spec.2.2 e heG

/-- Exact applicability and state transition of `ruleRoot` in a quiescent state. -/
public theorem ruleRoot_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op} {idx g : ℕ}
    {nt : NodeTree} (hs : GraphState G instIds ops idx g nt .quiescent) :
    (RuleApplicable ruleRoot G ↔ nt ≠ .nil) ∧
    (∀ H, RuleStep ruleRoot G H →
      ∃ top, NodeTree.topId nt = some top ∧
        GraphState H instIds ops idx g nt (.cursor top) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hMatchTop : ∀ m, ValidMatch ruleRoot G m →
      m.nodeMap 1 = g ∧ NodeTree.topId nt = some (m.nodeMap 2) := by
    intro m hvm
    have h1 : m.nodeMap 1 = g := hs.green_unique _
      (hvm.nodeMem (rNode 1 [] (.exact .green) true) (by simp))
      (hvm.nodeMark (rNode 1 [] (.exact .green) true) (by simp))
    have heMem := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have heMk := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have heSrc := hvm.edgeSrc (rEdge 1 1 2) (by simp)
    have heTgt := hvm.edgeTgt (rEdge 1 1 2) (by simp)
    have hpair := (hs.unmarked_mem _ heMem heMk).2
    have hnotList : (G.src (m.edgeMap 1), G.tgt (m.edgeMap 1)) ∉ listEdgePairs instIds := by
      intro hli
      have := (hs.inst.mem_nodes _ (mem_of_mem_listEdgePairs hli).1).2
      rw [heSrc, h1, hs.green_mem.2.1] at this; cases this
    have hbst : (g, m.nodeMap 2) ∈ bstEdgePairs g nt := by
      have h0 : (G.src (m.edgeMap 1), G.tgt (m.edgeMap 1)) ∈ bstEdgePairs g nt :=
        (Finset.mem_union.mp hpair).resolve_left hnotList
      rwa [heSrc, heTgt, h1] at h0
    cases nt with
    | nil => simp at hbst
    | node p tl tr =>
      simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hbst
      rcases hbst with ⟨_, h2⟩ | hi
      · exact ⟨h1, by simp [h2]⟩
      · exfalso
        exact hs.green_notMem_nt (NodeTree.mem_ids_of_mem_internalEdges hi).1
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩
      have htop := (hMatchTop m hvm).2
      intro hnil; subst hnil; simp at htop
    · intro hne
      cases nt with
      | nil => exact absurd rfl hne
      | node p tl tr =>
        have hbst : (g, p.1) ∈ bstEdgePairs g (.node p tl tr) := by simp [bstEdgePairs_node]
        obtain ⟨e, he, hsrc, htgt, hmk, hlb⟩ :=
          hs.unmarked_complete _ (Finset.mem_union_right _ hbst)
        have hpMem := hs.bst_nodes p.1 (by simp)
        have hgp : g ≠ p.1 := fun h ↦ hs.green_notMem_nt (h ▸ by simp)
        have hkeyP : NodeTree.keyAt p.1 (.node p tl tr) = some p.2 := by
          simp [NodeTree.keyAt_node]
        let m : Match := ⟨{ Env.default with intVal := fun _ ↦ p.2 },
          fun id ↦ if id = 1 then g else p.1, fun _ ↦ e⟩
        have hvm : ValidMatch ruleRoot G m := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
          · intro u hu; simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hu
            rcases hu with rfl | rfl <;> [exact hs.green_mem.1; exact hpMem.1]
          · intro u hu v hv heq
            simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · rfl
            · exact absurd heq hgp
            · exact absurd heq.symm hgp
            · rfl
          · intro u hu; simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hu
            rcases hu with rfl | rfl
            · exact hs.green_mem.2.2
            · simpa [m, hkeyP] using hpMem.2.2
          · intro u hu; simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hu
            rcases hu with rfl | rfl <;> [exact hs.green_mem.2.1; exact hpMem.2.1]
          · intro u hu hrt; simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hu
            rcases hu with rfl | rfl
            · rw [hs.phase_spec.1]; exact Finset.mem_insert_self _ _
            · simp at hrt
          · intro re hre; simp only [ruleRoot_lhsEdges,
            List.mem_singleton] at hre; subst hre; exact he
          · intro e1 h1 e2 h2 _; simp only [ruleRoot_lhsEdges, List.mem_singleton] at h1 h2
            subst h1; subst h2; rfl
          · intro re hre; simp only [ruleRoot_lhsEdges,
            List.mem_singleton] at hre; subst hre; exact hsrc
          · intro re hre; simp only [ruleRoot_lhsEdges,
            List.mem_singleton] at hre; subst hre; exact htgt
          · intro re hre; simp only [ruleRoot_lhsEdges,
            List.mem_singleton] at hre; subst hre; exact hlb
          · intro re hre; simp only [ruleRoot_lhsEdges,
            List.mem_singleton] at hre; subst hre; exact hmk
          · intro u hu hnotR; simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hu
            rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
        exact RuleApplicable.of_validMatch
          (wellFormed_repairedRules ruleRoot (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, htop⟩ := hMatchTop m hvm
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
          rcases huL with rfl | rfl
          · exact ⟨rNode 1 [] (.exact .green) true, by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 2 [.intVar "a"] (.exact .grey) true, by simp, rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleRoot_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleRoot_lhsEdges, List.mem_singleton] at heL; subst heL
          exact ⟨_, by simp, rfl, rfl, rfl, rfl, rfl⟩)
        (fun eR heR ↦ by
          simp only [ruleRoot_rhsEdges, List.mem_singleton] at heR; subst heR
          simp [Rule.mem_lhsEdgeIds])
        (fun eL heL ↦ by
          simp only [ruleRoot_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleRoot_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
    have htopMem : m.nodeMap 2 ∈ NodeTree.ids nt := NodeTree.mem_ids_of_topId htop
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt, m.nodeMap 2} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [] (.exact .green) true) (by simp)
          (rNode 1 [] (.exact .green) true) (by simp) rfl).2.2
        simp only [h1, ↓reduceIte, iff_true] at hi
        simp [h1, hi]
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.intVar "a"] (.exact .grey) false)
            (by simp) (rNode 2 [.intVar "a"] (.exact .grey) true)
            (by simp) rfl).2.2
          simp only [↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hvG : v ∈ G.nodes
          · have hp := (hpo.preserved_node v hvG (fun u hu ↦ by
              simp only [ruleRoot_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
            rw [hp, hs.phase_spec.1, Finset.mem_insert, Finset.mem_singleton]
            tauto
          · constructor
            · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
            · rintro (rfl | rfl | rfl)
              · exact absurd hs.green_mem.1 hvG
              · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
              · exact absurd (hs.bst_nodes _ htopMem).1 hvG
    refine ⟨m.nodeMap 2, htop, hs.of_sameGraph hs.idx_lt hnodes hedges hsrc htgt hnlbl hnmk
      helbl hemk ?_, fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
    refine ⟨htopMem, hroots, ?_, ?_⟩
    · intro v hv; have hvG : v ∈ G.nodes := hnodes ▸ hv
      rw [hnmk v hvG]; exact hs.phase_spec.2.1 v hvG
    · intro e he; have heG : e ∈ G.edges := hedges ▸ he
      rw [hemk e heG]; exact hs.phase_spec.2.2 e heG

/-- Exact applicability and state transition of `ruleUnrootGrey` from `.cursor u`. -/
public theorem ruleUnrootGrey_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {nt : NodeTree} (hs : GraphState G instIds ops idx g nt (.cursor u)) :
    RuleApplicable ruleUnrootGrey G ∧
    (∀ H, RuleStep ruleUnrootGrey G H →
      GraphState H instIds ops idx g nt .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem := hs.bst_nodes u hs.phase_spec.1
  constructor
  · let m : Match := ⟨{ Env.default with listVal := fun _ ↦ G.nodeLabel u }, fun _ ↦ u, fun _ ↦ 0⟩
    have hvm : ValidMatch ruleUnrootGrey G m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro v hv; simp only [ruleUnrootGrey_lhsNodes,
        List.mem_singleton] at hv; subst hv; exact huMem.1
      · intro a ha b hb _; simp only [ruleUnrootGrey_lhsNodes, List.mem_singleton] at ha hb
        subst ha; subst hb; rfl
      · intro v hv; simp only [ruleUnrootGrey_lhsNodes, List.mem_singleton] at hv; subst hv
        simp [m]
      · intro v hv; simp only [ruleUnrootGrey_lhsNodes,
        List.mem_singleton] at hv; subst hv; exact huMem.2.1
      · intro v hv _; simp only [ruleUnrootGrey_lhsNodes, List.mem_singleton] at hv; subst hv
        rw [hs.phase_spec.2.1]; simp [m]
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro v hv hnotR; simp only [ruleUnrootGrey_lhsNodes, List.mem_singleton] at hv; subst hv
        simp [Rule.mem_rhsNodeIds] at hnotR
    exact RuleApplicable.of_validMatch
      (wellFormed_repairedRules ruleUnrootGrey (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 1 [.listVar "x"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.listVar "x"] (.exact .grey) true) (by simp))
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleUnrootGrey_lhsNodes, List.mem_singleton] at huL; subst huL
          exact ⟨rNode 1 [.listVar "x"] (.exact .grey) false, by simp,
            rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleUnrootGrey_rhsNodes, List.mem_singleton] at huR; subst huR
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by simp at heL)
        (fun eR heR ↦ by simp at heR)
        (fun eL heL ↦ by simp at heL)
        (fun eL heL ↦ by simp at heL)
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.1)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
      rw [h, huMem.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv : v = u
      · subst hv
        have hi := (hpo.interface_node (rNode 1 [.listVar "x"] (.exact .grey) true)
          (by simp) (rNode 1 [.listVar "x"] (.exact .grey) false)
          (by simp) rfl).2.2
        change (m.nodeMap 1 ∈ H.roots ↔ if false then True else if true then False else _) at hi
        rw [h1] at hi
        simp [hi, Ne.symm hgu, Ne.symm hiu]
      · by_cases hvG : v ∈ G.nodes
        · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
            simp only [ruleUnrootGrey_lhsNodes, List.mem_singleton] at hw; subst hw
            rw [h1]; exact Ne.symm hv)).2.2
          rw [hp, hs.phase_spec.2.1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          tauto
        · constructor
          · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
          · rintro (rfl | rfl)
            · exact absurd hs.green_mem.1 hvG
            · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
    refine ⟨hs.of_sameGraph hs.idx_lt hnodes hedges hsrc htgt hnlbl hnmk helbl hemk ?_,
      fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
    refine ⟨hroots, ?_, ?_⟩
    · intro v hv; have hvG : v ∈ G.nodes := hnodes ▸ hv
      rw [hnmk v hvG]; exact hs.phase_spec.2.2.1 v hvG
    · intro e he; have heG : e ∈ G.edges := hedges ▸ he
      rw [hemk e heG]; exact hs.phase_spec.2.2.2 e heG

end Papers.arxiv_2601_03897

end
