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

public import Papers.arxiv_2601_03897.DeleteSteps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Case 3 Swap Rule Step Lemmas (`swap1`–`swap6`)

This module proves universal `GraphState` preservation for all six Case 3 LKCLS swap rules
(`ruleSwap1`–`ruleSwap6`, `main.tex:410-596`), unified via `NodeTree.swapNodes`
(`Equiv.swap s mv`) and `PushoutResult.of_bstRewire`.

## Main results

- `ruleSwap1_step`–`ruleSwap6_step`: every application of `swap1`–`swap6` on a `.saved s mv r`
  state transitions to `NodeTree.swapNodes s ks mv km nt` in phase `.cursor s` while preserving
  `SearchDashedSpec`.
- `ruleSwap1234_step`: universal safety of `{swap1, swap2, swap3, swap4}`.
- `ruleSwap56_step`: universal safety of `{swap5, swap6}`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Unified Algebraic Edge-Swap and Root/Red-Cleanup Helpers -/

private theorem finset_swap_rewire {E D : Finset (ℕ × ℕ)} {s m : ℕ}
    (hDsub : D ⊆ E)
    (hInc : ∀ p ∈ E, (p.1 = s ∨ p.2 = s ∨ p.1 = m ∨ p.2 = m) → p ∈ D)
    (hOnlyInc : ∀ p ∈ D, p.1 = s ∨ p.2 = s ∨ p.1 = m ∨ p.2 = m) :
    let f : ℕ × ℕ → ℕ × ℕ := Prod.map (Equiv.swap s m) (Equiv.swap s m)
    (E \ D) ∪ D.image f = E.image f ∧ Disjoint (D.image f) (E \ D) := by
  intro f
  have hf_fix : ∀ p, ¬ (p.1 = s ∨ p.2 = s ∨ p.1 = m ∨ p.2 = m) → f p = p := by
    rintro ⟨a, b⟩ h
    push Not at h
    exact Prod.ext (Equiv.swap_apply_of_ne_of_ne h.1 h.2.2.1)
      (Equiv.swap_apply_of_ne_of_ne h.2.1 h.2.2.2)
  have hf_touch : ∀ p, (p.1 = s ∨ p.2 = s ∨ p.1 = m ∨ p.2 = m) →
      ((f p).1 = s ∨ (f p).2 = s ∨ (f p).1 = m ∨ (f p).2 = m) := by
    rintro ⟨a, b⟩ h
    simp only [f, Prod.map]
    dsimp only at h
    rcases h with h1 | h1 | h1 | h1
    · rw [h1]; exact Or.inr (Or.inr (Or.inl (Equiv.swap_apply_left s m)))
    · rw [h1]; exact Or.inr (Or.inr (Or.inr (Equiv.swap_apply_left s m)))
    · rw [h1]; exact Or.inl (Equiv.swap_apply_right s m)
    · rw [h1]; exact Or.inr (Or.inl (Equiv.swap_apply_right s m))
  constructor
  · ext q
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro (⟨hqE, hqNotD⟩ | ⟨p, hpD, rfl⟩)
      · exact ⟨q, hqE, hf_fix q (fun h ↦ hqNotD (hInc q hqE h))⟩
      · exact ⟨p, hDsub hpD, rfl⟩
    · rintro ⟨p, hpE, rfl⟩
      by_cases hpD : p ∈ D
      · exact Or.inr ⟨p, hpD, rfl⟩
      · left
        have hfix := hf_fix p (fun h ↦ hpD (hInc p hpE h))
        rw [hfix]
        exact ⟨hpE, hpD⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨p, hpD, rfl⟩
    obtain ⟨hfE, hfNotD⟩ := Finset.mem_sdiff.mp hq2
    exact hfNotD (hInc (f p) hfE (hf_touch p (hOnlyInc p hpD)))

private theorem ids_swapNodes_eq {s mv : ℕ} {ks km : ℤ} {nt : NodeTree}
    (hs : s ∈ NodeTree.ids nt) (hm : mv ∈ NodeTree.ids nt) :
    NodeTree.ids (NodeTree.swapNodes s ks mv km nt) = NodeTree.ids nt := by
  rw [NodeTree.ids_swapNodes]
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases h1 : w = s
    · subst h1; simpa using hm
    · by_cases h2 : w = mv
      · subst h2; simpa using hs
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hw
  · intro hv
    refine ⟨Equiv.swap s mv v, ?_, Equiv.swap_apply_self _ _ _⟩
    by_cases h1 : v = s
    · subst h1; simpa using hm
    · by_cases h2 : v = mv
      · subst h2; simpa using hs
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hv

private theorem validMatch_nodeMap_ne_of_id {rule : Rule} {G : HostGraph} {m : Match}
    (hvm : ValidMatch rule G m) {i j : ℕ}
    (hi : i ∈ rule.lhsNodeIds) (hj : j ∈ rule.lhsNodeIds) (hne : i ≠ j) :
    m.nodeMap i ≠ m.nodeMap j := by
  rcases List.mem_map.mp hi with ⟨u, hu, rfl⟩
  rcases List.mem_map.mp hj with ⟨v, hv, rfl⟩
  intro heq
  exact hne (hvm.nodeInj u hu v hv heq)

/-- Shared root-set and no-red-node/edge lemma for all six swap rules (`swap1`–`swap6`). -/
private theorem swap_roots_noRed {rule : Rule} {G H : HostGraph} {m : Match}
    {alloc : FreshAlloc rule G} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hvm : ValidMatch rule G m) (hpo : PushoutResult rule G H m alloc)
    {redId sId mId redEdgeId : ℕ}
    (hRedL : ∃ u ∈ rule.lhsNodes, u.id = redId ∧ u.id ∉ rule.rhsNodeIds ∧ m.nodeMap redId = r)
    (hSL : ∃ uL ∈ rule.lhsNodes, ∃ uR ∈ rule.rhsNodes,
      uL.id = sId ∧ uR.id = sId ∧ uR.rooted = true ∧ m.nodeMap sId = s)
    (hML : ∃ uL ∈ rule.lhsNodes, ∃ uR ∈ rule.rhsNodes,
      uL.id = mId ∧ uR.id = mId ∧ uL.rooted = true ∧ uR.rooted = false ∧ m.nodeMap mId = mv)
    (hOther : ∀ uL ∈ rule.lhsNodes, uL.id ≠ redId → uL.id ≠ sId → uL.id ≠ mId →
      ∃ uR ∈ rule.rhsNodes, uL.id = uR.id ∧ uL.rooted = false ∧ uR.rooted = false)
    (hNoNewNode : ∀ uR ∈ rule.rhsNodes, uR.id ∈ rule.lhsNodeIds)
    (hIfacePres : ∀ uL ∈ rule.lhsNodes, ∀ uR ∈ rule.rhsNodes, uL.id = uR.id →
      uR.label = uL.label ∧ uR.mark = uL.mark)
    (hRedEdge : ∃ eL ∈ rule.lhsEdges, eL.id = redEdgeId ∧ eL.mark = .red)
    (hLhsEdgeDel : ∀ eL ∈ rule.lhsEdges, eL.id ∉ rule.rhsEdgeIds)
    (hRhsEdgeUnm : ∀ eR ∈ rule.rhsEdges, eR.mark = .none) :
    H.roots = {g, instIds[idx]'hs.idx_lt, s} ∧
    (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧
    (∀ e ∈ H.edges, H.edgeMark e ≠ .red) := by
  have hp := hs.phase_spec
  obtain ⟨uRed, huRed, rfl, hRedNotR, hMapRed⟩ := hRedL
  obtain ⟨uSL, huSL, uSR, huSR, rfl, hsRid, hsRrt, hMapS⟩ := hSL
  obtain ⟨uML, huML, uMR, huMR, rfl, hmRid, hmLrt, hmRrt, hMapM⟩ := hML
  obtain ⟨eRed, heRed, _, heRedMk⟩ := hRedEdge
  have hNodeInG : ∀ v ∈ H.nodes, v ∈ G.nodes ∧ v ≠ r := by
    intro v hv
    rw [hpo.nodes_eq] at hv
    rcases hv with ⟨hvG, hnd⟩ | ⟨uR, huR, hnotL, _⟩
    · exact ⟨hvG, fun heq ↦ hnd uRed huRed hRedNotR (hMapRed.trans heq.symm)⟩
    · exact absurd (hNoNewNode uR huR) hnotL
  have hgm : g ≠ mv := fun h ↦ hs.green_notMem_nt (h ▸ hp.2.1)
  have him : instIds[idx]'hs.idx_lt ≠ mv := fun h ↦ by
    have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
    rw [h, (hs.bst_nodes mv hp.2.1).2.1] at this; cases this
  have hgr : g ≠ r := fun h ↦ by
    have := hs.green_mem.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hir : instIds[idx]'hs.idx_lt ≠ r := fun h ↦ by
    have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
    rw [h, hp.2.2.2.1] at this; cases this
  have hsr : s ≠ r := fun h ↦ by
    have := (hs.bst_nodes s hp.1).2.1; rw [h, hp.2.2.2.1] at this; cases this
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hvr : v = r
    · subst hvr
      exact ⟨fun h ↦ absurd rfl (hNodeInG v (H.roots_sub h)).2,
        fun h ↦ by rcases h with h | h | h <;>
          [exact absurd h.symm hgr; exact absurd h.symm hir; exact absurd h.symm hsr]⟩
    · by_cases hvs : v = s
      · subst hvs
        have hi := (hpo.interface_node uSL huSL uSR huSR hsRid.symm).2.2
        rw [hMapS, hsRrt] at hi; simp [hi]
      · by_cases hvmv : v = mv
        · subst hvmv
          have hi := (hpo.interface_node uML huML uMR huMR hmRid.symm).2.2
          rw [hMapM, hmRrt, hmLrt] at hi
          simp [hi, Ne.symm hgm, Ne.symm him, hsm.symm]
        · by_cases hhit : ∃ uL ∈ rule.lhsNodes, m.nodeMap uL.id = v
          · rcases hhit with ⟨uL, huL, rfl⟩
            have hneRed : uL.id ≠ uRed.id := fun h ↦ hvr (h ▸ hMapRed)
            have hneS : uL.id ≠ uSL.id := fun h ↦ hvs (h ▸ hMapS)
            have hneM : uL.id ≠ uML.id := fun h ↦ hvmv (h ▸ hMapM)
            obtain ⟨uR, huR, hid, hLrt, hRrt⟩ := hOther uL huL hneRed hneS hneM
            have hi := (hpo.interface_node uL huL uR huR hid).2.2
            rw [hRrt, hLrt] at hi
            simp only [Bool.false_eq_true, ↓reduceIte] at hi
            rw [hi, hp.2.2.2.2.2.2.2]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          · push Not at hhit
            by_cases hvG : v ∈ G.nodes
            · have hpr := (hpo.preserved_node v hvG hhit).2.2
              rw [hpr, hp.2.2.2.2.2.2.2]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
            · constructor
              · intro h; exact absurd (hNodeInG v (H.roots_sub h)).1 hvG
              · rintro (rfl | rfl | rfl)
                · exact absurd hs.green_mem.1 hvG
                · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
                · exact absurd rfl hvs
  · intro v hv hmk
    obtain ⟨hvG, hvr⟩ := hNodeInG v hv
    have hmkG : G.nodeMark v = .red := by
      by_cases hhit : ∃ uL ∈ rule.lhsNodes, m.nodeMap uL.id = v
      · rcases hhit with ⟨uL, huL, rfl⟩
        have hneRed : uL.id ≠ uRed.id := fun h ↦ hvr (h ▸ hMapRed)
        have hinR : ∃ uR ∈ rule.rhsNodes, uL.id = uR.id := by
          by_cases hs' : uL.id = uSL.id
          · exact ⟨uSR, huSR, hs'.trans hsRid.symm⟩
          · by_cases hm' : uL.id = uML.id
            · exact ⟨uMR, huMR, hm'.trans hmRid.symm⟩
            · obtain ⟨uR, huR, hid, _, _⟩ := hOther uL huL hneRed hs' hm'
              exact ⟨uR, huR, hid⟩
        rcases hinR with ⟨uR, huR, hid⟩
        have hi := (hpo.interface_node uL huL uR huR hid).2.1
        rw [(hIfacePres uL huL uR huR hid).2] at hi
        have hmatch := hvm.nodeMark uL huL
        cases hpat : uL.mark with
        | any => rw [hpat] at hi; exact hi.symm.trans hmk
        | exact mk =>
          rw [hpat] at hi hmatch
          exact hmatch.trans (hi.symm.trans hmk)
      · push Not at hhit
        exact (hpo.preserved_node v hvG hhit).2.1.symm.trans hmk
    exact hvr (hp.2.2.2.2.2.1 v hvG hmkG)
  · intro e he hmk
    rw [hpo.edges_eq] at he
    rcases he with ⟨heG, hnd⟩ | ⟨eR, heR, hnotL, rfl⟩
    · have hpr := (hpo.preserved_edge e heG (fun re hre ↦ hnd re hre (hLhsEdgeDel re hre))).2.2.2
      have heGred : G.edgeMark e = .red := hpr.symm.trans hmk
      obtain ⟨er, _, _, _, _, _, huniq⟩ := hp.2.2.2.2.2.2.1
      have h1 : m.edgeMap eRed.id = er :=
        huniq _ (hvm.edgeMem eRed heRed) ((hvm.edgeMark eRed heRed).trans heRedMk)
      have h2 : e = er := huniq e heG heGred
      exact hnd eRed heRed (hLhsEdgeDel eRed heRed) (h1.trans h2.symm)
    · have hc := (hpo.created_edge eR heR hnotL).2.2.2
      rw [hRhsEdgeUnm eR heR] at hc
      rw [hc] at hmk; cases hmk

/-- Helper extracting the unique saved node `s` from a matched red edge in `.saved s mv r`. -/
private theorem saved_red_edge_match {rule : Rule} {G : HostGraph} {m : Match}
    {instIds : List ℕ} {ops : List Op} {idx g s mv r : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hvm : ValidMatch rule G m) {eL : RuleEdge} (heL : eL ∈ rule.lhsEdges)
    (heMk : eL.mark = .red) :
    m.nodeMap eL.src = r ∧ m.nodeMap eL.tgt = s := by
  obtain ⟨er, _, hsr, htg, _, _, huniq⟩ := hs.phase_spec.2.2.2.2.2.2.1
  have heq : m.edgeMap eL.id = er :=
    huniq _ (hvm.edgeMem eL heL) ((hvm.edgeMark eL heL).trans heMk)
  exact ⟨(hvm.edgeSrc eL heL).symm.trans (heq ▸ hsr),
    (hvm.edgeTgt eL heL).symm.trans (heq ▸ htg)⟩

/-- Helper showing any unmarked LHS edge in `G` whose target is a BST grey node lies in
`bstEdgePairs g nt`. -/
private theorem unmarked_lhsEdge_in_bst {rule : Rule} {G : HostGraph} {m : Match}
    {instIds : List ℕ} {ops : List Op} {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hvm : ValidMatch rule G m) {eL : RuleEdge} (heL : eL ∈ rule.lhsEdges)
    (heMk : eL.mark = .none) (hgrey : G.nodeMark (m.nodeMap eL.tgt) = .grey) :
    (m.nodeMap eL.src, m.nodeMap eL.tgt) ∈ bstEdgePairs g nt := by
  have heMem := hvm.edgeMem eL heL
  have hmk : G.edgeMark (m.edgeMap eL.id) = .none := (hvm.edgeMark eL heL).trans heMk
  have hpair := (hs.unmarked_mem _ heMem hmk).2
  have hnotL : (G.src (m.edgeMap eL.id), G.tgt (m.edgeMap eL.id)) ∉ listEdgePairs instIds := by
    intro hli
    have := (hs.inst.mem_nodes _ (mem_of_mem_listEdgePairs hli).2).2
    rw [hvm.edgeTgt eL heL, hgrey] at this; cases this
  rw [← hvm.edgeSrc eL heL, ← hvm.edgeTgt eL heL]
  exact (Finset.mem_union.mp hpair).resolve_left hnotL

/-- Two distinct children `(s, c1)` and `(s, c2)` of a two-child node `s` with children `pl.1, pr.1`
exhaust all outgoing BST edges from `s`. -/
private theorem two_children_eq {g s c1 c2 : ℕ} {ks : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hsub : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hc1 : (s, c1) ∈ bstEdgePairs g nt) (hc2 : (s, c2) ∈ bstEdgePairs g nt) (hne : c1 ≠ c2) :
    ∀ x, (s, x) ∈ bstEdgePairs g nt ↔ x = c1 ∨ x = c2 := by
  have h1 := (bstEdgePairs_children_of_subtreeAt hnd hg hsub c1).mp hc1
  have h2 := (bstEdgePairs_children_of_subtreeAt hnd hg hsub c2).mp hc2
  simp only [NodeTree.topId_node, Option.some.injEq] at h1 h2
  intro x
  rw [bstEdgePairs_children_of_subtreeAt hnd hg hsub x]
  simp only [NodeTree.topId_node, Option.some.injEq]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · tauto
  · tauto
  · exact absurd rfl hne

/-- In `bstEdgePairs g nt`, a node `mv` with `subtreeAt mv nt = some (.node (mv, km) lm .nil)`
has outgoing edges precisely to `lm.topId`. -/
private theorem out_edges_of_nil_right {g mv : ℕ} {km : ℤ} {lm nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hsub : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil)) (x : ℕ) :
    (mv, x) ∈ bstEdgePairs g nt ↔ NodeTree.topId lm = some x := by
  rw [bstEdgePairs_children_of_subtreeAt hnd hg hsub x]
  simp

private theorem swap_ids_and_bstEdgePairs {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r)) :
    NodeTree.ids (NodeTree.swapNodes s ks mv km nt) = NodeTree.ids nt ∧
    bstEdgePairs g (NodeTree.swapNodes s ks mv km nt) =
      (bstEdgePairs g nt).image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) :=
  ⟨NodeTree.ids_swapNodes_eq (ku := ks) (km := km) hs.phase_spec.1 hs.phase_spec.2.1,
   NodeTree.bstEdgePairs_swapNodes
     (fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.1))
     (fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.2.1))⟩

private theorem bst_swap_touch_mem {g s mv pS c1 c2 pM : ℕ} {km : ℤ} {lm nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hChildS : ∀ x, (s, x) ∈ bstEdgePairs g nt ↔ x = c1 ∨ x = c2)
    (hParS : (pS, s) ∈ bstEdgePairs g nt) (hParM : (pM, mv) ∈ bstEdgePairs g nt)
    {p : ℕ × ℕ} (hp : p ∈ bstEdgePairs g nt)
    (htouch : p.1 = s ∨ p.2 = s ∨ p.1 = mv ∨ p.2 = mv) :
    p = (pS, s) ∨ p = (s, c1) ∨ p = (s, c2) ∨ p = (pM, mv) ∨
      (p.1 = mv ∧ NodeTree.topId lm = some p.2) := by
  rcases p with ⟨a, b⟩; dsimp only at htouch ⊢
  rcases htouch with rfl | rfl | rfl | rfl
  · rcases (hChildS b).mp hp with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl (Prod.ext (bstEdgePairs_unique_parent hnd hp hParS) rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, (out_edges_of_nil_right hnd hg hsubM b).mp hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (Prod.ext (bstEdgePairs_unique_parent hnd hp hParM) rfl))))

private theorem nil_of_outDeg_eq_zero {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g mv : ℕ} {km : ℤ} {lm nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hdeg0 : G.outDeg mv = 0) : lm = .nil := by
  have hout := hs.outDeg_of_subtreeAt hsubM
  rw [hdeg0] at hout; cases lm <;> simp at hout ⊢

private theorem swap_bstRewire_finish {rule : Rule} {G H : HostGraph} {m : Match}
    {alloc : FreshAlloc rule G} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {ls rs lm rm nt : NodeTree}
    (hpo : PushoutResult rule G H m alloc)
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hvm : ValidMatch rule G m)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) ls rs))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm rm))
    (hNoCreate : ∀ uR ∈ rule.rhsNodes, uR.id ∈ rule.lhsNodeIds)
    (hIfaceSame : ∀ uL ∈ rule.lhsNodes, ∀ uR ∈ rule.rhsNodes, uL.id = uR.id →
      uR.label = uL.label ∧ uR.mark = uL.mark)
    (hDelRed : ∀ uL ∈ rule.lhsNodes, uL.id ∉ rule.rhsNodeIds →
      G.nodeMark (m.nodeMap uL.id) = .red)
    (hDelAll : ∀ eL ∈ rule.lhsEdges, eL.id ∉ rule.rhsEdgeIds)
    (hCreateAll : ∀ eR ∈ rule.rhsEdges, eR.id ∉ rule.lhsEdgeIds)
    (hRhsUnm : ∀ eR ∈ rule.rhsEdges, eR.mark = .none ∧ eR.label = [])
    (hRhsSrcTgt : ∀ eR ∈ rule.rhsEdges, eR.src ∈ rule.lhsNodeIds ∧ eR.tgt ∈ rule.lhsNodeIds)
    (hLhsMk : ∀ eL ∈ rule.lhsEdges, eL.mark ≠ .dashed)
    (hLhsBst : ∀ eL ∈ rule.lhsEdges, eL.mark = .none →
      (m.nodeMap eL.src, m.nodeMap eL.tgt) ∈ bstEdgePairs g nt)
    (hRhsInj : ∀ e₁ ∈ rule.rhsEdges, ∀ e₂ ∈ rule.rhsEdges,
      m.nodeMap e₁.src = m.nodeMap e₂.src → m.nodeMap e₁.tgt = m.nodeMap e₂.tgt → e₁ = e₂)
    {D A : Finset (ℕ × ℕ)}
    (hDdef : D = ((rule.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset)
    (hAdef : A = (rule.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset)
    (hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)))
    (hRewire :
      (bstEdgePairs g nt \ D) ∪ D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) =
        (bstEdgePairs g nt).image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) ∧
      Disjoint (D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv))) (bstEdgePairs g nt \ D))
    (hNoRed : (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧ (∀ e ∈ H.edges, H.edgeMark e ≠ .red))
    (hRoots : H.roots = {g, instIds[idx]'hs.idx_lt, s}) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  have ⟨hIdsSw, hBstSw⟩ := swap_ids_and_bstEdgePairs (ks := ks) (km := km) hs
  exact hpo.of_bstRewire hs hvm hNoCreate hIfaceSame hDelRed hDelAll hCreateAll hRhsUnm
    hRhsSrcTgt hLhsMk hLhsBst hRhsInj (NodeTree.idsDistinct_swapNodes hs.nt_distinct)
    (by rw [hIdsSw])
    (fun v _ ↦ NodeTree.keyAt_swapNodes hs.nt_distinct (NodeTree.keyAt_of_subtreeAt_node hsubS)
      (NodeTree.keyAt_of_subtreeAt_node hsubM) v)
    (by rw [← hDdef, ← hAdef, hAeq, hRewire.1, hBstSw])
    (by rw [← hDdef, ← hAdef, hAeq]; exact hRewire.2)
    hNoRed ⟨by rw [hIdsSw]; exact hs.phase_spec.1, hRoots⟩

/-! ### Universal Safety of `ruleSwap1`–`ruleSwap6` -/

/-- Any application of `ruleSwap1` in `.saved s mv r` swaps `s` and `mv` in `nt` and enters
`.cursor s` while preserving `SearchDashedSpec`. -/
public theorem ruleSwap1_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hstep : RuleStep ruleSwap1 G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  have ⟨h8, h5⟩ := saved_red_edge_match hs hvm (eL := rEdge 4 8 5 .red) (by simp) rfl
  have h2 : m.nodeMap 2 = mv :=
    hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
      (hvm.nodeRoot (rNode 2 [.listVar "b"] (.exact .grey) true) (by simp) rfl)
      (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) true) (by simp))
  have hE12 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 1 1 2) (by simp) rfl
    (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) true) (by simp))
  have hE23 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 2 2 3) (by simp) rfl
    (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) false) (by simp))
  have hE45 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 3 4 5) (by simp) rfl
    (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) false) (by simp))
  have hE56 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 5 5 6) (by simp) rfl
    (hvm.nodeMark (rNode 6 [.listVar "f"] (.exact .grey) false) (by simp))
  have hE57 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 6 5 7) (by simp) rfl
    (hvm.nodeMark (rNode 7 [.listVar "g"] (.exact .grey) false) (by simp))
  have hne : ∀ i j, i ∈ ruleSwap1.lhsNodeIds → j ∈ ruleSwap1.lhsNodeIds → i ≠ j →
      m.nodeMap i ≠ m.nodeMap j := fun _ _ hi hj h ↦ validMatch_nodeMap_ne_of_id hvm hi hj h
  have h67 : m.nodeMap 6 ≠ m.nodeMap 7 := hne 6 7 (by decide) (by decide) (by decide)
  have hChildS := two_children_eq hs.nt_distinct hs.green_notMem_nt hsubS
    (h5 ▸ hE56) (h5 ▸ hE57) h67
  have hTopM : NodeTree.topId lm = some (m.nodeMap 3) :=
    (out_edges_of_nil_right hs.nt_distinct hs.green_notMem_nt hsubM _).mp (h2 ▸ hE23)
  have h1ne2 : m.nodeMap 1 ≠ mv := h2 ▸ hne 1 2 (by decide) (by decide) (by decide)
  have h1ne5 : m.nodeMap 1 ≠ s := h5 ▸ hne 1 5 (by decide) (by decide) (by decide)
  have h3ne2 : m.nodeMap 3 ≠ mv := h2 ▸ hne 3 2 (by decide) (by decide) (by decide)
  have h3ne5 : m.nodeMap 3 ≠ s := h5 ▸ hne 3 5 (by decide) (by decide) (by decide)
  have h4ne2 : m.nodeMap 4 ≠ mv := h2 ▸ hne 4 2 (by decide) (by decide) (by decide)
  have h4ne5 : m.nodeMap 4 ≠ s := h5 ▸ hne 4 5 (by decide) (by decide) (by decide)
  have h6ne2 : m.nodeMap 6 ≠ mv := h2 ▸ hne 6 2 (by decide) (by decide) (by decide)
  have h6ne5 : m.nodeMap 6 ≠ s := h5 ▸ hne 6 5 (by decide) (by decide) (by decide)
  have h7ne2 : m.nodeMap 7 ≠ mv := h2 ▸ hne 7 2 (by decide) (by decide) (by decide)
  have h7ne5 : m.nodeMap 7 ≠ s := h5 ▸ hne 7 5 (by decide) (by decide) (by decide)
  have ⟨hRoots, hNoRedN, hNoRedE⟩ := swap_roots_noRed hs hsm hvm hpo
    (redId := 8) (sId := 5) (mId := 2) (redEdgeId := 4)
    ⟨rNode 8 [] (.exact .red) true, by simp, rfl,
      by simp [Rule.mem_rhsNodeIds], h8⟩
    ⟨rNode 5 [.listVar "e"] (.exact .grey) false, by simp,
      rNode 5 [.listVar "e"] (.exact .grey) true, by simp, rfl, rfl, rfl, h5⟩
    ⟨rNode 2 [.listVar "b"] (.exact .grey) true, by simp,
      rNode 2 [.listVar "b"] (.exact .grey) false, by simp, rfl, rfl, rfl, rfl, h2⟩
    (fun uL huL h1 h2' h3 ↦ by
      simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2' | exact absurd rfl h3
              | exact ⟨_, by simp, rfl, rfl, rfl⟩)
    (fun uR huR ↦ by
      simp only [ruleSwap1_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap1_lhsNodes, ruleSwap1_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    ⟨rEdge 4 8 5 .red, by simp, rfl, rfl⟩
    (fun eL heL ↦ by
      simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap1_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> rfl)
  set D : Finset (ℕ × ℕ) :=
    ((ruleSwap1.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  set A : Finset (ℕ × ℕ) :=
    (ruleSwap1.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hDeq : D = {(m.nodeMap 1, mv), (mv, m.nodeMap 3), (m.nodeMap 4, s),
      (s, m.nodeMap 6), (s, m.nodeMap 7)} := by
    ext p; simp [D, h2, h5]
  have hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) := by
    rw [hDeq]; ext p
    simp only [A, ruleSwap1_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false, exists_eq_or_imp, exists_eq_left, Prod.map,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1ne5 h1ne2,
            Equiv.swap_apply_of_ne_of_ne h3ne5 h3ne2, Equiv.swap_apply_of_ne_of_ne h4ne5 h4ne2,
              Equiv.swap_apply_of_ne_of_ne h6ne5 h6ne2, Equiv.swap_apply_of_ne_of_ne h7ne5 h7ne2,
                h2, h5, eq_comm]
  have hRewire := finset_swap_rewire (E := bstEdgePairs g nt) (D := D) (s := s) (m := mv)
    (by
      rw [hDeq]; intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h2 ▸ hE12 | exact h2 ▸ hE23 | exact h5 ▸ hE45
              | exact h5 ▸ hE56 | exact h5 ▸ hE57)
    (by
      intro p hp htouch
      rcases p with ⟨a, b⟩; dsimp only at htouch
      rw [hDeq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases htouch with rfl | rfl | rfl | rfl
      · rcases (hChildS b).mp hp with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · have := bstEdgePairs_unique_parent hs.nt_distinct hp (h5 ▸ hE45)
        exact Or.inr (Or.inr (Or.inl ⟨this, rfl⟩))
      · have htop := (out_edges_of_nil_right hs.nt_distinct hs.green_notMem_nt hsubM b).mp hp
        rw [hTopM, Option.some.injEq] at htop
        exact Or.inr (Or.inl ⟨rfl, htop.symm⟩)
      · have := bstEdgePairs_unique_parent hs.nt_distinct hp (h2 ▸ hE12)
        exact Or.inl ⟨this, rfl⟩)
    (by simp [hDeq])
  exact swap_bstRewire_finish hpo hs hvm hsubS hsubM
    (fun uR huR ↦ by
      simp only [ruleSwap1_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap1_lhsNodes, ruleSwap1_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    (fun uL huL hnotR ↦ by
      simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h8 ▸ hs.phase_spec.2.2.2.1 | simp [Rule.mem_rhsNodeIds] at hnotR)
    (fun eL heL ↦ by
      simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap1_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap1_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun eR heR ↦ by
      simp only [ruleSwap1_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun eL heL ↦ by
      simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun eL heL hmk ↦ by
      simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hE12
      · exact hE23
      · exact hE45
      · cases hmk
      · exact hE56
      · exact hE57)
    (fun e₁ h₁ e₂ h₂ hsE htE ↦ by
      simp only [ruleSwap1_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl
              | exact absurd hsE (hne _ _ (by decide) (by decide) (by decide))
              | exact absurd htE (hne _ _ (by decide) (by decide) (by decide)))
    rfl rfl hAeq hRewire ⟨hNoRedN, hNoRedE⟩ hRoots

/-- Any application of `ruleSwap2` in `.saved s mv r` swaps `s` and `mv` in `nt` and enters
`.cursor s` while preserving `SearchDashedSpec`. -/
public theorem ruleSwap2_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hstep : RuleStep ruleSwap2 G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  have ⟨h8, h5⟩ := saved_red_edge_match hs hvm (eL := rEdge 4 8 5 .red) (by simp) rfl
  have h2 : m.nodeMap 2 = mv :=
    hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
      (hvm.nodeRoot (rNode 2 [.listVar "b"] (.exact .grey) true) (by simp) rfl)
      (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) true) (by simp))
  have hdeg0 : G.outDeg mv = 0 := by simpa [h2] using hvm.cond
  have hlmNil : lm = .nil := nil_of_outDeg_eq_zero hs hsubM hdeg0
  subst hlmNil
  have hE12 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 1 1 2) (by simp) rfl
    (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) true) (by simp))
  have hE45 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 3 4 5) (by simp) rfl
    (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) false) (by simp))
  have hE56 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 5 5 6) (by simp) rfl
    (hvm.nodeMark (rNode 6 [.listVar "f"] (.exact .grey) false) (by simp))
  have hE57 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 6 5 7) (by simp) rfl
    (hvm.nodeMark (rNode 7 [.listVar "g"] (.exact .grey) false) (by simp))
  have hne : ∀ i j, i ∈ ruleSwap2.lhsNodeIds → j ∈ ruleSwap2.lhsNodeIds → i ≠ j →
      m.nodeMap i ≠ m.nodeMap j := fun _ _ hi hj h ↦ validMatch_nodeMap_ne_of_id hvm hi hj h
  have h67 : m.nodeMap 6 ≠ m.nodeMap 7 := hne 6 7 (by decide) (by decide) (by decide)
  have hChildS := two_children_eq hs.nt_distinct hs.green_notMem_nt hsubS
    (h5 ▸ hE56) (h5 ▸ hE57) h67
  have h1ne2 : m.nodeMap 1 ≠ mv := h2 ▸ hne 1 2 (by decide) (by decide) (by decide)
  have h1ne5 : m.nodeMap 1 ≠ s := h5 ▸ hne 1 5 (by decide) (by decide) (by decide)
  have h4ne2 : m.nodeMap 4 ≠ mv := h2 ▸ hne 4 2 (by decide) (by decide) (by decide)
  have h4ne5 : m.nodeMap 4 ≠ s := h5 ▸ hne 4 5 (by decide) (by decide) (by decide)
  have h6ne2 : m.nodeMap 6 ≠ mv := h2 ▸ hne 6 2 (by decide) (by decide) (by decide)
  have h6ne5 : m.nodeMap 6 ≠ s := h5 ▸ hne 6 5 (by decide) (by decide) (by decide)
  have h7ne2 : m.nodeMap 7 ≠ mv := h2 ▸ hne 7 2 (by decide) (by decide) (by decide)
  have h7ne5 : m.nodeMap 7 ≠ s := h5 ▸ hne 7 5 (by decide) (by decide) (by decide)
  have ⟨hRoots, hNoRedN, hNoRedE⟩ := swap_roots_noRed hs hsm hvm hpo
    (redId := 8) (sId := 5) (mId := 2) (redEdgeId := 4)
    ⟨rNode 8 [] (.exact .red) true, by simp, rfl,
      by simp [Rule.mem_rhsNodeIds], h8⟩
    ⟨rNode 5 [.listVar "e"] (.exact .grey) false, by simp,
      rNode 5 [.listVar "e"] (.exact .grey) true, by simp, rfl, rfl, rfl, h5⟩
    ⟨rNode 2 [.listVar "b"] (.exact .grey) true, by simp,
      rNode 2 [.listVar "b"] (.exact .grey) false, by simp, rfl, rfl, rfl, rfl, h2⟩
    (fun uL huL h1 h2' h3 ↦ by
      simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2' | exact absurd rfl h3
              | exact ⟨_, by simp, rfl, rfl, rfl⟩)
    (fun uR huR ↦ by
      simp only [ruleSwap2_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap2_lhsNodes, ruleSwap2_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    ⟨rEdge 4 8 5 .red, by simp, rfl, rfl⟩
    (fun eL heL ↦ by
      simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap2_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> rfl)
  set D : Finset (ℕ × ℕ) :=
    ((ruleSwap2.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  set A : Finset (ℕ × ℕ) :=
    (ruleSwap2.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hDeq : D = {(m.nodeMap 1, mv), (m.nodeMap 4, s), (s, m.nodeMap 6), (s, m.nodeMap 7)} := by
    ext p; simp [D, h2, h5]
  have hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) := by
    rw [hDeq]; ext p
    simp only [A, ruleSwap2_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false, exists_eq_or_imp, exists_eq_left, Prod.map,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1ne5 h1ne2,
            Equiv.swap_apply_of_ne_of_ne h4ne5 h4ne2, Equiv.swap_apply_of_ne_of_ne h6ne5 h6ne2,
              Equiv.swap_apply_of_ne_of_ne h7ne5 h7ne2, h2, h5, eq_comm]
  have hRewire := finset_swap_rewire (E := bstEdgePairs g nt) (D := D) (s := s) (m := mv)
    (by
      rw [hDeq]; intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        first | exact h2 ▸ hE12 | exact h5 ▸ hE45 | exact h5 ▸ hE56 | exact h5 ▸ hE57)
    (by
      intro p hp htouch
      rcases p with ⟨a, b⟩; dsimp only at htouch
      rw [hDeq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases htouch with rfl | rfl | rfl | rfl
      · rcases (hChildS b).mp hp with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · have := bstEdgePairs_unique_parent hs.nt_distinct hp (h5 ▸ hE45)
        exact Or.inr (Or.inl ⟨this, rfl⟩)
      · have htop := (out_edges_of_nil_right hs.nt_distinct hs.green_notMem_nt hsubM b).mp hp
        simp at htop
      · have := bstEdgePairs_unique_parent hs.nt_distinct hp (h2 ▸ hE12)
        exact Or.inl ⟨this, rfl⟩)
    (by simp [hDeq])
  exact swap_bstRewire_finish hpo hs hvm hsubS hsubM
    (fun uR huR ↦ by
      simp only [ruleSwap2_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap2_lhsNodes, ruleSwap2_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    (fun uL huL hnotR ↦ by
      simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h8 ▸ hs.phase_spec.2.2.2.1 | simp [Rule.mem_rhsNodeIds] at hnotR)
    (fun eL heL ↦ by
      simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap2_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap2_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun eR heR ↦ by
      simp only [ruleSwap2_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun eL heL ↦ by
      simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun eL heL hmk ↦ by
      simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl
      · exact hE12
      · exact hE45
      · cases hmk
      · exact hE56
      · exact hE57)
    (fun e₁ h₁ e₂ h₂ hsE htE ↦ by
      simp only [ruleSwap2_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first | rfl
              | exact absurd hsE (hne _ _ (by decide) (by decide) (by decide))
              | exact absurd htE (hne _ _ (by decide) (by decide) (by decide)))
    rfl rfl hAeq hRewire ⟨hNoRedN, hNoRedE⟩ hRoots

/-- Any application of `ruleSwap3` in `.saved s mv r` swaps `s` and `mv` in `nt` and enters
`.cursor s` while preserving `SearchDashedSpec`. -/
public theorem ruleSwap3_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hstep : RuleStep ruleSwap3 G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  have ⟨h7, h2⟩ := saved_red_edge_match hs hvm (eL := rEdge 2 7 2 .red) (by simp) rfl
  have h5 : m.nodeMap 5 = mv :=
    hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
      (hvm.nodeRoot (rNode 5 [.listVar "e"] (.exact .grey) true) (by simp) rfl)
      (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) true) (by simp))
  have hE12 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 1 1 2) (by simp) rfl
    (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) false) (by simp))
  have hE23 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 3 2 3) (by simp) rfl
    (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) false) (by simp))
  have hE24 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 4 2 4) (by simp) rfl
    (hvm.nodeMark (rNode 4 [.listVar "d"] (.exact .grey) false) (by simp))
  have hE35 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 5 3 5) (by simp) rfl
    (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) true) (by simp))
  have hE56 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 6 5 6) (by simp) rfl
    (hvm.nodeMark (rNode 6 [.listVar "f"] (.exact .grey) false) (by simp))
  have hne : ∀ i j, i ∈ ruleSwap3.lhsNodeIds → j ∈ ruleSwap3.lhsNodeIds → i ≠ j →
      m.nodeMap i ≠ m.nodeMap j := fun _ _ hi hj h ↦ validMatch_nodeMap_ne_of_id hvm hi hj h
  have h34 : m.nodeMap 3 ≠ m.nodeMap 4 := hne 3 4 (by decide) (by decide) (by decide)
  have hChildS := two_children_eq hs.nt_distinct hs.green_notMem_nt hsubS
    (h2 ▸ hE23) (h2 ▸ hE24) h34
  have hTopM : NodeTree.topId lm = some (m.nodeMap 6) :=
    (out_edges_of_nil_right hs.nt_distinct hs.green_notMem_nt hsubM _).mp (h5 ▸ hE56)
  have h1ne2 : m.nodeMap 1 ≠ s := h2 ▸ hne 1 2 (by decide) (by decide) (by decide)
  have h1ne5 : m.nodeMap 1 ≠ mv := h5 ▸ hne 1 5 (by decide) (by decide) (by decide)
  have h3ne2 : m.nodeMap 3 ≠ s := h2 ▸ hne 3 2 (by decide) (by decide) (by decide)
  have h3ne5 : m.nodeMap 3 ≠ mv := h5 ▸ hne 3 5 (by decide) (by decide) (by decide)
  have h4ne2 : m.nodeMap 4 ≠ s := h2 ▸ hne 4 2 (by decide) (by decide) (by decide)
  have h4ne5 : m.nodeMap 4 ≠ mv := h5 ▸ hne 4 5 (by decide) (by decide) (by decide)
  have h6ne2 : m.nodeMap 6 ≠ s := h2 ▸ hne 6 2 (by decide) (by decide) (by decide)
  have h6ne5 : m.nodeMap 6 ≠ mv := h5 ▸ hne 6 5 (by decide) (by decide) (by decide)
  have ⟨hRoots, hNoRedN, hNoRedE⟩ := swap_roots_noRed hs hsm hvm hpo
    (redId := 7) (sId := 2) (mId := 5) (redEdgeId := 2)
    ⟨rNode 7 [] (.exact .red) true, by simp, rfl,
      by simp [Rule.mem_rhsNodeIds], h7⟩
    ⟨rNode 2 [.listVar "b"] (.exact .grey) false, by simp,
      rNode 2 [.listVar "b"] (.exact .grey) true, by simp, rfl, rfl, rfl, h2⟩
    ⟨rNode 5 [.listVar "e"] (.exact .grey) true, by simp,
      rNode 5 [.listVar "e"] (.exact .grey) false, by simp, rfl, rfl, rfl, rfl, h5⟩
    (fun uL huL h1 h2' h3 ↦ by
      simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2' | exact absurd rfl h3
              | exact ⟨_, by simp, rfl, rfl, rfl⟩)
    (fun uR huR ↦ by
      simp only [ruleSwap3_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap3_lhsNodes, ruleSwap3_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    ⟨rEdge 2 7 2 .red, by simp, rfl, rfl⟩
    (fun eL heL ↦ by
      simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap3_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> rfl)
  set D : Finset (ℕ × ℕ) :=
    ((ruleSwap3.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  set A : Finset (ℕ × ℕ) :=
    (ruleSwap3.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hDeq : D = {(m.nodeMap 1, s), (s, m.nodeMap 3), (s, m.nodeMap 4),
      (m.nodeMap 3, mv), (mv, m.nodeMap 6)} := by
    ext p; simp [D, h2, h5]
  have hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) := by
    rw [hDeq]; ext p
    simp only [A, ruleSwap3_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false, exists_eq_or_imp, exists_eq_left, Prod.map,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1ne2 h1ne5,
            Equiv.swap_apply_of_ne_of_ne h3ne2 h3ne5, Equiv.swap_apply_of_ne_of_ne h4ne2 h4ne5,
              Equiv.swap_apply_of_ne_of_ne h6ne2 h6ne5, h2, h5, eq_comm]
  have hRewire := finset_swap_rewire (E := bstEdgePairs g nt) (D := D) (s := s) (m := mv)
    (by
      rw [hDeq]; intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h2 ▸ hE12 | exact h2 ▸ hE23 | exact h2 ▸ hE24
              | exact h5 ▸ hE35 | exact h5 ▸ hE56)
    (by
      intro p hp htouch
      rcases bst_swap_touch_mem hs.nt_distinct hs.green_notMem_nt hsubM hChildS
        (h2 ▸ hE12) (h5 ▸ hE35) hp htouch with rfl | rfl | rfl | rfl | ⟨h1, htop⟩
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · rw [hTopM, Option.some.injEq] at htop
        have hpEq : p = (mv, m.nodeMap 6) := Prod.ext h1 htop.symm
        simp [hDeq, hpEq])
    (by simp [hDeq])
  exact swap_bstRewire_finish hpo hs hvm hsubS hsubM
    (fun uR huR ↦ by
      simp only [ruleSwap3_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap3_lhsNodes, ruleSwap3_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    (fun uL huL hnotR ↦ by
      simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h7 ▸ hs.phase_spec.2.2.2.1 | simp [Rule.mem_rhsNodeIds] at hnotR)
    (fun eL heL ↦ by
      simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap3_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap3_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun eR heR ↦ by
      simp only [ruleSwap3_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun eL heL ↦ by
      simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun eL heL hmk ↦ by
      simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hE12
      · cases hmk
      · exact hE23
      · exact hE24
      · exact hE35
      · exact hE56)
    (fun e₁ h₁ e₂ h₂ hsE htE ↦ by
      simp only [ruleSwap3_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl
              | exact absurd hsE (hne _ _ (by decide) (by decide) (by decide))
              | exact absurd htE (hne _ _ (by decide) (by decide) (by decide)))
    rfl rfl hAeq hRewire ⟨hNoRedN, hNoRedE⟩ hRoots

/-- Any application of `ruleSwap4` in `.saved s mv r` swaps `s` and `mv` in `nt` and enters
`.cursor s` while preserving `SearchDashedSpec`. -/
public theorem ruleSwap4_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hstep : RuleStep ruleSwap4 G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  have ⟨h7, h2⟩ := saved_red_edge_match hs hvm (eL := rEdge 2 7 2 .red) (by simp) rfl
  have h5 : m.nodeMap 5 = mv :=
    hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
      (hvm.nodeRoot (rNode 5 [.listVar "e"] (.exact .grey) true) (by simp) rfl)
      (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) true) (by simp))
  have hdeg0 : G.outDeg mv = 0 := by simpa [h5] using hvm.cond
  have hlmNil : lm = .nil := nil_of_outDeg_eq_zero hs hsubM hdeg0
  subst hlmNil
  have hE12 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 1 1 2) (by simp) rfl
    (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) false) (by simp))
  have hE23 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 3 2 3) (by simp) rfl
    (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) false) (by simp))
  have hE24 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 4 2 4) (by simp) rfl
    (hvm.nodeMark (rNode 4 [.listVar "d"] (.exact .grey) false) (by simp))
  have hE35 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 5 3 5) (by simp) rfl
    (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) true) (by simp))
  have hne : ∀ i j, i ∈ ruleSwap4.lhsNodeIds → j ∈ ruleSwap4.lhsNodeIds → i ≠ j →
      m.nodeMap i ≠ m.nodeMap j := fun _ _ hi hj h ↦ validMatch_nodeMap_ne_of_id hvm hi hj h
  have h34 : m.nodeMap 3 ≠ m.nodeMap 4 := hne 3 4 (by decide) (by decide) (by decide)
  have hChildS := two_children_eq hs.nt_distinct hs.green_notMem_nt hsubS
    (h2 ▸ hE23) (h2 ▸ hE24) h34
  have h1ne2 : m.nodeMap 1 ≠ s := h2 ▸ hne 1 2 (by decide) (by decide) (by decide)
  have h1ne5 : m.nodeMap 1 ≠ mv := h5 ▸ hne 1 5 (by decide) (by decide) (by decide)
  have h3ne2 : m.nodeMap 3 ≠ s := h2 ▸ hne 3 2 (by decide) (by decide) (by decide)
  have h3ne5 : m.nodeMap 3 ≠ mv := h5 ▸ hne 3 5 (by decide) (by decide) (by decide)
  have h4ne2 : m.nodeMap 4 ≠ s := h2 ▸ hne 4 2 (by decide) (by decide) (by decide)
  have h4ne5 : m.nodeMap 4 ≠ mv := h5 ▸ hne 4 5 (by decide) (by decide) (by decide)
  have ⟨hRoots, hNoRedN, hNoRedE⟩ := swap_roots_noRed hs hsm hvm hpo
    (redId := 7) (sId := 2) (mId := 5) (redEdgeId := 2)
    ⟨rNode 7 [] (.exact .red) true, by simp, rfl,
      by simp [Rule.mem_rhsNodeIds], h7⟩
    ⟨rNode 2 [.listVar "b"] (.exact .grey) false, by simp,
      rNode 2 [.listVar "b"] (.exact .grey) true, by simp, rfl, rfl, rfl, h2⟩
    ⟨rNode 5 [.listVar "e"] (.exact .grey) true, by simp,
      rNode 5 [.listVar "e"] (.exact .grey) false, by simp, rfl, rfl, rfl, rfl, h5⟩
    (fun uL huL h1 h2' h3 ↦ by
      simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2' | exact absurd rfl h3
              | exact ⟨_, by simp, rfl, rfl, rfl⟩)
    (fun uR huR ↦ by
      simp only [ruleSwap4_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap4_lhsNodes, ruleSwap4_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    ⟨rEdge 2 7 2 .red, by simp, rfl, rfl⟩
    (fun eL heL ↦ by
      simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap4_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> rfl)
  set D : Finset (ℕ × ℕ) :=
    ((ruleSwap4.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  set A : Finset (ℕ × ℕ) :=
    (ruleSwap4.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hDeq : D = {(m.nodeMap 1, s), (s, m.nodeMap 3), (s, m.nodeMap 4), (m.nodeMap 3, mv)} := by
    ext p; simp [D, h2, h5]
  have hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) := by
    rw [hDeq]; ext p
    simp only [A, ruleSwap4_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false, exists_eq_or_imp, exists_eq_left, Prod.map,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1ne2 h1ne5,
            Equiv.swap_apply_of_ne_of_ne h3ne2 h3ne5, Equiv.swap_apply_of_ne_of_ne h4ne2 h4ne5, h2,
              h5, eq_comm]
  have hRewire := finset_swap_rewire (E := bstEdgePairs g nt) (D := D) (s := s) (m := mv)
    (by
      rw [hDeq]; intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        first | exact h2 ▸ hE12 | exact h2 ▸ hE23 | exact h2 ▸ hE24 | exact h5 ▸ hE35)
    (by
      intro p hp htouch
      rcases bst_swap_touch_mem hs.nt_distinct hs.green_notMem_nt hsubM hChildS
        (h2 ▸ hE12) (h5 ▸ hE35) hp htouch with rfl | rfl | rfl | rfl | ⟨_, htop⟩
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · simp at htop)
    (by simp [hDeq])
  exact swap_bstRewire_finish hpo hs hvm hsubS hsubM
    (fun uR huR ↦ by
      simp only [ruleSwap4_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap4_lhsNodes, ruleSwap4_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    (fun uL huL hnotR ↦ by
      simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h7 ▸ hs.phase_spec.2.2.2.1 | simp [Rule.mem_rhsNodeIds] at hnotR)
    (fun eL heL ↦ by
      simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap4_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap4_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun eR heR ↦ by
      simp only [ruleSwap4_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun eL heL ↦ by
      simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun eL heL hmk ↦ by
      simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl
      · exact hE12
      · cases hmk
      · exact hE23
      · exact hE24
      · exact hE35)
    (fun e₁ h₁ e₂ h₂ hsE htE ↦ by
      simp only [ruleSwap4_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first | rfl
              | exact absurd hsE (hne _ _ (by decide) (by decide) (by decide))
              | exact absurd htE (hne _ _ (by decide) (by decide) (by decide)))
    rfl rfl hAeq hRewire ⟨hNoRedN, hNoRedE⟩ hRoots

/-- Any application of `ruleSwap5` in `.saved s mv r` swaps `s` and `mv` in `nt` and enters
`.cursor s` while preserving `SearchDashedSpec`. -/
public theorem ruleSwap5_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hstep : RuleStep ruleSwap5 G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  have ⟨h6, h2⟩ := saved_red_edge_match hs hvm (eL := rEdge 2 6 2 .red) (by simp) rfl
  have h3 : m.nodeMap 3 = mv :=
    hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
      (hvm.nodeRoot (rNode 3 [.listVar "c"] (.exact .grey) true) (by simp) rfl)
      (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) true) (by simp))
  have hE12 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 1 1 2) (by simp) rfl
    (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) false) (by simp))
  have hE23 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 3 2 3) (by simp) rfl
    (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) true) (by simp))
  have hE24 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 4 2 4) (by simp) rfl
    (hvm.nodeMark (rNode 4 [.listVar "d"] (.exact .grey) false) (by simp))
  have hE35 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 5 3 5) (by simp) rfl
    (hvm.nodeMark (rNode 5 [.listVar "e"] (.exact .grey) false) (by simp))
  have hne : ∀ i j, i ∈ ruleSwap5.lhsNodeIds → j ∈ ruleSwap5.lhsNodeIds → i ≠ j →
      m.nodeMap i ≠ m.nodeMap j := fun _ _ hi hj h ↦ validMatch_nodeMap_ne_of_id hvm hi hj h
  have h34 : mv ≠ m.nodeMap 4 := h3 ▸ hne 3 4 (by decide) (by decide) (by decide)
  have hChildS :=
    two_children_eq hs.nt_distinct hs.green_notMem_nt hsubS (h2 ▸ h3 ▸ hE23) (h2 ▸ hE24) h34
  have hTopM : NodeTree.topId lm = some (m.nodeMap 5) :=
    (out_edges_of_nil_right hs.nt_distinct hs.green_notMem_nt hsubM _).mp (h3 ▸ hE35)
  have h1ne2 : m.nodeMap 1 ≠ s := h2 ▸ hne 1 2 (by decide) (by decide) (by decide)
  have h1ne3 : m.nodeMap 1 ≠ mv := h3 ▸ hne 1 3 (by decide) (by decide) (by decide)
  have h4ne2 : m.nodeMap 4 ≠ s := h2 ▸ hne 4 2 (by decide) (by decide) (by decide)
  have h4ne3 : m.nodeMap 4 ≠ mv := h3 ▸ hne 4 3 (by decide) (by decide) (by decide)
  have h5ne2 : m.nodeMap 5 ≠ s := h2 ▸ hne 5 2 (by decide) (by decide) (by decide)
  have h5ne3 : m.nodeMap 5 ≠ mv := h3 ▸ hne 5 3 (by decide) (by decide) (by decide)
  have ⟨hRoots, hNoRedN, hNoRedE⟩ := swap_roots_noRed hs hsm hvm hpo
    (redId := 6) (sId := 2) (mId := 3) (redEdgeId := 2)
    ⟨rNode 6 [] (.exact .red) true, by simp, rfl,
      by simp [Rule.mem_rhsNodeIds], h6⟩
    ⟨rNode 2 [.listVar "b"] (.exact .grey) false, by simp,
      rNode 2 [.listVar "b"] (.exact .grey) true, by simp, rfl, rfl, rfl, h2⟩
    ⟨rNode 3 [.listVar "c"] (.exact .grey) true, by simp,
      rNode 3 [.listVar "c"] (.exact .grey) false, by simp, rfl, rfl, rfl, rfl, h3⟩
    (fun uL huL h1 h2' h3' ↦ by
      simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2' | exact absurd rfl h3'
              | exact ⟨_, by simp, rfl, rfl, rfl⟩)
    (fun uR huR ↦ by
      simp only [ruleSwap5_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap5_lhsNodes, ruleSwap5_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    ⟨rEdge 2 6 2 .red, by simp, rfl, rfl⟩
    (fun eL heL ↦ by
      simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap5_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> rfl)
  set D : Finset (ℕ × ℕ) :=
    ((ruleSwap5.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  set A : Finset (ℕ × ℕ) :=
    (ruleSwap5.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hDeq : D = {(m.nodeMap 1, s), (s, mv), (s, m.nodeMap 4), (mv, m.nodeMap 5)} := by
    ext p; simp [D, h2, h3]
  have hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) := by
    rw [hDeq]; ext p
    simp only [A, ruleSwap5_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false, exists_eq_or_imp, exists_eq_left, Prod.map,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1ne2 h1ne3,
            Equiv.swap_apply_of_ne_of_ne h4ne2 h4ne3, Equiv.swap_apply_of_ne_of_ne h5ne2 h5ne3, h2,
              h3, eq_comm]
  have hRewire := finset_swap_rewire (E := bstEdgePairs g nt) (D := D) (s := s) (m := mv)
    (by
      rw [hDeq]; intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        first | exact h2 ▸ hE12 | exact h2 ▸ h3 ▸ hE23 | exact h2 ▸ hE24 | exact h3 ▸ hE35)
    (by
      intro p hp htouch
      rcases bst_swap_touch_mem hs.nt_distinct hs.green_notMem_nt hsubM hChildS
        (h2 ▸ hE12) (h2 ▸ h3 ▸ hE23) hp htouch with rfl | rfl | rfl | rfl | ⟨h1, htop⟩
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · rw [hTopM, Option.some.injEq] at htop
        have hpEq : p = (mv, m.nodeMap 5) := Prod.ext h1 htop.symm
        simp [hDeq, hpEq])
    (by simp [hDeq])
  exact swap_bstRewire_finish hpo hs hvm hsubS hsubM
    (fun uR huR ↦ by
      simp only [ruleSwap5_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap5_lhsNodes, ruleSwap5_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    (fun uL huL hnotR ↦ by
      simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h6 ▸ hs.phase_spec.2.2.2.1 | simp [Rule.mem_rhsNodeIds] at hnotR)
    (fun eL heL ↦ by
      simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap5_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap5_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun eR heR ↦ by
      simp only [ruleSwap5_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun eL heL ↦ by
      simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun eL heL hmk ↦ by
      simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl | rfl
      · exact hE12
      · cases hmk
      · exact hE23
      · exact hE24
      · exact hE35)
    (fun e₁ h₁ e₂ h₂ hsE htE ↦ by
      simp only [ruleSwap5_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first | rfl
              | exact absurd hsE (hne _ _ (by decide) (by decide) (by decide))
              | exact absurd htE (hne _ _ (by decide) (by decide) (by decide)))
    rfl rfl hAeq hRewire ⟨hNoRedN, hNoRedE⟩ hRoots

/-- Any application of `ruleSwap6` in `.saved s mv r` swaps `s` and `mv` in `nt` and enters
`.cursor s` while preserving `SearchDashedSpec`. -/
public theorem ruleSwap6_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    (hstep : RuleStep ruleSwap6 G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  rcases hstep with ⟨m, alloc, hvm, hpo⟩
  have ⟨h6, h2⟩ := saved_red_edge_match hs hvm (eL := rEdge 2 6 2 .red) (by simp) rfl
  have h3 : m.nodeMap 3 = mv :=
    hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
      (hvm.nodeRoot (rNode 3 [.listVar "c"] (.exact .grey) true) (by simp) rfl)
      (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) true) (by simp))
  have hdeg0 : G.outDeg mv = 0 := by simpa [h3] using hvm.cond
  have hlmNil : lm = .nil := nil_of_outDeg_eq_zero hs hsubM hdeg0
  subst hlmNil
  have hE12 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 1 1 2) (by simp) rfl
    (hvm.nodeMark (rNode 2 [.listVar "b"] (.exact .grey) false) (by simp))
  have hE23 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 3 2 3) (by simp) rfl
    (hvm.nodeMark (rNode 3 [.listVar "c"] (.exact .grey) true) (by simp))
  have hE24 := unmarked_lhsEdge_in_bst hs hvm (eL := rEdge 4 2 4) (by simp) rfl
    (hvm.nodeMark (rNode 4 [.listVar "d"] (.exact .grey) false) (by simp))
  have hne : ∀ i j, i ∈ ruleSwap6.lhsNodeIds → j ∈ ruleSwap6.lhsNodeIds → i ≠ j →
      m.nodeMap i ≠ m.nodeMap j := fun _ _ hi hj h ↦ validMatch_nodeMap_ne_of_id hvm hi hj h
  have h34 : mv ≠ m.nodeMap 4 := h3 ▸ hne 3 4 (by decide) (by decide) (by decide)
  have hChildS :=
    two_children_eq hs.nt_distinct hs.green_notMem_nt hsubS (h2 ▸ h3 ▸ hE23) (h2 ▸ hE24) h34
  have h1ne2 : m.nodeMap 1 ≠ s := h2 ▸ hne 1 2 (by decide) (by decide) (by decide)
  have h1ne3 : m.nodeMap 1 ≠ mv := h3 ▸ hne 1 3 (by decide) (by decide) (by decide)
  have h4ne2 : m.nodeMap 4 ≠ s := h2 ▸ hne 4 2 (by decide) (by decide) (by decide)
  have h4ne3 : m.nodeMap 4 ≠ mv := h3 ▸ hne 4 3 (by decide) (by decide) (by decide)
  have ⟨hRoots, hNoRedN, hNoRedE⟩ := swap_roots_noRed hs hsm hvm hpo
    (redId := 6) (sId := 2) (mId := 3) (redEdgeId := 2)
    ⟨rNode 6 [] (.exact .red) true, by simp, rfl,
      by simp [Rule.mem_rhsNodeIds], h6⟩
    ⟨rNode 2 [.listVar "b"] (.exact .grey) false, by simp,
      rNode 2 [.listVar "b"] (.exact .grey) true, by simp, rfl, rfl, rfl, h2⟩
    ⟨rNode 3 [.listVar "c"] (.exact .grey) true, by simp,
      rNode 3 [.listVar "c"] (.exact .grey) false, by simp, rfl, rfl, rfl, rfl, h3⟩
    (fun uL huL h1 h2' h3' ↦ by
      simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2' | exact absurd rfl h3'
              | exact ⟨_, by simp, rfl, rfl, rfl⟩)
    (fun uR huR ↦ by
      simp only [ruleSwap6_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap6_lhsNodes, ruleSwap6_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    ⟨rEdge 2 6 2 .red, by simp, rfl, rfl⟩
    (fun eL heL ↦ by
      simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap6_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl <;> rfl)
  set D : Finset (ℕ × ℕ) :=
    ((ruleSwap6.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  set A : Finset (ℕ × ℕ) :=
    (ruleSwap6.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hDeq : D = {(m.nodeMap 1, s), (s, mv), (s, m.nodeMap 4)} := by
    ext p; simp [D, h2, h3]
  have hAeq : A = D.image (Prod.map (Equiv.swap s mv) (Equiv.swap s mv)) := by
    rw [hDeq]; ext p
    simp only [A, ruleSwap6_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false, exists_eq_or_imp, exists_eq_left, Prod.map,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1ne2 h1ne3,
            Equiv.swap_apply_of_ne_of_ne h4ne2 h4ne3, h2, h3, eq_comm]
  have hRewire := finset_swap_rewire (E := bstEdgePairs g nt) (D := D) (s := s) (m := mv)
    (by
      rw [hDeq]; intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;>
        first | exact h2 ▸ hE12 | exact h2 ▸ h3 ▸ hE23 | exact h2 ▸ hE24)
    (by
      intro p hp htouch
      rcases bst_swap_touch_mem hs.nt_distinct hs.green_notMem_nt hsubM hChildS
        (h2 ▸ hE12) (h2 ▸ h3 ▸ hE23) hp htouch with rfl | rfl | rfl | rfl | ⟨_, htop⟩
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · simp [hDeq]
      · simp at htop)
    (by simp [hDeq])
  exact swap_bstRewire_finish hpo hs hvm hsubS hsubM
    (fun uR huR ↦ by
      simp only [ruleSwap6_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
      rcases huR with rfl | rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun uL huL uR huR hid ↦ by
      simp only [ruleSwap6_lhsNodes, ruleSwap6_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huL huR
      rcases huL with rfl | rfl | rfl | rfl | rfl <;>
      rcases huR with rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | simp at hid)
    (fun uL huL hnotR ↦ by
      simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
      rcases huL with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h6 ▸ hs.phase_spec.2.2.2.1 | simp [Rule.mem_rhsNodeIds] at hnotR)
    (fun eL heL ↦ by
      simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap6_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl <;> simp [Rule.mem_lhsEdgeIds])
    (fun eR heR ↦ by
      simp only [ruleSwap6_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun eR heR ↦ by
      simp only [ruleSwap6_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
      rcases heR with rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
    (fun eL heL ↦ by
      simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl <;> decide)
    (fun eL heL hmk ↦ by
      simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
      rcases heL with rfl | rfl | rfl | rfl
      · exact hE12
      · cases hmk
      · exact hE23
      · exact hE24)
    (fun e₁ h₁ e₂ h₂ hsE htE ↦ by
      simp only [ruleSwap6_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first | rfl
              | exact absurd hsE (hne _ _ (by decide) (by decide) (by decide))
              | exact absurd htE (hne _ _ (by decide) (by decide) (by decide)))
    rfl rfl hAeq hRewire ⟨hNoRedN, hNoRedE⟩ hRoots

/-! ### Combined Rule-Set Safety for Case 3 -/

/-- Universal safety of `{swap1, swap2, swap3, swap4}` in Case 3. -/
public theorem ruleSwap1234_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r)) (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    {rule : Rule} (hr : rule ∈ [ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4])
    (hstep : RuleStep rule G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ruleSwap1_step hs hsm hsubS hsubM hstep
  · exact ruleSwap2_step hs hsm hsubS hsubM hstep
  · exact ruleSwap3_step hs hsm hsubS hsubM hstep
  · exact ruleSwap4_step hs hsm hsubS hsubM hstep

/-- Universal safety of `{swap5, swap6}` in Case 3. -/
public theorem ruleSwap56_step {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r)) (hsm : s ≠ mv)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil))
    {rule : Rule} (hr : rule ∈ [ruleSwap5, ruleSwap6])
    (hstep : RuleStep rule G H) :
    GraphState H instIds ops idx g (NodeTree.swapNodes s ks mv km nt) (.cursor s) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ruleSwap5_step hs hsm hsubS hsubM hstep
  · exact ruleSwap6_step hs hsm hsubS hsubM hstep

end Papers.arxiv_2601_03897

end
