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


public import Papers.arxiv_2601_03897.RuleSteps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Deletion and Case 3 Traversal Rule Lemmas

This module proves applicability and `GraphState` transition specifications for `save_node`,
`go_left2`, `go_right2`, `delete_leaf`, and `delete_midl`, together with the shared BST edge
rewiring helper `GraphState.of_bstRewire` used by deletion and `swap1`–`swap6`.

## Main results

- `ruleSaveNode_spec`, `ruleGoLeft2_spec`, `ruleGoRight2_spec`.
- `GraphState.of_bstRewire`, `ruleDeleteLeaf_spec`, `ruleDeleteMidl_spec`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Rules 14–16: `save_node`, `go_left2`, `go_right2` (Case 3 Descent) -/

/-- Exact applicability and state transition of `ruleSaveNode` from `.cursor u`. -/
public theorem ruleSaveNode_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {nt : NodeTree} (hs : GraphState G instIds ops idx g nt (.cursor u)) :
    RuleApplicable ruleSaveNode G ∧
    (∀ H, RuleStep ruleSaveNode G H →
      ∃ r, GraphState H instIds ops idx g nt (.saved u u r) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem := hs.bst_nodes u hs.phase_spec.1
  constructor
  · let m : Match := ⟨{ Env.default with listVal := fun _ ↦ G.nodeLabel u }, fun _ ↦ u, fun _ ↦ 0⟩
    have hvm : ValidMatch ruleSaveNode G m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro v hv; simp only [ruleSaveNode_lhsNodes,
        List.mem_singleton] at hv; subst hv; exact huMem.1
      · intro a ha b hb _; simp only [ruleSaveNode_lhsNodes, List.mem_singleton] at ha hb
        subst ha; subst hb; rfl
      · intro v hv; simp only [ruleSaveNode_lhsNodes, List.mem_singleton] at hv; subst hv
        simp [m]
      · intro v hv; simp only [ruleSaveNode_lhsNodes,
        List.mem_singleton] at hv; subst hv; exact huMem.2.1
      · intro v hv _; simp only [ruleSaveNode_lhsNodes, List.mem_singleton] at hv; subst hv
        rw [hs.phase_spec.2.1]; simp [m]
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro v hv hnotR; simp only [ruleSaveNode_lhsNodes, List.mem_singleton] at hv; subst hv
        simp [Rule.mem_rhsNodeIds] at hnotR
    exact RuleApplicable.of_validMatch
      (wellFormed_repairedRules ruleSaveNode (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 1 [.listVar "x"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.listVar "x"] (.exact .grey) true) (by simp))
    let r := alloc.newNode 2
    let er := alloc.newEdge 1
    have hrSpec := hpo.created_node (rNode 2 [] (.exact .red) true) (by simp)
      (by simp [Rule.mem_lhsNodeIds])
    have heSpec := hpo.created_edge (rEdge 1 2 1 .red) (by simp)
      (by simp [Rule.mem_lhsEdgeIds])
    have hnodes : H.nodes = insert r G.nodes := by
      ext v; rw [hpo.nodes_eq]; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds, r]; tauto
    have hedges : H.edges = insert er G.edges := by
      ext e; rw [hpo.edges_eq]; simp [Rule.mem_lhsEdgeIds, er]; tauto
    have hpresN : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v := by
      intro v hv
      by_cases hv1 : v = u
      · subst hv1
        have hi := hpo.interface_node (rNode 1 [.listVar "x"] (.exact .grey) true)
          (by simp) (rNode 1 [.listVar "x"] (.exact .grey) true)
          (by simp) rfl
        rw [h1] at hi
        exact ⟨hi.1.trans (h1 ▸ hvm.nodeLabel (rNode 1 [.listVar "x"] (.exact .grey) true)
            (by simp)).symm,
          hi.2.1.trans (h1 ▸ hvm.nodeMark (rNode 1 [.listVar "x"] (.exact .grey) true)
            (by simp)).symm⟩
      · have hp := hpo.preserved_node v hv (fun z hz ↦ by
          simp only [ruleSaveNode_lhsNodes,
            List.mem_singleton] at hz; subst hz; rw [h1]; exact Ne.symm hv1)
        exact ⟨hp.1, hp.2.1⟩
    have hpresE : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
        H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e :=
      fun e he ↦ hpo.preserved_edge e he (fun re hre ↦ by simp at hre)
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt, u, r} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hvr : v = r
      · subst hvr
        have hrr : r ∈ H.roots := hrSpec.2.2.mpr rfl
        simp [hrr]
      · by_cases hvu : v = u
        · subst hvu
          have hi := (hpo.interface_node (rNode 1 [.listVar "x"] (.exact .grey) true)
            (by simp) (rNode 1 [.listVar "x"] (.exact .grey) true)
            (by simp) rfl).2.2
          simp only [h1, ↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hvG : v ∈ G.nodes
          · have hp := (hpo.preserved_node v hvG (fun z hz ↦ by
              simp only [ruleSaveNode_lhsNodes, List.mem_singleton] at hz; subst hz
              rw [h1]; exact Ne.symm hvu)).2.2
            rw [hp, hs.phase_spec.2.1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            tauto
          · constructor
            · intro h
              have hvH := H.roots_sub h
              rw [hnodes, Finset.mem_insert] at hvH
              exact absurd (hvH.resolve_left hvr) hvG
            · rintro (rfl | rfl | rfl | rfl)
              · exact absurd hs.green_mem.1 hvG
              · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
              · exact absurd rfl hvu
              · exact absurd rfl hvr
    refine ⟨r, ?_, ?_⟩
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
                · rw [hrSpec.2.1] at hmk; cases hmk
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
            · rw [hrSpec.2.1] at hmk; cases hmk
            · exact hs.green_unique v hvG ((hpresN v hvG).2.symm.trans hmk)
          nt_distinct := hs.nt_distinct
          green_notMem_nt := hs.green_notMem_nt
          bst_nodes := fun v hv ↦ by
            have hb := hs.bst_nodes v hv
            exact ⟨hnodes ▸ Finset.mem_insert_of_mem hb.1,
              (hpresN v hb.1).2.trans hb.2.1, (hpresN v hb.1).1.trans hb.2.2⟩
          no_blue_nodes := fun v hv hmk ↦ by
            rw [hnodes, Finset.mem_insert] at hv
            rcases hv with rfl | hvG
            · rw [hrSpec.2.1] at hmk; cases hmk
            · exact hs.no_blue_nodes v hvG ((hpresN v hvG).2.symm.trans hmk)
          edge_marks := fun e he ↦ by
            rw [hedges, Finset.mem_insert] at he
            rcases he with rfl | heG
            · exact Or.inr (Or.inr heSpec.2.2.2)
            · rw [(hpresE e heG).2.2.2]; exact hs.edge_marks e heG
          unmarked_mem := fun e he hmk ↦ by
            rw [hedges, Finset.mem_insert] at he
            rcases he with rfl | heG
            · rw [heSpec.2.2.2] at hmk; cases hmk
            · have hp := hpresE e heG
              have hu := hs.unmarked_mem e heG (hp.2.2.2.symm.trans hmk)
              exact ⟨hp.2.2.1.trans hu.1, hp.1.symm ▸ hp.2.1.symm ▸ hu.2⟩
          unmarked_unique := fun e₁ h₁ e₂ h₂ hm₁ hm₂ hsr htg ↦ by
            rw [hedges, Finset.mem_insert] at h₁ h₂
            rcases h₁ with rfl | h₁G
            · rw [heSpec.2.2.2] at hm₁; cases hm₁
            · rcases h₂ with rfl | h₂G
              · rw [heSpec.2.2.2] at hm₂; cases hm₂
              · have hp1 := hpresE e₁ h₁G; have hp2 := hpresE e₂ h₂G
                exact hs.unmarked_unique e₁ h₁G e₂ h₂G
                  (hp1.2.2.2.symm.trans hm₁) (hp2.2.2.2.symm.trans hm₂)
                  (hp1.1.symm.trans (hsr.trans hp2.1)) (hp1.2.1.symm.trans (htg.trans hp2.2.1))
          unmarked_complete := fun p hp ↦ by
            obtain ⟨e, he, hsr, htg, hmk, hlb⟩ := hs.unmarked_complete p hp
            have hpr := hpresE e he
            exact ⟨e, hedges ▸ Finset.mem_insert_of_mem he, hpr.1.trans hsr, hpr.2.1.trans htg,
              hpr.2.2.2.trans hmk, hpr.2.2.1.trans hlb⟩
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
            refine ⟨hs.phase_spec.1, hs.phase_spec.1,
              hnodes ▸ Finset.mem_insert_self _ _, hrSpec.2.1, hrSpec.1, ?_, ?_, hroots⟩
            · intro v hv hmk
              rw [hnodes, Finset.mem_insert] at hv
              rcases hv with rfl | hvG
              · rfl
              · exact absurd ((hpresN v hvG).2.symm.trans hmk) (hs.phase_spec.2.2.1 v hvG)
            · refine ⟨er, hedges ▸ Finset.mem_insert_self _ _,
                by simpa [Rule.mem_lhsNodeIds, r] using heSpec.1,
                by simpa [Rule.mem_lhsNodeIds, h1] using heSpec.2.1,
                heSpec.2.2.2, heSpec.2.2.1, ?_⟩
              intro e he hmk
              rw [hedges, Finset.mem_insert] at he
              rcases he with rfl | heG
              · rfl
              · exact absurd ((hpresE e heG).2.2.2.symm.trans hmk) (hs.phase_spec.2.2.2 e heG) }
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

/-- Shared helper for `ruleGoLeft2` and `ruleGoRight2` moving the grey cursor from `u` to a child
`v` in `.saved s u r`. -/
private theorem GraphState.of_saved_move {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s u v r : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s u r))
    (hvMem : v ∈ NodeTree.ids nt)
    (hnodes : H.nodes = G.nodes) (hedges : H.edges = G.edges)
    (hsrc : ∀ e ∈ G.edges, H.src e = G.src e) (htgt : ∀ e ∈ G.edges, H.tgt e = G.tgt e)
    (hnlbl : ∀ z ∈ G.nodes, H.nodeLabel z = G.nodeLabel z)
    (hnmk : ∀ z ∈ G.nodes, H.nodeMark z = G.nodeMark z)
    (helbl : ∀ e ∈ G.edges, H.edgeLabel e = G.edgeLabel e)
    (hemk : ∀ e ∈ G.edges, H.edgeMark e = G.edgeMark e)
    (hroots : H.roots = {g, instIds[idx]'hs.idx_lt, v, r}) :
    GraphState H instIds ops idx g nt (.saved s v r) ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  have hp := hs.phase_spec
  refine ⟨hs.of_sameGraph hs.idx_lt hnodes hedges hsrc htgt hnlbl hnmk helbl hemk ?_,
    fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
  refine ⟨hp.1, hvMem, hnodes ▸ hp.2.2.1, (hnmk r hp.2.2.1).trans hp.2.2.2.1,
    (hnlbl r hp.2.2.1).trans hp.2.2.2.2.1, ?_, ?_, hroots⟩
  · intro z hz hmk; have hzG : z ∈ G.nodes := hnodes ▸ hz
    exact hp.2.2.2.2.2.1 z hzG ((hnmk z hzG).symm.trans hmk)
  · obtain ⟨er, her, hsr, htg, hmk, hlb, huniq⟩ := hp.2.2.2.2.2.2.1
    refine ⟨er, hedges ▸ her, (hsrc er her).trans hsr, (htgt er her).trans htg,
      (hemk er her).trans hmk, (helbl er her).trans hlb, ?_⟩
    intro e he hmkE; have heG : e ∈ G.edges := hedges ▸ he
    exact huniq e heG ((hemk e heG).symm.trans hmkE)

private theorem validMatch_one_lhsEdge {r : Rule} {G : HostGraph} {m : Match}
    {re0 : RuleEdge} (hlhsE : r.lhsEdges = [re0])
    (hNodeMem : ∀ u ∈ r.lhsNodes, m.nodeMap u.id ∈ G.nodes)
    (hNodeInj : ∀ u ∈ r.lhsNodes, ∀ v ∈ r.lhsNodes, m.nodeMap u.id = m.nodeMap v.id → u.id = v.id)
    (hNodeLbl : ∀ u ∈ r.lhsNodes, G.nodeLabel (m.nodeMap u.id) = evalLabelExpr m.env u.label)
    (hNodeMk : ∀ u ∈ r.lhsNodes, u.mark.matches (G.nodeMark (m.nodeMap u.id)))
    (hNodeRt : ∀ u ∈ r.lhsNodes, u.rooted = true → m.nodeMap u.id ∈ G.roots)
    (hEdgeMem : m.edgeMap re0.id ∈ G.edges)
    (hEdgeSrc : G.src (m.edgeMap re0.id) = m.nodeMap re0.src)
    (hEdgeTgt : G.tgt (m.edgeMap re0.id) = m.nodeMap re0.tgt)
    (hEdgeLbl : G.edgeLabel (m.edgeMap re0.id) = evalLabelExpr m.env re0.label)
    (hEdgeMk : G.edgeMark (m.edgeMap re0.id) = re0.mark)
    (hDang : ∀ u ∈ r.lhsNodes, u.id ∉ r.rhsNodeIds →
      ∀ he ∈ G.edges, G.src he = m.nodeMap u.id ∨ G.tgt he = m.nodeMap u.id →
        ∃ re ∈ r.lhsEdges, m.edgeMap re.id = he)
    (hCond : evalCond G m.env m.nodeMap r.cond) : ValidMatch r G m :=
  ⟨hNodeMem, hNodeInj, hNodeLbl, hNodeMk, hNodeRt,
   fun re hre ↦ by rw [hlhsE, List.mem_singleton] at hre; subst hre; exact hEdgeMem,
   fun e1 h1 e2 h2 _ ↦ by rw [hlhsE, List.mem_singleton] at h1 h2; subst h1; subst h2; rfl,
   fun re hre ↦ by rw [hlhsE, List.mem_singleton] at hre; subst hre; exact hEdgeSrc,
   fun re hre ↦ by rw [hlhsE, List.mem_singleton] at hre; subst hre; exact hEdgeTgt,
   fun re hre ↦ by rw [hlhsE, List.mem_singleton] at hre; subst hre; exact hEdgeLbl,
   fun re hre ↦ by rw [hlhsE, List.mem_singleton] at hre; subst hre; exact hEdgeMk,
   hDang, hCond⟩

/-- Exact applicability and state transition of `ruleGoLeft2` in `.saved s u r`. -/
public theorem ruleGoLeft2_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s u r : ℕ} {a : ℤ} {nt l rr : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s u r))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l rr)) :
    (RuleApplicable ruleGoLeft2 G ↔ l ≠ .nil) ∧
    (∀ H, RuleStep ruleGoLeft2 G H →
      ∃ vl, NodeTree.topId l = some vl ∧
        GraphState H instIds ops idx g nt (.saved s vl r) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem := hs.bst_nodes u hs.phase_spec.2.1
  have huKey : NodeTree.keyAt u nt = some a := NodeTree.keyAt_of_subtreeAt_node hsub
  have huLbl : G.nodeLabel u = [.int a] := by simpa [huKey] using huMem.2.2
  have hMatchStep : ∀ m, ValidMatch ruleGoLeft2 G m →
      m.nodeMap 1 = u ∧ NodeTree.topId l = some (m.nodeMap 2) := by
    intro m hvm
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
        (hvm.nodeRoot (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp))
    have hl1 := hvm.nodeLabel (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
    have hl2 := hvm.nodeLabel (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp)
    rw [h1, huLbl] at hl1
    simp only [evalLabelExpr_cons, evalLabelExpr_nil, evalLabelItem_intVar,
      List.cons_append, List.nil_append, List.cons.injEq, Atom.int.injEq, and_true] at hl1 hl2
    have hcond : m.env.intVal "m" < m.env.intVal "n" := hvm.cond
    have heMem := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have heMk := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have heSrc : G.src (m.edgeMap 1) = u :=
      (hvm.edgeSrc (rEdge 1 1 2) (by simp)).trans h1
    have heTgt := hvm.edgeTgt (rEdge 1 1 2) (by simp)
    rcases hs.grey_child_edge_cases ho hsub heMem heSrc heMk with
      ⟨htopL, _, _, _⟩ | ⟨_, b, hkb, hgt⟩
    · exact ⟨h1, heTgt ▸ htopL⟩
    · exfalso
      have hv2Mem : m.nodeMap 2 ∈ NodeTree.ids nt := by
        rw [← heTgt]
        by_contra hnot
        rw [NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hnot)] at hkb
        cases hkb
      have hlbl2 : G.nodeLabel (m.nodeMap 2) = [.int b] := by
        rw [heTgt] at hkb
        simpa [hkb] using (hs.bst_nodes (m.nodeMap 2) hv2Mem).2.2
      rw [hlbl2] at hl2
      simp only [List.cons.injEq, Atom.int.injEq] at hl2
      omega
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩
      have htop := (hMatchStep m hvm).2
      intro hnil; rw [hnil] at htop; simp at htop
    · intro hlNe
      obtain ⟨vl, b, e, _, hvlMem, hvlNe, hvlKey, hba, he, hsrc, htgt, hmk, hlb⟩ :=
        hs.exists_left_child_edge ho hsub hlNe
      have hvlNode := hs.bst_nodes vl hvlMem
      have hvlLbl : G.nodeLabel vl = [.int b] := by simpa [hvlKey] using hvlNode.2.2
      let env : Env := { Env.default with intVal := fun x ↦ if x = "n" then a else b }
      let m : Match := ⟨env, fun id ↦ if id = 1 then u else vl, fun _ ↦ e⟩
      have hvm : ValidMatch ruleGoLeft2 G m := by
        refine validMatch_one_lhsEdge ruleGoLeft2_lhsEdges
          ?_ ?_ ?_ ?_ ?_ he hsrc htgt hlb hmk ?_ hba
        · intro v hv; simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> [exact huMem.1; exact hvlNode.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd heq.symm hvlNe
          · exact absurd heq hvlNe
          · rfl
        · intro v hv; simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · simpa [m, env] using huLbl
          · simpa [m, env] using hvlLbl
        · intro v hv; simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> [exact huMem.2.1; exact hvlNode.2.1]
        · intro v hv hrt; simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · rw [hs.phase_spec.2.2.2.2.2.2.2]; simp [m]
          · simp at hrt
        · intro v hv hnotR; simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleGoLeft2 (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, htopL⟩ := hMatchStep m hvm
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
          rcases huL with rfl | rfl
          · exact ⟨rNode 1 [.intVar "n"] (.exact .grey) false, by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 2 [.intVar "m"] (.exact .grey) true, by simp, rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleGoLeft2_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoLeft2_lhsEdges, List.mem_singleton] at heL; subst heL
          exact ⟨_, by simp, rfl, rfl, rfl, rfl, rfl⟩)
        (fun eR heR ↦ by
          simp only [ruleGoLeft2_rhsEdges, List.mem_singleton] at heR; subst heR
          simp [Rule.mem_lhsEdgeIds])
        (fun eL heL ↦ by
          simp only [ruleGoLeft2_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoLeft2_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
    have hvlMem : m.nodeMap 2 ∈ NodeTree.ids nt :=
      (NodeTree.subtreeAt_spec hsub).2.1
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (NodeTree.mem_ids_of_topId htopL)))
    have hne12 : u ≠ m.nodeMap 2 := fun h ↦ by
      have := hvm.nodeInj (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
        (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp) (h1.trans h)
      simp at this
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.2.1)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
      rw [h, huMem.2.1] at this; cases this
    have hru : r ≠ u := fun h ↦ by
      have := hs.phase_spec.2.2.2.1; rw [h, huMem.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt, m.nodeMap 2, r} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [.intVar "n"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "n"] (.exact .grey) false)
          (by simp) rfl).2.2
        simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        simp [h1, hi, Ne.symm hgu, Ne.symm hiu, Ne.symm hru, hne12]
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.intVar "m"] (.exact .grey) false)
            (by simp) (rNode 2 [.intVar "m"] (.exact .grey) true)
            (by simp) rfl).2.2
          simp only [↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hvG : v ∈ G.nodes
          · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
              simp only [ruleGoLeft2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
            rw [hp, hs.phase_spec.2.2.2.2.2.2.2]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rw [h1] at hv1; tauto
          · constructor
            · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
            · rintro (rfl | rfl | rfl | rfl)
              · exact absurd hs.green_mem.1 hvG
              · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
              · exact absurd (hs.bst_nodes _ hvlMem).1 hvG
              · exact absurd hs.phase_spec.2.2.1 hvG
    exact ⟨m.nodeMap 2, htopL,
      hs.of_saved_move hvlMem hnodes hedges hsrc htgt hnlbl hnmk helbl hemk hroots⟩

/-- Exact applicability and state transition of `ruleGoRight2` in `.saved s u r`. -/
public theorem ruleGoRight2_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s u r : ℕ} {a : ℤ} {nt l rr : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s u r))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l rr)) :
    (RuleApplicable ruleGoRight2 G ↔ rr ≠ .nil) ∧
    (∀ H, RuleStep ruleGoRight2 G H →
      ∃ vr, NodeTree.topId rr = some vr ∧
        GraphState H instIds ops idx g nt (.saved s vr r) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem := hs.bst_nodes u hs.phase_spec.2.1
  have huKey : NodeTree.keyAt u nt = some a := NodeTree.keyAt_of_subtreeAt_node hsub
  have huLbl : G.nodeLabel u = [.int a] := by simpa [huKey] using huMem.2.2
  have hMatchStep : ∀ m, ValidMatch ruleGoRight2 G m →
      m.nodeMap 1 = u ∧ NodeTree.topId rr = some (m.nodeMap 2) := by
    intro m hvm
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inr ⟨s, r, rfl⟩)
        (hvm.nodeRoot (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp))
    have hl1 := hvm.nodeLabel (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
    have hl2 := hvm.nodeLabel (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp)
    rw [h1, huLbl] at hl1
    simp only [evalLabelExpr_cons, evalLabelExpr_nil, evalLabelItem_intVar,
      List.cons_append, List.nil_append, List.cons.injEq, Atom.int.injEq, and_true] at hl1 hl2
    have hcond : m.env.intVal "m" > m.env.intVal "n" := hvm.cond
    have heMem := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have heMk := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have heSrc : G.src (m.edgeMap 1) = u :=
      (hvm.edgeSrc (rEdge 1 1 2) (by simp)).trans h1
    have heTgt := hvm.edgeTgt (rEdge 1 1 2) (by simp)
    rcases hs.grey_child_edge_cases ho hsub heMem heSrc heMk with
      ⟨_, b, hkb, hlt⟩ | ⟨htopR, _, _, _⟩
    · exfalso
      have hv2Mem : m.nodeMap 2 ∈ NodeTree.ids nt := by
        rw [← heTgt]
        by_contra hnot
        rw [NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hnot)] at hkb
        cases hkb
      have hlbl2 : G.nodeLabel (m.nodeMap 2) = [.int b] := by
        rw [heTgt] at hkb
        simpa [hkb] using (hs.bst_nodes (m.nodeMap 2) hv2Mem).2.2
      rw [hlbl2] at hl2
      simp only [List.cons.injEq, Atom.int.injEq] at hl2
      omega
    · exact ⟨h1, heTgt ▸ htopR⟩
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩
      have htop := (hMatchStep m hvm).2
      intro hnil; rw [hnil] at htop; simp at htop
    · intro hrNe
      obtain ⟨vr, b, e, _, hvrMem, hvrNe, hvrKey, hab, he, hsrc, htgt, hmk, hlb⟩ :=
        hs.exists_right_child_edge ho hsub hrNe
      have hvrNode := hs.bst_nodes vr hvrMem
      have hvrLbl : G.nodeLabel vr = [.int b] := by simpa [hvrKey] using hvrNode.2.2
      let env : Env := { Env.default with intVal := fun x ↦ if x = "n" then a else b }
      let m : Match := ⟨env, fun id ↦ if id = 1 then u else vr, fun _ ↦ e⟩
      have hvm : ValidMatch ruleGoRight2 G m := by
        refine validMatch_one_lhsEdge ruleGoRight2_lhsEdges
          ?_ ?_ ?_ ?_ ?_ he hsrc htgt hlb hmk ?_ hab
        · intro v hv; simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> [exact huMem.1; exact hvrNode.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd heq.symm hvrNe
          · exact absurd heq hvrNe
          · rfl
        · intro v hv; simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · simpa [m, env] using huLbl
          · simpa [m, env] using hvrLbl
        · intro v hv; simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> [exact huMem.2.1; exact hvrNode.2.1]
        · intro v hv hrt; simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · rw [hs.phase_spec.2.2.2.2.2.2.2]; simp [m]
          · simp at hrt
        · intro v hv hnotR
          simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleGoRight2 (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, htopR⟩ := hMatchStep m hvm
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
          rcases huL with rfl | rfl
          · exact ⟨rNode 1 [.intVar "n"] (.exact .grey) false,
              by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 2 [.intVar "m"] (.exact .grey) true,
              by simp, rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleGoRight2_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoRight2_lhsEdges, List.mem_singleton] at heL; subst heL
          exact ⟨_, by simp, rfl, rfl, rfl, rfl, rfl⟩)
        (fun eR heR ↦ by
          simp only [ruleGoRight2_rhsEdges, List.mem_singleton] at heR; subst heR
          simp [Rule.mem_lhsEdgeIds])
        (fun eL heL ↦ by
          simp only [ruleGoRight2_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoRight2_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
    have hvrMem : m.nodeMap 2 ∈ NodeTree.ids nt :=
      (NodeTree.subtreeAt_spec hsub).2.1
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (NodeTree.mem_ids_of_topId htopR)))
    have hne12 : u ≠ m.nodeMap 2 := fun h ↦ by
      have := hvm.nodeInj (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
        (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp) (h1.trans h)
      simp at this
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.2.1)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
      rw [h, huMem.2.1] at this; cases this
    have hru : r ≠ u := fun h ↦ by
      have := hs.phase_spec.2.2.2.1; rw [h, huMem.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt, m.nodeMap 2, r} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [.intVar "n"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "n"] (.exact .grey) false)
          (by simp) rfl).2.2
        simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        simp [h1, hi, Ne.symm hgu, Ne.symm hiu, Ne.symm hru, hne12]
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.intVar "m"] (.exact .grey) false)
            (by simp) (rNode 2 [.intVar "m"] (.exact .grey) true)
            (by simp) rfl).2.2
          simp only [↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hvG : v ∈ G.nodes
          · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
              simp only [ruleGoRight2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
            rw [hp, hs.phase_spec.2.2.2.2.2.2.2]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rw [h1] at hv1; tauto
          · constructor
            · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
            · rintro (rfl | rfl | rfl | rfl)
              · exact absurd hs.green_mem.1 hvG
              · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
              · exact absurd (hs.bst_nodes _ hvrMem).1 hvG
              · exact absurd hs.phase_spec.2.2.1 hvG
    exact ⟨m.nodeMap 2, htopR,
      hs.of_saved_move hvrMem hnodes hedges hsrc htgt hnlbl hnmk helbl hemk hroots⟩

/-! ### Shared Master Rewiring Theorem for Deletion and `swap1`–`swap6` -/

/-- Master pushout preservation theorem for rules that delete at most the red marker node, create
no nodes, preserve labels and marks on all interface nodes, delete all LHS edges (none dashed),
and create fresh unmarked unlabelled RHS edges whose endpoint pairs rewire `bstEdgePairs g nt`
into `bstEdgePairs g nt'` (covering `delete_leaf`, `delete_midl`, and all six `swap1`–`swap6`). -/
public theorem PushoutResult.of_bstRewire {r : Rule} {G H : HostGraph} {m : Match}
    {alloc : FreshAlloc r G} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt nt' : NodeTree} {phase phase' : Phase}
    (hs : GraphState G instIds ops idx g nt phase)
    (hvm : ValidMatch r G m) (hpo : PushoutResult r G H m alloc)
    (hNoNewNode : ∀ uR ∈ r.rhsNodes, uR.id ∈ r.lhsNodeIds)
    (hIfacePres : ∀ uL ∈ r.lhsNodes, ∀ uR ∈ r.rhsNodes, uL.id = uR.id →
      uR.label = uL.label ∧ uR.mark = uL.mark)
    (hDelOnlyRed : ∀ uL ∈ r.lhsNodes, uL.id ∉ r.rhsNodeIds →
      G.nodeMark (m.nodeMap uL.id) = .red)
    (hLhsEdgeDel : ∀ eL ∈ r.lhsEdges, eL.id ∉ r.rhsEdgeIds)
    (hRhsEdgeNew : ∀ eR ∈ r.rhsEdges, eR.id ∉ r.lhsEdgeIds)
    (hRhsEdgeUnm : ∀ eR ∈ r.rhsEdges, eR.mark = .none ∧ eR.label = [])
    (hRhsEndLhs : ∀ eR ∈ r.rhsEdges, eR.src ∈ r.lhsNodeIds ∧ eR.tgt ∈ r.lhsNodeIds)
    (hLhsEdgeNoDash : ∀ eL ∈ r.lhsEdges, eL.mark ≠ .dashed)
    (hLhsUnmBst : ∀ eL ∈ r.lhsEdges, eL.mark = .none →
      (m.nodeMap eL.src, m.nodeMap eL.tgt) ∈ bstEdgePairs g nt)
    (hAddInj : ∀ e₁ ∈ r.rhsEdges, ∀ e₂ ∈ r.rhsEdges,
      m.nodeMap e₁.src = m.nodeMap e₂.src → m.nodeMap e₁.tgt = m.nodeMap e₂.tgt → e₁ = e₂)
    (hnd' : NodeTree.IdsDistinct nt')
    (hsubIds : NodeTree.ids nt' ⊆ NodeTree.ids nt)
    (hkey' : ∀ v ∈ NodeTree.ids nt', NodeTree.keyAt v nt' = NodeTree.keyAt v nt)
    (hBstEq :
      (bstEdgePairs g nt \
        ((r.lhsEdges.filter (fun e ↦ e.mark == .none)).map
          (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset) ∪
      (r.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset =
      bstEdgePairs g nt')
    (hAddDisjSurv : Disjoint
      (r.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
      (bstEdgePairs g nt \
        ((r.lhsEdges.filter (fun e ↦ e.mark == .none)).map
          (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset))
    (hNoRedH : (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧ (∀ e ∈ H.edges, H.edgeMark e ≠ .red))
    (hphase' : match phase' with
      | .quiescent => H.roots = {g, instIds[idx]'hs.idx_lt}
      | .cursor u => u ∈ NodeTree.ids nt' ∧ H.roots = {g, instIds[idx]'hs.idx_lt, u}
      | .saved _ _ _ => False) :
    GraphState H instIds ops idx g nt' phase' ∧
    (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
      SearchDashedSpec H instIds ops processed hLen) := by
  let delPairs : Finset (ℕ × ℕ) :=
    ((r.lhsEdges.filter (fun e ↦ e.mark == .none)).map
      (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  let addPairs : Finset (ℕ × ℕ) :=
    (r.rhsEdges.map (fun e ↦ (m.nodeMap e.src, m.nodeMap e.tgt))).toFinset
  have hNodeSub : ∀ v ∈ H.nodes, v ∈ G.nodes ∧
      H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v := by
    intro v hv
    rw [hpo.nodes_eq] at hv
    rcases hv with ⟨hvG, hnotDel⟩ | ⟨uR, huR, hnotL, _⟩
    · refine ⟨hvG, ?_⟩
      by_cases hhit : ∃ uL ∈ r.lhsNodes, m.nodeMap uL.id = v
      · rcases hhit with ⟨uL, huL, rfl⟩
        have hinR : uL.id ∈ r.rhsNodeIds := by
          by_contra hnr; exact hnotDel uL huL hnr rfl
        rcases List.mem_map.mp hinR with ⟨uR, huR, hid⟩
        have ⟨hlbl, hmk⟩ := hIfacePres uL huL uR huR hid.symm
        have hi := hpo.interface_node uL huL uR huR hid.symm
        refine ⟨hi.1.trans (hlbl ▸ (hvm.nodeLabel uL huL).symm), hi.2.1.trans ?_⟩
        rw [hmk]
        have hmatch := hvm.nodeMark uL huL
        cases hpat : uL.mark with
        | any => rfl
        | exact mk => rw [hpat] at hmatch; simpa using hmatch.symm
      · push Not at hhit
        have hp := hpo.preserved_node v hvG hhit
        exact ⟨hp.1, hp.2.1⟩
    · exact absurd (hNoNewNode uR huR) hnotL
  have hNonRedSurv : ∀ v ∈ G.nodes, G.nodeMark v ≠ .red → v ∈ H.nodes := by
    intro v hv hnr
    rw [hpo.nodes_eq]
    left
    refine ⟨hv, fun uL huL hnotR heq ↦ ?_⟩
    exact hnr (heq ▸ hDelOnlyRed uL huL hnotR)
  have hEdgeChar : ∀ e, e ∈ H.edges ↔
      (e ∈ G.edges ∧ ∀ eL ∈ r.lhsEdges, m.edgeMap eL.id ≠ e) ∨
      (∃ eR ∈ r.rhsEdges, e = alloc.newEdge eR.id) := by
    intro e
    rw [hpo.edges_eq]
    constructor
    · rintro (⟨he, hnd⟩ | ⟨eR, heR, _, rfl⟩)
      · exact Or.inl ⟨he, fun eL heL ↦ hnd eL heL (hLhsEdgeDel eL heL)⟩
      · exact Or.inr ⟨eR, heR, rfl⟩
    · rintro (⟨he, hnd⟩ | ⟨eR, heR, rfl⟩)
      · exact Or.inl ⟨he, fun eL heL _ ↦ hnd eL heL⟩
      · exact Or.inr ⟨eR, heR, hRhsEdgeNew eR heR, rfl⟩
  have hNewEdgeSpec : ∀ eR ∈ r.rhsEdges,
      let e := alloc.newEdge eR.id
      H.src e = m.nodeMap eR.src ∧ H.tgt e = m.nodeMap eR.tgt ∧
      H.edgeLabel e = [] ∧ H.edgeMark e = .none := by
    intro eR heR
    have hc := hpo.created_edge eR heR (hRhsEdgeNew eR heR)
    have ⟨hmk, hlb⟩ := hRhsEdgeUnm eR heR
    have ⟨hsrcL, htgtL⟩ := hRhsEndLhs eR heR
    refine ⟨by simpa [hsrcL] using hc.1, by simpa [htgtL] using hc.2.1,
      by simpa [hlb] using hc.2.2.1, hc.2.2.2.trans hmk⟩
  have hAddNotList : ∀ p ∈ addPairs, p ∉ listEdgePairs instIds := by
    intro p hp hli
    have hpBst : p ∈ bstEdgePairs g nt' := by
      rw [← hBstEq]; exact Finset.mem_union_right _ hp
    have htNt : p.2 ∈ NodeTree.ids nt := hsubIds (mem_bstEdgePairs_endpoints hpBst).2
    have h1 := (hs.bst_nodes p.2 htNt).2.1
    have h2 := (hs.inst.mem_nodes p.2 (mem_of_mem_listEdgePairs hli).2).2
    rw [h1] at h2; cases h2
  have hOldUnmSurv : ∀ e ∈ G.edges, (∀ eL ∈ r.lhsEdges, m.edgeMap eL.id ≠ e) →
      G.edgeMark e = .none → (G.src e, G.tgt e) ∉ delPairs := by
    intro e he hnotDel hmk hmem
    simp only [delPairs, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
    rcases hmem with ⟨eL, ⟨heL, heLmk⟩, heq⟩
    have hpeq := Prod.mk.inj heq
    have huniq := hs.unmarked_unique (m.edgeMap eL.id) (hvm.edgeMem eL heL) e he
      ((hvm.edgeMark eL heL).trans heLmk) hmk
      ((hvm.edgeSrc eL heL).trans hpeq.1) ((hvm.edgeTgt eL heL).trans hpeq.2)
    exact hnotDel eL heL huniq
  constructor
  · refine
      { inst :=
          { nodup := hs.inst.nodup
            len_eq := hs.inst.len_eq
            nonempty := hs.inst.nonempty
            mem_nodes := fun v hv ↦ by
              have hm := hs.inst.mem_nodes v hv
              have hvH := hNonRedSurv v hm.1 (by rw [hm.2]; decide)
              exact ⟨hvH, (hNodeSub v hvH).2.2.trans hm.2⟩
            only_none := fun v hv hmk ↦ by
              have ⟨hvG, _, hmkG⟩ := hNodeSub v hv
              exact hs.inst.only_none v hvG (hmkG.symm.trans hmk)
            labels := fun i hi ↦ by
              have hm := hs.inst.mem_nodes _ (List.getElem_mem (hs.inst.len_eq.symm ▸ hi))
              have hvH := hNonRedSurv _ hm.1 (by rw [hm.2]; decide)
              exact (hNodeSub _ hvH).2.1.trans (hs.inst.labels i hi) }
        idx_lt := hs.idx_lt
        green_mem := by
          have hgH := hNonRedSurv g hs.green_mem.1 (by rw [hs.green_mem.2.1]; decide)
          exact ⟨hgH, (hNodeSub g hgH).2.2.trans hs.green_mem.2.1,
            (hNodeSub g hgH).2.1.trans hs.green_mem.2.2⟩
        green_unique := fun v hv hmk ↦ by
          have ⟨hvG, _, hmkG⟩ := hNodeSub v hv
          exact hs.green_unique v hvG (hmkG.symm.trans hmk)
        nt_distinct := hnd'
        green_notMem_nt := fun h ↦ hs.green_notMem_nt (hsubIds h)
        bst_nodes := fun v hv ↦ by
          have hb := hs.bst_nodes v (hsubIds hv)
          have hvH := hNonRedSurv v hb.1 (by rw [hb.2.1]; decide)
          exact ⟨hvH, (hNodeSub v hvH).2.2.trans hb.2.1,
            (hNodeSub v hvH).2.1.trans (by rw [hkey' v hv]; exact hb.2.2)⟩
        no_blue_nodes := fun v hv hmk ↦ by
          have ⟨hvG, _, hmkG⟩ := hNodeSub v hv
          exact hs.no_blue_nodes v hvG (hmkG.symm.trans hmk)
        edge_marks := fun e he ↦ by
          rcases (hEdgeChar e).mp he with ⟨heG, hnd⟩ | ⟨eR, heR, rfl⟩
          · rw [(hpo.preserved_edge e heG hnd).2.2.2]; exact hs.edge_marks e heG
          · exact Or.inl (hNewEdgeSpec eR heR).2.2.2
        unmarked_mem := fun e he hmk ↦ by
          rcases (hEdgeChar e).mp he with ⟨heG, hnd⟩ | ⟨eR, heR, rfl⟩
          · have hp := hpo.preserved_edge e heG hnd
            have hmkG : G.edgeMark e = .none := hp.2.2.2.symm.trans hmk
            have hu := hs.unmarked_mem e heG hmkG
            refine ⟨hp.2.2.1.trans hu.1, ?_⟩
            rw [hp.1, hp.2.1]
            rcases Finset.mem_union.mp hu.2 with hli | hbst
            · exact Finset.mem_union_left _ hli
            · apply Finset.mem_union_right
              rw [← hBstEq]
              exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨hbst, hOldUnmSurv e heG hnd hmkG⟩)
          · have hsR := hNewEdgeSpec eR heR
            refine ⟨hsR.2.2.1, Finset.mem_union_right _ ?_⟩
            rw [← hBstEq, hsR.1, hsR.2.1]
            exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨eR, heR, rfl⟩))
        unmarked_unique := fun e₁ h₁ e₂ h₂ hm₁ hm₂ hsr htg ↦ by
          rcases (hEdgeChar e₁).mp h₁ with ⟨h₁G, hnd₁⟩ | ⟨eR₁, heR₁, rfl⟩ <;>
          rcases (hEdgeChar e₂).mp h₂ with ⟨h₂G, hnd₂⟩ | ⟨eR₂, heR₂, rfl⟩
          · have hp1 := hpo.preserved_edge e₁ h₁G hnd₁
            have hp2 := hpo.preserved_edge e₂ h₂G hnd₂
            exact hs.unmarked_unique e₁ h₁G e₂ h₂G
              (hp1.2.2.2.symm.trans hm₁) (hp2.2.2.2.symm.trans hm₂)
              (hp1.1.symm.trans (hsr.trans hp2.1)) (hp1.2.1.symm.trans (htg.trans hp2.2.1))
          · exfalso
            have hp1 := hpo.preserved_edge e₁ h₁G hnd₁
            have hs2 := hNewEdgeSpec eR₂ heR₂
            have hmk1 : G.edgeMark e₁ = .none := hp1.2.2.2.symm.trans hm₁
            have hu1 := (hs.unmarked_mem e₁ h₁G hmk1).2
            have hpAdd : (G.src e₁, G.tgt e₁) ∈ addPairs := by
              rw [← hp1.1, ← hp1.2.1, hsr, htg, hs2.1, hs2.2.1]
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨eR₂, heR₂, rfl⟩)
            rcases Finset.mem_union.mp hu1 with hli | hbst
            · exact hAddNotList _ hpAdd hli
            · exact Finset.disjoint_left.mp hAddDisjSurv hpAdd
                (Finset.mem_sdiff.mpr ⟨hbst, hOldUnmSurv e₁ h₁G hnd₁ hmk1⟩)
          · exfalso
            have hp2 := hpo.preserved_edge e₂ h₂G hnd₂
            have hs1 := hNewEdgeSpec eR₁ heR₁
            have hmk2 : G.edgeMark e₂ = .none := hp2.2.2.2.symm.trans hm₂
            have hu2 := (hs.unmarked_mem e₂ h₂G hmk2).2
            have hpAdd : (G.src e₂, G.tgt e₂) ∈ addPairs := by
              rw [← hp2.1, ← hp2.2.1, ← hsr, ← htg, hs1.1, hs1.2.1]
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨eR₁, heR₁, rfl⟩)
            rcases Finset.mem_union.mp hu2 with hli | hbst
            · exact hAddNotList _ hpAdd hli
            · exact Finset.disjoint_left.mp hAddDisjSurv hpAdd
                (Finset.mem_sdiff.mpr ⟨hbst, hOldUnmSurv e₂ h₂G hnd₂ hmk2⟩)
          · have hs1 := hNewEdgeSpec eR₁ heR₁
            have hs2 := hNewEdgeSpec eR₂ heR₂
            have heq := hAddInj eR₁ heR₁ eR₂ heR₂
              (hs1.1.symm.trans (hsr.trans hs2.1)) (hs1.2.1.symm.trans (htg.trans hs2.2.1))
            rw [heq]
        unmarked_complete := fun p hp ↦ by
          rcases Finset.mem_union.mp hp with hli | hbst'
          · obtain ⟨e, he, hsr, htg, hmk, hlb⟩ :=
              hs.unmarked_complete p (Finset.mem_union_left _ hli)
            have hnd : ∀ eL ∈ r.lhsEdges, m.edgeMap eL.id ≠ e := by
              intro eL heL heq
              have heLmk : eL.mark = .none := (hvm.edgeMark eL heL).symm.trans (heq ▸ hmk)
              have hbst := hLhsUnmBst eL heL heLmk
              rw [← hvm.edgeSrc eL heL, ← hvm.edgeTgt eL heL, heq, hsr, htg] at hbst
              have h1 := (hs.bst_nodes p.2 (mem_bstEdgePairs_endpoints hbst).2).2.1
              have h2 := (hs.inst.mem_nodes p.2 (mem_of_mem_listEdgePairs hli).2).2
              rw [h1] at h2; cases h2
            have hpE := hpo.preserved_edge e he hnd
            exact ⟨e, (hEdgeChar e).mpr (Or.inl ⟨he, hnd⟩), hpE.1.trans hsr, hpE.2.1.trans htg,
              hpE.2.2.2.trans hmk, hpE.2.2.1.trans hlb⟩
          · rw [← hBstEq] at hbst'
            rcases Finset.mem_union.mp hbst' with hsurv | hadd
            · obtain ⟨hbst, hnotDel⟩ := Finset.mem_sdiff.mp hsurv
              obtain ⟨e, he, hsr, htg, hmk, hlb⟩ :=
                hs.unmarked_complete p (Finset.mem_union_right _ hbst)
              have hnd : ∀ eL ∈ r.lhsEdges, m.edgeMap eL.id ≠ e := by
                intro eL heL heq
                have heLmk : eL.mark = .none := (hvm.edgeMark eL heL).symm.trans (heq ▸ hmk)
                apply hnotDel
                simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
                refine ⟨eL, ⟨heL, heLmk⟩, ?_⟩
                rw [← hvm.edgeSrc eL heL, ← hvm.edgeTgt eL heL, heq, hsr, htg]
              have hpE := hpo.preserved_edge e he hnd
              exact ⟨e, (hEdgeChar e).mpr (Or.inl ⟨he, hnd⟩), hpE.1.trans hsr, hpE.2.1.trans htg,
                hpE.2.2.2.trans hmk, hpE.2.2.1.trans hlb⟩
            · simp only [List.mem_toFinset, List.mem_map] at hadd
              rcases hadd with ⟨eR, heR, hpeq⟩
              have hsR := hNewEdgeSpec eR heR
              exact ⟨alloc.newEdge eR.id, (hEdgeChar _).mpr (Or.inr ⟨eR, heR, rfl⟩),
                hsR.1.trans (congrArg Prod.fst hpeq), hsR.2.1.trans (congrArg Prod.snd hpeq),
                hsR.2.2.2, hsR.2.2.1⟩
        dashed_spec := fun e he hmk ↦ by
          rcases (hEdgeChar e).mp he with ⟨heG, hnd⟩ | ⟨eR, heR, rfl⟩
          · have hp := hpo.preserved_edge e heG hnd
            have hd := hs.dashed_spec e heG (hp.2.2.2.symm.trans hmk)
            have htH := hNonRedSurv _ hd.2.2.1 (by rw [hd.2.2.2]; decide)
            refine ⟨hp.2.2.1.trans hd.1, hp.1.symm ▸ hd.2.1, hp.2.1.symm ▸ htH, ?_⟩
            rw [hp.2.1, (hNodeSub _ htH).2.2]; exact hd.2.2.2
          · rw [(hNewEdgeSpec eR heR).2.2.2] at hmk; cases hmk
        phase_spec := by
          cases phase' with
          | quiescent => exact ⟨hphase', hNoRedH.1, hNoRedH.2⟩
          | cursor u => exact ⟨hphase'.1, hphase'.2, hNoRedH.1, hNoRedH.2⟩
          | saved _ _ _ => exact hphase'.elim }
  · intro processed hLen hsd
    apply hsd.preserve
    · intro e he hmk
      have hnd : ∀ eL ∈ r.lhsEdges, m.edgeMap eL.id ≠ e := fun eL heL heq ↦
        hLhsEdgeNoDash eL heL ((hvm.edgeMark eL heL).symm.trans (heq ▸ hmk))
      have hp := hpo.preserved_edge e he hnd
      have hd := hs.dashed_spec e he hmk
      have htH := hNonRedSurv _ hd.2.2.1 (by rw [hd.2.2.2]; decide)
      refine ⟨(hEdgeChar e).mpr (Or.inl ⟨he, hnd⟩), hp.1, hp.2.1, hp.2.2.2.trans hmk,
        hp.2.1.symm ▸ htH, ?_, ?_⟩
      · rw [hp.2.1]; exact (hNodeSub _ htH).2.2
      · rw [hp.2.1]; exact (hNodeSub _ htH).2.1
    · intro e he hmk
      rcases (hEdgeChar e).mp he with ⟨heG, hnd⟩ | ⟨eR, heR, rfl⟩
      · have hp := hpo.preserved_edge e heG hnd
        exact ⟨heG, hp.1.symm, hp.2.2.2.symm.trans hmk⟩
      · rw [(hNewEdgeSpec eR heR).2.2.2] at hmk; cases hmk

/-! ### Rules 17–18: `delete_leaf` (Case 1) and `delete_midl` (Case 2) -/

/-- Exact applicability and state transition of `ruleDeleteLeaf` in `.cursor u`. -/
public theorem ruleDeleteLeaf_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt l r : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r)) :
    (RuleApplicable ruleDeleteLeaf G ↔ l = .nil ∧ r = .nil) ∧
    (∀ H, RuleStep ruleDeleteLeaf G H →
      l = .nil ∧ r = .nil ∧
      GraphState H instIds ops idx g (NodeTree.removeNode u nt) .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem : u ∈ NodeTree.ids nt := hs.phase_spec.1
  have huNode := hs.bst_nodes u huMem
  have hout := hs.outDeg_of_subtreeAt hsub
  have houtZero : G.outDeg u = 0 ↔ l = .nil ∧ r = .nil := by
    rw [hout]; cases l <;> cases r <;> simp
  have hMatchPar : ∀ m, ValidMatch ruleDeleteLeaf G m →
      m.nodeMap 2 = u ∧ (m.nodeMap 1, u) ∈ bstEdgePairs g nt ∧ l = .nil ∧ r = .nil := by
    intro m hvm
    have h2 : m.nodeMap 2 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 2 [.listVar "y"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 2 [.listVar "y"] (.exact .grey) true) (by simp))
    have hdeg0 : G.outDeg u = 0 := by simpa [h2] using hvm.cond
    have hlr := houtZero.mp hdeg0
    have heMem := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have heMk := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have heSrc := hvm.edgeSrc (rEdge 1 1 2) (by simp)
    have heTgt : G.tgt (m.edgeMap 1) = u :=
      (hvm.edgeTgt (rEdge 1 1 2) (by simp)).trans h2
    have hpair := (hs.unmarked_mem _ heMem heMk).2
    have hnotList : (G.src (m.edgeMap 1), G.tgt (m.edgeMap 1)) ∉ listEdgePairs instIds := by
      intro hli
      have := (hs.inst.mem_nodes _ (mem_of_mem_listEdgePairs hli).2).2
      rw [heTgt, huNode.2.1] at this; cases this
    have hbst : (m.nodeMap 1, u) ∈ bstEdgePairs g nt := by
      rw [← heSrc, ← heTgt]; exact (Finset.mem_union.mp hpair).resolve_left hnotList
    exact ⟨h2, hbst, hlr.1, hlr.2⟩
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩; exact (hMatchPar m hvm).2.2
    · rintro ⟨rfl, rfl⟩
      obtain ⟨p, hpar⟩ := bstEdgePairs_exists_parent (g := g) huMem
      obtain ⟨e, he, hsrc, htgt, hmk, hlb⟩ :=
        hs.unmarked_complete (p, u) (Finset.mem_union_right _ hpar)
      dsimp only at hsrc htgt
      have hpMem : p ∈ G.nodes := hsrc ▸ G.src_mem e he
      have hpu : p ≠ u := by
        rcases (mem_bstEdgePairs_endpoints hpar).1 with rfl | hpNt
        · exact fun h ↦ hs.green_notMem_nt (h ▸ huMem)
        · intro h; subst h
          have hlt := NodeTree.subHeight_lt_of_internalEdge hs.nt_distinct (by
            cases nt with
            | nil => simp at hpar
            | node q tl tr =>
              simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hpar
              exact hpar.resolve_left (fun h' ↦ hs.green_notMem_nt (h'.1 ▸ huMem)))
          omega
      let env : Env :=
        { Env.default with
          listVal := fun s ↦ if s = "x" then G.nodeLabel p else G.nodeLabel u }
      let m : Match := ⟨env, fun id ↦ if id = 1 then p else u, fun _ ↦ e⟩
      have hvm : ValidMatch ruleDeleteLeaf G m := by
        refine validMatch_one_lhsEdge ruleDeleteLeaf_lhsEdges
          ?_ ?_ ?_ ?_ ?_ he hsrc htgt hlb hmk ?_ (by simpa [m] using houtZero.mpr ⟨rfl, rfl⟩)
        · intro v hv; simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> [exact hpMem; exact huNode.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd heq hpu
          · exact absurd heq.symm hpu
          · rfl
        · intro v hv; simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl <;> simp [m, env]
        · intro v hv; simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · trivial
          · exact huNode.2.1
        · intro v hv hrt
          simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · simp at hrt
          · rw [hs.phase_spec.2.1]; simp [m]
        · intro v hv hnotR
          simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleDeleteLeaf (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h2, hpar, rfl, rfl⟩ := hMatchPar m hvm
    have hremIds := NodeTree.ids_removeNode hs.nt_distinct hsub (Or.inl rfl)
    have hremEdges := NodeTree.bstEdgePairs_removeNode_leaf hs.nt_distinct hs.green_notMem_nt
      hsub hpar
    have hnodes : H.nodes = G.nodes := by
      ext v; rw [hpo.nodes_eq]; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ huMem)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
      rw [h, huNode.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv2 : v = u
      · subst hv2
        have hi := (hpo.interface_node (rNode 2 [.listVar "y"] (.exact .grey) true)
          (by simp) (rNode 2 [.listVar "y"] (.exact .grey) false)
          (by simp) rfl).2.2
        simp only [h2, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        simp [hi, Ne.symm hgu, Ne.symm hiu]
      · by_cases hv1 : v = m.nodeMap 1
        · subst hv1
          have hi := (hpo.interface_node (rNode 1 [.listVar "x"] .any false)
            (by simp) (rNode 1 [.listVar "x"] .any false)
            (by simp) rfl).2.2
          simp only [Bool.false_eq_true, ↓reduceIte] at hi
          rw [hi, hs.phase_spec.2.1]
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · by_cases hvG : v ∈ G.nodes
          · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
              simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact Ne.symm hv1
              · rw [h2]; exact Ne.symm hv2)).2.2
            rw [hp, hs.phase_spec.2.1]
            simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · constructor
            · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
            · rintro (rfl | rfl)
              · exact absurd hs.green_mem.1 hvG
              · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
    have hNoRedH : (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧ (∀ e ∈ H.edges, H.edgeMark e ≠ .red) := by
      constructor
      · intro v hv hmk
        have hvG : v ∈ G.nodes := hnodes ▸ hv
        by_cases hv1 : v = m.nodeMap 1
        · subst hv1
          have hi := (hpo.interface_node (rNode 1 [.listVar "x"] .any false)
            (by simp) (rNode 1 [.listVar "x"] .any false)
            (by simp) rfl).2.1
          exact hs.phase_spec.2.2.1 _ hvG (hi.symm.trans hmk)
        · by_cases hv2 : v = u
          · subst hv2
            have hi := (hpo.interface_node (rNode 2 [.listVar "y"] (.exact .grey) true)
              (by simp) (rNode 2 [.listVar "y"] (.exact .grey) false)
              (by simp) rfl).2.1
            rw [h2] at hi; rw [hi] at hmk; cases hmk
          · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
              simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact Ne.symm hv1
              · rw [h2]; exact Ne.symm hv2)).2.1
            exact hs.phase_spec.2.2.1 v hvG (hp.symm.trans hmk)
      · intro e he hmk
        rw [hpo.edges_eq] at he
        rcases he with ⟨heG, hnd⟩ | ⟨eR, heR, _, _⟩
        · have hp := (hpo.preserved_edge e heG (fun re hre ↦
            hnd re hre (by simp [Rule.mem_rhsEdgeIds]))).2.2.2
          exact hs.phase_spec.2.2.2 e heG (hp.symm.trans hmk)
        · simp at heR
    refine ⟨rfl, rfl, hpo.of_bstRewire hs hvm
      (fun uR huR ↦ by
        simp only [ruleDeleteLeaf_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
      (fun uL huL uR huR hid ↦ by
        simp only [ruleDeleteLeaf_lhsNodes, ruleDeleteLeaf_rhsNodes, List.mem_cons,
          List.not_mem_nil, or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;> simp_all)
      (fun uL huL hnotR ↦ by
        simp only [ruleDeleteLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
        rcases huL with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR)
      (fun eL heL ↦ by simp [Rule.mem_rhsEdgeIds])
      (fun eR heR ↦ by simp at heR)
      (fun eR heR ↦ by simp at heR)
      (fun eR heR ↦ by simp at heR)
      (fun eL heL ↦ by simp only [ruleDeleteLeaf_lhsEdges,
        List.mem_singleton] at heL; subst heL; decide)
      (fun eL heL _ ↦ by
        simp only [ruleDeleteLeaf_lhsEdges, List.mem_singleton] at heL; subst heL; exact h2 ▸ hpar)
      (fun e₁ he₁ ↦ by simp at he₁)
      hremIds.2
      (by rw [hremIds.1]; exact Finset.erase_subset u _)
      (fun v hv ↦ by
        rw [hremIds.1] at hv
        exact NodeTree.keyAt_removeNode hs.nt_distinct hsub (Or.inl rfl)
          (Finset.ne_of_mem_erase hv))
      (by
        rw [hremEdges]
        ext e
        simp [h2]
        tauto)
      (by simp)
      hNoRedH hroots⟩

/-- Exact applicability and state transition of `ruleDeleteMidl` in `.cursor u`. -/
public theorem ruleDeleteMidl_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt l r : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r)) :
    (RuleApplicable ruleDeleteMidl G ↔ (l ≠ .nil ∧ r = .nil) ∨ (l = .nil ∧ r ≠ .nil)) ∧
    (∀ H, RuleStep ruleDeleteMidl G H →
      ((l ≠ .nil ∧ r = .nil) ∨ (l = .nil ∧ r ≠ .nil)) ∧
      GraphState H instIds ops idx g (NodeTree.removeNode u nt) .quiescent ∧
      (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
        SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem : u ∈ NodeTree.ids nt := hs.phase_spec.1
  have huNode := hs.bst_nodes u huMem
  have hout := hs.outDeg_of_subtreeAt hsub
  have houtOne : G.outDeg u = 1 ↔ (l ≠ .nil ∧ r = .nil) ∨ (l = .nil ∧ r ≠ .nil) := by
    rw [hout]; cases l <;> cases r <;> simp
  have hMatchParChild : ∀ m, ValidMatch ruleDeleteMidl G m →
      m.nodeMap 2 = u ∧ (m.nodeMap 1, u) ∈ bstEdgePairs g nt ∧
      (u, m.nodeMap 3) ∈ bstEdgePairs g nt ∧
      ((NodeTree.topId l = some (m.nodeMap 3) ∧ r = .nil) ∨
       (l = .nil ∧ NodeTree.topId r = some (m.nodeMap 3))) ∧
      ((l ≠ .nil ∧ r = .nil) ∨ (l = .nil ∧ r ≠ .nil)) := by
    intro m hvm
    have h2 : m.nodeMap 2 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 2 [.listVar "y"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 2 [.listVar "y"] (.exact .grey) true) (by simp))
    have hdeg1 : G.outDeg u = 1 := by simpa [h2] using hvm.cond
    have hlr := houtOne.mp hdeg1
    have hE1 := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have hM1 := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have hS1 := hvm.edgeSrc (rEdge 1 1 2) (by simp)
    have hT1 : G.tgt (m.edgeMap 1) = u :=
      (hvm.edgeTgt (rEdge 1 1 2) (by simp)).trans h2
    have hpar : (m.nodeMap 1, u) ∈ bstEdgePairs g nt := by
      have hpair := (hs.unmarked_mem _ hE1 hM1).2
      have hnotL : (G.src (m.edgeMap 1), G.tgt (m.edgeMap 1)) ∉ listEdgePairs instIds := fun h ↦ by
        have := (hs.inst.mem_nodes _ (mem_of_mem_listEdgePairs h).2).2
        rw [hT1, huNode.2.1] at this; cases this
      rw [← hS1, ← hT1]; exact (Finset.mem_union.mp hpair).resolve_left hnotL
    have hE2 := hvm.edgeMem (rEdge 2 2 3) (by simp)
    have hM2 := hvm.edgeMark (rEdge 2 2 3) (by simp)
    have hS2 : G.src (m.edgeMap 2) = u :=
      (hvm.edgeSrc (rEdge 2 2 3) (by simp)).trans h2
    have hT2 := hvm.edgeTgt (rEdge 2 2 3) (by simp)
    have hchPair : (u, m.nodeMap 3) ∈ bstEdgePairs g nt := by
      have hpair := (hs.unmarked_mem _ hE2 hM2).2
      have hnotL : (G.src (m.edgeMap 2), G.tgt (m.edgeMap 2)) ∉ listEdgePairs instIds := fun h ↦ by
        have := (hs.inst.mem_nodes _ (mem_of_mem_listEdgePairs h).1).2
        rw [hS2, huNode.2.1] at this; cases this
      rw [← hS2, ← hT2]; exact (Finset.mem_union.mp hpair).resolve_left hnotL
    have hch :=
      (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub _).mp hchPair
    have htopLR : (NodeTree.topId l = some (m.nodeMap 3) ∧ r = .nil) ∨
        (l = .nil ∧ NodeTree.topId r = some (m.nodeMap 3)) := by
      rcases hlr with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rcases hch with hl | hr
        · exact Or.inl ⟨hl, rfl⟩
        · simp at hr
      · rcases hch with hl | hr
        · simp at hl
        · exact Or.inr ⟨rfl, hr⟩
    exact ⟨h2, hpar, hchPair, htopLR, hlr⟩
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩; exact (hMatchParChild m hvm).2.2.2.2
    · intro hlr
      obtain ⟨p, hpar⟩ := bstEdgePairs_exists_parent (g := g) huMem
      obtain ⟨e1, he1, hsrc1, htgt1, hmk1, hlb1⟩ :=
        hs.unmarked_complete (p, u) (Finset.mem_union_right _ hpar)
      dsimp only at hsrc1 htgt1
      obtain ⟨c, hcTop⟩ : ∃ c, NodeTree.topId l = some c ∨ NodeTree.topId r = some c := by
        rcases hlr with ⟨hl, _⟩ | ⟨_, hr⟩
        · cases l with
          | nil => exact absurd rfl hl
          | node pl _ _ => exact ⟨pl.1, Or.inl rfl⟩
        · cases r with
          | nil => exact absurd rfl hr
          | node pr _ _ => exact ⟨pr.1, Or.inr rfl⟩
      have hchPair : (u, c) ∈ bstEdgePairs g nt :=
        (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsub c).mpr hcTop
      obtain ⟨e2, he2, hsrc2, htgt2, hmk2, hlb2⟩ :=
        hs.unmarked_complete (u, c) (Finset.mem_union_right _ hchPair)
      have hpMem : p ∈ G.nodes := hsrc1 ▸ G.src_mem e1 he1
      have hcMem : c ∈ NodeTree.ids nt := (mem_bstEdgePairs_endpoints hchPair).2
      have hcNode := hs.bst_nodes c hcMem
      have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
      have huc : u ≠ c := by
        rcases hcTop with hl | hr
        · exact fun h ↦ hndSub.2.2.1 (h ▸ NodeTree.mem_ids_of_topId hl)
        · exact fun h ↦ hndSub.2.2.2.1 (h ▸ NodeTree.mem_ids_of_topId hr)
      have hpu : p ≠ u := by
        rcases (mem_bstEdgePairs_endpoints hpar).1 with rfl | hpNt
        · exact fun h ↦ hs.green_notMem_nt (h ▸ huMem)
        · intro h; subst h
          have hlt := NodeTree.subHeight_lt_of_internalEdge hs.nt_distinct (by
            cases nt with
            | nil => simp at hpar
            | node q tl tr =>
              simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hpar
              exact hpar.resolve_left (fun h' ↦ hs.green_notMem_nt (h'.1 ▸ huMem)))
          omega
      have hpc : p ≠ c := by
        rcases (mem_bstEdgePairs_endpoints hpar).1 with rfl | hpNt
        · exact fun h ↦ hs.green_notMem_nt (h ▸ hcMem)
        · intro h; subst h
          have hparInt : (p, u) ∈ NodeTree.internalEdges nt := by
            cases nt with
            | nil => simp at hpar
            | node q tl tr =>
              simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hpar
              exact hpar.resolve_left (fun h' ↦ hs.green_notMem_nt (h'.1 ▸ hpNt))
          have hchInt : (u, p) ∈ NodeTree.internalEdges nt := by
            cases nt with
            | nil => simp at hchPair
            | node q tl tr =>
              simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hchPair
              exact hchPair.resolve_left (fun h' ↦ hs.green_notMem_nt (h'.1 ▸ huMem))
          have h1 := NodeTree.subHeight_lt_of_internalEdge hs.nt_distinct hparInt
          have h2 := NodeTree.subHeight_lt_of_internalEdge hs.nt_distinct hchInt
          omega
      have he12 : e1 ≠ e2 := fun h ↦ hpu (hsrc1.symm.trans (h ▸ hsrc2))
      let env : Env :=
        { Env.default with
          listVal := fun s ↦ if s = "x" then G.nodeLabel p
            else if s = "y" then G.nodeLabel u else G.nodeLabel c }
      let m : Match := ⟨env,
        fun id ↦ if id = 1 then p else if id = 2 then u else c,
        fun id ↦ if id = 1 then e1 else e2⟩
      have hvm : ValidMatch ruleDeleteMidl G m := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl <;> [exact hpMem; exact huNode.1; exact hcNode.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          · rfl
          · exact absurd heq hpu
          · exact absurd heq hpc
          · exact absurd heq.symm hpu
          · rfl
          · exact absurd heq huc
          · exact absurd heq.symm hpc
          · exact absurd heq.symm huc
          · rfl
        · intro v hv; simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl <;> simp [m, env]
        · intro v hv; simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl
          · trivial
          · exact huNode.2.1
          · exact hcNode.2.1
        · intro v hv hrt
          simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · simp at hrt
          · rw [hs.phase_spec.2.1]; simp [m]
          · simp at hrt
        · intro re hre; simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at hre
          rcases hre with rfl | rfl <;> [exact he1; exact he2]
        · intro re1 h1 re2 h2 heq
          simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd heq he12
          · exact absurd heq.symm he12
          · rfl
        · intro re hre; simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at hre
          rcases hre with rfl | rfl <;> [exact hsrc1; exact hsrc2]
        · intro re hre; simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at hre
          rcases hre with rfl | rfl <;> [exact htgt1; exact htgt2]
        · intro re hre; simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at hre
          rcases hre with rfl | rfl <;> [exact hlb1; exact hlb2]
        · intro re hre; simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at hre
          rcases hre with rfl | rfl <;> [exact hmk1; exact hmk2]
        · intro v hv hnotR
          simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
        · simpa [m] using houtOne.mpr hlr
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleDeleteMidl (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h2, hpar, hchPair, htopLR, hlr⟩ := hMatchParChild m hvm
    have hdeg : l = .nil ∨ r = .nil := hlr.imp (fun h ↦ h.2) (fun h ↦ h.1) |> Or.symm
    have hremIds := NodeTree.ids_removeNode hs.nt_distinct hsub hdeg
    have hremEdges := NodeTree.bstEdgePairs_removeNode_oneChild hs.nt_distinct hs.green_notMem_nt
      hsub htopLR hpar
    have hnodes : H.nodes = G.nodes := by
      ext v; rw [hpo.nodes_eq]; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ huMem)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).2
      rw [h, huNode.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv2 : v = u
      · subst hv2
        have hi := (hpo.interface_node (rNode 2 [.listVar "y"] (.exact .grey) true)
          (by simp) (rNode 2 [.listVar "y"] (.exact .grey) false)
          (by simp) rfl).2.2
        simp only [h2, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        simp [hi, Ne.symm hgu, Ne.symm hiu]
      · by_cases hv1 : v = m.nodeMap 1
        · subst hv1
          have hi := (hpo.interface_node (rNode 1 [.listVar "x"] .any false)
            (by simp) (rNode 1 [.listVar "x"] .any false)
            (by simp) rfl).2.2
          simp only [Bool.false_eq_true, ↓reduceIte] at hi
          rw [hi, hs.phase_spec.2.1]
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · by_cases hv3 : v = m.nodeMap 3
          · subst hv3
            have hi := (hpo.interface_node (rNode 3 [.listVar "z"] (.exact .grey) false)
              (by simp) (rNode 3 [.listVar "z"] (.exact .grey) false)
              (by simp) rfl).2.2
            simp only [Bool.false_eq_true, ↓reduceIte] at hi
            rw [hi, hs.phase_spec.2.1]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h hv2
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
          · by_cases hvG : v ∈ G.nodes
            · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
                simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact Ne.symm hv1
                · rw [h2]; exact Ne.symm hv2
                · exact Ne.symm hv3)).2.2
              rw [hp, hs.phase_spec.2.1]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (h | h | h)
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd h hv2
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
            · constructor
              · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
              · rintro (rfl | rfl)
                · exact absurd hs.green_mem.1 hvG
                · exact absurd (hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)).1 hvG
    have hNoRedH : (∀ v ∈ H.nodes, H.nodeMark v ≠ .red) ∧ (∀ e ∈ H.edges, H.edgeMark e ≠ .red) := by
      constructor
      · intro v hv hmk
        have hvG : v ∈ G.nodes := hnodes ▸ hv
        by_cases hv1 : v = m.nodeMap 1
        · subst hv1
          have hi := (hpo.interface_node (rNode 1 [.listVar "x"] .any false)
            (by simp) (rNode 1 [.listVar "x"] .any false)
            (by simp) rfl).2.1
          exact hs.phase_spec.2.2.1 _ hvG (hi.symm.trans hmk)
        · by_cases hv2 : v = u
          · subst hv2
            have hi := (hpo.interface_node (rNode 2 [.listVar "y"] (.exact .grey) true)
              (by simp) (rNode 2 [.listVar "y"] (.exact .grey) false)
              (by simp) rfl).2.1
            rw [h2] at hi; rw [hi] at hmk; cases hmk
          · by_cases hv3 : v = m.nodeMap 3
            · subst hv3
              have hi := (hpo.interface_node (rNode 3 [.listVar "z"] (.exact .grey) false)
                (by simp) (rNode 3 [.listVar "z"] (.exact .grey) false)
                (by simp) rfl).2.1
              rw [hi] at hmk; cases hmk
            · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
                simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact Ne.symm hv1
                · rw [h2]; exact Ne.symm hv2
                · exact Ne.symm hv3)).2.1
              exact hs.phase_spec.2.2.1 v hvG (hp.symm.trans hmk)
      · intro e he hmk
        rw [hpo.edges_eq] at he
        rcases he with ⟨heG, hnd⟩ | ⟨eR, heR, hnotL, rfl⟩
        · have hp := (hpo.preserved_edge e heG (fun re hre ↦
            hnd re hre (by
              simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at hre
              rcases hre with rfl | rfl <;> simp [Rule.mem_rhsEdgeIds]))).2.2.2
          exact hs.phase_spec.2.2.2 e heG (hp.symm.trans hmk)
        · have hc := (hpo.created_edge eR heR hnotL).2.2.2
          simp only [ruleDeleteMidl_rhsEdges, List.mem_singleton] at heR; subst heR
          rw [hc] at hmk; cases hmk
    have hpcNotOld : (m.nodeMap 1, m.nodeMap 3) ∉ bstEdgePairs g nt := by
      intro hmem
      have huniq := bstEdgePairs_unique_parent hs.nt_distinct hmem hchPair
      have h12 := hvm.nodeInj (rNode 1 [.listVar "x"] .any false) (by simp)
        (rNode 2 [.listVar "y"] (.exact .grey) true) (by simp)
        (huniq.trans h2.symm)
      simp at h12
    refine ⟨hlr, hpo.of_bstRewire hs hvm
      (fun uR huR ↦ by
        simp only [ruleDeleteMidl_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
        rcases huR with rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
      (fun uL huL uR huR hid ↦ by
        simp only [ruleDeleteMidl_lhsNodes, ruleDeleteMidl_rhsNodes, List.mem_cons,
          List.not_mem_nil, or_false] at huL huR
        rcases huL with rfl | rfl | rfl <;> rcases huR with rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl⟩ | simp at hid)
      (fun uL huL hnotR ↦ by
        simp only [ruleDeleteMidl_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
        rcases huL with rfl | rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR)
      (fun eL heL ↦ by
        simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
        rcases heL with rfl | rfl <;> simp [Rule.mem_rhsEdgeIds])
      (fun eR heR ↦ by
        simp only [ruleDeleteMidl_rhsEdges, List.mem_singleton] at heR; subst heR
        simp [Rule.mem_lhsEdgeIds])
      (fun eR heR ↦ by
        simp only [ruleDeleteMidl_rhsEdges, List.mem_singleton] at heR; subst heR; exact ⟨rfl, rfl⟩)
      (fun eR heR ↦ by
        simp only [ruleDeleteMidl_rhsEdges, List.mem_singleton] at heR; subst heR
        simp [Rule.mem_lhsNodeIds])
      (fun eL heL ↦ by
        simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
        rcases heL with rfl | rfl <;> decide)
      (fun eL heL _ ↦ by
        simp only [ruleDeleteMidl_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heL
        rcases heL with rfl | rfl <;> [exact h2 ▸ hpar; exact h2 ▸ hchPair])
      (fun e₁ h₁ e₂ h₂ _ _ ↦ by
        simp only [ruleDeleteMidl_rhsEdges, List.mem_singleton] at h₁ h₂; subst h₁; subst h₂; rfl)
      hremIds.2
      (by rw [hremIds.1]; exact Finset.erase_subset u _)
      (fun v hv ↦ by
        rw [hremIds.1] at hv
        exact NodeTree.keyAt_removeNode hs.nt_distinct hsub hdeg (Finset.ne_of_mem_erase hv))
      (by
        rw [hremEdges]
        ext e
        simp only [ruleDeleteMidl_lhsEdges, ruleDeleteMidl_rhsEdges, List.filter_cons,
          beq_self_eq_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
          List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_insert, Finset.notMem_empty, Finset.mem_erase, h2]
        tauto)
      (by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [ruleDeleteMidl_rhsEdges, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at he1
        subst he1
        exact hpcNotOld (Finset.mem_sdiff.mp he2).1)
      hNoRedH hroots⟩

end Papers.arxiv_2601_03897

end
