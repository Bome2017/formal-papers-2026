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
# Search Descent, Key Matching, and Leaf Insertion Rule Lemmas

This module proves applicability and `GraphState` transition specifications for `add_root`,
`match`, `go_right1`, `go_left1`, and `add_leaf`, together with `SearchDashedSpec` advancement
across instruction steps.

## Main results

- `ruleAddRoot_spec`, `ruleMatch_spec`, `SearchDashedSpec.advance_none`,
  `SearchDashedSpec.advance_found`, `ruleGoRight1_spec`, `ruleGoLeft1_spec`, `ruleAddLeaf_spec`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

public theorem ruleAddRoot_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} (hs : GraphState G instIds ops idx g .nil .quiescent)
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .insert k) :
    RuleApplicable ruleAddRoot G ∧
    (∀ H, RuleStep ruleAddRoot G H →
      ∃ w, GraphState H instIds ops idx g (.node (w, k) .nil .nil) .quiescent ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  have hcurLbl : G.nodeLabel (instIds[idx]'hs.idx_lt) = [.char 'i', .int k] := by
    have := hs.inst.labels idx (hs.inst.len_eq ▸ hs.idx_lt)
    rw [hop] at this; exact this
  have hgi : g ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
    have := hs.green_mem.2.1; rw [h, hcurMem.2] at this; cases this
  constructor
  · let m : Match := ⟨{ Env.default with intVal := fun _ ↦ k },
      fun id ↦ if id = 1 then g else instIds[idx]'hs.idx_lt, fun _ ↦ 0⟩
    have hvm : ValidMatch ruleAddRoot G m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> [exact hs.green_mem.1; exact hcurMem.1]
      · intro u hu v hv heq
        simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · rfl
        · exact absurd heq hgi
        · exact absurd heq.symm hgi
        · rfl
      · intro u hu; simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl
        · exact hs.green_mem.2.2
        · simpa [m] using hcurLbl
      · intro u hu; simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> [exact hs.green_mem.2.1; exact hcurMem.2]
      · intro u hu _; simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl
        · rw [hs.phase_spec.1]; exact Finset.mem_insert_self _ _
        · rw [hs.phase_spec.1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro u hu hnotR; simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    exact RuleApplicable.of_validMatch
      (wellFormed_repairedRules ruleAddRoot (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    have h1 : m.nodeMap 1 = g := hs.green_unique _
      (hvm.nodeMem (rNode 1 [] (.exact .green) true) (by simp))
      (hvm.nodeMark (rNode 1 [] (.exact .green) true) (by simp))
    have h2 : m.nodeMap 2 = instIds[idx]'hs.idx_lt :=
      hs.rooted_none_eq
        (hvm.nodeRoot (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
          (by simp) rfl)
        (hvm.nodeMark (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
          (by simp))
    have haEq : m.env.intVal "a" = k := by
      have hlb := hvm.nodeLabel (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
        (by simp)
      rw [h2, hcurLbl] at hlb
      simp [List.cons.injEq, Atom.int.injEq] at hlb
      exact hlb.symm
    let w := alloc.newNode 3
    let eNew := alloc.newEdge 1
    have hwFresh : w ∉ G.nodes :=
      alloc.newNode_fresh (rNode 3 [.intVar "a"] (.exact .grey) false)
        (by simp) (by simp [Rule.mem_lhsNodeIds])
    have heFresh : eNew ∉ G.edges :=
      alloc.newEdge_fresh (rEdge 1 1 3) (by simp)
        (by simp [Rule.mem_lhsEdgeIds])
    have hwSpec := hpo.created_node (rNode 3 [.intVar "a"] (.exact .grey) false)
      (by simp) (by simp [Rule.mem_lhsNodeIds])
    have heSpec := hpo.created_edge (rEdge 1 1 3) (by simp)
      (by simp [Rule.mem_lhsEdgeIds])
    have hnodes : H.nodes = insert w G.nodes := by
      ext v; rw [hpo.nodes_eq]; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds, w]; tauto
    have hedges : H.edges = insert eNew G.edges := by
      ext e; rw [hpo.edges_eq]; simp [Rule.mem_lhsEdgeIds, eNew]; tauto
    have hpresN : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v := by
      intro v hv
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := hpo.interface_node (rNode 1 [] (.exact .green) true) (by simp)
          (rNode 1 [] (.exact .green) true) (by simp) rfl
        exact ⟨hi.1.trans (hvm.nodeLabel (rNode 1 [] (.exact .green) true)
            (by simp)).symm,
          hi.2.1.trans (hvm.nodeMark (rNode 1 [] (.exact .green) true)
            (by simp)).symm⟩
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := hpo.interface_node (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
            (by simp) (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
            (by simp) rfl
          exact ⟨hi.1.trans (hvm.nodeLabel (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
              (by simp)).symm,
            hi.2.1.trans (hvm.nodeMark (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
              (by simp)).symm⟩
        · have hp := hpo.preserved_node v hv (fun u hu ↦ by
            simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])
          exact ⟨hp.1, hp.2.1⟩
    have hpresE : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
        H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e :=
      fun e he ↦ hpo.preserved_edge e he (fun re hre ↦ by simp at hre)
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hvw : v = w
      · subst hvw
        have hnw : w ∉ H.roots := by rw [hwSpec.2.2]; simp
        refine ⟨fun h ↦ absurd h hnw, ?_⟩
        rintro (h | h)
        · exact absurd (h ▸ hs.green_mem.1) hwFresh
        · exact absurd (h ▸ hcurMem.1) hwFresh
      · by_cases hv1 : v = g
        · subst hv1
          have hi := (hpo.interface_node (rNode 1 [] (.exact .green) true) (by simp)
            (rNode 1 [] (.exact .green) true) (by simp) rfl).2.2
          simp only [h1, ↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hv2 : v = instIds[idx]'hs.idx_lt
          · subst hv2
            have hi := (hpo.interface_node
              (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true) (by simp)
              (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true) (by simp)
              rfl).2.2
            simp only [h2, ↓reduceIte, iff_true] at hi
            simp [hi]
          · by_cases hvG : v ∈ G.nodes
            · have hp := (hpo.preserved_node v hvG (fun u hu ↦ by
                simp only [ruleAddRoot_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl <;> [rw [h1]; rw [h2]] <;>
                  [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
              rw [hp, hs.phase_spec.1, Finset.mem_insert, Finset.mem_singleton]
            · constructor
              · intro h
                have hvH := H.roots_sub h
                rw [hnodes, Finset.mem_insert] at hvH
                exact absurd (hvH.resolve_left hvw) hvG
              · rintro (rfl | rfl) <;> [exact absurd rfl hv1; exact absurd rfl hv2]
    refine ⟨w, hs.of_addGreyLeaf hwFresh heFresh hnodes hedges hpresN hpresE
      ⟨by simpa [haEq] using hwSpec.1, hwSpec.2.1⟩
      ⟨by simpa [Rule.mem_lhsNodeIds, h1] using heSpec.1,
       by simpa [Rule.mem_lhsNodeIds, w] using heSpec.2.1,
       heSpec.2.2.1, heSpec.2.2.2⟩
      (by simp [NodeTree.idsDistinct_node])
      (by simp)
      (by simp [bstEdgePairs_node, NodeTree.internalEdges_node])
      (fun v hv ↦ by
        simp only [NodeTree.ids_node, NodeTree.ids_nil, Finset.empty_union, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hv
        subst hv; simp [NodeTree.keyAt_node])
      hroots hs.phase_spec.2.1 hs.phase_spec.2.2⟩

/-! ### Rules 9–13: `match`, `go_right1`, `go_left1`, `add_leaf` -/

/-- Exact applicability and dashed-edge update of `ruleMatch` in `.cursor u`. -/
public theorem ruleMatch_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (hkey : NodeTree.keyAt u nt = some a) :
    (RuleApplicable ruleMatch G ↔ a = (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key) ∧
    (∀ H, RuleStep ruleMatch G H →
      a = (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key ∧
      GraphState H instIds ops idx g nt (.cursor u) ∧
      H.nodes = G.nodes ∧
      (∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v) ∧
      ∃ eNew ∈ H.edges,
        H.edges = insert eNew G.edges ∧
        H.src eNew = instIds[idx]'hs.idx_lt ∧ H.tgt eNew = u ∧ H.edgeMark eNew = .dashed ∧
        (∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧ H.edgeMark e = G.edgeMark e)) := by
  have huMem := hs.bst_nodes u hs.phase_spec.1
  have huLbl : G.nodeLabel u = [.int a] := by simpa [hkey] using huMem.2.2
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  have hcurLbl : G.nodeLabel (instIds[idx]'hs.idx_lt) =
      (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).toLabel :=
    hs.inst.labels idx (hs.inst.len_eq ▸ hs.idx_lt)
  have hui : u ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
    have := huMem.2.1; rw [h, hcurMem.2] at this; cases this
  have hMatchEq : ∀ m, ValidMatch ruleMatch G m →
      m.nodeMap 1 = u ∧ m.nodeMap 2 = instIds[idx]'hs.idx_lt ∧
      a = (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key := by
    intro m hvm
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 1 [.intVar "a"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.intVar "a"] (.exact .grey) true) (by simp))
    have h2 : m.nodeMap 2 = instIds[idx]'hs.idx_lt :=
      hs.rooted_none_eq
        (hvm.nodeRoot (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
          (by simp) rfl)
        (hvm.nodeMark (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
          (by simp))
    have hl1 := hvm.nodeLabel (rNode 1 [.intVar "a"] (.exact .grey) true) (by simp)
    have hl2 := hvm.nodeLabel (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
      (by simp)
    rw [h1, huLbl] at hl1
    rw [h2, hcurLbl, Op.toLabel_eq] at hl2
    simp only [evalLabelExpr_cons, evalLabelExpr_nil, evalLabelItem_intVar, evalLabelItem_charVar,
      List.cons_append, List.nil_append, List.cons.injEq, Atom.int.injEq, and_true] at hl1 hl2
    exact ⟨h1, h2, hl1.trans hl2.2.symm⟩
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩; exact (hMatchEq m hvm).2.2
    · intro ha
      let env : Env :=
        { Env.default with
          charVal := fun _ ↦ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag
          intVal := fun _ ↦ a }
      let m : Match := ⟨env, fun id ↦ if id = 1 then u else instIds[idx]'hs.idx_lt, fun _ ↦ 0⟩
      have hvm : ValidMatch ruleMatch G m := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
        · intro v hv; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl <;> [exact huMem.1; exact hcurMem.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd heq hui
          · exact absurd heq.symm hui
          · rfl
        · intro v hv; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl
          · simpa [m, env] using huLbl
          · simp only [m, OfNat.ofNat_ne_one, ↓reduceIte]; rw [hcurLbl, Op.toLabel_eq, ← ha]; rfl
        · intro v hv; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl <;> [exact huMem.2.1; exact hcurMem.2]
        · intro v hv _; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl <;> (rw [hs.phase_spec.2.1]; simp [m])
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro e he; simp at he
        · intro v hv hnotR; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleMatch (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, h2, ha⟩ := hMatchEq m hvm
    let eNew := alloc.newEdge 1
    have heSpec := hpo.created_edge (rEdge 1 2 1 .dashed) (by simp)
      (by simp [Rule.mem_lhsEdgeIds])
    have hnodes : H.nodes = G.nodes := by
      ext v; rw [hpo.nodes_eq]; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
    have hedges : H.edges = insert eNew G.edges := by
      ext e; rw [hpo.edges_eq]; simp [Rule.mem_lhsEdgeIds, eNew]; tauto
    have hpresN : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v := by
      intro v hv
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := hpo.interface_node (rNode 1 [.intVar "a"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "a"] (.exact .grey) true)
          (by simp) rfl
        exact ⟨hi.1.trans (hvm.nodeLabel (rNode 1 [.intVar "a"] (.exact .grey) true)
            (by simp)).symm,
          hi.2.1.trans (hvm.nodeMark (rNode 1 [.intVar "a"] (.exact .grey) true)
            (by simp)).symm⟩
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := hpo.interface_node (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
            (by simp) (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
            (by simp) rfl
          exact ⟨hi.1.trans (hvm.nodeLabel (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
              (by simp)).symm,
            hi.2.1.trans (hvm.nodeMark (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
              (by simp)).symm⟩
        · have hp := hpo.preserved_node v hv (fun w hw ↦ by
            simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])
          exact ⟨hp.1, hp.2.1⟩
    have hpresE : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
        H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e :=
      fun e he ↦ hpo.preserved_edge e he (fun re hre ↦ by simp at hre)
    have hroots : H.roots = G.roots := by
      ext v
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [.intVar "a"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "a"] (.exact .grey) true)
          (by simp) rfl).2.2
        have hrt := hvm.nodeRoot (rNode 1 [.intVar "a"] (.exact .grey) true)
          (by simp) rfl
        simpa [hrt] using hi
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
            (by simp) (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
            (by simp) rfl).2.2
          have hrt := hvm.nodeRoot (rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true)
            (by simp) rfl
          simpa [hrt] using hi
        · by_cases hvG : v ∈ G.nodes
          · exact (hpo.preserved_node v hvG (fun w hw ↦ by
              simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
          · constructor
            · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
            · intro h; exact absurd (G.roots_sub h) hvG
    have heSrc' : H.src eNew = instIds[idx]'hs.idx_lt := by
      simpa [Rule.mem_lhsNodeIds, h2] using heSpec.1
    have heTgt' : H.tgt eNew = u := by
      simpa [Rule.mem_lhsNodeIds, h1] using heSpec.2.1
    refine ⟨ha, ?_, hnodes, hpresN, eNew, hedges ▸ Finset.mem_insert_self _ _, hedges,
      heSrc', heTgt', heSpec.2.2.2,
      fun e he ↦ ⟨(hpresE e he).1, (hpresE e he).2.1, (hpresE e he).2.2.2⟩⟩
    refine
      { inst :=
          { nodup := hs.inst.nodup
            len_eq := hs.inst.len_eq
            nonempty := hs.inst.nonempty
            mem_nodes := fun v hv ↦ by
              have hm := hs.inst.mem_nodes v hv
              exact ⟨hnodes ▸ hm.1, (hpresN v hm.1).2.trans hm.2⟩
            only_none := fun v hv hmk ↦ by
              have hvG : v ∈ G.nodes := hnodes ▸ hv
              exact hs.inst.only_none v hvG ((hpresN v hvG).2.symm.trans hmk)
            labels := fun i hi ↦ by
              have hm := hs.inst.mem_nodes _ (List.getElem_mem (hs.inst.len_eq.symm ▸ hi))
              exact (hpresN _ hm.1).1.trans (hs.inst.labels i hi) }
        idx_lt := hs.idx_lt
        green_mem := ⟨hnodes ▸ hs.green_mem.1,
          (hpresN g hs.green_mem.1).2.trans hs.green_mem.2.1,
          (hpresN g hs.green_mem.1).1.trans hs.green_mem.2.2⟩
        green_unique := fun v hv hmk ↦ by
          have hvG : v ∈ G.nodes := hnodes ▸ hv
          exact hs.green_unique v hvG ((hpresN v hvG).2.symm.trans hmk)
        nt_distinct := hs.nt_distinct
        green_notMem_nt := hs.green_notMem_nt
        bst_nodes := fun v hv ↦ by
          have hb := hs.bst_nodes v hv
          exact ⟨hnodes ▸ hb.1, (hpresN v hb.1).2.trans hb.2.1, (hpresN v hb.1).1.trans hb.2.2⟩
        no_blue_nodes := fun v hv hmk ↦ by
          have hvG : v ∈ G.nodes := hnodes ▸ hv
          exact hs.no_blue_nodes v hvG ((hpresN v hvG).2.symm.trans hmk)
        edge_marks := fun e he ↦ by
          rw [hedges, Finset.mem_insert] at he
          rcases he with rfl | heG
          · exact Or.inr (Or.inl heSpec.2.2.2)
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
          · refine ⟨heSpec.2.2.1, heSrc' ▸ List.getElem_mem hs.idx_lt,
              heTgt' ▸ (hnodes ▸ huMem.1), ?_⟩
            rw [heTgt', (hpresN u huMem.1).2]; exact huMem.2.1
          · have hp := hpresE e heG
            have hd := hs.dashed_spec e heG (hp.2.2.2.symm.trans hmk)
            refine ⟨hp.2.2.1.trans hd.1, hp.1.symm ▸ hd.2.1,
              hnodes ▸ (hp.2.1.symm ▸ hd.2.2.1), ?_⟩
            rw [hp.2.1, (hpresN _ hd.2.2.1).2]; exact hd.2.2.2
        phase_spec := by
          refine ⟨hs.phase_spec.1, hroots.trans hs.phase_spec.2.1, ?_, ?_⟩
          · intro v hv hmk; have hvG : v ∈ G.nodes := hnodes ▸ hv
            exact hs.phase_spec.2.2.1 v hvG ((hpresN v hvG).2.symm.trans hmk)
          · intro e he hmk
            rw [hedges, Finset.mem_insert] at he
            rcases he with rfl | heG
            · rw [heSpec.2.2.2] at hmk; cases hmk
            · exact hs.phase_spec.2.2.2 e heG ((hpresE e heG).2.2.2.symm.trans hmk) }

/-- Advance `SearchDashedSpec` from `idx` to `idx + 1` when instruction `idx` adds no dashed edge
(i.e. `.insert`, `.delete`, or an unsuccessful `.search`). -/
public theorem SearchDashedSpec.advance_none {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx : ℕ} {hLen : instIds.length = ops.length}
    (hsd : SearchDashedSpec G instIds ops idx hLen)
    (hres : (execOps .nil ops).2[idx]? = some none) :
    SearchDashedSpec G instIds ops (idx + 1) hLen := by
  intro j hj
  have hj' := hsd j hj
  dsimp only at hj' ⊢
  by_cases hlt : j < idx
  · simp only [hlt, ↓reduceIte] at hj'
    simp only [Nat.lt_succ_of_lt hlt, ↓reduceIte]
    exact hj'
  · simp only [hlt, ↓reduceIte] at hj'
    by_cases heq : j = idx
    · subst heq
      simp only [Nat.lt_succ_self, ↓reduceIte, hres]
      exact hj'
    · have hnotlt : ¬ j < idx + 1 := by omega
      simp only [hnotlt, ↓reduceIte]
      exact hj'

/-- Advance `SearchDashedSpec` from `idx` to `idx + 1` across a `ruleMatch` step for a found search
key `a`. -/
public theorem SearchDashedSpec.advance_found {G H : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (hsd : SearchDashedSpec G instIds ops idx hs.inst.len_eq)
    (hkey : NodeTree.keyAt u nt = some a)
    (hres : (execOps .nil ops).2[idx]? = some (some a))
    (hstep : RuleStep ruleMatch G H) :
    GraphState H instIds ops idx g nt (.cursor u) ∧
    SearchDashedSpec H instIds ops (idx + 1) hs.inst.len_eq := by
  obtain ⟨_, hsH, hnodes, hpresN, eNew, heNewMem, hedges, heSrc, heTgt, heMk, hpresE⟩ :=
    (ruleMatch_spec hs hkey).2 H hstep
  refine ⟨hsH, ?_⟩
  have huMem := hs.bst_nodes u hs.phase_spec.1
  have huLbl : G.nodeLabel u = [.int a] := by simpa [hkey] using huMem.2.2
  intro j hj
  have hj' := hsd j hj
  dsimp only at hj' ⊢
  by_cases hlt : j < idx
  · simp only [hlt, ↓reduceIte] at hj'
    simp only [Nat.lt_succ_of_lt hlt, ↓reduceIte]
    have hneId : instIds[j]'(hs.inst.len_eq.symm ▸ hj) ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hs.inst.nodup).mp h; omega
    cases hm : (execOps .nil ops).2[j]? with
    | none =>
      rw [hm] at hj'
      intro e he hsr hmk
      rw [hedges, Finset.mem_insert] at he
      rcases he with rfl | heG
      · exact absurd (heSrc.symm.trans hsr) hneId.symm
      · exact hj' e heG ((hpresE e heG).1.symm.trans hsr) ((hpresE e heG).2.2.symm.trans hmk)
    | some opt =>
      cases opt with
      | none =>
        rw [hm] at hj'
        intro e he hsr hmk
        rw [hedges, Finset.mem_insert] at he
        rcases he with rfl | heG
        · exact absurd (heSrc.symm.trans hsr) hneId.symm
        · exact hj' e heG ((hpresE e heG).1.symm.trans hsr) ((hpresE e heG).2.2.symm.trans hmk)
      | some k =>
        rw [hm] at hj'
        obtain ⟨e, he, hsr, hmk, htM, htMk, htLb⟩ := hj'
        have hp := hpresE e he
        exact ⟨e, hedges ▸ Finset.mem_insert_of_mem he, hp.1.trans hsr, hp.2.2.trans hmk,
          hnodes ▸ (hp.2.1.symm ▸ htM),
          by rw [hp.2.1, (hpresN _ htM).2]; exact htMk,
          by rw [hp.2.1, (hpresN _ htM).1]; exact htLb⟩
  · by_cases heq : j = idx
    · subst heq
      simp only [Nat.lt_succ_self, ↓reduceIte, hres]
      refine ⟨eNew, heNewMem, heSrc, heMk, heTgt ▸ (hnodes ▸ huMem.1), ?_, ?_⟩
      · rw [heTgt, (hpresN u huMem.1).2]; exact huMem.2.1
      · rw [heTgt, (hpresN u huMem.1).1]; exact huLbl
    · simp only [hlt, ↓reduceIte] at hj'
      have hnotlt : ¬ j < idx + 1 := by omega
      simp only [hnotlt, ↓reduceIte]
      have hneId : instIds[j]'(hs.inst.len_eq.symm ▸ hj) ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hs.inst.nodup).mp h; omega
      intro e he hsr hmk
      rw [hedges, Finset.mem_insert] at he
      rcases he with rfl | heG
      · exact absurd (heSrc.symm.trans hsr) hneId.symm
      · exact hj' e heG ((hpresE e heG).1.symm.trans hsr) ((hpresE e heG).2.2.symm.trans hmk)

/-- Exact applicability and state transition of `ruleGoRight1` in `.cursor u`. -/
public theorem ruleGoRight1_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt l r : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r)) :
    let x := (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key
    (RuleApplicable ruleGoRight1 G ↔ a < x ∧ r ≠ .nil) ∧
    (∀ H, RuleStep ruleGoRight1 G H →
      a < x ∧ ∃ vr, NodeTree.topId r = some vr ∧
        GraphState H instIds ops idx g nt (.cursor vr) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  dsimp only
  let x := (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key
  have huMem := hs.bst_nodes u hs.phase_spec.1
  have huKey : NodeTree.keyAt u nt = some a := NodeTree.keyAt_of_subtreeAt_node hsub
  have huLbl : G.nodeLabel u = [.int a] := by simpa [huKey] using huMem.2.2
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  have hcurLbl : G.nodeLabel (instIds[idx]'hs.idx_lt) =
      (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).toLabel :=
    hs.inst.labels idx (hs.inst.len_eq ▸ hs.idx_lt)
  have hMatchStep : ∀ m, ValidMatch ruleGoRight1 G m →
      m.nodeMap 1 = u ∧ m.nodeMap 3 = instIds[idx]'hs.idx_lt ∧
      a < x ∧ NodeTree.topId r = some (m.nodeMap 2) := by
    intro m hvm
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp))
    have h3 : m.nodeMap 3 = instIds[idx]'hs.idx_lt :=
      hs.rooted_none_eq
        (hvm.nodeRoot (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
          (by simp) rfl)
        (hvm.nodeMark (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
          (by simp))
    have hl1 := hvm.nodeLabel (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
    have hl2 := hvm.nodeLabel (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp)
    have hl3 := hvm.nodeLabel (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
      (by simp)
    rw [h1, huLbl] at hl1
    rw [h3, hcurLbl, Op.toLabel_eq] at hl3
    simp only [evalLabelExpr_cons, evalLabelExpr_nil, evalLabelItem_intVar, evalLabelItem_charVar,
      List.cons_append, List.nil_append, List.cons.injEq, Atom.int.injEq, and_true] at hl1 hl2 hl3
    have hcond : m.env.intVal "m" > m.env.intVal "n" ∧ m.env.intVal "x" > m.env.intVal "n" :=
      hvm.cond
    have hax : a < x := by
      have hn : m.env.intVal "n" = a := hl1.symm
      have hx : m.env.intVal "x" = x := hl3.2.symm
      omega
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
    · exact ⟨h1, h3, hax, heTgt ▸ htopR⟩
  constructor
  · constructor
    · rintro ⟨_, m, _, hvm, _⟩
      obtain ⟨_, _, hax, htopR⟩ := hMatchStep m hvm
      exact ⟨hax, fun hnil ↦ by rw [hnil] at htopR; simp at htopR⟩
    · rintro ⟨hax, hrNe⟩
      obtain ⟨vr, b, e, _, hvrMem, hvrNe, hvrKey, hab, he, hsrc, htgt, hmk, hlb⟩ :=
        hs.exists_right_child_edge ho hsub hrNe
      have hvrNode := hs.bst_nodes vr hvrMem
      have hvrLbl : G.nodeLabel vr = [.int b] := by simpa [hvrKey] using hvrNode.2.2
      have hui : u ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
        have := huMem.2.1; rw [h, hcurMem.2] at this; cases this
      have hvri : vr ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
        have := hvrNode.2.1; rw [h, hcurMem.2] at this; cases this
      let env : Env :=
        { Env.default with
          charVal := fun _ ↦ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag
          intVal := fun s ↦ if s = "n" then a else if s = "m" then b else x }
      let m : Match := ⟨env,
        fun id ↦ if id = 1 then u else if id = 2 then vr else instIds[idx]'hs.idx_lt,
        fun _ ↦ e⟩
      have hvm : ValidMatch ruleGoRight1 G m := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl <;> [exact huMem.1; exact hvrNode.1; exact hcurMem.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          · rfl
          · exact absurd heq.symm hvrNe
          · exact absurd heq hui
          · exact absurd heq hvrNe
          · rfl
          · exact absurd heq hvri
          · exact absurd heq.symm hui
          · exact absurd heq.symm hvri
          · rfl
        · intro v hv; simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl
          · simpa [m, env] using huLbl
          · simpa [m, env] using hvrLbl
          · simp only [m, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
            rw [hcurLbl, Op.toLabel_eq]; rfl
        · intro v hv; simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl <;> [exact huMem.2.1; exact hvrNode.2.1; exact hcurMem.2]
        · intro v hv hrt; simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl
          · rw [hs.phase_spec.2.1]; simp [m]
          · simp at hrt
          · rw [hs.phase_spec.2.1]; simp [m]
        · intro re hre; simp only [ruleGoRight1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact he
        · intro e1 h1 e2 h2 _; simp only [ruleGoRight1_lhsEdges, List.mem_singleton] at h1 h2
          subst h1; subst h2; rfl
        · intro re hre; simp only [ruleGoRight1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hsrc
        · intro re hre; simp only [ruleGoRight1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact htgt
        · intro re hre; simp only [ruleGoRight1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hlb
        · intro re hre; simp only [ruleGoRight1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hmk
        · intro v hv hnotR
          simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
        · exact ⟨hab, hax⟩
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleGoRight1 (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, h3, hax, htopR⟩ := hMatchStep m hvm
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
          rcases huL with rfl | rfl | rfl
          · exact ⟨rNode 1 [.intVar "n"] (.exact .grey) false,
              by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 2 [.intVar "m"] (.exact .grey) true, by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true, by simp,
              rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleGoRight1_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoRight1_lhsEdges, List.mem_singleton] at heL; subst heL
          exact ⟨_, by simp, rfl, rfl, rfl, rfl, rfl⟩)
        (fun eR heR ↦ by
          simp only [ruleGoRight1_rhsEdges, List.mem_singleton] at heR; subst heR
          simp [Rule.mem_lhsEdgeIds])
        (fun eL heL ↦ by
          simp only [ruleGoRight1_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoRight1_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
    have hvrMem : m.nodeMap 2 ∈ NodeTree.ids nt :=
      (NodeTree.subtreeAt_spec hsub).2.1
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (NodeTree.mem_ids_of_topId htopR)))
    have hne12 : u ≠ m.nodeMap 2 := fun h ↦ by
      have := hvm.nodeInj (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
        (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp) (h1.trans h)
      simp at this
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.1)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := hcurMem.2; rw [h, huMem.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt, m.nodeMap 2} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [.intVar "n"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "n"] (.exact .grey) false)
          (by simp) rfl).2.2
        simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        simp [h1, hi, Ne.symm hgu, Ne.symm hiu, hne12]
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.intVar "m"] (.exact .grey) false)
            (by simp) (rNode 2 [.intVar "m"] (.exact .grey) true)
            (by simp) rfl).2.2
          simp only [↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hv3 : v = m.nodeMap 3
          · subst hv3
            have hi := (hpo.interface_node (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
              (by simp) (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
              (by simp) rfl).2.2
            simp only [h3, ↓reduceIte, iff_true] at hi
            simp [h3, hi]
          · by_cases hvG : v ∈ G.nodes
            · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
                simp only [ruleGoRight1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl <;>
                  [exact Ne.symm hv1; exact Ne.symm hv2; exact Ne.symm hv3])).2.2
              rw [hp, hs.phase_spec.2.1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
              rw [h1] at hv1
              tauto
            · constructor
              · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
              · rintro (rfl | rfl | rfl)
                · exact absurd hs.green_mem.1 hvG
                · exact absurd hcurMem.1 hvG
                · exact absurd (hs.bst_nodes _ hvrMem).1 hvG
    refine ⟨hax, m.nodeMap 2, htopR,
      hs.of_sameGraph hs.idx_lt hnodes hedges hsrc htgt hnlbl hnmk helbl hemk ?_,
      fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
    refine ⟨hvrMem, hroots, ?_, ?_⟩
    · intro v hv; have hvG : v ∈ G.nodes := hnodes ▸ hv
      rw [hnmk v hvG]; exact hs.phase_spec.2.2.1 v hvG
    · intro e he; have heG : e ∈ G.edges := hedges ▸ he
      rw [hemk e heG]; exact hs.phase_spec.2.2.2 e heG

/-- Exact applicability and state transition of `ruleGoLeft1` in `.cursor u`. -/
public theorem ruleGoLeft1_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {a : ℤ} {nt l r : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r)) :
    let x := (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key
    (RuleApplicable ruleGoLeft1 G ↔ x < a ∧ l ≠ .nil) ∧
    (∀ H, RuleStep ruleGoLeft1 G H →
      x < a ∧ ∃ vl, NodeTree.topId l = some vl ∧
        GraphState H instIds ops idx g nt (.cursor vl) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  dsimp only
  let x := (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key
  have huMem := hs.bst_nodes u hs.phase_spec.1
  have huKey : NodeTree.keyAt u nt = some a := NodeTree.keyAt_of_subtreeAt_node hsub
  have huLbl : G.nodeLabel u = [.int a] := by simpa [huKey] using huMem.2.2
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  have hcurLbl : G.nodeLabel (instIds[idx]'hs.idx_lt) =
      (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).toLabel :=
    hs.inst.labels idx (hs.inst.len_eq ▸ hs.idx_lt)
  have hMatchStep : ∀ m, ValidMatch ruleGoLeft1 G m →
      m.nodeMap 1 = u ∧ m.nodeMap 3 = instIds[idx]'hs.idx_lt ∧
      x < a ∧ NodeTree.topId l = some (m.nodeMap 2) := by
    intro m hvm
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp))
    have h3 : m.nodeMap 3 = instIds[idx]'hs.idx_lt :=
      hs.rooted_none_eq
        (hvm.nodeRoot (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
          (by simp) rfl)
        (hvm.nodeMark (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
          (by simp))
    have hl1 := hvm.nodeLabel (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
    have hl2 := hvm.nodeLabel (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp)
    have hl3 := hvm.nodeLabel (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
      (by simp)
    rw [h1, huLbl] at hl1
    rw [h3, hcurLbl, Op.toLabel_eq] at hl3
    simp only [evalLabelExpr_cons, evalLabelExpr_nil, evalLabelItem_intVar, evalLabelItem_charVar,
      List.cons_append, List.nil_append, List.cons.injEq, Atom.int.injEq, and_true] at hl1 hl2 hl3
    have hcond : m.env.intVal "m" < m.env.intVal "n" ∧ m.env.intVal "x" < m.env.intVal "n" :=
      hvm.cond
    have hxa : x < a := by
      have hn : m.env.intVal "n" = a := hl1.symm
      have hx : m.env.intVal "x" = x := hl3.2.symm
      omega
    have heMem := hvm.edgeMem (rEdge 1 1 2) (by simp)
    have heMk := hvm.edgeMark (rEdge 1 1 2) (by simp)
    have heSrc : G.src (m.edgeMap 1) = u :=
      (hvm.edgeSrc (rEdge 1 1 2) (by simp)).trans h1
    have heTgt := hvm.edgeTgt (rEdge 1 1 2) (by simp)
    rcases hs.grey_child_edge_cases ho hsub heMem heSrc heMk with
      ⟨htopL, _, _, _⟩ | ⟨_, b, hkb, hgt⟩
    · exact ⟨h1, h3, hxa, heTgt ▸ htopL⟩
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
      obtain ⟨_, _, hxa, htopL⟩ := hMatchStep m hvm
      exact ⟨hxa, fun hnil ↦ by rw [hnil] at htopL; simp at htopL⟩
    · rintro ⟨hxa, hlNe⟩
      obtain ⟨vl, b, e, _, hvlMem, hvlNe, hvlKey, hba, he, hsrc, htgt, hmk, hlb⟩ :=
        hs.exists_left_child_edge ho hsub hlNe
      have hvlNode := hs.bst_nodes vl hvlMem
      have hvlLbl : G.nodeLabel vl = [.int b] := by simpa [hvlKey] using hvlNode.2.2
      have hui : u ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
        have := huMem.2.1; rw [h, hcurMem.2] at this; cases this
      have hvli : vl ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
        have := hvlNode.2.1; rw [h, hcurMem.2] at this; cases this
      let env : Env :=
        { Env.default with
          charVal := fun _ ↦ (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).tag
          intVal := fun s ↦ if s = "n" then a else if s = "m" then b else x }
      let m : Match := ⟨env,
        fun id ↦ if id = 1 then u else if id = 2 then vl else instIds[idx]'hs.idx_lt,
        fun _ ↦ e⟩
      have hvm : ValidMatch ruleGoLeft1 G m := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl <;> [exact huMem.1; exact hvlNode.1; exact hcurMem.1]
        · intro v1 h1 v2 h2 heq
          simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          · rfl
          · exact absurd heq.symm hvlNe
          · exact absurd heq hui
          · exact absurd heq hvlNe
          · rfl
          · exact absurd heq hvli
          · exact absurd heq.symm hui
          · exact absurd heq.symm hvli
          · rfl
        · intro v hv; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl
          · simpa [m, env] using huLbl
          · simpa [m, env] using hvlLbl
          · simp only [m, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
            rw [hcurLbl, Op.toLabel_eq]; rfl
        · intro v hv; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl <;> [exact huMem.2.1; exact hvlNode.2.1; exact hcurMem.2]
        · intro v hv hrt; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hv
          rcases hv with rfl | rfl | rfl
          · rw [hs.phase_spec.2.1]; simp [m]
          · simp at hrt
          · rw [hs.phase_spec.2.1]; simp [m]
        · intro re hre; simp only [ruleGoLeft1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact he
        · intro e1 h1 e2 h2 _; simp only [ruleGoLeft1_lhsEdges, List.mem_singleton] at h1 h2
          subst h1; subst h2; rfl
        · intro re hre; simp only [ruleGoLeft1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hsrc
        · intro re hre; simp only [ruleGoLeft1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact htgt
        · intro re hre; simp only [ruleGoLeft1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hlb
        · intro re hre; simp only [ruleGoLeft1_lhsEdges,
          List.mem_singleton] at hre; subst hre; exact hmk
        · intro v hv hnotR
          simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
        · exact ⟨hba, hxa⟩
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleGoLeft1 (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    obtain ⟨h1, h3, hxa, htopL⟩ := hMatchStep m hvm
    obtain ⟨hnodes, hedges, hsrc, htgt, hnlbl, hnmk, helbl, hemk⟩ :=
      hpo.of_reRootOnly hvm
        (fun uL huL ↦ by
          simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huL
          rcases huL with rfl | rfl | rfl
          · exact ⟨rNode 1 [.intVar "n"] (.exact .grey) false, by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 2 [.intVar "m"] (.exact .grey) true, by simp, rfl, rfl, rfl⟩
          · exact ⟨rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true, by simp,
              rfl, rfl, rfl⟩)
        (fun uR huR ↦ by
          simp only [ruleGoLeft1_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
          rcases huR with rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoLeft1_lhsEdges, List.mem_singleton] at heL; subst heL
          exact ⟨_, by simp, rfl, rfl, rfl, rfl, rfl⟩)
        (fun eR heR ↦ by
          simp only [ruleGoLeft1_rhsEdges, List.mem_singleton] at heR; subst heR
          simp [Rule.mem_lhsEdgeIds])
        (fun eL heL ↦ by
          simp only [ruleGoLeft1_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
        (fun eL heL ↦ by
          simp only [ruleGoLeft1_lhsEdges, List.mem_singleton] at heL; subst heL
          simp [Rule.mem_lhsNodeIds])
    have hvlMem : m.nodeMap 2 ∈ NodeTree.ids nt :=
      (NodeTree.subtreeAt_spec hsub).2.1
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (NodeTree.mem_ids_of_topId htopL)))
    have hne12 : u ≠ m.nodeMap 2 := fun h ↦ by
      have := hvm.nodeInj (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
        (rNode 2 [.intVar "m"] (.exact .grey) false) (by simp) (h1.trans h)
      simp at this
    have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.1)
    have hiu : instIds[idx]'hs.idx_lt ≠ u := fun h ↦ by
      have := hcurMem.2; rw [h, huMem.2.1] at this; cases this
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt, m.nodeMap 2} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := (hpo.interface_node (rNode 1 [.intVar "n"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "n"] (.exact .grey) false)
          (by simp) rfl).2.2
        simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
        simp [h1, hi, Ne.symm hgu, Ne.symm hiu, hne12]
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := (hpo.interface_node (rNode 2 [.intVar "m"] (.exact .grey) false)
            (by simp) (rNode 2 [.intVar "m"] (.exact .grey) true)
            (by simp) rfl).2.2
          simp only [↓reduceIte, iff_true] at hi
          simp [hi]
        · by_cases hv3 : v = m.nodeMap 3
          · subst hv3
            have hi := (hpo.interface_node (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
              (by simp) (rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true)
              (by simp) rfl).2.2
            simp only [h3, ↓reduceIte, iff_true] at hi
            simp [h3, hi]
          · by_cases hvG : v ∈ G.nodes
            · have hp := (hpo.preserved_node v hvG (fun w hw ↦ by
                simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl <;>
                  [exact Ne.symm hv1; exact Ne.symm hv2; exact Ne.symm hv3])).2.2
              rw [hp, hs.phase_spec.2.1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
              rw [h1] at hv1
              tauto
            · constructor
              · intro h; exact absurd (hnodes ▸ H.roots_sub h) hvG
              · rintro (rfl | rfl | rfl)
                · exact absurd hs.green_mem.1 hvG
                · exact absurd hcurMem.1 hvG
                · exact absurd (hs.bst_nodes _ hvlMem).1 hvG
    refine ⟨hxa, m.nodeMap 2, htopL,
      hs.of_sameGraph hs.idx_lt hnodes hedges hsrc htgt hnlbl hnmk helbl hemk ?_,
      fun _ _ hsd ↦ hsd.of_sameGraph hnodes hedges hsrc htgt hnlbl hnmk hemk⟩
    refine ⟨hvlMem, hroots, ?_, ?_⟩
    · intro v hv; have hvG : v ∈ G.nodes := hnodes ▸ hv
      rw [hnmk v hvG]; exact hs.phase_spec.2.2.1 v hvG
    · intro e he; have heG : e ∈ G.edges := hedges ▸ he
      rw [hemk e heG]; exact hs.phase_spec.2.2.2 e heG

/-- Exact applicability and state transition of `ruleAddLeaf` at a search-path stopping node. -/
public theorem ruleAddLeaf_spec {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u : ℕ} {x a : ℤ} {nt l r : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .insert x)
    (hpath : NodeTree.OnSearchPath x u nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r))
    (hstop : (x < a ∧ l = .nil) ∨ (a < x ∧ r = .nil)) :
    RuleApplicable ruleAddLeaf G ∧
    (∀ H, RuleStep ruleAddLeaf G H →
      ∃ w, w ∉ NodeTree.ids nt ∧
        GraphState H instIds ops idx g (NodeTree.insertWithId w x nt) .quiescent ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have huMem := hs.bst_nodes u hs.phase_spec.1
  have huKey : NodeTree.keyAt u nt = some a := NodeTree.keyAt_of_subtreeAt_node hsub
  have huLbl : G.nodeLabel u = [.int a] := by simpa [huKey] using huMem.2.2
  have hcurMem := hs.inst.mem_nodes _ (List.getElem_mem hs.idx_lt)
  have hcurLbl : G.nodeLabel (instIds[idx]'hs.idx_lt) = [.char 'i', .int x] := by
    have := hs.inst.labels idx (hs.inst.len_eq ▸ hs.idx_lt)
    rw [hop] at this; exact this
  have hui : u ≠ instIds[idx]'hs.idx_lt := fun h ↦ by
    have := huMem.2.1; rw [h, hcurMem.2] at this; cases this
  have hgu : g ≠ u := fun h ↦ hs.green_notMem_nt (h ▸ hs.phase_spec.1)
  constructor
  · let env : Env := { Env.default with intVal := fun s ↦ if s = "x" then a else x }
    let m : Match := ⟨env, fun id ↦ if id = 1 then u else instIds[idx]'hs.idx_lt, fun _ ↦ 0⟩
    have hvm : ValidMatch ruleAddLeaf G m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro v hv; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hv
        rcases hv with rfl | rfl <;> [exact huMem.1; exact hcurMem.1]
      · intro v1 h1 v2 h2 heq
        simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · exact absurd heq hui
        · exact absurd heq.symm hui
        · rfl
      · intro v hv; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hv
        rcases hv with rfl | rfl
        · simpa [m, env] using huLbl
        · simpa [m, env] using hcurLbl
      · intro v hv; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hv
        rcases hv with rfl | rfl <;> [exact huMem.2.1; exact hcurMem.2]
      · intro v hv _; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hv
        rcases hv with rfl | rfl <;> (rw [hs.phase_spec.2.1]; simp [m])
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro v hv hnotR; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hv
        rcases hv with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    exact RuleApplicable.of_validMatch
      (wellFormed_repairedRules ruleAddLeaf (by simp)) hvm
  · intro H ⟨m, alloc, hvm, hpo⟩
    have h1 : m.nodeMap 1 = u :=
      hs.rooted_grey_eq (Or.inl rfl)
        (hvm.nodeRoot (rNode 1 [.intVar "x"] (.exact .grey) true) (by simp) rfl)
        (hvm.nodeMark (rNode 1 [.intVar "x"] (.exact .grey) true) (by simp))
    have h2 : m.nodeMap 2 = instIds[idx]'hs.idx_lt :=
      hs.rooted_none_eq
        (hvm.nodeRoot (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
          (by simp) rfl)
        (hvm.nodeMark (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
          (by simp))
    have haEq : m.env.intVal "a" = x := by
      have hlb := hvm.nodeLabel (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
        (by simp)
      rw [h2, hcurLbl] at hlb
      simp [List.cons.injEq, Atom.int.injEq] at hlb
      exact hlb.symm
    let w := alloc.newNode 3
    let eNew := alloc.newEdge 1
    have hwFresh : w ∉ G.nodes :=
      alloc.newNode_fresh (rNode 3 [.intVar "a"] (.exact .grey) false)
        (by simp) (by simp [Rule.mem_lhsNodeIds])
    have hwNotNt : w ∉ NodeTree.ids nt := fun h ↦ hwFresh (hs.bst_nodes w h).1
    have heFresh : eNew ∉ G.edges :=
      alloc.newEdge_fresh (rEdge 1 1 3) (by simp)
        (by simp [Rule.mem_lhsEdgeIds])
    have hwSpec := hpo.created_node (rNode 3 [.intVar "a"] (.exact .grey) false)
      (by simp) (by simp [Rule.mem_lhsNodeIds])
    have heSpec := hpo.created_edge (rEdge 1 1 3) (by simp)
      (by simp [Rule.mem_lhsEdgeIds])
    have hnodes : H.nodes = insert w G.nodes := by
      ext v; rw [hpo.nodes_eq]; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds, w]; tauto
    have hedges : H.edges = insert eNew G.edges := by
      ext e; rw [hpo.edges_eq]; simp [Rule.mem_lhsEdgeIds, eNew]; tauto
    have hpresN : ∀ v ∈ G.nodes, H.nodeLabel v = G.nodeLabel v ∧ H.nodeMark v = G.nodeMark v := by
      intro v hv
      by_cases hv1 : v = m.nodeMap 1
      · subst hv1
        have hi := hpo.interface_node (rNode 1 [.intVar "x"] (.exact .grey) true)
          (by simp) (rNode 1 [.intVar "x"] (.exact .grey) false)
          (by simp) rfl
        exact ⟨hi.1.trans (hvm.nodeLabel (rNode 1 [.intVar "x"] (.exact .grey) true)
            (by simp)).symm,
          hi.2.1.trans (hvm.nodeMark (rNode 1 [.intVar "x"] (.exact .grey) true)
            (by simp)).symm⟩
      · by_cases hv2 : v = m.nodeMap 2
        · subst hv2
          have hi := hpo.interface_node (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
            (by simp) (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
            (by simp) rfl
          exact ⟨hi.1.trans (hvm.nodeLabel (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
              (by simp)).symm,
            hi.2.1.trans (hvm.nodeMark (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true)
              (by simp)).symm⟩
        · have hp := hpo.preserved_node v hv (fun z hz ↦ by
            simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> [exact Ne.symm hv1; exact Ne.symm hv2])
          exact ⟨hp.1, hp.2.1⟩
    have hpresE : ∀ e ∈ G.edges, H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
        H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e :=
      fun e he ↦ hpo.preserved_edge e he (fun re hre ↦ by simp at hre)
    have hroots : H.roots = {g, instIds[idx]'hs.idx_lt} := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hvw : v = w
      · subst hvw
        have hnw : w ∉ H.roots := by rw [hwSpec.2.2]; simp
        refine ⟨fun h ↦ absurd h hnw, ?_⟩
        rintro (h | h)
        · exact absurd (h ▸ hs.green_mem.1) hwFresh
        · exact absurd (h ▸ hcurMem.1) hwFresh
      · by_cases hv1 : v = u
        · subst hv1
          have hi := (hpo.interface_node (rNode 1 [.intVar "x"] (.exact .grey) true)
            (by simp) (rNode 1 [.intVar "x"] (.exact .grey) false)
            (by simp) rfl).2.2
          simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false] at hi
          simp [hi, Ne.symm hgu, hui]
        · by_cases hv2 : v = instIds[idx]'hs.idx_lt
          · subst hv2
            have hi := (hpo.interface_node
              (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true) (by simp)
              (rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true) (by simp)
              rfl).2.2
            simp only [h2, ↓reduceIte, iff_true] at hi
            simp [hi]
          · by_cases hvG : v ∈ G.nodes
            · have hp := (hpo.preserved_node v hvG (fun z hz ↦ by
                simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl <;> [rw [h1]; rw [h2]] <;>
                  [exact Ne.symm hv1; exact Ne.symm hv2])).2.2
              rw [hp, hs.phase_spec.2.1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
              tauto
            · constructor
              · intro h
                have hvH := H.roots_sub h
                rw [hnodes, Finset.mem_insert] at hvH
                exact absurd (hvH.resolve_left hvw) hvG
              · rintro (rfl | rfl)
                · exact absurd hs.green_mem.1 hvG
                · exact absurd hcurMem.1 hvG
    have hins :=
      NodeTree.insertWithId_at_searchStop (g := g) (w := w) hs.nt_distinct hpath hsub hstop
    refine ⟨w, hwNotNt, hs.of_addGreyLeaf hwFresh heFresh hnodes hedges hpresN hpresE
      ⟨by simpa [haEq] using hwSpec.1, hwSpec.2.1⟩
      ⟨by simpa [Rule.mem_lhsNodeIds, h1] using heSpec.1,
       by simpa [Rule.mem_lhsNodeIds, w] using heSpec.2.1,
       heSpec.2.2.1, heSpec.2.2.2⟩
      (NodeTree.idsDistinct_insertWithId hs.nt_distinct hwNotNt)
      hins.1 hins.2.2
      (fun v _ ↦ NodeTree.keyAt_insertWithId hs.nt_distinct hwNotNt hpath hsub hstop v)
      hroots hs.phase_spec.2.2.1 hs.phase_spec.2.2.2⟩


end Papers.arxiv_2601_03897

end
