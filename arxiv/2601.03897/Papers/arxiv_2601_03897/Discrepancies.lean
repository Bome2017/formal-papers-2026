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

public import Papers.arxiv_2601_03897.Program
public import Papers.arxiv_2601_03897.Invariant

/-!
# Formal Counterexamples to Presentation Discrepancies in Figures 2 and 3

This module provides concrete, `0-sorry` compiling counterexample theorems under standard Lean
axioms documenting four presentation discrepancies in the printed GP 2 rules and program of
Figures 2 and 3 of `arXiv:2601.03897` (`main.tex:109-601`).

## Main results

- `literal_deleteMidl_overwrites_child_key`: literal `delete_midl` (`main.tex:384`) relabels the
  surviving child node `3` with deleted key `y` instead of preserving `z`.
- `literal_delete_removes_nonexistent_key`: literal `Delete` (`main.tex:120-121`) lacks a key
  match check and removes an unrelated node when the requested key is absent.
- `literal_search_leaves_root_corrupts_next_insert`: literal `Search` (`main.tex:119, 252`) leaves
  the visited BST node rooted, permitting a subsequent `Insert` to attach a child in the wrong
  subtree.
- `literal_break_aborts_main_loop`: `break` inside literal `Search` (`main.tex:119`) exits
  `Main`'s enclosing `!` loop on an empty tree, skipping subsequent instructions.
-/

public section

namespace Papers.arxiv_2601_03897

/-! ### Compiling Counterexamples to the Four Literal Figure 2–3 Discrepancies -/

/-- Counterexample 1 (`main.tex:384`, `delete_midl`):
On the valid 2-node BST `green(0) -> 5*(1) -> 2(2)` (where node `1` holding `5` is rooted for
deletion and has `outdeg = 1`), applying the literal Figure 3 rule `ruleDeleteMidlLiteral`
overwrites surviving child node `2`'s label from `[.int 2]` to `[.int 5]` and leaves deleted
node `1` rooted. -/
public theorem literal_deleteMidl_overwrites_child_key :
    ∃ (G H : HostGraph),
      G.nodes = {0, 1, 2} ∧ G.edges = {10, 11} ∧
      G.src 10 = 0 ∧ G.tgt 10 = 1 ∧ G.edgeMark 10 = .none ∧
      G.src 11 = 1 ∧ G.tgt 11 = 2 ∧ G.edgeMark 11 = .none ∧
      G.nodeMark 0 = .green ∧ G.nodeMark 1 = .grey ∧ G.nodeMark 2 = .grey ∧
      G.nodeLabel 1 = [.int 5] ∧ G.nodeLabel 2 = [.int 2] ∧
      G.roots = {1} ∧ G.outDeg 1 = 1 ∧
      RuleStep ruleDeleteMidlLiteral G H ∧
      H.nodeLabel 2 = [.int 5] ∧ 1 ∈ H.roots := by
  let G : HostGraph :=
    { nodes := {0, 1, 2}
      edges := {10, 11}
      src := fun e ↦ if e = 10 then 0 else if e = 11 then 1 else 0
      tgt := fun e ↦ if e = 10 then 1 else if e = 11 then 2 else 0
      nodeLabel := fun v ↦ if v = 1 then [.int 5] else if v = 2 then [.int 2] else []
      nodeMark := fun v ↦ if v = 0 then .green else .grey
      roots := {1}
      edgeLabel := fun _ ↦ []
      edgeMark := fun _ ↦ .none
      src_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he ⊢; rcases he with rfl | rfl <;> simp
      tgt_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he ⊢; rcases he with rfl | rfl <;> simp
      roots_sub := by decide }
  have hout1 : G.outDeg 1 = 1 := by
    have : G.outEdges 1 = {11} := by
      ext e
      simp only [G, HostGraph.mem_outEdges, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩ <;> simp at h ⊢
      · rintro rfl; simp
    simp [HostGraph.outDeg_eq_card_outEdges, this]
  let m : Match :=
    { env :=
        { intVal := fun _ ↦ 0
          charVal := fun _ ↦ 'd'
          listVal := fun s ↦ if s = "y" then [.int 5] else if s = "z" then [.int 2] else [] }
      nodeMap := fun id ↦ if id = 1 then 0 else if id = 2 then 1 else 2
      edgeMap := fun id ↦ if id = 1 then 10 else 11 }
  have hvm : ValidMatch ruleDeleteMidlLiteral G m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [ruleDeleteMidlLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
      or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [G, m]
    · intro u hu v hv heq
      simp only [ruleDeleteMidlLiteral_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [m] at heq ⊢
    · intro u hu; simp only [ruleDeleteMidlLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
      or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [G, m]
    · intro u hu; simp only [ruleDeleteMidlLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
      or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [G, m]
    · intro u hu hr; simp only [ruleDeleteMidlLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
      or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [G, m] at hr ⊢
    · intro e he; simp only [ruleDeleteMidlLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
      or_false] at he
      rcases he with rfl | rfl <;> simp [G, m]
    · intro e₁ he₁ e₂ he₂ heq
      simp only [ruleDeleteMidlLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> simp [m] at heq ⊢
    · intro e he; simp only [ruleDeleteMidlLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
      or_false] at he
      rcases he with rfl | rfl <;> simp [G, m]
    · intro e he; simp only [ruleDeleteMidlLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
      or_false] at he
      rcases he with rfl | rfl <;> simp [G, m]
    · intro e he; simp only [ruleDeleteMidlLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
      or_false] at he
      rcases he with rfl | rfl <;> simp [G]
    · intro e he; simp only [ruleDeleteMidlLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
      or_false] at he
      rcases he with rfl | rfl <;> simp [G]
    · intro u hu hnotR
      simp only [ruleDeleteMidlLiteral_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · simpa [m] using hout1
  let alloc := canonicalFreshAlloc ruleDeleteMidlLiteral G
  let H := buildPushout ruleDeleteMidlLiteral G m alloc wellFormed_literalRules.2.2.2.2 hvm
  have hpo := buildPushout_spec ruleDeleteMidlLiteral G m alloc wellFormed_literalRules.2.2.2.2 hvm
  have hlbl2 : H.nodeLabel 2 = [.int 5] := by
    have h3 := hpo.interface_node (rNode 3 [.listVar "z"] (.exact .grey) false)
      (by simp)
      (rNode 3 [.listVar "y"] (.exact .grey) false) (by simp) rfl
    simpa [m] using h3.1
  have hroot1 : 1 ∈ H.roots := by
    have h2 := hpo.interface_node (rNode 2 [.listVar "y"] (.exact .grey) true)
      (by simp)
      (rNode 2 [.listVar "y"] (.exact .grey) true) (by simp) rfl
    simpa [m] using h2.2.2
  exact ⟨G, H, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hout1,
    ⟨m, alloc, hvm, hpo⟩, hlbl2, hroot1⟩

/-- Counterexample 2 (`main.tex:120-121, 360-370`, `Delete` missing key-equality guard):
On the valid 1-node BST `{5}` with instruction `"d":7` (deleting absent key `7`), the literal
procedure `literalDeleteProg` terminates with `.ok H` having `H.outDeg 0 = 0` on the green node
`0` — disconnecting node `5` even though `7` is not in the BST. -/
public theorem literal_delete_removes_nonexistent_key :
    ∃ (G H : HostGraph) (s w : ℕ),
      G.nodes = {0, 1, 2} ∧ G.edges = {10} ∧
      G.src 10 = 0 ∧ G.tgt 10 = 1 ∧ G.edgeMark 10 = .none ∧
      G.nodeMark 0 = .green ∧ G.nodeMark 1 = .grey ∧ G.nodeMark 2 = .none ∧
      G.nodeLabel 1 = [.int 5] ∧ G.nodeLabel 2 = Op.toLabel (.delete 7) ∧
      G.roots = {2} ∧ G.outDeg 0 = 1 ∧
      Eval rootedMatchWork literalDeleteProg G (.ok H) s w ∧
      H.outDeg 0 = 0 := by
  let G : HostGraph :=
    { nodes := {0, 1, 2}
      edges := {10}
      src := fun _ ↦ 0
      tgt := fun _ ↦ 1
      nodeLabel := fun v ↦ if v = 1 then [.int 5] else if v = 2 then [.char 'd', .int 7] else []
      nodeMark := fun v ↦ if v = 0 then .green else if v = 1 then .grey else .none
      roots := {2}
      edgeLabel := fun _ ↦ []
      edgeMark := fun _ ↦ .none
      src_mem := by intro e he; simp only [Finset.mem_singleton] at he; subst he; simp
      tgt_mem := by intro e he; simp only [Finset.mem_singleton] at he; subst he; simp
      roots_sub := by decide }
  let G1 : HostGraph :=
    { G with roots := {1, 2}, roots_sub := by decide }
  let H : HostGraph :=
    { G1 with
      edges := ∅
      src_mem := fun _ h ↦ (Finset.notMem_empty _ h).elim
      tgt_mem := fun _ h ↦ (Finset.notMem_empty _ h).elim }
  have hstepRoot : RuleStep ruleRootLiteral G G1 := by
    let m : Match :=
      { env := { Env.default with intVal := fun _ ↦ 5 }
        nodeMap := fun id ↦ if id = 1 then 0 else 1
        edgeMap := fun _ ↦ 10 }
    let alloc := canonicalFreshAlloc ruleRootLiteral G
    refine ⟨m, alloc, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G, m]
      · intro u hu v hv heq
        simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G, m]
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G, m]
      · intro u hu hr; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp at hr
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G, m]
      · intro e₁ he₁ e₂ he₂ _
        simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
        subst he₁; subst he₂; rfl
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G]
      · intro u hu hnotR
        simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G, G1, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [G, G1, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL uR huR hid
        simp only [ruleRootLiteral_lhsNodes, ruleRootLiteral_rhsNodes, List.mem_cons,
          List.not_mem_nil, or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;>
          simp [G, G1, m] at hid ⊢
      · intro uR huR hnotL
        simp only [ruleRootLiteral_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v hv hnot
        simp only [G, G1, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · exact absurd rfl (hnot (rNode 1 [] (.exact .green) false) (by simp))
        · exact absurd rfl (hnot (rNode 2 [.intVar "a"] (.exact .grey) false)
            (by simp))
        · simp
      · intro eL heL eR heR _
        simp only [ruleRootLiteral_lhsEdges, ruleRootLiteral_rhsEdges, List.mem_cons,
          List.not_mem_nil, or_false] at heL heR
        subst heL; subst heR
        simp [G, G1, m, Rule.mem_lhsNodeIds]
      · intro eR heR hnotL
        simp only [ruleRootLiteral_rhsEdges, List.mem_cons, List.not_mem_nil, or_false] at heR
        subst heR; simp [Rule.mem_lhsEdgeIds] at hnotL
      · intro e he hnot
        simp only [G, Finset.mem_singleton] at he
        exact absurd he.symm (hnot (rEdge 1 1 2) (by simp))
  have hnoGo : ∀ r ∈ [ruleGoRight1, ruleGoLeft1], ¬ RuleApplicable r G1 := by
    intro r hr ⟨_, m, _, hvm, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have he := hvm.edgeMem (rEdge 1 1 2) (by simp)
      have hs := hvm.edgeSrc (rEdge 1 1 2) (by simp)
      have hm1 := hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
      simp only [G1, G, Finset.mem_singleton] at he
      rw [he] at hs
      simp [G1, G, ← hs] at hm1
    · have he := hvm.edgeMem (rEdge 1 1 2) (by simp)
      have hs := hvm.edgeSrc (rEdge 1 1 2) (by simp)
      have hm1 := hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
      simp only [G1, G, Finset.mem_singleton] at he
      rw [he] at hs
      simp [G1, G, ← hs] at hm1
  have hstepDel : RuleStep ruleDeleteLeafLiteral G1 H := by
    let m : Match :=
      { env := { Env.default with listVal := fun s ↦ if s = "y" then [.int 5] else [] }
        nodeMap := fun id ↦ if id = 1 then 0 else 1
        edgeMap := fun _ ↦ 10 }
    let alloc := canonicalFreshAlloc ruleDeleteLeafLiteral G1
    have hout1 : G1.outDeg 1 = 0 := by
      rw [HostGraph.outDeg_eq_zero_iff]
      intro e he
      simp [G1, G] at he ⊢
    refine ⟨m, alloc, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [ruleDeleteLeafLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G1, G, m]
      · intro u hu v hv heq
        simp only [ruleDeleteLeafLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleDeleteLeafLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G1, G, m]
      · intro u hu; simp only [ruleDeleteLeafLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G1, G, m]
      · intro u hu hr; simp only [ruleDeleteLeafLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G1, m] at hr ⊢
      · intro e he; simp only [ruleDeleteLeafLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G1, G, m]
      · intro e₁ he₁ e₂ he₂ _
        simp only [ruleDeleteLeafLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he₁ he₂
        subst he₁; subst he₂; rfl
      · intro e he; simp only [ruleDeleteLeafLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G1, G, m]
      · intro e he; simp only [ruleDeleteLeafLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G1, G, m]
      · intro e he; simp only [ruleDeleteLeafLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G1, G]
      · intro e he; simp only [ruleDeleteLeafLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
        subst he; simp [G1, G]
      · intro u hu hnotR
        simp only [ruleDeleteLeafLiteral_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      · simpa [m] using hout1
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [H, G1, G, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [H, G1, G, m, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds, eq_comm]
      · intro uL huL uR huR hid
        simp only [ruleDeleteLeafLiteral_lhsNodes, ruleDeleteLeafLiteral_rhsNodes, List.mem_cons,
          List.not_mem_nil, or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;>
          simp [H, G1, G, m] at hid ⊢
      · intro uR huR hnotL
        simp only [ruleDeleteLeafLiteral_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v hv hnot
        simp only [H, G1, G, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · exact absurd rfl (hnot (rNode 1 [.listVar "x"] .any false)
            (by simp))
        · exact absurd rfl (hnot (rNode 2 [.listVar "y"] (.exact .grey) true)
            (by simp))
        · simp
      · intro _ _ eR heR _; simp at heR
      · intro eR heR _; simp at heR
      · intro e he hnot
        simp only [G1, G, Finset.mem_singleton] at he
        exact absurd he.symm (hnot (rEdge 1 1 2) (by simp))
  have heval : Eval rootedMatchWork literalDeleteProg G (.ok H) _ _ :=
    .seqOk (.tryOk (.ruleOk hstepRoot) (.skip G1)) <|
    .seqOk (.loopFail (.ruleSetFail hnoGo)) <|
    .tryOk (.tryOk (.ruleOk hstepDel) (.skip H)) (.skip H)
  have houtG : G.outDeg 0 = 1 := by
    have : G.outEdges 0 = {10} := by ext e; simp [G, HostGraph.mem_outEdges]
    simp [HostGraph.outDeg_eq_card_outEdges, this]
  have houtH : H.outDeg 0 = 0 := by
    have : H.outEdges 0 = ∅ := by ext e; simp [H, HostGraph.mem_outEdges]
    simp [HostGraph.outDeg_eq_card_outEdges, this]
  exact ⟨G, H, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, houtG, heval, houtH⟩

/-- Counterexample 3 (`main.tex:119, 252`, `Search` leaving the visited BST node rooted):
Starting from the valid 2-node BST `green(0) -> 5(1) -> 2(2)` with instruction sequence
`"s":2(3, rooted) -> "i":7(4)`, executing `literalSearchProg; next_op; literalInsertProg` admits
a valid GP 2 derivation in which `Search` leaves node `2` rooted and `add_leaf` during `"i":7`
attaches a new node labelled `7` as a child of node `2` (placing `7 > 5` inside the left subtree
of `5`, violating the BST invariant). -/
public theorem literal_search_leaves_root_corrupts_next_insert :
    ∃ (G H : HostGraph) (s w v7 e27 : ℕ),
      G.nodes = {0, 1, 2, 3, 4} ∧ G.edges = {10, 11, 12} ∧
      G.src 10 = 0 ∧ G.tgt 10 = 1 ∧ G.edgeMark 10 = .none ∧
      G.src 11 = 1 ∧ G.tgt 11 = 2 ∧ G.edgeMark 11 = .none ∧
      G.src 12 = 3 ∧ G.tgt 12 = 4 ∧ G.edgeMark 12 = .none ∧
      G.nodeMark 0 = .green ∧ G.nodeMark 1 = .grey ∧ G.nodeMark 2 = .grey ∧
      G.nodeMark 3 = .none ∧ G.nodeMark 4 = .none ∧
      G.nodeLabel 1 = [.int 5] ∧ G.nodeLabel 2 = [.int 2] ∧
      G.nodeLabel 3 = Op.toLabel (.search 2) ∧ G.nodeLabel 4 = Op.toLabel (.insert 7) ∧
      G.roots = {3} ∧
      Eval rootedMatchWork
        (.seq literalSearchProg (.seq (.rule ruleNextOp) literalInsertProg)) G (.ok H) s w ∧
      v7 ∈ H.nodes ∧ H.nodeLabel v7 = [.int 7] ∧
      e27 ∈ H.edges ∧ H.src e27 = 2 ∧ H.tgt e27 = v7 ∧ H.edgeMark e27 = .none := by
  let G : HostGraph :=
    { nodes := {0, 1, 2, 3, 4}
      edges := {10, 11, 12}
      src := fun e ↦ if e = 10 then 0 else if e = 11 then 1 else if e = 12 then 3 else 0
      tgt := fun e ↦ if e = 10 then 1 else if e = 11 then 2 else if e = 12 then 4 else 0
      nodeLabel := fun v ↦
        if v = 1 then [.int 5]
        else if v = 2 then [.int 2]
        else if v = 3 then [.char 's', .int 2]
        else if v = 4 then [.char 'i', .int 7]
        else []
      nodeMark := fun v ↦
        if v = 0 then .green else if v = 1 ∨ v = 2 then .grey else .none
      roots := {3}
      edgeLabel := fun _ ↦ []
      edgeMark := fun _ ↦ .none
      src_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he ⊢; rcases he with rfl | rfl | rfl <;> simp
      tgt_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he ⊢; rcases he with rfl | rfl | rfl <;> simp
      roots_sub := by decide }
  -- Step 1: root(5) roots node 1
  let G1 : HostGraph := { G with roots := {1, 3}, roots_sub := by decide }
  -- Step 2: go_left1 moves root from 1 to 2
  let G2 : HostGraph := { G with roots := {2, 3}, roots_sub := by decide }
  -- Step 3: match adds dashed edge 13: 3 -> 2, leaving 2 rooted!
  let G3 : HostGraph :=
    { G2 with
      edges := {10, 11, 12, 13}
      src := fun e ↦ if e = 13 then 3 else G.src e
      tgt := fun e ↦ if e = 13 then 2 else G.tgt e
      edgeMark := fun e ↦ if e = 13 then .dashed else .none
      src_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl <;> simp [G2, G]
      tgt_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl <;> simp [G2, G] }
  -- Step 4: next_op moves instruction root 3 -> 4, leaving grey node 2 rooted!
  let G4 : HostGraph := { G3 with roots := {2, 4}, roots_sub := by decide }
  -- Step 5: root(5) on "i":7 roots node 1 as well, so BOTH 1 and 2 are rooted!
  let G5 : HostGraph := { G4 with roots := {1, 2, 4}, roots_sub := by decide }
  -- Step 6: add_leaf matches rooted grey node 2 (instead of 1!) and attaches node 5 (key 7) to 2!
  let H : HostGraph :=
    { nodes := {0, 1, 2, 3, 4, 5}
      edges := {10, 11, 12, 13, 14}
      src := fun e ↦ if e = 14 then 2 else G3.src e
      tgt := fun e ↦ if e = 14 then 5 else G3.tgt e
      nodeLabel := fun v ↦ if v = 5 then [.int 7] else G.nodeLabel v
      nodeMark := fun v ↦ if v = 5 then .grey else G.nodeMark v
      roots := {1, 4}
      edgeLabel := fun _ ↦ []
      edgeMark := fun e ↦ if e = 14 then .none else G3.edgeMark e
      src_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he ⊢; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [G3, G]
      tgt_mem := by intro e he; simp only [Finset.mem_insert,
        Finset.mem_singleton] at he ⊢; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [G3, G]
      roots_sub := by decide }
  -- Verify each rule step cleanly.
  have h1 : RuleStep ruleRootLiteral G G1 := by
    let m : Match := ⟨{ Env.default with intVal := fun _ ↦ 5 },
      fun id ↦ if id = 1 then 0 else 1, fun _ ↦ 10⟩
    refine ⟨m, canonicalFreshAlloc ruleRootLiteral G, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G, m]
      · intro u hu v hv heq; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G, m]
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G, m]
      · intro u hu hr; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp at hr
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G, m]
      · intro e₁ he₁ e₂ he₂ _; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he₁ he₂; subst he₁; subst he₂; rfl
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G]
      · intro u hu hnotR; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G1, G, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [G1, G, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL uR huR hid
        simp only [ruleRootLiteral_lhsNodes, ruleRootLiteral_rhsNodes, List.mem_cons,
          List.not_mem_nil, or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;>
          simp [G1, G, m] at hid ⊢
      · intro uR huR hnotL; simp only [ruleRootLiteral_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v hv hnot
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl (hnot (rNode 1 [] (.exact .green) false) (by simp))
        · exact absurd rfl (hnot (rNode 2 [.intVar "a"] (.exact .grey) false)
            (by simp))
        · simp [G1, G]
        · simp [G1, G]
        · simp [G1, G]
      · intro eL heL eR heR _; simp only [ruleRootLiteral_lhsEdges, ruleRootLiteral_rhsEdges,
        List.mem_cons, List.not_mem_nil, or_false] at heL heR
        subst heL; subst heR; simp [G1, G, m, Rule.mem_lhsNodeIds]
      · intro eR heR hnotL; simp only [ruleRootLiteral_rhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at heR
        subst heR; simp [Rule.mem_lhsEdgeIds] at hnotL
      · intro e _ _; simp [G1, G]
  have h2 : RuleStep ruleGoLeft1 G1 G2 := by
    let m : Match :=
      ⟨{ intVal := fun s ↦ if s = "n" then 5 else 2, charVal := fun _ ↦ 's', listVal :=
        fun _ ↦ [] },
       fun id ↦ if id = 1 then 1 else if id = 2 then 2 else 3, fun _ ↦ 11⟩
    refine ⟨m, canonicalFreshAlloc ruleGoLeft1 G1, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl <;> simp [G1, G, m]
      · intro u hu v hv heq; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl <;> simp [G1, G, m]
      · intro u hu; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl <;> simp [G1, G, m]
      · intro u hu hr; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl <;> simp [G1, m] at hr ⊢
      · intro e he; simp only [ruleGoLeft1_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G1, G, m]
      · intro e₁ he₁ e₂ he₂ _; simp only [ruleGoLeft1_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he₁ he₂; subst he₁; subst he₂; rfl
      · intro e he; simp only [ruleGoLeft1_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G1, G, m]
      · intro e he; simp only [ruleGoLeft1_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G1, G, m]
      · intro e he; simp only [ruleGoLeft1_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G1, G]
      · intro e he; simp only [ruleGoLeft1_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G1, G]
      · intro u hu hnotR; simp only [ruleGoLeft1_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
      · simp [m]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G2, G1, G, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [G2, G1, G, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL uR huR hid
        simp only [ruleGoLeft1_lhsNodes, ruleGoLeft1_rhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at huL huR
        rcases huL with rfl | rfl | rfl <;> rcases huR with rfl | rfl | rfl <;>
          simp [G2, G, m] at hid ⊢
      · intro uR huR hnotL; simp only [ruleGoLeft1_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huR
        rcases huR with rfl | rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v hv hnot
        simp only [G1, G, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · simp [G2, G1, G]
        · exact absurd rfl (hnot (rNode 1 [.intVar "n"] (.exact .grey) true)
            (by simp))
        · exact absurd rfl (hnot (rNode 2 [.intVar "m"] (.exact .grey) false)
            (by simp))
        · exact absurd rfl (hnot (rNode 3 [.charVar "o",
          .intVar "x"] (.exact .none) true) (by simp))
        · simp [G2, G1, G]
      · intro eL heL eR heR _; simp only [ruleGoLeft1_lhsEdges, ruleGoLeft1_rhsEdges, List.mem_cons,
        List.not_mem_nil, or_false] at heL heR
        subst heL; subst heR; simp [G2, G, m, Rule.mem_lhsNodeIds]
      · intro eR heR hnotL; simp only [ruleGoLeft1_rhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at heR
        subst heR; simp [Rule.mem_lhsEdgeIds] at hnotL
      · intro e _ _; simp [G2, G1, G]
  have hnoGoG2 : ∀ r ∈ [ruleGoRight1, ruleGoLeft1], ¬ RuleApplicable r G2 := by
    intro r hr ⟨_, m, _, hvm, _⟩
    have hr1 : m.nodeMap 1 ∈ G2.roots := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hvm.nodeRoot (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp) rfl
      · rcases List.mem_singleton.mp hr' with rfl
        exact hvm.nodeRoot (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp) rfl
    have hm1 : G2.nodeMark (m.nodeMap 1) = .grey := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
      · rcases List.mem_singleton.mp hr' with rfl
        exact hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
    simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hr1
    have h1eq : m.nodeMap 1 = 2 := by
      rcases hr1 with h | h
      · exact h
      · rw [h] at hm1; simp [G2, G] at hm1
    have he : m.edgeMap 1 ∈ G2.edges := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hvm.edgeMem (rEdge 1 1 2) (by simp)
      · rcases List.mem_singleton.mp hr' with rfl
        exact hvm.edgeMem (rEdge 1 1 2) (by simp)
    have hs : G2.src (m.edgeMap 1) = 2 := by
      rw [← h1eq]
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hvm.edgeSrc (rEdge 1 1 2) (by simp)
      · rcases List.mem_singleton.mp hr' with rfl
        exact hvm.edgeSrc (rEdge 1 1 2) (by simp)
    simp only [G2, G, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h <;> simp [G2, G, h] at hs
  have h3 : RuleStep ruleMatch G2 G3 := by
    let m : Match := ⟨{ intVal := fun _ ↦ 2, charVal := fun _ ↦ 's', listVal := fun _ ↦ [] },
      fun id ↦ if id = 1 then 2 else 3, fun _ ↦ 0⟩
    let alloc : FreshAlloc ruleMatch G2 :=
      { newNode := fun id ↦ 100 + id
        newEdge := fun _ ↦ 13
        newNode_fresh := by
          intro u hu hnotL
          simp only [ruleMatch_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
        newNode_inj := by
          intro u hu hnotL
          simp only [ruleMatch_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
        newEdge_fresh := by
          intro e he _
          simp only [ruleMatch_rhsEdges, List.mem_singleton] at he; subst he; decide
        newEdge_inj := by
          intro e₁ he₁ _ e₂ he₂ _ _
          simp only [ruleMatch_rhsEdges, List.mem_singleton] at he₁ he₂; subst he₁; subst he₂; rfl }
    refine ⟨m, alloc, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [G2, G, m]
      · intro u hu v hv heq; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [G2, G, m]
      · intro u hu; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [G2, G, m]
      · intro u hu hr; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G2, m] at hr ⊢
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro u hu hnotR; simp only [ruleMatch_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G3, G2, G, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [G3, G2, G, alloc, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]; tauto
      · intro uL huL uR huR hid
        simp only [ruleMatch_lhsNodes, ruleMatch_rhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;>
          simp [G3, G2, G, m] at hid ⊢
      · intro uR huR hnotL; simp only [ruleMatch_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v _ _; simp [G3, G2, G]
      · intro eL heL; simp at heL
      · intro eR heR _; simp only [ruleMatch_rhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at heR
        subst heR; simp [G3, G2, G, alloc, m, Rule.mem_lhsNodeIds]
      · intro e he _
        simp only [G2, G, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp [G3, G2, G]
  have h4 : RuleStep ruleNextOp G3 G4 := by
    let m : Match :=
      ⟨{ Env.default with listVal :=
        fun s ↦ if s = "x" then [.char 's', .int 2] else [.char 'i', .int 7] },
       fun id ↦ if id = 1 then 3 else 4, fun _ ↦ 12⟩
    refine ⟨m, canonicalFreshAlloc ruleNextOp G3, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [G3, G2, G, m]
      · intro u hu v hv heq; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [G3, G2, G, m]
      · intro u hu; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [G3, G2, G, m]
      · intro u hu hr; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G3, G2, m] at hr ⊢
      · intro e he; simp only [ruleNextOp_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G3, m]
      · intro e₁ he₁ e₂ he₂ _; simp only [ruleNextOp_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he₁ he₂; subst he₁; subst he₂; rfl
      · intro e he; simp only [ruleNextOp_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G3, G, m]
      · intro e he; simp only [ruleNextOp_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G3, G, m]
      · intro e he; simp only [ruleNextOp_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G3, G2, G, m]
      · intro e he; simp only [ruleNextOp_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G3, m]
      · intro u hu hnotR; simp only [ruleNextOp_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G4, G3, G2, G, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [G4, G3, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL uR huR hid
        simp only [ruleNextOp_lhsNodes, ruleNextOp_rhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;>
          simp [G4, G3, G2, G, m] at hid ⊢
      · intro uR huR hnotL; simp only [ruleNextOp_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v hv hnot
        simp only [G3, G2, G, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · simp [G4, G3, G2, G]
        · simp [G4, G3, G2, G]
        · simp [G4, G3, G2, G]
        · exact absurd rfl (hnot (rNode 1 [.listVar "x"] (.exact .none) true)
            (by simp))
        · exact absurd rfl (hnot (rNode 2 [.listVar "y"] (.exact .none) false)
            (by simp))
      · intro eL heL eR heR _; simp only [ruleNextOp_lhsEdges, ruleNextOp_rhsEdges, List.mem_cons,
        List.not_mem_nil, or_false] at heL heR
        subst heL; subst heR; simp [G4, G3, G2, G, m, Rule.mem_lhsNodeIds]
      · intro eR heR hnotL; simp only [ruleNextOp_rhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at heR
        subst heR; simp [Rule.mem_lhsEdgeIds] at hnotL
      · intro e _ _; simp [G4, G3]
  have h5 : RuleStep ruleRootLiteral G4 G5 := by
    let m : Match := ⟨{ Env.default with intVal := fun _ ↦ 5 },
      fun id ↦ if id = 1 then 0 else 1, fun _ ↦ 10⟩
    refine ⟨m, canonicalFreshAlloc ruleRootLiteral G4, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G4, G3, G2, G, m]
      · intro u hu v hv heq; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G4, G3, G2, G, m]
      · intro u hu; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G4, G3, G2, G, m]
      · intro u hu hr; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp at hr
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G4, G3, m]
      · intro e₁ he₁ e₂ he₂ _; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he₁ he₂; subst he₁; subst he₂; rfl
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G4, G3, G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G4, G3, G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G4, G3, G2, G, m]
      · intro e he; simp only [ruleRootLiteral_lhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he; subst he; simp [G4, G3, m]
      · intro u hu hnotR; simp only [ruleRootLiteral_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G5, G4, G3, G2, G, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [G5, G4, G3, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL uR huR hid
        simp only [ruleRootLiteral_lhsNodes, ruleRootLiteral_rhsNodes, List.mem_cons,
          List.not_mem_nil, or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl <;>
          simp [G5, G4, G3, G2, G, m] at hid ⊢
      · intro uR huR hnotL; simp only [ruleRootLiteral_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huR
        rcases huR with rfl | rfl <;> simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v hv hnot
        simp only [G4, G3, G2, G, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl (hnot (rNode 1 [] (.exact .green) false) (by simp))
        · exact absurd rfl (hnot (rNode 2 [.intVar "a"] (.exact .grey) false)
            (by simp))
        · simp [G5, G4, G3, G2, G]
        · simp [G5, G4, G3, G2, G]
        · simp [G5, G4, G3, G2, G]
      · intro eL heL eR heR _; simp only [ruleRootLiteral_lhsEdges, ruleRootLiteral_rhsEdges,
        List.mem_cons, List.not_mem_nil, or_false] at heL heR
        subst heL; subst heR; simp [G5, G4, G3, G2, G, m, Rule.mem_lhsNodeIds]
      · intro eR heR hnotL; simp only [ruleRootLiteral_rhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at heR
        subst heR; simp [Rule.mem_lhsEdgeIds] at hnotL
      · intro e _ _; simp [G5, G4]
  have hnoGoG5 : ∀ r ∈ [ruleGoRight1, ruleGoLeft1], ¬ RuleApplicable r G5 := by
    intro r hr ⟨_, m, _, hvm, _⟩
    have hm3 : G5.nodeMark (m.nodeMap 3) = .none ∧ m.nodeMap 3 ∈ G5.roots := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨hvm.nodeMark (rNode 3 [.charVar "o",
        .intVar "x"] (.exact .none) true) (by simp),
               hvm.nodeRoot (rNode 3 [.charVar "o",
                 .intVar "x"] (.exact .none) true) (by simp) rfl⟩
      · rcases List.mem_singleton.mp hr' with rfl
        exact ⟨hvm.nodeMark (rNode 3 [.charVar "o",
          .intVar "x"] (.exact .none) true) (by simp),
               hvm.nodeRoot (rNode 3 [.charVar "o",
                 .intVar "x"] (.exact .none) true) (by simp) rfl⟩
    have h3eq : m.nodeMap 3 = 4 := by
      have hr3 := hm3.2
      simp only [G5, Finset.mem_insert, Finset.mem_singleton] at hr3
      rcases hr3 with h | h | h
      · rw [h] at hm3; simp [G5, G4, G3, G2, G] at hm3
      · rw [h] at hm3; simp [G5, G4, G3, G2, G] at hm3
      · exact h
    have hx7 : m.env.intVal "x" = 7 := by
      have hlbl3 := (by
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hvm.nodeLabel (rNode 3 [.charVar "o",
          .intVar "x"] (.exact .none) true) (by simp)
        · rcases List.mem_singleton.mp hr' with rfl
          exact hvm.nodeLabel (rNode 3 [.charVar "o",
            .intVar "x"] (.exact .none) true) (by simp) :
          G5.nodeLabel (m.nodeMap 3) = [.char (m.env.charVal "o"), .int (m.env.intVal "x")])
      rw [h3eq] at hlbl3
      have hpair : 'i' = m.env.charVal "o" ∧ (7 : ℤ) = m.env.intVal "x" := by
        simpa [G5, G4, G3, G2, G] using hlbl3
      exact hpair.2.symm
    have heMem : m.edgeMap 1 ∈ G5.edges ∧ G5.edgeMark (m.edgeMap 1) = .none ∧
        G5.src (m.edgeMap 1) = m.nodeMap 1 ∧ G5.tgt (m.edgeMap 1) = m.nodeMap 2 := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨hvm.edgeMem (rEdge 1 1 2) (by simp),
               hvm.edgeMark (rEdge 1 1 2) (by simp),
               hvm.edgeSrc (rEdge 1 1 2) (by simp),
               hvm.edgeTgt (rEdge 1 1 2) (by simp)⟩
      · rcases List.mem_singleton.mp hr' with rfl
        exact ⟨hvm.edgeMem (rEdge 1 1 2) (by simp),
               hvm.edgeMark (rEdge 1 1 2) (by simp),
               hvm.edgeSrc (rEdge 1 1 2) (by simp),
               hvm.edgeTgt (rEdge 1 1 2) (by simp)⟩
    have hm1 : G5.nodeMark (m.nodeMap 1) = .grey := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
      · rcases List.mem_singleton.mp hr' with rfl
        exact hvm.nodeMark (rNode 1 [.intVar "n"] (.exact .grey) true) (by simp)
    have he11 : m.edgeMap 1 = 11 := by
      obtain ⟨hm, hmk, hsrc, _⟩ := heMem
      simp only [G5, G4, G3, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · have h0 : m.nodeMap 1 = 0 := by rw [h] at hsrc; simpa [G5, G4, G3, G] using hsrc.symm
        rw [h0] at hm1; simp [G5, G4, G3, G2, G] at hm1
      · exact h
      · have h3 : m.nodeMap 1 = 3 := by rw [h] at hsrc; simpa [G5, G4, G3, G] using hsrc.symm
        rw [h3] at hm1; simp [G5, G4, G3, G2, G] at hm1
      · rw [h] at hmk; simp [G5, G4, G3] at hmk
    have h1eq : m.nodeMap 1 = 1 := by
      have := heMem.2.2.1; rw [he11] at this; simpa [G5, G4, G3, G] using this.symm
    have h2eq : m.nodeMap 2 = 2 := by
      have := heMem.2.2.2; rw [he11] at this; simpa [G5, G4, G3, G] using this.symm
    rcases List.mem_cons.mp hr with rfl | hr'
    · have hcond := hvm.cond
      have hlbl1 := hvm.nodeLabel (rNode 1 [.intVar "n"] (.exact .grey) true)
        (by simp)
      have hlbl2 := hvm.nodeLabel (rNode 2 [.intVar "m"] (.exact .grey) false)
        (by simp)
      rw [h1eq] at hlbl1; rw [h2eq] at hlbl2
      simp [G5, G4, G3, G2, G] at hlbl1 hlbl2
      simp [← hlbl1, ← hlbl2] at hcond
    · rcases List.mem_singleton.mp hr' with rfl
      have hcond := hvm.cond
      have hlbl1 := hvm.nodeLabel (rNode 1 [.intVar "n"] (.exact .grey) true)
        (by simp)
      rw [h1eq] at hlbl1
      simp [G5, G4, G3, G2, G] at hlbl1
      simp [← hlbl1, hx7] at hcond
  have hnoMatchG5 : ¬ RuleApplicable ruleMatch G5 := by
    rintro ⟨_, m, _, hvm, _⟩
    have hm2 := hvm.nodeMark (rNode 2 [.charVar "o",
      .intVar "a"] (.exact .none) true) (by simp)
    have hr2 := hvm.nodeRoot (rNode 2 [.charVar "o",
      .intVar "a"] (.exact .none) true) (by simp) rfl
    have h2eq : m.nodeMap 2 = 4 := by
      simp only [G5, Finset.mem_insert, Finset.mem_singleton] at hr2
      rcases hr2 with h | h | h
      · rw [h] at hm2; simp [G5, G4, G3, G2, G] at hm2
      · rw [h] at hm2; simp [G5, G4, G3, G2, G] at hm2
      · exact h
    have ha7 : m.env.intVal "a" = 7 := by
      have hlbl2 := hvm.nodeLabel (rNode 2 [.charVar "o",
        .intVar "a"] (.exact .none) true) (by simp)
      rw [h2eq] at hlbl2
      have hpair : 'i' = m.env.charVal "o" ∧ (7 : ℤ) = m.env.intVal "a" := by
        simpa [G5, G4, G3, G2, G] using hlbl2
      exact hpair.2.symm
    have hr1 := hvm.nodeRoot (rNode 1 [.intVar "a"] (.exact .grey) true) (by simp) rfl
    have hlbl1 := hvm.nodeLabel (rNode 1 [.intVar "a"] (.exact .grey) true) (by simp)
    simp only [G5, Finset.mem_insert, Finset.mem_singleton] at hr1
    rcases hr1 with h | h | h <;>
      simp [G5, G4, G3, G2, G, h, ha7] at hlbl1
  have h6 : RuleStep ruleAddLeaf G5 H := by
    let m : Match :=
      ⟨{ intVal := fun s ↦ if s = "a" then 7 else 2, charVal := fun _ ↦ 'i', listVal :=
        fun _ ↦ [] },
       fun id ↦ if id = 1 then 2 else 4, fun _ ↦ 0⟩
    let alloc : FreshAlloc ruleAddLeaf G5 :=
      { newNode := fun _ ↦ 5
        newEdge := fun _ ↦ 14
        newNode_fresh := by
          intro u hu hnotL; simp [Rule.mem_lhsNodeIds] at hu hnotL; decide
        newNode_inj := by
          intro u hu hnotL v hv hnotL' _
          simp only [ruleAddLeaf_rhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            simp [Rule.mem_lhsNodeIds] at hnotL hnotL' ⊢
        newEdge_fresh := by
          intro e he _
          simp only [ruleAddLeaf_rhsEdges, List.mem_singleton] at he; subst he; decide
        newEdge_inj := by
          intro e₁ he₁ _ e₂ he₂ _ _
          simp only [ruleAddLeaf_rhsEdges,
            List.mem_singleton] at he₁ he₂; subst he₁; subst he₂; rfl }
    refine ⟨m, alloc, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G5, G4, G3, G2, G, m]
      · intro u hu v hv heq; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [m] at heq ⊢
      · intro u hu; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G5, G4, G3, G2, G, m]
      · intro u hu; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G5, G4, G3, G2, G, m]
      · intro u hu hr; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [G5, m] at hr ⊢
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro u hu hnotR; simp only [ruleAddLeaf_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl <;> simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [H, G5, G4, G3, G2, G, alloc, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]; tauto
      · intro e; simp [H, G5, G4, G3, alloc, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]; tauto
      · intro uL huL uR huR hid
        simp only [ruleAddLeaf_lhsNodes, ruleAddLeaf_rhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at huL huR
        rcases huL with rfl | rfl <;> rcases huR with rfl | rfl | rfl <;>
          simp [H, G, m] at hid ⊢
      · intro uR huR hnotL; simp only [ruleAddLeaf_rhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at huR
        rcases huR with rfl | rfl | rfl
        · simp [Rule.mem_lhsNodeIds] at hnotL
        · simp [Rule.mem_lhsNodeIds] at hnotL
        · simp [H, alloc, m]
      · intro v hv hnot
        simp only [G5, G4, G3, G2, G, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · simp [H, G5, G4, G3, G2, G]
        · simp [H, G5, G4, G3, G2, G]
        · exact absurd rfl (hnot (rNode 1 [.intVar "x"] (.exact .grey) true)
            (by simp))
        · simp [H, G5, G4, G3, G2, G]
        · exact absurd rfl (hnot (rNode 2 [.litChar 'i',
          .intVar "a"] (.exact .none) true) (by simp))
      · intro eL heL; simp at heL
      · intro eR heR _; simp only [ruleAddLeaf_rhsEdges, List.mem_cons, List.not_mem_nil,
        or_false] at heR
        subst heR; simp [H, alloc, m, Rule.mem_lhsNodeIds]
      · intro e he _
        simp only [G5, G4, G3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [H, G5, G4, G3, G2, G]
  have hevalSearch : Eval rootedMatchWork literalSearchProg G (.ok G3) _ _ :=
    .seqOk (.tryOk (.ruleOk h1) (.skip G1)) <|
    .seqOk (.loopStep (.ruleSetOk (by simp) h2) (.loopFail (.ruleSetFail hnoGoG2))) <|
    .tryOk (.ruleOk h3) (.skip G3)
  have hevalInsert : Eval rootedMatchWork literalInsertProg G4 (.ok H) _ _ :=
    .tryOk (.ruleOk h5) <|
    .seqOk (.loopFail (.ruleSetFail hnoGoG5)) <|
    .ifFail (.ruleFail hnoMatchG5) (.ruleOk h6)
  have hevalAll : Eval rootedMatchWork
      (.seq literalSearchProg (.seq (.rule ruleNextOp) literalInsertProg)) G (.ok H) _ _ :=
    .seqOk hevalSearch (.seqOk (.ruleOk h4) hevalInsert)
  exact ⟨G, H, _, _, 5, 14, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hevalAll,
    by decide, rfl, by decide, rfl, rfl, rfl⟩

/-- Counterexample 4 (`main.tex:113-119`, `break` inside `Search` exiting `Main`'s outer loop):
On the valid 2-instruction input linked list `["s":5 (0, rooted), "i":5 (1)]`, executing the
literal program `literalMainProg` evaluates `make_root`, enters `Main`'s `!` loop, runs
`literalSearchProg`, hits `try root else break` on the empty tree, and exits `Main`'s loop early
without ever executing `"i":5` — leaving the green node with `outDeg = 0` and head `0` (not
tail `1`) rooted. -/
public theorem literal_break_aborts_main_loop :
    ∃ (G H : HostGraph) (s w g : ℕ),
      IsValidInput G [0, 1] [.search 5, .insert 5] ∧
      G.nodes = {0, 1} ∧ G.roots = {0} ∧
      G.nodeLabel 0 = Op.toLabel (.search 5) ∧ G.nodeLabel 1 = Op.toLabel (.insert 5) ∧
      Eval rootedMatchWork literalMainProg G (.ok H) s w ∧
      g ∈ H.nodes ∧ H.nodeMark g = .green ∧ H.outDeg g = 0 ∧
      0 ∈ H.roots ∧ 1 ∉ H.roots := by
  let G : HostGraph :=
    { nodes := {0, 1}
      edges := {10}
      src := fun _ ↦ 0
      tgt := fun _ ↦ 1
      nodeLabel := fun v ↦ if v = 0 then [.char 's', .int 5] else [.char 'i', .int 5]
      nodeMark := fun _ ↦ .none
      roots := {0}
      edgeLabel := fun _ ↦ []
      edgeMark := fun _ ↦ .none
      src_mem := by intro e he; simp only [Finset.mem_singleton] at he; subst he; simp
      tgt_mem := by intro e he; simp only [Finset.mem_singleton] at he; subst he; simp
      roots_sub := by decide }
  let G1 : HostGraph :=
    { nodes := {0, 1, 2}
      edges := {10}
      src := fun _ ↦ 0
      tgt := fun _ ↦ 1
      nodeLabel := fun v ↦ if v = 0 then [.char 's', .int 5] else if v =
        1 then [.char 'i', .int 5] else []
      nodeMark := fun v ↦ if v = 2 then .green else .none
      roots := {0}
      edgeLabel := fun _ ↦ []
      edgeMark := fun _ ↦ .none
      src_mem := by intro e he; simp only [Finset.mem_singleton] at he; subst he; simp
      tgt_mem := by intro e he; simp only [Finset.mem_singleton] at he; subst he; simp
      roots_sub := by decide }
  have hmake : RuleStep ruleMakeRootLiteral G G1 := by
    let m : Match := ⟨Env.default, fun _ ↦ 0, fun _ ↦ 0⟩
    let alloc : FreshAlloc ruleMakeRootLiteral G :=
      { newNode := fun _ ↦ 2
        newEdge := fun id ↦ 100 + id
        newNode_fresh := by
          intro u hu _; simp only [ruleMakeRootLiteral_rhsNodes,
            List.mem_singleton] at hu; subst hu; decide
        newNode_inj := by intro u hu _ v hv _ _; simp only [ruleMakeRootLiteral_rhsNodes,
          List.mem_singleton] at hu hv; subst hu; subst hv; rfl
        newEdge_fresh := by intro e he; simp at he
        newEdge_inj := by intro e he; simp at he }
    refine ⟨m, alloc, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
        intro u hu <;> simp at hu
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [G1, G, alloc, Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]; tauto
      · intro e; simp [G1, G, Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL; simp at huL
      · intro uR huR _; simp only [ruleMakeRootLiteral_rhsNodes,
        List.mem_singleton] at huR; subst huR
        simp [G1, alloc]
      · intro v hv _; simp only [G, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [G1, G]
      · intro eL heL; simp at heL
      · intro eR heR; simp at heR
      · intro e _ _; simp [G1, G]
  have hnoIns : ¬ RuleApplicable ruleInsert G1 := by
    rintro ⟨_, m, _, hvm, _⟩
    have hr := hvm.nodeRoot (rNode 1 [.litChar 'i',
      .intVar "n"] (.exact .none) true) (by simp) rfl
    have hlbl := hvm.nodeLabel (rNode 1 [.litChar 'i',
      .intVar "n"] (.exact .none) true) (by simp)
    simp only [G1, Finset.mem_singleton] at hr
    rw [hr] at hlbl
    simp [G1] at hlbl
  have hsearch : RuleStep ruleSearch G1 G1 := by
    let m : Match := ⟨{ Env.default with intVal := fun _ ↦ 5 }, fun _ ↦ 0, fun _ ↦ 0⟩
    refine ⟨m, canonicalFreshAlloc ruleSearch G1, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleSearch_lhsNodes, List.mem_singleton] at hu; subst hu; simp [G1,
        m]
      · intro u hu v hv _; simp only [ruleSearch_lhsNodes,
        List.mem_singleton] at hu hv; subst hu; subst hv; rfl
      · intro u hu; simp only [ruleSearch_lhsNodes, List.mem_singleton] at hu; subst hu; simp [G1,
        m]
      · intro u hu; simp only [ruleSearch_lhsNodes, List.mem_singleton] at hu; subst hu; simp [G1,
        m]
      · intro u hu _; simp only [ruleSearch_lhsNodes, List.mem_singleton] at hu; subst hu; simp [G1,
        m]
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro u hu hnotR; simp only [ruleSearch_lhsNodes,
        List.mem_singleton] at hu; subst hu; simp [Rule.mem_rhsNodeIds] at hnotR
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; simp [Rule.mem_rhsNodeIds, Rule.mem_lhsNodeIds]
      · intro e; simp [Rule.mem_rhsEdgeIds, Rule.mem_lhsEdgeIds]
      · intro uL huL uR huR _; simp only [ruleSearch_lhsNodes, ruleSearch_rhsNodes,
        List.mem_singleton] at huL huR; subst huL; subst huR
        simp [G1, m]
      · intro uR huR hnotL; simp only [ruleSearch_rhsNodes,
        List.mem_singleton] at huR; subst huR; simp [Rule.mem_lhsNodeIds] at hnotL
      · intro v _ _; simp
      · intro eL heL; simp at heL
      · intro eR heR; simp at heR
      · intro e _ _; simp
  have hnoRoot : ¬ RuleApplicable ruleRootLiteral G1 := by
    rintro ⟨_, m, _, hvm, _⟩
    have hm2 := hvm.nodeMark (rNode 2 [.intVar "a"] (.exact .grey) false)
      (by simp)
    have hmem2 := hvm.nodeMem (rNode 2 [.intVar "a"] (.exact .grey) false)
      (by simp)
    simp only [G1, Finset.mem_insert, Finset.mem_singleton] at hmem2
    rcases hmem2 with h | h | h <;> simp [G1, h] at hm2
  have heval : Eval rootedMatchWork literalMainProg G (.ok G1) _ _ :=
    .seqOk (.ruleOk hmake) <|
    .loopBrk <|
      .seqBrk <|
        .tryFail (.ruleFail hnoIns) <|
          .tryOk (.ruleOk hsearch) <|
            .seqBrk (.tryFail (.ruleFail hnoRoot) (.brk G1))
  have hout2 : G1.outDeg 2 = 0 := by
    rw [HostGraph.outDeg_eq_zero_iff]
    intro e he
    simp [G1] at he ⊢
  have hvalid : IsValidInput G [0, 1] [.search 5, .insert 5] := by
    refine ⟨⟨by decide, rfl, by decide, ?_, ?_, ?_⟩,
      fun _ _ ↦ rfl, rfl, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨by simp [G], rfl⟩
    · intro v hv _
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · intro i hi
      rcases i with _ | _ | i
      · rfl
      · rfl
      · simp only [List.length_cons, List.length_nil] at hi
        omega
    · intro e he
      simp only [G, Finset.mem_singleton] at he
      subst he
      refine ⟨rfl, rfl, ?_⟩
      change (0, 1) ∈ listEdgePairs [0, 1]
      exact mem_listEdgePairs_iff.mpr ⟨0, by decide, rfl, rfl⟩
    · intro e₁ h₁ e₂ h₂ _ _
      simp only [G, Finset.mem_singleton] at h₁ h₂
      exact h₁.trans h₂.symm
    · intro p hp
      rcases p with ⟨u, v⟩
      obtain ⟨i, hi, hu, hv⟩ := mem_listEdgePairs_iff.mp hp
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp at hu hv
      subst hu; subst hv
      exact ⟨10, by simp [G], rfl, rfl⟩
  exact ⟨G, G1, _, _, 2, hvalid, rfl, rfl, rfl, rfl, heval,
    by decide, rfl, hout2, by decide, by decide⟩

end Papers.arxiv_2601_03897

end
