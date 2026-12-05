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

public import Papers.arxiv_2601_03897.SwapSteps
import Mathlib.Tactic.Linarith

/-!
# Case 3 Swap Rule Applicability (`swap1`–`swap6`)

This module proves existence of a valid GP 2 match for `{swap5, swap6}` at depth 1 and
`{swap1, swap2, swap3, swap4}` at depth ≥ 2 in Case 3 deletion (`main.tex:410-596`).

## Main results

- `ruleSwap56_applicable`: when `mv = pl.1` has empty right subtree, one of `swap5`, `swap6`
  is applicable.
- `ruleSwap1234_applicable`: when `mv ∈ NodeTree.ids lr` has empty right subtree, one of
  `swap1`, `swap2`, `swap3`, `swap4` is applicable.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Helper Lemmas for Constructive Swap Match Building -/

private theorem ne_of_mem_bstEdgePairs {g u v : ℕ} {nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hmem : (u, v) ∈ bstEdgePairs g nt) : u ≠ v := by
  intro heq; subst heq
  cases nt with
  | nil => simp at hmem
  | node q tl tr =>
    simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, h2⟩ | hi
    · exact hg (h2 ▸ by simp)
    · have hlt := NodeTree.subHeight_lt_of_internalEdge hnd hi
      omega

private theorem subtreeAt_height_le (a : NodeTree) (w : ℕ) (sa : NodeTree)
    (h : NodeTree.subtreeAt w a = some sa) : sa.height ≤ a.height := by
  induction a generalizing sa with
  | nil => simp at h
  | node q al ar ial iar =>
    rw [NodeTree.subtreeAt_node] at h
    split_ifs at h
    · simp only [Option.some.injEq] at h; subst h; exact le_rfl
    · cases h1 : NodeTree.subtreeAt w al with
      | some s1 =>
        rw [h1] at h; simp only [Option.or, Option.some.injEq] at h; subst h
        have := ial s1 h1; simp [BinaryTree.height]; omega
      | none =>
        rw [h1] at h; simp only [Option.or] at h
        have := iar sa h; simp [BinaryTree.height]; omega

private theorem subtreeAt_internalEdges_sub {nt s : NodeTree} {v : ℕ}
    (h : NodeTree.subtreeAt v nt = some s) :
    NodeTree.internalEdges s ⊆ NodeTree.internalEdges nt := by
  induction nt generalizing s with
  | nil => simp at h
  | node q tl tr il ir =>
    rw [NodeTree.subtreeAt_node] at h
    split_ifs at h
    · simp only [Option.some.injEq] at h; subst h; exact Finset.Subset.refl _
    · cases h1 : NodeTree.subtreeAt v tl with
      | some s1 =>
        rw [h1] at h; simp only [Option.or, Option.some.injEq] at h; subst h
        intro e he
        simp only [NodeTree.internalEdges_node, Finset.mem_union]
        exact Or.inl (Or.inr (il h1 he))
      | none =>
        rw [h1] at h; simp only [Option.or] at h
        intro e he
        simp only [NodeTree.internalEdges_node, Finset.mem_union]
        exact Or.inr (ir h he)

/-- The parent `pS` of `s` in `bstEdgePairs g nt` cannot equal any strict descendant of `s`. -/
private theorem parent_ne_strict_descendant {g s pS v : ℕ} {ks : ℤ} {l r nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) l r))
    (hpS : (pS, s) ∈ bstEdgePairs g nt)
    (hv : v ∈ NodeTree.ids (.node (s, ks) l r)) (hvs : v ≠ s) : pS ≠ v := by
  intro heq; subst heq
  have hsp := NodeTree.subtreeAt_spec hsubS
  rcases (mem_bstEdgePairs_endpoints hpS).1 with rfl | hpSNt
  · exact hg (hsp.2.1 hv)
  · have hparInt : (pS, s) ∈ NodeTree.internalEdges nt := by
      cases nt with
      | nil => simp at hpS
      | node q tl tr =>
        simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hpS
        exact hpS.resolve_left (fun h' ↦ hg (h'.1 ▸ hpSNt))
    have hlt1 := NodeTree.subHeight_lt_of_internalEdge hnd hparInt
    have hsubEq : NodeTree.subHeight s nt = (BinaryTree.node (s, ks) l r).height :=
      NodeTree.subHeight_of_subtreeAt hsubS
    obtain ⟨kv, lv, rv, hsubV⟩ := NodeTree.exists_subtreeAt_of_mem (hsp.2.1 hv)
    have hsubVIn : NodeTree.subtreeAt pS (.node (s, ks) l r) = some (.node (pS, kv) lv rv) := by
      obtain ⟨kv', lv', rv', hsubV'⟩ := NodeTree.exists_subtreeAt_of_mem hv
      have htr' := NodeTree.subtreeAt_trans hnd hsubS hsubV'
      rw [hsubV] at htr'; simp only [Option.some.injEq] at htr'; rw [htr']; exact hsubV'
    have hhtV : NodeTree.subHeight pS nt = (BinaryTree.node (pS, kv) lv rv).height :=
      NodeTree.subHeight_of_subtreeAt hsubV
    have hltS : (BinaryTree.node (pS, kv) lv rv).height <
        (BinaryTree.node (s, ks) l r).height := by
      rw [NodeTree.subtreeAt_node] at hsubVIn
      simp only [Ne.symm hvs, ↓reduceIte] at hsubVIn
      cases h1 : NodeTree.subtreeAt pS l with
      | some s1 =>
        rw [h1] at hsubVIn; simp only [Option.or, Option.some.injEq] at hsubVIn; subst hsubVIn
        have hle := subtreeAt_height_le l pS _ h1
        change _ < max l.height r.height + 1; omega
      | none =>
        rw [h1] at hsubVIn; simp only [Option.or] at hsubVIn
        have hle := subtreeAt_height_le r pS _ hsubVIn
        change _ < max l.height r.height + 1; omega
    omega

/-- Helper for dangling-edge check when deleting only the unique red node `r`, whose sole incident
edge in `G` is the unique red edge `er`. -/
private theorem redNode_only_incident_edge {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r er e : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (her : er ∈ G.edges ∧ G.src er = r ∧ G.tgt er = s ∧ G.edgeMark er = .red ∧
      G.edgeLabel er = [] ∧ ∀ e' ∈ G.edges, G.edgeMark e' = .red → e' = er)
    (he : e ∈ G.edges) (hinc : G.src e = r ∨ G.tgt e = r) : e = er := by
  have hrRed : G.nodeMark r = .red := hs.phase_spec.2.2.2.1
  rcases hs.edge_marks e he with hnone | hdash | hred
  · exfalso
    have hpair := (hs.unmarked_mem e he hnone).2
    rcases Finset.mem_union.mp hpair with hli | hbst
    · obtain ⟨h1, h2⟩ := mem_of_mem_listEdgePairs hli
      rcases hinc with hs' | ht'
      · have := (hs.inst.mem_nodes _ (hs' ▸ h1)).2; rw [hrRed] at this; cases this
      · have := (hs.inst.mem_nodes _ (ht' ▸ h2)).2; rw [hrRed] at this; cases this
    · obtain ⟨h1, h2⟩ := mem_bstEdgePairs_endpoints hbst
      rcases hinc with hs' | ht'
      · rw [hs'] at h1
        rcases h1 with rfl | hmem
        · rw [hs.green_mem.2.1] at hrRed; cases hrRed
        · rw [(hs.bst_nodes r hmem).2.1] at hrRed; cases hrRed
      · rw [ht'] at h2
        rw [(hs.bst_nodes r h2).2.1] at hrRed; cases hrRed
  · exfalso
    have hd := hs.dashed_spec e he hdash
    rcases hinc with hs' | ht'
    · have := (hs.inst.mem_nodes _ (hs' ▸ hd.2.1)).2; rw [hrRed] at this; cases this
    · have := hd.2.2.2; rw [ht', hrRed] at this; cases this
  · exact her.2.2.2.2.2 e he hred

private theorem nodup_id_map_inj {l : List RuleNode} {f : ℕ → ℕ}
    (hnd : (l.map (fun u ↦ f u.id)).Nodup)
    {u v : RuleNode} (hu : u ∈ l) (hv : v ∈ l)
    (heq : f u.id = f v.id) : u.id = v.id := by
  induction l with
  | nil => cases hu
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · rfl
      · exact absurd ⟨v, hv', heq.symm⟩ hnd.1
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd ⟨u, hu', heq⟩ hnd.1
      · exact ih hnd.2 hu' hv'

private theorem nodup_edge_map_inj {l : List RuleEdge} {f : ℕ → ℕ}
    (hnd : (l.map (fun e ↦ f e.id)).Nodup)
    {e1 e2 : RuleEdge} (h1 : e1 ∈ l) (h2 : e2 ∈ l)
    (heq : f e1.id = f e2.id) : e1.id = e2.id := by
  induction l with
  | nil => cases h1
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd ⟨e2, h2', heq.symm⟩ hnd.1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd ⟨e1, h1', heq⟩ hnd.1
      · exact ih hnd.2 h1' h2'

/-! ### Applicability of `{swap5, swap6}` and `{swap1, swap2, swap3, swap4}` -/

/-- Applicability of `{swap5, swap6}` at depth 1 (`mv = pl.1`, empty right child). -/
public theorem ruleSwap56_applicable {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s r : ℕ} {ks : ℤ} {pl pr : ℕ × ℤ} {ll rl rr nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s pl.1 r))
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll .nil) (.node pr rl rr))) :
    ∃ rule ∈ [ruleSwap5, ruleSwap6], RuleApplicable rule G := by
  have hp := hs.phase_spec
  have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsubS
  obtain ⟨hndL, _, hsNotL, hsNotR, hdisjLR⟩ := hndSub
  have hsp := NodeTree.subtreeAt_spec hsubS
  have hplMem : pl.1 ∈ NodeTree.ids nt := hsp.2.1 (by simp)
  have hprMem : pr.1 ∈ NodeTree.ids nt := hsp.2.1 (by simp)
  obtain ⟨pS, hpS⟩ := bstEdgePairs_exists_parent (g := g) hp.1
  obtain ⟨e1, he1, hs1, ht1, hm1, hl1⟩ :=
    hs.unmarked_complete (pS, s) (Finset.mem_union_right _ hpS)
  have heSPlPair : (s, pl.1) ∈ bstEdgePairs g nt :=
    (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubS pl.1).mpr
      (Or.inl rfl)
  have heSPrPair : (s, pr.1) ∈ bstEdgePairs g nt :=
    (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubS pr.1).mpr
      (Or.inr rfl)
  obtain ⟨e3, he3, hs3, ht3, hm3, hl3⟩ :=
    hs.unmarked_complete (s, pl.1) (Finset.mem_union_right _ heSPlPair)
  obtain ⟨e4, he4, hs4, ht4, hm4, hl4⟩ :=
    hs.unmarked_complete (s, pr.1) (Finset.mem_union_right _ heSPrPair)
  obtain ⟨er, her, hsr, htr, hmr, hlr, huniqR⟩ := hp.2.2.2.2.2.2.1
  have hpSMem : pS ∈ G.nodes := by dsimp only at hs1; rw [← hs1]; exact G.src_mem e1 he1
  have hSNode := hs.bst_nodes s hp.1
  have hPlNode := hs.bst_nodes pl.1 hplMem
  have hPrNode := hs.bst_nodes pr.1 hprMem
  have hpS_ne_s : pS ≠ s := ne_of_mem_bstEdgePairs hs.nt_distinct hs.green_notMem_nt hpS
  have hs_ne_pl : s ≠ pl.1 := fun h ↦ hsNotL (h ▸ by simp)
  have hs_ne_pr : s ≠ pr.1 := fun h ↦ hsNotR (h ▸ by simp)
  have hpS_ne_pl : pS ≠ pl.1 :=
    parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
      (by simp) (Ne.symm hs_ne_pl)
  have hpS_ne_pr : pS ≠ pr.1 :=
    parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
      (by simp) (Ne.symm hs_ne_pr)
  have hpl_ne_pr : pl.1 ≠ pr.1 := fun h ↦ by
    have hmem : pl.1 ∈ NodeTree.ids (.node pr rl rr) := by rw [h]; simp
    exact Finset.disjoint_left.mp hdisjLR (by simp) hmem
  have hr_ne_pS : pS ≠ r := fun h ↦ by
    subst h
    rcases (mem_bstEdgePairs_endpoints hpS).1 with rfl | hpNt
    · have := hs.green_mem.2.1; rw [hp.2.2.2.1] at this; cases this
    · have := (hs.bst_nodes pS hpNt).2.1; rw [hp.2.2.2.1] at this; cases this
  have hr_ne_s : s ≠ r := fun h ↦ by have := hSNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hr_ne_pl : pl.1 ≠ r := fun h ↦ by
    have := hPlNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hr_ne_pr : pr.1 ≠ r := fun h ↦ by
    have := hPrNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have heRed_ne : ∀ e, G.edgeMark e = .none → e ≠ er := fun e hm heq ↦ by
    rw [heq, hmr] at hm; cases hm
  cases ll with
  | nil =>
    refine ⟨ruleSwap6, by simp, ?_⟩
    let nMap : ℕ → ℕ := fun id ↦
      if id = 1 then pS else if id = 2 then s else if id = 3 then pl.1
      else if id = 4 then pr.1 else r
    let eMap : ℕ → ℕ := fun id ↦
      if id = 1 then e1 else if id = 2 then er else if id = 3 then e3 else e4
    let env : Env :=
      { Env.default with
        listVal := fun x ↦ if x = "a" then G.nodeLabel pS else if x = "b" then G.nodeLabel s
          else if x = "c" then G.nodeLabel pl.1 else G.nodeLabel pr.1 }
    have hndN : (ruleSwap6.lhsNodes.map (fun u ↦ nMap u.id)).Nodup := by
      simp [nMap, hpS_ne_s, hpS_ne_pl, hpS_ne_pr, hr_ne_pS, hs_ne_pl, hs_ne_pr, hr_ne_s, hpl_ne_pr,
        hr_ne_pl, hr_ne_pr]
    have he13 : e1 ≠ e3 := fun h ↦ hpS_ne_s (hs1.symm.trans (h ▸ hs3))
    have he14 : e1 ≠ e4 := fun h ↦ hpS_ne_s (hs1.symm.trans (h ▸ hs4))
    have he34 : e3 ≠ e4 := fun h ↦ hpl_ne_pr (ht3.symm.trans (h ▸ ht4))
    have hndE : (ruleSwap6.lhsEdges.map (fun e ↦ eMap e.id)).Nodup := by
      simp [eMap, heRed_ne e1 hm1, he13, he14, (heRed_ne e3 hm3).symm, (heRed_ne e4 hm4).symm, he34]
    have hsubPl : NodeTree.subtreeAt pl.1 nt = some (.node pl .nil .nil) :=
      NodeTree.subtreeAt_trans hs.nt_distinct hsubS
        (by simp [NodeTree.subtreeAt_node, hs_ne_pl])
    have hvm : ValidMatch ruleSwap6 G ⟨env, nMap, eMap⟩ := by
      refine ⟨?_, fun u hu v hv h ↦ nodup_id_map_inj hndN hu hv h, ?_, ?_, ?_, ?_,
        fun a ha b hb h ↦ nodup_edge_map_inj hndE ha hb h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          [exact hpSMem; exact hSNode.1; exact hPlNode.1; exact hPrNode.1; exact hp.2.2.1]
      · intro u hu; simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          first | exact hp.2.2.2.2.1 | simp [env, nMap]
      · intro u hu; simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          [trivial; exact hSNode.2.1; exact hPlNode.2.1; exact hPrNode.2.1; exact hp.2.2.2.1]
      · intro u hu hrt; simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hrt (by decide) | (rw [hp.2.2.2.2.2.2.2]; simp [nMap])
      · intro e he; simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> [exact he1; exact her; exact he3; exact he4]
      · intro e he; simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> [exact hs1; exact hsr; exact hs3; exact hs4]
      · intro e he; simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> [exact ht1; exact htr; exact ht3; exact ht4]
      · intro e he; simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> [exact hl1; exact hlr; exact hl3; exact hl4]
      · intro e he; simp only [ruleSwap6_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> [exact hm1; exact hmr; exact hm3; exact hm4]
      · intro u hu hnotR e he hinc
        simp only [ruleSwap6_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rEdge 2 6 2 .red, by simp,
                    (redNode_only_incident_edge hs ⟨her, hsr, htr, hmr, hlr, huniqR⟩ he hinc).symm⟩
                | simp [Rule.mem_rhsNodeIds] at hnotR
      · simpa [nMap] using hs.outDeg_of_subtreeAt hsubPl
    exact RuleApplicable.of_validMatch
      (wellFormed_repairedRules ruleSwap6 (by simp)) hvm
  | node pm lml lmr =>
    refine ⟨ruleSwap5, by simp, ?_⟩
    have hsubPl : NodeTree.subtreeAt pl.1 nt = some (.node pl (.node pm lml lmr) .nil) :=
      NodeTree.subtreeAt_trans hs.nt_distinct hsubS
        (by simp [NodeTree.subtreeAt_node, hs_ne_pl])
    have hePlPmPair : (pl.1, pm.1) ∈ bstEdgePairs g nt :=
      (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubPl pm.1).mpr
        (Or.inl rfl)
    obtain ⟨e5, he5, hs5, ht5, hm5, hl5⟩ :=
      hs.unmarked_complete (pl.1, pm.1) (Finset.mem_union_right _ hePlPmPair)
    have hpmMem : pm.1 ∈ NodeTree.ids nt := (mem_bstEdgePairs_endpoints hePlPmPair).2
    have hPmNode := hs.bst_nodes pm.1 hpmMem
    have hs_ne_pm : s ≠ pm.1 := fun h ↦ hsNotL (h ▸ by simp)
    have hpS_ne_pm : pS ≠ pm.1 :=
      parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
        (by simp) (Ne.symm hs_ne_pm)
    have hpl_ne_pm : pl.1 ≠ pm.1 := fun h ↦ hndL.2.2.1 (h ▸ by simp)
    have hpr_ne_pm : pr.1 ≠ pm.1 := fun h ↦ by
      have hmem : pr.1 ∈ NodeTree.ids (.node pl (.node pm lml lmr) .nil) := by
        rw [h]; simp
      exact Finset.disjoint_right.mp hdisjLR (by simp) hmem
    have hr_ne_pm : pm.1 ≠ r := fun h ↦ by
      have := hPmNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
    let nMap : ℕ → ℕ := fun id ↦
      if id = 1 then pS else if id = 2 then s else if id = 3 then pl.1
      else if id = 4 then pr.1 else if id = 5 then pm.1 else r
    let eMap : ℕ → ℕ := fun id ↦
      if id = 1 then e1 else if id = 2 then er else if id = 3 then e3
      else if id = 4 then e4 else e5
    let env : Env :=
      { Env.default with
        listVal := fun x ↦ if x = "a" then G.nodeLabel pS else if x = "b" then G.nodeLabel s
          else if x = "c" then G.nodeLabel pl.1 else if x = "d" then G.nodeLabel pr.1
          else G.nodeLabel pm.1 }
    have hndN : (ruleSwap5.lhsNodes.map (fun u ↦ nMap u.id)).Nodup := by
      simp [nMap, hpS_ne_s, hpS_ne_pl, hpS_ne_pr, hpS_ne_pm, hr_ne_pS, hs_ne_pl, hs_ne_pr, hs_ne_pm,
        hr_ne_s, hpl_ne_pr, hpl_ne_pm, hr_ne_pl, hpr_ne_pm, hr_ne_pr, hr_ne_pm]
    have he13 : e1 ≠ e3 := fun h ↦ hpS_ne_s (hs1.symm.trans (h ▸ hs3))
    have he14 : e1 ≠ e4 := fun h ↦ hpS_ne_s (hs1.symm.trans (h ▸ hs4))
    have he15 : e1 ≠ e5 := fun h ↦ hpS_ne_pl (hs1.symm.trans (h ▸ hs5))
    have he34 : e3 ≠ e4 := fun h ↦ hpl_ne_pr (ht3.symm.trans (h ▸ ht4))
    have he35 : e3 ≠ e5 := fun h ↦ hs_ne_pl (hs3.symm.trans (h ▸ hs5))
    have he45 : e4 ≠ e5 := fun h ↦ hs_ne_pl (hs4.symm.trans (h ▸ hs5))
    have hndE : (ruleSwap5.lhsEdges.map (fun e ↦ eMap e.id)).Nodup := by
      simp [eMap, heRed_ne e1 hm1, he13, he14, he15, (heRed_ne e3 hm3).symm, (heRed_ne e4 hm4).symm,
        (heRed_ne e5 hm5).symm, he34, he35, he45]
    have hvm : ValidMatch ruleSwap5 G ⟨env, nMap, eMap⟩ := by
      refine ⟨?_, fun u hu v hv h ↦ nodup_id_map_inj hndN hu hv h, ?_, ?_, ?_, ?_,
        fun a ha b hb h ↦ nodup_edge_map_inj hndE ha hb h, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro u hu; simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          [exact hpSMem; exact hSNode.1; exact hPlNode.1; exact hPrNode.1; exact hPmNode.1;
            exact hp.2.2.1]
      · intro u hu; simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hp.2.2.2.2.1 | simp [env, nMap]
      · intro u hu; simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          [trivial; exact hSNode.2.1; exact hPlNode.2.1; exact hPrNode.2.1; exact hPmNode.2.1;
            exact hp.2.2.2.1]
      · intro u hu hrt; simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil,
        or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hrt (by decide) | (rw [hp.2.2.2.2.2.2.2]; simp [nMap])
      · intro e he; simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          [exact he1; exact her; exact he3; exact he4; exact he5]
      · intro e he; simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          [exact hs1; exact hsr; exact hs3; exact hs4; exact hs5]
      · intro e he; simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          [exact ht1; exact htr; exact ht3; exact ht4; exact ht5]
      · intro e he; simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          [exact hl1; exact hlr; exact hl3; exact hl4; exact hl5]
      · intro e he; simp only [ruleSwap5_lhsEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          [exact hm1; exact hmr; exact hm3; exact hm4; exact hm5]
      · intro u hu hnotR e he hinc
        simp only [ruleSwap5_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rEdge 2 6 2 .red, by simp,
                    (redNode_only_incident_edge hs ⟨her, hsr, htr, hmr, hlr, huniqR⟩ he hinc).symm⟩
                | simp [Rule.mem_rhsNodeIds] at hnotR
    exact RuleApplicable.of_validMatch
      (wellFormed_repairedRules ruleSwap5 (by simp)) hvm

/-- Applicability of `{swap1, swap2, swap3, swap4}` at depth ≥ 2 (`mv ∈ NodeTree.ids lr`, empty
right child). -/
public theorem ruleSwap1234_applicable {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g s mv r : ℕ} {ks km : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr lm nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.saved s mv r))
    (hsubS : NodeTree.subtreeAt s nt = some (.node (s, ks) (.node pl ll lr) (.node pr rl rr)))
    (hmInLr : mv ∈ NodeTree.ids lr)
    (hsubM : NodeTree.subtreeAt mv nt = some (.node (mv, km) lm .nil)) :
    ∃ rule ∈ [ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4], RuleApplicable rule G := by
  have hp := hs.phase_spec
  have hndSub := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsubS
  obtain ⟨hndL, _, hsNotL, hsNotR, hdisjLR⟩ := hndSub
  have hsp := NodeTree.subtreeAt_spec hsubS
  have hplMem : pl.1 ∈ NodeTree.ids nt := hsp.2.1 (by simp)
  have hprMem : pr.1 ∈ NodeTree.ids nt := hsp.2.1 (by simp)
  have hmInL : mv ∈ NodeTree.ids (.node pl ll lr) :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hmInLr)
  obtain ⟨pS, hpS⟩ := bstEdgePairs_exists_parent (g := g) hp.1
  obtain ⟨pM, hpM⟩ := bstEdgePairs_exists_parent (g := g) hp.2.1
  obtain ⟨ePS, hePS, hsPS, htPS, hmPS, hlPS⟩ :=
    hs.unmarked_complete (pS, s) (Finset.mem_union_right _ hpS)
  obtain ⟨ePM, hePM, hsPM, htPM, hmPM, hlPM⟩ :=
    hs.unmarked_complete (pM, mv) (Finset.mem_union_right _ hpM)
  have heSPlPair : (s, pl.1) ∈ bstEdgePairs g nt :=
    (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubS pl.1).mpr
      (Or.inl rfl)
  have heSPrPair : (s, pr.1) ∈ bstEdgePairs g nt :=
    (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubS pr.1).mpr
      (Or.inr rfl)
  obtain ⟨eSPl, heSPl, hsSPl, htSPl, hmSPl, hlSPl⟩ :=
    hs.unmarked_complete (s, pl.1) (Finset.mem_union_right _ heSPlPair)
  obtain ⟨eSPr, heSPr, hsSPr, htSPr, hmSPr, hlSPr⟩ :=
    hs.unmarked_complete (s, pr.1) (Finset.mem_union_right _ heSPrPair)
  obtain ⟨er, her, hsr, htr, hmr, hlr, huniqR⟩ := hp.2.2.2.2.2.2.1
  have hpM_in_L : pM ∈ NodeTree.ids (.node pl ll lr) := by
    obtain ⟨p', hp'⟩ := bstEdgePairs_exists_parent (g := pl.1) hmInLr
    have hp'In : (p', mv) ∈ bstEdgePairs g nt := by
      have hs_ne_pl' : s ≠ pl.1 := fun h ↦ hsNotL (h ▸ by simp)
      have hsubL : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) :=
        NodeTree.subtreeAt_trans hs.nt_distinct hsubS (by simp [NodeTree.subtreeAt_node, hs_ne_pl'])
      have hsubInt : (p', mv) ∈ NodeTree.internalEdges (.node pl ll lr) := by
        cases lr with
        | nil => simp at hmInLr
        | node q a b =>
          simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hp'
          rcases hp' with ⟨rfl, rfl⟩ | hi
          · simp [NodeTree.internalEdges_node]
          · exact Finset.mem_union_right _ hi
      have h1 := subtreeAt_internalEdges_sub hsubL hsubInt
      cases nt with
      | nil => simp at h1
      | node q tl tr => exact Finset.mem_insert_of_mem h1
    have hpeq := bstEdgePairs_unique_parent hs.nt_distinct hpM hp'In
    subst hpeq
    rcases (mem_bstEdgePairs_endpoints hp').1 with rfl | hpLr
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hpLr)
  have hpM_mem : pM ∈ NodeTree.ids nt :=
    hsp.2.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM_in_L))
  have hpSMem : pS ∈ G.nodes := by dsimp only at hsPS; rw [← hsPS]; exact G.src_mem ePS hePS
  have hSNode := hs.bst_nodes s hp.1
  have hPlNode := hs.bst_nodes pl.1 hplMem
  have hPrNode := hs.bst_nodes pr.1 hprMem
  have hMNode := hs.bst_nodes mv hp.2.1
  have hPMNode := hs.bst_nodes pM hpM_mem
  have hpS_ne_s : pS ≠ s := ne_of_mem_bstEdgePairs hs.nt_distinct hs.green_notMem_nt hpS
  have hpM_ne_m : pM ≠ mv := ne_of_mem_bstEdgePairs hs.nt_distinct hs.green_notMem_nt hpM
  have hs_ne_pl : s ≠ pl.1 := fun h ↦ hsNotL (h ▸ by simp)
  have hs_ne_pr : s ≠ pr.1 := fun h ↦ hsNotR (h ▸ by simp)
  have hs_ne_m : s ≠ mv := fun h ↦ hsNotL (h ▸ hmInL)
  have hs_ne_pM : s ≠ pM := fun h ↦ hsNotL (h ▸ hpM_in_L)
  have hpl_ne_pr : pl.1 ≠ pr.1 := fun h ↦ by
    have hmem : pl.1 ∈ NodeTree.ids (.node pr rl rr) := by rw [h]; simp
    exact Finset.disjoint_left.mp hdisjLR (by simp) hmem
  have hpl_ne_m : pl.1 ≠ mv := fun h ↦ hndL.2.2.2.1 (h ▸ hmInLr)
  have hpr_ne_m : pr.1 ≠ mv := fun h ↦
    Finset.disjoint_right.mp hdisjLR (by simp) (h ▸ hmInL)
  have hpr_ne_pM : pr.1 ≠ pM := fun h ↦
    Finset.disjoint_right.mp hdisjLR (by simp) (h ▸ hpM_in_L)
  have hpS_ne_pl : pS ≠ pl.1 :=
    parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
      (by simp) (Ne.symm hs_ne_pl)
  have hpS_ne_pr : pS ≠ pr.1 :=
    parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
      (by simp) (Ne.symm hs_ne_pr)
  have hpS_ne_m : pS ≠ mv :=
    parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmInL)) (Ne.symm hs_ne_m)
  have hpS_ne_pM : pS ≠ pM :=
    parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM_in_L)) (Ne.symm hs_ne_pM)
  have hr_ne_pS : pS ≠ r := fun h ↦ by
    subst h
    rcases (mem_bstEdgePairs_endpoints hpS).1 with rfl | hpNt
    · have := hs.green_mem.2.1; rw [hp.2.2.2.1] at this; cases this
    · have := (hs.bst_nodes pS hpNt).2.1; rw [hp.2.2.2.1] at this; cases this
  have hr_ne_s : s ≠ r := fun h ↦ by have := hSNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hr_ne_pl : pl.1 ≠ r := fun h ↦ by
    have := hPlNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hr_ne_pr : pr.1 ≠ r := fun h ↦ by
    have := hPrNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hr_ne_m : mv ≠ r := fun h ↦ by have := hMNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have hr_ne_pM : pM ≠ r := fun h ↦ by
    have := hPMNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
  have heRed_ne : ∀ e, G.edgeMark e = .none → e ≠ er := fun e hm heq ↦ by
    rw [heq, hmr] at hm; cases hm
  by_cases hdepth2 : pM = pl.1
  · have hsPM' : G.src ePM = pl.1 := hsPM.trans hdepth2
    cases lm with
    | nil =>
      refine ⟨ruleSwap4, by simp, ?_⟩
      let nMap : ℕ → ℕ := fun id ↦
        if id = 1 then pS else if id = 2 then s else if id = 3 then pl.1
        else if id = 4 then pr.1 else if id = 5 then mv else r
      let eMap : ℕ → ℕ := fun id ↦
        if id = 1 then ePS else if id = 2 then er else if id = 3 then eSPl
        else if id = 4 then eSPr else ePM
      let env : Env :=
        { Env.default with
          listVal := fun x ↦ if x = "a" then G.nodeLabel pS else if x = "b" then G.nodeLabel s
            else if x = "c" then G.nodeLabel pl.1 else if x = "d" then G.nodeLabel pr.1
            else G.nodeLabel mv }
      have hndN : (ruleSwap4.lhsNodes.map (fun u ↦ nMap u.id)).Nodup := by
        simp [nMap, hpS_ne_s, hpS_ne_pl, hpS_ne_pr, hpS_ne_m, hr_ne_pS, hs_ne_pl, hs_ne_pr, hs_ne_m,
          hr_ne_s, hpl_ne_pr, hpl_ne_m, hr_ne_pl, hpr_ne_m, hr_ne_pr, hr_ne_m]
      have he13 : ePS ≠ eSPl := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPl))
      have he14 : ePS ≠ eSPr := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPr))
      have he15 : ePS ≠ ePM := fun h ↦ hpS_ne_pl (hsPS.symm.trans (h ▸ hsPM'))
      have he34 : eSPl ≠ eSPr := fun h ↦ hpl_ne_pr (htSPl.symm.trans (h ▸ htSPr))
      have he35 : eSPl ≠ ePM := fun h ↦ hs_ne_pl (hsSPl.symm.trans (h ▸ hsPM'))
      have he45 : eSPr ≠ ePM := fun h ↦ hs_ne_pl (hsSPr.symm.trans (h ▸ hsPM'))
      have hndE : (ruleSwap4.lhsEdges.map (fun e ↦ eMap e.id)).Nodup := by
        simp [eMap, heRed_ne ePS hmPS, he13, he14, he15, (heRed_ne eSPl hmSPl).symm,
          (heRed_ne eSPr hmSPr).symm, (heRed_ne ePM hmPM).symm, he34, he35, he45]
      have hvm : ValidMatch ruleSwap4 G ⟨env, nMap, eMap⟩ := by
        refine ⟨?_, fun u hu v hv h ↦ nodup_id_map_inj hndN hu hv h, ?_, ?_, ?_, ?_,
          fun a ha b hb h ↦ nodup_edge_map_inj hndE ha hb h, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu; simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hpSMem; exact hSNode.1; exact hPlNode.1; exact hPrNode.1; exact hMNode.1;
              exact hp.2.2.1]
        · intro u hu; simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hp.2.2.2.2.1 | simp [env, nMap]
        · intro u hu; simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [trivial; exact hSNode.2.1; exact hPlNode.2.1; exact hPrNode.2.1; exact hMNode.2.1;
              exact hp.2.2.2.1]
        · intro u hu hrt; simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hrt (by decide) | (rw [hp.2.2.2.2.2.2.2]; simp [nMap])
        · intro e he; simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hePS; exact her; exact heSPl; exact heSPr; exact hePM]
        · intro e he; simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hsPS; exact hsr; exact hsSPl; exact hsSPr; exact hsPM']
        · intro e he; simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact htPS; exact htr; exact htSPl; exact htSPr; exact htPM]
        · intro e he; simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hlPS; exact hlr; exact hlSPl; exact hlSPr; exact hlPM]
        · intro e he; simp only [ruleSwap4_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hmPS; exact hmr; exact hmSPl; exact hmSPr; exact hmPM]
        · intro u hu hnotR e he hinc
          simp only [ruleSwap4_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨rEdge 2 7 2 .red, by simp,
                      (redNode_only_incident_edge hs ⟨her, hsr, htr, hmr, hlr, huniqR⟩
                        he hinc).symm⟩
                  | simp [Rule.mem_rhsNodeIds] at hnotR
        · simpa [nMap] using hs.outDeg_of_subtreeAt hsubM
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleSwap4 (by simp)) hvm
    | node pm lml lmr =>
      refine ⟨ruleSwap3, by simp, ?_⟩
      have heMPmPair : (mv, pm.1) ∈ bstEdgePairs g nt :=
        (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubM pm.1).mpr
          (Or.inl rfl)
      obtain ⟨eMPm, heMPm, hsMPm, htMPm, hmMPm, hlMPm⟩ :=
        hs.unmarked_complete (mv, pm.1) (Finset.mem_union_right _ heMPmPair)
      have hpmMem : pm.1 ∈ NodeTree.ids nt := (mem_bstEdgePairs_endpoints heMPmPair).2
      have hPmNode := hs.bst_nodes pm.1 hpmMem
      have hpmInLr : pm.1 ∈ NodeTree.ids lr := by
        have hsubL : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) :=
          NodeTree.subtreeAt_trans hs.nt_distinct hsubS (by simp [NodeTree.subtreeAt_node,
            hs_ne_pl])
        have hsubMInL : NodeTree.subtreeAt mv (.node pl ll lr) =
            some (.node (mv, km) (.node pm lml lmr) .nil) := by
          obtain ⟨k', l', r', hs'⟩ := NodeTree.exists_subtreeAt_of_mem hmInL
          have htr' := NodeTree.subtreeAt_trans hs.nt_distinct hsubL hs'
          rw [hsubM] at htr'; simp only [Option.some.injEq] at htr'; rw [htr']; exact hs'
        rw [NodeTree.subtreeAt_node] at hsubMInL
        simp only [hpl_ne_m, ↓reduceIte] at hsubMInL
        have hmNotLL : mv ∉ NodeTree.ids ll := Finset.disjoint_right.mp hndL.2.2.2.2 hmInLr
        rw [NodeTree.subtreeAt_eq_none_of_notMem hmNotLL, Option.or] at hsubMInL
        exact (NodeTree.subtreeAt_spec hsubMInL).2.1 (by simp)
      have hpmInL : pm.1 ∈ NodeTree.ids (.node pl ll lr) :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ hpmInLr)
      have hs_ne_pm : s ≠ pm.1 := fun h ↦ hsNotL (h ▸ hpmInL)
      have hpS_ne_pm : pS ≠ pm.1 :=
        parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpmInL)) (Ne.symm hs_ne_pm)
      have hpl_ne_pm : pl.1 ≠ pm.1 := fun h ↦ hndL.2.2.2.1 (h ▸ hpmInLr)
      have hpr_ne_pm : pr.1 ≠ pm.1 := fun h ↦
        Finset.disjoint_right.mp hdisjLR (by simp) (h ▸ hpmInL)
      have hm_ne_pm : mv ≠ pm.1 :=
        ne_of_mem_bstEdgePairs hs.nt_distinct hs.green_notMem_nt heMPmPair
      have hr_ne_pm : pm.1 ≠ r := fun h ↦ by
        have := hPmNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
      let nMap : ℕ → ℕ := fun id ↦
        if id = 1 then pS else if id = 2 then s else if id = 3 then pl.1
        else if id = 4 then pr.1 else if id = 5 then mv else if id = 6 then pm.1 else r
      let eMap : ℕ → ℕ := fun id ↦
        if id = 1 then ePS else if id = 2 then er else if id = 3 then eSPl
        else if id = 4 then eSPr else if id = 5 then ePM else eMPm
      let env : Env :=
        { Env.default with
          listVal := fun x ↦ if x = "a" then G.nodeLabel pS else if x = "b" then G.nodeLabel s
            else if x = "c" then G.nodeLabel pl.1 else if x = "d" then G.nodeLabel pr.1
            else if x = "e" then G.nodeLabel mv else G.nodeLabel pm.1 }
      have hndN : (ruleSwap3.lhsNodes.map (fun u ↦ nMap u.id)).Nodup := by
        simp [nMap, hpS_ne_s, hpS_ne_pl, hpS_ne_pr, hpS_ne_m, hpS_ne_pm, hr_ne_pS, hs_ne_pl,
          hs_ne_pr, hs_ne_m, hs_ne_pm, hr_ne_s, hpl_ne_pr, hpl_ne_m, hpl_ne_pm, hr_ne_pl, hpr_ne_m,
            hpr_ne_pm, hr_ne_pr, hm_ne_pm, hr_ne_m, hr_ne_pm]
      have he13 : ePS ≠ eSPl := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPl))
      have he14 : ePS ≠ eSPr := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPr))
      have he15 : ePS ≠ ePM := fun h ↦ hpS_ne_pl (hsPS.symm.trans (h ▸ hsPM'))
      have he16 : ePS ≠ eMPm := fun h ↦ hpS_ne_m (hsPS.symm.trans (h ▸ hsMPm))
      have he34 : eSPl ≠ eSPr := fun h ↦ hpl_ne_pr (htSPl.symm.trans (h ▸ htSPr))
      have he35 : eSPl ≠ ePM := fun h ↦ hs_ne_pl (hsSPl.symm.trans (h ▸ hsPM'))
      have he36 : eSPl ≠ eMPm := fun h ↦ hs_ne_m (hsSPl.symm.trans (h ▸ hsMPm))
      have he45 : eSPr ≠ ePM := fun h ↦ hs_ne_pl (hsSPr.symm.trans (h ▸ hsPM'))
      have he46 : eSPr ≠ eMPm := fun h ↦ hs_ne_m (hsSPr.symm.trans (h ▸ hsMPm))
      have he56 : ePM ≠ eMPm := fun h ↦ hpl_ne_m (hsPM'.symm.trans (h ▸ hsMPm))
      have hndE : (ruleSwap3.lhsEdges.map (fun e ↦ eMap e.id)).Nodup := by
        simp [eMap, heRed_ne ePS hmPS, he13, he14, he15, he16, (heRed_ne eSPl hmSPl).symm,
          (heRed_ne eSPr hmSPr).symm, (heRed_ne ePM hmPM).symm, (heRed_ne eMPm hmMPm).symm, he34,
            he35, he36, he45, he46, he56]
      have hvm : ValidMatch ruleSwap3 G ⟨env, nMap, eMap⟩ := by
        refine ⟨?_, fun u hu v hv h ↦ nodup_id_map_inj hndN hu hv h, ?_, ?_, ?_, ?_,
          fun a ha b hb h ↦ nodup_edge_map_inj hndE ha hb h, ?_, ?_, ?_, ?_, ?_, trivial⟩
        · intro u hu; simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hpSMem; exact hSNode.1; exact hPlNode.1; exact hPrNode.1; exact hMNode.1;
              exact hPmNode.1; exact hp.2.2.1]
        · intro u hu; simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hp.2.2.2.2.1 | simp [env, nMap]
        · intro u hu; simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            [trivial; exact hSNode.2.1; exact hPlNode.2.1; exact hPrNode.2.1; exact hMNode.2.1;
              exact hPmNode.2.1; exact hp.2.2.2.1]
        · intro u hu hrt; simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hrt (by decide) | (rw [hp.2.2.2.2.2.2.2]; simp [nMap])
        · intro e he; simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hePS; exact her; exact heSPl; exact heSPr; exact hePM; exact heMPm]
        · intro e he; simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hsPS; exact hsr; exact hsSPl; exact hsSPr; exact hsPM'; exact hsMPm]
        · intro e he; simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact htPS; exact htr; exact htSPl; exact htSPr; exact htPM; exact htMPm]
        · intro e he; simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hlPS; exact hlr; exact hlSPl; exact hlSPr; exact hlPM; exact hlMPm]
        · intro e he; simp only [ruleSwap3_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hmPS; exact hmr; exact hmSPl; exact hmSPr; exact hmPM; exact hmMPm]
        · intro u hu hnotR e he hinc
          simp only [ruleSwap3_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨rEdge 2 7 2 .red, by simp,
                      (redNode_only_incident_edge hs ⟨her, hsr, htr, hmr, hlr, huniqR⟩
                        he hinc).symm⟩
                  | simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleSwap3 (by simp)) hvm
  · cases lm with
    | nil =>
      refine ⟨ruleSwap2, by simp, ?_⟩
      let nMap : ℕ → ℕ := fun id ↦
        if id = 1 then pM else if id = 2 then mv else if id = 4 then pS
        else if id = 5 then s else if id = 6 then pl.1 else if id = 7 then pr.1 else r
      let eMap : ℕ → ℕ := fun id ↦
        if id = 1 then ePM else if id = 3 then ePS else if id = 4 then er
        else if id = 5 then eSPl else eSPr
      let env : Env :=
        { Env.default with
          listVal := fun x ↦ if x = "a" then G.nodeLabel pM else if x = "b" then G.nodeLabel mv
            else if x = "d" then G.nodeLabel pS else if x = "e" then G.nodeLabel s
            else if x = "f" then G.nodeLabel pl.1 else G.nodeLabel pr.1 }
      have hndN : (ruleSwap2.lhsNodes.map (fun u ↦ nMap u.id)).Nodup := by
        simp [nMap, hpM_ne_m, hpS_ne_pM.symm, hs_ne_pM.symm, hdepth2, hpr_ne_pM.symm, hr_ne_pM,
          hpS_ne_m.symm, hs_ne_m.symm, hpl_ne_m.symm, hpr_ne_m.symm, hr_ne_m, hpS_ne_s, hpS_ne_pl,
            hpS_ne_pr, hr_ne_pS, hs_ne_pl, hs_ne_pr, hr_ne_s, hpl_ne_pr, hr_ne_pl, hr_ne_pr]
      have he13 : ePM ≠ ePS := fun h ↦ hpS_ne_pM.symm (hsPM.symm.trans (h ▸ hsPS))
      have he15 : ePM ≠ eSPl := fun h ↦ hs_ne_pM.symm (hsPM.symm.trans (h ▸ hsSPl))
      have he16 : ePM ≠ eSPr := fun h ↦ hs_ne_pM.symm (hsPM.symm.trans (h ▸ hsSPr))
      have he35 : ePS ≠ eSPl := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPl))
      have he36 : ePS ≠ eSPr := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPr))
      have he56 : eSPl ≠ eSPr := fun h ↦ hpl_ne_pr (htSPl.symm.trans (h ▸ htSPr))
      have hndE : (ruleSwap2.lhsEdges.map (fun e ↦ eMap e.id)).Nodup := by
        simp [eMap, he13, heRed_ne ePM hmPM, he15, he16, heRed_ne ePS hmPS, he35, he36,
          (heRed_ne eSPl hmSPl).symm, (heRed_ne eSPr hmSPr).symm, he56]
      have hvm : ValidMatch ruleSwap2 G ⟨env, nMap, eMap⟩ := by
        refine ⟨?_, fun u hu v hv h ↦ nodup_id_map_inj hndN hu hv h, ?_, ?_, ?_, ?_,
          fun a ha b hb h ↦ nodup_edge_map_inj hndE ha hb h, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu; simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hPMNode.1; exact hMNode.1; exact hpSMem; exact hSNode.1; exact hPlNode.1;
              exact hPrNode.1; exact hp.2.2.1]
        · intro u hu; simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hp.2.2.2.2.1 | simp [env, nMap]
        · intro u hu; simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hPMNode.2.1; exact hMNode.2.1; trivial; exact hSNode.2.1; exact hPlNode.2.1;
              exact hPrNode.2.1; exact hp.2.2.2.1]
        · intro u hu hrt; simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hrt (by decide) | (rw [hp.2.2.2.2.2.2.2]; simp [nMap])
        · intro e he; simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hePM; exact hePS; exact her; exact heSPl; exact heSPr]
        · intro e he; simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hsPM; exact hsPS; exact hsr; exact hsSPl; exact hsSPr]
        · intro e he; simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact htPM; exact htPS; exact htr; exact htSPl; exact htSPr]
        · intro e he; simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hlPM; exact hlPS; exact hlr; exact hlSPl; exact hlSPr]
        · intro e he; simp only [ruleSwap2_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl <;>
            [exact hmPM; exact hmPS; exact hmr; exact hmSPl; exact hmSPr]
        · intro u hu hnotR e he hinc
          simp only [ruleSwap2_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨rEdge 4 8 5 .red, by simp,
                      (redNode_only_incident_edge hs ⟨her, hsr, htr, hmr, hlr, huniqR⟩
                        he hinc).symm⟩
                  | simp [Rule.mem_rhsNodeIds] at hnotR
        · simpa [nMap] using hs.outDeg_of_subtreeAt hsubM
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleSwap2 (by simp)) hvm
    | node pm lml lmr =>
      refine ⟨ruleSwap1, by simp, ?_⟩
      have heMPmPair : (mv, pm.1) ∈ bstEdgePairs g nt :=
        (bstEdgePairs_children_of_subtreeAt hs.nt_distinct hs.green_notMem_nt hsubM pm.1).mpr
          (Or.inl rfl)
      obtain ⟨eMPm, heMPm, hsMPm, htMPm, hmMPm, hlMPm⟩ :=
        hs.unmarked_complete (mv, pm.1) (Finset.mem_union_right _ heMPmPair)
      have hpmMem : pm.1 ∈ NodeTree.ids nt := (mem_bstEdgePairs_endpoints heMPmPair).2
      have hPmNode := hs.bst_nodes pm.1 hpmMem
      have hpmInLr : pm.1 ∈ NodeTree.ids lr := by
        have hsubL : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) :=
          NodeTree.subtreeAt_trans hs.nt_distinct hsubS (by simp [NodeTree.subtreeAt_node,
            hs_ne_pl])
        have hsubMInL : NodeTree.subtreeAt mv (.node pl ll lr) =
            some (.node (mv, km) (.node pm lml lmr) .nil) := by
          obtain ⟨k', l', r', hs'⟩ := NodeTree.exists_subtreeAt_of_mem hmInL
          have htr' := NodeTree.subtreeAt_trans hs.nt_distinct hsubL hs'
          rw [hsubM] at htr'; simp only [Option.some.injEq] at htr'; rw [htr']; exact hs'
        rw [NodeTree.subtreeAt_node] at hsubMInL
        simp only [hpl_ne_m, ↓reduceIte] at hsubMInL
        have hmNotLL : mv ∉ NodeTree.ids ll := Finset.disjoint_right.mp hndL.2.2.2.2 hmInLr
        rw [NodeTree.subtreeAt_eq_none_of_notMem hmNotLL, Option.or] at hsubMInL
        exact (NodeTree.subtreeAt_spec hsubMInL).2.1 (by simp)
      have hpmInL : pm.1 ∈ NodeTree.ids (.node pl ll lr) :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ hpmInLr)
      have hs_ne_pm : s ≠ pm.1 := fun h ↦ hsNotL (h ▸ hpmInL)
      have hpS_ne_pm : pS ≠ pm.1 :=
        parent_ne_strict_descendant hs.nt_distinct hs.green_notMem_nt hsubS hpS
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpmInL)) (Ne.symm hs_ne_pm)
      have hpl_ne_pm : pl.1 ≠ pm.1 := fun h ↦ hndL.2.2.2.1 (h ▸ hpmInLr)
      have hpr_ne_pm : pr.1 ≠ pm.1 := fun h ↦
        Finset.disjoint_right.mp hdisjLR (by simp) (h ▸ hpmInL)
      have hm_ne_pm : mv ≠ pm.1 :=
        ne_of_mem_bstEdgePairs hs.nt_distinct hs.green_notMem_nt heMPmPair
      have hpM_ne_pm : pM ≠ pm.1 := by
        intro heq; subst heq
        have h1Int : (pm.1, mv) ∈ NodeTree.internalEdges nt := by
          cases nt with
          | nil => simp at hpM
          | node q tl tr =>
            simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at hpM
            exact hpM.resolve_left (fun h' ↦ hs.green_notMem_nt (h'.1 ▸ hpM_mem))
        have h2Int : (mv, pm.1) ∈ NodeTree.internalEdges nt := by
          cases nt with
          | nil => simp at heMPmPair
          | node q tl tr =>
            simp only [bstEdgePairs_node, Finset.mem_insert, Prod.mk.injEq] at heMPmPair
            exact heMPmPair.resolve_left (fun h' ↦ hs.green_notMem_nt (h'.1 ▸ hp.2.1))
        have hlt1 := NodeTree.subHeight_lt_of_internalEdge hs.nt_distinct h1Int
        have hlt2 := NodeTree.subHeight_lt_of_internalEdge hs.nt_distinct h2Int
        omega
      have hr_ne_pm : pm.1 ≠ r := fun h ↦ by
        have := hPmNode.2.1; rw [h, hp.2.2.2.1] at this; cases this
      let nMap : ℕ → ℕ := fun id ↦
        if id = 1 then pM else if id = 2 then mv else if id = 3 then pm.1
        else if id = 4 then pS else if id = 5 then s else if id = 6 then pl.1
        else if id = 7 then pr.1 else r
      let eMap : ℕ → ℕ := fun id ↦
        if id = 1 then ePM else if id = 2 then eMPm else if id = 3 then ePS
        else if id = 4 then er else if id = 5 then eSPl else eSPr
      let env : Env :=
        { Env.default with
          listVal := fun x ↦ if x = "a" then G.nodeLabel pM else if x = "b" then G.nodeLabel mv
            else if x = "c" then G.nodeLabel pm.1 else if x = "d" then G.nodeLabel pS
            else if x = "e" then G.nodeLabel s else if x = "f" then G.nodeLabel pl.1
            else G.nodeLabel pr.1 }
      have hndN : (ruleSwap1.lhsNodes.map (fun u ↦ nMap u.id)).Nodup := by
        simp [nMap, hpM_ne_m, hpM_ne_pm, hpS_ne_pM.symm, hs_ne_pM.symm, hdepth2, hpr_ne_pM.symm,
          hr_ne_pM, hm_ne_pm, hpS_ne_m.symm, hs_ne_m.symm, hpl_ne_m.symm, hpr_ne_m.symm, hr_ne_m,
            hpS_ne_pm.symm, hs_ne_pm.symm, hpl_ne_pm.symm, hpr_ne_pm.symm, hr_ne_pm, hpS_ne_s,
              hpS_ne_pl, hpS_ne_pr, hr_ne_pS, hs_ne_pl, hs_ne_pr, hr_ne_s, hpl_ne_pr, hr_ne_pl,
                hr_ne_pr]
      have he12 : ePM ≠ eMPm := fun h ↦ hpM_ne_m (hsPM.symm.trans (h ▸ hsMPm))
      have he13 : ePM ≠ ePS := fun h ↦ hpS_ne_pM.symm (hsPM.symm.trans (h ▸ hsPS))
      have he15 : ePM ≠ eSPl := fun h ↦ hs_ne_pM.symm (hsPM.symm.trans (h ▸ hsSPl))
      have he16 : ePM ≠ eSPr := fun h ↦ hs_ne_pM.symm (hsPM.symm.trans (h ▸ hsSPr))
      have he23 : eMPm ≠ ePS := fun h ↦ hpS_ne_m.symm (hsMPm.symm.trans (h ▸ hsPS))
      have he25 : eMPm ≠ eSPl := fun h ↦ hs_ne_m.symm (hsMPm.symm.trans (h ▸ hsSPl))
      have he26 : eMPm ≠ eSPr := fun h ↦ hs_ne_m.symm (hsMPm.symm.trans (h ▸ hsSPr))
      have he35 : ePS ≠ eSPl := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPl))
      have he36 : ePS ≠ eSPr := fun h ↦ hpS_ne_s (hsPS.symm.trans (h ▸ hsSPr))
      have he56 : eSPl ≠ eSPr := fun h ↦ hpl_ne_pr (htSPl.symm.trans (h ▸ htSPr))
      have hndE : (ruleSwap1.lhsEdges.map (fun e ↦ eMap e.id)).Nodup := by
        simp [eMap, he12, he13, heRed_ne ePM hmPM, he15, he16, he23, heRed_ne eMPm hmMPm, he25,
          he26, heRed_ne ePS hmPS, he35, he36, (heRed_ne eSPl hmSPl).symm,
            (heRed_ne eSPr hmSPr).symm, he56]
      have hvm : ValidMatch ruleSwap1 G ⟨env, nMap, eMap⟩ := by
        refine ⟨?_, fun u hu v hv h ↦ nodup_id_map_inj hndN hu hv h, ?_, ?_, ?_, ?_,
          fun a ha b hb h ↦ nodup_edge_map_inj hndE ha hb h, ?_, ?_, ?_, ?_, ?_, trivial⟩
        · intro u hu; simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hPMNode.1; exact hMNode.1; exact hPmNode.1; exact hpSMem; exact hSNode.1;
              exact hPlNode.1; exact hPrNode.1; exact hp.2.2.1]
        · intro u hu; simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hp.2.2.2.2.1 | simp [env, nMap]
        · intro u hu; simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hPMNode.2.1; exact hMNode.2.1; exact hPmNode.2.1; trivial; exact hSNode.2.1;
              exact hPlNode.2.1; exact hPrNode.2.1; exact hp.2.2.2.1]
        · intro u hu hrt; simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil,
          or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hrt (by decide) | (rw [hp.2.2.2.2.2.2.2]; simp [nMap])
        · intro e he; simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hePM; exact heMPm; exact hePS; exact her; exact heSPl; exact heSPr]
        · intro e he; simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hsPM; exact hsMPm; exact hsPS; exact hsr; exact hsSPl; exact hsSPr]
        · intro e he; simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact htPM; exact htMPm; exact htPS; exact htr; exact htSPl; exact htSPr]
        · intro e he; simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hlPM; exact hlMPm; exact hlPS; exact hlr; exact hlSPl; exact hlSPr]
        · intro e he; simp only [ruleSwap1_lhsEdges, List.mem_cons, List.not_mem_nil,
          or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
            [exact hmPM; exact hmMPm; exact hmPS; exact hmr; exact hmSPl; exact hmSPr]
        · intro u hu hnotR e he hinc
          simp only [ruleSwap1_lhsNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨rEdge 4 8 5 .red, by simp,
                      (redNode_only_incident_edge hs ⟨her, hsr, htr, hmr, hlr, huniqR⟩
                        he hinc).symm⟩
                  | simp [Rule.mem_rhsNodeIds] at hnotR
      exact RuleApplicable.of_validMatch
        (wellFormed_repairedRules ruleSwap1 (by simp)) hvm

end Papers.arxiv_2601_03897

end
