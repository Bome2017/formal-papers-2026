module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedColoring

/-!
# Fixed Paths in Subgraph `A` and Crossing Returns (`arXiv:2610.09648`)

This module constructs the fixed directed input and return paths in `subA` (`subAFixedInput`,
`subAFixedReturn`), proves their `boundC` / `boundI` / `boundW` bounds and ordinary root-edge
endings, and supplies the crossing-based zero return (`subA_return_via_crossing`) in
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 219–225, and `\label{lem:positive-root-path}`, line 257).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section FixedPathsAndCrossingReturn
variable {α β : Type*}

private lemma isLink_toWalk_congr {γ δ : Type*} {G : Graph γ δ} {e₁ e₂ : δ} {a b : γ}
    (he : e₁ = e₂) (h₁ : G.IsLink e₁ a b) : h₁.toWalk = (he ▸ h₁).toWalk := by
  subst he; rfl

private lemma rootedTreeWalk_split_transfer (J : ArmedRootedGraph α β) [DecidableEq (α ⊕ ℕ)]
    {x u : α ⊕ ℕ} (hx : x ∈ V(J.graph))
    (hedge : ∀ f ∈ (rootedTreeWalk J x hx).edges, f ∈ E(subA J))
    (hux : u ∈ (rootedTreeWalk J x hx).support) :
    (rootedTreeWalk J x hx).transfer (subA_le J) hedge =
      (((rootedTreeWalk J x hx).takeUntil u hux).transfer (subA_le J) fun f hf ↦
        hedge f ((rootedTreeWalk J x hx).edges_takeUntil_subset_edges hux hf)).append
      (((rootedTreeWalk J x hx).dropUntil u hux).transfer (subA_le J) fun f hf ↦
        hedge f ((rootedTreeWalk J x hx).edges_dropUntil_subset_edges hux hf)) := by
  have hta := (rootedTreeWalk J x hx).takeUntil_append_dropUntil hux
  calc (rootedTreeWalk J x hx).transfer (subA_le J) hedge
      = (((rootedTreeWalk J x hx).takeUntil u hux).append
          ((rootedTreeWalk J x hx).dropUntil u hux)).transfer (subA_le J)
          (fun f hf ↦ hedge f (by rwa [hta] at hf)) :=
        Graph.Walk.transfer_congr (subA_le J) _ _ hta.symm
    _ = _ := Graph.Walk.transfer_append (subA_le J) _ _ _

private lemma exists_redBlue_of_mem_subA_blue (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) (hne : u ≠ J.root) (hb : isBlueLabel J (branchRoot J u)) :
    ∃ e x y, ∃ (hy : y ∈ V(J.graph)), IsRedBlueEdge J e x y ∧
      u ∈ (rootedTreeWalk J y hy).support := by
  rcases (mem_subA_iff J).mp hu with rfl | ⟨e, x, y, hx, hy, hrb, hux | huy⟩ | ⟨s, hs, _, hus⟩
  · exact (hne rfl).elim
  · have hbr := branchRoot_eq_of_mem_rootedTreeWalk J hx hux hne
    exact (isRedLabel_disjoint_isBlueLabel J ⟨hbr ▸ hrb.red, hb⟩).elim
  · exact ⟨e, x, y, hy, hrb, huy⟩
  · rw [hus] at hb
    exact (isRedLabel_disjoint_isBlueLabel J
      ⟨(isRedLabel_def J _).mpr
        (Or.inl ((isMainArmLabel_def J _).mpr ⟨s, hs, (branchRoot_armTarget J hs).symm⟩)),
        hb⟩).elim

private lemma exists_redBlue_of_mem_subA_red_not_armTarget (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) (hne : u ≠ J.root) (hr : isRedLabel J (branchRoot J u))
    (hntar : u ∉ J.armTargets) :
    ∃ e x y, ∃ (hx : x ∈ V(J.graph)), IsRedBlueEdge J e x y ∧
      u ∈ (rootedTreeWalk J x hx).support := by
  rcases (mem_subA_iff J).mp hu with rfl | ⟨e, x, y, hx, hy, hrb, hux | huy⟩ | ⟨s, hs, _, hus⟩
  · exact (hne rfl).elim
  · exact ⟨e, x, y, hx, hrb, hux⟩
  · have hbr := branchRoot_eq_of_mem_rootedTreeWalk J hy huy hne
    exact (isRedLabel_disjoint_isBlueLabel J ⟨hr, hbr ▸ hrb.blue⟩).elim
  · exact (hntar (hus ▸ hs)).elim

private lemma exists_crossingBlueInput (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) (hne : u ≠ J.root) (hb : isBlueLabel J (branchRoot J u)) :
    ∃ p : (subA J).Walk J.root u,
      p.IsPath ∧ p.FollowsOrientation (subA_orient J) ∧
      ∃ e x y, IsRedBlueEdge J e x y ∧ J.graph.dist J.root u ≤ J.graph.dist J.root y ∧
        p.length =
          J.graph.dist J.root x + 1 + (J.graph.dist J.root y - J.graph.dist J.root u) := by
  classical
  obtain ⟨e, x, y, hy, hrb, huy⟩ := exists_redBlue_of_mem_subA_blue J hu hne hb
  have hx := hrb.left_mem; have hlA := subA_isLink_of_redBlue J hrb
  let px := (rootedTreeWalk J x hx).transfer (subA_le J)
    (subA_rootedTreeWalk_edges_subset J hlA.left_mem)
  let ty := ((rootedTreeWalk J y hy).takeUntil u huy).transfer (subA_le J) fun f hf ↦
    subA_rootedTreeWalk_edges_subset J hlA.right_mem f
      ((rootedTreeWalk J y hy).edges_takeUntil_subset_edges huy hf)
  let dy := ((rootedTreeWalk J y hy).dropUntil u huy).transfer (subA_le J) fun f hf ↦
    subA_rootedTreeWalk_edges_subset J hlA.right_mem f
      ((rootedTreeWalk J y hy).edges_dropUntil_subset_edges huy hf)
  have hsplit_y :=
    rootedTreeWalk_split_transfer J hy (subA_rootedTreeWalk_edges_subset J hlA.right_mem) huy
  have hroot_dy : J.root ∉ dy.support := fun hm ↦ by
    rw [Graph.Walk.support_transfer] at hm
    exact notMem_dropUntil_start (rootedTreeWalk_isPath J hy) huy hne hm
  have hne_br : branchRoot J x ≠ branchRoot J y := fun h ↦
    isRedLabel_disjoint_isBlueLabel J ⟨h ▸ hrb.red, hrb.blue⟩
  have hdisj : ∀ w ∈ px.support, w ∉ dy.reverse.support := fun w hwx hwy ↦ by
    rw [Graph.Walk.support_reverse, List.mem_reverse, Graph.Walk.support_transfer] at hwy
    rw [Graph.Walk.support_transfer] at hwx
    have hwr := rootedTreeWalk_disjoint_of_branchRoot_ne J hx hy hne_br hwx
      ((rootedTreeWalk J y hy).support_dropUntil_subset_support huy hwy)
    exact hroot_dy (by rw [Graph.Walk.support_transfer]; exact hwr ▸ hwy)
  have hdy_p : dy.reverse.IsPath := (Graph.Walk.isPath_reverse _).mpr
    ((Graph.Walk.isPath_transfer ..).mpr ((rootedTreeWalk_isPath J hy).dropUntil huy))
  have hcons_p : (hlA.toWalk.append dy.reverse).IsPath := by
    rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append,
      Graph.Walk.isPath_cons]
    exact ⟨hdy_p, hdisj x px.end_mem_support⟩
  have hp_path : (px.append (hlA.toWalk.append dy.reverse)).IsPath := by
    refine isPath_append_of_disjoint ((Graph.Walk.isPath_transfer ..).mpr
      (rootedTreeWalk_isPath J hx)) hcons_p fun w hwx hwc ↦ ?_
    rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append,
      Graph.Walk.support_cons, List.mem_cons] at hwc
    exact hwc.elim id fun hwd ↦ (hdisj w hwx hwd).elim
  have hpy_fo := subA_orient_tree_blue J hlA.right_mem hrb.right_ne hrb.blue
  have hdy_fo : dy.reverse.FollowsOrientation (subA_orient J) := by
    change ((rootedTreeWalk J y _).transfer _ _).reverse.FollowsOrientation _ at hpy_fo
    rw [hsplit_y, Graph.Walk.reverse_append, Graph.Walk.followsOrientation_append] at hpy_fo
    exact hpy_fo.1
  have hp_fo : (px.append (hlA.toWalk.append dy.reverse)).FollowsOrientation (subA_orient J) :=
    (Graph.Walk.followsOrientation_append ..).mpr
      ⟨subA_orient_tree_red J hlA.left_mem hrb.left_ne hrb.red,
        (Graph.Walk.followsOrientation_append ..).mpr ⟨subA_orient_redBlue J hrb, hdy_fo⟩⟩
  have hty_len : ty.length = J.graph.dist J.root u := by
    rw [Graph.Walk.length_transfer, rootedTreeWalk_takeUntil J hy huy, rootedTreeWalk_length J]
  have hsum_y : ty.length + dy.length = J.graph.dist J.root y := by
    rw [← Graph.Walk.length_append, ← hsplit_y, Graph.Walk.length_transfer,
      rootedTreeWalk_length J]
  refine ⟨px.append (hlA.toWalk.append dy.reverse), hp_path, hp_fo, e, x, y, hrb, by omega, ?_⟩
  rw [Graph.Walk.length_append, Graph.Walk.length_append, Graph.IsLink.length_toWalk,
    Graph.Walk.length_reverse, Graph.Walk.length_transfer, rootedTreeWalk_length J hx]
  omega

/-- Canonical fixed input path `J.root →* u` in `subA J` for `u ∈ V(subA J)` (`new.tex`
lines 219–222). -/
noncomputable def subAFixedInput (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J)) :
    (subA J).Walk J.root u := by
  classical
  exact if h0 : u = J.root then h0.symm ▸ .nil
    else if hr : isRedLabel J (branchRoot J u) then
      (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hu)
    else
      have hb : isBlueLabel J (branchRoot J u) := (isBlueLabel_def J _).mpr
        ⟨branchRoot_mem_rootNeighbors J ((subA_le J).vertexSet_mono hu) h0, hr⟩
      Classical.choose (exists_crossingBlueInput J hu h0 hb)

lemma subAFixedInput_isPath (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J)) :
    (subAFixedInput J hu).IsPath := by
  classical
  simp only [subAFixedInput]; split_ifs with h0 hr
  · subst h0; simp
  · exact (Graph.Walk.isPath_transfer ..).mpr
      (rootedTreeWalk_isPath J ((subA_le J).vertexSet_mono hu))
  · exact (Classical.choose_spec (exists_crossingBlueInput J hu h0 ((isBlueLabel_def J _).mpr
      ⟨branchRoot_mem_rootNeighbors J ((subA_le J).vertexSet_mono hu) h0, hr⟩))).1

lemma subAFixedInput_followsOrientation (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) : (subAFixedInput J hu).FollowsOrientation (subA_orient J) := by
  classical
  simp only [subAFixedInput]; split_ifs with h0 hr
  · subst h0; exact Graph.Walk.followsOrientation_nil _
  · exact subA_orient_tree_red J hu h0 hr
  · exact (Classical.choose_spec (exists_crossingBlueInput J hu h0 ((isBlueLabel_def J _).mpr
      ⟨branchRoot_mem_rootNeighbors J ((subA_le J).vertexSet_mono hu) h0, hr⟩))).2.1

theorem subAFixedInput_length_le (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J))
    {R : ℕ} (hR : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R) :
    (u = J.root → (subAFixedInput J hu).length = 0) ∧
    (isRedLabel J (branchRoot J u) → (subAFixedInput J hu).length = J.graph.dist J.root u) ∧
    (u ≠ J.root → (subAFixedInput J hu).length ≤ 2 * R + 1 - J.graph.dist J.root u) ∧
    (subAFixedInput J hu).length ≤ boundC R (J.graph.dist J.root u) ∧
    ((isRedLabel J (branchRoot J u) ∨ 2 ≤ J.graph.dist J.root u) →
      (subAFixedInput J hu).length ≤ boundI R (J.graph.dist J.root u)) := by
  classical
  have huJ := (subA_le J).vertexSet_mono hu
  have huR := hR u huJ
  by_cases h0 : u = J.root
  · have hlen0 : (subAFixedInput J hu).length = 0 := by
      subst h0; simp [subAFixedInput]
    have hnr : ¬ isRedLabel J (branchRoot J u) := fun hr ↦ by
      rw [h0, branchRoot_root] at hr
      exact root_notMem_rootNeighbors J (isRedLabel_subset J hr)
    exact ⟨fun _ ↦ hlen0, fun hr ↦ (hnr hr).elim, fun h ↦ (h h0).elim,
      by simp [hlen0, h0], fun _ ↦ by rw [hlen0]; exact Nat.zero_le _⟩
  · have hz_pos : 1 ≤ J.graph.dist J.root u :=
      (J.connected.reachable J.root_mem huJ).pos_dist_of_ne (Ne.symm h0)
    by_cases hr : isRedLabel J (branchRoot J u)
    · have hlen : (subAFixedInput J hu).length = J.graph.dist J.root u := by
        simp [subAFixedInput, h0, hr, Graph.Walk.length_transfer, rootedTreeWalk_length]
      have hI : (subAFixedInput J hu).length ≤ boundI R (J.graph.dist J.root u) :=
        hlen.le.trans (le_boundI hz_pos huR)
      exact ⟨fun h ↦ (h0 h).elim, fun _ ↦ hlen, fun _ ↦ by omega,
        hI.trans (boundI_le_boundC hz_pos huR), fun _ ↦ hI⟩
    · have hb : isBlueLabel J (branchRoot J u) := (isBlueLabel_def J _).mpr
        ⟨branchRoot_mem_rootNeighbors J huJ h0, hr⟩
      have hspec := Classical.choose_spec (exists_crossingBlueInput J hu h0 hb)
      obtain ⟨e, x, y, hrb, hdy, hlen_eq⟩ := hspec.2.2
      have hlen_def : (subAFixedInput J hu).length =
          (Classical.choose (exists_crossingBlueInput J hu h0 hb)).length := by
        simp [subAFixedInput, h0, hr]
      have hbd : (subAFixedInput J hu).length ≤ 2 * R + 1 - J.graph.dist J.root u := by
        have hxR := hR x hrb.left_mem; have hyR := hR y hrb.right_mem; omega
      exact ⟨fun h ↦ (h0 h).elim, fun h ↦ (hr h).elim, fun _ ↦ hbd,
        hbd.trans (two_mul_add_one_sub_le_boundC hz_pos),
        fun hc ↦ hbd.trans (two_mul_add_one_sub_le_boundI (hc.resolve_left hr) huR)⟩

private lemma blueTreeWalk_reverse_ordRootEdge (J : ArmedRootedGraph α β) {y : α ⊕ ℕ}
    (hyA : y ∈ V(subA J)) (hy : y ∈ V(J.graph)) (hynr : y ≠ J.root)
    (hb : isBlueLabel J (branchRoot J y)) (hns : ¬ isSecArmLabel J (branchRoot J y)) :
    ∃ (e₀ : β) (h₀ : (subA J).IsLink (Sum.inl e₀) (branchRoot J y) J.root)
      (dy : (subA J).Walk y (branchRoot J y)),
      ((rootedTreeWalk J y hy).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hyA)).reverse = dy.append h₀.toWalk ∧
      (∀ w ∈ dy.support, w ∈ (rootedTreeWalk J y hy).support ∧ w ≠ J.root) ∧
      branchRoot J y ∈ J.ordVerts := by
  classical
  set y₀ := branchRoot J y
  have hy₀_mem := branchRoot_mem_rootedTreeWalk J hy hynr
  have hy₀_rn := branchRoot_mem_rootNeighbors J hy hynr
  have hy₀V := (rootNeighbors_subset J hy₀_rn).1
  have hy₀_nr := (rootNeighbors_subset J hy₀_rn).2
  have hbr_id := branchRoot_idempotent J hy hynr
  obtain ⟨hJ, htw_y₀⟩ := rootedTreeWalk_rootNeighbor J hy₀_rn
  have hy₀_ord := isBlueLabel_not_secArm_ord J hy₀V hy₀_nr (hbr_id.symm ▸ hb) (hbr_id.symm ▸ hns)
  have he_ord := (rootedParent_not_posGeodesic_props J hy₀_ord.1 hy₀_ord.2).2
  obtain ⟨e₀, he₀⟩ := J.ordEdges_eq_inl he_ord
  have h₀J : J.graph.IsLink (Sum.inl e₀) J.root y₀ := he₀ ▸ hJ
  have hedge := subA_rootedTreeWalk_edges_subset J hyA
  have hedge_tail : ∀ f ∈ ((rootedTreeWalk J y hy).dropUntil y₀ hy₀_mem).edges,
      f ∈ E(subA J) :=
    fun f hf ↦ hedge f ((rootedTreeWalk J y hy).edges_dropUntil_subset_edges hy₀_mem hf)
  have htw_eq : rootedTreeWalk J y hy =
      h₀J.toWalk.append ((rootedTreeWalk J y hy).dropUntil y₀ hy₀_mem) := by
    have ht := (rootedTreeWalk J y hy).takeUntil_append_dropUntil hy₀_mem
    rw [rootedTreeWalk_takeUntil J hy hy₀_mem, htw_y₀, isLink_toWalk_congr he₀ hJ] at ht
    exact ht.symm
  have hedge_hd : ∀ f ∈ h₀J.toWalk.edges, f ∈ E(subA J) := fun f hf ↦
    hedge f (by rw [htw_eq, Graph.Walk.edges_append, List.mem_append]; exact Or.inl hf)
  have h₀A : (subA J).IsLink (Sum.inl e₀) J.root y₀ :=
    ((subA_le J).isLink_iff (hedge_hd (Sum.inl e₀) (by simp))).mpr h₀J
  have hpy_eq : ((rootedTreeWalk J y hy).transfer (subA_le J) hedge).reverse =
      (((rootedTreeWalk J y hy).dropUntil y₀ hy₀_mem).transfer (subA_le J)
        hedge_tail).reverse.append h₀A.symm.toWalk := by
    calc ((rootedTreeWalk J y hy).transfer (subA_le J) hedge).reverse
        = ((h₀J.toWalk.append ((rootedTreeWalk J y hy).dropUntil y₀ hy₀_mem)).transfer
            (subA_le J) (fun f hf ↦ hedge f (by rw [htw_eq]; exact hf))).reverse := by
          congr 1; exact Graph.Walk.transfer_congr (subA_le J) _ _ htw_eq
      _ = ((h₀J.toWalk.transfer (subA_le J) hedge_hd).append
            (((rootedTreeWalk J y hy).dropUntil y₀ hy₀_mem).transfer (subA_le J)
              hedge_tail)).reverse := by
          congr 1; exact Graph.Walk.transfer_append (subA_le J) _ _ _
      _ = (((rootedTreeWalk J y hy).dropUntil y₀ hy₀_mem).transfer (subA_le J)
            hedge_tail).reverse.append h₀A.symm.toWalk := by
          rw [Graph.Walk.reverse_append, Graph.IsLink.transfer_toWalk,
            Graph.IsLink.reverse_toWalk]
  refine ⟨e₀, h₀A.symm, _, hpy_eq, fun w hw ↦ ?_, hy₀_ord.1.1⟩
  rw [Graph.Walk.support_reverse, List.mem_reverse, Graph.Walk.support_transfer] at hw
  exact ⟨(rootedTreeWalk J y hy).support_dropUntil_subset_support hy₀_mem hw,
    fun hwr ↦ notMem_dropUntil_start (rootedTreeWalk_isPath J hy) hy₀_mem hy₀_nr (hwr ▸ hw)⟩

private lemma redBlue_crossing_return_walk (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y u : α ⊕ ℕ}
    (hrb : IsRedBlueEdge J e x y) (hux : u ∈ (rootedTreeWalk J x hrb.left_mem).support)
    (hne : u ≠ J.root) :
    ∃ p : (subA J).Walk u J.root,
      p.IsPath ∧ p.FollowsOrientation (subA_orient J) ∧
      J.graph.dist J.root u ≤ J.graph.dist J.root x ∧
      p.length = (J.graph.dist J.root x - J.graph.dist J.root u) + 1 + J.graph.dist J.root y ∧
      (¬ isSecArmLabel J (branchRoot J y) →
        ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root)
          (r : (subA J).Walk u y₀),
          p = r.append h₀.toWalk ∧ y₀ = branchRoot J y ∧ y₀ ∈ J.ordVerts ∧
          isBlueLabel J y₀ ∧ ¬ isSecArmLabel J y₀ ∧
          (∀ w ∈ r.support,
            w ∈ (rootedTreeWalk J x hrb.left_mem).support ∨
            w ∈ (rootedTreeWalk J y hrb.right_mem).support) ∧
          (∀ w ∈ r.support, w ≠ J.root)) := by
  classical
  have hlA := subA_isLink_of_redBlue J hrb
  have hx := hrb.left_mem; have hy := hrb.right_mem
  let tx := ((rootedTreeWalk J x hx).takeUntil u hux).transfer (subA_le J) fun f hf ↦
    subA_rootedTreeWalk_edges_subset J hlA.left_mem f
      ((rootedTreeWalk J x hx).edges_takeUntil_subset_edges hux hf)
  let dx := ((rootedTreeWalk J x hx).dropUntil u hux).transfer (subA_le J) fun f hf ↦
    subA_rootedTreeWalk_edges_subset J hlA.left_mem f
      ((rootedTreeWalk J x hx).edges_dropUntil_subset_edges hux hf)
  let py := (rootedTreeWalk J y hy).transfer (subA_le J)
    (subA_rootedTreeWalk_edges_subset J hlA.right_mem)
  have hsplit_x :=
    rootedTreeWalk_split_transfer J hx (subA_rootedTreeWalk_edges_subset J hlA.left_mem) hux
  have hroot_dx : J.root ∉ dx.support := fun hm ↦ by
    rw [Graph.Walk.support_transfer] at hm
    exact notMem_dropUntil_start (rootedTreeWalk_isPath J hx) hux hne hm
  have hne_br : branchRoot J x ≠ branchRoot J y := fun h ↦
    isRedLabel_disjoint_isBlueLabel J ⟨h ▸ hrb.red, hrb.blue⟩
  have hdisj : ∀ w ∈ dx.support, w ∉ py.reverse.support := fun w hwx hwy ↦ by
    rw [Graph.Walk.support_reverse, List.mem_reverse, Graph.Walk.support_transfer] at hwy
    rw [Graph.Walk.support_transfer] at hwx
    have hwr := rootedTreeWalk_disjoint_of_branchRoot_ne J hx hy hne_br
      ((rootedTreeWalk J x hx).support_dropUntil_subset_support hux hwx) hwy
    exact hroot_dx (by rw [Graph.Walk.support_transfer]; exact hwr ▸ hwx)
  have hpy_p : py.reverse.IsPath := (Graph.Walk.isPath_reverse _).mpr
    ((Graph.Walk.isPath_transfer ..).mpr (rootedTreeWalk_isPath J hy))
  have hcons_p : (hlA.toWalk.append py.reverse).IsPath := by
    rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append,
      Graph.Walk.isPath_cons]
    refine ⟨hpy_p, fun hxm ↦ ?_⟩
    rw [Graph.Walk.support_reverse, List.mem_reverse, Graph.Walk.support_transfer] at hxm
    exact hrb.left_ne (rootedTreeWalk_disjoint_of_branchRoot_ne J hx hy hne_br
      (rootedTreeWalk J x hx).end_mem_support hxm)
  have hp_path : (dx.append (hlA.toWalk.append py.reverse)).IsPath := by
    refine isPath_append_of_disjoint
      ((Graph.Walk.isPath_transfer ..).mpr ((rootedTreeWalk_isPath J hx).dropUntil hux))
      hcons_p fun w hwx hwc ↦ ?_
    rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append,
      Graph.Walk.support_cons, List.mem_cons] at hwc
    exact hwc.elim id fun hwy ↦ (hdisj w hwx hwy).elim
  have hpx_fo := subA_orient_tree_red J hlA.left_mem hrb.left_ne hrb.red
  have hdx_fo : dx.FollowsOrientation (subA_orient J) := by
    change ((rootedTreeWalk J x _).transfer _ _).FollowsOrientation _ at hpx_fo
    rw [hsplit_x, Graph.Walk.followsOrientation_append] at hpx_fo; exact hpx_fo.2
  have hp_fo : (dx.append (hlA.toWalk.append py.reverse)).FollowsOrientation (subA_orient J) :=
    (Graph.Walk.followsOrientation_append ..).mpr
      ⟨hdx_fo, (Graph.Walk.followsOrientation_append ..).mpr
        ⟨subA_orient_redBlue J hrb,
          subA_orient_tree_blue J hlA.right_mem hrb.right_ne hrb.blue⟩⟩
  have htx_len : tx.length = J.graph.dist J.root u := by
    rw [Graph.Walk.length_transfer, rootedTreeWalk_takeUntil J hx hux, rootedTreeWalk_length J]
  have hsum_x : tx.length + dx.length = J.graph.dist J.root x := by
    rw [← Graph.Walk.length_append, ← hsplit_x, Graph.Walk.length_transfer,
      rootedTreeWalk_length J]
  refine ⟨dx.append (hlA.toWalk.append py.reverse), hp_path, hp_fo, by omega, ?_, fun hns ↦ ?_⟩
  · dsimp only [dx, py]
    rw [Graph.Walk.length_append, Graph.Walk.length_append, Graph.IsLink.length_toWalk,
      Graph.Walk.length_reverse, Graph.Walk.length_transfer, Graph.Walk.length_transfer,
      rootedTreeWalk_length J hy]
    have hdx_len : dx.length = ((rootedTreeWalk J x hx).dropUntil u hux).length :=
      Graph.Walk.length_transfer ..
    omega
  · obtain ⟨e₀, h₀, dy, hpy_eq, hdy_sup, hy₀_ord⟩ := blueTreeWalk_reverse_ordRootEdge J
      hlA.right_mem hy hrb.right_ne hrb.blue hns
    refine ⟨e₀, branchRoot J y, h₀, dx.append (hlA.toWalk.append dy), ?_, rfl, hy₀_ord,
      hrb.blue, hns, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hpy_eq, ← Graph.Walk.append_assoc, ← Graph.Walk.append_assoc]
    · simp only [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.cons_append,
        List.nil_append, List.tail_cons, dy.cons_tail_support, List.mem_append] at hw
      rcases hw with hwd | hwy
      · rw [Graph.Walk.support_transfer] at hwd
        exact Or.inl ((rootedTreeWalk J x hx).support_dropUntil_subset_support hux hwd)
      · exact Or.inr (hdy_sup w hwy).1
    · simp only [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.cons_append,
        List.nil_append, List.tail_cons, dy.cons_tail_support, List.mem_append] at hw
      rcases hw with hwd | hwy
      · exact fun h0 ↦ hroot_dx (h0 ▸ hwd)
      · exact (hdy_sup w hwy).2

private lemma not_isSecArmLabel_of_redBlue_ord (J : ArmedRootedGraph α β) {e : β ⊕ ℕ}
    {x y u : α ⊕ ℕ} (hrb : IsRedBlueEdge J e x y)
    (hux : u ∈ (rootedTreeWalk J x hrb.left_mem).support)
    (hu_ord : u ∈ J.ordVerts) (hntar : u ∉ J.armTargets) :
    ¬ isSecArmLabel J (branchRoot J y) := by
  intro hsec; obtain ⟨s', hs', h2, hbr⟩ := (isSecArmLabel_def J _).mp hsec
  have hy_sec := (isSecArmLabel_branch_props J hs' h2).1 y
    ⟨hrb.right_mem, hrb.right_ne⟩ hbr.symm
  have hx_sec := (armInterior_isLink_mem J hs' (Or.inr rfl) hy_sec.1 hy_sec.2.1 hy_sec.2.2
    hrb.link.symm).2
  by_cases hxs : x = s'
  · rw [rootedTreeWalk_congr_right J hrb.left_mem (J.armTargets_subset hs').1 hxs,
      rootedTreeWalk_armTarget J hs', Graph.Walk.support_copy] at hux
    have hu' := (mem_ordVerts_iff J).mp hu_ord
    by_cases hus : u = s'
    · exact hntar (hus ▸ hs')
    · exact hu'.2.2 ((mem_armInteriors_iff J).mpr ⟨s', hs', Or.inl hux, hu'.2.1, hus⟩)
  · have hx_br := branchRoot_secArm_interior J hs' hx_sec hrb.left_ne hxs
    exact isRedLabel_disjoint_isBlueLabel J
      ⟨hrb.red, hx_br ▸ isSecArmLabel_isBlueLabel J
        ((isSecArmLabel_def J _).mpr ⟨s', hs', h2, rfl⟩)⟩

private lemma exists_crossingRedReturn (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) (hne : u ≠ J.root) (hr : isRedLabel J (branchRoot J u))
    (hntar : u ∉ J.armTargets) :
    ∃ p : (subA J).Walk u J.root,
      p.IsPath ∧ p.FollowsOrientation (subA_orient J) ∧
      (∃ e x y, IsRedBlueEdge J e x y ∧ J.graph.dist J.root u ≤ J.graph.dist J.root x ∧
        p.length = (J.graph.dist J.root x - J.graph.dist J.root u) + 1 + J.graph.dist J.root y) ∧
      (u ∈ J.ordVerts → ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root)
        (r : (subA J).Walk u y₀), p = r.append h₀.toWalk ∧ y₀ ∈ J.ordVerts ∧
        isBlueLabel J y₀ ∧ ¬ isSecArmLabel J y₀) := by
  classical
  obtain ⟨e, x, y, hx, hrb, hux⟩ :=
    exists_redBlue_of_mem_subA_red_not_armTarget J hu hne hr hntar
  obtain ⟨p, hp_p, hp_fo, hdu, hlen, hzero⟩ := redBlue_crossing_return_walk J hrb hux hne
  refine ⟨p, hp_p, hp_fo, ⟨e, x, y, hrb, hdu, hlen⟩, fun hu_ord ↦ ?_⟩
  obtain ⟨e₀, y₀, h₀, r, hpr, -, hy₀_ord, hby₀, hns₀, -⟩ :=
    hzero (not_isSecArmLabel_of_redBlue_ord J hrb hux hu_ord hntar)
  exact ⟨e₀, y₀, h₀, r, hpr, hy₀_ord, hby₀, hns₀⟩

/-- Canonical fixed return path `u →* J.root` in `subA J` for `u ∈ V(subA J)` (`new.tex`
lines 219–224). -/
noncomputable def subAFixedReturn (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J)) :
    (subA J).Walk u J.root := by
  classical
  exact if h0 : u = J.root then h0 ▸ .nil
    else if htar : u ∈ J.armTargets then
      ((J.secArm u htar).reverse).transfer (subA_le J) fun _ he ↦
        subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨u, htar, Or.inr
          (List.mem_reverse.mp (Graph.Walk.edges_reverse (J.secArm u htar) ▸ he))⟩)
    else if hb : isBlueLabel J (branchRoot J u) then
      ((rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hu)).reverse
    else
      have hr : isRedLabel J (branchRoot J u) :=
        (isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
          (branchRoot_mem_rootNeighbors J ((subA_le J).vertexSet_mono hu) h0)).resolve_right hb
      Classical.choose (exists_crossingRedReturn J hu h0 hr htar)

lemma subAFixedReturn_armTarget (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) :
    subAFixedReturn J (armTargets_subset_subA J hs) =
      ((J.secArm s hs).reverse).transfer (subA_le J) fun _ he ↦
        subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hs, Or.inr
          (List.mem_reverse.mp (Graph.Walk.edges_reverse (J.secArm s hs) ▸ he))⟩) := by
  classical
  rw [subAFixedReturn]; split_ifs with h0
  · exact ((J.armTargets_subset hs).2 h0).elim
  · rfl

lemma subAFixedReturn_isPath (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J)) :
    (subAFixedReturn J hu).IsPath := by
  classical
  simp only [subAFixedReturn]; split_ifs with h0 htar hb
  · subst h0; simp
  · exact (Graph.Walk.isPath_transfer ..).mpr
      ((Graph.Walk.isPath_reverse _).mpr (J.secArm_isPath u htar))
  · exact (Graph.Walk.isPath_reverse _).mpr ((Graph.Walk.isPath_transfer ..).mpr
      (rootedTreeWalk_isPath J ((subA_le J).vertexSet_mono hu)))
  · have hr := (isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
      (branchRoot_mem_rootNeighbors J ((subA_le J).vertexSet_mono hu) h0)).resolve_right hb
    exact (Classical.choose_spec (exists_crossingRedReturn J hu h0 hr htar)).1

lemma subAFixedReturn_followsOrientation (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) : (subAFixedReturn J hu).FollowsOrientation (subA_orient J) := by
  classical
  simp only [subAFixedReturn]; split_ifs with h0 htar hb
  · subst h0; exact Graph.Walk.followsOrientation_nil _
  · convert (subA_orient_arms J htar).2
  · exact subA_orient_tree_blue J hu h0 hb
  · have hr := (isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
      (branchRoot_mem_rootNeighbors J ((subA_le J).vertexSet_mono hu) h0)).resolve_right hb
    exact (Classical.choose_spec (exists_crossingRedReturn J hu h0 hr htar)).2.1

theorem subAFixedReturn_length_le (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J))
    {R : ℕ} (hR : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R) :
    (u = J.root → (subAFixedReturn J hu).length = 0) ∧
    ((isBlueLabel J (branchRoot J u) ∨ u ∈ J.armTargets) →
      (subAFixedReturn J hu).length = J.graph.dist J.root u) ∧
    (u ≠ J.root → (subAFixedReturn J hu).length ≤ 2 * R + 1 - J.graph.dist J.root u) ∧
    (subAFixedReturn J hu).length ≤ boundC R (J.graph.dist J.root u) ∧
    ((isBlueLabel J (branchRoot J u) ∨ u ∈ J.armTargets ∨ 2 ≤ J.graph.dist J.root u) →
      (subAFixedReturn J hu).length ≤ boundI R (J.graph.dist J.root u)) ∧
    (u ∈ J.armTargets → (subAFixedReturn J hu).length ≤ boundW R (J.graph.dist J.root u)) := by
  classical
  have huJ := (subA_le J).vertexSet_mono hu
  have huR := hR u huJ
  by_cases h0 : u = J.root
  · have hlen0 : (subAFixedReturn J hu).length = 0 := by subst h0; simp [subAFixedReturn]
    have hnb : ¬ isBlueLabel J (branchRoot J u) := fun hb ↦ by
      rw [h0, branchRoot_root] at hb
      exact root_notMem_rootNeighbors J (isBlueLabel_subset J hb)
    have hnt : u ∉ J.armTargets := fun ht ↦ (J.armTargets_subset ht).2 h0
    exact ⟨fun _ ↦ hlen0, fun h ↦ (h.elim hnb hnt).elim, fun h ↦ (h h0).elim,
      by simp [hlen0, h0], fun _ ↦ by rw [hlen0]; exact Nat.zero_le _,
      fun h ↦ (hnt h).elim⟩
  · have hz_pos : 1 ≤ J.graph.dist J.root u :=
      (J.connected.reachable J.root_mem huJ).pos_dist_of_ne (Ne.symm h0)
    by_cases htar : u ∈ J.armTargets
    · have hlen : (subAFixedReturn J hu).length = J.graph.dist J.root u := by
        simp [subAFixedReturn, h0, htar, Graph.Walk.length_transfer, Graph.Walk.length_reverse,
          J.secArm_length u htar]
      have hI : (subAFixedReturn J hu).length ≤ boundI R (J.graph.dist J.root u) :=
        hlen.le.trans (le_boundI hz_pos huR)
      exact ⟨fun h ↦ (h0 h).elim, fun _ ↦ hlen, fun _ ↦ by omega,
        hI.trans (boundI_le_boundC hz_pos huR), fun _ ↦ hI,
        fun _ ↦ hlen.le.trans (le_boundW huR)⟩
    · by_cases hb : isBlueLabel J (branchRoot J u)
      · have hlen : (subAFixedReturn J hu).length = J.graph.dist J.root u := by
          simp [subAFixedReturn, h0, htar, hb, Graph.Walk.length_reverse,
            Graph.Walk.length_transfer,
            rootedTreeWalk_length]
        have hI : (subAFixedReturn J hu).length ≤ boundI R (J.graph.dist J.root u) :=
          hlen.le.trans (le_boundI hz_pos huR)
        exact ⟨fun h ↦ (h0 h).elim, fun _ ↦ hlen, fun _ ↦ by omega,
          hI.trans (boundI_le_boundC hz_pos huR), fun _ ↦ hI, fun h ↦ (htar h).elim⟩
      · have hr := (isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
          (branchRoot_mem_rootNeighbors J huJ h0)).resolve_right hb
        have hspec := Classical.choose_spec (exists_crossingRedReturn J hu h0 hr htar)
        obtain ⟨e, x, y, hrb, -, hlen_eq⟩ := hspec.2.2.1
        have hlen_def : (subAFixedReturn J hu).length =
            (Classical.choose (exists_crossingRedReturn J hu h0 hr htar)).length := by
          simp [subAFixedReturn, h0, htar, hb]
        have hbd : (subAFixedReturn J hu).length ≤ 2 * R + 1 - J.graph.dist J.root u := by
          have hxR := hR x hrb.left_mem; have hyR := hR y hrb.right_mem; omega
        exact ⟨fun h ↦ (h0 h).elim, fun h ↦ (h.elim hb htar).elim, fun _ ↦ hbd,
          hbd.trans (two_mul_add_one_sub_le_boundC hz_pos),
          fun hc ↦ hbd.trans (two_mul_add_one_sub_le_boundI
            ((hc.resolve_left hb).resolve_left htar) huR),
          fun h ↦ (htar h).elim⟩

lemma subAFixedReturn_isMainArm_not_armTarget_ge_two (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu_ord : u ∈ J.ordVerts) (hntar : u ∉ J.armTargets)
    (hm : isMainArmLabel J (branchRoot J u)) : 2 ≤ J.graph.dist J.root u := by
  have hpos := (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu_ord).mp hm
  obtain ⟨s, hs, r, hr, -⟩ := rootedTreeWalk_of_hasPosGeodesic J (J.ordVerts_subset hu_ord) hpos
  have hr_pos : 1 ≤ r.length := Nat.pos_of_ne_zero fun h0 ↦
    hntar ((Graph.Walk.eq_of_length_eq_zero h0).symm ▸ hs)
  have hlen := rootedTreeWalk_length J (J.ordVerts_subset hu_ord)
  rw [hr, Graph.Walk.length_append, J.mainArm_length s hs] at hlen
  have := J.pos_dist_of_mem_armTargets hs; omega

theorem subAFixedReturn_ordRootEdge (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J))
    (hu_ord : u ∈ J.ordVerts) (hntar : u ∉ J.armTargets) :
    ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root)
      (r : (subA J).Walk u y₀),
      subAFixedReturn J hu = r.append h₀.toWalk ∧ y₀ ∈ J.ordVerts ∧
      isBlueLabel J y₀ ∧ ¬ isSecArmLabel J y₀ := by
  classical
  have huJ := (subA_le J).vertexSet_mono hu
  have h0 : u ≠ J.root := ((mem_ordVerts_iff J).mp hu_ord).2.1
  by_cases hb : isBlueLabel J (branchRoot J u)
  · have hns : ¬ isSecArmLabel J (branchRoot J u) := fun hsec ↦ by
      obtain ⟨s, hs, h2, hbr⟩ := (isSecArmLabel_def J _).mp hsec
      have hsec := (isSecArmLabel_branch_props J hs h2).1 u ⟨huJ, h0⟩ hbr.symm
      exact ((mem_ordVerts_iff J).mp hu_ord).2.2
        ((mem_armInteriors_iff J).mpr ⟨s, hs, Or.inr hsec.1, hsec.2.1, hsec.2.2⟩)
    obtain ⟨e₀, h₀, dy, hpy_eq, -, hy₀_ord⟩ :=
      blueTreeWalk_reverse_ordRootEdge J hu huJ h0 hb hns
    refine ⟨e₀, branchRoot J u, h₀, dy, ?_, hy₀_ord, hb, hns⟩
    simpa [subAFixedReturn, h0, hntar, hb] using hpy_eq
  · have hr := (isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
      (branchRoot_mem_rootNeighbors J huJ h0)).resolve_right hb
    have hspec := Classical.choose_spec (exists_crossingRedReturn J hu h0 hr hntar)
    simpa [subAFixedReturn, h0, hntar, hb] using hspec.2.2.2 hu_ord

theorem subA_return_via_crossing (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {c b : α ⊕ ℕ}
    (hl : J.graph.IsLink e c b) (hc : isOtherRedLabel J (branchRoot J c))
    (hb : isBlueLabel J (branchRoot J b)) :
    branchRoot J c ∈ V(subA J) ∧
    ∃ p : (subA J).Walk (branchRoot J c) J.root,
      p.IsPath ∧ p.FollowsOrientation (subA_orient J) ∧
      p.length = J.graph.dist J.root c + J.graph.dist J.root b ∧
      ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root)
        (r : (subA J).Walk (branchRoot J c) y₀),
        p = r.append h₀.toWalk ∧ y₀ ∈ J.ordVerts ∧ isBlueLabel J y₀ ∧
        ¬ isSecArmLabel J y₀ ∧ ∀ w ∈ r.support, w ∈ J.ordVerts := by
  have hcr : c ≠ J.root := fun h0 ↦ by
    rw [h0, branchRoot_root] at hc
    exact root_notMem_rootNeighbors J (isOtherRedLabel_subset J hc)
  have hbr : b ≠ J.root := fun h0 ↦ by
    rw [h0, branchRoot_root] at hb
    exact root_notMem_rootNeighbors J (isBlueLabel_subset J hb)
  have hrb : IsRedBlueEdge J e c b := (isRedBlueEdge_def J e c b).mpr
    ⟨hl, ⟨hl.left_mem, hcr⟩, ⟨hl.right_mem, hbr⟩, (isRedLabel_def J _).mpr (Or.inr hc), hb⟩
  have hv_mem := branchRoot_mem_rootedTreeWalk J hl.left_mem hcr
  have hv_rn := branchRoot_mem_rootNeighbors J hl.left_mem hcr
  have hv_nr : branchRoot J c ≠ J.root := (rootNeighbors_subset J hv_rn).2
  have hvA : branchRoot J c ∈ V(subA J) := (mem_subA_iff J).mpr
    (Or.inr (Or.inl ⟨e, c, b, hl.left_mem, hl.right_mem, hrb, Or.inl hv_mem⟩))
  have hne_cb : branchRoot J c ≠ branchRoot J b := fun h ↦
    isRedLabel_disjoint_isBlueLabel J ⟨(isRedLabel_def J _).mpr (Or.inr hc), h ▸ hb⟩
  have hadj : labelAdj J (branchRoot J c) (branchRoot J b) := (labelAdj_def J _ _).mpr
    ⟨hv_rn, branchRoot_mem_rootNeighbors J hl.right_mem hbr, hne_cb,
      c, ⟨hl.left_mem, hcr⟩, b, ⟨hl.right_mem, hbr⟩, rfl, rfl, hl.adj⟩
  have hns : ¬ isSecArmLabel J (branchRoot J b) := fun hs ↦
    isOtherRedLabel_not_adj_secArm J hc hs hadj
  obtain ⟨p, hp_p, hp_fo, -, hlen, hzero⟩ := redBlue_crossing_return_walk J hrb hv_mem hv_nr
  obtain ⟨e₀, y₀, h₀, r, hpr, -, hy₀_ord, hby₀, hns₀, hr_sup, hr_nr⟩ := hzero hns
  have hc_ord := isOtherRedLabel_ordVerts J hl.left_mem hcr hc
  have hb_ord := isBlueLabel_not_secArm_ord J hl.right_mem hbr hb hns
  have hc_tw := (rootedTreeWalk_of_not_hasPosGeodesic J hc_ord.1.1 hc_ord.2).1
  have hb_tw := (rootedTreeWalk_of_not_hasPosGeodesic J hb_ord.1.1 hb_ord.2).1
  have hcd_pos : 1 ≤ J.graph.dist J.root c :=
    (J.connected.reachable J.root_mem hl.left_mem).pos_dist_of_ne hcr.symm
  refine ⟨hvA, p, hp_p, hp_fo, ?_, e₀, y₀, h₀, r, hpr, hy₀_ord, hby₀, hns₀, fun w hw ↦ ?_⟩
  · rw [hlen, dist_eq_one_of_mem_rootNeighbors J hv_rn]; omega
  · rcases hr_sup w hw with hwc | hwb
    · exact ((hc_tw w hwc).resolve_left (hr_nr w hw)).1.1
    · exact ((hb_tw w hwb).resolve_left (hr_nr w hw)).1.1

end FixedPathsAndCrossingReturn


end Papers.arxiv_2610_09648
