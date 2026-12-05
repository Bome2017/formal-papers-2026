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

public import Papers.arxiv_2610_09648.ComponentAux

/-!
# Attachment Restoration and Global Orientation Gluing (`arXiv:2610.09648`)

Restoring directed return and input walks from outside-component auxiliary graphs `compAuxGraph`
to real paths in `Graph.ofSimpleGraph G` with exact length decrement `attWeight G p q s`, and
gluing strongly connected orientations of `H` and all auxiliary component graphs into a strong
orientation of `G` from Section 3 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_09648.restoreReturnPath`: restore simple directed return paths to real paths
  ending at recorded attachments in `H`.
* `Papers.arxiv_2610_09648.restoreInputPath`: restore simple directed input paths from recorded
  attachments in `H`.
* `Papers.arxiv_2610_09648.restoreGlobalOrientation`, `restoreGlobalOrientation_restrict`,
  `restoreGlobalOrientation_agrees_comp`, `restoreGlobalOrientation_isStronglyConnected`: global
  orientation gluing and strong connectivity.

## Source correspondence

* `new.tex`, Section 3, Lemma 3.1
  (`\label{lem:auxiliary-attachments}`, lines 159–172).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2

section AmbientRestore
variable {V : Type*} {G : SimpleGraph V} {p q : V} {H K : Graph V (Sym2 V)}

/-- Restoring a simple directed return path `Sum.inl x →* root` in `compAuxGraph` to a real
path `x →* s` (`s ∈ compAttachments G H K`) in `Graph.ofSimpleGraph G` of length
`P.length - attWeight G p q s`. -/
theorem restoreReturnPath [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {oJ : (compAuxGraph hG hbridge hpq heven hcross hK).graph.Orientation}
    {oG : (Graph.ofSimpleGraph G).Orientation}
    (hagree : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈
        E((compAuxGraph hG hbridge hpq heven hcross hK).graph))
      (heG : e ∈ E(Graph.ofSimpleGraph G)) (x y : V),
      (oJ.tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H x →
      (oJ.head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H y →
      e = s(x, y) → (oG.tail ⟨e, heG⟩ : V) = x ∧ (oG.head ⟨e, heG⟩ : V) = y)
    {x : V} (hxK : x ∈ V(K))
    {P : (compAuxGraph hG hbridge hpq heven hcross hK).graph.Walk (Sum.inl x)
      (compAuxGraph hG hbridge hpq heven hcross hK).root}
    (hP_path : P.IsPath) (hP_fo : P.FollowsOrientation oJ) :
    ∃ s ∈ compAttachments G H K, ∃ Q : (Graph.ofSimpleGraph G).Walk x s,
      Q.IsPath ∧ Q.FollowsOrientation oG ∧ Q.length + attWeight G p q s = P.length ∧
      (∀ e ∈ Q.edges, e ∈ compRealEdges G K) := by
  let J := compAuxGraph hG hbridge hpq heven hcross hK
  have hA : IsAmbientAux G J V(K) := compAuxGraph_isAmbientAux hG hbridge hpq heven hcross hK
  have hx_ord : Sum.inl x ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨x, hxK, rfl⟩
  have hagree_inl : ∀ (e : Sym2 V) (he : Sum.inl e ∈ E(J.graph)) (a b : V),
      J.graph.IsLink (Sum.inl e) (Sum.inl a) (Sum.inl b) →
      (oJ.tail ⟨Sum.inl e, he⟩ : V ⊕ ℕ) = Sum.inl a →
      (oJ.head ⟨Sum.inl e, he⟩ : V ⊕ ℕ) = Sum.inl b → ∃ heG : e ∈ E(Graph.ofSimpleGraph G),
        (oG.tail ⟨e, heG⟩ : V) = a ∧ (oG.head ⟨e, heG⟩ : V) = b := fun e he a b hl ht hh ↦ by
    have hord : Sum.inl a ∈ J.ordVerts ∧ Sum.inl b ∈ J.ordVerts :=
      ⟨(J.mem_ordVerts_inl_iff a).mpr ⟨hl.left_mem, by simp [J]⟩,
       (J.mem_ordVerts_inl_iff b).mpr ⟨hl.right_mem, by simp [J]⟩⟩
    obtain ⟨hadj, rfl⟩ := hA.link_inl_adj hl hord.1 hord.2
    have hmap : ∀ z, Sum.inl z ∈ J.ordVerts → mapRealVert G p q H z = Sum.inl z := fun z hz ↦ by
      rw [hA.ordVerts_eq, compAuxGraph_armTargets] at hz
      rcases hz with ⟨_, hzK, hq⟩ | ⟨_, hz', hq⟩
      · cases Sum.inl.inj hq; exact mapRealVert_of_notMem (notMem_core_of_mem_comp hK hzK)
      · cases Sum.inl.inj hq
        exact mapRealVert_of_pos (by have := (mem_compPosAttachments_iff.mp hz').2; omega)
    have heG : s(a, b) ∈ E(Graph.ofSimpleGraph G) := G.mem_edgeSet.mpr hadj
    have heK : s(a, b) ∈ compRealEdges G K :=
      (inl_mem_edgeSet_compAuxGraph_iff hG hbridge hpq heven hcross hK s(a, b)).mp he
    exact ⟨heG, hagree s(a, b) heK he heG a b
      (ht.trans (hmap a hord.1).symm) (hh.trans (hmap b hord.2).symm) rfl⟩
  rcases J.isPath_to_root_cases hx_ord hP_path with
    ⟨_, _, h₀, r, hP_eq, -, hr_path, hr_verts, hr_edges⟩ |
    ⟨u, hu_arm, r, hP_eq, hr_path, hr_verts, hr_edges⟩
  · obtain ⟨y, hyK, rfl, s, hsK, hadj, rfl, -⟩ := hA.root_link_attachment h₀
    have hsS : s ∈ compAttachments G H K :=
      (mem_comp_or_attachments_of_adj hK hyK hadj).resolve_left hsK
    have hw0 : attWeight G p q s = 0 := by_contra fun hw ↦ by
      have hlink := (hA.exit_complete y hyK s hadj).1
        (Or.inr (compAuxGraph_armTargets hG hbridge hpq heven hcross hK ▸
          ⟨s, mem_compPosAttachments_iff.mpr ⟨hsS, Nat.one_le_iff_ne_zero.mpr hw⟩, rfl⟩))
      have := h₀.right_unique hlink; simp [J] at this
    have hP_fo' := (Graph.Walk.followsOrientation_append r h₀.toWalk).mp (hP_eq ▸ hP_fo)
    let Q₀ := hA.toRealWalk r hr_verts
    have hlG : (Graph.ofSimpleGraph G).IsLink s(y, s) y s := by
      simp [Graph.ofSimpleGraph_isLink, hadj]
    have hs_not : s ∉ Q₀.support := fun hm ↦ by
      have hso := hr_verts _ (hA.toRealWalk_support r hr_verts ▸ List.mem_map_of_mem hm)
      rw [hA.ordVerts_eq, compAuxGraph_armTargets] at hso
      rcases hso with ⟨_, hzK, hq⟩ | ⟨_, hz, hq⟩ <;> [cases Sum.inl.inj hq; cases Sum.inl.inj hq]
      · exact hsK hzK
      · have := (mem_compPosAttachments_iff.mp hz).2; omega
    have hQp : (Q₀.append hlG.toWalk).IsPath := by
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append, Graph.IsLink.support_toWalk,
        List.tail_cons, List.nodup_append]
      exact ⟨(hA.toRealWalk_isPath r hr_verts hr_path).support_nodup, List.nodup_singleton s,
        fun _ ha _ hb hab ↦ by
          simp only [List.mem_singleton] at hb; subst hb hab; exact hs_not ha⟩
    have hfo_last : hlG.toWalk.FollowsOrientation oG := by
      rw [Graph.IsLink.followsOrientation_toWalk_iff]
      have h0fo := (Graph.IsLink.followsOrientation_toWalk_iff h₀).mp hP_fo'.2
      exact hagree s(y, s) (mem_compRealEdges_iff.mpr ⟨G.mem_edgeSet.mpr hadj, y, hyK, by simp⟩)
        h₀.edge_mem hlG.edge_mem y s
        (h0fo.1.trans (mapRealVert_of_notMem (notMem_core_of_mem_comp hK hyK)).symm)
        ((h0fo.2.trans (compAuxGraph_root hG hbridge hpq heven hcross hK)).trans
          (mapRealVert_of_zero (mem_compAttachments_iff.mp hsS).1 hw0).symm) rfl
    refine ⟨s, hsS, Q₀.append hlG.toWalk, hQp, (Graph.Walk.followsOrientation_append _ _).mpr
      ⟨hA.toRealWalk_followsOrientation_of_agree hagree_inl r hr_verts hP_fo'.1, hfo_last⟩,
      ?_, ?_⟩
    · rw [hP_eq, Graph.Walk.length_append, Graph.Walk.length_append, Graph.IsLink.length_toWalk,
        Graph.IsLink.length_toWalk, hA.toRealWalk_length, hw0, add_zero]
    · intro e he; rw [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | rfl
      · exact (inl_mem_edgeSet_compAuxGraph_iff hG hbridge hpq heven hcross hK e).mp
          (J.ordEdges_subset
            (hr_edges _ (hA.toRealWalk_edges r hr_verts ▸ List.mem_map_of_mem he)))
      · exact mem_compRealEdges_iff.mpr ⟨G.mem_edgeSet.mpr hadj, y, hyK, by simp⟩
  · have hu_c : u ∈ J.armTargets := hu_arm
    rw [compAuxGraph_armTargets] at hu_c
    rcases hu_c with ⟨s, hspos, rfl⟩
    have hP_fo_r : r.FollowsOrientation oJ := hP_eq.elim
      (fun h ↦ ((Graph.Walk.followsOrientation_append r _).mp (h ▸ hP_fo)).1)
      (fun h ↦ ((Graph.Walk.followsOrientation_append r _).mp (h ▸ hP_fo)).1)
    have hP_len : P.length = r.length + attWeight G p q s := by
      have hd := compAuxGraph_dist_ordVert hG hbridge hpq heven hcross hK
        (J.armTargets_subset_ordVerts hu_arm)
      rcases hP_eq with h1 | h2
      · rw [h1, Graph.Walk.length_append, Graph.Walk.length_reverse,
          J.mainArm_length _ hu_arm, hd]
      · rw [h2, Graph.Walk.length_append, Graph.Walk.length_reverse,
          J.secArm_length _ hu_arm, hd]
    exact ⟨s, (mem_compPosAttachments_iff.mp hspos).1, hA.toRealWalk r hr_verts,
      hA.toRealWalk_isPath r hr_verts hr_path,
      hA.toRealWalk_followsOrientation_of_agree hagree_inl r hr_verts hP_fo_r,
      by rw [hA.toRealWalk_length, hP_len], fun e he ↦
        (inl_mem_edgeSet_compAuxGraph_iff hG hbridge hpq heven hcross hK e).mp
          (J.ordEdges_subset
            (hr_edges _ (hA.toRealWalk_edges r hr_verts ▸ List.mem_map_of_mem he)))⟩

/-- Restoring a simple directed input path `root →* Sum.inl x` in `compAuxGraph` to a real
path `s →* x` (`s ∈ compAttachments G H K`) in `Graph.ofSimpleGraph G` of length
`P.length - attWeight G p q s`. -/
theorem restoreInputPath [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {oJ : (compAuxGraph hG hbridge hpq heven hcross hK).graph.Orientation}
    {oG : (Graph.ofSimpleGraph G).Orientation}
    (hagree : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈
        E((compAuxGraph hG hbridge hpq heven hcross hK).graph))
      (heG : e ∈ E(Graph.ofSimpleGraph G)) (x y : V),
      (oJ.tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H x →
      (oJ.head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H y →
      e = s(x, y) → (oG.tail ⟨e, heG⟩ : V) = x ∧ (oG.head ⟨e, heG⟩ : V) = y)
    {x : V} (hxK : x ∈ V(K))
    {P : (compAuxGraph hG hbridge hpq heven hcross hK).graph.Walk
      (compAuxGraph hG hbridge hpq heven hcross hK).root (Sum.inl x)}
    (hP_path : P.IsPath) (hP_fo : P.FollowsOrientation oJ) :
    ∃ s ∈ compAttachments G H K, ∃ Q : (Graph.ofSimpleGraph G).Walk s x,
      Q.IsPath ∧ Q.FollowsOrientation oG ∧ Q.length + attWeight G p q s = P.length ∧
      (∀ e ∈ Q.edges, e ∈ compRealEdges G K) := by
  have hagree_rev : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈
      E((compAuxGraph hG hbridge hpq heven hcross hK).graph))
      (heG : e ∈ E(Graph.ofSimpleGraph G)) (a b : V),
      (oJ.reverse.tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H a →
      (oJ.reverse.head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H b →
      e = s(a, b) → (oG.reverse.tail ⟨e, heG⟩ : V) = a ∧ (oG.reverse.head ⟨e, heG⟩ : V) = b := by
    intro e heK heJ heG a b ht hh hab
    rw [Graph.Orientation.reverse_tail] at ht ⊢; rw [Graph.Orientation.reverse_head] at hh ⊢
    exact (hagree e heK heJ heG b a hh ht (hab.trans Sym2.eq_swap)).symm
  obtain ⟨s, hsS, Q, hQp, hQfo, hQlen, hQed⟩ := restoreReturnPath hG hbridge hpq heven hcross hK
    hagree_rev hxK ((Graph.Walk.isPath_reverse P).mpr hP_path)
    ((Graph.Walk.followsOrientation_reverse P).mpr hP_fo)
  refine ⟨s, hsS, Q.reverse, (Graph.Walk.isPath_reverse Q).mpr hQp, by
    simpa [Graph.Orientation.reverse_reverse] using
      (Graph.Walk.followsOrientation_reverse (o := oG.reverse) Q).mpr hQfo,
    by simpa using hQlen, fun e he ↦ hQed e (by
      rwa [Graph.Walk.edges_reverse, List.mem_reverse] at he)⟩

private lemma comp_disjoint_of_ne {K₁ K₂ : Graph V (Sym2 V)}
    (hK₁ : K₁.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    (hK₂ : K₂.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    (hne : K₁ ≠ K₂) : Disjoint (compRealEdges G K₁) (compRealEdges G K₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  obtain ⟨heG, x₁, hx₁, hx₁e⟩ := mem_compRealEdges_iff.mp he₁
  obtain ⟨_, x₂, hx₂, hx₂e⟩ := mem_compRealEdges_iff.mp he₂
  by_cases heq : x₁ = x₂
  · exact hne (hK₁.eq_of_mem_of_mem hK₂ hx₁ (heq ▸ hx₂))
  · have hpair : s(x₁, x₂) = e := by
      have h1 := Sym2.other_spec hx₁e
      have hx₂' : x₂ ∈ s(x₁, Sym2.Mem.other hx₁e) := by rwa [h1]
      rcases Sym2.mem_iff.mp hx₂' with rfl | rfl <;> [exact (heq rfl).elim; exact h1]
    have hx₂K₁ := (mem_comp_or_attachments_of_adj hK₁ hx₁
      (G.mem_edgeSet.mp (hpair ▸ heG))).resolve_right
        fun hS ↦ notMem_core_of_mem_comp hK₂ hx₂ (mem_compAttachments_iff.mp hS).1
    exact hne (hK₁.eq_of_mem_of_mem hK₂ hx₂K₁ hx₂)

private noncomputable def auxEdgeRealHead {J : ArmedRootedGraph V (Sym2 V)}
    (oJ : J.graph.Orientation) (e : Sym2 V) (heJ : Sum.inl e ∈ E(J.graph)) (dflt : V) : V := by
  classical exact match (oJ.head ⟨Sum.inl e, heJ⟩).1 with
  | Sum.inl y => y
  | Sum.inr _ => match (oJ.tail ⟨Sum.inl e, heJ⟩).1 with
    | Sum.inl x => if hx : x ∈ e then Sym2.Mem.other hx else dflt
    | Sum.inr _ => dflt

private lemma auxEdgeRealHead_inc {J : ArmedRootedGraph V (Sym2 V)} {C : Set V}
    (hA : IsAmbientAux G J C) (hroot : J.root = Sum.inr 0) (oJ : J.graph.Orientation)
    (e : Sym2 V) (heJ : Sum.inl e ∈ E(J.graph)) (dflt : V) :
    (Graph.ofSimpleGraph G).Inc e (auxEdgeRealHead oJ e heJ dflt) := by
  classical have hlink := oJ.isLink ⟨Sum.inl e, heJ⟩
  have hmk : ∀ {a b : V}, G.Adj a b → e = s(a, b) → (Graph.ofSimpleGraph G).Inc e b :=
    fun hadj heq ↦ ⟨_, by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨heq.trans Sym2.eq_swap, heq ▸ G.mem_edgeSet.mpr hadj⟩⟩
  rcases hA.inl_edge_spec e heJ with ⟨x, y, _, _, hl, hadj, heq⟩ | ⟨x, _, hl, y, _, hadj, heq⟩
  · rcases hlink.eq_and_eq_or_eq_and_eq hl with ⟨_, hh⟩ | ⟨_, hh⟩ <;>
      [rw [show auxEdgeRealHead oJ e heJ dflt = y by simp [auxEdgeRealHead, hh]];
       rw [show auxEdgeRealHead oJ e heJ dflt = x by simp [auxEdgeRealHead, hh]]] <;>
      first | exact hmk hadj heq | exact hmk hadj.symm (heq.trans Sym2.eq_swap)
  · rcases hlink.eq_and_eq_or_eq_and_eq hl with ⟨ht, hh⟩ | ⟨_, hh⟩
    · rw [hroot] at hh; have hx_mem : x ∈ e := heq ▸ Sym2.mem_mk_left x y
      have hval : auxEdgeRealHead oJ e heJ dflt = Sym2.Mem.other hx_mem := by
        unfold auxEdgeRealHead; rw [hh, ht]; exact dite_eq_left_of_eq_true (eq_true hx_mem)
      have hoth : Sym2.Mem.other hx_mem = y := by
        rcases Sym2.eq_iff.mp ((Sym2.other_spec hx_mem).trans heq) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          [exact h2; exact (hadj.ne h1).elim]
      rw [hval, hoth]; exact hmk hadj heq
    · rw [show auxEdgeRealHead oJ e heJ dflt = x by simp [auxEdgeRealHead, hh]]
      exact hmk hadj.symm (heq.trans Sym2.eq_swap)

private lemma auxEdgeRealHead_eq {J : ArmedRootedGraph V (Sym2 V)}
    (oJ : J.graph.Orientation) (e : Sym2 V) (heJ : Sum.inl e ∈ E(J.graph)) (dflt x y : V)
    (hxy : x ≠ y) (heq : e = s(x, y))
    (ht : (oJ.tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H x)
    (hh : (oJ.head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H y) :
    auxEdgeRealHead oJ e heJ dflt = y := by
  classical
  have : J.graph.Loopless := J.loopless
  cases hm_y : mapRealVert G p q H y with
  | inl y' =>
    obtain ⟨rfl, -⟩ := mapRealVert_eq_inl_iff.mp hm_y
    simp [auxEdgeRealHead, hh, hm_y]
  | inr k =>
    obtain ⟨rfl, hyH, hy0⟩ := mapRealVert_eq_inr_iff.mp hm_y
    have hne := (oJ.isLink ⟨Sum.inl e, heJ⟩).ne; rw [ht, hh, hm_y] at hne
    have hx_m : mapRealVert G p q H x = Sum.inl x := by
      refine mapRealVert_of_not_zero fun hx0 ↦ hne ?_
      rw [mapRealVert_of_zero hx0.1 hx0.2]
    have hxe : x ∈ e := heq ▸ Sym2.mem_mk_left x y
    have hval : auxEdgeRealHead oJ e heJ dflt = Sym2.Mem.other hxe := by
      unfold auxEdgeRealHead; rw [hh, hm_y, ht, hx_m]
      exact dite_eq_left_of_eq_true (eq_true hxe)
    have hoth : Sym2.Mem.other hxe = y := by
      rcases Sym2.eq_iff.mp ((Sym2.other_spec hxe).trans heq) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [exact h2; exact (hxy h1).elim]
    exact hval.trans hoth

/-- Glue a strong orientation `oH : H.Orientation` and strong orientations `oJ K hK` of every
outside component's auxiliary graph `compAuxGraph ... K hK` into a global orientation of
`Graph.ofSimpleGraph G`. -/
noncomputable def restoreGlobalOrientation [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hHG : H ≤ Graph.ofSimpleGraph G) (oH : H.Orientation)
    (oJ : ∀ (K : Graph V (Sym2 V))
      (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
      (compAuxGraph hG hbridge hpq heven hcross hK).graph.Orientation) :
    (Graph.ofSimpleGraph G).Orientation := by
  classical
  let dflt : (Graph.ofSimpleGraph G).edgeSet → V :=
    fun e ↦ ((Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)).head e).1
  refine Graph.Orientation.ofHead (fun e ↦
    if heH : e.1 ∈ E(H) then ⟨(oH.head ⟨e.1, heH⟩).1, by simp⟩
    else if hex : ∃ (K : Graph V (Sym2 V))
        (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
        e.1 ∈ compRealEdges G K then
      ⟨auxEdgeRealHead (oJ hex.choose hex.choose_spec.choose) e.1
        ((inl_mem_edgeSet_compAuxGraph_iff hG hbridge hpq heven hcross
          hex.choose_spec.choose e.1).mpr hex.choose_spec.choose_spec) (dflt e), by simp⟩
    else (Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)).head e) fun e ↦ ?_
  split_ifs with heH hex
  · exact (oH.head_inc ⟨e.1, heH⟩).mono hHG
  · exact auxEdgeRealHead_inc
      (compAuxGraph_isAmbientAux hG hbridge hpq heven hcross hex.choose_spec.choose)
      (compAuxGraph_root hG hbridge hpq heven hcross hex.choose_spec.choose)
      (oJ hex.choose hex.choose_spec.choose) e.1
      ((inl_mem_edgeSet_compAuxGraph_iff hG hbridge hpq heven hcross
        hex.choose_spec.choose e.1).mpr hex.choose_spec.choose_spec) (dflt e)
  · exact (Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)).head_inc e

/-- `restoreGlobalOrientation` restricts back to `oH` on `H`. -/
theorem restoreGlobalOrientation_restrict [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hHG : H ≤ Graph.ofSimpleGraph G) (oH : H.Orientation)
    (oJ : ∀ (K : Graph V (Sym2 V))
      (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
      (compAuxGraph hG hbridge hpq heven hcross hK).graph.Orientation) :
    (restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ).restrict hHG = oH := by
  classical apply Graph.Orientation.ext_of_head; intro e; apply Subtype.ext
  rw [Graph.Orientation.coe_restrict_head]; simp [restoreGlobalOrientation, e.2]

/-- `restoreGlobalOrientation` agrees with `oJ K hK` on every retained edge of component `K`. -/
theorem restoreGlobalOrientation_agrees_comp [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hHG : H ≤ Graph.ofSimpleGraph G) (oH : H.Orientation)
    (oJ : ∀ (K : Graph V (Sym2 V))
      (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
      (compAuxGraph hG hbridge hpq heven hcross hK).graph.Orientation)
    (K : Graph V (Sym2 V))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    (e : Sym2 V) (heK : e ∈ compRealEdges G K)
    (heJ : Sum.inl e ∈ E((compAuxGraph hG hbridge hpq heven hcross hK).graph))
    (heG : e ∈ E(Graph.ofSimpleGraph G)) (x y : V)
    (ht : ((oJ K hK).tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H x)
    (hh : ((oJ K hK).head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H y)
    (heq : e = s(x, y)) :
    ((restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ).tail ⟨e, heG⟩ : V) = x ∧
    ((restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ).head ⟨e, heG⟩ : V) = y := by
  classical
  have hnotH : e ∉ E(H) := fun heH ↦ by
    obtain ⟨_, z, hzK, hze⟩ := mem_compRealEdges_iff.mp heK
    obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet heH
    have huvG := huv.mono hHG; rw [Graph.ofSimpleGraph_isLink] at huvG
    rw [huvG.1, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl <;>
      [exact notMem_core_of_mem_comp hK hzK huv.left_mem;
       exact notMem_core_of_mem_comp hK hzK huv.right_mem]
  have hex : ∃ (K' : Graph V (Sym2 V))
      (hK' : K'.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
      e ∈ compRealEdges G K' := ⟨K, hK, heK⟩
  have hKeq : hex.choose = K := by_contra fun hne ↦ Set.disjoint_left.mp
    (comp_disjoint_of_ne hex.choose_spec.choose hK hne) hex.choose_spec.choose_spec heK
  have hhead : ((restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ).head
      ⟨e, heG⟩ : V) = y := by
    simp only [restoreGlobalOrientation, Graph.Orientation.ofHead_head]
    rw [dite_eq_right_of_eq_false (eq_false hnotH), dite_eq_left_of_eq_true (eq_true hex)]
    dsimp only; generalize_proofs hK' heJ'; have hKeq' : hex.choose = K := hKeq; subst hKeq'
    have hSub : hK' = hK := Subsingleton.elim _ _; subst hSub
    exact auxEdgeRealHead_eq (oJ hex.choose hK') e heJ' _ x y
      (G.mem_edgeSet.mp (heq ▸ heG)).ne heq ht hh
  refine ⟨?_, hhead⟩
  have hlG := (restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ).isLink ⟨e, heG⟩
  rw [hhead, Graph.ofSimpleGraph_isLink] at hlG
  rcases Sym2.eq_iff.mp (hlG.1.symm.trans heq) with ⟨h1, _⟩ | ⟨h1, h2⟩ <;>
    [exact h1; exact h2.symm ▸ h1]

/-- If `oH` and all component orientations `oJ K hK` are strongly connected, then
`restoreGlobalOrientation` is a strongly connected orientation of `Graph.ofSimpleGraph G`. -/
theorem restoreGlobalOrientation_isStronglyConnected [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hHG : H ≤ Graph.ofSimpleGraph G) (oH : H.Orientation)
    (hoH : @Quiver.IsStronglyConnected V(H) ⟨oH.Hom⟩)
    (oJ : ∀ (K : Graph V (Sym2 V))
      (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
      (compAuxGraph hG hbridge hpq heven hcross hK).graph.Orientation)
    (hoJ : ∀ (K : Graph V (Sym2 V))
      (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))),
      @Quiver.IsStronglyConnected V((compAuxGraph hG hbridge hpq heven hcross hK).graph)
        ⟨(oJ K hK).Hom⟩) :
    @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph G)
      ⟨(restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ).Hom⟩ := by
  let oG := restoreGlobalOrientation hG hbridge hpq heven hcross hHG oH oJ
  have hrest := restoreGlobalOrientation_restrict hG hbridge hpq heven hcross hHG oH oJ
  have hreachH : ∀ a b : V, a ∈ V(H) → b ∈ V(H) →
      Nonempty (TauCeti.ArrowWalk oG.Hom ⟨a, trivial⟩ ⟨b, trivial⟩) := fun a b ha hb ↦ by
    obtain ⟨pH : TauCeti.ArrowWalk oH.Hom ⟨a, ha⟩ ⟨b, hb⟩⟩ := hoH ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨pG, _⟩ := Graph.Orientation.edist_le_iff_exists_arrowWalk.mp
      ((hrest ▸ oG.edist_le_restrict hHG ⟨a, ha⟩ ⟨b, hb⟩).trans
        (Graph.Orientation.edist_le_length pH))
    exact ⟨pG⟩
  have htoH : ∀ x : V, ∃ s ∈ V(H),
      Nonempty (TauCeti.ArrowWalk oG.Hom ⟨x, trivial⟩ ⟨s, trivial⟩) := fun x ↦ by
    by_cases hxH : x ∈ V(H)
    · exact ⟨x, hxH, ⟨TauCeti.ArrowWalk.nil _⟩⟩
    · have hxD : x ∈ V((Graph.ofSimpleGraph G).deleteVerts V(H)) := by
        simp [Graph.vertexSet_deleteVerts, hxH]
      let C := ((Graph.ofSimpleGraph G).deleteVerts V(H)).connectedComponentOf x hxD
      have hxC : x ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hxD
      let J := compAuxGraph hG hbridge hpq heven hcross C.2
      have hxJ : Sum.inl x ∈ V(J.graph) := J.ordVerts_subset
        ((compAuxGraph_isAmbientAux hG hbridge hpq heven hcross C.2).ordVerts_eq ▸
          Or.inl ⟨x, hxC, rfl⟩)
      obtain ⟨pA : TauCeti.ArrowWalk (oJ C.1 C.2).Hom ⟨Sum.inl x, hxJ⟩ ⟨J.root, J.root_mem⟩⟩ :=
        hoJ C.1 C.2 ⟨Sum.inl x, hxJ⟩ ⟨J.root, J.root_mem⟩
      obtain ⟨p', hp', _⟩ :=
        Graph.Orientation.edist_le_iff_exists_isPath.mp (Graph.Orientation.edist_le_length pA)
      obtain ⟨s, hsS, Q, _, hQfo, _, _⟩ := restoreReturnPath hG hbridge hpq heven hcross C.2
        (restoreGlobalOrientation_agrees_comp hG hbridge hpq heven hcross hHG oH oJ C.1 C.2)
        hxC (((oJ C.1 C.2).isPath_forgetWalk_iff p').mpr hp')
        ((oJ C.1 C.2).followsOrientation_forgetWalk p')
      exact ⟨s, (mem_compAttachments_iff.mp hsS).1, ⟨Q.toOriented hQfo trivial⟩⟩
  have hfromH : ∀ y : V, ∃ t ∈ V(H),
      Nonempty (TauCeti.ArrowWalk oG.Hom ⟨t, trivial⟩ ⟨y, trivial⟩) := fun y ↦ by
    by_cases hyH : y ∈ V(H)
    · exact ⟨y, hyH, ⟨TauCeti.ArrowWalk.nil _⟩⟩
    · have hyD : y ∈ V((Graph.ofSimpleGraph G).deleteVerts V(H)) := by
        simp [Graph.vertexSet_deleteVerts, hyH]
      let C := ((Graph.ofSimpleGraph G).deleteVerts V(H)).connectedComponentOf y hyD
      have hyC : y ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hyD
      let J := compAuxGraph hG hbridge hpq heven hcross C.2
      have hyJ : Sum.inl y ∈ V(J.graph) := J.ordVerts_subset
        ((compAuxGraph_isAmbientAux hG hbridge hpq heven hcross C.2).ordVerts_eq ▸
          Or.inl ⟨y, hyC, rfl⟩)
      obtain ⟨pA : TauCeti.ArrowWalk (oJ C.1 C.2).Hom ⟨J.root, J.root_mem⟩ ⟨Sum.inl y, hyJ⟩⟩ :=
        hoJ C.1 C.2 ⟨J.root, J.root_mem⟩ ⟨Sum.inl y, hyJ⟩
      obtain ⟨p', hp', _⟩ :=
        Graph.Orientation.edist_le_iff_exists_isPath.mp (Graph.Orientation.edist_le_length pA)
      obtain ⟨t, htS, Q, _, hQfo, _, _⟩ := restoreInputPath hG hbridge hpq heven hcross C.2
        (restoreGlobalOrientation_agrees_comp hG hbridge hpq heven hcross hHG oH oJ C.1 C.2)
        hyC (((oJ C.1 C.2).isPath_forgetWalk_iff p').mpr hp')
        ((oJ C.1 C.2).followsOrientation_forgetWalk p')
      exact ⟨t, (mem_compAttachments_iff.mp htS).1, ⟨Q.toOriented hQfo trivial⟩⟩
  intro u v; obtain ⟨s, hsH, ⟨p₁⟩⟩ := htoH u.1; obtain ⟨t, htH, ⟨p₃⟩⟩ := hfromH v.1
  obtain ⟨p₂⟩ := hreachH s t hsH htH; exact ⟨(p₁.comp p₂).comp p₃⟩

end AmbientRestore
end Papers.arxiv_2610_09648
