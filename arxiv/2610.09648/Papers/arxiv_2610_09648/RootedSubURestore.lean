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

public import Papers.arxiv_2610_09648.RootedSubUGlue

/-!
# Case 3 Child Walk Restoration and Strong Connectivity (`arXiv:2610.09648`)

Transfers ordinary walks between `subUChild` and `J.graph`, restores simple child return and input
paths with exact arm-length/root-edge tracking, glues them with `subA` routes or parent arms,
lifts Rule-2 positive real walks into `subUChild`, and proves strong connectivity of
`subU_glueOrientation` for Section 3 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 238–246; `\label{lem:positive-root-path}`, line 261; `\label{lem:ambient-savings}`,
  line 270; `\label{lem:independent-root-step}`, lines 336–343).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section WalkRestoration

variable {α β : Type*}

lemma followsOrientation_mapLe_of_restrict {γ δ : Type*} {G H : Graph γ δ}
    (hle : H ≤ G) {oG : G.Orientation} {oH : H.Orientation} (hrest : oG.restrict hle = oH)
    {x y : γ} {w : H.Walk x y} (hw : w.FollowsOrientation oH) :
    (w.mapLe hle).FollowsOrientation oG := by
  induction w with
  | nil => rw [Graph.Walk.mapLe_nil]; exact Graph.Walk.followsOrientation_nil _
  | @cons u v z e hl q ih =>
    rw [Graph.Walk.followsOrientation_cons] at hw
    rw [Graph.Walk.mapLe_cons, Graph.Walk.followsOrientation_cons]
    have heG : e ∈ E(G) := hle.edgeSet_mono hl.edge_mem
    have hhead : (oG.head ⟨e, heG⟩ : γ) = v := by
      have h1 : ((oG.restrict hle).head ⟨e, hl.edge_mem⟩ : γ) = (oG.head ⟨e, heG⟩ : γ) :=
        Graph.Orientation.coe_restrict_head ..
      rw [hrest] at h1; exact h1.symm.trans hw.2.1
    have htail : (oG.tail ⟨e, heG⟩ : γ) = u := by
      have hlk := oG.isLink ⟨e, heG⟩; rw [hhead] at hlk; exact hlk.left_unique (hl.mono hle)
    exact ⟨htail, hhead, ih hw.2.2⟩

private lemma ordWalk_mem_ordVerts_of_support_subA (J : ArmedRootedGraph α β)
    {u y₀ : α ⊕ ℕ} (hu : u ∈ J.ordVerts)
    (hy₀ : y₀ ∈ J.ordVerts) {p : (subA J).Walk u J.root} (hp : p.IsPath)
    {e₀ : β} (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root) (r : (subA J).Walk u y₀)
    (hpr : p = r.append h₀.toWalk) : ∀ w ∈ r.support, w ∈ J.ordVerts := by
  have hroot_r : J.root ∉ r.support := fun hr ↦ by
    subst hpr; have hnd := hp.support_nodup
    rw [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
      List.nodup_append] at hnd
    exact hnd.2.2 J.root hr J.root (by simp) rfl
  have hrp : (r.mapLe (subA_le J)).IsPath := by
    rw [Graph.Walk.isPath_mapLe, Graph.Walk.isPath_def]
    have hnd := (hpr ▸ hp).support_nodup
    rw [Graph.Walk.support_append, List.nodup_append] at hnd
    exact hnd.1
  simpa [Graph.Walk.support_mapLe_eq_support] using
    (J.ordPath_of_root_notMem hu hy₀ hrp
      (by simpa [Graph.Walk.support_mapLe_eq_support] using hroot_r)).1

theorem subAFixedReturn_ordRootEdge_ordVerts (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) (hu_ord : u ∈ J.ordVerts) (hntar : u ∉ J.armTargets) :
    ∃ (e₀ : β) (y₀ : α ⊕ ℕ) (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root)
      (r : (subA J).Walk u y₀),
      subAFixedReturn J hu = r.append h₀.toWalk ∧ y₀ ∈ J.ordVerts ∧
      isBlueLabel J y₀ ∧ ¬ isSecArmLabel J y₀ ∧ ∀ w ∈ r.support, w ∈ J.ordVerts := by
  obtain ⟨e₀, y₀, h₀, r, hpr, hy₀, hby₀, hns₀⟩ :=
    subAFixedReturn_ordRootEdge J hu hu_ord hntar
  exact ⟨e₀, y₀, h₀, r, hpr, hy₀, hby₀, hns₀,
    ordWalk_mem_ordVerts_of_support_subA J hu_ord hy₀ (subAFixedReturn_isPath J hu) h₀ r hpr⟩

theorem subAFixedInput_cases (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J))
    (hu_ord : u ∈ J.ordVerts) :
    (∃ (e₀ : β) (y : α ⊕ ℕ) (h₀ : J.graph.IsLink (Sum.inl e₀) J.root y) (r : J.graph.Walk y u),
        (subAFixedInput J hu).mapLe (subA_le J) = .cons (Sum.inl e₀) h₀ r ∧
        y ∈ J.ordVerts ∧ r.IsPath ∧
        (∀ w ∈ r.support, w ∈ J.ordVerts) ∧ (∀ e ∈ r.edges, e ∈ J.ordEdges)) ∨
      (∃ s, ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk s u,
        ((subAFixedInput J hu).mapLe (subA_le J) = (J.mainArm s hs).append r ∨
         (subAFixedInput J hu).mapLe (subA_le J) = (J.secArm s hs).append r) ∧
        r.IsPath ∧ (∀ w ∈ r.support, w ∈ J.ordVerts) ∧ (∀ e ∈ r.edges, e ∈ J.ordEdges)) :=
  J.isPath_from_root_cases hu_ord
    ((Graph.Walk.isPath_mapLe (subA_le J) _).mpr (subAFixedInput_isPath J hu))

lemma isPath_ord_append_arm_reverse (J : ArmedRootedGraph α β) {s x : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) {w : J.graph.Walk x s}
    (hw_p : w.IsPath) (hw : ∀ u ∈ w.support, u ∈ J.ordVerts) :
    (w.append arm.reverse).IsPath := by
  have harm_p : arm.IsPath := harm.elim (· ▸ J.mainArm_isPath s hs) (· ▸ J.secArm_isPath s hs)
  rw [← Graph.Walk.isPath_reverse, Graph.Walk.reverse_append, Graph.Walk.reverse_reverse,
    Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
  have hwr := ((Graph.Walk.isPath_reverse _).mpr hw_p).support_nodup
  rw [← w.reverse.cons_tail_support, List.nodup_cons] at hwr
  refine ⟨harm_p.support_nodup, hwr.2, fun u hu v hv huv ↦ ?_⟩; subst huv
  have hu_ord : u ∈ J.ordVerts := hw u (by
    have := List.mem_of_mem_tail hv; rwa [Graph.Walk.support_reverse, List.mem_reverse] at this)
  have hu' := (mem_ordVerts_iff J).mp hu_ord
  by_cases hus : u = s
  · exact hwr.1 (hus ▸ hv)
  · exact hu'.2.2 ((mem_armInteriors_iff J).mpr
      ⟨s, hs, harm.elim (fun h ↦ Or.inl (h ▸ hu)) (fun h ↦ Or.inr (h ▸ hu)), hu'.2.1, hus⟩)

theorem subUChild_ordWalk_to_J (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) (oJ : J.graph.Orientation)
    (oU : (subUChild J hconn htwo hU rule2).graph.Orientation)
    (hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E((subUChild J hconn htwo hU rule2).graph))
      {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      ((oU.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      ((oJ.tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧ (oJ.head ⟨e, heJ⟩ : α ⊕ ℕ) = b))
    {a b : α ⊕ ℕ} (w : (subUChild J hconn htwo hU rule2).graph.Walk a b)
    (hw : ∀ z ∈ w.support, z ∈ (subUChild J hconn htwo hU rule2).ordVerts) :
    ∃ wJ : J.graph.Walk a b,
      wJ.length = w.length ∧ wJ.support = w.support ∧ wJ.edges = w.edges ∧
      (w.IsPath → wJ.IsPath) ∧ (∀ z ∈ wJ.support, z ∈ J.ordVerts) ∧
      (w.FollowsOrientation oU → wJ.FollowsOrientation oJ) := by
  have hord_sub : (subUChild J hconn htwo hU rule2).ordVerts ⊆ J.ordVerts := by
    rw [subUChild_ordVerts]
    exact fun z hz ↦ mem_subU_subset_ordVerts J hconn htwo hU
      (hz.elim Or.inl fun h ↦ Or.inr (subUPosAtts_mem_att h))
  have hnot_zero : ∀ z ∈ (subUChild J hconn htwo hU rule2).ordVerts, z ∉ subUZeroAtts J U := by
    rw [subUChild_ordVerts]; rintro z (hzU | hzP) hz0
    · exact notMem_subA_of_mem_subU hU hzU (subUAtts_mem_subA (subUZeroAtts_mem_att hz0))
    · have := subUPosAtts_dist hzP; have := subUZeroAtts_dist hz0; omega
  have hstep : ∀ {u v : α ⊕ ℕ} {e : β ⊕ ℕ},
      (subUChild J hconn htwo hU rule2).graph.IsLink e u v →
      u ∈ (subUChild J hconn htwo hU rule2).ordVerts →
      v ∈ (subUChild J hconn htwo hU rule2).ordVerts →
      e ∈ subURetainedEdges J U ∧ J.graph.IsLink e u v := fun {u v e} hl hu hv ↦ by
    have he_ord := (subUChild J hconn htwo hU rule2).ordEdges_of_isLink_ordVerts hl hu hv
    obtain ⟨e₀, rfl⟩ := (subUChild J hconn htwo hU rule2).ordEdges_eq_inl he_ord
    obtain ⟨he_ret, x, y, hl_xy, hpair⟩ :=
      (subUChild_isLink_inl_iff J hconn htwo hU rule2 e₀ u v).mp hl
    have hlink_ab : ∀ x' y', J.graph.IsLink (Sum.inl e₀) x' y' →
        u = mapSubUVert J U x' → v = mapSubUVert J U y' → J.graph.IsLink (Sum.inl e₀) u v := by
      intro x' y' hl' hu_eq hv_eq
      have hnx : x' ∉ subUZeroAtts J U := fun h ↦ by
        have hu_r : u = subURoot J := hu_eq.trans (mapSubUVert_of_mem_zero J h)
        exact (subUChild J hconn htwo hU rule2).root_notMem_ordVerts
          ((subUChild_root J hconn htwo hU rule2).symm ▸ hu_r ▸ hu)
      have hny : y' ∉ subUZeroAtts J U := fun h ↦ by
        have hv_r : v = subURoot J := hv_eq.trans (mapSubUVert_of_mem_zero J h)
        exact (subUChild J hconn htwo hU rule2).root_notMem_ordVerts
          ((subUChild_root J hconn htwo hU rule2).symm ▸ hv_r ▸ hv)
      rw [mapSubUVert_of_notMem_zero J hnx] at hu_eq
      rw [mapSubUVert_of_notMem_zero J hny] at hv_eq
      rwa [hu_eq, hv_eq]
    exact ⟨he_ret, hpair.elim (fun ⟨h1, h2⟩ ↦ hlink_ab x y hl_xy h1 h2)
      (fun ⟨h1, h2⟩ ↦ hlink_ab y x hl_xy.symm h1 h2)⟩
  induction w with
  | nil =>
    exact ⟨.nil, by simp, by simp, by simp, fun _ ↦ by simp, fun z hz ↦ by
      rw [Graph.Walk.support_nil, List.mem_singleton] at hz
      exact hord_sub (hz ▸ hw _ (by simp)), fun _ ↦ Graph.Walk.followsOrientation_nil _⟩
  | @cons u v z e hl q ih =>
    have hu := hw u (by simp); have hv := hw v (by simp)
    obtain ⟨he_ret, hlJ⟩ := hstep hl hu hv
    obtain ⟨qJ, hql, hqs, hqe, hqp, hqo, hqfo⟩ := ih fun w' hw' ↦ hw w' (by simp [hw'])
    refine ⟨.cons e hlJ qJ, by simp [hql], by simp [hqs], by simp [hqe], fun hp ↦ ?_,
      fun w' hw' ↦ ?_, fun hfo ↦ ?_⟩
    · have hp_nd := hp.support_nodup
      rw [Graph.Walk.support_cons] at hp_nd
      rw [Graph.Walk.isPath_def, Graph.Walk.support_cons, hqs]
      exact hp_nd
    · rw [Graph.Walk.support_cons, List.mem_cons] at hw'
      exact hw'.elim (fun h ↦ hord_sub (h ▸ hu)) (hqo w')
    · rw [Graph.Walk.followsOrientation_cons] at hfo ⊢
      have hmap_u : mapSubUVert J U u = u := mapSubUVert_of_notMem_zero J (hnot_zero u hu)
      have hmap_v : mapSubUVert J U v = v := mapSubUVert_of_notMem_zero J (hnot_zero v hv)
      have hag := hagree he_ret hlJ.edge_mem hl.edge_mem hlJ
        ⟨hfo.1.trans hmap_u.symm, hfo.2.1.trans hmap_v.symm⟩
      exact ⟨hag.1, hag.2, hqfo hfo.2.2⟩

theorem subUChild_zero_root_link (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {e₀ : β} {y : α ⊕ ℕ}
    (hy : y ∈ (subUChild J hconn htwo hU rule2).ordVerts)
    (hl : (subUChild J hconn htwo hU rule2).graph.IsLink (Sum.inl e₀) y (subURoot J)) :
    ∃ s ∈ subUZeroAtts J U, J.graph.IsLink (Sum.inl e₀) y s ∧ y ∈ V(U) := by
  obtain ⟨he_ret, x', y', hl', hpair⟩ :=
    (subUChild_isLink_inl_iff J hconn htwo hU rule2 e₀ y (subURoot J)).mp hl
  have hchk : ∀ a b, J.graph.IsLink (Sum.inl e₀) a b → y = mapSubUVert J U a →
      subURoot J = mapSubUVert J U b →
      ∃ s ∈ subUZeroAtts J U, J.graph.IsLink (Sum.inl e₀) y s ∧ y ∈ V(U) := by
    intro a b hlab hya hrb
    have hb0 : b ∈ subUZeroAtts J U := by
      by_contra hnb; rw [mapSubUVert_of_notMem_zero J hnb] at hrb
      obtain ⟨_, xU, hxU, _, hlU⟩ := mem_subURetainedEdges_iff.mp he_ret
      have hmz : b ∈ V(U) ∨ b ∈ subUAtts J U := by
        rcases hlab.eq_and_eq_or_eq_and_eq hlU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (subU_edges_ordEdges J hconn htwo hU hlU hxU).2
        · exact Or.inl hxU
      exact subUChild_ordVert_ne_subURoot J hconn htwo hU rule2
        (mem_subUPosAtts_of_not_zero J hconn htwo hU hmz hnb) hrb.symm
    have ha_not0 : a ∉ subUZeroAtts J U := fun ha0 ↦ by
      rw [mapSubUVert_of_mem_zero J ha0] at hya
      exact (subUChild J hconn htwo hU rule2).root_notMem_ordVerts
        ((subUChild_root J hconn htwo hU rule2).symm ▸ hya ▸ hy)
    rw [mapSubUVert_of_notMem_zero J ha_not0] at hya
    obtain ⟨_, xU, hxU, _, hlU⟩ := mem_subURetainedEdges_iff.mp he_ret
    have haU : a ∈ V(U) := by
      rcases hlab.eq_and_eq_or_eq_and_eq hlU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxU
      · exact (subU_edges_ordEdges J hconn htwo hU hlU hxU).2.resolve_right fun _ ↦
          notMem_subA_of_mem_subU hU hxU (subUAtts_mem_subA (subUZeroAtts_mem_att hb0))
    exact ⟨b, hb0, hya ▸ hlab, hya ▸ haU⟩
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hchk x' y' hl' h1 h2
  · exact hchk y' x' hl'.symm h1 h2

theorem subUChild_restore_return (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) (oJ : J.graph.Orientation)
    (oU : (subUChild J hconn htwo hU rule2).graph.Orientation)
    (hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E((subUChild J hconn htwo hU rule2).graph))
      {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      ((oU.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      ((oJ.tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧ (oJ.head ⟨e, heJ⟩ : α ⊕ ℕ) = b))
    {u : α ⊕ ℕ} (hu : u ∈ V(U))
    {q : (subUChild J hconn htwo hU rule2).graph.Walk u (subUChild J hconn htwo hU rule2).root}
    (hq_p : q.IsPath) (hq_fo : q.FollowsOrientation oU) :
    ∃ s ∈ subUAtts J U, ∃ r : J.graph.Walk u s,
      r.IsPath ∧ r.FollowsOrientation oJ ∧ (∀ z ∈ r.support, z ∈ J.ordVerts) ∧
      ((s ∈ subUZeroAtts J U ∧ r.length = q.length) ∨
       (s ∈ subUPosAtts J U ∧ r.length + subUArmLen J rule2 s = q.length)) := by
  let JC := subUChild J hconn htwo hU rule2
  have hu_ord : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule2) ▸ Or.inl hu
  rcases JC.isPath_to_root_cases hu_ord hq_p with
    ⟨e₀, y, h₀, rC, hq_eq, hy_ord, hrC_p, hrC_v, -⟩ |
    ⟨s, hs, rC, hq_eq, hrC_p, hrC_v, -⟩
  · have h₀' : JC.graph.IsLink (Sum.inl e₀) y (subURoot J) :=
      (subUChild_root J hconn htwo hU rule2) ▸ h₀
    obtain ⟨s, hs0, hlJ, hyU⟩ := subUChild_zero_root_link J hconn htwo hU rule2 hy_ord h₀'
    obtain ⟨rJ, hrJl, hrJs, -, hrJp, hrJo, hrJfo⟩ :=
      subUChild_ordWalk_to_J J hconn htwo hU rule2 oJ oU hagree rC hrC_v
    have hq_fo' := (Graph.Walk.followsOrientation_append rC h₀.toWalk).mp (hq_eq ▸ hq_fo)
    have h₀fo := (Graph.IsLink.followsOrientation_toWalk_iff h₀).mp hq_fo'.2
    have he_ret : Sum.inl e₀ ∈ subURetainedEdges J U :=
      mem_subURetainedEdges_iff.mpr ⟨hlJ.edge_mem, y, hyU, s, hlJ⟩
    have hlJ_fo : hlJ.toWalk.FollowsOrientation oJ := by
      rw [Graph.IsLink.followsOrientation_toWalk_iff]
      exact hagree he_ret hlJ.edge_mem h₀.edge_mem hlJ
        ⟨h₀fo.1.trans (mapSubUVert_of_mem_U J hU hyU).symm,
         (h₀fo.2.trans (subUChild_root J hconn htwo hU rule2)).trans
          (mapSubUVert_of_mem_zero J hs0).symm⟩
    have hs_not : s ∉ rJ.support := fun hsr ↦ by
      rw [hrJs] at hsr
      have h' := hrC_v s hsr
      rw [subUChild_ordVerts] at h'
      rcases h' with hsU | hsP
      · exact notMem_subA_of_mem_subU hU hsU (subUAtts_mem_subA (subUZeroAtts_mem_att hs0))
      · have := subUPosAtts_dist hsP; have := subUZeroAtts_dist hs0; omega
    have hr_path : (rJ.append hlJ.toWalk).IsPath := by
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append, Graph.IsLink.support_toWalk,
        List.tail_cons, List.nodup_append]
      exact ⟨(hrJp hrC_p).support_nodup, List.nodup_singleton s, fun _ ha _ hb hab ↦ by
        simp only [List.mem_singleton] at hb; subst hb hab; exact hs_not ha⟩
    have hs_ord : s ∈ J.ordVerts :=
      mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUZeroAtts_mem_att hs0))
    refine ⟨s, subUZeroAtts_mem_att hs0, rJ.append hlJ.toWalk, hr_path,
      (Graph.Walk.followsOrientation_append ..).mpr ⟨hrJfo hq_fo'.1, hlJ_fo⟩,
      fun z hz ↦ ?_, Or.inl ⟨hs0, ?_⟩⟩
    · rw [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
        List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hrJo z) (· ▸ hs_ord)
    · rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk, hrJl, hq_eq,
        Graph.Walk.length_append, Graph.IsLink.length_toWalk]
  · have hsP : s ∈ subUPosAtts J U := (subUChild_armTargets J hconn htwo hU rule2) ▸ hs
    obtain ⟨rJ, hrJl, -, -, hrJp, hrJo, hrJfo⟩ :=
      subUChild_ordWalk_to_J J hconn htwo hU rule2 oJ oU hagree rC hrC_v
    have hq_fo_r : rC.FollowsOrientation oU := hq_eq.elim
      (fun h ↦ ((Graph.Walk.followsOrientation_append rC _).mp (h ▸ hq_fo)).1)
      (fun h ↦ ((Graph.Walk.followsOrientation_append rC _).mp (h ▸ hq_fo)).1)
    have harml := subUChild_armLength J hconn htwo hU rule2 hs
    refine ⟨s, subUPosAtts_mem_att hsP, rJ, hrJp hrC_p, hrJfo hq_fo_r, hrJo, Or.inr ⟨hsP, ?_⟩⟩
    rcases hq_eq with h | h <;>
      [rw [h, Graph.Walk.length_append, Graph.Walk.length_reverse, harml.1, hrJl];
       rw [h, Graph.Walk.length_append, Graph.Walk.length_reverse, harml.2, hrJl]]

theorem subUChild_restore_input (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) (oJ : J.graph.Orientation)
    (oU : (subUChild J hconn htwo hU rule2).graph.Orientation)
    (hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E((subUChild J hconn htwo hU rule2).graph))
      {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      ((oU.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      ((oJ.tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧ (oJ.head ⟨e, heJ⟩ : α ⊕ ℕ) = b))
    {u : α ⊕ ℕ} (hu : u ∈ V(U))
    {p : (subUChild J hconn htwo hU rule2).graph.Walk (subUChild J hconn htwo hU rule2).root u}
    (hp_p : p.IsPath) (hp_fo : p.FollowsOrientation oU) :
    ∃ s ∈ subUAtts J U, ∃ r : J.graph.Walk s u,
      r.IsPath ∧ r.FollowsOrientation oJ ∧ (∀ z ∈ r.support, z ∈ J.ordVerts) ∧
      ((s ∈ subUZeroAtts J U ∧ r.length = p.length) ∨
       (s ∈ subUPosAtts J U ∧ r.length + subUArmLen J rule2 s = p.length)) := by
  have hagree_rev : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E((subUChild J hconn htwo hU rule2).graph))
      {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      ((oU.reverse.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       (oU.reverse.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      ((oJ.reverse.tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧ (oJ.reverse.head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
    intro e _ heJ heC a b hl ⟨ht, hh⟩
    rw [Graph.Orientation.reverse_tail] at ht ⊢; rw [Graph.Orientation.reverse_head] at hh ⊢
    exact (hagree (by assumption) heJ heC hl.symm ⟨hh, ht⟩).symm
  obtain ⟨s, hs, r, hrp, hrfo, hrord, hlen⟩ := subUChild_restore_return J hconn htwo hU rule2
    oJ.reverse oU.reverse hagree_rev hu ((Graph.Walk.isPath_reverse p).mpr hp_p)
    ((Graph.Walk.followsOrientation_reverse p).mpr hp_fo)
  refine ⟨s, hs, r.reverse, (Graph.Walk.isPath_reverse r).mpr hrp, by
    simpa [Graph.Orientation.reverse_reverse] using
      (Graph.Walk.followsOrientation_reverse (o := oJ.reverse) r).mpr hrfo,
    fun z hz ↦ hrord z (by rwa [Graph.Walk.support_reverse, List.mem_reverse] at hz), ?_⟩
  simpa using hlen

theorem subUChild_glue_zero_return (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    {oA : (subA J).Orientation} (hrest : oJ.restrict (subA_le J) = oA)
    {u s : α ⊕ ℕ} (r : J.graph.Walk u s) (hr_fo : r.FollowsOrientation oJ)
    (hr_ord : ∀ z ∈ r.support, z ∈ J.ordVerts)
    {e₀ : β} {y₀ : α ⊕ ℕ} (h₀ : (subA J).IsLink (Sum.inl e₀) y₀ J.root)
    (rA : (subA J).Walk s y₀) (hpA_fo : (rA.append h₀.toWalk).FollowsOrientation oA)
    (hrA_ord : ∀ z ∈ rA.support, z ∈ J.ordVerts) :
    ∃ (h₀J : J.graph.IsLink (Sum.inl e₀) y₀ J.root) (w : J.graph.Walk u y₀),
      w.IsPath ∧ (w.append h₀J.toWalk).IsPath ∧ (w.append h₀J.toWalk).FollowsOrientation oJ ∧
      (w.append h₀J.toWalk).length ≤ r.length + (rA.append h₀.toWalk).length ∧
      (∀ z ∈ w.support, z ∈ J.ordVerts) := by
  classical
  have hpA_s := (Graph.Walk.followsOrientation_append rA h₀.toWalk).mp hpA_fo
  have hrA_J : (rA.mapLe (subA_le J)).FollowsOrientation oJ :=
    followsOrientation_mapLe_of_restrict (subA_le J) hrest hpA_s.1
  have h₀J : J.graph.IsLink (Sum.inl e₀) y₀ J.root := h₀.mono (subA_le J)
  have h₀_fo : h₀J.toWalk.FollowsOrientation oJ := by
    have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrest hpA_s.2
    rwa [Graph.IsLink.mapLe_toWalk] at h1
  let w₀ : J.graph.Walk u y₀ := r.append (rA.mapLe (subA_le J))
  have hw₀_ord : ∀ z ∈ w₀.support, z ∈ J.ordVerts := fun z hz ↦ by
    rw [Graph.Walk.support_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact hr_ord z hz
    · rw [Graph.Walk.support_mapLe_eq_support] at hz
      exact hrA_ord z (List.mem_of_mem_tail hz)
  let w : J.graph.Walk u y₀ := w₀.bypass
  have hw_ord : ∀ z ∈ w.support, z ∈ J.ordVerts := fun z hz ↦
    hw₀_ord z (w₀.support_bypass_subset_support hz)
  have hroot_not : J.root ∉ w.support := fun h ↦ J.root_notMem_ordVerts (hw_ord J.root h)
  have hpath : (w.append h₀J.toWalk).IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_append, Graph.IsLink.support_toWalk,
      List.tail_cons, List.nodup_append]
    refine ⟨w₀.bypass_isPath.support_nodup, List.nodup_singleton J.root, fun a ha b hb hab ↦ ?_⟩
    simp only [List.mem_singleton] at hb; subst hb hab; exact hroot_not ha
  have hfo : (w.append h₀J.toWalk).FollowsOrientation oJ :=
    (Graph.Walk.followsOrientation_append ..).mpr
      ⟨followsOrientation_bypass ((Graph.Walk.followsOrientation_append ..).mpr ⟨hr_fo, hrA_J⟩),
       h₀_fo⟩
  refine ⟨h₀J, w, w₀.bypass_isPath, hpath, hfo, ?_, hw_ord⟩
  have hlb := w₀.length_bypass_le_length
  rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk]
  rw [Graph.Walk.length_append, Graph.Walk.length_mapLe] at hlb
  rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk]
  dsimp only [w, w₀] at hlb ⊢; omega

theorem subUChild_glue_return_arm (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    {u s : α ⊕ ℕ} (hs : s ∈ J.armTargets) (r : J.graph.Walk u s)
    (hr_p : r.IsPath) (hr_fo : r.FollowsOrientation oJ) (hr_ord : ∀ z ∈ r.support, z ∈ J.ordVerts)
    {arm : J.graph.Walk J.root s} (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    (harm_fo : arm.reverse.FollowsOrientation oJ) :
    (r.append arm.reverse).IsPath ∧ (r.append arm.reverse).FollowsOrientation oJ ∧
      (r.append arm.reverse).length = r.length + J.graph.dist J.root s := by
  refine ⟨isPath_ord_append_arm_reverse J hs harm hr_p hr_ord,
    (Graph.Walk.followsOrientation_append ..).mpr ⟨hr_fo, harm_fo⟩, ?_⟩
  rw [Graph.Walk.length_append, Graph.Walk.length_reverse]
  rcases harm with rfl | rfl
  · rw [J.mainArm_length]
  · rw [J.secArm_length]

theorem subUChild_glue_input_with_subA (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    {oA : (subA J).Orientation} (hrest : oJ.restrict (subA_le J) = oA)
    {s u : α ⊕ ℕ} (hs : s ∈ J.ordVerts)
    {pA : (subA J).Walk J.root s} (hpA_p : pA.IsPath) (hpA_fo : pA.FollowsOrientation oA)
    (r : J.graph.Walk s u) (hr_fo : r.FollowsOrientation oJ)
    (hr_ord : ∀ z ∈ r.support, z ∈ J.ordVerts) :
    ∃ q : J.graph.Walk J.root u, q.IsPath ∧ q.FollowsOrientation oJ ∧
      q.length ≤ pA.length + r.length := by
  classical
  have hpAJ_p : (pA.mapLe (subA_le J)).IsPath :=
    (Graph.Walk.isPath_mapLe (subA_le J) pA).mpr hpA_p
  have hpAJ_fo : (pA.mapLe (subA_le J)).FollowsOrientation oJ :=
    followsOrientation_mapLe_of_restrict (subA_le J) hrest hpA_fo
  rcases J.isPath_from_root_cases hs hpAJ_p with
    ⟨e₀, y, h₀, rA, hpeq, _, _, hrA_ord, -⟩ |
    ⟨t, ht, rA, hpeq, _, hrA_ord, -⟩
  · have hcons_fo : (Graph.Walk.cons (Sum.inl e₀) h₀ rA).FollowsOrientation oJ := hpeq ▸ hpAJ_fo
    rw [Graph.Walk.followsOrientation_cons] at hcons_fo
    have h₀_fo : h₀.toWalk.FollowsOrientation oJ :=
      (Graph.IsLink.followsOrientation_toWalk_iff h₀).mpr ⟨hcons_fo.1, hcons_fo.2.1⟩
    let w : J.graph.Walk y u := rA.append r
    have hw_ord : ∀ z ∈ w.support, z ∈ J.ordVerts := fun z hz ↦ by
      rw [Graph.Walk.support_append, List.mem_append] at hz
      exact hz.elim (hrA_ord z) fun hz' ↦ hr_ord z (List.mem_of_mem_tail hz')
    have hroot_not : J.root ∉ w.support := fun h ↦ J.root_notMem_ordVerts (hw_ord J.root h)
    have hlen_sk := shortenKeepFirst_length_le h₀ w
    have hpl : pA.length = rA.length + 1 := by
      have h := congrArg Graph.Walk.length hpeq
      simpa [Graph.Walk.length_mapLe, Graph.Walk.length_cons] using h
    refine ⟨shortenKeepFirst h₀ w, shortenKeepFirst_isPath hroot_not,
      shortenKeepFirst_followsOrientation h₀_fo
        ((Graph.Walk.followsOrientation_append ..).mpr ⟨hcons_fo.2.2, hr_fo⟩), ?_⟩
    rw [Graph.Walk.length_append] at hlen_sk; omega
  · have harm_fo : (rA.append r).FollowsOrientation oJ ∧
        ∃ (arm : J.graph.Walk J.root t),
          (arm = J.mainArm t ht ∨ arm = J.secArm t ht) ∧
          arm.FollowsOrientation oJ ∧ pA.length = arm.length + rA.length := by
      rcases hpeq with h1 | h2
      · have hfo := (Graph.Walk.followsOrientation_append (J.mainArm t ht) rA).mp (h1 ▸ hpAJ_fo)
        refine ⟨(Graph.Walk.followsOrientation_append ..).mpr ⟨hfo.2, hr_fo⟩,
          J.mainArm t ht, Or.inl rfl, hfo.1, ?_⟩
        simpa [Graph.Walk.length_mapLe, Graph.Walk.length_append] using
          congrArg Graph.Walk.length h1
      · have hfo := (Graph.Walk.followsOrientation_append (J.secArm t ht) rA).mp (h2 ▸ hpAJ_fo)
        refine ⟨(Graph.Walk.followsOrientation_append ..).mpr ⟨hfo.2, hr_fo⟩,
          J.secArm t ht, Or.inr rfl, hfo.1, ?_⟩
        simpa [Graph.Walk.length_mapLe, Graph.Walk.length_append] using
          congrArg Graph.Walk.length h2
    obtain ⟨hrr_fo, arm, harm_eq, harm_fo, hlen⟩ := harm_fo
    let w : J.graph.Walk t u := rA.append r
    have hw_ord : ∀ z ∈ w.support, z ∈ J.ordVerts := fun z hz ↦ by
      rw [Graph.Walk.support_append, List.mem_append] at hz
      exact hz.elim (hrA_ord z) fun hz' ↦ hr_ord z (List.mem_of_mem_tail hz')
    refine ⟨arm.append w.bypass, J.isPath_arm_append_bypass ht harm_eq hw_ord,
      (Graph.Walk.followsOrientation_append ..).mpr ⟨harm_fo, followsOrientation_bypass hrr_fo⟩,
      ?_⟩
    rw [Graph.Walk.length_append]
    have hlb : w.bypass.length ≤ rA.length + r.length := by
      simpa [w, Graph.Walk.length_append] using w.length_bypass_le_length
    omega

theorem subUChild_lift_pos_real_walk (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {s x : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) (w : J.graph.Walk s x) (hw_p : w.IsPath)
    (hed : ∀ e ∈ w.edges, e ∈ subURetainedEdges J U)
    (hsup : ∀ z ∈ w.support, z ∈ V(U) ∪ subUPosAtts J U) :
    ∃ p : (subUChild J hconn htwo hU true).graph.Walk
        (subUChild J hconn htwo hU true).root x,
      p.IsPath ∧ p.length = 1 + w.length ∧
      ∃ hs' : s ∈ (subUChild J hconn htwo hU true).armTargets,
      ∃ r : (subUChild J hconn htwo hU true).graph.Walk s x,
        p = ((subUChild J hconn htwo hU true).mainArm s hs').append r ∧ r.length = w.length := by
  let JC := subUChild J hconn htwo hU true
  have hs' : s ∈ JC.armTargets := (subUChild_armTargets J hconn htwo hU true) ▸ hs
  have hnot0 : ∀ z ∈ V(U) ∪ subUPosAtts J U, z ∉ subUZeroAtts J U := by
    rintro z (hzU | hzP) hz0
    · exact notMem_subA_of_mem_subU hU hzU (subUAtts_mem_subA (subUZeroAtts_mem_att hz0))
    · have := subUPosAtts_dist hzP; have := subUZeroAtts_dist hz0; omega
  have hms : mapSubUVert J U s = s := mapSubUVert_of_mem_pos J hs
  have hmx : mapSubUVert J U x = x :=
    mapSubUVert_of_notMem_zero J (hnot0 x (hsup x w.end_mem_support))
  obtain ⟨q₀, hql, hqs, -⟩ := subUChild_lift_real_walk_raw J hconn htwo hU true w hed
  let q : JC.graph.Walk s x := q₀.copy hms hmx
  have hq_sup : ∀ z ∈ q.support, z ∈ JC.ordVerts := fun z hz ↦ by
    rw [Graph.Walk.support_copy, hqs, List.mem_map] at hz
    rcases hz with ⟨z₀, hz₀, rfl⟩
    have hz_mem := hsup z₀ hz₀
    rw [mapSubUVert_of_notMem_zero J (hnot0 z₀ hz_mem)]
    rwa [subUChild_ordVerts]
  have hq_p : q.IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_copy, hqs]
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) hw_p.support_nodup
    rw [mapSubUVert_of_notMem_zero J (hnot0 a (hsup a ha)),
      mapSubUVert_of_notMem_zero J (hnot0 b (hsup b hb))] at hab
    exact hab
  have hp_path : ((JC.mainArm s hs').append q).IsPath := by
    rw [← Graph.Walk.isPath_reverse, Graph.Walk.reverse_append]
    exact isPath_ord_append_arm_reverse JC hs' (Or.inl rfl)
      ((Graph.Walk.isPath_reverse q).mpr hq_p)
      fun z hz ↦ hq_sup z (by rwa [Graph.Walk.support_reverse, List.mem_reverse] at hz)
  have harml := (subUChild_armLength J hconn htwo hU true hs').1
  rw [subUArmLen_true] at harml
  refine ⟨(JC.mainArm s hs').append q, hp_path, ?_, hs', q, rfl, by simp [q, hql]⟩
  rw [Graph.Walk.length_append, harml, Graph.Walk.length_copy, hql]

theorem subU_glueOrientation_isStronglyConnected (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    (ruleFor : Graph (α ⊕ ℕ) (β ⊕ ℕ) → Bool)
    (oA : (subA J).Orientation) (hoA : @Quiver.IsStronglyConnected V(subA J) ⟨oA.Hom⟩)
    (oU : ∀ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      (subUChild J hconn htwo hU (ruleFor U)).graph.Orientation)
    (hoU : ∀ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      @Quiver.IsStronglyConnected V((subUChild J hconn htwo hU (ruleFor U)).graph)
        ⟨(oU U hU).Hom⟩) :
    @Quiver.IsStronglyConnected V(J.graph)
      ⟨(subU_glueOrientation J hconn htwo ruleFor oA oU).Hom⟩ := by
  let oJ := subU_glueOrientation J hconn htwo ruleFor oA oU
  have hrest := subU_glueOrientation_restrict_subA J hconn htwo ruleFor oA oU
  have hreachA' : ∀ (a b : α ⊕ ℕ) (ha : a ∈ V(subA J)) (hb : b ∈ V(subA J)),
      ∃ p : J.graph.Walk a b, p.FollowsOrientation oJ := fun a b ha hb ↦ by
    obtain ⟨pA⟩ := hoA ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨p', _, _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
      (Graph.Orientation.edist_le_length pA)
    exact ⟨(oA.forgetWalk p').mapLe (subA_le J),
      followsOrientation_mapLe_of_restrict (subA_le J) hrest (oA.followsOrientation_forgetWalk p')⟩
  have htoA : ∀ x ∈ V(J.graph), ∃ s ∈ V(subA J), ∃ p : J.graph.Walk x s,
      p.FollowsOrientation oJ := fun x hx ↦ by
    by_cases hxA : x ∈ V(subA J)
    · exact ⟨x, hxA, .nil, Graph.Walk.followsOrientation_nil _⟩
    · have hxD : x ∈ V(J.graph.deleteVerts V(subA J)) := by
        simp [Graph.vertexSet_deleteVerts, hx, hxA]
      let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf x hxD
      have hxC : x ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hxD
      let JC := subUChild J hconn htwo C.2 (ruleFor C.1)
      have hxJC : x ∈ V(JC.graph) :=
        JC.ordVerts_subset ((subUChild_ordVerts J hconn htwo C.2 (ruleFor C.1)) ▸ Or.inl hxC)
      obtain ⟨pC⟩ := hoU C.1 C.2 ⟨x, hxJC⟩ ⟨JC.root, JC.root_mem⟩
      obtain ⟨p', hp', _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
        (Graph.Orientation.edist_le_length pC)
      obtain ⟨s, hs, r, _, hr_fo, -⟩ := subUChild_restore_return J hconn htwo C.2 (ruleFor C.1)
        oJ (oU C.1 C.2)
        (fun {_} he heJ heC {_ _} hl ↦
          (subU_glueOrientation_agrees_comp J hconn htwo ruleFor oA oU C.2 he heJ heC hl).mpr)
        hxC (((oU C.1 C.2).isPath_forgetWalk_iff p').mpr hp')
        ((oU C.1 C.2).followsOrientation_forgetWalk p')
      exact ⟨s, subUAtts_mem_subA hs, r, hr_fo⟩
  have hfromA : ∀ y ∈ V(J.graph), ∃ t ∈ V(subA J), ∃ p : J.graph.Walk t y,
      p.FollowsOrientation oJ := fun y hy ↦ by
    by_cases hyA : y ∈ V(subA J)
    · exact ⟨y, hyA, .nil, Graph.Walk.followsOrientation_nil _⟩
    · have hyD : y ∈ V(J.graph.deleteVerts V(subA J)) := by
        simp [Graph.vertexSet_deleteVerts, hy, hyA]
      let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf y hyD
      have hyC : y ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hyD
      let JC := subUChild J hconn htwo C.2 (ruleFor C.1)
      have hyJC : y ∈ V(JC.graph) :=
        JC.ordVerts_subset ((subUChild_ordVerts J hconn htwo C.2 (ruleFor C.1)) ▸ Or.inl hyC)
      obtain ⟨pC⟩ := hoU C.1 C.2 ⟨JC.root, JC.root_mem⟩ ⟨y, hyJC⟩
      obtain ⟨p', hp', _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
        (Graph.Orientation.edist_le_length pC)
      obtain ⟨t, ht, r, _, hr_fo, -⟩ := subUChild_restore_input J hconn htwo C.2 (ruleFor C.1)
        oJ (oU C.1 C.2)
        (fun {_} he heJ heC {_ _} hl ↦
          (subU_glueOrientation_agrees_comp J hconn htwo ruleFor oA oU C.2 he heJ heC hl).mpr)
        hyC (((oU C.1 C.2).isPath_forgetWalk_iff p').mpr hp')
        ((oU C.1 C.2).followsOrientation_forgetWalk p')
      exact ⟨t, subUAtts_mem_subA ht, r, hr_fo⟩
  intro u v
  obtain ⟨s, hsA, p₁, hp₁⟩ := htoA u.1 u.2
  obtain ⟨t, htA, p₃, hp₃⟩ := hfromA v.1 v.2
  obtain ⟨p₂, hp₂⟩ := hreachA' s t hsA htA
  exact (Graph.Orientation.nonempty_arrowWalk_iff oJ u v).mpr
    ⟨(p₁.append p₂).append p₃, (Graph.Walk.followsOrientation_append ..).mpr
      ⟨(Graph.Walk.followsOrientation_append ..).mpr ⟨hp₁, hp₂⟩, hp₃⟩⟩

end WalkRestoration

end Papers.arxiv_2610_09648
