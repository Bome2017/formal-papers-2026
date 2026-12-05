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

public import Papers.arxiv_2610_09648.RootedOrientationsDef

/-!
# Rooted Orientation Depth and Arm Bounds (`arXiv:2610.09648`)

Proves Lemma 3.3 for both recursive constructions `𝒞`
(`rootedOrient false`) and `ℋ` (`rootedOrient true`): `boundC` input/return bounds, simultaneous
`CandValid` (`boundI`, `boundW`, `boundF`) bounds on positive returns, `boundI` bounds for positive
geodesics, and the Case 3 `subA`/blue/other-red refinements in Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_09648.subU_restore_candValid`: unified zero/positive restoration of
  `CandValid` child returns with exact arm-endpoint and bound preservation.
* `Papers.arxiv_2610_09648.rootedOrient_spec`: full specification of `rootedOrient isH J`
  when `J.graph.ecc J.root ≤ R`.
* `Papers.arxiv_2610_09648.rootedOrient_case3_extra`: additional Case 3 `boundI` and
  `IsZeroReturn` guarantees on `subA`, blue, and other-red ordinary vertices.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 195–247).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section Helpers
variable {α β : Type*}

private lemma followsOrientation_copy {γ δ : Type*} {G : Graph γ δ} {o : G.Orientation}
    {a a' b b' : γ} {w : G.Walk a b} (ha : a = a') (hb : b = b') :
    (w.copy ha hb).FollowsOrientation o ↔ w.FollowsOrientation o := by
  subst ha hb; simp

private lemma mapLe_transfer {γ δ : Type*} {G H : Graph γ δ} (hle : G ≤ H) {a b : γ}
    (w : H.Walk a b) (he : ∀ e ∈ w.edges, e ∈ E(G)) : (w.transfer hle he).mapLe hle = w := by
  induction w with
  | nil =>
    cases hw : (Graph.Walk.nil.transfer hle he).mapLe hle with
    | nil => rfl
    | cons _ _ _ => have hl := congrArg Graph.Walk.length hw; simp at hl
  | @cons _ _ _ _ _ q ih =>
    simp only [Graph.Walk.transfer_cons, Graph.Walk.mapLe_cons]
    exact congrArg (Graph.Walk.cons _ _) (ih _)

private lemma ord_pos_dist {J : ArmedRootedGraph α β} {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    1 ≤ J.graph.dist J.root u :=
  (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).pos_dist_of_ne
    (Ne.symm ((mem_ordVerts_iff J).mp hu).2.1)

private lemma exists_mem_rootNeighbors_of_ordVert {J : ArmedRootedGraph α β} {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : (rootNeighbors J).Nonempty := by
  obtain ⟨p, -, hlen⟩ :=
    (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).exists_path_of_dist
  have hpos : 0 < p.length := hlen.symm ▸ ord_pos_dist hu
  cases p with
  | nil => simp at hpos
  | @cons _ w _ e hl _ => exact ⟨w, (mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩⟩

private lemma boundW_two_le_boundF {R : ℕ} (hR : 2 ≤ R) : boundW R 2 ≤ boundF R := by
  rw [boundW_def, boundF_def]
  zify [hR, show R ≤ R * R by nlinarith]
  nlinarith

private lemma boundC_sub_eq {R z : ℕ} (hz : 2 ≤ z) (hzR : z ≤ R) :
    boundC (R - 1) (z - 1) + 1 ≤ boundI R z ∧
    boundC (R - 1) (z - 1) + 2 * R = boundC R z ∧
    boundI (R - 1) (z - 1) + 1 ≤ boundI R z ∧
    boundI (R - 1) (z - 1) + (2 * R - 2) = boundI R z := by
  have hz1 : 1 ≤ z := by omega
  have h1 := boundC_pred_add_one hz1 hzR
  have h2 := boundC_pred_add_two_mul hz1 hzR
  have h3 := boundI_pred_add_two_mul_sub_two hz hzR
  have hR2 : 2 ≤ R := hz.trans hzR
  omega

/-- Restore a `CandValid` child return in `subUChild` while preserving exact arm target `s` and
simultaneous `I`/`W`/`F` bounds when positive. -/
theorem subU_restore_candValid (J : ArmedRootedGraph α β)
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
    {R g : ℕ} {u : α ⊕ ℕ} (_hu : u ∈ V(U))
    {q : (subUChild J hconn htwo hU rule2).graph.Walk u (subUChild J hconn htwo hU rule2).root}
    (hq : CandValid (subUChild J hconn htwo hU rule2) oU R g u q) :
    (∃ s ∈ subUZeroAtts J U, ∃ r : J.graph.Walk u s,
      r.IsPath ∧ r.FollowsOrientation oJ ∧ (∀ z ∈ r.support, z ∈ J.ordVerts) ∧
      r.length = q.length) ∨
    (∃ s ∈ subUPosAtts J U, ∃ r : J.graph.Walk u s,
      r.IsPath ∧ r.FollowsOrientation oJ ∧ (∀ z ∈ r.support, z ∈ J.ordVerts) ∧
      r.length + subUArmLen J rule2 s = q.length ∧
      q.length ≤ boundI R ((subUChild J hconn htwo hU rule2).graph.dist
        (subUChild J hconn htwo hU rule2).root u) ∧
      q.length ≤ boundW R ((subUChild J hconn htwo hU rule2).graph.dist
        (subUChild J hconn htwo hU rule2).root s) ∧
      (q.length : ℤ) ≤ (boundF R : ℤ) - g) := by
  let JC := subUChild J hconn htwo hU rule2
  have hqd := (candValid_def JC oU R g u q).mp hq
  rcases hqd.2.2 with hzero | ⟨s, hpos, hI, hW, hF⟩
  · left
    obtain ⟨_, _, e₀, y, h₀, rC, hq_eq, hy_ord, hrC_v⟩ := (isZeroReturn_def JC oU q).mp hzero
    have h₀' : JC.graph.IsLink (Sum.inl e₀) y (subURoot J) :=
      (subUChild_root J hconn htwo hU rule2) ▸ h₀
    obtain ⟨s, hs0, hlJ, hyU⟩ := subUChild_zero_root_link J hconn htwo hU rule2 hy_ord h₀'
    obtain ⟨rJ, hrJl, hrJs, -, hrJp, hrJo, hrJfo⟩ :=
      subUChild_ordWalk_to_J J hconn htwo hU rule2 oJ oU hagree rC hrC_v
    have hrC_p : rC.IsPath := by
      have hp := hq_eq ▸ hqd.1
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append] at hp
      exact (Graph.Walk.isPath_def _).mpr hp.1
    have hq_fo' := (Graph.Walk.followsOrientation_append rC h₀.toWalk).mp (hq_eq ▸ hqd.2.1)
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
      have h' := hrC_v s hsr; rw [subUChild_ordVerts] at h'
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
    refine ⟨s, hs0, rJ.append hlJ.toWalk, hr_path,
      (Graph.Walk.followsOrientation_append ..).mpr ⟨hrJfo hq_fo'.1, hlJ_fo⟩,
      fun z hz ↦ ?_, ?_⟩
    · rw [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
        List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hrJo z) (· ▸ hs_ord)
    · rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk, hrJl, hq_eq,
        Graph.Walk.length_append, Graph.IsLink.length_toWalk]
  · right
    obtain ⟨_, _, hs, rC, hq_eq, hrC_p, hrC_v⟩ := (isPosReturn_def JC oU q s).mp hpos
    have hsP : s ∈ subUPosAtts J U := (subUChild_armTargets J hconn htwo hU rule2) ▸ hs
    obtain ⟨rJ, hrJl, -, -, hrJp, hrJo, hrJfo⟩ :=
      subUChild_ordWalk_to_J J hconn htwo hU rule2 oJ oU hagree rC hrC_v
    have hq_fo_r : rC.FollowsOrientation oU := hq_eq.elim
      (fun h ↦ ((Graph.Walk.followsOrientation_append rC _).mp (h ▸ hqd.2.1)).1)
      (fun h ↦ ((Graph.Walk.followsOrientation_append rC _).mp (h ▸ hqd.2.1)).1)
    have harml := subUChild_armLength J hconn htwo hU rule2 hs
    refine ⟨s, hsP, rJ, hrJp hrC_p, hrJfo hq_fo_r, hrJo, ?_, hI, hW, hF⟩
    rcases hq_eq with h | h <;>
      [rw [h, Graph.Walk.length_append, Graph.Walk.length_reverse, harml.1, hrJl];
       rw [h, Graph.Walk.length_append, Graph.Walk.length_reverse, harml.2, hrJl]]

private lemma candValid_of_subA_return (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    (hrest : oJ.restrict (subA_le J) = subA_orient J) {R : ℕ}
    (hR : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R) {u : α ⊕ ℕ}
    (hu_ord : u ∈ J.ordVerts) (huA : u ∈ V(subA J)) :
    let q : J.graph.Walk u J.root := (subAFixedReturn J huA).mapLe (subA_le J)
    CandValid J oJ R 0 u q ∧ q.length ≤ boundC R (J.graph.dist J.root u) ∧
      ((isBlueLabel J (branchRoot J u) ∨ u ∈ J.armTargets ∨ 2 ≤ J.graph.dist J.root u) →
        q.length ≤ boundI R (J.graph.dist J.root u)) := by
  dsimp only
  set q := (subAFixedReturn J huA).mapLe (subA_le J)
  have hqp : q.IsPath := (Graph.Walk.isPath_mapLe _ _).mpr (subAFixedReturn_isPath J huA)
  have hqfo : q.FollowsOrientation oJ := followsOrientation_mapLe_of_restrict (subA_le J) hrest
    (subAFixedReturn_followsOrientation J huA)
  have hlen := subAFixedReturn_length_le J huA hR
  have hql : q.length = (subAFixedReturn J huA).length := Graph.Walk.length_mapLe ..
  have huR := hR u (J.ordVerts_subset hu_ord)
  have hz_pos := ord_pos_dist hu_ord
  refine ⟨(candValid_def J oJ R 0 u q).mpr ⟨hqp, hqfo, ?_⟩,
    hql ▸ hlen.2.2.2.1, fun hc ↦ hql ▸ hlen.2.2.2.2.1 hc⟩
  by_cases htar : u ∈ J.armTargets
  · right
    have hsec : q = (J.secArm u htar).reverse := by
      dsimp only [q]; rw [subAFixedReturn_armTarget J htar]; exact mapLe_transfer ..
    have hI : q.length ≤ boundI R (J.graph.dist J.root u) :=
      hql.symm ▸ hlen.2.2.2.2.1 (Or.inr (Or.inl htar))
    have hW : q.length ≤ boundW R (J.graph.dist J.root u) :=
      hql.symm ▸ hlen.2.2.2.2.2 htar
    have hF : (q.length : ℤ) ≤ (boundF R : ℤ) - 0 := by
      have := hI.trans (boundI_le_boundF hz_pos huR); omega
    refine ⟨u, (isPosReturn_def J oJ q u).mpr ⟨hqp, hqfo, htar, .nil,
      Or.inr (by simpa using hsec), by simp, fun z hz ↦ by
        simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu_ord⟩,
      hI, hW, hF⟩
  · left
    obtain ⟨e₀, y₀, h₀, r, hpr, hy₀, -, -, hr_sup⟩ :=
      subAFixedReturn_ordRootEdge_ordVerts J huA hu_ord htar
    refine (isZeroReturn_def J oJ q).mpr
      ⟨hqp, hqfo, e₀, y₀, h₀.mono (subA_le J), r.mapLe (subA_le J), ?_, hy₀, fun z hz ↦ by
        rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hr_sup z hz⟩
    apply Graph.Walk.ext_edges
    have he := congrArg Graph.Walk.edges hpr
    simp [q, Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, he]

private lemma subU_notMem_subA_depth_two (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J)) :
    2 ≤ J.graph.dist J.root u := by
  have h1 := ord_pos_dist hu
  by_contra hlt
  have hd1 : J.graph.dist J.root u = 1 := by omega
  exact hnotA (rootNeighbors_subset_subA J hconn htwo (mem_rootNeighbors_of_dist_eq_one J hd1))

private lemma case2_no_armInteriors_mem (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) : s = v := by
  have hm1 : walkGetVert (J.mainArm s hs) 1 ∈ rootNeighbors J := by
    cases hw : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
  have hm_sup : v ∈ (J.mainArm s hs).support := by
    rw [← huniq _ hm1]; cases hw : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons _ _ q => simp [q.start_mem_support]
  have hd1 : J.graph.dist J.root v = 1 := dist_eq_one_of_mem_rootNeighbors J hv
  cases hw : J.mainArm s hs with
  | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
  | @cons _ w _ e hl q =>
    have hw_eq : w = v := huniq w ((mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩)
    cases q with
    | nil => exact hw_eq
    | cons _ _ _ =>
      exfalso
      have hs_sup : v ∈ (J.secArm s hs).support := by
        cases hs_eq : J.secArm s hs with
        | nil => have := J.secArm_length_pos hs; simp [hs_eq, Graph.Walk.length_nil] at this
        | @cons _ w₂ _ e₂ hl₂ _ =>
          rw [← huniq w₂ ((mem_rootNeighbors_iff J w₂).mpr ⟨e₂, hl₂⟩)]; simp
      rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs) v
        hm_sup hs_sup with h0 | hsv
      · exact (rootNeighbors_subset J hv).2 h0
      · have hlen := J.mainArm_length s hs
        rw [hw, Graph.Walk.length_cons, Graph.Walk.length_cons] at hlen
        have hds : J.graph.dist J.root s = 1 := hsv ▸ hd1
        omega

private lemma case2Child_armInteriors_empty (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    (case2Child J hconn hv huniq).armInteriors = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_armInteriors_iff] at hu
  rcases hu with ⟨s, hs, -⟩
  rw [case2Child_armTargets] at hs
  exact hs

end Helpers

section RootedOrientSpec
variable {α β : Type*}

private lemma case3_input_subU (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {isH : Bool} {R : ℕ} (hR : J.graph.ecc J.root ≤ R)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J))
    (ih : ∀ {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
      (rule2 : Bool),
      let JC := subUChild J hconn htwo hU rule2
      ∀ x ∈ JC.ordVerts,
        (∃ p : JC.graph.Walk JC.root x, p.IsPath ∧
          p.FollowsOrientation (rootedOrient true JC) ∧
          p.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) ∧
        (∃ q : JC.graph.Walk x JC.root,
          CandValid JC (rootedOrient true JC) (R - 1) 0 x q ∧
          q.length ≤ boundC (R - 1) (JC.graph.dist JC.root x))) :
    let oJ := rootedOrient isH J
    let z := J.graph.dist J.root u
    ∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation oJ ∧ p.length ≤ boundC R z ∧
      ((HasPosGeodesic J u ∨ (isH = false ∧ isOtherRedLabel J (branchRoot J u))) →
        p.length ≤ boundI R z) := by
  dsimp only
  have : Finite V(J.graph) := J.finite_verts
  have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
    (J.connected.dist_le_ecc J.root_mem hv).trans hR
  have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
    simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, hnotA]
  let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
  let U := C.1; have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := C.2
  have huU : u ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self huD
  let rule := subU_ruleFor isH J U
  let JC := subUChild J hconn htwo hU rule
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl huU
  have hz2 : 2 ≤ J.graph.dist J.root u := subU_notMem_subA_depth_two J hconn htwo hu hnotA
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  have hC_mono : boundC (R - 1) (JC.graph.dist JC.root u) ≤
      boundC (R - 1) (J.graph.dist J.root u - 1) :=
    boundC_mono_right (subUChild_dist_le J hconn htwo hU rule (Or.inl huU)).1 (by omega)
  have hrestA : (rootedOrient isH J).restrict (subA_le J) = subA_orient J := by
    rw [rootedOrient_case3 isH J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  have hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      (((subU_compOrient J U (rootedOrient true JC)).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       ((subU_compOrient J U (rootedOrient true JC)).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
       ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
    intro e he heJ heC a b hl h
    rw [rootedOrient_case3 isH J hconn htwo]
    exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor isH J) (subA_orient J) _
      hU he heJ heC hl).mpr h
  have hrestore_in : ∀ (oU : JC.graph.Orientation)
      (hag : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        ((oU.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b))
      (pU : JC.graph.Walk JC.root u), pU.IsPath → pU.FollowsOrientation oU →
      ∃ s ∈ subUAtts J U, ∃ r : J.graph.Walk s u,
        r.IsPath ∧ r.FollowsOrientation (rootedOrient isH J) ∧ (∀ w ∈ r.support, w ∈ J.ordVerts) ∧
        ((s ∈ subUZeroAtts J U ∧ r.length = pU.length) ∨
         (s ∈ subUPosAtts J U ∧ r.length + subUArmLen J rule s = pU.length)) :=
    fun oU hag pU hpU hfoU ↦ subUChild_restore_input J hconn htwo hU rule (rootedOrient isH J)
      oU hag huU hpU hfoU
  rcases subU_comp_color_cases J hconn htwo hU with hmain | hother | hblue
  · have hnb : ¬ isBlueComp J U := fun hb ↦ isMainArmComp_not_isBlueComp J hU hmain hb
    have hno : ¬ isOtherRedComp J U := fun ho ↦ isMainArmComp_not_isOtherRedComp J hU hmain ho
    have hr1 : rule = false := by
      dsimp only [rule]; rw [Bool.eq_false_iff, ne_eq, subU_ruleFor_true_iff]; exact fun h ↦ hno h.2
    obtain ⟨pU, hpU, hfoU, hlenU⟩ := (ih hU rule u huJC).1
    have hpU_bd : pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) := le_trans hlenU hC_mono
    have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
      exact hagree he heJ heC hl h
    obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := hrestore_in _ hagree' pU hpU hfoU
    have hs_subA : s ∈ V(subA J) := subUAtts_mem_subA hsA
    have hs_ord : s ∈ J.ordVerts := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
    have hred_s : isRedLabel J (branchRoot J s) :=
      (isRedLabel_def J _).mpr (Or.inl (hmain s (Or.inr hsA)))
    have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.1 hred_s
    obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
      (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
      rJ hrJ_fo hrJ_ord
    have hp_I : p.length ≤ boundI R (J.graph.dist J.root u) := by
      have hb := boundC_pred_add_one (show 1 ≤ J.graph.dist J.root u by omega) hzR
      rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
      · have hs1 := subUZeroAtts_dist hs0; omega
      · have harml : subUArmLen J rule s = J.graph.dist J.root s - 1 := by
          rw [hr1, subUArmLen_false]
        rw [harml] at hrl; have hs2 := subUPosAtts_dist hsP; omega
    exact ⟨p, hp_p, hp_fo, hp_I.trans (boundI_le_boundC (by omega) hzR), fun _ ↦ hp_I⟩
  · have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU hother hb
    obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp hother
    obtain ⟨pU, hpU, hfoU, hlenU⟩ := (ih hU rule u huJC).1
    have hpU_bd : pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) := le_trans hlenU hC_mono
    have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
      exact hagree he heJ heC hl h
    obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := hrestore_in _ hagree' pU hpU hfoU
    have hs_subA : s ∈ V(subA J) := subUAtts_mem_subA hsA
    have hs_ord : s ∈ J.ordVerts := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
    have hred_s : isRedLabel J (branchRoot J s) :=
      (isRedLabel_def J _).mpr (Or.inr ((hall s (Or.inr hsA)).symm ▸ hv₀))
    have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.1 hred_s
    obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
      (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
      rJ hrJ_fo hrJ_ord
    have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ by
      have hm := (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp
      obtain ⟨s', hs', hms⟩ := (isMainArmLabel_def J _).mp hm
      rw [hall u (Or.inl huU)] at hms
      have hbr := (branchRoot_armTarget J hs').trans hms
      exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs').1
        (J.armTargets_subset hs').2 (hbr ▸ hv₀)).1.2 hs'
    have hsR : J.graph.dist J.root s ≤ R := hR_all s (J.ordVerts_subset hs_ord)
    have hC_sum := boundC_pred_add_two_mul (show 1 ≤ J.graph.dist J.root u by omega) hzR
    have hI_sum := boundC_pred_add_one (show 1 ≤ J.graph.dist J.root u by omega) hzR
    cases isH
    · have hr1 : rule = false := subU_ruleFor_false J U
      have hp_I : p.length ≤ boundI R (J.graph.dist J.root u) := by
        rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
        · have hs1 := subUZeroAtts_dist hs0; omega
        · have harml : subUArmLen J rule s = J.graph.dist J.root s - 1 := by
            rw [hr1, subUArmLen_false]
          rw [harml] at hrl; have hs2 := subUPosAtts_dist hsP; omega
      exact ⟨p, hp_p, hp_fo, hp_I.trans (boundI_le_boundC (by omega) hzR), fun _ ↦ hp_I⟩
    · have hp_C : p.length ≤ boundC R (J.graph.dist J.root u) := by
        rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
        · have hs1 := subUZeroAtts_dist hs0; omega
        · have h1le := one_le_subUArmLen J rule hsP; omega
      refine ⟨p, hp_p, hp_fo, hp_C, fun hc ↦ ?_⟩
      exfalso; rcases hc with hpos | ⟨hf, -⟩
      · exact hnpos hpos
      · exact Bool.noConfusion hf
  · obtain ⟨qU, hqU, hlenU⟩ := (ih hU rule u huJC).2
    have hqU_bd : qU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) := le_trans hlenU hC_mono
    have hqd := (candValid_def JC (rootedOrient true JC) (R - 1) 0 u qU).mp hqU
    have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((rootedOrient true JC).reverse.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((rootedOrient true JC).reverse.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [← subU_compOrient_of_blue J (rootedOrient true JC) hblue] at h
      exact hagree he heJ heC hl h
    have hqU_rev_fo : qU.reverse.FollowsOrientation (rootedOrient true JC).reverse :=
      (Graph.Walk.followsOrientation_reverse qU).mpr hqd.2.1
    obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := hrestore_in _ hagree' qU.reverse
      ((Graph.Walk.isPath_reverse qU).mpr hqd.1) hqU_rev_fo
    rw [Graph.Walk.length_reverse] at hcase
    have hs_subA : s ∈ V(subA J) := subUAtts_mem_subA hsA
    have hs_ord : s ∈ J.ordVerts := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
    have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.2.1
      ((mem_ordVerts_iff J).mp hs_ord).2.1
    obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
      (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
      rJ hrJ_fo hrJ_ord
    have hC_sum := boundC_pred_add_two_mul (show 1 ≤ J.graph.dist J.root u by omega) hzR
    have hp_C : p.length ≤ boundC R (J.graph.dist J.root u) := by
      rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
      · have hs1 := subUZeroAtts_dist hs0; omega
      · have h1le := one_le_subUArmLen J rule hsP; have hs2 := subUPosAtts_dist hsP; omega
    refine ⟨p, hp_p, hp_fo, hp_C, fun hc ↦ ?_⟩
    have hbu := ((isBlueComp_def J U).mp hblue u (Or.inl huU)).1
    exfalso; rcases hc with hpos | ⟨-, ho⟩
    · exact isRedLabel_disjoint_isBlueLabel J ⟨(isRedLabel_def J _).mpr
        (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)), hbu⟩
    · exact isRedLabel_disjoint_isBlueLabel J
        ⟨(isRedLabel_def J _).mpr (Or.inr ho), hbu⟩

private lemma case3_return_subU (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {isH : Bool} {R : ℕ} (hR : J.graph.ecc J.root ≤ R)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J))
    (ih : ∀ {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
      (rule2 : Bool),
      let JC := subUChild J hconn htwo hU rule2
      ∀ x ∈ JC.ordVerts,
        (∃ p : JC.graph.Walk JC.root x, p.IsPath ∧
          p.FollowsOrientation (rootedOrient true JC) ∧
          p.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) ∧
        (∃ q : JC.graph.Walk x JC.root,
          CandValid JC (rootedOrient true JC) (R - 1) 0 x q ∧
          q.length ≤ boundC (R - 1) (JC.graph.dist JC.root x) ∧
          (HasPosGeodesic JC x → q.length ≤ boundI (R - 1) (JC.graph.dist JC.root x)))) :
    let oJ := rootedOrient isH J
    let z := J.graph.dist J.root u
    ∃ q : J.graph.Walk u J.root, CandValid J oJ R 0 u q ∧ q.length ≤ boundC R z ∧
      ((HasPosGeodesic J u ∨ isBlueLabel J (branchRoot J u)) → q.length ≤ boundI R z) ∧
      ((isOtherRedLabel J (branchRoot J u) ∨ isBlueLabel J (branchRoot J u)) →
        IsZeroReturn J oJ q) := by
  dsimp only
  have : Finite V(J.graph) := J.finite_verts
  have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
    (J.connected.dist_le_ecc J.root_mem hv).trans hR
  have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
    simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, hnotA]
  let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
  let U := C.1; have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := C.2
  have huU : u ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self huD
  let rule := subU_ruleFor isH J U
  let JC := subUChild J hconn htwo hU rule
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl huU
  have hz2 : 2 ≤ J.graph.dist J.root u := subU_notMem_subA_depth_two J hconn htwo hu hnotA
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  have hR2 : 2 ≤ R := hz2.trans hzR
  have hz' : JC.graph.dist JC.root u ≤ J.graph.dist J.root u - 1 :=
    (subUChild_dist_le J hconn htwo hU rule (Or.inl huU)).1
  have hC_mono : boundC (R - 1) (JC.graph.dist JC.root u) ≤
      boundC (R - 1) (J.graph.dist J.root u - 1) :=
    boundC_mono_right hz' (by omega)
  have hrestA : (rootedOrient isH J).restrict (subA_le J) = subA_orient J := by
    rw [rootedOrient_case3 isH J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  have hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      (((subU_compOrient J U (rootedOrient true JC)).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       ((subU_compOrient J U (rootedOrient true JC)).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
       ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
    intro e he heJ heC a b hl h
    rw [rootedOrient_case3 isH J hconn htwo]
    exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor isH J) (subA_orient J) _
      hU he heJ heC hl).mpr h
  have hglue_zero : ∀ {s : α ⊕ ℕ} (hsA : s ∈ subUAtts J U) (rJ : J.graph.Walk u s),
      rJ.FollowsOrientation (rootedOrient isH J) → (∀ w ∈ rJ.support, w ∈ J.ordVerts) →
      ¬ isMainArmLabel J (branchRoot J s) →
      ∃ q : J.graph.Walk u J.root, IsZeroReturn J (rootedOrient isH J) q ∧
        q.length ≤ rJ.length + (subAFixedReturn J (subUAtts_mem_subA hsA)).length := by
    intro s hsA rJ hrJ_fo hrJ_ord hnm
    have hs_subA := subUAtts_mem_subA hsA
    have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
    have hs_ntar : s ∉ J.armTargets := fun htar ↦
      hnm ((isMainArmLabel_def J _).mpr ⟨s, htar, (branchRoot_armTarget J htar).symm⟩)
    obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
      subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord hs_ntar
    obtain ⟨h₀J, w, -, hpath, hfo, hlen, hw_ord⟩ :=
      subUChild_glue_zero_return J hrestA rJ hrJ_fo hrJ_ord h₀ rA
        (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
    exact ⟨w.append h₀J.toWalk,
      (isZeroReturn_def J (rootedOrient isH J) (w.append h₀J.toWalk)).mpr
        ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩,
      by simpa [hpr] using hlen⟩
  rcases subU_comp_color_cases J hconn htwo hU with hmain | hother | hblue
  · have hnb : ¬ isBlueComp J U := fun hb ↦ isMainArmComp_not_isBlueComp J hU hmain hb
    have hno : ¬ isOtherRedComp J U := fun ho ↦ isMainArmComp_not_isOtherRedComp J hU hmain ho
    have hr1 : rule = false := by
      dsimp only [rule]; rw [Bool.eq_false_iff, ne_eq, subU_ruleFor_true_iff]
      exact fun h ↦ hno h.2
    obtain ⟨qU, hqU, hlenU, -⟩ := (ih hU rule u huJC).2
    have hqU_bd : qU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) := le_trans hlenU hC_mono
    have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
      exact hagree he heJ heC hl h
    have hmain_disj : ¬ (isOtherRedLabel J (branchRoot J u) ∨ isBlueLabel J (branchRoot J u)) := by
      rintro (ho | hb)
      · obtain ⟨s', hs', hms'⟩ := (isMainArmLabel_def J _).mp (hmain u (Or.inl huU))
        exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs').1
          (J.armTargets_subset hs').2 ((branchRoot_armTarget J hs').trans hms' ▸ ho)).1.2 hs'
      · exact isRedLabel_disjoint_isBlueLabel J
          ⟨(isRedLabel_def J _).mpr (Or.inl (hmain u (Or.inl huU))), hb⟩
    rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient isH J)
        (rootedOrient true JC) hagree' huU hqU with
      ⟨s, hs0, rJ, hrJ_p, hrJ_fo, hrJ_ord, hrJ_len⟩ |
      ⟨s, hsP, rJ, hrJ_p, hrJ_fo, hrJ_ord, hrJ_len, hI_U, hW_U, -⟩
    · obtain ⟨hsT, -⟩ := subUZeroAtts_redMain_armTargets J hconn htwo hU hmain hs0
      have hsec_fo : (J.secArm s hsT).reverse.FollowsOrientation (rootedOrient isH J) := by
        have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA
          (subA_orient_arms J hsT).2
        have h2 : (((J.secArm s hsT).reverse.transfer (subA_le J) fun e he ↦
            subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hsT, Or.inr
              (List.mem_reverse.mp (Graph.Walk.edges_reverse (J.secArm s hsT) ▸ he))⟩)).mapLe
            (subA_le J)) = (J.secArm s hsT).reverse := mapLe_transfer ..
        exact h2 ▸ h1
      obtain ⟨hqp, hqfo, hqlen⟩ :=
        subUChild_glue_return_arm J hsT rJ hrJ_p hrJ_fo hrJ_ord (Or.inr rfl) hsec_fo
      have hs1 := subUZeroAtts_dist hs0
      have hq_I : (rJ.append (J.secArm s hsT).reverse).length ≤
          boundI R (J.graph.dist J.root u) := by
        have := (boundC_sub_eq hz2 hzR).1; omega
      have hq_W : (rJ.append (J.secArm s hsT).reverse).length ≤
          boundW R (J.graph.dist J.root s) := by
        have hA_bd : qU.length ≤ boundA (R - 1) :=
          hqU_bd.trans (boundC_le_boundA (by omega))
        have hWA := (boundA_pred_add_one (show 1 ≤ R by omega)).symm
        have hW_eq : boundW R (J.graph.dist J.root s) = boundW R 1 := by rw [hs1]
        omega
      have hq_F : ((rJ.append (J.secArm s hsT).reverse).length : ℤ) ≤ (boundF R : ℤ) - 0 := by
        have := hq_W; rw [hs1, boundW_one (show 1 ≤ R by omega)] at this; omega
      have hpos_r : IsPosReturn J (rootedOrient isH J) (rJ.append (J.secArm s hsT).reverse) s :=
        (isPosReturn_def J (rootedOrient isH J) _ s).mpr
          ⟨hqp, hqfo, hsT, rJ, Or.inr rfl, hrJ_p, hrJ_ord⟩
      exact ⟨rJ.append (J.secArm s hsT).reverse,
        (candValid_def J (rootedOrient isH J) R 0 u _).mpr
          ⟨hqp, hqfo, Or.inr ⟨s, hpos_r, hq_I, hq_W, hq_F⟩⟩,
        hq_I.trans (boundI_le_boundC (by omega) hzR), fun _ ↦ hq_I, fun h ↦ (hmain_disj h).elim⟩
    · have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hsP))
      have hw2 := subUPosAtts_dist hsP
      have hwR := hR_all s (J.ordVerts_subset hs_ord)
      have huJC_pos : 1 ≤ JC.graph.dist JC.root u :=
        (JC.connected.reachable JC.root_mem (JC.ordVerts_subset huJC)).pos_dist_of_ne
          (Ne.symm ((mem_ordVerts_iff JC).mp huJC).2.1)
      have hI_mono : boundI (R - 1) (JC.graph.dist JC.root u) ≤
          boundI (R - 1) (J.graph.dist J.root u - 1) :=
        boundI_mono_right huJC_pos hz' (by omega)
      have hI_U' : qU.length ≤ boundI (R - 1) (J.graph.dist J.root u - 1) := le_trans hI_U hI_mono
      have harml : subUArmLen J rule s = J.graph.dist J.root s - 1 := by
        rw [hr1, subUArmLen_false]
      rw [harml] at hrJ_len
      by_cases htar : s ∈ J.armTargets
      · have hsec_fo : (J.secArm s htar).reverse.FollowsOrientation (rootedOrient isH J) := by
          have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA
            (subA_orient_arms J htar).2
          have h2 : (((J.secArm s htar).reverse.transfer (subA_le J) fun e he ↦
              subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, htar, Or.inr
                (List.mem_reverse.mp (Graph.Walk.edges_reverse (J.secArm s htar) ▸ he))⟩)).mapLe
              (subA_le J)) = (J.secArm s htar).reverse := mapLe_transfer ..
          exact h2 ▸ h1
        obtain ⟨hqp, hqfo, hqlen⟩ :=
          subUChild_glue_return_arm J htar rJ hrJ_p hrJ_fo hrJ_ord (Or.inr rfl) hsec_fo
        have hdC : JC.graph.dist JC.root s = J.graph.dist J.root s - 1 :=
          (subUChild_dist_le J hconn htwo hU rule (Or.inr hsP)).2 hr1
        have hW_U' : qU.length ≤ boundW (R - 1) (J.graph.dist J.root s - 1) := hdC ▸ hW_U
        have hq_I : (rJ.append (J.secArm s htar).reverse).length ≤
            boundI R (J.graph.dist J.root u) := by
          have := (boundC_sub_eq hz2 hzR).2.2.1; omega
        have hq_W : (rJ.append (J.secArm s htar).reverse).length ≤
            boundW R (J.graph.dist J.root s) := by
          have := boundW_pred_add_one hw2 hwR; omega
        have hq_F : ((rJ.append (J.secArm s htar).reverse).length : ℤ) ≤ (boundF R : ℤ) - 0 := by
          have hW2 := boundW_anti_right (R := R) hw2
          have hWF := boundW_two_le_boundF hR2
          omega
        have hpos_r : IsPosReturn J (rootedOrient isH J) (rJ.append (J.secArm s htar).reverse) s :=
          (isPosReturn_def J (rootedOrient isH J) _ s).mpr
            ⟨hqp, hqfo, htar, rJ, Or.inr rfl, hrJ_p, hrJ_ord⟩
        exact ⟨rJ.append (J.secArm s htar).reverse,
          (candValid_def J (rootedOrient isH J) R 0 u _).mpr
            ⟨hqp, hqfo, Or.inr ⟨s, hpos_r, hq_I, hq_W, hq_F⟩⟩,
          hq_I.trans (boundI_le_boundC (by omega) hzR), fun _ ↦ hq_I, fun h ↦ (hmain_disj h).elim⟩
      · have hs_subA := subUAtts_mem_subA (subUPosAtts_mem_att hsP)
        obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
          subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord htar
        obtain ⟨h₀J, w, -, hpath, hfo, hlen, hw_ord⟩ :=
          subUChild_glue_zero_return J hrestA rJ hrJ_fo hrJ_ord h₀ rA
            (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
        have hA_len := (subAFixedReturn_length_le J hs_subA hR_all).2.2.1
          ((mem_ordVerts_iff J).mp hs_ord).2.1
        have hq_I : (w.append h₀J.toWalk).length ≤ boundI R (J.graph.dist J.root u) := by
          have := (boundC_sub_eq hz2 hzR).2.2.2
          rw [← hpr] at hlen; omega
        have hzero : IsZeroReturn J (rootedOrient isH J) (w.append h₀J.toWalk) :=
          (isZeroReturn_def J (rootedOrient isH J) _).mpr
            ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩
        exact ⟨w.append h₀J.toWalk,
          (candValid_def J (rootedOrient isH J) R 0 u _).mpr ⟨hpath, hfo, Or.inl hzero⟩,
          hq_I.trans (boundI_le_boundC (by omega) hzR), fun _ ↦ hq_I, fun h ↦ (hmain_disj h).elim⟩
  · have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU hother hb
    obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp hother
    obtain ⟨qU, hqU, hlenU, -⟩ := (ih hU rule u huJC).2
    have hqU_bd : qU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) := le_trans hlenU hC_mono
    have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
      exact hagree he heJ heC hl h
    have hdisj : ¬ (HasPosGeodesic J u ∨ isBlueLabel J (branchRoot J u)) := by
      rintro (hpos | hbl)
      · obtain ⟨s', hs', hms'⟩ := (isMainArmLabel_def J _).mp
          ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)
        rw [hall u (Or.inl huU)] at hms'
        exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs').1
          (J.armTargets_subset hs').2 ((branchRoot_armTarget J hs').trans hms' ▸ hv₀)).1.2 hs'
      · exact isRedLabel_disjoint_isBlueLabel J
          ⟨(isRedLabel_def J _).mpr (Or.inr (hall u (Or.inl huU) ▸ hv₀)), hbl⟩
    have hglue_att : ∀ {s : α ⊕ ℕ} (hsA : s ∈ subUAtts J U) (rJ : J.graph.Walk u s),
        rJ.FollowsOrientation (rootedOrient isH J) → (∀ w ∈ rJ.support, w ∈ J.ordVerts) →
        ∃ q : J.graph.Walk u J.root, IsZeroReturn J (rootedOrient isH J) q ∧
          q.length ≤ rJ.length + (subAFixedReturn J (subUAtts_mem_subA hsA)).length :=
      fun hsA rJ hrJ_fo hrJ_ord ↦ hglue_zero hsA rJ hrJ_fo hrJ_ord fun hm ↦ by
        obtain ⟨s', hs', hms'⟩ := (isMainArmLabel_def J _).mp hm
        rw [hall _ (Or.inr hsA)] at hms'
        exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs').1
          (J.armTargets_subset hs').2 ((branchRoot_armTarget J hs').trans hms' ▸ hv₀)).1.2 hs'
    rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient isH J)
        (rootedOrient true JC) hagree' huU hqU with
      ⟨s, hs0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
      ⟨s, hsP, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, -⟩
    · obtain ⟨q, hzq, hql⟩ := hglue_att (subUZeroAtts_mem_att hs0) rJ hrJ_fo hrJ_ord
      have hzd := (isZeroReturn_def J (rootedOrient isH J) q).mp hzq
      have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUZeroAtts_mem_att hs0))
      have hA_len := (subAFixedReturn_length_le J (subUAtts_mem_subA (subUZeroAtts_mem_att hs0))
        hR_all).2.2.1 ((mem_ordVerts_iff J).mp hs_ord).2.1
      have hs1 := subUZeroAtts_dist hs0
      have hq_C : q.length ≤ boundC R (J.graph.dist J.root u) := by
        have := (boundC_sub_eq hz2 hzR).2.1; omega
      exact ⟨q, (candValid_def J (rootedOrient isH J) R 0 u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hzq⟩,
        hq_C, fun h ↦ (hdisj h).elim, fun _ ↦ hzq⟩
    · obtain ⟨q, hzq, hql⟩ := hglue_att (subUPosAtts_mem_att hsP) rJ hrJ_fo hrJ_ord
      have hzd := (isZeroReturn_def J (rootedOrient isH J) q).mp hzq
      have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hsP))
      have hA_len := (subAFixedReturn_length_le J (subUAtts_mem_subA (subUPosAtts_mem_att hsP))
        hR_all).2.2.1 ((mem_ordVerts_iff J).mp hs_ord).2.1
      have hw2 := subUPosAtts_dist hsP
      have h1le := one_le_subUArmLen J rule hsP
      have hq_C : q.length ≤ boundC R (J.graph.dist J.root u) := by
        have := (boundC_sub_eq hz2 hzR).2.1; omega
      exact ⟨q, (candValid_def J (rootedOrient isH J) R 0 u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hzq⟩,
        hq_C, fun h ↦ (hdisj h).elim, fun _ ↦ hzq⟩
  · have hno : ¬ isOtherRedComp J U := fun ho ↦ isOtherRedComp_not_isBlueComp J hU ho hblue
    have hr1 : rule = false := by
      dsimp only [rule]; rw [Bool.eq_false_iff, ne_eq, subU_ruleFor_true_iff]
      exact fun h ↦ hno h.2
    obtain ⟨pU, hpU, hfoU, hlenU⟩ := (ih hU rule u huJC).1
    have hpU_bd : pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) := le_trans hlenU hC_mono
    have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((rootedOrient true JC).reverse.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((rootedOrient true JC).reverse.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [← subU_compOrient_of_blue J (rootedOrient true JC) hblue] at h
      exact hagree he heJ heC hl h
    have hpU_rev_fo : pU.reverse.FollowsOrientation (rootedOrient true JC).reverse :=
      (Graph.Walk.followsOrientation_reverse pU).mpr hfoU
    obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := subUChild_restore_return J hconn htwo hU rule
      (rootedOrient isH J) (rootedOrient true JC).reverse hagree' huU
      ((Graph.Walk.isPath_reverse pU).mpr hpU) hpU_rev_fo
    rw [Graph.Walk.length_reverse] at hcase
    have hbs := ((isBlueComp_def J U).mp hblue s (Or.inr hsA)).1
    have hnm_s : ¬ isMainArmLabel J (branchRoot J s) := fun hm ↦
      isRedLabel_disjoint_isBlueLabel J ⟨(isRedLabel_def J _).mpr (Or.inl hm), hbs⟩
    obtain ⟨q, hzq, hql⟩ := hglue_zero hsA rJ hrJ_fo hrJ_ord hnm_s
    have hzd := (isZeroReturn_def J (rootedOrient isH J) q).mp hzq
    have hA_len := (subAFixedReturn_length_le J (subUAtts_mem_subA hsA) hR_all).2.1 (Or.inl hbs)
    have hq_I : q.length ≤ boundI R (J.graph.dist J.root u) := by
      have := (boundC_sub_eq hz2 hzR).1
      rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
      · have hs1 := subUZeroAtts_dist hs0; omega
      · have harml : subUArmLen J rule s = J.graph.dist J.root s - 1 := by
          rw [hr1, subUArmLen_false]
        rw [harml] at hrl; have hs2 := subUPosAtts_dist hsP; omega
    exact ⟨q, (candValid_def J (rootedOrient isH J) R 0 u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hzq⟩,
      hq_I.trans (boundI_le_boundC (by omega) hzR), fun _ ↦ hq_I, fun _ ↦ hzq⟩

/-- Full specification of `rootedOrient isH J` (`𝒞` for `false`, `ℋ` for `true`) whenever
`J.graph.ecc J.root ≤ R` (`new.tex`, Lemma 3.3). -/
theorem rootedOrient_spec (isH : Bool) (J : ArmedRootedGraph α β) {R : ℕ}
    (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let oJ := rootedOrient isH J
    let z := J.graph.dist J.root u
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation oJ ∧ p.length ≤ boundC R z ∧
      (HasPosGeodesic J u → p.length ≤ boundI R z)) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J oJ R 0 u q ∧ q.length ≤ boundC R z ∧
      (HasPosGeodesic J u → q.length ≤ boundI R z)) := by
  induction J using rooted_measure_induction generalizing isH R u with
  | h J ih =>
    dsimp only
    have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
      (J.connected.dist_le_ecc J.root_mem hv).trans hR
    have hne : (rootNeighbors J).Nonempty := exists_mem_rootNeighbors_of_ordVert hu
    by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
    · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
      · obtain ⟨e₁, e₂, h₁, h₂, hne', harm, heq⟩ := rootedOrient_case2 isH J hconn hv huniq
        have hR1 : 1 ≤ R := (ord_pos_dist hu).trans (hR_all u (J.ordVerts_subset hu))
        by_cases huv : u = v
        · subst huv
          have hd1 : J.graph.dist J.root u = 1 := dist_eq_one_of_mem_rootNeighbors J hv
          have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne'
            (rootedOrient true (case2Child J hconn hv huniq))
          have hp_p : h₁.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₁).mpr h₁.ne
          have hq_p : h₂.symm.toWalk.IsPath :=
            (Graph.IsLink.isPath_toWalk_iff h₂.symm).mpr h₂.symm.ne
          have hp_C : h₁.toWalk.length ≤ boundC R (J.graph.dist J.root u) := by
            rw [Graph.IsLink.length_toWalk, hd1, boundC_one]; omega
          have hp_I : h₁.toWalk.length ≤ boundI R (J.graph.dist J.root u) := by
            rw [Graph.IsLink.length_toWalk, hd1, boundI_one]
          have hq_C : h₂.symm.toWalk.length ≤ boundC R (J.graph.dist J.root u) := by
            rw [Graph.IsLink.length_toWalk, hd1, boundC_one]; omega
          have hq_I : h₂.symm.toWalk.length ≤ boundI R (J.graph.dist J.root u) := by
            rw [Graph.IsLink.length_toWalk, hd1, boundI_one]
          have hq_W : h₂.symm.toWalk.length ≤ boundW R (J.graph.dist J.root u) := by
            rw [Graph.IsLink.length_toWalk, hd1, boundW_one hR1]
            simp only [boundF_def]; nlinarith
          have hq_F : (h₂.symm.toWalk.length : ℤ) ≤ (boundF R : ℤ) - 0 := by
            rw [Graph.IsLink.length_toWalk]; simp only [boundF_def]
            zify [show R ≤ R * R by nlinarith]; nlinarith
          have hq_cand : CandValid J (rootedOrient isH J) R 0 u h₂.symm.toWalk := by
            rw [heq, candValid_def]; refine ⟨hq_p, hlks.2, ?_⟩
            by_cases htar : u ∈ J.armTargets
            · right
              have hsec_rev : h₂.symm.toWalk = Graph.Walk.nil.append (J.secArm u htar).reverse := by
                rw [(harm htar).2, Graph.IsLink.reverse_toWalk, Graph.Walk.nil_append]
              have hpos := (isPosReturn_def J _ h₂.symm.toWalk u).mpr
                ⟨hq_p, hlks.2, htar, .nil, Or.inr hsec_rev, by simp, fun z hz ↦ by
                  simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
              exact ⟨u, hpos, hq_I, hq_W, hq_F⟩
            · left
              have he_ord : e₂ ∈ J.ordEdges := (mem_ordEdges_iff J).mpr ⟨h₂.edge_mem, fun hm ↦ by
                obtain ⟨s, hs, _⟩ := (mem_armEdges_iff J).mp hm
                exact htar ((case2_no_armInteriors_mem J hv huniq hs) ▸ hs)⟩
              obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl he_ord
              exact (isZeroReturn_def J _ h₂.symm.toWalk).mpr
                ⟨hq_p, hlks.2, e₀, u, h₂.symm, .nil, (Graph.Walk.nil_append _).symm, hu,
                  fun z hz ↦ by
                    simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
          exact ⟨⟨h₁.toWalk, hp_p, heq ▸ hlks.1, hp_C, fun _ ↦ hp_I⟩,
            ⟨h₂.symm.toWalk, hq_cand, hq_C, fun _ ↦ hq_I⟩⟩
        · have huC : u ∈ (case2Child J hconn hv huniq).ordVerts := by
            rw [mem_ordVerts_iff, case2Child_graph, case2Child_root, Graph.vertexSet_deleteVerts,
              case2Child_armInteriors_empty]
            exact ⟨⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩, huv, notMem_empty u⟩
          have heccC : (case2Child J hconn hv huniq).graph.ecc
              (case2Child J hconn hv huniq).root ≤ R - 1 := by
            rw [case2Child_root]; have := case2Child_ecc_add_one J hconn hv huniq; omega
          obtain ⟨⟨pC, hpC, hfoC, hlenC, -⟩, ⟨qC, hqC_v, hlenqC, -⟩⟩ :=
            ih (case2Child J hconn hv huniq) (case2Child_rootedMeasure_lt J hconn hv huniq)
              true heccC huC
          have hqCd := (candValid_def _ _ _ _ _ qC).mp hqC_v
          have hdC : (case2Child J hconn hv huniq).graph.dist (case2Child J hconn hv huniq).root u =
              J.graph.dist J.root u - 1 := by
            rw [case2Child_root]
            have := case2Child_dist J hconn hv huniq (by
              rw [case2Child_graph, Graph.vertexSet_deleteVerts]
              exact ⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩)
            omega
          rw [hdC] at hlenC hlenqC
          have hz_pos := ord_pos_dist hu
          have hzR := hR_all u (J.ordVerts_subset hu)
          have hpA : (pC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
            have := hlenC.trans (boundC_le_boundA (by omega)); omega
          have hqA : (qC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
            have := hlenqC.trans (boundC_le_boundA (by omega)); omega
          obtain ⟨hp, hfo_p, -, hI_p, -⟩ := case2_restore_input J hconn hv huniq h₁ h₂ hne'
            (rootedOrient true (case2Child J hconn hv huniq)) u hu pC hpC hfoC hlenC hpA hR1 hzR
          obtain ⟨hq_c, -, hI_q, -⟩ := case2_restore_return J hconn hv huniq h₁ h₂ hne' harm
            (rootedOrient true (case2Child J hconn hv huniq)) u hu qC hqCd.1 hqCd.2.1 hlenqC hqA
            hR1 hzR
          exact ⟨⟨_, hp, heq ▸ hfo_p, hI_p.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hI_p⟩,
            ⟨_, heq ▸ hq_c, hI_q.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hI_q⟩⟩
      · have hrestA : (rootedOrient isH J).restrict (subA_le J) = subA_orient J := by
          rw [rootedOrient_case3 isH J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
        by_cases huA : u ∈ V(subA J)
        · let p := (subAFixedInput J huA).mapLe (subA_le J)
          have hplen : p.length = (subAFixedInput J huA).length := Graph.Walk.length_mapLe ..
          have hp_spec := subAFixedInput_length_le J huA hR_all
          have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
              p.FollowsOrientation (rootedOrient isH J) ∧
              p.length ≤ boundC R (J.graph.dist J.root u) ∧
              (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) :=
            ⟨p, (Graph.Walk.isPath_mapLe ..).mpr (subAFixedInput_isPath J huA),
              followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                (subAFixedInput_followsOrientation J huA), hplen ▸ hp_spec.2.2.2.1,
              fun hpos ↦ hplen ▸ hp_spec.2.2.2.2 (Or.inl ((isRedLabel_def J _).mpr (Or.inl
                ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos))))⟩
          obtain ⟨hq_cand, hq_C, hq_I⟩ := candValid_of_subA_return J hrestA hR_all hu huA
          have hq_ret : ∃ q : J.graph.Walk u J.root,
              CandValid J (rootedOrient isH J) R 0 u q ∧
              q.length ≤ boundC R (J.graph.dist J.root u) ∧
              (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u)) := by
            refine ⟨_, hq_cand, hq_C, fun hpos ↦ hq_I ?_⟩
            by_cases htar : u ∈ J.armTargets
            · exact Or.inr (Or.inl htar)
            · exact Or.inr (Or.inr (subAFixedReturn_isMainArm_not_armTarget_ge_two J hu htar
                ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)))
          exact ⟨hp_in, hq_ret⟩
        · have ih_in : ∀ {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
              (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) (rule2 : Bool),
              let JC := subUChild J hconn htwo hU rule2
              ∀ x ∈ JC.ordVerts,
                (∃ p : JC.graph.Walk JC.root x, p.IsPath ∧
                  p.FollowsOrientation (rootedOrient true JC) ∧
                  p.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) ∧
                (∃ q : JC.graph.Walk x JC.root,
                  CandValid JC (rootedOrient true JC) (R - 1) 0 x q ∧
                  q.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) := fun {U} hU rule2 x hx ↦ by
            have hecc : (subUChild J hconn htwo hU rule2).graph.ecc
                (subUChild J hconn htwo hU rule2).root ≤ R - 1 := by
              have := subUChild_ecc_add_one_le J hconn htwo hU rule2; omega
            have hrec := ih _ (subUChild_rootedMeasure_lt J hconn htwo hU rule2) true hecc hx
            exact ⟨⟨hrec.1.choose, hrec.1.choose_spec.1, hrec.1.choose_spec.2.1,
                hrec.1.choose_spec.2.2.1⟩,
              ⟨hrec.2.choose, hrec.2.choose_spec.1, hrec.2.choose_spec.2.1⟩⟩
          have ih_ret : ∀ {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
              (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) (rule2 : Bool),
              let JC := subUChild J hconn htwo hU rule2
              ∀ x ∈ JC.ordVerts,
                (∃ p : JC.graph.Walk JC.root x, p.IsPath ∧
                  p.FollowsOrientation (rootedOrient true JC) ∧
                  p.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) ∧
                (∃ q : JC.graph.Walk x JC.root,
                  CandValid JC (rootedOrient true JC) (R - 1) 0 x q ∧
                  q.length ≤ boundC (R - 1) (JC.graph.dist JC.root x) ∧
                  (HasPosGeodesic JC x → q.length ≤ boundI (R - 1) (JC.graph.dist JC.root x))) :=
            fun {U} hU rule2 x hx ↦ by
              have hecc : (subUChild J hconn htwo hU rule2).graph.ecc
                  (subUChild J hconn htwo hU rule2).root ≤ R - 1 := by
                have := subUChild_ecc_add_one_le J hconn htwo hU rule2; omega
              have hrec := ih _ (subUChild_rootedMeasure_lt J hconn htwo hU rule2) true hecc hx
              exact ⟨⟨hrec.1.choose, hrec.1.choose_spec.1, hrec.1.choose_spec.2.1,
                  hrec.1.choose_spec.2.2.1⟩, hrec.2⟩
          obtain ⟨p, hp_p, hp_fo, hp_C, hp_I⟩ := case3_input_subU J hconn htwo hR hu huA ih_in
          obtain ⟨q, hq_c, hq_C, hq_I, -⟩ := case3_return_subU J hconn htwo hR hu huA ih_ret
          exact ⟨⟨p, hp_p, hp_fo, hp_C, fun h ↦ hp_I (Or.inl h)⟩,
            ⟨q, hq_c, hq_C, fun h ↦ hq_I (Or.inl h)⟩⟩
    · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
      let C := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      let K := C.1; have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := C.2
      have huK : u ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self huD
      have huC : u ∈ (case1Child J hK).ordVerts := (case1Child_ordVerts J hK) ▸ ⟨hu, huK⟩
      have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
        rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
      obtain ⟨⟨pK, hpK, hfoK, hC_pK, hI_pK⟩, ⟨qK, hqK_c, hC_qK, hI_qK⟩⟩ :=
        ih (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK) isH heccK huC
      have hrest : (rootedOrient isH J).restrict (case1Child_le J hK) =
          rootedOrient isH (case1Child J hK) := by
        rw [rootedOrient_case1 isH J hne hconn]; exact case1_glueOrientation_restrict ..
      have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root u = J.graph.dist J.root u :=
        by rw [case1Child_root, case1Child_dist J hK (by
          rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
      have hpos_iff := case1_hasPosGeodesic_iff J hK huK
      refine ⟨⟨(pK.mapLe (case1Child_le J hK)).copy (case1Child_root J hK) rfl,
          (Graph.Walk.isPath_copy ..).mpr ((Graph.Walk.isPath_mapLe ..).mpr hpK),
          (followsOrientation_copy ..).mpr
            (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hfoK),
          by simpa [hd_eq] using hC_pK,
          fun hp ↦ by simpa [hd_eq] using hI_pK (hpos_iff.mpr hp)⟩,
        ⟨(qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK),
          case1_candValid_mapLe J hK hrest huK hqK_c,
          by simpa [hd_eq] using hC_qK,
          fun hp ↦ by simpa [hd_eq] using hI_qK (hpos_iff.mpr hp)⟩⟩

/-- Extra Case 2 conclusions: both input and return paths satisfy `boundI R z` unconditionally,
and the return is a `IsZeroReturn` when `v ∉ J.armTargets` (`new.tex`, Lemma 3.3 line 209). -/
theorem rootedOrient_case2_extra (isH : Bool) (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let oJ := rootedOrient isH J
    let z := J.graph.dist J.root u
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation oJ ∧
      p.length ≤ boundI R z) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J oJ R 0 u q ∧ q.length ≤ boundI R z ∧
      (v ∉ J.armTargets → IsZeroReturn J oJ q)) := by
  dsimp only
  obtain ⟨e₁, e₂, h₁, h₂, hne', harm, heq⟩ := rootedOrient_case2 isH J hconn hv huniq
  have hR_all : ∀ w ∈ V(J.graph), J.graph.dist J.root w ≤ R := fun w hw ↦
    (J.connected.dist_le_ecc J.root_mem hw).trans hR
  have hR1 : 1 ≤ R := (ord_pos_dist hu).trans (hR_all u (J.ordVerts_subset hu))
  by_cases huv : u = v
  · subst huv
    have hd1 : J.graph.dist J.root u = 1 := dist_eq_one_of_mem_rootNeighbors J hv
    have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne'
      (rootedOrient true (case2Child J hconn hv huniq))
    have hp_p : h₁.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₁).mpr h₁.ne
    have hq_p : h₂.symm.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₂.symm).mpr h₂.symm.ne
    have hp_I : h₁.toWalk.length ≤ boundI R (J.graph.dist J.root u) := by
      rw [Graph.IsLink.length_toWalk, hd1, boundI_one]
    have hq_I : h₂.symm.toWalk.length ≤ boundI R (J.graph.dist J.root u) := by
      rw [Graph.IsLink.length_toWalk, hd1, boundI_one]
    have hq_W : h₂.symm.toWalk.length ≤ boundW R (J.graph.dist J.root u) := by
      rw [Graph.IsLink.length_toWalk, hd1, boundW_one hR1]; simp only [boundF_def]; nlinarith
    have hq_F : (h₂.symm.toWalk.length : ℤ) ≤ (boundF R : ℤ) - 0 := by
      rw [Graph.IsLink.length_toWalk]; simp only [boundF_def]; zify [show R ≤ R * R by nlinarith]
      nlinarith
    by_cases htar : u ∈ J.armTargets
    · refine ⟨⟨h₁.toWalk, hp_p, heq ▸ hlks.1, hp_I⟩,
        ⟨h₂.symm.toWalk, ?_, hq_I, fun h ↦ (h htar).elim⟩⟩
      rw [heq, candValid_def]
      have hsec_rev : h₂.symm.toWalk = Graph.Walk.nil.append (J.secArm u htar).reverse := by
        rw [(harm htar).2, Graph.IsLink.reverse_toWalk, Graph.Walk.nil_append]
      have hpos := (isPosReturn_def J _ h₂.symm.toWalk u).mpr
        ⟨hq_p, hlks.2, htar, .nil, Or.inr hsec_rev, by simp, fun z hz ↦ by
          simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
      exact ⟨hq_p, hlks.2, Or.inr ⟨u, hpos, hq_I, hq_W, hq_F⟩⟩
    · have he_ord : e₂ ∈ J.ordEdges := (mem_ordEdges_iff J).mpr ⟨h₂.edge_mem, fun hm ↦ by
        obtain ⟨s, hs, _⟩ := (mem_armEdges_iff J).mp hm
        exact htar ((case2_no_armInteriors_mem J hv huniq hs) ▸ hs)⟩
      obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl he_ord
      have hzero : IsZeroReturn J (rootedOrient isH J) h₂.symm.toWalk :=
        (isZeroReturn_def J (rootedOrient isH J) _).mpr
          ⟨hq_p, heq ▸ hlks.2, e₀, u, h₂.symm, .nil, (Graph.Walk.nil_append _).symm, hu,
            fun z hz ↦ by
              simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
      exact ⟨⟨h₁.toWalk, hp_p, heq ▸ hlks.1, hp_I⟩,
        ⟨h₂.symm.toWalk, (candValid_def J _ R 0 u _).mpr ⟨hq_p, heq ▸ hlks.2, Or.inl hzero⟩,
          hq_I, fun _ ↦ hzero⟩⟩
  · have huC : u ∈ (case2Child J hconn hv huniq).ordVerts := by
      rw [mem_ordVerts_iff, case2Child_graph, case2Child_root, Graph.vertexSet_deleteVerts,
        case2Child_armInteriors_empty]
      exact ⟨⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩, huv, notMem_empty u⟩
    have heccC : (case2Child J hconn hv huniq).graph.ecc
        (case2Child J hconn hv huniq).root ≤ R - 1 := by
      rw [case2Child_root]; have := case2Child_ecc_add_one J hconn hv huniq; omega
    obtain ⟨⟨pC, hpC, hfoC, hlenC, -⟩, ⟨qC, hqC_v, hlenqC, -⟩⟩ :=
      rootedOrient_spec true (case2Child J hconn hv huniq) heccC huC
    have hqCd := (candValid_def _ _ _ _ _ qC).mp hqC_v
    have hdC : (case2Child J hconn hv huniq).graph.dist (case2Child J hconn hv huniq).root u =
        J.graph.dist J.root u - 1 := by
      rw [case2Child_root]
      have := case2Child_dist J hconn hv huniq (by
        rw [case2Child_graph, Graph.vertexSet_deleteVerts]
        exact ⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩)
      omega
    rw [hdC] at hlenC hlenqC
    have hzR := hR_all u (J.ordVerts_subset hu)
    have hpA : (pC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
      have := hlenC.trans (boundC_le_boundA (by omega)); omega
    have hqA : (qC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
      have := hlenqC.trans (boundC_le_boundA (by omega)); omega
    obtain ⟨hp, hfo_p, -, hI_p, -⟩ := case2_restore_input J hconn hv huniq h₁ h₂ hne'
      (rootedOrient true (case2Child J hconn hv huniq)) u hu pC hpC hfoC hlenC hpA hR1 hzR
    obtain ⟨hq_c, -, hI_q, -⟩ := case2_restore_return J hconn hv huniq h₁ h₂ hne' harm
      (rootedOrient true (case2Child J hconn hv huniq)) u hu qC hqCd.1 hqCd.2.1 hlenqC hqA
      hR1 hzR
    refine ⟨⟨_, hp, heq ▸ hfo_p, hI_p⟩, ⟨_, heq ▸ hq_c, hI_q, fun hntar ↦ ?_⟩⟩
    rcases ((candValid_def _ _ _ _ _ _).mp (heq ▸ hq_c)).2.2 with hzero | ⟨s, hs, _⟩
    · exact hzero
    · exfalso
      have hs' := (isPosReturn_def _ _ _ s).mp hs
      exact hntar ((case2_no_armInteriors_mem J hv huniq hs'.2.2.1) ▸ hs'.2.2.1)

/-- Extra Case 3 conclusions on `subA`, blue, and other-red ordinary vertices (`new.tex`, Lemma
3.3 lines 198–200). -/
theorem rootedOrient_case3_extra (isH : Bool) (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let oJ := rootedOrient isH J
    let z := J.graph.dist J.root u
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation oJ ∧ p.length ≤ boundC R z ∧
      ((HasPosGeodesic J u ∨ (isH = false ∧ isOtherRedLabel J (branchRoot J u)) ∨
        (u ∈ V(subA J) ∧ 2 ≤ z)) → p.length ≤ boundI R z)) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J oJ R 0 u q ∧ q.length ≤ boundC R z ∧
      ((HasPosGeodesic J u ∨ isBlueLabel J (branchRoot J u) ∨ (u ∈ V(subA J) ∧ 2 ≤ z)) →
        q.length ≤ boundI R z) ∧
      ((isOtherRedLabel J (branchRoot J u) ∨ isBlueLabel J (branchRoot J u)) →
        IsZeroReturn J oJ q)) := by
  dsimp only
  have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
    (J.connected.dist_le_ecc J.root_mem hv).trans hR
  have hrestA : (rootedOrient isH J).restrict (subA_le J) = subA_orient J := by
    rw [rootedOrient_case3 isH J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  by_cases huA : u ∈ V(subA J)
  · let p := (subAFixedInput J huA).mapLe (subA_le J)
    have hplen : p.length = (subAFixedInput J huA).length := Graph.Walk.length_mapLe ..
    have hp_spec := subAFixedInput_length_le J huA hR_all
    have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
        p.FollowsOrientation (rootedOrient isH J) ∧ p.length ≤ boundC R (J.graph.dist J.root u) ∧
        ((HasPosGeodesic J u ∨ (isH = false ∧ isOtherRedLabel J (branchRoot J u)) ∨
          (u ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root u)) →
          p.length ≤ boundI R (J.graph.dist J.root u)) := by
      refine ⟨p, (Graph.Walk.isPath_mapLe ..).mpr (subAFixedInput_isPath J huA),
        followsOrientation_mapLe_of_restrict (subA_le J) hrestA
          (subAFixedInput_followsOrientation J huA), hplen ▸ hp_spec.2.2.2.1, fun hc ↦ ?_⟩
      rw [hplen]; apply hp_spec.2.2.2.2
      rcases hc with hpos | ⟨_, ho⟩ | ⟨_, hz2⟩
      · exact Or.inl ((isRedLabel_def J _).mpr
          (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)))
      · exact Or.inl ((isRedLabel_def J _).mpr (Or.inr ho))
      · exact Or.inr hz2
    obtain ⟨hq_cand, hq_C, hq_I⟩ := candValid_of_subA_return J hrestA hR_all hu huA
    have hqcd := (candValid_def J (rootedOrient isH J) R 0 u _).mp hq_cand
    refine ⟨hp_in, ⟨_, hq_cand, hq_C, fun hc ↦ hq_I ?_, fun hc ↦ ?_⟩⟩
    · rcases hc with hpos | hb | ⟨_, hz2⟩
      · by_cases htar : u ∈ J.armTargets
        · exact Or.inr (Or.inl htar)
        · exact Or.inr (Or.inr (subAFixedReturn_isMainArm_not_armTarget_ge_two J hu htar
            ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)))
      · exact Or.inl hb
      · exact Or.inr (Or.inr hz2)
    · have hu_ntar : u ∉ J.armTargets := fun htar ↦ by
        have hmain : isMainArmLabel J (branchRoot J u) :=
          (isMainArmLabel_def J _).mpr ⟨u, htar, (branchRoot_armTarget J htar).symm⟩
        rcases hc with ho | hb
        · exact (isOtherRedLabel_ordVerts J (J.ordVerts_subset hu)
            ((mem_ordVerts_iff J).mp hu).2.1 ho).1.2 htar
        · exact isRedLabel_disjoint_isBlueLabel J ⟨(isRedLabel_def J _).mpr (Or.inl hmain), hb⟩
      obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
        subAFixedReturn_ordRootEdge_ordVerts J huA hu hu_ntar
      refine (isZeroReturn_def J (rootedOrient isH J) _).mpr
        ⟨hqcd.1, hqcd.2.1, e₀, y₀, h₀.mono (subA_le J), rA.mapLe (subA_le J), ?_,
          hy₀, fun z hz ↦ by rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hrA_ord z hz⟩
      apply Graph.Walk.ext_edges
      have he := congrArg Graph.Walk.edges hpr
      simp [Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, he]
  · have ih_in : ∀ {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
        (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) (rule2 : Bool),
        let JC := subUChild J hconn htwo hU rule2
        ∀ x ∈ JC.ordVerts,
          (∃ p : JC.graph.Walk JC.root x, p.IsPath ∧
            p.FollowsOrientation (rootedOrient true JC) ∧
            p.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) ∧
          (∃ q : JC.graph.Walk x JC.root,
            CandValid JC (rootedOrient true JC) (R - 1) 0 x q ∧
            q.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) := fun {U} hU rule2 x hx ↦ by
      have hecc : (subUChild J hconn htwo hU rule2).graph.ecc
          (subUChild J hconn htwo hU rule2).root ≤ R - 1 := by
        have := subUChild_ecc_add_one_le J hconn htwo hU rule2; omega
      have hrec := rootedOrient_spec true (subUChild J hconn htwo hU rule2) hecc hx
      exact ⟨⟨hrec.1.choose, hrec.1.choose_spec.1, hrec.1.choose_spec.2.1,
          hrec.1.choose_spec.2.2.1⟩,
        ⟨hrec.2.choose, hrec.2.choose_spec.1, hrec.2.choose_spec.2.1⟩⟩
    have ih_ret : ∀ {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
        (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) (rule2 : Bool),
        let JC := subUChild J hconn htwo hU rule2
        ∀ x ∈ JC.ordVerts,
          (∃ p : JC.graph.Walk JC.root x, p.IsPath ∧
            p.FollowsOrientation (rootedOrient true JC) ∧
            p.length ≤ boundC (R - 1) (JC.graph.dist JC.root x)) ∧
          (∃ q : JC.graph.Walk x JC.root,
            CandValid JC (rootedOrient true JC) (R - 1) 0 x q ∧
            q.length ≤ boundC (R - 1) (JC.graph.dist JC.root x) ∧
            (HasPosGeodesic JC x → q.length ≤ boundI (R - 1) (JC.graph.dist JC.root x))) :=
      fun {U} hU rule2 x hx ↦ by
        have hecc : (subUChild J hconn htwo hU rule2).graph.ecc
            (subUChild J hconn htwo hU rule2).root ≤ R - 1 := by
          have := subUChild_ecc_add_one_le J hconn htwo hU rule2; omega
        have hrec := rootedOrient_spec true (subUChild J hconn htwo hU rule2) hecc hx
        exact ⟨⟨hrec.1.choose, hrec.1.choose_spec.1, hrec.1.choose_spec.2.1,
            hrec.1.choose_spec.2.2.1⟩, hrec.2⟩
    obtain ⟨p, hp_p, hp_fo, hp_C, hp_I⟩ := case3_input_subU J hconn htwo hR hu huA ih_in
    obtain ⟨q, hq_c, hq_C, hq_I, hq_z⟩ := case3_return_subU J hconn htwo hR hu huA ih_ret
    exact ⟨⟨p, hp_p, hp_fo, hp_C, fun hc ↦
        hp_I (hc.imp id fun hc' ↦ hc'.elim id fun ⟨hmem, _⟩ ↦ (huA hmem).elim)⟩,
      ⟨q, hq_c, hq_C, fun hc ↦
        hq_I (hc.imp id fun hc' ↦ hc'.elim id fun ⟨hmem, _⟩ ↦ (huA hmem).elim), hq_z⟩⟩

end RootedOrientSpec
end Papers.arxiv_2610_09648

