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

public import Papers.arxiv_2610_09648.RootedOrientations
import Mathlib.Tactic.Zify

/-!
# Rooted Shortcut Return Lemmas (`arXiv:2610.09648`)

Formalizes Lemmas 3.4 and 3.6 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_09648.boundI_add_two_mul_sub_mono`: monotonicity of `I_R(z) + 2(k - z)` in
  permitted eccentricity and depth.
* `Papers.arxiv_2610_09648.lem_positive_root_path`: shortcut return bound `I_R(z) + 2σ` from a
  simple undirected root–`x` path of length `≤ z + σ` starting with a complete arm.
* `Papers.arxiv_2610_09648.lem_positive_attachment_path`: shortcut return bound
  `I_R(z) + 2 + 2(l - z)_+` from a simple real path of length `l` joining a positive arm target
  to `x`.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:positive-root-path}`, lines
  251–264, and `\label{lem:positive-attachment-path}`, lines 305–317).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section ShortcutHelpers
variable {α β : Type*}

private lemma followsOrientation_copy {γ δ : Type*} {G : Graph γ δ} {o : G.Orientation}
    {a a' b b' : γ} {w : G.Walk a b} (ha : a = a') (hb : b = b') :
    (w.copy ha hb).FollowsOrientation o ↔ w.FollowsOrientation o := by
  subst ha hb; simp

private lemma isPath_copy {γ δ : Type*} {G : Graph γ δ} {a a' b b' : γ} {w : G.Walk a b}
    (ha : a = a') (hb : b = b') : (w.copy ha hb).IsPath ↔ w.IsPath := by
  subst ha hb; simp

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
  | nil => simp [Graph.Walk.length_nil] at hpos
  | @cons _ w _ e hl _ => exact ⟨w, (mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩⟩

private lemma isMainArmLabel_not_isOtherRedLabel (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hm : isMainArmLabel J v) (ho : isOtherRedLabel J v) : False := by
  obtain ⟨s, hs, hms⟩ := (isMainArmLabel_def J v).mp hm
  have hbr : branchRoot J s = v := (branchRoot_armTarget J hs).trans hms
  exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs).1
    (J.armTargets_subset hs).2 (hbr ▸ ho)).1.2 hs

private lemma isZeroReturn_candValid (J : ArmedRootedGraph α β) {oJ : J.graph.Orientation}
    {R g : ℕ} {u : α ⊕ ℕ} {q : J.graph.Walk u J.root} (hz : IsZeroReturn J oJ q) :
    CandValid J oJ R g u q := by
  have hzd := (isZeroReturn_def J oJ q).mp hz
  exact (candValid_def J oJ R g u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hz⟩

/-- Monotonicity of `boundI R z + 2 * (k - z)` in permitted eccentricity `R` and depth `z`. -/
theorem boundI_add_two_mul_sub_mono {R₁ R₂ z₁ z₂ k : ℕ} (hR : R₁ ≤ R₂) (hz₁ : 1 ≤ z₁)
    (hz : z₁ ≤ z₂) (hzR : z₂ ≤ R₂) :
    boundI R₁ z₁ + 2 * (k - z₁) ≤ boundI R₂ z₂ + 2 * (k - z₂) := by
  have hL : boundI R₁ z₁ ≤ boundI R₂ z₁ := boundI_mono_left hR
  have h1 := boundI_add_deficit hz₁ (hz.trans hzR)
  have h2 := boundI_add_deficit (hz₁.trans hz) hzR
  have hsub : (R₂ - z₂) * (R₂ - z₂ + 1) ≤ (R₂ - z₁) * (R₂ - z₁ + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hdiff : boundI R₂ z₁ + 2 * (z₂ - z₁) ≤ boundI R₂ z₂ := by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp
    · have hz_z : (z₁ : ℤ) + 1 ≤ z₂ := Int.ofNat_le.mpr hlt
      have hzR_z : (z₂ : ℤ) ≤ R₂ := Int.ofNat_le.mpr hzR
      zify [hz, hzR, hz.trans hzR, hsub] at h1 h2 ⊢
      nlinarith
  omega

private lemma walk_exists_first_mem_set {γ δ : Type*} {G : Graph γ δ} {S : Set γ} {x y : γ}
    (w : G.Walk x y) (hy : y ∈ S) :
    ∃ u ∈ S, ∃ (w₁ : G.Walk x u) (w₂ : G.Walk u y),
      w = w₁.append w₂ ∧ (∀ z ∈ w₁.support, z = u ∨ z ∉ S) ∧
      (w.IsPath → w₁.IsPath ∧ w₂.IsPath) := by
  induction w with
  | nil =>
    exact ⟨_, hy, .nil, .nil, (Graph.Walk.nil_append _).symm, fun z hz ↦ by
      simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz,
      fun hp ↦ ⟨hp, hp⟩⟩
  | @cons x v y e hl q ih =>
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, .nil, .cons e hl q, (Graph.Walk.nil_append _).symm, fun z hz ↦ by
        simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz,
        fun hp ↦ ⟨by simp, hp⟩⟩
    · obtain ⟨u, hu, q₁, q₂, hq_eq, hq₁_sup, hqp⟩ := ih hy
      refine ⟨u, hu, .cons e hl q₁, q₂, ?_, fun z hz ↦ ?_, fun hp ↦ ?_⟩
      · rw [Graph.Walk.cons_append, hq_eq]
      · rw [Graph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun hzx ↦ Or.inr (hzx ▸ hxS)) (hq₁_sup z)
      · have hp' := (Graph.Walk.isPath_cons e hl q).mp hp
        obtain ⟨hq₁_p, hq₂_p⟩ := hqp hp'.1
        refine ⟨(Graph.Walk.isPath_cons e hl q₁).mpr ⟨hq₁_p, fun hm ↦ hp'.2 ?_⟩, hq₂_p⟩
        rw [hq_eq, Graph.Walk.support_append, List.mem_append]; exact Or.inl hm

private lemma walk_exists_last_mem_set {γ δ : Type*} {G : Graph γ δ} {S : Set γ} {a₀ x : γ}
    (w : G.Walk a₀ x) (ha₀ : a₀ ∈ S) :
    ∃ a ∈ S, ∃ (w₁ : G.Walk a₀ a) (w₂ : G.Walk a x),
      w = w₁.append w₂ ∧ (∀ z ∈ w₂.support, z = a ∨ z ∉ S) ∧
      (w.IsPath → w₁.IsPath ∧ w₂.IsPath) := by
  obtain ⟨a, ha, r₁, r₂, hr_eq, hr₁_sup, hrp⟩ := walk_exists_first_mem_set w.reverse ha₀
  refine ⟨a, ha, r₂.reverse, r₁.reverse, ?_, fun z hz ↦ ?_, fun hp ↦ ?_⟩
  · simpa [Graph.Walk.reverse_append] using congrArg Graph.Walk.reverse hr_eq
  · rw [Graph.Walk.support_reverse, List.mem_reverse] at hz; exact hr₁_sup z hz
  · obtain ⟨hr₁_p, hr₂_p⟩ := hrp ((Graph.Walk.isPath_reverse w).mpr hp)
    exact ⟨(Graph.Walk.isPath_reverse _).mpr hr₂_p, (Graph.Walk.isPath_reverse _).mpr hr₁_p⟩

private lemma split_nonroot_walk_to_otherRed (J : ArmedRootedGraph α β)
    {v₀ v₁ a : α ⊕ ℕ} (hv₀ : isOtherRedLabel J v₀) (hv₁ : branchRoot J v₁ ≠ v₀)
    (ha : branchRoot J a = v₀) {q : J.graph.Walk v₁ a} (hq_v : ∀ w ∈ q.support, w ≠ J.root) :
    ∃ (e : β ⊕ ℕ) (b c : α ⊕ ℕ) (hl : J.graph.IsLink e b c)
      (q₁ : J.graph.Walk v₁ b) (q₂ : J.graph.Walk c a),
      q = q₁.append (.cons e hl q₂) ∧
      b ∈ V(J.graph) \ {J.root} ∧ c ∈ V(J.graph) \ {J.root} ∧
      branchRoot J c = v₀ ∧ isBlueLabel J (branchRoot J b) := by
  have : J.graph.Loopless := J.loopless
  let S : Set (α ⊕ ℕ) := {w | branchRoot J w ≠ v₀}
  have hv₁' : v₁ ∈ S := hv₁
  obtain ⟨b, hbS, q₁, q₂, hq_eq, hq₂_sup, -⟩ := walk_exists_last_mem_set q hv₁'
  have hba : b ≠ a := fun h ↦ hbS (h ▸ ha)
  cases hq₂ : q₂ with
  | nil => exact (hba rfl).elim
  | @cons _ c _ e hl q₂' =>
    have hb_mem : b ∈ q.support := by
      rw [hq_eq, Graph.Walk.support_append, List.mem_append]; exact Or.inl q₁.end_mem_support
    have hc_mem : c ∈ q.support := by
      rw [hq_eq, Graph.Walk.support_append, List.mem_append, hq₂, Graph.Walk.support_cons,
        List.tail_cons]
      exact Or.inr q₂'.start_mem_support
    have hbV : b ∈ V(J.graph) \ {J.root} := ⟨hl.left_mem, hq_v b hb_mem⟩
    have hcV : c ∈ V(J.graph) \ {J.root} := ⟨hl.right_mem, hq_v c hc_mem⟩
    have hcb : c ≠ b := hl.ne.symm
    have hc_br : branchRoot J c = v₀ := by
      have hc_s := hq₂_sup c (hq₂ ▸ by simp [Graph.Walk.support_cons, q₂'.start_mem_support])
      by_contra hne
      exact (hc_s.resolve_left hcb) hne
    have hadj : labelAdj J v₀ (branchRoot J b) := (labelAdj_def J _ _).mpr
      ⟨isOtherRedLabel_subset J hv₀, branchRoot_mem_rootNeighbors J hbV.1 hbV.2, Ne.symm hbS,
        c, hcV, b, hbV, hc_br, rfl, hl.adj.symm⟩
    have hbb : isBlueLabel J (branchRoot J b) := by
      rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
          (branchRoot_mem_rootNeighbors J hbV.1 hbV.2) with hr | hb
      · rcases (isRedLabel_def J _).mp hr with hm | ho
        · exact (isOtherRedLabel_not_adj_mainArm J hv₀ hm hadj).elim
        · exact (isOtherRedLabel_indep J hv₀ ho hadj).elim
      · exact hb
    exact ⟨e, b, c, hl, q₁, q₂', hq_eq.trans (congrArg (q₁.append ·) hq₂), hbV, hcV, hc_br, hbb⟩

private lemma split_walk_subA_to_comp (J : ArmedRootedGraph α β)
    (_hconn : (J.graph.deleteVerts {J.root}).Connected)
    (_htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {a₀ x : α ⊕ ℕ} (ha₀ : a₀ ∈ V(subA J)) (hx_ord : x ∈ J.ordVerts) (hxA : x ∉ V(subA J))
    {w : J.graph.Walk a₀ x} (hw_p : w.IsPath) (hw_root : J.root ∉ w.support) :
    have hxD : x ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hx_ord, hxA]
    let U := ((J.graph.deleteVerts V(subA J)).connectedComponentOf x hxD).1
    ∃ a ∈ subUAtts J U, ∃ (w₁ : J.graph.Walk a₀ a) (w₂ : J.graph.Walk a x),
      w = w₁.append w₂ ∧ w₁.IsPath ∧ w₂.IsPath ∧ 1 ≤ w₂.length ∧
      (∀ z ∈ w₁.support, z ≠ J.root) ∧
      (∀ e ∈ w₂.edges, e ∈ subURetainedEdges J U) ∧
      (∀ z ∈ w₂.support, z ∈ V(U) ∨ z = a) := by
  classical
  intro hxD U
  have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) :=
    ((J.graph.deleteVerts V(subA J)).connectedComponentOf x hxD).2
  have hxU : x ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self hxD
  obtain ⟨a, haA, w₁, w₂, hw_eq, hw₂_sup, hwp⟩ := walk_exists_last_mem_set w ha₀
  obtain ⟨hw₁_p, hw₂_p⟩ := hwp hw_p
  have hax : a ≠ x := fun h ↦ hxA (h ▸ haA)
  cases hw₂ : w₂ with
  | nil => exact (hax rfl).elim
  | @cons _ y _ e₀ hl₀ w₂' =>
    have hw₂'_notA : ∀ z ∈ w₂'.support, z ∉ V(subA J) := fun z hz hzA ↦ by
      have hnd := (hw₂ ▸ hw₂_p).support_nodup
      rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
      rcases hw₂_sup z (hw₂ ▸ by simp [hz]) with rfl | hz_not
      · exact hnd.1 hz
      · exact hz_not hzA
    have hyU_and_sub : ∀ z ∈ w₂'.support, z ∈ V(U) := fun z hz ↦ by
      let rD : (J.graph.deleteVerts V(subA J)).Walk z x :=
        (w₂'.dropUntil z hz).transfer Graph.deleteVerts_le fun f hf ↦ by
          obtain ⟨u₁, u₂, huv, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
          have hu₁ : u₁ ∈ w₂'.support := w₂'.support_dropUntil_subset_support hz
            (hdp.symm ▸ by simp [Graph.Walk.support_append])
          have hu₂ : u₂ ∈ w₂'.support := w₂'.support_dropUntil_subset_support hz
            (hdp.symm ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons])
          exact ((J.graph.deleteVerts_isLink V(subA J)).mpr
            ⟨huv, hw₂'_notA u₁ hu₁, hw₂'_notA u₂ hu₂⟩).edge_mem
      exact hU.isClosedSubgraph.mem_vertexSet_of_reachable hxU (rD.reverse.reachable hxD)
    have hyU : y ∈ V(U) := hyU_and_sub y w₂'.start_mem_support
    have ha_att : a ∈ subUAtts J U := mem_subUAtts_iff.mpr ⟨haA, y, hyU, hl₀.symm.adj⟩
    have hw₁_root : ∀ z ∈ w₁.support, z ≠ J.root := fun z hz hzr ↦
      hw_root (hw_eq ▸ by simp [Graph.Walk.support_append, hzr ▸ hz])
    have hw₂_edges : ∀ f ∈ (.cons e₀ hl₀ w₂' : J.graph.Walk a x).edges,
        f ∈ subURetainedEdges J U := fun f hf ↦ by
      rw [Graph.Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf'
      · exact mem_subURetainedEdges_iff.mpr ⟨hl₀.edge_mem, y, hyU, a, hl₀.symm⟩
      · obtain ⟨u₁, u₂, huv, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf'
        have hu₁ : u₁ ∈ w₂'.support := hdp ▸ by simp [Graph.Walk.support_append]
        exact mem_subURetainedEdges_iff.mpr ⟨huv.edge_mem, u₁, hyU_and_sub u₁ hu₁, u₂, huv⟩
    have hw₂_sup' : ∀ z ∈ (.cons e₀ hl₀ w₂' : J.graph.Walk a x).support, z ∈ V(U) ∨ z = a :=
      fun z hz ↦ by
        rw [Graph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim Or.inr fun h ↦ Or.inl (hyU_and_sub z h)
    refine ⟨a, ha_att, w₁, .cons e₀ hl₀ w₂', hw_eq.trans (congrArg (w₁.append ·) hw₂),
      hw₁_p, hw₂ ▸ hw₂_p, by rw [Graph.Walk.length_cons]; omega, hw₁_root, hw₂_edges, hw₂_sup'⟩

private lemma arm_split_first_not_otherRed (J : ArmedRootedGraph α β) {s : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    {v₀ : α ⊕ ℕ} (hv₀ : isOtherRedLabel J v₀) :
    ∃ (v₁ : α ⊕ ℕ) (f : β ⊕ ℕ) (hf : J.graph.IsLink f J.root v₁) (q : J.graph.Walk v₁ s),
      arm = .cons f hf q ∧ branchRoot J v₁ ≠ v₀ := by
  have hpos : 0 < arm.length :=
    harm.elim (· ▸ J.mainArm_length_pos hs) (· ▸ J.secArm_length_pos hs)
  cases harm_eq : arm with
  | nil => simp [harm_eq, Graph.Walk.length_nil] at hpos
  | @cons _ v₁ _ f hf q =>
    refine ⟨v₁, f, hf, q, rfl, fun hbr ↦ ?_⟩
    rcases harm with rfl | rfl
    · have hm : isMainArmLabel J v₁ :=
        (isMainArmLabel_def J v₁).mpr ⟨s, hs, by simp [harm_eq]⟩
      have hv_br : branchRoot J v₁ = v₁ :=
        branchRoot_of_rootNeighbors J ((mem_rootNeighbors_iff J v₁).mpr ⟨f, hf⟩)
      exact isMainArmLabel_not_isOtherRedLabel J hm ((hv_br ▸ hbr) ▸ hv₀)
    · cases hq : q with
      | nil =>
        have hbr_s : isMainArmLabel J (branchRoot J s) :=
          (isMainArmLabel_def J _).mpr ⟨s, hs, (branchRoot_armTarget J hs).symm⟩
        exact isMainArmLabel_not_isOtherRedLabel J hbr_s (hbr ▸ hv₀)
      | cons _ _ _ =>
        have hsec : isSecArmLabel J v₁ :=
          (isSecArmLabel_def J v₁).mpr ⟨s, hs, by simp [harm_eq, hq], by simp [harm_eq]⟩
        have hv_br : branchRoot J v₁ = v₁ :=
          branchRoot_of_rootNeighbors J ((mem_rootNeighbors_iff J v₁).mpr ⟨f, hf⟩)
        exact isRedLabel_disjoint_isBlueLabel J
          ⟨(isRedLabel_def J _).mpr (Or.inr ((hv_br ▸ hbr) ▸ hv₀)),
            isSecArmLabel_isBlueLabel J hsec⟩

private lemma subUChild_ordWalk_to_J_bare (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {a b : α ⊕ ℕ} (w : (subUChild J hconn htwo hU rule2).graph.Walk a b)
    (hw : ∀ z ∈ w.support, z ∈ (subUChild J hconn htwo hU rule2).ordVerts) :
    ∃ wJ : J.graph.Walk a b, wJ.length = w.length := by
  classical
  induction w with
  | nil => exact ⟨.nil, by simp [Graph.Walk.length_nil]⟩
  | @cons u v z e hl q ih =>
    have hu := hw u (by simp); have hv := hw v (by simp)
    have he_ord := (subUChild J hconn htwo hU rule2).ordEdges_of_isLink_ordVerts hl hu hv
    obtain ⟨e₀, rfl⟩ := (subUChild J hconn htwo hU rule2).ordEdges_eq_inl he_ord
    obtain ⟨_, x, y, hl_xy, hpair⟩ :=
      (subUChild_isLink_inl_iff J hconn htwo hU rule2 e₀ u v).mp hl
    have hchk : ∀ x' y', J.graph.IsLink (Sum.inl e₀) x' y' →
        u = mapSubUVert J U x' → v = mapSubUVert J U y' → J.graph.IsLink (Sum.inl e₀) u v :=
      fun x' y' hl' hu_eq hv_eq ↦ by
        have hnx : x' ∉ subUZeroAtts J U := fun h ↦
          (subUChild J hconn htwo hU rule2).root_notMem_ordVerts
            ((subUChild_root J hconn htwo hU rule2).symm ▸
              (hu_eq.trans (mapSubUVert_of_mem_zero J h)) ▸ hu)
        have hny : y' ∉ subUZeroAtts J U := fun h ↦
          (subUChild J hconn htwo hU rule2).root_notMem_ordVerts
            ((subUChild_root J hconn htwo hU rule2).symm ▸
              (hv_eq.trans (mapSubUVert_of_mem_zero J h)) ▸ hv)
        rw [mapSubUVert_of_notMem_zero J hnx] at hu_eq
        rw [mapSubUVert_of_notMem_zero J hny] at hv_eq
        rwa [hu_eq, hv_eq]
    have hlJ : J.graph.IsLink (Sum.inl e₀) u v :=
      hpair.elim (fun ⟨h1, h2⟩ ↦ hchk x y hl_xy h1 h2)
        (fun ⟨h1, h2⟩ ↦ hchk y x hl_xy.symm h1 h2)
    obtain ⟨qJ, hql⟩ := ih fun w' hw' ↦ hw w' (by simp [hw'])
    exact ⟨.cons (Sum.inl e₀) hlJ qJ, by rw [Graph.Walk.length_cons, Graph.Walk.length_cons, hql]⟩

private lemma hasPosGeodesic_subUChild_of_posWalk (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {x a : α ⊕ ℕ} (hx : x ∈ V(U)) (ha : a ∈ subUPosAtts J U) {w : J.graph.Walk a x}
    (hw_p : w.IsPath) (hed : ∀ e ∈ w.edges, e ∈ subURetainedEdges J U)
    (hsup : ∀ z ∈ w.support, z ∈ V(U) ∪ subUPosAtts J U)
    (hlen : 1 + w.length ≤ J.graph.dist J.root x - 1) :
    HasPosGeodesic (subUChild J hconn htwo hU true) x := by
  let JC := subUChild J hconn htwo hU true
  obtain ⟨pC, hpC_p, hpC_len, hs', rC, hpC_eq, hrC_len⟩ :=
    subUChild_lift_pos_real_walk J hconn htwo hU ha w hw_p hed hsup
  have hdl := Graph.Walk.dist_le pC JC.root_mem
  have hd_ub : JC.graph.dist JC.root x ≤ J.graph.dist J.root x - 1 :=
    (subUChild_dist_le J hconn htwo hU true (Or.inl hx)).1
  rcases eq_or_lt_of_le hd_ub with hdeq | hdlt
  · rw [hasPosGeodesic_iff_exists_isPath]
    exact ⟨a, hs', pC, hpC_p, by dsimp only [JC] at *; omega, rC, Or.inl hpC_eq⟩
  · by_contra hnpos
    have hxJC : x ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU true) ▸ Or.inl hx
    have hntw := rootedTreeWalk_of_not_hasPosGeodesic JC hxJC hnpos
    have htw_len : (rootedTreeWalk JC x (JC.ordVerts_subset hxJC)).length =
        JC.graph.dist JC.root x := rootedTreeWalk_length JC (JC.ordVerts_subset hxJC)
    have htw_pos : 0 < (rootedTreeWalk JC x (JC.ordVerts_subset hxJC)).length := by
      rw [htw_len]
      exact (JC.connected.reachable JC.root_mem (JC.ordVerts_subset hxJC)).pos_dist_of_ne
        (Ne.symm ((mem_ordVerts_iff JC).mp hxJC).2.1)
    cases htw : rootedTreeWalk JC x (JC.ordVerts_subset hxJC) with
    | nil => simp [htw, Graph.Walk.length_nil] at htw_pos
    | @cons _ y _ e hl q =>
      have he_ord : e ∈ JC.ordEdges :=
        hntw.2 e (by rw [htw, Graph.Walk.edges_cons]; exact List.mem_cons_self)
      obtain ⟨e₀, rfl⟩ := JC.ordEdges_eq_inl he_ord
      have hy_ord : y ∈ JC.ordVerts := by
        rcases hntw.1 y (by rw [htw]; simp [q.start_mem_support]) with hyr | ⟨⟨hyo, -⟩, -⟩
        · exact (hl.ne hyr.symm).elim
        · exact hyo
      have hl' : JC.graph.IsLink (Sum.inl e₀) y (subURoot J) :=
        (subUChild_root J hconn htwo hU true) ▸ hl.symm
      obtain ⟨s₀, hs₀, hlJ, _⟩ := subUChild_zero_root_link J hconn htwo hU true hy_ord hl'
      have hq_ord : ∀ z ∈ q.support, z ∈ JC.ordVerts := fun z hz ↦ by
        rcases hntw.1 z (by rw [htw]; simp [hz]) with hzr | ⟨⟨hzo, -⟩, -⟩
        · have hnd := (htw ▸ rootedTreeWalk_isPath JC (JC.ordVerts_subset hxJC)).support_nodup
          rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 (hzr ▸ hz)).elim
        · exact hzo
      obtain ⟨qJ, hql⟩ := subUChild_ordWalk_to_J_bare J hconn htwo hU true q hq_ord
      have hs₀_ord : s₀ ∈ J.ordVerts :=
        mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUZeroAtts_mem_att hs₀))
      have hd_s₀ : J.graph.dist J.root s₀ = 1 := subUZeroAtts_dist hs₀
      have hdist_yx : J.graph.dist s₀ x ≤ 1 + qJ.length :=
        (Graph.Walk.dist_le (.cons (Sum.inl e₀) hlJ.symm qJ)
          (J.ordVerts_subset hs₀_ord)).trans_eq
          (by rw [Graph.Walk.length_cons]; omega)
      have htri : J.graph.dist J.root x ≤ J.graph.dist J.root s₀ + J.graph.dist s₀ x :=
        (J.connected.reachable J.root_mem (J.ordVerts_subset hs₀_ord)).dist_triangle_left _
      have htw_q : (rootedTreeWalk JC x (JC.ordVerts_subset hxJC)).length = q.length + 1 := by
        rw [htw, Graph.Walk.length_cons]
      dsimp only [JC] at *; omega

private lemma notMem_subA_depth_two (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J)) :
    2 ≤ J.graph.dist J.root u := by
  have h1 := ord_pos_dist hu
  by_contra hlt
  have hd1 : J.graph.dist J.root u = 1 := by omega
  exact hnotA (rootNeighbors_subset_subA J hconn htwo (mem_rootNeighbors_of_dist_eq_one J hd1))

private lemma lift_path_to_case1 (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {a b : α ⊕ ℕ} (w : J.graph.Walk a b) (hw_root : J.root ∉ w.support)
    (hbK : b ∈ V(K)) :
    a ∈ V(K) ∧ ∀ z ∈ w.support, z ∈ V(K) := by
  classical
  have hbD : b ∈ V(J.graph.deleteVerts {J.root}) := hK.le.vertexSet_mono hbK
  have hsub : ∀ z ∈ w.support, z ∈ V(K) := fun z hz ↦ by
    let rD : (J.graph.deleteVerts {J.root}).Walk z b :=
      (w.dropUntil z hz).transfer Graph.deleteVerts_le fun f hf ↦ by
        obtain ⟨u₁, u₂, huv, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
        have hu₁ : u₁ ∈ w.support := w.support_dropUntil_subset_support hz
          (hdp.symm ▸ by simp [Graph.Walk.support_append])
        have hu₂ : u₂ ∈ w.support := w.support_dropUntil_subset_support hz
          (hdp.symm ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons])
        exact ((J.graph.deleteVerts_isLink {J.root}).mpr ⟨huv,
          fun h ↦ hw_root (h ▸ hu₁), fun h ↦ hw_root (h ▸ hu₂)⟩).edge_mem
    exact hK.isClosedSubgraph.mem_vertexSet_of_reachable hbK (rD.reverse.reachable hbD)
  exact ⟨hsub a w.start_mem_support, hsub⟩

private lemma case1_isZeroReturn_mapLe (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {oJ : J.graph.Orientation} {oK : (case1Child J hK).graph.Orientation}
    (hrest : oJ.restrict (case1Child_le J hK) = oK) {u : α ⊕ ℕ}
    {qK : (case1Child J hK).graph.Walk u (case1Child J hK).root}
    (hz : IsZeroReturn (case1Child J hK) oK qK) :
    IsZeroReturn J oJ ((qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)) := by
  rcases (isZeroReturn_def ..).mp hz with ⟨hp, hfo, e₀, y₀, h₀, r, hqr, hy₀, hr_sup⟩
  have hKord : (case1Child J hK).ordVerts ⊆ J.ordVerts := by
    rw [case1Child_ordVerts]; exact inter_subset_left
  have h₀' : J.graph.IsLink (Sum.inl e₀) y₀ J.root := by
    rw [← case1Child_root J hK]; exact h₀.mono (case1Child_le J hK)
  refine (isZeroReturn_def J oJ _).mpr
    ⟨(isPath_copy rfl _).mpr ((Graph.Walk.isPath_mapLe (case1Child_le J hK) qK).mpr hp),
      (followsOrientation_copy rfl _).mpr
        (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hfo),
      e₀, y₀, h₀', r.mapLe (case1Child_le J hK), ?_, hKord hy₀, fun z hz' ↦ by
        rw [Graph.Walk.support_mapLe_eq_support] at hz'; exact hKord (hr_sup z hz')⟩
  apply Graph.Walk.ext_edges
  have heq := congrArg Graph.Walk.edges hqr
  simp [Graph.Walk.edges_copy, Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, heq]

end ShortcutHelpers

section PositiveRootAndAttachmentPaths
variable {α β : Type*}

private lemma case3_pos_root_otherRed (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {x : α ⊕ ℕ} (hx : x ∈ J.ordVerts)
    (ho : isOtherRedLabel J (branchRoot J x))
    (hn2A : ¬ (x ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root x))
    {p : J.graph.Walk J.root x} (hp : p.IsPath)
    (hpos : ∃ s, ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk s x,
      p = (J.mainArm s hs).append r ∨ p = (J.secArm s hs).append r)
    {σ : ℕ} (hσ_pos : 1 ≤ σ) (hσ : p.length ≤ J.graph.dist J.root x + σ) :
    ∃ q : J.graph.Walk x J.root,
      IsZeroReturn J (rootedOrient true J) q ∧
      q.length ≤ boundI R (J.graph.dist J.root x) + 2 * σ := by
  classical
  have : Finite V(J.graph) := J.finite_verts
  have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
    (J.connected.dist_le_ecc J.root_mem hv).trans hR
  have hz_pos : 1 ≤ J.graph.dist J.root x := ord_pos_dist hx
  have hzR : J.graph.dist J.root x ≤ R := hR_all x (J.ordVerts_subset hx)
  have hrestA : (rootedOrient true J).restrict (subA_le J) = subA_orient J := by
    rw [rootedOrient_case3 true J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨s, hs, r, harm⟩ := hpos
  let arm := if p = (J.mainArm s hs).append r then J.mainArm s hs else J.secArm s hs
  have harm_eq : arm = J.mainArm s hs ∨ arm = J.secArm s hs := by
    dsimp only [arm]; split_ifs <;> simp
  have hp_eq : p = arm.append r := by
    dsimp only [arm]; split_ifs with h <;> [exact h; exact harm.resolve_left h]
  obtain ⟨v₁, f, hf, arm_tail, harm_split, hv₁_ne⟩ :=
    arm_split_first_not_otherRed J hs harm_eq ho
  let q_tail : J.graph.Walk v₁ x := arm_tail.append r
  have hp_cons : p = .cons f hf q_tail := by
    rw [hp_eq, harm_split, Graph.Walk.cons_append]
  have hq_p : q_tail.IsPath := ((Graph.Walk.isPath_cons f hf q_tail).mp (hp_cons ▸ hp)).1
  have hq_root : J.root ∉ q_tail.support :=
    ((Graph.Walk.isPath_cons f hf q_tail).mp (hp_cons ▸ hp)).2
  have hq_root' : ∀ w ∈ q_tail.support, w ≠ J.root := fun w hw hwr ↦ hq_root (hwr ▸ hw)
  by_cases hxA : x ∈ V(subA J)
  · have hz1 : J.graph.dist J.root x = 1 := by
      by_contra hne; exact hn2A ⟨hxA, by omega⟩
    have hv₀_eq : branchRoot J x = x :=
      branchRoot_of_rootNeighbors J (mem_rootNeighbors_of_dist_eq_one J hz1)
    have hv₀_other : isOtherRedLabel J x := hv₀_eq ▸ ho
    obtain ⟨ec, b, c, hl, q₁, q₂, hq_eq, hbV, hcV, hc_br, hbb⟩ :=
      split_nonroot_walk_to_otherRed J hv₀_other (hv₀_eq ▸ hv₁_ne) hv₀_eq hq_root'
    have hplen : p.length = 1 + q₁.length + 1 + q₂.length := by
      rw [hp_cons, Graph.Walk.length_cons, hq_eq, Graph.Walk.length_append,
        Graph.Walk.length_cons]; omega
    have hdb : J.graph.dist J.root b ≤ 1 + q₁.length :=
      (Graph.Walk.dist_le (.cons f hf q₁) J.root_mem).trans_eq
        (by rw [Graph.Walk.length_cons]; omega)
    have hdc : J.graph.dist J.root c ≤ 1 + q₂.length := by
      have htri : J.graph.dist J.root c ≤ J.graph.dist J.root x + J.graph.dist x c :=
        (J.connected.reachable J.root_mem (J.ordVerts_subset hx)).dist_triangle_left _
      have hxc : J.graph.dist x c ≤ q₂.length := by
        rw [J.graph.dist_comm]; exact Graph.Walk.dist_le q₂ hcV.1
      omega
    obtain ⟨_, pA, _, hpA_fo, hpA_len, e₀, y₀, h₀, rA, hpA_eq, hy₀, _, _, hrA_ord⟩ :=
      subA_return_via_crossing J hl.symm (hc_br ▸ hv₀_other) hbb
    rw [hpA_eq] at hpA_len
    let r0 : J.graph.Walk x (branchRoot J c) := Graph.Walk.nil.copy rfl hc_br.symm
    have hr0_fo : r0.FollowsOrientation (rootedOrient true J) :=
      (followsOrientation_copy rfl hc_br.symm).mpr (Graph.Walk.followsOrientation_nil _)
    have hr0_ord : ∀ w ∈ r0.support, w ∈ J.ordVerts := fun w hw ↦ by
      rw [Graph.Walk.support_copy, Graph.Walk.support_nil, List.mem_singleton] at hw
      exact hw ▸ hx
    obtain ⟨h₀J, w, _, hpath, hfo, hlen, hw_ord⟩ :=
      subUChild_glue_zero_return J hrestA r0 hr0_fo hr0_ord h₀ rA (hpA_eq ▸ hpA_fo) hrA_ord
    have hI1 : 1 ≤ boundI R (J.graph.dist J.root x) := by rw [hz1, boundI_one]
    have hr0_len : r0.length = 0 := by rw [Graph.Walk.length_copy, Graph.Walk.length_nil]
    refine ⟨w.append h₀J.toWalk,
      (isZeroReturn_def J (rootedOrient true J) _).mpr ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀,
        hw_ord⟩, by omega⟩
  · have hz2 : 2 ≤ J.graph.dist J.root x := notMem_subA_depth_two J hconn htwo hx hxA
    have hxD : x ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hx, hxA]
    let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf x hxD
    let U := C.1
    have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := C.2
    have hxU : x ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self hxD
    have ho_U : isOtherRedComp J U := by
      rcases subU_comp_color_cases J hconn htwo hU with hm | hoU | hb
      · exact (isMainArmLabel_not_isOtherRedLabel J (hm x (Or.inl hxU)) ho).elim
      · exact hoU
      · exact (isRedLabel_disjoint_isBlueLabel J
          ⟨(isRedLabel_def J _).mpr (Or.inr ho),
            ((isBlueComp_def J U).mp hb x (Or.inl hxU)).1⟩).elim
    obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho_U
    have hv₀_eq : branchRoot J x = v₀ := hall x (Or.inl hxU)
    have hv₀_other : isOtherRedLabel J v₀ := hv₀_eq ▸ ho
    have hv₁A : v₁ ∈ V(subA J) :=
      rootNeighbors_subset_subA J hconn htwo ((mem_rootNeighbors_iff J v₁).mpr ⟨f, hf⟩)
    obtain ⟨a, ha_att, w₁, w₂, hqw_eq, -, hw₂_p, hw₂_pos, hw₁_root, hw₂_ed, hw₂_sup⟩ :=
      split_walk_subA_to_comp J hconn htwo hv₁A hx hxA hq_p hq_root
    have ha_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr ha_att)
    have hbranch_a : branchRoot J a = v₀ := hall a (Or.inr ha_att)
    obtain ⟨ec, b, c, hl, q₁, q₂, hw₁_eq, hbV, hcV, hc_br, hbb⟩ :=
      split_nonroot_walk_to_otherRed J hv₀_other (hv₀_eq ▸ hv₁_ne) hbranch_a hw₁_root
    let rule := subU_ruleFor true J U
    have hrule : rule = true := (subU_ruleFor_true_iff true J U).mpr ⟨rfl, ho_U⟩
    let JC := subUChild J hconn htwo hU rule
    have hxJC : x ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl hxU
    have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
      have := subUChild_ecc_add_one_le J hconn htwo hU rule
      dsimp only [JC]; omega
    have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU ho_U hb
    have hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : α ⊕ ℕ},
        J.graph.IsLink e a' b' →
        (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a' ∧
         ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b') →
        (((rootedOrient true J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a' ∧
         ((rootedOrient true J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b') := by
      intro e he heJ heC a' b' hl' h
      rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
      rw [rootedOrient_case3 true J hconn htwo]
      exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor true J) (subA_orient J) _
        hU he heJ heC hl').mpr h
    have hglue_att : ∀ {s' : α ⊕ ℕ} (hs' : s' ∈ subUAtts J U) (rJ : J.graph.Walk x s'),
        rJ.FollowsOrientation (rootedOrient true J) → (∀ z ∈ rJ.support, z ∈ J.ordVerts) →
        ∃ q : J.graph.Walk x J.root, IsZeroReturn J (rootedOrient true J) q ∧
          q.length ≤ rJ.length + (subAFixedReturn J (subUAtts_mem_subA hs')).length := by
      intro s' hs' rJ hrJ_fo hrJ_ord
      have hs'_subA := subUAtts_mem_subA hs'
      have hs'_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hs')
      have hs'_ntar : s' ∉ J.armTargets := fun htar ↦ by
        have hm : isMainArmLabel J (branchRoot J s') :=
          (isMainArmLabel_def J _).mpr ⟨s', htar, (branchRoot_armTarget J htar).symm⟩
        exact isMainArmLabel_not_isOtherRedLabel J hm (hall s' (Or.inr hs') ▸ hv₀)
      obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
        subAFixedReturn_ordRootEdge_ordVerts J hs'_subA hs'_ord hs'_ntar
      obtain ⟨h₀J, w, -, hpath, hfo, hlen, hw_ord⟩ :=
        subUChild_glue_zero_return J hrestA rJ hrJ_fo hrJ_ord h₀ rA
          (hpr ▸ subAFixedReturn_followsOrientation J hs'_subA) hrA_ord
      exact ⟨w.append h₀J.toWalk, (isZeroReturn_def J (rootedOrient true J) _).mpr
        ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩, by simpa [hpr] using hlen⟩
    have hdzC : JC.graph.dist JC.root x ≤ J.graph.dist J.root x - 1 :=
      (subUChild_dist_le J hconn htwo hU rule (Or.inl hxU)).1
    have hxJC_pos : 1 ≤ JC.graph.dist JC.root x := ord_pos_dist hxJC
    by_cases hlen_w₂ : J.graph.dist J.root x ≤ w₂.length + 1
    · obtain ⟨-, ⟨qC, hqC, hqC_len, -⟩⟩ := rootedOrient_spec true JC heccC hxJC
      rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient true J)
          (rootedOrient true JC) hagree hxU hqC with
        ⟨s', hs'0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
        ⟨s', hs'P, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, hI_C, -, -⟩
      · have hs'_br : s' = branchRoot J c := by
          have hs'_rn := mem_rootNeighbors_of_dist_eq_one J (subUZeroAtts_dist hs'0)
          exact ((branchRoot_of_rootNeighbors J hs'_rn).symm.trans
            (hall s' (Or.inr (subUZeroAtts_mem_att hs'0)))).trans hc_br.symm
        obtain ⟨_, pA, _, hpA_fo, hpA_len, e₀, y₀, h₀, rA, hpA_eq, hy₀, _, _, hrA_ord⟩ :=
          subA_return_via_crossing J hl.symm (hc_br ▸ hv₀_other) hbb
        rw [hpA_eq] at hpA_len
        let rJ' : J.graph.Walk x (branchRoot J c) := rJ.copy rfl hs'_br
        have hrJ'_fo : rJ'.FollowsOrientation (rootedOrient true J) :=
          (followsOrientation_copy rfl hs'_br).mpr hrJ_fo
        have hrJ'_ord : ∀ z ∈ rJ'.support, z ∈ J.ordVerts := fun z hz ↦ by
          rw [Graph.Walk.support_copy] at hz; exact hrJ_ord z hz
        obtain ⟨h₀J, w, -, hpath, hfo, hlen, hw_ord⟩ :=
          subUChild_glue_zero_return J hrestA rJ' hrJ'_fo hrJ'_ord h₀ rA
            (hpA_eq ▸ hpA_fo) hrA_ord
        have hplen : p.length = 1 + q₁.length + 1 + q₂.length + w₂.length := by
          rw [hp_cons, Graph.Walk.length_cons, hqw_eq, Graph.Walk.length_append, hw₁_eq,
            Graph.Walk.length_append, Graph.Walk.length_cons]; omega
        have hdb : J.graph.dist J.root b ≤ 1 + q₁.length :=
          (Graph.Walk.dist_le (.cons f hf q₁) J.root_mem).trans_eq
            (by rw [Graph.Walk.length_cons]; omega)
        have hda : J.graph.dist J.root a ≤ (1 + q₁.length) + (1 + q₂.length) := by
          have htri := (J.connected.reachable J.root_mem hbV.1).dist_triangle_left a
          have hba : J.graph.dist b a ≤ 1 + q₂.length :=
            (Graph.Walk.dist_le (.cons ec hl q₂) hbV.1).trans_eq
              (by rw [Graph.Walk.length_cons]; omega)
          omega
        have hdc : J.graph.dist J.root c ≤ J.graph.dist J.root a + q₂.length := by
          have htri :=
            (J.connected.reachable J.root_mem (J.ordVerts_subset ha_ord)).dist_triangle_left c
          have hac : J.graph.dist a c ≤ q₂.length := by
            rw [J.graph.dist_comm]; exact Graph.Walk.dist_le q₂ hcV.1
          omega
        have hC_bd : qC.length ≤ boundC (R - 1) (J.graph.dist J.root x - 1) :=
          hqC_len.trans (boundC_mono_right hdzC (by omega))
        have hCI := boundC_pred_add_one hz_pos hzR
        have hrJ'_len : rJ'.length = qC.length := by rw [Graph.Walk.length_copy, hrJ_len]
        exact ⟨w.append h₀J.toWalk, (isZeroReturn_def J (rootedOrient true J) _).mpr
          ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩, by omega⟩
      · obtain ⟨q, hqz, hq_len⟩ := hglue_att (subUPosAtts_mem_att hs'P) rJ hrJ_fo hrJ_ord
        have harml : subUArmLen J rule s' = 1 := by rw [hrule, subUArmLen_true]
        have hs'_subA := subUAtts_mem_subA (subUPosAtts_mem_att hs'P)
        have hA_len := (subAFixedReturn_length_le J hs'_subA hR_all).2.2.1
          ((mem_ordVerts_iff J).mp (mem_subU_subset_ordVerts J hconn htwo hU
            (Or.inr (subUPosAtts_mem_att hs'P)))).2.1
        have hs'_dist := subUPosAtts_dist hs'P
        have hI_mono : qC.length ≤ boundI (R - 1) (J.graph.dist J.root x - 1) :=
          hI_C.trans (boundI_mono_right hxJC_pos hdzC (by omega))
        have hII := boundI_pred_add_two_mul_sub_two hz2 hzR
        exact ⟨q, hqz, by omega⟩
    · have hlen_sub : 1 + w₂.length ≤ J.graph.dist J.root x - 1 := by omega
      have ha_not0 : a ∉ subUZeroAtts J U := fun ha0 ↦ by
        have hda := subUZeroAtts_dist ha0
        have htri :=
          (J.connected.reachable J.root_mem (J.ordVerts_subset ha_ord)).dist_triangle_left x
        have hax : J.graph.dist a x ≤ w₂.length :=
          Graph.Walk.dist_le w₂ (J.ordVerts_subset ha_ord)
        omega
      have haP : a ∈ subUPosAtts J U :=
        (mem_subUPosAtts_of_not_zero J hconn htwo hU (Or.inr ha_att) ha_not0).resolve_left
          (fun huA ↦ notMem_subA_of_mem_subU hU huA (subUAtts_mem_subA ha_att))
      have hw₂_sup' : ∀ z ∈ w₂.support, z ∈ V(U) ∪ subUPosAtts J U := fun z hz ↦
        (hw₂_sup z hz).elim Or.inl fun hza ↦ Or.inr (hza ▸ haP)
      have hposJC : HasPosGeodesic (subUChild J hconn htwo hU true) x :=
        hasPosGeodesic_subUChild_of_posWalk J hconn htwo hU hxU haP hw₂_p hw₂_ed hw₂_sup' hlen_sub
      have hposJC' : HasPosGeodesic JC x := by rw [← hrule] at hposJC; exact hposJC
      obtain ⟨-, ⟨qC, hqC, -, hqC_I⟩⟩ := rootedOrient_spec true JC heccC hxJC
      have hI_mono : qC.length ≤ boundI (R - 1) (J.graph.dist J.root x - 1) :=
        (hqC_I hposJC').trans (boundI_mono_right hxJC_pos hdzC (by omega))
      have hII := boundI_pred_add_two_mul_sub_two hz2 hzR
      rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient true J)
          (rootedOrient true JC) hagree hxU hqC with
        ⟨s', hs'0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
        ⟨s', hs'P, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, -, -, -⟩
      · obtain ⟨q, hqz, hq_len⟩ := hglue_att (subUZeroAtts_mem_att hs'0) rJ hrJ_fo hrJ_ord
        have hs'_subA := subUAtts_mem_subA (subUZeroAtts_mem_att hs'0)
        have hA_len := (subAFixedReturn_length_le J hs'_subA hR_all).2.2.1
          ((mem_ordVerts_iff J).mp (mem_subU_subset_ordVerts J hconn htwo hU
            (Or.inr (subUZeroAtts_mem_att hs'0)))).2.1
        have hs'_dist := subUZeroAtts_dist hs'0
        exact ⟨q, hqz, by omega⟩
      · obtain ⟨q, hqz, hq_len⟩ := hglue_att (subUPosAtts_mem_att hs'P) rJ hrJ_fo hrJ_ord
        have harml : subUArmLen J rule s' = 1 := by rw [hrule, subUArmLen_true]
        have hs'_subA := subUAtts_mem_subA (subUPosAtts_mem_att hs'P)
        have hA_len := (subAFixedReturn_length_le J hs'_subA hR_all).2.2.1
          ((mem_ordVerts_iff J).mp (mem_subU_subset_ordVerts J hconn htwo hU
            (Or.inr (subUPosAtts_mem_att hs'P)))).2.1
        have hs'_dist := subUPosAtts_dist hs'P
        exact ⟨q, hqz, by omega⟩

/-- Lemma 3.4 (`\label{lem:positive-root-path}`, `new.tex` lines 251–264): in `ℋ`
(`rootedOrient true J`), a simple undirected `J.root`–`x` path of length `≤ z + σ` beginning with
a complete arm yields a valid return of length `≤ I_R(z) + 2σ` which is either a new zero return
or an original valid return satisfying `I_R(z)`. -/
theorem lem_positive_root_path (J : ArmedRootedGraph α β) {R : ℕ}
    (hR : J.graph.ecc J.root ≤ R) {x : α ⊕ ℕ} (hx : x ∈ J.ordVerts)
    {p : J.graph.Walk J.root x} (hp : p.IsPath)
    (hpos : ∃ s, ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk s x,
      p = (J.mainArm s hs).append r ∨ p = (J.secArm s hs).append r)
    {σ : ℕ} (hσ : p.length ≤ J.graph.dist J.root x + σ) :
    ∃ q : J.graph.Walk x J.root,
      CandValid J (rootedOrient true J) R 0 x q ∧
      q.length ≤ boundI R (J.graph.dist J.root x) + 2 * σ ∧
      (IsZeroReturn J (rootedOrient true J) q ∨
        q.length ≤ boundI R (J.graph.dist J.root x)) := by
  classical
  induction J using rooted_measure_induction generalizing R x σ with
  | h J ih =>
    have hne : (rootNeighbors J).Nonempty := exists_mem_rootNeighbors_of_ordVert hx
    by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
    · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
      · obtain ⟨-, ⟨q, hq, hq_I, -⟩⟩ := rootedOrient_case2_extra true J hconn hv huniq hR hx
        exact ⟨q, hq, by omega, Or.inr hq_I⟩
      · obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ := rootedOrient_case3_extra true J hconn htwo hR hx
        by_cases hσ0 : σ = 0
        · subst hσ0
          obtain ⟨s, hs, r, harm⟩ := hpos
          have hdl := Graph.Walk.dist_le p J.root_mem
          have hplen : p.length = J.graph.dist J.root x := by omega
          have hpg : HasPosGeodesic J x := by
            rw [hasPosGeodesic_iff]
            refine ⟨s, hs, r, ?_⟩
            rcases harm with h | h
            · have hlen := congrArg Graph.Walk.length h
              rw [Graph.Walk.length_append] at hlen; omega
            · have hlen := congrArg Graph.Walk.length h
              rw [Graph.Walk.length_append, J.secArm_length, ← J.mainArm_length s hs] at hlen
              omega
          have hqI := hq_I (Or.inl hpg)
          exact ⟨q, hq, by omega, Or.inr hqI⟩
        · have hσ_pos : 1 ≤ σ := Nat.pos_of_ne_zero hσ0
          by_cases hhave : HasPosGeodesic J x ∨ isBlueLabel J (branchRoot J x) ∨
              (x ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root x)
          · have hqI := hq_I hhave
            exact ⟨q, hq, by omega, Or.inr hqI⟩
          · have hn2A : ¬ (x ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root x) :=
              fun h ↦ hhave (Or.inr (Or.inr h))
            push Not at hhave
            have hx_nr : x ≠ J.root := ((mem_ordVerts_iff J).mp hx).2.1
            have ho : isOtherRedLabel J (branchRoot J x) := by
              rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
                  (branchRoot_mem_rootNeighbors J (J.ordVerts_subset hx) hx_nr) with hr | hb
              · rcases (isRedLabel_def J _).mp hr with hm | ho
                · exact (hhave.1 ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hx).mp hm)).elim
                · exact ho
              · exact (hhave.2.1 hb).elim
            obtain ⟨q', hqz, hq'_len⟩ :=
              case3_pos_root_otherRed J hconn htwo hR hx ho hn2A hp hpos hσ_pos hσ
            exact ⟨q', isZeroReturn_candValid J hqz, hq'_len, Or.inl hqz⟩
    · have hxD : x ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hx, ((mem_ordVerts_iff J).mp hx).2.1]
      let C := (J.graph.deleteVerts {J.root}).connectedComponentOf x hxD
      let K := C.1
      have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := C.2
      have hxK : x ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self hxD
      have hxC : x ∈ (case1Child J hK).ordVerts := (case1Child_ordVerts J hK) ▸ ⟨hx, hxK⟩
      have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
        rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
      have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root x = J.graph.dist J.root x :=
        by rw [case1Child_root, case1Child_dist J hK
          (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ hxK)]
      have hrest : (rootedOrient true J).restrict (case1Child_le J hK) =
          rootedOrient true (case1Child J hK) := by
        rw [rootedOrient_case1 true J hne hconn]; exact case1_glueOrientation_restrict ..
      obtain ⟨s, hs, r, harm⟩ := hpos
      let arm := if p = (J.mainArm s hs).append r then J.mainArm s hs else J.secArm s hs
      have harm_eq : arm = J.mainArm s hs ∨ arm = J.secArm s hs := by
        dsimp only [arm]; split_ifs <;> simp
      have hp_eq : p = arm.append r := by
        dsimp only [arm]; split_ifs with h <;> [exact h; exact harm.resolve_left h]
      have hsK : s ∈ V(K) := by
        have hs_sup : s ∈ p.support := hp_eq ▸ by simp [Graph.Walk.support_append]
        exact walk_tail_mem_deleteVerts_comp hK hp hxK hs_sup (J.armTargets_subset hs).2
      have hsC : s ∈ (case1Child J hK).armTargets := by
        rw [case1Child_armTargets]; exact ⟨hs, hsK⟩
      have hr_sub : ∀ z ∈ r.support, z ∈ insert J.root V(K) := fun z hz ↦ by
        by_cases hzr : z = J.root
        · exact hzr ▸ mem_insert _ _
        · have hz_sup : z ∈ p.support := by
            rw [hp_eq, Graph.Walk.support_append, List.mem_append]
            rcases (r.mem_support_iff).mp hz with rfl | htl
            · exact Or.inl arm.end_mem_support
            · exact Or.inr htl
          exact mem_insert_of_mem _ (walk_tail_mem_deleteVerts_comp hK hp hxK hz_sup hzr)
      have hr_ed : ∀ e ∈ r.edges, e ∈ E((case1Child J hK).graph) := fun e he ↦ by
        obtain ⟨u₁, u₂, huv, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
        have hu₁ : u₁ ∈ r.support := hdp ▸ by simp [Graph.Walk.support_append]
        have hu₂ : u₂ ∈ r.support :=
          hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]
        rw [case1Child_graph]
        exact ((case1Graph_isLink J K).mpr ⟨huv, hr_sub u₁ hu₁, hr_sub u₂ hu₂⟩).edge_mem
      let rK : (case1Child J hK).graph.Walk s x := r.transfer (case1Child_le J hK) hr_ed
      let armK := if arm = J.mainArm s hs then (case1Child J hK).mainArm s hsC
        else (case1Child J hK).secArm s hsC
      let pK : (case1Child J hK).graph.Walk (case1Child J hK).root x := armK.append rK
      have hpK_map : pK.mapLe (case1Child_le J hK) =
          p.copy (case1Child_root J hK).symm rfl := by
        have hp_arm : armK.mapLe (case1Child_le J hK) =
            arm.copy (case1Child_root J hK).symm rfl := by
          dsimp only [armK]; split_ifs with h
          · rw [h]; exact case1Child_mainArm_mapLe J hK hsC
          · rw [harm_eq.resolve_left h]; exact case1Child_secArm_mapLe J hK hsC
        apply Graph.Walk.ext_edges
        simp [pK, hp_eq, Graph.Walk.edges_append, Graph.Walk.edges_copy, hp_arm, rK]
      have hpK_p : pK.IsPath := by
        rw [← Graph.Walk.isPath_mapLe (case1Child_le J hK), hpK_map]
        exact (isPath_copy ..).mpr hp
      have hpK_len : pK.length = p.length := by
        rw [← Graph.Walk.length_mapLe (case1Child_le J hK) pK, hpK_map, Graph.Walk.length_copy]
      have hposK : ∃ s' : α ⊕ ℕ, ∃ hs' : s' ∈ (case1Child J hK).armTargets,
          ∃ r' : (case1Child J hK).graph.Walk s' x,
          pK = ((case1Child J hK).mainArm s' hs').append r' ∨
          pK = ((case1Child J hK).secArm s' hs').append r' := by
        refine ⟨s, hsC, rK, ?_⟩
        dsimp only [pK, armK]; split_ifs <;> simp
      obtain ⟨qK, hqK_cand, hqK_len, hqK_z⟩ :=
        ih (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK) heccK hxC hpK_p hposK
          (by rw [hpK_len, hd_eq]; exact hσ)
      refine ⟨(qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK),
        case1_candValid_mapLe J hK hrest hxK hqK_cand,
        by simpa [hd_eq] using hqK_len, ?_⟩
      rcases hqK_z with hzK | hIK
      · exact Or.inl (case1_isZeroReturn_mapLe J hK hrest hzK)
      · exact Or.inr (by simpa [hd_eq] using hIK)

/-- Lemma 3.6 (`\label{lem:positive-attachment-path}`, `new.tex` lines 305–317): in `ℋ`
(`rootedOrient true J`), a simple retained real path of length `l` joining a positive attachment
`e ∈ J.armTargets` to `x ∈ J.ordVerts` while avoiding `J.root` (and thus `J.armInteriors`) yields
a valid return of length `≤ I_R(z) + 2 + 2(l - z)_+` which is either a new zero return or an
original valid return satisfying `I_R(z)`. -/
theorem lem_positive_attachment_path (J : ArmedRootedGraph α β) {R : ℕ}
    (hR : J.graph.ecc J.root ≤ R) {x : α ⊕ ℕ} (hx : x ∈ J.ordVerts)
    {e : α ⊕ ℕ} (he : e ∈ J.armTargets)
    {w : J.graph.Walk e x} (hw_p : w.IsPath) (hw_root : J.root ∉ w.support) :
    ∃ q : J.graph.Walk x J.root,
      CandValid J (rootedOrient true J) R 0 x q ∧
      q.length ≤ boundI R (J.graph.dist J.root x) + 2 +
        2 * (w.length - J.graph.dist J.root x) ∧
      (IsZeroReturn J (rootedOrient true J) q ∨
        q.length ≤ boundI R (J.graph.dist J.root x)) := by
  classical
  induction J using rooted_measure_induction generalizing R x e with
  | h J ih =>
    have hne : (rootNeighbors J).Nonempty := exists_mem_rootNeighbors_of_ordVert hx
    by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
    · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
      · obtain ⟨-, ⟨q, hq, hq_I, -⟩⟩ := rootedOrient_case2_extra true J hconn hv huniq hR hx
        exact ⟨q, hq, by omega, Or.inr hq_I⟩
      · obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ := rootedOrient_case3_extra true J hconn htwo hR hx
        by_cases hhave : HasPosGeodesic J x ∨ isBlueLabel J (branchRoot J x) ∨
            (x ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root x)
        · have hqI := hq_I hhave
          exact ⟨q, hq, by omega, Or.inr hqI⟩
        · have hn2A : ¬ (x ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root x) :=
            fun h ↦ hhave (Or.inr (Or.inr h))
          push Not at hhave
          have hx_nr : x ≠ J.root := ((mem_ordVerts_iff J).mp hx).2.1
          have ho : isOtherRedLabel J (branchRoot J x) := by
            rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
                (branchRoot_mem_rootNeighbors J (J.ordVerts_subset hx) hx_nr) with hr | hb
            · rcases (isRedLabel_def J _).mp hr with hm | ho
              · exact (hhave.1 ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hx).mp hm)).elim
              · exact ho
            · exact (hhave.2.1 hb).elim
          have he_main : isMainArmLabel J (branchRoot J e) :=
            (isMainArmLabel_def J _).mpr ⟨e, he, (branchRoot_armTarget J he).symm⟩
          have hw_root' : ∀ z ∈ w.support, z ≠ J.root := fun z hz hzr ↦ hw_root (hzr ▸ hz)
          have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
            (J.connected.dist_le_ecc J.root_mem hv).trans hR
          have hz_pos : 1 ≤ J.graph.dist J.root x := ord_pos_dist hx
          have hzR : J.graph.dist J.root x ≤ R := hR_all x (J.ordVerts_subset hx)
          have hrestA : (rootedOrient true J).restrict (subA_le J) = subA_orient J := by
            rw [rootedOrient_case3 true J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
          by_cases hxA : x ∈ V(subA J)
          · have hz1 : J.graph.dist J.root x = 1 := by
              by_contra hne'; exact hn2A ⟨hxA, by omega⟩
            have hv₀_eq : branchRoot J x = x :=
              branchRoot_of_rootNeighbors J (mem_rootNeighbors_of_dist_eq_one J hz1)
            have hv₀_other : isOtherRedLabel J x := hv₀_eq ▸ ho
            have hne_e : branchRoot J e ≠ x := fun h ↦
              isMainArmLabel_not_isOtherRedLabel J he_main (h ▸ hv₀_other)
            obtain ⟨ec, b, c, hl, q₁, q₂, hw_eq, hbV, hcV, hc_br, hbb⟩ :=
              split_nonroot_walk_to_otherRed J hv₀_other hne_e hv₀_eq hw_root'
            have hq₁_pos : 1 ≤ q₁.length := by
              by_contra h0
              have hq1_0 : q₁.length = 0 := by omega
              have heb : e = b := Graph.Walk.eq_of_length_eq_zero hq1_0
              exact isRedLabel_disjoint_isBlueLabel J
                ⟨(isRedLabel_def J _).mpr (Or.inl he_main), heb ▸ hbb⟩
            have hw_len : w.length = q₁.length + 1 + q₂.length := by
              rw [hw_eq, Graph.Walk.length_append, Graph.Walk.length_cons]; omega
            have hdc : J.graph.dist J.root c ≤ 1 + q₂.length := by
              have htri :=
                (J.connected.reachable J.root_mem (J.ordVerts_subset hx)).dist_triangle_left c
              have hxc : J.graph.dist x c ≤ q₂.length := by
                rw [J.graph.dist_comm]; exact Graph.Walk.dist_le q₂ hcV.1
              omega
            have hdb : J.graph.dist J.root b ≤ J.graph.dist J.root c + 1 := by
              have htri := (J.connected.reachable J.root_mem hcV.1).dist_triangle_left b
              have hcb : J.graph.dist c b ≤ 1 :=
                (Graph.Walk.dist_le hl.symm.toWalk hcV.1).trans_eq
                  (Graph.IsLink.length_toWalk hl.symm)
              omega
            obtain ⟨_, pA, _, hpA_fo, hpA_len, e₀, y₀, h₀, rA, hpA_eq, hy₀, _, _, hrA_ord⟩ :=
              subA_return_via_crossing J hl.symm (hc_br ▸ hv₀_other) hbb
            rw [hpA_eq] at hpA_len
            let r0 : J.graph.Walk x (branchRoot J c) := Graph.Walk.nil.copy rfl hc_br.symm
            have hr0_fo : r0.FollowsOrientation (rootedOrient true J) :=
              (followsOrientation_copy rfl hc_br.symm).mpr (Graph.Walk.followsOrientation_nil _)
            have hr0_ord : ∀ z ∈ r0.support, z ∈ J.ordVerts := fun z hz ↦ by
              rw [Graph.Walk.support_copy, Graph.Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ hx
            obtain ⟨h₀J, w', _, hpath, hfo, hlen, hw'_ord⟩ :=
              subUChild_glue_zero_return J hrestA r0 hr0_fo hr0_ord h₀ rA
                (hpA_eq ▸ hpA_fo) hrA_ord
            have hI1 : boundI R (J.graph.dist J.root x) = 1 := by rw [hz1, boundI_one]
            have hr0_len : r0.length = 0 := by rw [Graph.Walk.length_copy, Graph.Walk.length_nil]
            have hqz : IsZeroReturn J (rootedOrient true J) (w'.append h₀J.toWalk) :=
              (isZeroReturn_def J (rootedOrient true J) _).mpr
                ⟨hpath, hfo, e₀, y₀, h₀J, w', rfl, hy₀, hw'_ord⟩
            exact ⟨w'.append h₀J.toWalk, isZeroReturn_candValid J hqz, by omega, Or.inl hqz⟩
          · have hz2 : 2 ≤ J.graph.dist J.root x := notMem_subA_depth_two J hconn htwo hx hxA
            have hxD : x ∈ V(J.graph.deleteVerts V(subA J)) := by
              simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hx, hxA]
            let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf x hxD
            let U := C.1
            have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := C.2
            have hxU : x ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self hxD
            have ho_U : isOtherRedComp J U := by
              rcases subU_comp_color_cases J hconn htwo hU with hm | hoU | hb
              · exact (isMainArmLabel_not_isOtherRedLabel J (hm x (Or.inl hxU)) ho).elim
              · exact hoU
              · exact (isRedLabel_disjoint_isBlueLabel J
                  ⟨(isRedLabel_def J _).mpr (Or.inr ho),
                    ((isBlueComp_def J U).mp hb x (Or.inl hxU)).1⟩).elim
            obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho_U
            have hv₀_eq : branchRoot J x = v₀ := hall x (Or.inl hxU)
            have hv₀_other : isOtherRedLabel J v₀ := hv₀_eq ▸ ho
            have heA : e ∈ V(subA J) := armTargets_subset_subA J he
            obtain ⟨u, hu_att, w₁, w₂, hw_eq, -, hw₂_p, hw₂_pos, hw₁_root, hw₂_ed, hw₂_sup⟩ :=
              split_walk_subA_to_comp J hconn htwo heA hx hxA hw_p hw_root
            have hu_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hu_att)
            have hbranch_u : branchRoot J u = v₀ := hall u (Or.inr hu_att)
            have hne_e : branchRoot J e ≠ v₀ := fun h ↦
              isMainArmLabel_not_isOtherRedLabel J he_main (h ▸ hv₀_other)
            obtain ⟨ec, b, c, hl, q₁, q₂, hw₁_eq, hbV, hcV, hc_br, hbb⟩ :=
              split_nonroot_walk_to_otherRed J hv₀_other hne_e hbranch_u hw₁_root
            have hq₁_pos : 1 ≤ q₁.length := by
              by_contra h0
              have hq1_0 : q₁.length = 0 := by omega
              have heb : e = b := Graph.Walk.eq_of_length_eq_zero hq1_0
              exact isRedLabel_disjoint_isBlueLabel J
                ⟨(isRedLabel_def J _).mpr (Or.inl he_main), heb ▸ hbb⟩
            have hw_len : w.length = q₁.length + 1 + q₂.length + w₂.length := by
              rw [hw_eq, Graph.Walk.length_append, hw₁_eq, Graph.Walk.length_append,
                Graph.Walk.length_cons]; omega
            let rule := subU_ruleFor true J U
            have hrule : rule = true := (subU_ruleFor_true_iff true J U).mpr ⟨rfl, ho_U⟩
            let JC := subUChild J hconn htwo hU rule
            have hxJC : x ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl hxU
            have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
              have := subUChild_ecc_add_one_le J hconn htwo hU rule
              dsimp only [JC]; omega
            have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU ho_U hb
            have hagree : ∀ {e' : β ⊕ ℕ}, e' ∈ subURetainedEdges J U →
                ∀ (heJ : e' ∈ E(J.graph)) (heC : e' ∈ E(JC.graph)) {a' b' : α ⊕ ℕ},
                J.graph.IsLink e' a' b' →
                (((rootedOrient true JC).tail ⟨e', heC⟩ : α ⊕ ℕ) = mapSubUVert J U a' ∧
                 ((rootedOrient true JC).head ⟨e', heC⟩ : α ⊕ ℕ) = mapSubUVert J U b') →
                (((rootedOrient true J).tail ⟨e', heJ⟩ : α ⊕ ℕ) = a' ∧
                 ((rootedOrient true J).head ⟨e', heJ⟩ : α ⊕ ℕ) = b') := by
              intro e' he' heJ heC a' b' hl' h
              rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
              rw [rootedOrient_case3 true J hconn htwo]
              exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor true J)
                (subA_orient J) _ hU he' heJ heC hl').mpr h
            have hglue_att : ∀ {s' : α ⊕ ℕ} (hs' : s' ∈ subUAtts J U) (rJ : J.graph.Walk x s'),
                rJ.FollowsOrientation (rootedOrient true J) →
                (∀ z ∈ rJ.support, z ∈ J.ordVerts) →
                ∃ q : J.graph.Walk x J.root, IsZeroReturn J (rootedOrient true J) q ∧
                  q.length ≤ rJ.length + (subAFixedReturn J (subUAtts_mem_subA hs')).length := by
              intro s' hs' rJ hrJ_fo hrJ_ord
              have hs'_subA := subUAtts_mem_subA hs'
              have hs'_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hs')
              have hs'_ntar : s' ∉ J.armTargets := fun htar ↦ by
                have hm : isMainArmLabel J (branchRoot J s') :=
                  (isMainArmLabel_def J _).mpr ⟨s', htar, (branchRoot_armTarget J htar).symm⟩
                exact isMainArmLabel_not_isOtherRedLabel J hm (hall s' (Or.inr hs') ▸ hv₀)
              obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
                subAFixedReturn_ordRootEdge_ordVerts J hs'_subA hs'_ord hs'_ntar
              obtain ⟨h₀J, w', -, hpath, hfo, hlen, hw'_ord⟩ :=
                subUChild_glue_zero_return J hrestA rJ hrJ_fo hrJ_ord h₀ rA
                  (hpr ▸ subAFixedReturn_followsOrientation J hs'_subA) hrA_ord
              exact ⟨w'.append h₀J.toWalk, (isZeroReturn_def J (rootedOrient true J) _).mpr
                ⟨hpath, hfo, e₀, y₀, h₀J, w', rfl, hy₀, hw'_ord⟩, by simpa [hpr] using hlen⟩
            have hdzC : JC.graph.dist JC.root x ≤ J.graph.dist J.root x - 1 :=
              (subUChild_dist_le J hconn htwo hU rule (Or.inl hxU)).1
            have hxJC_pos : 1 ≤ JC.graph.dist JC.root x := ord_pos_dist hxJC
            have hII := boundI_pred_add_two_mul_sub_two hz2 hzR
            by_cases hu0 : u ∈ subUZeroAtts J U
            · have hdu : J.graph.dist J.root u = 1 := subUZeroAtts_dist hu0
              have hdc : J.graph.dist J.root c ≤ 1 + q₂.length := by
                have htri :=
                  (J.connected.reachable J.root_mem (J.ordVerts_subset hu_ord)).dist_triangle_left c
                have huc : J.graph.dist u c ≤ q₂.length := by
                  rw [J.graph.dist_comm]; exact Graph.Walk.dist_le q₂ hcV.1
                omega
              have hdb : J.graph.dist J.root b ≤ J.graph.dist J.root c + 1 := by
                have htri := (J.connected.reachable J.root_mem hcV.1).dist_triangle_left b
                have hcb : J.graph.dist c b ≤ 1 :=
                  (Graph.Walk.dist_le hl.symm.toWalk hcV.1).trans_eq
                    (Graph.IsLink.length_toWalk hl.symm)
                omega
              have hzx_le : J.graph.dist J.root x ≤ 1 + w₂.length := by
                have htri :=
                  (J.connected.reachable J.root_mem (J.ordVerts_subset hu_ord)).dist_triangle_left x
                have hux : J.graph.dist u x ≤ w₂.length :=
                  Graph.Walk.dist_le w₂ (J.ordVerts_subset hu_ord)
                omega
              obtain ⟨-, ⟨qC, hqC, hqC_len, -⟩⟩ := rootedOrient_spec true JC heccC hxJC
              rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient true J)
                  (rootedOrient true JC) hagree hxU hqC with
                ⟨s', hs'0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
                ⟨s', hs'P, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, hI_C, -, -⟩
              · have hs'_br : s' = branchRoot J c := by
                  have hs'_rn := mem_rootNeighbors_of_dist_eq_one J (subUZeroAtts_dist hs'0)
                  exact ((branchRoot_of_rootNeighbors J hs'_rn).symm.trans
                    (hall s' (Or.inr (subUZeroAtts_mem_att hs'0)))).trans hc_br.symm
                obtain ⟨_, pA, _, hpA_fo, hpA_len, e₀, y₀, h₀, rA, hpA_eq, hy₀, _, _, hrA_ord⟩ :=
                  subA_return_via_crossing J hl.symm (hc_br ▸ hv₀_other) hbb
                rw [hpA_eq] at hpA_len
                let rJ' : J.graph.Walk x (branchRoot J c) := rJ.copy rfl hs'_br
                have hrJ'_fo : rJ'.FollowsOrientation (rootedOrient true J) :=
                  (followsOrientation_copy rfl hs'_br).mpr hrJ_fo
                have hrJ'_ord : ∀ z ∈ rJ'.support, z ∈ J.ordVerts := fun z hz ↦ by
                  rw [Graph.Walk.support_copy] at hz; exact hrJ_ord z hz
                obtain ⟨h₀J, w', -, hpath, hfo, hlen, hw'_ord⟩ :=
                  subUChild_glue_zero_return J hrestA rJ' hrJ'_fo hrJ'_ord h₀ rA
                    (hpA_eq ▸ hpA_fo) hrA_ord
                have hC_bd : qC.length ≤ boundC (R - 1) (J.graph.dist J.root x - 1) :=
                  hqC_len.trans (boundC_mono_right hdzC (by omega))
                have hCI := boundC_pred_add_one hz_pos hzR
                have hrJ'_len : rJ'.length = qC.length := by rw [Graph.Walk.length_copy, hrJ_len]
                have hqz : IsZeroReturn J (rootedOrient true J) (w'.append h₀J.toWalk) :=
                  (isZeroReturn_def J (rootedOrient true J) _).mpr
                    ⟨hpath, hfo, e₀, y₀, h₀J, w', rfl, hy₀, hw'_ord⟩
                exact ⟨w'.append h₀J.toWalk, isZeroReturn_candValid J hqz, by omega, Or.inl hqz⟩
              · obtain ⟨q', hqz, hq'_len⟩ := hglue_att (subUPosAtts_mem_att hs'P) rJ hrJ_fo hrJ_ord
                have harml : subUArmLen J rule s' = 1 := by rw [hrule, subUArmLen_true]
                have hs'_subA := subUAtts_mem_subA (subUPosAtts_mem_att hs'P)
                have hA_len := (subAFixedReturn_length_le J hs'_subA hR_all).2.2.1
                  ((mem_ordVerts_iff J).mp (mem_subU_subset_ordVerts J hconn htwo hU
                    (Or.inr (subUPosAtts_mem_att hs'P)))).2.1
                have hs'_dist := subUPosAtts_dist hs'P
                have hI_mono : qC.length ≤ boundI (R - 1) (J.graph.dist J.root x - 1) :=
                  hI_C.trans (boundI_mono_right hxJC_pos hdzC (by omega))
                exact ⟨q', isZeroReturn_candValid J hqz, by omega, Or.inl hqz⟩
            · have huP : u ∈ subUPosAtts J U :=
                (mem_subUPosAtts_of_not_zero J hconn htwo hU (Or.inr hu_att) hu0).resolve_left
                  (fun huA ↦ notMem_subA_of_mem_subU hU huA (subUAtts_mem_subA hu_att))
              have hw₂_sup' : ∀ z ∈ w₂.support, z ∈ V(U) ∪ subUPosAtts J U := fun z hz ↦
                (hw₂_sup z hz).elim Or.inl fun hzu ↦ Or.inr (hzu ▸ huP)
              have hex_pos : ∀ r' : Bool, r' = true →
                  let JCr := subUChild J hconn htwo hU r'
                  ∃ qC : JCr.graph.Walk x JCr.root,
                    CandValid JCr (rootedOrient true JCr) (R - 1) 0 x qC ∧
                    qC.length ≤ boundI (R - 1) (JCr.graph.dist JCr.root x) +
                      2 * (1 + w₂.length - JCr.graph.dist JCr.root x) := by
                rintro _ rfl
                obtain ⟨pC, hpC_p, hpC_len, hs', rC, hpC_eq, -⟩ :=
                  subUChild_lift_pos_real_walk J hconn htwo hU huP w₂ hw₂_p hw₂_ed hw₂_sup'
                let JC' := subUChild J hconn htwo hU true
                have hxJC' : x ∈ JC'.ordVerts :=
                  (subUChild_ordVerts J hconn htwo hU true) ▸ Or.inl hxU
                have heccC' : JC'.graph.ecc JC'.root ≤ R - 1 := by
                  have := subUChild_ecc_add_one_le J hconn htwo hU true
                  dsimp only [JC']; omega
                have hdl_pC : JC'.graph.dist JC'.root x ≤ pC.length :=
                  Graph.Walk.dist_le pC JC'.root_mem
                obtain ⟨qC', hqC', hqC'_len, -⟩ :=
                  lem_positive_root_path JC' heccC' hxJC' hpC_p ⟨u, hs', rC, Or.inl hpC_eq⟩
                    (σ := 1 + w₂.length - JC'.graph.dist JC'.root x) (by omega)
                exact ⟨qC', hqC', hqC'_len⟩
              obtain ⟨qC', hqC', hqC'_len⟩ := hex_pos rule hrule
              have hqC'_mono : boundI (R - 1) (JC.graph.dist JC.root x) +
                  2 * (1 + w₂.length - JC.graph.dist JC.root x) ≤
                  boundI (R - 1) (J.graph.dist J.root x - 1) +
                    2 * (1 + w₂.length - (J.graph.dist J.root x - 1)) :=
                boundI_add_two_mul_sub_mono le_rfl hxJC_pos hdzC (by omega)
              dsimp only [JC] at hqC'_mono
              rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient true J)
                  (rootedOrient true JC) hagree hxU hqC' with
                ⟨s', hs'0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
                ⟨s', hs'P, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, hI_C, -, -⟩
              · obtain ⟨q', hqz, hq'_len⟩ := hglue_att (subUZeroAtts_mem_att hs'0) rJ hrJ_fo hrJ_ord
                have hs'_subA := subUAtts_mem_subA (subUZeroAtts_mem_att hs'0)
                have hA_len := (subAFixedReturn_length_le J hs'_subA hR_all).2.2.1
                  ((mem_ordVerts_iff J).mp (mem_subU_subset_ordVerts J hconn htwo hU
                    (Or.inr (subUZeroAtts_mem_att hs'0)))).2.1
                have hs'_dist := subUZeroAtts_dist hs'0
                exact ⟨q', isZeroReturn_candValid J hqz, by omega, Or.inl hqz⟩
              · obtain ⟨q', hqz, hq'_len⟩ := hglue_att (subUPosAtts_mem_att hs'P) rJ hrJ_fo hrJ_ord
                have harml : subUArmLen J rule s' = 1 := by rw [hrule, subUArmLen_true]
                have hs'_subA := subUAtts_mem_subA (subUPosAtts_mem_att hs'P)
                have hA_len := (subAFixedReturn_length_le J hs'_subA hR_all).2.2.1
                  ((mem_ordVerts_iff J).mp (mem_subU_subset_ordVerts J hconn htwo hU
                    (Or.inr (subUPosAtts_mem_att hs'P)))).2.1
                have hs'_dist := subUPosAtts_dist hs'P
                have hI_mono : qC'.length ≤ boundI (R - 1) (J.graph.dist J.root x - 1) :=
                  hI_C.trans (boundI_mono_right hxJC_pos hdzC (by omega))
                exact ⟨q', isZeroReturn_candValid J hqz, by omega, Or.inl hqz⟩
    · have hxD : x ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hx, ((mem_ordVerts_iff J).mp hx).2.1]
      let C := (J.graph.deleteVerts {J.root}).connectedComponentOf x hxD
      let K := C.1
      have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := C.2
      have hxK : x ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self hxD
      have hxC : x ∈ (case1Child J hK).ordVerts := (case1Child_ordVerts J hK) ▸ ⟨hx, hxK⟩
      have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
        rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
      have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root x = J.graph.dist J.root x :=
        by rw [case1Child_root, case1Child_dist J hK
          (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ hxK)]
      have hrest : (rootedOrient true J).restrict (case1Child_le J hK) =
          rootedOrient true (case1Child J hK) := by
        rw [rootedOrient_case1 true J hne hconn]; exact case1_glueOrientation_restrict ..
      obtain ⟨heK, hw_K⟩ := lift_path_to_case1 J hK w hw_root hxK
      have heC : e ∈ (case1Child J hK).armTargets := by rw [case1Child_armTargets]; exact ⟨he, heK⟩
      have hw_ed : ∀ f ∈ w.edges, f ∈ E((case1Child J hK).graph) := fun f hf ↦ by
        obtain ⟨u₁, u₂, huv, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
        have hu₁ : u₁ ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append]
        have hu₂ : u₂ ∈ w.support :=
          hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]
        rw [case1Child_graph]
        exact ((case1Graph_isLink J K).mpr
          ⟨huv, mem_insert_of_mem _ (hw_K u₁ hu₁), mem_insert_of_mem _ (hw_K u₂ hu₂)⟩).edge_mem
      let wK : (case1Child J hK).graph.Walk e x := w.transfer (case1Child_le J hK) hw_ed
      have hwK_p : wK.IsPath := (Graph.Walk.isPath_transfer ..).mpr hw_p
      have hwK_root : (case1Child J hK).root ∉ wK.support := by
        rw [case1Child_root, Graph.Walk.support_transfer]; exact hw_root
      have hwK_len : wK.length = w.length := Graph.Walk.length_transfer ..
      obtain ⟨qK, hqK_cand, hqK_len, hqK_z⟩ :=
        ih (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK) heccK hxC heC hwK_p hwK_root
      refine ⟨(qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK),
        case1_candValid_mapLe J hK hrest hxK hqK_cand,
        by simpa [hd_eq, hwK_len] using hqK_len, ?_⟩
      rcases hqK_z with hzK | hIK
      · exact Or.inl (case1_isZeroReturn_mapLe J hK hrest hzK)
      · exact Or.inr (by simpa [hd_eq] using hIK)

end PositiveRootAndAttachmentPaths

end Papers.arxiv_2610_09648
