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

public import Papers.arxiv_2610_09648.RootedShortcuts
public import Papers.arxiv_2610_09648.JoiningAlgebra
import Mathlib.Tactic.Zify

/-!
# Ambient Rooted Savings (`arXiv:2610.09648`)

Formalizes Lemma 3.5 (`\label{lem:ambient-savings}`, `\eqref{eq:uniform-return}`) for both `𝒞`
(`rootedOrient false`) and `ℋ` (`rootedOrient true`) under `IsAmbientAux`, for Section 3.1 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.lem_ambient_savings_H`: pointwise `ℋ` return improvement
  `C_R(z) - (2(ρ + z - D) - 5)_+` and uniform return bound `A_R - (2(ρ + R - D) - 5)_+`.
* `Papers.arxiv_2610_09648.lem_ambient_savings`: full Lemma 3.5 for both `𝒞` and `ℋ` in the
  same recursive orientation, including `A_R - g` ordinary bounds and `CandValid` positive-return
  bounds (`I_R(z)`, `W_R(w)`, and `F_R - g` simultaneously).

## Source correspondence

* `new.tex`, Section 3.1 (`\label{lem:ambient-savings}`,
  `\eqref{eq:uniform-return}`, lines 270–301).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2 ArmedRootedGraph

section AmbientSavingsHelpers
variable {V : Type*} {G : SimpleGraph V}

private lemma followsOrientation_copy {γ δ : Type*} {G' : Graph γ δ} {o : G'.Orientation}
    {a a' b b' : γ} {w : G'.Walk a b} (ha : a = a') (hb : b = b') :
    (w.copy ha hb).FollowsOrientation o ↔ w.FollowsOrientation o := by
  subst ha hb; simp

private lemma mapLe_transfer {γ δ : Type*} {G' H' : Graph γ δ} (hle : G' ≤ H') {a b : γ}
    (w : H'.Walk a b) (he : ∀ e ∈ w.edges, e ∈ E(G')) : (w.transfer hle he).mapLe hle = w := by
  induction w with
  | nil =>
    cases hw : (Graph.Walk.nil.transfer hle he).mapLe hle with
    | nil => rfl
    | cons _ _ _ => have hl := congrArg Graph.Walk.length hw; simp at hl
  | @cons _ _ _ _ _ q ih =>
    simp only [Graph.Walk.transfer_cons, Graph.Walk.mapLe_cons]
    exact congrArg (Graph.Walk.cons _ _) (ih _)

private lemma ord_pos_dist {α β : Type*} {J : ArmedRootedGraph α β} {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : 1 ≤ J.graph.dist J.root u :=
  (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).pos_dist_of_ne
    (Ne.symm ((mem_ordVerts_iff J).mp hu).2.1)

private lemma exists_mem_rootNeighbors_of_ordVert {α β : Type*} {J : ArmedRootedGraph α β}
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : (rootNeighbors J).Nonempty := by
  obtain ⟨p, -, hlen⟩ :=
    (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).exists_path_of_dist
  have hpos : 0 < p.length := hlen.symm ▸ ord_pos_dist hu
  cases p with
  | nil => simp [Graph.Walk.length_nil] at hpos
  | @cons _ w _ e hl _ => exact ⟨w, (mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩⟩

private lemma isZeroReturn_candValid {α β : Type*} (J : ArmedRootedGraph α β)
    {oJ : J.graph.Orientation} {R g : ℕ} {u : α ⊕ ℕ} {q : J.graph.Walk u J.root}
    (hz : IsZeroReturn J oJ q) : CandValid J oJ R g u q := by
  have hzd := (isZeroReturn_def J oJ q).mp hz
  exact (candValid_def J oJ R g u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hz⟩

private lemma notMem_subA_depth_two {α β : Type*} (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J)) :
    2 ≤ J.graph.dist J.root u := by
  have h1 := ord_pos_dist hu
  by_contra hlt
  have hd1 : J.graph.dist J.root u = 1 := by omega
  exact hnotA (rootNeighbors_subset_subA J hconn htwo (mem_rootNeighbors_of_dist_eq_one J hd1))

private lemma isMainArmLabel_not_isOtherRedLabel {α β : Type*} (J : ArmedRootedGraph α β)
    {v : α ⊕ ℕ} (hm : isMainArmLabel J v) (ho : isOtherRedLabel J v) : False := by
  obtain ⟨s, hs, hms⟩ := (isMainArmLabel_def J v).mp hm
  have hbr : branchRoot J s = v := (branchRoot_armTarget J hs).trans hms
  exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs).1
    (J.armTargets_subset hs).2 (hbr ▸ ho)).1.2 hs

private lemma rho_le_D_of_ordVert {α : Type*} {G' : SimpleGraph α} {ρ D : ℕ}
    {J : ArmedRootedGraph α (Sym2 α)} (hD : ∀ x y : α, G'.dist x y ≤ D)
    (hρ : ∀ a : α, ∃ Z : α, ρ ≤ G'.dist a Z) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : ρ ≤ D := by
  obtain ⟨x₀, _⟩ := J.ordVerts_eq_inl hu
  obtain ⟨Z, hZ⟩ := hρ x₀
  exact hZ.trans (hD x₀ Z)

private lemma boundC_sub_saving_le_boundA_sub {R z ρ D : ℕ} (hzR : z ≤ R) :
    boundC R z - (2 * (ρ + z - D) - 5) ≤ boundA R - (2 * (ρ + R - D) - 5) := by
  have hcd := boundC_add_deficit hzR
  set i := R - z
  have hi_sq : 2 * i ≤ i * (i + 1) := by
    rcases i with _ | _ | k <;> [omega; omega; nlinarith]
  omega

private lemma boundI_le_boundC_sub_saving {R z ρ D : ℕ} (hz : 1 ≤ z) (hzR : z ≤ R)
    (hρD : ρ ≤ D) :
    boundI R z ≤ boundC R z - (2 * (ρ + z - D) - 5) := by
  have h1 := boundC_pred_add_two_mul hz hzR
  have h2 := boundC_pred_add_one hz hzR
  omega

private lemma boundW_two_le_boundF_sub {R g : ℕ} (hR : 2 ≤ R) (hg : g ≤ 2 * R - 7) :
    (boundW R 2 : ℤ) ≤ (boundF R : ℤ) - g := by
  rw [boundW_def, boundF_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · have hg0 : g = 0 := by omega
    rw [hg0]; zify [hR, show R ≤ R * R by nlinarith]; nlinarith
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    zify [hR, show R ≤ R * R by nlinarith]; nlinarith

private lemma boundF_le_boundA_sub {R g : ℕ} (hR : 1 ≤ R) (hg : g ≤ 2 * R - 7) :
    boundF R ≤ boundA R - g := by
  rw [boundF_def, boundA_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · have hg0 : g = 0 := by omega
    rw [hg0, Nat.sub_zero]; zify [show R ≤ R * R by nlinarith]; nlinarith
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    have hgA : g ≤ R * (R + 1) := by nlinarith
    zify [show R ≤ R * R by nlinarith, hgA]; nlinarith

private lemma two_mul_le_boundA_sub {R g : ℕ} (hR : 1 ≤ R) (hg : g ≤ 2 * R - 7) :
    2 * R ≤ boundA R - g := by
  rw [boundA_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · have hg0 : g = 0 := by omega
    rw [hg0, Nat.sub_zero]; nlinarith
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    have hgA : g ≤ R * (R + 1) := by nlinarith
    zify [hgA]; nlinarith

private lemma boundA_pred_sub_ge_zero {R g : ℕ} (hR : 1 ≤ R) (hg : g ≤ 2 * R - 7) :
    g ≤ boundA (R - 1) := by
  rw [boundA_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · omega
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    have hsq : 2 * (R : ℤ) - 7 ≤ ((R : ℤ) - 1) * ((R : ℤ) - 1 + 1) := by nlinarith
    exact Int.ofNat_le.mp (by zify [hR]; omega)

private lemma simpleGraph_dist_le_of_toRealWalk {a b : V}
    (w : (Graph.ofSimpleGraph G).Walk a b) : G.dist a b ≤ w.length := by
  have hex : ∀ {x y : V} (w' : (Graph.ofSimpleGraph G).Walk x y),
      ∃ p : G.Walk x y, p.length = w'.length := fun w' ↦ by
    induction w' with
    | nil => exact ⟨.nil, by simp⟩
    | @cons a c b e hl q ih =>
      rw [Graph.ofSimpleGraph_isLink] at hl
      have hadj : G.Adj a c := G.mem_edgeSet.mp (hl.1 ▸ hl.2)
      obtain ⟨p, hp⟩ := ih
      exact ⟨.cons hadj p, by simp [hp]⟩
  obtain ⟨p, hp⟩ := hex w
  exact hp ▸ SimpleGraph.dist_le p

private lemma otherRed_branch_dist_le {C : Set V} {J : ArmedRootedGraph V (Sym2 V)}
    (hA : IsAmbientAux G J C) {v₀ : V ⊕ ℕ} (ho : isOtherRedLabel J v₀) :
    (∃ v₀' : V, v₀ = Sum.inl v₀') ∧
      ∀ {x : V ⊕ ℕ}, x ∈ J.ordVerts → branchRoot J x = v₀ →
        ∀ v₀' x' : V, v₀ = Sum.inl v₀' → x = Sum.inl x' →
          G.dist v₀' x' ≤ J.graph.dist J.root x - 1 := by
  have hv₀_rn : v₀ ∈ rootNeighbors J := isOtherRedLabel_subset J ho
  have hv₀_ord : v₀ ∈ J.ordVerts :=
    (isOtherRedLabel_ordVerts J (rootNeighbors_subset J hv₀_rn).1
      (rootNeighbors_subset J hv₀_rn).2
      (by rw [branchRoot_of_rootNeighbors J hv₀_rn]; exact ho)).1.1
  obtain ⟨v₀', hv₀_eq⟩ := J.ordVerts_eq_inl hv₀_ord
  refine ⟨⟨v₀', hv₀_eq⟩, fun {x} hx hbr v₀'' x' hv'' hx' ↦ ?_⟩
  have hx_nr : x ≠ J.root := ((mem_ordVerts_iff J).mp hx).2.1
  have hnpos : ¬ HasPosGeodesic J x :=
    (isOtherRedLabel_ordVerts J (J.ordVerts_subset hx) hx_nr (hbr ▸ ho)).2
  have hntw := rootedTreeWalk_of_not_hasPosGeodesic J hx hnpos
  have htw_len := rootedTreeWalk_length J (J.ordVerts_subset hx)
  have htw_p := rootedTreeWalk_isPath J (J.ordVerts_subset hx)
  have hpos : 0 < (rootedTreeWalk J x (J.ordVerts_subset hx)).length := by
    rw [htw_len]; exact ord_pos_dist hx
  cases htw : rootedTreeWalk J x (J.ordVerts_subset hx) with
  | nil => simp [htw, Graph.Walk.length_nil] at hpos
  | @cons _ w _ e hl q =>
    have hw_eq : w = v₀ := by
      have hb := branchRoot_apply J (J.ordVerts_subset hx) hx_nr
      rw [htw, walkGetVert_cons_succ, walkGetVert_zero] at hb
      exact hb.symm.trans hbr
    subst hw_eq
    have hq_ord : ∀ z ∈ q.support, z ∈ J.ordVerts := fun z hz ↦ by
      rcases hntw.1 z (by rw [htw]; simp [hz]) with hzr | hzo
      · have hnd := (htw ▸ htw_p).support_nodup
        rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.1 (hzr ▸ hz)).elim
      · exact hzo.1.1
    have hv₀_inj : v₀'' = v₀' := Sum.inl.inj (hv''.symm.trans hv₀_eq)
    subst hv'' hx'
    have hd_le := simpleGraph_dist_le_of_toRealWalk
      (hA.toRealWalk (q.copy hv₀_eq rfl) fun z hz ↦ by
        rw [Graph.Walk.support_copy] at hz; exact hq_ord z hz)
    have hq_len : (q.copy hv₀_eq rfl).length = J.graph.dist J.root (Sum.inl x') - 1 := by
      rw [Graph.Walk.length_copy]; rw [htw, Graph.Walk.length_cons] at htw_len; omega
    simpa [hv₀_inj, hq_len] using hd_le

private lemma split_simpleGraph_walk_exit_comp {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)}
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {a Z : V} (pG : G.Walk a Z) (hpG : pG.IsPath)
    (haU : Sum.inl a ∈ V(U)) (hZU : Sum.inl Z ∉ V(U)) :
    ∃ (c : V) (wJ : J.graph.Walk (Sum.inl a) (Sum.inl c)) (w₂ : G.Walk c Z),
      Sum.inl c ∈ subUAtts J U ∧ wJ.IsPath ∧ 1 ≤ wJ.length ∧
      (∀ z ∈ wJ.support, ∃ y ∈ pG.support, z = Sum.inl y) ∧
      (∀ z ∈ wJ.support, z ∈ V(U) ∨ z = Sum.inl c) ∧
      (∀ e ∈ wJ.edges, e ∈ subURetainedEdges J U) ∧
      wJ.length + w₂.length = pG.length := by
  induction pG with
  | nil => exact (hZU haU).elim
  | @cons a v Z hadj q ih =>
    have ha_ord : Sum.inl a ∈ J.ordVerts :=
      mem_subU_subset_ordVerts J hconn htwo hU (Or.inl haU)
    have ha_ntar : Sum.inl a ∉ J.armTargets := fun htar ↦
      notMem_subA_of_mem_subU hU haU (armTargets_subset_subA J htar)
    have haC : a ∈ C := by
      have := hA.ordVerts_eq ▸ ha_ord
      rcases this with ⟨x, hxC, hax⟩ | htar
      · cases Sum.inl.inj hax; exact hxC
      · exact (ha_ntar htar).elim
    have hex := hA.exit_complete a haC v hadj
    have hnot_root : ¬ J.graph.IsLink (Sum.inl s(a, v)) (Sum.inl a) J.root := fun hlk ↦
      notMem_subA_of_mem_subU hU haU (rootNeighbors_subset_subA J hconn htwo
        ((mem_rootNeighbors_iff J _).mpr ⟨_, hlk.symm⟩))
    have hlJ : J.graph.IsLink (Sum.inl s(a, v)) (Sum.inl a) (Sum.inl v) := by
      by_cases hvc : v ∈ C ∨ Sum.inl v ∈ J.armTargets
      · exact hex.1 hvc
      · exact (hnot_root (hex.2 hvc)).elim
    have he_ret : Sum.inl s(a, v) ∈ subURetainedEdges J U :=
      mem_subURetainedEdges_iff.mpr ⟨hlJ.edge_mem, Sum.inl a, haU, Sum.inl v, hlJ⟩
    by_cases hvU : Sum.inl v ∈ V(U)
    · obtain ⟨c, wJ', w₂, hc_att, hwJ'_p, hwJ'_pos, hwJ'_real, hwJ'_sup, hwJ'_ed, hlen⟩ :=
        ih hpG.of_cons hvU hZU
      have ha_not_q : a ∉ q.support := fun hm ↦ by
        have hnd := hpG.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hm
      have hwJ_p : (Graph.Walk.cons (Sum.inl s(a, v)) hlJ wJ').IsPath := by
        rw [Graph.Walk.isPath_cons]
        refine ⟨hwJ'_p, fun hm ↦ ?_⟩
        obtain ⟨y, hyq, hy⟩ := hwJ'_real _ hm
        cases Sum.inl.inj hy
        exact ha_not_q hyq
      refine ⟨c, .cons (Sum.inl s(a, v)) hlJ wJ', w₂, hc_att, hwJ_p, by simp, fun z hz ↦ ?_,
        fun z hz ↦ ?_, fun e he ↦ ?_, by
          simp only [Graph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega⟩
      · rw [Graph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨a, by simp, rfl⟩
        · obtain ⟨y, hyq, rfl⟩ := hwJ'_real _ hz'
          exact ⟨y, by simp [hyq], rfl⟩
      · rw [Graph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ Or.inl (h ▸ haU)) (hwJ'_sup z)
      · rw [Graph.Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ he_ret) (hwJ'_ed e)
    · exact ⟨v, hlJ.toWalk, q, (subU_edges_ordEdges J hconn htwo hU hlJ haU).2.resolve_left hvU,
        (Graph.IsLink.isPath_toWalk_iff hlJ).mpr hlJ.ne, by simp, fun z hz ↦ by
          rw [Graph.IsLink.support_toWalk, List.mem_cons, List.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨a, by simp, rfl⟩
          · exact ⟨v, by simp [SimpleGraph.Walk.support_cons], rfl⟩,
        fun z hz ↦ by
          rw [Graph.IsLink.support_toWalk, List.mem_cons, List.mem_singleton] at hz
          exact hz.elim (fun h ↦ Or.inl (h ▸ haU)) Or.inr,
        fun e he ↦ by
          rw [Graph.IsLink.edges_toWalk, List.mem_singleton] at he; exact he ▸ he_ret,
        by simp only [Graph.IsLink.length_toWalk, SimpleGraph.Walk.length_cons]; omega⟩

private lemma case2_armTargets_subset {α β : Type*} (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    J.armTargets ⊆ {v} := fun s hs ↦ by
  have hm1 : walkGetVert (J.mainArm s hs) 1 ∈ rootNeighbors J := by
    cases hw : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
  have hs1 : walkGetVert (J.secArm s hs) 1 ∈ rootNeighbors J := by
    cases hw : J.secArm s hs with
    | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
  have hm_sup : v ∈ (J.mainArm s hs).support := by
    rw [← huniq _ hm1]; cases hw : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons _ _ q => simp [q.start_mem_support]
  have hs_sup : v ∈ (J.secArm s hs).support := by
    rw [← huniq _ hs1]; cases hw : J.secArm s hs with
    | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons _ _ q => simp [q.start_mem_support]
  rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs) v
    hm_sup hs_sup with h0 | hsv
  · exact ((rootNeighbors_subset J hv).2 h0).elim
  · exact mem_singleton_iff.mpr hsv.symm

private lemma case3_otherRed_return_H {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D)
    (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∉ V(subA J))
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)}
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (huU : u ∈ V(U)) (ho_U : isOtherRedComp J U) :
    ∃ q : J.graph.Walk u J.root,
      IsZeroReturn J (rootedOrient true J) q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) - (2 * (ρ + J.graph.dist J.root u - D) - 5) ∧
      q.length ≤ boundA R - (2 * (ρ + R - D) - 5) := by
  classical
  have hρD : ρ ≤ D := rho_le_D_of_ordVert hD hρ hu
  have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
    (J.connected.dist_le_ecc J.root_mem hv).trans hR
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist hu
  have hz2 : 2 ≤ J.graph.dist J.root u := notMem_subA_depth_two J hconn htwo hu huA
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho_U
  have ho : isOtherRedLabel J (branchRoot J u) := (hall u (Or.inl huU)).symm ▸ hv₀
  by_cases hzero_sav : 2 * (ρ + J.graph.dist J.root u - D) ≤ 5
  · obtain ⟨-, ⟨q, _, hq_C, -, hq_z⟩⟩ := rootedOrient_case3_extra true J hconn htwo hR hu
    have hsav : 2 * (ρ + J.graph.dist J.root u - D) - 5 = 0 := by omega
    refine ⟨q, hq_z (Or.inl ho), by rw [hsav, Nat.sub_zero]; exact hq_C,
      (hq_C.trans (by omega)).trans (boundC_sub_saving_le_boundA_sub hzR)⟩
  · have hz3 : 3 ≤ ρ + J.graph.dist J.root u - D := by omega
    obtain ⟨⟨v₀', hv₀_inl⟩, hv₀_dist⟩ := otherRed_branch_dist_le hA hv₀
    obtain ⟨u', rfl⟩ := J.ordVerts_eq_inl hu
    obtain ⟨Z, hZ⟩ := hρ v₀'
    have hZU : Sum.inl Z ∉ V(U) := fun hZ_mem ↦ by
      have hZ_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hZ_mem)
      have hd1 := hv₀_dist hZ_ord (hall _ (Or.inl hZ_mem)) v₀' Z hv₀_inl rfl
      have hd2 := hR_all _ (J.ordVerts_subset hZ_ord)
      omega
    let pG : G.Walk u' Z := (hG.exists_path_of_dist u' Z).choose
    have hpG_p : pG.IsPath := (hG.exists_path_of_dist u' Z).choose_spec.1
    have hpG_len : pG.length = G.dist u' Z := (hG.exists_path_of_dist u' Z).choose_spec.2
    obtain ⟨c, wJ, w₂, hc_att, hwJ_p, hwJ_pos, -, hwJ_sup, hwJ_ed, hwlen⟩ :=
      split_simpleGraph_walk_exit_comp hA hconn htwo hU pG hpG_p huU hZU
    have ha_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hc_att)
    have ha_h : 1 ≤ J.graph.dist J.root (Sum.inl c) := ord_pos_dist ha_ord
    have ha_R : J.graph.dist J.root (Sum.inl c) ≤ R := hR_all _ (J.ordVerts_subset ha_ord)
    have hvc : G.dist v₀' c ≤ J.graph.dist J.root (Sum.inl c) - 1 :=
      hv₀_dist ha_ord (hall _ (Or.inr hc_att)) v₀' c hv₀_inl rfl
    have hcZ : G.dist c Z ≤ w₂.length := SimpleGraph.dist_le w₂
    have hvZ_tri : G.dist v₀' Z ≤ G.dist v₀' c + G.dist c Z :=
      hG.dist_triangle (u := v₀') (v := c) (w := Z)
    have hpG_D : pG.length ≤ D := hpG_len ▸ hD u' Z
    have hzu_tri : J.graph.dist J.root (Sum.inl u') ≤
        J.graph.dist J.root (Sum.inl c) + J.graph.dist (Sum.inl c) (Sum.inl u') :=
      (J.connected.reachable J.root_mem (J.ordVerts_subset ha_ord)).dist_triangle_left _
    have hcu : J.graph.dist (Sum.inl c) (Sum.inl u') ≤ wJ.length := by
      rw [J.graph.dist_comm]; exact Graph.Walk.dist_le wJ (J.ordVerts_subset hu)
    have ha_ge2 : 2 ≤ J.graph.dist J.root (Sum.inl c) := by omega
    have haP : Sum.inl c ∈ subUPosAtts J U := mem_subUPosAtts_iff.mpr ⟨hc_att, ha_ge2⟩
    let rule := subU_ruleFor true J U
    have hrule : rule = true := (subU_ruleFor_true_iff true J U).mpr ⟨rfl, ho_U⟩
    let JC := subUChild J hconn htwo hU rule
    have hR2 : 2 ≤ R := hz2.trans hzR
    have hdzC : JC.graph.dist JC.root (Sum.inl u') ≤ J.graph.dist J.root (Sum.inl u') - 1 :=
      (subUChild_dist_le J hconn htwo hU rule (Or.inl huU)).1
    have huJC : Sum.inl u' ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl huU
    have huJC_pos : 1 ≤ JC.graph.dist JC.root (Sum.inl u') := ord_pos_dist huJC
    have hex_pos : ∀ r' : Bool, r' = true →
        let JCr := subUChild J hconn htwo hU r'
        ∃ qC : JCr.graph.Walk (Sum.inl u') JCr.root,
          CandValid JCr (rootedOrient true JCr) (R - 1) 0 (Sum.inl u') qC ∧
          qC.length ≤ boundI (R - 1) (JCr.graph.dist JCr.root (Sum.inl u')) +
            2 * (1 + wJ.length - JCr.graph.dist JCr.root (Sum.inl u')) := by
      rintro _ rfl
      have hwrev_sup : ∀ z ∈ wJ.reverse.support, z ∈ V(U) ∪ subUPosAtts J U := fun z hz ↦ by
        rw [Graph.Walk.support_reverse, List.mem_reverse] at hz
        exact (hwJ_sup z hz).elim Or.inl fun hzc ↦ Or.inr (hzc ▸ haP)
      have hwrev_ed : ∀ e ∈ wJ.reverse.edges, e ∈ subURetainedEdges J U := fun e he ↦ by
        rw [Graph.Walk.edges_reverse, List.mem_reverse] at he; exact hwJ_ed e he
      obtain ⟨pC, hpC_p, hpC_len, s', rC, hpC_eq, -⟩ :=
        subUChild_lift_pos_real_walk J hconn htwo hU haP wJ.reverse
          ((Graph.Walk.isPath_reverse wJ).mpr hwJ_p) hwrev_ed hwrev_sup
      let JC' := subUChild J hconn htwo hU true
      have huJC' : Sum.inl u' ∈ JC'.ordVerts :=
        (subUChild_ordVerts J hconn htwo hU true) ▸ Or.inl huU
      have heccC' : JC'.graph.ecc JC'.root ≤ R - 1 := by
        have := subUChild_ecc_add_one_le J hconn htwo hU true; dsimp only [JC']; omega
      have hdl_pC : JC'.graph.dist JC'.root (Sum.inl u') ≤ pC.length :=
        Graph.Walk.dist_le pC JC'.root_mem
      obtain ⟨qC, hqC, hqC_len, -⟩ :=
        lem_positive_root_path JC' heccC' huJC' hpC_p ⟨Sum.inl c, s', rC, Or.inl hpC_eq⟩
          (σ := 1 + wJ.length - JC'.graph.dist JC'.root (Sum.inl u'))
          (by rw [hpC_len, Graph.Walk.length_reverse]; omega)
      exact ⟨qC, hqC, hqC_len⟩
    obtain ⟨qC, hqC, hqC_len⟩ := hex_pos rule hrule
    have hqC_mono : boundI (R - 1) (JC.graph.dist JC.root (Sum.inl u')) +
        2 * (1 + wJ.length - JC.graph.dist JC.root (Sum.inl u')) ≤
        boundI (R - 1) (J.graph.dist J.root (Sum.inl u') - 1) +
          2 * (1 + wJ.length - (J.graph.dist J.root (Sum.inl u') - 1)) :=
      boundI_add_two_mul_sub_mono le_rfl huJC_pos hdzC (by omega)
    dsimp only [JC] at hqC_mono
    have hrestA : (rootedOrient true J).restrict (subA_le J) = subA_orient J := by
      rw [rootedOrient_case3 true J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
    have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU ho_U hb
    have hagree : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : V ⊕ ℕ},
        J.graph.IsLink e a' b' →
        (((rootedOrient true JC).tail ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U a' ∧
         ((rootedOrient true JC).head ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U b') →
        (((rootedOrient true J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a' ∧
         ((rootedOrient true J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b') := by
      intro e he heJ heC a' b' hl' h
      rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
      rw [rootedOrient_case3 true J hconn htwo]
      exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor true J)
        (subA_orient J) _ hU he heJ heC hl').mpr h
    have hglue_att : ∀ {s' : V ⊕ ℕ} (hs' : s' ∈ subUAtts J U) (rJ : J.graph.Walk (Sum.inl u') s'),
        rJ.FollowsOrientation (rootedOrient true J) → (∀ z ∈ rJ.support, z ∈ J.ordVerts) →
        ∃ q : J.graph.Walk (Sum.inl u') J.root, IsZeroReturn J (rootedOrient true J) q ∧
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
    have hq_ret : ∃ q : J.graph.Walk (Sum.inl u') J.root,
        IsZeroReturn J (rootedOrient true J) q ∧ q.length ≤ qC.length + 2 * R := by
      rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient true J)
          (rootedOrient true JC) hagree huU hqC with
        ⟨s', hs'0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
        ⟨s', hs'P, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, -⟩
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
    obtain ⟨q, hqz, hq_len⟩ := hq_ret
    have hII := boundI_pred_add_two_mul_sub_two hz2 hzR
    have hCI := boundC_pred_add_two_mul hz_pos hzR
    have hCI' := boundC_pred_add_one hz_pos hzR
    have hq_bd : q.length ≤ boundC R (J.graph.dist J.root (Sum.inl u')) -
        (2 * (ρ + J.graph.dist J.root (Sum.inl u') - D) - 5) := by
      omega
    exact ⟨q, hqz, hq_bd, hq_bd.trans (boundC_sub_saving_le_boundA_sub hzR)⟩

end AmbientSavingsHelpers

section AmbientSavingsMain
variable {V : Type*}

/-- Pointwise `ℋ` (`rootedOrient true J`) return improvement and uniform bound
`\eqref{eq:uniform-return}` of Lemma 3.5 (`new.tex` lines 273–293). -/
theorem lem_ambient_savings_H {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D)
    (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    ∃ q : J.graph.Walk u J.root,
      CandValid J (rootedOrient true J) R 0 u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) - (2 * (ρ + J.graph.dist J.root u - D) - 5) ∧
      q.length ≤ boundA R - (2 * (ρ + R - D) - 5) := by
  classical
  induction J using rooted_measure_induction generalizing C R u with
  | h J ih =>
    have hρD : ρ ≤ D := rho_le_D_of_ordVert hD hρ hu
    have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
      (J.connected.dist_le_ecc J.root_mem hv).trans hR
    have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist hu
    have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
    by_cases hzero_sav : 2 * (ρ + J.graph.dist J.root u - D) ≤ 5
    · obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec true J hR hu
      have hsav : 2 * (ρ + J.graph.dist J.root u - D) - 5 = 0 := by omega
      exact ⟨q, hq, by rw [hsav, Nat.sub_zero]; exact hq_C,
        (hq_C.trans (by omega)).trans (boundC_sub_saving_le_boundA_sub hzR)⟩
    · by_cases hlt_ecc : J.graph.ecc J.root < R
      · obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec true J le_rfl hu
        have hz_lt : J.graph.dist J.root u + 1 ≤ R := by
          have := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu); omega
        have hC_step := boundC_pred_add_two_mul_depth hz_lt
        have hC_mono : boundC (J.graph.ecc J.root) (J.graph.dist J.root u) ≤
            boundC (R - 1) (J.graph.dist J.root u) := boundC_mono_left (by omega)
        have hq_C' : q.length ≤ boundC R (J.graph.dist J.root u) -
            (2 * (ρ + J.graph.dist J.root u - D) - 5) := by
          have : 2 * (ρ + J.graph.dist J.root u - D) - 5 ≤ 2 * J.graph.dist J.root u := by omega
          omega
        exact ⟨q, candValid_mono (le_of_lt hlt_ecc) le_rfl hq, hq_C',
          hq_C'.trans (boundC_sub_saving_le_boundA_sub hzR)⟩
      · have hne : (rootNeighbors J).Nonempty := exists_mem_rootNeighbors_of_ordVert hu
        by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
        · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
          · obtain ⟨-, ⟨q, hq, hq_I, -⟩⟩ := rootedOrient_case2_extra true J hconn hv huniq hR hu
            have hq_C' := hq_I.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)
            exact ⟨q, hq, hq_C', hq_C'.trans (boundC_sub_saving_le_boundA_sub hzR)⟩
          · obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ :=
              rootedOrient_case3_extra true J hconn htwo hR hu
            by_cases hhave : HasPosGeodesic J u ∨ isBlueLabel J (branchRoot J u) ∨
                (u ∈ V(subA J) ∧ 2 ≤ J.graph.dist J.root u)
            · have hq_C' := (hq_I hhave).trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)
              exact ⟨q, hq, hq_C', hq_C'.trans (boundC_sub_saving_le_boundA_sub hzR)⟩
            · push Not at hhave
              have hz3 : 3 ≤ ρ + J.graph.dist J.root u - D := by omega
              have hz2 : 2 ≤ J.graph.dist J.root u := by omega
              have huA : u ∉ V(subA J) := fun h ↦ by have := hhave.2.2 h; omega
              have hu_nr : u ≠ J.root := ((mem_ordVerts_iff J).mp hu).2.1
              have ho : isOtherRedLabel J (branchRoot J u) := by
                rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
                    (branchRoot_mem_rootNeighbors J (J.ordVerts_subset hu) hu_nr) with hr | hb
                · rcases (isRedLabel_def J _).mp hr with hm | ho
                  · exact (hhave.1 ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mp hm)).elim
                  · exact ho
                · exact (hhave.2.1 hb).elim
              have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
                simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
              let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
              let U := Comp.1
              have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := Comp.2
              have huU : u ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self huD
              have ho_U : isOtherRedComp J U := by
                rcases subU_comp_color_cases J hconn htwo hU with hm | hoU | hb
                · exact (isMainArmLabel_not_isOtherRedLabel J (hm u (Or.inl huU)) ho).elim
                · exact hoU
                · exact (isRedLabel_disjoint_isBlueLabel J
                    ⟨(isRedLabel_def J _).mpr (Or.inr ho),
                      ((isBlueComp_def J U).mp hb u (Or.inl huU)).1⟩).elim
              obtain ⟨q', hq'z, hq'C, hq'A⟩ := case3_otherRed_return_H hA hG hconn htwo hD hρ
                hR hR_lt hlam hu huA hU huU ho_U
              exact ⟨q', isZeroReturn_candValid J hq'z, hq'C, hq'A⟩
        · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
            simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu,
              ((mem_ordVerts_iff J).mp hu).2.1]
          let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
          let K := Comp.1
          have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := Comp.2
          have huK : u ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self huD
          have huC : u ∈ (case1Child J hK).ordVerts := (case1Child_ordVerts J hK) ▸ ⟨hu, huK⟩
          have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
            rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
          obtain ⟨qK, hqK, hqK_C, hqK_A⟩ := ih (case1Child J hK)
            (case1Child_rootedMeasure_lt J hconn hK) (case1Child_isAmbientAux hA hK)
            heccK hR_lt hlam huC
          have hrest : (rootedOrient true J).restrict (case1Child_le J hK) =
              rootedOrient true (case1Child J hK) := by
            rw [rootedOrient_case1 true J hne hconn]; exact case1_glueOrientation_restrict ..
          have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root u =
              J.graph.dist J.root u := by
            rw [case1Child_root, case1Child_dist J hK (by
              rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
          exact ⟨(qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK),
            case1_candValid_mapLe J hK hrest huK hqK,
            by simpa [hd_eq] using hqK_C, by simpa using hqK_A⟩

/-- Lemma 3.5 (`\label{lem:ambient-savings}`, `new.tex` lines 272–301): in either `𝒞`
(`isH = false`) or `ℋ` (`isH = true`), both ordinary directions satisfy `A_R - g` with
`g = (2(ρ + R - D) - 7)_+`, positive returns simultaneously satisfy `I_R(z)`, `W_R(w)`, and
`F_R - g`, and in `ℋ` the return bound improves to `C_R(z) - (2(ρ + z - D) - 5)_+`. -/
theorem lem_ambient_savings (isH : Bool) {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D)
    (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let oJ := rootedOrient isH J
    let z := J.graph.dist J.root u
    let g := 2 * (ρ + R - D) - 7
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation oJ ∧
      p.length ≤ boundC R z ∧ p.length ≤ boundA R - g ∧
      (HasPosGeodesic J u → p.length ≤ boundI R z)) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J oJ R g u q ∧
      q.length ≤ boundC R z ∧ q.length ≤ boundA R - g ∧
      (HasPosGeodesic J u → q.length ≤ boundI R z) ∧
      (isH = true → q.length ≤ boundC R z - (2 * (ρ + z - D) - 5))) := by
  classical
  induction J using rooted_measure_induction generalizing isH C R u with
  | h J ih =>
    dsimp only
    have hρD : ρ ≤ D := rho_le_D_of_ordVert hD hρ hu
    have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
      (J.connected.dist_le_ecc J.root_mem hv).trans hR
    have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist hu
    have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
    have hR1 : 1 ≤ R := hz_pos.trans hzR
    have hg_le : 2 * (ρ + R - D) - 7 ≤ 2 * R - 7 := by omega
    by_cases hlt_ecc : J.graph.ecc J.root < R
    · obtain ⟨⟨p, hp_p, hp_fo, hp_C, hp_I⟩, ⟨q, hq_c, hq_C, hq_I⟩⟩ :=
        rootedOrient_spec isH J le_rfl hu
      have hR'_le : J.graph.ecc J.root ≤ R - 1 := by omega
      have hA_step := boundA_pred_add_two_mul hR1
      have hA_mono : boundA (J.graph.ecc J.root) ≤ boundA (R - 1) := boundA_mono hR'_le
      have hC_mono : boundC (J.graph.ecc J.root) (J.graph.dist J.root u) ≤
          boundC R (J.graph.dist J.root u) := boundC_mono_left (le_of_lt hlt_ecc)
      have hI_mono : boundI (J.graph.ecc J.root) (J.graph.dist J.root u) ≤
          boundI R (J.graph.dist J.root u) := boundI_mono_left (le_of_lt hlt_ecc)
      have hp_A' : p.length ≤ boundA (J.graph.ecc J.root) :=
        hp_C.trans (boundC_le_boundA (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)))
      have hp_A : p.length ≤ boundA R - (2 * (ρ + R - D) - 7) := by omega
      have hq_A' : q.length ≤ boundA (J.graph.ecc J.root) :=
        hq_C.trans (boundC_le_boundA (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)))
      have hq_A : q.length ≤ boundA R - (2 * (ρ + R - D) - 7) := by omega
      have hz_lt : J.graph.dist J.root u + 1 ≤ R := by
        have := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu); omega
      have hC_step := boundC_pred_add_two_mul_depth hz_lt
      have hC_mono' : boundC (J.graph.ecc J.root) (J.graph.dist J.root u) ≤
          boundC (R - 1) (J.graph.dist J.root u) := boundC_mono_left hR'_le
      have hq_C' : q.length ≤ boundC R (J.graph.dist J.root u) -
          (2 * (ρ + J.graph.dist J.root u - D) - 5) := by
        have : 2 * (ρ + J.graph.dist J.root u - D) - 5 ≤ 2 * J.graph.dist J.root u := by omega
        omega
      exact ⟨⟨p, hp_p, hp_fo, hp_C.trans hC_mono, hp_A, fun hp ↦ (hp_I hp).trans hI_mono⟩,
        ⟨q, candValid_of_lt_ecc hlt_ecc hg_le hq_c, hq_C.trans hC_mono, hq_A,
          fun hp ↦ (hq_I hp).trans hI_mono, fun _ ↦ hq_C'⟩⟩
    · have hne : (rootNeighbors J).Nonempty := exists_mem_rootNeighbors_of_ordVert hu
      by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
      · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
        · obtain ⟨e₁, e₂, h₁, h₂, hne', harm, heq⟩ := rootedOrient_case2 isH J hconn hv huniq
          by_cases huv : u = v
          · subst huv
            have hd1 : J.graph.dist J.root u = 1 := dist_eq_one_of_mem_rootNeighbors J hv
            have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne'
              (rootedOrient true (case2Child J hconn hv huniq))
            have hp_p : h₁.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₁).mpr h₁.ne
            have hq_p : h₂.symm.toWalk.IsPath :=
              (Graph.IsLink.isPath_toWalk_iff h₂.symm).mpr h₂.symm.ne
            have hp_len : h₁.toWalk.length = 1 := Graph.IsLink.length_toWalk h₁
            have hq_len : h₂.symm.toWalk.length = 1 := Graph.IsLink.length_toWalk h₂.symm
            have h1_I : 1 ≤ boundI R (J.graph.dist J.root u) := by rw [hd1, boundI_one]
            have h1_C : 1 ≤ boundC R (J.graph.dist J.root u) := by rw [hd1, boundC_one]; omega
            have h1_A : 1 ≤ boundA R - (2 * (ρ + R - D) - 7) := by
              have := (core_vertex_tail_bounds_of_le (w := 1) hR1 hg_le).1; omega
            have h1_F : (1 : ℤ) ≤ (boundF R : ℤ) - ↑(2 * (ρ + R - D) - 7) := by
              have := (core_vertex_tail_bounds_of_le (w := 1) hR1 hg_le).2.1; omega
            have h1_W : 1 ≤ boundW R (J.graph.dist J.root u) := by
              rw [hd1, boundW_one hR1]
              have := (core_vertex_tail_bounds_of_le (w := 1) hR1 hg_le).2.1; omega
            have hq_cand : CandValid J (rootedOrient isH J) R (2 * (ρ + R - D) - 7) u
                h₂.symm.toWalk := by
              rw [heq, candValid_def]; refine ⟨hq_p, hlks.2, ?_⟩
              by_cases htar : u ∈ J.armTargets
              · right
                have hsec_rev : h₂.symm.toWalk =
                    Graph.Walk.nil.append (J.secArm u htar).reverse := by
                  rw [(harm htar).2, Graph.IsLink.reverse_toWalk, Graph.Walk.nil_append]
                have hpos := (isPosReturn_def J _ h₂.symm.toWalk u).mpr
                  ⟨hq_p, hlks.2, htar, .nil, Or.inr hsec_rev, by simp, fun z hz ↦ by
                    simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
                exact ⟨u, hpos, hq_len ▸ h1_I, hq_len ▸ h1_W, by rw [hq_len]; exact h1_F⟩
              · left
                have he_ord : e₂ ∈ J.ordEdges := (mem_ordEdges_iff J).mpr ⟨h₂.edge_mem, fun hm ↦ by
                  obtain ⟨s, hs, _⟩ := (mem_armEdges_iff J).mp hm
                  exact htar ((mem_singleton_iff.mp (case2_armTargets_subset J hv huniq hs)) ▸ hs)⟩
                obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl he_ord
                exact (isZeroReturn_def J _ h₂.symm.toWalk).mpr
                  ⟨hq_p, hlks.2, e₀, u, h₂.symm, .nil, (Graph.Walk.nil_append _).symm, hu,
                    fun z hz ↦ by
                      simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
            have h1_sav : 1 ≤ boundC R (J.graph.dist J.root u) -
                (2 * (ρ + J.graph.dist J.root u - D) - 5) := by
              have : 2 * (ρ + J.graph.dist J.root u - D) - 5 = 0 := by rw [hd1]; omega
              omega
            exact ⟨⟨h₁.toWalk, hp_p, heq ▸ hlks.1, by omega, by omega, fun _ ↦ by omega⟩,
              ⟨h₂.symm.toWalk, hq_cand, by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩⟩
          · obtain ⟨v₀, hv₀⟩ := case2_rootNeighbor_inl J hv huniq
            have hAC := case2Child_isAmbientAux hA hconn hv huniq hv₀
            have huC : u ∈ (case2Child J hconn hv huniq).ordVerts := by
              have h1 := hA.ordVerts_eq ▸ hu
              have h2 : u ∈ Sum.inl '' (C \ {v₀}) := by
                rcases h1 with ⟨x, hxC, rfl⟩ | huT
                · exact ⟨x, ⟨hxC, fun h ↦ huv (hv₀ ▸ congrArg Sum.inl h)⟩, rfl⟩
                · exact (huv (mem_singleton_iff.mp (case2_armTargets_subset J hv huniq huT))).elim
              rw [hAC.ordVerts_eq]; exact Or.inl h2
            have heccC : (case2Child J hconn hv huniq).graph.ecc
                (case2Child J hconn hv huniq).root ≤ R - 1 := by
              rw [case2Child_root]; have := case2Child_ecc_add_one J hconn hv huniq; omega
            have hdC : (case2Child J hconn hv huniq).graph.dist
                (case2Child J hconn hv huniq).root u = J.graph.dist J.root u - 1 := by
              rw [case2Child_root]
              have := case2Child_dist J hconn hv huniq (by
                rw [case2Child_graph, Graph.vertexSet_deleteVerts]
                exact ⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩)
              omega
            obtain ⟨⟨pC, hpC, hfoC, hlenC, -⟩, -⟩ :=
              rootedOrient_spec true (case2Child J hconn hv huniq) heccC huC
            rw [hdC] at hlenC
            have hpA : (pC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
              have := hlenC.trans (boundC_le_boundA (by omega)); omega
            obtain ⟨hp, hfo_p, -, hI_p, -⟩ := case2_restore_input J hconn hv huniq h₁ h₂ hne'
              (rootedOrient true (case2Child J hconn hv huniq)) u hu pC hpC hfoC hlenC hpA hR1 hzR
            have hqC_ex : ∃ qC : (case2Child J hconn hv huniq).graph.Walk u
                  (case2Child J hconn hv huniq).root,
                qC.IsPath ∧
                qC.FollowsOrientation (rootedOrient true (case2Child J hconn hv huniq)) ∧
                qC.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) ∧
                (qC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - ↑(2 * (ρ + R - D) - 7) := by
              by_cases hlamC : D ≤ ρ + (R - 1)
              · obtain ⟨qC, hqC_c, hqC_C, hqC_A⟩ :=
                  lem_ambient_savings_H hAC hG hD hρ heccC (by omega) hlamC huC
                have hqCd := (candValid_def _ _ _ _ _ qC).mp hqC_c
                have hC_m : boundC (R - 1) ((case2Child J hconn hv huniq).graph.dist
                    (case2Child J hconn hv huniq).root u) -
                    (2 * (ρ + (case2Child J hconn hv huniq).graph.dist
                      (case2Child J hconn hv huniq).root u - D) - 5) ≤
                    boundC (R - 1) (J.graph.dist J.root u - 1) := by
                  rw [hdC]; exact Nat.sub_le _ _
                have hA_eq : 2 * (ρ + (R - 1) - D) - 5 = 2 * (ρ + R - D) - 7 := by omega
                have hgC_le : 2 * (ρ + R - D) - 7 ≤ boundA (R - 1) :=
                  boundA_pred_sub_ge_zero hR1 hg_le
                rw [hA_eq] at hqC_A
                zify [hgC_le] at hqC_A
                exact ⟨qC, hqCd.1, hqCd.2.1, hqC_C.trans hC_m, hqC_A⟩
              · obtain ⟨-, ⟨qC, hqC_c, hqC_C, -⟩⟩ :=
                  rootedOrient_spec true (case2Child J hconn hv huniq) heccC huC
                have hqCd := (candValid_def _ _ _ _ _ qC).mp hqC_c
                have hg0 : 2 * (ρ + R - D) - 7 = 0 := by omega
                rw [hdC] at hqC_C
                have hA' := hqC_C.trans (boundC_le_boundA (by omega))
                exact ⟨qC, hqCd.1, hqCd.2.1, hqC_C, by
                  rw [hg0, Nat.cast_zero, sub_zero]; exact Int.ofNat_le.mpr hA'⟩
            obtain ⟨qC, hqC_p, hqC_fo, hqC_C, hqC_A⟩ := hqC_ex
            obtain ⟨hq_c, -, hI_q, -⟩ := case2_restore_return J hconn hv huniq h₁ h₂ hne' harm
              (rootedOrient true (case2Child J hconn hv huniq)) u hu qC hqC_p hqC_fo hqC_C
              hqC_A hR1 hzR
            have hq_C := hI_q.trans (boundI_le_boundC hz_pos hzR)
            have hq_A := (hI_q.trans (boundI_le_boundF hz_pos hzR)).trans
              (boundF_le_boundA_sub hR1 hg_le)
            have hq_sav := hI_q.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)
            exact ⟨⟨_, hp, heq ▸ hfo_p, hI_p.trans (boundI_le_boundC hz_pos hzR),
                (hI_p.trans (boundI_le_boundF hz_pos hzR)).trans (boundF_le_boundA_sub hR1 hg_le),
                fun _ ↦ hI_p⟩,
              ⟨_, heq ▸ hq_c, hq_C, hq_A, fun _ ↦ hI_q, fun _ ↦ hq_sav⟩⟩
        · have hrestA : (rootedOrient isH J).restrict (subA_le J) = subA_orient J := by
            rw [rootedOrient_case3 isH J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
          by_cases huA : u ∈ V(subA J)
          · let p := (subAFixedInput J huA).mapLe (subA_le J)
            have hplen : p.length = (subAFixedInput J huA).length := Graph.Walk.length_mapLe ..
            have hp_spec := subAFixedInput_length_le J huA hR_all
            have hp_A : p.length ≤ boundA R - (2 * (ρ + R - D) - 7) := by
              have h2R := two_mul_le_boundA_sub hR1 hg_le
              have hne_r : u ≠ J.root := ((mem_ordVerts_iff J).mp hu).2.1
              have hbd := hp_spec.2.2.1 hne_r
              omega
            have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
                p.FollowsOrientation (rootedOrient isH J) ∧
                p.length ≤ boundC R (J.graph.dist J.root u) ∧
                p.length ≤ boundA R - (2 * (ρ + R - D) - 7) ∧
                (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) :=
              ⟨p, (Graph.Walk.isPath_mapLe ..).mpr (subAFixedInput_isPath J huA),
                followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                  (subAFixedInput_followsOrientation J huA), hplen ▸ hp_spec.2.2.2.1, hp_A,
                fun hpos ↦ hplen ▸ hp_spec.2.2.2.2 (Or.inl ((isRedLabel_def J _).mpr (Or.inl
                  ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos))))⟩
            let q := (subAFixedReturn J huA).mapLe (subA_le J)
            have hq_p : q.IsPath := (Graph.Walk.isPath_mapLe ..).mpr (subAFixedReturn_isPath J huA)
            have hq_fo : q.FollowsOrientation (rootedOrient isH J) :=
              followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                (subAFixedReturn_followsOrientation J huA)
            have hqlen : q.length = (subAFixedReturn J huA).length := Graph.Walk.length_mapLe ..
            have hq_spec := subAFixedReturn_length_le J huA hR_all
            have hq_A : q.length ≤ boundA R - (2 * (ρ + R - D) - 7) := by
              have h2R := two_mul_le_boundA_sub hR1 hg_le
              have hne_r : u ≠ J.root := ((mem_ordVerts_iff J).mp hu).2.1
              have hbd := hq_spec.2.2.1 hne_r
              omega
            have hq_cand : CandValid J (rootedOrient isH J) R (2 * (ρ + R - D) - 7) u q := by
              rw [candValid_def]; refine ⟨hq_p, hq_fo, ?_⟩
              by_cases htar : u ∈ J.armTargets
              · right
                have hsec : q = (J.secArm u htar).reverse := by
                  dsimp only [q]; rw [subAFixedReturn_armTarget J htar]; exact mapLe_transfer ..
                have hql_eq : q.length = J.graph.dist J.root u :=
                  hqlen.trans (hq_spec.2.1 (Or.inr htar))
                have hI : q.length ≤ boundI R (J.graph.dist J.root u) :=
                  hqlen.symm ▸ hq_spec.2.2.2.2.1 (Or.inr (Or.inl htar))
                have hW : q.length ≤ boundW R (J.graph.dist J.root u) :=
                  hqlen.symm ▸ hq_spec.2.2.2.2.2 htar
                have hF : (q.length : ℤ) ≤ (boundF R : ℤ) - ↑(2 * (ρ + R - D) - 7) := by
                  have hcf := (core_vertex_tail_bounds_of_le hzR hg_le).2.1
                  omega
                refine ⟨u, (isPosReturn_def J _ q u).mpr ⟨hq_p, hq_fo, htar, .nil,
                  Or.inr (by simpa using hsec), by simp, fun z hz ↦ by
                    simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩,
                  hI, hW, hF⟩
              · left
                obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
                  subAFixedReturn_ordRootEdge_ordVerts J huA hu htar
                refine (isZeroReturn_def J (rootedOrient isH J) q).mpr
                  ⟨hq_p, hq_fo, e₀, y₀, h₀.mono (subA_le J), rA.mapLe (subA_le J), ?_, hy₀,
                    fun z hz ↦ by
                      rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hrA_ord z hz⟩
                apply Graph.Walk.ext_edges
                have he := congrArg Graph.Walk.edges hpr
                simp [q, Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, he]
            have hq_I : HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u) :=
              fun hpos ↦ by
                rw [hqlen]; apply hq_spec.2.2.2.2.1
                by_cases htar : u ∈ J.armTargets
                · exact Or.inr (Or.inl htar)
                · exact Or.inr (Or.inr (subAFixedReturn_isMainArm_not_armTarget_ge_two J hu htar
                    ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)))
            have hq_sav : isH = true → q.length ≤ boundC R (J.graph.dist J.root u) -
                (2 * (ρ + J.graph.dist J.root u - D) - 5) := fun _ ↦ by
              by_cases hz2 : 2 ≤ J.graph.dist J.root u
              · have hI := hqlen.symm ▸ hq_spec.2.2.2.2.1 (Or.inr (Or.inr hz2))
                exact hI.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)
              · have hz1 : J.graph.dist J.root u = 1 := by omega
                have h0 : 2 * (ρ + J.graph.dist J.root u - D) - 5 = 0 := by rw [hz1]; omega
                rw [h0, Nat.sub_zero]; exact hqlen ▸ hq_spec.2.2.2.1
            exact ⟨hp_in, ⟨q, hq_cand, hqlen ▸ hq_spec.2.2.2.1, hq_A, hq_I, hq_sav⟩⟩
          · have hz2 : 2 ≤ J.graph.dist J.root u := notMem_subA_depth_two J hconn htwo hu huA
            have hR2 : 2 ≤ R := hz2.trans hzR
            have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
              simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
            let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
            let U := Comp.1
            have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := Comp.2
            have huU : u ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self huD
            let rule := subU_ruleFor isH J U
            let JC := subUChild J hconn htwo hU rule
            have hAC := subUChild_isAmbientAux hA hconn htwo hU rule
            have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl huU
            have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
              have := subUChild_ecc_add_one_le J hconn htwo hU rule; dsimp only [JC]; omega
            have hdzC : JC.graph.dist JC.root u ≤ J.graph.dist J.root u - 1 :=
              (subUChild_dist_le J hconn htwo hU rule (Or.inl huU)).1
            have huJC_pos : 1 ≤ JC.graph.dist JC.root u := ord_pos_dist huJC
            have hagree : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
                ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : V ⊕ ℕ},
                J.graph.IsLink e a' b' →
                (((subU_compOrient J U (rootedOrient true JC)).tail ⟨e, heC⟩ : V ⊕ ℕ) =
                    mapSubUVert J U a' ∧
                 ((subU_compOrient J U (rootedOrient true JC)).head ⟨e, heC⟩ : V ⊕ ℕ) =
                    mapSubUVert J U b') →
                (((rootedOrient isH J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a' ∧
                 ((rootedOrient isH J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b') := by
              intro e he heJ heC a' b' hl h
              rw [rootedOrient_case3 isH J hconn htwo]
              exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor isH J)
                (subA_orient J) _ hU he heJ heC hl).mpr h
            have hchild_H : ∃ qU : JC.graph.Walk u JC.root,
                CandValid JC (rootedOrient true JC) (R - 1) 0 u qU ∧
                qU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) ∧
                qU.length ≤ boundA (R - 1) - (2 * (ρ + R - D) - 7) := by
              by_cases hlamC : D ≤ ρ + (R - 1)
              · obtain ⟨qU, hqU, hqU_C, hqU_A⟩ :=
                  lem_ambient_savings_H hAC hG hD hρ heccC (by omega) hlamC huJC
                have hC_m : boundC (R - 1) (JC.graph.dist JC.root u) -
                    (2 * (ρ + JC.graph.dist JC.root u - D) - 5) ≤
                    boundC (R - 1) (J.graph.dist J.root u - 1) :=
                  (Nat.sub_le _ _).trans (boundC_mono_right hdzC (by omega))
                have hg_eq : 2 * (ρ + (R - 1) - D) - 5 = 2 * (ρ + R - D) - 7 := by omega
                exact ⟨qU, hqU, hqU_C.trans hC_m, hg_eq ▸ hqU_A⟩
              · obtain ⟨-, ⟨qU, hqU, hqU_C, -⟩⟩ := rootedOrient_spec true JC heccC huJC
                have hC_m : boundC (R - 1) (JC.graph.dist JC.root u) ≤
                    boundC (R - 1) (J.graph.dist J.root u - 1) :=
                  boundC_mono_right hdzC (by omega)
                have hg0 : 2 * (ρ + R - D) - 7 = 0 := by omega
                exact ⟨qU, hqU, hqU_C.trans hC_m, by
                  rw [hg0, Nat.sub_zero]
                  exact (hqU_C.trans hC_m).trans (boundC_le_boundA (by omega))⟩
            have hglue_zero : ∀ {s : V ⊕ ℕ} (hsA : s ∈ subUAtts J U) (rJ : J.graph.Walk u s),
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
                (isZeroReturn_def J (rootedOrient isH J) _).mpr
                  ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩, by simpa [hpr] using hlen⟩
            rcases subU_comp_color_cases J hconn htwo hU with hmain | hother | hblue
            · have hnb : ¬ isBlueComp J U := fun hb ↦ isMainArmComp_not_isBlueComp J hU hmain hb
              have hno : ¬ isOtherRedComp J U :=
                fun ho ↦ isMainArmComp_not_isOtherRedComp J hU hmain ho
              have hr1 : rule = false := by
                dsimp only [rule]; rw [Bool.eq_false_iff, ne_eq, subU_ruleFor_true_iff]
                exact fun h ↦ hno h.2
              have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
                  p.FollowsOrientation (rootedOrient isH J) ∧
                  p.length ≤ boundC R (J.graph.dist J.root u) ∧
                  p.length ≤ boundA R - (2 * (ρ + R - D) - 7) ∧
                  (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) := by
                obtain ⟨⟨p, hp_p, hp_fo, -, hp_I⟩, -⟩ :=
                  rootedOrient_case3_extra isH J hconn htwo hR hu
                have hp_I' := hp_I (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mp
                  (hmain u (Or.inl huU))))
                exact ⟨p, hp_p, hp_fo, hp_I'.trans (boundI_le_boundC hz_pos hzR),
                  (hp_I'.trans (boundI_le_boundF hz_pos hzR)).trans
                    (boundF_le_boundA_sub hR1 hg_le),
                  fun _ ↦ hp_I'⟩
              obtain ⟨qU, hqU, hqU_C, hqU_A⟩ := hchild_H
              have hagree' : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
                  ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : V ⊕ ℕ},
                  J.graph.IsLink e a' b' →
                  (((rootedOrient true JC).tail ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U a' ∧
                   ((rootedOrient true JC).head ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U b') →
                  (((rootedOrient isH J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a' ∧
                   ((rootedOrient isH J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b') := by
                intro e he heJ heC a' b' hl h
                rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
                exact hagree he heJ heC hl h
              have hq_ret : ∃ q : J.graph.Walk u J.root,
                  CandValid J (rootedOrient isH J) R (2 * (ρ + R - D) - 7) u q ∧
                  q.length ≤ boundC R (J.graph.dist J.root u) ∧
                  q.length ≤ boundA R - (2 * (ρ + R - D) - 7) ∧
                  (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u)) ∧
                  (isH = true → q.length ≤ boundC R (J.graph.dist J.root u) -
                    (2 * (ρ + J.graph.dist J.root u - D) - 5)) := by
                rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient isH J)
                    (rootedOrient true JC) hagree' huU hqU with
                  ⟨s, hs0, rJ, hrJ_p, hrJ_fo, hrJ_ord, hrJ_len⟩ |
                  ⟨s, hsP, rJ, hrJ_p, hrJ_fo, hrJ_ord, hrJ_len, hI_U, hW_U, -⟩
                · obtain ⟨hsT, -⟩ := subUZeroAtts_redMain_armTargets J hconn htwo hU hmain hs0
                  have hsec_fo : (J.secArm s hsT).reverse.FollowsOrientation
                      (rootedOrient isH J) := by
                    have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                      (subA_orient_arms J hsT).2
                    have h2 : (((J.secArm s hsT).reverse.transfer (subA_le J) fun e he ↦
                        subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hsT, Or.inr
                          (List.mem_reverse.mp
                            (Graph.Walk.edges_reverse (J.secArm s hsT) ▸ he))⟩)).mapLe
                        (subA_le J)) = (J.secArm s hsT).reverse := mapLe_transfer ..
                    exact h2 ▸ h1
                  obtain ⟨hqp, hqfo, hqlen⟩ :=
                    subUChild_glue_return_arm J hsT rJ hrJ_p hrJ_fo hrJ_ord (Or.inr rfl) hsec_fo
                  have hs1 := subUZeroAtts_dist hs0
                  have hC1 := boundC_pred_add_one hz_pos hzR
                  have hq_I : (rJ.append (J.secArm s hsT).reverse).length ≤
                      boundI R (J.graph.dist J.root u) := by omega
                  have hA1 := boundA_pred_add_one hR1
                  have hgA := boundA_pred_sub_ge_zero hR1 hg_le
                  have hW1 := boundW_one hR1
                  have hq_W : (rJ.append (J.secArm s hsT).reverse).length ≤
                      boundW R (J.graph.dist J.root s) := by
                    have hA_bd : qU.length ≤ boundA (R - 1) := hqU_A.trans (Nat.sub_le _ _)
                    rw [hs1]; omega
                  have hq_F : ((rJ.append (J.secArm s hsT).reverse).length : ℤ) ≤
                      (boundF R : ℤ) - ↑(2 * (ρ + R - D) - 7) := by
                    rw [hqlen, hs1, hrJ_len]
                    have hgb : 2 * (ρ + R - D) - 7 ≤ boundF R := by omega
                    have hnat : qU.length + 1 ≤ boundF R - (2 * (ρ + R - D) - 7) := by omega
                    zify [hgb] at hnat; exact hnat
                  have hpos_r : IsPosReturn J (rootedOrient isH J)
                      (rJ.append (J.secArm s hsT).reverse) s :=
                    (isPosReturn_def J (rootedOrient isH J) _ s).mpr
                      ⟨hqp, hqfo, hsT, rJ, Or.inr rfl, hrJ_p, hrJ_ord⟩
                  exact ⟨rJ.append (J.secArm s hsT).reverse,
                    (candValid_def J (rootedOrient isH J) R _ u _).mpr
                      ⟨hqp, hqfo, Or.inr ⟨s, hpos_r, hq_I, hq_W, hq_F⟩⟩,
                    hq_I.trans (boundI_le_boundC hz_pos hzR),
                    (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans
                      (boundF_le_boundA_sub hR1 hg_le),
                    fun _ ↦ hq_I, fun _ ↦ hq_I.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)⟩
                · have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU
                    (Or.inr (subUPosAtts_mem_att hsP))
                  have hw2 := subUPosAtts_dist hsP
                  have hwR := hR_all s (J.ordVerts_subset hs_ord)
                  have hI_mono : boundI (R - 1) (JC.graph.dist JC.root u) ≤
                      boundI (R - 1) (J.graph.dist J.root u - 1) :=
                    boundI_mono_right huJC_pos hdzC (by omega)
                  have hI_U' : qU.length ≤ boundI (R - 1) (J.graph.dist J.root u - 1) :=
                    le_trans hI_U hI_mono
                  have harml : subUArmLen J rule s = J.graph.dist J.root s - 1 := by
                    rw [hr1, subUArmLen_false]
                  rw [harml] at hrJ_len
                  have hI_step := boundI_pred_add_two_mul_sub_two hz2 hzR
                  by_cases htar : s ∈ J.armTargets
                  · have hsec_fo : (J.secArm s htar).reverse.FollowsOrientation
                        (rootedOrient isH J) := by
                      have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                        (subA_orient_arms J htar).2
                      have h2 : (((J.secArm s htar).reverse.transfer (subA_le J) fun e he ↦
                          subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, htar, Or.inr
                            (List.mem_reverse.mp
                              (Graph.Walk.edges_reverse (J.secArm s htar) ▸ he))⟩)).mapLe
                          (subA_le J)) = (J.secArm s htar).reverse := mapLe_transfer ..
                      exact h2 ▸ h1
                    obtain ⟨hqp, hqfo, hqlen⟩ :=
                      subUChild_glue_return_arm J htar rJ hrJ_p hrJ_fo hrJ_ord (Or.inr rfl) hsec_fo
                    have hdC : JC.graph.dist JC.root s = J.graph.dist J.root s - 1 :=
                      (subUChild_dist_le J hconn htwo hU rule (Or.inr hsP)).2 hr1
                    have hW_U' : qU.length ≤ boundW (R - 1) (J.graph.dist J.root s - 1) :=
                      hdC ▸ hW_U
                    have hq_I : (rJ.append (J.secArm s htar).reverse).length ≤
                        boundI R (J.graph.dist J.root u) := by omega
                    have hq_W : (rJ.append (J.secArm s htar).reverse).length ≤
                        boundW R (J.graph.dist J.root s) := by
                      have := boundW_pred_add_one hw2 hwR; omega
                    have hq_F : ((rJ.append (J.secArm s htar).reverse).length : ℤ) ≤
                        (boundF R : ℤ) - ↑(2 * (ρ + R - D) - 7) := by
                      have hW2 : boundW R (J.graph.dist J.root s) ≤ boundW R 2 :=
                        boundW_anti_right hw2
                      have hWF := boundW_two_le_boundF_sub hR2 hg_le
                      omega
                    have hpos_r : IsPosReturn J (rootedOrient isH J)
                        (rJ.append (J.secArm s htar).reverse) s :=
                      (isPosReturn_def J (rootedOrient isH J) _ s).mpr
                        ⟨hqp, hqfo, htar, rJ, Or.inr rfl, hrJ_p, hrJ_ord⟩
                    exact ⟨rJ.append (J.secArm s htar).reverse,
                      (candValid_def J (rootedOrient isH J) R _ u _).mpr
                        ⟨hqp, hqfo, Or.inr ⟨s, hpos_r, hq_I, hq_W, hq_F⟩⟩,
                      hq_I.trans (boundI_le_boundC hz_pos hzR),
                      (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans
                        (boundF_le_boundA_sub hR1 hg_le),
                      fun _ ↦ hq_I,
                      fun _ ↦ hq_I.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)⟩
                  · have hs_subA := subUAtts_mem_subA (subUPosAtts_mem_att hsP)
                    obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
                      subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord htar
                    obtain ⟨h₀J, w, -, hpath, hfo, hlen, hw_ord⟩ :=
                      subUChild_glue_zero_return J hrestA rJ hrJ_fo hrJ_ord h₀ rA
                        (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
                    have hA_len := (subAFixedReturn_length_le J hs_subA hR_all).2.2.1
                      ((mem_ordVerts_iff J).mp hs_ord).2.1
                    have hq_I : (w.append h₀J.toWalk).length ≤
                        boundI R (J.graph.dist J.root u) := by
                      rw [← hpr] at hlen; omega
                    have hzero : IsZeroReturn J (rootedOrient isH J) (w.append h₀J.toWalk) :=
                      (isZeroReturn_def J (rootedOrient isH J) _).mpr
                        ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩
                    exact ⟨w.append h₀J.toWalk, isZeroReturn_candValid J hzero,
                      hq_I.trans (boundI_le_boundC hz_pos hzR),
                      (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans
                        (boundF_le_boundA_sub hR1 hg_le),
                      fun _ ↦ hq_I,
                      fun _ ↦ hq_I.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)⟩
              exact ⟨hp_in, hq_ret⟩
            · have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU hother hb
              obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp hother
              have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ by
                have hm := (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp
                exact isMainArmLabel_not_isOtherRedLabel J hm (hall u (Or.inl huU) ▸ hv₀)
              have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
                  p.FollowsOrientation (rootedOrient isH J) ∧
                  p.length ≤ boundC R (J.graph.dist J.root u) ∧
                  p.length ≤ boundA R - (2 * (ρ + R - D) - 7) ∧
                  (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) := by
                cases isH
                · obtain ⟨⟨p, hp_p, hp_fo, -, hp_I⟩, -⟩ :=
                    rootedOrient_case3_extra false J hconn htwo hR hu
                  have hp_I' := hp_I (Or.inr (Or.inl ⟨rfl, hall u (Or.inl huU) ▸ hv₀⟩))
                  exact ⟨p, hp_p, hp_fo, hp_I'.trans (boundI_le_boundC hz_pos hzR),
                    (hp_I'.trans (boundI_le_boundF hz_pos hzR)).trans
                      (boundF_le_boundA_sub hR1 hg_le), fun h ↦ (hnpos h).elim⟩
                · have hr_true : rule = true := (subU_ruleFor_true_iff true J U).mpr ⟨rfl, hother⟩
                  have hpU_ex : ∃ pU : JC.graph.Walk JC.root u,
                      pU.IsPath ∧ pU.FollowsOrientation (rootedOrient true JC) ∧
                      pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1) ∧
                      pU.length ≤ boundA (R - 1) - (2 * (ρ + (R - 1) - D) - 7) := by
                    by_cases hlamC : D ≤ ρ + (R - 1)
                    · obtain ⟨⟨pU, hpU, hfoU, hC_pU, hA_pU, -⟩, -⟩ := ih JC
                        (subUChild_rootedMeasure_lt J hconn htwo hU rule) true hAC heccC (by omega)
                        hlamC huJC
                      exact ⟨pU, hpU, hfoU, hC_pU.trans (boundC_mono_right hdzC (by omega)), hA_pU⟩
                    · obtain ⟨⟨pU, hpU, hfoU, hC_pU, -⟩, -⟩ := rootedOrient_spec true JC heccC huJC
                      have hC' := hC_pU.trans (boundC_mono_right hdzC (by omega))
                      have hgC0 : 2 * (ρ + (R - 1) - D) - 7 = 0 := by omega
                      exact ⟨pU, hpU, hfoU, hC',
                        by rw [hgC0, Nat.sub_zero]; exact hC'.trans (boundC_le_boundA (by omega))⟩
                  obtain ⟨pU, hpU, hfoU, hpU_C, hpU_A⟩ := hpU_ex
                  have hagree' : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
                      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : V ⊕ ℕ},
                      J.graph.IsLink e a' b' →
                      (((rootedOrient true JC).tail ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U a' ∧
                       ((rootedOrient true JC).head ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U b') →
                      (((rootedOrient true J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a' ∧
                       ((rootedOrient true J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b') := by
                    intro e he heJ heC a' b' hl h
                    rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
                    exact hagree he heJ heC hl h
                  obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := subUChild_restore_input J
                    hconn htwo hU rule (rootedOrient true J) (rootedOrient true JC) hagree' huU
                    hpU hfoU
                  have hs_subA := subUAtts_mem_subA hsA
                  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
                  have hred_s : isRedLabel J (branchRoot J s) :=
                    (isRedLabel_def J _).mpr (Or.inr ((hall s (Or.inr hsA)).symm ▸ hv₀))
                  have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.1 hred_s
                  obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
                    (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
                    rJ hrJ_fo hrJ_ord
                  have hC_sum := boundC_pred_add_two_mul hz_pos hzR
                  have hA_sum := boundA_pred_add_two_mul hR1
                  have hp_C : p.length ≤ boundC R (J.graph.dist J.root u) := by
                    rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
                    · have hs1 := subUZeroAtts_dist hs0; omega
                    · have harml : subUArmLen J rule s = 1 := by rw [hr_true, subUArmLen_true]
                      have hsR := hR_all s (J.ordVerts_subset hs_ord); omega
                  have hp_A : p.length ≤ boundA R - (2 * (ρ + R - D) - 7) := by
                    have hgC_le : 2 * (ρ + (R - 1) - D) - 7 ≤ 2 * (R - 1) - 7 := by omega
                    have hgC_A := boundA_pred_sub_ge_zero (show 1 ≤ R - 1 by omega) hgC_le
                    rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
                    · have hs1 := subUZeroAtts_dist hs0; omega
                    · have harml : subUArmLen J rule s = 1 := by rw [hr_true, subUArmLen_true]
                      have hsR := hR_all s (J.ordVerts_subset hs_ord); omega
                  exact ⟨p, hp_p, hp_fo, hp_C, hp_A, fun h ↦ (hnpos h).elim⟩
              have hq_ret : ∃ q : J.graph.Walk u J.root,
                  CandValid J (rootedOrient isH J) R (2 * (ρ + R - D) - 7) u q ∧
                  q.length ≤ boundC R (J.graph.dist J.root u) ∧
                  q.length ≤ boundA R - (2 * (ρ + R - D) - 7) ∧
                  (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u)) ∧
                  (isH = true → q.length ≤ boundC R (J.graph.dist J.root u) -
                    (2 * (ρ + J.graph.dist J.root u - D) - 5)) := by
                cases isH
                · have hglue_att : ∀ {s : V ⊕ ℕ} (hsA : s ∈ subUAtts J U)
                      (rJ : J.graph.Walk u s),
                      rJ.FollowsOrientation (rootedOrient false J) →
                      (∀ w ∈ rJ.support, w ∈ J.ordVerts) →
                      ∃ q : J.graph.Walk u J.root, IsZeroReturn J (rootedOrient false J) q ∧
                        q.length ≤ rJ.length +
                          (subAFixedReturn J (subUAtts_mem_subA hsA)).length :=
                    fun hsA rJ hrJ_fo hrJ_ord ↦ hglue_zero hsA rJ hrJ_fo hrJ_ord fun hm ↦
                      isMainArmLabel_not_isOtherRedLabel J hm (hall _ (Or.inr hsA) ▸ hv₀)
                  obtain ⟨qU, hqU, hqU_C, hqU_A⟩ := hchild_H
                  have hagree' : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
                      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : V ⊕ ℕ},
                      J.graph.IsLink e a' b' →
                      (((rootedOrient true JC).tail ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U a' ∧
                       ((rootedOrient true JC).head ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U b') →
                      (((rootedOrient false J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a' ∧
                       ((rootedOrient false J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b') := by
                    intro e he heJ heC a' b' hl h
                    rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
                    exact hagree he heJ heC hl h
                  have hr_false : rule = false := subU_ruleFor_false J U
                  have hC_sum := boundC_pred_add_two_mul hz_pos hzR
                  have hA_sum := boundA_pred_add_two_mul hR1
                  have hgA := boundA_pred_sub_ge_zero hR1 hg_le
                  rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient false J)
                      (rootedOrient true JC) hagree' huU hqU with
                    ⟨s, hs0, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ |
                    ⟨s, hsP, rJ, -, hrJ_fo, hrJ_ord, hrJ_len, -⟩
                  · obtain ⟨q, hzq, hql⟩ := hglue_att (subUZeroAtts_mem_att hs0) rJ hrJ_fo hrJ_ord
                    have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU
                      (Or.inr (subUZeroAtts_mem_att hs0))
                    have hA_len := (subAFixedReturn_length_le J
                      (subUAtts_mem_subA (subUZeroAtts_mem_att hs0)) hR_all).2.2.1
                      ((mem_ordVerts_iff J).mp hs_ord).2.1
                    have hs1 := subUZeroAtts_dist hs0
                    exact ⟨q, isZeroReturn_candValid J hzq, by omega, by omega,
                      fun h ↦ (hnpos h).elim, fun hf ↦ Bool.noConfusion hf⟩
                  · obtain ⟨q, hzq, hql⟩ := hglue_att (subUPosAtts_mem_att hsP) rJ hrJ_fo hrJ_ord
                    have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU
                      (Or.inr (subUPosAtts_mem_att hsP))
                    have hA_len := (subAFixedReturn_length_le J
                      (subUAtts_mem_subA (subUPosAtts_mem_att hsP)) hR_all).2.2.1
                      ((mem_ordVerts_iff J).mp hs_ord).2.1
                    have harml : subUArmLen J rule s = J.graph.dist J.root s - 1 := by
                      rw [hr_false, subUArmLen_false]
                    have hw2 := subUPosAtts_dist hsP
                    exact ⟨q, isZeroReturn_candValid J hzq, by omega, by omega,
                      fun h ↦ (hnpos h).elim, fun hf ↦ Bool.noConfusion hf⟩
                · obtain ⟨q, hqz, hq_C, hq_A⟩ := case3_otherRed_return_H hA hG hconn htwo hD hρ
                    hR hR_lt hlam hu huA hU huU hother
                  have hq_C0 := hq_C.trans (Nat.sub_le _ _)
                  have hq_A' : q.length ≤ boundA R - (2 * (ρ + R - D) - 7) :=
                    hq_A.trans (Nat.sub_le_sub_left (by omega) _)
                  exact ⟨q, isZeroReturn_candValid J hqz, hq_C0, hq_A',
                    fun h ↦ (hnpos h).elim, fun _ ↦ hq_C⟩
              exact ⟨hp_in, hq_ret⟩
            · have hno : ¬ isOtherRedComp J U :=
                fun ho ↦ isOtherRedComp_not_isBlueComp J hU ho hblue
              have hr1 : rule = false := by
                dsimp only [rule]; rw [Bool.eq_false_iff, ne_eq, subU_ruleFor_true_iff]
                exact fun h ↦ hno h.2
              have hbu := ((isBlueComp_def J U).mp hblue u (Or.inl huU)).1
              have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ isRedLabel_disjoint_isBlueLabel J
                ⟨(isRedLabel_def J _).mpr
                  (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp)), hbu⟩
              obtain ⟨qU, hqU, hqU_C, hqU_A⟩ := hchild_H
              have hqUd := (candValid_def JC (rootedOrient true JC) (R - 1) 0 u qU).mp hqU
              have hagree' : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
                  ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a' b' : V ⊕ ℕ},
                  J.graph.IsLink e a' b' →
                  (((rootedOrient true JC).reverse.tail ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U a' ∧
                   ((rootedOrient true JC).reverse.head ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U b') →
                  (((rootedOrient isH J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a' ∧
                   ((rootedOrient isH J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b') := by
                intro e he heJ heC a' b' hl h
                rw [← subU_compOrient_of_blue J (rootedOrient true JC) hblue] at h
                exact hagree he heJ heC hl h
              have hqU_rev_fo : qU.reverse.FollowsOrientation (rootedOrient true JC).reverse :=
                (Graph.Walk.followsOrientation_reverse qU).mpr hqUd.2.1
              obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := subUChild_restore_input J hconn htwo
                hU rule (rootedOrient isH J) (rootedOrient true JC).reverse hagree' huU
                ((Graph.Walk.isPath_reverse qU).mpr hqUd.1) hqU_rev_fo
              rw [Graph.Walk.length_reverse] at hcase
              have hs_subA := subUAtts_mem_subA hsA
              have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
              have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.2.1
                ((mem_ordVerts_iff J).mp hs_ord).2.1
              obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
                (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
                rJ hrJ_fo hrJ_ord
              have hC_sum := boundC_pred_add_two_mul hz_pos hzR
              have hA_sum := boundA_pred_add_two_mul hR1
              have hgA := boundA_pred_sub_ge_zero hR1 hg_le
              have hp_C : p.length ≤ boundC R (J.graph.dist J.root u) := by
                rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
                · have hs1 := subUZeroAtts_dist hs0; omega
                · have h1le := one_le_subUArmLen J rule hsP
                  have hs2 := subUPosAtts_dist hsP; omega
              have hp_A : p.length ≤ boundA R - (2 * (ρ + R - D) - 7) := by
                rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
                · have hs1 := subUZeroAtts_dist hs0; omega
                · have h1le := one_le_subUArmLen J rule hsP
                  have hs2 := subUPosAtts_dist hsP; omega
              obtain ⟨-, ⟨q, _, -, hq_I, hq_z⟩⟩ :=
                rootedOrient_case3_extra isH J hconn htwo hR hu
              have hq_I' := hq_I (Or.inr (Or.inl hbu))
              have hqz := hq_z (Or.inr hbu)
              exact ⟨⟨p, hp_p, hp_fo, hp_C, hp_A, fun h ↦ (hnpos h).elim⟩,
                ⟨q, isZeroReturn_candValid J hqz, hq_I'.trans (boundI_le_boundC hz_pos hzR),
                  (hq_I'.trans (boundI_le_boundF hz_pos hzR)).trans
                    (boundF_le_boundA_sub hR1 hg_le),
                  fun h ↦ (hnpos h).elim,
                  fun _ ↦ hq_I'.trans (boundI_le_boundC_sub_saving hz_pos hzR hρD)⟩⟩
      · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
          simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
        let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
        let K := Comp.1
        have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := Comp.2
        have huK : u ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self huD
        have huC : u ∈ (case1Child J hK).ordVerts := (case1Child_ordVerts J hK) ▸ ⟨hu, huK⟩
        have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
          rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
        obtain ⟨⟨pK, hpK, hfoK, hC_pK, hA_pK, hI_pK⟩,
            ⟨qK, hqK_c, hC_qK, hA_qK, hI_qK, hS_qK⟩⟩ :=
          ih (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK) isH
            (case1Child_isAmbientAux hA hK) heccK hR_lt hlam huC
        have hrest : (rootedOrient isH J).restrict (case1Child_le J hK) =
            rootedOrient isH (case1Child J hK) := by
          rw [rootedOrient_case1 isH J hne hconn]; exact case1_glueOrientation_restrict ..
        have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root u =
            J.graph.dist J.root u := by
          rw [case1Child_root, case1Child_dist J hK (by
            rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
        have hpos_iff := case1_hasPosGeodesic_iff J hK huK
        exact ⟨⟨(pK.mapLe (case1Child_le J hK)).copy (case1Child_root J hK) rfl,
            (Graph.Walk.isPath_copy ..).mpr ((Graph.Walk.isPath_mapLe ..).mpr hpK),
            (followsOrientation_copy ..).mpr
              (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hfoK),
            by simpa [hd_eq] using hC_pK, by simpa using hA_pK,
            fun hp ↦ by simpa [hd_eq] using hI_pK (hpos_iff.mpr hp)⟩,
          ⟨(qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK),
            case1_candValid_mapLe J hK hrest huK hqK_c,
            by simpa [hd_eq] using hC_qK, by simpa using hA_qK,
            fun hp ↦ by simpa [hd_eq] using hI_qK (hpos_iff.mpr hp),
            fun hH ↦ by simpa [hd_eq] using hS_qK hH⟩⟩

end AmbientSavingsMain
end Papers.arxiv_2610_09648
