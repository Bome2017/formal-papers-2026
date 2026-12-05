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

public import Papers.arxiv_2610_09648.RootedSavings
import Mathlib.Tactic.Zify

/-!
# Independent Outer Rooted Orientation (`arXiv:2610.09648`)

Formalizes the independent outer orientation `indepRootOrient` (`new.tex` Section 3.2,
Lemma 3.7), its strong connectivity, and its zero-saving specification `indepRootOrient_spec`,
for Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.indepRootOrient`: independent outer orientation using `𝒞` on Case 2
  and Case 3 children, and the reversal of `𝒞` on blue Case 3 components.
* `Papers.arxiv_2610_09648.indepRootOrient_isStronglyConnected`: strong connectivity of
  `indepRootOrient J`.
* `Papers.arxiv_2610_09648.indepRootOrient_spec`: zero-saving input and `CandValid` return
  bounds for `indepRootOrient J` whenever `J.graph.ecc J.root ≤ R`.

## Source correspondence

* `new.tex`, Section 3.2 (`\label{lem:independent-root-step}`,
  lines 323–344).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2 ArmedRootedGraph

section IndepOrientationDef
variable {α β : Type*}

private noncomputable def indepMeasureRel (α β : Type*) :
    ArmedRootedGraph α β → ArmedRootedGraph α β → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) (rootedMeasure (α := α) (β := β))

private lemma indepMeasureRel_wf (α β : Type*) : WellFounded (indepMeasureRel α β) :=
  InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt)

private lemma two_rootNeighbors_not_unique' (J : ArmedRootedGraph α β)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) :
    ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v := by
  rintro ⟨v, _, huniq⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := htwo
  exact hne ((huniq v₁ hv₁).trans (huniq v₂ hv₂).symm)

private noncomputable def indepRootOrientStep {α β : Type*} (J : ArmedRootedGraph α β)
    (rec : ∀ J' : ArmedRootedGraph α β, indepMeasureRel α β J' J → J'.graph.Orientation) :
    J.graph.Orientation := by
  classical
  exact if hne : (rootNeighbors J).Nonempty then
    if hconn : (J.graph.deleteVerts {J.root}).Connected then
      if huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v then
        let v := huniq.choose
        let hv := huniq.choose_spec.1
        let hu := huniq.choose_spec.2
        let hlinks := case2_exists_two_root_links J hv hu
        let h₁ := hlinks.choose_spec.choose_spec.choose
        let h₂ := hlinks.choose_spec.choose_spec.choose_spec.choose
        case2_glueOrientation J hconn hv hu h₁ h₂
          (rootedOrient false (case2Child J hconn hv hu))
      else
        have htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂ :=
          (unique_or_two_rootNeighbors J hne).resolve_left huniq
        subU_glueOrientation J hconn htwo (fun _ ↦ false) (subA_orient J) fun U hU ↦
          subU_compOrient J U (rootedOrient false (subUChild J hconn htwo hU false))
    else
      case1_glueOrientation J fun K hK ↦
        rec (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK)
  else
    Graph.Orientation.ofEdgeEnds J.graph

/-- Independent outer rooted orientation of `J` calling `𝒞` (`rootedOrient false`) on Case 2 and
Case 3 children (`new.tex`, Lemma 3.7). -/
noncomputable def indepRootOrient (J : ArmedRootedGraph α β) : J.graph.Orientation :=
  WellFounded.fix (indepMeasureRel_wf α β) (indepRootOrientStep (α := α) (β := β)) J

private lemma indepRootOrient_eq_step (J : ArmedRootedGraph α β) :
    indepRootOrient J = indepRootOrientStep J fun J' _ ↦ indepRootOrient J' :=
  WellFounded.fix_eq (indepMeasureRel_wf α β) (indepRootOrientStep (α := α) (β := β)) J

lemma indepRootOrient_case0 (J : ArmedRootedGraph α β) (hempty : rootNeighbors J = ∅) :
    indepRootOrient J = Graph.Orientation.ofEdgeEnds J.graph := by
  classical
  have hne : ¬ (rootNeighbors J).Nonempty := by rw [hempty]; simp
  rw [indepRootOrient_eq_step, indepRootOrientStep]
  split_ifs; rfl

lemma indepRootOrient_case1 (J : ArmedRootedGraph α β) (hne : (rootNeighbors J).Nonempty)
    (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected) :
    indepRootOrient J =
      case1_glueOrientation J fun _ hK ↦ indepRootOrient (case1Child J hK) := by
  classical
  rw [indepRootOrient_eq_step, indepRootOrientStep]
  split_ifs; rfl

lemma indepRootOrient_case2 (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    ∃ (e₁ e₂ : β ⊕ ℕ) (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v),
      e₁ ≠ e₂ ∧
      (∀ hs : v ∈ J.armTargets, J.mainArm v hs = h₁.toWalk ∧ J.secArm v hs = h₂.toWalk) ∧
      indepRootOrient J = case2_glueOrientation J hconn hv huniq h₁ h₂
        (rootedOrient false (case2Child J hconn hv huniq)) := by
  classical
  have hne : (rootNeighbors J).Nonempty := ⟨v, hv⟩
  have huniq_ex : ∃ w ∈ rootNeighbors J, ∀ z ∈ rootNeighbors J, z = w := ⟨v, hv, huniq⟩
  rw [indepRootOrient_eq_step, indepRootOrientStep]
  split_ifs
  dsimp only
  have hv_eq : huniq_ex.choose = v := huniq huniq_ex.choose huniq_ex.choose_spec.1
  subst hv_eq
  set hlinks := case2_exists_two_root_links J huniq_ex.choose_spec.1 huniq_ex.choose_spec.2
  refine ⟨hlinks.choose, hlinks.choose_spec.choose, hlinks.choose_spec.choose_spec.choose,
    hlinks.choose_spec.choose_spec.choose_spec.choose,
    hlinks.choose_spec.choose_spec.choose_spec.choose_spec.1,
    hlinks.choose_spec.choose_spec.choose_spec.choose_spec.2, rfl⟩

lemma indepRootOrient_case2_choose (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v) :
    let _v := huniq.choose; let hv := huniq.choose_spec.1; let hu := huniq.choose_spec.2
    let hl := case2_exists_two_root_links J hv hu
    let h₁ := hl.choose_spec.choose_spec.choose
    let h₂ := hl.choose_spec.choose_spec.choose_spec.choose
    indepRootOrient J = case2_glueOrientation J hconn hv hu h₁ h₂
      (rootedOrient false (case2Child J hconn hv hu)) := by
  classical
  have hne : (rootNeighbors J).Nonempty := ⟨huniq.choose, huniq.choose_spec.1⟩
  rw [indepRootOrient_eq_step, indepRootOrientStep,
    dite_eq_left hne, dite_eq_left hconn, dite_eq_left huniq]

lemma indepRootOrient_case3 (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) :
    indepRootOrient J = subU_glueOrientation J hconn htwo (fun _ ↦ false) (subA_orient J)
      (fun U hU ↦ subU_compOrient J U (rootedOrient false (subUChild J hconn htwo hU false))) := by
  classical
  have hne : (rootNeighbors J).Nonempty := let ⟨v₁, hv₁, _⟩ := htwo; ⟨v₁, hv₁⟩
  have hnot_uniq : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v :=
    two_rootNeighbors_not_unique' J htwo
  rw [indepRootOrient_eq_step, indepRootOrientStep]
  split_ifs; rfl

/-- `indepRootOrient J` is strongly connected for every `J : ArmedRootedGraph α β`. -/
theorem indepRootOrient_isStronglyConnected (J : ArmedRootedGraph α β) :
    @Quiver.IsStronglyConnected V(J.graph) ⟨(indepRootOrient J).Hom⟩ := by
  induction J using rooted_measure_induction with
  | h J ih =>
    by_cases hne : (rootNeighbors J).Nonempty
    · by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
      · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
        · obtain ⟨e₁, e₂, h₁, h₂, hne', _, heq⟩ := indepRootOrient_case2 J hconn hv huniq
          rw [heq]
          exact case2_glueOrientation_isStronglyConnected J hconn hv huniq h₁ h₂ hne' _
            (rootedOrient_isStronglyConnected false (case2Child J hconn hv huniq))
        · rw [indepRootOrient_case3 J hconn htwo]
          refine subU_glueOrientation_isStronglyConnected J hconn htwo _ (subA_orient J)
            (subA_orient_isStronglyConnected J) _ fun U hU ↦ ?_
          by_cases hb : isBlueComp J U
          · rw [subU_compOrient_of_blue J _ hb]
            exact isStronglyConnected_reverse
              (rootedOrient_isStronglyConnected false (subUChild J hconn htwo hU false))
          · rw [subU_compOrient_of_not_blue J _ hb]
            exact rootedOrient_isStronglyConnected false (subUChild J hconn htwo hU false)
      · rw [indepRootOrient_case1 J hne hconn]
        exact case1_glueOrientation_isStronglyConnected J _ fun K hK ↦
          ih _ (case1Child_rootedMeasure_lt J hconn hK)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [indepRootOrient_case0 J hne]
      intro a b
      have hroot : ∀ x : V(J.graph), x.1 = J.root := fun ⟨x, hx⟩ ↦ by
        by_contra hxne
        obtain ⟨p, -, hlen⟩ := (J.connected.reachable J.root_mem hx).exists_path_of_dist
        have hpos : 0 < p.length := hlen.symm ▸
          (J.connected.reachable J.root_mem hx).pos_dist_of_ne (Ne.symm hxne)
        cases p with
        | nil => simp at hpos
        | @cons _ w _ e hl _ =>
          have hw : w ∈ rootNeighbors J := (mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩
          rw [hne] at hw; exact hw
      obtain rfl : a = b := Subtype.ext ((hroot a).trans (hroot b).symm)
      exact ⟨TauCeti.ArrowWalk.nil a⟩

theorem indepRootOrient_isStronglyConnected_reverse (J : ArmedRootedGraph α β) :
    @Quiver.IsStronglyConnected V(J.graph) ⟨(indepRootOrient J).reverse.Hom⟩ :=
  isStronglyConnected_reverse (indepRootOrient_isStronglyConnected J)

end IndepOrientationDef

section IndepHelpers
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

private lemma notMem_subA_depth_two (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J)) :
    2 ≤ J.graph.dist J.root u := by
  have h1 := ord_pos_dist hu
  by_contra hlt
  have hd1 : J.graph.dist J.root u = 1 := by omega
  exact hnotA (rootNeighbors_subset_subA J hconn htwo (mem_rootNeighbors_of_dist_eq_one J hd1))

private lemma isMainArmLabel_not_isOtherRedLabel (J : ArmedRootedGraph α β)
    {v : α ⊕ ℕ} (hm : isMainArmLabel J v) (ho : isOtherRedLabel J v) : False := by
  obtain ⟨s, hs, hms⟩ := (isMainArmLabel_def J v).mp hm
  have hbr : branchRoot J s = v := (branchRoot_armTarget J hs).trans hms
  exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs).1
    (J.armTargets_subset hs).2 (hbr ▸ ho)).1.2 hs

private lemma isZeroReturn_candValid (J : ArmedRootedGraph α β)
    {oJ : J.graph.Orientation} {R g : ℕ} {u : α ⊕ ℕ} {q : J.graph.Walk u J.root}
    (hz : IsZeroReturn J oJ q) : CandValid J oJ R g u q := by
  have hzd := (isZeroReturn_def J oJ q).mp hz
  exact (candValid_def J oJ R g u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hz⟩

private lemma case2_armTargets_subset' (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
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

private lemma case2Child_armInteriors_empty' (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    (case2Child J hconn hv huniq).armInteriors = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro u hu
  rw [mem_armInteriors_iff] at hu; rcases hu with ⟨s, hs, -⟩
  rw [case2Child_armTargets] at hs; exact hs

private lemma case2Child_ordVerts_mem (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huv : u ≠ v) :
    u ∈ (case2Child J hconn hv huniq).ordVerts := by
  rw [mem_ordVerts_iff, case2Child_graph, case2Child_root, Graph.vertexSet_deleteVerts,
    case2Child_armInteriors_empty']
  exact ⟨⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩, huv, notMem_empty u⟩

private lemma case2Child_dist_eq (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    (case2Child J hconn hv huniq).graph.dist (case2Child J hconn hv huniq).root u =
      J.graph.dist J.root u - 1 := by
  rw [case2Child_root]
  have := case2Child_dist J hconn hv huniq (by
    rw [case2Child_graph, Graph.vertexSet_deleteVerts]
    exact ⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩)
  omega

private lemma boundC_sub_eq' {R z : ℕ} (hz : 2 ≤ z) (hzR : z ≤ R) :
    boundC (R - 1) (z - 1) + 1 = boundI R z ∧
    boundC (R - 1) (z - 1) + 2 * R = boundC R z :=
  ⟨boundC_pred_add_one (by omega) hzR, boundC_pred_add_two_mul (by omega) hzR⟩

private lemma boundW_two_le_boundF' {R : ℕ} (hR : 2 ≤ R) : boundW R 2 ≤ boundF R := by
  rw [boundW_def, boundF_def]
  zify [hR, show R ≤ R * R by nlinarith]; nlinarith

end IndepHelpers

section IndepOrientSpec
variable {α β : Type*}

private lemma indep_case2_spec (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧
      (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u))) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J (indepRootOrient J) R 0 u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧
      (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u))) := by
  obtain ⟨e₁, e₂, h₁, h₂, hne', harm, heq⟩ := indepRootOrient_case2 J hconn hv huniq
  have hR_all : ∀ w ∈ V(J.graph), J.graph.dist J.root w ≤ R := fun w hw ↦
    (J.connected.dist_le_ecc J.root_mem hw).trans hR
  have hR1 : 1 ≤ R := (ord_pos_dist hu).trans (hR_all u (J.ordVerts_subset hu))
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist hu
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  by_cases huv : u = v
  · subst huv
    have hd1 : J.graph.dist J.root u = 1 := dist_eq_one_of_mem_rootNeighbors J hv
    have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne'
      (rootedOrient false (case2Child J hconn hv huniq))
    have hp_p : h₁.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₁).mpr h₁.ne
    have hq_p : h₂.symm.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₂.symm).mpr h₂.symm.ne
    have hp_I : h₁.toWalk.length ≤ boundI R (J.graph.dist J.root u) := by
      rw [Graph.IsLink.length_toWalk, hd1, boundI_one]
    have hq_I : h₂.symm.toWalk.length ≤ boundI R (J.graph.dist J.root u) := by
      rw [Graph.IsLink.length_toWalk, hd1, boundI_one]
    have hq_W : h₂.symm.toWalk.length ≤ boundW R (J.graph.dist J.root u) := by
      rw [Graph.IsLink.length_toWalk, hd1, boundW_one hR1]; simp only [boundF_def]; nlinarith
    have hq_F : (h₂.symm.toWalk.length : ℤ) ≤ (boundF R : ℤ) - 0 := by
      rw [Graph.IsLink.length_toWalk]; simp only [boundF_def]
      zify [show R ≤ R * R by nlinarith]; nlinarith
    have hq_cand : CandValid J (indepRootOrient J) R 0 u h₂.symm.toWalk := by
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
          exact htar (mem_singleton_iff.mp (case2_armTargets_subset' J hv huniq hs) ▸ hs)⟩
        obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl he_ord
        exact (isZeroReturn_def J _ h₂.symm.toWalk).mpr
          ⟨hq_p, hlks.2, e₀, u, h₂.symm, .nil, (Graph.Walk.nil_append _).symm, hu,
            fun z hz ↦ by
              simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
    exact ⟨⟨h₁.toWalk, hp_p, heq ▸ hlks.1,
        hp_I.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hp_I⟩,
      ⟨h₂.symm.toWalk, hq_cand, hq_I.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hq_I⟩⟩
  · have huC : u ∈ (case2Child J hconn hv huniq).ordVerts :=
      case2Child_ordVerts_mem J hconn hv huniq hu huv
    have heccC : (case2Child J hconn hv huniq).graph.ecc
        (case2Child J hconn hv huniq).root ≤ R - 1 := by
      rw [case2Child_root]; have := case2Child_ecc_add_one J hconn hv huniq; omega
    obtain ⟨⟨pC, hpC, hfoC, hlenC, -⟩, ⟨qC, hqC_v, hlenqC, -⟩⟩ :=
      rootedOrient_spec false (case2Child J hconn hv huniq) heccC huC
    have hqCd := (candValid_def _ _ _ _ _ qC).mp hqC_v
    have hdC := case2Child_dist_eq J hconn hv huniq hu
    rw [hdC] at hlenC hlenqC
    have hpA : (pC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
      have := hlenC.trans (boundC_le_boundA (by omega)); omega
    have hqA : (qC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - 0 := by
      have := hlenqC.trans (boundC_le_boundA (by omega)); omega
    obtain ⟨hp, hfo_p, -, hI_p, -⟩ := case2_restore_input J hconn hv huniq h₁ h₂ hne'
      (rootedOrient false (case2Child J hconn hv huniq)) u hu pC hpC hfoC hlenC hpA hR1 hzR
    obtain ⟨hq_c, -, hI_q, -⟩ := case2_restore_return J hconn hv huniq h₁ h₂ hne' harm
      (rootedOrient false (case2Child J hconn hv huniq)) u hu qC hqCd.1 hqCd.2.1 hlenqC hqA
      hR1 hzR
    exact ⟨⟨_, hp, heq ▸ hfo_p, hI_p.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hI_p⟩,
      ⟨_, heq ▸ hq_c, hI_q.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hI_q⟩⟩

private lemma indep_case3_spec (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧
      (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u))) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J (indepRootOrient J) R 0 u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧
      (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u))) := by
  have : Finite V(J.graph) := J.finite_verts
  have hR_all : ∀ v ∈ V(J.graph), J.graph.dist J.root v ≤ R := fun v hv ↦
    (J.connected.dist_le_ecc J.root_mem hv).trans hR
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist hu
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  have hR1 : 1 ≤ R := hz_pos.trans hzR
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  by_cases huA : u ∈ V(subA J)
  · let p := (subAFixedInput J huA).mapLe (subA_le J)
    have hplen : p.length = (subAFixedInput J huA).length := Graph.Walk.length_mapLe ..
    have hp_spec := subAFixedInput_length_le J huA hR_all
    have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
        p.FollowsOrientation (indepRootOrient J) ∧ p.length ≤ boundC R (J.graph.dist J.root u) ∧
        (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) :=
      ⟨p, (Graph.Walk.isPath_mapLe ..).mpr (subAFixedInput_isPath J huA),
        followsOrientation_mapLe_of_restrict (subA_le J) hrestA
          (subAFixedInput_followsOrientation J huA), hplen ▸ hp_spec.2.2.2.1,
        fun hpos ↦ hplen ▸ hp_spec.2.2.2.2 (Or.inl ((isRedLabel_def J _).mpr (Or.inl
          ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos))))⟩
    let q := (subAFixedReturn J huA).mapLe (subA_le J)
    have hq_p : q.IsPath := (Graph.Walk.isPath_mapLe ..).mpr (subAFixedReturn_isPath J huA)
    have hq_fo : q.FollowsOrientation (indepRootOrient J) :=
      followsOrientation_mapLe_of_restrict (subA_le J) hrestA
        (subAFixedReturn_followsOrientation J huA)
    have hqlen : q.length = (subAFixedReturn J huA).length := Graph.Walk.length_mapLe ..
    have hq_spec := subAFixedReturn_length_le J huA hR_all
    have hq_cand : CandValid J (indepRootOrient J) R 0 u q := by
      rw [candValid_def]; refine ⟨hq_p, hq_fo, ?_⟩
      by_cases htar : u ∈ J.armTargets
      · right
        have hsec : q = (J.secArm u htar).reverse := by
          dsimp only [q]; rw [subAFixedReturn_armTarget J htar]; exact mapLe_transfer ..
        have hql_eq : q.length = J.graph.dist J.root u := hqlen.trans (hq_spec.2.1 (Or.inr htar))
        have hI : q.length ≤ boundI R (J.graph.dist J.root u) :=
          hqlen.symm ▸ hq_spec.2.2.2.2.1 (Or.inr (Or.inl htar))
        have hW : q.length ≤ boundW R (J.graph.dist J.root u) :=
          hqlen.symm ▸ hq_spec.2.2.2.2.2 htar
        have hF : (q.length : ℤ) ≤ (boundF R : ℤ) - 0 := by
          have hcf := (core_vertex_tail_bounds_of_le hzR (g := 0) (by omega)).2.1
          omega
        exact ⟨u, (isPosReturn_def J _ q u).mpr ⟨hq_p, hq_fo, htar, .nil,
          Or.inr (by simpa using hsec), by simp, fun z hz ↦ by
            simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩,
          hI, hW, hF⟩
      · left
        obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
          subAFixedReturn_ordRootEdge_ordVerts J huA hu htar
        refine (isZeroReturn_def J (indepRootOrient J) q).mpr
          ⟨hq_p, hq_fo, e₀, y₀, h₀.mono (subA_le J), rA.mapLe (subA_le J), ?_, hy₀,
            fun z hz ↦ by rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hrA_ord z hz⟩
        apply Graph.Walk.ext_edges
        have he := congrArg Graph.Walk.edges hpr
        simp [q, Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, he]
    have hq_I : HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u) := fun hpos ↦ by
      rw [hqlen]; apply hq_spec.2.2.2.2.1
      by_cases htar : u ∈ J.armTargets
      · exact Or.inr (Or.inl htar)
      · exact Or.inr (Or.inr (subAFixedReturn_isMainArm_not_armTarget_ge_two J hu htar
          ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)))
    exact ⟨hp_in, ⟨q, hq_cand, hqlen ▸ hq_spec.2.2.2.1, hq_I⟩⟩
  · have hz2 : 2 ≤ J.graph.dist J.root u := notMem_subA_depth_two J hconn htwo hu huA
    have hR2 : 2 ≤ R := hz2.trans hzR
    have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
    let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
    let U := Comp.1
    have hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)) := Comp.2
    have huU : u ∈ V(U) := Graph.mem_vertexSet_connectedComponentOf_self huD
    let JC := subUChild J hconn htwo hU false
    have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
    have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
      have := subUChild_ecc_add_one_le J hconn htwo hU false; dsimp only [JC]; omega
    have hdzC : JC.graph.dist JC.root u = J.graph.dist J.root u - 1 :=
      (subUChild_dist_le J hconn htwo hU false (Or.inl huU)).2 rfl
    have hagree : ∀ (e : β ⊕ ℕ), e ∈ subURetainedEdges J U →
        ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
        (((subU_compOrient J U (rootedOrient false JC)).tail ⟨e, heC⟩ : α ⊕ ℕ) =
            mapSubUVert J U a ∧
         ((subU_compOrient J U (rootedOrient false JC)).head ⟨e, heC⟩ : α ⊕ ℕ) =
            mapSubUVert J U b) →
        (((indepRootOrient J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
         ((indepRootOrient J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := by
      intro e he heJ heC a b hl h
      rw [indepRootOrient_case3 J hconn htwo]
      exact (subU_glueOrientation_agrees_comp J hconn htwo (fun _ ↦ false) (subA_orient J) _
        hU he heJ heC hl).mpr h
    obtain ⟨⟨pU, hpU, hfoU, hpU_C, -⟩, ⟨qU, hqU_c, hqU_C, -⟩⟩ :=
      rootedOrient_spec false JC heccC huJC
    rw [hdzC] at hpU_C hqU_C
    have hqUd := (candValid_def JC (rootedOrient false JC) (R - 1) 0 u qU).mp hqU_c
    have hglue_zero : ∀ {s : α ⊕ ℕ} (hsA : s ∈ subUAtts J U) (rJ : J.graph.Walk u s),
        rJ.FollowsOrientation (indepRootOrient J) → (∀ w ∈ rJ.support, w ∈ J.ordVerts) →
        ¬ isMainArmLabel J (branchRoot J s) →
        ∃ q : J.graph.Walk u J.root, IsZeroReturn J (indepRootOrient J) q ∧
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
        (isZeroReturn_def J (indepRootOrient J) _).mpr
          ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩, by simpa [hpr] using hlen⟩
    rcases subU_comp_color_cases J hconn htwo hU with hmain | hother | hblue
    · have hnb : ¬ isBlueComp J U := fun hb ↦ isMainArmComp_not_isBlueComp J hU hmain hb
      have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
          ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
          (((rootedOrient false JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
           ((rootedOrient false JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
          (((indepRootOrient J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
           ((indepRootOrient J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {_} he heJ heC {_ _} hl h ↦
        hagree _ he heJ heC hl (by rwa [subU_compOrient_of_not_blue J _ hnb])
      obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := subUChild_restore_input J hconn htwo hU
        false (indepRootOrient J) (rootedOrient false JC) hagree' huU hpU hfoU
      have hs_subA := subUAtts_mem_subA hsA
      have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
      have hred_s := (isRedLabel_def J _).mpr (Or.inl (hmain s (Or.inr hsA)))
      have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.1 hred_s
      obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
        (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
        rJ hrJ_fo hrJ_ord
      have hb := boundC_pred_add_one hz_pos hzR
      have hp_I : p.length ≤ boundI R (J.graph.dist J.root u) := by
        rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
        · have hs1 := subUZeroAtts_dist hs0; omega
        · have harml : subUArmLen J false s = J.graph.dist J.root s - 1 := subUArmLen_false ..
          have hs2 := subUPosAtts_dist hsP; omega
      have hp_in : ∃ p : J.graph.Walk J.root u, p.IsPath ∧
          p.FollowsOrientation (indepRootOrient J) ∧ p.length ≤ boundC R (J.graph.dist J.root u) ∧
          (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) :=
        ⟨p, hp_p, hp_fo, hp_I.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hp_I⟩
      have hq_ret : ∃ q : J.graph.Walk u J.root, CandValid J (indepRootOrient J) R 0 u q ∧
          q.length ≤ boundC R (J.graph.dist J.root u) ∧
          (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u)) := by
        rcases subU_restore_candValid J hconn htwo hU false (indepRootOrient J)
            (rootedOrient false JC) hagree' huU hqU_c with
          ⟨s', hs0, rJ', hrJ_p, hrJ_fo', hrJ_ord', hrJ_len⟩ |
          ⟨s', hsP, rJ', hrJ_p, hrJ_fo', hrJ_ord', hrJ_len, hI_U, hW_U, -⟩
        · obtain ⟨hsT, -⟩ := subUZeroAtts_redMain_armTargets J hconn htwo hU hmain hs0
          have hsec_fo : (J.secArm s' hsT).reverse.FollowsOrientation (indepRootOrient J) := by
            have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA
              (subA_orient_arms J hsT).2
            have h2 : (((J.secArm s' hsT).reverse.transfer (subA_le J) fun e he ↦
                subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s', hsT, Or.inr
                  (List.mem_reverse.mp
                    (Graph.Walk.edges_reverse (J.secArm s' hsT) ▸ he))⟩)).mapLe
                (subA_le J)) = (J.secArm s' hsT).reverse := mapLe_transfer ..
            exact h2 ▸ h1
          obtain ⟨hqp, hqfo, hqlen⟩ :=
            subUChild_glue_return_arm J hsT rJ' hrJ_p hrJ_fo' hrJ_ord' (Or.inr rfl) hsec_fo
          have hs1 := subUZeroAtts_dist hs0
          have hq_I : (rJ'.append (J.secArm s' hsT).reverse).length ≤
              boundI R (J.graph.dist J.root u) := by
            have := (boundC_sub_eq' hz2 hzR).1; omega
          have hq_W : (rJ'.append (J.secArm s' hsT).reverse).length ≤
              boundW R (J.graph.dist J.root s') := by
            have hA_bd : qU.length ≤ boundA (R - 1) :=
              hqU_C.trans (boundC_le_boundA (by omega))
            have hWA := (boundA_pred_add_one hR1).symm
            rw [hs1]; omega
          have hq_F : ((rJ'.append (J.secArm s' hsT).reverse).length : ℤ) ≤ (boundF R : ℤ) - 0 := by
            rw [hs1, boundW_one hR1] at hq_W; omega
          exact ⟨rJ'.append (J.secArm s' hsT).reverse,
            (candValid_def J (indepRootOrient J) R 0 u _).mpr
              ⟨hqp, hqfo, Or.inr ⟨s', (isPosReturn_def J _ _ s').mpr
                ⟨hqp, hqfo, hsT, rJ', Or.inr rfl, hrJ_p, hrJ_ord'⟩, hq_I, hq_W, hq_F⟩⟩,
            hq_I.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hq_I⟩
        · have hs_ord' :=
            mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hsP))
          have hw2 := subUPosAtts_dist hsP
          have hwR := hR_all s' (J.ordVerts_subset hs_ord')
          have hI_U' : qU.length ≤ boundI (R - 1) (J.graph.dist J.root u - 1) := by
            have hdU : JC.graph.dist JC.root u = J.graph.dist J.root u - 1 := hdzC
            exact hdU ▸ hI_U
          have harml : subUArmLen J false s' = J.graph.dist J.root s' - 1 := subUArmLen_false ..
          rw [harml] at hrJ_len
          have hI_step := boundI_pred_add_two_mul_sub_two hz2 hzR
          by_cases htar : s' ∈ J.armTargets
          · have hsec_fo : (J.secArm s' htar).reverse.FollowsOrientation (indepRootOrient J) := by
              have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                (subA_orient_arms J htar).2
              have h2 : (((J.secArm s' htar).reverse.transfer (subA_le J) fun e he ↦
                  subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s', htar, Or.inr
                    (List.mem_reverse.mp
                      (Graph.Walk.edges_reverse (J.secArm s' htar) ▸ he))⟩)).mapLe
                  (subA_le J)) = (J.secArm s' htar).reverse := mapLe_transfer ..
              exact h2 ▸ h1
            obtain ⟨hqp, hqfo, hqlen⟩ :=
              subUChild_glue_return_arm J htar rJ' hrJ_p hrJ_fo' hrJ_ord' (Or.inr rfl) hsec_fo
            have hdC := (subUChild_dist_le J hconn htwo hU false (Or.inr hsP)).2 rfl
            have hW_U' : qU.length ≤ boundW (R - 1) (J.graph.dist J.root s' - 1) := hdC ▸ hW_U
            have hq_I : (rJ'.append (J.secArm s' htar).reverse).length ≤
                boundI R (J.graph.dist J.root u) := by omega
            have hq_W : (rJ'.append (J.secArm s' htar).reverse).length ≤
                boundW R (J.graph.dist J.root s') := by
              have := boundW_pred_add_one hw2 hwR; omega
            have hq_F : ((rJ'.append (J.secArm s' htar).reverse).length : ℤ) ≤
                (boundF R : ℤ) - 0 := by
              have hW2 := boundW_anti_right (R := R) hw2
              have hWF := boundW_two_le_boundF' hR2; omega
            exact ⟨rJ'.append (J.secArm s' htar).reverse,
              (candValid_def J (indepRootOrient J) R 0 u _).mpr
                ⟨hqp, hqfo, Or.inr ⟨s', (isPosReturn_def J _ _ s').mpr
                  ⟨hqp, hqfo, htar, rJ', Or.inr rfl, hrJ_p, hrJ_ord'⟩, hq_I, hq_W, hq_F⟩⟩,
              hq_I.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hq_I⟩
          · have hs_subA' := subUAtts_mem_subA (subUPosAtts_mem_att hsP)
            obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
              subAFixedReturn_ordRootEdge_ordVerts J hs_subA' hs_ord' htar
            obtain ⟨h₀J, w, -, hpath, hfo, hlen, hw_ord⟩ :=
              subUChild_glue_zero_return J hrestA rJ' hrJ_fo' hrJ_ord' h₀ rA
                (hpr ▸ subAFixedReturn_followsOrientation J hs_subA') hrA_ord
            have hA_len := (subAFixedReturn_length_le J hs_subA' hR_all).2.2.1
              ((mem_ordVerts_iff J).mp hs_ord').2.1
            have hq_I : (w.append h₀J.toWalk).length ≤ boundI R (J.graph.dist J.root u) := by
              rw [← hpr] at hlen; omega
            exact ⟨w.append h₀J.toWalk, isZeroReturn_candValid J
              ((isZeroReturn_def J (indepRootOrient J) _).mpr
                ⟨hpath, hfo, e₀, y₀, h₀J, w, rfl, hy₀, hw_ord⟩),
              hq_I.trans (boundI_le_boundC hz_pos hzR), fun _ ↦ hq_I⟩
      exact ⟨hp_in, hq_ret⟩
    · have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU hother hb
      obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp hother
      have hnpos : ¬ HasPosGeodesic J u := fun hp ↦
        isMainArmLabel_not_isOtherRedLabel J
          ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp) (hall u (Or.inl huU) ▸ hv₀)
      have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
          ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
          (((rootedOrient false JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
           ((rootedOrient false JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
          (((indepRootOrient J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
           ((indepRootOrient J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {_} he heJ heC {_ _} hl h ↦
        hagree _ he heJ heC hl (by rwa [subU_compOrient_of_not_blue J _ hnb])
      obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := subUChild_restore_input J hconn htwo hU
        false (indepRootOrient J) (rootedOrient false JC) hagree' huU hpU hfoU
      have hs_subA := subUAtts_mem_subA hsA
      have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
      have hred_s := (isRedLabel_def J _).mpr (Or.inr ((hall s (Or.inr hsA)).symm ▸ hv₀))
      have hA_len := (subAFixedInput_length_le J hs_subA hR_all).2.1 hred_s
      obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
        (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
        rJ hrJ_fo hrJ_ord
      have hb := (boundC_sub_eq' hz2 hzR).1
      have hp_I : p.length ≤ boundI R (J.graph.dist J.root u) := by
        rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
        · have hs1 := subUZeroAtts_dist hs0; omega
        · have harml : subUArmLen J false s = J.graph.dist J.root s - 1 := subUArmLen_false ..
          have hs2 := subUPosAtts_dist hsP; omega
      have hglue_att : ∀ {s' : α ⊕ ℕ} (hsA' : s' ∈ subUAtts J U) (rJ' : J.graph.Walk u s'),
          rJ'.FollowsOrientation (indepRootOrient J) → (∀ w ∈ rJ'.support, w ∈ J.ordVerts) →
          ∃ q : J.graph.Walk u J.root, IsZeroReturn J (indepRootOrient J) q ∧
            q.length ≤ rJ'.length + (subAFixedReturn J (subUAtts_mem_subA hsA')).length :=
        fun hsA' rJ' hrJ_fo' hrJ_ord' ↦ hglue_zero hsA' rJ' hrJ_fo' hrJ_ord' fun hm ↦
          isMainArmLabel_not_isOtherRedLabel J hm (hall _ (Or.inr hsA') ▸ hv₀)
      have hC_sum := (boundC_sub_eq' hz2 hzR).2
      have hq_ret : ∃ q : J.graph.Walk u J.root, CandValid J (indepRootOrient J) R 0 u q ∧
          q.length ≤ boundC R (J.graph.dist J.root u) ∧
          (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u)) := by
        rcases subU_restore_candValid J hconn htwo hU false (indepRootOrient J)
            (rootedOrient false JC) hagree' huU hqU_c with
          ⟨s', hs0, rJ', -, hrJ_fo', hrJ_ord', hrJ_len⟩ |
          ⟨s', hsP, rJ', -, hrJ_fo', hrJ_ord', hrJ_len, -⟩
        · obtain ⟨q, hzq, hql⟩ := hglue_att (subUZeroAtts_mem_att hs0) rJ' hrJ_fo' hrJ_ord'
          have hs_ord' := mem_subU_subset_ordVerts J hconn htwo hU
            (Or.inr (subUZeroAtts_mem_att hs0))
          have hA_len' :=
            (subAFixedReturn_length_le J (subUAtts_mem_subA (subUZeroAtts_mem_att hs0))
              hR_all).2.2.1 ((mem_ordVerts_iff J).mp hs_ord').2.1
          have hs1 := subUZeroAtts_dist hs0
          exact ⟨q, isZeroReturn_candValid J hzq, by omega, fun h ↦ (hnpos h).elim⟩
        · obtain ⟨q, hzq, hql⟩ := hglue_att (subUPosAtts_mem_att hsP) rJ' hrJ_fo' hrJ_ord'
          have hs_ord' := mem_subU_subset_ordVerts J hconn htwo hU
            (Or.inr (subUPosAtts_mem_att hsP))
          have hA_len' := (subAFixedReturn_length_le J (subUAtts_mem_subA (subUPosAtts_mem_att hsP))
            hR_all).2.2.1 ((mem_ordVerts_iff J).mp hs_ord').2.1
          have harml : subUArmLen J false s' = J.graph.dist J.root s' - 1 := subUArmLen_false ..
          have hw2 := subUPosAtts_dist hsP
          exact ⟨q, isZeroReturn_candValid J hzq, by omega, fun h ↦ (hnpos h).elim⟩
      exact ⟨⟨p, hp_p, hp_fo, hp_I.trans (boundI_le_boundC hz_pos hzR),
          fun h ↦ (hnpos h).elim⟩, hq_ret⟩
    · have hbu := ((isBlueComp_def J U).mp hblue u (Or.inl huU)).1
      have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ isRedLabel_disjoint_isBlueLabel J
        ⟨(isRedLabel_def J _).mpr (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp)),
         hbu⟩
      have hagree' : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
          ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
          (((rootedOrient false JC).reverse.tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
           ((rootedOrient false JC).reverse.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
          (((indepRootOrient J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
           ((indepRootOrient J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {_} he heJ heC {_ _} hl h ↦
        hagree _ he heJ heC hl (by rwa [subU_compOrient_of_blue J _ hblue])
      have hqU_rev_fo : qU.reverse.FollowsOrientation (rootedOrient false JC).reverse :=
        (Graph.Walk.followsOrientation_reverse qU).mpr hqUd.2.1
      obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hcase⟩ := subUChild_restore_input J hconn htwo hU
        false (indepRootOrient J) (rootedOrient false JC).reverse hagree' huU
        ((Graph.Walk.isPath_reverse qU).mpr hqUd.1) hqU_rev_fo
      rw [Graph.Walk.length_reverse] at hcase
      have hs_subA := subUAtts_mem_subA hsA
      have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
      have hA_in := (subAFixedInput_length_le J hs_subA hR_all).2.2.1
        ((mem_ordVerts_iff J).mp hs_ord).2.1
      obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA hs_ord
        (subAFixedInput_isPath J hs_subA) (subAFixedInput_followsOrientation J hs_subA)
        rJ hrJ_fo hrJ_ord
      have hC_sum := (boundC_sub_eq' hz2 hzR).2
      have hp_C : p.length ≤ boundC R (J.graph.dist J.root u) := by
        rcases hcase with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
        · have hs1 := subUZeroAtts_dist hs0; omega
        · have harml : subUArmLen J false s = J.graph.dist J.root s - 1 := subUArmLen_false ..
          have hs2 := subUPosAtts_dist hsP; omega
      have hpU_rev_fo : pU.reverse.FollowsOrientation (rootedOrient false JC).reverse :=
        (Graph.Walk.followsOrientation_reverse pU).mpr hfoU
      obtain ⟨s', hsA', rJ', -, hrJ_fo', hrJ_ord', hcase'⟩ := subUChild_restore_return J hconn htwo
        hU false (indepRootOrient J) (rootedOrient false JC).reverse hagree' huU
        ((Graph.Walk.isPath_reverse pU).mpr hpU) hpU_rev_fo
      rw [Graph.Walk.length_reverse] at hcase'
      have hbs' := ((isBlueComp_def J U).mp hblue s' (Or.inr hsA')).1
      have hnm_s' : ¬ isMainArmLabel J (branchRoot J s') := fun hm ↦
        isRedLabel_disjoint_isBlueLabel J ⟨(isRedLabel_def J _).mpr (Or.inl hm), hbs'⟩
      obtain ⟨q, hzq, hql⟩ := hglue_zero hsA' rJ' hrJ_fo' hrJ_ord' hnm_s'
      have hA_ret := (subAFixedReturn_length_le J (subUAtts_mem_subA hsA') hR_all).2.1
        (Or.inl hbs')
      have hq_I : q.length ≤ boundI R (J.graph.dist J.root u) := by
        have := (boundC_sub_eq' hz2 hzR).1
        rcases hcase' with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
        · have hs1 := subUZeroAtts_dist hs0; omega
        · have harml : subUArmLen J false s' = J.graph.dist J.root s' - 1 := subUArmLen_false ..
          have hs2 := subUPosAtts_dist hsP; omega
      exact ⟨⟨p, hp_p, hp_fo, hp_C, fun h ↦ (hnpos h).elim⟩,
        ⟨q, isZeroReturn_candValid J hzq, hq_I.trans (boundI_le_boundC hz_pos hzR),
          fun h ↦ (hnpos h).elim⟩⟩

/-- Full zero-saving specification of `indepRootOrient J` whenever `J.graph.ecc J.root ≤ R`. -/
theorem indepRootOrient_spec (J : ArmedRootedGraph α β) {R : ℕ}
    (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let oJ := indepRootOrient J
    let z := J.graph.dist J.root u
    (∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation oJ ∧
      p.length ≤ boundC R z ∧ (HasPosGeodesic J u → p.length ≤ boundI R z)) ∧
    (∃ q : J.graph.Walk u J.root, CandValid J oJ R 0 u q ∧ q.length ≤ boundC R z ∧
      (HasPosGeodesic J u → q.length ≤ boundI R z)) := by
  induction J using rooted_measure_induction generalizing R u with
  | h J ih =>
    dsimp only
    have hne : (rootNeighbors J).Nonempty := exists_mem_rootNeighbors_of_ordVert hu
    by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
    · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
      · exact indep_case2_spec J hconn hv huniq hR hu
      · exact indep_case3_spec J hconn htwo hR hu
    · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
      let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      let K := Comp.1
      have hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}) := Comp.2
      have huK : u ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self huD
      have huC : u ∈ (case1Child J hK).ordVerts := (case1Child_ordVerts J hK) ▸ ⟨hu, huK⟩
      have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
        rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
      obtain ⟨⟨pK, hpK, hfoK, hC_pK, hI_pK⟩, ⟨qK, hqK_c, hC_qK, hI_qK⟩⟩ :=
        ih (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK) heccK huC
      have hrest : (indepRootOrient J).restrict (case1Child_le J hK) =
          indepRootOrient (case1Child J hK) := by
        rw [indepRootOrient_case1 J hne hconn]; exact case1_glueOrientation_restrict ..
      have hd_eq : (case1Child J hK).graph.dist (case1Child J hK).root u =
          J.graph.dist J.root u := by
        rw [case1Child_root, case1Child_dist J hK (by
          rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
      have hpos_iff := case1_hasPosGeodesic_iff J hK huK
      exact ⟨⟨(pK.mapLe (case1Child_le J hK)).copy (case1Child_root J hK) rfl,
          (Graph.Walk.isPath_copy ..).mpr ((Graph.Walk.isPath_mapLe ..).mpr hpK),
          (followsOrientation_copy ..).mpr
            (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hfoK),
          by simpa [hd_eq] using hC_pK, fun hp ↦ by simpa [hd_eq] using hI_pK (hpos_iff.mpr hp)⟩,
        ⟨(qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK),
          case1_candValid_mapLe J hK hrest huK hqK_c,
          by simpa [hd_eq] using hC_qK, fun hp ↦ by simpa [hd_eq] using hI_qK (hpos_iff.mpr hp)⟩⟩

end IndepOrientSpec
end Papers.arxiv_2610_09648

