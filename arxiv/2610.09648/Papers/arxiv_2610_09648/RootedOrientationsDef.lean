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

public import Papers.arxiv_2610_09648.RootedSimpleGlue

/-!
# Recursive Rooted Orientations `𝒞` and `ℋ` (`arXiv:2610.09648`)

Defines the joint well-founded recursive orientation `rootedOrient isH J` corresponding to `𝒞`
(`isH = false`) and `ℋ` (`isH = true`), together with its case-unfolding lemmas, lexicographic
induction principle, and strong connectivity, for Section 3 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_09648.isOtherRedComp`, `isBlueComp`: branch-colour classification for
  components `U` of `J.graph - V(subA J)`.
* `Papers.arxiv_2610_09648.rootedMeasure`: lexicographic termination measure `(ecc, |V|)`.
* `Papers.arxiv_2610_09648.rootedOrient`: joint recursive orientation `𝒞` (`false`) and `ℋ`
  (`true`).
* `Papers.arxiv_2610_09648.rootedOrient_isStronglyConnected`: strong connectivity of
  `rootedOrient isH J`.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 195–246).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section RootedOrientDef
variable {α β : Type*}

/-- `U` lies in a single non-main-arm red branch of `J`. -/
def isOtherRedComp (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Prop :=
  ∃ v₀, isOtherRedLabel J v₀ ∧ ∀ x ∈ V(U) ∪ subUAtts J U, branchRoot J x = v₀

/-- `U` lies in blue branches outside secondary arm interiors. -/
def isBlueComp (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Prop :=
  ∀ x ∈ V(U) ∪ subUAtts J U,
    isBlueLabel J (branchRoot J x) ∧ ¬ isSecArmLabel J (branchRoot J x)

lemma isOtherRedComp_def (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    isOtherRedComp J U ↔
      ∃ v₀, isOtherRedLabel J v₀ ∧ ∀ x ∈ V(U) ∪ subUAtts J U, branchRoot J x = v₀ := Iff.rfl

lemma isBlueComp_def (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    isBlueComp J U ↔ ∀ x ∈ V(U) ∪ subUAtts J U,
      isBlueLabel J (branchRoot J x) ∧ ¬ isSecArmLabel J (branchRoot J x) := Iff.rfl

lemma subU_comp_color_cases (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) :
    (∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) ∨
      isOtherRedComp J U ∨ isBlueComp J U :=
  subU_color_trichotomy J hconn htwo hU

lemma isOtherRedComp_not_isBlueComp (J : ArmedRootedGraph α β)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (ho : isOtherRedComp J U) (hb : isBlueComp J U) : False := by
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨v₀, hv₀, hall⟩ := ho
  have hred : isRedLabel J v₀ := (isRedLabel_def J v₀).mpr (Or.inr hv₀)
  have hbl := (hb x (Or.inl hx)).1
  rw [hall x (Or.inl hx)] at hbl
  exact isRedLabel_disjoint_isBlueLabel J ⟨hred, hbl⟩

lemma isMainArmComp_not_isOtherRedComp (J : ArmedRootedGraph α β)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hm : ∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x))
    (ho : isOtherRedComp J U) : False := by
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨v₀, hv₀, hall⟩ := ho
  obtain ⟨s, hs, hms⟩ := (isMainArmLabel_def J _).mp (hm x (Or.inl hx))
  rw [hall x (Or.inl hx)] at hms
  have hbr := (branchRoot_armTarget J hs).trans hms
  exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs).1
    (J.armTargets_subset hs).2 (hbr ▸ hv₀)).1.2 hs

lemma isMainArmComp_not_isBlueComp (J : ArmedRootedGraph α β)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hm : ∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x))
    (hb : isBlueComp J U) : False := by
  obtain ⟨x, hx⟩ := hU.nonempty
  exact isRedLabel_disjoint_isBlueLabel J
    ⟨(isRedLabel_def J _).mpr (Or.inl (hm x (Or.inl hx))), (hb x (Or.inl hx)).1⟩

/-- Rule-selection flag for an outside component `U` in Case 3. -/
noncomputable def subU_ruleFor (isH : Bool) (J : ArmedRootedGraph α β)
    (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Bool := by
  classical exact isH && decide (isOtherRedComp J U)

lemma subU_ruleFor_true_iff (isH : Bool) (J : ArmedRootedGraph α β)
    (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    subU_ruleFor isH J U = true ↔ isH = true ∧ isOtherRedComp J U := by
  classical simp [subU_ruleFor]

lemma subU_ruleFor_false (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    subU_ruleFor false J U = false := by
  classical simp [subU_ruleFor]

/-- Orient an outside component either by `oU` (red) or `oU.reverse` (blue). -/
noncomputable def subU_compOrient (J : ArmedRootedGraph α β)
    (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) {G : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (oU : G.Orientation) :
    G.Orientation := by
  classical exact if isBlueComp J U then oU.reverse else oU

lemma subU_compOrient_of_blue (J : ArmedRootedGraph α β) {U G : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (oU : G.Orientation) (hb : isBlueComp J U) : subU_compOrient J U oU = oU.reverse := by
  classical simp [subU_compOrient, hb]

lemma subU_compOrient_of_not_blue (J : ArmedRootedGraph α β) {U G : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (oU : G.Orientation) (hnb : ¬ isBlueComp J U) : subU_compOrient J U oU = oU := by
  classical simp [subU_compOrient, hnb]

/-- Lexicographic termination measure `(J.graph.ecc J.root, Nat.card V(J.graph))`. -/
noncomputable def rootedMeasure (J : ArmedRootedGraph α β) : ℕ × ℕ :=
  (J.graph.ecc J.root, Nat.card V(J.graph))

private noncomputable def rootedMeasureRel (α β : Type*) :
    ArmedRootedGraph α β → ArmedRootedGraph α β → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) (rootedMeasure (α := α) (β := β))

private lemma rootedMeasureRel_wf (α β : Type*) : WellFounded (rootedMeasureRel α β) :=
  InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt)

lemma rooted_measure_induction {α β : Type*} (P : ArmedRootedGraph α β → Prop)
    (h : ∀ J, (∀ J', Prod.Lex (· < ·) (· < ·) (rootedMeasure J') (rootedMeasure J) → P J') →
      P J)
    (J : ArmedRootedGraph α β) : P J :=
  (rootedMeasureRel_wf α β).induction J h

lemma case1Child_rootedMeasure_lt (J : ArmedRootedGraph α β)
    (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    Prod.Lex (· < ·) (· < ·) (rootedMeasure (case1Child J hK)) (rootedMeasure J) := by
  have hecc : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ J.graph.ecc J.root := by
    rw [case1Child_root J hK]; exact case1Child_ecc_le J hK
  rcases lt_or_eq_of_le hecc with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · change Prod.Lex (· < ·) (· < ·) (rootedMeasure (case1Child J hK)) (rootedMeasure J)
    rw [rootedMeasure, rootedMeasure, heq]
    exact Prod.Lex.right _ (case1Child_card_lt J hdisc hK)

lemma case2Child_rootedMeasure_lt (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    Prod.Lex (· < ·) (· < ·) (rootedMeasure (case2Child J hconn hv huniq)) (rootedMeasure J) := by
  refine Prod.Lex.left _ _ ?_
  rw [case2Child_root J hconn hv huniq]
  have := case2Child_ecc_add_one J hconn hv huniq
  omega

lemma subUChild_rootedMeasure_lt (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) (rule2 : Bool) :
    Prod.Lex (· < ·) (· < ·) (rootedMeasure (subUChild J hconn htwo hU rule2))
      (rootedMeasure J) := by
  refine Prod.Lex.left _ _ ?_
  have := subUChild_ecc_add_one_le J hconn htwo hU rule2
  omega

lemma unique_or_two_rootNeighbors (J : ArmedRootedGraph α β) (hne : (rootNeighbors J).Nonempty) :
    (∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v) ∨
      (∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) := by
  obtain ⟨v, hv⟩ := hne
  by_cases hall : ∀ w ∈ rootNeighbors J, w = v
  · exact Or.inl ⟨v, hv, hall⟩
  · push Not at hall; obtain ⟨w, hw, hwne⟩ := hall
    exact Or.inr ⟨v, hv, w, hw, hwne.symm⟩

private lemma two_rootNeighbors_not_unique (J : ArmedRootedGraph α β)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) :
    ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v := by
  rintro ⟨v, _, huniq⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := htwo
  exact hne ((huniq v₁ hv₁).trans (huniq v₂ hv₂).symm)

private noncomputable def rootedOrientStep {α β : Type*} (J : ArmedRootedGraph α β)
    (rec : ∀ J' : ArmedRootedGraph α β, rootedMeasureRel α β J' J →
      Bool → J'.graph.Orientation)
    (isH : Bool) : J.graph.Orientation := by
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
          (rec (case2Child J hconn hv hu) (case2Child_rootedMeasure_lt J hconn hv hu) true)
      else
        have htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂ :=
          (unique_or_two_rootNeighbors J hne).resolve_left huniq
        subU_glueOrientation J hconn htwo (subU_ruleFor isH J) (subA_orient J) fun U hU ↦
          subU_compOrient J U (rec (subUChild J hconn htwo hU (subU_ruleFor isH J U))
            (subUChild_rootedMeasure_lt J hconn htwo hU (subU_ruleFor isH J U)) true)
    else
      case1_glueOrientation J fun K hK ↦
        rec (case1Child J hK) (case1Child_rootedMeasure_lt J hconn hK) isH
  else
    Graph.Orientation.ofEdgeEnds J.graph

/-- Joint well-founded rooted orientation construction: `rootedOrient false` is `𝒞` and
`rootedOrient true` is `ℋ` (`new.tex`, Lemma 3.3). -/
noncomputable def rootedOrient (isH : Bool) (J : ArmedRootedGraph α β) : J.graph.Orientation :=
  WellFounded.fix (rootedMeasureRel_wf α β) (rootedOrientStep (α := α) (β := β)) J isH

private lemma rootedOrient_eq_step (isH : Bool) (J : ArmedRootedGraph α β) :
    rootedOrient isH J =
      rootedOrientStep J (fun J' _ isH' ↦ rootedOrient isH' J') isH :=
  congrFun (WellFounded.fix_eq (rootedMeasureRel_wf α β) (rootedOrientStep (α := α) (β := β)) J)
    isH

lemma rootedOrient_case0 (isH : Bool) (J : ArmedRootedGraph α β) (hempty : rootNeighbors J = ∅) :
    rootedOrient isH J = Graph.Orientation.ofEdgeEnds J.graph := by
  classical
  have hne : ¬ (rootNeighbors J).Nonempty := by rw [hempty]; simp
  rw [rootedOrient_eq_step, rootedOrientStep]
  split_ifs; rfl

lemma rootedOrient_case1 (isH : Bool) (J : ArmedRootedGraph α β) (hne : (rootNeighbors J).Nonempty)
    (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected) :
    rootedOrient isH J =
      case1_glueOrientation J fun _ hK ↦ rootedOrient isH (case1Child J hK) := by
  classical
  rw [rootedOrient_eq_step, rootedOrientStep]
  split_ifs; rfl

lemma rootedOrient_case2 (isH : Bool) (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    ∃ (e₁ e₂ : β ⊕ ℕ) (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v),
      e₁ ≠ e₂ ∧
      (∀ hs : v ∈ J.armTargets, J.mainArm v hs = h₁.toWalk ∧ J.secArm v hs = h₂.toWalk) ∧
      rootedOrient isH J = case2_glueOrientation J hconn hv huniq h₁ h₂
        (rootedOrient true (case2Child J hconn hv huniq)) := by
  classical
  have hne : (rootNeighbors J).Nonempty := ⟨v, hv⟩
  have huniq_ex : ∃ w ∈ rootNeighbors J, ∀ z ∈ rootNeighbors J, z = w := ⟨v, hv, huniq⟩
  rw [rootedOrient_eq_step, rootedOrientStep]
  split_ifs
  dsimp only
  have hv_eq : huniq_ex.choose = v := huniq huniq_ex.choose huniq_ex.choose_spec.1
  subst hv_eq
  set hlinks := case2_exists_two_root_links J huniq_ex.choose_spec.1 huniq_ex.choose_spec.2
  refine ⟨hlinks.choose, hlinks.choose_spec.choose, hlinks.choose_spec.choose_spec.choose,
    hlinks.choose_spec.choose_spec.choose_spec.choose,
    hlinks.choose_spec.choose_spec.choose_spec.choose_spec.1,
    hlinks.choose_spec.choose_spec.choose_spec.choose_spec.2, rfl⟩

lemma rootedOrient_case3 (isH : Bool) (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) :
    rootedOrient isH J = subU_glueOrientation J hconn htwo (subU_ruleFor isH J) (subA_orient J)
      (fun U hU ↦ subU_compOrient J U
        (rootedOrient true (subUChild J hconn htwo hU (subU_ruleFor isH J U)))) := by
  classical
  have hne : (rootNeighbors J).Nonempty := let ⟨v₁, hv₁, _⟩ := htwo; ⟨v₁, hv₁⟩
  have hnot_uniq : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v :=
    two_rootNeighbors_not_unique J htwo
  rw [rootedOrient_eq_step, rootedOrientStep]
  split_ifs; rfl

lemma isStronglyConnected_reverse {γ δ : Type*} {G : Graph γ δ} {o : G.Orientation}
    (ho : @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩) :
    @Quiver.IsStronglyConnected V(G) ⟨o.reverse.Hom⟩ := by
  intro a b
  obtain ⟨p : TauCeti.ArrowWalk o.Hom b a⟩ := ho b a
  obtain ⟨w, _, _⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
    (Graph.Orientation.edist_le_length p)
  exact (Graph.Orientation.nonempty_arrowWalk_iff o.reverse a b).mpr
    ⟨(o.forgetWalk w).reverse, (Graph.Walk.followsOrientation_reverse _).mpr
      (o.followsOrientation_forgetWalk w)⟩

/-- For every `isH` and `J : ArmedRootedGraph α β`, `rootedOrient isH J` is strongly connected. -/
theorem rootedOrient_isStronglyConnected (isH : Bool) (J : ArmedRootedGraph α β) :
    @Quiver.IsStronglyConnected V(J.graph) ⟨(rootedOrient isH J).Hom⟩ := by
  induction J using rooted_measure_induction generalizing isH with
  | h J ih =>
    by_cases hne : (rootNeighbors J).Nonempty
    · by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
      · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
        · obtain ⟨e₁, e₂, h₁, h₂, hne', _, heq⟩ := rootedOrient_case2 isH J hconn hv huniq
          rw [heq]
          exact case2_glueOrientation_isStronglyConnected J hconn hv huniq h₁ h₂ hne' _
            (ih _ (case2Child_rootedMeasure_lt J hconn hv huniq) true)
        · rw [rootedOrient_case3 isH J hconn htwo]
          refine subU_glueOrientation_isStronglyConnected J hconn htwo _ (subA_orient J)
            (subA_orient_isStronglyConnected J) _ fun U hU ↦ ?_
          by_cases hb : isBlueComp J U
          · rw [subU_compOrient_of_blue J _ hb]
            exact isStronglyConnected_reverse
              (ih _ (subUChild_rootedMeasure_lt J hconn htwo hU _) true)
          · rw [subU_compOrient_of_not_blue J _ hb]
            exact ih _ (subUChild_rootedMeasure_lt J hconn htwo hU _) true
      · rw [rootedOrient_case1 isH J hne hconn]
        exact case1_glueOrientation_isStronglyConnected J _ fun K hK ↦
          ih _ (case1Child_rootedMeasure_lt J hconn hK) isH
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [rootedOrient_case0 isH J hne]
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

end RootedOrientDef

end Papers.arxiv_2610_09648
