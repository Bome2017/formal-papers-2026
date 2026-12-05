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

public import Papers.arxiv_2610_09648.IndependentOrient
import Mathlib.Tactic.Zify

/-!
# Child-Path Selection for Independent Rooted Orientations (`arXiv:2610.09648`)

Defines the minimum-length `𝒞` child candidates (`indepChildMinInput`, `indepChildMinReturn`),
the recursive parent path selections (`indepSelectedInput`, `indepSelectedReturn`), and their
branch-level unfolding and restoration lemmas for Section 3.2 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.ChildInputCand`, `ChildReturnCand`: eligible `𝒞` child candidates.
* `Papers.arxiv_2610_09648.indepChildMinInput`, `indepChildMinReturn`: minimum-length `𝒞`
  child candidates.
* `Papers.arxiv_2610_09648.indepSelectedInput`, `indepSelectedReturn`: selected parent input
  and return walks without re-minimization.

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

section SelectionHelpers
variable {α β : Type*}

private lemma exists_min_pred {γ : Type*} {P : γ → Prop} {len : γ → ℕ}
    (hne : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → len x ≤ len y := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hx, hlen⟩ :=
    Nat.sInf_mem (s := {k | ∃ x, P x ∧ len x = k}) ⟨len x₀, x₀, hx₀, rfl⟩
  exact ⟨x, hx, fun y hy ↦ hlen ▸ Nat.sInf_le ⟨y, hy, rfl⟩⟩

/-- Fallback undirected path from `J.root` to an ordinary vertex `u`. -/
noncomputable def fallbackIn (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : J.graph.Walk J.root u :=
  (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).exists_isPath.choose

/-- Fallback undirected path from an ordinary vertex `u` to `J.root`. -/
noncomputable def fallbackOut (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : J.graph.Walk u J.root :=
  (fallbackIn J hu).reverse

lemma ord_pos_dist_step {J : ArmedRootedGraph α β} {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    1 ≤ J.graph.dist J.root u :=
  (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).pos_dist_of_ne
    (Ne.symm ((mem_ordVerts_iff J).mp hu).2.1)

lemma exists_rootNeighbor_ord_step {J : ArmedRootedGraph α β} {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : (rootNeighbors J).Nonempty := by
  obtain ⟨p, -, hlen⟩ :=
    (J.connected.reachable J.root_mem (J.ordVerts_subset hu)).exists_path_of_dist
  have hpos : 0 < p.length := hlen.symm ▸ ord_pos_dist_step hu
  cases p with
  | nil => simp at hpos
  | @cons _ w _ e hl _ => exact ⟨w, (mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩⟩

lemma notMem_subA_depth2_step (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (hnotA : u ∉ V(subA J)) :
    2 ≤ J.graph.dist J.root u := by
  have h1 := ord_pos_dist_step hu
  by_contra hlt
  exact hnotA (rootNeighbors_subset_subA J hconn htwo
    (mem_rootNeighbors_of_dist_eq_one J (by omega)))

lemma main_not_otherRed_step (J : ArmedRootedGraph α β)
    {v : α ⊕ ℕ} (hm : isMainArmLabel J v) (ho : isOtherRedLabel J v) : False := by
  obtain ⟨s, hs, hms⟩ := (isMainArmLabel_def J v).mp hm
  exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs).1 (J.armTargets_subset hs).2
    ((branchRoot_armTarget J hs).trans hms ▸ ho)).1.2 hs

lemma case2_targets_sub_step (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    J.armTargets ⊆ {v} := fun s hs ↦ by
  have hm1 : walkGetVert (J.mainArm s hs) 1 ∈ rootNeighbors J := by
    cases hw : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
  have hm_sup : v ∈ (J.mainArm s hs).support := by
    rw [← huniq _ hm1]; cases hw : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons _ _ q => simp [q.start_mem_support]
  have hs1 : walkGetVert (J.secArm s hs) 1 ∈ rootNeighbors J := by
    cases hw : J.secArm s hs with
    | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
  have hs_sup : v ∈ (J.secArm s hs).support := by
    rw [← huniq _ hs1]; cases hw : J.secArm s hs with
    | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
    | cons _ _ q => simp [q.start_mem_support]
  rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs) v
    hm_sup hs_sup with h0 | hsv
  · exact ((rootNeighbors_subset J hv).2 h0).elim
  · exact mem_singleton_iff.mpr hsv.symm

lemma case2Child_ord_mem_step (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huv : u ≠ v) :
    u ∈ (case2Child J hconn hv huniq).ordVerts := by
  rw [mem_ordVerts_iff, case2Child_graph, case2Child_root, Graph.vertexSet_deleteVerts]
  refine ⟨⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩, huv, fun hi ↦ ?_⟩
  rw [mem_armInteriors_iff] at hi; rcases hi with ⟨s, hs, -⟩
  rw [case2Child_armTargets] at hs; exact hs

lemma case2Child_dist_pred_step (J : ArmedRootedGraph α β)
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

lemma rho_le_D_ord_step {V : Type*} {G : SimpleGraph V} {ρ D : ℕ}
    {J : ArmedRootedGraph V (Sym2 V)} (hD : ∀ x y : V, G.dist x y ≤ D)
    (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z) {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) : ρ ≤ D := by
  obtain ⟨x₀, _⟩ := J.ordVerts_eq_inl hu
  obtain ⟨Z, hZ⟩ := hρ x₀
  exact hZ.trans (hD x₀ Z)

end SelectionHelpers

section SelectionDefs
variable {α β : Type*}

/-- Predicate defining eligible `𝒞` child input candidates at parameter `(R', g, z')`. -/
@[expose] def ChildInputCand (JC : ArmedRootedGraph α β) (oC : JC.graph.Orientation)
    (R' g z' : ℕ) (u : α ⊕ ℕ) (pC : JC.graph.Walk JC.root u) : Prop :=
  pC.IsPath ∧ pC.FollowsOrientation oC ∧ pC.length ≤ boundC R' z' ∧
    (pC.length : ℤ) ≤ (boundA R' : ℤ) - g

/-- Predicate defining eligible `𝒞` child return candidates at parameter `(R', g, z')`. -/
@[expose] def ChildReturnCand (JC : ArmedRootedGraph α β) (oC : JC.graph.Orientation)
    (R' g z' : ℕ) (u : α ⊕ ℕ) (qC : JC.graph.Walk u JC.root) : Prop :=
  CandValid JC oC R' 0 u qC ∧ qC.length ≤ boundC R' z' ∧ (qC.length : ℤ) ≤ (boundA R' : ℤ) - g

/-- Chosen minimum-length `𝒞` child input walk for `ChildInputCand`. -/
noncomputable def indepChildMinInput (JC : ArmedRootedGraph α β) (R' g z' : ℕ)
    {u : α ⊕ ℕ} (hu : u ∈ JC.ordVerts) : JC.graph.Walk JC.root u := by
  classical
  exact if hne : ∃ pC : JC.graph.Walk JC.root u,
      ChildInputCand JC (rootedOrient false JC) R' g z' u pC then
    (exists_min_pred (len := Graph.Walk.length) hne).choose
  else
    fallbackIn JC hu

/-- Chosen minimum-length `𝒞` child return walk for `ChildReturnCand`. -/
noncomputable def indepChildMinReturn (JC : ArmedRootedGraph α β) (R' g z' : ℕ)
    {u : α ⊕ ℕ} (hu : u ∈ JC.ordVerts) : JC.graph.Walk u JC.root := by
  classical
  exact if hne : ∃ qC : JC.graph.Walk u JC.root,
      ChildReturnCand JC (rootedOrient false JC) R' g z' u qC then
    (exists_min_pred (len := Graph.Walk.length) hne).choose
  else
    fallbackOut JC hu

lemma indepChildMinInput_spec (JC : ArmedRootedGraph α β) {R' g z' : ℕ}
    {u : α ⊕ ℕ} (hu : u ∈ JC.ordVerts)
    (hne : ∃ pC : JC.graph.Walk JC.root u,
      ChildInputCand JC (rootedOrient false JC) R' g z' u pC) :
    ChildInputCand JC (rootedOrient false JC) R' g z' u
      (indepChildMinInput JC R' g z' hu) ∧
    ∀ pC : JC.graph.Walk JC.root u,
      ChildInputCand JC (rootedOrient false JC) R' g z' u pC →
      (indepChildMinInput JC R' g z' hu).length ≤ pC.length := by
  classical
  unfold indepChildMinInput; rw [dite_eq_left hne]
  exact (exists_min_pred (len := Graph.Walk.length) hne).choose_spec

lemma indepChildMinReturn_spec (JC : ArmedRootedGraph α β) {R' g z' : ℕ}
    {u : α ⊕ ℕ} (hu : u ∈ JC.ordVerts)
    (hne : ∃ qC : JC.graph.Walk u JC.root,
      ChildReturnCand JC (rootedOrient false JC) R' g z' u qC) :
    ChildReturnCand JC (rootedOrient false JC) R' g z' u
      (indepChildMinReturn JC R' g z' hu) ∧
    ∀ qC : JC.graph.Walk u JC.root,
      ChildReturnCand JC (rootedOrient false JC) R' g z' u qC →
      (indepChildMinReturn JC R' g z' hu).length ≤ qC.length := by
  classical
  unfold indepChildMinReturn; rw [dite_eq_left hne]
  exact (exists_min_pred (len := Graph.Walk.length) hne).choose_spec

private lemma ltEcc_in_nonempty (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) :
    ∃ p : J.graph.Walk J.root u, p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC (J.graph.ecc J.root) (J.graph.dist J.root u) ∧
      (HasPosGeodesic J u →
        p.length ≤ boundI (J.graph.ecc J.root) (J.graph.dist J.root u)) :=
  (indepRootOrient_spec J le_rfl hu).1

private lemma ltEcc_ret_nonempty (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) :
    ∃ q : J.graph.Walk u J.root, CandValid J (indepRootOrient J) (J.graph.ecc J.root) 0 u q ∧
      q.length ≤ boundC (J.graph.ecc J.root) (J.graph.dist J.root u) ∧
      (HasPosGeodesic J u →
        q.length ≤ boundI (J.graph.ecc J.root) (J.graph.dist J.root u)) :=
  (indepRootOrient_spec J le_rfl hu).2

private noncomputable def ltEccInput (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : J.graph.Walk J.root u :=
  (exists_min_pred (len := Graph.Walk.length) (ltEcc_in_nonempty J hu)).choose

private noncomputable def ltEccReturn (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : J.graph.Walk u J.root :=
  (exists_min_pred (len := Graph.Walk.length) (ltEcc_ret_nonempty J hu)).choose

private lemma subU_agree_not_blue (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hnb : ¬ isBlueComp J U) :
    ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E((subUChild J hconn htwo hU false).graph))
      {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      (((rootedOrient false (subUChild J hconn htwo hU false)).tail ⟨e, heC⟩ : α ⊕ ℕ) =
          mapSubUVert J U a ∧
       ((rootedOrient false (subUChild J hconn htwo hU false)).head ⟨e, heC⟩ : α ⊕ ℕ) =
          mapSubUVert J U b) →
      (((indepRootOrient J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
       ((indepRootOrient J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {_} he heJ heC {_ _} hl h ↦ by
  rw [indepRootOrient_case3 J hconn htwo]
  exact (subU_glueOrientation_agrees_comp J hconn htwo (fun _ ↦ false) (subA_orient J) _ hU
    he heJ heC hl).mpr (by rwa [subU_compOrient_of_not_blue J _ hnb])

private lemma subU_agree_blue (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hb : isBlueComp J U) :
    ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E((subUChild J hconn htwo hU false).graph))
      {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      (((rootedOrient false (subUChild J hconn htwo hU false)).reverse.tail ⟨e, heC⟩ : α ⊕ ℕ) =
          mapSubUVert J U a ∧
       ((rootedOrient false (subUChild J hconn htwo hU false)).reverse.head ⟨e, heC⟩ : α ⊕ ℕ) =
          mapSubUVert J U b) →
      (((indepRootOrient J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
       ((indepRootOrient J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {_} he heJ heC {_ _} hl h ↦ by
  rw [indepRootOrient_case3 J hconn htwo]
  exact (subU_glueOrientation_agrees_comp J hconn htwo (fun _ ↦ false) (subA_orient J) _ hU
    he heJ heC hl).mpr (by rwa [subU_compOrient_of_blue J _ hb])

private lemma mapLe_transfer_sel {γ δ : Type*} {G H : Graph γ δ} (hle : G ≤ H) {a b : γ}
    (w : H.Walk a b) (he : ∀ e ∈ w.edges, e ∈ E(G)) : (w.transfer hle he).mapLe hle = w := by
  induction w with
  | nil =>
    cases hw : (Graph.Walk.nil.transfer hle he).mapLe hle with
    | nil => rfl
    | cons _ _ _ => have hl := congrArg Graph.Walk.length hw; simp at hl
  | @cons _ _ _ _ _ q ih =>
    simp only [Graph.Walk.transfer_cons, Graph.Walk.mapLe_cons]
    exact congrArg (Graph.Walk.cons _ _) (ih _)

private lemma subU_secArm_rev_fo (J : ArmedRootedGraph α β)
    (hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J)
    {s : α ⊕ ℕ} (hsT : s ∈ J.armTargets) :
    (J.secArm s hsT).reverse.FollowsOrientation (indepRootOrient J) := by
  have h1 := followsOrientation_mapLe_of_restrict (subA_le J) hrestA (subA_orient_arms J hsT).2
  have h2 : (((J.secArm s hsT).reverse.transfer (subA_le J) fun e he ↦
      subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hsT, Or.inr
        (List.mem_reverse.mp (Graph.Walk.edges_reverse (J.secArm s hsT) ▸ he))⟩)).mapLe
      (subA_le J)) = (J.secArm s hsT).reverse := mapLe_transfer_sel ..
  exact h2 ▸ h1

lemma subUNonBlueInput_exists (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (huU : u ∈ V(U))
    (hok : (∃ pU : (subUChild J hconn htwo hU false).graph.Walk
        (subUChild J hconn htwo hU false).root u,
        pU.IsPath ∧ pU.FollowsOrientation (rootedOrient false (subUChild J hconn htwo hU false)) ∧
        pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ ¬ isBlueComp J U) :
    ∃ p : J.graph.Walk J.root u,
      p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      ∃ (s : α ⊕ ℕ) (hsA : s ∈ subUAtts J U) (pU_len : ℕ),
        pU_len ≤ boundC (R - 1) (J.graph.dist J.root u - 1) ∧
        ((s ∈ subUZeroAtts J U ∧
            p.length ≤ (subAFixedInput J (subUAtts_mem_subA hsA)).length + pU_len) ∨
         (s ∈ subUPosAtts J U ∧
            p.length + (J.graph.dist J.root s - 1) ≤
              (subAFixedInput J (subUAtts_mem_subA hsA)).length + pU_len)) := by
  classical
  have hpU_s := hok.1.choose_spec
  obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ := subUChild_restore_input J hconn htwo hU false
    (indepRootOrient J) (rootedOrient false (subUChild J hconn htwo hU false))
    (subU_agree_not_blue J hconn htwo hU hok.2) huU hpU_s.1 hpU_s.2.1
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA
    (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA))
    (subAFixedInput_isPath J (subUAtts_mem_subA hsA))
    (subAFixedInput_followsOrientation J (subUAtts_mem_subA hsA)) rJ hrJ_fo hrJ_ord
  refine ⟨p, hp_p, hp_fo, s, hsA, hok.1.choose.length, hpU_s.2.2, ?_⟩
  rcases hrJ_len with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
  · exact Or.inl ⟨hs0, by omega⟩
  · have harml : subUArmLen J false s = J.graph.dist J.root s - 1 := subUArmLen_false ..
    exact Or.inr ⟨hsP, by omega⟩

/-- Selected input walk to `u` in a non-blue Case 3 component `U`. -/
noncomputable def subUNonBlueInput (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) :
    J.graph.Walk J.root u := by
  classical
  let JC := subUChild J hconn htwo hU false
  exact if hok : (∃ pU : JC.graph.Walk JC.root u,
      pU.IsPath ∧ pU.FollowsOrientation (rootedOrient false JC) ∧
      pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ ¬ isBlueComp J U then
    (subUNonBlueInput_exists J hconn htwo hU R huU hok).choose
  else fallbackIn J hu

lemma subUNonBlueInput_eq_choose (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U))
    (hok : (∃ pU : (subUChild J hconn htwo hU false).graph.Walk
        (subUChild J hconn htwo hU false).root u,
        pU.IsPath ∧
        pU.FollowsOrientation (rootedOrient false (subUChild J hconn htwo hU false)) ∧
        pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ ¬ isBlueComp J U) :
    subUNonBlueInput J hconn htwo hU R hu huU =
      (subUNonBlueInput_exists J hconn htwo hU R huU hok).choose := by
  classical unfold subUNonBlueInput; exact dite_eq_left hok

lemma subUBlueInput_exists (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : α ⊕ ℕ} (huU : u ∈ V(U)) (hb : isBlueComp J U)
    (qU : (subUChild J hconn htwo hU false).graph.Walk u (subUChild J hconn htwo hU false).root)
    (hq_ok : qU.IsPath ∧
      qU.FollowsOrientation (rootedOrient false (subUChild J hconn htwo hU false))) :
    ∃ p : J.graph.Walk J.root u,
      p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      ∃ (s : α ⊕ ℕ) (hsA : s ∈ subUAtts J U),
        p.length ≤ (subAFixedInput J (subUAtts_mem_subA hsA)).length + qU.length := by
  classical
  obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ := subUChild_restore_input J hconn htwo hU false
    (indepRootOrient J) (rootedOrient false (subUChild J hconn htwo hU false)).reverse
    (subU_agree_blue J hconn htwo hU hb) huU ((Graph.Walk.isPath_reverse qU).mpr hq_ok.1)
    ((Graph.Walk.followsOrientation_reverse qU).mpr hq_ok.2)
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨p, hp_p, hp_fo, hp_len⟩ := subUChild_glue_input_with_subA J hrestA
    (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA))
    (subAFixedInput_isPath J (subUAtts_mem_subA hsA))
    (subAFixedInput_followsOrientation J (subUAtts_mem_subA hsA)) rJ hrJ_fo hrJ_ord
  have hrJ_le : rJ.length ≤ qU.length := by
    rcases hrJ_len with ⟨_, hrl⟩ | ⟨_, hrl⟩ <;> [rw [Graph.Walk.length_reverse] at hrl;
      rw [Graph.Walk.length_reverse] at hrl] <;> omega
  exact ⟨p, hp_p, hp_fo, s, hsA, by omega⟩

/-- Selected input walk to `u` in a blue Case 3 component `U`, restored from a minimum child
return. -/
noncomputable def subUBlueInput (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R g : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) :
    J.graph.Walk J.root u := by
  classical
  let JC := subUChild J hconn htwo hU false
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
  let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
  exact if hok : isBlueComp J U then
    if hq_ok : qU.IsPath ∧ qU.FollowsOrientation (rootedOrient false JC) then
      (subUBlueInput_exists J hconn htwo hU huU hok qU hq_ok).choose
    else fallbackIn J hu
  else fallbackIn J hu

lemma subUBlueInput_eq_choose (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R g : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U))
    {huJC : u ∈ (subUChild J hconn htwo hU false).ordVerts} (hb : isBlueComp J U)
    (hq_ok : let JC := subUChild J hconn htwo hU false
      let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
      qU.IsPath ∧ qU.FollowsOrientation (rootedOrient false JC)) :
    let JC := subUChild J hconn htwo hU false
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    subUBlueInput J hconn htwo hU R g hu huU =
      (subUBlueInput_exists J hconn htwo hU huU hb qU hq_ok).choose := by
  classical unfold subUBlueInput; dsimp only; rw [dite_eq_left hb, dite_eq_left hq_ok]

lemma subUBlueReturn_exists (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (huU : u ∈ V(U))
    (hok : (∃ pU : (subUChild J hconn htwo hU false).graph.Walk
        (subUChild J hconn htwo hU false).root u,
        pU.IsPath ∧
        pU.FollowsOrientation (rootedOrient false (subUChild J hconn htwo hU false)) ∧
        pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ isBlueComp J U) :
    ∃ q : J.graph.Walk u J.root,
      IsZeroReturn J (indepRootOrient J) q ∧
      ∃ (s : α ⊕ ℕ) (hsA : s ∈ subUAtts J U) (pU_len : ℕ),
        pU_len ≤ boundC (R - 1) (J.graph.dist J.root u - 1) ∧
        ((s ∈ subUZeroAtts J U ∧
            q.length ≤ pU_len + (subAFixedReturn J (subUAtts_mem_subA hsA)).length) ∨
         (s ∈ subUPosAtts J U ∧
            q.length + (J.graph.dist J.root s - 1) ≤
              pU_len + (subAFixedReturn J (subUAtts_mem_subA hsA)).length)) := by
  classical
  have hpU_s := hok.1.choose_spec
  obtain ⟨s, hsA, rJ, -, hrJ_fo, hrJ_ord, hrJ_len⟩ := subUChild_restore_return J hconn htwo hU false
    (indepRootOrient J) (rootedOrient false (subUChild J hconn htwo hU false)).reverse
    (subU_agree_blue J hconn htwo hU hok.2) huU ((Graph.Walk.isPath_reverse _).mpr hpU_s.1)
    ((Graph.Walk.followsOrientation_reverse _).mpr hpU_s.2.1)
  have hs_subA := subUAtts_mem_subA hsA
  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
  have hbs := ((isBlueComp_def J U).mp hok.2 s (Or.inr hsA)).1
  have hs_ntar : s ∉ J.armTargets := fun htar ↦ isRedLabel_disjoint_isBlueLabel J
    ⟨(isRedLabel_def J _).mpr (Or.inl ((isMainArmLabel_def J _).mpr
      ⟨s, htar, (branchRoot_armTarget J htar).symm⟩)), hbs⟩
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
    subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord hs_ntar
  obtain ⟨h₀J, w, -, hwp, hwfo, hwlen, hword⟩ := subUChild_glue_zero_return J hrestA rJ hrJ_fo
    hrJ_ord h₀ rA (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
  have hzero : IsZeroReturn J (indepRootOrient J) (w.append h₀J.toWalk) :=
    (isZeroReturn_def J (indepRootOrient J) _).mpr ⟨hwp, hwfo, e₀, y₀, h₀J, w, rfl, hy₀, hword⟩
  have hpr_len := congrArg Graph.Walk.length hpr
  have hlen' : (w.append h₀J.toWalk).length ≤ rJ.length + (subAFixedReturn J hs_subA).length := by
    omega
  refine ⟨w.append h₀J.toWalk, hzero, s, hsA, hok.1.choose.length, hpU_s.2.2, ?_⟩
  rcases hrJ_len with ⟨hs0, hrl⟩ | ⟨hsP, hrl⟩
  · rw [Graph.Walk.length_reverse] at hrl; exact Or.inl ⟨hs0, by omega⟩
  · have harml : subUArmLen J false s = J.graph.dist J.root s - 1 := subUArmLen_false ..
    rw [Graph.Walk.length_reverse] at hrl; exact Or.inr ⟨hsP, by omega⟩

/-- Selected return walk from `u` in a blue Case 3 component `U`. -/
noncomputable def subUBlueReturn (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) :
    J.graph.Walk u J.root := by
  classical
  let JC := subUChild J hconn htwo hU false
  exact if hok : (∃ pU : JC.graph.Walk JC.root u,
      pU.IsPath ∧ pU.FollowsOrientation (rootedOrient false JC) ∧
      pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ isBlueComp J U then
    (subUBlueReturn_exists J hconn htwo hU R huU hok).choose
  else fallbackOut J hu

lemma subUBlueReturn_eq_choose (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U))
    (hok : (∃ pU : (subUChild J hconn htwo hU false).graph.Walk
        (subUChild J hconn htwo hU false).root u,
        pU.IsPath ∧
        pU.FollowsOrientation (rootedOrient false (subUChild J hconn htwo hU false)) ∧
        pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ isBlueComp J U) :
    subUBlueReturn J hconn htwo hU R hu huU =
      (subUBlueReturn_exists J hconn htwo hU R huU hok).choose := by
  classical unfold subUBlueReturn; exact dite_eq_left hok

/-- Predicate asserting that `qU` in a main-arm Case 3 component restores to a zero attachment
(length-1 parent arm). -/
@[expose] def SubURestoreMainZero (J : ArmedRootedGraph α β)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (u : α ⊕ ℕ) (qULen : ℕ) : Prop :=
  ∃ s ∈ subUZeroAtts J U, ∃ rJ : J.graph.Walk u s,
    rJ.IsPath ∧ rJ.FollowsOrientation (indepRootOrient J) ∧
    (∀ z ∈ rJ.support, z ∈ J.ordVerts) ∧ rJ.length = qULen

lemma subUMainReturn_exists (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (huU : u ∈ V(U))
    (qU : (subUChild J hconn htwo hU false).graph.Walk u (subUChild J hconn htwo hU false).root)
    (hok : (∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) ∧
      CandValid (subUChild J hconn htwo hU false)
        (rootedOrient false (subUChild J hconn htwo hU false)) (R - 1) 0 u qU) :
    ∃ q : J.graph.Walk u J.root,
      (SubURestoreMainZero J (U := U) u qU.length ∧ q.length = qU.length + 1 ∧
        ∃ s, IsPosReturn J (indepRootOrient J) q s ∧ J.graph.dist J.root s = 1) ∨
      (¬ SubURestoreMainZero J (U := U) u qU.length ∧
        ((∃ s ∈ subUPosAtts J U, s ∈ J.armTargets ∧ IsPosReturn J (indepRootOrient J) q s ∧
            q.length = qU.length + 1 ∧
            qU.length ≤ boundI (R - 1) ((subUChild J hconn htwo hU false).graph.dist
              (subUChild J hconn htwo hU false).root u) ∧
            qU.length ≤ boundW (R - 1) ((subUChild J hconn htwo hU false).graph.dist
              (subUChild J hconn htwo hU false).root s)) ∨
         (IsZeroReturn J (indepRootOrient J) q ∧ ∃ (s : α ⊕ ℕ) (hsP : s ∈ subUPosAtts J U),
            q.length + (J.graph.dist J.root s - 1) ≤
              qU.length + (subAFixedReturn J (subUAtts_mem_subA (subUPosAtts_mem_att hsP))).length ∧
            qU.length ≤ boundI (R - 1) ((subUChild J hconn htwo hU false).graph.dist
              (subUChild J hconn htwo hU false).root u)))) := by
  classical
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  by_cases hz0 : SubURestoreMainZero J (U := U) u qU.length
  · obtain ⟨s, hs0, rJ, hrp, hrfo, hrord, hrl⟩ := id hz0
    have hsT := (subUZeroAtts_redMain_armTargets J hconn htwo hU hok.1 hs0).1
    obtain ⟨hqp, hqfo, hqlen⟩ := subUChild_glue_return_arm J hsT rJ hrp hrfo hrord (Or.inr rfl)
      (subU_secArm_rev_fo J hrestA hsT)
    have hs1 : J.graph.dist J.root s = 1 := subUZeroAtts_dist hs0
    have hpos : IsPosReturn J (indepRootOrient J) (rJ.append (J.secArm s hsT).reverse) s :=
      (isPosReturn_def J _ _ s).mpr ⟨hqp, hqfo, hsT, rJ, Or.inr rfl, hrp, hrord⟩
    exact ⟨rJ.append (J.secArm s hsT).reverse, Or.inl ⟨hz0, by omega, s, hpos, hs1⟩⟩
  · have hnb : ¬ isBlueComp J U := fun hb ↦ isMainArmComp_not_isBlueComp J hU hok.1 hb
    obtain ⟨s, hsP, rJ, hrp, hrfo, hrord, hrl, hI_U, hW_U, -⟩ :=
      (subU_restore_candValid J hconn htwo hU false (indepRootOrient J)
        (rootedOrient false (subUChild J hconn htwo hU false))
        (subU_agree_not_blue J hconn htwo hU hnb) huU hok.2).resolve_left hz0
    have harml : subUArmLen J false s = J.graph.dist J.root s - 1 := subUArmLen_false ..
    have hrl' : rJ.length + (J.graph.dist J.root s - 1) = qU.length := harml ▸ hrl
    have hw2 : 2 ≤ J.graph.dist J.root s := subUPosAtts_dist hsP
    by_cases htar : s ∈ J.armTargets
    · obtain ⟨hqp, hqfo, hqlen⟩ := subUChild_glue_return_arm J htar rJ hrp hrfo hrord (Or.inr rfl)
        (subU_secArm_rev_fo J hrestA htar)
      have hpos : IsPosReturn J (indepRootOrient J) (rJ.append (J.secArm s htar).reverse) s :=
        (isPosReturn_def J _ _ s).mpr ⟨hqp, hqfo, htar, rJ, Or.inr rfl, hrp, hrord⟩
      exact ⟨rJ.append (J.secArm s htar).reverse,
        Or.inr ⟨hz0, Or.inl ⟨s, hsP, htar, hpos, by omega, hI_U, hW_U⟩⟩⟩
    · have hs_subA := subUAtts_mem_subA (subUPosAtts_mem_att hsP)
      have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hsP))
      obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
        subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord htar
      obtain ⟨h₀J, w, -, hwp, hwfo, hwlen, hword⟩ := subUChild_glue_zero_return J hrestA rJ hrfo
        hrord h₀ rA (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
      have hzero : IsZeroReturn J (indepRootOrient J) (w.append h₀J.toWalk) :=
        (isZeroReturn_def J (indepRootOrient J) _).mpr ⟨hwp, hwfo, e₀, y₀, h₀J, w, rfl, hy₀, hword⟩
      have hpr_len := congrArg Graph.Walk.length hpr
      exact ⟨w.append h₀J.toWalk, Or.inr ⟨hz0, Or.inr ⟨hzero, s, hsP, by omega, hI_U⟩⟩⟩

/-- Selected return walk from `u` in a main-arm Case 3 component `U`. -/
noncomputable def subUMainReturn (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R g : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) :
    J.graph.Walk u J.root := by
  classical
  let JC := subUChild J hconn htwo hU false
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
  let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
  exact if hok : (∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) ∧
      CandValid JC (rootedOrient false JC) (R - 1) 0 u qU then
    (subUMainReturn_exists J hconn htwo hU R huU qU hok).choose
  else fallbackOut J hu

lemma subUMainReturn_eq_choose (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R g : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U))
    {huJC : u ∈ (subUChild J hconn htwo hU false).ordVerts}
    (hok : let JC := subUChild J hconn htwo hU false
      let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
      (∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) ∧
        CandValid JC (rootedOrient false JC) (R - 1) 0 u qU) :
    let JC := subUChild J hconn htwo hU false
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    subUMainReturn J hconn htwo hU R g hu huU =
      (subUMainReturn_exists J hconn htwo hU R huU qU hok).choose := by
  classical unfold subUMainReturn; dsimp only; exact dite_eq_left hok

lemma subUOtherRedReturn_exists (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R : ℕ) {u : α ⊕ ℕ} (huU : u ∈ V(U))
    (qU : (subUChild J hconn htwo hU false).graph.Walk u (subUChild J hconn htwo hU false).root)
    (hok : isOtherRedComp J U ∧ CandValid (subUChild J hconn htwo hU false)
      (rootedOrient false (subUChild J hconn htwo hU false)) (R - 1) 0 u qU) :
    ∃ q : J.graph.Walk u J.root,
      IsZeroReturn J (indepRootOrient J) q ∧
      ∃ (s : α ⊕ ℕ) (hsA : s ∈ subUAtts J U),
        q.length ≤ qU.length + (subAFixedReturn J (subUAtts_mem_subA hsA)).length := by
  classical
  have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU hok.1 hb
  obtain ⟨s, hsA, rJ, hrJ_fo, hrJ_ord, hrJ_le⟩ : ∃ s ∈ subUAtts J U, ∃ rJ : J.graph.Walk u s,
      rJ.FollowsOrientation (indepRootOrient J) ∧ (∀ z ∈ rJ.support, z ∈ J.ordVerts) ∧
      rJ.length ≤ qU.length := by
    rcases subU_restore_candValid J hconn htwo hU false (indepRootOrient J)
        (rootedOrient false (subUChild J hconn htwo hU false))
        (subU_agree_not_blue J hconn htwo hU hnb) huU hok.2 with
      ⟨s, hs0, rJ, -, hfo, hord, hl⟩ | ⟨s, hsP, rJ, -, hfo, hord, hl, -⟩
    · exact ⟨s, subUZeroAtts_mem_att hs0, rJ, hfo, hord, hl.le⟩
    · exact ⟨s, subUPosAtts_mem_att hsP, rJ, hfo, hord, by omega⟩
  have hs_subA := subUAtts_mem_subA hsA
  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
  have hntar : s ∉ J.armTargets := fun htar ↦ by
    obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp hok.1
    exact main_not_otherRed_step J ((isMainArmLabel_def J _).mpr
      ⟨s, htar, (branchRoot_armTarget J htar).symm⟩) (hall s (Or.inr hsA) ▸ hv₀)
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
    subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord hntar
  obtain ⟨h₀J, w, -, hwp, hwfo, hwlen, hword⟩ := subUChild_glue_zero_return J hrestA rJ hrJ_fo
    hrJ_ord h₀ rA (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
  have hzero : IsZeroReturn J (indepRootOrient J) (w.append h₀J.toWalk) :=
    (isZeroReturn_def J (indepRootOrient J) _).mpr ⟨hwp, hwfo, e₀, y₀, h₀J, w, rfl, hy₀, hword⟩
  have hpr_len := congrArg Graph.Walk.length hpr
  exact ⟨w.append h₀J.toWalk, hzero, s, hsA, by omega⟩

/-- Selected return walk from `u` in an `isOtherRedComp` Case 3 component `U`. -/
noncomputable def subUOtherRedReturn (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R g : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) :
    J.graph.Walk u J.root := by
  classical
  let JC := subUChild J hconn htwo hU false
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
  let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
  exact if hok : isOtherRedComp J U ∧ CandValid JC (rootedOrient false JC) (R - 1) 0 u qU then
    (subUOtherRedReturn_exists J hconn htwo hU R huU qU hok).choose
  else fallbackOut J hu

lemma subUOtherRedReturn_eq_choose (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (R g : ℕ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U))
    {huJC : u ∈ (subUChild J hconn htwo hU false).ordVerts}
    (hok : let JC := subUChild J hconn htwo hU false
      let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
      isOtherRedComp J U ∧ CandValid JC (rootedOrient false JC) (R - 1) 0 u qU) :
    let JC := subUChild J hconn htwo hU false
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    subUOtherRedReturn J hconn htwo hU R g hu huU =
      (subUOtherRedReturn_exists J hconn htwo hU R huU qU hok).choose := by
  classical unfold subUOtherRedReturn; dsimp only; exact dite_eq_left hok

private noncomputable def indepSelectedInputStep (R g : ℕ) (J : ArmedRootedGraph α β)
    (rec : ∀ J' : ArmedRootedGraph α β,
      InvImage (Prod.Lex (· < ·) (· < ·)) (rootedMeasure (α := α) (β := β)) J' J →
      ∀ {u : α ⊕ ℕ}, u ∈ J'.ordVerts → J'.graph.Walk J'.root u)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : J.graph.Walk J.root u := by
  classical
  exact if hlt : J.graph.ecc J.root < R then
    ltEccInput J hu
  else if hne : (rootNeighbors J).Nonempty then
    if hconn : (J.graph.deleteVerts {J.root}).Connected then
      if huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v then
        let v := huniq.choose; let hv := huniq.choose_spec.1; let hu_u := huniq.choose_spec.2
        if huv : u = v then
          let hl := case2_exists_two_root_links J hv hu_u
          hl.choose_spec.choose_spec.choose.toWalk.copy rfl huv.symm
        else
          let hl := case2_exists_two_root_links J hv hu_u
          let h₁ := hl.choose_spec.choose_spec.choose
          let JC := case2Child J hconn hv hu_u
          let pC := indepChildMinInput JC (R - 1) g (J.graph.dist J.root u - 1)
            (case2Child_ord_mem_step J hconn hv hu_u hu huv)
          h₁.toWalk.append ((pC.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).copy
            (case2Child_root ..) rfl)
      else
        if huA : u ∈ V(subA J) then
          (subAFixedInput J huA).mapLe (subA_le J)
        else
          have htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂ :=
            (unique_or_two_rootNeighbors J hne).resolve_left huniq
          have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
            simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
          let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
          if hb : isBlueComp J Comp.1 then
            subUBlueInput J hconn htwo Comp.2 R g hu
              (Graph.mem_vertexSet_connectedComponentOf_self huD)
          else
            subUNonBlueInput J hconn htwo Comp.2 R hu
              (Graph.mem_vertexSet_connectedComponentOf_self huD)
    else
      have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
      let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      have huC : u ∈ (case1Child J Comp.2).ordVerts :=
        (case1Child_ordVerts J Comp.2) ▸ ⟨hu, Graph.mem_vertexSet_connectedComponentOf_self huD⟩
      ((rec (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2) huC).mapLe
        (case1Child_le J Comp.2)).copy (case1Child_root J Comp.2) rfl
  else fallbackIn J hu

private noncomputable def indepSelectedReturnStep (R g : ℕ) (J : ArmedRootedGraph α β)
    (rec : ∀ J' : ArmedRootedGraph α β,
      InvImage (Prod.Lex (· < ·) (· < ·)) (rootedMeasure (α := α) (β := β)) J' J →
      ∀ {u : α ⊕ ℕ}, u ∈ J'.ordVerts → J'.graph.Walk u J'.root)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : J.graph.Walk u J.root := by
  classical
  exact if hlt : J.graph.ecc J.root < R then
    ltEccReturn J hu
  else if hne : (rootNeighbors J).Nonempty then
    if hconn : (J.graph.deleteVerts {J.root}).Connected then
      if huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v then
        let v := huniq.choose; let hv := huniq.choose_spec.1; let hu_u := huniq.choose_spec.2
        if huv : u = v then
          let hl := case2_exists_two_root_links J hv hu_u
          hl.choose_spec.choose_spec.choose_spec.choose.symm.toWalk.copy huv.symm rfl
        else
          let hl := case2_exists_two_root_links J hv hu_u
          let h₂ := hl.choose_spec.choose_spec.choose_spec.choose
          let JC := case2Child J hconn hv hu_u
          let qC := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1)
            (case2Child_ord_mem_step J hconn hv hu_u hu huv)
          ((qC.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).copy rfl
            (case2Child_root ..)).append h₂.symm.toWalk
      else
        if huA : u ∈ V(subA J) then
          (subAFixedReturn J huA).mapLe (subA_le J)
        else
          have htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂ :=
            (unique_or_two_rootNeighbors J hne).resolve_left huniq
          have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
            simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
          let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
          if hmain : ∀ x ∈ V(Comp.1) ∪ subUAtts J Comp.1, isMainArmLabel J (branchRoot J x) then
            subUMainReturn J hconn htwo Comp.2 R g hu
              (Graph.mem_vertexSet_connectedComponentOf_self huD)
          else if hb : isBlueComp J Comp.1 then
            subUBlueReturn J hconn htwo Comp.2 R hu
              (Graph.mem_vertexSet_connectedComponentOf_self huD)
          else
            subUOtherRedReturn J hconn htwo Comp.2 R g hu
              (Graph.mem_vertexSet_connectedComponentOf_self huD)
    else
      have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
      let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      have huC : u ∈ (case1Child J Comp.2).ordVerts :=
        (case1Child_ordVerts J Comp.2) ▸ ⟨hu, Graph.mem_vertexSet_connectedComponentOf_self huD⟩
      ((rec (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2) huC).mapLe
        (case1Child_le J Comp.2)).copy rfl (case1Child_root J Comp.2)
  else fallbackOut J hu

/-- Prescribed parent input walk in `indepRootOrient J` selected from minimum `𝒞` child
candidates without further parent minimization (`new.tex`, Lemma 3.7). -/
noncomputable def indepSelectedInput (J : ArmedRootedGraph α β) (R g : ℕ)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : J.graph.Walk J.root u :=
  WellFounded.fix (InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt))
    (indepSelectedInputStep (α := α) (β := β) R g) J hu

/-- Prescribed parent return walk in `indepRootOrient J` selected from minimum `𝒞` child
candidates without further parent minimization (`new.tex`, Lemma 3.7). -/
noncomputable def indepSelectedReturn (J : ArmedRootedGraph α β) (R g : ℕ)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : J.graph.Walk u J.root :=
  WellFounded.fix (InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt))
    (indepSelectedReturnStep (α := α) (β := β) R g) J hu

end SelectionDefs

section BranchLemmas
variable {α β : Type*}

private lemma indepSelectedInput_eq_step (J : ArmedRootedGraph α β) (R g : ℕ)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    indepSelectedInput J R g hu =
      indepSelectedInputStep R g J (fun J' _ {_} hu' ↦ indepSelectedInput J' R g hu') hu := by
  unfold indepSelectedInput; rw [WellFounded.fix_eq]

private lemma indepSelectedReturn_eq_step (J : ArmedRootedGraph α β) (R g : ℕ)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    indepSelectedReturn J R g hu =
      indepSelectedReturnStep R g J (fun J' _ {_} hu' ↦ indepSelectedReturn J' R g hu') hu := by
  unfold indepSelectedReturn; rw [WellFounded.fix_eq]

lemma indepSelected_lt_ecc_spec (J : ArmedRootedGraph α β) {R g : ℕ}
    (hlt : J.graph.ecc J.root < R) (hg : g ≤ 2 * R - 7)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let oJ := indepRootOrient J
    let z := J.graph.dist J.root u
    let p := indepSelectedInput J R g hu
    let q := indepSelectedReturn J R g hu
    (p.IsPath ∧ p.FollowsOrientation oJ ∧ p.length ≤ boundC R z ∧ p.length ≤ boundA R - g ∧
      p.length ≤ boundA (R - 1) ∧ (HasPosGeodesic J u → p.length ≤ boundI R z)) ∧
    (CandValid J oJ R g u q ∧ CandValid J oJ (J.graph.ecc J.root) 0 u q ∧
      q.length ≤ boundC R z ∧ q.length ≤ boundA R - g ∧ q.length ≤ boundA (R - 1) ∧
      (HasPosGeodesic J u → q.length ≤ boundI R z)) := by
  classical
  dsimp only
  have hin : indepSelectedInput J R g hu = ltEccInput J hu := by
    rw [indepSelectedInput_eq_step, indepSelectedInputStep, dite_eq_left hlt]
  have hret : indepSelectedReturn J R g hu = ltEccReturn J hu := by
    rw [indepSelectedReturn_eq_step, indepSelectedReturnStep, dite_eq_left hlt]
  rw [hin, hret]
  obtain ⟨hp_p, hp_fo, hp_C, hp_I⟩ :=
    (exists_min_pred (len := Graph.Walk.length) (ltEcc_in_nonempty J hu)).choose_spec.1
  obtain ⟨hq_c, hq_C, hq_I⟩ :=
    (exists_min_pred (len := Graph.Walk.length) (ltEcc_ret_nonempty J hu)).choose_spec.1
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
  have hz_ecc : J.graph.dist J.root u ≤ J.graph.ecc J.root :=
    J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)
  have hR1 : 1 ≤ R := hz_pos.trans (hz_ecc.trans hlt.le)
  have hR'_le : J.graph.ecc J.root ≤ R - 1 := by omega
  have hA_step := boundA_pred_add_two_mul hR1
  have hA_mono : boundA (J.graph.ecc J.root) ≤ boundA (R - 1) := boundA_mono hR'_le
  have hC_mono := boundC_mono_left (z := J.graph.dist J.root u) hlt.le
  have hI_mono := boundI_mono_left (z := J.graph.dist J.root u) hlt.le
  have hp_A' : (ltEccInput J hu).length ≤ boundA (J.graph.ecc J.root) :=
    hp_C.trans (boundC_le_boundA hz_ecc)
  have hq_A' : (ltEccReturn J hu).length ≤ boundA (J.graph.ecc J.root) :=
    hq_C.trans (boundC_le_boundA hz_ecc)
  exact ⟨⟨hp_p, hp_fo, hp_C.trans hC_mono, by omega, hp_A'.trans hA_mono,
      fun hp ↦ (hp_I hp).trans hI_mono⟩,
    ⟨candValid_of_lt_ecc hlt hg hq_c, hq_c, hq_C.trans hC_mono, by omega, hq_A'.trans hA_mono,
      fun hp ↦ (hq_I hp).trans hI_mono⟩⟩

lemma indepSelected_case1_eq (J : ArmedRootedGraph α β) {R g : ℕ}
    (hnlt : ¬ J.graph.ecc J.root < R) (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
    let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
    let huC : u ∈ (case1Child J Comp.2).ordVerts :=
      (case1Child_ordVerts J Comp.2) ▸ ⟨hu, Graph.mem_vertexSet_connectedComponentOf_self huD⟩
    indepSelectedInput J R g hu =
      ((indepSelectedInput (case1Child J Comp.2) R g huC).mapLe
        (case1Child_le J Comp.2)).copy (case1Child_root J Comp.2) rfl ∧
    indepSelectedReturn J R g hu =
      ((indepSelectedReturn (case1Child J Comp.2) R g huC).mapLe
        (case1Child_le J Comp.2)).copy rfl (case1Child_root J Comp.2) := by
  classical
  have hne : (rootNeighbors J).Nonempty := exists_rootNeighbor_ord_step hu
  constructor
  · rw [indepSelectedInput_eq_step, indepSelectedInputStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_right hdisc]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_right hdisc]

lemma indepSelected_case2_eq (J : ArmedRootedGraph α β) {R g : ℕ}
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let v := huniq.choose; let hv := huniq.choose_spec.1; let hu_u := huniq.choose_spec.2
    let hl := case2_exists_two_root_links J hv hu_u
    let h₁ := hl.choose_spec.choose_spec.choose
    let h₂ := hl.choose_spec.choose_spec.choose_spec.choose
    let JC := case2Child J hconn hv hu_u
    (∀ huv : u = v,
      indepSelectedInput J R g hu = h₁.toWalk.copy rfl huv.symm ∧
      indepSelectedReturn J R g hu = h₂.symm.toWalk.copy huv.symm rfl) ∧
    (∀ huv : u ≠ v,
      let huC := case2Child_ord_mem_step J hconn hv hu_u hu huv
      let pC := indepChildMinInput JC (R - 1) g (J.graph.dist J.root u - 1) huC
      let qC := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huC
      indepSelectedInput J R g hu =
        h₁.toWalk.append ((pC.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).copy
          (case2Child_root ..) rfl) ∧
      indepSelectedReturn J R g hu =
        ((qC.mapLe (by rw [case2Child_graph]; exact Graph.deleteVerts_le)).copy rfl
          (case2Child_root ..)).append h₂.symm.toWalk) := by
  classical
  have hne : (rootNeighbors J).Nonempty := exists_rootNeighbor_ord_step hu
  refine ⟨fun huv ↦ ⟨?_, ?_⟩, fun huv ↦ ⟨?_, ?_⟩⟩
  · rw [indepSelectedInput_eq_step, indepSelectedInputStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_left huniq]
    dsimp only; rw [dite_eq_left huv]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_left huniq]
    dsimp only; rw [dite_eq_left huv]
  · rw [indepSelectedInput_eq_step, indepSelectedInputStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_left huniq]
    dsimp only; rw [dite_eq_right huv]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_left huniq]
    dsimp only; rw [dite_eq_right huv]

lemma indepSelected_case3_subA_eq (J : ArmedRootedGraph α β) {R g : ℕ}
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (hnotu : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∈ V(subA J)) :
    indepSelectedInput J R g hu = (subAFixedInput J huA).mapLe (subA_le J) ∧
    indepSelectedReturn J R g hu = (subAFixedReturn J huA).mapLe (subA_le J) := by
  classical
  have hne : (rootNeighbors J).Nonempty := exists_rootNeighbor_ord_step hu
  constructor
  · rw [indepSelectedInput_eq_step, indepSelectedInputStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_left huA]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_left huA]

lemma indepSelected_case3_subU_eq (J : ArmedRootedGraph α β) {R g : ℕ}
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (hnotu : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∉ V(subA J)) :
    let hne := exists_rootNeighbor_ord_step hu
    let htwo := (unique_or_two_rootNeighbors J hne).resolve_left hnotu
    let huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
    let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
    let huU := Graph.mem_vertexSet_connectedComponentOf_self huD
    (isBlueComp J Comp.1 →
      indepSelectedInput J R g hu = subUBlueInput J hconn htwo Comp.2 R g hu huU) ∧
    (¬ isBlueComp J Comp.1 →
      indepSelectedInput J R g hu = subUNonBlueInput J hconn htwo Comp.2 R hu huU) ∧
    ((∀ x ∈ V(Comp.1) ∪ subUAtts J Comp.1, isMainArmLabel J (branchRoot J x)) →
      indepSelectedReturn J R g hu = subUMainReturn J hconn htwo Comp.2 R g hu huU) ∧
    ((¬ ∀ x ∈ V(Comp.1) ∪ subUAtts J Comp.1, isMainArmLabel J (branchRoot J x)) →
      (isBlueComp J Comp.1 →
        indepSelectedReturn J R g hu = subUBlueReturn J hconn htwo Comp.2 R hu huU) ∧
      (¬ isBlueComp J Comp.1 →
        indepSelectedReturn J R g hu = subUOtherRedReturn J hconn htwo Comp.2 R g hu huU)) := by
  classical
  have hne := exists_rootNeighbor_ord_step hu
  refine ⟨fun hb ↦ ?_, fun hnb ↦ ?_, fun hm ↦ ?_, fun hnm ↦ ⟨fun hb ↦ ?_, fun hnb ↦ ?_⟩⟩
  · rw [indepSelectedInput_eq_step, indepSelectedInputStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_right huA]; dsimp only; rw [dite_eq_left hb]
  · rw [indepSelectedInput_eq_step, indepSelectedInputStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_right huA]; dsimp only; rw [dite_eq_right hnb]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_right huA]; dsimp only; rw [dite_eq_left hm]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_right huA]; dsimp only; rw [dite_eq_right hnm, dite_eq_left hb]
  · rw [indepSelectedReturn_eq_step, indepSelectedReturnStep,
      dite_eq_right hnlt, dite_eq_left hne, dite_eq_left hconn, dite_eq_right hnotu,
      dite_eq_right huA]; dsimp only; rw [dite_eq_right hnm, dite_eq_right hnb]

end BranchLemmas
end Papers.arxiv_2610_09648
