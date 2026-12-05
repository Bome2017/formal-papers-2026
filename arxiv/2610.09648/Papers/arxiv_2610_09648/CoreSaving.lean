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

public import Papers.arxiv_2610_09648.CentralCore
public import Papers.arxiv_2610_09648.AmbientRestore
public import Papers.arxiv_2610_09648.IndependentStep
import Mathlib.Tactic.Zify

/-!
# Tail Estimates, Central Core States, and Saving Parameters (`arXiv:2610.09648`)

Formalizes Lemma 4.1, the bundled central-core state `CoreState`,
prescribed outer-component orientations (`coreCompOrient`), global strong orientation gluing
(`coreGlobalOrientation`), zero-return restoration helpers, odd/even saving parameters
(`coreSaving`, `coreSaving_ge_paramBeta`), and the odd-diameter Step-1 reduction
(`rootedOrient_otherRed_step_odd`)
for Sections 4–5 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on
oriented diameter"* (`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 4 (`\label{lem:tail-estimates}`, lines
  352–386) and Section 5 (odd Step-1 descent, line 449).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2

section TailEstimateLemma

/-- Lemma 4.1 (`\label{lem:tail-estimates}`, `new.tex` lines 352–366): restored path length `l`
with auxiliary length `m ≥ l + attWeight G p q s` satisfies the `X`/`Y` source and target potential
bounds, including `H`-endpoints with `l = 0` and `m = attWeight G p q s`. -/
theorem lem_tail_estimates {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {p q s : V} (hpq : G.dist p q = radNat G) {l m : ℕ} (hl : l + attWeight G p q s ≤ m) :
    (s ∈ partX G p q →
      (l : ℤ) - potential G p q s ≤
        (m : ℤ) - excessRad G.diam (radNat G) + 1 - diamParity G.diam ∧
      (l : ℤ) + potential G p q s ≤
        (m : ℤ) + excessRad G.diam (radNat G) - 1 + 2 * diamParity G.diam) ∧
    (s ∈ partY G p q →
      (l : ℤ) - potential G p q s ≤
        (m : ℤ) - G.diam - excessRad G.diam (radNat G) + 1 - 2 * diamParity G.diam ∧
      (l : ℤ) + potential G p q s ≤
        (m : ℤ) + G.diam + excessRad G.diam (radNat G) + diamParity G.diam) :=
  ⟨fun hs ↦ ⟨tail_estimate_source_partX_le hG hpq hs hl,
      tail_estimate_target_partX_le hG hpq hs hl⟩,
   fun hs ↦ ⟨tail_estimate_source_partY_le hG hpq hs hl,
      tail_estimate_target_partY_le hG hpq hs hl⟩⟩

end TailEstimateLemma

section CoreStateAndZeroRestore

variable {V : Type*} {G : SimpleGraph V}

/-- Bundled central-subgraph state around a fixed center `p : V`, storing a farthest vertex `q`,
shortest `p`–`q` walk `Q`, strongly connected crossing-complete central subgraph `(H, oH)`. -/
structure CoreState (G : SimpleGraph V) (p : V) where
  /-- Farthest vertex `q` from the center `p`. -/
  q : V
  hpq : G.dist p q = radNat G
  /-- Shortest `p`–`q` walk `Q` of length `radNat G`. -/
  Q : G.Walk p q
  hQ : Q.length = radNat G
  /-- Connected bridgeless crossing-complete central subgraph `H`. -/
  H : Graph V (Sym2 V)
  hHG : H ≤ Graph.ofSimpleGraph G
  hHconn : H.Connected
  hHbr : ∀ e, ¬ H.IsBridge e
  hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H)
  /-- Strongly connected orientation `oH` of `H`. -/
  oH : H.Orientation
  hoH : @Quiver.IsStronglyConnected V(H) ⟨oH.Hom⟩

lemma restoreZeroReturnPath [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    {p q : V} {H K : Graph V (Sym2 V)} (hpq : G.dist p q = radNat G)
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
    {x : V} (_hxK : x ∈ V(K))
    {P : (compAuxGraph hG hbridge hpq heven hcross hK).graph.Walk (Sum.inl x)
      (compAuxGraph hG hbridge hpq heven hcross hK).root}
    (hPz : IsZeroReturn (compAuxGraph hG hbridge hpq heven hcross hK) oJ P) :
    ∃ s ∈ compAttachments G H K, ∃ Q : (Graph.ofSimpleGraph G).Walk x s,
      Q.IsPath ∧ Q.FollowsOrientation oG ∧ attWeight G p q s = 0 ∧ Q.length = P.length := by
  let J := compAuxGraph hG hbridge hpq heven hcross hK
  have hA := compAuxGraph_isAmbientAux hG hbridge hpq heven hcross hK
  obtain ⟨hPp, hPfo, e₀, y₀, h₀, r, hP_eq, -, hr_ord⟩ := (isZeroReturn_def J oJ P).mp hPz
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
  obtain ⟨y, hyK, rfl, s, hsK, hadj, rfl, -⟩ := hA.root_link_attachment h₀
  have hsS : s ∈ compAttachments G H K :=
    (mem_comp_or_attachments_of_adj hK hyK hadj).resolve_left hsK
  have hw0 : attWeight G p q s = 0 := by_contra fun hw ↦ by
    have hlink := (hA.exit_complete y hyK s hadj).1
      (Or.inr (compAuxGraph_armTargets hG hbridge hpq heven hcross hK ▸
        ⟨s, mem_compPosAttachments_iff.mpr ⟨hsS, Nat.one_le_iff_ne_zero.mpr hw⟩, rfl⟩))
    have := h₀.right_unique hlink; simp [J] at this
  have hP_fo' := (Graph.Walk.followsOrientation_append r h₀.toWalk).mp (hP_eq ▸ hPfo)
  have hr_path : r.IsPath := by
    have hp := hP_eq ▸ hPp
    rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append] at hp
    exact (Graph.Walk.isPath_def _).mpr hp.1
  let Q₀ := hA.toRealWalk r hr_ord
  have hlG : (Graph.ofSimpleGraph G).IsLink s(y, s) y s := by
    simp [Graph.ofSimpleGraph_isLink, hadj]
  have hs_not : s ∉ Q₀.support := fun hm ↦ by
    have hso := hr_ord _ (hA.toRealWalk_support r hr_ord ▸ List.mem_map_of_mem hm)
    rw [hA.ordVerts_eq, compAuxGraph_armTargets] at hso
    rcases hso with ⟨_, hzK, hq⟩ | ⟨_, hz, hq⟩ <;> [cases Sum.inl.inj hq; cases Sum.inl.inj hq]
    · exact hsK hzK
    · have := (mem_compPosAttachments_iff.mp hz).2; omega
  have hQp : (Q₀.append hlG.toWalk).IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_append, Graph.IsLink.support_toWalk,
      List.tail_cons, List.nodup_append]
    exact ⟨(hA.toRealWalk_isPath r hr_ord hr_path).support_nodup, List.nodup_singleton s,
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
    ⟨hA.toRealWalk_followsOrientation_of_agree hagree_inl r hr_ord hP_fo'.1, hfo_last⟩, hw0, ?_⟩
  rw [hP_eq, Graph.Walk.length_append, Graph.Walk.length_append, Graph.IsLink.length_toWalk,
    Graph.IsLink.length_toWalk, hA.toRealWalk_length]

lemma restoreZeroInputPath [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    {p q : V} {H K : Graph V (Sym2 V)} (hpq : G.dist p q = radNat G)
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
    (hPz : IsZeroReturn (compAuxGraph hG hbridge hpq heven hcross hK) oJ P) :
    ∃ s ∈ compAttachments G H K, ∃ Q : (Graph.ofSimpleGraph G).Walk s x,
      Q.IsPath ∧ Q.FollowsOrientation oG.reverse ∧ attWeight G p q s = 0 ∧ Q.length = P.length := by
  have hagree_rev : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈
      E((compAuxGraph hG hbridge hpq heven hcross hK).graph))
      (heG : e ∈ E(Graph.ofSimpleGraph G)) (a b : V),
      (oJ.tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H a →
      (oJ.head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p q H b →
      e = s(a, b) → (oG.reverse.reverse.tail ⟨e, heG⟩ : V) = a ∧
        (oG.reverse.reverse.head ⟨e, heG⟩ : V) = b := by
    simpa [Graph.Orientation.reverse_reverse] using hagree
  obtain ⟨s, hsS, Q, hQp, hQfo, hw0, hQlen⟩ :=
    restoreZeroReturnPath hG hbridge hpq heven hcross hK hagree_rev hxK hPz
  refine ⟨s, hsS, Q.reverse, (Graph.Walk.isPath_reverse Q).mpr hQp,
    (Graph.Walk.followsOrientation_reverse Q).mpr ?_, hw0, by simpa using hQlen⟩
  simpa [Graph.Orientation.reverse_reverse] using hQfo

end CoreStateAndZeroRestore

section CoreOrientAndSaving

variable {V : Type*} {G : SimpleGraph V}

lemma dist_le_diam_all [Finite V] (hG : G.Connected) :
    ∀ a b : V, G.dist a b ≤ G.diam := fun a b ↦ dist_le_diam_of_connected hG a b

lemma exists_radNat_far_all [Finite V] (hG : G.Connected) :
    ∀ a : V, ∃ Z : V, radNat G ≤ G.dist a Z := fun a ↦ by
  have : Nonempty V := hG.nonempty
  have hrad := natCast_radNat_eq_radius hG
  have hre := SimpleGraph.radius_le_eccent (G := G) (u := a)
  obtain ⟨Z, hZ⟩ := G.exists_edist_eq_eccent_of_finite a
  rw [← (hG a Z).coe_dist_eq_edist] at hZ
  rw [← hrad, ← hZ] at hre
  exact ⟨Z, Nat.cast_le.mp hre⟩

/-- Prescribed auxiliary-component orientation for a `CoreState`. -/
noncomputable def coreCompOrient [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) (K : Graph V (Sym2 V))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H))) :
    (compAuxGraph hG hbridge S.hpq heven S.hcross hK).graph.Orientation := by
  classical
  let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
  exact if diamParity G.diam = 1 then
    if V(K) ∪ compAttachments G S.H K ⊆ partX G p S.q then
      rootedOrient true J
    else
      (rootedOrient false J).reverse
  else
    if V(K) ∪ compAttachments G S.H K ⊆ partX G p S.q then
      indepRootOrient J
    else
      (indepRootOrient J).reverse

lemma coreCompOrient_isStronglyConnected [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) (K : Graph V (Sym2 V))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H))) :
    @Quiver.IsStronglyConnected
      V((compAuxGraph hG hbridge S.hpq heven S.hcross hK).graph)
      ⟨(coreCompOrient hG hbridge heven S K hK).Hom⟩ := by
  classical
  suffices h : ∃ o : (compAuxGraph hG hbridge S.hpq heven S.hcross hK).graph.Orientation,
      coreCompOrient hG hbridge heven S K hK = o ∧
      @Quiver.IsStronglyConnected V((compAuxGraph hG hbridge S.hpq heven S.hcross hK).graph)
        ⟨o.Hom⟩ by
    obtain ⟨o, ho, hsc⟩ := h
    rwa [ho]
  unfold coreCompOrient; dsimp only
  split_ifs
  · exact ⟨_, rfl, rootedOrient_isStronglyConnected true _⟩
  · exact ⟨_, rfl, isStronglyConnected_reverse (rootedOrient_isStronglyConnected false _)⟩
  · exact ⟨_, rfl, indepRootOrient_isStronglyConnected _⟩
  · exact ⟨_, rfl, isStronglyConnected_reverse (indepRootOrient_isStronglyConnected _)⟩

/-- Global strong orientation of `Graph.ofSimpleGraph G` obtained by gluing `S.oH` with the
prescribed outside orientations `coreCompOrient`. -/
noncomputable def coreGlobalOrientation [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) : (Graph.ofSimpleGraph G).Orientation :=
  restoreGlobalOrientation hG hbridge S.hpq heven S.hcross S.hHG S.oH
    (coreCompOrient hG hbridge heven S)

theorem coreGlobalOrientation_isStronglyConnected [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) :
    @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph G)
      ⟨(coreGlobalOrientation hG hbridge heven S).Hom⟩ :=
  restoreGlobalOrientation_isStronglyConnected hG hbridge S.hpq heven S.hcross S.hHG S.oH S.hoH
    (coreCompOrient hG hbridge heven S) (coreCompOrient_isStronglyConnected hG hbridge heven S)

lemma coreGlobalOrientation_def [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) :
    coreGlobalOrientation hG hbridge heven S =
      restoreGlobalOrientation hG hbridge S.hpq heven S.hcross S.hHG S.oH
        (coreCompOrient hG hbridge heven S) := by
  unfold coreGlobalOrientation; rfl

lemma coreGlobalOrientation_restrict [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) :
    (coreGlobalOrientation hG hbridge heven S).restrict S.hHG = S.oH := by
  rw [coreGlobalOrientation_def]
  exact restoreGlobalOrientation_restrict hG hbridge S.hpq heven S.hcross S.hHG S.oH
    (coreCompOrient hG hbridge heven S)

lemma coreGlobalOrientation_agrees_comp [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (S : CoreState G p) (K : Graph V (Sym2 V))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (e : Sym2 V) (heK : e ∈ compRealEdges G K)
    (heJ : Sum.inl e ∈ E((compAuxGraph hG hbridge S.hpq heven S.hcross hK).graph))
    (heG : e ∈ E(Graph.ofSimpleGraph G)) (x y : V)
    (ht : ((coreCompOrient hG hbridge heven S K hK).tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) =
      mapRealVert G p S.q S.H x)
    (hh : ((coreCompOrient hG hbridge heven S K hK).head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) =
      mapRealVert G p S.q S.H y)
    (heq : e = s(x, y)) :
    ((coreGlobalOrientation hG hbridge heven S).tail ⟨e, heG⟩ : V) = x ∧
    ((coreGlobalOrientation hG hbridge heven S).head ⟨e, heG⟩ : V) = y := by
  rw [coreGlobalOrientation_def]
  exact restoreGlobalOrientation_agrees_comp hG hbridge S.hpq heven S.hcross S.hHG S.oH
    (coreCompOrient hG hbridge heven S) K hK e heK heJ heG x y ht hh heq

lemma coreCompOrient_odd_partX [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (S : CoreState G p) {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hX : V(K) ∪ compAttachments G S.H K ⊆ partX G p S.q) :
    coreCompOrient hG hbridge heven S K hK =
      rootedOrient true (compAuxGraph hG hbridge S.hpq heven S.hcross hK) := by
  classical unfold coreCompOrient; dsimp only; split_ifs; rfl

lemma coreCompOrient_odd_partY [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (S : CoreState G p) {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) :
    coreCompOrient hG hbridge heven S K hK =
      (rootedOrient false (compAuxGraph hG hbridge S.hpq heven S.hcross hK)).reverse := by
  classical
  have hnX : ¬ (V(K) ∪ compAttachments G S.H K ⊆ partX G p S.q) := fun hX ↦ by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    exact (notMem_partX_iff.mpr (hY (Or.inl hx₀))) (hX (Or.inl hx₀))
  unfold coreCompOrient; dsimp only; split_ifs; rfl

lemma coreCompOrient_even_partX [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (heven0 : diamParity G.diam = 0) {p : V} (S : CoreState G p) {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hX : V(K) ∪ compAttachments G S.H K ⊆ partX G p S.q) :
    coreCompOrient hG hbridge heven S K hK =
      indepRootOrient (compAuxGraph hG hbridge S.hpq heven S.hcross hK) := by
  classical
  have hn1 : diamParity G.diam ≠ 1 := by rw [heven0]; decide
  unfold coreCompOrient; dsimp only; split_ifs <;> first | rfl | contradiction

lemma coreCompOrient_even_partY [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (heven0 : diamParity G.diam = 0) {p : V} (S : CoreState G p) {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) :
    coreCompOrient hG hbridge heven S K hK =
      (indepRootOrient (compAuxGraph hG hbridge S.hpq heven S.hcross hK)).reverse := by
  classical
  have hn1 : diamParity G.diam ≠ 1 := by rw [heven0]; decide
  have hnX : ¬ (V(K) ∪ compAttachments G S.H K ⊆ partX G p S.q) := fun hX ↦ by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    exact (notMem_partX_iff.mpr (hY (Or.inl hx₀))) (hX (Or.inl hx₀))
  unfold coreCompOrient; dsimp only; split_ifs <;> first | rfl | contradiction

private lemma oddY_cand_exists [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (_hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) {y : V} (hy : y ∈ V(K)) :
    let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    ∃ q : J.graph.Walk (Sum.inl y) J.root,
      CandValid J (rootedOrient false J) r (2 * t - 7) (Sum.inl y) q ∧
      q.length ≤ boundA r - (2 * t - 7) := by
  let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
  have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
  have hy_ord : Sum.inl y ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨y, hy, rfl⟩
  have hrad := radNat_eq hG
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam
  have hR_lt : r < radNat G := by omega
  have hlam : G.diam ≤ radNat G + r := by omega
  obtain ⟨-, q, hqc, -, hqA, -⟩ := lem_ambient_savings false hA hG
    (dist_le_diam_all hG) (exists_radNat_far_all hG) hecc hR_lt hlam hy_ord
  have hge_eq : 2 * (radNat G + r - G.diam) - 7 = 2 * t - 7 := by omega
  rw [hge_eq] at hqc hqA
  exact ⟨q, hqc, hqA⟩

/-- Selected minimum-length `𝒞` return on `Y` for odd diameter (`CandValid` with `g = 2t - 7`). -/
noncomputable def oddSelectedYReturn [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) {y : V} (hy : y ∈ V(K)) :
    (compAuxGraph hG hbridge S.hpq heven S.hcross hK).graph.Walk (Sum.inl y)
      (compAuxGraph hG hbridge S.hpq heven S.hcross hK).root :=
  (exists_candValid_length_eq_candMinLen
    (let ⟨q, hq, _⟩ := oddY_cand_exists hG hbridge heven hodd hp S hK hY hy
     ⟨q, hq⟩)).choose

lemma oddSelectedYReturn_spec [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) {y : V} (hy : y ∈ V(K)) :
    let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
    let q := oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy
    CandValid J (rootedOrient false J) (halfDiam G.diam)
      (2 * excessRad G.diam (radNat G) - 7) (Sum.inl y) q ∧
    q.length = candMinLen J (rootedOrient false J) (halfDiam G.diam)
      (2 * excessRad G.diam (radNat G) - 7) (Sum.inl y) ∧
    q.length ≤ boundA (halfDiam G.diam) - (2 * excessRad G.diam (radNat G) - 7) := by
  have hspec := (exists_candValid_length_eq_candMinLen
    (let ⟨q, hq, _⟩ := oddY_cand_exists hG hbridge heven hodd hp S hK hY hy
     ⟨q, hq⟩)).choose_spec
  obtain ⟨q₀, hq₀, hq₀_len⟩ := oddY_cand_exists hG hbridge heven hodd hp S hK hY hy
  have hle : (oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy).length ≤ q₀.length := by
    rw [oddSelectedYReturn, hspec.2]; exact candMinLen_le hq₀
  exact ⟨hspec.1, hspec.2, hle.trans hq₀_len⟩

private lemma oddSelectedY_restored_exists [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) {y : V} (hy : y ∈ V(K)) :
    ∃ s ∈ compAttachments G S.H K, ∃ Q : (Graph.ofSimpleGraph G).Walk s y,
      Q.IsPath ∧ Q.FollowsOrientation (coreGlobalOrientation hG hbridge heven S) ∧
      Q.length + attWeight G p S.q s =
        (oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy).length ∧
      ((attWeight G p S.q s = 0 ∧
          Q.length = (oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy).length) ∨
        ((oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy).length : ℤ) ≤
          (boundF (halfDiam G.diam) : ℤ) - ((2 * excessRad G.diam (radNat G) - 7 : ℕ) : ℤ)) := by
  let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
  let oG := coreGlobalOrientation hG hbridge heven S
  let q := oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy
  have hspec := (oddSelectedYReturn_spec hG hbridge heven hodd hp S hK hY hy).1
  have hqd := (candValid_def ..).mp hspec
  have hagree : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈ E(J.graph))
      (heG : e ∈ E(Graph.ofSimpleGraph G)) (a b : V),
      ((coreCompOrient hG hbridge heven S K hK).tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) =
        mapRealVert G p S.q S.H a →
      ((coreCompOrient hG hbridge heven S K hK).head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) =
        mapRealVert G p S.q S.H b →
      e = s(a, b) → (oG.tail ⟨e, heG⟩ : V) = a ∧ (oG.head ⟨e, heG⟩ : V) = b :=
    restoreGlobalOrientation_agrees_comp hG hbridge S.hpq heven S.hcross S.hHG S.oH
      (coreCompOrient hG hbridge heven S) K hK
  rcases hqd.2.2 with hqz | ⟨s', _, _, _, hqF⟩
  · have hagree_rev : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈ E(J.graph))
        (heG : e ∈ E(Graph.ofSimpleGraph G)) (a b : V),
        ((rootedOrient false J).tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p S.q S.H a →
        ((rootedOrient false J).head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p S.q S.H b →
        e = s(a, b) →
        (oG.reverse.tail ⟨e, heG⟩ : V) = a ∧ (oG.reverse.head ⟨e, heG⟩ : V) = b := by
      intro e heK heJ heG a b ht hh hab
      have hc := coreCompOrient_odd_partY hG hbridge heven hodd S hK hY
      rw [Graph.Orientation.reverse_tail, Graph.Orientation.reverse_head]
      refine (hagree e heK heJ heG b a ?_ ?_ (hab.trans Sym2.eq_swap)).symm
      · rw [hc, Graph.Orientation.reverse_tail]; exact hh
      · rw [hc, Graph.Orientation.reverse_head]; exact ht
    obtain ⟨s, hs, Q, hQp, hQfo, hw0, hQlen⟩ :=
      restoreZeroInputPath hG hbridge S.hpq heven S.hcross hK hagree_rev hy hqz
    have hQfo' : Q.FollowsOrientation oG := by
      simpa [Graph.Orientation.reverse_reverse] using hQfo
    exact ⟨s, hs, Q, hQp, hQfo', by omega, Or.inl ⟨hw0, hQlen⟩⟩
  · have hfo' : q.reverse.FollowsOrientation (coreCompOrient hG hbridge heven S K hK) := by
      rw [coreCompOrient_odd_partY hG hbridge heven hodd S hK hY]
      exact (Graph.Walk.followsOrientation_reverse q).mpr hqd.2.1
    obtain ⟨s, hs, Q, hQp, hQfo, hQlen, -⟩ :=
      restoreInputPath hG hbridge S.hpq heven S.hcross hK hagree hy
        ((Graph.Walk.isPath_reverse q).mpr hqd.1) hfo'
    exact ⟨s, hs, Q, hQp, hQfo, by simpa using hQlen, Or.inr hqF⟩

/-- Selected actual attachment `s ∈ compAttachments G S.H K` of `oddSelectedYReturn`. -/
noncomputable def oddSelectedYAtt [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) {y : V} (hy : y ∈ V(K)) : V :=
  (oddSelectedY_restored_exists hG hbridge heven hodd hp S hK hY hy).choose

lemma oddSelectedYAtt_spec [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    {K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
    (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) {y : V} (hy : y ∈ V(K)) :
    let s := oddSelectedYAtt hG hbridge heven hodd hp S hK hY hy
    let q := oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy
    s ∈ compAttachments G S.H K ∧ ∃ Q : (Graph.ofSimpleGraph G).Walk s y,
      Q.IsPath ∧ Q.FollowsOrientation (coreGlobalOrientation hG hbridge heven S) ∧
      Q.length + attWeight G p S.q s = q.length ∧
      ((attWeight G p S.q s = 0 ∧ Q.length = q.length) ∨
        (q.length : ℤ) ≤ (boundF (halfDiam G.diam) : ℤ) -
          ((2 * excessRad G.diam (radNat G) - 7 : ℕ) : ℤ)) :=
  (oddSelectedY_restored_exists hG hbridge heven hodd hp S hK hY hy).choose_spec

/-- Set of candidate savings defining `δ` for a `CoreState`. -/
noncomputable def coreSavingSet [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) : Set ℕ :=
  let r := halfDiam G.diam
  let t := excessRad G.diam (radNat G)
  if hodd : diamParity G.diam = 1 then
    {boundA r} ∪
      {d : ℕ | ∃ (K : Graph V (Sym2 V))
        (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
        (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) (y : V) (hy : y ∈ V(K)),
        oddSelectedYAtt hG hbridge heven hodd hp S hK hY hy =
          S.Q.getVert (excessRad G.diam (radNat G) + 1) ∧
        d = boundA r - (oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy).length}
  else
    {boundA r} ∪
      {d : ℕ | ∃ s ∈ V(S.H), s ∈ partY G p S.q ∧
        ((d = boundA r - attWeight G p S.q s) ∨
         (1 ≤ attWeight G p S.q s ∧ d = boundF r - attWeight G p S.q s))} ∪
      {d : ℕ | ∃ (K : Graph V (Sym2 V))
        (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
        (_hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) (y : V) (hy : y ∈ V(K)),
        let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
        have hy_ord : Sum.inl y ∈ J.ordVerts :=
          (compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK).ordVerts_eq ▸
            Or.inl ⟨y, hy, rfl⟩
        let p_in := indepSelectedInput J r (paramBeta t) hy_ord
        let q_ret := indepSelectedReturn J r (paramBeta t) hy_ord
        d = boundA r - p_in.length ∨
        (IsZeroReturn J (indepRootOrient J) q_ret ∧ d = boundA r - q_ret.length) ∨
        ((∃ s, IsPosReturn J (indepRootOrient J) q_ret s) ∧ d = boundF r - q_ret.length)}

/-- Saving parameter `δ = inf (coreSavingSet ...)` for a `CoreState`. -/
noncomputable def coreSaving [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) : ℕ :=
  sInf (coreSavingSet hG hbridge heven hp S)

private lemma coreSavingSet_nonempty [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) :
    (coreSavingSet hG hbridge heven hp S).Nonempty := by
  refine ⟨boundA (halfDiam G.diam), ?_⟩
  unfold coreSavingSet; split_ifs <;> simp

lemma coreSaving_le_boundA [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) :
    coreSaving hG hbridge heven hp S ≤ boundA (halfDiam G.diam) := by
  refine Nat.sInf_le ?_
  unfold coreSavingSet; split_ifs <;> simp

lemma coreSaving_mem_coreSavingSet [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) :
    coreSaving hG hbridge heven hp S ∈ coreSavingSet hG hbridge heven hp S :=
  Nat.sInf_mem (coreSavingSet_nonempty hG hbridge heven hp S)

lemma coreSaving_def [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) :
    coreSaving hG hbridge heven hp S = sInf (coreSavingSet hG hbridge heven hp S) := by
  unfold coreSaving; rfl

lemma coreSaving_le_of_mem [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) {d : ℕ}
    (hd : d ∈ coreSavingSet hG hbridge heven hp S) :
    coreSaving hG hbridge heven hp S ≤ d := by
  rw [coreSaving_def]; exact Nat.sInf_le hd

lemma coreSavingSet_odd_eq [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p) :
    coreSavingSet hG hbridge heven hp S =
      {boundA (halfDiam G.diam)} ∪
        {d : ℕ | ∃ (K : Graph V (Sym2 V))
          (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
          (hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) (y : V) (hy : y ∈ V(K)),
          oddSelectedYAtt hG hbridge heven hodd hp S hK hY hy =
            S.Q.getVert (excessRad G.diam (radNat G) + 1) ∧
          d = boundA (halfDiam G.diam) -
            (oddSelectedYReturn hG hbridge heven hodd hp S hK hY hy).length} := by
  unfold coreSavingSet; rw [dite_eq_left_of_eq_true (eq_true hodd)]

lemma coreSavingSet_even_eq [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (heven0 : diamParity G.diam = 0) {p : V} (hp : p ∈ G.center) (S : CoreState G p) :
    coreSavingSet hG hbridge heven hp S =
      {boundA (halfDiam G.diam)} ∪
        {d : ℕ | ∃ s ∈ V(S.H), s ∈ partY G p S.q ∧
          ((d = boundA (halfDiam G.diam) - attWeight G p S.q s) ∨
           (1 ≤ attWeight G p S.q s ∧ d = boundF (halfDiam G.diam) - attWeight G p S.q s))} ∪
        {d : ℕ | ∃ (K : Graph V (Sym2 V))
          (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(S.H)))
          (_hY : V(K) ∪ compAttachments G S.H K ⊆ partY G p S.q) (y : V) (hy : y ∈ V(K)),
          let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
          have hy_ord : Sum.inl y ∈ J.ordVerts :=
            (compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK).ordVerts_eq ▸
              Or.inl ⟨y, hy, rfl⟩
          let p_in := indepSelectedInput J (halfDiam G.diam)
            (paramBeta (excessRad G.diam (radNat G))) hy_ord
          let q_ret := indepSelectedReturn J (halfDiam G.diam)
            (paramBeta (excessRad G.diam (radNat G))) hy_ord
          d = boundA (halfDiam G.diam) - p_in.length ∨
          (IsZeroReturn J (indepRootOrient J) q_ret ∧ d = boundA (halfDiam G.diam) - q_ret.length) ∨
          ((∃ s, IsPosReturn J (indepRootOrient J) q_ret s) ∧
            d = boundF (halfDiam G.diam) - q_ret.length)} := by
  unfold coreSavingSet
  rw [dite_eq_right_of_eq_false (eq_false (by omega : diamParity G.diam ≠ 1))]

lemma coreSaving_ge_paramBeta [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V}
    (hp : p ∈ G.center) (S : CoreState G p) :
    paramBeta (excessRad G.diam (radNat G)) ≤ coreSaving hG hbridge heven hp S := by
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  have hrad := radNat_eq hG
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam
  have hpar := diamParity_eq_zero_or_one G.diam
  have htr : t ≤ r := by rcases hpar with h0 | h1 <;> have := radNat_le_diam hG <;> omega
  have hba := paramBeta_le_boundA htr
  have hbf := paramBeta_le_boundF htr
  refine le_csInf (coreSavingSet_nonempty hG hbridge heven hp S) fun d hd ↦ ?_
  unfold coreSavingSet at hd
  split_ifs at hd with hodd
  · rcases hd with rfl | ⟨K, hK, hY, y, hy, _, rfl⟩
    · exact hba
    · have hspec := (oddSelectedYReturn_spec hG hbridge heven hodd hp S hK hY hy).2.2
      have hbt : paramBeta t ≤ 2 * t - 7 := paramBeta_le_two_sub_seven t
      dsimp only [r, t] at *
      omega
  · have hε0 : diamParity G.diam = 0 := hpar.resolve_right hodd
    have ht1 : 1 ≤ t := heven hε0
    rcases hd with (rfl | ⟨s, _, hsY, hd_eq' | ⟨_, hd_eq'⟩⟩) | ⟨K, hK, hY, y, hy, hd_cases⟩
    · exact hba
    · rw [hd_eq']
      have hw := attWeight_le_on_partY hG hp hsY
      have hcb := (core_vertex_tail_bounds_of_le hw (paramBeta_le_two_mul_sub_seven htr)).1
      dsimp only [r, t] at *
      omega
    · rw [hd_eq']
      have hw := attWeight_le_on_partY hG hp hsY
      have hcb := (core_vertex_tail_bounds_of_le hw (paramBeta_le_two_mul_sub_seven htr)).2.1
      dsimp only [r, t] at *
      omega
    · dsimp only at hd_cases
      let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
      have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
      have hy_ord : Sum.inl y ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨y, hy, rfl⟩
      have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
      have hR_lt : r < radNat G := by omega
      have hlam : G.diam ≤ radNat G + r := by omega
      have hstep := lem_independent_root_step hA hG (dist_le_diam_all hG)
        (exists_radNat_far_all hG) hecc hR_lt hlam hy_ord
      have hge_eq : 2 * (radNat G + r - G.diam) - 9 = paramBeta t := by
        rw [paramBeta_def]; omega
      dsimp only [r, t] at hba hbf hge_eq hstep hd_cases
      rw [hge_eq] at hstep
      rcases hd_cases with rfl | ⟨_, rfl⟩ | ⟨⟨s, hs⟩, rfl⟩
      · have hpA := hstep.1.2.2.2.1; omega
      · have hqA := hstep.2.2.2.1; omega
      · have hqd := ((candValid_def ..).mp hstep.2.1).2.2
        rcases hqd with hz | ⟨s', _, _, _, hF⟩
        · exact (isZeroReturn_not_isPosReturn J hz hs).elim
        · omega

private lemma hasPosGeodesic_of_unique_rootNeighbor_armTarget {α β : Type*}
    (J : ArmedRootedGraph α β) {v : α ⊕ ℕ} (hv : v ∈ rootNeighbors J)
    (huniq : ∀ w ∈ rootNeighbors J, w = v) (hv_tar : v ∈ J.armTargets)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) : HasPosGeodesic J u := by
  have hu_nr : u ≠ J.root := ((mem_ordVerts_iff J).mp hu).2.1
  have hbr : branchRoot J u = v :=
    huniq _ (branchRoot_mem_rootNeighbors J (J.ordVerts_subset hu) hu_nr)
  have harm : walkGetVert (J.mainArm v hv_tar) 1 = branchRoot J u :=
    ((branchRoot_armTarget J hv_tar).symm.trans (branchRoot_of_rootNeighbors J hv)).trans hbr.symm
  exact (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mp
    ((isMainArmLabel_def J _).mpr ⟨v, hv_tar, harm⟩)

private lemma case1Child_chain_aux {α β : Type*} (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    Case1Chain J (case1Child J hK) where
  le := case1Child_le J hK
  root_eq := case1Child_root J hK
  ordVerts_sub := (case1Child_ordVerts J hK) ▸ inter_subset_left
  armTargets_sub := (case1Child_armTargets J hK) ▸ inter_subset_left
  mem_armTargets_of_mem s hs hsV := by
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at hsV
    rw [case1Child_armTargets]
    exact ⟨hs, hsV.resolve_left (J.armTargets_subset hs).2⟩
  dist_eq v hv := by rw [case1Child_root]; exact case1Child_dist J hK hv
  lift_avoiding_root {a b} w ha hanr hroot := by
    classical
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at ha
    have haK : a ∈ V(K) := ha.resolve_left hanr
    have hwK : ∀ z ∈ w.support, z ∈ V(K) := fun z hz ↦ by
      have hwD : ∀ u ∈ w.support, u ∉ ({J.root} : Set (α ⊕ ℕ)) :=
        fun u hu h0 ↦ hroot u hu (mem_singleton_iff.mp h0)
      have haD : a ∈ V(J.graph.deleteVerts {J.root}) := by
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
        exact ⟨w.support_subset_vertexSet ((case1Child_le J hK).vertexSet_mono
          (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ haK))
          a w.start_mem_support, hanr⟩
      have htake : (J.graph.deleteVerts {J.root}).Walk a z :=
        (w.takeUntil z hz).transfer Graph.deleteVerts_le fun f hf ↦ by
          obtain ⟨x, y, hxy, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
          have hx : x ∈ w.support := w.support_takeUntil_subset_support hz
            (hdp ▸ by simp [Graph.Walk.support_append])
          have hy : y ∈ w.support := w.support_takeUntil_subset_support hz
            (hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons])
          exact ((J.graph.deleteVerts_isLink {J.root}).mpr
            ⟨hxy, hwD x hx, hwD y hy⟩).edge_mem
      exact hK.isClosedSubgraph.mem_vertexSet_of_reachable haK (htake.reachable haD)
    refine ⟨fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ (hwK z hz)
    · obtain ⟨x, y, hxy, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      have hx : x ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append]
      have hy : y ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]
      rw [case1Child_graph]
      exact ((case1Graph_isLink J K).mpr
        ⟨hxy, mem_insert_of_mem _ (hwK x hx), mem_insert_of_mem _ (hwK y hy)⟩).edge_mem

/-- Odd-diameter Step-1 descent (`new.tex` line 449): reduces `boundA r - δ ≤ candMinLen J
(rootedOrient false J) r (2 * (ρ + r - D) - 7) u` to an `isOtherRedComp` child `JC` of `r - 1`
with `boundA r - δ - 2 * r ≤ candMinLen JC (rootedOrient true JC) (r - 1) 0 u`. -/
theorem rootedOrient_otherRed_step_odd {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {r ρ D δ : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ r) (hR_lt : r < ρ) (hlam : D ≤ ρ + r)
    (hr5 : 5 ≤ r) (hhi : δ + 9 ≤ 2 * r) {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts)
    (hmin : boundA r - δ ≤ candMinLen J (rootedOrient false J) r (2 * (ρ + r - D) - 7) u) :
    ∃ (J' : ArmedRootedGraph V (Sym2 V)) (_ : Case1Chain J J')
      (hconn' : (J'.graph.deleteVerts {J'.root}).Connected)
      (htwo' : ∃ v₁ ∈ rootNeighbors J', ∃ v₂ ∈ rootNeighbors J', v₁ ≠ v₂)
      (U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J'.graph.deleteVerts V(subA J'))),
      J'.graph.ecc J'.root = r ∧ u ∈ J'.ordVerts ∧ u ∈ V(U) ∧ isOtherRedComp J' U ∧
      let JC := subUChild J' hconn' htwo' hU false
      JC.graph.ecc JC.root ≤ r - 1 ∧
      boundA r - δ - 2 * r ≤ candMinLen JC (rootedOrient true JC) (r - 1) 0 u := by
  classical
  induction J using rooted_measure_induction generalizing C u with
  | h J ih =>
    have := J.finite_verts
    obtain ⟨hb_FA, hb_ApA, hb_2rA⟩ := odd_first_descent_bounds hr5 hhi
    have _hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
    have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
    have hzR : J.graph.dist J.root u ≤ r :=
      (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR
    have hg_le7 : 2 * (ρ + r - D) - 7 ≤ 2 * r - 7 := by omega
    by_cases hlt : J.graph.ecc J.root < r
    · exfalso
      obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec false J le_rfl hu
      have hq_A := (hq_C.trans (boundC_le_boundA (J.connected.dist_le_ecc J.root_mem
        (J.ordVerts_subset hu)))).trans (boundA_mono (by omega : J.graph.ecc J.root ≤ r - 1))
      have hle := candMinLen_le (candValid_of_lt_ecc hlt hg_le7 hq)
      omega
    · have hecc_eq : J.graph.ecc J.root = r := le_antisymm hR (Nat.le_of_not_lt hlt)
      have hne := exists_rootNeighbor_ord_step hu
      by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
      · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
        · exfalso
          by_cases hv_tar : v ∈ J.armTargets
          · have hpos := hasPosGeodesic_of_unique_rootNeighbor_armTarget J hv huniq hv_tar hu
            obtain ⟨-, ⟨q, hqc, -, -, hqI, -⟩⟩ :=
              lem_ambient_savings false hA hG hD hρ hR hR_lt hlam hu
            have hIF := (hqI hpos).trans (boundI_le_boundF hz_pos hzR)
            have hle := candMinLen_le hqc
            omega
          · obtain ⟨-, ⟨q, hq, hq_I, hqz⟩⟩ := rootedOrient_case2_extra false J hconn hv huniq hR hu
            have hIF := hq_I.trans (boundI_le_boundF hz_pos hzR)
            have hzc : CandValid J (rootedOrient false J) r (2 * (ρ + r - D) - 7) u q := by
              have hzd := (isZeroReturn_def J (rootedOrient false J) q).mp (hqz hv_tar)
              exact (candValid_def ..).mpr ⟨hzd.1, hzd.2.1, Or.inl (hqz hv_tar)⟩
            have hle := candMinLen_le hzc
            omega
        · by_cases huA : u ∈ V(subA J)
          · exfalso
            obtain ⟨-, ⟨q, hq, hq_C, hq_I, hq_z⟩⟩ :=
              rootedOrient_case3_extra false J hconn htwo hR hu
            by_cases hu_tar : u ∈ J.armTargets
            · have hpos := hasPosGeodesic_of_mem_armTargets J hu_tar
              obtain ⟨-, ⟨q', hq'c, -, -, hq'I, -⟩⟩ :=
                lem_ambient_savings false hA hG hD hρ hR hR_lt hlam hu
              have hIF := (hq'I hpos).trans (boundI_le_boundF hz_pos hzR)
              have hle := candMinLen_le hq'c
              omega
            · have hrestA : (rootedOrient false J).restrict (subA_le J) = subA_orient J := by
                rw [rootedOrient_case3 false J hconn htwo]
                exact subU_glueOrientation_restrict_subA ..
              have hR_all : ∀ w ∈ V(J.graph), J.graph.dist J.root w ≤ r := fun w hw ↦
                (J.connected.dist_le_ecc J.root_mem hw).trans hR
              obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
                subAFixedReturn_ordRootEdge_ordVerts J huA hu hu_tar
              let q' := (subAFixedReturn J huA).mapLe (subA_le J)
              have hqp : q'.IsPath :=
                (Graph.Walk.isPath_mapLe ..).mpr (subAFixedReturn_isPath J huA)
              have hqfo : q'.FollowsOrientation (rootedOrient false J) :=
                followsOrientation_mapLe_of_restrict (subA_le J) hrestA
                  (subAFixedReturn_followsOrientation J huA)
              have hq_zero : IsZeroReturn J (rootedOrient false J) q' := by
                refine (isZeroReturn_def J (rootedOrient false J) q').mpr
                  ⟨hqp, hqfo, e₀, y₀, h₀.mono (subA_le J), rA.mapLe (subA_le J), ?_, hy₀,
                    fun z hz ↦ by
                      rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hrA_ord z hz⟩
                apply Graph.Walk.ext_edges
                have he := congrArg Graph.Walk.edges hpr
                simp [q', Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, he]
              have hzc : CandValid J (rootedOrient false J) r (2 * (ρ + r - D) - 7) u q' :=
                (candValid_def ..).mpr ⟨hqp, hqfo, Or.inl hq_zero⟩
              have hspec := subAFixedReturn_length_le J huA hR_all
              have hqlen : q'.length = (subAFixedReturn J huA).length := Graph.Walk.length_mapLe ..
              have hbd := hspec.2.2.1 ((mem_ordVerts_iff J).mp hu).2.1
              have hle := candMinLen_le hzc
              omega
          · have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
              simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
            obtain ⟨U, hU, huU⟩ : ∃ (U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ))
                (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))), u ∈ V(U) :=
              ⟨_, ((J.graph.deleteVerts V(subA J)).connectedComponentOf u huD).2,
                Graph.mem_vertexSet_connectedComponentOf_self huD⟩
            have ho_U : isOtherRedComp J U := by
              rcases subU_comp_color_cases J hconn htwo hU with hm | ho | hb
              · exfalso
                have hpos := (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mp (hm u (Or.inl huU))
                obtain ⟨-, ⟨q, hqc, -, -, hqI, -⟩⟩ :=
                  lem_ambient_savings false hA hG hD hρ hR hR_lt hlam hu
                have hIF := (hqI hpos).trans (boundI_le_boundF hz_pos hzR)
                have hle := candMinLen_le hqc
                omega
              · exact ho
              · exfalso
                obtain ⟨-, ⟨q, _, -, hq_I, hqz⟩⟩ :=
                  rootedOrient_case3_extra false J hconn htwo hR hu
                have hbb := ((isBlueComp_def J U).mp hb u (Or.inl huU)).1
                have hIF := (hq_I (Or.inr (Or.inl hbb))).trans (boundI_le_boundF hz_pos hzR)
                have hqd := (isZeroReturn_def ..).mp (hqz (Or.inr hbb))
                have hzc : CandValid J (rootedOrient false J) r (2 * (ρ + r - D) - 7) u q :=
                  (candValid_def ..).mpr ⟨hqd.1, hqd.2.1, Or.inl (hqz (Or.inr hbb))⟩
                have hle := candMinLen_le hzc
                omega
            let rule := subU_ruleFor false J U
            have hrule : rule = false := subU_ruleFor_false J U
            let JC := subUChild J hconn htwo hU rule
            have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl huU
            have heccC : JC.graph.ecc JC.root ≤ r - 1 := by
              have := subUChild_ecc_add_one_le J hconn htwo hU rule; dsimp only [JC]; omega
            obtain ⟨q₀, hq₀_c, _⟩ := (rootedOrient_spec true JC heccC huJC).2
            obtain ⟨qU, hqU_c, hqU_len⟩ := exists_candValid_length_eq_candMinLen ⟨q₀, hq₀_c⟩
            have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU ho_U hb
            have hagree : ∀ {e : Sym2 V ⊕ ℕ}, e ∈ subURetainedEdges J U →
                ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : V ⊕ ℕ},
                J.graph.IsLink e a b →
                (((rootedOrient true JC).tail ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U a ∧
                 ((rootedOrient true JC).head ⟨e, heC⟩ : V ⊕ ℕ) = mapSubUVert J U b) →
                (((rootedOrient false J).tail ⟨e, heJ⟩ : V ⊕ ℕ) = a ∧
                 ((rootedOrient false J).head ⟨e, heJ⟩ : V ⊕ ℕ) = b) :=
              fun {_} he heJ heC {_ _} hl h ↦ by
                rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
                rw [rootedOrient_case3 false J hconn htwo]
                exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor false J)
                  (subA_orient J) _ hU he heJ heC hl).mpr h
            have hrestA : (rootedOrient false J).restrict (subA_le J) = subA_orient J := by
              rw [rootedOrient_case3 false J hconn htwo]
              exact subU_glueOrientation_restrict_subA ..
            obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho_U
            obtain ⟨s, hsA, rJ, hrJ_fo, hrJ_ord, hrJ_le⟩ : ∃ s ∈ subUAtts J U,
                ∃ rJ : J.graph.Walk u s, rJ.FollowsOrientation (rootedOrient false J) ∧
                (∀ z ∈ rJ.support, z ∈ J.ordVerts) ∧ rJ.length ≤ qU.length := by
              rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient false J)
                  (rootedOrient true JC) hagree huU hqU_c with
                ⟨s, hs0, rJ, -, hfo, hord, hl⟩ | ⟨s, hsP, rJ, -, hfo, hord, hl, -⟩
              · exact ⟨s, subUZeroAtts_mem_att hs0, rJ, hfo, hord, hl.le⟩
              · exact ⟨s, subUPosAtts_mem_att hsP, rJ, hfo, hord, by omega⟩
            have hs_subA := subUAtts_mem_subA hsA
            have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
            have hs_ntar : s ∉ J.armTargets := fun htar ↦ main_not_otherRed_step J
              ((isMainArmLabel_def J _).mpr ⟨s, htar, (branchRoot_armTarget J htar).symm⟩)
              (hall s (Or.inr hsA) ▸ hv₀)
            obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
              subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord hs_ntar
            obtain ⟨h₀J, w, -, hwp, hwfo, hwlen, hword⟩ := subUChild_glue_zero_return J hrestA rJ
              hrJ_fo hrJ_ord h₀ rA (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
            have hzero : IsZeroReturn J (rootedOrient false J) (w.append h₀J.toWalk) :=
              (isZeroReturn_def J (rootedOrient false J) _).mpr
                ⟨hwp, hwfo, e₀, y₀, h₀J, w, rfl, hy₀, hword⟩
            have hR_all : ∀ x ∈ V(J.graph), J.graph.dist J.root x ≤ r := fun x hx ↦
              (J.connected.dist_le_ecc J.root_mem hx).trans hR
            have hs1 : 1 ≤ J.graph.dist J.root s := ord_pos_dist_step hs_ord
            have hA_len := (subAFixedReturn_length_le J hs_subA hR_all).2.2.1
              ((mem_ordVerts_iff J).mp hs_ord).2.1
            have hpr_len := congrArg Graph.Walk.length hpr
            have hzc : CandValid J (rootedOrient false J) r (2 * (ρ + r - D) - 7) u
                (w.append h₀J.toWalk) :=
              (candValid_def ..).mpr ⟨hwp, hwfo, Or.inl hzero⟩
            have hle := candMinLen_le hzc
            have hstep :
                boundA r - δ - 2 * r ≤ candMinLen JC (rootedOrient true JC) (r - 1) 0 u := by
              omega
            refine ⟨J, Case1Chain.refl J, hconn, htwo, U, hU, hecc_eq, hu, huU, ho_U,
              hrule ▸ heccC, hrule ▸ hstep⟩
      · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
          simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
        let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
        have huK := Graph.mem_vertexSet_connectedComponentOf_self huD
        have huC : u ∈ (case1Child J Comp.2).ordVerts :=
          (case1Child_ordVerts J Comp.2) ▸ ⟨hu, huK⟩
        have heccK : (case1Child J Comp.2).graph.ecc (case1Child J Comp.2).root ≤ r := by
          rw [case1Child_root]; exact (case1Child_ecc_le J Comp.2).trans hR
        have hrest : (rootedOrient false J).restrict (case1Child_le J Comp.2) =
            rootedOrient false (case1Child J Comp.2) := by
          rw [rootedOrient_case1 false J hne hconn]; exact case1_glueOrientation_restrict ..
        obtain ⟨-, ⟨q₀, hq₀_c, -, -, -, -⟩⟩ := lem_ambient_savings false
          (case1Child_isAmbientAux hA Comp.2) hG hD hρ heccK hR_lt hlam huC
        obtain ⟨qC, hqC_c, hqC_len⟩ := exists_candValid_length_eq_candMinLen ⟨q₀, hq₀_c⟩
        have hqJ := case1_candValid_mapLe J Comp.2 hrest huK hqC_c
        have hminC : candMinLen J (rootedOrient false J) r (2 * (ρ + r - D) - 7) u ≤
            candMinLen (case1Child J Comp.2) (rootedOrient false (case1Child J Comp.2)) r
              (2 * (ρ + r - D) - 7) u := by
          simpa [hqC_len] using candMinLen_le hqJ
        obtain ⟨J', hC', hconn', htwo', U, hU, hecc', hu', huU, ho, heccC, hmin'⟩ :=
          ih (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2)
            (case1Child_isAmbientAux hA Comp.2) heccK huC (hmin.trans hminC)
        exact ⟨J', (case1Child_chain_aux J Comp.2).trans hC', hconn', htwo', U, hU, hecc',
          hu', huU, ho, heccC, hmin'⟩

end CoreOrientAndSaving

end Papers.arxiv_2610_09648
