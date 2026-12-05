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

public import Papers.arxiv_2610_09648.RootedTree
import Mathlib.Data.Finset.Card

/-!
# Branch-Label Colouring and Subgraph `A` Orientation (`arXiv:2610.09648`)

This module formalizes the connected branch-label graph, greedy maximal independent set red/blue
colouring, and strongly oriented subgraph `A` (`subA`, `subA_orient`) of Lemma 3.3
(`\label{lem:rooted-orientations}`, Case 3) in Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 213–220).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section LabelGraphAndColoring
variable {α β : Type*}

/-- Adjacency in the branch-label graph: distinct root neighbours whose tree branches meet by an
edge in `J.graph - {J.root}`. -/
def labelAdj (J : ArmedRootedGraph α β) (a b : α ⊕ ℕ) : Prop :=
  a ∈ rootNeighbors J ∧ b ∈ rootNeighbors J ∧ a ≠ b ∧
    ∃ u ∈ V(J.graph) \ {J.root}, ∃ w ∈ V(J.graph) \ {J.root},
      branchRoot J u = a ∧ branchRoot J w = b ∧ J.graph.Adj u w

lemma labelAdj_def (J : ArmedRootedGraph α β) (a b : α ⊕ ℕ) :
    labelAdj J a b ↔ a ∈ rootNeighbors J ∧ b ∈ rootNeighbors J ∧ a ≠ b ∧
      ∃ u ∈ V(J.graph) \ {J.root}, ∃ w ∈ V(J.graph) \ {J.root},
        branchRoot J u = a ∧ branchRoot J w = b ∧ J.graph.Adj u w := Iff.rfl
lemma labelAdj_irrefl (J : ArmedRootedGraph α β) (a : α ⊕ ℕ) : ¬ labelAdj J a a :=
  fun h ↦ h.2.2.1 rfl
lemma labelAdj_symm (J : ArmedRootedGraph α β) {a b : α ⊕ ℕ} (h : labelAdj J a b) :
    labelAdj J b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, let ⟨u, hu, w, hw, hbu, hbw, hadj⟩ := h.2.2.2
    ⟨w, hw, u, hu, hbw, hbu, hadj.symm⟩⟩

theorem labelGraph_connected (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {a b : α ⊕ ℕ}
    (ha : a ∈ rootNeighbors J) (hb : b ∈ rootNeighbors J) :
    Relation.ReflTransGen (labelAdj J) a b := by
  have hwalk : ∀ {x y : α ⊕ ℕ}, (J.graph.deleteVerts {J.root}).Walk x y →
      x ∈ V(J.graph) \ {J.root} → y ∈ V(J.graph) \ {J.root} →
      Relation.ReflTransGen (labelAdj J) (branchRoot J x) (branchRoot J y) := by
    intro x y p hx hy; induction p with
    | nil => exact .refl
    | @cons x z y e hl q ih =>
      have hl' := (J.graph.deleteVerts_isLink {J.root}).mp hl
      have hz : z ∈ V(J.graph) \ {J.root} := ⟨hl'.1.right_mem, hl'.2.2⟩
      by_cases hbr : branchRoot J x = branchRoot J z
      · rw [hbr]; exact ih hz hy
      · exact .head ⟨branchRoot_mem_rootNeighbors J hx.1 hx.2,
          branchRoot_mem_rootNeighbors J hz.1 hz.2, hbr, x, hx, z, hz, rfl, rfl, hl'.1.adj⟩
          (ih hz hy)
  exact (hconn.reachable
    (by simpa [Graph.vertexSet_deleteVerts] using rootNeighbors_subset J ha)
    (by simpa [Graph.vertexSet_deleteVerts] using rootNeighbors_subset J hb)).elim fun p ↦ by
    simpa [branchRoot_of_rootNeighbors J ha, branchRoot_of_rootNeighbors J hb] using
      hwalk p (rootNeighbors_subset J ha) (rootNeighbors_subset J hb)

/-- Labels of branches beginning with a prescribed main arm. -/
def isMainArmLabel (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) : Prop :=
  ∃ s, ∃ hs : s ∈ J.armTargets, walkGetVert (J.mainArm s hs) 1 = v
lemma isMainArmLabel_def (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    isMainArmLabel J v ↔
      ∃ s, ∃ hs : s ∈ J.armTargets, walkGetVert (J.mainArm s hs) 1 = v := Iff.rfl

private lemma walk_firstVert_mem_rootNeighbors {J : ArmedRootedGraph α β} {y : α ⊕ ℕ}
    {p : J.graph.Walk J.root y} (hp : 0 < p.length) : walkGetVert p 1 ∈ rootNeighbors J := by
  cases p with
  | nil => simp [Graph.Walk.length_nil] at hp
  | cons e h _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using h⟩

lemma isMainArmLabel_subset (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : isMainArmLabel J v) : v ∈ rootNeighbors J := by
  obtain ⟨s, hs, rfl⟩ := hv; exact walk_firstVert_mem_rootNeighbors (J.mainArm_length_pos hs)

/-- Labels of separate branches beginning with a secondary arm (length `≥ 2`). -/
def isSecArmLabel (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) : Prop :=
  ∃ s, ∃ hs : s ∈ J.armTargets, 2 ≤ (J.secArm s hs).length ∧ walkGetVert (J.secArm s hs) 1 = v
lemma isSecArmLabel_def (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    isSecArmLabel J v ↔ ∃ s, ∃ hs : s ∈ J.armTargets,
      2 ≤ (J.secArm s hs).length ∧ walkGetVert (J.secArm s hs) 1 = v := Iff.rfl
lemma isSecArmLabel_subset (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : isSecArmLabel J v) : v ∈ rootNeighbors J := by
  obtain ⟨s, hs, h2, rfl⟩ := hv; exact walk_firstVert_mem_rootNeighbors (by omega)
lemma isSecArmLabel_not_mainArm (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : isSecArmLabel J v) : ¬ isMainArmLabel J v := by
  rintro ⟨s', hs', hm⟩; obtain ⟨s, hs, h2, rfl⟩ := hv
  obtain ⟨hmem, hnr, hns, -⟩ := arm_firstVert_mem_armInteriors J hs (Or.inr rfl) h2
  have hm_sup : walkGetVert (J.mainArm s' hs') 1 ∈ (J.mainArm s' hs').support := by
    rcases hp : J.mainArm s' hs' with _ | ⟨_, _, q⟩
    · have := J.mainArm_length_pos hs'; simp [hp, Graph.Walk.length_nil] at this
    · simp [q.start_mem_support]
  by_cases hss : s = s'
  · subst hss; rw [hm] at hm_sup
    rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs)
        _ hm_sup hmem with
      h | h <;> [exact hnr h; exact hns h]
  · exact hnr (J.arms_ne_disjoint_support s hs s' hs' hss _ (List.mem_append_right _ hmem)
      (List.mem_append_left _ (hm ▸ hm_sup)))

/-- Uncoloured neighbours of a main-arm label are coloured blue immediately. -/
def isMainArmNbrBlue (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) : Prop :=
  v ∈ rootNeighbors J ∧ ¬ isMainArmLabel J v ∧ ¬ isSecArmLabel J v ∧
    ∃ m, isMainArmLabel J m ∧ labelAdj J m v
lemma isMainArmNbrBlue_def (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    isMainArmNbrBlue J v ↔ v ∈ rootNeighbors J ∧ ¬ isMainArmLabel J v ∧
      ¬ isSecArmLabel J v ∧ ∃ m, isMainArmLabel J m ∧ labelAdj J m v := Iff.rfl

private noncomputable def greedyMISList {γ : Type*} (adj : γ → γ → Prop) : List γ → List γ
  | [] => []
  | x :: xs => by
    classical
    let rest := greedyMISList adj xs
    exact if ∀ y ∈ rest, ¬ adj x y then x :: rest else rest

private lemma greedyMISList_subset {γ : Type*} (adj : γ → γ → Prop) {L : List γ} {x : γ}
    (hx : x ∈ greedyMISList adj L) : x ∈ L := by
  induction L with
  | nil => simp [greedyMISList] at hx
  | cons a xs ih =>
    dsimp only [greedyMISList] at hx; split_ifs at hx
    · simp only [List.mem_cons] at hx; exact hx.elim (· ▸ by simp) (fun h ↦ by simp [ih h])
    · exact by simp [ih hx]

private lemma greedyMISList_indep {γ : Type*} {adj : γ → γ → Prop}
    (hirr : ∀ a, ¬ adj a a) (hsymm : ∀ a b, adj a b → adj b a) {L : List γ} {a b : γ}
    (ha : a ∈ greedyMISList adj L) (hb : b ∈ greedyMISList adj L) : ¬ adj a b := by
  induction L with
  | nil => simp [greedyMISList] at ha
  | cons x xs ih =>
    dsimp only [greedyMISList] at ha hb; split_ifs at ha hb with h
    · simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hirr _
      · exact h _ hb
      · exact fun hadj ↦ h _ ha (hsymm _ _ hadj)
      · exact ih ha hb
    · exact ih ha hb

private lemma greedyMISList_max {γ : Type*} (adj : γ → γ → Prop) {L : List γ} {x : γ}
    (hx : x ∈ L) : x ∈ greedyMISList adj L ∨ ∃ y ∈ greedyMISList adj L, adj x y := by
  induction L with
  | nil => simp at hx
  | cons a xs ih =>
    dsimp only [greedyMISList]; split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact Or.inl (by simp)
      · exact (ih hxs).imp (by simp [·]) fun ⟨y, hy, hadj⟩ ↦ ⟨y, by simp [hy], hadj⟩
    · rcases List.mem_cons.mp hx with rfl | hxs
      · push Not at h; exact Or.inr h
      · exact ih hxs

private noncomputable def uncolouredList (J : ArmedRootedGraph α β) : List (α ⊕ ℕ) := by
  classical
  exact (finite_rootNeighbors J).toFinset.1.toList.filter fun v ↦
    decide (¬ isMainArmLabel J v ∧ ¬ isSecArmLabel J v ∧ ¬ isMainArmNbrBlue J v)

private lemma mem_uncolouredList_iff (J : ArmedRootedGraph α β) {v : α ⊕ ℕ} :
    v ∈ uncolouredList J ↔
      v ∈ rootNeighbors J ∧ ¬ isMainArmLabel J v ∧
        ¬ isSecArmLabel J v ∧ ¬ isMainArmNbrBlue J v := by
  classical simp [uncolouredList, Multiset.mem_toList, Set.Finite.mem_toFinset]

/-- Greedy maximal independent set on the remaining uncoloured root neighbours. -/
def greedyMIS (J : ArmedRootedGraph α β) : Set (α ⊕ ℕ) :=
  {v | v ∈ greedyMISList (labelAdj J) (uncolouredList J)}
/-- Non-main-arm red labels chosen via `greedyMIS`. -/
def isOtherRedLabel (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) : Prop := v ∈ greedyMIS J
/-- All red branch labels (`isMainArmLabel` or `isOtherRedLabel`). -/
def isRedLabel (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) : Prop :=
  isMainArmLabel J v ∨ isOtherRedLabel J v
/-- All blue branch labels (`rootNeighbors \ isRedLabel`). -/
def isBlueLabel (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) : Prop :=
  v ∈ rootNeighbors J ∧ ¬ isRedLabel J v

lemma isOtherRedLabel_def (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    isOtherRedLabel J v ↔ v ∈ greedyMIS J := Iff.rfl
lemma isRedLabel_def (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    isRedLabel J v ↔ isMainArmLabel J v ∨ isOtherRedLabel J v := Iff.rfl
lemma isBlueLabel_def (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    isBlueLabel J v ↔ v ∈ rootNeighbors J ∧ ¬ isRedLabel J v := Iff.rfl
lemma isOtherRedLabel_subset (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : isOtherRedLabel J v) : v ∈ rootNeighbors J :=
  ((mem_uncolouredList_iff J).mp (greedyMISList_subset (labelAdj J) hv)).1
lemma isRedLabel_subset (J : ArmedRootedGraph α β) {v : α ⊕ ℕ} (hv : isRedLabel J v) :
    v ∈ rootNeighbors J := hv.elim (isMainArmLabel_subset J) (isOtherRedLabel_subset J)
lemma isBlueLabel_subset (J : ArmedRootedGraph α β) {v : α ⊕ ℕ} (hv : isBlueLabel J v) :
    v ∈ rootNeighbors J := hv.1
lemma isRedLabel_disjoint_isBlueLabel (J : ArmedRootedGraph α β) {v : α ⊕ ℕ} :
    ¬ (isRedLabel J v ∧ isBlueLabel J v) := fun ⟨hr, hb⟩ ↦ hb.2 hr
lemma isRedLabel_or_isBlueLabel_of_mem_rootNeighbors (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) : isRedLabel J v ∨ isBlueLabel J v :=
  (em (isRedLabel J v)).imp_right fun hn ↦ ⟨hv, hn⟩
lemma isSecArmLabel_isBlueLabel (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : isSecArmLabel J v) : isBlueLabel J v :=
  ⟨isSecArmLabel_subset J hv, fun hr ↦ hr.elim (isSecArmLabel_not_mainArm J hv)
    fun ho ↦ ((mem_uncolouredList_iff J).mp (greedyMISList_subset _ ho)).2.2.1 hv⟩
lemma isMainArmNbrBlue_isBlueLabel (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : isMainArmNbrBlue J v) : isBlueLabel J v :=
  ⟨hv.1, fun hr ↦ hr.elim hv.2.1
    fun ho ↦ ((mem_uncolouredList_iff J).mp (greedyMISList_subset _ ho)).2.2.2 hv⟩

theorem isSecArmLabel_branch_props (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    (h2 : 2 ≤ (J.secArm s hs).length) :
    (∀ u ∈ V(J.graph) \ {J.root}, branchRoot J u = walkGetVert (J.secArm s hs) 1 →
      u ∈ (J.secArm s hs).support ∧ u ≠ J.root ∧ u ≠ s) ∧
    (∀ b, labelAdj J (walkGetVert (J.secArm s hs) 1) b →
      b = walkGetVert (J.mainArm s hs) 1) := by
  have hsec : isSecArmLabel J (walkGetVert (J.secArm s hs) 1) := ⟨s, hs, h2, rfl⟩
  have hfirst := arm_firstVert_mem_armInteriors J hs (Or.inr rfl) h2
  have hmem_sec : ∀ u ∈ V(J.graph) \ {J.root},
      branchRoot J u = walkGetVert (J.secArm s hs) 1 →
      u ∈ (J.secArm s hs).support ∧ u ≠ J.root ∧ u ≠ s := by
    intro u hu hbr; generalize hd : J.graph.dist J.root u = d
    induction d generalizing u with
    | zero =>
      have h0 := ((J.connected.reachable J.root_mem hu.1).dist_eq_zero_iff.mp hd).symm
      exact (hu.2 h0).elim
    | succ m ih =>
      rcases m with _ | m'
      · have huv : u ∈ rootNeighbors J := mem_rootNeighbors_of_dist_eq_one J hd
        rw [branchRoot_of_rootNeighbors J huv] at hbr; subst hbr
        exact ⟨hfirst.1, hfirst.2.1, hfirst.2.2.1⟩
      · have hlink := rootedParent_link J hu.1 hu.2
        have hpnr : rootedParent J u ≠ J.root := fun hp0 ↦ by
          have := hlink.2; rw [hp0, J.graph.dist_self] at this; omega
        have hih := ih (rootedParent J u) ⟨hlink.1.left_mem, hpnr⟩
          ((branchRoot_parent J hu.1 hu.2 hpnr).trans hbr) (by omega)
        have hm_u := (armInterior_isLink_mem J hs (Or.inr rfl)
          hih.1 hih.2.1 hih.2.2 hlink.1).2
        refine ⟨hm_u, hu.2, fun hus ↦ ?_⟩
        rw [hus, branchRoot_armTarget J hs] at hbr
        exact isSecArmLabel_not_mainArm J hsec ⟨s, hs, hbr⟩
  refine ⟨hmem_sec, fun b hadj ↦ ?_⟩
  obtain ⟨-, hb, hne, u, hu, w, hw, hbu, hbw, e, hl⟩ := hadj
  have huse := hmem_sec u hu hbu
  have hw_sup := (armInterior_isLink_mem J hs (Or.inr rfl) huse.1 huse.2.1 huse.2.2 hl).2
  by_cases hws : w = s
  · subst hws; exact hbw.symm.trans (branchRoot_armTarget J hs)
  · exact (hne ((branchRoot_secArm_interior J hs hw_sup hw.2 hws).symm.trans hbw)).elim

theorem secArmLabel_adj_mainArm (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    (h2 : 2 ≤ (J.secArm s hs).length) :
    labelAdj J (walkGetVert (J.secArm s hs) 1) (walkGetVert (J.mainArm s hs) 1) := by
  have hpen := arm_penult_is_interior J hs (Or.inr rfl) h2
  set sp := walkSplitLast (J.secArm s hs) (by omega)
  dsimp only at hpen
  have hsec : isSecArmLabel J (walkGetVert (J.secArm s hs) 1) := ⟨s, hs, h2, rfl⟩
  have hmain : isMainArmLabel J (walkGetVert (J.mainArm s hs) 1) := ⟨s, hs, rfl⟩
  refine ⟨isSecArmLabel_subset J hsec, isMainArmLabel_subset J hmain,
    fun heq ↦ isSecArmLabel_not_mainArm J hsec (heq ▸ hmain),
    sp.1.penult, ⟨sp.1.link.left_mem, hpen.2.1⟩,
    s, ⟨sp.1.link.right_mem, (J.armTargets_subset hs).2⟩,
    branchRoot_secArm_interior J hs hpen.1 hpen.2.1 hpen.2.2,
    branchRoot_armTarget J hs, sp.1.link.adj⟩

theorem isRedLabel_iff_of_ordVert_hasPosGeodesic (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : isMainArmLabel J (branchRoot J u) ↔ HasPosGeodesic J u := by
  classical
  have hunr : u ≠ J.root := ((mem_ordVerts_iff J).mp hu).2.1
  constructor
  · rintro ⟨s, hs, hm⟩; by_contra hnpos
    have hntw := (rootedTreeWalk_of_not_hasPosGeodesic J hu hnpos).1
    have hmem := branchRoot_mem_rootedTreeWalk J (J.ordVerts_subset hu) hunr
    rcases hntw _ hmem with h0 | ⟨⟨hord, hntar⟩, -⟩
    · exact root_notMem_rootNeighbors J
        (h0 ▸ branchRoot_mem_rootNeighbors J (J.ordVerts_subset hu) hunr)
    · rw [← hm] at hord hntar
      by_cases hlen : (J.mainArm s hs).length ≤ 1
      · rw [walkGetVert_of_length_le (J.mainArm s hs) hlen] at hntar; exact hntar hs
      · exact ((mem_ordVerts_iff J).mp hord).2.2
          (arm_firstVert_mem_armInteriors J hs (Or.inl rfl) (by omega)).2.2.2
  · intro hpos
    obtain ⟨s, hs, r, hr, -⟩ := rootedTreeWalk_of_hasPosGeodesic J (J.ordVerts_subset hu) hpos
    refine ⟨s, hs, ?_⟩
    have hbr := branchRoot_apply J (J.ordVerts_subset hu) hunr
    rw [hbr, hr, walkGetVert_one_append (J.mainArm_length_pos hs)]

private lemma mem_ordVerts_of_not_armLabels (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hne : u ≠ J.root) (hn1 : ¬ isMainArmLabel J (branchRoot J u))
    (hn2 : ¬ isSecArmLabel J (branchRoot J u)) :
    u ∈ J.ordVerts \ J.armTargets ∧ ¬ HasPosGeodesic J u := by
  have hu_ord : u ∈ J.ordVerts := (mem_ordVerts_iff J).mpr ⟨hu, hne, fun hint ↦ by
    obtain ⟨s, hs, hm | hm, hunr, huns⟩ := (mem_armInteriors_iff J).mp hint
    · exact hn1 ⟨s, hs, (branchRoot_mainArm_mem J hs hm hunr).symm⟩
    · exact hn2 ⟨s, hs, arm_len_ge_two_of_interior hm hunr huns,
        (branchRoot_secArm_interior J hs hm hunr huns).symm⟩⟩
  have hnpos : ¬ HasPosGeodesic J u := fun hp ↦
    hn1 ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu_ord).mpr hp)
  exact ⟨⟨hu_ord, fun htar ↦ hnpos (hasPosGeodesic_of_mem_armTargets J htar)⟩, hnpos⟩

lemma isOtherRedLabel_ordVerts (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hne : u ≠ J.root) (ho : isOtherRedLabel J (branchRoot J u)) :
    u ∈ J.ordVerts \ J.armTargets ∧ ¬ HasPosGeodesic J u :=
  have hm := (mem_uncolouredList_iff J).mp (greedyMISList_subset _ ho)
  mem_ordVerts_of_not_armLabels J hu hne hm.2.1 hm.2.2.1

lemma isBlueLabel_not_secArm_ord (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hne : u ≠ J.root) (hb : isBlueLabel J (branchRoot J u))
    (hns : ¬ isSecArmLabel J (branchRoot J u)) :
    u ∈ J.ordVerts \ J.armTargets ∧ ¬ HasPosGeodesic J u :=
  mem_ordVerts_of_not_armLabels J hu hne (fun hm ↦ hb.2 (Or.inl hm)) hns

lemma isOtherRedLabel_indep (J : ArmedRootedGraph α β) {a b : α ⊕ ℕ}
    (ha : isOtherRedLabel J a) (hb : isOtherRedLabel J b) : ¬ labelAdj J a b :=
  greedyMISList_indep (labelAdj_irrefl J) (fun _ _ ↦ labelAdj_symm J) ha hb

lemma isOtherRedLabel_not_adj_mainArm (J : ArmedRootedGraph α β) {a m : α ⊕ ℕ}
    (ha : isOtherRedLabel J a) (hm : isMainArmLabel J m) : ¬ labelAdj J a m := fun hadj ↦
  have hmem := (mem_uncolouredList_iff J).mp (greedyMISList_subset _ ha)
  hmem.2.2.2 ⟨hmem.1, hmem.2.1, hmem.2.2.1, m, hm, labelAdj_symm J hadj⟩

lemma isOtherRedLabel_not_adj_secArm (J : ArmedRootedGraph α β) {a b : α ⊕ ℕ}
    (ha : isOtherRedLabel J a) (hb : isSecArmLabel J b) : ¬ labelAdj J a b := fun hadj ↦ by
  obtain ⟨s, hs, h2, rfl⟩ := hb
  have heq := (isSecArmLabel_branch_props J hs h2).2 a (labelAdj_symm J hadj)
  have hmem := (mem_uncolouredList_iff J).mp (greedyMISList_subset _ ha)
  exact hmem.2.1 ⟨s, hs, heq.symm⟩

theorem exists_red_nbr_of_isBlueLabel (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hb : isBlueLabel J v) (hns : ¬ isSecArmLabel J v) :
    ∃ r, isRedLabel J r ∧ labelAdj J v r := by
  have hnm : ¬ isMainArmLabel J v := fun h ↦ hb.2 (Or.inl h)
  by_cases hmn : isMainArmNbrBlue J v
  · obtain ⟨m, hm, hadj⟩ := hmn.2.2.2
    exact ⟨m, Or.inl hm, labelAdj_symm J hadj⟩
  · have hmem : v ∈ uncolouredList J := (mem_uncolouredList_iff J).mpr ⟨hb.1, hnm, hns, hmn⟩
    rcases greedyMISList_max (labelAdj J) hmem with hin | ⟨r, hr, hadj⟩
    · exact (hb.2 (Or.inr hin)).elim
    · exact ⟨r, Or.inr hr, hadj⟩

theorem exists_blue_nbr_of_isOtherRedLabel (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {v : α ⊕ ℕ} (hv : isOtherRedLabel J v) :
    ∃ b, isBlueLabel J b ∧ labelAdj J v b := by
  classical
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := htwo
  obtain ⟨w, hw, hvw⟩ : ∃ w ∈ rootNeighbors J, v ≠ w :=
    if h1 : v = v₁ then ⟨v₂, hv₂, h1 ▸ hne⟩ else ⟨v₁, hv₁, h1⟩
  have hrt := labelGraph_connected J hconn (isOtherRedLabel_subset J hv) hw
  cases hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hvw rfl).elim
  | @head a b hadj _ _ =>
    exact ⟨b, ⟨hadj.2.1, fun hr ↦ hr.elim (isOtherRedLabel_not_adj_mainArm J hv · hadj)
      (isOtherRedLabel_indep J hv · hadj)⟩, hadj⟩

theorem exists_blue_nbr_or_length_one_of_isMainArmLabel (J : ArmedRootedGraph α β)
    {v : α ⊕ ℕ} (hv : isMainArmLabel J v) :
    (∃ b, isBlueLabel J b ∧ labelAdj J v b) ∨
      (∃ s, ∃ hs : s ∈ J.armTargets, v = s ∧ (J.mainArm s hs).length = 1) := by
  obtain ⟨s, hs, rfl⟩ := hv
  by_cases h1 : (J.mainArm s hs).length = 1
  · exact Or.inr ⟨s, hs, walkGetVert_of_length_le _ h1.le, h1⟩
  · have h2 : 2 ≤ (J.secArm s hs).length := by
      have := J.mainArm_length_pos hs; have hml := J.mainArm_length s hs
      have hsl := J.secArm_length s hs; omega
    exact Or.inl ⟨walkGetVert (J.secArm s hs) 1,
      isSecArmLabel_isBlueLabel J ⟨s, hs, h2, rfl⟩,
      labelAdj_symm J (secArmLabel_adj_mainArm J hs h2)⟩

end LabelGraphAndColoring

section SubgraphAAndOrientation
variable {α β : Type*}

/-- Oriented crossing edge predicate: `e` links non-root `x` (red branch) to `y` (blue branch). -/
def IsRedBlueEdge (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) : Prop :=
  J.graph.IsLink e x y ∧ x ∈ V(J.graph) \ {J.root} ∧ y ∈ V(J.graph) \ {J.root} ∧
    isRedLabel J (branchRoot J x) ∧ isBlueLabel J (branchRoot J y)

lemma isRedBlueEdge_def (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) :
    IsRedBlueEdge J e x y ↔ J.graph.IsLink e x y ∧ x ∈ V(J.graph) \ {J.root} ∧
      y ∈ V(J.graph) \ {J.root} ∧ isRedLabel J (branchRoot J x) ∧
      isBlueLabel J (branchRoot J y) := Iff.rfl

lemma IsRedBlueEdge.link {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : J.graph.IsLink e x y := h.1
lemma IsRedBlueEdge.left_mem {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : x ∈ V(J.graph) := h.2.1.1
lemma IsRedBlueEdge.left_ne {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : x ≠ J.root := h.2.1.2
lemma IsRedBlueEdge.right_mem {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : y ∈ V(J.graph) := h.2.2.1.1
lemma IsRedBlueEdge.right_ne {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : y ≠ J.root := h.2.2.1.2
lemma IsRedBlueEdge.red {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : isRedLabel J (branchRoot J x) := h.2.2.2.1
lemma IsRedBlueEdge.blue {J : ArmedRootedGraph α β} {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsRedBlueEdge J e x y) : isBlueLabel J (branchRoot J y) := h.2.2.2.2

/-- Vertex set of the central subgraph `A` (`subA J`). -/
def subAVerts (J : ArmedRootedGraph α β) : Set (α ⊕ ℕ) :=
  {u | u = J.root ∨
    (∃ e x y, ∃ (hx : x ∈ V(J.graph)) (hy : y ∈ V(J.graph)), IsRedBlueEdge J e x y ∧
      (u ∈ (rootedTreeWalk J x hx).support ∨ u ∈ (rootedTreeWalk J y hy).support)) ∨
    (∃ s, ∃ hs : s ∈ J.armTargets, (J.mainArm s hs).length = 1 ∧ u = s)}

lemma subAVerts_def (J : ArmedRootedGraph α β) :
    subAVerts J = {u | u = J.root ∨
      (∃ e x y, ∃ (hx : x ∈ V(J.graph)) (hy : y ∈ V(J.graph)), IsRedBlueEdge J e x y ∧
        (u ∈ (rootedTreeWalk J x hx).support ∨ u ∈ (rootedTreeWalk J y hy).support)) ∨
      (∃ s, ∃ hs : s ∈ J.armTargets, (J.mainArm s hs).length = 1 ∧ u = s)} := by rfl

lemma subAVerts_subset (J : ArmedRootedGraph α β) : subAVerts J ⊆ V(J.graph) := by
  rintro u (rfl | ⟨_, _, _, hx, hy, _, hux | huy⟩ | ⟨s, hs, -, rfl⟩)
  · exact J.root_mem
  · exact (rootedTreeWalk J _ hx).support_subset_vertexSet J.root_mem u hux
  · exact (rootedTreeWalk J _ hy).support_subset_vertexSet J.root_mem u huy
  · exact (J.armTargets_subset hs).1

/-- Subgraph `A` induced by `subAVerts J`. -/
@[expose] def subA (J : ArmedRootedGraph α β) : Graph (α ⊕ ℕ) (β ⊕ ℕ) :=
  J.graph.induce (subAVerts J)

lemma subA_le (J : ArmedRootedGraph α β) : subA J ≤ J.graph :=
  J.graph.induce_le (subAVerts_subset J)
lemma subA_vertexSet (J : ArmedRootedGraph α β) : V(subA J) = subAVerts J := rfl
lemma subA_isLink (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) :
    (subA J).IsLink e x y ↔ J.graph.IsLink e x y ∧ x ∈ subAVerts J ∧ y ∈ subAVerts J := Iff.rfl
lemma subA_edgeSet (J : ArmedRootedGraph α β) :
    E(subA J) = {e | ∃ x y, J.graph.IsLink e x y ∧ x ∈ subAVerts J ∧ y ∈ subAVerts J} := rfl
lemma subA_root_mem (J : ArmedRootedGraph α β) : J.root ∈ V(subA J) := Or.inl rfl

lemma mem_subA_iff (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} :
    u ∈ V(subA J) ↔ u = J.root ∨
      (∃ e x y, ∃ (hx : x ∈ V(J.graph)) (hy : y ∈ V(J.graph)), IsRedBlueEdge J e x y ∧
        (u ∈ (rootedTreeWalk J x hx).support ∨ u ∈ (rootedTreeWalk J y hy).support)) ∨
      (∃ s, ∃ hs : s ∈ J.armTargets, (J.mainArm s hs).length = 1 ∧ u = s) :=
  Iff.rfl

private lemma walk_edges_mem_induce {J : ArmedRootedGraph α β} {X : Set (α ⊕ ℕ)} {a b : α ⊕ ℕ}
    {p : J.graph.Walk a b} (hp : ∀ w ∈ p.support, w ∈ X) :
    ∀ e ∈ p.edges, e ∈ E(J.graph.induce X) := by
  induction p with
  | nil => simp
  | @cons x y z e hl q ih =>
    intro e' he'; rw [Graph.Walk.edges_cons, List.mem_cons] at he'
    rcases he' with rfl | heq
    · rw [Graph.edgeSet_induce]
      exact ⟨x, y, hl, hp x (by simp), hp y (by simp [q.start_mem_support])⟩
    · exact ih (fun w hw ↦ hp w (by simp [hw])) e' heq

lemma mem_subA_of_mem_rootedTreeWalk (J : ArmedRootedGraph α β) {u w : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) (hw : w ∈ (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).support) :
    w ∈ V(subA J) := by
  classical
  rcases hu with rfl | ⟨e, x, y, hx, hy, hrb, hux | huy⟩ | ⟨s, hs, h1, hus⟩
  · simp only [rootedTreeWalk_root, Graph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ subA_root_mem J
  · have htu := rootedTreeWalk_takeUntil J hx hux
    have hw' : w ∈ (rootedTreeWalk J x hx).support :=
      (rootedTreeWalk J x hx).support_takeUntil_subset_support hux (by rwa [htu])
    exact Or.inr (Or.inl ⟨e, x, y, hx, hy, hrb, Or.inl hw'⟩)
  · have htu := rootedTreeWalk_takeUntil J hy huy
    have hw' : w ∈ (rootedTreeWalk J y hy).support :=
      (rootedTreeWalk J y hy).support_takeUntil_subset_support huy (by rwa [htu])
    exact Or.inr (Or.inl ⟨e, x, y, hx, hy, hrb, Or.inr hw'⟩)
  · rw [rootedTreeWalk_congr_right J _ (J.armTargets_subset hs).1 hus,
      rootedTreeWalk_armTarget J hs, Graph.Walk.support_copy] at hw
    cases hm : J.mainArm s hs with
    | nil => have := J.mainArm_length_pos hs; simp [hm, Graph.Walk.length_nil] at this
    | cons _ _ q => cases q with
      | nil =>
        simp only [hm, Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        exact hw.elim (· ▸ subA_root_mem J) fun hws ↦ Or.inr (Or.inr ⟨s, hs, h1, hws⟩)
      | cons _ _ _ => simp [hm, Graph.Walk.length_cons] at h1

lemma subA_rootedTreeWalk_edges_subset (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(subA J)) :
    ∀ e ∈ (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).edges, e ∈ E(subA J) :=
  walk_edges_mem_induce fun _ hw ↦ mem_subA_of_mem_rootedTreeWalk J hu hw

lemma subA_mem_of_isLink_subA (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : (subA J).IsLink e x y) : x ∈ V(subA J) ∧ y ∈ V(subA J) ∧ J.graph.IsLink e x y :=
  ⟨h.2.1, h.2.2, h.1⟩

private lemma secArm_penult_redBlue (J : ArmedRootedGraph α β) {s : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) (h2 : 2 ≤ (J.secArm s hs).length) :
    let sp := walkSplitLast (J.secArm s hs) (by omega)
    IsRedBlueEdge J sp.1.edge s sp.1.penult := by
  have hpen := arm_penult_is_interior J hs (Or.inr rfl) h2
  set sp := walkSplitLast (J.secArm s hs) (by omega); dsimp only at hpen ⊢
  exact ⟨sp.1.link.symm, J.armTargets_subset hs, ⟨sp.1.link.left_mem, hpen.2.1⟩,
    Or.inl ⟨s, hs, (branchRoot_armTarget J hs).symm⟩,
    isSecArmLabel_isBlueLabel J ⟨s, hs, h2, (branchRoot_secArm_interior J hs
      hpen.1 hpen.2.1 hpen.2.2).symm⟩⟩

lemma armTargets_subset_subA (J : ArmedRootedGraph α β) : J.armTargets ⊆ V(subA J) := by
  intro s hs
  by_cases h1 : (J.mainArm s hs).length = 1
  · exact Or.inr (Or.inr ⟨s, hs, h1, rfl⟩)
  · have h2 : 2 ≤ (J.secArm s hs).length := by
      have := J.mainArm_length_pos hs
      have hml := J.mainArm_length s hs; have hsl := J.secArm_length s hs; omega
    have hrb := secArm_penult_redBlue J hs h2; dsimp only at hrb
    set sp := walkSplitLast (J.secArm s hs) (by omega)
    exact Or.inr (Or.inl ⟨sp.1.edge, s, sp.1.penult, hrb.2.1.1, hrb.2.2.1.1, hrb,
      Or.inl (rootedTreeWalk J s (J.armTargets_subset hs).1).end_mem_support⟩)

lemma armInteriors_subset_subA (J : ArmedRootedGraph α β) : J.armInteriors ⊆ V(subA J) := by
  classical
  intro u hu; obtain ⟨s, hs, hum | hus, hnr, hns⟩ := (mem_armInteriors_iff J).mp hu
  · have hsA := armTargets_subset_subA J hs
    exact mem_subA_of_mem_rootedTreeWalk J hsA (by rwa [rootedTreeWalk_armTarget J hs])
  · have h2 := arm_len_ge_two_of_interior hus hnr hns
    have hrb := secArm_penult_redBlue J hs h2; dsimp only at hrb
    set sp := walkSplitLast (J.secArm s hs) (by omega)
    have hpenA : sp.1.penult ∈ V(subA J) := Or.inr (Or.inl
      ⟨sp.1.edge, s, sp.1.penult, hrb.2.1.1, hrb.2.2.1.1, hrb,
        Or.inr (rootedTreeWalk J sp.1.penult hrb.2.2.1.1).end_mem_support⟩)
    have hpen := arm_penult_is_interior J hs (Or.inr rfl) h2; dsimp only at hpen
    have htw := rootedTreeWalk_armInterior J hs (Or.inr rfl) hpen.1 hpen.2.2 hrb.2.2.1.1
    have hsp := sp.2
    have hpref : (J.secArm s hs).takeUntil sp.1.penult hpen.1 = sp.1.pref := by
      convert takeUntil_append_left (hsp ▸ J.secArm_isPath s hs)
    have hu_pref : u ∈ sp.1.pref.support := by
      rw [hsp, Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
        List.mem_append, List.mem_singleton] at hus
      exact hus.resolve_right hns
    exact mem_subA_of_mem_rootedTreeWalk J hpenA (by rwa [htw, hpref])

theorem rootNeighbors_subset_subA (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) :
    rootNeighbors J ⊆ V(subA J) := by
  intro v hv
  have hrb_in : ∀ {a b : α ⊕ ℕ}, isRedLabel J a → isBlueLabel J b → labelAdj J a b →
      a ∈ V(subA J) ∧ b ∈ V(subA J) := by
    rintro a b ha hb ⟨-, -, -, x, hx, y, hy, rfl, rfl, e, hl⟩
    have hrb : IsRedBlueEdge J e x y := ⟨hl, hx, hy, ha, hb⟩
    exact ⟨Or.inr (Or.inl ⟨e, x, y, hx.1, hy.1, hrb,
        Or.inl (branchRoot_mem_rootedTreeWalk J hx.1 hx.2)⟩),
      Or.inr (Or.inl ⟨e, x, y, hx.1, hy.1, hrb,
        Or.inr (branchRoot_mem_rootedTreeWalk J hy.1 hy.2)⟩)⟩
  rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J hv with hr | hb
  · rcases hr with hm | ho
    · rcases exists_blue_nbr_or_length_one_of_isMainArmLabel J hm with
        ⟨b, hb, hadj⟩ | ⟨s, hs, hvs, h1⟩
      · exact (hrb_in (Or.inl hm) hb hadj).1
      · exact Or.inr (Or.inr ⟨s, hs, h1, hvs⟩)
    · obtain ⟨b, hb, hadj⟩ := exists_blue_nbr_of_isOtherRedLabel J hconn htwo ho
      exact (hrb_in (Or.inr ho) hb hadj).1
  · by_cases hsec : isSecArmLabel J v
    · obtain ⟨s, hs, h2, rfl⟩ := hsec
      exact armInteriors_subset_subA J (arm_firstVert_mem_armInteriors J hs (Or.inr rfl) h2).2.2.2
    · obtain ⟨r, hr, hadj⟩ := exists_red_nbr_of_isBlueLabel J hb hsec
      exact (hrb_in hr hb (labelAdj_symm J hadj)).2

lemma subA_armEdges_subset (J : ArmedRootedGraph α β) : J.armEdges ⊆ E(subA J) := by
  have hmem_arm : ∀ {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s},
      (arm = J.mainArm s hs ∨ arm = J.secArm s hs) → ∀ z ∈ arm.support, z ∈ V(subA J) := by
    intro s hs arm harm z hz
    by_cases hzr : z = J.root
    · exact hzr ▸ subA_root_mem J
    · by_cases hzs : z = s
      · exact hzs ▸ armTargets_subset_subA J hs
      · exact armInteriors_subset_subA J ((mem_armInteriors_iff J).mpr
          ⟨s, hs, harm.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr (h ▸ hz)), hzr, hzs⟩)
  intro e he; obtain ⟨s, hs, hm | hm⟩ := (mem_armEdges_iff J).mp he <;>
    obtain ⟨u, v, hl, _, _, hsplit⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hm
  · exact (subA_edgeSet J).symm ▸ ⟨u, v, hl,
      hmem_arm hs (Or.inl rfl) u (by rw [hsplit, Graph.Walk.support_append]; simp),
      hmem_arm hs (Or.inl rfl) v
        (by rw [hsplit, Graph.Walk.support_append, Graph.Walk.support_cons]; simp)⟩
  · exact (subA_edgeSet J).symm ▸ ⟨u, v, hl,
      hmem_arm hs (Or.inr rfl) u (by rw [hsplit, Graph.Walk.support_append]; simp),
      hmem_arm hs (Or.inr rfl) v
        (by rw [hsplit, Graph.Walk.support_append, Graph.Walk.support_cons]; simp)⟩

lemma subA_isLink_of_redBlue (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (hrb : IsRedBlueEdge J e x y) : (subA J).IsLink e x y :=
  ⟨hrb.1,
    Or.inr (Or.inl ⟨e, x, y, hrb.2.1.1, hrb.2.2.1.1, hrb,
      Or.inl (rootedTreeWalk J x hrb.2.1.1).end_mem_support⟩),
    Or.inr (Or.inl ⟨e, x, y, hrb.2.1.1, hrb.2.2.1.1, hrb,
      Or.inr (rootedTreeWalk J y hrb.2.2.1.1).end_mem_support⟩)⟩

theorem subA_not_mem_ordEdges_arm_crossing (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂) :
    (∀ e ∈ E(J.graph) \ E(subA J), e ∈ J.ordEdges) ∧
    (∀ e x y, IsRedBlueEdge J e x y → x ∈ V(subA J) ∧ y ∈ V(subA J) ∧ e ∈ E(subA J)) ∧
    (∀ e x y, J.graph.IsLink e x y → x ∈ V(subA J) → y ∉ V(subA J) →
      e ∈ J.ordEdges ∧ x ∈ J.ordVerts ∧ y ∈ J.ordVerts ∧
      ¬ IsRedBlueEdge J e x y ∧ ¬ IsRedBlueEdge J e y x ∧
      ((isRedLabel J (branchRoot J x) ∧ isRedLabel J (branchRoot J y)) ∨
       (isBlueLabel J (branchRoot J x) ∧ isBlueLabel J (branchRoot J y)))) := by
  refine ⟨fun e he ↦ (mem_ordEdges_iff J).mpr ⟨he.1, fun ha ↦ he.2 (subA_armEdges_subset J ha)⟩,
    fun e x y hrb ↦
      have hl := subA_isLink_of_redBlue J hrb; ⟨hl.left_mem, hl.right_mem, hl.edge_mem⟩,
    fun e x y hl hx hy ↦ ?_⟩
  have he_not : e ∉ E(subA J) := by
    rw [subA_edgeSet]; rw [subA_vertexSet] at hy
    rintro ⟨u, v, huv, huA, hvA⟩
    rcases hl.eq_and_eq_or_eq_and_eq huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hy hvA
    · exact hy huA
  have he_ord : e ∈ J.ordEdges :=
    (mem_ordEdges_iff J).mpr ⟨hl.edge_mem, fun ha ↦ he_not (subA_armEdges_subset J ha)⟩
  have hyr : y ≠ J.root := fun h ↦ hy (h ▸ subA_root_mem J)
  have hy_ord : y ∈ J.ordVerts := (mem_ordVerts_iff J).mpr
    ⟨hl.right_mem, hyr, fun hi ↦ hy (armInteriors_subset_subA J hi)⟩
  have hxr : x ≠ J.root := fun hxr ↦ hy (rootNeighbors_subset_subA J hconn htwo
    ((mem_rootNeighbors_iff J _).mpr ⟨e, hxr ▸ hl⟩))
  have hx_ord : x ∈ J.ordVerts := (mem_ordVerts_iff J).mpr ⟨hl.left_mem, hxr, fun hi ↦ by
    obtain ⟨s, hs, hum | hus, hnr, hns⟩ := (mem_armInteriors_iff J).mp hi
    · have hy_sup := (armInterior_isLink_mem J hs (Or.inl rfl) hum hnr hns hl).2
      by_cases hys : y = s
      · exact hy (hys ▸ armTargets_subset_subA J hs)
      · exact hy (armInteriors_subset_subA J ((mem_armInteriors_iff J).mpr
          ⟨s, hs, Or.inl hy_sup, hyr, hys⟩))
    · have hy_sup := (armInterior_isLink_mem J hs (Or.inr rfl) hus hnr hns hl).2
      by_cases hys : y = s
      · exact hy (hys ▸ armTargets_subset_subA J hs)
      · exact hy (armInteriors_subset_subA J ((mem_armInteriors_iff J).mpr
          ⟨s, hs, Or.inr hy_sup, hyr, hys⟩))⟩
  have hnr1 : ¬ IsRedBlueEdge J e x y := fun hrb ↦
    he_not (subA_isLink_of_redBlue J hrb).edge_mem
  have hnr2 : ¬ IsRedBlueEdge J e y x := fun hrb ↦
    he_not (subA_isLink_of_redBlue J hrb).edge_mem
  have hcol : (isRedLabel J (branchRoot J x) ∧ isRedLabel J (branchRoot J y)) ∨
      (isBlueLabel J (branchRoot J x) ∧ isBlueLabel J (branchRoot J y)) := by
    rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
        (branchRoot_mem_rootNeighbors J hl.left_mem hxr) with hrx | hbx <;>
      rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
        (branchRoot_mem_rootNeighbors J hl.right_mem hyr) with hry | hby
    · exact Or.inl ⟨hrx, hry⟩
    · exact (hnr1 ⟨hl, ⟨hl.left_mem, hxr⟩, ⟨hl.right_mem, hyr⟩, hrx, hby⟩).elim
    · exact (hnr2 ⟨hl.symm, ⟨hl.right_mem, hyr⟩, ⟨hl.left_mem, hxr⟩, hry, hbx⟩).elim
    · exact Or.inr ⟨hbx, hby⟩
  exact ⟨he_ord, hx_ord, hy_ord, hnr1, hnr2, hcol⟩

private def IsRedTreeDir (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) : Prop :=
  J.graph.IsLink e x y ∧ y ≠ J.root ∧ e = rootedParentEdge J y ∧
    x = rootedParent J y ∧ isRedLabel J (branchRoot J y)
private def IsBlueTreeDir (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) : Prop :=
  J.graph.IsLink e x y ∧ x ≠ J.root ∧ e = rootedParentEdge J x ∧
    y = rootedParent J x ∧ isBlueLabel J (branchRoot J x)
private def IsSecArmOneDir (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) : Prop :=
  ∃ s, ∃ hs : s ∈ J.armTargets, (J.secArm s hs).length = 1 ∧
    x = s ∧ y = J.root ∧ e ∈ (J.secArm s hs).edges
private def SpecDir (J : ArmedRootedGraph α β) (e : β ⊕ ℕ) (x y : α ⊕ ℕ) : Prop :=
  IsRedTreeDir J e x y ∨ IsBlueTreeDir J e x y ∨ IsRedBlueEdge J e x y ∨ IsSecArmOneDir J e x y

private lemma secArmOneDir_link (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : IsSecArmOneDir J e x y) : J.graph.IsLink e x y := by
  obtain ⟨s, hs, h1, hxs, hyr, he⟩ := h; rw [hxs, hyr]
  cases hw : J.secArm s hs with
  | nil => simp [hw, Graph.Walk.length_nil] at h1
  | @cons _ v _ e₀ hl q => cases q with
    | nil =>
      rw [hw, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_singleton] at he
      exact he ▸ hl.symm
    | cons _ _ _ => simp [hw, Graph.Walk.length_cons] at h1

private lemma specDir_link (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (h : SpecDir J e x y) : J.graph.IsLink e x y := by
  rcases h with h | h | h | h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact secArmOneDir_link J h

private lemma rootedParentEdge_child_unique (J : ArmedRootedGraph α β) {e : β ⊕ ℕ}
    {z₁ z₂ : α ⊕ ℕ} (hz₁ : z₁ ∈ V(J.graph) \ {J.root}) (hz₂ : z₂ ∈ V(J.graph) \ {J.root})
    (he₁ : e = rootedParentEdge J z₁) (he₂ : e = rootedParentEdge J z₂) : z₁ = z₂ := by
  by_contra hne
  have hl₁ := rootedParent_link J hz₁.1 hz₁.2
  have hl₂ := rootedParent_link J hz₂.1 hz₂.2
  have h1 : J.graph.IsLink e (rootedParent J z₁) z₁ := he₁ ▸ hl₁.1
  have h2 : J.graph.IsLink e (rootedParent J z₂) z₂ := he₂ ▸ hl₂.1
  rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨_, hz⟩ | ⟨hp1, hp2⟩
  · exact hne hz
  · have := hl₁.2; have := hl₂.2; rw [hp1, hp2] at *; omega

private lemma rootedParentEdge_armTarget_mem_mainArm (J : ArmedRootedGraph α β)
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) : rootedParentEdge J s ∈ (J.mainArm s hs).edges := by
  have hsV := (J.armTargets_subset hs).1; have hsnr := (J.armTargets_subset hs).2
  rw [← rootedTreeWalk_armTarget J hs, rootedTreeWalk_parent J hsV hsnr, Graph.Walk.edges_append,
    Graph.IsLink.edges_toWalk, List.mem_append, List.mem_singleton]
  exact Or.inr rfl

private lemma specDir_unique (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y x' y' : α ⊕ ℕ}
    (h₁ : SpecDir J e x y) (h₂ : SpecDir J e x' y') : x = x' ∧ y = y' := by
  have hlink₁ := specDir_link J h₁; have hlink₂ := specDir_link J h₂
  have htree_not_rb : ∀ z u v, z ∈ V(J.graph) \ {J.root} → e = rootedParentEdge J z →
      IsRedBlueEdge J e u v → False := by
    intro z _ _ hz he hrb
    have hzp := rootedParent_link J hz.1 hz.2
    have hlz : J.graph.IsLink e (rootedParent J z) z := he ▸ hzp.1
    have hnotr : rootedParent J z ≠ J.root := fun h0 ↦ by
      rcases hlz.eq_and_eq_or_eq_and_eq hrb.1 with ⟨hp, _⟩ | ⟨hp, _⟩
      · exact hrb.2.1.2 (hp.symm.trans h0)
      · exact hrb.2.2.1.2 (hp.symm.trans h0)
    have hbr := branchRoot_parent J hz.1 hz.2 hnotr
    rcases hlz.eq_and_eq_or_eq_and_eq hrb.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · rw [← hx, ← hy] at hrb
        have hr := hrb.2.2.2.1; have hb := hrb.2.2.2.2; try rw [hbr] at hr
        try rw [hbr] at hb
        exact isRedLabel_disjoint_isBlueLabel J ⟨hr, hb⟩
  have htree_not_sec : ∀ z u v, z ∈ V(J.graph) \ {J.root} → e = rootedParentEdge J z →
      IsSecArmOneDir J e u v → False := by
    rintro z _ _ hz he ⟨s, hs, h1, -, -, hes⟩
    have hlz : J.graph.IsLink e (rootedParent J z) z := he ▸ (rootedParent_link J hz.1 hz.2).1
    have hls : J.graph.IsLink e s J.root := secArmOneDir_link J ⟨s, hs, h1, rfl, rfl, hes⟩
    rcases hlz.eq_and_eq_or_eq_and_eq hls with ⟨_, hz0⟩ | ⟨_, hzs⟩
    · exact hz.2 hz0
    · rw [hzs] at he
      exact J.arms_disjoint_edges s hs (he.symm ▸ rootedParentEdge_armTarget_mem_mainArm J hs) hes
  rcases h₁ with ⟨hl₁, hyr, he₁, rfl, hry⟩ | ⟨hl₁, hxr, he₁, rfl, hbx⟩ | hrb₁ | hsec₁ <;>
    rcases h₂ with ⟨hl₂, hyr', he₂, rfl, hry'⟩ | ⟨hl₂, hxr', he₂, rfl, hbx'⟩ | hrb₂ | hsec₂
  · obtain rfl :=
      rootedParentEdge_child_unique J ⟨hl₁.right_mem, hyr⟩ ⟨hl₂.right_mem, hyr'⟩ he₁ he₂
    exact ⟨rfl, rfl⟩
  · obtain rfl :=
      rootedParentEdge_child_unique J ⟨hl₁.right_mem, hyr⟩ ⟨hl₂.left_mem, hxr'⟩ he₁ he₂
    exact (isRedLabel_disjoint_isBlueLabel J ⟨hry, hbx'⟩).elim
  · exact (htree_not_rb _ _ _ ⟨hl₁.right_mem, hyr⟩ he₁ hrb₂).elim
  · exact (htree_not_sec _ _ _ ⟨hl₁.right_mem, hyr⟩ he₁ hsec₂).elim
  · obtain rfl :=
      rootedParentEdge_child_unique J ⟨hl₁.left_mem, hxr⟩ ⟨hl₂.right_mem, hyr'⟩ he₁ he₂
    exact (isRedLabel_disjoint_isBlueLabel J ⟨hry', hbx⟩).elim
  · obtain rfl :=
      rootedParentEdge_child_unique J ⟨hl₁.left_mem, hxr⟩ ⟨hl₂.left_mem, hxr'⟩ he₁ he₂
    exact ⟨rfl, rfl⟩
  · exact (htree_not_rb _ _ _ ⟨hl₁.left_mem, hxr⟩ he₁ hrb₂).elim
  · exact (htree_not_sec _ _ _ ⟨hl₁.left_mem, hxr⟩ he₁ hsec₂).elim
  · exact (htree_not_rb _ _ _ ⟨hl₂.right_mem, hyr'⟩ he₂ hrb₁).elim
  · exact (htree_not_rb _ _ _ ⟨hl₂.left_mem, hxr'⟩ he₂ hrb₁).elim
  · rcases hrb₁.1.eq_and_eq_or_eq_and_eq hrb₂.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (isRedLabel_disjoint_isBlueLabel J ⟨hrb₁.2.2.2.1, hrb₂.2.2.2.2⟩).elim
  · obtain ⟨s, hs, h1, hxs, hyr, hes⟩ := hsec₂
    rw [hxs, hyr] at hlink₂
    rcases hrb₁.1.eq_and_eq_or_eq_and_eq hlink₂ with ⟨_, h0⟩ | ⟨h0, _⟩
    · exact (hrb₁.2.2.1.2 h0).elim
    · exact (hrb₁.2.1.2 h0).elim
  · exact (htree_not_sec _ _ _ ⟨hl₂.right_mem, hyr'⟩ he₂ hsec₁).elim
  · exact (htree_not_sec _ _ _ ⟨hl₂.left_mem, hxr'⟩ he₂ hsec₁).elim
  · obtain ⟨s, hs, h1, hxs, hyr, hes⟩ := hsec₁
    rw [hxs, hyr] at hlink₁
    rcases hlink₁.eq_and_eq_or_eq_and_eq hrb₂.1 with ⟨_, h0⟩ | ⟨_, h0⟩
    · exact (hrb₂.2.2.1.2 h0.symm).elim
    · exact (hrb₂.2.1.2 h0.symm).elim
  · obtain ⟨s₁, hs₁, -, hxs₁, hyr₁, he₁⟩ := hsec₁
    obtain ⟨s₂, hs₂, -, hxs₂, hyr₂, he₂⟩ := hsec₂
    have hs_eq : s₁ = s₂ := by_contra fun hne ↦
      J.arms_ne_disjoint_edges s₁ hs₁ s₂ hs₂ hne e (List.mem_append_right _ he₁)
        (List.mem_append_right _ he₂)
    exact ⟨hxs₁.trans (hs_eq.trans hxs₂.symm), hyr₁.trans hyr₂.symm⟩

/-- Canonical strong orientation of `subA J` (`new.tex` line 217). -/
noncomputable def subA_orient (J : ArmedRootedGraph α β) : (subA J).Orientation := by
  classical
  refine Graph.Orientation.ofHead
    (fun e ↦ if h : ∃ xy : (α ⊕ ℕ) × (α ⊕ ℕ), SpecDir J e.1 xy.1 xy.2 then
      ⟨(Classical.choose h).2, (((subA_le J).isLink_iff e.2).mpr
        (specDir_link J (Classical.choose_spec h))).right_mem⟩
    else (Graph.Orientation.ofEdgeEnds (subA J)).head e) fun e ↦ ?_
  split_ifs with h
  · exact (((subA_le J).isLink_iff e.2).mpr (specDir_link J (Classical.choose_spec h))).inc_right
  · exact (Graph.Orientation.ofEdgeEnds (subA J)).head_inc e

private lemma subA_orient_of_specDir (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (he : e ∈ E(subA J)) (hs : SpecDir J e x y) :
    ((subA_orient J).tail ⟨e, he⟩ : α ⊕ ℕ) = x ∧
      ((subA_orient J).head ⟨e, he⟩ : α ⊕ ℕ) = y := by
  classical
  have hhead : ((subA_orient J).head ⟨e, he⟩ : α ⊕ ℕ) = y := by
    rw [subA_orient, Graph.Orientation.ofHead_head]
    have hex : ∃ xy : (α ⊕ ℕ) × (α ⊕ ℕ), SpecDir J e xy.1 xy.2 := ⟨(x, y), hs⟩
    simp only [hex, ↓reduceDIte]
    exact (specDir_unique J (Classical.choose_spec hex) hs).2
  have hlink : (subA J).IsLink e ((subA_orient J).tail ⟨e, he⟩ : α ⊕ ℕ) y :=
    hhead ▸ (subA_orient J).isLink ⟨e, he⟩
  have hxy : (subA J).IsLink e x y := ((subA_le J).isLink_iff he).mpr (specDir_link J hs)
  exact ⟨hlink.left_unique hxy, hhead⟩

private lemma followsOrientation_of_length_eq_zero {γ δ : Type*} {G : Graph γ δ}
    {o : G.Orientation} {x y : γ} {p : G.Walk x y} (hp : p.length = 0) :
    p.FollowsOrientation o := by
  cases p with
  | nil => exact Graph.Walk.followsOrientation_nil _
  | cons _ _ _ => simp [Graph.Walk.length_cons] at hp

theorem subA_orient_tree_red (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J))
    (hne : u ≠ J.root) (hred : isRedLabel J (branchRoot J u)) :
    ((rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J)
      (subA_rootedTreeWalk_edges_subset J hu)).FollowsOrientation (subA_orient J) := by
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 :=
      ((J.connected.reachable J.root_mem ((subA_le J).vertexSet_mono hu)).dist_eq_zero_iff.mp
        hd).symm
    exact (hne h0).elim
  | succ m ih =>
    have htw := rootedTreeWalk_parent J ((subA_le J).vertexSet_mono hu) hne
    have hlink := rootedParent_link J ((subA_le J).vertexSet_mono hu) hne
    have hedge := subA_rootedTreeWalk_edges_subset J hu
    have hedge_p : ∀ e ∈ (rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).edges,
        e ∈ E(subA J) := fun e he ↦
      hedge e (by rw [htw, Graph.Walk.edges_append, List.mem_append]; exact Or.inl he)
    have hedge_e : ∀ e ∈ hlink.1.toWalk.edges, e ∈ E(subA J) := fun e he ↦
      hedge e (by rw [htw, Graph.Walk.edges_append, List.mem_append]; exact Or.inr he)
    have hsplit :
        (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J) hedge =
        ((rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).transfer (subA_le J)
          hedge_p).append (hlink.1.toWalk.transfer (subA_le J) hedge_e) := by
      calc (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J) hedge
          = ((rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).append
              hlink.1.toWalk).transfer (subA_le J)
              (fun e he ↦ hedge e (by rw [htw]; exact he)) :=
            Graph.Walk.transfer_congr (subA_le J) _ _ htw
        _ = _ := Graph.Walk.transfer_append (subA_le J) _ _ _
    rw [hsplit, Graph.Walk.followsOrientation_append]; refine ⟨?_, ?_⟩
    · by_cases hp0 : rootedParent J u = J.root
      · have hp' := rootedTreeWalk_congr_right J hlink.1.left_mem J.root_mem hp0
        rw [rootedTreeWalk_root] at hp'
        refine followsOrientation_of_length_eq_zero ?_
        rw [Graph.Walk.length_transfer, hp', Graph.Walk.length_copy, Graph.Walk.length_nil]
      · have hpA : rootedParent J u ∈ V(subA J) := mem_subA_of_mem_rootedTreeWalk J hu (by
          rw [htw, Graph.Walk.support_append]
          simp [(rootedTreeWalk J (rootedParent J u) _).end_mem_support])
        have hih := ih hpA hp0
          ((branchRoot_parent J ((subA_le J).vertexSet_mono hu) hne hp0).symm ▸ hred) (by omega)
        convert hih
    · rw [Graph.IsLink.transfer_toWalk, Graph.IsLink.followsOrientation_toWalk_iff]
      exact subA_orient_of_specDir J _ (Or.inl ⟨hlink.1, hne, rfl, rfl, hred⟩)

theorem subA_orient_tree_blue (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(subA J))
    (hne : u ≠ J.root) (hblue : isBlueLabel J (branchRoot J u)) :
    (((rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J)
      (subA_rootedTreeWalk_edges_subset J hu)).reverse).FollowsOrientation (subA_orient J) := by
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 :=
      ((J.connected.reachable J.root_mem ((subA_le J).vertexSet_mono hu)).dist_eq_zero_iff.mp
        hd).symm
    exact (hne h0).elim
  | succ m ih =>
    have htw := rootedTreeWalk_parent J ((subA_le J).vertexSet_mono hu) hne
    have hlink := rootedParent_link J ((subA_le J).vertexSet_mono hu) hne
    have hedge := subA_rootedTreeWalk_edges_subset J hu
    have hedge_p : ∀ e ∈ (rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).edges,
        e ∈ E(subA J) := fun e he ↦
      hedge e (by rw [htw, Graph.Walk.edges_append, List.mem_append]; exact Or.inl he)
    have hedge_e : ∀ e ∈ hlink.1.toWalk.edges, e ∈ E(subA J) := fun e he ↦
      hedge e (by rw [htw, Graph.Walk.edges_append, List.mem_append]; exact Or.inr he)
    have hsplit :
        ((rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J)
          hedge).reverse =
        (hlink.1.toWalk.transfer (subA_le J) hedge_e).reverse.append
        ((rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).transfer (subA_le J)
          hedge_p).reverse := by
      have h1 :
          (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J) hedge =
          ((rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).transfer (subA_le J)
            hedge_p).append (hlink.1.toWalk.transfer (subA_le J) hedge_e) := by
        calc (rootedTreeWalk J u ((subA_le J).vertexSet_mono hu)).transfer (subA_le J) hedge
            = ((rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).append
                hlink.1.toWalk).transfer (subA_le J)
                (fun e he ↦ hedge e (by rw [htw]; exact he)) :=
              Graph.Walk.transfer_congr (subA_le J) _ _ htw
          _ = _ := Graph.Walk.transfer_append (subA_le J) _ _ _
      rw [h1, Graph.Walk.reverse_append]
    rw [hsplit, Graph.Walk.followsOrientation_append]; refine ⟨?_, ?_⟩
    · rw [Graph.IsLink.transfer_toWalk, Graph.IsLink.reverse_toWalk,
        Graph.IsLink.followsOrientation_toWalk_iff]
      exact subA_orient_of_specDir J _ (Or.inr (Or.inl ⟨hlink.1.symm, hne, rfl, rfl, hblue⟩))
    · by_cases hp0 : rootedParent J u = J.root
      · have hp' := rootedTreeWalk_congr_right J hlink.1.left_mem J.root_mem hp0
        rw [rootedTreeWalk_root] at hp'
        refine followsOrientation_of_length_eq_zero ?_
        rw [Graph.Walk.length_reverse, Graph.Walk.length_transfer, hp', Graph.Walk.length_copy,
          Graph.Walk.length_nil]
      · have hpA : rootedParent J u ∈ V(subA J) := mem_subA_of_mem_rootedTreeWalk J hu (by
          rw [htw, Graph.Walk.support_append]
          simp [(rootedTreeWalk J (rootedParent J u) _).end_mem_support])
        have hih := ih hpA hp0
          ((branchRoot_parent J ((subA_le J).vertexSet_mono hu) hne hp0).symm ▸ hblue) (by omega)
        convert hih

theorem subA_orient_redBlue (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} {x y : α ⊕ ℕ}
    (hrb : IsRedBlueEdge J e x y) :
    (subA_isLink_of_redBlue J hrb).toWalk.FollowsOrientation (subA_orient J) := by
  rw [Graph.IsLink.followsOrientation_toWalk_iff]
  exact subA_orient_of_specDir J _ (Or.inr (Or.inr (Or.inl hrb)))

theorem subA_orient_arms (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) :
    ((J.mainArm s hs).transfer (subA_le J) fun _ he ↦
        subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hs, Or.inl he⟩)).FollowsOrientation
        (subA_orient J) ∧
      Graph.Walk.FollowsOrientation ((J.secArm s hs).reverse.transfer (subA_le J) fun _ he ↦
        subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hs, Or.inr
          (List.mem_reverse.mp (Graph.Walk.edges_reverse (J.secArm s hs) ▸ he))⟩))
        (subA_orient J) := by
  classical
  refine ⟨?_, ?_⟩
  · have htr := subA_orient_tree_red J (armTargets_subset_subA J hs) (J.armTargets_subset hs).2
      (Or.inl ⟨s, hs, (branchRoot_armTarget J hs).symm⟩)
    have heq := Graph.Walk.transfer_congr (subA_le J)
      (fun e he ↦ subA_armEdges_subset J (J.armEdges_def.symm ▸ ⟨s, hs, Or.inl he⟩))
      (subA_rootedTreeWalk_edges_subset J (armTargets_subset_subA J hs))
      (rootedTreeWalk_armTarget J hs).symm
    rwa [heq]
  · by_cases h1 : (J.secArm s hs).length = 1
    · have hrev : ∃ (e₀ : β ⊕ ℕ) (h₀ : J.graph.IsLink e₀ s J.root),
          (J.secArm s hs).reverse = h₀.toWalk ∧ e₀ ∈ (J.secArm s hs).edges := by
        cases hw : J.secArm s hs with
        | nil => simp [hw, Graph.Walk.length_nil] at h1
        | @cons _ v _ e₀ hl q => cases q with
          | nil =>
            exact ⟨e₀, hl.symm, by
              rw [Graph.Walk.reverse_cons, Graph.Walk.reverse_nil, Graph.Walk.nil_append,
                Graph.IsLink.toWalk_eq_cons],
              by simp⟩
          | cons _ _ _ => simp [hw, Graph.Walk.length_cons] at h1
      obtain ⟨e₀, h₀, heq, hes⟩ := hrev
      have hed : ∀ e ∈ h₀.toWalk.edges, e ∈ E(subA J) := fun e he ↦
        subA_armEdges_subset J ((mem_armEdges_iff J).mpr
          ⟨s, hs, Or.inr (List.mem_reverse.mp (Graph.Walk.edges_reverse _ ▸ (heq ▸ he)))⟩)
      rw [Graph.Walk.transfer_congr (subA_le J) _ hed heq,
        Graph.IsLink.transfer_toWalk, Graph.IsLink.followsOrientation_toWalk_iff]
      exact subA_orient_of_specDir J _ (Or.inr (Or.inr (Or.inr ⟨s, hs, h1, rfl, rfl, hes⟩)))
    · have h2 : 2 ≤ (J.secArm s hs).length := by have := J.secArm_length_pos hs; omega
      have hpen := arm_penult_is_interior J hs (Or.inr rfl) h2
      have hrb := secArm_penult_redBlue J hs h2
      set sp := walkSplitLast (J.secArm s hs) (by omega); dsimp only at hpen hrb
      have hsp_rev :
          (J.secArm s hs).reverse = sp.1.link.symm.toWalk.append sp.1.pref.reverse := by
        rw [← sp.1.link.reverse_toWalk, ← Graph.Walk.reverse_append, ← sp.2]
      have hed' :
          ∀ e ∈ (sp.1.link.symm.toWalk.append sp.1.pref.reverse).edges, e ∈ E(subA J) := by
        intro e he; rw [← hsp_rev, Graph.Walk.edges_reverse, List.mem_reverse] at he
        exact subA_armEdges_subset J ((mem_armEdges_iff J).mpr ⟨s, hs, Or.inr he⟩)
      have hpenA : sp.1.penult ∈ V(subA J) := armInteriors_subset_subA J
        ((mem_armInteriors_iff J).mpr ⟨s, hs, Or.inr hpen.1, hpen.2.1, hpen.2.2⟩)
      have hpref_tw : sp.1.pref = rootedTreeWalk J sp.1.penult hrb.2.2.1.1 := by
        rw [rootedTreeWalk_armInterior J hs (Or.inr rfl) hpen.1 hpen.2.2 hrb.2.2.1.1]
        have hsp := sp.2; convert (takeUntil_append_left (hsp ▸ J.secArm_isPath s hs)).symm
      rw [Graph.Walk.transfer_congr (subA_le J) _ hed' hsp_rev, Graph.Walk.transfer_append,
        Graph.Walk.followsOrientation_append]
      refine ⟨?_, ?_⟩
      · rw [Graph.IsLink.transfer_toWalk, Graph.IsLink.followsOrientation_toWalk_iff]
        exact subA_orient_of_specDir J _ (Or.inr (Or.inr (Or.inl hrb)))
      · have hblue := subA_orient_tree_blue J hpenA hpen.2.1 hrb.2.2.2.2
        have heq := Graph.Walk.transfer_congr (subA_le J)
          (fun e he ↦ hed' e (by
            simp only [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, Graph.Walk.edges_reverse,
              List.cons_append, List.nil_append, List.mem_cons, List.mem_reverse]
            exact Or.inr (by simpa using he)))
          (by simpa [Graph.Walk.edges_reverse] using subA_rootedTreeWalk_edges_subset J hpenA)
          (congrArg Graph.Walk.reverse hpref_tw)
        rw [heq, ← Graph.Walk.reverse_transfer (subA_le J)]
        exact hblue

theorem subA_orient_isStronglyConnected (J : ArmedRootedGraph α β) :
    @Quiver.IsStronglyConnected V(subA J) ⟨(subA_orient J).Hom⟩ := by
  classical
  rw [Quiver.isStronglyConnected_iff]
  have hroot : ∀ u (hu : u ∈ V(subA J)),
      (∃ p : (subA J).Walk J.root u, p.FollowsOrientation (subA_orient J)) ∧
      (∃ q : (subA J).Walk u J.root, q.FollowsOrientation (subA_orient J)) := by
    intro u hu
    rcases hu with rfl | ⟨e₀, x, y, hx, hy, hrb, hux | huy⟩ | ⟨s, hs, _, rfl⟩
    · exact ⟨⟨.nil, Graph.Walk.followsOrientation_nil _⟩,
        ⟨.nil, Graph.Walk.followsOrientation_nil _⟩⟩
    · have hl := subA_isLink_of_redBlue J hrb
      let px := (rootedTreeWalk J x hx).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hl.left_mem)
      let py := (rootedTreeWalk J y hy).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hl.right_mem)
      have hux' : u ∈ px.support := by simpa [px, Graph.Walk.support_transfer] using hux
      have hsplit : px = (px.takeUntil u hux').append (px.dropUntil u hux') :=
        (px.takeUntil_append_dropUntil hux').symm
      have hpx := subA_orient_tree_red J hl.left_mem hrb.2.1.2 hrb.2.2.2.1
      have hpx_s : (px.takeUntil u hux').FollowsOrientation (subA_orient J) ∧
          (px.dropUntil u hux').FollowsOrientation (subA_orient J) := by
        rwa [← Graph.Walk.followsOrientation_append, ← hsplit]
      have hpy := subA_orient_tree_blue J hl.right_mem hrb.2.2.1.2 hrb.2.2.2.2
      have hrb_fo := subA_orient_redBlue J hrb
      exact ⟨⟨px.takeUntil u hux', hpx_s.1⟩,
        ⟨(px.dropUntil u hux').append (hl.toWalk.append py.reverse),
          (Graph.Walk.followsOrientation_append ..).mpr
            ⟨hpx_s.2, (Graph.Walk.followsOrientation_append ..).mpr ⟨hrb_fo, hpy⟩⟩⟩⟩
    · have hl := subA_isLink_of_redBlue J hrb
      let px := (rootedTreeWalk J x hx).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hl.left_mem)
      let py := (rootedTreeWalk J y hy).transfer (subA_le J)
        (subA_rootedTreeWalk_edges_subset J hl.right_mem)
      have huy' : u ∈ py.support := by simpa [py, Graph.Walk.support_transfer] using huy
      have hrev_eq :
          py.reverse = (py.dropUntil u huy').reverse.append (py.takeUntil u huy').reverse := by
        rw [← Graph.Walk.reverse_append, py.takeUntil_append_dropUntil huy']
      have hpy := subA_orient_tree_blue J hl.right_mem hrb.2.2.1.2 hrb.2.2.2.2
      have hpy_s : (py.dropUntil u huy').reverse.FollowsOrientation (subA_orient J) ∧
          (py.takeUntil u huy').reverse.FollowsOrientation (subA_orient J) := by
        rwa [← Graph.Walk.followsOrientation_append, ← hrev_eq]
      have hpx := subA_orient_tree_red J hl.left_mem hrb.2.1.2 hrb.2.2.2.1
      have hrb_fo := subA_orient_redBlue J hrb
      exact ⟨⟨px.append (hl.toWalk.append (py.dropUntil u huy').reverse),
          (Graph.Walk.followsOrientation_append ..).mpr
            ⟨hpx, (Graph.Walk.followsOrientation_append ..).mpr ⟨hrb_fo, hpy_s.1⟩⟩⟩,
        ⟨(py.takeUntil u huy').reverse, hpy_s.2⟩⟩
    · exact ⟨⟨_, (subA_orient_arms J hs).1⟩, ⟨_, (subA_orient_arms J hs).2⟩⟩
  intro a b
  obtain ⟨⟨_, hpa⟩, ⟨_, hqa⟩⟩ := hroot a.1 a.2
  obtain ⟨⟨_, hpb⟩, ⟨_, hqb⟩⟩ := hroot b.1 b.2
  exact (Graph.Orientation.nonempty_arrowWalk_iff (subA_orient J) a b).mpr
    ⟨_, (Graph.Walk.followsOrientation_append ..).mpr ⟨hqa, hpb⟩⟩

end SubgraphAAndOrientation

end Papers.arxiv_2610_09648
