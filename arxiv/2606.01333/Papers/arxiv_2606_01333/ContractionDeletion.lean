module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Gold, "Adversarial Configurations for
   the ReCom Transition Function", arXiv:2606.01333, https://arxiv.org/abs/2606.01333. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_01333/README.md.
-/

public import Papers.arxiv_2606_01333.EffectiveResistance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Contraction-Deletion, Algorithm 1, and Disjoint-Pairs UST Bound

This module develops edge deletion (`deleteEdge`), edge contraction (`contractEdge`), exact
spanning-tree bijections (`deleteEdgeSpanningTreeEquiv`, `contractEdgeSpanningTreeEquiv`),
Algorithm 1 (`ustResistanceSampler`, `alg:ust-resistance`) together with its order-invariance
theorem (`ustResistanceSampler_eq_uniform`), and the contraction-deletion induction
(`card_spanningTrees_no_disjoint_pair_le`) used to prove Lemma 6 (`lem:few-rungs-rare`) in
`arXiv:2606.01333`.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2606_01333

section ContractionDeletion

variable {V E : Type*}

/-- Deleting edge `e₀` from the multigraph `ends : E → Sym2 V`. -/
def deleteEdge (ends : E → Sym2 V) (e₀ : E) : {e : E // e ≠ e₀} → Sym2 V :=
  fun e => ends e.1

/-- Quotient map on vertices merging `v` into `u` (when `u ≠ v`). -/
def mergeVertex [DecidableEq V] (u v : V) (huv : u ≠ v) (x : V) : {y : V // y ≠ v} :=
  if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩

theorem mergeVertex_eq_self [DecidableEq V] {u v : V} (huv : u ≠ v) {x : V} (hx : x ≠ v) :
    (mergeVertex u v huv x).1 = x := by
  simp [mergeVertex, hx]

theorem mergeVertex_eq_target [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (mergeVertex u v huv v).1 = u := by
  simp [mergeVertex]

/-- Contracting a non-loop edge `e₀` with endpoints `u ≠ v` in the multigraph `ends : E → Sym2 V`.
-/
def contractEdge [DecidableEq V] (ends : E → Sym2 V) (e₀ : E) (u v : V) (huv : u ≠ v) :
    {e : E // e ≠ e₀} → Sym2 {y : V // y ≠ v} :=
  fun e => (ends e.1).map (mergeVertex u v huv)

/-- Spanning trees of `deleteEdge ends e₀` biject with spanning trees of `ends` not containing
`e₀`. -/
noncomputable def deleteEdgeSpanningTreeEquiv [Fintype V] [DecidableEq E]
    (ends : E → Sym2 V) (e₀ : E) :
    {F' : Finset {e : E // e ≠ e₀} // IsMultigraphSpanningTree (deleteEdge ends e₀) F'} ≃
      {F : Finset E // IsMultigraphSpanningTree ends F ∧ e₀ ∉ F} :=
  { toFun := fun F' =>
      let F : Finset E := F'.1.map ⟨Subtype.val, Subtype.val_injective⟩
      have himg : ends '' (F : Set E) = deleteEdge ends e₀ '' (F'.1 : Set {e : E // e ≠ e₀}) := by
        ext s
        simp [F, deleteEdge]
      have hF' := isMultigraphSpanningTree_iff.mp F'.2
      ⟨F, isMultigraphSpanningTree_iff.mpr ⟨by rw [himg]; exact hF'.1, by simpa [F] using hF'.2⟩,
        by simp [F]⟩
    invFun := fun F =>
      let F' : Finset {e : E // e ≠ e₀} := F.1.subtype (· ≠ e₀)
      have himg : deleteEdge ends e₀ '' (F' : Set {e : E // e ≠ e₀}) = ends '' (F.1 : Set E) := by
        ext s
        constructor
        · rintro ⟨e, he, rfl⟩
          exact ⟨e.1, (Finset.mem_subtype.mp he), rfl⟩
        · rintro ⟨e, he, rfl⟩
          have hne : e ≠ e₀ := fun h => F.2.2 (h ▸ he)
          exact ⟨⟨e, hne⟩, Finset.mem_subtype.mpr he, rfl⟩
      have hcard : F'.card = F.1.card := by
        refine Finset.card_bij (fun e _ => e.1) (fun _ he => Finset.mem_subtype.mp he)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, fun h => F.2.2 (h ▸ he)⟩, Finset.mem_subtype.mpr he, rfl⟩)
      have hF := isMultigraphSpanningTree_iff.mp F.2.1
      ⟨F', isMultigraphSpanningTree_iff.mpr ⟨by rw [himg]; exact hF.1, by rw [hcard]; exact hF.2⟩⟩
    left_inv := fun F' => by
      apply Subtype.ext
      ext e
      simp
    right_inv := fun F => by
      apply Subtype.ext
      ext e
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro he; exact ⟨⟨e, fun h => F.2.2 (h ▸ he)⟩, he, rfl⟩ }

/-- Spanning trees of `contractEdge ends e₀ u v huv` biject with spanning trees of `ends`
containing `e₀`. -/
noncomputable def contractEdgeSpanningTreeEquiv [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) {e₀ : E} {u v : V} (he₀ : ends e₀ = s(u, v)) (huv : u ≠ v) :
    {F' : Finset {e : E // e ≠ e₀} //
        IsMultigraphSpanningTree (contractEdge ends e₀ u v huv) F'} ≃
      {F : Finset E // IsMultigraphSpanningTree ends F ∧ e₀ ∈ F} := by
  have hcardV : Fintype.card {y : V // y ≠ v} + 1 = Fintype.card V := by
    rw [← Fintype.card_congr (Equiv.optionSubtypeNe v), Fintype.card_option]
  refine
    { toFun := fun F' =>
        let F : Finset E := insert e₀ (F'.1.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hF' := isMultigraphSpanningTree_iff.mp F'.2
        have he₀_notMem : e₀ ∉ F'.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
        have hFcard : F.card + 1 = Fintype.card V := by
          have := hF'.2
          rw [Finset.card_insert_of_notMem he₀_notMem, Finset.card_map]
          omega
        have hTconn : (SimpleGraph.fromEdgeSet (ends '' (F : Set E))).Connected := by
          set T := SimpleGraph.fromEdgeSet (ends '' (F : Set E))
          set T' := SimpleGraph.fromEdgeSet
            (contractEdge ends e₀ u v huv '' (F'.1 : Set {e : E // e ≠ e₀}))
          have huv_adj : T.Adj u v := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨⟨e₀, Finset.mem_insert_self e₀ _, he₀⟩, huv⟩
          have hreach_merge : ∀ x : V, T.Reachable x (mergeVertex u v huv x).1 := by
            intro x
            by_cases hx : x = v
            · subst hx; rw [mergeVertex_eq_target]; exact huv_adj.symm.reachable
            · rw [mergeVertex_eq_self huv hx]
          have hlift : ∀ {x y : {z : V // z ≠ v}}, T'.Adj x y → T.Reachable x.1 y.1 := by
            intro x y hxy
            rw [SimpleGraph.fromEdgeSet_adj] at hxy
            rcases hxy.1 with ⟨e, he, hmap⟩
            obtain ⟨a, b, hab⟩ : ∃ a b, ends e.1 = s(a, b) := by
              obtain ⟨a, b⟩ := ends e.1; exact ⟨a, b, rfl⟩
            have hab_reach : T.Reachable a b := by
              by_cases hneq : a = b
              · subst hneq; exact SimpleGraph.Reachable.refl a
              · refine SimpleGraph.Adj.reachable ?_
                rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨⟨e.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, he, rfl⟩), hab⟩,
                  hneq⟩
            have hmap' : s(mergeVertex u v huv a, mergeVertex u v huv b) = s(x, y) := by
              simpa [contractEdge, hab] using hmap
            rcases Sym2.eq_iff.mp hmap' with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have h1 := hreach_merge a
              have h2 := hreach_merge b
              rw [ha] at h1; rw [hb] at h2
              exact h1.symm.trans (hab_reach.trans h2)
            · have h1 := hreach_merge a
              have h2 := hreach_merge b
              rw [ha] at h1; rw [hb] at h2
              exact h2.symm.trans (hab_reach.symm.trans h1)
          have hlift_reach :
              ∀ {x y : {z : V // z ≠ v}}, T'.Reachable x y → T.Reachable x.1 y.1 := by
            intro x y h
            rw [SimpleGraph.reachable_iff_reflTransGen] at h
            induction h with
            | refl => exact SimpleGraph.Reachable.refl _
            | tail _ hbc ih => exact ih.trans (hlift hbc)
          have : Nonempty V := ⟨u⟩
          exact SimpleGraph.Connected.mk fun x y =>
            (hreach_merge x).trans
              ((hlift_reach (hF'.1.connected (mergeVertex u v huv x) (mergeVertex u v huv y))).trans
                (hreach_merge y).symm)
        ⟨F, isMultigraphSpanningTree_iff_connected.mpr ⟨hTconn, hFcard⟩,
          Finset.mem_insert_self e₀ _⟩
      invFun := fun F =>
        let F' : Finset {e : E // e ≠ e₀} := (F.1.erase e₀).subtype (· ≠ e₀)
        have hF := isMultigraphSpanningTree_iff.mp F.2.1
        have hF'card : F'.card + 1 = Fintype.card {y : V // y ≠ v} := by
          have h1 : F'.card = (F.1.erase e₀).card := by
            refine Finset.card_bij (fun e _ => e.1) (fun _ he => Finset.mem_subtype.mp he)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun e he => ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_subtype.mpr he, rfl⟩)
          have h2 : (F.1.erase e₀).card + 1 = F.1.card := Finset.card_erase_add_one F.2.2
          have h3 := hF.2
          omega
        have hT'conn :
            (SimpleGraph.fromEdgeSet
              (contractEdge ends e₀ u v huv '' (F' : Set {e : E // e ≠ e₀}))).Connected := by
          set T := SimpleGraph.fromEdgeSet (ends '' (F.1 : Set E))
          set T' := SimpleGraph.fromEdgeSet
            (contractEdge ends e₀ u v huv '' (F' : Set {e : E // e ≠ e₀}))
          have hproj : ∀ {x y : V}, T.Adj x y →
              T'.Reachable (mergeVertex u v huv x) (mergeVertex u v huv y) := by
            intro x y hxy
            by_cases hmeq : mergeVertex u v huv x = mergeVertex u v huv y
            · rw [hmeq]
            · rw [SimpleGraph.fromEdgeSet_adj] at hxy
              rcases hxy.1 with ⟨e, he, hxye⟩
              have hee₀ : e ≠ e₀ := by
                intro h
                subst h
                have hpair := he₀.symm.trans hxye
                rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hmeq (Subtype.ext (by simp [mergeVertex, huv]))
                · exact hmeq (Subtype.ext (by simp [mergeVertex, huv]))
              refine SimpleGraph.Adj.reachable ?_
              rw [SimpleGraph.fromEdgeSet_adj]
              refine ⟨⟨⟨e, hee₀⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hee₀, he⟩), ?_⟩,
                hmeq⟩
              simp [contractEdge, hxye]
          have hproj_reach : ∀ {x y : V}, T.Reachable x y →
              T'.Reachable (mergeVertex u v huv x) (mergeVertex u v huv y) := by
            intro x y h
            rw [SimpleGraph.reachable_iff_reflTransGen] at h
            induction h with
            | refl => exact SimpleGraph.Reachable.refl _
            | tail _ hbc ih => exact ih.trans (hproj hbc)
          have : Nonempty {y : V // y ≠ v} := ⟨⟨u, huv⟩⟩
          refine SimpleGraph.Connected.mk fun x y => ?_
          have hx : mergeVertex u v huv x.1 = x := Subtype.ext (mergeVertex_eq_self huv x.2)
          have hy : mergeVertex u v huv y.1 = y := Subtype.ext (mergeVertex_eq_self huv y.2)
          rw [← hx, ← hy]
          exact hproj_reach (hF.1.connected x.1 y.1)
        ⟨F', isMultigraphSpanningTree_iff_connected.mpr ⟨hT'conn, hF'card⟩⟩
      left_inv := fun F' => by
        apply Subtype.ext
        ext e
        simp
      right_inv := fun F => by
        apply Subtype.ext
        ext e
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨x, ⟨_, hx⟩, rfl⟩)
          · exact F.2.2
          · exact hx
        · intro he
          by_cases h : e = e₀
          · exact Or.inl h
          · exact Or.inr ⟨⟨e, h⟩, ⟨h, he⟩, rfl⟩ }

theorem card_spanningTrees_deleteEdge [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (e₀ : E) :
    #(multigraphSpanningTrees (deleteEdge ends e₀)) =
      #((multigraphSpanningTrees ends).filter fun F => e₀ ∉ F) := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight fun F => mem_multigraphSpanningTrees).trans
      ((deleteEdgeSpanningTreeEquiv ends e₀).trans
        (Equiv.subtypeEquivRight fun F => by
          simp only [Finset.mem_filter, mem_multigraphSpanningTrees])))

theorem card_spanningTrees_contractEdge [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {e₀ : E} {u v : V} (he₀ : ends e₀ = s(u, v)) (huv : u ≠ v) :
    #(multigraphSpanningTrees (contractEdge ends e₀ u v huv)) =
      #((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight fun F => mem_multigraphSpanningTrees).trans
      ((contractEdgeSpanningTreeEquiv ends he₀ huv).trans
        (Equiv.subtypeEquivRight fun F => by
          simp only [Finset.mem_filter, mem_multigraphSpanningTrees])))

theorem connected_contractEdge [DecidableEq V] {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) {e₀ : E} {u v : V}
    (he₀ : ends e₀ = s(u, v)) (huv : u ≠ v) :
    (Cslib.Multigraph.toSimpleGraph (contractEdge ends e₀ u v huv)).Connected := by
  have : Nonempty {y : V // y ≠ v} := ⟨⟨u, huv⟩⟩
  have hproj : ∀ {a b : V}, (Cslib.Multigraph.toSimpleGraph ends).Adj a b →
      (Cslib.Multigraph.toSimpleGraph (contractEdge ends e₀ u v huv)).Reachable
        (mergeVertex u v huv a) (mergeVertex u v huv b) := by
    intro a b hab
    by_cases hmeq : mergeVertex u v huv a = mergeVertex u v huv b
    · rw [hmeq]
    · rw [Cslib.Multigraph.toSimpleGraph_adj] at hab
      rcases hab with ⟨_, e, he⟩
      have hee₀ : e ≠ e₀ := by
        intro h
        subst h
        have hpair := he₀.symm.trans he
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmeq (Subtype.ext (by simp [mergeVertex, huv]))
        · exact hmeq (Subtype.ext (by simp [mergeVertex, huv]))
      refine SimpleGraph.Adj.reachable ?_
      rw [Cslib.Multigraph.toSimpleGraph_adj]
      exact ⟨hmeq, ⟨e, hee₀⟩, by simp [contractEdge, he]⟩
  have hproj_reach : ∀ {a b : V}, (Cslib.Multigraph.toSimpleGraph ends).Reachable a b →
      (Cslib.Multigraph.toSimpleGraph (contractEdge ends e₀ u v huv)).Reachable
        (mergeVertex u v huv a) (mergeVertex u v huv b) := by
    intro a b h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (hproj hbc)
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hx : mergeVertex u v huv x.1 = x := Subtype.ext (mergeVertex_eq_self huv x.2)
  have hy : mergeVertex u v huv y.1 = y := Subtype.ext (mergeVertex_eq_self huv y.2)
  rw [← hx, ← hy]
  exact hproj_reach (hconn.preconnected x.1 y.1)

/-- Deleting an edge cannot increase any vertex's non-loop degree. -/
theorem multigraphDeg_deleteEdge_le [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (e₀ : E) (x : V) :
    multigraphDeg (deleteEdge ends e₀) x ≤ multigraphDeg ends x := by
  classical
  rw [multigraphDeg_eq_card_filter, multigraphDeg_eq_card_filter]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro e he
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he

/-- Contracting an edge `{u, v}` preserves the exact non-loop degree of every vertex `x ∉ {u, v}`.
-/
theorem multigraphDeg_contractEdge_eq [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {e₀ : E} {u v : V}
    (he₀ : ends e₀ = s(u, v)) (huv : u ≠ v) {x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    multigraphDeg (contractEdge ends e₀ u v huv) ⟨x, hxv⟩ = multigraphDeg ends x := by
  classical
  have hpre : ∀ y : V, mergeVertex u v huv y = ⟨x, hxv⟩ ↔ y = x := by
    intro y
    by_cases hyv : y = v
    · subst hyv
      simp [mergeVertex, hxu.symm, hxv.symm]
    · simp [mergeVertex, hyv]
  rw [multigraphDeg_eq_card_filter, multigraphDeg_eq_card_filter]
  refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    dsimp only [contractEdge] at he
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e.1 = s(a, b) := by
      obtain ⟨a, b⟩ := ends e.1; exact ⟨a, b, rfl⟩
    rw [hab] at he ⊢
    have hmap : Sym2.map (mergeVertex u v huv) s(a, b) =
        s(mergeVertex u v huv a, mergeVertex u v huv b) := rfl
    rw [hmap, Sym2.mem_iff, Sym2.mk_isDiag_iff] at he
    rw [Sym2.mem_iff, Sym2.mk_isDiag_iff]
    constructor
    · rcases he.1 with h | h
      · exact Or.inl ((hpre a).mp h.symm).symm
      · exact Or.inr ((hpre b).mp h.symm).symm
    · intro hEq
      exact he.2 (congr_arg (mergeVertex u v huv) hEq)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hee₀ : e ≠ e₀ := by
      intro h
      subst h
      rw [he₀, Sym2.mem_iff] at he
      rcases he.1 with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
    refine ⟨⟨e, hee₀⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [contractEdge]
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := by
      obtain ⟨a, b⟩ := ends e; exact ⟨a, b, rfl⟩
    rw [hab, Sym2.mem_iff, Sym2.mk_isDiag_iff] at he
    rw [hab]
    have hmap : Sym2.map (mergeVertex u v huv) s(a, b) =
        s(mergeVertex u v huv a, mergeVertex u v huv b) := rfl
    rw [hmap, Sym2.mem_iff, Sym2.mk_isDiag_iff]
    constructor
    · rcases he.1 with rfl | rfl
      · exact Or.inl ((hpre x).mpr rfl).symm
      · exact Or.inr ((hpre x).mpr rfl).symm
    · intro hEq
      rcases he.1 with rfl | rfl
      · have hb : b = x := (hpre b).mp (hEq.symm.trans ((hpre x).mpr rfl))
        exact he.2 hb.symm
      · have ha : a = x := (hpre a).mp (hEq.trans ((hpre x).mpr rfl))
        exact he.2 ha

/-- Spanning-tree contraction-deletion identity: for any edge `e₀`, the spanning trees of `ends`
partition into those containing `e₀` and those excluding `e₀`. -/
theorem card_spanningTrees_eq_mem_add_notMem [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (e₀ : E) :
    #(multigraphSpanningTrees ends) =
      #((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) +
        #((multigraphSpanningTrees ends).filter fun F => e₀ ∉ F) := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext F
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro F h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

end ContractionDeletion

section AlgorithmUST

/-- **Algorithm 1 (`alg:ust-resistance`, Procaccia–Tucker-Foltz 2022)**: recursively sample a
spanning tree of a connected finite multigraph `ends : E → Sym2 V` by processing edges in any
given list `order`, contracting each edge `e` with probability equal to its effective resistance
`R_e` and deleting it otherwise. -/
noncomputable def ustResistanceSampler :
    ∀ (n : ℕ) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V),
      (Cslib.Multigraph.toSimpleGraph ends).Connected →
      (order : List E) → order.length = n → order.Nodup → (∀ e : E, e ∈ order) →
      PMF (Finset E)
  | 0, _, _, _, _, _, _, _, _, [], _, _, _ => PMF.pure ∅
  | n + 1, V, E, _, _, _, _, ends, hconn, e₀ :: rest, hlen, hnodup, hmem => by
      classical
      exact
        let rest' : List {e : E // e ≠ e₀} :=
        rest.attach.map fun x =>
          ⟨x.1, fun h => (List.nodup_cons.mp hnodup).1 (h ▸ x.2)⟩
      have hlen' : rest'.length = n := by
        simp only [rest', List.length_map, List.length_attach]
        simpa using hlen
      have hnodup' : rest'.Nodup := by
        refine List.Nodup.map ?_ (List.nodup_attach.mpr (List.nodup_cons.mp hnodup).2)
        intro x y h
        exact Subtype.ext (by simpa using congr_arg Subtype.val h)
      have hmem' : ∀ e : {e : E // e ≠ e₀}, e ∈ rest' := by
        intro e
        have he_rest : e.1 ∈ rest := by
          rcases List.mem_cons.mp (hmem e.1) with hEq | hRest
          · exact absurd hEq e.2
          · exact hRest
        exact List.mem_map.mpr ⟨⟨e.1, he_rest⟩, List.mem_attach _ _, rfl⟩
      if hdiag : (ends e₀).IsDiag then
        have hconn_del : (Cslib.Multigraph.toSimpleGraph (deleteEdge ends e₀)).Connected := by
          have hsub : Cslib.Multigraph.toSimpleGraph (deleteEdge ends e₀) =
              Cslib.Multigraph.toSimpleGraph ends := by
            ext x y
            simp only [Cslib.Multigraph.toSimpleGraph_adj, deleteEdge]
            constructor
            · rintro ⟨hxy, ⟨e, _⟩, he⟩; exact ⟨hxy, e, he⟩
            · rintro ⟨hxy, e, he⟩
              have hee₀ : e ≠ e₀ := fun h => by
                subst h
                rw [he, Sym2.mk_isDiag_iff] at hdiag
                exact hxy hdiag
              exact ⟨hxy, ⟨e, hee₀⟩, he⟩
          rw [hsub]; exact hconn
        (ustResistanceSampler n (deleteEdge ends e₀) hconn_del rest' hlen' hnodup' hmem').map
          (fun F' => F'.map ⟨Subtype.val, Subtype.val_injective⟩)
      else
        let a : V := (ends e₀).out.1
        let b : V := (ends e₀).out.2
        have he₀ : ends e₀ = s(a, b) := (Sym2.mk_fst_out_snd_out (ends e₀)).symm
        have hab : a ≠ b := by
          intro h
          apply hdiag
          rw [he₀, Sym2.mk_isDiag_iff]
          exact h
        let r : ℝ := effectiveResistance ends a b
        have hr1 : r ≤ 1 := by
          rw [show r = effectiveResistance ends a b from rfl,
            effectiveResistance_eq_prob_mem_ust hconn he₀ hab]
          have hle : (uniformSpanningTreePMF hconn).toOuterMeasure {F | e₀ ∈ F} ≤ 1 := by
            calc (uniformSpanningTreePMF hconn).toOuterMeasure {F | e₀ ∈ F}
                ≤ (uniformSpanningTreePMF hconn).toOuterMeasure Set.univ :=
                  (uniformSpanningTreePMF hconn).toOuterMeasure.mono (Set.subset_univ _)
              _ = 1 := by
                rw [PMF.toOuterMeasure_apply]
                simpa only [Set.indicator_univ] using (uniformSpanningTreePMF hconn).tsum_coe
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
        let p : NNReal := Real.toNNReal r
        have hp1 : p ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hr1)
        let hconn_con :
            (Cslib.Multigraph.toSimpleGraph (contractEdge ends e₀ a b hab)).Connected :=
          connected_contractEdge hconn he₀ hab
        let conPMF : PMF (Finset E) :=
          (ustResistanceSampler n (contractEdge ends e₀ a b hab) hconn_con rest' hlen'
              hnodup' hmem').map
            (fun F' => insert e₀ (F'.map ⟨Subtype.val, Subtype.val_injective⟩))
        let delPMF : PMF (Finset E) :=
          if hconn_del : (Cslib.Multigraph.toSimpleGraph (deleteEdge ends e₀)).Connected then
            (ustResistanceSampler n (deleteEdge ends e₀) hconn_del rest' hlen' hnodup' hmem').map
              (fun F' => F'.map ⟨Subtype.val, Subtype.val_injective⟩)
          else
            PMF.pure ∅
        (coinPMF p hp1).bind fun b => if b then conPMF else delPMF

/-- **Correctness & order-invariance of Algorithm 1 (`alg:ust-resistance`)**: regardless of the
edge-processing order `order`, `ustResistanceSampler` outputs the exact uniform spanning tree
distribution on `ends : E → Sym2 V`. -/
theorem ustResistanceSampler_eq_uniform :
    ∀ (n : ℕ) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V)
      (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected)
      (order : List E) (hlen : order.length = n) (hnodup : order.Nodup)
      (hmem : ∀ e : E, e ∈ order),
      ustResistanceSampler n ends hconn order hlen hnodup hmem =
        uniformSpanningTreePMF hconn
  | 0, V, E, _, _, _, _, ends, hconn, [], hlen, hnodup, hmem => by
      classical
      have hEempty : IsEmpty E := ⟨fun e => by simpa using hmem e⟩
      have htrees : multigraphSpanningTrees ends = {∅} := by
        ext F
        simp only [mem_multigraphSpanningTrees, Finset.mem_singleton]
        constructor
        · intro _; exact Finset.eq_empty_of_isEmpty F
        · rintro rfl
          obtain ⟨F₀, hF₀⟩ := multigraphSpanningTrees_nonempty hconn
          rw [Finset.eq_empty_of_isEmpty F₀] at hF₀
          exact mem_multigraphSpanningTrees.mp hF₀
      ext F
      rw [ustResistanceSampler, uniformSpanningTreePMF_apply]
      simp [PMF.pure_apply, htrees]
  | n + 1, V, E, _, _, _, _, ends, hconn, e₀ :: rest, hlen, hnodup, hmem => by
      classical
      dsimp only [ustResistanceSampler]
      by_cases hdiag : (ends e₀).IsDiag
      · simp only [hdiag, ↓reduceDIte]
        rw [ustResistanceSampler_eq_uniform n]
        ext F
        rw [PMF.map_apply, uniformSpanningTreePMF_apply]
        have hno_mem : ∀ T ∈ multigraphSpanningTrees ends, e₀ ∉ T := fun T hT he₀ =>
          (mem_multigraphSpanningTrees.mp hT).not_isDiag_of_mem he₀ hdiag
        have hcard_eq : #(multigraphSpanningTrees (deleteEdge ends e₀)) =
            #(multigraphSpanningTrees ends) := by
          rw [card_spanningTrees_deleteEdge]
          congr 1
          rw [Finset.filter_eq_self]
          exact hno_mem
        rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
        by_cases hF : F ∈ multigraphSpanningTrees ends
        · have he₀F : e₀ ∉ F := hno_mem F hF
          let F' : Finset {e : E // e ≠ e₀} :=
            ((deleteEdgeSpanningTreeEquiv ends e₀).symm
              ⟨F, mem_multigraphSpanningTrees.mp hF, he₀F⟩).1
          have hF'mem : F' ∈ multigraphSpanningTrees (deleteEdge ends e₀) :=
            mem_multigraphSpanningTrees.mpr
              ((deleteEdgeSpanningTreeEquiv ends e₀).symm
                ⟨F, mem_multigraphSpanningTrees.mp hF, he₀F⟩).2
          have hF'map : F'.map ⟨Subtype.val, Subtype.val_injective⟩ = F :=
            congr_arg Subtype.val ((deleteEdgeSpanningTreeEquiv ends e₀).apply_symm_apply _)
          rw [Finset.sum_eq_single F']
          · simp only [hF'map, hF, ↓reduceIte, uniformSpanningTreePMF_apply, hF'mem,
              hcard_eq]
          · intro G _ hGne
            split_ifs with hEq
            · exfalso
              apply hGne
              ext e
              have h1 : e.1 ∈ G.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
                  e.1 ∈ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                rw [← hEq, hF'map]
              simpa using h1
            · rfl
          · intro h; exact absurd (Finset.mem_univ F') h
        · simp only [hF, ↓reduceIte]
          refine Finset.sum_eq_zero fun G _ => ?_
          split_ifs with hEq
          · by_cases hG : G ∈ multigraphSpanningTrees (deleteEdge ends e₀)
            · exfalso
              have hmap :=
                (deleteEdgeSpanningTreeEquiv ends e₀ ⟨G, mem_multigraphSpanningTrees.mp hG⟩).2.1
              apply hF
              rw [hEq]
              exact mem_multigraphSpanningTrees.mpr hmap
            · simp only [uniformSpanningTreePMF_apply, hG, ↓reduceIte]
          · rfl
      · simp only [hdiag, ↓reduceDIte]
        set a : V := (ends e₀).out.1
        set b : V := (ends e₀).out.2
        have he₀ : ends e₀ = s(a, b) := (Sym2.mk_fst_out_snd_out (ends e₀)).symm
        have hab : a ≠ b := fun h => hdiag (by rw [he₀, Sym2.mk_isDiag_iff]; exact h)
        set Ntot : ℕ := #(multigraphSpanningTrees ends)
        set Ncon : ℕ := #((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F)
        set Ndel : ℕ := #((multigraphSpanningTrees ends).filter fun F => e₀ ∉ F)
        have hNtot_pos : 0 < Ntot := Finset.card_pos.mpr (multigraphSpanningTrees_nonempty hconn)
        have hNsum : Ntot = Ncon + Ndel := card_spanningTrees_eq_mem_add_notMem ends e₀
        have hcard_con : #(multigraphSpanningTrees (contractEdge ends e₀ a b hab)) = Ncon :=
          card_spanningTrees_contractEdge ends he₀ hab
        have hcard_del : #(multigraphSpanningTrees (deleteEdge ends e₀)) = Ndel :=
          card_spanningTrees_deleteEdge ends e₀
        have hr_eq : effectiveResistance ends a b = (Ncon : ℝ) / (Ntot : ℝ) := by
          rw [effectiveResistance_eq_inv_apply ends hab, Matrix.inv_def, Matrix.smul_apply,
            smul_eq_mul, Ring.inverse_eq_inv',
            det_reducedLaplacian_eq_card_spanningTrees,
            adjugate_reducedLaplacian_eq_card_spanningTrees_mem he₀ hab, div_eq_inv_mul]
        have hp_coe : ENNReal.ofReal (effectiveResistance ends a b) =
            (Ncon : ENNReal) / (Ntot : ENNReal) := by
          rw [hr_eq, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hNtot_pos),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        have hq_coe : 1 - ENNReal.ofReal (effectiveResistance ends a b) =
            (Ndel : ENNReal) / (Ntot : ENNReal) := by
          rw [hp_coe]
          have hNtot_ne0 : (Ntot : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hNtot_pos.ne'
          have hNtot_neTop : (Ntot : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top Ntot
          have hadd : (Ndel : ENNReal) / (Ntot : ENNReal) +
              (Ncon : ENNReal) / (Ntot : ENNReal) = 1 := by
            rw [← ENNReal.add_div, ← Nat.cast_add, add_comm, ← hNsum,
              ENNReal.div_self hNtot_ne0 hNtot_neTop]
          have hfin : (Ncon : ENNReal) / (Ntot : ENNReal) ≠ ⊤ :=
            ENNReal.div_ne_top (ENNReal.natCast_ne_top Ncon) hNtot_ne0
          exact (ENNReal.eq_sub_of_add_eq hfin hadd).symm
        ext F
        rw [PMF.bind_apply, tsum_bool, coinPMF_apply, coinPMF_apply]
        simp only [↓reduceIte, Bool.false_eq_true]
        let p : NNReal := Real.toNNReal (effectiveResistance ends a b)
        have hp_enn : (p : ENNReal) = (Ncon : ENNReal) / (Ntot : ENNReal) := hp_coe
        have hq_enn : ((1 - p : NNReal) : ENNReal) = (Ndel : ENNReal) / (Ntot : ENNReal) := by
          rw [ENNReal.coe_sub, ENNReal.coe_one, hp_enn, ← hp_coe, hq_coe]
        change ((1 - p : NNReal) : ENNReal) * _ + (p : ENNReal) * _ = _
        rw [hq_enn, hp_enn]
        rw [ustResistanceSampler_eq_uniform n (contractEdge ends e₀ a b hab)]
        have hcon_eval :
            ((uniformSpanningTreePMF (connected_contractEdge hconn he₀ hab)).map
              (fun F' => insert e₀ (F'.map ⟨Subtype.val, Subtype.val_injective⟩))) F =
              if F ∈ multigraphSpanningTrees ends ∧ e₀ ∈ F then (Ncon : ENNReal)⁻¹ else 0 := by
          rw [PMF.map_apply,
            tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
          by_cases hF : F ∈ multigraphSpanningTrees ends ∧ e₀ ∈ F
          · simp only [hF, and_self, ↓reduceIte]
            let F' := ((contractEdgeSpanningTreeEquiv ends he₀ hab).symm
              ⟨F, mem_multigraphSpanningTrees.mp hF.1, hF.2⟩).1
            have hF'mem : F' ∈ multigraphSpanningTrees (contractEdge ends e₀ a b hab) :=
              mem_multigraphSpanningTrees.mpr
                ((contractEdgeSpanningTreeEquiv ends he₀ hab).symm
                  ⟨F, mem_multigraphSpanningTrees.mp hF.1, hF.2⟩).2
            have hF'map : insert e₀ (F'.map ⟨Subtype.val, Subtype.val_injective⟩) = F :=
              congr_arg Subtype.val
                ((contractEdgeSpanningTreeEquiv ends he₀ hab).apply_symm_apply _)
            rw [Finset.sum_eq_single F']
            · simp only [hF'map.symm, ↓reduceIte, uniformSpanningTreePMF_apply, hF'mem, hcard_con]
            · intro G _ hGne
              split_ifs with hEq
              · exfalso
                apply hGne
                ext e
                have h1 : e.1 ∈ insert e₀ (G.map ⟨Subtype.val, Subtype.val_injective⟩) ↔
                    e.1 ∈ insert e₀ (F'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
                  rw [← hEq, hF'map]
                simpa [e.2] using h1
              · rfl
            · intro h; exact absurd (Finset.mem_univ F') h
          · simp only [hF, ↓reduceIte]
            refine Finset.sum_eq_zero fun G _ => ?_
            split_ifs with hEq
            · by_cases hG : G ∈ multigraphSpanningTrees (contractEdge ends e₀ a b hab)
              · exfalso
                have hmap := (contractEdgeSpanningTreeEquiv ends he₀ hab
                  ⟨G, mem_multigraphSpanningTrees.mp hG⟩).2
                apply hF
                rw [hEq]
                exact ⟨mem_multigraphSpanningTrees.mpr hmap.1, hmap.2⟩
              · simp only [uniformSpanningTreePMF_apply, hG, ↓reduceIte]
            · rfl
        have hdel_eval :
            ∀ (rest' : List {e : E // e ≠ e₀}) (hlen' : rest'.length = n)
              (hnodup' : rest'.Nodup) (hmem' : ∀ e, e ∈ rest'),
            (Ndel : ENNReal) / (Ntot : ENNReal) *
              (if hconn_del : (Cslib.Multigraph.toSimpleGraph (deleteEdge ends e₀)).Connected then
                (ustResistanceSampler n (deleteEdge ends e₀) hconn_del rest' hlen' hnodup'
                  hmem').map (fun F' => F'.map ⟨Subtype.val, Subtype.val_injective⟩)
              else PMF.pure ∅) F =
              if F ∈ multigraphSpanningTrees ends ∧ e₀ ∉ F then (Ntot : ENNReal)⁻¹ else 0 := by
          intro rest' hlen' hnodup' hmem'
          by_cases hconn_del : (Cslib.Multigraph.toSimpleGraph (deleteEdge ends e₀)).Connected
          · simp only [hconn_del, ↓reduceDIte]
            rw [ustResistanceSampler_eq_uniform n (deleteEdge ends e₀)]
            have hNdel_pos : 0 < Ndel := by
              rw [← hcard_del]
              exact Finset.card_pos.mpr (multigraphSpanningTrees_nonempty hconn_del)
            have hdel_map :
                ((uniformSpanningTreePMF hconn_del).map
                  (fun F' => F'.map ⟨Subtype.val, Subtype.val_injective⟩)) F =
                  if F ∈ multigraphSpanningTrees ends ∧ e₀ ∉ F then (Ndel : ENNReal)⁻¹ else 0 := by
              rw [PMF.map_apply,
                tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
              by_cases hF : F ∈ multigraphSpanningTrees ends ∧ e₀ ∉ F
              · simp only [hF.1, hF.2, not_false_eq_true, and_self, ↓reduceIte]
                let F' := ((deleteEdgeSpanningTreeEquiv ends e₀).symm
                  ⟨F, mem_multigraphSpanningTrees.mp hF.1, hF.2⟩).1
                have hF'mem : F' ∈ multigraphSpanningTrees (deleteEdge ends e₀) :=
                  mem_multigraphSpanningTrees.mpr
                    ((deleteEdgeSpanningTreeEquiv ends e₀).symm
                      ⟨F, mem_multigraphSpanningTrees.mp hF.1, hF.2⟩).2
                have hF'map : F'.map ⟨Subtype.val, Subtype.val_injective⟩ = F :=
                  congr_arg Subtype.val ((deleteEdgeSpanningTreeEquiv ends e₀).apply_symm_apply _)
                rw [Finset.sum_eq_single F']
                · simp only [hF'map.symm, ↓reduceIte, uniformSpanningTreePMF_apply, hF'mem,
                    hcard_del]
                · intro G _ hGne
                  split_ifs with hEq
                  · exfalso
                    apply hGne
                    ext e
                    have h1 : e.1 ∈ G.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
                        e.1 ∈ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                      rw [← hEq, hF'map]
                    simpa using h1
                  · rfl
                · intro h; exact absurd (Finset.mem_univ F') h
              · simp only [hF, ↓reduceIte]
                refine Finset.sum_eq_zero fun G _ => ?_
                split_ifs with hEq
                · by_cases hG : G ∈ multigraphSpanningTrees (deleteEdge ends e₀)
                  · exfalso
                    have hmap := (deleteEdgeSpanningTreeEquiv ends e₀
                      ⟨G, mem_multigraphSpanningTrees.mp hG⟩).2
                    apply hF
                    rw [hEq]
                    exact ⟨mem_multigraphSpanningTrees.mpr hmap.1, hmap.2⟩
                  · simp only [uniformSpanningTreePMF_apply, hG, ↓reduceIte]
                · rfl
            rw [hdel_map]
            by_cases hF : F ∈ multigraphSpanningTrees ends ∧ e₀ ∉ F
            · simp only [hF.1, hF.2, not_false_eq_true, and_self, ↓reduceIte, div_eq_mul_inv]
              rw [mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hNdel_pos.ne')
                (ENNReal.natCast_ne_top Ndel), one_mul]
            · simp only [hF, ↓reduceIte, mul_zero]
          · simp only [hconn_del, ↓reduceDIte]
            have hNdel_zero : Ndel = 0 := by
              rw [← hcard_del, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro G hG
              apply hconn_del
              have hGt := mem_multigraphSpanningTrees.mp hG
              exact (isMultigraphSpanningTree_iff.mp hGt).1.connected.mono hGt.fromEdgeSet_le
            have hno_del : ¬(F ∈ multigraphSpanningTrees ends ∧ e₀ ∉ F) := by
              intro hF
              have hmem : F ∈ (multigraphSpanningTrees ends).filter (fun F => e₀ ∉ F) :=
                Finset.mem_filter.mpr hF
              have hpos : 0 < Ndel := Finset.card_pos.mpr ⟨F, hmem⟩
              omega
            simp only [hNdel_zero, hno_del, ↓reduceIte, Nat.cast_zero, ENNReal.zero_div, zero_mul]
        rw [hcon_eval, hdel_eval _ _ _ _]
        have hNcon_cancel : (Ncon : ENNReal) / (Ntot : ENNReal) *
            (if F ∈ multigraphSpanningTrees ends ∧ e₀ ∈ F then (Ncon : ENNReal)⁻¹ else 0) =
            if F ∈ multigraphSpanningTrees ends ∧ e₀ ∈ F then (Ntot : ENNReal)⁻¹ else 0 := by
          by_cases hF : F ∈ multigraphSpanningTrees ends ∧ e₀ ∈ F
          · have hNcon_pos : 0 < Ncon :=
              Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr hF⟩
            simp only [hF, and_self, ↓reduceIte, div_eq_mul_inv]
            rw [mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hNcon_pos.ne')
              (ENNReal.natCast_ne_top Ncon), one_mul]
          · simp only [hF, ↓reduceIte, mul_zero]
        rw [hNcon_cancel, uniformSpanningTreePMF_apply]
        by_cases hF : F ∈ multigraphSpanningTrees ends <;> by_cases he : e₀ ∈ F
        · simp only [hF, he, and_self, not_true_eq_false, and_false, ↓reduceIte, zero_add]; rfl
        · simp only [hF, he, and_false, not_false_eq_true, and_self, ↓reduceIte, add_zero]; rfl
        · simp [hF, he]
        · simp [hF, he]

end AlgorithmUST

section DisjointPairsBound

/-- **Contraction-deletion induction for disjoint pairs of degree-`≤ 3` edges** (Section 5 of
`arXiv:2606.01333`): given `k` pairs of edges `(r₁, r₁'), …, (r_k, r_k')` whose `4k` endpoints are
pairwise distinct and each have non-loop degree `≤ 3` in a connected finite multigraph `ends`, the
fraction of spanning trees containing at most one edge from every pair is at most `(8 / 9)^k`. -/
theorem card_spanningTrees_no_disjoint_pair_le :
    ∀ (k : ℕ) {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V)
      (_ : (Cslib.Multigraph.toSimpleGraph ends).Connected)
      (pairs : Fin k → (E × V × V) × (E × V × V))
      (_ : ∀ i, ends (pairs i).1.1 = s((pairs i).1.2.1, (pairs i).1.2.2) ∧
        ends (pairs i).2.1 = s((pairs i).2.2.1, (pairs i).2.2.2))
      (_ : ∀ i, multigraphDeg ends (pairs i).1.2.1 ≤ 3 ∧
        multigraphDeg ends (pairs i).2.2.1 ≤ 3)
      (_ : Function.Injective (fun p : Fin k × Fin 4 =>
        match p.2 with
        | 0 => (pairs p.1).1.2.1
        | 1 => (pairs p.1).1.2.2
        | 2 => (pairs p.1).2.2.1
        | 3 => (pairs p.1).2.2.2)),
      (#((multigraphSpanningTrees ends).filter fun F =>
          ∀ i : Fin k, ¬((pairs i).1.1 ∈ F ∧ (pairs i).2.1 ∈ F)) : ℝ) ≤
        ((8 : ℝ) / 9) ^ k * (#(multigraphSpanningTrees ends) : ℝ)
  | 0, _, _, _, _, _, ends, _, _, _, _, _ => by
      simp
  | k + 1, V, E, _, _, _, ends, hconn, pairs, hends, hdeg, hinj => by
      classical
      let e₁ : E := (pairs 0).1.1
      let a₁ : V := (pairs 0).1.2.1
      let b₁ : V := (pairs 0).1.2.2
      let e₂ : E := (pairs 0).2.1
      let a₂ : V := (pairs 0).2.2.1
      let b₂ : V := (pairs 0).2.2.2
      have he₁ : ends e₁ = s(a₁, b₁) := (hends 0).1
      have he₂ : ends e₂ = s(a₂, b₂) := (hends 0).2
      have ha₁b₁ : a₁ ≠ b₁ := fun h => by
        have := hinj (a₁ := (0, 0)) (a₂ := (0, 1)) h
        simp at this
      have ha₂a₁ : a₂ ≠ a₁ := fun h => by
        have := hinj (a₁ := (0, 2)) (a₂ := (0, 0)) h
        simp at this
      have ha₂b₁ : a₂ ≠ b₁ := fun h => by
        have := hinj (a₁ := (0, 2)) (a₂ := (0, 1)) h
        simp at this
      have hb₂a₁ : b₂ ≠ a₁ := fun h => by
        have := hinj (a₁ := (0, 3)) (a₂ := (0, 0)) h
        simp at this
      have hb₂b₁ : b₂ ≠ b₁ := fun h => by
        have := hinj (a₁ := (0, 3)) (a₂ := (0, 1)) h
        simp at this
      have ha₂b₂ : a₂ ≠ b₂ := fun h => by
        have := hinj (a₁ := (0, 2)) (a₂ := (0, 3)) h
        simp at this
      have he₂_ne : e₂ ≠ e₁ := fun h => by
        have hpair : s(a₂, b₂) = s(a₁, b₁) := by rw [← he₂, ← he₁, h]
        rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha₂a₁ h1
        · exact ha₂b₁ h1
      have hsucc_ne : ∀ (i : Fin k),
          (pairs i.succ).1.2.1 ≠ a₁ ∧ (pairs i.succ).1.2.1 ≠ b₁ ∧
          (pairs i.succ).1.2.2 ≠ a₁ ∧ (pairs i.succ).1.2.2 ≠ b₁ ∧
          (pairs i.succ).2.2.1 ≠ a₁ ∧ (pairs i.succ).2.2.1 ≠ b₁ ∧
          (pairs i.succ).2.2.2 ≠ a₁ ∧ (pairs i.succ).2.2.2 ≠ b₁ := by
        intro i
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
          fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 0)) (a₂ := (0, 0)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 0)) (a₂ := (0, 1)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 1)) (a₂ := (0, 0)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 1)) (a₂ := (0, 1)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 2)) (a₂ := (0, 0)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 2)) (a₂ := (0, 1)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 3)) (a₂ := (0, 0)) h))
        · exact Fin.succ_ne_zero i (congr_arg Prod.fst (hinj (a₁ := (i.succ, 3)) (a₂ := (0, 1)) h))
      have hsucc_edge_ne₁ : ∀ (i : Fin k),
          (pairs i.succ).1.1 ≠ e₁ ∧ (pairs i.succ).2.1 ≠ e₁ := by
        intro i
        have hne := hsucc_ne i
        constructor
        · intro h
          have hpair : s((pairs i.succ).1.2.1, (pairs i.succ).1.2.2) = s(a₁, b₁) := by
            rw [← (hends i.succ).1, ← he₁, h]
          rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne.1 h1
          · exact hne.2.1 h1
        · intro h
          have hpair : s((pairs i.succ).2.2.1, (pairs i.succ).2.2.2) = s(a₁, b₁) := by
            rw [← (hends i.succ).2, ← he₁, h]
          rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne.2.2.2.2.1 h1
          · exact hne.2.2.2.2.2.1 h1
      have hsucc_edge_ne₂ : ∀ (i : Fin k),
          (pairs i.succ).1.1 ≠ e₂ ∧ (pairs i.succ).2.1 ≠ e₂ := by
        intro i
        constructor
        · intro h
          have hpair : s((pairs i.succ).1.2.1, (pairs i.succ).1.2.2) = s(a₂, b₂) := by
            rw [← (hends i.succ).1, ← he₂, h]
          rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Fin.succ_ne_zero i
              (congr_arg Prod.fst (hinj (a₁ := (i.succ, 0)) (a₂ := (0, 2)) h1))
          · exact Fin.succ_ne_zero i
              (congr_arg Prod.fst (hinj (a₁ := (i.succ, 0)) (a₂ := (0, 3)) h1))
        · intro h
          have hpair : s((pairs i.succ).2.2.1, (pairs i.succ).2.2.2) = s(a₂, b₂) := by
            rw [← (hends i.succ).2, ← he₂, h]
          rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Fin.succ_ne_zero i
              (congr_arg Prod.fst (hinj (a₁ := (i.succ, 2)) (a₂ := (0, 2)) h1))
          · exact Fin.succ_ne_zero i
              (congr_arg Prod.fst (hinj (a₁ := (i.succ, 2)) (a₂ := (0, 3)) h1))
      set Bad : Finset (Finset E) :=
        (multigraphSpanningTrees ends).filter fun F =>
          ∀ i : Fin (k + 1), ¬((pairs i).1.1 ∈ F ∧ (pairs i).2.1 ∈ F)
      set BadA : Finset (Finset E) := Bad.filter fun F => e₁ ∉ F
      set BadB : Finset (Finset E) := Bad.filter fun F => e₁ ∈ F ∧ e₂ ∉ F
      have hBad_split : #Bad = #BadA + #BadB := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext F
          simp only [BadA, BadB, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hF
            by_cases h1 : e₁ ∈ F
            · right
              have h2 : e₂ ∉ F := fun h2 => (Finset.mem_filter.mp hF).2 0 ⟨h1, h2⟩
              exact ⟨hF, h1, h2⟩
            · exact Or.inl ⟨hF, h1⟩
          · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
        · rw [Finset.disjoint_left]
          intro F h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
      -- Case A: `e₁ ∉ F`, apply IH to `deleteEdge ends e₁`
      have hBoundA : (#BadA : ℝ) ≤ ((8 : ℝ) / 9) ^ k *
          (#((multigraphSpanningTrees ends).filter fun F => e₁ ∉ F) : ℝ) := by
        let endsA := deleteEdge ends e₁
        by_cases hconnA : (Cslib.Multigraph.toSimpleGraph endsA).Connected
        · let pairsA : Fin k → ({e : E // e ≠ e₁} × V × V) × ({e : E // e ≠ e₁} × V × V) :=
            fun i =>
              ((⟨(pairs i.succ).1.1, (hsucc_edge_ne₁ i).1⟩, (pairs i.succ).1.2),
               (⟨(pairs i.succ).2.1, (hsucc_edge_ne₁ i).2⟩, (pairs i.succ).2.2))
          have hIH := card_spanningTrees_no_disjoint_pair_le k endsA hconnA pairsA
            (fun i => hends i.succ)
            (fun i => ⟨(multigraphDeg_deleteEdge_le ends e₁ _).trans (hdeg i.succ).1,
              (multigraphDeg_deleteEdge_le ends e₁ _).trans (hdeg i.succ).2⟩)
            (fun p q h => by
              have h' := hinj (a₁ := (p.1.succ, p.2)) (a₂ := (q.1.succ, q.2)) (by
                cases p with | mk pi pj =>
                cases q with | mk qi qj =>
                fin_cases pj <;> fin_cases qj <;> simpa [pairsA] using h)
              have h1 : p.1 = q.1 := Fin.succ_injective _ (Prod.mk.inj h').1
              have h2 : p.2 = q.2 := (Prod.mk.inj h').2
              exact Prod.ext h1 h2)
          have hcardA_le : #BadA ≤
              #((multigraphSpanningTrees endsA).filter fun F' =>
                ∀ i : Fin k, ¬((pairsA i).1.1 ∈ F' ∧ (pairsA i).2.1 ∈ F')) := by
            refine Finset.card_le_card_of_injOn
              (fun F => F.subtype (· ≠ e₁)) ?_ ?_
            · intro F hF
              simp only [Finset.mem_coe, BadA, Bad, Finset.mem_filter,
                mem_multigraphSpanningTrees] at hF ⊢
              refine ⟨((deleteEdgeSpanningTreeEquiv ends e₁).symm ⟨F, hF.1.1, hF.2⟩).2, ?_⟩
              intro i ⟨h1, h2⟩
              exact hF.1.2 i.succ ⟨Finset.mem_subtype.mp h1, Finset.mem_subtype.mp h2⟩
            · intro F₁ hF₁ F₂ hF₂ hEq
              simp only [Finset.mem_coe, BadA, Finset.mem_filter] at hF₁ hF₂
              ext e
              by_cases he : e = e₁
              · subst he; simp [hF₁.2, hF₂.2]
              · have := congr_arg (fun S => (⟨e, he⟩ : {x : E // x ≠ e₁}) ∈ S) hEq
                simpa using this
          rw [← card_spanningTrees_deleteEdge ends e₁]
          exact le_trans (Nat.cast_le.mpr hcardA_le) hIH
        · have hzero : #((multigraphSpanningTrees ends).filter fun F => e₁ ∉ F) = 0 := by
            rw [← card_spanningTrees_deleteEdge ends e₁, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro G hG
            apply hconnA
            have hGt := mem_multigraphSpanningTrees.mp hG
            exact (isMultigraphSpanningTree_iff.mp hGt).1.connected.mono hGt.fromEdgeSet_le
          have hBadA_zero : #BadA = 0 := by
            have hsub : BadA ⊆ (multigraphSpanningTrees ends).filter fun F => e₁ ∉ F := by
              intro F hF
              simp only [BadA, Bad, Finset.mem_filter] at hF ⊢
              exact ⟨hF.1.1, hF.2⟩
            have hle := Finset.card_le_card hsub
            omega
          simp [hzero, hBadA_zero]
      -- Contraction graph `M₁ := contractEdge ends e₁ a₁ b₁ ha₁b₁`
      let ends₁ := contractEdge ends e₁ a₁ b₁ ha₁b₁
      have hconn₁ : (Cslib.Multigraph.toSimpleGraph ends₁).Connected :=
        connected_contractEdge hconn he₁ ha₁b₁
      let e₂' : {e : E // e ≠ e₁} := ⟨e₂, he₂_ne⟩
      let a₂' : {y : V // y ≠ b₁} := ⟨a₂, ha₂b₁⟩
      let b₂' : {y : V // y ≠ b₁} := ⟨b₂, hb₂b₁⟩
      have he₂' : ends₁ e₂' = s(a₂', b₂') := by
        simp [ends₁, contractEdge, e₂', he₂, mergeVertex, ha₂b₁, hb₂b₁, a₂', b₂']
      have ha₂'b₂' : a₂' ≠ b₂' := fun h => ha₂b₂ (congr_arg Subtype.val h)
      -- Case B: `e₁ ∈ F ∧ e₂ ∉ F`, apply IH to `deleteEdge ends₁ e₂'`
      have hBoundB : (#BadB : ℝ) ≤ ((8 : ℝ) / 9) ^ k *
          (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) : ℝ) := by
        let endsB := deleteEdge ends₁ e₂'
        have hcardB_tot : #(multigraphSpanningTrees endsB) =
            #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) := by
          rw [card_spanningTrees_deleteEdge ends₁ e₂']
          refine Finset.card_bij
            (fun F' hF' =>
              (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁
                ⟨F', mem_multigraphSpanningTrees.mp (Finset.mem_filter.mp hF').1⟩).1)
            ?_ ?_ ?_
          · intro F' hF'
            rcases Finset.mem_filter.mp hF' with ⟨hF'st, he₂'n⟩
            have hres := (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁
              ⟨F', mem_multigraphSpanningTrees.mp hF'st⟩).2
            refine Finset.mem_filter.mpr ⟨mem_multigraphSpanningTrees.mpr hres.1, hres.2, ?_⟩
            intro hmem
            change e₂ ∈ insert e₁ (F'.map ⟨Subtype.val, Subtype.val_injective⟩) at hmem
            rcases Finset.mem_insert.mp hmem with hEq | hMap
            · exact he₂_ne hEq
            · rcases Finset.mem_map.mp hMap with ⟨x, hx, hxval⟩
              have hxEq : x = e₂' := Subtype.ext hxval
              exact he₂'n (hxEq ▸ hx)
          · intro F₁ hF₁ F₂ hF₂ hEq
            have h := (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).injective (Subtype.ext hEq)
            exact congr_arg Subtype.val h
          · intro F hF
            rcases Finset.mem_filter.mp hF with ⟨hFst, he₁F, he₂F⟩
            let x := (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).symm
              ⟨F, mem_multigraphSpanningTrees.mp hFst, he₁F⟩
            have hEq : insert e₁ (x.1.map ⟨Subtype.val, Subtype.val_injective⟩) = F :=
              congr_arg Subtype.val
                ((contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).apply_symm_apply
                  ⟨F, mem_multigraphSpanningTrees.mp hFst, he₁F⟩)
            refine ⟨x.1, Finset.mem_filter.mpr ⟨mem_multigraphSpanningTrees.mpr x.2, ?_⟩, hEq⟩
            intro hmem
            apply he₂F
            rw [← hEq]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e₂', hmem, rfl⟩)
        by_cases hconnB : (Cslib.Multigraph.toSimpleGraph endsB).Connected
        · let pairsB : Fin k →
              ({e : {x : E // x ≠ e₁} // e ≠ e₂'} × {y : V // y ≠ b₁} × {y : V // y ≠ b₁}) ×
              ({e : {x : E // x ≠ e₁} // e ≠ e₂'} × {y : V // y ≠ b₁} × {y : V // y ≠ b₁}) :=
            fun i =>
              let hne := hsucc_ne i
              let e1' : {x : E // x ≠ e₁} := ⟨(pairs i.succ).1.1, (hsucc_edge_ne₁ i).1⟩
              let e2' : {x : E // x ≠ e₁} := ⟨(pairs i.succ).2.1, (hsucc_edge_ne₁ i).2⟩
              ((⟨e1', fun h => (hsucc_edge_ne₂ i).1 (congr_arg Subtype.val h)⟩,
                  ⟨(pairs i.succ).1.2.1, hne.2.1⟩, ⟨(pairs i.succ).1.2.2, hne.2.2.2.1⟩),
               (⟨e2', fun h => (hsucc_edge_ne₂ i).2 (congr_arg Subtype.val h)⟩,
                  ⟨(pairs i.succ).2.2.1, hne.2.2.2.2.2.1⟩,
                  ⟨(pairs i.succ).2.2.2, hne.2.2.2.2.2.2.2⟩))
          have hIH := card_spanningTrees_no_disjoint_pair_le k endsB hconnB pairsB
            (fun i => by
              have hne := hsucc_ne i
              constructor
              · simp [pairsB, endsB, deleteEdge, ends₁, contractEdge, (hends i.succ).1,
                  mergeVertex, hne.2.1, hne.2.2.2.1]
              · simp [pairsB, endsB, deleteEdge, ends₁, contractEdge, (hends i.succ).2,
                  mergeVertex, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.2])
            (fun i => by
              have hne := hsucc_ne i
              constructor
              · refine (multigraphDeg_deleteEdge_le ends₁ e₂' _).trans ?_
                rw [multigraphDeg_contractEdge_eq ends he₁ ha₁b₁ hne.1 hne.2.1]
                exact (hdeg i.succ).1
              · refine (multigraphDeg_deleteEdge_le ends₁ e₂' _).trans ?_
                rw [multigraphDeg_contractEdge_eq ends he₁ ha₁b₁ hne.2.2.2.2.1 hne.2.2.2.2.2.1]
                exact (hdeg i.succ).2)
            (fun p q h => by
              have hval :
                  (match p.2 with
                    | 0 => (pairs p.1.succ).1.2.1
                    | 1 => (pairs p.1.succ).1.2.2
                    | 2 => (pairs p.1.succ).2.2.1
                    | 3 => (pairs p.1.succ).2.2.2) =
                  (match q.2 with
                    | 0 => (pairs q.1.succ).1.2.1
                    | 1 => (pairs q.1.succ).1.2.2
                    | 2 => (pairs q.1.succ).2.2.1
                    | 3 => (pairs q.1.succ).2.2.2) := by
                cases p with | mk pi pj =>
                cases q with | mk qi qj =>
                fin_cases pj <;> fin_cases qj <;> exact congr_arg Subtype.val h
              have h' := hinj (a₁ := (p.1.succ, p.2)) (a₂ := (q.1.succ, q.2)) hval
              have h1 : p.1 = q.1 := Fin.succ_injective _ (Prod.mk.inj h').1
              have h2 : p.2 = q.2 := (Prod.mk.inj h').2
              exact Prod.ext h1 h2)
          have hcardB_le : #BadB ≤
              #((multigraphSpanningTrees endsB).filter fun F'' =>
                ∀ i : Fin k, ¬((pairsB i).1.1 ∈ F'' ∧ (pairsB i).2.1 ∈ F'')) := by
            refine Finset.card_le_card_of_injOn
              (fun F => ((F.erase e₁).subtype (· ≠ e₁)).subtype (· ≠ e₂')) ?_ ?_
            · intro F hF
              simp only [Finset.mem_coe, BadB, Bad, Finset.mem_filter,
                mem_multigraphSpanningTrees] at hF ⊢
              have hF' : IsMultigraphSpanningTree ends₁ ((F.erase e₁).subtype (· ≠ e₁)) :=
                ((contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).symm ⟨F, hF.1.1, hF.2.1⟩).2
              have he₂'_notMem : e₂' ∉ (F.erase e₁).subtype (· ≠ e₁) := by
                simp [e₂', hF.2.2]
              refine ⟨((deleteEdgeSpanningTreeEquiv ends₁ e₂').symm ⟨_, hF', he₂'_notMem⟩).2, ?_⟩
              intro i ⟨h1, h2⟩
              simp only [Finset.mem_subtype, Finset.mem_erase, pairsB] at h1 h2
              exact hF.1.2 i.succ ⟨h1.2, h2.2⟩
            · intro F₁ hF₁ F₂ hF₂ hEq
              simp only [Finset.mem_coe, BadB, Finset.mem_filter] at hF₁ hF₂
              ext e
              by_cases h1 : e = e₁
              · subst h1; simp [hF₁.2.1, hF₂.2.1]
              · by_cases h2 : e = e₂
                · subst h2; simp [hF₁.2.2, hF₂.2.2]
                · have h2' : (⟨e, h1⟩ : {x : E // x ≠ e₁}) ≠ e₂' :=
                    fun h => h2 (congr_arg Subtype.val h)
                  have := congr_arg
                    (fun S => (⟨⟨e, h1⟩, h2'⟩ : {x : {y : E // y ≠ e₁} // x ≠ e₂'}) ∈ S) hEq
                  simpa [h1] using this
          rw [← hcardB_tot]
          exact le_trans (Nat.cast_le.mpr hcardB_le) hIH
        · have hzero : #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) = 0 := by
            rw [← hcardB_tot, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro G hG
            apply hconnB
            have hGt := mem_multigraphSpanningTrees.mp hG
            exact (isMultigraphSpanningTree_iff.mp hGt).1.connected.mono hGt.fromEdgeSet_le
          have hBadB_zero : #BadB = 0 := by
            have hsub : BadB ⊆ (multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F := by
              intro F hF
              simp only [BadB, Bad, Finset.mem_filter] at hF ⊢
              exact ⟨hF.1.1, hF.2⟩
            have hle := Finset.card_le_card hsub
            omega
          simp [hzero, hBadB_zero]
      -- Lower bound on Case C (`e₁ ∈ F ∧ e₂ ∈ F`): at least `1 / 9` of all spanning trees!
      have h1 : (#(multigraphSpanningTrees ends) : ℝ) ≤
          3 * (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F) : ℝ) := by
        have h := card_spanningTrees_le_deg_mul_card_mem hconn he₁ ha₁b₁
        have hconv : (#(multigraphSpanningTrees ends) : ℝ) ≤
            (multigraphDeg ends a₁ : ℝ) *
              (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F) : ℝ) := by
          convert h
        have hd : (multigraphDeg ends a₁ : ℝ) ≤ 3 := Nat.cast_le.mpr (hdeg 0).1
        have hnn : (0 : ℝ) ≤ (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F) : ℝ) :=
          Nat.cast_nonneg _
        nlinarith
      have h2 : (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F) : ℝ) ≤
          3 * (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) : ℝ) := by
        have h := card_spanningTrees_le_deg_mul_card_mem hconn₁ he₂' ha₂'b₂'
        have hd_eq : multigraphDeg ends₁ a₂' = multigraphDeg ends a₂ :=
          multigraphDeg_contractEdge_eq ends he₁ ha₁b₁ ha₂a₁ ha₂b₁
        have hd : (multigraphDeg ends₁ a₂' : ℝ) ≤ 3 := by
          rw [hd_eq]; exact Nat.cast_le.mpr (hdeg 0).2
        have hcardC_eq : #((multigraphSpanningTrees ends₁).filter fun F' => e₂' ∈ F') =
            #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) := by
          refine Finset.card_bij
            (fun F' hF' =>
              (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁
                ⟨F', mem_multigraphSpanningTrees.mp (Finset.mem_filter.mp hF').1⟩).1)
            ?_ ?_ ?_
          · intro F' hF'
            rcases Finset.mem_filter.mp hF' with ⟨hF'st, he₂'m⟩
            have hres := (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁
              ⟨F', mem_multigraphSpanningTrees.mp hF'st⟩).2
            refine Finset.mem_filter.mpr ⟨mem_multigraphSpanningTrees.mpr hres.1, hres.2, ?_⟩
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e₂', he₂'m, rfl⟩)
          · intro F₁ hF₁ F₂ hF₂ hEq
            have h := (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).injective (Subtype.ext hEq)
            exact congr_arg Subtype.val h
          · intro F hF
            rcases Finset.mem_filter.mp hF with ⟨hFst, he₁F, he₂F⟩
            let x := (contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).symm
              ⟨F, mem_multigraphSpanningTrees.mp hFst, he₁F⟩
            have hEq : insert e₁ (x.1.map ⟨Subtype.val, Subtype.val_injective⟩) = F :=
              congr_arg Subtype.val
                ((contractEdgeSpanningTreeEquiv ends he₁ ha₁b₁).apply_symm_apply
                  ⟨F, mem_multigraphSpanningTrees.mp hFst, he₁F⟩)
            refine ⟨x.1, Finset.mem_filter.mpr ⟨mem_multigraphSpanningTrees.mpr x.2, ?_⟩, hEq⟩
            rw [← hEq] at he₂F
            rcases Finset.mem_insert.mp he₂F with hbad | hmap
            · exact absurd hbad he₂_ne
            · rcases Finset.mem_map.mp hmap with ⟨y, hy, hyval⟩
              have : y = e₂' := Subtype.ext hyval
              exact this ▸ hy
        have hconv : (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F) : ℝ) ≤
            (multigraphDeg ends₁ a₂' : ℝ) *
              (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) : ℝ) := by
          rw [← card_spanningTrees_contractEdge ends he₁ ha₁b₁, ← hcardC_eq]
          convert h
        have hnn : (0 : ℝ) ≤
            (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) : ℝ) :=
          Nat.cast_nonneg _
        nlinarith
      have htot_split :
          #((multigraphSpanningTrees ends).filter fun F => e₁ ∉ F) +
            #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) +
            #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) =
          #(multigraphSpanningTrees ends) := by
        have h12 :
            #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) +
              #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) =
            #((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F) := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext F; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro F h1 h2
            exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
        have h0 := card_spanningTrees_eq_mem_add_notMem ends e₁
        omega
      have htot_split_real :
          (#((multigraphSpanningTrees ends).filter fun F => e₁ ∉ F) : ℝ) +
            (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) : ℝ) +
            (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∈ F) : ℝ) =
          (#(multigraphSpanningTrees ends) : ℝ) := by
        exact_mod_cast htot_split
      have hBad_real : (#Bad : ℝ) = (#BadA : ℝ) + (#BadB : ℝ) := by exact_mod_cast hBad_split
      have hpow_nonneg : (0 : ℝ) ≤ ((8 : ℝ) / 9) ^ k := by positivity
      have hAB_le :
          (#((multigraphSpanningTrees ends).filter fun F => e₁ ∉ F) : ℝ) +
            (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) : ℝ) ≤
          ((8 : ℝ) / 9) * (#(multigraphSpanningTrees ends) : ℝ) := by
        nlinarith
      calc (#Bad : ℝ) = (#BadA : ℝ) + (#BadB : ℝ) := hBad_real
        _ ≤ ((8 : ℝ) / 9) ^ k *
              ((#((multigraphSpanningTrees ends).filter fun F => e₁ ∉ F) : ℝ) +
                (#((multigraphSpanningTrees ends).filter fun F => e₁ ∈ F ∧ e₂ ∉ F) : ℝ)) := by
            linarith
        _ ≤ ((8 : ℝ) / 9) ^ k * (((8 : ℝ) / 9) * (#(multigraphSpanningTrees ends) : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hAB_le hpow_nonneg
        _ = ((8 : ℝ) / 9) ^ (k + 1) * (#(multigraphSpanningTrees ends) : ℝ) := by
            rw [pow_succ]; ring

end DisjointPairsBound

end Papers.arxiv_2606_01333
