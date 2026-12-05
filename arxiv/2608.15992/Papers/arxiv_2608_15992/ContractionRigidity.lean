module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.Network.MinimumCut.Graph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
public import PaperLib.Combinatorics.EdgeConnectivity.Mader

/-!
# Set-Contraction and Cut-Tree Helpers for Edge-Connectivity Rigidity

This support module provides set-contraction (`contractSet`) and cut-tree sub-cut selection lemmas
under standard Lean axioms inside `namespace Papers.arxiv_2608_15992` for the Mader
equality-rigidity induction in `Papers.arxiv_2608_15992.StrictBound`.

## Main declarations

- **Cut-capacity and degree decompositions**: `pairCutCap_eq_sum_deg_compl`,
  `pairCutCap_eq_sum_compl_deg`, `deg_eq_inter_add_compl`, `card_neighbor_inter_le_sub_one`.
- **Set contraction and cut lifting**: `contractSet`, `degree_contractSet_none`,
  `degree_contractSet_some`, `degree_contractSet_some_eq`, `liftCut`,
  `pairCutCapacity_contractSet_le`, `degree_contractSet_none_le_pairCutCap`,
  `pairCutCapacity_contractSet_singleton_none_le`, `upperEdgeConnectivity_contractSet_le`.
- **Minimal tree-side selection**: `exists_edgeSide_inter_card_eq_one_subset`.

## Source correspondence

Supports the proof of the second unnumbered corollary after Corollary `MC-11` in Section 2 of
`arXiv:2608.15992`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15992

open Finset SimpleGraph

section ContractionHelpers

/-- Unit-capacity cut size of `A` equals the sum over `x ∈ A` of neighbors of `x` in `Aᶜ`. -/
theorem pairCutCap_eq_sum_deg_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    TauCeti.pairCutCapacity G.unitPairCapacity A =
      ∑ x ∈ A, #(G.neighborFinset x ∩ Aᶜ) := by
  classical
  have h1 :
      TauCeti.pairCutCapacity G.unitPairCapacity A =
        #((Finset.univ : Finset (Sym2 V)).filter
          (fun p : Sym2 V ↦ p ∈ G.edgeSet ∧ p.Crosses (A : Set V))) := by
    rw [TauCeti.pairCutCapacity_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hc : p.Crosses (A : Set V)
    · by_cases he : p ∈ G.edgeSet <;> simp [hc, he]
    · simp [hc]
  have h2 :
      #((Finset.univ : Finset (Sym2 V)).filter
          (fun p : Sym2 V ↦ p ∈ G.edgeSet ∧ p.Crosses (A : Set V))) =
        #(A.biUnion fun x ↦ (G.neighborFinset x ∩ Aᶜ).image fun y ↦ (x, y)) := by
    symm
    refine Finset.card_bij (fun (p : V × V) _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
        Finset.mem_compl] at hp
      obtain ⟨x, hxA, y, ⟨hxy, hyA⟩, rfl⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet, Sym2.crosses_mk_iff,
        Finset.mem_coe]
      exact ⟨hxy, .inl ⟨hxA, hyA⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
        Finset.mem_compl] at hp₁ hp₂
      obtain ⟨x₁, hx₁A, y₁, ⟨_, _⟩, rfl⟩ := hp₁
      obtain ⟨x₂, _, y₂, ⟨_, hy₂A⟩, rfl⟩ := hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hx₁A hy₂A
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨heG, hcross⟩ := he
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeSet] at heG
        rw [Sym2.crosses_mk_iff, Finset.mem_coe, Finset.mem_coe] at hcross
        rcases hcross with ⟨hxA, hyA⟩ | ⟨hyA, hxA⟩
        · exact ⟨(x, y), by
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
              Finset.mem_compl]
            exact ⟨x, hxA, y, ⟨heG, hyA⟩, rfl⟩, rfl⟩
        · exact ⟨(y, x), by
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
              Finset.mem_compl]
            exact ⟨y, hyA, x, ⟨heG.symm, hxA⟩, rfl⟩, Sym2.eq_swap⟩
  have h3 :
      #(A.biUnion fun x ↦ (G.neighborFinset x ∩ Aᶜ).image fun y ↦ (x, y)) =
        ∑ x ∈ A, #(G.neighborFinset x ∩ Aᶜ) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [h1, h2, h3]

/-- Unit-capacity cut size of `A` equals the sum over `y ∈ Aᶜ` of neighbors of `y` in `A`. -/
theorem pairCutCap_eq_sum_compl_deg
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    TauCeti.pairCutCapacity G.unitPairCapacity A =
      ∑ y ∈ Aᶜ, #(G.neighborFinset y ∩ A) := by
  rw [← TauCeti.pairCutCapacity_compl, pairCutCap_eq_sum_deg_compl, compl_compl]

/-- Partition of `G.degree x` into neighbors inside `A` and neighbors inside `Aᶜ`. -/
theorem deg_eq_inter_add_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (A : Finset V) :
    G.degree x = #(G.neighborFinset x ∩ A) + #(G.neighborFinset x ∩ Aᶜ) := by
  have hunion : G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ Aᶜ = G.neighborFinset x := by
    ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hdisj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset x ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hy₂).2) (Finset.mem_inter.mp hy₁).2
  calc
    G.degree x = #(G.neighborFinset x) := (G.card_neighborFinset_eq_degree x).symm
    _ = #(G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ Aᶜ) := congrArg Finset.card hunion.symm
    _ = #(G.neighborFinset x ∩ A) + #(G.neighborFinset x ∩ Aᶜ) :=
      Finset.card_union_of_disjoint hdisj

/-- A vertex `x ∈ A` has at most `#A - 1` neighbors inside `A`. -/
theorem card_neighbor_inter_le_sub_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {x : V} (hx : x ∈ A) :
    #(G.neighborFinset x ∩ A) ≤ #A - 1 := by
  have hsub : G.neighborFinset x ∩ A ⊆ A.erase x := by
    intro y hy
    obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ G.notMem_neighborFinset_self x (hEq ▸ hyN), hyA⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx)

/-- The simple graph obtained from `G` by contracting `A` to `none : Option (Aᶜ : Finset V)`. -/
def contractSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    SimpleGraph (Option (Aᶜ : Finset V)) where
  Adj p q :=
    match p, q with
    | none, none => False
    | none, some y => ∃ x ∈ A, G.Adj x y.1
    | some y, none => ∃ x ∈ A, G.Adj y.1 x
    | some y₁, some y₂ => G.Adj y₁.1 y₂.1
  symm := ⟨fun p q h ↦ by
    cases p <;> cases q
    · exact h
    · obtain ⟨x, hxA, hxy⟩ := h; exact ⟨x, hxA, hxy.symm⟩
    · obtain ⟨x, hxA, hyx⟩ := h; exact ⟨x, hxA, hyx.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun p ↦ by
    cases p with
    | none => exact id
    | some y => exact G.loopless.irrefl y.1⟩

/-- Adjacency in `contractSet G A` between the contracted vertex `none` and `some y`. -/
theorem contractSet_adj_none_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (y : (Aᶜ : Finset V)) :
    (contractSet G A).Adj none (some y) ↔ ∃ x ∈ A, G.Adj x y.1 := Iff.rfl

/-- Adjacency in `contractSet G A` between `some y` and the contracted vertex `none`. -/
theorem contractSet_adj_some_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (y : (Aᶜ : Finset V)) :
    (contractSet G A).Adj (some y) none ↔ ∃ x ∈ A, G.Adj y.1 x := Iff.rfl

/-- Adjacency in `contractSet G A` between two uncontracted vertices `some y₁` and `some y₂`. -/
theorem contractSet_adj_some_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (y₁ y₂ : (Aᶜ : Finset V)) :
    (contractSet G A).Adj (some y₁) (some y₂) ↔ G.Adj y₁.1 y₂.1 := Iff.rfl

private lemma card_eq_erase_add_ite {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    #s = #(s.erase a) + if a ∈ s then 1 else 0 := by
  by_cases h : a ∈ s
  · simp only [h, ↓reduceIte]; exact (Finset.card_erase_add_one h).symm
  · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem h, add_zero]

/-- Degree of the contracted vertex `none` in `contractSet G A`. -/
theorem degree_contractSet_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (contractSet G A).Adj] :
    (contractSet G A).degree none = #(Aᶜ.filter fun y ↦ ∃ x ∈ A, G.Adj x y) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (p : Option (Aᶜ : Finset V)) hp ↦
    match p, hp with
    | some y, _ => y.1
    | none, hp => absurd ((mem_neighborFinset _ _ _).mp hp) ((contractSet G A).loopless.irrefl _))
    ?_ ?_ ?_
  · intro p hp
    cases p with
    | none => exact absurd ((mem_neighborFinset _ _ _).mp hp) ((contractSet G A).loopless.irrefl _)
    | some y =>
      exact Finset.mem_filter.mpr ⟨y.2,
        (contractSet_adj_none_some G A y).mp ((mem_neighborFinset _ _ _).mp hp)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    cases p₁ with
    | none => exact absurd ((mem_neighborFinset _ _ _).mp hp₁) ((contractSet G A).loopless.irrefl _)
    | some y₁ =>
      cases p₂ with
      | none =>
        exact absurd ((mem_neighborFinset _ _ _).mp hp₂) ((contractSet G A).loopless.irrefl _)
      | some y₂ => exact congrArg some (Subtype.ext heq)
  · intro y hy
    obtain ⟨hyc, hex⟩ := Finset.mem_filter.mp hy
    exact ⟨some ⟨y, hyc⟩,
      (mem_neighborFinset _ _ _).mpr ((contractSet_adj_none_some G A ⟨y, hyc⟩).mpr hex), rfl⟩

/-- Degree of an uncontracted vertex `some y` in `contractSet G A`. -/
theorem degree_contractSet_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (contractSet G A).Adj] (y : (Aᶜ : Finset V)) :
    (contractSet G A).degree (some y) =
      #(G.neighborFinset y.1 ∩ Aᶜ) + if ∃ x ∈ A, G.Adj x y.1 then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let N := (contractSet G A).neighborFinset (some y)
  have hmem_none : none ∈ N ↔ ∃ x ∈ A, G.Adj x y.1 := by
    rw [mem_neighborFinset, contractSet_adj_some_none]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ G.adj_comm y.1 x
  have herase : #(N.erase none) = #(G.neighborFinset y.1 ∩ Aᶜ) := by
    refine Finset.card_bij (fun (p : Option (Aᶜ : Finset V)) hp ↦
      match p, hp with
      | some z, _ => z.1
      | none, hp => absurd rfl (Finset.mem_erase.mp hp).1) ?_ ?_ ?_
    · intro p hp
      cases p with
      | none => exact absurd rfl (Finset.mem_erase.mp hp).1
      | some z =>
        have hmem := (contractSet_adj_some_some G A y z).mp
          ((mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hp).2)
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y.1 z.1).mpr hmem, z.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁ with
      | none => exact absurd rfl (Finset.mem_erase.mp hp₁).1
      | some z₁ =>
        cases p₂ with
        | none => exact absurd rfl (Finset.mem_erase.mp hp₂).1
        | some z₂ => exact congrArg some (Subtype.ext heq)
    · intro z hz
      obtain ⟨hzN, hzc⟩ := Finset.mem_inter.mp hz
      refine ⟨some ⟨z, hzc⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, ?_⟩, rfl⟩
      exact (mem_neighborFinset _ _ _).mpr
        ((contractSet_adj_some_some G A y ⟨z, hzc⟩).mpr ((G.mem_neighborFinset y.1 z).mp hzN))
  rw [card_eq_erase_add_ite N none, herase]
  simp only [hmem_none]

/-- Relation between `G.degree y.1` and `(contractSet G A).degree (some y)` accounting for
collapsed parallel edges into `A`. -/
theorem degree_contractSet_some_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (contractSet G A).Adj] (y : (Aᶜ : Finset V)) :
    G.degree y.1 + (if ∃ x ∈ A, G.Adj x y.1 then 1 else 0) =
      (contractSet G A).degree (some y) + #(G.neighborFinset y.1 ∩ A) := by
  rw [degree_contractSet_some, deg_eq_inter_add_compl G y.1 A]
  omega

/-- Lifting a set `C ⊇ A` to `Option (Aᶜ : Finset V)` by sending `A` to `none` and `C ∩ Aᶜ` to
`some`. -/
def liftCut {V : Type*} [Fintype V] [DecidableEq V] (A C : Finset V) :
    Finset (Option (Aᶜ : Finset V)) :=
  insert none (((Finset.univ : Finset (Aᶜ : Finset V)).filter (fun y ↦ y.1 ∈ C)).image some)

/-- Membership of `some y` in `liftCut A C`. -/
theorem mem_liftCut_some {V : Type*} [Fintype V] [DecidableEq V] (A C : Finset V)
    (y : (Aᶜ : Finset V)) : some y ∈ liftCut A C ↔ y.1 ∈ C := by
  simp [liftCut]

/-- Contracting `A ⊆ C` does not increase the unit-capacity cut size of `C`. -/
theorem pairCutCapacity_contractSet_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A C : Finset V) (hAC : A ⊆ C) :
    TauCeti.pairCutCapacity (contractSet G A).unitPairCapacity (liftCut A C) ≤
      TauCeti.pairCutCapacity G.unitPairCapacity C := by
  classical
  let G' := contractSet G A
  let S' := liftCut A C
  rw [pairCutCap_eq_sum_compl_deg G' S', pairCutCap_eq_sum_compl_deg G C]
  have hsum_eq :
      ∑ p ∈ S'ᶜ, #(G'.neighborFinset p ∩ S') =
        ∑ y ∈ Cᶜ, if hy : y ∈ Aᶜ then #(G'.neighborFinset (some ⟨y, hy⟩) ∩ S') else 0 := by
    refine Finset.sum_bij (fun p hp ↦
      match p, hp with
      | some y, _ => y.1
      | none, hp => absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp)) ?_ ?_ ?_ ?_
    · intro p hp
      cases p with
      | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp)
      | some y =>
        rw [Finset.mem_compl] at hp ⊢
        exact mt (mem_liftCut_some A C y).mpr hp
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁ with
      | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp₁)
      | some y₁ =>
        cases p₂ with
        | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp₂)
        | some y₂ => exact congrArg some (Subtype.ext heq)
    · intro y hy
      have hyA : y ∈ Aᶜ := Finset.mem_compl.mpr fun hA ↦ (Finset.mem_compl.mp hy) (hAC hA)
      refine ⟨some ⟨y, hyA⟩, ?_, rfl⟩
      rw [Finset.mem_compl, mem_liftCut_some]
      exact Finset.mem_compl.mp hy
    · intro p hp
      cases p with
      | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp)
      | some y => simp [y.2]
  rw [hsum_eq]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hyA : y ∈ Aᶜ := Finset.mem_compl.mpr fun hA ↦ (Finset.mem_compl.mp hy) (hAC hA)
  simp only [hyA, ↓reduceDIte]
  let N' := G'.neighborFinset (some ⟨y, hyA⟩) ∩ S'
  have h1 : #(N'.erase none) ≤ #(G.neighborFinset y ∩ (C \ A)) := by
    refine Finset.card_le_card_of_injOn (fun p ↦ match p with | none => y | some z => z.1) ?_ ?_
    · intro p hp
      cases p with
      | none => exact absurd rfl (Finset.mem_erase.mp hp).1
      | some z =>
        obtain ⟨hpN, hpS'⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hp).2
        have hadj := (contractSet_adj_some_some G A ⟨y, hyA⟩ z).mp
          ((G'.mem_neighborFinset _ _).mp hpN)
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z.1).mpr hadj,
          Finset.mem_sdiff.mpr ⟨(mem_liftCut_some A C z).mp hpS', Finset.mem_compl.mp z.2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁ with
      | none => exact absurd rfl (Finset.mem_erase.mp hp₁).1
      | some z₁ =>
        cases p₂ with
        | none => exact absurd rfl (Finset.mem_erase.mp hp₂).1
        | some z₂ => exact congrArg some (Subtype.ext heq)
  have h2 : (if none ∈ N' then 1 else 0) ≤ #(G.neighborFinset y ∩ A) := by
    split_ifs with h
    · obtain ⟨x, hxA, hyx⟩ := (contractSet_adj_some_none G A ⟨y, hyA⟩).mp
        ((G'.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hyx, hxA⟩⟩
    · exact Nat.zero_le _
  have hunion : G.neighborFinset y ∩ (C \ A) ∪ G.neighborFinset y ∩ A = G.neighborFinset y ∩ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hz ↦ hz.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, hAC h.2⟩),
      fun ⟨h1, h2⟩ ↦ by by_cases hzA : z ∈ A <;> [exact .inr ⟨h1, hzA⟩; exact .inl ⟨h1, h2, hzA⟩]⟩
  have hdisj : Disjoint (G.neighborFinset y ∩ (C \ A)) (G.neighborFinset y ∩ A) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz₁).2).2 (Finset.mem_inter.mp hz₂).2
  rw [← hunion, Finset.card_union_of_disjoint hdisj, card_eq_erase_add_ite N' none]
  exact add_le_add h1 h2

/-- The degree of `none` in `contractSet G A` is at most the unit-capacity cut size of `A` in
`G`. -/
theorem degree_contractSet_none_le_pairCutCap
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) [DecidableRel (contractSet G A).Adj] :
    (contractSet G A).degree none ≤ TauCeti.pairCutCapacity G.unitPairCapacity A := by
  classical
  rw [degree_contractSet_none, pairCutCap_eq_sum_compl_deg]
  calc
    #(Aᶜ.filter fun y ↦ ∃ x ∈ A, G.Adj x y)
      = ∑ _y ∈ Aᶜ.filter (fun y ↦ ∃ x ∈ A, G.Adj x y), 1 := by simp
    _ ≤ ∑ y ∈ Aᶜ.filter (fun y ↦ ∃ x ∈ A, G.Adj x y), #(G.neighborFinset y ∩ A) := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      obtain ⟨x, hxA, hxy⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.card_pos.mpr
        ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxA⟩⟩
    _ ≤ ∑ y ∈ Aᶜ, #(G.neighborFinset y ∩ A) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The singleton cut `{none}` in `contractSet G A` has capacity at most that of `A` in `G`. -/
theorem pairCutCapacity_contractSet_singleton_none_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    TauCeti.pairCutCapacity (contractSet G A).unitPairCapacity {none} ≤
      TauCeti.pairCutCapacity G.unitPairCapacity A := by
  classical
  let G' := contractSet G A
  have hcap : TauCeti.pairCutCapacity G'.unitPairCapacity {none} = G'.degree none := by
    rw [pairCutCap_eq_sum_deg_compl, Finset.sum_singleton, ← card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton,
      and_iff_left_iff_imp]
    intro hz heq; exact G'.loopless.irrefl none (heq ▸ hz)
  rw [hcap]
  exact degree_contractSet_none_le_pairCutCap G A

/-- Contracting a Gomory–Hu cut-tree side `T.edgeSide a b` preserves `upperEdgeConnectivity ≤ k`. -/
theorem upperEdgeConnectivity_contractSet_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {T : SimpleGraph V} {w : Sym2 V → ℕ}
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity G.unitPairCapacity) T w)
    {a b : V} (hab : T.Adj a b) {k : ℕ} (hk : G.upperEdgeConnectivity ≤ k) :
    (contractSet G (T.edgeSide a b)).upperEdgeConnectivity ≤ k := by
  classical
  let A := T.edgeSide a b
  let G' := contractSet G A
  have hT_edge_le : ∀ ⦃x y : V⦄, T.Adj x y → w s(x, y) ≤ k := fun x y hxy ↦ by
    have hle := (edgeReachability_le_upperEdgeConnectivity hxy.ne).trans hk
    rw [G.edgeReachability_eq_pairMinimumValue hxy.ne, Nat.cast_le] at hle
    rwa [hT.weight_eq hxy]
  have hdeg_le : TauCeti.pairCutCapacity G'.unitPairCapacity {none} ≤ k :=
    (pairCutCapacity_contractSet_singleton_none_le G A).trans
      (by rw [hT.apply_edgeSide hab]; exact hT_edge_le hab)
  refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
  rw [G'.edgeReachability_le_iff_pairMinimumValue_le hpq]
  cases p with
  | none =>
    exact (TauCeti.TerminalCut.pairMinimumValue_le _ (Finset.mem_singleton_self none)
      (by simpa using hpq.symm)).trans hdeg_le
  | some y₁ =>
    cases q with
    | none =>
      exact (TauCeti.TerminalCut.pairMinimumValue_le
        (S := ({none}ᶜ : Finset (Option (Aᶜ : Finset V)))) _ (by simp) (by simp)).trans
        (by rwa [TauCeti.pairCutCapacity_compl])
    | some y₂ =>
      have hne12 : y₁.1 ≠ y₂.1 := fun h ↦ hpq (congrArg some (Subtype.ext h))
      obtain ⟨path, hpath, -⟩ := hT.isTree.existsUnique_path y₁.1 y₂.1
      obtain ⟨e, he_mem, -⟩ := hT.exists_weight_eq hne12 hpath
      induction e using Sym2.ind with | _ c d =>
        have hcd : T.Adj c d := path.adj_of_mem_edges he_mem
        have hsep : ∃ c' d' : V, T.Adj c' d' ∧ y₁.1 ∈ T.edgeSide c' d' ∧
            y₂.1 ∉ T.edgeSide c' d' ∧
            TauCeti.pairCutCapacity G.unitPairCapacity (T.edgeSide c' d') ≤ k := by
          rcases (hT.isTree.connected.preconnected c y₁.1).mem_edgeSide_or_mem_edgeSide
              (v := d) with hy1 | hy1
          · exact ⟨c, d, hcd, hy1,
              (hpath.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hy1).mp he_mem,
              by rw [hT.apply_edgeSide hcd]; exact hT_edge_le hcd⟩
          · have he_swap : s(d, c) ∈ path.edges := by rwa [Sym2.eq_swap]
            exact ⟨d, c, hcd.symm, hy1,
              (hpath.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hy1).mp he_swap,
              by rw [hT.apply_edgeSide hcd.symm]; exact hT_edge_le hcd.symm⟩
        obtain ⟨c', d', hcd', hy1D, hy2D, hcutD⟩ := hsep
        let D := T.edgeSide c' d'
        have hAD_or : A ⊆ D ∨ A ⊆ Dᶜ := by
          by_contra hneither; push Not at hneither
          obtain ⟨⟨x₁, hx₁A, hx₁D⟩, ⟨x₂, hx₂A, hx₂Dc⟩⟩ := by
            simpa [Finset.not_subset] using hneither
          exact hT.isTree.not_crosses_edgeSide hab hcd' (Finset.crosses_def.mpr
            ⟨⟨x₂, hx₂A, hx₂Dc⟩, ⟨x₁, hx₁A, hx₁D⟩,
              ⟨y₁.1, hy1D, Finset.mem_compl.mp y₁.2⟩,
              ⟨y₂.1, Finset.mem_compl.mp y₂.2, hy2D⟩⟩)
        rcases hAD_or with hAD | hADc
        · exact (TauCeti.TerminalCut.pairMinimumValue_le _ ((mem_liftCut_some A D y₁).mpr hy1D)
            (mt (mem_liftCut_some A D y₂).mp hy2D)).trans
              ((pairCutCapacity_contractSet_le G A D hAD).trans hcutD)
        · have hs1 : some y₁ ∈ (liftCut A Dᶜ)ᶜ := by
            rw [Finset.mem_compl, mem_liftCut_some, Finset.mem_compl]
            exact not_not.mpr hy1D
          have hs2 : some y₂ ∉ (liftCut A Dᶜ)ᶜ := by
            rw [Finset.mem_compl, not_not, mem_liftCut_some, Finset.mem_compl]
            exact hy2D
          exact (TauCeti.TerminalCut.pairMinimumValue_le _ hs1 hs2).trans (by
            rw [TauCeti.pairCutCapacity_compl]
            exact (pairCutCapacity_contractSet_le G A Dᶜ hADc).trans
              (by rwa [TauCeti.pairCutCapacity_compl]))

/-- Every tree edge-side contained in `R` with nonempty intersection with `S` refines to a tree
edge-side contained in `R` meeting `S` in a single vertex. -/
theorem exists_edgeSide_inter_card_eq_one_subset
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {R S : Finset V}
    (hinit : ∃ p q : V, T.Adj p q ∧ T.edgeSide p q ⊆ R ∧ (T.edgeSide p q ∩ S).Nonempty) :
    ∃ a b : V, T.Adj a b ∧ T.edgeSide a b ⊆ R ∧ #(T.edgeSide a b ∩ S) = 1 := by
  classical
  let E : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter fun p ↦
      T.Adj p.1 p.2 ∧ T.edgeSide p.1 p.2 ⊆ R ∧ (T.edgeSide p.1 p.2 ∩ S).Nonempty
  have hEne : E.Nonempty := by
    obtain ⟨p, q, hpq, hpR, hpS⟩ := hinit
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hpR, hpS⟩⟩
  obtain ⟨⟨a, b⟩, habE, hmin⟩ := E.exists_min_image (fun p ↦ #(T.edgeSide p.1 p.2)) hEne
  obtain ⟨hab, hAR, hASne⟩ := (Finset.mem_filter.mp habE).2
  refine ⟨a, b, hab, hAR, ?_⟩
  by_contra hne1
  have hge1 : 1 ≤ #(T.edgeSide a b ∩ S) := Finset.card_pos.mpr hASne
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #(T.edgeSide a b ∩ S))
  obtain ⟨huA, huS⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvA, hvS⟩ := Finset.mem_inter.mp hv
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path u v
  cases hpc : p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    have hbr_ab := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
    have hbr_uw := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huw
    have hbr_wu := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huw.symm
    have hb_not_A : b ∉ T.edgeSide a b := hbr_ab.notMem_edgeSide
    have hv_not_uw : v ∉ T.edgeSide u w :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic (self_mem_edgeSide T u w)).mp
        (by rw [hpc, Walk.edges_cons]; exact List.mem_cons_self)
    have hv_wu : v ∈ T.edgeSide w u := by
      rw [← hbr_uw.compl_edgeSide hT.connected.preconnected, Finset.mem_compl]; exact hv_not_uw
    rcases (hT.connected.preconnected u b).mem_edgeSide_or_mem_edgeSide (v := w) with hb_uw | hb_wu
    · have hb_not_wu : b ∉ T.edgeSide w u := Finset.disjoint_left.mp hbr_uw.disjoint_edgeSide hb_uw
      have hu_not_wu : u ∉ T.edgeSide w u := hbr_wu.notMem_edgeSide
      have hsub : T.edgeSide w u ⊆ T.edgeSide a b := fun z hz ↦ by
        by_contra hzA
        exact hT.not_crosses_edgeSide hab huw.symm (Finset.crosses_def.mpr
          ⟨⟨v, hvA, hv_wu⟩, ⟨u, huA, hu_not_wu⟩, ⟨z, hz, hzA⟩, ⟨b, hb_not_A, hb_not_wu⟩⟩)
      have hssub : T.edgeSide w u ⊂ T.edgeSide a b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hu_not_wu (heq ▸ huA)⟩
      exact (Finset.card_lt_card hssub).not_ge (hmin (w, u) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huw.symm, hsub.trans hAR, ⟨v, Finset.mem_inter.mpr ⟨hv_wu, hvS⟩⟩⟩))
    · have hb_not_uw : b ∉ T.edgeSide u w := Finset.disjoint_right.mp hbr_uw.disjoint_edgeSide hb_wu
      have hsub : T.edgeSide u w ⊆ T.edgeSide a b := fun z hz ↦ by
        by_contra hzA
        exact hT.not_crosses_edgeSide hab huw (Finset.crosses_def.mpr
          ⟨⟨u, huA, self_mem_edgeSide T u w⟩, ⟨v, hvA, hv_not_uw⟩,
            ⟨z, hz, hzA⟩, ⟨b, hb_not_A, hb_not_uw⟩⟩)
      have hssub : T.edgeSide u w ⊂ T.edgeSide a b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hv_not_uw (heq ▸ hvA)⟩
      exact (Finset.card_lt_card hssub).not_ge (hmin (u, w) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huw, hsub.trans hAR,
          ⟨u, Finset.mem_inter.mpr ⟨self_mem_edgeSide T u w, huS⟩⟩⟩))

end ContractionHelpers

end Papers.arxiv_2608_15992
