/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2609_02845.Defs

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Degeneracy–Codegree Bounds, Stability, and $K_{2,\Delta}$-Free Tightness

Formalization of Section 2 (`\label{sec:degenerate}`, up to `\label{cor:two-degenerate-second}`)
of Hu, Kong, and Wang, *Degeneracy bounds, stability, and a sharp gap for $B$-colorings*
(`arXiv:2609.02845`), all inside `namespace Papers.«arxiv-2609.02845»`.

## Main declarations

- **Edge ordering and later $B$-conflicts**: `laterNeighbors`, `edgeMinIdx`, `IsEdgeMinOrder`,
  `exists_isEdgeMinOrder`, `conflictBound_of_ge_minIdx`, `laterConflictBound_subset`,
  `lem_later_conflict`, `isDegenerate_bConflictGraph`.
- **Degeneracy–codegree bound**: `thm_deg_codeg`.
- **Near-equality stability and equality characterization**: `thm_near_core`,
  `cor_deg_equality`, `cor_deg_equality_attainment`, `cor_false_twin_stability`,
  `thm_near_core_intro`, `cor_one_defect`.
- **$K_{d,t}$-free and $2$-degenerate bounds**: `cor_Kdt_free`, `twoDegSharpGraph`,
  `cor_two_degenerate_second`, `twoDegSharpGraph_spec`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_02845

/-! ### 1. Edge Ordering and Later $B$-Conflicts -/
section LaterConflicts
variable {V : Type*}

/-- Neighbors of `ord i` appearing strictly after `i` in the vertex ordering `ord`. -/
def laterNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) : Finset V :=
  (G.neighborFinset (ord i)).filter fun w ↦ i < ord.symm w

/-- Definitional expansion of `laterNeighbors`. -/
theorem laterNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) :
    laterNeighbors G ord i = (G.neighborFinset (ord i)).filter fun w ↦ i < ord.symm w := (rfl)

@[simp, grind =]
theorem mem_laterNeighbors {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} {ord : Fin n ≃ V} {i : Fin n} {w : V} :
    w ∈ laterNeighbors G ord i ↔ G.Adj (ord i) w ∧ i < ord.symm w := by
  simp [laterNeighbors]

/-- Any finite `d`-subgraph-degenerate graph has a vertex ordering in which every vertex has at
most `d` later neighbors. -/
theorem exists_laterNeighbors_card_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hdeg : G.IsSubgraphDegenerate d) :
    ∃ ord : Fin (Nat.card V) ≃ V, ∀ i : Fin (Nat.card V), (laterNeighbors G ord i).card ≤ d := by
  obtain ⟨ord₀, hord₀⟩ := hdeg.isDegenerate
  let ord : Fin (Nat.card V) ≃ V := Fin.revPerm.trans ord₀
  refine ⟨ord, fun i ↦ ?_⟩
  have hsub : (laterNeighbors G ord i).image ord₀.symm ⊆ G.earlierNeighborFinset ord₀ i.rev := by
    intro j hj; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hadj, hlt⟩ := mem_laterNeighbors.mp hw
    exact mem_earlierNeighborFinset.mpr
      ⟨by simpa [ord, Fin.revPerm] using Fin.rev_lt_rev.mpr hlt,
       by simpa [ord, Fin.revPerm] using hadj.symm⟩
  calc (laterNeighbors G ord i).card
      = ((laterNeighbors G ord i).image ord₀.symm).card :=
        (Finset.card_image_of_injective _ ord₀.symm.injective).symm
    _ ≤ #(G.earlierNeighborFinset ord₀ i.rev) := Finset.card_le_card hsub
    _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord₀ i.rev

/-- The earlier endpoint index of an edge `e` under vertex ordering `ord`. -/
def edgeMinIdx {G : SimpleGraph V} {n : ℕ} (ord : Fin n ≃ V) (e : G.edgeSet) : Fin n :=
  Sym2.lift ⟨fun a b ↦ min (ord.symm a) (ord.symm b), fun _ _ ↦ min_comm _ _⟩ e.1

/-- Definitional expansion of `edgeMinIdx`. -/
theorem edgeMinIdx_def {G : SimpleGraph V} {n : ℕ} (ord : Fin n ≃ V) (e : G.edgeSet) :
    edgeMinIdx ord e =
      Sym2.lift ⟨fun a b ↦ min (ord.symm a) (ord.symm b), fun _ _ ↦ min_comm _ _⟩ e.1 := (rfl)

@[simp]
theorem edgeMinIdx_mk {G : SimpleGraph V} {n : ℕ} (ord : Fin n ≃ V) {a b : V} (h : G.Adj a b) :
    edgeMinIdx ord ⟨s(a, b), h⟩ = min (ord.symm a) (ord.symm b) := (rfl)

/-- Every edge has a canonical representation `⟨s(ord i, u), h⟩` with `i < ord.symm u` and
`edgeMinIdx ord e = i`. -/
theorem exists_eq_mk_of_edge {G : SimpleGraph V} {n : ℕ} (ord : Fin n ≃ V) (e : G.edgeSet) :
    ∃ (i : Fin n) (u : V) (h : G.Adj (ord i) u),
      i < ord.symm u ∧ e = ⟨s(ord i, u), h⟩ ∧ edgeMinIdx ord e = i := by
  rcases e with ⟨e, he⟩; induction e with | h a b =>
  rw [mem_edgeSet] at he
  rcases lt_or_gt_of_ne (fun h ↦ he.ne (ord.symm.injective h)) with hlt | hlt
  · refine ⟨ord.symm a, b, by simpa using he, by simpa using hlt, Subtype.ext (by simp), ?_⟩
    change min (ord.symm a) (ord.symm b) = _; exact min_eq_left hlt.le
  · refine ⟨ord.symm b, a, by simpa using he.symm, by simpa using hlt,
      Subtype.ext (by simp [Sym2.eq_swap]), ?_⟩
    change min (ord.symm a) (ord.symm b) = _; rw [min_comm]; exact min_eq_left hlt.le

/-- Predicate that `eOrd` orders `G.edgeSet` by nondecreasing `edgeMinIdx ord`. -/
def IsEdgeMinOrder {G : SimpleGraph V} {n m : ℕ} (ord : Fin n ≃ V)
    (eOrd : Fin m ≃ G.edgeSet) : Prop :=
  ∀ k₁ k₂ : Fin m, k₁ < k₂ → edgeMinIdx ord (eOrd k₁) ≤ edgeMinIdx ord (eOrd k₂)

/-- Definitional expansion of `IsEdgeMinOrder`. -/
theorem isEdgeMinOrder_def {G : SimpleGraph V} {n m : ℕ} (ord : Fin n ≃ V)
    (eOrd : Fin m ≃ G.edgeSet) :
    IsEdgeMinOrder ord eOrd =
      (∀ k₁ k₂ : Fin m, k₁ < k₂ → edgeMinIdx ord (eOrd k₁) ≤ edgeMinIdx ord (eOrd k₂)) := (rfl)

@[simp, grind =]
theorem isEdgeMinOrder_iff {G : SimpleGraph V} {n m : ℕ} {ord : Fin n ≃ V}
    {eOrd : Fin m ≃ G.edgeSet} :
    IsEdgeMinOrder ord eOrd ↔
      ∀ k₁ k₂ : Fin m, k₁ < k₂ → edgeMinIdx ord (eOrd k₁) ≤ edgeMinIdx ord (eOrd k₂) := Iff.rfl

/-- Existence of an edge ordering respecting `edgeMinIdx ord`. -/
theorem exists_isEdgeMinOrder {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} (ord : Fin n ≃ V) :
    ∃ eOrd : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet, IsEdgeMinOrder ord eOrd := by
  let eqv := (Fintype.equivFin G.edgeSet).symm
  let f : Fin (Fintype.card G.edgeSet) → Fin n := fun k ↦ edgeMinIdx ord (eqv k)
  exact ⟨(Tuple.sort f).trans eqv, fun _ _ hlt ↦ Tuple.monotone_sort f hlt.le⟩

/-- Adding `(U.erase u₁).card` to the reduced codegree sum cancels `- 1` over `U.erase u₁`. -/
theorem laterNeighbors_erase_card_add_sum_sub_one {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {n : ℕ} {ord : Fin n ≃ V} {i : Fin n} {u₁ : V}
    (huv : G.Adj (ord i) u₁) :
    ((laterNeighbors G ord i).erase u₁).card +
        ∑ u ∈ (laterNeighbors G ord i).erase u₁,
          ((G.neighborFinset u₁ ∩ G.neighborFinset u).card - 1) =
      ∑ u ∈ (laterNeighbors G ord i).erase u₁,
        (G.neighborFinset u₁ ∩ G.neighborFinset u).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hia : G.Adj (ord i) u := (mem_laterNeighbors.mp (Finset.mem_of_mem_erase hu)).1
  have hpos : 1 ≤ (G.neighborFinset u₁ ∩ G.neighborFinset u).card := Finset.card_pos.mpr
    ⟨ord i, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₁ (ord i)).mpr huv.symm,
      (mem_neighborFinset G u (ord i)).mpr hia.symm⟩⟩; omega

/-- Core later-conflict bound: if every `f ∈ S` has `i ≤ edgeMinIdx ord f`, then `B`-conflicts
with `e = ⟨s(ord i, u₁), huv⟩` (`i < ord.symm u₁`) inside `S` split into star edges at `ord i`,
incident edges at `u₁`, and opposite edges on `4`-cycles. -/
theorem conflictBound_of_ge_minIdx {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {n : ℕ} (ord : Fin n ≃ V) {i : Fin n} {u₁ : V} (huv : G.Adj (ord i) u₁)
    (hiu : i < ord.symm u₁) (S : Set G.edgeSet) (hSmin : ∀ f ∈ S, i ≤ edgeMinIdx ord f) :
    ({f ∈ S | (bConflictGraph G).Adj ⟨s(ord i, u₁), huv⟩ f}).ncard ≤
      ({w ∈ (laterNeighbors G ord i : Set V) |
        ∃ h : G.Adj (ord i) w, (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {⟨s(ord i, u₁), huv⟩}}).ncard
        + (G.degree u₁ - 1) +
        ∑ u ∈ (laterNeighbors G ord i).erase u₁,
          ((G.neighborFinset u₁ ∩ G.neighborFinset u).card - 1) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let e : G.edgeSet := ⟨s(ord i, u₁), huv⟩
  let U : Finset V := laterNeighbors G ord i
  let T : Finset G.edgeSet := Finset.univ.filter fun f ↦ f ∈ S ∧ (bConflictGraph G).Adj e f
  let T₁ := T.filter fun f ↦ ord i ∈ f.1; let T₂ := T.filter fun f ↦ u₁ ∈ f.1
  let T₃ := T.filter fun f ↦ AreOppositeInFourCycle G e f
  have hT_sub : T ⊆ T₁ ∪ T₂ ∪ T₃ := fun f hf ↦ by
    rcases bConflictGraph_adj.mp (Finset.mem_filter.mp hf).2.2 with hl | ho
    · obtain ⟨_, x, hxe, hxf⟩ := lineGraph_adj_iff_exists.mp hl
      rcases (by simpa [e] using hxe : x = ord i ∨ x = u₁) with rfl | rfl <;>
        simp [T₁, T₂, hf, hxf]
    · simp [T₃, hf, ho]
  let W₁ : Finset V := U.filter fun w ↦
    ∃ h : G.Adj (ord i) w, (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {e}
  have hT₁_card : T₁.card ≤ W₁.card := by
    refine (Finset.card_le_card (t := W₁.image fun w ↦
      if h : G.Adj (ord i) w then ⟨s(ord i, w), h⟩ else e) fun f hf ↦ ?_).trans
      Finset.card_image_le
    obtain ⟨hfT, hmem⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfS, hadj⟩ := (Finset.mem_filter.mp hfT).2
    obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.mp hmem
    have hnw : G.Adj (ord i) w := (G.mem_edgeSet).mp (hfw ▸ f.2)
    have hfw_eq : f = ⟨s(ord i, w), hnw⟩ := Subtype.ext hfw
    have hmin : i ≤ min (ord.symm (ord i)) (ord.symm w) := by
      rw [← edgeMinIdx_mk ord hnw, ← hfw_eq]; exact hSmin f hfS
    have hlt : i < ord.symm w := lt_of_le_of_ne (le_trans hmin (min_le_right _ _))
      fun heq ↦ hnw.ne (by simpa using congrArg ord heq)
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨mem_laterNeighbors.mpr ⟨hnw, hlt⟩, hnw,
      hfw_eq ▸ hfS, hfw_eq ▸ (bConflictGraph G).ne_of_adj hadj |>.symm⟩, by simp [hnw, hfw_eq]⟩
  have hT₂_card : T₂.card ≤ G.degree u₁ - 1 := by
    have hsub : T₂ ⊆ (G.neighborFinset u₁ \ {ord i}).image fun z ↦
        if h : G.Adj u₁ z then ⟨s(u₁, z), h⟩ else e := by
      intro f hf; obtain ⟨hfT, hmem⟩ := Finset.mem_filter.mp hf
      have hne : f ≠ e := (bConflictGraph G).ne_of_adj (Finset.mem_filter.mp hfT).2.2 |>.symm
      obtain ⟨z, hfz⟩ := Sym2.mem_iff_exists.mp hmem
      have hzu : G.Adj u₁ z := (G.mem_edgeSet).mp (hfz ▸ f.2)
      refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u₁ z).mpr hzu,
        Finset.notMem_singleton.mpr fun hz ↦ hne (Subtype.ext (by rw [hfz, hz, Sym2.eq_swap]))⟩,
        by simp [hzu, Subtype.ext_iff, hfz]⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((mem_neighborFinset G u₁ (ord i)).mpr huv.symm)),
      Finset.card_singleton, card_neighborFinset_eq_degree]
  have hT₃_card : T₃.card ≤
      ∑ u ∈ U.erase u₁, ((G.neighborFinset u₁ ∩ G.neighborFinset u).card - 1) := by
    have hsub : T₃ ⊆ (U.erase u₁).biUnion fun a ↦
        ((G.neighborFinset u₁ ∩ G.neighborFinset a).erase (ord i)).image fun b ↦
          if h : G.Adj a b then ⟨s(a, b), h⟩ else e := by
      intro f hf; obtain ⟨hfT, ho⟩ := Finset.mem_filter.mp hf
      obtain ⟨a, b, hia, hau, hub, hbi, hfab⟩ := (areOppositeInFourCycle_mk_iff huv f).mp ho
      have hab : G.Adj a b := (G.mem_edgeSet).mp (hfab ▸ f.2)
      have hmin : i ≤ min (ord.symm a) (ord.symm b) := by
        simpa [edgeMinIdx_def, hfab] using hSmin f (Finset.mem_filter.mp hfT).2.1
      have hia_lt : i < ord.symm a := lt_of_le_of_ne (le_trans hmin (min_le_left _ _))
        fun heq ↦ hia.ne (by simpa using congrArg ord heq)
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr
        ⟨hau, mem_laterNeighbors.mpr ⟨hia, hia_lt⟩⟩, Finset.mem_image.mpr ⟨b,
          Finset.mem_erase.mpr ⟨hbi, Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G u₁ b).mpr hub, (mem_neighborFinset G a b).mpr hab⟩⟩,
          by simp [hab, Subtype.ext_iff, hfab]⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum
      fun a ha ↦ Finset.card_image_le.trans_eq ?_))
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G u₁ (ord i)).mpr huv.symm, (mem_neighborFinset G a (ord i)).mpr
        ((mem_laterNeighbors.mp (Finset.mem_of_mem_erase ha)).1.symm)⟩)]
  rw [show ({f ∈ S | (bConflictGraph G).Adj e f}).ncard = T.card from by
      rw [← Set.ncard_coe_finset]; congr 1; ext f; simp [T],
    show ({w ∈ (U : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {e}}).ncard = W₁.card from by
      rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [W₁]]
  exact (Finset.card_le_card hT_sub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hT₁_card hT₂_card)) hT₃_card

/-- Subset-refined later-conflict lemma (`\label{lem:later-conflict}`, subset form). -/
theorem laterConflictBound_subset {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype G.edgeSet] {n : ℕ} (ord : Fin n ≃ V)
    {eOrd : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet} (heOrd : IsEdgeMinOrder ord eOrd)
    (S : Set G.edgeSet) {k : Fin (Fintype.card G.edgeSet)} {i : Fin n} {u₁ : V}
    (huv : G.Adj (ord i) u₁) (hiu : i < ord.symm u₁) (heq : eOrd k = ⟨s(ord i, u₁), huv⟩) :
    ({f ∈ S | (bConflictGraph G).Adj (eOrd k) f ∧ k < eOrd.symm f}).ncard ≤
      ({w ∈ (laterNeighbors G ord i : Set V) |
        ∃ h : G.Adj (ord i) w, (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {eOrd k}}).ncard
        + (G.degree u₁ - 1) +
        ∑ u ∈ (laterNeighbors G ord i).erase u₁,
          ((G.neighborFinset u₁ ∩ G.neighborFinset u).card - 1) := by
  let S' : Set G.edgeSet := {f ∈ S | k < eOrd.symm f}
  have hS'min : ∀ f ∈ S', i ≤ edgeMinIdx ord f := fun f ⟨_, hlt⟩ ↦ by
    have hle := heOrd k (eOrd.symm f) hlt
    rwa [eOrd.apply_symm_apply, heq, edgeMinIdx_mk, ord.symm_apply_apply, min_eq_left hiu.le] at hle
  rw [show {f ∈ S | (bConflictGraph G).Adj (eOrd k) f ∧ k < eOrd.symm f} =
      {f ∈ S' | (bConflictGraph G).Adj ⟨s(ord i, u₁), huv⟩ f} from by
    ext f; simp only [Set.mem_ofPred_eq, S', heq]; tauto]
  refine (conflictBound_of_ge_minIdx ord huv hiu S' hS'min).trans ?_
  have hsub : {w ∈ (laterNeighbors G ord i : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S' \ {⟨s(ord i, u₁), huv⟩}} ⊆
      {w ∈ (laterNeighbors G ord i : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {eOrd k}} := by
    rintro w ⟨hwU, h, ⟨hfS, _⟩, hne⟩; exact ⟨hwU, h, hfS, fun heq' ↦ hne (heq'.trans heq)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_le_ncard hsub
    ((laterNeighbors G ord i).finite_toSet.subset fun _ hx ↦ hx.1)) _) _

/-- Lemma (`\label{lem:later-conflict}`): specialization of `laterConflictBound_subset` to
`S = Set.univ`, giving `d_G(u₁) - 1 + ∑ |N_G(u₁) ∩ N_G(u)|`. -/
theorem lem_later_conflict {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] {n : ℕ} (ord : Fin n ≃ V)
    {eOrd : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet} (heOrd : IsEdgeMinOrder ord eOrd)
    {k : Fin (Fintype.card G.edgeSet)} {i : Fin n} {u₁ : V} (huv : G.Adj (ord i) u₁)
    (hiu : i < ord.symm u₁) (heq : eOrd k = ⟨s(ord i, u₁), huv⟩) :
    ({f : G.edgeSet | (bConflictGraph G).Adj (eOrd k) f ∧ k < eOrd.symm f}).ncard ≤
      (G.degree u₁ - 1) +
        ∑ u ∈ (laterNeighbors G ord i).erase u₁,
          (G.neighborFinset u₁ ∩ G.neighborFinset u).card := by
  have hW_sub : {w ∈ (laterNeighbors G ord i : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ (Set.univ : Set G.edgeSet) \ {eOrd k}} ⊆
      ((laterNeighbors G ord i).erase u₁ : Set V) := by
    rintro w ⟨hwU, h, _, hne⟩
    refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hwu ↦ hne ?_, hwU⟩)
    exact Set.mem_singleton_iff.mpr (Subtype.ext (by subst hwu; exact heq ▸ rfl))
  have hW_le := (Set.ncard_le_ncard hW_sub
    ((laterNeighbors G ord i).erase u₁).finite_toSet).trans_eq (Set.ncard_coe_finset _)
  have hsum_eq := laterNeighbors_erase_card_add_sum_sub_one huv (ord := ord)
  rw [show {f : G.edgeSet | (bConflictGraph G).Adj (eOrd k) f ∧ k < eOrd.symm f} =
      {f ∈ (Set.univ : Set G.edgeSet) | (bConflictGraph G).Adj (eOrd k) f ∧ k < eOrd.symm f}
      from by ext f; simp]
  refine (laterConflictBound_subset ord heOrd Set.univ huv hiu heq).trans ?_
  have hbd := Nat.add_le_add_right (Nat.add_le_add_right hW_le (G.degree u₁ - 1))
    (∑ u ∈ (laterNeighbors G ord i).erase u₁,
      ((G.neighborFinset u₁ ∩ G.neighborFinset u).card - 1)); omega

/-- If `G` is `d`-subgraph-degenerate with `G.maxDegree ≤ Δ`, then `bConflictGraph G` is
`(Δ - 1 + (d - 1) * maxCodegree G)`-degenerate. -/
theorem isDegenerate_bConflictGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d Δ : ℕ} (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ) :
    (bConflictGraph G).IsDegenerate (Δ - 1 + (d - 1) * maxCodegree G) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨ord, hord⟩ := exists_laterNeighbors_card_le hdeg
  obtain ⟨eOrd, heOrd⟩ := exists_isEdgeMinOrder (G := G) ord
  let eOrdRev : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet := Fin.revPerm.trans eOrd
  refine isDegenerate_iff_exists_equiv_fin.mpr ⟨Fintype.card G.edgeSet, eOrdRev, fun k' ↦ ?_⟩
  let k := k'.rev; obtain ⟨i, u₁, huv, hiu, heq, _⟩ := exists_eq_mk_of_edge ord (eOrd k)
  have hsub : (fun j : Fin (Fintype.card G.edgeSet) ↦ eOrdRev j) ''
      {j : Fin (Fintype.card G.edgeSet) | j < k' ∧
        (bConflictGraph G).Adj (eOrdRev j) (eOrdRev k')} ⊆
      {f : G.edgeSet | (bConflictGraph G).Adj (eOrd k) f ∧ k < eOrd.symm f} := by
    rintro _ ⟨j, ⟨hj, hadj⟩, rfl⟩
    refine ⟨by simpa [eOrdRev, Fin.revPerm, k] using hadj.symm, ?_⟩
    change k'.rev < eOrd.symm (eOrd j.rev); rw [eOrd.symm_apply_apply]; exact Fin.rev_lt_rev.mpr hj
  have hU_card : ((laterNeighbors G ord i).erase u₁).card ≤ d - 1 := by
    rw [Finset.card_erase_of_mem (mem_laterNeighbors.mpr ⟨huv, hiu⟩)]
    exact Nat.sub_le_sub_right (hord i) 1
  have hsum_le : ∑ u ∈ (laterNeighbors G ord i).erase u₁,
      (G.neighborFinset u₁ ∩ G.neighborFinset u).card ≤ (d - 1) * maxCodegree G :=
    (Finset.sum_le_sum fun u hu ↦ codegree_le_maxCodegree (Finset.ne_of_mem_erase hu).symm).trans
      (by simpa [Finset.sum_const, smul_eq_mul] using Nat.mul_le_mul_right _ hU_card)
  rw [← Set.ncard_image_of_injective _ eOrdRev.injective]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((lem_later_conflict ord heOrd huv hiu heq).trans (Nat.add_le_add
      (Nat.sub_le_sub_right ((G.degree_le_maxDegree u₁).trans hΔ) 1) hsum_le))

end LaterConflicts

/-! ### 2. Degeneracy–Codegree Bound and Near-Core Stability -/
section DegeneracyBounds
variable {V : Type*}

/-- Theorems (`\label{thm:deg-codeg}`, `\label{thm:deg-codeg-intro}`): for `1 ≤ d ≤ Δ`, every
finite simple `d`-degenerate graph `G` with `G.maxDegree ≤ Δ` satisfies
`bChromaticNumber G ≤ Δ + (d - 1) * maxCodegree G ≤ d * Δ`. -/
theorem thm_deg_codeg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d Δ : ℕ}
    (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ) :
    bChromaticNumber G ≤ Δ + (d - 1) * maxCodegree G ∧
      Δ + (d - 1) * maxCodegree G ≤ d * Δ := by
  have h1 : 1 ≤ Δ := hd.trans hdΔ
  have hcol : (bConflictGraph G).Colorable (Δ + (d - 1) * maxCodegree G) := by
    rw [show Δ + (d - 1) * maxCodegree G = (Δ - 1 + (d - 1) * maxCodegree G) + 1 by omega]
    exact (isDegenerate_bConflictGraph hdeg hΔ).colorable_of_finite
  have hcod : maxCodegree G ≤ Δ := (maxCodegree_le_maxDegree G).trans hΔ
  have hle₂ : Δ + (d - 1) * maxCodegree G ≤ d * Δ := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    calc Δ + m * maxCodegree G ≤ Δ + m * Δ := Nat.add_le_add_left (Nat.mul_le_mul_left m hcod) Δ
      _ = (m + 1) * Δ := by simp [Nat.add_mul, Nat.add_comm]
  exact ⟨(isBColorable_iff_colorable_bConflictGraph.mpr hcol).bChromaticNumber_le, hle₂⟩

/-- Theorem (`\label{thm:near-core}`, `\label{eq:deficiency-certificate}`): near equality
`d * Δ - s ≤ bChromaticNumber G` (`1 ≤ d ≤ Δ`, `0 ≤ s < Δ`) forces a vertex `v` with `d`
later neighbors `U` and a neighbor `u₁ ∈ U` satisfying the deficiency certificate, hence at
least `Δ - s` common neighbors and a copy of `K_{d, Δ - s}`. -/
theorem thm_near_core [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d Δ s : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (hsΔ : s < Δ) (hdeg : G.IsSubgraphDegenerate d)
    (hΔ : G.maxDegree ≤ Δ) (hb : d * Δ - s ≤ bChromaticNumber G) :
    ∃ v : V, ∃ U : Finset V, U.card = d ∧ (∀ u ∈ U, G.Adj v u) ∧ ∃ u₁ ∈ U,
      d * (Δ - G.degree u₁) +
        ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ \ G.neighborFinset u).card ≤ s ∧
      Δ - s ≤ (Finset.univ.filter fun w ↦ ∀ u ∈ U, G.Adj u w).card ∧
      completeBipartiteGraph (Fin d) (Fin (Δ - s)) ⊑ G := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hq_pos : 1 ≤ bChromaticNumber G := by have : Δ ≤ d * Δ := Nat.le_mul_of_pos_left Δ hd; omega
  obtain ⟨S, hJ⟩ := exists_induce_isVertexCritical (chromaticNumber_bConflictGraph_of_finite G)
  have hS_ne : S.Nonempty := (hJ.connected hq_pos).nonempty.elim fun x ↦ ⟨x.1, x.2⟩
  obtain ⟨ord, hord⟩ := exists_laterNeighbors_card_le hdeg
  obtain ⟨eOrd, heOrd⟩ := exists_isEdgeMinOrder (G := G) ord
  let K := Finset.univ.filter fun k : Fin (Fintype.card G.edgeSet) ↦ eOrd k ∈ S
  have hKne : K.Nonempty :=
    let ⟨e, he⟩ := hS_ne; ⟨eOrd.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩
  let k₀ := K.min' hKne
  have hk₀S : eOrd k₀ ∈ S := (Finset.mem_filter.mp (Finset.min'_mem K hKne)).2
  obtain ⟨i, u₁, huv, hiu, heq, _⟩ := exists_eq_mk_of_edge ord (eOrd k₀)
  have hu₁U : u₁ ∈ laterNeighbors G ord i := mem_laterNeighbors.mpr ⟨huv, hiu⟩
  have hSmin : ∀ f ∈ S, i ≤ edgeMinIdx ord f := fun f hf ↦ by
    have hk_le : k₀ ≤ eOrd.symm f := Finset.min'_le K (eOrd.symm f)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩)
    have hle : edgeMinIdx ord (eOrd k₀) ≤ edgeMinIdx ord f := by
      rcases eq_or_lt_of_le hk_le with heqk | hltk
      · rw [heqk, eOrd.apply_symm_apply]
      · simpa using heOrd k₀ (eOrd.symm f) hltk
    rwa [heq, edgeMinIdx_mk, ord.symm_apply_apply, min_eq_left hiu.le] at hle
  have hdegJ_eq : ((bConflictGraph G).induce S).degree ⟨eOrd k₀, hk₀S⟩ =
      ({f ∈ S | (bConflictGraph G).Adj ⟨s(ord i, u₁), huv⟩ f}).ncard := by
    rw [← ncard_neighborSet]
    have himg : Subtype.val '' ((bConflictGraph G).induce S).neighborSet ⟨eOrd k₀, hk₀S⟩ =
        {f ∈ S | (bConflictGraph G).Adj ⟨s(ord i, u₁), huv⟩ f} := by
      ext f; refine ⟨fun ⟨⟨_, hf'⟩, hadj, hval⟩ ↦ ?_, fun ⟨hfS, hadj⟩ ↦ ⟨⟨f, hfS⟩, ?_, rfl⟩⟩
      · subst hval; exact ⟨hf', heq ▸ hadj⟩
      · simpa [heq] using hadj
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hW_le : ({w ∈ (laterNeighbors G ord i : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {⟨s(ord i, u₁), huv⟩}}).ncard ≤
      ((laterNeighbors G ord i).erase u₁).card := by
    have hsub : {w ∈ (laterNeighbors G ord i : Set V) | ∃ h : G.Adj (ord i) w,
        (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {⟨s(ord i, u₁), huv⟩}} ⊆
        ((laterNeighbors G ord i).erase u₁ : Set V) := fun w ⟨hwU, h, _, hne⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun hwu ↦ hne (Set.mem_singleton_iff.mpr (Subtype.ext (by subst hwu; rfl))), hwU⟩)
    exact (Set.ncard_le_ncard hsub ((laterNeighbors G ord i).erase u₁).finite_toSet).trans_eq
      (Set.ncard_coe_finset _)
  have hsum_eq := laterNeighbors_erase_card_add_sum_sub_one huv (ord := ord)
  have hdegJ := hJ.sub_one_le_degree ⟨eOrd k₀, hk₀S⟩
  have hmain_le : d * Δ - s ≤ G.degree u₁ +
      ∑ u ∈ (laterNeighbors G ord i).erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset u).card := by
    have hbd := (conflictBound_of_ge_minIdx ord huv hiu S hSmin).trans
      (Nat.add_le_add_right (Nat.add_le_add_right hW_le _) _)
    have hu₁_pos : 1 ≤ G.degree u₁ := huv.symm.degree_pos_left
    rw [hdegJ_eq] at hdegJ; omega
  let U := laterNeighbors G ord i
  have hdu₁_le : G.degree u₁ ≤ Δ := (G.degree_le_maxDegree u₁).trans hΔ
  have hr_le : U.card ≤ d := hord i
  have hr_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u₁, hu₁U⟩
  have hU_erase : (U.erase u₁).card = U.card - 1 := Finset.card_erase_of_mem hu₁U
  have hsum_Δ : Δ + ∑ _ ∈ U.erase u₁, Δ = U.card * Δ := by
    obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
    rw [Finset.sum_const, hU_erase, hm, Nat.add_sub_cancel, smul_eq_mul, Nat.add_one_mul,
      Nat.add_comm]
  have hs1 : ∑ u ∈ U.erase u₁, (Δ - (G.neighborFinset u₁ ∩ G.neighborFinset u).card) +
      ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset u).card = ∑ _ ∈ U.erase u₁, Δ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel
      ((Finset.card_le_card Finset.inter_subset_left).trans hdu₁_le)
  have hdU : (d - U.card) * Δ + U.card * Δ = d * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr_le]
  have hdef_raw : (d - U.card) * Δ + (Δ - G.degree u₁) +
      ∑ u ∈ U.erase u₁, (Δ - (G.neighborFinset u₁ ∩ G.neighborFinset u).card) ≤ s := by
    change d * Δ - s ≤ G.degree u₁ +
      ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset u).card at hmain_le; omega
  have hU_card : U.card = d := by
    by_contra hne; have : Δ ≤ (d - U.card) * Δ := Nat.le_mul_of_pos_left Δ (by omega); omega
  have hsdiff_eq : ∀ u : V, Δ - (G.neighborFinset u₁ ∩ G.neighborFinset u).card =
      (Δ - G.degree u₁) + (G.neighborFinset u₁ \ G.neighborFinset u).card := fun u ↦ by
    have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) (G.neighborFinset u)
    rw [card_neighborFinset_eq_degree] at h1; omega
  have hcert : d * (Δ - G.degree u₁) +
      ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ \ G.neighborFinset u).card ≤ s := by
    have hsum_rew : ∑ u ∈ U.erase u₁, (Δ - (G.neighborFinset u₁ ∩ G.neighborFinset u).card) =
        (d - 1) * (Δ - G.degree u₁) +
          ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ \ G.neighborFinset u).card := by
      simp_rw [hsdiff_eq, Finset.sum_add_distrib, Finset.sum_const, hU_erase, hU_card, smul_eq_mul]
    have hd_split : d * (Δ - G.degree u₁) = (Δ - G.degree u₁) + (d - 1) * (Δ - G.degree u₁) := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩; simp [Nat.add_one_mul, Nat.add_comm]
    rw [hsum_rew] at hdef_raw; omega
  let C : Finset V := Finset.univ.filter fun w ↦ ∀ u ∈ U, G.Adj u w
  have hC_sub : G.neighborFinset u₁ \
      (U.erase u₁).biUnion (fun u ↦ G.neighborFinset u₁ \ G.neighborFinset u) ⊆ C := by
    intro w hw; obtain ⟨hw₁, hw_not⟩ := Finset.mem_sdiff.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦ ?_⟩
    by_cases hequ : u = u₁
    · exact hequ ▸ (mem_neighborFinset G u₁ w).mp hw₁
    · by_contra hnadj; exact hw_not (Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hequ, hu⟩,
        Finset.mem_sdiff.mpr ⟨hw₁, fun hm ↦ hnadj ((mem_neighborFinset G u w).mp hm)⟩⟩)
  have hC_card : Δ - s ≤ C.card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset u₁)
      (t := (U.erase u₁).biUnion (fun u ↦ G.neighborFinset u₁ \ G.neighborFinset u))
    have h2 := Finset.card_biUnion_le (s := U.erase u₁)
      (t := fun u ↦ G.neighborFinset u₁ \ G.neighborFinset u)
    have h3 := Finset.card_le_card hC_sub; rw [card_neighborFinset_eq_degree] at h1
    have h4 : Δ - G.degree u₁ ≤ d * (Δ - G.degree u₁) := Nat.le_mul_of_pos_left _ hd; omega
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hC_card
  exact ⟨ord i, U, hU_card, fun u hu ↦ (mem_laterNeighbors.mp hu).1, u₁, hu₁U, hcert, hC_card,
    completeBipartiteGraph_isContained_iff.mpr ⟨U, C', by simpa using hU_card,
      by simpa using hC'card, fun u hu w hw ↦ (Finset.mem_filter.mp (hC'sub hw)).2 u hu⟩⟩

/-- Corollary (`\label{cor:deg-equality}`): three-way equivalence characterizing equality
`bChromaticNumber G = d * Δ` for finite simple `d`-degenerate graphs with `G.maxDegree ≤ Δ`. -/
theorem cor_deg_equality [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d Δ : ℕ}
    (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ) :
    [ bChromaticNumber G = d * Δ, completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G,
      ∃ X Y : Finset V, d ≤ X.card ∧ Y.card = Δ ∧
        ∀ x ∈ X, G.degree x = Δ ∧ G.neighborFinset x = Y ].TFAE := by
  classical
  have h12 : bChromaticNumber G = d * Δ → completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G := fun h ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := thm_near_core hd hdΔ (hd.trans hdΔ) hdeg hΔ (by omega)
    simpa using hc
  have h23 : completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G →
      ∃ X Y : Finset V, d ≤ X.card ∧ Y.card = Δ ∧
        ∀ x ∈ X, G.degree x = Δ ∧ G.neighborFinset x = Y := fun h ↦ by
    obtain ⟨X, Y, hXc, hYc, hcomp⟩ := completeBipartiteGraph_isContained_iff.mp h
    have hXc' : X.card = d := by simpa using hXc
    have hYc' : Y.card = Δ := by simpa using hYc
    refine ⟨X, Y, hXc'.ge, hYc', fun x hx ↦ ?_⟩
    have hsub : Y ⊆ G.neighborFinset x := fun y hy ↦ (mem_neighborFinset G x y).mpr (hcomp hx hy)
    have hdeg_eq : G.degree x = Δ := le_antisymm ((G.degree_le_maxDegree x).trans hΔ) <| by
      rw [← card_neighborFinset_eq_degree, ← hYc']; exact Finset.card_le_card hsub
    exact ⟨hdeg_eq, (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hdeg_eq, hYc'])).symm⟩
  have h31 : (∃ X Y : Finset V, d ≤ X.card ∧ Y.card = Δ ∧
      ∀ x ∈ X, G.degree x = Δ ∧ G.neighborFinset x = Y) → bChromaticNumber G = d * Δ := by
    rintro ⟨X, Y, hXc, hYc, hXY⟩
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hXc
    have hcopy : completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G :=
      completeBipartiteGraph_isContained_iff.mpr ⟨X', Y, by simpa using hX'card, by simpa using hYc,
        fun x hx y hy ↦ (mem_neighborFinset G x y).mp ((hXY x (hX'sub hx)).2 ▸ hy)⟩
    have hlo : d * Δ ≤ bChromaticNumber G := by
      simpa [bChromaticNumber_completeBipartiteGraph] using bChromaticNumber_le_of_isContained hcopy
    have hhi := (thm_deg_codeg hd hdΔ hdeg hΔ).1.trans (thm_deg_codeg hd hdΔ hdeg hΔ).2; omega
  tfae_have 1 → 2 := h12; tfae_have 2 → 3 := h23; tfae_have 3 → 1 := h31; tfae_finish

/-- Attainment for `\label{cor:deg-equality}`: `K_{d, Δ}` (`1 ≤ d ≤ Δ`) is `d`-degenerate,
has maximum degree `Δ`, and has `B`-chromatic index `d * Δ`. -/
theorem cor_deg_equality_attainment {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ)
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin Δ)).Adj] :
    (completeBipartiteGraph (Fin d) (Fin Δ)).IsSubgraphDegenerate d ∧
      (completeBipartiteGraph (Fin d) (Fin Δ)).maxDegree = Δ ∧
      bChromaticNumber (completeBipartiteGraph (Fin d) (Fin Δ)) = d * Δ :=
  ⟨(isDegenerate_completeBipartiteGraph d Δ).isSubgraphDegenerate,
    maxDegree_completeBipartiteGraph hd hdΔ, bChromaticNumber_completeBipartiteGraph d Δ⟩

/-- Corollary (`\label{cor:false-twin-stability}`): when `s < d ≤ Δ`, near equality
`d * Δ - s ≤ bChromaticNumber G` yields `u₁` of degree `Δ`, deficiency sums `≤ s` and `≤ 2 * s`,
at least `d - s` false twins of `u₁` of degree `Δ`, and copies of `K_{d - s, Δ}` and
`K_{d, Δ - s}`. -/
theorem cor_false_twin_stability [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d Δ s : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (hsd : s < d)
    (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ) (hb : d * Δ - s ≤ bChromaticNumber G) :
    ∃ v : V, ∃ U : Finset V, U.card = d ∧ (∀ u ∈ U, G.Adj v u) ∧ ∃ u₁ ∈ U,
      G.degree u₁ = Δ ∧
      ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ \ G.neighborFinset u).card ≤ s ∧
      ∑ u ∈ U.erase u₁, (symmDiff (G.neighborFinset u₁) (G.neighborFinset u)).card ≤ 2 * s ∧
      d - s ≤ ({u ∈ (U : Set V) | G.degree u = Δ ∧ IsFalseTwin G u₁ u}).ncard ∧
      completeBipartiteGraph (Fin (d - s)) (Fin Δ) ⊑ G ∧
      completeBipartiteGraph (Fin d) (Fin (Δ - s)) ⊑ G := by
  classical
  obtain ⟨v, U, hUc, hUv, u₁, hu₁U, hcert, _, hKds⟩ :=
    thm_near_core hd hdΔ (hsd.trans_le hdΔ) hdeg hΔ hb
  have hdu₁_le : G.degree u₁ ≤ Δ := (G.degree_le_maxDegree u₁).trans hΔ
  have hdu₁ : G.degree u₁ = Δ := by
    by_contra hne; have : d ≤ d * (Δ - G.degree u₁) := Nat.le_mul_of_pos_right d (by omega); omega
  have hsum_le : ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ \ G.neighborFinset u).card ≤ s := by
    simpa [hdu₁] using hcert
  have hsymm_sum :
      ∑ u ∈ U.erase u₁, (symmDiff (G.neighborFinset u₁) (G.neighborFinset u)).card ≤ 2 * s := by
    refine (Finset.sum_le_sum fun u _ ↦ ?_).trans
      (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 hsum_le)
    have hsd : (symmDiff (G.neighborFinset u₁) (G.neighborFinset u)).card =
        (G.neighborFinset u₁ \ G.neighborFinset u).card +
          (G.neighborFinset u \ G.neighborFinset u₁).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) (G.neighborFinset u)
    have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset u₁)
    rw [Finset.inter_comm, card_neighborFinset_eq_degree, hdu₁] at h1
    rw [card_neighborFinset_eq_degree] at h2
    have hdu : G.degree u ≤ Δ := (G.degree_le_maxDegree u).trans hΔ; omega
  let T := U.filter fun u ↦ G.degree u = Δ ∧ IsFalseTwin G u₁ u
  have hT_card : d - s ≤ T.card := by
    have hbad : ∀ u ∈ U \ T,
        1 ≤ (G.neighborFinset u₁ \ G.neighborFinset u).card ∧ u ∈ U.erase u₁ := by
      intro u hu; obtain ⟨huU, huT⟩ := Finset.mem_sdiff.mp hu
      have hne : u ≠ u₁ := by
        rintro rfl; exact huT (Finset.mem_filter.mpr ⟨huU, hdu₁, isFalseTwin_iff.mpr rfl⟩)
      refine ⟨?_, Finset.mem_erase.mpr ⟨hne, huU⟩⟩; by_contra hzero
      have hsub : G.neighborFinset u₁ ⊆ G.neighborFinset u :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
      have hdu : G.degree u = Δ := le_antisymm ((G.degree_le_maxDegree u).trans hΔ) <| by
        rw [← card_neighborFinset_eq_degree, ← hdu₁, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      have heq_fin : G.neighborFinset u₁ = G.neighborFinset u := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdu, hdu₁])
      exact huT (Finset.mem_filter.mpr ⟨huU, hdu, isFalseTwin_iff.mpr <| by
        ext z; simpa [mem_neighborFinset] using Finset.ext_iff.mp heq_fin z⟩)
    have hle_sum : (U \ T).card ≤
        ∑ u ∈ U.erase u₁, (G.neighborFinset u₁ \ G.neighborFinset u).card :=
      (by simp : (U \ T).card = ∑ _ ∈ U \ T, 1).trans_le
        ((Finset.sum_le_sum fun u hu ↦ (hbad u hu).1).trans
          (Finset.sum_le_sum_of_subset fun u hu ↦ (hbad u hu).2))
    have hsplit : (U \ T).card + T.card = U.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U)
    omega
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hT_card
  have hKsd : completeBipartiteGraph (Fin (d - s)) (Fin Δ) ⊑ G := by
    rw [completeBipartiteGraph_isContained_iff]
    refine ⟨X, G.neighborFinset u₁, by simpa using hXcard,
      by simpa [card_neighborFinset_eq_degree] using hdu₁, fun x hx y hy ↦ ?_⟩
    have htwin := (Finset.mem_filter.mp (hXsub hx)).2.2
    change y ∈ G.neighborSet x; rw [← isFalseTwin_iff.mp htwin]; simpa [mem_neighborFinset] using hy
  have hT_ncard : ({u ∈ (U : Set V) | G.degree u = Δ ∧ IsFalseTwin G u₁ u}).ncard = T.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [T]
  exact ⟨v, U, hUc, hUv, u₁, hu₁U, hdu₁, hsum_le, hsymm_sum, hT_ncard ▸ hT_card, hKsd, hKds⟩

/-- Theorem (`\label{thm:near-core-intro}`): summary stability theorem from the introduction. -/
theorem thm_near_core_intro [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d Δ s : ℕ}
    (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (hsΔ : s < Δ) (hdeg : G.IsSubgraphDegenerate d)
    (hΔ : G.maxDegree ≤ Δ) (hb : d * Δ - s ≤ bChromaticNumber G) :
    completeBipartiteGraph (Fin d) (Fin (Δ - s)) ⊑ G ∧
      (s < d → completeBipartiteGraph (Fin (d - s)) (Fin Δ) ⊑ G) := by
  classical
  refine ⟨?_, fun hsd ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hcopy⟩ := thm_near_core hd hdΔ hsΔ hdeg hΔ hb; exact hcopy
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hcopy, _⟩ :=
      cor_false_twin_stability hd hdΔ hsd hdeg hΔ hb; exact hcopy

/-- Corollary (`\label{cor:one-defect}`): one-defect structure when `2 ≤ d ≤ Δ` and
`bChromaticNumber G = d * Δ - 1`. -/
theorem cor_one_defect [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d Δ : ℕ} (hd : 2 ≤ d) (hdΔ : d ≤ Δ) (hdeg : G.IsSubgraphDegenerate d)
    (hΔ : G.maxDegree ≤ Δ) (hb : bChromaticNumber G = d * Δ - 1) :
    ∃ X Y : Finset V, ∃ u_star : V, u_star ∉ X ∧ X.card = d - 1 ∧ Y.card = Δ ∧
      (∀ x ∈ X, G.neighborFinset x = Y) ∧ (Y \ G.neighborFinset u_star).card = 1 ∧
      (G.neighborFinset u_star \ Y).card ≤ 1 ∧
      completeBipartiteGraph (Fin d) (Fin (Δ - 1)) ⊑ G := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, U, hUc, _, u₁, hu₁U, hdu₁, hsum_le, _, _, _, hKdΔ1⟩ :=
    cor_false_twin_stability hd1 hdΔ (by omega : 1 < d) hdeg hΔ (by omega)
  let Y := G.neighborFinset u₁
  have hYc : Y.card = Δ := by rw [card_neighborFinset_eq_degree, hdu₁]
  have hfill : ∀ u ∈ U, (Y \ G.neighborFinset u).card = 0 → G.neighborFinset u = Y :=
    fun u _ h0 ↦ (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
      (by rw [card_neighborFinset_eq_degree, hYc]; exact (G.degree_le_maxDegree u).trans hΔ)).symm
  have hex_pos : ∃ u_star ∈ U.erase u₁, 0 < (Y \ G.neighborFinset u_star).card := by
    by_contra hno; push Not at hno
    have hall : ∀ u ∈ U, G.neighborFinset u = Y := fun u hu ↦ by
      by_cases heq : u = u₁
      · rw [heq]
      · exact hfill u hu (Nat.le_zero.mp (hno u (Finset.mem_erase.mpr ⟨heq, hu⟩)))
    have hK : completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G :=
      completeBipartiteGraph_isContained_iff.mpr ⟨U, Y, by simpa using hUc, by simpa using hYc,
        fun u hu y hy ↦ (mem_neighborFinset G u y).mp ((hall u hu) ▸ hy)⟩
    have hEq := ((cor_deg_equality hd1 hdΔ hdeg hΔ).out 2 1).mp hK
    have hpos : 1 ≤ d * Δ := Nat.mul_pos hd1 (hd1.trans hdΔ); omega
  obtain ⟨u_star, hu_star_er, hu_star_pos⟩ := hex_pos
  have hu_star_eq1 : (Y \ G.neighborFinset u_star).card = 1 := by
    have hle1 : (Y \ G.neighborFinset u_star).card ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu_star_er).trans hsum_le; omega
  let X := U.erase u_star
  have hX_nbr : ∀ x ∈ X, G.neighborFinset x = Y := fun x hx ↦ by
    have hxU := Finset.mem_of_mem_erase hx
    by_cases hxu₁ : x = u₁
    · rw [hxu₁]
    · have hxer : x ∈ U.erase u₁ := Finset.mem_erase.mpr ⟨hxu₁, hxU⟩
      have hsub2 : ({x, u_star} : Finset V) ⊆ U.erase u₁ := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxer
        · rw [Finset.mem_singleton.mp hz']; exact hu_star_er
      have hsum_split : (Y \ G.neighborFinset x).card + (Y \ G.neighborFinset u_star).card ≤ 1 := by
        simpa [Finset.sum_pair (Finset.mem_erase.mp hx).1] using
          (Finset.sum_le_sum_of_subset hsub2).trans hsum_le
      exact hfill x hxU (by omega)
  have hback : (G.neighborFinset u_star \ Y).card ≤ 1 := by
    have h1 := Finset.card_sdiff_add_card_inter Y (G.neighborFinset u_star)
    have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset u_star) Y
    rw [Finset.inter_comm, hYc, hu_star_eq1] at h1; rw [card_neighborFinset_eq_degree] at h2
    have hdu : G.degree u_star ≤ Δ := (G.degree_le_maxDegree u_star).trans hΔ; omega
  exact ⟨X, Y, u_star, Finset.notMem_erase u_star U,
    by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hu_star_er), hUc],
    hYc, hX_nbr, hu_star_eq1, hback, hKdΔ1⟩

end DegeneracyBounds

/-! ### 3. $K_{d,t}$-Free Graphs and $2$-Degenerate Tightness -/
section KdtFreeAndTwoDegenerate
variable {V : Type*}

/-- Corollary (`\label{cor:Kdt-free}`): if `1 ≤ d ≤ Δ`, `1 ≤ t ≤ Δ`, and `G` is a finite
simple `d`-degenerate graph with `G.maxDegree ≤ Δ` containing no copy of `K_{d, t}`, then
`bChromaticNumber G ≤ (d - 1) * Δ + t - 1`. -/
theorem cor_Kdt_free [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d t Δ : ℕ}
    (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (ht : 1 ≤ t) (htΔ : t ≤ Δ)
    (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ)
    (hfree : ¬ (completeBipartiteGraph (Fin d) (Fin t) ⊑ G)) :
    bChromaticNumber G ≤ (d - 1) * Δ + t - 1 := by
  classical
  by_contra hgt; push Not at hgt
  have hmul : d * Δ = (d - 1) * Δ + Δ := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩; simp [Nat.add_one_mul]
  obtain ⟨_, _, _, _, _, _, _, _, hcopy⟩ :=
    thm_near_core hd hdΔ (by omega : Δ - t < Δ) hdeg hΔ (by omega : d * Δ - (Δ - t) ≤ _)
  rw [show Δ - (Δ - t) = t by omega] at hcopy; exact hfree hcopy

/-- Explicit `2`-degenerate sharpness graph on `Fin (Δ + 1)` (`\label{cor:two-degenerate-second}`):
an edge `0 ~ 1` together with `Δ - 1` common neighbors `2, ..., Δ` of `0` and `1`. -/
def twoDegSharpGraph (Δ : ℕ) : SimpleGraph (Fin (Δ + 1)) where
  Adj u v := u ≠ v ∧
    ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
      (u.val ≤ 1 ∧ 2 ≤ v.val) ∨ (v.val ≤ 1 ∧ 2 ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `twoDegSharpGraph`. -/
@[simp, grind =]
theorem twoDegSharpGraph_adj {Δ : ℕ} {u v : Fin (Δ + 1)} :
    (twoDegSharpGraph Δ).Adj u v ↔ u ≠ v ∧
      ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
        (u.val ≤ 1 ∧ 2 ≤ v.val) ∨ (v.val ≤ 1 ∧ 2 ≤ u.val)) := (Iff.rfl)

/-- Decidable adjacency instance for `twoDegSharpGraph Δ`. -/
instance instDecidableRelTwoDegSharpGraph (Δ : ℕ) :
    DecidableRel (twoDegSharpGraph Δ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
      (u.val ≤ 1 ∧ 2 ≤ v.val) ∨ (v.val ≤ 1 ∧ 2 ≤ u.val))))

/-- Corollary (`\label{cor:two-degenerate-second}`): for `2 ≤ Δ`, every `2`-degenerate graph
with `G.maxDegree ≤ Δ` and no copy of `K_{2, Δ}` has `bChromaticNumber G ≤ 2 * Δ - 1`. -/
theorem cor_two_degenerate_second [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) (hdeg : G.IsSubgraphDegenerate 2) (hΔ : G.maxDegree ≤ Δ)
    (hfree : ¬ (completeBipartiteGraph (Fin 2) (Fin Δ) ⊑ G)) :
    bChromaticNumber G ≤ 2 * Δ - 1 := by
  simpa [two_mul] using
    cor_Kdt_free (d := 2) (t := Δ) (Δ := Δ) (by omega) hΔ2 (by omega) le_rfl hdeg hΔ hfree

/-- Sharpness witness for `\label{cor:two-degenerate-second}`: for `2 ≤ Δ`, `twoDegSharpGraph Δ`
is `2`-degenerate, has maximum degree `≤ Δ`, contains no copy of `K_{2, Δ}`, and satisfies
`bChromaticNumber (twoDegSharpGraph Δ) = 2 * Δ - 1`. -/
theorem twoDegSharpGraph_spec {Δ : ℕ} (hΔ2 : 2 ≤ Δ) :
    (twoDegSharpGraph Δ).IsSubgraphDegenerate 2 ∧
      (twoDegSharpGraph Δ).maxDegree ≤ Δ ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin Δ) ⊑ twoDegSharpGraph Δ) ∧
      bChromaticNumber (twoDegSharpGraph Δ) = 2 * Δ - 1 := by
  classical
  let H := twoDegSharpGraph Δ
  let v₀ : Fin (Δ + 1) := ⟨0, by omega⟩; let v₁ : Fin (Δ + 1) := ⟨1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hdeg2 : H.IsSubgraphDegenerate 2 := by
    refine IsDegeneracyOrdering.isSubgraphDegenerate (ord := Equiv.refl (Fin (Δ + 1))) fun i ↦ ?_
    by_cases hi : i.val ≤ 1
    · have hsub : ({j : Fin (Δ + 1) | j < i ∧ H.Adj j i} : Set (Fin (Δ + 1))) ⊆ {v₀} :=
        fun j ⟨hj, _⟩ ↦ Set.mem_singleton_iff.mpr (Fin.ext (by
          change j.val = 0; have : j.val < i.val := hj; omega))
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · have hsub : ({j : Fin (Δ + 1) | j < i ∧ H.Adj j i} : Set (Fin (Δ + 1))) ⊆ {v₀, v₁} := by
        intro j ⟨_, hadj⟩
        rcases (twoDegSharpGraph_adj.mp hadj).2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _⟩
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext h1)
        · rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj <;>
            [exact Or.inl (Fin.ext hj); exact Or.inr (Fin.ext hj)]
        · omega
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
  have hmax : H.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le _ _ fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset H u v).mp hv).ne', Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
  have hfree : ¬ (completeBipartiteGraph (Fin 2) (Fin Δ) ⊑ H) := fun ⟨f⟩ ↦ by
    have := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_sum, Fintype.card_fin] at this; omega
  have hadj01 : H.Adj v₀ v₁ := twoDegSharpGraph_adj.mpr ⟨hv₀₁, Or.inl ⟨rfl, rfl⟩⟩
  have hadj0z : ∀ {x z : Fin (Δ + 1)}, x.val ≤ 1 → 2 ≤ z.val → H.Adj x z := fun hx hz ↦
    twoDegSharpGraph_adj.mpr ⟨fun h ↦ by omega, Or.inr (Or.inr (Or.inl ⟨hx, hz⟩))⟩
  have hmem01 : ∀ e : H.edgeSet, v₀ ∈ e.1 ∨ v₁ ∈ e.1 := fun ⟨e, he⟩ ↦ by
    induction e with | h a b =>
    rw [mem_edgeSet, twoDegSharpGraph_adj] at he
    have hab : a.val ≤ 1 ∨ b.val ≤ 1 := by
      rcases he.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hab with h | h
    · rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
      · exact Or.inl ((Fin.ext h0 : a = v₀) ▸ Sym2.mem_mk_left a b)
      · exact Or.inr ((Fin.ext h1 : a = v₁) ▸ Sym2.mem_mk_left a b)
    · rcases (by omega : b.val = 0 ∨ b.val = 1) with h0 | h1
      · exact Or.inl ((Fin.ext h0 : b = v₀) ▸ Sym2.mem_mk_right a b)
      · exact Or.inr ((Fin.ext h1 : b = v₁) ▸ Sym2.mem_mk_right a b)
  have hedge_other : ∀ {e : H.edgeSet} {x y : Fin (Δ + 1)},
      x ∈ e.1 → y ∉ e.1 → x.val ≤ 1 → y.val ≤ 1 →
      ∃ z : Fin (Δ + 1), 2 ≤ z.val ∧ e.1 = s(x, z) := by
    rintro ⟨e, he⟩ x y hx hy hxv hyv; induction e with | h a b =>
    rw [mem_edgeSet] at he; simp only [Sym2.mem_iff] at hx hy
    have hne : a.val ≠ b.val := Fin.val_ne_of_ne he.ne
    rcases hx with rfl | rfl
    · refine ⟨b, by_contra fun hlt ↦ hy (Or.inr (Fin.ext (by omega))), rfl⟩
    · refine ⟨a, by_contra fun hlt ↦ hy (Or.inl (Fin.ext (by omega))), Sym2.eq_swap⟩
  have htop : bConflictGraph H = ⊤ := by
    ext e₁ e₂; simp only [top_adj, bConflictGraph_adj]
    refine ⟨fun h ↦ h.elim (fun hl ↦ hl.ne) areOppositeInFourCycle_ne, fun hne ↦ ?_⟩
    by_cases h0 : v₀ ∈ e₁.1 ∧ v₀ ∈ e₂.1
    · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨hne, v₀, h0.1, h0.2⟩)
    by_cases h1 : v₁ ∈ e₁.1 ∧ v₁ ∈ e₂.1
    · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨hne, v₁, h1.1, h1.2⟩)
    have hcross : ∀ {x y : Fin (Δ + 1)}, x ≠ y → x.val ≤ 1 → y.val ≤ 1 →
        x ∈ e₁.1 → y ∉ e₁.1 → y ∈ e₂.1 → x ∉ e₂.1 →
        H.lineGraph.Adj e₁ e₂ ∨ AreOppositeInFourCycle H e₁ e₂ := by
      intro x y hxy hxv hyv hx₁ hy₁ hy₂ hx₂
      obtain ⟨z₁, hz₁, h₁⟩ := hedge_other hx₁ hy₁ hxv hyv
      obtain ⟨z₂, hz₂, h₂⟩ := hedge_other hy₂ hx₂ hyv hxv
      by_cases hz : z₁ = z₂
      · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨hne, z₁, by simp [h₁], by simp [h₂, hz]⟩)
      · exact Or.inr (areOppositeInFourCycle_iff_exists_adj.mpr ⟨x, z₁, y, z₂, h₁, h₂, hxy, hz,
          (hadj0z hyv hz₁).symm, (hadj0z hxv hz₂).symm⟩)
    rcases hmem01 e₁ with h₁0 | h₁1 <;> rcases hmem01 e₂ with h₂0 | h₂1
    · exact absurd ⟨h₁0, h₂0⟩ h0
    · exact hcross hv₀₁ (by simp [v₀]) (by simp [v₁]) h₁0
        (fun h ↦ h1 ⟨h, h₂1⟩) h₂1 (fun h ↦ h0 ⟨h₁0, h⟩)
    · exact hcross hv₀₁.symm (by simp [v₁]) (by simp [v₀]) h₁1
        (fun h ↦ h0 ⟨h, h₂0⟩) h₂0 (fun h ↦ h1 ⟨h₁1, h⟩)
    · exact absurd ⟨h₁1, h₂1⟩ h1
  refine ⟨hdeg2, hmax, hfree, ?_⟩
  have hdeg_v₀ : H.degree v₀ = Δ := by
    rw [← card_neighborFinset_eq_degree, show H.neighborFinset v₀ = Finset.univ.erase v₀ from by
      ext x; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, H,
        twoDegSharpGraph_adj, v₀]
      refine ⟨fun ⟨hne, _⟩ ↦ hne.symm, fun hne ↦ ⟨hne.symm, ?_⟩⟩
      have hx0 : x.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      rcases (by omega : x.val = 1 ∨ 2 ≤ x.val) with h1 | h2
      · exact Or.inl ⟨trivial, h1⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hdeg_v₁ : H.degree v₁ = Δ := by
    rw [← card_neighborFinset_eq_degree, show H.neighborFinset v₁ = Finset.univ.erase v₁ from by
      ext x; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, H,
        twoDegSharpGraph_adj, v₁]
      refine ⟨fun ⟨hne, _⟩ ↦ hne.symm, fun hne ↦ ⟨hne.symm, ?_⟩⟩
      have hx1 : x.val ≠ 1 := fun h ↦ hne (Fin.ext h)
      rcases (by omega : x.val = 0 ∨ 2 ≤ x.val) with h0 | h2
      · exact Or.inr (Or.inl ⟨trivial, h0⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hdeg_z : ∀ z : Fin (Δ + 1), 2 ≤ z.val → H.degree z = 2 := by
    intro z hz
    rw [← card_neighborFinset_eq_degree, show H.neighborFinset z = {v₀, v₁} from by
      ext x; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, H,
        twoDegSharpGraph_adj]
      refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hx1 : x.val ≤ 1 := by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> omega
        rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      · rcases hx with rfl | rfl
        · exact ⟨fun h ↦ by have : z.val = 0 := congrArg Fin.val h; omega,
            Or.inr (Or.inr (Or.inr ⟨Nat.zero_le 1, hz⟩))⟩
        · exact ⟨fun h ↦ by have : z.val = 1 := congrArg Fin.val h; omega,
            Or.inr (Or.inr (Or.inr ⟨le_rfl, hz⟩))⟩,
      Finset.card_pair hv₀₁]
  have hsum : ∑ u : Fin (Δ + 1), H.degree u = 2 * (2 * Δ - 1) := by
    have hsplit : (Finset.univ : Finset (Fin (Δ + 1))) =
        {v₀, v₁} ∪ (Finset.univ \ {v₀, v₁}) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    have hdisj : Disjoint ({v₀, v₁} : Finset (Fin (Δ + 1))) (Finset.univ \ {v₀, v₁}) :=
      Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair hv₀₁, hdeg_v₀, hdeg_v₁]
    have hrest : ∑ u ∈ Finset.univ \ {v₀, v₁}, H.degree u =
        ∑ _ ∈ Finset.univ \ {v₀, v₁}, 2 := by
      refine Finset.sum_congr rfl fun u hu ↦ hdeg_z u ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hu
      have hu0 : u.val ≠ 0 := fun h ↦ hu.1 (Fin.ext h)
      have hu1 : u.val ≠ 1 := fun h ↦ hu.2 (Fin.ext h)
      omega
    rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hv₀₁]
    omega
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hcardE : Fintype.card H.edgeSet = 2 * Δ - 1 := by
    rw [← Set.toFinset_card, show H.edgeSet.toFinset = H.edgeFinset from by ext; simp]
    omega
  rw [bChromaticNumber_eq_chromaticNumber_toNat, htop, chromaticNumber_top_eq_enat_card,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcardE, ENat.toNat_natCast]

end KdtFreeAndTwoDegenerate

end Papers.arxiv_2609_02845
