module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.Defs
public import Papers.arxiv_2603_25219.PivotPreservation

import Papers.arxiv_2603_25219.CliffordEquiv
import Papers.arxiv_2603_25219.LUReduction31
import Papers.arxiv_2603_25219.QuantumOps
import Papers.arxiv_2603_25219.TriorthogonalBijection
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-!
# Lemma 1: Reduction of Small Counterexamples to Bipartite Triorthogonal Graphs

This module proves Lemma 1 (`lemma:reduction`, `main.tex:374-383`, constructive proof
`main.tex:971-998`):

* `lemma_reduction`: if there exists an `n`-qubit counterexample to the LU-LC conjecture with
  `n ≤ 31`, then there exists a bipartite graph `(G', S')` on `m ≤ n + 1` vertices satisfying
  Properties 2–5 (`Props2to4 G' S'` and `Prop5 G' S'`).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2603_25219

private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma natCast_z2_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  rcases z2_cases (n : ZMod 2) with h | h <;> simp [h]

/-! ### 1. Graph isomorphism congruence helpers -/

private lemma isTwoIncident_congr {V W : Type*} (e : V ≃ W)
    (G : SimpleGraph V) (S : Set V) (H : SimpleGraph W) (T : Set W)
    (hAdj : ∀ u v : V, H.Adj (e u) (e v) ↔ G.Adj u v) (hPart : T = e '' S) :
    IsTwoIncident G S ↔ IsTwoIncident H T := by
  have hnc2 : ∀ u v : V,
      Set.ncard {x ∈ T | H.Adj x (e u) ∧ H.Adj x (e v)} =
      Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v} := fun u v ↦ by
    have hEq : (e '' {x ∈ S | G.Adj x u ∧ G.Adj x v}) =
        {x ∈ T | H.Adj x (e u) ∧ H.Adj x (e v)} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, hPart]
      constructor
      · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hAdj x u).mpr h1, (hAdj x v).mpr h2⟩
      · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩
        exact ⟨x, ⟨hx, (hAdj x u).mp h1, (hAdj x v).mp h2⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ e.injective]
  have hnc3 : ∀ u v w : V,
      Set.ncard {x ∈ T | H.Adj x (e u) ∧ H.Adj x (e v) ∧ H.Adj x (e w)} =
      Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v ∧ G.Adj x w} := fun u v w ↦ by
    have hEq : (e '' {x ∈ S | G.Adj x u ∧ G.Adj x v ∧ G.Adj x w}) =
        {x ∈ T | H.Adj x (e u) ∧ H.Adj x (e v) ∧ H.Adj x (e w)} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, hPart]
      constructor
      · rintro ⟨x, ⟨hx, h1, h2, h3⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hAdj x u).mpr h1, (hAdj x v).mpr h2, (hAdj x w).mpr h3⟩
      · rintro ⟨⟨x, hx, rfl⟩, h1, h2, h3⟩
        exact ⟨x, ⟨hx, (hAdj x u).mp h1, (hAdj x v).mp h2, (hAdj x w).mp h3⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ e.injective]
  have hcompl : ∀ u : V, u ∈ Sᶜ → e u ∈ Tᶜ := fun u hu hmem ↦ by
    rcases hPart ▸ hmem with ⟨u', hu', heq⟩; exact hu (e.injective heq ▸ hu')
  rw [isTwoIncident_iff, isTwoIncident_iff]
  constructor
  · rintro ⟨hInd, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      obtain ⟨u, hu, rfl⟩ := hPart ▸ hx
      obtain ⟨v, hv, rfl⟩ := hPart ▸ hy
      exact hInd hu hv (fun h ↦ hxy (h ▸ rfl)) ((hAdj u v).mp hadj)
    · intro x hx y hy hxy
      obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨v, rfl⟩ := e.surjective y
      rw [hnc2]
      exact h2 u (fun hu ↦ hx (hPart ▸ ⟨u, hu, rfl⟩)) v (fun hv ↦ hy (hPart ▸ ⟨v, hv, rfl⟩))
        (fun h ↦ hxy (h ▸ rfl))
    · intro x hx y hy z hz hxy hxz hyz
      obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨v, rfl⟩ := e.surjective y
      obtain ⟨w, rfl⟩ := e.surjective z
      rw [hnc3]
      exact h3 u (fun hu ↦ hx (hPart ▸ ⟨u, hu, rfl⟩)) v (fun hv ↦ hy (hPart ▸ ⟨v, hv, rfl⟩))
        w (fun hw ↦ hz (hPart ▸ ⟨w, hw, rfl⟩))
        (fun h ↦ hxy (h ▸ rfl)) (fun h ↦ hxz (h ▸ rfl)) (fun h ↦ hyz (h ▸ rfl))
  · rintro ⟨hInd, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv huv hadj
      exact hInd (hPart ▸ ⟨u, hu, rfl⟩) (hPart ▸ ⟨v, hv, rfl⟩) (e.injective.ne huv)
        ((hAdj u v).mpr hadj)
    · intro u hu v hv huv
      rw [← hnc2]; exact h2 (e u) (hcompl u hu) (e v) (hcompl v hv) (e.injective.ne huv)
    · intro u hu v hv w hw huv huw hvw
      rw [← hnc3]
      exact h3 (e u) (hcompl u hu) (e v) (hcompl v hv) (e w) (hcompl w hw)
        (e.injective.ne huv) (e.injective.ne huw) (e.injective.ne hvw)

private lemma isBipartiteOn_congr {V W : Type*} (e : V ≃ W)
    (G : SimpleGraph V) (S : Set V) (H : SimpleGraph W) (T : Set W)
    (hAdj : ∀ u v : V, H.Adj (e u) (e v) ↔ G.Adj u v) (hPart : T = e '' S) :
    IsBipartiteOn G S ↔ IsBipartiteOn H T := by
  have hcompl : ∀ u : V, u ∈ Sᶜ → e u ∈ Tᶜ := fun u hu hmem ↦ by
    rcases hPart ▸ hmem with ⟨u', hu', heq⟩; exact hu (e.injective heq ▸ hu')
  rw [isBipartiteOn_iff, isBipartiteOn_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx y hy hxy hadj ↦ ?_, fun x hx y hy hxy hadj ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hPart ▸ hx
      obtain ⟨v, hv, rfl⟩ := hPart ▸ hy
      exact h1 hu hv (fun h ↦ hxy (h ▸ rfl)) ((hAdj u v).mp hadj)
    · obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨v, rfl⟩ := e.surjective y
      exact h2 (fun hu ↦ hx (hPart ▸ ⟨u, hu, rfl⟩)) (fun hv ↦ hy (hPart ▸ ⟨v, hv, rfl⟩))
        (fun h ↦ hxy (h ▸ rfl)) ((hAdj u v).mp hadj)
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu v hv huv hadj ↦
        h1 (hPart ▸ ⟨u, hu, rfl⟩) (hPart ▸ ⟨v, hv, rfl⟩) (e.injective.ne huv) ((hAdj u v).mpr hadj),
      fun u hu v hv huv hadj ↦
        h2 (hcompl u hu) (hcompl v hv) (e.injective.ne huv) ((hAdj u v).mpr hadj)⟩

private lemma props2to4_of_odd_noDeg1_noTwins {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S)
    (hOdd : ∀ v : V, Odd (Set.ncard (G.neighborSet v)))
    (hNoDeg1S : ∀ a ∈ S, Set.ncard (G.neighborSet a) ≠ 1)
    (hNoTwinS : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → ¬ IsTwin G a₁ a₂) :
    Props2to4 G S := by
  obtain ⟨hNoDeg1C, hNoTwinC⟩ := notwins_nodeg1 G S hBip hOdd h2inc hNoDeg1S
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have hGe3 : ∀ v : V, 3 ≤ Set.ncard (G.neighborSet v) := fun v ↦ by
    have hodd := hOdd v
    have hne1 : Set.ncard (G.neighborSet v) ≠ 1 := by
      by_cases hv : v ∈ S
      · exact hNoDeg1S v hv
      · exact hNoDeg1C v hv
    rcases hodd with ⟨k, hk⟩; omega
  rw [props2to4_iff]
  refine ⟨fun v ↦ ⟨hOdd v, hGe3 v⟩, ?_, h2inc⟩
  intro u v huv htwin
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · exact hNoTwinS u hu v hv huv htwin
    · have hEq := (isTwin_iff G u v).mp htwin
      have hemp : G.neighborSet u \ {v} = ∅ := by
        ext x; simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        intro hx
        have hx2 : x ∈ G.neighborSet v \ {u} := hEq ▸ hx
        have hxS : x ∈ S := by
          by_contra hxC; exact hBip'.2 hv hxC (G.ne_of_adj hx2.1) hx2.1
        exact hBip'.1 hu hxS (G.ne_of_adj hx.1) hx.1
      have hsub : G.neighborSet u ⊆ {v} := Set.sdiff_eq_empty.mp hemp
      have hle : Set.ncard (G.neighborSet u) ≤ 1 := by
        calc Set.ncard (G.neighborSet u) ≤ Set.ncard ({v} : Set V) :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton v
      have := hGe3 u; omega
  · by_cases hv : v ∈ S
    · have hEq := ((isTwin_iff G u v).mp htwin).symm
      have hemp : G.neighborSet v \ {u} = ∅ := by
        ext x; simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        intro hx
        have hx2 : x ∈ G.neighborSet u \ {v} := hEq ▸ hx
        have hxS : x ∈ S := by
          by_contra hxC; exact hBip'.2 hu hxC (G.ne_of_adj hx2.1) hx2.1
        exact hBip'.1 hv hxS (G.ne_of_adj hx.1) hx.1
      have hsub : G.neighborSet v ⊆ {u} := Set.sdiff_eq_empty.mp hemp
      have hle : Set.ncard (G.neighborSet v) ≤ 1 := by
        calc Set.ncard (G.neighborSet v) ≤ Set.ncard ({u} : Set V) :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton u
      have := hGe3 v; omega
    · exact hNoTwinC u hu v hv huv htwin

/-! ### 2. Elementary reduction steps (Steps 1, 2, 4 of Lemma 1) -/

private lemma drop_compl_edges_preserves {V : Type*} (G : SimpleGraph V) (S : Set V)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S) :
    let H : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
    IsBipartiteOn H S ∧ IsTwoIncident H S ∧ Prop5 H S := by
  have h2 := (isTwoIncident_iff G S).mp h2inc
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
  have hH_S : ∀ u ∈ S, ∀ v : V, H.Adj u v ↔ G.Adj u v := fun u hu v ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl hu⟩⟩
  have hBipH : IsBipartiteOn H S := by
    rw [isBipartiteOn_iff]
    refine ⟨fun u hu v hv huv hadj ↦ h2.1 hu hv huv hadj.1,
      fun u hu v hv _ ⟨_, hor⟩ ↦ hor.elim hu hv⟩
  have h2incH : IsTwoIncident H S := by
    rw [isTwoIncident_iff]
    refine ⟨(isBipartiteOn_iff _ _).mp hBipH |>.1, ?_, ?_⟩
    · intro u hu v hv huv
      have hset : {a ∈ S | H.Adj a u ∧ H.Adj a v} = {a ∈ S | G.Adj a u ∧ G.Adj a v} := by
        ext a; simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun ha ↦ and_congr (hH_S a ha u) (hH_S a ha v)
      rw [hset]; exact h2.2.1 u hu v hv huv
    · intro u hu v hv w hw huv huw hvw
      have hset : {a ∈ S | H.Adj a u ∧ H.Adj a v ∧ H.Adj a w} =
          {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w} := by
        ext a; simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun ha ↦
          and_congr (hH_S a ha u) (and_congr (hH_S a ha v) (hH_S a ha w))
      rw [hset]; exact h2.2.2 u hu v hv w hw huv huw hvw
  have hP5H : Prop5 H S := by
    rw [prop5_iff]
    rintro ⟨A, hAS, hEq⟩
    apply (prop5_iff G S).mp hP5
    refine ⟨A, hAS, ?_⟩
    ext u v
    have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) u) v
    simp only [twoLocalComp_adj, localCompSet_adj] at hpt ⊢
    have hsetS : {a ∈ S | H.Adj a u ∧ H.Adj a v} = {a ∈ S | G.Adj a u ∧ G.Adj a v} := by
      ext a; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun ha ↦ and_congr (hH_S a ha u) (hH_S a ha v)
    have hsetA : {a ∈ A | H.Adj a u ∧ H.Adj a v} = {a ∈ A | G.Adj a u ∧ G.Adj a v} := by
      ext a; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun ha ↦ and_congr (hH_S a (hAS ha) u) (hH_S a (hAS ha) v)
    rw [hsetS, hsetA] at hpt
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ne_eq, not_false_eq_true, true_and] at hpt ⊢
      tauto
  exact ⟨hBipH, h2incH, hP5H⟩

private lemma isBipartiteOn_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    (P : V → Prop) (hBip : IsBipartiteOn G S) :
    IsBipartiteOn (G.induce {v : V | P v}) {v | v.1 ∈ S} := by
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  exact (isBipartiteOn_iff _ _).mpr
    ⟨fun u hu v hv huv hadj ↦ hBip'.1 hu hv (Subtype.coe_ne_coe.mpr huv) hadj,
     fun u hu v hv huv hadj ↦ hBip'.2 hu hv (Subtype.coe_ne_coe.mpr huv) hadj⟩

private lemma delete_deg0_preserves {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    {w : V} (hdeg0 : Set.ncard (G.neighborSet w) = 0) :
    let G' : SimpleGraph {v : V // v ≠ w} := G.induce {v : V | v ≠ w}
    let S' : Set {v : V // v ≠ w} := {v | v.1 ∈ S}
    IsBipartiteOn G' S' ∧ IsTwoIncident G' S' ∧ Prop5 G' S' := by
  have hno_adj : ∀ u : V, ¬ G.Adj w u := fun u hwu ↦ by
    have hpos : 0 < Set.ncard (G.neighborSet w) := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hwu⟩
    omega
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have h2' := (isTwoIncident_iff G S).mp h2inc
  have hnc_pair : ∀ u v : V,
      Set.ncard {x : {v : V // v ≠ w} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v} =
      Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v} := fun u v ↦ by
    have hEq : (Subtype.val ''
        {x : {v : V // v ≠ w} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v}) =
        {x ∈ S | G.Adj x u ∧ G.Adj x v} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun ⟨hyS, hyu, hyv⟩ ↦ ?_⟩
      have hyw : y ≠ w := fun h ↦ hno_adj u (h ▸ hyu)
      exact ⟨⟨y, hyw⟩, ⟨hyS, hyu, hyv⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hnc_trip : ∀ u v z : V,
      Set.ncard {x : {v : V // v ≠ w} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v ∧ G.Adj x.1 z} =
      Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v ∧ G.Adj x z} := fun u v z ↦ by
    have hEq : (Subtype.val ''
        {x : {v : V // v ≠ w} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v ∧ G.Adj x.1 z}) =
        {x ∈ S | G.Adj x u ∧ G.Adj x v ∧ G.Adj x z} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun ⟨hyS, hyu, hyv, hyz⟩ ↦ ?_⟩
      have hyw : y ≠ w := fun h ↦ hno_adj u (h ▸ hyu)
      exact ⟨⟨y, hyw⟩, ⟨hyS, hyu, hyv, hyz⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨isBipartiteOn_induce G S (· ≠ w) hBip,
    (isTwoIncident_iff _ _).mpr
      ⟨fun u hu v hv huv hadj ↦ hBip'.1 hu hv (Subtype.coe_ne_coe.mpr huv) hadj,
       fun u hu v hv huv ↦ by
         simp only [Set.mem_ofPred_eq, SimpleGraph.induce_adj]
         rw [hnc_pair]; exact h2'.2.1 u.1 hu v.1 hv (Subtype.coe_ne_coe.mpr huv),
       fun u hu v hv z hz huv huz hvz ↦ by
         simp only [Set.mem_ofPred_eq, SimpleGraph.induce_adj]
         rw [hnc_trip]; exact h2'.2.2 u.1 hu v.1 hv z.1 hz (Subtype.coe_ne_coe.mpr huv)
           (Subtype.coe_ne_coe.mpr huz) (Subtype.coe_ne_coe.mpr hvz)⟩,
    ?_⟩
  rw [prop5_iff]
  rintro ⟨A', hA'_sub, hA'_eq⟩
  let A : Set V := Subtype.val '' A'
  have hAS : A ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hA'_sub hx
  apply (prop5_iff G S).mp hP5
  refine ⟨A, hAS, ?_⟩
  ext u v
  by_cases huw : u = w
  · rw [huw, twoLocalComp_adj, localCompSet_adj]
    have hempS : {x ∈ S | G.Adj x w ∧ G.Adj x v} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hxw, _⟩; exact hno_adj x hxw.symm
    have hempA : {x ∈ A | G.Adj x w ∧ G.Adj x v} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hxw, _⟩; exact hno_adj x hxw.symm
    rw [hempS, hempA, Set.ncard_empty]
    simp [hno_adj v, show ¬ Odd (0 : ℕ) by decide]
  · by_cases hvw : v = w
    · rw [hvw, twoLocalComp_adj, localCompSet_adj]
      have hempS : {x ∈ S | G.Adj x u ∧ G.Adj x w} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hxw⟩; exact hno_adj x hxw.symm
      have hempA : {x ∈ A | G.Adj x u ∧ G.Adj x w} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hxw⟩; exact hno_adj x hxw.symm
      rw [hempS, hempA, Set.ncard_empty]
      simp [G.adj_comm u w, hno_adj u, show ¬ Odd (0 : ℕ) by decide]
    · have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hA'_eq) ⟨u, huw⟩) ⟨v, hvw⟩
      simp only [twoLocalComp_adj, localCompSet_adj, SimpleGraph.induce_adj,
        Set.mem_ofPred_eq] at hpt ⊢
      have hncA : Set.ncard {x : {v : V // v ≠ w} | x ∈ A' ∧ G.Adj x.1 u ∧ G.Adj x.1 v} =
          Set.ncard {x ∈ A | G.Adj x u ∧ G.Adj x v} := by
        have hEq : (Subtype.val ''
            {x : {v : V // v ≠ w} | x ∈ A' ∧ G.Adj x.1 u ∧ G.Adj x.1 v}) =
            {x ∈ A | G.Adj x u ∧ G.Adj x v} := by
          ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, A]
          exact ⟨by rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h1, h2⟩,
            by rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩⟩
        rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [hnc_pair, hncA] at hpt
      have hne_iff : (⟨u, huw⟩ : {v : V // v ≠ w}) ≠ ⟨v, hvw⟩ ↔ u ≠ v := by simp [Subtype.ext_iff]
      simpa [hne_iff] using hpt

private lemma delete_deg1_in_S_preserves {V : Type*}
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    {a : V} (ha : a ∈ S) (hdeg1 : Set.ncard (G.neighborSet a) = 1) :
    let G' : SimpleGraph {v : V // v ≠ a} := G.induce {v : V | v ≠ a}
    let S' : Set {v : V // v ≠ a} := {v | v.1 ∈ S}
    IsBipartiteOn G' S' ∧ IsTwoIncident G' S' ∧ Prop5 G' S' := by
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hdeg1
  have hno_pair : ∀ u v : V, u ≠ v → ¬ (G.Adj a u ∧ G.Adj a v) := fun u v huv ⟨hau, hav⟩ ↦ by
    have hu : u = b := Set.mem_singleton_iff.mp (hb_eq ▸ hau)
    have hv : v = b := Set.mem_singleton_iff.mp (hb_eq ▸ hav)
    exact huv (hu.trans hv.symm)
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have h2' := (isTwoIncident_iff G S).mp h2inc
  have hnc_pair : ∀ {u v : V}, u ≠ v →
      Set.ncard {x : {v : V // v ≠ a} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v} =
      Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v} := fun {u v} huv ↦ by
    have hEq : (Subtype.val ''
        {x : {v : V // v ≠ a} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v}) =
        {x ∈ S | G.Adj x u ∧ G.Adj x v} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨hyS, hyu, hyv⟩
        have hya : y ≠ a := fun h ↦ hno_pair u v huv ⟨h ▸ hyu, h ▸ hyv⟩
        exact ⟨⟨y, hya⟩, ⟨hyS, hyu, hyv⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hnc_trip : ∀ {u v w : V}, u ≠ v →
      Set.ncard {x : {v : V // v ≠ a} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v ∧ G.Adj x.1 w} =
      Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v ∧ G.Adj x w} := fun {u v w} huv ↦ by
    have hEq : (Subtype.val ''
        {x : {v : V // v ≠ a} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v ∧ G.Adj x.1 w}) =
        {x ∈ S | G.Adj x u ∧ G.Adj x v ∧ G.Adj x w} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨hyS, hyu, hyv, hyw⟩
        have hya : y ≠ a := fun h ↦ hno_pair u v huv ⟨h ▸ hyu, h ▸ hyv⟩
        exact ⟨⟨y, hya⟩, ⟨hyS, hyu, hyv, hyw⟩, rfl⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨isBipartiteOn_induce G S (· ≠ a) hBip,
    (isTwoIncident_iff _ _).mpr
      ⟨fun u hu v hv huv hadj ↦ hBip'.1 hu hv (Subtype.coe_ne_coe.mpr huv) hadj,
       fun u hu v hv huv ↦ by
         simp only [Set.mem_ofPred_eq, SimpleGraph.induce_adj]
         rw [hnc_pair (Subtype.coe_ne_coe.mpr huv)]
         exact h2'.2.1 u.1 hu v.1 hv (Subtype.coe_ne_coe.mpr huv),
       fun u hu v hv w hw huv huw hvw ↦ by
         simp only [Set.mem_ofPred_eq, SimpleGraph.induce_adj]
         rw [hnc_trip (Subtype.coe_ne_coe.mpr huv)]
         exact h2'.2.2 u.1 hu v.1 hv w.1 hw (Subtype.coe_ne_coe.mpr huv)
           (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hvw)⟩,
    ?_⟩
  rw [prop5_iff]
  rintro ⟨A', hA'_sub, hA'_eq⟩
  let A : Set V := Subtype.val '' A'
  have hAS : A ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hA'_sub hx
  apply (prop5_iff G S).mp hP5
  refine ⟨A, hAS, ?_⟩
  ext u v
  by_cases hua : u = a
  · rw [hua, twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha v,
      localCompSet_adj_of_mem_indep G S A hBip'.1 hAS ha v]
  · by_cases hva : v = a
    · rw [hva, SimpleGraph.adj_comm, SimpleGraph.adj_comm (localCompSet G A),
        twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha u,
        localCompSet_adj_of_mem_indep G S A hBip'.1 hAS ha u]
    · have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hA'_eq) ⟨u, hua⟩) ⟨v, hva⟩
      simp only [twoLocalComp_adj, localCompSet_adj, SimpleGraph.induce_adj,
        Set.mem_ofPred_eq] at hpt ⊢
      by_cases huv : u = v
      · subst huv; simp
      · have hne_sub : (⟨u, hua⟩ : {v : V // v ≠ a}) ≠ ⟨v, hva⟩ :=
          fun h ↦ huv (congrArg Subtype.val h)
        have hncA : Set.ncard {x : {v : V // v ≠ a} | x ∈ A' ∧ G.Adj x.1 u ∧ G.Adj x.1 v} =
            Set.ncard {x ∈ A | G.Adj x u ∧ G.Adj x v} := by
          have hEq : (Subtype.val ''
              {x : {v : V // v ≠ a} | x ∈ A' ∧ G.Adj x.1 u ∧ G.Adj x.1 v}) =
              {x ∈ A | G.Adj x u ∧ G.Adj x v} := by
            ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, A]
            constructor
            · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h1, h2⟩
            · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩
          rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
        rw [hnc_pair huv, hncA] at hpt
        simpa [huv, hne_sub] using hpt

private lemma delete_twin_pair_in_S_preserves {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (hBip : IsBipartiteOn G S)
    (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hne : a₁ ≠ a₂) (htwin : IsTwin G a₁ a₂) :
    let G' : SimpleGraph {v : V // v ≠ a₁ ∧ v ≠ a₂} := G.induce {v : V | v ≠ a₁ ∧ v ≠ a₂}
    let S' : Set {v : V // v ≠ a₁ ∧ v ≠ a₂} := {v | v.1 ∈ S}
    IsBipartiteOn G' S' ∧ IsTwoIncident G' S' ∧ Prop5 G' S' := by
  classical
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have h2' := (isTwoIncident_iff G S).mp h2inc
  have hna12 : ¬ G.Adj a₁ a₂ := hBip'.1 ha₁ ha₂ hne
  have hnbr_eq : ∀ u : V, G.Adj a₁ u ↔ G.Adj a₂ u := fun u ↦ by
    by_cases hu1 : u = a₁
    · rw [hu1]; simp [G.adj_comm a₂ a₁, hna12]
    · by_cases hu2 : u = a₂
      · rw [hu2]; simp [hna12]
      · have hEq := (isTwin_iff G a₁ a₂).mp htwin
        have hmem : u ∈ G.neighborSet a₁ \ {a₂} ↔ u ∈ G.neighborSet a₂ \ {a₁} := by rw [hEq]
        simpa [hu1, hu2] using hmem
  have hnc_shift : ∀ (P : V → Prop), (P a₁ ↔ P a₂) →
      Set.ncard {x ∈ S | P x} =
        Set.ncard {x : {v : V // v ≠ a₁ ∧ v ≠ a₂} | x.1 ∈ S ∧ P x.1} +
          (if P a₁ then 2 else 0) := fun P hP ↦ by
    have hEq_sub : (Subtype.val ''
        {x : {v : V // v ≠ a₁ ∧ v ≠ a₂} | x.1 ∈ S ∧ P x.1}) =
        {x ∈ S | P x} \ {a₁, a₂} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩
      · rintro ⟨hy, h1, h2⟩; exact ⟨⟨y, h1, h2⟩, hy, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hEq_sub]
    by_cases hPa : P a₁
    · have hPa2 : P a₂ := hP.mp hPa
      have hins : {x ∈ S | P x} = insert a₁ (insert a₂ ({x ∈ S | P x} \ {a₁, a₂})) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, not_or]
        constructor
        · intro hx
          by_cases hx1 : x = a₁
          · exact Or.inl hx1
          · by_cases hx2 : x = a₂
            · exact Or.inr (Or.inl hx2)
            · exact Or.inr (Or.inr ⟨hx, hx1, hx2⟩)
        · rintro (rfl | rfl | ⟨hx, _, _⟩)
          · exact ⟨ha₁, hPa⟩
          · exact ⟨ha₂, hPa2⟩
          · exact hx
      have hnot2 : a₂ ∉ {x ∈ S | P x} \ {a₁, a₂} := fun h ↦ h.2 (Or.inr rfl)
      have hnot1 : a₁ ∉ insert a₂ ({x ∈ S | P x} \ {a₁, a₂}) := by
        rintro (h | h)
        · exact hne h
        · exact h.2 (Or.inl rfl)
      rw [ite_eq_left hPa]
      conv_lhs => rw [hins]
      rw [Set.ncard_insert_of_notMem hnot1 (Set.toFinite _),
        Set.ncard_insert_of_notMem hnot2 (Set.toFinite _)]
    · have hPa2 : ¬ P a₂ := fun h ↦ hPa (hP.mpr h)
      have hdiff : {x ∈ S | P x} \ {a₁, a₂} = {x ∈ S | P x} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or, and_iff_left_iff_imp]
        rintro ⟨_, hPx⟩
        exact ⟨fun h ↦ hPa (h ▸ hPx), fun h ↦ hPa2 (h ▸ hPx)⟩
      rw [hdiff, ite_eq_right hPa, add_zero]
  refine ⟨isBipartiteOn_induce G S (fun v ↦ v ≠ a₁ ∧ v ≠ a₂) hBip,
    (isTwoIncident_iff _ _).mpr
      ⟨fun u hu v hv huv hadj ↦ hBip'.1 hu hv (Subtype.coe_ne_coe.mpr huv) hadj,
       fun u hu v hv huv ↦ by
         simp only [Set.mem_ofPred_eq, SimpleGraph.induce_adj]
         have h2 := h2'.2.1 u.1 hu v.1 hv (Subtype.coe_ne_coe.mpr huv)
         rw [hnc_shift (fun x ↦ G.Adj x u.1 ∧ G.Adj x v.1)
           (and_congr (hnbr_eq u.1) (hnbr_eq v.1))] at h2
         by_cases h : G.Adj a₁ u.1 ∧ G.Adj a₁ v.1
         · rw [ite_eq_left h] at h2; rcases h2 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
         · simpa [h] using h2,
       fun u hu v hv w hw huv huw hvw ↦ by
         simp only [Set.mem_ofPred_eq, SimpleGraph.induce_adj]
         have h3 := h2'.2.2 u.1 hu v.1 hv w.1 hw (Subtype.coe_ne_coe.mpr huv)
           (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hvw)
         rw [hnc_shift (fun x ↦ G.Adj x u.1 ∧ G.Adj x v.1 ∧ G.Adj x w.1)
           (and_congr (hnbr_eq u.1) (and_congr (hnbr_eq v.1) (hnbr_eq w.1)))] at h3
         by_cases h : G.Adj a₁ u.1 ∧ G.Adj a₁ v.1 ∧ G.Adj a₁ w.1
         · rw [ite_eq_left h] at h3; rcases h3 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
         · simpa [h] using h3⟩,
    ?_⟩
  rw [prop5_iff]
  rintro ⟨A', hA'_sub, hA'_eq⟩
  let A : Set V := insert a₁ (Subtype.val '' A')
  have hAS : A ⊆ S := by
    rintro x (rfl | ⟨y, hy, rfl⟩)
    · exact ha₁
    · exact hA'_sub hy
  apply (prop5_iff G S).mp hP5
  refine ⟨A, hAS, ?_⟩
  ext u v
  by_cases hu1 : u = a₁
  · rw [hu1, twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha₁ v,
      localCompSet_adj_of_mem_indep G S A hBip'.1 hAS ha₁ v]
  · by_cases hu2 : u = a₂
    · rw [hu2, twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha₂ v,
        localCompSet_adj_of_mem_indep G S A hBip'.1 hAS ha₂ v]
    · by_cases hv1 : v = a₁
      · rw [hv1, SimpleGraph.adj_comm, SimpleGraph.adj_comm (localCompSet G A),
          twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha₁ u,
          localCompSet_adj_of_mem_indep G S A hBip'.1 hAS ha₁ u]
      · by_cases hv2 : v = a₂
        · rw [hv2, SimpleGraph.adj_comm, SimpleGraph.adj_comm (localCompSet G A),
            twoLocalComp_adj_of_mem_indep G S S hBip'.1 subset_rfl ha₂ u,
            localCompSet_adj_of_mem_indep G S A hBip'.1 hAS ha₂ u]
        · have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hA'_eq)
            ⟨u, hu1, hu2⟩) ⟨v, hv1, hv2⟩
          simp only [twoLocalComp_adj, localCompSet_adj, SimpleGraph.induce_adj,
            Set.mem_ofPred_eq] at hpt ⊢
          by_cases huv : u = v
          · subst huv; simp
          · have hne_sub : (⟨u, hu1, hu2⟩ : {v : V // v ≠ a₁ ∧ v ≠ a₂}) ≠ ⟨v, hv1, hv2⟩ :=
              fun h ↦ huv (congrArg Subtype.val h)
            have hS_shift := hnc_shift (fun x ↦ G.Adj x u ∧ G.Adj x v)
              (and_congr (hnbr_eq u) (hnbr_eq v))
            have hA_shift : Set.ncard {x ∈ A | G.Adj x u ∧ G.Adj x v} =
                Set.ncard {x : {v : V // v ≠ a₁ ∧ v ≠ a₂} | x ∈ A' ∧ G.Adj x.1 u ∧ G.Adj x.1 v} +
                  (if G.Adj a₁ u ∧ G.Adj a₁ v then 1 else 0) := by
              have hEq_img : (Subtype.val ''
                  {x : {v : V // v ≠ a₁ ∧ v ≠ a₂} | x ∈ A' ∧ G.Adj x.1 u ∧ G.Adj x.1 v}) =
                  {x ∈ Subtype.val '' A' | G.Adj x u ∧ G.Adj x v} := by
                ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h1, h2⟩
                · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩
              rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hEq_img]
              have ha1_not_img : a₁ ∉ {x ∈ Subtype.val '' A' | G.Adj x u ∧ G.Adj x v} := by
                rintro ⟨⟨x, _, hx⟩, _, _⟩; exact x.2.1 hx
              by_cases ha1_adj : G.Adj a₁ u ∧ G.Adj a₁ v
              · have hEq_ins : {x ∈ A | G.Adj x u ∧ G.Adj x v} =
                    insert a₁ {x ∈ Subtype.val '' A' | G.Adj x u ∧ G.Adj x v} := by
                  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, A]
                  constructor
                  · rintro ⟨rfl | hx, h1, h2⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hx, h1, h2⟩
                  · rintro (rfl | ⟨hx, h1, h2⟩)
                    · exact ⟨Or.inl rfl, ha1_adj⟩
                    · exact ⟨Or.inr hx, h1, h2⟩
                rw [hEq_ins, Set.ncard_insert_of_notMem ha1_not_img (Set.toFinite _),
                  ite_eq_left ha1_adj]
              · have hEq_same : {x ∈ A | G.Adj x u ∧ G.Adj x v} =
                    {x ∈ Subtype.val '' A' | G.Adj x u ∧ G.Adj x v} := by
                  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, A]
                  constructor
                  · rintro ⟨rfl | hx, h1, h2⟩
                    · exact (ha1_adj ⟨h1, h2⟩).elim
                    · exact ⟨hx, h1, h2⟩
                  · rintro ⟨hx, h1, h2⟩; exact ⟨Or.inr hx, h1, h2⟩
                rw [hEq_same, ite_eq_right ha1_adj, add_zero]
            have hS_even : Even (Set.ncard {x ∈ S | G.Adj x u ∧ G.Adj x v}) := by
              by_cases huS : u ∈ S
              · have hemp : {x ∈ S | G.Adj x u ∧ G.Adj x v} = ∅ := by
                  ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  rintro ⟨hx, hxu, _⟩; exact hBip'.1 hx huS (G.ne_of_adj hxu) hxu
                rw [hemp, Set.ncard_empty]; exact Even.zero
              · by_cases hvS : v ∈ S
                · have hemp : {x ∈ S | G.Adj x u ∧ G.Adj x v} = ∅ := by
                    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                    rintro ⟨hx, _, hxv⟩; exact hBip'.1 hx hvS (G.ne_of_adj hxv) hxv
                  rw [hemp, Set.ncard_empty]; exact Even.zero
                · exact h2'.2.1 u huS v hvS huv
            rw [hS_shift, hA_shift]
            simp only [huv, hne_sub, ne_eq, not_false_eq_true, true_and] at hpt ⊢
            by_cases ha1_adj : G.Adj a₁ u ∧ G.Adj a₁ v
            · simp only [ha1_adj, and_self, ↓reduceIte] at hS_shift ⊢
              rw [Nat.odd_add_one]
              set cS := Set.ncard
                {x : {v : V // v ≠ a₁ ∧ v ≠ a₂} | x.1 ∈ S ∧ G.Adj x.1 u ∧ G.Adj x.1 v}
              have hcS_even : Even cS := by
                rcases hS_even with ⟨k, hk⟩; rw [hS_shift] at hk; exact ⟨k - 1, by omega⟩
              have hmod_flip : (cS + 2) % 4 = 2 ↔ ¬ (cS % 4 = 2) := by
                rcases hcS_even with ⟨m, hm⟩; omega
              rw [hmod_flip]
              tauto
            · simp only [ha1_adj, ↓reduceIte, add_zero]
              exact Iff.of_eq hpt

private lemma add_b_even_step {k : ℕ} (G : SimpleGraph (Fin k)) (S : Set (Fin k))
    (hBip : IsBipartiteOn G S) (h2inc : IsTwoIncident G S) (hP5 : Prop5 G S)
    (hOddC : ∀ b ∈ Sᶜ, Odd (Set.ncard (G.neighborSet b)))
    (hNoDeg0 : ∀ v : Fin k, Set.ncard (G.neighborSet v) ≠ 0)
    (hNoDeg1S : ∀ a ∈ S, Set.ncard (G.neighborSet a) ≠ 1)
    (hNoTwinS : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → ¬ IsTwin G a₁ a₂) :
    let Seven : Set (Fin k) := {a ∈ S | Even (Set.ncard (G.neighborSet a))}
    let Gnew : SimpleGraph (Option (Fin k)) :=
      { Adj := fun x y ↦
          match x, y with
          | some u, some v => G.Adj u v
          | none, some a => a ∈ Seven
          | some a, none => a ∈ Seven
          | none, none => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
        loopless := ⟨fun x h ↦ by
          cases x with
          | none => exact h
          | some _ => exact G.loopless.irrefl _ h⟩ }
    let Snew : Set (Option (Fin k)) := some '' S
    IsBipartiteOn Gnew Snew ∧ IsTwoIncident Gnew Snew ∧ Prop5 Gnew Snew ∧
    (∀ u : Fin k, Odd (Set.ncard (Gnew.neighborSet (some u)))) ∧
    (∀ a ∈ Snew, Set.ncard (Gnew.neighborSet a) ≠ 1) ∧
    (∀ a₁ ∈ Snew, ∀ a₂ ∈ Snew, a₁ ≠ a₂ → ¬ IsTwin Gnew a₁ a₂) := by
  classical
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have h2' := (isTwoIncident_iff G S).mp h2inc
  set Seven : Set (Fin k) := {a ∈ S | Even (Set.ncard (G.neighborSet a))}
  let Gnew : SimpleGraph (Option (Fin k)) :=
    { Adj := fun x y ↦
        match x, y with
        | some u, some v => G.Adj u v
        | none, some a => a ∈ Seven
        | some a, none => a ∈ Seven
        | none, none => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
      loopless := ⟨fun x h ↦ by
        cases x with
        | none => exact h
        | some _ => exact G.loopless.irrefl _ h⟩ }
  set Snew : Set (Option (Fin k)) := some '' S
  have hBip_new : IsBipartiteOn Gnew Snew := by
    rw [isBipartiteOn_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
      exact hBip'.1 hu hv (fun h ↦ huv (h ▸ rfl)) hadj
    · intro x hx y hy hxy hadj
      cases x with
      | none =>
        cases y with
        | none => exact hadj
        | some a => exact hy ⟨a, hadj.1, rfl⟩
      | some u =>
        cases y with
        | none => exact hx ⟨u, hadj.1, rfl⟩
        | some v =>
          exact hBip'.2 (fun hu ↦ hx ⟨u, hu, rfl⟩) (fun hv ↦ hy ⟨v, hv, rfl⟩)
            (fun h ↦ hxy (h ▸ rfl)) hadj
  have hSeven_ind : ∀ a ∈ S,
      (if a ∈ Seven then (1 : ZMod 2) else 0) =
      1 + ∑ w ∈ (Finset.univ.filter fun w : Fin k ↦ w ∉ S),
        if G.Adj a w then (1 : ZMod 2) else 0 := fun a ha ↦ by
    have hdeg_eq : (Set.ncard (G.neighborSet a) : ZMod 2) =
        ∑ w ∈ (Finset.univ.filter fun w : Fin k ↦ w ∉ S),
          if G.Adj a w then (1 : ZMod 2) else 0 := by
      have hEq : G.neighborSet a =
          ((Finset.univ.filter fun w : Fin k ↦ w ∉ S ∧ G.Adj a w) : Set (Fin k)) := by
        ext w; simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun haw ↦ ⟨fun hwS ↦ hBip'.1 ha hwS (G.ne_of_adj haw) haw, haw⟩, fun h ↦ h.2⟩
      rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w ∉ S <;> simp [hw]
    rw [← hdeg_eq]
    by_cases hev : Even (Set.ncard (G.neighborSet a))
    · have hmem : a ∈ Seven := ⟨ha, hev⟩
      rw [ite_eq_left hmem, ZMod.natCast_eq_zero_iff_even.mpr hev, add_zero]
    · have hnot : a ∉ Seven := fun h ↦ hev h.2
      rw [ite_eq_right hnot, (natCast_z2_eq_one_iff _).mpr (Nat.not_even_iff_odd.mp hev),
        z2_add_self]
  have hEven_pair : ∀ u ∈ Sᶜ, Even (Set.ncard {a ∈ S | G.Adj a u ∧ a ∈ Seven}) := fun u hu ↦ by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have hEq : {a ∈ S | G.Adj a u ∧ a ∈ Seven} =
        ((Finset.univ.filter fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ a ∈ Seven) : Set (Fin k)) := by
      ext a; simp
    rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Nat.cast_one]
    have hrew : (∑ a : Fin k, if a ∈ S ∧ G.Adj a u ∧ a ∈ Seven then (1 : ZMod 2) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u),
          (if a ∈ Seven then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ by
        by_cases h1 : a ∈ S ∧ G.Adj a u <;> by_cases h2 : a ∈ Seven <;> simp [h1, h2]
    rw [hrew, Finset.sum_congr rfl fun a ha ↦ hSeven_ind a (Finset.mem_filter.mp ha).2.1,
      Finset.sum_add_distrib, Finset.sum_comm]
    have hinner : ∀ w ∈ Finset.univ.filter (fun w : Fin k ↦ w ∉ S),
        (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u),
          if G.Adj a w then (1 : ZMod 2) else 0) =
        if w = u then ∑ _a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u), (1 : ZMod 2)
        else 0 := fun w hw ↦ by
      by_cases hwu : w = u
      · rw [hwu, ite_eq_left rfl]
        exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2.2]
      · rw [ite_eq_right hwu]
        have hcard_eq : (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u),
            if G.Adj a w then (1 : ZMod 2) else 0) =
            (Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a w} : ZMod 2) := by
          have hE : {a ∈ S | G.Adj a u ∧ G.Adj a w} =
              ((Finset.univ.filter fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a w) :
                Set (Fin k)) := by ext a; simp
          rw [hE, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ by
            by_cases h1 : a ∈ S ∧ G.Adj a u <;> by_cases h2 : G.Adj a w <;> simp [h1, h2]
        rw [hcard_eq]
        exact ZMod.natCast_eq_zero_iff_even.mpr
          (h2'.2.1 u hu w (Finset.mem_filter.mp hw).2 (Ne.symm hwu))
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hu_mem : u ∈ Finset.univ.filter (fun w : Fin k ↦ w ∉ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rw [ite_eq_left hu_mem, z2_add_self]
  have hEven_trip : ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, u ≠ v →
      Even (Set.ncard {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ a ∈ Seven}) := fun u hu v hv huv ↦ by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have hEq : {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ a ∈ Seven} =
        ((Finset.univ.filter fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v ∧ a ∈ Seven) :
          Set (Fin k)) := by ext a; simp
    rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Nat.cast_one]
    have hrew : (∑ a : Fin k,
          if a ∈ S ∧ G.Adj a u ∧ G.Adj a v ∧ a ∈ Seven then (1 : ZMod 2) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
          (if a ∈ Seven then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ by
        by_cases h1 : a ∈ S ∧ G.Adj a u ∧ G.Adj a v <;> by_cases h2 : a ∈ Seven <;> simp [h1, h2]
    rw [hrew, Finset.sum_congr rfl fun a ha ↦ hSeven_ind a (Finset.mem_filter.mp ha).2.1,
      Finset.sum_add_distrib, Finset.sum_comm]
    have hfirst0 : (∑ _a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
        (1 : ZMod 2)) = 0 := by
      have hE : {a ∈ S | G.Adj a u ∧ G.Adj a v} =
          ((Finset.univ.filter fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v) : Set (Fin k)) := by
        ext a; simp
      have h0 := ZMod.natCast_eq_zero_iff_even.mpr (h2'.2.1 u hu v hv huv)
      rw [hE, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum] at h0
      simpa using h0
    have hsecond0 : ∀ w ∈ Finset.univ.filter (fun w : Fin k ↦ w ∉ S),
        (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
          if G.Adj a w then (1 : ZMod 2) else 0) = 0 := fun w hw ↦ by
      by_cases hwu : w = u
      · rw [hwu]
        have hsum_eq : (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
            if G.Adj a u then (1 : ZMod 2) else 0) =
            ∑ _a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
              (1 : ZMod 2) :=
          Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2.2.1]
        rw [hsum_eq]; exact hfirst0
      · by_cases hwv : w = v
        · rw [hwv]
          have hsum_eq : (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
              if G.Adj a v then (1 : ZMod 2) else 0) =
              ∑ _a ∈ Finset.univ.filter (fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v),
                (1 : ZMod 2) :=
            Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2.2.2]
          rw [hsum_eq]; exact hfirst0
        · have hE : {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w} =
              ((Finset.univ.filter fun a : Fin k ↦ a ∈ S ∧ G.Adj a u ∧ G.Adj a v ∧ G.Adj a w) :
                Set (Fin k)) := by ext a; simp
          have h0 := ZMod.natCast_eq_zero_iff_even.mpr
            (h2'.2.2 u hu v hv w (Finset.mem_filter.mp hw).2 huv (Ne.symm hwu) (Ne.symm hwv))
          rw [hE, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            at h0
          simp only [Nat.cast_one] at h0
          rw [Finset.sum_filter]
          calc (∑ a : Fin k, if a ∈ S ∧ G.Adj a u ∧ G.Adj a v then
                if G.Adj a w then (1 : ZMod 2) else 0 else 0)
              = ∑ x : Fin k, if x ∈ S ∧ G.Adj x u ∧ G.Adj x v ∧ G.Adj x w then
                  (1 : ZMod 2) else 0 :=
                Finset.sum_congr rfl fun a _ ↦ by
                  by_cases h1 : a ∈ S ∧ G.Adj a u ∧ G.Adj a v <;>
                    by_cases h2 : G.Adj a w <;> simp [h1, h2]
            _ = 0 := h0
    rw [hfirst0, Finset.sum_eq_zero hsecond0, add_zero]
  have h2inc_new : IsTwoIncident Gnew Snew := by
    rw [isTwoIncident_iff]
    refine ⟨(isBipartiteOn_iff _ _).mp hBip_new |>.1, ?_, ?_⟩
    · intro x hx y hy hxy
      cases x with
      | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some v =>
          have hvC : v ∈ Sᶜ := fun hvS ↦ hy ⟨v, hvS, rfl⟩
          have hset : {a ∈ Snew | Gnew.Adj a none ∧ Gnew.Adj a (some v)} =
              some '' {a ∈ S | G.Adj a v ∧ a ∈ Seven} := by
            ext z; cases z with
            | none => simp [Snew, Gnew]
            | some a =>
              simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                exists_eq_right, Snew, Gnew]
              tauto
          rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
          exact hEven_pair v hvC
      | some u =>
        have huC : u ∈ Sᶜ := fun huS ↦ hx ⟨u, huS, rfl⟩
        cases y with
        | none =>
          have hset : {a ∈ Snew | Gnew.Adj a (some u) ∧ Gnew.Adj a none} =
              some '' {a ∈ S | G.Adj a u ∧ a ∈ Seven} := by
            ext z; cases z with
            | none => simp [Snew, Gnew]
            | some a =>
              simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                exists_eq_right, Snew, Gnew]
          rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
          exact hEven_pair u huC
        | some v =>
          have hvC : v ∈ Sᶜ := fun hvS ↦ hy ⟨v, hvS, rfl⟩
          have huv : u ≠ v := fun h ↦ hxy (h ▸ rfl)
          have hset : {a ∈ Snew | Gnew.Adj a (some u) ∧ Gnew.Adj a (some v)} =
              some '' {a ∈ S | G.Adj a u ∧ G.Adj a v} := by
            ext z; cases z with
            | none => simp [Snew, Gnew]
            | some a =>
              simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                exists_eq_right, Snew, Gnew]
          rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
          exact h2'.2.1 u huC v hvC huv
    · intro x hx y hy z hz hxy hxz hyz
      cases x with
      | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some v =>
          cases z with
          | none => exact (hxz rfl).elim
          | some w =>
            have hset : {a ∈ Snew | Gnew.Adj a none ∧ Gnew.Adj a (some v) ∧ Gnew.Adj a (some w)} =
                some '' {a ∈ S | G.Adj a v ∧ G.Adj a w ∧ a ∈ Seven} := by
              ext q; cases q with
              | none => simp [Snew, Gnew]
              | some a =>
                simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                  exists_eq_right, Snew, Gnew]
                tauto
            rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
            exact hEven_trip v (fun h ↦ hy ⟨v, h, rfl⟩) w (fun h ↦ hz ⟨w, h, rfl⟩)
              (fun h ↦ hyz (h ▸ rfl))
      | some u =>
        cases y with
        | none =>
          cases z with
          | none => exact (hyz rfl).elim
          | some w =>
            have hset : {a ∈ Snew | Gnew.Adj a (some u) ∧ Gnew.Adj a none ∧ Gnew.Adj a (some w)} =
                some '' {a ∈ S | G.Adj a u ∧ G.Adj a w ∧ a ∈ Seven} := by
              ext q; cases q with
              | none => simp [Snew, Gnew]
              | some a =>
                simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                  exists_eq_right, Snew, Gnew]
                tauto
            rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
            exact hEven_trip u (fun h ↦ hx ⟨u, h, rfl⟩) w (fun h ↦ hz ⟨w, h, rfl⟩)
              (fun h ↦ hxz (h ▸ rfl))
        | some v =>
          cases z with
          | none =>
            have hset : {a ∈ Snew | Gnew.Adj a (some u) ∧ Gnew.Adj a (some v) ∧ Gnew.Adj a none} =
                some '' {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ a ∈ Seven} := by
              ext q; cases q with
              | none => simp [Snew, Gnew]
              | some a =>
                simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                  exists_eq_right, Snew, Gnew]
            rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
            exact hEven_trip u (fun h ↦ hx ⟨u, h, rfl⟩) v (fun h ↦ hy ⟨v, h, rfl⟩)
              (fun h ↦ hxy (h ▸ rfl))
          | some w =>
            have hset : {a ∈ Snew |
                Gnew.Adj a (some u) ∧ Gnew.Adj a (some v) ∧ Gnew.Adj a (some w)} =
                some '' {a ∈ S | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w} := by
              ext q; cases q with
              | none => simp [Snew, Gnew]
              | some a =>
                simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
                  exists_eq_right, Snew, Gnew]
            rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
            exact h2'.2.2 u (fun h ↦ hx ⟨u, h, rfl⟩) v (fun h ↦ hy ⟨v, h, rfl⟩)
              w (fun h ↦ hz ⟨w, h, rfl⟩) (fun h ↦ hxy (h ▸ rfl)) (fun h ↦ hxz (h ▸ rfl))
              (fun h ↦ hyz (h ▸ rfl))
  have hP5_new : Prop5 Gnew Snew := by
    rw [prop5_iff]
    rintro ⟨Anew, hAnew_sub, hEq⟩
    let A : Set (Fin k) := some ⁻¹' Anew
    have hAS : A ⊆ S := fun u hu ↦ by
      rcases hAnew_sub hu with ⟨u', hu', heq⟩
      exact Option.some_injective _ heq ▸ hu'
    apply (prop5_iff G S).mp hP5
    refine ⟨A, hAS, ?_⟩
    ext u v
    have hpt := congrFun (congrFun (congrArg SimpleGraph.Adj hEq) (some u)) (some v)
    simp only [twoLocalComp_adj, localCompSet_adj] at hpt ⊢
    have hS_eq : {a ∈ Snew | Gnew.Adj a (some u) ∧ Gnew.Adj a (some v)} =
        some '' {a ∈ S | G.Adj a u ∧ G.Adj a v} := by
      ext z; cases z with
      | none => simp [Snew, Gnew]
      | some a =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
          exists_eq_right, Snew, Gnew]
    have hA_eq : {a ∈ Anew | Gnew.Adj a (some u) ∧ Gnew.Adj a (some v)} =
        some '' {a ∈ A | G.Adj a u ∧ G.Adj a v} := by
      ext z; cases z with
      | none =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, reduceCtorEq, and_false,
          exists_false, iff_false]
        rintro ⟨hA, _, _⟩
        rcases hAnew_sub hA with ⟨_, _, h⟩; cases h
      | some a =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, Option.some.injEq,
          exists_eq_right, Set.mem_preimage, A, Gnew]
    rw [hS_eq, hA_eq, Set.ncard_image_of_injective _ (Option.some_injective _),
      Set.ncard_image_of_injective _ (Option.some_injective _)] at hpt
    simpa [Gnew] using hpt
  have hdeg_some : ∀ u : Fin k,
      Set.ncard (Gnew.neighborSet (some u)) =
      Set.ncard (G.neighborSet u) + if u ∈ Seven then 1 else 0 := fun u ↦ by
    by_cases hu : u ∈ Seven
    · have hEq : Gnew.neighborSet (some u) = insert none (some '' G.neighborSet u) := by
        ext z; cases z <;> simp [Gnew, hu]
      rw [hEq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_image_of_injective _ (Option.some_injective _), ite_eq_left hu]
    · have hEq : Gnew.neighborSet (some u) = some '' G.neighborSet u := by
        ext z; cases z <;> simp [Gnew, hu]
      rw [hEq, Set.ncard_image_of_injective _ (Option.some_injective _), ite_eq_right hu, add_zero]
  refine ⟨hBip_new, h2inc_new, hP5_new, ?_, ?_, ?_⟩
  · intro u
    rw [hdeg_some u]
    by_cases huS : u ∈ S
    · by_cases hev : Even (Set.ncard (G.neighborSet u))
      · have hmem : u ∈ Seven := ⟨huS, hev⟩
        rw [ite_eq_left hmem]; exact hev.add_one
      · have hnot : u ∉ Seven := fun h ↦ hev h.2
        rw [ite_eq_right hnot, add_zero]; exact Nat.not_even_iff_odd.mp hev
    · have hnot : u ∉ Seven := fun h ↦ huS h.1
      rw [ite_eq_right hnot, add_zero]; exact hOddC u huS
  · rintro _ ⟨a, ha, rfl⟩
    rw [hdeg_some a]
    by_cases hmem : a ∈ Seven
    · rw [ite_eq_left hmem]
      have hne0 := hNoDeg0 a
      rcases hmem.2 with ⟨m, hm⟩; omega
    · rw [ite_eq_right hmem, add_zero]; exact hNoDeg1S a ha
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne htwin
    have hne' : a₁ ≠ a₂ := fun h ↦ hne (h ▸ rfl)
    apply hNoTwinS a₁ ha₁ a₂ ha₂ hne'
    rw [isTwin_iff] at htwin ⊢
    ext u
    have hmem : some u ∈ Gnew.neighborSet (some a₁) \ {some a₂} ↔
        some u ∈ Gnew.neighborSet (some a₂) \ {some a₁} := by rw [htwin]
    simpa [Gnew] using hmem

/-! ### 3. Strong induction and Lemma 1 (`lemma:reduction`) -/

private lemma reduction_induction :
    ∀ k : ℕ, ∀ (G : SimpleGraph (Fin k)) (S : Set (Fin k)),
      IsBipartiteOn G S → IsTwoIncident G S → Prop5 G S →
      ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (S' : Set (Fin m)),
        m ≤ k + 1 ∧ IsBipartiteOn G' S' ∧ Props2to4 G' S' ∧ Prop5 G' S' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G S hBip h2inc hP5
    classical
    -- Helper: transport a strictly smaller `(G_sub, S_sub)` back to `Fin k'` and apply `ih`!
    have hrec_sub : ∀ {W : Type} [Fintype W] (Gsub : SimpleGraph W) (Ssub : Set W),
        Fintype.card W < k → IsBipartiteOn Gsub Ssub → IsTwoIncident Gsub Ssub → Prop5 Gsub Ssub →
        ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (S' : Set (Fin m)),
          m ≤ k + 1 ∧ IsBipartiteOn G' S' ∧ Props2to4 G' S' ∧ Prop5 G' S' := by
      intro W _ Gsub Ssub hlt hB h2 h5
      let e := Fintype.equivFin W
      let G' : SimpleGraph (Fin (Fintype.card W)) :=
        { Adj := fun i j ↦ Gsub.Adj (e.symm i) (e.symm j)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ SimpleGraph.irrefl _ h⟩ }
      have hAdj : ∀ u v, G'.Adj (e u) (e v) ↔ Gsub.Adj u v := fun u v ↦ by simp [G']
      obtain ⟨m, Gf, Sf, hm, hBf, hPf, h5f⟩ := ih (Fintype.card W) hlt G' (e '' Ssub)
        ((isBipartiteOn_congr e Gsub Ssub G' _ hAdj rfl).mp hB)
        ((isTwoIncident_congr e Gsub Ssub G' _ hAdj rfl).mp h2)
        ((prop5_congr e Gsub Ssub G' _ hAdj rfl).mp h5)
      exact ⟨m, Gf, Sf, by omega, hBf, hPf, h5f⟩
    have hcard_ne1 : ∀ w : Fin k, Fintype.card {v : Fin k // v ≠ w} < k := fun w ↦ by
      have hsub : (Finset.univ.filter fun v : Fin k ↦ v ≠ w) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
        have hmem : w ∈ Finset.univ.filter fun v : Fin k ↦ v ≠ w := by
          rw [hEq]; exact Finset.mem_univ w
        exact (Finset.mem_filter.mp hmem).2 rfl
      calc Fintype.card {v : Fin k // v ≠ w}
          = (Finset.univ.filter fun v : Fin k ↦ v ≠ w).card := Fintype.card_subtype _
        _ < Finset.univ.card := Finset.card_lt_card hsub
        _ = k := Fintype.card_fin k
    have hcard_ne2 : ∀ a₁ a₂ : Fin k, Fintype.card {v : Fin k // v ≠ a₁ ∧ v ≠ a₂} < k :=
      fun a₁ a₂ ↦ by
        have hsub : (Finset.univ.filter fun v : Fin k ↦ v ≠ a₁ ∧ v ≠ a₂) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
          have hmem : a₁ ∈ Finset.univ.filter fun v : Fin k ↦ v ≠ a₁ ∧ v ≠ a₂ := by
            rw [hEq]; exact Finset.mem_univ a₁
          exact (Finset.mem_filter.mp hmem).2.1 rfl
        calc Fintype.card {v : Fin k // v ≠ a₁ ∧ v ≠ a₂}
            = (Finset.univ.filter fun v : Fin k ↦ v ≠ a₁ ∧ v ≠ a₂).card := Fintype.card_subtype _
          _ < Finset.univ.card := Finset.card_lt_card hsub
          _ = k := Fintype.card_fin k
    -- Step 2a: Delete any degree-0 vertex.
    by_cases hDeg0 : ∃ w : Fin k, Set.ncard (G.neighborSet w) = 0
    · obtain ⟨w, hw0⟩ := hDeg0
      obtain ⟨hB, h2, h5⟩ := delete_deg0_preserves G S hBip h2inc hP5 hw0
      exact hrec_sub _ _ (hcard_ne1 w) hB h2 h5
    · push Not at hDeg0
      -- Step 2b: Delete any degree-1 vertex in `S`.
      by_cases hDeg1S : ∃ a ∈ S, Set.ncard (G.neighborSet a) = 1
      · obtain ⟨a, ha, ha1⟩ := hDeg1S
        obtain ⟨hB, h2, h5⟩ := delete_deg1_in_S_preserves G S hBip h2inc hP5 ha ha1
        exact hrec_sub _ _ (hcard_ne1 a) hB h2 h5
      · push Not at hDeg1S
        -- Step 2c: Delete any twin pair in `S`.
        by_cases hTwinS : ∃ a₁ ∈ S, ∃ a₂ ∈ S, a₁ ≠ a₂ ∧ IsTwin G a₁ a₂
        · obtain ⟨a₁, ha₁, a₂, ha₂, hne, htw⟩ := hTwinS
          obtain ⟨hB, h2, h5⟩ := delete_twin_pair_in_S_preserves G S hBip h2inc hP5 ha₁ ha₂ hne htw
          exact hrec_sub _ _ (hcard_ne2 a₁ a₂) hB h2 h5
        · push Not at hTwinS
          -- Step 3: If `Sᶜ` has an even-degree vertex `b`, pivot on `a ~ b` and delete `b`.
          by_cases hEvenC : ∃ b ∈ Sᶜ, Even (Set.ncard (G.neighborSet b))
          · obtain ⟨b, hb, hbev⟩ := hEvenC
            have hne_nbr : (G.neighborSet b).Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              exact hDeg0 b (by rw [hemp, Set.ncard_empty])
            obtain ⟨a, hba⟩ := hne_nbr
            have haS : a ∈ S := by
              by_contra haC
              exact ((isBipartiteOn_iff G S).mp hBip).2 hb haC (G.ne_of_adj hba) hba
            obtain ⟨hB, h2, h5⟩ :=
              pivoting_preserves_properties_even G S hBip h2inc hP5 haS hb hba.symm hbev
            exact hrec_sub _ _ (hcard_ne1 b) hB h2 h5
          · push Not at hEvenC
            have hOddC : ∀ b ∈ Sᶜ, Odd (Set.ncard (G.neighborSet b)) := hEvenC
            -- Step 4: Check if `S` has any even-degree vertices.
            by_cases hEvenS : ∃ a ∈ S, Even (Set.ncard (G.neighborSet a))
            · obtain ⟨hB_n, h2_n, h5_n, hOdd_some, hNoDeg1_n, hNoTwin_n⟩ :=
                add_b_even_step G S hBip h2inc hP5 hOddC hDeg0 hDeg1S hTwinS
              set Seven : Set (Fin k) := {a ∈ S | Even (Set.ncard (G.neighborSet a))}
              let Gnew : SimpleGraph (Option (Fin k)) :=
                { Adj := fun x y ↦
                    match x, y with
                    | some u, some v => G.Adj u v
                    | none, some a => a ∈ Seven
                    | some a, none => a ∈ Seven
                    | none, none => False
                  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
                  loopless := ⟨fun x h ↦ by
                    cases x with
                    | none => exact h
                    | some _ => exact G.loopless.irrefl _ h⟩ }
              set Snew : Set (Option (Fin k)) := some '' S
              rcases Nat.even_or_odd (Set.ncard (Gnew.neighborSet none)) with hnone_ev | hnone_odd
              · obtain ⟨a_ev, ha_evS, ha_evEven⟩ := hEvenS
                have hadj_ev : Gnew.Adj (some a_ev) none := ⟨ha_evS, ha_evEven⟩
                have hnone_C : (none : Option (Fin k)) ∈ Snewᶜ := by simp [Snew]
                obtain ⟨hB'', h2'', h5''⟩ := pivoting_preserves_properties_even Gnew Snew
                  hB_n h2_n h5_n ⟨a_ev, ha_evS, rfl⟩ hnone_C hadj_ev hnone_ev
                have hAllOdd'' := all_odd_after_pivoting Gnew Snew hB_n
                  ⟨a_ev, ha_evS, rfl⟩ hnone_C hadj_ev hnone_ev (fun x hx ↦ by
                    cases x with
                    | none => exact (hx rfl).elim
                    | some u => exact hOdd_some u)
                let eOpt : {x : Option (Fin k) // x ≠ none} ≃ Fin k :=
                  { toFun := fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
                    invFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
                    left_inv := fun ⟨x, hx⟩ ↦ by
                      cases x with
                      | none => exact (hx rfl).elim
                      | some _ => rfl
                    right_inv := fun _ ↦ rfl }
                let G'' : SimpleGraph (Fin k) :=
                  { Adj := fun i j ↦
                      ((pivot Gnew (some a_ev) none).induce {x | x ≠ none}).Adj
                        (eOpt.symm i) (eOpt.symm j)
                    symm := ⟨fun _ _ h ↦ h.symm⟩
                    loopless := ⟨fun _ h ↦ SimpleGraph.irrefl _ h⟩ }
                set S'' : Set (Fin k) := eOpt '' {v | v.1 ∈ Snew \ {some a_ev}}
                have hAdj'' : ∀ u v, G''.Adj (eOpt u) (eOpt v) ↔
                    ((pivot Gnew (some a_ev) none).induce {x | x ≠ none}).Adj u v :=
                  fun u v ↦ by simp [G'']
                have hB''_k : IsBipartiteOn G'' S'' :=
                  (isBipartiteOn_congr eOpt _ _ G'' S'' hAdj'' rfl).mp hB''
                have h2''_k : IsTwoIncident G'' S'' :=
                  (isTwoIncident_congr eOpt _ _ G'' S'' hAdj'' rfl).mp h2''
                have h5''_k : Prop5 G'' S'' :=
                  (prop5_congr eOpt _ _ G'' S'' hAdj'' rfl).mp h5''
                have hOdd''_k : ∀ v : Fin k, Odd (Set.ncard (G''.neighborSet v)) := fun v ↦ by
                  have hEq : eOpt '' (((pivot Gnew (some a_ev) none).induce
                      {x | x ≠ none}).neighborSet (eOpt.symm v)) = G''.neighborSet v := by
                    ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
                    constructor
                    · rintro ⟨x, hx, rfl⟩; simpa [G''] using hx
                    · intro hw; exact ⟨eOpt.symm w, hw, by simp⟩
                  rw [← hEq, Set.ncard_image_of_injective _ eOpt.injective]
                  exact hAllOdd'' (eOpt.symm v)
                by_cases hD1 : ∃ a ∈ S'', Set.ncard (G''.neighborSet a) = 1
                · obtain ⟨a, ha, ha1⟩ := hD1
                  obtain ⟨hBd, h2d, h5d⟩ :=
                    delete_deg1_in_S_preserves G'' S'' hB''_k h2''_k h5''_k ha ha1
                  exact hrec_sub _ _ (hcard_ne1 a) hBd h2d h5d
                · push Not at hD1
                  by_cases hTw : ∃ a₁ ∈ S'', ∃ a₂ ∈ S'', a₁ ≠ a₂ ∧ IsTwin G'' a₁ a₂
                  · obtain ⟨a₁, ha₁, a₂, ha₂, hne, htw⟩ := hTw
                    obtain ⟨hBt, h2t, h5t⟩ :=
                      delete_twin_pair_in_S_preserves G'' S'' hB''_k h2''_k h5''_k ha₁ ha₂ hne htw
                    exact hrec_sub _ _ (hcard_ne2 a₁ a₂) hBt h2t h5t
                  · push Not at hTw
                    exact ⟨k, G'', S'', by omega, hB''_k,
                      props2to4_of_odd_noDeg1_noTwins G'' S'' hB''_k h2''_k hOdd''_k hD1 hTw,
                      h5''_k⟩
              · have hAllOdd_n : ∀ x : Option (Fin k), Odd (Set.ncard (Gnew.neighborSet x)) :=
                  fun x ↦ by
                    cases x with
                    | none => exact hnone_odd
                    | some u => exact hOdd_some u
                let e := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin k)) = k + 1 by
                  simp [Fintype.card_option, Fintype.card_fin])
                let Gf : SimpleGraph (Fin (k + 1)) :=
                  { Adj := fun i j ↦ Gnew.Adj (e.symm i) (e.symm j)
                    symm := ⟨fun _ _ h ↦ h.symm⟩
                    loopless := ⟨fun _ h ↦ SimpleGraph.irrefl _ h⟩ }
                have hAdj : ∀ u v, Gf.Adj (e u) (e v) ↔ Gnew.Adj u v := fun u v ↦ by simp [Gf]
                have hOdd_f : ∀ i : Fin (k + 1), Odd (Set.ncard (Gf.neighborSet i)) := fun i ↦ by
                  have hEq : e '' Gnew.neighborSet (e.symm i) = Gf.neighborSet i := by
                    ext j; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
                    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [Gf] using hx,
                      fun hj ↦ ⟨e.symm j, hj, by simp⟩⟩
                  rw [← hEq, Set.ncard_image_of_injective _ e.injective]
                  exact hAllOdd_n (e.symm i)
                have hNoD1_f : ∀ a ∈ e '' Snew, Set.ncard (Gf.neighborSet a) ≠ 1 := by
                  rintro _ ⟨x, hx, rfl⟩
                  have hEq : e '' Gnew.neighborSet x = Gf.neighborSet (e x) := by
                    ext j; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
                    exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hAdj x y).mpr hy,
                      fun hj ↦ ⟨e.symm j, (hAdj x (e.symm j)).mp (by simpa using hj), by simp⟩⟩
                  rw [← hEq, Set.ncard_image_of_injective _ e.injective]
                  exact hNoDeg1_n x hx
                have hNoTw_f : ∀ a₁ ∈ e '' Snew, ∀ a₂ ∈ e '' Snew, a₁ ≠ a₂ → ¬ IsTwin Gf a₁ a₂ := by
                  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne htw
                  apply hNoTwin_n x₁ hx₁ x₂ hx₂ (fun h ↦ hne (h ▸ rfl))
                  rw [isTwin_iff] at htw ⊢
                  ext y
                  have hmem : e y ∈ Gf.neighborSet (e x₁) \ {e x₂} ↔
                      e y ∈ Gf.neighborSet (e x₂) \ {e x₁} := by rw [htw]
                  simpa [hAdj, e.injective.eq_iff] using hmem
                exact ⟨k + 1, Gf, e '' Snew, le_rfl,
                  (isBipartiteOn_congr e Gnew Snew Gf _ hAdj rfl).mp hB_n,
                  props2to4_of_odd_noDeg1_noTwins Gf (e '' Snew)
                    ((isBipartiteOn_congr e Gnew Snew Gf _ hAdj rfl).mp hB_n)
                    ((isTwoIncident_congr e Gnew Snew Gf _ hAdj rfl).mp h2_n)
                    hOdd_f hNoD1_f hNoTw_f,
                  (prop5_congr e Gnew Snew Gf _ hAdj rfl).mp h5_n⟩
            · push Not at hEvenS
              have hAllOdd : ∀ v : Fin k, Odd (Set.ncard (G.neighborSet v)) := fun v ↦ by
                by_cases hv : v ∈ S
                · exact hEvenS v hv
                · exact hOddC v hv
              exact ⟨k, G, S, Nat.le_succ k, hBip,
                props2to4_of_odd_noDeg1_noTwins G S hBip h2inc hAllOdd hDeg1S hTwinS, hP5⟩

/-- **Lemma 1 (`lemma:reduction`, `main.tex:374-383`)**:
If there exists an `n`-qubit counterexample to the LU-LC conjecture with `n ≤ 31`, then there
exists a bipartite graph `(G', S')` on `m ≤ n + 1` vertices satisfying Properties 2–5. -/
theorem lemma_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 31) (G : SimpleGraph V) (hCE : ¬ LULCHolds G) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (S' : Set (Fin m)),
      m ≤ Fintype.card V + 1 ∧ IsBipartiteOn G' S' ∧ Props2to4 G' S' ∧ Prop5 G' S' := by
  classical
  rw [lulcHolds_iff] at hCE
  push Not at hCE
  obtain ⟨G₂, hLU, hNotLC⟩ := hCE
  have hLU2LC := prop_lulc_less_than_31_qubits hcard G G₂ hLU
  have hNotLCRel : ¬ LCRelated G G₂ := fun h ↦
    hNotLC ((lcEquiv_graphState_iff_lcRelated G G₂).mpr h)
  rcases (lu2lcRelated_iff G G₂).mp hLU2LC with hLC | ⟨G₀, S₀, hLC1, h2inc0, hLC2⟩
  · exact (hNotLCRel hLC).elim
  · have hP5_0 : Prop5 G₀ S₀ := by
      rw [prop5_iff]
      rintro ⟨A, hAS, hEq⟩
      have hIndA : G₀.IsIndepSet A := ((isTwoIncident_iff G₀ S₀).mp h2inc0).1.mono hAS
      have hLCA : LCRelated G₀ (twoLocalComp G₀ S₀) := by
        rw [hEq, ← Set.coe_toFinset A]
        exact lcRelated_localCompSet G₀ A.toFinset (by simpa using hIndA)
      exact hNotLCRel ((hLC1.trans hLCA).trans hLC2)
    obtain ⟨hBip1, h2inc1, hP5_1⟩ := drop_compl_edges_preserves G₀ S₀ h2inc0 hP5_0
    let H :=
      ({ Adj := fun u v ↦ G₀.Adj u v ∧ (u ∈ S₀ ∨ v ∈ S₀)
         symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
         loopless := ⟨fun u ⟨h, _⟩ ↦ G₀.loopless.irrefl u h⟩ } : SimpleGraph V)
    let e := Fintype.equivFin V
    let Hfin : SimpleGraph (Fin (Fintype.card V)) :=
      { Adj := fun i j ↦ H.Adj (e.symm i) (e.symm j)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ SimpleGraph.irrefl _ h⟩ }
    have hAdj : ∀ u v, Hfin.Adj (e u) (e v) ↔ H.Adj u v := fun u v ↦ by simp [Hfin]
    exact reduction_induction (Fintype.card V) Hfin (e '' S₀)
      ((isBipartiteOn_congr e H S₀ Hfin _ hAdj rfl).mp hBip1)
      ((isTwoIncident_congr e H S₀ Hfin _ hAdj rfl).mp h2inc1)
      ((prop5_congr e H S₀ Hfin _ hAdj rfl).mp hP5_1)

end Papers.arxiv_2603_25219

end
