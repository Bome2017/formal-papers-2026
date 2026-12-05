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
public import Papers.arxiv_2603_25219.UnitalTriorthogonal

import Papers.arxiv_2603_25219.DiagonalNormalForm
import Papers.arxiv_2603_25219.PivotOps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lemmas 2–3 and Appendix Lemma 9: Bipartite Graphs and Unital Triorthogonal Subspaces

This module proves:

* `notwins_nodeg1` (**Appendix Lemma 9**, `lemma:notwins_nodeg1`, `main.tex:957-965`): in a
  bipartite graph `(G, S)` where every vertex has odd degree and `S` is 2-incident with no
  degree-1 vertices, `Sᶜ` has no degree-1 vertices and no twins.
* `lemma_matrix` (**Lemma 2**, `lemma:matrix`, `main.tex:556-563`): characterization of
  `Props2to4 G S` in terms of odd column weights, distinct columns, and triorthogonality of rows
  of `graphMatrix G S`.
* `isUnitalTriorthogonal_graphMatrixCode`: `Props2to4 G S` implies
  `IsUnitalTriorthogonal (graphMatrixCode G S)`.
* `graphMatrixCode_pivot_eq` and `props2to4_pivot`: pivoting a bipartite graph preserves its
  row space `graphMatrixCode` and `Props2to4`.
* `bipartiteTriGraph_quot_equiv_unitalTriorthogonal` (**Lemma 3**, `main.tex:571-573`):
  one-to-one correspondence between `BipartiteTriGraph V` modulo `PivotPermRel` and unital
  triorthogonal subspaces on `V` modulo `TauCeti.IsPermutationEquivalent`.
-/

public section

noncomputable section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2603_25219

private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma z2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma natCast_z2_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n :=
  ZMod.natCast_eq_zero_iff_even

private lemma natCast_z2_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← natCast_z2_eq_zero_iff]
  rcases z2_cases (n : ZMod 2) with h | h <;> simp [h]

/-! ### 1. Appendix Lemma 9 (`lemma:notwins_nodeg1`) -/

/-- **Appendix Lemma 9 (`lemma:notwins_nodeg1`, `main.tex:957-965`)**:
Let `G` be bipartite with respect to `(S, Sᶜ)` where every vertex has odd degree, `S` is
2-incident, and `S` contains no vertices of degree 1. Then `Sᶜ` contains no vertices of degree 1
and no twins. -/
theorem notwins_nodeg1 {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S)
    (hOdd : ∀ v : V, Odd (Set.ncard (G.neighborSet v)))
    (h2inc : IsTwoIncident G S)
    (hNoDeg1S : ∀ a ∈ S, Set.ncard (G.neighborSet a) ≠ 1) :
    (∀ b ∈ Sᶜ, Set.ncard (G.neighborSet b) ≠ 1) ∧
    (∀ b ∈ Sᶜ, ∀ c ∈ Sᶜ, b ≠ c → ¬ IsTwin G b c) := by
  rw [isBipartiteOn_iff] at hBip
  rw [isTwoIncident_iff] at h2inc
  have hnbr_compl : ∀ b ∈ Sᶜ, G.neighborSet b ⊆ S := fun b hb a ha ↦ by
    by_contra haS
    exact hBip.2 hb haS (G.ne_of_adj ha) ha
  have hnbr_S : ∀ a ∈ S, G.neighborSet a ⊆ Sᶜ := fun a ha b hb ↦ by
    intro hbS; exact hBip.1 ha hbS (G.ne_of_adj hb) hb
  refine ⟨?_, ?_⟩
  · intro b hb hdeg1
    obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp hdeg1
    have hba : G.Adj b a := by
      have : a ∈ G.neighborSet b := by rw [ha_eq]; exact Set.mem_singleton a
      exact this
    have haS : a ∈ S := hnbr_compl b hb hba
    have hdeg_a_gt1 : 1 < Set.ncard (G.neighborSet a) := by
      have hne1 := hNoDeg1S a haS
      have hpos : 0 < Set.ncard (G.neighborSet a) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hba.symm⟩
      omega
    have hdiff_ne : (G.neighborSet a \ {b}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : G.neighborSet a ⊆ {b} := Set.sdiff_eq_empty.mp hemp
      have hle : Set.ncard (G.neighborSet a) ≤ Set.ncard ({b} : Set V) :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at hle; omega
    obtain ⟨c, hac, hcb⟩ := hdiff_ne
    have hcC : c ∈ Sᶜ := hnbr_S a haS hac
    have hcb' : b ≠ c := fun h ↦ hcb h.symm
    have hcomm : {x ∈ S | G.Adj x b ∧ G.Adj x c} = {a} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hxb, _⟩
        have hx_in : x ∈ G.neighborSet b := hxb.symm
        rw [ha_eq] at hx_in; exact Set.mem_singleton_iff.mp hx_in
      · rintro rfl; exact ⟨haS, hba.symm, hac⟩
    have hev := h2inc.2.1 b hb c hcC hcb'
    rw [hcomm, Set.ncard_singleton] at hev
    exact Nat.not_even_one hev
  · intro b hb c hc hbc htwin
    rw [isTwin_iff] at htwin
    have hnot_adj : ¬ G.Adj b c := fun h ↦ hBip.2 hb hc hbc h
    have hnbr_eq : G.neighborSet b = G.neighborSet c := by
      have h1 : G.neighborSet b \ {c} = G.neighborSet b :=
        Set.sdiff_singleton_eq_self (fun h ↦ hnot_adj h)
      have h2 : G.neighborSet c \ {b} = G.neighborSet c :=
        Set.sdiff_singleton_eq_self (fun h ↦ hnot_adj h.symm)
      rw [← h1, ← h2, htwin]
    have hcomm : {a ∈ S | G.Adj a b ∧ G.Adj a c} = G.neighborSet b := by
      ext a; simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨_, hab, _⟩; exact hab.symm
      · intro hba
        have hca : G.Adj c a := by
          have : a ∈ G.neighborSet c := hnbr_eq ▸ hba
          exact this
        exact ⟨hnbr_compl b hb hba, hba.symm, hca.symm⟩
    have hev := h2inc.2.1 b hb c hc hbc
    rw [hcomm] at hev
    exact (Nat.not_even_iff_odd.mpr (hOdd b)) hev

/-! ### 2. Lemma 2 (`lemma:matrix`) and unital triorthogonality of `graphMatrixCode` -/

private lemma not_isTwin_across_bipartition {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) (hDeg3 : ∀ v : V, 3 ≤ Set.ncard (G.neighborSet v))
    {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) : ¬ IsTwin G a b := by
  rw [isBipartiteOn_iff] at hBip
  rw [isTwin_iff]
  intro htwin
  have hsub1 : G.neighborSet a \ {b} ⊆ Sᶜ := fun x hx ↦ fun hxS ↦
    hBip.1 ha hxS (G.ne_of_adj hx.1) hx.1
  have hsub2 : G.neighborSet b \ {a} ⊆ S := fun x hx ↦ by
    by_contra hxS; exact hBip.2 hb hxS (G.ne_of_adj hx.1) hx.1
  have hemp : G.neighborSet a \ {b} = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h1 : x ∈ Sᶜ := hsub1 hx
    have h2 : x ∈ S := hsub2 (htwin ▸ hx)
    exact h1 h2
  have hle : Set.ncard (G.neighborSet a) ≤ 1 := by
    have hsub : G.neighborSet a ⊆ {b} := Set.sdiff_eq_empty.mp hemp
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_singleton] at this
  have := hDeg3 a
  omega

private lemma graphMatrix_col_ncard {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) (v : V) :
    let : Decidable (v ∈ S) := Classical.dec (v ∈ S)
    Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1} =
      if v ∈ S then Set.ncard (G.neighborSet v) else 1 := by
  classical
  dsimp only
  rw [isBipartiteOn_iff] at hBip
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv]
    have hbij : Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1} =
        Set.ncard (Subtype.val '' {b : ↥Sᶜ | graphMatrix G S b v = 1}) :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    rw [hbij]; congr 1
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨⟨b, hb⟩, h1, rfl⟩
      rw [graphMatrix_apply_mem G S ⟨b, hb⟩ hv] at h1
      by_contra hnot
      rw [G.adj_comm b v, ite_eq_right hnot] at h1
      exact z2_zero_ne_one h1
    · intro hvu
      have huC : u ∈ Sᶜ := fun huS ↦ hBip.1 hv huS (G.ne_of_adj hvu) hvu
      refine ⟨⟨u, huC⟩, ?_, rfl⟩
      rw [graphMatrix_apply_mem G S ⟨u, huC⟩ hv]
      simp [hvu.symm]
  · rw [ite_eq_right hv]
    have hset : {b : ↥Sᶜ | graphMatrix G S b v = 1} = {⟨v, hv⟩} := by
      ext ⟨b, hb⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
      rw [graphMatrix_apply_not_mem G S ⟨b, hb⟩ hv]
      by_cases hvb : v = b
      · subst hvb; simp
      · simp [hvb, Ne.symm hvb]
    rw [hset, Set.ncard_singleton]

private lemma graphMatrix_triple_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (r₁ r₂ r₃ : ↥Sᶜ) :
    let : Decidable (r₁ = r₂ ∧ r₂ = r₃) := Classical.dec (r₁ = r₂ ∧ r₂ = r₃)
    ∑ v : V, graphMatrix G S r₁ v * graphMatrix G S r₂ v * graphMatrix G S r₃ v =
      (if r₁ = r₂ ∧ r₂ = r₃ then (1 : ZMod 2) else 0) +
      ((Set.ncard {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1 ∧ G.Adj a r₃.1} : ℕ) : ZMod 2) := by
  classical
  dsimp only
  let Sf : Finset V := Set.toFinset S
  rw [← Finset.sum_add_sum_compl Sf]
  have hS_sum :
      (∑ v ∈ Sf, graphMatrix G S r₁ v * graphMatrix G S r₂ v * graphMatrix G S r₃ v) =
      ((Set.ncard {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1 ∧ G.Adj a r₃.1} : ℕ) : ZMod 2) := by
    have hcard :
        Set.ncard {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1 ∧ G.Adj a r₃.1} =
        (Sf.filter fun a ↦ G.Adj a r₁.1 ∧ G.Adj a r₂.1 ∧ G.Adj a r₃.1).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext a
      simp [Sf]
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haS : a ∈ S := Set.mem_toFinset.mp ha
    rw [graphMatrix_apply_mem G S r₁ haS, graphMatrix_apply_mem G S r₂ haS,
      graphMatrix_apply_mem G S r₃ haS]
    by_cases h1 : G.Adj a r₁.1 <;> by_cases h2 : G.Adj a r₂.1 <;> by_cases h3 : G.Adj a r₃.1 <;>
      simp [h1, h2, h3, G.adj_comm r₁.1 a, G.adj_comm r₂.1 a, G.adj_comm r₃.1 a]
  have hC_sum :
      (∑ v ∈ Sfᶜ, graphMatrix G S r₁ v * graphMatrix G S r₂ v * graphMatrix G S r₃ v) =
      if r₁ = r₂ ∧ r₂ = r₃ then (1 : ZMod 2) else 0 := by
    have hterm : ∀ v ∈ Sfᶜ,
        graphMatrix G S r₁ v * graphMatrix G S r₂ v * graphMatrix G S r₃ v =
        if v = r₁.1 ∧ r₁ = r₂ ∧ r₂ = r₃ then (1 : ZMod 2) else 0 := fun v hv ↦ by
      have hvC : v ∉ S := fun h ↦ Finset.mem_compl.mp hv (Set.mem_toFinset.mpr h)
      rw [graphMatrix_apply_not_mem G S r₁ hvC, graphMatrix_apply_not_mem G S r₂ hvC,
        graphMatrix_apply_not_mem G S r₃ hvC]
      by_cases h1 : v = r₁.1
      · by_cases h2 : v = r₂.1
        · by_cases h3 : v = r₃.1
          · have h12 : r₁ = r₂ := Subtype.ext (h1.symm.trans h2)
            have h23 : r₂ = r₃ := Subtype.ext (h2.symm.trans h3)
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left ⟨h1, h12, h23⟩]
            ring
          · have h23 : r₂ ≠ r₃ := fun h ↦ h3 (h2.trans (congrArg Subtype.val h))
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3,
              ite_eq_right (fun h ↦ h23 h.2.2)]
            ring
        · have h12 : r₁ ≠ r₂ := fun h ↦ h2 (h1.trans (congrArg Subtype.val h))
          rw [ite_eq_left h1, ite_eq_right h2, mul_zero, zero_mul]
          exact (ite_eq_right (fun h ↦ h12 h.2.1)).symm
      · rw [ite_eq_right h1, zero_mul, zero_mul]
        exact (ite_eq_right (fun h ↦ h1 h.1)).symm
    rw [Finset.sum_congr rfl hterm]
    by_cases h123 : r₁ = r₂ ∧ r₂ = r₃
    · rw [ite_eq_left h123, Finset.sum_eq_single r₁.1]
      · simp [h123]
      · intro v _ hne; simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_compl.mpr (by rw [Set.mem_toFinset]; exact r₁.2)))
    · rw [ite_eq_right h123]
      exact Finset.sum_eq_zero fun v _ ↦ by simp [h123]
  rw [hS_sum, hC_sum, add_comm]
  by_cases h : r₁ = r₂ ∧ r₂ = r₃ <;> simp [h]

/-- **Lemma 2 (`lemma:matrix`, `main.tex:556-563`)**:
A bipartite graph `G` with bipartition `(S, Sᶜ)` satisfies Properties 2–4 if and only if:
1. every column of `graphMatrix G S` has odd Hamming weight;
2. `graphMatrix G S` has no repeated columns;
3. the entrywise product of any three (not necessarily distinct) rows of `graphMatrix G S` has
   even Hamming weight. -/
theorem lemma_matrix {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) :
    Props2to4 G S ↔
      (∀ v : V, Odd (Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1})) ∧
      (∀ u v : V, u ≠ v → ∃ b : ↥Sᶜ, graphMatrix G S b u ≠ graphMatrix G S b v) ∧
      (∀ r₁ r₂ r₃ : ↥Sᶜ,
        ∑ v : V, graphMatrix G S r₁ v * graphMatrix G S r₂ v * graphMatrix G S r₃ v = 0) := by
  classical
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  constructor
  · intro hP
    rw [props2to4_iff] at hP
    rcases hP with ⟨hDeg, hNoTw, h2inc⟩
    rw [isTwoIncident_iff] at h2inc
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [graphMatrix_col_ncard G S hBip v]
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv]; exact (hDeg v).1
      · rw [ite_eq_right hv]; exact odd_one
    · intro u v huv
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · have hnotTw := hNoTw u v huv
          rw [isTwin_iff] at hnotTw
          have hne_nbr : G.neighborSet u ≠ G.neighborSet v := by
            intro heq
            apply hnotTw
            have h1 : G.neighborSet u \ {v} = G.neighborSet u :=
              Set.sdiff_singleton_eq_self (fun h ↦ hBip'.1 hu hv huv h)
            have h2 : G.neighborSet v \ {u} = G.neighborSet v :=
              Set.sdiff_singleton_eq_self (fun h ↦ hBip'.1 hv hu huv.symm h)
            rw [h1, h2, heq]
          have hex : ∃ b : V, ¬ (G.Adj u b ↔ G.Adj v b) := by
            by_contra hall; push Not at hall
            exact hne_nbr (Set.ext fun b ↦ hall b)
          obtain ⟨b, hb⟩ := hex
          have hbC : b ∈ Sᶜ := by
            by_contra hbS
            have hbS' : b ∈ S := not_not.mp hbS
            have h1 : ¬ G.Adj u b := fun h ↦ hBip'.1 hu hbS' (G.ne_of_adj h) h
            have h2 : ¬ G.Adj v b := fun h ↦ hBip'.1 hv hbS' (G.ne_of_adj h) h
            exact hb ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
          refine ⟨⟨b, hbC⟩, ?_⟩
          rw [graphMatrix_apply_mem G S ⟨b, hbC⟩ hu, graphMatrix_apply_mem G S ⟨b, hbC⟩ hv]
          by_cases h1 : G.Adj b u <;> by_cases h2 : G.Adj b v
          · exact (hb ⟨fun _ ↦ h2.symm, fun _ ↦ h1.symm⟩).elim
          · simp [h1, h2]
          · simp [h1, h2]
          · exact (hb ⟨fun h ↦ (h1 h.symm).elim, fun h ↦ (h2 h.symm).elim⟩).elim
        · have hge3 := (hDeg u).2
          have hex : ∃ b ∈ G.neighborSet u, b ≠ v := by
            by_contra hall; push Not at hall
            have hsub : G.neighborSet u ⊆ {v} := fun b hb ↦ Set.mem_singleton_iff.mpr (hall b hb)
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_singleton] at hle; omega
          obtain ⟨b, hub, hbv⟩ := hex
          have hbC : b ∈ Sᶜ := fun hbS ↦ hBip'.1 hu hbS (G.ne_of_adj hub) hub
          refine ⟨⟨b, hbC⟩, ?_⟩
          rw [graphMatrix_apply_mem G S ⟨b, hbC⟩ hu, graphMatrix_apply_not_mem G S ⟨b, hbC⟩ hv]
          simp [hub.symm, Ne.symm hbv]
      · by_cases hv : v ∈ S
        · have hge3 := (hDeg v).2
          have hex : ∃ b ∈ G.neighborSet v, b ≠ u := by
            by_contra hall; push Not at hall
            have hsub : G.neighborSet v ⊆ {u} := fun b hb ↦ Set.mem_singleton_iff.mpr (hall b hb)
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_singleton] at hle; omega
          obtain ⟨b, hvb, hbu⟩ := hex
          have hbC : b ∈ Sᶜ := fun hbS ↦ hBip'.1 hv hbS (G.ne_of_adj hvb) hvb
          refine ⟨⟨b, hbC⟩, ?_⟩
          rw [graphMatrix_apply_not_mem G S ⟨b, hbC⟩ hu, graphMatrix_apply_mem G S ⟨b, hbC⟩ hv]
          simp [hvb.symm, Ne.symm hbu]
        · refine ⟨⟨u, hu⟩, ?_⟩
          rw [graphMatrix_apply_not_mem G S ⟨u, hu⟩ hu, graphMatrix_apply_not_mem G S ⟨u, hu⟩ hv]
          simp [Ne.symm huv]
    · intro r₁ r₂ r₃
      rw [graphMatrix_triple_sum G S r₁ r₂ r₃]
      by_cases h12 : r₁ = r₂
      · subst h12
        by_cases h13 : r₁ = r₃
        · subst h13
          rw [ite_eq_left ⟨rfl, rfl⟩]
          have hset :
              {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₁.1 ∧ G.Adj a r₁.1} = G.neighborSet r₁.1 := by
            ext a; simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, and_self]
            refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
            by_contra haS; exact hBip'.2 r₁.2 haS (G.ne_of_adj h) h
          rw [hset, (natCast_z2_eq_one_iff _).mpr (hDeg r₁.1).1, z2_add_self]
        · rw [ite_eq_right (fun h ↦ h13 h.2), zero_add]
          have hset : {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₁.1 ∧ G.Adj a r₃.1} =
              {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₃.1} := by
            ext a; simp [and_left_comm]
          rw [hset]
          exact (natCast_z2_eq_zero_iff _).mpr
            (h2inc.2.1 r₁.1 r₁.2 r₃.1 r₃.2 (fun h ↦ h13 (Subtype.ext h)))
      · rw [ite_eq_right (fun h ↦ h12 h.1), zero_add]
        by_cases h13 : r₁ = r₃
        · subst h13
          have hset : {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1 ∧ G.Adj a r₁.1} =
              {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1} := by
            ext a; simp only [Set.mem_ofPred_eq]; tauto
          rw [hset]
          exact (natCast_z2_eq_zero_iff _).mpr
            (h2inc.2.1 r₁.1 r₁.2 r₂.1 r₂.2 (fun h ↦ h12 (Subtype.ext h)))
        · by_cases h23 : r₂ = r₃
          · subst h23
            have hset : {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1 ∧ G.Adj a r₂.1} =
                {a ∈ S | G.Adj a r₁.1 ∧ G.Adj a r₂.1} := by
              ext a; simp only [Set.mem_ofPred_eq]; tauto
            rw [hset]
            exact (natCast_z2_eq_zero_iff _).mpr
              (h2inc.2.1 r₁.1 r₁.2 r₂.1 r₂.2 (fun h ↦ h12 (Subtype.ext h)))
          · exact (natCast_z2_eq_zero_iff _).mpr
              (h2inc.2.2 r₁.1 r₁.2 r₂.1 r₂.2 r₃.1 r₃.2
                (fun h ↦ h12 (Subtype.ext h)) (fun h ↦ h13 (Subtype.ext h))
                (fun h ↦ h23 (Subtype.ext h)))
  · rintro ⟨hOddCol, hDistCol, hTri⟩
    have hOddAll : ∀ v : V, Odd (Set.ncard (G.neighborSet v)) := by
      intro v
      by_cases hv : v ∈ S
      · have h := hOddCol v
        rwa [graphMatrix_col_ncard G S hBip v, ite_eq_left hv] at h
      · have ht := hTri ⟨v, hv⟩ ⟨v, hv⟩ ⟨v, hv⟩
        rw [graphMatrix_triple_sum, ite_eq_left ⟨rfl, rfl⟩] at ht
        have hset : {a ∈ S | G.Adj a v ∧ G.Adj a v ∧ G.Adj a v} = G.neighborSet v := by
          ext a; simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, and_self]
          refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
          by_contra haS; exact hBip'.2 hv haS (G.ne_of_adj h) h
        rw [hset] at ht
        have h1 : ((Set.ncard (G.neighborSet v) : ℕ) : ZMod 2) = 1 := by
          have := congrArg (1 + ·) ht
          simpa [← add_assoc, z2_add_self] using this
        exact (natCast_z2_eq_one_iff _).mp h1
    have h2inc : IsTwoIncident G S := by
      rw [isTwoIncident_iff]
      refine ⟨hBip'.1, ?_, ?_⟩
      · intro u hu v hv huv
        have hne : (⟨u, hu⟩ : ↥Sᶜ) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
        have ht := hTri ⟨u, hu⟩ ⟨u, hu⟩ ⟨v, hv⟩
        rw [graphMatrix_triple_sum, ite_eq_right (fun h ↦ hne h.2), zero_add] at ht
        have hset : {a ∈ S | G.Adj a u ∧ G.Adj a u ∧ G.Adj a v} =
            {a ∈ S | G.Adj a u ∧ G.Adj a v} := by
          ext a; simp only [Set.mem_ofPred_eq]; tauto
        rw [hset] at ht
        exact (natCast_z2_eq_zero_iff _).mp ht
      · intro u hu v hv w hw huv huw hvw
        have hne : (⟨u, hu⟩ : ↥Sᶜ) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
        have ht := hTri ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
        rw [graphMatrix_triple_sum, ite_eq_right (fun h ↦ hne h.1), zero_add] at ht
        exact (natCast_z2_eq_zero_iff _).mp ht
    have hNoDeg1S : ∀ a ∈ S, Set.ncard (G.neighborSet a) ≠ 1 := by
      intro a ha h1
      obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp h1
      have hab : G.Adj a b := by
        have : b ∈ G.neighborSet a := by rw [hb_eq]; exact Set.mem_singleton b
        exact this
      have hbC : b ∈ Sᶜ := fun hbS ↦ hBip'.1 ha hbS (G.ne_of_adj hab) hab
      obtain ⟨r, hr⟩ := hDistCol a b (G.ne_of_adj hab)
      rw [graphMatrix_apply_mem G S r ha, graphMatrix_apply_not_mem G S r hbC] at hr
      have hiff : G.Adj r.1 a ↔ b = r.1 := by
        constructor
        · intro hra
          have : r.1 ∈ G.neighborSet a := hra.symm
          rw [hb_eq] at this; exact (Set.mem_singleton_iff.mp this).symm
        · rintro rfl; exact hab.symm
      exact hr (by by_cases h : b = r.1 <;> simp [hiff, h])
    obtain ⟨hNoDeg1C, hNoTwC⟩ := notwins_nodeg1 G S hBip hOddAll h2inc hNoDeg1S
    have hDeg3 : ∀ v : V, 3 ≤ Set.ncard (G.neighborSet v) := by
      intro v
      rcases hOddAll v with ⟨k, hk⟩
      have hne1 : Set.ncard (G.neighborSet v) ≠ 1 := by
        by_cases hv : v ∈ S
        · exact hNoDeg1S v hv
        · exact hNoDeg1C v hv
      omega
    rw [props2to4_iff]
    refine ⟨fun v ↦ ⟨hOddAll v, hDeg3 v⟩, ?_, h2inc⟩
    intro u v huv
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · intro htw
        rw [isTwin_iff] at htw
        obtain ⟨r, hr⟩ := hDistCol u v huv
        rw [graphMatrix_apply_mem G S r hu, graphMatrix_apply_mem G S r hv] at hr
        have h1 : G.Adj r.1 u ↔ G.Adj r.1 v := by
          have hr_ne_u : r.1 ≠ u := fun h ↦ r.2 (h ▸ hu)
          have hr_ne_v : r.1 ≠ v := fun h ↦ r.2 (h ▸ hv)
          constructor
          · intro hru
            have : r.1 ∈ G.neighborSet u \ {v} := ⟨hru.symm, hr_ne_v⟩
            rw [htw] at this; exact this.1.symm
          · intro hrv
            have : r.1 ∈ G.neighborSet v \ {u} := ⟨hrv.symm, hr_ne_u⟩
            rw [← htw] at this; exact this.1.symm
        exact hr (by simp [h1])
      · exact not_isTwin_across_bipartition G S hBip hDeg3 hu hv
    · by_cases hv : v ∈ S
      · intro htw
        exact not_isTwin_across_bipartition G S hBip hDeg3 hv hu
          ((isTwin_iff _ _ _).mpr ((isTwin_iff _ _ _).mp htw).symm)
      · exact hNoTwC u hu v hv huv

/-- Every bipartite graph satisfying Properties 2–4 generates a unital triorthogonal subspace. -/
theorem isUnitalTriorthogonal_graphMatrixCode {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) (hProps : Props2to4 G S) :
    IsUnitalTriorthogonal (graphMatrixCode G S) := by
  classical
  obtain ⟨hOddCol, hDistCol, hTri⟩ := (lemma_matrix G S hBip).mp hProps
  rw [isUnitalTriorthogonal_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hones : (fun _ : V ↦ (1 : ZMod 2)) = ∑ b : ↥Sᶜ, fun v ↦ graphMatrix G S b v := by
      ext v
      rw [Finset.sum_apply]
      have hcard :
          (∑ b : ↥Sᶜ, graphMatrix G S b v) =
          ((Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1} : ℕ) : ZMod 2) := by
        have hnc : Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1} =
            (Finset.univ.filter fun b : ↥Sᶜ ↦ graphMatrix G S b v = 1).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
        rw [hnc, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rcases z2_cases (graphMatrix G S b v) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hcard, (natCast_z2_eq_one_iff _).mpr (hOddCol v)]
    rw [hones, graphMatrixCode_def]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.subset_span ⟨b, rfl⟩
  · have h2 : ∀ (r₁ r₂ : ↥Sᶜ) (w₃ : V → ZMod 2), w₃ ∈ graphMatrixCode G S →
        ∑ v : V, graphMatrix G S r₁ v * graphMatrix G S r₂ v * w₃ v = 0 := by
      intro r₁ r₂ w₃ hw₃
      rw [graphMatrixCode_def] at hw₃
      refine Submodule.span_induction (p := fun w _ ↦
        ∑ v : V, graphMatrix G S r₁ v * graphMatrix G S r₂ v * w v = 0) ?_ ?_ ?_ ?_ hw₃
      · rintro _ ⟨r₃, rfl⟩; exact hTri r₁ r₂ r₃
      · simp
      · intro x y _ _ hx hy
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro c x _ hx
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hx, mul_zero]
    have h3 : ∀ (r₁ : ↥Sᶜ) (w₂ w₃ : V → ZMod 2),
        w₂ ∈ graphMatrixCode G S → w₃ ∈ graphMatrixCode G S →
        ∑ v : V, graphMatrix G S r₁ v * w₂ v * w₃ v = 0 := by
      intro r₁ w₂ w₃ hw₂ hw₃
      rw [graphMatrixCode_def] at hw₂
      refine Submodule.span_induction (p := fun w _ ↦
        ∑ v : V, graphMatrix G S r₁ v * w v * w₃ v = 0) ?_ ?_ ?_ ?_ hw₂
      · rintro _ ⟨r₂, rfl⟩; exact h2 r₁ r₂ w₃ hw₃
      · simp
      · intro x y _ _ hx hy
        have hadd : ∀ v, graphMatrix G S r₁ v * (x + y) v * w₃ v =
            graphMatrix G S r₁ v * x v * w₃ v + graphMatrix G S r₁ v * y v * w₃ v :=
          fun v ↦ by simp only [Pi.add_apply]; ring
        simp_rw [hadd, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro c x _ hx
        have hsmul : ∀ v, graphMatrix G S r₁ v * (c • x) v * w₃ v =
            c * (graphMatrix G S r₁ v * x v * w₃ v) := fun v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hsmul, ← Finset.mul_sum, hx, mul_zero]
    intro w₁ hw₁ w₂ hw₂ w₃ hw₃
    rw [graphMatrixCode_def] at hw₁
    refine Submodule.span_induction (p := fun w _ ↦
      ∑ v : V, w v * w₂ v * w₃ v = 0) ?_ ?_ ?_ ?_ hw₁
    · rintro _ ⟨r₁, rfl⟩; exact h3 r₁ w₂ w₃ hw₂ hw₃
    · simp
    · intro x y _ _ hx hy
      have hadd : ∀ v, (x + y) v * w₂ v * w₃ v =
          x v * w₂ v * w₃ v + y v * w₂ v * w₃ v := fun v ↦ by simp only [Pi.add_apply]; ring
      simp_rw [hadd, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      have hsmul : ∀ v, (c • x) v * w₂ v * w₃ v = c * (x v * w₂ v * w₃ v) := fun v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hsmul, ← Finset.mul_sum, hx, mul_zero]
  · intro u v huv
    obtain ⟨b, hb⟩ := hDistCol u v huv
    refine ⟨graphMatrix G S b, ?_, hb⟩
    rw [graphMatrixCode_def]; exact Submodule.subset_span ⟨b, rfl⟩

/-! ### 3. Pivoting and vertex permutations on `graphMatrixCode` -/

/-- Pivoting a bipartite graph `(G, S)` on an edge `a ~ b` (`a ∈ S, b ∈ Sᶜ`) produces a bipartite
graph with bipartition `(symmDiff S {a, b}, (symmDiff S {a, b})ᶜ)`. -/
theorem isBipartiteOn_pivot {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b) :
    IsBipartiteOn (pivot G a b) (symmDiff S {a, b}) := by
  classical
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have hne : a ≠ b := G.ne_of_adj hab
  have hbnotS : b ∉ S := hb
  have hmem_symm : ∀ u : V, u ∈ symmDiff S {a, b} ↔ (u ∈ S ∧ u ≠ a) ∨ u = b := fun u ↦ by
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hua : u = a
    · rw [hua]; simp [ha, hne]
    · by_cases hub : u = b
      · rw [hub]; simp [hbnotS, hne.symm]
      · simp [hua, hub]
  rw [isBipartiteOn_iff]
  constructor
  · intro u hu v hv huv hadj
    rw [pivot_adj G hab] at hadj
    rcases (hmem_symm u).mp hu with ⟨huS, hua⟩ | hub
    · rcases (hmem_symm v).mp hv with ⟨hvS, hva⟩ | hvb
      · have hub' : u ≠ b := fun h ↦ hbnotS (h ▸ huS)
        have hvb' : v ≠ b := fun h ↦ hbnotS (h ▸ hvS)
        have hau : ¬ G.Adj a u := fun h ↦ hBip'.1 ha huS (G.ne_of_adj h) h
        have hav : ¬ G.Adj a v := fun h ↦ hBip'.1 ha hvS (G.ne_of_adj h) h
        have huv0 : ¬ G.Adj u v := fun h ↦ hBip'.1 huS hvS huv h
        simp [hua, hva, hub', hvb', hau, hav, huv0] at hadj
      · rw [hvb] at hadj
        have hub' : u ≠ b := fun h ↦ hbnotS (h ▸ huS)
        have hau : ¬ G.Adj a u := fun h ↦ hBip'.1 ha huS (G.ne_of_adj h) h
        simp [hua, hne.symm, hub', hau] at hadj
    · rw [hub] at hadj
      rcases (hmem_symm v).mp hv with ⟨hvS, hva⟩ | hvb
      · have hav : ¬ G.Adj a v := fun h ↦ hBip'.1 ha hvS (G.ne_of_adj h) h
        simp [hne.symm, hva, hav] at hadj
      · exact huv (hub.trans hvb.symm)
  · intro u hu v hv huv hadj
    rw [pivot_adj G hab] at hadj
    have hu' : (u ∉ S ∧ u ≠ b) ∨ u = a := by
      have hnot := mt (hmem_symm u).mpr hu
      push Not at hnot
      by_cases hua : u = a
      · exact Or.inr hua
      · exact Or.inl ⟨fun huS ↦ hua (hnot.1 huS), hnot.2⟩
    have hv' : (v ∉ S ∧ v ≠ b) ∨ v = a := by
      have hnot := mt (hmem_symm v).mpr hv
      push Not at hnot
      by_cases hva : v = a
      · exact Or.inr hva
      · exact Or.inl ⟨fun hvS ↦ hva (hnot.1 hvS), hnot.2⟩
    rcases hu' with ⟨huC, hub⟩ | hua
    · rcases hv' with ⟨hvC, hvb⟩ | hva
      · have hua' : u ≠ a := fun h ↦ huC (h ▸ ha)
        have hva' : v ≠ a := fun h ↦ hvC (h ▸ ha)
        have hbu : ¬ G.Adj b u := fun h ↦ hBip'.2 hb huC (G.ne_of_adj h) h
        have hbv : ¬ G.Adj b v := fun h ↦ hBip'.2 hb hvC (G.ne_of_adj h) h
        have huv0 : ¬ G.Adj u v := fun h ↦ hBip'.2 huC hvC huv h
        simp [hua', hva', hub, hvb, hbu, hbv, huv0] at hadj
      · rw [hva] at hadj
        have hua' : u ≠ a := fun h ↦ huC (h ▸ ha)
        have hbu : ¬ G.Adj b u := fun h ↦ hBip'.2 hb huC (G.ne_of_adj h) h
        simp [hne, hua', hub, hbu] at hadj
    · rw [hua] at hadj
      rcases hv' with ⟨hvC, hvb⟩ | hva
      · have hbv : ¬ G.Adj b v := fun h ↦ hBip'.2 hb hvC (G.ne_of_adj h) h
        simp [hne, hvb, hbv] at hadj
      · exact huv (hua.trans hva.symm)

/-- Pivoting a bipartite graph `(G, S)` on an edge `a ~ b` (`a ∈ S, b ∈ Sᶜ`) corresponds to
invertible row operations on `graphMatrix G S` and preserves `graphMatrixCode G S`. -/
theorem graphMatrixCode_pivot_eq {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b) :
    graphMatrixCode (pivot G a b) (symmDiff S {a, b}) = graphMatrixCode G S := by
  classical
  have hBip' := (isBipartiteOn_iff G S).mp hBip
  have hne : a ≠ b := G.ne_of_adj hab
  have hbnotS : b ∉ S := hb
  set S' : Set V := symmDiff S {a, b}
  have hmem_S' : ∀ u : V, u ∈ S' ↔ (u ∈ S ∧ u ≠ a) ∨ u = b := fun u ↦ by
    simp only [S', Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hua : u = a
    · rw [hua]; simp [ha, hne]
    · by_cases hub : u = b
      · rw [hub]; simp [hbnotS, hne.symm]
      · simp [hua, hub]
  have haC' : a ∈ S'ᶜ := fun h ↦ by
    rcases (hmem_S' a).mp h with ⟨_, hne'⟩ | hne'
    · exact hne' rfl
    · exact hne hne'
  have hbS' : b ∈ S' := (hmem_S' b).mpr (Or.inr rfl)
  have hrow_a : graphMatrix (pivot G a b) S' ⟨a, haC'⟩ = graphMatrix G S ⟨b, hb⟩ := by
    ext v
    by_cases hva : v = a
    · rw [hva, graphMatrix_apply_not_mem _ S' ⟨a, haC'⟩ haC', graphMatrix_apply_mem _ S ⟨b, hb⟩ ha]
      simp [hab.symm]
    · by_cases hvb : v = b
      · rw [hvb, graphMatrix_apply_mem _ S' ⟨a, haC'⟩ hbS',
          graphMatrix_apply_not_mem _ S ⟨b, hb⟩ hb]
        have hpa : (pivot G a b).Adj a b := (pivot_adj G hab a b).mpr ⟨hne, by simp⟩
        simp [hpa]
      · by_cases hvS : v ∈ S
        · have hvS' : v ∈ S' := (hmem_S' v).mpr (Or.inl ⟨hvS, hva⟩)
          rw [graphMatrix_apply_mem _ S' ⟨a, haC'⟩ hvS', graphMatrix_apply_mem _ S ⟨b, hb⟩ hvS]
          have hadj_iff : (pivot G a b).Adj a v ↔ G.Adj b v := by
            rw [pivot_adj G hab]; simp [Ne.symm hva, hvb, hne]
          simp [hadj_iff]
        · have hvC' : v ∉ S' := fun h ↦ by
            rcases (hmem_S' v).mp h with ⟨hS, _⟩ | rfl
            · exact hvS hS
            · exact hvb rfl
          rw [graphMatrix_apply_not_mem _ S' ⟨a, haC'⟩ hvC',
            graphMatrix_apply_not_mem _ S ⟨b, hb⟩ hvS]
          simp [hva, hvb]
  have hrow_other : ∀ (r : V) (hr : r ∈ Sᶜ) (hrb : r ≠ b),
      ∃ hr' : r ∈ S'ᶜ,
        graphMatrix (pivot G a b) S' ⟨r, hr'⟩ =
          graphMatrix G S ⟨r, hr⟩ + if G.Adj a r then graphMatrix G S ⟨b, hb⟩ else 0 := by
    intro r hr hrb
    have hra : r ≠ a := fun h ↦ hr (h ▸ ha)
    have hr' : r ∈ S'ᶜ := fun h ↦ by
      rcases (hmem_S' r).mp h with ⟨hS, _⟩ | hEq
      · exact hr hS
      · exact hrb hEq
    refine ⟨hr', ?_⟩
    ext v
    rw [Pi.add_apply]
    by_cases hva : v = a
    · rw [hva, graphMatrix_apply_not_mem _ S' ⟨r, hr'⟩ haC', graphMatrix_apply_mem _ S ⟨r, hr⟩ ha,
        ite_eq_right hra.symm]
      by_cases har : G.Adj a r
      · rw [ite_eq_left har, graphMatrix_apply_mem _ S ⟨b, hb⟩ ha]
        simp [har.symm, hab.symm, z2_add_self]
      · rw [ite_eq_right har]; simp [G.adj_comm r a, har]
    · by_cases hvb : v = b
      · rw [hvb, graphMatrix_apply_mem _ S' ⟨r, hr'⟩ hbS', graphMatrix_apply_not_mem _ S ⟨r, hr⟩ hb]
        have hpa : (pivot G a b).Adj r b ↔ G.Adj a r := by
          rw [pivot_adj G hab]; simp [hrb, hra, hne.symm]
        rw [ite_eq_right hrb.symm, zero_add]
        by_cases har : G.Adj a r
        · rw [ite_eq_left har, graphMatrix_apply_not_mem _ S ⟨b, hb⟩ hb]
          simp [hpa, har]
        · rw [ite_eq_right har]; simp [hpa, har]
      · by_cases hvS : v ∈ S
        · have hvS' : v ∈ S' := (hmem_S' v).mpr (Or.inl ⟨hvS, hva⟩)
          rw [graphMatrix_apply_mem _ S' ⟨r, hr'⟩ hvS', graphMatrix_apply_mem _ S ⟨r, hr⟩ hvS]
          have hbr : ¬ G.Adj b r := fun h ↦ hBip'.2 hb hr hrb.symm h
          have hav : ¬ G.Adj a v := fun h ↦ hBip'.1 ha hvS (G.ne_of_adj h) h
          have hrv_ne : r ≠ v := fun h ↦ hr (h ▸ hvS)
          have hpa : (pivot G a b).Adj r v ↔ ¬ (G.Adj r v ↔ G.Adj a r ∧ G.Adj b v) := by
            rw [pivot_adj G hab]
            simp [hrv_ne, hra, hva, hrb, hvb, hbr, hav]
          by_cases har : G.Adj a r
          · rw [ite_eq_left har, graphMatrix_apply_mem _ S ⟨b, hb⟩ hvS]
            by_cases hrv : G.Adj r v <;> by_cases hbv : G.Adj b v <;>
              simp [hpa, har, hrv, hbv, z2_add_self]
          · rw [ite_eq_right har, Pi.zero_apply, add_zero]
            simp [hpa, har]
        · have hvC' : v ∉ S' := fun h ↦ by
            rcases (hmem_S' v).mp h with ⟨hS, _⟩ | hEq
            · exact hvS hS
            · exact hvb hEq
          rw [graphMatrix_apply_not_mem _ S' ⟨r, hr'⟩ hvC',
            graphMatrix_apply_not_mem _ S ⟨r, hr⟩ hvS]
          by_cases har : G.Adj a r
          · rw [ite_eq_left har, graphMatrix_apply_not_mem _ S ⟨b, hb⟩ hvS]
            simp [hvb]
          · simp [har]
  refine le_antisymm ?_ ?_
  · rw [graphMatrixCode_def, Submodule.span_le]
    rintro _ ⟨⟨r, hr'⟩, rfl⟩
    by_cases hra : r = a
    · subst hra
      have heq : (⟨r, hr'⟩ : ↥S'ᶜ) = ⟨r, haC'⟩ := rfl
      rw [heq, hrow_a, graphMatrixCode_def]
      exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    · have hrC : r ∈ Sᶜ := fun hrS ↦ hr' ((hmem_S' r).mpr (Or.inl ⟨hrS, hra⟩))
      have hrb : r ≠ b := fun h ↦ hr' (h ▸ hbS')
      obtain ⟨hr'', hEq⟩ := hrow_other r hrC hrb
      have hsub : (⟨r, hr'⟩ : ↥S'ᶜ) = ⟨r, hr''⟩ := rfl
      rw [hsub, hEq, graphMatrixCode_def]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨⟨r, hrC⟩, rfl⟩) ?_
      split_ifs
      · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
      · exact Submodule.zero_mem _
  · rw [graphMatrixCode_def, Submodule.span_le]
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    by_cases hrb : r = b
    · subst hrb
      have heq : (⟨r, hr⟩ : ↥Sᶜ) = ⟨r, hb⟩ := rfl
      rw [heq, ← hrow_a, graphMatrixCode_def]
      exact Submodule.subset_span ⟨⟨a, haC'⟩, rfl⟩
    · obtain ⟨hr', hEq⟩ := hrow_other r hr hrb
      have hrec : graphMatrix G S ⟨r, hr⟩ =
          graphMatrix (pivot G a b) S' ⟨r, hr'⟩ +
            if G.Adj a r then graphMatrix (pivot G a b) S' ⟨a, haC'⟩ else 0 := by
        rw [hEq, hrow_a]
        ext v; simp only [Pi.add_apply]
        by_cases har : G.Adj a r
        · rw [ite_eq_left har, add_assoc, z2_add_self, add_zero]
        · simp [har]
      rw [hrec, graphMatrixCode_def]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨⟨r, hr'⟩, rfl⟩) ?_
      split_ifs
      · exact Submodule.subset_span ⟨⟨a, haC'⟩, rfl⟩
      · exact Submodule.zero_mem _

private lemma props2to4_of_isUnitalTriorthogonal_graphMatrixCode {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) (hUT : IsUnitalTriorthogonal (graphMatrixCode G S)) :
    Props2to4 G S := by
  classical
  rw [isUnitalTriorthogonal_iff] at hUT
  rcases hUT with ⟨hOnes, hTri, hSep⟩
  rw [lemma_matrix G S hBip]
  refine ⟨?_, ?_, ?_⟩
  · have hones_sum : (fun _ : V ↦ (1 : ZMod 2)) = ∑ b : ↥Sᶜ, fun v ↦ graphMatrix G S b v := by
      have hex_coeff : ∀ w ∈ graphMatrixCode G S, ∃ c : ↥Sᶜ → ZMod 2,
          w = ∑ b : ↥Sᶜ, c b • fun v ↦ graphMatrix G S b v := by
        intro w hw
        rw [graphMatrixCode_def] at hw
        refine Submodule.span_induction (p := fun w _ ↦
          ∃ c : ↥Sᶜ → ZMod 2, w = ∑ b : ↥Sᶜ, c b • fun v ↦ graphMatrix G S b v) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨b, rfl⟩
          refine ⟨Pi.single b 1, ?_⟩
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · exact ⟨0, by simp⟩
        · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
          exact ⟨cx + cy, by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
        · rintro a x _ ⟨cx, rfl⟩
          exact ⟨a • cx, by simp_rw [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]⟩
      obtain ⟨c, hc⟩ := hex_coeff _ hOnes
      have hc1 : ∀ b : ↥Sᶜ, c b = 1 := fun b ↦ by
        have hv := congrFun hc b.1
        rw [Finset.sum_apply, Finset.sum_eq_single b] at hv
        · rw [Pi.smul_apply, smul_eq_mul, graphMatrix_apply_not_mem G S b b.2] at hv
          simpa using hv.symm
        · intro b' _ hne
          rw [Pi.smul_apply, smul_eq_mul, graphMatrix_apply_not_mem G S b' b.2]
          have hne' : b.1 ≠ b'.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hc]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [hc1 b, one_smul]
    intro v
    have hv := congrFun hones_sum v
    rw [Finset.sum_apply] at hv
    have hcard :
        (∑ b : ↥Sᶜ, graphMatrix G S b v) =
        ((Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1} : ℕ) : ZMod 2) := by
      have hnc : Set.ncard {b : ↥Sᶜ | graphMatrix G S b v = 1} =
          (Finset.univ.filter fun b : ↥Sᶜ ↦ graphMatrix G S b v = 1).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
      rw [hnc, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases z2_cases (graphMatrix G S b v) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcard] at hv
    exact (natCast_z2_eq_one_iff _).mp hv.symm
  · intro u v huv
    obtain ⟨w, hw, hwuv⟩ := hSep u v huv
    by_contra hall; push Not at hall
    have hsame : ∀ x ∈ graphMatrixCode G S, x u = x v := by
      intro x hx
      rw [graphMatrixCode_def] at hx
      refine Submodule.span_induction (p := fun x _ ↦ x u = x v) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨b, rfl⟩; exact hall b
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    exact hwuv (hsame w hw)
  · intro r₁ r₂ r₃
    have hmem : ∀ r : ↥Sᶜ, graphMatrix G S r ∈ graphMatrixCode G S := fun r ↦ by
      rw [graphMatrixCode_def]; exact Submodule.subset_span ⟨r, rfl⟩
    exact hTri _ (hmem r₁) _ (hmem r₂) _ (hmem r₃)

/-- Pivoting a bipartite graph satisfying Properties 2–4 preserves Properties 2–4. -/
theorem props2to4_pivot {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) (hProps : Props2to4 G S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ Sᶜ) (hab : G.Adj a b) :
    Props2to4 (pivot G a b) (symmDiff S {a, b}) := by
  let : Fintype V := Fintype.ofFinite V
  have hUT := isUnitalTriorthogonal_graphMatrixCode G S hBip hProps
  rw [← graphMatrixCode_pivot_eq G S hBip ha hb hab] at hUT
  exact props2to4_of_isUnitalTriorthogonal_graphMatrixCode _ _
    (isBipartiteOn_pivot G S hBip ha hb hab) hUT

/-- Transporting a bipartite graph `(G, S)` along a bijection `σ : V ≃ W` maps `graphMatrixCode`
via `LinearEquiv.funCongrLeft _ _ σ.symm`. -/
theorem graphMatrixCode_map_equiv {V W : Type*} (G : SimpleGraph V) (S : Set V)
    (G' : SimpleGraph W) (S' : Set W) (σ : V ≃ W)
    (hAdj : ∀ u v : V, G'.Adj (σ u) (σ v) ↔ G.Adj u v) (hPart : S' = σ '' S) :
    Submodule.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap
      (graphMatrixCode G S) = graphMatrixCode G' S' := by
  classical
  rw [graphMatrixCode_def, graphMatrixCode_def, Submodule.map_span]
  congr 1; ext r
  simp only [Set.mem_image, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    have hb' : σ b ∈ S'ᶜ := by
      rw [hPart]; rintro ⟨u, hu, heq⟩; exact hb (σ.injective heq ▸ hu)
    refine ⟨⟨σ b, hb'⟩, ?_⟩
    ext w
    obtain ⟨v, rfl⟩ := σ.surjective w
    change graphMatrix G' S' ⟨σ b, hb'⟩ (σ v) = graphMatrix G S ⟨b, hb⟩ (σ.symm (σ v))
    rw [Equiv.symm_apply_apply]
    by_cases hv : v ∈ S
    · have hv' : σ v ∈ S' := hPart ▸ ⟨v, hv, rfl⟩
      rw [graphMatrix_apply_mem G' S' ⟨σ b, hb'⟩ hv', graphMatrix_apply_mem G S ⟨b, hb⟩ hv]
      simp [hAdj]
    · have hv' : σ v ∉ S' := by
        rw [hPart]; rintro ⟨u, hu, heq⟩; exact hv (σ.injective heq ▸ hu)
      rw [graphMatrix_apply_not_mem G' S' ⟨σ b, hb'⟩ hv',
        graphMatrix_apply_not_mem G S ⟨b, hb⟩ hv]
      simp [σ.injective.eq_iff]
  · rintro ⟨⟨b', hb'⟩, rfl⟩
    obtain ⟨b, rfl⟩ := σ.surjective b'
    have hb : b ∈ Sᶜ := fun h ↦ hb' (hPart ▸ ⟨b, h, rfl⟩)
    refine ⟨graphMatrix G S ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, ?_⟩
    ext w
    obtain ⟨v, rfl⟩ := σ.surjective w
    change graphMatrix G S ⟨b, hb⟩ (σ.symm (σ v)) = graphMatrix G' S' ⟨σ b, hb'⟩ (σ v)
    rw [Equiv.symm_apply_apply]
    by_cases hv : v ∈ S
    · have hv' : σ v ∈ S' := hPart ▸ ⟨v, hv, rfl⟩
      rw [graphMatrix_apply_mem G' S' ⟨σ b, hb'⟩ hv', graphMatrix_apply_mem G S ⟨b, hb⟩ hv]
      simp [hAdj]
    · have hv' : σ v ∉ S' := by
        rw [hPart]; rintro ⟨u, hu, heq⟩; exact hv (σ.injective heq ▸ hu)
      rw [graphMatrix_apply_not_mem G' S' ⟨σ b, hb'⟩ hv',
        graphMatrix_apply_not_mem G S ⟨b, hb⟩ hv]
      simp [σ.injective.eq_iff]

/-! ### 4. Lemma 3 (`bipartiteTriGraph_quot_equiv_unitalTriorthogonal`) -/

private lemma graphMatrixCode_infoSet {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Function.Bijective
      (fun w : graphMatrixCode G S ↦ (fun b : ↥Sᶜ ↦ w.1 b.1)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hex_coeff : ∀ w ∈ graphMatrixCode G S, ∃ c : ↥Sᶜ → ZMod 2,
      w = ∑ b : ↥Sᶜ, c b • fun v ↦ graphMatrix G S b v := by
    intro w hw
    rw [graphMatrixCode_def] at hw
    refine Submodule.span_induction (p := fun w _ ↦
      ∃ c : ↥Sᶜ → ZMod 2, w = ∑ b : ↥Sᶜ, c b • fun v ↦ graphMatrix G S b v) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨b, rfl⟩
      refine ⟨Pi.single b 1, ?_⟩
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
      exact ⟨cx + cy, by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
    · rintro a x _ ⟨cx, rfl⟩
      exact ⟨a • cx, by simp_rw [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]⟩
  have hcoord : ∀ (c : ↥Sᶜ → ZMod 2) (b : ↥Sᶜ),
      (∑ b' : ↥Sᶜ, c b' • fun v ↦ graphMatrix G S b' v) b.1 = c b := fun c b ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · rw [Pi.smul_apply, smul_eq_mul, graphMatrix_apply_not_mem G S b b.2]; simp
    · intro b' _ hne
      rw [Pi.smul_apply, smul_eq_mul, graphMatrix_apply_not_mem G S b' b.2]
      have hne' : b.1 ≠ b'.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro w₁ w₂ heq
    obtain ⟨c₁, hc₁⟩ := hex_coeff w₁.1 w₁.2
    obtain ⟨c₂, hc₂⟩ := hex_coeff w₂.1 w₂.2
    apply Subtype.ext
    rw [hc₁, hc₂]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb := congrFun heq b
    dsimp only at hb
    rw [hc₁, hc₂, hcoord c₁ b, hcoord c₂ b] at hb
    rw [hb]
  · intro g
    refine ⟨⟨∑ b : ↥Sᶜ, g b • fun v ↦ graphMatrix G S b v,
      Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (by
        rw [graphMatrixCode_def]; exact Submodule.subset_span ⟨b, rfl⟩)⟩, ?_⟩
    ext b; exact hcoord g b

private lemma pivotPermRel_of_graphMatrixCode_eq {V : Type*} [Finite V]
    (X Y : BipartiteTriGraph V)
    (hEq : graphMatrixCode X.graph X.part = graphMatrixCode Y.graph Y.part) :
    PivotPermRel X Y := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have haux : ∀ (k : ℕ) (X : BipartiteTriGraph V),
      graphMatrixCode X.graph X.part = graphMatrixCode Y.graph Y.part →
      ((Set.toFinset X.partᶜ) \ (Set.toFinset Y.partᶜ)).card = k →
      PivotPermRel X Y := by
    intro k
    induction k with
    | zero =>
      intro X hCode hk0
      have hsub : Set.toFinset X.partᶜ ⊆ Set.toFinset Y.partᶜ :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk0)
      have hcard_eq : (Set.toFinset X.partᶜ).card = (Set.toFinset Y.partᶜ).card := by
        have h1 : Fintype.card ↥(graphMatrixCode X.graph X.part) =
            Fintype.card (↥X.partᶜ → ZMod 2) :=
          Fintype.card_congr (Equiv.ofBijective _ (graphMatrixCode_infoSet X.graph X.part))
        have h2 : Fintype.card ↥(graphMatrixCode Y.graph Y.part) =
            Fintype.card (↥Y.partᶜ → ZMod 2) :=
          Fintype.card_congr (Equiv.ofBijective _ (graphMatrixCode_infoSet Y.graph Y.part))
        have h3 : Fintype.card (↥X.partᶜ → ZMod 2) = Fintype.card (↥Y.partᶜ → ZMod 2) := by
          rw [← h1, ← h2, hCode]
        simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          ← Set.toFinset_card] at h3
        exact Nat.pow_right_injective (by norm_num : 1 < 2) h3
      have hfin_eq : Set.toFinset X.partᶜ = Set.toFinset Y.partᶜ :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hpart_eq : X.part = Y.part := by
        ext v
        have hiff : v ∈ Set.toFinset X.partᶜ ↔ v ∈ Set.toFinset Y.partᶜ := by rw [hfin_eq]
        rw [Set.mem_toFinset, Set.mem_toFinset] at hiff
        exact not_iff_not.mp hiff
      have hgraph_eq : X.graph = Y.graph := by
        ext u v
        by_cases hu : u ∈ X.part
        · by_cases hv : v ∈ X.part
          · have h1 : ¬ X.graph.Adj u v := fun h ↦
              ((isBipartiteOn_iff _ _).mp X.isBipartite).1 hu hv (X.graph.ne_of_adj h) h
            have h2 : ¬ Y.graph.Adj u v := fun h ↦
              ((isBipartiteOn_iff _ _).mp Y.isBipartite).1 (hpart_eq ▸ hu) (hpart_eq ▸ hv)
                (Y.graph.ne_of_adj h) h
            simp [h1, h2]
          · have hvY : v ∈ Y.partᶜ := hpart_eq ▸ hv
            have hrow_eq : graphMatrix X.graph X.part ⟨v, hv⟩ =
                graphMatrix Y.graph Y.part ⟨v, hvY⟩ := by
              have hmemX : graphMatrix X.graph X.part ⟨v, hv⟩ ∈ graphMatrixCode Y.graph Y.part := by
                rw [← hCode, graphMatrixCode_def]; exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
              have hmemY : graphMatrix Y.graph Y.part ⟨v, hvY⟩ ∈
                  graphMatrixCode Y.graph Y.part := by
                rw [graphMatrixCode_def]; exact Submodule.subset_span ⟨⟨v, hvY⟩, rfl⟩
              have hinj := (graphMatrixCode_infoSet Y.graph Y.part).1
              have hsame : (fun b : ↥Y.partᶜ ↦ graphMatrix X.graph X.part ⟨v, hv⟩ b.1) =
                  (fun b : ↥Y.partᶜ ↦ graphMatrix Y.graph Y.part ⟨v, hvY⟩ b.1) := by
                ext ⟨b, hbY⟩
                have hbX : b ∉ X.part := hpart_eq.symm ▸ hbY
                rw [graphMatrix_apply_not_mem _ _ _ hbX, graphMatrix_apply_not_mem _ _ _ hbY]
              exact congrArg Subtype.val
                (hinj (a₁ := ⟨_, hmemX⟩) (a₂ := ⟨_, hmemY⟩) hsame)
            have hu_eq := congrFun hrow_eq u
            rw [graphMatrix_apply_mem _ _ _ hu,
              graphMatrix_apply_mem _ _ _ (hpart_eq ▸ hu)] at hu_eq
            rw [X.graph.adj_comm u v, Y.graph.adj_comm u v]
            by_cases h1 : X.graph.Adj v u <;> by_cases h2 : Y.graph.Adj v u <;>
              simp [h1, h2] at hu_eq ⊢
        · by_cases hv : v ∈ X.part
          · have huY : u ∈ Y.partᶜ := hpart_eq ▸ hu
            have hrow_eq : graphMatrix X.graph X.part ⟨u, hu⟩ =
                graphMatrix Y.graph Y.part ⟨u, huY⟩ := by
              have hmemX : graphMatrix X.graph X.part ⟨u, hu⟩ ∈ graphMatrixCode Y.graph Y.part := by
                rw [← hCode, graphMatrixCode_def]; exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
              have hmemY : graphMatrix Y.graph Y.part ⟨u, huY⟩ ∈
                  graphMatrixCode Y.graph Y.part := by
                rw [graphMatrixCode_def]; exact Submodule.subset_span ⟨⟨u, huY⟩, rfl⟩
              have hinj := (graphMatrixCode_infoSet Y.graph Y.part).1
              have hsame : (fun b : ↥Y.partᶜ ↦ graphMatrix X.graph X.part ⟨u, hu⟩ b.1) =
                  (fun b : ↥Y.partᶜ ↦ graphMatrix Y.graph Y.part ⟨u, huY⟩ b.1) := by
                ext ⟨b, hbY⟩
                have hbX : b ∉ X.part := hpart_eq.symm ▸ hbY
                rw [graphMatrix_apply_not_mem _ _ _ hbX, graphMatrix_apply_not_mem _ _ _ hbY]
              exact congrArg Subtype.val
                (hinj (a₁ := ⟨_, hmemX⟩) (a₂ := ⟨_, hmemY⟩) hsame)
            have hv_eq := congrFun hrow_eq v
            rw [graphMatrix_apply_mem _ _ _ hv,
              graphMatrix_apply_mem _ _ _ (hpart_eq ▸ hv)] at hv_eq
            by_cases h1 : X.graph.Adj u v <;> by_cases h2 : Y.graph.Adj u v <;>
              simp [h1, h2] at hv_eq ⊢
          · have h1 : ¬ X.graph.Adj u v := fun h ↦
              ((isBipartiteOn_iff _ _).mp X.isBipartite).2 hu hv (X.graph.ne_of_adj h) h
            have h2 : ¬ Y.graph.Adj u v := fun h ↦
              ((isBipartiteOn_iff _ _).mp Y.isBipartite).2 (hpart_eq ▸ hu) (hpart_eq ▸ hv)
                (Y.graph.ne_of_adj h) h
            simp [h1, h2]
      have hXY : X = Y := BipartiteTriGraph.ext hgraph_eq hpart_eq
      rw [hXY, pivotPermRel_iff]
      exact Relation.EqvGen.refl Y
    | succ k ih =>
      intro X hCode hk
      have hne : ((Set.toFinset X.partᶜ) \ (Set.toFinset Y.partᶜ)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨b, hb_mem⟩ := hne
      rw [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_toFinset] at hb_mem
      have hbX : b ∈ X.partᶜ := hb_mem.1
      have hbY : b ∉ Y.partᶜ := hb_mem.2
      let row_b : V → ZMod 2 := graphMatrix X.graph X.part ⟨b, hbX⟩
      have hrow_memY : row_b ∈ graphMatrixCode Y.graph Y.part := by
        rw [← hCode, graphMatrixCode_def]; exact Submodule.subset_span ⟨⟨b, hbX⟩, rfl⟩
      have hex_a : ∃ a : ↥Y.partᶜ, row_b a.1 = 1 := by
        by_contra hall; push Not at hall
        have hzero : (fun a : ↥Y.partᶜ ↦ row_b a.1) = (fun _ : ↥Y.partᶜ ↦ (0 : ZMod 2)) :=
          funext fun a ↦ (z2_cases (row_b a.1)).resolve_right (hall a)
        have hinj := (graphMatrixCode_infoSet Y.graph Y.part).1
        have hrb0 : row_b = 0 := congrArg Subtype.val
          (hinj (a₁ := ⟨row_b, hrow_memY⟩) (a₂ := 0) hzero)
        have h1 : row_b b = 1 := by
          simp only [row_b]; rw [graphMatrix_apply_not_mem _ _ _ hbX]; simp
        exact z2_zero_ne_one ((congrFun hrb0 b).symm.trans h1)
      obtain ⟨⟨a, haY⟩, hrow_a⟩ := hex_a
      have haX : a ∈ X.part := by
        by_contra haC
        have h0 := graphMatrix_apply_not_mem X.graph X.part ⟨b, hbX⟩ haC
        have hab_ne : a ≠ b := fun h ↦ hbY (h ▸ haY)
        rw [ite_eq_right hab_ne] at h0
        exact z2_zero_ne_one (h0.symm.trans hrow_a)
      have hab : X.graph.Adj a b := by
        simp only [row_b] at hrow_a
        rw [graphMatrix_apply_mem X.graph X.part ⟨b, hbX⟩ haX] at hrow_a
        by_contra hnot
        simp only [X.graph.adj_comm b a, hnot, ↓reduceIte] at hrow_a
        exact z2_zero_ne_one hrow_a
      let X' : BipartiteTriGraph V :=
        { graph := pivot X.graph a b
          part := symmDiff X.part {a, b}
          isBipartite := isBipartiteOn_pivot X.graph X.part X.isBipartite haX hbX hab
          props2to4 := props2to4_pivot X.graph X.part X.isBipartite X.props2to4 haX hbX hab }
      have hStep : PivotPermStep X X' :=
        (pivotPermStep_iff X X').mpr (Or.inl ⟨a, haX, b, hbX, hab, rfl, rfl⟩)
      have hCode' : graphMatrixCode X'.graph X'.part = graphMatrixCode Y.graph Y.part := by
        simpa [X'] using
          (graphMatrixCode_pivot_eq X.graph X.part X.isBipartite haX hbX hab).trans hCode
      have hne_ab : a ≠ b := X.graph.ne_of_adj hab
      have ha_notY : a ∉ Y.part := haY
      have hb_notX : b ∉ X.part := hbX
      have hb_inY : b ∈ Y.part := not_not.mp hbY
      have hsdiff_eq : (Set.toFinset X'.partᶜ) \ (Set.toFinset Y.partᶜ) =
          ((Set.toFinset X.partᶜ) \ (Set.toFinset Y.partᶜ)).erase b := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase, Set.mem_toFinset, Set.mem_compl_iff,
          X', Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        by_cases hva : v = a
        · rw [hva]; simp [ha_notY]
        · by_cases hvb : v = b
          · rw [hvb]; simp [hb_notX, hb_inY]
          · simp [hva, hvb]
      have hk' : ((Set.toFinset X'.partᶜ) \ (Set.toFinset Y.partᶜ)).card = k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr
          ⟨Set.mem_toFinset.mpr hbX, by simpa using hbY⟩), hk]
        omega
      have hih := (pivotPermRel_iff X' Y).mp (ih X' hCode' hk')
      exact (pivotPermRel_iff X Y).mpr
        (Relation.EqvGen.trans X X' Y (Relation.EqvGen.rel X X' hStep) hih)
  exact haux _ X hEq rfl

/-- Corollary of Lemma 3 injectivity: if two graphs `X Y : BipartiteTriGraph V` have
permutation-equivalent `graphMatrixCode`s, then `PivotPermRel X Y`. -/
theorem pivotPermRel_of_isPermutationEquivalent_graphMatrixCode {V : Type*} [Finite V]
    (X Y : BipartiteTriGraph V)
    (hEquiv : TauCeti.IsPermutationEquivalent
      (graphMatrixCode X.graph X.part) (graphMatrixCode Y.graph Y.part)) :
    PivotPermRel X Y := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := TauCeti.isPermutationEquivalent_iff.mp hEquiv
  let G₁ : SimpleGraph V :=
    { Adj := fun u v ↦ X.graph.Adj (σ.symm u) (σ.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ X.graph.loopless.irrefl (σ.symm u) h⟩ }
  let S₁ : Set V := σ '' X.part
  have hAdj : ∀ u v : V, G₁.Adj (σ u) (σ v) ↔ X.graph.Adj u v := fun u v ↦ by
    simp [G₁]
  have hCode₁ : graphMatrixCode G₁ S₁ = graphMatrixCode Y.graph Y.part := by
    rw [← graphMatrixCode_map_equiv X.graph X.part G₁ S₁ σ hAdj rfl]
    exact hσ
  have hBip₁ : IsBipartiteOn G₁ S₁ := by
    have hB := (isBipartiteOn_iff _ _).mp X.isBipartite
    rw [isBipartiteOn_iff]
    constructor
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
      exact hB.1 hu hv (fun h ↦ hne (congrArg σ h)) ((hAdj u v).mp hadj)
    · intro u hu v hv hne hadj
      obtain ⟨u', rfl⟩ := σ.surjective u
      obtain ⟨v', rfl⟩ := σ.surjective v
      have hu' : u' ∈ X.partᶜ := fun h ↦ hu ⟨u', h, rfl⟩
      have hv' : v' ∈ X.partᶜ := fun h ↦ hv ⟨v', h, rfl⟩
      exact hB.2 hu' hv' (fun h ↦ hne (congrArg σ h)) ((hAdj u' v').mp hadj)
  have hUT : IsUnitalTriorthogonal (graphMatrixCode G₁ S₁) := by
    rw [hCode₁]
    exact isUnitalTriorthogonal_graphMatrixCode Y.graph Y.part Y.isBipartite Y.props2to4
  let X₁ : BipartiteTriGraph V :=
    { graph := G₁
      part := S₁
      isBipartite := hBip₁
      props2to4 := props2to4_of_isUnitalTriorthogonal_graphMatrixCode G₁ S₁ hBip₁ hUT }
  have hStep : PivotPermStep X X₁ :=
    (pivotPermStep_iff X X₁).mpr (Or.inr ⟨σ, hAdj, rfl⟩)
  have hrel1 := (pivotPermRel_iff X₁ Y).mp (pivotPermRel_of_graphMatrixCode_eq X₁ Y hCode₁)
  exact (pivotPermRel_iff X Y).mpr
    (Relation.EqvGen.trans X X₁ Y (Relation.EqvGen.rel X X₁ hStep) hrel1)

/-- **Lemma 3 (`main.tex:571-573`)**:
There is a one-to-one correspondence between equivalence classes of bipartite graphs on `V`
satisfying Properties 2–4 up to pivoting and vertex permutation (`Quot PivotPermRel`), and
isomorphism classes of unital triorthogonal subspaces in $\mathbb{F}_2^V$ up to coordinate
permutation. -/
def bipartiteTriGraph_quot_equiv_unitalTriorthogonal {V : Type*} [Fintype V] :
    Quot (PivotPermRel (V := V)) ≃
      Quot (fun W₁ W₂ : {W : TauCeti.LinearCode (ZMod 2) V // IsUnitalTriorthogonal W} ↦
        TauCeti.IsPermutationEquivalent W₁.1 W₂.1) := by
  classical
  have hperm_refl : ∀ W : TauCeti.LinearCode (ZMod 2) V, TauCeti.IsPermutationEquivalent W W :=
    fun W ↦ TauCeti.isPermutationEquivalent_iff.mpr ⟨Equiv.refl V, by
      ext x; simp [LinearEquiv.funCongrLeft]⟩
  have hperm_symm : ∀ {W₁ W₂ : TauCeti.LinearCode (ZMod 2) V},
      TauCeti.IsPermutationEquivalent W₁ W₂ → TauCeti.IsPermutationEquivalent W₂ W₁ := by
    intro W₁ W₂ h
    obtain ⟨σ, hσ⟩ := TauCeti.isPermutationEquivalent_iff.mp h
    refine TauCeti.isPermutationEquivalent_iff.mpr ⟨σ.symm, ?_⟩
    rw [← hσ]
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      convert hy using 1; ext v; simp
    · intro hx
      refine ⟨(LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm) x, ⟨x, hx, rfl⟩, ?_⟩
      ext v; simp
  have hperm_trans : ∀ {W₁ W₂ W₃ : TauCeti.LinearCode (ZMod 2) V},
      TauCeti.IsPermutationEquivalent W₁ W₂ → TauCeti.IsPermutationEquivalent W₂ W₃ →
      TauCeti.IsPermutationEquivalent W₁ W₃ := by
    intro W₁ W₂ W₃ h₁ h₂
    obtain ⟨σ₁, hσ₁⟩ := TauCeti.isPermutationEquivalent_iff.mp h₁
    obtain ⟨σ₂, hσ₂⟩ := TauCeti.isPermutationEquivalent_iff.mp h₂
    refine TauCeti.isPermutationEquivalent_iff.mpr ⟨σ₁.trans σ₂, ?_⟩
    rw [← hσ₂, ← hσ₁]
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, by ext v; rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by ext v; rfl⟩
  let toFun : Quot (PivotPermRel (V := V)) →
      Quot (fun W₁ W₂ : {W : TauCeti.LinearCode (ZMod 2) V // IsUnitalTriorthogonal W} ↦
        TauCeti.IsPermutationEquivalent W₁.1 W₂.1) :=
    Quot.lift
      (fun X : BipartiteTriGraph V ↦
        Quot.mk _ ⟨graphMatrixCode X.graph X.part,
          isUnitalTriorthogonal_graphMatrixCode X.graph X.part X.isBipartite X.props2to4⟩)
      (fun X Y hRel ↦ by
        rw [pivotPermRel_iff] at hRel
        induction hRel with
        | rel X Y hStep =>
          apply Quot.sound
          rcases (pivotPermStep_iff X Y).mp hStep with
            ⟨a, ha, b, hb, hab, hG, hS⟩ | ⟨σ, hAdj, hPart⟩
          · have hEq : graphMatrixCode Y.graph Y.part = graphMatrixCode X.graph X.part := by
              rw [hG, hS]
              exact graphMatrixCode_pivot_eq X.graph X.part X.isBipartite ha hb hab
            change TauCeti.IsPermutationEquivalent
              (graphMatrixCode X.graph X.part) (graphMatrixCode Y.graph Y.part)
            rw [hEq]
          · exact TauCeti.isPermutationEquivalent_iff.mpr
              ⟨σ, graphMatrixCode_map_equiv X.graph X.part Y.graph Y.part σ hAdj hPart⟩
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  have hBij : Function.Bijective toFun := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quot.ind with
      | _ X =>
        induction q₂ using Quot.ind with
        | _ Y =>
          have hrel_imp : ∀ W₁ W₂, Relation.EqvGen
              (fun A B : {W : TauCeti.LinearCode (ZMod 2) V // IsUnitalTriorthogonal W} ↦
                TauCeti.IsPermutationEquivalent A.1 B.1) W₁ W₂ →
              TauCeti.IsPermutationEquivalent W₁.1 W₂.1 := fun _ _ h ↦ by
            induction h with
            | rel _ _ h => exact h
            | refl _ => exact hperm_refl _
            | symm _ _ _ ih => exact hperm_symm ih
            | trans _ _ _ _ _ ih₁ ih₂ => exact hperm_trans ih₁ ih₂
          have hEquiv := hrel_imp _ _ (Quot.eq.mp heq)
          exact Quot.sound (pivotPermRel_of_isPermutationEquivalent_graphMatrixCode X Y hEquiv)
    · intro q
      induction q using Quot.ind with
      | _ W =>
        obtain ⟨T, hT⟩ := exists_informationSet W.1
        let eT : W.1 ≃ (↥T → ZMod 2) := Equiv.ofBijective _ hT
        let row : ↥T → V → ZMod 2 := fun t ↦ (eT.symm (Pi.single t 1)).1
        have hrow_T : ∀ t t' : ↥T, row t t'.1 = if t' = t then 1 else 0 := fun t t' ↦ by
          have h := congrFun (eT.apply_symm_apply (Pi.single t (1 : ZMod 2))) t'
          change row t t'.1 = (Pi.single t (1 : ZMod 2) : ↥T → ZMod 2) t' at h
          rwa [Pi.single_apply] at h
        let S : Set V := (T : Set V)ᶜ
        let G : SimpleGraph V :=
          { Adj := fun u v ↦
              (∃ hu : u ∈ T, v ∉ T ∧ row ⟨u, hu⟩ v = 1) ∨
              (∃ hv : v ∈ T, u ∉ T ∧ row ⟨v, hv⟩ u = 1)
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun u h ↦ by rcases h with ⟨hu, hnu, _⟩ | ⟨hu, hnu, _⟩ <;> exact hnu hu⟩ }
        have hBip : IsBipartiteOn G S := by
          rw [isBipartiteOn_iff]
          constructor
          · intro u hu v hv _ hadj
            rcases hadj with ⟨huT, _, _⟩ | ⟨hvT, _, _⟩
            · exact hu huT
            · exact hv hvT
          · intro u hu v hv _ hadj
            have huT : u ∈ T := not_not.mp hu
            have hvT : v ∈ T := not_not.mp hv
            rcases hadj with ⟨_, hnv, _⟩ | ⟨_, hnu, _⟩
            · exact hnv hvT
            · exact hnu huT
        have hrow_eq : ∀ b : ↥Sᶜ, graphMatrix G S b = row ⟨b.1, not_not.mp b.2⟩ := by
          intro ⟨b, hb⟩
          have hbT : b ∈ T := not_not.mp hb
          ext v
          by_cases hvS : v ∈ S
          · have hvT : v ∉ T := hvS
            rw [graphMatrix_apply_mem G S ⟨b, hb⟩ hvS]
            have hadj : G.Adj b v ↔ row ⟨b, hbT⟩ v = 1 := by
              constructor
              · rintro (⟨_, _, h⟩ | ⟨hv', _, _⟩)
                · exact h
                · exact (hvT hv').elim
              · intro h; exact Or.inl ⟨hbT, hvT, h⟩
            rcases z2_cases (row ⟨b, hbT⟩ v) with h0 | h1
            · simp [hadj, h0]
            · simp [hadj, h1]
          · have hvT : v ∈ T := not_not.mp hvS
            rw [graphMatrix_apply_not_mem G S ⟨b, hb⟩ hvS, hrow_T ⟨b, hbT⟩ ⟨v, hvT⟩]
            by_cases hvb : v = b
            · subst hvb; simp
            · have hne : (⟨v, hvT⟩ : ↥T) ≠ ⟨b, hbT⟩ := fun h ↦ hvb (congrArg Subtype.val h)
              simp [hvb, hne]
        have hCode_eq : graphMatrixCode G S = W.1 := by
          refine le_antisymm ?_ ?_
          · rw [graphMatrixCode_def, Submodule.span_le]
            rintro _ ⟨b, rfl⟩
            rw [hrow_eq b]
            exact (eT.symm (Pi.single ⟨b.1, not_not.mp b.2⟩ 1)).2
          · intro w hw
            let w' : V → ZMod 2 := ∑ b : ↥Sᶜ, w b.1 • fun v ↦ graphMatrix G S b v
            have hw'_mem : w' ∈ W.1 := Submodule.sum_mem _ fun b _ ↦
              Submodule.smul_mem _ _ (by
                change graphMatrix G S b ∈ W.1
                rw [hrow_eq b]; exact (eT.symm (Pi.single ⟨b.1, not_not.mp b.2⟩ 1)).2)
            have hsame : (fun t : ↥T ↦ w t.1) = (fun t : ↥T ↦ w' t.1) := by
              ext ⟨t, ht⟩
              have htC : t ∈ Sᶜ := fun h ↦ h ht
              simp only [w', Finset.sum_apply]
              rw [Finset.sum_eq_single ⟨t, htC⟩]
              · rw [Pi.smul_apply, smul_eq_mul, graphMatrix_apply_not_mem G S ⟨t, htC⟩ htC]; simp
              · intro b _ hne
                rw [Pi.smul_apply, smul_eq_mul, graphMatrix_apply_not_mem G S b htC]
                have hne' : t ≠ b.1 := fun h ↦ hne (Subtype.ext h.symm)
                simp [hne']
              · intro h; exact (h (Finset.mem_univ _)).elim
            have heq : w = w' :=
              congrArg Subtype.val (hT.1 (a₁ := ⟨w, hw⟩) (a₂ := ⟨w', hw'_mem⟩) hsame)
            rw [heq, graphMatrixCode_def]
            exact Submodule.sum_mem _ fun b _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
        have hProps : Props2to4 G S :=
          props2to4_of_isUnitalTriorthogonal_graphMatrixCode G S hBip (hCode_eq ▸ W.2)
        let X : BipartiteTriGraph V := ⟨G, S, hBip, hProps⟩
        refine ⟨Quot.mk _ X, ?_⟩
        change Quot.mk _ ⟨graphMatrixCode G S, _⟩ = Quot.mk _ W
        congr 1; exact Subtype.ext hCode_eq
  exact Equiv.ofBijective toFun hBij

end Papers.arxiv_2603_25219

end
