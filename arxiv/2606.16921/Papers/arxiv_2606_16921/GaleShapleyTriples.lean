module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.Defs
public import Papers.arxiv_2606_16921.RankThreeReduction

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_16921.FractionalStability

/-!
# Stable Sets of Edges of Size at Most `|V| / 2` in `3`-Uniform Hypergraphs

This module formalizes Section 4 ("Stable sets of edges in $3$-uniform hypergraphs") of Eli Berger
and Ron Holzman, *A sharp bound on the integrality gap in the $3$-set cover problem*
(`arXiv:2606.16921v1`), deriving Proposition 4.1 and Theorem 4.2 from Corollary 1.3 and the
Aharoni–Fleiner theorem.

## Main declarations

- **Proposition 4.1**:
  `Hypergraph.IsUniform.exists_saturated_support_cover_card_le_half_of_propCover`.
- **Theorem 4.2**:
  `Hypergraph.IsUniform.exists_isStableEdgeSet_card_le_half_of_propCover`,
  `Hypergraph.IsUniform.exists_isStableEdgeSet_card_le_half_real_of_propCover`.

## Axioms

All declarations in this file rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) plus any `PropCoverHolds.{u}` hypothesis passed explicitly.
-/

public section

namespace Papers.arxiv_2606_16921

open _root_.Papers.arxiv_2606_16921.Hypergraph
open scoped _root_.Hypergraph

/-! ### Part 1: Step 1 Saturation Process and `V ⊕ Fin 4` Completion (Proposition 4.1) -/

section PropositionSat

private lemma sum_insert_add_delta {α : Type*} [DecidableEq α] (s : Finset α) (t : α)
    (g : α → ℝ) (ht0 : t ∉ s → g t = 0) (δ : ℝ) :
    (∑ e ∈ insert t s, if e = t then g t + δ else g e) = (∑ e ∈ s, g e) + δ := by
  by_cases hts : t ∈ s
  · rw [Finset.insert_eq_of_mem hts]
    have hsplit : ∀ e ∈ s, (if e = t then g t + δ else g e) = g e + (if e = t then δ else 0) :=
      fun e _ ↦ by by_cases heq : e = t <;> simp [heq, add_comm]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_ite_eq' s t (fun _ ↦ δ), ite_eq_left_iff.mpr fun h ↦ (h hts).elim]
  · rw [Finset.sum_insert hts]
    simp only [↓reduceIte, ht0 hts, zero_add]
    rw [add_comm, add_left_inj]
    exact Finset.sum_congr rfl fun e he ↦ ite_eq_right_iff.mpr fun heq ↦ (hts (heq ▸ he)).elim

private lemma sat_step1_saturate_triples {V : Type*} [Fintype V]
    (H₀ : Hypergraph V) {S_orig : Set V}
    (H : Hypergraph V) (f : Set V → ℝ)
    (hspan : IsSpanning H) (hu : H.IsUniform 3) (hf : IsFracMatching H f)
    (hf_supp : ∀ e ∉ E(H), f e = 0) (hS_sub : S_orig ⊆ saturatedVerts H f)
    (hsub_orig : ∀ e ∈ E(H), e ∈ E(H₀) ∨ Disjoint e S_orig) :
    ∃ (H' : Hypergraph V) (f' : Set V → ℝ),
      IsSpanning H' ∧ H'.IsUniform 3 ∧ IsFracMatching H' f' ∧
      (∀ e ∉ E(H'), f' e = 0) ∧ S_orig ⊆ saturatedVerts H' f' ∧
      (∀ e ∈ E(H'), e ∈ E(H₀) ∨ Disjoint e S_orig) ∧
      (Finset.univ.filter fun v : V ↦ vertexCoverWeight H' f' v < 1).card ≤ 2 := by
  classical
  have hind : ∀ (k : ℕ) (H : Hypergraph V) (f : Set V → ℝ),
      (Finset.univ.filter fun v : V ↦ vertexCoverWeight H f v < 1).card = k →
      IsSpanning H → H.IsUniform 3 → IsFracMatching H f →
      (∀ e ∉ E(H), f e = 0) → S_orig ⊆ saturatedVerts H f →
      (∀ e ∈ E(H), e ∈ E(H₀) ∨ Disjoint e S_orig) →
      ∃ (H' : Hypergraph V) (f' : Set V → ℝ),
        IsSpanning H' ∧ H'.IsUniform 3 ∧ IsFracMatching H' f' ∧
        (∀ e ∉ E(H'), f' e = 0) ∧ S_orig ⊆ saturatedVerts H' f' ∧
        (∀ e ∈ E(H'), e ∈ E(H₀) ∨ Disjoint e S_orig) ∧
        (Finset.univ.filter fun v : V ↦ vertexCoverWeight H' f' v < 1).card ≤ 2 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H f hk hspan hu hf hf_supp hS_sub hsub_orig
      let U : Finset V := Finset.univ.filter fun v : V ↦ vertexCoverWeight H f v < 1
      by_cases hU2 : U.card ≤ 2
      · exact ⟨H, f, hspan, hu, hf, hf_supp, hS_sub, hsub_orig, hU2⟩
      · have hne1 : U.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, huU⟩ := hne1
        have hne2 : (U.erase u).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem huU]; omega)
        obtain ⟨v, hvU'⟩ := hne2
        obtain ⟨hvu, hvU⟩ := Finset.mem_erase.mp hvU'
        have hne3 : ((U.erase u).erase v).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hvU', Finset.card_erase_of_mem huU]; omega)
        obtain ⟨w, hwU''⟩ := hne3
        obtain ⟨hwv, hwU'⟩ := Finset.mem_erase.mp hwU''
        obtain ⟨hwu, hwU⟩ := Finset.mem_erase.mp hwU'
        have hu_lt : vertexCoverWeight H f u < 1 := (Finset.mem_filter.mp huU).2
        have hv_lt : vertexCoverWeight H f v < 1 := (Finset.mem_filter.mp hvU).2
        have hw_lt : vertexCoverWeight H f w < 1 := (Finset.mem_filter.mp hwU).2
        let t : Set V := {u, v, w}
        have ht_card : t.ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hvu.symm, hwu.symm]),
            Set.ncard_insert_of_notMem (by simp [hwv.symm]), Set.ncard_singleton]
        have ht_disj : Disjoint t S_orig := Set.disjoint_left.mpr fun x hxt hxS ↦ by
          have hxsat : vertexCoverWeight H f x = 1 := (hS_sub hxS).2
          rcases hxt with rfl | rfl | rfl <;> linarith
        let au : ℝ := 1 - vertexCoverWeight H f u
        let av : ℝ := 1 - vertexCoverWeight H f v
        let aw : ℝ := 1 - vertexCoverWeight H f w
        let δ : ℝ := min au (min av aw)
        have hδ_pos : 0 < δ :=
          lt_min (sub_pos.mpr hu_lt) (lt_min (sub_pos.mpr hv_lt) (sub_pos.mpr hw_lt))
        have hδ_le : ∀ x ∈ t, δ ≤ 1 - vertexCoverWeight H f x := by
          rintro x (rfl | rfl | rfl)
          · exact min_le_left au (min av aw)
          · exact (min_le_right au (min av aw)).trans (min_le_left av aw)
          · exact (min_le_right au (min av aw)).trans (min_le_right av aw)
        have hex_sat : ∃ x₀ ∈ ({u, v, w} : Finset V), δ = 1 - vertexCoverWeight H f x₀ := by
          by_cases h1 : au ≤ min av aw
          · exact ⟨u, by simp, min_eq_left h1⟩
          · push Not at h1
            by_cases h2 : av ≤ aw
            · exact ⟨v, by simp, (min_eq_right (le_of_lt h1)).trans (min_eq_left h2)⟩
            · push Not at h2
              exact ⟨w, by simp, (min_eq_right (le_of_lt h1)).trans (min_eq_right (le_of_lt h2))⟩
        let H₁ : Hypergraph V :=
          { vertexSet := Set.univ
            edgeSet := insert t E(H)
            subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ trivial }
        let f₁ : Set V → ℝ := fun e ↦ if e = t then f t + δ else f e
        have hE₁_eq : edgeFinset H₁ = insert t (edgeFinset H) := by
          ext e; simp [H₁, mem_edgeFinset]
        have hf₁_nn : ∀ e ∈ E(H₁), 0 ≤ f₁ e := fun e he ↦ by
          dsimp only [f₁]; by_cases het : e = t
          · subst het; simp only [↓reduceIte]
            have hft : 0 ≤ f t := by
              by_cases htH : t ∈ E(H)
              · exact hf.1 t htH
              · rw [hf_supp t htH]
            linarith
          · simp only [het, ↓reduceIte]
            rcases he with rfl | heH
            · exact (het rfl).elim
            · exact hf.1 e heH
        have hvwt₁ : ∀ x : V,
            vertexCoverWeight H₁ f₁ x = vertexCoverWeight H f x + (if x ∈ t then δ else 0) := by
          intro x; rw [vertexCoverWeight_eq_sum_ite, vertexCoverWeight_eq_sum_ite, hE₁_eq]
          by_cases hxt : x ∈ t
          · simp only [hxt, ↓reduceIte]
            have hconv : (∑ e ∈ insert t (edgeFinset H), if x ∈ e then f₁ e else 0) =
                ∑ e ∈ insert t (edgeFinset H),
                  if e = t then (if x ∈ t then f t else 0) + δ
                  else (if x ∈ e then f e else 0) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              dsimp only [f₁]; by_cases het : e = t
              · subst het; simp [hxt]
              · simp [het]
            rw [hconv]
            convert sum_insert_add_delta (edgeFinset H) t (fun e ↦ if x ∈ e then f e else 0)
              (fun htnot ↦ by simp [hf_supp t (fun htH ↦ htnot (mem_edgeFinset.mpr htH))]) δ
          · simp only [hxt, ↓reduceIte, add_zero]
            have hconv : (∑ e ∈ insert t (edgeFinset H), if x ∈ e then f₁ e else 0) =
                ∑ e ∈ insert t (edgeFinset H), if x ∈ e then f e else 0 := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              dsimp only [f₁]; by_cases het : e = t
              · subst het; simp [hxt]
              · simp [het]
            rw [hconv]
            by_cases hts : t ∈ edgeFinset H
            · rw [Finset.insert_eq_of_mem hts]
            · rw [Finset.sum_insert hts]; simp [hxt]
        have hf₁_cap : ∀ x ∈ V(H₁), vertexCoverWeight H₁ f₁ x ≤ 1 := fun x hx ↦ by
          rw [hvwt₁]; by_cases hxt : x ∈ t
          · simp only [hxt, ↓reduceIte]; have := hδ_le x hxt; linarith
          · simp only [hxt, ↓reduceIte, add_zero]; exact hf.2 x (hspan ▸ hx)
        have hu₁ : H₁.IsUniform 3 := fun e he ↦ by
          rcases he with rfl | heH
          · exact ⟨Set.toFinite t, ht_card⟩
          · exact hu e heH
        have hf₁_supp : ∀ e ∉ E(H₁), f₁ e = 0 := fun e he ↦ by
          have het : e ≠ t := fun h ↦ he (Or.inl h)
          have heH : e ∉ E(H) := fun h ↦ he (Or.inr h)
          simp [f₁, het, hf_supp e heH]
        have hS_sub₁ : S_orig ⊆ saturatedVerts H₁ f₁ := fun x hxS ↦ by
          obtain ⟨hxV, hxsat⟩ := hS_sub hxS
          refine ⟨trivial, le_antisymm (hf₁_cap x trivial) ?_⟩
          rw [hvwt₁]; by_cases hxt : x ∈ t
          · exact (Set.disjoint_left.mp ht_disj hxt hxS).elim
          · simp [hxt, hxsat]
        have hsub_orig₁ : ∀ e ∈ E(H₁), e ∈ E(H₀) ∨ Disjoint e S_orig := fun e he ↦ by
          rcases he with rfl | heH
          · exact Or.inr ht_disj
          · exact hsub_orig e heH
        let U₁ : Finset V := Finset.univ.filter fun v : V ↦ vertexCoverWeight H₁ f₁ v < 1
        have hU₁_sub : U₁ ⊆ U := fun x hx ↦ by
          have hxlt := (Finset.mem_filter.mp hx).2
          rw [hvwt₁] at hxlt
          have hnn : 0 ≤ if x ∈ t then δ else 0 := by
            split_ifs
            · exact le_of_lt hδ_pos
            · exact le_rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩
        obtain ⟨x₀, hx₀t, hδ_x₀⟩ := hex_sat
        have hx₀t' : x₀ ∈ t := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀t; exact hx₀t
        have hx₀U : x₀ ∈ U := by
          rcases hx₀t' with rfl | rfl | rfl <;> assumption
        have hx₀nU₁ : x₀ ∉ U₁ := fun hx₀ ↦ by
          have hx₀lt := (Finset.mem_filter.mp hx₀).2
          rw [hvwt₁, ite_eq_left_iff.mpr fun h ↦ (h hx₀t').elim] at hx₀lt
          linarith
        have hlt : U₁.card < k := hk ▸ Finset.card_lt_card ⟨hU₁_sub, fun hs ↦ hx₀nU₁ (hs hx₀U)⟩
        exact ih U₁.card hlt H₁ f₁ rfl rfl hu₁ ⟨hf₁_nn, hf₁_cap⟩ hf₁_supp hS_sub₁ hsub_orig₁
  exact hind (Finset.univ.filter fun v : V ↦ vertexCoverWeight H f v < 1).card
    H f rfl hspan hu hf hf_supp hS_sub hsub_orig

private def satCompletionHypergraph {V : Type*}
    (H' : Hypergraph V) (U : Finset V) : Hypergraph (V ⊕ Fin 4) where
  vertexSet := Set.univ
  edgeSet :=
    ((fun e : Set V ↦ (Sum.inl '' e : Set (V ⊕ Fin 4))) '' E(H')) ∪
    ((fun u : V ↦ ({Sum.inl u, Sum.inr 0, Sum.inr 1} : Set (V ⊕ Fin 4))) '' (U : Set V)) ∪
    ((fun u : V ↦ ({Sum.inl u, Sum.inr 2, Sum.inr 3} : Set (V ⊕ Fin 4))) '' (U : Set V)) ∪
    ((fun k : Fin 4 ↦ ({x : V ⊕ Fin 4 | ∃ j : Fin 4, j ≠ k ∧ x = Sum.inr j})) '' Set.univ)
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := trivial

private noncomputable def satCompletionWeight {V : Type*} [Finite V]
    (H' : Hypergraph V) (f' : Set V → ℝ) (U : Finset V) (e : Set (V ⊕ Fin 4)) : ℝ := by
  classical
  exact if hL : ∃ e₀ : Set V, Sum.inl '' e₀ = e then f' hL.choose
    else if hB0 : ∃ u : V, ({Sum.inl u, Sum.inr 0, Sum.inr 1} : Set (V ⊕ Fin 4)) = e then
      (1 - vertexCoverWeight H' f' hB0.choose) / 2
    else if hB1 : ∃ u : V, ({Sum.inl u, Sum.inr 2, Sum.inr 3} : Set (V ⊕ Fin 4)) = e then
      (1 - vertexCoverWeight H' f' hB1.choose) / 2
    else
      (1 - ∑ u ∈ U, (1 - vertexCoverWeight H' f' u) / 2) / 3

private lemma satCompletion_isUniform {V : Type*} [Finite V]
    {H' : Hypergraph V} (hu : H'.IsUniform 3) (U : Finset V) :
    (satCompletionHypergraph H' U).IsUniform 3 := by
  rintro e (((⟨e₀, he₀, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨k, _, rfl⟩)
  · exact ⟨(hu e₀ he₀).1.image _, by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, (hu e₀ he₀).2]⟩
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  · refine ⟨Set.toFinite _, ?_⟩
    dsimp only
    have heq : {x : V ⊕ Fin 4 | ∃ j : Fin 4, j ≠ k ∧ x = Sum.inr j} =
        Sum.inr '' ((Finset.univ.erase k : Finset (Fin 4)) : Set (Fin 4)) := by
      ext (v | j) <;> simp [eq_comm]
    rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

private lemma satCompletion_isExactFracEdgeCover {V : Type*} [Fintype V]
    {H' : Hypergraph V} (hspan : IsSpanning H') {f' : Set V → ℝ} (hf' : IsFracMatching H' f')
    {U : Finset V} (hU_def : U = Finset.univ.filter fun v : V ↦ vertexCoverWeight H' f' v < 1)
    (hU_card : U.card ≤ 2) :
    IsExactFracEdgeCover (satCompletionHypergraph H' U) (satCompletionWeight H' f' U) := by
  classical
  let Hstar := satCompletionHypergraph H' U
  let fstar := satCompletionWeight H' f' U
  let mkL : Set V → Set (V ⊕ Fin 4) := fun e ↦ Sum.inl '' e
  let mkB0 : V → Set (V ⊕ Fin 4) := fun u ↦ {Sum.inl u, Sum.inr 0, Sum.inr 1}
  let mkB1 : V → Set (V ⊕ Fin 4) := fun u ↦ {Sum.inl u, Sum.inr 2, Sum.inr 3}
  let mkR : Fin 4 → Set (V ⊕ Fin 4) :=
    fun k ↦ {x : V ⊕ Fin 4 | ∃ j : Fin 4, j ≠ k ∧ x = Sum.inr j}
  have hmkL_inj : Function.Injective mkL := Set.image_injective.mpr Sum.inl_injective
  have hmkB0_inj : Function.Injective mkB0 := fun u₁ u₂ h ↦ by
    have hm : (Sum.inl u₁ : V ⊕ Fin 4) ∈ mkB0 u₂ := h ▸ by simp [mkB0]
    simpa [mkB0] using hm
  have hmkB1_inj : Function.Injective mkB1 := fun u₁ u₂ h ↦ by
    have hm : (Sum.inl u₁ : V ⊕ Fin 4) ∈ mkB1 u₂ := h ▸ by simp [mkB1]
    simpa [mkB1] using hm
  have hmkR_inj : Function.Injective mkR := fun k₁ k₂ h ↦ by
    by_contra hne
    have hm : (Sum.inr k₂ : V ⊕ Fin 4) ∈ mkR k₁ := ⟨k₂, Ne.symm hne, rfl⟩
    rw [h] at hm; obtain ⟨j, hjk, hj⟩ := hm
    exact hjk (Sum.inr.inj hj).symm
  have hfstar_L : ∀ e : Set V, fstar (mkL e) = f' e := fun e ↦ by
    have hex : ∃ e₀ : Set V, Sum.inl '' e₀ = mkL e := ⟨e, rfl⟩
    dsimp only [fstar, satCompletionWeight]
    rw [dite_eq_left_of_eq_true (eq_true hex), hmkL_inj hex.choose_spec]
  have hfstar_B0 : ∀ u : V, fstar (mkB0 u) = (1 - vertexCoverWeight H' f' u) / 2 := fun u ↦ by
    have hnL : ¬ ∃ e₀ : Set V, Sum.inl '' e₀ = mkB0 u := by
      rintro ⟨e₀, heq⟩
      have hm : (Sum.inr 0 : V ⊕ Fin 4) ∈ Sum.inl '' e₀ := heq ▸ by simp [mkB0]
      obtain ⟨_, _, h⟩ := hm; cases h
    have hex : ∃ u₀ : V, ({Sum.inl u₀, Sum.inr 0, Sum.inr 1} : Set (V ⊕ Fin 4)) = mkB0 u :=
      ⟨u, rfl⟩
    dsimp only [fstar, satCompletionWeight]
    rw [dite_eq_right_of_eq_false (eq_false hnL), dite_eq_left_of_eq_true (eq_true hex),
      hmkB0_inj hex.choose_spec]
  have hfstar_B1 : ∀ u : V, fstar (mkB1 u) = (1 - vertexCoverWeight H' f' u) / 2 := fun u ↦ by
    have hnL : ¬ ∃ e₀ : Set V, Sum.inl '' e₀ = mkB1 u := by
      rintro ⟨e₀, heq⟩
      have hm : (Sum.inr 2 : V ⊕ Fin 4) ∈ Sum.inl '' e₀ := heq ▸ by simp [mkB1]
      obtain ⟨_, _, h⟩ := hm; cases h
    have hnB0 : ¬ ∃ u₀ : V, ({Sum.inl u₀, Sum.inr 0, Sum.inr 1} : Set (V ⊕ Fin 4)) = mkB1 u := by
      rintro ⟨u₀, heq⟩; have hm : (Sum.inr 0 : V ⊕ Fin 4) ∈ mkB1 u := heq ▸ by simp
      simp [mkB1] at hm
    have hex : ∃ u₀ : V, ({Sum.inl u₀, Sum.inr 2, Sum.inr 3} : Set (V ⊕ Fin 4)) = mkB1 u :=
      ⟨u, rfl⟩
    dsimp only [fstar, satCompletionWeight]
    rw [dite_eq_right_of_eq_false (eq_false hnL), dite_eq_right_of_eq_false (eq_false hnB0),
      dite_eq_left_of_eq_true (eq_true hex), hmkB1_inj hex.choose_spec]
  have hfstar_R : ∀ k : Fin 4,
      fstar (mkR k) = (1 - ∑ u ∈ U, (1 - vertexCoverWeight H' f' u) / 2) / 3 := by
    intro k
    have hnL : ¬ ∃ e₀ : Set V, Sum.inl '' e₀ = mkR k := by
      rintro ⟨e₀, heq⟩
      let j₀ : Fin 4 := if k = 0 then 1 else 0
      have hj₀ : j₀ ≠ k := by
        dsimp [j₀]; split_ifs with hk
        · exact ne_of_ne_of_eq (by decide) hk.symm
        · exact Ne.symm hk
      have hm : (Sum.inr j₀ : V ⊕ Fin 4) ∈ Sum.inl '' e₀ := heq ▸ ⟨j₀, hj₀, rfl⟩
      obtain ⟨_, _, h⟩ := hm; cases h
    have hnB0 : ¬ ∃ u₀ : V, ({Sum.inl u₀, Sum.inr 0, Sum.inr 1} : Set (V ⊕ Fin 4)) = mkR k := by
      rintro ⟨u₀, heq⟩; obtain ⟨j, _, h⟩ := (heq ▸ by simp : (Sum.inl u₀ : V ⊕ Fin 4) ∈ mkR k)
      cases h
    have hnB1 : ¬ ∃ u₀ : V, ({Sum.inl u₀, Sum.inr 2, Sum.inr 3} : Set (V ⊕ Fin 4)) = mkR k := by
      rintro ⟨u₀, heq⟩; obtain ⟨j, _, h⟩ := (heq ▸ by simp : (Sum.inl u₀ : V ⊕ Fin 4) ∈ mkR k)
      cases h
    dsimp only [fstar, satCompletionWeight]
    rw [dite_eq_right_of_eq_false (eq_false hnL), dite_eq_right_of_eq_false (eq_false hnB0),
      dite_eq_right_of_eq_false (eq_false hnB1)]
  let SL := (edgeFinset H').image mkL
  let SB0 := U.image mkB0
  let SB1 := U.image mkB1
  let SR := (Finset.univ : Finset (Fin 4)).image mkR
  have hE_eq : edgeFinset Hstar = SL ∪ SB0 ∪ SB1 ∪ SR := by
    ext e; simp only [Hstar, satCompletionHypergraph, SL, SB0, SB1, SR, mem_edgeFinset,
      Finset.mem_union, Finset.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_image, Set.mem_univ]
    rfl
  have hd_LB0 : Disjoint SL SB0 := Finset.disjoint_left.mpr fun e hL h0 ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp h0
    obtain ⟨_, _, h⟩ := (heq ▸ by simp [mkB0] : (Sum.inr 0 : V ⊕ Fin 4) ∈ mkL e₀); cases h
  have hd_LB1 : Disjoint SL SB1 := Finset.disjoint_left.mpr fun e hL h1 ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := (heq ▸ by simp [mkB1] : (Sum.inr 2 : V ⊕ Fin 4) ∈ mkL e₀); cases h
  have hd_LR : Disjoint SL SR := Finset.disjoint_left.mpr fun e hL hR ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hR
    let j₀ : Fin 4 := if k = 0 then 1 else 0
    have hj₀ : j₀ ≠ k := by
      dsimp [j₀]; split_ifs with hk
      · exact ne_of_ne_of_eq (by decide) hk.symm
      · exact Ne.symm hk
    obtain ⟨_, _, h⟩ := (heq ▸ ⟨j₀, hj₀, rfl⟩ : (Sum.inr j₀ : V ⊕ Fin 4) ∈ mkL e₀); cases h
  have hd_B0B1 : Disjoint SB0 SB1 := Finset.disjoint_left.mpr fun e h0 h1 ↦ by
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨u₁, _, heq⟩ := Finset.mem_image.mp h1
    have hm : (Sum.inr 0 : V ⊕ Fin 4) ∈ mkB1 u₁ := heq ▸ by simp [mkB0]
    simp [mkB1] at hm
  have hd_B0R : Disjoint SB0 SR := Finset.disjoint_left.mpr fun e h0 hR ↦ by
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hR
    obtain ⟨j, _, h⟩ := (heq ▸ by simp [mkB0] : (Sum.inl u₀ : V ⊕ Fin 4) ∈ mkR k); cases h
  have hd_B1R : Disjoint SB1 SR := Finset.disjoint_left.mpr fun e h1 hR ↦ by
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hR
    obtain ⟨j, _, h⟩ := (heq ▸ by simp [mkB1] : (Sum.inl u₀ : V ⊕ Fin 4) ∈ mkR k); cases h
  have hd1 : Disjoint (SL ∪ SB0) SB1 := Finset.disjoint_union_left.mpr ⟨hd_LB1, hd_B0B1⟩
  have hd2 : Disjoint (SL ∪ SB0 ∪ SB1) SR :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_LR, hd_B0R⟩, hd_B1R⟩
  let s : ℝ := ∑ u ∈ U, (1 - vertexCoverWeight H' f' u) / 2
  have hs_bounds : 0 ≤ s ∧ s ≤ 1 := by
    have h1 : ∀ u ∈ U, 0 ≤ (1 - vertexCoverWeight H' f' u) / 2 ∧
        (1 - vertexCoverWeight H' f' u) / 2 ≤ 1 / 2 := fun u huU ↦ by
      have hlt : vertexCoverWeight H' f' u < 1 := by
        rw [hU_def] at huU; exact (Finset.mem_filter.mp huU).2
      have hnn : 0 ≤ vertexCoverWeight H' f' u := by
        rw [vertexCoverWeight_def]
        exact Finset.sum_nonneg fun e he ↦ hf'.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      constructor <;> linarith
    refine ⟨Finset.sum_nonneg fun u huU ↦ (h1 u huU).1, ?_⟩
    calc s ≤ ∑ _ ∈ U, (1 / 2 : ℝ) := Finset.sum_le_sum fun u huU ↦ (h1 u huU).2
      _ = (U.card : ℝ) * (1 / 2) := by simp
      _ ≤ (2 : ℝ) * (1 / 2) := by
        have : (U.card : ℝ) ≤ 2 := Nat.cast_le.mpr hU_card; linarith
      _ = 1 := by norm_num
  have hfstar_nn : ∀ e ∈ E(Hstar), 0 ≤ fstar e := by
    rintro e (((⟨e₀, he₀, rfl⟩ | ⟨u, huU, rfl⟩) | ⟨u, huU, rfl⟩) | ⟨k, _, rfl⟩)
    · rw [hfstar_L]; exact hf'.1 e₀ he₀
    · rw [hfstar_B0]; have hlt : vertexCoverWeight H' f' u < 1 := by
        rw [hU_def] at huU; exact (Finset.mem_filter.mp huU).2
      linarith
    · rw [hfstar_B1]; have hlt : vertexCoverWeight H' f' u < 1 := by
        rw [hU_def] at huU; exact (Finset.mem_filter.mp huU).2
      linarith
    · rw [hfstar_R]; linarith [hs_bounds.2]
  have hfstar_exact : ∀ x ∈ V(Hstar), vertexCoverWeight Hstar fstar x = 1 := by
    rintro (v | j) _
    · rw [vertexCoverWeight_eq_sum_ite, hE_eq, Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_union hd_LB0, Finset.sum_image hmkL_inj.injOn,
        Finset.sum_image hmkB0_inj.injOn, Finset.sum_image hmkB1_inj.injOn,
        Finset.sum_image hmkR_inj.injOn]
      have hL_sum :
          (∑ e ∈ edgeFinset H', if (Sum.inl v : V ⊕ Fin 4) ∈ mkL e then fstar (mkL e) else 0) =
            vertexCoverWeight H' f' v := by
        rw [vertexCoverWeight_eq_sum_ite]
        exact Finset.sum_congr rfl fun e _ ↦ by
          by_cases hve : v ∈ e <;> simp [mkL, hve, hfstar_L]
      have hB0_sum :
          (∑ x ∈ U, if (Sum.inl v : V ⊕ Fin 4) ∈ mkB0 x then fstar (mkB0 x) else 0) =
            if v ∈ U then (1 - vertexCoverWeight H' f' v) / 2 else 0 := by
        have hconv :
            (∑ x ∈ U, if (Sum.inl v : V ⊕ Fin 4) ∈ mkB0 x then fstar (mkB0 x) else 0) =
              ∑ x ∈ U, if x = v then (1 - vertexCoverWeight H' f' x) / 2 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            by_cases hxv : x = v
            · subst hxv; simp [mkB0, hfstar_B0]
            · simp [mkB0, hxv, Ne.symm hxv]
        rw [hconv, Finset.sum_ite_eq']
      have hB1_sum :
          (∑ x ∈ U, if (Sum.inl v : V ⊕ Fin 4) ∈ mkB1 x then fstar (mkB1 x) else 0) =
            if v ∈ U then (1 - vertexCoverWeight H' f' v) / 2 else 0 := by
        have hconv :
            (∑ x ∈ U, if (Sum.inl v : V ⊕ Fin 4) ∈ mkB1 x then fstar (mkB1 x) else 0) =
              ∑ x ∈ U, if x = v then (1 - vertexCoverWeight H' f' x) / 2 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            by_cases hxv : x = v
            · subst hxv; simp [mkB1, hfstar_B1]
            · simp [mkB1, hxv, Ne.symm hxv]
        rw [hconv, Finset.sum_ite_eq']
      have hR_sum :
          (∑ x : Fin 4, if (Sum.inl v : V ⊕ Fin 4) ∈ mkR x then fstar (mkR x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hnot : (Sum.inl v : V ⊕ Fin 4) ∉ mkR x := by rintro ⟨_, _, h⟩; cases h
          simp [hnot]
      have htot :
          (((∑ e ∈ edgeFinset H', if (Sum.inl v : V ⊕ Fin 4) ∈ mkL e then fstar (mkL e) else 0) +
              ∑ x ∈ U, if (Sum.inl v : V ⊕ Fin 4) ∈ mkB0 x then fstar (mkB0 x) else 0) +
            ∑ x ∈ U, if (Sum.inl v : V ⊕ Fin 4) ∈ mkB1 x then fstar (mkB1 x) else 0) +
          (∑ x : Fin 4, if (Sum.inl v : V ⊕ Fin 4) ∈ mkR x then fstar (mkR x) else 0) = 1 := by
        rw [hL_sum, hB0_sum, hB1_sum, hR_sum, add_zero]
        by_cases hvU : v ∈ U
        · simp only [hvU, ↓reduceIte]; linarith
        · simp only [hvU, ↓reduceIte, add_zero]
          have hle1 : vertexCoverWeight H' f' v ≤ 1 := hf'.2 v (hspan ▸ Set.mem_univ v)
          have hnlt : ¬ (vertexCoverWeight H' f' v < 1) := fun hlt ↦
            hvU (hU_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
          linarith
      convert htot
    · rw [vertexCoverWeight_eq_sum_ite, hE_eq, Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_union hd_LB0, Finset.sum_image hmkL_inj.injOn,
        Finset.sum_image hmkB0_inj.injOn, Finset.sum_image hmkB1_inj.injOn,
        Finset.sum_image hmkR_inj.injOn]
      have hL_sum :
          (∑ x ∈ edgeFinset H', if (Sum.inr j : V ⊕ Fin 4) ∈ mkL x then fstar (mkL x) else 0) =
            0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hnot : (Sum.inr j : V ⊕ Fin 4) ∉ mkL x := by rintro ⟨_, _, h⟩; cases h
          simp [hnot]
      have hB0_sum :
          (∑ x ∈ U, if (Sum.inr j : V ⊕ Fin 4) ∈ mkB0 x then fstar (mkB0 x) else 0) =
            if j = 0 ∨ j = 1 then s else 0 := by
        by_cases hj : j = 0 ∨ j = 1
        · simp only [hj, ↓reduceIte, s]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [mkB0, hj, hfstar_B0]
        · simp only [hj, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ by simp [mkB0, hj]
      have hB1_sum :
          (∑ x ∈ U, if (Sum.inr j : V ⊕ Fin 4) ∈ mkB1 x then fstar (mkB1 x) else 0) =
            if j = 2 ∨ j = 3 then s else 0 := by
        by_cases hj : j = 2 ∨ j = 3
        · simp only [hj, ↓reduceIte, s]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [mkB1, hj, hfstar_B1]
        · simp only [hj, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ by simp [mkB1, hj]
      have hR_sum :
          (∑ x : Fin 4, if (Sum.inr j : V ⊕ Fin 4) ∈ mkR x then fstar (mkR x) else 0) = 1 - s := by
        have hconv :
            (∑ x : Fin 4, if (Sum.inr j : V ⊕ Fin 4) ∈ mkR x then fstar (mkR x) else 0) =
              ∑ x : Fin 4, if x ≠ j then (1 - s) / 3 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            by_cases hxj : x = j
            · subst hxj; have hnot : (Sum.inr x : V ⊕ Fin 4) ∉ mkR x := by
                rintro ⟨j', hj'x, h⟩; exact hj'x (Sum.inr.inj h).symm
              simp [hnot]
            · have hmem : (Sum.inr j : V ⊕ Fin 4) ∈ mkR x := ⟨j, Ne.symm hxj, rfl⟩
              simp [hmem, hxj, hfstar_R, s]
        rw [hconv]
        fin_cases j <;> simp [Fin.sum_univ_four] <;> ring
      have htot :
          (((∑ x ∈ edgeFinset H', if (Sum.inr j : V ⊕ Fin 4) ∈ mkL x then fstar (mkL x) else 0) +
              ∑ x ∈ U, if (Sum.inr j : V ⊕ Fin 4) ∈ mkB0 x then fstar (mkB0 x) else 0) +
            ∑ x ∈ U, if (Sum.inr j : V ⊕ Fin 4) ∈ mkB1 x then fstar (mkB1 x) else 0) +
          (∑ x : Fin 4, if (Sum.inr j : V ⊕ Fin 4) ∈ mkR x then fstar (mkR x) else 0) = 1 := by
        rw [hL_sum, hB0_sum, hB1_sum, hR_sum, zero_add]
        fin_cases j <;> simp
      convert htot
  exact ⟨hfstar_nn, hfstar_exact⟩

end PropositionSat

/-! ### Part 2: Main Statements of Proposition 4.1 and Theorem 4.2 -/

namespace Hypergraph

/-- Proposition 4.1 (`\label{pro:SAT}`, `3_cover.tex`, lines 508–528): given a `3`-uniform
hypergraph `H` on `V : Type u` and a fractional matching `f` of `H`, there exists a finite set
`E' ⊆ {e ∈ E(H) | 0 < f e}` of cardinality at most `Nat.card V / 2` covering `saturatedVerts H f`.
-/
theorem IsUniform.exists_saturated_support_cover_card_le_half_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) {f : Set V → ℝ} (hf : IsFracMatching H f) :
    ∃ E' : Finset (Set V),
      (E' : Set (Set V)) ⊆ {e : Set V | e ∈ E(H) ∧ 0 < f e} ∧
      saturatedVerts H f ⊆ ⋃₀ (E' : Set (Set V)) ∧
      E'.card ≤ Nat.card V / 2 := by
  classical
  cases nonempty_fintype V
  let f₀ : Set V → ℝ := fun e ↦ if e ∈ E(H) then f e else 0
  let H₀ : Hypergraph V :=
    { vertexSet := Set.univ
      edgeSet := {e : Set V | e ∈ E(H) ∧ 0 < f e}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ trivial }
  have hE₀_sub : edgeFinset H₀ ⊆ edgeFinset H :=
    fun e he ↦ mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hvwt₀ : ∀ v : V, vertexCoverWeight H₀ f₀ v = vertexCoverWeight H f v := fun v ↦ by
    rw [vertexCoverWeight_eq_sum_ite, vertexCoverWeight_eq_sum_ite, ← Finset.sum_sdiff hE₀_sub]
    have hz : ∑ e ∈ edgeFinset H \ edgeFinset H₀, (if v ∈ e then f e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨heH, henH₀⟩ := Finset.mem_sdiff.mp he
      have heE := mem_edgeFinset.mp heH
      have hle0 : ¬ (0 < f e) := fun hpos ↦ henH₀ (mem_edgeFinset.mpr ⟨heE, hpos⟩)
      have hf0 : f e = 0 := le_antisymm (le_of_not_gt hle0) (hf.1 e heE)
      simp [hf0]
    have heq0 : (∑ e ∈ edgeFinset H₀, if v ∈ e then f₀ e else 0) =
        ∑ e ∈ edgeFinset H₀, if v ∈ e then f e else 0 :=
      Finset.sum_congr rfl fun e he ↦ by simp [f₀, (mem_edgeFinset.mp he).1]
    rw [heq0]; linarith
  have hf₀_match : IsFracMatching H₀ f₀ :=
    ⟨fun e he ↦ by simp [f₀, he.1, le_of_lt he.2],
     fun v _ ↦ by
       rw [hvwt₀]
       by_cases hvV : v ∈ V(H)
       · exact hf.2 v hvV
       · have hemp : (edgeFinset H).filter (fun e ↦ v ∈ e) = ∅ := by
           ext e
           simp only [Finset.mem_filter, mem_edgeFinset, Finset.notMem_empty, iff_false, not_and]
           exact fun heE hve ↦ hvV (H.mem_vertexSet_of_mem_edgeSet heE hve)
         rw [vertexCoverWeight_def, hemp, Finset.sum_empty]; norm_num⟩
  have hS_eq : saturatedVerts H f = saturatedVerts H₀ f₀ := by
    ext v; simp only [mem_saturatedVerts_iff, H₀, Set.mem_univ, true_and, hvwt₀]
    refine ⟨fun h ↦ h.2, fun hsat ↦ ⟨?_, hsat⟩⟩
    by_contra hvV
    have hemp : (edgeFinset H).filter (fun e ↦ v ∈ e) = ∅ := by
      ext e
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.notMem_empty, iff_false, not_and]
      exact fun heE hve ↦ hvV (H.mem_vertexSet_of_mem_edgeSet heE hve)
    rw [vertexCoverWeight_def, hemp, Finset.sum_empty] at hsat; norm_num at hsat
  have hf₀_supp : ∀ e ∉ E(H₀), f₀ e = 0 := fun e he ↦ by
    dsimp only [f₀]; split_ifs with heE
    · exact le_antisymm (le_of_not_gt fun hp ↦ he ⟨heE, hp⟩) (hf.1 e heE)
    · rfl
  obtain ⟨H', f', hsp', hu', hf', _, hS_sub', hsub_orig', hU2⟩ :=
    sat_step1_saturate_triples H₀ H₀ f₀ rfl (fun e he ↦ hu e he.1) hf₀_match
      hf₀_supp (Set.Subset.rfl : saturatedVerts H₀ f₀ ⊆ saturatedVerts H₀ f₀)
      (fun e he ↦ Or.inl he)
  let U : Finset V := Finset.univ.filter fun v : V ↦ vertexCoverWeight H' f' v < 1
  let Hstar := satCompletionHypergraph H' U
  let fstar := satCompletionWeight H' f' U
  have hustar : Hstar.IsUniform 3 := satCompletion_isUniform hu' U
  have hfstar_exact : IsExactFracEdgeCover Hstar fstar :=
    satCompletion_isExactFracEdgeCover hsp' hf' rfl hU2
  have hcovstar : IsEdgeCovering Hstar := fun x hx ↦ by
    have h1 := hfstar_exact.2 x hx; rw [vertexCoverWeight_def] at h1
    by_contra hnot; push Not at hnot
    have hemp : (edgeFinset Hstar).filter (fun e ↦ x ∈ e) = ∅ := by
      ext e
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.notMem_empty, iff_false, not_and]
      exact fun heE hxe ↦ hnot e heE hxe
    rw [hemp, Finset.sum_empty] at h1; linarith
  have hrho_le : edgeCoverNum Hstar ≤ Nat.card (V ⊕ Fin 4) / 2 :=
    IsUniform.edgeCoverNum_le_half_of_exact_of_propCover hprop hustar rfl hcovstar hfstar_exact
  have hcard_sum : Nat.card (V ⊕ Fin 4) / 2 = Nat.card V / 2 + 2 := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin]; omega
  obtain ⟨E'', hE''_cov, hE''_card⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcovstar
  let E''_R := E''.filter fun estar ↦ (estar ∩ Set.range Sum.inr).Nonempty
  let E''_L := E''.filter fun estar ↦ ¬ (estar ∩ Set.range Sum.inr).Nonempty
  have hER_ge2 : 2 ≤ E''_R.card := by
    have hcov_R : (Set.range (Sum.inr : Fin 4 → V ⊕ Fin 4)) ⊆
        (E''_R.biUnion fun estar ↦ (Set.toFinite estar).toFinset : Finset (V ⊕ Fin 4)) := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨estar, hestarE'', hjestar⟩ := hE''_cov.2 (Set.mem_univ (Sum.inr j))
      refine Finset.mem_biUnion.mpr ⟨estar,
        Finset.mem_filter.mpr ⟨hestarE'', ⟨Sum.inr j, hjestar, j, rfl⟩⟩,
        (Set.Finite.mem_toFinset _).mpr hjestar⟩
    let W_fin : Finset (V ⊕ Fin 4) := Finset.univ.image Sum.inr
    have hW_sub : W_fin ⊆ E''_R.biUnion fun estar ↦
        ((Set.toFinite estar).toFinset.filter fun x ↦ ∃ j : Fin 4, x = Sum.inr j) := by
      intro x hxW
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxW
      obtain ⟨estar, hestarE'', hjestar⟩ := hE''_cov.2 (Set.mem_univ (Sum.inr j))
      refine Finset.mem_biUnion.mpr ⟨estar,
        Finset.mem_filter.mpr ⟨hestarE'', ⟨Sum.inr j, hjestar, j, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hjestar, j, rfl⟩⟩
    have hW_card : W_fin.card = 4 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    have h3_each : ∀ estar ∈ E''_R,
        ((Set.toFinite estar).toFinset.filter fun x ↦ ∃ j : Fin 4, x = Sum.inr j).card ≤ 3 := by
      intro estar hestarR
      have hestarE : estar ∈ E(Hstar) := hE''_cov.1 (Finset.mem_filter.mp hestarR).1
      calc ((Set.toFinite estar).toFinset.filter fun x ↦ ∃ j : Fin 4, x = Sum.inr j).card ≤
            (Set.toFinite estar).toFinset.card := Finset.card_filter_le _ _
        _ = estar.ncard := (Set.ncard_eq_toFinset_card estar (Set.toFinite estar)).symm
        _ = 3 := (hustar estar hestarE).2
    have h4_le : 4 ≤ 3 * E''_R.card := by
      calc 4 = W_fin.card := hW_card.symm
        _ ≤ (E''_R.biUnion fun estar ↦
              ((Set.toFinite estar).toFinset.filter fun x ↦ ∃ j : Fin 4, x = Sum.inr j)).card :=
            Finset.card_le_card hW_sub
        _ ≤ ∑ estar ∈ E''_R,
              ((Set.toFinite estar).toFinset.filter fun x ↦ ∃ j : Fin 4, x = Sum.inr j).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ E''_R, 3 := Finset.sum_le_sum h3_each
        _ = 3 * E''_R.card := by simp [mul_comm]
    omega
  have hEL_le : E''_L.card ≤ Nat.card V / 2 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := E'') (p := fun estar ↦ (estar ∩ Set.range Sum.inr).Nonempty)
    dsimp only [E''_R, E''_L] at hER_ge2 ⊢; omega
  let E'_raw : Finset (Set V) := E''_L.image fun estar ↦ Sum.inl ⁻¹' estar
  let E' : Finset (Set V) := E'_raw.filter fun e ↦ e ∈ E(H₀)
  refine ⟨E', fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2, fun v hvS ↦ ?_, ?_⟩
  · have hvS' : v ∈ saturatedVerts H' f' := hS_sub' (hS_eq ▸ hvS)
    obtain ⟨estar, hestarE'', hvestar⟩ := hE''_cov.2 (Set.mem_univ (Sum.inl v))
    have hestarE : estar ∈ E(Hstar) := hE''_cov.1 hestarE''
    rcases hestarE with ((⟨e₀, he₀E', rfl⟩ | ⟨u, huU, rfl⟩) | ⟨u, huU, rfl⟩) | ⟨k, _, rfl⟩
    · have hestarEL : (Sum.inl '' e₀ : Set (V ⊕ Fin 4)) ∈ E''_L := by
        refine Finset.mem_filter.mpr ⟨hestarE'', ?_⟩
        rintro ⟨_, ⟨w, hwe₀, rfl⟩, j, h⟩; cases h
      have hve₀ : v ∈ e₀ := Sum.inl_injective.mem_set_image.mp hvestar
      have hpre : Sum.inl ⁻¹' ((Sum.inl '' e₀ : Set (V ⊕ Fin 4))) = e₀ :=
        Set.preimage_image_eq e₀ Sum.inl_injective
      have he₀_orig : e₀ ∈ E(H₀) := by
        rcases hsub_orig' e₀ he₀E' with h0 | hdisj
        · exact h0
        · exact (Set.disjoint_left.mp hdisj hve₀ (hS_eq ▸ hvS)).elim
      refine Set.mem_sUnion.mpr ⟨e₀, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, he₀_orig⟩),
        hve₀⟩
      exact Finset.mem_image.mpr ⟨Sum.inl '' e₀, hestarEL, hpre⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
        or_false] at hvestar
      subst hvestar
      have hlt : vertexCoverWeight H' f' v < 1 := (Finset.mem_filter.mp huU).2
      have hsat : vertexCoverWeight H' f' v = 1 := hvS'.2
      linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
        or_false] at hvestar
      subst hvestar
      have hlt : vertexCoverWeight H' f' v < 1 := (Finset.mem_filter.mp huU).2
      have hsat : vertexCoverWeight H' f' v = 1 := hvS'.2
      linarith
    · obtain ⟨_, _, h⟩ := hvestar; cases h
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hEL_le)

/-- Theorem 4.2 (`\label{thm:GSH}`, `3_cover.tex`, lines 530–534): assuming Proposition 3.1
holds in universe `u`, every `3`-uniform hypergraph `H` on `V : Type u` equipped with a vertex
preference system `pref` admits a stable set of edges `S ⊆ E(H)` of cardinality at most
`Nat.card V / 2`. -/
theorem IsUniform.exists_isStableEdgeSet_card_le_half_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}) :
    ∃ S : Finset (Set V), IsStableEdgeSet H pref (S : Set (Set V)) ∧ S.card ≤ Nat.card V / 2 := by
  classical
  have hne : H.HasNonemptyEdges := fun e he ↦
    (Set.ncard_pos (hu e he).1).mp (by have := (hu e he).2; omega)
  obtain ⟨f, hf_nn, hf_supp, hf_cap, hf_dom⟩ := exists_stable_fractionalMatching H hne pref
  have hsum_conv : ∀ (P : Set V → Prop) [DecidablePred P],
      (∑ᶠ e ∈ {e : Set V | e ∈ E(H) ∧ P e}, f e) = ∑ e ∈ (edgeFinset H).filter P, f e := by
    intro P _
    have hsub : Function.support ({e : Set V | e ∈ E(H) ∧ P e}.indicator f) ⊆
        ((edgeFinset H).filter P : Set (Set V)) := by
      intro e he
      rw [Function.mem_support, Set.indicator_apply_ne_zero] at he
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he.1.1, he.1.2⟩)
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨heE, hPe⟩ := Finset.mem_filter.mp he
    exact Set.indicator_of_mem (Set.mem_ofPred.mpr ⟨mem_edgeFinset.mp heE, hPe⟩) f
  have hf_match : IsFracMatching H f := by
    refine ⟨fun e _ ↦ hf_nn e, fun v hvV ↦ ?_⟩
    rw [vertexCoverWeight_def, ← hsum_conv (fun e ↦ v ∈ e)]
    have hset : {e : Set V | e ∈ E(H) ∧ v ∈ e} = H.incEdges v := by
      ext e; exact H.mem_incEdges_iff.symm
    rw [hset]; exact hf_cap v hvV
  obtain ⟨S, hS_supp, hS_cov, hS_card⟩ :=
    IsUniform.exists_saturated_support_cover_card_le_half_of_propCover hprop hu hf_match
  refine ⟨S, ⟨fun e he ↦ (hS_supp he).1, fun e heE ↦ ?_⟩, hS_card⟩
  obtain ⟨v, hve, hdom_fin⟩ := hf_dom e heE
  have hdom : FracMatchingDominatesAt H pref f e heE v hve := by
    rw [fracMatchingDominatesAt_def]
    have hset : {e' : Set V | ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
        (pref v).le ⟨e, heE, hve⟩ ⟨e', he', hv'⟩} =
        {e' : Set V | e' ∈ E(H) ∧ ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
          (pref v).le ⟨e, heE, hve⟩ ⟨e', he', hv'⟩} := by
      ext e'; exact ⟨fun ⟨he', hv', hle⟩ ↦ ⟨he', he', hv', hle⟩,
        fun ⟨_, he', hv', hle⟩ ↦ ⟨he', hv', hle⟩⟩
    have hconv := hsum_conv (fun e' ↦ ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
      (pref v).le ⟨e, heE, hve⟩ ⟨e', he', hv'⟩)
    rw [← hset] at hconv
    convert hconv.symm.trans hdom_fin
  have hvsat : v ∈ saturatedVerts H f :=
    FracMatchingDominatesAt.mem_saturatedVerts hf_match hdom
  obtain ⟨e', he'S, hve'⟩ := Set.mem_sUnion.mp (hS_cov hvsat)
  obtain ⟨he'E, hfe'_pos⟩ := hS_supp he'S
  exact ⟨v, hve, e', he'E, hve', he'S,
    FracMatchingDominatesAt.le_of_pos hf_match hdom he'E hve' hfe'_pos⟩

/-- Real-valued form of Theorem 4.2. -/
theorem IsUniform.exists_isStableEdgeSet_card_le_half_real_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}) :
    ∃ S : Finset (Set V), IsStableEdgeSet H pref (S : Set (Set V)) ∧
      (S.card : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  obtain ⟨S, hstab, hcard⟩ :=
    IsUniform.exists_isStableEdgeSet_card_le_half_of_propCover hprop hu pref
  have h2 : ((2 * S.card : ℕ) : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at h2; exact ⟨S, hstab, by linarith⟩

end Hypergraph

end Papers.arxiv_2606_16921
