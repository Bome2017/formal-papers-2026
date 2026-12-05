module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Blowup
public import Papers.arxiv_2606_22828.Preliminaries

import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteSupersaturation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Blowups, Induced Removal, $C_{10}^4$ Zero-Density Configurations, and $6$-Vertex Types

This module formalizes the remaining preliminary tools of Section 2 and the shared six-vertex type
classification of Section 3.1 from Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`):

1. **Hypergraph $t$-blowups and bounded-fiber homomorphisms**: bounded-fiber embedding
   characterizations `embeds_uniformBlowup_of_isHom_card_fiber_le`, `embeds_uniformBlowup_iff`,
   and Lemma 2.1(ii) (`\label{LEM:blowup_lemma}`: `exists_free_subhypergraph_of_blowup_free`) on
   the canonical `TauCeti.UniformHypergraph.uniformBlowup` carrier (part (i) is supplied directly
   by `TauCeti.UniformHypergraph.singleTuranDensity_uniformBlowup`).
2. **Induced subset counts and family induced removal**: `indCount` and Lemma 2.2
   (`\label{LEM:removal_lemma}`: `induced_removal_family` and `induced_removal_fin_set`).
3. **Cycle blowup embeddings**: Lemma 2.5 (`\label{LEM:cycle-blowup-embeddings}`:
   `tightCycle_embeds_blowup_tightCycle_ten` and
   `tightCycleMinus_embeds_blowup_tightCycleMinus_six`).
4. **Zero-density configurations for $C_{10}^4$**: `configJ50`, `configJ6`, and Lemma 2.6
   (`\label{LEM:C10-zero-density-configs}`: `exists_hom_tightCycle_ten_configJ50`,
   `exists_hom_tightCycle_ten_configJ6`, `injHomCount_configJ_le_of_tightCycle_ten_free`,
   `card_powersetCard_six_embeds_configJ_le`, and `indCount_le_of_embeds_configJ`).
5. **Six-vertex $4$-graph types $Q_0, \dots, Q_5$**: `sixGraphQ` and Fact 3.1
   (`\label{FACT:six-vertex-odd-bipartite-types}`: explicit `oddBipartite` realizations,
   `isCompleteOddBipartite_iff_isIso_sixGraphQ`,
   `induceSubtype_isIso_sixGraphQ_of_isCompleteOddBipartite`,
   `not_isCompleteOddBipartite_sixGraphQ_four`, and
   `not_isCompleteOddBipartite_sixGraphQ_five`).

## Main declarations

- `Papers.arxiv_2606_22828.embeds_uniformBlowup_of_isHom_card_fiber_le`,
  `embeds_uniformBlowup_iff`, `exists_free_subhypergraph_of_blowup_free`
- `Papers.arxiv_2606_22828.indCount`, `induced_removal_family`, `induced_removal_fin_set`
- `Papers.arxiv_2606_22828.tightCycle_embeds_blowup_tightCycle_ten`,
  `tightCycleMinus_embeds_blowup_tightCycleMinus_six`
- `Papers.arxiv_2606_22828.configJ50`, `configJ6`, `exists_hom_tightCycle_ten_configJ50`,
  `exists_hom_tightCycle_ten_configJ6`, `injHomCount_le_of_isHom_free`,
  `injHomCount_configJ_le_of_tightCycle_ten_free`, `card_powersetCard_six_embeds_configJ_le`,
  `indCount_le_of_embeds_configJ`
- `Papers.arxiv_2606_22828.sixGraphQ`, `sixGraphQ_zero_eq_oddBipartite`,
  `sixGraphQ_one_eq_oddBipartite`, `sixGraphQ_two_eq_oddBipartite`,
  `sixGraphQ_three_eq_oddBipartite`, `isCompleteOddBipartite_induceSubtype`,
  `isCompleteOddBipartite_iff_isIso_sixGraphQ`,
  `induceSubtype_isIso_sixGraphQ_of_isCompleteOddBipartite`,
  `not_isCompleteOddBipartite_sixGraphQ_four`, `not_isCompleteOddBipartite_sixGraphQ_five`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{SEC:Preliminaries}` (L511, L533): `TauCeti.UniformHypergraph.uniformBlowup`,
  `embeds_uniformBlowup_of_isHom_card_fiber_le`, `embeds_uniformBlowup_iff`, `indCount`.
- `\label{LEM:blowup_lemma}`: `TauCeti.UniformHypergraph.singleTuranDensity_uniformBlowup`
  (part (i)), `exists_free_subhypergraph_of_blowup_free` (part (ii)).
- `\label{LEM:removal_lemma}`: `induced_removal_family`, `induced_removal_fin_set`.
- `\label{LEM:cycle-blowup-embeddings}`: `tightCycle_embeds_blowup_tightCycle_ten` (part (i)),
  `tightCycleMinus_embeds_blowup_tightCycleMinus_six` (part (ii)).
- `\label{LEM:C10-zero-density-configs}` (L612–658): `configJ50`, `configJ6`,
  `exists_hom_tightCycle_ten_configJ50`, `exists_hom_tightCycle_ten_configJ6`,
  `injHomCount_le_of_isHom_free`, `injHomCount_configJ_le_of_tightCycle_ten_free`,
  `card_powersetCard_six_embeds_configJ_le`, `indCount_le_of_embeds_configJ`.
- `\label{FACT:six-vertex-odd-bipartite-types}` (L683–707): `sixGraphQ`,
  `sixGraphQ_zero_eq_oddBipartite`, `sixGraphQ_one_eq_oddBipartite`,
  `sixGraphQ_two_eq_oddBipartite`, `sixGraphQ_three_eq_oddBipartite`,
  `isCompleteOddBipartite_induceSubtype`, `isCompleteOddBipartite_iff_isIso_sixGraphQ`,
  `induceSubtype_isIso_sixGraphQ_of_isCompleteOddBipartite`,
  `not_isCompleteOddBipartite_sixGraphQ_four`, `not_isCompleteOddBipartite_sixGraphQ_five`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped symmDiff

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Hypergraph $t$-blowup and bounded-fiber homomorphisms -/

/-- If `φ : U → W` is a homomorphism from `F` to `G` with every fiber having size at most `t`, then
`F` embeds into the canonical $t$-blowup `G.uniformBlowup t`. -/
theorem embeds_uniformBlowup_of_isHom_card_fiber_le {r : ℕ} {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq W] {F : UniformHypergraph r U} {G : UniformHypergraph r W} {φ : U → W} {t : ℕ}
    (hφ : F.IsHom G φ) (hfiber : ∀ y : W, #(univ.filter fun u : U ↦ φ u = y) ≤ t) :
    F.Embeds (G.uniformBlowup t) := by
  classical
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let S (u : U) : Finset U := univ.filter fun u' : U ↦ φ u' = φ u ∧ eU u' < eU u
  have hlt_S : ∀ {u₁ u₂ : U}, φ u₁ = φ u₂ → eU u₁ < eU u₂ → #(S u₁) < #(S u₂) := by
    intro u₁ u₂ hφ12 h12
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u' hu' ↦ ?_, fun hEq ↦ ?_⟩)
    · rcases (mem_filter.mp hu').2 with ⟨hφ', hlt'⟩
      exact mem_filter.mpr ⟨mem_univ _, hφ'.trans hφ12, hlt'.trans h12⟩
    · have hm : u₁ ∈ S u₁ := by rw [hEq]; exact mem_filter.mpr ⟨mem_univ _, hφ12, h12⟩
      exact lt_irrefl (eU u₁) (mem_filter.mp hm).2.2
  have hidx_lt : ∀ u : U, #(S u) < t := fun u ↦ by
    have hssub : S u ⊂ univ.filter fun u' : U ↦ φ u' = φ u :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨fun u' hu' ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu').2.1⟩, fun hEq ↦ by
          have hm : u ∈ S u := by rw [hEq]; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
          exact lt_irrefl (eU u) (mem_filter.mp hm).2.2⟩
    exact (card_lt_card hssub).trans_le (hfiber (φ u))
  let ψ : U → W × Fin t := fun u ↦ (φ u, ⟨#(S u), hidx_lt u⟩)
  have hψ_inj : Function.Injective ψ := fun u₁ u₂ hEq ↦ by
    have hφ12 : φ u₁ = φ u₂ := (Prod.mk.inj hEq).1
    have hidx : #(S u₁) = #(S u₂) := Fin.mk.inj (Prod.mk.inj hEq).2
    by_contra hne
    rcases lt_or_gt_of_ne (eU.injective.ne hne) with h12 | h21
    · exact (hlt_S hφ12 h12).ne hidx
    · exact (hlt_S hφ12.symm h21).ne hidx.symm
  refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψ_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [mem_edges_uniformBlowup_iff, card_image_of_injective e hψ_inj, image_image]
  exact ⟨F.edge_card e he, hφ.image_mem he⟩

/-- Characterization of embeddings into a $t$-blowup: `F.Embeds (G.uniformBlowup t)` holds if and
only if `F` admits a homomorphism to `G` with all preimage fibers of size at most `t`. -/
theorem embeds_uniformBlowup_iff {r : ℕ} {U W : Type*} [Fintype U] [Fintype W] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r W} {t : ℕ} :
    F.Embeds (G.uniformBlowup t) ↔
      ∃ φ : U → W, F.IsHom G φ ∧ ∀ y : W, #(univ.filter fun u : U ↦ φ u = y) ≤ t := by
  refine ⟨fun hemb ↦ ?_, fun ⟨φ, hφ, hfib⟩ ↦ embeds_uniformBlowup_of_isHom_card_fiber_le hφ hfib⟩
  rcases embeds_iff.mp hemb with ⟨ψ, hψ⟩
  rcases isEmbed_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  refine ⟨Prod.fst ∘ ψ, isHom_iff.mpr fun e he ↦ ?_, fun y ↦ ?_⟩
  · have hm := (mem_edges_uniformBlowup_iff.mp (hψ_hom.image_mem he)).2
    rwa [image_image] at hm
  · have hinj : Set.InjOn (fun u : U ↦ (ψ u).2)
        ((univ.filter fun u : U ↦ (Prod.fst ∘ ψ) u = y : Finset U) : Set U) :=
      fun u₁ hu₁ u₂ hu₂ h2 ↦ hψ_inj (Prod.ext
        ((mem_filter.mp (mem_coe.mp hu₁)).2.trans (mem_filter.mp (mem_coe.mp hu₂)).2.symm) h2)
    exact (card_le_card_of_injOn (fun u : U ↦ (ψ u).2)
      (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj).trans_eq (by simp)

/-! ### 2. Lemma 2.1(ii): Blowup-free hypergraph removal -/

private lemma card_not_injective_maps_le (B V : Type*) [Fintype B] [Fintype V] [DecidableEq B]
    [DecidableEq V] :
    #(univ.filter fun ψ : B → V ↦ ¬ Function.Injective ψ) ≤
      (Fintype.card B) ^ 2 * (Fintype.card V) ^ (Fintype.card B - 1) := by
  let Pairs : Finset (B × B) := univ.filter fun p ↦ p.1 ≠ p.2
  let Sp (p : B × B) : Finset (B → V) := univ.filter fun ψ ↦ ψ p.1 = ψ p.2
  have hsub : (univ.filter fun ψ : B → V ↦ ¬ Function.Injective ψ) ⊆ Pairs.biUnion Sp := by
    intro ψ hψ
    have hni : ¬ Function.Injective ψ := (mem_filter.mp hψ).2
    rw [Function.Injective] at hni; push Not at hni
    rcases hni with ⟨w₁, w₂, heq, hne⟩
    exact mem_biUnion.mpr ⟨(w₁, w₂), mem_filter.mpr ⟨mem_univ _, hne⟩,
      mem_filter.mpr ⟨mem_univ _, heq⟩⟩
  have hSp : ∀ p ∈ Pairs, #(Sp p) ≤ (Fintype.card V) ^ (Fintype.card B - 1) := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
    let rest (ψ : B → V) : {w : B // w ≠ p.2} → V := fun w ↦ ψ w.1
    have hinj : Set.InjOn rest (Sp p) := fun ψ₁ hψ₁ ψ₂ hψ₂ h ↦ funext fun w ↦
      if hw : w = p.2 then by
        rw [hw, ← (mem_filter.mp (mem_coe.mp hψ₁)).2, ← (mem_filter.mp (mem_coe.mp hψ₂)).2]
        exact congrFun h ⟨p.1, hne⟩
      else congrFun h ⟨w, hw⟩
    exact (card_le_card_of_injOn rest (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj).trans_eq
      (by simp [Fintype.card_pi])
  have hPairs : #Pairs ≤ (Fintype.card B) ^ 2 :=
    (card_le_card (subset_univ _)).trans_eq (by simp [sq])
  calc #(univ.filter fun ψ : B → V ↦ ¬ Function.Injective ψ)
      ≤ ∑ p ∈ Pairs, #(Sp p) := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, (Fintype.card V) ^ (Fintype.card B - 1) := sum_le_sum hSp
    _ = #Pairs * (Fintype.card V) ^ (Fintype.card B - 1) := by simp
    _ ≤ (Fintype.card B) ^ 2 * (Fintype.card V) ^ (Fintype.card B - 1) :=
        Nat.mul_le_mul_right _ hPairs

/-- **Lemma 2.1(ii)**: for every fixed $r$-uniform hypergraph `F`,
`t ≥ 1`, and `η > 0`, there exists `N₀` such that every `(F.uniformBlowup t)`-free $r$-uniform
hypergraph `H` on `|V| ≥ N₀` vertices can be made `F`-free by deleting at most `η * |V| ^ r` edges.
-/
theorem exists_free_subhypergraph_of_blowup_free.{u, w} {r : ℕ} {U : Type w}
    [Fintype U] [DecidableEq U] (F : UniformHypergraph r U) {t : ℕ} (ht : 1 ≤ t)
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
      N₀ ≤ Fintype.card V → ¬ (F.uniformBlowup t).Embeds H →
      ∃ H' : UniformHypergraph r V,
        H'.edges ⊆ H.edges ∧ ¬ F.Embeds H' ∧
        (#(H.edges \ H'.edges) : ℝ) ≤ η * (Fintype.card V : ℝ) ^ r := by
  rcases F.edges.eq_empty_or_nonempty with hF_emp | hF_ne
  · refine ⟨Fintype.card U * t, fun {V} _ _ H hV hfree ↦ ?_⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa [Fintype.card_prod, Fintype.card_fin] using hV :
        Fintype.card (U × Fin t) ≤ Fintype.card V)
    refine absurd (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨f.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      hfree
    have himg := (mem_edges_uniformBlowup_iff.mp he).2
    rw [hF_emp] at himg; exact absurd himg (notMem_empty _)
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨Fintype.card U * t, fun {V} _ _ H hV hfree ↦ ?_⟩
      rcases hF_ne with ⟨e₀, he₀⟩
      have hemp_F : (∅ : Finset U) ∈ F.edges := card_eq_zero.mp (F.edge_card e₀ he₀) ▸ he₀
      have hemp_not_H : (∅ : Finset V) ∉ H.edges := fun hemp_H ↦ by
        obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
          (by simpa [Fintype.card_prod, Fintype.card_fin] using hV :
            Fintype.card (U × Fin t) ≤ Fintype.card V)
        refine hfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨f.injective,
          isHom_iff.mpr fun e he ↦ ?_⟩⟩)
        simpa [card_eq_zero.mp (mem_edges_uniformBlowup_iff.mp he).1] using hemp_H
      refine ⟨H, Subset.rfl, fun hemb ↦ ?_, by simpa using hη.le⟩
      rcases embeds_iff.mp hemb with ⟨g, hg⟩
      exact hemp_not_H (by simpa using (isEmbed_iff.mp hg).2.image_mem hemp_F)
    · obtain ⟨δ₀, hδ₀, hrem⟩ := hypergraph_removal.{u, w} hr F hF_ne hη
      set k : ℕ := Fintype.card U
      have hk_pos : 1 ≤ k := by
        rcases hF_ne with ⟨e₀, he₀⟩
        rcases card_pos.mp (hr.trans_eq (F.edge_card e₀ he₀).symm) with ⟨u₀, _⟩
        have : Nonempty U := ⟨u₀⟩
        exact Fintype.card_pos
      have hkt_pos : 1 ≤ k * t := Nat.mul_pos hk_pos ht
      have hδpow_pos : 0 < δ₀ ^ (t ^ k) := pow_pos hδ₀ _
      let N₀ : ℕ := max 1 (⌈((k * t : ℕ) : ℝ) ^ 2 / δ₀ ^ (t ^ k)⌉₊ + 1)
      refine ⟨N₀, fun {V} _ _ H hV hfree ↦ ?_⟩
      have hinj_le : (F.injHomCount H : ℝ) ≤ δ₀ * (Fintype.card V : ℝ) ^ k := by
        by_contra hcount_gt; push Not at hcount_gt
        set n : ℕ := Fintype.card V
        have hn_pos : 1 ≤ n := (le_max_left 1 _).trans hV
        let eU : U ≃ Fin k := Fintype.equivFin U
        let J : Finset (Fin k → V) :=
          univ.filter fun u ↦ Function.Injective u ∧ F.IsHom H (u ∘ eU)
        have hJ_card : #J = F.injHomCount H := by
          rw [injHomCount_def]
          exact card_bij (fun u hu ↦ ⟨u ∘ eU, (mem_filter.mp hu).2.1.comp eU.injective⟩)
            (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩)
            (fun _ _ _ _ hEq ↦ funext fun i ↦
              by simpa using congrArg (fun f : U ↪ V ↦ f (eU.symm i)) hEq)
            (fun f hf ↦ ⟨f ∘ eU.symm, mem_filter.mpr ⟨mem_univ _,
              f.injective.comp eU.symm.injective, by
                have hfeq : (f ∘ eU.symm) ∘ eU = f := funext fun x ↦ by simp
                rw [hfeq]; exact (mem_filter.mp hf).2⟩,
              DFunLike.ext _ _ fun x ↦ by simp⟩)
        let B := Σ _ : Fin k, Fin t
        let tfun : Fin k → ℕ := fun _ ↦ t
        let BlowupHom : Finset (B → V) :=
          univ.filter fun ψ : B → V ↦ ∀ g : (i : Fin k) → Fin (tfun i), (fun i ↦ ψ ⟨i, g i⟩) ∈ J
        have hblow := Finset.card_blowup_hom_ge k tfun (fun _ ↦ ht) J
        change (#J : ℝ) ^ (∏ i : Fin k, tfun i) * (n : ℝ) ^ (∑ i : Fin k, tfun i) ≤
          (#BlowupHom : ℝ) * (n : ℝ) ^ (k * ∏ i : Fin k, tfun i) at hblow
        simp only [tfun, prod_const, card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at hblow
        have hsub_noninj : BlowupHom ⊆ univ.filter fun ψ : B → V ↦ ¬ Function.Injective ψ := by
          intro ψ hψ
          refine mem_filter.mpr ⟨mem_univ _, fun hψ_inj ↦ hfree ?_⟩
          let emb : U × Fin t → V := fun p ↦ ψ ⟨eU p.1, p.2⟩
          have hemb_inj : Function.Injective emb := fun p₁ p₂ hEq ↦ by
            have hsig := Sigma.mk.inj_iff.mp (hψ_inj hEq)
            exact Prod.ext (eU.injective hsig.1) (eq_of_heq hsig.2)
          refine embeds_iff.mpr ⟨emb, isEmbed_iff.mpr ⟨hemb_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
          rcases mem_edges_uniformBlowup_iff.mp he with ⟨he_card, hf_mem⟩
          have hinj_fst : Set.InjOn Prod.fst (e : Set (U × Fin t)) :=
            Finset.injOn_of_card_image_eq ((F.edge_card _ hf_mem).trans he_card.symm)
          let g : Fin k → Fin t := fun i ↦
            if h : (e.filter fun p ↦ p.1 = eU.symm i).Nonempty then h.choose.2 else ⟨0, ht⟩
          have hg_eq : ∀ p ∈ e, g (eU p.1) = p.2 := fun p hp ↦ by
            have hne : (e.filter fun q ↦ q.1 = eU.symm (eU p.1)).Nonempty :=
              ⟨p, mem_filter.mpr ⟨hp, (eU.symm_apply_apply p.1).symm⟩⟩
            have hch := mem_filter.mp hne.choose_spec
            have hqp : hne.choose = p :=
              hinj_fst hch.1 hp (hch.2.trans (eU.symm_apply_apply p.1))
            simp only [g, hne, ↓reduceDIte, hqp]
          have hhom_u : F.IsHom H ((fun i ↦ ψ ⟨i, g i⟩) ∘ eU) :=
            (mem_filter.mp ((mem_filter.mp hψ).2 g)).2.2
          have himg_mem := hhom_u.image_mem hf_mem
          rw [image_image] at himg_mem
          have himg_eq : e.image (((fun i ↦ ψ ⟨i, g i⟩) ∘ eU) ∘ Prod.fst) = e.image emb :=
            image_congr fun p hp ↦ congrArg (fun j ↦ ψ ⟨eU p.1, j⟩) (hg_eq p hp)
          rwa [← himg_eq]
        have hBlow_le : #BlowupHom ≤ (k * t) ^ 2 * n ^ (k * t - 1) :=
          (card_le_card hsub_noninj).trans
            (by simpa [B, n] using card_not_injective_maps_le B V)
        have hJ_gt : (δ₀ * (n : ℝ) ^ k) ^ (t ^ k) < (#J : ℝ) ^ (t ^ k) :=
          pow_lt_pow_left₀ (by rw [hJ_card]; exact hcount_gt) (by positivity)
            (Nat.pow_pos ht).ne'
        rw [mul_pow, ← pow_mul] at hJ_gt
        have hlhs_lt : δ₀ ^ (t ^ k) * (n : ℝ) ^ (k * t ^ k) * (n : ℝ) ^ (k * t) <
            ((k * t : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (k * t - 1) * (n : ℝ) ^ (k * t ^ k) :=
          (mul_lt_mul_of_pos_right hJ_gt (pow_pos (Nat.cast_pos.mpr hn_pos) _)).trans_le
            (hblow.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hBlow_le) (by positivity)))
        have hcancel1 : δ₀ ^ (t ^ k) * (n : ℝ) ^ (k * t) <
            ((k * t : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (k * t - 1) := by
          rw [show δ₀ ^ (t ^ k) * (n : ℝ) ^ (k * t ^ k) * (n : ℝ) ^ (k * t) =
            (δ₀ ^ (t ^ k) * (n : ℝ) ^ (k * t)) * (n : ℝ) ^ (k * t ^ k) by ring] at hlhs_lt
          exact lt_of_mul_lt_mul_right hlhs_lt (by positivity)
        have hpow_split : (n : ℝ) ^ (k * t) = (n : ℝ) * (n : ℝ) ^ (k * t - 1) := by
          conv_lhs => rw [show k * t = (k * t - 1) + 1 by omega]
          rw [pow_succ']
        rw [hpow_split, ← mul_assoc] at hcancel1
        have hcancel2 : δ₀ ^ (t ^ k) * (n : ℝ) < ((k * t : ℕ) : ℝ) ^ 2 :=
          lt_of_mul_lt_mul_right hcancel1 (by positivity)
        have hn_gt : ((k * t : ℕ) : ℝ) ^ 2 / δ₀ ^ (t ^ k) < (n : ℝ) :=
          (Nat.le_ceil _).trans_lt (by exact_mod_cast (le_max_right 1 _).trans hV)
        have hge := (div_lt_iff₀ hδpow_pos).mp hn_gt
        linarith
      obtain ⟨H', hsub, hdel, hfree'⟩ := hrem H hinj_le
      exact ⟨H', hsub, hfree', hdel⟩

/-! ### 3. Induced subset counts `indCount` and Lemma 2.2 (induced removal) -/

/-- Number $\mathrm{ind}(F, H)$ of vertex subsets `S ⊆ V` of size `Fintype.card U` whose induced
subhypergraph `H.induceSubtype S` is isomorphic to `F`. -/
noncomputable def indCount {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) : ℕ := by
  classical
  exact #(((univ : Finset V).powersetCard (Fintype.card U)).filter fun S ↦
    (H.induceSubtype S).IsIso F)

/-- Definitional unfolding of `indCount F H`. -/
lemma indCount_def {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [DecidablePred fun S : Finset V ↦ (H.induceSubtype S).IsIso F] :
    indCount F H =
      #(((univ : Finset V).powersetCard (Fintype.card U)).filter fun S ↦
        (H.induceSubtype S).IsIso F) := by
  dsimp only [indCount]; congr 1; ext S; simp

/-- `indCount F H = 0` iff no `|U|`-element subset `S ⊆ V` satisfies `(H.induceSubtype S).IsIso F`.
-/
@[simp, grind =]
lemma indCount_eq_zero_iff {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    indCount F H = 0 ↔
      ∀ S : Finset V, #S = Fintype.card U → ¬ (H.induceSubtype S).IsIso F := by
  classical
  rw [indCount_def, card_eq_zero, filter_eq_empty_iff]
  simp [mem_powersetCard]

/-- `indCount F H = 0` iff no vertex subset `S ⊆ V` of any size induces a copy of `F`. -/
lemma indCount_eq_zero_iff_forall {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    indCount F H = 0 ↔ ∀ S : Finset V, ¬ (H.induceSubtype S).IsIso F := by
  rw [indCount_eq_zero_iff]
  refine ⟨fun h S hiso ↦ ?_, fun h S _ ↦ h S⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact h S (by simpa [Fintype.card_coe] using Fintype.card_congr φ.toEquiv) hiso

/-- `indCount F H` never exceeds `(Fintype.card V).choose (Fintype.card U)`. -/
lemma indCount_le_choose {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    indCount F H ≤ (Fintype.card V).choose (Fintype.card U) := by
  classical
  rw [indCount_def]
  simpa only [card_powersetCard, card_univ] using
    card_filter_le ((univ : Finset V).powersetCard (Fintype.card U))
      (fun S ↦ (H.induceSubtype S).IsIso F)

/-- Isomorphic pattern hypergraphs have identical `indCount` in every host `H`. -/
theorem indCount_congr_left {r : ℕ} {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂]
    [Fintype V] [DecidableEq V] {F₁ : UniformHypergraph r U₁} {F₂ : UniformHypergraph r U₂}
    (hF : F₁.IsIso F₂) (H : UniformHypergraph r V) :
    indCount F₁ H = indCount F₂ H := by
  classical
  rcases isIso_iff.mp hF with ⟨φ⟩
  rw [indCount_def, indCount_def, Fintype.card_congr φ.toEquiv]
  congr 1; ext S
  simp only [mem_filter, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h ↦ h.trans hF, fun h ↦ h.trans hF.symm⟩

/-- Isomorphic host hypergraphs have identical `indCount` of every pattern `F`. -/
theorem indCount_congr_right {r : ℕ} {U V₁ V₂ : Type*} [Fintype U] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (F : UniformHypergraph r U)
    {H₁ : UniformHypergraph r V₁} {H₂ : UniformHypergraph r V₂} (hH : H₁.IsIso H₂) :
    indCount F H₁ = indCount F H₂ := by
  classical
  rcases isIso_iff.mp hH with ⟨φ⟩
  rw [indCount_def, indCount_def]
  refine card_bij (fun S _ ↦ S.map φ.toEquiv.toEmbedding) (fun S hS ↦ ?_)
    (fun _ _ _ _ hEq ↦ (Finset.mapEmbedding φ.toEquiv.toEmbedding).injective hEq)
    (fun T hT ↦ ?_)
  · rcases mem_filter.mp hS with ⟨hSc, hiso⟩
    have hmap := induceSubtype_mapEquiv_isIso H₁ S φ.toEquiv
    rw [φ.mapEquiv_eq] at hmap
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_map, (mem_powersetCard.mp hSc).2]⟩, hmap.symm.trans hiso⟩
  · rcases mem_filter.mp hT with ⟨hTc, hiso⟩
    let S : Finset V₁ := T.map φ.toEquiv.symm.toEmbedding
    have hmapST : S.map φ.toEquiv.toEmbedding = T := by ext v; simp [S]
    have hmap := induceSubtype_mapEquiv_isIso H₁ S φ.toEquiv
    rw [φ.mapEquiv_eq, hmapST] at hmap
    exact ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_map, (mem_powersetCard.mp hTc).2]⟩, hmap.trans hiso⟩, hmapST⟩

private lemma induceSubtype_induceSubtype_isIso {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (W : Finset V) (T : Finset W) :
    ((H.induceSubtype W).induceSubtype T).IsIso
      (H.induceSubtype (T.map (Function.Embedding.subtype _))) := by
  let S : Finset V := T.map (Function.Embedding.subtype _)
  have hmemW : ∀ y : S, y.1 ∈ W := fun y ↦ by
    rcases mem_map.mp y.2 with ⟨z, _, hz⟩
    exact ( hz : z.1 = y.1) ▸ z.2
  have hmemT : ∀ y : S, (⟨y.1, hmemW y⟩ : W) ∈ T := fun y ↦ by
    rcases mem_map.mp y.2 with ⟨z, hzT, hz⟩
    exact (Subtype.ext hz : z = ⟨y.1, hmemW y⟩) ▸ hzT
  let ψ : T ≃ S :=
    { toFun := fun x ↦ ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hmemW y⟩, hmemT y⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine isIso_iff.mpr ⟨⟨ψ, fun e _ ↦ ?_⟩⟩
  rw [mem_edges_induceSubtype_iff, mem_edges_induceSubtype_iff, mem_edges_induceSubtype_iff]
  have hmap : (e.map ψ.toEmbedding).map (Function.Embedding.subtype _) =
      (e.map (Function.Embedding.subtype _)).map (Function.Embedding.subtype _) := by
    ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, ψ]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩
  rw [hmap]

private lemma choose_le_pow_of_le {a c : ℕ} (hac : a ≤ c) (b : ℕ) : a.choose b ≤ c ^ b :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)).trans <|
    (Nat.descFactorial_eq_factorial_mul_choose a b).symm.le.trans <|
      (Nat.descFactorial_le_pow a b).trans (Nat.pow_le_pow_left hac b)

/-- **Lemma 2.2**: for every `2 ≤ r`, vertex bound `C`, `δ > 0`, and
family `ℱ` of $r$-uniform hypergraphs on at most `C` vertices, there exist `γ > 0` and `N₀` such
that any $r$-uniform hypergraph `H` on `|V| ≥ N₀` vertices satisfying
`indCount x.2 H ≤ γ * |V| ^ x.1` for every `x ∈ ℱ` is within edit distance `δ * |V| ^ r` of an
induced-`ℱ`-free $r$-uniform hypergraph `H'`. -/
theorem induced_removal_family.{u} {r C : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (ℱ : Set (Σ m : Fin (C + 1), UniformHypergraph r (Fin m.1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        N₀ ≤ Fintype.card V →
        (∀ x ∈ ℱ, (indCount x.2 H : ℝ) ≤ γ * (Fintype.card V : ℝ) ^ (x.1 : ℕ)) →
        ∃ H' : UniformHypergraph r V,
          (H.editDist H' : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ r ∧
          ∀ x ∈ ℱ, indCount x.2 H' = 0 := by
  classical
  let allGraphs (m : ℕ) : Finset (UniformHypergraph r (Fin m)) :=
    (((univ : Finset (Fin m)).powersetCard r).powerset).attach.map
      ⟨fun E ↦ ⟨E.1, fun e he ↦ (mem_powersetCard.mp (mem_powerset.mp E.2 he)).2⟩,
       fun _ _ h ↦ Subtype.ext (congrArg UniformHypergraph.edges h)⟩
  have hmem_allGraphs : ∀ (m : ℕ) (G : UniformHypergraph r (Fin m)), G ∈ allGraphs m := fun m G ↦
    mem_map.mpr ⟨⟨G.edges, mem_powerset.mpr (edges_subset_powersetCard G)⟩, mem_attach _ _,
      UniformHypergraph.ext rfl⟩
  let P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop := fun _ G ↦ ∀ x ∈ ℱ, indCount x.2 G = 0
  have hP : IsHereditaryClass r P := by
    refine isHereditaryClass_iff.mpr ⟨fun _ G₁ G₂ hiso h₁ x hx ↦ ?_, fun _ G U hG ↦ ?_⟩
    · rw [← indCount_congr_right x.2 hiso]; exact h₁ x hx
    · refine inClass_iff.mpr ⟨Fintype.equivFin U, fun x hx ↦ ?_⟩
      rw [← indCount_congr_right x.2 (isIso_iff.mpr ⟨(G.induceSubtype U).isoMapEquiv _⟩)]
      rw [indCount_eq_zero_iff]
      intro T _ hiso
      exact (indCount_eq_zero_iff_forall.mp (hG x hx)) _
        ((induceSubtype_induceSubtype_isIso G U T).symm.trans hiso)
  obtain ⟨δ₀, hδ₀, M, _, hrem⟩ := induced_hypergraph_removal.{u} hr hP hδ
  let ℱ_le : Finset (Σ m : Fin (C + 1), UniformHypergraph r (Fin m.1)) :=
    ((univ : Finset (Fin (C + 1))).sigma fun m ↦ allGraphs m.1).filter fun x ↦ x ∈ ℱ ∧ x.1.1 ≤ M
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < (M.factorial : ℝ) * (n.choose M : ℝ) / (n : ℝ) ^ M :=
    (tendsto_factorial_mul_choose_div_pow M).eventually (lt_mem_nhds (by norm_num))
  rcases eventually_atTop.mp hev with ⟨N₁, hN₁⟩
  let denom : ℝ := 2 * (M.factorial : ℝ) * ((#ℱ_le + 1 : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    have : 0 < M.factorial := Nat.factorial_pos M
    positivity
  let γ : ℝ := δ₀ / denom
  refine ⟨γ, div_pos hδ₀ hdenom_pos, max M (max 1 N₁), fun {V} _ _ H hV hH ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hMV : M ≤ n := (le_max_left M _).trans hV
  have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans ((le_max_right M _).trans hV)
  have hnN₁ : N₁ ≤ n := (le_max_right 1 N₁).trans ((le_max_right M _).trans hV)
  have hbad_nat : H.nonMemberSubsets P M ≤
      ∑ x ∈ ℱ_le, indCount x.2 H * n ^ (M - x.1.1) := by
    rw [nonMemberSubsets_def]
    let Bad := ((univ : Finset V).powersetCard M).filter fun W ↦ ¬ InClass P (H.induceSubtype W)
    let Ext (x : Σ m : Fin (C + 1), UniformHypergraph r (Fin m.1)) : Finset (Finset V) :=
      (((univ : Finset V).powersetCard x.1.1).filter fun S ↦ (H.induceSubtype S).IsIso x.2).biUnion
        fun S ↦ ((univ \ S).powersetCard (M - x.1.1)).image (S ∪ ·)
    have hsub : Bad ⊆ ℱ_le.biUnion Ext := by
      intro W hW
      rcases mem_filter.mp hW with ⟨hWc, hnotIn⟩
      have hWM : #W = M := (mem_powersetCard.mp hWc).2
      have hnotP : ¬ P (Fintype.card W) ((H.induceSubtype W).mapEquiv (Fintype.equivFin W)) :=
        fun hp ↦ hnotIn (inClass_iff.mpr ⟨Fintype.equivFin W, hp⟩)
      dsimp only [P] at hnotP; push Not at hnotP
      rcases hnotP with ⟨x, hxℱ, hcnt_ne⟩
      rw [← indCount_congr_right x.2 (isIso_iff.mpr ⟨(H.induceSubtype W).isoMapEquiv _⟩)] at hcnt_ne
      have hnot_all : ¬ ∀ T : Finset W, #T = x.1.1 →
          ¬ ((H.induceSubtype W).induceSubtype T).IsIso x.2 := by
        simpa [indCount_eq_zero_iff] using hcnt_ne
      push Not at hnot_all
      rcases hnot_all with ⟨T, hTcard, hTiso⟩
      have hxM : x.1.1 ≤ M :=
        hTcard.symm.le.trans ((card_le_univ T).trans_eq (by rw [Fintype.card_coe, hWM]))
      let S : Finset V := T.map (Function.Embedding.subtype _)
      have hSW : S ⊆ W := fun v hv ↦ by rcases mem_map.mp hv with ⟨z, _, rfl⟩; exact z.2
      have hScard : #S = x.1.1 := by rw [card_map, hTcard]
      have hSiso : (H.induceSubtype S).IsIso x.2 :=
        (induceSubtype_induceSubtype_isIso H W T).symm.trans hTiso
      refine mem_biUnion.mpr ⟨x, mem_filter.mpr
        ⟨mem_sigma.mpr ⟨mem_univ x.1, hmem_allGraphs x.1.1 x.2⟩, hxℱ, hxM⟩,
        mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hScard⟩,
          by simpa using hSiso⟩, mem_image.mpr ⟨W \ S, mem_powersetCard.mpr
            ⟨sdiff_subset_sdiff (subset_univ W) Subset.rfl, ?_⟩, union_sdiff_of_subset hSW⟩⟩⟩
      rw [card_sdiff_of_subset hSW, hWM, hScard]
    have hExt_le : ∀ x ∈ ℱ_le, #(Ext x) ≤ indCount x.2 H * n ^ (M - x.1.1) := fun x _ ↦ by
      let Copies := ((univ : Finset V).powersetCard x.1.1).filter fun S ↦
        (H.induceSubtype S).IsIso x.2
      have hCopies_card : #Copies = indCount x.2 H := by rw [indCount_def]; simp [Copies]
      calc #(Ext x)
          ≤ ∑ S ∈ Copies, #((univ \ S).powersetCard (M - x.1.1)) :=
            card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
        _ ≤ ∑ _S ∈ Copies, n ^ (M - x.1.1) := sum_le_sum fun S _ ↦ by
            rw [card_powersetCard]
            exact choose_le_pow_of_le ((card_le_univ _).trans_eq rfl) _
        _ = indCount x.2 H * n ^ (M - x.1.1) := by simp [hCopies_card]
    exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum hExt_le))
  have hpowM_le : (n : ℝ) ^ M ≤ 2 * (M.factorial : ℝ) * (n.choose M : ℝ) := by
    have hlt := (lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn1) M)).mp (hN₁ n hnN₁)
    linarith
  have hbad_real : (H.nonMemberSubsets P M : ℝ) ≤ δ₀ * (n.choose M : ℝ) := by
    have hsum_le : ∑ x ∈ ℱ_le, (indCount x.2 H : ℝ) * (n : ℝ) ^ (M - x.1.1) ≤
        (#ℱ_le : ℝ) * (γ * (n : ℝ) ^ M) := by
      calc ∑ x ∈ ℱ_le, (indCount x.2 H : ℝ) * (n : ℝ) ^ (M - x.1.1)
          ≤ ∑ x ∈ ℱ_le, (γ * (n : ℝ) ^ x.1.1) * (n : ℝ) ^ (M - x.1.1) :=
            sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_right (hH x (mem_filter.mp hx).2.1) (by positivity)
        _ = ∑ x ∈ ℱ_le, γ * (n : ℝ) ^ M := sum_congr rfl fun x hx ↦ by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (mem_filter.mp hx).2.2]
        _ = (#ℱ_le : ℝ) * (γ * (n : ℝ) ^ M) := by simp
    have hcard_lt : (#ℱ_le : ℝ) ≤ ((#ℱ_le + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    calc (H.nonMemberSubsets P M : ℝ)
        ≤ ∑ x ∈ ℱ_le, (indCount x.2 H : ℝ) * (n : ℝ) ^ (M - x.1.1) := by exact_mod_cast hbad_nat
      _ ≤ (#ℱ_le : ℝ) * (γ * (n : ℝ) ^ M) := hsum_le
      _ ≤ ((#ℱ_le + 1 : ℕ) : ℝ) * (γ * (2 * (M.factorial : ℝ) * (n.choose M : ℝ))) := by gcongr
      _ = (γ * denom) * (n.choose M : ℝ) := by dsimp only [denom]; ring
      _ = δ₀ * (n.choose M : ℝ) := by rw [div_mul_cancel₀ δ₀ hdenom_pos.ne']
  obtain ⟨H', hIn, hedit⟩ := hrem H hMV hbad_real
  refine ⟨H', ?_, fun x hx ↦ ?_⟩
  · have hch_le : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast choose_le_pow_of_le le_rfl r
    exact hedit.trans (mul_le_mul_of_nonneg_left hch_le hδ.le)
  · rcases inClass_iff.mp hIn with ⟨e, he⟩
    rw [indCount_congr_right x.2 (isIso_iff.mpr ⟨H'.isoMapEquiv e⟩)]
    exact he x hx

/-- Fixed-size specialization of `induced_removal_family` for a
family `ℱ : Set (UniformHypergraph r (Fin C))` of $r$-uniform hypergraphs on `Fin C`. -/
theorem induced_removal_fin_set.{u} {r C : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (ℱ : Set (UniformHypergraph r (Fin C))) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        N₀ ≤ Fintype.card V →
        (∀ F ∈ ℱ, (indCount F H : ℝ) ≤ γ * (Fintype.card V : ℝ) ^ C) →
        ∃ H' : UniformHypergraph r V,
          (H.editDist H' : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ r ∧
          ∀ F ∈ ℱ, indCount F H' = 0 := by
  let emb : UniformHypergraph r (Fin C) → Σ m : Fin (C + 1), UniformHypergraph r (Fin m.1) :=
    fun G ↦ ⟨Fin.last C, G⟩
  obtain ⟨γ, hγ, N₀, hrem⟩ := induced_removal_family.{u} hr hδ (emb '' ℱ)
  refine ⟨γ, hγ, N₀, fun {V} _ _ H hV hH ↦ ?_⟩
  obtain ⟨H', hedit, hfree⟩ := hrem H hV (by
    rintro _ ⟨F, hF, rfl⟩
    simpa [emb, Fin.val_last] using hH F hF)
  exact ⟨H', hedit, fun F hF ↦ hfree (emb F) ⟨F, hF, rfl⟩⟩

/-! ### 4. Lemma 2.5: Embeddings of $C_{4k+2}^4$ and $C_{4k+2}^{4-}$ into blowups -/

private lemma image_mod_four_eq_cyclicArcFinset {M : ℕ} (hM : 4 < M) (s : ℕ) :
    (range 4).image (fun j ↦ (⟨(s + j) % 4, by omega⟩ : Fin M)) =
      cyclicArcFinset M 4 ⟨0, by omega⟩ := by
  ext y
  rw [mem_image, mem_cyclicArcFinset_iff]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨(s + j) % 4, by omega, by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]⟩
  · rintro ⟨r, hr4, hy⟩
    dsimp only at hy
    rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hy
    exact ⟨(r + 4 - s % 4) % 4, mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩

/-- **Lemma 2.5(i)**: for every `k ≥ 2` and `m = 4 * k + 2`,
the tight cycle $C_m^4$ embeds into the $(k - 1)$-blowup $C_{10}^4[k - 1]$. -/
theorem tightCycle_embeds_blowup_tightCycle_ten {k : ℕ} (hk : 2 ≤ k) :
    (tightCycle 4 (4 * k + 2) (by omega)).Embeds
      ((tightCycle 4 10 (by decide)).uniformBlowup (k - 1)) := by
  let φNat (x : ℕ) : ℕ := if x < 4 * (k - 1) then x % 4 else x - 4 * (k - 2)
  let φ (x : Fin (4 * k + 2)) : Fin 10 :=
    ⟨φNat x.1, by have := x.2; dsimp only [φNat]; split_ifs <;> omega⟩
  refine embeds_uniformBlowup_of_isHom_card_fiber_le (φ := φ) ?_ ?_
  · refine isHom_iff.mpr fun e he ↦ ?_
    rcases (mem_tightCycle_edges_iff (by omega)).mp he with ⟨i, rfl⟩
    rw [mem_tightCycle_edges_iff (by decide), cyclicArcFinset_def, image_image]
    by_cases hi : i.1 + 8 ≤ 4 * k
    · refine ⟨⟨0, by decide⟩, ?_⟩
      have hcongr : (range 4).image
            (φ ∘ fun j ↦ ⟨(i.1 + j) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩) =
          (range 4).image (fun j ↦ (⟨(i.1 + j) % 4, by omega⟩ : Fin 10)) := by
        refine image_congr fun j hj ↦ ?_
        have hj4 : j < 4 := mem_range.mp hj
        have hmod : (i.1 + j) % (4 * k + 2) = i.1 + j := Nat.mod_eq_of_lt (by omega)
        refine Fin.ext ?_
        change φNat ((i.1 + j) % (4 * k + 2)) = (i.1 + j) % 4
        rw [hmod]
        dsimp only [φNat]
        split_ifs <;> omega
      rw [hcongr, image_mod_four_eq_cyclicArcFinset (by decide) i.1]
    · let d : ℕ := i.1 - (4 * k - 7)
      have hd_lt : d < 9 := by dsimp only [d]; have := i.2; omega
      refine ⟨⟨d + 1, by omega⟩, ?_⟩
      rw [cyclicArcFinset_def]
      refine image_congr fun j hj ↦ ?_
      have hj4 : j < 4 := mem_range.mp hj
      have hi_eq : i.1 + j = 4 * (k - 2) + (d + 1 + j) := by dsimp only [d]; omega
      refine Fin.ext ?_
      change φNat ((i.1 + j) % (4 * k + 2)) = (d + 1 + j) % 10
      by_cases hs10 : d + 1 + j < 10
      · rw [Nat.mod_eq_of_lt (by omega : i.1 + j < 4 * k + 2)]
        dsimp only [φNat]
        split_ifs <;> omega
      · have hmod : (i.1 + j) % (4 * k + 2) = d + 1 + j - 10 := by
          rw [show i.1 + j = (d + 1 + j - 10) + (4 * k + 2) * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        dsimp only [φNat]
        split_ifs <;> omega
  · intro y
    by_cases hy4 : y.1 < 4
    · let embQ : (univ.filter fun x : Fin (4 * k + 2) ↦ φ x = y) → Fin (k - 1) :=
        fun x ↦ ⟨x.1.1 / 4, by
          have hx := congrArg Fin.val (mem_filter.mp x.2).2
          have hx_lt := x.1.2
          change φNat x.1.1 = y.1 at hx
          dsimp only [φNat] at hx
          split_ifs at hx <;> omega⟩
      have hinj : Function.Injective embQ := fun x₁ x₂ hq ↦ by
        have hq' : x₁.1.1 / 4 = x₂.1.1 / 4 := congrArg Fin.val hq
        have hx₁ := congrArg Fin.val (mem_filter.mp x₁.2).2
        have hx₂ := congrArg Fin.val (mem_filter.mp x₂.2).2
        have h1_lt := x₁.1.2; have h2_lt := x₂.1.2
        change φNat x₁.1.1 = y.1 at hx₁
        change φNat x₂.1.1 = y.1 at hx₂
        dsimp only [φNat] at hx₁ hx₂
        split_ifs at hx₁ <;> split_ifs at hx₂
        · exact Subtype.ext (Fin.ext (by omega))
        · omega
        · omega
        · omega
      rw [← Fintype.card_coe]
      exact (Fintype.card_le_of_injective embQ hinj).trans_eq (Fintype.card_fin _)
    · have hy_lt := y.2
      have hsub : (univ.filter fun x : Fin (4 * k + 2) ↦ φ x = y) ⊆
          {⟨4 * (k - 2) + y.1, by omega⟩} := fun x hx ↦ by
        have hφx := congrArg Fin.val (mem_filter.mp hx).2
        have hx_lt := x.2
        change φNat x.1 = y.1 at hφx
        dsimp only [φNat] at hφx
        split_ifs at hφx
        · omega
        · exact mem_singleton.mpr (Fin.ext (by dsimp only; omega))
      exact (card_le_card hsub).trans (by rw [card_singleton]; omega)

/-- **Lemma 2.5(ii)**: for `k ≥ 1` and `m = 4 * k + 2`,
$C_m^{4-}$ embeds into the $k$-blowup $C_6^{4-}[k]$. -/
theorem tightCycleMinus_embeds_blowup_tightCycleMinus_six {k : ℕ} (hk : 1 ≤ k) :
    (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds
      ((tightCycleMinus 4 6 (by decide)).uniformBlowup k) := by
  let ψNat (x : ℕ) : ℕ := if x < 4 * k then x % 4 else x - 4 * (k - 1)
  let ψ (x : Fin (4 * k + 2)) : Fin 6 :=
    ⟨ψNat x.1, by have := x.2; dsimp only [ψNat]; split_ifs <;> omega⟩
  refine embeds_uniformBlowup_of_isHom_card_fiber_le (φ := ψ) ?_ ?_
  · refine isHom_iff.mpr fun e he ↦ ?_
    rcases mem_tightCycleMinus_edges_iff.mp he with ⟨_, hne_last, he_cyc⟩
    rcases (mem_tightCycle_edges_iff (by omega)).mp he_cyc with ⟨i, rfl⟩
    have hi_ne : i.1 ≠ 4 * k + 1 := fun hEq ↦
      hne_last (congrArg (cyclicArcFinset (4 * k + 2) 4) (Fin.ext hEq))
    have hi_lt : i.1 < 4 * k + 1 := by have := i.2; omega
    rw [mem_tightCycleMinus_edges_iff]
    refine ⟨by decide, ?_⟩
    rw [mem_tightCycle_edges_iff (by decide), cyclicArcFinset_def, image_image]
    have hneq_arc : ∀ c : Fin 6, c ≠ ⟨5, by decide⟩ →
        cyclicArcFinset 6 4 c ≠ cyclicArcFinset 6 4 ⟨5, by decide⟩ :=
      fun c hc hEq ↦ hc (cyclicArcFinset_injective (by decide) (by decide) hEq)
    by_cases hi4 : i.1 + 4 ≤ 4 * k
    · have heq0 : (range 4).image
            (ψ ∘ fun j ↦ ⟨(i.1 + j) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩) =
          cyclicArcFinset 6 4 ⟨0, by decide⟩ := by
        have hcongr : (range 4).image
              (ψ ∘ fun j ↦ ⟨(i.1 + j) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩) =
            (range 4).image (fun j ↦ (⟨(i.1 + j) % 4, by omega⟩ : Fin 6)) := by
          refine image_congr fun j hj ↦ ?_
          have hj4 : j < 4 := mem_range.mp hj
          have hmod : (i.1 + j) % (4 * k + 2) = i.1 + j := Nat.mod_eq_of_lt (by omega)
          refine Fin.ext ?_
          change ψNat ((i.1 + j) % (4 * k + 2)) = (i.1 + j) % 4
          rw [hmod]
          dsimp only [ψNat]
          split_ifs <;> omega
        rw [hcongr, image_mod_four_eq_cyclicArcFinset (by decide) i.1]
      rw [heq0]
      exact ⟨hneq_arc ⟨0, by decide⟩ (by decide), ⟨0, by decide⟩, rfl⟩
    · let d : ℕ := i.1 - (4 * k - 3)
      have hd_lt : d < 4 := by dsimp only [d]; omega
      have hi_eq_base : i.1 = 4 * (k - 1) + (d + 1) := by dsimp only [d]; omega
      have heqd : (range 4).image
            (ψ ∘ fun j ↦ ⟨(i.1 + j) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩) =
          cyclicArcFinset 6 4 ⟨d + 1, by omega⟩ := by
        rw [cyclicArcFinset_def]
        refine image_congr fun j hj ↦ ?_
        have hj4 : j < 4 := mem_range.mp hj
        refine Fin.ext ?_
        change ψNat ((i.1 + j) % (4 * k + 2)) = (d + 1 + j) % 6
        by_cases hs6 : d + 1 + j < 6
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + j < 4 * k + 2)]
          dsimp only [ψNat]
          split_ifs <;> omega
        · have hmod : (i.1 + j) % (4 * k + 2) = d + 1 + j - 6 := by
            rw [show i.1 + j = (d + 1 + j - 6) + (4 * k + 2) * 1 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          dsimp only [ψNat]
          split_ifs <;> omega
      rw [heqd]
      exact ⟨hneq_arc ⟨d + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp only; omega)),
        ⟨d + 1, by omega⟩, rfl⟩
  · intro y
    by_cases hy4 : y.1 < 4
    · let embQ : (univ.filter fun x : Fin (4 * k + 2) ↦ ψ x = y) → Fin k :=
        fun x ↦ ⟨x.1.1 / 4, by
          have hx := congrArg Fin.val (mem_filter.mp x.2).2
          have hx_lt := x.1.2
          change ψNat x.1.1 = y.1 at hx
          dsimp only [ψNat] at hx
          split_ifs at hx <;> omega⟩
      have hinj : Function.Injective embQ := fun x₁ x₂ hq ↦ by
        have hq' : x₁.1.1 / 4 = x₂.1.1 / 4 := congrArg Fin.val hq
        have hx₁ := congrArg Fin.val (mem_filter.mp x₁.2).2
        have hx₂ := congrArg Fin.val (mem_filter.mp x₂.2).2
        have h1_lt := x₁.1.2; have h2_lt := x₂.1.2
        change ψNat x₁.1.1 = y.1 at hx₁
        change ψNat x₂.1.1 = y.1 at hx₂
        dsimp only [ψNat] at hx₁ hx₂
        split_ifs at hx₁ <;> split_ifs at hx₂
        · exact Subtype.ext (Fin.ext (by omega))
        · omega
        · omega
        · omega
      rw [← Fintype.card_coe]
      exact (Fintype.card_le_of_injective embQ hinj).trans_eq (Fintype.card_fin _)
    · have hy_lt := y.2
      have hsub : (univ.filter fun x : Fin (4 * k + 2) ↦ ψ x = y) ⊆
          {⟨4 * (k - 1) + y.1, by omega⟩} := fun x hx ↦ by
        have hψx := congrArg Fin.val (mem_filter.mp hx).2
        have hx_lt := x.2
        change ψNat x.1 = y.1 at hψx
        dsimp only [ψNat] at hψx
        split_ifs at hψx
        · omega
        · exact mem_singleton.mpr (Fin.ext (by dsimp only; omega))
      exact (card_le_card hsub).trans (by rw [card_singleton]; omega)

/-! ### 5. Configurations $\mathcal{J}_{5,0}$, $\mathcal{J}_{6,0..6}$ and Lemma 2.6 -/

/-- The $5$-vertex $4$-uniform configuration $\mathcal{J}_{5,0}$
(`{0123, 1234, 0134, 0234, 0124}`). -/
@[expose]
def configJ50 : UniformHypergraph 4 (Fin 5) where
  edges := { {0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {0, 1, 2, 4} }
  edge_card := by decide

/-- Definitional unfolding of `configJ50.edges`. -/
lemma configJ50_edges_def :
    configJ50.edges =
      { {0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {0, 1, 2, 4} } := by rfl

/-- The seven $6$-vertex $4$-uniform configurations $\mathcal{J}_{6,0}, \dots, \mathcal{J}_{6,6}$ on
`Fin 6` excluded in the $C_{10}^4$ flag algebra certificate. -/
@[expose]
def configJ6 : Fin 7 → UniformHypergraph 4 (Fin 6)
  | 0 =>
    { edges :=
        { {0, 1, 3, 5}, {2, 3, 4, 5}, {0, 3, 4, 5}, {0, 1, 2, 3},
          {1, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 4, 5} }
      edge_card := by decide }
  | 1 =>
    { edges :=
        { {1, 3, 4, 5}, {0, 1, 3, 5}, {1, 2, 3, 5}, {0, 2, 3, 5}, {2, 3, 4, 5},
          {0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 2, 5}, {1, 2, 4, 5} }
      edge_card := by decide }
  | 2 =>
    { edges :=
        { {0, 1, 2, 3}, {1, 2, 3, 4}, {1, 3, 4, 5}, {1, 2, 3, 5},
          {0, 1, 2, 5}, {0, 2, 3, 5}, {2, 3, 4, 5} }
      edge_card := by decide }
  | 3 =>
    { edges :=
        { {0, 3, 4, 5}, {0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 2, 5}, {2, 3, 4, 5}, {0, 1, 4, 5} }
      edge_card := by decide }
  | 4 =>
    { edges :=
        { {0, 3, 4, 5}, {0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 3, 4}, {1, 2, 4, 5}, {2, 3, 4, 5} }
      edge_card := by decide }
  | 5 =>
    { edges :=
        { {0, 3, 4, 5}, {0, 1, 2, 3}, {0, 2, 3, 4}, {0, 1, 2, 4}, {2, 3, 4, 5} }
      edge_card := by decide }
  | 6 =>
    { edges :=
        { {0, 2, 4, 5}, {0, 3, 4, 5}, {0, 1, 2, 3}, {1, 2, 3, 4},
          {0, 1, 2, 5}, {2, 3, 4, 5}, {0, 1, 4, 5} }
      edge_card := by decide }

/-- Explicit homomorphism from $C_{10}^4$ to $\mathcal{J}_{5,0}$. -/
theorem exists_hom_tightCycle_ten_configJ50 :
    ∃ φ : Fin 10 → Fin 5, (tightCycle 4 10 (by decide)).IsHom configJ50 φ := by
  refine ⟨![0, 1, 2, 3, 0, 4, 1, 2, 3, 4], isHom_iff.mpr fun e he ↦ ?_⟩
  rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨i, rfl⟩
  clear he; rw [cyclicArcFinset_def]; revert i; decide

/-- Explicit homomorphisms from $C_{10}^4$ to each $\mathcal{J}_{6,i}$ (`i : Fin 7`). -/
theorem exists_hom_tightCycle_ten_configJ6 (i : Fin 7) :
    ∃ φ : Fin 10 → Fin 6, (tightCycle 4 10 (by decide)).IsHom (configJ6 i) φ := by
  fin_cases i
  · refine ⟨![0, 1, 2, 3, 4, 1, 0, 3, 5, 4], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide
  · refine ⟨![0, 1, 2, 3, 4, 5, 1, 2, 3, 5], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide
  · refine ⟨![0, 1, 2, 3, 4, 5, 1, 3, 2, 5], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide
  · refine ⟨![0, 1, 2, 3, 0, 1, 2, 3, 4, 5], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide
  · refine ⟨![0, 1, 2, 3, 4, 1, 2, 5, 4, 3], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide
  · refine ⟨![0, 1, 2, 3, 0, 4, 5, 3, 2, 4], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide
  · refine ⟨![0, 1, 2, 3, 0, 1, 2, 3, 4, 5], isHom_iff.mpr fun e he ↦ ?_⟩
    rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨j, rfl⟩
    clear he; rw [cyclicArcFinset_def]; revert j; decide

/-- If a pattern $r$-graph `F₀` admits a homomorphism to `J`, then `J` has asymptotically zero copy
density (`J.injHomCount H ≤ ε * |V| ^ |U|`) in every `F₀`-free host $r$-graph `H`. -/
theorem injHomCount_le_of_isHom_free.{u, v, w} {r : ℕ}
    {W : Type v} {U : Type w} [Finite W] [Fintype U] [DecidableEq U]
    {F₀ : UniformHypergraph r W} {J : UniformHypergraph r U} {φ : W → U}
    (hφ : F₀.IsHom J φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
      N₀ ≤ Fintype.card V → ¬ F₀.Embeds H →
      (J.injHomCount H : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ Fintype.card U := by
  cases nonempty_fintype W
  let t : ℕ := max 1 (Fintype.card W)
  have ht : 1 ≤ t := le_max_left 1 _
  have hemb_blow : F₀.Embeds (J.uniformBlowup t) :=
    embeds_uniformBlowup_of_isHom_card_fiber_le hφ fun _ ↦ (card_le_univ _).trans (le_max_right 1 _)
  set k : ℕ := Fintype.card U
  rcases J.edges.eq_empty_or_nonempty with hJ_emp | hJ_ne
  · refine ⟨k * t, fun {V} _ _ H hV hfree ↦ ?_⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa [Fintype.card_prod, Fintype.card_fin, k] using hV :
        Fintype.card (U × Fin t) ≤ Fintype.card V)
    have hblow_H : (J.uniformBlowup t).Embeds H := embeds_iff.mpr ⟨f, isEmbed_iff.mpr
      ⟨f.injective, isHom_iff.mpr fun e he ↦ by
        have himg := (mem_edges_uniformBlowup_iff.mp he).2
        rw [hJ_emp] at himg; exact absurd himg (notMem_empty _)⟩⟩
    rcases embeds_iff.mp hemb_blow with ⟨_, hg₁⟩
    rcases embeds_iff.mp hblow_H with ⟨_, hg₂⟩
    exact absurd (hg₂.comp hg₁).embeds hfree
  · have hrk : r ≤ k := by
      rcases hJ_ne with ⟨e₀, he₀⟩
      exact (J.edge_card e₀ he₀).symm.le.trans (card_le_univ e₀)
    let Cmul : ℕ := #J.edges * r ^ r
    have hdenom_pos : (0 : ℝ) < ((Cmul + 1 : ℕ) : ℝ) := by positivity
    let η : ℝ := ε / ((Cmul + 1 : ℕ) : ℝ)
    obtain ⟨N₀, hrem⟩ := exists_free_subhypergraph_of_blowup_free.{u, w} J ht
      (div_pos hε hdenom_pos)
    refine ⟨N₀, fun {V} _ _ H hV hfree ↦ ?_⟩
    have hblow_free : ¬ (J.uniformBlowup t).Embeds H := fun hblow ↦ by
      rcases embeds_iff.mp hemb_blow with ⟨_, hg₁⟩
      rcases embeds_iff.mp hblow with ⟨_, hg₂⟩
      exact hfree (hg₂.comp hg₁).embeds
    obtain ⟨H', _, hH'_free, hdel⟩ := hrem H hV hblow_free
    set D : Finset (Finset V) := H.edges \ H'.edges
    set n : ℕ := Fintype.card V
    have hinj_nat : J.injHomCount H ≤ (#J.edges * r ^ r) * #D * n ^ (k - r) := by
      rw [injHomCount_def]
      let HomSet : Finset (U ↪ V) := univ.filter fun f ↦ J.IsHom H f
      let Cell (p : Finset U × Finset V) : Finset (U ↪ V) :=
        univ.filter fun f ↦ p.1.image f = p.2
      have hsub : HomSet ⊆ (J.edges ×ˢ D).biUnion Cell := fun f hf ↦ by
        have hfH : J.IsHom H f := (mem_filter.mp hf).2
        have hnotH' : ¬ J.IsHom H' f := fun hfH' ↦
          hH'_free (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨f.injective, hfH'⟩⟩)
        rw [isHom_iff] at hnotH'; push Not at hnotH'
        rcases hnotH' with ⟨e, heJ, heNot⟩
        exact mem_biUnion.mpr ⟨(e, e.image f), mem_product.mpr
          ⟨heJ, mem_sdiff.mpr ⟨hfH.image_mem heJ, heNot⟩⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have hCell_le : ∀ p ∈ J.edges ×ˢ D, #(Cell p) ≤ r ^ r * n ^ (k - r) := by
        rintro ⟨e, d⟩ hp
        rcases mem_product.mp hp with ⟨heJ, hdD⟩
        have he_card : #e = r := J.edge_card e heJ
        have hd_card : #d = r := H.edge_card d (mem_sdiff.mp hdD).1
        let split (f : {g : U ↪ V // g ∈ Cell (e, d)}) : (e → d) × ({u : U // u ∉ e} → V) :=
          (fun x ↦ ⟨f.1 x.1, by
              have hEq : e.image f.1 = d := (mem_filter.mp f.2).2
              have hmem : f.1 x.1 ∈ e.image f.1 := mem_image_of_mem f.1 x.2
              rwa [hEq] at hmem⟩,
           fun y ↦ f.1 y.1)
        have hsplit_inj : Function.Injective split := fun f₁ f₂ hEq ↦
          Subtype.ext <| DFunLike.ext _ _ fun u ↦
            if hu : u ∈ e then congrArg Subtype.val (congrFun (congrArg Prod.fst hEq) ⟨u, hu⟩)
            else congrFun (congrArg Prod.snd hEq) ⟨u, hu⟩
        have hc_compl : Fintype.card {u : U // u ∉ e} = k - r := by
          rw [Fintype.card_subtype_compl]
          simp [Fintype.card_coe, k, he_card]
        calc #(Cell (e, d))
            = Fintype.card {g : U ↪ V // g ∈ Cell (e, d)} := (Fintype.card_coe _).symm
          _ ≤ Fintype.card ((e → d) × ({u : U // u ∉ e} → V)) :=
              Fintype.card_le_of_injective split hsplit_inj
          _ = r ^ r * n ^ (k - r) := by
              rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
                Fintype.card_coe, he_card, hd_card, hc_compl]
      calc #HomSet
          ≤ ∑ p ∈ J.edges ×ˢ D, #(Cell p) := (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _p ∈ J.edges ×ˢ D, r ^ r * n ^ (k - r) := sum_le_sum hCell_le
        _ = (#J.edges * r ^ r) * #D * n ^ (k - r) := by
            rw [sum_const, card_product, smul_eq_mul]; ring
    have hC_le : (Cmul : ℝ) ≤ ((Cmul + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hmul_le : ((Cmul : ℝ) * (#D : ℝ) * (n : ℝ) ^ (k - r)) ≤ ε * (n : ℝ) ^ k := by
      calc (Cmul : ℝ) * (#D : ℝ) * (n : ℝ) ^ (k - r)
          ≤ ((Cmul + 1 : ℕ) : ℝ) * (η * (n : ℝ) ^ r) * (n : ℝ) ^ (k - r) := by gcongr
        _ = (((Cmul + 1 : ℕ) : ℝ) * η) * ((n : ℝ) ^ r * (n : ℝ) ^ (k - r)) := by ring
        _ = ε * (n : ℝ) ^ k := by
            rw [mul_div_cancel₀ _ hdenom_pos.ne', ← pow_add, Nat.add_sub_of_le hrk]
    exact (by exact_mod_cast hinj_nat : (J.injHomCount H : ℝ) ≤ _).trans hmul_le

/-- **Lemma 2.6**: in every $C_{10}^4$-free $4$-graph `H`
on `|V| ≥ N₀` vertices, `configJ50` has at most `ε * |V| ^ 5` labelled copies and each `configJ6 i`
has at most `ε * |V| ^ 6` labelled copies. -/
theorem injHomCount_configJ_le_of_tightCycle_ten_free.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
      N₀ ≤ Fintype.card V → ¬ (tightCycle 4 10 (by decide)).Embeds H →
      (configJ50.injHomCount H : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 5 ∧
        ∀ i : Fin 7, ((configJ6 i).injHomCount H : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 6 := by
  obtain ⟨φ5, hφ5⟩ := exists_hom_tightCycle_ten_configJ50
  obtain ⟨N₅, hN₅⟩ := injHomCount_le_of_isHom_free.{u} hφ5 hε
  choose φ6 hφ6 using exists_hom_tightCycle_ten_configJ6
  choose N₆ hN₆ using fun i : Fin 7 ↦ injHomCount_le_of_isHom_free.{u} (hφ6 i) hε
  refine ⟨max N₅ (univ.sup N₆), fun {V} _ _ H hV hfree ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · simpa using hN₅ H ((le_max_left _ _).trans hV) hfree
  · simpa using hN₆ i H ((le_sup (mem_univ i)).trans ((le_max_right _ _).trans hV)) hfree

/-- For finite vertex types `U` and `V`, `0 < F.injHomCount H` holds iff `F.Embeds H`. -/
lemma pos_injHomCount_iff_embeds {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    0 < F.injHomCount H ↔ F.Embeds H := by
  rw [injHomCount_def, card_pos, Finset.Nonempty, embeds_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, isEmbed_iff.mpr ⟨f.injective, (mem_filter.mp hf).2⟩⟩,
    fun ⟨f, hf⟩ ↦ ⟨⟨f, (isEmbed_iff.mp hf).1⟩, mem_filter.mpr ⟨mem_univ _, (isEmbed_iff.mp hf).2⟩⟩⟩

/-- Consequence of Lemma 2.6 on $6$-element vertex subsets: for every `ε > 0`, in any sufficiently
large $C_{10}^4$-free $4$-graph `H`, at most `ε * |V| ^ 6` of the $6$-subsets `S ⊆ V` induce a
subhypergraph containing a copy of `configJ50` or some `configJ6 i`. -/
theorem card_powersetCard_six_embeds_configJ_le.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
      N₀ ≤ Fintype.card V → ¬ (tightCycle 4 10 (by decide)).Embeds H →
      (#(((univ : Finset V).powersetCard 6).filter fun S ↦
          0 < configJ50.injHomCount (H.induceSubtype S) ∨
            ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) : ℝ) ≤
        ε * (Fintype.card V : ℝ) ^ 6 := by
  have hε8 : 0 < ε / 8 := by linarith
  obtain ⟨N₀, hJ⟩ := injHomCount_configJ_le_of_tightCycle_ten_free.{u} hε8
  refine ⟨N₀, fun {V} _ _ H hV hfree ↦ ?_⟩
  obtain ⟨h5, h6⟩ := hJ H hV hfree
  set n : ℕ := Fintype.card V
  let S5 : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 6).filter fun S ↦ 0 < configJ50.injHomCount (H.induceSubtype S)
  let S6 (i : Fin 7) : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 6).filter fun S ↦
      0 < (configJ6 i).injHomCount (H.induceSubtype S)
  have hS5_le : #S5 ≤ configJ50.injHomCount H * n := by
    rw [injHomCount_def]
    let Hom5 : Finset (Fin 5 ↪ V) := univ.filter fun f ↦ configJ50.IsHom H f
    let extSet (f : Fin 5 ↪ V) : Finset (Finset V) :=
      (univ : Finset V).image fun v ↦ insert v (univ.map f)
    have hsub : S5 ⊆ Hom5.biUnion extSet := fun S hS ↦ by
      rcases mem_filter.mp hS with ⟨hSc, hpos⟩
      have hS6 : #S = 6 := (mem_powersetCard.mp hSc).2
      rcases embeds_iff.mp (pos_injHomCount_iff_embeds.mp hpos) with ⟨g, hg⟩
      rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
      let f : Fin 5 ↪ V := ⟨fun x ↦ (g x).1, Subtype.val_injective.comp hginj⟩
      have hf_hom : configJ50.IsHom H f := isHom_iff.mpr fun e he ↦ by
        have hm := mem_edges_induceSubtype_iff.mp (hghom.image_mem he)
        have hmap : (e.image g).map (Function.Embedding.subtype _) = e.image f := by
          ext v; simp [f]
        rwa [hmap] at hm
      have hf_sub : univ.map f ⊆ S := fun v hv ↦ by
        rcases mem_map.mp hv with ⟨x, _, rfl⟩; exact (g x).2
      have hdiff_card : #(S \ univ.map f) = 1 := by
        rw [card_sdiff_of_subset hf_sub, hS6, card_map, card_univ, Fintype.card_fin]
      rcases card_eq_one.mp hdiff_card with ⟨v, hv⟩
      have hS_eq : insert v (univ.map f) = S := by
        rw [← singleton_union, ← hv, sdiff_union_of_subset hf_sub]
      exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf_hom⟩,
        mem_image.mpr ⟨v, mem_univ v, hS_eq⟩⟩
    calc #S5
        ≤ ∑ f ∈ Hom5, #(extSet f) := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _f ∈ Hom5, n := sum_le_sum fun _ _ ↦ card_image_le.trans_eq (by simp [n])
      _ = #Hom5 * n := by simp
  have hS6_le : ∀ i : Fin 7, #(S6 i) ≤ (configJ6 i).injHomCount H := fun i ↦ by
    rw [injHomCount_def]
    let Hom6 : Finset (Fin 6 ↪ V) := univ.filter fun f ↦ (configJ6 i).IsHom H f
    have hsub : S6 i ⊆ Hom6.image fun f ↦ univ.map f := fun S hS ↦ by
      rcases mem_filter.mp hS with ⟨hSc, hpos⟩
      have hS6c : #S = 6 := (mem_powersetCard.mp hSc).2
      rcases embeds_iff.mp (pos_injHomCount_iff_embeds.mp hpos) with ⟨g, hg⟩
      rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
      let f : Fin 6 ↪ V := ⟨fun x ↦ (g x).1, Subtype.val_injective.comp hginj⟩
      have hf_hom : (configJ6 i).IsHom H f := isHom_iff.mpr fun e he ↦ by
        have hm := mem_edges_induceSubtype_iff.mp (hghom.image_mem he)
        have hmap : (e.image g).map (Function.Embedding.subtype _) = e.image f := by
          ext v; simp [f]
        rwa [hmap] at hm
      have hf_sub : univ.map f ⊆ S := fun v hv ↦ by
        rcases mem_map.mp hv with ⟨x, _, rfl⟩; exact (g x).2
      exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf_hom⟩,
        eq_of_subset_of_card_le hf_sub (by rw [hS6c, card_map, card_univ, Fintype.card_fin])⟩
    exact (card_le_card hsub).trans card_image_le
  have htot_sub : (((univ : Finset V).powersetCard 6).filter fun S ↦
      0 < configJ50.injHomCount (H.induceSubtype S) ∨
        ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) ⊆
      S5 ∪ univ.biUnion S6 := fun S hS ↦ by
    rcases mem_filter.mp hS with ⟨hSc, h5S | ⟨i, h6S⟩⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hSc, h5S⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hSc, h6S⟩⟩)
  have hnat : #(((univ : Finset V).powersetCard 6).filter fun S ↦
      0 < configJ50.injHomCount (H.induceSubtype S) ∨
        ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) ≤
      configJ50.injHomCount H * n + ∑ i : Fin 7, (configJ6 i).injHomCount H :=
    (card_le_card htot_sub).trans <| (card_union_le _ _).trans <|
      add_le_add hS5_le (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hS6_le i))
  have h5_mul : (configJ50.injHomCount H : ℝ) * (n : ℝ) ≤ (ε / 8) * (n : ℝ) ^ 6 :=
    (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by ring)
  have hsum6 : (∑ i : Fin 7, ((configJ6 i).injHomCount H : ℝ)) ≤ 7 * ((ε / 8) * (n : ℝ) ^ 6) :=
    (sum_le_sum fun i _ ↦ h6 i).trans_eq (by simp)
  exact (by exact_mod_cast hnat : _ ≤ (configJ50.injHomCount H : ℝ) * (n : ℝ) + _).trans
    ((add_le_add h5_mul hsum6).trans_eq (by ring))

/-- Induced $6$-vertex copy consequence of Lemma 2.6: for every `ε > 0`, there exists `N₀` such
that for every $C_{10}^4$-free $4$-graph `H` on `|V| ≥ N₀` vertices and every $6$-vertex $4$-graph
`Q` embedding `configJ50` or some `configJ6 i`, `(indCount Q H : ℝ) ≤ ε * |V| ^ 6`. -/
theorem indCount_le_of_embeds_configJ.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
      N₀ ≤ Fintype.card V → ¬ (tightCycle 4 10 (by decide)).Embeds H →
      ∀ (Q : UniformHypergraph 4 (Fin 6)),
        (configJ50.Embeds Q ∨ ∃ i : Fin 7, (configJ6 i).Embeds Q) →
        (indCount Q H : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 6 := by
  classical
  obtain ⟨N₀, hbound⟩ := card_powersetCard_six_embeds_configJ_le.{u} hε
  refine ⟨N₀, fun {V} _ _ H hV hfree Q hQ ↦ ?_⟩
  have hsub : (((univ : Finset V).powersetCard 6).filter fun S ↦ (H.induceSubtype S).IsIso Q) ⊆
      (((univ : Finset V).powersetCard 6).filter fun S ↦
        0 < configJ50.injHomCount (H.induceSubtype S) ∨
          ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) := fun S hS ↦ by
    rcases mem_filter.mp hS with ⟨hSc, hiso⟩
    rcases isIso_iff.mp hiso.symm with ⟨φ⟩
    refine mem_filter.mpr ⟨hSc, ?_⟩
    rcases hQ with h5 | ⟨i, h6⟩
    · rcases embeds_iff.mp h5 with ⟨f, hf⟩
      exact Or.inl (pos_injHomCount_iff_embeds.mpr (φ.isInducedEmbed.isEmbed.comp hf).embeds)
    · rcases embeds_iff.mp h6 with ⟨f, hf⟩
      exact Or.inr ⟨i, pos_injHomCount_iff_embeds.mpr (φ.isInducedEmbed.isEmbed.comp hf).embeds⟩
  have hle : indCount Q H ≤ #(((univ : Finset V).powersetCard 6).filter fun S ↦
      0 < configJ50.injHomCount (H.induceSubtype S) ∨
        ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) := by
    rw [indCount_def, Fintype.card_fin]
    exact card_le_card hsub
  exact (Nat.cast_le.mpr hle).trans (hbound H hV hfree)

/-! ### 6. Six-vertex types $Q_0, \dots, Q_5$ and Fact 3.1 -/

/-- The six $6$-vertex $4$-uniform hypergraphs $Q_0, \dots, Q_5$ on `Fin 6` from Section 3.1
(`main.tex` L683–691). -/
@[expose]
def sixGraphQ : Fin 6 → UniformHypergraph 4 (Fin 6)
  | 0 =>
    { edges := ∅
      edge_card := by decide }
  | 1 =>
    { edges :=
        { {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5},
          {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5} }
      edge_card := by decide }
  | 2 =>
    { edges :=
        { {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5},
          {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5} }
      edge_card := by decide }
  | 3 =>
    { edges :=
        { {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5},
          {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5} }
      edge_card := by decide }
  | 4 =>
    { edges :=
        { {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 4},
          {0, 3, 4, 5}, {1, 2, 4, 5}, {1, 3, 4, 5} }
      edge_card := by decide }
  | 5 =>
    { edges :=
        { {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5},
          {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 4, 5}, {0, 3, 4, 5} }
      edge_card := by decide }

/-- Edge counts of $Q_0, \dots, Q_5$: `0, 10, 8, 6, 7, 9`. -/
theorem card_edges_sixGraphQ :
    #(sixGraphQ 0).edges = 0 ∧ #(sixGraphQ 1).edges = 10 ∧ #(sixGraphQ 2).edges = 8 ∧
    #(sixGraphQ 3).edges = 6 ∧ #(sixGraphQ 4).edges = 7 ∧ #(sixGraphQ 5).edges = 9 := by decide

private lemma edges_oddBipartite_two_fin6 (X Y : Finset (Fin 6)) :
    (oddBipartite 2 X Y).edges =
      ((X ∪ Y).powersetCard 4).filter fun e ↦ #(e ∩ X) % 2 = 1 := by
  rw [oddBipartite_def]
  simp only [Nat.odd_iff]

/-- Explicit odd-bipartite realization $Q_0 = \mathbb{B}_4^{\mathrm{odd}}(\varnothing, [6])$. -/
theorem sixGraphQ_zero_eq_oddBipartite :
    sixGraphQ 0 = oddBipartite 2 ∅ (univ : Finset (Fin 6)) := by
  apply UniformHypergraph.ext; rw [edges_oddBipartite_two_fin6]; decide

/-- Explicit odd-bipartite realization $Q_1 = \mathbb{B}_4^{\mathrm{odd}}(\{0\}, \{1,2,3,4,5\})$. -/
theorem sixGraphQ_one_eq_oddBipartite :
    sixGraphQ 1 = oddBipartite 2 {0} {1, 2, 3, 4, 5} := by
  apply UniformHypergraph.ext; rw [edges_oddBipartite_two_fin6]; decide

/-- Explicit odd-bipartite realization $Q_2 = \mathbb{B}_4^{\mathrm{odd}}(\{0,1\}, \{2,3,4,5\})$. -/
theorem sixGraphQ_two_eq_oddBipartite :
    sixGraphQ 2 = oddBipartite 2 {0, 1} {2, 3, 4, 5} := by
  apply UniformHypergraph.ext; rw [edges_oddBipartite_two_fin6]; decide

/-- Explicit odd-bipartite realization $Q_3 = \mathbb{B}_4^{\mathrm{odd}}(\{0,1,2\}, \{3,4,5\})$. -/
theorem sixGraphQ_three_eq_oddBipartite :
    sixGraphQ 3 = oddBipartite 2 {0, 1, 2} {3, 4, 5} := by
  apply UniformHypergraph.ext; rw [edges_oddBipartite_two_fin6]; decide

private lemma sixGraphQ_eq_oddBipartite_filter (i : Fin 4) :
    sixGraphQ ⟨i.1, by omega⟩ =
      oddBipartite 2 (univ.filter fun j : Fin 6 ↦ j.1 < i.1)
        (univ.filter fun j : Fin 6 ↦ i.1 ≤ j.1) := by
  fin_cases i <;> (apply UniformHypergraph.ext; rw [edges_oddBipartite_two_fin6]; decide)

/-- Each of $Q_0, Q_1, Q_2, Q_3$ is complete odd-bipartite. -/
theorem isCompleteOddBipartite_sixGraphQ_of_lt_four (i : Fin 4) :
    IsCompleteOddBipartite (sixGraphQ ⟨i.1, by omega⟩) := by
  rw [isCompleteOddBipartite_iff]
  refine ⟨univ.filter fun j : Fin 6 ↦ j.1 < i.1,
    univ.filter fun j : Fin 6 ↦ i.1 ≤ j.1,
    disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega, ?_, sixGraphQ_eq_oddBipartite_filter i⟩
  ext j
  simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact lt_or_ge j.1 i.1

/-- Every induced subhypergraph of a complete odd-bipartite $4$-graph is complete odd-bipartite. -/
theorem isCompleteOddBipartite_induceSubtype {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} (hH : IsCompleteOddBipartite H) (S : Finset V) :
    IsCompleteOddBipartite (H.induceSubtype S) := by
  rcases isCompleteOddBipartite_iff_parityLabeling.mp hH with ⟨χ, hχ⟩
  refine isCompleteOddBipartite_iff_parityLabeling.mpr ⟨fun s : S ↦ χ s.1, fun e he ↦ ?_⟩
  rw [mem_edges_induceSubtype_iff, hχ _ (by rwa [card_map]), sum_map]
  rfl

private lemma oddBipartite_isIso_of_card_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {X Y : Finset V} {A B : Finset W}
    (hXY_disj : Disjoint X Y) (hXY_univ : X ∪ Y = univ)
    (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = univ)
    (hcXA : #X = #A) (hcYB : #Y = #B) :
    (oddBipartite 2 X Y).IsIso (oddBipartite 2 A B) := by
  let eX : X ≃ A := Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcXA)
  let eY : Y ≃ B := Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcYB)
  have hmemY : ∀ v : V, v ∉ X → v ∈ Y := fun v hvX ↦
    (mem_union.mp (hXY_univ ▸ mem_univ v)).resolve_left hvX
  have hmemB : ∀ w : W, w ∉ A → w ∈ B := fun w hwA ↦
    (mem_union.mp (hAB_univ ▸ mem_univ w)).resolve_left hwA
  let φ : V ≃ W :=
    { toFun := fun v ↦ if hv : v ∈ X then (eX ⟨v, hv⟩).1 else (eY ⟨v, hmemY v hv⟩).1
      invFun := fun w ↦ if hw : w ∈ A then (eX.symm ⟨w, hw⟩).1 else (eY.symm ⟨w, hmemB w hw⟩).1
      left_inv := fun v ↦ by
        by_cases hv : v ∈ X
        · simp [hv, (eX ⟨v, hv⟩).2]
        · simp [hv, disjoint_right.mp hAB_disj (eY ⟨v, hmemY v hv⟩).2]
      right_inv := fun w ↦ by
        by_cases hw : w ∈ A
        · simp [hw, (eX.symm ⟨w, hw⟩).2]
        · simp [hw, disjoint_right.mp hXY_disj (eY.symm ⟨w, hmemB w hw⟩).2] }
  have hφX : ∀ v : V, φ v ∈ A ↔ v ∈ X := fun v ↦ by
    dsimp only [φ, Equiv.coe_fn_mk]
    split_ifs with hv
    · exact ⟨fun _ ↦ hv, fun _ ↦ (eX ⟨v, hv⟩).2⟩
    · exact ⟨fun hA ↦ absurd hA (disjoint_right.mp hAB_disj (eY ⟨v, hmemY v hv⟩).2),
        fun hX ↦ absurd hX hv⟩
  refine isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩
  rw [mem_oddBipartite_edges_iff, mem_oddBipartite_edges_iff, hXY_univ, hAB_univ]
  have hinter : #(e.map φ.toEmbedding ∩ A) = #(e ∩ X) :=
    card_bij (fun w _ ↦ φ.symm w)
      (fun w hw ↦ by
        rcases mem_inter.mp hw with ⟨hwe, hwA⟩
        rcases mem_map.mp hwe with ⟨v, hv, rfl⟩
        exact mem_inter.mpr ⟨by simpa using hv, by simpa using (hφX v).mp hwA⟩)
      (fun _ _ _ _ h ↦ φ.symm.injective h)
      (fun v hv ↦ ⟨φ v, mem_inter.mpr ⟨mem_map_of_mem φ.toEmbedding (mem_inter.mp hv).1,
        (hφX v).mpr (mem_inter.mp hv).2⟩, φ.symm_apply_apply v⟩)
  rw [card_map, hinter]
  exact ⟨fun ⟨_, hc, ho⟩ ↦ ⟨subset_univ _, hc, ho⟩, fun ⟨_, hc, ho⟩ ↦ ⟨subset_univ _, hc, ho⟩⟩

/-- **Fact 3.1**: a $6$-vertex $4$-uniform
hypergraph `G` is complete odd-bipartite if and only if it is isomorphic to one of
$Q_0, Q_1, Q_2, Q_3$. -/
theorem isCompleteOddBipartite_iff_isIso_sixGraphQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V} (hV : Fintype.card V = 6) :
    IsCompleteOddBipartite G ↔ ∃ i : Fin 4, G.IsIso (sixGraphQ ⟨i.1, by omega⟩) := by
  refine ⟨fun hG ↦ ?_, fun ⟨i, hiso⟩ ↦
    (isCompleteOddBipartite_sixGraphQ_of_lt_four i).of_isIso hiso.symm⟩
  rcases isCompleteOddBipartite_iff.mp hG with ⟨X, Y, hdisj, hunion, rfl⟩
  have hsum : #X + #Y = 6 := by rw [← card_union_of_disjoint hdisj, hunion, card_univ, hV]
  have hpair : ∃ X' Y' : Finset V, Disjoint X' Y' ∧ X' ∪ Y' = univ ∧ #X' ≤ 3 ∧
      oddBipartite 2 X Y = oddBipartite 2 X' Y' := by
    by_cases hX3 : #X ≤ 3
    · exact ⟨X, Y, hdisj, hunion, hX3, rfl⟩
    · exact ⟨Y, X, hdisj.symm, union_comm X Y ▸ hunion, by omega, oddBipartite_comm 2 hdisj⟩
  rcases hpair with ⟨X', Y', hdisj', hunion', hX'3, hEq⟩
  rw [hEq]
  have hsum' : #X' + #Y' = 6 := by rw [← card_union_of_disjoint hdisj', hunion', card_univ, hV]
  let i : Fin 4 := ⟨#X', by omega⟩
  refine ⟨i, ?_⟩
  rw [sixGraphQ_eq_oddBipartite_filter i]
  let A : Finset (Fin 6) := univ.filter fun j : Fin 6 ↦ j.1 < i.1
  let B : Finset (Fin 6) := univ.filter fun j : Fin 6 ↦ i.1 ≤ j.1
  have hAB_disj : Disjoint A B := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hAB_univ : A ∪ B = univ := by
    ext j; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge j.1 i.1
  have hcA : #A = #X' :=
    (card_bij (fun j _ ↦ j.1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := mem_range.mp hm; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩)).trans (card_range #X')
  have hcB : #B = #Y' := by
    have hAB_sum : #A + #B = 6 := by
      rw [← card_union_of_disjoint hAB_disj, hAB_univ, card_univ, Fintype.card_fin]
    omega
  exact oddBipartite_isIso_of_card_eq hdisj' hunion' hAB_disj hAB_univ hcA.symm hcB.symm

/-- Every induced $6$-vertex subhypergraph of a complete odd-bipartite $4$-graph is isomorphic to
one of $Q_0, Q_1, Q_2, Q_3$. -/
theorem induceSubtype_isIso_sixGraphQ_of_isCompleteOddBipartite {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph 4 V} (hH : IsCompleteOddBipartite H)
    {S : Finset V} (hS : #S = 6) :
    ∃ i : Fin 4, (H.induceSubtype S).IsIso (sixGraphQ ⟨i.1, by omega⟩) :=
  (isCompleteOddBipartite_iff_isIso_sixGraphQ (by simpa [Fintype.card_coe] using hS)).mp
    (isCompleteOddBipartite_induceSubtype hH S)

/-- The configuration $Q_4$ (`7` edges) is not complete odd-bipartite. -/
theorem not_isCompleteOddBipartite_sixGraphQ_four : ¬ IsCompleteOddBipartite (sixGraphQ 4) := by
  intro h
  rcases (isCompleteOddBipartite_iff_isIso_sixGraphQ (Fintype.card_fin 6)).mp h with ⟨i, hiso⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hcard := φ.card_edges_eq
  rw [card_edges_sixGraphQ.2.2.2.2.1] at hcard
  revert hcard
  fin_cases i <;> decide

/-- The configuration $Q_5$ (`9` edges) is not complete odd-bipartite. -/
theorem not_isCompleteOddBipartite_sixGraphQ_five : ¬ IsCompleteOddBipartite (sixGraphQ 5) := by
  intro h
  rcases (isCompleteOddBipartite_iff_isIso_sixGraphQ (Fintype.card_fin 6)).mp h with ⟨i, hiso⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hcard := φ.card_edges_eq
  rw [card_edges_sixGraphQ.2.2.2.2.2] at hcard
  revert hcard
  fin_cases i <;> decide

end Papers.arxiv_2606_22828
