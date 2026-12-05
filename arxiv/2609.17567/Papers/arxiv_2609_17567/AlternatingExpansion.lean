module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Xu Yang, "Exact
   three-component covers in 2-coloured random bipartite graphs", arXiv:2609.17567,
   https://arxiv.org/abs/2609.17567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_17567/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_17567.CrossingsAndComponents
public import Papers.arxiv_2609_17567.MonochromaticCover
public import Papers.arxiv_2609_17567.SmallComplementAndExtremal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2609_17567.UniformLognExpansion

/-!
# Alternating Common-Neighbourhood Expansion and Case 3

This module formalizes Case 3 (`|A₁ᶜ| ≥ |B₁ᶜ| ≥ 2s₀`) of the proof of Theorem 1.1 from
Xiao-Chuan Liu and Xu Yang's paper *"Exact three-component covers in 2-coloured random bipartite
graphs"* (`arXiv:2609.17567`):

1. **Alternating expansion helper**: `card_lt_of_union_codegree_subset` shows that if every common
   neighbourhood `N(x) ∩ N(t)` (`x ∈ {x_0}`, `t ∈ T`) lands inside a set `U` bounded by
   `100 * √(n log n)`, then `|T| * ω / 2 ≤ |U|` (or more strongly `20 * |T| < |U|` for `ω ≥ 400`).
2. **Case 3 decomposition and Claim**: starting from a blue component `comp` with
   `200 * √(n log n) ≤ |B₁ᶜ| ≤ |A₁ᶜ|`, we construct red components `R` and `R'` and, when
   `R ≠ R'` and `X, Y ≠ ∅`, a blue component `R''` satisfying `X ⊆ leftSide R' ∪ leftSide R''`
   and `Y ⊆ rightSide R ∪ rightSide R''`.
3. **Subcases 3.1, 3.2, and 3.3 (3.3.1 & 3.3.2)**:
   `exists_three_cover_of_both_large_complements` handles all subcases (using bipartition-swap
   symmetry to assume `P₁ ≠ ∅` and `Q₁ = ∅` in Case 3.3).

## Main declarations

- `Papers.arxiv_2609_17567.exists_three_cover_of_both_large_complements`

## Source correspondence

`3cps725.tex`, Section "Proof of the Theorem":
- Case 3, Claim, Case (3.1), Case (3.2), Case (3.3), Case (3.3.1), and Case (3.3.2):
  `Papers.arxiv_2609_17567.exists_three_cover_of_both_large_complements`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open SimpleGraph

section AlternatingExpansion

private lemma log_gt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma sqrt_n_log_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sqrt (n * Real.log n) :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans (log_gt_one_of_three_le hn)))

private lemma growth_from_common_neighborhoods_inl {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)}
    {ω : ℝ} (hω : 400 ≤ ω)
    (hexp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    {x' : Fin n} {T U : Finset (Fin n)}
    (hx' : x' ∉ T) (hT : T.Nonempty)
    (hU_sub : ∀ x ∈ T,
      G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x) ⊆ Sum.inr '' (U : Set (Fin n)))
    (hU_bound : (U.card : ℝ) < 200 * Real.sqrt (n * Real.log n)) :
    (T.card : ℝ) * (ω / 2) ≤ (U.card : ℝ) ∧ 200 * (T.card : ℝ) ≤ (U.card : ℝ) := by
  have hsub : (⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)) ⊆
      Sum.inr '' (U : Set (Fin n)) := by
    intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨x, hxT, hxv⟩ := hv
    exact hU_sub x hxT hxv
  have hncard :
      ((⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
        (U.card : ℝ) := by
    have hnat :
        (⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard ≤ U.card := by
      calc (⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard
          ≤ (Sum.inr '' (U : Set (Fin n))).ncard :=
            Set.ncard_le_ncard hsub ((U.finite_toSet).image Sum.inr)
        _ = (U : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inr_injective
        _ = U.card := Set.ncard_coe_finset U
    exact_mod_cast hnat
  have hω0 : 0 ≤ ω := by linarith
  have hlow := (union_codegree_lower_bound_of_lognExpanding_inl hn hω0 hexp_inl hx' hT).trans
    hncard
  have hlog : 1 < Real.log n := log_gt_one_of_three_le hn
  rcases min_cases ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hlow
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have hmul : (T.card : ℝ) * (ω / 2) ≤ (T.card : ℝ) * Real.log n * ω := by
      have h1 : ω / 2 ≤ Real.log n * ω := by nlinarith
      nlinarith
    have hmul2 : 200 * (T.card : ℝ) ≤ (T.card : ℝ) * (ω / 2) := by nlinarith
    exact ⟨hmul.trans hlow, hmul2.trans (hmul.trans hlow)⟩
  · rw [hmin] at hlow
    exfalso
    have hrpos : 0 < Real.sqrt (n * Real.log n) := sqrt_n_log_pos hn
    nlinarith

private lemma growth_from_common_neighborhoods_inr {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)}
    {ω : ℝ} (hω : 400 ≤ ω)
    (hexp_inr : ∀ y' : Fin n, ∀ T : Finset (Fin n),
      y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (T.card : ℝ) * Real.log n * ω ≤
        ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))
    {y' : Fin n} {T U : Finset (Fin n)}
    (hy' : y' ∉ T) (hT : T.Nonempty)
    (hU_sub : ∀ y ∈ T,
      G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y) ⊆ Sum.inl '' (U : Set (Fin n)))
    (hU_bound : (U.card : ℝ) < 200 * Real.sqrt (n * Real.log n)) :
    (T.card : ℝ) * (ω / 2) ≤ (U.card : ℝ) ∧ 200 * (T.card : ℝ) ≤ (U.card : ℝ) := by
  have hsub : (⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)) ⊆
      Sum.inl '' (U : Set (Fin n)) := by
    intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨y, hyT, hyv⟩ := hv
    exact hU_sub y hyT hyv
  have hncard :
      ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ) ≤
        (U.card : ℝ) := by
    have hnat :
        (⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard ≤ U.card := by
      calc (⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard
          ≤ (Sum.inl '' (U : Set (Fin n))).ncard :=
            Set.ncard_le_ncard hsub ((U.finite_toSet).image Sum.inl)
        _ = (U : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inl_injective
        _ = U.card := Set.ncard_coe_finset U
    exact_mod_cast hnat
  have hω0 : 0 ≤ ω := by linarith
  have hlow := (union_codegree_lower_bound_of_lognExpanding_inr hn hω0 hexp_inr hy' hT).trans
    hncard
  have hlog : 1 < Real.log n := log_gt_one_of_three_le hn
  rcases min_cases ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hlow
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have hmul : (T.card : ℝ) * (ω / 2) ≤ (T.card : ℝ) * Real.log n * ω := by
      have h1 : ω / 2 ≤ Real.log n * ω := by nlinarith
      nlinarith
    have hmul2 : 200 * (T.card : ℝ) ≤ (T.card : ℝ) * (ω / 2) := by nlinarith
    exact ⟨hmul.trans hlow, hmul2.trans (hmul.trans hlow)⟩
  · rw [hmin] at hlow
    exfalso
    have hrpos : 0 < Real.sqrt (n * Real.log n) := sqrt_n_log_pos hn
    nlinarith

private lemma exists_mem_neighborSet_inr_avoiding_three {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {x : Fin n} {S₁ S₂ S₃ : Finset (Fin n)} {D : ℝ}
    (hdeg : D < ((G.neighborSet (Sum.inl x)).ncard : ℝ))
    (hS : (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) ≤ D) :
    ∃ y : Fin n, y ∉ S₁ ∧ y ∉ S₂ ∧ y ∉ S₃ ∧ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let bad := S₁ ∪ S₂ ∪ S₃
  have hbad_card : bad.card ≤ S₁.card + S₂.card + S₃.card := by
    calc bad.card
        ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le (S₁ ∪ S₂) S₃
      _ ≤ S₁.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le S₁ S₂) _
  have hbad : (bad.card : ℝ) ≤ D := by
    have hcast : (bad.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
      exact_mod_cast hbad_card
    linarith
  by_contra! hnone
  have hsub : G.neighborSet (Sum.inl x) ⊆ Sum.inr '' (bad : Set (Fin n)) := by
    intro v hv
    obtain ⟨y, rfl, hadj⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv
    refine ⟨y, Finset.mem_coe.mpr ?_, rfl⟩
    by_contra hy_bad
    have h1 : y ∉ S₁ := fun h ↦ hy_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have h2 : y ∉ S₂ := fun h ↦ hy_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have h3 : y ∉ S₃ := fun h ↦ hy_bad (Finset.mem_union_right _ h)
    exact hnone y h1 h2 h3 hadj
  have hncard : (G.neighborSet (Sum.inl x)).ncard ≤ bad.card := by
    calc (G.neighborSet (Sum.inl x)).ncard
        ≤ (Sum.inr '' (bad : Set (Fin n))).ncard :=
          Set.ncard_le_ncard hsub ((bad.finite_toSet).image Sum.inr)
      _ = (bad : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inr_injective
      _ = bad.card := Set.ncard_coe_finset bad
  have hcast : ((G.neighborSet (Sum.inl x)).ncard : ℝ) ≤ (bad.card : ℝ) := by
    exact_mod_cast hncard
  linarith

private lemma exists_mem_neighborSet_inl_avoiding_three {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {y : Fin n} {S₁ S₂ S₃ : Finset (Fin n)} {D : ℝ}
    (hdeg : D < ((G.neighborSet (Sum.inr y)).ncard : ℝ))
    (hS : (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) ≤ D) :
    ∃ x : Fin n, x ∉ S₁ ∧ x ∉ S₂ ∧ x ∉ S₃ ∧ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let bad := S₁ ∪ S₂ ∪ S₃
  have hbad_card : bad.card ≤ S₁.card + S₂.card + S₃.card := by
    calc bad.card
        ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le (S₁ ∪ S₂) S₃
      _ ≤ S₁.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le S₁ S₂) _
  have hbad : (bad.card : ℝ) ≤ D := by
    have hcast : (bad.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
      exact_mod_cast hbad_card
    linarith
  by_contra! hnone
  have hsub : G.neighborSet (Sum.inr y) ⊆ Sum.inl '' (bad : Set (Fin n)) := by
    intro v hv
    obtain ⟨x, rfl, hadj⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hv
    refine ⟨x, Finset.mem_coe.mpr ?_, rfl⟩
    by_contra hx_bad
    have h1 : x ∉ S₁ := fun h ↦ hx_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have h2 : x ∉ S₂ := fun h ↦ hx_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have h3 : x ∉ S₃ := fun h ↦ hx_bad (Finset.mem_union_right _ h)
    exact hnone x h1 h2 h3 hadj
  have hncard : (G.neighborSet (Sum.inr y)).ncard ≤ bad.card := by
    calc (G.neighborSet (Sum.inr y)).ncard
        ≤ (Sum.inl '' (bad : Set (Fin n))).ncard :=
          Set.ncard_le_ncard hsub ((bad.finite_toSet).image Sum.inl)
      _ = (bad : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inl_injective
      _ = bad.card := Set.ncard_coe_finset bad
  have hcast : ((G.neighborSet (Sum.inr y)).ncard : ℝ) ≤ (bad.card : ℝ) := by
    exact_mod_cast hncard
  linarith

private lemma case3_aux_P1_nonempty {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hcod_inl : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).Nonempty)
    {ω : ℝ} (hω : 400 ≤ ω)
    (hexp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    (hexp_inr : ∀ y' : Fin n, ∀ T : Finset (Fin n),
      y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (T.card : ℝ) * Real.log n * ω ≤
        ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) (hcomp : comp.1 = true)
    (R R' R'' : MonochromaticComponent C) (hR : R.1 = false) (hR' : R'.1 = false)
    (hR'' : R''.1 = true) (hRR' : R ≠ R')
    (X Y P₁ Q₁ P₂ Q₂ A₂ B₂ : Finset (Fin n))
    (hA₂ : A₂ = (Finset.univ \ leftSide comp) ∩ leftSide R)
    (hB₂ : B₂ = (Finset.univ \ rightSide comp) ∩ rightSide R')
    (hP₁ : P₁ = leftSide comp \ leftSide R')
    (hQ₁ : Q₁ = rightSide comp \ rightSide R)
    (hX : X = (Finset.univ \ leftSide comp) \ leftSide R)
    (hY : Y = (Finset.univ \ rightSide comp) \ rightSide R')
    (hP₂ : P₂ = A₂ \ leftSide R'')
    (hQ₂ : Q₂ = B₂ \ rightSide R'')
    (hQ₁_empty : Q₁ = ∅)
    (hP₁_ne : P₁.Nonempty)
    (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty)
    (hY_bound : (Y.card : ℝ) ≤ Real.sqrt (n * Real.log n))
    (hP₂_bound : (P₂.card : ℝ) ≤ Real.sqrt (n * Real.log n))
    (hQ₂_bound : (Q₂.card : ℝ) ≤ Real.sqrt (n * Real.log n))
    (hclaimX : X ⊆ leftSide R' ∪ leftSide R'')
    (hclaimY : Y ⊆ rightSide R ∪ rightSide R'') :
    HasMonochromaticCover G C 3 := by
  classical
  have hr : 0 < Real.sqrt (n * Real.log n) := sqrt_n_log_pos hn
  have hB₁_sub_R : rightSide comp ⊆ rightSide R := by
    intro y hy
    by_contra hyR
    have hyQ₁ : y ∈ Q₁ := hQ₁ ▸ Finset.mem_sdiff.mpr ⟨hy, hyR⟩
    rw [hQ₁_empty] at hyQ₁
    exact absurd hyQ₁ (Finset.notMem_empty _)
  have hP₁X_disj : Disjoint P₁ X := by
    rw [Finset.disjoint_left]
    intro x hxP hxX
    rw [hP₁, Finset.mem_sdiff] at hxP
    rw [hX, Finset.mem_sdiff, Finset.mem_sdiff] at hxX
    exact hxX.1.2 hxP.1
  have h_common_px_sub_Y : ∀ p ∈ P₁, ∀ x ∈ X,
      G.neighborSet (Sum.inl p) ∩ G.neighborSet (Sum.inl x) ⊆ Sum.inr '' (Y : Set (Fin n)) := by
    intro p hp x hx v hv
    obtain ⟨y, rfl, hadj_py⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv.1
    obtain ⟨y', hy'eq, hadj_xy⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv.2
    cases hy'eq
    refine ⟨y, Finset.mem_coe.mpr ?_, rfl⟩
    rw [hY, Finset.mem_sdiff, Finset.mem_sdiff]
    have hyB₁ : y ∉ rightSide comp := by
      intro hy_mem
      have hyR : y ∈ rightSide R := hB₁_sub_R hy_mem
      have hxn : x ∉ leftSide comp := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hX ▸ hx)).1).2
      have hcol : C.get (Sum.inl x) (Sum.inr y) hadj_xy = false := by
        simpa [hcomp] using
          color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hy_mem hadj_xy
      have hadjR : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
        (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_xy, hcol⟩
      have hxR : x ∈ leftSide R := by
        rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR
        cases R with
        | mk cR KR =>
          dsimp only at hR
          subst hR
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans hyR
      exact (Finset.mem_sdiff.mp (hX ▸ hx)).2 hxR
    have hyR' : y ∉ rightSide R' := by
      intro hy_mem
      have hpA₁ : p ∈ leftSide comp := (Finset.mem_sdiff.mp (hP₁ ▸ hp)).1
      have hpR' : p ∉ leftSide R' := (Finset.mem_sdiff.mp (hP₁ ▸ hp)).2
      have hcol : C.get (Sum.inl p) (Sum.inr y) hadj_py = false := by
        simpa [hcomp] using color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hpA₁ hyB₁ hadj_py
      have hadjR' : (C.labelGraph false).Adj (Sum.inl p) (Sum.inr y) :=
        (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_py, hcol⟩
      have hp_in_R' : p ∈ leftSide R' := by
        rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hy_mem
        cases R' with
        | mk cR' KR' =>
          dsimp only at hR'
          subst hR'
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR'.reachable).trans hy_mem
      exact hpR' hp_in_R'
    exact ⟨⟨Finset.mem_univ y, hyB₁⟩, hyR'⟩
  have hY_gt_P1X : ((P₁ ∪ X).card : ℝ) * (ω / 4) ≤ (Y.card : ℝ) ∧
      100 * ((P₁ ∪ X).card : ℝ) ≤ (Y.card : ℝ) := by
    have hY200 : (Y.card : ℝ) < 200 * Real.sqrt (n * Real.log n) := by linarith
    have hunion_card : (P₁ ∪ X).card = P₁.card + X.card := Finset.card_union_of_disjoint hP₁X_disj
    by_cases hhalf : X.card ≤ P₁.card
    · obtain ⟨x₀, hx₀⟩ := hX_ne
      have hx₀P₁ : x₀ ∉ P₁ := Finset.disjoint_right.mp hP₁X_disj hx₀
      have hgrowth := growth_from_common_neighborhoods_inl hn hω hexp_inl hx₀P₁ hP₁_ne
        (fun p hp ↦ by
          rw [Set.inter_comm]
          exact h_common_px_sub_Y p hp x₀ hx₀)
        hY200
      have hcard_le : ((P₁ ∪ X).card : ℝ) ≤ 2 * (P₁.card : ℝ) := by
        have hnat : (P₁ ∪ X).card ≤ 2 * P₁.card := by omega
        exact_mod_cast hnat
      constructor
      · have hmul : ((P₁ ∪ X).card : ℝ) * (ω / 4) ≤ (P₁.card : ℝ) * (ω / 2) := by nlinarith
        exact hmul.trans hgrowth.1
      · have hmul : 100 * ((P₁ ∪ X).card : ℝ) ≤ 200 * (P₁.card : ℝ) := by linarith
        exact hmul.trans hgrowth.2
    · push Not at hhalf
      obtain ⟨p₀, hp₀⟩ := hP₁_ne
      have hp₀X : p₀ ∉ X := Finset.disjoint_left.mp hP₁X_disj hp₀
      have hgrowth := growth_from_common_neighborhoods_inl hn hω hexp_inl hp₀X hX_ne
        (fun x hx ↦ h_common_px_sub_Y p₀ hp₀ x hx) hY200
      have hcard_le : ((P₁ ∪ X).card : ℝ) ≤ 2 * (X.card : ℝ) := by
        have hnat : (P₁ ∪ X).card ≤ 2 * X.card := by omega
        exact_mod_cast hnat
      constructor
      · have hmul : ((P₁ ∪ X).card : ℝ) * (ω / 4) ≤ (X.card : ℝ) * (ω / 2) := by nlinarith
        exact hmul.trans hgrowth.1
      · have hmul : 100 * ((P₁ ∪ X).card : ℝ) ≤ 200 * (X.card : ℝ) := by linarith
        exact hmul.trans hgrowth.2
  have hX_lt_Y : 100 * (X.card : ℝ) ≤ (Y.card : ℝ) := by
    have h1 : (X.card : ℝ) ≤ ((P₁ ∪ X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.subset_union_right
    linarith [hY_gt_P1X.2]
  by_cases hQ₂_ne : Q₂.Nonempty
  · exfalso
    let U : Finset (Fin n) := P₂ ∪ X
    let V : Finset (Fin n) := Q₂ ∪ Y
    have hU200 : (U.card : ℝ) < 200 * Real.sqrt (n * Real.log n) := by
      have h1 : U.card ≤ P₂.card + X.card := Finset.card_union_le _ _
      have h2 : (U.card : ℝ) ≤ (P₂.card : ℝ) + (X.card : ℝ) := by exact_mod_cast h1
      linarith
    have hV200 : (V.card : ℝ) < 200 * Real.sqrt (n * Real.log n) := by
      have h1 : V.card ≤ Q₂.card + Y.card := Finset.card_union_le _ _
      have h2 : (V.card : ℝ) ≤ (Q₂.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast h1
      linarith
    have hcommon_qy_sub_U : ∀ q ∈ Q₂, ∀ y ∈ Y,
        G.neighborSet (Sum.inr q) ∩ G.neighborSet (Sum.inr y) ⊆ Sum.inl '' (U : Set (Fin n)) := by
      intro q hq y hy v hv
      obtain ⟨x, rfl, hadj_qx⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hv.1
      obtain ⟨x', hx'eq, hadj_yx⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hv.2
      cases hx'eq
      refine ⟨x, Finset.mem_coe.mpr ?_, rfl⟩
      by_cases hxA₁ : x ∈ leftSide comp
      · exfalso
        have hyB₁ : y ∉ rightSide comp := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hY ▸ hy)).1).2
        have hqB₁ : q ∉ rightSide comp :=
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hB₂ ▸ (Finset.mem_sdiff.mp (hQ₂ ▸ hq)).1)).1).2
        have hqR' : q ∈ rightSide R' :=
          (Finset.mem_inter.mp (hB₂ ▸ (Finset.mem_sdiff.mp (hQ₂ ▸ hq)).1)).2
        have hyR' : y ∉ rightSide R' := (Finset.mem_sdiff.mp (hY ▸ hy)).2
        have hcol_qx : C.get (Sum.inl x) (Sum.inr q) hadj_qx = false := by
          simpa [hcomp] using
            color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hxA₁ hqB₁ hadj_qx
        have hcol_yx : C.get (Sum.inl x) (Sum.inr y) hadj_yx = false := by
          simpa [hcomp] using
            color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hxA₁ hyB₁ hadj_yx
        have ha₁ : (C.labelGraph false).Adj (Sum.inr y) (Sum.inl x) :=
          SimpleGraph.adj_symm _
            ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_yx, hcol_yx⟩)
        have ha₂ : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr q) :=
          (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_qx, hcol_qx⟩
        apply hyR'
        rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hqR'
        cases R' with
        | mk cR' KR' =>
          dsimp only at hR'
          subst hR'
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (ha₁.reachable.trans ha₂.reachable)).trans hqR'
      · by_cases hxR : x ∈ leftSide R
        · have hxA₂ : x ∈ A₂ :=
            hA₂ ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA₁⟩, hxR⟩
          have hqB₂ : q ∈ B₂ := (Finset.mem_sdiff.mp (hQ₂ ▸ hq)).1
          have hqR'' : q ∉ rightSide R'' := (Finset.mem_sdiff.mp (hQ₂ ▸ hq)).2
          have hqR' : q ∈ rightSide R' := (Finset.mem_inter.mp (hB₂ ▸ hqB₂)).2
          have hcol_qx : C.get (Sum.inl x) (Sum.inr q) hadj_qx = true := by
            simpa [hR, hR'] using
              color_eq_not_of_mem_leftSide_of_mem_rightSide_of_ne hR hR' hRR' hxR hqR' hadj_qx
          have hx_not_R'' : x ∉ leftSide R'' := by
            intro hxR''
            apply hqR''
            have hadj_t : (C.labelGraph true).Adj (Sum.inl x) (Sum.inr q) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_qx, hcol_qx⟩
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR''
            cases R'' with
            | mk cR'' KR'' =>
              dsimp only at hR''
              subst hR''
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_t.reachable).symm.trans hxR''
          exact Finset.mem_union_left _ (hP₂ ▸ Finset.mem_sdiff.mpr ⟨hxA₂, hx_not_R''⟩)
        · exact Finset.mem_union_right _
            (hX ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA₁⟩, hxR⟩)
    have hcommon_px_sub_V : ∀ p ∈ P₂, ∀ x ∈ X,
        G.neighborSet (Sum.inl p) ∩ G.neighborSet (Sum.inl x) ⊆ Sum.inr '' (V : Set (Fin n)) := by
      intro p hp x hx v hv
      obtain ⟨y, rfl, hadj_py⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv.1
      obtain ⟨y', hy'eq, hadj_xy⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv.2
      cases hy'eq
      refine ⟨y, Finset.mem_coe.mpr ?_, rfl⟩
      by_cases hyB₁ : y ∈ rightSide comp
      · exfalso
        have hxn : x ∉ leftSide comp := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hX ▸ hx)).1).2
        have hxR : x ∉ leftSide R := (Finset.mem_sdiff.mp (hX ▸ hx)).2
        have hyR : y ∈ rightSide R := hB₁_sub_R hyB₁
        have hcol : C.get (Sum.inl x) (Sum.inr y) hadj_xy = false := by
          simpa [hcomp] using
            color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hyB₁ hadj_xy
        have hadjR : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
          (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_xy, hcol⟩
        apply hxR
        rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR
        cases R with
        | mk cR KR =>
          dsimp only at hR
          subst hR
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans hyR
      · by_cases hyR' : y ∈ rightSide R'
        · have hyB₂ : y ∈ B₂ :=
            hB₂ ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB₁⟩, hyR'⟩
          have hpA₂ : p ∈ A₂ := (Finset.mem_sdiff.mp (hP₂ ▸ hp)).1
          have hpR'' : p ∉ leftSide R'' := (Finset.mem_sdiff.mp (hP₂ ▸ hp)).2
          have hpR : p ∈ leftSide R := (Finset.mem_inter.mp (hA₂ ▸ hpA₂)).2
          have hcol_py : C.get (Sum.inl p) (Sum.inr y) hadj_py = true := by
            simpa [hR, hR'] using
              color_eq_not_of_mem_leftSide_of_mem_rightSide_of_ne hR hR' hRR' hpR hyR' hadj_py
          have hy_not_R'' : y ∉ rightSide R'' := by
            intro hyR''
            apply hpR''
            have hadj_t : (C.labelGraph true).Adj (Sum.inl p) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_py, hcol_py⟩
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR''
            cases R'' with
            | mk cR'' KR'' =>
              dsimp only at hR''
              subst hR''
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_t.reachable).trans hyR''
          exact Finset.mem_union_left _ (hQ₂ ▸ Finset.mem_sdiff.mpr ⟨hyB₂, hy_not_R''⟩)
        · exact Finset.mem_union_right _
            (hY ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB₁⟩, hyR'⟩)
    obtain ⟨q₀, hq₀⟩ := hQ₂_ne
    have hq₀Y : q₀ ∉ Y := by
      have hq₀R' : q₀ ∈ rightSide R' :=
        (Finset.mem_inter.mp (hB₂ ▸ (Finset.mem_sdiff.mp (hQ₂ ▸ hq₀)).1)).2
      intro hq₀_in_Y
      exact (Finset.mem_sdiff.mp (hY ▸ hq₀_in_Y)).2 hq₀R'
    have hU_ge_Y := growth_from_common_neighborhoods_inr hn hω hexp_inr hq₀Y hY_ne
      (fun y hy ↦ hcommon_qy_sub_U q₀ hq₀ y hy) hU200
    have hU_le : (U.card : ℝ) ≤ (P₂.card : ℝ) + (X.card : ℝ) := by
      exact_mod_cast Finset.card_union_le P₂ X
    have hP₂_ge_100Y : 100 * (Y.card : ℝ) ≤ (P₂.card : ℝ) := by linarith
    have hP₂_ne : P₂.Nonempty := by
      rw [← Finset.card_pos]
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
      have hP₂pos : (0 : ℝ) < (P₂.card : ℝ) := by linarith
      exact Nat.cast_pos.mp hP₂pos
    obtain ⟨x₀, hx₀⟩ := hX_ne
    have hx₀P₂ : x₀ ∉ P₂ := by
      have hx₀R : x₀ ∉ leftSide R := (Finset.mem_sdiff.mp (hX ▸ hx₀)).2
      intro hx₀_in_P₂
      exact hx₀R (Finset.mem_inter.mp (hA₂ ▸ (Finset.mem_sdiff.mp (hP₂ ▸ hx₀_in_P₂)).1)).2
    have hV_ge_P₂ := growth_from_common_neighborhoods_inl hn hω hexp_inl hx₀P₂ hP₂_ne
      (fun p hp ↦ by rw [Set.inter_comm]; exact hcommon_px_sub_V p hp x₀ hx₀) hV200
    have hV_le : (V.card : ℝ) ≤ (Q₂.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Q₂ Y
    have hQ₂_ge_100P₂ : 100 * (P₂.card : ℝ) ≤ (Q₂.card : ℝ) := by linarith
    obtain ⟨y₀, hy₀⟩ := hY_ne
    have hy₀Q₂ : y₀ ∉ Q₂ := by
      have hy₀R' : y₀ ∉ rightSide R' := (Finset.mem_sdiff.mp (hY ▸ hy₀)).2
      intro hy₀_in_Q₂
      exact hy₀R' (Finset.mem_inter.mp (hB₂ ▸ (Finset.mem_sdiff.mp (hQ₂ ▸ hy₀_in_Q₂)).1)).2
    have hQ₂_ne_set : Q₂.Nonempty := by
      rw [← Finset.card_pos]
      have hP₂pos : (0 : ℝ) < (P₂.card : ℝ) := Nat.cast_pos.mpr hP₂_ne.card_pos
      have hQ₂pos : (0 : ℝ) < (Q₂.card : ℝ) := by linarith
      exact Nat.cast_pos.mp hQ₂pos
    have hU_ge_Q₂ := growth_from_common_neighborhoods_inr hn hω hexp_inr hy₀Q₂ hQ₂_ne_set
      (fun q hq ↦ by
        rw [Set.inter_comm]
        exact hcommon_qy_sub_U q hq y₀ hy₀)
      hU200
    have hP₂pos : (0 : ℝ) < (P₂.card : ℝ) := Nat.cast_pos.mpr hP₂_ne.card_pos
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ₂_ne
    have hB₂_sub_R'' : B₂ ⊆ rightSide R'' := by
      intro y hy
      by_contra hyR''
      have hyQ₂ : y ∈ Q₂ := hQ₂ ▸ Finset.mem_sdiff.mpr ⟨hy, hyR''⟩
      rw [hQ₂_ne] at hyQ₂
      exact absurd hyQ₂ (Finset.notMem_empty _)
    have hcover_if_X_R'' : X ⊆ leftSide R'' → HasMonochromaticCover G C 3 := by
      intro hXR''
      refine hasMonochromaticCover_three_of_mem comp R R'' fun v ↦ ?_
      rcases v with x | y
      · by_cases hx₁ : x ∈ leftSide comp
        · exact Or.inl (mem_leftSide.mp hx₁)
        · by_cases hxR : x ∈ leftSide R
          · exact Or.inr (Or.inl (mem_leftSide.mp hxR))
          · exact Or.inr (Or.inr (mem_leftSide.mp (hXR''
              (hX ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₁⟩, hxR⟩))))
      · by_cases hy₁ : y ∈ rightSide comp
        · exact Or.inl (mem_rightSide.mp hy₁)
        · by_cases hyR' : y ∈ rightSide R'
          · exact Or.inr (Or.inr (mem_rightSide.mp (hB₂_sub_R''
              (hB₂ ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy₁⟩, hyR'⟩))))
          · have hyY : y ∈ Y := hY ▸ Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy₁⟩, hyR'⟩
            rcases Finset.mem_union.mp (hclaimY hyY) with hyR | hyR''
            · exact Or.inr (Or.inl (mem_rightSide.mp hyR))
            · exact Or.inr (Or.inr (mem_rightSide.mp hyR''))
    by_cases hXR'_disj : Disjoint X (leftSide R')
    · refine hcover_if_X_R'' fun x hx ↦ ?_
      rcases Finset.mem_union.mp (hclaimX hx) with hxR' | hxR''
      · exact False.elim (Finset.disjoint_left.mp hXR'_disj hx hxR')
      · exact hxR''
    · rw [Finset.not_disjoint_iff] at hXR'_disj
      by_cases hP₁_sub_R : P₁ ⊆ leftSide R
      · refine hasMonochromaticCover_three_of_mem R R' R'' fun v ↦ ?_
        rcases v with x | y
        · by_cases hx₁ : x ∈ leftSide comp
          · by_cases hxR' : x ∈ leftSide R'
            · exact Or.inr (Or.inl (mem_leftSide.mp hxR'))
            · exact Or.inl (mem_leftSide.mp (hP₁_sub_R (hP₁ ▸ Finset.mem_sdiff.mpr ⟨hx₁, hxR'⟩)))
          · by_cases hxR : x ∈ leftSide R
            · exact Or.inl (mem_leftSide.mp hxR)
            · have hxX : x ∈ X := hX ▸ Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₁⟩, hxR⟩
              rcases Finset.mem_union.mp (hclaimX hxX) with hxR' | hxR''
              · exact Or.inr (Or.inl (mem_leftSide.mp hxR'))
              · exact Or.inr (Or.inr (mem_leftSide.mp hxR''))
        · by_cases hy₁ : y ∈ rightSide comp
          · exact Or.inl (mem_rightSide.mp (hB₁_sub_R hy₁))
          · by_cases hyR' : y ∈ rightSide R'
            · exact Or.inr (Or.inl (mem_rightSide.mp hyR'))
            · have hyY : y ∈ Y := hY ▸ Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy₁⟩, hyR'⟩
              rcases Finset.mem_union.mp (hclaimY hyY) with hyR | hyR''
              · exact Or.inl (mem_rightSide.mp hyR)
              · exact Or.inr (Or.inr (mem_rightSide.mp hyR''))
      · rw [Finset.not_subset] at hP₁_sub_R
        obtain ⟨p, hpP₁, hpR⟩ := hP₁_sub_R
        have hpA₁ : p ∈ leftSide comp := (Finset.mem_sdiff.mp (hP₁ ▸ hpP₁)).1
        have hpR' : p ∉ leftSide R' := (Finset.mem_sdiff.mp (hP₁ ▸ hpP₁)).2
        refine hcover_if_X_R'' fun x hxX ↦ ?_
        rcases Finset.mem_union.mp (hclaimX hxX) with hxR' | hxR''
        · have hpx_ne : p ≠ x := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hX ▸ hxX)).1).2 (h ▸ hpA₁)
          obtain ⟨w, hw1, hw2⟩ := hcod_inl p x hpx_ne
          obtain ⟨y, rfl, hadj_py⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hw1
          obtain ⟨y', hy'eq, hadj_xy⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hw2
          cases hy'eq
          have hyY : y ∈ Y := by
            have hy_mem : Sum.inr y ∈ Sum.inr '' (Y : Set (Fin n)) :=
              h_common_px_sub_Y p hpP₁ x hxX ⟨hw1, hw2⟩
            simpa using hy_mem
          have hy_not_R : y ∉ rightSide R := by
            intro hyR
            have hyB₁ : y ∉ rightSide comp :=
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hY ▸ hyY)).1).2
            have hcol_py : C.get (Sum.inl p) (Sum.inr y) hadj_py = false := by
              simpa [hcomp] using
                color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hpA₁ hyB₁ hadj_py
            have hadjR : (C.labelGraph false).Adj (Sum.inl p) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_py, hcol_py⟩
            apply hpR
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR
            cases R with
            | mk cR KR =>
              dsimp only at hR
              subst hR
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans hyR
          have hyR'' : y ∈ rightSide R'' :=
            (Finset.mem_union.mp (hclaimY hyY)).resolve_left hy_not_R
          have hcol_xy : C.get (Sum.inl x) (Sum.inr y) hadj_xy = true := by
            by_contra hnot
            have hfalse : C.get (Sum.inl x) (Sum.inr y) hadj_xy = false := by
              cases hval : C.get (Sum.inl x) (Sum.inr y) hadj_xy <;> simp_all
            have hadjR'_xy : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_xy, hfalse⟩
            have hyB₁ : y ∉ rightSide comp :=
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hY ▸ hyY)).1).2
            have hcol_py : C.get (Sum.inl p) (Sum.inr y) hadj_py = false := by
              simpa [hcomp] using
                color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hpA₁ hyB₁ hadj_py
            have hadjR'_py : (C.labelGraph false).Adj (Sum.inl p) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_py, hcol_py⟩
            apply hpR'
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR'
            cases R' with
            | mk cR' KR' =>
              dsimp only at hR'
              subst hR'
              exact (SimpleGraph.ConnectedComponent.eq.mpr
                (hadjR'_py.reachable.trans hadjR'_xy.reachable.symm)).trans hxR'
          have hadjR'' : (C.labelGraph true).Adj (Sum.inl x) (Sum.inr y) :=
            (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_xy, hcol_xy⟩
          rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
          rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR''
          cases R'' with
          | mk cR'' KR'' =>
            dsimp only at hR''
            subst hR''
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR''.reachable).trans hyR''
        · exact hxR''

/-- **Case 3**: if `comp` is a blue (`true`) monochromatic component with
`n / 2 - 100 * √(n log n) ≤ |A₁|, |B₁|` and both complements `|A₁ᶜ|, |B₁ᶜ| ≥ 200 * √(n log n)`,
then `G` admits a 3-component monochromatic cover. -/
theorem exists_three_cover_of_both_large_complements {n : ℕ} (hn : 3 ≤ n)
    (hn_size : 400 * Real.sqrt (n * Real.log n) ≤ (n : ℝ))
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hdeg : ∀ v : Fin n ⊕ Fin n,
      201 * Real.sqrt (n * Real.log n) < ((G.neighborSet v).ncard : ℝ))
    (hcod_inl : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).Nonempty)
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    {ω : ℝ} (hω : 400 ≤ ω)
    (hexp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    (hexp_inr : ∀ y' : Fin n, ∀ T : Finset (Fin n),
      y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (T.card : ℝ) * Real.log n * ω ≤
        ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))
    (hbig : ∀ X Y : Finset (Fin n),
      100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
      100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
      ∃ D : (inducedBipartiteGraph G X Y).ConnectedComponent,
        ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n))
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) (hcomp : comp.1 = true)
    (hA₁ : (n : ℝ) / 2 - 100 * Real.sqrt (n * Real.log n) ≤ ((leftSide comp).card : ℝ))
    (hB₁ : (n : ℝ) / 2 - 100 * Real.sqrt (n * Real.log n) ≤ ((rightSide comp).card : ℝ))
    (hA₁c : 200 * Real.sqrt (n * Real.log n) ≤ ((Finset.univ \ leftSide comp).card : ℝ))
    (hB₁c : 200 * Real.sqrt (n * Real.log n) ≤ ((Finset.univ \ rightSide comp).card : ℝ)) :
    HasMonochromaticCover G C 3 := by
  classical
  let r : ℝ := Real.sqrt (n * Real.log n)
  have hr : 0 < r := sqrt_n_log_pos hn
  have hA₁_ge : 100 * r ≤ ((leftSide comp).card : ℝ) := by linarith
  have hB₁_ge : 100 * r ≤ ((rightSide comp).card : ℝ) := by linarith
  let A₁ := leftSide comp
  let B₁ := rightSide comp
  let A₁c := Finset.univ \ A₁
  let B₁c := Finset.univ \ B₁
  have hcol_L : ∀ x ∈ A₁c, ∀ y ∈ B₁, ∀ hadj : G.Adj (Sum.inl x) (Sum.inr y),
      C.get (Sum.inl x) (Sum.inr y) hadj = false := by
    intro x hx y hy hadj
    have hxn : x ∉ leftSide comp := (Finset.mem_sdiff.mp hx).2
    simpa [hcomp] using color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hy hadj
  obtain ⟨R, hR, hRbound⟩ := exists_monochromaticComponent_of_dense_bipartite C hr hbig
    (by linarith : 100 * r ≤ (A₁c.card : ℝ)) hB₁_ge hcol_L
  let A₂ := A₁c ∩ leftSide R
  let Q₁ := B₁ \ rightSide R
  let X := A₁c \ leftSide R
  have hQ₁_bound : (Q₁.card : ℝ) ≤ r := by
    have hnonneg : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hX_bound : (X.card : ℝ) ≤ r := by
    have hnonneg : (0 : ℝ) ≤ (Q₁.card : ℝ) := Nat.cast_nonneg _
    linarith
  by_cases hX_empty : X = ∅
  · have hsub : A₁c ⊆ leftSide R := Finset.sdiff_eq_empty_iff_subset.mp hX_empty
    exact exists_three_cover_of_subset hn hbip hcod_inr comp hcomp R hR hsub
  · have hX_ne : X.Nonempty := Finset.nonempty_of_ne_empty hX_empty
    have hcol_R : ∀ x ∈ A₁, ∀ y ∈ B₁c, ∀ hadj : G.Adj (Sum.inl x) (Sum.inr y),
        C.get (Sum.inl x) (Sum.inr y) hadj = false := by
      intro x hx y hy hadj
      have hyn : y ∉ rightSide comp := (Finset.mem_sdiff.mp hy).2
      simpa [hcomp] using color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hx hyn hadj
    obtain ⟨R', hR', hR'bound⟩ := exists_monochromaticComponent_of_dense_bipartite C hr hbig
      hA₁_ge (by linarith : 100 * r ≤ (B₁c.card : ℝ)) hcol_R
    let B₂ := B₁c ∩ rightSide R'
    let P₁ := A₁ \ leftSide R'
    let Y := B₁c \ rightSide R'
    have hP₁_bound : (P₁.card : ℝ) ≤ r := by
      have hnonneg : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
      linarith
    have hY_bound : (Y.card : ℝ) ≤ r := by
      have hnonneg : (0 : ℝ) ≤ (P₁.card : ℝ) := Nat.cast_nonneg _
      linarith
    by_cases hY_empty : Y = ∅
    · have hsub : B₁c ⊆ rightSide R' := Finset.sdiff_eq_empty_iff_subset.mp hY_empty
      let G' := swapBipartiteGraph G
      let C' := swapEdgeLabeling C
      let φ := Equiv.sumComm (Fin n) (Fin n)
      let comp' : MonochromaticComponent C' := swapComponent comp
      let R'' : MonochromaticComponent C' := swapComponent R'
      have hcomp' : comp'.1 = true := by simpa [comp'] using hcomp
      have hR''_col : R''.1 = false := by simpa [R''] using hR'
      have hsub' : Finset.univ \ leftSide comp' ⊆ leftSide R'' := by
        simpa [comp', R'', B₁c, B₁] using hsub
      have hcod_inr' : ∀ u v : Fin n, u ≠ v →
          (G'.neighborSet (Sum.inr u) ∩ G'.neighborSet (Sum.inr v)).Nonempty := by
        intro u v huv
        obtain ⟨w, hw1, hw2⟩ := hcod_inl u v huv
        refine ⟨φ.symm w, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw1
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw2
      rw [← hasMonochromaticCover_swap_iff G C 3]
      exact exists_three_cover_of_subset hn (le_completeBipartiteGraph_swap hbip) hcod_inr'
        comp' hcomp' R'' hR''_col hsub'
    · have hY_ne : Y.Nonempty := Finset.nonempty_of_ne_empty hY_empty
      by_cases hRR' : R = R'
      · subst hRR'
        have hLc : ((Finset.univ \ leftSide R : Finset (Fin n)).card : ℝ) < 200 * r := by
          have hsub : Finset.univ \ leftSide R ⊆ P₁ ∪ X := by
            intro x hx
            rw [Finset.mem_sdiff] at hx
            by_cases hx₁ : x ∈ A₁
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx₁, hx.2⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₁⟩, hx.2⟩)
          have hcard : (Finset.univ \ leftSide R).card ≤ P₁.card + X.card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le P₁ X)
          have hcast : ((Finset.univ \ leftSide R).card : ℝ) ≤ (P₁.card : ℝ) + (X.card : ℝ) := by
            exact_mod_cast hcard
          linarith
        have hRc : ((Finset.univ \ rightSide R : Finset (Fin n)).card : ℝ) < 200 * r := by
          have hsub : Finset.univ \ rightSide R ⊆ Q₁ ∪ Y := by
            intro y hy
            rw [Finset.mem_sdiff] at hy
            by_cases hy₁ : y ∈ B₁
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy₁, hy.2⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy₁⟩, hy.2⟩)
          have hcard : (Finset.univ \ rightSide R).card ≤ Q₁.card + Y.card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le Q₁ Y)
          have hcast : ((Finset.univ \ rightSide R).card : ℝ) ≤ (Q₁.card : ℝ) + (Y.card : ℝ) := by
            exact_mod_cast hcard
          linarith
        exact exists_three_cover_of_small_complement hn hbip hω hcod_inl hcod_inr
          hexp_inl hexp_inr R hLc hRc
      · have hA₂_ge : 100 * r ≤ (A₂.card : ℝ) := by
          have hsplit : X.card + A₂.card = A₁c.card := by
            have h1 := Finset.card_sdiff_add_card_inter A₁c (leftSide R)
            simp [X, A₂]
          have hcast : (X.card : ℝ) + (A₂.card : ℝ) = (A₁c.card : ℝ) := by exact_mod_cast hsplit
          linarith
        have hB₂_ge : 100 * r ≤ (B₂.card : ℝ) := by
          have hsplit : Y.card + B₂.card = B₁c.card := by
            have h1 := Finset.card_sdiff_add_card_inter B₁c (rightSide R')
            simp [Y, B₂]
          have hcast : (Y.card : ℝ) + (B₂.card : ℝ) = (B₁c.card : ℝ) := by exact_mod_cast hsplit
          linarith
        have hcol_22 : ∀ x ∈ A₂, ∀ y ∈ B₂, ∀ hadj : G.Adj (Sum.inl x) (Sum.inr y),
            C.get (Sum.inl x) (Sum.inr y) hadj = true := by
          intro x hx y hy hadj
          have hxR : x ∈ leftSide R := (Finset.mem_inter.mp hx).2
          have hyR' : y ∈ rightSide R' := (Finset.mem_inter.mp hy).2
          simpa [hR, hR'] using
            color_eq_not_of_mem_leftSide_of_mem_rightSide_of_ne hR hR' hRR' hxR hyR' hadj
        obtain ⟨R'', hR'', hR''bound⟩ := exists_monochromaticComponent_of_dense_bipartite C hr hbig
          hA₂_ge hB₂_ge hcol_22
        let P₂ := A₂ \ leftSide R''
        let Q₂ := B₂ \ rightSide R''
        have hP₂_bound : (P₂.card : ℝ) ≤ r := by
          have hnonneg : (0 : ℝ) ≤ (Q₂.card : ℝ) := Nat.cast_nonneg _
          linarith
        have hQ₂_bound : (Q₂.card : ℝ) ≤ r := by
          have hnonneg : (0 : ℝ) ≤ (P₂.card : ℝ) := Nat.cast_nonneg _
          linarith
        have hclaimX : X ⊆ leftSide R' ∪ leftSide R'' := by
          intro x hx
          have hxA₁c : x ∈ A₁c := (Finset.mem_sdiff.mp hx).1
          have hxnA₁ : x ∉ A₁ := (Finset.mem_sdiff.mp hxA₁c).2
          have hx_not_R : x ∉ leftSide R := (Finset.mem_sdiff.mp hx).2
          obtain ⟨y, hyQ₁, hyQ₂, hyY, hadj⟩ := exists_mem_neighborSet_inr_avoiding_three hbip
            (hdeg (Sum.inl x))
            (by linarith : (Q₁.card : ℝ) + (Q₂.card : ℝ) + (Y.card : ℝ) ≤ 201 * r)
          have hy_not_B₁ : y ∉ B₁ := by
            intro hyB₁
            have hyR : y ∈ rightSide R := by
              by_contra hy_nR
              exact hyQ₁ (Finset.mem_sdiff.mpr ⟨hyB₁, hy_nR⟩)
            have hcol : C.get (Sum.inl x) (Sum.inr y) hadj = false := by
              simpa [hcomp] using
                color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxnA₁ hyB₁ hadj
            have hadjR : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol⟩
            apply hx_not_R
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR
            cases R with
            | mk cR KR =>
              dsimp only at hR
              subst hR
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans hyR
          have hyB₁c : y ∈ B₁c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not_B₁⟩
          have hyR' : y ∈ rightSide R' := by
            by_contra hy_nR'
            exact hyY (Finset.mem_sdiff.mpr ⟨hyB₁c, hy_nR'⟩)
          have hyB₂ : y ∈ B₂ := Finset.mem_inter.mpr ⟨hyB₁c, hyR'⟩
          have hyR'' : y ∈ rightSide R'' := by
            by_contra hy_nR''
            exact hyQ₂ (Finset.mem_sdiff.mpr ⟨hyB₂, hy_nR''⟩)
          cases hcol : C.get (Sum.inl x) (Sum.inr y) hadj
          · apply Finset.mem_union_left
            have hadjR' : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol⟩
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR'
            cases R' with
            | mk cR' KR' =>
              dsimp only at hR'
              subst hR'
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR'.reachable).trans hyR'
          · apply Finset.mem_union_right
            have hadjR'' : (C.labelGraph true).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol⟩
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR''
            cases R'' with
            | mk cR'' KR'' =>
              dsimp only at hR''
              subst hR''
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR''.reachable).trans hyR''
        have hclaimY : Y ⊆ rightSide R ∪ rightSide R'' := by
          intro y hy
          have hyB₁c : y ∈ B₁c := (Finset.mem_sdiff.mp hy).1
          have hynB₁ : y ∉ B₁ := (Finset.mem_sdiff.mp hyB₁c).2
          have hy_not_R' : y ∉ rightSide R' := (Finset.mem_sdiff.mp hy).2
          obtain ⟨x, hxP₁, hxP₂, hxX, hadj⟩ := exists_mem_neighborSet_inl_avoiding_three hbip
            (hdeg (Sum.inr y))
            (by linarith : (P₁.card : ℝ) + (P₂.card : ℝ) + (X.card : ℝ) ≤ 201 * r)
          have hx_not_A₁ : x ∉ A₁ := by
            intro hxA₁
            have hxR' : x ∈ leftSide R' := by
              by_contra hx_nR'
              exact hxP₁ (Finset.mem_sdiff.mpr ⟨hxA₁, hx_nR'⟩)
            have hcol : C.get (Sum.inl x) (Sum.inr y) hadj = false := by
              simpa [hcomp] using
                color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hxA₁ hynB₁ hadj
            have hadjR' : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol⟩
            apply hy_not_R'
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR'
            cases R' with
            | mk cR' KR' =>
              dsimp only at hR'
              subst hR'
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR'.reachable).symm.trans hxR'
          have hxA₁c : x ∈ A₁c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_A₁⟩
          have hxR : x ∈ leftSide R := by
            by_contra hx_nR
            exact hxX (Finset.mem_sdiff.mpr ⟨hxA₁c, hx_nR⟩)
          have hxA₂ : x ∈ A₂ := Finset.mem_inter.mpr ⟨hxA₁c, hxR⟩
          have hxR'' : x ∈ leftSide R'' := by
            by_contra hx_nR''
            exact hxP₂ (Finset.mem_sdiff.mpr ⟨hxA₂, hx_nR''⟩)
          cases hcol : C.get (Sum.inl x) (Sum.inr y) hadj
          · apply Finset.mem_union_left
            have hadjR : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol⟩
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR
            cases R with
            | mk cR KR =>
              dsimp only at hR
              subst hR
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).symm.trans hxR
          · apply Finset.mem_union_right
            have hadjR'' : (C.labelGraph true).Adj (Sum.inl x) (Sum.inr y) :=
              (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol⟩
            rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR''
            cases R'' with
            | mk cR'' KR'' =>
              dsimp only at hR''
              subst hR''
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR''.reachable).symm.trans hxR''
        by_cases hP₁_empty : P₁ = ∅
        · by_cases hQ₁_empty : Q₁ = ∅
          · -- Case (3.1): both `P₁` and `Q₁` are empty.
            have hA₁_sub_R' : A₁ ⊆ leftSide R' := Finset.sdiff_eq_empty_iff_subset.mp hP₁_empty
            have hB₁_sub_R : B₁ ⊆ rightSide R := Finset.sdiff_eq_empty_iff_subset.mp hQ₁_empty
            refine hasMonochromaticCover_three_of_mem R R' R'' fun v ↦ ?_
            rcases v with x | y
            · by_cases hx₁ : x ∈ A₁
              · exact Or.inr (Or.inl (mem_leftSide.mp (hA₁_sub_R' hx₁)))
              · by_cases hxR : x ∈ leftSide R
                · exact Or.inl (mem_leftSide.mp hxR)
                · have hxX : x ∈ X :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₁⟩, hxR⟩
                  rcases Finset.mem_union.mp (hclaimX hxX) with hxR' | hxR''
                  · exact Or.inr (Or.inl (mem_leftSide.mp hxR'))
                  · exact Or.inr (Or.inr (mem_leftSide.mp hxR''))
            · by_cases hy₁ : y ∈ B₁
              · exact Or.inl (mem_rightSide.mp (hB₁_sub_R hy₁))
              · by_cases hyR' : y ∈ rightSide R'
                · exact Or.inr (Or.inl (mem_rightSide.mp hyR'))
                · have hyY : y ∈ Y :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy₁⟩, hyR'⟩
                  rcases Finset.mem_union.mp (hclaimY hyY) with hyR | hyR''
                  · exact Or.inl (mem_rightSide.mp hyR)
                  · exact Or.inr (Or.inr (mem_rightSide.mp hyR''))
          · -- Case (3.3) with `P₁ = ∅` and `Q₁ ≠ ∅`, by bipartition swap symmetry.
            have hQ₁_ne : Q₁.Nonempty := Finset.nonempty_of_ne_empty hQ₁_empty
            let Gs := swapBipartiteGraph G
            let Cs := swapEdgeLabeling C
            let φ := Equiv.sumComm (Fin n) (Fin n)
            let comps : MonochromaticComponent Cs := swapComponent comp
            let Rs : MonochromaticComponent Cs := swapComponent R'
            let R's : MonochromaticComponent Cs := swapComponent R
            let R''s : MonochromaticComponent Cs := swapComponent R''
            have hRR's : Rs ≠ R's := fun h ↦ hRR' (by
              rcases R with ⟨cR, KR⟩
              rcases R' with ⟨cR', KR'⟩
              have hc : cR' = cR := congrArg Sigma.fst h
              subst hc
              have hK : (swapLabelGraphIso G C cR').symm.connectedComponentEquiv KR' =
                  (swapLabelGraphIso G C cR').symm.connectedComponentEquiv KR :=
                eq_of_heq (Sigma.ext_iff.mp h).2
              congr 1
              exact (swapLabelGraphIso G C cR').symm.connectedComponentEquiv.injective hK.symm)
            have hs_cod_inl : ∀ u v : Fin n, u ≠ v →
                (Gs.neighborSet (Sum.inl u) ∩ Gs.neighborSet (Sum.inl v)).Nonempty := by
              intro u v huv
              obtain ⟨w, hw1, hw2⟩ := hcod_inr u v huv
              refine ⟨φ.symm w, ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
                simpa [φ] using hw1
              · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
                simpa [φ] using hw2
            have hs_exp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
                x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
                (S.card : ℝ) * Real.log n * ω ≤
                  ((⋃ x ∈ S,
                    Gs.neighborSet (Sum.inl x') ∩ Gs.neighborSet (Sum.inl x)).ncard : ℝ) := by
              intro x' S hx' hS1 hSle
              rw [union_inter_neighborSet_swap_inl]
              exact hexp_inr x' S hx' hS1 hSle
            have hs_exp_inr : ∀ y' : Fin n, ∀ T : Finset (Fin n),
                y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
                (T.card : ℝ) * Real.log n * ω ≤
                  ((⋃ y ∈ T,
                    Gs.neighborSet (Sum.inr y') ∩ Gs.neighborSet (Sum.inr y)).ncard : ℝ) := by
              intro y' T hy' hT1 hTle
              rw [union_inter_neighborSet_swap_inr]
              exact hexp_inl y' T hy' hT1 hTle
            rw [← hasMonochromaticCover_swap_iff G C 3]
            exact case3_aux_P1_nonempty hn (le_completeBipartiteGraph_swap hbip) hs_cod_inl hω
              hs_exp_inl hs_exp_inr comps (by simp [comps, hcomp]) Rs R's R''s
              (by simp [Rs, hR']) (by simp [R's, hR]) (by simp [R''s, hR'']) hRR's
              Y X Q₁ P₁ Q₂ P₂ B₂ A₂
              (by simp [Rs, comps]; rfl) (by simp [R's, comps]; rfl)
              (by simp [R's, comps]; rfl) (by simp [Rs, comps]; rfl)
              (by simp [Rs, comps]; rfl) (by simp [R's, comps]; rfl)
              (by simp [R''s]; rfl) (by simp [R''s]; rfl)
              (by simpa [R's, comps] using hP₁_empty) hQ₁_ne hY_ne hX_ne
              hX_bound hQ₂_bound hP₂_bound
              (by simpa [R's, R''s] using hclaimY) (by simpa [Rs, R''s] using hclaimX)
        · have hP₁_ne : P₁.Nonempty := Finset.nonempty_of_ne_empty hP₁_empty
          by_cases hQ₁_empty : Q₁ = ∅
          · -- Case (3.3) with `P₁ ≠ ∅` and `Q₁ = ∅`.
            exact case3_aux_P1_nonempty hn hbip hcod_inl hω hexp_inl hexp_inr comp hcomp
              R R' R'' hR hR' hR'' hRR' X Y P₁ Q₁ P₂ Q₂ A₂ B₂
              rfl rfl rfl rfl rfl rfl rfl rfl
              hQ₁_empty hP₁_ne hX_ne hY_ne hY_bound hP₂_bound hQ₂_bound hclaimX hclaimY
          · -- Case (3.2): both `P₁` and `Q₁` are nonempty.
            exfalso
            have hQ₁_ne : Q₁.Nonempty := Finset.nonempty_of_ne_empty hQ₁_empty
            have hcommon_px_sub : ∀ p ∈ P₁, ∀ x ∈ X,
                G.neighborSet (Sum.inl p) ∩ G.neighborSet (Sum.inl x) ⊆
                  Sum.inr '' ((Q₁ ∪ Y : Finset (Fin n)) : Set (Fin n)) := by
              intro p hp x hx v hv
              obtain ⟨y, rfl, hadj_py⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv.1
              obtain ⟨y', hy'eq, hadj_xy⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv.2
              cases hy'eq
              refine ⟨y, Finset.mem_coe.mpr ?_, rfl⟩
              by_cases hyB₁ : y ∈ B₁
              · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyB₁, ?_⟩)
                intro hyR
                have hxn : x ∉ leftSide comp := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
                have hcol : C.get (Sum.inl x) (Sum.inr y) hadj_xy = false := by
                  simpa [hcomp] using
                    color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hyB₁ hadj_xy
                have hadjR : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
                  (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_xy, hcol⟩
                apply (Finset.mem_sdiff.mp hx).2
                rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
                rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR
                cases R with
                | mk cR KR =>
                  dsimp only at hR
                  subst hR
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans hyR
              · refine Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB₁⟩, ?_⟩)
                intro hyR'
                have hpA₁ : p ∈ A₁ := (Finset.mem_sdiff.mp hp).1
                have hcol : C.get (Sum.inl p) (Sum.inr y) hadj_py = false := by
                  simpa [hcomp] using
                    color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hpA₁ hyB₁ hadj_py
                have hadjR' : (C.labelGraph false).Adj (Sum.inl p) (Sum.inr y) :=
                  (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_py, hcol⟩
                apply (Finset.mem_sdiff.mp hp).2
                rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
                rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR'
                cases R' with
                | mk cR' KR' =>
                  dsimp only at hR'
                  subst hR'
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR'.reachable).trans hyR'
            have hcommon_qy_sub : ∀ q ∈ Q₁, ∀ y ∈ Y,
                G.neighborSet (Sum.inr q) ∩ G.neighborSet (Sum.inr y) ⊆
                  Sum.inl '' ((P₁ ∪ X : Finset (Fin n)) : Set (Fin n)) := by
              intro q hq y hy v hv
              obtain ⟨x, rfl, hadj_qx⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hv.1
              obtain ⟨x', hx'eq, hadj_yx⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hv.2
              cases hx'eq
              refine ⟨x, Finset.mem_coe.mpr ?_, rfl⟩
              by_cases hxA₁ : x ∈ A₁
              · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA₁, ?_⟩)
                intro hxR'
                have hyn : y ∉ rightSide comp := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
                have hcol : C.get (Sum.inl x) (Sum.inr y) hadj_yx = false := by
                  simpa [hcomp] using
                    color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hxA₁ hyn hadj_yx
                have hadjR' : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) :=
                  (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_yx, hcol⟩
                apply (Finset.mem_sdiff.mp hy).2
                rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
                rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR'
                cases R' with
                | mk cR' KR' =>
                  dsimp only at hR'
                  subst hR'
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR'.reachable).symm.trans hxR'
              · refine Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA₁⟩, ?_⟩)
                intro hxR
                have hqB₁ : q ∈ B₁ := (Finset.mem_sdiff.mp hq).1
                have hcol : C.get (Sum.inl x) (Sum.inr q) hadj_qx = false := by
                  simpa [hcomp] using
                    color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxA₁ hqB₁ hadj_qx
                have hadjR : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr q) :=
                  (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj_qx, hcol⟩
                apply (Finset.mem_sdiff.mp hq).2
                rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
                rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hxR
                cases R with
                | mk cR KR =>
                  dsimp only at hR
                  subst hR
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).symm.trans hxR
            have hU200 : ((P₁ ∪ X).card : ℝ) < 200 * r := by
              have h1 : (P₁ ∪ X).card ≤ P₁.card + X.card := Finset.card_union_le _ _
              have h2 : ((P₁ ∪ X).card : ℝ) ≤ (P₁.card : ℝ) + (X.card : ℝ) := by exact_mod_cast h1
              linarith
            have hV200 : ((Q₁ ∪ Y).card : ℝ) < 200 * r := by
              have h1 : (Q₁ ∪ Y).card ≤ Q₁.card + Y.card := Finset.card_union_le _ _
              have h2 : ((Q₁ ∪ Y).card : ℝ) ≤ (Q₁.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast h1
              linarith
            have hP₁X_disj : Disjoint P₁ X := by
              rw [Finset.disjoint_left]
              intro x hxP hxX
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxX).1).2 (Finset.mem_sdiff.mp hxP).1
            have hQ₁Y_disj : Disjoint Q₁ Y := by
              rw [Finset.disjoint_left]
              intro y hyQ hyY
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyY).1).2 (Finset.mem_sdiff.mp hyQ).1
            have hV_ge : 100 * ((P₁ ∪ X).card : ℝ) ≤ ((Q₁ ∪ Y).card : ℝ) := by
              have hunion : (P₁ ∪ X).card = P₁.card + X.card :=
                Finset.card_union_of_disjoint hP₁X_disj
              by_cases hhalf : X.card ≤ P₁.card
              · obtain ⟨x₀, hx₀⟩ := hX_ne
                have hx₀P₁ : x₀ ∉ P₁ := Finset.disjoint_right.mp hP₁X_disj hx₀
                have hgrowth := growth_from_common_neighborhoods_inl hn hω hexp_inl hx₀P₁ hP₁_ne
                  (fun p hp ↦ by rw [Set.inter_comm]; exact hcommon_px_sub p hp x₀ hx₀) hV200
                have hcard_le : ((P₁ ∪ X).card : ℝ) ≤ 2 * (P₁.card : ℝ) := by
                  have hnat : (P₁ ∪ X).card ≤ 2 * P₁.card := by omega
                  exact_mod_cast hnat
                linarith [hgrowth.2]
              · push Not at hhalf
                obtain ⟨p₀, hp₀⟩ := hP₁_ne
                have hp₀X : p₀ ∉ X := Finset.disjoint_left.mp hP₁X_disj hp₀
                have hgrowth := growth_from_common_neighborhoods_inl hn hω hexp_inl hp₀X hX_ne
                  (fun x hx ↦ hcommon_px_sub p₀ hp₀ x hx) hV200
                have hcard_le : ((P₁ ∪ X).card : ℝ) ≤ 2 * (X.card : ℝ) := by
                  have hnat : (P₁ ∪ X).card ≤ 2 * X.card := by omega
                  exact_mod_cast hnat
                linarith [hgrowth.2]
            have hU_ge : 100 * ((Q₁ ∪ Y).card : ℝ) ≤ ((P₁ ∪ X).card : ℝ) := by
              have hunion : (Q₁ ∪ Y).card = Q₁.card + Y.card :=
                Finset.card_union_of_disjoint hQ₁Y_disj
              by_cases hhalf : Y.card ≤ Q₁.card
              · obtain ⟨y₀, hy₀⟩ := hY_ne
                have hy₀Q₁ : y₀ ∉ Q₁ := Finset.disjoint_right.mp hQ₁Y_disj hy₀
                have hgrowth := growth_from_common_neighborhoods_inr hn hω hexp_inr hy₀Q₁ hQ₁_ne
                  (fun q hq ↦ by rw [Set.inter_comm]; exact hcommon_qy_sub q hq y₀ hy₀) hU200
                have hcard_le : ((Q₁ ∪ Y).card : ℝ) ≤ 2 * (Q₁.card : ℝ) := by
                  have hnat : (Q₁ ∪ Y).card ≤ 2 * Q₁.card := by omega
                  exact_mod_cast hnat
                linarith [hgrowth.2]
              · push Not at hhalf
                obtain ⟨q₀, hq₀⟩ := hQ₁_ne
                have hq₀Y : q₀ ∉ Y := Finset.disjoint_left.mp hQ₁Y_disj hq₀
                have hgrowth := growth_from_common_neighborhoods_inr hn hω hexp_inr hq₀Y hY_ne
                  (fun y hy ↦ hcommon_qy_sub q₀ hq₀ y hy) hU200
                have hcard_le : ((Q₁ ∪ Y).card : ℝ) ≤ 2 * (Y.card : ℝ) := by
                  have hnat : (Q₁ ∪ Y).card ≤ 2 * Y.card := by omega
                  exact_mod_cast hnat
                linarith [hgrowth.2]
            have hUpos : (0 : ℝ) < ((P₁ ∪ X).card : ℝ) := by
              exact_mod_cast (Finset.Nonempty.mono Finset.subset_union_right hX_ne).card_pos
            linarith

end AlternatingExpansion

end Papers.arxiv_2609_17567
