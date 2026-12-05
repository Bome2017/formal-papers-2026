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
public import Papers.arxiv_2609_17567.UniformLognExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Extremal Component Selection and Small-Complement Cover Cases

This module formalizes the deterministic extremal component selection and the first two cover
regimes (Cases 1 and 2) from Section 3 of Xiao-Chuan Liu and Xu Yang's paper *"Exact
three-component covers in 2-coloured random bipartite graphs"* (`arXiv:2609.17567`):

1. **Bipartite neighborhood helpers, dense-pair component lifting, and swap invariance**:
   `inr_mem_neighborSet_of_le_completeBipartite`,
   `inl_mem_neighborSet_of_le_completeBipartite`,
   `exists_monochromaticComponent_of_dense_bipartite`, and transfer lemmas for degrees,
   codegrees, uniform $\log n$-expansion, and dense-pair giant components under
   `swapBipartiteGraph`.
2. **Case 1 (`|A₁ᶜ| < 2s₀` and `|B₁ᶜ| < 2s₀`)**:
   `exists_three_cover_of_subset` (Case 1.1: one remainder set lies in a single opposite-colour
   component) and `exists_three_cover_of_small_complement` (Case 1.2 + full Case 1 via
   common-neighbourhood expansion).
3. **Case 2 (`|A₁ᶜ| ≥ 2s₀` and `|B₁ᶜ| < 2s₀`) and initial extremal component selection**:
   `exists_three_cover_of_one_large_complement` and `exists_balanced_large_component`, which
   produces a monochromatic component `comp` (after optional colour-flip and bipartition-swap
   symmetries) satisfying `comp.1 = true`, `n / 2 - s₀ ≤ |leftSide comp|`, and
   `|leftSide comp| ≤ |rightSide comp|`.

## Main declarations

- `Papers.arxiv_2609_17567.inr_mem_neighborSet_of_le_completeBipartite`
- `Papers.arxiv_2609_17567.inl_mem_neighborSet_of_le_completeBipartite`
- `Papers.arxiv_2609_17567.exists_monochromaticComponent_of_dense_bipartite`
- `Papers.arxiv_2609_17567.exists_three_cover_of_subset`
- `Papers.arxiv_2609_17567.exists_three_cover_of_small_complement`
- `Papers.arxiv_2609_17567.exists_three_cover_of_one_large_complement`
- `Papers.arxiv_2609_17567.exists_balanced_large_component`

## Source correspondence

`3cps725.tex`, Section "Proof of the Theorem":
- Initial extremal component selection (`|B₁| ≥ |A₁| ≥ n / 2 - s₀`):
  `Papers.arxiv_2609_17567.exists_balanced_large_component`
- Case 1, Case (1.1), and Case (1.2):
  `Papers.arxiv_2609_17567.exists_three_cover_of_subset`,
  `Papers.arxiv_2609_17567.exists_three_cover_of_small_complement`
- Case 2:
  `Papers.arxiv_2609_17567.exists_three_cover_of_one_large_complement`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open SimpleGraph

/-! ### 1. Bipartite Neighborhood Helpers, Dense-Pair Lifting, and Swap Invariance -/

section HelpersAndSwap

/-- In a subgraph `G ≤ completeBipartiteGraph (Fin n) (Fin n)`, every neighbor of `Sum.inl x`
lies in the right part `Fin n`. -/
theorem inr_mem_neighborSet_of_le_completeBipartite {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {x : Fin n} {v : Fin n ⊕ Fin n} (hv : v ∈ G.neighborSet (Sum.inl x)) :
    ∃ y : Fin n, v = Sum.inr y ∧ G.Adj (Sum.inl x) (Sum.inr y) := by
  rw [mem_neighborSet] at hv
  rcases v with x' | y
  · exfalso
    exact absurd (hbip hv) (by simp)
  · exact ⟨y, rfl, hv⟩

/-- In a subgraph `G ≤ completeBipartiteGraph (Fin n) (Fin n)`, every neighbor of `Sum.inr y`
lies in the left part `Fin n`. -/
theorem inl_mem_neighborSet_of_le_completeBipartite {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {y : Fin n} {v : Fin n ⊕ Fin n} (hv : v ∈ G.neighborSet (Sum.inr y)) :
    ∃ x : Fin n, v = Sum.inl x ∧ G.Adj (Sum.inl x) (Sum.inr y) := by
  rw [mem_neighborSet] at hv
  rcases v with x | y'
  · exact ⟨x, rfl, hv.symm⟩
  · exfalso
    exact absurd (hbip hv) (by simp)

private lemma exists_mem_neighborSet_inr_not_mem {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {x : Fin n} {S : Finset (Fin n)} {B : ℝ}
    (hdeg : B < ((G.neighborSet (Sum.inl x)).ncard : ℝ))
    (hS : (S.card : ℝ) ≤ B) :
    ∃ y : Fin n, y ∉ S ∧ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  by_contra! hnone
  have hsub : G.neighborSet (Sum.inl x) ⊆ Sum.inr '' (S : Set (Fin n)) := by
    intro v hv
    obtain ⟨y, rfl, hadj⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv
    refine ⟨y, Finset.mem_coe.mpr ?_, rfl⟩
    by_contra hyS
    exact hnone y hyS hadj
  have hncard : (G.neighborSet (Sum.inl x)).ncard ≤ S.card := by
    calc (G.neighborSet (Sum.inl x)).ncard
        ≤ (Sum.inr '' (S : Set (Fin n))).ncard :=
          Set.ncard_le_ncard hsub ((S.finite_toSet).image Sum.inr)
      _ = (S : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inr_injective
      _ = S.card := Set.ncard_coe_finset S
  have hcast : ((G.neighborSet (Sum.inl x)).ncard : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hncard
  linarith

private lemma exists_mem_neighborSet_inl_not_mem {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {y : Fin n} {S : Finset (Fin n)} {B : ℝ}
    (hdeg : B < ((G.neighborSet (Sum.inr y)).ncard : ℝ))
    (hS : (S.card : ℝ) ≤ B) :
    ∃ x : Fin n, x ∉ S ∧ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  by_contra! hnone
  have hsub : G.neighborSet (Sum.inr y) ⊆ Sum.inl '' (S : Set (Fin n)) := by
    intro v hv
    obtain ⟨x, rfl, hadj⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hv
    refine ⟨x, Finset.mem_coe.mpr ?_, rfl⟩
    by_contra hxS
    exact hnone x hxS hadj
  have hncard : (G.neighborSet (Sum.inr y)).ncard ≤ S.card := by
    calc (G.neighborSet (Sum.inr y)).ncard
        ≤ (Sum.inl '' (S : Set (Fin n))).ncard :=
          Set.ncard_le_ncard hsub ((S.finite_toSet).image Sum.inl)
      _ = (S : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inl_injective
      _ = S.card := Set.ncard_coe_finset S
  have hcast : ((G.neighborSet (Sum.inr y)).ncard : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hncard
  linarith

/-- If every cross-edge of `G` between dense sets `X, Y ⊆ Fin n` (`|X|, |Y| ≥ 100 * r` with
`0 < r`) has colour `c` under `C`, then the giant component property yields a monochromatic
component `comp` of colour `c` missing at most `r` vertices in `X ∪ Y`. -/
theorem exists_monochromaticComponent_of_dense_bipartite {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (C : G.EdgeLabeling Bool) {r : ℝ} (hr : 0 < r)
    (hbig : ∀ X' Y' : Finset (Fin n),
      100 * r ≤ (X'.card : ℝ) → 100 * r ≤ (Y'.card : ℝ) →
      ∃ D : (inducedBipartiteGraph G X' Y').ConnectedComponent,
        ((D.suppᶜ : Set (X' ⊕ Y')).ncard : ℝ) ≤ r)
    {X Y : Finset (Fin n)} (hX : 100 * r ≤ (X.card : ℝ)) (hY : 100 * r ≤ (Y.card : ℝ))
    {c : Bool}
    (hcol : ∀ x ∈ X, ∀ y ∈ Y, ∀ hadj : G.Adj (Sum.inl x) (Sum.inr y),
      C.get (Sum.inl x) (Sum.inr y) hadj = c) :
    ∃ comp : MonochromaticComponent C, comp.1 = c ∧
      ((X \ leftSide comp).card : ℝ) + ((Y \ rightSide comp).card : ℝ) ≤ r := by
  classical
  obtain ⟨D, hD⟩ := hbig X Y hX hY
  let H := inducedBipartiteGraph G X Y
  have hDne : D.supp.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcompl_univ : (D.suppᶜ : Set (X ⊕ Y)) = Set.univ := by simp [hempty]
    have hcard_univ : (D.suppᶜ : Set (X ⊕ Y)).ncard = X.card + Y.card := by
      rw [hcompl_univ, Set.ncard_univ, Nat.card_sum]
      simp
    have hcast : ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast hcard_univ
    linarith
  obtain ⟨v₀, hv₀⟩ := hDne
  let f : X ⊕ Y → Fin n ⊕ Fin n := Sum.map Subtype.val Subtype.val
  let comp : MonochromaticComponent C := ⟨c, (C.labelGraph c).connectedComponentMk (f v₀)⟩
  have hadj_map : ∀ a b : X ⊕ Y, H.Adj a b → (C.labelGraph c).Adj (f a) (f b) := by
    intro a b hab
    rcases a with x | y <;> rcases b with x' | y'
    · exact absurd hab (inducedBipartiteGraph_adj_inl_inl G X Y x x')
    · have hadjG : G.Adj (Sum.inl x.1) (Sum.inr y'.1) :=
        (inducedBipartiteGraph_adj_inl_inr G X Y x y').mp hab
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      exact ⟨hadjG, hcol x.1 x.2 y'.1 y'.2 hadjG⟩
    · have hadjG : G.Adj (Sum.inl x'.1) (Sum.inr y.1) :=
        (inducedBipartiteGraph_adj_inr_inl G X Y y x').mp hab
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      refine ⟨hadjG.symm, ?_⟩
      change C.get (Sum.inr y.1) (Sum.inl x'.1) hadjG.symm = c
      rw [SimpleGraph.EdgeLabeling.get_comm]
      exact hcol x'.1 x'.2 y.1 y.2 hadjG
    · exact absurd hab (inducedBipartiteGraph_adj_inr_inr G X Y y y')
  have hwalk_map : ∀ {a b : X ⊕ Y}, H.Walk a b → (C.labelGraph c).Reachable (f a) (f b) := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hab _ ih => exact (hadj_map _ _ hab).reachable.trans ih
  have hsupp_map : ∀ v ∈ D.supp, f v ∈ comp.2.supp := by
    intro v hv
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((SimpleGraph.ConnectedComponent.eq.mp (hv₀.trans hv.symm)).elim hwalk_map).symm
  have hL_sub : ((X \ leftSide comp : Finset (Fin n)) : Set (Fin n)) ⊆
      {x : Fin n | ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∉ D.supp} := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_leftSide] at hx
    refine ⟨hx.1, fun hmem ↦ hx.2 ?_⟩
    exact hsupp_map (Sum.inl ⟨x, hx.1⟩) hmem
  have hR_sub : ((Y \ rightSide comp : Finset (Fin n)) : Set (Fin n)) ⊆
      {y : Fin n | ∃ hy : y ∈ Y, Sum.inr ⟨y, hy⟩ ∉ D.supp} := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_rightSide] at hy
    refine ⟨hy.1, fun hmem ↦ hy.2 ?_⟩
    exact hsupp_map (Sum.inr ⟨y, hy.1⟩) hmem
  have hfinL : {x : Fin n | ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∉ D.supp}.Finite :=
    X.finite_toSet.subset fun _ h ↦ h.1
  have hfinR : {y : Fin n | ∃ hy : y ∈ Y, Sum.inr ⟨y, hy⟩ ∉ D.supp}.Finite :=
    Y.finite_toSet.subset fun _ h ↦ h.1
  have hncardL : (X \ leftSide comp).card ≤
      {x : Fin n | ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∉ D.supp}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hL_sub hfinL
  have hncardR : (Y \ rightSide comp).card ≤
      {y : Fin n | ∃ hy : y ∈ Y, Sum.inr ⟨y, hy⟩ ∉ D.supp}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hR_sub hfinR
  have hsum_nat : (X \ leftSide comp).card + (Y \ rightSide comp).card ≤
      (D.suppᶜ : Set (X ⊕ Y)).ncard := by
    rw [ncard_compl_supp_inducedBipartiteGraph G X Y D]
    exact Nat.add_le_add hncardL hncardR
  have hsum_real : ((X \ leftSide comp).card : ℝ) + ((Y \ rightSide comp).card : ℝ) ≤
      ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) := by
    exact_mod_cast hsum_nat
  exact ⟨comp, rfl, hsum_real.trans hD⟩

lemma le_completeBipartiteGraph_swap {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    swapBipartiteGraph G ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v huv
  rcases u with x | y <;> rcases v with x' | y'
  · exfalso
    exact absurd (hbip huv) (by simp)
  · simp
  · simp
  · exfalso
    exact absurd (hbip huv) (by simp)

lemma ncard_neighborSet_swap {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (v : Fin n ⊕ Fin n) :
    ((swapBipartiteGraph G).neighborSet v).ncard =
      (G.neighborSet (Equiv.sumComm (Fin n) (Fin n) v)).ncard := by
  let φ := Equiv.sumComm (Fin n) (Fin n)
  have himg : (swapBipartiteGraph G).neighborSet v =
      φ.symm '' G.neighborSet (φ v) := by
    ext u
    simp only [mem_neighborSet, swapBipartiteGraph_adj, Set.mem_image]
    refine ⟨fun h ↦ ⟨φ u, h, φ.symm_apply_apply u⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simpa [φ] using hw
  rw [himg, Set.ncard_image_of_injective _ φ.symm.injective]

lemma union_inter_neighborSet_swap_inl {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (x' : Fin n) (S : Finset (Fin n)) :
    (⋃ x ∈ S, (swapBipartiteGraph G).neighborSet (Sum.inl x') ∩
        (swapBipartiteGraph G).neighborSet (Sum.inl x)).ncard =
      (⋃ x ∈ S, G.neighborSet (Sum.inr x') ∩ G.neighborSet (Sum.inr x)).ncard := by
  let φ := Equiv.sumComm (Fin n) (Fin n)
  have himg :
      (⋃ x ∈ S, (swapBipartiteGraph G).neighborSet (Sum.inl x') ∩
          (swapBipartiteGraph G).neighborSet (Sum.inl x)) =
        φ.symm '' (⋃ x ∈ S, G.neighborSet (Sum.inr x') ∩ G.neighborSet (Sum.inr x)) := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_neighborSet, swapBipartiteGraph_adj,
      Set.mem_image]
    refine ⟨fun ⟨x, hxS, h1, h2⟩ ↦ ⟨φ u, ⟨x, hxS, h1, h2⟩, φ.symm_apply_apply u⟩, ?_⟩
    rintro ⟨w, ⟨x, hxS, h1, h2⟩, rfl⟩
    exact ⟨x, hxS, by simpa [φ] using h1, by simpa [φ] using h2⟩
  rw [himg, Set.ncard_image_of_injective _ φ.symm.injective]

lemma union_inter_neighborSet_swap_inr {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (y' : Fin n) (T : Finset (Fin n)) :
    (⋃ y ∈ T, (swapBipartiteGraph G).neighborSet (Sum.inr y') ∩
        (swapBipartiteGraph G).neighborSet (Sum.inr y)).ncard =
      (⋃ y ∈ T, G.neighborSet (Sum.inl y') ∩ G.neighborSet (Sum.inl y)).ncard := by
  let φ := Equiv.sumComm (Fin n) (Fin n)
  have himg :
      (⋃ y ∈ T, (swapBipartiteGraph G).neighborSet (Sum.inr y') ∩
          (swapBipartiteGraph G).neighborSet (Sum.inr y)) =
        φ.symm '' (⋃ y ∈ T, G.neighborSet (Sum.inl y') ∩ G.neighborSet (Sum.inl y)) := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_neighborSet, swapBipartiteGraph_adj,
      Set.mem_image]
    refine ⟨fun ⟨y, hyT, h1, h2⟩ ↦ ⟨φ u, ⟨y, hyT, h1, h2⟩, φ.symm_apply_apply u⟩, ?_⟩
    rintro ⟨w, ⟨y, hyT, h1, h2⟩, rfl⟩
    exact ⟨y, hyT, by simpa [φ] using h1, by simpa [φ] using h2⟩
  rw [himg, Set.ncard_image_of_injective _ φ.symm.injective]

lemma big_component_swap {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} {r : ℝ}
    (hbig : ∀ X Y : Finset (Fin n),
      100 * r ≤ (X.card : ℝ) → 100 * r ≤ (Y.card : ℝ) →
      ∃ D : (inducedBipartiteGraph G X Y).ConnectedComponent,
        ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ r) :
    ∀ X Y : Finset (Fin n),
      100 * r ≤ (X.card : ℝ) → 100 * r ≤ (Y.card : ℝ) →
      ∃ D : (inducedBipartiteGraph (swapBipartiteGraph G) X Y).ConnectedComponent,
        ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ r := by
  intro X Y hX hY
  obtain ⟨D, hD⟩ := hbig Y X hY hX
  let ψ : X ⊕ Y ≃ Y ⊕ X := Equiv.sumComm X Y
  let hiso : inducedBipartiteGraph (swapBipartiteGraph G) X Y ≃g
      inducedBipartiteGraph G Y X :=
    { toEquiv := ψ
      map_rel_iff' := by
        intro u v
        rcases u with x | y <;> rcases v with x' | y' <;>
          simp [ψ, inducedBipartiteGraph_adj, G.adj_comm] }
  let D' := (SimpleGraph.Iso.connectedComponentEquiv hiso).symm D
  have himg : (D'.suppᶜ : Set (X ⊕ Y)) = ψ.symm '' (D.suppᶜ : Set (Y ⊕ X)) := by
    ext u
    simp only [Set.mem_compl_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      Set.mem_image, D']
    refine ⟨fun h ↦ ⟨ψ u, ?_, ψ.symm_apply_apply u⟩, ?_⟩
    · intro heq
      apply h
      rw [eq_comm, Equiv.symm_apply_eq]
      simpa [hiso, ψ] using heq.symm
    · rintro ⟨w, hw, rfl⟩
      intro heq
      apply hw
      rw [eq_comm, Equiv.symm_apply_eq] at heq
      simpa [hiso, ψ] using heq.symm
  refine ⟨D', ?_⟩
  rw [himg, Set.ncard_image_of_injective _ ψ.symm.injective]
  exact hD

end HelpersAndSwap

/-! ### 2. Case 1: Both Complements Are Smaller Than `2s₀` -/

section Case1

/-- **Case (1.1)**: if `comp` is a blue (`true`) monochromatic component and the entire left
complement `Finset.univ \ leftSide comp` is contained in a single red (`false`) monochromatic
component `R`, then `G` admits a 3-component monochromatic cover. -/
theorem exists_three_cover_of_subset {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) (hcomp : comp.1 = true)
    (R : MonochromaticComponent C) (hR : R.1 = false)
    (hsub : Finset.univ \ leftSide comp ⊆ leftSide R) :
    HasMonochromaticCover G C 3 := by
  let B' : Set (Fin n) := {y : Fin n | y ∉ rightSide comp ∧ y ∉ rightSide R}
  have hreach : ∀ u ∈ Sum.inr '' B', ∀ v ∈ Sum.inr '' B', u ≠ v →
      (C.labelGraph true).Reachable u v ∨ (C.labelGraph false).Reachable u v := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne
    have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg Sum.inr h)
    obtain ⟨w, hw₁, hw₂⟩ := hcod_inr y₁ y₂ hyne
    obtain ⟨x, rfl, hadj₁⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hw₁
    obtain ⟨x', hx'eq, hadj₂⟩ := inl_mem_neighborSet_of_le_completeBipartite hbip hw₂
    cases hx'eq
    by_cases hxA₁ : x ∈ leftSide comp
    · refine Or.inr ?_
      have hcol₁ : C.get (Sum.inl x) (Sum.inr y₁) hadj₁ = false := by
        simpa [hcomp] using
          color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hxA₁ hy₁.1 hadj₁
      have hcol₂ : C.get (Sum.inl x) (Sum.inr y₂) hadj₂ = false := by
        simpa [hcomp] using
          color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp hxA₁ hy₂.1 hadj₂
      have ha₁ : (C.labelGraph false).Adj (Sum.inr y₁) (Sum.inl x) :=
        SimpleGraph.adj_symm _ ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj₁, hcol₁⟩)
      have ha₂ : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y₂) :=
        (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj₂, hcol₂⟩
      exact ha₁.reachable.trans ha₂.reachable
    · refine Or.inl ?_
      have hxR : x ∈ leftSide R := hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA₁⟩)
      have hcol₁ : C.get (Sum.inl x) (Sum.inr y₁) hadj₁ = true := by
        simpa [hR] using
          color_eq_not_of_mem_leftSide_of_not_mem_rightSide R hxR hy₁.2 hadj₁
      have hcol₂ : C.get (Sum.inl x) (Sum.inr y₂) hadj₂ = true := by
        simpa [hR] using
          color_eq_not_of_mem_leftSide_of_not_mem_rightSide R hxR hy₂.2 hadj₂
      have ha₁ : (C.labelGraph true).Adj (Sum.inr y₁) (Sum.inl x) :=
        SimpleGraph.adj_symm _ ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj₁, hcol₁⟩)
      have ha₂ : (C.labelGraph true).Adj (Sum.inl x) (Sum.inr y₂) :=
        (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj₂, hcol₂⟩
      exact ha₁.reachable.trans ha₂.reachable
  have hneV : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  obtain ⟨comp₃, hcomp₃⟩ := exists_monochromaticComponent_superset_of_pairwise_reachable C
    (Sum.inr '' B') hreach
  refine hasMonochromaticCover_three_of_mem comp R comp₃ fun v ↦ ?_
  rcases v with x | y
  · by_cases hx : x ∈ leftSide comp
    · exact Or.inl (mem_leftSide.mp hx)
    · exact Or.inr (Or.inl (mem_leftSide.mp
        (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))))
  · by_cases hy₁ : y ∈ rightSide comp
    · exact Or.inl (mem_rightSide.mp hy₁)
    · by_cases hy₂ : y ∈ rightSide R
      · exact Or.inr (Or.inl (mem_rightSide.mp hy₂))
      · exact Or.inr (Or.inr (hcomp₃ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩))

private lemma exists_subset_of_small_right_complement {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {ω : ℝ} (hω : 400 ≤ ω)
    (hexp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) (hcomp : comp.1 = true)
    (hcard_le : (Finset.univ \ rightSide comp).card ≤ (Finset.univ \ leftSide comp).card)
    (hB₁c : ((Finset.univ \ rightSide comp).card : ℝ) < 200 * Real.sqrt (n * Real.log n)) :
    ∃ R : MonochromaticComponent C, R.1 = false ∧
      Finset.univ \ leftSide comp ⊆ leftSide R := by
  classical
  by_contra! hno
  let A₁c : Finset (Fin n) := Finset.univ \ leftSide comp
  let B₁c : Finset (Fin n) := Finset.univ \ rightSide comp
  let Hred := C.labelGraph false
  have hA₁c_ge2 : 2 ≤ A₁c.card := by
    by_contra! hlt
    have hcases : A₁c.card = 0 ∨ A₁c.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hempty : A₁c = ∅ := Finset.card_eq_zero.mp h0
      let R₀ : MonochromaticComponent C :=
        ⟨false, Hred.connectedComponentMk (Sum.inl ⟨0, by omega⟩)⟩
      exact hno R₀ rfl (by simp [A₁c, hempty])
    · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
      let R₀ : MonochromaticComponent C := ⟨false, Hred.connectedComponentMk (Sum.inl x₀)⟩
      refine hno R₀ rfl fun x hx ↦ ?_
      have hx_eq : x = x₀ := by simpa [A₁c, hx₀] using hx
      subst hx_eq
      rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
  let redPart : Hred.ConnectedComponent → Finset (Fin n) :=
    fun D ↦ A₁c.filter fun x ↦ Hred.connectedComponentMk (Sum.inl x) = D
  let allRed : Finset Hred.ConnectedComponent :=
    A₁c.image fun x ↦ Hred.connectedComponentMk (Sum.inl x)
  have hredPart_sub : ∀ D, redPart D ⊆ A₁c := fun D ↦ Finset.filter_subset _ _
  have hredPart_lt : ∀ D, (redPart D).card < A₁c.card := by
    intro D
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hredPart_sub D, ?_⟩)
    intro heq
    refine hno ⟨false, D⟩ rfl fun x hx ↦ ?_
    have hx' : x ∈ redPart D := heq ▸ hx
    rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (Finset.mem_filter.mp hx').2
  have hex_split : ∃ T : Finset (Fin n), ∃ x' ∈ A₁c,
      T ⊆ A₁c ∧ x' ∉ T ∧ T.Nonempty ∧ A₁c.card ≤ 2 * T.card ∧
        ∀ x ∈ T, Hred.connectedComponentMk (Sum.inl x) ≠
          Hred.connectedComponentMk (Sum.inl x') := by
    by_cases hhalf : ∃ D ∈ allRed, A₁c.card ≤ 2 * (redPart D).card
    · obtain ⟨D, _, hDcard⟩ := hhalf
      have hdiff_ne : (A₁c \ redPart D).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        have hlt := hredPart_lt D
        omega
      obtain ⟨x', hx'⟩ := hdiff_ne
      obtain ⟨hx'A, hx'D⟩ := Finset.mem_sdiff.mp hx'
      have hDpos : 0 < (redPart D).card := by omega
      refine ⟨redPart D, x', hx'A, hredPart_sub D, hx'D, Finset.card_pos.mp hDpos,
        hDcard, fun x hx ↦ ?_⟩
      · have hxD : Hred.connectedComponentMk (Sum.inl x) = D := (Finset.mem_filter.mp hx).2
        have hx'ne : Hred.connectedComponentMk (Sum.inl x') ≠ D :=
          fun h ↦ hx'D (Finset.mem_filter.mpr ⟨hx'A, h⟩)
        exact hxD ▸ hx'ne.symm
    · push Not at hhalf
      let unionRed : Finset Hred.ConnectedComponent → Finset (Fin n) :=
        fun S ↦ A₁c.filter fun x ↦ Hred.connectedComponentMk (Sum.inl x) ∈ S
      let small : Finset (Finset Hred.ConnectedComponent) :=
        allRed.powerset.filter fun S ↦ 2 * (unionRed S).card < A₁c.card
      have hempty_mem : ∅ ∈ small := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
        have hu : unionRed ∅ = ∅ := by ext x; simp [unionRed]
        rw [hu, Finset.card_empty, mul_zero]
        omega
      obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image small Finset.card ⟨∅, hempty_mem⟩
      obtain ⟨hSpow, hSlt⟩ := Finset.mem_filter.mp hSmem
      have hSsub : S ⊆ allRed := Finset.mem_powerset.mp hSpow
      have hall_eq : unionRed allRed = A₁c := by
        ext x
        simp only [unionRed, Finset.mem_filter, allRed, Finset.mem_image]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ⟨x, hx, rfl⟩⟩⟩
      have hne_all : S ≠ allRed := by
        intro heq
        have hcard_eq : (unionRed S).card = A₁c.card := by rw [heq, hall_eq]
        omega
      obtain ⟨D₀, hD₀⟩ := Finset.nonempty_of_ne_empty
        (fun h ↦ hne_all (Finset.Subset.antisymm hSsub (Finset.sdiff_eq_empty_iff_subset.mp h)))
      obtain ⟨hD₀all, hD₀ns⟩ := Finset.mem_sdiff.mp hD₀
      let S' : Finset Hred.ConnectedComponent := insert D₀ S
      let T : Finset (Fin n) := unionRed S'
      have hTsub : T ⊆ A₁c := Finset.filter_subset _ _
      have hTge : A₁c.card ≤ 2 * T.card := by
        by_contra! hTlt
        have hS'mem : S' ∈ small := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hD₀all, hSsub⟩), hTlt⟩
        have hle := hSmax S' hS'mem
        have hcard_lt : S.card < S'.card := by
          rw [Finset.card_insert_of_notMem hD₀ns]
          omega
        omega
      have hTpos : 0 < T.card := by omega
      have hunion_eq : T = unionRed S ∪ redPart D₀ := by
        ext x
        simp only [T, unionRed, redPart, S', Finset.mem_union, Finset.mem_filter,
          Finset.mem_insert]
        tauto
      have hTlt : T.card < A₁c.card := by
        have hcard_le : T.card ≤ (unionRed S).card + (redPart D₀).card := by
          rw [hunion_eq]
          exact Finset.card_union_le _ _
        have hD₀lt := hhalf D₀ hD₀all
        omega
      have hdiff_ne : (A₁c \ T).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        omega
      obtain ⟨x', hx'⟩ := hdiff_ne
      obtain ⟨hx'A, hx'T⟩ := Finset.mem_sdiff.mp hx'
      refine ⟨T, x', hx'A, hTsub, hx'T, Finset.card_pos.mp hTpos, hTge, fun x hx ↦ ?_⟩
      have hxS' : Hred.connectedComponentMk (Sum.inl x) ∈ S' := (Finset.mem_filter.mp hx).2
      have hx'nS' : Hred.connectedComponentMk (Sum.inl x') ∉ S' :=
        fun h ↦ hx'T (Finset.mem_filter.mpr ⟨hx'A, h⟩)
      exact fun heq ↦ hx'nS' (heq ▸ hxS')
  obtain ⟨T, x', hx'A, hTsub, hx'T, hTne, hTge, hTcomp⟩ := hex_split
  have hunion_sub :
      (⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)) ⊆
        Sum.inr '' (B₁c : Set (Fin n)) := by
    intro v hv
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hv
    obtain ⟨x, hxT, hv1, hv2⟩ := hv
    obtain ⟨y, rfl, hadj₁⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv1
    obtain ⟨y', hy'eq, hadj₂⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv2
    cases hy'eq
    refine ⟨y, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩), rfl⟩
    intro hyB₁
    have hx'n : x' ∉ leftSide comp := (Finset.mem_sdiff.mp hx'A).2
    have hxn : x ∉ leftSide comp := (Finset.mem_sdiff.mp (hTsub hxT)).2
    have hcol₁ : C.get (Sum.inl x') (Sum.inr y) hadj₁ = false := by
      simpa [hcomp] using
        color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hx'n hyB₁ hadj₁
    have hcol₂ : C.get (Sum.inl x) (Sum.inr y) hadj₂ = false := by
      simpa [hcomp] using
        color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hyB₁ hadj₂
    have ha₁ : Hred.Adj (Sum.inl x) (Sum.inr y) :=
      (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj₂, hcol₂⟩
    have ha₂ : Hred.Adj (Sum.inr y) (Sum.inl x') :=
      SimpleGraph.adj_symm _ ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj₁, hcol₁⟩)
    exact hTcomp x hxT (SimpleGraph.ConnectedComponent.eq.mpr (ha₁.reachable.trans ha₂.reachable))
  have hω0 : 0 ≤ ω := by linarith
  have hexp_bound := union_codegree_lower_bound_of_lognExpanding_inl hn hω0
    hexp_inl hx'T hTne
  have hncard_le :
      ((⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
        (B₁c.card : ℝ) := by
    have h1 : (⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard ≤
        B₁c.card := by
      calc (⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard
          ≤ (Sum.inr '' (B₁c : Set (Fin n))).ncard :=
            Set.ncard_le_ncard hunion_sub ((B₁c.finite_toSet).image Sum.inr)
        _ = (B₁c : Set (Fin n)).ncard := Set.ncard_image_of_injective _ Sum.inr_injective
        _ = B₁c.card := Set.ncard_coe_finset B₁c
    exact_mod_cast h1
  have hmin_le : min ((T.card : ℝ) * Real.log n)
      ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) * ω ≤ (B₁c.card : ℝ) :=
    hexp_bound.trans hncard_le
  have hlog_gt_one : 1 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hr_pos : 0 < Real.sqrt (n * Real.log n) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans hlog_gt_one))
  rcases min_cases ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) with
    ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq] at hmin_le
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTne.card_pos
    have hB_le_2T : (B₁c.card : ℝ) ≤ 2 * (T.card : ℝ) := by
      have hnat : B₁c.card ≤ 2 * T.card := hcard_le.trans hTge
      exact_mod_cast hnat
    have hmul_gt : 2 * (T.card : ℝ) < (T.card : ℝ) * Real.log n * ω := by
      have h2 : (2 : ℝ) < Real.log n * ω := by nlinarith
      nlinarith
    linarith
  · rw [hmin_eq] at hmin_le
    nlinarith

/-- **Case 1**: if `comp` is a monochromatic component (of either colour) whose left and right
complements both have cardinality strictly less than `200 * sqrt (n * log n)`, then `G` admits
a 3-component monochromatic cover. -/
theorem exists_three_cover_of_small_complement {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {ω : ℝ} (hω : 400 ≤ ω)
    (hcod_inl : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).Nonempty)
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    (hexp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    (hexp_inr : ∀ y' : Fin n, ∀ T : Finset (Fin n),
      y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (T.card : ℝ) * Real.log n * ω ≤
        ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C)
    (hA₁c : ((Finset.univ \ leftSide comp).card : ℝ) < 200 * Real.sqrt (n * Real.log n))
    (hB₁c : ((Finset.univ \ rightSide comp).card : ℝ) < 200 * Real.sqrt (n * Real.log n)) :
    HasMonochromaticCover G C 3 := by
  classical
  suffices htrue : ∀ {G' : SimpleGraph (Fin n ⊕ Fin n)},
      G' ≤ completeBipartiteGraph (Fin n) (Fin n) →
      (∀ u v : Fin n, u ≠ v →
        (G'.neighborSet (Sum.inl u) ∩ G'.neighborSet (Sum.inl v)).Nonempty) →
      (∀ u v : Fin n, u ≠ v →
        (G'.neighborSet (Sum.inr u) ∩ G'.neighborSet (Sum.inr v)).Nonempty) →
      (∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * ω ≤
          ((⋃ x ∈ S, G'.neighborSet (Sum.inl x') ∩ G'.neighborSet (Sum.inl x)).ncard : ℝ)) →
      (∀ y' : Fin n, ∀ T : Finset (Fin n),
        y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (T.card : ℝ) * Real.log n * ω ≤
          ((⋃ y ∈ T, G'.neighborSet (Sum.inr y') ∩ G'.neighborSet (Sum.inr y)).ncard : ℝ)) →
      ∀ {C' : G'.EdgeLabeling Bool} (comp' : MonochromaticComponent C'), comp'.1 = true →
      ((Finset.univ \ leftSide comp').card : ℝ) < 200 * Real.sqrt (n * Real.log n) →
      ((Finset.univ \ rightSide comp').card : ℝ) < 200 * Real.sqrt (n * Real.log n) →
      HasMonochromaticCover G' C' 3 by
    rcases hcol : comp.1 with _ | _
    · let comp' : MonochromaticComponent (C.compRight Bool.not) := flipComponent comp
      have hcomp' : comp'.1 = true := by simp [comp', flipComponent_fst, hcol]
      have hL : leftSide comp' = leftSide comp := leftSide_flipComponent comp
      have hR : rightSide comp' = rightSide comp := rightSide_flipComponent comp
      rw [← hasMonochromaticCover_compRight_not_iff G C 3]
      exact htrue hbip hcod_inl hcod_inr hexp_inl hexp_inr comp' hcomp'
        (hL ▸ hA₁c) (hR ▸ hB₁c)
    · exact htrue hbip hcod_inl hcod_inr hexp_inl hexp_inr comp hcol hA₁c hB₁c
  intro G' hbip' hcod_inl' hcod_inr' hexp_inl' hexp_inr' C' comp' hcomp' hA' hB'
  by_cases hle : (Finset.univ \ rightSide comp').card ≤ (Finset.univ \ leftSide comp').card
  · obtain ⟨R, hR, hsub⟩ := exists_subset_of_small_right_complement hn hbip' hω hexp_inl'
      comp' hcomp' hle hB'
    exact exists_three_cover_of_subset hn hbip' hcod_inr' comp' hcomp' R hR hsub
  · push Not at hle
    let G'' := swapBipartiteGraph G'
    let C'' := swapEdgeLabeling C'
    let φ := Equiv.sumComm (Fin n) (Fin n)
    let comp'' : MonochromaticComponent C'' := swapComponent comp'
    have hcomp'' : comp''.1 = true := by simpa [comp''] using hcomp'
    have hL'' : leftSide comp'' = rightSide comp' := leftSide_swapComponent comp'
    have hR'' : rightSide comp'' = leftSide comp' := rightSide_swapComponent comp'
    have hbip'' : G'' ≤ completeBipartiteGraph (Fin n) (Fin n) :=
      le_completeBipartiteGraph_swap hbip'
    have hcod_inr'' : ∀ u v : Fin n, u ≠ v →
        (G''.neighborSet (Sum.inr u) ∩ G''.neighborSet (Sum.inr v)).Nonempty := by
      intro u v huv
      obtain ⟨w, hw1, hw2⟩ := hcod_inl' u v huv
      refine ⟨φ.symm w, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
        simpa [φ] using hw1
      · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
        simpa [φ] using hw2
    have hexp_inl'' : ∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * ω ≤
          ((⋃ x ∈ S, G''.neighborSet (Sum.inl x') ∩ G''.neighborSet (Sum.inl x)).ncard : ℝ) := by
      intro x' S hx' hS1 hSle
      rw [union_inter_neighborSet_swap_inl]
      exact hexp_inr' x' S hx' hS1 hSle
    obtain ⟨R, hR, hsub⟩ := exists_subset_of_small_right_complement hn hbip'' hω hexp_inl''
      comp'' hcomp'' (by rw [hL'', hR'']; exact hle.le) (by rw [hR'']; exact hA')
    rw [← hasMonochromaticCover_swap_iff G' C' 3]
    exact exists_three_cover_of_subset hn hbip'' hcod_inr'' comp'' hcomp'' R hR hsub

end Case1

/-! ### 3. Case 2 and Initial Extremal Component Selection -/

section Case2AndExtremal

/-- **Case 2**: if `comp` is a blue (`true`) monochromatic component with `100 * √(n log n) ≤ |B₁|`,
`200 * √(n log n) ≤ |A₁ᶜ|`, and `|B₁ᶜ| < 200 * √(n log n)`, then `A₁ᶜ` is absorbed into a single red
component `R` and Case (1.1) yields a 3-component monochromatic cover. -/
theorem exists_three_cover_of_one_large_complement {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hdeg : ∀ v : Fin n ⊕ Fin n,
      201 * Real.sqrt (n * Real.log n) < ((G.neighborSet v).ncard : ℝ))
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    (hbig : ∀ X Y : Finset (Fin n),
      100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
      100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
      ∃ D : (inducedBipartiteGraph G X Y).ConnectedComponent,
        ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n))
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) (hcomp : comp.1 = true)
    (hB₁ : 100 * Real.sqrt (n * Real.log n) ≤ ((rightSide comp).card : ℝ))
    (hA₁c : 200 * Real.sqrt (n * Real.log n) ≤ ((Finset.univ \ leftSide comp).card : ℝ))
    (hB₁c : ((Finset.univ \ rightSide comp).card : ℝ) < 200 * Real.sqrt (n * Real.log n)) :
    HasMonochromaticCover G C 3 := by
  let r : ℝ := Real.sqrt (n * Real.log n)
  have hlog_gt_one : 1 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans hlog_gt_one))
  let A₁c : Finset (Fin n) := Finset.univ \ leftSide comp
  let B₁ : Finset (Fin n) := rightSide comp
  let B₁c : Finset (Fin n) := Finset.univ \ rightSide comp
  have hcol : ∀ x ∈ A₁c, ∀ y ∈ B₁, ∀ hadj : G.Adj (Sum.inl x) (Sum.inr y),
      C.get (Sum.inl x) (Sum.inr y) hadj = false := by
    intro x hx y hy hadj
    have hxn : x ∉ leftSide comp := (Finset.mem_sdiff.mp hx).2
    simpa [hcomp] using color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hy hadj
  obtain ⟨R, hR, hRbound⟩ := exists_monochromaticComponent_of_dense_bipartite C hr hbig
    (by linarith : 100 * r ≤ (A₁c.card : ℝ)) hB₁ hcol
  have hsub : A₁c ⊆ leftSide R := by
    intro x hx
    let Sbad : Finset (Fin n) := B₁c ∪ (B₁ \ rightSide R)
    have hSbad : (Sbad.card : ℝ) ≤ 201 * r := by
      have hcard_le : Sbad.card ≤ B₁c.card + (B₁ \ rightSide R).card := Finset.card_union_le _ _
      have hcast : (Sbad.card : ℝ) ≤ (B₁c.card : ℝ) + ((B₁ \ rightSide R).card : ℝ) := by
        exact_mod_cast hcard_le
      have hdiffR : ((B₁ \ rightSide R).card : ℝ) ≤ r := by
        have hnonneg : (0 : ℝ) ≤ ((A₁c \ leftSide R).card : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    obtain ⟨y, hySbad, hadj⟩ := exists_mem_neighborSet_inr_not_mem hbip (hdeg (Sum.inl x)) hSbad
    have hyB₁ : y ∈ B₁ := by
      by_contra hyB₁
      exact hySbad (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB₁⟩))
    have hyR : y ∈ rightSide R := by
      by_contra hyR
      exact hySbad (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB₁, hyR⟩))
    have hadj_false : (C.labelGraph false).Adj (Sum.inl x) (Sum.inr y) := by
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      exact ⟨hadj, hcol x hx y hyB₁ hadj⟩
    rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyR
    have heq_xy : (C.labelGraph false).connectedComponentMk (Sum.inl x) =
        (C.labelGraph false).connectedComponentMk (Sum.inr y) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj_false.reachable
    cases R with
    | mk rc rcomp =>
      dsimp only at hR
      subst hR
      exact heq_xy.trans hyR
  exact exists_three_cover_of_subset hn hbip hcod_inr comp hcomp R hR hsub

private lemma exists_large_side_component {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hdeg : ∀ v : Fin n ⊕ Fin n,
      201 * Real.sqrt (n * Real.log n) < ((G.neighborSet v).ncard : ℝ))
    (C : G.EdgeLabeling Bool) :
    ∃ comp : MonochromaticComponent C,
      100 * Real.sqrt (n * Real.log n) ≤
        ((max (leftSide comp).card (rightSide comp).card : ℕ) : ℝ) := by
  classical
  let x₀ : Fin n := ⟨0, by omega⟩
  let BT : Finset (Fin n) := Finset.univ.filter fun y ↦
    ∃ h : G.Adj (Sum.inl x₀) (Sum.inr y), C.get (Sum.inl x₀) (Sum.inr y) h = true
  let BF : Finset (Fin n) := Finset.univ.filter fun y ↦
    ∃ h : G.Adj (Sum.inl x₀) (Sum.inr y), C.get (Sum.inl x₀) (Sum.inr y) h = false
  have hsubN :
      G.neighborSet (Sum.inl x₀) ⊆ Sum.inr '' ((BT ∪ BF : Finset (Fin n)) : Set (Fin n)) := by
    intro v hv
    obtain ⟨y, rfl, hadj⟩ := inr_mem_neighborSet_of_le_completeBipartite hbip hv
    refine ⟨y, Finset.mem_coe.mpr ?_, rfl⟩
    cases hcol : C.get (Sum.inl x₀) (Sum.inr y) hadj
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj, hcol⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj, hcol⟩)
  have hncard : (G.neighborSet (Sum.inl x₀)).ncard ≤ BT.card + BF.card := by
    calc (G.neighborSet (Sum.inl x₀)).ncard
        ≤ (Sum.inr '' ((BT ∪ BF : Finset (Fin n)) : Set (Fin n))).ncard :=
          Set.ncard_le_ncard hsubN (((BT ∪ BF).finite_toSet).image Sum.inr)
      _ = ((BT ∪ BF : Finset (Fin n)) : Set (Fin n)).ncard :=
          Set.ncard_image_of_injective _ Sum.inr_injective
      _ = (BT ∪ BF).card := Set.ncard_coe_finset _
      _ ≤ BT.card + BF.card := Finset.card_union_le BT BF
  have hcast : ((G.neighborSet (Sum.inl x₀)).ncard : ℝ) ≤ (BT.card : ℝ) + (BF.card : ℝ) := by
    exact_mod_cast hncard
  have hdeg0 := hdeg (Sum.inl x₀)
  have hlog_gt_one : 1 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hr_pos : 0 < Real.sqrt (n * Real.log n) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans hlog_gt_one))
  by_cases hT : 100 * Real.sqrt (n * Real.log n) ≤ (BT.card : ℝ)
  · let comp : MonochromaticComponent C :=
      ⟨true, (C.labelGraph true).connectedComponentMk (Sum.inl x₀)⟩
    have hBT_sub : BT ⊆ rightSide comp := by
      intro y hy
      obtain ⟨_, hadj, hcol⟩ := Finset.mem_filter.mp hy
      have hadj_t : (C.labelGraph true).Adj (Sum.inl x₀) (Sum.inr y) := by
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        exact ⟨hadj, hcol⟩
      rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_t.reachable).symm
    have hle_max : (BT.card : ℝ) ≤
        ((max (leftSide comp).card (rightSide comp).card : ℕ) : ℝ) := by
      have hnat : BT.card ≤ max (leftSide comp).card (rightSide comp).card :=
        (Finset.card_le_card hBT_sub).trans (le_max_right _ _)
      exact_mod_cast hnat
    exact ⟨comp, hT.trans hle_max⟩
  · have hF : 100 * Real.sqrt (n * Real.log n) ≤ (BF.card : ℝ) := by linarith
    let comp : MonochromaticComponent C :=
      ⟨false, (C.labelGraph false).connectedComponentMk (Sum.inl x₀)⟩
    have hBF_sub : BF ⊆ rightSide comp := by
      intro y hy
      obtain ⟨_, hadj, hcol⟩ := Finset.mem_filter.mp hy
      have hadj_f : (C.labelGraph false).Adj (Sum.inl x₀) (Sum.inr y) := by
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        exact ⟨hadj, hcol⟩
      rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_f.reachable).symm
    have hle_max : (BF.card : ℝ) ≤
        ((max (leftSide comp).card (rightSide comp).card : ℕ) : ℝ) := by
      have hnat : BF.card ≤ max (leftSide comp).card (rightSide comp).card :=
        (Finset.card_le_card hBF_sub).trans (le_max_right _ _)
      exact_mod_cast hnat
    exact ⟨comp, hF.trans hle_max⟩

private lemma exists_balanced_large_component_aux {n : ℕ} (hn : 3 ≤ n)
    (hn_size : 400 * Real.sqrt (n * Real.log n) ≤ (n : ℝ))
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hdeg : ∀ v : Fin n ⊕ Fin n,
      201 * Real.sqrt (n * Real.log n) < ((G.neighborSet v).ncard : ℝ))
    (hcod_inl : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).Nonempty)
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    {ω : ℝ}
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
    (C : G.EdgeLabeling Bool) (comp : MonochromaticComponent C) (hcomp : comp.1 = true)
    (hside : (leftSide comp).card ≤ (rightSide comp).card)
    (hmax : ∀ comp' : MonochromaticComponent C,
      max (leftSide comp').card (rightSide comp').card ≤ (rightSide comp).card)
    (hlarge : 100 * Real.sqrt (n * Real.log n) ≤ ((rightSide comp).card : ℝ)) :
    ∃ (G' : SimpleGraph (Fin n ⊕ Fin n)) (C' : G'.EdgeLabeling Bool)
      (comp' : MonochromaticComponent C'),
      (HasMonochromaticCover G' C' 3 ↔ HasMonochromaticCover G C 3) ∧
      (G' ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
      (∀ v : Fin n ⊕ Fin n, 201 * Real.sqrt (n * Real.log n) < ((G'.neighborSet v).ncard : ℝ)) ∧
      (∀ u v : Fin n, u ≠ v →
        (G'.neighborSet (Sum.inl u) ∩ G'.neighborSet (Sum.inl v)).Nonempty) ∧
      (∀ u v : Fin n, u ≠ v →
        (G'.neighborSet (Sum.inr u) ∩ G'.neighborSet (Sum.inr v)).Nonempty) ∧
      (∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * ω ≤
          ((⋃ x ∈ S, G'.neighborSet (Sum.inl x') ∩ G'.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
      (∀ y' : Fin n, ∀ T : Finset (Fin n),
        y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (T.card : ℝ) * Real.log n * ω ≤
          ((⋃ y ∈ T, G'.neighborSet (Sum.inr y') ∩ G'.neighborSet (Sum.inr y)).ncard : ℝ)) ∧
      (∀ X Y : Finset (Fin n),
        100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
        100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
        ∃ D : (inducedBipartiteGraph G' X Y).ConnectedComponent,
          ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n)) ∧
      comp'.1 = true ∧
      (n : ℝ) / 2 - 100 * Real.sqrt (n * Real.log n) ≤ ((leftSide comp').card : ℝ) ∧
      (leftSide comp').card ≤ (rightSide comp').card := by
  let r : ℝ := Real.sqrt (n * Real.log n)
  have hlog_gt_one : 1 < Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans hlog_gt_one))
  let A₁ := leftSide comp
  let B₁ := rightSide comp
  let A₁c := Finset.univ \ A₁
  have hA₁c_card : (A₁c.card : ℝ) = (n : ℝ) - (A₁.card : ℝ) := by
    have hsub : A₁c.card = n - A₁.card := by
      have hs : A₁c.card = (Finset.univ : Finset (Fin n)).card - (A₁ ∩ Finset.univ).card :=
        Finset.card_sdiff
      simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hs
      exact hs
    have hle : A₁.card ≤ n := by simpa using Finset.card_le_univ A₁
    rw [hsub, Nat.cast_sub hle]
  have hcol : ∀ x ∈ A₁c, ∀ y ∈ B₁, ∀ hadj : G.Adj (Sum.inl x) (Sum.inr y),
      C.get (Sum.inl x) (Sum.inr y) hadj = false := by
    intro x hx y hy hadj
    have hxn : x ∉ A₁ := (Finset.mem_sdiff.mp hx).2
    simpa [hcomp] using color_eq_not_of_not_mem_leftSide_of_mem_rightSide comp hxn hy hadj
  have hB₁_gt : (n : ℝ) / 2 - r < (B₁.card : ℝ) := by
    by_contra! hB₁_le
    have hA₁_le : (A₁.card : ℝ) ≤ (B₁.card : ℝ) := by exact_mod_cast hside
    have hA₁c_ge : 100 * r ≤ (A₁c.card : ℝ) := by linarith
    obtain ⟨R, hR, hRbound⟩ := exists_monochromaticComponent_of_dense_bipartite C hr hbig
      hA₁c_ge hlarge hcol
    have hR_left : (n : ℝ) / 2 ≤ ((leftSide R).card : ℝ) := by
      have hsub1 : (A₁c \ leftSide R).card + (A₁c ∩ leftSide R).card = A₁c.card :=
        Finset.card_sdiff_add_card_inter A₁c (leftSide R)
      have hle1 : (A₁c ∩ leftSide R).card ≤ (leftSide R).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hcast1 : ((A₁c \ leftSide R).card : ℝ) + ((leftSide R).card : ℝ) ≥ (A₁c.card : ℝ) := by
        have hnat : A₁c.card ≤ (A₁c \ leftSide R).card + (leftSide R).card := by omega
        exact_mod_cast hnat
      have hdiffR : ((A₁c \ leftSide R).card : ℝ) ≤ r := by
        have hnonneg : (0 : ℝ) ≤ ((B₁ \ rightSide R).card : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    have hmaxR : ((leftSide R).card : ℝ) ≤ (B₁.card : ℝ) := by
      have hnat : (leftSide R).card ≤ B₁.card := (le_max_left _ _).trans (hmax R)
      exact_mod_cast hnat
    linarith
  by_cases hA₁_ge : (n : ℝ) / 2 - 100 * r ≤ (A₁.card : ℝ)
  · exact ⟨G, C, comp, Iff.rfl, hbip, hdeg, hcod_inl, hcod_inr, hexp_inl, hexp_inr, hbig,
      hcomp, hA₁_ge, hside⟩
  · push Not at hA₁_ge
    have hA₁c_ge : 100 * r ≤ (A₁c.card : ℝ) := by linarith
    have hB₁_ge : 100 * r ≤ (B₁.card : ℝ) := by linarith
    obtain ⟨R, hR, hRbound⟩ := exists_monochromaticComponent_of_dense_bipartite C hr hbig
      hA₁c_ge hB₁_ge hcol
    have hdiffL : ((A₁c \ leftSide R).card : ℝ) ≤ r := by
      have hnonneg : (0 : ℝ) ≤ ((B₁ \ rightSide R).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hdiffR : ((B₁ \ rightSide R).card : ℝ) ≤ r := by
      have hnonneg : (0 : ℝ) ≤ ((A₁c \ leftSide R).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hR_left : (n : ℝ) / 2 - 100 * r ≤ ((leftSide R).card : ℝ) := by
      have hsub1 : (A₁c \ leftSide R).card + (A₁c ∩ leftSide R).card = A₁c.card :=
        Finset.card_sdiff_add_card_inter A₁c (leftSide R)
      have hle1 : (A₁c ∩ leftSide R).card ≤ (leftSide R).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hcast1 :
          (A₁c.card : ℝ) ≤ ((A₁c \ leftSide R).card : ℝ) + ((leftSide R).card : ℝ) := by
        have hnat : A₁c.card ≤ (A₁c \ leftSide R).card + (leftSide R).card := by omega
        exact_mod_cast hnat
      linarith
    have hR_right : (n : ℝ) / 2 - 100 * r ≤ ((rightSide R).card : ℝ) := by
      have hsub2 : (B₁ \ rightSide R).card + (B₁ ∩ rightSide R).card = B₁.card :=
        Finset.card_sdiff_add_card_inter B₁ (rightSide R)
      have hle2 : (B₁ ∩ rightSide R).card ≤ (rightSide R).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hcast2 :
          (B₁.card : ℝ) ≤ ((B₁ \ rightSide R).card : ℝ) + ((rightSide R).card : ℝ) := by
        have hnat : B₁.card ≤ (B₁ \ rightSide R).card + (rightSide R).card := by omega
        exact_mod_cast hnat
      linarith
    let C₁ := C.compRight Bool.not
    let R₁ : MonochromaticComponent C₁ := flipComponent R
    have hR₁_col : R₁.1 = true := by simp [R₁, flipComponent_fst, hR]
    have hR₁L : leftSide R₁ = leftSide R := leftSide_flipComponent R
    have hR₁R : rightSide R₁ = rightSide R := rightSide_flipComponent R
    by_cases hLR₁ : (leftSide R₁).card ≤ (rightSide R₁).card
    · refine ⟨G, C₁, R₁, hasMonochromaticCover_compRight_not_iff G C 3, hbip, hdeg,
        hcod_inl, hcod_inr, hexp_inl, hexp_inr, hbig, hR₁_col, ?_, hLR₁⟩
      rw [hR₁L]
      exact hR_left
    · push Not at hLR₁
      let G₂ := swapBipartiteGraph G
      let C₂ := swapEdgeLabeling C₁
      let φ := Equiv.sumComm (Fin n) (Fin n)
      let R₂ : MonochromaticComponent C₂ := swapComponent R₁
      have hR₂_col : R₂.1 = true := by simp [R₂, swapComponent_fst, hR₁_col]
      have hR₂L : leftSide R₂ = rightSide R₁ := leftSide_swapComponent R₁
      have hR₂R : rightSide R₂ = leftSide R₁ := rightSide_swapComponent R₁
      refine ⟨G₂, C₂, R₂,
        (hasMonochromaticCover_swap_iff G C₁ 3).trans
          (hasMonochromaticCover_compRight_not_iff G C 3),
        le_completeBipartiteGraph_swap hbip, ?_, ?_, ?_, ?_, ?_,
        big_component_swap hbig, hR₂_col, ?_, ?_⟩
      · intro v
        rw [ncard_neighborSet_swap]
        exact hdeg _
      · intro u v huv
        obtain ⟨w, hw1, hw2⟩ := hcod_inr u v huv
        refine ⟨φ.symm w, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw1
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw2
      · intro u v huv
        obtain ⟨w, hw1, hw2⟩ := hcod_inl u v huv
        refine ⟨φ.symm w, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw1
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw2
      · intro x' S hx' hS1 hSle
        rw [union_inter_neighborSet_swap_inl]
        exact hexp_inr x' S hx' hS1 hSle
      · intro y' T hy' hT1 hTle
        rw [union_inter_neighborSet_swap_inr]
        exact hexp_inl y' T hy' hT1 hTle
      · rw [hR₂L, hR₁R]
        exact hR_right
      · rw [hR₂L, hR₂R]
        exact hLR₁.le

/-- **Initial extremal component reduction**: given `G` and a 2-edge-colouring `C`, after optional
colour-flip and bipartition-swap symmetries we obtain `(G', C')` preserving `HasMonochromaticCover`
and all pseudorandom hypotheses together with a blue (`true`) monochromatic component `comp'`
satisfying `n / 2 - 100 * √(n log n) ≤ |leftSide comp'| ≤ |rightSide comp'|`. -/
theorem exists_balanced_large_component {n : ℕ} (hn : 3 ≤ n)
    (hn_size : 400 * Real.sqrt (n * Real.log n) ≤ (n : ℝ))
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hdeg : ∀ v : Fin n ⊕ Fin n,
      201 * Real.sqrt (n * Real.log n) < ((G.neighborSet v).ncard : ℝ))
    (hcod_inl : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).Nonempty)
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    {ω : ℝ}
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
    (C : G.EdgeLabeling Bool) :
    ∃ (G' : SimpleGraph (Fin n ⊕ Fin n)) (C' : G'.EdgeLabeling Bool)
      (comp' : MonochromaticComponent C'),
      (HasMonochromaticCover G' C' 3 ↔ HasMonochromaticCover G C 3) ∧
      (G' ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
      (∀ v : Fin n ⊕ Fin n, 201 * Real.sqrt (n * Real.log n) < ((G'.neighborSet v).ncard : ℝ)) ∧
      (∀ u v : Fin n, u ≠ v →
        (G'.neighborSet (Sum.inl u) ∩ G'.neighborSet (Sum.inl v)).Nonempty) ∧
      (∀ u v : Fin n, u ≠ v →
        (G'.neighborSet (Sum.inr u) ∩ G'.neighborSet (Sum.inr v)).Nonempty) ∧
      (∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * ω ≤
          ((⋃ x ∈ S, G'.neighborSet (Sum.inl x') ∩ G'.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
      (∀ y' : Fin n, ∀ T : Finset (Fin n),
        y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (T.card : ℝ) * Real.log n * ω ≤
          ((⋃ y ∈ T, G'.neighborSet (Sum.inr y') ∩ G'.neighborSet (Sum.inr y)).ncard : ℝ)) ∧
      (∀ X Y : Finset (Fin n),
        100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
        100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
        ∃ D : (inducedBipartiteGraph G' X Y).ConnectedComponent,
          ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n)) ∧
      comp'.1 = true ∧
      (n : ℝ) / 2 - 100 * Real.sqrt (n * Real.log n) ≤ ((leftSide comp').card : ℝ) ∧
      (leftSide comp').card ≤ (rightSide comp').card := by
  classical
  let sizes : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦
    ∃ comp : MonochromaticComponent C,
      max (leftSide comp).card (rightSide comp).card = k
  obtain ⟨comp₀, hcomp₀⟩ := exists_large_side_component hn hbip hdeg C
  have hmax_le : max (leftSide comp₀).card (rightSide comp₀).card ≤ n :=
    max_le (by simpa using Finset.card_le_univ (leftSide comp₀))
      (by simpa using Finset.card_le_univ (rightSide comp₀))
  have hne : sizes.Nonempty :=
    ⟨max (leftSide comp₀).card (rightSide comp₀).card,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmax_le), comp₀, rfl⟩⟩
  let kmax := sizes.max' hne
  have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes hne
  obtain ⟨comp, hkmax_eq⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hmax_all : ∀ comp' : MonochromaticComponent C,
      max (leftSide comp').card (rightSide comp').card ≤ kmax := by
    intro comp'
    have hle_n : max (leftSide comp').card (rightSide comp').card ≤ n :=
      max_le (by simpa using Finset.card_le_univ (leftSide comp'))
        (by simpa using Finset.card_le_univ (rightSide comp'))
    exact Finset.le_max' sizes _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_n), comp', rfl⟩)
  have hlarge : 100 * Real.sqrt (n * Real.log n) ≤ (kmax : ℝ) := by
    have hle : max (leftSide comp₀).card (rightSide comp₀).card ≤ kmax := hmax_all comp₀
    have hcast : ((max (leftSide comp₀).card (rightSide comp₀).card : ℕ) : ℝ) ≤ (kmax : ℝ) := by
      exact_mod_cast hle
    exact hcomp₀.trans hcast
  suffices htrue : ∀ {G₁ : SimpleGraph (Fin n ⊕ Fin n)} {C₁ : G₁.EdgeLabeling Bool},
      (HasMonochromaticCover G₁ C₁ 3 ↔ HasMonochromaticCover G C 3) →
      (G₁ ≤ completeBipartiteGraph (Fin n) (Fin n)) →
      (∀ v : Fin n ⊕ Fin n, 201 * Real.sqrt (n * Real.log n) < ((G₁.neighborSet v).ncard : ℝ)) →
      (∀ u v : Fin n, u ≠ v →
        (G₁.neighborSet (Sum.inl u) ∩ G₁.neighborSet (Sum.inl v)).Nonempty) →
      (∀ u v : Fin n, u ≠ v →
        (G₁.neighborSet (Sum.inr u) ∩ G₁.neighborSet (Sum.inr v)).Nonempty) →
      (∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * ω ≤
          ((⋃ x ∈ S, G₁.neighborSet (Sum.inl x') ∩ G₁.neighborSet (Sum.inl x)).ncard : ℝ)) →
      (∀ y' : Fin n, ∀ T : Finset (Fin n),
        y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (T.card : ℝ) * Real.log n * ω ≤
          ((⋃ y ∈ T, G₁.neighborSet (Sum.inr y') ∩ G₁.neighborSet (Sum.inr y)).ncard : ℝ)) →
      (∀ X Y : Finset (Fin n),
        100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
        100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
        ∃ D : (inducedBipartiteGraph G₁ X Y).ConnectedComponent,
          ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n)) →
      ∀ comp₁ : MonochromaticComponent C₁, comp₁.1 = true →
      (∀ comp' : MonochromaticComponent C₁,
        max (leftSide comp').card (rightSide comp').card ≤
          max (leftSide comp₁).card (rightSide comp₁).card) →
      100 * Real.sqrt (n * Real.log n) ≤
        ((max (leftSide comp₁).card (rightSide comp₁).card : ℕ) : ℝ) →
      ∃ (G' : SimpleGraph (Fin n ⊕ Fin n)) (C' : G'.EdgeLabeling Bool)
        (comp' : MonochromaticComponent C'),
        (HasMonochromaticCover G' C' 3 ↔ HasMonochromaticCover G C 3) ∧
        (G' ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
        (∀ v : Fin n ⊕ Fin n, 201 * Real.sqrt (n * Real.log n) < ((G'.neighborSet v).ncard : ℝ)) ∧
        (∀ u v : Fin n, u ≠ v →
          (G'.neighborSet (Sum.inl u) ∩ G'.neighborSet (Sum.inl v)).Nonempty) ∧
        (∀ u v : Fin n, u ≠ v →
          (G'.neighborSet (Sum.inr u) ∩ G'.neighborSet (Sum.inr v)).Nonempty) ∧
        (∀ x' : Fin n, ∀ S : Finset (Fin n),
          x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
          (S.card : ℝ) * Real.log n * ω ≤
            ((⋃ x ∈ S, G'.neighborSet (Sum.inl x') ∩ G'.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
        (∀ y' : Fin n, ∀ T : Finset (Fin n),
          y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
          (T.card : ℝ) * Real.log n * ω ≤
            ((⋃ y ∈ T, G'.neighborSet (Sum.inr y') ∩ G'.neighborSet (Sum.inr y)).ncard : ℝ)) ∧
        (∀ X Y : Finset (Fin n),
          100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
          100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
          ∃ D : (inducedBipartiteGraph G' X Y).ConnectedComponent,
            ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n)) ∧
        comp'.1 = true ∧
        (n : ℝ) / 2 - 100 * Real.sqrt (n * Real.log n) ≤ ((leftSide comp').card : ℝ) ∧
        (leftSide comp').card ≤ (rightSide comp').card by
    rcases hcol : comp.1 with _ | _
    · let C₁ := C.compRight Bool.not
      let comp₁ : MonochromaticComponent C₁ := flipComponent comp
      have hcomp₁ : comp₁.1 = true := by simp [comp₁, flipComponent_fst, hcol]
      have hL₁ : leftSide comp₁ = leftSide comp := leftSide_flipComponent comp
      have hR₁ : rightSide comp₁ = rightSide comp := rightSide_flipComponent comp
      refine htrue (hasMonochromaticCover_compRight_not_iff G C 3) hbip hdeg hcod_inl hcod_inr
        hexp_inl hexp_inr hbig comp₁ hcomp₁ (fun comp' ↦ ?_) ?_
      · let comp₀' : MonochromaticComponent C := unflipComponent comp'
        have hL' : leftSide comp' = leftSide comp₀' := (leftSide_unflipComponent comp').symm
        have hR' : rightSide comp' = rightSide comp₀' := (rightSide_unflipComponent comp').symm
        rw [hL', hR', hL₁, hR₁, hkmax_eq]
        exact hmax_all comp₀'
      · rw [hL₁, hR₁, hkmax_eq]
        exact hlarge
    · exact htrue Iff.rfl hbip hdeg hcod_inl hcod_inr hexp_inl hexp_inr hbig comp hcol
        (fun comp' ↦ hkmax_eq ▸ hmax_all comp') (hkmax_eq ▸ hlarge)
  intro G₁ C₁ hcov₁ hbip₁ hdeg₁ hcod_inl₁ hcod_inr₁ hexp_inl₁ hexp_inr₁ hbig₁ comp₁ hcomp₁
    hmax₁ hlarge₁
  by_cases hside₁ : (leftSide comp₁).card ≤ (rightSide comp₁).card
  · have hmax_eq : max (leftSide comp₁).card (rightSide comp₁).card = (rightSide comp₁).card :=
      max_eq_right hside₁
    obtain ⟨G', C', comp', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      exists_balanced_large_component_aux hn hn_size hbip₁ hdeg₁ hcod_inl₁ hcod_inr₁
        hexp_inl₁ hexp_inr₁ hbig₁ C₁ comp₁ hcomp₁ hside₁
        (fun comp' ↦ hmax_eq ▸ hmax₁ comp') (hmax_eq ▸ hlarge₁)
    exact ⟨G', C', comp', h1.trans hcov₁, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · push Not at hside₁
    let G₂ := swapBipartiteGraph G₁
    let C₂ := swapEdgeLabeling C₁
    let φ := Equiv.sumComm (Fin n) (Fin n)
    let comp₂ : MonochromaticComponent C₂ := swapComponent comp₁
    have hcomp₂ : comp₂.1 = true := by simp [comp₂, swapComponent_fst, hcomp₁]
    have hL₂ : leftSide comp₂ = rightSide comp₁ := leftSide_swapComponent comp₁
    have hR₂ : rightSide comp₂ = leftSide comp₁ := rightSide_swapComponent comp₁
    have hside₂ : (leftSide comp₂).card ≤ (rightSide comp₂).card := by
      rw [hL₂, hR₂]
      exact hside₁.le
    have hmax₂ : ∀ comp' : MonochromaticComponent C₂,
        max (leftSide comp').card (rightSide comp').card ≤ (rightSide comp₂).card := by
      intro comp'
      let comp₁' : MonochromaticComponent C₁ := unswapComponent comp'
      have hL' : leftSide comp₁' = rightSide comp' := leftSide_unswapComponent comp'
      have hR' : rightSide comp₁' = leftSide comp' := rightSide_unswapComponent comp'
      rw [← hL', ← hR', max_comm, hR₂]
      have hm := hmax₁ comp₁'
      rwa [max_eq_left hside₁.le] at hm
    have hlarge₂ : 100 * Real.sqrt (n * Real.log n) ≤ ((rightSide comp₂).card : ℝ) := by
      rw [hR₂]
      rwa [max_eq_left hside₁.le] at hlarge₁
    obtain ⟨G', C', comp', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      exists_balanced_large_component_aux hn hn_size
        (le_completeBipartiteGraph_swap hbip₁)
        (fun v ↦ by rw [ncard_neighborSet_swap]; exact hdeg₁ _)
        (fun u v huv ↦ by
          obtain ⟨w, hw1, hw2⟩ := hcod_inr₁ u v huv
          refine ⟨φ.symm w, ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
            simpa [φ] using hw1
          · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
            simpa [φ] using hw2)
        (fun u v huv ↦ by
          obtain ⟨w, hw1, hw2⟩ := hcod_inl₁ u v huv
          refine ⟨φ.symm w, ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
            simpa [φ] using hw1
          · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
            simpa [φ] using hw2)
        (fun x' S hx' hS1 hSle ↦ by
          rw [union_inter_neighborSet_swap_inl]
          exact hexp_inr₁ x' S hx' hS1 hSle)
        (fun y' T hy' hT1 hTle ↦ by
          rw [union_inter_neighborSet_swap_inr]
          exact hexp_inl₁ y' T hy' hT1 hTle)
        (big_component_swap hbig₁) C₂ comp₂ hcomp₂ hside₂ hmax₂ hlarge₂
    exact ⟨G', C', comp', h1.trans ((hasMonochromaticCover_swap_iff G₁ C₁ 3).trans hcov₁),
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Case2AndExtremal

end Papers.arxiv_2609_17567
