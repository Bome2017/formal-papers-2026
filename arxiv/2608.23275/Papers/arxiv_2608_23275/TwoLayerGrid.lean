module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.DegreeBounds
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith

/-!
# Two-Layer Grid Sharpness Construction

This module formalizes the Section 5 sharpness construction (`twoLayerGridSplitSystem`) from Wu
and Grünewald (`arXiv:2608.23275v1`) under standard Lean axioms:

* `Papers.arxiv_2608_23275.gridPairSet`, `Papers.arxiv_2608_23275.gridSplit₀`,
  `Papers.arxiv_2608_23275.gridSplit₁`, `Papers.arxiv_2608_23275.twoLayerGridSplitSystem`:
  the two-layer grid split system `S_n` on `{1, ..., n}`.
* `Papers.arxiv_2608_23275.isTwoWeaklyCompatible_twoLayerGridSplitSystem`: `S_n` is $2$-weakly
  compatible for every `n : ℕ`.
* `Papers.arxiv_2608_23275.card_twoLayerGridSplitSystem`,
  `Papers.arxiv_2608_23275.card_twoLayerGridSplitSystem_of_two_le`,
  `Papers.arxiv_2608_23275.card_twoLayerGridSplitSystem_four_ne`: repaired cardinality
  `n ^ 2 - 3 * n + 4` (for `3 ≤ n`, and `n ^ 2 + 4 - 3 * n` for `2 ≤ n`), together with the
  `n = 4` witness `#S_4 = 8 ≠ 4 * (4 - 1)`.
* `Papers.arxiv_2608_23275.deg_twoLayerGridSplitSystem_eq_five₀`,
  `Papers.arxiv_2608_23275.deg_twoLayerGridSplitSystem_eq_five₁`,
  `Papers.arxiv_2608_23275.deg_twoLayerGridSplitSystem_five_ne`: interior vertices with
  `3 < i < j < n` have total degree `5` in `G_2(S_n)`, whereas `{3, 4}` at `n = 5` has degree
  `4`.
* `Papers.arxiv_2608_23275.tendsto_avgDegree_twoLayerGridSplitSystem`: the average degree of
  `G_2(S_n)` tends to `5` as `n → ∞`.

## Source correspondence

`2-wc_0726.tex`:

* Section 5, L435–449: `gridPairSet`, `gridSplit₀`, `gridSplit₁`, `twoLayerGridSplitSystem`,
  `isTwoWeaklyCompatible_twoLayerGridSplitSystem`, `card_twoLayerGridSplitSystem`,
  `deg_twoLayerGridSplitSystem_eq_five₀`, `deg_twoLayerGridSplitSystem_eq_five₁`,
  `tendsto_avgDegree_twoLayerGridSplitSystem`.

## Formalization Notes

* Section 5, L440: the source claims `#S = n * (n - 1)` for `twoLayerGridSplitSystem n`,
  overlooking the `2 * (n - 2)` collisions `gridSplit₀ n 2 j = gridSplit₁ n (j + 1) n` (`j < n`)
  and `gridSplit₀ n i n = gridSplit₁ n 2 (i - 1)` (`2 < i`), which give `#S = n ^ 2 - 3 * n + 4`
  (with `card_twoLayerGridSplitSystem_four_ne` at `n = 4`: `#S_4 = 8 ≠ 12`).
* Section 5, L440–448: the source states that both splits have degree `5` in `G_2(S_n)` whenever
  `2 < i < j < n`, whereas `i = 3` makes `i - 1 = 2` the root so adding `2` is not an arc of
  `G_2(S_n)` (`deg_twoLayerGridSplitSystem_five_ne`:
  `deg 2 (twoLayerGridSplitSystem 5) {3, 4} = 4`). The repaired index condition `3 < i < j < n`
  yields degree `5` and still gives `5 - o(1)` average degree.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section TwoLayerGridDefs

/-- Index pairs `(i, j)` with `2 ≤ i ≤ j ≤ n` parameterizing each layer of
`twoLayerGridSplitSystem n`. -/
def gridPairSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 2 n ×ˢ Icc 2 n).filter fun p ↦ p.1 ≤ p.2

/-- Definitional unfolding of `gridPairSet`. -/
lemma gridPairSet_def (n : ℕ) :
    gridPairSet n = (Icc 2 n ×ˢ Icc 2 n).filter fun p ↦ p.1 ≤ p.2 := by rfl

@[simp]
theorem mem_gridPairSet {n : ℕ} {p : ℕ × ℕ} :
    p ∈ gridPairSet n ↔ 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [gridPairSet_def, mem_filter, mem_product, mem_Icc]
  omega

/-- First-layer split `Icc i j | (Icc 1 n \ Icc i j)` on `Icc 1 n`. -/
def gridSplit₀ (n i j : ℕ) : Split (Icc 1 n) :=
  Split.ofSubset (Icc 1 n) (Icc i j ∩ Icc 1 n) inter_subset_right

/-- Definitional unfolding of `gridSplit₀`. -/
lemma gridSplit₀_def (n i j : ℕ) :
    gridSplit₀ n i j = Split.ofSubset (Icc 1 n) (Icc i j ∩ Icc 1 n) inter_subset_right := by rfl

/-- Second-layer split `(insert 1 (Icc i j)) | (Icc 1 n \ insert 1 (Icc i j))` on `Icc 1 n`. -/
def gridSplit₁ (n i j : ℕ) : Split (Icc 1 n) :=
  Split.ofSubset (Icc 1 n) (insert 1 (Icc i j) ∩ Icc 1 n) inter_subset_right

/-- Definitional unfolding of `gridSplit₁`. -/
lemma gridSplit₁_def (n i j : ℕ) :
    gridSplit₁ n i j =
      Split.ofSubset (Icc 1 n) (insert 1 (Icc i j) ∩ Icc 1 n) inter_subset_right := by rfl

/-- The two-layer grid split system `S_n` on `{1, ..., n}` from Section 5 of Wu and Grünewald. -/
def twoLayerGridSplitSystem (n : ℕ) : SplitSystem (Icc 1 n) :=
  (gridPairSet n).image (fun p ↦ gridSplit₀ n p.1 p.2) ∪
    (gridPairSet n).image (fun p ↦ gridSplit₁ n p.1 p.2)

/-- Definitional unfolding of `twoLayerGridSplitSystem`. -/
lemma twoLayerGridSplitSystem_def (n : ℕ) :
    twoLayerGridSplitSystem n =
      (gridPairSet n).image (fun p ↦ gridSplit₀ n p.1 p.2) ∪
        (gridPairSet n).image (fun p ↦ gridSplit₁ n p.1 p.2) := by rfl

private lemma Icc_inter_Icc_one {i j n : ℕ} (hi : 2 ≤ i) (hj : j ≤ n) :
    Icc i j ∩ Icc 1 n = Icc i j := by
  ext x; simp only [mem_inter, mem_Icc]; omega

private lemma insert_one_Icc_inter_Icc_one {i j n : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    insert 1 (Icc i j) ∩ Icc 1 n = insert 1 (Icc i j) := by
  ext x; simp only [mem_inter, mem_insert, mem_Icc]; omega

private lemma gridSplit₀_eq_ofSubset {n i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ n) :
    gridSplit₀ n i j = Split.ofSubset (Icc 1 n) (Icc i j) (by
      intro x hx; rw [mem_Icc] at hx ⊢; omega) := by
  rw [gridSplit₀_def]; apply Split.ext
  rw [Split.parts_ofSubset, Split.parts_ofSubset, Icc_inter_Icc_one hi hj]

private lemma gridSplit₁_eq_ofSubset {n i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    gridSplit₁ n i j = Split.ofSubset (Icc 1 n) (insert 1 (Icc i j)) (by
      intro x hx; simp only [mem_insert, mem_Icc] at hx ⊢; omega) := by
  rw [gridSplit₁_def]; apply Split.ext
  rw [Split.parts_ofSubset, Split.parts_ofSubset, insert_one_Icc_inter_Icc_one hi hij hj]

private lemma Icc_one_sdiff_Icc_two {j n : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    Icc 1 n \ Icc 2 j = insert 1 (Icc (j + 1) n) := by
  ext x; simp only [mem_sdiff, mem_Icc, mem_insert]; omega

private lemma Icc_one_sdiff_insert_one_Icc_two {j n : ℕ} (hj1 : 1 ≤ j) :
    Icc 1 n \ insert 1 (Icc 2 j) = Icc (j + 1) n := by
  ext x; simp only [mem_sdiff, mem_Icc, mem_insert]; omega

end TwoLayerGridDefs

section TwoWeakCompatibility

private def isGridTrace (T : Finset (Fin 6)) : Bool :=
  decide (T = ∅) ||
    decide (∀ x y z : Fin 6, x ≤ y → y ≤ z → x ∈ T → z ∈ T → y ∈ T) ||
    (decide (0 ∈ T) &&
      decide (∀ x y z : Fin 6, 1 ≤ x → x ≤ y → y ≤ z → x ∈ T → z ∈ T → y ∈ T))

private theorem card_filter_isGridTrace_le_three :
    ∀ u v : Fin 6, u ≠ v →
      #((Finset.univ : Finset (Fin 6)).filter
        fun z ↦ z ≠ u ∧ z ≠ v ∧ (isGridTrace {u, v, z} || isGridTrace ({u, v, z}ᶜ))) ≤ 3 := by
  decide

private lemma isGridTrace_of_Icc {n i j : ℕ} {Y : Finset ℕ} (hY : Y ⊆ Icc 1 n)
    (hYcard : #Y = 6) :
    isGridTrace (Finset.univ.filter fun k : Fin 6 ↦
      Y.orderEmbOfFin hYcard k ∈ Icc i j ∩ Icc 1 n) = true := by
  set e := Y.orderEmbOfFin hYcard
  simp only [isGridTrace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine Or.inl (Or.inr fun x y z hxy hyz hx hz ↦ ?_)
  simp only [mem_filter, mem_univ, true_and, mem_inter, mem_Icc] at hx hz ⊢
  have hexy : e x ≤ e y := e.monotone hxy
  have heyz : e y ≤ e z := e.monotone hyz
  have hey1 : 1 ≤ e y ∧ e y ≤ n := mem_Icc.mp (hY (orderEmbOfFin_mem Y hYcard y))
  exact ⟨⟨by omega, by omega⟩, hey1⟩

private lemma isGridTrace_of_insert_one_Icc {n i j : ℕ} {Y : Finset ℕ}
    (hY : Y ⊆ Icc 1 n) (hYcard : #Y = 6) :
    isGridTrace (Finset.univ.filter fun k : Fin 6 ↦
      Y.orderEmbOfFin hYcard k ∈ insert 1 (Icc i j) ∩ Icc 1 n) = true := by
  set e := Y.orderEmbOfFin hYcard
  simp only [isGridTrace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have h1e : ∀ k : Fin 6, 1 ≤ e k := fun k ↦ (mem_Icc.mp (hY (orderEmbOfFin_mem Y hYcard k))).1
  by_cases h0 : e 0 = 1
  · refine Or.inr ⟨?_, fun x y z hx1 hxy hyz hx hz ↦ ?_⟩
    · simp only [mem_filter, mem_univ, true_and, mem_inter, mem_insert, mem_Icc]
      exact ⟨Or.inl h0, h0 ▸ h1e 0, (mem_Icc.mp (hY (orderEmbOfFin_mem Y hYcard 0))).2⟩
    · simp only [mem_filter, mem_univ, true_and, mem_inter, mem_insert, mem_Icc] at hx hz ⊢
      have he0x : e 0 < e x := e.strictMono (lt_of_lt_of_le (by decide) hx1)
      have hexy : e x ≤ e y := e.monotone hxy
      have heyz : e y ≤ e z := e.monotone hyz
      have hey1 : 1 ≤ e y ∧ e y ≤ n := mem_Icc.mp (hY (orderEmbOfFin_mem Y hYcard y))
      refine ⟨Or.inr ⟨?_, ?_⟩, hey1⟩ <;> omega
  · refine Or.inl (Or.inr fun x y z hxy hyz hx hz ↦ ?_)
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_insert, mem_Icc] at hx hz ⊢
    have h0x : 1 < e x := lt_of_lt_of_le (lt_of_le_of_ne (h1e 0) (Ne.symm h0))
      (e.monotone (Fin.zero_le x))
    have h0z : 1 < e z := lt_of_lt_of_le (lt_of_le_of_ne (h1e 0) (Ne.symm h0))
      (e.monotone (Fin.zero_le z))
    have hexy : e x ≤ e y := e.monotone hxy
    have heyz : e y ≤ e z := e.monotone hyz
    have hey1 : 1 ≤ e y ∧ e y ≤ n := mem_Icc.mp (hY (orderEmbOfFin_mem Y hYcard y))
    refine ⟨Or.inr ⟨?_, ?_⟩, hey1⟩ <;> omega

private lemma isGridTrace_of_mem_restrict {n : ℕ} {Y : Finset ℕ} (hY : Y ⊆ Icc 1 n)
    (hYcard : #Y = 6) {u v z : Fin 6}
    (hsub : ({Y.orderEmbOfFin hYcard u, Y.orderEmbOfFin hYcard v,
        Y.orderEmbOfFin hYcard z} : Finset ℕ) ⊆ Y)
    (hmem : Split.ofSubset Y {Y.orderEmbOfFin hYcard u, Y.orderEmbOfFin hYcard v,
        Y.orderEmbOfFin hYcard z} hsub ∈ (twoLayerGridSplitSystem n).restrict hY) :
    (isGridTrace {u, v, z} || isGridTrace ({u, v, z}ᶜ)) = true := by
  let e := Y.orderEmbOfFin hYcard
  rw [SplitSystem.mem_restrict] at hmem
  rcases hmem with ⟨s, hs, hres⟩
  have htrace : ∀ (A : Finset ℕ) (hA : A ⊆ Icc 1 n),
      s = Split.ofSubset (Icc 1 n) A hA →
      isGridTrace (Finset.univ.filter fun k : Fin 6 ↦ e k ∈ A) = true →
      (isGridTrace {u, v, z} || isGridTrace ({u, v, z}ᶜ)) = true := by
    intro A hA hseq hT
    rw [hseq, Split.restrict_ofSubset, Split.ofSubset_eq_ofSubset_iff] at hres
    rcases hres with heq | heq
    · have hTeq : Finset.univ.filter (fun k : Fin 6 ↦ e k ∈ A) = {u, v, z} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        have hkY : e k ∈ Y := orderEmbOfFin_mem Y hYcard k
        constructor
        · intro hkA
          have hmem' : e k ∈ A ∩ Y := mem_inter.mpr ⟨hkA, hkY⟩
          rw [heq, mem_insert, mem_insert, mem_singleton] at hmem'
          rcases hmem' with h | h | h
          · exact Or.inl (e.injective h)
          · exact Or.inr (Or.inl (e.injective h))
          · exact Or.inr (Or.inr (e.injective h))
        · intro hk
          have hmem' : e k ∈ ({e u, e v, e z} : Finset ℕ) := by
            simp only [mem_insert, mem_singleton]
            rcases hk with rfl | rfl | rfl <;> simp
          rw [← heq, mem_inter] at hmem'
          exact hmem'.1
      rw [hTeq] at hT
      exact Bool.or_eq_true_iff.mpr (Or.inl hT)
    · have hTeq : Finset.univ.filter (fun k : Fin 6 ↦ e k ∈ A) = ({u, v, z}ᶜ) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton, not_or]
        have hkY : e k ∈ Y := orderEmbOfFin_mem Y hYcard k
        constructor
        · intro hkA
          have hmem' : e k ∈ A ∩ Y := mem_inter.mpr ⟨hkA, hkY⟩
          rw [heq, mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hmem'
          exact ⟨fun h ↦ hmem'.2.1 (congrArg e h), fun h ↦ hmem'.2.2.1 (congrArg e h),
            fun h ↦ hmem'.2.2.2 (congrArg e h)⟩
        · rintro ⟨hku, hkv, hkz⟩
          have hmem' : e k ∈ Y \ {e u, e v, e z} := by
            refine mem_sdiff.mpr ⟨hkY, ?_⟩
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h ↦ hku (e.injective h), fun h ↦ hkv (e.injective h),
              fun h ↦ hkz (e.injective h)⟩
          rw [← heq, mem_inter] at hmem'
          exact hmem'.1
      rw [hTeq] at hT
      exact Bool.or_eq_true_iff.mpr (Or.inr hT)
  rw [twoLayerGridSplitSystem_def, mem_union, mem_image, mem_image] at hs
  rcases hs with ⟨⟨i, j⟩, _, rfl⟩ | ⟨⟨i, j⟩, _, rfl⟩
  · exact htrace _ inter_subset_right (gridSplit₀_def n i j) (isGridTrace_of_Icc hY hYcard)
  · exact htrace _ inter_subset_right (gridSplit₁_def n i j)
      (isGridTrace_of_insert_one_Icc hY hYcard)

/-- The two-layer grid split system `twoLayerGridSplitSystem n` is $2$-weakly compatible for every
`n : ℕ`. -/
theorem isTwoWeaklyCompatible_twoLayerGridSplitSystem (n : ℕ) :
    (twoLayerGridSplitSystem n).IsTwoWeaklyCompatible := by
  rw [SplitSystem.isTwoWeaklyCompatible_iff_not_exists_six]
  rintro ⟨x₁, x₂, y₁, y₂, y₃, y₄, hx₁, hx₂, hy₁, hy₂, hy₃, hy₄, hnd, h1, h2, h3, h4⟩
  let Y : Finset ℕ := {x₁, x₂, y₁, y₂, y₃, y₄}
  have hY : Y ⊆ Icc 1 n := by
    intro w hw; simp only [Y, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hY_list : Y = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset := by ext w; simp [Y]
  have hYcard : #Y = 6 := by rw [hY_list, List.toFinset_card_of_nodup hnd]; rfl
  let e := Y.orderEmbOfFin hYcard
  have hrange : ∀ w ∈ Y, ∃ k : Fin 6, e k = w := by
    intro w hw
    have hw' : w ∈ Set.range e := by rw [range_orderEmbOfFin Y hYcard]; exact hw
    exact hw'
  obtain ⟨u, hu⟩ := hrange x₁ (by simp [Y])
  obtain ⟨v, hv⟩ := hrange x₂ (by simp [Y])
  obtain ⟨z₁, hz₁⟩ := hrange y₁ (by simp [Y])
  obtain ⟨z₂, hz₂⟩ := hrange y₂ (by simp [Y])
  obtain ⟨z₃, hz₃⟩ := hrange y₃ (by simp [Y])
  obtain ⟨z₄, hz₄⟩ := hrange y₄ (by simp [Y])
  have hndFin : [u, v, z₁, z₂, z₃, z₄].Nodup := by
    have hmap : [u, v, z₁, z₂, z₃, z₄].map e = [x₁, x₂, y₁, y₂, y₃, y₄] := by
      simp [hu, hv, hz₁, hz₂, hz₃, hz₄]
    exact List.Nodup.of_map e (hmap ▸ hnd)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hndFin
  rcases hndFin with ⟨⟨huv, huz₁, huz₂, huz₃, huz₄⟩,
    ⟨hvz₁, hvz₂, hvz₃, hvz₄⟩, ⟨hz12, hz13, hz14⟩, ⟨hz23, hz24⟩, hz34⟩
  have hsub_mem : ∀ k : Fin 6, ({e u, e v, e k} : Finset ℕ) ⊆ Y := by
    intro k w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact orderEmbOfFin_mem Y hYcard _
  have h1' : Split.ofSubset Y {e u, e v, e z₁} (hsub_mem z₁) ∈
      (twoLayerGridSplitSystem n).restrict hY := by convert h1 using 2; simp [hu, hv, hz₁]
  have h2' : Split.ofSubset Y {e u, e v, e z₂} (hsub_mem z₂) ∈
      (twoLayerGridSplitSystem n).restrict hY := by convert h2 using 2; simp [hu, hv, hz₂]
  have h3' : Split.ofSubset Y {e u, e v, e z₃} (hsub_mem z₃) ∈
      (twoLayerGridSplitSystem n).restrict hY := by convert h3 using 2; simp [hu, hv, hz₃]
  have h4' : Split.ofSubset Y {e u, e v, e z₄} (hsub_mem z₄) ∈
      (twoLayerGridSplitSystem n).restrict hY := by convert h4 using 2; simp [hu, hv, hz₄]
  have ht₁ := isGridTrace_of_mem_restrict hY hYcard (hsub_mem z₁) h1'
  have ht₂ := isGridTrace_of_mem_restrict hY hYcard (hsub_mem z₂) h2'
  have ht₃ := isGridTrace_of_mem_restrict hY hYcard (hsub_mem z₃) h3'
  have ht₄ := isGridTrace_of_mem_restrict hY hYcard (hsub_mem z₄) h4'
  let F := (Finset.univ : Finset (Fin 6)).filter
    fun z ↦ z ≠ u ∧ z ≠ v ∧ (isGridTrace {u, v, z} || isGridTrace ({u, v, z}ᶜ))
  have hsub : ({z₁, z₂, z₃, z₄} : Finset (Fin 6)) ⊆ F := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [F, mem_filter, mem_univ, true_and]
    rcases hw with h | h | h | h <;> rw [h]
    · exact ⟨Ne.symm huz₁, Ne.symm hvz₁, ht₁⟩
    · exact ⟨Ne.symm huz₂, Ne.symm hvz₂, ht₂⟩
    · exact ⟨Ne.symm huz₃, Ne.symm hvz₃, ht₃⟩
    · exact ⟨Ne.symm huz₄, Ne.symm hvz₄, ht₄⟩
  have hcard4 : #({z₁, z₂, z₃, z₄} : Finset (Fin 6)) = 4 := by
    simp [hz12, hz13, hz14, hz23, hz24, hz34]
  have hle3 : #F ≤ 3 := card_filter_isGridTrace_le_three u v huv
  have hle4 := card_le_card hsub
  omega

end TwoWeakCompatibility

section VertexSetAndCardinality

/-- Exact characterization of the root-`2` vertex set `splitVertexSet 2 (twoLayerGridSplitSystem n)`
for `2 ≤ n`: it consists of `∅`, `{1}`, all intervals `Icc i j`, and all augmented intervals
`insert 1 (Icc i j)` with `3 ≤ i ≤ j ≤ n`. -/
theorem mem_splitVertexSet_two_twoLayerGridSplitSystem {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ} :
    A ∈ splitVertexSet 2 (twoLayerGridSplitSystem n) ↔
      A = ∅ ∨ A = {1} ∨
      (∃ i j, 3 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ A = Icc i j) ∨
      (∃ i j, 3 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ A = insert 1 (Icc i j)) := by
  have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hn⟩
  rw [mem_splitVertexSet]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [twoLayerGridSplitSystem_def, mem_union, mem_image, mem_image] at hs
    rcases hs with ⟨⟨i, j⟩, hp, rfl⟩ | ⟨⟨i, j⟩, hp, rfl⟩
    · rw [mem_gridPairSet] at hp
      rcases hp with ⟨hi, hij, hjn⟩
      rw [gridSplit₀_eq_ofSubset hi hjn]
      by_cases hi2 : i = 2
      · subst hi2
        rw [Split.avoiding_ofSubset_of_mem _ (mem_Icc.mpr ⟨le_rfl, hij⟩)]
        by_cases hjn' : j = n
        · subst hjn'
          refine Or.inr (Or.inl ?_)
          rw [Icc_one_sdiff_Icc_two hij le_rfl]
          ext x; simp only [mem_insert, mem_Icc, mem_singleton]; omega
        · refine Or.inr (Or.inr (Or.inr ⟨j + 1, n, by omega, by omega, le_rfl, ?_⟩))
          exact Icc_one_sdiff_Icc_two hij hjn
      · rw [Split.avoiding_ofSubset_of_notMem _ h2n (by simp only [mem_Icc]; omega)]
        exact Or.inr (Or.inr (Or.inl ⟨i, j, by omega, hij, hjn, rfl⟩))
    · rw [mem_gridPairSet] at hp
      rcases hp with ⟨hi, hij, hjn⟩
      rw [gridSplit₁_eq_ofSubset hi hij hjn]
      by_cases hi2 : i = 2
      · subst hi2
        rw [Split.avoiding_ofSubset_of_mem _ (mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hij⟩))]
        by_cases hjn' : j = n
        · subst hjn'
          refine Or.inl ?_
          rw [Icc_one_sdiff_insert_one_Icc_two (by omega)]
          ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
        · refine Or.inr (Or.inr (Or.inl ⟨j + 1, n, by omega, by omega, le_rfl, ?_⟩))
          exact Icc_one_sdiff_insert_one_Icc_two (by omega)
      · rw [Split.avoiding_ofSubset_of_notMem _ h2n (by simp only [mem_insert, mem_Icc]; omega)]
        exact Or.inr (Or.inr (Or.inr ⟨i, j, by omega, hij, hjn, rfl⟩))
  · rintro (rfl | rfl | ⟨i, j, hi, hij, hjn, rfl⟩ | ⟨i, j, hi, hij, hjn, rfl⟩)
    · refine ⟨gridSplit₁ n 2 n, ?_, ?_⟩
      · rw [twoLayerGridSplitSystem_def, mem_union]
        exact Or.inr (mem_image.mpr ⟨(2, n), mem_gridPairSet.mpr ⟨le_rfl, hn, le_rfl⟩, rfl⟩)
      · rw [gridSplit₁_eq_ofSubset le_rfl hn le_rfl,
          Split.avoiding_ofSubset_of_mem _ (mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hn⟩)),
          Icc_one_sdiff_insert_one_Icc_two (by omega)]
        ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
    · refine ⟨gridSplit₀ n 2 n, ?_, ?_⟩
      · rw [twoLayerGridSplitSystem_def, mem_union]
        exact Or.inl (mem_image.mpr ⟨(2, n), mem_gridPairSet.mpr ⟨le_rfl, hn, le_rfl⟩, rfl⟩)
      · rw [gridSplit₀_eq_ofSubset le_rfl le_rfl,
          Split.avoiding_ofSubset_of_mem _ (mem_Icc.mpr ⟨le_rfl, hn⟩),
          Icc_one_sdiff_Icc_two hn le_rfl]
        ext x; simp only [mem_insert, mem_Icc, mem_singleton]; omega
    · refine ⟨gridSplit₀ n i j, ?_, ?_⟩
      · rw [twoLayerGridSplitSystem_def, mem_union]
        exact Or.inl (mem_image.mpr ⟨(i, j), mem_gridPairSet.mpr ⟨by omega, hij, hjn⟩, rfl⟩)
      · rw [gridSplit₀_eq_ofSubset (by omega) hjn,
          Split.avoiding_ofSubset_of_notMem _ h2n (by simp only [mem_Icc]; omega)]
    · refine ⟨gridSplit₁ n i j, ?_, ?_⟩
      · rw [twoLayerGridSplitSystem_def, mem_union]
        exact Or.inr (mem_image.mpr ⟨(i, j), mem_gridPairSet.mpr ⟨by omega, hij, hjn⟩, rfl⟩)
      · rw [gridSplit₁_eq_ofSubset (by omega) hij hjn,
          Split.avoiding_ofSubset_of_notMem _ h2n (by simp only [mem_insert, mem_Icc]; omega)]

private def triPairSet (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Icc a b ×ˢ Icc a b).filter fun p ↦ p.1 ≤ p.2

private lemma mem_triPairSet {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ triPairSet a b ↔ a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b := by
  simp only [triPairSet, mem_filter, mem_product, mem_Icc]
  omega

private lemma two_mul_card_triPairSet {a b : ℕ} (ha : 1 ≤ a) (hb : a - 1 ≤ b) :
    2 * #(triPairSet a b) = (b + 1 - a) * (b + 2 - a) := by
  induction b, hb using Nat.le_induction with
  | base =>
    have hempty : triPairSet a (a - 1) = ∅ := by
      ext p; simp only [mem_triPairSet, notMem_empty, iff_false]; omega
    rw [hempty, card_empty, mul_zero, show a - 1 + 1 - a = 0 by omega, zero_mul]
  | succ b hba ih =>
    have hsplit : triPairSet a (b + 1) =
        triPairSet a b ∪ (Icc a (b + 1)).image (fun i ↦ (i, b + 1)) := by
      ext p
      simp only [mem_triPairSet, mem_union, mem_image, mem_Icc]
      constructor
      · rintro ⟨hp1, hp12, hp2⟩
        by_cases hlt : p.2 ≤ b
        · exact Or.inl ⟨hp1, hp12, hlt⟩
        · exact Or.inr ⟨p.1, ⟨hp1, by omega⟩, Prod.ext rfl (by omega)⟩
      · rintro (⟨hp1, hp12, hp2⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨hp1, hp12, by omega⟩
        · exact ⟨hi.1, hi.2, le_rfl⟩
    have hdisj : Disjoint (triPairSet a b) ((Icc a (b + 1)).image (fun i ↦ (i, b + 1))) := by
      rw [disjoint_left]
      intro p hp1 hp2
      rw [mem_triPairSet] at hp1
      rw [mem_image] at hp2
      rcases hp2 with ⟨i, _, rfl⟩
      omega
    have hinj : Injective (fun i : ℕ ↦ (i, b + 1)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ hinj, Nat.card_Icc, mul_add,
      ih]
    zify [show a ≤ b + 1 by omega, show a ≤ b + 2 by omega, show a ≤ b + 3 by omega]
    ring

private lemma Icc_injOn_triPairSet (a b : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ Icc p.1 p.2) (triPairSet a b) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  dsimp only at heq
  have h₁' := mem_triPairSet.mp (mem_coe.mp h₁)
  have h₂' := mem_triPairSet.mp (mem_coe.mp h₂)
  have hi1 : i₁ ∈ Icc i₂ j₂ := by rw [← heq]; exact mem_Icc.mpr ⟨le_rfl, h₁'.2.1⟩
  have hi2 : i₂ ∈ Icc i₁ j₁ := by rw [heq]; exact mem_Icc.mpr ⟨le_rfl, h₂'.2.1⟩
  have hj1 : j₁ ∈ Icc i₂ j₂ := by rw [← heq]; exact mem_Icc.mpr ⟨h₁'.2.1, le_rfl⟩
  have hj2 : j₂ ∈ Icc i₁ j₁ := by rw [heq]; exact mem_Icc.mpr ⟨h₂'.2.1, le_rfl⟩
  rw [mem_Icc] at hi1 hi2 hj1 hj2
  exact Prod.ext (by omega) (by omega)

private lemma insert_one_Icc_injOn_triPairSet {a b : ℕ} (ha : 2 ≤ a) :
    Set.InjOn (fun p : ℕ × ℕ ↦ insert 1 (Icc p.1 p.2)) (triPairSet a b) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  dsimp only at heq
  have h₁' := mem_triPairSet.mp (mem_coe.mp h₁)
  have h₂' := mem_triPairSet.mp (mem_coe.mp h₂)
  have h1not₁ : 1 ∉ Icc i₁ j₁ := by simp only [mem_Icc]; omega
  have h1not₂ : 1 ∉ Icc i₂ j₂ := by simp only [mem_Icc]; omega
  have heq' : Icc i₁ j₁ = Icc i₂ j₂ := by
    have := congrArg (fun s : Finset ℕ ↦ s.erase 1) heq
    simpa only [erase_insert h1not₁, erase_insert h1not₂] using this
  exact Icc_injOn_triPairSet a b h₁ h₂ heq'

/-- Exact cardinality of `twoLayerGridSplitSystem n` for `2 ≤ n` in natural-number arithmetic
without truncation: `#(twoLayerGridSplitSystem n) = n ^ 2 + 4 - 3 * n`. -/
theorem card_twoLayerGridSplitSystem_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    #(twoLayerGridSplitSystem n) = n ^ 2 + 4 - 3 * n := by
  have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hn⟩
  rw [← card_splitVertexSet h2n]
  let V₀ := (triPairSet 3 n).image (fun p ↦ Icc p.1 p.2)
  let V₁ := (triPairSet 3 n).image (fun p ↦ insert 1 (Icc p.1 p.2))
  have hVeq : splitVertexSet 2 (twoLayerGridSplitSystem n) = ({∅, {1}} : Finset (Finset ℕ)) ∪
      (V₀ ∪ V₁) := by
    ext A
    rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
    simp only [V₀, V₁, mem_union, mem_insert, mem_singleton, mem_image, mem_triPairSet]
    constructor
    · rintro (rfl | rfl | ⟨i, j, hi, hij, hjn, rfl⟩ | ⟨i, j, hi, hij, hjn, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨(i, j), ⟨hi, hij, hjn⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨(i, j), ⟨hi, hij, hjn⟩, rfl⟩)
    · rintro ((rfl | rfl) | (⟨⟨i, j⟩, ⟨hi, hij, hjn⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hij, hjn⟩, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨i, j, hi, hij, hjn, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, j, hi, hij, hjn, rfl⟩))
  have hdisj01 : Disjoint V₀ V₁ := by
    rw [disjoint_left]
    intro A hA0 hA1
    rw [mem_image] at hA0 hA1
    rcases hA0 with ⟨⟨i, j⟩, hp, rfl⟩
    rcases hA1 with ⟨⟨i', j'⟩, _, heq⟩
    rw [mem_triPairSet] at hp
    have h1 : 1 ∈ Icc i j := heq ▸ mem_insert_self 1 _
    rw [mem_Icc] at h1
    omega
  have hdisjBase : Disjoint ({∅, {1}} : Finset (Finset ℕ)) (V₀ ∪ V₁) := by
    rw [disjoint_left]
    intro A hAb hAv
    simp only [mem_insert, mem_singleton] at hAb
    simp only [V₀, V₁, mem_union, mem_image, mem_triPairSet] at hAv
    rcases hAv with ⟨⟨i, j⟩, ⟨hi, hij, _⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hij, _⟩, rfl⟩
    · rcases hAb with h | h
      · exact notMem_empty i (h ▸ mem_Icc.mpr ⟨le_rfl, hij⟩)
      · have : i ∈ ({1} : Finset ℕ) := h ▸ mem_Icc.mpr ⟨le_rfl, hij⟩
        rw [mem_singleton] at this; omega
    · rcases hAb with h | h
      · exact notMem_empty 1 (h ▸ mem_insert_self 1 _)
      · have : i ∈ ({1} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hij⟩)
        rw [mem_singleton] at this; omega
  have hne01 : (∅ : Finset ℕ) ≠ {1} := by
    intro h; exact notMem_empty 1 (h ▸ mem_singleton_self 1)
  rw [hVeq, card_union_of_disjoint hdisjBase, card_pair hne01, card_union_of_disjoint hdisj01,
    card_image_of_injOn (Icc_injOn_triPairSet 3 n),
    card_image_of_injOn (insert_one_Icc_injOn_triPairSet (by omega))]
  have htri := two_mul_card_triPairSet (a := 3) (b := n) (by omega) (by omega)
  have h23 : n + 1 - 3 = n - 2 := by omega
  have h24 : n + 2 - 3 = n - 1 := by omega
  rw [h23, h24] at htri
  have hprod : 2 + (#(triPairSet 3 n) + #(triPairSet 3 n)) = 2 + (n - 2) * (n - 1) := by omega
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  have hk1 : (2 + k) - 2 = k := by omega
  have hk2 : (2 + k) - 1 = k + 1 := by omega
  rw [hprod, hk1, hk2]
  zify [show 3 * (2 + k) ≤ (2 + k) ^ 2 + 4 by nlinarith]
  ring

/-- Exact cardinality of `twoLayerGridSplitSystem n` over `ℤ` for `2 ≤ n`. -/
theorem card_twoLayerGridSplitSystem_int {n : ℕ} (hn : 2 ≤ n) :
    (#(twoLayerGridSplitSystem n) : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 4 := by
  rw [card_twoLayerGridSplitSystem_of_two_le hn]
  have hle : 3 * n ≤ n ^ 2 + 4 := by
    rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩; nlinarith
  zify [hle]; ring

/-- Exact cardinality of `twoLayerGridSplitSystem n` for `3 ≤ n`:
`#(twoLayerGridSplitSystem n) = n ^ 2 - 3 * n + 4`.
(For `n = 2`, `2 ^ 2 - 3 * 2` truncates to `0` in `ℕ`; see
`card_twoLayerGridSplitSystem_of_two_le`.) -/
theorem card_twoLayerGridSplitSystem {n : ℕ} (hn : 3 ≤ n) :
    #(twoLayerGridSplitSystem n) = n ^ 2 - 3 * n + 4 := by
  rw [card_twoLayerGridSplitSystem_of_two_le (by omega)]
  have h3n : 3 * n ≤ n ^ 2 := by nlinarith
  omega

/-- Section 5 erratum witness: `#(twoLayerGridSplitSystem 4) = 8`, refuting the paper's stated
cardinality `n * (n - 1)` at `n = 4`. -/
theorem card_twoLayerGridSplitSystem_four_ne :
    #(twoLayerGridSplitSystem 4) = 8 ∧ 8 ≠ 4 * (4 - 1) := by
  have hcard : #(twoLayerGridSplitSystem 4) = 8 := by
    rw [card_twoLayerGridSplitSystem (by omega)]
    decide
  exact ⟨hcard, by decide⟩

end VertexSetAndCardinality

section InteriorDegrees

private lemma insert_Icc_eq_Icc_imp {i j b i' j' : ℕ} (hij : i ≤ j) (hb : b ∉ Icc i j)
    (heq : insert b (Icc i j) = Icc i' j') : b = i - 1 ∨ b = j + 1 := by
  have hi : i ∈ Icc i' j' := heq ▸ mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hij⟩)
  have hj : j ∈ Icc i' j' := heq ▸ mem_insert_of_mem (mem_Icc.mpr ⟨hij, le_rfl⟩)
  have hb' : b ∈ Icc i' j' := heq ▸ mem_insert_self b _
  rw [mem_Icc] at hi hj hb'
  rw [mem_Icc, not_and_or, not_le] at hb
  rcases hb with hlt | hgt
  · refine Or.inl ?_
    by_contra hne
    have hmem : b + 1 ∈ Icc i' j' := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← heq, mem_insert, mem_Icc] at hmem; omega
  · refine Or.inr ?_
    by_contra hne
    have hmem : j + 1 ∈ Icc i' j' := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← heq, mem_insert, mem_Icc] at hmem; omega

private lemma erase_Icc_eq_Icc_imp {i j a i' j' : ℕ} (ha : a ∈ Icc i j)
    (heq : (Icc i j).erase a = Icc i' j') : a = i ∨ a = j := by
  rw [mem_Icc] at ha
  by_contra hne
  push Not at hne
  have hi : i ∈ Icc i' j' := heq ▸ mem_erase.mpr ⟨hne.1.symm, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hj : j ∈ Icc i' j' := heq ▸ mem_erase.mpr ⟨hne.2.symm, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [mem_Icc] at hi hj
  have ha' : a ∈ Icc i' j' := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← heq] at ha'
  exact notMem_erase a (Icc i j) ha'

/-- Interior first-layer vertex `Icc i j` (`3 < i < j < n`) has total degree `5` in `G_2(S_n)`. -/
theorem deg_twoLayerGridSplitSystem_eq_five₀ {n i j : ℕ} (hi : 3 < i) (hij : i < j) (hj : j < n) :
    deg 2 (twoLayerGridSplitSystem n) (Icc i j) = 5 := by
  have hn : 2 ≤ n := by omega
  have hout : outDeg 2 (twoLayerGridSplitSystem n) (Icc i j) = 3 := by
    rw [outDeg_def]
    have hfilt : ((Icc 1 n).erase 2 \ Icc i j).filter
        (fun b ↦ insert b (Icc i j) ∈ splitVertexSet 2 (twoLayerGridSplitSystem n)) =
        {1, i - 1, j + 1} := by
      ext b
      simp only [mem_filter, mem_sdiff, mem_erase, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hb2, hb1, hbn⟩, hbnot⟩, hmem⟩
        rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn] at hmem
        rcases hmem with hemp | hs1 | ⟨i', j', hi', hi'j', hj'n, heq⟩ |
            ⟨i', j', hi', hi'j', hj'n, heq⟩
        · exact absurd (hemp ▸ mem_insert_self b _) (notMem_empty b)
        · have : i ∈ ({1} : Finset ℕ) := hs1 ▸ mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hij.le⟩)
          rw [mem_singleton] at this; omega
        · have hbnot' : b ∉ Icc i j := by simp only [mem_Icc]; omega
          rcases insert_Icc_eq_Icc_imp hij.le hbnot' heq with rfl | rfl <;> omega
        · have h1 : 1 ∈ insert b (Icc i j) := heq ▸ mem_insert_self 1 _
          rw [mem_insert, mem_Icc] at h1; omega
      · rintro (hb | hb | hb) <;> rw [hb]
        · refine ⟨⟨⟨by omega, le_rfl, by omega⟩, by omega⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          exact Or.inr (Or.inr (Or.inr ⟨i, j, by omega, hij.le, hj.le, rfl⟩))
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inl ⟨i - 1, j, by omega, by omega, hj.le, ?_⟩))
          ext x; simp only [mem_insert, mem_Icc]; omega
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inl ⟨i, j + 1, by omega, by omega, by omega, ?_⟩))
          ext x; simp only [mem_insert, mem_Icc]; omega
    rw [hfilt, card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  have hin : inDeg 2 (twoLayerGridSplitSystem n) (Icc i j) = 2 := by
    rw [inDeg_def]
    have hfilt : (Icc i j).filter
        (fun a ↦ (Icc i j).erase a ∈ splitVertexSet 2 (twoLayerGridSplitSystem n)) = {i, j} := by
      ext a
      simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ha, hmem⟩
        rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn] at hmem
        rcases hmem with hemp | hs1 | ⟨i', j', hi', hi'j', hj'n, heq⟩ |
            ⟨i', j', hi', hi'j', hj'n, heq⟩
        · have hx : (if a = i then j else i) ∈ (∅ : Finset ℕ) := by
            rw [← hemp, mem_erase, mem_Icc]; split_ifs <;> omega
          exact absurd hx (notMem_empty _)
        · have hx : (if a = i then j else i) ∈ ({1} : Finset ℕ) := by
            rw [← hs1, mem_erase, mem_Icc]; split_ifs <;> omega
          rw [mem_singleton] at hx; split_ifs at hx <;> omega
        · exact erase_Icc_eq_Icc_imp (mem_Icc.mpr ha) heq
        · have h1 : 1 ∈ (Icc i j).erase a := heq ▸ mem_insert_self 1 _
          rw [mem_erase, mem_Icc] at h1; omega
      · rintro (ha | ha) <;> rw [ha]
        · refine ⟨⟨le_rfl, hij.le⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inl ⟨i + 1, j, by omega, hij, hj.le, ?_⟩))
          ext x; simp only [mem_erase, mem_Icc]; omega
        · refine ⟨⟨hij.le, le_rfl⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inl ⟨i, j - 1, by omega, by omega, by omega, ?_⟩))
          ext x; simp only [mem_erase, mem_Icc]; omega
    rw [hfilt, card_pair hij.ne]
  rw [deg_def, hout, hin]

/-- Interior second-layer vertex `insert 1 (Icc i j)` (`3 < i < j < n`) has total degree `5` in
`G_2(S_n)`. -/
theorem deg_twoLayerGridSplitSystem_eq_five₁ {n i j : ℕ} (hi : 3 < i) (hij : i < j) (hj : j < n) :
    deg 2 (twoLayerGridSplitSystem n) (insert 1 (Icc i j)) = 5 := by
  have hn : 2 ≤ n := by omega
  have hout : outDeg 2 (twoLayerGridSplitSystem n) (insert 1 (Icc i j)) = 2 := by
    rw [outDeg_def]
    have hfilt : ((Icc 1 n).erase 2 \ insert 1 (Icc i j)).filter
        (fun b ↦ insert b (insert 1 (Icc i j)) ∈ splitVertexSet 2 (twoLayerGridSplitSystem n)) =
        {i - 1, j + 1} := by
      ext b
      simp only [mem_filter, mem_sdiff, mem_erase, mem_insert, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hb2, hb1, hbn⟩, hbnot⟩, hmem⟩
        rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn] at hmem
        rcases hmem with hemp | hs1 | ⟨i', j', hi', hi'j', hj'n, heq⟩ |
            ⟨i', j', hi', hi'j', hj'n, heq⟩
        · exact absurd (hemp ▸ mem_insert_self b _) (notMem_empty b)
        · have : i ∈ ({1} : Finset ℕ) :=
            hs1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hij.le⟩))
          rw [mem_singleton] at this; omega
        · have h1 : 1 ∈ Icc i' j' := heq ▸ mem_insert_of_mem (mem_insert_self 1 _)
          rw [mem_Icc] at h1; omega
        · have hbnot1 : b ≠ 1 := fun h ↦ hbnot (Or.inl h)
          have h1not : 1 ∉ Icc i j := by simp only [mem_Icc]; omega
          have h1not' : 1 ∉ Icc i' j' := by simp only [mem_Icc]; omega
          have heq' : insert b (Icc i j) = Icc i' j' := by
            have h := congrArg (fun s : Finset ℕ ↦ s.erase 1) heq
            have h1nb : 1 ∉ insert b (Icc i j) := by
              simp only [mem_insert, not_or]; exact ⟨hbnot1.symm, h1not⟩
            rwa [insert_comm b 1 (Icc i j), erase_insert h1nb, erase_insert h1not'] at h
          have hbnot' : b ∉ Icc i j := by simp only [mem_Icc]; omega
          exact insert_Icc_eq_Icc_imp hij.le hbnot' heq'
      · rintro (hb | hb) <;> rw [hb]
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inr ⟨i - 1, j, by omega, by omega, hj.le, ?_⟩))
          ext x; simp only [mem_insert, mem_Icc]; omega
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inr ⟨i, j + 1, by omega, by omega, by omega, ?_⟩))
          ext x; simp only [mem_insert, mem_Icc]; omega
    rw [hfilt, card_pair (by omega)]
  have hin : inDeg 2 (twoLayerGridSplitSystem n) (insert 1 (Icc i j)) = 3 := by
    rw [inDeg_def]
    have hfilt : (insert 1 (Icc i j)).filter
        (fun a ↦ (insert 1 (Icc i j)).erase a ∈ splitVertexSet 2 (twoLayerGridSplitSystem n)) =
        {1, i, j} := by
      ext a
      simp only [mem_filter, mem_insert, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨ha, hmem⟩
        by_cases ha1 : a = 1
        · exact Or.inl ha1
        · rcases ha with rfl | ha'
          · exact absurd rfl ha1
          · rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn] at hmem
            have h1in : 1 ∈ (insert 1 (Icc i j)).erase a :=
              mem_erase.mpr ⟨Ne.symm ha1, mem_insert_self 1 _⟩
            rcases hmem with hemp | hs1 | ⟨i', j', hi', hi'j', hj'n, heq⟩ |
                ⟨i', j', hi', hi'j', hj'n, heq⟩
            · exact absurd (hemp ▸ h1in) (notMem_empty 1)
            · have hx : (if a = i then j else i) ∈ ({1} : Finset ℕ) := by
                rw [← hs1, mem_erase, mem_insert, mem_Icc]; split_ifs <;> omega
              rw [mem_singleton] at hx; split_ifs at hx <;> omega
            · rw [heq, mem_Icc] at h1in; omega
            · have h1not : 1 ∉ Icc i j := by simp only [mem_Icc]; omega
              have h1not' : 1 ∉ Icc i' j' := by simp only [mem_Icc]; omega
              have heq' : (Icc i j).erase a = Icc i' j' := by
                have h := congrArg (fun s : Finset ℕ ↦ s.erase 1) heq
                rwa [erase_right_comm, erase_insert h1not, erase_insert h1not'] at h
              exact Or.inr (erase_Icc_eq_Icc_imp (mem_Icc.mpr ha') heq')
      · rintro (ha | ha | ha) <;> rw [ha]
        · refine ⟨Or.inl rfl, ?_⟩
          rw [erase_insert (by simp only [mem_Icc]; omega)]
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          exact Or.inr (Or.inr (Or.inl ⟨i, j, by omega, hij.le, hj.le, rfl⟩))
        · refine ⟨Or.inr ⟨le_rfl, hij.le⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inr ⟨i + 1, j, by omega, hij, hj.le, ?_⟩))
          ext x; simp only [mem_erase, mem_insert, mem_Icc]; omega
        · refine ⟨Or.inr ⟨hij.le, le_rfl⟩, ?_⟩
          rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn]
          refine Or.inr (Or.inr (Or.inr ⟨i, j - 1, by omega, by omega, by omega, ?_⟩))
          ext x; simp only [mem_erase, mem_insert, mem_Icc]; omega
    rw [hfilt, card_insert_of_notMem (by simp; omega), card_pair hij.ne]
  rw [deg_def, hout, hin]

/-- Section 5 erratum witness: for `n = 5` and `(i, j) = (3, 4)` (which satisfies `2 < i < j < n`),
the root `2` equals `i - 1`, so `deg 2 (twoLayerGridSplitSystem 5) {3, 4} = 4 ≠ 5`. -/
theorem deg_twoLayerGridSplitSystem_five_ne :
    deg 2 (twoLayerGridSplitSystem 5) ({3, 4} : Finset ℕ) = 4 := by
  have hout : outDeg 2 (twoLayerGridSplitSystem 5) ({3, 4} : Finset ℕ) = 2 := by
    rw [outDeg_def]
    have hdom : (Icc 1 5).erase 2 \ ({3, 4} : Finset ℕ) = {1, 5} := by decide
    have hfilt : ({1, 5} : Finset ℕ).filter
        (fun b ↦ insert b {3, 4} ∈ splitVertexSet 2 (twoLayerGridSplitSystem 5)) = {1, 5} := by
      rw [filter_eq_self]
      intro b hb
      rw [mem_splitVertexSet_two_twoLayerGridSplitSystem (by omega)]
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · refine Or.inr (Or.inr (Or.inr ⟨3, 4, by omega, by omega, by omega, ?_⟩))
        ext x; simp only [mem_insert, mem_singleton, mem_Icc]; omega
      · refine Or.inr (Or.inr (Or.inl ⟨3, 5, by omega, by omega, by omega, ?_⟩))
        ext x; simp only [mem_insert, mem_singleton, mem_Icc]; omega
    rw [hdom, hfilt]; decide
  have hin : inDeg 2 (twoLayerGridSplitSystem 5) ({3, 4} : Finset ℕ) = 2 := by
    rw [inDeg_def]
    have hfilt : ({3, 4} : Finset ℕ).filter
        (fun a ↦ ({3, 4} : Finset ℕ).erase a ∈ splitVertexSet 2 (twoLayerGridSplitSystem 5)) =
        {3, 4} := by
      rw [filter_eq_self]
      intro a ha
      rw [mem_splitVertexSet_two_twoLayerGridSplitSystem (by omega)]
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · refine Or.inr (Or.inr (Or.inl ⟨4, 4, by omega, le_rfl, by omega, ?_⟩))
        ext x; simp only [mem_erase, mem_insert, mem_singleton, mem_Icc]; omega
      · refine Or.inr (Or.inr (Or.inl ⟨3, 3, by omega, le_rfl, by omega, ?_⟩))
        ext x; simp only [mem_erase, mem_insert, mem_singleton, mem_Icc]; omega
    rw [hfilt]; decide
  rw [deg_def, hout, hin]

end InteriorDegrees

section LimitingAverageDegree

private lemma deg_singleton_le_six {n x : ℕ} (hn : 2 ≤ n) (hx3 : 3 ≤ x) (hxn : x ≤ n) :
    deg 2 (twoLayerGridSplitSystem n) {x} ≤ 6 := by
  have hin : inDeg 2 (twoLayerGridSplitSystem n) {x} ≤ 1 := by
    calc inDeg 2 (twoLayerGridSplitSystem n) {x} ≤ #{x} := inDeg_le_card 2 _ _
      _ = 1 := card_singleton x
  have hout : outDeg 2 (twoLayerGridSplitSystem n) {x} ≤ 3 := by
    rw [outDeg_def]
    have hsub : ((Icc 1 n).erase 2 \ {x}).filter
        (fun b ↦ insert b {x} ∈ splitVertexSet 2 (twoLayerGridSplitSystem n)) ⊆
        {1, x - 1, x + 1} := by
      intro b hb
      rw [mem_filter, mem_sdiff, mem_erase, mem_singleton] at hb
      rcases hb with ⟨⟨⟨hb2, _⟩, hbx⟩, hmem⟩
      rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn] at hmem
      simp only [mem_insert, mem_singleton]
      rcases hmem with hemp | hs1 | ⟨i', j', hi', hi'j', hj'n, heq⟩ |
          ⟨i', j', hi', hi'j', hj'n, heq⟩
      · exact absurd (hemp ▸ mem_insert_self b _) (notMem_empty b)
      · have : x ∈ ({1} : Finset ℕ) := hs1 ▸ mem_insert_of_mem (mem_singleton_self x)
        rw [mem_singleton] at this; omega
      · have hxmem : x ∈ Icc i' j' := heq ▸ mem_insert_of_mem (mem_singleton_self x)
        have hbmem : b ∈ Icc i' j' := heq ▸ mem_insert_self b _
        have hcard : #(Icc i' j') = 2 := by rw [← heq, card_pair hbx]
        rw [Nat.card_Icc] at hcard; rw [mem_Icc] at hxmem hbmem; omega
      · have h1mem : 1 ∈ ({b, x} : Finset ℕ) := heq ▸ mem_insert_self 1 _
        rw [mem_insert, mem_singleton] at h1mem
        rcases h1mem with rfl | rfl
        · exact Or.inl rfl
        · omega
    have h1 := card_le_card hsub
    have h2 := card_insert_le 1 ({x - 1, x + 1} : Finset ℕ)
    have h3 : #({x - 1, x + 1} : Finset ℕ) ≤ 2 := card_le_two
    omega
  rw [deg_def]; omega

private lemma deg_le_six_of_not_boundary {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : A ∈ splitVertexSet 2 (twoLayerGridSplitSystem n))
    (h0 : A ≠ ∅) (h1 : A ≠ {1}) (hfull : A ≠ (Icc 1 n).erase 2) :
    deg 2 (twoLayerGridSplitSystem n) A ≤ 6 := by
  have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hn⟩
  by_cases hc1 : #A = 1
  · rcases card_eq_one.mp hc1 with ⟨x, rfl⟩
    rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn] at hA
    rcases hA with hemp | hs1 | ⟨i, j, hi, hij, hjn, heq⟩ | ⟨i, j, hi, hij, hjn, heq⟩
    · exact absurd hemp h0
    · exact absurd hs1 h1
    · have hxmem : x ∈ Icc i j := heq ▸ mem_singleton_self x
      rw [mem_Icc] at hxmem
      exact deg_singleton_le_six hn (by omega) (by omega)
    · have hcard := congrArg Finset.card heq
      rw [card_singleton] at hcard
      have h1not : 1 ∉ Icc i j := by simp only [mem_Icc]; omega
      rw [card_insert_of_notMem h1not, Nat.card_Icc] at hcard; omega
  · have hAsub : A ⊆ (Icc 1 n).erase 2 := subset_erase_of_mem_splitVertexSet h2n hA
    have hcard_lt : #A ≠ #(Icc 1 n) - 1 := by
      intro heq; apply hfull
      refine eq_of_subset_of_card_le hAsub ?_
      rw [card_erase_of_mem h2n, heq]
    have hcard0 : #A ≠ 0 := by rwa [ne_eq, card_eq_zero]
    exact deg_le_six_of_not_empty_or_trivial h2n
      (isTwoWeaklyCompatible_twoLayerGridSplitSystem n) hA hcard0 hc1 hcard_lt

private def interiorPairSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 4 (n - 1) ×ˢ Icc 4 (n - 1)).filter fun p ↦ p.1 < p.2

private lemma mem_interiorPairSet {n : ℕ} {p : ℕ × ℕ} :
    p ∈ interiorPairSet n ↔ 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n - 1 := by
  simp only [interiorPairSet, mem_filter, mem_product, mem_Icc]; omega

private lemma card_interiorPairSet {n : ℕ} (hn : 6 ≤ n) :
    2 * #(interiorPairSet n) = (n - 4) * (n - 5) := by
  have hcard : #(interiorPairSet n) = #(triPairSet 4 (n - 2)) := by
    refine card_bij (fun p _ ↦ (p.1, p.2 - 1)) ?_ ?_ ?_
    · intro p hp; rw [mem_interiorPairSet] at hp; rw [mem_triPairSet]; omega
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      rw [mem_interiorPairSet] at h₁ h₂
      have heq' := Prod.ext_iff.mp heq
      exact Prod.ext heq'.1 (by omega)
    · rintro ⟨i, j⟩ hj; rw [mem_triPairSet] at hj
      refine ⟨(i, j + 1), mem_interiorPairSet.mpr ⟨hj.1, by omega, by omega⟩, ?_⟩
      simp
  rw [hcard, two_mul_card_triPairSet (a := 4) (b := n - 2) (by omega) (by omega)]
  rw [show n - 2 + 1 - 4 = n - 5 by omega, show n - 2 + 2 - 4 = n - 4 by omega, mul_comm]

private lemma sum_deg_bounds_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    5 * ((n - 4) * (n - 5)) ≤
      ∑ A ∈ splitVertexSet 2 (twoLayerGridSplitSystem n),
        deg 2 (twoLayerGridSplitSystem n) A ∧
    ∑ A ∈ splitVertexSet 2 (twoLayerGridSplitSystem n),
        deg 2 (twoLayerGridSplitSystem n) A ≤
      5 * ((n - 4) * (n - 5)) +
        6 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) - (n - 4) * (n - 5)) +
        3 * (n - 1) := by
  let S := twoLayerGridSplitSystem n
  let V := splitVertexSet 2 S
  have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
  have hn2 : 2 ≤ n := by omega
  let W₀ := (interiorPairSet n).image (fun p ↦ Icc p.1 p.2)
  let W₁ := (interiorPairSet n).image (fun p ↦ insert 1 (Icc p.1 p.2))
  let W := W₀ ∪ W₁
  have hW₀sub : W₀ ⊆ V := by
    intro A hA; rw [mem_image] at hA; rcases hA with ⟨⟨i, j⟩, hp, rfl⟩
    rw [mem_interiorPairSet] at hp; rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn2]
    exact Or.inr (Or.inr (Or.inl ⟨i, j, by omega, hp.2.1.le, by omega, rfl⟩))
  have hW₁sub : W₁ ⊆ V := by
    intro A hA; rw [mem_image] at hA; rcases hA with ⟨⟨i, j⟩, hp, rfl⟩
    rw [mem_interiorPairSet] at hp; rw [mem_splitVertexSet_two_twoLayerGridSplitSystem hn2]
    exact Or.inr (Or.inr (Or.inr ⟨i, j, by omega, hp.2.1.le, by omega, rfl⟩))
  have hWsub : W ⊆ V := union_subset hW₀sub hW₁sub
  have hdisjW : Disjoint W₀ W₁ := by
    rw [disjoint_left]; intro A hA0 hA1; rw [mem_image] at hA0 hA1
    rcases hA0 with ⟨⟨i, j⟩, hp, rfl⟩; rcases hA1 with ⟨⟨i', j'⟩, _, heq⟩
    rw [mem_interiorPairSet] at hp
    have h1 : 1 ∈ Icc i j := heq ▸ mem_insert_self 1 _; rw [mem_Icc] at h1; omega
  have hsub_tri : (interiorPairSet n : Set (ℕ × ℕ)) ⊆ triPairSet 4 (n - 1) := by
    intro p hp; rw [mem_coe, mem_interiorPairSet] at hp
    exact mem_triPairSet.mpr ⟨hp.1, hp.2.1.le, hp.2.2⟩
  have hinj0 : Set.InjOn (fun p : ℕ × ℕ ↦ Icc p.1 p.2) (interiorPairSet n) :=
    fun _ h₁ _ h₂ heq ↦ Icc_injOn_triPairSet 4 (n - 1) (hsub_tri h₁) (hsub_tri h₂) heq
  have hinj1 : Set.InjOn (fun p : ℕ × ℕ ↦ insert 1 (Icc p.1 p.2)) (interiorPairSet n) :=
    fun _ h₁ _ h₂ heq ↦
      insert_one_Icc_injOn_triPairSet (a := 4) (b := n - 1) (by omega)
        (hsub_tri h₁) (hsub_tri h₂) heq
  have hcardW : #W = (n - 4) * (n - 5) := by
    rw [card_union_of_disjoint hdisjW, card_image_of_injOn hinj0, card_image_of_injOn hinj1]
    have htri := card_interiorPairSet hn; omega
  have hdegW : ∀ A ∈ W, deg 2 S A = 5 := by
    intro A hA; rw [mem_union] at hA
    rcases hA with hA0 | hA1
    · rw [mem_image] at hA0; rcases hA0 with ⟨⟨i, j⟩, hp, rfl⟩
      rw [mem_interiorPairSet] at hp
      exact deg_twoLayerGridSplitSystem_eq_five₀ (by omega) hp.2.1 (by omega)
    · rw [mem_image] at hA1; rcases hA1 with ⟨⟨i, j⟩, hp, rfl⟩
      rw [mem_interiorPairSet] at hp
      exact deg_twoLayerGridSplitSystem_eq_five₁ (by omega) hp.2.1 (by omega)
  have hsumW : ∑ A ∈ W, deg 2 S A = 5 * ((n - 4) * (n - 5)) := by
    rw [sum_congr rfl hdegW, sum_const, hcardW, smul_eq_mul, mul_comm]
  have hsum_split : ∑ A ∈ V, deg 2 S A = ∑ A ∈ W, deg 2 S A + ∑ A ∈ V \ W, deg 2 S A :=
    (sum_sdiff hWsub).symm.trans (add_comm _ _)
  refine ⟨?_, ?_⟩
  · rw [hsum_split, hsumW]; exact Nat.le_add_right _ _
  · let B : Finset (Finset ℕ) := {∅, {1}, (Icc 1 n).erase 2}
    have hcardB : #B ≤ 3 := by
      have h1 := card_insert_le (∅ : Finset ℕ) ({{1}, (Icc 1 n).erase 2} : Finset (Finset ℕ))
      have h2 : #({{1}, (Icc 1 n).erase 2} : Finset (Finset ℕ)) ≤ 2 := card_le_two
      exact h1.trans (Nat.add_le_add_right h2 1)
    have hsum_rem : ∑ A ∈ V \ W, deg 2 S A ≤ ∑ A ∈ V \ W, (6 + if A ∈ B then n - 1 else 0) := by
      refine sum_le_sum fun A hA ↦ ?_
      have hAV : A ∈ V := (mem_sdiff.mp hA).1
      by_cases hAB : A ∈ B
      · simp only [hAB, ↓reduceIte]
        have hle := deg_le_card_sub_one h2n S hAV
        rw [Nat.card_Icc] at hle; omega
      · simp only [hAB, ↓reduceIte, add_zero]
        simp only [B, mem_insert, mem_singleton, not_or] at hAB
        exact deg_le_six_of_not_boundary hn2 hAV hAB.1 hAB.2.1 hAB.2.2
    have hsum_ub : ∑ A ∈ V \ W, (6 + if A ∈ B then n - 1 else 0) ≤
        6 * (#V - (n - 4) * (n - 5)) + 3 * (n - 1) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_sdiff_of_subset hWsub, hcardW, mul_comm 6]
      have hsum_if : ∑ A ∈ V \ W, (if A ∈ B then n - 1 else 0) =
          ∑ A ∈ (V \ W).filter (· ∈ B), (n - 1) := by
        rw [sum_filter]
      rw [hsum_if, sum_const, smul_eq_mul]
      have hcard_filt : #((V \ W).filter (· ∈ B)) ≤ 3 :=
        (card_le_card (fun _ hA ↦ (mem_filter.mp hA).2)).trans hcardB
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (n - 1) hcard_filt) _
    rw [hsum_split, hsumW, add_assoc]
    exact Nat.add_le_add_left (hsum_rem.trans hsum_ub) _

private lemma avgDegree_bounds_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    (5 : ℝ) - 60 / (n : ℝ) ≤
      (2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ)) /
        (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) ∧
    (2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ)) /
        (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) ≤
      5 + 30 / (n : ℝ) := by
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
  have hVcard : #(splitVertexSet 2 (twoLayerGridSplitSystem n)) = n ^ 2 - 3 * n + 4 := by
    rw [card_splitVertexSet h2n, card_twoLayerGridSplitSystem (by omega)]
  have h3n : 3 * n ≤ n ^ 2 := by nlinarith
  have hVreal : (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) =
      (n : ℝ) ^ 2 - 3 * (n : ℝ) + 4 := by
    rw [hVcard, Nat.cast_add, Nat.cast_sub h3n]
    push_cast; ring
  have hVpos : (0 : ℝ) < (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) := by
    rw [hVreal]; nlinarith
  have hV_half : (n : ℝ) ^ 2 / 2 ≤ (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) := by
    rw [hVreal]; nlinarith
  have hsum_eq : 2 * (splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount =
      ∑ A ∈ splitVertexSet 2 (twoLayerGridSplitSystem n),
        deg 2 (twoLayerGridSplitSystem n) A :=
    (sum_deg_eq_two_mul_arcCount h2n (twoLayerGridSplitSystem n)).symm
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨hlb, hub⟩ := sum_deg_bounds_of_six_le hn
  constructor
  · have hlbR : (5 : ℝ) * (((n : ℝ) - 4) * ((n : ℝ) - 5)) ≤
        2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) := by
      have hlb' : ((5 * ((n - 4) * (n - 5)) : ℕ) : ℝ) ≤
          ((2 * (splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℕ) : ℝ) := by
        exact_mod_cast hlb.trans hsum_eq.symm.le
      push_cast at hlb'
      rwa [h4, h5] at hlb'
    have hnum_lb : 5 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) - 30 * (n : ℝ) ≤
        2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) :=
      (show 5 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) - 30 * (n : ℝ) ≤
        5 * (((n : ℝ) - 4) * ((n : ℝ) - 5)) by rw [hVreal]; linarith).trans hlbR
    have hratio : (30 : ℝ) * (n : ℝ) / (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) ≤
        (60 : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hVpos hn_pos]; nlinarith
    calc (5 : ℝ) - 60 / (n : ℝ)
        ≤ 5 - 30 * (n : ℝ) / (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) := by linarith
      _ = (5 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) - 30 * (n : ℝ)) /
            (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) := by
          field_simp [hVpos.ne']
      _ ≤ 2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) /
            (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) :=
          div_le_div_of_nonneg_right hnum_lb hVpos.le
  · have hsub_le : (n - 4) * (n - 5) ≤ #(splitVertexSet 2 (twoLayerGridSplitSystem n)) := by
      rw [hVcard]; zify [h3n, show 4 ≤ n by omega, show 5 ≤ n by omega]; nlinarith
    have hubR : 2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) ≤
        5 * (((n : ℝ) - 4) * ((n : ℝ) - 5)) +
          6 * ((#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) -
            ((n : ℝ) - 4) * ((n : ℝ) - 5)) +
          3 * ((n : ℝ) - 1) := by
      have hub' : ((2 * (splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℕ) : ℝ) ≤
          (((5 * ((n - 4) * (n - 5)) +
            6 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) - (n - 4) * (n - 5)) +
            3 * (n - 1) : ℕ)) : ℝ) := by
        exact_mod_cast hsum_eq.le.trans hub
      have hrem :
          ((#(splitVertexSet 2 (twoLayerGridSplitSystem n)) - (n - 4) * (n - 5) : ℕ) : ℝ) =
          (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) -
            ((n : ℝ) - 4) * ((n : ℝ) - 5) := by
        rw [Nat.cast_sub hsub_le]; push_cast; rw [h4, h5]
      push_cast at hub'
      rwa [hrem, h1, h4, h5] at hub'
    have hnum_ub : 2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) ≤
        5 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) + 15 * (n : ℝ) :=
      hubR.trans (by rw [hVreal]; linarith)
    have hratio : (15 : ℝ) * (n : ℝ) / (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) ≤
        (30 : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hVpos hn_pos]; nlinarith
    calc 2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ) /
          (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ)
        ≤ (5 * (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) + 15 * (n : ℝ)) /
            (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) :=
          div_le_div_of_nonneg_right hnum_ub hVpos.le
      _ = 5 + 15 * (n : ℝ) / (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ) := by
          field_simp [hVpos.ne']
      _ ≤ 5 + 30 / (n : ℝ) := by linarith

/-- Limiting average degree: the average degree `2 * |E(G_2(S_n))| / |V(G_2(S_n))|` of the
two-layer grid digraph `G_2(S_n)` tends to `5` as `n → ∞`. -/
theorem tendsto_avgDegree_twoLayerGridSplitSystem :
    Filter.Tendsto
      (fun n : ℕ ↦ (2 * ((splitDigraph 2 (twoLayerGridSplitSystem n)).arcCount : ℝ)) /
        (#(splitVertexSet 2 (twoLayerGridSplitSystem n)) : ℝ))
      Filter.atTop (nhds (5 : ℝ)) := by
  have hlo : Filter.Tendsto (fun n : ℕ ↦ (5 : ℝ) - (60 : ℝ) / (n : ℝ))
      Filter.atTop (nhds (5 : ℝ)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds (x := (5 : ℝ)).sub (tendsto_const_div_atTop_nhds_zero_nat (60 : ℝ))
  have hhi : Filter.Tendsto (fun n : ℕ ↦ (5 : ℝ) + (30 : ℝ) / (n : ℝ))
      Filter.atTop (nhds (5 : ℝ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds (x := (5 : ℝ)).add (tendsto_const_div_atTop_nhds_zero_nat (30 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (Filter.eventually_atTop.mpr ⟨6, fun _ hn ↦ (avgDegree_bounds_of_six_le hn).1⟩)
    (Filter.eventually_atTop.mpr ⟨6, fun _ hn ↦ (avgDegree_bounds_of_six_le hn).2⟩)

end LimitingAverageDegree

end

end Papers.arxiv_2608_23275
