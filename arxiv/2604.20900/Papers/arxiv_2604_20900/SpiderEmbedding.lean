/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "On Weighted
   Star--Convex Graphs", arXiv:2604.20900 (v1), https://arxiv.org/abs/2604.20900v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2604_20900.Defs

/-!
# Embedding Convex Sequences into Regular Spider Graphs

Formalization of the convex-sequence embedding theorem of Angshuman R. Goswami,
*On Weighted Star--Convex Graphs* (`arXiv:2604.20900v1`), showing that any family of $n$ finite
convex sequences of length $2\ell + 1$ sharing a global minimum $u$ at the central index $\ell + 1$
embeds onto the $n$ leaf-to-leaf paths of the regular spider graph $S_{2n, \ell}$ so that the hub
lies in the core and the resulting weighted spider is star-convex.

## Main declarations

- `isFiniteConvexSeq_antitone_left_of_min`, `isFiniteConvexSeq_monotone_right_of_min`:
  monotonicity of a finite convex sequence of length $2\ell + 1$ away from a global minimum at the
  central index $\ell$.
- `spiderLegPairEmb`, `exists_spiderLegPairEmb_eq`: the $n$ isometric path embeddings
  `pathGraph (2 * ℓ + 1) ↪g regularSpider n ℓ` pairing leg $2j$ and leg $2j + 1$ through the hub
  `none` and covering every vertex of `regularSpider n ℓ`.
- `spiderWeightOfSeqs`, `spiderWeightOfSeqs_spiderLegPairEmb`: weight assignment on
  `regularSpider n ℓ` realizing the $n$ sequences along the $n$ leg-pair paths.
- `mem_core_regularSpider_weightOfSeqs`, `exists_spider_embedding_isStarConvex`: main embedding
  theorem establishing that the hub `none` belongs to `core (regularSpider n ℓ) w` and that
  `(regularSpider n ℓ, w)` is star-convex.
- `witnessSeqs`, `isStarConvex_regularSpider_witness`: concrete nontrivial witness for $n = 2$,
  $\ell = 2$, $u = 0$.

## Source correspondence

`Star_Convex_Graph.tex` (`arXiv:2604.20900v1`):
- Section 2, Theorem 2.7 (`\Thm{1000}`, lines 260–292): `isFiniteConvexSeq_antitone_left_of_min`,
  `isFiniteConvexSeq_monotone_right_of_min`, `spiderLegPairEmb`, `spiderWeightOfSeqs`,
  `mem_core_regularSpider_weightOfSeqs`, and `exists_spider_embedding_isStarConvex`.

## Formalization Notes

None (index notation in the paper's proof display is documented in
`README.md#formalization-notes` if applicable; the theorem statement itself holds verbatim).
-/

public section

namespace Papers.arxiv_2604_20900

open SimpleGraph

/-! ### 1. Monotonicity of Finite Convex Sequences Away from a Central Minimum -/

section FiniteConvexMonotonicity

/-- On the left half `0 .. ℓ` of a finite convex sequence of length `2 * ℓ + 1` attaining a
global minimum at the central index `⟨ℓ, _⟩`, consecutive differences are non-positive. -/
theorem isFiniteConvexSeq_succ_sub_le_zero_of_min {ℓ : ℕ} {s : Fin (2 * ℓ + 1) → ℝ}
    (hs : IsFiniteConvexSeq s) (hmin : ∀ i : Fin (2 * ℓ + 1), s ⟨ℓ, by omega⟩ ≤ s i)
    {a : ℕ} (ha : a + 1 ≤ ℓ) :
    s ⟨a + 1, by omega⟩ - s ⟨a, by omega⟩ ≤ 0 := by
  have hmid : s ⟨ℓ, by omega⟩ - s ⟨ℓ - 1, by omega⟩ ≤ 0 := by
    have := hmin ⟨ℓ - 1, by omega⟩
    linarith
  have hdiff := (isFiniteConvexSeq_iff.mp hs) a (ℓ - 1) (by omega) (by omega) (by omega)
  have heq : (⟨ℓ - 1 + 1, by omega⟩ : Fin (2 * ℓ + 1)) = ⟨ℓ, by omega⟩ := by
    ext; dsimp; omega
  rw [heq] at hdiff
  linarith

/-- On the right half `ℓ .. 2 * ℓ` of a finite convex sequence of length `2 * ℓ + 1` attaining a
global minimum at the central index `⟨ℓ, _⟩`, consecutive differences are non-negative. -/
theorem isFiniteConvexSeq_zero_le_succ_sub_of_min {ℓ : ℕ} {s : Fin (2 * ℓ + 1) → ℝ}
    (hs : IsFiniteConvexSeq s) (hmin : ∀ i : Fin (2 * ℓ + 1), s ⟨ℓ, by omega⟩ ≤ s i)
    {b : ℕ} (hb₁ : ℓ ≤ b) (hb₂ : b + 1 < 2 * ℓ + 1) :
    0 ≤ s ⟨b + 1, hb₂⟩ - s ⟨b, by omega⟩ := by
  have hmid : 0 ≤ s ⟨ℓ + 1, by omega⟩ - s ⟨ℓ, by omega⟩ := by
    have := hmin ⟨ℓ + 1, by omega⟩
    linarith
  have hdiff := (isFiniteConvexSeq_iff.mp hs) ℓ b (by omega) hb₂ hb₁
  linarith

/-- A finite convex sequence of length `2 * ℓ + 1` attaining a global minimum at `⟨ℓ, _⟩` is
non-increasing on `0 .. ℓ`. -/
theorem isFiniteConvexSeq_antitone_left_of_min {ℓ : ℕ} {s : Fin (2 * ℓ + 1) → ℝ}
    (hs : IsFiniteConvexSeq s) (hmin : ∀ i : Fin (2 * ℓ + 1), s ⟨ℓ, by omega⟩ ≤ s i)
    {i j : Fin (2 * ℓ + 1)} (hij : i ≤ j) (hj : j.1 ≤ ℓ) :
    s j ≤ s i := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hij
  dsimp only at hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := isFiniteConvexSeq_succ_sub_le_zero_of_min hs hmin (a := a + k) (by omega)
    have hprev := ih (by omega) (by omega) (by omega)
    have heq : (⟨a + (k + 1), hb⟩ : Fin (2 * ℓ + 1)) = ⟨a + k + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [heq]
    linarith

/-- A finite convex sequence of length `2 * ℓ + 1` attaining a global minimum at `⟨ℓ, _⟩` is
non-decreasing on `ℓ .. 2 * ℓ`. -/
theorem isFiniteConvexSeq_monotone_right_of_min {ℓ : ℕ} {s : Fin (2 * ℓ + 1) → ℝ}
    (hs : IsFiniteConvexSeq s) (hmin : ∀ i : Fin (2 * ℓ + 1), s ⟨ℓ, by omega⟩ ≤ s i)
    {i j : Fin (2 * ℓ + 1)} (hi : ℓ ≤ i.1) (hij : i ≤ j) :
    s i ≤ s j := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hij
  dsimp only at hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :=
      isFiniteConvexSeq_zero_le_succ_sub_of_min hs hmin (b := a + k) (by omega) (by omega)
    have hprev := ih (by omega) (by omega)
    have heq : (⟨a + (k + 1), hb⟩ : Fin (2 * ℓ + 1)) = ⟨a + k + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [heq]
    linarith

/-- Combined monotonicity away from the central minimum `⟨ℓ, _⟩`: non-increasing on `[0, ℓ]` and
non-decreasing on `[ℓ, 2 * ℓ]`. -/
theorem isFiniteConvexSeq_mid_bounds {ℓ : ℕ} {s : Fin (2 * ℓ + 1) → ℝ}
    (hs : IsFiniteConvexSeq s) (hmin : ∀ i : Fin (2 * ℓ + 1), s ⟨ℓ, by omega⟩ ≤ s i) :
    (∀ {i j : Fin (2 * ℓ + 1)}, i ≤ j → j.1 ≤ ℓ → s j ≤ s i) ∧
      (∀ {i j : Fin (2 * ℓ + 1)}, ℓ ≤ i.1 → i ≤ j → s i ≤ s j) :=
  ⟨fun hij hj ↦ isFiniteConvexSeq_antitone_left_of_min hs hmin hij hj,
    fun hi hij ↦ isFiniteConvexSeq_monotone_right_of_min hs hmin hi hij⟩

end FiniteConvexMonotonicity

/-! ### 2. Path-Pair Embeddings into Regular Spider Graphs -/

section SpiderLegPairs

/-- The `j`-th leaf-to-leaf path embedding `pathGraph (2 * ℓ + 1) ↪g regularSpider n ℓ` pairing
leg `2 * j` (reversed, from leaf tip to hub) and leg `2 * j + 1` (from hub to leaf tip) through
the central hub `none`. -/
@[expose] def spiderLegPairEmb (n ℓ : ℕ) (j : Fin n) :
    pathGraph (2 * ℓ + 1) ↪g regularSpider n ℓ where
  toFun i :=
    if hi₁ : i.1 < ℓ then
      some ⟨⟨2 * j.1, by omega⟩, ⟨ℓ - 1 - i.1, by omega⟩⟩
    else if hi₂ : i.1 = ℓ then
      none
    else
      some ⟨⟨2 * j.1 + 1, by omega⟩, ⟨i.1 - ℓ - 1, by omega⟩⟩
  inj' := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    by_cases ha₁ : a < ℓ <;> by_cases hb₁ : b < ℓ
    · simp only [ha₁, hb₁, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
        Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by dsimp only; omega)
    · simp only [ha₁, hb₁, ↓reduceDIte] at hab
      by_cases hb₂ : b = ℓ
      · simp [hb₂] at hab
      · simp only [hb₂, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, Fin.mk.injEq] at hab
        omega
    · simp only [ha₁, hb₁, ↓reduceDIte] at hab
      by_cases ha₂ : a = ℓ
      · simp [ha₂] at hab
      · simp only [ha₂, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, Fin.mk.injEq] at hab
        omega
    · simp only [ha₁, hb₁, ↓reduceDIte] at hab
      by_cases ha₂ : a = ℓ <;> by_cases hb₂ : b = ℓ
      · exact Fin.ext (by dsimp only; omega)
      · simp [ha₂, hb₂] at hab
      · simp [ha₂, hb₂] at hab
      · simp only [ha₂, hb₂, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
          Fin.mk.injEq, true_and] at hab
        exact Fin.ext (by dsimp only; omega)
  map_rel_iff' {a b} := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rw [regularSpider_def, pathGraph_adj]
    dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
    by_cases ha₁ : a < ℓ <;> by_cases hb₁ : b < ℓ
    · simp only [ha₁, hb₁, ↓reduceDIte, spiderGraph_adj_some_some, true_and]
      omega
    · simp only [ha₁, hb₁, ↓reduceDIte]
      by_cases hb₂ : b = ℓ
      · simp only [hb₂, ↓reduceDIte]
        rw [spiderGraph_def]; dsimp only
        omega
      · simp only [hb₂, ↓reduceDIte, spiderGraph_adj_some_some, Fin.mk.injEq]
        omega
    · simp only [ha₁, hb₁, ↓reduceDIte]
      by_cases ha₂ : a = ℓ
      · simp only [ha₂, ↓reduceDIte]
        rw [spiderGraph_def]; dsimp only
        omega
      · simp only [ha₂, ↓reduceDIte, spiderGraph_adj_some_some, Fin.mk.injEq]
        omega
    · simp only [ha₁, hb₁, ↓reduceDIte]
      by_cases ha₂ : a = ℓ <;> by_cases hb₂ : b = ℓ
      · simp [ha₂, hb₂]
      · simp only [ha₂, hb₂, ↓reduceDIte]
        rw [spiderGraph_def]; dsimp only
        omega
      · simp only [ha₂, hb₂, ↓reduceDIte]
        rw [spiderGraph_def]; dsimp only
        omega
      · simp only [ha₂, hb₂, ↓reduceDIte, spiderGraph_adj_some_some, true_and]
        omega

lemma spiderLegPairEmb_def (n ℓ : ℕ) (j : Fin n) (i : Fin (2 * ℓ + 1)) :
    spiderLegPairEmb n ℓ j i =
      if hi₁ : i.1 < ℓ then
        some ⟨⟨2 * j.1, by omega⟩, ⟨ℓ - 1 - i.1, by omega⟩⟩
      else if hi₂ : i.1 = ℓ then
        none
      else
        some ⟨⟨2 * j.1 + 1, by omega⟩, ⟨i.1 - ℓ - 1, by omega⟩⟩ := rfl

@[simp] theorem spiderLegPairEmb_apply_of_lt (n ℓ : ℕ) (j : Fin n) {i : Fin (2 * ℓ + 1)}
    (hi : i.1 < ℓ) :
    spiderLegPairEmb n ℓ j i = some ⟨⟨2 * j.1, by omega⟩, ⟨ℓ - 1 - i.1, by omega⟩⟩ := by
  simp [spiderLegPairEmb_def, hi]

@[simp] theorem spiderLegPairEmb_apply_mid (n ℓ : ℕ) (j : Fin n) {i : Fin (2 * ℓ + 1)}
    (hi : i.1 = ℓ) :
    spiderLegPairEmb n ℓ j i = none := by
  simp [spiderLegPairEmb_def, hi]

@[simp] theorem spiderLegPairEmb_apply_gt (n ℓ : ℕ) (j : Fin n) {i : Fin (2 * ℓ + 1)}
    (hi : ℓ < i.1) :
    spiderLegPairEmb n ℓ j i = some ⟨⟨2 * j.1 + 1, by omega⟩, ⟨i.1 - ℓ - 1, by omega⟩⟩ := by
  have h1 : ¬ i.1 < ℓ := by omega
  have h2 : i.1 ≠ ℓ := by omega
  simp [spiderLegPairEmb_def, h1, h2]

/-- The initial endpoint `0` of `spiderLegPairEmb n ℓ j` is the leaf tip of leg `2 * j`. -/
theorem spiderLegPairEmb_apply_zero (n ℓ : ℕ) (j : Fin n) (hℓ : 1 ≤ ℓ) :
    spiderLegPairEmb n ℓ j ⟨0, by omega⟩ =
      some ⟨⟨2 * j.1, by omega⟩, ⟨ℓ - 1, by omega⟩⟩ := by
  rw [spiderLegPairEmb_apply_of_lt n ℓ j (by dsimp; omega)]
  congr 2

/-- The terminal endpoint `2 * ℓ` of `spiderLegPairEmb n ℓ j` is the leaf tip of leg `2 * j + 1`. -/
theorem spiderLegPairEmb_apply_two_mul (n ℓ : ℕ) (j : Fin n) (hℓ : 1 ≤ ℓ) :
    spiderLegPairEmb n ℓ j ⟨2 * ℓ, by omega⟩ =
      some ⟨⟨2 * j.1 + 1, by omega⟩, ⟨ℓ - 1, by omega⟩⟩ := by
  rw [spiderLegPairEmb_apply_gt n ℓ j (by dsimp; omega)]
  congr 2; ext; dsimp; omega

/-- Every vertex of `regularSpider n ℓ` (when `1 ≤ n`) is covered by at least one path embedding
`spiderLegPairEmb n ℓ j`. -/
theorem exists_spiderLegPairEmb_eq {n ℓ : ℕ} (hn : 1 ≤ n)
    (v : Option (Σ _ : Fin (2 * n), Fin ℓ)) :
    ∃ (j : Fin n) (i : Fin (2 * ℓ + 1)), spiderLegPairEmb n ℓ j i = v := by
  rcases v with none | ⟨⟨leg, hleg⟩, ⟨pos, hpos⟩⟩
  · exact ⟨⟨0, by omega⟩, ⟨ℓ, by omega⟩, spiderLegPairEmb_apply_mid n ℓ _ rfl⟩
  · by_cases heven : leg % 2 = 0
    · refine ⟨⟨leg / 2, by omega⟩, ⟨ℓ - 1 - pos, by omega⟩, ?_⟩
      rw [spiderLegPairEmb_apply_of_lt n ℓ _ (by dsimp; omega)]
      congr 2
      · ext; dsimp; omega
      · ext; dsimp; omega
    · refine ⟨⟨leg / 2, by omega⟩, ⟨ℓ + 1 + pos, by omega⟩, ?_⟩
      rw [spiderLegPairEmb_apply_gt n ℓ _ (by dsimp; omega)]
      congr 2
      · ext; dsimp; omega
      · ext; dsimp; omega

/-- When `1 ≤ n` and `1 ≤ ℓ`, the hub `none` has at least two distinct neighbors and hence is not a
leaf of `regularSpider n ℓ`. -/
theorem not_isLeaf_regularSpider_none {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    ¬ (regularSpider n ℓ).IsLeaf none := by
  have hnon : (regularSpider n ℓ).IsNonLeaf none := by
    rw [regularSpider_def, isNonLeaf_iff]
    refine ⟨some ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, rfl,
      some ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩, rfl, ?_⟩
    simp
  exact hnon.not_isLeaf

/-- Characterization of leaf vertices of `regularSpider n ℓ` when `1 ≤ n` and `1 ≤ ℓ`: a vertex is
a leaf if and only if it is the tip `some ⟨leg, ⟨ℓ - 1, _⟩⟩` of some leg. -/
theorem isLeaf_regularSpider_iff {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (v : Option (Σ _ : Fin (2 * n), Fin ℓ)) :
    (regularSpider n ℓ).IsLeaf v ↔ ∃ p : Σ _ : Fin (2 * n), Fin ℓ, v = some p ∧ p.2.1 + 1 = ℓ := by
  rcases v with none | p
  · exact iff_of_false (not_isLeaf_regularSpider_none hn hℓ) (by simp)
  · rw [regularSpider_def, isLeaf_spiderGraph_some_iff]
    simp

end SpiderLegPairs

/-! ### 3. Spider Weight Assignment and Star-Convexity Theorem -/

section SpiderEmbeddingTheorem

/-- Weight function on `regularSpider n ℓ` assigning `u` to the hub `none` and placing the
first half of `seqs j` (from tip to hub) on leg `2 * j` and the second half (from hub to tip) on
leg `2 * j + 1`. -/
@[expose] def spiderWeightOfSeqs {n ℓ : ℕ} (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ) :
    Option (Σ _ : Fin (2 * n), Fin ℓ) → ℝ
  | none => u
  | some ⟨leg, pos⟩ =>
    if leg.1 % 2 = 0 then
      seqs ⟨leg.1 / 2, by omega⟩ ⟨ℓ - 1 - pos.1, by omega⟩
    else
      seqs ⟨leg.1 / 2, by omega⟩ ⟨ℓ + 1 + pos.1, by omega⟩

lemma spiderWeightOfSeqs_def {n ℓ : ℕ} (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ) :
    spiderWeightOfSeqs seqs u = fun
      | none => u
      | some ⟨leg, pos⟩ =>
        if leg.1 % 2 = 0 then
          seqs ⟨leg.1 / 2, by omega⟩ ⟨ℓ - 1 - pos.1, by omega⟩
        else
          seqs ⟨leg.1 / 2, by omega⟩ ⟨ℓ + 1 + pos.1, by omega⟩ := rfl

@[simp] theorem spiderWeightOfSeqs_none {n ℓ : ℕ} (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ) :
    spiderWeightOfSeqs seqs u none = u := rfl

@[simp] theorem spiderWeightOfSeqs_some {n ℓ : ℕ} (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ)
    (leg : Fin (2 * n)) (pos : Fin ℓ) :
    spiderWeightOfSeqs seqs u (some ⟨leg, pos⟩) =
      if leg.1 % 2 = 0 then
        seqs ⟨leg.1 / 2, by omega⟩ ⟨ℓ - 1 - pos.1, by omega⟩
      else
        seqs ⟨leg.1 / 2, by omega⟩ ⟨ℓ + 1 + pos.1, by omega⟩ := rfl

/-- Along the `j`-th leaf-to-leaf path embedding `spiderLegPairEmb n ℓ j`, the spider weight
`spiderWeightOfSeqs seqs u` agrees pointwise with `seqs j`. -/
theorem spiderWeightOfSeqs_spiderLegPairEmb {n ℓ : ℕ} (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ)
    (u : ℝ) (hmid : ∀ j : Fin n, seqs j ⟨ℓ, by omega⟩ = u) (j : Fin n) (i : Fin (2 * ℓ + 1)) :
    spiderWeightOfSeqs seqs u (spiderLegPairEmb n ℓ j i) = seqs j i := by
  by_cases hi₁ : i.1 < ℓ
  · rw [spiderLegPairEmb_apply_of_lt n ℓ j hi₁, spiderWeightOfSeqs_some]
    have hmod : (2 * j.1) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    congr 1 <;> ext <;> dsimp <;> omega
  · by_cases hi₂ : i.1 = ℓ
    · rw [spiderLegPairEmb_apply_mid n ℓ j hi₂, spiderWeightOfSeqs_none]
      have heq : (⟨ℓ, by omega⟩ : Fin (2 * ℓ + 1)) = i := Fin.ext hi₂.symm
      rw [← heq, hmid j]
    · have hi₃ : ℓ < i.1 := by omega
      rw [spiderLegPairEmb_apply_gt n ℓ j hi₃, spiderWeightOfSeqs_some]
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 1 <;> ext <;> dsimp <;> omega

/-- When `1 ≤ n`, `∀ j, seqs j ⟨ℓ, _⟩ = u`, and `∀ j i, u ≤ seqs j i`, the shared central value `u`
is the least element of the joint range of all sequences `seqs j`. -/
theorem isLeast_range_seqs {n ℓ : ℕ} (hn : 1 ≤ n) (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ)
    (hmid : ∀ j : Fin n, seqs j ⟨ℓ, by omega⟩ = u)
    (hmin : ∀ (j : Fin n) (i : Fin (2 * ℓ + 1)), u ≤ seqs j i) :
    IsLeast (Set.range fun p : Fin n × Fin (2 * ℓ + 1) ↦ seqs p.1 p.2) u := by
  refine ⟨⟨(⟨0, by omega⟩, ⟨ℓ, by omega⟩), hmid ⟨0, by omega⟩⟩, ?_⟩
  rintro _ ⟨⟨j, i⟩, rfl⟩
  exact hmin j i

private def pathGraphWalkUp (m : ℕ) :
    ∀ (k d : ℕ) (hkd : k + d < m), (pathGraph m).Walk ⟨k, by omega⟩ ⟨k + d, hkd⟩
  | _, 0, _ => .nil
  | k, d + 1, hkd =>
    .cons (by rw [pathGraph_adj]; dsimp; omega)
      ((pathGraphWalkUp m (k + 1) d (by omega)).copy rfl (by congr 1; omega))

private lemma mem_support_pathGraphWalkUp (m : ℕ) :
    ∀ (k d : ℕ) (hkd : k + d < m) {x : Fin m},
      x ∈ (pathGraphWalkUp m k d hkd).support → k ≤ x.1 ∧ x.1 ≤ k + d
  | k, 0, hkd, x, hx => by
    simp only [pathGraphWalkUp, Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨le_rfl, by dsimp; omega⟩
  | k, d + 1, hkd, x, hx => by
    simp only [pathGraphWalkUp, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨le_rfl, by dsimp; omega⟩
    · rw [Walk.support_copy] at hx
      obtain ⟨h1, h2⟩ := mem_support_pathGraphWalkUp m (k + 1) d (by omega) hx
      exact ⟨by omega, by omega⟩

private lemma isPath_pathGraphWalkUp (m : ℕ) :
    ∀ (k d : ℕ) (hkd : k + d < m), (pathGraphWalkUp m k d hkd).IsPath
  | _, 0, _ => Walk.IsPath.nil
  | k, d + 1, hkd => by
    dsimp only [pathGraphWalkUp]
    apply Walk.IsPath.cons
    · rw [Walk.isPath_def, Walk.support_copy]
      exact (isPath_pathGraphWalkUp m (k + 1) d (by omega)).support_nodup
    · intro hmem
      rw [Walk.support_copy] at hmem
      obtain ⟨h1, _⟩ := mem_support_pathGraphWalkUp m (k + 1) d (by omega) hmem
      dsimp at h1
      omega

private lemma isWeightedNondecreasing_pathGraphWalkUp {m : ℕ} {w : Fin m → ℝ} :
    ∀ (k d : ℕ) (hkd : k + d < m),
      (∀ (a : ℕ) (ha : a + 1 < m), k ≤ a → a + 1 ≤ k + d →
        w ⟨a, by omega⟩ ≤ w ⟨a + 1, ha⟩) →
      IsWeightedNondecreasing w (pathGraphWalkUp m k d hkd)
  | k, 0, hkd, _ => isWeightedNondecreasing_nil w ⟨k, by omega⟩
  | k, d + 1, hkd, hstep => by
    dsimp only [pathGraphWalkUp]
    rw [isWeightedNondecreasing_cons_iff, isWeightedNondecreasing_copy_iff]
    refine ⟨hstep k (by omega) le_rfl (by omega), ?_⟩
    exact isWeightedNondecreasing_pathGraphWalkUp (k + 1) d (by omega) fun a ha ha1 ha2 ↦
      hstep a ha (by omega) (by omega)

private lemma isWeightedNonincreasing_pathGraphWalkUp {m : ℕ} {w : Fin m → ℝ} :
    ∀ (k d : ℕ) (hkd : k + d < m),
      (∀ (a : ℕ) (ha : a + 1 < m), k ≤ a → a + 1 ≤ k + d →
        w ⟨a + 1, ha⟩ ≤ w ⟨a, by omega⟩) →
      IsWeightedNonincreasing w (pathGraphWalkUp m k d hkd)
  | k, 0, hkd, _ => isWeightedNonincreasing_nil w ⟨k, by omega⟩
  | k, d + 1, hkd, hstep => by
    dsimp only [pathGraphWalkUp]
    rw [isWeightedNonincreasing_cons_iff, isWeightedNonincreasing_copy_iff]
    refine ⟨hstep k (by omega) le_rfl (by omega), ?_⟩
    exact isWeightedNonincreasing_pathGraphWalkUp (k + 1) d (by omega) fun a ha ha1 ha2 ↦
      hstep a ha (by omega) (by omega)

/-- Under the hypotheses of the convex-sequence embedding theorem (`1 ≤ n`, `1 ≤ ℓ`, each
`seqs j` is finite convex with minimum `u` at index `ℓ`), the hub `none` belongs to the core of
`(regularSpider n ℓ, spiderWeightOfSeqs seqs u)`. -/
theorem mem_core_regularSpider_weightOfSeqs {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ)
    (hconv : ∀ j : Fin n, IsFiniteConvexSeq (seqs j))
    (hmid : ∀ j : Fin n, seqs j ⟨ℓ, by omega⟩ = u)
    (hmin : ∀ (j : Fin n) (i : Fin (2 * ℓ + 1)), u ≤ seqs j i) :
    none ∈ core (regularSpider n ℓ) (spiderWeightOfSeqs seqs u) := by
  rw [mem_core_iff]
  intro v hv
  rw [mem_leafSet_iff, isLeaf_regularSpider_iff hn hℓ] at hv
  rcases hv with ⟨⟨⟨leg, hleg⟩, ⟨pos, hpos⟩⟩, rfl, htip⟩
  dsimp only at htip
  let j : Fin n := ⟨leg / 2, by omega⟩
  have hjmin : ∀ i : Fin (2 * ℓ + 1), seqs j ⟨ℓ, by omega⟩ ≤ seqs j i := fun i ↦ by
    rw [hmid j]
    exact hmin j i
  by_cases heven : leg % 2 = 0
  · let q₀ := (pathGraphWalkUp (2 * ℓ + 1) 0 ℓ (by omega)).reverse
    have hq₀_path : q₀.IsPath := (isPath_pathGraphWalkUp (2 * ℓ + 1) 0 ℓ (by omega)).reverse
    have hq₀_dec : IsWeightedNondecreasing (seqs j) q₀ := by
      rw [isWeightedNondecreasing_reverse_iff]
      exact isWeightedNonincreasing_pathGraphWalkUp 0 ℓ (by omega) fun a _ _ ha2 ↦
        isFiniteConvexSeq_antitone_left_of_min (hconv j) hjmin (Nat.le_succ a) (by dsimp; omega)
    let p₀ := q₀.map (spiderLegPairEmb n ℓ j).toHom
    have hstart : spiderLegPairEmb n ℓ j ⟨0 + ℓ, by omega⟩ = none :=
      spiderLegPairEmb_apply_mid n ℓ j (by dsimp; omega)
    have hend : spiderLegPairEmb n ℓ j ⟨0, by omega⟩ =
        some ⟨⟨leg, hleg⟩, ⟨pos, hpos⟩⟩ := by
      rw [spiderLegPairEmb_apply_zero n ℓ j hℓ]
      congr 2
      · ext; dsimp [j]; omega
      · ext; dsimp; omega
    refine ⟨p₀.copy hstart hend, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hq₀_path.map (spiderLegPairEmb n ℓ j).injective
    · rw [isWeightedMonotoneWalk_copy_iff]
      left
      rw [isWeightedNondecreasing_map_iff]
      have hcomp : spiderWeightOfSeqs seqs u ∘ (spiderLegPairEmb n ℓ j).toHom = seqs j :=
        funext fun i ↦ spiderWeightOfSeqs_spiderLegPairEmb seqs u hmid j i
      rwa [hcomp]
  · let q₁ := pathGraphWalkUp (2 * ℓ + 1) ℓ ℓ (by omega)
    have hq₁_path : q₁.IsPath := isPath_pathGraphWalkUp (2 * ℓ + 1) ℓ ℓ (by omega)
    have hq₁_inc : IsWeightedNondecreasing (seqs j) q₁ :=
      isWeightedNondecreasing_pathGraphWalkUp ℓ ℓ (by omega) fun a _ ha1 _ ↦
        isFiniteConvexSeq_monotone_right_of_min (hconv j) hjmin ha1 (Nat.le_succ a)
    let p₁ := q₁.map (spiderLegPairEmb n ℓ j).toHom
    have hstart : spiderLegPairEmb n ℓ j ⟨ℓ, by omega⟩ = none :=
      spiderLegPairEmb_apply_mid n ℓ j rfl
    have hend : spiderLegPairEmb n ℓ j ⟨ℓ + ℓ, by omega⟩ =
        some ⟨⟨leg, hleg⟩, ⟨pos, hpos⟩⟩ := by
      have heq : (⟨ℓ + ℓ, by omega⟩ : Fin (2 * ℓ + 1)) = ⟨2 * ℓ, by omega⟩ := by
        ext; dsimp; omega
      rw [heq, spiderLegPairEmb_apply_two_mul n ℓ j hℓ]
      congr 2
      · ext; dsimp [j]; omega
      · ext; dsimp; omega
    refine ⟨p₁.copy hstart hend, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hq₁_path.map (spiderLegPairEmb n ℓ j).injective
    · rw [isWeightedMonotoneWalk_copy_iff]
      left
      rw [isWeightedNondecreasing_map_iff]
      have hcomp : spiderWeightOfSeqs seqs u ∘ (spiderLegPairEmb n ℓ j).toHom = seqs j :=
        funext fun i ↦ spiderWeightOfSeqs_spiderLegPairEmb seqs u hmid j i
      rwa [hcomp]

/-- **Convex-sequence embedding theorem**: given `1 ≤ n`, `1 ≤ ℓ`, and `n` finite convex
sequences `seqs j : Fin (2 * ℓ + 1) → ℝ` all taking their global minimum `u` at the central
index `⟨ℓ, _⟩`, there exists a vertex weight function `w` on `regularSpider n ℓ` that realizes
`seqs j` along each leaf-to-leaf path embedding `spiderLegPairEmb n ℓ j`, places the hub `none` in
`core (regularSpider n ℓ) w`, and makes `(regularSpider n ℓ, w)` star-convex. -/
theorem exists_spider_embedding_isStarConvex {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (seqs : Fin n → Fin (2 * ℓ + 1) → ℝ) (u : ℝ)
    (hconv : ∀ j : Fin n, IsFiniteConvexSeq (seqs j))
    (hmid : ∀ j : Fin n, seqs j ⟨ℓ, by omega⟩ = u)
    (hmin : ∀ (j : Fin n) (i : Fin (2 * ℓ + 1)), u ≤ seqs j i) :
    ∃ w : Option (Σ _ : Fin (2 * n), Fin ℓ) → ℝ,
      (∀ (j : Fin n) (i : Fin (2 * ℓ + 1)), w (spiderLegPairEmb n ℓ j i) = seqs j i) ∧
      none ∈ core (regularSpider n ℓ) w ∧
      IsStarConvex (regularSpider n ℓ) w := by
  refine ⟨spiderWeightOfSeqs seqs u,
    fun j i ↦ spiderWeightOfSeqs_spiderLegPairEmb seqs u hmid j i,
    mem_core_regularSpider_weightOfSeqs hn hℓ seqs u hconv hmid hmin, ?_⟩
  rw [isStarConvex_iff]
  refine ⟨?_, ⟨none, mem_core_regularSpider_weightOfSeqs hn hℓ seqs u hconv hmid hmin⟩⟩
  refine ⟨some ⟨⟨0, by omega⟩, ⟨ℓ - 1, by omega⟩⟩, ?_⟩
  rw [mem_leafSet_iff, isLeaf_regularSpider_iff hn hℓ]
  exact ⟨⟨⟨0, by omega⟩, ⟨ℓ - 1, by omega⟩⟩, rfl, by dsimp; omega⟩

end SpiderEmbeddingTheorem

/-! ### 4. Concrete Nontrivial Witness -/

section ConcreteWitness

/-- Concrete family of two finite convex sequences of length `5` (`ℓ = 2`, `n = 2`) with shared
central minimum `0` at index `2`. -/
@[expose] def witnessSeqs : Fin 2 → Fin 5 → ℝ :=
  ![ ![2, 1, 0, 1, 2], ![4, 1, 0, 2, 5] ]

theorem isFiniteConvexSeq_witnessSeqs_zero : IsFiniteConvexSeq (witnessSeqs 0) := by
  rw [isFiniteConvexSeq_iff_two_mul_le]
  intro i hi
  rcases i with _ | _ | _ | i <;> [skip; skip; skip; omega] <;>
    simp [witnessSeqs]

theorem isFiniteConvexSeq_witnessSeqs_one : IsFiniteConvexSeq (witnessSeqs 1) := by
  rw [isFiniteConvexSeq_iff_two_mul_le]
  intro i hi
  rcases i with _ | _ | _ | i <;> [skip; skip; skip; omega] <;>
    simp [witnessSeqs] <;> norm_num

/-- Concrete nontrivial witness (`n = 2`, `ℓ = 2`, `u = 0`) showing that `spiderWeightOfSeqs`
places the hub `none` in `core (regularSpider 2 2)` and makes `regularSpider 2 2` star-convex. -/
theorem isStarConvex_regularSpider_witness :
    none ∈ core (regularSpider 2 2) (spiderWeightOfSeqs witnessSeqs 0) ∧
      IsStarConvex (regularSpider 2 2) (spiderWeightOfSeqs witnessSeqs 0) := by
  have hconv : ∀ j : Fin 2, IsFiniteConvexSeq (witnessSeqs j) := by
    intro j
    fin_cases j
    · exact isFiniteConvexSeq_witnessSeqs_zero
    · exact isFiniteConvexSeq_witnessSeqs_one
  have hmid : ∀ j : Fin 2, witnessSeqs j ⟨2, by omega⟩ = 0 := by
    intro j
    fin_cases j <;> simp [witnessSeqs]
  have hmin : ∀ (j : Fin 2) (i : Fin 5), (0 : ℝ) ≤ witnessSeqs j i := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [witnessSeqs]
  obtain ⟨w, hw, hcore, hsc⟩ :=
    exists_spider_embedding_isStarConvex (n := 2) (ℓ := 2) (by decide) (by decide)
      witnessSeqs 0 hconv hmid hmin
  have hweq : w = spiderWeightOfSeqs witnessSeqs 0 := by
    ext v
    obtain ⟨j, i, rfl⟩ := exists_spiderLegPairEmb_eq (n := 2) (ℓ := 2) (by decide) v
    rw [hw j i, spiderWeightOfSeqs_spiderLegPairEmb witnessSeqs 0 hmid j i]
  rw [← hweq]
  exact ⟨hcore, hsc⟩

end ConcreteWitness

end Papers.arxiv_2604_20900
