module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, "Sharper Zarankiewicz and
   Diagonal Bipartite Ramsey Bounds", arXiv:2609.32937, https://arxiv.org/abs/2609.32937.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bipartite Graph Parameters, Potential Functions, and Bipartite Ramsey Numbers

This module establishes the foundational definitions and basic APIs under standard Lean axioms
for bipartite graphs with specified vertex classes `L` and `R` (modeled as subgraphs
`G ≤ completeBipartiteGraph L R`), harmonic-mean size factors, link subgraphs, potential
functions, inductive thresholds, and diagonal/off-diagonal bipartite Ramsey numbers.

## Main declarations

- `Papers.arxiv_2609_32937.harmonicMean`: harmonic mean `2 * s * t / (s + t)` (extended by `0`
  outside `0 < s ∧ 0 < t`), with positivity, monotonicity, scaling, and comparison lemmas.
- `Papers.arxiv_2609_32937.bipEdges`, `Papers.arxiv_2609_32937.rightNeighbors`,
  `Papers.arxiv_2609_32937.leftNeighbors`, `Papers.arxiv_2609_32937.leftDeg`,
  `Papers.arxiv_2609_32937.rightDeg`, `Papers.arxiv_2609_32937.bipEdgesBetween`,
  `Papers.arxiv_2609_32937.bipDensity`: bipartite edge sets, one-sided neighborhoods and degrees,
  cross-edge counts, and bipartite edge density.
- `Papers.arxiv_2609_32937.bipInduce`, `Papers.arxiv_2609_32937.fullLink`,
  `Papers.arxiv_2609_32937.fullLinkDensity`, `Papers.arxiv_2609_32937.residualLeft`,
  `Papers.arxiv_2609_32937.residualRight`, `Papers.arxiv_2609_32937.residualLink`,
  `Papers.arxiv_2609_32937.residualLinkDensity`,
  `Papers.arxiv_2609_32937.completeBipartiteGraph_isContained_iff_of_le`,
  `Papers.arxiv_2609_32937.completeBipartiteGraph_diag_isContained_iff_of_le`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_residualLink`: induced bipartite
  subgraphs, full and residual links, and biclique containment and extension lemmas.
- `Papers.arxiv_2609_32937.uncorrectedPotential`, `Papers.arxiv_2609_32937.densityWeight`,
  `Papers.arxiv_2609_32937.potential`, `Papers.arxiv_2609_32937.edgeExpectation`,
  `Papers.arxiv_2609_32937.potentialBase`, `Papers.arxiv_2609_32937.potentialThreshold`:
  uncorrected and weighted potentials, uniform edge expectation, and inductive thresholds.
- `Papers.arxiv_2609_32937.bipartiteRamseyNumber`: bipartite Ramsey number `b(s, t)` on
  `K_{N, N}`, together with finiteness, threshold equivalence, monotonicity, symmetry, and
  `b(1, 1) = 1`.

## Source correspondence

All references correspond to `bipartite_ramsey.tex`:

- Section 1 (around `\label{thm:ramsey}`): `bipartiteRamseyNumber`.
- Section 2: `residualLeft`,
  `residualRight`, `residualLink`, `edgeExpectation`, and residual biclique extension.
- Section 2.3:
  `densityWeight`, `potential`, `potentialBase`, `potentialThreshold`.
- Section 3: `harmonicMean`, `bipEdges`,
  `rightNeighbors`, `leftNeighbors`, `leftDeg`, `rightDeg`, `bipEdgesBetween`, `bipDensity`,
  `fullLink`, `fullLinkDensity`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2609_32937

/-! ### 1. Harmonic Mean -/

section HarmonicMean

/-- Harmonic mean `2 * s * t / (s + t)` for `s, t > 0`, extended by `0` otherwise. -/
noncomputable def harmonicMean (s t : ℝ) : ℝ :=
  if 0 < s ∧ 0 < t then 2 * s * t / (s + t) else 0

/-- Definitional unfolding of `harmonicMean`. -/
lemma harmonicMean_def (s t : ℝ) :
    harmonicMean s t = if 0 < s ∧ 0 < t then 2 * s * t / (s + t) else 0 := rfl

/-- Formula for `harmonicMean s t` when both arguments are positive. -/
theorem harmonicMean_of_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    harmonicMean s t = 2 * s * t / (s + t) := by
  rw [harmonicMean_def, ite_eq_left_iff]; exact fun h ↦ (h ⟨hs, ht⟩).elim

/-- `harmonicMean s t` vanishes when `s ≤ 0`. -/
theorem harmonicMean_eq_zero_of_le_zero_left {s t : ℝ} (hs : s ≤ 0) : harmonicMean s t = 0 := by
  rw [harmonicMean_def, ite_eq_right_iff]; exact fun h ↦ (hs.not_gt h.1).elim

/-- `harmonicMean s t` vanishes when `t ≤ 0`. -/
theorem harmonicMean_eq_zero_of_le_zero_right {s t : ℝ} (ht : t ≤ 0) : harmonicMean s t = 0 := by
  rw [harmonicMean_def, ite_eq_right_iff]; exact fun h ↦ (ht.not_gt h.2).elim

/-- `harmonicMean 0 t = 0`. -/
@[simp, grind =]
theorem harmonicMean_zero_left (t : ℝ) : harmonicMean 0 t = 0 :=
  harmonicMean_eq_zero_of_le_zero_left le_rfl

/-- `harmonicMean s 0 = 0`. -/
@[simp, grind =]
theorem harmonicMean_zero_right (s : ℝ) : harmonicMean s 0 = 0 :=
  harmonicMean_eq_zero_of_le_zero_right le_rfl

/-- Symmetry of `harmonicMean`. -/
theorem harmonicMean_comm (s t : ℝ) : harmonicMean s t = harmonicMean t s := by
  rw [harmonicMean_def, harmonicMean_def]
  by_cases h : 0 < s ∧ 0 < t
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨h.2, h.1⟩).elim)]
    ring
  · have h' : ¬ (0 < t ∧ 0 < s) := fun ⟨ht, hs⟩ ↦ h ⟨hs, ht⟩
    rw [ite_eq_right_iff.mpr (fun hn ↦ (h hn).elim),
      ite_eq_right_iff.mpr (fun hn ↦ (h' hn).elim)]

/-- On nonnegative reals, `harmonicMean x x = x`. -/
theorem harmonicMean_self {x : ℝ} (hx : 0 ≤ x) : harmonicMean x x = x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · exact harmonicMean_zero_left 0
  · rw [harmonicMean_of_pos hxpos hxpos]; field_simp; ring

/-- Nonnegativity of `harmonicMean`. -/
theorem harmonicMean_nonneg (s t : ℝ) : 0 ≤ harmonicMean s t := by
  rw [harmonicMean_def]; split_ifs with h
  · exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two h.1.le) h.2.le) (add_pos h.1 h.2).le
  · exact le_rfl

/-- Positivity characterization of `harmonicMean`. -/
@[simp, grind =]
theorem harmonicMean_pos_iff {s t : ℝ} : 0 < harmonicMean s t ↔ 0 < s ∧ 0 < t := by
  rw [harmonicMean_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun ⟨hs, ht⟩ ↦ div_pos (by positivity) (add_pos hs ht)⟩
  · exact ⟨fun hlt ↦ (lt_irrefl (0 : ℝ) hlt).elim, fun h' ↦ (h h').elim⟩

/-- Reciprocal formula for `harmonicMean` on positive reals. -/
theorem inv_harmonicMean {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (harmonicMean s t)⁻¹ = (s⁻¹ + t⁻¹) / 2 := by
  rw [harmonicMean_of_pos hs ht]; field_simp; ring

/-- Monotonicity of `harmonicMean` on `[0, ∞) × [0, ∞)`. -/
theorem harmonicMean_mono {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) : harmonicMean s₁ t₁ ≤ harmonicMean s₂ t₂ := by
  rcases hs₁.eq_or_lt with rfl | hs₁pos; · simpa using harmonicMean_nonneg s₂ t₂
  rcases ht₁.eq_or_lt with rfl | ht₁pos; · simpa using harmonicMean_nonneg s₂ t₂
  have hs₂pos : 0 < s₂ := hs₁pos.trans_le hs
  have ht₂pos : 0 < t₂ := ht₁pos.trans_le ht
  rw [← inv_le_inv₀ (harmonicMean_pos_iff.mpr ⟨hs₂pos, ht₂pos⟩)
    (harmonicMean_pos_iff.mpr ⟨hs₁pos, ht₁pos⟩),
    inv_harmonicMean hs₂pos ht₂pos, inv_harmonicMean hs₁pos ht₁pos]
  have his := inv_anti₀ hs₁pos hs
  have hit := inv_anti₀ ht₁pos ht
  linarith

/-- Lower bound `min s t ≤ harmonicMean s t` for nonnegative `s, t`. -/
theorem min_le_harmonicMean {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min s t ≤ harmonicMean s t := by
  rcases hs.eq_or_lt with rfl | hspos; · simp [le_trans (min_le_left 0 t) le_rfl]
  rcases ht.eq_or_lt with rfl | htpos; · simp [le_trans (min_le_right s 0) le_rfl]
  rw [harmonicMean_of_pos hspos htpos, le_div_iff₀ (add_pos hspos htpos)]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]; nlinarith
  · rw [min_eq_right hts]; nlinarith

/-- Upper bound `harmonicMean s t ≤ 2 * min s t` for nonnegative `s, t`. -/
theorem harmonicMean_le_two_mul_min {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    harmonicMean s t ≤ 2 * min s t := by
  rcases hs.eq_or_lt with rfl | hspos; · simp [le_min le_rfl ht]
  rcases ht.eq_or_lt with rfl | htpos; · simp [le_min hs le_rfl]
  rw [harmonicMean_of_pos hspos htpos, div_le_iff₀ (add_pos hspos htpos)]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]; nlinarith
  · rw [min_eq_right hts]; nlinarith

/-- Positive homogeneity of `harmonicMean` under nonnegative scaling. -/
theorem harmonicMean_mul_left {c : ℝ} (hc : 0 ≤ c) (s t : ℝ) :
    harmonicMean (c * s) (c * t) = c * harmonicMean s t := by
  rcases hc.eq_or_lt with rfl | hcpos; · simp
  rw [harmonicMean_def, harmonicMean_def]
  by_cases h : 0 < s ∧ 0 < t
  · have h' : 0 < c * s ∧ 0 < c * t := ⟨mul_pos hcpos h.1, mul_pos hcpos h.2⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    field_simp
  · have h' : ¬ (0 < c * s ∧ 0 < c * t) := fun ⟨h1, h2⟩ ↦
      h ⟨(mul_pos_iff_of_pos_left hcpos).mp h1, (mul_pos_iff_of_pos_left hcpos).mp h2⟩
    rw [ite_eq_right_iff.mpr (fun hn ↦ (h' hn).elim),
      ite_eq_right_iff.mpr (fun hn ↦ (h hn).elim), mul_zero]

/-- If one positive argument of `harmonicMean` equals `1`, the harmonic mean is `< 2`. -/
theorem harmonicMean_lt_two_of_eq_one {s t : ℝ}
    (h : (s = 1 ∧ 0 < t) ∨ (0 < s ∧ t = 1)) : harmonicMean s t < 2 := by
  rcases h with ⟨rfl, ht⟩ | ⟨hs, rfl⟩
  · rw [harmonicMean_of_pos zero_lt_one ht, div_lt_iff₀ (by linarith)]; linarith
  · rw [harmonicMean_of_pos hs zero_lt_one, div_lt_iff₀ (by linarith)]; linarith

end HarmonicMean

/-! ### 2. Bipartite Edges, Degrees, Neighborhoods, and Density -/

section BipartiteBasics

/-- Set of cross-edges `(x, y) : L × R` of `G : SimpleGraph (L ⊕ R)`. -/
noncomputable def bipEdges {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) : Finset (L × R) := by
  classical exact (Finset.univ : Finset (L × R)).filter fun p ↦ G.Adj (.inl p.1) (.inr p.2)

/-- Definitional unfolding of `bipEdges`. -/
lemma bipEdges_def {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    bipEdges G = by
      classical exact (Finset.univ : Finset (L × R)).filter fun p ↦ G.Adj (.inl p.1) (.inr p.2) :=
  rfl

/-- Membership characterization for `bipEdges`. -/
@[simp, grind =]
theorem mem_bipEdges_iff {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (p : L × R) :
    p ∈ bipEdges G ↔ G.Adj (.inl p.1) (.inr p.2) := by
  classical simp [bipEdges]

/-- Pair membership characterization for `bipEdges`. -/
@[grind =]
theorem mk_mem_bipEdges_iff {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    (x, y) ∈ bipEdges G ↔ G.Adj (.inl x) (.inr y) := mem_bipEdges_iff G (x, y)

/-- For `G ≤ completeBipartiteGraph L R`, `#(bipEdges G) = #G.edgeFinset`. -/
theorem card_bipEdges_eq_card_edgeFinset {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph L R) :
    #(bipEdges G) = #G.edgeFinset := by
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
  · intro p hp; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (mem_bipEdges_iff G p).mp hp
  · intro p _ q _ h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact False.elim (Sum.inl_ne_inr h1)
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he; have hc := hG he
    cases u with
    | inl x => cases v with
      | inl x' => simp [completeBipartiteGraph_adj] at hc
      | inr y => exact ⟨(x, y), (mk_mem_bipEdges_iff G x y).mpr he, rfl⟩
    | inr y => cases v with
      | inl x => exact ⟨(x, y), (mk_mem_bipEdges_iff G x y).mpr he.symm, Sym2.eq_swap⟩
      | inr y' => simp [completeBipartiteGraph_adj] at hc

/-- Classical `Nat.card G.edgeSet` bridge without requiring a `DecidableRel` instance. -/
theorem natCard_edgeSet_eq_card_bipEdges {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hG : G ≤ completeBipartiteGraph L R) :
    Nat.card G.edgeSet = #(bipEdges G) := by
  classical rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, card_bipEdges_eq_card_edgeFinset hG]

/-- Every graph on `L ⊕ R` has at most `Fintype.card L * Fintype.card R` bipartite edges. -/
theorem card_bipEdges_le_mul {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    #(bipEdges G) ≤ Fintype.card L * Fintype.card R := by
  calc #(bipEdges G) ≤ #(Finset.univ : Finset (L × R)) := Finset.card_le_univ _
    _ = Fintype.card L * Fintype.card R := by rw [Finset.card_univ, Fintype.card_prod]

/-- Right neighborhood of `x : L` in `G : SimpleGraph (L ⊕ R)`. -/
noncomputable def rightNeighbors {L R : Type*} [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) : Finset R := by
  classical exact Finset.univ.filter fun y ↦ G.Adj (.inl x) (.inr y)

/-- Definitional unfolding of `rightNeighbors`. -/
lemma rightNeighbors_def {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R)) (x : L) :
    rightNeighbors G x = by
      classical exact Finset.univ.filter fun y ↦ G.Adj (.inl x) (.inr y) := rfl

/-- Membership characterization for `rightNeighbors`. -/
@[simp, grind =]
theorem mem_rightNeighbors_iff {L R : Type*} [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    y ∈ rightNeighbors G x ↔ G.Adj (.inl x) (.inr y) := by
  classical simp [rightNeighbors]

/-- Left neighborhood of `y : R` in `G : SimpleGraph (L ⊕ R)`. -/
noncomputable def leftNeighbors {L R : Type*} [Fintype L]
    (G : SimpleGraph (L ⊕ R)) (y : R) : Finset L := by
  classical exact Finset.univ.filter fun x ↦ G.Adj (.inl x) (.inr y)

/-- Definitional unfolding of `leftNeighbors`. -/
lemma leftNeighbors_def {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R)) (y : R) :
    leftNeighbors G y = by
      classical exact Finset.univ.filter fun x ↦ G.Adj (.inl x) (.inr y) := rfl

/-- Membership characterization for `leftNeighbors`. -/
@[simp, grind =]
theorem mem_leftNeighbors_iff {L R : Type*} [Fintype L]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    x ∈ leftNeighbors G y ↔ G.Adj (.inl x) (.inr y) := by
  classical simp [leftNeighbors]

/-- Right-side degree of `x : L` in `G`. -/
noncomputable def leftDeg {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R)) (x : L) : ℕ :=
  #(rightNeighbors G x)

/-- Definitional unfolding of `leftDeg`. -/
lemma leftDeg_def {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R)) (x : L) :
    leftDeg G x = #(rightNeighbors G x) := rfl

/-- Left-side degree of `y : R` in `G`. -/
noncomputable def rightDeg {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R)) (y : R) : ℕ :=
  #(leftNeighbors G y)

/-- Definitional unfolding of `rightDeg`. -/
lemma rightDeg_def {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R)) (y : R) :
    rightDeg G y = #(leftNeighbors G y) := rfl

/-- For `G ≤ completeBipartiteGraph L R`, `leftDeg G x` equals `G.degree (.inl x)`. -/
theorem leftDeg_eq_degree {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph L R) (x : L) : leftDeg G x = G.degree (.inl x) := by
  rw [leftDeg_def, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ .inr y)
    (fun y hy ↦ (G.mem_neighborFinset _ _).mpr ((mem_rightNeighbors_iff G x y).mp hy))
    (fun _ _ _ _ h ↦ Sum.inr.inj h) ?_
  intro v hv; rw [SimpleGraph.mem_neighborFinset] at hv; have hc := hG hv
  cases v with
  | inl x' => simp [completeBipartiteGraph_adj] at hc
  | inr y => exact ⟨y, (mem_rightNeighbors_iff G x y).mpr hv, rfl⟩

/-- For `G ≤ completeBipartiteGraph L R`, `rightDeg G y` equals `G.degree (.inr y)`. -/
theorem rightDeg_eq_degree {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph L R) (y : R) : rightDeg G y = G.degree (.inr y) := by
  rw [rightDeg_def, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ .inl x)
    (fun x hx ↦ (G.mem_neighborFinset _ _).mpr ((mem_leftNeighbors_iff G x y).mp hx).symm)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
  intro v hv; rw [SimpleGraph.mem_neighborFinset] at hv; have hc := hG hv
  cases v with
  | inl x => exact ⟨x, (mem_leftNeighbors_iff G x y).mpr hv.symm, rfl⟩
  | inr y' => simp [completeBipartiteGraph_adj] at hc

/-- Sum of `leftDeg G x` over `x : L` equals `#(bipEdges G)`. -/
theorem sum_leftDeg_eq_card_bipEdges {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) : ∑ x : L, leftDeg G x = #(bipEdges G) := by
  classical
  have h1 : ∀ x : L, leftDeg G x = ∑ y : R, if G.Adj (.inl x) (.inr y) then 1 else 0 :=
    fun x ↦ by rw [leftDeg_def, rightNeighbors_def, Finset.card_filter]
  have h2 : #(bipEdges G) = ∑ p : L × R, if G.Adj (.inl p.1) (.inr p.2) then 1 else 0 := by
    rw [bipEdges_def, Finset.card_filter]
  simp_rw [h1, h2, Fintype.sum_prod_type]

/-- Sum of `rightDeg G y` over `y : R` equals `#(bipEdges G)`. -/
theorem sum_rightDeg_eq_card_bipEdges {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) : ∑ y : R, rightDeg G y = #(bipEdges G) := by
  classical
  have h1 : ∀ y : R, rightDeg G y = ∑ x : L, if G.Adj (.inl x) (.inr y) then 1 else 0 :=
    fun y ↦ by rw [rightDeg_def, leftNeighbors_def, Finset.card_filter]
  have h2 : #(bipEdges G) = ∑ p : L × R, if G.Adj (.inl p.1) (.inr p.2) then 1 else 0 := by
    rw [bipEdges_def, Finset.card_filter]
  rw [h2, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun y _ ↦ h1 y

/-- Upper bound `leftDeg G x ≤ Fintype.card R`. -/
theorem leftDeg_le_card {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R)) (x : L) :
    leftDeg G x ≤ Fintype.card R := by rw [leftDeg_def]; exact Finset.card_le_univ _

/-- Upper bound `rightDeg G y ≤ Fintype.card L`. -/
theorem rightDeg_le_card {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R)) (y : R) :
    rightDeg G y ≤ Fintype.card L := by rw [rightDeg_def]; exact Finset.card_le_univ _

/-- If `G.Adj (.inl x) (.inr y)`, then `0 < leftDeg G x`. -/
theorem leftDeg_pos_of_adj {L R : Type*} [Fintype R] {G : SimpleGraph (L ⊕ R)}
    {x : L} {y : R} (h : G.Adj (.inl x) (.inr y)) : 0 < leftDeg G x :=
  Finset.card_pos.mpr ⟨y, (mem_rightNeighbors_iff G x y).mpr h⟩

/-- If `G.Adj (.inl x) (.inr y)`, then `0 < rightDeg G y`. -/
theorem rightDeg_pos_of_adj {L R : Type*} [Fintype L] {G : SimpleGraph (L ⊕ R)}
    {x : L} {y : R} (h : G.Adj (.inl x) (.inr y)) : 0 < rightDeg G y :=
  Finset.card_pos.mpr ⟨x, (mem_leftNeighbors_iff G x y).mpr h⟩

/-- Bipartite edges of `G` between subsets `X : Finset L` and `Y : Finset R`. -/
noncomputable def bipEdgesBetween {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) : Finset (L × R) := by
  classical exact (X ×ˢ Y).filter fun p ↦ G.Adj (.inl p.1) (.inr p.2)

/-- Definitional unfolding of `bipEdgesBetween`. -/
lemma bipEdgesBetween_def {L R : Type*} (G : SimpleGraph (L ⊕ R)) (X : Finset L) (Y : Finset R) :
    bipEdgesBetween G X Y = by
      classical exact (X ×ˢ Y).filter fun p ↦ G.Adj (.inl p.1) (.inr p.2) := rfl

/-- Membership characterization for `bipEdgesBetween`. -/
@[simp, grind =]
theorem mem_bipEdgesBetween_iff {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) (p : L × R) :
    p ∈ bipEdgesBetween G X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj (.inl p.1) (.inr p.2) := by
  classical simp [bipEdgesBetween, and_assoc]

/-- Pair membership characterization for `bipEdgesBetween`. -/
@[grind =]
theorem mk_mem_bipEdgesBetween_iff {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) (x : L) (y : R) :
    (x, y) ∈ bipEdgesBetween G X Y ↔ x ∈ X ∧ y ∈ Y ∧ G.Adj (.inl x) (.inr y) :=
  mem_bipEdgesBetween_iff G X Y (x, y)

/-- `bipEdgesBetween G Finset.univ Finset.univ = bipEdges G`. -/
@[simp, grind =]
theorem bipEdgesBetween_univ {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    bipEdgesBetween G Finset.univ Finset.univ = bipEdges G := by ext p; simp

/-- `#(bipEdgesBetween G X Y) ≤ #X * #Y`. -/
theorem card_bipEdgesBetween_le_mul {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) : #(bipEdgesBetween G X Y) ≤ #X * #Y := by
  classical
  calc #(bipEdgesBetween G X Y) ≤ #(X ×ˢ Y) := Finset.card_le_card (Finset.filter_subset _ _)
    _ = #X * #Y := Finset.card_product X Y

/-- Counting `bipEdgesBetween G X Y` by summing left-to-right degrees into `Y`. -/
theorem card_bipEdgesBetween_eq_sum_left {L R : Type*} (G : SimpleGraph (L ⊕ R))
    [DecidableRel G.Adj] (X : Finset L) (Y : Finset R) :
    #(bipEdgesBetween G X Y) = ∑ x ∈ X, #(Y.filter fun y ↦ G.Adj (.inl x) (.inr y)) := by
  have h1 : #(bipEdgesBetween G X Y) =
      ∑ p ∈ X ×ˢ Y, if G.Adj (.inl p.1) (.inr p.2) then 1 else 0 := by
    rw [bipEdgesBetween_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
  rw [h1, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_filter]

/-- Counting `bipEdgesBetween G X Y` by summing right-to-left degrees into `X`. -/
theorem card_bipEdgesBetween_eq_sum_right {L R : Type*} (G : SimpleGraph (L ⊕ R))
    [DecidableRel G.Adj] (X : Finset L) (Y : Finset R) :
    #(bipEdgesBetween G X Y) = ∑ y ∈ Y, #(X.filter fun x ↦ G.Adj (.inl x) (.inr y)) := by
  have h1 : #(bipEdgesBetween G X Y) =
      ∑ p ∈ X ×ˢ Y, if G.Adj (.inl p.1) (.inr p.2) then 1 else 0 := by
    rw [bipEdgesBetween_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
  rw [h1, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.card_filter]

/-- Bipartite edge density `#(bipEdges G) / (|L| * |R|)` (equals `0` if either side is empty). -/
noncomputable def bipDensity {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) : ℝ :=
  (#(bipEdges G) : ℝ) / ((Fintype.card L : ℝ) * (Fintype.card R : ℝ))

/-- Definitional unfolding of `bipDensity`. -/
lemma bipDensity_def {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    bipDensity G = (#(bipEdges G) : ℝ) / ((Fintype.card L : ℝ) * (Fintype.card R : ℝ)) := rfl

/-- Nonnegativity of `bipDensity`. -/
theorem bipDensity_nonneg {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    0 ≤ bipDensity G := by rw [bipDensity_def]; positivity

/-- Upper bound `bipDensity G ≤ 1`. -/
theorem bipDensity_le_one {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    bipDensity G ≤ 1 := by
  rw [bipDensity_def]
  by_cases h0 : Fintype.card L * Fintype.card R = 0
  · have hcast : (Fintype.card L : ℝ) * (Fintype.card R : ℝ) = 0 := by exact_mod_cast h0
    rw [hcast, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
    exact_mod_cast card_bipEdges_le_mul G

/-- `bipDensity G = 0` when `L` is empty. -/
@[simp, grind =]
theorem bipDensity_eq_zero_of_isEmpty_left {L R : Type*} [Fintype L] [Fintype R]
    [IsEmpty L] (G : SimpleGraph (L ⊕ R)) : bipDensity G = 0 := by
  simp [bipDensity_def, Fintype.card_eq_zero]

/-- `bipDensity G = 0` when `R` is empty. -/
@[simp, grind =]
theorem bipDensity_eq_zero_of_isEmpty_right {L R : Type*} [Fintype L] [Fintype R]
    [IsEmpty R] (G : SimpleGraph (L ⊕ R)) : bipDensity G = 0 := by
  simp [bipDensity_def, Fintype.card_eq_zero]

/-- `bipDensity G = 0` when `bipEdges G = ∅`. -/
theorem bipDensity_eq_zero_of_bipEdges_empty {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (h : bipEdges G = ∅) : bipDensity G = 0 := by
  simp [bipDensity_def, h]

/-- Positivity characterization of `bipDensity`: `0 < bipDensity G ↔ (bipEdges G).Nonempty`. -/
@[simp, grind =]
theorem bipDensity_pos_iff {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R)) :
    0 < bipDensity G ↔ (bipEdges G).Nonempty := by
  rw [bipDensity_def]; constructor
  · intro h; by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne] at h
  · rintro ⟨⟨x, y⟩, hxy⟩
    have hL : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨x⟩
    have hR : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨y⟩
    have hE : 0 < #(bipEdges G) := Finset.card_pos.mpr ⟨(x, y), hxy⟩
    positivity

/-- Edge-count recovery formula `#(bipEdges G) = bipDensity G * |L| * |R|`. -/
theorem card_bipEdges_eq_bipDensity_mul {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) :
    (#(bipEdges G) : ℝ) = bipDensity G * (Fintype.card L : ℝ) * (Fintype.card R : ℝ) := by
  by_cases hL : Fintype.card L = 0
  · have : IsEmpty L := Fintype.card_eq_zero_iff.mp hL
    have hempty : bipEdges G = ∅ := by ext ⟨x, _⟩; exact isEmptyElim x
    simp [hempty]
  by_cases hR : Fintype.card R = 0
  · have : IsEmpty R := Fintype.card_eq_zero_iff.mp hR
    have hempty : bipEdges G = ∅ := by ext ⟨_, y⟩; exact isEmptyElim y
    simp [hempty]
  rw [bipDensity_def, mul_assoc, div_mul_cancel₀]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hL) (Nat.cast_ne_zero.mpr hR)

end BipartiteBasics

/-! ### 3. Induced Bipartite Subgraphs, Links, and Biclique Extension -/

section LinksAndBicliques

/-- Bipartite subgraph induced by `G` on vertex subsets `X : Finset L` and `Y : Finset R`. -/
def bipInduce {L R : Type*} (G : SimpleGraph (L ⊕ R)) (X : Finset L) (Y : Finset R) :
    SimpleGraph (↥X ⊕ ↥Y) where
  Adj
    | .inl x, .inr y => G.Adj (.inl x.1) (.inr y.1)
    | .inr y, .inl x => G.Adj (.inl x.1) (.inr y.1)
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Adjacency between left and right parts in `bipInduce G X Y`. -/
@[simp, grind =]
theorem bipInduce_adj_inl_inr {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) (x : ↥X) (y : ↥Y) :
    (bipInduce G X Y).Adj (.inl x) (.inr y) ↔ G.Adj (.inl x.1) (.inr y.1) := Iff.rfl

/-- Adjacency between right and left parts in `bipInduce G X Y`. -/
@[simp, grind =]
theorem bipInduce_adj_inr_inl {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) (y : ↥Y) (x : ↥X) :
    (bipInduce G X Y).Adj (.inr y) (.inl x) ↔ G.Adj (.inl x.1) (.inr y.1) := Iff.rfl

/-- No left-left edges exist in `bipInduce G X Y`. -/
@[simp]
theorem bipInduce_adj_inl_inl {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) (x x' : ↥X) :
    ¬ (bipInduce G X Y).Adj (.inl x) (.inl x') := not_false

/-- No right-right edges exist in `bipInduce G X Y`. -/
@[simp]
theorem bipInduce_adj_inr_inr {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) (y y' : ↥Y) :
    ¬ (bipInduce G X Y).Adj (.inr y) (.inr y') := not_false

/-- `bipInduce G X Y` is a subgraph of `completeBipartiteGraph ↥X ↥Y`. -/
theorem bipInduce_le_completeBipartiteGraph {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) :
    bipInduce G X Y ≤ completeBipartiteGraph ↥X ↥Y := by
  rintro (x | y) (x' | y') h <;> simp [completeBipartiteGraph_adj] at h ⊢

/-- Edge count of `bipInduce G X Y` equals `#(bipEdgesBetween G X Y)`. -/
theorem card_bipEdges_bipInduce {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) : #(bipEdges (bipInduce G X Y)) = #(bipEdgesBetween G X Y) := by
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp; rw [mem_bipEdges_iff, bipInduce_adj_inl_inr] at hp
    exact (mk_mem_bipEdgesBetween_iff G X Y p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2, hp⟩
  · intro _ _ _ _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy, hadj⟩ := (mk_mem_bipEdgesBetween_iff G X Y x y).mp hxy
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), (mk_mem_bipEdges_iff _ _ _).mpr hadj, rfl⟩

/-- Bipartite density of `bipInduce G X Y`. -/
theorem bipDensity_bipInduce {L R : Type*} (G : SimpleGraph (L ⊕ R))
    (X : Finset L) (Y : Finset R) :
    bipDensity (bipInduce G X Y) = (#(bipEdgesBetween G X Y) : ℝ) / ((#X : ℝ) * (#Y : ℝ)) := by
  rw [bipDensity_def, card_bipEdges_bipInduce, Fintype.card_coe, Fintype.card_coe]

/-- Full link `G[N_G(y), N_G(x)]` of a pair `(x, y) : L × R`. -/
noncomputable def fullLink {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    SimpleGraph (↥(leftNeighbors G y) ⊕ ↥(rightNeighbors G x)) :=
  bipInduce G (leftNeighbors G y) (rightNeighbors G x)

/-- Definitional unfolding of `fullLink`. -/
lemma fullLink_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    fullLink G x y = bipInduce G (leftNeighbors G y) (rightNeighbors G x) := rfl

/-- `fullLink G x y` is a subgraph of the complete bipartite graph on its parts. -/
theorem fullLink_le_completeBipartiteGraph {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    fullLink G x y ≤ completeBipartiteGraph ↥(leftNeighbors G y) ↥(rightNeighbors G x) :=
  bipInduce_le_completeBipartiteGraph G (leftNeighbors G y) (rightNeighbors G x)

/-- Bipartite edge density `q_{xy}` of the full link `fullLink G x y`. -/
noncomputable def fullLinkDensity {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : ℝ := bipDensity (fullLink G x y)

/-- Definitional unfolding of `fullLinkDensity`. -/
lemma fullLinkDensity_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    fullLinkDensity G x y = bipDensity (fullLink G x y) := rfl

/-- Explicit formula for `fullLinkDensity G x y`. -/
theorem fullLinkDensity_eq {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    fullLinkDensity G x y =
      (#(bipEdgesBetween G (leftNeighbors G y) (rightNeighbors G x)) : ℝ) /
        ((rightDeg G y : ℝ) * (leftDeg G x : ℝ)) := by
  rw [fullLinkDensity_def, fullLink_def, bipDensity_bipInduce, rightDeg_def, leftDeg_def]

/-- Nonnegativity of `fullLinkDensity`. -/
theorem fullLinkDensity_nonneg {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : 0 ≤ fullLinkDensity G x y :=
  bipDensity_nonneg (fullLink G x y)

/-- Upper bound `fullLinkDensity G x y ≤ 1`. -/
theorem fullLinkDensity_le_one {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : fullLinkDensity G x y ≤ 1 :=
  bipDensity_le_one (fullLink G x y)

/-- If `G.Adj (.inl x) (.inr y)`, then `0 < fullLinkDensity G x y`. -/
theorem fullLinkDensity_pos_of_adj {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} {x : L} {y : R} (h : G.Adj (.inl x) (.inr y)) :
    0 < fullLinkDensity G x y := by
  rw [fullLinkDensity_def, bipDensity_pos_iff]
  exact ⟨(⟨x, (mem_leftNeighbors_iff G x y).mpr h⟩,
    ⟨y, (mem_rightNeighbors_iff G x y).mpr h⟩), (mk_mem_bipEdges_iff _ _ _).mpr h⟩

/-- Residual left candidate set `N_G(y) \ {x}`. -/
noncomputable def residualLeft {L R : Type*} [Fintype L]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : Finset L := by
  classical exact (leftNeighbors G y).erase x

/-- Definitional unfolding of `residualLeft`. -/
lemma residualLeft_def {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    residualLeft G x y = by classical exact (leftNeighbors G y).erase x := rfl

/-- Membership characterization for `residualLeft`. -/
@[simp, grind =]
theorem mem_residualLeft_iff {L R : Type*} [Fintype L]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) (x' : L) :
    x' ∈ residualLeft G x y ↔ x' ≠ x ∧ G.Adj (.inl x') (.inr y) := by
  classical simp [residualLeft]

/-- Residual right candidate set `N_G(x) \ {y}`. -/
noncomputable def residualRight {L R : Type*} [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : Finset R := by
  classical exact (rightNeighbors G x).erase y

/-- Definitional unfolding of `residualRight`. -/
lemma residualRight_def {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    residualRight G x y = by classical exact (rightNeighbors G x).erase y := rfl

/-- Membership characterization for `residualRight`. -/
@[simp, grind =]
theorem mem_residualRight_iff {L R : Type*} [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) (y' : R) :
    y' ∈ residualRight G x y ↔ y' ≠ y ∧ G.Adj (.inl x) (.inr y') := by
  classical simp [residualRight]

/-- Cardinality of `residualLeft G x y` when `G.Adj (.inl x) (.inr y)`. -/
theorem card_residualLeft_of_adj {L R : Type*} [Fintype L] {G : SimpleGraph (L ⊕ R)}
    {x : L} {y : R} (h : G.Adj (.inl x) (.inr y)) :
    #(residualLeft G x y) = rightDeg G y - 1 := by
  classical
  rw [residualLeft_def, rightDeg_def]
  exact Finset.card_erase_of_mem ((mem_leftNeighbors_iff G x y).mpr h)

/-- Cardinality of `residualRight G x y` when `G.Adj (.inl x) (.inr y)`. -/
theorem card_residualRight_of_adj {L R : Type*} [Fintype R] {G : SimpleGraph (L ⊕ R)}
    {x : L} {y : R} (h : G.Adj (.inl x) (.inr y)) :
    #(residualRight G x y) = leftDeg G x - 1 := by
  classical
  rw [residualRight_def, leftDeg_def]
  exact Finset.card_erase_of_mem ((mem_rightNeighbors_iff G x y).mpr h)

/-- Residual link `G'_{xy} = G[N_G(y) \ {x}, N_G(x) \ {y}]`. -/
noncomputable def residualLink {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    SimpleGraph (↥(residualLeft G x y) ⊕ ↥(residualRight G x y)) :=
  bipInduce G (residualLeft G x y) (residualRight G x y)

/-- Definitional unfolding of `residualLink`. -/
lemma residualLink_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    residualLink G x y = bipInduce G (residualLeft G x y) (residualRight G x y) := rfl

/-- `residualLink G x y` is a subgraph of the complete bipartite graph on its parts. -/
theorem residualLink_le_completeBipartiteGraph {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    residualLink G x y ≤ completeBipartiteGraph ↥(residualLeft G x y) ↥(residualRight G x y) :=
  bipInduce_le_completeBipartiteGraph G (residualLeft G x y) (residualRight G x y)

/-- Bipartite edge density of the residual link `residualLink G x y`. -/
noncomputable def residualLinkDensity {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : ℝ := bipDensity (residualLink G x y)

/-- Definitional unfolding of `residualLinkDensity`. -/
lemma residualLinkDensity_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    residualLinkDensity G x y = bipDensity (residualLink G x y) := rfl

/-- Explicit formula for `residualLinkDensity G x y`. -/
theorem residualLinkDensity_eq {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    residualLinkDensity G x y =
      (#(bipEdgesBetween G (residualLeft G x y) (residualRight G x y)) : ℝ) /
        ((#(residualLeft G x y) : ℝ) * (#(residualRight G x y) : ℝ)) := by
  rw [residualLinkDensity_def, residualLink_def, bipDensity_bipInduce]

/-- Nonnegativity of `residualLinkDensity`. -/
theorem residualLinkDensity_nonneg {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : 0 ≤ residualLinkDensity G x y :=
  bipDensity_nonneg (residualLink G x y)

/-- Upper bound `residualLinkDensity G x y ≤ 1`. -/
theorem residualLinkDensity_le_one {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) : residualLinkDensity G x y ≤ 1 :=
  bipDensity_le_one (residualLink G x y)

/-- Sufficient finset condition for `completeBipartiteGraph (Fin s) (Fin t) ⊑ G` on any graph
`G : SimpleGraph (L ⊕ R)`. -/
theorem completeBipartiteGraph_isContained_of_finsets {L R : Type*} (G : SimpleGraph (L ⊕ R))
    {s t : ℕ} (S : Finset L) (T : Finset R) (hS : #S = s) (hT : #T = t)
    (hcomp : ∀ x ∈ S, ∀ y ∈ T, G.Adj (.inl x) (.inr y)) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G := by
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
  refine ⟨S.map ⟨.inl, Sum.inl_injective⟩, T.map ⟨.inr, Sum.inr_injective⟩,
    by simpa using hS, by simpa using hT, fun u hu v hv ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_map] at hu hv
  rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩; exact hcomp x hx y hy

/-- Swapped finset sufficient condition for `completeBipartiteGraph (Fin s) (Fin t) ⊑ G`. -/
theorem completeBipartiteGraph_isContained_of_finsets_swap {L R : Type*}
    (G : SimpleGraph (L ⊕ R)) {s t : ℕ} (S : Finset L) (T : Finset R)
    (hS : #S = t) (hT : #T = s) (hcomp : ∀ x ∈ S, ∀ y ∈ T, G.Adj (.inl x) (.inr y)) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G :=
  (SimpleGraph.completeBipartiteGraphSwapIso (Fin s) (Fin t)).isContained.trans
    (completeBipartiteGraph_isContained_of_finsets G S T hS hT hcomp)

private lemma exists_inl_inr_of_isCompleteBetween {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (hG : G ≤ completeBipartiteGraph L R) {A B : Finset (L ⊕ R)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hcomp : G.IsCompleteBetween A B) :
    ((∀ u ∈ A, ∃ x : L, u = .inl x) ∧ (∀ v ∈ B, ∃ y : R, v = .inr y)) ∨
      ((∀ u ∈ A, ∃ y : R, u = .inr y) ∧ (∀ v ∈ B, ∃ x : L, v = .inl x)) := by
  obtain ⟨u₀, hu₀⟩ := hA; obtain ⟨v₀, hv₀⟩ := hB
  cases hu₀' : u₀ with
  | inl x₀ =>
    left
    have hB_inr : ∀ v ∈ B, ∃ y : R, v = .inr y := fun v hv ↦ by
      have hadj := hG (hcomp hu₀ hv); rw [hu₀'] at hadj
      cases v with
      | inl x => simp [completeBipartiteGraph_adj] at hadj
      | inr y => exact ⟨y, rfl⟩
    obtain ⟨y₀, hy₀⟩ := hB_inr v₀ hv₀
    refine ⟨fun u hu ↦ ?_, hB_inr⟩
    have hadj := hG (hcomp hu hv₀); rw [hy₀] at hadj
    cases u with
    | inl x => exact ⟨x, rfl⟩
    | inr y => simp [completeBipartiteGraph_adj] at hadj
  | inr y₀ =>
    right
    have hB_inl : ∀ v ∈ B, ∃ x : L, v = .inl x := fun v hv ↦ by
      have hadj := hG (hcomp hu₀ hv); rw [hu₀'] at hadj
      cases v with
      | inl x => exact ⟨x, rfl⟩
      | inr y => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨x₀, hx₀⟩ := hB_inl v₀ hv₀
    refine ⟨fun u hu ↦ ?_, hB_inl⟩
    have hadj := hG (hcomp hu hv₀); rw [hx₀] at hadj
    cases u with
    | inl x => simp [completeBipartiteGraph_adj] at hadj
    | inr y => exact ⟨y, rfl⟩

private lemma card_toLeft_eq_of_forall {L R : Type*} (A : Finset (L ⊕ R))
    (hA : ∀ u ∈ A, ∃ x : L, u = .inl x) : #A.toLeft = #A :=
  Finset.card_bij (fun x _ ↦ .inl x) (fun _ hx ↦ Finset.mem_toLeft.mp hx)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) fun u hu ↦
      let ⟨x, hx⟩ := hA u hu; ⟨x, Finset.mem_toLeft.mpr (hx ▸ hu), hx.symm⟩

private lemma card_toRight_eq_of_forall {L R : Type*} (B : Finset (L ⊕ R))
    (hB : ∀ v ∈ B, ∃ y : R, v = .inr y) : #B.toRight = #B :=
  Finset.card_bij (fun y _ ↦ .inr y) (fun _ hy ↦ Finset.mem_toRight.mp hy)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) fun v hv ↦
      let ⟨y, hy⟩ := hB v hv; ⟨y, Finset.mem_toRight.mpr (hy ▸ hv), hy.symm⟩

/-- Characterization of `completeBipartiteGraph (Fin s) (Fin t) ⊑ G` for `1 ≤ s`, `1 ≤ t` and a
bipartite subgraph `G ≤ completeBipartiteGraph L R`. -/
theorem completeBipartiteGraph_isContained_iff_of_le {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (hG : G ≤ completeBipartiteGraph L R) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G ↔
      (∃ (S : Finset L) (T : Finset R), #S = s ∧ #T = t ∧
          ∀ x ∈ S, ∀ y ∈ T, G.Adj (.inl x) (.inr y)) ∨
        (∃ (S : Finset L) (T : Finset R), #S = t ∧ #T = s ∧
          ∀ x ∈ S, ∀ y ∈ T, G.Adj (.inl x) (.inr y)) := by
  classical constructor
  · intro hcont
    rw [SimpleGraph.completeBipartiteGraph_isContained_iff] at hcont
    rcases hcont with ⟨A, B, hAcard, hBcard, hcomp⟩
    simp only [Fintype.card_fin] at hAcard hBcard
    rcases exists_inl_inr_of_isCompleteBetween hG (Finset.card_pos.mp (hAcard.symm ▸ hs))
      (Finset.card_pos.mp (hBcard.symm ▸ ht)) hcomp with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inl ⟨A.toLeft, B.toRight, (card_toLeft_eq_of_forall A hA).trans hAcard,
        (card_toRight_eq_of_forall B hB).trans hBcard,
        fun _ hx _ hy ↦ hcomp (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp hy)⟩
    · exact Or.inr ⟨B.toLeft, A.toRight, (card_toLeft_eq_of_forall B hB).trans hBcard,
        (card_toRight_eq_of_forall A hA).trans hAcard,
        fun _ hx _ hy ↦ (hcomp (Finset.mem_toRight.mp hy) (Finset.mem_toLeft.mp hx)).symm⟩
  · rintro (⟨S, T, hS, hT, hcomp⟩ | ⟨S, T, hS, hT, hcomp⟩)
    · exact completeBipartiteGraph_isContained_of_finsets G S T hS hT hcomp
    · exact completeBipartiteGraph_isContained_of_finsets_swap G S T hS hT hcomp

/-- Diagonal specialization of `completeBipartiteGraph_isContained_iff_of_le` for `1 ≤ k`. -/
theorem completeBipartiteGraph_diag_isContained_iff_of_le {L R : Type*}
    {G : SimpleGraph (L ⊕ R)} (hG : G ≤ completeBipartiteGraph L R) {k : ℕ} (hk : 1 ≤ k) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ G ↔
      ∃ (S : Finset L) (T : Finset R), #S = k ∧ #T = k ∧
        ∀ x ∈ S, ∀ y ∈ T, G.Adj (.inl x) (.inr y) := by
  rw [completeBipartiteGraph_isContained_iff_of_le hG hk hk, or_self]

/-- A single edge `G.Adj (.inl x) (.inr y)` witnesses `K_{1, 1} ⊑ G`. -/
theorem isContained_completeBipartiteGraph_one_one_of_adj {L R : Type*}
    {G : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : G.Adj (.inl x) (.inr y)) :
    completeBipartiteGraph (Fin 1) (Fin 1) ⊑ G := by
  refine completeBipartiteGraph_isContained_of_finsets G {x} {y}
    (Finset.card_singleton x) (Finset.card_singleton y) ?_
  intro a ha b hb; rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact hxy

/-- Residual biclique extension: if `G.Adj (.inl x) (.inr y)` and `K_{k, k} ⊑ residualLink G x y`,
then `K_{k + 1, k + 1} ⊑ G`. -/
theorem isContained_completeBipartiteGraph_succ_of_residualLink {L R : Type*} [Fintype L]
    [Fintype R] {G : SimpleGraph (L ⊕ R)} {k : ℕ} {x : L} {y : R}
    (hxy : G.Adj (.inl x) (.inr y))
    (hres : completeBipartiteGraph (Fin k) (Fin k) ⊑ residualLink G x y) :
    completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)) ⊑ G := by
  classical
  cases k with
  | zero => exact isContained_completeBipartiteGraph_one_one_of_adj hxy
  | succ m =>
    obtain ⟨S', T', hS', hT', hcomp'⟩ :=
      (completeBipartiteGraph_diag_isContained_iff_of_le
        (residualLink_le_completeBipartiteGraph G x y) (Nat.succ_pos m)).mp hres
    let S₀ : Finset L := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    let T₀ : Finset R := T'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hxS₀ : x ∉ S₀ := fun hx ↦ by
      obtain ⟨⟨a, ha⟩, _, hax⟩ := Finset.mem_map.mp hx
      exact ((mem_residualLeft_iff G x y a).mp ha).1 hax
    have hyT₀ : y ∉ T₀ := fun hy ↦ by
      obtain ⟨⟨b, hb⟩, _, hby⟩ := Finset.mem_map.mp hy
      exact ((mem_residualRight_iff G x y b).mp hb).1 hby
    refine completeBipartiteGraph_isContained_of_finsets G (insert x S₀) (insert y T₀)
      (by rw [Finset.card_insert_of_notMem hxS₀, Finset.card_map, hS'])
      (by rw [Finset.card_insert_of_notMem hyT₀, Finset.card_map, hT']) ?_
    intro a ha b hb; rw [Finset.mem_insert] at ha hb
    rcases ha with hax | ha <;> rcases hb with hby | hb
    · rw [hax, hby]; exact hxy
    · obtain ⟨⟨b', hb'⟩, _, rfl⟩ := Finset.mem_map.mp hb
      rw [hax]; exact ((mem_residualRight_iff G x y b').mp hb').2
    · obtain ⟨⟨a', ha'⟩, _, rfl⟩ := Finset.mem_map.mp ha
      rw [hby]; exact ((mem_residualLeft_iff G x y a').mp ha').2
    · obtain ⟨⟨a', ha'⟩, haS', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨⟨b', hb'⟩, hbT', rfl⟩ := Finset.mem_map.mp hb
      exact hcomp' ⟨a', ha'⟩ haS' ⟨b', hb'⟩ hbT'

/-- Residual biclique extension in predecessor form for `1 ≤ k`. -/
theorem isContained_completeBipartiteGraph_of_residualLink {L R : Type*} [Fintype L]
    [Fintype R] {G : SimpleGraph (L ⊕ R)} {k : ℕ} (hk : 1 ≤ k) {x : L} {y : R}
    (hxy : G.Adj (.inl x) (.inr y))
    (hres : completeBipartiteGraph (Fin (k - 1)) (Fin (k - 1)) ⊑ residualLink G x y) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ G := by
  rw [← Nat.sub_add_cancel hk]
  exact isContained_completeBipartiteGraph_succ_of_residualLink hxy hres

end LinksAndBicliques

/-! ### 4. Potentials, Edge Expectation, Thresholds, and Bipartite Ramsey Numbers -/

section PotentialsAndRamsey

/-- Uncorrected potential `B_k(G) = H(|L|, |R|) * ρ^k`. -/
noncomputable def uncorrectedPotential {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) : ℝ :=
  harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity G) ^ k

/-- Definitional unfolding of `uncorrectedPotential`. -/
lemma uncorrectedPotential_def {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) :
    uncorrectedPotential k G =
      harmonicMean (Fintype.card L) (Fintype.card R) * (bipDensity G) ^ k := rfl

/-- Nonnegativity of `uncorrectedPotential`. -/
theorem uncorrectedPotential_nonneg {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) : 0 ≤ uncorrectedPotential k G :=
  mul_nonneg (harmonicMean_nonneg _ _) (pow_nonneg (bipDensity_nonneg G) k)

/-- `uncorrectedPotential k G = 0` when `L` is empty. -/
@[simp, grind =]
theorem uncorrectedPotential_eq_zero_of_isEmpty_left {L R : Type*} [Fintype L] [Fintype R]
    [IsEmpty L] (k : ℕ) (G : SimpleGraph (L ⊕ R)) : uncorrectedPotential k G = 0 := by
  simp [uncorrectedPotential_def, Fintype.card_eq_zero]

/-- `uncorrectedPotential k G = 0` when `R` is empty. -/
@[simp, grind =]
theorem uncorrectedPotential_eq_zero_of_isEmpty_right {L R : Type*} [Fintype L] [Fintype R]
    [IsEmpty R] (k : ℕ) (G : SimpleGraph (L ⊕ R)) : uncorrectedPotential k G = 0 := by
  simp [uncorrectedPotential_def, Fintype.card_eq_zero]

/-- `uncorrectedPotential k G = 0` when `1 ≤ k` and `bipEdges G = ∅`. -/
theorem uncorrectedPotential_eq_zero_of_bipEdges_empty {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} (hk : 1 ≤ k) {G : SimpleGraph (L ⊕ R)} (h : bipEdges G = ∅) :
    uncorrectedPotential k G = 0 := by
  rw [uncorrectedPotential_def, bipDensity_eq_zero_of_bipEdges_empty h,
    zero_pow (Nat.ne_of_gt hk), mul_zero]

/-- Density weight factor `[ρ (1 - ρ)]^20`. -/
def densityWeight (ρ : ℝ) : ℝ := (ρ * (1 - ρ)) ^ 20

/-- Definitional unfolding of `densityWeight`. -/
lemma densityWeight_def (ρ : ℝ) : densityWeight ρ = (ρ * (1 - ρ)) ^ 20 := rfl

/-- Nonnegativity of `densityWeight` for every real `ρ`. -/
theorem densityWeight_nonneg (ρ : ℝ) : 0 ≤ densityWeight ρ := by
  rw [densityWeight_def, show (ρ * (1 - ρ)) ^ 20 = ((ρ * (1 - ρ)) ^ 2) ^ 10 by ring]; positivity

/-- `densityWeight 0 = 0`. -/
@[simp, grind =]
theorem densityWeight_zero : densityWeight 0 = 0 := by simp [densityWeight_def]

/-- `densityWeight 1 = 0`. -/
@[simp, grind =]
theorem densityWeight_one : densityWeight 1 = 0 := by simp [densityWeight_def]

/-- Corrected potential `\mathcal{P}_k(G) = H(|L|, |R|) * ρ^{k + 20} * (1 - ρ)^{20}`. -/
noncomputable def potential {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) : ℝ :=
  uncorrectedPotential k G * densityWeight (bipDensity G)

/-- Definitional unfolding of `potential`. -/
lemma potential_def {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) :
    potential k G = uncorrectedPotential k G * densityWeight (bipDensity G) := rfl

/-- Expanded product form of `potential`. -/
theorem potential_eq {L R : Type*} [Fintype L] [Fintype R] (k : ℕ) (G : SimpleGraph (L ⊕ R)) :
    potential k G =
      harmonicMean (Fintype.card L) (Fintype.card R) *
        (bipDensity G) ^ (k + 20) * (1 - bipDensity G) ^ 20 := by
  rw [potential_def, uncorrectedPotential_def, densityWeight_def, pow_add]; ring

/-- Nonnegativity of `potential`. -/
theorem potential_nonneg {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) : 0 ≤ potential k G :=
  mul_nonneg (uncorrectedPotential_nonneg k G) (densityWeight_nonneg _)

/-- `potential k G = 0` when `L` is empty. -/
@[simp, grind =]
theorem potential_eq_zero_of_isEmpty_left {L R : Type*} [Fintype L] [Fintype R]
    [IsEmpty L] (k : ℕ) (G : SimpleGraph (L ⊕ R)) : potential k G = 0 := by simp [potential_def]

/-- `potential k G = 0` when `R` is empty. -/
@[simp, grind =]
theorem potential_eq_zero_of_isEmpty_right {L R : Type*} [Fintype L] [Fintype R]
    [IsEmpty R] (k : ℕ) (G : SimpleGraph (L ⊕ R)) : potential k G = 0 := by simp [potential_def]

/-- `potential k G = 0` whenever `G` has no bipartite edges. -/
theorem potential_eq_zero_of_bipEdges_empty {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) {G : SimpleGraph (L ⊕ R)} (h : bipEdges G = ∅) : potential k G = 0 := by
  rw [potential_def, bipDensity_eq_zero_of_bipEdges_empty h, densityWeight_zero, mul_zero]

/-- `potential k G = 0` when `bipDensity G = 1`. -/
theorem potential_eq_zero_of_bipDensity_eq_one {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) {G : SimpleGraph (L ⊕ R)} (h : bipDensity G = 1) : potential k G = 0 := by
  rw [potential_def, h, densityWeight_one, mul_zero]

/-- Positive potential forces at least one bipartite edge. -/
theorem bipEdges_nonempty_of_potential_pos {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} {G : SimpleGraph (L ⊕ R)} (h : 0 < potential k G) : (bipEdges G).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [potential_eq_zero_of_bipEdges_empty k hne] at h; exact lt_irrefl 0 h

/-- Uniform edge expectation `(∑_{(x,y) ∈ E} W x y) / |E|` over the bipartite edges of `G`. -/
noncomputable def edgeExpectation {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (W : L → R → ℝ) : ℝ :=
  (∑ p ∈ bipEdges G, W p.1 p.2) / (#(bipEdges G) : ℝ)

/-- Definitional unfolding of `edgeExpectation`. -/
lemma edgeExpectation_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (W : L → R → ℝ) :
    edgeExpectation G W = (∑ p ∈ bipEdges G, W p.1 p.2) / (#(bipEdges G) : ℝ) := rfl

/-- Expectation of a constant weight equals the constant when `bipEdges G` is nonempty. -/
theorem edgeExpectation_const {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hG : (bipEdges G).Nonempty) (c : ℝ) :
    edgeExpectation G (fun _ _ ↦ c) = c := by
  rw [edgeExpectation_def, Finset.sum_const, nsmul_eq_mul]
  have hpos : (#(bipEdges G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hG).ne'
  field_simp

/-- Additivity of `edgeExpectation`. -/
theorem edgeExpectation_add {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (W₁ W₂ : L → R → ℝ) :
    edgeExpectation G (fun x y ↦ W₁ x y + W₂ x y) =
      edgeExpectation G W₁ + edgeExpectation G W₂ := by
  simp [edgeExpectation_def, Finset.sum_add_distrib, add_div]

/-- Subtracting two weights commutes with `edgeExpectation`. -/
theorem edgeExpectation_sub {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (W₁ W₂ : L → R → ℝ) :
    edgeExpectation G (fun x y ↦ W₁ x y - W₂ x y) =
      edgeExpectation G W₁ - edgeExpectation G W₂ := by
  simp [edgeExpectation_def, Finset.sum_sub_distrib, sub_div]

/-- Constant scaling commutes with `edgeExpectation`. -/
theorem edgeExpectation_mul_const {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (c : ℝ) (W : L → R → ℝ) :
    edgeExpectation G (fun x y ↦ c * W x y) = c * edgeExpectation G W := by
  rw [edgeExpectation_def, edgeExpectation_def, ← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of `edgeExpectation` under pointwise inequality on `bipEdges G`. -/
theorem edgeExpectation_mono {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} {W₁ W₂ : L → R → ℝ}
    (h : ∀ p ∈ bipEdges G, W₁ p.1 p.2 ≤ W₂ p.1 p.2) :
    edgeExpectation G W₁ ≤ edgeExpectation G W₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

/-- If `c < edgeExpectation G W` on a nonempty edge set, some edge satisfies `c < W p.1 p.2`. -/
theorem exists_mem_bipEdges_gt_of_lt_edgeExpectation {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hG : (bipEdges G).Nonempty) {W : L → R → ℝ} {c : ℝ}
    (hc : c < edgeExpectation G W) : ∃ p ∈ bipEdges G, c < W p.1 p.2 := by
  by_contra! hle
  have hmono := edgeExpectation_mono (G := G) (W₁ := W) (W₂ := fun _ _ ↦ c) hle
  rw [edgeExpectation_const hG c] at hmono; exact lt_irrefl c (hc.trans_le hmono)

/-- If `c ≤ edgeExpectation G W` on a nonempty edge set, some edge satisfies `c ≤ W p.1 p.2`. -/
theorem exists_mem_bipEdges_ge_of_le_edgeExpectation {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hG : (bipEdges G).Nonempty) {W : L → R → ℝ} {c : ℝ}
    (hc : c ≤ edgeExpectation G W) : ∃ p ∈ bipEdges G, c ≤ W p.1 p.2 := by
  by_contra! hlt
  have hsum : ∑ p ∈ bipEdges G, W p.1 p.2 < ∑ _p ∈ bipEdges G, c :=
    Finset.sum_lt_sum (fun p hp ↦ (hlt p hp).le) (let ⟨p, hp⟩ := hG; ⟨p, hp, hlt p hp⟩)
  have hdiv := div_lt_div_of_pos_right hsum
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hG) : (0 : ℝ) < (#(bipEdges G) : ℝ))
  change edgeExpectation G W < edgeExpectation G (fun _ _ ↦ c) at hdiv
  rw [edgeExpectation_const hG c] at hdiv; exact lt_irrefl c (hc.trans_lt hdiv)

/-- Base constant `A = 2^40` for the inductive potential threshold. -/
def potentialBase : ℝ := (2 : ℝ) ^ 40

/-- Definitional unfolding of `potentialBase`. -/
lemma potentialBase_def : potentialBase = (2 : ℝ) ^ 40 := rfl

/-- Positivity of `potentialBase`. -/
theorem potentialBase_pos : 0 < potentialBase := by rw [potentialBase_def]; positivity

/-- Inductive potential threshold `F_k = A * exp(∑_{j=2}^k 1 / j^2)`. -/
noncomputable def potentialThreshold (k : ℕ) : ℝ :=
  potentialBase * Real.exp (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2))

/-- Definitional unfolding of `potentialThreshold`. -/
lemma potentialThreshold_def (k : ℕ) :
    potentialThreshold k =
      potentialBase * Real.exp (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2)) := rfl

/-- `potentialThreshold 0 = potentialBase`. -/
@[simp, grind =]
theorem potentialThreshold_zero : potentialThreshold 0 = potentialBase := by
  simp [potentialThreshold_def]

/-- `potentialThreshold 1 = potentialBase`. -/
@[simp, grind =]
theorem potentialThreshold_one : potentialThreshold 1 = potentialBase := by
  simp [potentialThreshold_def]

/-- Recurrence `F_k = F_{k - 1} * exp(1 / k^2)` for `2 ≤ k`. -/
theorem potentialThreshold_succ {k : ℕ} (hk : 2 ≤ k) :
    potentialThreshold k = potentialThreshold (k - 1) * Real.exp (1 / (k : ℝ) ^ 2) := by
  rw [potentialThreshold_def, potentialThreshold_def]
  have hkIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hkNot : k ∉ Finset.Icc 2 (k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hkIcc, Finset.sum_insert hkNot, add_comm, Real.exp_add, mul_assoc]

/-- Forward recurrence `F_{k + 1} = F_k * exp(1 / (k + 1)^2)` for `1 ≤ k`. -/
theorem potentialThreshold_add_one {k : ℕ} (hk : 1 ≤ k) :
    potentialThreshold (k + 1) =
      potentialThreshold k * Real.exp (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  simpa using potentialThreshold_succ (Nat.succ_le_succ hk)

/-- Lower bound `potentialBase ≤ potentialThreshold k`. -/
theorem potentialBase_le_potentialThreshold (k : ℕ) : potentialBase ≤ potentialThreshold k := by
  rw [potentialThreshold_def]
  exact le_mul_of_one_le_right potentialBase_pos.le
    (Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- Positivity of `potentialThreshold k`. -/
theorem potentialThreshold_pos (k : ℕ) : 0 < potentialThreshold k :=
  potentialBase_pos.trans_le (potentialBase_le_potentialThreshold k)

/-- Monotonicity of `potentialThreshold` in `k`. -/
theorem potentialThreshold_mono : Monotone potentialThreshold := fun _ _ hab ↦ by
  rw [potentialThreshold_def, potentialThreshold_def]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hab) fun _ _ _ ↦ by positivity)) potentialBase_pos.le

/-- Bipartite Ramsey number `b(s, t)`: the least `N` such that every `2`-edge-coloring of
`K_{N, N}` contains a monochromatic copy of `K_{s, t}`, with the part of size `s` lying in
either class of `K_{N, N}`. -/
noncomputable def bipartiteRamseyNumber (s t : ℕ) : ℕ :=
  sInf {N : ℕ |
    (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t))}

/-- Definitional unfolding of `bipartiteRamseyNumber`. -/
lemma bipartiteRamseyNumber_def (s t : ℕ) :
    bipartiteRamseyNumber s t =
      sInf {N : ℕ |
        (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
          (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t))} :=
  rfl

private lemma completeBipartiteGraph_isContained_of_le {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N) :
    completeBipartiteGraph (Fin m) (Fin n) ⊑ completeBipartiteGraph (Fin M) (Fin N) := by
  let f : Fin m ⊕ Fin n → Fin M ⊕ Fin N := Sum.map (Fin.castLE hm) (Fin.castLE hn)
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, ?_⟩⟩
  · cases u <;> cases v <;> simp [f, completeBipartiteGraph_adj] at huv ⊢
  · rintro (a | b) (a' | b') h
    · dsimp [f] at h; exact congrArg Sum.inl (Fin.castLE_injective hm (Sum.inl.inj h))
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · dsimp [f] at h; exact congrArg Sum.inr (Fin.castLE_injective hn (Sum.inr.inj h))

/-- Monotonicity of `IsEdgeRamsey₂` on `completeBipartiteGraph (Fin N) (Fin N)` in `N`. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_mono {M N : ℕ} (hMN : M ≤ N)
    {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h : (completeBipartiteGraph (Fin M) (Fin M)).IsEdgeRamsey₂ H₀ H₁) :
    (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂ H₀ H₁ :=
  (completeBipartiteGraph_isContained_of_le hMN hMN).isEdgeRamsey₂ h

private lemma exists_completeBipartiteGraph_isEdgeRamsey₂ (s t : ℕ) :
    ∃ N : ℕ, (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t)) := by
  by_cases hs : s = 0
  · subst hs; refine ⟨t, SimpleGraph.isEdgeRamsey₂_iff.mpr fun _ ↦ Or.inl ?_⟩
    have hbot : completeBipartiteGraph (Fin 0) (Fin t) = ⊥ := by
      ext (x | y) (x' | y') <;> first | exact Fin.elim0 x | exact Fin.elim0 x' | simp
    rw [hbot]; refine ⟨SimpleGraph.Copy.bot ⟨fun | .inl x => Fin.elim0 x | .inr y => .inr y, ?_⟩⟩
    rintro (x | y) (x' | y') h <;> first | exact Fin.elim0 x | exact Fin.elim0 x' |
      exact congrArg Sum.inr (by simpa using h)
  by_cases ht : t = 0
  · subst ht; refine ⟨s, SimpleGraph.isEdgeRamsey₂_iff.mpr fun _ ↦ Or.inl ?_⟩
    have hbot : completeBipartiteGraph (Fin s) (Fin 0) = ⊥ := by
      ext (x | y) (x' | y') <;> first | exact Fin.elim0 y | exact Fin.elim0 y' | simp
    rw [hbot]; refine ⟨SimpleGraph.Copy.bot ⟨fun | .inl x => .inl x | .inr y => Fin.elim0 y, ?_⟩⟩
    rintro (x | y) (x' | y') h <;> first | exact Fin.elim0 y | exact Fin.elim0 y' |
      exact congrArg Sum.inl (by simpa using h)
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
  let M : ℕ := 2 * (t + s) + 2; let N : ℕ := M ^ s
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hz : 2 * SimpleGraph.zarankiewicz N N s t < N * N := by
    have hk := SimpleGraph.zarankiewicz_le N N s t hs1 ht1
    have htrpow : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) := by
      rcases eq_or_lt_of_le ht1 with rfl | _
      · rw [Nat.cast_one, sub_self, one_div, Real.zero_rpow (by positivity)]; exact zero_le_one
      · have hsub : (0 : ℝ) ≤ (t : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr ht1)
        have h1 : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) :=
          Real.rpow_le_rpow hsub (by linarith) (by positivity)
        have h2 : (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht1)
            (div_le_one_of_le₀ (Nat.one_le_cast.mpr hs1) (Nat.cast_nonneg s))
        simpa using h1.trans h2
    have hNrpow : (N : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) = (M : ℝ) ^ (s - 1) := by
      have hNcast : (N : ℝ) = (M : ℝ) ^ (s : ℝ) := by simp [N, Real.rpow_natCast]
      have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
      have hexp : (s : ℝ) * (1 - 1 / (s : ℝ)) = ((s - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hs1, Nat.cast_one]; field_simp
      rw [hNcast, ← Real.rpow_mul hMpos.le, hexp, Real.rpow_natCast]
    have hNcast : (N : ℝ) = (M : ℝ) ^ s := by simp [N]
    have hMpow : (1 : ℝ) ≤ (M : ℝ) ^ (s - 1) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M))
    have hMmul : (M : ℝ) * (M : ℝ) ^ (s - 1) = (M : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs1]
    have hterm1 : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (N : ℝ) *
        (N : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) * (M : ℝ) ^ s * (M : ℝ) ^ (s - 1) := by
      rw [hNrpow, hNcast]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htrpow (by positivity))
        (by positivity)
    have hterm2 : ((s : ℝ) - 1) * (N : ℝ) ≤ (s : ℝ) * (M : ℝ) ^ s * (M : ℝ) ^ (s - 1) := by
      rw [hNcast]
      calc ((s : ℝ) - 1) * (M : ℝ) ^ s ≤ (s : ℝ) * (M : ℝ) ^ s := by gcongr; linarith
        _ = (s : ℝ) * (M : ℝ) ^ s * 1 := by ring
        _ ≤ (s : ℝ) * (M : ℝ) ^ s * (M : ℝ) ^ (s - 1) := by gcongr
    have hts : 2 * ((t : ℝ) + (s : ℝ)) < (M : ℝ) := by exact_mod_cast (by omega : 2 * (t + s) < M)
    have hreal : 2 * (SimpleGraph.zarankiewicz N N s t : ℝ) < (N : ℝ) * (N : ℝ) := by
      calc 2 * (SimpleGraph.zarankiewicz N N s t : ℝ)
          ≤ (2 * ((t : ℝ) + (s : ℝ))) * ((M : ℝ) ^ s * (M : ℝ) ^ (s - 1)) := by linarith
        _ < (M : ℝ) * ((M : ℝ) ^ s * (M : ℝ) ^ (s - 1)) := by gcongr
        _ = (M : ℝ) ^ s * ((M : ℝ) * (M : ℝ) ^ (s - 1)) := by ring
        _ = (N : ℝ) * (N : ℝ) := by rw [hMmul, hNcast]
    exact_mod_cast hreal
  refine ⟨N, SimpleGraph.isEdgeRamsey₂_iff.mpr fun C ↦ ?_⟩
  classical
  let G0 := C.labelGraph 0; let G1 := C.labelGraph 1
  have hG0 : G0 ≤ completeBipartiteGraph (Fin N) (Fin N) := SimpleGraph.EdgeLabeling.labelGraph_le C
  have hG1 : G1 ≤ completeBipartiteGraph (Fin N) (Fin N) := SimpleGraph.EdgeLabeling.labelGraph_le C
  have hdisj : Disjoint (bipEdges G0) (bipEdges G1) := by
    rw [Finset.disjoint_left]; intro p hp0 hp1; rw [mem_bipEdges_iff] at hp0 hp1
    obtain ⟨_, h0⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp hp0
    obtain ⟨_, h1⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp hp1
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : bipEdges G0 ∪ bipEdges G1 = Finset.univ := by
    ext p; simp only [Finset.mem_union, mem_bipEdges_iff, Finset.mem_univ, iff_true]
    have hadj : (completeBipartiteGraph (Fin N) (Fin N)).Adj (.inl p.1) (.inr p.2) := by simp
    rcases (by omega : C ⟨s(.inl p.1, .inr p.2), hadj⟩ = 0 ∨
        C ⟨s(.inl p.1, .inr p.2), hadj⟩ = 1) with h0 | h1
    · exact Or.inl ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, h0⟩)
    · exact Or.inr ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, h1⟩)
  have hsum : #(bipEdges G0) + #(bipEdges G1) = N * N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  rcases (by omega : SimpleGraph.zarankiewicz N N s t < #(bipEdges G0) ∨
      SimpleGraph.zarankiewicz N N s t < #(bipEdges G1)) with hlt0 | hlt1
  · left; rw [card_bipEdges_eq_card_edgeFinset hG0] at hlt0; by_contra hfree
    have hle := (SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin N) (Fintype.card_fin N)
      (Fintype.card_fin s) (Fintype.card_fin t) (SimpleGraph.zarankiewicz N N s t)).mp le_rfl
      hG0 hfree
    omega
  · right; rw [card_bipEdges_eq_card_edgeFinset hG1] at hlt1; by_contra hfree
    have hle := (SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin N) (Fintype.card_fin N)
      (Fintype.card_fin s) (Fintype.card_fin t) (SimpleGraph.zarankiewicz N N s t)).mp le_rfl
      hG1 hfree
    omega

/-- Attainment of `bipartiteRamseyNumber s t`. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_bipartiteRamseyNumber (s t : ℕ) :
    (completeBipartiteGraph (Fin (bipartiteRamseyNumber s t))
        (Fin (bipartiteRamseyNumber s t))).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t)) := by
  rw [bipartiteRamseyNumber_def]
  exact Nat.sInf_mem (s := {N : ℕ | (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
    (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t))})
    (exists_completeBipartiteGraph_isEdgeRamsey₂ s t)

/-- Threshold characterization of `bipartiteRamseyNumber`. -/
@[simp, grind =]
theorem bipartiteRamseyNumber_le_iff {s t N : ℕ} :
    bipartiteRamseyNumber s t ≤ N ↔
      (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
        (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t)) :=
  ⟨fun hle ↦ isEdgeRamsey₂_completeBipartiteGraph_mono hle
    (isEdgeRamsey₂_completeBipartiteGraph_bipartiteRamseyNumber s t), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `bipartiteRamseyNumber`. -/
theorem lt_bipartiteRamseyNumber_iff {s t N : ℕ} :
    N < bipartiteRamseyNumber s t ↔
      ¬ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
        (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t)) := by
  rw [← not_le, bipartiteRamseyNumber_le_iff]

/-- Symmetry of `bipartiteRamseyNumber`: `b(s, t) = b(t, s)`. -/
theorem bipartiteRamseyNumber_comm (s t : ℕ) :
    bipartiteRamseyNumber s t = bipartiteRamseyNumber t s := by
  have he := SimpleGraph.completeBipartiteGraphSwapIso (Fin s) (Fin t)
  apply le_antisymm
  · rw [bipartiteRamseyNumber_le_iff]
    exact (SimpleGraph.isEdgeRamsey₂_iff_of_target_iso he he).mpr
      (isEdgeRamsey₂_completeBipartiteGraph_bipartiteRamseyNumber t s)
  · rw [bipartiteRamseyNumber_le_iff]
    exact (SimpleGraph.isEdgeRamsey₂_iff_of_target_iso he he).mp
      (isEdgeRamsey₂_completeBipartiteGraph_bipartiteRamseyNumber s t)

/-- Monotonicity of `bipartiteRamseyNumber` in both parameters. -/
theorem bipartiteRamseyNumber_mono {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    bipartiteRamseyNumber s₁ t₁ ≤ bipartiteRamseyNumber s₂ t₂ := by
  rw [bipartiteRamseyNumber_le_iff]
  have hsub := completeBipartiteGraph_isContained_of_le hs ht
  exact (isEdgeRamsey₂_completeBipartiteGraph_bipartiteRamseyNumber s₂ t₂).mono_target hsub hsub

/-- Benchmark value `b(1, 1) = 1`. -/
theorem bipartiteRamseyNumber_one_one : bipartiteRamseyNumber 1 1 = 1 := by
  apply le_antisymm
  · rw [bipartiteRamseyNumber_le_iff, SimpleGraph.isEdgeRamsey₂_iff]; intro C
    have hadj : (completeBipartiteGraph (Fin 1) (Fin 1)).Adj (.inl 0) (.inr 0) := by simp
    rcases (by omega : C ⟨s(.inl 0, .inr 0), hadj⟩ = 0 ∨
        C ⟨s(.inl 0, .inr 0), hadj⟩ = 1) with h0 | h1
    · exact Or.inl (isContained_completeBipartiteGraph_one_one_of_adj
        ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, h0⟩))
    · exact Or.inr (isContained_completeBipartiteGraph_one_one_of_adj
        ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, h1⟩))
  · by_contra hlt
    have h0 : bipartiteRamseyNumber 1 1 = 0 := by omega
    have hram := isEdgeRamsey₂_completeBipartiteGraph_bipartiteRamseyNumber 1 1
    rw [h0, SimpleGraph.isEdgeRamsey₂_iff] at hram
    let C : (completeBipartiteGraph (Fin 0) (Fin 0)).EdgeLabeling (Fin 2) := fun _ ↦ 0
    rcases hram C with hc0 | hc1
    · obtain ⟨f⟩ := hc0; exact Fin.elim0 (match f (.inl 0) with | .inl x | .inr x => x)
    · obtain ⟨f⟩ := hc1; exact Fin.elim0 (match f (.inl 0) with | .inl x | .inr x => x)

end PotentialsAndRamsey

end Papers.arxiv_2609_32937
