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

public import Papers.arxiv_2609_32937.Defs
public import Papers.arxiv_2609_32937.ScalarInequalities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Link Deletion Identity and Deletion Inequality

This module formalizes under standard Lean axioms the star-union edge-deletion count, the pivot
density identity, the harmonic-mean step-down estimates, and the link deletion inequality for
full and residual links of an edge in a bipartite graph.

## Main declarations

- `Papers.arxiv_2609_32937.card_bipEdgesBetween_fullLink_eq_add_residual`,
  `Papers.arxiv_2609_32937.card_bipEdgesBetween_fullLink_eq_add_residual_real`: exact edge-count
  decomposition of the full link into the two stars at an edge and the residual link.
- `Papers.arxiv_2609_32937.fullLinkDensity_eq_pivot`,
  `Papers.arxiv_2609_32937.fullLinkDensity_eq_pivot_div`,
  `Papers.arxiv_2609_32937.residualLinkDensity_le_fullLinkDensity`: the pivot identity relating
  full and residual link densities and monotonicity `q' ≤ q`.
- `Papers.arxiv_2609_32937.harmonicMean_sub_harmonicMean_sub_one_eq`,
  `Papers.arxiv_2609_32937.harmonicMean_sub_harmonicMean_sub_one_le_two`,
  `Papers.arxiv_2609_32937.harmonicMean_sub_one_mul_density_sub_le`: harmonic-mean step-down
  bounds for `u, v ≥ 2`.
- `Papers.arxiv_2609_32937.deletion_ineq_algebraic`,
  `Papers.arxiv_2609_32937.harmonicMean_mul_fullLinkDensity_rpow_le`,
  `Papers.arxiv_2609_32937.harmonicMean_mul_fullLinkDensity_rpow_le_sub_one`,
  `Papers.arxiv_2609_32937.harmonicMean_mul_fullLinkDensity_rpow_le_nat_sub_one`,
  `Papers.arxiv_2609_32937.harmonicMean_mul_fullLinkDensity_pow_le`: algebraic and graph
  forms of the Section 4 deletion inequality for real exponents `r ≥ 1` and natural-number
  exponents `m ≥ 1` in terms of `uncorrectedPotential`.

## Source correspondence

All references correspond to `bipartite_ramsey.tex`:

- Section 4: edge-deletion count, degenerate degree-1 link identities,
  and harmonic-mean step-down estimates.
- Section 4: `fullLinkDensity_eq_pivot`,
  `fullLinkDensity_eq_pivot_div`, `residualLinkDensity_le_fullLinkDensity`.
- Section 4: `deletion_ineq_algebraic`,
  `harmonicMean_mul_fullLinkDensity_rpow_le`, and `harmonicMean_mul_fullLinkDensity_pow_le`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2609_32937

/-! ### 1. Star-Union Edge-Deletion Count and Degenerate Degree-1 Links -/

section EdgeDeletionCount

/-- Exact decomposition of the edges in the full link of an edge `(.inl x, .inr y)` into the
union of the stars centered at `x` and `y` (`u + v - 1` edges) and the edges of the residual
link. -/
theorem card_bipEdgesBetween_fullLink_eq_add_residual {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    #(bipEdgesBetween J (leftNeighbors J y) (rightNeighbors J x)) =
      (rightDeg J y + leftDeg J x - 1) +
        #(bipEdgesBetween J (residualLeft J x y) (residualRight J x y)) := by
  classical
  let f₁ : R ↪ L × R := ⟨fun b ↦ (x, b), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let f₂ : L ↪ L × R := ⟨fun a ↦ (a, y), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  let S₁ : Finset (L × R) := (rightNeighbors J x).map f₁
  let S₂ : Finset (L × R) := (residualLeft J x y).map f₂
  let S₃ : Finset (L × R) := bipEdgesBetween J (residualLeft J x y) (residualRight J x y)
  have hunion : bipEdgesBetween J (leftNeighbors J y) (rightNeighbors J x) = S₁ ∪ (S₂ ∪ S₃) := by
    ext ⟨a, b⟩
    dsimp only [S₁, S₂, S₃]
    simp only [mem_bipEdgesBetween_iff, mem_leftNeighbors_iff, mem_rightNeighbors_iff,
      Finset.mem_union, Finset.mem_map, mem_residualLeft_iff, mem_residualRight_iff, f₁, f₂]
    constructor
    · rintro ⟨hay, hxb, hab⟩
      by_cases hax : a = x
      · exact Or.inl ⟨b, hxb, Prod.ext hax.symm rfl⟩
      · by_cases hby : b = y
        · exact Or.inr (Or.inl ⟨a, ⟨hax, hay⟩, Prod.ext rfl hby.symm⟩)
        · exact Or.inr (Or.inr ⟨⟨hax, hay⟩, ⟨hby, hxb⟩, hab⟩)
    · rintro (⟨b', hb', hEq⟩ | ⟨a', ⟨ha', ha'y⟩, hEq⟩ | ⟨⟨_, hay⟩, ⟨_, hxb⟩, hab⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        exact ⟨hxy, hb', hb'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        exact ⟨ha'y, hxy, ha'y⟩
      · exact ⟨hay, hxb, hab⟩
  have hdisj23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro p hp2 hp3
    dsimp only [S₂] at hp2
    rw [Finset.mem_map] at hp2
    rcases hp2 with ⟨a, _, hEq⟩
    have hp_eq : p = (a, y) := hEq.symm
    subst hp_eq
    dsimp only [S₃] at hp3
    rw [mem_bipEdgesBetween_iff, mem_residualRight_iff] at hp3
    exact hp3.2.1.1 rfl
  have hdisj1 : Disjoint S₁ (S₂ ∪ S₃) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp23
    dsimp only [S₁] at hp1
    rw [Finset.mem_map] at hp1
    rcases hp1 with ⟨b, _, hEq⟩
    have hp_eq : p = (x, b) := hEq.symm
    subst hp_eq
    dsimp only [S₂, S₃] at hp23
    rw [Finset.mem_union] at hp23
    rcases hp23 with hp2 | hp3
    · rw [Finset.mem_map] at hp2
      rcases hp2 with ⟨a, ha, hEq2⟩
      rw [mem_residualLeft_iff] at ha
      have hfst : a = x := (Prod.ext_iff.mp hEq2).1
      exact ha.1 hfst
    · rw [mem_bipEdgesBetween_iff, mem_residualLeft_iff] at hp3
      exact hp3.1.1 rfl
  have hcard1 : #S₁ = leftDeg J x := by simp [S₁, leftDeg_def]
  have hcard2 : #S₂ = rightDeg J y - 1 := by
    simpa [S₂] using card_residualLeft_of_adj hxy
  have hu1 : 1 ≤ rightDeg J y := rightDeg_pos_of_adj hxy
  have hsum : #S₁ + #S₂ = rightDeg J y + leftDeg J x - 1 := by omega
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23,
    ← add_assoc, hsum]

/-- Real-valued version of `card_bipEdgesBetween_fullLink_eq_add_residual`. -/
theorem card_bipEdgesBetween_fullLink_eq_add_residual_real {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    (#(bipEdgesBetween J (leftNeighbors J y) (rightNeighbors J x)) : ℝ) =
      ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) +
        (#(bipEdgesBetween J (residualLeft J x y) (residualRight J x y)) : ℝ) := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (card_bipEdgesBetween_fullLink_eq_add_residual hxy)
  have hu1 : 1 ≤ rightDeg J y := rightDeg_pos_of_adj hxy
  have h1 : 1 ≤ rightDeg J y + leftDeg J x := by omega
  push_cast [Nat.cast_sub h1] at hnat
  exact hnat

/-- Edge-count decomposition expressed directly in terms of `bipEdges (fullLink J x y)` and
`bipEdges (residualLink J x y)`. -/
theorem card_bipEdges_fullLink_eq_add_residual {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    #(bipEdges (fullLink J x y)) =
      (rightDeg J y + leftDeg J x - 1) + #(bipEdges (residualLink J x y)) := by
  rw [fullLink_def, residualLink_def, card_bipEdges_bipInduce, card_bipEdges_bipInduce]
  exact card_bipEdgesBetween_fullLink_eq_add_residual hxy

/-- When `rightDeg J y = 1` or `leftDeg J x = 1` at an edge `(.inl x, .inr y)`, the residual
link has no edges. -/
theorem card_bipEdgesBetween_residual_eq_zero_of_deg_eq_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1) :
    #(bipEdgesBetween J (residualLeft J x y) (residualRight J x y)) = 0 := by
  have hle := card_bipEdgesBetween_le_mul J (residualLeft J x y) (residualRight J x y)
  rw [card_residualLeft_of_adj hxy, card_residualRight_of_adj hxy] at hle
  rcases hdeg with hu | hv
  · rw [hu, Nat.sub_self, zero_mul] at hle; omega
  · rw [hv, Nat.sub_self, mul_zero] at hle; omega

/-- When `rightDeg J y = 1` or `leftDeg J x = 1` at an edge `(.inl x, .inr y)`, the residual
link density vanishes. -/
theorem residualLinkDensity_eq_zero_of_deg_eq_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1) :
    residualLinkDensity J x y = 0 := by
  rw [residualLinkDensity_eq, card_bipEdgesBetween_residual_eq_zero_of_deg_eq_one hxy hdeg]
  simp

/-- When `rightDeg J y = 1` or `leftDeg J x = 1` at an edge `(.inl x, .inr y)`, the full link is
a complete star and has density `1`. -/
theorem fullLinkDensity_eq_one_of_deg_eq_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1) :
    fullLinkDensity J x y = 1 := by
  rw [fullLinkDensity_eq, card_bipEdgesBetween_fullLink_eq_add_residual_real hxy,
    card_bipEdgesBetween_residual_eq_zero_of_deg_eq_one hxy hdeg]
  have hu : (0 : ℝ) < rightDeg J y := Nat.cast_pos.mpr (rightDeg_pos_of_adj hxy)
  have hv : (0 : ℝ) < leftDeg J x := Nat.cast_pos.mpr (leftDeg_pos_of_adj hxy)
  rcases hdeg with hu1 | hv1
  · simp [hu1, div_self hv.ne']
  · simp [hv1, div_self hu.ne']

/-- When `rightDeg J y = 1` or `leftDeg J x = 1` at an edge `(.inl x, .inr y)`, the harmonic
mean of the residual side sizes vanishes. -/
theorem harmonicMean_residual_eq_zero_of_deg_eq_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1) :
    harmonicMean (#(residualLeft J x y)) (#(residualRight J x y)) = 0 := by
  rw [card_residualLeft_of_adj hxy, card_residualRight_of_adj hxy]
  rcases hdeg with hu1 | hv1
  · simp [hu1]
  · simp [hv1]

/-- When `rightDeg J y = 1` or `leftDeg J x = 1` at an edge `(.inl x, .inr y)`, the uncorrected
residual potential vanishes for every `m : ℕ`. -/
theorem uncorrectedPotential_residualLink_eq_zero_of_deg_eq_one {L R : Type*} [Fintype L]
    [Fintype R] {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1) (m : ℕ) :
    uncorrectedPotential m (residualLink J x y) = 0 := by
  rw [uncorrectedPotential_def, Fintype.card_coe, Fintype.card_coe,
    harmonicMean_residual_eq_zero_of_deg_eq_one hxy hdeg, zero_mul]

/-- When `rightDeg J y = 1` or `leftDeg J x = 1` at an edge `(.inl x, .inr y)`, the weighted
residual potential vanishes for every `m : ℕ`. -/
theorem potential_residualLink_eq_zero_of_deg_eq_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1) (m : ℕ) :
    potential m (residualLink J x y) = 0 := by
  rw [potential_def, uncorrectedPotential_residualLink_eq_zero_of_deg_eq_one hxy hdeg m, zero_mul]

/-- Harmonic mean of the residual link side sizes written as `(u - 1, v - 1)` for an edge
`(.inl x, .inr y)`. -/
theorem harmonicMean_residual_card_eq_sub_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    harmonicMean (#(residualLeft J x y)) (#(residualRight J x y)) =
      harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1) := by
  have hu1 : 1 ≤ rightDeg J y := rightDeg_pos_of_adj hxy
  have hv1 : 1 ≤ leftDeg J x := leftDeg_pos_of_adj hxy
  rw [card_residualLeft_of_adj hxy, card_residualRight_of_adj hxy,
    Nat.cast_sub hu1, Nat.cast_sub hv1, Nat.cast_one]

/-- Harmonic mean of the vertex-type cardinalities of `residualLink J x y` written as
`(u - 1, v - 1)` for an edge `(.inl x, .inr y)`. -/
theorem harmonicMean_residualLink_eq_of_adj {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    harmonicMean (Fintype.card ↥(residualLeft J x y)) (Fintype.card ↥(residualRight J x y)) =
      harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1) := by
  rw [Fintype.card_coe, Fintype.card_coe]
  exact harmonicMean_residual_card_eq_sub_one hxy

/-- Expansion of `uncorrectedPotential m (residualLink J x y)` via residual finset cardinalities
and `residualLinkDensity`. -/
theorem uncorrectedPotential_residualLink_eq {L R : Type*} [Fintype L] [Fintype R]
    (m : ℕ) (J : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    uncorrectedPotential m (residualLink J x y) =
      harmonicMean (#(residualLeft J x y)) (#(residualRight J x y)) *
        (residualLinkDensity J x y) ^ m := by
  rw [uncorrectedPotential_def, Fintype.card_coe, Fintype.card_coe, residualLinkDensity_def]

/-- Expansion of `uncorrectedPotential m (residualLink J x y)` in terms of `rightDeg J y - 1`
and `leftDeg J x - 1` at an edge `(.inl x, .inr y)`. -/
theorem uncorrectedPotential_residualLink_eq_of_adj {L R : Type*} [Fintype L] [Fintype R]
    (m : ℕ) {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    uncorrectedPotential m (residualLink J x y) =
      harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1) *
        (residualLinkDensity J x y) ^ m := by
  rw [uncorrectedPotential_residualLink_eq, harmonicMean_residual_card_eq_sub_one hxy]

end EdgeDeletionCount

/-! ### 2. Pivot Density Identity and Density Monotonicity -/

section PivotIdentity

/-- Multiplicative pivot identity relating the full link density `q` and residual link density
`q'` at any edge `(.inl x, .inr y)` (including the degenerate degree-`1` cases). -/
theorem fullLinkDensity_eq_pivot {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    (rightDeg J y : ℝ) * (leftDeg J x : ℝ) * fullLinkDensity J x y =
      ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) +
        ((rightDeg J y : ℝ) - 1) * ((leftDeg J x : ℝ) - 1) * residualLinkDensity J x y := by
  have hu : (0 : ℝ) < rightDeg J y := Nat.cast_pos.mpr (rightDeg_pos_of_adj hxy)
  have hv : (0 : ℝ) < leftDeg J x := Nat.cast_pos.mpr (leftDeg_pos_of_adj hxy)
  have huv_ne : (rightDeg J y : ℝ) * (leftDeg J x : ℝ) ≠ 0 := mul_ne_zero hu.ne' hv.ne'
  rw [fullLinkDensity_eq, mul_div_cancel₀ _ huv_ne,
    card_bipEdgesBetween_fullLink_eq_add_residual_real hxy]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (rightDeg_pos_of_adj hxy)) with hu1 | hu2
  · have hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1 := Or.inl hu1.symm
    rw [card_bipEdgesBetween_residual_eq_zero_of_deg_eq_one hxy hdeg,
      residualLinkDensity_eq_zero_of_deg_eq_one hxy hdeg]
    simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (leftDeg_pos_of_adj hxy)) with hv1 | hv2
  · have hdeg : rightDeg J y = 1 ∨ leftDeg J x = 1 := Or.inr hv1.symm
    rw [card_bipEdgesBetween_residual_eq_zero_of_deg_eq_one hxy hdeg,
      residualLinkDensity_eq_zero_of_deg_eq_one hxy hdeg]
    simp
  have hu1_cast : ((rightDeg J y : ℝ) - 1) = (#(residualLeft J x y) : ℝ) := by
    rw [card_residualLeft_of_adj hxy, Nat.cast_sub (rightDeg_pos_of_adj hxy), Nat.cast_one]
  have hv1_cast : ((leftDeg J x : ℝ) - 1) = (#(residualRight J x y) : ℝ) := by
    rw [card_residualRight_of_adj hxy, Nat.cast_sub (leftDeg_pos_of_adj hxy), Nat.cast_one]
  have hres_ne : (#(residualLeft J x y) : ℝ) * (#(residualRight J x y) : ℝ) ≠ 0 := by
    rw [← hu1_cast, ← hv1_cast]
    have hu2r : (1 : ℝ) < rightDeg J y := by exact_mod_cast hu2
    have hv2r : (1 : ℝ) < leftDeg J x := by exact_mod_cast hv2
    exact mul_ne_zero (sub_ne_zero.mpr hu2r.ne') (sub_ne_zero.mpr hv2r.ne')
  rw [residualLinkDensity_eq, hu1_cast, hv1_cast, mul_div_cancel₀ _ hres_ne]

/-- Division form of the pivot identity for `fullLinkDensity J x y` at any edge
`(.inl x, .inr y)` (and in particular whenever `2 ≤ rightDeg J y` and `2 ≤ leftDeg J x`). -/
theorem fullLinkDensity_eq_pivot_div {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    fullLinkDensity J x y =
      ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) / ((rightDeg J y : ℝ) * (leftDeg J x : ℝ)) +
        (((rightDeg J y : ℝ) - 1) * ((leftDeg J x : ℝ) - 1)) /
          ((rightDeg J y : ℝ) * (leftDeg J x : ℝ)) * residualLinkDensity J x y := by
  have hu : (0 : ℝ) < rightDeg J y := Nat.cast_pos.mpr (rightDeg_pos_of_adj hxy)
  have hv : (0 : ℝ) < leftDeg J x := Nat.cast_pos.mpr (leftDeg_pos_of_adj hxy)
  have huv_ne : (rightDeg J y : ℝ) * (leftDeg J x : ℝ) ≠ 0 := mul_ne_zero hu.ne' hv.ne'
  have hpivot := fullLinkDensity_eq_pivot hxy
  field_simp [huv_ne]
  linarith

/-- Monotonicity of link densities under edge deletion: `q' ≤ q` at every edge
`(.inl x, .inr y)`. -/
theorem residualLinkDensity_le_fullLinkDensity {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y)) :
    residualLinkDensity J x y ≤ fullLinkDensity J x y := by
  have hu : (1 : ℝ) ≤ rightDeg J y := by exact_mod_cast rightDeg_pos_of_adj hxy
  have hv : (1 : ℝ) ≤ leftDeg J x := by exact_mod_cast leftDeg_pos_of_adj hxy
  have huv_pos : (0 : ℝ) < (rightDeg J y : ℝ) * (leftDeg J x : ℝ) := by positivity
  have hpivot := fullLinkDensity_eq_pivot hxy
  have hdiff :
      (rightDeg J y : ℝ) * (leftDeg J x : ℝ) *
          (fullLinkDensity J x y - residualLinkDensity J x y) =
        ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) * (1 - residualLinkDensity J x y) := by
    linarith [show ((rightDeg J y : ℝ) - 1) * ((leftDeg J x : ℝ) - 1) * residualLinkDensity J x y -
        (rightDeg J y : ℝ) * (leftDeg J x : ℝ) * residualLinkDensity J x y =
      -((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) * residualLinkDensity J x y by ring]
  have hnonneg :
      0 ≤ ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) * (1 - residualLinkDensity J x y) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (residualLinkDensity_le_one J x y))
  have hmul :
      0 ≤ (rightDeg J y : ℝ) * (leftDeg J x : ℝ) *
        (fullLinkDensity J x y - residualLinkDensity J x y) :=
    hdiff.symm ▸ hnonneg
  have hsub : 0 ≤ fullLinkDensity J x y - residualLinkDensity J x y :=
    nonneg_of_mul_nonneg_right hmul huv_pos
  linarith

end PivotIdentity

/-! ### 3. Harmonic Mean Step-Down Estimates -/

section HarmonicStepDown

/-- Exact difference identity `H(u, v) - H(u - 1, v - 1)` for `u, v ≥ 2`. -/
theorem harmonicMean_sub_harmonicMean_sub_one_eq {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    harmonicMean u v - harmonicMean (u - 1) (v - 1) =
      2 * (u ^ 2 + v ^ 2 - u - v) / ((u + v) * (u + v - 2)) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hv1 : 0 < v - 1 := by linarith
  have huv : u + v ≠ 0 := by linarith
  have huv2 : u + v - 2 ≠ 0 := by linarith
  rw [harmonicMean_of_pos hu0 hv0, harmonicMean_of_pos hu1 hv1]
  field_simp [huv, huv2]
  ring

/-- Harmonic mean step-down bound `H(u, v) - H(u - 1, v - 1) ≤ 2` for `u, v ≥ 2`. -/
theorem harmonicMean_sub_harmonicMean_sub_one_le_two {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    harmonicMean u v - harmonicMean (u - 1) (v - 1) ≤ 2 := by
  rw [harmonicMean_sub_harmonicMean_sub_one_eq hu hv]
  have hden : 0 < (u + v) * (u + v - 2) := by nlinarith
  rw [div_le_iff₀ hden]
  nlinarith

/-- Exact formula for `H(u - 1, v - 1) * (q - q')` from the pivot identity when `u, v ≥ 2`. -/
theorem harmonicMean_sub_one_mul_sub_eq {u v q q' : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hpivot : u * v * q = (u + v - 1) + (u - 1) * (v - 1) * q') :
    harmonicMean (u - 1) (v - 1) * (q - q') =
      2 * (1 - q) * (u + v - 1) / (u + v - 2) := by
  have hu1 : 0 < u - 1 := by linarith
  have hv1 : 0 < v - 1 := by linarith
  have hdiff : (u - 1) * (v - 1) * (q - q') = (u + v - 1) * (1 - q) := by
    linear_combination hpivot
  rw [harmonicMean_of_pos hu1 hv1]
  calc
    2 * (u - 1) * (v - 1) / (u - 1 + (v - 1)) * (q - q')
        = 2 * ((u - 1) * (v - 1) * (q - q')) / (u + v - 2) := by ring
    _ = 2 * ((u + v - 1) * (1 - q)) / (u + v - 2) := by rw [hdiff]
    _ = 2 * (1 - q) * (u + v - 1) / (u + v - 2) := by ring

/-- Algebraic bound `H(u - 1, v - 1) * (q - q') ≤ 3 * (1 - q)` when `u, v ≥ 2` and `q ≤ 1`. -/
theorem harmonicMean_sub_one_mul_sub_le {u v q q' : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hq : q ≤ 1)
    (hpivot : u * v * q = (u + v - 1) + (u - 1) * (v - 1) * q') :
    harmonicMean (u - 1) (v - 1) * (q - q') ≤ 3 * (1 - q) := by
  rw [harmonicMean_sub_one_mul_sub_eq hu hv hpivot, div_le_iff₀ (by linarith)]
  nlinarith

/-- Graph identity for `H(u - 1, v - 1) * (q - q')` when `2 ≤ rightDeg J y` and
`2 ≤ leftDeg J x`. -/
theorem harmonicMean_sub_one_mul_density_sub_eq {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hu : 2 ≤ rightDeg J y) (hv : 2 ≤ leftDeg J x) :
    harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1) *
        (fullLinkDensity J x y - residualLinkDensity J x y) =
      2 * (1 - fullLinkDensity J x y) * ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 1) /
        ((rightDeg J y : ℝ) + (leftDeg J x : ℝ) - 2) :=
  harmonicMean_sub_one_mul_sub_eq (by exact_mod_cast hu) (by exact_mod_cast hv)
    (fullLinkDensity_eq_pivot hxy)

/-- Graph bound `H(u - 1, v - 1) * (q - q') ≤ 3 * (1 - q)` when `2 ≤ rightDeg J y` and
`2 ≤ leftDeg J x`. -/
theorem harmonicMean_sub_one_mul_density_sub_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    (hu : 2 ≤ rightDeg J y) (hv : 2 ≤ leftDeg J x) :
    harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1) *
        (fullLinkDensity J x y - residualLinkDensity J x y) ≤
      3 * (1 - fullLinkDensity J x y) :=
  harmonicMean_sub_one_mul_sub_le (by exact_mod_cast hu) (by exact_mod_cast hv)
    (fullLinkDensity_le_one J x y) (fullLinkDensity_eq_pivot hxy)

end HarmonicStepDown

/-! ### 4. The Deletion Inequality -/

section DeletionInequality

/-- Abstract algebraic deletion inequality: for `1 ≤ u, v`, `0 ≤ q'`, `q ≤ 1`,
`u * v * q = (u + v - 1) + (u - 1) * (v - 1) * q'` with `(u = 1 ∨ v = 1) → q' = 0`, and
real `r ≥ 1`, `H(u, v) * q ^ r ≤ H(u - 1, v - 1) * q' ^ r + min 2 (5 * r * q ^ (r - 1))`. -/
theorem deletion_ineq_algebraic {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {q q' r : ℝ} (hq' : 0 ≤ q') (hq : q ≤ 1)
    (hpivot : (u : ℝ) * (v : ℝ) * q =
      ((u : ℝ) + (v : ℝ) - 1) + ((u : ℝ) - 1) * ((v : ℝ) - 1) * q')
    (hdeg1 : u = 1 ∨ v = 1 → q' = 0) (hr : 1 ≤ r) :
    harmonicMean (u : ℝ) (v : ℝ) * q ^ r ≤
      harmonicMean ((u : ℝ) - 1) ((v : ℝ) - 1) * q' ^ r + min 2 (5 * r * q ^ (r - 1)) := by
  rcases (by omega : (u = 1 ∨ v = 1) ∨ (2 ≤ u ∧ 2 ≤ v)) with h1 | ⟨hu2, hv2⟩
  · have hq'0 : q' = 0 := hdeg1 h1
    have hH1 : harmonicMean ((u : ℝ) - 1) ((v : ℝ) - 1) = 0 := by
      rcases h1 with rfl | rfl
      · simp
      · simp
    have hq1 : q = 1 := by
      rcases h1 with rfl | rfl
      · have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul : (v : ℝ) * q = (v : ℝ) := by
          simpa using hpivot
        exact mul_left_cancel₀ hv_ne (hmul.trans (mul_one (v : ℝ)).symm)
      · have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul : (u : ℝ) * q = (u : ℝ) := by
          simpa using hpivot
        exact mul_left_cancel₀ hu_ne (hmul.trans (mul_one (u : ℝ)).symm)
    have hH0 : harmonicMean (u : ℝ) (v : ℝ) < 2 := by
      refine harmonicMean_lt_two_of_eq_one ?_
      rcases h1 with rfl | rfl
      · exact Or.inl ⟨by simp, by exact_mod_cast hv⟩
      · exact Or.inr ⟨by exact_mod_cast hu, by simp⟩
    have hmin : min (2 : ℝ) (5 * r * q ^ (r - 1)) = 2 := by
      rw [hq1, Real.one_rpow, mul_one, min_eq_left (by linarith)]
    rw [hH1, zero_mul, zero_add, hmin, hq1, Real.one_rpow, mul_one]
    exact hH0.le
  · have hu2r : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
    have hv2r : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
    have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := by positivity
    have hq_pos : 0 < q := by
      have hprod_pos : 0 < (u : ℝ) * (v : ℝ) * q := by
        have hu1r : 0 ≤ (u : ℝ) - 1 := by linarith
        have hv1r : 0 ≤ (v : ℝ) - 1 := by linarith
        have hterm : 0 ≤ ((u : ℝ) - 1) * ((v : ℝ) - 1) * q' := by positivity
        linarith
      exact pos_of_mul_pos_right hprod_pos huv_pos.le
    have hq'1 : q' ≤ 1 := by
      have hrel : ((u : ℝ) - 1) * ((v : ℝ) - 1) * (1 - q') = (u : ℝ) * (v : ℝ) * (1 - q) := by
        linear_combination hpivot
      have hnonneg : 0 ≤ ((u : ℝ) - 1) * ((v : ℝ) - 1) * (1 - q') := by
        rw [hrel]
        exact mul_nonneg huv_pos.le (sub_nonneg.mpr hq)
      have hsub : 0 ≤ 1 - q' := nonneg_of_mul_nonneg_right hnonneg (by nlinarith)
      linarith
    have hq'q : q' ≤ q := by
      have hrel : (u : ℝ) * (v : ℝ) * (q - q') = ((u : ℝ) + (v : ℝ) - 1) * (1 - q') := by
        linear_combination hpivot
      have hnonneg : 0 ≤ (u : ℝ) * (v : ℝ) * (q - q') := by
        rw [hrel]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hq'1)
      have hsub : 0 ≤ q - q' := nonneg_of_mul_nonneg_right hnonneg huv_pos
      linarith
    set H0 : ℝ := harmonicMean (u : ℝ) (v : ℝ)
    set H1 : ℝ := harmonicMean ((u : ℝ) - 1) ((v : ℝ) - 1)
    have hH0_nonneg : 0 ≤ H0 := harmonicMean_nonneg _ _
    have hH1_nonneg : 0 ≤ H1 := harmonicMean_nonneg _ _
    have hbound_two : H0 * q ^ r ≤ H1 * q' ^ r + 2 := by
      set a : ℝ := ((u : ℝ) + (v : ℝ) - 1) / ((u : ℝ) * (v : ℝ))
      set b : ℝ := (((u : ℝ) - 1) * ((v : ℝ) - 1)) / ((u : ℝ) * (v : ℝ))
      have ha : 0 ≤ a := div_nonneg (by linarith) huv_pos.le
      have hb : 0 ≤ b := div_nonneg (by nlinarith) huv_pos.le
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp [huv_pos.ne']
        ring
      have hq_eq : q = a * 1 + b * q' := by
        dsimp [a, b]
        field_simp [huv_pos.ne']
        linarith
      have hconv : q ^ r ≤ a * (1 : ℝ) ^ r + b * q' ^ r := by
        rw [hq_eq]
        exact convex_rpow_two_term hr ha hb hab zero_le_one hq'
      rw [Real.one_rpow, mul_one] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hH0_nonneg
      have hH0_eq : H0 = 2 * (u : ℝ) * (v : ℝ) / ((u : ℝ) + (v : ℝ)) := by
        dsimp [H0]
        exact harmonicMean_of_pos (by linarith) (by linarith)
      have hH1_eq : H1 = 2 * ((u : ℝ) - 1) * ((v : ℝ) - 1) / ((u : ℝ) + (v : ℝ) - 2) := by
        dsimp [H1]
        rw [harmonicMean_of_pos (by linarith) (by linarith)]
        ring
      have hH0a : H0 * a ≤ 2 := by
        have hEq : H0 * a = 2 * ((u : ℝ) + (v : ℝ) - 1) / ((u : ℝ) + (v : ℝ)) := by
          dsimp [a]
          rw [hH0_eq]
          field_simp [huv_pos.ne', (by linarith : (u : ℝ) + (v : ℝ) ≠ 0)]
        rw [hEq, div_le_iff₀ (by linarith)]
        linarith
      have hH0b : H0 * b ≤ H1 := by
        have hEq : H0 * b = 2 * ((u : ℝ) - 1) * ((v : ℝ) - 1) / ((u : ℝ) + (v : ℝ)) := by
          dsimp [b]
          rw [hH0_eq]
          field_simp [huv_pos.ne', (by linarith : (u : ℝ) + (v : ℝ) ≠ 0)]
        rw [hEq, hH1_eq]
        exact div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)
      have hq'r_nonneg : 0 ≤ q' ^ r := Real.rpow_nonneg hq' r
      have hH0b_q : H0 * (b * q' ^ r) ≤ H1 * q' ^ r := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hH0b hq'r_nonneg
      linarith [show H0 * (a + b * q' ^ r) = H0 * a + H0 * (b * q' ^ r) by ring]
    have hbound_deriv : H0 * q ^ r ≤ H1 * q' ^ r + 5 * r * q ^ (r - 1) := by
      have hsplit : H0 * q ^ r - H1 * q' ^ r = (H0 - H1) * q ^ r + H1 * (q ^ r - q' ^ r) := by
        ring
      have hH_sub : H0 - H1 ≤ 2 := harmonicMean_sub_harmonicMean_sub_one_le_two hu2r hv2r
      have hqr_nonneg : 0 ≤ q ^ r := Real.rpow_nonneg hq_pos.le r
      have hqr1_nonneg : 0 ≤ q ^ (r - 1) := Real.rpow_nonneg hq_pos.le (r - 1)
      have hqr_le : q ^ r ≤ q ^ (r - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq (by linarith)
      have hterm1 : (H0 - H1) * q ^ r ≤ 2 * r * q ^ (r - 1) := by
        calc
          (H0 - H1) * q ^ r ≤ 2 * q ^ r := mul_le_mul_of_nonneg_right hH_sub hqr_nonneg
          _ ≤ 2 * q ^ (r - 1) := mul_le_mul_of_nonneg_left hqr_le (by norm_num)
          _ ≤ 2 * r * q ^ (r - 1) := by
            nlinarith
      have hpow_diff : q ^ r - q' ^ r ≤ r * q ^ (r - 1) * (q - q') :=
        rpow_sub_rpow_le hr hq' hq'q
      have hH1_sub : H1 * (q - q') ≤ 3 * (1 - q) :=
        harmonicMean_sub_one_mul_sub_le hu2r hv2r hq hpivot
      have hterm2 : H1 * (q ^ r - q' ^ r) ≤ 3 * r * q ^ (r - 1) := by
        calc
          H1 * (q ^ r - q' ^ r) ≤ H1 * (r * q ^ (r - 1) * (q - q')) :=
            mul_le_mul_of_nonneg_left hpow_diff hH1_nonneg
          _ = r * q ^ (r - 1) * (H1 * (q - q')) := by ring
          _ ≤ r * q ^ (r - 1) * (3 * (1 - q)) :=
            mul_le_mul_of_nonneg_left hH1_sub (by positivity)
          _ ≤ r * q ^ (r - 1) * 3 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
          _ = 3 * r * q ^ (r - 1) := by ring
      linarith
    rw [add_min]
    exact le_min hbound_two hbound_deriv

/-- Section 4 deletion inequality for an edge `(.inl x, .inr y)` and any real exponent `r ≥ 1`,
with residual harmonic mean `harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1)`. -/
theorem harmonicMean_mul_fullLinkDensity_rpow_le_sub_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    {r : ℝ} (hr : 1 ≤ r) :
    harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ r ≤
      harmonicMean ((rightDeg J y : ℝ) - 1) ((leftDeg J x : ℝ) - 1) *
          (residualLinkDensity J x y) ^ r +
        min 2 (5 * r * (fullLinkDensity J x y) ^ (r - 1)) :=
  deletion_ineq_algebraic (rightDeg_pos_of_adj hxy) (leftDeg_pos_of_adj hxy)
    (residualLinkDensity_nonneg J x y) (fullLinkDensity_le_one J x y)
    (fullLinkDensity_eq_pivot hxy) (fun h ↦ residualLinkDensity_eq_zero_of_deg_eq_one hxy h) hr

/-- Section 4 deletion inequality with natural-number subtraction on the residual degrees. -/
theorem harmonicMean_mul_fullLinkDensity_rpow_le_nat_sub_one {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    {r : ℝ} (hr : 1 ≤ r) :
    harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ r ≤
      harmonicMean (rightDeg J y - 1 : ℕ) (leftDeg J x - 1 : ℕ) *
          (residualLinkDensity J x y) ^ r +
        min 2 (5 * r * (fullLinkDensity J x y) ^ (r - 1)) := by
  have hu1 : 1 ≤ rightDeg J y := rightDeg_pos_of_adj hxy
  have hv1 : 1 ≤ leftDeg J x := leftDeg_pos_of_adj hxy
  have hsub_u : ((rightDeg J y : ℝ) - 1) = ((rightDeg J y - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hu1, Nat.cast_one]
  have hsub_v : ((leftDeg J x : ℝ) - 1) = ((leftDeg J x - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hv1, Nat.cast_one]
  rw [← hsub_u, ← hsub_v]
  exact harmonicMean_mul_fullLinkDensity_rpow_le_sub_one hxy hr

/-- Section 4 deletion inequality for an edge `(.inl x, .inr y)` and any real exponent `r ≥ 1`,
expressed via `#(residualLeft J x y)` and `#(residualRight J x y)`. -/
theorem harmonicMean_mul_fullLinkDensity_rpow_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    {r : ℝ} (hr : 1 ≤ r) :
    harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ r ≤
      harmonicMean (#(residualLeft J x y)) (#(residualRight J x y)) *
          (residualLinkDensity J x y) ^ r +
        min 2 (5 * r * (fullLinkDensity J x y) ^ (r - 1)) := by
  rw [harmonicMean_residual_card_eq_sub_one hxy]
  exact harmonicMean_mul_fullLinkDensity_rpow_le_sub_one hxy hr

/-- Natural-number exponent specialization (`1 ≤ m`) of the Section 4 deletion inequality,
expressed directly in terms of `uncorrectedPotential m (residualLink J x y)`. -/
theorem harmonicMean_mul_fullLinkDensity_pow_le {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} {x : L} {y : R} (hxy : J.Adj (.inl x) (.inr y))
    {m : ℕ} (hm : 1 ≤ m) :
    harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ m ≤
      uncorrectedPotential m (residualLink J x y) +
        min 2 (5 * (m : ℝ) * (fullLinkDensity J x y) ^ (m - 1)) := by
  have h := harmonicMean_mul_fullLinkDensity_rpow_le hxy (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  rw [uncorrectedPotential_residualLink_eq]
  simpa [Real.rpow_natCast, ← Nat.cast_pred hm] using h

end DeletionInequality

end Papers.arxiv_2609_32937
