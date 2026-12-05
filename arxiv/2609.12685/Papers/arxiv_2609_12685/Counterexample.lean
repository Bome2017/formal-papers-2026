module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Segal, "Self-dual sets up to a
   translation: a negative answer to Milman's question", arXiv:2609.12685,
   https://arxiv.org/abs/2609.12685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.PolarSection
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2609_12685.CircleOrbit
import Papers.arxiv_2609_12685.PlanarConstruction
import Papers.arxiv_2609_12685.PlanarPolygon
import Papers.arxiv_2609_12685.Revolution

/-!
# General-Dimension Self-Dual Bodies up to Translation and Dual-Sum Counterexamples

This module combines the planar infinite inscribed polygon $K_\alpha$ (`PlanarPolygon`,
`PlanarConstruction`) with the body-of-revolution construction (`Revolution`) to establish the
general-dimension counterexamples of Alex Segal, *Self-dual sets up to a translation: a negative
answer to Milman's question* (`arXiv:2609.12685`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Self-dual bodies up to an arbitrary nonzero shift (`exists_ne_convexBody_polarBody_eq_vadd`)**:
  for every $n \ge 2$ and every nonzero vector $s \in \mathbb{R}^n$, there exist distinct convex
  bodies $K_1, K_2 \in \mathcal{K}^n$ containing the origin in their interiors such that
  $K_1^\circ = K_1 - s$ and $K_2^\circ = K_2 - s$.
- **Non-uniqueness for $K + T = K^\circ + T^\circ$ (`exists_ne_polarBody_add_eq_add_polarBody`)**:
  for every $n \ge 2$, setting $K = K_1$ and $T = K_2^\circ$ produces convex bodies
  $K, T \in \mathcal{K}^n$ with $K \ne T^\circ$ and $K + T = K^\circ + T^\circ$.

## Source correspondence

- `\label{thm-main1}`: `exists_ne_convexBody_polarBody_eq_vadd`.
- Section 1, lines 118–121 (counterexample to `\eqref{eq:main}`):
  `exists_ne_polarBody_add_eq_add_polarBody`.
-/

namespace Papers.arxiv_2609_12685

public section

open Set
open scoped Pointwise

private lemma isAxisSymmetric2_infPolygonBody {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsAxisSymmetric2 ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isAxisSymmetric2_iff]
  intro x hx
  have hrefl :
      EuclideanSpace.single (0 : Fin 2) (x 0) - EuclideanSpace.single (1 : Fin 2) (x 1) =
        axisReflect2 x := by
    ext i; fin_cases i <;> simp
  rw [hrefl, ← axisReflect2_image_infPolygonBody hm hα]
  exact ⟨x, hx, rfl⟩

/-- Self-dual convex bodies up to an arbitrary nonzero translation: for every
`2 ≤ n` and every nonzero vector `s ∈ ℝⁿ`, there exist distinct convex bodies `K₁ ≠ K₂` containing
the origin in their interiors such that `K₁ᵒ = K₁ - s` and `K₂ᵒ = K₂ - s`. -/
theorem exists_ne_convexBody_polarBody_eq_vadd {n : ℕ} (hn : 2 ≤ n)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    ∃ (K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (hK₁0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₁ : Set _))
      (hK₂0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₂ : Set _)),
      K₁ ≠ K₂ ∧ K₁.polarBody hK₁0 = (-s) +ᵥ K₁ ∧ K₂.polarBody hK₂0 = (-s) +ᵥ K₂ := by
  have hm : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hα2 : 0 < Real.sqrt (orbitMultiplier ‖s‖) :=
    Real.sqrt_pos.mpr (orbitMultiplier_pos hm)
  refine exists_ne_convexBody_polarBody_eq_vadd_of_planar hn
    ⟨infPolygonBody hm zero_lt_one, infPolygonBody hm hα2,
      zero_mem_interior_infPolygonBody hm zero_lt_one,
      zero_mem_interior_infPolygonBody hm hα2,
      isAxisSymmetric2_infPolygonBody hm zero_lt_one,
      isAxisSymmetric2_infPolygonBody hm hα2,
      infPolygonBody_one_ne_sqrt_multiplier hm,
      polarBody_infPolygonBody_eq hm zero_lt_one,
      polarBody_infPolygonBody_eq hm hα2⟩

/-- Negative answer to Milman's question on `K + T = Kᵒ + Tᵒ` (Section 1, lines 118–121): for
every `2 ≤ n`, there exist convex bodies `K, T` containing the origin in their interiors such that
`K ≠ Tᵒ` and `K + T = Kᵒ + Tᵒ`. -/
theorem exists_ne_polarBody_add_eq_add_polarBody {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K T : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
      (hT0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (T : Set _)),
      K ≠ T.polarBody hT0 ∧ K + T = K.polarBody hK0 + T.polarBody hT0 := by
  let s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hs : s ≠ 0 := by
    intro h
    have h0 : s ⟨0, by omega⟩ = 0 := by simp [h]
    simp [s] at h0
  obtain ⟨K₁, K₂, hK₁0, hK₂0, hne, hpol₁, hpol₂⟩ :=
    exists_ne_convexBody_polarBody_eq_vadd hn hs
  let T : ConvexBody (EuclideanSpace ℝ (Fin n)) := K₂.polarBody hK₂0
  have hT0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (T : Set _) :=
    K₂.zero_mem_interior_polarBody hK₂0
  have hT_pol : T.polarBody hT0 = K₂ := K₂.polarBody_polarBody hK₂0
  refine ⟨K₁, T, hK₁0, hT0, ?_, ?_⟩
  · rw [hT_pol]
    exact hne
  · rw [hpol₁, hT_pol]
    dsimp only [T]
    rw [hpol₂]
    apply ConvexBody.ext
    ext z
    simp only [ConvexBody.coe_add, ConvexBody.coe_vadd, mem_add,
      mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨(-s) + x, ?_, s + y, hy, ?_⟩
      · have : s + ((-s) + x) = x := by abel
        rwa [this]
      · abel
    · rintro ⟨u, hu, w, hw, rfl⟩
      refine ⟨s + u, hu, (-s) + w, ?_, ?_⟩
      · have : s + ((-s) + w) = w := by abel
        rwa [this]
      · abel

end

end Papers.arxiv_2609_12685
