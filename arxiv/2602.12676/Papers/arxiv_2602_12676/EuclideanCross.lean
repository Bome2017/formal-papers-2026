module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three-Dimensional Euclidean Cross Product and Calculus Rules

Under standard Lean axioms, this module develops the three-dimensional Euclidean cross product
$u \times v$ on `EuclideanSpace ℝ (Fin 3)` together with its algebraic identities, scalar and
vector triple products, Lagrange norm identity, skew-symmetric matrix representation, continuous
bilinear map packaging, and Fréchet/time differentiation and $C^n$ regularity rules, supporting
the vector-calculus derivations in Section 2 of Changjian Xie, *"Semi-implicit Structure Preserving
Method for The Landau-Lifshitz Equation"* (`arXiv:2602.12676v1`, `draft1_simulation_v1.tex`).

## Main declarations

* `Papers.arxiv_2602_12676.inner_eq_dotProduct_ofLp`,
  `Papers.arxiv_2602_12676.norm_sq_eq_dotProduct_ofLp`: bridge lemmas identifying the real
  Euclidean inner product and squared norm on `EuclideanSpace ℝ (Fin 3)` with the three-component
  dot product on `Fin 3 → ℝ`.
* `Papers.arxiv_2602_12676.euclidCross`, `Papers.arxiv_2602_12676.euclidCross_def`,
  `Papers.arxiv_2602_12676.ofLp_euclidCross`,
  `Papers.arxiv_2602_12676.euclidCross_apply_zero`,
  `Papers.arxiv_2602_12676.euclidCross_apply_one`,
  `Papers.arxiv_2602_12676.euclidCross_apply_two`: definition and coordinate formulas for the
  cross product on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2602_12676.euclidCross_self`,
  `Papers.arxiv_2602_12676.euclidCross_zero_left`,
  `Papers.arxiv_2602_12676.euclidCross_zero_right`,
  `Papers.arxiv_2602_12676.euclidCross_anticomm`,
  `Papers.arxiv_2602_12676.euclidCross_add_left`,
  `Papers.arxiv_2602_12676.euclidCross_add_right`,
  `Papers.arxiv_2602_12676.euclidCross_sub_left`,
  `Papers.arxiv_2602_12676.euclidCross_sub_right`,
  `Papers.arxiv_2602_12676.euclidCross_smul_left`,
  `Papers.arxiv_2602_12676.euclidCross_smul_right`,
  `Papers.arxiv_2602_12676.euclidCross_neg_left`,
  `Papers.arxiv_2602_12676.euclidCross_neg_right`: skew-symmetry and real bilinearity of
  `euclidCross`.
* `Papers.arxiv_2602_12676.inner_euclidCross_self_left`,
  `Papers.arxiv_2602_12676.inner_euclidCross_self_right`,
  `Papers.arxiv_2602_12676.inner_self_euclidCross_left`,
  `Papers.arxiv_2602_12676.inner_self_euclidCross_right`,
  `Papers.arxiv_2602_12676.inner_euclidCross_left`,
  `Papers.arxiv_2602_12676.euclidCross_euclidCross`,
  `Papers.arxiv_2602_12676.inner_euclidCross_euclidCross_right`,
  `Papers.arxiv_2602_12676.norm_euclidCross_sq`,
  `Papers.arxiv_2602_12676.norm_euclidCross_le`,
  `Papers.arxiv_2602_12676.ofLp_euclidCross_eq_crossProductMatrix_mulVec`: orthogonality, scalar
  and vector triple products, Gilbert damping inner-product identity, Lagrange's identity, norm
  submultiplicativity, and skew-symmetric matrix representation.
* `Papers.arxiv_2602_12676.euclidCrossCLM`, `Papers.arxiv_2602_12676.euclidCrossCLM_apply`,
  `Papers.arxiv_2602_12676.hasFDerivAt_euclidCross`,
  `Papers.arxiv_2602_12676.hasDerivAt_euclidCross`,
  `Papers.arxiv_2602_12676.differentiableAt_euclidCross`,
  `Papers.arxiv_2602_12676.differentiable_euclidCross`,
  `Papers.arxiv_2602_12676.contDiff_euclidCross`,
  `Papers.arxiv_2602_12676.contDiffAt_euclidCross`: continuous bilinear map packaging, Fréchet
  and one-dimensional product rules, differentiability, and $C^n$ smoothness.

## Source correspondence

* Vector triple product $a \times (b \times c) = (a \cdot c) b - (a \cdot b) c$
  (`draft1_simulation_v1.tex`, Section 2, line 166):
  `Papers.arxiv_2602_12676.euclidCross_euclidCross`.
* Orthogonality $m \cdot \partial_t m = 0$ and Gilbert damping inner-product simplification
  (`draft1_simulation_v1.tex`, Section 2, lines 163--170):
  `Papers.arxiv_2602_12676.inner_euclidCross_self_left`,
  `Papers.arxiv_2602_12676.inner_euclidCross_euclidCross_right`,
  `Papers.arxiv_2602_12676.hasDerivAt_euclidCross`.

## Formalization Notes

* None. All three-dimensional Euclidean cross-product identities and calculus rules used in
  Section 2 of `draft1_simulation_v1.tex` (`arXiv:2602.12676v1`) hold verbatim as stated.
-/

public section

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_12676

/-- Identification of the real Euclidean inner product on `EuclideanSpace ℝ (Fin 3)` with the
three-component dot product on `Fin 3 → ℝ`. -/
theorem inner_eq_dotProduct_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    vec3_dotProduct]
  ring

/-- Identification of the squared Euclidean norm on `EuclideanSpace ℝ (Fin 3)` with the self
dot product on `Fin 3 → ℝ`. -/
theorem norm_sq_eq_dotProduct_ofLp (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]

/-- The cross product $u \times v$ on three-dimensional real Euclidean space
`EuclideanSpace ℝ (Fin 3)`, transported from `crossProduct` (`⨯₃`) on `Fin 3 → ℝ`. -/
noncomputable def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Definitional unfolding of `euclidCross` in terms of `crossProduct` on `Fin 3 → ℝ`. -/
theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  rfl

@[simp, grind =]
theorem ofLp_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (euclidCross u v) = WithLp.ofLp u ⨯₃ WithLp.ofLp v := by
  rfl

@[simp, grind =]
theorem euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  rfl

@[simp, grind =]
theorem euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  rfl

@[simp, grind =]
theorem euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  rfl

@[simp]
theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u u = 0 := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

@[simp]
theorem euclidCross_zero_left (v : EuclideanSpace ℝ (Fin 3)) : euclidCross 0 v = 0 := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

@[simp]
theorem euclidCross_zero_right (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u 0 = 0 := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

/-- Skew-symmetry $u \times v = -(v \times u)$ on `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = -euclidCross v u := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_euclidCross, WithLp.ofLp_neg, ofLp_euclidCross, cross_anticomm]

/-- Left additivity of `euclidCross`. -/
theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

/-- Right additivity of `euclidCross`. -/
theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

/-- Left subtraction distributivity of `euclidCross`. -/
theorem euclidCross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ - u₂) v = euclidCross u₁ v - euclidCross u₂ v := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

/-- Right subtraction distributivity of `euclidCross`. -/
theorem euclidCross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ - v₂) = euclidCross u v₁ - euclidCross u v₂ := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

/-- Left scalar linearity of `euclidCross`. -/
theorem euclidCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) v = c • euclidCross u v := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

/-- Right scalar linearity of `euclidCross`. -/
theorem euclidCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • v) = c • euclidCross u v := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

@[simp]
theorem euclidCross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (-u) v = -euclidCross u v := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

@[simp]
theorem euclidCross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (-v) = -euclidCross u v := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_euclidCross]

@[simp]
theorem inner_euclidCross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct_ofLp, ofLp_euclidCross, dot_self_cross]

@[simp]
theorem inner_euclidCross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct_ofLp, ofLp_euclidCross, dot_cross_self]

@[simp]
theorem inner_self_euclidCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclidCross_self_left]

@[simp]
theorem inner_self_euclidCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclidCross_self_right]

/-- Cyclic invariance of the scalar triple product $\langle a \times b, c \rangle =
\langle a, b \times c \rangle$. -/
theorem inner_euclidCross_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross a b, c⟫_ℝ = ⟪a, euclidCross b c⟫_ℝ := by
  rw [real_inner_comm, inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, ofLp_euclidCross,
    ofLp_euclidCross, triple_product_permutation]

/-- **Vector triple product identity**: $a \times (b \times c) = \langle a, c \rangle b -
\langle a, b \rangle c$. -/
theorem euclidCross_euclidCross (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a (euclidCross b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_euclidCross, ofLp_euclidCross, cross_cross_eq_smul_sub_smul',
    inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, dotProduct_comm (WithLp.ofLp b)]
  rfl

/-- **Gilbert damping inner-product identity**: $\langle a \times (a \times b), b \rangle =
-\|a \times b\|_2^2$. -/
theorem inner_euclidCross_euclidCross_right (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross a (euclidCross a b), b⟫_ℝ = -‖euclidCross a b‖ ^ 2 := by
  rw [euclidCross_anticomm a (euclidCross a b), inner_neg_left, inner_euclidCross_left,
    real_inner_self_eq_norm_sq]

/-- **Lagrange's identity** on `EuclideanSpace ℝ (Fin 3)`:
$\|a \times b\|_2^2 = \|a\|_2^2 \|b\|_2^2 - \langle a, b \rangle^2$. -/
theorem norm_euclidCross_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [norm_sq_eq_dotProduct_ofLp, norm_sq_eq_dotProduct_ofLp, norm_sq_eq_dotProduct_ofLp,
    inner_eq_dotProduct_ofLp, ofLp_euclidCross, cross_dot_cross,
    dotProduct_comm (WithLp.ofLp b) (WithLp.ofLp a)]
  ring

/-- Submultiplicativity of the Euclidean cross product: $\|a \times b\|_2 \le \|a\|_2 \|b\|_2$. -/
theorem norm_euclidCross_le (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_euclidCross_sq, mul_pow]
  linarith [sq_nonneg ⟪a, b⟫_ℝ]

/-- Matrix representation of `euclidCross` via the skew-symmetric hat map
`TauCeti.crossProductMatrix`. -/
theorem ofLp_euclidCross_eq_crossProductMatrix_mulVec (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (euclidCross u v) =
      TauCeti.crossProductMatrix ℝ (WithLp.ofLp u) *ᵥ WithLp.ofLp v :=
  (TauCeti.crossProductMatrix_mulVec (WithLp.ofLp u) (WithLp.ofLp v)).symm

/-- The 3D Euclidean cross product packaged as a continuous bilinear map on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclidCrossCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ euclidCross euclidCross_add_left euclidCross_smul_left
      euclidCross_add_right euclidCross_smul_right)
    1 fun a b ↦ by rw [one_mul]; exact norm_euclidCross_le a b

@[simp, grind =]
theorem euclidCrossCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCrossCLM u v = euclidCross u v := by
  rfl

/-- Product rule for the Fréchet derivative of `euclidCross`. -/
theorem hasFDerivAt_euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} {f' g' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ euclidCross (f y) (g y))
      (euclidCrossCLM.precompR E (f x) g' + euclidCrossCLM.precompL E f' (g x)) x :=
  euclidCrossCLM.hasFDerivAt_of_bilinear hf hg

/-- Product rule for the time derivative of `euclidCross`. -/
theorem hasDerivAt_euclidCross {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ euclidCross (f s) (g s))
      (euclidCross (f t) g' + euclidCross f' (g t)) t := by
  simpa using (hasFDerivAt_euclidCross hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt

/-- Pointwise Fréchet differentiability of `euclidCross` composed with differentiable maps. -/
theorem differentiableAt_euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ euclidCross (f y) (g y)) x :=
  (hasFDerivAt_euclidCross hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

/-- Fréchet differentiability of `euclidCross` composed with differentiable maps. -/
theorem differentiable_euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x ↦ euclidCross (f x) (g x)) :=
  fun x ↦ differentiableAt_euclidCross (hf x) (hg x)

/-- Smoothness of `euclidCross` composed with `C^n` maps. -/
theorem contDiff_euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ euclidCross (f x) (g x)) :=
  euclidCrossCLM.isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

/-- Pointwise `C^n` regularity of `euclidCross` composed with `C^n` maps. -/
theorem contDiffAt_euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ euclidCross (f y) (g y)) x :=
  euclidCrossCLM.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.prodMk hg)

end Papers.arxiv_2602_12676
