module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "On the involution preserving properties of semi-discrete Active Flux methods on simplex",
   arXiv:2610.04349, https://arxiv.org/abs/2610.04349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04349.Approximation

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cubic ($k = 3$) Explicit Dual Moment Basis for Active Flux Triangles

Formalization of the explicit cubic ($k = 3$) dual interior moment basis from Section 2
(`paperV5.tex`, lines 265–275) and Appendix A (`\ref{app:lemma}`, lines 815–823) of Abgrall, Liu,
and Ricchiuto (`arXiv:2610.04349`), proved under standard Lean axioms.
-/

open MeasureTheory

@[expose] public section

namespace Papers.arxiv_2610_04349

section CubicDualMoments

/-- Exact `3 × 3` bubble-weighted moment Gram matrix
`A_{ij} = |T|⁻¹ ∫_T b_T(x) λ_i(x) λ_j(x) dx` at order `k = 3`, equal to
`(2 / 5040) * [[6, 4, 4], [4, 6, 4], [4, 4, 6]]` (`1 / 420` on diagonal, `1 / 630` off-diagonal).
-/
noncomputable def cubicBubbleMomentMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 420 : ℝ) else (1 / 630 : ℝ)

theorem cubicBubbleMomentMatrix_def (i j : Fin 3) :
    cubicBubbleMomentMatrix i j = if i = j then (1 / 420 : ℝ) else (1 / 630 : ℝ) := rfl

/-- Every triangle `T` realizes `cubicBubbleMomentMatrix` as its exact degree-`3` bubble-weighted
barycentric moment Gram matrix. -/
theorem inv_triArea_mul_integral_triBubble_mul_barycentricCoord_eq_matrix
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    (FiniteElement.triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          FiniteElement.triBubble T x * FiniteElement.barycentricCoord T i x *
            FiniteElement.barycentricCoord T j x =
      cubicBubbleMomentMatrix i j := by
  rw [cubicBubbleMomentMatrix_def]
  exact FiniteElement.inv_triArea_mul_integral_triBubble_mul_barycentricCoord T i j

/-- The `1 / 6!` Gram matrix written in `paperV5.tex`, Appendix A (`\ref{app:lemma}`, line 816). -/
noncomputable def paperCubicMomentMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 720 : ℝ) • Matrix.of fun i j : Fin 3 ↦ if i = j then (6 : ℝ) else 4

/-- Exact scaling relation `cubicBubbleMomentMatrix = (2 / 7) • paperCubicMomentMatrix`
(`2 / 7! = (2 / 7) * (1 / 6!)`). -/
theorem cubicBubbleMomentMatrix_eq_two_sevenths_smul_paperCubicMomentMatrix :
    cubicBubbleMomentMatrix = (2 / 7 : ℝ) • paperCubicMomentMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cubicBubbleMomentMatrix, paperCubicMomentMatrix] <;> norm_num

/-- Exact dual moment basis coefficients `(900, -360, -360)` solving
`cubicBubbleMomentMatrix *ᵥ X = e_j`. -/
def cubicDualCoeff (j i : Fin 3) : ℝ :=
  if i = j then 900 else -360

theorem cubicDualCoeff_def (j i : Fin 3) :
    cubicDualCoeff j i = if i = j then 900 else -360 := rfl

/-- Exact `k = 3` dual interior moment basis polynomials
`φ_{e_j}(x) = b_T(x) (900 λ_j(x) - 360 ∑_{i ≠ j} λ_i(x))` (`paperV5.tex`, lines 266–268). -/
noncomputable def cubicDualMomentPoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  FiniteElement.triBubble T x *
    ∑ i : Fin 3, cubicDualCoeff j i * FiniteElement.barycentricCoord T i x

theorem cubicDualMomentPoly_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    cubicDualMomentPoly T j x =
      FiniteElement.triBubble T x *
        ∑ i : Fin 3, cubicDualCoeff j i * FiniteElement.barycentricCoord T i x := rfl

/-- Each `cubicDualMomentPoly T j` belongs to `afPolySpace T 3`. -/
theorem cubicDualMomentPoly_mem_afPolySpace
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : Fin 3) :
    cubicDualMomentPoly T j ∈ afPolySpace T 3 := by
  have hsum : cubicDualMomentPoly T j =
      ∑ i : Fin 3, cubicDualCoeff j i • afBubbleGenerator T (Pi.single i 1) := by
    ext x
    rw [cubicDualMomentPoly_def, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, afBubbleGenerator_def,
      FiniteElement.barycentricMonomial_single_one]
    ring
  rw [hsum, afPolySpace_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
  have hmem : Pi.single i 1 ∈ afMomentIndexSet 3 := by
    rw [mem_afMomentIndexSet_iff, afMomentDegree_of_two_lt (by decide), Fin.sum_univ_three]
    fin_cases i <;> decide
  exact Submodule.subset_span ⟨⟨Pi.single i 1, hmem⟩, rfl⟩

/-- Each `cubicDualMomentPoly T j` vanishes along all boundary edges of `T`. -/
@[simp, grind =]
theorem cubicDualMomentPoly_edgeParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j r : Fin 3) (t : ℝ) :
    cubicDualMomentPoly T j (FiniteElement.edgeParam T r t) = 0 := by
  rw [cubicDualMomentPoly_def, FiniteElement.triBubble_edgeParam, zero_mul]

/-- **Kronecker delta property of the exact `k = 3` dual moment basis**:
`|T|⁻¹ ∫_T λ_i(x) φ_{e_j}(x) dx = δ_{ij}` for every planar triangle `T`. -/
theorem inv_triArea_mul_integral_barycentricCoord_mul_cubicDualMomentPoly
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    (FiniteElement.triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          FiniteElement.barycentricCoord T i x * cubicDualMomentPoly T j x =
      if i = j then 1 else 0 := by
  have hcont_b : Continuous (FiniteElement.triBubble T) := by
    rw [show FiniteElement.triBubble T = FiniteElement.barycentricMonomial T (fun _ ↦ 1) from
      funext (FiniteElement.triBubble_eq_barycentricMonomial T)]
    exact FiniteElement.continuous_barycentricMonomial T (fun _ ↦ 1)
  have hcont_l (r : Fin 3) : Continuous (FiniteElement.barycentricCoord T r) := by
    rw [show (FiniteElement.barycentricCoord T r : EuclideanSpace ℝ (Fin 2) → ℝ) =
        FiniteElement.barycentricMonomial T (Pi.single r 1) from
      funext fun x ↦ (FiniteElement.barycentricMonomial_single_one T r x).symm]
    exact FiniteElement.continuous_barycentricMonomial T (Pi.single r 1)
  have hterm (r : Fin 3) :
      IntegrableOn (fun x ↦ cubicDualCoeff j r *
        (FiniteElement.triBubble T x * FiniteElement.barycentricCoord T i x *
          FiniteElement.barycentricCoord T r x)) T.closedSimplex :=
    (continuous_const.mul ((hcont_b.mul (hcont_l i)).mul
      (hcont_l r))).continuousOn.integrableOn_compact T.isCompact_closedSimplex
  have hfun : (fun x ↦ FiniteElement.barycentricCoord T i x * cubicDualMomentPoly T j x) =
      fun x ↦ ∑ r : Fin 3, cubicDualCoeff j r *
        (FiniteElement.triBubble T x * FiniteElement.barycentricCoord T i x *
          FiniteElement.barycentricCoord T r x) := by
    ext x
    simp only [cubicDualMomentPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfun]
  simp_rw [Fin.sum_univ_three]
  rw [integral_add
      (f := fun x ↦ cubicDualCoeff j 0 * (FiniteElement.triBubble T x *
          FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T 0 x) +
        cubicDualCoeff j 1 * (FiniteElement.triBubble T x *
          FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T 1 x))
      (g := fun x ↦ cubicDualCoeff j 2 * (FiniteElement.triBubble T x *
          FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T 2 x))
      ((hterm 0).add (hterm 1)) (hterm 2),
    integral_add
      (f := fun x ↦ cubicDualCoeff j 0 * (FiniteElement.triBubble T x *
          FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T 0 x))
      (g := fun x ↦ cubicDualCoeff j 1 * (FiniteElement.triBubble T x *
          FiniteElement.barycentricCoord T i x * FiniteElement.barycentricCoord T 1 x))
      (hterm 0) (hterm 1),
    mul_add, mul_add]
  have hrow : ∀ r : Fin 3, (FiniteElement.triArea T)⁻¹ *
      ∫ x in T.closedSimplex, cubicDualCoeff j r *
        (FiniteElement.triBubble T x * FiniteElement.barycentricCoord T i x *
          FiniteElement.barycentricCoord T r x) =
      cubicDualCoeff j r * cubicBubbleMomentMatrix i r := fun r ↦ by
    rw [integral_const_mul, ← mul_assoc, mul_comm (FiniteElement.triArea T)⁻¹, mul_assoc,
      inv_triArea_mul_integral_triBubble_mul_barycentricCoord_eq_matrix T i r]
  rw [hrow 0, hrow 1, hrow 2]
  fin_cases i <;> fin_cases j <;>
    simp [cubicDualCoeff, cubicBubbleMomentMatrix] <;> norm_num

/-- **Sum of the three `k = 3` dual moment basis polynomials** (`paperV5.tex`, line 274):
`φ_{(1,0,0)} + φ_{(0,1,0)} + φ_{(0,0,1)} = 180 b_T = 3 φ̄`. -/
theorem sum_cubicDualMomentPoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, cubicDualMomentPoly T j x = 180 * FiniteElement.triBubble T x := by
  simp only [cubicDualMomentPoly_def, ← Finset.mul_sum, Fin.sum_univ_three, cubicDualCoeff_def]
  have hsum := FiniteElement.sum_barycentricCoord T x
  rw [Fin.sum_univ_three] at hsum
  calc
    FiniteElement.triBubble T x *
        ((900 * FiniteElement.barycentricCoord T 0 x +
            -360 * FiniteElement.barycentricCoord T 1 x +
            -360 * FiniteElement.barycentricCoord T 2 x) +
          (-360 * FiniteElement.barycentricCoord T 0 x +
            900 * FiniteElement.barycentricCoord T 1 x +
            -360 * FiniteElement.barycentricCoord T 2 x) +
          (-360 * FiniteElement.barycentricCoord T 0 x +
            -360 * FiniteElement.barycentricCoord T 1 x +
            900 * FiniteElement.barycentricCoord T 2 x))
      = FiniteElement.triBubble T x *
          (180 * (FiniteElement.barycentricCoord T 0 x +
            FiniteElement.barycentricCoord T 1 x +
            FiniteElement.barycentricCoord T 2 x)) := by ring
    _ = 180 * FiniteElement.triBubble T x := by rw [hsum]; ring

/-- The unscaled cubic moment polynomial from `paperV5.tex`, Appendix A (`\ref{app:lemma}`,
line 821), obtained by multiplying `cubicDualMomentPoly T j` by `2 / 7` (coefficients
`(1800 / 7, -720 / 7, -720 / 7)`). -/
noncomputable def cubicPaperMomentPoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 / 7 : ℝ) * cubicDualMomentPoly T j x

/-- **Errata counterexample (`paperV5.tex`, Appendix A `\ref{app:lemma}`, lines 816–822)**:
on every nondegenerate planar triangle `T` (for instance `FiniteElement.refTriangle2D`), the
unscaled polynomial `cubicPaperMomentPoly T j` with coefficients `(1800 / 7, -720 / 7, -720 / 7)`
has `j`-th barycentric moment `2 / 7 ≠ 1`. -/
theorem cubicPaperMomentPoly_moment_ne_one
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : Fin 3) :
    (FiniteElement.triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          FiniteElement.barycentricCoord T j x * cubicPaperMomentPoly T j x = 2 / 7 ∧
      (FiniteElement.triArea T)⁻¹ *
        ∫ x in T.closedSimplex,
          FiniteElement.barycentricCoord T j x * cubicPaperMomentPoly T j x ≠ 1 := by
  have hfun : (fun x ↦ FiniteElement.barycentricCoord T j x * cubicPaperMomentPoly T j x) =
      fun x ↦ (2 / 7 : ℝ) *
        (FiniteElement.barycentricCoord T j x * cubicDualMomentPoly T j x) := by
    ext x; dsimp [cubicPaperMomentPoly]; ring
  rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (FiniteElement.triArea T)⁻¹, mul_assoc,
    inv_triArea_mul_integral_barycentricCoord_mul_cubicDualMomentPoly T j j,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
  exact ⟨rfl, by norm_num⟩

end CubicDualMoments

end Papers.arxiv_2610_04349
