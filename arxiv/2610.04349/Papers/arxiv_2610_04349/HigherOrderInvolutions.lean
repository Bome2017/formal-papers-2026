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

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Stokes
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Assembly
public import Papers.arxiv_2610_04349.Approximation
public import Papers.arxiv_2610_04349.Discretization
public import Papers.arxiv_2610_04349.DiscreteInvolutions

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order (`k ≥ 3`) Discrete Curl and Divergence Involutions

Formalization of Section 4.1 (`\eqref{eq:grad_mom1}`, `\eqref{eq:grad_mom2}`, Proposition
`\ref{prop:curlHO}`, Remark `\ref{rem:3d}`) and Section 4.2 (Proposition `\ref{prop:divHO}`) of
R. Abgrall, Y. Liu, and M. Ricchiuto, *"On the involution preserving properties of semi-discrete
Active Flux methods on simplex"* (`arXiv:2610.04349`, `paperV5.tex`),
proved under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. **Moment-gradient decompositions (`\eqref{eq:grad_mom1}`, `\eqref{eq:grad_mom2}`)**:
   for `k ≥ 3` and any multi-index `μ : Fin 3 → ℕ` with `|μ| = k - 1`, explicit expansion of
   `∇(λ^μ)` and `(∇(λ^μ))^⊥` as linear combinations of degree-`(k - 2)` barycentric monomials
   `λ^ν` (`ν ∈ afMomentIndexSet k`) with constant vector coefficients `gradMomentCoeff T μ ν` and
   `perpGradMomentCoeff T μ ν`, reducing `|T|⁻¹ ∫_T p ∇(λ^μ)` and `|T|⁻¹ ∫_T p (∇(λ^μ))^⊥` to
   linear combinations of the Active Flux interior moments `afMomentDoF T k ν p`.
2. **Higher-order acoustic curl involution (Proposition `\ref{prop:curlHO}`)**:
   local single-triangle moment evolution reduction to boundary tangential derivatives, global
   edge cancellation across conformal triangulations for continuous piecewise degree-`(k - 1)`
   test functions vanishing on boundary edges (including all vertex modes, interior-edge bubble
   modes, and cell bubble modes), `HasDerivAt` ODE time invariance, and triviality of the weak
   discrete curl rate `ωDot = 0` via nonsingularity of the degree-`(k - 2)` barycentric moment
   pairing.
3. **Higher-order Maxwell divergence involution (Proposition `\ref{prop:divHO}`)**:
   local single-triangle moment evolution reduction, global edge cancellation, `HasDerivAt` ODE
   time invariance, and triviality of the weak discrete divergence rate `δDot = 0`.
4. **Simplicial involution count formulas (Remark `\ref{rem:3d}`)**:
   exact counts `3 + 3 * (k - 2)` on triangles (`k > 2`) and
   `4 + 6 * max (k - 2) 0 + 4 * max (k - 3) 0` on tetrahedra.

## Main declarations

* `Papers.arxiv_2610_04349.gradMomentCoeff`,
  `Papers.arxiv_2610_04349.perpGradMomentCoeff`,
  `Papers.arxiv_2610_04349.gradient_barycentricMonomial_eq_sum_momentIndex`,
  `Papers.arxiv_2610_04349.perpGrad2D_barycentricMonomial_eq_sum_momentIndex`,
  `Papers.arxiv_2610_04349.inv_triArea_mul_integral_gradient_barycentricMonomial_mul`,
  `Papers.arxiv_2610_04349.inv_triArea_mul_integral_perpGrad2D_barycentricMonomial_mul`.
* `Papers.arxiv_2610_04349.IsSemiDiscreteAcousticMomentUpdate`,
  `Papers.arxiv_2610_04349.IsSemiDiscreteMaxwellMomentUpdate`,
  `Papers.arxiv_2610_04349.scaledBezierMonomial`,
  `Papers.arxiv_2610_04349.higherOrderDiscreteCurl_rate_eq_zero`,
  `Papers.arxiv_2610_04349.weakDiscreteCurl_rate_eq_zero`,
  `Papers.arxiv_2610_04349.hasDerivAt_higherOrderCurlPairing_zero`,
  `Papers.arxiv_2610_04349.higherOrderCurlPairing_const`.
* `Papers.arxiv_2610_04349.higherOrderDiscreteDiv_rate_eq_zero`,
  `Papers.arxiv_2610_04349.weakDiscreteDiv_rate_eq_zero`,
  `Papers.arxiv_2610_04349.hasDerivAt_higherOrderDivPairing_zero`,
  `Papers.arxiv_2610_04349.higherOrderDivPairing_const`.
* `Papers.arxiv_2610_04349.triBoundaryInvolutionCount`,
  `Papers.arxiv_2610_04349.tetBoundaryInvolutionCount`.

## Source correspondence

* `paperV5.tex`:
  * Section 4.1 (`lines 461–531`), `\eqref{eq:grad_mom1}`, `\eqref{eq:grad_mom2}`, Proposition
    `\ref{prop:curlHO}`: `gradMomentCoeff`, `perpGradMomentCoeff`,
    `gradient_barycentricMonomial_eq_sum_momentIndex`,
    `perpGrad2D_barycentricMonomial_eq_sum_momentIndex`,
    `inv_triArea_mul_integral_gradient_barycentricMonomial_mul`,
    `inv_triArea_mul_integral_perpGrad2D_barycentricMonomial_mul`,
    `IsSemiDiscreteAcousticMomentUpdate`, `scaledBezierMonomial`,
    `higherOrderDiscreteCurl_rate_eq_zero`, `weakDiscreteCurl_rate_eq_zero`,
    `hasDerivAt_higherOrderCurlPairing_zero`, `higherOrderCurlPairing_const`.
  * Section 4.1 (`lines 535–539`), Remark `\ref{rem:3d}`: `triBoundaryInvolutionCount`,
    `tetBoundaryInvolutionCount`.
  * Section 4.2 (`lines 587–618`), Proposition `\ref{prop:divHO}`:
    `IsSemiDiscreteMaxwellMomentUpdate`, `higherOrderDiscreteDiv_rate_eq_zero`,
    `weakDiscreteDiv_rate_eq_zero`, `hasDerivAt_higherOrderDivPairing_zero`,
    `higherOrderDivPairing_const`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04349

open Finset Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Topology

private lemma integrableOn_and_integral_finset_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → E} {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A ∧
      ∫ x in A, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_a := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]
      exact hint_a.add hint_s
    · simp only [Finset.sum_insert ha]
      rw [integral_add (f := f a) (g := fun x ↦ ∑ i ∈ s, f i x) hint_a hint_s, heq_s]

/-! ### 1. Moment-Gradient Decompositions (`\eqref{eq:grad_mom1}` & `\eqref{eq:grad_mom2}`) -/

section MomentGradients

/-- Constant vector coefficients `a_{μ, ν}` in the moment-gradient decomposition
`∇(λ^μ) = ∑_{ν ∈ ℐ_k} λ^ν a_{μ, ν}` (`paperV5.tex`, `\eqref{eq:grad_mom1}`, line 468). -/
noncomputable def gradMomentCoeff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ ν : Fin 3 → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin 3,
    if FiniteElement.subOneMultiIndex μ i = ν then
      (μ i : ℝ) • FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
    else 0

/-- Constant perpendicular vector coefficients `b_{μ, ν}` in the moment-curl decomposition
`(∇(λ^μ))^⊥ = ∑_{ν ∈ ℐ_k} λ^ν b_{μ, ν}` (`paperV5.tex`, `\eqref{eq:grad_mom2}`, line 479). -/
noncomputable def perpGradMomentCoeff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ ν : Fin 3 → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (gradMomentCoeff T μ ν)

theorem gradMomentCoeff_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ ν : Fin 3 → ℕ) :
    gradMomentCoeff T μ ν =
      ∑ i : Fin 3,
        if FiniteElement.subOneMultiIndex μ i = ν then
          (μ i : ℝ) • FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
        else 0 := rfl

theorem perpGradMomentCoeff_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ ν : Fin 3 → ℕ) :
    perpGradMomentCoeff T μ ν =
      EuclideanSpace.rotQuarterFinTwoₗᵢ (gradMomentCoeff T μ ν) := rfl

private lemma subOneMultiIndex_mem_afMomentIndexSet {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1) {i : Fin 3} (hi : μ i ≠ 0) :
    FiniteElement.subOneMultiIndex μ i ∈ afMomentIndexSet k := by
  rw [mem_afMomentIndexSet_iff, afMomentDegree_of_two_lt hk, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hμ
  revert hi
  fin_cases i <;> intro hi <;> dsimp only at hi ⊢ <;> simp at hi ⊢ <;> omega

/-- **Exact degree-lowering gradient expansion on `afMomentIndexSet k`**: for `2 < k` and
`∑ i, μ i = k - 1`, `∇(λ^μ)(x) = ∑_{ν ∈ ℐ_k} λ^ν(x) gradMomentCoeff T μ ν`. -/
theorem gradient_barycentricMonomial_eq_sum_momentIndex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (FiniteElement.barycentricMonomial T μ) x =
      ∑ ν ∈ afMomentIndexSet k,
        FiniteElement.barycentricMonomial T ν x • gradMomentCoeff T μ ν := by
  classical
  rw [FiniteElement.gradient_barycentricMonomial]
  simp_rw [gradMomentCoeff_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : μ i = 0
  · simp [hi]
  · have hmem := subOneMultiIndex_mem_afMomentIndexSet hk hμ hi
    have hite : ∀ ν ∈ afMomentIndexSet k,
        FiniteElement.barycentricMonomial T ν x •
            (if FiniteElement.subOneMultiIndex μ i = ν then
              (μ i : ℝ) • FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
            else 0) =
          if ν = FiniteElement.subOneMultiIndex μ i then
            ((μ i : ℝ) *
              FiniteElement.barycentricMonomial T (FiniteElement.subOneMultiIndex μ i) x) •
              FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)
          else 0 := fun ν _ ↦ by
      by_cases hν : FiniteElement.subOneMultiIndex μ i = ν
      · subst hν
        simp [smul_smul, mul_comm]
      · simp [hν, Ne.symm hν]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (afMomentIndexSet k) _ _,
      ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]

/-- **Exact degree-lowering perpendicular gradient expansion on `afMomentIndexSet k`**: for
`2 < k` and `∑ i, μ i = k - 1`, `(∇(λ^μ))^⊥(x) = ∑_{ν ∈ ℐ_k} λ^ν(x) perpGradMomentCoeff T μ ν`. -/
theorem perpGrad2D_barycentricMonomial_eq_sum_momentIndex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.perpGrad2D (FiniteElement.barycentricMonomial T μ) x =
      ∑ ν ∈ afMomentIndexSet k,
        FiniteElement.barycentricMonomial T ν x • perpGradMomentCoeff T μ ν := by
  rw [TauCeti.PDE.perpGrad2D_def, gradient_barycentricMonomial_eq_sum_momentIndex T hk hμ x,
    map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, perpGradMomentCoeff_def]

/-- **Equation `\eqref{eq:grad_mom1}`** (`paperV5.tex`, lines 465–473):
`|T|⁻¹ ∫_T p(x) ∇(λ^μ)(x) dx = ∑_{ν ∈ ℐ_k} ⟨m_ν, p⟩ gradMomentCoeff T μ ν`. -/
theorem inv_triArea_mul_integral_gradient_barycentricMonomial_mul
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1) (p : afPolySpace T k) :
    (FiniteElement.triArea T)⁻¹ •
        ∫ x in T.closedSimplex, p.1 x • gradient (FiniteElement.barycentricMonomial T μ) x =
      ∑ ν : afMomentIndexSet k, afMomentDoF T k ν p • gradMomentCoeff T μ ν.1 := by
  classical
  have hp_cont : ContinuousOn p.1 T.closedSimplex :=
    (continuous_of_mem_afPolySpace p.2).continuousOn
  have hterm : ∀ ν ∈ afMomentIndexSet k,
      IntegrableOn (fun x ↦
        (FiniteElement.barycentricMonomial T ν x * p.1 x) • gradMomentCoeff T μ ν)
        T.closedSimplex := fun ν _ ↦
    (((FiniteElement.continuous_barycentricMonomial T ν).continuousOn.mul
      hp_cont).integrableOn_compact T.isCompact_closedSimplex).smul_const _
  have hfun : (fun x ↦ p.1 x • gradient (FiniteElement.barycentricMonomial T μ) x) =
      fun x ↦ ∑ ν ∈ afMomentIndexSet k,
        (FiniteElement.barycentricMonomial T ν x * p.1 x) • gradMomentCoeff T μ ν := by
    funext x
    rw [gradient_barycentricMonomial_eq_sum_momentIndex T hk hμ x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hfun, (integrableOn_and_integral_finset_sum (afMomentIndexSet k) hterm).2, Finset.smul_sum,
    ← Finset.sum_coe_sort (afMomentIndexSet k)
      (fun ν ↦ (FiniteElement.triArea T)⁻¹ •
        ∫ x in T.closedSimplex,
          (FiniteElement.barycentricMonomial T ν x * p.1 x) • gradMomentCoeff T μ ν)]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [integral_smul_const, smul_smul, afMomentDoF_apply]

/-- **Equation `\eqref{eq:grad_mom2}`** (`paperV5.tex`, lines 476–484):
`|T|⁻¹ ∫_T p(x) (∇(λ^μ))^⊥(x) dx = ∑_{ν ∈ ℐ_k} ⟨m_ν, p⟩ perpGradMomentCoeff T μ ν`. -/
theorem inv_triArea_mul_integral_perpGrad2D_barycentricMonomial_mul
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1) (p : afPolySpace T k) :
    (FiniteElement.triArea T)⁻¹ •
        ∫ x in T.closedSimplex,
          p.1 x • TauCeti.PDE.perpGrad2D (FiniteElement.barycentricMonomial T μ) x =
      ∑ ν : afMomentIndexSet k, afMomentDoF T k ν p • perpGradMomentCoeff T μ ν.1 := by
  have hcomm : (FiniteElement.triArea T)⁻¹ •
        ∫ x in T.closedSimplex,
          p.1 x • TauCeti.PDE.perpGrad2D (FiniteElement.barycentricMonomial T μ) x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ
        ((FiniteElement.triArea T)⁻¹ •
          ∫ x in T.closedSimplex, p.1 x • gradient (FiniteElement.barycentricMonomial T μ) x) := by
    rw [map_smul]
    congr 1
    have hint : IntegrableOn (fun x ↦
        p.1 x • gradient (FiniteElement.barycentricMonomial T μ) x) T.closedSimplex := by
      have hp_cont : ContinuousOn p.1 T.closedSimplex :=
        (continuous_of_mem_afPolySpace p.2).continuousOn
      have hg_cont : ContinuousOn (gradient (FiniteElement.barycentricMonomial T μ))
          T.closedSimplex := by
        have hfun : gradient (FiniteElement.barycentricMonomial T μ) =
            fun x ↦ ∑ i : Fin 3,
              ((μ i : ℝ) * FiniteElement.barycentricMonomial T
                (FiniteElement.subOneMultiIndex μ i) x) •
                FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) :=
          funext (FiniteElement.gradient_barycentricMonomial T μ)
        rw [hfun]
        simp_rw [Fin.sum_univ_three]
        have hterm_c (i : Fin 3) : ContinuousOn (fun x ↦
            ((μ i : ℝ) * FiniteElement.barycentricMonomial T
              (FiniteElement.subOneMultiIndex μ i) x) •
              FiniteElement.affineGrad (FiniteElement.barycentricCoord T i))
            T.closedSimplex :=
          (continuousOn_const.mul
            (FiniteElement.continuous_barycentricMonomial T _).continuousOn).smul
            continuousOn_const
        exact ((hterm_c 0).add (hterm_c 1)).add (hterm_c 2)
      exact (hp_cont.smul hg_cont).integrableOn_compact T.isCompact_closedSimplex
    have hmap := EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.integral_comp_comm
      (μ := MeasureTheory.volume.restrict T.closedSimplex) hint
    simp_rw [TauCeti.PDE.perpGrad2D_def]
    have hcongr : ∫ x in T.closedSimplex,
          p.1 x • EuclideanSpace.rotQuarterFinTwoₗᵢ
            (gradient (FiniteElement.barycentricMonomial T μ) x) =
        ∫ x in T.closedSimplex,
          EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap
            (p.1 x • gradient (FiniteElement.barycentricMonomial T μ) x) :=
      setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦
        (map_smul EuclideanSpace.rotQuarterFinTwoₗᵢ (p.1 x) _).symm
    exact hcongr.trans hmap
  rw [hcomm, inv_triArea_mul_integral_gradient_barycentricMonomial_mul T hk hμ p, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, perpGradMomentCoeff_def]

end MomentGradients

/-! ### 2. Local Moment Evolution Reductions (`\eqref{381}`, lines 506–519 & 608–610) -/

section LocalHigherOrderEvolution

/-- Semi-discrete Active Flux higher-order moment update for 2D linear acoustics on a triangle `T`
(`paperV5.tex`, `\eqref{381}` and line 513): for every `ν ∈ afMomentIndexSet k`,
`|T| d(m_ν(u))/dt = -∫_T λ^ν ∇p`. -/
def IsSemiDiscreteAcousticMomentUpdate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (uMomDot : (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ν ∈ afMomentIndexSet k,
    FiniteElement.triArea T • uMomDot ν =
      -∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T ν x • gradient p x

/-- Semi-discrete Active Flux higher-order moment update for 2D Maxwell equations on a triangle `T`
(`paperV5.tex`, `\eqref{381}` and line 606): for every `ν ∈ afMomentIndexSet k`,
`|T| d(m_ν(B))/dt = -∫_T λ^ν curl E`. -/
def IsSemiDiscreteMaxwellMomentUpdate (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (E : EuclideanSpace ℝ (Fin 2) → ℝ)
    (BMomDot : (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ν ∈ afMomentIndexSet k,
    FiniteElement.triArea T • BMomDot ν =
      -∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T ν x • scalarCurlOp E x

private lemma oppositeOutwardNormalVec_eq_edgeLength_smul_edgeOutwardNormal_ho
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    FiniteElement.oppositeOutwardNormalVec T i =
      FiniteElement.edgeLength T i • FiniteElement.edgeOutwardNormal T i := by
  have hor : FiniteElement.triOrientation T = |T.orientationDet| / T.orientationDet := by
    rw [FiniteElement.triOrientation_def, FiniteElement.triArea_eq_abs_triSignedArea,
      FiniteElement.triSignedArea_def, abs_div, abs_two, div_div_div_cancel_right₀ two_ne_zero]
    have hdet := T.orientationDet_ne_zero
    have habs : |T.orientationDet| ≠ 0 := abs_ne_zero.mpr hdet
    rw [div_eq_div_iff habs hdet]
    nlinarith [sq_abs T.orientationDet]
  have h1 : T.points (i + 2) - T.points (i + 1) =
      FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i := by
    fin_cases i <;> rfl
  rw [FiniteElement.oppositeOutwardNormalVec_eq_sign_smul_curl2D,
    FiniteElement.edgeOutwardNormal_def, smul_smul,
    mul_div_cancel₀ _ (FiniteElement.edgeLength_ne_zero T i), hor, h1]

private lemma oppositeTangentVec_eq_edgeLength_smul_edgeUnitTangent_ho
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    FiniteElement.oppositeTangentVec T i =
      FiniteElement.edgeLength T i • FiniteElement.edgeUnitTangent T i := by
  rw [FiniteElement.oppositeTangentVec_def,
    oppositeOutwardNormalVec_eq_edgeLength_smul_edgeOutwardNormal_ho, map_smul,
    FiniteElement.rotQuarterFinTwoₗᵢ_edgeOutwardNormal]

private lemma lineMap_points_eq_edgeParam_ho
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) (s : ℝ) :
    AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s =
      FiniteElement.edgeParam T i s := by
  rw [AffineMap.lineMap_apply_module, FiniteElement.edgeParam_def]
  fin_cases i <;> rfl

private lemma contDiff_barycentricMonomial_local
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ) :
    ContDiff ℝ 1 (FiniteElement.barycentricMonomial T μ) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (FiniteElement.barycentricCoord T i) := fun i ↦ by
    have hfun : (FiniteElement.barycentricCoord T i : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun x ↦ FiniteElement.barycentricCoord T i 0 +
          innerSL ℝ (FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)) x := by
      ext x
      have h := FiniteElement.inner_affineGrad_sub (FiniteElement.barycentricCoord T i) 0 x
      rw [sub_zero] at h
      simpa [innerSL_apply_apply] using eq_add_of_sub_eq' h.symm
    rw [hfun]
    exact contDiff_const.add
      (innerSL ℝ (FiniteElement.affineGrad (FiniteElement.barycentricCoord T i))).contDiff
  have hfun : FiniteElement.barycentricMonomial T μ = fun x ↦
      (FiniteElement.barycentricCoord T 0 x) ^ (μ 0) *
        (FiniteElement.barycentricCoord T 1 x) ^ (μ 1) *
        (FiniteElement.barycentricCoord T 2 x) ^ (μ 2) := by
    ext x; rw [FiniteElement.barycentricMonomial_def, Fin.prod_univ_three]
  rw [hfun]
  exact (((hcoord 0).pow (μ 0)).mul ((hcoord 1).pow (μ 1))).mul ((hcoord 2).pow (μ 2))

/-- **Local acoustic higher-order moment evolution identity** (`paperV5.tex`, lines 506–519):
for `2 < k`, `∑ i, μ i = k - 1`, and `C²` pressure `p`, combining the degree-`(k - 2)` moment
updates against `perpGradMomentCoeff T μ ν` reduces to `-∫_{∂T} λ^μ ∂_τ p`. -/
theorem sum_inner_perpGradMomentCoeff_acoustic_eq_boundary
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiffOn ℝ 2 p U)
    {uMomDot : (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)}
    (hupd : IsSemiDiscreteAcousticMomentUpdate T k p uMomDot) :
    ∑ ν ∈ afMomentIndexSet k,
        ⟪perpGradMomentCoeff T μ ν, FiniteElement.triArea T • uMomDot ν⟫_ℝ =
      -∑ i : Fin 3,
        ∫ s in (0 : ℝ)..1,
          FiniteElement.barycentricMonomial T μ
            (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s) *
            fderiv ℝ p (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s)
              (FiniteElement.oppositeTangentVec T i) := by
  have hgp_cont : ContinuousOn (gradient p) T.closedSimplex := by
    let Jdual :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
    refine Jdual.continuous.comp_continuousOn ?_
    exact (((hp.of_le one_le_two).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU).congr
      fun x hx ↦ (fderivWithin_of_isOpen hU (hTU hx)).symm
  have hterm : ∀ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff T μ ν, FiniteElement.triArea T • uMomDot ν⟫_ℝ =
        -∫ x in T.closedSimplex,
          ⟪FiniteElement.barycentricMonomial T ν x • perpGradMomentCoeff T μ ν,
            gradient p x⟫_ℝ := fun ν hν ↦ by
    rw [hupd ν hν, inner_neg_right]
    congr 1
    let g := perpGradMomentCoeff T μ ν
    have hint : IntegrableOn (fun x ↦ FiniteElement.barycentricMonomial T ν x • gradient p x)
        T.closedSimplex :=
      (((FiniteElement.continuous_barycentricMonomial T ν).continuousOn).smul
        hgp_cont).integrableOn_compact T.isCompact_closedSimplex
    have hmap := (innerSL ℝ g).integral_comp_comm
      (μ := MeasureTheory.volume.restrict T.closedSimplex) hint
    refine hmap.symm.trans (setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right, inner_smul_left, conj_trivial, g]
  have hint_sum : ∀ ν ∈ afMomentIndexSet k,
      IntegrableOn (fun x ↦
        ⟪FiniteElement.barycentricMonomial T ν x • perpGradMomentCoeff T μ ν,
          gradient p x⟫_ℝ) T.closedSimplex := fun ν _ ↦
    ((((FiniteElement.continuous_barycentricMonomial T ν).continuousOn).smul
      continuousOn_const).inner hgp_cont).integrableOn_compact T.isCompact_closedSimplex
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    ← (integrableOn_and_integral_finset_sum (afMomentIndexSet k) hint_sum).2]
  have hfun : (fun x ↦ ∑ ν ∈ afMomentIndexSet k,
      ⟪FiniteElement.barycentricMonomial T ν x • perpGradMomentCoeff T μ ν, gradient p x⟫_ℝ) =
      fun x ↦ ⟪TauCeti.PDE.perpGrad2D (FiniteElement.barycentricMonomial T μ) x,
        gradient p x⟫_ℝ := by
    ext x
    rw [perpGrad2D_barycentricMonomial_eq_sum_momentIndex T hk hμ x, sum_inner]
  rw [hfun, FiniteElement.integral_inner_perpGrad2D_gradient_closedSimplex T hU hTU
    (contDiff_barycentricMonomial_local T μ).contDiffOn hp]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [lineMap_points_eq_edgeParam_ho, oppositeTangentVec_eq_edgeLength_smul_edgeUnitTangent_ho,
    map_smul, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [smul_eq_mul]
  ring

/-- **Local Maxwell higher-order moment evolution identity** (`paperV5.tex`, lines 608–610):
for `2 < k`, `∑ i, μ i = k - 1`, and `C²` electric field `E`, combining the degree-`(k - 2)`
moment updates against `gradMomentCoeff T μ ν` reduces to `-∫_{∂T} λ^μ ∂_τ E`. -/
theorem sum_inner_gradMomentCoeff_maxwell_eq_boundary
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {μ : Fin 3 → ℕ} (hμ : ∑ i : Fin 3, μ i = k - 1)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {E : EuclideanSpace ℝ (Fin 2) → ℝ} (hE : ContDiffOn ℝ 2 E U)
    {BMomDot : (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)}
    (hupd : IsSemiDiscreteMaxwellMomentUpdate T k E BMomDot) :
    ∑ ν ∈ afMomentIndexSet k,
        ⟪gradMomentCoeff T μ ν, FiniteElement.triArea T • BMomDot ν⟫_ℝ =
      -∑ i : Fin 3,
        ∫ s in (0 : ℝ)..1,
          FiniteElement.barycentricMonomial T μ
            (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s) *
            fderiv ℝ E (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s)
              (FiniteElement.oppositeTangentVec T i) := by
  have hcurl_cont : ContinuousOn (scalarCurlOp E) T.closedSimplex := by
    refine EuclideanSpace.curl2Dₗᵢ.continuous.comp_continuousOn ?_
    let Jdual :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
    refine Jdual.continuous.comp_continuousOn ?_
    exact (((hE.of_le one_le_two).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU).congr
      fun x hx ↦ (fderivWithin_of_isOpen hU (hTU hx)).symm
  have hterm : ∀ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff T μ ν, FiniteElement.triArea T • BMomDot ν⟫_ℝ =
        -∫ x in T.closedSimplex,
          ⟪FiniteElement.barycentricMonomial T ν x • gradMomentCoeff T μ ν,
            scalarCurlOp E x⟫_ℝ := fun ν hν ↦ by
    rw [hupd ν hν, inner_neg_right]
    congr 1
    let g := gradMomentCoeff T μ ν
    have hint : IntegrableOn (fun x ↦ FiniteElement.barycentricMonomial T ν x • scalarCurlOp E x)
        T.closedSimplex :=
      (((FiniteElement.continuous_barycentricMonomial T ν).continuousOn).smul
        hcurl_cont).integrableOn_compact T.isCompact_closedSimplex
    have hmap := (innerSL ℝ g).integral_comp_comm
      (μ := MeasureTheory.volume.restrict T.closedSimplex) hint
    refine hmap.symm.trans (setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right, inner_smul_left, conj_trivial, g]
  have hint_sum : ∀ ν ∈ afMomentIndexSet k,
      IntegrableOn (fun x ↦
        ⟪FiniteElement.barycentricMonomial T ν x • gradMomentCoeff T μ ν,
          scalarCurlOp E x⟫_ℝ) T.closedSimplex := fun ν _ ↦
    ((((FiniteElement.continuous_barycentricMonomial T ν).continuousOn).smul
      continuousOn_const).inner hcurl_cont).integrableOn_compact T.isCompact_closedSimplex
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    ← (integrableOn_and_integral_finset_sum (afMomentIndexSet k) hint_sum).2]
  have hfun : (fun x ↦ ∑ ν ∈ afMomentIndexSet k,
      ⟪FiniteElement.barycentricMonomial T ν x • gradMomentCoeff T μ ν, scalarCurlOp E x⟫_ℝ) =
      fun x ↦ ⟪TauCeti.PDE.perpGrad2D (FiniteElement.barycentricMonomial T μ) x,
        gradient E x⟫_ℝ := by
    ext x
    rw [← sum_inner, ← gradient_barycentricMonomial_eq_sum_momentIndex T hk hμ x,
      TauCeti.PDE.perpGrad2D_def, scalarCurlOp_def, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
      EuclideanSpace.curl2Dₗᵢ_apply_one, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
    ring
  rw [hfun,
    FiniteElement.integral_inner_perpGrad2D_gradient_closedSimplex T hU hTU
      (contDiff_barycentricMonomial_local T μ).contDiffOn hE]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [lineMap_points_eq_edgeParam_ho, oppositeTangentVec_eq_edgeLength_smul_edgeUnitTangent_ho,
    map_smul, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [smul_eq_mul]
  ring

end LocalHigherOrderEvolution

/-! ### 3. Global Higher-Order Curl & Div Involutions (`\ref{prop:curlHO}`, `\ref{prop:divHO}`) -/

section GlobalHigherOrderInvolutions

/-- Scaled Bézier polynomial `B_μ(x) = ((|μ|) / (μ_0! μ_1! μ_2!)) λ^μ(x)` (`paperV5.tex`, line 490).
For `|μ| = k - 1`, `B_μ = ((k - 1) / (μ_0! μ_1! μ_2!)) λ^μ`. -/
noncomputable def scaledBezierMonomial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((μ 0 + μ 1 + μ 2 : ℕ) : ℝ) /
      (((μ 0).factorial * (μ 1).factorial * (μ 2).factorial : ℕ) : ℝ)) *
    FiniteElement.barycentricMonomial T μ x

theorem scaledBezierMonomial_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (μ : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    scaledBezierMonomial T μ x =
      (((μ 0 + μ 1 + μ 2 : ℕ) : ℝ) /
          (((μ 0).factorial * (μ 1).factorial * (μ 2).factorial : ℕ) : ℝ)) *
        FiniteElement.barycentricMonomial T μ x := rfl

/-- Nonsingularity of the degree-`m` barycentric moment pairing on a planar triangle `T`: any
polynomial `q ∈ polyFunSubmodule ℝ² m` orthogonal to all `barycentricMonomial T ν` (`∑ i, ν i = m`)
on `T.closedSimplex` vanishes identically on `T.closedSimplex`. -/
theorem eqOn_zero_of_forall_barycentricMoment_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m)
    (hmom : ∀ ν : Fin 3 → ℕ, ∑ i : Fin 3, ν i = m →
      ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T ν x * q x = 0) :
    ∀ x ∈ T.closedSimplex, q x = 0 := by
  have hspan : q ∈ Submodule.span ℝ {f : EuclideanSpace ℝ (Fin 2) → ℝ | ∃ ν : Fin 3 → ℕ,
      ∑ i : Fin 3, ν i = m ∧ f = FiniteElement.barycentricMonomial T ν} := by
    rw [span_homogeneous_barycentricMonomial_eq]; exact hq
  have hq_cont : ContinuousOn q T.closedSimplex :=
    (continuous_of_mem_polyFunSubmodule hq).continuousOn
  have hsq_int : ∫ x in T.closedSimplex, (q x) ^ 2 = 0 := by
    have hfun : (fun x ↦ (q x) ^ 2) = fun x ↦ q x * q x := by ext x; ring
    rw [hfun]
    refine Submodule.span_induction (p := fun r _ ↦ ∫ x in T.closedSimplex, r x * q x = 0)
      ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨ν, hν, rfl⟩
      exact hmom ν hν
    · simp
    · intro f g hf hg hintf hintg
      have hadd : (fun x ↦ (f + g) x * q x) = fun x ↦ f x * q x + g x * q x := by
        ext x; simp [add_mul]
      have hf_c : ContinuousOn f T.closedSimplex :=
        (continuous_of_mem_polyFunSubmodule
          (span_homogeneous_barycentricMonomial_eq T m ▸ hf)).continuousOn
      have hg_c : ContinuousOn g T.closedSimplex :=
        (continuous_of_mem_polyFunSubmodule
          (span_homogeneous_barycentricMonomial_eq T m ▸ hg)).continuousOn
      have hint := MeasureTheory.integral_add
        (μ := MeasureTheory.volume.restrict T.closedSimplex)
        (f := fun x ↦ f x * q x) (g := fun x ↦ g x * q x)
        (ContinuousOn.integrableOn_compact T.isCompact_closedSimplex (hf_c.mul hq_cont))
        (ContinuousOn.integrableOn_compact T.isCompact_closedSimplex (hg_c.mul hq_cont))
      rw [hadd, hint, hintf, hintg, add_zero]
    · intro c f _ hintf
      have hsmul : (fun x ↦ (c • f) x * q x) = fun x ↦ c * (f x * q x) := by
        ext x; simp [mul_assoc]
      rw [hsmul, integral_const_mul, hintf, mul_zero]
  have hq_zero : q = 0 := by
    refine FiniteElement.eq_zero_of_integral_triBubble_mul_sq_eq_zero T hq ?_
    have hle : ∫ x in T.closedSimplex,
        (FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x *
          FiniteElement.barycentricCoord T 2 x) * (q x) ^ 2 ≤
        ∫ x in T.closedSimplex, (q x) ^ 2 := by
      refine setIntegral_mono_on
        (ContinuousOn.integrableOn_compact T.isCompact_closedSimplex
          (((FiniteElement.continuous_barycentricMonomial T (fun _ ↦ 1)).continuousOn.congr
            fun x _ ↦ by
              rw [← FiniteElement.triBubble_def,
                FiniteElement.triBubble_eq_barycentricMonomial]).mul
            (hq_cont.pow 2)))
        (ContinuousOn.integrableOn_compact T.isCompact_closedSimplex (hq_cont.pow 2))
        T.measurableSet_closedSimplex fun x hx ↦ ?_
      have hb_nonneg : 0 ≤ FiniteElement.triBubble T x :=
        FiniteElement.triBubble_nonneg_of_mem_closedSimplex hx
      have hb_le_one : FiniteElement.triBubble T x ≤ 1 := by
        have h0 : 0 ≤ FiniteElement.barycentricCoord T 0 x :=
          (FiniteElement.mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg T).mp hx 0
        have h1 : 0 ≤ FiniteElement.barycentricCoord T 1 x :=
          (FiniteElement.mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg T).mp hx 1
        have h2 : 0 ≤ FiniteElement.barycentricCoord T 2 x :=
          (FiniteElement.mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg T).mp hx 2
        have hsum := FiniteElement.sum_barycentricCoord T x
        rw [Fin.sum_univ_three] at hsum
        have hl0 : FiniteElement.barycentricCoord T 0 x ≤ 1 := by linarith
        have hl1 : FiniteElement.barycentricCoord T 1 x ≤ 1 := by linarith
        have hl2 : FiniteElement.barycentricCoord T 2 x ≤ 1 := by linarith
        have h01 : FiniteElement.barycentricCoord T 0 x *
            FiniteElement.barycentricCoord T 1 x ≤ 1 := by
          calc
            FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x
              ≤ 1 * FiniteElement.barycentricCoord T 1 x := mul_le_mul_of_nonneg_right hl0 h1
            _ ≤ 1 := by linarith
        rw [FiniteElement.triBubble_def]
        calc
          FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x *
              FiniteElement.barycentricCoord T 2 x
            ≤ 1 * FiniteElement.barycentricCoord T 2 x := mul_le_mul_of_nonneg_right h01 h2
          _ ≤ 1 := by linarith
      rw [← FiniteElement.triBubble_def]
      exact mul_le_of_le_one_left (sq_nonneg _) hb_le_one
    have hge : 0 ≤ ∫ x in T.closedSimplex,
        (FiniteElement.barycentricCoord T 0 x * FiniteElement.barycentricCoord T 1 x *
          FiniteElement.barycentricCoord T 2 x) * (q x) ^ 2 := by
      refine setIntegral_nonneg T.measurableSet_closedSimplex fun x hx ↦ ?_
      rw [← FiniteElement.triBubble_def]
      exact mul_nonneg (FiniteElement.triBubble_nonneg_of_mem_closedSimplex hx) (sq_nonneg _)
    linarith
  intro x _
  rw [hq_zero, Pi.zero_apply]

/-- **Proposition 4.3 (`\ref{prop:curlHO}`, global higher-order acoustic curl rate invariance)**:
let `k ≥ 3` (`2 < k`) and let `c : ι → Fin 3 → ℕ` assign a multi-index of degree `k - 1` (with
scale factor `w : ι → ℝ`, e.g. the Bézier factor `(k - 1)/(μ_0! μ_1! μ_2!)`) on each triangle `F t`
such that the resulting piecewise degree-`(k - 1)` test function `Φ t x = w t * λ_{F t}^{c t}(x)` is
continuous across shared interior edges and vanishes on boundary edges. If `uMomDot` satisfies the
semi-discrete Active Flux acoustic moment update on every cell for a continuous piecewise-`C²`
pressure `p`, then the global higher-order discrete curl rate vanishes identically. -/
theorem higherOrderDiscreteCurl_rate_eq_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {k : ℕ} (hk : 2 < k)
    (w : ι → ℝ) (c : ι → Fin 3 → ℕ) (hc : ∀ t, ∑ i : Fin 3, c t i = k - 1)
    (hΦ_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b,
        w t₁ * FiniteElement.barycentricMonomial (F t₁) (c t₁) x =
          w t₂ * FiniteElement.barycentricMonomial (F t₂) (c t₂) x)
    (hΦ_bdry : ∀ t a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t) →
      FiniteElement.IsBoundaryEdge F s(a, b) → ∀ x ∈ segment ℝ a b,
        w t * FiniteElement.barycentricMonomial (F t) (c t) x = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {p : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ∀ t, ContDiffOn ℝ 2 (p t) U)
    (hp_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, p t₁ x = p t₂ x)
    {uMomDot : ι → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)}
    (hupd : ∀ t, IsSemiDiscreteAcousticMomentUpdate (F t) k (p t) (uMomDot t)) :
    ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • uMomDot t ν⟫_ℝ = 0 := by
  simp_rw [sum_inner_perpGradMomentCoeff_acoustic_eq_boundary (F _) hk (hc _) hU
    (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨_, hx⟩)) (hp _) (hupd _),
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  have hmove :
      ∑ t : ι, ∑ i : Fin 3,
        w t * ∫ s in (0 : ℝ)..1,
          FiniteElement.barycentricMonomial (F t) (c t)
            (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
            fderiv ℝ (p t) (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)
              (FiniteElement.oppositeTangentVec (F t) i) =
      ∑ t : ι, ∑ i : Fin 3,
        ∫ s in (0 : ℝ)..1,
          (w t * FiniteElement.barycentricMonomial (F t) (c t)
            (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)) *
            fderiv ℝ (p t) (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)
              (FiniteElement.oppositeTangentVec (F t) i) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hmove,
    FiniteElement.sum_edgeIntegral_fderiv_tangent_eq_zero hF
      (fun t x ↦ w t * FiniteElement.barycentricMonomial (F t) (c t) x) p
      hΦ_cont hΦ_bdry
      (fun t x hx ↦ ((hp t).contDiffAt (hU.mem_nhds
        (hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩)))).differentiableAt
          two_ne_zero)
      hp_cont,
    neg_zero]

/-- **Proposition 4.3 (`\ref{prop:curlHO}`, weak discrete curl rate triviality)**: if `ωDot` is a
cellwise degree-`(k - 2)` polynomial field whose barycentric moments on each cell `T` match the
higher-order acoustic moment rates (for each `μ` with `|μ| = k - 1`, weighted by `B_μ`), then
`ωDot = 0` identically on every cell `T` (so `d(ROT u_σ)/dt = 0`). -/
theorem weakDiscreteCurl_rate_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (_hk : 2 < k)
    {ωDot : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω : ωDot ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (afMomentDegree k))
    (hmom : ∀ ν ∈ afMomentIndexSet k,
      ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T ν x * ωDot x = 0) :
    ∀ x ∈ T.closedSimplex, ωDot x = 0 := by
  refine eqOn_zero_of_forall_barycentricMoment_eq_zero T (afMomentDegree k) hω fun ν hν ↦ ?_
  exact hmom ν (mem_afMomentIndexSet_iff.mpr hν)

/-- **Proposition 4.3 (`\ref{prop:curlHO}`, `HasDerivAt` ODE time derivative)** for the global
higher-order acoustic curl pairing over `[t₀, t₁]`. -/
theorem hasDerivAt_higherOrderCurlPairing_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {k : ℕ} (hk : 2 < k)
    (w : ι → ℝ) (c : ι → Fin 3 → ℕ) (hc : ∀ t, ∑ i : Fin 3, c t i = k - 1)
    (hΦ_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b,
        w t₁ * FiniteElement.barycentricMonomial (F t₁) (c t₁) x =
          w t₂ * FiniteElement.barycentricMonomial (F t₂) (c t₂) x)
    (hΦ_bdry : ∀ t a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t) →
      FiniteElement.IsBoundaryEdge F s(a, b) → ∀ x ∈ segment ℝ a b,
        w t * FiniteElement.barycentricMonomial (F t) (c t) x = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uMom uMomDot : ℝ → ι → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hu_deriv : ∀ t : ι, ∀ ν ∈ afMomentIndexSet k,
      HasDerivAt (fun s ↦ uMom s t ν) (uMomDot τ t ν) τ)
    (hp : ∀ t, ContDiffOn ℝ 2 (p τ t) U)
    (hp_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, p τ t₁ x = p τ t₂ x)
    (hupd : ∀ t, IsSemiDiscreteAcousticMomentUpdate (F t) k (p τ t) (uMomDot τ t)) :
    HasDerivAt (fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ) 0 τ := by
  have hcell : ∀ t ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ w t * ∑ ν ∈ afMomentIndexSet k,
        ⟪perpGradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ)
        (w t * ∑ ν ∈ afMomentIndexSet k,
          ⟪perpGradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • uMomDot τ t ν⟫_ℝ) τ :=
    fun t _ ↦ by
      have hinner : ∀ ν ∈ afMomentIndexSet k,
          HasDerivAt (fun s ↦
            ⟪perpGradMomentCoeff (F t) (c t) ν,
              FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ)
            ⟪perpGradMomentCoeff (F t) (c t) ν,
              FiniteElement.triArea (F t) • uMomDot τ t ν⟫_ℝ τ :=
        fun ν hν ↦ by
          let g := perpGradMomentCoeff (F t) (c t) ν
          have h1 : HasDerivAt (fun s ↦ FiniteElement.triArea (F t) • uMom s t ν)
              (FiniteElement.triArea (F t) • uMomDot τ t ν) τ :=
            (hu_deriv t ν hν).const_smul (FiniteElement.triArea (F t))
          exact (innerSL ℝ g).hasFDerivAt.comp_hasDerivAt τ h1
      have hsum_in : HasDerivAt (fun s ↦ ∑ ν ∈ afMomentIndexSet k,
          ⟪perpGradMomentCoeff (F t) (c t) ν,
            FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ)
          (∑ ν ∈ afMomentIndexSet k,
            ⟪perpGradMomentCoeff (F t) (c t) ν,
              FiniteElement.triArea (F t) • uMomDot τ t ν⟫_ℝ) τ := by
        convert HasDerivAt.sum hinner using 1
        ext s; simp
      exact hsum_in.const_mul (w t)
  have htot : HasDerivAt (fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff (F t) (c t) ν,
        FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ)
      (∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
        ⟪perpGradMomentCoeff (F t) (c t) ν,
          FiniteElement.triArea (F t) • uMomDot τ t ν⟫_ℝ) τ := by
    convert HasDerivAt.sum hcell using 1
    ext s; simp
  rwa [higherOrderDiscreteCurl_rate_eq_zero hF hk w c hc hΦ_cont hΦ_bdry hU hFU hp hp_cont hupd]
    at htot

/-- **Proposition 4.3 (`\ref{prop:curlHO}`, exact time invariance over `[t₀, t₁]`)**. -/
theorem higherOrderCurlPairing_const {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {k : ℕ} (hk : 2 < k)
    (w : ι → ℝ) (c : ι → Fin 3 → ℕ) (hc : ∀ t, ∑ i : Fin 3, c t i = k - 1)
    (hΦ_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b,
        w t₁ * FiniteElement.barycentricMonomial (F t₁) (c t₁) x =
          w t₂ * FiniteElement.barycentricMonomial (F t₂) (c t₂) x)
    (hΦ_bdry : ∀ t a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t) →
      FiniteElement.IsBoundaryEdge F s(a, b) → ∀ x ∈ segment ℝ a b,
        w t * FiniteElement.barycentricMonomial (F t) (c t) x = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uMom uMomDot : ℝ → ι → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hu_deriv : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t : ι, ∀ ν ∈ afMomentIndexSet k,
      HasDerivAt (fun s ↦ uMom s t ν) (uMomDot τ t ν) τ)
    (hp : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t, ContDiffOn ℝ 2 (p τ t) U)
    (hp_cont : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t₁ t₂, t₁ ≠ t₂ →
      ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
        s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, p τ t₁ x = p τ t₂ x)
    (hupd : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t,
      IsSemiDiscreteAcousticMomentUpdate (F t) k (p τ t) (uMomDot τ t)) :
    (∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • uMom t₁ t ν⟫_ℝ) =
    (∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • uMom t₀ t ν⟫_ℝ) := by
  by_cases heq : t₀ = t₁
  · subst heq; rfl
  have ht_lt : t₀ < t₁ := lt_of_le_of_ne ht₀₁ heq
  have hd : ∀ τ ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
        ⟪perpGradMomentCoeff (F t) (c t) ν,
          FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ) 0 τ :=
    fun τ hτ ↦ hasDerivAt_higherOrderCurlPairing_zero hF hk w c hc hΦ_cont hΦ_bdry hU hFU
      (hu_deriv τ hτ) (hp τ hτ) (hp_cont τ hτ) (hupd τ hτ)
  refine (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
    (f := fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪perpGradMomentCoeff (F t) (c t) ν,
        FiniteElement.triArea (F t) • uMom s t ν⟫_ℝ)
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ ?_) (right_mem_Icc.mpr ht₀₁) (left_mem_Icc.mpr ht₀₁)
  rw [(hd τ hτ).differentiableAt.fderivWithin (uniqueDiffOn_Icc ht_lt τ hτ),
    (hd τ hτ).hasFDerivAt.fderiv]
  simp

/-- **Proposition 4.5 (`\ref{prop:divHO}`, global higher-order Maxwell divergence rate
invariance)**: let `k ≥ 3` (`2 < k`) and let `Φ t x = w t * λ_{F t}^{c t}(x)` be a continuous
piecewise degree-`(k - 1)` test function vanishing on boundary edges. If `BMomDot` satisfies the
semi-discrete Active Flux Maxwell moment update on every cell for a continuous piecewise-`C²`
electric field `E`, then the global higher-order discrete divergence rate vanishes identically. -/
theorem higherOrderDiscreteDiv_rate_eq_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {k : ℕ} (hk : 2 < k)
    (w : ι → ℝ) (c : ι → Fin 3 → ℕ) (hc : ∀ t, ∑ i : Fin 3, c t i = k - 1)
    (hΦ_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b,
        w t₁ * FiniteElement.barycentricMonomial (F t₁) (c t₁) x =
          w t₂ * FiniteElement.barycentricMonomial (F t₂) (c t₂) x)
    (hΦ_bdry : ∀ t a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t) →
      FiniteElement.IsBoundaryEdge F s(a, b) → ∀ x ∈ segment ℝ a b,
        w t * FiniteElement.barycentricMonomial (F t) (c t) x = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {E : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hE : ∀ t, ContDiffOn ℝ 2 (E t) U)
    (hE_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, E t₁ x = E t₂ x)
    {BMomDot : ι → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)}
    (hupd : ∀ t, IsSemiDiscreteMaxwellMomentUpdate (F t) k (E t) (BMomDot t)) :
    ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMomDot t ν⟫_ℝ = 0 := by
  simp_rw [sum_inner_gradMomentCoeff_maxwell_eq_boundary (F _) hk (hc _) hU
    (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨_, hx⟩)) (hE _) (hupd _),
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  have hmove :
      ∑ t : ι, ∑ i : Fin 3,
        w t * ∫ s in (0 : ℝ)..1,
          FiniteElement.barycentricMonomial (F t) (c t)
            (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
            fderiv ℝ (E t) (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)
              (FiniteElement.oppositeTangentVec (F t) i) =
      ∑ t : ι, ∑ i : Fin 3,
        ∫ s in (0 : ℝ)..1,
          (w t * FiniteElement.barycentricMonomial (F t) (c t)
            (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)) *
            fderiv ℝ (E t) (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s)
              (FiniteElement.oppositeTangentVec (F t) i) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hmove,
    FiniteElement.sum_edgeIntegral_fderiv_tangent_eq_zero hF
      (fun t x ↦ w t * FiniteElement.barycentricMonomial (F t) (c t) x) E
      hΦ_cont hΦ_bdry
      (fun t x hx ↦ ((hE t).contDiffAt (hU.mem_nhds
        (hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩)))).differentiableAt
          two_ne_zero)
      hE_cont,
    neg_zero]

/-- **Proposition 4.5 (`\ref{prop:divHO}`, weak discrete divergence rate triviality)**: if `δDot` is
a cellwise degree-`(k - 2)` polynomial field whose barycentric moments on each cell `T` vanish,
then `δDot = 0` identically on `T.closedSimplex` (so `d(DIV B_σ)/dt = 0`). -/
theorem weakDiscreteDiv_rate_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 < k)
    {δDot : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hδ : δDot ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (afMomentDegree k))
    (hmom : ∀ ν ∈ afMomentIndexSet k,
      ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T ν x * δDot x = 0) :
    ∀ x ∈ T.closedSimplex, δDot x = 0 :=
  weakDiscreteCurl_rate_eq_zero T hk hδ hmom

/-- **Proposition 4.5 (`\ref{prop:divHO}`, `HasDerivAt` ODE time derivative)** for the global
higher-order Maxwell divergence pairing. -/
theorem hasDerivAt_higherOrderDivPairing_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {k : ℕ} (hk : 2 < k)
    (w : ι → ℝ) (c : ι → Fin 3 → ℕ) (hc : ∀ t, ∑ i : Fin 3, c t i = k - 1)
    (hΦ_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b,
        w t₁ * FiniteElement.barycentricMonomial (F t₁) (c t₁) x =
          w t₂ * FiniteElement.barycentricMonomial (F t₂) (c t₂) x)
    (hΦ_bdry : ∀ t a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t) →
      FiniteElement.IsBoundaryEdge F s(a, b) → ∀ x ∈ segment ℝ a b,
        w t * FiniteElement.barycentricMonomial (F t) (c t) x = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {E : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {BMom BMomDot : ℝ → ι → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hB_deriv : ∀ t : ι, ∀ ν ∈ afMomentIndexSet k,
      HasDerivAt (fun s ↦ BMom s t ν) (BMomDot τ t ν) τ)
    (hE : ∀ t, ContDiffOn ℝ 2 (E τ t) U)
    (hE_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, E τ t₁ x = E τ t₂ x)
    (hupd : ∀ t, IsSemiDiscreteMaxwellMomentUpdate (F t) k (E τ t) (BMomDot τ t)) :
    HasDerivAt (fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ) 0 τ := by
  have hcell : ∀ t ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ w t * ∑ ν ∈ afMomentIndexSet k,
        ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ)
        (w t * ∑ ν ∈ afMomentIndexSet k,
          ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMomDot τ t ν⟫_ℝ) τ :=
    fun t _ ↦ by
      have hinner : ∀ ν ∈ afMomentIndexSet k,
          HasDerivAt (fun s ↦
            ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ)
            ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMomDot τ t ν⟫_ℝ τ :=
        fun ν hν ↦ by
          let g := gradMomentCoeff (F t) (c t) ν
          have h1 : HasDerivAt (fun s ↦ FiniteElement.triArea (F t) • BMom s t ν)
              (FiniteElement.triArea (F t) • BMomDot τ t ν) τ :=
            (hB_deriv t ν hν).const_smul (FiniteElement.triArea (F t))
          exact (innerSL ℝ g).hasFDerivAt.comp_hasDerivAt τ h1
      have hsum_in : HasDerivAt (fun s ↦ ∑ ν ∈ afMomentIndexSet k,
          ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ)
          (∑ ν ∈ afMomentIndexSet k,
            ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMomDot τ t ν⟫_ℝ) τ := by
        convert HasDerivAt.sum hinner using 1
        ext s; simp
      exact hsum_in.const_mul (w t)
  have htot : HasDerivAt (fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ)
      (∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
        ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMomDot τ t ν⟫_ℝ) τ := by
    convert HasDerivAt.sum hcell using 1
    ext s; simp
  rwa [higherOrderDiscreteDiv_rate_eq_zero hF hk w c hc hΦ_cont hΦ_bdry hU hFU hE hE_cont hupd]
    at htot

/-- **Proposition 4.5 (`\ref{prop:divHO}`, exact time invariance over `[t₀, t₁]`)**. -/
theorem higherOrderDivPairing_const {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {k : ℕ} (hk : 2 < k)
    (w : ι → ℝ) (c : ι → Fin 3 → ℕ) (hc : ∀ t, ∑ i : Fin 3, c t i = k - 1)
    (hΦ_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b,
        w t₁ * FiniteElement.barycentricMonomial (F t₁) (c t₁) x =
          w t₂ * FiniteElement.barycentricMonomial (F t₂) (c t₂) x)
    (hΦ_bdry : ∀ t a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t) →
      FiniteElement.IsBoundaryEdge F s(a, b) → ∀ x ∈ segment ℝ a b,
        w t * FiniteElement.barycentricMonomial (F t) (c t) x = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {E : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {BMom BMomDot : ℝ → ι → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hB_deriv : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t : ι, ∀ ν ∈ afMomentIndexSet k,
      HasDerivAt (fun s ↦ BMom s t ν) (BMomDot τ t ν) τ)
    (hE : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t, ContDiffOn ℝ 2 (E τ t) U)
    (hE_cont : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t₁ t₂, t₁ ≠ t₂ →
      ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
        s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, E τ t₁ x = E τ t₂ x)
    (hupd : ∀ τ ∈ Set.Icc t₀ t₁, ∀ t,
      IsSemiDiscreteMaxwellMomentUpdate (F t) k (E τ t) (BMomDot τ t)) :
    (∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom t₁ t ν⟫_ℝ) =
    (∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom t₀ t ν⟫_ℝ) := by
  by_cases heq : t₀ = t₁
  · subst heq; rfl
  have ht_lt : t₀ < t₁ := lt_of_le_of_ne ht₀₁ heq
  have hd : ∀ τ ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
        ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ) 0 τ :=
    fun τ hτ ↦ hasDerivAt_higherOrderDivPairing_zero hF hk w c hc hΦ_cont hΦ_bdry hU hFU
      (hB_deriv τ hτ) (hE τ hτ) (hE_cont τ hτ) (hupd τ hτ)
  refine (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
    (f := fun s ↦ ∑ t : ι, w t * ∑ ν ∈ afMomentIndexSet k,
      ⟪gradMomentCoeff (F t) (c t) ν, FiniteElement.triArea (F t) • BMom s t ν⟫_ℝ)
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ ?_) (right_mem_Icc.mpr ht₀₁) (left_mem_Icc.mpr ht₀₁)
  rw [(hd τ hτ).differentiableAt.fderivWithin (uniqueDiffOn_Icc ht_lt τ hτ),
    (hd τ hτ).hasFDerivAt.fderiv]
  simp

end GlobalHigherOrderInvolutions

/-! ### 4. Simplicial Involution Counting Formulas (`\ref{rem:3d}`) -/

section InvolutionCounting

/-- Number of boundary-supported discrete involutions on a single triangle (`n_v = 3`,
`n_edges = 3`): `3` for `k ≤ 2` and `3 + 3 * (k - 2)` for `k > 2` (`paperV5.tex`, Remark
`\ref{rem:3d}`, line 536). -/
def triBoundaryInvolutionCount (k : ℕ) : ℕ :=
  if k ≤ 2 then 3 else 3 + 3 * (k - 2)

/-- Number of boundary-supported discrete involutions on a single tetrahedron (`n_v = 4`,
`n_edges = 6`, `n_faces = 4`): `4 + 6 * max (k - 2) 0 + 4 * max (k - 3) 0` (`paperV5.tex`, Remark
`\ref{rem:3d}`, line 538). -/
def tetBoundaryInvolutionCount (k : ℕ) : ℕ :=
  4 + 6 * max (k - 2) 0 + 4 * max (k - 3) 0

theorem triBoundaryInvolutionCount_of_le_two {k : ℕ} (hk : k ≤ 2) :
    triBoundaryInvolutionCount k = 3 :=
  ite_eq_left_iff.mpr fun h ↦ (h hk).elim

theorem triBoundaryInvolutionCount_of_two_lt {k : ℕ} (hk : 2 < k) :
    triBoundaryInvolutionCount k = 3 + 3 * (k - 2) :=
  ite_eq_right_iff.mpr fun h ↦ (Nat.not_le.mpr hk h).elim

theorem triBoundaryInvolutionCount_three : triBoundaryInvolutionCount 3 = 6 := by decide

theorem tetBoundaryInvolutionCount_three : tetBoundaryInvolutionCount 3 = 10 := by decide

theorem tetBoundaryInvolutionCount_four : tetBoundaryInvolutionCount 4 = 20 := by decide

end InvolutionCounting

end Papers.arxiv_2610_04349
