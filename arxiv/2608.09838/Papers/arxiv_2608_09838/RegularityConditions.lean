module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin
   Li, Ye Ji, Chun-Gang Zhu, "Bijectivity analysis of rational T-spline surfaces via Bernstein
   representations", arXiv:2608.09838, https://arxiv.org/abs/2608.09838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_09838.GramBernstein
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regularity Criteria, Gram–Rank Foundations, and Corner-Sign Analysis

Formalization of Sections 3.3 and 3.4 of `arXiv:2608.09838v1`:

- **Gram–rank and local regularity foundations** (`Section 3.3`): the rank identity
  $\mathrm{rank}(A^\top A) = \mathrm{rank}(A)$, pointwise regularity
  `Papers.arxiv_2608_09838.IsRegularAt` (full column rank $2$ of the Jacobian matrix),
  equivalence with injectivity of the Fréchet derivative, local injectivity and local $C^1$
  diffeomorphism from $C^1$-regularity
  (`Papers.arxiv_2608_09838.locallyInjectiveAt_of_contDiffAt_isRegularAt` and
  `Papers.arxiv_2608_09838.localOpenPartialHomeomorph_of_contDiffAt_isRegularAt`), and the
  Gram-determinant criterion (`Papers.arxiv_2608_09838.isRegularAt_of_det_gramMatrix_ne_zero`,
  `Papers.arxiv_2608_09838.det_gramMatrix_pos_of_isRegularAt`).
- **Sufficient condition for elementwise regularity and sharpness** (`Section 3.3`): strict
  interior positivity of the Gram determinant and interior regularity/local injectivity for
  rational Bézier patches whose Gram numerator coefficients are nonnegative with at least one
  strictly positive entry
  (`Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_pos_of_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.isRegularAt_interior_of_nonneg`), together with a
  concrete degree-$(2, 1)$ sharpness witness
  (`Papers.arxiv_2608_09838.exists_pos_regular_patch_with_neg_gramCoeff`).
- **Corner-sign analysis, counterexamples, and repaired corner theorem** (`Section 3.4`):
  unconditional corner nonnegativity
  (`Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_nonneg`), explicit
  bi-degree $(3, 1)$ counterexamples to the unguarded corner-sign and interior-rank claims for
  injective patches (`Papers.arxiv_2608_09838.counterexample_injective_interior_gramDet_zero`,
  `Papers.arxiv_2608_09838.counterexample_injective_unequal_corner_signs`,
  `Papers.arxiv_2608_09838.counterexample_rational_injective_unequal_corner_signs`), and the
  repaired corner-positivity theorems under corner regularity
  (`Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_pos_of_regular`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_pos_of_regular`).

## Main declarations

- `Papers.arxiv_2608_09838.rank_transpose_mul_self_eq`, `Papers.arxiv_2608_09838.IsRegularAt`,
  `Papers.arxiv_2608_09838.isRegularAt_def`,
  `Papers.arxiv_2608_09838.isRegularAt_iff`,
  `Papers.arxiv_2608_09838.isRegularAt_iff_injective_fderiv`,
  `Papers.arxiv_2608_09838.locallyInjectiveAt_of_contDiffAt_isRegularAt`,
  `Papers.arxiv_2608_09838.localOpenPartialHomeomorph_of_contDiffAt_isRegularAt`,
  `Papers.arxiv_2608_09838.isRegularAt_of_det_gramMatrix_ne_zero`,
  `Papers.arxiv_2608_09838.det_gramMatrix_pos_of_isRegularAt`,
  `Papers.arxiv_2608_09838.isRegularAt_iff_det_gramMatrix_pos`
- `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_pos_of_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.isRegularAt_interior_of_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.not_exists_nonpos_gramNumerator`,
  `Papers.arxiv_2608_09838.exists_pos_regular_patch_with_neg_gramCoeff`
- `Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_nonneg`,
  `Papers.arxiv_2608_09838.counterexample_injective_interior_gramDet_zero`,
  `Papers.arxiv_2608_09838.counterexample_injective_unequal_corner_signs`,
  `Papers.arxiv_2608_09838.counterexample_rational_injective_unequal_corner_signs`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_pos_of_regular`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_pos_of_regular`

## Source correspondence

From `jssc-module.tex` (`arXiv:2608.09838v1`):
- Section 3.3 (lines 377–382): `Papers.arxiv_2608_09838.rank_transpose_mul_self_eq`.
- Section 3.3: `Papers.arxiv_2608_09838.IsRegularAt` captures pointwise full
  column rank; `Papers.arxiv_2608_09838.locallyInjectiveAt_of_contDiffAt_isRegularAt` and
  `Papers.arxiv_2608_09838.localOpenPartialHomeomorph_of_contDiffAt_isRegularAt` establish local
  injectivity and local $C^1$-diffeomorphism under continuous differentiability (`ContDiffAt ℝ 1`,
  satisfied automatically on rational Bézier patches with $W^e \neq 0$).
- Section 3.3 (lines 391–408): `Papers.arxiv_2608_09838.isRegularAt_of_det_gramMatrix_ne_zero`.
- Section 3.3:
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_pos_of_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.isRegularAt_interior_of_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.not_exists_nonpos_gramNumerator`.
- Section 3.3 (Remark 1): `Papers.arxiv_2608_09838.exists_pos_regular_patch_with_neg_gramCoeff`.
- Section 3.4:
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_nonneg`,
  `Papers.arxiv_2608_09838.counterexample_injective_interior_gramDet_zero`,
  `Papers.arxiv_2608_09838.counterexample_injective_unequal_corner_signs`,
  `Papers.arxiv_2608_09838.counterexample_rational_injective_unequal_corner_signs`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_pos_of_regular`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_pos_of_regular`.

## Formalization Notes

- In Section 3.3 (lines 412–413), the text remarks that the analysis for the negative-coefficient
  case follows analogously; however, Cauchy–Schwarz forces
  $\mathcal{S}_{D^e}(\xi, \eta) \ge 0$ everywhere, so no rational Bézier patch can have all
  $D^e_{rs} \le 0$ with at least one $D^e_{r_0 s_0} < 0$
  (`Papers.arxiv_2608_09838.RationalBezierPatch.not_exists_nonpos_gramNumerator`).
- In Section 3.4 (, lines 506–573):
  1. Corner nonnegativity holds unconditionally by Cauchy–Schwarz without any injectivity
     hypothesis (`Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_nonneg`,
     `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_nonneg`).
  2. The proof step at lines 533–538 asserting that an injective $C^1$ Bézier surface on
     $[0, 1]^2$ has full-rank Jacobian and $\det(\mathcal{J}^\top \mathcal{J}) > 0$ throughout
     $(0, 1)^2$ fails for the globally injective bi-degree $(3, 1)$ surface
     $((u - 1/2)^3, v, 0)$
     (`Papers.arxiv_2608_09838.counterexample_injective_interior_gramDet_zero`).
  3. The statement that injectivity on $[0, 1]^2$ forces all four corner coefficients to share the
     same sign fails for the globally injective bi-degree $(3, 1)$ surface $(u^3, v, 0)$, which has
     $D_{0,0} = D_{0,2} = 0$ and $D_{10,0} = D_{10,2} = 9 > 0$
     (`Papers.arxiv_2608_09838.counterexample_injective_unequal_corner_signs`, and in the
     rational formulation
     `Papers.arxiv_2608_09838.counterexample_rational_injective_unequal_corner_signs`).
  4. Replacing global injectivity by regularity at the four corners yields strict positivity of
     all four corner coefficients
     (`Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_pos_of_regular`,
     `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_pos_of_regular`).
-/

@[expose] public section

namespace Papers.arxiv_2608_09838

open PaperLib

section RegularityFoundations

open scoped Matrix Topology

/-- For any real finite matrix $A$, $\mathrm{rank}(A^\top A) = \mathrm{rank}(A)$. -/
theorem rank_transpose_mul_self_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (Aᵀ * A).rank = A.rank :=
  Matrix.rank_transpose_mul_self A

/-- Local regularity of `f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)` at `z`:
`f` is Fréchet differentiable at `z` and its Jacobian matrix has full column rank `2`. -/
def IsRegularAt {d : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ f z ∧ (jacobianMatrix f z).rank = 2

/-- Definitional unfolding of `Papers.arxiv_2608_09838.IsRegularAt`. -/
theorem isRegularAt_def {d : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    IsRegularAt f z = (DifferentiableAt ℝ f z ∧ (jacobianMatrix f z).rank = 2) := rfl

@[simp, grind =]
theorem isRegularAt_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    IsRegularAt f z ↔ DifferentiableAt ℝ f z ∧ (jacobianMatrix f z).rank = 2 := Iff.rfl

/-- At a point of differentiability, `IsRegularAt f z` holds if and only if the Fréchet
derivative `fderiv ℝ f z` is injective. -/
theorem isRegularAt_iff_injective_fderiv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f z) :
    IsRegularAt f z ↔ Function.Injective (fderiv ℝ f z) := by
  rw [isRegularAt_iff, and_iff_right hf]
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let bd := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (fderiv ℝ f z).toLinearMap
  have hrank : (jacobianMatrix f z).rank = Module.finrank ℝ (LinearMap.range L) := by
    rw [jacobianMatrix_def,
      Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b₂ bd L) bd b₂,
      Matrix.toLin_toMatrix]
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_euclideanSpace_fin] at hdim
  rw [hrank]
  constructor
  · intro hr
    have hker0 : Module.finrank ℝ (LinearMap.ker L) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hker0
    exact LinearMap.ker_eq_bot.mp hker0
  · intro hinj
    have hker0 : Module.finrank ℝ (LinearMap.ker L) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    omega

/-- Full column rank at a $C^1$ point implies local injectivity on an open neighborhood. -/
theorem locallyInjectiveAt_of_contDiffAt_isRegularAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)}
    (hc1 : ContDiffAt ℝ 1 f z) (hreg : IsRegularAt f z) :
    ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn f U := by
  have hdiff : DifferentiableAt ℝ f z := hreg.1
  have hinj : Function.Injective (fderiv ℝ f z) :=
    (isRegularAt_iff_injective_fderiv hdiff).mp hreg
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f z) z :=
    hc1.hasStrictFDerivAt hdiff.hasFDerivAt one_ne_zero
  obtain ⟨K, hK, hanti⟩ :=
    (fderiv ℝ f z).toLinearMap.injective_iff_antilipschitz.mp hinj
  obtain ⟨s, hs, happ⟩ :=
    hstrict.approximates_deriv_on_nhds (c := (2 * K)⁻¹) (Or.inr (by positivity))
  obtain ⟨U, hUs, hUopen, hzU⟩ := mem_nhds_iff.mp hs
  refine ⟨U, hUopen.mem_nhds hzU, hUopen, fun x hx y hy hxy ↦ ?_⟩
  have hbound : ‖x - y‖ ≤ (K : ℝ) * ‖fderiv ℝ f z (x - y)‖ :=
    ContinuousLinearMap.bound_of_antilipschitz (fderiv ℝ f z) hanti (x - y)
  have happrox := happ x (hUs hx) y (hUs hy)
  rw [hxy, sub_self, zero_sub, norm_neg] at happrox
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  have hle : ‖x - y‖ ≤ (2⁻¹ : ℝ) * ‖x - y‖ := by
    calc
      ‖x - y‖ ≤ (K : ℝ) * ‖fderiv ℝ f z (x - y)‖ := hbound
      _ ≤ (K : ℝ) * (((2 * K : NNReal)⁻¹ : NNReal) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left happrox hKpos.le
      _ = (2⁻¹ : ℝ) * ‖x - y‖ := by
        push_cast
        field_simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))

/-- When $d = 2$, a $C^1$ regular point admits a local open partial homeomorphism with $C^1$
local inverse at `f z`. -/
theorem localOpenPartialHomeomorph_of_contDiffAt_isRegularAt
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)}
    (hc1 : ContDiffAt ℝ 1 f z) (hreg : IsRegularAt f z) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = f ∧
      z ∈ φ.source ∧ f z ∈ φ.target ∧ ContDiffAt ℝ 1 φ.symm (f z) := by
  have hdiff : DifferentiableAt ℝ f z := hreg.1
  have hinj : Function.Injective (fderiv ℝ f z) :=
    (isRegularAt_iff_injective_fderiv hdiff).mp hreg
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (fderiv ℝ f z).toLinearMap.linearEquivOfInjective hinj rfl
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := e.toContinuousLinearEquiv
  have hL_eq : (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = fderiv ℝ f z := by
    ext x
    rfl
  have hL : HasFDerivAt f (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z := by
    rw [hL_eq]
    exact hdiff.hasFDerivAt
  refine ⟨(hc1.hasStrictFDerivAt hL one_ne_zero).toOpenPartialHomeomorph f, rfl,
    (hc1.hasStrictFDerivAt hL one_ne_zero).mem_toOpenPartialHomeomorph_source,
    (hc1.hasStrictFDerivAt hL one_ne_zero).image_mem_toOpenPartialHomeomorph_target, ?_⟩
  exact hc1.to_localInverse hL one_ne_zero

/-- Nonvanishing Gram determinant at a differentiable point implies full rank $2$ of both the
Gram and Jacobian matrices, injectivity of `fderiv ℝ f z`, and `IsRegularAt f z`. -/
theorem isRegularAt_of_det_gramMatrix_ne_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f z)
    (hdet : (gramMatrix f z).det ≠ 0) :
    (gramMatrix f z).rank = 2 ∧ (jacobianMatrix f z).rank = 2 ∧
      Function.Injective (fderiv ℝ f z) ∧ IsRegularAt f z := by
  have hgram : (gramMatrix f z).rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hjac : (jacobianMatrix f z).rank = 2 := by
    rw [← rank_transpose_mul_self_eq (jacobianMatrix f z), ← gramMatrix_def]
    exact hgram
  have hreg : IsRegularAt f z := (isRegularAt_iff f z).mpr ⟨hf, hjac⟩
  exact ⟨hgram, hjac, (isRegularAt_iff_injective_fderiv hf).mp hreg, hreg⟩

/-- Regularity at `z` implies strict positivity of the Gram determinant `(gramMatrix f z).det`. -/
theorem det_gramMatrix_pos_of_isRegularAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} (hreg : IsRegularAt f z) :
    0 < (gramMatrix f z).det := by
  have hinj : Function.Injective (fderiv ℝ f z) :=
    (isRegularAt_iff_injective_fderiv hreg.1).mp hreg
  let v : Fin 2 → EuclideanSpace ℝ (Fin d) :=
    ![fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)]
  have hv_eq : v = fun j : Fin 2 ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
    ext j
    fin_cases j <;> rfl
  have hli_basis : LinearIndependent ℝ (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hli : LinearIndependent ℝ v := by
    rw [hv_eq]
    exact hli_basis.map' (fderiv ℝ f z).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have hdet_ne : (gramMatrix f z).det ≠ 0 := by
    rw [gramMatrix_eq_gram]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  exact lt_of_le_of_ne (gramMatrix_det_nonneg f z) hdet_ne.symm

/-- At a differentiable point `z`, `IsRegularAt f z` holds iff `0 < (gramMatrix f z).det`. -/
theorem isRegularAt_iff_det_gramMatrix_pos {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f z) :
    IsRegularAt f z ↔ 0 < (gramMatrix f z).det :=
  ⟨det_gramMatrix_pos_of_isRegularAt,
    fun hpos ↦ (isRegularAt_of_det_gramMatrix_ne_zero hf hpos.ne').2.2.2⟩

end RegularityFoundations

section SufficientRegularity

open scoped Topology

namespace RationalBezierPatch

/-- Sufficient condition for elementwise regularity: if `P.denom > 0` on $[0, 1]^2$, all
Bernstein coefficients of `P.gramNumerator` are nonnegative, and at least one coefficient is
strictly positive, then `(gramMatrix P.evalVec !₂[ξ, η]).det > 0` on $(0, 1)^2$. -/
theorem det_gramMatrix_pos_of_nonneg {p q d : ℕ} (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 < P.denom ξ η)
    (hnonneg : ∀ r s, 0 ≤ P.gramNumerator r s)
    (hpos : ∃ r₀ s₀, 0 < P.gramNumerator r₀ s₀)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (gramMatrix P.evalVec !₂[ξ, η]).det := by
  have hW_pos : 0 < P.denom ξ η :=
    hW ξ (Set.Ioo_subset_Icc_self hξ) η (Set.Ioo_subset_Icc_self hη)
  rw [det_gramMatrix_evalVec_eq_bernstein P hW_pos.ne']
  exact mul_pos (div_pos one_pos (pow_pos hW_pos 8)) (Bezier.patch_pos hnonneg hpos hξ hη)

/-- Under the sufficient Gram-coefficient condition of `det_gramMatrix_pos_of_nonneg`, the
rational Bézier element `P.evalVec` is regular and locally injective at every interior point
`!₂[ξ, η]` with `(ξ, η) ∈ (0, 1)^2`. -/
theorem isRegularAt_interior_of_nonneg {p q d : ℕ} (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 < P.denom ξ η)
    (hnonneg : ∀ r s, 0 ≤ P.gramNumerator r s)
    (hpos : ∃ r₀ s₀, 0 < P.gramNumerator r₀ s₀)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsRegularAt P.evalVec !₂[ξ, η] ∧
      ∃ U ∈ 𝓝 !₂[ξ, η], IsOpen U ∧ Set.InjOn P.evalVec U := by
  have hW_ne : P.denom ξ η ≠ 0 :=
    (hW ξ (Set.Ioo_subset_Icc_self hξ) η (Set.Ioo_subset_Icc_self hη)).ne'
  have hc1 : ContDiffAt ℝ 1 P.evalVec !₂[ξ, η] := (P.contDiffAt_evalVec hW_ne).of_le le_top
  have hdiff : DifferentiableAt ℝ P.evalVec !₂[ξ, η] := hc1.differentiableAt one_ne_zero
  have hdet : 0 < (gramMatrix P.evalVec !₂[ξ, η]).det :=
    P.det_gramMatrix_pos_of_nonneg hW hnonneg hpos hξ hη
  have hreg : IsRegularAt P.evalVec !₂[ξ, η] :=
    (isRegularAt_iff_det_gramMatrix_pos hdiff).mpr hdet
  exact ⟨hreg, locallyInjectiveAt_of_contDiffAt_isRegularAt hc1 hreg⟩

/-- Impossibility of the negative-coefficient case in Section 3.3: no rational Bézier patch can
have all Gram numerator coefficients `≤ 0` with at least one strictly negative entry, because
`Bezier.patch P.gramNumerator (1 / 2) (1 / 2) ≥ 0` by Cauchy–Schwarz whereas Bernstein basis
polynomials are strictly positive at `(1 / 2, 1 / 2)`. -/
theorem not_exists_nonpos_gramNumerator (p q d : ℕ) :
    ¬ ∃ P : RationalBezierPatch (p + 1) (q + 1) d,
      (∀ r s, P.gramNumerator r s ≤ 0) ∧ ∃ r₀ s₀, P.gramNumerator r₀ s₀ < 0 := by
  rintro ⟨P, hnonpos, r₀, s₀, hneg⟩
  have hpos_neg : 0 < Bezier.patch (fun r s ↦ -P.gramNumerator r s) (1 / 2) (1 / 2) :=
    Bezier.patch_pos (fun r s ↦ neg_nonneg.mpr (hnonpos r s))
      ⟨r₀, s₀, neg_pos.mpr hneg⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have heq : Bezier.patch (fun r s ↦ -P.gramNumerator r s) (1 / 2) (1 / 2) =
      -Bezier.patch P.gramNumerator (1 / 2) (1 / 2) := by
    simp only [Bezier.patch_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  linarith [P.patch_gramNumerator_nonneg (1 / 2) (1 / 2)]

end RationalBezierPatch

section WitnessHelpers

private lemma hasFDerivAt_coord3 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' c₁ c₂ u v : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' u) (hf₁ : HasDerivAt f₁ f₁' u) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ (w 0), f₁ (w 0) + c₁ * w 1, c₂ * w 1])
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight !₂[f₀', f₁', 0] +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight !₂[0, c₁, c₂])
      !₂[u, v] := by
  have hproj0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) !₂[u, v] :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hproj1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) !₂[u, v] :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hf₀' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ f₀ (w 0))
      (f₀' • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) !₂[u, v] :=
    hf₀.comp_hasFDerivAt !₂[u, v] hproj0
  have hf₁' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ f₁ (w 0) + c₁ * w 1)
      (f₁' • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        c₁ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) !₂[u, v] :=
    (hf₁.comp_hasFDerivAt !₂[u, v] hproj0).add (hproj1.const_mul c₁)
  have hf₂' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ c₂ * w 1)
      (c₂ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) !₂[u, v] :=
    hproj1.const_mul c₂
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have heq :
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ (w 0), f₁ (w 0) + c₁ * w 1, c₂ * w 1]) =
        fun w ↦ f₀ (w 0) • e₀ + (f₁ (w 0) + c₁ * w 1) • e₁ + (c₂ * w 1) • e₂ := by
    ext w i
    fin_cases i <;> simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply]
  rw [heq]
  refine ((hf₀'.smul_const e₀).add (hf₁'.smul_const e₁)).add (hf₂'.smul_const e₂)
    |>.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  ext i
  fin_cases i <;> simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply] <;> ring

private lemma det_gramMatrix_coord3 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' c₁ c₂ u v : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' u) (hf₁ : HasDerivAt f₁ f₁' u) :
    (gramMatrix
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ (w 0), f₁ (w 0) + c₁ * w 1, c₂ * w 1])
      !₂[u, v]).det =
      f₀' ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + f₁' ^ 2 * c₂ ^ 2 := by
  rw [det_gramMatrix_eq_of_hasFDerivAt (hasFDerivAt_coord3 hf₀ hf₁)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma differentiableAt_coord3 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' c₁ c₂ u v : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' u) (hf₁ : HasDerivAt f₁ f₁' u) :
    DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ (w 0), f₁ (w 0) + c₁ * w 1, c₂ * w 1])
      !₂[u, v] :=
  (hasFDerivAt_coord3 hf₀ hf₁).differentiableAt

private lemma patch_fin3_fin2_eq (C : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3)) (u v : ℝ) :
    Bezier.patch C u v =
      ((1 - u) ^ 2 * (1 - v)) • C 0 0 + ((1 - u) ^ 2 * v) • C 0 1 +
        (2 * u * (1 - u) * (1 - v)) • C 1 0 + (2 * u * (1 - u) * v) • C 1 1 +
        (u ^ 2 * (1 - v)) • C 2 0 + (u ^ 2 * v) • C 2 1 := by
  have hb10 : (bernsteinPolynomial ℝ 1 0).eval v = 1 - v := by
    simp [bernsteinPolynomial]
  have hb11 : (bernsteinPolynomial ℝ 1 1).eval v = v := by
    simp [bernsteinPolynomial]
  have hb20 : (bernsteinPolynomial ℝ 2 0).eval u = (1 - u) ^ 2 := by
    simp [bernsteinPolynomial]
  have hb21 : (bernsteinPolynomial ℝ 2 1).eval u = 2 * u * (1 - u) := by
    simp [bernsteinPolynomial]
  have hb22 : (bernsteinPolynomial ℝ 2 2).eval u = u ^ 2 := by
    simp [bernsteinPolynomial]
  rw [Bezier.patch_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Fin.val_one, Fin.val_two, hb10, hb11, hb20, hb21, hb22, ← add_assoc]
  rfl

private lemma patch_fin4_fin2_eq (C : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3)) (u v : ℝ) :
    Bezier.patch C u v =
      ((1 - u) ^ 3 * (1 - v)) • C 0 0 + ((1 - u) ^ 3 * v) • C 0 1 +
        (3 * u * (1 - u) ^ 2 * (1 - v)) • C 1 0 + (3 * u * (1 - u) ^ 2 * v) • C 1 1 +
        (3 * u ^ 2 * (1 - u) * (1 - v)) • C 2 0 + (3 * u ^ 2 * (1 - u) * v) • C 2 1 +
        (u ^ 3 * (1 - v)) • C 3 0 + (u ^ 3 * v) • C 3 1 := by
  have hb10 : (bernsteinPolynomial ℝ 1 0).eval v = 1 - v := by
    simp [bernsteinPolynomial]
  have hb11 : (bernsteinPolynomial ℝ 1 1).eval v = v := by
    simp [bernsteinPolynomial]
  have hb30 : (bernsteinPolynomial ℝ 3 0).eval u = (1 - u) ^ 3 := by
    simp [bernsteinPolynomial]
  have hb31 : (bernsteinPolynomial ℝ 3 1).eval u = 3 * u * (1 - u) ^ 2 := by
    simp [bernsteinPolynomial]
  have hb32 : (bernsteinPolynomial ℝ 3 2).eval u = 3 * u ^ 2 * (1 - u) := by
    simp [bernsteinPolynomial, Nat.choose]
  have hb33 : (bernsteinPolynomial ℝ 3 3).eval u = u ^ 3 := by
    simp [bernsteinPolynomial]
  rw [Bezier.patch_apply, Fin.sum_univ_four]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    hb10, hb11, hb30, hb31, hb32, hb33, ← add_assoc]
  rfl

end WitnessHelpers

private noncomputable def sharpnessCtrl : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun i j ↦ !₂[if i = 1 then (1 / 2 : ℝ) else 0, (i : ℝ) / 20, (j : ℝ)]

private lemma sharpnessCtrl_patch (u v : ℝ) :
    Bezier.patch sharpnessCtrl u v = !₂[u - u ^ 2, (1 / 10 : ℝ) * u, v] := by
  rw [patch_fin3_fin2_eq]
  ext i
  fin_cases i <;> dsimp <;> simp [sharpnessCtrl] <;> ring

private lemma sharpnessCtrl_gramNumerator_val :
    nonRationalGramNumerator sharpnessCtrl 3 0 = -19 / 100 := by
  let U := Bezier.diffCtrlFst sharpnessCtrl
  let V := Bezier.diffCtrlSnd sharpnessCtrl
  let A := Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin 3))) U U
  let B := Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin 3))) V V
  let D := Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin 3))) U V
  have hU0 : ∀ j : Fin 2, U 0 j = !₂[1, 1 / 10, 0] := fun j ↦ by
    ext i
    dsimp only [U]
    rw [Bezier.diffCtrlFst_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> simp [sharpnessCtrl] <;> norm_num
  have hU1 : ∀ j : Fin 2, U 1 j = !₂[-1, 1 / 10, 0] := fun j ↦ by
    ext i
    dsimp only [U]
    rw [Bezier.diffCtrlFst_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> simp [sharpnessCtrl] <;> norm_num
  have hV : ∀ i : Fin 3, V i 0 = !₂[0, 0, 1] := fun i ↦ by
    ext k
    dsimp only [V]
    rw [Bezier.diffCtrlSnd_apply]
    fin_cases k <;> fin_cases i <;> dsimp <;> simp [sharpnessCtrl]
  have hA0 : A 0 0 = 101 / 100 := by
    dsimp only [A]
    rw [Bezier.convPatch_apply]
    simp [hU0, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hA1 : A 1 0 = -99 / 100 := by
    dsimp only [A]
    rw [Bezier.convPatch_apply]
    simp [Fin.sum_univ_two, hU0, hU1, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hA2 : A 2 0 = 101 / 100 := by
    dsimp only [A]
    rw [Bezier.convPatch_apply]
    simp [Fin.sum_univ_two, hU1, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  have hc41 : Nat.choose 4 1 = 4 := by decide
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hc21 : Nat.choose 2 1 = 2 := by decide
  have hB : ∀ r : Fin 5, B r 0 = 1 := fun r ↦ by
    dsimp only [B]
    rw [Bezier.convPatch_apply]
    have h11 : inner ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    fin_cases r <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
          innerₗ_apply_apply, hV, h11, Nat.choose_zero_right, Nat.choose_self,
          hc21, hc41, hc42, hc43]
        norm_num
  have hD : ∀ (r : Fin 4) (s : Fin 2), D r s = 0 := fun r s ↦ by
    dsimp only [D]
    rw [Bezier.convPatch_apply]
    have h0v : ∀ j : Fin 2,
        inner ℝ (U 0 j) (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = 0 := fun j ↦ by
      simp [hU0 j, PiLp.inner_apply, Fin.sum_univ_three]
    have h1v : ∀ j : Fin 2,
        inner ℝ (U 1 j) (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = 0 := fun j ↦ by
      simp [hU1 j, PiLp.inner_apply, Fin.sum_univ_three]
    simp [Fin.sum_univ_two, hV, h0v, h1v]
  rw [nonRationalGramNumerator_apply]
  change Bezier.prodPatch A B 3 0 - Bezier.prodPatch D D 3 0 = -19 / 100
  have hDD : Bezier.prodPatch D D 3 0 = 0 := by
    rw [Bezier.prodPatch_apply, Bezier.convPatch_apply]
    simp [hD]
  rw [hDD, sub_zero, Bezier.prodPatch_apply, Bezier.convPatch_apply]
  have hA1' : A (Fin.succ 0) 0 = -99 / 100 := hA1
  have hA2' : A (Fin.succ 0).succ 0 = 101 / 100 := hA2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    LinearMap.lsmul_apply, smul_eq_mul, show (3 : Fin 7).val = 3 from rfl,
    hA0, hA1', hA2', hB, Nat.choose_zero_right, Nat.choose_self, hc21, hc41, hc42, hc43, hc63]
  norm_num

/-- Sharpness witness for Remark 1: the globally injective degree-$(2, 1)$ Bézier surface
$S(u, v) = (u - u^2, \frac{1}{10} u, v)$ has Gram determinant $\ge \frac{1}{100} > 0$ and is
regular everywhere on $\mathbb{R}^2$, yet its Bernstein Gram numerator coefficient $D_{3,0} =
-\frac{19}{100} < 0$. -/
theorem exists_pos_regular_patch_with_neg_gramCoeff :
    ∃ C : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3),
      (∀ u v, Bezier.patch C u v = !₂[u - u ^ 2, (1 / 10 : ℝ) * u, v]) ∧
      Function.Injective (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch C (z 0) (z 1)) ∧
      (∀ u v, (1 / 100 : ℝ) ≤
        (gramMatrix (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch C (z 0) (z 1))
          !₂[u, v]).det) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        IsRegularAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch C (w 0) (w 1)) z) ∧
      nonRationalGramNumerator C 3 0 = -19 / 100 ∧
      nonRationalGramNumerator C 3 0 < 0 := by
  refine ⟨sharpnessCtrl, sharpnessCtrl_patch, ?_, ?_, ?_, sharpnessCtrl_gramNumerator_val, ?_⟩
  · intro z₁ z₂ hz
    dsimp only at hz
    rw [sharpnessCtrl_patch, sharpnessCtrl_patch] at hz
    have h0 : z₁ 0 = z₂ 0 := by
      have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hz
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
      linarith
    have h1 : z₁ 1 = z₂ 1 := by
      have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hz
      simpa using hcoord
    ext i
    fin_cases i <;> assumption
  · intro u v
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch sharpnessCtrl (w 0) (w 1)) =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[w 0 - (w 0) ^ 2, (1 / 10 : ℝ) * w 0, w 1] := by
      funext w
      exact sharpnessCtrl_patch (w 0) (w 1)
    have hf₀ : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * u) u := by
      simpa using (hasDerivAt_id' u).fun_sub (hasDerivAt_pow 2 u)
    have hf₁ : HasDerivAt (fun x : ℝ ↦ (1 / 10 : ℝ) * x) (1 / 10) u := by
      simpa using (hasDerivAt_id' u).const_mul (1 / 10 : ℝ)
    rw [hfun]
    have hdet := det_gramMatrix_coord3 (c₁ := 0) (c₂ := 1) (v := v) hf₀ hf₁
    simp only [zero_mul, add_zero, one_mul] at hdet
    rw [hdet]
    nlinarith [sq_nonneg (1 - 2 * u)]
  · intro z
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch sharpnessCtrl (w 0) (w 1)) =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[w 0 - (w 0) ^ 2, (1 / 10 : ℝ) * w 0, w 1] := by
      funext w
      exact sharpnessCtrl_patch (w 0) (w 1)
    have hf₀ : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * z 0) (z 0) := by
      simpa using (hasDerivAt_id' (z 0)).fun_sub (hasDerivAt_pow 2 (z 0))
    have hf₁ : HasDerivAt (fun x : ℝ ↦ (1 / 10 : ℝ) * x) (1 / 10) (z 0) := by
      simpa using (hasDerivAt_id' (z 0)).const_mul (1 / 10 : ℝ)
    have hz_eq : z = !₂[z 0, z 1] := by
      ext i
      fin_cases i <;> rfl
    have hdiff : DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch sharpnessCtrl (w 0) (w 1)) z := by
      rw [hfun, hz_eq]
      simpa using differentiableAt_coord3 (c₁ := 0) (c₂ := 1) (v := z 1) hf₀ hf₁
    have hdet_ne : (gramMatrix
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch sharpnessCtrl (w 0) (w 1)) z).det ≠ 0 := by
      rw [hfun, hz_eq]
      have hdet := det_gramMatrix_coord3 (c₁ := 0) (c₂ := 1) (v := z 1) hf₀ hf₁
      simp only [zero_mul, add_zero, one_mul] at hdet
      rw [hdet]
      nlinarith [sq_nonneg (1 - 2 * z 0)]
    exact (isRegularAt_of_det_gramMatrix_ne_zero hdiff hdet_ne).2.2.2
  · rw [sharpnessCtrl_gramNumerator_val]
    norm_num

end SufficientRegularity

section CornerSignAnalysis

/-- All four corner coefficients of `nonRationalGramNumerator C` are unconditionally nonnegative
by Cauchy–Schwarz (no injectivity hypothesis needed). -/
theorem nonRationalGramNumerator_corners_nonneg {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ nonRationalGramNumerator C 0 0 ∧
      0 ≤ nonRationalGramNumerator C (Fin.last (4 * m + 2)) 0 ∧
      0 ≤ nonRationalGramNumerator C 0 (Fin.last (4 * n + 2)) ∧
      0 ≤ nonRationalGramNumerator C (Fin.last (4 * m + 2)) (Fin.last (4 * n + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nonRationalGramNumerator_zero_zero]; exact gramMatrix_det_nonneg _ _
  · rw [nonRationalGramNumerator_last_zero]; exact gramMatrix_det_nonneg _ _
  · rw [nonRationalGramNumerator_zero_last]; exact gramMatrix_det_nonneg _ _
  · rw [nonRationalGramNumerator_last_last]; exact gramMatrix_det_nonneg _ _

/-- All four corner coefficients of `P.gramNumerator` are unconditionally nonnegative by
Cauchy–Schwarz (no injectivity or weight hypothesis needed). -/
theorem RationalBezierPatch.gramNumerator_corners_nonneg {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) :
    0 ≤ P.gramNumerator 0 0 ∧
      0 ≤ P.gramNumerator (Fin.last (8 * p + 6)) 0 ∧
      0 ≤ P.gramNumerator 0 (Fin.last (8 * q + 6)) ∧
      0 ≤ P.gramNumerator (Fin.last (8 * p + 6)) (Fin.last (8 * q + 6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Bezier.patch_zero_zero P.gramNumerator]; exact P.patch_gramNumerator_nonneg 0 0
  · rw [← Bezier.patch_one_zero P.gramNumerator]; exact P.patch_gramNumerator_nonneg 1 0
  · rw [← Bezier.patch_zero_one P.gramNumerator]; exact P.patch_gramNumerator_nonneg 0 1
  · rw [← Bezier.patch_one_one P.gramNumerator]; exact P.patch_gramNumerator_nonneg 1 1

private noncomputable def counterCtrl1 : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun i j ↦ !₂[![(-1 / 8 : ℝ), 1 / 8, -1 / 8, 1 / 8] i, (j : ℝ), 0]

private lemma counterCtrl1_patch (u v : ℝ) :
    Bezier.patch counterCtrl1 u v = !₂[(u - 1 / 2) ^ 3, v, 0] := by
  rw [patch_fin4_fin2_eq]
  ext i
  fin_cases i <;> dsimp <;> simp [counterCtrl1] <;> ring

/-- Counterexample 1 to the proof of the corner-sign theorem in Section 3.4: the bi-degree
$(3, 1)$ Bézier surface $S_1(u, v) = ((u - 1/2)^3, v, 0)$ is globally injective on $\mathbb{R}^2$
(hence on $[0, 1]^2$) and smooth, yet its Gram determinant vanishes at the interior point
$(1/2, 1/2) \in (0, 1)^2$ and $S_1$ is not regular there. -/
theorem counterexample_injective_interior_gramDet_zero :
    ∃ ctrl₁ : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3),
      (∀ u v, Bezier.patch ctrl₁ u v = !₂[(u - 1 / 2) ^ 3, v, 0]) ∧
      Function.Injective
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch ctrl₁ (z 0) (z 1)) ∧
      ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (gramMatrix (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch ctrl₁ (z 0) (z 1))
        !₂[1 / 2, 1 / 2]).det = 0 ∧
      ¬ IsRegularAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch ctrl₁ (z 0) (z 1))
        !₂[1 / 2, 1 / 2] := by
  refine ⟨counterCtrl1, counterCtrl1_patch, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro z₁ z₂ hz
    dsimp only at hz
    rw [counterCtrl1_patch, counterCtrl1_patch] at hz
    have h0cube : (z₁ 0 - 1 / 2) ^ 3 = (z₂ 0 - 1 / 2) ^ 3 := by
      have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hz
      simpa using hcoord
    have h0 : z₁ 0 = z₂ 0 := by
      have hsub := (by decide : Odd 3).strictMono_pow.injective h0cube
      linarith
    have h1 : z₁ 1 = z₂ 1 := by
      have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hz
      simpa using hcoord
    ext i
    fin_cases i <;> assumption
  · have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch counterCtrl1 (w 0) (w 1)) =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[(w 0 - 1 / 2) ^ 3, w 1, 0] := by
      funext w
      exact counterCtrl1_patch (w 0) (w 1)
    have hf₀ : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 3) 0 (1 / 2) := by
      have h := ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).fun_pow 3
      simpa using h
    have hf₁ : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 / 2) := hasDerivAt_const (1 / 2) 0
    rw [hfun]
    have hdet := det_gramMatrix_coord3 (c₁ := 1) (c₂ := 0) (v := 1 / 2) hf₀ hf₁
    simpa using hdet
  · intro hreg
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch counterCtrl1 (w 0) (w 1)) =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[(w 0 - 1 / 2) ^ 3, w 1, 0] := by
      funext w
      exact counterCtrl1_patch (w 0) (w 1)
    have hf₀ : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 3) 0 (1 / 2) := by
      have h := ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).fun_pow 3
      simpa using h
    have hf₁ : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 / 2) := hasDerivAt_const (1 / 2) 0
    have hpos := det_gramMatrix_pos_of_isRegularAt hreg
    rw [hfun] at hpos
    have hdet := det_gramMatrix_coord3 (c₁ := 1) (c₂ := 0) (v := 1 / 2) hf₀ hf₁
    simp only [zero_add, one_mul, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow, add_zero, mul_zero] at hdet
    linarith

private noncomputable def counterCtrl2 : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun i j ↦ !₂[if i = 3 then (1 : ℝ) else 0, (j : ℝ), 0]

private lemma counterCtrl2_patch (u v : ℝ) :
    Bezier.patch counterCtrl2 u v = !₂[u ^ 3, v, 0] := by
  rw [patch_fin4_fin2_eq]
  ext i
  fin_cases i <;> dsimp <;> simp [counterCtrl2] <;> ring

private lemma counterCtrl2_gramDet (u v : ℝ) :
    (gramMatrix (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch counterCtrl2 (z 0) (z 1))
      !₂[u, v]).det = 9 * u ^ 4 := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch counterCtrl2 (w 0) (w 1)) =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[(w 0) ^ 3, w 1, 0] := by
    funext w
    exact counterCtrl2_patch (w 0) (w 1)
  have hf₀ : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have hf₁ : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 u := hasDerivAt_const u 0
  rw [hfun]
  have hdet := det_gramMatrix_coord3 (c₁ := 1) (c₂ := 0) (v := v) hf₀ hf₁
  simp only [zero_add, one_mul, zero_mul, one_pow, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, mul_zero] at hdet
  rw [hdet]
  ring

private lemma counterCtrl2_injective :
    Function.Injective
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch counterCtrl2 (z 0) (z 1)) := by
  intro z₁ z₂ hz
  dsimp only at hz
  rw [counterCtrl2_patch, counterCtrl2_patch] at hz
  have h0cube : (z₁ 0) ^ 3 = (z₂ 0) ^ 3 := by
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hz
    simpa using hcoord
  have h0 : z₁ 0 = z₂ 0 := (by decide : Odd 3).strictMono_pow.injective h0cube
  have h1 : z₁ 1 = z₂ 1 := by
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hz
    simpa using hcoord
  ext i
  fin_cases i <;> assumption

/-- Counterexample 2 to the corner-sign theorem in Section 3.4: the bi-degree $(3, 1)$ Bézier
surface $S_2(u, v) = (u^3, v, 0)$ is globally injective on $\mathbb{R}^2$ (hence on $[0, 1]^2$),
yet its corner Gram numerator coefficients have unequal signs:
$D_{0,0} = D_{0,2} = 0$ while $D_{10,0} = D_{10,2} = 9 > 0$. -/
theorem counterexample_injective_unequal_corner_signs :
    ∃ ctrl₂ : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3),
      (∀ u v, Bezier.patch ctrl₂ u v = !₂[u ^ 3, v, 0]) ∧
      Function.Injective
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch ctrl₂ (z 0) (z 1)) ∧
      nonRationalGramNumerator ctrl₂ 0 0 = 0 ∧
      nonRationalGramNumerator ctrl₂ 0 (Fin.last 2) = 0 ∧
      nonRationalGramNumerator ctrl₂ (Fin.last 10) 0 = 9 ∧
      0 < nonRationalGramNumerator ctrl₂ (Fin.last 10) 0 ∧
      nonRationalGramNumerator ctrl₂ (Fin.last 10) (Fin.last 2) = 9 ∧
      0 < nonRationalGramNumerator ctrl₂ (Fin.last 10) (Fin.last 2) := by
  refine ⟨counterCtrl2, counterCtrl2_patch, counterCtrl2_injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonRationalGramNumerator_zero_zero, counterCtrl2_gramDet]; norm_num
  · rw [nonRationalGramNumerator_zero_last, counterCtrl2_gramDet]; norm_num
  · rw [nonRationalGramNumerator_last_zero, counterCtrl2_gramDet]; norm_num
  · rw [nonRationalGramNumerator_last_zero, counterCtrl2_gramDet]; norm_num
  · rw [nonRationalGramNumerator_last_last, counterCtrl2_gramDet]; norm_num
  · rw [nonRationalGramNumerator_last_last, counterCtrl2_gramDet]; norm_num

/-- Rational counterexample to lines 569–572 of Section 3.4: wrapping `counterCtrl2` as
`P = RationalBezierPatch.ofPolynomial counterCtrl2` yields a globally injective rational Bézier
patch with constant weight `1` whose Gram numerator corner coefficients satisfy
$D^e_{0,0} = D^e_{0,6} = 0$ and $D^e_{22,0} = D^e_{22,6} = 9 > 0$. -/
theorem counterexample_rational_injective_unequal_corner_signs :
    ∃ P : RationalBezierPatch 3 1 3,
      (∀ u v, P.eval u v = !₂[u ^ 3, v, 0]) ∧
      (∀ u v, 0 < P.denom u v) ∧
      Function.Injective P.evalVec ∧
      P.gramNumerator 0 0 = 0 ∧
      P.gramNumerator 0 (Fin.last 6) = 0 ∧
      P.gramNumerator (Fin.last 22) 0 = 9 ∧
      0 < P.gramNumerator (Fin.last 22) 0 ∧
      P.gramNumerator (Fin.last 22) (Fin.last 6) = 9 ∧
      0 < P.gramNumerator (Fin.last 22) (Fin.last 6) := by
  let P : RationalBezierPatch 3 1 3 := RationalBezierPatch.ofPolynomial counterCtrl2
  have hden : ∀ u v, P.denom u v = 1 := RationalBezierPatch.denom_ofPolynomial counterCtrl2
  have hev : ∀ u v, P.eval u v = !₂[u ^ 3, v, 0] := fun u v ↦ by
    rw [show P = RationalBezierPatch.ofPolynomial counterCtrl2 from rfl,
      RationalBezierPatch.eval_ofPolynomial, counterCtrl2_patch]
  have hvec : P.evalVec = fun z ↦ Bezier.patch counterCtrl2 (z 0) (z 1) := by
    ext z i
    rw [RationalBezierPatch.evalVec_apply,
      show P = RationalBezierPatch.ofPolynomial counterCtrl2 from rfl,
      RationalBezierPatch.eval_ofPolynomial]
  refine ⟨P, hev, fun u v ↦ by rw [hden u v]; exact zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvec]; exact counterCtrl2_injective
  · have h := P.det_gramMatrix_evalVec_zero_zero (by rw [hden]; exact one_ne_zero)
    rw [hvec, hden, one_pow, div_one, one_mul, counterCtrl2_gramDet] at h
    linarith
  · have h := P.det_gramMatrix_evalVec_zero_one (by rw [hden]; exact one_ne_zero)
    rw [hvec, hden, one_pow, div_one, one_mul, counterCtrl2_gramDet] at h
    linarith
  · have h := P.det_gramMatrix_evalVec_one_zero (by rw [hden]; exact one_ne_zero)
    rw [hvec, hden, one_pow, div_one, one_mul, counterCtrl2_gramDet] at h
    linarith
  · have h := P.det_gramMatrix_evalVec_one_zero (by rw [hden]; exact one_ne_zero)
    rw [hvec, hden, one_pow, div_one, one_mul, counterCtrl2_gramDet] at h
    linarith
  · have h := P.det_gramMatrix_evalVec_one_one (by rw [hden]; exact one_ne_zero)
    rw [hvec, hden, one_pow, div_one, one_mul, counterCtrl2_gramDet] at h
    linarith
  · have h := P.det_gramMatrix_evalVec_one_one (by rw [hden]; exact one_ne_zero)
    rw [hvec, hden, one_pow, div_one, one_mul, counterCtrl2_gramDet] at h
    linarith

/-- Sharp repaired corner-sign theorem for non-rational Bézier patches: if a patch of bi-degree
$(m + 1, n + 1)$ is regular (`IsRegularAt`) at the four corners $(0, 0)$, $(1, 0)$, $(0, 1)$,
$(1, 1)$, then all four corner coefficients of `nonRationalGramNumerator C` are strictly positive.
-/
theorem nonRationalGramNumerator_corners_pos_of_regular {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d))
    (h00 : IsRegularAt (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[0, 0])
    (h10 : IsRegularAt (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[1, 0])
    (h01 : IsRegularAt (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[0, 1])
    (h11 : IsRegularAt (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[1, 1]) :
    0 < nonRationalGramNumerator C 0 0 ∧
      0 < nonRationalGramNumerator C (Fin.last (4 * m + 2)) 0 ∧
      0 < nonRationalGramNumerator C 0 (Fin.last (4 * n + 2)) ∧
      0 < nonRationalGramNumerator C (Fin.last (4 * m + 2)) (Fin.last (4 * n + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nonRationalGramNumerator_zero_zero]; exact det_gramMatrix_pos_of_isRegularAt h00
  · rw [nonRationalGramNumerator_last_zero]; exact det_gramMatrix_pos_of_isRegularAt h10
  · rw [nonRationalGramNumerator_zero_last]; exact det_gramMatrix_pos_of_isRegularAt h01
  · rw [nonRationalGramNumerator_last_last]; exact det_gramMatrix_pos_of_isRegularAt h11

private lemma gramNumerator_corner_pos_of_det_pos {w num det : ℝ}
    (hw : w ≠ 0) (hdet_eq : det = (1 / w ^ 8) * num) (hdet_pos : 0 < det) :
    0 < num := by
  have hw8 : 0 < w ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 4 hw)
  have hinv : 0 < 1 / w ^ 8 := div_pos one_pos hw8
  rw [hdet_eq] at hdet_pos
  exact pos_of_mul_pos_right hdet_pos hinv.le

/-- Sharp repaired corner-sign theorem for rational Bézier patches: if `P.denom ≠ 0` and
`IsRegularAt P.evalVec` holds at the four corners $(0, 0)$, $(1, 0)$, $(0, 1)$, $(1, 1)$, then
all four corner coefficients of `P.gramNumerator` are strictly positive. -/
theorem RationalBezierPatch.gramNumerator_corners_pos_of_regular {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW00 : P.denom 0 0 ≠ 0) (hW10 : P.denom 1 0 ≠ 0)
    (hW01 : P.denom 0 1 ≠ 0) (hW11 : P.denom 1 1 ≠ 0)
    (h00 : IsRegularAt P.evalVec !₂[0, 0]) (h10 : IsRegularAt P.evalVec !₂[1, 0])
    (h01 : IsRegularAt P.evalVec !₂[0, 1]) (h11 : IsRegularAt P.evalVec !₂[1, 1]) :
    0 < P.gramNumerator 0 0 ∧
      0 < P.gramNumerator (Fin.last (8 * p + 6)) 0 ∧
      0 < P.gramNumerator 0 (Fin.last (8 * q + 6)) ∧
      0 < P.gramNumerator (Fin.last (8 * p + 6)) (Fin.last (8 * q + 6)) :=
  ⟨gramNumerator_corner_pos_of_det_pos hW00 (P.det_gramMatrix_evalVec_zero_zero hW00)
      (det_gramMatrix_pos_of_isRegularAt h00),
    gramNumerator_corner_pos_of_det_pos hW10 (P.det_gramMatrix_evalVec_one_zero hW10)
      (det_gramMatrix_pos_of_isRegularAt h10),
    gramNumerator_corner_pos_of_det_pos hW01 (P.det_gramMatrix_evalVec_zero_one hW01)
      (det_gramMatrix_pos_of_isRegularAt h01),
    gramNumerator_corner_pos_of_det_pos hW11 (P.det_gramMatrix_evalVec_one_one hW11)
      (det_gramMatrix_pos_of_isRegularAt h11)⟩

end CornerSignAnalysis

end Papers.arxiv_2608_09838
