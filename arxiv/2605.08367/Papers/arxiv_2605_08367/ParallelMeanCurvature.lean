module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.CanonicalParameters

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marginally Trapped Surfaces with Parallel Mean Curvature Vector Field

This module formalizes Section 5 (lines 606–695) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.CanonicalParameters`:

1. Parallel mean curvature vector field (`HasParallelMeanCurvatureOn`, $DH = 0$) and its
   characterization $\beta_1 = \beta_2 = 0$ in principal parameters.
2. Vanishing of $\nu$ and of the normal curvature $\varkappa$ (flat normal connection, Remark 5.5).
3. The simplified PDE system (`\eqref{eq:5.1mtswithparallelmcv}`), proportionality
   $\lambda = c\,\mu$ on connected open domains (`\eqref{eq:mulambda}`), and the general-type
   exclusion $\lambda \neq \pm 1/2$.
4. Explicit evaluation of $\phi_1, \dots, \phi_4$, the canonical scaling functions
   $\varphi = \sqrt{E}\sqrt{|\mu|}$ and $\psi = \sqrt{G}\sqrt{|\mu|}$ (`\eqref{E:phi}`,
   `\eqref{E:psi}`), characterization of canonical principal parameters
   $E = G = 1/|\mu|$ (Remark 5.1), and coordinate-independence of $E|\mu|$ and $G|\mu|$
   (Remark 5.3).
5. Verification of the Chen–Van der Veken flat product marginally trapped surface
   `flatPMCSurface` as a counterexample to Remark 5.4 and the 3-dimensional subspace claim on
   lines 643–645.

## Main declarations

- `Papers.arxiv_2605_08367.HasParallelMeanCurvatureOn`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.hasParallelMeanCurvatureOn_iff_beta_eq_zero`
- `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomNu_eq_zero_of_parallelMeanCurvature`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.normalCurvature_eq_zero_of_parallelMeanCurvature`
- `Papers.arxiv_2605_08367.exists_const_geomLambda_eq_mul_geomMu`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomLambda_ne_half_and_neg_half`
- `Papers.arxiv_2605_08367.canonPhi_eq_sqrt_mul_sqrt_abs_geomMu`,
  `Papers.arxiv_2605_08367.canonPsi_eq_sqrt_mul_sqrt_abs_geomMu`,
  `Papers.arxiv_2605_08367.isCanonicalPrincipalParamOn_iff_firstFund_eq_inv_abs_geomMu`,
  `Papers.arxiv_2605_08367.firstFundE_mul_abs_geomMu_indep_v`,
  `Papers.arxiv_2605_08367.firstFundG_mul_abs_geomMu_indep_u`
- `Papers.arxiv_2605_08367.flatPMCSurface`,
  `Papers.arxiv_2605_08367.not_flat_false_for_parallelMeanCurvature`

## Source correspondence

- `canpmts.tex`, Section 5 (lines 606–695):
  - Parallel mean curvature $DH = 0 \iff \beta_1 = \beta_2 = 0$ and $\nu = 0$ (lines 608–609):
    `HasParallelMeanCurvatureOn`,
    `IsPrincipalParamOn.hasParallelMeanCurvatureOn_iff_beta_eq_zero`,
    `IsPrincipalParamOn.geomNu_eq_zero_of_parallelMeanCurvature`
  - Simplified system `\eqref{eq:5.1mtswithparallelmcv}` and proportionality
    `\eqref{eq:mulambda}` (lines 612–646):
    `IsPrincipalParamOn.two_mul_geomGamma2_mul_sqrt_eq_partialU_log_abs_geomMu`,
    `IsPrincipalParamOn.two_mul_geomGamma1_mul_sqrt_eq_partialV_log_abs_geomMu`,
    `IsPrincipalParamOn.two_mul_geomLambda_mul_geomGamma2_mul_sqrt_eq_partialU_geomLambda`,
    `IsPrincipalParamOn.two_mul_geomLambda_mul_geomGamma1_mul_sqrt_eq_partialV_geomLambda`,
    `exists_const_geomLambda_eq_mul_geomMu`,
    `IsPrincipalParamOn.geomLambda_ne_half_and_neg_half`
  - Expressions for $\phi_1, \dots, \phi_4$, `\eqref{E:phi}`, `\eqref{E:psi}`, canonical
    parameter characterization, Remarks 5.1 & 5.3 (lines 648–686):
    `IsPrincipalParamOn.phi1_eq_neg_partialV_log_sqrt_abs_geomMu`,
    `IsPrincipalParamOn.phi2_eq_zero_of_parallelMeanCurvature`,
    `IsPrincipalParamOn.phi3_eq_zero_of_parallelMeanCurvature`,
    `IsPrincipalParamOn.phi4_eq_neg_partialU_log_sqrt_abs_geomMu`,
    `canonPhi_eq_sqrt_mul_sqrt_abs_geomMu`, `canonPsi_eq_sqrt_mul_sqrt_abs_geomMu`,
    `isCanonicalPrincipalParamOn_iff_firstFund_eq_inv_abs_geomMu`,
    `firstFundE_mul_abs_geomMu_indep_v`, `firstFundG_mul_abs_geomMu_indep_u`
  - Remark 5.5 (lines 692–694):
    `IsPrincipalParamOn.normalCurvature_eq_zero_of_parallelMeanCurvature`

## Formalization Notes

- Remark 5.4 (lines 688–690) asserts that marginally trapped surfaces with parallel mean
  curvature vector field cannot be flat ($\lambda \neq 0$), and lines 643–645 assert that
  $c = 0$ ($\lambda = 0$) forces the surface to be developable or lie in a 3-dimensional
  subspace. The Chen–Van der Veken flat product surface `flatPMCSurface` is a marginally
  trapped surface of general type on $\mathbb{R}^2$ in canonical principal parameters with
  parallel mean curvature vector field, $\lambda = K = \varkappa = 0$, and full 4-dimensional
  affine span (`not_flat_false_for_parallelMeanCurvature`).
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section ParallelMeanCurvatureDef

/-- A surface `z` has parallel mean curvature vector field on `D` if $D_X H = 0$ identically for
every `p ∈ D` and tangent direction `X : ℝ × ℝ`. -/
def HasParallelMeanCurvatureOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, ∀ X : ℝ × ℝ, normalConnDeriv z (meanCurvatureVec z) p X = 0

/-- Definitional unfolding of `HasParallelMeanCurvatureOn`. -/
theorem hasParallelMeanCurvatureOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    HasParallelMeanCurvatureOn z D =
      (∀ p ∈ D, ∀ X : ℝ × ℝ, normalConnDeriv z (meanCurvatureVec z) p X = 0) := by rfl

@[simp, grind =] theorem hasParallelMeanCurvatureOn_iff {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} :
    HasParallelMeanCurvatureOn z D ↔
      ∀ p ∈ D, ∀ X : ℝ × ℝ, normalConnDeriv z (meanCurvatureVec z) p X = 0 := by exact Iff.rfl

/-- Domain restriction of `HasParallelMeanCurvatureOn` to a subset `D' ⊆ D`. -/
theorem HasParallelMeanCurvatureOn.mono {z : ℝ × ℝ → Minkowski31} {D D' : Set (ℝ × ℝ)}
    (h : HasParallelMeanCurvatureOn z D) (hsub : D' ⊆ D) : HasParallelMeanCurvatureOn z D' :=
  fun p hp ↦ h p (hsub hp)

private lemma normalConnDeriv_meanCurvatureVec_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) (X : ℝ × ℝ) :
    normalConnDeriv z (meanCurvatureVec z) p X =
      (X.1 * Real.sqrt (firstFundE z p) * geomBeta1 z p +
        X.2 * Real.sqrt (firstFundG z p) * geomBeta2 z p) • meanCurvatureVec z p := by
  have hS := hz.isSpacelikeSurfaceOn
  have hΔ := hS.firstFundDisc_ne_zero hp
  have hEs := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  have hnx : normalProj z p (geomX z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [geomX_def, tangentEmbed_def] using
      tangentEmbed_mem_tangentSubspace z p ((Real.sqrt (firstFundE z p))⁻¹, 0))
  have hny : normalProj z p (geomY z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [geomY_def, tangentEmbed_def] using
      tangentEmbed_mem_tangentSubspace z p (0, (Real.sqrt (firstFundG z p))⁻¹))
  have hn1 : normalProj z p (geomN1 z p) = geomN1 z p :=
    normalProj_eq_self_of_mem_normalSubspace (meanCurvatureVec_mem_normalSubspace hΔ)
  have hU : partialU (meanCurvatureVec z) p =
      Real.sqrt (firstFundE z p) • derivAlongX z (geomN1 z) p := by
    rw [derivAlongX_def, smul_smul, mul_inv_cancel₀ hEs, one_smul]; rfl
  have hV : partialV (meanCurvatureVec z) p =
      Real.sqrt (firstFundG z p) • derivAlongY z (geomN1 z) p := by
    rw [derivAlongY_def, smul_smul, mul_inv_cancel₀ hGs, one_smul]; rfl
  rw [normalConnDeriv_def, ambientDeriv_def, hU, hV,
    hz.derivAlongX_geomN1 hp, hz.derivAlongY_geomN1 hp]
  simp only [map_add, map_smul, hnx, hny, hn1, smul_zero, zero_add,
    smul_smul, ← add_smul, ← geomN1_def]

/-- On a marginally trapped surface in principal parameters, the mean curvature vector field is
parallel ($DH = 0$) if and only if $\beta_1 = \beta_2 = 0$ everywhere on `D`. -/
theorem IsPrincipalParamOn.hasParallelMeanCurvatureOn_iff_beta_eq_zero
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) :
    HasParallelMeanCurvatureOn z D ↔ ∀ p ∈ D, geomBeta1 z p = 0 ∧ geomBeta2 z p = 0 := by
  rw [hasParallelMeanCurvatureOn_iff]
  constructor
  · intro h p hp
    have hH : meanCurvatureVec z p ≠ 0 := (hz.isMarginallyTrappedOn.2 p hp).1
    have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
    have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
    have h1 := h p hp (1, 0)
    rw [normalConnDeriv_meanCurvatureVec_eq hz hp] at h1
    have h2 := h p hp (0, 1)
    rw [normalConnDeriv_meanCurvatureVec_eq hz hp] at h2
    simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
    exact ⟨(mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hH)).resolve_left hEs,
      (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hH)).resolve_left hGs⟩
  · intro h p hp X
    rw [normalConnDeriv_meanCurvatureVec_eq hz hp, (h p hp).1, (h p hp).2]
    simp

/-- For a marginally trapped surface with parallel mean curvature vector field in principal
parameters, the invariant $\nu$ vanishes identically on `D`. -/
theorem IsPrincipalParamOn.geomNu_eq_zero_of_parallelMeanCurvature
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    geomNu z p = 0 := by
  have hβ := hz.hasParallelMeanCurvatureOn_iff_beta_eq_zero.mp hpmc
  have hD := hz.isSpacelikeSurfaceOn.isOpen
  have hβ1_ev : geomBeta1 z =ᶠ[𝓝 p] 0 := by
    filter_upwards [hD.mem_nhds hp] with q hq using (hβ q hq).1
  have hβ2_ev : geomBeta2 z =ᶠ[𝓝 p] 0 := by
    filter_upwards [hD.mem_nhds hp] with q hq using (hβ q hq).2
  have h6 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.2.2.2.2
  rw [(hβ p hp).1, (hβ p hp).2, EventuallyEq.partialV_eq hβ1_ev, EventuallyEq.partialU_eq hβ2_ev,
    partialV_zero, partialU_zero] at h6
  simp only [neg_zero, zero_div, mul_zero, sub_zero, add_zero, zero_add] at h6
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_right (hz.geomMu_ne_zero hp))).resolve_left
    two_ne_zero

/-- Remark 5.5: every marginally trapped surface with parallel mean curvature vector field in
principal parameters has vanishing normal curvature $\varkappa = 0$ (flat normal connection). -/
theorem IsPrincipalParamOn.normalCurvature_eq_zero_of_parallelMeanCurvature
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalCurvature z p = 0 := by
  rw [hz.normalCurvature_eq hp, hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp]; ring

end ParallelMeanCurvatureDef

section SimplifiedSystemAndProportionality

private lemma partialU_log_abs_geomMu_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.log |geomMu z q|) p = partialU (geomMu z) p / geomMu z p := by
  simp only [Real.log_abs]
  exact partialU_log (differentiableAt_sliceU_of_contDiffOn
    hz.isMarginallyTrappedOn.contDiffOn_geomMu hz.isSpacelikeSurfaceOn.isOpen hp)
    (hz.geomMu_ne_zero hp)

private lemma partialV_log_abs_geomMu_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.log |geomMu z q|) p = partialV (geomMu z) p / geomMu z p := by
  simp only [Real.log_abs]
  exact partialV_log (differentiableAt_sliceV_of_contDiffOn
    hz.isMarginallyTrappedOn.contDiffOn_geomMu hz.isSpacelikeSurfaceOn.isOpen hp)
    (hz.geomMu_ne_zero hp)

/-- First equation of `\eqref{eq:5.1mtswithparallelmcv}`:
$2\gamma_2\sqrt{E} = (\ln|\mu|)_u$ under parallel mean curvature. -/
theorem IsPrincipalParamOn.two_mul_geomGamma2_mul_sqrt_eq_partialU_log_abs_geomMu
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * geomGamma2 z p * Real.sqrt (firstFundE z p) =
      partialU (fun q ↦ Real.log |geomMu z q|) p := by
  have h1 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).1
  rw [(hz.hasParallelMeanCurvatureOn_iff_beta_eq_zero.mp hpmc p hp).1, mul_zero, add_zero] at h1
  have hmu := hz.geomMu_ne_zero hp
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  rw [partialU_log_abs_geomMu_eq hz hp]
  field_simp [hmu, hEs] at h1 ⊢
  linarith

/-- Second equation of `\eqref{eq:5.1mtswithparallelmcv}`:
$2\gamma_1\sqrt{G} = (\ln|\mu|)_v$ under parallel mean curvature. -/
theorem IsPrincipalParamOn.two_mul_geomGamma1_mul_sqrt_eq_partialV_log_abs_geomMu
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * geomGamma1 z p * Real.sqrt (firstFundG z p) =
      partialV (fun q ↦ Real.log |geomMu z q|) p := by
  have h2 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.1
  rw [(hz.hasParallelMeanCurvatureOn_iff_beta_eq_zero.mp hpmc p hp).2, mul_zero, add_zero] at h2
  have hmu := hz.geomMu_ne_zero hp
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  rw [partialV_log_abs_geomMu_eq hz hp]
  field_simp [hmu, hGs] at h2 ⊢
  linarith

/-- Third equation of `\eqref{eq:5.1mtswithparallelmcv}` in cleared form:
$2\lambda\gamma_2\sqrt{E} = \lambda_u$ under parallel mean curvature. -/
theorem IsPrincipalParamOn.two_mul_geomLambda_mul_geomGamma2_mul_sqrt_eq_partialU_geomLambda
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * geomLambda z p * geomGamma2 z p * Real.sqrt (firstFundE z p) =
      partialU (geomLambda z) p := by
  have hβ := hz.hasParallelMeanCurvatureOn_iff_beta_eq_zero.mp hpmc p hp
  have hν_ev : geomNu z =ᶠ[𝓝 p] 0 := by
    filter_upwards [hz.isSpacelikeSurfaceOn.isOpen.mem_nhds hp] with q hq using
      hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hq
  have h4 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.2.2.1
  rw [hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp, hβ.1, hβ.2,
    EventuallyEq.partialV_eq hν_ev, partialV_zero] at h4
  simp only [mul_zero, zero_mul, zero_div, sub_zero, add_zero] at h4
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  field_simp [hEs] at h4 ⊢
  linarith

/-- Fourth equation of `\eqref{eq:5.1mtswithparallelmcv}` in cleared form:
$2\lambda\gamma_1\sqrt{G} = \lambda_v$ under parallel mean curvature. -/
theorem IsPrincipalParamOn.two_mul_geomLambda_mul_geomGamma1_mul_sqrt_eq_partialV_geomLambda
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * geomLambda z p * geomGamma1 z p * Real.sqrt (firstFundG z p) =
      partialV (geomLambda z) p := by
  have hβ := hz.hasParallelMeanCurvatureOn_iff_beta_eq_zero.mp hpmc p hp
  have hν_ev : geomNu z =ᶠ[𝓝 p] 0 := by
    filter_upwards [hz.isSpacelikeSurfaceOn.isOpen.mem_nhds hp] with q hq using
      hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hq
  have h5 := (satisfiesBasicSystemOn_of_isPrincipalParamOn hz p hp).2.2.2.2.1
  rw [hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp, hβ.1, hβ.2,
    EventuallyEq.partialU_eq hν_ev, partialU_zero] at h5
  simp only [mul_zero, zero_mul, zero_div, sub_zero, add_zero, zero_add] at h5
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  field_simp [hGs] at h5 ⊢
  linarith

/-- Logarithmic third equation of `\eqref{eq:5.1mtswithparallelmcv}` when $\lambda(p) \neq 0$:
$2\gamma_2\sqrt{E} = (\ln|\lambda|)_u$. -/
theorem IsPrincipalParamOn.two_mul_geomGamma2_mul_sqrt_eq_partialU_log_abs_geomLambda
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hlam : geomLambda z p ≠ 0) :
    2 * geomGamma2 z p * Real.sqrt (firstFundE z p) =
      partialU (fun q ↦ Real.log |geomLambda z q|) p := by
  have h3 := hz.two_mul_geomLambda_mul_geomGamma2_mul_sqrt_eq_partialU_geomLambda hpmc hp
  simp only [Real.log_abs]
  rw [partialU_log (differentiableAt_sliceU_of_contDiffOn
    hz.isMarginallyTrappedOn.contDiffOn_geomLambda hz.isSpacelikeSurfaceOn.isOpen hp) hlam, ← h3]
  field_simp [hlam]

/-- Logarithmic fourth equation of `\eqref{eq:5.1mtswithparallelmcv}` when $\lambda(p) \neq 0$:
$2\gamma_1\sqrt{G} = (\ln|\lambda|)_v$. -/
theorem IsPrincipalParamOn.two_mul_geomGamma1_mul_sqrt_eq_partialV_log_abs_geomLambda
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hlam : geomLambda z p ≠ 0) :
    2 * geomGamma1 z p * Real.sqrt (firstFundG z p) =
      partialV (fun q ↦ Real.log |geomLambda z q|) p := by
  have h4 := hz.two_mul_geomLambda_mul_geomGamma1_mul_sqrt_eq_partialV_geomLambda hpmc hp
  simp only [Real.log_abs]
  rw [partialV_log (differentiableAt_sliceV_of_contDiffOn
    hz.isMarginallyTrappedOn.contDiffOn_geomLambda hz.isSpacelikeSurfaceOn.isOpen hp) hlam, ← h4]
  field_simp [hlam]

private lemma partialU_geomLambda_mul_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hpmc : HasParallelMeanCurvatureOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (geomLambda z) p * geomMu z p = geomLambda z p * partialU (geomMu z) p := by
  have h1 := hz.two_mul_geomGamma2_mul_sqrt_eq_partialU_log_abs_geomMu hpmc hp
  have h3 := hz.two_mul_geomLambda_mul_geomGamma2_mul_sqrt_eq_partialU_geomLambda hpmc hp
  rw [partialU_log_abs_geomMu_eq hz hp] at h1
  have hmu := hz.geomMu_ne_zero hp
  field_simp [hmu] at h1
  linear_combination geomLambda z p * h1 - geomMu z p * h3

private lemma partialV_geomLambda_mul_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hpmc : HasParallelMeanCurvatureOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (geomLambda z) p * geomMu z p = geomLambda z p * partialV (geomMu z) p := by
  have h2 := hz.two_mul_geomGamma1_mul_sqrt_eq_partialV_log_abs_geomMu hpmc hp
  have h4 := hz.two_mul_geomLambda_mul_geomGamma1_mul_sqrt_eq_partialV_geomLambda hpmc hp
  rw [partialV_log_abs_geomMu_eq hz hp] at h2
  have hmu := hz.geomMu_ne_zero hp
  field_simp [hmu] at h2
  linear_combination geomLambda z p * h2 - geomMu z p * h4

/-- Proportionality relation `\eqref{eq:mulambda}`: on any preconnected open domain `D`, a
marginally trapped surface with parallel mean curvature vector field in principal parameters
satisfies $\lambda = c\,\mu$ for a constant $c \in \mathbb{R}$. -/
theorem exists_const_geomLambda_eq_mul_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hpmc : HasParallelMeanCurvatureOn z D)
    (hconn : IsPreconnected D) :
    ∃ c : ℝ, ∀ p ∈ D, geomLambda z p = c * geomMu z p := by
  by_cases hne : D.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hD := hz.isSpacelikeSurfaceOn.isOpen
    let f : ℝ × ℝ → ℝ := fun q ↦ geomLambda z q / geomMu z q
    have hf_cd : ContDiffOn ℝ ∞ f D :=
      hz.isMarginallyTrappedOn.contDiffOn_geomLambda.div
        hz.isMarginallyTrappedOn.contDiffOn_geomMu fun q hq ↦ hz.geomMu_ne_zero hq
    have hf_deriv : ∀ q ∈ D, fderiv ℝ f q = 0 := by
      intro q hq
      have hfd := (hf_cd.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)
      have hU : partialU f q = 0 := by
        rw [partialU_div
          (differentiableAt_sliceU_of_contDiffOn
            hz.isMarginallyTrappedOn.contDiffOn_geomLambda hD hq)
          (differentiableAt_sliceU_of_contDiffOn
            hz.isMarginallyTrappedOn.contDiffOn_geomMu hD hq)
          (hz.geomMu_ne_zero hq), partialU_geomLambda_mul_geomMu hz hpmc hq, sub_self, zero_div]
      have hV : partialV f q = 0 := by
        rw [partialV_div
          (differentiableAt_sliceV_of_contDiffOn
            hz.isMarginallyTrappedOn.contDiffOn_geomLambda hD hq)
          (differentiableAt_sliceV_of_contDiffOn
            hz.isMarginallyTrappedOn.contDiffOn_geomMu hD hq)
          (hz.geomMu_ne_zero hq), partialV_geomLambda_mul_geomMu hz hpmc hq, sub_self, zero_div]
      apply ContinuousLinearMap.ext; intro d
      rw [hasFDerivAt_apply_eq_partialU_add_partialV hfd.hasFDerivAt, hU, hV]
      simp
    have hf_const : ∀ p ∈ D, f p = f p₀ := fun p hp ↦
      hD.is_const_of_fderiv_eq_zero hconn
        (fun q hq ↦ ((hf_cd.contDiffAt (hD.mem_nhds hq)).differentiableAt
          (by simp)).differentiableWithinAt)
        hf_deriv hp hp₀
    refine ⟨f p₀, fun p hp ↦ ?_⟩
    have hfp := hf_const p hp
    dsimp only [f] at hfp
    exact (div_eq_iff (hz.geomMu_ne_zero hp)).mp hfp
  · refine ⟨0, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩

/-- General-type exclusion (line 646): on a marginally trapped surface of general type with
parallel mean curvature vector field in principal parameters, $\lambda \neq \pm 1/2$. -/
theorem IsPrincipalParamOn.geomLambda_ne_half_and_neg_half
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hgen : IsGeneralTypeOn z D) (hpmc : HasParallelMeanCurvatureOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    geomLambda z p ≠ 1 / 2 ∧ geomLambda z p ≠ -(1 / 2) := by
  have hden := (hz.isGeneralTypeOn_iff_four_mul.mp hgen) p hp
  rw [hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp] at hden
  constructor <;> intro h <;> rw [h] at hden <;> norm_num at hden

end SimplifiedSystemAndProportionality

section CanonicalFunctionsAndRemarks

private lemma partialU_log_sqrt_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) p =
      partialU (geomMu z) p / (2 * geomMu z p) := by
  have hfun : (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) =
      (fun q ↦ Real.log |geomMu z q| * (1 / 2 : ℝ)) := by
    ext q; rw [Real.log_sqrt (abs_nonneg _)]; ring
  rw [hfun, partialU_mul_const, partialU_log_abs_geomMu_eq hz hp]; ring

private lemma partialV_log_sqrt_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) p =
      partialV (geomMu z) p / (2 * geomMu z p) := by
  have hfun : (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) =
      (fun q ↦ Real.log |geomMu z q| * (1 / 2 : ℝ)) := by
    ext q; rw [Real.log_sqrt (abs_nonneg _)]; ring
  rw [hfun, partialV_mul_const, partialV_log_abs_geomMu_eq hz hp]; ring

private lemma partialU_geomNu_eq_zero_of_pmc {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU (geomNu z) p = 0 := by
  have hν_ev : geomNu z =ᶠ[𝓝 p] 0 := by
    filter_upwards [hz.isSpacelikeSurfaceOn.isOpen.mem_nhds hp] with q hq using
      hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hq
  rw [EventuallyEq.partialU_eq hν_ev, partialU_zero]

private lemma partialV_geomNu_eq_zero_of_pmc {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialV (geomNu z) p = 0 := by
  have hν_ev : geomNu z =ᶠ[𝓝 p] 0 := by
    filter_upwards [hz.isSpacelikeSurfaceOn.isOpen.mem_nhds hp] with q hq using
      hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hq
  rw [EventuallyEq.partialV_eq hν_ev, partialV_zero]

/-- Formula $\phi_1 = -(\ln\sqrt{|\mu|})_v$ under parallel mean curvature and general type. -/
theorem IsPrincipalParamOn.phi1_eq_neg_partialV_log_sqrt_abs_geomMu
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hgen : IsGeneralTypeOn z D) (hpmc : HasParallelMeanCurvatureOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    phi1 (geomNu z) (geomLambda z) (geomMu z) p =
      -partialV (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) p := by
  have hD := hz.isSpacelikeSurfaceOn.isOpen
  have hν0 := hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp
  have hνV := partialV_geomNu_eq_zero_of_pmc hz hpmc hp
  have hsq : partialV (fun q ↦ geomLambda z q ^ 2 + geomNu z q ^ 2 - geomNu z q) p =
      2 * geomLambda z p * partialV (geomLambda z) p := by
    have hd := (((hasDerivAt_partialV_of_contDiffOn
        hz.isMarginallyTrappedOn.contDiffOn_geomLambda hD hp).pow 2).add
      ((hasDerivAt_partialV_of_contDiffOn
        hz.isMarginallyTrappedOn.contDiffOn_geomNu hD hp).pow 2)).sub
      (hasDerivAt_partialV_of_contDiffOn
        hz.isMarginallyTrappedOn.contDiffOn_geomNu hD hp)
    have hEq := HasDerivAt.partialV_eq
      (f := fun q ↦ geomLambda z q ^ 2 + geomNu z q ^ 2 - geomNu z q) hd
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hν0, hνV] at hEq
    linarith
  have hden := (hz.isGeneralTypeOn_iff_four_mul.mp hgen) p hp
  rw [hν0] at hden
  have hmu := hz.geomMu_ne_zero hp
  have hprop := partialV_geomLambda_mul_geomMu hz hpmc hp
  rw [phi1_def, hsq, hν0, partialV_log_sqrt_abs_geomMu hz hp]
  have hnum : -(geomMu z p * (2 * geomLambda z p * partialV (geomLambda z) p) +
      (2 * (geomLambda z p ^ 2 + 0 ^ 2) + 0 - 1) * partialV (geomMu z) p) =
      -(4 * geomLambda z p ^ 2 - 1) * partialV (geomMu z) p := by
    linear_combination -2 * geomLambda z p * hprop
  rw [hnum]
  have hfac : 4 * geomLambda z p ^ 2 - 1 ≠ 0 := fun h ↦ hden (by linarith)
  field_simp [hmu, hfac, hden]
  ring

/-- Vanishing $\phi_2 = 0$ under parallel mean curvature. -/
theorem IsPrincipalParamOn.phi2_eq_zero_of_parallelMeanCurvature
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    phi2 (geomNu z) (geomLambda z) (geomMu z) p = 0 := by
  have hν0 := hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp
  have hνU := partialU_geomNu_eq_zero_of_pmc hz hpmc hp
  have hprop := partialU_geomLambda_mul_geomMu hz hpmc hp
  rw [phi2_def, hν0, hνU]
  have hnum : 2 * geomMu z p * (partialU (geomLambda z) p * 0 - geomLambda z p * 0) +
      geomLambda z p * partialU (geomMu z) p - partialU (geomLambda z) p * geomMu z p = 0 := by
    linarith
  rw [hnum, zero_div]

/-- Vanishing $\phi_3 = 0$ under parallel mean curvature. -/
theorem IsPrincipalParamOn.phi3_eq_zero_of_parallelMeanCurvature
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    phi3 (geomNu z) (geomLambda z) (geomMu z) p = 0 := by
  have hν0 := hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp
  have hνV := partialV_geomNu_eq_zero_of_pmc hz hpmc hp
  have hprop := partialV_geomLambda_mul_geomMu hz hpmc hp
  rw [phi3_def, hν0, hνV]
  have hnum : 2 * geomMu z p * (geomLambda z p * 0 - partialV (geomLambda z) p * 0) +
      geomLambda z p * partialV (geomMu z) p - partialV (geomLambda z) p * geomMu z p = 0 := by
    linarith
  rw [hnum, zero_div]

/-- Formula $\phi_4 = -(\ln\sqrt{|\mu|})_u$ under parallel mean curvature and general type. -/
theorem IsPrincipalParamOn.phi4_eq_neg_partialU_log_sqrt_abs_geomMu
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    (hgen : IsGeneralTypeOn z D) (hpmc : HasParallelMeanCurvatureOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    phi4 (geomNu z) (geomLambda z) (geomMu z) p =
      -partialU (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) p := by
  have hD := hz.isSpacelikeSurfaceOn.isOpen
  have hν0 := hz.geomNu_eq_zero_of_parallelMeanCurvature hpmc hp
  have hνU := partialU_geomNu_eq_zero_of_pmc hz hpmc hp
  have hsq : partialU (fun q ↦ geomLambda z q ^ 2 + geomNu z q ^ 2 + geomNu z q) p =
      2 * geomLambda z p * partialU (geomLambda z) p := by
    have hd := (((hasDerivAt_partialU_of_contDiffOn
        hz.isMarginallyTrappedOn.contDiffOn_geomLambda hD hp).pow 2).add
      ((hasDerivAt_partialU_of_contDiffOn
        hz.isMarginallyTrappedOn.contDiffOn_geomNu hD hp).pow 2)).add
      (hasDerivAt_partialU_of_contDiffOn
        hz.isMarginallyTrappedOn.contDiffOn_geomNu hD hp)
    have hEq := HasDerivAt.partialU_eq
      (f := fun q ↦ geomLambda z q ^ 2 + geomNu z q ^ 2 + geomNu z q) hd
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hν0, hνU] at hEq
    linarith
  have hden := (hz.isGeneralTypeOn_iff_four_mul.mp hgen) p hp
  rw [hν0] at hden
  have hmu := hz.geomMu_ne_zero hp
  have hprop := partialU_geomLambda_mul_geomMu hz hpmc hp
  rw [phi4_def, hsq, hν0, partialU_log_sqrt_abs_geomMu hz hp]
  have hnum : -(geomMu z p * (2 * geomLambda z p * partialU (geomLambda z) p) +
      (2 * (geomLambda z p ^ 2 + 0 ^ 2) - 0 - 1) * partialU (geomMu z) p) =
      -(4 * geomLambda z p ^ 2 - 1) * partialU (geomMu z) p := by
    linear_combination -2 * geomLambda z p * hprop
  rw [hnum]
  have hfac : 4 * geomLambda z p ^ 2 - 1 ≠ 0 := fun h ↦ hden (by linarith)
  field_simp [hmu, hfac, hden]
  ring

private lemma contDiffOn_log_sqrt_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) :
    ContDiffOn ℝ ∞ (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) D := by
  have hfun : (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) =
      (fun q ↦ Real.log (geomMu z q) * (1 / 2 : ℝ)) := by
    ext q; rw [Real.log_sqrt (abs_nonneg _), Real.log_abs]; ring
  rw [hfun]
  exact (hz.isMarginallyTrappedOn.contDiffOn_geomMu.log
    fun q hq ↦ hz.geomMu_ne_zero hq).mul contDiffOn_const

private lemma integral_canonAlpha_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {u v₀ v : ℝ} (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) :
    ∫ t in v₀..v, canonAlpha z (u, t) =
      Real.log (Real.sqrt |geomMu z (u, v₀)|) - Real.log (Real.sqrt |geomMu z (u, v)|) := by
  have hD := hz.isSpacelikeSurfaceOn.isOpen
  have hL := contDiffOn_log_sqrt_abs_geomMu hz
  have hsubJ : Set.uIcc v₀ v ⊆ J := hJ_conv.ordConnected.uIcc_subset hv₀ hv
  have hderiv : ∀ t ∈ Set.uIcc v₀ v,
      HasDerivAt (fun s ↦ -Real.log (Real.sqrt |geomMu z (u, s)|)) (canonAlpha z (u, t)) t := by
    intro t ht
    have hpt : (u, t) ∈ D := hsub ⟨hu, hsubJ ht⟩
    have hα : canonAlpha z (u, t) =
        -partialV (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) (u, t) := by
      rw [canonAlpha_def, hz.phi1_eq_neg_partialV_log_sqrt_abs_geomMu hgen hpmc hpt,
        hz.phi2_eq_zero_of_parallelMeanCurvature hpmc hpt, zero_mul, add_zero]
    rw [hα]
    exact (hasDerivAt_partialV_of_contDiffOn hL hD hpt).neg
  have hint : IntervalIntegrable (fun t ↦ canonAlpha z (u, t)) MeasureTheory.volume v₀ v := by
    have hcont : ContinuousOn (fun t ↦ canonAlpha z (u, t)) (Set.uIcc v₀ v) :=
      ((contDiffOn_canonAlpha hz hgen).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ hsub ⟨hu, hsubJ ht⟩))
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

private lemma integral_canonBeta_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hsub : I ×ˢ J ⊆ D)
    {u₀ u v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv : v ∈ J) :
    ∫ s in u₀..u, canonBeta z (s, v) =
      Real.log (Real.sqrt |geomMu z (u₀, v)|) - Real.log (Real.sqrt |geomMu z (u, v)|) := by
  have hD := hz.isSpacelikeSurfaceOn.isOpen
  have hL := contDiffOn_log_sqrt_abs_geomMu hz
  have hsubI : Set.uIcc u₀ u ⊆ I := hI_conv.ordConnected.uIcc_subset hu₀ hu
  have hderiv : ∀ s ∈ Set.uIcc u₀ u,
      HasDerivAt (fun r ↦ -Real.log (Real.sqrt |geomMu z (r, v)|)) (canonBeta z (s, v)) s := by
    intro s hs
    have hpt : (s, v) ∈ D := hsub ⟨hsubI hs, hv⟩
    have hβ : canonBeta z (s, v) =
        -partialU (fun q ↦ Real.log (Real.sqrt |geomMu z q|)) (s, v) := by
      rw [canonBeta_def, hz.phi3_eq_zero_of_parallelMeanCurvature hpmc hpt,
        hz.phi4_eq_neg_partialU_log_sqrt_abs_geomMu hgen hpmc hpt, zero_mul, zero_add]
    rw [hβ]
    exact (hasDerivAt_partialU_of_contDiffOn hL hD hpt).neg
  have hint : IntervalIntegrable (fun s ↦ canonBeta z (s, v)) MeasureTheory.volume u₀ u := by
    have hcont : ContinuousOn (fun s ↦ canonBeta z (s, v)) (Set.uIcc u₀ u) :=
      ((contDiffOn_canonBeta hz hgen).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ hsub ⟨hsubI hs, hv⟩))
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

/-- Formula `\eqref{E:phi}`: on a convex rectangle `I ×ˢ J ⊆ D` with basepoint `p₀ ∈ I ×ˢ J` and
$c_0 = \ln\sqrt{|\mu(p_0)|}$, the canonical scaling function satisfies
$\varphi(p) = \sqrt{E(p)}\sqrt{|\mu(p)|}$. -/
theorem canonPhi_eq_sqrt_mul_sqrt_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ p : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) (hp : p ∈ I ×ˢ J) :
    canonPhi z p₀ (Real.log (Real.sqrt |geomMu z p₀|)) p =
      Real.sqrt (firstFundE z p) * Real.sqrt |geomMu z p| := by
  rw [canonPhi_def,
    integral_canonAlpha_eq hz hgen hpmc hJ_conv hsub hp.1 hp₀.2 hp.2,
    integral_canonBeta_eq hz hgen hpmc hI_conv hsub hp₀.1 hp.1 hp₀.2]
  have hexp_arg : -(Real.log (Real.sqrt |geomMu z (p.1, p₀.2)|) -
        Real.log (Real.sqrt |geomMu z (p.1, p.2)|)) -
      (Real.log (Real.sqrt |geomMu z (p₀.1, p₀.2)|) -
        Real.log (Real.sqrt |geomMu z (p.1, p₀.2)|)) +
      Real.log (Real.sqrt |geomMu z p₀|) =
      Real.log (Real.sqrt |geomMu z p|) := by
    rcases p with ⟨u, v⟩; rcases p₀ with ⟨u₀, v₀⟩; ring
  rw [hexp_arg, Real.exp_log (Real.sqrt_pos.mpr (abs_pos.mpr (hz.geomMu_ne_zero (hsub hp))))]

/-- Formula `\eqref{E:psi}`: on a convex rectangle `I ×ˢ J ⊆ D` with basepoint `p₀ ∈ I ×ˢ J` and
$c_0 = \ln\sqrt{|\mu(p_0)|}$, the canonical scaling function satisfies
$\psi(p) = \sqrt{G(p)}\sqrt{|\mu(p)|}$. -/
theorem canonPsi_eq_sqrt_mul_sqrt_abs_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ p : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) (hp : p ∈ I ×ˢ J) :
    canonPsi z p₀ (Real.log (Real.sqrt |geomMu z p₀|)) p =
      Real.sqrt (firstFundG z p) * Real.sqrt |geomMu z p| := by
  rw [canonPsi_def,
    integral_canonBeta_eq hz hgen hpmc hI_conv hsub hp₀.1 hp.1 hp.2,
    integral_canonAlpha_eq hz hgen hpmc hJ_conv hsub hp₀.1 hp₀.2 hp.2]
  have hexp_arg : -(Real.log (Real.sqrt |geomMu z (p₀.1, p.2)|) -
        Real.log (Real.sqrt |geomMu z (p.1, p.2)|)) -
      (Real.log (Real.sqrt |geomMu z (p₀.1, p₀.2)|) -
        Real.log (Real.sqrt |geomMu z (p₀.1, p.2)|)) +
      Real.log (Real.sqrt |geomMu z p₀|) =
      Real.log (Real.sqrt |geomMu z p|) := by
    rcases p with ⟨u, v⟩; rcases p₀ with ⟨u₀, v₀⟩; ring
  rw [hexp_arg, Real.exp_log (Real.sqrt_pos.mpr (abs_pos.mpr (hz.geomMu_ne_zero (hsub hp))))]

private lemma sqrt_mul_sqrt_eq_one_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt a * Real.sqrt b = 1 ↔ a = 1 / b := by
  rw [← Real.sqrt_mul ha.le, Real.sqrt_eq_iff_eq_sq (mul_nonneg ha.le hb.le) zero_le_one,
    one_pow, eq_div_iff hb.ne']

/-- Characterization of canonical principal parameters (lines 668–671): on an open convex
rectangle `I ×ˢ J ⊆ D` with $c_0 = \ln\sqrt{|\mu(p_0)|}$, the coordinates are canonical principal
parameters iff $E = 1/|\mu|$ and $G = 1/|\mu|$ on `I ×ˢ J`. -/
theorem isCanonicalPrincipalParamOn_iff_firstFund_eq_inv_abs_geomMu
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) :
    IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀
        (Real.log (Real.sqrt |geomMu z p₀|)) (Real.log (Real.sqrt |geomMu z p₀|)) ↔
      ∀ p ∈ I ×ˢ J, firstFundE z p = 1 / |geomMu z p| ∧ firstFundG z p = 1 / |geomMu z p| := by
  have hz' := hz.mono (hI_open.prod hJ_open) hsub
  have hgen' : IsGeneralTypeOn z (I ×ˢ J) := by
    rw [isGeneralTypeOn_iff]
    exact ⟨hz'.isMarginallyTrappedOn, fun p hp ↦ (isGeneralTypeOn_iff.mp hgen).2 p (hsub hp)⟩
  rw [isCanonicalPrincipalParamOn_iff]
  constructor
  · intro h p hp
    obtain ⟨hφ, hψ⟩ := h.2.2.2 p hp
    rw [canonPhi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀ hp] at hφ
    rw [canonPsi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀ hp] at hψ
    exact ⟨(sqrt_mul_sqrt_eq_one_iff (hz.isSpacelikeSurfaceOn.firstFundE_pos (hsub hp))
        (abs_pos.mpr (hz.geomMu_ne_zero (hsub hp)))).mp hφ,
      (sqrt_mul_sqrt_eq_one_iff (hz.isSpacelikeSurfaceOn.firstFundG_pos (hsub hp))
        (abs_pos.mpr (hz.geomMu_ne_zero (hsub hp)))).mp hψ⟩
  · intro h
    refine ⟨hz', hgen', hp₀, fun p hp ↦ ?_⟩
    rw [canonPhi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀ hp,
      canonPsi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀ hp]
    exact ⟨(sqrt_mul_sqrt_eq_one_iff (hz.isSpacelikeSurfaceOn.firstFundE_pos (hsub hp))
        (abs_pos.mpr (hz.geomMu_ne_zero (hsub hp)))).mpr (h p hp).1,
      (sqrt_mul_sqrt_eq_one_iff (hz.isSpacelikeSurfaceOn.firstFundG_pos (hsub hp))
        (abs_pos.mpr (hz.geomMu_ne_zero (hsub hp)))).mpr (h p hp).2⟩

/-- Remark 5.1: equivalence with the special isothermal parameter characterization
$E = G = 1/|\mu|$ and $F = 0$. -/
theorem isCanonicalPrincipalParamOn_iff_isothermal_inv_abs_geomMu
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) :
    IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀
        (Real.log (Real.sqrt |geomMu z p₀|)) (Real.log (Real.sqrt |geomMu z p₀|)) ↔
      ∀ p ∈ I ×ˢ J, firstFundE z p = 1 / |geomMu z p| ∧
        firstFundG z p = 1 / |geomMu z p| ∧ firstFundF z p = 0 := by
  rw [isCanonicalPrincipalParamOn_iff_firstFund_eq_inv_abs_geomMu
    hz hgen hpmc hI_open hI_conv hJ_open hJ_conv hsub hp₀]
  exact ⟨fun h p hp ↦ ⟨(h p hp).1, (h p hp).2, hz.firstFundF_eq_zero (hsub hp)⟩,
    fun h p hp ↦ ⟨(h p hp).1, (h p hp).2.1⟩⟩

/-- Remark 5.3 (first part): for a marginally trapped surface of general type with parallel mean
curvature vector field, $E(u, v) |\mu(u, v)|$ is independent of $v$ on `I ×ˢ J`. -/
theorem firstFundE_mul_abs_geomMu_indep_v {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    firstFundE z (u, v) * |geomMu z (u, v)| = firstFundE z (u, p₀.2) * |geomMu z (u, p₀.2)| := by
  have hind := canonPhi_indep_v hz hgen hJ_open hJ_conv hsub hp₀
    (Real.log (Real.sqrt |geomMu z p₀|)) hu hv
  have h1 := canonPhi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀
    (show (u, v) ∈ I ×ˢ J from ⟨hu, hv⟩)
  have h2 := canonPhi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀
    (show (u, p₀.2) ∈ I ×ˢ J from ⟨hu, hp₀.2⟩)
  rw [h1, h2] at hind
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) hind
  have hE1 := (hz.isSpacelikeSurfaceOn.firstFundE_pos
    (hsub (show (u, v) ∈ I ×ˢ J from ⟨hu, hv⟩))).le
  have hE2 := (hz.isSpacelikeSurfaceOn.firstFundE_pos
    (hsub (show (u, p₀.2) ∈ I ×ˢ J from ⟨hu, hp₀.2⟩))).le
  rw [mul_pow, mul_pow, Real.sq_sqrt hE1, Real.sq_sqrt hE2,
    Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at hsq
  exact hsq

/-- Remark 5.3 (second part): for a marginally trapped surface of general type with parallel mean
curvature vector field, $G(u, v) |\mu(u, v)|$ is independent of $u$ on `I ×ˢ J`. -/
theorem firstFundG_mul_abs_geomMu_indep_u {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    (hpmc : HasParallelMeanCurvatureOn z D)
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    firstFundG z (u, v) * |geomMu z (u, v)| = firstFundG z (p₀.1, v) * |geomMu z (p₀.1, v)| := by
  have hind := canonPsi_indep_u hz hgen hI_open hI_conv hsub hp₀
    (Real.log (Real.sqrt |geomMu z p₀|)) hu hv
  have h1 := canonPsi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀
    (show (u, v) ∈ I ×ˢ J from ⟨hu, hv⟩)
  have h2 := canonPsi_eq_sqrt_mul_sqrt_abs_geomMu hz hgen hpmc hI_conv hJ_conv hsub hp₀
    (show (p₀.1, v) ∈ I ×ˢ J from ⟨hp₀.1, hv⟩)
  rw [h1, h2] at hind
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) hind
  have hG1 := (hz.isSpacelikeSurfaceOn.firstFundG_pos
    (hsub (show (u, v) ∈ I ×ˢ J from ⟨hu, hv⟩))).le
  have hG2 := (hz.isSpacelikeSurfaceOn.firstFundG_pos
    (hsub (show (p₀.1, v) ∈ I ×ˢ J from ⟨hp₀.1, hv⟩))).le
  rw [mul_pow, mul_pow, Real.sq_sqrt hG1, Real.sq_sqrt hG2,
    Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at hsq
  exact hsq

end CanonicalFunctionsAndRemarks

section Remark54Counterexample

/-- The Chen–Van der Veken flat product marginally trapped surface in $\mathbb{R}^4_1$:
$z(u, v) = (\cos(u - v), \sin(u - v), \sinh(u + v), \cosh(u + v))$. -/
noncomputable def flatPMCSurface (p : ℝ × ℝ) : Minkowski31 :=
  ![Real.cos (p.1 - p.2), Real.sin (p.1 - p.2), Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)]

/-- Definitional unfolding of `flatPMCSurface`. -/
theorem flatPMCSurface_def (p : ℝ × ℝ) :
    flatPMCSurface p =
      ![Real.cos (p.1 - p.2), Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by rfl

private lemma hasDerivAt_pi4 {f : ℝ → Minkowski31} {v : Minkowski31} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s ↦ f s i) (v i) t) : HasDerivAt f v t :=
  hasDerivAt_pi.mpr h

private lemma contDiff_flatPMCSurface : ContDiff ℝ ∞ flatPMCSurface := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd)
  · exact Real.contDiff_sin.comp (contDiff_fst.sub contDiff_snd)
  · exact Real.contDiff_sinh.comp (contDiff_fst.add contDiff_snd)
  · exact Real.contDiff_cosh.comp (contDiff_fst.add contDiff_snd)

private lemma partialU_flatPMCSurface (p : ℝ × ℝ) :
    partialU flatPMCSurface p =
      ![-Real.sin (p.1 - p.2), Real.cos (p.1 - p.2),
        Real.cosh (p.1 + p.2), Real.sinh (p.1 + p.2)] := by
  refine HasDerivAt.partialU_eq (hasDerivAt_pi4 fun i ↦ ?_)
  fin_cases i
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_cos (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_sin (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)

private lemma partialV_flatPMCSurface (p : ℝ × ℝ) :
    partialV flatPMCSurface p =
      ![Real.sin (p.1 - p.2), -Real.cos (p.1 - p.2),
        Real.cosh (p.1 + p.2), Real.sinh (p.1 + p.2)] := by
  refine HasDerivAt.partialV_eq (hasDerivAt_pi4 fun i ↦ ?_)
  fin_cases i
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_cos (p.1 - p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2))
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_sin (p.1 - p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2))
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2))
  · simpa [flatPMCSurface_def, Function.comp_def] using
      (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2))

/-- First fundamental form coefficient $E = 2$ for `flatPMCSurface`. -/
theorem firstFundE_flatPMCSurface (p : ℝ × ℝ) : firstFundE flatPMCSurface p = 2 := by
  rw [firstFundE_def, partialU_flatPMCSurface, minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  nlinarith

/-- First fundamental form coefficient $F = 0$ for `flatPMCSurface`. -/
theorem firstFundF_flatPMCSurface (p : ℝ × ℝ) : firstFundF flatPMCSurface p = 0 := by
  rw [firstFundF_def, partialU_flatPMCSurface, partialV_flatPMCSurface, minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  nlinarith

/-- First fundamental form coefficient $G = 2$ for `flatPMCSurface`. -/
theorem firstFundG_flatPMCSurface (p : ℝ × ℝ) : firstFundG flatPMCSurface p = 2 := by
  rw [firstFundG_def, partialV_flatPMCSurface, minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  nlinarith

private lemma firstFundDisc_flatPMCSurface (p : ℝ × ℝ) :
    firstFundDisc flatPMCSurface p = 4 := by
  rw [firstFundDisc_def, firstFundE_flatPMCSurface, firstFundF_flatPMCSurface,
    firstFundG_flatPMCSurface]
  norm_num

private lemma isSpacelikeSurfaceOn_flatPMCSurface :
    IsSpacelikeSurfaceOn flatPMCSurface Set.univ := by
  rw [isSpacelikeSurfaceOn_iff]
  refine ⟨isOpen_univ, contDiff_flatPMCSurface.contDiffOn, fun p _ ↦ ?_⟩
  rw [firstFundE_flatPMCSurface, firstFundDisc_flatPMCSurface]
  norm_num

private lemma partialU_partialU_flatPMCSurface (p : ℝ × ℝ) :
    partialU (partialU flatPMCSurface) p =
      ![-Real.cos (p.1 - p.2), -Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by
  rw [show partialU flatPMCSurface = _ from funext partialU_flatPMCSurface]
  refine HasDerivAt.partialU_eq (hasDerivAt_pi4 fun i ↦ ?_); fin_cases i
  · simpa [Function.comp_def, Pi.neg_def] using
      ((Real.hasDerivAt_sin (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)).neg
  · simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)
  · simpa [Function.comp_def] using
      (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
  · simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)

private lemma partialU_partialV_flatPMCSurface (p : ℝ × ℝ) :
    partialU (partialV flatPMCSurface) p =
      ![Real.cos (p.1 - p.2), Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by
  rw [show partialV flatPMCSurface = _ from funext partialV_flatPMCSurface]
  refine HasDerivAt.partialU_eq (hasDerivAt_pi4 fun i ↦ ?_); fin_cases i
  · simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)
  · simpa [Function.comp_def, Pi.neg_def] using
      ((Real.hasDerivAt_cos (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)).neg
  · simpa [Function.comp_def] using
      (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
  · simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)

private lemma partialV_partialV_flatPMCSurface (p : ℝ × ℝ) :
    partialV (partialV flatPMCSurface) p =
      ![-Real.cos (p.1 - p.2), -Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by
  rw [show partialV flatPMCSurface = _ from funext partialV_flatPMCSurface]
  refine HasDerivAt.partialV_eq (hasDerivAt_pi4 fun i ↦ ?_); fin_cases i
  · simpa [Function.comp_def] using (Real.hasDerivAt_sin (p.1 - p.2)).comp p.2
      ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2))
  · simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_cos (p.1 - p.2)).comp p.2
      ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2))).neg
  · simpa [Function.comp_def] using (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.2
      ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2))
  · simpa [Function.comp_def] using (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.2
      ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2))

private lemma secondDeriv_mem_normalSubspace_flatPMCSurface (p : ℝ × ℝ) :
    partialU (partialU flatPMCSurface) p ∈ normalSubspace flatPMCSurface p ∧
    partialU (partialV flatPMCSurface) p ∈ normalSubspace flatPMCSurface p ∧
    partialV (partialV flatPMCSurface) p ∈ normalSubspace flatPMCSurface p := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · simp only [partialU_partialU_flatPMCSurface, partialU_partialV_flatPMCSurface,
      partialV_partialV_flatPMCSurface, partialU_flatPMCSurface, partialV_flatPMCSurface,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma secondFundForm_flatPMCSurface (p : ℝ × ℝ) :
    secondFundForm flatPMCSurface p (1, 0) (1, 0) = partialU (partialU flatPMCSurface) p ∧
    secondFundForm flatPMCSurface p (1, 0) (0, 1) = partialU (partialV flatPMCSurface) p ∧
    secondFundForm flatPMCSurface p (0, 1) (0, 1) = partialV (partialV flatPMCSurface) p := by
  have hmem := secondDeriv_mem_normalSubspace_flatPMCSurface p
  refine ⟨?_, ?_, ?_⟩
  · rw [secondFundForm_def]
    simp only [mul_one, mul_zero, one_smul, zero_smul, add_zero]
    exact normalProj_eq_self_of_mem_normalSubspace hmem.1
  · rw [secondFundForm_def]
    simp only [mul_one, mul_zero, one_smul, zero_smul, add_zero, zero_add]
    exact normalProj_eq_self_of_mem_normalSubspace hmem.2.1
  · rw [secondFundForm_def]
    simp only [mul_one, mul_zero, one_smul, zero_smul, add_zero, zero_add]
    exact normalProj_eq_self_of_mem_normalSubspace hmem.2.2

private lemma meanCurvatureVec_flatPMCSurface (p : ℝ × ℝ) :
    meanCurvatureVec flatPMCSurface p =
      (1 / 2 : ℝ) • ![-Real.cos (p.1 - p.2), -Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by
  have hs := secondFundForm_flatPMCSurface p
  rw [meanCurvatureVec_def, firstFundDisc_flatPMCSurface, firstFundE_flatPMCSurface,
    firstFundF_flatPMCSurface, firstFundG_flatPMCSurface, hs.1, hs.2.2,
    partialU_partialU_flatPMCSurface, partialV_partialV_flatPMCSurface]
  ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma isMarginallyTrappedOn_flatPMCSurface :
    IsMarginallyTrappedOn flatPMCSurface Set.univ := by
  rw [isMarginallyTrappedOn_iff]
  refine ⟨isSpacelikeSurfaceOn_flatPMCSurface, fun p _ ↦ ⟨?_, ?_⟩⟩
  · intro h0
    have h3 := congr_fun h0 3
    rw [meanCurvatureVec_flatPMCSurface] at h3
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val] at h3
    have hpos : (0 : ℝ) < Real.cosh (p.1 + p.2) := Real.cosh_pos _
    linarith
  · rw [meanCurvatureVec_flatPMCSurface, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
    have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
    nlinarith

/-- The flat product surface `flatPMCSurface` is parametrized by principal parameters on all of
`Set.univ`. -/
theorem isPrincipalParamOn_flatPMCSurface :
    IsPrincipalParamOn flatPMCSurface Set.univ := by
  rw [isPrincipalParamOn_iff]
  refine ⟨isMarginallyTrappedOn_flatPMCSurface, fun p _ ↦ ?_⟩
  have hs := secondFundForm_flatPMCSurface p
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  refine ⟨firstFundF_flatPMCSurface p, ?_, ?_, ?_⟩
  · rw [hs.1, partialU_partialU_flatPMCSurface, meanCurvatureVec_flatPMCSurface,
      minkowski31Inner_smul_right, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  · rw [hs.2.2, partialV_partialV_flatPMCSurface, meanCurvatureVec_flatPMCSurface,
      minkowski31Inner_smul_right, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  · rw [hs.2.1, partialU_partialV_flatPMCSurface, meanCurvatureVec_flatPMCSurface,
      minkowski31Inner_smul_right, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hval : (Real.cos (p.1 - p.2) * -Real.cos (p.1 - p.2) +
        Real.sin (p.1 - p.2) * -Real.sin (p.1 - p.2) +
        Real.sinh (p.1 + p.2) * Real.sinh (p.1 + p.2) -
        Real.cosh (p.1 + p.2) * Real.cosh (p.1 + p.2)) = -2 := by nlinarith
    rw [hval]; norm_num

private lemma conjugateNullNormal_flatPMCSurface (p : ℝ × ℝ) :
    conjugateNullNormal flatPMCSurface p =
      ![Real.cos (p.1 - p.2), Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  symm
  refine isMarginallyTrappedOn_flatPMCSurface.eq_conjugateNullNormal_of_mem_normalSubspace
    (Set.mem_univ p) ?_ ?_ ?_
  · rw [← partialU_partialV_flatPMCSurface]
    exact (secondDeriv_mem_normalSubspace_flatPMCSurface p).2.1
  · rw [minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  · rw [meanCurvatureVec_flatPMCSurface, minkowski31Inner_smul_left, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith

private lemma derivAlongX_geomX_flatPMCSurface (p : ℝ × ℝ) :
    derivAlongX flatPMCSurface (geomX flatPMCSurface) p =
      (1 / 2 : ℝ) • partialU (partialU flatPMCSurface) p := by
  have hgx : geomX flatPMCSurface = fun q ↦ (Real.sqrt 2)⁻¹ • partialU flatPMCSurface q := by
    ext q i; rw [geomX_def, firstFundE_flatPMCSurface]
  rw [derivAlongX_def, firstFundE_flatPMCSurface, hgx, partialU_const_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private lemma derivAlongX_geomY_flatPMCSurface (p : ℝ × ℝ) :
    derivAlongX flatPMCSurface (geomY flatPMCSurface) p =
      (1 / 2 : ℝ) • partialU (partialV flatPMCSurface) p := by
  have hgy : geomY flatPMCSurface = fun q ↦ (Real.sqrt 2)⁻¹ • partialV flatPMCSurface q := by
    ext q i; rw [geomY_def, firstFundG_flatPMCSurface]
  rw [derivAlongX_def, firstFundE_flatPMCSurface, hgy, partialU_const_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Invariant $\nu = 0$ for `flatPMCSurface`. -/
theorem geomNu_flatPMCSurface (p : ℝ × ℝ) : geomNu flatPMCSurface p = 0 := by
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  rw [geomNu_def, derivAlongX_geomX_flatPMCSurface, partialU_partialU_flatPMCSurface,
    geomN2_def, conjugateNullNormal_flatPMCSurface, minkowski31Inner_smul_left,
    minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

/-- Invariant $\lambda = 0$ for `flatPMCSurface`. -/
theorem geomLambda_flatPMCSurface (p : ℝ × ℝ) : geomLambda flatPMCSurface p = 0 := by
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  rw [geomLambda_def, derivAlongX_geomY_flatPMCSurface, partialU_partialV_flatPMCSurface,
    geomN2_def, conjugateNullNormal_flatPMCSurface, minkowski31Inner_smul_left,
    minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

/-- Invariant $\mu = 1/2$ for `flatPMCSurface`. -/
theorem geomMu_flatPMCSurface (p : ℝ × ℝ) : geomMu flatPMCSurface p = 1 / 2 := by
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  rw [geomMu_def, derivAlongX_geomY_flatPMCSurface, partialU_partialV_flatPMCSurface,
    geomN1_def, meanCurvatureVec_flatPMCSurface, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

/-- Vanishing Gauss curvature $K = 0$ (flatness) of `flatPMCSurface`. -/
theorem gaussCurvature_flatPMCSurface (p : ℝ × ℝ) :
    gaussCurvature flatPMCSurface p = 0 := by
  rw [isPrincipalParamOn_flatPMCSurface.gaussCurvature_eq (Set.mem_univ p),
    geomLambda_flatPMCSurface, mul_zero, zero_mul]

/-- Vanishing normal curvature $\varkappa = 0$ of `flatPMCSurface`. -/
theorem normalCurvature_flatPMCSurface (p : ℝ × ℝ) :
    normalCurvature flatPMCSurface p = 0 := by
  rw [isPrincipalParamOn_flatPMCSurface.normalCurvature_eq (Set.mem_univ p),
    geomNu_flatPMCSurface, mul_zero]

/-- The flat product surface `flatPMCSurface` is of general type on `Set.univ`
($K^2 + \varkappa^2 = 0 \neq 1/4 = \mu^2$). -/
theorem isGeneralTypeOn_flatPMCSurface : IsGeneralTypeOn flatPMCSurface Set.univ := by
  rw [isPrincipalParamOn_flatPMCSurface.isGeneralTypeOn_iff_four_mul]
  intro p _
  rw [geomNu_flatPMCSurface, geomLambda_flatPMCSurface]
  norm_num

/-- The flat product surface `flatPMCSurface` has parallel mean curvature vector field ($DH = 0$)
on all of `Set.univ`. -/
theorem hasParallelMeanCurvatureOn_flatPMCSurface :
    HasParallelMeanCurvatureOn flatPMCSurface Set.univ := by
  rw [hasParallelMeanCurvatureOn_iff]
  intro p _ X
  have hH_fun : meanCurvatureVec flatPMCSurface = fun q ↦
      (1 / 2 : ℝ) • ![-Real.cos (q.1 - q.2), -Real.sin (q.1 - q.2),
        Real.sinh (q.1 + q.2), Real.cosh (q.1 + q.2)] :=
    funext meanCurvatureVec_flatPMCSurface
  have hHU : partialU (meanCurvatureVec flatPMCSurface) p =
      (1 / 2 : ℝ) • partialV flatPMCSurface p := by
    rw [hH_fun, partialU_const_smul, partialV_flatPMCSurface]
    congr 1
    refine HasDerivAt.partialU_eq (hasDerivAt_pi4 fun i ↦ ?_); fin_cases i
    · simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_cos (p.1 - p.2)).comp p.1
        ((hasDerivAt_id p.1).sub_const p.2)).neg
    · simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_sin (p.1 - p.2)).comp p.1
        ((hasDerivAt_id p.1).sub_const p.2)).neg
    · simpa [Function.comp_def] using
        (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
    · simpa [Function.comp_def] using
        (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
  have hHV : partialV (meanCurvatureVec flatPMCSurface) p =
      (1 / 2 : ℝ) • partialU flatPMCSurface p := by
    rw [hH_fun, partialV_const_smul, partialU_flatPMCSurface]
    congr 1
    refine HasDerivAt.partialV_eq (hasDerivAt_pi4 fun i ↦ ?_); fin_cases i
    · simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_cos (p.1 - p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2))).neg
    · simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_sin (p.1 - p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2))).neg
    · simpa [Function.comp_def] using (Real.hasDerivAt_sinh (p.1 + p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2))
    · simpa [Function.comp_def] using (Real.hasDerivAt_cosh (p.1 + p.2)).comp p.2
        ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2))
  rw [normalConnDeriv_def, ambientDeriv_def, hHU, hHV]
  have hΔ : firstFundDisc flatPMCSurface p ≠ 0 := by
    rw [firstFundDisc_flatPMCSurface]; norm_num
  have hmem : X.1 • (1 / 2 : ℝ) • partialV flatPMCSurface p +
      X.2 • (1 / 2 : ℝ) • partialU flatPMCSurface p ∈ tangentSubspace flatPMCSurface p := by
    have heq : X.1 • (1 / 2 : ℝ) • partialV flatPMCSurface p +
        X.2 • (1 / 2 : ℝ) • partialU flatPMCSurface p =
        tangentEmbed flatPMCSurface p (X.2 * (1 / 2), X.1 * (1 / 2)) := by
      rw [tangentEmbed_def, smul_smul, smul_smul, add_comm]
    rw [heq]
    exact tangentEmbed_mem_tangentSubspace flatPMCSurface p _
  exact normalProj_eq_zero_of_mem_tangentSubspace hΔ hmem

/-- The coordinates `(u, v)` on `flatPMCSurface` are already canonical principal parameters on
all of `Set.univ` with basepoint `(0, 0)` and constant $c_0 = \ln\sqrt{1/2}$. -/
theorem isCanonicalPrincipalParamOn_flatPMCSurface :
    IsCanonicalPrincipalParamOn flatPMCSurface Set.univ (0, 0)
      (Real.log (Real.sqrt (1 / 2))) (Real.log (Real.sqrt (1 / 2))) := by
  have hiff := isCanonicalPrincipalParamOn_iff_firstFund_eq_inv_abs_geomMu
    isPrincipalParamOn_flatPMCSurface isGeneralTypeOn_flatPMCSurface
    hasParallelMeanCurvatureOn_flatPMCSurface
    isOpen_univ convex_univ isOpen_univ convex_univ (by simp)
    (show ((0 : ℝ), (0 : ℝ)) ∈ (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ) from ⟨trivial, trivial⟩)
  rw [Set.univ_prod_univ, geomMu_flatPMCSurface,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hiff
  refine hiff.mpr fun p _ ↦ ?_
  rw [firstFundE_flatPMCSurface, firstFundG_flatPMCSurface, geomMu_flatPMCSurface]
  norm_num

/-- Full 4-dimensional affine span of `flatPMCSurface`: it does not lie in any 3-dimensional
affine hyperplane of $\mathbb{R}^4_1$. -/
theorem flatPMCSurface_not_in_affineHyperplane (a : Minkowski31) (d : ℝ)
    (h : ∀ p : ℝ × ℝ, minkowski31Inner a (flatPMCSurface p) = d) : a = 0 := by
  have hxy : ∀ x y : ℝ, a 0 * Real.cos x + a 1 * Real.sin x +
      a 2 * Real.sinh y - a 3 * Real.cosh y = d := by
    intro x y
    have hp := h ((x + y) / 2, (y - x) / 2)
    rw [flatPMCSurface_def, minkowski31Inner_apply] at hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp
    have hsub : (x + y) / 2 - (y - x) / 2 = x := by ring
    have hadd : (x + y) / 2 + (y - x) / 2 = y := by ring
    rw [hsub, hadd] at hp
    exact hp
  have h00 := hxy 0 0
  have hpi0 := hxy Real.pi 0
  have hpi20 := hxy (Real.pi / 2) 0
  have h01 := hxy 0 1
  have h0m1 := hxy 0 (-1)
  simp only [Real.cos_zero, Real.sin_zero, Real.sinh_zero, Real.cosh_zero,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sinh_neg, Real.cosh_neg, mul_one, mul_zero, add_zero, zero_add]
    at h00 hpi0 hpi20 h01 h0m1
  have ha0 : a 0 = 0 := by linarith
  have ha1 : a 1 = 0 := by linarith
  have hcosh_gt : (1 : ℝ) < Real.cosh 1 := by
    rw [Real.cosh_eq]
    have hexp_gt : (1 : ℝ) < Real.exp 1 := by simp
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg]
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : 2 * Real.exp 1 < Real.exp 1 * (Real.exp 1 + (Real.exp 1)⁻¹) := by
      have : Real.exp 1 * (Real.exp 1 + (Real.exp 1)⁻¹) = Real.exp 1 ^ 2 + 1 := by
        rw [mul_add, mul_inv_cancel₀ hexp_pos.ne', sq]
      rw [this]; nlinarith
    have hdiv : 2 < Real.exp 1 + (Real.exp 1)⁻¹ :=
      lt_of_mul_lt_mul_left (by linarith) hexp_pos.le
    linarith
  have hsinh_pos : (0 : ℝ) < Real.sinh 1 := by
    rw [Real.sinh_eq, Real.exp_neg]
    have hexp_gt : (1 : ℝ) < Real.exp 1 := by simp
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hinv_lt : (Real.exp 1)⁻¹ < 1 := (inv_lt_one₀ hexp_pos).mpr hexp_gt
    linarith
  have ha3 : a 3 = 0 := by
    have hprod : a 3 * (Real.cosh 1 - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
  have ha2 : a 2 = 0 := by
    have hprod : a 2 * Real.sinh 1 = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hsinh_pos.ne'
  ext i; fin_cases i
  · exact ha0
  · exact ha1
  · exact ha2
  · exact ha3

/-- Refutation of Remark 5.4 (lines 688–690) and the 3-dimensional subspace claim (lines 643–645):
there exists a marginally trapped surface of general type in $\mathbb{R}^4_1$ parametrized by
canonical principal parameters on all of $\mathbb{R}^2$ with parallel mean curvature vector field
that is flat ($\lambda = K = \varkappa = 0$) and does not lie in any 3-dimensional affine
hyperplane. -/
theorem not_flat_false_for_parallelMeanCurvature :
    ∃ z : ℝ × ℝ → Minkowski31,
      IsPrincipalParamOn z Set.univ ∧
      IsGeneralTypeOn z Set.univ ∧
      HasParallelMeanCurvatureOn z Set.univ ∧
      IsCanonicalPrincipalParamOn z Set.univ (0, 0)
        (Real.log (Real.sqrt (1 / 2))) (Real.log (Real.sqrt (1 / 2))) ∧
      (∀ p : ℝ × ℝ, geomLambda z p = 0 ∧ gaussCurvature z p = 0 ∧ normalCurvature z p = 0) ∧
      (∀ (a : Minkowski31) (d : ℝ),
        (∀ p : ℝ × ℝ, minkowski31Inner a (z p) = d) → a = 0) :=
  ⟨flatPMCSurface, isPrincipalParamOn_flatPMCSurface, isGeneralTypeOn_flatPMCSurface,
    hasParallelMeanCurvatureOn_flatPMCSurface, isCanonicalPrincipalParamOn_flatPMCSurface,
    fun p ↦ ⟨geomLambda_flatPMCSurface p, gaussCurvature_flatPMCSurface p,
      normalCurvature_flatPMCSurface p⟩,
    flatPMCSurface_not_in_affineHyperplane⟩

end Remark54Counterexample

end Papers.arxiv_2605_08367
