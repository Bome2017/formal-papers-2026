module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Mas, Fatma Terzioglu, Ilse C. F.
   Ipsen, "THE ROLE OF FOURIER ANALYSIS IN TWO DIMENSIONAL TOMOGRAPHY", arXiv:2604.18541 (v1),
   https://arxiv.org/abs/2604.18541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18541.Appendix
public import Papers.arxiv_2604_18541.Defs
public import Papers.arxiv_2604_18541.DivergentBeam
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Fourier-Analytic Inversion of the Fixed-Direction V-Line Transform

This module formalizes Section 3 (`\label{vline_sec}`) of Mas, Terzioglu,
and Ipsen, *The Role of Fourier Analysis in Two Dimensional Tomography* (`arXiv:2604.18541v1`):

* Pointwise rational Fourier-multiplier algebra (`\label{bigvlteq}`, `\label{VLTimp}`,
  `\label{VLTimp2}`, `\label{VLTimp3}`) combining the two divergent beam denominators over a
  common denominator and expressing the result via the normalized bisector direction
  $\mathbf{v} = (\mathbf{u}_1 + \mathbf{u}_2) / \|\mathbf{u}_1 + \mathbf{u}_2\|$.
* Distributional Fourier transform `fourier_vlineDist` of the fixed-direction V-line transform
  and annihilation of the hyperplane Dirac distributions under $\partial_{\mathbf{u}_1}
  \partial_{\mathbf{u}_2}$, yielding `fourier_lineDeriv_vlineDist_eq`.
* Integrability and parametric differentiation of $\mathcal{X}_{\mathbf{u}_1} f$ and
  $\mathcal{V}_{\mathbf{u}_1, \mathbf{u}_2} f$ along the bisector ray $\mathbf{v}$, together
  with the second-order directional derivative identity `lineDeriv_second_vlineFixed_eq`.
* Explicit V-line inversion formulas `vline_inversion_integral` (`\label{VLTinv}`),
  `vline_inversion` (`\label{VLTinv2}`), and `vline_inversion_real`, accompanied by a
  non-degenerate 2D witness `exists_nondegenerate_vline_example`.

## Main declarations

* `Papers.arxiv_2604_18541.vline_rational_sum`,
  `Papers.arxiv_2604_18541.vline_rational_mul_two_pi_I`,
  `Papers.arxiv_2604_18541.vline_fourier_multiplier_solve`
* `Papers.arxiv_2604_18541.fourier_vlineDist`,
  `Papers.arxiv_2604_18541.fourier_lineDeriv_vlineDist_eq`
* `Papers.arxiv_2604_18541.integrableOn_dbtFixed_bisector_of_schwartz`,
  `Papers.arxiv_2604_18541.integrableOn_vlineFixed_bisector_of_schwartz`,
  `Papers.arxiv_2604_18541.lineDeriv_second_vlineFixed_eq`
* `Papers.arxiv_2604_18541.vline_inversion_integral`,
  `Papers.arxiv_2604_18541.vline_inversion`,
  `Papers.arxiv_2604_18541.vline_inversion_real`,
  `Papers.arxiv_2604_18541.exists_nondegenerate_vline_example`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.18541v1`):
* `\label{bigvlteq}`, `\label{VLTimp}`, `\label{VLTimp2}`, `\label{VLTimp3}`:
  `vline_rational_sum`, `vline_rational_mul_two_pi_I`, `vline_fourier_multiplier_solve`,
  `fourier_vlineDist`, `fourier_lineDeriv_vlineDist_eq`.
* `\label{VLTinv}` and `\label{VLTinv2}`: `lineDeriv_second_vlineFixed_eq`,
  `vline_inversion_integral`, `vline_inversion`, `vline_inversion_real`.
-/

public section

namespace Papers.arxiv_2604_18541

open Filter MeasureTheory SchwartzMap Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap TemperedDistribution

noncomputable section

section VLineFourierAlgebra

/-- **Common-denominator combination (`\label{bigvlteq}`)**:
`-1 / (i 2π a) + -1 / (i 2π b) = -(a + b) / (i 2π a b)` for nonzero `a, b : ℝ`. -/
theorem vline_rational_sum (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    -1 / (Complex.I * 2 * Real.pi * a) + -1 / (Complex.I * 2 * Real.pi * b) =
      -((a + b : ℝ) : ℂ) / (Complex.I * 2 * Real.pi * a * b) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero, ha', hb', hpi]
  ring

/-- **Numerator-denominator scaling by `i 2π` (`\label{VLTimp}`)**:
`-⟪u₁ + u₂, ξ⟫ / (i 2π ⟪u₁, ξ⟫ ⟪u₂, ξ⟫) = (-i 2π ⟪u₁ + u₂, ξ⟫) / ((i 2π)^2 ⟪u₁, ξ⟫ ⟪u₂, ξ⟫)`. -/
theorem vline_rational_mul_two_pi_I (u₁ u₂ ξ : EuclideanSpace ℝ (Fin 2))
    (h₁ : ⟪u₁, ξ⟫ ≠ 0) (h₂ : ⟪u₂, ξ⟫ ≠ 0) :
    -((⟪u₁ + u₂, ξ⟫ : ℝ) : ℂ) / (Complex.I * 2 * Real.pi * ⟪u₁, ξ⟫ * ⟪u₂, ξ⟫) =
      (-Complex.I * 2 * Real.pi * ⟪u₁ + u₂, ξ⟫) /
        ((Complex.I * 2 * Real.pi) ^ 2 * ⟪u₁, ξ⟫ * ⟪u₂, ξ⟫) := by
  have h1' : (⟪u₁, ξ⟫ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  have h2' : (⟪u₂, ξ⟫ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero, h1', h2', hpi]

/-- **Bisector Fourier-multiplier inversion (`\label{VLTimp2}` & `\label{VLTimp3}`)**:
multiplying the rational V-line symbol by `((i 2π)^2 ⟪u₁, ξ⟫ ⟪u₂, ξ⟫) / (-i 2π ‖u₁ + u₂‖ ⟪v, ξ⟫)`
yields `1` off the singular hyperplanes. -/
theorem vline_fourier_multiplier_solve (u₁ u₂ ξ : EuclideanSpace ℝ (Fin 2))
    (hne : u₁ + u₂ ≠ 0) (h₁ : ⟪u₁, ξ⟫ ≠ 0) (h₂ : ⟪u₂, ξ⟫ ≠ 0)
    (hv : ⟪bisectorVec u₁ u₂, ξ⟫ ≠ 0) :
    (((Complex.I * 2 * Real.pi) ^ 2 * ⟪u₁, ξ⟫ * ⟪u₂, ξ⟫) /
        (-Complex.I * 2 * Real.pi * ‖u₁ + u₂‖ * ⟪bisectorVec u₁ u₂, ξ⟫)) *
      (-1 / (Complex.I * 2 * Real.pi * ⟪u₁, ξ⟫) +
        -1 / (Complex.I * 2 * Real.pi * ⟪u₂, ξ⟫)) = 1 := by
  have hnorm : ‖u₁ + u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hbis : ‖u₁ + u₂‖ * ⟪bisectorVec u₁ u₂, ξ⟫ = ⟪u₁ + u₂, ξ⟫ := by
    rw [bisectorVec_def, inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
      mul_inv_cancel₀ hnorm, one_mul]
  have hnorm' : (‖u₁ + u₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  have hv' : (⟪bisectorVec u₁ u₂, ξ⟫ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have h1' : (⟪u₁, ξ⟫ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  have h2' : (⟪u₂, ξ⟫ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [vline_rational_sum ⟪u₁, ξ⟫ ⟪u₂, ξ⟫ h₁ h₂, ← inner_add_left, ← hbis]
  push_cast
  field_simp [Complex.I_ne_zero, hnorm', hv', h1', h2', hpi]

/-- **Distributional Fourier transform of the fixed-direction V-line transform**:
`𝓕 (vlineDist u₁ u₂ hu₁' hu₂' f) = (ξ ↦ 𝓕 f ξ) • (dirPV_u₁ + (1/2) δ_u₁ + dirPV_u₂ + (1/2) δ_u₂)`.
-/
theorem fourier_vlineDist (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓕 (vlineDist u₁ u₂ (norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero))
        (norm_ne_zero_iff.mp (by rw [hu₂]; exact one_ne_zero)) f) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ 𝓕 f ξ)
        (dirPVInvTwoPiI u₁ hu₁ + (1 / 2 : ℂ) • hyperplaneDelta u₁ hu₁ +
          (dirPVInvTwoPiI u₂ hu₂ + (1 / 2 : ℂ) • hyperplaneDelta u₂ hu₂)) := by
  rw [vlineDist_def, FourierTransform.fourier_add, fourier_dbtDist u₁ hu₁ f,
    fourier_dbtDist u₂ hu₂ f, ← map_add]

/-- Distributional Fourier identity `𝓕 (∂_u (dbtDist u hu' f)) = -𝓕 f` for unit `u`. -/
private lemma fourier_lineDerivOp_dbtDist (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓕 (LineDeriv.lineDerivOp u
        (dbtDist u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) f)) =
      -𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have htg : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have hneg_fn :
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) =
        -(fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) := by
    ext ξ; simp
  have hmul := fourier_neg_lineDeriv_dbtDist u hu f
  rw [hneg_fn, TemperedDistribution.smulLeftCLM_neg htg, neg_apply,
    ← fourier_lineDerivOp_dist u (dbtDist u hu0 f),
    ← TemperedDistribution.fourier_toTemperedDistributionCLM_eq f] at hmul
  exact neg_eq_iff_eq_neg.mp hmul

/-- Commutativity of directional derivatives on `𝓢(ℝ², ℂ)`. -/
private lemma schwartz_lineDerivOp_comm (u₁ u₂ : EuclideanSpace ℝ (Fin 2))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ ψ) =
      LineDeriv.lineDerivOp u₂ (LineDeriv.lineDerivOp u₁ ψ) := by
  ext y
  have h1 : LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ ψ) y =
      iteratedFDeriv ℝ 2 ψ y ![u₁, u₂] := by
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      LineDeriv.iteratedLineDerivOp_fin_zero]
    rfl
  have h2 : LineDeriv.lineDerivOp u₂ (LineDeriv.lineDerivOp u₁ ψ) y =
      iteratedFDeriv ℝ 2 ψ y ![u₂, u₁] := by
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      LineDeriv.iteratedLineDerivOp_fin_zero]
    rfl
  have hsymm : IsSymmSndFDerivAt ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) y :=
    ((ψ.smooth 2).contDiffAt).isSymmSndFDerivAt (by simp)
  rw [h1, h2]
  exact hsymm.iteratedFDeriv_cons

/-- Commutativity of directional derivatives on `𝓢'(ℝ², ℂ)`. -/
private lemma lineDerivOp_dist_comm (u₁ u₂ : EuclideanSpace ℝ (Fin 2))
    (T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) :
    LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ T) =
      LineDeriv.lineDerivOp u₂ (LineDeriv.lineDerivOp u₁ T) := by
  ext φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply]
  congr 1
  simp only [LineDeriv.lineDerivOp_neg, neg_neg]
  exact schwartz_lineDerivOp_comm u₂ u₁ φ

/-- **Annihilation of hyperplane Dirac terms under `∂_{u₁} ∂_{u₂}`**:
`𝓕 (∂_{u₁} ∂_{u₂} (vlineDist u₁ u₂ f)) = -𝓕 (‖u₁ + u₂‖ • ∂_v f)` in `𝓢'(ℝ², ℂ)`. -/
theorem fourier_lineDeriv_vlineDist_eq (u₁ u₂ : EuclideanSpace ℝ (Fin 2))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓕 (LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂
        (vlineDist u₁ u₂ (norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero))
          (norm_ne_zero_iff.mp (by rw [hu₂]; exact one_ne_zero)) f))) =
      -𝓕 (‖u₁ + u₂‖ •
        LineDeriv.lineDerivOp (bisectorVec u₁ u₂) (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  rw [vlineDist_def, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add,
    FourierTransform.fourier_add, lineDerivOp_dist_comm u₁ u₂ (dbtDist u₁ hu₁' f),
    fourier_lineDerivOp_dist u₂, fourier_lineDerivOp_dbtDist u₁ hu₁ f,
    fourier_lineDerivOp_dist u₁, fourier_lineDerivOp_dbtDist u₂ hu₂ f]
  have hsmul :
      𝓕 (‖u₁ + u₂‖ •
          LineDeriv.lineDerivOp (bisectorVec u₁ u₂) (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) =
        (‖u₁ + u₂‖ : ℂ) •
          𝓕 (LineDeriv.lineDerivOp (bisectorVec u₁ u₂) (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) := by
    rw [← Complex.coe_smul (‖u₁ + u₂‖ : ℝ)
      (LineDeriv.lineDerivOp (bisectorVec u₁ u₂) (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)))]
    exact FourierTransform.fourier_smul (‖u₁ + u₂‖ : ℂ)
      (LineDeriv.lineDerivOp (bisectorVec u₁ u₂) (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)))
  rw [hsmul, fourier_lineDerivOp_dist (bisectorVec u₁ u₂)]
  ext φ
  have hg1 : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * 2 * Real.pi * (⟪u₁, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have hg2 : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * 2 * Real.pi * (⟪u₂, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have hgv : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * 2 * Real.pi * (⟪bisectorVec u₁ u₂, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [add_apply, neg_apply, smul_apply, map_neg,
    TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← neg_add, ← map_add, ← map_smul]
  congr 1
  refine DFunLike.congr_arg (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) ?_
  ext ξ
  have hnorm : ‖u₁ + u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hbis : (‖u₁ + u₂‖ : ℂ) * (⟪bisectorVec u₁ u₂, ξ⟫ : ℂ) =
      (⟪u₁, ξ⟫ : ℂ) + (⟪u₂, ξ⟫ : ℂ) := by
    rw [bisectorVec_def, inner_smul_left, RCLike.conj_to_real, inner_add_left]
    push_cast
    have hnorm' : (‖u₁ + u₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    field_simp [hnorm']
  simp only [add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply hg1,
    SchwartzMap.smulLeftCLM_apply hg2, SchwartzMap.smulLeftCLM_apply hgv,
    smul_eq_mul]
  linear_combination -(Complex.I * 2 * Real.pi * φ ξ) * hbis

end VLineFourierAlgebra

section BisectorIntegrability

/-- Quadratic cone lower bound `t^2 + s^2 ≤ ‖t • v + s • u₁‖^2` for `t, s ≥ 0` since
`⟪u₁, v⟫ > 0`. -/
private lemma norm_sq_bisector_ray_ge {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t ^ 2 + s ^ 2 ≤ ‖t • bisectorVec u₁ u₂ + s • u₁‖ ^ 2 := by
  have hv : ‖bisectorVec u₁ u₂‖ = 1 := norm_bisectorVec hne
  have huv : 0 < ⟪u₁, bisectorVec u₁ u₂⟫ := inner_left_bisectorVec_pos hu₁ hu₂ hne
  have huv' : 0 < ⟪bisectorVec u₁ u₂, u₁⟫ := by rwa [real_inner_comm]
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hv, hu₁, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs]
  have hcross : 0 ≤ t * (s * ⟪bisectorVec u₁ u₂, u₁⟫) := by positivity
  linarith [show (t * 1) ^ 2 + 2 * (t * (s * ⟪bisectorVec u₁ u₂, u₁⟫)) + (s * 1) ^ 2 =
    t ^ 2 + s ^ 2 + 2 * (t * (s * ⟪bisectorVec u₁ u₂, u₁⟫)) by ring]

/-- Uniform quartic Schwartz decay bound along `x + t • v + s • u₁` for `t > max 1 (2 * M)`
and `s > 0` whenever `‖x‖ ≤ M`. -/
private lemma norm_schwartz_bisector_double_ray_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), F)) {M t s : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ M)
    (ht : max 1 (2 * M) < t) (hs : 0 < s) :
    ‖g (x + t • bisectorVec u₁ u₂ + s • u₁)‖ ≤
      (32 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 4 0 g)) *
        (1 + t ^ 2)⁻¹ * (1 + s ^ 2)⁻¹ := by
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht2M : 2 * M < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  set w : EuclideanSpace ℝ (Fin 2) := t • bisectorVec u₁ u₂ + s • u₁
  have hw_sq : t ^ 2 + s ^ 2 ≤ ‖w‖ ^ 2 :=
    norm_sq_bisector_ray_ge hu₁ hu₂ hne ht_pos.le hs.le
  have ht_le_w : t ≤ ‖w‖ := by
    refine (sq_le_sq₀ ht_pos.le (norm_nonneg w)).mp ?_
    linarith [sq_nonneg s]
  have hw_half : ‖w‖ / 2 ≤ ‖x + w‖ := by
    have htri : ‖w‖ ≤ ‖x + w‖ + ‖x‖ := by
      calc ‖w‖ = ‖(x + w) - x‖ := by congr 1; abel
        _ ≤ ‖x + w‖ + ‖x‖ := norm_sub_le _ _
    linarith
  have hxw_sq : (1 / 4 : ℝ) * (t ^ 2 + s ^ 2) ≤ ‖x + w‖ ^ 2 := by
    have h1 : (‖w‖ / 2) ^ 2 ≤ ‖x + w‖ ^ 2 := by gcongr
    linarith [show (‖w‖ / 2) ^ 2 = (1 / 4 : ℝ) * ‖w‖ ^ 2 by ring]
  have ht2_le_t4 : t ^ 2 ≤ t ^ 4 := by
    have h1 : 1 ≤ t ^ 2 := one_le_pow₀ ht1.le
    nlinarith [sq_nonneg t]
  have hprod_le : (1 + t ^ 2) * (1 + s ^ 2) ≤ 32 * (1 + ‖x + w‖ ^ 4) := by
    have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith [one_le_pow₀ (n := 2) ht1.le]
    have h2 : t ^ 2 * (1 + s ^ 2) ≤ (t ^ 2 + s ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (t ^ 2), sq_nonneg (s ^ 2), sq_nonneg (t * s)]
    have h3 : (t ^ 2 + s ^ 2) ^ 2 ≤ 16 * ‖x + w‖ ^ 4 := by
      have h4 : ((1 / 4 : ℝ) * (t ^ 2 + s ^ 2)) ^ 2 ≤ (‖x + w‖ ^ 2) ^ 2 := by gcongr
      have h5 :
          ((1 / 4 : ℝ) * (t ^ 2 + s ^ 2)) ^ 2 = (1 / 16 : ℝ) * (t ^ 2 + s ^ 2) ^ 2 := by
        ring
      have h6 : (‖x + w‖ ^ 2) ^ 2 = ‖x + w‖ ^ 4 := by ring
      linarith
    have h4 : (1 + t ^ 2) * (1 + s ^ 2) ≤ 2 * t ^ 2 * (1 + s ^ 2) := by
      have : 0 ≤ 1 + s ^ 2 := by positivity
      gcongr
    linarith
  set S : ℝ := SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 4 0 g
  have hS : (1 + ‖x + w‖ ^ 4) * ‖g (x + w)‖ ≤ S := by
    have h0 := SchwartzMap.norm_le_seminorm ℝ g (x + w)
    have h4 := SchwartzMap.norm_pow_mul_le_seminorm ℝ g 4 (x + w)
    linarith
  have hden_pos : 0 < (1 + t ^ 2) * (1 + s ^ 2) := by positivity
  have hxw_eq : x + t • bisectorVec u₁ u₂ + s • u₁ = x + w := by
    simp only [w, add_assoc]
  rw [hxw_eq, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hden_pos]
  calc ‖g (x + w)‖ * ((1 + t ^ 2) * (1 + s ^ 2))
    _ ≤ ‖g (x + w)‖ * (32 * (1 + ‖x + w‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = 32 * ((1 + ‖x + w‖ ^ 4) * ‖g (x + w)‖) := by ring
    _ ≤ 32 * S := by gcongr

/-- Uniform `(1 + t^2)⁻¹` tail decay of `t ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)`
for `t > max 1 (2 * M)` whenever `‖x‖ ≤ M`. -/
private lemma norm_dbtFixed_bisector_tail_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), F)) {M t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ M) (ht : max 1 (2 * M) < t) :
    ‖dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)‖ ≤
      (32 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 4 0 g) * Real.pi) *
        (1 + t ^ 2)⁻¹ := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  set C : ℝ := 32 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 4 0 g)
  have hC_nn : 0 ≤ C := by
    have := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) g
    have := apply_nonneg (SchwartzMap.seminorm ℝ 4 0) g
    positivity
  have hmaj_int : Integrable (fun s : ℝ ↦ C * (1 + t ^ 2)⁻¹ * (1 + s ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  calc ‖dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)‖
    _ = ‖∫ s in Ioi (0 : ℝ), g (x + t • bisectorVec u₁ u₂ + s • u₁)‖ := rfl
    _ ≤ ∫ s in Ioi (0 : ℝ), ‖g (x + t • bisectorVec u₁ u₂ + s • u₁)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), C * (1 + t ^ 2)⁻¹ * (1 + s ^ 2)⁻¹ :=
        setIntegral_mono_on (integrableOn_ray_of_schwartz g hu₁' _).norm hmaj_int.integrableOn
          measurableSet_Ioi fun s hs ↦
            norm_schwartz_bisector_double_ray_le hu₁ hu₂ hne g hx ht hs
    _ ≤ ∫ s : ℝ, C * (1 + t ^ 2)⁻¹ * (1 + s ^ 2)⁻¹ :=
        setIntegral_le_integral hmaj_int (.of_forall fun _ ↦ by positivity)
    _ = C * Real.pi * (1 + t ^ 2)⁻¹ := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]
        ring

/-- Polymorphic bisector ray integrability for any Banach-space-valued Schwartz function. -/
private lemma integrableOn_dbtFixed_bisector_aux
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), F)) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun t : ℝ ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)) (Ioi 0) := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  have hcont_dbt : Continuous (dbtFixed u₁ g) :=
    (dbtFixed_contDiff_nat 0 g hu₁').continuous
  have hcont_ray : Continuous (fun t : ℝ ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)) :=
    hcont_dbt.comp (continuous_const.add (continuous_id.smul continuous_const))
  set T₀ : ℝ := max 1 (2 * ‖x‖)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hIoc : IntegrableOn (fun t : ℝ ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)) (Ioc 0 T₀) :=
    hcont_ray.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  set K : ℝ := 32 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 4 0 g) * Real.pi
  have hIoi : IntegrableOn (fun t : ℝ ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)) (Ioi T₀) := by
    refine (integrable_inv_one_add_sq.const_mul K).integrableOn.mono'
      hcont_ray.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_dbtFixed_bisector_tail_le hu₁ hu₂ hne g le_rfl ht
  rw [← Ioc_union_Ioi_eq_Ioi hT₀_pos.le]
  exact hIoc.union hIoi

/-- **Integrability of `dbtFixed u₁ g` along the bisector ray `x + t • bisectorVec u₁ u₂`**:
`t ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)` is integrable on `(0, ∞)` for any Schwartz `g`. -/
theorem integrableOn_dbtFixed_bisector_of_schwartz
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun t : ℝ ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂)) (Ioi 0) :=
  integrableOn_dbtFixed_bisector_aux hu₁ hu₂ hne g x

/-- **Integrability of `vlineFixed u₁ u₂ f` along the bisector ray `x + t • bisectorVec u₁ u₂`**:
`t ↦ vlineFixed u₁ u₂ f (x + t • bisectorVec u₁ u₂)` is integrable on `(0, ∞)` for any
Schwartz `f`. -/
theorem integrableOn_vlineFixed_bisector_of_schwartz
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun t : ℝ ↦ vlineFixed u₁ u₂ f (x + t • bisectorVec u₁ u₂)) (Ioi 0) := by
  have hswap : bisectorVec u₁ u₂ = bisectorVec u₂ u₁ := by
    simp [bisectorVec_def, add_comm]
  have h1 := integrableOn_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne f x
  have h2 := integrableOn_dbtFixed_bisector_of_schwartz hu₂ hu₁ (by rwa [add_comm]) f x
  rw [← hswap] at h2
  change IntegrableOn (fun t : ℝ ↦
    dbtFixed u₁ f (x + t • bisectorVec u₁ u₂) + dbtFixed u₂ f (x + t • bisectorVec u₁ u₂))
    (Ioi 0)
  exact h1.add h2

/-- **Second-order directional derivative of the V-line transform**:
`∂_{u₁} ∂_{u₂} (vlineFixed u₁ u₂ f) x = -‖u₁ + u₂‖ • ∂_v f x`. -/
theorem lineDeriv_second_vlineFixed_eq
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ (vlineFixed u₁ u₂ f) y u₂) x u₁ =
      -‖u₁ + u₂‖ • lineDeriv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) x (bisectorVec u₁ u₂) := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  have hu₂' : u₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₂]; exact one_ne_zero)
  have hfirst : (fun y ↦ lineDeriv ℝ (vlineFixed u₁ u₂ f) y u₂) =
      fun y ↦ dbtFixed u₁ (LineDeriv.lineDerivOp u₂ f) y + (-f y) := by
    ext y
    have h1 := hasFDerivAt_dbtFixed_of_schwartz f hu₁' y
    have h2 := hasFDerivAt_dbtFixed_of_schwartz f hu₂' y
    have hsum : HasLineDerivAt ℝ (vlineFixed u₁ u₂ f)
        ((dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ f) y) u₂ +
          (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ f) y) u₂) y u₂ := by
      have hadd : HasFDerivAt (fun z ↦ dbtFixed u₁ f z + dbtFixed u₂ f z)
          (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ f) y +
            dbtFixed u₂ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ f) y) y :=
        h1.add h2
      change HasLineDerivAt ℝ (fun z ↦ dbtFixed u₁ f z + dbtFixed u₂ f z) _ y u₂
      exact hadd.hasLineDerivAt u₂
    rw [hsum.lineDeriv]
    have hterm1 : (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ f) y) u₂ =
        dbtFixed u₁ (LineDeriv.lineDerivOp u₂ f) y := by
      simp only [dbtFixed_apply]
      rw [ContinuousLinearMap.integral_apply
        (integrableOn_ray_of_schwartz (SchwartzMap.fderivCLM ℝ _ ℂ f) hu₁' y)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv u₂ f (y + t • u₁)).symm
    have hterm2 : (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ f) y) u₂ =
        -f y := by
      have hld := neg_lineDeriv_dbtFixed_eq_of_schwartz f hu₂' y
      rw [(h2.hasLineDerivAt u₂).lineDeriv] at hld
      exact neg_eq_iff_eq_neg.mp hld
    rw [hterm1, hterm2]
  rw [hfirst]
  have hd1 := hasFDerivAt_dbtFixed_of_schwartz (LineDeriv.lineDerivOp u₂ f) hu₁' x
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -f y) (-(fderiv ℝ f x)) x :=
    (f.hasFDerivAt x).neg
  have hadd : HasFDerivAt (fun y ↦ dbtFixed u₁ (LineDeriv.lineDerivOp u₂ f) y + (-f y))
      (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ
        (LineDeriv.lineDerivOp u₂ f)) x + (-(fderiv ℝ f x))) x := hd1.add hd2
  rw [(hadd.hasLineDerivAt u₁).lineDeriv]
  change (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ
      (LineDeriv.lineDerivOp u₂ f)) x) u₁ + (-(fderiv ℝ f x)) u₁ = _
  have ha : (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ
      (LineDeriv.lineDerivOp u₂ f)) x) u₁ = -fderiv ℝ f x u₂ := by
    have hld := neg_lineDeriv_dbtFixed_eq_of_schwartz (LineDeriv.lineDerivOp u₂ f) hu₁' x
    rw [(hd1.hasLineDerivAt u₁).lineDeriv] at hld
    have heq : (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ
        (LineDeriv.lineDerivOp u₂ f)) x) u₁ = -(LineDeriv.lineDerivOp u₂ f) x :=
      neg_eq_iff_eq_neg.mp hld
    rw [heq, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [ha, neg_apply]
  have hfx : lineDeriv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) x (bisectorVec u₁ u₂) =
      fderiv ℝ f x (bisectorVec u₁ u₂) :=
    ((f.hasFDerivAt x).hasLineDerivAt (bisectorVec u₁ u₂)).lineDeriv
  rw [hfx, bisectorVec_def, map_smul, Complex.real_smul, Complex.real_smul, map_add]
  have hnorm : ‖u₁ + u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm' : (‖u₁ + u₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  push_cast
  field_simp [hnorm']
  ring

end BisectorIntegrability

section VLineInversion

/-- Fréchet differentiability of `y ↦ dbtFixed v (dbtFixed u₁ g) y` along `v = bisectorVec u₁ u₂`.
-/
private lemma hasFDerivAt_dbtFixed_bisector_of_schwartz
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ g) y)
      (dbtFixed (bisectorVec u₁ u₂)
        (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ g)) x₀) x₀ := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  let dg := SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ g
  set M : ℝ := ‖x₀‖ + 1
  set T₀ : ℝ := max 1 (2 * M)
  have hT₀_ge : 1 ≤ T₀ := le_max_left _ _
  set C₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0 dg + SchwartzMap.seminorm ℝ 2 0 dg) * (Real.pi / ‖u₁‖)
  set C₁ : ℝ := 32 * (SchwartzMap.seminorm ℝ 0 0 dg + SchwartzMap.seminorm ℝ 4 0 dg) * Real.pi
  let B : ℝ → ℝ := (Ioc 0 T₀).indicator (fun _ ↦ C₀) + fun t ↦ C₁ * (1 + t ^ 2)⁻¹
  have hB_int : IntegrableOn B (Ioi 0) := by
    have h1 : IntegrableOn ((Ioc 0 T₀).indicator (fun _ ↦ C₀)) (Ioi 0) :=
      (integrableOn_const (C := C₀) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc |>.integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ C₁ * (1 + t ^ 2)⁻¹) (Ioi 0) :=
      (integrable_inv_one_add_sq.const_mul C₁).integrableOn
    exact h1.add h2
  have hcont_dbt : Continuous (dbtFixed u₁ g) := (dbtFixed_contDiff_nat 0 g hu₁').continuous
  have hcont_ddbt : Continuous (dbtFixed u₁ dg) := (dbtFixed_contDiff_nat 0 dg hu₁').continuous
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ ↦ dbtFixed u₁ g (x + t • bisectorVec u₁ u₂))
        (volume.restrict (Ioi 0)) :=
    .of_forall fun x ↦
      (hcont_dbt.comp
        (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ dbtFixed u₁ g (x₀ + t • bisectorVec u₁ u₂))
      (volume.restrict (Ioi 0)) :=
    integrableOn_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne g x₀
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ dbtFixed u₁ dg (x₀ + t • bisectorVec u₁ u₂))
      (volume.restrict (Ioi 0)) :=
    (hcont_ddbt.comp
      (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      ‖dbtFixed u₁ dg (x + t • bisectorVec u₁ u₂)‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    have hnorm_x : ‖x‖ ≤ M := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ M := by dsimp only [M]; linarith
    dsimp only [B, Pi.add_apply]
    by_cases ht_le : t ≤ T₀
    · rw [indicator_of_mem (show t ∈ Ioc 0 T₀ from ⟨ht, ht_le⟩)]
      have hnonneg : 0 ≤ C₁ * (1 + t ^ 2)⁻¹ := by
        have := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) dg
        have := apply_nonneg (SchwartzMap.seminorm ℝ 4 0) dg
        positivity
      exact (norm_dbtFixed_le_of_schwartz dg hu₁' _).trans (le_add_of_nonneg_right hnonneg)
    · push Not at ht_le
      rw [indicator_of_notMem (s := Ioc 0 T₀) (fun h ↦ ht_le.not_ge h.2), zero_add]
      exact norm_dbtFixed_bisector_tail_le hu₁ hu₂ hne dg hnorm_x ht_le
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun y ↦ dbtFixed u₁ g (y + t • bisectorVec u₁ u₂))
        (dbtFixed u₁ dg (x + t • bisectorVec u₁ u₂)) x := by
    filter_upwards with t x _
    have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + t • bisectorVec u₁ u₂)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).add_const (t • bisectorVec u₁ u₂)
    have hcomp := (hasFDerivAt_dbtFixed_of_schwartz g hu₁'
      (x + t • bisectorVec u₁ u₂)).comp x hadd
    exact hcomp.congr_fderiv (by simp [dg, ContinuousLinearMap.comp_id])
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hB_int h_diff

/-- Directional derivative commutes inside `dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ g)`. -/
private lemma lineDeriv_dbtFixed_bisector_of_schwartz
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (w x : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ (fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ g) y) x w =
      dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (LineDeriv.lineDerivOp w g)) x := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  let dg := SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ g
  rw [((hasFDerivAt_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne g x).hasLineDerivAt w).lineDeriv]
  change (∫ t in Ioi (0 : ℝ), dbtFixed u₁ dg (x + t • bisectorVec u₁ u₂)) w =
    ∫ t in Ioi (0 : ℝ), dbtFixed u₁ (LineDeriv.lineDerivOp w g) (x + t • bisectorVec u₁ u₂)
  rw [ContinuousLinearMap.integral_apply (integrableOn_dbtFixed_bisector_aux hu₁ hu₂ hne dg x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change (∫ s in Ioi (0 : ℝ), dg (x + t • bisectorVec u₁ u₂ + s • u₁)) w =
    ∫ s in Ioi (0 : ℝ), (LineDeriv.lineDerivOp w g) (x + t • bisectorVec u₁ u₂ + s • u₁)
  rw [ContinuousLinearMap.integral_apply (integrableOn_ray_of_schwartz dg hu₁' _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact (SchwartzMap.lineDerivOp_apply_eq_fderiv w g _).symm

/-- Fundamental theorem of calculus along a ray:
`dbtFixed u (LineDeriv.lineDerivOp u h) y = -h y`. -/
private lemma dbtFixed_lineDerivOp_eq_neg {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (y : EuclideanSpace ℝ (Fin 2)) :
    dbtFixed u (LineDeriv.lineDerivOp u h) y = -h y := by
  have h1 := (hasFDerivAt_dbtFixed_of_schwartz h hu y).hasLineDerivAt u
  have h2 := neg_lineDeriv_dbtFixed_eq_of_schwartz h hu y
  rw [h1.lineDeriv] at h2
  have h3 : (dbtFixed u (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℂ h) y) u = -h y :=
    neg_eq_iff_eq_neg.mp h2
  rw [← h3]
  simp only [dbtFixed_apply]
  rw [ContinuousLinearMap.integral_apply
    (integrableOn_ray_of_schwartz (SchwartzMap.fderivCLM ℝ _ ℂ h) hu y)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact SchwartzMap.lineDerivOp_apply_eq_fderiv u h (y + s • u)

/-- **Operator-theoretic V-line inversion formula (`\label{VLTinv2}`)**:
`c_{u₁,u₂} ∂_{u₁} ∂_{u₂} 𝒳_v (𝒱_{u₁,u₂} f) x = f x` for complex Schwartz `f`. -/
theorem vline_inversion {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    vlineScale u₁ u₂ •
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂)
        x u₁ = f x := by
  have hu₁' : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; exact one_ne_zero)
  have hu₂' : u₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₂]; exact one_ne_zero)
  have hne' : u₂ + u₁ ≠ 0 := by rwa [add_comm]
  have hv_ne : bisectorVec u₁ u₂ ≠ 0 := bisectorVec_ne_zero hne
  have hswap : bisectorVec u₁ u₂ = bisectorVec u₂ u₁ := by
    simp [bisectorVec_def, add_comm]
  have hsplit : (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂) =
      fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (LineDeriv.lineDerivOp u₂ f)) y +
        dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (LineDeriv.lineDerivOp u₂ f)) y := by
    ext y
    have h1 := hasFDerivAt_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne f y
    have h2' := hasFDerivAt_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' f y
    have h2 : HasFDerivAt (fun z ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ f) z)
        (dbtFixed (bisectorVec u₁ u₂)
          (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ _ ℂ f)) y) y := by
      simpa only [← hswap] using h2'
    have hsum : HasLineDerivAt ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f))
        ((dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ _ ℂ f)) y) u₂ +
          (dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ _ ℂ f)) y) u₂)
        y u₂ := by
      have heq_fn : dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f) =
          fun z ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ f) z +
            dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ f) z := by
        ext z
        have hi1 := integrableOn_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne f z
        have hi2 := integrableOn_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' f z
        rw [← hswap] at hi2
        exact integral_add hi1 hi2
      rw [heq_fn]
      exact (h1.add h2).hasLineDerivAt u₂
    rw [hsum.lineDeriv, ← (h1.hasLineDerivAt u₂).lineDeriv, ← (h2.hasLineDerivAt u₂).lineDeriv,
      lineDeriv_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne f u₂ y]
    congr 1
    rw [hswap]
    exact lineDeriv_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' f u₂ y
  rw [hsplit]
  have hd1 := hasFDerivAt_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne (LineDeriv.lineDerivOp u₂ f) x
  have hd2' := hasFDerivAt_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' (LineDeriv.lineDerivOp u₂ f) x
  have hd2 : HasFDerivAt
      (fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (LineDeriv.lineDerivOp u₂ f)) y)
      (dbtFixed (bisectorVec u₁ u₂)
        (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ _ ℂ (LineDeriv.lineDerivOp u₂ f))) x) x := by
    simpa only [← hswap] using hd2'
  have hadd := hd1.add hd2
  change vlineScale u₁ u₂ • lineDeriv ℝ
    ((fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (LineDeriv.lineDerivOp u₂ f)) y) +
      fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (LineDeriv.lineDerivOp u₂ f)) y)
    x u₁ = f x
  rw [(hadd.hasLineDerivAt u₁).lineDeriv, add_apply,
    ← (hd1.hasLineDerivAt u₁).lineDeriv, ← (hd2.hasLineDerivAt u₁).lineDeriv,
    lineDeriv_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne (LineDeriv.lineDerivOp u₂ f) u₁ x]
  have hsecond : lineDeriv ℝ
      (fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (LineDeriv.lineDerivOp u₂ f)) y) x u₁ =
      dbtFixed (bisectorVec u₁ u₂)
        (dbtFixed u₂ (LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ f))) x := by
    rw [hswap]
    exact lineDeriv_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' (LineDeriv.lineDerivOp u₂ f) u₁ x
  rw [hsecond]
  have hcomm_op : LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ f) =
      LineDeriv.lineDerivOp u₂ (LineDeriv.lineDerivOp u₁ f) :=
    schwartz_lineDerivOp_comm u₁ u₂ f
  have hcollapse1 :
      dbtFixed (bisectorVec u₁ u₂)
        (dbtFixed u₁ (LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ f))) x =
      -dbtFixed (bisectorVec u₁ u₂) (LineDeriv.lineDerivOp u₂ f) x := by
    simp only [dbtFixed_apply]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact dbtFixed_lineDerivOp_eq_neg hu₁' (LineDeriv.lineDerivOp u₂ f)
      (x + t • bisectorVec u₁ u₂)
  have hcollapse2 :
      dbtFixed (bisectorVec u₁ u₂)
        (dbtFixed u₂ (LineDeriv.lineDerivOp u₁ (LineDeriv.lineDerivOp u₂ f))) x =
      -dbtFixed (bisectorVec u₁ u₂) (LineDeriv.lineDerivOp u₁ f) x := by
    rw [hcomm_op]
    simp only [dbtFixed_apply]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact dbtFixed_lineDerivOp_eq_neg hu₂' (LineDeriv.lineDerivOp u₁ f)
      (x + t • bisectorVec u₁ u₂)
  rw [hcollapse1, hcollapse2]
  have hcomb :
      -dbtFixed (bisectorVec u₁ u₂) (LineDeriv.lineDerivOp u₂ f) x +
        -dbtFixed (bisectorVec u₁ u₂) (LineDeriv.lineDerivOp u₁ f) x =
      -‖u₁ + u₂‖ •
        dbtFixed (bisectorVec u₁ u₂) (LineDeriv.lineDerivOp (bisectorVec u₁ u₂) f) x := by
    simp only [dbtFixed_apply, Complex.real_smul]
    rw [← integral_const_mul, ← neg_add, ← integral_add
      (integrableOn_ray_of_schwartz (LineDeriv.lineDerivOp u₂ f) hv_ne x)
      (integrableOn_ray_of_schwartz (LineDeriv.lineDerivOp u₁ f) hv_ne x), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, bisectorVec_def, map_smul, Complex.real_smul,
      map_add]
    have hnorm : ‖u₁ + u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hnorm' : (‖u₁ + u₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    push_cast
    field_simp [hnorm']
    ring
  rw [hcomb, dbtFixed_lineDerivOp_eq_neg hv_ne f x, vlineScale_def, Complex.real_smul,
    Complex.real_smul]
  have hnorm : ‖u₁ + u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm' : (‖u₁ + u₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  push_cast
  field_simp [hnorm']

/-- **Integral V-line inversion formula (`\label{VLTinv}`)**:
`‖u₁ + u₂‖⁻¹ • ∂_{u₁} ∂_{u₂} (∫_{t > 0} 𝒱_{u₁,u₂} f (· + t v)) x = f x`. -/
theorem vline_inversion_integral {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖u₁ + u₂‖⁻¹ •
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ
        (fun z ↦ ∫ t in Ioi (0 : ℝ), vlineFixed u₁ u₂ f (z + t • bisectorVec u₁ u₂)) y u₂)
        x u₁ = f x :=
  vline_inversion hu₁ hu₂ hne f x

/-- Directional derivatives commute with real-to-complex coercion on differentiable functions. -/
private lemma lineDeriv_ofReal {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x w : EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y ↦ (g y : ℂ)) x w = ((lineDeriv ℝ g x w : ℝ) : ℂ) := by
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasLineDerivAt w
  have hld : lineDeriv ℝ g x w = fderiv ℝ g x w := (hg.hasFDerivAt.hasLineDerivAt w).lineDeriv
  rw [hld]
  simpa [Function.comp_def] using hcomp.lineDeriv

/-- **Real-valued V-line inversion formula (`\label{VLTinv2}`)**:
`c_{u₁,u₂} ∂_{u₁} ∂_{u₂} 𝒳_v (𝒱_{u₁,u₂} f) x = f x` for real-valued Schwartz `f`. -/
theorem vline_inversion_real {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ + u₂ ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    vlineScale u₁ u₂ •
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂)
        x u₁ = f x := by
  have hne' : u₂ + u₁ ≠ 0 := by rwa [add_comm]
  have hswap : bisectorVec u₁ u₂ = bisectorVec u₂ u₁ := by
    simp [bisectorVec_def, add_comm]
  let fℂ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.postcompCLM Complex.ofRealCLM f
  have hfℂ : ∀ z : EuclideanSpace ℝ (Fin 2), fℂ z = (f z : ℂ) := fun _ ↦ rfl
  have h1 : ∀ y, dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ) y =
      ((dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f) y : ℝ) : ℂ) := by
    intro y
    have hvf : vlineFixed u₁ u₂ fℂ = fun z ↦ ((vlineFixed u₁ u₂ f z : ℝ) : ℂ) := by
      ext z
      rw [← vlineFixed_ofReal]
      rfl
    rw [hvf, dbtFixed_ofReal]
  have hdiff_inner : ∀ y : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y := by
    intro y
    have heq_re : dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f) =
        Complex.reCLM ∘
          (fun z ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ fℂ) z +
            dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ fℂ) z) := by
      ext z
      have hi1 := integrableOn_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne fℂ z
      have hi2 := integrableOn_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' fℂ z
      rw [← hswap] at hi2
      have hsum : dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ) z =
          dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ fℂ) z +
            dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ fℂ) z :=
        integral_add hi1 hi2
      have hre := congrArg Complex.re (h1 z)
      simp only [Complex.ofReal_re] at hre
      rw [← hre, hsum]
      rfl
    rw [heq_re]
    refine Complex.reCLM.differentiableAt.comp y (DifferentiableAt.add ?_ ?_)
    · exact (hasFDerivAt_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne fℂ y).differentiableAt
    · have h2' := (hasFDerivAt_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' fℂ y).differentiableAt
      simpa only [← hswap] using h2'
  have h2 : ∀ y, lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ)) y u₂ =
      ((lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂ : ℝ) : ℂ) := by
    intro y
    have hfun : dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ) =
        fun z ↦ ((dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f) z : ℝ) : ℂ) :=
      funext h1
    rw [hfun]
    exact lineDeriv_ofReal (hdiff_inner y)
  have hdiff_outer : DifferentiableAt ℝ
      (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂) x := by
    have heq_re :
        (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂) =
        Complex.reCLM ∘
          (fun y ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (LineDeriv.lineDerivOp u₂ fℂ)) y +
            dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (LineDeriv.lineDerivOp u₂ fℂ)) y) := by
      ext y
      have ha1 := hasFDerivAt_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne fℂ y
      have ha2' := hasFDerivAt_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' fℂ y
      have ha2 : HasFDerivAt (fun z ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ fℂ) z)
          (dbtFixed (bisectorVec u₁ u₂)
            (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ _ ℂ fℂ)) y) y := by
        simpa only [← hswap] using ha2'
      have hsum : HasLineDerivAt ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ))
          ((dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (SchwartzMap.fderivCLM ℝ _ ℂ fℂ)) y) u₂ +
            (dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (SchwartzMap.fderivCLM ℝ _ ℂ fℂ)) y) u₂)
          y u₂ := by
        have heq_fn : dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ) =
            fun z ↦ dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ fℂ) z +
              dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ fℂ) z := by
          ext z
          have hi1 := integrableOn_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne fℂ z
          have hi2 := integrableOn_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' fℂ z
          rw [← hswap] at hi2
          exact integral_add hi1 hi2
        rw [heq_fn]
        exact (ha1.add ha2).hasLineDerivAt u₂
      have hld_c : lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ)) y u₂ =
          dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₁ (LineDeriv.lineDerivOp u₂ fℂ)) y +
            dbtFixed (bisectorVec u₁ u₂) (dbtFixed u₂ (LineDeriv.lineDerivOp u₂ fℂ)) y := by
        rw [hsum.lineDeriv, ← (ha1.hasLineDerivAt u₂).lineDeriv,
          ← (ha2.hasLineDerivAt u₂).lineDeriv,
          lineDeriv_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne fℂ u₂ y]
        congr 1
        rw [hswap]
        exact lineDeriv_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne' fℂ u₂ y
      have hre := congrArg Complex.re (h2 y)
      simp only [Complex.ofReal_re] at hre
      rw [← hre, hld_c]
      rfl
    rw [heq_re]
    refine Complex.reCLM.differentiableAt.comp x (DifferentiableAt.add ?_ ?_)
    · exact (hasFDerivAt_dbtFixed_bisector_of_schwartz hu₁ hu₂ hne
        (LineDeriv.lineDerivOp u₂ fℂ) x).differentiableAt
    · have h2' := (hasFDerivAt_dbtFixed_bisector_of_schwartz hu₂ hu₁ hne'
        (LineDeriv.lineDerivOp u₂ fℂ) x).differentiableAt
      simpa only [← hswap] using h2'
  have hinv := vline_inversion hu₁ hu₂ hne fℂ x
  have hfun2 : (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ fℂ)) y u₂) =
      fun y ↦ ((lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂ : ℝ) : ℂ) :=
    funext h2
  rw [hfun2, lineDeriv_ofReal hdiff_outer, hfℂ, Complex.real_smul, ← Complex.ofReal_mul] at hinv
  exact Complex.ofReal_injective hinv

/-- **Non-vacuity witness for V-line inversion**:
orthogonal unit directions `e₀, e₁` in `ℝ²` (`u₁ ≠ u₂`, `u₁ + u₂ ≠ 0`) and a nonzero smooth
compactly supported Schwartz function `f` with `f 0 ≠ 0` satisfying `vline_inversion`. -/
theorem exists_nondegenerate_vline_example :
    ∃ (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ u₁ + u₂ ≠ 0 ∧
        u₁ ≠ u₂ ∧ ⟪u₁, u₂⟫ = 0 ∧ f 0 ≠ 0 ∧
          ∀ x : EuclideanSpace ℝ (Fin 2),
            vlineScale u₁ u₂ •
              lineDeriv ℝ
                (fun y ↦ lineDeriv ℝ (dbtFixed (bisectorVec u₁ u₂) (vlineFixed u₁ u₂ f)) y u₂)
                x u₁ = f x := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let u₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hu₁ : ‖u₁‖ = 1 := by simp [u₁]
  have hu₂ : ‖u₂‖ = 1 := by simp [u₂]
  have horth : ⟪u₁, u₂⟫ = 0 := by simp [u₁, u₂]
  have hne_dir : u₁ ≠ u₂ := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [u₁, u₂] at h0
  have hne : u₁ + u₂ ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [u₁, u₂] at h0
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (b x : ℂ)
  have hg_supp : HasCompactSupport g :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hg_cd : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := hg_supp.toSchwartzMap hg_cd
  have hf0 : f 0 ≠ 0 := by
    simp [f, g, b, ContDiffBump.one_of_mem_closedBall]
  exact ⟨u₁, u₂, f, hu₁, hu₂, hne, hne_dir, horth, hf0, vline_inversion hu₁ hu₂ hne f⟩

end VLineInversion

end

end Papers.arxiv_2604_18541
