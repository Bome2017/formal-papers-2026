module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Weighted Integral Operator (Appendix C.4)

This module formalizes the weighted integral operator `L f(x) = α(x) ∫ f(z) β(z) dμ(z)`,
its formal adjoint, its `D_θ`-kernel and Stein-pair contraction properties, and its closed-form
Stein score functions from Appendix C.4 of Nagai and Yano (2026), "A unified approach for
estimation of unnormalized models via Stein operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.weightedIntegralDomL`,
  `Papers.arxiv_2610_29510.weightedIntegralDomLStar`: natural domains for `L` and `LStar`.
- `Papers.arxiv_2610_29510.weightedIntegralL`,
  `Papers.arxiv_2610_29510.weightedIntegralLStar`: weighted integral operator and adjoint.
- `Papers.arxiv_2610_29510.weightedIntegral_isLinearOp`,
  `Papers.arxiv_2610_29510.weightedIntegralLStar_isLinearOp`,
  `Papers.arxiv_2610_29510.weightedIntegral_isAEEqCongr`,
  `Papers.arxiv_2610_29510.weightedIntegralLStar_isAEEqCongr`,
  `Papers.arxiv_2610_29510.weightedIntegral_isAdjointPair`: linearity, congruence, and
  adjointness.
- `Papers.arxiv_2610_29510.steinDiff_weightedIntegral`,
  `Papers.arxiv_2610_29510.hasDKernel_weightedIntegral`,
  `Papers.arxiv_2610_29510.isSteinPair_weightedIntegral_of_indicator_mem`: `D_θ` formula,
  `HasDKernel`, and Stein-pair criterion.
- `Papers.arxiv_2610_29510.weightedIntegralHyy`,
  `Papers.arxiv_2610_29510.weightedIntegralScoreConst`,
  `Papers.arxiv_2610_29510.weightedIntegralPsiTilde`,
  `Papers.arxiv_2610_29510.weightedIntegralSteinScore`,
  `Papers.arxiv_2610_29510.weightedIntegral_isSteinScore`: closed-form Stein score functions.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Appendix C.4 (`\label{sec:ExamplesWeightedIntegral}`, `\eqref{eq:WeightedIntegralOperator}`,
    `\eqref{eq:WeightedIntegralOperatorAdjoint}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_29510

/-! ### Weighted Integral Operator (Appendix C.4) -/

section WeightedIntegralOperator

private lemma partialDeriv_mul_log {X : Type*} {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (j : Fin d) {z : X} (hpz : p θ z ≠ 0)
    (hp_diff : DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ) :
    p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ =
      partialDeriv j (fun ϑ ↦ p ϑ z) θ := by
  rw [partialDeriv_def, ((hp_diff).hasFDerivAt.log hpz).fderiv, smul_apply, smul_eq_mul,
    ← partialDeriv_def]
  field_simp [hpz]

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

private lemma fin1_clm_apply (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) : T v = EuclideanSpace.single (0 : Fin 1)
      (v 0 * ⟪T (EuclideanSpace.single (0 : Fin 1) 1),
        EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ) := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [EuclideanSpace.single]
  ext i; obtain rfl : i = 0 := Fin.eq_zero i
  nth_rw 1 [hv]; rw [map_smul]; simp [EuclideanSpace.single, EuclideanSpace.inner_single_right]

private lemma integrable_of_integral_eq_one {μ : Measure X} {q : X → ℝ}
    (hq : ∫ x, q x ∂μ = 1) : Integrable q μ := by
  by_contra hnot; rw [integral_undef hnot] at hq; norm_num at hq

private lemma integral_mul_pos_of_pos {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {g : X → ℝ} (hg_pos : ∀ x, 0 < g x)
    (hg_int : Integrable g μ) : 0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hg_pos x).le) hg_int,
    show Function.support g = Set.univ from by ext x; simp [(hg_pos x).ne']]
  by_contra! hle
  have h1 := hp.integral_eq_one hθ
  rw [Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp hle), integral_zero_measure] at h1
  norm_num at h1

private lemma integral_mul_neg_of_neg {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {g : X → ℝ} (hg_neg : ∀ x, g x < 0)
    (hg_int : Integrable g μ) : ∫ x, g x ∂μ < 0 := by
  have hpos := integral_mul_pos_of_pos hp hθ (fun x ↦ neg_pos.mpr (hg_neg x)) hg_int.neg
  rw [integral_neg] at hpos; linarith

private lemma indicator_integral_pos {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    (hμS : 0 < μ S) {g : X → ℝ} (hg_pos : ∀ z, 0 < g z) (hg_int : Integrable g μ) :
    0 < ∫ z, S.indicator g z ∂μ := by
  rw [integral_indicator hS, integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦
    (hg_pos z).le) hg_int.integrableOn, show Function.support g = Set.univ from by
      ext z; simp [(hg_pos z).ne'], Measure.restrict_apply_univ]; exact hμS

private lemma ae_zero_of_mul_nonpos {μ : Measure X} {r w : X → ℝ} (hw : ∀ z, 0 < w z)
    (hint : Integrable (fun z ↦ r z * w z) μ) (h0 : (∫ z, r z * w z ∂μ) = 0)
    (hle : ∀ᵐ z ∂μ, r z ≤ 0) : r =ᵐ[μ] 0 :=
  ((integral_eq_zero_iff_of_nonneg_ae (hle.mono fun z hz ↦ neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg hz (hw z).le)) hint.neg).mp
      (by simp [integral_neg, h0])).mono fun z hz ↦
        (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right (hw z).ne'

/-- Natural domain of the weighted integral operator `L f(x) = α(x) ∫ f(z) β(z) dμ(z)`. -/
def weightedIntegralDomL (μ : Measure X) (β : X → ℝ) : Set (X → ℝ) :=
  {f : X → ℝ | Integrable (fun z ↦ f z * β z) μ}

@[simp]
theorem mem_weightedIntegralDomL (μ : Measure X) (β f : X → ℝ) :
    f ∈ weightedIntegralDomL μ β ↔ Integrable (fun z ↦ f z * β z) μ := Iff.rfl

/-- Natural domain of the adjoint weighted integral operator
`LStar V(x) = β(x) ∫ V_0(z) α(z) dμ(z)`. -/
def weightedIntegralDomLStar (μ : Measure X) (α : X → ℝ) : Set (X → EuclideanSpace ℝ (Fin 1)) :=
  {V : X → EuclideanSpace ℝ (Fin 1) | Integrable (fun z ↦ V z 0 * α z) μ}

@[simp]
theorem mem_weightedIntegralDomLStar (μ : Measure X) (α : X → ℝ)
    (V : X → EuclideanSpace ℝ (Fin 1)) :
    V ∈ weightedIntegralDomLStar μ α ↔ Integrable (fun z ↦ V z 0 * α z) μ := Iff.rfl

/-- Weighted integral operator `L f(x) = α(x) ∫ z, f(z) β(z) dμ(z)`
(`\eqref{eq:WeightedIntegralOperator}`). -/
def weightedIntegralL (μ : Measure X) (α β : X → ℝ) (f : X → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (α x * ∫ z, f z * β z ∂μ)

theorem weightedIntegralL_def (μ : Measure X) (α β : X → ℝ) (f : X → ℝ) (x : X) :
    weightedIntegralL μ α β f x =
      EuclideanSpace.single (0 : Fin 1) (α x * ∫ z, f z * β z ∂μ) := rfl

@[simp]
theorem weightedIntegralL_apply (μ : Measure X) (α β : X → ℝ) (f : X → ℝ) (x : X) :
    weightedIntegralL μ α β f x 0 = α x * ∫ z, f z * β z ∂μ := by
  simp [weightedIntegralL_def, EuclideanSpace.single]

/-- Formal adjoint `LStar V(x) = β(x) ∫ z, V_0(z) α(z) dμ(z)` of `weightedIntegralL`
(`\eqref{eq:WeightedIntegralOperatorAdjoint}`). -/
def weightedIntegralLStar (μ : Measure X) (α β : X → ℝ)
    (V : X → EuclideanSpace ℝ (Fin 1)) (x : X) : ℝ :=
  β x * ∫ z, V z 0 * α z ∂μ

theorem weightedIntegralLStar_def (μ : Measure X) (α β : X → ℝ)
    (V : X → EuclideanSpace ℝ (Fin 1)) (x : X) :
    weightedIntegralLStar μ α β V x = β x * ∫ z, V z 0 * α z ∂μ := rfl

/-- Subspace linearity of `weightedIntegralL` on `weightedIntegralDomL`. -/
theorem weightedIntegral_isLinearOp (μ : Measure X) (α β : X → ℝ) :
    IsLinearOp (weightedIntegralDomL μ β) (weightedIntegralL μ α β) := by
  refine ⟨by change Integrable (fun z ↦ (0 : ℝ) * β z) μ; simp,
    fun {f g} hf hg ↦ ?_, fun c {f} hf ↦ ?_, fun {f g} hf hg ↦ ?_, fun c {f} _ ↦ ?_⟩
  · change Integrable (fun z ↦ (f z + g z) * β z) μ; simp_rw [add_mul]; exact hf.add hg
  · change Integrable (fun z ↦ (c * f z) * β z) μ; simp_rw [mul_assoc]; exact hf.const_mul c
  · ext x i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Pi.add_apply, PiLp.add_apply, weightedIntegralL_apply]
    simp_rw [add_mul]; rw [integral_add hf hg, mul_add]
  · ext x i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, weightedIntegralL_apply]
    simp_rw [mul_assoc]; rw [integral_const_mul]; ring

/-- Subspace linearity of `weightedIntegralLStar` on `weightedIntegralDomLStar`. -/
theorem weightedIntegralLStar_isLinearOp (μ : Measure X) (α β : X → ℝ) :
    IsLinearOp (weightedIntegralDomLStar μ α) (weightedIntegralLStar μ α β) := by
  refine ⟨by change Integrable (fun z ↦ ((0 : X → EuclideanSpace ℝ (Fin 1)) z) 0 * α z) μ; simp,
    fun {V₁ V₂} hV₁ hV₂ ↦ ?_, fun c {V} hV ↦ ?_, fun {V₁ V₂} hV₁ hV₂ ↦ ?_, fun c {V} _ ↦ ?_⟩
  · change Integrable (fun z ↦ (V₁ z + V₂ z) 0 * α z) μ
    simp_rw [PiLp.add_apply, add_mul]; exact hV₁.add hV₂
  · change Integrable (fun z ↦ (c • V z) 0 * α z) μ
    simp_rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]; exact hV.const_mul c
  · ext x; simp only [Pi.add_apply, weightedIntegralLStar_def]
    simp_rw [PiLp.add_apply, add_mul]; rw [integral_add hV₁ hV₂, mul_add]
  · ext x; simp only [Pi.smul_apply, smul_eq_mul, weightedIntegralLStar_def]
    simp_rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]; rw [integral_const_mul]; ring

/-- Almost-everywhere congruence of `weightedIntegralL`. -/
theorem weightedIntegral_isAEEqCongr (μ : Measure X) (α β : X → ℝ) :
    IsAEEqCongr μ (weightedIntegralDomL μ β) (weightedIntegralL μ α β) :=
  fun {f g} _ _ hfg ↦ Eventually.of_forall fun x ↦ by
    rw [weightedIntegralL_def, weightedIntegralL_def,
      integral_congr_ae (hfg.mono fun z hz ↦ show f z * β z = g z * β z from hz ▸ rfl)]

/-- Almost-everywhere congruence of `weightedIntegralLStar`. -/
theorem weightedIntegralLStar_isAEEqCongr (μ : Measure X) (α β : X → ℝ) :
    IsAEEqCongr μ (weightedIntegralDomLStar μ α) (weightedIntegralLStar μ α β) :=
  fun {V₁ V₂} _ _ hV ↦ Eventually.of_forall fun x ↦ by
    rw [weightedIntegralLStar_def, weightedIntegralLStar_def,
      integral_congr_ae (hV.mono fun z hz ↦ show V₁ z 0 * α z = V₂ z 0 * α z from hz ▸ rfl)]

/-- Adjointness of `weightedIntegralL` and `weightedIntegralLStar`. -/
theorem weightedIntegral_isAdjointPair (μ : Measure X) (α β : X → ℝ) :
    IsAdjointPair μ (weightedIntegralDomL μ β) (weightedIntegralL μ α β)
      (weightedIntegralDomLStar μ α) (weightedIntegralLStar μ α β) := fun f _ V _ _ _ ↦ by
  rw [show (fun x ↦ f x * weightedIntegralLStar μ α β V x) =
      fun x ↦ (f x * β x) * (∫ z, V z 0 * α z ∂μ) from
      funext fun x ↦ by simp only [weightedIntegralLStar_def]; ring,
    show (fun x ↦ ⟪V x, weightedIntegralL μ α β f x⟫_ℝ) =
      fun x ↦ (V x 0 * α x) * (∫ z, f z * β z ∂μ) from funext fun x ↦ by
        rw [weightedIntegralL_def, EuclideanSpace.inner_single_right, conj_trivial]; ring,
    integral_mul_const, integral_mul_const, mul_comm]

/-- Difference operator `D_θ` applied to `weightedIntegralL`. -/
theorem steinDiff_weightedIntegral (μ : Measure X) (α β : X → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (f : X → ℝ) {x : X} (hpx : p θ x ≠ 0) :
    steinDiff (weightedIntegralL μ α β) p θ f x = EuclideanSpace.single (0 : Fin 1)
        ((α x / p θ x) * ((∫ z, f z * p θ z * β z ∂μ) - f x * ∫ z, p θ z * β z ∂μ)) := by
  rw [steinDiff_def]; ext i; obtain rfl : i = 0 := Fin.eq_zero i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, weightedIntegralL_apply,
    EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]; field_simp [hpx]

/-- **Proposition.** When `α, β > 0` and
`p_θ * β ∈ L¹(μ)` for all `θ ∈ Θ`, the weighted integral operator satisfies
`HasDKernel`. -/
theorem hasDKernel_weightedIntegral {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {α β : X → ℝ} (hα : ∀ x, 0 < α x) (hβ : ∀ x, 0 < β x)
    (hpβ : ∀ θ ∈ Θ, Integrable (fun z ↦ p θ z * β z) μ) :
    HasDKernel μ Θ p (weightedIntegralDomL μ β) (weightedIntegralL μ α β) := by
  intro θ hθ f _ _
  have hIβ_pos := integral_mul_pos_of_pos hp hθ (fun z ↦ mul_pos (hp.pos hθ z) (hβ z)) (hpβ θ hθ)
  refine ⟨fun hD0 ↦ ⟨(∫ z, f z * p θ z * β z ∂μ) / (∫ z, p θ z * β z ∂μ), ?_⟩, fun ⟨c, hfc⟩ ↦ ?_⟩
  · filter_upwards [hD0] with x hx
    rw [steinDiff_weightedIntegral μ α β p θ f (hp.pos hθ x).ne'] at hx
    exact (eq_div_iff hIβ_pos.ne').mpr (sub_eq_zero.mp ((mul_eq_zero.mp (by
      simpa [EuclideanSpace.single] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx)).resolve_left
      (div_ne_zero (hα x).ne' (hp.pos hθ x).ne'))).symm
  · have hint_f : (∫ z, f z * p θ z * β z ∂μ) = c * ∫ z, p θ z * β z ∂μ := by
      rw [integral_congr_ae (hfc.mono fun z (hz : f z = c) ↦
        show f z * p θ z * β z = c * p θ z * β z from hz ▸ rfl)]
      simp_rw [mul_assoc, integral_const_mul]
    filter_upwards [hfc] with x (hx : f x = c)
    rw [steinDiff_weightedIntegral μ α β p θ f (hp.pos hθ x).ne', hint_f, hx, sub_self, mul_zero]
    simp [EuclideanSpace.single]

/-- **Proposition.** If `h_{yy}(x, y) < 0`
on `Y` and `1_{\{p_{\theta*} / p_\theta > I_\beta[p_{\theta*}] / I_\beta[p_\theta]\}}` lies in
`F_\theta` for all `θ*, θ ∈ Θ`, then `(A_\theta, F_\theta)` is a Stein pair. -/
theorem isSteinPair_weightedIntegral_of_indicator_mem {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {α β : X → ℝ} (hα : ∀ x, 0 < α x)
    (hβ : ∀ x, 0 < β x) (hpβ : ∀ θ ∈ Θ, Integrable (fun z ↦ p θ z * β z) μ)
    {Y : Set (EuclideanSpace ℝ (Fin 1))} {h : X → EuclideanSpace ℝ (Fin 1) → ℝ}
    (huY : ∀ θ ∈ Θ, ∀ x, (p θ x)⁻¹ • weightedIntegralL μ α β (p θ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (F : EuclideanSpace ℝ (Fin d) → Set (X → ℝ))
    (hClass : ∀ θ ∈ Θ, IsSteinClass μ Θ p (weightedIntegralDomL μ β) (weightedIntegralL μ α β)
      (weightedIntegralDomLStar μ α) (weightedIntegralLStar μ α β) h θ (F θ))
    (hInd : ∀ θStar ∈ Θ, ∀ θ ∈ Θ, Set.indicator
      {x | (∫ z, p θStar z * β z ∂μ) / (∫ z, p θ z * β z ∂μ) < p θStar x / p θ x}
      (fun _ ↦ (1 : ℝ)) ∈ F θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair μ Θ (weightedIntegralL μ α β) (weightedIntegralLStar μ α β) h p θ (F θ) := by
  intro θStar hθStar
  refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ by
    subst hEq; exact densityExpect_steinOp_eq_zero hp (weightedIntegral_isAdjointPair μ α β) hθ
      (hpβ θ hθ) ((hClass θ hθ).1 hf)⟩
  let Iβ : (X → ℝ) → ℝ := fun q ↦ ∫ z, q z * β z ∂μ
  have hIβθ_pos : 0 < Iβ (p θ) :=
    integral_mul_pos_of_pos hp hθ (fun z ↦ mul_pos (hp.pos hθ z) (hβ z)) (hpβ θ hθ)
  let r : X → ℝ := fun x ↦ p θStar x / p θ x - Iβ (p θStar) / Iβ (p θ)
  let S_pos : Set X := {x | 0 < r x}
  have hS_eq : S_pos = {x | Iβ (p θStar) / Iβ (p θ) < p θStar x / p θ x} := by
    ext x; simp [S_pos, r, sub_pos]
  let f : X → ℝ := Set.indicator S_pos (fun _ ↦ (1 : ℝ))
  have hf_mem : f ∈ F θ := by dsimp only [f]; rw [hS_eq]; exact hInd θStar hθStar θ hθ
  have hr_ae : r =ᵐ[μ] 0 := by
    by_contra hr_ne
    have hS_meas : MeasurableSet S_pos :=
      hS_eq ▸ measurableSet_lt measurable_const ((hp.measurable hθStar).div (hp.measurable hθ))
    have hrpβ_pt : (fun z ↦ r z * (p θ z * β z)) =
        fun z ↦ p θStar z * β z - (Iβ (p θStar) / Iβ (p θ)) * (p θ z * β z) :=
      funext fun z ↦ by dsimp only [r]; field_simp [(hp.pos hθ z).ne']
    have hrpβ_int : Integrable (fun z ↦ r z * (p θ z * β z)) μ :=
      hrpβ_pt ▸ (hpβ θStar hθStar).sub ((hpβ θ hθ).const_mul _)
    have hrpβ_zero : (∫ z, r z * (p θ z * β z) ∂μ) = 0 := by
      rw [hrpβ_pt, integral_sub (hpβ θStar hθStar) ((hpβ θ hθ).const_mul _), integral_const_mul]
      dsimp only [Iβ]; rw [div_mul_cancel₀ _ hIβθ_pos.ne', sub_self]
    have hμ_S : 0 < μ S_pos := by
      by_contra! hle
      rw [show S_pos = {a | ¬ r a ≤ 0} from
        Set.ext fun y ↦ (not_le.symm : 0 < r y ↔ ¬ r y ≤ 0)] at hle
      exact hr_ne (ae_zero_of_mul_nonpos (fun z ↦ mul_pos (hp.pos hθ z) (hβ z)) hrpβ_int
        hrpβ_zero ((ae_iff.mpr (nonpos_iff_eq_zero.mp hle)).mono fun z hz ↦
          not_lt.mp (by simpa using hz)))
    have hμ_Sc : 0 < μ S_posᶜ := by
      by_contra! hle
      exact hr_ne ((ae_zero_of_mul_nonpos (fun z ↦ mul_pos (hp.pos hθ z) (hβ z))
        (by simpa [neg_mul] using hrpβ_int.neg) (by simp [neg_mul, integral_neg, hrpβ_zero])
        ((ae_iff.mpr (nonpos_iff_eq_zero.mp hle)).mono fun z hz ↦ neg_nonpos.mpr
          (by simpa [S_pos] using hz : 0 < r z).le)).mono fun z hz ↦ neg_eq_zero.mp hz)
    let cf : ℝ := Iβ (fun z ↦ f z * p θ z) / Iβ (p θ)
    have hI_pos : 0 < ∫ z, (f z * p θ z) * β z ∂μ :=
      (funext fun z ↦ by by_cases hz : z ∈ S_pos <;> simp [f, hz] :
        (fun z ↦ (f z * p θ z) * β z) = S_pos.indicator (fun z ↦ p θ z * β z)) ▸
        indicator_integral_pos hS_meas hμ_S (fun z ↦ mul_pos (hp.pos hθ z) (hβ z)) (hpβ θ hθ)
    have hcf_pos : 0 < cf := div_pos hI_pos hIβθ_pos
    have hcf_lt : cf < 1 := (div_lt_one hIβθ_pos).mpr (sub_pos.mp (by
      change 0 < (∫ z, p θ z * β z ∂μ) - ∫ z, (f z * p θ z) * β z ∂μ
      rw [← integral_sub (hpβ θ hθ) ((hClass θ hθ).1 hf_mem).2.1,
        (funext fun z ↦ by by_cases hz : z ∈ S_pos <;> simp [f, hz] :
          (fun z ↦ p θ z * β z - (f z * p θ z) * β z) = S_posᶜ.indicator (fun z ↦ p θ z * β z))]
      exact indicator_integral_pos hS_meas.compl hμ_Sc
        (fun z ↦ mul_pos (hp.pos hθ z) (hβ z)) (hpβ θ hθ)))
    let uθ : X → EuclideanSpace ℝ (Fin 1) := fun z ↦ (p θ z)⁻¹ • weightedIntegralL μ α β (p θ) z
    let V : X → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ yHess h z (uθ z) (steinDiff (weightedIntegralL μ α β) p θ f z)
    let hyy : X → ℝ := fun z ↦ ⟪yHess h z (uθ z) (EuclideanSpace.single (0 : Fin 1) 1),
      EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ
    have hyy_neg : ∀ z, hyy z < 0 := fun z ↦ hNegDef z (uθ z) (huY θ hθ z)
      (EuclideanSpace.single (0 : Fin 1) 1) (fun h0 ↦ by
        simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)
    let g : X → ℝ := fun x ↦ -p θ x * (hyy x * (α x * Iβ (p θ) / p θ x) ^ 2 * (f x - cf) * r x)
    have hg_eq : g = fun x ↦ p θStar x * ⟪V x, uθ x⟫_ℝ - Iβ (p θStar) * (V x 0 * α x) :=
      funext fun x ↦ by
        rw [show uθ x = EuclideanSpace.single (0 : Fin 1) (α x * Iβ (p θ) / p θ x) from by
          ext i; obtain rfl : i = 0 := Fin.eq_zero i
          simp [uθ, weightedIntegralL_apply, EuclideanSpace.single]; ring,
          EuclideanSpace.inner_single_right, conj_trivial,
          show V x 0 = -hyy x * (α x * Iβ (p θ) / p θ x) * (f x - cf) from by
            change (yHess h x (uθ x) (steinDiff (weightedIntegralL μ α β) p θ f x)) 0 = _
            rw [fin1_clm_apply (yHess h x (uθ x)) _,
              steinDiff_weightedIntegral μ α β p θ f (hp.pos hθ x).ne']
            simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
            change ((α x / p θ x) * ((∫ w, f w * p θ w * β w ∂μ) - f x * Iβ (p θ))) * hyy x = _
            rw [← div_mul_cancel₀ (∫ w, f w * p θ w * β w ∂μ) hIβθ_pos.ne']; ring]
        dsimp only [g, r]; field_simp [(hp.pos hθ x).ne', hIβθ_pos.ne']; ring
    refine hr_ne (((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g]
      have hfr : 0 ≤ (f x - cf) * r x := by
        by_cases hx : x ∈ S_pos
        · dsimp only [f]; rw [Set.indicator_of_mem hx _]
          exact mul_nonneg (by linarith) (hx : 0 < r x).le
        · dsimp only [f]; rw [Set.indicator_of_notMem hx _, zero_sub]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (not_lt.mp hx)
      calc 0 ≤ (-p θ x * hyy x) * (α x * Iβ (p θ) / p θ x) ^ 2 * ((f x - cf) * r x) :=
            mul_nonneg (mul_nonneg (by nlinarith [hp.pos hθ x, hyy_neg x]) (sq_nonneg _)) hfr
        _ = -p θ x * (hyy x * (α x * Iβ (p θ) / p θ x) ^ 2 * (f x - cf) * r x) := by ring)
      (hg_eq ▸ ((hClass θ hθ).2.2 f hf_mem θStar hθStar).sub
        (((hClass θ hθ).1 hf_mem).2.2.1.const_mul (Iβ (p θStar))))).mp (by
      have hExp := hZero f hf_mem
      have hL : (fun x ↦ p θStar x * weightedIntegralLStar μ α β V x) =
          fun x ↦ (p θStar x * β x) * (∫ z, V z 0 * α z ∂μ) :=
        funext fun x ↦ by simp only [weightedIntegralLStar_def]; ring
      rw [densityExpect_def, show (fun x ↦ p θStar x * steinOp (weightedIntegralL μ α β)
          (weightedIntegralLStar μ α β) h p θ f x) =
          fun x ↦ p θStar x * weightedIntegralLStar μ α β V x - p θStar x * ⟪V x, uθ x⟫_ℝ from
          funext fun x ↦ by simp only [steinOp_def, V, uθ]; ring,
        integral_sub (hL ▸ (hpβ θStar hθStar).mul_const _)
          ((hClass θ hθ).2.2 f hf_mem θStar hθStar),
        show (∫ x, p θStar x * weightedIntegralLStar μ α β V x ∂μ) =
          ∫ x, Iβ (p θStar) * (V x 0 * α x) ∂μ from by
          rw [hL, integral_mul_const, integral_const_mul, mul_comm],
        ← integral_sub (((hClass θ hθ).1 hf_mem).2.2.1.const_mul (Iβ (p θStar)))
          ((hClass θ hθ).2.2 f hf_mem θStar hθStar),
        show (fun x ↦ Iβ (p θStar) * (V x 0 * α x) - p θStar x * ⟪V x, uθ x⟫_ℝ) = fun x ↦ -g x
          from by rw [hg_eq]; ext x; ring, integral_neg, neg_eq_zero] at hExp
      exact hExp)).mono fun x (hx : g x = 0) ↦ ?_)
    dsimp only [g] at hx
    rw [show -p θ x * (hyy x * (α x * Iβ (p θ) / p θ x) ^ 2 * (f x - cf) * r x) =
        ((-p θ x * hyy x) * (α x * Iβ (p θ) / p θ x) ^ 2) * ((f x - cf) * r x) by ring] at hx
    have hfr0 := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (hp.pos hθ x).ne') (hyy_neg x).ne)
      (pow_ne_zero 2 (div_ne_zero (mul_pos (hα x) hIβθ_pos).ne' (hp.pos hθ x).ne')))
    by_cases hxs : x ∈ S_pos
    · dsimp only [f] at hfr0; rw [Set.indicator_of_mem hxs _] at hfr0
      exact (mul_eq_zero.mp hfr0).resolve_left (by linarith)
    · dsimp only [f] at hfr0; rw [Set.indicator_of_notMem hxs _, zero_sub] at hfr0
      exact (mul_eq_zero.mp hfr0).resolve_left (by linarith)
  have hp_mul : p θStar =ᵐ[μ] fun x ↦ (Iβ (p θStar) / Iβ (p θ)) * p θ x :=
    hr_ae.mono fun x (hx : p θStar x / p θ x - Iβ (p θStar) / Iβ (p θ) = 0) ↦
      (div_eq_iff (hp.pos hθ x).ne').mp (sub_eq_zero.mp hx)
  exact ((hp.ae_eq_iff hθStar hθ).mp (hp_mul.mono fun x hx ↦ by
    simpa only [show Iβ (p θStar) / Iβ (p θ) = 1 from by
      have h1 := hp.integral_eq_one hθStar
      rw [integral_congr_ae hp_mul, integral_const_mul, hp.integral_eq_one hθ, mul_one] at h1
      exact h1, one_mul] using hx)).symm

/-- Scalar second derivative `h_{yy}(x, α(x) I_β[p_θ] / p_θ(x))` for a 1D weighted integral
operator. -/
def weightedIntegralHyy (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ) (α β : X → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) : ℝ :=
  ⟪yHess h x ((p θ x)⁻¹ • weightedIntegralL μ α β (p θ) x)
    (EuclideanSpace.single (0 : Fin 1) 1), EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ

theorem weightedIntegralHyy_def (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α β : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (x : X) :
    weightedIntegralHyy μ h α β p θ x =
      ⟪yHess h x ((p θ x)⁻¹ • weightedIntegralL μ α β (p θ) x)
        (EuclideanSpace.single (0 : Fin 1) 1), EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ := rfl

/-- Normalization constant `C_{θ, j}` in Proposition `\label{prp:SteinScoreWeightedIntegral}`. -/
def weightedIntegralScoreConst (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α β : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : ℝ :=
  (∫ z, (partialDeriv j (fun ϑ ↦ p ϑ z) θ / weightedIntegralHyy μ h α β p θ z) *
    (p θ z / (α z * ∫ w, p θ w * β w ∂μ)) ^ 2 * β z ∂μ) *
  (∫ z, (p θ z * β z / weightedIntegralHyy μ h α β p θ z) *
    (p θ z / (α z * ∫ w, p θ w * β w ∂μ)) ^ 2 * β z ∂μ)⁻¹

theorem weightedIntegralScoreConst_def (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α β : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    weightedIntegralScoreConst μ h α β p θ j =
      (∫ z, (partialDeriv j (fun ϑ ↦ p ϑ z) θ / weightedIntegralHyy μ h α β p θ z) *
        (p θ z / (α z * ∫ w, p θ w * β w ∂μ)) ^ 2 * β z ∂μ) *
      (∫ z, (p θ z * β z / weightedIntegralHyy μ h α β p θ z) *
        (p θ z / (α z * ∫ w, p θ w * β w ∂μ)) ^ 2 * β z ∂μ)⁻¹ := rfl

/-- Uncentered Stein score auxiliary function `\tilde{ψ}_{θ, j}` in Proposition
`\label{prp:SteinScoreWeightedIntegral}`. -/
def weightedIntegralPsiTilde (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ) (α β : X → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (x : X) : ℝ :=
  ((weightedIntegralScoreConst μ h α β p θ j * β x -
      partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) /
    weightedIntegralHyy μ h α β p θ x) * (p θ x / (α x * ∫ w, p θ w * β w ∂μ)) ^ 2

theorem weightedIntegralPsiTilde_def (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α β : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (x : X) :
    weightedIntegralPsiTilde μ h α β p θ j x =
      ((weightedIntegralScoreConst μ h α β p θ j * β x -
          partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) /
        weightedIntegralHyy μ h α β p θ x) * (p θ x / (α x * ∫ w, p θ w * β w ∂μ)) ^ 2 := rfl

/-- Closed-form Stein score function `ψ_{θ, j} = \tilde{ψ}_{θ, j} - E_θ[\tilde{ψ}_{θ, j}]`
for the weighted integral operator. -/
def weightedIntegralSteinScore (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α β : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (x : X) : ℝ :=
  weightedIntegralPsiTilde μ h α β p θ j x -
    densityExpect μ (p θ) (weightedIntegralPsiTilde μ h α β p θ j)

theorem weightedIntegralSteinScore_def (μ : Measure X) (h : X → EuclideanSpace ℝ (Fin 1) → ℝ)
    (α β : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (x : X) :
    weightedIntegralSteinScore μ h α β p θ j x =
      weightedIntegralPsiTilde μ h α β p θ j x -
        densityExpect μ (p θ) (weightedIntegralPsiTilde μ h α β p θ j) := rfl

/-- **Proposition.** Closed-form Stein score functions
for the weighted integral operator. -/
theorem weightedIntegral_isSteinScore {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {j : Fin d} {α β : X → ℝ}
    (hα : ∀ x, 0 < α x) (hβ : ∀ x, 0 < β x) (hpβ : Integrable (fun z ↦ p θ z * β z) μ)
    {h : X → EuclideanSpace ℝ (Fin 1) → ℝ} (hHyy : ∀ x, weightedIntegralHyy μ h α β p θ x < 0)
    (hp_diff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ)
    (hFisher_int : Integrable (fun z ↦ p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) μ)
    (hFisher_mean : densityExpect μ (p θ)
      (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) = 0) (hNum_int : Integrable (fun z ↦
      (partialDeriv j (fun ϑ ↦ p ϑ z) θ / weightedIntegralHyy μ h α β p θ z) *
        (p θ z / (α z * ∫ w, p θ w * β w ∂μ)) ^ 2 * β z) μ)
    (hDenom_int : Integrable (fun z ↦ (p θ z * β z / weightedIntegralHyy μ h α β p θ z) *
        (p θ z / (α z * ∫ w, p θ w * β w ∂μ)) ^ 2 * β z) μ)
    (hDom : weightedIntegralSteinScore μ h α β p θ j ∈
      domSteinOp μ p (weightedIntegralDomL μ β) (weightedIntegralL μ α β)
        (weightedIntegralDomLStar μ α) (weightedIntegralLStar μ α β) h θ) :
    IsSteinScore μ p (weightedIntegralDomL μ β) (weightedIntegralL μ α β)
      (weightedIntegralDomLStar μ α) (weightedIntegralLStar μ α β) h θ j
      (weightedIntegralSteinScore μ h α β p θ j) := by
  let Iβp : ℝ := ∫ w, p θ w * β w ∂μ
  let hyy : X → ℝ := weightedIntegralHyy μ h α β p θ
  let C : ℝ := weightedIntegralScoreConst μ h α β p θ j
  let ψTilde : X → ℝ := weightedIntegralPsiTilde μ h α β p θ j
  let mψ : ℝ := densityExpect μ (p θ) ψTilde
  let ψ : X → ℝ := weightedIntegralSteinScore μ h α β p θ j
  have hIβp_pos : 0 < Iβp :=
    integral_mul_pos_of_pos hp hθ (fun z ↦ mul_pos (hp.pos hθ z) (hβ z)) hpβ
  have hψTilde_mul_eq : (fun z ↦ ψTilde z * p θ z * β z) =
      fun z ↦ C * ((p θ z * β z / hyy z) * (p θ z / (α z * Iβp)) ^ 2 * β z) -
        ((partialDeriv j (fun ϑ ↦ p ϑ z) θ / hyy z) * (p θ z / (α z * Iβp)) ^ 2 * β z) :=
    funext fun z ↦ by
      have hpz := (hp.pos hθ z).ne'
      dsimp only [ψTilde, weightedIntegralPsiTilde]
      rw [show (∫ w, p θ w * β w ∂μ) = Iβp from rfl,
        show weightedIntegralScoreConst μ h α β p θ j = C from rfl,
        show weightedIntegralHyy μ h α β p θ z = hyy z from rfl,
        ← partialDeriv_mul_log j hpz (hp_diff z)]
      field_simp [hpz, (hα z).ne', (hHyy z).ne, hIβp_pos.ne']
  have hIβ_ψ : (∫ z, ψ z * p θ z * β z ∂μ) = -mψ * Iβp := by
    have hDenom_neg : (∫ z, (p θ z * β z / hyy z) * (p θ z / (α z * Iβp)) ^ 2 * β z ∂μ) < 0 :=
      integral_mul_neg_of_neg hp hθ (fun z ↦ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (div_neg_of_pos_of_neg (mul_pos (hp.pos hθ z) (hβ z)) (hHyy z))
        (sq_pos_of_pos (div_pos (hp.pos hθ z) (mul_pos (hα z) hIβp_pos)))) (hβ z)) hDenom_int
    rw [show (fun z ↦ ψ z * p θ z * β z) = fun z ↦ ψTilde z * p θ z * β z - mψ * (p θ z * β z)
      from funext fun z ↦ by simp only [ψ, weightedIntegralSteinScore]; ring,
      integral_sub (hψTilde_mul_eq ▸ (hDenom_int.const_mul C).sub hNum_int) (hpβ.const_mul mψ),
      show (∫ z, ψTilde z * p θ z * β z ∂μ) = 0 from by
        rw [hψTilde_mul_eq, integral_sub (hDenom_int.const_mul C) hNum_int, integral_const_mul]
        exact sub_eq_zero.mpr (inv_mul_cancel_right₀ hDenom_neg.ne _), integral_const_mul]; ring
  refine ⟨hDom, Eventually.of_forall fun x ↦ ?_, ?_⟩
  · let uθ : X → EuclideanSpace ℝ (Fin 1) := fun z ↦ (p θ z)⁻¹ • weightedIntegralL μ α β (p θ) z
    let V : X → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ yHess h z (uθ z) (steinDiff (weightedIntegralL μ α β) p θ ψ z)
    have hV : ∀ z, V z = EuclideanSpace.single (0 : Fin 1)
        (-(C * β z - partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) *
          (p θ z / (α z * Iβp))) := fun z ↦ by
      change yHess h z (uθ z) (steinDiff (weightedIntegralL μ α β) p θ ψ z) = _
      rw [fin1_clm_apply (yHess h z (uθ z)) _,
        steinDiff_weightedIntegral μ α β p θ ψ (hp.pos hθ z).ne', hIβ_ψ]
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]; congr 1
      change (((α z / p θ z) * (-mψ * Iβp - (ψTilde z - mψ) * Iβp)) * hyy z) = _
      have hhyy_ne : hyy z ≠ 0 := (hHyy z).ne
      dsimp only [ψTilde, weightedIntegralPsiTilde]
      rw [show (∫ w, p θ w * β w ∂μ) = Iβp from rfl,
        show weightedIntegralScoreConst μ h α β p θ j = C from rfl,
        show weightedIntegralHyy μ h α β p θ z = hyy z from rfl]
      field_simp [(hp.pos hθ z).ne', (hα z).ne', hhyy_ne, hIβp_pos.ne']; ring
    rw [steinOp_def]; change weightedIntegralLStar μ α β V x - ⟪V x, uθ x⟫_ℝ = _
    rw [show weightedIntegralLStar μ α β V x = -C * β x from by
      rw [weightedIntegralLStar_def, show (fun z ↦ V z 0 * α z) =
        fun z ↦ Iβp⁻¹ * (p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ -
          C * (p θ z * β z)) from funext fun z ↦ by
            rw [hV z]; simp [EuclideanSpace.single]; field_simp [(hα z).ne', hIβp_pos.ne'],
        integral_const_mul, integral_sub hFisher_int (hpβ.const_mul C), integral_const_mul]
      change β x * (Iβp⁻¹ * (densityExpect μ (p θ)
        (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) - C * Iβp)) = -C * β x
      rw [hFisher_mean, zero_sub]; field_simp [hIβp_pos.ne'],
      hV x, show uθ x = EuclideanSpace.single (0 : Fin 1) (α x * Iβp / p θ x) from by
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        simp [uθ, weightedIntegralL_apply, EuclideanSpace.single]; ring,
      EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]; field_simp [(hp.pos hθ x).ne', (hα x).ne', hIβp_pos.ne']; ring
  · have hp_int := integrable_of_integral_eq_one (hp.integral_eq_one hθ)
    rw [densityExpect_def, show (fun x ↦ p θ x * ψ x) = fun x ↦ p θ x * ψTilde x - mψ * p θ x from
        funext fun x ↦ by simp only [ψ, weightedIntegralSteinScore]; ring,
      integral_sub ((funext fun x ↦ by simp only [ψ, weightedIntegralSteinScore]; ring :
        (fun x ↦ p θ x * ψTilde x) = fun x ↦ p θ x * ψ x + mψ * p θ x) ▸
        (integrable_mul_of_memLp_modelMeasure (hp.measurable hθ) (hp.pos hθ)
          (isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ)
          hDom.1).add (hp_int.const_mul mψ)) (hp_int.const_mul mψ),
      integral_const_mul, hp.integral_eq_one hθ, mul_one, ← densityExpect_def, sub_self]

end WeightedIntegralOperator

end Papers.arxiv_2610_29510

end
