module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon, "Relative
   Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems",
   arXiv:2607.16977, https://arxiv.org/abs/2607.16977. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_16977.FokkerPlanckRate
public import Papers.arxiv_2607_16977.GaussianEntropyWitness
public import Papers.arxiv_2607_16977.VariationalBound

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Relative Entropy Growth Bounds and Gaussian Hessian Rates

This module completes the formalization of Section IV (`KLD_upper_bound.tex`) of Trevor N. Wolf
and Jay W. McMahon, *Relative Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in
Nonlinear Systems* (`arXiv:2607.16977`), under standard Lean axioms, and re-exports the
Fokker–Planck growth rate core (`Papers.arxiv_2607_16977.FokkerPlanckRate`) and Gaussian PDE
witness (`Papers.arxiv_2607_16977.GaussianEntropyWitness`).

## Main declarations

* Donsker–Varadhan and Hoeffding discrepancy bounds: `driftDiscrepancy`,
  `integral_sub_integral_le_inv_mul_log_mgf_add_klDiv`,
  `integral_exp_mul_sub_integral_le_hoeffding`, `integral_sub_integral_le_hoeffding_klDiv`,
  `hoeffdingRateObjective`, `optimalHoeffdingLambda`, `hoeffdingRateObjective_optimal`,
  `isMinOn_hoeffdingRateObjective`, `strictMinOn_hoeffdingRateObjective`,
  `integral_sub_integral_le_sqrt_klDiv`, and `deriv_klDiv_fokkerPlanck_le_hoeffding`.
* Gaussian reference fourth-moment trace identity and Hessian rate bounds (Section IV-A):
  `integral_quadForm_sub_mul_quadForm_sub_multivariateGaussian`,
  `integral_quadForm_mul_quadForm_multivariateGaussian_zero`,
  `integral_quadForm_sq_sub_multivariateGaussian`, `hessianMatrix`, `isSymm_hessianMatrix`,
  `quadraticHessianApprox`, `isBigO_sub_affine_sub_quadraticHessianApprox`,
  `driftDiscrepancy_spherical_quadraticHessianApprox`,
  `integral_driftDiscrepancy_spherical_multivariateGaussian`, `gaussianHessianKLDRate`,
  `half_add_heuristic_upper_eq_gaussianHessianKLDRate`, `gaussianHessianKLDRate_nonneg`,
  `gaussianHessianKLDRate_pos`, and `unbounded_quadForm_sq_of_isSymm_ne_zero`.

## Source correspondence

* Section IV (`KLD_upper_bound.tex`): Donsker–Varadhan plus Hoeffding expectation discrepancy
  bound, optimal `λ*`, and tightest relative entropy rate upper bound.
* Section IV-A (`KLD_upper_bound.tex`): quadratic Hessian remainder, Gaussian quadratic-form trace
  moment identity, spherical-noise rate expectation, heuristic upper bound, and positivity /
  unboundedness properties.

## Formalization Notes

* Section IV (`KLD_upper_bound.tex`, line 143): the displayed LHS
  writes `(\boldsymbol{\xi}^\top B \boldsymbol{\xi})` instead of
  `(\boldsymbol{\xi}^\top T \boldsymbol{\xi})`; the formalized statement uses `T` matching the
  hypothesis and RHS.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Asymptotics
open scoped ENNReal NNReal InnerProductSpace MatrixOrder ContDiff Matrix

namespace Papers.arxiv_2607_16977

section HoeffdingDiscrepancy

variable {ι : Type*}

/-- Drift discrepancy $g(x) = \|D^{-1/2}(\phi(x) - \hat{f}(x))\|_2^2$ appearing in the
Fokker–Planck relative entropy growth rate bound. -/
noncomputable def driftDiscrepancy [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (φ fHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ x - fHat x)‖ ^ 2

/-- Function-level definitional equation for `driftDiscrepancy`. -/
lemma driftDiscrepancy_def [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (φ fHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    driftDiscrepancy D φ fHat =
      fun x ↦ ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ x - fHat x)‖ ^ 2 := rfl

/-- Pointwise evaluation of `driftDiscrepancy`. -/
@[simp, grind =]
lemma driftDiscrepancy_apply [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (φ fHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    driftDiscrepancy D φ fHat x = ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ x - fHat x)‖ ^ 2 := rfl

/-- Donsker–Varadhan expectation discrepancy bound for any $\lambda > 0$:
$\mathbb{E}_P[g] - \mathbb{E}_Q[g] \le \frac{1}{\lambda}(\ln \mathbb{E}_Q[e^{\lambda(g -
\mathbb{E}_Q[g])}] + R(P \| Q))$. -/
theorem integral_sub_integral_le_inv_mul_log_mgf_add_klDiv {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hgP : Integrable g P)
    (heQ : Integrable (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂Q))) Q)
    (hkl : InformationTheory.klDiv P Q ≠ ⊤) :
    ∫ x, g x ∂P - ∫ x, g x ∂Q ≤
      (1 / lam) *
        (Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂Q)) ∂Q) +
          (InformationTheory.klDiv P Q).toReal) := by
  have hfP : Integrable (fun x ↦ lam * (g x - ∫ y, g y ∂Q)) P :=
    (hgP.sub (integrable_const _)).const_mul lam
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := P) (ν := Q) hfP heQ
  rw [ENNReal.ofReal_le_iff_le_toReal hkl] at hdv
  have hmean : ∫ x, lam * (g x - ∫ y, g y ∂Q) ∂P = lam * (∫ x, g x ∂P - ∫ y, g y ∂Q) := by
    rw [integral_const_mul, integral_sub hgP (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  rw [hmean] at hdv
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hlam]
  linarith

/-- Hoeffding's lemma on the centered exponential moment of a random variable valued almost surely
in $[g_{\min}, g_{\max}]$. -/
theorem integral_exp_mul_sub_integral_le_hoeffding {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {g : α → ℝ} {gMin gMax : ℝ} (hle : gMin ≤ gMax)
    (hg_meas : AEMeasurable g Q) (hg_bnd : ∀ᵐ x ∂Q, g x ∈ Set.Icc gMin gMax) (lam : ℝ) :
    ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂Q)) ∂Q ≤
      Real.exp (lam ^ 2 * (gMax - gMin) ^ 2 / 8) := by
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hg_meas hg_bnd
  have hmgf := hsubG.mgf_le lam
  unfold ProbabilityTheory.mgf at hmgf
  have hnn : (‖gMax - gMin‖₊ : ℝ) = gMax - gMin := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
  refine hmgf.trans_eq ?_
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnn]
  ring

/-- Combined Donsker–Varadhan and Hoeffding discrepancy bound for any $\lambda > 0$:
$\mathbb{E}_P[g] - \mathbb{E}_Q[g] \le \frac{1}{8}\lambda(\overline{g} - \underline{g})^2 +
\frac{1}{\lambda} R(P \| Q)$. -/
theorem integral_sub_integral_le_hoeffding_klDiv {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} {gMin gMax lam : ℝ} (hle : gMin ≤ gMax) (hlam : 0 < lam)
    (hgP : Integrable g P) (hgQ : AEMeasurable g Q)
    (hg_bnd : ∀ᵐ x ∂Q, g x ∈ Set.Icc gMin gMax)
    (hkl : InformationTheory.klDiv P Q ≠ ⊤) :
    ∫ x, g x ∂P - ∫ x, g x ∂Q ≤
      (1 / 8 : ℝ) * lam * (gMax - gMin) ^ 2 +
        (1 / lam) * (InformationTheory.klDiv P Q).toReal := by
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hgQ hg_bnd
  have heQ : Integrable (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂Q))) Q :=
    hsubG.integrable_exp_mul lam
  have hdv := integral_sub_integral_le_inv_mul_log_mgf_add_klDiv hlam hgP heQ hkl
  have hhoeff := integral_exp_mul_sub_integral_le_hoeffding hle hgQ hg_bnd lam
  have hpos_int : 0 < ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂Q)) ∂Q :=
    integral_exp_pos heQ
  have hlog_le : Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂Q)) ∂Q) ≤
      lam ^ 2 * (gMax - gMin) ^ 2 / 8 := by
    calc Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂Q)) ∂Q)
        ≤ Real.log (Real.exp (lam ^ 2 * (gMax - gMin) ^ 2 / 8)) :=
          Real.log_le_log hpos_int hhoeff
      _ = lam ^ 2 * (gMax - gMin) ^ 2 / 8 := Real.log_exp _
  have hmul : (1 / lam) *
      (Real.log (∫ x, Real.exp (lam * (g x - ∫ y, g y ∂Q)) ∂Q) +
        (InformationTheory.klDiv P Q).toReal) ≤
      (1 / lam) * (lam ^ 2 * (gMax - gMin) ^ 2 / 8 + (InformationTheory.klDiv P Q).toReal) :=
    mul_le_mul_of_nonneg_left (add_le_add hlog_le le_rfl) (by positivity)
  refine hdv.trans (hmul.trans_eq ?_)
  field_simp [hlam.ne']

/-- Hoeffding discrepancy objective $\lambda \mapsto \frac{1}{8}\lambda \Delta g^2 +
\frac{1}{\lambda} R$ as a function of the scalar parameter $\lambda$. -/
noncomputable def hoeffdingRateObjective (Δg R lam : ℝ) : ℝ :=
  (1 / 8 : ℝ) * lam * Δg ^ 2 + (1 / lam) * R

/-- Function-level definitional equation for `hoeffdingRateObjective`. -/
lemma hoeffdingRateObjective_def (Δg R : ℝ) :
    hoeffdingRateObjective Δg R = fun lam ↦ (1 / 8 : ℝ) * lam * Δg ^ 2 + (1 / lam) * R := rfl

/-- Pointwise evaluation of `hoeffdingRateObjective`. -/
@[simp, grind =]
lemma hoeffdingRateObjective_apply (Δg R lam : ℝ) :
    hoeffdingRateObjective Δg R lam = (1 / 8 : ℝ) * lam * Δg ^ 2 + (1 / lam) * R := rfl

/-- Optimal Lagrange multiplier $\lambda^* = \sqrt{8 R / \Delta g^2}$ minimizing
`hoeffdingRateObjective Δg R` over $\lambda > 0$. -/
noncomputable def optimalHoeffdingLambda (Δg R : ℝ) : ℝ :=
  Real.sqrt (8 * R / Δg ^ 2)

/-- Function-level definitional equation for `optimalHoeffdingLambda`. -/
lemma optimalHoeffdingLambda_def (Δg : ℝ) :
    optimalHoeffdingLambda Δg = fun R ↦ Real.sqrt (8 * R / Δg ^ 2) := rfl

/-- Pointwise evaluation of `optimalHoeffdingLambda`. -/
@[simp, grind =]
lemma optimalHoeffdingLambda_apply (Δg R : ℝ) :
    optimalHoeffdingLambda Δg R = Real.sqrt (8 * R / Δg ^ 2) := rfl

/-- Positivity of `optimalHoeffdingLambda Δg R` when $\Delta g > 0$ and $R > 0$. -/
theorem optimalHoeffdingLambda_pos {Δg R : ℝ} (hΔ : 0 < Δg) (hR : 0 < R) :
    0 < optimalHoeffdingLambda Δg R := by
  rw [optimalHoeffdingLambda_apply]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_pos hΔ))

/-- Exact square-completion identity for `hoeffdingRateObjective` around $\frac{\Delta g}{\sqrt{2}}
\sqrt{R}$ for any $\lambda > 0$, $\Delta g \in \mathbb{R}$, $R \ge 0$. -/
theorem hoeffdingRateObjective_sub_optimal {Δg R lam : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam) :
    hoeffdingRateObjective Δg R lam - (Δg / Real.sqrt 2) * Real.sqrt R =
      (lam * Δg - Real.sqrt (8 * R)) ^ 2 / (8 * lam) := by
  have hsqrt8 : Real.sqrt (8 * R) = 2 * Real.sqrt 2 * Real.sqrt R := by
    have h8 : 8 * R = (2 ^ 2 * 2) * R := by ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsqrt_sq : Real.sqrt (8 * R) ^ 2 = 8 * R := Real.sq_sqrt (by linarith)
  rw [hoeffdingRateObjective_apply]
  have hcross : 2 * lam * Δg * Real.sqrt (8 * R) / (8 * lam) =
      (Δg / Real.sqrt 2) * Real.sqrt R := by
    rw [hsqrt8]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hlam.ne', hs2]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  calc (1 / 8 : ℝ) * lam * Δg ^ 2 + (1 / lam) * R - (Δg / Real.sqrt 2) * Real.sqrt R
      = (1 / 8 : ℝ) * lam * Δg ^ 2 + (1 / lam) * R -
          2 * lam * Δg * Real.sqrt (8 * R) / (8 * lam) := by rw [hcross]
    _ = ((lam * Δg) ^ 2 - 2 * lam * Δg * Real.sqrt (8 * R) + 8 * R) / (8 * lam) := by
        field_simp [hlam.ne']; ring
    _ = ((lam * Δg) ^ 2 - 2 * lam * Δg * Real.sqrt (8 * R) + Real.sqrt (8 * R) ^ 2) /
          (8 * lam) := by rw [hsqrt_sq]
    _ = (lam * Δg - Real.sqrt (8 * R)) ^ 2 / (8 * lam) := by ring

/-- Exact optimal value of `hoeffdingRateObjective` at `optimalHoeffdingLambda Δg R`. -/
theorem hoeffdingRateObjective_optimal {Δg R : ℝ} (hΔ : 0 < Δg) (hR : 0 < R) :
    hoeffdingRateObjective Δg R (optimalHoeffdingLambda Δg R) =
      (Δg / Real.sqrt 2) * Real.sqrt R := by
  have hlam := optimalHoeffdingLambda_pos hΔ hR
  have hdiff := hoeffdingRateObjective_sub_optimal (Δg := Δg) hR.le hlam
  have hzero : optimalHoeffdingLambda Δg R * Δg - Real.sqrt (8 * R) = 0 := by
    rw [optimalHoeffdingLambda_apply, Real.sqrt_div (by positivity),
      Real.sqrt_sq hΔ.le, div_mul_cancel₀ _ hΔ.ne', sub_self]
  rw [hzero, zero_pow two_ne_zero, zero_div, sub_eq_zero] at hdiff
  exact hdiff

/-- `optimalHoeffdingLambda Δg R` minimizes `hoeffdingRateObjective Δg R` on $(0, \infty)$. -/
theorem isMinOn_hoeffdingRateObjective {Δg R : ℝ} (hΔ : 0 < Δg) (hR : 0 < R) :
    IsMinOn (hoeffdingRateObjective Δg R) (Set.Ioi 0) (optimalHoeffdingLambda Δg R) := by
  intro lam hlam
  change hoeffdingRateObjective Δg R (optimalHoeffdingLambda Δg R) ≤
    hoeffdingRateObjective Δg R lam
  have hlam' : 0 < lam := Set.mem_Ioi.mp hlam
  rw [hoeffdingRateObjective_optimal hΔ hR, ← sub_nonneg,
    hoeffdingRateObjective_sub_optimal (Δg := Δg) hR.le hlam']
  positivity

/-- Unique strict global optimality of `optimalHoeffdingLambda Δg R` on $(0, \infty)$ when
$\Delta g > 0$ and $R > 0$. -/
theorem strictMinOn_hoeffdingRateObjective {Δg R : ℝ} (hΔ : 0 < Δg) (hR : 0 < R) :
    ∀ lam ∈ Set.Ioi (0 : ℝ), lam ≠ optimalHoeffdingLambda Δg R →
      hoeffdingRateObjective Δg R (optimalHoeffdingLambda Δg R) <
        hoeffdingRateObjective Δg R lam := by
  intro lam hlam hne
  rw [hoeffdingRateObjective_optimal hΔ hR, ← sub_pos,
    hoeffdingRateObjective_sub_optimal (Δg := Δg) hR.le hlam]
  refine div_pos (sq_pos_of_ne_zero ?_) (by linarith [Set.mem_Ioi.mp hlam])
  intro h0
  apply hne
  have hmul : lam * Δg = Real.sqrt (8 * R) := sub_eq_zero.mp h0
  rw [optimalHoeffdingLambda_apply, Real.sqrt_div (by positivity), Real.sqrt_sq hΔ.le,
    eq_div_iff hΔ.ne']
  exact hmul

/-- Optimized Donsker–Varadhan + Hoeffding discrepancy bound:
$\mathbb{E}_P[g] - \mathbb{E}_Q[g] \le \frac{\overline{g} - \underline{g}}{\sqrt{2}}
\sqrt{R(P \| Q)}$, valid for all $\underline{g} \le \overline{g}$ and finite `klDiv P Q`. -/
theorem integral_sub_integral_le_sqrt_klDiv {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} {gMin gMax : ℝ} (hle : gMin ≤ gMax)
    (hgP : Integrable g P) (hgQ : AEMeasurable g Q)
    (hg_bnd : ∀ᵐ x ∂Q, g x ∈ Set.Icc gMin gMax)
    (hkl : InformationTheory.klDiv P Q ≠ ⊤) :
    ∫ x, g x ∂P - ∫ x, g x ∂Q ≤
      ((gMax - gMin) / Real.sqrt 2) * Real.sqrt (InformationTheory.klDiv P Q).toReal := by
  by_cases hkl0 : (InformationTheory.klDiv P Q).toReal = 0
  · rw [ENNReal.toReal_eq_zero_iff] at hkl0
    have hkl_zero : InformationTheory.klDiv P Q = 0 := hkl0.elim id (fun htop ↦ absurd htop hkl)
    have hPQ : P = Q := InformationTheory.klDiv_eq_zero_iff.mp hkl_zero
    subst hPQ
    simp [sub_self]
  · have hR_pos : 0 < (InformationTheory.klDiv P Q).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hkl0)
    rcases eq_or_lt_of_le (sub_nonneg.mpr hle) with hgap | hgap
    · have hgap0 : gMax - gMin = 0 := hgap.symm
      rw [hgap0, zero_div, zero_mul]
      have hseq : ∀ n : ℕ,
          ∫ x, g x ∂P - ∫ x, g x ∂Q ≤
            (InformationTheory.klDiv P Q).toReal / (n + 1 : ℝ) := fun n ↦ by
        have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hb := integral_sub_integral_le_hoeffding_klDiv hle hn hgP hgQ hg_bnd hkl
        rw [hgap0] at hb
        simpa [one_div, div_eq_inv_mul, mul_comm] using hb
      have htend : Tendsto (fun n : ℕ ↦ (InformationTheory.klDiv P Q).toReal / (n + 1 : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (by simpa [Nat.cast_add, Nat.cast_one] using
            (Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop)
      exact ge_of_tendsto htend (Eventually.of_forall hseq)
    · have hlam_pos := optimalHoeffdingLambda_pos hgap hR_pos
      have hb := integral_sub_integral_le_hoeffding_klDiv hle hlam_pos hgP hgQ hg_bnd hkl
      refine hb.trans_eq ?_
      change hoeffdingRateObjective (gMax - gMin) (InformationTheory.klDiv P Q).toReal
        (optimalHoeffdingLambda (gMax - gMin) (InformationTheory.klDiv P Q).toReal) = _
      exact hoeffdingRateObjective_optimal hgap hR_pos

/-- **Tightest Fokker–Planck relative entropy growth rate bound** combining
`deriv_klDiv_fokkerPlanck_le` with the optimized Donsker–Varadhan and Hoeffding discrepancy bound
under $\pi_t$ and $\hat{\pi}_t$:
$\frac{d}{dt} R(\pi_t \| \hat{\pi}_t) \le \frac{1}{2}\left(\mathbb{E}_{\hat{\pi}_t}[g_t] +
\frac{\overline{g}_t - \underline{g}_t}{\sqrt{2}} \sqrt{R(\pi_t \| \hat{\pi}_t)}\right)$. -/
theorem deriv_klDiv_fokkerPlanck_le_hoeffding [Fintype ι] [DecidableEq ι]
    {π πHat : ℝ → EuclideanSpace ℝ ι → ℝ}
    {φ fHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : Matrix ι ι ℝ} {t gMin gMax : ℝ}
    (h : FokkerPlanckEntropySetup ι π πHat φ fHat D t)
    (hle : gMin ≤ gMax)
    (hg_bnd : ∀ᵐ x ∂(densityMeasure (πHat t)),
      driftDiscrepancy D (φ t) (fHat t) x ∈ Set.Icc gMin gMax) :
    deriv (fun s ↦ (InformationTheory.klDiv (densityMeasure (π s))
        (densityMeasure (πHat s))).toReal) t ≤
      (1 / 2 : ℝ) *
        ((∫ x, driftDiscrepancy D (φ t) (fHat t) x ∂(densityMeasure (πHat t))) +
          ((gMax - gMin) / Real.sqrt 2) *
            Real.sqrt (InformationTheory.klDiv (densityMeasure (π t))
              (densityMeasure (πHat t))).toReal) := by
  have ht_nhd : t ∈ h.nhd := mem_of_mem_nhds h.nhd_mem
  have hpi_meas : Measurable (π t) := (h.pi_continuous t ht_nhd).measurable
  have hpiHat_meas : Measurable (πHat t) := (h.piHat_continuous t ht_nhd).measurable
  have : IsProbabilityMeasure (densityMeasure (π t)) :=
    isProbabilityMeasure_densityMeasure hpi_meas.aemeasurable
      (fun x ↦ (h.pi_pos t ht_nhd x).le) (h.pi_mass t ht_nhd)
  have : IsProbabilityMeasure (densityMeasure (πHat t)) :=
    isProbabilityMeasure_densityMeasure hpiHat_meas.aemeasurable
      (fun x ↦ (h.piHat_pos t ht_nhd x).le) (h.piHat_mass t ht_nhd)
  have hkl_fin : InformationTheory.klDiv (densityMeasure (π t)) (densityMeasure (πHat t)) ≠ ⊤ := by
    rw [klDiv_densityMeasure_eq hpi_meas hpiHat_meas (h.pi_pos t ht_nhd) (h.piHat_pos t ht_nhd)
      (h.pi_mass t ht_nhd) (h.piHat_mass t ht_nhd) (h.kl_integrable t ht_nhd)]
    exact ENNReal.ofReal_ne_top
  have hg_int_pi : Integrable (driftDiscrepancy D (φ t) (fHat t)) (densityMeasure (π t)) := by
    rw [densityMeasure_def, integrable_withDensity_iff hpi_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine h.discrepancy_integrable.congr (ae_of_all _ fun x ↦ ?_)
    simp only [driftDiscrepancy_apply, ENNReal.toReal_ofReal (h.pi_pos t ht_nhd x).le]
    ring
  have hg_meas_piHat : AEStronglyMeasurable (driftDiscrepancy D (φ t) (fHat t))
      (densityMeasure (πHat t)) := by
    have hphi : Continuous (φ t) := h.phi_diff_space.continuous
    have hfHat : Continuous (fHat t) := h.fHat_diff_space.continuous
    have hlin : Continuous (CFC.sqrt D)⁻¹.toEuclideanLin :=
      (CFC.sqrt D)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
    have hcont : Continuous (driftDiscrepancy D (φ t) (fHat t)) := by
      unfold driftDiscrepancy
      exact (hlin.comp (hphi.sub hfHat)).norm.pow 2
    exact hcont.measurable.aestronglyMeasurable
  have hfp := deriv_klDiv_fokkerPlanck_le h
  have hdisc := integral_sub_integral_le_sqrt_klDiv hle hg_int_pi hg_meas_piHat.aemeasurable
    hg_bnd hkl_fin
  have hsub : ∫ x, ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ t x - fHat t x)‖ ^ 2
      ∂(densityMeasure (π t)) =
      ∫ x, driftDiscrepancy D (φ t) (fHat t) x ∂(densityMeasure (π t)) := rfl
  rw [hsub] at hfp
  linarith

end HoeffdingDiscrepancy

section GaussianHessianRate

variable {ι : Type*}

private lemma inner_toEuclideanLin_eq_sum [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    ⟪y, M.toEuclideanLin y⟫_ℝ = ∑ i : ι, ∑ j : ι, M i j * (y i * y j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : (M.toEuclideanLin y) i = ∑ j : ι, M i j * y j := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Gaussian quartic mixed moment trace identity**: for a symmetric matrix
$S \in \mathbb{R}^{n\times n}$, any matrix $T \in \mathbb{R}^{n\times n}$ (in particular symmetric
$T$), and $\xi \sim \mathcal{N}(0, P)$ (more generally, $\xi = x - \mu$ with
$x \sim \mathcal{N}(\mu, P)$) for any positive-semidefinite covariance matrix $P$,
$\mathbb{E}[(\xi^\top S \xi)(\xi^\top T \xi)] = \mathrm{tr}(SP)\,\mathrm{tr}(TP) +
2\,\mathrm{tr}(SPTP)$. -/
theorem integral_quadForm_sub_mul_quadForm_sub_multivariateGaussian [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {P S T : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hS : S.IsSymm) :
    ∫ x, ⟪x - μ, S.toEuclideanLin (x - μ)⟫_ℝ * ⟪x - μ, T.toEuclideanLin (x - μ)⟫_ℝ
        ∂(multivariateGaussian μ P) =
      (S * P).trace * (T * P).trace + 2 * (S * P * T * P).trace := by
  have hPsymm : P.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hexpand : ∀ x : EuclideanSpace ℝ ι,
      ⟪x - μ, S.toEuclideanLin (x - μ)⟫_ℝ * ⟪x - μ, T.toEuclideanLin (x - μ)⟫_ℝ =
        ∑ p : ι × ι × ι × ι,
          S p.1 p.2.1 * T p.2.2.1 p.2.2.2 *
            ((x p.1 - μ p.1) * (x p.2.1 - μ p.2.1) *
              (x p.2.2.1 - μ p.2.2.1) * (x p.2.2.2 - μ p.2.2.2)) := fun x ↦ by
    rw [inner_toEuclideanLin_eq_sum S (x - μ), inner_toEuclideanLin_eq_sum T (x - μ)]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    simp_rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        simp only [PiLp.sub_apply]; ring
  have hint_prod : ∀ p : ι × ι × ι × ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        S p.1 p.2.1 * T p.2.2.1 p.2.2.2 *
          ((x p.1 - μ p.1) * (x p.2.1 - μ p.2.1) *
            (x p.2.2.1 - μ p.2.2.1) * (x p.2.2.2 - μ p.2.2.2)))
        (multivariateGaussian μ P) := fun p ↦ by
    have h4 := ProbabilityTheory.IsGaussian.integrable_prod_clm (multivariateGaussian μ P)
      (Finset.univ : Finset (Fin 4))
      (fun q ↦ match q with
        | 0 => EuclideanSpace.proj p.1
        | 1 => EuclideanSpace.proj p.2.1
        | 2 => EuclideanSpace.proj p.2.2.1
        | 3 => EuclideanSpace.proj p.2.2.2)
      (fun q ↦ match q with
        | 0 => -μ p.1
        | 1 => -μ p.2.1
        | 2 => -μ p.2.2.1
        | 3 => -μ p.2.2.2)
    refine (h4.const_mul (S p.1 p.2.1 * T p.2.2.1 p.2.2.2)).congr (ae_of_all _ fun x ↦ ?_)
    simp [Fin.prod_univ_four, sub_eq_add_neg, mul_assoc]
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun p _ ↦ hint_prod p)]
  have hmom : ∀ p : ι × ι × ι × ι,
      ∫ x : EuclideanSpace ℝ ι,
        S p.1 p.2.1 * T p.2.2.1 p.2.2.2 *
          ((x p.1 - μ p.1) * (x p.2.1 - μ p.2.1) *
            (x p.2.2.1 - μ p.2.2.1) * (x p.2.2.2 - μ p.2.2.2))
        ∂(multivariateGaussian μ P) =
      S p.1 p.2.1 * T p.2.2.1 p.2.2.2 *
        (P p.1 p.2.1 * P p.2.2.1 p.2.2.2 +
          P p.1 p.2.2.1 * P p.2.1 p.2.2.2 +
          P p.1 p.2.2.2 * P p.2.1 p.2.2.1) := fun p ↦ by
    rw [integral_const_mul, TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian μ hP]
  simp_rw [hmom]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum_split : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      S i j * T k l * (P i j * P k l + P i k * P j l + P i l * P j k)) =
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * T k l * (P i j * P k l)) +
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * T k l * (P i k * P j l)) +
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * T k l * (P i l * P j k)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have ht1 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * T k l * (P i j * P k l)) =
      (S * P).trace * (T * P).trace := by
    have htr : ∀ A : Matrix ι ι ℝ, (A * P).trace = ∑ a : ι, ∑ b : ι, A a b * P a b := fun A ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hPsymm.apply b a]
    rw [htr S, htr T, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have htr4 : (S * P * T * P).trace =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * P j k * T k l * P l i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have ht2 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * T k l * (P i k * P j l)) =
      (S * P * T * P).trace := by
    rw [htr4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hS.apply i j, hPsymm.apply j l]
    ring
  have ht3 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, S i j * T k l * (P i l * P j k)) =
      (S * P * T * P).trace := by
    rw [htr4]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hPsymm.apply i l]
    ring
  rw [hsum_split, ht1, ht2, ht3]
  ring

/-- Centered Gaussian quartic trace moment identity for
$\boldsymbol{\xi} \sim \mathcal{N}(0, P)$. -/
theorem integral_quadForm_mul_quadForm_multivariateGaussian_zero [Fintype ι] [DecidableEq ι]
    {P S T : Matrix ι ι ℝ} (hP : P.PosSemidef) (hS : S.IsSymm) :
    ∫ x, ⟪x, S.toEuclideanLin x⟫_ℝ * ⟪x, T.toEuclideanLin x⟫_ℝ ∂(multivariateGaussian 0 P) =
      (S * P).trace * (T * P).trace + 2 * (S * P * T * P).trace := by
  simpa only [sub_zero] using
    integral_quadForm_sub_mul_quadForm_sub_multivariateGaussian (0 : EuclideanSpace ℝ ι) hP hS

/-- Squared Gaussian quadratic-form moment identity:
$\mathbb{E}[(\xi^\top S \xi)^2] = \mathrm{tr}(SP)^2 + 2\,\mathrm{tr}((SP)^2)$. -/
theorem integral_quadForm_sq_sub_multivariateGaussian [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {P S : Matrix ι ι ℝ} (hP : P.PosSemidef) (hS : S.IsSymm) :
    ∫ x, ⟪x - μ, S.toEuclideanLin (x - μ)⟫_ℝ ^ 2 ∂(multivariateGaussian μ P) =
      (S * P).trace ^ 2 + 2 * ((S * P) ^ 2).trace := by
  have h := integral_quadForm_sub_mul_quadForm_sub_multivariateGaussian μ hP hS (T := S)
  simp_rw [← sq] at h
  refine h.trans ?_
  rw [sq, sq, Matrix.mul_assoc]

/-- Coordinate Hessian matrix $H_{jk} = \partial^2_{x_j x_k} f(\mu)$ of a scalar function
$f : \mathbb{R}^\iota \to \mathbb{R}$. -/
noncomputable def hessianMatrix [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (μ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (fderiv ℝ f) μ (EuclideanSpace.single j 1)
    (EuclideanSpace.single k 1)

/-- Definitional equation for `hessianMatrix`. -/
lemma hessianMatrix_def [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (μ : EuclideanSpace ℝ ι) :
    hessianMatrix f μ = Matrix.of fun j k ↦
      fderiv ℝ (fderiv ℝ f) μ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := rfl

/-- Entry evaluation of `hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (μ : EuclideanSpace ℝ ι) (j k : ι) :
    hessianMatrix f μ j k =
      fderiv ℝ (fderiv ℝ f) μ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := rfl

/-- Symmetry of `hessianMatrix f μ` when `f` is $C^2$ at $\mu$. -/
theorem isSymm_hessianMatrix [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    {μ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f μ) : (hessianMatrix f μ).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Quadratic Taylor remainder $\frac{1}{2}[\delta x^\top H^1 \delta x, \dots, \delta x^\top H^n
\delta x]^\top$ where $H^i = \nabla^2_x f^i(\mu)$. -/
noncomputable def quadraticHessianApprox [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    (1 / 2 : ℝ) * ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ

/-- Function-level definitional equation for `quadraticHessianApprox`. -/
lemma quadraticHessianApprox_def [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι) :
    quadraticHessianApprox f μ = fun x ↦ WithLp.toLp 2 fun i ↦
      (1 / 2 : ℝ) * ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ := rfl

/-- Coordinate evaluation of `quadraticHessianApprox`. -/
@[simp, grind =]
lemma quadraticHessianApprox_apply [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ x : EuclideanSpace ℝ ι) (i : ι) :
    quadraticHessianApprox f μ x i =
      (1 / 2 : ℝ) * ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ := rfl

private lemma inner_hessianMatrix_eq_fderiv_fderiv [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (μ v : EuclideanSpace ℝ ι) :
    ⟪v, (hessianMatrix g μ).toEuclideanLin v⟫_ℝ = fderiv ℝ (fderiv ℝ g) μ v v := by
  have hv : v = ∑ j : ι, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∀ j,
      ((hessianMatrix g μ).toEuclideanLin v) j =
        fderiv ℝ (fderiv ℝ g) μ (EuclideanSpace.single j 1) v := fun j ↦ by
    have hlin : ((hessianMatrix g μ).toEuclideanLin v) j =
        ∑ k : ι, hessianMatrix g μ j k * v k := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hlin]
    conv_rhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, hessianMatrix_apply, mul_comm]
  rw [PiLp.inner_apply]
  simp_rw [h1, RCLike.inner_apply, conj_trivial]
  have h2 : fderiv ℝ (fderiv ℝ g) μ v v =
      ∑ j : ι, v j * fderiv ℝ (fderiv ℝ g) μ (EuclideanSpace.single j 1) v := by
    conv_lhs => arg 1; arg 2; rw [hv]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul]
  rw [h2]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Quadratic Taylor remainder around `affineApproxDrift`**: when $x \mapsto f(x, u)$ is $C^3$
at $\mu$, the residual between the nonlinear drift, its first-order affine approximation, and its
quadratic Hessian term satisfies
$f(x, u) - \hat{f}_t(x, u) - \frac{1}{2}[\delta x^\top H^i \delta x]_i =
\mathcal{O}(\|x - \mu\|^3)$. -/
theorem isBigO_sub_affine_sub_quadraticHessianApprox {κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (B : Matrix ι κ ℝ) (μ : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ κ)
    (hf : ContDiffAt ℝ 3 (fun y ↦ f y u) μ) :
    (fun x ↦ f x u - affineApproxDrift f B μ u x -
        quadraticHessianApprox (fun y ↦ f y u) μ x) =O[𝓝 μ]
      fun x ↦ ‖x - μ‖ ^ 3 := by
  have hcoord : ∀ i : ι,
      (fun x ↦ (f x u - affineApproxDrift f B μ u x -
          quadraticHessianApprox (fun y ↦ f y u) μ x) i) =O[𝓝 μ]
        fun x ↦ ‖x - μ‖ ^ 3 := fun i ↦ by
    let πi : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hgi : ContDiffAt ℝ 3 (fun y ↦ (f y u) i) μ := by
      simpa only [Function.comp_def, πi, EuclideanSpace.coe_proj] using
        ((πi.contDiff.of_le le_top).contDiffAt (x := f μ u)).comp μ hf
    have htay := hgi.isBigO_sub_taylor_two
    have hdf : fderiv ℝ (fun y ↦ (f y u) i) μ = πi.comp (linearizedStateCLM f μ u) :=
      (πi.hasFDerivAt.comp μ ((hf.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
    refine htay.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    have hhess := inner_hessianMatrix_eq_fderiv_fderiv (fun y ↦ (f y u) i) μ (x - μ)
    dsimp only
    rw [PiLp.sub_apply, PiLp.sub_apply, affineApproxDrift_eq_add_fderiv, PiLp.add_apply,
      quadraticHessianApprox_apply, hhess, hdf, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hsum : (fun x ↦ ∑ i : ι,
      ‖(f x u - affineApproxDrift f B μ u x -
          quadraticHessianApprox (fun y ↦ f y u) μ x) i‖) =O[𝓝 μ]
      fun x ↦ ‖x - μ‖ ^ 3 :=
    (Asymptotics.IsBigO.sum fun i (_ : i ∈ Finset.univ) ↦ (hcoord i).norm_left).congr'
      (Eventually.of_forall fun x ↦ by simp) EventuallyEq.rfl
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans hsum
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  set v := f x u - affineApproxDrift f B μ u x - quadraticHessianApprox (fun y ↦ f y u) μ x
  have hv_sum : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hnorm_single : ∀ i : ι, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by simp
  calc ‖v‖ = ‖∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ)‖ := by conv_lhs => rw [hv_sum]
    _ ≤ ∑ i : ι, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖v i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, hnorm_single, mul_one]

/-- Spherical-noise identity for the quadratic Hessian approximation:
$\|(\sigma^2 I)^{-1/2} (\frac{1}{2}[\delta x^\top H^i \delta x]_i)\|_2^2 =
\frac{1}{4\sigma^2} \sum_i (\delta x^\top H^i \delta x)^2$. -/
theorem driftDiscrepancy_spherical_quadraticHessianApprox [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ ι) :
    driftDiscrepancy ((σ ^ 2) • (1 : Matrix ι ι ℝ)) (quadraticHessianApprox f μ) (fun _ ↦ 0) x =
      (1 / (4 * σ ^ 2 : ℝ)) *
        ∑ i : ι, ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ ^ 2 := by
  rw [driftDiscrepancy_apply, sub_zero, norm_inv_sqrt_spherical_sq hσ,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, quadraticHessianApprox_apply]
  calc (∑ i : ι,
          ((1 / 2 : ℝ) * ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ) *
          ((1 / 2 : ℝ) * ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ)) /
        σ ^ 2
      = (∑ i : ι, (1 / 4 : ℝ) *
          ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ ^ 2) / σ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Gaussian reference Hessian KLD rate**: under $\hat{\pi}_t = \mathcal{N}(\mu, P)$ and
spherical diffusion $D = \sigma^2 I$,
$\mathbb{E}_{\hat{\pi}_t}[g_t^{\mathrm{quad}}] = \frac{1}{4\sigma^2} \sum_i
[\mathrm{tr}(H^i P)^2 + 2\,\mathrm{tr}((H^i P)^2)]$. -/
theorem integral_driftDiscrepancy_spherical_multivariateGaussian [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (hf : ContDiffAt ℝ 2 f μ) :
    ∫ x, driftDiscrepancy ((σ ^ 2) • (1 : Matrix ι ι ℝ))
          (quadraticHessianApprox f μ) (fun _ ↦ 0) x
        ∂(multivariateGaussian μ P) =
      (1 / (4 * σ ^ 2 : ℝ)) *
        ∑ i : ι,
          ((hessianMatrix (fun y ↦ f y i) μ * P).trace ^ 2 +
            2 * ((hessianMatrix (fun y ↦ f y i) μ * P) ^ 2).trace) := by
  have hint : ∀ i : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ ^ 2)
        (multivariateGaussian μ P) := fun i ↦ by
    have hexp : ∀ x : EuclideanSpace ℝ ι,
        ⟪x - μ, (hessianMatrix (fun y ↦ f y i) μ).toEuclideanLin (x - μ)⟫_ℝ ^ 2 =
          ∑ p : ι × ι × ι × ι,
            hessianMatrix (fun y ↦ f y i) μ p.1 p.2.1 *
              hessianMatrix (fun y ↦ f y i) μ p.2.2.1 p.2.2.2 *
              ((x p.1 - μ p.1) * (x p.2.1 - μ p.2.1) *
                (x p.2.2.1 - μ p.2.2.1) * (x p.2.2.2 - μ p.2.2.2)) := fun x ↦ by
      rw [sq, inner_toEuclideanLin_eq_sum _ (x - μ)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      simp_rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
          simp only [PiLp.sub_apply]; ring
    simp_rw [hexp]
    refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
    have h4 := ProbabilityTheory.IsGaussian.integrable_prod_clm (multivariateGaussian μ P)
      (Finset.univ : Finset (Fin 4))
      (fun q ↦ match q with
        | 0 => EuclideanSpace.proj p.1
        | 1 => EuclideanSpace.proj p.2.1
        | 2 => EuclideanSpace.proj p.2.2.1
        | 3 => EuclideanSpace.proj p.2.2.2)
      (fun q ↦ match q with
        | 0 => -μ p.1
        | 1 => -μ p.2.1
        | 2 => -μ p.2.2.1
        | 3 => -μ p.2.2.2)
    refine (h4.const_mul
      (hessianMatrix (fun y ↦ f y i) μ p.1 p.2.1 *
        hessianMatrix (fun y ↦ f y i) μ p.2.2.1 p.2.2.2)).congr (ae_of_all _ fun x ↦ ?_)
    simp [Fin.prod_univ_four, sub_eq_add_neg, mul_assoc]
  simp_rw [driftDiscrepancy_spherical_quadraticHessianApprox f μ hσ]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : ContDiffAt ℝ 2 (fun y ↦ f y i) μ :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.contDiffAt (x := f μ)).comp μ hf
  exact integral_quadForm_sq_sub_multivariateGaussian μ hP (isSymm_hessianMatrix hci)

/-- Closed-form Gaussian Hessian relative entropy growth rate bound under spherical diffusion
$D = \sigma^2 I$ and heuristic upper bound
$\overline{g}_t = (1 + \gamma) \mathbb{E}_{\hat{\pi}_t}[g_t]$. -/
noncomputable def gaussianHessianKLDRate [Fintype ι] [DecidableEq ι] (σ gamma R : ℝ)
    (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) : ℝ :=
  (1 / (8 * σ ^ 2 : ℝ)) *
    (∑ i : ι, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)) *
    (1 + (1 + gamma) / Real.sqrt 2 * Real.sqrt R)

/-- Function-level definitional equation for `gaussianHessianKLDRate`. -/
lemma gaussianHessianKLDRate_def [Fintype ι] [DecidableEq ι] (σ gamma R : ℝ)
    (H : ι → Matrix ι ι ℝ) :
    gaussianHessianKLDRate σ gamma R H = fun P ↦
      (1 / (8 * σ ^ 2 : ℝ)) *
        (∑ i : ι, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)) *
        (1 + (1 + gamma) / Real.sqrt 2 * Real.sqrt R) := rfl

/-- Evaluation equation for `gaussianHessianKLDRate`. -/
@[simp, grind =]
lemma gaussianHessianKLDRate_apply [Fintype ι] [DecidableEq ι] (σ gamma R : ℝ)
    (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    gaussianHessianKLDRate σ gamma R H P =
      (1 / (8 * σ ^ 2 : ℝ)) *
        (∑ i : ι, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)) *
        (1 + (1 + gamma) / Real.sqrt 2 * Real.sqrt R) := rfl

/-- Equivalence between the tightest Hoeffding rate bound under $\underline{g}_t = 0$ and
$\overline{g}_t = (1 + \gamma) \mathbb{E}_{\hat{\pi}_t}[g_t]$ and `gaussianHessianKLDRate`. -/
theorem half_add_heuristic_upper_eq_gaussianHessianKLDRate [Fintype ι] [DecidableEq ι]
    (σ gamma R : ℝ) (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    let E := (1 / (4 * σ ^ 2 : ℝ)) *
      ∑ i : ι, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)
    (1 / 2 : ℝ) * (E + ((1 + gamma) * E - 0) / Real.sqrt 2 * Real.sqrt R) =
      gaussianHessianKLDRate σ gamma R H P := by
  intro E
  rw [gaussianHessianKLDRate_apply]
  dsimp only [E]
  ring

private lemma trace_sq_of_isSymm [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (A * A).trace = ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply j i, sq]

private lemma trace_sq_mul_posSemidef_eq_sum_sq [Fintype ι] [DecidableEq ι]
    {H P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hH : H.IsSymm) :
    ((H * P) ^ 2).trace =
      ∑ i : ι, ∑ j : ι, (CFC.sqrt P * H * CFC.sqrt P) i j ^ 2 := by
  let A : Matrix ι ι ℝ := CFC.sqrt P * H * CFC.sqrt P
  have hH_herm : H.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hA_herm : A.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt P hH_herm
  have hA_symm : A.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA_herm
  have htr : ((H * P) ^ 2).trace = (A * A).trace := by
    rw [sq, ← Matrix.mul_assoc, ← hP.trace_sqrt_mul_mul_sqrt_mul_self H]
  rw [htr]
  exact trace_sq_of_isSymm hA_symm

/-- Nonnegativity of `gaussianHessianKLDRate` for symmetric Hessians, positive-semidefinite
covariance $P$, $\sigma > 0$, $\gamma \ge -1$, and $R \in \mathbb{R}$ (in particular $R \ge 0$). -/
theorem gaussianHessianKLDRate_nonneg [Fintype ι] [DecidableEq ι] {σ gamma R : ℝ}
    (hσ : 0 < σ) (hgamma : -1 ≤ gamma)
    {H : ι → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hH : ∀ i, (H i).IsSymm) :
    0 ≤ gaussianHessianKLDRate σ gamma R H P := by
  rw [gaussianHessianKLDRate_apply]
  have hsum : 0 ≤ ∑ i : ι, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace) := by
    refine Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) ?_
    rw [trace_sq_mul_posSemidef_eq_sum_sq hP (hH i)]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hfac : 0 ≤ 1 + (1 + gamma) / Real.sqrt 2 * Real.sqrt R := by
    have : 0 ≤ (1 + gamma) / Real.sqrt 2 * Real.sqrt R :=
      mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg R)
    linarith
  exact mul_nonneg (mul_nonneg (by positivity) hsum) hfac

/-- Strict positivity of `gaussianHessianKLDRate` when $P$ is positive definite, $\gamma > -1$,
and at least one Hessian matrix $H_i$ is nonzero (for all $R \in \mathbb{R}$, in particular
$R \ge 0$). -/
theorem gaussianHessianKLDRate_pos [Fintype ι] [DecidableEq ι] {σ gamma R : ℝ}
    (hσ : 0 < σ) (hgamma : -1 < gamma)
    {H : ι → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (hH : ∀ i, (H i).IsSymm) (hH_ne : ∃ i, H i ≠ 0) :
    0 < gaussianHessianKLDRate σ gamma R H P := by
  obtain ⟨i₀, hi₀⟩ := hH_ne
  rw [gaussianHessianKLDRate_apply]
  have hterm_nn : ∀ i : ι, 0 ≤ (H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace := fun i ↦ by
    refine add_nonneg (sq_nonneg _) ?_
    rw [trace_sq_mul_posSemidef_eq_sum_sq hP.posSemidef (hH i)]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_ne : CFC.sqrt P * H i₀ * CFC.sqrt P ≠ 0 := by
    intro h0
    have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
    have hdet : IsUnit (CFC.sqrt P).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hinvL : (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 := Matrix.nonsing_inv_mul _ hdet
    have hinvR : CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    apply hi₀
    calc H i₀ = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * H i₀ * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
            rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * H i₀ * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hpos_i₀ : 0 < (H i₀ * P).trace ^ 2 + 2 * ((H i₀ * P) ^ 2).trace := by
    have hsq_pos : 0 < ((H i₀ * P) ^ 2).trace := by
      rw [trace_sq_mul_posSemidef_eq_sum_sq hP.posSemidef (hH i₀)]
      have hne_entry : ∃ j k, (CFC.sqrt P * H i₀ * CFC.sqrt P) j k ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hA_ne
        ext j k
        exact hnone j k
      obtain ⟨j, k, hjk⟩ := hne_entry
      exact Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hjk⟩⟩
    linarith [sq_nonneg (H i₀ * P).trace]
  have hsum_pos : 0 < ∑ i : ι, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace) :=
    Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  have hfac_pos : 0 < 1 + (1 + gamma) / Real.sqrt 2 * Real.sqrt R := by
    have : 0 ≤ (1 + gamma) / Real.sqrt 2 * Real.sqrt R :=
      mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg R)
    linarith
  exact mul_pos (mul_pos (by positivity) hsum_pos) hfac_pos

/-- **Unboundedness of nonzero quadratic forms**: for any nonzero symmetric matrix
$H \in \mathbb{R}^{\iota \times \iota}$, the function $x \mapsto (x^\top H x)^2$ is unbounded above
on $\mathbb{R}^\iota$. -/
theorem unbounded_quadForm_sq_of_isSymm_ne_zero [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (hH_ne : H ≠ 0) (M : ℝ) :
    ∃ x : EuclideanSpace ℝ ι, M < ⟪x, H.toEuclideanLin x⟫_ℝ ^ 2 := by
  have hH_herm : H.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hlin_symm : H.toEuclideanLin.IsSymmetric := by
    intro u v
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) H u,
      ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) H v,
      ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hH_herm.eq]
  have hne_lin : H.toEuclideanLin ≠ 0 := fun h0 ↦
    hH_ne (Matrix.toEuclideanLin.injective (h0.trans (map_zero Matrix.toEuclideanLin).symm))
  have hv : ∃ v : EuclideanSpace ℝ ι, ⟪v, H.toEuclideanLin v⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_lin
    exact hlin_symm.inner_map_self_eq_zero.mp fun v ↦ by rw [real_inner_comm]; exact hall v
  obtain ⟨v, hv⟩ := hv
  have hq_pos : 0 < ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 := sq_pos_of_ne_zero hv
  obtain ⟨c, hc⟩ := exists_nat_gt (|M| / ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 + 1)
  refine ⟨(c : ℝ) • v, ?_⟩
  have hquad : ⟪(c : ℝ) • v, H.toEuclideanLin ((c : ℝ) • v)⟫_ℝ ^ 2 =
      (c : ℝ) ^ 4 * ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 := by
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hc_pos : 0 < c := Nat.cast_pos.mp (lt_trans (by positivity) hc)
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hc4 : (c : ℝ) ≤ (c : ℝ) ^ 4 := le_self_pow₀ hc_ge1 (by omega)
  rw [hquad]
  have hmul : |M| + ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 < (c : ℝ) * ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 := by
    have := mul_lt_mul_of_pos_right hc hq_pos
    rwa [add_mul, div_mul_cancel₀ _ hq_pos.ne', one_mul] at this
  calc M ≤ |M| := le_abs_self M
    _ < (c : ℝ) * ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 := by linarith
    _ ≤ (c : ℝ) ^ 4 * ⟪v, H.toEuclideanLin v⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right hc4 hq_pos.le

end GaussianHessianRate

end Papers.arxiv_2607_16977
