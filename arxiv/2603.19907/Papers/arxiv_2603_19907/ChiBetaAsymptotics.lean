module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Quantitative Chi-Beta Asymptotics for High-Dimensional Spherical-Radial Decomposition

This module establishes the quantitative $O(K^{-1/2})$ normal-approximation and Beta-expectation
bounds underlying the variance-degeneration rate of finite-dimensional spherical-radial
decomposition (SRD) as the truncation dimension $K \to \infty$ at fixed effective subspace
dimension $r \ge 1$.

Specifically, for $\tau_{r, K} \sim \mathrm{Beta}(r / 2, (K - r) / 2)$ and radial threshold
$c > 0$:
1. The cumulative distribution function of `TauCeti.Probability.chiSquaredMeasure K` is
   uniformly approximated at rate $O(K^{-1/2})$ by the standard Gaussian cumulative distribution
   function via the quantitative Berry–Esseen inequality applied to squared standard Gaussian
   coordinates.
2. The product $\Phi(s)(1 - \Phi(s))$ of the standard Gaussian cumulative distribution and tail
   functions satisfies the two-sided Mills-ratio bound
   $\min\{\Phi(x), 1 - \Phi(x)\} \le (\sqrt{2\pi}\,|x|)^{-1} e^{-x^2 / 2}$ for $x \ne 0$ and is
   Lebesgue integrable over $\mathbb{R}$.
3. Log-convexity of $\Gamma$ yields the non-asymptotic half-integer shift bound
   $\Gamma(x + r / 2) \le (x + r / 2)^{r / 2} \Gamma(x)$ for $x > 0$ and the corresponding
   reciprocal Beta bound $B(r / 2, (K - r) / 2)^{-1} \le \Gamma(r / 2)^{-1} (K / 2)^{r / 2}$.
4. Splitting the $\mathrm{Beta}(r / 2, (K - r) / 2)$ integral of
   $\Phi(s(t))(1 - \Phi(s(t)))$ at $|s(t)| = \sqrt{\log K}$ for
   $s(t) = (c^2 / t - K) / \sqrt{2K}$, bounding the outer region via the Gaussian tail inequality
   and the inner region via one-dimensional Jacobian change of variables, and combining with the
   chi-squared Berry–Esseen bound yields a uniform $O(K^{-1/2})$ upper bound (independent of
   $c > 0$) for both the $\chi_K^2$ and $\chi_K$ Beta expectations.

## Main declarations

* `exists_abs_cdf_chiSquaredMeasure_sub_cdf_gaussianReal_le`: uniform
  $O(K^{-1/2})$ Berry–Esseen normal approximation for `TauCeti.Probability.chiSquaredMeasure K`.
* `min_cdf_gaussianReal_one_sub_le`,
  `integrable_cdf_gaussianReal_mul_one_sub`: two-sided Gaussian tail inequality
  and global Lebesgue integrability of $\Phi(s)(1 - \Phi(s))$.
* `Gamma_add_div_two_le`,
  `inv_beta_div_two_le`: non-asymptotic Gamma half-integer shift inequality and
  reciprocal Beta normalizing-constant bound.
* `chiNormalScale`, `chiNormalScale_def`,
  `chiNormalScale_zero_left`: standardized normal-approximation coordinate
  $s(t) = (c^2 / t - K) / \sqrt{2K}$.
* `setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le`,
  `exists_setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le`,
  `exists_integral_betaMeasure_cdf_gaussianReal_mul_one_sub_le`: outer-tail
  ($I_2$), inner-bulk ($I_1$), and full $\mathrm{Beta}(r / 2, (K - r) / 2)$ expectation bounds for
  $\Phi(s(t))(1 - \Phi(s(t)))$.
* `cdf_chiMeasure_one_div_sqrt_eq`,
  `integral_betaMeasure_cdf_chiMeasure_mul_one_sub_eq`,
  `exists_integral_betaMeasure_cdf_chiSquared_mul_one_sub_le`,
  `exists_integral_betaMeasure_cdf_chiMeasure_mul_one_sub_le`: identity between
  the $\chi_K(c / \sqrt{t})$ and $\chi_K^2(c^2 / t)$ integrands and uniform $O(K^{-1/2})$ Beta
  expectation bounds for both laws.

## Source correspondence

Formalizes the analytical estimates of Kewei Wang and Georg Stadler, `arXiv:2603.19907v1`,
Section 2.2 (`\label{thm:estimation-degeneration}`, `\eqref{Eq:Wk}`) and Appendix A
(`\label{app:1}`):
* `\label{app:1}` (Berry–Esseen step for $\chi_K^2$):
  `exists_abs_cdf_chiSquaredMeasure_sub_cdf_gaussianReal_le`.
* `\eqref{Eq:asy_Phi}` and integrability of $\Phi(1 - \Phi)$:
  `min_cdf_gaussianReal_one_sub_le`,
  `integrable_cdf_gaussianReal_mul_one_sub`.
* `\label{app:1}` (reciprocal Beta normalizing bound):
  `Gamma_add_div_two_le`, `inv_beta_div_two_le`.
* `\eqref{Eq:W_diff}`, `\eqref{Eq:W_diff2}`, `\eqref{Eq:bd_I2}`, `\eqref{Eq:bd_I1}`:
  `chiNormalScale`, `chiNormalScale_def`,
  `chiNormalScale_zero_left`,
  `setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le`,
  `exists_setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le`,
  `exists_integral_betaMeasure_cdf_gaussianReal_mul_one_sub_le`,
  `cdf_chiMeasure_one_div_sqrt_eq`,
  `integral_betaMeasure_cdf_chiMeasure_mul_one_sub_eq`,
  `exists_integral_betaMeasure_cdf_chiSquared_mul_one_sub_le`,
  `exists_integral_betaMeasure_cdf_chiMeasure_mul_one_sub_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2603_19907

/-! ### 1. Quantitative Berry–Esseen Bound for Chi-Squared Distributions -/

/-- **Quantitative Berry–Esseen inequality for `TauCeti.Probability.chiSquaredMeasure`**: there
exists an absolute constant $C > 0$ such that for every integer degree of freedom $K \ge 1$ and
every $y \in \mathbb{R}$,
$|F_{\chi_K^2}(y) - \Phi((y - K) / \sqrt{2K})| \le C / \sqrt{K}$. -/
theorem exists_abs_cdf_chiSquaredMeasure_sub_cdf_gaussianReal_le :
    ∃ C > 0, ∀ (K : ℕ), 1 ≤ K → ∀ y : ℝ,
      |cdf (TauCeti.Probability.chiSquaredMeasure K) y -
        cdf (gaussianReal 0 1) ((y - K) / √(2 * K))| ≤ C / √(K : ℝ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ γ
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ (ω j) ^ 2
  have hmpZ (j : ℕ) : MeasurePreserving (Z j) P γ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ γ) j
  have hindZ : iIndepFun Z P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ γ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hind : iIndepFun X P :=
    hindZ.comp (fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hX_meas (j : ℕ) : Measurable (X j) := (measurable_pi_apply j).pow_const 2
  have hmapX (j : ℕ) : P.map (X j) = TauCeti.Probability.chiSquaredMeasure 1 := by
    have hcomp : X j = (fun x : ℝ ↦ x ^ 2) ∘ Z j := rfl
    rw [hcomp,
      ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2) (measurable_pi_apply j),
      (hmpZ j).map_eq, TauCeti.Probability.gaussianReal_map_sq]
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hX_meas j).aemeasurable, (hX_meas 0).aemeasurable, (hmapX j).trans (hmapX 0).symm⟩
  have hint3_chi : Integrable (fun u : ℝ ↦ |u| ^ 3) (TauCeti.Probability.chiSquaredMeasure 1) := by
    have hrpow : Integrable (fun u : ℝ ↦ u ^ (3 : ℝ)) (TauCeti.Probability.chiSquaredMeasure 1) :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff zero_lt_one 3).mpr (by norm_num)
    refine hrpow.congr ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1] with u hu
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_nonneg hu]
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hX_meas 0).aemeasurable).mp (hmapX 0 ▸ hint3_chi)
  have hmean : P[X 0] = 1 := by
    have hm := integral_map (μ := P) (φ := X 0) (hX_meas 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [hmapX 0, TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hm
    exact hm.symm
  have hvar : Var[X 0; P] = 2 := by
    have hv : Var[X 0; P] = variance id (TauCeti.Probability.chiSquaredMeasure 1) :=
      IdentDistrib.variance_eq
        ⟨(hX_meas 0).aemeasurable, aemeasurable_id, (hmapX 0).trans Measure.map_id.symm⟩
    rw [hv, TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one, mul_one]
  have hvar_pos : 0 < Var[X 0; P] := by rw [hvar]; exact zero_lt_two
  let C₀ : ℝ := 27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / (√Var[X 0; P]) ^ 3
  have hC₀_nn : 0 ≤ C₀ := by
    have := integral_nonneg (μ := P) fun ω ↦ pow_nonneg (abs_nonneg (X 0 ω - P[X 0])) 3
    positivity
  refine ⟨C₀ + 1, by linarith, fun K hK y ↦ ?_⟩
  let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ j ∈ Finset.range K, X j ω
  have hS_meas : Measurable S := Finset.measurable_sum (Finset.range K) fun j _ ↦ hX_meas j
  have hmapS : P.map S = TauCeti.Probability.chiSquaredMeasure K := by
    let Zfin : Fin K → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i.1
    have hind_fin : iIndepFun Zfin P := hindZ.precomp Fin.val_injective
    have hlawS := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_fin
      fun i ↦ ⟨(measurable_pi_apply i.1).aemeasurable, (hmpZ i.1).map_eq⟩
    have hfun : (fun ω : ℕ → ℝ ↦ ∑ i : Fin K, Zfin i ω ^ 2) = S :=
      funext fun ω ↦ Fin.sum_univ_eq_sum_range (fun j ↦ (ω j) ^ 2) K
    simpa only [hfun, Fintype.card_fin] using hlawS.map_eq
  have h2K_pos : 0 < √(2 * (K : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr hK))
  let x : ℝ := (y - K) / √(2 * K)
  have hset_eq : {ω | (√Var[X 0; P] * √(K : ℝ))⁻¹ *
      ∑ j ∈ Finset.range K, (X j ω - P[X 0]) ≤ x} = S ⁻¹' Set.Iic y := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, hvar, hmean,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Real.sqrt_mul zero_le_two, x]
    rw [div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr h2K_pos), sub_le_sub_iff_right]
  have hcdf_eq : P.real {ω | (√Var[X 0; P] * √(K : ℝ))⁻¹ *
      ∑ j ∈ Finset.range K, (X j ω - P[X 0]) ≤ x} =
      cdf (TauCeti.Probability.chiSquaredMeasure K) y := by
    rw [hset_eq, ← Measure.cdf_map P S hS_meas.aemeasurable y, hmapS]
  have hbdd : BddAbove (Set.range fun z : ℝ ↦
      |P.real {ω | (√Var[X 0; P] * √(K : ℝ))⁻¹ *
        ∑ j ∈ Finset.range K, (X j ω - P[X 0]) ≤ z} - cdf (gaussianReal 0 1) z|) := by
    refine ⟨2, ?_⟩; rintro _ ⟨z, rfl⟩
    have hp0 : 0 ≤ P.real {ω | (√Var[X 0; P] * √(K : ℝ))⁻¹ *
        ∑ j ∈ Finset.range K, (X j ω - P[X 0]) ≤ z} := measureReal_nonneg
    have hp1 : P.real {ω | (√Var[X 0; P] * √(K : ℝ))⁻¹ *
        ∑ j ∈ Finset.range K, (X j ω - P[X 0]) ≤ z} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) z],
      by linarith [cdf_nonneg (gaussianReal 0 1) z]⟩
  have hbe := (le_csSup hbdd (Set.mem_range_self x)).trans
    (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar_pos hK)
  rw [hcdf_eq, show 27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(K : ℝ)) =
    C₀ / √(K : ℝ) by dsimp only [C₀]; rw [div_div]] at hbe
  exact hbe.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-! ### 2. Two-Sided Gaussian Tail Bound and Integrability -/

private lemma gaussianQ_le_inv_sqrt_two_pi_mul_exp {u : ℝ} (hu : 0 < u) :
    gaussianQ u ≤ (√(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2) := by
  have hlt := (le_div_iff₀' hu).mpr (mul_gaussianQ_lt_gaussianPDFReal u).le
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring] at hlt
  exact hlt.trans_eq (by rw [mul_inv, mul_comm (√(2 * Real.pi))⁻¹ u⁻¹, div_eq_inv_mul, mul_assoc])

/-- **Two-sided Gaussian cumulative-distribution tail bound**: for every $x \in \mathbb{R}$ with
$x \ne 0$,
$\min\{\Phi(x), 1 - \Phi(x)\} \le (\sqrt{2\pi}\,|x|)^{-1} e^{-x^2 / 2}$. -/
theorem min_cdf_gaussianReal_one_sub_le {x : ℝ} (hx : x ≠ 0) :
    min (cdf (gaussianReal 0 1) x) (1 - cdf (gaussianReal 0 1) x) ≤
      (√(2 * Real.pi) * |x|)⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · calc min (cdf (gaussianReal 0 1) x) (1 - cdf (gaussianReal 0 1) x)
        ≤ cdf (gaussianReal 0 1) x := min_le_left _ _
      _ = gaussianQ (-x) := by rw [gaussianQ_eq_cdf_neg, neg_neg]
      _ ≤ (√(2 * Real.pi) * (-x))⁻¹ * Real.exp (-(-x) ^ 2 / 2) :=
          gaussianQ_le_inv_sqrt_two_pi_mul_exp (neg_pos.mpr hx_neg)
      _ = (√(2 * Real.pi) * |x|)⁻¹ * Real.exp (-x ^ 2 / 2) := by rw [abs_of_neg hx_neg, neg_sq]
  · calc min (cdf (gaussianReal 0 1) x) (1 - cdf (gaussianReal 0 1) x)
        ≤ 1 - cdf (gaussianReal 0 1) x := min_le_right _ _
      _ = gaussianQ x := (gaussianQ_eq_one_sub_cdf x).symm
      _ ≤ (√(2 * Real.pi) * x)⁻¹ * Real.exp (-x ^ 2 / 2) :=
          gaussianQ_le_inv_sqrt_two_pi_mul_exp hx_pos
      _ = (√(2 * Real.pi) * |x|)⁻¹ * Real.exp (-x ^ 2 / 2) := by rw [abs_of_pos hx_pos]

private lemma cdf_mul_one_sub_le_min (s : ℝ) :
    cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s) ≤
      min (cdf (gaussianReal 0 1) s) (1 - cdf (gaussianReal 0 1) s) := by
  have h0 : 0 ≤ cdf (gaussianReal 0 1) s := cdf_nonneg _ s
  have h1 : cdf (gaussianReal 0 1) s ≤ 1 := cdf_le_one _ s
  exact le_min (mul_le_of_le_one_right h0 (by linarith))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by linarith))

private lemma cdf_mul_one_sub_le_quarter (s : ℝ) :
    cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (cdf (gaussianReal 0 1) s - 1 / 2)]

/-- The product $\Phi(s)(1 - \Phi(s))$ of the standard Gaussian cumulative distribution function and
its survival function is Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_cdf_gaussianReal_mul_one_sub :
    Integrable (fun s : ℝ ↦ cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s)) volume := by
  have hdom : Integrable (fun s : ℝ ↦ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (1 / 2))
  have hmeas : Measurable (fun s : ℝ ↦
      cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s)) := by
    have hm := (monotone_cdf (gaussianReal 0 1)).measurable
    exact hm.mul (measurable_const.sub hm)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  have hnn : 0 ≤ cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s) :=
    mul_nonneg (cdf_nonneg _ s) (sub_nonneg.mpr (cdf_le_one _ s))
  rw [Real.norm_of_nonneg hnn]
  rcases le_or_gt |s| 1 with hs | hs
  · have hsq : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
    have hexp : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    linarith [cdf_mul_one_sub_le_quarter s]
  · have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    have hpi : 1 ≤ √(2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hprod : 1 ≤ √(2 * Real.pi) * |s| := by nlinarith
    have hinv : (√(2 * Real.pi) * |s|)⁻¹ ≤ Real.exp (1 / 2) :=
      (inv_le_one_of_one_le₀ hprod).trans (Real.one_le_exp (by norm_num))
    calc cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s)
        ≤ (√(2 * Real.pi) * |s|)⁻¹ * Real.exp (-s ^ 2 / 2) :=
          (cdf_mul_one_sub_le_min s).trans (min_cdf_gaussianReal_one_sub_le hs_ne)
      _ ≤ Real.exp (1 / 2) * Real.exp (-s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)
      _ = Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
          congr 2; ring

/-! ### 3. Non-Asymptotic Gamma Half-Integer Shift and Reciprocal Beta Bounds -/

private lemma Gamma_add_half_le {y : ℝ} (hy : 0 < y) :
    Real.Gamma (y + 1 / 2) ≤ y ^ (1 / 2 : ℝ) * Real.Gamma y := by
  have hy1 : 0 < y + 1 := by linarith
  have hΓy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hconv := Real.convexOn_log_Gamma.2 hy hy1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * (y + 1) = y + 1 / 2 by ring,
    Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' hΓy.ne',
    show (1 / 2 : ℝ) * Real.log (Real.Gamma y) +
        (1 / 2 : ℝ) * (Real.log y + Real.log (Real.Gamma y)) =
      Real.log (y ^ (1 / 2 : ℝ) * Real.Gamma y) by
      rw [Real.log_mul (Real.rpow_pos_of_pos hy _).ne' hΓy.ne', Real.log_rpow hy]; ring] at hconv
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.rpow_pos_of_pos hy _) hΓy)).mp hconv

/-- **Non-asymptotic half-integer shift inequality for `Real.Gamma`**: for every $r \in \mathbb{N}$
and $x > 0$, $\Gamma(x + r / 2) \le (x + r / 2)^{r / 2}\,\Gamma(x)$. -/
theorem Gamma_add_div_two_le (r : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + (r : ℝ) / 2) ≤ (x + (r : ℝ) / 2) ^ ((r : ℝ) / 2) * Real.Gamma x := by
  induction r with
  | zero => simp
  | succ r ih =>
    let y : ℝ := x + (r : ℝ) / 2
    have hy : 0 < y := by dsimp only [y]; positivity
    have hΓx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
    have hstep : x + ((r + 1 : ℕ) : ℝ) / 2 = y + 1 / 2 := by dsimp only [y]; push_cast; ring
    have hexp_eq : (1 / 2 : ℝ) + (r : ℝ) / 2 = ((r + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    rw [hstep]
    calc Real.Gamma (y + 1 / 2)
        ≤ y ^ (1 / 2 : ℝ) * Real.Gamma y := Gamma_add_half_le hy
      _ ≤ y ^ (1 / 2 : ℝ) * (y ^ ((r : ℝ) / 2) * Real.Gamma x) :=
          mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg hy.le _)
      _ = y ^ (((r + 1 : ℕ) : ℝ) / 2) * Real.Gamma x := by
          rw [← mul_assoc, ← Real.rpow_add hy, hexp_eq]
      _ ≤ (y + 1 / 2) ^ (((r + 1 : ℕ) : ℝ) / 2) * Real.Gamma x :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hy.le (by linarith) (by positivity)) hΓx.le

private lemma sub_div_two_pos {r K : ℕ} (hrK : r < K) :
    0 < ((K - r : ℕ) : ℝ) / 2 := by
  have h : (0 : ℝ) < (K - r : ℕ) := Nat.cast_pos.mpr (by omega)
  linarith

/-- **Non-asymptotic reciprocal Beta bound**: for integers $1 \le r < K$,
$B(r / 2, (K - r) / 2)^{-1} \le \Gamma(r / 2)^{-1} (K / 2)^{r / 2}$. -/
theorem inv_beta_div_two_le {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K) :
    (beta ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2))⁻¹ ≤
      (Real.Gamma ((r : ℝ) / 2))⁻¹ * ((K : ℝ) / 2) ^ ((r : ℝ) / 2) := by
  have hr_pos : 0 < (r : ℝ) / 2 := by positivity
  have hsub_pos : 0 < ((K - r : ℕ) : ℝ) / 2 := sub_div_two_pos hrK
  have hsum : (r : ℝ) / 2 + ((K - r : ℕ) : ℝ) / 2 = (K : ℝ) / 2 := by
    rw [Nat.cast_sub hrK.le]; ring
  have hΓr : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos hr_pos
  have hΓsub : 0 < Real.Gamma (((K - r : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos hsub_pos
  have hbound := Gamma_add_div_two_le r hsub_pos
  rw [add_comm, hsum] at hbound
  rw [beta, inv_div, hsum, div_le_iff₀ (mul_pos hΓr hΓsub)]
  calc Real.Gamma ((K : ℝ) / 2)
      ≤ ((K : ℝ) / 2) ^ ((r : ℝ) / 2) * Real.Gamma (((K - r : ℕ) : ℝ) / 2) := hbound
    _ = (Real.Gamma ((r : ℝ) / 2))⁻¹ * ((K : ℝ) / 2) ^ ((r : ℝ) / 2) *
          (Real.Gamma ((r : ℝ) / 2) * Real.Gamma (((K - r : ℕ) : ℝ) / 2)) := by
        field_simp [hΓr.ne']

/-! ### 4. Outer and Inner Beta Integral Bounds and Uniform $O(K^{-1/2})$ Rate -/

/-- Standardized normal-approximation coordinate $s(t) = (c^2 / t - K) / \sqrt{2K}$ associated with
the radial threshold $c / \sqrt{t}$ at truncation dimension $K$. -/
def chiNormalScale (K : ℕ) (c t : ℝ) : ℝ :=
  (c ^ 2 / t - K) / √(2 * K)

/-- Unfolding formula for `ProbabilityTheory.chiNormalScale`. -/
theorem chiNormalScale_def (K : ℕ) (c t : ℝ) :
    chiNormalScale K c t = (c ^ 2 / t - K) / √(2 * K) := by
  rfl

/-- At dimension zero, `ProbabilityTheory.chiNormalScale` vanishes identically. -/
@[simp, grind =]
theorem chiNormalScale_zero_left (c t : ℝ) : chiNormalScale 0 c t = 0 := by
  simp [chiNormalScale]

private lemma measurable_chiNormalScale (K : ℕ) (c : ℝ) : Measurable (chiNormalScale K c) := by
  unfold chiNormalScale; fun_prop

private lemma integrable_cdf_comp_mul_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun t : ℝ ↦ cdf ν (g t) * (1 - cdf ν (g t))) μ := by
  have hm : Measurable (fun t : ℝ ↦ cdf ν (g t) * (1 - cdf ν (g t))) := by
    have hc := (monotone_cdf ν).measurable.comp hg
    exact hc.mul (measurable_const.sub hc)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
  have h0 : 0 ≤ cdf ν (g t) := cdf_nonneg ν (g t)
  have h1 : cdf ν (g t) ≤ 1 := cdf_le_one ν (g t)
  rw [Real.norm_of_nonneg (mul_nonneg h0 (by linarith))]
  nlinarith

private lemma one_le_log_of_four_le {K : ℕ} (hK : 4 ≤ K) : 1 ≤ Real.log (K : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hquarter : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ :=
    (show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num).trans_le <|
      (mul_le_mul hhalf hhalf (by norm_num) (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, Real.exp_neg])
  have h4 : Real.exp 1 ≤ 4 := by
    rw [← inv_inv (Real.exp 1), ← one_div]
    exact (div_le_iff₀ (inv_pos.mpr (Real.exp_pos 1))).mpr (by linarith)
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (h4.trans (by exact_mod_cast hK))

private lemma sqrt_two_mul_log_le_sqrt_div_two {K : ℕ} (hK : 256 ≤ K) :
    √(2 * Real.log (K : ℝ)) ≤ √(K : ℝ) / 2 := by
  have hK256 : (256 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hsqK_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have h16 : 16 ≤ √(K : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hlog_sq : Real.log (√(K : ℝ)) ≤ √(K : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (√(K : ℝ)))
    rw [Real.exp_log hsqK_pos] at h; linarith
  have hmul : 16 * √(K : ℝ) ≤ (K : ℝ) :=
    (mul_le_mul_of_nonneg_right h16 hsqK_pos.le).trans_eq (Real.mul_self_sqrt hK_pos.le)
  have h8 : 2 * Real.log (K : ℝ) ≤ (K : ℝ) / 4 := by
    rw [show Real.log (K : ℝ) = 2 * Real.log (√(K : ℝ)) by rw [Real.log_sqrt hK_pos.le]; ring]
    linarith
  exact (Real.sqrt_le_sqrt h8).trans_eq
    (by rw [Real.sqrt_div hK_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])

private lemma abs_mul_sqrt_two_le_div_two {K : ℕ} (hK : 256 ≤ K) {s : ℝ}
    (hs : |s| ≤ √(Real.log (K : ℝ))) : |s * √(2 * (K : ℝ))| ≤ (K : ℝ) / 2 := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |s| * √(2 * (K : ℝ))
      ≤ √(2 * Real.log (K : ℝ)) * √(K : ℝ) :=
        (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq
          (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]; ring)
    _ ≤ (K : ℝ) / 2 :=
        (mul_le_mul_of_nonneg_right (sqrt_two_mul_log_le_sqrt_div_two hK)
          (Real.sqrt_nonneg _)).trans_eq (by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hK_pos.le])

/-- **Outer Beta integral bound**: for $1 \le r < K$ with $K \ge 4$ and any $c \in \mathbb{R}$, the
integral of $\Phi(s(t))(1 - \Phi(s(t)))$ against $\mathrm{Beta}(r / 2, (K - r) / 2)$ over the outer
region $\{t \in (0, 1) \mid \sqrt{\log K} \le |s(t)|\}$ is at most $1 / \sqrt{K}$. -/
theorem setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le
    {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K) (hK4 : 4 ≤ K) (c : ℝ) :
    ∫ t in {t ∈ Set.Ioo (0 : ℝ) 1 | √(Real.log (K : ℝ)) ≤ |chiNormalScale K c t|},
      cdf (gaussianReal 0 1) (chiNormalScale K c t) *
        (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t))
      ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) ≤ 1 / √(K : ℝ) := by
  let μ : Measure ℝ := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by positivity) (sub_div_two_pos hrK)
  let E₂ : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | √(Real.log (K : ℝ)) ≤ |chiNormalScale K c t|}
  have hE₂_meas : MeasurableSet E₂ := measurableSet_Ioo.inter
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_chiNormalScale K c)))
  have hlog1 : 1 ≤ Real.log (K : ℝ) := one_le_log_of_four_le hK4
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hsqK_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hpt : ∀ t ∈ E₂,
      cdf (gaussianReal 0 1) (chiNormalScale K c t) *
        (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t)) ≤ 1 / √(K : ℝ) := fun t ht ↦ by
    let s : ℝ := chiNormalScale K c t
    have h1_le_s : 1 ≤ |s| := (Real.le_sqrt_of_sq_le (by linarith)).trans ht.2
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at h1_le_s; linarith
    have hlog_le_sq : Real.log (K : ℝ) ≤ s ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) ht.2
      rwa [Real.mul_self_sqrt (by linarith), ← sq, sq_abs] at hsq
    have hexp_le : Real.exp (-s ^ 2 / 2) ≤ 1 / √(K : ℝ) := by
      have h1 : -s ^ 2 / 2 ≤ -Real.log (√(K : ℝ)) := by rw [Real.log_sqrt hK_pos.le]; linarith
      exact (Real.exp_le_exp.mpr h1).trans_eq
        (by rw [Real.exp_neg, Real.exp_log hsqK_pos, one_div])
    have hpi : 1 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hinv : (√(2 * Real.pi) * |s|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    exact ((cdf_mul_one_sub_le_min s).trans (min_cdf_gaussianReal_one_sub_le hs_ne)).trans
      ((mul_le_mul hinv hexp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ cdf (gaussianReal 0 1) (chiNormalScale K c t) *
        (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t))) E₂ μ :=
    (integrable_cdf_comp_mul_one_sub (gaussianReal 0 1)
      (measurable_chiNormalScale K c)).integrableOn
  have hprob : μ.real E₂ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  calc ∫ t in E₂, cdf (gaussianReal 0 1) (chiNormalScale K c t) *
          (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t)) ∂μ
      ≤ ∫ _ in E₂, (1 / √(K : ℝ)) ∂μ :=
        setIntegral_mono_on hint_lhs (integrable_const _).integrableOn hE₂_meas hpt
    _ = μ.real E₂ * (1 / √(K : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 / √(K : ℝ) := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hprob (by positivity)

private lemma pow_mul_exp_neg_sq_div_six_le {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    c ^ r * Real.exp (-c ^ 2 / 6) ≤ (6 * (r : ℝ)) ^ r := by
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rcases le_or_gt c 1 with hc1 | hc1
  · have hc_pow : c ^ r ≤ 1 := pow_le_one₀ hc.le hc1
    have hexp_le : Real.exp (-c ^ 2 / 6) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h6r : (1 : ℝ) ≤ (6 * (r : ℝ)) ^ r :=
      one_le_pow₀ (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr])
    calc c ^ r * Real.exp (-c ^ 2 / 6)
        ≤ 1 * 1 := mul_le_mul hc_pow hexp_le (Real.exp_nonneg _) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ (6 * (r : ℝ)) ^ r := h6r
  · have hc_sq : c ≤ c ^ 2 := by nlinarith
    have hpow_le : c ^ r ≤ (c ^ 2) ^ r := pow_le_pow_left₀ hc.le hc_sq r
    let v : ℝ := c ^ 2 / (6 * (r : ℝ))
    have hv_nn : 0 ≤ v := by positivity
    have hv_exp : v ^ r ≤ Real.exp (c ^ 2 / 6) := by
      calc v ^ r ≤ (Real.exp v) ^ r :=
            pow_le_pow_left₀ hv_nn (by linarith [Real.add_one_le_exp v]) r
        _ = Real.exp ((r : ℝ) * v) := (Real.exp_nat_mul v r).symm
        _ = Real.exp (c ^ 2 / 6) := by
            congr 1; dsimp only [v]; field_simp [hr_pos.ne']
    have h6r_pos : 0 < (6 * (r : ℝ)) ^ r := by positivity
    have hc2_le : (c ^ 2) ^ r ≤ (6 * (r : ℝ)) ^ r * Real.exp (c ^ 2 / 6) := by
      have hdiv : v ^ r = (c ^ 2) ^ r / (6 * (r : ℝ)) ^ r := div_pow (c ^ 2) (6 * (r : ℝ)) r
      rwa [hdiv, div_le_iff₀ h6r_pos, mul_comm] at hv_exp
    calc c ^ r * Real.exp (-c ^ 2 / 6)
        ≤ (c ^ 2) ^ r * Real.exp (-c ^ 2 / 6) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
      _ ≤ (6 * (r : ℝ)) ^ r * Real.exp (c ^ 2 / 6) * Real.exp (-c ^ 2 / 6) :=
          mul_le_mul_of_nonneg_right hc2_le (Real.exp_nonneg _)
      _ = (6 * (r : ℝ)) ^ r := by
          rw [mul_assoc, ← Real.exp_add, show c ^ 2 / 6 + -c ^ 2 / 6 = 0 by ring,
            Real.exp_zero, mul_one]

private lemma betaPDFReal_mul_jacobian_le {r K : ℕ} (hr : 1 ≤ r)
    (hK : max (2 * r + 4) 256 ≤ K) {c s : ℝ} (hc : 0 < c)
    (hs_abs : |s| ≤ √(Real.log (K : ℝ)))
    (ht_lt1 : c ^ 2 / ((K : ℝ) + s * √(2 * (K : ℝ))) < 1) :
    betaPDFReal ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
        (c ^ 2 / ((K : ℝ) + s * √(2 * (K : ℝ)))) *
      (c ^ 2 * √(2 * (K : ℝ)) / ((K : ℝ) + s * √(2 * (K : ℝ))) ^ 2) ≤
      ((Real.Gamma ((r : ℝ) / 2))⁻¹ *
        max ((2 / 3 : ℝ) ^ (-(1 / 2 : ℝ))) ((2 : ℝ) ^ ((r : ℝ) / 2 - 1)) *
        (4 * √2) * (6 * (r : ℝ)) ^ r) / √(K : ℝ) := by
  have hKr : 2 * r + 4 ≤ K := (le_max_left _ _).trans hK
  have hK256 : 256 ≤ K := (le_max_right _ _).trans hK
  have hrK : r < K := by omega
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hsqK_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hs_prod_le : |s * √(2 * (K : ℝ))| ≤ (K : ℝ) / 2 :=
    abs_mul_sqrt_two_le_div_two hK256 hs_abs
  let D : ℝ := (K : ℝ) + s * √(2 * (K : ℝ))
  have hD_lb : (K : ℝ) / 2 ≤ D := by dsimp only [D]; linarith [(abs_le.mp hs_prod_le).1]
  have hD_ub : D ≤ 3 * (K : ℝ) / 2 := by dsimp only [D]; linarith [(abs_le.mp hs_prod_le).2]
  have hD_pos : 0 < D := by linarith
  let t : ℝ := c ^ 2 / D
  have ht_pos : 0 < t := div_pos (sq_pos_of_pos hc) hD_pos
  have ht_lb : (2 / 3 : ℝ) * (c ^ 2 / (K : ℝ)) ≤ t := by
    rw [show (2 / 3 : ℝ) * (c ^ 2 / (K : ℝ)) = c ^ 2 / (3 * (K : ℝ) / 2) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg c) hD_pos hD_ub
  have ht_ub : t ≤ 2 * (c ^ 2 / (K : ℝ)) := by
    rw [show 2 * (c ^ 2 / (K : ℝ)) = c ^ 2 / ((K : ℝ) / 2) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) hD_lb
  let α : ℝ := (r : ℝ) / 2
  let β : ℝ := ((K - r : ℕ) : ℝ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hβ_sub1 : (K : ℝ) / 4 ≤ β - 1 := by
    dsimp only [β]; rw [Nat.cast_sub hrK.le]
    linarith [show (2 : ℝ) * r + 4 ≤ K by exact_mod_cast hKr]
  have hpdf_eq : betaPDFReal α β t = (beta α β)⁻¹ * t ^ (α - 1) * (1 - t) ^ (β - 1) := by
    rw [betaPDFReal, ite_eq_left ⟨ht_pos, ht_lt1⟩, one_div]
  have hinv_beta : (beta α β)⁻¹ ≤ (Real.Gamma α)⁻¹ * (K : ℝ) ^ α :=
    (inv_beta_div_two_le hr hrK).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le)
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα_pos).le)
  have h1_sub_t : (1 - t) ^ (β - 1) ≤ Real.exp (-c ^ 2 / 6) := by
    have hrp : (1 - t) ^ (β - 1) ≤ Real.exp (-t * (β - 1)) :=
      (Real.rpow_le_rpow (sub_pos.mpr ht_lt1).le (by linarith [Real.add_one_le_exp (-t)])
        (by linarith)).trans_eq (Real.exp_mul (-t) (β - 1)).symm
    have hprod_ge : c ^ 2 / 6 ≤ t * (β - 1) := by
      calc c ^ 2 / 6 = ((2 / 3 : ℝ) * (c ^ 2 / (K : ℝ))) * ((K : ℝ) / 4) := by
            field_simp [hK_pos.ne']; ring
        _ ≤ t * (β - 1) := mul_le_mul ht_lb hβ_sub1 (by positivity) ht_pos.le
    exact hrp.trans (Real.exp_le_exp.mpr (by linarith))
  let M_r : ℝ := max ((2 / 3 : ℝ) ^ (-(1 / 2 : ℝ))) ((2 : ℝ) ^ ((r : ℝ) / 2 - 1))
  have hM_r_pos : 0 < M_r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hcK_pos : 0 < c ^ 2 / (K : ℝ) := div_pos (sq_pos_of_pos hc) hK_pos
  have ht_pow : t ^ (α - 1) ≤ M_r * (c ^ 2 / (K : ℝ)) ^ (α - 1) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [show α - 1 = -(1 / 2 : ℝ) by dsimp only [α]; norm_num]
      have hanti : t ^ (-(1 / 2 : ℝ)) ≤ ((2 / 3 : ℝ) * (c ^ 2 / (K : ℝ))) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) ht_lb (by norm_num))
      refine hanti.trans ?_
      rw [Real.mul_rpow (by norm_num) hcK_pos.le]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hcK_pos.le _)
    · have hα_ge : 0 ≤ α - 1 := by
        dsimp only [α]; linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr2]
      calc t ^ (α - 1)
          ≤ (2 * (c ^ 2 / (K : ℝ))) ^ (α - 1) := Real.rpow_le_rpow ht_pos.le ht_ub hα_ge
        _ = (2 : ℝ) ^ (α - 1) * (c ^ 2 / (K : ℝ)) ^ (α - 1) :=
            Real.mul_rpow zero_le_two hcK_pos.le
        _ ≤ M_r * (c ^ 2 / (K : ℝ)) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hcK_pos.le _)
  have hjac_le : c ^ 2 * √(2 * (K : ℝ)) / D ^ 2 ≤ 4 * √2 * c ^ 2 / ((K : ℝ) * √(K : ℝ)) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hD_lb 2)).trans_eq (by
        rw [Real.sqrt_mul zero_le_two]; field_simp [hK_pos.ne', hsqK_pos.ne']
        rw [Real.sq_sqrt hK_pos.le]; ring)
  have halg : (K : ℝ) ^ α * (c ^ 2 / (K : ℝ)) ^ (α - 1) *
      (4 * √2 * c ^ 2 / ((K : ℝ) * √(K : ℝ))) = (4 * √2) * c ^ r / √(K : ℝ) := by
    have hK_pow : (K : ℝ) ^ α / (K : ℝ) ^ (α - 1) = (K : ℝ) := by
      rw [← Real.rpow_sub hK_pos, show α - (α - 1) = 1 by ring, Real.rpow_one]
    have hc_pow : (c ^ 2) ^ (α - 1) * c ^ 2 = c ^ r := by
      calc (c ^ 2) ^ (α - 1) * c ^ 2
          = (c ^ 2) ^ α := by rw [← Real.rpow_add_one (sq_pos_of_pos hc).ne', sub_add_cancel]
        _ = (c ^ (2 : ℝ)) ^ ((r : ℝ) / 2) := by
            dsimp only [α]; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = c ^ r := by
            rw [← Real.rpow_mul hc.le, show (2 : ℝ) * ((r : ℝ) / 2) = r by ring, Real.rpow_natCast]
    rw [Real.div_rpow (sq_nonneg c) hK_pos.le,
      show (K : ℝ) ^ α * ((c ^ 2) ^ (α - 1) / (K : ℝ) ^ (α - 1)) *
          (4 * √2 * c ^ 2 / ((K : ℝ) * √(K : ℝ))) =
        ((K : ℝ) ^ α / (K : ℝ) ^ (α - 1)) * ((c ^ 2) ^ (α - 1) * c ^ 2) *
          (4 * √2) / ((K : ℝ) * √(K : ℝ)) by ring, hK_pow, hc_pow]
    field_simp [hK_pos.ne', hsqK_pos.ne']
  rw [hpdf_eq]
  have hprod1 : (beta α β)⁻¹ * t ^ (α - 1) * (1 - t) ^ (β - 1) ≤
      (Real.Gamma α)⁻¹ * (K : ℝ) ^ α * (M_r * (c ^ 2 / (K : ℝ)) ^ (α - 1)) *
        Real.exp (-c ^ 2 / 6) :=
    mul_le_mul (mul_le_mul hinv_beta ht_pow (Real.rpow_nonneg ht_pos.le _) (by positivity))
      h1_sub_t (Real.rpow_nonneg (sub_nonneg.mpr ht_lt1.le) _) (by positivity)
  calc (beta α β)⁻¹ * t ^ (α - 1) * (1 - t) ^ (β - 1) * (c ^ 2 * √(2 * (K : ℝ)) / D ^ 2)
      ≤ ((Real.Gamma α)⁻¹ * (K : ℝ) ^ α * (M_r * (c ^ 2 / (K : ℝ)) ^ (α - 1)) *
          Real.exp (-c ^ 2 / 6)) * (4 * √2 * c ^ 2 / ((K : ℝ) * √(K : ℝ))) :=
        mul_le_mul hprod1 hjac_le (by positivity) (by positivity)
    _ = (Real.Gamma α)⁻¹ * M_r * (4 * √2) * (c ^ r * Real.exp (-c ^ 2 / 6)) / √(K : ℝ) := by
        rw [show ((Real.Gamma α)⁻¹ * (K : ℝ) ^ α * (M_r * (c ^ 2 / (K : ℝ)) ^ (α - 1)) *
            Real.exp (-c ^ 2 / 6)) * (4 * √2 * c ^ 2 / ((K : ℝ) * √(K : ℝ))) =
          (Real.Gamma α)⁻¹ * M_r * Real.exp (-c ^ 2 / 6) *
            ((K : ℝ) ^ α * (c ^ 2 / (K : ℝ)) ^ (α - 1) *
              (4 * √2 * c ^ 2 / ((K : ℝ) * √(K : ℝ)))) by ring, halg]; ring
    _ ≤ ((Real.Gamma α)⁻¹ * M_r * (4 * √2) * (6 * (r : ℝ)) ^ r) / √(K : ℝ) := by
        gcongr; exact pow_mul_exp_neg_sq_div_six_le hr hc

private lemma setIntegral_betaMeasure_inner_eq {K : ℕ} (hK256 : 256 ≤ K) {α β c : ℝ}
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hc : 0 < c) (ψ : ℝ → ℝ) :
    ∫ t in {t ∈ Set.Ioo (0 : ℝ) 1 | |chiNormalScale K c t| ≤ √(Real.log (K : ℝ))},
        ψ (chiNormalScale K c t) ∂(betaMeasure α β) =
      ∫ s in {s ∈ Set.Icc (-√(Real.log (K : ℝ))) (√(Real.log (K : ℝ))) |
          c ^ 2 / ((K : ℝ) + s * √(2 * (K : ℝ))) < 1},
        (c ^ 2 * √(2 * (K : ℝ)) / ((K : ℝ) + s * √(2 * (K : ℝ))) ^ 2) *
          (betaPDFReal α β (c ^ 2 / ((K : ℝ) + s * √(2 * (K : ℝ)))) * ψ s) := by
  have h2K_pos : 0 < √(2 * (K : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))
  let L : ℝ := √(Real.log (K : ℝ))
  let E₁ : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | |chiNormalScale K c t| ≤ L}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_Ioo.inter
    (measurableSet_le (continuous_abs.measurable.comp (measurable_chiNormalScale K c))
      measurable_const)
  let τ : ℝ → ℝ := fun s ↦ c ^ 2 / ((K : ℝ) + s * √(2 * (K : ℝ)))
  let τ' : ℝ → ℝ := fun s ↦ -(c ^ 2 * √(2 * (K : ℝ)) / ((K : ℝ) + s * √(2 * (K : ℝ))) ^ 2)
  let S : Set ℝ := {s ∈ Set.Icc (-L) L | τ s < 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_lt (by fun_prop : Measurable τ) measurable_const)
  have hden_pos : ∀ s ∈ Set.Icc (-L) L, 0 < (K : ℝ) + s * √(2 * (K : ℝ)) := fun s hs ↦ by
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [(abs_le.mp (abs_mul_sqrt_two_le_div_two hK256 (abs_le.mpr hs))).1]
  have hscale_τ : ∀ s ∈ Set.Icc (-L) L, chiNormalScale K c (τ s) = s := fun s hs ↦ by
    have hd := hden_pos s hs
    rw [chiNormalScale_def]; dsimp only [τ]
    field_simp [hc.ne', hd.ne', h2K_pos.ne']; ring
  have himage : τ '' S = E₁ := by
    ext t; constructor
    · rintro ⟨s, ⟨hs_Icc, hs_lt1⟩, rfl⟩
      exact ⟨⟨div_pos (sq_pos_of_pos hc) (hden_pos s hs_Icc), hs_lt1⟩,
        (hscale_τ s hs_Icc).symm ▸ abs_le.mpr hs_Icc⟩
    · rintro ⟨⟨ht0, ht1⟩, hts⟩
      have hτ_eq : τ (chiNormalScale K c t) = t := by
        dsimp only [τ]; rw [chiNormalScale_def]
        field_simp [ht0.ne', h2K_pos.ne', hc.ne']; ring
      exact ⟨chiNormalScale K c t, ⟨abs_le.mp hts, hτ_eq.symm ▸ ht1⟩, hτ_eq⟩
  have hinj : InjOn τ S := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have hd₁ := hden_pos s₁ hs₁.1; have hd₂ := hden_pos s₂ hs₂.1
    dsimp only [τ] at heq; rw [div_eq_div_iff hd₁.ne' hd₂.ne'] at heq
    exact mul_right_cancel₀ h2K_pos.ne' (by linarith [mul_left_cancel₀ (sq_pos_of_pos hc).ne' heq])
  have hderiv : ∀ s ∈ S, HasDerivWithinAt τ (τ' s) S s := fun s hs ↦ by
    have hd := hden_pos s hs.1
    have hlin : HasDerivAt (fun u : ℝ ↦ (K : ℝ) + u * √(2 * (K : ℝ))) (√(2 * (K : ℝ))) s := by
      simpa using ((hasDerivAt_id s).mul_const (√(2 * (K : ℝ)))).const_add (K : ℝ)
    exact (((hasDerivAt_const s (c ^ 2)).fun_div hlin hd.ne').congr_deriv
      (by dsimp only [τ']; ring)).hasDerivWithinAt
  have htransfer : ∫ t in E₁, ψ (chiNormalScale K c t) ∂(betaMeasure α β) =
      ∫ t in E₁, betaPDFReal α β t * ψ (chiNormalScale K c t) := by
    rw [← integral_indicator hE₁_meas, TauCeti.Probability.integral_betaMeasure_eq hα_pos hβ_pos]
    simp_rw [smul_eq_mul]; rw [← integral_indicator hE₁_meas]
    congr 1 with t; by_cases ht : t ∈ E₁ <;> simp [ht]
  rw [htransfer, ← himage, integral_image_eq_integral_abs_deriv_smul hS_meas hderiv hinj]
  refine setIntegral_congr_fun hS_meas fun s hs ↦ ?_
  have hd := hden_pos s hs.1
  simp only [smul_eq_mul, hscale_τ s hs.1, τ']
  rw [abs_neg, abs_of_nonneg (by positivity)]

/-- **Inner Beta integral bound**: for every fixed $r \ge 1$, there exists a constant $C > 0$
depending only on $r$ such that for all $K \ge \max(2r + 4, 256)$ and all $c > 0$, the integral of
$\Phi(s(t))(1 - \Phi(s(t)))$ against $\mathrm{Beta}(r / 2, (K - r) / 2)$ over the inner region
$\{t \in (0, 1) \mid |s(t)| \le \sqrt{\log K}\}$ is at most $C / \sqrt{K}$. -/
theorem exists_setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ), max (2 * r + 4) 256 ≤ K → ∀ (c : ℝ), 0 < c →
      ∫ t in {t ∈ Set.Ioo (0 : ℝ) 1 | |chiNormalScale K c t| ≤ √(Real.log (K : ℝ))},
        cdf (gaussianReal 0 1) (chiNormalScale K c t) *
          (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t))
        ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) ≤ C / √(K : ℝ) := by
  let ψ : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) s * (1 - cdf (gaussianReal 0 1) s)
  let M_r : ℝ := max ((2 / 3 : ℝ) ^ (-(1 / 2 : ℝ))) ((2 : ℝ) ^ ((r : ℝ) / 2 - 1))
  let K_const : ℝ :=
    (Real.Gamma ((r : ℝ) / 2))⁻¹ * M_r * (4 * √2) * (6 * (r : ℝ)) ^ r
  have hr_pos : 0 < (r : ℝ) / 2 := by positivity
  have hM_r_pos : 0 < M_r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hK_const_pos : 0 < K_const := by
    have hΓ : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos hr_pos
    positivity
  have hψ_int_nn : 0 ≤ ∫ s : ℝ, ψ s :=
    integral_nonneg fun s ↦ mul_nonneg (cdf_nonneg _ s) (sub_nonneg.mpr (cdf_le_one _ s))
  refine ⟨K_const * (∫ s : ℝ, ψ s) + 1, by positivity, fun K hK c hc ↦ ?_⟩
  have hKr : 2 * r + 4 ≤ K := (le_max_left _ _).trans hK
  have hK256 : 256 ≤ K := (le_max_right _ _).trans hK
  have hβ_pos : 0 < ((K - r : ℕ) : ℝ) / 2 := sub_div_two_pos (by omega)
  let α : ℝ := (r : ℝ) / 2
  let β : ℝ := ((K - r : ℕ) : ℝ) / 2
  let τ : ℝ → ℝ := fun s ↦ c ^ 2 / ((K : ℝ) + s * √(2 * (K : ℝ)))
  let J : ℝ → ℝ := fun s ↦ c ^ 2 * √(2 * (K : ℝ)) / ((K : ℝ) + s * √(2 * (K : ℝ))) ^ 2
  let S : Set ℝ :=
    {s ∈ Set.Icc (-√(Real.log (K : ℝ))) (√(Real.log (K : ℝ))) | τ s < 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_lt (by fun_prop : Measurable τ) measurable_const)
  rw [setIntegral_betaMeasure_inner_eq hK256 hr_pos hβ_pos hc ψ]
  have hdom_S : IntegrableOn (fun s : ℝ ↦ (K_const / √(K : ℝ)) * ψ s) S volume :=
    (integrable_cdf_gaussianReal_mul_one_sub.const_mul (K_const / √(K : ℝ))).integrableOn
  have hpt_S : ∀ s ∈ S, J s * (betaPDFReal α β (τ s) * ψ s) ≤
      (K_const / √(K : ℝ)) * ψ s := fun s hs ↦ by
    rw [show J s * (betaPDFReal α β (τ s) * ψ s) = (betaPDFReal α β (τ s) * J s) * ψ s by ring]
    exact mul_le_mul_of_nonneg_right
      (betaPDFReal_mul_jacobian_le hr hK hc (abs_le.mpr hs.1) hs.2)
      (mul_nonneg (cdf_nonneg _ s) (sub_nonneg.mpr (cdf_le_one _ s)))
  have hint_S : IntegrableOn (fun s : ℝ ↦ J s * (betaPDFReal α β (τ s) * ψ s)) S volume := by
    have hm_ψ : Measurable ψ :=
      (monotone_cdf (gaussianReal 0 1)).measurable.mul
        (measurable_const.sub (monotone_cdf (gaussianReal 0 1)).measurable)
    have hm_lhs : Measurable (fun s : ℝ ↦ J s * (betaPDFReal α β (τ s) * ψ s)) :=
      (by fun_prop : Measurable J).mul
        (((measurable_betaPDFReal α β).comp (by fun_prop : Measurable τ)).mul hm_ψ)
    refine hdom_S.mono' hm_lhs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with s hs
    have hJ_nn : 0 ≤ J s := by dsimp only [J]; positivity
    have hpdf_nn : 0 ≤ betaPDFReal α β (τ s) :=
      TauCeti.Probability.betaPDFReal_nonneg hr_pos hβ_pos _
    have hψ_nn : 0 ≤ ψ s := mul_nonneg (cdf_nonneg _ s) (sub_nonneg.mpr (cdf_le_one _ s))
    rw [Real.norm_of_nonneg (mul_nonneg hJ_nn (mul_nonneg hpdf_nn hψ_nn))]
    exact hpt_S s hs
  calc ∫ s in S, J s * (betaPDFReal α β (τ s) * ψ s)
      ≤ ∫ s in S, (K_const / √(K : ℝ)) * ψ s :=
        setIntegral_mono_on hint_S hdom_S hS_meas hpt_S
    _ ≤ ∫ s : ℝ, (K_const / √(K : ℝ)) * ψ s :=
        setIntegral_le_integral
          (integrable_cdf_gaussianReal_mul_one_sub.const_mul (K_const / √(K : ℝ)))
          (ae_of_all _ fun s ↦ mul_nonneg (by positivity)
            (mul_nonneg (cdf_nonneg _ s) (sub_nonneg.mpr (cdf_le_one _ s))))
    _ = (K_const * ∫ s : ℝ, ψ s) / √(K : ℝ) := by rw [integral_const_mul, div_mul_eq_mul_div]
    _ ≤ (K_const * (∫ s : ℝ, ψ s) + 1) / √(K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- **Uniform $O(K^{-1/2})$ Gaussian-Beta expectation bound**: for every fixed integer $r \ge 1$,
there exists $C > 0$ depending only on $r$ such that for all $K > r$ and all $c > 0$,
$\int \Phi(s(t))(1 - \Phi(s(t)))\,\mathrm{d}\mathrm{Beta}(r / 2, (K - r) / 2)(t) \le C / \sqrt{K}$,
where $s(t) = (c^2 / t - K) / \sqrt{2K}$. -/
theorem exists_integral_betaMeasure_cdf_gaussianReal_mul_one_sub_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ), r < K → ∀ (c : ℝ), 0 < c →
      ∫ t, cdf (gaussianReal 0 1) (chiNormalScale K c t) *
        (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t))
        ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) ≤ C / √(K : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hI₁⟩ :=
    exists_setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le hr
  let K₀ : ℕ := max (2 * r + 4) 256
  let C : ℝ := max ((1 / 4 : ℝ) * √(K₀ : ℝ)) (C₁ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨C, hC_pos, fun K hrK c hc ↦ ?_⟩
  let α : ℝ := (r : ℝ) / 2
  let β : ℝ := ((K - r : ℕ) : ℝ) / 2
  let μ : Measure ℝ := betaMeasure α β
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasureBeta (by dsimp only [α]; positivity) (sub_div_two_pos hrK)
  let g : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) (chiNormalScale K c t) *
    (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t))
  have hg_int : Integrable g μ :=
    integrable_cdf_comp_mul_one_sub (gaussianReal 0 1) (measurable_chiNormalScale K c)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqK_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
  rcases lt_or_ge K K₀ with hK_lt | hK_ge
  · have hle_quarter : ∫ t, g t ∂μ ≤ 1 / 4 :=
      (integral_mono hg_int (integrable_const _) fun _ ↦ cdf_mul_one_sub_le_quarter _).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hsq_le : √(K : ℝ) ≤ √(K₀ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hK_lt.le)
    calc ∫ t, g t ∂μ
        ≤ ((1 / 4 : ℝ) * √(K : ℝ)) / √(K : ℝ) := by
          simpa only [mul_div_cancel_right₀ _ hsqK_pos.ne'] using hle_quarter
      _ ≤ ((1 / 4 : ℝ) * √(K₀ : ℝ)) / √(K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            hsqK_pos.le
      _ ≤ C / √(K : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hsqK_pos.le
  · let E₁ : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | |chiNormalScale K c t| ≤ √(Real.log (K : ℝ))}
    let E₂ : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | √(Real.log (K : ℝ)) ≤ |chiNormalScale K c t|}
    have hE₁_meas : MeasurableSet E₁ := measurableSet_Ioo.inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_chiNormalScale K c))
        measurable_const)
    have hE₂_meas : MeasurableSet E₂ := measurableSet_Ioo.inter
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_chiNormalScale K c)))
    have hae_le : g ≤ᵐ[μ] E₁.indicator g + E₂.indicator g := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with t ht
      simp only [Pi.add_apply]
      have hg_nn : 0 ≤ g t := mul_nonneg (cdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))
      rcases le_total |chiNormalScale K c t| (√(Real.log (K : ℝ))) with h1 | h2
      · rw [Set.indicator_of_mem (s := E₁) ⟨ht, h1⟩]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hg_nn) t)
      · rw [Set.indicator_of_mem (s := E₂) ⟨ht, h2⟩]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ hg_nn) t)
    have hsplit : ∫ t, g t ∂μ ≤ (∫ t in E₁, g t ∂μ) + ∫ t in E₂, g t ∂μ :=
      (integral_mono_ae hg_int ((hg_int.indicator hE₁_meas).add (hg_int.indicator hE₂_meas))
        hae_le).trans_eq (by
          change ∫ t, (E₁.indicator g t + E₂.indicator g t) ∂μ = _
          rw [integral_add (hg_int.indicator hE₁_meas) (hg_int.indicator hE₂_meas),
            integral_indicator hE₁_meas, integral_indicator hE₂_meas])
    calc ∫ t, g t ∂μ
        ≤ C₁ / √(K : ℝ) + 1 / √(K : ℝ) :=
          hsplit.trans (add_le_add (hI₁ K hK_ge c hc)
            (setIntegral_betaMeasure_cdf_gaussianReal_mul_one_sub_le hr hrK (by omega) c))
      _ = (C₁ + 1) / √(K : ℝ) := (add_div C₁ 1 √(K : ℝ)).symm
      _ ≤ C / √(K : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hsqK_pos.le

private lemma abs_mul_one_sub_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a * (1 - a) - b * (1 - b)| ≤ |a - b| := by
  have h1 : |1 - a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show a * (1 - a) - b * (1 - b) = (a - b) * (1 - a - b) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- Pointwise identity $F_{\chi_k}(c / \sqrt{t}) = F_{\chi_k^2}(c^2 / t)$ for positive degree
$k > 0$, threshold $c \ge 0$, and radial weight $t > 0$. -/
theorem cdf_chiMeasure_one_div_sqrt_eq {k c t : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (ht : 0 < t) :
    cdf (TauCeti.Probability.chiMeasure k 1) (c / √t) =
      cdf (TauCeti.Probability.chiSquaredMeasure k) (c ^ 2 / t) := by
  have hnn : ¬ (c / √t < 0) := not_lt.mpr (div_nonneg hc (Real.sqrt_nonneg t))
  rw [TauCeti.Probability.cdf_chiMeasure_eq hk zero_lt_one, ite_eq_right hnn, div_one, div_pow,
    Real.sq_sqrt ht.le, TauCeti.Probability.cdf_chiSquaredMeasure_eq hk]

/-- Expectation identity between the $\chi_k(c / \sqrt{t})$ and $\chi_k^2(c^2 / t)$ Bernoulli
variances integrated against $\mathrm{Beta}(\alpha, \beta)$ for $k > 0$, $c \ge 0$, and arbitrary
shape parameters $\alpha, \beta \in \mathbb{R}$. -/
theorem integral_betaMeasure_cdf_chiMeasure_mul_one_sub_eq {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (α β : ℝ) :
    ∫ t, cdf (TauCeti.Probability.chiMeasure k 1) (c / √t) *
        (1 - cdf (TauCeti.Probability.chiMeasure k 1) (c / √t)) ∂(betaMeasure α β) =
      ∫ t, cdf (TauCeti.Probability.chiSquaredMeasure k) (c ^ 2 / t) *
        (1 - cdf (TauCeti.Probability.chiSquaredMeasure k) (c ^ 2 / t)) ∂(betaMeasure α β) := by
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with t ht
  rw [cdf_chiMeasure_one_div_sqrt_eq hk hc ht.1]

/-- **Uniform $O(K^{-1/2})$ chi-squared Beta expectation bound**: for every fixed integer $r \ge 1$,
there exists $C > 0$ depending only on $r$ such that for all $K > r$ and all $c > 0$, the integral
of $F_{\chi_K^2}(c^2 / t)(1 - F_{\chi_K^2}(c^2 / t))$ against $\mathrm{Beta}(r / 2, (K - r) / 2)$
is at most $C / \sqrt{K}$. -/
theorem exists_integral_betaMeasure_cdf_chiSquared_mul_one_sub_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ), r < K → ∀ (c : ℝ), 0 < c →
      ∫ t, cdf (TauCeti.Probability.chiSquaredMeasure K) (c ^ 2 / t) *
        (1 - cdf (TauCeti.Probability.chiSquaredMeasure K) (c ^ 2 / t))
        ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) ≤ C / √(K : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hBE⟩ := exists_abs_cdf_chiSquaredMeasure_sub_cdf_gaussianReal_le
  obtain ⟨C₂, hC₂_pos, hBeta⟩ := exists_integral_betaMeasure_cdf_gaussianReal_mul_one_sub_le hr
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun K hrK c hc ↦ ?_⟩
  let μ : Measure ℝ := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by positivity) (sub_div_two_pos hrK)
  let g₁ : ℝ → ℝ := fun t ↦ cdf (TauCeti.Probability.chiSquaredMeasure K) (c ^ 2 / t) *
    (1 - cdf (TauCeti.Probability.chiSquaredMeasure K) (c ^ 2 / t))
  let g₂ : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) (chiNormalScale K c t) *
    (1 - cdf (gaussianReal 0 1) (chiNormalScale K c t))
  have hchi_int : Integrable g₁ μ := integrable_cdf_comp_mul_one_sub _ (by fun_prop)
  have hgauss_int : Integrable g₂ μ :=
    integrable_cdf_comp_mul_one_sub _ (measurable_chiNormalScale K c)
  have hpt : ∀ t : ℝ, g₁ t ≤ g₂ t + C₁ / √(K : ℝ) := fun t ↦ by
    have hdiff := abs_mul_one_sub_sub_le
      (cdf_nonneg (TauCeti.Probability.chiSquaredMeasure K) (c ^ 2 / t))
      (cdf_le_one _ _) (cdf_nonneg (gaussianReal 0 1) (chiNormalScale K c t)) (cdf_le_one _ _)
    have hbe_t : |cdf (TauCeti.Probability.chiSquaredMeasure K) (c ^ 2 / t) -
        cdf (gaussianReal 0 1) (chiNormalScale K c t)| ≤ C₁ / √(K : ℝ) := by
      simpa only [chiNormalScale_def] using hBE K (by omega) (c ^ 2 / t)
    linarith [(le_abs_self (g₁ t - g₂ t)).trans (hdiff.trans hbe_t)]
  calc ∫ t, g₁ t ∂μ
      ≤ ∫ t, (g₂ t + C₁ / √(K : ℝ)) ∂μ :=
        integral_mono hchi_int (hgauss_int.add (integrable_const _)) hpt
    _ = (∫ t, g₂ t ∂μ) + C₁ / √(K : ℝ) := by
        rw [integral_add hgauss_int (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ C₂ / √(K : ℝ) + C₁ / √(K : ℝ) := add_le_add (hBeta K hrK c hc) le_rfl
    _ = (C₁ + C₂) / √(K : ℝ) := by ring

/-- **Uniform $O(K^{-1/2})$ chi Beta expectation bound**: for every fixed integer $r \ge 1$, there
exists $C > 0$ depending only on $r$ such that for all $K > r$ and all $c > 0$, the integral of
$F_{\chi_K}(c / \sqrt{t})(1 - F_{\chi_K}(c / \sqrt{t}))$ against
$\mathrm{Beta}(r / 2, (K - r) / 2)$ is at most $C / \sqrt{K}$. -/
theorem exists_integral_betaMeasure_cdf_chiMeasure_mul_one_sub_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ), r < K → ∀ (c : ℝ), 0 < c →
      ∫ t, cdf (TauCeti.Probability.chiMeasure K 1) (c / √t) *
        (1 - cdf (TauCeti.Probability.chiMeasure K 1) (c / √t))
        ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) ≤ C / √(K : ℝ) := by
  obtain ⟨C, hC_pos, hchi2⟩ := exists_integral_betaMeasure_cdf_chiSquared_mul_one_sub_le hr
  refine ⟨C, hC_pos, fun K hrK c hc ↦ ?_⟩
  rw [integral_betaMeasure_cdf_chiMeasure_mul_one_sub_eq (Nat.cast_pos.mpr (by omega)) hc.le]
  exact hchi2 K hrK c hc

end Papers.arxiv_2603_19907
