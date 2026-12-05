module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_28336.NonparametricClasses
public import Papers.arxiv_2609_28336.ObsCondCoupling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Conditional Bias and Dispersion Lemmas for Nonparametric Classes

This module formalizes the bias and tail/variance inflation lemmas of Appendix D of Ma, Verchand,
Gao, and Samworth (`arXiv:2609.28336v1`) for the conditional observed law `obsCondMeasure M`:

- `rSG`, `rFV`: sub-Gaussian and finite-variance bias rate profiles and monotonicity on $(0, 1]$.
- `bounded_rv_bias` (`lemma:bounded-rv-bias`): conditional mean sandwich on $[a, b]$.
- `sub_gaussian_bias` (`lemma:sub-gaussian-bias`): KL + tail-truncation mean bias and $\psi_2$
  exponential-moment bound $\mathbb{E}[\exp((Y - \mathbb{E}Y)^2 / (16\sigma^2\log(2/p)))] \le 2$.
- `finite_variance_bias` (`lemma:finite-variance-bias`): Cauchy–Schwarz bias and variance inflation
  $\mathrm{Var}(Y) \le \sigma^2 / p$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Bias Rate Profiles `rSG` and `rFV` -/

section BiasProfiles

/-- Sub-Gaussian bias profile $r^{(\mathrm{SG})}(p)$ (`main.tex`, Section 3.1.2). -/
def rSG (p : ℝ) : ℝ :=
  min (Real.sqrt (Real.log 4 * Real.log (1 / p)))
    ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p))))

lemma rSG_def (p : ℝ) :
    rSG p = min (Real.sqrt (Real.log 4 * Real.log (1 / p)))
      ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) := by
  rfl

/-- Finite-variance bias profile $r^{(\mathrm{FV})}(p) = \sqrt{(1-p)/p}$ (`main.tex`,
Section 3.1.2). -/
def rFV (p : ℝ) : ℝ :=
  Real.sqrt ((1 - p) / p)

lemma rFV_def (p : ℝ) : rFV p = Real.sqrt ((1 - p) / p) := by
  rfl

lemma rFV_nonneg (p : ℝ) : 0 ≤ rFV p := by
  rw [rFV_def]; exact Real.sqrt_nonneg _

lemma rFV_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : rFV q ≤ rFV p := by
  rw [rFV_def, rFV_def]
  refine Real.sqrt_le_sqrt ?_
  have hq : 0 < q := hp.trans_le hpq
  rw [div_le_div_iff₀ hq hp]
  nlinarith

lemma rSG_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 ≤ rSG p := by
  rw [rSG_def]
  exact le_min (Real.sqrt_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1)) (by positivity))
      (Real.sqrt_nonneg _))

lemma rSG_one : rSG 1 = 0 := by
  rw [rSG_def]
  simp

private lemma log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp2 : Real.exp (2 : ℝ) < 8 := by
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    calc
      Real.exp (2 : ℝ) = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
      _ < 2.72 ^ 2 := by gcongr
      _ < 8 := by norm_num
  have hlt : (2 : ℝ) < Real.log 8 := by
    rwa [← Real.log_exp 2, Real.log_lt_log_iff (Real.exp_pos 2) (by norm_num)]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Helper: `u ↦ u * √(log (2 / u))` is monotone on `[0, 1]`. -/
lemma mul_sqrt_log_two_div_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    u * Real.sqrt (Real.log (2 / u)) ≤ v * Real.sqrt (Real.log (2 / v)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [zero_mul]
    exact mul_nonneg (hu0.trans huv) (Real.sqrt_nonneg _)
  · have hv_pos : 0 < v := hu_pos.trans_le huv
    have hsq_mono : MonotoneOn (fun x : ℝ ↦ x ^ 2 * Real.log (2 / x)) (Set.Icc u v) := by
      have hderiv : ∀ x ∈ Set.Icc u v,
          HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.log (2 / t))
            (x * (2 * Real.log (2 / x) - 1)) x := fun x hx ↦ by
        have hx_pos : 0 < x := hu_pos.trans_le hx.1
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have hdiv : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) / t) (-2 / x ^ 2) x := by
          have := (hasDerivAt_inv hx_pos.ne').const_mul (2 : ℝ)
          convert this using 1
          · ext t; rw [div_eq_mul_inv]
          · ring
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (2 / t)) (-1 / x) x := by
          convert hdiv.log (div_pos two_pos hx_pos).ne' using 1
          field_simp [hx_pos.ne']
        convert h1.mul h2 using 1
        field_simp [hx_pos.ne']; ring
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx_pos : 0 < x := hu_pos.trans_le hx'.1
      have h2x : (2 : ℝ) ≤ 2 / x := by rw [le_div_iff₀ hx_pos]; linarith [hx'.2.trans hv1]
      have hlog : Real.log 2 ≤ Real.log (2 / x) := Real.log_le_log two_pos h2x
      exact mul_nonneg hx_pos.le (by linarith [log_two_gt_two_thirds])
    have hsqrt_le := Real.sqrt_le_sqrt (hsq_mono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
    rwa [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_pos.le,
      Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv_pos.le] at hsqrt_le

/-- `rSG` is antitone on `(0, 1]`. -/
lemma rSG_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    rSG q ≤ rSG p := by
  have hq : 0 < q := hp.trans_le hpq
  rw [rSG_def, rSG_def]
  refine le_min ?_ ?_
  · refine (min_le_left _ _).trans (Real.sqrt_le_sqrt ?_)
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_div_pos.mpr hq) (one_div_le_one_div_of_le hp hpq)) hlog4
  · refine (min_le_right _ _).trans ?_
    have h1 := mul_sqrt_log_two_div_mono (sub_nonneg.mpr hq1) (by linarith : 1 - q ≤ 1 - p)
      (by linarith)
    have h2 : (11 / (5 * q) : ℝ) ≤ 11 / (5 * p) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have heq_q : (11 * (1 - q) / (5 * q)) * Real.sqrt (Real.log (2 / (1 - q))) =
        (11 / (5 * q)) * ((1 - q) * Real.sqrt (Real.log (2 / (1 - q)))) := by ring
    have heq_p : (11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p))) =
        (11 / (5 * p)) * ((1 - p) * Real.sqrt (Real.log (2 / (1 - p)))) := by ring
    rw [heq_q, heq_p]
    exact mul_le_mul h2 h1
      (mul_nonneg (sub_nonneg.mpr hq1) (Real.sqrt_nonneg _)) (by positivity)

/-- For `p ∈ (0, 9/10]`, the first branch of `rSG p` attains the minimum. -/
lemma rSG_eq_left_of_le_nine_tenths {p : ℝ} (hp0 : 0 < p) (hp9 : p ≤ 9 / 10) :
    rSG p = Real.sqrt (Real.log 4 * Real.log (1 / p)) := by
  rw [rSG_def]
  refine min_eq_left ?_
  have h1p_pos : 0 < 1 - p := by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_inv : Real.log (1 / p) ≤ (1 - p) / p := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp0)
    have heq : 1 / p - 1 = (1 - p) / p := by field_simp [hp0.ne']
    linarith
  have hlog_ratio_nn : 0 ≤ Real.log (2 / (1 - p)) :=
    Real.log_nonneg (by rw [le_div_iff₀ h1p_pos]; linarith)
  have hrhs_sq : ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) ^ 2 =
      ((121 / 25) * (((1 - p) / p) * Real.log (2 / (1 - p)))) * ((1 - p) / p) := by
    rw [mul_pow, Real.sq_sqrt hlog_ratio_nn]; ring
  rw [hrhs_sq]
  have hkey : Real.log 4 ≤ (121 / 25) * (((1 - p) / p) * Real.log (2 / (1 - p))) := by
    rcases le_or_gt p (3 / 10) with hp3 | hp3
    · have hfrac : (7 / 3 : ℝ) ≤ (1 - p) / p := by rw [le_div_iff₀ hp0]; linarith
      have hlog_ge : Real.log 2 ≤ Real.log (2 / (1 - p)) :=
        Real.log_le_log two_pos (by rw [le_div_iff₀ h1p_pos]; linarith)
      have hmul := mul_le_mul hfrac hlog_ge hlog2_pos.le (by positivity)
      rw [hlog4_eq]; linarith
    · have hu_mono : MonotoneOn (fun u : ℝ ↦ u * Real.log (2 / u)) (Set.Icc (1 / 10) (7 / 10)) := by
        have hderiv : ∀ u ∈ Set.Icc (1 / 10 : ℝ) (7 / 10),
            HasDerivAt (fun t : ℝ ↦ t * Real.log (2 / t)) (Real.log (2 / u) - 1) u := fun u hu ↦ by
          have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
          have hdiv : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) / t) (-2 / u ^ 2) u := by
            have := (hasDerivAt_inv hu_pos.ne').const_mul (2 : ℝ)
            convert this using 1
            · ext t; rw [div_eq_mul_inv]
            · ring
          have hlogd : HasDerivAt (fun t : ℝ ↦ Real.log (2 / t)) (-1 / u) u := by
            convert hdiv.log (div_pos two_pos hu_pos).ne' using 1
            field_simp [hu_pos.ne']
          have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
          convert hid.mul hlogd using 1
          field_simp [hu_pos.ne']; ring
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        have hu' := interior_subset hu
        rw [(hderiv u hu').deriv]
        have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu'.1
        have he : Real.exp 1 < 2 / u :=
          (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.72)).trans
            (by rw [lt_div_iff₀ hu_pos]; linarith [hu'.2])
        have hgt : (1 : ℝ) < Real.log (2 / u) := by
          rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by positivity)]
        linarith
      have hle_u := hu_mono ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩
        (show (1 / 10 : ℝ) ≤ 1 - p by linarith)
      dsimp only at hle_u
      rw [show (2 : ℝ) / (1 / 10) = 20 by norm_num] at hle_u
      have hdiv_ge : (1 / 9 : ℝ) * Real.log 20 ≤ ((1 - p) / p) * Real.log (2 / (1 - p)) := by
        have hmul := div_le_div₀ (mul_nonneg h1p_pos.le hlog_ratio_nn) hle_u hp0 hp9
        have hleft : (1 / 10 : ℝ) * Real.log 20 / (9 / 10) = (1 / 9) * Real.log 20 := by ring
        have hright : (1 - p) * Real.log (2 / (1 - p)) / p =
            ((1 - p) / p) * Real.log (2 / (1 - p)) := by ring
        linarith
      have hlog20 : 2 * Real.log 4 ≤ Real.log 20 := by
        have h16 : Real.log 16 = 2 * Real.log 4 := by
          rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        rw [← h16]; exact Real.log_le_log (by norm_num) (by norm_num)
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    Real.log 4 * Real.log (1 / p)
      ≤ Real.log 4 * ((1 - p) / p) := mul_le_mul_of_nonneg_left hlog_inv hlog4_nn
    _ ≤ ((121 / 25) * (((1 - p) / p) * Real.log (2 / (1 - p)))) * ((1 - p) / p) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)

/-- Comparison between `rSG (1 - ε)` and the minimax sub-Gaussian contamination rate. -/
lemma rSG_le_four_mul_rate {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    rSG (1 - ε) ≤
      4 * min (Real.sqrt (Real.log (1 / (1 - ε))))
        ((ε / (1 - ε)) * Real.sqrt (Real.log (1 / ε))) := by
  have hq0 : 0 < 1 - ε := sub_pos.mpr hε1
  have hlog4_le2 : Real.sqrt (Real.log 4) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  refine le_min ?_ ?_
  · rw [rSG_def]
    refine (min_le_left _ _).trans ?_
    rw [Real.sqrt_mul (Real.log_nonneg (by norm_num))]
    exact mul_le_mul_of_nonneg_right (hlog4_le2.trans (by norm_num)) (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · simp [rSG_one]
    · rcases le_or_gt ε (1 / 2) with hεhalf | hεhalf
      · rw [rSG_def]
        refine (min_le_right _ _).trans ?_
        rw [show 1 - (1 - ε) = ε by ring]
        have hlog_le : Real.log (2 / ε) ≤ 2 * Real.log (1 / ε) := by
          have h2le : 2 / ε ≤ (1 / ε) ^ 2 := by
            rw [sq, div_mul_div_comm, one_mul, div_le_div_iff₀ hε_pos (mul_pos hε_pos hε_pos)]
            nlinarith
          have h := Real.log_le_log (div_pos two_pos hε_pos) h2le
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        have hsq_le :
            Real.sqrt (Real.log (2 / ε)) ≤ Real.sqrt 2 * Real.sqrt (Real.log (1 / ε)) := by
          rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hlog_le
        have hcoef : (11 / 5 : ℝ) * Real.sqrt 2 ≤ 4 := by
          have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith
        calc
          (11 * ε / (5 * (1 - ε))) * Real.sqrt (Real.log (2 / ε))
            = (11 / 5) * (ε / (1 - ε)) * Real.sqrt (Real.log (2 / ε)) := by
              field_simp [hq0.ne']
          _ ≤ (11 / 5) * (ε / (1 - ε)) * (Real.sqrt 2 * Real.sqrt (Real.log (1 / ε))) := by gcongr
          _ = ((11 / 5) * Real.sqrt 2) * ((ε / (1 - ε)) * Real.sqrt (Real.log (1 / ε))) := by ring
          _ ≤ 4 * ((ε / (1 - ε)) * Real.sqrt (Real.log (1 / ε))) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
      · rw [rSG_def]
        refine (min_le_left _ _).trans ?_
        have hlog_inv : Real.log (1 / (1 - ε)) ≤ 1 / (1 - ε) := by
          linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hq0)]
        have hlog_eps : 1 - ε ≤ Real.log (1 / ε) := by
          have h := Real.log_le_sub_one_of_pos hε_pos
          have hinv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
          linarith
        have hsq1 : Real.sqrt (Real.log (1 / (1 - ε))) ≤ 1 / Real.sqrt (1 - ε) := by
          calc
            Real.sqrt (Real.log (1 / (1 - ε))) ≤ Real.sqrt (1 / (1 - ε)) :=
              Real.sqrt_le_sqrt hlog_inv
            _ = 1 / Real.sqrt (1 - ε) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have hsq2 : Real.sqrt (1 - ε) ≤ Real.sqrt (Real.log (1 / ε)) := Real.sqrt_le_sqrt hlog_eps
        have h1 : 1 / Real.sqrt (1 - ε) ≤ 2 * (ε / (1 - ε)) * Real.sqrt (1 - ε) := by
          have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr hq0
          have hsq : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt hq0.le
          have heq : 2 * (ε / (1 - ε)) * Real.sqrt (1 - ε) = 2 * ε / Real.sqrt (1 - ε) := by
            field_simp [hsq_pos.ne', hq0.ne']
            nlinarith
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) hsq_pos.le
        rw [Real.sqrt_mul (Real.log_nonneg (by norm_num))]
        calc
          Real.sqrt (Real.log 4) * Real.sqrt (Real.log (1 / (1 - ε)))
            ≤ 2 * (1 / Real.sqrt (1 - ε)) :=
              mul_le_mul hlog4_le2 hsq1 (Real.sqrt_nonneg _) zero_le_two
          _ ≤ 2 * (2 * (ε / (1 - ε)) * Real.sqrt (1 - ε)) := by gcongr
          _ ≤ 2 * (2 * (ε / (1 - ε)) * Real.sqrt (Real.log (1 / ε))) := by gcongr
          _ = 4 * ((ε / (1 - ε)) * Real.sqrt (Real.log (1 / ε))) := by ring

end BiasProfiles

/-! ### Bounded Random Variables Bias (`lemma:bounded-rv-bias`) -/

section BoundedBias

/-- Lemma `lemma:bounded-rv-bias`: for `P ∈ pBd θ a b` and `M ∈ mnar P` with `p = M(ℝ)`,
`p * E[Z | Z ≠ ★] + (1 - p) * a ≤ θ ≤ p * E[Z | Z ≠ ★] + (1 - p) * b`. -/
theorem bounded_rv_bias {θ a b : ℝ} {P : Measure ℝ} (hP : P ∈ pBd θ a b)
    {M : Measure RStar} (hM : M ∈ mnar P) :
    let p := M.real (RStar.ofReal '' Set.univ)
    p * (∫ x, x ∂obsCondMeasure M) + (1 - p) * a ≤ θ ∧
      θ ≤ p * (∫ x, x ∂obsCondMeasure M) + (1 - p) * b := by
  intro p
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := M) (s := RStar.ofReal '' Set.univ)) with
    hp0 | hp_pos
  · have hθ : θ ∈ Set.Icc a b := mem_pBd_mean_mem_Icc hP
    have hp_eq : p = 0 := hp0.symm
    rw [hp_eq]
    simp [hθ.1, hθ.2]
  · rw [mem_pBd_iff] at hP
    rcases hP with ⟨hPprob, hsupp, hmean⟩
    rw [mnar_def] at hM
    rcases hM with ⟨γ, hγ, hfst, rfl⟩
    have haeP : ∀ᵐ x ∂P, x ∈ Set.Icc a b := by rw [ae_iff]; exact hsupp
    have hintP : Integrable id P := Integrable.of_mem_Icc a b measurable_id.aemeasurable haeP
    have hsplit := mnar_split_integral hfst hp_pos hintP
    have haeγ : ∀ᵐ q : ℝ × Bool ∂γ, q.1 ∈ Set.Icc a b := by
      have hnull : γ (Prod.fst ⁻¹' (Set.Icc a b)ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst measurableSet_Icc.compl, hfst, hsupp]
      rwa [ae_iff]
    have hintγ : IntegrableOn (fun q : ℝ × Bool ↦ q.1)
        ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) γ :=
      ((hfst ▸ hintP).comp_measurable measurable_fst).integrableOn
    have hfalse_meas : γ.real ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) = 1 - p :=
      mnar_gamma_measureReal_false
    have hlo : (1 - p) * a ≤ ∫ q in (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool), q.1 ∂γ := by
      have h := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top γ _))
        hintγ (ae_restrict_of_ae (haeγ.mono fun q hq ↦ hq.1))
      simpa [setIntegral_const, smul_eq_mul, hfalse_meas] using h
    have hhi : ∫ q in (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool), q.1 ∂γ ≤ (1 - p) * b := by
      have h := setIntegral_mono_ae_restrict hintγ
        (integrableOn_const (hs := measure_ne_top γ _))
        (ae_restrict_of_ae (haeγ.mono fun q hq ↦ hq.2))
      simpa [setIntegral_const, smul_eq_mul, hfalse_meas] using h
    dsimp only [id_eq] at hsplit
    rw [hmean] at hsplit
    exact ⟨by linarith, by linarith⟩

end BoundedBias

/-! ### Sub-Gaussian Random Variables Bias and $\psi_2$-Moment (`lemma:sub-gaussian-bias`) -/

section SubGaussianBias

private lemma klDiv_obsCondMeasure_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    klDiv (obsCondMeasure M) P ≤
      ENNReal.ofReal (Real.log (1 / M.real (RStar.ofReal '' Set.univ))) := by
  let p := M.real (RStar.ofReal '' Set.univ)
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  have hp1 : p ≤ 1 := measureReal_le_one
  have hac : obsCondMeasure M ≪ P := obsCondMeasure_absolutelyContinuous hM
  have hrn_toReal_le : ∀ᵐ x ∂P, ((obsCondMeasure M).rnDeriv P x).toReal ≤ 1 / p := by
    refine (rnDeriv_obsCondMeasure_le hM hp).mono fun x hx ↦ ?_
    have hinv_ne : (ENNReal.ofReal p)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp)
    have h1 := ENNReal.toReal_mono hinv_ne hx
    rwa [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, inv_eq_one_div] at h1
  have hkl_le : ∀ᵐ x ∂P,
      klFun ((obsCondMeasure M).rnDeriv P x).toReal ≤
        ((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1 -
          ((obsCondMeasure M).rnDeriv P x).toReal := by
    refine hrn_toReal_le.mono fun x hx ↦ ?_
    set r := ((obsCondMeasure M).rnDeriv P x).toReal with hr_def
    have hr0 : 0 ≤ r := by rw [hr_def]; exact ENNReal.toReal_nonneg
    rw [klFun_apply]
    rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
    · rw [← hr_eq0]; simp
    · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos hx) hr_pos.le
      linarith
  have hrn_int : Integrable (fun x ↦ ((obsCondMeasure M).rnDeriv P x).toReal) P :=
    Measure.integrable_toReal_rnDeriv
  have hrn_integral : ∫ x, ((obsCondMeasure M).rnDeriv P x).toReal ∂P = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hrhs1_int : Integrable
      (fun x ↦ ((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1) P :=
    (hrn_int.mul_const _).add (integrable_const 1)
  have hrhs_int : Integrable
      (fun x ↦ ((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1 -
        ((obsCondMeasure M).rnDeriv P x).toReal) P :=
    hrhs1_int.sub hrn_int
  have hrhs_nn : 0 ≤ᵐ[P] fun x ↦ ((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1 -
      ((obsCondMeasure M).rnDeriv P x).toReal :=
    hkl_le.mono fun x hx ↦ (klFun_nonneg ENNReal.toReal_nonneg).trans hx
  have hrhs_integral : ∫ x, (((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1 -
      ((obsCondMeasure M).rnDeriv P x).toReal) ∂P = Real.log (1 / p) := by
    rw [integral_sub hrhs1_int hrn_int,
      integral_add (hrn_int.mul_const _) (integrable_const 1),
      integral_mul_const, hrn_integral, integral_const, probReal_univ, smul_eq_mul]
    ring
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    ∫⁻ x, ENNReal.ofReal (klFun ((obsCondMeasure M).rnDeriv P x).toReal) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal (((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1 -
          ((obsCondMeasure M).rnDeriv P x).toReal) ∂P :=
        lintegral_mono_ae (hkl_le.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal (∫ x, (((obsCondMeasure M).rnDeriv P x).toReal * Real.log (1 / p) + 1 -
          ((obsCondMeasure M).rnDeriv P x).toReal) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn).symm
    _ = ENNReal.ofReal (Real.log (1 / p)) := by rw [hrhs_integral]

private lemma sub_gaussian_bias_mean_kl {θ σ : ℝ} (hσ : 0 < σ) {P : Measure ℝ}
    (hP : P ∈ pSg θ σ) {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    |∫ y, y ∂obsCondMeasure M - θ| ≤ σ * Real.sqrt (Real.log 4 * Real.log (1 / p)) := by
  intro p
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  have hp1 : p ≤ 1 := measureReal_le_one
  have hP' := hP
  rw [mem_pSg_iff] at hP'
  rcases hP' with ⟨hPprob, hintP, hmeanP, -, -⟩
  have hsg := hasSubgaussianMGF_of_mem_pSg hσ hP
  have hint_nu : Integrable (fun x : ℝ ↦ x) (obsCondMeasure M) :=
    integrable_obsCondMeasure_of_integrable hM hp hintP
  have hkl := klDiv_obsCondMeasure_le hM hp
  have hvar : ∀ t : ℝ,
      t * (∫ y, y ∂obsCondMeasure M - θ) ≤
        Real.log (1 / p) + Real.log 2 * σ ^ 2 * t ^ 2 / 2 := by
    intro t
    have hf_int : Integrable (fun x : ℝ ↦ t * (x - θ)) (obsCondMeasure M) :=
      (hint_nu.sub (integrable_const θ)).const_mul t
    have hef_int : Integrable (fun x : ℝ ↦ Real.exp (t * (x - θ))) P :=
      hsg.integrable_exp_mul t
    have hle_enn : ENNReal.ofReal
        (∫ x, t * (x - θ) ∂obsCondMeasure M - Real.log (∫ x, Real.exp (t * (x - θ)) ∂P)) ≤
        ENNReal.ofReal (Real.log (1 / p)) :=
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int).trans hkl
    have hlog_nn : 0 ≤ Real.log (1 / p) := Real.log_nonneg (one_le_one_div hp hp1)
    have hle_real : ∫ x, t * (x - θ) ∂obsCondMeasure M -
        Real.log (∫ x, Real.exp (t * (x - θ)) ∂P) ≤ Real.log (1 / p) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_ofReal hlog_nn] at h
      exact le_trans (le_max_left _ 0) (by simpa [ENNReal.toReal_ofReal'] using h)
    have hint_t : ∫ x, t * (x - θ) ∂obsCondMeasure M = t * (∫ y, y ∂obsCondMeasure M - θ) := by
      rw [integral_const_mul, integral_sub hint_nu (integrable_const θ), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hmgf_le : ∫ x, Real.exp (t * (x - θ)) ∂P ≤
        Real.exp (Real.log 2 * σ ^ 2 * t ^ 2 / 2) := by
      have h := hsg.mgf_le t
      rw [mgf] at h
      exact h
    have hmgf_pos : 0 < ∫ x, Real.exp (t * (x - θ)) ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hef_int]
      have hsupp : Function.support (fun x : ℝ ↦ Real.exp (t * (x - θ))) = Set.univ := by
        ext x; simp [(Real.exp_pos _).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    have hlog_mgf : Real.log (∫ x, Real.exp (t * (x - θ)) ∂P) ≤
        Real.log 2 * σ ^ 2 * t ^ 2 / 2 := by
      have h := Real.log_le_log hmgf_pos hmgf_le
      rwa [Real.log_exp] at h
    rw [hint_t] at hle_real
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rcases eq_or_lt_of_le hp1 with hp_eq1 | hp_lt1
  · have hzero : ∫ y, y ∂obsCondMeasure M - θ = 0 := by
      by_contra hne
      set d := ∫ y, y ∂obsCondMeasure M - θ
      have ht := hvar (d / (Real.log 2 * σ ^ 2))
      rw [hp_eq1, div_one, Real.log_one, zero_add] at ht
      have hden_pos : 0 < Real.log 2 * σ ^ 2 := by positivity
      have hlhs : d / (Real.log 2 * σ ^ 2) * d = d ^ 2 / (Real.log 2 * σ ^ 2) := by ring
      have hrhs : Real.log 2 * σ ^ 2 * (d / (Real.log 2 * σ ^ 2)) ^ 2 / 2 =
          d ^ 2 / (2 * (Real.log 2 * σ ^ 2)) := by field_simp [hden_pos.ne']
      rw [hlhs, hrhs] at ht
      have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hne
      have hlt : d ^ 2 / (2 * (Real.log 2 * σ ^ 2)) < d ^ 2 / (Real.log 2 * σ ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) hden_pos]; nlinarith
      linarith
    rw [hzero, abs_zero]; positivity
  · have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp hp_lt1)
    let t0 : ℝ := σ⁻¹ * Real.sqrt (2 * Real.log (1 / p) / Real.log 2)
    have ht0_pos : 0 < t0 := by positivity
    have hquad : Real.log (1 / p) + Real.log 2 * σ ^ 2 * t0 ^ 2 / 2 =
        t0 * (σ * Real.sqrt (Real.log 4 * Real.log (1 / p))) := by
      have ht0_sq : t0 ^ 2 = σ⁻¹ ^ 2 * (2 * Real.log (1 / p) / Real.log 2) := by
        dsimp [t0]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hlhs : Real.log (1 / p) + Real.log 2 * σ ^ 2 * t0 ^ 2 / 2 =
          2 * Real.log (1 / p) := by rw [ht0_sq]; field_simp [hσ.ne', hlog2_pos.ne']; ring
      have hrhs : t0 * (σ * Real.sqrt (Real.log 4 * Real.log (1 / p))) =
          2 * Real.log (1 / p) := by
        dsimp [t0]
        rw [hlog4_eq, show σ⁻¹ * Real.sqrt (2 * Real.log (1 / p) / Real.log 2) *
            (σ * Real.sqrt (2 * Real.log 2 * Real.log (1 / p))) =
            (σ⁻¹ * σ) * (Real.sqrt (2 * Real.log (1 / p) / Real.log 2) *
              Real.sqrt (2 * Real.log 2 * Real.log (1 / p))) by ring,
          inv_mul_cancel₀ hσ.ne', one_mul, ← Real.sqrt_mul (by positivity)]
        have hmul : 2 * Real.log (1 / p) / Real.log 2 * (2 * Real.log 2 * Real.log (1 / p)) =
            (2 * Real.log (1 / p)) ^ 2 := by field_simp [hlog2_pos.ne']
        rw [hmul, Real.sqrt_sq (by positivity)]
      rw [hlhs, hrhs]
    rw [abs_le]
    constructor
    · have h := hvar (-t0)
      rw [neg_sq, hquad] at h
      exact le_of_mul_le_mul_left (by linarith) ht0_pos
    · have h := hvar t0
      rw [hquad] at h
      exact le_of_mul_le_mul_left h ht0_pos

private lemma pSg_tail_prob {θ σ : ℝ} {P : Measure ℝ} (hP : P ∈ pSg θ σ)
    {s : ℝ} (hs : 0 ≤ s) :
    P {x : ℝ | s ≤ |x - θ|} ≤ ENNReal.ofReal (2 * Real.exp (-(s / σ) ^ 2)) := by
  rw [mem_pSg_iff] at hP
  rcases hP with ⟨hPprob, -, -, horlicz, hle2⟩
  have hsub : {x : ℝ | s ≤ |x - θ|} ⊆
      {x : ℝ | Real.exp ((s / σ) ^ 2) ≤ Real.exp (((x - θ) / σ) ^ 2)} := by
    intro x hx
    change Real.exp ((s / σ) ^ 2) ≤ Real.exp (((x - θ) / σ) ^ 2)
    refine Real.exp_le_exp.mpr ?_
    rw [div_pow, div_pow, ← sq_abs (x - θ)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hx 2) (sq_nonneg σ)
  have hexp_pos : 0 < Real.exp ((s / σ) ^ 2) := Real.exp_pos _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun x ↦ (Real.exp_pos _).le)
    horlicz (Real.exp ((s / σ) ^ 2))
  have hreal_le : P.real {x : ℝ | Real.exp ((s / σ) ^ 2) ≤ Real.exp (((x - θ) / σ) ^ 2)} ≤
      2 * Real.exp (-(s / σ) ^ 2) := by
    calc
      P.real {x : ℝ | Real.exp ((s / σ) ^ 2) ≤ Real.exp (((x - θ) / σ) ^ 2)}
        ≤ 2 / Real.exp ((s / σ) ^ 2) := (le_div_iff₀' hexp_pos).mpr (hmarkov.trans hle2)
      _ = 2 * Real.exp (-(s / σ) ^ 2) := by rw [div_eq_mul_inv, ← Real.exp_neg]
  calc
    P {x : ℝ | s ≤ |x - θ|}
      ≤ P {x : ℝ | Real.exp ((s / σ) ^ 2) ≤ Real.exp (((x - θ) / σ) ^ 2)} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {x : ℝ | Real.exp ((s / σ) ^ 2) ≤ Real.exp (((x - θ) / σ) ^ 2)}) :=
        (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(s / σ) ^ 2)) := ENNReal.ofReal_le_ofReal hreal_le

private lemma lintegral_Ioi_exp_neg_sq_div_le {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-(s / σ) ^ 2)) ≤
      ENNReal.ofReal ((σ ^ 2 / (2 * t)) * Real.exp (-(t / σ) ^ 2)) := by
  let F : ℝ → ℝ := fun s ↦ -(σ ^ 2 / (2 * t)) * Real.exp (-(s / σ) ^ 2)
  let g : ℝ → ℝ := fun s ↦ (s / t) * Real.exp (-(s / σ) ^ 2)
  have hF_deriv : ∀ s ∈ Set.Ici t, HasDerivAt F (g s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / σ) ^ 2) (-(2 * s / σ ^ 2)) s := by
      have hd : HasDerivAt (fun u : ℝ ↦ (u / σ) ^ 2) (2 * (s / σ) * (1 / σ)) s := by
        simpa [one_div] using ((hasDerivAt_id s).div_const σ).fun_pow 2
      convert hd.neg using 1; ring
    convert (h1.exp).const_mul (-(σ ^ 2 / (2 * t))) using 1
    dsimp [g]; field_simp [hσ.ne', ht.ne']
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -(s / σ) ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_div_const hσ))
    simpa [F] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(σ ^ 2 / (2 * t)))
  have hg_nn : ∀ s ∈ Set.Ioi t, 0 ≤ g s := fun s hs ↦ by
    have hs0 : 0 < s := ht.trans hs; dsimp [g]; positivity
  have hg_int : IntegrableOn g (Set.Ioi t) :=
    integrableOn_Ioi_deriv_of_nonneg (hF_deriv t le_rfl).continuousAt.continuousWithinAt
      (fun s hs ↦ hF_deriv s hs.le) hg_nn hF_tendsto
  have hg_val : ∫ s in Set.Ioi t, g s = (σ ^ 2 / (2 * t)) * Real.exp (-(t / σ) ^ 2) := by
    simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hg_nn hF_tendsto
  calc
    ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-(s / σ) ^ 2))
      ≤ ∫⁻ s in Set.Ioi t, ENNReal.ofReal (g s) := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ s / t := (one_le_div ht).mpr hs.le
        dsimp [g]
        calc
          Real.exp (-(s / σ) ^ 2) = 1 * Real.exp (-(s / σ) ^ 2) := (one_mul _).symm
          _ ≤ (s / t) * Real.exp (-(s / σ) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ENNReal.ofReal (∫ s in Set.Ioi t, g s) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem measurableSet_Ioi
          hg_nn)).symm
    _ = ENNReal.ofReal ((σ ^ 2 / (2 * t)) * Real.exp (-(t / σ) ^ 2)) := by rw [hg_val]

private lemma sub_gaussian_bias_mean_tail {θ σ : ℝ} (hσ : 0 < σ) {P : Measure ℝ}
    (hP : P ∈ pSg θ σ) {M : Measure RStar} (hM : M ∈ mnar P)
    (hp0 : 0 < M.real (RStar.ofReal '' Set.univ))
    (hp1 : M.real (RStar.ofReal '' Set.univ) < 1) :
    let p := M.real (RStar.ofReal '' Set.univ)
    |∫ y, y ∂obsCondMeasure M - θ| ≤
      σ * ((1 - p) / p) *
        (2 * Real.sqrt (Real.log (2 / (1 - p))) +
          1 / (2 * Real.sqrt (Real.log (2 / (1 - p))))) := by
  intro p
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have hP' := hP
  rw [mem_pSg_iff] at hP'
  rcases hP' with ⟨hPprob, hintP, hmeanP, -, -⟩
  rw [mnar_def] at hM
  rcases hM with ⟨γ, hγ, hfst, rfl⟩
  have hintP' : Integrable (fun x : ℝ ↦ x) P := hintP
  have hint_sub : Integrable (fun x : ℝ ↦ x - θ) P := hintP'.sub (integrable_const θ)
  have hsplit := mnar_split_integral hfst hp0 hint_sub
  dsimp only at hsplit
  have hmean0 : ∫ x, x - θ ∂P = 0 := by
    rw [integral_sub hintP' (integrable_const θ), hmeanP, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hnu_sub : ∫ x, x - θ ∂obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) =
      ∫ y, y ∂obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) - θ := by
    have hM' : (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) ∈ mnar P := by
      rw [mnar_def]; exact ⟨γ, hγ, hfst, rfl⟩
    have : IsProbabilityMeasure (obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2)) :=
      isProbabilityMeasure_obsCondMeasure _ hp0
    have hint_nu : Integrable (fun x : ℝ ↦ x)
        (obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2)) :=
      integrable_obsCondMeasure_of_integrable hM' hp0 hintP'
    rw [integral_sub hint_nu (integrable_const θ),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hmean0, hnu_sub] at hsplit
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_pos : 0 < Real.log (2 / (1 - p)) :=
    Real.log_pos (by rw [lt_div_iff₀ h1p_pos]; linarith)
  let t : ℝ := σ * Real.sqrt (Real.log (2 / (1 - p)))
  have ht_pos : 0 < t := mul_pos hσ (Real.sqrt_pos.mpr hlog_pos)
  have hexp_t : Real.exp (-(t / σ) ^ 2) = (1 - p) / 2 := by
    have htsq : (t / σ) ^ 2 = Real.log (2 / (1 - p)) := by
      dsimp [t]; rw [mul_div_cancel_left₀ _ hσ.ne', Real.sq_sqrt hlog_pos.le]
    rw [htsq, Real.exp_neg, Real.exp_log (div_pos two_pos h1p_pos), inv_div]
  let Fset : Set (ℝ × Bool) := (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)
  have hF_meas : MeasurableSet Fset := MeasurableSet.univ.prod (.singleton false)
  have hF_real : γ.real Fset = 1 - p := mnar_gamma_measureReal_false
  have hp_abs : p * |∫ y, y ∂obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) - θ| ≤
      ∫ q in Fset, |q.1 - θ| ∂γ := by
    have hneg : p * (∫ y, y ∂obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) - θ) =
        -(∫ q in Fset, (q.1 - θ) ∂γ) := by linarith
    have habs : |p * (∫ y, y ∂obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) - θ)| =
        |∫ q in Fset, (q.1 - θ) ∂γ| := by rw [hneg, abs_neg]
    rw [abs_mul, abs_of_pos hp0] at habs
    rw [habs]
    exact abs_integral_le_integral_abs
  have hm_gt : MeasurableSet {x : ℝ | t < |x - θ|} :=
    (continuous_abs.measurable.comp (measurable_id.sub_const θ)) measurableSet_Ioi
  let g : ℝ → ℝ := ({x : ℝ | t < |x - θ|}).indicator (fun x ↦ |x - θ|)
  have htail_bound : ∫ x in {x : ℝ | t < |x - θ|}, |x - θ| ∂P ≤
      2 * t * Real.exp (-(t / σ) ^ 2) + (σ ^ 2 / t) * Real.exp (-(t / σ) ^ 2) := by
    have hg_meas : Measurable g :=
      (continuous_abs.measurable.comp (measurable_id.sub_const θ)).indicator hm_gt
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
    have hg_int : Integrable g P := hint_sub.abs.indicator hm_gt
    have hlc := lintegral_eq_lintegral_meas_lt P (ae_of_all P hg_nn) hg_meas.aemeasurable
    have hlint_le : ∫⁻ x, ENNReal.ofReal (g x) ∂P ≤
        ENNReal.ofReal
          (2 * t * Real.exp (-(t / σ) ^ 2) + (σ ^ 2 / t) * Real.exp (-(t / σ) ^ 2)) := by
      rw [hlc, (Set.Ioc_union_Ioi_eq_Ioi ht_pos.le).symm,
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
      have hpart1 : ∫⁻ s in Set.Ioc (0 : ℝ) t, P {x | s < g x} ≤
          ENNReal.ofReal (2 * t * Real.exp (-(t / σ) ^ 2)) := by
        calc
          ∫⁻ s in Set.Ioc (0 : ℝ) t, P {x | s < g x}
            ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (2 * Real.exp (-(t / σ) ^ 2)) := by
              refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
              have hsub : {x : ℝ | s < g x} ⊆ {x : ℝ | t ≤ |x - θ|} := by
                intro x hx; by_contra hlt
                change ¬ t ≤ |x - θ| at hlt; push Not at hlt
                have hg0 : g x = 0 := Set.indicator_of_notMem (not_lt.mpr hlt.le) _
                change s < g x at hx; linarith [hs.1]
              exact (measure_mono hsub).trans (pSg_tail_prob hP ht_pos.le)
          _ = ENNReal.ofReal (2 * Real.exp (-(t / σ) ^ 2)) * ENNReal.ofReal (t - 0) := by
              rw [setLIntegral_const, Real.volume_Ioc]
          _ = ENNReal.ofReal (2 * t * Real.exp (-(t / σ) ^ 2)) := by
              rw [sub_zero, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hpart2 : ∫⁻ s in Set.Ioi t, P {x | s < g x} ≤
          ENNReal.ofReal ((σ ^ 2 / t) * Real.exp (-(t / σ) ^ 2)) := by
        calc
          ∫⁻ s in Set.Ioi t, P {x | s < g x}
            ≤ ∫⁻ s in Set.Ioi t, ENNReal.ofReal (2 * Real.exp (-(s / σ) ^ 2)) := by
              refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
              have hsub : {x : ℝ | s < g x} ⊆ {x : ℝ | s ≤ |x - θ|} := by
                intro x hx; change s < g x at hx; dsimp only [g] at hx
                by_cases hmem : x ∈ {x : ℝ | t < |x - θ|}
                · rw [Set.indicator_of_mem hmem] at hx; exact hx.le
                · rw [Set.indicator_of_notMem hmem] at hx; linarith [ht_pos.trans hs]
              exact (measure_mono hsub).trans (pSg_tail_prob hP (ht_pos.trans hs).le)
          _ = ENNReal.ofReal 2 * ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-(s / σ) ^ 2)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact setLIntegral_congr_fun measurableSet_Ioi
                fun s _ ↦ ENNReal.ofReal_mul zero_le_two
          _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((σ ^ 2 / (2 * t)) * Real.exp (-(t / σ) ^ 2)) := by
              gcongr; exact lintegral_Ioi_exp_neg_sq_div_le hσ ht_pos
          _ = ENNReal.ofReal ((σ ^ 2 / t) * Real.exp (-(t / σ) ^ 2)) := by
              rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
      exact (add_le_add hpart1 hpart2).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    rw [← integral_indicator hm_gt]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all P hg_nn)] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hF_bound : ∫ q in Fset, |q.1 - θ| ∂γ ≤
      t * (1 - p) + ∫ x in {x : ℝ | t < |x - θ|}, |x - θ| ∂P := by
    have hcomp_abs : Integrable (fun q : ℝ × Bool ↦ |q.1 - θ|) γ :=
      (hfst ▸ hint_sub.abs).comp_measurable measurable_fst
    have hcomp_g : Integrable (fun q : ℝ × Bool ↦ g q.1) γ :=
      (hfst ▸ hint_sub.abs.indicator hm_gt).comp_measurable measurable_fst
    have hpt : ∀ q : ℝ × Bool, |q.1 - θ| ≤ t + g q.1 := fun q ↦ by
      by_cases h : t < |q.1 - θ|
      · have : g q.1 = |q.1 - θ| := Set.indicator_of_mem h _; linarith
      · have : g q.1 = 0 := Set.indicator_of_notMem h _; linarith
    have h1 := setIntegral_mono_on hcomp_abs.integrableOn
      ((integrableOn_const (hs := measure_ne_top γ _)).add hcomp_g.integrableOn) hF_meas
      fun q _ ↦ hpt q
    dsimp only [Pi.add_apply] at h1
    rw [integral_add (integrableOn_const (hs := measure_ne_top γ _)) hcomp_g.integrableOn,
      setIntegral_const, smul_eq_mul, hF_real, mul_comm (1 - p) t] at h1
    have h2 : ∫ q in Fset, g q.1 ∂γ ≤ ∫ q : ℝ × Bool, g q.1 ∂γ :=
      setIntegral_le_integral hcomp_g (ae_of_all γ fun q ↦
        Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) q.1)
    have h3 : ∫ q : ℝ × Bool, g q.1 ∂γ = ∫ x in {x : ℝ | t < |x - θ|}, |x - θ| ∂P := by
      have hg_ae : AEStronglyMeasurable g (γ.map Prod.fst) :=
        hfst ▸ (hint_sub.abs.indicator hm_gt).aestronglyMeasurable
      rw [← integral_map measurable_fst.aemeasurable hg_ae, hfst, integral_indicator hm_gt]
    linarith
  have hcombined : p * |∫ y, y ∂obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) - θ| ≤
      σ * (1 - p) * (2 * Real.sqrt (Real.log (2 / (1 - p))) +
        1 / (2 * Real.sqrt (Real.log (2 / (1 - p))))) := by
    have hrhs_eq : t * (1 - p) + (2 * t * Real.exp (-(t / σ) ^ 2) +
        (σ ^ 2 / t) * Real.exp (-(t / σ) ^ 2)) =
        σ * (1 - p) * (2 * Real.sqrt (Real.log (2 / (1 - p))) +
          1 / (2 * Real.sqrt (Real.log (2 / (1 - p))))) := by
      rw [hexp_t]; dsimp [t]
      have hsq_ne : Real.sqrt (Real.log (2 / (1 - p))) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp [hσ.ne', hsq_ne]; ring
    linarith
  rw [show σ * ((1 - p) / p) * (2 * Real.sqrt (Real.log (2 / (1 - p))) +
      1 / (2 * Real.sqrt (Real.log (2 / (1 - p))))) =
      (σ * (1 - p) * (2 * Real.sqrt (Real.log (2 / (1 - p))) +
        1 / (2 * Real.sqrt (Real.log (2 / (1 - p)))))) / p by ring]
  exact (le_div_iff₀' hp0).mpr hcombined

private lemma lintegral_exp_sq_centered_theta_le_two {θ σ : ℝ} (hσ : 0 < σ) {P : Measure ℝ}
    (hP : P ∈ pSg θ σ) {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let c₁ := σ * Real.sqrt (6 * Real.log (2 / p))
    ∫⁻ y, ENNReal.ofReal (Real.exp (((y - θ) / c₁) ^ 2)) ∂obsCondMeasure M ≤ 2 := by
  intro p c₁
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  have hp1 : p ≤ 1 := measureReal_le_one
  have hlog2p_ge : Real.log 2 ≤ Real.log (2 / p) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hp]; linarith)
  have hlog2p_pos : 0 < Real.log (2 / p) := (Real.log_pos one_lt_two).trans_le hlog2p_ge
  have hc1_pos : 0 < c₁ := by positivity
  have hc1_sq : c₁ ^ 2 = 6 * σ ^ 2 * Real.log (2 / p) := by
    dsimp [c₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  let ν₀ := obsCondMeasure M
  let h : ℝ → ℝ := fun y ↦ Real.exp (((y - θ) / c₁) ^ 2)
  have hh_meas : Measurable h := (((measurable_id.sub_const θ).div_const c₁).pow_const 2).exp
  let a : ℝ := Real.exp (1 / 2)
  have ha_pos : 0 < a := Real.exp_pos _
  rw [lintegral_eq_lintegral_meas_lt ν₀ (ae_of_all ν₀ fun y ↦ (Real.exp_pos _).le)
      hh_meas.aemeasurable,
    (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm,
    lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) a, ν₀ {y | t < h y} ≤ ENNReal.ofReal a := by
    calc
      ∫⁻ t in Set.Ioc (0 : ℝ) a, ν₀ {y | t < h y}
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) a, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal a := by rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
  let β : ℝ := 4 * Real.log 2
  have hβ_gt : 1 < β := by dsimp [β]; linarith [log_two_gt_two_thirds]
  have hpart2 : ∫⁻ t in Set.Ioi a, ν₀ {y | t < h y} ≤ ENNReal.ofReal (a / (4 * (β - 1))) := by
    have htail_nu : ∀ t ∈ Set.Ioi a, ν₀ {y | t < h y} ≤ ENNReal.ofReal (t ^ (-β)) := fun t ht ↦ by
      have ht_pos : 0 < t := ha_pos.trans ht
      have hlogt_gt : (1 / 2 : ℝ) < Real.log t := by
        have hlt := Real.log_lt_log ha_pos ht; rwa [Real.log_exp] at hlt
      let s : ℝ := c₁ * Real.sqrt (Real.log t)
      have hsub : {y : ℝ | t < h y} ⊆ {y : ℝ | s ≤ |y - θ|} := by
        intro y hy
        change t < Real.exp (((y - θ) / c₁) ^ 2) at hy
        have hlt_sq : Real.log t < ((y - θ) / c₁) ^ 2 := by
          have := Real.log_lt_log ht_pos hy; rwa [Real.log_exp] at this
        have hmul_sq : s ^ 2 ≤ |y - θ| ^ 2 := by
          dsimp [s]; rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
          rw [div_pow, lt_div_iff₀ (pow_pos hc1_pos 2)] at hlt_sq; linarith
        exact le_of_sq_le_sq hmul_sq (abs_nonneg _)
      have hexp_le : (2 / p) * Real.exp (-(s / σ) ^ 2) ≤ t ^ (-β) := by
        have hs_sq : (s / σ) ^ 2 = 6 * Real.log (2 / p) * Real.log t := by
          dsimp [s]
          rw [mul_div_right_comm, mul_pow, Real.sq_sqrt (by linarith), div_pow, hc1_sq]
          field_simp [hσ.ne']
        have harg : -(s / σ) ^ 2 ≤ -Real.log (2 / p) + (-β * Real.log t) := by
          rw [hs_sq]; dsimp [β]; nlinarith
        calc
          (2 / p) * Real.exp (-(s / σ) ^ 2)
            ≤ (2 / p) * Real.exp (-Real.log (2 / p) + (-β * Real.log t)) := by gcongr
          _ = (2 / p) * (Real.exp (-Real.log (2 / p)) * Real.exp (-β * Real.log t)) := by
              rw [Real.exp_add]
          _ = Real.exp (-β * Real.log t) := by
              rw [Real.exp_neg, Real.exp_log (div_pos two_pos hp), ← mul_assoc,
                mul_inv_cancel₀ (div_pos two_pos hp).ne', one_mul]
          _ = t ^ (-β) := by rw [Real.rpow_def_of_pos ht_pos, mul_comm]
      calc
        ν₀ {y | t < h y} ≤ ν₀ {y | s ≤ |y - θ|} := measure_mono hsub
        _ ≤ (ENNReal.ofReal p)⁻¹ * P {y | s ≤ |y - θ|} := obsCondMeasure_le_smul hM _
        _ ≤ (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal (2 * Real.exp (-(s / σ) ^ 2)) := by
            gcongr; exact pSg_tail_prob hP (by positivity)
        _ = ENNReal.ofReal ((2 / p) * Real.exp (-(s / σ) ^ 2)) := by
            rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (t ^ (-β)) := ENNReal.ofReal_le_ofReal hexp_le
    have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-β)) (Set.Ioi a) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ha_pos
    have hval_rpow : ∫ t in Set.Ioi a, t ^ (-β) = a / (4 * (β - 1)) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) ha_pos]
      have ha_pow : a ^ (-β + 1) = a / 4 := by
        dsimp [a, β]
        rw [← Real.exp_mul, show (1 / 2 : ℝ) * (-(4 * Real.log 2) + 1) =
            1 / 2 - 2 * Real.log 2 by ring, Real.exp_sub,
          show 2 * Real.log 2 = Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num,
          Real.exp_log (by norm_num)]
      rw [ha_pow]
      have hne1 : β - 1 ≠ 0 := by linarith
      have hne2 : -β + 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    calc
      ∫⁻ t in Set.Ioi a, ν₀ {y | t < h y}
        ≤ ∫⁻ t in Set.Ioi a, ENNReal.ofReal (t ^ (-β)) :=
          setLIntegral_mono' measurableSet_Ioi htail_nu
      _ = ENNReal.ofReal (∫ t in Set.Ioi a, t ^ (-β)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_rpow
            (ae_restrict_of_forall_mem measurableSet_Ioi
              fun t ht ↦ Real.rpow_nonneg (ha_pos.trans ht).le _)).symm
      _ = ENNReal.ofReal (a / (4 * (β - 1))) := by rw [hval_rpow]
  have hnum : a + a / (4 * (β - 1)) ≤ 2 := by
    have ha_lt : a < 165 / 100 := by
      have ha_sq : a ^ 2 = Real.exp 1 := by dsimp [a]; rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < (165 / 100 : ℝ) ^ 2 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [sq_nonneg (a - 165 / 100)]
    have hβ1 : (5 / 3 : ℝ) < β - 1 := by dsimp [β]; linarith [log_two_gt_two_thirds]
    have hdiv : a / (4 * (β - 1)) ≤ a * (3 / 20) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  calc
    (∫⁻ t in Set.Ioc (0 : ℝ) a, ν₀ {y | t < h y}) + (∫⁻ t in Set.Ioi a, ν₀ {y | t < h y})
      ≤ ENNReal.ofReal a + ENNReal.ofReal (a / (4 * (β - 1))) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (a + a / (4 * (β - 1))) :=
        (ENNReal.ofReal_add ha_pos.le (div_nonneg ha_pos.le (by linarith))).symm
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hnum
    _ = 2 := by norm_num

/-- Lemma `lemma:sub-gaussian-bias`: for `P ∈ pSg θ σ` (`σ > 0`) and `M ∈ mnar P` with
`p = M(ℝ) > 0`, `|E[Y] - θ| ≤ σ * rSG p` and `obsCondMeasure M ∈ pSg (E[Y]) (4 σ √(log(2/p)))`. -/
theorem sub_gaussian_bias {θ σ : ℝ} (hσ : 0 < σ) {P : Measure ℝ} (hP : P ∈ pSg θ σ)
    {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let ν₀ := obsCondMeasure M
    let μY := ∫ y, y ∂ν₀
    let τ := 4 * σ * Real.sqrt (Real.log (2 / p))
    |μY - θ| ≤ σ * rSG p ∧ ν₀ ∈ pSg μY τ := by
  intro p ν₀ μY τ
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_obsCondMeasure M hp
  have hp1 : p ≤ 1 := measureReal_le_one
  have hP' := hP
  rw [mem_pSg_iff] at hP'
  rcases hP' with ⟨hPprob, hintP, -, -, -⟩
  have hkl_bound : |μY - θ| ≤ σ * Real.sqrt (Real.log 4 * Real.log (1 / p)) :=
    sub_gaussian_bias_mean_kl hσ hP hM hp
  have hmean_bias : |μY - θ| ≤ σ * rSG p := by
    rcases le_or_gt p (9 / 10) with hp9 | hp9
    · rwa [rSG_eq_left_of_le_nine_tenths hp hp9]
    · rcases eq_or_lt_of_le hp1 with hp_eq1 | hp_lt1
      · rw [hp_eq1, rSG_one, mul_zero]; simpa [hp_eq1] using hkl_bound
      · have htail := sub_gaussian_bias_mean_tail hσ hP hM hp hp_lt1
        have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
        have h20 : (20 : ℝ) ≤ 2 / (1 - p) := by rw [le_div_iff₀ h1p_pos]; linarith
        have hlog_ge : (5 / 2 : ℝ) ≤ Real.log (2 / (1 - p)) := by
          have hexp5 : Real.exp (5 : ℝ) < 400 := by
            have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
            calc
              Real.exp (5 : ℝ) = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ 5 := Real.exp_nat_mul 1 5
              _ < 2.72 ^ 5 := by gcongr
              _ < 400 := by norm_num
          have h5 : (5 : ℝ) < Real.log 400 := by
            rwa [← Real.log_exp 5, Real.log_lt_log_iff (Real.exp_pos 5) (by norm_num)]
          have hlog400 : Real.log 400 = 2 * Real.log 20 := by
            rw [show (400 : ℝ) = 20 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_le_log (by norm_num) h20]
        have hL_pos : 0 < Real.log (2 / (1 - p)) := by linarith
        have hcomb : 2 * Real.sqrt (Real.log (2 / (1 - p))) +
            1 / (2 * Real.sqrt (Real.log (2 / (1 - p)))) ≤
            (11 / 5) * Real.sqrt (Real.log (2 / (1 - p))) := by
          have hinv : 1 / (2 * Real.sqrt (Real.log (2 / (1 - p)))) ≤
              (1 / 5) * Real.sqrt (Real.log (2 / (1 - p))) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [Real.mul_self_sqrt hL_pos.le]
          linarith
        have htail' : |μY - θ| ≤
            σ * ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) := by
          calc
            |μY - θ| ≤ σ * ((1 - p) / p) *
                (2 * Real.sqrt (Real.log (2 / (1 - p))) +
                  1 / (2 * Real.sqrt (Real.log (2 / (1 - p))))) := htail
            _ ≤ σ * ((1 - p) / p) * ((11 / 5) * Real.sqrt (Real.log (2 / (1 - p)))) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = σ * ((11 * (1 - p) / (5 * p)) * Real.sqrt (Real.log (2 / (1 - p)))) := by ring
        rw [rSG_def, mul_min_of_nonneg _ _ hσ.le]
        exact le_min hkl_bound htail'
  -- Elementary convexity of `u ↦ exp(u^2)` yields `∫ exp(((y - μY)/τ)^2) ∂ν₀ ≤ 2`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2p_pos : 0 < Real.log (2 / p) :=
    hlog2_pos.trans_le (Real.log_le_log two_pos (by rw [le_div_iff₀ hp]; linarith))
  have hτ_pos : 0 < τ := by positivity
  let c₁ : ℝ := σ * Real.sqrt (6 * Real.log (2 / p))
  let c₂ : ℝ := |μY - θ| / Real.sqrt (Real.log 2)
  have hc1_pos : 0 < c₁ := by positivity
  have hc2_nn : 0 ≤ c₂ := by positivity
  have hc12_le : c₁ + c₂ ≤ τ := by
    have hc2_le : c₂ ≤ σ * Real.sqrt (2 * Real.log (2 / p)) := by
      have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h1 : |μY - θ| ≤ σ * (Real.sqrt (Real.log 2) * Real.sqrt (2 * Real.log (2 / p))) := by
        refine hkl_bound.trans (mul_le_mul_of_nonneg_left ?_ hσ.le)
        rw [hlog4_eq, ← Real.sqrt_mul hlog2_pos.le]
        refine Real.sqrt_le_sqrt ?_
        have hle_log := Real.log_le_log (one_div_pos.mpr hp)
          (div_le_div_of_nonneg_right one_le_two hp.le)
        nlinarith
      dsimp [c₂]; rw [div_le_iff₀ (Real.sqrt_pos.mpr hlog2_pos)]; linarith
    have hsq_sum : Real.sqrt 6 + Real.sqrt 2 ≤ 4 := by
      have h12 : Real.sqrt 12 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hprod : Real.sqrt 6 * Real.sqrt 2 = Real.sqrt 12 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq : (Real.sqrt 6 + Real.sqrt 2) ^ 2 ≤ 4 ^ 2 := by nlinarith
      exact le_of_sq_le_sq hsq (by norm_num)
    calc
      c₁ + c₂ ≤ σ * Real.sqrt (6 * Real.log (2 / p)) + σ * Real.sqrt (2 * Real.log (2 / p)) := by
          linarith
      _ = σ * (Real.sqrt 6 + Real.sqrt 2) * Real.sqrt (Real.log (2 / p)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring
      _ ≤ σ * 4 * Real.sqrt (Real.log (2 / p)) := by
          have : 0 ≤ σ * Real.sqrt (Real.log (2 / p)) := by positivity
          nlinarith
      _ = τ := by dsimp [τ]; ring
  have hlint_c1 := lintegral_exp_sq_centered_theta_le_two hσ hP hM hp
  have hlint_exp_le2 : ∫⁻ y, ENNReal.ofReal (Real.exp (((y - μY) / τ) ^ 2)) ∂ν₀ ≤ 2 := by
    rcases eq_or_lt_of_le hc2_nn with hc2_0 | hc2_pos
    · have hμθ : μY = θ := by
        have h0 : |μY - θ| = 0 := by
          dsimp [c₂] at hc2_0
          exact (div_eq_zero_iff.mp hc2_0.symm).resolve_right (Real.sqrt_pos.mpr hlog2_pos).ne'
        linarith [abs_eq_zero.mp h0]
      refine le_trans (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        hlint_c1
      rw [hμθ, div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hc1_pos 2)
        (pow_le_pow_left₀ hc1_pos.le (by linarith) 2)
    · let lam : ℝ := c₁ / (c₁ + c₂)
      have hlam0 : 0 ≤ lam := by positivity
      have h1lam0 : 0 ≤ 1 - lam := by
        dsimp [lam]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hpt : ∀ y : ℝ, Real.exp (((y - μY) / τ) ^ 2) ≤
          lam * Real.exp (((y - θ) / c₁) ^ 2) + (1 - lam) * 2 := by
        intro y
        have hstep1 : ((y - μY) / τ) ^ 2 ≤ ((y - μY) / (c₁ + c₂)) ^ 2 := by
          rw [div_pow, div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (by linarith) 2)
            (pow_le_pow_left₀ (by linarith) hc12_le 2)
        have hcomb : (y - μY) / (c₁ + c₂) =
            lam * ((y - θ) / c₁) + (1 - lam) * ((θ - μY) / c₂) := by
          dsimp [lam]; field_simp [hc1_pos.ne', hc2_pos.ne', (show c₁ + c₂ ≠ 0 by linarith)]; ring
        have hsq_conv : (lam * ((y - θ) / c₁) + (1 - lam) * ((θ - μY) / c₂)) ^ 2 ≤
            lam * ((y - θ) / c₁) ^ 2 + (1 - lam) * ((θ - μY) / c₂) ^ 2 := by
          have hdiff : lam * ((y - θ) / c₁) ^ 2 + (1 - lam) * ((θ - μY) / c₂) ^ 2 -
              (lam * ((y - θ) / c₁) + (1 - lam) * ((θ - μY) / c₂)) ^ 2 =
              lam * (1 - lam) * ((y - θ) / c₁ - (θ - μY) / c₂) ^ 2 := by ring
          nlinarith [mul_nonneg (mul_nonneg hlam0 h1lam0)
            (sq_nonneg ((y - θ) / c₁ - (θ - μY) / c₂))]
        have hexp_c2 : Real.exp (((θ - μY) / c₂) ^ 2) = 2 := by
          have harg : ((θ - μY) / c₂) ^ 2 = Real.log 2 := by
            rw [div_pow, ← sq_abs (θ - μY), abs_sub_comm]
            dsimp [c₂]
            have habs_ne : |μY - θ| ≠ 0 := by
              intro h0; dsimp [c₂] at hc2_pos; rw [h0, zero_div] at hc2_pos
              exact lt_irrefl _ hc2_pos
            rw [div_pow, Real.sq_sqrt hlog2_pos.le, div_div_eq_mul_div,
              mul_div_cancel_left₀ _ (pow_ne_zero 2 habs_ne)]
          rw [harg, Real.exp_log two_pos]
        calc
          Real.exp (((y - μY) / τ) ^ 2)
            ≤ Real.exp (lam * ((y - θ) / c₁) ^ 2 + (1 - lam) * ((θ - μY) / c₂) ^ 2) :=
              Real.exp_le_exp.mpr (hstep1.trans (hcomb ▸ hsq_conv))
          _ ≤ lam * Real.exp (((y - θ) / c₁) ^ 2) + (1 - lam) * Real.exp (((θ - μY) / c₂) ^ 2) :=
              convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hlam0 h1lam0 (by ring)
          _ = lam * Real.exp (((y - θ) / c₁) ^ 2) + (1 - lam) * 2 := by rw [hexp_c2]
      calc
        ∫⁻ y, ENNReal.ofReal (Real.exp (((y - μY) / τ) ^ 2)) ∂ν₀
          ≤ ∫⁻ y, (ENNReal.ofReal lam * ENNReal.ofReal (Real.exp (((y - θ) / c₁) ^ 2)) +
              ENNReal.ofReal ((1 - lam) * 2)) ∂ν₀ := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt y)
        _ = ENNReal.ofReal lam * (∫⁻ y, ENNReal.ofReal (Real.exp (((y - θ) / c₁) ^ 2)) ∂ν₀) +
              ENNReal.ofReal ((1 - lam) * 2) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal lam * 2 + ENNReal.ofReal ((1 - lam) * 2) := by gcongr
        _ = 2 := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (((y - μY) / τ) ^ 2)) ν₀ := by
    refine ⟨(((measurable_id.sub_const μY).div_const τ).pow_const 2).exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ y, ‖Real.exp (((y - μY) / τ) ^ 2)‖ₑ ∂ν₀) =
        ∫⁻ y, ENNReal.ofReal (Real.exp (((y - μY) / τ) ^ 2)) ∂ν₀ :=
      lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le
    rw [hcongr]
    exact hlint_exp_le2.trans_lt (by norm_num)
  have hint_le2 : ∫ y, Real.exp (((y - μY) / τ) ^ 2) ∂ν₀ ≤ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_two,
      ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all ν₀ fun _ ↦ (Real.exp_pos _).le)]
    simpa using hlint_exp_le2
  refine ⟨hmean_bias, ?_⟩
  rw [mem_pSg_iff]
  exact ⟨inferInstance, integrable_obsCondMeasure_of_integrable hM hp hintP, rfl, hint_exp,
    hint_le2⟩

end SubGaussianBias

/-! ### Finite-Variance Random Variables Bias and Variance (`lemma:finite-variance-bias`) -/

section FiniteVarianceBias

/-- Lemma `lemma:finite-variance-bias`: for `P ∈ pFv θ σ` (`0 ≤ σ`) and `M ∈ mnar P` with
`p = M(ℝ) > 0`, `|E[Y] - θ| ≤ σ * rFV p`, `MemLp id 2 (obsCondMeasure M)`, and
`Var[id; obsCondMeasure M] ≤ σ^2 / p`. -/
theorem finite_variance_bias {θ σ : ℝ} (hσ : 0 ≤ σ) {P : Measure ℝ} (hP : P ∈ pFv θ σ)
    {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let ν₀ := obsCondMeasure M
    |∫ y, y ∂ν₀ - θ| ≤ σ * rFV p ∧
      MemLp id 2 ν₀ ∧
      (∫ y, (y - ∫ x, x ∂ν₀) ^ 2 ∂ν₀) ≤ σ ^ 2 / p ∧
      Var[id; ν₀] ≤ σ ^ 2 / p := by
  intro p ν₀
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_obsCondMeasure M hp
  have hp1 : p ≤ 1 := measureReal_le_one
  have hP' := hP
  rw [mem_pFv_iff] at hP'
  rcases hP' with ⟨hPprob, hmemLpP, hmeanP, hvarP⟩
  have hmemLp_nu : MemLp id 2 ν₀ := memLp_obsCondMeasure_of_memLp hM hp hmemLpP
  have hintP : Integrable (fun x : ℝ ↦ x) P := hmemLpP.integrable one_le_two
  have hint_nu : Integrable (fun x : ℝ ↦ x) ν₀ := hmemLp_nu.integrable one_le_two
  have hint_sqP : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) P := by
    have hsub := hmemLpP.sub (memLp_const θ)
    rw [memLp_two_iff_integrable_sq hsub.aestronglyMeasurable] at hsub
    simpa [Real.norm_eq_abs, sq_abs] using hsub
  have hint_sq_nu : Integrable (fun y : ℝ ↦ (y - θ) ^ 2) ν₀ :=
    integrable_obsCondMeasure_of_integrable hM hp hint_sqP
  have hM' := hM
  rw [mnar_def] at hM'
  rcases hM' with ⟨γ, hγ, hfst, hMeq⟩
  have hbias : |∫ y, y ∂ν₀ - θ| ≤ σ * rFV p := by
    let F : ℝ × Bool → ℝ := fun q ↦ q.1 - θ
    let G : ℝ × Bool → ℝ := fun q ↦ (if q.2 = true then (1 : ℝ) else 0) - p
    have hmemLp_fst : MemLp id 2 (γ.map Prod.fst) := hfst ▸ hmemLpP
    have hF_mem : MemLp F 2 γ :=
      ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
        measurable_fst.aemeasurable).mp hmemLp_fst).sub (memLp_const θ)
    have hG_meas : Measurable G :=
      ((measurable_of_finite fun b : Bool ↦ if b = true then (1 : ℝ) else 0).comp
        measurable_snd).sub measurable_const
    have hG_mem : MemLp G 2 γ :=
      MemLp.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all γ fun q ↦ by
        rcases q with ⟨x, b⟩
        rw [Real.norm_eq_abs, abs_le]
        cases b <;> simp [G] <;> constructor <;> linarith)
    have hF2_int : Integrable (fun q ↦ F q ^ 2) γ := by
      have h := (memLp_two_iff_integrable_sq hF_mem.aestronglyMeasurable).mp hF_mem
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hG2_int : Integrable (fun q ↦ G q ^ 2) γ := by
      have h := (memLp_two_iff_integrable_sq hG_mem.aestronglyMeasurable).mp hG_mem
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hFG_int : Integrable (fun q ↦ F q * G q) γ := hF_mem.integrable_mul hG_mem
    have hcs : (∫ q, F q * G q ∂γ) ^ 2 ≤ (∫ q, F q ^ 2 ∂γ) * (∫ q, G q ^ 2 ∂γ) := by
      have hquad : ∀ t : ℝ,
          0 ≤ (∫ q, G q ^ 2 ∂γ) * t ^ 2 + 2 * (∫ q, F q * G q ∂γ) * t + ∫ q, F q ^ 2 ∂γ := by
        intro t
        have hnn : 0 ≤ ∫ q, (t * G q + F q) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun q ↦ (t * G q + F q) ^ 2) =
            fun q ↦ (t ^ 2 * G q ^ 2 + (2 * t) * (F q * G q)) + F q ^ 2 := by ext q; ring
        have h12_int : Integrable (fun q ↦ t ^ 2 * G q ^ 2 + (2 * t) * (F q * G q)) γ :=
          (hG2_int.const_mul _).add (hFG_int.const_mul _)
        rw [hexp, integral_add h12_int hF2_int,
          integral_add (hG2_int.const_mul _) (hFG_int.const_mul _),
          integral_const_mul, integral_const_mul] at hnn
        linarith
      rcases eq_or_lt_of_le (integral_nonneg fun q ↦ sq_nonneg (G q)) with hG0 | hG_pos
      · have hzero : ∫ q, F q * G q ∂γ = 0 := by
          by_contra hne
          have h := hquad (-(∫ q, F q ^ 2 ∂γ + 1) / (2 * ∫ q, F q * G q ∂γ))
          rw [← hG0, zero_mul, zero_add] at h
          have hcalc : 2 * (∫ q, F q * G q ∂γ) *
              (-(∫ q, F q ^ 2 ∂γ + 1) / (2 * ∫ q, F q * G q ∂γ)) = -(∫ q, F q ^ 2 ∂γ + 1) := by
            field_simp [hne]
          linarith
        rw [hzero, ← hG0]; simp
      · have hG_pos' : 0 < ∫ q, G q ^ 2 ∂γ := hG_pos
        have h := hquad (-(∫ q, F q * G q ∂γ) / ∫ q, G q ^ 2 ∂γ)
        have hcalc : (∫ q, G q ^ 2 ∂γ) * (-(∫ q, F q * G q ∂γ) / ∫ q, G q ^ 2 ∂γ) ^ 2 +
            2 * (∫ q, F q * G q ∂γ) * (-(∫ q, F q * G q ∂γ) / ∫ q, G q ^ 2 ∂γ) =
            -(∫ q, F q * G q ∂γ) ^ 2 / ∫ q, G q ^ 2 ∂γ := by field_simp [hG_pos'.ne']; ring
        rw [hcalc] at h
        have hdiv : (∫ q, F q * G q ∂γ) ^ 2 / ∫ q, G q ^ 2 ∂γ ≤ ∫ q, F q ^ 2 ∂γ := by
          have : -(∫ q, F q * G q ∂γ) ^ 2 / ∫ q, G q ^ 2 ∂γ =
              -((∫ q, F q * G q ∂γ) ^ 2 / ∫ q, G q ^ 2 ∂γ) := by ring
          linarith
        exact (div_le_iff₀ hG_pos').mp hdiv
    have hF2_val : ∫ q, F q ^ 2 ∂γ = ∫ x, (x - θ) ^ 2 ∂P := by
      have hae : AEStronglyMeasurable (fun x : ℝ ↦ (x - θ) ^ 2) (γ.map Prod.fst) :=
        hfst ▸ hint_sqP.aestronglyMeasurable
      rw [← hfst, integral_map measurable_fst.aemeasurable hae]
    have hG2_val : ∫ q, G q ^ 2 ∂γ = p * (1 - p) := by
      have hT : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) :=
        MeasurableSet.univ.prod (.singleton true)
      have hG2_eq : (fun q : ℝ × Bool ↦ G q ^ 2) =
          fun q ↦ ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)).indicator (1 : ℝ × Bool → ℝ) q *
            (1 - 2 * p) + p ^ 2 := by
        ext ⟨x, b⟩; cases b <;> simp [G]; ring
      rw [hG2_eq, integral_add ((integrable_indicator_iff hT).mpr
          (integrableOn_const (hs := measure_ne_top γ _)) |>.mul_const _) (integrable_const _),
        integral_mul_const, integral_indicator_one hT, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      have htrue_p : γ.real ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) = p := by
        dsimp only [p]; rw [hMeq]; exact mnar_gamma_measureReal_true
      rw [htrue_p]; ring
    have hFG_val : ∫ q, F q * G q ∂γ = p * (∫ y, y ∂ν₀ - θ) := by
      have hT : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) :=
        MeasurableSet.univ.prod (.singleton true)
      have hF_int : Integrable F γ := hF_mem.integrable one_le_two
      have hFG_eq : (fun q : ℝ × Bool ↦ F q * G q) =
          fun q ↦ ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)).indicator F q - p * F q := by
        ext ⟨x, b⟩; cases b <;> simp [G] <;> ring
      have hF0 : ∫ q, F q ∂γ = 0 := by
        have hae : AEStronglyMeasurable (fun x : ℝ ↦ x - θ) (γ.map Prod.fst) :=
          hfst ▸ (hintP.sub (integrable_const θ)).aestronglyMeasurable
        rw [show (∫ q, F q ∂γ) = ∫ x, (x - θ) ∂P by
          rw [← hfst, integral_map measurable_fst.aemeasurable hae],
          integral_sub hintP (integrable_const θ), hmeanP, integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
      have hT_int : ∫ q in (Set.univ : Set ℝ) ×ˢ ({true} : Set Bool), F q ∂γ =
          p * (∫ y, y ∂ν₀ - θ) := by
        have hp' : 0 < (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2).real (RStar.ofReal '' Set.univ) :=
          hMeq ▸ hp
        have hae : AEStronglyMeasurable (fun x : ℝ ↦ x - θ)
            ((γ.restrict ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))).map Prod.fst) := by
          rw [mnar_restrict_true_map_fst hp', ← hMeq]
          exact (hint_nu.sub (integrable_const θ)).aestronglyMeasurable.smul_measure _
        rw [← integral_map measurable_fst.aemeasurable hae, mnar_restrict_true_map_fst hp', ← hMeq,
          integral_smul_measure, ENNReal.toReal_ofReal hp.le, smul_eq_mul,
          integral_sub hint_nu (integrable_const θ), integral_const, probReal_univ, smul_eq_mul,
          one_mul]
      rw [hFG_eq, integral_sub (hF_int.indicator hT) (hF_int.const_mul p),
        integral_indicator hT, integral_const_mul, hF0, mul_zero, sub_zero, hT_int]
    rw [hFG_val, hF2_val, hG2_val] at hcs
    have hsq_le : (∫ y, y ∂ν₀ - θ) ^ 2 ≤ (σ * rFV p) ^ 2 := by
      rw [rFV_def, mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp1) hp.le)]
      have hmul : p ^ 2 * (∫ y, y ∂ν₀ - θ) ^ 2 ≤ σ ^ 2 * (p * (1 - p)) := by
        calc
          p ^ 2 * (∫ y, y ∂ν₀ - θ) ^ 2 = (p * (∫ y, y ∂ν₀ - θ)) ^ 2 := by ring
          _ ≤ (∫ x, (x - θ) ^ 2 ∂P) * (p * (1 - p)) := hcs
          _ ≤ σ ^ 2 * (p * (1 - p)) :=
              mul_le_mul_of_nonneg_right hvarP (mul_nonneg hp.le (sub_nonneg.mpr hp1))
      rw [show σ ^ 2 * ((1 - p) / p) = σ ^ 2 * (p * (1 - p)) / p ^ 2 by field_simp [hp.ne']]
      exact (le_div_iff₀' (pow_pos hp 2)).mpr hmul
    exact abs_le_of_sq_le_sq hsq_le (mul_nonneg hσ (rFV_nonneg p))
  have hvar_le : ∫ y, (y - ∫ x, x ∂ν₀) ^ 2 ∂ν₀ ≤ σ ^ 2 / p := by
    let μY := ∫ x, x ∂ν₀
    have hbias_decomp : ∫ y, (y - μY) ^ 2 ∂ν₀ ≤ ∫ y, (y - θ) ^ 2 ∂ν₀ := by
      have hsq_eq : (fun y : ℝ ↦ (y - θ) ^ 2) =
          fun y ↦ ((y - μY) ^ 2 + 2 * (μY - θ) * (y - μY)) + (μY - θ) ^ 2 := by ext y; ring
      have hsub_mu : Integrable (fun y : ℝ ↦ (y - μY) ^ 2) ν₀ := by
        have hsub := hmemLp_nu.sub (memLp_const μY)
        rw [memLp_two_iff_integrable_sq hsub.aestronglyMeasurable] at hsub
        simpa [Real.norm_eq_abs, sq_abs] using hsub
      have hlin_mu : Integrable (fun y : ℝ ↦ 2 * (μY - θ) * (y - μY)) ν₀ :=
        (hint_nu.sub (integrable_const μY)).const_mul _
      have hsum_mu : Integrable (fun y : ℝ ↦ (y - μY) ^ 2 + 2 * (μY - θ) * (y - μY)) ν₀ :=
        hsub_mu.add hlin_mu
      have hlin_zero : ∫ y, 2 * (μY - θ) * (y - μY) ∂ν₀ = 0 := by
        rw [integral_const_mul, integral_sub hint_nu (integrable_const μY), integral_const,
          probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
      rw [hsq_eq, integral_add hsum_mu (integrable_const _),
        integral_add hsub_mu hlin_mu, hlin_zero, add_zero, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      linarith [sq_nonneg (μY - θ)]
    have hdom : ∫ y, (y - θ) ^ 2 ∂ν₀ ≤ (∫ x, (x - θ) ^ 2 ∂P) / p := by
      have hlint : ∫⁻ y, ENNReal.ofReal ((y - θ) ^ 2) ∂ν₀ ≤
          (ENNReal.ofReal p)⁻¹ * ∫⁻ x, ENNReal.ofReal ((x - θ) ^ 2) ∂P := by
        calc
          ∫⁻ y, ENNReal.ofReal ((y - θ) ^ 2) ∂ν₀
            ≤ ∫⁻ y, ENNReal.ofReal ((y - θ) ^ 2) ∂((ENNReal.ofReal p)⁻¹ • P) :=
              lintegral_mono' (obsCondMeasure_le_smul hM) le_rfl
          _ = (ENNReal.ofReal p)⁻¹ * ∫⁻ x, ENNReal.ofReal ((x - θ) ^ 2) ∂P :=
              lintegral_smul_measure _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq_nu (ae_of_all ν₀ fun _ ↦ sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hint_sqP (ae_of_all P fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hp.le)
          (integral_nonneg fun _ ↦ sq_nonneg _))] at hlint
      rwa [div_eq_inv_mul]
    exact hbias_decomp.trans (hdom.trans (div_le_div_of_nonneg_right hvarP hp.le))
  have hVar_le : Var[id; ν₀] ≤ σ ^ 2 / p := by
    rw [variance_eq_integral measurable_id.aemeasurable]; exact hvar_le
  exact ⟨hbias, hmemLp_nu, hvar_le, hVar_le⟩

end FiniteVarianceBias

end Papers.arxiv_2609_28336
