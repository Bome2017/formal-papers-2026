/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_08670.BarycentricAlgorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2607_08670.PolyhedralAndRates
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Explicit Convergence Rates, Fixed-Parameter Fixed Points, and Polynomial Smoothing Counterexample

Formalization of the explicit polynomial and geometric convergence-rate corollary under strong
convexity, the fixed-parameter SoftMax fixed-point and deterministic-bias results, and the
counterexample refuting exponential convergence under polynomial smoothing from Section 6.2 of
Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for stochastic proximal and
projection estimators via radial dominance* (`arXiv:2607.08670`,
`Rate.tex`, standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2607.08670».isBigO_barycentricFBIter_rpow_of_strongConvex`,
  `isBigO_barycentricFBIter_max_of_strongConvex`.
- `Papers.«arxiv-2607.08670».exists_isFixedPt_proxEstimator_of_integrable_gibbsWeight`,
  `norm_barycentricFBIter_const_sub_le_of_strongConvex`.
- `Papers.«arxiv-2607.08670».erratum_corollary_polynomial_not_exponential`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`, Section 6.2,
lines 1498–1534):

- Final `Corollary` on explicit convergence rates under strong convexity (lines 1498–1511):
  `isBigO_barycentricFBIter_rpow_of_strongConvex` (repaired polynomial rate `O(k^{-r/2})`),
  `isBigO_barycentricFBIter_max_of_strongConvex` (`O(max(p^{k/4}, q^{k/2}))`).
- Fixed-parameter SoftMax fixed-point and deterministic-bias remark (lines 1515–1534):
  `exists_isFixedPt_proxEstimator_of_integrable_gibbsWeight`,
  `norm_barycentricFBIter_const_sub_le_of_strongConvex`.

## Formalization notes

- Final `Corollary` (i) (Section 6.2, line 1503): the compiled text states that if
  `δ_k = O(k^{-r})` for some `r > 2`, then `‖x_k - x^*‖ = O(p^{k/2})`, referencing an unbound
  parameter `p` from item (ii) and asserting exponential decay under polynomial smoothing. The
  genuine rate implied by `\label{TeoConverAlg}` (ii) and `\label{LemmaRates}` (i) is
  `‖x_k - x^*‖ = O(k^{-r/2})` for every `r > 0` (`isBigO_barycentricFBIter_rpow_of_strongConvex`),
  whereas exponential decay `O(p^{k/2})` fails for every `p ∈ (0, 1)` on the strongly convex
  half-line quadratic potential `f(y) = y_0^2 / 2 + ι_{[0, ∞)}(y_0)` with `h = 0` and
  `δ_k = (k + 1)^{-4}` (`erratum_corollary_polynomial_not_exponential`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Explicit Polynomial and Geometric Convergence Rates under Strong Convexity -/

section ExplicitConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma pow_isBigO_rpow_neg_of_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    (fun k : ℕ ↦ q ^ k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) := by
  rcases hq with ⟨hq0, hq1⟩
  set a : ℝ := -Real.log q
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq0 hq1)
  set m : ℕ := Nat.ceil s
  have htend : Tendsto
      (fun k : ℕ ↦ a⁻¹ ^ m * ((a * (k : ℝ)) ^ m * Real.exp (-(a * (k : ℝ)))))
      atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    simpa using h1.const_mul (a⁻¹ ^ m)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [htend.eventually (Iic_mem_nhds zero_lt_one), eventually_ge_atTop 1] with k hk hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  rw [Real.norm_of_nonneg (pow_nonneg hq0.le k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _), one_mul]
  have hq_exp : q ^ k = Real.exp (-(a * (k : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
    congr 1; dsimp [a]; ring
  have hpow_le : (k : ℝ) ^ s ≤ (k : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (Nat.le_ceil s)
  have hk_mul : (k : ℝ) ^ m * Real.exp (-(a * (k : ℝ))) =
      a⁻¹ ^ m * ((a * (k : ℝ)) ^ m * Real.exp (-(a * (k : ℝ)))) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ ha.ne']
  have hprod : q ^ k * (k : ℝ) ^ s ≤ 1 := by
    calc q ^ k * (k : ℝ) ^ s = (k : ℝ) ^ s * q ^ k := mul_comm _ _
      _ ≤ (k : ℝ) ^ m * Real.exp (-(a * (k : ℝ))) := by
          rw [hq_exp]; exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = a⁻¹ ^ m * ((a * (k : ℝ)) ^ m * Real.exp (-(a * (k : ℝ)))) := hk_mul
      _ ≤ 1 := hk
  refine ((le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mpr hprod).trans_eq ?_
  rw [one_div, ← Real.rpow_neg hk_pos.le]

/-- Repaired polynomial convergence rate under `γ`-strong convexity: if `0 < r` and
`δ = O(k^{-r})`, then `‖x_k - xStar‖ = O(k^{-r / 2})` for the unique minimizer `xStar` of `f + h`
(covering all `r > 0`, in particular `r > 2`). -/
theorem isBigO_barycentricFBIter_rpow_of_strongConvex {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {γ L lam r : ℝ} {δ : ℕ → ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) (hδ_pos : ∀ k, 0 < δ k) (hr : 0 < r)
    (hO : δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-r))) {xStar : E}
    (hxStar : IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar) (x₀ : E) :
    (fun k : ℕ ↦ ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-r / 2)) := by
  set q : ℝ := 1 / (1 + lam * γ)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q]; positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  set c_n : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) / (γ + lam⁻¹))
  have hO_geom : (fun k : ℕ ↦ q ^ k * ‖x₀ - xStar‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-r / 2)) := by
    have hc := (pow_isBigO_rpow_neg_of_mem_Ioo hq (r / 2)).const_mul_left ‖x₀ - xStar‖
    simpa only [neg_div, mul_comm ‖x₀ - xStar‖] using hc
  have hO_rem : (fun k : ℕ ↦ c_n * rateRemainderSum q δ k) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-r / 2)) :=
    (rateRemainderSum_isBigO_rpow_of_isBigO_rpow hq hr (fun k ↦ (hδ_pos k).le) hO).const_mul_left
      c_n
  have hO_sum := hO_geom.add hO_rem
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_) hO_sum
  have hrec := norm_barycentricFBIter_sub_le_of_strongConvex hprop hlsc hγ hsc hint hh hg hL
    hLip hlam0 hlamL hδ_pos hxStar x₀ k
  have hrem_eq : (∑ i ∈ Finset.range k,
      q ^ (k - 1 - i) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹))) =
      c_n * rateRemainderSum q δ k := by
    rw [rateRemainderSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹)) =
        c_n * Real.sqrt (δ i) := by
      dsimp [c_n]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / (γ + lam⁻¹))]
      congr 1; ring
    rw [hsq]; ring
  have hrhs_nn : 0 ≤ q ^ k * ‖x₀ - xStar‖ + c_n * rateRemainderSum q δ k :=
    add_nonneg (mul_nonneg (pow_nonneg hq.1.le k) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (rateRemainderSum_nonneg hq.1.le δ k))
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrhs_nn]
  simpa only [q, hrem_eq] using hrec

/-- Geometric convergence rate under `γ`-strong convexity: if `p ∈ (0, 1)` and `δ = O(p^k)`, then
`‖x_k - xStar‖ = O(max (p^{k / 4}) (q^{k / 2}))` where `q = 1 / (1 + lam * γ)`. -/
theorem isBigO_barycentricFBIter_max_of_strongConvex {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {γ L lam p : ℝ} {δ : ℕ → ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) (hδ_pos : ∀ k, 0 < δ k) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hO : δ =O[atTop] (fun k : ℕ ↦ p ^ k)) {xStar : E}
    (hxStar : IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar) (x₀ : E) :
    let q : ℝ := 1 / (1 + lam * γ)
    (fun k : ℕ ↦ ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖) =O[atTop]
      (fun k : ℕ ↦ max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2))) := by
  intro q
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q]; positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  set c_n : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) / (γ + lam⁻¹))
  have hO_geom : (fun k : ℕ ↦ q ^ k * ‖x₀ - xStar‖) =O[atTop]
      (fun k : ℕ ↦ max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖x₀ - xStar‖, .of_forall fun k ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq.1.le k) (norm_nonneg _)),
      Real.norm_of_nonneg (le_max_of_le_left (Real.rpow_nonneg hp.1.le _)), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hq_le : q ^ k ≤ q ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hq_le.trans (le_max_right _ _)
  have hO_rem : (fun k : ℕ ↦ c_n * rateRemainderSum q δ k) =O[atTop]
      (fun k : ℕ ↦ max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2))) :=
    (rateRemainderSum_isBigO_max_of_isBigO_pow hq hp (fun k ↦ (hδ_pos k).le) hO).const_mul_left c_n
  have hO_sum := hO_geom.add hO_rem
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_) hO_sum
  have hrec := norm_barycentricFBIter_sub_le_of_strongConvex hprop hlsc hγ hsc hint hh hg hL
    hLip hlam0 hlamL hδ_pos hxStar x₀ k
  have hrem_eq : (∑ i ∈ Finset.range k,
      q ^ (k - 1 - i) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹))) =
      c_n * rateRemainderSum q δ k := by
    rw [rateRemainderSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹)) =
        c_n * Real.sqrt (δ i) := by
      dsimp [c_n]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / (γ + lam⁻¹))]
      congr 1; ring
    rw [hsq]; ring
  have hrhs_nn : 0 ≤ q ^ k * ‖x₀ - xStar‖ + c_n * rateRemainderSum q δ k :=
    add_nonneg (mul_nonneg (pow_nonneg hq.1.le k) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (rateRemainderSum_nonneg hq.1.le δ k))
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrhs_nn]
  simpa only [q, hrem_eq] using hrec

end ExplicitConvergenceRates

/-! ### Fixed-Parameter SoftMax Fixed Points and Deterministic Bias -/

section FixedParameterRegime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma mul_exp_neg_div_two_le {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    t * Real.exp (-t ^ 2 / (2 * v)) ≤ Real.sqrt (2 * v) := by
  set s : ℝ := Real.sqrt (2 * v)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hquad : t / s ≤ 1 + t ^ 2 / (2 * v) := by
    have hsq : 0 ≤ (t / s - 1) ^ 2 := sq_nonneg _
    have hs_sq : s ^ 2 = 2 * v := Real.sq_sqrt (by positivity)
    have hmul : 2 * (t / s) ≤ 1 + (t / s) ^ 2 := by nlinarith
    have hts : (t / s) ^ 2 = t ^ 2 / (2 * v) := by rw [div_pow, hs_sq]
    have ht_nn : 0 ≤ t / s := div_nonneg ht hs.le
    linarith
  have hexp : 1 + t ^ 2 / (2 * v) ≤ Real.exp (t ^ 2 / (2 * v)) :=
    (add_comm (t ^ 2 / (2 * v)) 1) ▸ Real.add_one_le_exp (t ^ 2 / (2 * v))
  have hle : t ≤ s * Real.exp (t ^ 2 / (2 * v)) :=
    (div_le_iff₀' hs).mp (hquad.trans hexp)
  calc t * Real.exp (-t ^ 2 / (2 * v))
      ≤ (s * Real.exp (t ^ 2 / (2 * v))) * Real.exp (-t ^ 2 / (2 * v)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = s * Real.exp (t ^ 2 / (2 * v) + (-t ^ 2 / (2 * v))) := by rw [mul_assoc, ← Real.exp_add]
    _ = s := by rw [neg_div, add_neg_cancel, Real.exp_zero, mul_one]

/-- Fixed-point existence for the smoothed barycentric operator `proxEstimator f δ lam` in the
fixed-parameter regime: if `0 < δ`, `0 < lam`, `gibbsWeight f δ` is integrable on `E`, and
`0 < gibbsPartition f δ`, then the Gaussian normalization factor
`x ↦ ∫ y, gibbsWeight f δ y ∂(isotropicGaussian E x (δ * lam))` is strictly positive, vanishes at
infinity, and attains a global maximum, and every global maximizer `x_δ` satisfies
`proxEstimator f δ lam x_δ = x_δ`. -/
theorem exists_isFixedPt_proxEstimator_of_integrable_gibbsWeight {f : E → EReal} {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hint : Integrable (gibbsWeight f δ) volume)
    (hpart : 0 < gibbsPartition f δ) :
    let W : E → ℝ := fun x ↦ ∫ y, gibbsWeight f δ y ∂(isotropicGaussian E x (δ * lam))
    (∀ x : E, 0 < W x) ∧
    (∀ x_δ : E, IsMaxOn W Set.univ x_δ → Function.IsFixedPt (proxEstimator f δ lam) x_δ) ∧
    ∃ x_δ : E, IsMaxOn W Set.univ x_δ ∧ Function.IsFixedPt (proxEstimator f δ lam) x_δ := by
  intro W
  set v : ℝ := δ * lam
  have hv : 0 < v := mul_pos hδ hlam
  set c_v : ℝ := (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_v : 0 < c_v := by dsimp [c_v]; positivity
  set w : E → ℝ := gibbsWeight f δ
  set φ : E → E → ℝ := fun x y ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * v)) * w y
  set K : E → ℝ := fun x ↦ ∫ y, φ x y ∂volume
  have hW_eq : ∀ x : E, W x = c_v * K x := fun x ↦ by
    dsimp only [W, K, φ, w, v]
    rw [isotropicGaussian_eq_withDensity x hv,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ c_v * Real.exp (-‖y - x‖ ^ 2 / (2 * v)) := by positivity
    dsimp only [c_v] at hnn ⊢
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_assoc]
  have hφ_int : ∀ x : E, Integrable (φ x) volume := fun x ↦ by
    refine hint.mono' (((by fun_prop : Continuous fun y : E ↦
        Real.exp (-‖y - x‖ ^ 2 / (2 * v))).aestronglyMeasurable).mul hint.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg f δ y))]
    have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (2 * v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact mul_le_of_le_one_left (gibbsWeight_nonneg f δ y) hexp_le
  have hK_pos : ∀ x : E, 0 < K x := fun x ↦ by
    have hK_nn : 0 ≤ K x :=
      integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg f δ y)
    rcases eq_or_lt_of_le hK_nn with h0 | hpos
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun y ↦ mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg f δ y))
        (hφ_int x)).mp h0.symm
      have hw_ae : w =ᵐ[volume] 0 := by
        filter_upwards [hae] with y hy
        exact (mul_eq_zero.mp hy).resolve_left (Real.exp_pos _).ne'
      have hpart0 : gibbsPartition f δ = 0 := by
        rw [gibbsPartition_def, integral_congr_ae hw_ae]
        exact integral_zero E ℝ
      linarith
    · exact hpos
  have hW_pos : ∀ x : E, 0 < W x := fun x ↦ by rw [hW_eq x]; exact mul_pos hc_v (hK_pos x)
  have hφ_sub_int : ∀ x : E, Integrable (fun y : E ↦ φ x y • (y - x)) volume := fun x ↦ by
    refine (hint.const_mul (Real.sqrt (2 * v))).mono'
      (((hφ_int x).aestronglyMeasurable).smul
        (continuous_id.sub continuous_const).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg f δ y))]
    calc (Real.exp (-‖y - x‖ ^ 2 / (2 * v)) * w y) * ‖y - x‖
        = (‖y - x‖ * Real.exp (-‖y - x‖ ^ 2 / (2 * v))) * w y := by ring
      _ ≤ Real.sqrt (2 * v) * w y :=
          mul_le_mul_of_nonneg_right (mul_exp_neg_div_two_le (norm_nonneg _) hv)
            (gibbsWeight_nonneg f δ y)
  have hK_fderiv : ∀ x : E,
      HasFDerivAt K (innerSL ℝ (v⁻¹ • ∫ y, φ x y • (y - x) ∂volume)) x := fun x ↦ by
    set B : E → ℝ := fun y ↦ (v⁻¹ * Real.sqrt (2 * v)) * w y
    have hB_int : Integrable B volume := hint.const_mul _
    set F' : E → E → E →L[ℝ] ℝ := fun z y ↦ innerSL ℝ ((v⁻¹ * φ z y) • (y - z))
    have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (φ z) volume :=
      .of_forall fun z ↦ (hφ_int z).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' x) volume := by
      have heq : F' x = fun y ↦ (innerSL ℝ) (v⁻¹ • (φ x y • (y - x))) := by
        ext y u; simp [F', mul_smul]
      rw [heq]
      exact (innerSL ℝ).continuous.comp_aestronglyMeasurable
        (((hφ_sub_int x).smul v⁻¹).aestronglyMeasurable)
    have h_deriv : ∀ y : E, ∀ z ∈ Metric.ball x 1, HasFDerivAt (fun u ↦ φ u y) (F' z y) z := by
      intro y z _
      have hsq : HasFDerivAt (fun u : E ↦ ‖y - u‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - y)) z :=
        (TauCeti.hasFDerivAt_norm_sq_sub y z).congr_of_eventuallyEq
          (.of_forall fun u ↦ congrArg (· ^ 2) (norm_sub_rev y u))
      have harg : HasFDerivAt (fun u : E ↦ -‖y - u‖ ^ 2 / (2 * v))
          (v⁻¹ • innerSL ℝ (y - z)) z := by
        have hcm : (fun u : E ↦ -(2 * v)⁻¹ * ‖y - u‖ ^ 2) = fun u ↦ -‖y - u‖ ^ 2 / (2 * v) := by
          ext u; ring
        have h1 := hsq.const_mul (-(2 * v)⁻¹)
        rw [hcm] at h1
        refine h1.congr_fderiv ?_
        ext u
        simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
        have hsub_in : ⟪z - y, u⟫ = -⟪y - z, u⟫ := by rw [← neg_sub y z, inner_neg_left]
        rw [hsub_in]
        field_simp [hv.ne']
      have hexp : HasFDerivAt (fun u : E ↦ φ u y)
          (w y • (Real.exp (-‖y - z‖ ^ 2 / (2 * v)) • (v⁻¹ • innerSL ℝ (y - z)))) z :=
        ((harg.exp).const_mul (w y)).congr_of_eventuallyEq (.of_forall fun u ↦ mul_comm _ _)
      refine hexp.congr_fderiv ?_
      ext u
      simp only [F', smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, φ]
      ring
    have h_bound : ∀ y : E, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ B y := by
      intro y z _
      have hB_nn : 0 ≤ B y :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) (Real.sqrt_nonneg _))
          (gibbsWeight_nonneg f δ y)
      refine ContinuousLinearMap.opNorm_le_bound (F' z y) hB_nn fun u ↦ ?_
      dsimp only [F', B, φ]
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      calc |⟪(v⁻¹ * (Real.exp (-‖y - z‖ ^ 2 / (2 * v)) * w y)) • (y - z), u⟫|
          ≤ ‖(v⁻¹ * (Real.exp (-‖y - z‖ ^ 2 / (2 * v)) * w y)) • (y - z)‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
        _ = (v⁻¹ * (‖y - z‖ * Real.exp (-‖y - z‖ ^ 2 / (2 * v))) * w y) * ‖u‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le)
              (mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg f δ y)))]
            ring
        _ ≤ ((v⁻¹ * Real.sqrt (2 * v)) * w y) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_exp_neg_div_two_le (norm_nonneg _) hv)
                  (inv_nonneg.mpr hv.le))
                (gibbsWeight_nonneg f δ y))
              (norm_nonneg u)
    have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds x zero_lt_one) hF_meas (hφ_int x) hF'_meas (.of_forall h_bound)
      hB_int (.of_forall h_deriv)
    refine hparam.congr_fderiv ?_
    have hF'_int : Integrable (F' x) volume :=
      hB_int.mono' hF'_meas (.of_forall fun y ↦ h_bound y x (Metric.mem_ball_self zero_lt_one))
    ext u
    rw [ContinuousLinearMap.integral_apply hF'_int u, innerSL_apply_apply, real_inner_smul_left,
      real_inner_comm u _, ← innerSL_apply_apply ℝ u,
      ← (innerSL ℝ u).integral_comp_comm (hφ_sub_int x), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [F', innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u (y - x), mul_assoc]
  have hopt : ∀ x_δ : E, IsMaxOn W Set.univ x_δ →
      Function.IsFixedPt (proxEstimator f δ lam) x_δ := fun x_δ hmax ↦ by
    have hmax_K : IsMaxOn K Set.univ x_δ := by
      rw [isMaxOn_iff] at hmax ⊢
      intro x hx
      have h1 := hmax x hx
      rw [hW_eq x, hW_eq x_δ] at h1
      exact le_of_mul_le_mul_left h1 hc_v
    have hloc : IsLocalMax K x_δ := hmax_K.isLocalMax univ_mem
    have hf0 : fderiv ℝ K x_δ = 0 := hloc.fderiv_eq_zero
    have hf_eq := (hK_fderiv x_δ).fderiv
    rw [hf0] at hf_eq
    set I_sub : E := ∫ y, φ x_δ y • (y - x_δ) ∂volume
    have hI_zero : I_sub = 0 := by
      have happ := ContinuousLinearMap.ext_iff.mp hf_eq.symm I_sub
      simp only [zero_apply, innerSL_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at happ
      have hsq0 : ‖I_sub‖ ^ 2 = 0 := (mul_eq_zero.mp happ).resolve_left (inv_ne_zero hv.ne')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hφ_y_int : Integrable (fun y : E ↦ φ x_δ y • y) volume := by
      have heq : (fun y : E ↦ φ x_δ y • y) =
          fun y ↦ φ x_δ y • (y - x_δ) + φ x_δ y • x_δ := by
        ext y; rw [← smul_add, sub_add_cancel]
      rw [heq]
      exact (hφ_sub_int x_δ).add ((hφ_int x_δ).smul_const x_δ)
    have hnum_vol : ∫ y, φ x_δ y • y ∂volume = K x_δ • x_δ := by
      have hdiff_eq : I_sub = (∫ y, φ x_δ y • y ∂volume) - K x_δ • x_δ := by
        dsimp [I_sub, K]
        have hpt : (fun y : E ↦ φ x_δ y • (y - x_δ)) =
            fun y ↦ φ x_δ y • y - φ x_δ y • x_δ := by
          ext y; rw [smul_sub]
        rw [hpt, integral_sub hφ_y_int ((hφ_int x_δ).smul_const x_δ), integral_smul_const]
      exact sub_eq_zero.mp (hdiff_eq.symm.trans hI_zero)
    have hnum_gauss : ∫ y, w y • y ∂(isotropicGaussian E x_δ v) =
        (c_v * K x_δ) • x_δ := by
      rw [isotropicGaussian_eq_withDensity x_δ hv,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hnn : ∀ y : E, 0 ≤ c_v * Real.exp (-‖y - x_δ‖ ^ 2 / (2 * v)) := fun _ ↦ by positivity
      have hpt : (fun y : E ↦
          (ENNReal.ofReal (c_v * Real.exp (-‖y - x_δ‖ ^ 2 / (2 * v)))).toReal • (w y • y)) =
          fun y ↦ c_v • (φ x_δ y • y) := by
        ext y
        rw [ENNReal.toReal_ofReal (hnn y), smul_smul, mul_assoc, ← smul_smul]
      rw [integral_congr_ae (.of_forall fun y ↦ congrFun hpt y), integral_smul, hnum_vol,
        smul_smul]
    rw [Function.IsFixedPt, proxEstimator_def]
    change (W x_δ)⁻¹ • ∫ y, w y • y ∂(isotropicGaussian E x_δ v) = x_δ
    rw [hnum_gauss, hW_eq x_δ, inv_smul_smul₀ (mul_pos hc_v (hK_pos x_δ)).ne']
  have hex_max : ∃ x_δ : E, IsMaxOn W Set.univ x_δ := by
    have hvanish : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : E, R < ‖x‖ → K x ≤ K 0 / 2 := by
      by_contra! hnot
      choose x_seq hx_norm hx_gt using fun n : ℕ ↦ hnot n (Nat.cast_nonneg n)
      have hpt_lim : ∀ y : E, Tendsto (fun n : ℕ ↦ φ (x_seq n) y) atTop (𝓝 0) := fun y ↦ by
        by_cases hwy : w y = 0
        · simp [φ, hwy]
        · have hnorm_atTop : Tendsto (fun n : ℕ ↦ ‖x_seq n‖) atTop atTop :=
            tendsto_atTop_mono (fun n ↦ (hx_norm n).le) tendsto_natCast_atTop_atTop
          have hsub_atTop : Tendsto (fun n : ℕ ↦ ‖y - x_seq n‖) atTop atTop := by
            have hlim : Tendsto (fun n : ℕ ↦ ‖x_seq n‖ + (-‖y‖)) atTop atTop :=
              hnorm_atTop.atTop_add tendsto_const_nhds
            refine tendsto_atTop_mono (fun n ↦ ?_) hlim
            have htri : ‖x_seq n‖ ≤ ‖y‖ + ‖y - x_seq n‖ := by
              simpa only [sub_sub_cancel] using norm_sub_le y (y - x_seq n)
            linarith
          have hsq_atTop : Tendsto (fun n : ℕ ↦ ‖y - x_seq n‖ ^ 2 / (2 * v)) atTop atTop :=
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub_atTop).atTop_div_const
              (by positivity)
          have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-‖y - x_seq n‖ ^ 2 / (2 * v)))
              atTop (𝓝 0) := by
            have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq_atTop)
            exact h1.congr fun n ↦ by simp only [Function.comp_apply, neg_div]
          simpa using hexp_zero.mul_const (w y)
      have hint_lim : Tendsto (fun n : ℕ ↦ K (x_seq n)) atTop (𝓝 (∫ _ : E, (0 : ℝ) ∂volume)) :=
        tendsto_integral_of_dominated_convergence w
          (fun n ↦ (hφ_int (x_seq n)).aestronglyMeasurable) hint
          (fun n ↦ .of_forall fun y ↦ by
            dsimp only [φ]
            rw [Real.norm_of_nonneg
              (mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg f δ y))]
            exact mul_le_of_le_one_left (gibbsWeight_nonneg f δ y)
              (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
          (.of_forall hpt_lim)
      rw [integral_zero] at hint_lim
      have hK0_pos : 0 < K 0 / 2 := half_pos (hK_pos 0)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hint_lim.eventually (Iio_mem_nhds hK0_pos))
      linarith [hx_gt N, Set.mem_Iio.mp (hN N le_rfl)]
    obtain ⟨R, hR_nn, hR⟩ := hvanish
    have hK_cont : Continuous K :=
      Differentiable.continuous fun x ↦ (hK_fderiv x).differentiableAt
    have hW_cont : Continuous W := by
      rw [show W = fun x ↦ c_v * K x from funext hW_eq]
      exact continuous_const.mul hK_cont
    have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R := by simp [hR_nn]
    obtain ⟨x_δ, hx_ball, hx_max_ball⟩ :=
      (isCompact_closedBall (0 : E) R).exists_isMaxOn ⟨0, h0_mem⟩ hW_cont.continuousOn
    rw [isMaxOn_iff] at hx_max_ball
    refine ⟨x_δ, isMaxOn_iff.mpr fun x _ ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · exact hx_max_ball x hx
    · have hnorm_gt : R < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx
      have hWx_le : W x ≤ W 0 / 2 := by
        rw [hW_eq x, hW_eq 0]
        linarith [mul_le_mul_of_nonneg_left (hR x hnorm_gt) hc_v.le]
      have hW0_le : W 0 ≤ W x_δ := hx_max_ball 0 h0_mem
      linarith [hW_pos 0]
  obtain ⟨x_δ, hx_max⟩ := hex_max
  exact ⟨hW_pos, hopt, x_δ, hx_max, hopt x_δ hx_max⟩

/-- Deterministic bias bound in the fixed-parameter regime `δ_k ≡ δ > 0` under `γ`-strong
convexity of `f`: every iterate satisfies
`‖x_k - xStar‖ ≤ q^k ‖x₀ - xStar‖ + (1 - q)⁻¹ √(n δ / (γ + λ⁻¹))`. -/
theorem norm_barycentricFBIter_const_sub_le_of_strongConvex {f : E → EReal} {h : E → ℝ}
    {gradH : E → E} {γ L lam δ : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) (hδ : 0 < δ) {xStar : E}
    (hxStar : IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar) (x₀ : E) (k : ℕ) :
    let q : ℝ := 1 / (1 + lam * γ)
    ‖barycentricFBIter f gradH (fun _ ↦ δ) lam x₀ k - xStar‖ ≤
      q ^ k * ‖x₀ - xStar‖ +
        (1 - q)⁻¹ * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ / (γ + lam⁻¹)) := by
  intro q
  have hrec := norm_barycentricFBIter_sub_le_of_strongConvex hprop hlsc hγ hsc hint hh hg hL
    hLip hlam0 hlamL (fun _ ↦ hδ) hxStar x₀ k
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set ε : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) * δ / (γ + lam⁻¹))
  have hsum_le : ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * ε ≤ (1 - q)⁻¹ * ε := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Finset.sum_range_reflect (fun i ↦ q ^ i) k, geom_sum_eq hq1.ne]
    have hrew : (q ^ k - 1) / (q - 1) = (1 - q ^ k) * (1 - q)⁻¹ := by
      have hne1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
      field_simp [hne1, h1q.ne']; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq0 k])
      (inv_nonneg.mpr h1q.le)).trans_eq (one_mul _)
  exact hrec.trans (add_le_add_right hsum_le _)

end FixedParameterRegime

/-! ### Counterexample to Exponential Convergence under Polynomial Smoothing -/

section PolynomialSmoothingErratum

private def halfQuadOrthantPotential (y : EuclideanSpace ℝ (Fin 1)) : EReal :=
  ((y 0 ^ 2 / 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator (nonnegOrthant 1) y

private lemma halfQuadOrthantPotential_props :
    VariationalAnalysis.IsProperPotential halfQuadOrthantPotential ∧
      LowerSemicontinuous halfQuadOrthantPotential ∧
      VariationalAnalysis.IsStronglyConvexWith 1 halfQuadOrthantPotential ∧
      (interior {y : EuclideanSpace ℝ (Fin 1) | halfQuadOrthantPotential y ≠ ⊤}).Nonempty ∧
      IsMinOn (fun y ↦ halfQuadOrthantPotential y + ((0 : ℝ) : EReal)) Set.univ 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nonnegOrthant 1 := fun _ ↦ le_rfl
  have hprop : VariationalAnalysis.IsProperPotential halfQuadOrthantPotential := by
    refine ⟨fun y ↦ ?_, 0, ?_⟩
    · dsimp [halfQuadOrthantPotential]
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
        (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ _)))
    · rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_mem h0_mem, add_zero]
      exact EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous halfQuadOrthantPotential := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 / 2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow 2).div_const 2)
    have hlsc_ind :
        LowerSemicontinuous (VariationalAnalysis.charIndicator (nonnegOrthant 1)) :=
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_nonnegOrthant 1)
    have heq : halfQuadOrthantPotential = fun y ↦
        VariationalAnalysis.charIndicator (nonnegOrthant 1) y + ((y 0 ^ 2 / 2 : ℝ) : EReal) :=
      funext fun y ↦ add_comm _ _
    rw [heq]
    exact lowerSemicontinuous_add_continuous_coe hlsc_ind hcont
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 halfQuadOrthantPotential := by
    rw [VariationalAnalysis.isStronglyConvexWith_iff]
    have hsub_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
        halfQuadOrthantPotential y - (((1 : ℝ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) =
          VariationalAnalysis.charIndicator (nonnegOrthant 1) y := fun y ↦ by
      have hn : ‖y‖ ^ 2 = y 0 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [hn]
      by_cases hy : y ∈ nonnegOrthant 1
      · rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_mem hy, add_zero,
          ← EReal.coe_sub]
        congr 1; ring
      · rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_notMem hy,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
    simp_rw [hsub_eq]
    exact VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_nonnegOrthant 1)
  have hdom_eq : {y : EuclideanSpace ℝ (Fin 1) | halfQuadOrthantPotential y ≠ ⊤} =
      nonnegOrthant 1 := by
    ext y
    rw [Set.mem_ofPred_eq]
    by_cases hy : y ∈ nonnegOrthant 1
    · rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_mem hy, add_zero]
      exact iff_of_true (EReal.coe_ne_top _) hy
    · rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact iff_of_false (fun h ↦ h rfl) hy
  have hint : (interior {y : EuclideanSpace ℝ (Fin 1) | halfQuadOrthantPotential y ≠ ⊤}).Nonempty :=
    hdom_eq ▸ interior_nonnegOrthant_nonempty 1
  have hmin : IsMinOn (fun y ↦ halfQuadOrthantPotential y + ((0 : ℝ) : EReal)) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro y
    simp only [EReal.coe_zero, add_zero, halfQuadOrthantPotential, PiLp.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      VariationalAnalysis.charIndicator_of_mem h0_mem]
    exact add_nonneg (EReal.coe_nonneg.mpr (by positivity))
      (VariationalAnalysis.charIndicator_nonneg _ _)
  exact ⟨hprop, hlsc, hsc, hint, hmin⟩

private lemma gibbsWeight_halfQuadOrthant_le_one {δ : ℝ} (hδ : 0 < δ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    gibbsWeight halfQuadOrthantPotential δ y ≤ 1 := by
  by_cases hy : y ∈ nonnegOrthant 1
  · have hval : halfQuadOrthantPotential y = ((y 0 ^ 2 / 2 : ℝ) : EReal) := by
      rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_mem hy, add_zero]
    rw [gibbsWeight_eq_exp_neg_div (by rw [hval]; exact EReal.coe_ne_top _)
        (by rw [hval]; exact EReal.coe_ne_bot _) δ,
      hval, EReal.toReal_coe]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hδ.le)
  · have htop : halfQuadOrthantPotential y = ⊤ := by
      rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [gibbsWeight_eq_zero_of_eq_top hδ htop]
    exact zero_le_one

private lemma integrable_gibbsWeight_halfQuadOrthant_gaussian {δ : ℝ} (hδ : 0 < δ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    Integrable (gibbsWeight halfQuadOrthantPotential δ)
        (isotropicGaussian (EuclideanSpace ℝ (Fin 1)) u (δ * 1)) ∧
      Integrable (fun y ↦ gibbsWeight halfQuadOrthantPotential δ y • y)
        (isotropicGaussian (EuclideanSpace ℝ (Fin 1)) u (δ * 1)) := by
  set γ_u := isotropicGaussian (EuclideanSpace ℝ (Fin 1)) u (δ * 1)
  have hlsc := halfQuadOrthantPotential_props.2.1
  have hm_w : Measurable (gibbsWeight halfQuadOrthantPotential δ) :=
    (EReal.exp_monotone.measurable.comp
      ((Measurable.const_mul hlsc.measurable _).neg)).ennreal_toReal
  have hw_int : Integrable (gibbsWeight halfQuadOrthantPotential δ) γ_u := by
    refine (integrable_const (1 : ℝ)).mono' hm_w.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
    exact gibbsWeight_halfQuadOrthant_le_one hδ y
  have hid_int : Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) γ_u := by
    dsimp [γ_u]
    rw [isotropicGaussian_def]
    have hgauss : Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      ProbabilityTheory.IsGaussian.hasGaussianLaw_id.integrable
    have hmap : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ u + Real.sqrt (δ * 1) • z)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (integrable_const u).add (hgauss.smul (Real.sqrt (δ * 1)))
    exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr hmap
  have hwy_int : Integrable (fun y ↦ gibbsWeight halfQuadOrthantPotential δ y • y) γ_u := by
    refine hid_int.norm.mono' (hm_w.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (gibbsWeight_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg y) (gibbsWeight_halfQuadOrthant_le_one hδ y)
  exact ⟨hw_int, hwy_int⟩

private lemma proxEstimator_halfQuadOrthant_nonneg {δ : ℝ} (hδ : 0 < δ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ (proxEstimator halfQuadOrthantPotential δ 1 z) 0 := by
  obtain ⟨_, hwy_int⟩ := integrable_gibbsWeight_halfQuadOrthant_gaussian hδ z
  rw [proxEstimator_def, PiLp.smul_apply, smul_eq_mul]
  have hden_nn : 0 ≤ (∫ y, gibbsWeight halfQuadOrthantPotential δ y
      ∂isotropicGaussian (EuclideanSpace ℝ (Fin 1)) z (δ * 1))⁻¹ :=
    inv_nonneg.mpr (integral_nonneg (gibbsWeight_nonneg _ _))
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hwy_int).symm
  change 0 ≤ _ * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    (∫ y, gibbsWeight halfQuadOrthantPotential δ y • y
      ∂isotropicGaussian (EuclideanSpace ℝ (Fin 1)) z (δ * 1))
  rw [hproj]
  refine mul_nonneg hden_nn (integral_nonneg fun y ↦ ?_)
  change 0 ≤ gibbsWeight halfQuadOrthantPotential δ y * y 0
  by_cases hy : y ∈ nonnegOrthant 1
  · exact mul_nonneg (gibbsWeight_nonneg _ _ _) (hy 0)
  · have htop : halfQuadOrthantPotential y = ⊤ := by
      rw [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [gibbsWeight_eq_zero_of_eq_top hδ htop, zero_mul]

private lemma proxEstimator_halfQuadOrthant_zero_apply {δ : ℝ} (hδ : 0 < δ) :
    (proxEstimator halfQuadOrthantPotential δ 1 0) 0 = Real.sqrt (δ / Real.pi) := by
  have hprop_all := halfQuadOrthantPotential_props
  have hlsc_ind :
      LowerSemicontinuous (VariationalAnalysis.charIndicator (nonnegOrthant 1)) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_nonnegOrthant 1)
  have hgw_eq : gibbsWeight (proxEnergy halfQuadOrthantPotential 1 0) δ =
      gibbsWeight (proxEnergy (VariationalAnalysis.charIndicator (nonnegOrthant 1)) 1 0)
        (δ / 2) := by
    ext y
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 1)) - y‖ ^ 2 = y 0 ^ 2 := by
      rw [zero_sub, norm_neg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    by_cases hy : y ∈ nonnegOrthant 1
    · have h1 : proxEnergy halfQuadOrthantPotential 1 0 y = ((y 0 ^ 2 : ℝ) : EReal) := by
        rw [proxEnergy_apply, hn]
        simp only [halfQuadOrthantPotential, VariationalAnalysis.charIndicator_of_mem hy,
          add_zero, mul_one, ← EReal.coe_add]
        congr 1; ring
      have h2 : proxEnergy (VariationalAnalysis.charIndicator (nonnegOrthant 1)) 1 0 y =
          ((y 0 ^ 2 / 2 : ℝ) : EReal) := by
        rw [proxEnergy_apply, hn, VariationalAnalysis.charIndicator_of_mem hy, zero_add, mul_one]
      rw [gibbsWeight_eq_exp_neg_div (by rw [h1]; exact EReal.coe_ne_top _)
          (by rw [h1]; exact EReal.coe_ne_bot _) δ,
        gibbsWeight_eq_exp_neg_div (by rw [h2]; exact EReal.coe_ne_top _)
          (by rw [h2]; exact EReal.coe_ne_bot _) (δ / 2),
        h1, h2, EReal.toReal_coe, EReal.toReal_coe]
      congr 1; field_simp [hδ.ne']
    · have h1 : proxEnergy halfQuadOrthantPotential 1 0 y = ⊤ := by
        rw [proxEnergy_apply, halfQuadOrthantPotential,
          VariationalAnalysis.charIndicator_of_notMem hy,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe]
      have h2 : proxEnergy (VariationalAnalysis.charIndicator (nonnegOrthant 1)) 1 0 y = ⊤ := by
        rw [proxEnergy_apply, VariationalAnalysis.charIndicator_of_notMem hy, EReal.top_add_coe]
      rw [gibbsWeight_eq_zero_of_eq_top hδ h1,
        gibbsWeight_eq_zero_of_eq_top (half_pos hδ) h2]
  have hmeas_eq : gibbsMeasure (proxEnergy halfQuadOrthantPotential 1 0) δ =
      gibbsMeasure (proxEnergy (VariationalAnalysis.charIndicator (nonnegOrthant 1)) 1 0)
        (δ / 2) := by
    rw [gibbsMeasure_def, gibbsMeasure_def, gibbsPartition_def, gibbsPartition_def, hgw_eq]
  have hest_eq : proxEstimator halfQuadOrthantPotential δ 1 0 =
      projEstimator (nonnegOrthant 1) (δ / 2) 0 := by
    rw [proxEstimator_eq_integral_gibbsMeasure hprop_all.2.1 hδ zero_lt_one 0, hmeas_eq,
      ← proxEstimator_eq_integral_gibbsMeasure hlsc_ind (half_pos hδ) zero_lt_one 0,
      proxEstimator_charIndicator_eq_projEstimator (isClosed_nonnegOrthant 1) (half_pos hδ) 0]
  rw [hest_eq, projEstimator_nonnegOrthant_zero_apply 1 (half_pos hδ) 0]
  congr 1; ring

private lemma proxEstimator_halfQuadOrthant_zero_le_of_nonneg {δ : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : 0 ≤ z 0) :
    (proxEstimator halfQuadOrthantPotential δ 1 0) 0 ≤
      (proxEstimator halfQuadOrthantPotential δ 1 z) 0 := by
  have hprop_all := halfQuadOrthantPotential_props
  have hwc_zero : IsWeakConvexEReal 0 halfQuadOrthantPotential := by
    refine IsWeakConvexEReal.mono (ρ₁ := -1) (ρ₂ := 0) (by norm_num) ?_
    rw [isWeakConvexEReal_def, neg_neg]
    exact hprop_all.2.2.1
  set v_wt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u y ↦ Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))) * gibbsWeight halfQuadOrthantPotential δ y
  set c_δ : ℝ := (2 * Real.pi * (δ * 1)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2)
  have hc_δ : 0 < c_δ := by dsimp [c_δ]; positivity
  have hv_props : ∀ u : EuclideanSpace ℝ (Fin 1),
      0 < ∫ y, v_wt u y ∂volume ∧
      Integrable (v_wt u) volume ∧
      Integrable (fun y ↦ v_wt u y * y 0) volume ∧
      (proxEstimator halfQuadOrthantPotential δ 1 u) 0 =
        (∫ y, v_wt u y ∂volume)⁻¹ * ∫ y, v_wt u y * y 0 ∂volume := fun u ↦ by
    obtain ⟨hw_u, hwy_u⟩ := integrable_gibbsWeight_halfQuadOrthant_gaussian hδ u
    have hZ_u : 0 < gibbsPartition (proxEnergy halfQuadOrthantPotential 1 u) δ :=
      gibbsPartition_proxEnergy_pos_of_nonempty_interior hprop_all.1 hprop_all.2.1 hwc_zero
        hprop_all.2.2.2.1 hδ zero_lt_one (by norm_num) u
    have hden_eq := integral_gibbsWeight_isotropicGaussian_eq halfQuadOrthantPotential hδ
      zero_lt_one u
    rw [isotropicGaussian_eq_withDensity u (mul_pos hδ zero_lt_one)] at hw_u hwy_u hden_eq
    have hmeas_g : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1)))) := by fun_prop
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas_g.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hw_u hwy_u
    have hv_int : Integrable (v_wt u) volume := by
      refine (hw_u.const_mul c_δ⁻¹).congr (.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))) := by positivity
      dsimp only [Pi.smul_apply, smul_eq_mul, v_wt]
      dsimp only [c_δ] at hnn ⊢
      rw [ENNReal.toReal_ofReal hnn, ← mul_assoc, inv_mul_cancel_left₀ hc_δ.ne']
    have hvy_int : Integrable (fun y ↦ v_wt u y * y 0) volume := by
      have hproj_int := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hwy_u
      refine (hproj_int.const_mul c_δ⁻¹).congr (.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))) := by positivity
      change c_δ⁻¹ * ((ENNReal.ofReal (c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))))).toReal *
        (gibbsWeight halfQuadOrthantPotential δ y * y 0)) = v_wt u y * y 0
      dsimp only [c_δ] at hnn ⊢
      rw [ENNReal.toReal_ofReal hnn]
      dsimp only [v_wt]
      field_simp [hc_δ.ne']
    have hint_den : ∫ y, gibbsWeight halfQuadOrthantPotential δ y
        ∂isotropicGaussian (EuclideanSpace ℝ (Fin 1)) u (δ * 1) =
        c_δ * ∫ y, v_wt u y ∂volume := by
      rw [isotropicGaussian_eq_withDensity u (mul_pos hδ zero_lt_one),
        integral_withDensity_eq_integral_toReal_smul hmeas_g
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))) := by positivity
      dsimp only [c_δ] at hnn ⊢
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_assoc]
    have hpos_v : 0 < ∫ y, v_wt u y ∂volume := by
      have h1 := integral_gibbsWeight_isotropicGaussian_eq halfQuadOrthantPotential hδ
        zero_lt_one u
      rw [hint_den] at h1
      exact pos_of_mul_pos_right (h1.symm ▸ mul_pos hc_δ hZ_u) hc_δ.le
    obtain ⟨_, hwy_orig⟩ := integrable_gibbsWeight_halfQuadOrthant_gaussian hδ u
    have hint_num : (∫ y, gibbsWeight halfQuadOrthantPotential δ y • y
        ∂isotropicGaussian (EuclideanSpace ℝ (Fin 1)) u (δ * 1)) 0 =
        c_δ * ∫ y, v_wt u y * y 0 ∂volume := by
      have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hwy_orig).symm
      change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (∫ y, gibbsWeight halfQuadOrthantPotential δ y • y
          ∂isotropicGaussian (EuclideanSpace ℝ (Fin 1)) u (δ * 1)) = _
      rw [hproj, isotropicGaussian_eq_withDensity u (mul_pos hδ zero_lt_one),
        integral_withDensity_eq_integral_toReal_smul hmeas_g
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))) := by positivity
      change (ENNReal.ofReal (c_δ * Real.exp (-‖y - u‖ ^ 2 / (2 * (δ * 1))))).toReal *
        (gibbsWeight halfQuadOrthantPotential δ y * y 0) = _
      dsimp only [c_δ] at hnn ⊢
      rw [ENNReal.toReal_ofReal hnn]
      dsimp only [v_wt]; ring
    have hest_u : (proxEstimator halfQuadOrthantPotential δ 1 u) 0 =
        (∫ y, v_wt u y ∂volume)⁻¹ * ∫ y, v_wt u y * y 0 ∂volume := by
      rw [proxEstimator_def, PiLp.smul_apply, smul_eq_mul, hint_den, hint_num, mul_inv]
      field_simp [hc_δ.ne']
    exact ⟨hpos_v, hv_int, hvy_int, hest_u⟩
  obtain ⟨hZ₀, hv₀_int, hvy₀_int, hest0⟩ := hv_props 0
  obtain ⟨hZ_z, hvz_int, hvyz_int, hestz⟩ := hv_props z
  set c : ℝ := Real.exp (-(z 0 ^ 2) / (2 * δ))
  have hc : 0 < c := Real.exp_pos _
  set a : ℝ := z 0 / δ
  have ha : 0 ≤ a := div_nonneg hz hδ.le
  have hwt_rel : ∀ y : EuclideanSpace ℝ (Fin 1), v_wt z y = c * Real.exp (a * y 0) * v_wt 0 y :=
    fun y ↦ by
    have hn0 : ‖y - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = y 0 ^ 2 := by
      rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hnz : ‖y - z‖ ^ 2 = (y 0 - z 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    dsimp only [v_wt, c, a]
    rw [hn0, hnz, mul_one, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp [hδ.ne']; ring
  set Z₀ : ℝ := ∫ y, v_wt 0 y ∂volume
  set Z_z : ℝ := ∫ y, v_wt z y ∂volume
  set m : ℝ := Z₀⁻¹ * ∫ y, v_wt 0 y * y 0 ∂volume
  rw [hest0, hestz]
  change m ≤ Z_z⁻¹ * ∫ y, v_wt z y * y 0 ∂volume
  have hpt_nn : ∀ y : EuclideanSpace ℝ (Fin 1),
      0 ≤ c⁻¹ * (v_wt z y * y 0 - m * v_wt z y) -
        Real.exp (a * m) * (v_wt 0 y * y 0 - m * v_wt 0 y) := fun y ↦ by
    have hsame : 0 ≤ (y 0 - m) * (Real.exp (a * y 0) - Real.exp (a * m)) := by
      rcases le_total m (y 0) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ha)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ha)))
    have hv0_nn : 0 ≤ v_wt 0 y := mul_nonneg (Real.exp_pos _).le (gibbsWeight_nonneg _ _ _)
    refine (mul_nonneg hv0_nn hsame).trans_eq ?_
    rw [hwt_rel y]
    field_simp [hc.ne']
  have hint_nn : 0 ≤ ∫ y, (c⁻¹ * (v_wt z y * y 0 - m * v_wt z y) -
      Real.exp (a * m) * (v_wt 0 y * y 0 - m * v_wt 0 y)) ∂volume :=
    integral_nonneg fun y ↦ hpt_nn y
  have hterm1_int : Integrable (fun y ↦ c⁻¹ * (v_wt z y * y 0 - m * v_wt z y)) volume :=
    ((hvyz_int.sub (hvz_int.const_mul m)).const_mul c⁻¹)
  have hterm2_int :
      Integrable (fun y ↦ Real.exp (a * m) * (v_wt 0 y * y 0 - m * v_wt 0 y)) volume :=
    ((hvy₀_int.sub (hv₀_int.const_mul m)).const_mul (Real.exp (a * m)))
  have hdiffz_int : Integrable (fun y ↦ v_wt z y * y 0) volume := hvyz_int
  have hmulz_int : Integrable (fun y ↦ m * v_wt z y) volume := hvz_int.const_mul m
  have hdiff0_int : Integrable (fun y ↦ v_wt 0 y * y 0) volume := hvy₀_int
  have hmul0_int : Integrable (fun y ↦ m * v_wt 0 y) volume := hv₀_int.const_mul m
  rw [integral_sub hterm1_int hterm2_int, integral_const_mul, integral_sub hdiffz_int hmulz_int,
    integral_const_mul, integral_const_mul, integral_sub hdiff0_int hmul0_int,
    integral_const_mul] at hint_nn
  have hm_cancel : (∫ y, v_wt 0 y * y 0 ∂volume) - m * Z₀ = 0 := by
    dsimp only [m]
    rw [mul_right_comm, inv_mul_cancel₀ hZ₀.ne', one_mul, sub_self]
  change 0 ≤ c⁻¹ * ((∫ y, v_wt z y * y 0 ∂volume) - m * Z_z) -
    Real.exp (a * m) * ((∫ y, v_wt 0 y * y 0 ∂volume) - m * Z₀) at hint_nn
  rw [hm_cancel, mul_zero, sub_zero] at hint_nn
  have hdiff_nn : 0 ≤ (∫ y, v_wt z y * y 0 ∂volume) - m * Z_z :=
    nonneg_of_mul_nonneg_right hint_nn (inv_pos.mpr hc)
  exact ((le_div_iff₀ hZ_z).mpr (by linarith)).trans_eq (div_eq_inv_mul _ _)

/-- Counterexample refuting exponential decay `‖x_k - xStar‖ = O(p^{k / 2})` under polynomial
smoothing `δ_k = O(k^{-r})` (`r > 2`): on `EuclideanSpace ℝ (Fin 1)` with `γ = 1`,
`f(y) = y_0^2 / 2 + ι_{[0, ∞)}(y_0)`, `h = 0`, `L = 1`, `lam = 1`, `x₀ = 0`, `xStar = 0`,
`r = 4 > 2`, and `δ_k = (k + 1)^{-4}`, all hypotheses of the strongly convex convergence theorem
hold, yet `((k : ℝ) + 1) ^ (-2 : ℝ) / √π ≤ ‖x_{k + 1} - xStar‖` for every `k : ℕ`, so
`‖x_k - xStar‖` is not `O(p^{k / 2})` for any `p ∈ (0, 1)`. -/
theorem erratum_corollary_polynomial_not_exponential :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal)
      (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (γ L lam r : ℝ) (hL : 0 < L) (δ : ℕ → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin 1)),
      VariationalAnalysis.IsProperPotential f ∧
      LowerSemicontinuous f ∧
      0 < γ ∧
      VariationalAnalysis.IsStronglyConvexWith γ f ∧
      (interior {y : EuclideanSpace ℝ (Fin 1) | f y ≠ ⊤}).Nonempty ∧
      ConvexOn ℝ Set.univ h ∧
      (∀ z, HasGradientAt h (gradH z) z) ∧
      LipschitzWith ⟨L, hL.le⟩ gradH ∧
      0 < lam ∧
      lam < 2 / L ∧
      IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar ∧
      (∀ k, 0 < δ k) ∧
      Summable (fun k ↦ Real.sqrt (δ k)) ∧
      Tendsto δ atTop (𝓝 0) ∧
      2 < r ∧
      (δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-r))) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ¬ ((fun k : ℕ ↦ ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖) =O[atTop]
          (fun k : ℕ ↦ p ^ ((k : ℝ) / 2))) := by
  obtain ⟨hprop, hlsc, hsc, hint, hmin⟩ := halfQuadOrthantPotential_props
  set δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(4 : ℝ))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  have hsqrt_δ : ∀ k : ℕ, Real.sqrt (δ k) = ((k : ℝ) + 1) ^ (-(2 : ℝ)) := fun k ↦ by
    dsimp [δ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ) + 1)]
    norm_num
  have hδ_sum : Summable (fun k ↦ Real.sqrt (δ k)) := by
    have heq : (fun k : ℕ ↦ Real.sqrt (δ k)) =
        fun k : ℕ ↦ (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (k + 1) := by
      ext k
      rw [hsqrt_δ k]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
    rw [heq]
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hδ_O : δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(4 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Real.norm_of_nonneg (hδ_pos k).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), one_mul]
    exact Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by norm_num)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hsq_lim := hδ_sum.tendsto_atTop_zero
    have heq : δ = fun k ↦ (Real.sqrt (δ k)) ^ 2 := by
      ext k; exact (Real.sq_sqrt (hδ_pos k).le).symm
    rw [heq]
    simpa using hsq_lim.pow 2
  refine ⟨halfQuadOrthantPotential, fun _ ↦ 0, fun _ ↦ 0, 1, 1, 1, 4, one_pos, δ, 0, 0,
    hprop, hlsc, one_pos, hsc, hint, convexOn_const 0 convex_univ,
    fun x ↦ hasGradientAt_const x 0,
    (LipschitzWith.const 0).weaken zero_le_one, one_pos, by norm_num,
    hmin, hδ_pos, hδ_sum, hδ_lim, by norm_num, hδ_O, ?_⟩
  intro p hp hO_exp
  rcases hp with ⟨hp0, hp1⟩
  set x := barycentricFBIter halfQuadOrthantPotential (fun _ ↦ 0) δ 1 0
  have hx_nonneg : ∀ k : ℕ, 0 ≤ (x k) 0 := by
    intro k
    cases k with
    | zero => simp [x]
    | succ k =>
      dsimp [x]
      rw [barycentricFBIter_succ, barycentricFBStep_apply, smul_zero, sub_zero]
      exact proxEstimator_halfQuadOrthant_nonneg (hδ_pos k) (x k)
  have hx_lb : ∀ k : ℕ, ((k : ℝ) + 1) ^ (-(2 : ℝ)) / Real.sqrt Real.pi ≤ ‖x (k + 1) - 0‖ :=
    fun k ↦ by
    have hstep_eq : x (k + 1) = proxEstimator halfQuadOrthantPotential (δ k) 1 (x k) := by
      dsimp [x]; rw [barycentricFBIter_succ, barycentricFBStep_apply, smul_zero, sub_zero]
    have hcoord_lb : ((k : ℝ) + 1) ^ (-(2 : ℝ)) / Real.sqrt Real.pi ≤ (x (k + 1)) 0 := by
      rw [hstep_eq]
      calc ((k : ℝ) + 1) ^ (-(2 : ℝ)) / Real.sqrt Real.pi
          = Real.sqrt (δ k) / Real.sqrt Real.pi := by rw [hsqrt_δ k]
        _ = Real.sqrt (δ k / Real.pi) := (Real.sqrt_div (hδ_pos k).le Real.pi).symm
        _ = (proxEstimator halfQuadOrthantPotential (δ k) 1 0) 0 :=
            (proxEstimator_halfQuadOrthant_zero_apply (hδ_pos k)).symm
        _ ≤ (proxEstimator halfQuadOrthantPotential (δ k) 1 (x k)) 0 :=
            proxEstimator_halfQuadOrthant_zero_le_of_nonneg (hδ_pos k) (hx_nonneg k)
    have hnorm_ge : (x (k + 1)) 0 ≤ ‖x (k + 1) - 0‖ := by
      rw [sub_zero]
      exact (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x (k + 1)) 0)
    exact hcoord_lb.trans hnorm_ge
  obtain ⟨C, hCpos, hCev⟩ := Asymptotics.isBigO_iff'.mp hO_exp
  rw [eventually_atTop] at hCev
  obtain ⟨N₀, hN₀⟩ := hCev
  set a : ℝ := -Real.log p / 2
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hp0 hp1)) two_pos
  have htend : Tendsto
      (fun k : ℕ ↦ (C * Real.sqrt Real.pi / a ^ 2) *
        ((a * ((k : ℝ) + 1)) ^ 2 * Real.exp (-(a * ((k : ℝ) + 1)))))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ a * ((k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop ha
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hlin
    simpa using h1.const_mul (C * Real.sqrt Real.pi / a ^ 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds one_pos))
  set K := max N₀ N₁
  have h1 := hN₀ (K + 1) (Nat.le_succ_of_le (le_max_left _ _))
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp0.le _)] at h1
  have h2 := (hx_lb K).trans h1
  have hexp_eq : p ^ (((K + 1 : ℕ) : ℝ) / 2) = Real.exp (-(a * ((K : ℝ) + 1))) := by
    rw [Real.rpow_def_of_pos hp0, Nat.cast_add, Nat.cast_one]
    congr 1; dsimp [a]; ring
  rw [hexp_eq] at h2
  have hmul_pos : 0 < ((K : ℝ) + 1) ^ (2 : ℝ) * Real.sqrt Real.pi :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr Real.pi_pos)
  have hge1 : 1 ≤ (C * Real.sqrt Real.pi / a ^ 2) *
      ((a * ((K : ℝ) + 1)) ^ 2 * Real.exp (-(a * ((K : ℝ) + 1)))) := by
    have hm := mul_le_mul_of_nonneg_left h2 hmul_pos.le
    have hlhs : (((K : ℝ) + 1) ^ (2 : ℝ) * Real.sqrt Real.pi) *
        (((K : ℝ) + 1) ^ (-(2 : ℝ)) / Real.sqrt Real.pi) = 1 := by
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hrp : ((K : ℝ) + 1) ^ (2 : ℝ) * ((K : ℝ) + 1) ^ (-(2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by positivity : 0 < (K : ℝ) + 1), add_neg_cancel, Real.rpow_zero]
      calc (((K : ℝ) + 1) ^ (2 : ℝ) * Real.sqrt Real.pi) *
            (((K : ℝ) + 1) ^ (-(2 : ℝ)) / Real.sqrt Real.pi)
          = (((K : ℝ) + 1) ^ (2 : ℝ) * ((K : ℝ) + 1) ^ (-(2 : ℝ))) *
              (Real.sqrt Real.pi / Real.sqrt Real.pi) := by ring
        _ = 1 := by rw [hrp, div_self hpi_ne, mul_one]
    have hrhs : (((K : ℝ) + 1) ^ (2 : ℝ) * Real.sqrt Real.pi) *
        (C * Real.exp (-(a * ((K : ℝ) + 1)))) =
        (C * Real.sqrt Real.pi / a ^ 2) *
          ((a * ((K : ℝ) + 1)) ^ 2 * Real.exp (-(a * ((K : ℝ) + 1)))) := by
      rw [Real.rpow_two]
      field_simp [ha.ne']
    rwa [hlhs, hrhs] at hm
  have hlt1 : (C * Real.sqrt Real.pi / a ^ 2) *
      ((a * ((K : ℝ) + 1)) ^ 2 * Real.exp (-(a * ((K : ℝ) + 1)))) < 1 :=
    Set.mem_Iio.mp (hN₁ K (le_max_right _ _))
  linarith

end PolynomialSmoothingErratum

end Papers.arxiv_2607_08670
