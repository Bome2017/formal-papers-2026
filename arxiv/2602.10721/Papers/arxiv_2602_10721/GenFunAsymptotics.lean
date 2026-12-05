module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10721.ReflectedWalkGenFun
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generating Function Asymptotics and Integral Constants

This module formalizes the rising factorial product, the asymptotic integral constants
$J_\ell(c)$ and $K_\ell$, Catalan's constant $G$, exact evaluations for $c = 1$, Gamma-ratio
simplifications, and the Section 4 dominated-convergence limit for the generating-function
series of the range of once-reinforced random walk on the half-line.

## Main declarations

* `Papers.«arxiv-2602.10721».risingProd`: rising product $\prod_{j=0}^{\ell-1} (m + j)$ and its
  telescoping identity
  $\sum_{k=1}^m (\ell + 1) \prod_{j=0}^{\ell-1} (k + j) = \prod_{j=0}^\ell (m + j)$.
* `Papers.«arxiv-2602.10721».JConst`, `Papers.«arxiv-2602.10721».KConst`,
  `Papers.«arxiv-2602.10721».catalanConstant`: integral constants $J_\ell(c)$, $K_\ell$, and
  Catalan's constant $G$, together with integrability and positivity on $(0, \infty)$.
* `Papers.«arxiv-2602.10721».integral_phiFun_two_mul`,
  `Papers.«arxiv-2602.10721».exp_neg_mul_integral_phiFun`,
  `Papers.«arxiv-2602.10721».JConst_one_one`, `Papers.«arxiv-2602.10721».JConst_one_two`: exact
  antiderivative of $\varphi(2y)$ and closed-form evaluations $J_1(1) = \pi / 2$ and
  $J_2(1) = 2 G$.
* `Papers.«arxiv-2602.10721».KConst_mul_gamma_ratio`: Gamma-function coefficient simplification
  relating $K_\ell$ to $J_{\ell+1}(c)$.
* `Papers.«arxiv-2602.10721».hSeriesRHS`,
  `Papers.«arxiv-2602.10721».tendsto_hSeriesRHS_nhdsGT_zero`,
  `Papers.«arxiv-2602.10721».isEquivalent_hSeriesRHS`: the Section 4 Riemann-step dominated
  convergence limit $H_\ell(s) \sim K_\ell (1 - s)^{-(\ell+3)/2}$ as $s \uparrow 1$.

## Source correspondence

Corresponds to `Hu-Ma-Song-Wang-3-6-1.tex` (`arXiv:2602.10721v2`):
* Theorem 1.1 (`\label{thm-1.1}`) and Section 2.2: `JConst`, `KConst_mul_gamma_ratio`, and the
  `ℓ = 1, 2` coefficient simplifications.
* Remark 1.3 (`\label{rem-1.2}`): `catalanConstant`, `JConst_one_one`, `JConst_one_two`.
* Proposition 2.5 (`\label{pro-3.5}`, `(2.18)`, source label `\eqref{3.15}`): `KConst`,
  `KConst_eq_mul_JConst`.
* Section 3 (`(3.4)`–`(3.5)`, source labels `\eqref{4.8}`–`\eqref{4.10}`): `hSeriesRHS`,
  `integral_phiFun_two_mul`, `exp_neg_mul_integral_phiFun`, `tendsto_hSeriesRHS_nhdsGT_zero`,
  `isEquivalent_hSeriesRHS`.

Note on `(3.5)` (source label `\eqref{4.10}`, `o(t)` vs `o(1)`): see `Errata.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2602_10721

/-! ### 1. Rising product and telescoping identities -/

section RisingProd

/-- Rising product `m * (m + 1) * ... * (m + ℓ - 1)`. -/
def risingProd (m ℓ : ℕ) : ℕ :=
  ∏ j ∈ Finset.range ℓ, (m + j)

/-- Definitional unfolding of `risingProd`. -/
theorem risingProd_def (m ℓ : ℕ) :
    risingProd m ℓ = ∏ j ∈ Finset.range ℓ, (m + j) := by rfl

/-- Base case `risingProd m 0 = 1`. -/
@[simp, grind =]
theorem risingProd_zero (m : ℕ) : risingProd m 0 = 1 := by
  simp [risingProd_def]

/-- Step relation `risingProd m (ℓ + 1) = risingProd m ℓ * (m + ℓ)`. -/
theorem risingProd_succ (m ℓ : ℕ) :
    risingProd m (ℓ + 1) = risingProd m ℓ * (m + ℓ) := by
  simp [risingProd_def, Finset.prod_range_succ]

/-- Monotonicity of `risingProd` in the starting index `m`. -/
theorem risingProd_mono {m n : ℕ} (hmn : m ≤ n) (ℓ : ℕ) :
    risingProd m ℓ ≤ risingProd n ℓ := by
  rw [risingProd_def, risingProd_def]
  exact Finset.prod_le_prod fun j _ ↦ Nat.add_le_add_right hmn j

/-- Forward-difference telescoping step for `risingProd`:
`risingProd k (ℓ + 1) - risingProd (k - 1) (ℓ + 1) = (ℓ + 1) * risingProd k ℓ` for `k ≥ 1`. -/
theorem risingProd_sub_telescope {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    risingProd k (ℓ + 1) - risingProd (k - 1) (ℓ + 1) = (ℓ + 1) * risingProd k ℓ := by
  have hshift : risingProd (k - 1) (ℓ + 1) = (k - 1) * risingProd k ℓ := by
    rw [risingProd_def, risingProd_def, Finset.prod_range_succ']
    have hmul : ∏ j ∈ Finset.range ℓ, (k - 1 + (j + 1)) =
        ∏ j ∈ Finset.range ℓ, (k + j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      omega
    rw [hmul, add_zero, mul_comm]
  rw [risingProd_succ, hshift, mul_comm (risingProd k ℓ) (k + ℓ)]
  have hle : k - 1 ≤ k + ℓ := by omega
  rw [← Nat.mul_sub_right_distrib, show k + ℓ - (k - 1) = ℓ + 1 by omega]

/-- Telescoping sum `∑ k ∈ Icc 1 m, (ℓ + 1) * risingProd k ℓ = risingProd m (ℓ + 1)`. -/
theorem sum_Icc_risingProd (m ℓ : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (ℓ + 1) * risingProd k ℓ = risingProd m (ℓ + 1) := by
  induction m with
  | zero =>
    have h0 : risingProd 0 (ℓ + 1) = 0 := by
      rw [risingProd_def, Finset.prod_range_succ']
      simp
    simp [h0]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih,
      ← risingProd_sub_telescope (Nat.succ_pos m) ℓ]
    have hmono : risingProd m (ℓ + 1) ≤ risingProd (m + 1) (ℓ + 1) :=
      risingProd_mono (Nat.le_succ m) (ℓ + 1)
    change risingProd m (ℓ + 1) +
        (risingProd (m + 1) (ℓ + 1) - risingProd (m + 1 - 1) (ℓ + 1)) =
      risingProd (m + 1) (ℓ + 1)
    rw [Nat.add_sub_cancel]
    omega

end RisingProd

/-! ### 2. Integral constants `J_ℓ(c)`, `K_ℓ`, and Catalan's constant `G` -/

section Constants

/-- Asymptotic integral constant `J_ℓ(c) = 2^c * ∫_{Ioi 0} x^{ℓ-1} (e^x / (e^{2x} + 1))^c dx`. -/
noncomputable def JConst (c : ℝ) (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ c * ∫ x in Set.Ioi (0 : ℝ), x ^ (ℓ - 1 : ℕ) * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c

/-- Definitional unfolding of `JConst`. -/
theorem JConst_def (c : ℝ) (ℓ : ℕ) :
    JConst c ℓ =
      (2 : ℝ) ^ c * ∫ x in Set.Ioi (0 : ℝ),
        x ^ (ℓ - 1 : ℕ) * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by rfl

/-- Asymptotic constant `K_ℓ` from Proposition 3.5:
`((ℓ + 1) / 2^{(ℓ + 1) / 2}) * 2^c * ∫_{Ioi 0} x^ℓ (e^x / (e^{2x} + 1))^c dx`. -/
noncomputable def KConst (c : ℝ) (ℓ : ℕ) : ℝ :=
  ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (2 : ℝ) ^ c *
    ∫ x in Set.Ioi (0 : ℝ), x ^ ℓ * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c

/-- Definitional unfolding of `KConst`. -/
theorem KConst_def (c : ℝ) (ℓ : ℕ) :
    KConst c ℓ =
      ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (2 : ℝ) ^ c *
        ∫ x in Set.Ioi (0 : ℝ), x ^ ℓ * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by rfl

/-- Relation `KConst c ℓ = ((ℓ + 1) / 2^((ℓ + 1)/2)) * JConst c (ℓ + 1)`. -/
theorem KConst_eq_mul_JConst (c : ℝ) (ℓ : ℕ) :
    KConst c ℓ = ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * JConst c (ℓ + 1) := by
  rw [KConst_def, JConst_def, Nat.add_sub_cancel, mul_assoc]

/-- Catalan's constant `G = ∑' n : ℕ, (-1)^n / (2n + 1)^2`. -/
noncomputable def catalanConstant : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2

/-- Definitional unfolding of `catalanConstant`. -/
theorem catalanConstant_def :
    catalanConstant = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by rfl

/-- Summability of the alternating series defining `catalanConstant`. -/
theorem summable_catalanConstant :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
  have hp : Summable fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact h2.comp_injective fun a b hab ↦ by omega
  refine Summable.of_norm_bounded hp fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (sq_nonneg _)]

private lemma exp_div_exp_two_mul_add_one_pos (x : ℝ) :
    0 < Real.exp x / (Real.exp (2 * x) + 1) := by
  positivity

private lemma exp_div_exp_two_mul_add_one_le (x : ℝ) :
    Real.exp x / (Real.exp (2 * x) + 1) ≤ Real.exp (-x) := by
  have h1 : Real.exp (2 * x) ≤ Real.exp (2 * x) + 1 := by linarith
  have h2 : Real.exp x / (Real.exp (2 * x) + 1) ≤ Real.exp x / Real.exp (2 * x) :=
    div_le_div_of_nonneg_left (Real.exp_pos x).le (Real.exp_pos (2 * x)) h1
  have h3 : Real.exp x / Real.exp (2 * x) = Real.exp (-x) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  exact h2.trans_eq h3

private lemma exp_div_exp_two_mul_add_one_rpow_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    (Real.exp x / (Real.exp (2 * x) + 1)) ^ c ≤ Real.exp (-c * x) := by
  have hle : (Real.exp x / (Real.exp (2 * x) + 1)) ^ c ≤ (Real.exp (-x)) ^ c :=
    Real.rpow_le_rpow (exp_div_exp_two_mul_add_one_pos x).le
      (exp_div_exp_two_mul_add_one_le x) hc
  have hexp : (Real.exp (-x)) ^ c = Real.exp (-c * x) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  exact hle.trans_eq hexp

private lemma continuous_jIntegrand (c : ℝ) (k : ℕ) :
    Continuous fun x : ℝ ↦ x ^ k * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by
  refine (continuous_pow k).mul ?_
  refine Continuous.rpow_const ?_ (fun x ↦ Or.inl (exp_div_exp_two_mul_add_one_pos x).ne')
  exact Real.continuous_exp.div ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
    continuous_const) (fun x ↦ by positivity)

private lemma integrableOn_pow_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) := by
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ x ^ k) (Set.Ici 0) :=
    (continuous_pow k).continuousOn.locallyIntegrableOn measurableSet_Ici
  have hO : (fun x : ℝ ↦ x ^ k) =O[atTop] fun x : ℝ ↦ Real.exp ((c / 2) * x) := by
    have hlim := (isLittleO_rpow_exp_pos_mul_atTop (k : ℝ) (half_pos hc)).isBigO
    refine hlim.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact Real.rpow_natCast x k
    · ring_nf
  have hIci := integrableOn_exp_neg_mul_of_isBigO_exp (a := c / 2) (b := c) hloc hO (by linarith)
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x) * x ^ k) (Set.Ioi 0) :=
    hIci.mono_set Ioi_subset_Ici_self
  exact hIoi.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi

/-- Integrability on `(0, ∞)` of `x ^ k * (e^x / (e^{2x} + 1))^c` for any `c > 0` and `k : ℕ`. -/
theorem integrableOn_jIntegrand_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ k * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_pow_mul_exp_neg_Ioi hc k).mono'
    ((continuous_jIntegrand c k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 _)
    (Real.rpow_nonneg (exp_div_exp_two_mul_add_one_pos x).le _))]
  exact mul_le_mul_of_nonneg_left (exp_div_exp_two_mul_add_one_rpow_le hc.le x) (pow_nonneg hx0 _)

/-- Integrability on `(0, ∞)` of the integrand in `JConst c ℓ` for `c > 0`. -/
theorem integrableOn_jIntegrand {c : ℝ} (hc : 0 < c) (ℓ : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (ℓ - 1 : ℕ) * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c)
      (Set.Ioi (0 : ℝ)) :=
  integrableOn_jIntegrand_pow hc (ℓ - 1)

private lemma setIntegral_jIntegrand_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < ∫ x in Set.Ioi (0 : ℝ), x ^ k * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by
  have hint := integrableOn_jIntegrand_pow hc k
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ ↦ x ^ k * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg (le_of_lt (Set.mem_Ioi.mp hx)) _)
      (Real.rpow_nonneg (exp_div_exp_two_mul_add_one_pos x).le _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support
      (fun x : ℝ ↦ x ^ k * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c) ∩ Set.Ioi 0 = Set.Ioi 0 := by
    rw [Set.inter_eq_right]
    intro x hx
    rw [Function.mem_support]
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    exact (mul_pos (pow_pos hxpos _)
      (Real.rpow_pos_of_pos (exp_div_exp_two_mul_add_one_pos x) _)).ne'
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Positivity `0 < JConst c ℓ` for `c > 0` and `ℓ ≥ 1` (in fact for all `ℓ : ℕ`). -/
theorem JConst_pos {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) : 0 < JConst c ℓ := by
  rw [JConst_def]
  exact mul_pos (Real.rpow_pos_of_pos zero_lt_two c) (setIntegral_jIntegrand_pos hc (ℓ - 1))

/-- Positivity `0 < KConst c ℓ` for `c > 0` and any `ℓ : ℕ`. -/
theorem KConst_pos {c : ℝ} (hc : 0 < c) (ℓ : ℕ) : 0 < KConst c ℓ := by
  rw [KConst_eq_mul_JConst]
  exact mul_pos (div_pos (by positivity) (Real.rpow_pos_of_pos zero_lt_two _))
    (JConst_pos hc (Nat.succ_pos ℓ))

end Constants

/-! ### 3. Exact antiderivative, `c = 1` evaluations, and Gamma coefficient identities -/

section ExactEvaluations

/-- Exact integral `\int_0^x \phi(2 y)\,dy = \log(e^{2x} + 1) - \log 2 - x` for all `x : ℝ`. -/
theorem integral_phiFun_two_mul (x : ℝ) :
    ∫ y in (0 : ℝ)..x, phiFun (2 * y) = Real.log (Real.exp (2 * x) + 1) - Real.log 2 - x := by
  let F : ℝ → ℝ := fun y ↦ Real.log (Real.exp (2 * y) + 1) - Real.log 2 - y
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x, HasDerivAt F (phiFun (2 * y)) y := fun y _ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) + 1) (2 * Real.exp (2 * y)) y := by
      have h1 := (Real.hasDerivAt_exp (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)
      have hfn : (fun t : ℝ ↦ Real.exp (2 * id t) + 1) = fun t : ℝ ↦ Real.exp (2 * t) + 1 := rfl
      simpa [hfn, mul_comm] using h1.add_const 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp (2 * t) + 1))
        (2 * Real.exp (2 * y) / (Real.exp (2 * y) + 1)) y :=
      hexp.log (by positivity)
    have hsub := (hlog.sub_const (Real.log 2)).sub (hasDerivAt_id y)
    have hfn : ((fun t : ℝ ↦ Real.log (Real.exp (2 * t) + 1) - Real.log 2) - id) = F := rfl
    rw [hfn] at hsub
    refine hsub.congr_deriv ?_
    rw [phiFun_def]
    have hne : Real.exp (2 * y) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hcont : Continuous fun y : ℝ ↦ phiFun (2 * y) := by
    have hfn : (fun y : ℝ ↦ phiFun (2 * y)) =
        fun y ↦ (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := by
      ext y; exact phiFun_def (2 * y)
    rw [hfn]
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const)
      fun y ↦ (by positivity : Real.exp (2 * y) + 1 ≠ 0)
  have hint : IntervalIntegrable (fun y : ℝ ↦ phiFun (2 * y)) volume 0 x :=
    hcont.intervalIntegrable 0 x
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    norm_num [Real.exp_zero]
  have hF_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  change ∫ y in (0 : ℝ)..x, phiFun (2 * y) = F x - F 0 at hF_sub
  rw [hF_sub, hF0, sub_zero]

/-- Exponential antiderivative identity:
`exp (-c * ∫ y in 0..x, phiFun (2 * y)) = 2^c * (exp x / (exp (2 * x) + 1))^c`. -/
theorem exp_neg_mul_integral_phiFun (c x : ℝ) :
    Real.exp (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y)) =
      (2 : ℝ) ^ c * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by
  rw [integral_phiFun_two_mul]
  have hexp_pos : 0 < Real.exp (2 * x) + 1 := by positivity
  have hratio_pos : 0 < Real.exp x / (Real.exp (2 * x) + 1) := exp_div_exp_two_mul_add_one_pos x
  have h2 : (2 : ℝ) ^ c = Real.exp (c * Real.log 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hratio : (Real.exp x / (Real.exp (2 * x) + 1)) ^ c =
      Real.exp (c * x - c * Real.log (Real.exp (2 * x) + 1)) := by
    rw [Real.rpow_def_of_pos hratio_pos, Real.log_div (Real.exp_pos x).ne' hexp_pos.ne',
      Real.log_exp]
    congr 1
    ring
  rw [h2, hratio, ← Real.exp_add]
  congr 1
  ring

/-- Remark 1.2 (`c = 1, ℓ = 1`): `JConst 1 1 = π / 2`. -/
theorem JConst_one_one : JConst 1 1 = Real.pi / 2 := by
  rw [JConst_def, Real.rpow_one]
  simp_rw [Nat.sub_self, pow_zero, one_mul, Real.rpow_one]
  let F : ℝ → ℝ := fun x ↦ Real.arctan (Real.exp x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp x / (Real.exp (2 * x) + 1)) x := fun x _ ↦ by
    have h1 := (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
    have hfn : Real.arctan ∘ Real.exp = F := rfl
    rw [hfn] at h1
    refine h1.congr_deriv ?_
    have h2x : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
      rw [two_mul, Real.exp_add, sq]
    rw [h2x]
    ring
  have hlim : Tendsto F atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp Real.tendsto_exp_atTop
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp x / (Real.exp (2 * x) + 1)) (Set.Ioi (0 : ℝ)) := by
    simpa using integrableOn_jIntegrand zero_lt_one 1
  have hI : ∫ x in Set.Ioi (0 : ℝ), Real.exp x / (Real.exp (2 * x) + 1) =
      Real.pi / 2 - Real.pi / 4 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
    dsimp only [F]
    rw [Real.exp_zero, Real.arctan_one]
  rw [hI]
  ring

private lemma integral_id_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-r * x) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := r) (by norm_num) hr
  have hGamma2 : Real.Gamma 2 = 1 := by simp
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-r * x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
  rw [hcongr, h, hGamma2, mul_one, one_div, Real.inv_rpow hr.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

/-- Remark 1.2 (`c = 1, ℓ = 2`): `JConst 1 2 = 2 * catalanConstant`. -/
theorem JConst_one_two : JConst 1 2 = 2 * catalanConstant := by
  rw [JConst_def, Real.rpow_one, catalanConstant_def]
  simp_rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, Real.rpow_one]
  congr 1
  let F : ℕ → ℝ → ℝ := fun n x ↦ (-1 : ℝ) ^ n * (x * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * x))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n ↦ (Continuous.aestronglyMeasurable (by
      refine continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp ?_))
      exact continuous_const.mul continuous_id)).restrict
  have hF_norm : ∀ n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖F n x‖ₑ ≤
      ENNReal.ofReal (1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    have hpos : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
    have hInt : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * x))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_pow_mul_exp_neg_Ioi hpos 1).congr_fun
        (fun x _ ↦ by simp only [pow_one]) measurableSet_Ioi
    have hcongr : ∫⁻ x in Set.Ioi (0 : ℝ), ‖F n x‖ₑ =
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * x)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      have hnonneg : 0 ≤ x * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * x) :=
        mul_nonneg hx0 (Real.exp_nonneg _)
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hnonneg]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hInt]
    · rw [integral_id_mul_exp_neg_mul_Ioi hpos]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (le_of_lt (Set.mem_Ioi.mp hx)) (Real.exp_nonneg _)
  have hsum_top : ∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖F n x‖ₑ ≠ ⊤ := by
    have hp : Summable fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
      have h2 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ 2 :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact h2.comp_injective fun a b hab ↦ by omega
    refine ne_of_lt ((tsum_le_tsum hF_norm).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hp]
    exact ENNReal.ofReal_lt_top
  have htsum_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * (Real.exp x / (Real.exp (2 * x) + 1)) = ∑' n : ℕ, F n x := fun x hx ↦ by
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    have hr : |-Real.exp (-2 * x)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith
    have hgeom : ∑' n : ℕ, (-Real.exp (-2 * x)) ^ n = (1 + Real.exp (-2 * x))⁻¹ := by
      simpa [sub_neg_eq_add] using tsum_geometric_of_abs_lt_one hr
    have hfactor : Real.exp x / (Real.exp (2 * x) + 1) =
        Real.exp (-x) * (1 + Real.exp (-2 * x))⁻¹ := by
      have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
      have hn2x : Real.exp (-2 * x) = (Real.exp x * Real.exp x)⁻¹ := by
        rw [show (-2 * x) = -(2 * x) by ring, Real.exp_neg, h2x]
      rw [Real.exp_neg, hn2x, h2x]
      have hne : Real.exp x ≠ 0 := Real.exp_ne_zero x
      field_simp [hne]
    rw [hfactor, ← hgeom, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [show -Real.exp (-2 * x) = (-1 : ℝ) * Real.exp (-2 * x) by ring, mul_pow,
      ← Real.exp_nat_mul]
    have hexp_mul : Real.exp (-x) * Real.exp (n * (-2 * x)) =
        Real.exp (-((2 * n + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc x * (Real.exp (-x) * ((-1 : ℝ) ^ n * Real.exp (n * (-2 * x))))
        = (-1 : ℝ) ^ n * (x * (Real.exp (-x) * Real.exp (n * (-2 * x)))) := by ring
      _ = (-1 : ℝ) ^ n * (x * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * x)) := by rw [hexp_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq, integral_tsum hF_meas hsum_top]
  refine tsum_congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
  simp_rw [F, integral_const_mul, integral_id_mul_exp_neg_mul_Ioi hpos]
  ring

/-- Gamma-function coefficient simplification for Theorem 1.1:
`(KConst c ℓ * ((ℓ + 3) / 2)) / Γ((ℓ + 5) / 2) =
  JConst c (ℓ + 1) / (2 ^ ((ℓ - 1) / 2) * Γ((ℓ + 1) / 2))`. -/
theorem KConst_mul_gamma_ratio {c : ℝ} (ℓ : ℕ) :
    (KConst c ℓ * (((ℓ : ℝ) + 3) / 2)) / Real.Gamma (((ℓ : ℝ) + 5) / 2) =
      JConst c (ℓ + 1) / ((2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2)) := by
  have h1 : (((ℓ : ℝ) + 5) / 2) = (((ℓ : ℝ) + 3) / 2) + 1 := by ring
  have h2 : (((ℓ : ℝ) + 3) / 2) = (((ℓ : ℝ) + 1) / 2) + 1 := by ring
  have hne1 : ((ℓ : ℝ) + 3) / 2 ≠ 0 := by positivity
  have hne2 : ((ℓ : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hΓ1 : Real.Gamma (((ℓ : ℝ) + 5) / 2) =
      (((ℓ : ℝ) + 3) / 2) * Real.Gamma (((ℓ : ℝ) + 3) / 2) := by
    rw [h1, Real.Gamma_add_one hne1]
  have hΓ2 : Real.Gamma (((ℓ : ℝ) + 3) / 2) =
      (((ℓ : ℝ) + 1) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2) := by
    rw [h2, Real.Gamma_add_one hne2]
  have hΓ_pos : Real.Gamma (((ℓ : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2) = 2 * (2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) := by
    rw [show (((ℓ : ℝ) + 1) / 2) = 1 + (((ℓ : ℝ) - 1) / 2) by ring,
      Real.rpow_add zero_lt_two, Real.rpow_one]
  rw [KConst_eq_mul_JConst, hΓ1, hΓ2, hpow]
  have h2_ne : (2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [hne1, hne2, hΓ_pos, h2_ne]

/-- Gamma coefficient for `ℓ = 1` in Theorem 1.1: `2^(-(1 : ℝ)/2) * Γ(1/2) = √(π / 2)`. -/
theorem two_rpow_neg_half_mul_gamma_half :
    (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.Gamma (1 / 2) = Real.sqrt (Real.pi / 2) := by
  rw [Real.Gamma_one_half_eq, neg_div, Real.rpow_neg zero_lt_two.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_pos.le]
  ring

/-- Reciprocal Gamma coefficient for `ℓ = 1` in Theorem 1.1:
`1 / (2^(((1 : ℝ) - 2) / 2) * Γ(1 / 2)) = √(2 / π)`. -/
theorem inv_two_rpow_gamma_one :
    1 / ((2 : ℝ) ^ (((1 : ℝ) - 2) / 2) * Real.Gamma (1 / 2)) = Real.sqrt (2 / Real.pi) := by
  have heq : ((1 : ℝ) - 2) / 2 = -(1 : ℝ) / 2 := by ring
  rw [heq, two_rpow_neg_half_mul_gamma_half, one_div, ← Real.sqrt_inv, inv_div]

/-- Reciprocal Gamma coefficient for `ℓ = 2` in Theorem 1.1:
`1 / (2^(((2 : ℝ) - 2) / 2) * Γ(2 / 2)) = 1`. -/
theorem inv_two_rpow_gamma_two :
    1 / ((2 : ℝ) ^ (((2 : ℝ) - 2) / 2) * Real.Gamma (2 / 2)) = 1 := by
  norm_num

end ExactEvaluations

/-! ### 4. Series and integral asymptotic for Section 4 -/

section SeriesAsymptotics

/-- Right-hand side series in Lemma 3.4 / Proposition 3.5:
`((ℓ + 1) / (1 - s)) * ∑' k : ℕ, risingProd (k + 1) ℓ * (s * ∏ i ∈ Ico 1 (k + 1), G_i(s))`. -/
noncomputable def hSeriesRHS (c : ℝ) (ℓ : ℕ) (s : ℝ) : ℝ :=
  ((ℓ + 1 : ℝ) / (1 - s)) *
    ∑' k : ℕ, ((risingProd (k + 1) ℓ : ℝ) * (s * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s))

/-- Definitional unfolding of `hSeriesRHS`. -/
theorem hSeriesRHS_def (c : ℝ) (ℓ : ℕ) (s : ℝ) :
    hSeriesRHS c ℓ s =
      ((ℓ + 1 : ℝ) / (1 - s)) *
        ∑' k : ℕ, ((risingProd (k + 1) ℓ : ℝ) * (s * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s)) := by
  rfl

private lemma risingProd_add_one_le (k ℓ : ℕ) :
    (risingProd (k + 1) ℓ : ℝ) ≤ ((k : ℝ) + (ℓ : ℝ) + 1) ^ ℓ := by
  rw [risingProd_def, Nat.cast_prod]
  calc ∏ j ∈ Finset.range ℓ, ((k + 1 + j : ℕ) : ℝ)
      ≤ ∏ _j ∈ Finset.range ℓ, ((k : ℝ) + (ℓ : ℝ) + 1) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
        have hjlt : j < ℓ := Finset.mem_range.mp hj
        push_cast
        linarith [show (j : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hjlt.le]
    _ = ((k : ℝ) + (ℓ : ℝ) + 1) ^ ℓ := by simp

private lemma prod_Ico_GFun_le_pow {c s : ℝ} (hc : 0 ≤ c) (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s ≤ s ^ k := by
  calc ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s
      ≤ ∏ _i ∈ Finset.Ico 1 (k + 1), s := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · exact (GFun_pos hc (Nat.cast_nonneg i) hs0 hs1).le
        · exact GFun_le_self hc (Nat.cast_nonneg i) hs0 hs1
    _ = s ^ k := by simp

/-- Summability of the series in `hSeriesRHS` for `c ≥ 0` and `s ∈ (0, 1)`. -/
theorem summable_hSeriesRHS {c : ℝ} (hc : 0 ≤ c) (ℓ : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable fun k : ℕ ↦
      (risingProd (k + 1) ℓ : ℝ) * (s * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s) := by
  have hpoly_bound : Summable fun k : ℕ ↦ ((k : ℝ) + (ℓ : ℝ) + 1) ^ ℓ * s ^ k := by
    have hpow : ∀ j : ℕ, Summable fun k : ℕ ↦ (k : ℝ) ^ j * s ^ k := fun j ↦ by
      refine summable_pow_mul_geometric_of_norm_lt_one j ?_
      rw [Real.norm_of_nonneg hs0.le]
      exact hs1
    have hbin : ∀ k : ℕ, ((k : ℝ) + ((ℓ : ℝ) + 1)) ^ ℓ =
        ∑ j ∈ Finset.range (ℓ + 1), ((ℓ.choose j : ℝ) * ((ℓ : ℝ) + 1) ^ (ℓ - j)) * (k : ℝ) ^ j :=
      fun k ↦ by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    have hsum_comb : Summable fun k : ℕ ↦
        ∑ j ∈ Finset.range (ℓ + 1),
          ((ℓ.choose j : ℝ) * ((ℓ : ℝ) + 1) ^ (ℓ - j)) * ((k : ℝ) ^ j * s ^ k) :=
      summable_sum fun j _ ↦ (hpow j).mul_left _
    refine hsum_comb.congr fun k ↦ ?_
    rw [show (k : ℝ) + (ℓ : ℝ) + 1 = (k : ℝ) + ((ℓ : ℝ) + 1) by ring, hbin k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine (hpoly_bound.mul_left s).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · have hprod : 0 ≤ ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s :=
      Finset.prod_nonneg fun i _ ↦ (GFun_pos hc (Nat.cast_nonneg i) hs0 hs1).le
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs0.le hprod)
  · have hprod : ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s ≤ s ^ k :=
      prod_Ico_GFun_le_pow hc hs0 hs1 k
    have hr := risingProd_add_one_le k ℓ
    have h1 : (risingProd (k + 1) ℓ : ℝ) * (s * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i s) ≤
        ((k : ℝ) + (ℓ : ℝ) + 1) ^ ℓ * (s * s ^ k) :=
      mul_le_mul hr (mul_le_mul_of_nonneg_left hprod hs0.le)
        (mul_nonneg hs0.le (Finset.prod_nonneg fun i _ ↦
          (GFun_pos hc (Nat.cast_nonneg i) hs0 hs1).le))
        (by positivity)
    linarith [show s * (((k : ℝ) + (ℓ : ℝ) + 1) ^ ℓ * s ^ k) =
      ((k : ℝ) + (ℓ : ℝ) + 1) ^ ℓ * (s * s ^ k) by ring]

private noncomputable def stepIntegrand (c : ℝ) (ℓ : ℕ) (t x : ℝ) : ℝ :=
  if 0 < x then
    let u := Real.sqrt (2 * t)
    (∏ j ∈ Finset.range ℓ, u * ((Nat.ceil (x / u) : ℝ) + j)) *
      ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), GFun c i (1 - t)
  else 0

private lemma stepIntegrand_of_pos {c : ℝ} {ℓ : ℕ} {t x : ℝ} (hx : 0 < x) :
    stepIntegrand c ℓ t x =
      (∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j)) *
        ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun c i (1 - t) := by
  simp [stepIntegrand, hx]

private lemma stepIntegrand_nonneg {c : ℝ} (hc : 0 ≤ c) (ℓ : ℕ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : ℝ) :
    0 ≤ stepIntegrand c ℓ t x := by
  by_cases hx : 0 < x
  · rw [stepIntegrand_of_pos hx]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity) ?_
    exact Finset.prod_nonneg fun i _ ↦
      (GFun_pos hc (Nat.cast_nonneg i) (sub_pos.mpr ht1) (sub_lt_self 1 ht0)).le
  · simp [stepIntegrand, hx]

private lemma stepIntegrand_eq_on_Ioc {c : ℝ} (ℓ : ℕ) {t : ℝ} (ht0 : 0 < t)
    (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc ((k : ℝ) * Real.sqrt (2 * t)) (((k + 1 : ℕ) : ℝ) * Real.sqrt (2 * t))) :
    stepIntegrand c ℓ t x =
      (Real.sqrt (2 * t) ^ ℓ * (risingProd (k + 1) ℓ : ℝ)) *
        ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t) := by
  have hu : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hxpos : 0 < x := by
    have h0 : 0 ≤ (k : ℝ) * Real.sqrt (2 * t) := by positivity
    exact lt_of_le_of_lt h0 hx.1
  have hceil : Nat.ceil (x / Real.sqrt (2 * t)) = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    have hlt : ((k : ℕ) : ℝ) < x / Real.sqrt (2 * t) := (lt_div_iff₀ hu).mpr hx.1
    have hle : x / Real.sqrt (2 * t) ≤ ((k + 1 : ℕ) : ℝ) := (div_le_iff₀ hu).mpr hx.2
    simpa [Nat.succ_sub_one] using And.intro hlt hle
  rw [stepIntegrand_of_pos hxpos, hceil]
  congr 1
  rw [risingProd_def, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma measurable_stepIntegrand (c : ℝ) (ℓ : ℕ) (t : ℝ) :
    Measurable (stepIntegrand c ℓ t) := by
  have hmeas_ceil : Measurable fun x : ℝ ↦ Nat.ceil (x / Real.sqrt (2 * t)) :=
    Nat.measurable_ceil.comp (measurable_id.div_const _)
  have h1 : Measurable fun x : ℝ ↦
      ∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j) := by
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    exact measurable_const.mul ((measurable_from_top.comp hmeas_ceil).add measurable_const)
  have h2 : Measurable fun x : ℝ ↦
      ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun c i (1 - t) := by
    have hfun : (fun n : ℕ ↦ ∏ i ∈ Finset.Ico 1 n, GFun c i (1 - t)) ∘
        (fun x : ℝ ↦ Nat.ceil (x / Real.sqrt (2 * t))) =
        fun x : ℝ ↦ ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun c i (1 - t) := rfl
    rw [← hfun]
    exact measurable_from_top.comp hmeas_ceil
  exact (h1.mul h2).ite measurableSet_Ioi measurable_const

private lemma interval_partition_Ioi {u : ℝ} (hu : 0 < u) :
    (⋃ k : ℕ, Set.Ioc ((k : ℝ) * u) (((k + 1 : ℕ) : ℝ) * u)) = Set.Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨k, hx1, _⟩; exact lt_of_le_of_lt (by positivity) hx1
  · intro hx
    have h1 : 1 ≤ Nat.ceil (x / u) := Nat.one_le_ceil_iff.mpr (div_pos hx hu)
    obtain ⟨hk1, hk2⟩ := Nat.ceil_eq_iff (Nat.one_le_iff_ne_zero.mp h1) |>.mp rfl
    refine ⟨Nat.ceil (x / u) - 1, (lt_div_iff₀ hu).mp hk1, ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact (div_le_iff₀ hu).mp hk2

private lemma pairwise_disjoint_Ioc_mul {u : ℝ} (hu : 0 < u) :
    Pairwise fun m n : ℕ ↦
      Disjoint (Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u))
        (Set.Ioc ((n : ℝ) * u) (((n + 1 : ℕ) : ℝ) * u)) := by
  intro m n hmn
  wlog hlt : m < n with H
  · exact (H hu hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Set.disjoint_left]
  intro x hxm hxn
  have h1 : x ≤ ((m + 1 : ℕ) : ℝ) * u := hxm.2
  have h2 : (n : ℝ) * u < x := hxn.1
  have hmn1 : ((m + 1 : ℕ) : ℝ) * u ≤ (n : ℝ) * u := by gcongr; exact_mod_cast hlt
  linarith

private lemma hSeriesRHS_eq_integral_stepIntegrand {c : ℝ} (hc : 0 ≤ c) (ℓ : ℕ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hSeriesRHS c ℓ (1 - t) * t ^ (((ℓ : ℝ) + 3) / 2) =
      ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (1 - t) *
        ∫ x in Set.Ioi (0 : ℝ), stepIntegrand c ℓ t x := by
  set u := Real.sqrt (2 * t)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hs1 : 1 - t < 1 := sub_lt_self 1 ht0
  have hsumm := summable_hSeriesRHS hc ℓ hs0 hs1
  let B : ℕ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * u) (((k + 1 : ℕ) : ℝ) * u)
  let cTerm : ℕ → ℝ := fun k ↦
    u * (Real.sqrt (2 * t) ^ ℓ * (risingProd (k + 1) ℓ : ℝ) *
      ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t))
  have hpiece : ∀ k : ℕ, ∫ x in B k, stepIntegrand c ℓ t x = cTerm k := fun k ↦ by
    have hcongr : ∫ x in B k, stepIntegrand c ℓ t x =
        ∫ _x in B k, (Real.sqrt (2 * t) ^ ℓ * (risingProd (k + 1) ℓ : ℝ)) *
          ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ stepIntegrand_eq_on_Ioc ℓ ht0 k hx
    have hk_le : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ k
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hk_le]
    have hwidth : (((k + 1 : ℕ) : ℝ) * u - (k : ℝ) * u) = u := by push_cast; ring
    rw [hwidth]
  have hpow_u : u ^ (ℓ + 1) = (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2) * t ^ (((ℓ : ℝ) + 1) / 2) := by
    have hsqrt : u = (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
      dsimp only [u]; rw [Real.sqrt_mul zero_lt_two.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [hsqrt, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)), ← Real.rpow_mul zero_lt_two.le,
      ← Real.rpow_mul ht0.le]
    push_cast; ring_nf
  have hsumm_c : Summable cTerm := by
    have hfn : cTerm = fun k ↦
        (u ^ (ℓ + 1) / (1 - t)) *
          ((risingProd (k + 1) ℓ : ℝ) *
            ((1 - t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t))) := by
      ext k; dsimp only [cTerm]; field_simp [hs0.ne']; rw [pow_succ']; ring
    rw [hfn]; exact hsumm.mul_left _
  have hint_B : ∀ k : ℕ, IntegrableOn (stepIntegrand c ℓ t) (B k) := fun k ↦ by
    have hconst : IntegrableOn (fun _ : ℝ ↦
        (Real.sqrt (2 * t) ^ ℓ * (risingProd (k + 1) ℓ : ℝ)) *
          ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t)) (B k) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    exact hconst.congr_fun (fun x hx ↦ (stepIntegrand_eq_on_Ioc ℓ ht0 k hx).symm)
      measurableSet_Ioc
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ x in B k, ‖stepIntegrand c ℓ t x‖ := by
    refine hsumm_c.congr fun k ↦ ?_; rw [← hpiece k]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [Real.norm_of_nonneg (stepIntegrand_nonneg hc ℓ ht0 ht1 x)]
  have hint_Ioi : IntegrableOn (stepIntegrand c ℓ t) (Set.Ioi (0 : ℝ)) := by
    rw [← interval_partition_Ioi hu]
    exact integrableOn_iUnion_of_summable_integral_norm hint_B hnorm_sum
  have hint_eq_tsum : ∫ x in Set.Ioi (0 : ℝ), stepIntegrand c ℓ t x = ∑' k : ℕ, cTerm k := by
    rw [← interval_partition_Ioi hu,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_mul hu)
        ((interval_partition_Ioi hu).symm ▸ hint_Ioi)]
    exact tsum_congr hpiece
  have htsum_rel : (1 - t) * ∑' k : ℕ, cTerm k =
      u ^ (ℓ + 1) * ∑' k : ℕ,
        ((risingProd (k + 1) ℓ : ℝ) *
          ((1 - t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp only [cTerm]; rw [pow_succ']; ring
  rw [hint_eq_tsum, mul_assoc (((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2))), htsum_rel,
    hSeriesRHS_def]
  have ht_pow : t ^ (((ℓ : ℝ) + 3) / 2) = t * t ^ (((ℓ : ℝ) + 1) / 2) := by
    rw [show (((ℓ : ℝ) + 3) / 2) = 1 + (((ℓ : ℝ) + 1) / 2) by ring,
      Real.rpow_add ht0, Real.rpow_one]
  have h1t : 1 - (1 - t) = t := by ring
  have h2ne : (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [h1t, ht_pow, hpow_u]
  have htsum_match :
      (∑' k : ℕ, (risingProd (k + 1) ℓ : ℝ) *
        ((1 - t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t))) =
      ∑' k : ℕ, (1 - t) * (risingProd (k + 1) ℓ : ℝ) *
        ∏ i ∈ Finset.Ico 1 (k + 1), GFun c i (1 - t) := by
    refine tsum_congr fun k ↦ ?_; ring
  rw [htsum_match]
  field_simp [ht0.ne', h2ne]

private lemma one_div_one_add_le_exp_neg_half {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 / (1 + y) ≤ Real.exp (-y / 2) := by
  have hexp_le : Real.exp (y / 2) ≤ 1 + y := by
    have h1y : 0 < 1 - y / 2 := by linarith
    have hexp_neg : 1 - y / 2 ≤ Real.exp (-y / 2) := by linarith [Real.add_one_le_exp (-y / 2)]
    have hinv : Real.exp (y / 2) = (Real.exp (-y / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hmul : Real.exp (y / 2) ≤ (1 - y / 2)⁻¹ := hinv ▸ inv_anti₀ h1y hexp_neg
    refine hmul.trans ?_; rw [inv_le_iff_one_le_mul₀ h1y]; nlinarith [sq_nonneg y]
  rw [show -y / 2 = -(y / 2) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) hexp_le

private lemma gFun_prod_uniform_bound {c : ℝ} (hc : 0 < c) {t x : ℝ}
    (ht0 : 0 < t) (ht_small : t ≤ min (1 / 8) (1 / (4 * c ^ 2))) (_hx : 0 < x) :
    ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun c i (1 - t) ≤
      Real.exp (c / 32) * Real.exp (-(c / 64) * x) := by
  have ht18 : t ≤ 1 / 8 := le_trans ht_small (min_le_left _ _)
  have htc : t ≤ 1 / (4 * c ^ 2) := le_trans ht_small (min_le_right _ _)
  have ht1 : t < 1 := lt_of_le_of_lt ht18 (by norm_num)
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hs1 : 1 - t < 1 := sub_lt_self 1 ht0
  set u := Real.sqrt (2 * t)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_le : u ≤ 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hsq_ge : u / 2 ≤ Real.sqrt (t * (2 - t)) := by
    have h2t : (u / 2) ^ 2 ≤ t * (2 - t) := by
      have husq : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity); nlinarith
    calc u / 2 = Real.sqrt ((u / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (t * (2 - t)) := Real.sqrt_le_sqrt h2t
  have hf_ge : u / 2 ≤ fFun t := le_trans hsq_ge (sqrt_le_fFun ht0 ht1)
  have hcu_le1 : c * u ≤ 1 := by
    have h4 : 2 * t ≤ 1 / (2 * c ^ 2) := by
      have hdiv : 2 * (1 / (4 * c ^ 2)) = 1 / (2 * c ^ 2) := by field_simp [hc.ne']; ring
      linarith
    have hc2 : (c * u) ^ 2 ≤ 1 := by
      have husq : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
      have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hc
      rw [mul_pow, husq]
      have hmul : c ^ 2 * (2 * t) ≤ c ^ 2 * (1 / (2 * c ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 hc2pos.le
      have hhalf : c ^ 2 * (1 / (2 * c ^ 2)) = 1 / 2 := by field_simp [hc.ne']
      linarith
    nlinarith [sq_nonneg (c * u - 1), mul_nonneg hc.le hu.le]
  let a : ℕ → ℝ := fun i ↦ min ((c / 8) * ((i : ℝ) * u) * u) ((c / 8) * u)
  have ha_nonneg : ∀ i : ℕ, 0 ≤ a i := fun i ↦ by
    dsimp only [a]; exact le_min (by positivity) (by positivity)
  have ha_le1 : ∀ i : ℕ, a i ≤ 1 := fun i ↦ by
    dsimp only [a]; exact min_le_of_right_le (by linarith)
  have hGFun_le : ∀ i : ℕ, GFun c i (1 - t) ≤ Real.exp (-a i / 2) := fun i ↦ by
    rw [GFun_eq_phiFun c i hs0 hs1]
    have h1t : 1 - t ≤ 1 := by linarith
    have hsq_eq : Real.sqrt (1 - (1 - t) ^ 2) = Real.sqrt (t * (2 - t)) := by congr 1; ring
    have hphi_ge : min ((i : ℝ) * u / 4) (1 / 4 : ℝ) ≤ phiFun (2 * (i : ℝ) * dFun (1 - t)) := by
      have harg : (i : ℝ) * u ≤ 2 * (i : ℝ) * fFun t := by
        have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith
      refine le_trans (min_le_phiFun (by positivity)) (phiFun_mono ?_)
      change (i : ℝ) * u ≤ 2 * (i : ℝ) * dFun (1 - t); rwa [← fFun_def]
    have harg_ge : a i ≤ c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2) := by
      have hmin : min ((c / 8) * ((i : ℝ) * u) * u) ((c / 8) * u) ≤
          c * min ((i : ℝ) * u / 4) (1 / 4 : ℝ) * (u / 2) := by
        rcases le_or_gt ((i : ℝ) * u / 4) (1 / 4) with h | h
        · rw [min_eq_left h]; exact min_le_of_left_le (by linarith)
        · rw [min_eq_right h.le]; exact min_le_of_right_le (by linarith)
      refine hmin.trans ?_
      have hphi_nn : 0 ≤ min ((i : ℝ) * u / 4) (1 / 4 : ℝ) := by positivity
      have h1 : c * min ((i : ℝ) * u / 4) (1 / 4 : ℝ) * (u / 2) ≤
          c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * (u / 2) := by gcongr
      have h2 : c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * (u / 2) ≤
          c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2) := by
        have hphi0 : 0 ≤ phiFun (2 * (i : ℝ) * dFun (1 - t)) := le_trans hphi_nn hphi_ge
        rw [hsq_eq]; gcongr
      exact h1.trans h2
    have hden_ge : 1 + a i ≤
        1 + c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2) := by linarith
    have hdiv_le : (1 - t) /
          (1 + c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2)) ≤
        1 / (1 + a i) :=
      div_le_div₀ (by positivity) h1t (by linarith [ha_nonneg i]) hden_ge
    exact hdiv_le.trans (one_div_one_add_le_exp_neg_half (ha_nonneg i) (ha_le1 i))
  have hprod_le : ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), GFun c i (1 - t) ≤
      Real.exp (- (∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), a i) / 2) := by
    calc ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), GFun c i (1 - t)
        ≤ ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), Real.exp (-a i / 2) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ hGFun_le i)
          exact (GFun_pos hc.le (Nat.cast_nonneg i) hs0 hs1).le
      _ = Real.exp (∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), (-a i / 2)) := by rw [Real.exp_sum]
      _ = Real.exp (- (∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), a i) / 2) := by
          congr 1; rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [← Real.exp_add]
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  set N := Nat.ceil (x / u)
  have hxN : x ≤ (N : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil (x / u))
  by_cases hx2 : x ≤ 2
  · have ha_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 N, a i := Finset.sum_nonneg fun i _ ↦ ha_nonneg i
    have hneg : - (∑ i ∈ Finset.Ico 1 N, a i) / 2 ≤ 0 := by linarith
    have hrhs : 0 ≤ c / 32 + -(c / 64) * x := by nlinarith
    linarith
  · have hxgt2 : 2 < x := lt_of_not_ge hx2
    have hge_one : ∀ i : ℕ, 1 ≤ (i : ℝ) * u → (c / 8) * u ≤ a i := fun i hi ↦ by
      dsimp only [a]; refine le_min ?_ le_rfl
      calc (c / 8) * u = (c / 8) * 1 * u := by ring
        _ ≤ (c / 8) * ((i : ℝ) * u) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) hu.le
    let m : ℕ := Nat.ceil (1 / u)
    have hm_ge : 1 ≤ (m : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil (1 / u))
    have hm_lt : (m : ℝ) * u < 1 + u := by
      have hm1 : (m : ℝ) < 1 / u + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm2 := mul_lt_mul_of_pos_right hm1 hu
      rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at hm2
    have hm_le32 : (m : ℝ) * u ≤ 3 / 2 := by linarith
    have hm_le_N : m ≤ N := by
      have h1 : (m : ℝ) * u ≤ (N : ℝ) * u := by linarith
      exact_mod_cast le_of_mul_le_mul_right h1 hu
    have h1_le_m : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
    have hsub_sum : ∑ i ∈ Finset.Ico m N, a i ≤ ∑ i ∈ Finset.Ico 1 N, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left h1_le_m)
        (fun i _ _ ↦ ha_nonneg i)
    have hlower : (((N : ℝ) - (m : ℝ)) * ((c / 8) * u)) ≤ ∑ i ∈ Finset.Ico m N, a i := by
      have hcard : (Finset.Ico m N).card = N - m := Nat.card_Ico m N
      calc (((N : ℝ) - (m : ℝ)) * ((c / 8) * u))
          = ((Finset.Ico m N).card : ℝ) * ((c / 8) * u) := by rw [hcard, Nat.cast_sub hm_le_N]
        _ = ∑ _i ∈ Finset.Ico m N, ((c / 8) * u) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico m N, a i := by
            refine Finset.sum_le_sum fun i hi ↦ hge_one i ?_
            exact hm_ge.trans (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) hu.le)
    have hlen : x / 4 ≤ ((N : ℝ) - (m : ℝ)) * u := by linarith
    have hsum_ge : (c / 32) * x ≤ ∑ i ∈ Finset.Ico 1 N, a i := by
      calc (c / 32) * x = (c / 8) * (x / 4) := by ring
        _ ≤ (c / 8) * (((N : ℝ) - (m : ℝ)) * u) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (((N : ℝ) - (m : ℝ)) * ((c / 8) * u)) := by ring
        _ ≤ ∑ i ∈ Finset.Ico m N, a i := hlower
        _ ≤ ∑ i ∈ Finset.Ico 1 N, a i := hsub_sum
    linarith [hc.le]

private lemma stepIntegrand_uniform_bound {c : ℝ} (hc : 0 < c) (ℓ : ℕ) {t x : ℝ}
    (ht0 : 0 < t) (ht_small : t ≤ min (1 / 8) (1 / (4 * c ^ 2))) (hx : 0 < x) :
    ‖stepIntegrand c ℓ t x‖ ≤
      Real.exp (c / 32) * (x + (ℓ : ℝ) + 1) ^ ℓ * Real.exp (-(c / 64) * x) := by
  have ht1 : t < 1 := lt_of_le_of_lt (le_trans ht_small (min_le_left _ _)) (by norm_num)
  have hu : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hu_le1 : Real.sqrt (2 * t) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [le_trans ht_small (min_le_left _ _)])
  rw [Real.norm_of_nonneg (stepIntegrand_nonneg hc.le ℓ ht0 ht1 x), stepIntegrand_of_pos hx]
  have hpoly : ∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) *
        ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j) ≤ (x + (ℓ : ℝ) + 1) ^ ℓ := by
    calc ∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j)
        ≤ ∏ _j ∈ Finset.range ℓ, (x + (ℓ : ℝ) + 1) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
          have hceil_lt : (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) < x / Real.sqrt (2 * t) + 1 :=
            Nat.ceil_lt_add_one (div_pos hx hu).le
          have hmul_lt : Real.sqrt (2 * t) * (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) <
              x + Real.sqrt (2 * t) := by
            have h1 := mul_lt_mul_of_pos_left hceil_lt hu
            rwa [mul_add, mul_div_cancel₀ _ hu.ne', mul_one] at h1
          have hj_le : Real.sqrt (2 * t) * (j : ℝ) ≤ (ℓ : ℝ) := by
            have hjlt : (j : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
            nlinarith
          rw [mul_add]; linarith
      _ = (x + (ℓ : ℝ) + 1) ^ ℓ := by simp
  have hexp := gFun_prod_uniform_bound hc ht0 ht_small hx
  calc (∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j)) *
        ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun c i (1 - t)
      ≤ (x + (ℓ : ℝ) + 1) ^ ℓ * (Real.exp (c / 32) * Real.exp (-(c / 64) * x)) :=
        mul_le_mul hpoly hexp
          (Finset.prod_nonneg fun i _ ↦
            (GFun_pos hc.le (Nat.cast_nonneg i) (sub_pos.mpr ht1) (sub_lt_self 1 ht0)).le)
          (by positivity)
    _ = Real.exp (c / 32) * (x + (ℓ : ℝ) + 1) ^ ℓ * Real.exp (-(c / 64) * x) := by ring

private lemma integrableOn_stepBound {c : ℝ} (hc : 0 < c) (ℓ : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (c / 32) * (x + (ℓ : ℝ) + 1) ^ ℓ * Real.exp (-(c / 64) * x))
      (Set.Ioi (0 : ℝ)) := by
  have hc64 : 0 < c / 64 := by positivity
  have hpoly : (fun x : ℝ ↦ (x + (ℓ : ℝ) + 1) ^ ℓ * Real.exp (-(c / 64) * x)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (ℓ + 1),
        ((ℓ.choose j : ℝ) * ((ℓ : ℝ) + 1) ^ (ℓ - j)) * (x ^ j * Real.exp (-(c / 64) * x)) := by
    ext x; rw [show x + (ℓ : ℝ) + 1 = x + ((ℓ : ℝ) + 1) by ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hsum_int : IntegrableOn
      (fun x : ℝ ↦ (x + (ℓ : ℝ) + 1) ^ ℓ * Real.exp (-(c / 64) * x)) (Set.Ioi (0 : ℝ)) := by
    rw [hpoly]; refine integrable_finsetSum (Finset.range (ℓ + 1)) fun j _ ↦ ?_
    exact (integrableOn_pow_mul_exp_neg_Ioi hc64 j).const_mul _
  simpa [IntegrableOn, mul_assoc] using hsum_int.const_mul (Real.exp (c / 32))

private lemma tendsto_poly_factor {x : ℝ} (hx : 0 < x) (ℓ : ℕ) :
    Tendsto (fun t : ℝ ↦
      ∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j))
      (𝓝[>] 0) (𝓝 (x ^ ℓ)) := by
  have hlim : ∀ j : ℕ,
      Tendsto (fun t : ℝ ↦ Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j))
        (𝓝[>] 0) (𝓝 x) := fun j ↦ by
    have hu0 : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.sqrt (2 * t)) 0 :=
        (continuous_const.mul continuous_id).sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        x ≤ Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hu : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
      have hceil : x / Real.sqrt (2 * t) ≤ Nat.ceil (x / Real.sqrt (2 * t)) := Nat.le_ceil _
      have h1 : x ≤ Real.sqrt (2 * t) * (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) :=
        (div_le_iff₀ hu).mp hceil |>.trans_eq (mul_comm _ _)
      nlinarith [mul_nonneg hu.le (Nat.cast_nonneg j)]
    have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j) ≤
          x + Real.sqrt (2 * t) * ((j : ℝ) + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hu : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
      have hceil : (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) ≤ x / Real.sqrt (2 * t) + 1 :=
        (Nat.ceil_lt_add_one (div_pos hx hu).le).le
      have h1 : Real.sqrt (2 * t) * (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) ≤
          x + Real.sqrt (2 * t) := by
        calc Real.sqrt (2 * t) * (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ)
            ≤ Real.sqrt (2 * t) * (x / Real.sqrt (2 * t) + 1) :=
              mul_le_mul_of_nonneg_left hceil hu.le
          _ = x + Real.sqrt (2 * t) := by rw [mul_add, mul_div_cancel₀ _ hu.ne', mul_one]
      linarith [show Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j) =
        Real.sqrt (2 * t) * (Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + Real.sqrt (2 * t) * j by ring,
        show x + Real.sqrt (2 * t) * ((j : ℝ) + 1) =
          (x + Real.sqrt (2 * t)) + Real.sqrt (2 * t) * j by ring]
    have hupper_tendsto :
        Tendsto (fun t : ℝ ↦ x + Real.sqrt (2 * t) * ((j : ℝ) + 1)) (𝓝[>] 0) (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hu0.mul_const ((j : ℝ) + 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto hlow hup
  simpa using tendsto_finsetProd (Finset.range ℓ) fun j _ ↦ hlim j

private lemma phiFun_two_mul_riemann_bound {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    |∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), u * phiFun (2 * (i : ℝ) * u) -
        ∫ y in (0 : ℝ)..x, phiFun (2 * y)| ≤ 2 * u := by
  set N := Nat.ceil (x / u)
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (div_pos hx hu)
  have hNu_ge : x ≤ (N : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  let g : ℝ → ℝ := fun y ↦ phiFun (2 * y)
  have hg_mono : Monotone g := fun a b hab ↦ phiFun_mono (by linarith)
  have hg_cont : Continuous g := by
    have hfn : g = fun y ↦ (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := by
      ext y; exact phiFun_def (2 * y)
    rw [hfn]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const)
      fun y ↦ (by positivity : Real.exp (2 * y) + 1 ≠ 0)
  have hslice_low : ∀ i ∈ Finset.Ico 1 N,
      ∫ y in (((i - 1 : ℕ) : ℝ) * u)..((i : ℝ) * u), g y ≤ u * g ((i : ℝ) * u) :=
    fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hab : (((i - 1 : ℕ) : ℝ) * u) ≤ (i : ℝ) * u := by gcongr; exact_mod_cast Nat.sub_le i 1
      have hint : IntervalIntegrable g volume (((i - 1 : ℕ) : ℝ) * u) ((i : ℝ) * u) :=
        hg_cont.intervalIntegrable (((i - 1 : ℕ) : ℝ) * u) ((i : ℝ) * u)
      have hconst : IntervalIntegrable (fun _ : ℝ ↦ g ((i : ℝ) * u)) volume
          (((i - 1 : ℕ) : ℝ) * u) ((i : ℝ) * u) :=
        continuous_const.intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hab hint hconst (fun y hy ↦ hg_mono hy.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hlen : (i : ℝ) * u - (((i - 1 : ℕ) : ℝ) * u) = u := by
        have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1]; simp
        rw [hcast]; ring
      rw [hlen] at hle
      exact hle
  have hslice_up : ∀ i ∈ Finset.Ico 1 N,
      u * g ((i : ℝ) * u) ≤ ∫ y in ((i : ℝ) * u)..(((i + 1 : ℕ) : ℝ) * u), g y :=
    fun i _ ↦ by
      have hab : (i : ℝ) * u ≤ ((i + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ i
      have hint : IntervalIntegrable g volume ((i : ℝ) * u) (((i + 1 : ℕ) : ℝ) * u) :=
        hg_cont.intervalIntegrable ((i : ℝ) * u) (((i + 1 : ℕ) : ℝ) * u)
      have hconst : IntervalIntegrable (fun _ : ℝ ↦ g ((i : ℝ) * u)) volume
          ((i : ℝ) * u) (((i + 1 : ℕ) : ℝ) * u) :=
        continuous_const.intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hab hconst hint (fun y hy ↦ hg_mono hy.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hlen : ((i + 1 : ℕ) : ℝ) * u - (i : ℝ) * u = u := by push_cast; ring
      rw [hlen] at hle
      exact hle
  have hsum_low : ∫ y in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) * u), g y ≤
      ∑ i ∈ Finset.Ico 1 N, u * g ((i : ℝ) * u) := by
    have hIco : ∑ i ∈ Finset.Ico 1 N,
        ∫ y in (((i - 1 : ℕ) : ℝ) * u)..((i : ℝ) * u), g y =
        ∑ j ∈ Finset.range (N - 1),
          ∫ y in ((j : ℝ) * u)..(((j + 1 : ℕ) : ℝ) * u), g y := by
      have hshift : ∀ a : ℕ, ∑ i ∈ Finset.Ico 1 (a + 1),
          ∫ y in (((i - 1 : ℕ) : ℝ) * u)..((i : ℝ) * u), g y =
          ∑ j ∈ Finset.range a,
            ∫ y in ((j : ℝ) * u)..(((j + 1 : ℕ) : ℝ) * u), g y := by
        intro a; induction a with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ihk,
            Finset.sum_range_succ, Nat.succ_sub_one]
      rw [show N = (N - 1) + 1 by omega]; exact hshift (N - 1)
    have htrans := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ (j : ℝ) * u) (μ := volume) (f := g) (n := N - 1)
      (fun j _ ↦ hg_cont.intervalIntegrable _ _)
    have hsplit : ∑ i ∈ Finset.Ico 1 N,
        ∫ y in (((i - 1 : ℕ) : ℝ) * u)..((i : ℝ) * u), g y =
        ∫ y in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) * u), g y := by
      rw [hIco]; simpa using htrans
    rw [← hsplit]; exact Finset.sum_le_sum hslice_low
  have hsum_up : ∑ i ∈ Finset.Ico 1 N, u * g ((i : ℝ) * u) ≤
      ∫ y in u..((N : ℝ) * u), g y := by
    have htrans := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun i : ℕ ↦ (i : ℝ) * u) (μ := volume) (f := g) hN1
      (fun i _ ↦ hg_cont.intervalIntegrable _ _)
    have hsplit : ∑ i ∈ Finset.Ico 1 N,
        ∫ y in ((i : ℝ) * u)..(((i + 1 : ℕ) : ℝ) * u), g y =
        ∫ y in u..((N : ℝ) * u), g y := by simpa using htrans
    rw [← hsplit]; exact Finset.sum_le_sum hslice_up
  have hint_0_N : (∫ y in (0 : ℝ)..((N : ℝ) * u), g y) - (∫ y in (0 : ℝ)..x, g y) ≤ u := by
    have hsub := intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable (μ := volume) 0 ((N : ℝ) * u))
      (hg_cont.intervalIntegrable (μ := volume) 0 x)
    have hsub' : (∫ y in (0 : ℝ)..((N : ℝ) * u), g y) - (∫ y in (0 : ℝ)..x, g y) =
        ∫ y in x..((N : ℝ) * u), g y := hsub
    rw [hsub']
    have hle := intervalIntegral.integral_mono_on hNu_ge
      (hg_cont.intervalIntegrable (μ := volume) x ((N : ℝ) * u))
      (continuous_const.intervalIntegrable (μ := volume) x ((N : ℝ) * u))
      (fun y _ ↦ (phiFun_lt_one (2 * y)).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    have hNu_lt : (N : ℝ) * u < x + u := by
      have h1 : (N : ℝ) < x / u + 1 := Nat.ceil_lt_add_one (div_pos hx hu).le
      have h2 := mul_lt_mul_of_pos_right h1 hu
      rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h2
    linarith
  have hint_x_Nm1 : (∫ y in (0 : ℝ)..x, g y) -
      (∫ y in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) * u), g y) ≤ 2 * u := by
    have hNm1_le : (((N - 1 : ℕ) : ℝ) * u) ≤ x := by
      by_cases hN_eq : N = 1
      · rw [hN_eq]; simpa using hx.le
      · have hnot : ¬ x / u ≤ (N - 1 : ℕ) := by
          intro hle; have hceil_le : N ≤ N - 1 := Nat.ceil_le.mpr hle; omega
        exact ((lt_div_iff₀ hu).mp (lt_of_not_ge hnot)).le
    have hsub := intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable (μ := volume) 0 x)
      (hg_cont.intervalIntegrable (μ := volume) 0 (((N - 1 : ℕ) : ℝ) * u))
    have hsub' : (∫ y in (0 : ℝ)..x, g y) -
        (∫ y in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) * u), g y) =
        ∫ y in (((N - 1 : ℕ) : ℝ) * u)..x, g y := hsub
    rw [hsub']
    have hle := intervalIntegral.integral_mono_on hNm1_le
      (hg_cont.intervalIntegrable (μ := volume) (((N - 1 : ℕ) : ℝ) * u) x)
      (continuous_const.intervalIntegrable (μ := volume) (((N - 1 : ℕ) : ℝ) * u) x)
      (fun y _ ↦ (phiFun_lt_one (2 * y)).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1]; simp
    have hNu_lt : (N : ℝ) * u < x + u := by
      have h1 : (N : ℝ) < x / u + 1 := Nat.ceil_lt_add_one (div_pos hx hu).le
      have h2 := mul_lt_mul_of_pos_right h1 hu
      rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h2
    have hgap : x - (((N - 1 : ℕ) : ℝ) * u) ≤ u := by rw [hcast]; linarith
    linarith
  have h0_le : 0 ≤ ∫ y in (0 : ℝ)..u, g y :=
    intervalIntegral.integral_nonneg hu.le fun y hy ↦ phiFun_nonneg (by linarith [hy.1])
  have hS_up : ∑ i ∈ Finset.Ico 1 N, u * g ((i : ℝ) * u) ≤ (∫ y in (0 : ℝ)..x, g y) + u := by
    have h1 : (∫ y in (0 : ℝ)..u, g y) + (∫ y in u..((N : ℝ) * u), g y) =
        ∫ y in (0 : ℝ)..((N : ℝ) * u), g y :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 u)
        (hg_cont.intervalIntegrable (μ := volume) u ((N : ℝ) * u))
    have hsum_le_0N : ∫ y in u..((N : ℝ) * u), g y ≤ ∫ y in (0 : ℝ)..((N : ℝ) * u), g y := by
      linarith [h0_le, h1]
    linarith [hsum_up, hsum_le_0N, hint_0_N]
  have hS_low : (∫ y in (0 : ℝ)..x, g y) - 2 * u ≤ ∑ i ∈ Finset.Ico 1 N, u * g ((i : ℝ) * u) := by
    linarith [hsum_low, hint_x_Nm1]
  have htarget :
      (∑ i ∈ Finset.Ico 1 N, u * g ((i : ℝ) * u) - ∫ y in (0 : ℝ)..x, g y) =
      ∑ i ∈ Finset.Ico 1 N, u * phiFun (2 * (i : ℝ) * u) - ∫ y in (0 : ℝ)..x, phiFun (2 * y) := by
    dsimp only [g]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf
  rw [← htarget]; exact abs_le.mpr ⟨by linarith [hS_low], by linarith [hS_up]⟩

private lemma tendsto_stepIntegrand_pointwise {c : ℝ} (hc : 0 < c) (ℓ : ℕ) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ stepIntegrand c ℓ t x) (𝓝[>] 0)
      (𝓝 (x ^ ℓ * ((2 : ℝ) ^ c * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c))) := by
  have hpoly := tendsto_poly_factor hx ℓ
  rw [← exp_neg_mul_integral_phiFun c x]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      stepIntegrand c ℓ t x =
        (∏ j ∈ Finset.range ℓ, Real.sqrt (2 * t) * ((Nat.ceil (x / Real.sqrt (2 * t)) : ℝ) + j)) *
          ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun c i (1 - t) :=
    Eventually.of_forall fun _ ↦ stepIntegrand_of_pos hx
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  refine hpoly.mul ?_
  have hsum_tendsto :
      Tendsto (fun t : ℝ ↦
        ∑ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), Real.log (GFun c i (1 - t)))
        (𝓝[>] 0) (𝓝 (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y))) := by
    let δ₀ : ℝ := min (1 / 8) (1 / (4 * c ^ 2))
    have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (div_pos one_pos (by positivity))
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |∑ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), Real.log (GFun c i (1 - t)) -
          (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y))| ≤
          (3 * c * (x + 1) ^ 2 + (2 + 2 * c ^ 2 + c) * (x + 1)) * Real.sqrt (2 * t) +
            2 * c * Real.sqrt (2 * t) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
      have ht0 : 0 < t := ht.1
      have ht18 : t ≤ 1 / 8 := le_trans ht.2.le (min_le_left _ _)
      have htc : t ≤ 1 / (4 * c ^ 2) := le_trans ht.2.le (min_le_right _ _)
      have ht1 : t < 1 := lt_of_le_of_lt ht18 (by norm_num)
      have hs0 : 0 < 1 - t := sub_pos.mpr ht1
      have hs1 : 1 - t < 1 := sub_lt_self 1 ht0
      set u := Real.sqrt (2 * t)
      have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
      set N := Nat.ceil (x / u)
      have hNu_lt : (N : ℝ) * u < x + u := by
        have h1 : (N : ℝ) < x / u + 1 := Nat.ceil_lt_add_one (div_pos hx hu).le
        have h2 := mul_lt_mul_of_pos_right h1 hu
        rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h2
      have hu_le : u ≤ 1 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hcu_le : c * u ≤ 1 := by
        have husq : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
        have h4 : 2 * t ≤ 1 / (2 * c ^ 2) := by
          have hdiv : 2 * (1 / (4 * c ^ 2)) = 1 / (2 * c ^ 2) := by field_simp [hc.ne']; ring
          linarith
        have hc2 : (c * u) ^ 2 ≤ 1 := by
          rw [mul_pow, husq]
          have hmul := mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
          have hhalf : c ^ 2 * (1 / (2 * c ^ 2)) = 1 / 2 := by field_simp [hc.ne']
          linarith
        nlinarith [sq_nonneg (c * u - 1), mul_nonneg hc.le hu.le]
      have hlog1t : |Real.log (1 - t)| ≤ 2 * t := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hs0)
        rw [Real.log_div one_ne_zero hs0.ne', Real.log_one, zero_sub, one_div] at hlog
        have hinv : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [hs0.ne']; ring
        have hdiv : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ hs0]; nlinarith
        have h1 : -Real.log (1 - t) ≤ 2 * t := hlog.trans (hinv ▸ hdiv)
        have h2 : Real.log (1 - t) ≤ -t := by linarith [Real.log_le_sub_one_of_pos hs0]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hf_diff : |fFun t - u| ≤ 3 * t * Real.sqrt t := by
        have h1 := abs_fFun_sub_sqrt_le ht0 (by linarith : t ≤ 1 / 2)
        have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        change |fFun t - u| ≤ 3 * t ^ (3 / 2 : ℝ) at h1; rwa [hrpow, ← mul_assoc] at h1
      have hsq_diff : |Real.sqrt (t * (2 - t)) - u| ≤ t * Real.sqrt t := by
        have hsq_le : Real.sqrt (t * (2 - t)) ≤ u := Real.sqrt_le_sqrt (by nlinarith)
        have hsum : 0 < u + Real.sqrt (t * (2 - t)) := by positivity
        have hsq_u : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
        have hsq_y : (Real.sqrt (t * (2 - t))) ^ 2 = t * (2 - t) := Real.sq_sqrt (by nlinarith)
        have hdiff : u - Real.sqrt (t * (2 - t)) = t ^ 2 / (u + Real.sqrt (t * (2 - t))) := by
          field_simp [hsum.ne']; nlinarith
        have hst : Real.sqrt t ≤ u + Real.sqrt (t * (2 - t)) := by
          have hu_ge : Real.sqrt t ≤ u := Real.sqrt_le_sqrt (by linarith)
          linarith [Real.sqrt_nonneg (t * (2 - t))]
        have hle : t ^ 2 / (u + Real.sqrt (t * (2 - t))) ≤ t ^ 2 / Real.sqrt t :=
          div_le_div_of_nonneg_left (sq_nonneg t) (Real.sqrt_pos.mpr ht0) hst
        have hdiv : t ^ 2 / Real.sqrt t = t * Real.sqrt t := by
          have htsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
          field_simp [(Real.sqrt_pos.mpr ht0).ne']; nlinarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq_le), hdiff]; exact hle.trans_eq hdiv
      have h_log_bound : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |Real.log (1 + y) - y| ≤ y ^ 2 :=
        fun y hy0 _ ↦ by
        have hup : Real.log (1 + y) ≤ y := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)]
        have hlow : y - y ^ 2 ≤ Real.log (1 + y) := by
          have hinv : Real.log (1 + y) = -Real.log (1 / (1 + y)) := by
            rw [one_div, Real.log_inv, neg_neg]
          have hlog_inv : Real.log (1 / (1 + y)) ≤ 1 / (1 + y) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have h1 : 1 - 1 / (1 + y) = y / (1 + y) := by
            field_simp [(by positivity : 1 + y ≠ 0)]; ring
          have h2 : y - y ^ 2 ≤ y / (1 + y) := by
            rw [le_div_iff₀ (by positivity : 0 < 1 + y)]; nlinarith [sq_nonneg y]
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hterm : ∀ i ∈ Finset.Ico 1 N,
          |Real.log (GFun c i (1 - t)) + c * u * phiFun (2 * (i : ℝ) * u)| ≤
            2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t +
              c * (i : ℝ) * u * (3 * t * Real.sqrt t) := by
        intro i _
        have hphi0 : 0 ≤ phiFun (2 * (i : ℝ) * dFun (1 - t)) :=
          phiFun_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i))
            (dFun_pos hs0 hs1).le)
        rw [GFun_eq_phiFun c i hs0 hs1, Real.log_div hs0.ne' (by positivity)]
        set y := c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2)
        have hsq_eq : Real.sqrt (1 - (1 - t) ^ 2) = Real.sqrt (t * (2 - t)) := by congr 1; ring
        have hsq_le_u : Real.sqrt (1 - (1 - t) ^ 2) ≤ u := by
          rw [hsq_eq]; exact Real.sqrt_le_sqrt (by nlinarith)
        have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg hc.le hphi0) (Real.sqrt_nonneg _)
        have hphi_lt1 : phiFun (2 * (i : ℝ) * dFun (1 - t)) < 1 := phiFun_lt_one _
        have hy_le : y ≤ c * u := by
          dsimp only [y]
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hphi_lt1.le hc.le) hsq_le_u
            (Real.sqrt_nonneg _) (by positivity)
          linarith
        have hy1 : y ≤ 1 := hy_le.trans hcu_le
        have hy_sq : y ^ 2 ≤ c ^ 2 * u ^ 2 := (pow_le_pow_left₀ hy0 hy_le 2).trans_eq (by ring)
        have hphi_diff : |phiFun (2 * (i : ℝ) * dFun (1 - t)) - phiFun (2 * (i : ℝ) * u)| ≤
            (i : ℝ) * (3 * t * Real.sqrt t) := by
          have h1 := abs_phiFun_sub_le (2 * (i : ℝ) * dFun (1 - t)) (2 * (i : ℝ) * u)
          have h2 : |2 * (i : ℝ) * dFun (1 - t) - 2 * (i : ℝ) * u| =
              (2 * (i : ℝ)) * |fFun t - u| := by
            rw [show 2 * (i : ℝ) * dFun (1 - t) - 2 * (i : ℝ) * u =
              (2 * (i : ℝ)) * (fFun t - u) by rw [fFun_def]; ring,
              abs_mul, abs_of_nonneg (by positivity)]
          rw [h2] at h1
          have h3 : (1 / 2 : ℝ) * (2 * (i : ℝ) * |fFun t - u|) = (i : ℝ) * |fFun t - u| := by ring
          rw [h3] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hf_diff (Nat.cast_nonneg i))
        have hy_diff : |y - c * u * phiFun (2 * (i : ℝ) * u)| ≤
            c * t * Real.sqrt t + c * (i : ℝ) * u * (3 * t * Real.sqrt t) := by
          have hid : y - c * u * phiFun (2 * (i : ℝ) * u) =
              c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * (Real.sqrt (t * (2 - t)) - u) +
                c * u * (phiFun (2 * (i : ℝ) * dFun (1 - t)) - phiFun (2 * (i : ℝ) * u)) := by
            dsimp only [y]; rw [hsq_eq]; ring
          rw [hid]; refine (abs_add_le _ _).trans ?_
          have hterm1 : |c * phiFun (2 * (i : ℝ) * dFun (1 - t)) *
              (Real.sqrt (t * (2 - t)) - u)| ≤ c * t * Real.sqrt t := by
            rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hphi0]
            calc c * phiFun (2 * (i : ℝ) * dFun (1 - t)) * |Real.sqrt (t * (2 - t)) - u|
                ≤ (c * 1) * (t * Real.sqrt t) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hphi_lt1.le hc.le) hsq_diff
                    (abs_nonneg _) (by positivity)
              _ = c * t * Real.sqrt t := by ring
          have hterm2 : |c * u * (phiFun (2 * (i : ℝ) * dFun (1 - t)) -
              phiFun (2 * (i : ℝ) * u))| ≤ c * (i : ℝ) * u * (3 * t * Real.sqrt t) := by
            rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hu]
            calc c * u * |phiFun (2 * (i : ℝ) * dFun (1 - t)) - phiFun (2 * (i : ℝ) * u)|
                ≤ c * u * ((i : ℝ) * (3 * t * Real.sqrt t)) :=
                  mul_le_mul_of_nonneg_left hphi_diff (by positivity)
              _ = c * (i : ℝ) * u * (3 * t * Real.sqrt t) := by ring
          exact add_le_add hterm1 hterm2
        have hdecomp : Real.log (1 - t) - Real.log (1 + y) + c * u * phiFun (2 * (i : ℝ) * u) =
            Real.log (1 - t) + (y - Real.log (1 + y)) +
              (c * u * phiFun (2 * (i : ℝ) * u) - y) := by ring
        rw [hdecomp]
        have hb1 : |Real.log (1 - t)| + |y - Real.log (1 + y)| +
            |c * u * phiFun (2 * (i : ℝ) * u) - y| ≤
            2 * t + c ^ 2 * u ^ 2 +
              (c * t * Real.sqrt t + c * (i : ℝ) * u * (3 * t * Real.sqrt t)) := by
          have hy_log : |y - Real.log (1 + y)| ≤ c ^ 2 * u ^ 2 := by
            rw [abs_sub_comm]; exact (h_log_bound y hy0 hy1).trans hy_sq
          have hy_d : |c * u * phiFun (2 * (i : ℝ) * u) - y| ≤
              c * t * Real.sqrt t + c * (i : ℝ) * u * (3 * t * Real.sqrt t) := by
            rw [abs_sub_comm]; exact hy_diff
          linarith [hlog1t, hy_log, hy_d]
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (hb1.trans_eq (by ring))
      have hsum_err : |∑ i ∈ Finset.Ico 1 N, Real.log (GFun c i (1 - t)) -
          ∑ i ∈ Finset.Ico 1 N, (-(c * u * phiFun (2 * (i : ℝ) * u)))| ≤
            (N : ℝ) * (2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t) +
              (N : ℝ) * (c * (x + u) * (3 * t * Real.sqrt t)) := by
        rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hle : ∀ i ∈ Finset.Ico 1 N,
            |Real.log (GFun c i (1 - t)) - -(c * u * phiFun (2 * (i : ℝ) * u))| ≤
              (2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t) +
                c * (x + u) * (3 * t * Real.sqrt t) := fun i hi ↦ by
          have hiN : (i : ℝ) * u ≤ x + u := by
            have h1 : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
            nlinarith [mul_le_mul_of_nonneg_right h1 hu.le]
          have h2 : c * (i : ℝ) * u * (3 * t * Real.sqrt t) ≤
              c * (x + u) * (3 * t * Real.sqrt t) := by
            have h1 : c * ((i : ℝ) * u) * (3 * t * Real.sqrt t) ≤
                c * (x + u) * (3 * t * Real.sqrt t) := by gcongr
            linarith
          simpa [sub_neg_eq_add, add_assoc] using (hterm i hi).trans (add_le_add le_rfl h2)
        have hsum_const := Finset.sum_le_sum hle
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_const
        have hcard_le : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
        refine hsum_const.trans ?_; rw [mul_add]; gcongr
      have hriemann := phiFun_two_mul_riemann_bound hx hu
      have hcomb : |∑ i ∈ Finset.Ico 1 N, Real.log (GFun c i (1 - t)) -
          (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y))| ≤
          |∑ i ∈ Finset.Ico 1 N, Real.log (GFun c i (1 - t)) -
            ∑ i ∈ Finset.Ico 1 N, (-(c * u * phiFun (2 * (i : ℝ) * u)))| +
          c * |∑ i ∈ Finset.Ico 1 N, u * phiFun (2 * (i : ℝ) * u) -
            ∫ y in (0 : ℝ)..x, phiFun (2 * y)| := by
        have hrew : ∑ i ∈ Finset.Ico 1 N, (-(c * u * phiFun (2 * (i : ℝ) * u))) =
            -c * ∑ i ∈ Finset.Ico 1 N, u * phiFun (2 * (i : ℝ) * u) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        have hid : ∑ i ∈ Finset.Ico 1 N, Real.log (GFun c i (1 - t)) -
            (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y)) =
            (∑ i ∈ Finset.Ico 1 N, Real.log (GFun c i (1 - t)) -
              ∑ i ∈ Finset.Ico 1 N, (-(c * u * phiFun (2 * (i : ℝ) * u)))) +
            (-c) * (∑ i ∈ Finset.Ico 1 N, u * phiFun (2 * (i : ℝ) * u) -
              ∫ y in (0 : ℝ)..x, phiFun (2 * y)) := by rw [hrew]; ring
        rw [hid]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_neg, abs_of_pos hc]
      have husq : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
      have htsqrt : Real.sqrt t ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have htsqrt_le : t * Real.sqrt t ≤ t := by nlinarith
      have hNu1 : (N : ℝ) * u ≤ x + 1 := by linarith
      have hN_mul_t : (N : ℝ) * t ≤ (x + 1) * u := by
        calc (N : ℝ) * t ≤ (N : ℝ) * (u * u) := by
              have h1 : t ≤ u * u := by linarith [husq]
              exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
          _ = ((N : ℝ) * u) * u := by ring
          _ ≤ (x + 1) * u := mul_le_mul_of_nonneg_right hNu1 hu.le
      have hterm_a : (N : ℝ) * (2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t) ≤
          (2 + 2 * c ^ 2 + c) * (x + 1) * u := by
        have hinner : 2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t ≤ (2 + 2 * c ^ 2 + c) * t := by
          rw [husq]
          have h1 : c * (t * Real.sqrt t) ≤ c * t := mul_le_mul_of_nonneg_left htsqrt_le hc.le
          linarith
        calc (N : ℝ) * (2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t)
            ≤ (N : ℝ) * ((2 + 2 * c ^ 2 + c) * t) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg N)
          _ = (2 + 2 * c ^ 2 + c) * ((N : ℝ) * t) := by ring
          _ ≤ (2 + 2 * c ^ 2 + c) * ((x + 1) * u) :=
              mul_le_mul_of_nonneg_left hN_mul_t (by positivity)
          _ = (2 + 2 * c ^ 2 + c) * (x + 1) * u := by ring
      have hterm_b : (N : ℝ) * (c * (x + u) * (3 * t * Real.sqrt t)) ≤
          3 * c * (x + 1) ^ 2 * u := by
        have hxu : x + u ≤ x + 1 := by linarith
        have h1 : 3 * t * Real.sqrt t ≤ 3 * t := by linarith
        have h2 : c * (x + u) * (3 * t * Real.sqrt t) ≤ 3 * c * (x + 1) * t := by
          calc c * (x + u) * (3 * t * Real.sqrt t)
              ≤ c * (x + 1) * (3 * t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hxu hc.le) h1 (by positivity) (by positivity)
            _ = 3 * c * (x + 1) * t := by ring
        calc (N : ℝ) * (c * (x + u) * (3 * t * Real.sqrt t))
            ≤ (N : ℝ) * (3 * c * (x + 1) * t) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
          _ = 3 * c * (x + 1) * ((N : ℝ) * t) := by ring
          _ ≤ 3 * c * (x + 1) * ((x + 1) * u) := mul_le_mul_of_nonneg_left hN_mul_t (by positivity)
          _ = 3 * c * (x + 1) ^ 2 * u := by ring
      calc |∑ i ∈ Finset.Ico 1 N, Real.log (GFun c i (1 - t)) -
            (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y))|
          ≤ ((N : ℝ) * (2 * t + c ^ 2 * u ^ 2 + c * t * Real.sqrt t) +
              (N : ℝ) * (c * (x + u) * (3 * t * Real.sqrt t))) + c * (2 * u) :=
            hcomb.trans (add_le_add hsum_err (mul_le_mul_of_nonneg_left hriemann hc.le))
        _ ≤ (3 * c * (x + 1) ^ 2 + (2 + 2 * c ^ 2 + c) * (x + 1)) * u + 2 * c * u := by
            linarith [hterm_a, hterm_b]
    have hzero : Tendsto (fun t : ℝ ↦
        (3 * c * (x + 1) ^ 2 + (2 + 2 * c ^ 2 + c) * (x + 1)) * Real.sqrt (2 * t) +
          2 * c * Real.sqrt (2 * t))
        (𝓝[>] 0) (𝓝 0) := by
      have hsq0 : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * t)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ Real.sqrt (2 * t)) 0 :=
          (continuous_const.mul continuous_id).sqrt.continuousAt
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hsq0).add (tendsto_const_nhds.mul hsq0)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero
  have hexp_lim :
      Tendsto (fun t : ℝ ↦ Real.exp
        (∑ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), Real.log (GFun c i (1 - t))))
        (𝓝[>] 0) (𝓝 (Real.exp (-c * ∫ y in (0 : ℝ)..x, phiFun (2 * y)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hsum_tendsto
  refine hexp_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hs0 : 0 < 1 - t := by linarith [ht.2]
  have hs1 : 1 - t < 1 := by linarith [ht.1]
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (GFun_pos hc.le (Nat.cast_nonneg i) hs0 hs1)

/-- Main Section 4 dominated-convergence limit: for `c > 0` and `ℓ : ℕ`,
`hSeriesRHS c ℓ (1 - t) * t^((ℓ + 3)/2) → KConst c ℓ` as `t → 0⁺`. -/
theorem tendsto_hSeriesRHS_nhdsGT_zero {c : ℝ} (hc : 0 < c) (ℓ : ℕ) :
    Tendsto (fun t : ℝ ↦ hSeriesRHS c ℓ (1 - t) * t ^ (((ℓ : ℝ) + 3) / 2))
      (𝓝[>] 0) (𝓝 (KConst c ℓ)) := by
  let δ : ℝ := min (1 / 8) (1 / (4 * c ^ 2))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have hev_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      hSeriesRHS c ℓ (1 - t) * t ^ (((ℓ : ℝ) + 3) / 2) =
        ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (1 - t) *
          ∫ x in Set.Ioi (0 : ℝ), stepIntegrand c ℓ t x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hSeriesRHS_eq_integral_stepIntegrand hc.le ℓ ht.1 ht.2
  refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
  have hint_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), stepIntegrand c ℓ t x) (𝓝[>] 0)
        (𝓝 (∫ x in Set.Ioi (0 : ℝ),
          x ^ ℓ * ((2 : ℝ) ^ c * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ Real.exp (c / 32) * (x + (ℓ : ℝ) + 1) ^ ℓ * Real.exp (-(c / 64) * x))
      ?_ ?_ (integrableOn_stepBound hc ℓ) ?_
    · exact Eventually.of_forall fun t ↦ (measurable_stepIntegrand c ℓ t).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact stepIntegrand_uniform_bound hc ℓ ht.1 ht.2.le (Set.mem_Ioi.mp hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact tendsto_stepIntegrand_pointwise hc ℓ (Set.mem_Ioi.mp hx)
  have hlim_pref : Tendsto (fun t : ℝ ↦ ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (1 - t))
      (𝓝[>] 0) (𝓝 ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2))) := by
    have hc_lim : Tendsto (fun t : ℝ ↦ ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (1 - t))
        (𝓝 (0 : ℝ)) (𝓝 (((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
    simpa using hc_lim.mono_left nhdsWithin_le_nhds
  have hmul := hlim_pref.mul hint_tendsto
  have hconst_eq :
      ((ℓ + 1 : ℝ) / (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ ℓ * ((2 : ℝ) ^ c * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c) = KConst c ℓ := by
    have hpull : (∫ x in Set.Ioi (0 : ℝ),
        x ^ ℓ * ((2 : ℝ) ^ c * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c)) =
        (2 : ℝ) ^ c * ∫ x in Set.Ioi (0 : ℝ),
          x ^ ℓ * (Real.exp x / (Real.exp (2 * x) + 1)) ^ c := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; ring
    rw [hpull, KConst_def]; ring
  rwa [hconst_eq] at hmul

/-- Asymptotic equivalence for Section 4 (`\eqref{4.10}` / Proposition 3.5):
`hSeriesRHS c ℓ s ~[𝓝[<] 1] KConst c ℓ / (1 - s)^((ℓ + 3)/2)`. -/
theorem isEquivalent_hSeriesRHS {c : ℝ} (hc : 0 < c) (ℓ : ℕ) :
    (fun s : ℝ ↦ hSeriesRHS c ℓ s) ~[𝓝[<] 1]
      (fun s : ℝ ↦ KConst c ℓ / (1 - s) ^ (((ℓ : ℝ) + 3) / 2)) := by
  have hK : KConst c ℓ ≠ 0 := (KConst_pos hc ℓ).ne'
  have hmap : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc_lim : Tendsto (fun s : ℝ ↦ (1 : ℝ) - s) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcont : ContinuousAt (fun s : ℝ ↦ (1 : ℝ) - s) 1 :=
          (continuous_const.sub continuous_id).continuousAt
        simpa using hcont.tendsto
      exact hc_lim.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun s (hs : s < 1) ↦ sub_pos.mpr hs
  have hratio : Tendsto (fun s : ℝ ↦
        (hSeriesRHS c ℓ s * (1 - s) ^ (((ℓ : ℝ) + 3) / 2)) / KConst c ℓ)
      (𝓝[<] 1) (𝓝 1) := by
    have hcomp := (tendsto_hSeriesRHS_nhdsGT_zero hc ℓ).comp hmap
    have hdiv := hcomp.div_const (KConst c ℓ)
    rw [div_self hK] at hdiv
    refine hdiv.congr fun s ↦ ?_; simp [Function.comp_apply]
  refine Asymptotics.isEquivalent_of_tendsto_one (hratio.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  have h1s : (1 - s) ^ (((ℓ : ℝ) + 3) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (sub_pos.mpr hs) _).ne'
  dsimp only [Pi.div_apply]; field_simp [hK, h1s]

end SeriesAsymptotics
end Papers.arxiv_2602_10721
