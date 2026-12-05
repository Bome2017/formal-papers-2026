module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poulami Paul, Chanchal Kundu, "Normalized
   Fractional Order Entropy-Based Decision-Making Models under Risk", arXiv:2601.19715 (v1),
   https://arxiv.org/abs/2601.19715. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19715.RiskModels
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# NEU-FEV Variance Sensitivity and Empirical Stock Return Models

Variance sensitivity analysis of the NEU-FEV target, Gateaux influence function under single-point
contamination, target variance propagation with the fourth-central-moment bound, and empirical
histogram discretization and Kahneman–Tversky utility from Sections 3.1–3.2 of Poulami Paul and
Chanchal Kundu, "Normalized Fractional Order Entropy-Based Decision-Making Models under Risk"
(`arXiv:2601.19715v1`).

## Main declarations

- `sampleMean`, `sampleVariance`, `sampleAction`, `bessel_correction`, `sampleVariance_eq_bessel`.
- `neuFEVTarget`, `neuFEVRisk_eq_neuFEVTarget`, `hasDerivAt_neuFEVTarget`, `neuFEVTarget_sub`.
- `varianceInfluence`, `RiskyAction.contaminate`, `mixtureVariance`, `mixtureVariance_eq`,
  `RiskyAction.contaminate_variance`, `hasDerivAt_mixtureVariance_zero`.
- `variance_div_const`, `variance_neuFEVTarget`, `integral_sq_dev_sub_variance_eq`,
  `fourth_central_moment_sub_variance_sq_nonneg`.
- `logReturn`, `sum_logReturn_telescope`, `histBin`, `histBin_pairwise_disjoint`,
  `iUnion_histBin_eq_Icc`, `histCount`, `histProb`, `histPMF`, `histPayoff`,
  `empiricalStockAction`, `empiricalStockAction_expectedPayoff`.
- `sShapedUtility`, `sShapedUtility_strictMono`, `sShapedUtility_continuous`,
  `sShapedUtility_concaveOn`, `sShapedUtility_convexOn`,
  `empiricalStock_neuFERisk_and_neuFEVRisk_bounds`.

## Source correspondence

In `document.tex` (`arXiv:2601.19715v1`):
- Section 3.1 (`document.tex:290-356`): sample variance and target derivative (`293`, `300`,
  `304-311`), variance influence and contamination (`314-322`), target variance propagation and
  fourth-moment fluctuation (`327-348`).
- Section 3.2 (`document.tex:635-665`): empirical log-returns (Eq. (4.9), `637`), histogram
  discretization (Eqs. (4.16)–(4.18), `644-657`), and S-shaped utility (`660-663`).

All results are proved under standard Lean axioms.

## Formalization Notes

In `document.tex:641,650`, the histogram specification prints the half-open index range as
$k = 1, \dots, \mathcal{J}$ (and writes $\mathcal{J}_{14} = [0.086, 0.107]$), overlapping with the
closed final bin $\mathcal{J}_{\mathcal{J}} = [r_{\mathcal{J}-1}, r_{\mathcal{J}}]$; `histBin`
uses half-open bins $[r_{\min} + k\Delta, r_{\min} + (k+1)\Delta)$ for $k + 1 < J$ and closed
$[r_{\min} + k\Delta, r_{\max}]$ for $k + 1 = J$ to form a genuine partition.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_19715

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section SampleVarianceAndSensitivity

/-- Sample mean $\bar r = \frac{1}{n}\sum_{i=1}^n r_i$, returning `0` when `n = 0`. -/
def sampleMean {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else (∑ i : Fin n, r i) / (n : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def {n : ℕ} (r : Fin n → ℝ) :
    sampleMean r = if n = 0 then 0 else (∑ i : Fin n, r i) / (n : ℝ) := by rfl

/-- Sample mean formula when `0 < n`. -/
lemma sampleMean_of_pos {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    sampleMean r = (∑ i : Fin n, r i) / (n : ℝ) :=
  by rw [sampleMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']

/-- Shifting every return by `c` shifts the sample mean by `c` when `0 < n`. -/
lemma sampleMean_shift {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (c : ℝ) :
    sampleMean (fun i ↦ r i + c) = sampleMean r + c := by
  rw [sampleMean_of_pos hn, sampleMean_of_pos hn, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp

/-- Scaling every return by `k` scales the sample mean by `k`. -/
lemma sampleMean_scale {n : ℕ} (r : Fin n → ℝ) (k : ℝ) :
    sampleMean (fun i ↦ k * r i) = k * sampleMean r := by
  by_cases hn : n = 0
  · subst hn; simp [sampleMean_def]
  · have hpos := Nat.pos_of_ne_zero hn
    rw [sampleMean_of_pos hpos, sampleMean_of_pos hpos, ← Finset.mul_sum, mul_div_assoc]

/-- Unbiased sample variance $s^2 = \frac{1}{n-1}\sum_{i=1}^n (r_i - \bar r)^2$, returning `0`
when `n ≤ 1`. -/
def sampleVariance {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  if n ≤ 1 then 0 else (∑ i : Fin n, (r i - sampleMean r) ^ 2) / ((n : ℝ) - 1)

/-- Definitional unfolding of `sampleVariance`. -/
lemma sampleVariance_def {n : ℕ} (r : Fin n → ℝ) :
    sampleVariance r =
      if n ≤ 1 then 0 else (∑ i : Fin n, (r i - sampleMean r) ^ 2) / ((n : ℝ) - 1) := by rfl

/-- Sample variance formula when `1 < n`. -/
lemma sampleVariance_of_one_lt {n : ℕ} (hn : 1 < n) (r : Fin n → ℝ) :
    sampleVariance r = (∑ i : Fin n, (r i - sampleMean r) ^ 2) / ((n : ℝ) - 1) :=
  by rw [sampleVariance_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_lt hn)]

/-- Sample variance is nonnegative. -/
theorem sampleVariance_nonneg {n : ℕ} (r : Fin n → ℝ) : 0 ≤ sampleVariance r := by
  by_cases hn : n ≤ 1
  · simp [sampleVariance_def, hn]
  · have hlt := Nat.lt_of_not_le hn
    rw [sampleVariance_of_one_lt hlt]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sub_pos.mpr (by exact_mod_cast hlt)).le

/-- Sample variance is shift-invariant. -/
theorem sampleVariance_shift {n : ℕ} (r : Fin n → ℝ) (c : ℝ) :
    sampleVariance (fun i ↦ r i + c) = sampleVariance r := by
  by_cases hn : n ≤ 1
  · simp [sampleVariance_def, hn]
  · have hlt := Nat.lt_of_not_le hn
    rw [sampleVariance_of_one_lt hlt, sampleVariance_of_one_lt hlt,
      sampleMean_shift (Nat.zero_lt_of_lt hlt)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scaling returns by `k` scales sample variance by `k ^ 2`. -/
theorem sampleVariance_scale {n : ℕ} (r : Fin n → ℝ) (k : ℝ) :
    sampleVariance (fun i ↦ k * r i) = k ^ 2 * sampleVariance r := by
  by_cases hn : n ≤ 1
  · simp [sampleVariance_def, hn]
  · have hlt := Nat.lt_of_not_le hn
    rw [sampleVariance_of_one_lt hlt, sampleVariance_of_one_lt hlt, sampleMean_scale,
      mul_div_assoc', Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Uniform empirical `RiskyAction` induced by `n` observed return values when `0 < n`. -/
@[expose] def sampleAction {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) : RiskyAction where
  numStates := n; numStates_pos := hn; payoff := r
  dist := let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; PMF.uniformFintype (Fin n)

/-- Expected payoff of the uniform empirical action equals the sample mean. -/
theorem sampleAction_expectedPayoff {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    (sampleAction hn r).expectedPayoff = sampleMean r := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [RiskyAction.expectedPayoff_def, sampleMean_of_pos hn]
  change ∑ j : Fin n, (PMF.uniformFintype (Fin n) j).toReal * r j = (∑ i : Fin n, r i) / n
  simp_rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div]

/-- Bessel's correction relating the population variance of the uniform empirical action to the
unbiased sample variance when `1 < n`. -/
theorem bessel_correction {n : ℕ} (hn : 1 < n) (r : Fin n → ℝ) :
    ((n : ℝ) - 1) * sampleVariance r =
      (n : ℝ) * (sampleAction (Nat.zero_lt_of_lt hn) r).variance := by
  have hpos := Nat.zero_lt_of_lt hn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hpos
  have hden : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [sampleVariance_of_one_lt hn, RiskyAction.variance_def, sampleAction_expectedPayoff hpos r,
    mul_div_cancel₀ _ hden]
  change ∑ i : Fin n, (r i - sampleMean r) ^ 2 =
    (n : ℝ) * ∑ j : Fin n, (PMF.uniformFintype (Fin n) j).toReal * (r j - sampleMean r) ^ 2
  simp_rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- Explicit ratio form of Bessel's correction relating `sampleVariance` and action variance. -/
theorem sampleVariance_eq_bessel {n : ℕ} (hn : 1 < n) (r : Fin n → ℝ) :
    sampleVariance r =
      ((n : ℝ) / ((n : ℝ) - 1)) * (sampleAction (Nat.zero_lt_of_lt hn) r).variance := by
  have hden : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hn)).ne'
  have hb := bessel_correction hn r; field_simp at hb ⊢; linarith

/-- Linear-normalization NEU-FEV target functional
$T = \frac{\lambda}{2}(\mathrm{NS}_q + s^2 / V_{\max}) - (1 - \lambda)\mathrm{NEU}$. -/
def neuFEVTarget (lam ns s2 vmax neu : ℝ) : ℝ :=
  (lam / 2) * (ns + s2 / vmax) - (1 - lam) * neu

/-- Definitional unfolding of `neuFEVTarget`. -/
lemma neuFEVTarget_def (lam ns s2 vmax neu : ℝ) :
    neuFEVTarget lam ns s2 vmax neu = (lam / 2) * (ns + s2 / vmax) - (1 - lam) * neu := by rfl

/-- `neuFEVRisk` agrees with `neuFEVTarget` at an action's normalized entropy, variance,
maximum variance, and normalized expected utility. -/
theorem neuFEVRisk_eq_neuFEVTarget {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) :
    neuFEVRisk 𝒜 ϑ q lam i =
      neuFEVTarget lam ((𝒜 i).normalizedEntropy q) (𝒜 i).variance (maxVariance 𝒜)
        ((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) :=
  by rw [neuFEVRisk_eq, neuFEVTarget_def]

/-- Partial derivative $\frac{\partial T}{\partial s^2} = \frac{\lambda}{2 V_{\max}}$ of the
NEU-FEV target with respect to sample variance for $V_{\max} \neq 0$. -/
theorem hasDerivAt_neuFEVTarget (lam ns s2 vmax neu : ℝ) (hv : vmax ≠ 0) :
    HasDerivAt (fun s ↦ neuFEVTarget lam ns s vmax neu) (lam / (2 * vmax)) s2 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ns + s / vmax) (1 / vmax) s2 := by
    simpa only [one_div] using ((hasDerivAt_id' s2).div_const vmax).const_add ns
  have hderiv : (lam / 2) * (1 / vmax) = lam / (2 * vmax) := by field_simp
  simpa only [neuFEVTarget_def, hderiv] using (h1.const_mul (lam / 2)).sub_const ((1 - lam) * neu)

/-- Exact linear response $\Delta T = \frac{\lambda}{2 V_{\max}}\Delta s^2$ of `neuFEVTarget` to
an additive variance perturbation `ds2`. -/
theorem neuFEVTarget_sub (lam ns s2 ds2 vmax neu : ℝ) (hv : vmax ≠ 0) :
    neuFEVTarget lam ns (s2 + ds2) vmax neu - neuFEVTarget lam ns s2 vmax neu =
      (lam / (2 * vmax)) * ds2 := by
  rw [neuFEVTarget_def, neuFEVTarget_def]; field_simp; ring

/-- Gateaux influence function $\mathrm{IF}(x; \mathrm{Var}) = (x - \mu)^2 - \sigma^2$. -/
def varianceInfluence (μ σ2 x : ℝ) : ℝ := (x - μ) ^ 2 - σ2

/-- Definitional unfolding of `varianceInfluence`. -/
lemma varianceInfluence_def (μ σ2 x : ℝ) : varianceInfluence μ σ2 x = (x - μ) ^ 2 - σ2 := by rfl

/-- Mixture of a finite-state `RiskyAction` with a point mass at payoff `x` of contamination
weight `ε ∈ [0, 1]`. -/
@[expose] def RiskyAction.contaminate (A : RiskyAction) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : ℝ) : RiskyAction where
  numStates := A.numStates + 1; numStates_pos := Nat.succ_pos A.numStates
  payoff := Fin.cases x A.payoff
  dist := PMF.ofFintype (Fin.cases (ENNReal.ofReal ε) (fun j ↦ ENNReal.ofReal (1 - ε) * A.dist j))
    (by
      rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
      have hsum : ∑ j : Fin A.numStates, A.dist j = 1 :=
        (tsum_fintype fun j ↦ A.dist j).symm.trans A.dist.tsum_coe
      rw [hsum, mul_one, ← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1), add_sub_cancel,
        ENNReal.ofReal_one])

/-- Payoff at the contamination state `0` of `A.contaminate`. -/
@[simp, grind =] theorem RiskyAction.contaminate_payoff_zero (A : RiskyAction) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) :
    (A.contaminate ε hε0 hε1 x).payoff (0 : Fin (A.numStates + 1)) = x := by rfl

/-- Payoff at state `j.succ` of `A.contaminate`. -/
@[simp, grind =] theorem RiskyAction.contaminate_payoff_succ (A : RiskyAction) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) (j : Fin A.numStates) :
    (A.contaminate ε hε0 hε1 x).payoff j.succ = A.payoff j := by rfl

/-- Probability mass at the contamination state `0` of `A.contaminate`. -/
@[simp, grind =] theorem RiskyAction.contaminate_dist_zero (A : RiskyAction) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) :
    (A.contaminate ε hε0 hε1 x).dist (0 : Fin (A.numStates + 1)) = ENNReal.ofReal ε := by rfl

/-- Probability mass at state `j.succ` of `A.contaminate`. -/
@[simp, grind =] theorem RiskyAction.contaminate_dist_succ (A : RiskyAction) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) (j : Fin A.numStates) :
    (A.contaminate ε hε0 hε1 x).dist j.succ = ENNReal.ofReal (1 - ε) * A.dist j := by rfl

/-- Expected payoff of the contaminated action `(1 - ε) * E[A] + ε * x`. -/
theorem RiskyAction.contaminate_expectedPayoff (A : RiskyAction) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : ℝ) :
    (A.contaminate ε hε0 hε1 x).expectedPayoff = (1 - ε) * A.expectedPayoff + ε * x := by
  have hlhs : (A.contaminate ε hε0 hε1 x).expectedPayoff = ∑ k : Fin (A.numStates + 1),
      ((A.contaminate ε hε0 hε1 x).dist k).toReal * (A.contaminate ε hε0 hε1 x).payoff k := by
    rw [RiskyAction.expectedPayoff_def]; rfl
  rw [hlhs, RiskyAction.expectedPayoff_def, Fin.sum_univ_succ]
  simp only [RiskyAction.contaminate_dist_zero, RiskyAction.contaminate_dist_succ,
    RiskyAction.contaminate_payoff_zero, RiskyAction.contaminate_payoff_succ,
    ENNReal.toReal_ofReal hε0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Population variance of a `(1 - ε)` / `ε` mixture of `(μ, σ2)` with a point mass at `x`. -/
def mixtureVariance (μ σ2 x ε : ℝ) : ℝ :=
  (1 - ε) * (σ2 + μ ^ 2) + ε * x ^ 2 - ((1 - ε) * μ + ε * x) ^ 2

/-- Definitional unfolding of `mixtureVariance`. -/
lemma mixtureVariance_def (μ σ2 x ε : ℝ) :
    mixtureVariance μ σ2 x ε =
      (1 - ε) * (σ2 + μ ^ 2) + ε * x ^ 2 - ((1 - ε) * μ + ε * x) ^ 2 := by rfl

/-- Simplified quadratic form of `mixtureVariance`. -/
theorem mixtureVariance_eq (μ σ2 x ε : ℝ) :
    mixtureVariance μ σ2 x ε = (1 - ε) * σ2 + ε * (1 - ε) * (x - μ) ^ 2 :=
  by rw [mixtureVariance_def]; ring

/-- Variance of the contaminated action equals `mixtureVariance A.expectedPayoff A.variance x ε`.
-/
theorem RiskyAction.contaminate_variance (A : RiskyAction) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : ℝ) :
    (A.contaminate ε hε0 hε1 x).variance = mixtureVariance A.expectedPayoff A.variance x ε := by
  have hlhs : (A.contaminate ε hε0 hε1 x).variance = (∑ k : Fin (A.numStates + 1),
      ((A.contaminate ε hε0 hε1 x).dist k).toReal * (A.contaminate ε hε0 hε1 x).payoff k ^ 2) -
      (A.contaminate ε hε0 hε1 x).expectedPayoff ^ 2 := by
    rw [RiskyAction.variance_eq_second_moment_sub_sq]; rfl
  have hm2 : ∑ j : Fin A.numStates, (A.dist j).toReal * A.payoff j ^ 2 =
      A.variance + A.expectedPayoff ^ 2 := by linarith [A.variance_eq_second_moment_sub_sq]
  rw [hlhs, A.contaminate_expectedPayoff ε hε0 hε1 x, mixtureVariance_def, Fin.sum_univ_succ]
  simp only [RiskyAction.contaminate_dist_zero, RiskyAction.contaminate_dist_succ,
    RiskyAction.contaminate_payoff_zero, RiskyAction.contaminate_payoff_succ,
    ENNReal.toReal_ofReal hε0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    mul_assoc, ← Finset.mul_sum, hm2]
  ring

/-- The derivative of `mixtureVariance` at `ε = 0` equals `varianceInfluence μ σ2 x`. -/
theorem hasDerivAt_mixtureVariance_zero (μ σ2 x : ℝ) :
    HasDerivAt (fun ε ↦ mixtureVariance μ σ2 x ε) (varianceInfluence μ σ2 x) 0 := by
  have heq : (fun ε ↦ mixtureVariance μ σ2 x ε) =
      fun ε ↦ (1 - ε) * σ2 + ε * (1 - ε) * (x - μ) ^ 2 := by
    ext ε; exact mixtureVariance_eq μ σ2 x ε
  have hsub : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (-1) 0 := (hasDerivAt_id 0).const_sub (1 : ℝ)
  have h3 : HasDerivAt (fun ε : ℝ ↦ (1 - ε) * σ2 + ε * (1 - ε) * (x - μ) ^ 2)
      (-1 * σ2 + (1 * (1 - 0) + 0 * (-1)) * (x - μ) ^ 2) 0 :=
    (hsub.mul_const σ2).add (((hasDerivAt_id 0).mul hsub).mul_const ((x - μ) ^ 2))
  rw [heq, varianceInfluence_def]; convert h3 using 1; ring

/-- First-order Gateaux sensitivity of `neuFEVTarget` under contamination at weight `ε = 0`. -/
theorem hasDerivAt_neuFEVTarget_mixtureVariance_zero (lam ns μ σ2 x vmax neu : ℝ)
    (hv : vmax ≠ 0) :
    HasDerivAt (fun ε ↦ neuFEVTarget lam ns (mixtureVariance μ σ2 x ε) vmax neu)
      ((lam / (2 * vmax)) * varianceInfluence μ σ2 x) 0 := by
  have h1 := hasDerivAt_neuFEVTarget lam ns (mixtureVariance μ σ2 x 0) vmax neu hv
  have hcomp : HasDerivAt (fun ε ↦ neuFEVTarget lam ns (mixtureVariance μ σ2 x ε) vmax neu)
      (varianceInfluence μ σ2 x * (lam / (2 * vmax))) 0 := by
    simpa only [Function.comp_def, smul_eq_mul] using
      h1.scomp 0 (hasDerivAt_mixtureVariance_zero μ σ2 x)
  rwa [mul_comm] at hcomp

end SampleVarianceAndSensitivity

section TargetVariancePropagation

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Scaling of variance under linear normalization by `vmax`. -/
theorem variance_div_const (S2 : Ω → ℝ) (vmax : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ S2 ω / vmax) P =
      vmax⁻¹ ^ 2 * ProbabilityTheory.variance S2 P := by
  simpa only [div_eq_inv_mul] using ProbabilityTheory.variance_const_mul vmax⁻¹ S2 P

variable [IsProbabilityMeasure P]

/-- Exact variance decomposition of the NEU-FEV target in terms of the variances and covariances
of `NSq`, `NormVar`, and `NEU`. -/
theorem variance_neuFEVTarget (lam : ℝ) {NSq NormVar NEU : Ω → ℝ}
    (hNSq : MemLp NSq 2 P) (hNormVar : MemLp NormVar 2 P) (hNEU : MemLp NEU 2 P) :
    ProbabilityTheory.variance
        (fun ω ↦ (lam / 2) * (NSq ω + NormVar ω) - (1 - lam) * NEU ω) P =
      (lam / 2) ^ 2 * ProbabilityTheory.variance NSq P +
        (lam / 2) ^ 2 * ProbabilityTheory.variance NormVar P +
        (1 - lam) ^ 2 * ProbabilityTheory.variance NEU P +
        2 * (lam / 2) ^ 2 * ProbabilityTheory.covariance NSq NormVar P -
        2 * (lam / 2) * (1 - lam) * ProbabilityTheory.covariance NSq NEU P -
        2 * (lam / 2) * (1 - lam) * ProbabilityTheory.covariance NormVar NEU P := by
  have hA : MemLp (fun ω ↦ (lam / 2) * (NSq ω + NormVar ω)) 2 P :=
    (hNSq.add hNormVar).const_mul (lam / 2)
  have hB : MemLp (fun ω ↦ (1 - lam) * NEU ω) 2 P := hNEU.const_mul (1 - lam)
  have hcov : cov[fun ω ↦ NSq ω + NormVar ω, NEU; P] = cov[NSq, NEU; P] + cov[NormVar, NEU; P] :=
    ProbabilityTheory.covariance_add_left hNSq hNormVar hNEU
  rw [ProbabilityTheory.variance_fun_sub hA hB,
    ProbabilityTheory.variance_const_mul (lam / 2) (fun ω ↦ NSq ω + NormVar ω) P,
    ProbabilityTheory.variance_fun_add hNSq hNormVar,
    ProbabilityTheory.variance_const_mul (1 - lam) NEU P,
    ProbabilityTheory.covariance_const_mul_left (lam / 2),
    ProbabilityTheory.covariance_const_mul_right (1 - lam), hcov]
  ring

private lemma integrable_sub_mean_pow_four {X : Ω → ℝ} (hX : MemLp X 4 P) :
    Integrable (fun ω ↦ (X ω - ∫ t, X t ∂P) ^ 4) P := by
  have hsub : MemLp (fun ω ↦ X ω - ∫ t, X t ∂P) 4 P := hX.sub (memLp_const (∫ t, X t ∂P))
  refine (hsub.integrable_norm_pow' (p := 4)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs]
  have h4 : |X ω - ∫ t, X t ∂P| ^ 4 = (|X ω - ∫ t, X t ∂P| ^ 2) ^ 2 := by ring
  rw [h4, sq_abs]; ring

private lemma integrable_sub_mean_pow_two {X : Ω → ℝ} (hX : MemLp X 4 P) :
    Integrable (fun ω ↦ (X ω - ∫ t, X t ∂P) ^ 2) P := by
  have h2 : MemLp (fun ω ↦ X ω - ∫ t, X t ∂P) 2 P :=
    (hX.sub (memLp_const (∫ t, X t ∂P))).mono_exponent (by norm_num)
  refine (h2.integrable_norm_pow' (p := 2)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, sq_abs]

/-- The L² fluctuation integral of `(X - E[X]) ^ 2` around `Var[X]` equals the fourth central
moment minus the square of the variance. -/
theorem integral_sq_dev_sub_variance_eq {X : Ω → ℝ} (hX : MemLp X 4 P) :
    ∫ ω, ((X ω - ∫ t, X t ∂P) ^ 2 - ProbabilityTheory.variance X P) ^ 2 ∂P =
      (∫ ω, (X ω - ∫ t, X t ∂P) ^ 4 ∂P) - (ProbabilityTheory.variance X P) ^ 2 := by
  set μ := ∫ t, X t ∂P
  set σ2 := ProbabilityTheory.variance X P
  have hvar : ∫ ω, (X ω - μ) ^ 2 ∂P = σ2 :=
    (ProbabilityTheory.variance_eq_integral hX.aemeasurable).symm
  have hint4 := integrable_sub_mean_pow_four P hX
  have hint2c := (integrable_sub_mean_pow_two P hX).const_mul (2 * σ2)
  have hexp : (fun ω ↦ ((X ω - μ) ^ 2 - σ2) ^ 2) =
      fun ω ↦ (X ω - μ) ^ 4 - 2 * σ2 * (X ω - μ) ^ 2 + σ2 ^ 2 := by ext ω; ring
  rw [hexp,
    integral_add (f := fun ω ↦ (X ω - μ) ^ 4 - 2 * σ2 * (X ω - μ) ^ 2)
      (g := fun _ ↦ σ2 ^ 2) (hint4.sub hint2c) (integrable_const _),
    integral_sub (f := fun ω ↦ (X ω - μ) ^ 4) (g := fun ω ↦ 2 * σ2 * (X ω - μ) ^ 2)
      hint4 hint2c,
    integral_const_mul, hvar, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Nonnegativity of $\mu_4 - \sigma^4$ for any random variable in $L^4(P)$. -/
theorem fourth_central_moment_sub_variance_sq_nonneg {X : Ω → ℝ} (hX : MemLp X 4 P) :
    0 ≤ (∫ ω, (X ω - ∫ t, X t ∂P) ^ 4 ∂P) - (ProbabilityTheory.variance X P) ^ 2 := by
  rw [← integral_sq_dev_sub_variance_eq P hX]; exact integral_nonneg fun _ ↦ sq_nonneg _

end TargetVariancePropagation

section EmpiricalReturnsAndHistogram

/-- Single-period log-return $\log(p_{\mathrm{curr}} / p_{\mathrm{prev}})$. -/
def logReturn (pCurr pPrev : ℝ) : ℝ :=
  Real.log (pCurr / pPrev)

/-- Definitional unfolding of `logReturn`. -/
lemma logReturn_def (pCurr pPrev : ℝ) :
    logReturn pCurr pPrev = Real.log (pCurr / pPrev) := by rfl

/-- Additive log difference representation of `logReturn` for positive prices. -/
theorem logReturn_eq_sub {pCurr pPrev : ℝ} (hpCurr : 0 < pCurr) (hpPrev : 0 < pPrev) :
    logReturn pCurr pPrev = Real.log pCurr - Real.log pPrev := by
  rw [logReturn_def, Real.log_div hpCurr.ne' hpPrev.ne']

/-- Telescoping sum of single-period log-returns over `T` periods equals `log (p T / p 0)`. -/
theorem sum_logReturn_telescope {T : ℕ} (p : Fin (T + 1) → ℝ) (hp : ∀ t, 0 < p t) :
    ∑ t : Fin T, logReturn (p t.succ) (p t.castSucc) = Real.log (p (Fin.last T) / p 0) := by
  induction T with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun t ↦ p t.castSucc) (fun t ↦ hp t.castSucc)
    have hcast : ∑ t : Fin m, logReturn (p t.castSucc.succ) (p t.castSucc.castSucc) =
        ∑ t : Fin m, logReturn (p t.succ.castSucc) (p t.castSucc.castSucc) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [Fin.castSucc_succ]
    change ∑ t : Fin m, logReturn (p t.castSucc.succ) (p t.castSucc.castSucc) +
        logReturn (p (Fin.last (m + 1))) (p (Fin.last m).castSucc) =
      Real.log (p (Fin.last (m + 1)) / p 0)
    rw [hcast, hprev, Fin.castSucc_zero, logReturn_eq_sub (hp _) (hp _),
      Real.log_div (hp _).ne' (hp _).ne', Real.log_div (hp _).ne' (hp _).ne']
    ring

/-- The `k`-th histogram bin partitioning `[rMin, rMax]` into `J` equal-width intervals,
half-open for `k.val + 1 < J` and closed on the right for the final bin `k.val + 1 = J`. -/
def histBin (rMin rMax : ℝ) (J : ℕ) (k : Fin J) : Set ℝ :=
  let Δ := (rMax - rMin) / (J : ℝ)
  if (k : ℕ) + 1 < J then Set.Ico (rMin + (k : ℝ) * Δ) (rMin + ((k : ℝ) + 1) * Δ)
  else Set.Icc (rMin + (k : ℝ) * Δ) rMax

/-- Definitional unfolding of `histBin`. -/
lemma histBin_def (rMin rMax : ℝ) (J : ℕ) (k : Fin J) :
    histBin rMin rMax J k =
      let Δ := (rMax - rMin) / (J : ℝ)
      if (k : ℕ) + 1 < J then Set.Ico (rMin + (k : ℝ) * Δ) (rMin + ((k : ℝ) + 1) * Δ)
      else Set.Icc (rMin + (k : ℝ) * Δ) rMax := by rfl

/-- Every histogram bin is contained in `[rMin, rMax]` when `rMin ≤ rMax` and `0 < J`. -/
theorem histBin_subset_Icc {rMin rMax : ℝ} (hle : rMin ≤ rMax) {J : ℕ} (hJ : 0 < J)
    (k : Fin J) : histBin rMin rMax J k ⊆ Set.Icc rMin rMax := by
  intro x hx
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hΔ : 0 ≤ (rMax - rMin) / (J : ℝ) := div_nonneg (sub_nonneg.mpr hle) hJpos.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [histBin_def] at hx; dsimp only at hx
  split_ifs at hx with hk
  · have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le : ((k : ℝ) + 1) ≤ J) hΔ
    rw [mul_div_cancel₀ _ hJpos.ne'] at hmul
    exact ⟨by nlinarith [hx.1], by linarith [hx.2]⟩
  · exact ⟨by nlinarith [hx.1], hx.2⟩

private lemma histBin_lower_bound {rMin rMax : ℝ} {J : ℕ} (k : Fin J) {x : ℝ}
    (hx : x ∈ histBin rMin rMax J k) :
    rMin + (k : ℝ) * ((rMax - rMin) / (J : ℝ)) ≤ x := by
  rw [histBin_def] at hx; dsimp only at hx; split_ifs at hx <;> exact hx.1

/-- Distinct histogram bins are pairwise disjoint when `rMin ≤ rMax` and `0 < J`. -/
theorem histBin_pairwise_disjoint {rMin rMax : ℝ} (hle : rMin ≤ rMax) {J : ℕ} (hJ : 0 < J) :
    Pairwise
      (fun k₁ k₂ : Fin J ↦ Disjoint (histBin rMin rMax J k₁) (histBin rMin rMax J k₂)) := by
  have hΔ : 0 ≤ (rMax - rMin) / (J : ℝ) :=
    div_nonneg (sub_nonneg.mpr hle) (Nat.cast_pos.mpr hJ).le
  have aux : ∀ k₁ k₂ : Fin J, (k₁ : ℕ) < (k₂ : ℕ) →
      Disjoint (histBin rMin rMax J k₁) (histBin rMin rMax J k₂) := by
    intro k₁ k₂ hlt
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [histBin_def] at hx1; dsimp only at hx1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_lt hlt k₂.isLt) h] at hx1
    have hx2_lo := histBin_lower_bound k₂ hx2
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : ((k₁ : ℝ) + 1) ≤ k₂) hΔ
    linarith [hx1.2]
  intro k₁ k₂ hne
  rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with h | h | h
  · exact aux k₁ k₂ h
  · exact (hne (Fin.ext h)).elim
  · exact (aux k₂ k₁ h).symm

/-- The union of the `J` histogram bins equals `[rMin, rMax]` when `rMin ≤ rMax` and `0 < J`. -/
theorem iUnion_histBin_eq_Icc {rMin rMax : ℝ} (hle : rMin ≤ rMax) {J : ℕ} (hJ : 0 < J) :
    (⋃ k : Fin J, histBin rMin rMax J k) = Set.Icc rMin rMax := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ histBin_subset_Icc hle hJ k) ?_
  intro x ⟨hlo, hhi⟩
  rcases eq_or_lt_of_le hle with hEq | hlt
  · have hx_eq : x = rMin := le_antisymm (hhi.trans_eq hEq.symm) hlo
    refine Set.mem_iUnion.mpr ⟨⟨J - 1, Nat.sub_lt hJ one_pos⟩, ?_⟩
    rw [histBin_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ← hEq, hx_eq]; simp
  · have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    set Δ := (rMax - rMin) / (J : ℝ)
    have hΔpos : 0 < Δ := div_pos (sub_pos.mpr hlt) hJpos
    rcases eq_or_lt_of_le hhi with rfl | hx_lt
    · refine Set.mem_iUnion.mpr ⟨⟨J - 1, Nat.sub_lt hJ one_pos⟩, ?_⟩
      rw [histBin_def]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hmul := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le J 1 : ((J - 1 : ℕ) : ℝ) ≤ J) hΔpos.le
      have hJΔ : (J : ℝ) * Δ = x - rMin := mul_div_cancel₀ _ hJpos.ne'
      exact ⟨by linarith, le_rfl⟩
    · have hqJ : (x - rMin) / Δ < J := by
        rw [div_lt_iff₀ hΔpos]
        have hJΔ : (J : ℝ) * Δ = rMax - rMin := mul_div_cancel₀ _ hJpos.ne'
        linarith
      set m := Nat.floor ((x - rMin) / Δ)
      have hm_le := Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo) hΔpos.le)
      have hm_lt1 := Nat.lt_floor_add_one ((x - rMin) / Δ)
      refine Set.mem_iUnion.mpr ⟨⟨m, by exact_mod_cast lt_of_le_of_lt hm_le hqJ⟩, ?_⟩
      have h1 := mul_le_mul_of_nonneg_right hm_le hΔpos.le
      have h2 := mul_lt_mul_of_pos_right hm_lt1 hΔpos
      rw [div_mul_cancel₀ _ hΔpos.ne'] at h1 h2
      rw [histBin_def]; dsimp only
      split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Number of return observations falling in histogram bin `k`. -/
def histCount {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ) (k : Fin J) : ℕ :=
  let : DecidablePred (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k) := Classical.decPred _
  (Finset.univ.filter fun t : Fin T ↦ r t ∈ histBin rMin rMax J k).card

/-- Definitional unfolding of `histCount`. -/
lemma histCount_def {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ) (k : Fin J) :
    histCount rMin rMax J r k =
      let : DecidablePred (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k) := Classical.decPred _
      (Finset.univ.filter fun t : Fin T ↦ r t ∈ histBin rMin rMax J k).card := by rfl

private lemma mem_histBin_unique {rMin rMax : ℝ} (hle : rMin ≤ rMax) {J : ℕ} (hJ : 0 < J)
    {x : ℝ} (hx : x ∈ Set.Icc rMin rMax) : ∃! k : Fin J, x ∈ histBin rMin rMax J k := by
  have hx' : x ∈ ⋃ k : Fin J, histBin rMin rMax J k := by
    rw [iUnion_histBin_eq_Icc hle hJ]; exact hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx'
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  by_contra hne; exact (histBin_pairwise_disjoint hle hJ hne).notMem_of_mem_left hk' hk

private lemma histFilter_biUnion_eq_univ {T J : ℕ} {rMin rMax : ℝ} (r : Fin T → ℝ)
    (hr : ∀ t : Fin T, r t ∈ Set.Icc rMin rMax) (hJ : 0 < J) (hle : rMin ≤ rMax)
    [∀ k : Fin J, DecidablePred (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k)] :
    (Finset.univ : Finset (Fin J)).biUnion
      (fun k ↦ Finset.univ.filter fun t : Fin T ↦ r t ∈ histBin rMin rMax J k) = Finset.univ := by
  ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
  obtain ⟨k, hk, _⟩ := mem_histBin_unique hle hJ (hr t); exact ⟨k, hk⟩

private lemma histFilter_pairwiseDisjoint {T J : ℕ} {rMin rMax : ℝ} (r : Fin T → ℝ)
    (hJ : 0 < J) (hle : rMin ≤ rMax)
    [∀ k : Fin J, DecidablePred (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k)] :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin J))
      (fun k ↦ Finset.univ.filter fun t : Fin T ↦ r t ∈ histBin rMin rMax J k) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (Finset.univ.filter fun t : Fin T ↦ r t ∈ histBin rMin rMax J k₁)
    (Finset.univ.filter fun t : Fin T ↦ r t ∈ histBin rMin rMax J k₂)
  rw [Finset.disjoint_left]; intro t ht1 ht2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  exact (histBin_pairwise_disjoint hle hJ hne).notMem_of_mem_left ht1 ht2

/-- Total histogram bin counts equal the sample size `T` when all returns lie in `[rMin, rMax]`.
-/
theorem sum_histCount_eq {T J : ℕ} {rMin rMax : ℝ} (r : Fin T → ℝ)
    (hr : ∀ t : Fin T, r t ∈ Set.Icc rMin rMax) (hJ : 0 < J) (hle : rMin ≤ rMax) :
    ∑ k : Fin J, histCount rMin rMax J r k = T := by
  classical
  simp_rw [histCount_def]
  rw [← Finset.card_biUnion (histFilter_pairwiseDisjoint r hJ hle),
    histFilter_biUnion_eq_univ r hr hJ hle, Finset.card_univ, Fintype.card_fin]

/-- Relative frequency $p_k = \|r_t \in \mathcal{J}_k\| / T$ in histogram bin `k`. -/
def histProb {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ) (k : Fin J) : ℝ :=
  (histCount rMin rMax J r k : ℝ) / (T : ℝ)

/-- Definitional unfolding of `histProb`. -/
lemma histProb_def {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ) (k : Fin J) :
    histProb rMin rMax J r k = (histCount rMin rMax J r k : ℝ) / (T : ℝ) := by rfl

/-- Histogram probability mass function `PMF (Fin J)` of an observed return series. -/
def histPMF {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ)
    (hr : ∀ t : Fin T, r t ∈ Set.Icc rMin rMax) (hT : 0 < T) (hJ : 0 < J) (hle : rMin ≤ rMax) :
    PMF (Fin J) :=
  PMF.ofFintype (fun k : Fin J ↦ ENNReal.ofReal (histProb rMin rMax J r k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
      rw [histProb_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hsum : ∑ k : Fin J, histProb rMin rMax J r k = 1 := by
      simp_rw [histProb_def, ← Finset.sum_div]
      have hcnt : ∑ k : Fin J, (histCount rMin rMax J r k : ℝ) = (T : ℝ) := by
        exact_mod_cast sum_histCount_eq r hr hJ hle
      rw [hcnt, div_self (Nat.cast_ne_zero.mpr hT.ne')]
    rw [hsum, ENNReal.ofReal_one])

/-- Conditional bin average return $x_k$ in histogram bin `k`, returning `0` on empty bins. -/
def histPayoff {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ) (k : Fin J) : ℝ :=
  let : DecidablePred (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k) := Classical.decPred _
  if histCount rMin rMax J r k = 0 then 0
  else (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k), r t) /
    (histCount rMin rMax J r k : ℝ)

/-- Definitional unfolding of `histPayoff`. -/
lemma histPayoff_def {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ) (k : Fin J) :
    histPayoff rMin rMax J r k =
      let : DecidablePred (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k) := Classical.decPred _
      if histCount rMin rMax J r k = 0 then 0
      else (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k), r t) /
        (histCount rMin rMax J r k : ℝ) := by rfl

/-- Empirical `RiskyAction` constructed from the histogram discretization of a return series. -/
@[expose] def empiricalStockAction {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ)
    (hr : ∀ t : Fin T, r t ∈ Set.Icc rMin rMax) (hT : 0 < T) (hJ : 0 < J)
    (hle : rMin ≤ rMax) : RiskyAction where
  numStates := J
  numStates_pos := hJ
  payoff := histPayoff rMin rMax J r
  dist := histPMF rMin rMax J r hr hT hJ hle

/-- Expected payoff of `empiricalStockAction` equals the sample mean `sampleMean r`. -/
theorem empiricalStockAction_expectedPayoff {T : ℕ} (rMin rMax : ℝ) (J : ℕ) (r : Fin T → ℝ)
    (hr : ∀ t : Fin T, r t ∈ Set.Icc rMin rMax) (hT : 0 < T) (hJ : 0 < J)
    (hle : rMin ≤ rMax) :
    (empiricalStockAction rMin rMax J r hr hT hJ hle).expectedPayoff = sampleMean r := by
  classical
  have hExp : (empiricalStockAction rMin rMax J r hr hT hJ hle).expectedPayoff =
      ∑ k : Fin J, (histPMF rMin rMax J r hr hT hJ hle k).toReal *
        histPayoff rMin rMax J r k := by
    rw [RiskyAction.expectedPayoff_def]; rfl
  have hterm : ∀ k : Fin J,
      (histPMF rMin rMax J r hr hT hJ hle k).toReal * histPayoff rMin rMax J r k =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ r t ∈ histBin rMin rMax J k), r t) / T := by
    intro k
    have hpmf : (histPMF rMin rMax J r hr hT hJ hle k).toReal = histProb rMin rMax J r k := by
      rw [histPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
      rw [histProb_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [hpmf, histProb_def, histPayoff_def]; dsimp only
    by_cases h0 : histCount rMin rMax J r k = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, h0, Nat.cast_zero, zero_div, zero_mul]
      rw [histCount_def] at h0; dsimp only at h0; rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.sum_empty, zero_div]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      have hcnt : (histCount rMin rMax J r k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp
  rw [hExp, sampleMean_of_pos hT]
  simp_rw [hterm, ← Finset.sum_div]
  rw [← Finset.sum_biUnion (histFilter_pairwiseDisjoint r hJ hle),
    histFilter_biUnion_eq_univ r hr hJ hle]

end EmpiricalReturnsAndHistogram

section KahnemanTverskyUtility

/-- Kahneman–Tversky S-shaped utility: $\log(1 + x)$ for $x \ge 0$ and $-\log(1 - x)$ for
$x < 0$. -/
def sShapedUtility (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.log (1 + x) else -Real.log (1 - x)

/-- Definitional unfolding of `sShapedUtility`. -/
lemma sShapedUtility_def (x : ℝ) :
    sShapedUtility x = if 0 ≤ x then Real.log (1 + x) else -Real.log (1 - x) := by rfl

/-- Evaluation of `sShapedUtility` for nonnegative arguments. -/
lemma sShapedUtility_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    sShapedUtility x = Real.log (1 + x) := by
  rw [sShapedUtility_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `sShapedUtility` for negative arguments. -/
lemma sShapedUtility_of_neg {x : ℝ} (hx : x < 0) :
    sShapedUtility x = -Real.log (1 - x) := by
  rw [sShapedUtility_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)]

/-- Evaluation of `sShapedUtility` for nonpositive arguments. -/
lemma sShapedUtility_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    sShapedUtility x = -Real.log (1 - x) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [sShapedUtility_of_nonneg]
  · exact sShapedUtility_of_neg hlt

/-- `sShapedUtility` vanishes at `0`. -/
@[simp, grind =]
theorem sShapedUtility_zero : sShapedUtility 0 = 0 := by
  simp [sShapedUtility_of_nonneg]

/-- `sShapedUtility` is an odd function: $u(-x) = -u(x)$. -/
@[simp, grind =]
theorem sShapedUtility_neg (x : ℝ) : sShapedUtility (-x) = -sShapedUtility x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sShapedUtility_of_neg hx, sShapedUtility_of_nonneg (by linarith), neg_neg]; ring_nf
  · simp
  · rw [sShapedUtility_of_nonneg hx.le, sShapedUtility_of_neg (by linarith)]; ring_nf

/-- `sShapedUtility x` is nonnegative iff `x` is nonnegative. -/
@[simp, grind =]
theorem sShapedUtility_nonneg_iff (x : ℝ) : 0 ≤ sShapedUtility x ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    rw [sShapedUtility_of_neg hlt] at h
    have hlog := Real.log_pos (by linarith : 1 < 1 - x)
    linarith
  · intro hx; rw [sShapedUtility_of_nonneg hx]; exact Real.log_nonneg (by linarith)

/-- `sShapedUtility` is strictly increasing on $\mathbb{R}$. -/
theorem sShapedUtility_strictMono : StrictMono sShapedUtility := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [sShapedUtility_of_nonneg hx, sShapedUtility_of_nonneg hy]
    exact Real.log_lt_log (by linarith) (by linarith)
  · linarith
  · rw [sShapedUtility_of_neg hx, sShapedUtility_of_nonneg hy]
    have h1 := Real.log_pos (by linarith : 1 < 1 - x)
    have h2 := Real.log_nonneg (by linarith : 1 ≤ 1 + y)
    linarith
  · rw [sShapedUtility_of_neg hx, sShapedUtility_of_neg hy]
    exact neg_lt_neg (Real.log_lt_log (by linarith) (by linarith))

/-- `sShapedUtility` is continuous on $\mathbb{R}$. -/
theorem sShapedUtility_continuous : Continuous sShapedUtility := by
  have hge : ContinuousOn sShapedUtility (Set.Ici 0) :=
    (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
      fun x (hx : 0 ≤ x) ↦ by change 1 + x ≠ 0; linarith).congr
      fun _ hx ↦ sShapedUtility_of_nonneg hx
  have hle : ContinuousOn sShapedUtility (Set.Iic 0) :=
    (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
      fun x (hx : x ≤ 0) ↦ by change 1 - x ≠ 0; linarith).neg.congr
      fun _ hx ↦ sShapedUtility_of_nonpos hx
  have huniv : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by ext x; simp
  rw [← continuousOn_univ, ← huniv]
  exact hge.union_of_isClosed hle isClosed_Ici isClosed_Iic

/-- `sShapedUtility` is concave on the gain domain $[0, \infty)$. -/
theorem sShapedUtility_concaveOn : ConcaveOn ℝ (Set.Ici 0) sShapedUtility := by
  have htr : ConcaveOn ℝ ((fun z : ℝ ↦ 1 + z) ⁻¹' Set.Ioi 0) (Real.log ∘ fun z : ℝ ↦ 1 + z) :=
    strictConcaveOn_log_Ioi.concaveOn.translate_right 1
  have hsub : Set.Ici (0 : ℝ) ⊆ (fun z : ℝ ↦ 1 + z) ⁻¹' Set.Ioi 0 :=
    fun z (hz : 0 ≤ z) ↦ by change 0 < 1 + z; linarith
  exact (htr.subset hsub (convex_Ici 0)).congr fun _ hx ↦ (sShapedUtility_of_nonneg hx).symm

/-- `sShapedUtility` is convex on the loss domain $(-\infty, 0]$. -/
theorem sShapedUtility_convexOn : ConvexOn ℝ (Set.Iic 0) sShapedUtility := by
  refine ⟨convex_Iic 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcon := sShapedUtility_concaveOn.2 (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) ha hb hab
  have hcomb : a • (-x) + b • (-y) = -(a • x + b • y) := by simp only [smul_eq_mul]; ring
  rw [hcomb, sShapedUtility_neg, sShapedUtility_neg, sShapedUtility_neg] at hcon
  simp only [smul_eq_mul] at hcon ⊢; linarith

/-- Instantiation of NEU-FE and NEU-FEV risk bounds and optimal stock selection on a finite
nonempty family of empirical histogram stock actions under `sShapedUtility`. -/
theorem empiricalStock_neuFERisk_and_neuFEVRisk_bounds
    {l T J : ℕ} (hl : 0 < l) (hT : 0 < T) (hJ : 0 < J)
    {rMin rMax : ℝ} (hle : rMin ≤ rMax)
    (r : Fin l → Fin T → ℝ) (hr : ∀ i : Fin l, ∀ t : Fin T, r i t ∈ Set.Icc rMin rMax)
    {q lam : ℝ} (hq : 0 ≤ q) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let _ : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    let 𝒜 : Fin l → RiskyAction := fun i ↦ empiricalStockAction rMin rMax J (r i) (hr i) hT hJ hle
    (∀ i : Fin l, -(1 - lam) ≤ neuFERisk 𝒜 sShapedUtility q lam i ∧
        neuFERisk 𝒜 sShapedUtility q lam i ≤ 1) ∧
    (∀ i : Fin l, -(1 - lam) ≤ neuFEVRisk 𝒜 sShapedUtility q lam i ∧
        neuFEVRisk 𝒜 sShapedUtility q lam i ≤ 1) ∧
    (∃ i₀ : Fin l, ∀ i : Fin l,
      neuFERisk 𝒜 sShapedUtility q lam i₀ ≤ neuFERisk 𝒜 sShapedUtility q lam i) ∧
    (∃ i₁ : Fin l, ∀ i : Fin l,
      neuFEVRisk 𝒜 sShapedUtility q lam i₁ ≤ neuFEVRisk 𝒜 sShapedUtility q lam i) := by
  let : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  dsimp only
  exact ⟨fun i ↦ neuFERisk_bounds _ sShapedUtility hq hlam0 hlam1 i,
    fun i ↦ neuFEVRisk_bounds _ sShapedUtility hq hlam0 hlam1 i,
    exists_optimal_neuFERisk _ sShapedUtility q lam,
    exists_optimal_neuFEVRisk _ sShapedUtility q lam⟩

end KahnemanTverskyUtility

end Papers.arxiv_2601_19715
