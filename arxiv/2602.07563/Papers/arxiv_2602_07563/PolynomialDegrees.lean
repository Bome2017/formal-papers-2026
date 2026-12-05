module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2602_07563.ExampleThree
public import Papers.arxiv_2602_07563.IndependenceRecursion
public import Papers.arxiv_2602_07563.Marcinkiewicz

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Analytic Continuation of $F_{k,m,n}$, Polynomial Degrees, and Probabilistic Cumulants

This module bridges the probabilistic minimum-matching moment generating function `complexMGF` /
`ProbabilityTheory.mgf` and cumulants `ProbabilityTheory.cumulant` to the algebraic rational
function `mgfRat` across its full convergence half-plane $\mathrm{Re}(z) < mn / k$, establishes
Proposition 9 on the exact degrees of $P(t)$ and $Q(t)$, and
identifies the probability law and cumulants of $C_{3,3,3}$ with `density333` for Johan Wästlund,
*Moment generating functions in combinatorial optimization: Bipartite matching*
(`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.integrableExpSet_matchingCostRV_eq_Iio`,
  `Papers.arxiv_2602_07563.zero_mem_interior_integrableExpSet_matchingCostRV`: exact exponential
  integrability domain $(-\infty, mn / k)$ for $1 \le k \le \min(m, n)$.
* `Papers.arxiv_2602_07563.complexMGF_eq_evalRatFunc_mgfRat`,
  `Papers.arxiv_2602_07563.mgf_matchingCostRV_eq_evalRatFunc`,
  `Papers.arxiv_2602_07563.mgf_matchingCostRV_eq_div`: identity $F_{k,m,n}(z) = P(z) / Q(z)$ on
  $\mathrm{Re}(z) < mn / k$ via holomorphic continuation.
* `Papers.arxiv_2602_07563.natDegree_unreducedNumPoly`,
  `Papers.arxiv_2602_07563.prop_polynomialDegrees`: Proposition 9,
  proving $\deg P = \binom{k}{2}$ and $\deg Q = \binom{k+1}{2}$.
* `Papers.arxiv_2602_07563.cumulant_one_matchingCostRV_eq_ratFirstCumulant`,
  `Papers.arxiv_2602_07563.integral_matchingCostRV_eq_coppersmithSorkin`,
  `Papers.arxiv_2602_07563.integral_matchingCostRV_diag_eq_parisi`,
  `Papers.arxiv_2602_07563.cumulant_two_matchingCostRV_eq_ratSecondCumulant`,
  `Papers.arxiv_2602_07563.variance_matchingCostRV_eq_ratSecondCumulant`,
  `Papers.arxiv_2602_07563.cumulant_three_matchingCostRV_eq_ratThirdCumulant`: probabilistic
  mean, variance, and cumulant formulas.
* `Papers.arxiv_2602_07563.map_matchingCostRV_three_eq_withDensity`,
  `Papers.arxiv_2602_07563.cumulant_matchingCostRV_three_eq`: pushforward law of $C_{3,3,3}$
  equals `volume.withDensity (fun x ↦ ENNReal.ofReal (density333 x))` and exact cumulant formulas.

## Source correspondence

* Section 1.1 (`\eqref{parisi}`), Section 2.1 (`\eqref{finally}`--`\eqref{log}`), Section 2.2
  (`\eqref{CoppersmithSorkin}`), and Section 4.1 (`Proposition \ref{P:polynomialDegrees}`).

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Polynomial Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Metric Set

namespace Papers.arxiv_2602_07563

/-! ### 1. Holomorphic Continuation and Exact Exponential-Integrability Domain -/

/-- At $k = 0$, the unreduced numerator polynomial `unreducedNumPoly 0 m n` is `1`. -/
@[simp]
theorem unreducedNumPoly_zero (m n : ℕ) : unreducedNumPoly 0 m n = 1 := by
  have h := mgfRat_eq_div_defaultDenPoly (k := 0) (Nat.zero_le m) (Nat.zero_le n)
  have hd : defaultDenPoly 0 m n = 1 := by simp [defaultDenPoly_def]
  rw [mgfRat_def, ghostRat_zero, hd, map_one, div_one] at h
  exact IsFractionRing.injective ℂ[X] (RatFunc ℂ) (by simpa using h.symm)

/-- At $k = 0$, the default denominator polynomial `defaultDenPoly 0 m n` is `1`. -/
@[simp]
theorem defaultDenPoly_zero (m n : ℕ) : defaultDenPoly 0 m n = 1 := by
  simp [defaultDenPoly_def]

/-- At $k = 0$, every real parameter $t$ belongs to `integrableExpSet (matchingCostRV 0 m n)`. -/
@[simp]
theorem integrableExpSet_matchingCostRV_zero (m n : ℕ) :
    integrableExpSet (matchingCostRV 0 m n) (edgeCostMeasure m n) = Set.univ := by
  ext t
  simp [integrableExpSet]

/-- Diagonal-sum comparison shows $(-\infty, 1) \subseteq \mathcal{D}_{C_{k,m,n}}$ whenever
$k \le m$ and $k \le n$. -/
theorem Iio_one_subset_integrableExpSet_matchingCostRV {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    Set.Iio (1 : ℝ) ⊆ integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n) := by
  intro t ht
  rw [Set.mem_Iio] at ht
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  rcases le_or_gt t 0 with ht0 | ht0
  · exact integrable_exp_matchingCostRV_of_nonpos ht0
  · have := isProbabilityMeasure_expMeasure one_pos
    let emb : Fin k ↪ Fin m × Fin n :=
      ⟨fun i ↦ (Fin.castLE hkm i, Fin.castLE hkn i),
        fun _ _ h ↦ Fin.castLE_injective hkm (congrArg Prod.fst h)⟩
    let s : Finset (Fin m × Fin n) := Finset.univ.map emb
    let D : (Fin m × Fin n → ℝ) → ℝ := ∑ e ∈ s, fun ω ↦ ω e
    have hindep : iIndepFun (fun (e : Fin m × Fin n) (ω : Fin m × Fin n → ℝ) ↦ ω e)
        (edgeCostMeasure m n) := by
      rw [edgeCostMeasure_def]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    have hint_coord : ∀ e ∈ s,
        Integrable (fun ω : Fin m × Fin n → ℝ ↦ Real.exp (t * ω e)) (edgeCostMeasure m n) := by
      intro e _
      have hmp : MeasurePreserving (fun ω : Fin m × Fin n → ℝ ↦ ω e) (edgeCostMeasure m n)
          (expMeasure 1) := by
        rw [edgeCostMeasure_def]
        exact measurePreserving_eval _ e
      have hexp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure 1) :=
        (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr ht
      rw [← hmp.map_eq] at hexp
      exact (integrable_map_measure
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable
        (measurable_pi_apply e).aemeasurable).mp hexp
    have hint_D : Integrable (fun ω ↦ Real.exp (t * D ω)) (edgeCostMeasure m n) := by
      simpa only [D, Finset.sum_apply] using
        hindep.integrable_exp_mul_sum_of_aemeasurable
          (fun e _ ↦ (measurable_pi_apply e).aemeasurable) hint_coord
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * matchingCostRV k m n ω))
        (edgeCostMeasure m n) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_matchingCostRV k m n))).aestronglyMeasurable
    refine hint_D.mono' hmeas ((ae_nonneg_matchingCostRV k m n).mono fun ω _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hdiag : matchingCostRV k m n ω ≤ D ω := by
      rw [matchingCostRV_def]
      refine (minBipartiteMatchingCost_le_diag_sum hkm hkn ω).trans_eq ?_
      rw [show D ω = ∑ e ∈ s, ω e by simp [D, Finset.sum_apply], Finset.sum_map]
      rfl
    exact mul_le_mul_of_nonneg_left hdiag ht0.le

/-- Whenever $k \le m$ and $k \le n$, the origin lies in the interior of
`integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n)`. -/
theorem zero_mem_interior_integrableExpSet_matchingCostRV {k m n : ℕ} (hkm : k ≤ m)
    (hkn : k ≤ n) :
    (0 : ℝ) ∈ interior (integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n)) :=
  interior_maximal (Iio_one_subset_integrableExpSet_matchingCostRV hkm hkn) isOpen_Iio zero_lt_one

private theorem differentiableOn_complexMGF_of_integrable_lt {k m n : ℕ} {R : ℝ}
    (hint : ∀ t : ℝ, t < R → t ∈ integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n)) :
    DifferentiableOn ℂ (complexMGF k m n) {z : ℂ | z.re < R} := by
  intro z₀ hz₀
  rw [Set.mem_ofPred_eq] at hz₀
  set σ : ℝ := (z₀.re + R) / 2
  set τ : ℝ := (σ + R) / 2
  set δ : ℝ := τ - σ
  set ε : ℝ := (σ - z₀.re) / 2
  have hε_pos : 0 < ε := by dsimp [ε, σ]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ, τ, σ]; linarith
  have hτ_lt : τ < R := by dsimp [τ, σ]; linarith
  let X := matchingCostRV k m n
  let μ := edgeCostMeasure m n
  have hX_meas : Measurable X := measurable_matchingCostRV k m n
  have hbound_int : Integrable (fun ω ↦ δ⁻¹ * Real.exp (τ * X ω)) μ :=
    (hint τ hτ_lt).const_mul δ⁻¹
  have hF_int : Integrable (fun ω ↦ Complex.exp (z₀ * (X ω : ℂ))) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Complex.exp (z₀ * (X ω : ℂ))) μ :=
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp hX_meas))).aestronglyMeasurable
    refine (hint z₀.re hz₀).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball z₀ ε)
    (F := fun z ω ↦ Complex.exp (z * (X ω : ℂ)))
    (F' := fun z ω ↦ (X ω : ℂ) * Complex.exp (z * (X ω : ℂ)))
    (bound := fun ω ↦ δ⁻¹ * Real.exp (τ * X ω))
    (ball_mem_nhds z₀ hε_pos)
    (Eventually.of_forall fun z ↦
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp hX_meas))).aestronglyMeasurable)
    hF_int
    (((Complex.measurable_ofReal.comp hX_meas).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp hX_meas)))).aestronglyMeasurable)
    ((ae_nonneg_matchingCostRV k m n).mono fun ω hω z hz ↦ by
      rw [mem_ball_iff_norm] at hz
      have hre_le : z.re ≤ σ := by
        have h1 : z.re - z₀.re ≤ ‖z - z₀‖ := by
          rw [← Complex.sub_re]
          exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
        dsimp [ε, σ] at hz ⊢
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω, Complex.norm_exp, mul_comm z,
        Complex.re_ofReal_mul]
      have hx_le : X ω ≤ δ⁻¹ * Real.exp (δ * X ω) := by
        have hlin : δ * X ω ≤ Real.exp (δ * X ω) :=
          (by linarith : δ * X ω ≤ δ * X ω + 1).trans (Real.add_one_le_exp (δ * X ω))
        exact (le_inv_mul_iff₀ hδ_pos).mpr hlin
      calc X ω * Real.exp (X ω * z.re)
          ≤ (δ⁻¹ * Real.exp (δ * X ω)) * Real.exp (σ * X ω) := by
            refine mul_le_mul hx_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              (mul_nonneg (inv_nonneg.mpr hδ_pos.le) (Real.exp_pos _).le)
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hre_le hω
        _ = δ⁻¹ * Real.exp (τ * X ω) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            dsimp [δ]
            ring)
    hbound_int
    (ae_of_all _ fun ω z _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id z).mul_const (X ω : ℂ)).cexp)
  have hfn : complexMGF k m n = fun z ↦ ∫ ω, Complex.exp (z * (X ω : ℂ)) ∂μ :=
    funext fun z ↦ complexMGF_def k m n z
  rw [hfn]
  exact hderiv.2.differentiableAt.differentiableWithinAt

private theorem eval_defaultDenPoly_ne_zero_of_re_lt {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {z : ℂ} (hz : z.re < (m : ℝ) * n / k) :
    (defaultDenPoly k m n).eval z ≠ 0 := fun h0 ↦
  not_le.mpr hz (im_eq_zero_and_le_re_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn h0).2

private theorem complexMGF_eq_div_of_integrable_lt {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ (m : ℝ) * n / k)
    (hint : ∀ t : ℝ, t < R → t ∈ integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n)) :
    ∀ z : ℂ, z.re < R →
      complexMGF k m n z =
        (unreducedNumPoly k m n).eval z / (defaultDenPoly k m n).eval z := by
  set U : Set ℂ := {z : ℂ | z.re < R}
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_lt R).isPreconnected
  have hf_an : AnalyticOnNhd ℂ (complexMGF k m n) U :=
    (differentiableOn_complexMGF_of_integrable_lt hint).analyticOnNhd hU_open
  let G : ℂ → ℂ := fun z ↦ (unreducedNumPoly k m n).eval z / (defaultDenPoly k m n).eval z
  have hG_diff : DifferentiableOn ℂ G U := fun z hz ↦
    (((unreducedNumPoly k m n).differentiable z).div
      ((defaultDenPoly k m n).differentiable z)
      (eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn (lt_of_lt_of_le hz hR_le))
    ).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hz₀_mem : (-1 : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.neg_re, Complex.one_re]
    linarith
  have hev : complexMGF k m n =ᶠ[𝓝 (-1 : ℂ)] G := by
    have hneg : {z : ℂ | z.re < 0} ∈ 𝓝 (-1 : ℂ) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
    filter_upwards [hneg] with z hz
    change z.re < 0 at hz
    have hQ : (defaultDenPoly k m n).eval z ≠ 0 :=
      eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn (lt_of_lt_of_le hz (hR_pos.le.trans hR_le))
    rw [complexMGF_eq_evalRatFunc_mgfRat_of_re_nonpos hkm hkn hz.le,
      mgfRat_eq_div_defaultDenPoly hkm hkn, evalRatFunc_algebraMap_div hQ]
  intro z hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn hz₀_mem hev hz

private theorem one_le_mul_div_of_le {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    (1 : ℝ) ≤ (m : ℝ) * n / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hk_pos, one_mul]
  have hmn : k ≤ m * n := le_trans hkm (Nat.le_mul_of_pos_right m (by omega))
  exact_mod_cast hmn

/-- For all $k \le m$, $k \le n$, and $t < 1$, `(mgf (matchingCostRV k m n) ... t : ℂ)` equals
`(unreducedNumPoly k m n).eval (t : ℂ) / (defaultDenPoly k m n).eval (t : ℂ)`. -/
theorem mgf_matchingCostRV_eq_div_of_lt_one {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {t : ℝ} (ht : t < 1) :
    (mgf (matchingCostRV k m n) (edgeCostMeasure m n) t : ℂ) =
      (unreducedNumPoly k m n).eval (t : ℂ) / (defaultDenPoly k m n).eval (t : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [mgf]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [← complexMGF_ofReal]
    exact complexMGF_eq_div_of_integrable_lt hk1 hkm hkn zero_lt_one
      (one_le_mul_div_of_le hk1 hkm hkn)
      (fun s hs ↦ Iio_one_subset_integrableExpSet_matchingCostRV hkm hkn hs)
      (t : ℂ) (by simpa using ht)

/-- Filter-eventual form of `mgf_matchingCostRV_eq_div_of_lt_one` near `0 : ℝ`. -/
theorem eventually_mgf_matchingCostRV_eq_div {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    (fun t : ℝ ↦ (mgf (matchingCostRV k m n) (edgeCostMeasure m n) t : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦
        (unreducedNumPoly k m n).eval (t : ℂ) / (defaultDenPoly k m n).eval (t : ℂ) := by
  filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with t ht
  exact mgf_matchingCostRV_eq_div_of_lt_one hkm hkn ht

private theorem iteratedDeriv_comp_ofReal_on_open {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) :
    ∀ (p : ℕ) {t : ℝ}, (t : ℂ) ∈ U →
      iteratedDeriv p (fun s : ℝ ↦ G (s : ℂ)) t = iteratedDeriv p G (t : ℂ)
  | 0, _, _ => by simp
  | p + 1, t, ht => by
    have hG_an : AnalyticOnNhd ℂ G U := hG.analyticOnNhd hU
    have hev : iteratedDeriv p (fun s : ℝ ↦ G (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ iteratedDeriv p G (s : ℂ) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds ht)]
        with s hs using iteratedDeriv_comp_ofReal_on_open hU hG p hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
    have hdiff_p : DifferentiableAt ℂ (iteratedDeriv p G) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hG_an.iterated_deriv p (t : ℂ) ht).differentiableAt
    exact hdiff_p.hasDerivAt.comp_ofReal.deriv

private theorem iteratedDeriv_ofReal_mgf (f : ℝ → ℝ) (p : ℕ) (t : ℝ) :
    iteratedDeriv p (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv p f t : ℝ) : ℂ) := by
  induction p generalizing t with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv p (fun s : ℝ ↦ (f s : ℂ)) =
        fun s : ℝ ↦ ((iteratedDeriv p f s : ℝ) : ℂ) from funext ih]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv p f) t
    · exact hd.hasDerivAt.ofReal_comp.deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ ((iteratedDeriv p f s : ℝ) : ℂ)) t :=
        fun h ↦ hd (Complex.reCLM.differentiableAt.comp t h)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]
      simp

/-- **Exact exponential-integrability domain**: for $1 \le k \le \min(m, n)$,
$\mathbb{E}[e^{t C_{k,m,n}}] < \infty$ if and only if $t < mn / k$. -/
theorem integrableExpSet_matchingCostRV_eq_Iio {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) :
    integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n) =
      Set.Iio ((m : ℝ) * n / k) := by
  let X := matchingCostRV k m n
  let μ := edgeCostMeasure m n
  set R : ℝ := (m : ℝ) * n / k
  have hR_ge1 : 1 ≤ R := one_le_mul_div_of_le hk1 hkm hkn
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
    zero_mem_interior_integrableExpSet_matchingCostRV hkm hkn
  let G : ℂ → ℂ := fun z ↦ (unreducedNumPoly k m n).eval z / (defaultDenPoly k m n).eval z
  set U : Set ℂ := {z : ℂ | z.re < R}
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hG_diff_U : DifferentiableOn ℂ G U := fun z hz ↦
    (((unreducedNumPoly k m n).differentiable z).div
      ((defaultDenPoly k m n).differentiable z)
      (eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn hz)).differentiableWithinAt
  have hG_ball : DifferentiableOn ℂ G (ball 0 R) :=
    hG_diff_U.mono fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz
      exact (Complex.re_le_norm z).trans_lt hz
  have hderiv_G : ∀ p : ℕ, iteratedDeriv p G 0 = (moment X p μ : ℂ) := fun p ↦ by
    have h0U : ((0 : ℝ) : ℂ) ∈ U := by simpa [U] using hR_pos
    have h1 := (iteratedDeriv_comp_ofReal_on_open hU_open hG_diff_U p h0U).symm
    rw [Complex.ofReal_zero] at h1
    have hev : (fun s : ℝ ↦ G (s : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ (mgf X μ s : ℂ) :=
      (eventually_mgf_matchingCostRV_eq_div hkm hkn).symm
    rw [h1, hev.iteratedDeriv_eq p, iteratedDeriv_ofReal_mgf,
      iteratedDeriv_mgf_zero_eq_moment h0_int p]
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iio]
  constructor
  · intro ht
    by_contra hge
    push Not at hge
    apply not_integrable_exp_main_pole hk1 hkm hkn
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (R * X ω)) μ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_matchingCostRV k m n))).aestronglyMeasurable
    refine ht.mono' hmeas ((ae_nonneg_matchingCostRV k m n).mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hge hω
  · intro ht
    rcases le_or_gt t 0 with ht0 | ht0
    · exact integrable_exp_matchingCostRV_of_nonpos ht0
    · have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact ht
      have hsum_c := Complex.hasSum_taylorSeries_on_ball hG_ball ht_ball
      have hsum_r : HasSum (fun p : ℕ ↦ t ^ p * moment X p μ / (p.factorial : ℝ))
          (G (t : ℂ)).re := by
        have hre := Complex.reCLM.hasSum hsum_c
        refine hre.congr_fun fun p ↦ ?_
        simp only [sub_zero, hderiv_G p, smul_eq_mul, Complex.reCLM_apply]
        have hcast : ((p.factorial : ℂ)⁻¹ * ((t : ℂ) ^ p * (moment X p μ : ℂ))) =
            ((t ^ p * moment X p μ / (p.factorial : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast, Complex.ofReal_re]
      have hmom_nn : ∀ p : ℕ, 0 ≤ moment X p μ := fun p ↦ by
        rw [moment_def]
        exact integral_nonneg_of_ae
          ((ae_nonneg_matchingCostRV k m n).mono fun ω hω ↦ pow_nonneg hω p)
      have hterm_nn : ∀ p : ℕ, 0 ≤ t ^ p * moment X p μ / (p.factorial : ℝ) := fun p ↦
        div_nonneg (mul_nonneg (pow_nonneg ht0.le p) (hmom_nn p)) (Nat.cast_nonneg _)
      have hlint_term : ∀ p : ℕ,
          (∫⁻ ω, ENNReal.ofReal ((t * X ω) ^ p / (p.factorial : ℝ)) ∂μ) =
            ENNReal.ofReal (t ^ p * moment X p μ / (p.factorial : ℝ)) := fun p ↦ by
        have hint_p : Integrable (fun ω ↦ (t * X ω) ^ p / (p.factorial : ℝ)) μ := by
          have h := ((integrable_pow_of_zero_mem_interior_integrableExpSet h0_int p).const_mul
            (t ^ p)).div_const (p.factorial : ℝ)
          exact h.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [mul_pow])
        rw [← ofReal_integral_eq_lintegral_ofReal hint_p
          ((ae_nonneg_matchingCostRV k m n).mono fun ω hω ↦
            div_nonneg (pow_nonneg (mul_nonneg ht0.le hω) p) (Nat.cast_nonneg _))]
        congr 1
        have hfn : (fun ω ↦ (t * X ω) ^ p / (p.factorial : ℝ)) =
            fun ω ↦ (t ^ p / (p.factorial : ℝ)) * X ω ^ p := by
          ext ω; rw [mul_pow]; ring
        rw [hfn, integral_const_mul, moment_def]
        simp only [Pi.pow_apply]
        ring
      have hae_tsum : (fun ω ↦ ENNReal.ofReal (Real.exp (t * X ω))) =ᵐ[μ]
          fun ω ↦ ∑' p : ℕ, ENNReal.ofReal ((t * X ω) ^ p / (p.factorial : ℝ)) := by
        refine (ae_nonneg_matchingCostRV k m n).mono fun ω hω ↦ ?_
        have hexp_eq : Real.exp (t * X ω) = ∑' p : ℕ, (t * X ω) ^ p / (p.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        dsimp only
        rw [hexp_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun p ↦ div_nonneg (pow_nonneg (mul_nonneg ht0.le hω) p) (Nat.cast_nonneg _))
          (Real.summable_pow_div_factorial (t * X ω))]
      have hmeas_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (t * X ω)) μ :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_matchingCostRV k m n))).aestronglyMeasurable
      refine ⟨hmeas_exp, ?_⟩
      have hmeas_term : ∀ p : ℕ,
          AEMeasurable (fun ω ↦ ENNReal.ofReal ((t * X ω) ^ p / (p.factorial : ℝ))) μ := fun p ↦
        (ENNReal.measurable_ofReal.comp
          (((measurable_const.mul (measurable_matchingCostRV k m n)).pow_const p).div_const
            (p.factorial : ℝ))).aemeasurable
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (Real.exp_pos _).le),
        lintegral_congr_ae hae_tsum, lintegral_tsum hmeas_term]
      simp_rw [hlint_term]
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_r.summable, hsum_r.tsum_eq]
      exact ENNReal.ofReal_lt_top

/-- **Full complex MGF identity**: for $1 \le k \le \min(m, n)$ and every $z \in \mathbb{C}$ in
the open convergence half-plane $\mathrm{Re}(z) < mn / k$, `complexMGF k m n z` equals both
`(unreducedNumPoly k m n).eval z / (defaultDenPoly k m n).eval z` and
`evalRatFunc (mgfRat k m n) z`. -/
theorem complexMGF_eq_evalRatFunc_mgfRat {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : z.re < (m : ℝ) * n / k) :
    complexMGF k m n z = evalRatFunc (mgfRat k m n) z := by
  have hR_pos : 0 < (m : ℝ) * n / k := lt_of_lt_of_le zero_lt_one (one_le_mul_div_of_le hk1 hkm hkn)
  have hint : ∀ t : ℝ, t < (m : ℝ) * n / k →
      t ∈ integrableExpSet (matchingCostRV k m n) (edgeCostMeasure m n) := by
    rw [integrableExpSet_matchingCostRV_eq_Iio hk1 hkm hkn]
    exact fun _ ht ↦ ht
  have hQ : (defaultDenPoly k m n).eval z ≠ 0 :=
    eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn hz
  rw [complexMGF_eq_div_of_integrable_lt hk1 hkm hkn hR_pos le_rfl hint z hz,
    mgfRat_eq_div_defaultDenPoly hkm hkn, evalRatFunc_algebraMap_div hQ]

/-- Real MGF rational fraction representation across the entire convergence interval
$t < mn / k$ ($1 \le k \le \min(m, n)$). -/
theorem mgf_matchingCostRV_eq_div {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {t : ℝ} (ht : t < (m : ℝ) * n / k) :
    (mgf (matchingCostRV k m n) (edgeCostMeasure m n) t : ℂ) =
      (unreducedNumPoly k m n).eval (t : ℂ) / (defaultDenPoly k m n).eval (t : ℂ) := by
  have hQ : (defaultDenPoly k m n).eval (t : ℂ) ≠ 0 :=
    eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn (by simpa using ht)
  rw [← complexMGF_ofReal,
    complexMGF_eq_evalRatFunc_mgfRat hk1 hkm hkn (by simpa using ht),
    mgfRat_eq_div_defaultDenPoly hkm hkn, evalRatFunc_algebraMap_div hQ]

/-- Real MGF identity `mgf (matchingCostRV k m n) ... t = (evalRatFunc (mgfRat k m n) t).re`
for all $1 \le k \le \min(m, n)$ and $t < mn / k$. -/
theorem mgf_matchingCostRV_eq_evalRatFunc {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {t : ℝ} (ht : t < (m : ℝ) * n / k) :
    mgf (matchingCostRV k m n) (edgeCostMeasure m n) t =
      (evalRatFunc (mgfRat k m n) (t : ℂ)).re := by
  have h := congrArg Complex.re
    ((complexMGF_ofReal k m n t).symm.trans
      (complexMGF_eq_evalRatFunc_mgfRat hk1 hkm hkn (by simpa using ht)))
  simpa using h

/-! ### 2. Proposition 9: Exact Polynomial Degrees -/

/-- `unreducedNumPoly k m n` is nonzero as a polynomial for all $k, m, n$. -/
theorem unreducedNumPoly_ne_zero (k m n : ℕ) : unreducedNumPoly k m n ≠ 0 := fun h ↦ by
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

private theorem tendsto_finset_sum_poly {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_norm_eval_neg_div_pow (R : ℂ[X]) :
    Tendsto (fun s : ℝ ↦ ‖R.eval (-(s : ℂ))‖ / s ^ R.natDegree) atTop
      (𝓝 ‖R.leadingCoeff‖) := by
  set d := R.natDegree
  have hsum : ∀ s : ℝ, 0 < s →
      R.eval (-(s : ℂ)) / (-(s : ℂ)) ^ d =
        ∑ i ∈ Finset.range (d + 1), R.coeff i * ((-(s : ℂ)) ^ i / (-(s : ℂ)) ^ d) := by
    intro s _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htend_c : Tendsto
      (fun s : ℝ ↦ ∑ i ∈ Finset.range (d + 1), R.coeff i * ((-(s : ℂ)) ^ i / (-(s : ℂ)) ^ d))
      atTop (𝓝 (∑ i ∈ Finset.range (d + 1), if i = d then R.coeff d else 0)) := by
    refine tendsto_finset_sum_poly _ fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hEq : i = d
    · subst hEq
      simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
      have hs0 : -(s : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs.ne')
      dsimp only
      rw [div_self (pow_ne_zero d hs0), mul_one]
    · simp only [hEq, ↓reduceIte]
      have hlt : i < d := lt_of_le_of_ne hid hEq
      have hnorm0 : Tendsto (fun s : ℝ ↦ ‖(-(s : ℂ)) ^ i / (-(s : ℂ)) ^ d‖) atTop (𝓝 0) := by
        refine ((tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (Nat.sub_pos_of_lt hlt).ne'))).congr'
          ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [norm_div, norm_pow, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]
        have hpow : s ^ d = s ^ i * s ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le hid]
        rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i hs.ne'), one_div]
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0).const_mul (R.coeff i)
  rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d] at htend_c
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte,
    show R.coeff d = R.leadingCoeff from rfl] at htend_c
  have hnorm := (htend_c.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ (hsum s hs).symm)
    ).norm
  refine hnorm.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
  dsimp only
  rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- **Proposition 9 (`\label{P:polynomialDegrees}`, numerator degree)**: for $k \le \min(m, n)$,
`(unreducedNumPoly k m n).natDegree = k.choose 2`, proved via the $t \to -\infty$ order-statistic
MGF sandwich `(1 - t)^{-k} ≤ F_{k,m,n}(t) ≤ (1 - t / (mn))^{-k}` (`\eqref{6061}`). -/
theorem natDegree_unreducedNumPoly {k m n : ℕ} (hk : k ≤ min m n) :
    (unreducedNumPoly k m n).natDegree = k.choose 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkm : k ≤ m := le_trans hk (min_le_left m n)
  have hkn : k ≤ n := le_trans hk (min_le_right m n)
  let P := unreducedNumPoly k m n
  let Q := defaultDenPoly k m n
  have hP0 : P ≠ 0 := unreducedNumPoly_ne_zero k m n
  have hQ0 : Q ≠ 0 := defaultDenPoly_ne_zero k m n
  have hLP : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  have hLQ : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  have htP := tendsto_norm_eval_neg_div_pow P
  have htQ := tendsto_norm_eval_neg_div_pow Q
  have hratio_lim : Tendsto
      (fun s : ℝ ↦ (‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
        (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree))
      atTop (𝓝 (‖P.leadingCoeff‖ / ‖Q.leadingCoeff‖)) := htP.div htQ hLQ.ne'
  have hsandwich : ∀ s : ℝ, 0 < s →
      (1 + s)⁻¹ ^ k ≤ ‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖ ∧
        ‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖ ≤
          (1 + s / ((m : ℝ) * n))⁻¹ ^ k := by
    intro s hs
    have hmgf_c := mgf_matchingCostRV_eq_div_of_lt_one hkm hkn (t := -s) (by linarith)
    have hmgf_nn : 0 ≤ mgf (matchingCostRV k m n) (edgeCostMeasure m n) (-s) :=
      mgf_nonneg
    have hnorm_eq : ‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖ =
        mgf (matchingCostRV k m n) (edgeCostMeasure m n) (-s) := by
      rw [← norm_div, ← Complex.ofReal_neg, ← hmgf_c, Complex.norm_real,
        Real.norm_of_nonneg hmgf_nn]
    rw [hnorm_eq]
    have hlow := one_sub_inv_pow_le_mgf_matchingCostRV hkm hkn (t := -s) (by linarith)
    have hhigh := mgf_matchingCostRV_le_one_sub_div_inv_pow hk1 hkm hkn (t := -s) (by linarith)
    rw [sub_neg_eq_add] at hlow
    rw [neg_div, sub_neg_eq_add] at hhigh
    exact ⟨hlow, hhigh⟩
  have hsum_deg : P.natDegree + k = Q.natDegree := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hge1 : Q.natDegree + 1 ≤ P.natDegree + k := hgt
      have hmn_pos : (0 : ℝ) < (m : ℝ) * n :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hlim_mn : Tendsto (fun s : ℝ ↦ (s / (1 + s / ((m : ℝ) * n))) ^ k) atTop
          (𝓝 (((m : ℝ) * n) ^ k)) := by
        have hbase : Tendsto (fun s : ℝ ↦ s / (1 + s / ((m : ℝ) * n))) atTop
            (𝓝 ((m : ℝ) * n)) := by
          have h1 : Tendsto (fun s : ℝ ↦ 1 / (s⁻¹ + ((m : ℝ) * n)⁻¹)) atTop
              (𝓝 (1 / (0 + ((m : ℝ) * n)⁻¹))) :=
            tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds)
              (by positivity)
          rw [zero_add, one_div, inv_inv] at h1
          exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
            dsimp only; field_simp [hs.ne', hmn_pos.ne'])
        exact hbase.pow k
      have hle_ev : ∀ᶠ s : ℝ in atTop,
          (‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
            (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree) ≤
              s⁻¹ * (s / (1 + s / ((m : ℝ) * n))) ^ k := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
        have hQ_pos : 0 < ‖Q.eval (-(s : ℂ))‖ := norm_pos_iff.mpr
          (eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn
            (by simp; linarith [one_le_mul_div_of_le hk1 hkm hkn]))
        have hub := (hsandwich s hs0).2
        have hmul1 : s * ((‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
              (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree)) ≤
            s ^ k * (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) := by
          have hpow_le : s ^ (Q.natDegree + 1) ≤ s ^ (P.natDegree + k) :=
            pow_le_pow_right₀ hs1 hge1
          have halg : s * ((‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
                (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree)) =
              (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) *
                (s ^ (Q.natDegree + 1) / s ^ P.natDegree) := by
            rw [pow_succ]
            field_simp [hs0.ne', hQ_pos.ne']
          have halg2 : s ^ k * (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) =
              (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) *
                (s ^ (P.natDegree + k) / s ^ P.natDegree) := by
            rw [pow_add]
            field_simp [hs0.ne']
          rw [halg, halg2]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow_le (pow_nonneg hs0.le _))
            (div_nonneg (norm_nonneg _) hQ_pos.le)
        have hmul2 : s ^ k * (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) ≤
            (s / (1 + s / ((m : ℝ) * n))) ^ k := by
          have hrhs : (s / (1 + s / ((m : ℝ) * n))) ^ k =
              s ^ k * (1 + s / ((m : ℝ) * n))⁻¹ ^ k := by
            rw [div_eq_mul_inv, mul_pow]
          rw [hrhs]
          exact mul_le_mul_of_nonneg_left hub (pow_nonneg hs0.le k)
        exact (le_inv_mul_iff₀ hs0).mpr (hmul1.trans hmul2)
      have hlim_rhs : Tendsto (fun s : ℝ ↦ s⁻¹ * (s / (1 + s / ((m : ℝ) * n))) ^ k)
          atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul hlim_mn
      have hbad := le_of_tendsto_of_tendsto hratio_lim hlim_rhs hle_ev
      linarith [div_pos hLP hLQ]
    · by_contra hlt
      push Not at hlt
      have hle1 : P.natDegree + k + 1 ≤ Q.natDegree := hlt
      have hlim_lhs : Tendsto (fun s : ℝ ↦ (s / (1 + s)) ^ k) atTop (𝓝 1) := by
        have hbase : Tendsto (fun s : ℝ ↦ s / (1 + s)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun s : ℝ ↦ 1 / (s⁻¹ + 1)) atTop (𝓝 (1 / (0 + 1))) :=
            tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds)
              (by norm_num : (0 : ℝ) + 1 ≠ 0)
          rw [zero_add, div_one] at h1
          exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
            dsimp only; field_simp [hs.ne'])
        simpa using hbase.pow k
      have hle_ev : ∀ᶠ s : ℝ in atTop,
          (s / (1 + s)) ^ k ≤
            ((‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
              (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree)) * s⁻¹ := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
        have hQ_pos : 0 < ‖Q.eval (-(s : ℂ))‖ := norm_pos_iff.mpr
          (eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn
            (by simp; linarith [one_le_mul_div_of_le hk1 hkm hkn]))
        have hlb := (hsandwich s hs0).1
        have hstep1 : (s / (1 + s)) ^ k ≤
            s ^ k * (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) := by
          have hlhs : (s / (1 + s)) ^ k = s ^ k * (1 + s)⁻¹ ^ k := by
            rw [div_eq_mul_inv, mul_pow]
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hlb (pow_nonneg hs0.le k)
        refine hstep1.trans ?_
        have hpow_le : s ^ (P.natDegree + k + 1) ≤ s ^ Q.natDegree :=
          pow_le_pow_right₀ hs1 hle1
        have halg1 : s ^ k * (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) =
            (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) *
              (s ^ (P.natDegree + k) / s ^ P.natDegree) := by
          rw [pow_add]
          field_simp [hs0.ne']
        have halg2 : ((‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
              (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree)) * s⁻¹ =
            (‖P.eval (-(s : ℂ))‖ / ‖Q.eval (-(s : ℂ))‖) *
              (s ^ Q.natDegree / (s ^ P.natDegree * s)) := by
          field_simp [hs0.ne', hQ_pos.ne']
        rw [halg1, halg2]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg _) hQ_pos.le)
        rw [div_le_div_iff₀ (pow_pos hs0 _) (mul_pos (pow_pos hs0 _) hs0)]
        calc s ^ (P.natDegree + k) * (s ^ P.natDegree * s)
            = s ^ (P.natDegree + k + 1) * s ^ P.natDegree := by rw [pow_succ]; ring
          _ ≤ s ^ Q.natDegree * s ^ P.natDegree :=
              mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hs0.le _)
      have hlim_rhs : Tendsto (fun s : ℝ ↦
          ((‖P.eval (-(s : ℂ))‖ / s ^ P.natDegree) /
            (‖Q.eval (-(s : ℂ))‖ / s ^ Q.natDegree)) * s⁻¹) atTop (𝓝 0) := by
        simpa using hratio_lim.mul tendsto_inv_atTop_zero
      have hbad := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
      linarith
  have hQ_deg : Q.natDegree = k.choose 2 + k := by
    rw [natDegree_defaultDenPoly hk, Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
  dsimp only [P] at hsum_deg
  omega

/-- `Polynomial.degree` form of `natDegree_unreducedNumPoly`. -/
theorem degree_unreducedNumPoly {k m n : ℕ} (hk : k ≤ min m n) :
    (unreducedNumPoly k m n).degree = (k.choose 2 : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (unreducedNumPoly_ne_zero k m n),
    natDegree_unreducedNumPoly hk]

/-- `Polynomial.degree` form of `natDegree_defaultDenPoly`. -/
theorem degree_defaultDenPoly {k m n : ℕ} (hk : k ≤ min m n) :
    (defaultDenPoly k m n).degree = ((k + 1).choose 2 : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (defaultDenPoly_ne_zero k m n),
    natDegree_defaultDenPoly hk]

/-- **Proposition 9 (`\label{P:polynomialDegrees}`, combined statement)**: for $1 \le k \le
\min(m, n)$, $F_{k,m,n}(z) = P(z) / Q(z)$ for all $\mathrm{Re}(z) < mn / k$, where $P =
\mathrm{unreducedNumPoly}\;k\;m\;n$ has degree $\binom{k}{2}$ and $Q =
\mathrm{defaultDenPoly}\;k\;m\;n$ is given by `\eqref{defaultDenominator}` and has degree
$\binom{k+1}{2}$. -/
theorem prop_polynomialDegrees {k m n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min m n) :
    (unreducedNumPoly k m n).natDegree = k.choose 2 ∧
      (defaultDenPoly k m n).natDegree = (k + 1).choose 2 ∧
      ∀ z : ℂ, z.re < (m : ℝ) * n / k →
        complexMGF k m n z =
          (unreducedNumPoly k m n).eval z / (defaultDenPoly k m n).eval z := by
  have hkm : k ≤ m := le_trans hk (min_le_left m n)
  have hkn : k ≤ n := le_trans hk (min_le_right m n)
  refine ⟨natDegree_unreducedNumPoly hk, natDegree_defaultDenPoly hk, fun z hz ↦ ?_⟩
  have hQ : (defaultDenPoly k m n).eval z ≠ 0 :=
    eval_defaultDenPoly_ne_zero_of_re_lt hk1 hkm hkn hz
  rw [complexMGF_eq_evalRatFunc_mgfRat hk1 hkm hkn hz,
    mgfRat_eq_div_defaultDenPoly hkm hkn, evalRatFunc_algebraMap_div hQ]

/-! ### 3. Probabilistic Cumulants, Coppersmith–Sorkin Mean, and Finite-$n$ Variance -/

private theorem eventually_mgf_eq_re_evalRatFunc {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    mgf (matchingCostRV k m n) (edgeCostMeasure m n) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) (t : ℂ)).re := by
  filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with t ht
  rw [Set.mem_Iio] at ht
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [mgf, mgfRat_def]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    exact mgf_matchingCostRV_eq_evalRatFunc hk1 hkm hkn
      (lt_of_lt_of_le ht (one_le_mul_div_of_le hk1 hkm hkn))

/-- For $k \le m$ and $k \le n$, the probabilistic first cumulant
`cumulant (matchingCostRV k m n) 1 (edgeCostMeasure m n)` equals `ratFirstCumulant k m n`. -/
theorem cumulant_one_matchingCostRV_eq_ratFirstCumulant {k m n : ℕ} (hkm : k ≤ m)
    (hkn : k ≤ n) :
    cumulant (matchingCostRV k m n) 1 (edgeCostMeasure m n) = ratFirstCumulant k m n := by
  have h0 := zero_mem_interior_integrableExpSet_matchingCostRV hkm hkn
  have hev := eventually_mgf_eq_re_evalRatFunc hkm hkn
  rw [cumulant_one_eq_moment h0, ← iteratedDeriv_mgf_zero_eq_moment h0 1, iteratedDeriv_one,
    hev.deriv_eq, ← ratFirstCumulant_def]

/-- **Coppersmith–Sorkin expectation formula (`\eqref{CoppersmithSorkin}`)**: for $k \le m$ and
$k \le n$,
$$\mathbb{E}[C_{k,m,n}] = \sum_{\substack{0 \le i, j < k \\ i + j < k}} \frac{1}{(m - i)(n - j)}.$$
-/
theorem integral_matchingCostRV_eq_coppersmithSorkin {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    (∫ ω, matchingCostRV k m n ω ∂edgeCostMeasure m n) =
      ∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
        (1 : ℝ) / (((m - p.1 : ℕ) : ℝ) * ((n - p.2 : ℕ) : ℝ)) := by
  have h0 := zero_mem_interior_integrableExpSet_matchingCostRV hkm hkn
  rw [← cumulant_one_eq_integral h0, cumulant_one_matchingCostRV_eq_ratFirstCumulant hkm hkn,
    ratFirstCumulant_eq hkm hkn]

/-- **Parisi / Linusson–Wästlund / Nair–Prabhakar–Sharma formula (`\eqref{parisi}`)**: on $K_{n,n}$,
$$\mathbb{E}[C_{n,n,n}] = \sum_{i=1}^n \frac{1}{i^2}.$$ -/
theorem integral_matchingCostRV_diag_eq_parisi (n : ℕ) :
    (∫ ω, matchingCostRV n n n ω ∂edgeCostMeasure n n) =
      ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 := by
  rw [integral_matchingCostRV_eq_coppersmithSorkin le_rfl le_rfl,
    coppersmithSorkin_diag_eq_harmonic_sq]

/-- For $k \le m$ and $k \le n$, the probabilistic second cumulant
`cumulant (matchingCostRV k m n) 2 (edgeCostMeasure m n)` equals `ratSecondCumulant k m n`. -/
theorem cumulant_two_matchingCostRV_eq_ratSecondCumulant {k m n : ℕ} (hkm : k ≤ m)
    (hkn : k ≤ n) :
    cumulant (matchingCostRV k m n) 2 (edgeCostMeasure m n) = ratSecondCumulant k m n := by
  have h0 := zero_mem_interior_integrableExpSet_matchingCostRV hkm hkn
  have hev := eventually_mgf_eq_re_evalRatFunc hkm hkn
  rw [cumulant_two_eq_moment h0, ← iteratedDeriv_mgf_zero_eq_moment h0 2,
    ← iteratedDeriv_mgf_zero_eq_moment h0 1, iteratedDeriv_one,
    hev.iteratedDeriv_eq 2, hev.deriv_eq, ← ratSecondCumulant_def]

/-- For $k \le m$ and $k \le n$, the variance of `matchingCostRV k m n` under `edgeCostMeasure m n`
equals `ratSecondCumulant k m n` (and hence is given in closed form by `ratSecondCumulant_eq`). -/
theorem variance_matchingCostRV_eq_ratSecondCumulant {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    variance (matchingCostRV k m n) (edgeCostMeasure m n) = ratSecondCumulant k m n := by
  rw [← cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_matchingCostRV hkm hkn),
    cumulant_two_matchingCostRV_eq_ratSecondCumulant hkm hkn]

/-- For $k \le m$ and $k \le n$, the probabilistic third cumulant
`cumulant (matchingCostRV k m n) 3 (edgeCostMeasure m n)` equals `ratThirdCumulant k m n`. -/
theorem cumulant_three_matchingCostRV_eq_ratThirdCumulant {k m n : ℕ} (hkm : k ≤ m)
    (hkn : k ≤ n) :
    cumulant (matchingCostRV k m n) 3 (edgeCostMeasure m n) = ratThirdCumulant k m n := by
  have hev_cgf : cgf (matchingCostRV k m n) (edgeCostMeasure m n) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Real.log (evalRatFunc (mgfRat k m n) (t : ℂ)).re := by
    filter_upwards [eventually_mgf_eq_re_evalRatFunc hkm hkn] with t ht
    rw [cgf, ht]
  rw [cumulant_def, hev_cgf.iteratedDeriv_eq 3, ← ratThirdCumulant_def]

/-! ### 4. Law, Probability Density, and Cumulants of $3 \times 3$ Minimum Matching -/

/-- `density333` is Borel-measurable on `ℝ`. -/
theorem measurable_density333 : Measurable density333 := by
  have heq : density333 = Set.indicator (Set.Ici (0 : ℝ)) (fun x : ℝ ↦
      (9 * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) * Real.exp (-3 * x) +
        36 * Real.exp (-4 * x)) := by
    ext x
    rw [density333_def]
    simp [Set.indicator_apply]
  rw [heq]
  exact (by fun_prop : Continuous _).measurable.indicator measurableSet_Ici

/-- `density333` is Bochner-integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_density333 : Integrable density333 volume := by
  by_contra h
  have h0 := integral_undef h
  linarith [integral_density333]

/-- **Probability density identification (`\eqref{densityExample}`)**: the probability distribution
of $C_{3,3,3}$ under `edgeCostMeasure 3 3` has Lebesgue density `density333`. -/
theorem map_matchingCostRV_three_eq_withDensity :
    (edgeCostMeasure 3 3).map (matchingCostRV 3 3 3) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (density333 x)) := by
  let ν : Measure ℝ := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (density333 x))
  have hfin_lint : (∫⁻ x : ℝ, ENNReal.ofReal (density333 x) ∂volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_density333
      (ae_of_all _ density333_nonneg), integral_density333, ENNReal.ofReal_one]
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity (by rw [hfin_lint]; exact ENNReal.one_ne_top)
  have : IsProbabilityMeasure ((edgeCostMeasure 3 3).map (matchingCostRV 3 3 3)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_matchingCostRV 3 3 3).aemeasurable).mpr
      inferInstance
  have hmeas_enn : Measurable (fun x : ℝ ↦ ENNReal.ofReal (density333 x)) :=
    ENNReal.measurable_ofReal.comp measurable_density333
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← complexMGF_I_mul,
    complexMGF_eq_evalRatFunc_mgfRat_of_re_nonpos le_rfl le_rfl (by simp : (Complex.I * t).re ≤ 0),
    ← integral_exp_mul_density333 (by simp : (Complex.I * (t : ℂ)).re < 3),
    charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_enn.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (density333_nonneg x), Complex.real_smul, mul_comm]
  congr 2
  ring

/-- Probabilistic mean $\mathbb{E}[C_{3,3,3}] = 49 / 36$ (`Moments1.tex`, line 5724). -/
theorem integral_matchingCostRV_three_three_three :
    (∫ ω, matchingCostRV 3 3 3 ω ∂edgeCostMeasure 3 3) = 49 / 36 := by
  rw [← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_matchingCostRV le_rfl le_rfl),
    cumulant_one_matchingCostRV_eq_ratFirstCumulant le_rfl le_rfl,
    ratFirstCumulant_three_three_three]

/-- Probabilistic variance $\mathrm{Var}(C_{3,3,3}) = 73 / 144$ (`Moments1.tex`, line 5724). -/
theorem variance_matchingCostRV_three_three_three :
    variance (matchingCostRV 3 3 3) (edgeCostMeasure 3 3) = 73 / 144 := by
  rw [variance_matchingCostRV_eq_ratSecondCumulant le_rfl le_rfl,
    ratSecondCumulant_three_three_three]

/-- Probabilistic third cumulant $\kappa_3(C_{3,3,3}) = 8185 / 23328$
(`Moments1.tex`, line 5724). -/
theorem cumulant_three_matchingCostRV_three_three_three :
    cumulant (matchingCostRV 3 3 3) 3 (edgeCostMeasure 3 3) = 8185 / 23328 := by
  rw [cumulant_three_matchingCostRV_eq_ratThirdCumulant le_rfl le_rfl,
    ratThirdCumulant_three_three_three]

/-- **General-$p$ cumulant formula for $C_{3,3,3}$ (`Moments1.tex`, line 5743)**: for every
$p \ge 1$,
$$\kappa_p(C_{3,3,3}) = (p - 1)! \left(\frac{5}{3^p} + \frac{1}{4^p} -
  \mathrm{Re}\sum_{\rho} \frac{1}{\rho^p}\right)$$
where $\rho$ runs over the multiset of complex roots of $162 - 90 X + 16 X^2 - X^3$. -/
theorem cumulant_matchingCostRV_three_eq {p : ℕ} (hp : 1 ≤ p) :
    cumulant (matchingCostRV 3 3 3) p (edgeCostMeasure 3 3) =
      ((p - 1).factorial : ℝ) *
        (5 / (3 : ℝ) ^ p + 1 / (4 : ℝ) ^ p -
          ((((162 - 90 * Polynomial.X + 16 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℂ[X]).roots).map
            fun ρ ↦ ρ⁻¹ ^ p).sum).re) := by
  set R_num : ℂ[X] := 162 - 90 * Polynomial.X + 16 * Polynomial.X ^ 2 - Polynomial.X ^ 3
  set P₃ : ℂ[X] := Polynomial.C (1 / 162 : ℂ) * R_num
  set Q₃ : ℂ[X] :=
    (1 - Polynomial.C (1 / 4 : ℂ) * Polynomial.X) *
      (1 - Polynomial.C (1 / 3 : ℂ) * Polynomial.X) ^ 5
  have hP0 : P₃.eval 0 = 1 := by simp [P₃, R_num]
  have hQ0 : Q₃.eval 0 = 1 := by simp [Q₃]
  have hmgf_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (mgf (matchingCostRV 3 3 3) (edgeCostMeasure 3 3) t : ℂ) =
        P₃.eval (t : ℂ) / Q₃.eval (t : ℂ) := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 3)] with t ht
    rw [Set.mem_Iio] at ht
    have h4_ne : (4 : ℂ) - t ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have h3_ne : (3 : ℂ) - t ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hQ_raw : (((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5 : ℂ[X]).eval (t : ℂ)) ≠ 0 := by
      simp [mul_ne_zero h4_ne (pow_ne_zero 5 h3_ne)]
    rw [← complexMGF_ofReal,
      complexMGF_eq_evalRatFunc_mgfRat (by omega) le_rfl le_rfl (by simpa using ht),
      mgfRat_three_three_three, evalRatFunc_algebraMap_div hQ_raw]
    simp only [P₃, Q₃, R_num, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
    have h1_4 : (1 : ℂ) - 1 / 4 * (t : ℂ) = (4 - (t : ℂ)) / 4 := by ring
    have h1_3 : (1 : ℂ) - 1 / 3 * (t : ℂ) = (3 - (t : ℂ)) / 3 := by ring
    rw [h1_4, h1_3]
    field_simp [h4_ne, h3_ne]
    ring
  have hcum := cumulant_eq_sum_inv_pow_roots_re
    (zero_mem_interior_integrableExpSet_matchingCostRV le_rfl le_rfl) hP0 hQ0 hmgf_ev hp
  have hProots : P₃.roots = R_num.roots :=
    Polynomial.roots_C_mul R_num (by norm_num : (1 / 162 : ℂ) ≠ 0)
  have hlin4 : (1 : ℂ[X]) - Polynomial.C (1 / 4 : ℂ) * Polynomial.X =
      Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - Polynomial.C 4) := by
    apply Polynomial.funext; intro z; simp; ring
  have hlin3 : (1 : ℂ[X]) - Polynomial.C (1 / 3 : ℂ) * Polynomial.X =
      Polynomial.C (-1 / 3 : ℂ) * (Polynomial.X - Polynomial.C 3) := by
    apply Polynomial.funext; intro z; simp; ring
  have hQ_ne : Q₃ ≠ 0 := fun h ↦ by simp [h] at hQ0
  have hQroots : Q₃.roots = (4 : ℂ) ::ₘ Multiset.replicate 5 (3 : ℂ) := by
    dsimp [Q₃]
    rw [Polynomial.roots_mul hQ_ne, hlin4, hlin3, mul_pow, ← map_pow,
      Polynomial.roots_C_mul _ (by norm_num), Polynomial.roots_X_sub_C,
      Polynomial.roots_C_mul _ (by norm_num), Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.singleton_add]
    rfl
  rw [hcum, hProots, hQroots]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, Complex.add_re]
  have hre4 : ((4 : ℂ)⁻¹ ^ p).re = 1 / (4 : ℝ) ^ p := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      Complex.ofReal_re, inv_pow, one_div]
  have hre3 : (((5 : ℕ) : ℂ) * (3 : ℂ)⁻¹ ^ p).re = 5 / (3 : ℝ) ^ p := by
    rw [show ((5 : ℕ) : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, inv_pow, div_eq_mul_inv]
  rw [hre4, hre3]
  ring

end Papers.arxiv_2602_07563
