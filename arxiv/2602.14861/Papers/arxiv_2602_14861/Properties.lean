module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "Bias analysis
   of a linear order-statistic inequality index estimator: Unbiasedness under gamma
   populations", arXiv:2602.14861, https://arxiv.org/abs/2602.14861. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14861.Defs
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Basic Properties and Integral Representations of `I_m`

This module formalizes Section 3 (`\label{Basic properties}`) of Vila and Saulo
(`arXiv:2602.14861`) under standard Lean axioms:

- Sum of order-statistic expectations `\sum_{k=0}^{m-1} \mathbb{E}[X_{(k+1):m}] = m \mu`
  (`sum_integral_orderStatLaw_eq`) and monotonicity in the rank `k`
  (`monotone_integral_orderStatLaw`).
- Ratio-scale invariance `I_m(cX) = I_m(X)` for `c > 0` (`linearOrderStatIndex_map_const_mul`).
- Translation behavior `I_m(X + c) = (\mu / (\mu + c)) I_m(X)` under zero-sum weights
  (`linearOrderStatIndex_map_add_const`).
- Vanishing under equality `I_m(\delta_c) = 0` (`linearOrderStatIndex_dirac`,
  `linearOrderStatIndex_of_ae_eq_const`).
- Non-negativity `0 \le I_m(\nu)` (`linearOrderStatIndex_nonneg_of_monotone`) and upper bound
  `I_m(\nu) \le a_{m-1}` (`linearOrderStatIndex_le_last_of_monotone`) under monotone zero-sum
  weights.
- Quantile (spectral) integral representation (`linearOrderStatIndex_eq_integral_quantile`),
  CDF covariance representation (`linearOrderStatIndex_eq_sum_cov`), and Lorenz-curve / Aaberge
  inequality representations (`lorenzCurve`, `aabergeLorenzMeasure`,
  `linearOrderStatIndex_eq_lorenz_deriv`, `linearOrderStatIndex_eq_lorenz_ibp`,
  `linearOrderStatIndex_eq_aabergeLorenzMeasure`).

## Source correspondence

From `29-04-26-A_Linear_Order-Statistic_Inequality_Index.tex`
(`arXiv:2602.14861v2`), Section 3 (`\label{Basic properties}`):
`linearOrderStatIndex_eq_aabergeLorenzMeasure` includes the `k = m - 1` (`0`-indexed) boundary
term `a_{m-1} ((m - 1) / m) D_{m-1}` explicitly; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2602_14861

/-! ### Order-statistic expectation identities -/

/-- Under a product probability measure with finite first moment, each order statistic is
integrable. -/
private theorem integrable_orderStatistic_pi {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (k : Fin m) :
    Integrable (TauCeti.orderStatistic k) (Measure.pi fun _ : Fin m ↦ ν) := by
  let π := Measure.pi fun _ : Fin m ↦ ν
  have hcoord : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ ↦ x i) π := fun i ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ ν) i).integrable_comp
      hint.aestronglyMeasurable).mpr hint
  refine Integrable.mono'
    (integrable_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ (hcoord i).norm)
    (TauCeti.measurable_orderStatistic k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [TauCeti.orderStatistic_def]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i)) (Finset.mem_univ (Tuple.sort x k))

/-- The order-statistic expectations `\mathbb{E}[X_{(k+1):m}]` are non-decreasing in `k`. -/
theorem monotone_integral_orderStatLaw {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) :
    Monotone fun k : Fin m ↦ ∫ x, x ∂orderStatLaw k ν := by
  intro k₁ k₂ hle
  dsimp only
  rw [integral_orderStatLaw, integral_orderStatLaw]
  refine integral_mono (integrable_orderStatistic_pi hint k₁)
    (integrable_orderStatistic_pi hint k₂) fun x ↦ ?_
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact (Tuple.monotone_sort x) hle

/-- The sum of all `m` order-statistic expectations equals `m \mu` (Section 3):
`\sum_{k=0}^{m-1} \mathbb{E}[X_{(k+1):m}] = m \mathbb{E}[X]`. -/
theorem sum_integral_orderStatLaw_eq {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) :
    ∑ k : Fin m, ∫ x, x ∂orderStatLaw k ν = (m : ℝ) * ∫ x, x ∂ν := by
  let π := Measure.pi fun _ : Fin m ↦ ν
  have hcoord : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ ↦ x i) π := fun i ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ ν) i).integrable_comp
      hint.aestronglyMeasurable).mpr hint
  simp_rw [integral_orderStatLaw]
  rw [← integral_finsetSum (Finset.univ : Finset (Fin m))
    fun k _ ↦ integrable_orderStatistic_pi hint k]
  have hperm : (fun x : Fin m → ℝ ↦ ∑ k : Fin m, TauCeti.orderStatistic k x) =
      fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i := by
    ext x
    simp_rw [TauCeti.orderStatistic_def]
    exact Equiv.sum_comp (Tuple.sort x) x
  rw [hperm, integral_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ hcoord i]
  have heval : ∀ i : Fin m, (∫ x : Fin m → ℝ, x i ∂π) = ∫ y, y ∂ν := by
    intro i
    rw [← (measurePreserving_eval (fun _ : Fin m ↦ ν) i).map_eq]
    symm
    exact integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Scaling, translation, vanishing, and monotonicity bounds -/

/-- Order-statistic expectation under positive scaling `c * ·`. -/
private theorem integral_orderStatLaw_map_const_mul {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) (k : Fin m) :
    ∫ x, x ∂orderStatLaw k (ν.map (c * ·)) = c * ∫ x, x ∂orderStatLaw k ν := by
  have hmul : Measurable (fun y : ℝ ↦ c * y) := measurable_const.mul measurable_id
  have hmap : orderStatLaw k (ν.map (c * ·)) =
      (Measure.pi fun _ : Fin m ↦ ν).map (fun x : Fin m → ℝ ↦ c * TauCeti.orderStatistic k x) := by
    rw [orderStatLaw_def, ← Measure.pi_map_pi (fun _ : Fin m ↦ hmul.aemeasurable),
      Measure.map_map (TauCeti.measurable_orderStatistic k) (by fun_prop)]
    refine Measure.map_congr (.of_forall fun x ↦ ?_)
    exact TauCeti.orderStatistic_comp_of_monotone (fun y : ℝ ↦ c * y)
      (monotone_id.const_mul hc.le) k x
  have hmul' : Measurable (fun x : Fin m → ℝ ↦ c * TauCeti.orderStatistic k x) :=
    hmul.comp (TauCeti.measurable_orderStatistic k)
  rw [hmap, integral_map (f := fun x : ℝ ↦ x) hmul'.aemeasurable
    aestronglyMeasurable_id, integral_const_mul, integral_orderStatLaw]

/-- **Ratio-scale invariance** (Section 3): for `c > 0`, `I_m(cX) = I_m(X)`. -/
theorem linearOrderStatIndex_map_const_mul {m : ℕ} (a : Fin m → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) :
    linearOrderStatIndex a (ν.map (c * ·)) = linearOrderStatIndex a ν := by
  have hmul : Measurable (fun y : ℝ ↦ c * y) := measurable_const.mul measurable_id
  have hmean : ∫ x, x ∂(ν.map (c * ·)) = c * ∫ x, x ∂ν := by
    rw [integral_map (f := fun x : ℝ ↦ x) hmul.aemeasurable aestronglyMeasurable_id,
      integral_const_mul]
  rw [linearOrderStatIndex_apply, linearOrderStatIndex_apply, hmean]
  simp_rw [integral_orderStatLaw_map_const_mul hc, mul_left_comm (a _) c, ← Finset.mul_sum]
  rw [one_div, mul_inv, mul_inv, one_div]
  have hc0 : c ≠ 0 := hc.ne'
  calc
    ((m : ℝ)⁻¹ * (c⁻¹ * (∫ x, x ∂ν)⁻¹)) * (c * ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν) =
        ((m : ℝ)⁻¹ * (∫ x, x ∂ν)⁻¹) * (c⁻¹ * c) *
          ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν := by ring
    _ = ((m : ℝ) * ∫ x, x ∂ν)⁻¹ * ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν := by
        rw [inv_mul_cancel₀ hc0, mul_one, ← mul_inv]

/-- Order-statistic expectation under translation `· + c`. -/
private theorem integral_orderStatLaw_map_add_const {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable id ν) (c : ℝ) (k : Fin m) :
    ∫ x, x ∂orderStatLaw k (ν.map (· + c)) = (∫ x, x ∂orderStatLaw k ν) + c := by
  have hadd : Measurable (fun y : ℝ ↦ y + c) := measurable_id.add_const c
  have hmap : orderStatLaw k (ν.map (· + c)) =
      (Measure.pi fun _ : Fin m ↦ ν).map (fun x : Fin m → ℝ ↦ TauCeti.orderStatistic k x + c) := by
    rw [orderStatLaw_def, ← Measure.pi_map_pi (fun _ : Fin m ↦ hadd.aemeasurable),
      Measure.map_map (TauCeti.measurable_orderStatistic k) (by fun_prop)]
    refine Measure.map_congr (.of_forall fun x ↦ ?_)
    exact TauCeti.orderStatistic_comp_of_monotone (fun y : ℝ ↦ y + c)
      (monotone_id.add_const c) k x
  rw [hmap, integral_map (f := fun x : ℝ ↦ x)
    ((TauCeti.measurable_orderStatistic k).add_const c).aemeasurable
    aestronglyMeasurable_id,
    integral_add (integrable_orderStatistic_pi hint k) (integrable_const c),
    integral_orderStatLaw, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul]

/-- **Translation behavior** (Section 3): under the zero-sum weight condition,
`I_m(X + c) = (\mu / (\mu + c)) I_m(X)`. -/
theorem linearOrderStatIndex_map_add_const {m : ℕ} {a : Fin m → ℝ} (ha : IsZeroSumWeights a)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hint : Integrable id ν) {c : ℝ}
    (hμ : ∫ x, x ∂ν ≠ 0) (hμc : (∫ x, x ∂ν) + c ≠ 0) :
    linearOrderStatIndex a (ν.map (· + c)) =
      ((∫ x, x ∂ν) / ((∫ x, x ∂ν) + c)) * linearOrderStatIndex a ν := by
  have hadd : Measurable (fun y : ℝ ↦ y + c) := measurable_id.add_const c
  have hint' : Integrable (fun x : ℝ ↦ x) ν := hint
  have hmean : ∫ x, x ∂(ν.map (· + c)) = (∫ x, x ∂ν) + c := by
    rw [integral_map (f := fun x : ℝ ↦ x) hadd.aemeasurable aestronglyMeasurable_id,
      integral_add hint' (integrable_const c), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hsum : ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k (ν.map (· + c)) =
      ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν := by
    simp_rw [integral_orderStatLaw_map_add_const hint c, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, isZeroSumWeights_iff.mp ha, zero_mul, add_zero]
  rw [linearOrderStatIndex_apply, linearOrderStatIndex_apply, hmean, hsum]
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · field_simp [hm, hμ, hμc]

/-- **Vanishing under equality** (Section 3): for a point mass `Measure.dirac c`,
`I_m(\delta_c) = 0`. -/
theorem linearOrderStatIndex_dirac {m : ℕ} {a : Fin m → ℝ} (ha : IsZeroSumWeights a) (c : ℝ) :
    linearOrderStatIndex a (Measure.dirac c) = 0 := by
  let π := Measure.pi fun _ : Fin m ↦ Measure.dirac c
  have hae : ∀ᵐ x : Fin m → ℝ ∂π, x = fun _ : Fin m ↦ c := by
    simp only [funext_iff]
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ y : ℝ ∂Measure.dirac c, y = c :=
      (ae_dirac_iff (measurableSet_singleton c)).mpr rfl
    exact (measurePreserving_eval (fun _ : Fin m ↦ Measure.dirac c) i).quasiMeasurePreserving.ae h1
  have hord : ∀ k : Fin m, ∫ x, x ∂orderStatLaw k (Measure.dirac c) = c := by
    intro k
    rw [integral_orderStatLaw]
    have hcongr : (fun x : Fin m → ℝ ↦ TauCeti.orderStatistic k x) =ᵐ[π] fun _ ↦ c := by
      filter_upwards [hae] with x hx
      rw [hx, TauCeti.orderStatistic_def]
    rw [integral_congr_ae hcongr, integral_const]
    simp
  rw [linearOrderStatIndex_apply]
  simp_rw [hord, ← Finset.sum_mul, isZeroSumWeights_iff.mp ha, zero_mul, mul_zero]

/-- **Vanishing under equality, almost-sure form** (Section 3): if `X = c` almost surely under `ν`,
then `I_m(ν) = 0`. -/
theorem linearOrderStatIndex_of_ae_eq_const {m : ℕ} {a : Fin m → ℝ} (ha : IsZeroSumWeights a)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ} (hc : ∀ᵐ x ∂ν, x = c) :
    linearOrderStatIndex a ν = 0 := by
  have hν : ν = Measure.dirac c := by
    calc
      ν = ν.map id := Measure.map_id.symm
      _ = ν.map (fun _ ↦ c) := Measure.map_congr hc
      _ = Measure.dirac c := by rw [Measure.map_const, measure_univ, one_smul]
  rw [hν]
  exact linearOrderStatIndex_dirac ha c

/-- **Non-negativity under increasing weights** (Section 3): if `a_0 \le \cdots \le a_{m-1}` and
`\sum_k a_k = 0`, then `0 \le I_m(\nu)` whenever `\mu > 0`. -/
theorem linearOrderStatIndex_nonneg_of_monotone {m : ℕ} {a : Fin m → ℝ} (ha_mono : Monotone a)
    (ha_sum : IsZeroSumWeights a) (hm : 0 < m) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (hμ : 0 < ∫ x, x ∂ν) :
    0 ≤ linearOrderStatIndex a ν := by
  let e : Fin m → ℝ := fun k ↦ ∫ x, x ∂orderStatLaw k ν
  have he_mono : Monotone e := monotone_integral_orderStatLaw hint
  have hmv : Monovary a e := fun i j hij ↦
    ha_mono (le_of_not_ge fun hji ↦ (he_mono hji).not_gt hij)
  have hcheb := hmv.sum_mul_sum_le_card_mul_sum
  rw [isZeroSumWeights_iff.mp ha_sum, zero_mul, Fintype.card_fin] at hcheb
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_nonneg : 0 ≤ ∑ k : Fin m, a k * e k := nonneg_of_mul_nonneg_right hcheb hm_pos
  rw [linearOrderStatIndex_apply]
  exact mul_nonneg (one_div_nonneg.mpr (mul_pos hm_pos hμ).le) hsum_nonneg

/-- **Upper bound under increasing weights** (Section 3): for `m \ge 2` and non-negative
distributions, if `a_0 \le \cdots \le a_{m-1}` and `\sum_k a_k = 0`, then
`I_m(\nu) \le a_{m-1}`. -/
theorem linearOrderStatIndex_le_last_of_monotone {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_mono : Monotone a) (_ha_sum : IsZeroSumWeights a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (hμ : 0 < ∫ x, x ∂ν) (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) :
    linearOrderStatIndex a ν ≤ a ⟨m - 1, by omega⟩ := by
  let π := Measure.pi fun _ : Fin m ↦ ν
  have hae : ∀ᵐ x : Fin m → ℝ ∂π, ∀ i : Fin m, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin m ↦ ν) i).quasiMeasurePreserving.ae hnonneg
  have he_nonneg : ∀ k : Fin m, 0 ≤ ∫ x, x ∂orderStatLaw k ν := by
    intro k
    rw [integral_orderStatLaw]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with x hx
    rw [TauCeti.orderStatistic_def]
    exact hx (Tuple.sort x k)
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hsum_le : ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν ≤
      a ilast * ((m : ℝ) * ∫ x, x ∂ν) := by
    calc
      ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν ≤
          ∑ k : Fin m, a ilast * ∫ x, x ∂orderStatLaw k ν := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle : k ≤ ilast := Nat.le_sub_one_of_lt k.2
        exact mul_le_mul_of_nonneg_right (ha_mono hle) (he_nonneg k)
      _ = a ilast * ∑ k : Fin m, ∫ x, x ∂orderStatLaw k ν := by rw [← Finset.mul_sum]
      _ = a ilast * ((m : ℝ) * ∫ x, x ∂ν) := by rw [sum_integral_orderStatLaw_eq hint]
  have hmμ : 0 < (m : ℝ) * ∫ x, x ∂ν := mul_pos (Nat.cast_pos.mpr (by omega)) hμ
  rw [linearOrderStatIndex_apply]
  calc
    (1 / ((m : ℝ) * ∫ x, x ∂ν)) * ∑ k : Fin m, a k * ∫ x, x ∂orderStatLaw k ν ≤
        (1 / ((m : ℝ) * ∫ x, x ∂ν)) * (a ilast * ((m : ℝ) * ∫ x, x ∂ν)) :=
      mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hmμ.le)
    _ = a ilast := by
      rw [one_div, inv_mul_eq_div, mul_div_cancel_right₀ _ hmμ.ne']

/-! ### Quantile (spectral) integral representation -/

/-- Reciprocal of `Beta(k + 1, m - k)` expressed via binomial coefficients. -/
private theorem one_div_beta_nat_eq_choose {m : ℕ} (k : Fin m) :
    1 / ProbabilityTheory.beta ((k : ℝ) + 1) ((m : ℝ) - k) =
      (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by
  have hk_lt := k.isLt
  have hmk_eq : m - k.1 = (m - 1 - k.1) + 1 := by omega
  have hmk : (m : ℝ) - k = ((m - 1 - k.1 : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_sub hk_lt.le, hmk_eq, Nat.cast_add, Nat.cast_one]
  have hsum : ((k.1 : ℝ) + 1) + (((m - 1 - k.1 : ℕ) : ℝ) + 1) = (m : ℝ) + 1 := by
    have hnat : k.1 + 1 + (m - 1 - k.1 + 1) = m + 1 := by omega
    have hcast : ((k.1 + 1 + (m - 1 - k.1 + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  rw [ProbabilityTheory.beta, hmk, hsum, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hnat : (k.1 + 1) * Nat.choose m (k.1 + 1) * Nat.factorial k.1 *
      Nat.factorial (m - 1 - k.1) = Nat.factorial m := by
    calc
      (k.1 + 1) * Nat.choose m (k.1 + 1) * Nat.factorial k.1 * Nat.factorial (m - 1 - k.1) =
          Nat.choose m (k.1 + 1) * ((k.1 + 1) * Nat.factorial k.1) *
            Nat.factorial (m - (k.1 + 1)) := by
        have hsub : m - 1 - k.1 = m - (k.1 + 1) := by omega
        rw [hsub]
        ring
      _ = Nat.choose m (k.1 + 1) * Nat.factorial (k.1 + 1) * Nat.factorial (m - (k.1 + 1)) := by
        rw [← Nat.factorial_succ]
      _ = Nat.factorial m := Nat.choose_mul_factorial_mul_factorial hk_lt
  have hreal : ((k.1 : ℝ) + 1) * (Nat.choose m (k.1 + 1) : ℝ) * (Nat.factorial k.1 : ℝ) *
      (Nat.factorial (m - 1 - k.1) : ℝ) = (Nat.factorial m : ℝ) := by
    exact_mod_cast hnat
  have hf1 : (Nat.factorial k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (Nat.factorial (m - 1 - k.1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [one_div, inv_div]
  field_simp [hf1, hf2, hfm]
  linarith

/-- On `(0, 1)`, `betaPDFReal (k + 1) (m - k) u` equals
`(k + 1) \binom{m}{k+1} u^k (1 - u)^{m - 1 - k}`. -/
private theorem betaPDFReal_eq_choose_mul_of_mem_Ioo {m : ℕ} (k : Fin m) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u =
      (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * u ^ k.1 * (1 - u) ^ (m - 1 - k.1) := by
  have hk_lt := k.isLt
  rw [ProbabilityTheory.betaPDFReal,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hu.1, hu.2⟩)),
    one_div_beta_nat_eq_choose k]
  have h1 : (((k : ℝ) + 1) - 1) = (k.1 : ℝ) := by ring
  have h2 : (((m : ℝ) - k) - 1) = ((m - 1 - k.1 : ℕ) : ℝ) := by
    have hsub : m - 1 - k.1 = m - (k.1 + 1) := by omega
    rw [hsub, Nat.cast_sub hk_lt]
    push_cast
    ring
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]

/-- The integral of `betaPDFReal (k + 1) (m - k)` over `(0, 1)` equals `1`. -/
private theorem setIntegral_Ioo_betaPDFReal_eq_one {m : ℕ} (k : Fin m) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
      ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u = 1 := by
  have hα : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hβ : (0 : ℝ) < (m : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr k.2)
  have _ : IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) ((m : ℝ) - k)) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  have hind : (Set.Ioo (0 : ℝ) 1).indicator
      (ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k)) =
      ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp [hu]
    · rw [Set.indicator_of_notMem hu, ProbabilityTheory.betaPDFReal]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hu ⟨h.1, h.2⟩)).symm
  calc
    ∫ u in Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u =
      ∫ u, (Set.Ioo (0 : ℝ) 1).indicator
        (ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k)) u :=
      (integral_indicator measurableSet_Ioo).symm
    _ = ∫ u, ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u := by rw [hind]
    _ = ∫ u, (1 : ℝ) ∂betaMeasure ((k : ℝ) + 1) ((m : ℝ) - k) := by
      rw [TauCeti.Probability.integral_betaMeasure_eq hα hβ]
      simp_rw [smul_eq_mul, mul_one]
    _ = 1 := by simp

/-- Each beta-weighted quantile integrand `betaPDFReal (k + 1) (m - k) u * Q_ν(u)` is integrable on
`Set.Ioo (0 : ℝ) 1` when `ν` has finite first moment. -/
private theorem integrableOn_betaPDFReal_mul_quantile {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable id ν) (k : Fin m) :
    IntegrableOn
      (fun u : ℝ ↦ ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * ν.quantile u)
      (Set.Ioo (0 : ℝ) 1) := by
  have hα : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hβ : (0 : ℝ) < (m : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr k.2)
  have hq : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) := (ν.integrableOn_quantile_iff).mpr hint
  refine hq.bdd_mul (c := (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ))
    (ProbabilityTheory.measurable_betaPDFReal _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (TauCeti.Probability.betaPDFReal_nonneg hα hβ u),
    betaPDFReal_eq_choose_mul_of_mem_Ioo k hu]
  have h1 : u ^ k.1 ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
  have h2 : (1 - u) ^ (m - 1 - k.1) ≤ 1 := pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
  have hc : 0 ≤ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by positivity
  calc
    (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * u ^ k.1 * (1 - u) ^ (m - 1 - k.1) ≤
      (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * 1 * 1 := by
      gcongr
      exact pow_nonneg (by linarith [hu.2]) _
    _ = (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by ring

/-- Expectation of the `k`-th order statistic as a beta-weighted quantile integral on `(0, 1)`. -/
private theorem integral_orderStatLaw_eq_setIntegral_betaPDFReal {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (k : Fin m) :
    ∫ x, x ∂orderStatLaw k ν =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * ν.quantile u := by
  have hα : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hβ : (0 : ℝ) < (m : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr k.2)
  rw [orderStatLaw_def, TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile k,
    integral_map (f := fun x : ℝ ↦ x) ν.measurable_quantile.aemeasurable aestronglyMeasurable_id,
    TauCeti.Probability.integral_betaMeasure_eq hα hβ]
  simp_rw [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioo]
  congr 1
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · simp [hu]
  · simp only [Set.indicator_of_notMem hu, ProbabilityTheory.betaPDFReal]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hu ⟨h.1, h.2⟩)), zero_mul]

/-- **Integral (spectral) representation** (Section 3): expressing `I_m(\nu)` as a weighted quantile
integral `(1 / \mu) \int_0^1 w_m(u) Q_\nu(u) \, du` with
`w_m(u) = (1 / m) \sum_{k=0}^{m-1} a_k f_{\mathrm{Beta}(k+1, m-k)}(u)`. -/
theorem linearOrderStatIndex_eq_integral_quantile {m : ℕ} (a : Fin m → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable id ν) :
    linearOrderStatIndex a ν =
      (1 / ∫ x, x ∂ν) * ∫ u in Set.Ioo (0 : ℝ) 1,
        ((1 / (m : ℝ)) * ∑ k : Fin m,
          a k * ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u) *
        ν.quantile u := by
  rw [linearOrderStatIndex_apply]
  simp_rw [integral_orderStatLaw_eq_setIntegral_betaPDFReal, ← integral_const_mul]
  rw [← integral_finsetSum (Finset.univ : Finset (Fin m)) fun k _ ↦
    (integrableOn_betaPDFReal_mul_quantile hint k).const_mul (a k)]
  rw [← integral_const_mul (1 / ∫ a, (m : ℝ) * a ∂ν)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [integral_const_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [← one_div_mul_one_div, mul_comm (1 / (m : ℝ))]
  ring

/-- Polynomial-weight form of the quantile integral representation (`w_m(u)` written with
binomial coefficients `(k + 1) \binom{m}{k+1} u^k (1 - u)^{m - 1 - k}`). -/
theorem linearOrderStatIndex_eq_integral_quantile_choose {m : ℕ} (a : Fin m → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable id ν) :
    linearOrderStatIndex a ν =
      (1 / ∫ x, x ∂ν) * ∫ u in Set.Ioo (0 : ℝ) 1,
        ((1 / (m : ℝ)) * ∑ k : Fin m,
          a k * ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
            u ^ k.1 * (1 - u) ^ (m - 1 - k.1))) *
        ν.quantile u := by
  rw [linearOrderStatIndex_eq_integral_quantile a hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [betaPDFReal_eq_choose_mul_of_mem_Ioo k hu]

/-! ### Covariance representation -/

/-- Binomial identity `\binom{m-1}{k} = \frac{k+1}{m} \binom{m}{k+1}` (`\eqref{id-bin}`). -/
theorem choose_sub_one_eq_div_mul_choose {m : ℕ} (k : Fin m) :
    (Nat.choose (m - 1) k.1 : ℝ) =
      (((k.1 : ℝ) + 1) / (m : ℝ)) * (Nat.choose m (k.1 + 1) : ℝ) := by
  have hk_lt := k.isLt
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : Nat.choose (m - 1) k.1 * m = (k.1 + 1) * Nat.choose m (k.1 + 1) := by
    have h1 : Nat.choose (m - 1) k.1 * m * Nat.factorial k.1 * Nat.factorial (m - 1 - k.1) =
        Nat.factorial m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc
        Nat.choose (m - 1) k.1 * m * Nat.factorial k.1 * Nat.factorial (m - 1 - k.1) =
            (Nat.choose (m - 1) k.1 * Nat.factorial k.1 * Nat.factorial (m - 1 - k.1)) * m := by
          ring
        _ = Nat.factorial (m - 1) * m := by
          rw [Nat.choose_mul_factorial_mul_factorial (Nat.le_sub_one_of_lt hk_lt)]
        _ = ((m - 1) + 1) * Nat.factorial (m - 1) := by
          nth_rw 2 [hm_eq]
          ring
        _ = Nat.factorial ((m - 1) + 1) := (Nat.factorial_succ (m - 1)).symm
        _ = Nat.factorial m := by rw [← hm_eq]
    have h2 : (k.1 + 1) * Nat.choose m (k.1 + 1) * Nat.factorial k.1 *
        Nat.factorial (m - 1 - k.1) = Nat.factorial m := by
      have hsub : m - 1 - k.1 = m - (k.1 + 1) := by omega
      calc
        (k.1 + 1) * Nat.choose m (k.1 + 1) * Nat.factorial k.1 * Nat.factorial (m - 1 - k.1) =
            Nat.choose m (k.1 + 1) * ((k.1 + 1) * Nat.factorial k.1) *
              Nat.factorial (m - (k.1 + 1)) := by
          rw [hsub]
          ring
        _ = Nat.choose m (k.1 + 1) * Nat.factorial (k.1 + 1) *
              Nat.factorial (m - (k.1 + 1)) := by
          rw [← Nat.factorial_succ]
        _ = Nat.factorial m := Nat.choose_mul_factorial_mul_factorial hk_lt
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _)
      (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (h1.trans h2.symm))
  have hreal : (Nat.choose (m - 1) k.1 : ℝ) * (m : ℝ) =
      ((k.1 : ℝ) + 1) * (Nat.choose m (k.1 + 1) : ℝ) := by
    exact_mod_cast hnat
  field_simp [hm]
  linarith

/-- Moment identity `\binom{m-1}{k} \mathbb{E}[F(X)^k (1 - F(X))^{m-1-k}] = 1 / m` for atomless
probability measures (`\eqref{id-bin}`). -/
theorem choose_mul_integral_cdf_pow_eq_one_div {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (k : Fin m) :
    (Nat.choose (m - 1) k.1 : ℝ) *
      ∫ x, (ProbabilityTheory.cdf ν x) ^ k.1 *
        (1 - ProbabilityTheory.cdf ν x) ^ (m - 1 - k.1) ∂ν = 1 / (m : ℝ) := by
  let f : ℝ → ℝ := fun u ↦ u ^ k.1 * (1 - u) ^ (m - 1 - k.1)
  have hf_cont : Continuous f :=
    (continuous_pow k.1).mul ((continuous_const.sub continuous_id).pow (m - 1 - k.1))
  have hcdf_meas : Measurable (ProbabilityTheory.cdf ν) := (ProbabilityTheory.cdf ν).mono.measurable
  have hint_cdf :
      ∫ x, f (ProbabilityTheory.cdf ν x) ∂ν = ∫ u in Set.Ioo (0 : ℝ) 1, f u := by
    rw [← integral_map hcdf_meas.aemeasurable hf_cont.aestronglyMeasurable,
      ν.cdf_map_eq_volume_restrict,
      MeasureTheory.restrict_Ioo_eq_restrict_Icc.symm]
  rw [hint_cdf, choose_sub_one_eq_div_mul_choose k, div_mul_eq_mul_div, div_eq_mul_one_div,
    mul_comm _ (1 / (m : ℝ)), mul_assoc, ← integral_const_mul]
  have hcongr : (fun u : ℝ ↦ ((k.1 : ℝ) + 1) * (Nat.choose m (k.1 + 1) : ℝ) * f u) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [betaPDFReal_eq_choose_mul_of_mem_Ioo k hu]
    dsimp [f]
    ring
  rw [integral_congr_ae hcongr, setIntegral_Ioo_betaPDFReal_eq_one k, mul_one]

/-- **Covariance representation** (Section 3, eqs. `\eqref{def-cov}` & `\eqref{prop-using}`):
for an atomless probability measure `ν` with finite mean and zero-sum weights `a`, `I_m(\nu)`
equals `(1 / \mu) \sum_{k=0}^{m-1} a_k` times
`\mathrm{Cov}_\nu(X, \binom{m-1}{k} F(X)^k (1 - F(X))^{m-1-k})`. -/
theorem linearOrderStatIndex_eq_sum_cov {m : ℕ} {a : Fin m → ℝ} (ha : IsZeroSumWeights a)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] (hint : Integrable id ν) :
    linearOrderStatIndex a ν =
      (1 / ∫ x, x ∂ν) * ∑ k : Fin m, a k *
        ∫ x, (x - ∫ y, y ∂ν) *
          ((Nat.choose (m - 1) k.1 : ℝ) * (ProbabilityTheory.cdf ν x) ^ k.1 *
            (1 - ProbabilityTheory.cdf ν x) ^ (m - 1 - k.1)) ∂ν := by
  have hcdf_meas : Measurable (ProbabilityTheory.cdf ν) := (ProbabilityTheory.cdf ν).mono.measurable
  have hterm : ∀ k : Fin m,
      ∫ x, (x - ∫ y, y ∂ν) *
        ((Nat.choose (m - 1) k.1 : ℝ) * (ProbabilityTheory.cdf ν x) ^ k.1 *
          (1 - ProbabilityTheory.cdf ν x) ^ (m - 1 - k.1)) ∂ν =
      (1 / (m : ℝ)) * (∫ u in Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * ν.quantile u) -
        (∫ y, y ∂ν) * (1 / (m : ℝ)) := by
    intro k
    let g : ℝ → ℝ := fun x ↦ (Nat.choose (m - 1) k.1 : ℝ) *
      (ProbabilityTheory.cdf ν x) ^ k.1 * (1 - ProbabilityTheory.cdf ν x) ^ (m - 1 - k.1)
    have hg_meas : Measurable g := by
      unfold g
      fun_prop
    have hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ (Nat.choose (m - 1) k.1 : ℝ) := by
      intro x
      have h0 : 0 ≤ ProbabilityTheory.cdf ν x := ProbabilityTheory.cdf_nonneg ν x
      have h1 : ProbabilityTheory.cdf ν x ≤ 1 := ProbabilityTheory.cdf_le_one ν x
      have hnonneg : 0 ≤ g x := by
        dsimp [g]
        positivity
      rw [Real.norm_of_nonneg hnonneg]
      dsimp [g]
      have hp1 : (ProbabilityTheory.cdf ν x) ^ k.1 ≤ 1 := pow_le_one₀ h0 h1
      have hp2 : (1 - ProbabilityTheory.cdf ν x) ^ (m - 1 - k.1) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      calc
        (Nat.choose (m - 1) k.1 : ℝ) * (ProbabilityTheory.cdf ν x) ^ k.1 *
            (1 - ProbabilityTheory.cdf ν x) ^ (m - 1 - k.1) ≤
          (Nat.choose (m - 1) k.1 : ℝ) * 1 * 1 := by
          gcongr
        _ = (Nat.choose (m - 1) k.1 : ℝ) := by ring
    have hint1 : Integrable (fun x : ℝ ↦ x * g x) ν := by
      simpa [mul_comm] using hint.bdd_mul hg_meas.aestronglyMeasurable (.of_forall hg_bdd)
    have hint2 : Integrable (fun x : ℝ ↦ (∫ y, y ∂ν) * g x) ν := by
      simpa [mul_comm] using
        (integrable_const (∫ y, y ∂ν)).bdd_mul hg_meas.aestronglyMeasurable (.of_forall hg_bdd)
    have hsub : (fun x : ℝ ↦ (x - ∫ y, y ∂ν) * g x) =
        fun x : ℝ ↦ x * g x - (∫ y, y ∂ν) * g x := by
      ext x
      ring
    rw [hsub, integral_sub hint1 hint2, integral_const_mul]
    have hmean_g : ∫ x, g x ∂ν = 1 / (m : ℝ) := by
      simpa [g, ← integral_const_mul, mul_assoc] using
        choose_mul_integral_cdf_pow_eq_one_div (ν := ν) k
    rw [hmean_g]
    congr 1
    let φ : ℝ → ℝ := fun u ↦ ν.quantile u *
      ((Nat.choose (m - 1) k.1 : ℝ) * u ^ k.1 * (1 - u) ^ (m - 1 - k.1))
    have hφ_meas : Measurable φ := by
      unfold φ
      fun_prop
    have hcongr_q : (fun x : ℝ ↦ x * g x) =ᵐ[ν] fun x : ℝ ↦ φ (ProbabilityTheory.cdf ν x) := by
      filter_upwards [ν.quantile_cdf_ae] with x hx
      dsimp [φ, g]
      rw [hx]
      rfl
    rw [integral_congr_ae hcongr_q,
      ← integral_map hcdf_meas.aemeasurable hφ_meas.aestronglyMeasurable,
      ν.cdf_map_eq_volume_restrict,
      MeasureTheory.restrict_Ioo_eq_restrict_Icc.symm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp [φ]
    rw [choose_sub_one_eq_div_mul_choose k, betaPDFReal_eq_choose_mul_of_mem_Ioo k hu]
    ring
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    isZeroSumWeights_iff.mp ha, zero_mul, sub_zero, mul_left_comm (a _) (1 / (m : ℝ)),
    ← Finset.mul_sum]
  rw [linearOrderStatIndex_eq_integral_quantile a hint]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (Finset.univ : Finset (Fin m)) fun k _ ↦
    (integrableOn_betaPDFReal_mul_quantile hint k).const_mul (a k)]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  ring

/-! ### Lorenz curve and Aaberge Lorenz-measure representations -/

/-- The **Lorenz curve** `L(p) = (1 / \mu) \int_0^p Q_\nu(t) \, dt` for a real probability
measure `ν` (Section 3). -/
@[expose] def lorenzCurve (ν : Measure ℝ) (p : ℝ) : ℝ :=
  (1 / ∫ x, x ∂ν) * ∫ t in Set.Ioo 0 p, ν.quantile t

/-- Definitional equation for `lorenzCurve`. -/
theorem lorenzCurve_def (ν : Measure ℝ) (p : ℝ) :
    lorenzCurve ν p = (1 / ∫ x, x ∂ν) * ∫ t in Set.Ioo 0 p, ν.quantile t :=
  rfl

/-- Evaluation lemma for `lorenzCurve`. -/
@[simp]
theorem lorenzCurve_apply (ν : Measure ℝ) (p : ℝ) :
    lorenzCurve ν p = (1 / ∫ x, x ∂ν) * ∫ t in Set.Ioo 0 p, ν.quantile t :=
  rfl

/-- `L(0) = 0`. -/
theorem lorenzCurve_zero (ν : Measure ℝ) : lorenzCurve ν 0 = 0 := by
  simp [lorenzCurve_apply]

/-- For a probability measure with nonzero mean, `L(1) = 1`. -/
theorem lorenzCurve_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (hμ : ∫ x, x ∂ν ≠ 0) :
    lorenzCurve ν 1 = 1 := by
  rw [lorenzCurve_apply, ν.setIntegral_quantile_eq_integral, one_div_mul_cancel hμ]

/-- The **Aaberge Lorenz measure of inequality**
`D_n(\nu) = (n + 1) \int_0^1 (u - L(u)) u^{n-1} \, du` for `n \ge 1` (Section 3, Aaberge 2000). -/
@[expose] def aabergeLorenzMeasure (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) * u ^ (n - 1)

/-- Definitional equation for `aabergeLorenzMeasure`. -/
theorem aabergeLorenzMeasure_def (ν : Measure ℝ) (n : ℕ) :
    aabergeLorenzMeasure ν n =
      ((n : ℝ) + 1) * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) * u ^ (n - 1) :=
  rfl

/-- Evaluation lemma for `aabergeLorenzMeasure`. -/
@[simp]
theorem aabergeLorenzMeasure_apply (ν : Measure ℝ) (n : ℕ) :
    aabergeLorenzMeasure ν n =
      ((n : ℝ) + 1) * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) * u ^ (n - 1) :=
  rfl

/-- **Lorenz-derivative integral representation** (Section 3): under the zero-sum weight
condition, `I_m(\nu)` equals `(1 / m) \sum_{k=0}^{m-1} a_k` times
`\int_0^1 (Q_\nu(u) / \mu - 1) (k + 1) \binom{m}{k+1} u^k (1 - u)^{m - 1 - k} \, du`. -/
theorem linearOrderStatIndex_eq_lorenz_deriv {m : ℕ} {a : Fin m → ℝ} (ha : IsZeroSumWeights a)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hint : Integrable id ν) :
    linearOrderStatIndex a ν =
      (1 / (m : ℝ)) * ∑ k : Fin m, a k *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          ((ν.quantile u / ∫ x, x ∂ν) - 1) *
            ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
              u ^ k.1 * (1 - u) ^ (m - 1 - k.1)) := by
  have hterm : ∀ k : Fin m,
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((ν.quantile u / ∫ x, x ∂ν) - 1) *
          ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
            u ^ k.1 * (1 - u) ^ (m - 1 - k.1)) =
      (1 / ∫ x, x ∂ν) * (∫ u in Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * ν.quantile u) - 1 := by
    intro k
    have hα : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hβ : (0 : ℝ) < (m : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr k.2)
    have hint1 : IntegrableOn
        (fun u : ℝ ↦ (1 / ∫ x, x ∂ν) *
          (ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * ν.quantile u))
        (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_betaPDFReal_mul_quantile hint k).const_mul (1 / ∫ x, x ∂ν)
    have hfin : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ :=
      (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1)).ne
    have hint2 : IntegrableOn
        (ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k)) (Set.Ioo (0 : ℝ) 1) := by
      have hmul : IntegrableOn
          (fun u : ℝ ↦ ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * 1)
          (Set.Ioo (0 : ℝ) 1) := by
        refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).bdd_mul
          (c := (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ))
          (ProbabilityTheory.measurable_betaPDFReal _ _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_of_nonneg (TauCeti.Probability.betaPDFReal_nonneg hα hβ u),
          betaPDFReal_eq_choose_mul_of_mem_Ioo k hu]
        have h1 : u ^ k.1 ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
        have h2 : (1 - u) ^ (m - 1 - k.1) ≤ 1 :=
          pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
        have hc : 0 ≤ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by positivity
        calc
          (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * u ^ k.1 * (1 - u) ^ (m - 1 - k.1) ≤
            (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * 1 * 1 := by
            gcongr
            exact pow_nonneg (by linarith [hu.2]) _
          _ = (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by ring
      simpa only [mul_one] using hmul
    have hcongr : (fun u : ℝ ↦ ((ν.quantile u / ∫ x, x ∂ν) - 1) *
        ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * u ^ k.1 * (1 - u) ^ (m - 1 - k.1))) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u : ℝ ↦ (1 / ∫ x, x ∂ν) *
          (ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u * ν.quantile u) -
          ProbabilityTheory.betaPDFReal ((k : ℝ) + 1) ((m : ℝ) - k) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [betaPDFReal_eq_choose_mul_of_mem_Ioo k hu]
      ring
    rw [integral_congr_ae hcongr, integral_sub hint1 hint2, integral_const_mul,
      setIntegral_Ioo_betaPDFReal_eq_one k]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, mul_one, isZeroSumWeights_iff.mp ha, sub_zero,
    mul_left_comm (a _) (1 / ∫ x, x ∂ν), ← Finset.mul_sum]
  rw [linearOrderStatIndex_eq_integral_quantile a hint, mul_left_comm (1 / (m : ℝ))]
  congr 2
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (Finset.univ : Finset (Fin m)) fun k _ ↦
    (integrableOn_betaPDFReal_mul_quantile hint k).const_mul (a k)]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  ring

/-- Pointwise derivative on `(0, 1)` of the `k`-th Bernstein-type basis polynomial
`\phi_k(t) = (k + 1) \binom{m}{k+1} t^k (1 - t)^{m - 1 - k}` for `m \ge 2`. -/
private theorem hasDerivAt_bernsteinBasis {m : ℕ} (hm : 2 ≤ m) (k : Fin m) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
        t ^ k.1 * (1 - t) ^ (m - 1 - k.1))
      ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
        (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
          ((k.1 : ℝ) - ((m : ℝ) - 1) * u))) u := by
  have hk_lt := k.isLt
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ k.1) ((k.1 : ℝ) * u ^ (k.1 - 1)) u :=
    hasDerivAt_pow k.1 u
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
  have hpow2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m - 1 - k.1))
      (((m - 1 - k.1 : ℕ) : ℝ) * (1 - u) ^ (m - 1 - k.1 - 1) * (-1)) u :=
    hsub.pow (m - 1 - k.1)
  have hprod : HasDerivAt
      (fun t : ℝ ↦ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
        (t ^ k.1 * (1 - t) ^ (m - 1 - k.1)))
      ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
        (((k.1 : ℝ) * u ^ (k.1 - 1)) * (1 - u) ^ (m - 1 - k.1) +
          u ^ k.1 * (((m - 1 - k.1 : ℕ) : ℝ) * (1 - u) ^ (m - 1 - k.1 - 1) * (-1)))) u :=
    (hpow1.mul hpow2).const_mul _
  have hfun : (fun t : ℝ ↦ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
      t ^ k.1 * (1 - t) ^ (m - 1 - k.1)) =
      fun t : ℝ ↦ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
        (t ^ k.1 * (1 - t) ^ (m - 1 - k.1)) := by
    ext t
    ring
  rw [hfun]
  convert hprod using 2
  by_cases hk0 : k.1 = 0
  · have hsub1 : ((m - 1 - k.1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [hk0, Nat.sub_zero, Nat.cast_sub (by omega)]
      ring
    have hpow_u : u ^ ((k.1 : ℝ) - 1) = u⁻¹ := by
      rw [hk0, Nat.cast_zero, zero_sub, Real.rpow_neg_one]
    have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u) ^ (m - 1 - k.1 - 1) := by
      have hcast : ((m - 1 - k.1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 - k.1 := by
        rw [hk0, Nat.sub_zero, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← hcast, Real.rpow_natCast]
    rw [hpow_u, hpow_1u, hsub1, hk0]
    simp only [Nat.cast_zero, pow_zero, zero_mul, zero_sub, one_mul, mul_neg, mul_one, zero_add]
    field_simp [hu0]
  · by_cases hklast : k.1 = m - 1
    · have hsub0 : m - 1 - k.1 = 0 := by omega
      have hpow_u : u ^ ((k.1 : ℝ) - 1) = u ^ (k.1 - 1) := by
        have hnat : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [← hnat, Real.rpow_natCast]
      have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u)⁻¹ := by
        have hneg1 : ((m : ℝ) - 2 - k.1) = -1 := by
          have : (k.1 : ℝ) = (m : ℝ) - 1 := by
            rw [hklast, Nat.cast_sub (by omega)]
            ring
          linarith
        rw [hneg1, Real.rpow_neg_one]
      have hklast_r : (k.1 : ℝ) = (m : ℝ) - 1 := by
        rw [hklast, Nat.cast_sub (by omega)]
        ring
      rw [hpow_u, hpow_1u, hsub0, hklast_r]
      simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul]
      field_simp [hu1]
      ring
    · have hpow_u : u ^ ((k.1 : ℝ) - 1) = u ^ (k.1 - 1) := by
        have hnat : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [← hnat, Real.rpow_natCast]
      have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u) ^ (m - 1 - k.1 - 1) := by
        have hcast : ((m - 1 - k.1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 - k.1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [← hcast, Real.rpow_natCast]
      have hsub_r : ((m - 1 - k.1 : ℕ) : ℝ) = (m : ℝ) - 1 - k.1 := by
        have hcast1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [Nat.cast_sub (by omega), hcast1]
      have hk_split : u ^ k.1 = u ^ (k.1 - 1) * u := by
        have : k.1 = (k.1 - 1) + 1 := by omega
        nth_rw 1 [this]
        rw [pow_succ]
      have h1u_split : (1 - u) ^ (m - 1 - k.1) = (1 - u) ^ (m - 1 - k.1 - 1) * (1 - u) := by
        have : m - 1 - k.1 = (m - 1 - k.1 - 1) + 1 := by omega
        nth_rw 1 [this]
        rw [pow_succ]
      rw [hpow_u, hpow_1u, hsub_r, hk_split, h1u_split]
      ring

/-- Boundedness on `(0, 1)` of the derivative `\psi_k` of the `k`-th Bernstein basis polynomial. -/
private theorem abs_bernsteinDeriv_le {m : ℕ} (hm : 2 ≤ m) (k : Fin m) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    |(k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
        (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
          ((k.1 : ℝ) - ((m : ℝ) - 1) * u))| ≤
      (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * (2 * (m : ℝ)) := by
  have hk_lt := k.isLt
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  have hc_nonneg : 0 ≤ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hc_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  by_cases hk0 : k.1 = 0
  · have hpow_u : u ^ ((k.1 : ℝ) - 1) = u⁻¹ := by
      rw [hk0, Nat.cast_zero, zero_sub, Real.rpow_neg_one]
    have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u) ^ (m - 2) := by
      have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 - k.1 := by
        rw [hk0, Nat.cast_sub hm]
        push_cast
        ring
      rw [← hcast, Real.rpow_natCast]
    rw [hpow_u, hpow_1u, hk0]
    simp only [Nat.cast_zero]
    have hsimp : u⁻¹ * (1 - u) ^ (m - 2) * ((0 : ℝ) - ((m : ℝ) - 1) * u) =
        -((m : ℝ) - 1) * (1 - u) ^ (m - 2) := by
      field_simp [hu0]
      ring
    rw [hsimp, abs_mul, abs_neg, abs_of_nonneg (by linarith),
      abs_of_nonneg (pow_nonneg (by linarith [hu.2]) _)]
    have hp : (1 - u) ^ (m - 2) ≤ 1 := pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
    nlinarith
  · by_cases hklast : k.1 = m - 1
    · have hpow_u : u ^ ((k.1 : ℝ) - 1) = u ^ (k.1 - 1) := by
        have hnat : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [← hnat, Real.rpow_natCast]
      have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u)⁻¹ := by
        have hneg1 : ((m : ℝ) - 2 - k.1) = -1 := by
          have : (k.1 : ℝ) = (m : ℝ) - 1 := by
            rw [hklast, Nat.cast_sub (by omega)]
            ring
          linarith
        rw [hneg1, Real.rpow_neg_one]
      have hklast_r : (k.1 : ℝ) = (m : ℝ) - 1 := by
        rw [hklast, Nat.cast_sub (by omega)]
        ring
      rw [hpow_u, hpow_1u, hklast_r]
      have hsimp : u ^ (k.1 - 1) * (1 - u)⁻¹ * (((m : ℝ) - 1) - ((m : ℝ) - 1) * u) =
          ((m : ℝ) - 1) * u ^ (k.1 - 1) := by
        field_simp [hu1]
      rw [hsimp, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (pow_nonneg hu.1.le _)]
      have hp : u ^ (k.1 - 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
      nlinarith
    · have hpow_u : u ^ ((k.1 : ℝ) - 1) = u ^ (k.1 - 1) := by
        have hnat : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [← hnat, Real.rpow_natCast]
      have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u) ^ (m - 2 - k.1) := by
        have hcast : ((m - 2 - k.1 : ℕ) : ℝ) = (m : ℝ) - 2 - k.1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hm]
          push_cast
          ring
        rw [← hcast, Real.rpow_natCast]
      rw [hpow_u, hpow_1u, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _),
        abs_of_nonneg (pow_nonneg (by linarith [hu.2]) _)]
      have hp1 : u ^ (k.1 - 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
      have hp2 : (1 - u) ^ (m - 2 - k.1) ≤ 1 :=
        pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
      have habs : |(k.1 : ℝ) - ((m : ℝ) - 1) * u| ≤ 2 * (m : ℝ) := by
        rw [abs_le]
        have hk_le : (k.1 : ℝ) ≤ m := Nat.cast_le.mpr hk_lt.le
        constructor <;> nlinarith [hu.1, hu.2]
      calc
        u ^ (k.1 - 1) * (1 - u) ^ (m - 2 - k.1) * |(k.1 : ℝ) - ((m : ℝ) - 1) * u| ≤
          1 * 1 * (2 * (m : ℝ)) := by
          gcongr
          exact pow_nonneg (by linarith [hu.2]) _
        _ = 2 * (m : ℝ) := by ring

/-- Fubini integration-by-parts identity on `(0, 1)` connecting `(u - L(u)) \phi_k'(u)` to
`(Q_\nu(u) / \mu - 1) \phi_k(u)`. -/
private theorem setIntegral_sub_lorenzCurve_mul_bernsteinDeriv {m : ℕ} (hm : 2 ≤ m)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hint : Integrable id ν) (hμ : ∫ x, x ∂ν ≠ 0)
    (k : Fin m) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
      (u - lorenzCurve ν u) *
        ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
          (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
            ((k.1 : ℝ) - ((m : ℝ) - 1) * u))) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((ν.quantile u / ∫ x, x ∂ν) - 1) *
          ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
            u ^ k.1 * (1 - u) ^ (m - 1 - k.1)) := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hU_fin : IsFiniteMeasure U := ⟨by simp [U]⟩
  let f : ℝ → ℝ := fun t ↦ 1 - ν.quantile t / ∫ x, x ∂ν
  let φ : ℝ → ℝ := fun u ↦ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
    u ^ k.1 * (1 - u) ^ (m - 1 - k.1)
  let ψ : ℝ → ℝ := fun u ↦ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
    (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
      ((k.1 : ℝ) - ((m : ℝ) - 1) * u))
  have hf_int : Integrable f U := by
    have hq : Integrable ν.quantile U := (ν.integrableOn_quantile_iff).mpr hint
    exact (integrable_const (1 : ℝ)).sub (hq.div_const _)
  have hψ_meas : Measurable ψ := by
    unfold ψ
    fun_prop
  have hψ_bdd : ∀ᵐ u ∂U, ‖ψ u‖ ≤ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * (2 * (m : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact abs_bernsteinDeriv_le hm k hu
  have hψ_int : Integrable ψ U :=
    (integrable_const _).mono' hψ_meas.aestronglyMeasurable hψ_bdd
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let F : ℝ × ℝ → ℝ := S.indicator fun p : ℝ × ℝ ↦ f p.1 * ψ p.2
  have hF_int : Integrable F (U.prod U) :=
    (hf_int.mul_prod hψ_int).indicator hS_meas
  have hinner_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      u - lorenzCurve ν u = ∫ t, S.indicator (fun p : ℝ × ℝ ↦ f p.1) (t, u) ∂U := by
    intro u hu
    have hIoo_eq : Set.Ioo (0 : ℝ) u = Set.Ioo (0 : ℝ) 1 ∩ Set.Iio u := by
      ext t
      simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
      constructor
      · rintro ⟨ht0, htu⟩; exact ⟨⟨ht0, htu.trans hu.2⟩, htu⟩
      · rintro ⟨⟨ht0, _⟩, htu⟩; exact ⟨ht0, htu⟩
    have hsub_int : ∫ t in Set.Ioo (0 : ℝ) u, f t = u - lorenzCurve ν u := by
      have hq_u : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) u) :=
        ((ν.integrableOn_quantile_iff).mpr hint).mono_set
          (Set.Ioo_subset_Ioo_right hu.2.le)
      have hfin_u : volume (Set.Ioo (0 : ℝ) u) ≠ ⊤ :=
        (measure_Ioo_lt_top (a := (0 : ℝ)) (b := u)).ne
      rw [integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := hfin_u)) (hq_u.div_const _),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hu.1.le, smul_eq_mul, mul_one, lorenzCurve_apply,
        integral_div, div_eq_mul_one_div, mul_comm]
    rw [← hsub_int, hIoo_eq, Set.inter_comm, ← Measure.restrict_restrict measurableSet_Iio]
    exact (integral_indicator measurableSet_Iio).symm
  have hlhs : ∫ u, (u - lorenzCurve ν u) * ψ u ∂U = ∫ p, F p ∂(U.prod U) := by
    rw [MeasureTheory.integral_prod F hF_int]
    have hswap : ∫ t, ∫ u, F (t, u) ∂U ∂U = ∫ u, ∫ t, F (t, u) ∂U ∂U :=
      MeasureTheory.integral_integral_swap hF_int
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hinner_u u hu, ← integral_mul_const]
    congr 1
    ext t
    by_cases htu : t < u <;> simp [F, S, htu]
  have hinner_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u, F (t, u) ∂U = f t * (φ 1 - φ t) := by
    intro t ht
    have hIoo_eq : Set.Ioo t 1 = Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi t := by
      ext u
      simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨htu, hu1⟩; exact ⟨⟨ht.1.trans htu, hu1⟩, htu⟩
      · rintro ⟨⟨_, hu1⟩, htu⟩; exact ⟨htu, hu1⟩
    have hpull : (fun u : ℝ ↦ F (t, u)) =
        fun u : ℝ ↦ f t * (Set.Ioi t).indicator ψ u := by
      ext u
      by_cases htu : t < u <;> simp [F, S, htu]
    rw [hpull, integral_const_mul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm, ← hIoo_eq,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le]
    congr 1
    have hφ_cont : Continuous φ := by
      unfold φ
      fun_prop
    have hderiv : ∀ x ∈ Set.Ioo t 1, HasDerivAt φ (ψ x) x := fun x hx ↦
      hasDerivAt_bernsteinBasis hm k ⟨ht.1.trans hx.1, hx.2⟩
    have hint_ψ : IntervalIntegrable ψ volume t 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le]
      have hψ_on : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume := hψ_int
      exact hψ_on.mono_set (Set.Ioo_subset_Ioo ht.1.le le_rfl)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.2
      hderiv hint_ψ (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hrhs : ∫ p, F p ∂(U.prod U) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ((ν.quantile t / ∫ x, x ∂ν) - 1) * φ t := by
    rw [MeasureTheory.integral_prod F hF_int]
    have hcongr : (fun t : ℝ ↦ ∫ u, F (t, u) ∂U) =ᵐ[U]
        fun t : ℝ ↦ f t * φ 1 + ((ν.quantile t / ∫ x, x ∂ν) - 1) * φ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hinner_t t ht]
      dsimp [f]
      ring
    have h1 : Integrable (fun t : ℝ ↦ f t * φ 1) U := hf_int.mul_const (φ 1)
    have h2 : Integrable (fun t : ℝ ↦ ((ν.quantile t / ∫ x, x ∂ν) - 1) * φ t) U := by
      have heq : (fun t : ℝ ↦ ((ν.quantile t / ∫ x, x ∂ν) - 1) * φ t) =
          fun t : ℝ ↦ φ t * (-f t) := by
        ext t
        dsimp [f]
        ring
      rw [heq]
      refine hf_int.neg.bdd_mul (c := (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ))
        (by unfold φ; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp [φ]
      have hc_nonneg : 0 ≤ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by positivity
      have hp1 : t ^ k.1 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      have hp2 : (1 - t) ^ (m - 1 - k.1) ≤ 1 :=
        pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      have hφ_nonneg :
          0 ≤ (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * t ^ k.1 * (1 - t) ^ (m - 1 - k.1) :=
        mul_nonneg (mul_nonneg hc_nonneg (pow_nonneg ht.1.le _))
          (pow_nonneg (by linarith [ht.2]) _)
      rw [abs_of_nonneg hφ_nonneg]
      calc
        (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * t ^ k.1 * (1 - t) ^ (m - 1 - k.1) ≤
          (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) * 1 * 1 := by
          gcongr
          exact pow_nonneg (by linarith [ht.2]) _
        _ = (k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) := by ring
    rw [integral_congr_ae hcongr, integral_add h1 h2, integral_mul_const]
    have hf_zero : ∫ t, f t ∂U = 0 := by
      have hq : Integrable ν.quantile U := (ν.integrableOn_quantile_iff).mpr hint
      dsimp [f]
      rw [integral_sub (integrable_const (1 : ℝ)) (hq.div_const _), integral_const,
        integral_div, ν.setIntegral_quantile_eq_integral, div_self hμ]
      simp [U]
    rw [hf_zero, zero_mul, zero_add]
  exact hlhs.trans hrhs

/-- **Lorenz integration-by-parts representation** (Section 3): for `m \ge 2`, zero-sum weights
`a`, and `\mu \ne 0`, `I_m(\nu)` equals `(1 / m) \sum_{k=0}^{m-1} a_k` times the integral of
`(u - L(u)) (k + 1) \binom{m}{k+1} u^{k-1} (1 - u)^{m - 2 - k} (k - (m - 1) u)` on `(0, 1)`. -/
theorem linearOrderStatIndex_eq_lorenz_ibp {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha : IsZeroSumWeights a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (hμ : ∫ x, x ∂ν ≠ 0) :
    linearOrderStatIndex a ν =
      (1 / (m : ℝ)) * ∑ k : Fin m, a k *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (u - lorenzCurve ν u) *
            ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
              (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
                ((k.1 : ℝ) - ((m : ℝ) - 1) * u))) := by
  rw [linearOrderStatIndex_eq_lorenz_deriv ha hint]
  simp_rw [setIntegral_sub_lorenzCurve_mul_bernsteinDeriv hm hint hμ]

/-- Integrability of `u - lorenzCurve ν u` on `(0, 1)` when `ν` has finite first moment. -/
private theorem integrableOn_sub_lorenzCurve {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) :
    IntegrableOn (fun u : ℝ ↦ u - lorenzCurve ν u) (Set.Ioo (0 : ℝ) 1) := by
  have hq : IntervalIntegrable ν.quantile volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (ν.integrableOn_quantile_iff).mpr hint
  have hcont : ContinuousOn
      (fun u : ℝ ↦ u - (1 / ∫ x, x ∂ν) * ∫ t in (0 : ℝ)..u, ν.quantile t) (Set.Icc 0 1) := by
    have hprim : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, ν.quantile t) (Set.Icc 0 1) := by
      have hq' : IntegrableOn ν.quantile (Set.uIcc 0 1) volume := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
      simpa [Set.uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hq'
    exact continuousOn_id.sub (continuousOn_const.mul hprim)
  refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun u hu ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [lorenzCurve_apply, intervalIntegral.integral_of_le hu.1.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Expansion of the `k`-th interior (`k < m - 1`) Lorenz-IBP integral in terms of Aaberge
Lorenz measures `D_n(\nu)`. -/
private theorem setIntegral_aaberge_interior {m : ℕ} (hm : 2 ≤ m) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable id ν) {k : Fin m} (hk : k.1 < m - 1) :
    (Nat.choose (m - 1) k.1 : ℝ) *
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (u - lorenzCurve ν u) *
          (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
            ((k.1 : ℝ) - ((m : ℝ) - 1) * u)) =
      (Nat.choose (m - 1) k.1 : ℝ) *
        ∑ r ∈ Finset.range (m - 1 - k.1),
          (Nat.choose (m - 2 - k.1) r : ℝ) * (-1 : ℝ) ^ (m - 2 - k.1 - r) *
            (((k.1 : ℝ) / ((m : ℝ) - 1 - r)) * aabergeLorenzMeasure ν (m - 2 - r) -
              (((m : ℝ) - 1) / ((m : ℝ) - r)) * aabergeLorenzMeasure ν (m - 1 - r)) := by
  congr 1
  let d : ℕ := m - 2 - k.1
  have hd_succ : m - 1 - k.1 = d + 1 := by omega
  have hbinom : ∀ u : ℝ,
      (1 - u) ^ d =
        ∑ r ∈ Finset.range (d + 1),
          (Nat.choose d r : ℝ) * (-1 : ℝ) ^ (d - r) * u ^ (d - r) := by
    intro u
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hneg : (-u) ^ (d - r) = (-1 : ℝ) ^ (d - r) * u ^ (d - r) := neg_pow u (d - r)
    simp only [one_pow, hneg]
    ring
  have hpoint : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (u - lorenzCurve ν u) *
        (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
          ((k.1 : ℝ) - ((m : ℝ) - 1) * u)) =
      ∑ r ∈ Finset.range (m - 1 - k.1),
        (Nat.choose (m - 2 - k.1) r : ℝ) * (-1 : ℝ) ^ (m - 2 - k.1 - r) *
          ((k.1 : ℝ) * ((u - lorenzCurve ν u) * u ^ (m - 3 - r)) -
            ((m : ℝ) - 1) * ((u - lorenzCurve ν u) * u ^ (m - 2 - r))) := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - k.1) = (1 - u) ^ d := by
      have hcast : (d : ℝ) = (m : ℝ) - 2 - k.1 := by
        dsimp [d]
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm]
        push_cast
        ring
      rw [← hcast, Real.rpow_natCast]
    rw [hpow_1u, hbinom u, hd_succ, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow_split : u ^ ((k.1 : ℝ) - 1) * u ^ (d - r) * ((k.1 : ℝ) - ((m : ℝ) - 1) * u) =
        (k.1 : ℝ) * u ^ (m - 3 - r) - ((m : ℝ) - 1) * u ^ (m - 2 - r) := by
      by_cases hk0 : k.1 = 0
      · have h0 : u ^ ((k.1 : ℝ) - 1) = u⁻¹ := by
          rw [hk0, Nat.cast_zero, zero_sub, Real.rpow_neg_one]
        have hd0 : d - r = m - 2 - r := by dsimp [d]; omega
        rw [h0, hd0, hk0]
        simp only [Nat.cast_zero, zero_mul, zero_sub, mul_neg]
        field_simp [hu0]
      · have hpos : u ^ ((k.1 : ℝ) - 1) = u ^ (k.1 - 1) := by
          have hnat : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]
            ring
          rw [← hnat, Real.rpow_natCast]
        have he1 : (k.1 - 1) + (d - r) = m - 3 - r := by dsimp [d]; omega
        have he2 : (m - 3 - r) + 1 = m - 2 - r := by omega
        have hstep : u ^ (m - 3 - r) * (((m : ℝ) - 1) * u) =
            ((m : ℝ) - 1) * (u ^ (m - 3 - r) * u) := by ring
        rw [hpos, mul_sub, ← pow_add, he1, hstep, ← pow_succ, he2, mul_comm (u ^ (m - 3 - r))]
    calc
      (u - lorenzCurve ν u) *
          (u ^ ((k.1 : ℝ) - 1) *
            ((Nat.choose d r : ℝ) * (-1 : ℝ) ^ (d - r) * u ^ (d - r)) *
            ((k.1 : ℝ) - ((m : ℝ) - 1) * u)) =
        (Nat.choose d r : ℝ) * (-1 : ℝ) ^ (d - r) *
          ((u - lorenzCurve ν u) *
            (u ^ ((k.1 : ℝ) - 1) * u ^ (d - r) * ((k.1 : ℝ) - ((m : ℝ) - 1) * u))) := by ring
      _ = (Nat.choose d r : ℝ) * (-1 : ℝ) ^ (d - r) *
          ((u - lorenzCurve ν u) *
            ((k.1 : ℝ) * u ^ (m - 3 - r) - ((m : ℝ) - 1) * u ^ (m - 2 - r))) := by
        rw [hpow_split]
      _ = (Nat.choose d r : ℝ) * (-1 : ℝ) ^ (d - r) *
          ((k.1 : ℝ) * ((u - lorenzCurve ν u) * u ^ (m - 3 - r)) -
            ((m : ℝ) - 1) * ((u - lorenzCurve ν u) * u ^ (m - 2 - r))) := by ring
  have hint_lorenz := integrableOn_sub_lorenzCurve hint
  have hint_pow : ∀ p : ℕ,
      IntegrableOn (fun u : ℝ ↦ (u - lorenzCurve ν u) * u ^ p) (Set.Ioo (0 : ℝ) 1) := by
    intro p
    have hmul : IntegrableOn (fun u : ℝ ↦ u ^ p * (u - lorenzCurve ν u)) (Set.Ioo (0 : ℝ) 1) := by
      refine hint_lorenz.bdd_mul (c := 1) (continuous_pow p).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (pow_nonneg hu.1.le p)]
      exact pow_le_one₀ hu.1.le hu.2.le
    simpa [mul_comm] using hmul
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint,
    integral_finsetSum (Finset.range (m - 1 - k.1))
      (f := fun r u ↦ (Nat.choose (m - 2 - k.1) r : ℝ) * (-1 : ℝ) ^ (m - 2 - k.1 - r) *
        ((k.1 : ℝ) * ((u - lorenzCurve ν u) * u ^ (m - 3 - r)) -
          ((m : ℝ) - 1) * ((u - lorenzCurve ν u) * u ^ (m - 2 - r))))
      fun r _ ↦ (((hint_pow (m - 3 - r)).const_mul (k.1 : ℝ)).sub
        ((hint_pow (m - 2 - r)).const_mul ((m : ℝ) - 1))).const_mul _]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < m - 1 - k.1 := Finset.mem_range.mp hr
  rw [integral_const_mul, integral_sub ((hint_pow (m - 3 - r)).const_mul _)
    ((hint_pow (m - 2 - r)).const_mul _), integral_const_mul, integral_const_mul]
  congr 1
  have hterm2 :
      ((m : ℝ) - 1) * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) * u ^ (m - 2 - r) =
        (((m : ℝ) - 1) / ((m : ℝ) - r)) * aabergeLorenzMeasure ν (m - 1 - r) := by
    have hidx : m - 1 - r - 1 = m - 2 - r := by omega
    have hcast : ((m - 1 - r : ℕ) : ℝ) + 1 = (m : ℝ) - r := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have hne : (m : ℝ) - r ≠ 0 := by
      rw [← hcast]
      positivity
    rw [aabergeLorenzMeasure_apply, hidx, hcast]
    field_simp [hne]
  have hterm1 :
      (k.1 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (u - lorenzCurve ν u) * u ^ (m - 3 - r) =
        ((k.1 : ℝ) / ((m : ℝ) - 1 - r)) * aabergeLorenzMeasure ν (m - 2 - r) := by
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · have hidx : m - 2 - r - 1 = m - 3 - r := by omega
      have hcast : ((m - 2 - r : ℕ) : ℝ) + 1 = (m : ℝ) - 1 - r := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm]
        push_cast
        ring
      have hne : (m : ℝ) - 1 - r ≠ 0 := by
        rw [← hcast]
        positivity
      rw [aabergeLorenzMeasure_apply, hidx, hcast]
      field_simp [hne]
  rw [hterm1, hterm2]

/-- **Aaberge Lorenz-measure expansion** (Section 3, corrected with the `k = m - 1`
boundary term): for `m \ge 2`, zero-sum weights `a`, and `\mu \ne 0`,
`I_m(\nu)` expands in terms of the Aaberge Lorenz measures `D_n(\nu)` as the sum over
`0 \le k \le m - 2` of the binomial Aaberge combination plus the `k = m - 1` boundary term
`a_{m-1} ((m - 1) / m) D_{m-1}(\nu)`. -/
theorem linearOrderStatIndex_eq_aabergeLorenzMeasure {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha : IsZeroSumWeights a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (hμ : ∫ x, x ∂ν ≠ 0) :
    linearOrderStatIndex a ν =
      (∑ k ∈ (Finset.univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩,
        a k * (Nat.choose (m - 1) k.1 : ℝ) *
          ∑ r ∈ Finset.range (m - 1 - k.1),
            (Nat.choose (m - 2 - k.1) r : ℝ) * (-1 : ℝ) ^ (m - 2 - k.1 - r) *
              (((k.1 : ℝ) / ((m : ℝ) - 1 - r)) * aabergeLorenzMeasure ν (m - 2 - r) -
                (((m : ℝ) - 1) / ((m : ℝ) - r)) * aabergeLorenzMeasure ν (m - 1 - r))) +
        a ⟨m - 1, by omega⟩ * (((m : ℝ) - 1) / (m : ℝ)) * aabergeLorenzMeasure ν (m - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [linearOrderStatIndex_eq_lorenz_ibp hm ha hint hμ]
  let ilast : Fin m := ⟨m - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast), mul_add, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ ilast := (Finset.mem_erase.mp hk).1
    have hk_lt : k.1 < m - 1 := by
      have hk1 := k.isLt
      have hval : k.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hcoeff : (1 / (m : ℝ)) * ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ)) =
        (Nat.choose (m - 1) k.1 : ℝ) := by
      rw [choose_sub_one_eq_div_mul_choose k]
      field_simp [hm0]
    calc
      (1 / (m : ℝ)) * (a k * ∫ u in Set.Ioo (0 : ℝ) 1,
          (u - lorenzCurve ν u) *
            ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
              (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
                ((k.1 : ℝ) - ((m : ℝ) - 1) * u)))) =
        a k * ((Nat.choose (m - 1) k.1 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (u - lorenzCurve ν u) *
            (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
              ((k.1 : ℝ) - ((m : ℝ) - 1) * u))) := by
        have hint_pull :
            ∫ u in Set.Ioo (0 : ℝ) 1,
              (u - lorenzCurve ν u) *
                ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ) *
                  (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
                    ((k.1 : ℝ) - ((m : ℝ) - 1) * u))) =
            ((k.1 + 1 : ℝ) * (Nat.choose m (k.1 + 1) : ℝ)) *
              ∫ u in Set.Ioo (0 : ℝ) 1,
                (u - lorenzCurve ν u) *
                  (u ^ ((k.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - k.1) *
                    ((k.1 : ℝ) - ((m : ℝ) - 1) * u)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          ring
        rw [hint_pull, mul_left_comm (1 / (m : ℝ)) (a k)]
        congr 1
        rw [← mul_assoc, hcoeff]
      _ = a k * (Nat.choose (m - 1) k.1 : ℝ) *
            ∑ r ∈ Finset.range (m - 1 - k.1),
              (Nat.choose (m - 2 - k.1) r : ℝ) * (-1 : ℝ) ^ (m - 2 - k.1 - r) *
                (((k.1 : ℝ) / ((m : ℝ) - 1 - r)) * aabergeLorenzMeasure ν (m - 2 - r) -
                  (((m : ℝ) - 1) / ((m : ℝ) - r)) * aabergeLorenzMeasure ν (m - 1 - r)) := by
        rw [setIntegral_aaberge_interior hm hint hk_lt, mul_assoc]
  · have hlast_k : ilast.1 = m - 1 := rfl
    have hsucc_m : ilast.1 + 1 = m := by dsimp [ilast]; omega
    have hchoose_last : Nat.choose m (ilast.1 + 1) = 1 := by
      rw [hsucc_m, Nat.choose_self]
    have hcoeff_last : (ilast.1 + 1 : ℝ) * (Nat.choose m (ilast.1 + 1) : ℝ) = (m : ℝ) := by
      rw [hchoose_last, Nat.cast_one, mul_one]
      exact_mod_cast hsucc_m
    have hcongr_last :
        (fun u : ℝ ↦ (u - lorenzCurve ν u) *
          ((ilast.1 + 1 : ℝ) * (Nat.choose m (ilast.1 + 1) : ℝ) *
            (u ^ ((ilast.1 : ℝ) - 1) * (1 - u) ^ ((m : ℝ) - 2 - ilast.1) *
              ((ilast.1 : ℝ) - ((m : ℝ) - 1) * u)))) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u : ℝ ↦ ((m : ℝ) * ((m : ℝ) - 1)) * ((u - lorenzCurve ν u) * u ^ (m - 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
      have hilast_r : (ilast.1 : ℝ) = (m : ℝ) - 1 := by
        rw [hlast_k, Nat.cast_sub (by omega)]
        ring
      have hpow_u : u ^ ((ilast.1 : ℝ) - 1) = u ^ (m - 2) := by
        have hcast2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub hm
        have hcast : ((m - 2 : ℕ) : ℝ) = (ilast.1 : ℝ) - 1 := by
          rw [hcast2, hilast_r]
          ring
        rw [← hcast, Real.rpow_natCast]
      have hpow_1u : (1 - u) ^ ((m : ℝ) - 2 - ilast.1) = (1 - u)⁻¹ := by
        have hneg1 : ((m : ℝ) - 2 - ilast.1) = -1 := by linarith
        rw [hneg1, Real.rpow_neg_one]
      rw [hcoeff_last, hpow_u, hpow_1u, hilast_r]
      have hcancel : (1 - u)⁻¹ * (((m : ℝ) - 1) - ((m : ℝ) - 1) * u) = (m : ℝ) - 1 := by
        field_simp [hu1]
      calc
        (u - lorenzCurve ν u) *
            ((m : ℝ) * (u ^ (m - 2) * (1 - u)⁻¹ * (((m : ℝ) - 1) - ((m : ℝ) - 1) * u))) =
          (u - lorenzCurve ν u) *
            ((m : ℝ) * (u ^ (m - 2) * ((1 - u)⁻¹ * (((m : ℝ) - 1) - ((m : ℝ) - 1) * u)))) := by
          ring
        _ = (u - lorenzCurve ν u) * ((m : ℝ) * (u ^ (m - 2) * ((m : ℝ) - 1))) := by
          rw [hcancel]
        _ = ((m : ℝ) * ((m : ℝ) - 1)) * ((u - lorenzCurve ν u) * u ^ (m - 2)) := by ring
    have hidx : m - 1 - 1 = m - 2 := by omega
    have hcast_m : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [integral_congr_ae hcongr_last, integral_const_mul, aabergeLorenzMeasure_apply,
      hidx, hcast_m]
    field_simp [hm0]
    ring

end Papers.arxiv_2602_14861
