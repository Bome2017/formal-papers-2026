module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_14008.SubtreeDispersion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Portmanteau
import PaperLib.Probability.Exchangeability.BinaryPolya
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Almost-Sure Non-Compact Support of the Recursive Limit for General Unbounded Kernels

This module formalizes the general unbounded-kernel and $K = N(0, 1)$ recursive non-compactness
statement from Section 2 (line 166) of T. Hilbert, *Predictive Inference via Kernel Density
Estimates* (`arXiv:2605.14008v1`):
> "The same result holds for $K = N(0, 1)$, albeit with more tedious details since the
> descendants of $\tilde{X}_n$ are no longer strictly greater than $\tilde{X}_n$."

We prove this for every probability measure $K$ on any finite-dimensional real inner product space
$E$ satisfying $\int \|y\|\,dK(y) < \infty$ and $K(\{y \in E : r < \|y\|\}) > 0$ for all
$r \in \mathbb{R}$, and specialize the result to the standard Gaussian kernel $K = N(0, 1)$ on
$\mathbb{R}$. All results are proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2605_14008.ae_not_compactSupport_recursiveLimitMeasure_of_unbounded` and
  `Papers.arxiv_2605_14008.prob_not_compactSupport_recursiveLimitMeasure_of_unbounded_eq_one`:
  if $\int \|y\|\,dK(y) < \infty$, $K(\{y : r < \|y\|\}) > 0$ for every $r \in \mathbb{R}$, and
  $0 < h_n \le C n^{-\delta}$ ($\delta > 0$), then almost surely every compact set
  $V \subseteq E$ satisfies $\tilde{P}(\omega)(V^c) \ne 0$ and $\tilde{P}(\omega)(V) \ne 1$.
- `Papers.arxiv_2605_14008.gaussian_recursive_not_compactSupport` and
  `Papers.arxiv_2605_14008.gaussian_recursive_not_compactSupport_canonical`:
  concrete instantiation for $K = N(0, 1)$ (`ProbabilityTheory.gaussianReal 0 1`) and
  $h_n = n^{-\delta}$ ($\delta > 0$).

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 2 (line 166): `ae_not_compactSupport_recursiveLimitMeasure_of_unbounded`,
    `prob_not_compactSupport_recursiveLimitMeasure_of_unbounded_eq_one`,
    `gaussian_recursive_not_compactSupport`, `gaussian_recursive_not_compactSupport_canonical`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal symmDiff

namespace Papers.arxiv_2605_14008

/-! ## Section 1: Fatou Bound, $\mathrm{Beta}(1, n - 1)$ Tail Bound, and Future Good Event -/

section FutureGoodEvent

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def subtreeDispAvgLiminf [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal (subtreeDispAvg h Y M n m ω)) atTop

omit mΩ in
private lemma measurable_subtreeDispAvgLiminf_futureSigma
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    Measurable[futureSigma Y M n] (subtreeDispAvgLiminf h Y M n) := by
  let _ : MeasurableSpace Ω := futureSigma Y M n
  exact Measurable.liminf fun m ↦
    ENNReal.measurable_ofReal.comp (measurable_subtreeDispAvg_futureSigma h Y M n m)

private lemma measureReal_subtreeDispAvgLiminf_ge_le
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {K : Measure E}
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω : Ω | ENNReal.ofReal (1 / (2 * (n : ℝ))) ≤
        subtreeDispAvgLiminf h Y M n ω} ≤
      2 * tailBandwidthBound K h n := by
  have hmeas_seq : ∀ m : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (subtreeDispAvg h Y M n m ω)) :=
    fun m ↦ ENNReal.measurable_ofReal.comp
      ((measurable_subtreeDispAvg_futureSigma h Y M n m).mono
        (futureSigma_le hY_meas hM_meas n) le_rfl)
  have hfatou :
      ∫⁻ ω, subtreeDispAvgLiminf h Y M n ω ∂P ≤
        Filter.liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal (subtreeDispAvg h Y M n m ω) ∂P) atTop :=
    MeasureTheory.lintegral_liminf_le hmeas_seq
  have hlint_le : ∀ m : ℕ,
      ∫⁻ ω, ENNReal.ofReal (subtreeDispAvg h Y M n m ω) ∂P ≤
        ENNReal.ofReal (tailBandwidthBound K h n / (n : ℝ)) := by
    intro m
    have hint_m := integrable_subtreeDispAvg h hM_meas hY_law hK_int hn m
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m
      (ae_of_all _ fun ω ↦ subtreeDispAvg_nonneg hh_nonneg Y M hn m ω)]
    exact ENNReal.ofReal_le_ofReal
      (integral_subtreeDispAvg_le hδ hh_nonneg hh_le hK_int hY_meas hM_meas hY_indep hM_indep
        hYM_indep hY_law hM_law hn m)
  have hliminf_le :
      Filter.liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal (subtreeDispAvg h Y M n m ω) ∂P) atTop ≤
        ENNReal.ofReal (tailBandwidthBound K h n / (n : ℝ)) :=
    Filter.liminf_le_of_frequently_le' (Eventually.of_forall hlint_le).frequently
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * (n : ℝ)))
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  have hmarkov : c * P {ω : Ω | c ≤ subtreeDispAvgLiminf h Y M n ω} ≤
      ENNReal.ofReal (tailBandwidthBound K h n / (n : ℝ)) :=
    (mul_meas_ge_le_lintegral₀
      ((measurable_subtreeDispAvgLiminf_futureSigma h Y M n).mono
        (futureSigma_le hY_meas hM_meas n) le_rfl).aemeasurable c).trans
      (hfatou.trans hliminf_le)
  have hprod_eq : ENNReal.ofReal (tailBandwidthBound K h n / (n : ℝ)) =
      c * ENNReal.ofReal (2 * tailBandwidthBound K h n) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hn_ne]
  rw [hprod_eq] at hmarkov
  have hP_le : P {ω : Ω | c ≤ subtreeDispAvgLiminf h Y M n ω} ≤
      ENNReal.ofReal (2 * tailBandwidthBound K h n) :=
    (ENNReal.mul_le_mul_iff_right hc_pos.ne' ENNReal.ofReal_ne_top).mp hmarkov
  rw [measureReal_def]
  have htail_nonneg : 0 ≤ tailBandwidthBound K h n := by
    have h0_le : 0 ≤ tailBandwidthBound K h n / (n : ℝ) :=
      (integral_nonneg fun ω ↦ subtreeDispAvg_nonneg hh_nonneg Y M hn 0 ω).trans
        (integral_subtreeDispAvg_le hδ hh_nonneg hh_le hK_int hY_meas hM_meas hY_indep hM_indep
          hYM_indep hY_law hM_law hn 0)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_mul_cancel₀ _ hn_ne] using mul_nonneg h0_le (Nat.cast_nonneg n)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) htail_nonneg) hP_le

private lemma betaMeasure_one_sub_one_Ici_ge {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 3 ≤
      (ProbabilityTheory.betaMeasure 1 ((n - 1 : ℕ) : ℝ)).real (Set.Ici (1 / (n : ℝ))) := by
  set b : ℝ := ((n - 1 : ℕ) : ℝ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hind_eq :
      (ProbabilityTheory.betaMeasure 1 b).real (Set.Ici (1 / (n : ℝ))) =
        ∫ x, (Set.Ici (1 / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x
          ∂(ProbabilityTheory.betaMeasure 1 b) := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one]
  rw [hind_eq,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one hb_pos,
    ProbabilityTheory.beta_one_left hb_pos, one_div_one_div, smul_eq_mul]
  have h1n_lt : 1 / (n : ℝ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (by omega : 1 < n)
  have h1n_pos : 0 < 1 / (n : ℝ) := by positivity
  have hintegrand : Set.EqOn
      (fun x : ℝ ↦ (x ^ ((1 : ℝ) - 1) * (1 - x) ^ (b - 1)) •
        (Set.Ici (1 / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x)
      (fun x : ℝ ↦ (Set.Ico (1 / (n : ℝ)) 1).indicator (fun t ↦ (1 - t) ^ (n - 2)) x)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    simp only [sub_self, Real.rpow_zero, one_mul, smul_eq_mul]
    have hb2 : b - 1 = ((n - 2 : ℕ) : ℝ) := by
      have hcast : b = (n : ℝ) - 1 := by
        dsimp [b]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      linarith
    rw [hb2, Real.rpow_natCast]
    by_cases hx_ge : 1 / (n : ℝ) ≤ x
    · rw [Set.indicator_of_mem hx_ge, Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hx_ge, hx.2⟩), mul_one]
    · rw [Set.indicator_of_notMem hx_ge,
        Set.indicator_of_notMem (fun h ↦ hx_ge (Set.mem_Ico.mp h).1), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hintegrand]
  have hset_sub : Set.Ico (1 / (n : ℝ)) 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le h1n_pos hx.1, hx.2⟩
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hset_sub,
    setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h1n_lt.le,
    ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ x ∈ Set.uIcc (1 / (n : ℝ)) 1,
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (n - 1))) (b * (1 - x) ^ (n - 2)) x := by
    intro x _
    have hpow := ((hasDerivAt_id x).const_sub 1).pow (n - 1)
    have hnat : n - 1 - 1 = n - 2 := by omega
    convert hpow.neg using 1
    · ext t; simp
    · rw [hnat]
      dsimp [b]
      ring
  have hcont : Continuous (fun x : ℝ ↦ b * (1 - x) ^ (n - 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [sub_self, zero_pow (by omega : n - 1 ≠ 0), neg_zero, zero_sub, neg_neg]
  have hinv_le : (1 - 1 / (n : ℝ))⁻¹ ≤ Real.exp (1 / b) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : b = (n : ℝ) - 1 := by
      dsimp [b]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsub_eq : 1 - 1 / (n : ℝ) = b / (n : ℝ) := by rw [hcast]; field_simp [hn_ne]
    rw [hsub_eq, inv_div]
    have hadd_eq : (n : ℝ) / b = 1 + 1 / b := by
      have hsub_ne : (n : ℝ) - 1 ≠ 0 := by rw [← hcast]; exact hb_pos.ne'
      rw [hcast]; field_simp [hsub_ne]; ring
    rw [hadd_eq, add_comm]
    exact Real.add_one_le_exp (1 / b)
  have hpow_le : ((1 - 1 / (n : ℝ))⁻¹) ^ (n - 1) ≤ (Real.exp (1 / b)) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) hinv_le (n - 1)
  have hexp_eq : (Real.exp (1 / b)) ^ (n - 1) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    change b * (1 / b) = 1
    exact mul_one_div_cancel hb_pos.ne'
  rw [hexp_eq, inv_pow] at hpow_le
  have hpos_pow : 0 < ((1 - 1 / (n : ℝ)) ^ (n - 1))⁻¹ := by
    have h0 : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr h1n_lt
    positivity
  have hexp_inv : (Real.exp 1)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
    simpa [inv_inv] using inv_anti₀ hpos_pow hpow_le
  have h3 : (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact h3.trans hexp_inv

private lemma exists_goodFutureEvent
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {K : Measure E}
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 2 ≤ n) (heta : 2 * tailBandwidthBound K h n ≤ 1 / 10) :
    ∃ (p_tilde : Ω → ℝ) (H : Set Ω),
      Measurable[futureSigma Y M n] p_tilde ∧
      MeasurableSet[futureSigma Y M n] H ∧
      (1 : ℝ) / 5 ≤ P.real H ∧
      (∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ descendantRatio M n n m ω) atTop (𝓝 (p_tilde ω))) ∧
      (∀ ω ∈ H, 1 / (n : ℝ) ≤ p_tilde ω ∧
        ∃ᶠ m in atTop, subtreeDispAvg h Y M n m ω < 1 / (2 * (n : ℝ))) := by
  have hb_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨L, hL_meas, hL_law, hL_lim⟩ :=
    PaperLib.ProbabilityTheory.exists_hasLaw_betaMeasure_tendsto_polyaUrnMeasure
      zero_lt_one hb_pos
  set p_tilde : Ω → ℝ := L ∘ descendantIndicator M n n
  have hp_future : Measurable[futureSigma Y M n] p_tilde :=
    hL_meas.comp (measurable_descendantIndicator_futureSigma Y M n n)
  have hp_meas : Measurable p_tilde := hp_future.mono (futureSigma_le hY_meas hM_meas n) le_rfl
  have hmap : P.map (descendantIndicator M n n) =
      PaperLib.ProbabilityTheory.polyaUrnMeasure 1 ((n - 1 : ℕ) : ℝ) :=
    map_descendantIndicator_eq_polyaUrnMeasure hM_meas hM_indep hM_law hn
      (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hp_law : HasLaw p_tilde (ProbabilityTheory.betaMeasure 1 ((n - 1 : ℕ) : ℝ)) P := by
    refine ⟨hp_meas.aemeasurable, ?_⟩
    rw [← Measure.map_map hL_meas (measurable_descendantIndicator hM_meas n n), hmap,
      hL_law.map_eq]
  have hp_lim :
      ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ descendantRatio M n n m ω) atTop (𝓝 (p_tilde ω)) := by
    rw [← hmap] at hL_lim
    have hpull := ae_of_ae_map (measurable_descendantIndicator hM_meas n n).aemeasurable hL_lim
    filter_upwards [hpull] with ω hω
    have hsub_atTop : Tendsto (fun m : ℕ ↦ m - n - 1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp (tendsto_sub_atTop_nat n)
    have hemp := hω.comp hsub_atTop
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hratio : Tendsto (fun m : ℕ ↦ ((m - n : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (n : ℝ) / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (by
          simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (n : ℝ)))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (max n 1)] with m hm
      have hnm : n ≤ m := (le_max_left n 1).trans hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hnm, sub_div, div_self hm_ne]
    have hcomb := hinv.add (hratio.mul hemp)
    rw [one_mul, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    have hsub_eq : (m - n - 1) + 1 = m - n := by omega
    have hmn_ne : ((m - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_ind : ((descendantCountPartial M n n (m - n) ω : ℕ) : ℝ) =
        ∑ i ∈ range (m - n),
          PaperLib.ProbabilityTheory.boolIndicator i (descendantIndicator M n n ω) := by
      rw [descendantCountPartial_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_bij (fun v _ ↦ v - (n + 1)) ?_ ?_ ?_ ?_
      · intro v hv; exact mem_range.mpr (by have := (mem_Icc.mp hv).2; omega)
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (mem_Icc.mp hv₁).1
        have h2 := (mem_Icc.mp hv₂).1
        omega
      · intro i hi
        have him := mem_range.mp hi
        exact ⟨n + 1 + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        have hv1 := (mem_Icc.mp hv).1
        have hv_eq : n + 1 + (v - (n + 1)) = v := by omega
        simp [PaperLib.ProbabilityTheory.boolIndicator_apply, descendantIndicator_apply,
          hv_eq]
    simp only [Function.comp_apply]
    rw [hsub_eq, descendantRatio_apply, Nat.cast_add, Nat.cast_one, hsum_ind]
    field_simp [hmn_ne, hm_ne]
  set A : Set Ω := {ω : Ω | 1 / (n : ℝ) ≤ p_tilde ω}
  set B : Set Ω := {ω : Ω | ENNReal.ofReal (1 / (2 * (n : ℝ))) ≤ subtreeDispAvgLiminf h Y M n ω}
  set H : Set Ω := A \ B
  have hA_future : MeasurableSet[futureSigma Y M n] A := hp_future measurableSet_Ici
  have hB_future : MeasurableSet[futureSigma Y M n] B :=
    (measurable_subtreeDispAvgLiminf_futureSigma h Y M n) measurableSet_Ici
  have hA_prob : (1 : ℝ) / 3 ≤ P.real A := by
    have hpre : A = p_tilde ⁻¹' Set.Ici (1 / (n : ℝ)) := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hp_meas measurableSet_Ici, hp_law.map_eq,
      ← measureReal_def]
    exact betaMeasure_one_sub_one_Ici_ge hn
  have hB_prob : P.real B ≤ 1 / 10 :=
    (measureReal_subtreeDispAvgLiminf_ge_le hδ hh_nonneg hh_le hK_int hY_meas hM_meas
      hY_indep hM_indep hYM_indep hY_law hM_law (by omega)).trans heta
  have hH_prob : (1 : ℝ) / 5 ≤ P.real H := by
    have hunion : P.real A ≤ P.real H + P.real B :=
      (measureReal_mono (Set.subset_sdiff_union A B) (measure_ne_top P _)).trans
        (measureReal_union_le H B)
    linarith
  refine ⟨p_tilde, H, hp_future, hA_future.diff hB_future, hH_prob, hp_lim,
    fun ω ⟨hωA, hωB⟩ ↦ ⟨hωA, ?_⟩⟩
  have hlt_enn : subtreeDispAvgLiminf h Y M n ω < ENNReal.ofReal (1 / (2 * (n : ℝ))) :=
    lt_of_not_ge hωB
  exact (Filter.frequently_lt_of_liminf_lt (h := hlt_enn)).mono fun m hm ↦
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hm

end FutureGoodEvent

/-! ## Section 2: Deterministic Portmanteau Lower Bound, Stopping, and Main Theorems -/

section NonCompactnessProof

variable {Ω E : Type*}

private lemma recursiveLimitMeasure_norm_ge_pos_of_good
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Measure E) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 2 ≤ n)
    (hh_small : ∀ i : ℕ, n ≤ i → h i * ∫ y : E, ‖y‖ ∂K ≤ 1 / 2)
    {R : ℝ} {ω : Ω} {p : ℝ}
    (hXn : R + 2 < ‖recursiveProcess h Y M n ω‖)
    (hp_ge : 1 / (n : ℝ) ≤ p)
    (hdesc_lim : Tendsto (fun m : ℕ ↦ descendantRatio M n n m ω) atTop (𝓝 p))
    (hW_freq : ∃ᶠ m in atTop, subtreeDispAvg h Y M n m ω < 1 / (2 * (n : ℝ)))
    (hconv : Tendsto (fun m : ℕ ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) m ω)
      atTop (𝓝 (recursiveLimitProbMeasure K h Y M ω))) :
    0 < recursiveLimitMeasure K h Y M ω {x : E | R ≤ ‖x‖} := by
  set F : Set E := {x : E | R ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hdesc_ev : ∀ᶠ m in atTop, 3 / (4 * (n : ℝ)) ≤ descendantRatio M n n m ω := by
    have hlt : 3 / (4 * (n : ℝ)) < p := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h34 : 3 / (4 * (n : ℝ)) < 1 / (n : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
      exact h34.trans_le hp_ge
    exact (hdesc_lim.eventually_const_lt hlt).mono fun _ h ↦ h.le
  have hfreq_all : ∃ᶠ m in atTop,
      subtreeDispAvg h Y M n m ω < 1 / (2 * (n : ℝ)) ∧
        3 / (4 * (n : ℝ)) ≤ descendantRatio M n n m ω ∧ n ≤ m :=
    hW_freq.and_eventually (hdesc_ev.and (eventually_ge_atTop n))
  have hfreq_meas : ∃ᶠ m in atTop,
      ENNReal.ofReal (1 / (8 * (n : ℝ))) ≤
        (recursivePredProbMeasure K h (recursiveProcess h Y M) m ω : Measure E) F := by
    refine hfreq_all.mono fun m ⟨hW_lt, hdesc_ge, hnm⟩ ↦ ?_
    have hm1 : 1 ≤ m := (by omega : 1 ≤ n).trans hnm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set S : Finset ℕ := Icc 1 m
    set D : Finset ℕ := S.filter (fun i ↦ ancestorAt M n i ω = n)
    set B : Finset ℕ := S.filter (fun i ↦ 1 < subtreeDispBound h Y M n i ω)
    set G_idx : Finset ℕ := D \ B
    have hD_card : D.card = 1 + descendantCountPartial M n n (m - n) ω := by
      have hD_eq := card_filter_ancestorAt_Icc M (n := n) (j := n)
        (mem_Icc.mpr ⟨by omega, le_rfl⟩) (m - n) ω
      rwa [Nat.add_sub_of_le hnm] at hD_eq
    have hD_ge : (3 / (4 * (n : ℝ))) * (m : ℝ) ≤ (D.card : ℝ) := by
      have hr : descendantRatio M n n m ω = (D.card : ℝ) / (m : ℝ) := by
        rw [descendantRatio_apply, hD_card]
      rw [hr] at hdesc_ge
      exact (le_div_iff₀ hm_pos).mp hdesc_ge
    have hB_lt : (B.card : ℝ) < (m : ℝ) / (2 * (n : ℝ)) := by
      calc (B.card : ℝ)
          = ∑ _i ∈ B, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ B, subtreeDispBound h Y M n i ω :=
            Finset.sum_le_sum fun i hi ↦ (mem_filter.mp hi).2.le
        _ ≤ ∑ i ∈ S, subtreeDispBound h Y M n i ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ ↦ subtreeDispBound_nonneg hh_nonneg Y M (by omega) i ω
        _ = (m : ℝ) * subtreeDispAvg h Y M n m ω := by
            rw [subtreeDispAvg_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
        _ < (m : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hW_lt hm_pos
        _ = (m : ℝ) / (2 * (n : ℝ)) := by ring
    have hG_ge : (1 / (4 * (n : ℝ))) * (m : ℝ) ≤ (G_idx.card : ℝ) := by
      have hsub_u : D ⊆ G_idx ∪ B := by
        rw [Finset.sdiff_union_self_eq_union]
        exact Finset.subset_union_left
      have hcard_le : D.card ≤ G_idx.card + B.card :=
        (Finset.card_le_card hsub_u).trans (Finset.card_union_le G_idx B)
      have hcast : (D.card : ℝ) ≤ (G_idx.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard_le
      have h34 : 3 / (4 * (n : ℝ)) * (m : ℝ) = 3 * ((m : ℝ) / (4 * (n : ℝ))) := by ring
      have h12 : (m : ℝ) / (2 * (n : ℝ)) = 2 * ((m : ℝ) / (4 * (n : ℝ))) := by ring
      have h14 : 1 / (4 * (n : ℝ)) * (m : ℝ) = (m : ℝ) / (4 * (n : ℝ)) := by ring
      linarith
    have hcomp_ge : ∀ i ∈ G_idx,
        (1 : ℝ) / 2 ≤ (kdeKernelComponent K (recursiveProcess h Y M i ω) (h i)).real F := by
      intro i hi
      have hiD : i ∈ D := (mem_sdiff.mp hi).1
      have hiB : i ∉ B := (mem_sdiff.mp hi).2
      have hiS : i ∈ S := (mem_filter.mp hiD).1
      have hi_anc : ancestorAt M n i ω = n := (mem_filter.mp hiD).2
      have hi_n : n ≤ i := by
        by_contra hlt
        have hle : i ≤ n := by omega
        rw [ancestorAt_of_le M hle ω] at hi_anc
        omega
      have hi_V : subtreeDispBound h Y M n i ω ≤ 1 := by
        by_contra hgt
        exact hiB (mem_filter.mpr ⟨hiS, lt_of_not_ge hgt⟩)
      have hdiff_le : ‖recursiveProcess h Y M i ω - recursiveProcess h Y M n ω‖ ≤ 1 :=
        (norm_recursiveProcess_sub_le_subtreeDispBound hh_nonneg Y M (by omega) ω hi_anc).trans
          hi_V
      have hXi_gt : R + 1 < ‖recursiveProcess h Y M i ω‖ := by
        have htri : ‖recursiveProcess h Y M n ω‖ ≤
            ‖recursiveProcess h Y M i ω‖ +
              ‖recursiveProcess h Y M i ω - recursiveProcess h Y M n ω‖ := by
          calc ‖recursiveProcess h Y M n ω‖
              = ‖recursiveProcess h Y M i ω -
                  (recursiveProcess h Y M i ω - recursiveProcess h Y M n ω)‖ := by simp
            _ ≤ ‖recursiveProcess h Y M i ω‖ +
                  ‖recursiveProcess h Y M i ω - recursiveProcess h Y M n ω‖ :=
                norm_sub_le _ _
        linarith
      have hmap_meas : Measurable (fun y : E ↦ recursiveProcess h Y M i ω + h i • y) := by
        fun_prop
      have hsub : {y : E | h i * ‖y‖ ≤ 1} ⊆
          (fun y : E ↦ recursiveProcess h Y M i ω + h i • y) ⁻¹' F := by
        intro y hy
        simp only [Set.mem_preimage, F, Set.mem_ofPred_eq]
        have hhi_nonneg : 0 ≤ h i := hh_nonneg i (by omega)
        have htri : ‖recursiveProcess h Y M i ω‖ - h i * ‖y‖ ≤
            ‖recursiveProcess h Y M i ω + h i • y‖ := by
          have hsub_norm := norm_sub_norm_le (recursiveProcess h Y M i ω) (-(h i • y))
          rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hhi_nonneg] at hsub_norm
          exact hsub_norm
        have hy_le : h i * ‖y‖ ≤ 1 := hy
        linarith
      have hK_tail : K.real {y : E | 1 < h i * ‖y‖} ≤ 1 / 2 := by
        have hsub_le : {y : E | 1 < h i * ‖y‖} ⊆ {y : E | 1 ≤ h i * ‖y‖} :=
          fun y (hy : 1 < h i * ‖y‖) ↦ le_of_lt hy
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun y ↦ mul_nonneg (hh_nonneg i (by omega)) (norm_nonneg y))
          (hK_int.const_mul (h i)) 1
        rw [one_mul, integral_const_mul] at hmarkov
        exact (measureReal_mono hsub_le (measure_ne_top K _)).trans
          (hmarkov.trans (hh_small i hi_n))
      have hK_compl : (1 : ℝ) / 2 ≤ K.real {y : E | h i * ‖y‖ ≤ 1} := by
        have hmeas_gt : MeasurableSet {y : E | 1 < h i * ‖y‖} :=
          measurableSet_lt measurable_const (measurable_const.mul measurable_norm)
        have hcompl_eq : {y : E | h i * ‖y‖ ≤ 1} = {y : E | 1 < h i * ‖y‖}ᶜ := by
          ext y; simp [not_lt]
        rw [hcompl_eq, measureReal_compl hmeas_gt, probReal_univ]
        linarith
      rw [kdeKernelComponent_def, measureReal_def,
        Measure.map_apply hmap_meas hF_closed.measurableSet,
        ← measureReal_def]
      exact hK_compl.trans (measureReal_mono hsub (measure_ne_top K _))
    have hpred_real : 1 / (8 * (n : ℝ)) ≤
        (recursivePredMeasure K h (recursiveProcess h Y M) m ω).real F := by
      rw [measureReal_def, recursivePredMeasure_of_one_le K h (recursiveProcess h Y M) hm1 ω,
        smul_apply, sum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      have hG_sub : G_idx ⊆ S := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
      calc 1 / (8 * (n : ℝ))
          = (m : ℝ)⁻¹ * (((1 / (4 * (n : ℝ))) * (m : ℝ)) * (1 / 2)) := by
            field_simp [hm_pos.ne', hn_pos.ne']; ring
        _ ≤ (m : ℝ)⁻¹ * ((G_idx.card : ℝ) * (1 / 2)) := by gcongr
        _ = (m : ℝ)⁻¹ * ∑ _i ∈ G_idx, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ)⁻¹ * ∑ i ∈ G_idx,
              (kdeKernelComponent K (recursiveProcess h Y M i ω) (h i)).real F := by
            gcongr with i hi
            exact hcomp_ge i hi
        _ ≤ (m : ℝ)⁻¹ * ∑ i ∈ S,
              (kdeKernelComponent K (recursiveProcess h Y M i ω) (h i)).real F := by
            gcongr
    rw [coe_recursivePredProbMeasure,
      ← ENNReal.ofReal_toReal (measure_ne_top (recursivePredMeasure K h
        (recursiveProcess h Y M) m ω) F), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hpred_real
  have hlimsup_ge := Filter.le_limsup_of_frequently_le hfreq_meas
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv hF_closed
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (1 / (8 * (n : ℝ))) := ENNReal.ofReal_pos.mpr (by positivity)
    _ ≤ Filter.limsup (fun m : ℕ ↦
          (recursivePredProbMeasure K h (recursiveProcess h Y M) m ω : Measure E) F) atTop :=
        hlimsup_ge
    _ ≤ (recursiveLimitProbMeasure K h Y M ω : Measure E) F := hport
    _ = recursiveLimitMeasure K h Y M ω F := rfl

private lemma ae_exists_ge_gt_norm_recursiveProcess
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Measure E} [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hh1 : 0 < h 1) (N : ℕ) (R : ℝ)
    (hK_pos : 0 < K {y : E | R / h 1 < ‖y‖}) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, N ≤ n ∧ R < ‖recursiveProcess h Y M n ω‖ := by
  set U : Set E := {y : E | R / h 1 < ‖y‖}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const measurable_norm
  set p_R : ℝ := K.real U
  have hp_pos : 0 < p_R := ENNReal.toReal_pos hK_pos.ne' (measure_ne_top K U)
  set A : ℕ → Set (E × ℕ) := fun i ↦ U ×ˢ (parentIdx (i + 1) ⁻¹' {1})
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hU_meas.prod ((measurable_of_countable (parentIdx (i + 1))) (measurableSet_singleton 1))
  set E_miss : ℕ → Set Ω := fun i ↦ (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' (A i)ᶜ
  have hE_meas_comap : ∀ i,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) inferInstance]
        (E_miss i) := fun i ↦ ⟨(A i)ᶜ, (hA_meas i).compl, rfl⟩
  have hE_meas_sigma : ∀ i m : ℕ, i < m →
      MeasurableSet[processSigma Y M (m + 1)] (E_miss i) := by
    intro i m him
    have hi_lt : i + 1 < m + 1 := Nat.succ_lt_succ him
    exact ((measurable_Y_processSigma Y M hi_lt).prodMk (measurable_M_processSigma Y M hi_lt))
      (hA_meas i).compl
  have hE_prob : ∀ i : ℕ, P.real (E_miss i) = 1 - p_R / ((i : ℝ) + 1) := by
    intro i
    have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hZ_meas : Measurable (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) :=
      (hY_meas (i + 1)).prodMk (hM_meas (i + 1))
    have hHit_meas : MeasurableSet ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i) :=
      hZ_meas (hA_meas i)
    have hmul : P ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i) =
        P ((Y (i + 1)) ⁻¹' U) * P ((M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1})) :=
      (indepFun_Y_M_at hYM_indep (i + 1)).measure_inter_preimage_eq_mul
        U (parentIdx (i + 1) ⁻¹' {1}) hU_meas trivial
    have hY_prob : P.real ((Y (i + 1)) ⁻¹' U) = p_R := by
      dsimp [p_R]
      rw [measureReal_def, ← Measure.map_apply (hY_meas (i + 1)) hU_meas,
        (hY_law (i + 1) hi1).map_eq, ← measureReal_def]
    have hM_prob : P.real ((M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1})) = ((i : ℝ) + 1)⁻¹ := by
      have hprob := measureReal_parentIdx_eq (mem_Icc.mpr ⟨le_rfl, hi1⟩) (hM_law (i + 1) hi1)
      have hset : (M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1}) =
          {ω : Ω | parentIdx (i + 1) (M (i + 1) ω) = 1} := rfl
      rw [hset, hprob]; push_cast; rfl
    have hHit_real :
        P.real ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i) = p_R / ((i : ℝ) + 1) := by
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hY_prob, hM_prob, div_eq_mul_inv]
    change P.real ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i)ᶜ = 1 - p_R / ((i : ℝ) + 1)
    rw [measureReal_compl hHit_meas, probReal_univ, hHit_real]
  have hprod_ennreal : ∀ m : ℕ,
      P (⋂ i ∈ Ico N (N + m), E_miss i) = ∏ i ∈ Ico N (N + m), P (E_miss i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (⋂ i ∈ Ico N (N + (m + 1)), E_miss i) =
          E_miss (N + m) ∩ (⋂ i ∈ Ico N (N + m), E_miss i) := by
        ext ω
        simp only [mem_Ico, Set.mem_iInter, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨h (N + m) ⟨Nat.le_add_right N m, by omega⟩,
            fun i ⟨h1, h2⟩ ↦ h i ⟨h1, by omega⟩⟩,
          fun ⟨hNm, hlt⟩ i ⟨h1, h2⟩ ↦
            (lt_or_eq_of_le (by omega : i ≤ N + m)).elim
              (fun hlt' ↦ hlt i ⟨h1, hlt'⟩) (fun heq ↦ heq ▸ hNm)⟩
      have hinter_sigma :
          MeasurableSet[processSigma Y M (N + m + 1)] (⋂ i ∈ Ico N (N + m), E_miss i) :=
        MeasurableSet.biInter (Ico N (N + m)).countable_toSet fun i hi ↦
          hE_meas_sigma i (N + m) (mem_Ico.mp hi).2
      have hind := indep_pair_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep (N + m + 1)
      rw [hsplit,
        (hind.indepSet_of_measurableSet (hE_meas_comap (N + m)) hinter_sigma).measure_inter_eq_mul,
        ih, Nat.add_succ, Finset.prod_Ico_succ_top (Nat.le_add_right N m), mul_comm]
  have hinter_le : ∀ m : ℕ,
      P.real (⋂ i : ℕ, ⋂ (_ : N ≤ i), E_miss i) ≤
        Real.exp (- p_R * ∑ i ∈ Ico N (N + m), (1 / ((i : ℝ) + 1))) := by
    intro m
    have hsub : (⋂ i : ℕ, ⋂ (_ : N ≤ i), E_miss i) ⊆ ⋂ i ∈ Ico N (N + m), E_miss i :=
      fun ω hω ↦ Set.mem_biInter fun i hi ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hω i) (mem_Ico.mp hi).1
    have hprod_real :
        P.real (⋂ i ∈ Ico N (N + m), E_miss i) = ∏ i ∈ Ico N (N + m), P.real (E_miss i) := by
      rw [measureReal_def, hprod_ennreal m, ENNReal.toReal_prod]
      rfl
    have hsum_eq :
        ∑ i ∈ Ico N (N + m), (- (p_R / ((i : ℝ) + 1))) =
          - p_R * ∑ i ∈ Ico N (N + m), (1 / ((i : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc P.real (⋂ i : ℕ, ⋂ (_ : N ≤ i), E_miss i)
        ≤ P.real (⋂ i ∈ Ico N (N + m), E_miss i) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ = ∏ i ∈ Ico N (N + m), (1 - p_R / ((i : ℝ) + 1)) := by
          rw [hprod_real]; exact Finset.prod_congr rfl fun i _ ↦ hE_prob i
      _ ≤ ∏ i ∈ Ico N (N + m), Real.exp (- (p_R / ((i : ℝ) + 1))) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
          · rw [← hE_prob i]; exact measureReal_nonneg
          · linarith [Real.add_one_le_exp (- (p_R / ((i : ℝ) + 1)))]
      _ = Real.exp (- p_R * ∑ i ∈ Ico N (N + m), (1 / ((i : ℝ) + 1))) := by
          rw [← Real.exp_sum, hsum_eq]
  have hsum_atTop :
      Tendsto (fun m : ℕ ↦ ∑ i ∈ Ico N (N + m), (1 / ((i : ℝ) + 1))) atTop atTop := by
    have heq : (fun m : ℕ ↦ ∑ i ∈ Ico N (N + m), (1 / ((i : ℝ) + 1))) =
        fun m : ℕ ↦ (∑ i ∈ range (N + m), (1 / ((i : ℝ) + 1))) +
          (- ∑ i ∈ range N, (1 / ((i : ℝ) + 1))) := by
      ext m
      have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ 1 / ((i : ℝ) + 1)) (Nat.le_add_right N m)
      linarith
    rw [heq]
    have hadd : Tendsto (fun m : ℕ ↦ N + m) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat N
    exact (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp hadd).atTop_add tendsto_const_nhds
  have hlim_zero :
      Tendsto (fun m : ℕ ↦ Real.exp (- p_R * ∑ i ∈ Ico N (N + m), (1 / ((i : ℝ) + 1))))
        atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hp_pos) hsum_atTop)
  have hreal_zero : P.real (⋂ i : ℕ, ⋂ (_ : N ≤ i), E_miss i) = 0 :=
    le_antisymm (ge_of_tendsto' hlim_zero hinter_le) measureReal_nonneg
  have hP_zero : P (⋂ i : ℕ, ⋂ (_ : N ≤ i), E_miss i) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal_zero
  filter_upwards [compl_mem_ae_iff.mpr hP_zero] with ω hω
  change ¬ ω ∈ ⋂ i : ℕ, ⋂ (_ : N ≤ i), E_miss i at hω
  simp only [Set.mem_iInter, not_forall] at hω
  rcases hω with ⟨i, hiN, hi_not⟩
  simp only [E_miss, A, Set.mem_preimage, Set.mem_compl_iff, not_not,
    Set.mem_prod, Set.mem_singleton_iff, U, Set.mem_ofPred_eq] at hi_not
  rcases hi_not with ⟨hnorm, hparent⟩
  refine ⟨i + 2, by omega, ?_⟩
  rw [norm_recursiveProcess_succ_of_parentIdx_eq_one h Y M (Nat.succ_le_succ (Nat.zero_le i))
      hparent, abs_of_pos hh1]
  exact (div_lt_iff₀' hh1).mp hnorm

private lemma approx_iSup_processSigma_symmDiff_lt
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (N₀ : ℕ) {S : Set Ω} (hS : MeasurableSet[⨆ n, processSigma Y M n] S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, N₀ ≤ N ∧
      ∃ A : Set Ω, MeasurableSet[processSigma Y M N] A ∧ P (A ∆ S) < ε := by
  let C : Set (Set Ω) := {T : Set Ω | ∃ N : ℕ, N₀ ≤ N ∧ MeasurableSet[processSigma Y M N] T}
  have hC_ring : IsSetRing C := by
    refine ⟨⟨N₀, le_rfl, @MeasurableSet.empty Ω (processSigma Y M N₀)⟩, ?_, ?_⟩
    · rintro s t ⟨N₁, hN₁, hs⟩ ⟨N₂, hN₂, ht⟩
      refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), ?_⟩
      exact (processSigma_mono Y M (le_max_left N₁ N₂) _ hs).union
        (processSigma_mono Y M (le_max_right N₁ N₂) _ ht)
    · rintro s t ⟨N₁, hN₁, hs⟩ ⟨N₂, hN₂, ht⟩
      refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), ?_⟩
      exact (processSigma_mono Y M (le_max_left N₁ N₂) _ hs).diff
        (processSigma_mono Y M (le_max_right N₁ N₂) _ ht)
  have hC_gen : (⨆ n, processSigma Y M n) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n T hT ↦ ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨max n N₀, le_max_right n N₀, processSigma_mono Y M (le_max_left n N₀) T hT⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro T ⟨N, _, hT⟩
      exact le_iSup (processSigma Y M) N T hT
  have hle : (⨆ n, processSigma Y M n) ≤ mΩ :=
    iSup_le fun n ↦ processSigma_le hY_meas hM_meas n
  let μ : @Measure Ω (⨆ n, processSigma Y M n) := P.trim hle
  have hC_cov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    rintro _ rfl
    exact ⟨N₀, le_rfl, @MeasurableSet.univ Ω (processSigma Y M N₀)⟩
  have hμ_fin : @IsFiniteMeasure Ω (⨆ n, processSigma Y M n) μ :=
    ⟨by
      change P.trim hle Set.univ < ⊤
      rw [trim_measurableSet_eq hle (@MeasurableSet.univ Ω (⨆ n, processSigma Y M n))]
      exact measure_lt_top P Set.univ⟩
  obtain ⟨A, ⟨N, hN, hA⟩, hlt⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω (⨆ n, processSigma Y M n) μ hμ_fin
      C hC_ring hC_cov hC_gen S hS ε hε
  have hAS_meas : MeasurableSet[⨆ n, processSigma Y M n] (A ∆ S) :=
    (le_iSup (processSigma Y M) N _ hA).symmDiff hS
  change P.trim hle (A ∆ S) < ε at hlt
  rw [trim_measurableSet_eq hle hAS_meas] at hlt
  exact ⟨N, hN, A, hA, hlt⟩

/-- Almost-sure non-compact support of the recursive limit measure $\tilde{P}$ for any kernel
$K$ with finite first moment and unbounded tail on a finite-dimensional real inner product space
$E$ (Section 2, line 166): if $\int \|y\|\, dK(y) < \infty$, $K(\{y \in E : r < \|y\|\}) > 0$
for every $r \in \mathbb{R}$, and $0 < h_n \le C n^{-\delta}$ ($\delta > 0$), then almost surely
every compact set $V \subseteq E$ satisfies $\tilde{P}(\omega)(V^c) \ne 0$ and
$\tilde{P}(\omega)(V) \ne 1$. -/
theorem ae_not_compactSupport_recursiveLimitMeasure_of_unbounded
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    (hK_unbounded : ∀ r : ℝ, 0 < K {y : E | r < ‖y‖})
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∀ᵐ ω ∂P, ∀ V : Set E, IsCompact V →
      (recursiveLimitMeasure K h Y M ω) Vᶜ ≠ 0 ∧ (recursiveLimitMeasure K h Y M ω) V ≠ 1 := by
  have hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n := fun n hn ↦ (hh_pos n hn).le
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_bandwidth_zero hδ (abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le)
  have heta_zero : Tendsto (fun n : ℕ ↦ 2 * tailBandwidthBound K h n) atTop (𝓝 0) := by
    simpa using (tendsto_tailBandwidthBound_zero K hδ hh_nonneg hh_le).const_mul 2
  have hbw_zero : Tendsto (fun i : ℕ ↦ h i * ∫ y : E, ‖y‖ ∂K) atTop (𝓝 0) := by
    simpa using hh_zero.mul_const (∫ y : E, ‖y‖ ∂K)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp heta_zero) (1 / 10 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hbw_zero) (1 / 2 : ℝ) (by norm_num)
  set N₀ : ℕ := max 2 (max N₁ N₂)
  have hN₀_2 : 2 ≤ N₀ := le_max_left _ _
  have heta_N₀ : ∀ n : ℕ, N₀ ≤ n → 2 * tailBandwidthBound K h n ≤ 1 / 10 := fun n hn ↦ by
    have hdist := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 2 _).trans hn))
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  have hbw_N₀ : ∀ i : ℕ, N₀ ≤ i → h i * ∫ y : E, ‖y‖ ∂K ≤ 1 / 2 := fun i hi ↦ by
    have hdist := hN₂ i ((le_max_right N₁ N₂).trans ((le_max_right 2 _).trans hi))
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  have hconv := ae_tendsto_recursivePredProbMeasure K hδ hh_pos hh_le hK_int hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hM_law
  have hR_ae : ∀ R : ℕ, ∀ᵐ ω ∂P,
      0 < recursiveLimitMeasure K h Y M ω {x : E | (R : ℝ) ≤ ‖x‖} := by
    intro R
    set F : Set E := {x : E | (R : ℝ) ≤ ‖x‖}
    have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
    set G : Set Ω := {ω : Ω | 0 < recursiveLimitMeasure K h Y M ω F}
    have hG_iSup : MeasurableSet[⨆ n, processSigma Y M n] G := by
      have hlim_meas := measurable_recursiveLimitProbMeasure_iSup_processSigma K h Y M
      have heval_meas : Measurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E) F) :=
        (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id)
          F hF_closed.measurableSet
      exact (heval_meas.comp hlim_meas) measurableSet_Ioi
    have hG_meas : MeasurableSet G :=
      (iSup_le fun n ↦ processSigma_le hY_meas hM_meas n) _ hG_iSup
    have hlower : ∀ N : ℕ, N₀ ≤ N → ∀ A : Set Ω, MeasurableSet[processSigma Y M N] A →
        (5 : ℝ≥0∞)⁻¹ * P A ≤ P (A ∩ G) := by
      intro N hN A hA_sigma
      let B : ℕ → Set Ω := fun m ↦
        A ∩ (⋂ k ∈ Ico N (N + m), {ω : Ω | ‖recursiveProcess h Y M k ω‖ ≤ (R : ℝ) + 2}) ∩
          {ω : Ω | (R : ℝ) + 2 < ‖recursiveProcess h Y M (N + m) ω‖}
      have hB_sigma : ∀ m : ℕ, MeasurableSet[processSigma Y M (N + m)] (B m) := by
        intro m
        have hA_m := processSigma_mono Y M (Nat.le_add_right N m) _ hA_sigma
        have hX_meas : ∀ k ≤ N + m,
            Measurable[processSigma Y M (N + m)] (recursiveProcess h Y M k) := fun k hk ↦
          (stronglyMeasurable_recursiveProcess_processSigma h Y M hk).measurable
        have hle_set : MeasurableSet[processSigma Y M (N + m)]
            (⋂ k ∈ Ico N (N + m), {ω : Ω | ‖recursiveProcess h Y M k ω‖ ≤ (R : ℝ) + 2}) :=
          MeasurableSet.biInter (Ico N (N + m)).countable_toSet fun k hk ↦
            (measurable_norm.comp (hX_meas k (mem_Ico.mp hk).2.le)) measurableSet_Iic
        have hgt_set : MeasurableSet[processSigma Y M (N + m)]
            {ω : Ω | (R : ℝ) + 2 < ‖recursiveProcess h Y M (N + m) ω‖} :=
          (measurable_norm.comp (hX_meas (N + m) le_rfl)) measurableSet_Ioi
        exact (hA_m.inter hle_set).inter hgt_set
      have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦
        processSigma_le hY_meas hM_meas (N + m) _ (hB_sigma m)
      have hB_disj : Pairwise (Function.onFun Disjoint B) := by
        intro m₁ m₂ hne
        wlog hlt : m₁ < m₂ generalizing m₁ m₂
        · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        have hgt1 : (R : ℝ) + 2 < ‖recursiveProcess h Y M (N + m₁) ω‖ := h1.2
        have hle2 : ‖recursiveProcess h Y M (N + m₁) ω‖ ≤ (R : ℝ) + 2 :=
          Set.mem_iInter₂.mp h2.1.2 (N + m₁) (mem_Ico.mpr ⟨Nat.le_add_right N m₁, by omega⟩)
        linarith
      have hB_sub : (⋃ m : ℕ, B m) ⊆ A := Set.iUnion_subset fun _ _ hω ↦ hω.1.1
      have hhit := ae_exists_ge_gt_norm_recursiveProcess h hY_meas hM_meas hY_indep hM_indep
        hYM_indep hY_law hM_law (hh_pos 1 le_rfl) N ((R : ℝ) + 2)
        (hK_unbounded (((R : ℝ) + 2) / h 1))
      have hPA_eq : P A = ∑' m : ℕ, P (B m) := by
        have hunion_eq : P A = P (⋃ m : ℕ, B m) := by
          refine measure_congr ?_
          classical
          filter_upwards [hhit] with ω hω
          refine ⟨fun hAω ↦ ?_, fun hU ↦ hB_sub hU⟩
          set n₀ := Nat.find hω
          have hn₀_spec := Nat.find_spec hω
          refine Set.mem_iUnion.mpr ⟨n₀ - N, ⟨⟨hAω, ?_⟩, ?_⟩⟩
          · refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
            have hk_lt : k < n₀ := by have := (mem_Ico.mp hk).2; omega
            exact not_lt.mp fun hgt ↦ Nat.find_min hω hk_lt ⟨(mem_Ico.mp hk).1, hgt⟩
          · have hadd : N + (n₀ - N) = n₀ := Nat.add_sub_of_le hn₀_spec.1
            simpa [hadd] using hn₀_spec.2
        rw [hunion_eq, measure_iUnion hB_disj hB_meas]
      have hB_term : ∀ m : ℕ, (5 : ℝ≥0∞)⁻¹ * P (B m) ≤ P (B m ∩ G) := by
        intro m
        have hn_N₀ : N₀ ≤ N + m := hN.trans (Nat.le_add_right N m)
        have hn2 : 2 ≤ N + m := hN₀_2.trans hn_N₀
        obtain ⟨p_m, H_m, _, hH_future, hH_prob, hp_lim, hH_spec⟩ :=
          exists_goodFutureEvent hδ hh_nonneg hh_le hK_int hY_meas hM_meas hY_indep hM_indep
            hYM_indep hY_law hM_law hn2 (heta_N₀ (N + m) hn_N₀)
        have hind := indep_processSigma_futureSigma hY_meas hM_meas hY_indep hM_indep hYM_indep
          (N + m)
        have hmul : P (B m ∩ H_m) = P (B m) * P H_m :=
          (hind.indepSet_of_measurableSet (hB_sigma m) hH_future).measure_inter_eq_mul
        have hPH_ge : (5 : ℝ≥0∞)⁻¹ ≤ P H_m := by
          have h5 : (5 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((1 : ℝ) / 5) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
          rw [h5, ← ENNReal.ofReal_toReal (measure_ne_top P H_m), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal hH_prob
        have hP_BH_le : P (B m ∩ H_m) ≤ P (B m ∩ G) := by
          refine measure_mono_ae ?_
          filter_upwards [hconv, hp_lim] with ω hω_conv hω_desc ⟨hωB, hωH⟩
          refine ⟨hωB, ?_⟩
          obtain ⟨hp_ge, hW_freq⟩ := hH_spec ω hωH
          exact recursiveLimitMeasure_norm_ge_pos_of_good K hh_nonneg hK_int Y M hn2
            (fun i hi ↦ hbw_N₀ i (hn_N₀.trans hi)) hωB.2 hp_ge hω_desc hW_freq hω_conv
        calc (5 : ℝ≥0∞)⁻¹ * P (B m)
            ≤ P H_m * P (B m) := mul_le_mul_of_nonneg_right hPH_ge zero_le
          _ = P (B m ∩ H_m) := by rw [mul_comm, hmul]
          _ ≤ P (B m ∩ G) := hP_BH_le
      calc (5 : ℝ≥0∞)⁻¹ * P A
          = (5 : ℝ≥0∞)⁻¹ * ∑' m : ℕ, P (B m) := by rw [hPA_eq]
        _ = ∑' m : ℕ, (5 : ℝ≥0∞)⁻¹ * P (B m) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' m : ℕ, P (B m ∩ G) := tsum_le_tsum hB_term
        _ = P (⋃ m : ℕ, (B m ∩ G)) :=
            (measure_iUnion (fun i j hij ↦ (hB_disj hij).mono Set.inter_subset_left
              Set.inter_subset_left) fun m ↦ (hB_meas m).inter hG_meas).symm
        _ ≤ P (A ∩ G) := measure_mono (Set.iUnion_subset fun m ↦
              Set.inter_subset_inter_left G fun _ h ↦ h.1.1)
    have hGc_zero : P.real Gᶜ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
      rw [zero_add]
      obtain ⟨N, hN, A, hA_sigma, hsym_lt⟩ := approx_iSup_processSigma_symmDiff_lt (P := P) Y M
        hY_meas hM_meas N₀ hG_iSup.compl (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 6))
      have hsym_real : P.real (A ∆ Gᶜ) < ε / 6 := by
        rw [measureReal_def]
        exact ENNReal.toReal_lt_of_lt_ofReal hsym_lt
      have hAG_sub : A ∩ G ⊆ A ∆ Gᶜ := fun ω ⟨hA, hG⟩ ↦
        Or.inl ⟨hA, fun hc ↦ hc hG⟩
      have hP_AG_lt : P.real (A ∩ G) < ε / 6 :=
        (measureReal_mono hAG_sub (measure_ne_top P _)).trans_lt hsym_real
      have hlow_real : (1 : ℝ) / 5 * P.real A ≤ P.real (A ∩ G) := by
        have hto := ENNReal.toReal_mono (measure_ne_top P _) (hlower N hN A hA_sigma)
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hto
        simpa [measureReal_def, one_div] using hto
      have hPA_lt : P.real A < 5 * (ε / 6) := by linarith
      have hGc_sub : Gᶜ ⊆ A ∪ (A ∆ Gᶜ) := fun ω hω ↦ by
        by_cases hA : ω ∈ A
        · exact Or.inl hA
        · exact Or.inr (Or.inr ⟨hω, hA⟩)
      have hP_Gc_lt : P.real Gᶜ < ε := by
        calc P.real Gᶜ
            ≤ P.real (A ∪ (A ∆ Gᶜ)) := measureReal_mono hGc_sub (measure_ne_top P _)
          _ ≤ P.real A + P.real (A ∆ Gᶜ) := measureReal_union_le _ _
          _ < 5 * (ε / 6) + ε / 6 := add_lt_add hPA_lt hsym_real
          _ = ε := by ring
      exact hP_Gc_lt.le
    have hP_Gc : P Gᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P Gᶜ)).mp hGc_zero
    have hG_ae : G ∈ ae P := by
      rw [← compl_compl G]
      exact compl_mem_ae_iff.mpr hP_Gc
    exact hG_ae
  have hR_all : ∀ᵐ ω ∂P, ∀ R : ℕ,
      0 < recursiveLimitMeasure K h Y M ω {x : E | (R : ℝ) ≤ ‖x‖} :=
    ae_all_iff.mpr hR_ae
  filter_upwards [hR_all] with ω hω R_set hR_compact
  obtain ⟨r, hr⟩ := hR_compact.isBounded.subset_closedBall (0 : E)
  obtain ⟨R, hR⟩ := exists_nat_gt r
  have hsub : {x : E | (R : ℝ) ≤ ‖x‖} ⊆ R_setᶜ := fun x hx hxV ↦ by
    have hmem := hr hxV
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hge : (R : ℝ) ≤ ‖x‖ := hx
    linarith
  have hpos_Vc : 0 < recursiveLimitMeasure K h Y M ω R_setᶜ :=
    lt_of_lt_of_le (hω R) (measure_mono hsub)
  refine ⟨hpos_Vc.ne', fun h1 ↦ ?_⟩
  exact hpos_Vc.ne' ((prob_compl_eq_zero_iff hR_compact.isClosed.measurableSet).mpr h1)

/-- Probability-one form of `ae_not_compactSupport_recursiveLimitMeasure_of_unbounded`: almost
surely no compact set carries full mass of the recursive limit measure $\tilde{P}$ for any
unbounded finite-first-moment kernel $K$ (Section 2, line 166). -/
theorem prob_not_compactSupport_recursiveLimitMeasure_of_unbounded_eq_one
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    (hK_unbounded : ∀ r : ℝ, 0 < K {y : E | r < ‖y‖})
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    P {ω : Ω | ¬ ∃ V : Set E, IsCompact V ∧ recursiveLimitMeasure K h Y M ω V = 1} = 1 := by
  refine prob_eq_one_of_ae ?_
  filter_upwards [ae_not_compactSupport_recursiveLimitMeasure_of_unbounded K hK_int hK_unbounded
    hδ hh_pos hh_le hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law] with ω hω
  rintro ⟨V, hVc, hV1⟩
  exact (hω V hVc).2 hV1

private lemma integrable_norm_gaussianReal_zero_one :
    Integrable (fun y : ℝ ↦ ‖y‖) (ProbabilityTheory.gaussianReal 0 1) :=
  ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm

private lemma gaussianReal_norm_gt_pos (r : ℝ) :
    0 < ProbabilityTheory.gaussianReal 0 1 {y : ℝ | r < ‖y‖} := by
  have hpos := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 (v := (1 : ℝ≥0)) one_ne_zero
    (l := ((max r 0 + 1 : ℝ) : EReal)) (r := ((max r 0 + 2 : ℝ) : EReal))
    (by exact_mod_cast (by linarith : max r 0 + 1 < max r 0 + 2))
  refine lt_of_lt_of_le hpos (measure_mono fun y hy ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hy
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
  have h1 : max r 0 + 1 < y := by exact_mod_cast hy.1
  have hy_pos : 0 < y := by linarith [le_max_right r 0]
  rw [abs_of_pos hy_pos]
  linarith [le_max_left r 0]

/-- Standard Gaussian $K = N(0, 1)$ recursive non-compactness theorem on a general probability
space (Section 2, line 166): for any bandwidth $0 < h_n \le C n^{-\delta}$ ($\delta > 0$),
1. $\tilde{P}_n \xrightarrow{\text{weak}} \tilde{P}$ almost surely,
2. $\mathbb{P}(\sup_{n \in \mathbb{N}} \|\tilde{X}_n\| = \infty) = 1$, and
3. $\mathbb{P}(\neg \exists V \text{ compact}, \tilde{P}(V) = 1) = 1$. -/
theorem gaussian_recursive_not_compactSupport
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → ℝ} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) (ProbabilityTheory.gaussianReal 0 1) P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    (∀ᵐ ω ∂P,
      Tendsto
        (fun n ↦ recursivePredProbMeasure (ProbabilityTheory.gaussianReal 0 1) h
          (recursiveProcess h Y M) n ω)
        atTop (𝓝 (recursiveLimitProbMeasure (ProbabilityTheory.gaussianReal 0 1) h Y M ω))) ∧
    P {ω : Ω | ¬ BddAbove (Set.range (fun n : ℕ ↦ ‖recursiveProcess h Y M n ω‖))} = 1 ∧
    P {ω : Ω | ¬ ∃ V : Set ℝ, IsCompact V ∧
      recursiveLimitMeasure (ProbabilityTheory.gaussianReal 0 1) h Y M ω V = 1} = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ae_tendsto_recursivePredProbMeasure (ProbabilityTheory.gaussianReal 0 1) hδ hh_pos hh_le
      integrable_norm_gaussianReal_zero_one hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law
      hM_law
  · exact prob_unbounded_recursiveProcess_eq_one (K := ProbabilityTheory.gaussianReal 0 1) h
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law (hh_pos 1 le_rfl)
      gaussianReal_norm_gt_pos
  · exact prob_not_compactSupport_recursiveLimitMeasure_of_unbounded_eq_one
      (ProbabilityTheory.gaussianReal 0 1) integrable_norm_gaussianReal_zero_one
      gaussianReal_norm_gt_pos hδ hh_pos hh_le hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law

/-- Canonical probability-space instantiation of standard Gaussian $K = N(0, 1)$ recursive
non-compactness (Section 2, line 166): on `(CanonicalSpace ℝ, canonicalMeasure (gaussianReal 0 1))`
with bandwidth $h_n = n^{-\delta}$ ($\delta > 0$), $\tilde{P}_n \xrightarrow{w} \tilde{P}$ almost
surely, $(\tilde{X}_n)$ is almost surely unbounded, and $\tilde{P}$ almost surely has non-compact
support. -/
theorem gaussian_recursive_not_compactSupport_canonical {δ : ℝ} (hδ : 0 < δ) :
    let K : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-δ)
    (∀ᵐ ω ∂(canonicalMeasure K),
      Tendsto
        (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h canonicalY canonicalM) n ω)
        atTop (𝓝 (recursiveLimitProbMeasure K h canonicalY canonicalM ω))) ∧
    canonicalMeasure K
      {ω : CanonicalSpace ℝ |
        ¬ BddAbove (Set.range (fun n : ℕ ↦ ‖recursiveProcess h canonicalY canonicalM n ω‖))} = 1 ∧
    canonicalMeasure K
      {ω : CanonicalSpace ℝ |
        ¬ ∃ V : Set ℝ, IsCompact V ∧
          recursiveLimitMeasure K h canonicalY canonicalM ω V = 1} = 1 := by
  intro K h
  have hh_pos : ∀ n, 1 ≤ n → 0 < h n := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-δ)
  have hh_le : ∀ n, 1 ≤ n → h n ≤ (1 : ℝ) * (n : ℝ) ^ (-δ) := fun n _ ↦ by
    simp [h]
  exact gaussian_recursive_not_compactSupport hδ hh_pos hh_le
    measurable_canonicalY measurable_canonicalM
    (iIndepFun_canonicalY K) (iIndepFun_canonicalM K) (indepFun_canonicalY_canonicalM K)
    (fun k _ ↦ hasLaw_canonicalY K k)
    (fun _ hk ↦ hasLaw_canonicalM K hk)

end NonCompactnessProof

end Papers.arxiv_2605_14008
