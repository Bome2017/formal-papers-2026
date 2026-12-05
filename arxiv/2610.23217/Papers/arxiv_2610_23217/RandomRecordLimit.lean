module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ShapeTransition
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.SiegelShidlovsky.ExponentialIntegral
import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Record Model Scaling Limit

This module formalizes the random record model scaling limit (`q → 1`, `n → ∞`, `t = n(1 - q)`
fixed) from Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`). Uniform distribution
closed-form and asymptotic results are formalized in
`Papers.«arxiv-2610.23217».RandomRecordUniform`.

## Main declarations

- `Papers.«arxiv-2610.23217».einFunc_eq_eulerMascheroni_add_log_add_expIntegralE1`:
  complementary exponential integral identity `ℋ(x) = γ_E + log x + E_1(x)` for `x > 0`.
- `Papers.«arxiv-2610.23217».tendsto_explicitRecordMaxCov_randomRecordCov`: scaling limit
  convergence `C_q(n) → C(t)` as `q → 1⁻`, `n → ∞` with `n(1 - q) → t`.
- `Papers.«arxiv-2610.23217».laplace_randomRecordCov`: Laplace transform
  `∫_0^∞ C(t) e^{-s t} dt = ∫_0^∞ (s + F̄(M))^{-1} log(1 + F̄(M) / (s + 1)) dM`.
- `Papers.«arxiv-2610.23217».tendsto_randomRecordCov_div_self`: universal small-`t` linear
  scaling `C(t) / t → μ_1` as `t → 0⁺`.
- `Papers.«arxiv-2610.23217».randomRecordCov_pos`,
  `Papers.«arxiv-2610.23217».tendsto_randomRecordCov_atTop`,
  `Papers.«arxiv-2610.23217».randomRecordCov_nonmonotone`: strict positivity `C(t) > 0` for
  `t > 0`, large-`t` decay `C(t) → 0`, and global non-monotonicity of `C(t)`.

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (lines 184–188) and End Matter §1D (`\label{Laplace_C}`,
  `\label{Ct_H}`, `\label{Hdef}`, `\label{E1def}`, lines 429–469).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Complementary Exponential Integral Identity and Analytic Bounds -/

private lemma one_sub_exp_neg_div_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - Real.exp (-u)) / u :=
  div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]) hu

private lemma one_sub_exp_neg_div_le_one {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / u ≤ 1 := by
  rw [div_le_one hu]; linarith [Real.add_one_le_exp (-u)]

private lemma integrableOn_einKernel (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 x) := by
  by_cases hx : x ≤ 0
  · simp [Set.Ioc_eq_empty_of_le hx]
  · push Not at hx
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg hu.1.le)]
    exact one_sub_exp_neg_div_le_one hu.1

private lemma hasDerivAt_einFunc {x : ℝ} (hx : 0 < x) :
    HasDerivAt einFunc ((1 - Real.exp (-x)) / x) x := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (integrableOn_einKernel x)
  have hev : (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, (1 - Real.exp (-u)) / u) =ᶠ[𝓝 x] einFunc := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [einFunc_def, intervalIntegral.integral_of_le hy.le]
  have hcont : ContinuousAt (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) x := by
    have hne : x ≠ 0 := hx.ne'; fun_prop (disch := assumption)
  have hsm : StronglyMeasurableAtFilter (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝 x) volume :=
    (by fun_prop : Measurable fun u : ℝ ↦ (1 - Real.exp (-u)) / u).stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  exact (intervalIntegral.integral_hasDerivAt_right hint hsm hcont).congr_of_eventuallyEq hev.symm

private lemma einFunc_sub_einFunc_eq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x = ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u := by
  rw [einFunc_def, einFunc_def, ← Set.Ioc_union_Ioc_eq_Ioc hx hxy,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_einKernel x)
      ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))]
  ring

private lemma einFunc_sub_einFunc_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ einFunc y - einFunc x := by
  rw [einFunc_sub_einFunc_eq hx hxy]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
    one_sub_exp_neg_div_nonneg (hx.trans hu.1.le)

private lemma einFunc_sub_einFunc_le_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x ≤ y - x := by
  rw [einFunc_sub_einFunc_eq hx hxy]
  calc
    ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) :=
      setIntegral_mono_on ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦
          one_sub_exp_neg_div_le_one (hx.trans_lt hu.1)
    _ = y - x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), smul_eq_mul, mul_one]

private lemma einFunc_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ einFunc x := by
  simpa [einFunc_of_nonpos le_rfl] using einFunc_sub_einFunc_nonneg le_rfl hx

private lemma einFunc_le_self {x : ℝ} (hx : 0 ≤ x) : einFunc x ≤ x := by
  simpa [einFunc_of_nonpos le_rfl] using einFunc_sub_einFunc_le_sub le_rfl hx

private lemma continuous_einFunc : Continuous einFunc := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ContinuousAt, einFunc_of_nonpos hx.le]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact (einFunc_of_nonpos hy.le).symm)
  · rw [ContinuousAt, einFunc_of_nonpos le_rfl]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with y hy
    rw [Real.dist_eq, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [einFunc_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      rw [abs_of_nonneg (einFunc_nonneg hy0.le)]
      exact (einFunc_le_self hy0.le).trans_lt hy.2
  · exact (hasDerivAt_einFunc hx).continuousAt

private lemma continuous_recordCovKernel (t : ℝ) :
    Continuous fun s : ℝ ↦ Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub (continuous_einFunc.comp
      ((continuous_const.sub continuous_id).mul continuous_const)))

private lemma recordCovKernel_bounds {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) ∧
      Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) ≤ t * s := by
  have hlo0 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht (sub_le_self 1 hs0)
  have h1 := einFunc_sub_einFunc_nonneg hlo0 hlot
  have h2 := einFunc_sub_einFunc_le_sub hlo0 hlot
  have hexp1 : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨mul_nonneg (Real.exp_pos _).le h1,
    (mul_le_mul hexp1 h2 h1 zero_le_one).trans_eq (by ring)⟩

private lemma hasDerivAt_neg_expIntegralSeries_neg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -Real.expIntegralSeries (-u)) ((1 - Real.exp (-t)) / t) t := by
  have h :=
    ((Real.differentiable_expIntegralSeries (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg
  refine h.congr_deriv ?_
  have hd_eq : deriv Real.expIntegralSeries (-t) = (Real.exp (-t) - 1) / (-t) :=
    eq_div_of_mul_eq (neg_ne_zero.mpr ht) (by linarith [Real.mul_deriv_expIntegralSeries (-t)])
  rw [hd_eq]; field_simp [ht]; ring

private lemma einFunc_one_eq : einFunc 1 = -Real.expIntegralSeries (-1) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (integrableOn_einKernel 1)
  have hlim1 : Tendsto (fun δ : ℝ ↦ ∫ u in δ..1, (1 - Real.exp (-u)) / u) (𝓝[>] 0)
      (𝓝 (einFunc 1)) := by
    have hcont : ContinuousOn (fun δ : ℝ ↦ ∫ u in δ..1, (1 - Real.exp (-u)) / u) (Set.uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval_left (by
        rw [Set.uIcc_of_le zero_le_one]
        exact (integrableOn_einKernel 1).congr_set_ae Ioc_ae_eq_Icc.symm)
    have h0 := (hcont 0 left_mem_uIcc).tendsto
    rw [intervalIntegral.integral_of_le zero_le_one, ← einFunc_def] at h0
    refine h0.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδ.1.le, hδ.2.le⟩
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ u in δ..1, (1 - Real.exp (-u)) / u) (𝓝[>] 0)
      (𝓝 (-Real.expIntegralSeries (-1))) := by
    have hcont : Tendsto (fun δ : ℝ ↦ -Real.expIntegralSeries (-1) - -Real.expIntegralSeries (-δ))
        (𝓝[>] 0) (𝓝 (-Real.expIntegralSeries (-1) - -Real.expIntegralSeries (-0))) :=
      (tendsto_const_nhds.sub
        (((Real.differentiable_expIntegralSeries.continuous.comp
          continuous_neg).neg.continuousAt.tendsto).congr fun _ ↦ rfl)).mono_left
        nhdsWithin_le_nhds
    rw [neg_zero, Real.expIntegralSeries_zero, neg_zero, sub_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -Real.expIntegralSeries (-u)) (fun u hu ↦ ?_)
      (hint.mono_set (by
        rw [Set.uIcc_of_le hδ.2.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hδ.1.le))).symm
    rw [Set.uIcc_of_le hδ.2.le] at hu
    exact hasDerivAt_neg_expIntegralSeries_neg (hδ.1.trans_le hu.1).ne'
  exact tendsto_nhds_unique hlim1 hlim2

/-- Complementary exponential integral identity (`\label{Hdef}`, `\label{E1def}`):
for `0 < x`, `ℋ(x) = γ_E + log x + E_1(x)`. -/
theorem einFunc_eq_eulerMascheroni_add_log_add_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    einFunc x = Real.eulerMascheroniConstant + Real.log x + Real.expIntegralE1 x := by
  let g : ℝ → ℝ := fun y ↦
    einFunc y - (Real.eulerMascheroniConstant + Real.log y + Real.expIntegralE1 y)
  have hg_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 y := fun y (hy : 0 < y) ↦
    ((hasDerivAt_einFunc hy).sub
      (((hasDerivAt_const y Real.eulerMascheroniConstant).add (Real.hasDerivAt_log hy.ne')).add
        (Real.hasDerivAt_expIntegralE1 hy))).congr_deriv (by field_simp [hy.ne']; ring)
  have hg_const : g x = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun y hy ↦ (hg_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hg_deriv y hy).deriv) hx zero_lt_one
  have hg1 : g 1 = 0 := by
    dsimp only [g]
    rw [einFunc_one_eq, Real.log_one, Real.expIntegralE1_eq_series zero_lt_one, Real.log_one]
    ring
  have hgx : g x = 0 := hg_const.trans hg1
  dsimp only [g] at hgx; linarith

/-! ### 2. Scaling Limit `C_q(n) → C(t)` (`\label{Ct_H}`) -/

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc
      1 - ((m + 1 : ℕ) : ℝ) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
        push_cast; nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      _ = (1 - x) ^ (m + 1) := (pow_succ _ _).symm

private lemma pow_sub_pow_bounds {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ g ^ (n - k) - g ^ n ∧ g ^ (n - k) - g ^ n ≤ (k : ℝ) * (1 - g) := by
  have hdiff : g ^ (n - k) - g ^ n = g ^ (n - k) * (1 - g ^ k) := by
    rw [show g ^ n = g ^ (n - k) * g ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]; ring
  have h1gk : 0 ≤ 1 - g ^ k := sub_nonneg.mpr (pow_le_one₀ hg0 hg1)
  have hber : 1 - g ^ k ≤ (k : ℝ) * (1 - g) := by
    have h := one_sub_mul_le_pow_real (x := 1 - g) (by linarith) k
    rw [sub_sub_cancel] at h; linarith
  refine ⟨by rw [hdiff]; exact mul_nonneg (pow_nonneg hg0 _) h1gk, ?_⟩
  rw [hdiff]; exact le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hg0 hg1) h1gk) (by linarith)

private lemma integrableOn_mixedCdf_pow_diff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) {n k : ℕ} (hkn : k ≤ n) :
    IntegrableOn (fun M ↦ mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) (Set.Ioi 0) := by
  have heq : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      mixedCdf q f M = 1 - (1 - q) * wetSurvival f M :=
    (ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦ mixedCdf_eq_one_sub (hsum M hM)
  have hmix := (aestronglyMeasurable_const.sub (hint.aestronglyMeasurable.const_mul _)).congr
    (EventuallyEq.symm heq)
  refine (hint.const_mul ((k : ℝ) * (1 - q))).mono' ((hmix.pow _).sub (hmix.pow _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hg_eq := mixedCdf_eq_one_sub (q := q) (hsum M hM)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hs0 := hnonneg M hM; have hs1 := hle1 M hM
  obtain ⟨hlo, hhi⟩ := pow_sub_pow_bounds (g := mixedCdf q f M)
    (by rw [hg_eq]; nlinarith) (by rw [hg_eq]; nlinarith) hkn
  rw [Real.norm_of_nonneg hlo]
  exact hhi.trans_eq (by rw [hg_eq]; ring)

private lemma integrableOn_finset_sum_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ ∑ i ∈ s, g i M) (Set.Ioi 0) ∧
      ∫ M in Set.Ioi (0 : ℝ), ∑ i ∈ s, g i M = ∑ i ∈ s, ∫ M in Set.Ioi (0 : ℝ), g i M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hint i (Finset.mem_insert.mpr (Or.inr hi))
    exact ⟨(hint a (Finset.mem_insert_self a s)).add h1,
      by rw [integral_add (hint a (Finset.mem_insert_self a s)) h1, h2]⟩

private lemma explicitRecordMaxCov_eq_integral {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    explicitRecordMaxCov q f n =
      ∫ M in Set.Ioi (0 : ℝ),
        ∑ m ∈ Finset.Icc 1 n,
          (q ^ m / (m : ℝ)) * (mixedCdf q f M ^ (n - m) - mixedCdf q f M ^ n) := by
  rw [explicitRecordMaxCov_def]
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      IntegrableOn (fun M ↦
        (q ^ m / (m : ℝ)) * (mixedCdf q f M ^ (n - m) - mixedCdf q f M ^ n)) (Set.Ioi 0) :=
    fun m hm ↦ (integrableOn_mixedCdf_pow_diff hq0 hq1 hsum hnonneg hle1 hint
      (Finset.mem_Icc.mp hm).2).const_mul _
  rw [(integrableOn_finset_sum_mem (Finset.Icc 1 n) _ hterm).2]
  exact Finset.sum_congr rfl fun m _ ↦ (MeasureTheory.integral_const_mul _ _).symm

private lemma sum_Icc_pow_pred_eq_sum_range (r : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, r ^ (m - 1) = ∑ j ∈ Finset.range n, r ^ j := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ← ih, Nat.add_sub_cancel]; ring

private lemma sum_Icc_pow_sub_pow_eq_integral {n : ℕ} (hn : 1 ≤ n) {q g : ℝ}
    (hq0 : 0 < q) (hqg : q ≤ g) (hg1 : g ≤ 1) :
    ∑ m ∈ Finset.Icc 1 n, (q ^ m / (m : ℝ)) * (g ^ (n - m) - g ^ n) =
      g ^ n * ∫ u in Set.Ioc ((n : ℝ) * (1 - q / g)) ((n : ℝ) * (1 - q)),
        (1 - (1 - u / (n : ℝ)) ^ n) / u := by
  have hg0 : 0 < g := hq0.trans_le hqg
  have hsum_alg : ∑ m ∈ Finset.Icc 1 n, (q ^ m / (m : ℝ)) * (g ^ (n - m) - g ^ n) =
      g ^ n * ∑ m ∈ Finset.Icc 1 n, ((q / g) ^ m - q ^ m) / (m : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hgn : g ^ (n - m) = g ^ n / g ^ m :=
      eq_div_of_mul_eq (pow_ne_zero m hg0.ne') (by rw [← pow_add, Nat.sub_add_cancel hmn])
    rw [div_pow, hgn]; field_simp [hg0.ne', (pow_ne_zero m hg0.ne')]
  rw [hsum_alg]; congr 1
  by_cases hg_eq : g = 1
  · subst hg_eq; simp
  · have hftc : ∑ m ∈ Finset.Icc 1 n, ((q / g) ^ m - q ^ m) / (m : ℝ) =
        ∫ r in q..(q / g), ∑ j ∈ Finset.range n, r ^ j := by
      have hderiv : ∀ r ∈ Set.uIcc q (q / g),
          HasDerivAt (fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 n, x ^ m / (m : ℝ))
            (∑ j ∈ Finset.range n, r ^ j) r := by
        intro r _; rw [← sum_Icc_pow_pred_eq_sum_range]
        have hd : HasDerivAt (fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 n, x ^ m / (m : ℝ))
            (∑ m ∈ Finset.Icc 1 n, ((m : ℝ) * r ^ (m - 1)) / (m : ℝ)) r :=
          (HasDerivAt.sum fun m _ ↦
            ((hasDerivAt_pow m r).div_const (m : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun x ↦
              (Finset.sum_apply x (Finset.Icc 1 n) (fun m y ↦ y ^ m / (m : ℝ))).symm)
        refine hd.congr_deriv (Finset.sum_congr rfl fun m hm ↦ ?_)
        have hm0 : (m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        field_simp [hm0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun r : ℝ ↦
          ∑ j ∈ Finset.range n, r ^ j).intervalIntegrable _ _), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hgeom : ∫ r in q..(q / g), ∑ j ∈ Finset.range n, r ^ j =
        ∫ r in q..(q / g), (1 - r ^ n) / (1 - r) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ r ∂volume, r ≠ (1 : ℝ) := by
        simp only [ae_iff, not_not]; exact measure_singleton (1 : ℝ)
      filter_upwards [hne1] with r hr1 _
      rw [geom_sum_eq hr1 n]; field_simp [sub_ne_zero.mpr hr1, sub_ne_zero.mpr hr1.symm]; ring
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub1 : ∫ r in q..(q / g), (1 - r ^ n) / (1 - r) =
        ∫ y in (1 - q / g)..(1 - q), (1 - (1 - y) ^ n) / y := by
      simpa [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (fun y : ℝ ↦ (1 - (1 - y) ^ n) / y) (1 : ℝ) (a := q) (b := q / g)
    have hsub2 : ∫ u in ((n : ℝ) * (1 - q / g))..((n : ℝ) * (1 - q)),
        (1 - (1 - u / (n : ℝ)) ^ n) / u =
        ∫ y in (1 - q / g)..(1 - q), (1 - (1 - y) ^ n) / y := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ (1 - (1 - u / (n : ℝ)) ^ n) / u) hn0 (a := 1 - q / g) (b := 1 - q)
      rw [smul_eq_mul] at h
      have hcongr : ∫ y in (1 - q / g)..(1 - q),
          (1 - (1 - ((n : ℝ) * y) / (n : ℝ)) ^ n) / ((n : ℝ) * y) =
          (n : ℝ)⁻¹ * ∫ y in (1 - q / g)..(1 - q), (1 - (1 - y) ^ n) / y := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [mul_div_cancel_left₀ y hn0]; field_simp [hn0]
      rw [hcongr] at h; exact mul_left_cancel₀ (inv_ne_zero hn0) h.symm
    have hqg_le : q ≤ q / g := (le_div_iff₀ hg0).mpr (by nlinarith)
    have hab : (n : ℝ) * (1 - q / g) ≤ (n : ℝ) * (1 - q) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    rw [hftc, hgeom, hsub1, ← hsub2, intervalIntegral.integral_of_le hab]

private lemma scaling_kernel_bounds {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (hun : u ≤ n) :
    0 ≤ (1 - (1 - u / (n : ℝ)) ^ n) / u ∧ (1 - (1 - u / (n : ℝ)) ^ n) / u ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 0 ≤ 1 - u / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hun)
  have h2 : 1 - u / (n : ℝ) ≤ 1 := sub_le_self _ (div_nonneg hu0.le hn_pos.le)
  refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1 h2)) hu0.le, ?_⟩
  rw [div_le_one hu0]
  have hber := one_sub_mul_le_pow_real (x := u / (n : ℝ)) ((div_le_one hn_pos).mpr hun) n
  rw [mul_div_cancel₀ u hn_pos.ne'] at hber; linarith

private lemma integrand_scaling_bounds {n : ℕ} (hn : 1 ≤ n) {q s : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let g := 1 - (1 - q) * s
    0 ≤ g ^ n * ∫ u in Set.Ioc ((n : ℝ) * (1 - q / g)) ((n : ℝ) * (1 - q)),
      (1 - (1 - u / (n : ℝ)) ^ n) / u ∧
    g ^ n * ∫ u in Set.Ioc ((n : ℝ) * (1 - q / g)) ((n : ℝ) * (1 - q)),
      (1 - (1 - u / (n : ℝ)) ^ n) / u ≤ (n : ℝ) * (1 - q) * s := by
  intro g
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqg : q ≤ g := by dsimp [g]; nlinarith
  have hg1 : g ≤ 1 := by dsimp [g]; nlinarith
  have hg0 : 0 < g := hq0.trans_le hqg
  set a : ℝ := (n : ℝ) * (1 - q / g)
  set b : ℝ := (n : ℝ) * (1 - q)
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ((div_le_one hg0).mpr hqg))
  have hqg_le : q ≤ q / g := (le_div_iff₀ hg0).mpr (by nlinarith)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  have hbn : b ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg n) (by linarith)
  have hint_pos : 0 ≤ ∫ u in Set.Ioc a b, (1 - (1 - u / (n : ℝ)) ^ n) / u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      (scaling_kernel_bounds hn (ha0.trans_lt hu.1) (hu.2.trans hbn)).1
  have hint_le : ∫ u in Set.Ioc a b, (1 - (1 - u / (n : ℝ)) ^ n) / u ≤ b - a := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc a b) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hf_int : IntegrableOn (fun u : ℝ ↦ (1 - (1 - u / (n : ℝ)) ^ n) / u) (Set.Ioc a b) := by
      refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hbnd := scaling_kernel_bounds hn (ha0.trans_lt hu.1) (hu.2.trans hbn)
      rw [Real.norm_of_nonneg hbnd.1]; exact hbnd.2
    calc
      ∫ u in Set.Ioc a b, (1 - (1 - u / (n : ℝ)) ^ n) / u ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on hf_int hdom measurableSet_Ioc fun u hu ↦
          (scaling_kernel_bounds hn (ha0.trans_lt hu.1) (hu.2.trans hbn)).2
      _ = b - a := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]
  have hba_le : b - a ≤ (n : ℝ) * (1 - q) * s := by
    have hba_eq : b - a = (n : ℝ) * (1 - q) * (q / g) * s := by
      have hg_def : g = 1 - (1 - q) * s := rfl
      dsimp only [a, b]; rw [hg_def] at hg0 ⊢; field_simp [hg0.ne']; ring
    rw [hba_eq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hg0).mpr hqg)
      (mul_nonneg (Nat.cast_nonneg n) h1q.le)) hs0).trans_eq (by ring)
  exact ⟨mul_nonneg (pow_nonneg hg0.le n) hint_pos,
    (mul_le_mul (pow_le_one₀ hg0.le hg1) hint_le hint_pos zero_le_one).trans (by linarith)⟩

private lemma tendsto_one_sub_div_pow_nat {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (nhds c)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ (1 - a k / (n k : ℝ)) ^ (n k)) atTop (nhds (Real.exp (-c))) := by
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hn_pos : ∀ᶠ k in atTop, (0 : ℝ) < (n k : ℝ) :=
    hn_real.eventually (Filter.eventually_gt_atTop 0)
  have hdiv0 : Tendsto (fun k ↦ a k / (n k : ℝ)) atTop (nhds 0) := Tendsto.div_atTop ha hn_real
  have hpos : ∀ᶠ k in atTop, 0 < 1 - a k / (n k : ℝ) :=
    (hdiv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun k hk ↦ by linarith
  have h1_lim : Tendsto (fun k ↦ 1 - a k / (n k : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hdiv0
  have hlo_lim : Tendsto (fun k ↦ (-a k) / (1 - a k / (n k : ℝ))) atTop (nhds (-c)) := by
    simpa [Pi.div_def] using ha.neg.div h1_lim one_ne_zero
  have hlog_lim : Tendsto (fun k ↦ (n k : ℝ) * Real.log (1 - a k / (n k : ℝ))) atTop
      (nhds (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim ha.neg ?_ ?_
    · filter_upwards [hn_pos, hpos] with k hnk h1
      have h1ne2 : -a k + (n k : ℝ) ≠ 0 := by
        have hmul_pos : 0 < (1 - a k / (n k : ℝ)) * (n k : ℝ) := mul_pos h1 hnk
        have heq_mul : (1 - a k / (n k : ℝ)) * (n k : ℝ) = -a k + (n k : ℝ) := by
          field_simp [hnk.ne']; ring
        linarith
      have hrew : (-a k) / (1 - a k / (n k : ℝ)) = (n k : ℝ) * (1 - (1 - a k / (n k : ℝ))⁻¹) := by
        field_simp [hnk.ne', h1.ne']; linear_combination mul_inv_cancel₀ h1ne2
      rw [hrew]; exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1) hnk.le
    · filter_upwards [hn_pos, hpos] with k hnk h1
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1) hnk.le
      have hrew : (n k : ℝ) * (1 - a k / (n k : ℝ) - 1) = -a k := by field_simp [hnk.ne']; ring
      linarith
  refine (Real.continuous_exp.tendsto (-c) |>.comp hlog_lim).congr' ?_
  filter_upwards [hpos] with k hk
  dsimp only [Function.comp_apply]; rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk, mul_comm]

private lemma tendsto_scaling_integrand {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {q : ℕ → ℝ} (hq_mem : ∀ᶠ k in atTop, q k ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hnt : Tendsto (fun k ↦ (n k : ℝ) * (1 - q k)) atTop (nhds t)) :
    Tendsto (fun k ↦ (1 - (1 - q k) * s) ^ (n k) *
      ∫ u in Set.Ioc ((n k : ℝ) * (1 - q k / (1 - (1 - q k) * s))) ((n k : ℝ) * (1 - q k)),
        (1 - (1 - u / (n k : ℝ)) ^ (n k)) / u) atTop
      (nhds (Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)))) := by
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hn_pos : ∀ᶠ k in atTop, 1 ≤ n k := hn_top.eventually (Filter.eventually_ge_atTop 1)
  have hgn : Tendsto (fun k ↦ (1 - (1 - q k) * s) ^ (n k)) atTop (nhds (Real.exp (-t * s))) := by
    have hpow := tendsto_one_sub_div_pow_nat (hnt.mul_const s) hn_top
    rw [show -(t * s) = -t * s by ring] at hpow
    refine hpow.congr' (hn_pos.mono fun k hk ↦ ?_)
    have hnk0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1; field_simp [hnk0]
  have hg1_lim : Tendsto (fun k ↦ 1 - (1 - q k) * s) atTop (nhds 1) := by
    have hsub : Tendsto (fun k ↦ 1 - (((n k : ℝ) * (1 - q k)) / (n k : ℝ)) * s) atTop
        (nhds (1 - 0 * s)) := tendsto_const_nhds.sub ((Tendsto.div_atTop hnt hn_real).mul_const s)
    rw [zero_mul, sub_zero] at hsub
    refine hsub.congr' (hn_pos.mono fun k hk ↦ ?_)
    have hnk0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnk0]
  set lo : ℕ → ℝ := fun k ↦ (n k : ℝ) * (1 - q k / (1 - (1 - q k) * s))
  set hi : ℕ → ℝ := fun k ↦ (n k : ℝ) * (1 - q k)
  have hlo_lim : Tendsto lo atTop (nhds ((1 - s) * t)) := by
    have hlim : Tendsto (fun k ↦ hi k * (1 - s) / (1 - (1 - q k) * s)) atTop
        (nhds (t * (1 - s) / 1)) := (hnt.mul_const (1 - s)).div hg1_lim one_ne_zero
    rw [div_one, mul_comm] at hlim
    refine hlim.congr' (hq_mem.mono fun k hk ↦ ?_)
    have hg_pos : 0 < 1 - (1 - q k) * s := by nlinarith [hk.1, hk.2]
    dsimp [lo, hi]; field_simp [hg_pos.ne']; ring
  have hint_lim : Tendsto (fun k ↦
      ∫ u in Set.Ioc (lo k) (hi k), (1 - (1 - u / (n k : ℝ)) ^ (n k)) / u) atTop
      (nhds (einFunc t - einFunc ((1 - s) * t))) := by
    set B : ℝ := t + 1
    have hall_ev : ∀ᶠ k in atTop,
        q k ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ n k ∧ hi k < B ∧ B ≤ (n k : ℝ) :=
      hq_mem.and (hn_pos.and ((hnt.eventually (Iio_mem_nhds (by linarith))).and
        (hn_real.eventually (Filter.eventually_ge_atTop B))))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hall_ev
    rw [← tendsto_add_atTop_iff_nat K]
    let F : ℕ → ℝ → ℝ := fun k u ↦ Set.indicator (Set.Ioc (lo (k + K)) (hi (k + K)))
      (fun u ↦ (1 - (1 - u / (n (k + K) : ℝ)) ^ (n (k + K))) / u) u
    let G : ℝ → ℝ := Set.indicator (Set.Ioc ((1 - s) * t) t) (fun u ↦ (1 - Real.exp (-u)) / u)
    have hF_int : ∀ k, ∫ u, F k u =
        ∫ u in Set.Ioc (lo (k + K)) (hi (k + K)),
          (1 - (1 - u / (n (k + K) : ℝ)) ^ (n (k + K))) / u := fun _ ↦
      integral_indicator measurableSet_Ioc
    have hG_int : ∫ u, G u = einFunc t - einFunc ((1 - s) * t) := by
      rw [integral_indicator measurableSet_Ioc,
        einFunc_sub_einFunc_eq (mul_nonneg (sub_nonneg.mpr hs1) ht)
          (mul_le_of_le_one_left ht (sub_le_self 1 hs0))]
    simp_rw [← hF_int]; rw [← hG_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u ↦ Set.indicator (Set.Ioc 0 B) (fun _ ↦ (1 : ℝ)) u)
      (fun _ ↦ (Measurable.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc)
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc)
      ?_ ?_
    · intro k
      obtain ⟨hk, hnk, hhiB, hBn⟩ := hK (k + K) (Nat.le_add_left K k)
      refine Filter.Eventually.of_forall fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc (lo (k + K)) (hi (k + K))
      · have hg_pos : 0 < 1 - (1 - q (k + K)) * s := by nlinarith [hk.1, hk.2]
        have hqg_le1 : q (k + K) / (1 - (1 - q (k + K)) * s) ≤ 1 :=
          (div_le_one hg_pos).mpr (by nlinarith [hk.1, hk.2])
        have hlo0 : 0 ≤ lo (k + K) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hqg_le1)
        have huB : u ∈ Set.Ioc 0 B := ⟨hlo0.trans_lt hu.1, hu.2.trans hhiB.le⟩
        have hbnd := scaling_kernel_bounds hnk (hlo0.trans_lt hu.1)
          (hu.2.trans (hhiB.le.trans hBn))
        simp [F, hu, huB, Real.norm_of_nonneg hbnd.1, hbnd.2]
      · simp [F, hu, Set.indicator_nonneg]
    · have hnull : ∀ᵐ u ∂volume, u ∉ ({(1 - s) * t, t} : Set ℝ) := by
        simp only [ae_iff, not_not]
        exact (Set.toFinite ({(1 - s) * t, t} : Set ℝ)).measure_zero volume
      have hlo_shift := hlo_lim.comp (tendsto_add_atTop_nat K)
      have hhi_shift := hnt.comp (tendsto_add_atTop_nat K)
      have hn_shift := hn_top.comp (tendsto_add_atTop_nat K)
      filter_upwards [hnull] with u hu_not
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu_not
      by_cases hlt1 : u < (1 - s) * t
      · dsimp only [G]
        rw [Set.indicator_of_notMem
          (show u ∉ Set.Ioc ((1 - s) * t) t from fun h ↦ not_lt.mpr h.1.le hlt1) _]
        refine tendsto_const_nhds.congr'
          ((hlo_shift.eventually (Ioi_mem_nhds hlt1)).mono fun k hk ↦ ?_)
        exact (Set.indicator_of_notMem
          (show u ∉ Set.Ioc (lo (k + K)) (hi (k + K)) from fun h ↦ not_lt.mpr h.1.le hk)
          _).symm
      · push Not at hlt1
        have hgt1 : (1 - s) * t < u := lt_of_le_of_ne hlt1 (Ne.symm hu_not.1)
        by_cases hlt2 : u < t
        · dsimp only [G]
          rw [Set.indicator_of_mem (show u ∈ Set.Ioc ((1 - s) * t) t from ⟨hgt1, hlt2.le⟩) _]
          have hlim_u := ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_one_sub_div_pow_nat (a := fun _ : ℕ ↦ u) tendsto_const_nhds
              hn_shift)).div_const u
          refine hlim_u.congr' ?_
          filter_upwards [hlo_shift.eventually (Iio_mem_nhds hgt1),
            (hhi_shift.eventually (Ioi_mem_nhds hlt2)).mono fun _ h ↦ h.le] with k hk1 hk2
          exact (Set.indicator_of_mem
            (show u ∈ Set.Ioc (lo (k + K)) (hi (k + K)) from ⟨hk1, hk2⟩) _).symm
        · push Not at hlt2
          have hgt2 : t < u := lt_of_le_of_ne hlt2 (Ne.symm hu_not.2)
          dsimp only [G]
          rw [Set.indicator_of_notMem
            (show u ∉ Set.Ioc ((1 - s) * t) t from fun h ↦ not_lt.mpr h.2 hgt2) _]
          refine tendsto_const_nhds.congr'
            ((hhi_shift.eventually (Iio_mem_nhds hgt2)).mono fun k hk ↦ ?_)
          exact (Set.indicator_of_notMem
            (show u ∉ Set.Ioc (lo (k + K)) (hi (k + K)) from fun h ↦ not_lt.mpr h.2 hk)
            _).symm
  exact hgn.mul hint_lim

/-- Random record model scaling limit (`\label{Ct_H}`, lines 186–187, 443–454):
as `q → 1⁻` and `n → ∞` with `n(1 - q) → t ≥ 0`, `C_q(n) → C(t)`. -/
theorem tendsto_explicitRecordMaxCov_randomRecordCov
    {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {t : ℝ} (ht : 0 ≤ t)
    {q : ℕ → ℝ} (hq_mem : ∀ᶠ k in atTop, q k ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hnt : Tendsto (fun k ↦ (n k : ℝ) * (1 - q k)) atTop (nhds t)) :
    Tendsto (fun k ↦ explicitRecordMaxCov (q k) f (n k)) atTop (nhds (randomRecordCov f t)) := by
  have hn_pos : ∀ᶠ k in atTop, 1 ≤ n k := hn_top.eventually (Filter.eventually_ge_atTop 1)
  have hnt_le : ∀ᶠ k in atTop, (n k : ℝ) * (1 - q k) ≤ t + 1 :=
    (hnt.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  let I : ℕ → ℝ → ℝ := fun k M ↦
    (1 - (1 - q k) * wetSurvival f M) ^ (n k) *
      ∫ u in Set.Ioc ((n k : ℝ) * (1 - q k / (1 - (1 - q k) * wetSurvival f M)))
          ((n k : ℝ) * (1 - q k)),
        (1 - (1 - u / (n k : ℝ)) ^ (n k)) / u
  have hI_eq : ∀ {k}, q k ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ n k → ∀ M ∈ Set.Ioi (0 : ℝ),
      I k M = ∑ m ∈ Finset.Icc 1 (n k), ((q k) ^ m / (m : ℝ)) *
        (mixedCdf (q k) f M ^ (n k - m) - mixedCdf (q k) f M ^ (n k)) := by
    intro k hk hnk M hM
    have hg_eq := mixedCdf_eq_one_sub (q := q k) (hsum M hM)
    have hs0 := hnonneg M hM; have hs1 := hle1 M hM
    simp_rw [hg_eq]
    exact (sum_Icc_pow_sub_pow_eq_integral hnk hk.1 (by nlinarith [hk.1, hk.2])
      (by nlinarith [hk.1, hk.2])).symm
  have heq : ∀ᶠ k in atTop,
      explicitRecordMaxCov (q k) f (n k) = ∫ M in Set.Ioi (0 : ℝ), I k M := by
    filter_upwards [hq_mem, hn_pos] with k hk hnk
    rw [explicitRecordMaxCov_eq_integral hk.1.le hk.2.le hsum hnonneg hle1 hint (n k)]
    exact setIntegral_congr_fun measurableSet_Ioi fun M hM ↦ (hI_eq hk hnk M hM).symm
  rw [randomRecordCov_def]; refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun M ↦ (t + 1) * wetSurvival f M) ?_ ?_ (hint.const_mul (t + 1)) ?_
  · filter_upwards [hq_mem, hn_pos] with k hk hnk
    have hev_eq : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)), I k M =
        ∑ m ∈ Finset.Icc 1 (n k), ((q k) ^ m / (m : ℝ)) *
          (mixedCdf (q k) f M ^ (n k - m) - mixedCdf (q k) f M ^ (n k)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦ hI_eq hk hnk M hM
    have hterm : ∀ m ∈ Finset.Icc 1 (n k),
        IntegrableOn (fun M ↦ ((q k) ^ m / (m : ℝ)) *
          (mixedCdf (q k) f M ^ (n k - m) - mixedCdf (q k) f M ^ (n k))) (Set.Ioi 0) :=
      fun m hm ↦ (integrableOn_mixedCdf_pow_diff hk.1.le hk.2.le hsum hnonneg hle1 hint
        (Finset.mem_Icc.mp hm).2).const_mul _
    exact ((integrableOn_finset_sum_mem (Finset.Icc 1 (n k)) _
      hterm).1.aestronglyMeasurable).congr (EventuallyEq.symm hev_eq)
  · filter_upwards [hq_mem, hn_pos, hnt_le] with k hk hnk hntk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨hlo, hhi⟩ := integrand_scaling_bounds hnk hk.1 hk.2 (hnonneg M hM) (hle1 M hM)
    rw [Real.norm_of_nonneg hlo]; exact hhi.trans (mul_le_mul_of_nonneg_right hntk (hnonneg M hM))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    exact tendsto_scaling_integrand ht (hnonneg M hM) (hle1 M hM) hq_mem hn_top hnt


/-! ### 3. Laplace Transform of `C(t)` (`\label{Laplace_C}`) -/

private lemma integrableOn_id_mul_exp_neg_Ioi {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-A * t)) (Set.Ioi 0) := by
  refine (ProbabilityTheory.integrableOn_rpow_mul_exp_neg_Ioi
    (by norm_num : (0 : ℝ) < 2) hA).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  norm_num; exact Or.inl (mul_comm t A)

private lemma laplace_inner_integral {s a : ℝ} (hs : 0 < s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t * a) * (einFunc t - einFunc ((1 - a) * t)) * Real.exp (-s * t))
      (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t * a) * (einFunc t - einFunc ((1 - a) * t)) * Real.exp (-s * t) =
      (1 / (s + a)) * Real.log (1 + a / (s + 1)) := by
  by_cases ha_eq0 : a = 0
  · subst ha_eq0; simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
    have hsa : 0 < s + a := by linarith
    let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 - a) * p.1 < p.2 ∧ p.2 ≤ p.1}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℝ := Set.indicator S
      (fun p : ℝ × ℝ ↦ Real.exp (-(s + a) * p.1) * ((1 - Real.exp (-p.2)) / p.2))
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
      (Measurable.indicator (by fun_prop) hS_meas).aestronglyMeasurable
    have hK_slice (t u : ℝ) : K (t, u) = Real.exp (-(s + a) * t) *
        Set.indicator (Set.Ioc ((1 - a) * t) t) (fun v ↦ (1 - Real.exp (-v)) / v) u := by
      by_cases hu : u ∈ Set.Ioc ((1 - a) * t) t
      · have hm : (t, u) ∈ S := hu
        dsimp only [K]; rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu]
      · have hm : (t, u) ∉ S := hu
        dsimp only [K]; rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu, mul_zero]
    have hK_inner_t : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ u, K (t, u) ∂μ =
        Real.exp (-t * a) * (einFunc t - einFunc ((1 - a) * t)) * Real.exp (-s * t) := by
      intro t (ht : 0 < t); simp_rw [hK_slice t]; dsimp only [μ]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioi,
        max_eq_left (mul_nonneg (sub_nonneg.mpr ha1) ht.le),
        ← einFunc_sub_einFunc_eq (mul_nonneg (sub_nonneg.mpr ha1) ht.le)
          (mul_le_of_le_one_left ht.le (sub_le_self 1 ha0)),
        show Real.exp (-(s + a) * t) = Real.exp (-t * a) * Real.exp (-s * t) by
          rw [← Real.exp_add]; ring_nf]
      ring
    have hK_nonneg : ∀ p : ℝ × ℝ, 0 ≤ K p := fun p ↦
      Set.indicator_nonneg (fun q hq ↦ mul_nonneg (Real.exp_pos _).le
        (one_sub_exp_neg_div_nonneg (by nlinarith [hq.1, hq.2]))) p
    have hnorm : ∀ t, ∫ u, ‖K (t, u)‖ ∂μ = ∫ u, K (t, u) ∂μ := fun t ↦
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦
        Real.norm_of_nonneg (hK_nonneg (t, u)))
    have hK_int : Integrable K (μ.prod μ) := by
      rw [MeasureTheory.integrable_prod_iff hK_meas]; refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        simp_rw [hK_slice t]; dsimp only [μ]; refine Integrable.const_mul ?_ _
        rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc,
          IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
          Set.Ioc_inter_Ioi, max_eq_left (mul_nonneg (sub_nonneg.mpr ha1) ht.le)]
        exact (integrableOn_einKernel t).mono_set
          (Set.Ioc_subset_Ioc_left (mul_nonneg (sub_nonneg.mpr ha1) ht.le))
      · refine ((integrableOn_id_mul_exp_neg_Ioi hs).const_mul a).mono' ?_ ?_
        · have hcont_fn : Continuous (fun t : ℝ ↦
              Real.exp (-t * a) * (einFunc t - einFunc ((1 - a) * t)) * Real.exp (-s * t)) :=
            ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
              (continuous_einFunc.sub (continuous_einFunc.comp
                (continuous_const.mul continuous_id)))).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          refine hcont_fn.aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hnorm, hK_inner_t t ht]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          obtain ⟨h1, h2⟩ := recordCovKernel_bounds ht.le ha0 ha1
          rw [hnorm, hK_inner_t t ht, Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
          exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq (by ring)
    have hK_eq_ae : (fun t ↦ ∫ u, K (t, u) ∂μ) =ᵐ[μ] fun t ↦
        Real.exp (-t * a) * (einFunc t - einFunc ((1 - a) * t)) * Real.exp (-s * t) :=
      (ae_restrict_mem measurableSet_Ioi).mono hK_inner_t
    have hK_swap : ∫ t, ∫ u, K (t, u) ∂μ ∂μ = ∫ u, ∫ t, K (t, u) ∂μ ∂μ :=
      MeasureTheory.integral_integral_swap (f := fun t u ↦ K (t, u))
        (hK_int.congr (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ rfl))
    refine ⟨hK_int.integral_prod_left.congr hK_eq_ae, ?_⟩
    rw [← integral_congr_ae hK_eq_ae, hK_swap]
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hinner_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          ∫ t, K (t, u) ∂μ =
            (1 / (s + 1)) * ((Real.exp (-u * (s + 1)) - Real.exp (-u * (s + 2))) / u) := by
        intro u (hu : 0 < u)
        have hind_t : ∀ t ∈ Set.Ioi (0 : ℝ),
            K (t, u) = Set.indicator (Set.Ici u)
              (fun t ↦ Real.exp (-(s + 1) * t) * ((1 - Real.exp (-u)) / u)) t := fun t _ ↦ by
          by_cases htu : t ∈ Set.Ici u
          · have hmem : (t, u) ∈ S := ⟨by rw [sub_self, zero_mul]; exact hu, Set.mem_Ici.mp htu⟩
            dsimp only [K]; rw [Set.indicator_of_mem hmem, Set.indicator_of_mem htu]
          · have hnmem : (t, u) ∉ S := fun h ↦ htu (Set.mem_Ici.mpr h.2)
            dsimp only [K]
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem htu]
        dsimp only [μ]
        rw [setIntegral_congr_fun measurableSet_Ioi hind_t,
          MeasureTheory.integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.mpr (fun _ h ↦ hu.trans_le h),
          MeasureTheory.integral_mul_const, MeasureTheory.integral_Ici_eq_integral_Ioi,
          integral_exp_mul_Ioi (by linarith) u]
        have hs1 : s + 1 ≠ 0 := by linarith
        have hprod : Real.exp (-(s + 1) * u) * Real.exp (-u) = Real.exp (-u * (s + 2)) := by
          rw [← Real.exp_add]; ring_nf
        have hrat : -Real.exp (-(s + 1) * u) / -(s + 1) * ((1 - Real.exp (-u)) / u) =
            (1 / (s + 1)) * ((Real.exp (-(s + 1) * u) * (1 - Real.exp (-u))) / u) := by
          field_simp [hs1, hu.ne']
        rw [hrat, mul_sub, mul_one, hprod, show -(s + 1) * u = -u * (s + 1) by ring]
      dsimp only [μ]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner_u, MeasureTheory.integral_const_mul,
        ProbabilityTheory.frullani_integral_exp (by linarith : 0 < s + 2)
          (by linarith : 0 < s + 1)]
      congr 1; field_simp [(by linarith : s + 1 ≠ 0)]; ring
    · have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
      have h1a : 0 < 1 - a := sub_pos.mpr ha_lt1
      have hinner_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          ∫ t, K (t, u) ∂μ =
            (1 / (s + a)) *
              ((Real.exp (-u * (s + a)) - Real.exp (-u * (s + a + 1))) / u -
               (Real.exp (-u * ((s + a) / (1 - a))) -
                  Real.exp (-u * ((s + a) / (1 - a) + 1))) / u) := by
        intro u (hu : 0 < u)
        have h_u_lt : u < u / (1 - a) := (lt_div_iff₀ h1a).mpr (by nlinarith)
        have hind_t : ∀ t ∈ Set.Ioi (0 : ℝ),
            K (t, u) = Set.indicator (Set.Ico u (u / (1 - a)))
              (fun t ↦ Real.exp (-(s + a) * t) * ((1 - Real.exp (-u)) / u)) t := fun t _ ↦ by
          by_cases htu : t ∈ Set.Ico u (u / (1 - a))
          · have hmem : (t, u) ∈ S := ⟨by linarith [(lt_div_iff₀ h1a).mp htu.2], htu.1⟩
            dsimp only [K]; rw [Set.indicator_of_mem hmem, Set.indicator_of_mem htu]
          · have hnmem : (t, u) ∉ S := fun h ↦
              htu ⟨h.2, (lt_div_iff₀ h1a).mpr (by linarith [h.1])⟩
            dsimp only [K]
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem htu]
        dsimp only [μ]
        rw [setIntegral_congr_fun measurableSet_Ioi hind_t,
          MeasureTheory.integral_indicator measurableSet_Ico,
          Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.mpr
            (show Set.Ico u (u / (1 - a)) ⊆ Set.Ioi 0 from fun _ h ↦ hu.trans_le h.1),
          MeasureTheory.integral_mul_const, MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le h_u_lt.le]
        have hftc : ∫ t in u..(u / (1 - a)), Real.exp (-(s + a) * t) =
            (Real.exp (-(s + a) * u) - Real.exp (-(s + a) * (u / (1 - a)))) / (s + a) := by
          have hderiv : ∀ x ∈ Set.uIcc u (u / (1 - a)),
              HasDerivAt (fun t : ℝ ↦ -Real.exp (-(s + a) * t) / (s + a))
                (Real.exp (-(s + a) * x)) x := fun x _ ↦
            (((hasDerivAt_id x).const_mul (-(s + a))).exp.neg.div_const (s + a)).congr_deriv
              (by simp only [id_eq]; field_simp [hsa.ne'])
          have hint_exp :
              IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(s + a) * t)) volume u (u / (1 - a)) :=
            (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(s + a) * t)).intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]; ring
        have hrat : (Real.exp (-(s + a) * u) - Real.exp (-(s + a) * (u / (1 - a)))) / (s + a) *
            ((1 - Real.exp (-u)) / u) = (1 / (s + a)) *
              ((Real.exp (-(s + a) * u) * (1 - Real.exp (-u))) / u -
               (Real.exp (-(s + a) * (u / (1 - a))) * (1 - Real.exp (-u))) / u) := by
          field_simp [hsa.ne', hu.ne']
        have hp1 : Real.exp (-(s + a) * u) * Real.exp (-u) = Real.exp (-u * (s + a + 1)) := by
          rw [← Real.exp_add]; ring_nf
        have hp2 : Real.exp (-(s + a) * (u / (1 - a))) * Real.exp (-u) =
            Real.exp (-u * ((s + a) / (1 - a) + 1)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hftc, hrat]; simp only [mul_sub, mul_one, hp1, hp2]
        rw [show -(s + a) * u = -u * (s + a) by ring,
          show -(s + a) * (u / (1 - a)) = -u * ((s + a) / (1 - a)) by ring]
      dsimp only [μ]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner_u, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub (ProbabilityTheory.frullani_integrableOn (by linarith) hsa)
          (ProbabilityTheory.frullani_integrableOn (by positivity) (div_pos hsa h1a)),
        ProbabilityTheory.frullani_integral_exp (by linarith) hsa,
        ProbabilityTheory.frullani_integral_exp (by positivity) (div_pos hsa h1a)]
      have hpos1 : 0 < (s + a + 1) / (s + a) := by positivity
      have hpos2 : 0 < ((s + a) / (1 - a) + 1) / ((s + a) / (1 - a)) := by positivity
      rw [← Real.log_div hpos1.ne' hpos2.ne']
      congr 1; field_simp [hsa.ne', h1a.ne', (by linarith : s + 1 ≠ 0)]; ring

/-- Laplace transform of the random-record-model covariance (`\label{Laplace_C}`, lines 439–441):
for `0 < s`, `∫_0^∞ C(t) e^{-s t} dt = ∫_0^∞ (s + F̄(M))^{-1} log(1 + F̄(M) / (s + 1)) dM`. -/
theorem laplace_randomRecordCov
    {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hmeas : AEStronglyMeasurable (wetSurvival f) (volume.restrict (Set.Ioi 0)))
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), randomRecordCov f t * Real.exp (-s * t) =
      ∫ M in Set.Ioi (0 : ℝ),
        (1 / (s + wetSurvival f M)) * Real.log (1 + wetSurvival f M / (s + 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let G : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-p.1 * wetSurvival f p.2) *
      (einFunc p.1 - einFunc ((1 - wetSurvival f p.2) * p.1)) * Real.exp (-s * p.1)
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) := by
    have ht : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) :=
      measurable_fst.aestronglyMeasurable
    have hM : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ wetSurvival f p.2) (μ.prod μ) :=
      hmeas.comp_snd
    exact ((Real.continuous_exp.comp_aestronglyMeasurable (ht.neg.mul hM)).mul
      ((continuous_einFunc.comp_aestronglyMeasurable ht).sub
        (continuous_einFunc.comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.sub hM).mul ht)))).mul
      (Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul ht))
  have hG_int : Integrable G (μ.prod μ) := by
    refine ((integrableOn_id_mul_exp_neg_Ioi hs).mul_prod hint).mono' hG_meas ?_
    have hprod_mem : ∀ᵐ p ∂(μ.prod μ), p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hprod_mem] with p hp
    obtain ⟨hlo, hhi⟩ := recordCovKernel_bounds hp.1.le (hnonneg p.2 hp.2) (hle1 p.2 hp.2)
    rw [Real.norm_of_nonneg (mul_nonneg hlo (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le).trans_eq (by ring)
  have hlhs : ∫ t in Set.Ioi (0 : ℝ), randomRecordCov f t * Real.exp (-s * t) =
      ∫ t, ∫ M, G (t, M) ∂μ ∂μ := by
    dsimp only [μ]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [randomRecordCov_def, ← MeasureTheory.integral_mul_const]
  rw [hlhs, MeasureTheory.integral_integral_swap hG_int]
  dsimp only [μ]
  exact setIntegral_congr_fun measurableSet_Ioi fun M hM ↦
    (laplace_inner_integral hs (hnonneg M hM) (hle1 M hM)).2

/-! ### 4. Universal Small-`t` Linear Scaling (Line 187) -/

private lemma einFunc_div_self_bounds {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    c * (1 - c * t) ≤ einFunc (c * t) / t ∧ einFunc (c * t) / t ≤ c := by
  have hct0 : 0 ≤ c * t := mul_nonneg hc ht.le
  rw [le_div_iff₀ ht, div_le_iff₀ ht, einFunc_def]
  refine ⟨?_, ?_⟩
  · calc
      c * (1 - c * t) * t = ∫ _ in Set.Ioc 0 (c * t), (1 - c * t) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hct0, smul_eq_mul]; ring
      _ ≤ ∫ u in Set.Ioc 0 (c * t), (1 - Real.exp (-u)) / u := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (integrableOn_einKernel (c * t)) measurableSet_Ioc fun u hu ↦ ?_
        have h1u : 0 < 1 + u := by linarith [hu.1]
        have hexp_le : Real.exp (-u) ≤ (1 + u)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ h1u (by linarith [Real.add_one_le_exp u])
        have hdiv_ge : (1 + u)⁻¹ ≤ (1 - Real.exp (-u)) / u := by
          rw [le_div_iff₀ hu.1]
          have hmul1 : (1 + u)⁻¹ * u = 1 - (1 + u)⁻¹ := by field_simp [h1u.ne']; ring
          linarith
        have hlin_le : 1 - u ≤ (1 + u)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ h1u]; nlinarith [sq_nonneg u]
        linarith [hu.2]
  · have h := einFunc_le_self hct0; rw [einFunc_def] at h; linarith [show c * t = t * c by ring]

private lemma tendsto_einFunc_div_self {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ ↦ einFunc (c * t) / t) (𝓝[>] 0) (nhds c) := by
  have hlo0 : Tendsto (fun t : ℝ ↦ c * (1 - c * t)) (nhds 0) (nhds c) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ c * (1 - c * t)).tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo0.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_ <;>
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    first | exact (einFunc_div_self_bounds hc ht).1 | exact (einFunc_div_self_bounds hc ht).2

/-- Universal small-`t` linear scaling `C(t) / t → μ_1` as `t → 0⁺` (line 187). -/
theorem tendsto_randomRecordCov_div_self
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    Tendsto (fun t : ℝ ↦ randomRecordCov f t / t) (𝓝[>] 0) (nhds (firstTailMoment f)) := by
  rw [firstTailMoment_def]
  refine Tendsto.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [randomRecordCov_def, ← MeasureTheory.integral_div]) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (wetSurvival f) ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact ((continuous_recordCovKernel t).div_const t).comp_aestronglyMeasurable
      hint.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨hlo, hhi⟩ := recordCovKernel_bounds ht.le (hnonneg M hM) (hle1 M hM)
    rw [Real.norm_of_nonneg (div_nonneg hlo ht.le), div_le_iff₀ ht]
    exact hhi.trans_eq (mul_comm _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t * wetSurvival f M)) (𝓝[>] 0) (nhds 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-t * wetSurvival f M)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1_lim : Tendsto (fun t : ℝ ↦ einFunc t / t) (𝓝[>] 0) (nhds 1) := by
      simpa using tendsto_einFunc_div_self zero_le_one
    have h2_lim := tendsto_einFunc_div_self (sub_nonneg.mpr (hle1 M hM))
    have hlim := hexp_lim.mul (h1_lim.sub h2_lim)
    rw [one_mul, sub_sub_cancel] at hlim
    exact hlim.congr fun t ↦ by ring

/-! ### 5. Positivity, Large-`t` Decay, and Non-Monotonicity of `C(t)` -/

private lemma einFunc_sub_einFunc_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    0 < einFunc y - einFunc x := by
  rw [einFunc_sub_einFunc_eq hx hxy.le]
  have hint : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc x y) :=
    (integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc x y)] fun u : ℝ ↦ (1 - Real.exp (-u)) / u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
      one_sub_exp_neg_div_nonneg (hx.trans hu.1.le)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub :
      Set.Ioo x y ⊆ Function.support (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) ∩ Set.Ioc x y := by
    intro u hu
    have hu0 : 0 < u := hx.trans_lt hu.1
    exact ⟨ne_of_gt (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0))) hu0),
      ⟨hu.1, hu.2.le⟩⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith

/-- Strict positivity `C(t) > 0` for `t > 0` whenever `0 ≤ F̄(M) ≤ 1` on `(0, ∞)`, `F̄` is
integrable on `(0, ∞)`, and `μ_1 > 0` (line 187). -/
theorem randomRecordCov_pos
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f)
    {t : ℝ} (ht : 0 < t) :
    0 < randomRecordCov f t := by
  let g : ℝ → ℝ := fun M ↦
    Real.exp (-t * wetSurvival f M) * (einFunc t - einFunc ((1 - wetSurvival f M) * t))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine (hint.const_mul t).mono'
      ((continuous_recordCovKernel t).comp_aestronglyMeasurable hint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨hlo, hhi⟩ := recordCovKernel_bounds ht.le (hnonneg M hM) (hle1 M hM)
    rw [Real.norm_of_nonneg hlo]; exact hhi
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦
      (recordCovKernel_bounds ht.le (hnonneg M hM) (hle1 M hM)).1
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] wetSurvival f :=
    (ae_restrict_mem measurableSet_Ioi).mono hnonneg
  rw [firstTailMoment_def,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hf_nn hint] at hμ1
  rw [randomRecordCov_def]
  change 0 < ∫ M in Set.Ioi 0, g M
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  have hsub : Function.support (wetSurvival f) ∩ Set.Ioi 0 ⊆ Function.support g ∩ Set.Ioi 0 := by
    intro M ⟨hM_supp, hM⟩
    have hs_pos : 0 < wetSurvival f M :=
      lt_of_le_of_ne (hnonneg M hM) (Ne.symm (Function.mem_support.mp hM_supp))
    have hlt : (1 - wetSurvival f M) * t < t := by nlinarith
    have hdiff_pos := einFunc_sub_einFunc_pos (mul_nonneg (sub_nonneg.mpr (hle1 M hM)) ht.le) hlt
    exact ⟨ne_of_gt (mul_pos (Real.exp_pos _) hdiff_pos), hM⟩
  exact lt_of_lt_of_le hμ1 (measure_mono hsub)

private lemma einFunc_sub_einFunc_le_two_mul {t s : ℝ} (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) ≤ 2 * s := by
  have hlo0 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht.le
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht.le (sub_le_self 1 hs0)
  by_cases hs_half : s ≤ 1 / 2
  · have hdiff : einFunc t - einFunc ((1 - s) * t) ≤ 2 * s := by
      rw [einFunc_sub_einFunc_eq hlo0 hlot]
      calc
        ∫ u in Set.Ioc ((1 - s) * t) t, (1 - Real.exp (-u)) / u
          ≤ ∫ _ in Set.Ioc ((1 - s) * t) t, (2 / t) := by
            refine setIntegral_mono_on
              ((integrableOn_einKernel t).mono_set (Set.Ioc_subset_Ioc_left hlo0))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
            have hu_ge : t / 2 < u := lt_of_le_of_lt (by nlinarith) hu.1
            have h1e : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
            exact (div_le_div_of_nonneg_right h1e (by linarith)).trans
              ((div_le_div_iff₀ (by linarith) ht).mpr (by linarith))
        _ = (2 / t) * (t - (1 - s) * t) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hlot), smul_eq_mul]; ring
        _ = 2 * s := by field_simp [ht.ne']; ring
    have hexp1 : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hexp1 (einFunc_sub_einFunc_nonneg hlo0 hlot)).trans
      (by linarith)
  · push Not at hs_half
    have h1 := einFunc_sub_einFunc_nonneg hlo0 hlot
    have h2 := einFunc_sub_einFunc_le_sub hlo0 hlot
    have hexp_le : Real.exp (-t * s) ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have ht_exp : t * Real.exp (-t / 2) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (t / 2)] : t / 2 ≤ Real.exp (t / 2))
        (Real.exp_pos (-t / 2)).le
      rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero] at hmul; linarith
    calc
      Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t))
        ≤ Real.exp (-t / 2) * (t - (1 - s) * t) := mul_le_mul hexp_le h2 h1 (Real.exp_pos _).le
      _ = (t * Real.exp (-t / 2)) * s := by ring
      _ ≤ 2 * s := mul_le_mul_of_nonneg_right ht_exp hs0

/-- Universal large-`t` decay `C(t) → 0` as `t → +∞` whenever `0 ≤ F̄(M) ≤ 1` on `(0, ∞)` and
`F̄` is integrable on `(0, ∞)`. -/
theorem tendsto_randomRecordCov_atTop
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    Tendsto (randomRecordCov f) atTop (nhds 0) := by
  have h0 : nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)) = nhds (0 : ℝ) := by simp
  rw [show randomRecordCov f = fun t ↦ ∫ M in Set.Ioi 0, Real.exp (-t * wetSurvival f M) *
      (einFunc t - einFunc ((1 - wetSurvival f M) * t)) from funext (randomRecordCov_def f), ← h0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (G := ℝ) (l := (atTop : Filter ℝ)) (fun M ↦ 2 * wetSurvival f M) ?_ ?_ (hint.const_mul 2) ?_
  · exact Filter.Eventually.of_forall fun t ↦
      (continuous_recordCovKernel t).comp_aestronglyMeasurable hint.aestronglyMeasurable
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    rw [Real.norm_of_nonneg (recordCovKernel_bounds ht.le (hnonneg M hM) (hle1 M hM)).1]
    exact einFunc_sub_einFunc_le_two_mul ht (hnonneg M hM) (hle1 M hM)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    have hs0 := hnonneg M hM; have hs1 := hle1 M hM
    by_cases hs_zero : wetSurvival f M = 0
    · simp [hs_zero]
    · have hs_pos : 0 < wetSurvival f M := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hlim_hi : Tendsto
          (fun t : ℝ ↦ (wetSurvival f M * t) * Real.exp (-(wetSurvival f M * t)))
          atTop (nhds 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hs_pos)
        exact h.congr fun t ↦ by simp [pow_one]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        exact (recordCovKernel_bounds ht hs0 hs1).1
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        have hle := einFunc_sub_einFunc_le_sub (mul_nonneg (sub_nonneg.mpr hs1) ht)
          (mul_le_of_le_one_left ht (sub_le_self 1 hs0))
        exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq (by ring)

/-- Non-monotonicity of `C(t)` (line 187): under `0 ≤ F̄(M) ≤ 1`, integrability of `F̄` on
`(0, ∞)`, and `μ_1 > 0`, `C(t)` strictly exceeds `C(0) = 0` at `t_1 = 1` and drops strictly below
`C(t_1)` at some `t_2 > t_1`. -/
theorem randomRecordCov_nonmonotone
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      randomRecordCov f 0 < randomRecordCov f t₁ ∧
      randomRecordCov f t₂ < randomRecordCov f t₁ := by
  have hpos : 0 < randomRecordCov f 1 := randomRecordCov_pos hnonneg hle1 hint hμ1 zero_lt_one
  have hev : ∀ᶠ t : ℝ in atTop, 1 < t ∧ randomRecordCov f t < randomRecordCov f 1 :=
    (Filter.eventually_gt_atTop 1).and
      ((tendsto_randomRecordCov_atTop hnonneg hle1 hint).eventually (Iio_mem_nhds hpos))
  obtain ⟨t₂, ht₂_gt, ht₂_lt⟩ := hev.exists
  exact ⟨1, t₂, zero_lt_one, ht₂_gt, by rw [randomRecordCov_zero]; exact hpos, ht₂_lt⟩

end Papers.arxiv_2610_23217
