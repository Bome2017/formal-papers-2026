module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07516.IdentifiableFunctionals
public import Papers.arxiv_2607_07516.TvConsistency

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Poisson Triangular Arrays, Star-Shaped Mixtures, and Uniform Tail Bounds

Formalization of Section 4.3, Example 4 (`ConsistentVerII2.tex`,
lines 535–549) of Greenshtein and Ritov (`arXiv:2607.07516`):

1. **Sparse triangular-array Poisson counterexample**: when $m = m_n > n^2$, any $n$-point
   empirical distribution stays separated in total variation from the discrete uniform
   distribution on $\{1, \dots, m\}$ ($\| \hat p_n - u_m \|_{TV} \ge 1 - n/m > 1 - 1/n$),
   single-observation Poisson likelihoods are uniquely maximized at $\theta = k$, and rescaling
   by $1/m$ converges weakly to $\mathrm{Unif}(0, 1)$ (`finUniformMeasure`,
   `empiricalPointMassMeasure`, `rescaledUniformMeasure`, `poissonPmf_le_self`,
   `poisson_triangular_counterexample`).
2. **Star-shaped size-biased mixture log-likelihood**: for $f_G(y) = y g(y) + G(y)/m$, the
   leading-order log-likelihood $\sum_{i=1}^n \log(Y_i g(Y_i))$ decomposes as
   $\sum_{i=1}^n \log Y_i + \sum_{i=1}^n \log g(Y_i)$, yielding the same maximizer as
   $\sum_{i=1}^n \log g(Y_i)$ (`starShapedDensity`, `starShapedLeadingDensity`,
   `starShaped_sizeBiased_logLik_eq`, `starShaped_sizeBiased_logLik_iff`).
3. **Uniform Poisson mixture bounds under median and second-moment conditions**: if
   $G([\alpha, \infty)) \ge 1/2$ ($\alpha > 0$) and $\int \theta^2\, dG(\theta) \le \beta$, then
   every $j \le m$ admits a uniform positive lower bound on $f_G(j)$, and the upper tail
   satisfies $\sum_{j \ge m} f_G(j) \le 2^{-m/2} + 4\beta/m^2$
   (`poisson_mixtureDensity_ge_of_median_secondMoment`,
   `poisson_mixtureDensity_tail_le_chernoff_markov`).

## Main declarations

- `Papers.«arxiv-2607.07516».finUniformMeasure`
- `Papers.«arxiv-2607.07516».empiricalPointMassMeasure`
- `Papers.«arxiv-2607.07516».rescaledUniformMeasure`
- `Papers.«arxiv-2607.07516».poissonPmf_le_self`
- `Papers.«arxiv-2607.07516».poisson_triangular_counterexample`
- `Papers.«arxiv-2607.07516».starShapedDensity`
- `Papers.«arxiv-2607.07516».starShapedLeadingDensity`
- `Papers.«arxiv-2607.07516».starShaped_sizeBiased_logLik_eq`
- `Papers.«arxiv-2607.07516».starShaped_sizeBiased_logLik_iff`
- `Papers.«arxiv-2607.07516».poisson_mixtureDensity_ge_of_median_secondMoment`
- `Papers.«arxiv-2607.07516».poisson_mixtureDensity_tail_le_chernoff_markov`

## Source correspondence

From `ConsistentVerII2.tex`:
- **Section 4.3, Example 4** (lines 535–549): sparse triangular-array Poisson non-convergence in
  total variation vs. rescaled uniform convergence, star-shaped size-biased MLE, and uniform
  Poisson mixture lower and tail bounds.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2607_07516

/-! ### Part 1: Sparse triangular-array Poisson counterexample -/

section SparseTriangularPoisson

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Discrete uniform probability measure on $\{1, \dots, m\} \subset \mathbb{N}$ (for $m \ge 1$,
and the zero measure for $m = 0$). -/
@[expose] def finUniformMeasure (m : ℕ) : Measure ℕ :=
  ENNReal.ofReal ((m : ℝ)⁻¹) • ∑ j ∈ Finset.Icc 1 m, Measure.dirac j

lemma finUniformMeasure_def (m : ℕ) :
    finUniformMeasure m =
      ENNReal.ofReal ((m : ℝ)⁻¹) • ∑ j ∈ Finset.Icc 1 m, Measure.dirac j := rfl

lemma isProbabilityMeasure_finUniformMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (finUniformMeasure m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨?_⟩
  simp only [finUniformMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    finset_sum_measure_apply, measure_univ, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
    inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]

lemma finUniformMeasure_real_singleton {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (finUniformMeasure m).real {j} = if 1 ≤ j ∧ j ≤ m then (m : ℝ)⁻¹ else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  simp only [finUniformMeasure_def, measureReal_def, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, finset_sum_measure_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le)]
  have hsum : (∑ k ∈ Finset.Icc 1 m, Measure.dirac k {j}).toReal =
      if 1 ≤ j ∧ j ≤ m then 1 else 0 := by
    rw [ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _]
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        (Measure.dirac k {j}).toReal = if j = k then 1 else 0 := fun k _ ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton j)]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    rw [Finset.sum_congr rfl hterm]
    by_cases hj : 1 ≤ j ∧ j ≤ m
    · have hj_mem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr hj
      simp [hj, hj_mem]
    · have hj_nmem : j ∉ Finset.Icc 1 m := fun h ↦ hj (Finset.mem_Icc.mp h)
      simp [hj, hj_nmem]
  rw [hsum]
  split_ifs <;> ring

/-- Empirical probability measure $n^{-1} \sum_{i=1}^n \delta_{Y_i}$ on `ℕ`. -/
@[expose] def empiricalPointMassMeasure {n : ℕ} (Y : Fin n → ℕ) : Measure ℕ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ i : Fin n, Measure.dirac (Y i)

lemma empiricalPointMassMeasure_def {n : ℕ} (Y : Fin n → ℕ) :
    empiricalPointMassMeasure Y =
      ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ i : Fin n, Measure.dirac (Y i) := rfl

lemma isProbabilityMeasure_empiricalPointMassMeasure {n : ℕ} (hn : 0 < n) (Y : Fin n → ℕ) :
    IsProbabilityMeasure (empiricalPointMassMeasure Y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨?_⟩
  simp only [empiricalPointMassMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    finset_sum_measure_apply, measure_univ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
    inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]

lemma empiricalPointMassMeasure_real_singleton {n : ℕ} (hn : 0 < n) (Y : Fin n → ℕ) (j : ℕ) :
    (empiricalPointMassMeasure Y).real {j} =
      (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ Y i = j).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [empiricalPointMassMeasure_def, measureReal_def, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, finset_sum_measure_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le),
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  have hterm : ∀ i : Fin n, (Measure.dirac (Y i) {j}).toReal = if Y i = j then 1 else 0 :=
    fun i ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton j)]
      by_cases hij : Y i = j
      · simp [hij]
      · simp [hij]
  simp only [hterm, Finset.sum_boole]

/-- Rescaled uniform probability measure on `[0, 1]`, obtained as the pushforward of
`finUniformMeasure m` under $y \mapsto y / m$. -/
@[expose] def rescaledUniformMeasure (m : ℕ) : Measure ℝ :=
  (finUniformMeasure m).map (fun y : ℕ ↦ (y : ℝ) / (m : ℝ))

lemma rescaledUniformMeasure_def (m : ℕ) :
    rescaledUniformMeasure m =
      (finUniformMeasure m).map (fun y : ℕ ↦ (y : ℝ) / (m : ℝ)) := rfl

/-- Single-observation Poisson likelihood optimality: for every $k \in \mathbb{N}$ and
$\theta \ge 0$, `poissonPmf θ k ≤ poissonPmf k k`. -/
theorem poissonPmf_le_self (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    poissonPmf θ k ≤ poissonPmf (k : ℝ) k := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  simp only [poissonPmf_apply]
  refine div_le_div_of_nonneg_right ?_ hfac_pos.le
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · by_cases hk : k = 0
    · subst hk; simp
    · rw [zero_pow hk, mul_zero]
      exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Nat.cast_nonneg k) k)
  · by_cases hk : k = 0
    · subst hk
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hθ_pos.le)
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hlog : Real.log (θ / (k : ℝ)) ≤ θ / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hθ_pos hk_pos)
      rw [Real.log_div hθ_pos.ne' hk_pos.ne'] at hlog
      have hmul : (k : ℝ) * (Real.log θ - Real.log (k : ℝ)) ≤ θ - (k : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlog hk_pos.le
        have h2 : (k : ℝ) * (θ / (k : ℝ) - 1) = θ - (k : ℝ) := by
          field_simp [hk_pos.ne']
        linarith
      have hexp_le : Real.exp ((k : ℝ) * Real.log θ - θ) ≤
          Real.exp ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpow_θ : Real.exp (-θ) * θ ^ k = Real.exp ((k : ℝ) * Real.log θ - θ) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hθ_pos, mul_comm]
      have hpow_k : Real.exp (-(k : ℝ)) * (k : ℝ) ^ k =
          Real.exp ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hk_pos, mul_comm]
      rwa [hpow_θ, hpow_k]

private lemma summable_abs_sub_empirical_finUniform {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (Y : Fin n → ℕ) :
    Summable fun j : ℕ ↦
      |(empiricalPointMassMeasure Y).real {j} - (finUniformMeasure m).real {j}| := by
  let S : Finset ℕ := Finset.Icc 1 m ∪ Finset.univ.image Y
  refine summable_of_ne_finset_zero (s := S) fun j hj ↦ ?_
  have hj1 : j ∉ Finset.Icc 1 m := fun h ↦ hj (Finset.mem_union_left _ h)
  have hj2 : j ∉ Finset.univ.image Y := fun h ↦ hj (Finset.mem_union_right _ h)
  have hj_cond : ¬ (1 ≤ j ∧ j ≤ m) := fun h ↦ hj1 (Finset.mem_Icc.mpr h)
  have hcard : (Finset.univ.filter fun i : Fin n ↦ Y i = j).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hij
    exact hj2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hij⟩)
  simp [finUniformMeasure_real_singleton hm, empiricalPointMassMeasure_real_singleton hn,
    hj_cond, hcard]

private lemma integrable_finset_dirac_sum (s : Finset ℕ) (g : ℕ → ℝ) :
    Integrable g (∑ j ∈ s, Measure.dirac j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_finset_dirac_sum (s : Finset ℕ) (g : ℕ → ℝ) :
    (∫ x : ℕ, g x ∂∑ j ∈ s, Measure.dirac j) = ∑ j ∈ s, g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        integral_add_measure (integrable_dirac (by simp)) (integrable_finset_dirac_sum s g),
        integral_dirac, ih, Finset.sum_insert ha]

private lemma integral_rescaledUniformMeasure {m : ℕ} (hm : 1 ≤ m) (φ : ℝ →ᵇ ℝ) :
    ∫ x, φ x ∂rescaledUniformMeasure m =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, φ ((j : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmeas : Measurable (fun y : ℕ ↦ (y : ℝ) / (m : ℝ)) := measurable_of_countable _
  rw [rescaledUniformMeasure_def, integral_map hmeas.aemeasurable φ.continuous.aestronglyMeasurable]
  simp only [finUniformMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le), smul_eq_mul]
  rw [integral_finset_dirac_sum]

private lemma tendsto_integral_rescaledUniformMeasure (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ ↦ ∫ x, φ x ∂rescaledUniformMeasure m) atTop
      (nhds (∫ x in (0 : ℝ)..1, φ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif : UniformContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  rcases hunif (ε / 2) (half_pos hε) with ⟨δ, hδ_pos, hδ⟩
  rcases exists_nat_gt (1 / δ) with ⟨M₀, hM₀⟩
  refine ⟨max 1 M₀, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left 1 M₀) hm
  have hmM : M₀ ≤ m := le_trans (le_max_right 1 M₀) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_inv_lt : (m : ℝ)⁻¹ < δ := by
    rw [one_div] at hM₀
    rw [inv_lt_comm₀ hm_pos hδ_pos]
    exact hM₀.trans_le (Nat.cast_le.mpr hmM)
  rw [integral_rescaledUniformMeasure hm1]
  have hint_eq : (∫ x in (0 : ℝ)..1, φ x) =
      ∑ k ∈ Finset.range m, ∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), φ x := by
    have hpart : ∀ k : ℕ, ∫ x in (0 : ℝ)..(((k : ℕ) : ℝ) / (m : ℝ)), φ x =
        ∑ i ∈ Finset.range k,
          ∫ x in ((i : ℝ) / (m : ℝ))..(((i + 1 : ℕ) : ℝ) / (m : ℝ)), φ x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (φ.continuous.intervalIntegrable _ _)
            (φ.continuous.intervalIntegrable _ _)).symm
    have hm_end : ((m : ℕ) : ℝ) / (m : ℝ) = 1 := div_self hm_pos.ne'
    simpa [hm_end] using hpart m
  have hsum_shift : ∑ j ∈ Finset.Icc 1 m, φ ((j : ℝ) / (m : ℝ)) =
      ∑ k ∈ Finset.range m, φ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, ← Finset.sum_Ico_add' _ 0 m 1]
    simp
  have hsum_const : (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, φ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) =
      ∑ k ∈ Finset.range m,
        ∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
          φ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - ((k : ℝ) / (m : ℝ)) = (m : ℝ)⁻¹ := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [hlen, mul_comm]
  rw [hsum_shift, hsum_const, hint_eq, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k ∈ Finset.range m,
      ‖(∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
          φ (((k + 1 : ℕ) : ℝ) / (m : ℝ))) -
        ∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), φ x‖ ≤
      (ε / 2) * ((((k + 1 : ℕ) : ℝ) / (m : ℝ)) - ((k : ℝ) / (m : ℝ))) := fun k hk ↦ by
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hab : (k : ℝ) / (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ k)
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (φ.continuous.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (ae_of_all _ fun x hx ↦ ?_)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    rw [Set.uIoc_of_le hab] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_trans (by positivity) hx.1.le, hx.2.trans ?_⟩
      rw [div_le_one hm_pos]
      exact Nat.cast_le.mpr hk_lt
    have hy_mem : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hm_pos]
      exact Nat.cast_le.mpr hk_lt
    have hdist_xy : dist (((k + 1 : ℕ) : ℝ) / (m : ℝ)) x ≤ (m : ℝ)⁻¹ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      have hlen : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - ((k : ℝ) / (m : ℝ)) = (m : ℝ)⁻¹ := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith [hx.1]
    exact (hδ _ hy_mem _ hx_mem (hdist_xy.trans_lt hm_inv_lt)).le
  calc ‖∑ k ∈ Finset.range m,
          ((∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
              φ (((k + 1 : ℕ) : ℝ) / (m : ℝ))) -
            ∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), φ x)‖
      ≤ ∑ k ∈ Finset.range m,
          ‖(∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
              φ (((k + 1 : ℕ) : ℝ) / (m : ℝ))) -
            ∫ x in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), φ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m,
          (ε / 2) * ((((k + 1 : ℕ) : ℝ) / (m : ℝ)) - ((k : ℝ) / (m : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = ε / 2 := by
        rw [← Finset.mul_sum]
        have htel : ∑ k ∈ Finset.range m,
            ((((k + 1 : ℕ) : ℝ) / (m : ℝ)) - ((k : ℝ) / (m : ℝ))) = 1 := by
          have : ∀ k : ℕ, ∑ i ∈ Finset.range k,
              ((((i + 1 : ℕ) : ℝ) / (m : ℝ)) - ((i : ℝ) / (m : ℝ))) = (k : ℝ) / (m : ℝ) := by
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih]; ring
          rw [this m, div_self hm_pos.ne']
        rw [htel, mul_one]
    _ < ε := half_lt_self hε

/-- **Example 4, Part 1 (`ConsistentVerII2.tex`, lines 536–537)**:
1. Whenever $m > n^2$ and $n \ge 1$, any $n$-point empirical probability measure on $\mathbb{N}$
   has total-variation distance at least $1 - n / m > 1 - 1 / n$ from `finUniformMeasure m`
   (so total-variation consistency fails along sparse triangular arrays with $m_n > n^2$).
2. Under rescaling $y \mapsto y / m$, `rescaledUniformMeasure m` converges weakly to the
   Lebesgue measure on $[0, 1]$ (`∫ x in 0..1, φ x` for all `φ : ℝ →ᵇ ℝ`). -/
theorem poisson_triangular_counterexample :
    (∀ {n m : ℕ}, 1 ≤ n → n ^ 2 < m → ∀ Y : Fin n → ℕ,
      1 - 1 / (n : ℝ) <
        pmfTvDist (fun j ↦ (empiricalPointMassMeasure Y).real {j})
          (fun j ↦ (finUniformMeasure m).real {j})) ∧
    (∀ φ : ℝ →ᵇ ℝ,
      Tendsto (fun m : ℕ ↦ ∫ x, φ x ∂rescaledUniformMeasure m) atTop
        (nhds (∫ x in (0 : ℝ)..1, φ x))) := by
  refine ⟨?_, tendsto_integral_rescaledUniformMeasure⟩
  intro n m hn hnm Y
  have hm : 1 ≤ m := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let U : Finset ℕ := (Finset.Icc 1 m) \ (Finset.univ.image Y)
  have hU_sub : U ⊆ Finset.Icc 1 m := Finset.sdiff_subset
  have hU_card : m - n ≤ U.card := by
    have h1 := Finset.le_card_sdiff (Finset.univ.image Y) (Finset.Icc 1 m)
    have h2 : (Finset.Icc 1 m).card = m := by simp
    have h3 : (Finset.univ.image Y).card ≤ n :=
      (Finset.card_image_le).trans (by simp)
    dsimp only [U]
    omega
  have hsum_le : ∑ j ∈ U,
      |(empiricalPointMassMeasure Y).real {j} - (finUniformMeasure m).real {j}| ≤
      pmfTvDist (fun j ↦ (empiricalPointMassMeasure Y).real {j})
        (fun j ↦ (finUniformMeasure m).real {j}) := by
    rw [pmfTvDist_apply]
    exact (summable_abs_sub_empirical_finUniform hn hm Y).sum_le_tsum U
      (fun _ _ ↦ abs_nonneg _)
  have hU_val : ∀ j ∈ U,
      |(empiricalPointMassMeasure Y).real {j} - (finUniformMeasure m).real {j}| = (m : ℝ)⁻¹ :=
    fun j hj ↦ by
      have hj_icc : 1 ≤ j ∧ j ≤ m := Finset.mem_Icc.mp (hU_sub hj)
      have hj_nimg : j ∉ Finset.univ.image Y := (Finset.mem_sdiff.mp hj).2
      have hcard : (Finset.univ.filter fun i : Fin n ↦ Y i = j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hij
        exact hj_nimg (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hij⟩)
      simp [finUniformMeasure_real_singleton hm, empiricalPointMassMeasure_real_singleton hn,
        hj_icc, hcard, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  have hU_sum : ∑ j ∈ U,
      |(empiricalPointMassMeasure Y).real {j} - (finUniformMeasure m).real {j}| =
      (U.card : ℝ) * (m : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl hU_val, Finset.sum_const, nsmul_eq_mul]
  have hmn_le : (m : ℝ) - (n : ℝ) ≤ (U.card : ℝ) := by
    have hle : (m - n : ℕ) ≤ U.card := hU_card
    have hnm_le : n ≤ m := by nlinarith
    have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm_le
    exact hcast ▸ Nat.cast_le.mpr hle
  have hlower : 1 - (n : ℝ) / (m : ℝ) ≤ (U.card : ℝ) * (m : ℝ)⁻¹ := by
    calc 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) * (m : ℝ)⁻¹ := by
          field_simp [hm_pos.ne']
      _ ≤ (U.card : ℝ) * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hmn_le (inv_nonneg.mpr hm_pos.le)
  have hstrict : 1 - 1 / (n : ℝ) < 1 - (n : ℝ) / (m : ℝ) := by
    have hn2_lt : (n : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast hnm
    have hdiv_lt : (n : ℝ) / (m : ℝ) < 1 / (n : ℝ) := by
      rw [div_lt_div_iff₀ hm_pos hn_pos]
      nlinarith
    linarith
  linarith

end SparseTriangularPoisson

/-! ### Part 2: Star-shaped size-biased mixture log-likelihood -/

section StarShapedSizeBiased

/-- Star-shaped mixture density $f_G(y) = y g(y) + G(y) / m$ in Example 4 (line 538). -/
@[expose] def starShapedDensity (m : ℕ) (g G : ℕ → ℝ) (y : ℕ) : ℝ :=
  (y : ℝ) * g y + G y / (m : ℝ)

lemma starShapedDensity_def (m : ℕ) (g G : ℕ → ℝ) (y : ℕ) :
    starShapedDensity m g G y = (y : ℝ) * g y + G y / (m : ℝ) := rfl

/-- Leading size-biased term $y g(y)$ of `starShapedDensity` in Example 4 (line 540). -/
@[expose] def starShapedLeadingDensity (g : ℕ → ℝ) (y : ℕ) : ℝ :=
  (y : ℝ) * g y

lemma starShapedLeadingDensity_def (g : ℕ → ℝ) (y : ℕ) :
    starShapedLeadingDensity g y = (y : ℝ) * g y := rfl

/-- **Example 4, Part 2a (`ConsistentVerII2.tex`, lines 540–544)**: for positive observations
$Y_1, \dots, Y_n \ge 1$ and $g(Y_i) > 0$,
$\sum_{i=1}^n \log(Y_i g(Y_i)) = \sum_{i=1}^n \log Y_i + \sum_{i=1}^n \log g(Y_i)$. -/
theorem starShaped_sizeBiased_logLik_eq {n : ℕ} {Y : Fin n → ℕ} {g : ℕ → ℝ}
    (hY : ∀ i : Fin n, 0 < Y i) (hg : ∀ i : Fin n, 0 < g (Y i)) :
    (∑ i : Fin n, Real.log (starShapedLeadingDensity g (Y i))) =
      (∑ i : Fin n, Real.log (Y i : ℝ)) + ∑ i : Fin n, Real.log (g (Y i)) := by
  have hterm : ∀ i ∈ Finset.univ,
      Real.log (starShapedLeadingDensity g (Y i)) =
        Real.log (Y i : ℝ) + Real.log (g (Y i)) := fun i _ ↦ by
    rw [starShapedLeadingDensity_def,
      Real.log_mul (Nat.cast_pos.mpr (hY i)).ne' (hg i).ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]

/-- **Example 4, Part 2b (`ConsistentVerII2.tex`, lines 540–545)**: maximizing the leading
star-shaped log-likelihood $\sum_{i=1}^n \log(Y_i g(Y_i))$ is equivalent to maximizing
$\sum_{i=1}^n \log g(Y_i)$, yielding the size-biased empirical distribution rather than `g`. -/
theorem starShaped_sizeBiased_logLik_iff {n : ℕ} {Y : Fin n → ℕ} {g₁ g₂ : ℕ → ℝ}
    (hY : ∀ i : Fin n, 0 < Y i) (hg₁ : ∀ i : Fin n, 0 < g₁ (Y i))
    (hg₂ : ∀ i : Fin n, 0 < g₂ (Y i)) :
    (∑ i : Fin n, Real.log (starShapedLeadingDensity g₁ (Y i)) ≤
      ∑ i : Fin n, Real.log (starShapedLeadingDensity g₂ (Y i))) ↔
    (∑ i : Fin n, Real.log (g₁ (Y i)) ≤ ∑ i : Fin n, Real.log (g₂ (Y i))) := by
  rw [starShaped_sizeBiased_logLik_eq hY hg₁, starShaped_sizeBiased_logLik_eq hY hg₂,
    add_le_add_iff_left]

end StarShapedSizeBiased

/-! ### Part 3: Uniform Poisson mixture lower and tail bounds -/

section UniformPoissonBounds

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_poissonPmf (θ : ℝ) : HasSum (poissonPmf θ) 1 := by
  have hmul := (hasSum_pow_div_factorial θ).mul_left (Real.exp (-θ))
  have hprod : Real.exp (-θ) * Real.exp θ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hprod] at hmul
  have hcongr : (fun k : ℕ ↦ Real.exp (-θ) * (θ ^ k / (Nat.factorial k : ℝ))) = poissonPmf θ := by
    ext k; simp only [poissonPmf_apply]; ring
  rwa [hcongr] at hmul

private lemma poissonPmf_ge_min_Icc {α B θ : ℝ} (hα : 0 < α) (hθ₁ : α ≤ θ) (hθ₂ : θ ≤ B)
    (j : ℕ) :
    min (poissonPmf α j) (poissonPmf B j) ≤ poissonPmf θ j := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le hα hθ₁
  have hB_pos : 0 < B := lt_of_lt_of_le hθ_pos hθ₂
  have hfac_pos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rcases eq_or_lt_of_le hθ₁ with rfl | hαθ
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hθ₂ with rfl | hθB
  · exact min_le_right _ _
  have hAB : α < B := hαθ.trans hθB
  let t : ℝ := (θ - α) / (B - α)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hαθ.le) (sub_nonneg.mpr hAB.le)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hAB)).mpr (sub_le_sub_right hθB.le α)
  have hθ_comb : (1 - t) * α + t * B = θ := by
    dsimp [t]; field_simp [(sub_pos.mpr hAB).ne']; ring
  have hconc : (1 - t) * ((j : ℝ) * Real.log α - α) + t * ((j : ℝ) * Real.log B - B) ≤
      (j : ℝ) * Real.log θ - θ := by
    have hlog_conc := (strictConcaveOn_log_Ioi.concaveOn).2
      (Set.mem_Ioi.mpr hα) (Set.mem_Ioi.mpr hB_pos) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hθ_comb] at hlog_conc
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h1 := mul_le_mul_of_nonneg_left hlog_conc hj_nn
    linarith
  have hmin_le : min ((j : ℝ) * Real.log α - α) ((j : ℝ) * Real.log B - B) ≤
      (j : ℝ) * Real.log θ - θ := by
    have hcomb_ge : min ((j : ℝ) * Real.log α - α) ((j : ℝ) * Real.log B - B) ≤
        (1 - t) * ((j : ℝ) * Real.log α - α) + t * ((j : ℝ) * Real.log B - B) := by
      rcases le_total ((j : ℝ) * Real.log α - α) ((j : ℝ) * Real.log B - B) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    exact hcomb_ge.trans hconc
  have h_eq : ∀ u : ℝ, 0 < u →
      poissonPmf u j = Real.exp ((j : ℝ) * Real.log u - u) / (Nat.factorial j : ℝ) :=
    fun u hu ↦ by
      simp only [poissonPmf_apply]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hu, mul_comm]
  rw [h_eq α hα, h_eq B hB_pos, h_eq θ hθ_pos]
  rcases le_total ((j : ℝ) * Real.log α - α) ((j : ℝ) * Real.log B - B) with h | h
  · have hexp_le : Real.exp ((j : ℝ) * Real.log α - α) ≤
        Real.exp ((j : ℝ) * Real.log B - B) := Real.exp_le_exp.mpr h
    rw [min_eq_left (div_le_div_of_nonneg_right hexp_le hfac_pos.le)]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr ((min_eq_left h).symm.trans_le hmin_le)) hfac_pos.le
  · have hexp_le : Real.exp ((j : ℝ) * Real.log B - B) ≤
        Real.exp ((j : ℝ) * Real.log α - α) := Real.exp_le_exp.mpr h
    rw [min_eq_right (div_le_div_of_nonneg_right hexp_le hfac_pos.le)]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr ((min_eq_right h).symm.trans_le hmin_le)) hfac_pos.le

private lemma poissonPmf_nonneg_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    0 ≤ poissonPmf θ j := by
  simp only [poissonPmf_apply]
  positivity

private lemma poissonPmf_le_one_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) :
    poissonPmf θ j ≤ 1 := by
  have hs := hasSum_poissonPmf θ
  calc poissonPmf θ j ≤ ∑' k : ℕ, poissonPmf θ k :=
        hs.summable.le_tsum j fun k _ ↦ poissonPmf_nonneg_of_nonneg hθ k
    _ = 1 := hs.tsum_eq

private lemma measurable_poissonPmf (j : ℕ) : Measurable (fun θ : ℝ ↦ poissonPmf θ j) := by
  have hcongr : (fun θ : ℝ ↦ poissonPmf θ j) =
      fun θ : ℝ ↦ Real.exp (-θ) * θ ^ j / (Nat.factorial j : ℝ) := by
    ext θ; simp [poissonPmf_apply]
  rw [hcongr]
  exact ((Real.measurable_exp.comp measurable_neg).mul (measurable_id.pow_const j)).div_const _

/-- **Example 4, Part 3a (`ConsistentVerII2.tex`, line 548)**: if $G$ is a probability measure on
$[0, \infty)$ with median at least $\alpha > 0$ ($G([\alpha, \infty)) \ge 1/2$) and second moment
$\int \theta^2\, dG(\theta) \le \beta$, then for every upper truncation $B > 0$ and every
$j \in \mathbb{N}$,
$(1/2 - \beta / B^2) \min(\mathrm{Po}(\alpha; j), \mathrm{Po}(B; j)) \le f_G(j)$. -/
theorem poisson_mixtureDensity_ge_of_median_secondMoment {G : Measure ℝ} [IsProbabilityMeasure G]
    (hsupp : G (Set.Ici (0 : ℝ))ᶜ = 0) {α β B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hmed : (1 / 2 : ℝ) ≤ G.real (Set.Ici α))
    (hint2 : Integrable (fun θ : ℝ ↦ θ ^ 2) G) (hmom2 : ∫ θ : ℝ, θ ^ 2 ∂G ≤ β) (j : ℕ) :
    (1 / 2 - β / B ^ 2) * min (poissonPmf α j) (poissonPmf B j) ≤
      mixtureDensity poissonPmf G j := by
  let c : ℝ := min (poissonPmf α j) (poissonPmf B j)
  have hc_nn : 0 ≤ c := le_min (poissonPmf_nonneg_of_nonneg hα.le j)
    (poissonPmf_nonneg_of_nonneg hB.le j)
  have hint_f : Integrable (fun θ : ℝ ↦ poissonPmf θ j) G := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_poissonPmf j).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    rw [Real.norm_of_nonneg (poissonPmf_nonneg_of_nonneg hθ j)]
    exact poissonPmf_le_one_of_nonneg hθ j
  have hmarkov : G.real (Set.Ioi B) ≤ β / B ^ 2 := by
    have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint2 (B ^ 2)
    have hsub : Set.Ioi B ⊆ {θ : ℝ | B ^ 2 ≤ θ ^ 2} := fun θ hθ ↦ by
      simp only [Set.mem_Ioi] at hθ
      simp only [Set.mem_ofPred_eq]
      nlinarith
    have hmono : G.real (Set.Ioi B) ≤ G.real {θ : ℝ | B ^ 2 ≤ θ ^ 2} := measureReal_mono hsub
    rw [le_div_iff₀ hB2_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hmono hB2_pos.le).trans (hmul.trans hmom2)
  have hIcc_ge : 1 / 2 - β / B ^ 2 ≤ G.real (Set.Icc α B) := by
    have hdecomp : G.real (Set.Ici α) ≤ G.real (Set.Icc α B) + G.real (Set.Ioi B) := by
      have hunion : Set.Ici α ⊆ Set.Icc α B ∪ Set.Ioi B := fun θ hθ ↦ by
        rcases le_or_gt θ B with hle | hgt
        · exact Or.inl ⟨hθ, hle⟩
        · exact Or.inr hgt
      exact (measureReal_mono hunion).trans (measureReal_union_le _ _)
    linarith
  have hset_ge : c * G.real (Set.Icc α B) ≤ ∫ θ in Set.Icc α B, poissonPmf θ j ∂G := by
    calc c * G.real (Set.Icc α B)
        = ∫ _ in Set.Icc α B, c ∂G := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in Set.Icc α B, poissonPmf θ j ∂G := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top G _))
              hint_f.integrableOn measurableSet_Icc fun θ hθ ↦ ?_
            exact poissonPmf_ge_min_Icc hα hθ.1 hθ.2 j
  have h_all_ge : ∫ θ in Set.Icc α B, poissonPmf θ j ∂G ≤ mixtureDensity poissonPmf G j := by
    rw [mixtureDensity_apply]
    refine setIntegral_le_integral hint_f ?_
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    exact poissonPmf_nonneg_of_nonneg hθ j
  calc (1 / 2 - β / B ^ 2) * c
      ≤ G.real (Set.Icc α B) * c := mul_le_mul_of_nonneg_right hIcc_ge hc_nn
    _ = c * G.real (Set.Icc α B) := mul_comm _ _
    _ ≤ mixtureDensity poissonPmf G j := hset_ge.trans h_all_ge

private lemma poissonPmf_tsum_tail_le_chernoff_of_ge_one {m : ℕ} {θ t : ℝ} (hθ0 : 0 ≤ θ)
    (ht : 1 ≤ t) :
    (∑' k : ℕ, poissonPmf θ (m + k)) ≤ (t ^ m)⁻¹ * Real.exp ((t - 1) * θ) := by
  have ht_pos : 0 < t := by linarith
  have hsummable : Summable (fun k : ℕ ↦ poissonPmf θ (m + k)) :=
    (hasSum_poissonPmf θ).summable.comp_injective (add_right_injective m)
  have hterm_le : ∀ k : ℕ,
      poissonPmf θ (m + k) ≤ (t ^ m)⁻¹ * ((t * θ) ^ (m + k) / (Nat.factorial (m + k) : ℝ)) *
        Real.exp (-θ) := fun k ↦ by
    have ht_pow_pos : (0 : ℝ) < t ^ m := pow_pos ht_pos m
    have ht_pow : t ^ m ≤ t ^ (m + k) := pow_le_pow_right₀ ht (Nat.le_add_right m k)
    simp only [poissonPmf_apply]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [mul_pow]
    calc Real.exp (-θ) * θ ^ (m + k) / (Nat.factorial (m + k) : ℝ)
        = (1 * θ ^ (m + k) / (Nat.factorial (m + k) : ℝ)) * Real.exp (-θ) := by ring
      _ ≤ ((t ^ m)⁻¹ * t ^ (m + k) * θ ^ (m + k) / (Nat.factorial (m + k) : ℝ)) *
            Real.exp (-θ) := by
          gcongr
          rw [inv_mul_eq_div, one_le_div ht_pow_pos]
          exact ht_pow
      _ = (t ^ m)⁻¹ * (t ^ (m + k) * θ ^ (m + k) / (Nat.factorial (m + k) : ℝ)) *
            Real.exp (-θ) := by ring
  have hsum_exp : HasSum (fun j : ℕ ↦ (t * θ) ^ j / (Nat.factorial j : ℝ)) (Real.exp (t * θ)) :=
    hasSum_pow_div_factorial (t * θ)
  have htail_sum : (∑' k : ℕ, (t * θ) ^ (m + k) / (Nat.factorial (m + k) : ℝ)) ≤
      Real.exp (t * θ) := by
    have hshift := hsum_exp.summable.comp_injective (add_right_injective m)
    calc ∑' k : ℕ, (t * θ) ^ (m + k) / (Nat.factorial (m + k) : ℝ)
        ≤ ∑' j : ℕ, (t * θ) ^ j / (Nat.factorial j : ℝ) :=
          hshift.tsum_le_tsum_of_inj (fun k ↦ m + k) (add_right_injective m)
            (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_exp.summable
      _ = Real.exp (t * θ) := hsum_exp.tsum_eq
  calc (∑' k : ℕ, poissonPmf θ (m + k))
      ≤ ∑' k : ℕ, (t ^ m)⁻¹ * ((t * θ) ^ (m + k) / (Nat.factorial (m + k) : ℝ)) *
          Real.exp (-θ) := by
        refine hsummable.tsum_le_tsum hterm_le ?_
        exact ((hsum_exp.summable.comp_injective (add_right_injective m)).mul_left _).mul_right _
    _ = (t ^ m)⁻¹ * (∑' k : ℕ, (t * θ) ^ (m + k) / (Nat.factorial (m + k) : ℝ)) *
          Real.exp (-θ) := by
        rw [tsum_mul_right, tsum_mul_left]
    _ ≤ (t ^ m)⁻¹ * Real.exp (t * θ) * Real.exp (-θ) := by
        gcongr
    _ = (t ^ m)⁻¹ * Real.exp ((t - 1) * θ) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma poissonPmf_tsum_tail_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (m : ℕ) :
    (∑' k : ℕ, poissonPmf θ (m + k)) ≤ 1 := by
  have hs := hasSum_poissonPmf θ
  have hshift := hs.summable.comp_injective (add_right_injective m)
  calc (∑' k : ℕ, poissonPmf θ (m + k))
      ≤ ∑' j : ℕ, poissonPmf θ j :=
        hshift.tsum_le_tsum_of_inj (fun k ↦ m + k) (add_right_injective m)
          (fun _ _ ↦ poissonPmf_nonneg_of_nonneg hθ0 _) (fun _ ↦ le_rfl) hs.summable
    _ = 1 := hs.tsum_eq

private lemma exp_two_thirds_div_three_le_two_rpow :
    Real.exp (2 / 3 : ℝ) / 3 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have ha : 0 ≤ Real.exp (2 / 3 : ℝ) / 3 := by positivity
  have hb : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  refine (pow_le_pow_iff_left₀ ha hb (by norm_num : 6 ≠ 0)).mp ?_
  have hlhs : (Real.exp (2 / 3 : ℝ) / 3) ^ 6 = Real.exp 4 / 729 := by
    rw [div_pow, ← Real.exp_nat_mul]
    norm_num
  have hrhs : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 6 = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -(1 / 2 : ℝ) * (6 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he4 : Real.exp 4 < 81 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ = 81 := by norm_num
  rw [hlhs, hrhs]
  linarith

private lemma exp_div_four_rpow_le_two_rpow_add {m : ℕ} (hm : 3 ≤ m) :
    (Real.exp 1 / 4) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ (-((m : ℝ) / 2)) + 4 / 9 := by
  have hr_pos : 0 < Real.exp 1 / 4 := by positivity
  have hr_lt : Real.exp 1 / 4 < 17 / 25 := by linarith [Real.exp_one_lt_d9]
  by_cases hm3 : m = 3
  · subst hm3
    have h1 : (Real.exp 1 / 4) ^ ((3 : ℝ) / 2) ≤ 57 / 100 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp ?_
      have hsq : ((Real.exp 1 / 4) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.exp 1 / 4) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        norm_num
      rw [hsq]
      calc (Real.exp 1 / 4) ^ 3 ≤ (17 / 25 : ℝ) ^ 3 :=
            pow_le_pow_left₀ hr_pos.le hr_lt.le 3
        _ ≤ (57 / 100 : ℝ) ^ 2 := by norm_num
    have h2 : (35 / 100 : ℝ) ≤ (2 : ℝ) ^ (-((3 : ℝ) / 2)) := by
      refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
      have hsq : ((2 : ℝ) ^ (-((3 : ℝ) / 2))) ^ 2 = 1 / 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show -((3 : ℝ) / 2) * (2 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      rw [hsq]
      norm_num
    norm_num at h1 h2 ⊢
    linarith
  · by_cases hm4 : m = 4
    · subst hm4
      have h4div2 : ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) := by norm_num
      have hsq : (Real.exp 1 / 4) ^ 2 ≤ (17 / 25 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hr_pos.le hr_lt.le 2
      rw [h4div2, Real.rpow_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num at hsq ⊢
      linarith
    · have hm5 : (5 : ℝ) / 2 ≤ (m : ℝ) / 2 := by
        have hnat : 5 ≤ m := by omega
        have hcast : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        linarith
      have hmono : (Real.exp 1 / 4) ^ ((m : ℝ) / 2) ≤ (Real.exp 1 / 4) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) hm5
      have h5 : (Real.exp 1 / 4) ^ ((5 : ℝ) / 2) ≤ 4 / 9 := by
        refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp ?_
        have hsq : ((Real.exp 1 / 4) ^ ((5 : ℝ) / 2)) ^ 2 = (Real.exp 1 / 4) ^ 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
          norm_num
        rw [hsq]
        calc (Real.exp 1 / 4) ^ 5 ≤ (17 / 25 : ℝ) ^ 5 :=
              pow_le_pow_left₀ hr_pos.le hr_lt.le 5
          _ ≤ (4 / 9 : ℝ) ^ 2 := by norm_num
      have h2nn : 0 ≤ (2 : ℝ) ^ (-((m : ℝ) / 2)) := by positivity
      linarith

private lemma poissonPmf_tsum_tail_le_two_rpow_add_sq {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) :
    (∑' k : ℕ, poissonPmf θ (m + k)) ≤
      (2 : ℝ) ^ (-((m : ℝ) / 2)) + 4 * θ ^ 2 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2nn : 0 ≤ (2 : ℝ) ^ (-((m : ℝ) / 2)) := by positivity
  by_cases hm1 : m = 1
  · subst hm1
    by_cases hθ_half : 1 / 2 ≤ θ
    · have hle1 := poissonPmf_tsum_tail_le_one hθ0 1
      have hquad : 1 ≤ 4 * θ ^ 2 / ((1 : ℕ) : ℝ) ^ 2 := by
        norm_num
        nlinarith
      linarith
    · push Not at hθ_half
      have htsum_le_θ : (∑' k : ℕ, poissonPmf θ (1 + k)) ≤ θ := by
        have hs := hasSum_poissonPmf θ
        have hshift := hs.summable.comp_injective (add_right_injective 1)
        have hterm : ∀ k : ℕ, poissonPmf θ (1 + k) ≤ θ * poissonPmf θ k := fun k ↦ by
          simp only [poissonPmf_apply]
          have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos k)
          have hfac_le : (Nat.factorial k : ℝ) ≤ (Nat.factorial (1 + k) : ℝ) :=
            Nat.cast_le.mpr (Nat.factorial_le (by omega))
          calc Real.exp (-θ) * θ ^ (1 + k) / (Nat.factorial (1 + k) : ℝ)
              ≤ Real.exp (-θ) * θ ^ (1 + k) / (Nat.factorial k : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
            _ = θ * (Real.exp (-θ) * θ ^ k / (Nat.factorial k : ℝ)) := by
                rw [pow_add, pow_one]; ring
        calc (∑' k : ℕ, poissonPmf θ (1 + k))
            ≤ ∑' k : ℕ, θ * poissonPmf θ k :=
              hshift.tsum_le_tsum hterm (hs.summable.mul_left θ)
          _ = θ * ∑' k : ℕ, poissonPmf θ k := tsum_mul_left
          _ = θ := by rw [hs.tsum_eq, mul_one]
      have hhalf_le : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(((1 : ℕ) : ℝ) / 2)) := by
        refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
        have hsq : ((2 : ℝ) ^ (-(((1 : ℕ) : ℝ) / 2))) ^ 2 = 1 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [show -(((1 : ℕ) : ℝ) / 2) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          norm_num
        rw [hsq]
        norm_num
      have hquad_nn : 0 ≤ 4 * θ ^ 2 / ((1 : ℕ) : ℝ) ^ 2 := by positivity
      linarith
  · by_cases hm2 : m = 2
    · subst hm2
      have htsum_le : (∑' k : ℕ, poissonPmf θ (2 + k)) ≤ θ ^ 2 / 2 := by
        have hs := hasSum_poissonPmf θ
        have hshift := hs.summable.comp_injective (add_right_injective 2)
        have hterm : ∀ k : ℕ, poissonPmf θ (2 + k) ≤ (θ ^ 2 / 2) * poissonPmf θ k := fun k ↦ by
          simp only [poissonPmf_apply]
          have hfac_pos : (0 : ℝ) < 2 * (Nat.factorial k : ℝ) := by
            have := Nat.factorial_pos k
            positivity
          have hfac_le : 2 * (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 + k) : ℝ) := by
            have hnat : 2 * Nat.factorial k ≤ Nat.factorial (2 + k) := by
              rw [show 2 + k = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
              have h1 : 1 ≤ k + 1 := Nat.succ_pos k
              have h2 : 2 ≤ k + 1 + 1 := by omega
              calc 2 * Nat.factorial k
                  = 2 * (1 * Nat.factorial k) := by ring
                _ ≤ (k + 1 + 1) * ((k + 1) * Nat.factorial k) := by gcongr
            exact_mod_cast hnat
          calc Real.exp (-θ) * θ ^ (2 + k) / (Nat.factorial (2 + k) : ℝ)
              ≤ Real.exp (-θ) * θ ^ (2 + k) / (2 * (Nat.factorial k : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
            _ = (θ ^ 2 / 2) * (Real.exp (-θ) * θ ^ k / (Nat.factorial k : ℝ)) := by
                rw [pow_add]; ring
        calc (∑' k : ℕ, poissonPmf θ (2 + k))
            ≤ ∑' k : ℕ, (θ ^ 2 / 2) * poissonPmf θ k :=
              hshift.tsum_le_tsum hterm (hs.summable.mul_left _)
          _ = (θ ^ 2 / 2) * ∑' k : ℕ, poissonPmf θ k := tsum_mul_left
          _ = θ ^ 2 / 2 := by rw [hs.tsum_eq, mul_one]
      have hquad : θ ^ 2 / 2 ≤ 4 * θ ^ 2 / ((2 : ℕ) : ℝ) ^ 2 := by
        norm_num
        nlinarith [sq_nonneg θ]
      linarith
    · have hm3 : 3 ≤ m := by omega
      by_cases hθ_hi : (m : ℝ) / 2 ≤ θ
      · have hle1 := poissonPmf_tsum_tail_le_one hθ0 m
        have hquad : 1 ≤ 4 * θ ^ 2 / (m : ℝ) ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hm_pos)]
          nlinarith
        linarith
      · push Not at hθ_hi
        by_cases hθ_lo : θ ≤ (m : ℝ) / 3
        · have hch3 := poissonPmf_tsum_tail_le_chernoff_of_ge_one (m := m) hθ0
            (by norm_num : (1 : ℝ) ≤ 3)
          have hbase : ((3 : ℝ) ^ m)⁻¹ * Real.exp ((3 - 1) * θ) ≤
              (2 : ℝ) ^ (-((m : ℝ) / 2)) := by
            calc ((3 : ℝ) ^ m)⁻¹ * Real.exp ((3 - 1) * θ)
                ≤ ((3 : ℝ) ^ m)⁻¹ * Real.exp ((m : ℕ) * (2 / 3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
              _ = (Real.exp (2 / 3 : ℝ) / 3) ^ m := by
                  rw [Real.exp_nat_mul, div_pow]; ring
              _ ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ m :=
                  pow_le_pow_left₀ (by positivity) exp_two_thirds_div_three_le_two_rpow m
              _ = (2 : ℝ) ^ (-((m : ℝ) / 2)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 1
                  ring
          have hquad_nn : 0 ≤ 4 * θ ^ 2 / (m : ℝ) ^ 2 := by positivity
          linarith
        · push Not at hθ_lo
          have hch2 := poissonPmf_tsum_tail_le_chernoff_of_ge_one (m := m) hθ0
            (by norm_num : (1 : ℝ) ≤ 2)
          have hch2' : (∑' k : ℕ, poissonPmf θ (m + k)) ≤ (Real.exp 1 / 4) ^ ((m : ℝ) / 2) := by
            calc (∑' k : ℕ, poissonPmf θ (m + k))
                ≤ ((2 : ℝ) ^ m)⁻¹ * Real.exp ((2 - 1) * θ) := hch2
              _ ≤ ((2 : ℝ) ^ m)⁻¹ * Real.exp ((m : ℝ) / 2) := by
                  gcongr
                  linarith
              _ = (Real.exp 1 / 4) ^ ((m : ℝ) / 2) := by
                  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                  rw [Real.div_rpow (Real.exp_pos 1).le (by norm_num), ← Real.exp_mul, one_mul, h4,
                    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
                  have hexp2 : (2 : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by ring
                  rw [hexp2, div_eq_mul_inv, mul_comm, div_eq_mul_inv]
          have hquad : 4 / 9 ≤ 4 * θ ^ 2 / (m : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hm_pos)]
            nlinarith
          linarith [exp_div_four_rpow_le_two_rpow_add hm3]

/-- **Example 4, Part 3b (`ConsistentVerII2.tex`, line 548)**: if $G$ is a probability measure on
$[0, \infty)$ with $\int \theta^2\, dG(\theta) \le \beta$, then for every $m \ge 1$,
$$\sum_{j = m}^\infty f_G(j) \le 2^{-m/2} + \frac{4\beta}{m^2}.$$ -/
theorem poisson_mixtureDensity_tail_le_chernoff_markov {G : Measure ℝ} [IsProbabilityMeasure G]
    (hsupp : G (Set.Ici (0 : ℝ))ᶜ = 0) {β : ℝ}
    (hint2 : Integrable (fun θ : ℝ ↦ θ ^ 2) G) (hmom2 : ∫ θ : ℝ, θ ^ 2 ∂G ≤ β)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, mixtureDensity poissonPmf G (m + k)) ≤
      (2 : ℝ) ^ (-((m : ℝ) / 2)) + 4 * β / (m : ℝ) ^ 2 := by
  have hint_k : ∀ k : ℕ, Integrable (fun θ : ℝ ↦ poissonPmf θ (m + k)) G := fun k ↦ by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_poissonPmf (m + k)).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    rw [Real.norm_of_nonneg (poissonPmf_nonneg_of_nonneg hθ (m + k))]
    exact poissonPmf_le_one_of_nonneg hθ (m + k)
  have hae_summable : ∀ᵐ θ ∂G, Summable (fun k : ℕ ↦ poissonPmf θ (m + k)) := by
    filter_upwards [ae_iff.mpr hsupp] with θ _
    exact (hasSum_poissonPmf θ).summable.comp_injective (add_right_injective m)
  let T : ℝ → ℝ := fun θ ↦ ∑' k : ℕ, poissonPmf θ (m + k)
  have hT_meas : Measurable T := Measurable.tsum fun k ↦ measurable_poissonPmf (m + k)
  have hT_nn : ∀ᵐ θ ∂G, 0 ≤ T θ := by
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    exact tsum_nonneg fun k ↦ poissonPmf_nonneg_of_nonneg hθ (m + k)
  have hT_le1 : ∀ᵐ θ ∂G, T θ ≤ 1 := by
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    exact poissonPmf_tsum_tail_le_one hθ m
  have hint_T : Integrable T G := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hT_meas.aestronglyMeasurable ?_
    filter_upwards [hT_nn, hT_le1] with θ h0 h1
    rw [Real.norm_of_nonneg h0]
    exact h1
  have htsum_eq : (∑' k : ℕ, mixtureDensity poissonPmf G (m + k)) = ∫ θ : ℝ, T θ ∂G := by
    simp only [mixtureDensity_apply]
    refine (integral_tsum (fun k ↦ (hint_k k).aestronglyMeasurable) ?_).symm
    have hlint_eq : (∑' k : ℕ, ∫⁻ θ : ℝ, ‖poissonPmf θ (m + k)‖ₑ ∂G) =
        ∫⁻ θ : ℝ, ∑' k : ℕ, ‖poissonPmf θ (m + k)‖ₑ ∂G :=
      (lintegral_tsum fun k ↦ (measurable_poissonPmf (m + k)).eNorm.aemeasurable).symm
    rw [hlint_eq]
    have hae_lint : (fun θ : ℝ ↦ ∑' k : ℕ, ‖poissonPmf θ (m + k)‖ₑ) =ᵐ[G]
        fun θ : ℝ ↦ ENNReal.ofReal (T θ) := by
      filter_upwards [ae_iff.mpr hsupp, hae_summable] with θ hθ hsum
      have hcongr : (fun k : ℕ ↦ ‖poissonPmf θ (m + k)‖ₑ) =
          fun k : ℕ ↦ ENNReal.ofReal (poissonPmf θ (m + k)) := by
        ext k; exact Real.eNorm_eq_ofReal (poissonPmf_nonneg_of_nonneg hθ (m + k))
      rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ poissonPmf_nonneg_of_nonneg hθ (m + k)) hsum]
    rw [lintegral_congr_ae hae_lint]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono_ae (by
        filter_upwards [hT_le1] with θ h1
        exact ENNReal.ofReal_le_one.mpr h1)).trans (by simp))
  have hint_rhs : Integrable (fun θ : ℝ ↦ (2 : ℝ) ^ (-((m : ℝ) / 2)) +
      (4 / (m : ℝ) ^ 2) * θ ^ 2) G :=
    (integrable_const _).add (hint2.const_mul _)
  have hae_bound : ∀ᵐ θ ∂G,
      T θ ≤ (2 : ℝ) ^ (-((m : ℝ) / 2)) + (4 / (m : ℝ) ^ 2) * θ ^ 2 := by
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    have hpt := poissonPmf_tsum_tail_le_two_rpow_add_sq hm hθ
    have hring : (4 / (m : ℝ) ^ 2) * θ ^ 2 = 4 * θ ^ 2 / (m : ℝ) ^ 2 := by ring
    linarith
  calc (∑' k : ℕ, mixtureDensity poissonPmf G (m + k))
      = ∫ θ : ℝ, T θ ∂G := htsum_eq
    _ ≤ ∫ θ : ℝ, ((2 : ℝ) ^ (-((m : ℝ) / 2)) + (4 / (m : ℝ) ^ 2) * θ ^ 2) ∂G :=
        integral_mono_ae hint_T hint_rhs hae_bound
    _ = (∫ _ : ℝ, (2 : ℝ) ^ (-((m : ℝ) / 2)) ∂G) +
          ∫ θ : ℝ, (4 / (m : ℝ) ^ 2) * θ ^ 2 ∂G :=
        integral_add (integrable_const _) (hint2.const_mul _)
    _ = (2 : ℝ) ^ (-((m : ℝ) / 2)) + (4 / (m : ℝ) ^ 2) * ∫ θ : ℝ, θ ^ 2 ∂G := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ (2 : ℝ) ^ (-((m : ℝ) / 2)) + (4 / (m : ℝ) ^ 2) * β := by
        gcongr
    _ = (2 : ℝ) ^ (-((m : ℝ) / 2)) + 4 * β / (m : ℝ) ^ 2 := by ring

end UniformPoissonBounds

end Papers.arxiv_2607_07516
