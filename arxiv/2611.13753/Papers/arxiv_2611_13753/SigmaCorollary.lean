module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.LimitTheorems

import Papers.arxiv_2611_13753.GroupCounts
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Sum-of-Divisors Variant (`cor:sigma`)

Formalizes Corollary `cor:sigma` of `arXiv:2611.13753v1`: replacing `C(n)` by
`C_σ(n) = ω(gcd(φ(n), σ(n)))` leaves the joint Gaussian limit (both with explicit prime-sum centers
and with exact arithmetic means), the `O_K(log_3 x)` mean approximations, and the covariance matrix
convergence to `sylowLimitCovarianceMatrix K` unchanged.

All statements build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section SigmaCorollary

private lemma tendsto_iterLog3_div_iterLog2_zero :
    Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr'
    (Eventually.of_forall fun x ↦ by rw [Function.comp_apply, ← Real.iterLog_succ 2 x])

/-- Arithmetic coordinate vector `T^σ(n) = (W(n), C_σ(n), E_2(n), ..., E_K(n))` replacing
`C(n)` by the sum-of-divisors variant `C_σ(n)`. -/
noncomputable def arithSigmaCoordVec (K : ℕ) (n : ℕ) : Fin (K + 1) → ℝ :=
  fun i ↦
    if i.1 = 0 then (nonCyclicSylowCount n : ℝ)
    else if i.1 = 1 then (commonTotientSigmaPrimes n : ℝ)
    else (elemAbelianSylowCount i.1 n : ℝ)

lemma arithSigmaCoordVec_def (K : ℕ) (n : ℕ) :
    arithSigmaCoordVec K n = fun i ↦
      if i.1 = 0 then (nonCyclicSylowCount n : ℝ)
      else if i.1 = 1 then (commonTotientSigmaPrimes n : ℝ)
      else (elemAbelianSylowCount i.1 n : ℝ) := rfl

@[simp, grind =]
lemma arithSigmaCoordVec_apply (K : ℕ) (n : ℕ) (i : Fin (K + 1)) :
    arithSigmaCoordVec K n i =
      if i.1 = 0 then (nonCyclicSylowCount n : ℝ)
      else if i.1 = 1 then (commonTotientSigmaPrimes n : ℝ)
      else (elemAbelianSylowCount i.1 n : ℝ) := rfl

private lemma integral_sq_arithSigma_sub_arith_div_scale_tendsto_zero (K : ℕ) (i : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∫ n, (arithSigmaCoordVec K n i - arithCoordVec K n i) ^ 2 ∂unifIntMeasure x)
      atTop (𝓝 0) := by
  by_cases h1 : i.1 = 1
  · obtain ⟨C, _, hbd⟩ := integral_sq_commonTotientDedekind_sub_sigma_le
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using
      tendsto_iterLog3_div_iterLog2_zero.const_mul C)
    · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
        (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0] with x hl2 hl3
      exact mul_nonneg (div_nonneg hl3 hl2.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    · filter_upwards [hbd, (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
        (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0] with x hx hl2 hl3
      have heq : ∫ n, (arithSigmaCoordVec K n i - arithCoordVec K n i) ^ 2 ∂unifIntMeasure x =
          ∫ n, ((commonTotientDedekindPrimes n : ℝ) -
            commonTotientSigmaPrimes n) ^ 2 ∂unifIntMeasure x := by
        congr 1; ext n
        simp only [arithSigmaCoordVec_apply, arithCoordVec_def, h1, one_ne_zero, ↓reduceIte]
        ring
      rw [heq, mul_comm C]
      exact mul_le_mul_of_nonneg_left hx (div_nonneg hl3 hl2.le)
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun x ↦ ?_)
    have hzero : ∀ n : ℕ,
        (arithSigmaCoordVec K n i - arithCoordVec K n i) ^ 2 = 0 := fun n ↦ by
      rw [arithSigmaCoordVec_apply, arithCoordVec_def]
      by_cases h0 : i.1 = 0 <;> simp [h0, h1]
    simp only [hzero, integral_zero, mul_zero]

/-- **Mean approximation for `C_σ` (`cor:sigma`)**:
`|𝔼_x C_σ - centerC x| ≤ O(log_3 x)`. -/
theorem abs_integral_commonTotientSigma_sub_centerC_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      |∫ n, (commonTotientSigmaPrimes n : ℝ) ∂unifIntMeasure x - centerC x| ≤
        C * Real.iterLog 3 x := by
  obtain ⟨C₁, _, hsig⟩ := integral_sq_commonTotientDedekind_sub_sigma_le
  obtain ⟨C₂, _, hmean⟩ := abs_integral_arithCoordVec_sub_centerVec_le 2 (by omega)
  refine ⟨Real.sqrt C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hsig, hmean, (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1]
    with x hx1 hx2 hl3
  have hcs : |∫ n, (commonTotientSigmaPrimes n : ℝ) ∂unifIntMeasure x -
      ∫ n, (commonTotientDedekindPrimes n : ℝ) ∂unifIntMeasure x| ≤ Real.sqrt C₁ := by
    rw [← integral_sub (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _)]
    have hsq : ∫ n, ((commonTotientSigmaPrimes n : ℝ) -
          commonTotientDedekindPrimes n) ^ 2 ∂unifIntMeasure x ≤ C₁ := by
      simpa only [sub_sq, show ∀ a b : ℝ, a ^ 2 - 2 * a * b + b ^ 2 =
        b ^ 2 - 2 * b * a + a ^ 2 by intros; ring] using hx1
    refine abs_integral_le_integral_abs.trans ?_
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt ((sq_integral_abs_le_integral_sq_unifInt x _).trans hsq)
  have h2 : |∫ n, (commonTotientDedekindPrimes n : ℝ) ∂unifIntMeasure x - centerC x| ≤
      C₂ * Real.iterLog 3 x := by
    simpa [arithCoordVec_def, centerVec_def] using hx2 1
  calc |∫ n, (commonTotientSigmaPrimes n : ℝ) ∂unifIntMeasure x - centerC x|
      ≤ |∫ n, (commonTotientSigmaPrimes n : ℝ) ∂unifIntMeasure x -
          ∫ n, (commonTotientDedekindPrimes n : ℝ) ∂unifIntMeasure x| +
        |∫ n, (commonTotientDedekindPrimes n : ℝ) ∂unifIntMeasure x - centerC x| :=
          abs_sub_le _ _ _
    _ ≤ Real.sqrt C₁ * Real.iterLog 3 x + C₂ * Real.iterLog 3 x :=
        add_le_add (hcs.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hl3)) h2
    _ = (Real.sqrt C₁ + C₂) * Real.iterLog 3 x := by ring

/-- **Vector mean approximation for the `C_σ` vector (`cor:sigma`)**: for `K ≥ 2`,
`|𝔼_x T^σ_i - centerVec K x i| ≤ O_K(log_3 x)` uniformly in `i : Fin (K + 1)`. -/
theorem abs_integral_arithSigmaCoordVec_sub_centerVec_le (K : ℕ) (hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1),
      |∫ n, arithSigmaCoordVec K n i ∂unifIntMeasure x - centerVec K x i| ≤
        C * Real.iterLog 3 x := by
  obtain ⟨C₁, hC₁, hsig⟩ := abs_integral_commonTotientSigma_sub_centerC_le
  obtain ⟨C₂, hC₂, hmean⟩ := abs_integral_arithCoordVec_sub_centerVec_le K hK
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  filter_upwards [hsig, hmean, (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0]
    with x hx1 hx2 hl3 i
  by_cases hi1 : i.1 = 1
  · have heq : (fun n ↦ arithSigmaCoordVec K n i) = fun n ↦ (commonTotientSigmaPrimes n : ℝ) := by
      ext n; simp [arithSigmaCoordVec_apply, hi1]
    have hc : centerVec K x i = centerC x := by simp [centerVec_def, hi1]
    rw [heq, hc]
    exact hx1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl3)
  · have heq : (fun n ↦ arithSigmaCoordVec K n i) = fun n ↦ arithCoordVec K n i := by
      ext n; rw [arithSigmaCoordVec_apply, arithCoordVec_def]
      by_cases hi0 : i.1 = 0 <;> simp [hi0, hi1]
    rw [heq]
    exact (hx2 i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl3)

/-- **Covariance asymptotics for the `C_σ` vector (`cor:sigma`)**: for `K ≥ 2` and
`i, j : Fin (K + 1)`, `(log_3 x / log_2 x) * Cov_x(T^σ_i, T^σ_j) → (Σ_K)_{ij}`. -/
theorem tendsto_cov_arithSigmaCoordVec (K : ℕ) (hK : 2 ≤ K) (i j : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[fun n ↦ arithSigmaCoordVec K n i, fun n ↦ arithSigmaCoordVec K n j;
        unifIntMeasure x])
      atTop (𝓝 (sylowLimitCovarianceMatrix K i j)) :=
  tendsto_cov_of_l2_perturbation
    (tendsto_cov_arithCoordVec K hK i j)
    (integral_sq_arithSigma_sub_arith_div_scale_tendsto_zero K i)
    (integral_sq_arithSigma_sub_arith_div_scale_tendsto_zero K j)
    ⟨sylowLimitCovarianceMatrix K i i, tendsto_cov_arithCoordVec K hK i i⟩
    ⟨sylowLimitCovarianceMatrix K j j, tendsto_cov_arithCoordVec K hK j j⟩

/-- **Joint Gaussian limit for the `C_σ` vector (`cor:sigma`)**: for `K ≥ 2`,
`√(log_3 x / log_2 x) (T^σ(n) - centerVec K x)` converges in distribution under
`unifIntMeasure x` to `multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_arithSigmaCoordVec (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (arithSigmaCoordVec K n i - centerVec K x i))
      atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  let E := EuclideanSpace ℝ (Fin (K + 1))
  let scale : ℝ → ℝ := fun x ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)
  let X : ℝ → ℕ → E := fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
    scale x * (arithCoordVec K n i - centerVec K x i)
  let Y : ℝ → ℕ → E := fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
    scale x * (arithSigmaCoordVec K n i - centerVec K x i)
  obtain ⟨C, _, hsig⟩ := integral_sq_commonTotientDedekind_sub_sigma_le
  refine tendstoInDistribution_of_tendsto_measure_dist_ge (tendstoInDistribution_arithCoordVec K hK)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  have hup_lim : Tendsto (fun x : ℝ ↦ ((Real.iterLog 3 x / Real.iterLog 2 x) * C) / ε ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      (tendsto_iterLog3_div_iterLog2_zero.mul_const C).div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hup_lim
  filter_upwards [hsig, (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0] with x hx hl2 hl3
  have hdist_eq : ∀ n : ℕ, dist (Y x n) (X x n) ^ 2 = (Real.iterLog 3 x / Real.iterLog 2 x) *
      ((commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n) ^ 2 := fun n ↦ by
    rw [EuclideanSpace.dist_sq_eq, Finset.sum_eq_single ⟨1, by omega⟩]
    · rw [Real.dist_eq, sq_abs]
      have hsub : Y x n ⟨1, by omega⟩ - X x n ⟨1, by omega⟩ =
          scale x * ((commonTotientSigmaPrimes n : ℝ) - commonTotientDedekindPrimes n) := by
        dsimp [Y, X]; simp [arithCoordVec_def]; ring
      rw [hsub, mul_pow, Real.sq_sqrt (div_nonneg hl3 hl2.le)]; ring
    · intro i _ hi
      have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
      rw [Real.dist_eq]; dsimp [Y, X]
      by_cases hi0 : i.1 = 0 <;> simp [arithCoordVec_def, hi0, hi1]
    · intro habs; exact absurd (Finset.mem_univ (⟨1, by omega⟩ : Fin (K + 1))) habs
  have h_int_bd : ∫ n, dist (Y x n) (X x n) ^ 2 ∂unifIntMeasure x ≤
      (Real.iterLog 3 x / Real.iterLog 2 x) * C := by
    simp_rw [hdist_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hx (div_nonneg hl3 hl2.le)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := unifIntMeasure x)
    (ae_of_all _ fun n ↦ sq_nonneg (dist (Y x n) (X x n)))
    (integrable_unifIntMeasure x _) (ε ^ 2)
  have hset : {n : ℕ | ε ≤ dist (Y x n) (X x n)} =
      {n : ℕ | ε ^ 2 ≤ dist (Y x n) (X x n) ^ 2} := by
    ext n; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
      fun h ↦ by nlinarith [dist_nonneg (x := Y x n) (y := X x n)]⟩
  rw [hset, measureReal_def, le_div_iff₀ (pow_pos hε 2), mul_comm _ (ε ^ 2)]
  exact hmk.trans h_int_bd

/-- **Exact-mean joint Gaussian limit for the `C_σ` vector (`cor:sigma`)**: for `K ≥ 2`,
`√(log_3 x / log_2 x) (T^σ(n) - 𝔼_x T^σ)` converges in distribution under `unifIntMeasure x`
to `multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_arithSigmaCoordVec_center_mean (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (arithSigmaCoordVec K n i - ∫ m, arithSigmaCoordVec K m i ∂unifIntMeasure x))
      atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  obtain ⟨C, hC, hMean⟩ := abs_integral_arithSigmaCoordVec_sub_centerVec_le K hK
  refine tendstoInDistribution_of_coord_diff_le
    (tendstoInDistribution_arithSigmaCoordVec K hK)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) C hC ?_
  filter_upwards [hMean] with x hx_mean n i
  rw [Real.dist_eq]
  have hsub : Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (arithSigmaCoordVec K n i - ∫ m, arithSigmaCoordVec K m i ∂unifIntMeasure x) -
      Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (arithSigmaCoordVec K n i - centerVec K x i) =
      Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (centerVec K x i - ∫ m, arithSigmaCoordVec K m i ∂unifIntMeasure x) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
  calc Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        |∫ m, arithSigmaCoordVec K m i ∂unifIntMeasure x - centerVec K x i|
      ≤ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) * (C * Real.iterLog 3 x) :=
        mul_le_mul_of_nonneg_left (hx_mean i) (Real.sqrt_nonneg _)
    _ = C * (Real.iterLog 3 x * Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)) := by ring

end SigmaCorollary

end ProbabilityTheory

end
