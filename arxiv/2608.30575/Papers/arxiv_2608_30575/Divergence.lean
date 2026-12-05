module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ushangi Goginava, "A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points", arXiv:2608.30575 (v1), https://arxiv.org/abs/2608.30575. Original paper copyright (c)
2026 Ushangi Goginava, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_30575.Function

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Divergence of Subsequential Cesàro Means at the Origin

This module formalizes Step 6 (Section 2) of Ushangi Goginava, *A Counterexample to Belinsky's
Conjecture on Cesàro Means at Lebesgue Points* (`arXiv:2608.30575v1`), establishing that the
subsequential Cesàro means $T_m^a f(0) = m^{-1} \sum_{k=1}^m S_{a_k} f(0)$ of the counterexample
function $f$ (`Papers.arxiv_2608_30575.belinskyComplexFun`) along the strictly convex subsequence
$a_m$ (`Papers.arxiv_2608_30575.belinskySeq`) diverge and have unbounded modulus along the
block-endpoint subsequence $m = M_{v_j}$.

Writing $\mathrm{Re}\,K_m(t) = Q_m(t) / \sin(t / 2)$ with numerator
$Q_m(t) = m^{-1} \sum_{k=1}^m \sin((a_k + 1/2) t)$, we split $T_{M_{v_j}}^a f(0)$ into the prefix
contribution of $g_j$ and the tail contribution of $g - g_j$, bound the tail integral by
$\frac{3}{14} c_j$, prove exact trigonometric phase alignment of the block sum at the subinterval
centers $t_{j,r}$ so that $\sigma_{j,r} Q_{M_{v_j}}(t) > 1/2$ across every support interval
$H_{j,r}$, deduce the exponential lower bound $\int_0^\pi u_j K_{M_{v_j}} \ge 2^j / 16$, and
conclude that $|T_{M_{v_j}}^a f(0)| \to \infty$ as $j \to \infty$.

## Main declarations

* `Papers.arxiv_2608_30575.subseqDirichletNum`, `Papers.arxiv_2608_30575.subseqDirichletNum_def`,
  `Papers.arxiv_2608_30575.subseqDirichletNum_apply`,
  `Papers.arxiv_2608_30575.subseqDirichletNum_zero_left`,
  `Papers.arxiv_2608_30575.subseqDirichletKernel_belinskySeq_re_eq`: trigonometric numerator
  $Q_m(t)$ and the quotient identity $\mathrm{Re}\,K_m(t) = Q_m(t) / \sin(t / 2)$ on $(0, \pi)$.
* `Papers.arxiv_2608_30575.subseqCesaroMean_belinskyComplexFun_zero_split`,
  `Papers.arxiv_2608_30575.norm_subseqDirichletKernel_MSeq_lt`,
  `Papers.arxiv_2608_30575.abs_subseqDirichletKernel_MSeq_lt`,
  `Papers.arxiv_2608_30575.abs_intervalIntegral_tail_mul_kernel_le`: prefix-tail integral
  decomposition of $T_{M_{v_j}}^a f(0)$, uniform kernel bound $\|K_{M_v}\|_\infty < 2 A_v$, and
  tail estimate $\left|\int_0^\pi (g - g_j) K_{M_{v_j}}\right| \le \frac{3}{14} c_j$.
* `Papers.arxiv_2608_30575.sum_sin_belinskySeq_block_centerPoint`,
  `Papers.arxiv_2608_30575.neg_blockEnd_le_signWeight_mul_sum_sin_prefix`,
  `Papers.arxiv_2608_30575.signWeight_mul_subseqDirichletNum_centerPoint_ge`,
  `Papers.arxiv_2608_30575.abs_subseqDirichletNum_sub_lt`,
  `Papers.arxiv_2608_30575.one_half_lt_signWeight_mul_subseqDirichletNum`: block-center phase
  resonance, center lower bound $\sigma_{j,r} Q_{M_{v_j}}(t_{j,r}) \ge 3/5$, Lipschitz perturbation
  bound $< 1/16$ on $H_{j,r}$, and uniform positivity $\sigma_{j,r} Q_{M_{v_j}}(t) > 1/2$ on
  $H_{j,r}$.
* `Papers.arxiv_2608_30575.two_pow_div_sixteen_le_intervalIntegral_blockFun_mul_kernel`,
  `Papers.arxiv_2608_30575.two_pow_div_sixteen_le_abs_intervalIntegral_partialG`,
  `Papers.arxiv_2608_30575.norm_subseqCesaroMean_belinskyComplexFun_ge`,
  `Papers.arxiv_2608_30575.tendsto_norm_subseqCesaroMean_belinskyComplexFun_atTop`,
  `Papers.arxiv_2608_30575.forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun`,
  `Papers.arxiv_2608_30575.not_bddAbove_norm_subseqCesaroMean_belinskyComplexFun`,
  `Papers.arxiv_2608_30575.iSup_enorm_subseqCesaroMean_belinskyComplexFun_eq_top`,
  `Papers.arxiv_2608_30575.not_tendsto_subseqCesaroMean_belinskyComplexFun_zero`: exponential lower
  bounds on the block and prefix integrals and unboundedness/divergence of $T_m^a f(0)$.

## Source correspondence

* Section 2, Step 6 (`belinsky_counterexample_31.08.tex`, 397–529):
  * Prefix-tail split `\eqref{T1}` and kernel bound $\|K_{M_{v_j}}\|_\infty < 2 A_{v_j}$
    (lines 398–417): `Papers.arxiv_2608_30575.subseqCesaroMean_belinskyComplexFun_zero_split`,
    `Papers.arxiv_2608_30575.norm_subseqDirichletKernel_MSeq_lt`,
    `Papers.arxiv_2608_30575.abs_subseqDirichletKernel_MSeq_lt`.
  * Tail integral estimate `\eqref{T2}` (lines 418–425):
    `Papers.arxiv_2608_30575.abs_intervalIntegral_tail_mul_kernel_le`.
  * Numerator $Q_m$, split `\eqref{I+II}`, block resonance `\eqref{I}`, prefix bound `\eqref{II}`,
    and center lower bound `\eqref{s1}` (lines 448–488):
    `Papers.arxiv_2608_30575.subseqDirichletNum`,
    `Papers.arxiv_2608_30575.subseqDirichletKernel_belinskySeq_re_eq`,
    `Papers.arxiv_2608_30575.sum_sin_belinskySeq_block_centerPoint`,
    `Papers.arxiv_2608_30575.neg_blockEnd_le_signWeight_mul_sum_sin_prefix`,
    `Papers.arxiv_2608_30575.signWeight_mul_subseqDirichletNum_centerPoint_ge`.
  * Lipschitz perturbation `\eqref{s2}` and positivity `\eqref{positive-Q}` on $H_{j,r}$
    (lines 490–504): `Papers.arxiv_2608_30575.abs_subseqDirichletNum_sub_lt`,
    `Papers.arxiv_2608_30575.one_half_lt_signWeight_mul_subseqDirichletNum`.
  * Block integral lower bound, prefix bound `\eqref{T3}`, and part (c) of Theorem 1
    (lines 506–528):
    `Papers.arxiv_2608_30575.two_pow_div_sixteen_le_intervalIntegral_blockFun_mul_kernel`,
    `Papers.arxiv_2608_30575.two_pow_div_sixteen_le_abs_intervalIntegral_partialG`,
    `Papers.arxiv_2608_30575.norm_subseqCesaroMean_belinskyComplexFun_ge`,
    `Papers.arxiv_2608_30575.tendsto_norm_subseqCesaroMean_belinskyComplexFun_atTop`,
    `Papers.arxiv_2608_30575.forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun`,
    `Papers.arxiv_2608_30575.not_bddAbove_norm_subseqCesaroMean_belinskyComplexFun`,
    `Papers.arxiv_2608_30575.iSup_enorm_subseqCesaroMean_belinskyComplexFun_eq_top`,
    `Papers.arxiv_2608_30575.not_tendsto_subseqCesaroMean_belinskyComplexFun_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2608_30575

attribute [local instance] factTwoPiPos

/-! ### 1. Numerator `subseqDirichletNum`, Prefix-Tail Split, and Uniform Kernel Bound -/

/-- Trigonometric numerator
$Q_m(t) = m^{-1} \sum_{k=1}^m \sin((a_k + 1/2) t)$ of the subsequential Dirichlet kernel along
`Papers.arxiv_2608_30575.belinskySeq` (`0` at `m = 0`). -/
def subseqDirichletNum (m : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Real.sin (((belinskySeq k : ℝ) + 1 / 2) * t)

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.subseqDirichletNum`. -/
theorem subseqDirichletNum_def (m : ℕ) :
    subseqDirichletNum m =
      fun t ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Real.sin (((belinskySeq k : ℝ) + 1 / 2) * t) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.subseqDirichletNum`. -/
@[simp, grind =]
theorem subseqDirichletNum_apply (m : ℕ) (t : ℝ) :
    subseqDirichletNum m t =
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Real.sin (((belinskySeq k : ℝ) + 1 / 2) * t) := by
  rfl

/-- At `m = 0`, `Papers.arxiv_2608_30575.subseqDirichletNum` vanishes identically. -/
theorem subseqDirichletNum_zero_left (t : ℝ) : subseqDirichletNum 0 t = 0 := by
  simp

/-- Quotient identity $\mathrm{Re}\,K_m(t) = Q_m(t) / \sin(t / 2)$ for `1 ≤ m` and `0 < t < π`. -/
theorem subseqDirichletKernel_belinskySeq_re_eq {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht₀ : 0 < t) (htπ : t < Real.pi) :
    (subseqDirichletKernel belinskySeq m (t : AddCircle (2 * Real.pi))).re =
      subseqDirichletNum m t / Real.sin (t / 2) := by
  rw [subseqDirichletKernel_two_pi_coe_re belinskySeq hm ht₀ htπ, subseqDirichletNum_apply]

private lemma integrable_mul_subseqDirichletKernel_re {h : ℝ → ℝ}
    (hh : Integrable h volume) (m : ℕ) :
    Integrable (fun t : ℝ ↦
      h t * (subseqDirichletKernel belinskySeq m (t : AddCircle (2 * Real.pi))).re) volume := by
  have hK_circle : Continuous (fun y : AddCircle (2 * Real.pi) ↦
      (subseqDirichletKernel belinskySeq m y).re) :=
    Complex.continuous_re.comp (continuous_subseqDirichletKernel belinskySeq m)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK_circle.continuousOn
  have hK_real : Continuous (fun t : ℝ ↦
      (subseqDirichletKernel belinskySeq m (t : AddCircle (2 * Real.pi))).re) :=
    hK_circle.comp continuous_quotient_mk'
  refine (hh.norm.mul_const C).mono'
    (hh.aestronglyMeasurable.mul hK_real.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hC (t : AddCircle (2 * Real.pi)) (Set.mem_univ _))
    (abs_nonneg _)

private lemma intervalIntegrable_mul_subseqDirichletKernel_re {h : ℝ → ℝ}
    (hh : Integrable h volume) (m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦
      h t * (subseqDirichletKernel belinskySeq m (t : AddCircle (2 * Real.pi))).re)
      volume 0 Real.pi :=
  (integrable_mul_subseqDirichletKernel_re hh m).intervalIntegrable

/-- Prefix-tail decomposition of $T_{M_{v_j}}^a f(0)$ into integrals of $g_j$ and $g - g_j$ against
the real part of $K_{M_{v_j}}$ on $[0, \pi]$. -/
theorem subseqCesaroMean_belinskyComplexFun_zero_split (j : ℕ) :
    subseqCesaroMean belinskySeq (MSeq (vSeq j)) belinskyComplexFun 0 =
      ((Real.pi⁻¹ *
        ((∫ t in (0 : ℝ)..Real.pi,
            partialG j t *
              (subseqDirichletKernel belinskySeq (MSeq (vSeq j))
                (t : AddCircle (2 * Real.pi))).re) +
          ∫ t in (0 : ℝ)..Real.pi,
            (limitG t - partialG j t) *
              (subseqDirichletKernel belinskySeq (MSeq (vSeq j))
                (t : AddCircle (2 * Real.pi))).re) : ℝ) : ℂ) := by
  rw [belinskyComplexFun_def,
    subseqCesaroMean_zero_of_even_ofReal belinskySeq (MSeq (vSeq j))
      integrable_belinskyFun belinskyFun_even]
  set K : ℝ → ℝ := fun t ↦
    (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re
  have hcongr : ∫ t in (0 : ℝ)..Real.pi, belinskyFun (t : AddCircle (2 * Real.pi)) * K t =
      ∫ t in (0 : ℝ)..Real.pi, (partialG j t * K t + (limitG t - partialG j t) * K t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    rw [belinskyFun_coe_of_mem_Icc_nonneg ht]
    ring
  rw [hcongr, intervalIntegral.integral_add
    (intervalIntegrable_mul_subseqDirichletKernel_re (integrable_partialG j)
      (MSeq (vSeq j)))
    (intervalIntegrable_mul_subseqDirichletKernel_re
      (integrable_limitG_sub_partialG j) (MSeq (vSeq j)))]

/-- Uniform norm bound $\|K_{M_v}(x)\| < 2 A_v$ for `1 ≤ v` and all
`x : AddCircle (2 * Real.pi)`. -/
theorem norm_subseqDirichletKernel_MSeq_lt {v : ℕ} (hv : 1 ≤ v)
    (x : AddCircle (2 * Real.pi)) :
    ‖subseqDirichletKernel belinskySeq (MSeq v) x‖ < 2 * (ASeq v : ℝ) := by
  have hM : 1 ≤ MSeq v := MSeq_pos hv
  have hle : ‖subseqDirichletKernel belinskySeq (MSeq v) x‖ ≤
      2 * (belinskySeq (MSeq v) : ℝ) + 1 :=
    norm_subseqDirichletKernel_le hM
      (fun k hk ↦ strictMono_belinskySeq.monotone (Finset.mem_Icc.mp hk).2) x
  have hA : (ASeq v : ℝ) = (belinskySeq (MSeq v) : ℝ) + 1 := by
    rw [ASeq_def]
    push_cast
    rfl
  linarith

/-- Uniform real-part bound $|\mathrm{Re}\,K_{M_v}(x)| < 2 A_v$ for `1 ≤ v` and all
`x : AddCircle (2 * Real.pi)`. -/
theorem abs_subseqDirichletKernel_MSeq_lt {v : ℕ} (hv : 1 ≤ v)
    (x : AddCircle (2 * Real.pi)) :
    |(subseqDirichletKernel belinskySeq (MSeq v) x).re| < 2 * (ASeq v : ℝ) :=
  (Complex.abs_re_le_norm _).trans_lt (norm_subseqDirichletKernel_MSeq_lt hv x)

/-! ### 2. Tail Integral Estimate -/

private lemma cSeq_add (m k : ℕ) : cSeq (m + k) = cSeq m * (2⁻¹ : ℝ) ^ k := by
  rw [cSeq_def, cSeq_def, pow_add]

private lemma betaSeq_add_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    betaSeq (m + k) ≤ betaSeq m * (4⁻¹ : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : betaSeq (m + k + 1) ≤ betaSeq (m + k) / 4 :=
      betaSeq_succ_le_div_four (by omega)
    rw [← Nat.add_assoc, pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 4⁻¹)]

private lemma integral_abs_blockFun_shift_le (j k : ℕ) :
    ∫ t, |blockFun (j + 1 + k) t| ≤
      (3 / 16 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) * (8⁻¹ : ℝ) ^ k := by
  have hlt := (integral_abs_blockFun_lt_betaSeq (j := j + 1 + k) (by omega)).le
  have hc : cSeq (j + 1 + k) = cSeq (j + 1) * (2⁻¹ : ℝ) ^ k := cSeq_add (j + 1) k
  have hb : betaSeq (j + 1 + k) ≤ betaSeq (j + 1) * (4⁻¹ : ℝ) ^ k :=
    betaSeq_add_le (by omega) k
  have hc_pos : 0 ≤ (3 / 16 : ℝ) * cSeq (j + 1 + k) :=
    mul_nonneg (by norm_num) (cSeq_pos (j + 1 + k)).le
  calc ∫ t, |blockFun (j + 1 + k) t|
      ≤ (3 / 16 : ℝ) * cSeq (j + 1 + k) * betaSeq (j + 1 + k) := hlt
    _ ≤ (3 / 16 : ℝ) * cSeq (j + 1 + k) * (betaSeq (j + 1) * (4⁻¹ : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hb hc_pos
    _ = (3 / 16 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) * ((2⁻¹ : ℝ) ^ k * (4⁻¹ : ℝ) ^ k) := by
        rw [hc]
        ring
    _ = (3 / 16 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) * (8⁻¹ : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num

private lemma integral_abs_limitG_sub_partialG_le (j : ℕ) :
    ∫ t, |limitG t - partialG j t| ≤
      (3 / 14 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) := by
  have hgeom : Summable fun k : ℕ ↦ (8⁻¹ : ℝ) ^ k :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hdom : Summable fun k : ℕ ↦
      (3 / 16 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) * (8⁻¹ : ℝ) ^ k :=
    hgeom.mul_left _
  have hsum_int : Summable fun k : ℕ ↦ ∫ t, |blockFun (j + 1 + k) t| :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_abs_blockFun_shift_le j) hdom
  have hpt : ∀ t : ℝ, |limitG t - partialG j t| ≤ ∑' k : ℕ, |blockFun (j + 1 + k) t| := fun t ↦ by
    have hsum_t : Summable fun k : ℕ ↦ signChoice (j + 1 + k) * blockFun (j + 1 + k) t :=
      ((summable_signChoice_mul_blockFun t).comp_injective (add_right_injective j)).congr
        fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [show j + k + 1 = j + 1 + k by omega]
    rw [limitG_sub_partialG_eq j t, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsum_t.norm).trans_eq (tsum_congr fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_signChoice, one_mul]
  have hm : ∀ k : ℕ, AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal |blockFun (j + 1 + k) t|) volume :=
    fun k ↦ ((continuous_abs.measurable.comp
      (measurable_blockFun (j + 1 + k))).ennreal_ofReal).aemeasurable
  have hlin_le : ENNReal.ofReal (∫ t, |limitG t - partialG j t|) ≤
      ENNReal.ofReal (∑' k : ℕ, ∫ t, |blockFun (j + 1 + k) t|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_limitG_sub_partialG j).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    calc ∫⁻ t, ENNReal.ofReal |limitG t - partialG j t|
        ≤ ∫⁻ t, ∑' k : ℕ, ENNReal.ofReal |blockFun (j + 1 + k) t| := by
          refine lintegral_mono fun t ↦ ?_
          have hsum_abs_t : Summable fun k : ℕ ↦ |blockFun (j + 1 + k) t| :=
            ((summable_abs_blockFun t).comp_injective (add_right_injective j)).congr fun k ↦ by
              dsimp only [Function.comp_apply]
              rw [show j + k + 1 = j + 1 + k by omega]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum_abs_t]
          exact ENNReal.ofReal_le_ofReal (hpt t)
      _ = ∑' k : ℕ, ∫⁻ t, ENNReal.ofReal |blockFun (j + 1 + k) t| := lintegral_tsum hm
      _ = ∑' k : ℕ, ENNReal.ofReal (∫ t, |blockFun (j + 1 + k) t|) := by
          refine tsum_congr fun k ↦ ?_
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrable_blockFun (j + 1 + k)).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
      _ = ENNReal.ofReal (∑' k : ℕ, ∫ t, |blockFun (j + 1 + k) t|) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsum_int).symm
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, ∫ t, |blockFun (j + 1 + k) t| :=
    tsum_nonneg fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hint_le : ∫ t, |limitG t - partialG j t| ≤ ∑' k : ℕ, ∫ t, |blockFun (j + 1 + k) t| :=
    (ENNReal.ofReal_le_ofReal_iff htsum_nonneg).mp hlin_le
  calc ∫ t, |limitG t - partialG j t|
      ≤ ∑' k : ℕ, ∫ t, |blockFun (j + 1 + k) t| := hint_le
    _ ≤ ∑' k : ℕ, (3 / 16 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) * (8⁻¹ : ℝ) ^ k :=
        hsum_int.tsum_le_tsum (integral_abs_blockFun_shift_le j) hdom
    _ = (3 / 16 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) * ∑' k : ℕ, (8⁻¹ : ℝ) ^ k :=
        tsum_mul_left
    _ = (3 / 14 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1)) := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        ring

/-- Tail integral bound
$\left|\int_0^\pi (g(t) - g_j(t)) \mathrm{Re}\,K_{M_{v_j}}(t)\,dt\right| \le \frac{3}{14} c_j$
for `1 ≤ j`. -/
theorem abs_intervalIntegral_tail_mul_kernel_le {j : ℕ} (hj : 1 ≤ j) :
    |∫ t in (0 : ℝ)..Real.pi,
        (limitG t - partialG j t) *
          (subseqDirichletKernel belinskySeq (MSeq (vSeq j))
            (t : AddCircle (2 * Real.pi))).re| ≤
      (3 / 14 : ℝ) * cSeq j := by
  set K : ℝ → ℝ := fun t ↦
    (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re
  have hv : 1 ≤ vSeq j := vSeq_pos hj
  have hA_pos : (0 : ℝ) < (ASeq (vSeq j) : ℝ) := Nat.cast_pos.mpr (ASeq_pos (vSeq j))
  have hint_prod : IntervalIntegrable (fun t : ℝ ↦ |(limitG t - partialG j t) * K t|)
      volume 0 Real.pi :=
    (intervalIntegrable_mul_subseqDirichletKernel_re
      (integrable_limitG_sub_partialG j) (MSeq (vSeq j))).abs
  have hint_tail : IntervalIntegrable
      (fun t : ℝ ↦ (2 * (ASeq (vSeq j) : ℝ)) * |limitG t - partialG j t|) volume 0 Real.pi :=
    (integrable_limitG_sub_partialG j).abs.intervalIntegrable.const_mul _
  have hstep1 : |∫ t in (0 : ℝ)..Real.pi, (limitG t - partialG j t) * K t| ≤
      (2 * (ASeq (vSeq j) : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, |limitG t - partialG j t| := by
    calc |∫ t in (0 : ℝ)..Real.pi, (limitG t - partialG j t) * K t|
        ≤ ∫ t in (0 : ℝ)..Real.pi, |(limitG t - partialG j t) * K t| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, (2 * (ASeq (vSeq j) : ℝ)) * |limitG t - partialG j t| := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le hint_prod hint_tail fun t _ ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (abs_subseqDirichletKernel_MSeq_lt hv (t : AddCircle (2 * Real.pi))).le (abs_nonneg _)
      _ = (2 * (ASeq (vSeq j) : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, |limitG t - partialG j t| :=
          intervalIntegral.integral_const_mul _ _
  have hstep2 : ∫ t in (0 : ℝ)..Real.pi, |limitG t - partialG j t| ≤
      ∫ t, |limitG t - partialG j t| := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact setIntegral_le_integral (integrable_limitG_sub_partialG j).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hbeta : betaSeq (j + 1) ≤ (ASeq (vSeq j) : ℝ)⁻¹ := betaSeq_succ_le_inv_ASeq hj
  calc |∫ t in (0 : ℝ)..Real.pi, (limitG t - partialG j t) * K t|
      ≤ (2 * (ASeq (vSeq j) : ℝ)) * ∫ t, |limitG t - partialG j t| :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ (2 * (ASeq (vSeq j) : ℝ)) * ((3 / 14 : ℝ) * (cSeq (j + 1) * betaSeq (j + 1))) :=
        mul_le_mul_of_nonneg_left (integral_abs_limitG_sub_partialG_le j) (by positivity)
    _ ≤ (2 * (ASeq (vSeq j) : ℝ)) * ((3 / 14 : ℝ) * (cSeq (j + 1) * (ASeq (vSeq j) : ℝ)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbeta (cSeq_pos (j + 1)).le) (by norm_num)
    _ = (3 / 14 : ℝ) * cSeq j := by
        rw [cSeq_succ j]
        field_simp [hA_pos.ne']

/-! ### 3. Block-Center Phase Resonance and Subinterval Positivity -/

private lemma cos_two_pow_mul_pi (r : ℕ) :
    Real.cos ((2 : ℝ) ^ r * Real.pi) = signWeight r := by
  rcases r with _ | m
  · simp [signWeight_zero, Real.cos_pi]
  · rw [signWeight_of_ne_zero (Nat.succ_ne_zero m),
      show (2 : ℝ) ^ (m + 1) * Real.pi = ((2 ^ m : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi (2 ^ m)

/-- Exact phase resonance at the subinterval center $t_{j,r}$ (`1 ≤ j`, `r : ℕ`):
$\sum_{k = N_{v_j} + 1}^{M_{v_j}} \sin((a_k + 1/2) t_{j,r}) = N_{v_j}^2 \sigma_{j,r}$. -/
theorem sum_sin_belinskySeq_block_centerPoint {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    ∑ k ∈ Finset.Icc (blockEnd (vSeq j) + 1) (MSeq (vSeq j)),
        Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r) =
      (blockEnd (vSeq j) ^ 2 : ℝ) * signWeight r := by
  have hv : 1 ≤ vSeq j := vSeq_pos hj
  set N := blockEnd (vSeq j)
  rw [MSeq_def]
  have hbij : ∑ k ∈ Finset.Icc (N + 1) (N + N ^ 2),
        Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r) =
      ∑ s ∈ Finset.Icc 1 (N ^ 2),
        Real.sin (((belinskySeq (N + s) : ℝ) + 1 / 2) * centerPoint j r) := by
    symm
    refine Finset.sum_bij (fun s _ ↦ N + s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs
      rw [Finset.mem_Icc] at hs ⊢
      omega
    · intro s₁ _ s₂ _ heq
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij]
  have hterm : ∀ s ∈ Finset.Icc 1 (N ^ 2),
      Real.sin (((belinskySeq (N + s) : ℝ) + 1 / 2) * centerPoint j r) = signWeight r := by
    intro s hs
    have hs_le : s ≤ N ^ 2 := (Finset.mem_Icc.mp hs).2
    rw [belinskySeq_block_rec hv hs_le]
    set a := belinskySeq N
    set q := s * (s + 1) / 2
    have hden_ne : (4 * (a : ℝ) + 2) ≠ 0 := by positivity
    have harg : (((a + (4 * a + 2) * q : ℕ) : ℝ) + 1 / 2) * centerPoint j r =
        ((2 : ℝ) ^ r * Real.pi + Real.pi / 2) +
          ((q * (2 * 2 ^ r + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [centerPoint_def, xSeq_def]
      push_cast
      field_simp [hden_ne]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two, cos_two_pow_mul_pi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show N ^ 2 + 1 - 1 = N ^ 2 by omega, nsmul_eq_mul, Nat.cast_pow]

/-- Prefix sine-sum lower bound
$\sigma_{j,r} \sum_{k=1}^{N_{v_j}} \sin((a_k + 1/2) t_{j,r}) \ge -N_{v_j}$. -/
theorem neg_blockEnd_le_signWeight_mul_sum_sin_prefix (j r : ℕ) :
    -(blockEnd (vSeq j) : ℝ) ≤
      signWeight r *
        ∑ k ∈ Finset.Icc 1 (blockEnd (vSeq j)),
          Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r) := by
  set N := blockEnd (vSeq j)
  suffices habs :
      |signWeight r *
          ∑ k ∈ Finset.Icc 1 N, Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r)| ≤
        (N : ℝ) from neg_le_of_abs_le habs
  rw [abs_mul, abs_signWeight, one_mul]
  calc |∑ k ∈ Finset.Icc 1 N, Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r)|
      ≤ ∑ k ∈ Finset.Icc 1 N, |Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Real.abs_sin_le_one _
    _ ≤ (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (show N + 1 - 1 ≤ N by omega)

/-- Subinterval-center lower bound $\sigma_{j,r} Q_{M_{v_j}}(t_{j,r}) \ge 3 / 5$ for `1 ≤ j`. -/
theorem signWeight_mul_subseqDirichletNum_centerPoint_ge {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    3 / 5 ≤ signWeight r * subseqDirichletNum (MSeq (vSeq j)) (centerPoint j r) := by
  have hv : 1 ≤ vSeq j := vSeq_pos hj
  set N := blockEnd (vSeq j)
  have hN4 : 4 ≤ N := four_le_blockEnd hv
  have hN_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  set M := MSeq (vSeq j)
  have hM_eq : M = N + N ^ 2 := MSeq_def (vSeq j)
  have hM_real : (M : ℝ) = (N : ℝ) + (N : ℝ) ^ 2 := by rw [hM_eq]; push_cast; rfl
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (MSeq_pos hv)
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) :=
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
  have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) M = Finset.Icc 1 M := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [subseqDirichletNum_apply, ← hunion, Finset.sum_union hdisj,
    sum_sin_belinskySeq_block_centerPoint hj r]
  set S₁ := ∑ k ∈ Finset.Icc 1 N, Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r)
  have hS₁ : -(N : ℝ) ≤ signWeight r * S₁ := neg_blockEnd_le_signWeight_mul_sum_sin_prefix j r
  have hrew : signWeight r * ((M : ℝ)⁻¹ * (S₁ + (N ^ 2 : ℝ) * signWeight r)) =
      (M : ℝ)⁻¹ * (signWeight r * S₁ + (N : ℝ) ^ 2 * (signWeight r * signWeight r)) := by
    ring
  rw [hrew, signWeight_sq, mul_one]
  calc (3 / 5 : ℝ)
      ≤ (-(N : ℝ) + (N : ℝ) ^ 2) / (M : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hM_pos, hM_real]
        nlinarith
    _ = (M : ℝ)⁻¹ * (-(N : ℝ) + (N : ℝ) ^ 2) := by ring
    _ ≤ (M : ℝ)⁻¹ * (signWeight r * S₁ + (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hM_pos.le)

/-- Lipschitz oscillation bound
$|Q_{M_{v_j}}(t) - Q_{M_{v_j}}(t_{j,r})| < 1 / 16$ for `1 ≤ j` and `t ∈ blockInterval j r`. -/
theorem abs_subseqDirichletNum_sub_lt {j r : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ blockInterval j r) :
    |subseqDirichletNum (MSeq (vSeq j)) t -
        subseqDirichletNum (MSeq (vSeq j)) (centerPoint j r)| < 1 / 16 := by
  have hv : 1 ≤ vSeq j := vSeq_pos hj
  set M := MSeq (vSeq j)
  have hM1 : 1 ≤ M := MSeq_pos hv
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  rw [blockInterval_def, Set.mem_Icc] at ht
  have hdist : |t - centerPoint j r| ≤ rhoSeq j :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [subseqDirichletNum_apply, subseqDirichletNum_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
  have hsum_le :
      |∑ k ∈ Finset.Icc 1 M,
          (Real.sin (((belinskySeq k : ℝ) + 1 / 2) * t) -
            Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r))| ≤
        ∑ _ ∈ Finset.Icc 1 M, (((belinskySeq M : ℝ) + 1 / 2) * rhoSeq j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_le : (belinskySeq k : ℝ) ≤ (belinskySeq M : ℝ) :=
      Nat.cast_le.mpr (strictMono_belinskySeq.monotone (Finset.mem_Icc.mp hk).2)
    have hpos_k : (0 : ℝ) ≤ (belinskySeq k : ℝ) + 1 / 2 := by positivity
    calc |Real.sin (((belinskySeq k : ℝ) + 1 / 2) * t) -
            Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r)|
        ≤ |((belinskySeq k : ℝ) + 1 / 2) * t -
            ((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r| := Real.abs_sin_sub_sin_le _ _
      _ = ((belinskySeq k : ℝ) + 1 / 2) * |t - centerPoint j r| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hpos_k]
      _ ≤ ((belinskySeq M : ℝ) + 1 / 2) * rhoSeq j :=
          mul_le_mul (by linarith) hdist (abs_nonneg _) (by positivity)
  have hA_gt : (belinskySeq M : ℝ) + 1 / 2 < (ASeq (vSeq j) : ℝ) := by
    rw [ASeq_def]
    push_cast
    linarith
  have hA_pos : (0 : ℝ) < (ASeq (vSeq j) : ℝ) := Nat.cast_pos.mpr (ASeq_pos (vSeq j))
  calc (M : ℝ)⁻¹ *
        |∑ k ∈ Finset.Icc 1 M,
            (Real.sin (((belinskySeq k : ℝ) + 1 / 2) * t) -
              Real.sin (((belinskySeq k : ℝ) + 1 / 2) * centerPoint j r))|
      ≤ (M : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 M, (((belinskySeq M : ℝ) + 1 / 2) * rhoSeq j) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)
    _ = ((belinskySeq M : ℝ) + 1 / 2) * rhoSeq j := by
        rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul,
          inv_mul_cancel_left₀ hM_pos.ne']
    _ < (ASeq (vSeq j) : ℝ) * rhoSeq j :=
        mul_lt_mul_of_pos_right hA_gt (rhoSeq_pos j)
    _ = 1 / 16 := by
        rw [rhoSeq_def]
        field_simp [hA_pos.ne']

/-- Uniform positivity $\sigma_{j,r} Q_{M_{v_j}}(t) > 1 / 2$ for `1 ≤ j` and
`t ∈ blockInterval j r`. -/
theorem one_half_lt_signWeight_mul_subseqDirichletNum {j r : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ blockInterval j r) :
    1 / 2 < signWeight r * subseqDirichletNum (MSeq (vSeq j)) t := by
  have hcenter := signWeight_mul_subseqDirichletNum_centerPoint_ge hj r
  have hdiff :
      |signWeight r * subseqDirichletNum (MSeq (vSeq j)) t -
          signWeight r * subseqDirichletNum (MSeq (vSeq j)) (centerPoint j r)| < 1 / 16 := by
    rw [← mul_sub, abs_mul, abs_signWeight, one_mul]
    exact abs_subseqDirichletNum_sub_lt hj ht
  linarith [(abs_lt.mp hdiff).1]

/-! ### 4. Block Integral Lower Bound and Unboundedness of Subsequential Cesàro Means -/

private lemma integrable_indicator_blockInterval (j r : ℕ) :
    Integrable (Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ))) volume := by
  rw [blockInterval_def, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma inv_centerPoint_add_rhoSeq_le_kernel_on_blockInterval {j r : ℕ} (hj : 1 ≤ j)
    (hr : r < RSeq j) {t : ℝ} (ht : t ∈ blockInterval j r) :
    (centerPoint j r + rhoSeq j)⁻¹ ≤
      signWeight r *
        (subseqDirichletKernel belinskySeq (MSeq (vSeq j))
          (t : AddCircle (2 * Real.pi))).re := by
  have hv : 1 ≤ vSeq j := vSeq_pos hj
  have hM : 1 ≤ MSeq (vSeq j) := MSeq_pos hv
  have ht_Ioo := blockInterval_subset_Ioo_zero_pi hj hr ht
  have ht₀ : 0 < t := ht_Ioo.1
  have htπ : t < Real.pi := ht_Ioo.2
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  have hQ : 1 / 2 ≤ signWeight r * subseqDirichletNum (MSeq (vSeq j)) t :=
    (one_half_lt_signWeight_mul_subseqDirichletNum hj ht).le
  have ht_upper : t ≤ centerPoint j r + rhoSeq j :=
    (Set.mem_Icc.mp (blockInterval_def j r ▸ ht)).2
  rw [subseqDirichletKernel_belinskySeq_re_eq hM ht₀ htπ, mul_div_assoc']
  calc (centerPoint j r + rhoSeq j)⁻¹
      ≤ t⁻¹ := inv_anti₀ ht₀ ht_upper
    _ = (1 / 2 : ℝ) / (t / 2) := by field_simp [ht₀.ne']
    _ ≤ (1 / 2 : ℝ) / Real.sin (t / 2) :=
        div_le_div_of_nonneg_left (by norm_num) hsin_pos hsin_le
    _ ≤ (signWeight r * subseqDirichletNum (MSeq (vSeq j)) t) / Real.sin (t / 2) :=
        div_le_div_of_nonneg_right hQ hsin_pos.le

/-- Exponential lower bound
$\int_0^\pi u_j(t) \mathrm{Re}\,K_{M_{v_j}}(t)\,dt \ge 2^j / 16$ for `1 ≤ j`. -/
theorem two_pow_div_sixteen_le_intervalIntegral_blockFun_mul_kernel {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ j / 16 ≤
      ∫ t in (0 : ℝ)..Real.pi,
        blockFun j t *
          (subseqDirichletKernel belinskySeq (MSeq (vSeq j))
            (t : AddCircle (2 * Real.pi))).re := by
  set M := MSeq (vSeq j)
  set K : ℝ → ℝ := fun t ↦ (subseqDirichletKernel belinskySeq M (t : AddCircle (2 * Real.pi))).re
  set ind : ℕ → ℝ → ℝ := fun r ↦ Set.indicator (blockInterval j r) (fun _ ↦ (1 : ℝ))
  have hcongr : (fun t : ℝ ↦ blockFun j t * K t) =
      fun t : ℝ ↦ (cSeq j * (ASeq (vSeq j) : ℝ)) *
        ∑ r ∈ Finset.range (RSeq j),
          centerPoint j r * ((ind r t * signWeight r) * K t) := by
    ext t
    rw [blockFun_apply, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [ind]
    ring
  have hint_term : ∀ r : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ centerPoint j r * ((ind r t * signWeight r) * K t))
        volume 0 Real.pi := fun r ↦
    (intervalIntegrable_mul_subseqDirichletKernel_re
      ((integrable_indicator_blockInterval j r).mul_const (signWeight r)) M).const_mul _
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun r _ ↦ hint_term r]
  have hsubint : ∀ r ∈ Finset.range (RSeq j),
      rhoSeq j ≤ ∫ t in (0 : ℝ)..Real.pi,
        centerPoint j r * ((ind r t * signWeight r) * K t) := by
    intro r hr_mem
    have hr : r < RSeq j := Finset.mem_range.mp hr_mem
    rw [intervalIntegral.integral_const_mul]
    have hto_real : ∫ t in (0 : ℝ)..Real.pi, (ind r t * signWeight r) * K t =
        ∫ t, (ind r t * signWeight r) * K t := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hnot : t ∉ blockInterval j r := fun hmem ↦
        ht (Set.Ioo_subset_Ioc_self (blockInterval_subset_Ioo_zero_pi hj hr hmem))
      dsimp only [ind]
      rw [Set.indicator_of_notMem hnot, zero_mul, zero_mul]
    rw [hto_real]
    have hint_lhs : Integrable (fun t : ℝ ↦ (centerPoint j r + rhoSeq j)⁻¹ * ind r t) volume :=
      (integrable_indicator_blockInterval j r).const_mul _
    have hint_rhs : Integrable (fun t : ℝ ↦ (ind r t * signWeight r) * K t) volume :=
      integrable_mul_subseqDirichletKernel_re
        ((integrable_indicator_blockInterval j r).mul_const (signWeight r)) M
    have hmono : ∫ t, (centerPoint j r + rhoSeq j)⁻¹ * ind r t ≤
        ∫ t, (ind r t * signWeight r) * K t := by
      refine integral_mono hint_lhs hint_rhs fun t ↦ ?_
      by_cases ht : t ∈ blockInterval j r
      · dsimp only [ind]
        rw [Set.indicator_of_mem ht, mul_one, one_mul]
        exact inv_centerPoint_add_rhoSeq_le_kernel_on_blockInterval hj hr ht
      · dsimp only [ind]
        rw [Set.indicator_of_notMem ht, mul_zero, zero_mul, zero_mul]
    have hlhs_val : ∫ t, (centerPoint j r + rhoSeq j)⁻¹ * ind r t =
        (centerPoint j r + rhoSeq j)⁻¹ * (2 * rhoSeq j) := by
      rw [integral_const_mul, integral_indicator_blockInterval]
    have hc_pos : 0 < centerPoint j r := centerPoint_pos j r
    have hrho_pos : 0 < rhoSeq j := rhoSeq_pos j
    have hrho_le : rhoSeq j ≤ centerPoint j r := by
      linarith [rhoSeq_lt_centerPoint_div_three j r]
    have hden_pos : 0 < centerPoint j r + rhoSeq j := by positivity
    calc rhoSeq j
        ≤ centerPoint j r * ((centerPoint j r + rhoSeq j)⁻¹ * (2 * rhoSeq j)) := by
          rw [show centerPoint j r * ((centerPoint j r + rhoSeq j)⁻¹ * (2 * rhoSeq j)) =
            (2 * centerPoint j r * rhoSeq j) / (centerPoint j r + rhoSeq j) by ring]
          exact (le_div_iff₀ hden_pos).mpr (by nlinarith)
      _ = centerPoint j r * ∫ t, (centerPoint j r + rhoSeq j)⁻¹ * ind r t := by rw [hlhs_val]
      _ ≤ centerPoint j r * ∫ t, (ind r t * signWeight r) * K t :=
          mul_le_mul_of_nonneg_left hmono hc_pos.le
  have hsum_ge : (RSeq j : ℝ) * rhoSeq j ≤
      ∑ r ∈ Finset.range (RSeq j),
        ∫ t in (0 : ℝ)..Real.pi, centerPoint j r * ((ind r t * signWeight r) * K t) := by
    calc (RSeq j : ℝ) * rhoSeq j
        = ∑ _ ∈ Finset.range (RSeq j), rhoSeq j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range (RSeq j),
            ∫ t in (0 : ℝ)..Real.pi, centerPoint j r * ((ind r t * signWeight r) * K t) :=
          Finset.sum_le_sum hsubint
  have hA_ne : (ASeq (vSeq j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ASeq_pos (vSeq j)).ne'
  have hcR : cSeq j * (RSeq j : ℝ) = (2 : ℝ) ^ j := by
    rw [cSeq_def, RSeq_def, Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 j, pow_mul, sq, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  calc (2 : ℝ) ^ j / 16
      = (cSeq j * (RSeq j : ℝ)) / 16 := by rw [hcR]
    _ = (cSeq j * (ASeq (vSeq j) : ℝ)) * ((RSeq j : ℝ) * rhoSeq j) := by
        rw [rhoSeq_def]
        field_simp [hA_ne]
    _ ≤ (cSeq j * (ASeq (vSeq j) : ℝ)) *
          ∑ r ∈ Finset.range (RSeq j),
            ∫ t in (0 : ℝ)..Real.pi, centerPoint j r * ((ind r t * signWeight r) * K t) :=
        mul_le_mul_of_nonneg_left hsum_ge
          (mul_nonneg (cSeq_pos j).le (Nat.cast_nonneg _))

/-- Exponential lower bound
$\left|\int_0^\pi g_j(t) \mathrm{Re}\,K_{M_{v_j}}(t)\,dt\right| \ge 2^j / 16$ for `1 ≤ j`. -/
theorem two_pow_div_sixteen_le_abs_intervalIntegral_partialG {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ j / 16 ≤
      |∫ t in (0 : ℝ)..Real.pi,
          partialG j t *
            (subseqDirichletKernel belinskySeq (MSeq (vSeq j))
              (t : AddCircle (2 * Real.pi))).re| := by
  rw [abs_intervalIntegral_partialG_mul_kernel hj]
  have hblock := two_pow_div_sixteen_le_intervalIntegral_blockFun_mul_kernel hj
  have hB : 0 ≤ |partialB j| := abs_nonneg _
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ j / 16 := by positivity
  exact (by linarith : (2 : ℝ) ^ j / 16 ≤ |partialB j| + _).trans (le_abs_self _)

/-- Quantitative lower bound
$\pi^{-1} (2^j / 16 - \frac{3}{14} c_j) \le \|T_{M_{v_j}}^a f(0)\|$ for `1 ≤ j`. -/
theorem norm_subseqCesaroMean_belinskyComplexFun_ge {j : ℕ} (hj : 1 ≤ j) :
    Real.pi⁻¹ * ((2 : ℝ) ^ j / 16 - (3 / 14 : ℝ) * cSeq j) ≤
      ‖subseqCesaroMean belinskySeq (MSeq (vSeq j)) belinskyComplexFun 0‖ := by
  rw [subseqCesaroMean_belinskyComplexFun_zero_split j, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  set I₁ := ∫ t in (0 : ℝ)..Real.pi,
    partialG j t *
      (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re
  set I₂ := ∫ t in (0 : ℝ)..Real.pi,
    (limitG t - partialG j t) *
      (subseqDirichletKernel belinskySeq (MSeq (vSeq j)) (t : AddCircle (2 * Real.pi))).re
  have hI₁ : (2 : ℝ) ^ j / 16 ≤ |I₁| :=
    two_pow_div_sixteen_le_abs_intervalIntegral_partialG hj
  have hI₂ : |I₂| ≤ (3 / 14 : ℝ) * cSeq j :=
    abs_intervalIntegral_tail_mul_kernel_le hj
  have htri : |I₁| - |I₂| ≤ |I₁ + I₂| := by
    have h := abs_add_le (I₁ + I₂) (-I₂)
    rw [add_neg_cancel_right, abs_neg] at h
    linarith
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.pi_pos.le)

private lemma two_mul_natCast_le_two_pow_succ (j : ℕ) :
    2 * (j : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 1))
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- Along the sparse block-endpoint subsequence $m = M_{v_{j+1}}$, the norms
$\|T_{M_{v_{j+1}}}^a f(0)\|$ diverge to $+\infty$ as $j \to \infty$. -/
theorem tendsto_norm_subseqCesaroMean_belinskyComplexFun_atTop :
    Tendsto
      (fun j : ℕ ↦
        ‖subseqCesaroMean belinskySeq (MSeq (vSeq (j + 1))) belinskyComplexFun 0‖)
      atTop atTop := by
  have hminor : Tendsto (fun j : ℕ ↦ Real.pi⁻¹ * ((j : ℝ) / 8 - 1)) atTop atTop := by
    have hlin : Tendsto (fun j : ℕ ↦ (j : ℝ) / 8 - 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 8)).atTop_add
        tendsto_const_nhds
    exact hlin.const_mul_atTop (inv_pos.mpr Real.pi_pos)
  refine tendsto_atTop_mono (fun j ↦ ?_) hminor
  have hge := norm_subseqCesaroMean_belinskyComplexFun_ge (j := j + 1) (by omega)
  have hc_le : cSeq (j + 1) ≤ 1 := by
    rw [cSeq_def]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hpow_ge : 2 * (j : ℝ) ≤ (2 : ℝ) ^ (j + 1) := two_mul_natCast_le_two_pow_succ j
  refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)).trans hge
  linarith

/-- For every real threshold `B`, there exists `m ≥ 1` with
`B < ‖subseqCesaroMean belinskySeq m belinskyComplexFun 0‖`. -/
theorem forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun (B : ℝ) :
    ∃ m ≥ 1, B < ‖subseqCesaroMean belinskySeq m belinskyComplexFun 0‖ := by
  obtain ⟨j, hj⟩ :=
    (Filter.tendsto_atTop.mp tendsto_norm_subseqCesaroMean_belinskyComplexFun_atTop (B + 1)).exists
  have hm : 1 ≤ MSeq (vSeq (j + 1)) := MSeq_pos (vSeq_pos (by omega))
  exact ⟨MSeq (vSeq (j + 1)), hm, by linarith⟩

/-- The set of norms `{‖T_m^a f(0)‖ | m ≥ 1}` of the subsequential Cesàro means of
`Papers.arxiv_2608_30575.belinskyComplexFun` at `0` is not bounded above in `ℝ`. -/
theorem not_bddAbove_norm_subseqCesaroMean_belinskyComplexFun :
    ¬ BddAbove {x : ℝ | ∃ m ≥ 1, x = ‖subseqCesaroMean belinskySeq m belinskyComplexFun 0‖} := by
  rw [bddAbove_def]
  rintro ⟨B, hB⟩
  obtain ⟨m, hm, hlt⟩ := forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun B
  have hle : ‖subseqCesaroMean belinskySeq m belinskyComplexFun 0‖ ≤ B := hB _ ⟨m, hm, rfl⟩
  linarith

/-- Extended-nonnegative-real formulation $\sup_{m \ge 1} \|T_m^a f(0)\|_e = \infty$ of the
unboundedness of the subsequential Cesàro means of `Papers.arxiv_2608_30575.belinskyComplexFun` at
`0`. -/
theorem iSup_enorm_subseqCesaroMean_belinskyComplexFun_eq_top :
    (⨆ m : {m : ℕ // 1 ≤ m}, ‖subseqCesaroMean belinskySeq m.1 belinskyComplexFun 0‖ₑ) = ⊤ := by
  by_contra hne
  set S := ⨆ m : {m : ℕ // 1 ≤ m}, ‖subseqCesaroMean belinskySeq m.1 belinskyComplexFun 0‖ₑ
  obtain ⟨m, hm, hlt⟩ :=
    forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun (S.toNNReal : ℝ)
  have hlt_ennreal : S < ‖subseqCesaroMean belinskySeq m belinskyComplexFun 0‖ₑ := by
    rw [← ENNReal.coe_toNNReal hne, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm]
    exact hlt
  exact hlt_ennreal.not_ge
    (le_iSup (fun idx : {m : ℕ // 1 ≤ m} ↦
      ‖subseqCesaroMean belinskySeq idx.1 belinskyComplexFun 0‖ₑ) ⟨m, hm⟩)

/-- For every `L : ℂ`, the subsequential Cesàro means `subseqCesaroMean belinskySeq m
belinskyComplexFun 0` fail to converge to `L` as `m → ∞`. -/
theorem not_tendsto_subseqCesaroMean_belinskyComplexFun_zero (L : ℂ) :
    ¬ Tendsto (fun m : ℕ ↦ subseqCesaroMean belinskySeq m belinskyComplexFun 0) atTop (𝓝 L) := by
  intro hL
  have hstrict_v : StrictMono (fun j : ℕ ↦ vSeq (j + 1)) :=
    strictMono_nat_of_lt_succ fun j ↦ vSeq_strictMonoOn (by omega)
  have hstrict_M : StrictMono (fun j : ℕ ↦ MSeq (vSeq (j + 1))) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    rw [MSeq_eq_blockEnd_succ (vSeq_pos (by omega)), MSeq_eq_blockEnd_succ (vSeq_pos (by omega))]
    exact strictMono_blockEnd (Nat.add_lt_add_right (hstrict_v (Nat.lt_succ_self j)) 1)
  have hbdd : Tendsto
      (fun j : ℕ ↦
        ‖subseqCesaroMean belinskySeq (MSeq (vSeq (j + 1))) belinskyComplexFun 0‖)
      atTop (𝓝 ‖L‖) :=
    hL.norm.comp hstrict_M.tendsto_atTop
  exact not_tendsto_nhds_of_tendsto_atTop
    tendsto_norm_subseqCesaroMean_belinskyComplexFun_atTop ‖L‖ hbdd

end Papers.arxiv_2608_30575

end
