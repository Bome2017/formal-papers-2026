module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.NegThetaEigenfunction

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Negative-$\theta$ Asymptotics, Conditioned Chain, and Invariant Measure

Formalizes Section 4.3 of `arXiv:2609.08794` for $\theta < 0$ and $\xi \in (0, 1)$, all under
standard Lean axioms:

- Lemma 4.12 (`asymptotic_neg_theta`): sharp started persistence asymptotics
  $p_n^{\xi, y}(\theta) \sim c(\theta, \lambda, \xi)\, h_{\theta, \xi}(y)\, \lambda^{n+1}$.
- Corollary 4.13 (`asymptotic_theta_neg_ohne_y`): generating-function identity on $|z| < z_0$ and
  unconditional persistence asymptotics
  $p_n^\xi(\theta) \sim c(\theta, \lambda, \xi)\, \lambda\, \lambda^{n+1}$.
- Right eigenfunction (`isRightEigenfunction_hNeg`), Markov kernel
  (`isMarkovKernel_reducedLimKernelOn_neg`), and convergence of conditioned finite-dimensional
  distributions (`theorem1_1_iii`).
- Left eigenfunction `hTildeNeg θ ξ x := hNeg θ⁻¹ ξ x`, Doob invariant probability measure,
  explicit $q$-trigonometric piecewise density `negInvariantMeasure` matching Eqs. `(251)–(254)`,
  uniqueness via 2-step strictly positive transition densities, and `theorem1_2_iii` /
  `theorem1_2_iii_on`.

## Source correspondence

Corresponds to Theorem `\ref{maintheorem}`(iii) (lines 205--211),
Theorem `\ref{invariant_distribution}`(iii) (lines 249--254), and Section 4.3 (Lemma 4.12
`\label{asymptotic_neg_theta}`, Corollary 4.13 `\label{asymptotic_theta_neg_ohne_y}`, and proofs
of Theorems 1.1(iii) and 1.2(iii), lines 1569--1690) of `arXiv:2609.08794`.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal Topology

/-! ### 1. Lemma 4.12 (`asymptotic_neg_theta`): started persistence asymptotics -/

/-- Ratio convergence $p_n^{\xi, y}(\theta) / (c(\theta, \lambda, \xi)\, \lambda^{n+1}) \to
h_{\theta, \xi}(y)$ for $\theta < 0$, $\xi \in (0, 1)$, and $y \in \mathbb{R}$. -/
theorem tendsto_persistenceProbStarted_div_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (y : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        persistenceProbStarted ξ θ y n / (negC θ ξ * negLambda θ ξ ^ (n + 1)))
      atTop (𝓝 (hNeg θ ξ y)) := by
  have hlam : 0 < negLambda θ ξ := negLambda_pos θ hξ0 hξ1
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hmul := (tendsto_persistenceProbStarted_mul_pow_neg hθ hξ0 hξ1 y).mul_const
    (negZ0 θ ξ / negC θ ξ)
  have hlim_eq : negC θ ξ * hNeg θ ξ y / negZ0 θ ξ * (negZ0 θ ξ / negC θ ξ) = hNeg θ ξ y := by
    field_simp [hc.ne', hz₀.ne']
  rw [hlim_eq] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [negZ0_def, inv_pow, pow_succ']
  have hpow : negLambda θ ξ ^ n ≠ 0 := pow_ne_zero n hlam.ne'
  field_simp [hc.ne', hlam.ne', hpow]

/-- Lemma 4.12 (`asymptotic_neg_theta`): for $\theta < 0$, $\xi \in (0, 1)$, and $y \in \mathbb{R}$,
$p_n^{\xi, y}(\theta) \sim c(\theta, \lambda, \xi)\, h_{\theta, \xi}(y)\, \lambda^{n+1}$ as
$n \to \infty$. -/
theorem asymptotic_neg_theta {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ) :
    (fun n : ℕ ↦ persistenceProbStarted ξ θ y n) ~[atTop]
      fun n : ℕ ↦ negC θ ξ * hNeg θ ξ y * negLambda θ ξ ^ (n + 1) := by
  have hh_ne : hNeg θ ξ y ≠ 0 := (hNeg_pos hθ hξ0 hξ1 y).ne'
  have hc_ne : negC θ ξ ≠ 0 := (negC_pos hθ hξ0 hξ1).ne'
  have hlam_ne : negLambda θ ξ ≠ 0 := (negLambda_pos θ hξ0 hξ1).ne'
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv := (tendsto_persistenceProbStarted_div_neg hθ hξ0 hξ1 y).div_const (hNeg θ ξ y)
  rw [div_self hh_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  have hpow_ne : negLambda θ ξ ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hlam_ne
  simp only [Pi.div_apply]
  field_simp [hh_ne, hc_ne, hpow_ne]

/-! ### 2. Corollary 4.13 (`asymptotic_theta_neg_ohne_y`): unconditional asymptotics -/

private noncomputable def shiftedPersistenceProb (ξ θ : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | n + 1 => persistenceProb ξ θ n

private lemma norm_shiftedPersistenceProb_le_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ : ℝ) (k : ℕ) :
    ‖(shiftedPersistenceProb ξ θ k : ℂ)‖ ≤ 1 := by
  cases k with
  | zero => simp [shiftedPersistenceProb]
  | succ n =>
    simp only [shiftedPersistenceProb, Complex.norm_real,
      Real.norm_of_nonneg (persistenceProb_nonneg _ _ _)]
    exact persistenceProb_le_one hξ0 hξ1 θ n

private lemma summable_norm_persistenceProb_mul {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(persistenceProb ξ θ n : ℂ)‖ * ‖z‖ ^ n := by
  refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n)) fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (persistenceProb_nonneg _ _ _)]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n)
    (persistenceProb_le_one hξ0 hξ1 θ n)

private lemma persistenceGF_eq_shifted_uncond_on_small_ball {θ ξ : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < min (negZ0 θ ξ) 1) :
    1 + z * persistenceGFUncond ξ θ z =
      negR1QuotPF θ ξ z / ((negZ0 θ ξ : ℂ) - z) := by
  have hz_z0 : ‖z‖ < negZ0 θ ξ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hz_two : ‖z‖ < 2 := hz_1.trans one_lt_two
  have hz_ne : z ≠ (negZ0 θ ξ : ℂ) := fun h ↦ by
    rw [h, Complex.norm_real, Real.norm_of_nonneg (negZ0_pos θ hξ0 hξ1).le] at hz_z0
    exact lt_irrefl _ hz_z0
  have hg_ne : negG θ ξ z ≠ 0 := fun hg0 ↦
    hz_ne ((zeros_g_neg_theta hθ hξ0 hξ1 hz_z0.le).mp hg0)
  have hdom_summ : Summable fun n : ℕ ↦ ‖z‖ ^ (n + 1) := by
    have hs := (summable_geometric_of_lt_one (norm_nonneg z) hz_1).mul_left ‖z‖
    refine hs.congr fun n ↦ ?_
    rw [pow_succ']
  have hgf_tend_uncond :
      Tendsto (fun y : ℝ ↦ persistenceGF ξ θ y z) atTop
        (𝓝 (1 + z * persistenceGFUncond ξ θ z)) := by
    have hev_gf : ∀ y : ℝ, persistenceGF ξ θ y z =
        1 + ∑' n : ℕ, (persistenceProbStarted ξ θ y (n + 1) : ℂ) * z ^ (n + 1) := by
      intro y
      have hsumm := summable_persistenceGF_of_norm_lt_one hξ0.le hξ1.le θ y hz_1
      rw [persistenceGF_def, hsumm.tsum_eq_zero_add,
        persistenceProbStarted_zero hξ0.le hξ1.le, Complex.ofReal_one, pow_zero, mul_one]
    have htsum_tend :
        Tendsto
          (fun y : ℝ ↦ ∑' n : ℕ, (persistenceProbStarted ξ θ y (n + 1) : ℂ) * z ^ (n + 1))
          atTop (𝓝 (∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * z ^ (n + 1))) := by
      refine tendsto_tsum_of_dominated_convergence hdom_summ (fun n ↦ ?_) ?_
      · have ht := (Complex.continuous_ofReal.tendsto _).comp
          (tendsto_persistenceProbStarted_atTop_of_neg hξ0.le hξ1.le hθ n)
        exact ht.mul_const (z ^ (n + 1))
      · refine Eventually.of_forall fun y n ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _)]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) (n + 1))
          (persistenceProbStarted_le_one hξ0.le hξ1.le θ y (n + 1))
    have hsum_uncond :
        Summable fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n :=
      Summable.of_norm_bounded (summable_norm_persistenceProb_mul hξ0.le hξ1.le θ hz_1) fun n ↦ by
        rw [norm_mul, norm_pow]
    have hmul_eq :
        (∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * z ^ (n + 1)) =
          z * persistenceGFUncond ξ θ z := by
      rw [persistenceGFUncond_def, ← hsum_uncond.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ]; ring
    rw [hmul_eq] at htsum_tend
    rw [show (fun y : ℝ ↦ persistenceGF ξ θ y z) = _ from funext hev_gf]
    exact htsum_tend.const_add 1
  have hgf_tend_quot :
      Tendsto (fun y : ℝ ↦ persistenceGF ξ θ y z) atTop (𝓝 (negR1Quot θ ξ z)) := by
    have hq : 0 < -θ := neg_pos.mpr hθ
    have hnot : -θ < 1 → (negU ξ : ℂ) * z ∉ qPoleSet (-θ) := fun hlt hm ↦
      notMem_qPoleSet_of_norm_lt hq hlt
        (norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0.le hξ1.le hz_two) hm
    have hsin := (tendsto_qSinShift_neg_atTop hq hnot).const_mul
      ((Real.sqrt (negGamma ξ))⁻¹ : ℂ)
    have hcos := (tendsto_qCosShift_neg_atTop hq hnot).const_mul (negR1Quot θ ξ z)
    have hcomb := hsin.add hcos
    rw [mul_zero, zero_add, mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hgf_eq := (hasSum_gf_neg_theta hθ hξ0 hξ1 y hz_z0).1.tsum_eq
    rw [← persistenceGF_def] at hgf_eq
    rw [hgf_eq, negThetaPF_div_sub_eq hξ0 hξ1 y hz_z0,
      negThetaPExt_eq_of_norm_lt hθ hξ0 hξ1 y hg_ne hz_two, negThetaP_pos_y hy]
  have heq_R := tendsto_nhds_unique hgf_tend_uncond hgf_tend_quot
  rwa [← negR1QuotExt_eq_of_norm_lt hθ hξ0 hξ1 hg_ne hz_two,
    ← negR1QuotPF_div_sub_eq hξ0 hξ1 hz_z0] at heq_R

/-- Generating-function identity on $|z| < z_0 = \lambda^{-1}$ for the unconditional
persistence probabilities (`\label{asymptotic_theta_neg_ohne_y}`):
$1 + z\,\hat{P}_{\xi, \theta}(z) = \mathrm{negR1QuotPF}_{\theta, \xi}(z) / (z_0 - z)$ with
absolute convergence of $\hat{P}_{\xi, \theta}(z)$. -/
theorem persistenceGFUncond_eq_negR1QuotPF_div {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < negZ0 θ ξ) :
    Summable (fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n) ∧
      1 + z * persistenceGFUncond ξ θ z =
        negR1QuotPF θ ξ z / ((negZ0 θ ξ : ℂ) - z) := by
  have hz₀_pos : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  let r₀ : ℝ := min (negZ0 θ ξ) 1
  have hr₀_pos : 0 < r₀ := lt_min hz₀_pos zero_lt_one
  obtain ⟨z₁, hz₀₁, hRPF_an⟩ := exists_analyticOnNhd_negR1QuotPF hθ hξ0 hξ1
  let f : ℂ → ℂ := fun w ↦ negR1QuotPF θ ξ w / ((negZ0 θ ξ : ℂ) - w)
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 (negZ0 θ ξ)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_ne : w ≠ (negZ0 θ ξ : ℂ) := fun h ↦ by
      rw [h, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le] at hw
      exact lt_irrefl _ hw
    exact (hRPF_an w (by rw [Metric.mem_ball, dist_zero_right]; exact hw.trans hz₀₁)).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hw_ne.symm)
  have hsumm_r₀ : ∀ w : ℂ, ‖w‖ < r₀ →
      Summable fun k : ℕ ↦ ‖(shiftedPersistenceProb ξ θ k : ℂ)‖ * ‖w‖ ^ k := by
    intro w hw
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_right _ _)
    refine (summable_geometric_of_lt_one (norm_nonneg w) hw1).of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) k)) fun k ↦ ?_
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) k)
      (norm_shiftedPersistenceProb_le_one hξ0.le hξ1.le θ k)
  have heq_r₀ : ∀ w : ℂ, ‖w‖ < r₀ →
      (∑' k : ℕ, (shiftedPersistenceProb ξ θ k : ℂ) * w ^ k) = f w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_right _ _)
    have hs_shift : Summable fun k : ℕ ↦ (shiftedPersistenceProb ξ θ k : ℂ) * w ^ k :=
      Summable.of_norm_bounded (hsumm_r₀ w hw) fun k ↦ by rw [norm_mul, norm_pow]
    have hs_p : Summable fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * w ^ n :=
      Summable.of_norm_bounded (summable_norm_persistenceProb_mul hξ0.le hξ1.le θ hw1) fun n ↦ by
        rw [norm_mul, norm_pow]
    have hsplit : (∑' k : ℕ, (shiftedPersistenceProb ξ θ k : ℂ) * w ^ k) =
        1 + w * persistenceGFUncond ξ θ w := by
      rw [hs_shift.tsum_eq_zero_add, shiftedPersistenceProb, Complex.ofReal_one, pow_zero,
        mul_one, persistenceGFUncond_def, ← hs_p.tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      simp [shiftedPersistenceProb, pow_succ]; ring
    rw [hsplit]
    exact persistenceGF_eq_shifted_uncond_on_small_ball hθ hξ0 hξ1 hw
  obtain ⟨hhas, hnorm⟩ := analytic_powerSeries_extension hz₀_pos hr₀_pos hsumm_r₀ heq_r₀ hf_an hz
  by_cases hz0 : z = 0
  · subst hz0
    have hsumm0 : Summable fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * (0 : ℂ) ^ n :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        simp [hn]
    refine ⟨hsumm0, ?_⟩
    rw [zero_mul, add_zero, sub_zero, ← sub_zero (negZ0 θ ξ : ℂ),
      negR1QuotPF_div_sub_eq hξ0 hξ1 hz, negR1QuotExt_zero hθ]
  · have hnorm_shift :
        Summable fun n : ℕ ↦ ‖(shiftedPersistenceProb ξ θ (n + 1) : ℂ) * z ^ (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr hnorm
    have hnorm_p : Summable fun n : ℕ ↦ ‖(persistenceProb ξ θ n : ℂ) * z ^ n‖ := by
      have hm := hnorm_shift.mul_left ‖z‖⁻¹
      refine hm.congr fun n ↦ ?_
      rw [shiftedPersistenceProb, norm_mul, norm_mul, pow_succ', norm_mul]
      field_simp [norm_ne_zero_iff.mpr hz0]
    have hs_p : Summable fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n := hnorm_p.of_norm
    refine ⟨hs_p, ?_⟩
    have hsplit : (∑' k : ℕ, (shiftedPersistenceProb ξ θ k : ℂ) * z ^ k) =
        1 + z * persistenceGFUncond ξ θ z := by
      rw [hhas.summable.tsum_eq_zero_add, shiftedPersistenceProb, Complex.ofReal_one, pow_zero,
        mul_one, persistenceGFUncond_def, ← hs_p.tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      simp [shiftedPersistenceProb, pow_succ]; ring
    rw [← hsplit]
    exact hhas.tsum_eq

/-- Ratio convergence $p_n^\xi(\theta) / ((c(\theta, \lambda, \xi)\, \lambda) \lambda^{n+1}) \to 1$
for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem tendsto_persistenceProb_div_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    Tendsto
      (fun n : ℕ ↦
        persistenceProb ξ θ n / ((negC θ ξ * negLambda θ ξ) * negLambda θ ξ ^ (n + 1)))
      atTop (𝓝 1) := by
  have hz₀ : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  have hlam : 0 < negLambda θ ξ := negLambda_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  obtain ⟨z₁, hz₀₁, hRPF_an⟩ := exists_analyticOnNhd_negR1QuotPF hθ hξ0 hξ1
  have hlim := tendsto_real_mul_pow_of_shifted_powerSeries_simple_pole hz₀ hz₀₁ hRPF_an
    (negR1QuotPF_at_pole θ ξ) fun z hz ↦ by
      simpa only [persistenceGFUncond_def] using
        persistenceGFUncond_eq_negR1QuotPF_div hθ hξ0 hξ1 hz
  have hc2_pos : 0 < negC θ ξ * negLambda θ ξ * negLambda θ ξ := mul_pos (mul_pos hc hlam) hlam
  have hL_eq : negC θ ξ / negZ0 θ ξ ^ 2 = negC θ ξ * negLambda θ ξ * negLambda θ ξ := by
    rw [negZ0_def, inv_pow, div_inv_eq_mul, sq, mul_assoc]
  rw [hL_eq] at hlim
  have hdiv := hlim.div_const (negC θ ξ * negLambda θ ξ * negLambda θ ξ)
  rw [div_self hc2_pos.ne'] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [negZ0_def, inv_pow, pow_succ]
  have hpow : negLambda θ ξ ^ n ≠ 0 := pow_ne_zero n hlam.ne'
  field_simp [hc.ne', hlam.ne', hpow]

/-- Corollary 4.13 (`asymptotic_theta_neg_ohne_y`): for $\theta < 0$ and $\xi \in (0, 1)$,
$p_n^\xi(\theta) \sim c_2(\theta, \xi)\, \lambda^{n+1}$ as $n \to \infty$, where
$c_2(\theta, \xi) = c(\theta, \lambda, \xi)\, \lambda$. -/
theorem asymptotic_theta_neg_ohne_y {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    (fun n : ℕ ↦ persistenceProb ξ θ n) ~[atTop]
      fun n : ℕ ↦ (negC θ ξ * negLambda θ ξ) * negLambda θ ξ ^ (n + 1) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_persistenceProb_div_neg hθ hξ0 hξ1)

/-! ### 3. Theorem 1.1(iii): right eigenfunction and limiting Doob $h$-transform chain -/

/-- Right eigenfunction equation $\lambda h_{\theta, \xi}(x) =
\int_{\{y > \theta x\}} h_{\theta, \xi}(y) \phi_\xi(y)\, \mathrm{d}y$ for $\theta < 0$ and
$\xi \in (0, 1)$. -/
theorem isRightEigenfunction_hNeg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    IsRightEigenfunction θ ξ (negLambda θ ξ) (hNeg θ ξ) := by
  have hlam : 0 < negLambda θ ξ := negLambda_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hc₂ : 0 < negC θ ξ * negLambda θ ξ := mul_pos hc hlam
  exact isRightEigenfunction_of_persistence_asymptotics hξ0.le hξ1.le hlam hc hc₂
    (tendsto_persistenceProbStarted_div_neg hθ hξ0 hξ1)
    (tendsto_persistenceProb_div_neg hθ hξ0 hξ1)

/-- The reduced Doob $h$-transform transition kernel $p'$ on $\Omega = \mathbb{R}$ is a Markov
kernel for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem isMarkovKernel_reducedLimKernelOn_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    IsMarkovKernel
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ) (negLambda θ ξ)) := by
  have hlam : 0 < negLambda θ ξ := negLambda_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hc₂ : 0 < negC θ ξ * negLambda θ ξ := mul_pos hc hlam
  exact isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics MeasurableSet.univ
    hξ0.le hξ1.le (continuous_hNeg hθ hξ0 hξ1)
    (fun x ↦ (hNeg_pos hθ hξ0 hξ1 x).le) hlam hc hc₂
    (fun x _ ↦ hNeg_pos hθ hξ0 hξ1 x)
    (fun x hx ↦ False.elim (hx (Set.mem_univ x)))
    (tendsto_persistenceProbStarted_div_neg hθ hξ0 hξ1)
    (tendsto_persistenceProb_div_neg hθ hξ0 hξ1)

/-- The full-space reduced Doob $h$-transform transition kernel $p'$ on $\mathbb{R}$ is a Markov
kernel for $\theta < 0$ and $\xi \in (0, 1)$. -/
lemma isMarkovKernel_reducedLimKernel_neg_univ {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) :
    IsMarkovKernel (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)) := by
  have hmk := isMarkovKernel_reducedLimKernelOn_neg hθ hξ0 hξ1
  refine ⟨fun x ↦ ⟨?_⟩⟩
  let x' : (Set.univ : Set ℝ) := ⟨x, Set.mem_univ x⟩
  have h1 : reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ) (negLambda θ ξ)
      x' Set.univ = 1 := measure_univ
  rwa [reducedLimKernelOn_apply_set, Subtype.coe_image_univ] at h1

/-- Theorem 1.1(iii) (`maintheorem`): for $\theta < 0$, $\xi \in (0, 1)$, and $\Omega = \mathbb{R}$,
the conditioned Markov chain $(M_k)_{k \ge 1}$ under $\mathbb{P}_y(\cdot \mid \Omega_n)$ converges
in finite-dimensional distributions to the time-homogeneous Doob $h$-transform Markov chain on
$\mathbb{R}$ with eigenfunction `hNeg θ ξ` and eigenvalue `negLambda θ ξ`. -/
theorem theorem1_1_iii {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    @HasLimitingCondChain Set.univ θ ξ
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ) (negLambda θ ξ))
      (isMarkovKernel_reducedLimKernelOn_neg hθ hξ0 hξ1) := by
  have hlam : 0 < negLambda θ ξ := negLambda_pos θ hξ0 hξ1
  have hc : 0 < negC θ ξ := negC_pos hθ hξ0 hξ1
  have hc₂ : 0 < negC θ ξ * negLambda θ ξ := mul_pos hc hlam
  exact hasLimitingCondChain_of_persistence_asymptotics MeasurableSet.univ
    hξ0.le hξ1.le (continuous_hNeg hθ hξ0 hξ1)
    (fun x ↦ (hNeg_pos hθ hξ0 hξ1 x).le) hlam hc hc₂
    (Or.inl ⟨hθ.le.trans zero_le_one, rfl⟩)
    (fun x _ ↦ hNeg_pos hθ hξ0 hξ1 x)
    (fun x hx ↦ False.elim (hx (Set.mem_univ x)))
    (tendsto_persistenceProbStarted_div_neg hθ hξ0 hξ1)
    (tendsto_persistenceProb_div_neg hθ hξ0 hξ1)

/-! ### 4. Theorem 1.2(iii): left eigenfunction, explicit invariant measure, and uniqueness -/

/-- Left eigenfunction $\tilde{h}_{\theta, \xi}(x) = h_{\theta^{-1}, \xi}(x)$ on $\mathbb{R}$
for $\theta < 0$ and $\xi \in (0, 1)$. -/
noncomputable def hTildeNeg (θ ξ x : ℝ) : ℝ :=
  hNeg θ⁻¹ ξ x

lemma hTildeNeg_def (θ ξ x : ℝ) : hTildeNeg θ ξ x = hNeg θ⁻¹ ξ x := by
  unfold hTildeNeg; rfl

lemma hTildeNeg_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (x : ℝ) :
    0 < hTildeNeg θ ξ x :=
  hNeg_pos (inv_lt_zero.mpr hθ) hξ0 hξ1 x

lemma measurable_hTildeNeg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    Measurable (hTildeNeg θ ξ) :=
  (continuous_hNeg (inv_lt_zero.mpr hθ) hξ0 hξ1).measurable

/-- Left eigenfunction equation for `hTildeNeg θ ξ` on $\mathbb{R}$ when $\theta < 0$ and
$\xi \in (0, 1)$. -/
theorem isLeftEigenfunctionOn_hTildeNeg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    IsLeftEigenfunctionOn Set.univ θ ξ (negLambda θ ξ) (hTildeNeg θ ξ) := by
  have hinv : θ⁻¹ < 0 := inv_lt_zero.mpr hθ
  have heig := (isRightEigenfunction_def _ _ _ _).mp (isRightEigenfunction_hNeg hinv hξ0 hξ1)
  rw [isLeftEigenfunctionOn_def]
  intro y _
  have hset : Set.univ ∩ {x : ℝ | θ * x < y} = Ioi (θ⁻¹ * y) := by
    ext x
    simp only [Set.univ_inter, Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · intro h
      have h1 := mul_lt_mul_of_neg_left h hinv
      rwa [← mul_assoc, inv_mul_cancel₀ hθ.ne, one_mul] at h1
    · intro h
      have h1 := mul_lt_mul_of_neg_left h hθ
      rwa [← mul_assoc, mul_inv_cancel₀ hθ.ne, one_mul] at h1
  rw [hTildeNeg_def, ← negLambda_inv hθ ξ, heig y, hset]
  rfl

lemma integrable_hTildeNeg_mul_laplace {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    Integrable (fun x : ℝ ↦ hTildeNeg θ ξ x * laplaceDensity ξ x) volume := by
  obtain ⟨M, _, hM⟩ := exists_bound_hNeg (inv_lt_zero.mpr hθ) hξ0 hξ1
  refine ((integrable_laplaceDensity ξ).const_mul M).mono'
    ((measurable_hTildeNeg hθ hξ0 hξ1).mul (measurable_laplaceDensity ξ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hTildeNeg_pos hθ hξ0 hξ1 x).le
    (laplaceDensity_nonneg hξ0.le hξ1.le x)), hTildeNeg_def]
  exact mul_le_mul_of_nonneg_right (hM x) (laplaceDensity_nonneg hξ0.le hξ1.le x)

lemma integrable_hNeg_mul_hTildeNeg_mul_laplace {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) :
    Integrable (fun x : ℝ ↦ hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x) volume := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_bound_hNeg hθ hξ0 hξ1
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_hNeg (inv_lt_zero.mpr hθ) hξ0 hξ1
  refine ((integrable_laplaceDensity ξ).const_mul (M₁ * M₂)).mono'
    ((((continuous_hNeg hθ hξ0 hξ1).measurable.mul
      (measurable_hTildeNeg hθ hξ0 hξ1)).mul
        (measurable_laplaceDensity ξ)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x :=
    mul_nonneg (mul_nonneg (hNeg_pos hθ hξ0 hξ1 x).le (hTildeNeg_pos hθ hξ0 hξ1 x).le)
      (laplaceDensity_nonneg hξ0.le hξ1.le x)
  change ‖hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x‖ ≤ M₁ * M₂ * laplaceDensity ξ x
  rw [Real.norm_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_right ?_ (laplaceDensity_nonneg hξ0.le hξ1.le x)
  exact mul_le_mul (hM₁ x) (hM₂ x) (hTildeNeg_pos hθ hξ0 hξ1 x).le hM₁_pos.le

lemma integral_pos_hNeg_mul_hTildeNeg_mul_laplace {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) :
    0 < ∫ x : ℝ, hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x := by
  have hint := integrable_hNeg_mul_hTildeNeg_mul_laplace hθ hξ0 hξ1
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦
      hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x :=
    ae_of_all _ fun x ↦
      mul_nonneg (mul_nonneg (hNeg_pos hθ hξ0 hξ1 x).le (hTildeNeg_pos hθ hξ0 hξ1 x).le)
        (laplaceDensity_nonneg hξ0.le hξ1.le x)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆
      Function.support fun x : ℝ ↦ hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x := by
    intro x hx
    rw [Function.mem_support]
    have hx0 : 0 < x := mem_Ioi.mp hx
    have h1 : 0 < hNeg θ ξ x := hNeg_pos hθ hξ0 hξ1 x
    have h2 : 0 < hTildeNeg θ ξ x := hTildeNeg_pos hθ hξ0 hξ1 x
    have h3 : 0 < laplaceDensity ξ x := by
      rw [laplaceDensity_of_pos ξ hx0]
      exact mul_pos (sub_pos.mpr hξ1) (Real.exp_pos (-x))
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Invariance of the Doob product probability measure for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem invariant_doobInvariantMeasure_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    IsProbabilityMeasure (doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ)) ∧
      (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)).Invariant
        (doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ)) :=
  invariant_doob_of_left_eigenfunction_univ hξ0.le hξ1.le (negLambda_pos θ hξ0 hξ1)
    (continuous_hNeg hθ hξ0 hξ1).measurable (hNeg_pos hθ hξ0 hξ1)
    (measurable_hTildeNeg hθ hξ0 hξ1) (fun x ↦ (hTildeNeg_pos hθ hξ0 hξ1 x).le)
    (isLeftEigenfunctionOn_hTildeNeg hθ hξ0 hξ1)
    (fun _ ↦ (integrable_hTildeNeg_mul_laplace hθ hξ0 hξ1).integrableOn)
    (integrable_hNeg_mul_hTildeNeg_mul_laplace hθ hξ0 hξ1)
    (integral_pos_hNeg_mul_hTildeNeg_mul_laplace hθ hξ0 hξ1)

/-- Explicit unnormalized $q$-trigonometric invariant density from Theorem 1.2(iii) (`(251)-(254)`):
$e^{-x}\cos_{-\theta}(a, -x)\cos_{-\theta^{-1}}(a, -x)$ for $x > 0$ and
$e^x\sin_{-\theta}(a, x)\sin_{-\theta^{-1}}(a, x)$ for $x \le 0$, where
$a = \arctan_{-\theta}(\sqrt{\xi/(1-\xi)})$. -/
noncomputable def negInvariantUnnormDensity (θ ξ x : ℝ) : ℝ :=
  let a : ℝ := qArctan (-θ) (Real.sqrt (ξ / (1 - ξ)))
  if 0 < x then
    Real.exp (-x) * (qCosShift (-θ) (a : ℂ) (-x)).re * (qCosShift (-θ⁻¹) (a : ℂ) (-x)).re
  else
    Real.exp x * (qSinShift (-θ) (a : ℂ) x).re * (qSinShift (-θ⁻¹) (a : ℂ) x).re

/-- Normalization constant $b$ from Theorem 1.2(iii) (`(254)`). -/
noncomputable def negInvariantNormConst (θ ξ : ℝ) : ℝ :=
  let a : ℝ := qArctan (-θ) (Real.sqrt (ξ / (1 - ξ)))
  (∫ x in Ioi (0 : ℝ),
      Real.exp (-x) * (qCosShift (-θ) (a : ℂ) (-x)).re *
        (qCosShift (-θ⁻¹) (a : ℂ) (-x)).re) +
    ∫ x in Iic (0 : ℝ),
      Real.exp x * (qSinShift (-θ) (a : ℂ) x).re * (qSinShift (-θ⁻¹) (a : ℂ) x).re

/-- Explicit invariant probability measure $\pi$ on $\mathbb{R}$ in Theorem 1.2(iii)
(`(251)-(254)`). -/
noncomputable def negInvariantMeasure (θ ξ : ℝ) : Measure ℝ :=
  volume.withDensity
    (fun x ↦ ENNReal.ofReal (negInvariantUnnormDensity θ ξ x / negInvariantNormConst θ ξ))

lemma negInvariantUnnormDensity_def (θ ξ x : ℝ) :
    negInvariantUnnormDensity θ ξ x =
      let a : ℝ := qArctan (-θ) (Real.sqrt (ξ / (1 - ξ)))
      if 0 < x then
        Real.exp (-x) * (qCosShift (-θ) (a : ℂ) (-x)).re * (qCosShift (-θ⁻¹) (a : ℂ) (-x)).re
      else
        Real.exp x * (qSinShift (-θ) (a : ℂ) x).re * (qSinShift (-θ⁻¹) (a : ℂ) x).re := by
  unfold negInvariantUnnormDensity; rfl

lemma negInvariantNormConst_def (θ ξ : ℝ) :
    negInvariantNormConst θ ξ =
      let a : ℝ := qArctan (-θ) (Real.sqrt (ξ / (1 - ξ)))
      (∫ x in Ioi (0 : ℝ),
          Real.exp (-x) * (qCosShift (-θ) (a : ℂ) (-x)).re *
            (qCosShift (-θ⁻¹) (a : ℂ) (-x)).re) +
        ∫ x in Iic (0 : ℝ),
          Real.exp x * (qSinShift (-θ) (a : ℂ) x).re * (qSinShift (-θ⁻¹) (a : ℂ) x).re := by
  unfold negInvariantNormConst; rfl

lemma negInvariantMeasure_def (θ ξ : ℝ) :
    negInvariantMeasure θ ξ =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (negInvariantUnnormDensity θ ξ x / negInvariantNormConst θ ξ)) := by
  unfold negInvariantMeasure; rfl

private lemma hNeg_mul_hTildeNeg_mul_laplace_eq_unnorm {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) {x : ℝ} (hx : x ≠ 0) :
    hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x =
      (1 - ξ) * negInvariantUnnormDensity θ ξ x := by
  have ha_inv : qArctan (-θ⁻¹) (Real.sqrt (ξ / (1 - ξ))) =
      qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) := by
    rw [show -θ⁻¹ = (-θ)⁻¹ by ring, qArctan_inv (neg_pos.mpr hθ)]
  let a : ℝ := qArctan (-θ) (Real.sqrt (ξ / (1 - ξ)))
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hnot : ¬ (0 < x) := not_lt.mpr hx_neg.le
    rw [hTildeNeg_def, hNeg_eq_arctan θ ξ (hξ0 := hξ0) (hξ1 := hξ1) x,
      hNeg_eq_arctan θ⁻¹ ξ (hξ0 := hξ0) (hξ1 := hξ1) x, ha_inv, negInvariantUnnormDensity_def]
    dsimp only
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [laplaceDensity_of_neg ξ hx_neg]
    have hsq_num : Real.sqrt (1 - ξ) * Real.sqrt (1 - ξ) = 1 - ξ :=
      Real.mul_self_sqrt (sub_pos.mpr hξ1).le
    have hsq_den : Real.sqrt ξ * Real.sqrt ξ = ξ := Real.mul_self_sqrt hξ0.le
    let s₁ : ℝ := (qSinShift (-θ) (a : ℂ) x).re
    let s₂ : ℝ := (qSinShift (-θ⁻¹) (a : ℂ) x).re
    change (Real.sqrt (1 - ξ) / Real.sqrt ξ * s₁) * (Real.sqrt (1 - ξ) / Real.sqrt ξ * s₂) *
        (ξ * Real.exp x) =
      (1 - ξ) * (Real.exp x * s₁ * s₂)
    calc (Real.sqrt (1 - ξ) / Real.sqrt ξ * s₁) * (Real.sqrt (1 - ξ) / Real.sqrt ξ * s₂) *
          (ξ * Real.exp x)
        = (Real.sqrt (1 - ξ) * Real.sqrt (1 - ξ)) / (Real.sqrt ξ * Real.sqrt ξ) * ξ *
            (Real.exp x * s₁ * s₂) := by ring
      _ = (1 - ξ) / ξ * ξ * (Real.exp x * s₁ * s₂) := by rw [hsq_num, hsq_den]
      _ = (1 - ξ) * (Real.exp x * s₁ * s₂) := by rw [div_mul_cancel₀ _ hξ0.ne']
  · rw [hTildeNeg_def, hNeg_eq_arctan θ ξ (hξ0 := hξ0) (hξ1 := hξ1) x,
      hNeg_eq_arctan θ⁻¹ ξ (hξ0 := hξ0) (hξ1 := hξ1) x, ha_inv, negInvariantUnnormDensity_def]
    dsimp only
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h]
    rw [laplaceDensity_of_pos ξ hx_pos]
    ring

/-- Explicit normalization identity $b = I / (1 - \xi) > 0$ and density representation of
`doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ)` matching Theorem 1.2(iii) (`(251)-(254)`). -/
theorem doobInvariantMeasure_neg_eq_withDensity {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) :
    0 < negInvariantNormConst θ ξ ∧
      negInvariantNormConst θ ξ =
        (∫ t : ℝ, hNeg θ ξ t * hTildeNeg θ ξ t * laplaceDensity ξ t) / (1 - ξ) ∧
      doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ) = negInvariantMeasure θ ξ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  let I : ℝ := ∫ t : ℝ, hNeg θ ξ t * hTildeNeg θ ξ t * laplaceDensity ξ t
  have hI_pos : 0 < I := integral_pos_hNeg_mul_hTildeNeg_mul_laplace hθ hξ0 hξ1
  have hint_prod : Integrable (fun x : ℝ ↦ hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x)
      volume := integrable_hNeg_mul_hTildeNeg_mul_laplace hθ hξ0 hξ1
  have hae_nonzero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (0 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  have hae_eq :
      (fun x : ℝ ↦ negInvariantUnnormDensity θ ξ x) =ᵐ[volume]
        fun x : ℝ ↦ (1 - ξ)⁻¹ * (hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x) := by
    filter_upwards [hae_nonzero] with x hx
    rw [hNeg_mul_hTildeNeg_mul_laplace_eq_unnorm hθ hξ0 hξ1 hx,
      ← mul_assoc, inv_mul_cancel₀ h1ξ.ne', one_mul]
  have hint_unnorm : Integrable (negInvariantUnnormDensity θ ξ) volume :=
    (hint_prod.const_mul (1 - ξ)⁻¹).congr hae_eq.symm
  have hb_eq_int : negInvariantNormConst θ ξ = ∫ x : ℝ, negInvariantUnnormDensity θ ξ x := by
    have hsplit : (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
    have h1 :
        (∫ x in Ioi (0 : ℝ), negInvariantUnnormDensity θ ξ x) =
          ∫ x in Ioi (0 : ℝ),
            Real.exp (-x) * (qCosShift (-θ) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ)
              (-x)).re *
              (qCosShift (-θ⁻¹) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) (-x)).re :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [negInvariantUnnormDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hx) h)]
    have h2_ae : Iio (0 : ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
    have h2 :
        (∫ x in Iic (0 : ℝ), negInvariantUnnormDensity θ ξ x) =
          ∫ x in Iic (0 : ℝ),
            Real.exp x * (qSinShift (-θ) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ)
              x).re *
              (qSinShift (-θ⁻¹) ((qArctan (-θ) (Real.sqrt (ξ / (1 - ξ))) : ℝ) : ℂ) x).re := by
      rw [← setIntegral_congr_set h2_ae, ← setIntegral_congr_set h2_ae]
      refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      have hnot : ¬ (0 < x) := not_lt.mpr (mem_Iio.mp hx).le
      rw [negInvariantUnnormDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    rw [negInvariantNormConst_def]
    dsimp only
    rw [← h1, ← h2, add_comm,
      ← setIntegral_union hdisj measurableSet_Ioi hint_unnorm.integrableOn
        hint_unnorm.integrableOn, hsplit, setIntegral_univ]
  have hb_eq : negInvariantNormConst θ ξ = I / (1 - ξ) := by
    rw [hb_eq_int, integral_congr_ae hae_eq, integral_const_mul, div_eq_inv_mul]
  have hb_pos : 0 < negInvariantNormConst θ ξ := hb_eq ▸ div_pos hI_pos h1ξ
  refine ⟨hb_pos, hb_eq, ?_⟩
  rw [doobInvariantMeasure_eq_withDensity, negInvariantMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [hae_nonzero] with x hx
  congr 1
  have hrel := hNeg_mul_hTildeNeg_mul_laplace_eq_unnorm hθ hξ0 hξ1 hx
  rw [hb_eq]
  have hI_ne : I ≠ 0 := hI_pos.ne'
  have h1ξ_ne : 1 - ξ ≠ 0 := h1ξ.ne'
  calc hNeg θ ξ x * hTildeNeg θ ξ x / I * laplaceDensity ξ x
      = (hNeg θ ξ x * hTildeNeg θ ξ x * laplaceDensity ξ x) / I := by ring
    _ = ((1 - ξ) * negInvariantUnnormDensity θ ξ x) / I := by rw [hrel]
    _ = negInvariantUnnormDensity θ ξ x / (I / (1 - ξ)) := by field_simp [hI_ne, h1ξ_ne]

private noncomputable def negTwoStepDensity (θ ξ x y : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ,
    doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) x z *
      doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) z y

private lemma aemeasurable_negTwoStepDensity {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (x : ℝ) :
    AEMeasurable (negTwoStepDensity θ ξ x) volume := by
  have hh_meas : Measurable (hNeg θ ξ) := (continuous_hNeg hθ hξ0 hξ1).measurable
  have hd_meas : Measurable (Function.uncurry (doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ))) :=
    measurable_doobKernelDensity hh_meas
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) x p.2 *
      doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) p.2 p.1
  have hF_meas : Measurable F :=
    (hd_meas.comp (measurable_const.prodMk measurable_snd)).mul
      (hd_meas.comp (measurable_snd.prodMk measurable_fst))
  exact hF_meas.lintegral_prod_right'.aemeasurable

private lemma pow_two_reducedLimKernel_neg_eq_withDensity {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (x : ℝ) :
    ((reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)) ^ (1 + 1)) x =
      volume.withDensity (negTwoStepDensity θ ξ x) := by
  have hh_meas : Measurable (hNeg θ ξ) := (continuous_hNeg hθ hξ0 hξ1).measurable
  have hd_meas : Measurable (Function.uncurry (doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ))) :=
    measurable_doobKernelDensity hh_meas
  let κ := reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)
  let d := doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ)
  ext s hs
  rw [Kernel.pow_succ_apply_eq_lintegral κ 1 x hs, pow_one, reducedLimKernel_apply hh_meas x,
    withDensity_apply _ hs]
  have hcongr : ∀ z : ℝ, κ z s = ∫⁻ y in s, d z y := fun z ↦
    reducedLimKernel_apply_set hh_meas z s
  simp_rw [hcongr]
  have hdx_meas : Measurable (d x) := hd_meas.comp (measurable_const.prodMk measurable_id)
  have hs_meas : Measurable fun z : ℝ ↦ ∫⁻ y in s, d z y := hd_meas.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume hdx_meas hs_meas]
  have hpull : (∫⁻ z : ℝ, (d x * fun z ↦ ∫⁻ y in s, d z y) z) =
      ∫⁻ z : ℝ, ∫⁻ y in s, d x z * d z y := by
    refine lintegral_congr fun z ↦ ?_
    exact (lintegral_const_mul _ (hd_meas.comp (measurable_const.prodMk measurable_id))).symm
  rw [hpull]
  have hprod_meas :
      AEMeasurable (Function.uncurry fun z y ↦ d x z * d z y) (volume.prod (volume.restrict s)) :=
    ((hdx_meas.comp measurable_fst).mul hd_meas).aemeasurable
  rw [lintegral_lintegral_swap hprod_meas]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rfl

private lemma ae_pos_negTwoStepDensity {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (x : ℝ) :
    ∀ᵐ y ∂(volume : Measure ℝ), 0 < negTwoStepDensity θ ξ x y := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  simp only [mem_compl_iff, mem_singleton_iff] at hy
  have hh_meas : Measurable (hNeg θ ξ) := (continuous_hNeg hθ hξ0 hξ1).measurable
  have hd_meas : Measurable (Function.uncurry (doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ))) :=
    measurable_doobKernelDensity hh_meas
  let a : ℝ := max (max (θ * x) (θ⁻¹ * y)) 0
  have hf_meas : Measurable fun z : ℝ ↦
      doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) x z *
        doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) z y :=
    (hd_meas.comp (measurable_const.prodMk measurable_id)).mul
      (hd_meas.comp (measurable_id.prodMk measurable_const))
  refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral (Ioi a) _)
  rw [← lintegral_indicator measurableSet_Ioi,
    lintegral_pos_iff_support (hf_meas.indicator measurableSet_Ioi)]
  have hsub : Ioi a ⊆ Function.support ((Ioi a).indicator fun z : ℝ ↦
      doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) x z *
        doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) z y) := by
    intro z hz
    rw [Function.mem_support, Set.indicator_of_mem hz]
    have hz_gt_a : a < z := mem_Ioi.mp hz
    have hxz : θ * x < z := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hz_gt_a)
    have hinv_z : θ⁻¹ * y < z := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hz_gt_a)
    have hzy : θ * z < y := by
      have h1 := mul_lt_mul_of_neg_left hinv_z hθ
      rwa [← mul_assoc, mul_inv_cancel₀ hθ.ne, one_mul] at h1
    have hz_pos : 0 < z := (le_max_right _ _).trans_lt hz_gt_a
    have h1 : 0 < doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) x z := by
      rw [doobKernelDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hxz h), ENNReal.ofReal_pos]
      have hx_h := hNeg_pos hθ hξ0 hξ1 x
      have hz_h := hNeg_pos hθ hξ0 hξ1 z
      have hlam := negLambda_pos θ hξ0 hξ1
      have hlap := laplaceDensity_pos hξ0 hξ1 hz_pos.ne'
      positivity
    have h2 : 0 < doobKernelDensity θ ξ (hNeg θ ξ) (negLambda θ ξ) z y := by
      rw [doobKernelDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hzy h), ENNReal.ofReal_pos]
      have hz_h := hNeg_pos hθ hξ0 hξ1 z
      have hy_h := hNeg_pos hθ hξ0 hξ1 y
      have hlam := negLambda_pos θ hξ0 hξ1
      have hlap := laplaceDensity_pos hξ0 hξ1 hy
      positivity
    exact (ENNReal.mul_pos h1.ne' h2.ne').ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Uniqueness of the invariant probability measure on $\mathbb{R}$ for $\theta < 0$ and
$\xi \in (0, 1)$, proved via 2-step strictly positive Lebesgue transition densities. -/
theorem eq_doobInvariantMeasure_neg_of_invariant {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) {π : Measure ℝ} [IsProbabilityMeasure π]
    (hπ : (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)).Invariant π) :
    π = doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ) := by
  have : IsMarkovKernel (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)) :=
    isMarkovKernel_reducedLimKernel_neg_univ hθ hξ0 hξ1
  have ⟨hprob, hinv⟩ := invariant_doobInvariantMeasure_neg hθ hξ0 hξ1
  have hh_meas : Measurable (hNeg θ ξ) := (continuous_hNeg hθ hξ0 hξ1).measurable
  refine unique_invariant_of_pow_pos_density (μ := volume) (fun x ↦ ?_) 1
    (aemeasurable_negTwoStepDensity hθ hξ0 hξ1)
    (pow_two_reducedLimKernel_neg_eq_withDensity hθ hξ0 hξ1)
    (ae_pos_negTwoStepDensity hθ hξ0 hξ1) hπ hinv
  rw [reducedLimKernel_apply hh_meas x]
  exact withDensity_absolutelyContinuous _ _

/-- Theorem 1.2(iii) (`invariant_distribution`): for $\theta < 0$ and $\xi \in (0, 1)$, the
reduced Doob $h$-transform kernel admits a unique invariant probability measure on $\mathbb{R}$,
namely the explicit $q$-trigonometric piecewise density measure `negInvariantMeasure θ ξ` (equal
to `doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ)`). -/
theorem theorem1_2_iii {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    (∃! π : Measure ℝ, IsProbabilityMeasure π ∧
      (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)).Invariant π) ∧
      doobInvariantMeasure ξ (hNeg θ ξ) (hTildeNeg θ ξ) = negInvariantMeasure θ ξ ∧
      0 < negInvariantNormConst θ ξ ∧
      IsProbabilityMeasure (negInvariantMeasure θ ξ) ∧
      (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)).Invariant
        (negInvariantMeasure θ ξ) := by
  have ⟨hprob, hinv⟩ := invariant_doobInvariantMeasure_neg hθ hξ0 hξ1
  obtain ⟨hb_pos, _, hid⟩ := doobInvariantMeasure_neg_eq_withDensity hθ hξ0 hξ1
  have hprob' : IsProbabilityMeasure (negInvariantMeasure θ ξ) := by rwa [← hid]
  have hinv' : (reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)).Invariant
      (negInvariantMeasure θ ξ) := by rwa [← hid]
  refine ⟨⟨negInvariantMeasure θ ξ, ⟨hprob', hinv'⟩, fun π ⟨hπ_prob, hπ_inv⟩ ↦ ?_⟩,
    hid, hb_pos, hprob', hinv'⟩
  exact (eq_doobInvariantMeasure_neg_of_invariant hθ hξ0 hξ1 hπ_inv).trans hid

/-- Subtype-space version of Theorem 1.2(iii) for
`reducedLimKernelOn Set.univ MeasurableSet.univ`. -/
theorem theorem1_2_iii_on {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    IsProbabilityMeasure
        ((negInvariantMeasure θ ξ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ)
        (negLambda θ ξ)).Invariant
        ((negInvariantMeasure θ ξ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
        (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ)
          (negLambda θ ξ)).Invariant π →
          π = (negInvariantMeasure θ ξ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) := by
  let ν : Measure (Set.univ : Set ℝ) :=
    (negInvariantMeasure θ ξ).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)
  change IsProbabilityMeasure ν ∧
    (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ)
      (negLambda θ ξ)).Invariant ν ∧
    ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ)
        (negLambda θ ξ)).Invariant π →
        π = ν
  have hemb : MeasurableEmbedding (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe MeasurableSet.univ
  have ⟨huniq, _, _, hprob, hinv⟩ := theorem1_2_iii hθ hξ0 hξ1
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ MeasurableSet.univ,
      Subtype.coe_image_univ, measure_univ]
  let κ := reducedLimKernel θ ξ (hNeg θ ξ) (negLambda θ ξ)
  have hclosed : κ.IsClosedSet (Set.univ : Set ℝ) :=
    (Kernel.isClosedSet_def _ _).mpr fun x _ ↦ by simp
  have hν_inv :
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hNeg θ ξ)
        (negLambda θ ξ)).Invariant ν := by
    rw [reducedLimKernelOn_def]
    exact (Kernel.invariant_comap_subtype_iff κ MeasurableSet.univ hclosed
      (negInvariantMeasure θ ξ) (by simp)).mpr hinv
  refine ⟨hν_prob, hν_inv, fun π _ hπ ↦ ?_⟩
  have hmap_prob : IsProbabilityMeasure (π.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hmap_inv : κ.Invariant (π.map Subtype.val) := by
    rw [reducedLimKernelOn_def] at hπ
    exact (Kernel.invariant_subtype_iff κ MeasurableSet.univ hclosed π).mp hπ
  have hmap_eq : π.map Subtype.val = negInvariantMeasure θ ξ := by
    have h1 := huniq.unique ⟨hmap_prob, hmap_inv⟩ ⟨hprob, hinv⟩
    exact h1
  ext s hs
  dsimp only [ν]
  rw [← hmap_eq, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hs),
    Subtype.val_injective.preimage_image]

end Papers.arxiv_2609_08794
