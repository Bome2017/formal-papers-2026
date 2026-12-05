module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.LimitProcess
public import Papers.arxiv_2610_00614.Martingale

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Moments.Variance

/-!
# Linear-Scale Martingale Limit Theorem and Classical Uniform Benchmark

This module formalizes the general linear-scale almost-sure and $L^2$ path-length limit theorem for
positive deterministic attachment weights satisfying $p_n = O(n^{-1})$, its specialization to power
weights $w_i = i^\alpha$ across all $\alpha \in \mathbb{R}$, the irregular oscillating-weight
example demonstrating that no regular cumulative-weight asymptotic is needed, and the exact recovery
of the classical uniform recursive tree ($\alpha = 0$) from Section 6 and Section 6.1 of Gałązka
and Wdowicka, *Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global
Fluctuations* (`arXiv:2610.00614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».innovationVar_isBigO_log`,
  `Papers.«arxiv-2610.00614».summable_attachmentProb_sq_mul_innovationVar`,
  `Papers.«arxiv-2610.00614».summable_innovationVar_div_sq`:
  logarithmic growth $v_n = O(\log n)$ and square-summability estimates under $p_n = O(n^{-1})$.
* `Papers.«arxiv-2610.00614».limitRandomVar`, `Papers.«arxiv-2610.00614».asymptoticVarCoeff`,
  `Papers.«arxiv-2610.00614».ae_tendsto_weightedDepthMartingale`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_weightedDepthMartingale`,
  `Papers.«arxiv-2610.00614».ae_tendsto_centeredPathLength_div`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_centeredPathLength_div`,
  `Papers.«arxiv-2610.00614».integral_limitRandomVar_eq_zero`,
  `Papers.«arxiv-2610.00614».variance_limitRandomVar_eq`,
  `Papers.«arxiv-2610.00614».asymptoticVarCoeff_pos`,
  `Papers.«arxiv-2610.00614».not_ae_eq_const_limitRandomVar`,
  `Papers.«arxiv-2610.00614».variance_totalPathLength_isEquivalent`:
  almost-sure and $L^2$ convergence of $M_n$ and $(T_n - \mathbb{E}[T_n]) / n$ to $Z$, centering,
  strict positivity of $\sigma^2$, nondegeneracy of $Z$, and $\mathrm{Var}(T_n) \sim \sigma^2 n^2$.
* `Papers.«arxiv-2610.00614».powerLimitRandomVar`,
  `Papers.«arxiv-2610.00614».powerAsymptoticVarCoeff`,
  `Papers.«arxiv-2610.00614».powerAttachmentProb_isBigO_inv`,
  `Papers.«arxiv-2610.00614».ae_tendsto_powerCenteredPathLength_div`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_powerCenteredPathLength_div`,
  `Papers.«arxiv-2610.00614».variance_powerTotalPathLength_isEquivalent`:
  unconditional power-weight path-length limit theorem for every $\alpha \in \mathbb{R}$.
* `Papers.«arxiv-2610.00614».oscillatingWeight`,
  `Papers.«arxiv-2610.00614».oscillatingWeight_pos`,
  `Papers.«arxiv-2610.00614».attachmentProb_oscillatingWeight_isBigO_inv`,
  `Papers.«arxiv-2610.00614».oscillatingWeight_cumulative_div_sub_isBigO`,
  `Papers.«arxiv-2610.00614».not_exists_tendsto_oscillatingWeight_cumulative_div`,
  `Papers.«arxiv-2610.00614».not_isEquivalent_oscillatingWeight_cumulative_rpow`:
  oscillating weights $w_n = 1 + \frac{1}{2} \sin(\log n)$ satisfying $p_n = O(n^{-1})$ whose
  cumulative weights $W_n$ have no linear limit and no power-law asymptotic $c n^\gamma$.
* `Papers.«arxiv-2610.00614».powerAttachmentProb_zero`,
  `Papers.«arxiv-2610.00614».integral_uniform_totalPathLength`,
  `Papers.«arxiv-2610.00614».uniform_centeredPathLength_div_eq_sum`,
  `Papers.«arxiv-2610.00614».uniform_innovationVar_eq`,
  `Papers.«arxiv-2610.00614».uniform_variance_totalPathLength_div_sq_eq`,
  `Papers.«arxiv-2610.00614».powerAsymptoticVarCoeff_zero`,
  `Papers.«arxiv-2610.00614».ae_tendsto_uniform_centeredPathLength`,
  `Papers.«arxiv-2610.00614».tendsto_eLpNorm_uniform_centeredPathLength`,
  `Papers.«arxiv-2610.00614».variance_uniform_totalPathLength_isEquivalent`:
  exact finite-$n$ identities and limiting variance $(2 - \pi^2 / 6) n^2$ for the uniform recursive
  tree ($\alpha = 0$).

## Source correspondence

* Section 6, Lemma 6.1 (`lem:general-square-summability`, `eq:general-square-summability`):
  `innovationVar_isBigO_log`, `summable_attachmentProb_sq_mul_innovationVar`,
  `summable_innovationVar_div_sq`.
* Section 6, Theorem 6.2 (`thm:general-path-length-limit`, `eq:general-limit-series`,
  `eq:general-path-length-limit`, `eq:general-variance-limit`): `limitRandomVar`,
  `asymptoticVarCoeff`, `memLp_limitRandomVar`, `ae_tendsto_weightedDepthMartingale`,
  `tendsto_eLpNorm_weightedDepthMartingale`, `ae_tendsto_centeredPathLength_div`,
  `tendsto_eLpNorm_centeredPathLength_div`, `integral_limitRandomVar_eq_zero`,
  `integral_limitRandomVar_sq_eq`, `variance_limitRandomVar_eq`, `asymptoticVarCoeff_pos`,
  `not_ae_eq_const_limitRandomVar`, `tendsto_variance_totalPathLength_div_sq`,
  `variance_totalPathLength_isEquivalent`.
* Section 6, Corollary 6.3 (`cor:power-path-length-limit`, `eq:power-path-length-limit`,
  `eq:power-variance-limit`): `powerLimitRandomVar`, `powerAsymptoticVarCoeff`,
  `powerAttachmentProb_isBigO_inv`, `memLp_powerLimitRandomVar`,
  `ae_tendsto_powerWeightedDepthMartingale`, `tendsto_eLpNorm_powerWeightedDepthMartingale`,
  `ae_tendsto_powerCenteredPathLength_div`, `tendsto_eLpNorm_powerCenteredPathLength_div`,
  `integral_powerLimitRandomVar_eq_zero`, `variance_powerLimitRandomVar_eq`,
  `powerAsymptoticVarCoeff_pos`, `not_ae_eq_const_powerLimitRandomVar`,
  `tendsto_variance_powerTotalPathLength_div_sq`, `variance_powerTotalPathLength_isEquivalent`.
* Section 6, Remark 6.4: `oscillatingWeight`, `oscillatingWeight_pos`,
  `attachmentProb_oscillatingWeight_isBigO_inv`, `oscillatingWeight_cumulative_div_sub_isBigO`,
  `not_exists_tendsto_oscillatingWeight_cumulative_div`,
  `not_isEquivalent_oscillatingWeight_cumulative_rpow`.
* Section 6.1, Corollary 6.5 (`cor:uniform`, `eq:uniform-mean`, `eq:uniform-martingale`,
  `eq:uniform-var-exact`, `eq:uniform-var-asym`, `eq:uniform-v`):
  `powerAttachmentProb_zero`, `integral_uniform_totalPathLength`,
  `uniform_centeredPathLength_div_eq_sum`, `uniform_innovationVar_eq`,
  `uniform_variance_totalPathLength_div_sq_eq`, `powerAsymptoticVarCoeff_zero`,
  `ae_tendsto_uniform_centeredPathLength`, `tendsto_eLpNorm_uniform_centeredPathLength`,
  `variance_uniform_totalPathLength_isEquivalent`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2610_00614

/-! ### Square Summability for Deterministic Attachment Weights -/

private theorem sum_Icc_two_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 2 n, f j = ∑ k ∈ Finset.range (n - 1), f (k + 2) := by
  rcases lt_or_ge n 1 with hn | hn
  · interval_cases n; simp
  · have h : Finset.Icc 2 n = Finset.Ico 2 (n + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [h, Finset.sum_Ico_eq_sum_range, show n + 1 - 2 = n - 1 by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

private theorem log_le_two_mul_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log x := Real.log_rpow hx (1 / 2)
  have h2 : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 2))
  linarith

private theorem tendsto_log_div_atTop_nhds_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
  refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun n hn ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg n)) ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    Real.log n / (n : ℝ) ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) := by
      gcongr; exact log_le_two_mul_rpow_half hn_pos
    _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']; norm_num

private theorem exists_attachmentProb_le_div {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 1 ≤ j → attachmentProb w j ≤ K / (j : ℝ) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  let C : ℝ := max c 0
  have hC : 0 ≤ C := le_max_right c 0
  let K : ℝ := C + (N : ℝ) + 1
  refine ⟨K, by positivity, fun j hj ↦ ?_⟩
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  rcases le_or_gt N j with hNj | hNj
  · have hbound := hN j hNj
    rw [Real.norm_of_nonneg (attachmentProb_pos hw hj).le,
      Real.norm_of_nonneg (inv_nonneg.mpr hj_pos.le)] at hbound
    calc
      attachmentProb w j ≤ c * (j : ℝ)⁻¹ := hbound
      _ ≤ C * (j : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left c 0) (inv_nonneg.mpr hj_pos.le)
      _ ≤ K * (j : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        (by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) N]) (inv_nonneg.mpr hj_pos.le)
      _ = K / (j : ℝ) := (div_eq_mul_inv K (j : ℝ)).symm
  · have hjN : (j : ℝ) ≤ K := by
      have hjN' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNj.le
      dsimp [K]; linarith
    calc
      attachmentProb w j ≤ 1 := attachmentProb_le_one hw hj
      _ = (j : ℝ) / (j : ℝ) := (div_self hj_pos.ne').symm
      _ ≤ K / (j : ℝ) := by gcongr

private theorem innovationVar_le_sum_attachmentProb {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (n : ℕ) :
    innovationVar w hw n ≤ ∑ j ∈ Finset.Icc 2 (n - 1), attachmentProb w j := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hp_pos : 0 ≤ attachmentProb w m := (attachmentProb_pos hw (by omega)).le
      have hp_le : attachmentProb w m ≤ 1 := attachmentProb_le_one hw (by omega)
      have hv_nn : 0 ≤ innovationVar w hw m := innovationVar_nonneg w hw m
      have hstep : innovationVar w hw (m + 1) ≤ innovationVar w hw m + attachmentProb w m := by
        rw [innovationVar_succ hw hm]
        have h1 : (1 - (attachmentProb w m) ^ 2) * innovationVar w hw m ≤
            1 * innovationVar w hw m :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (attachmentProb w m)]) hv_nn
        have h2 : attachmentProb w m * (1 - attachmentProb w m) ≤ attachmentProb w m * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hp_pos
        linarith
      simp only [Nat.add_sub_cancel]
      have hsplit : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc 2 (m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]; linarith

private theorem exists_innovationVar_le_mul_log {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → innovationVar w hw n ≤ C * Real.log n := by
  obtain ⟨K, hK_pos, hK⟩ := exists_attachmentProb_le_div hw hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := K * (1 / Real.log 2 + 1)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hone_le : 1 ≤ (1 / Real.log 2) * Real.log n := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  calc
    innovationVar w hw n
      ≤ ∑ j ∈ Finset.Icc 2 (n - 1), attachmentProb w j := innovationVar_le_sum_attachmentProb hw n
    _ ≤ ∑ j ∈ Finset.Icc 2 (n - 1), K / (j : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hK j (by have := (Finset.mem_Icc.mp hj).1; omega)
    _ ≤ ∑ j ∈ Finset.Icc 1 n, K / (j : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
          div_nonneg hK_pos.le (Nat.cast_nonneg j)
        have hmem := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ = K * (harmonic n : ℝ) := by
        simp only [div_eq_mul_inv, ← Finset.mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum,
          Rat.cast_inv, Rat.cast_natCast]
    _ ≤ K * (1 + Real.log n) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hK_pos.le
    _ ≤ K * ((1 / Real.log 2) * Real.log n + Real.log n) := by gcongr
    _ = C * Real.log n := by dsimp [C]; ring

/-- Under the attachment-probability bound $p_n = O(n^{-1})$, the innovation variances satisfy
$v_n = O(\log n)$. -/
theorem innovationVar_isBigO_log {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    (fun n : ℕ ↦ innovationVar w hw n) =O[Filter.atTop] (fun n : ℕ ↦ Real.log n) := by
  obtain ⟨C, _, hC⟩ := exists_innovationVar_le_mul_log hw hp
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (innovationVar_nonneg w hw n),
    Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]
  exact hC n hn

/-- Under $p_n = O(n^{-1})$, the series $\sum_{j \ge 2} v_j / j^2$ is summable. -/
theorem summable_innovationVar_div_sq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Summable (fun j : ℕ ↦ innovationVar w hw (j + 2) / ((j + 2 : ℝ) ^ 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_innovationVar_le_mul_log hw hp
  have hbase : Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le
    (fun j ↦ div_nonneg (innovationVar_nonneg w hw (j + 2)) (sq_nonneg _)) (fun j ↦ ?_)
    (hbase.mul_left (2 * C))
  have hj_pos : 0 < ((j + 2 : ℕ) : ℝ) := by positivity
  have hcast : ((j + 2 : ℕ) : ℝ) = (j + 2 : ℝ) := by push_cast; rfl
  rw [← hcast]
  calc
    innovationVar w hw (j + 2) / (((j + 2 : ℕ) : ℝ) ^ 2)
      ≤ (C * Real.log (j + 2 : ℕ)) / (((j + 2 : ℕ) : ℝ) ^ 2) := by
        gcongr; exact hC (j + 2) (Nat.le_add_left 2 j)
    _ ≤ (C * (2 * ((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) / (((j + 2 : ℕ) : ℝ) ^ 2) := by
        gcongr; exact log_le_two_mul_rpow_half hj_pos
    _ = 2 * C * ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hsq : (((j + 2 : ℕ) : ℝ) ^ 2) = ((j + 2 : ℕ) : ℝ) ^ (2 : ℝ) :=
          (Real.rpow_natCast ((j + 2 : ℕ) : ℝ) 2).symm
        rw [show C * (2 * ((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) =
          2 * C * ((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) by ring,
          mul_div_assoc, hsq, ← Real.rpow_sub hj_pos]
        norm_num

/-- Under $p_n = O(n^{-1})$, the weighted innovation-variance series $\sum_{j \ge 2} p_j^2 v_j$ is
summable. -/
theorem summable_attachmentProb_sq_mul_innovationVar {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Summable (fun j : ℕ ↦ (attachmentProb w (j + 2)) ^ 2 * innovationVar w hw (j + 2)) := by
  obtain ⟨K, _, hK⟩ := exists_attachmentProb_le_div hw hp
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (sq_nonneg _) (innovationVar_nonneg w hw (j + 2))) (fun j ↦ ?_)
    ((summable_innovationVar_div_sq hw hp).mul_left (K ^ 2))
  have hp_le : attachmentProb w (j + 2) ≤ K / (j + 2 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using hK (j + 2) (by omega)
  have hp_nn : 0 ≤ attachmentProb w (j + 2) := (attachmentProb_pos hw (by omega)).le
  have hv_nn : 0 ≤ innovationVar w hw (j + 2) := innovationVar_nonneg w hw (j + 2)
  calc
    (attachmentProb w (j + 2)) ^ 2 * innovationVar w hw (j + 2)
      ≤ (K / (j + 2 : ℝ)) ^ 2 * innovationVar w hw (j + 2) := by gcongr
    _ = K ^ 2 * (innovationVar w hw (j + 2) / ((j + 2 : ℝ) ^ 2)) := by rw [div_pow]; ring

/-! ### Martingale Helpers for Weighted Innovation Sums -/

private theorem memLp_sum_Icc_mul_innovation (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i)
    (c : ℕ → ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.Icc 2 n, c j * innovation w hw j ω) p (treeMeasure w hw) :=
  memLp_finsetSum (Finset.Icc 2 n) fun j _ ↦ (memLp_innovation w hw j p).const_mul (c j)

private theorem integral_sum_Icc_mul_innovation_sq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (c : ℕ → ℝ) (n : ℕ) :
    (∫ ω, (∑ j ∈ Finset.Icc 2 n, c j * innovation w hw j ω) ^ 2 ∂treeMeasure w hw) =
      ∑ j ∈ Finset.Icc 2 n, (c j) ^ 2 * innovationVar w hw j := by
  classical
  let μ := treeMeasure w hw
  have hgen : ∀ s : Finset ℕ,
      (∫ ω, (∑ j ∈ s, c j * innovation w hw j ω) ^ 2 ∂μ) =
        ∑ j ∈ s, (c j) ^ 2 * innovationVar w hw j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hpoint : ∀ ω : TreeSampleSpace,
          (∑ j ∈ insert a s, c j * innovation w hw j ω) ^ 2 =
            (c a) ^ 2 * (innovation w hw a ω) ^ 2 +
              ((∑ j ∈ s, c j * innovation w hw j ω) ^ 2 +
                ∑ j ∈ s, (2 * c a * c j) * (innovation w hw a ω * innovation w hw j ω)) := by
        intro ω; rw [Finset.sum_insert ha]
        have hcross : 2 * (c a * innovation w hw a ω) * (∑ j ∈ s, c j * innovation w hw j ω) =
            ∑ j ∈ s, (2 * c a * c j) * (innovation w hw a ω * innovation w hw j ω) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        calc
          (c a * innovation w hw a ω + ∑ j ∈ s, c j * innovation w hw j ω) ^ 2
            = (c a) ^ 2 * (innovation w hw a ω) ^ 2 +
                (∑ j ∈ s, c j * innovation w hw j ω) ^ 2 +
                2 * (c a * innovation w hw a ω) * (∑ j ∈ s, c j * innovation w hw j ω) := by ring
          _ = _ := by rw [hcross, add_assoc]
      have hint1 : Integrable (fun ω ↦ (c a) ^ 2 * (innovation w hw a ω) ^ 2) μ :=
        (memLp_innovation w hw a 2).integrable_sq.const_mul ((c a) ^ 2)
      have hint2 : Integrable (fun ω ↦ (∑ j ∈ s, c j * innovation w hw j ω) ^ 2) μ :=
        (memLp_finsetSum s fun j _ ↦ (memLp_innovation w hw j 2).const_mul (c j)).integrable_sq
      have hint_cross : ∀ j ∈ s, Integrable
          (fun ω ↦ (2 * c a * c j) * (innovation w hw a ω * innovation w hw j ω)) μ := fun j _ ↦
        ((memLp_innovation w hw a 2).integrable_mul
          (memLp_innovation w hw j 2)).const_mul (2 * c a * c j)
      have hint3 : Integrable
          (fun ω ↦ ∑ j ∈ s, (2 * c a * c j) * (innovation w hw a ω * innovation w hw j ω)) μ :=
        integrable_finsetSum s hint_cross
      have hint23 : Integrable (fun ω ↦ (∑ j ∈ s, c j * innovation w hw j ω) ^ 2 +
          ∑ j ∈ s, (2 * c a * c j) * (innovation w hw a ω * innovation w hw j ω)) μ :=
        hint2.add hint3
      have hcross_int : (∫ ω, (∑ j ∈ s, (2 * c a * c j) *
          (innovation w hw a ω * innovation w hw j ω)) ∂μ) = 0 := by
        rw [integral_finsetSum s hint_cross]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
        rw [integral_const_mul, integral_innovation_mul_eq_zero hw hne, mul_zero]
      simp_rw [hpoint]
      rw [integral_add hint1 hint23, integral_add hint2 hint3,
        integral_const_mul, hcross_int, add_zero, Finset.sum_insert ha, ← ih, innovationVar_def]
  exact hgen (Finset.Icc 2 n)

private theorem martingale_sum_Icc_mul_innovation (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i)
    (c : ℕ → ℝ) :
    Martingale (fun n ω ↦ ∑ j ∈ Finset.Icc 2 n, c j * innovation w hw j ω)
      treeFiltration (treeMeasure w hw) := by
  let S : ℕ → TreeSampleSpace → ℝ := fun n ω ↦ ∑ j ∈ Finset.Icc 2 n, c j * innovation w hw j ω
  have hadp : StronglyAdapted treeFiltration S := fun n ↦ by
    rw [show S n = ∑ j ∈ Finset.Icc 2 n, fun ω ↦ c j * innovation w hw j ω by ext ω; simp [S]]
    exact Finset.stronglyMeasurable_sum (Finset.Icc 2 n) fun j hj ↦
      ((stronglyMeasurable_innovation w hw j).mono
        (treeFiltration.mono (Finset.mem_Icc.mp hj).2)).const_mul (c j)
  refine martingale_of_condExp_sub_eq_zero_nat hadp
    (fun n ↦ (memLp_sum_Icc_mul_innovation w hw c n 1).integrable le_rfl) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show S 1 - S 0 = 0 by ext ω; simp [S], condExp_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hdiff : S (n + 1) - S n = c (n + 1) • innovation w hw (n + 1) := by
      ext ω; simp only [S, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), add_sub_cancel_left]
    rw [hdiff]
    filter_upwards [condExp_smul (c (n + 1)) (innovation w hw (n + 1)) (treeFiltration n)]
      with ω hω
    rw [hω, Pi.smul_apply, condExp_innovation_eq_zero hw hn1]; simp

private theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    ← one_div, ← Real.sqrt_eq_rpow]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])

/-! ### Path-Length Limit Theorem for Deterministic Weights -/

/-- Almost-sure and $L^2$ martingale limit $Z$ of `weightedDepthMartingale w hw` with respect to
`treeFiltration` and `treeMeasure w hw`. -/
noncomputable def limitRandomVar (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) : TreeSampleSpace → ℝ :=
  treeFiltration.limitProcess (weightedDepthMartingale w hw) (treeMeasure w hw)

/-- Unfolding identity for `limitRandomVar`. -/
theorem limitRandomVar_def (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    limitRandomVar w hw =
      treeFiltration.limitProcess (weightedDepthMartingale w hw) (treeMeasure w hw) := by rfl

/-- Asymptotic variance coefficient $\sigma^2 = \sum_{j=2}^\infty p_j^2 v_j$ of the rescaled total
path length. -/
noncomputable def asymptoticVarCoeff (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) : ℝ :=
  ∑' j : ℕ, (attachmentProb w (j + 2)) ^ 2 * innovationVar w hw (j + 2)

/-- Unfolding identity for `asymptoticVarCoeff`. -/
theorem asymptoticVarCoeff_def (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    asymptoticVarCoeff w hw =
      ∑' j : ℕ, (attachmentProb w (j + 2)) ^ 2 * innovationVar w hw (j + 2) := by rfl

/-- `asymptoticVarCoeff` is always nonnegative. -/
theorem asymptoticVarCoeff_nonneg (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    0 ≤ asymptoticVarCoeff w hw :=
  tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (innovationVar_nonneg w hw (j + 2))

private theorem eLpNorm_weightedDepthMartingale_le {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) (n : ℕ) :
    eLpNorm (weightedDepthMartingale w hw n) 2 (treeMeasure w hw) ≤
      (Real.toNNReal (Real.sqrt (asymptoticVarCoeff w hw)) : ℝ≥0∞) := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_weightedDepthMartingale w hw n 2),
    integral_weightedDepthMartingale_sq, sum_Icc_two_eq_sum_range]
  change _ ≤ ENNReal.ofReal (Real.sqrt (asymptoticVarCoeff w hw))
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rw [asymptoticVarCoeff_def]
  exact (summable_attachmentProb_sq_mul_innovationVar hw hp).sum_le_tsum (Finset.range (n - 1))
    fun k _ ↦ mul_nonneg (sq_nonneg _) (innovationVar_nonneg w hw (k + 2))

/-- Under $p_n = O(n^{-1})$, the limit random variable $Z$ belongs to $L^2$. -/
theorem memLp_limitRandomVar {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    MeasureTheory.MemLp (limitRandomVar w hw) 2 (treeMeasure w hw) :=
  (martingale_weightedDepthMartingale w hw).memLp_limitProcess_of_eLpNorm_bdd
    (eLpNorm_weightedDepthMartingale_le hw hp)

/-- Under $p_n = O(n^{-1})$, `weightedDepthMartingale w hw n` converges almost surely to
`limitRandomVar w hw`. -/
theorem ae_tendsto_weightedDepthMartingale' {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ∀ᵐ ω ∂treeMeasure w hw, Filter.Tendsto (fun n : ℕ ↦ weightedDepthMartingale w hw n ω)
      Filter.atTop (nhds (limitRandomVar w hw ω)) :=
  (martingale_weightedDepthMartingale w hw).ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two
    (eLpNorm_weightedDepthMartingale_le hw hp)

/-- Under $p_n = O(n^{-1})$, the innovation series $\sum_{j=2}^n p_j \xi_j$ converges almost surely
to `limitRandomVar w hw`. -/
theorem ae_tendsto_weightedDepthMartingale {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ∀ᵐ ω ∂treeMeasure w hw,
      Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 2 n, attachmentProb w j * innovation w hw j ω)
        Filter.atTop (nhds (limitRandomVar w hw ω)) := by
  refine (ae_tendsto_weightedDepthMartingale' hw hp).mono fun ω hω ↦ hω.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact weightedDepthMartingale_eq_sum hw hn ω

/-- Under $p_n = O(n^{-1})$, `weightedDepthMartingale w hw n` converges in $L^2$ to
`limitRandomVar w hw`. -/
theorem tendsto_eLpNorm_weightedDepthMartingale {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.eLpNorm
      (weightedDepthMartingale w hw n - limitRandomVar w hw) 2 (treeMeasure w hw))
      Filter.atTop (nhds 0) :=
  (martingale_weightedDepthMartingale w hw).tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd
    (by norm_num) (by norm_num) (eLpNorm_weightedDepthMartingale_le hw hp)

private theorem centeredPathLength_div_eq_add_remainder {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    {n : ℕ} (hn : 1 ≤ n) (ω : TreeSampleSpace) :
    (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂treeMeasure w hw) / (n : ℝ) =
      weightedDepthMartingale w hw n ω + (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 2 n,
        (1 - (j : ℝ) * attachmentProb w j) * innovation w hw j ω := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [totalPathLength_sub_integral_eq_sum hw hn ω, weightedDepthMartingale_eq_sum hw hn ω,
    Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub (Finset.mem_Icc.mp hj).2]; field_simp [hn0]; ring

private theorem sq_one_sub_mul_attachmentProb_le {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    {K : ℝ} (hK_pos : 0 < K) (hK : ∀ j : ℕ, 1 ≤ j → attachmentProb w j ≤ K / (j : ℝ))
    {j : ℕ} (hj : 1 ≤ j) : (1 - (j : ℝ) * attachmentProb w j) ^ 2 ≤ (1 + K) ^ 2 := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hp_nn : 0 ≤ (j : ℝ) * attachmentProb w j :=
    mul_nonneg hj_pos.le (attachmentProb_pos hw hj).le
  have hp_ub : (j : ℝ) * attachmentProb w j ≤ K := by
    have h1 := mul_le_mul_of_nonneg_left (hK j hj) hj_pos.le
    rwa [mul_div_cancel₀ K hj_pos.ne'] at h1
  rw [sq_le_sq, abs_of_pos (by linarith : 0 < 1 + K)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem ae_tendsto_remainder_zero {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ∀ᵐ ω ∂treeMeasure w hw, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 2 n,
      (1 - (j : ℝ) * attachmentProb w j) * innovation w hw j ω) Filter.atTop (nhds 0) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_attachmentProb_le_div hw hp
  let a : ℕ → ℝ := fun j ↦ 1 - (j : ℝ) * attachmentProb w j
  let c : ℕ → ℝ := fun j ↦ a j / (j : ℝ)
  let N : ℕ → TreeSampleSpace → ℝ := fun n ω ↦ ∑ j ∈ Finset.Icc 2 n, c j * innovation w hw j ω
  have hsum_c : Summable (fun k : ℕ ↦ (c (k + 2)) ^ 2 * innovationVar w hw (k + 2)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (innovationVar_nonneg w hw (k + 2))) (fun k ↦ ?_)
      ((summable_innovationVar_div_sq hw hp).mul_left ((1 + K) ^ 2))
    have hcast : ((k + 2 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; rfl
    calc
      (c (k + 2)) ^ 2 * innovationVar w hw (k + 2)
        = (a (k + 2)) ^ 2 * (innovationVar w hw (k + 2) / ((k + 2 : ℝ) ^ 2)) := by
          dsimp [c]; rw [hcast, div_pow]; ring
      _ ≤ (1 + K) ^ 2 * (innovationVar w hw (k + 2) / ((k + 2 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (sq_one_sub_mul_attachmentProb_le hw hK_pos hK (by omega))
            (div_nonneg (innovationVar_nonneg w hw (k + 2)) (sq_nonneg _))
  let B : ℝ := ∑' k : ℕ, (c (k + 2)) ^ 2 * innovationVar w hw (k + 2)
  have hN_bdd : ∀ n : ℕ, eLpNorm (N n) 2 (treeMeasure w hw) ≤
      (Real.toNNReal (Real.sqrt B) : ℝ≥0∞) := fun n ↦ by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_sum_Icc_mul_innovation w hw c n 2),
      integral_sum_Icc_mul_innovation_sq hw c n, sum_Icc_two_eq_sum_range]
    change _ ≤ ENNReal.ofReal (Real.sqrt B)
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (hsum_c.sum_le_tsum (Finset.range (n - 1)) fun k _ ↦
        mul_nonneg (sq_nonneg _) (innovationVar_nonneg w hw (k + 2))))
  have hN_ae := (martingale_sum_Icc_mul_innovation w hw c).ae_tendsto_limitProcess_of_eLpNorm_bdd
    one_le_two hN_bdd
  refine hN_ae.mono fun ω hω ↦ ?_
  let x : ℕ → ℝ := fun k ↦ if 2 ≤ k then a k * innovation w hw k ω else 0
  have hx_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, x k =
      ∑ j ∈ Finset.Icc 2 n, a j * innovation w hw j ω := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), show x 1 = 0 by simp [x], zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [x, (Finset.mem_Icc.mp hj).1]
  have hx_div : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, x k / (k : ℝ) = N n ω := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [N]
    · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), show x 1 / ((1 : ℕ) : ℝ) = 0 by simp [x], zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [x, ite_eq_left_iff.mpr fun h : ¬ 2 ≤ j ↦ (h (Finset.mem_Icc.mp hj).1).elim, c]
      ring
  exact (Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div
    (b := fun k : ℕ ↦ (k : ℝ)) (by norm_num : (0 : ℝ) < (1 : ℕ))
    (Nat.mono_cast.monotoneOn _) tendsto_natCast_atTop_atTop
    (hω.congr fun n ↦ (hx_div n).symm)).congr fun n ↦ by rw [hx_sum]

private theorem tendsto_eLpNorm_remainder_zero {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 2 n,
      (1 - (j : ℝ) * attachmentProb w j) * innovation w hw j ω) 2 (treeMeasure w hw))
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_attachmentProb_le_div hw hp
  obtain ⟨C, hC_pos, hC⟩ := exists_innovationVar_le_mul_log hw hp
  let a : ℕ → ℝ := fun j ↦ 1 - (j : ℝ) * attachmentProb w j
  let R : ℕ → TreeSampleSpace → ℝ :=
    fun n ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 2 n, a j * innovation w hw j ω
  have hR_mem : ∀ n : ℕ, MemLp (R n) 2 (treeMeasure w hw) :=
    fun n ↦ (memLp_sum_Icc_mul_innovation w hw a n 2).const_mul (n : ℝ)⁻¹
  have hR_sq_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ ∫ ω, (R n ω) ^ 2 ∂treeMeasure w hw) Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun n : ℕ ↦ (1 + K) ^ 2 * C * (Real.log n / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_log_div_atTop_nhds_zero.const_mul ((1 + K) ^ 2 * C)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hub
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hR_eq : (fun ω ↦ (R n ω) ^ 2) =
        fun ω ↦ ((n : ℝ)⁻¹) ^ 2 * (∑ j ∈ Finset.Icc 2 n, a j * innovation w hw j ω) ^ 2 := by
      ext ω; dsimp [R]; ring
    rw [hR_eq, integral_const_mul, integral_sum_Icc_mul_innovation_sq hw a n]
    have hsum_le : ∑ j ∈ Finset.Icc 2 n, (a j) ^ 2 * innovationVar w hw j ≤
        (n : ℝ) * ((1 + K) ^ 2 * (C * Real.log n)) := by
      calc
        ∑ j ∈ Finset.Icc 2 n, (a j) ^ 2 * innovationVar w hw j
          ≤ ∑ _j ∈ Finset.Icc 2 n, (1 + K) ^ 2 * (C * Real.log n) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
            refine mul_le_mul (sq_one_sub_mul_attachmentProb_le hw hK_pos hK (by omega)) ?_
              (innovationVar_nonneg w hw j) (by positivity)
            exact (hC j hj2).trans (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast hjn))
              hC_pos.le)
        _ = ((Finset.Icc 2 n).card : ℝ) * ((1 + K) ^ 2 * (C * Real.log n)) := by simp
        _ ≤ (n : ℝ) * ((1 + K) ^ 2 * (C * Real.log n)) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _)
              (mul_nonneg hC_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))))
            rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - 2 ≤ n by omega)
    calc
      ((n : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.Icc 2 n, (a j) ^ 2 * innovationVar w hw j
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((1 + K) ^ 2 * (C * Real.log n))) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (1 + K) ^ 2 * C * (Real.log n / (n : ℝ)) := by field_simp [hn_pos.ne']
  have hcont : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (∫ ω, (R n ω) ^ 2 ∂treeMeasure w hw)))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt 0) by simp]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hR_sq_tendsto)
  exact hcont.congr fun n ↦ (eLpNorm_two_eq_ofReal_sqrt_integral_sq (hR_mem n)).symm

/-- Under $p_n = O(n^{-1})$, the centered and linearly rescaled total path length
$(T_n - \mathbb{E}[T_n]) / n$ converges almost surely to `limitRandomVar w hw`. -/
theorem ae_tendsto_centeredPathLength_div {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ∀ᵐ ω ∂treeMeasure w hw, Filter.Tendsto
      (fun n : ℕ ↦ (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂treeMeasure w hw) / (n : ℝ))
      Filter.atTop (nhds (limitRandomVar w hw ω)) := by
  filter_upwards [ae_tendsto_weightedDepthMartingale' hw hp, ae_tendsto_remainder_zero hw hp]
    with ω hM hR
  have hsum := hM.add hR; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (centeredPathLength_div_eq_add_remainder hw hn ω).symm

/-- Under $p_n = O(n^{-1})$, the centered and linearly rescaled total path length
$(T_n - \mathbb{E}[T_n]) / n$ converges in $L^2$ to `limitRandomVar w hw`. -/
theorem tendsto_eLpNorm_centeredPathLength_div {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.eLpNorm
      ((fun ω ↦ (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂treeMeasure w hw) / (n : ℝ)) -
        limitRandomVar w hw) 2 (treeMeasure w hw)) Filter.atTop (nhds 0) := by
  let μ := treeMeasure w hw
  let R : ℕ → TreeSampleSpace → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 2 n,
    (1 - (j : ℝ) * attachmentProb w j) * innovation w hw j ω
  have hsum : Filter.Tendsto (fun n : ℕ ↦
      eLpNorm (weightedDepthMartingale w hw n - limitRandomVar w hw) 2 μ + eLpNorm (R n) 2 μ)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using
      (tendsto_eLpNorm_weightedDepthMartingale hw hp).add (tendsto_eLpNorm_remainder_zero hw hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hdecomp :
      ((fun ω ↦ (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂μ) / (n : ℝ)) -
          limitRandomVar w hw) =
        (weightedDepthMartingale w hw n - limitRandomVar w hw) + R n := by
    ext ω; dsimp [R]; rw [centeredPathLength_div_eq_add_remainder hw hn ω]; ring
  rw [hdecomp]; exact eLpNorm_add_le one_le_two

/-- Under $p_n = O(n^{-1})$, the limit random variable $Z$ is centered: $\mathbb{E}[Z] = 0$. -/
theorem integral_limitRandomVar_eq_zero {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    (∫ ω, limitRandomVar w hw ω ∂treeMeasure w hw) = 0 := by
  have hae := (martingale_weightedDepthMartingale w hw).ae_eq_condExp_limitProcess_of_eLpNorm_bdd
    (p := 2) (by norm_num) (by norm_num) (eLpNorm_weightedDepthMartingale_le hw hp) 0
  rw [limitRandomVar_def, ← integral_condExp (treeFiltration.le 0), ← integral_congr_ae hae]
  simp

/-- Under $p_n = O(n^{-1})$, the second moment $\mathbb{E}[Z^2]$ equals the series
`asymptoticVarCoeff w hw`. -/
theorem integral_limitRandomVar_sq_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    (∫ ω, (limitRandomVar w hw ω) ^ 2 ∂treeMeasure w hw) = asymptoticVarCoeff w hw := by
  let μ := treeMeasure w hw
  have hL2 := MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    (memLp_limitRandomVar hw hp) (fun n ↦ memLp_weightedDepthMartingale w hw n 2)
    (tendsto_eLpNorm_weightedDepthMartingale hw hp)
  have hnorm_sq : ∀ f : TreeSampleSpace → ℝ,
      (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ∫ ω, (f ω) ^ 2 ∂μ :=
    fun f ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hL2' : Filter.Tendsto (fun n : ℕ ↦ ∫ ω, (weightedDepthMartingale w hw n ω) ^ 2 ∂μ)
      Filter.atTop (nhds (∫ ω, (limitRandomVar w hw ω) ^ 2 ∂μ)) := by
    rw [← hnorm_sq (limitRandomVar w hw)]
    exact hL2.congr fun n ↦ hnorm_sq (weightedDepthMartingale w hw n)
  have hseries : Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, (weightedDepthMartingale w hw n ω) ^ 2 ∂μ) Filter.atTop
      (nhds (asymptoticVarCoeff w hw)) := by
    have hshift : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    refine ((summable_attachmentProb_sq_mul_innovationVar hw hp).hasSum.tendsto_sum_nat.comp
      hshift).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, μ]
    rw [integral_weightedDepthMartingale_sq, sum_Icc_two_eq_sum_range]
  exact tendsto_nhds_unique hL2' hseries

/-- Under $p_n = O(n^{-1})$, $\mathrm{Var}(Z) = \sigma^2$. -/
theorem variance_limitRandomVar_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ProbabilityTheory.variance (limitRandomVar w hw) (treeMeasure w hw) =
      asymptoticVarCoeff w hw := by
  rw [variance_of_integral_eq_zero (memLp_limitRandomVar hw hp).aemeasurable
    (integral_limitRandomVar_eq_zero hw hp), integral_limitRandomVar_sq_eq hw hp]

/-- Under $p_n = O(n^{-1})$ and positive weights, $\sigma^2 > 0$. -/
theorem asymptoticVarCoeff_pos {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    0 < asymptoticVarCoeff w hw := by
  have hv3 : innovationVar w hw 3 = attachmentProb w 2 * (1 - attachmentProb w 2) := by
    simpa [innovationVar_two] using innovationVar_succ hw (le_rfl : 2 ≤ 2)
  have hv3_pos : 0 < innovationVar w hw 3 := by
    rw [hv3]
    exact mul_pos (attachmentProb_pos hw (by omega)) (sub_pos.mpr (attachmentProb_lt_one hw le_rfl))
  have hp3_pos : 0 < (attachmentProb w 3) ^ 2 := sq_pos_of_pos (attachmentProb_pos hw (by omega))
  have hle := (summable_attachmentProb_sq_mul_innovationVar hw hp).le_tsum 1
    fun k _ ↦ mul_nonneg (sq_nonneg _) (innovationVar_nonneg w hw (k + 2))
  rw [asymptoticVarCoeff_def]
  exact lt_of_lt_of_le (mul_pos hp3_pos hv3_pos) hle

/-- Under $p_n = O(n^{-1})$ and positive weights, the limit random variable $Z$ is genuinely
nondegenerate (not almost surely equal to any real constant). -/
theorem not_ae_eq_const_limitRandomVar {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    ¬ ∃ c : ℝ, limitRandomVar w hw =ᵐ[treeMeasure w hw] Function.const TreeSampleSpace c := by
  rintro ⟨c, hc⟩
  have hvar0 : ProbabilityTheory.variance (limitRandomVar w hw) (treeMeasure w hw) = 0 := by
    rw [variance_congr hc,
      show Function.const TreeSampleSpace c = fun ω ↦ (0 : TreeSampleSpace → ℝ) ω + c from
        funext fun _ ↦ (zero_add c).symm,
      variance_add_const aestronglyMeasurable_zero c, variance_zero]
  have hpos := asymptoticVarCoeff_pos hw hp
  rw [← variance_limitRandomVar_eq hw hp, hvar0] at hpos
  exact lt_irrefl 0 hpos

/-- Under $p_n = O(n^{-1})$, $\mathrm{Var}(T_n) / n^2 \to \sigma^2$ as $n \to \infty$. -/
theorem tendsto_variance_totalPathLength_div_sq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ProbabilityTheory.variance (totalPathLength n) (treeMeasure w hw) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (asymptoticVarCoeff w hw)) := by
  let μ := treeMeasure w hw
  let g : ℕ → TreeSampleSpace → ℝ :=
    fun n ω ↦ (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂μ) / (n : ℝ)
  have hg_mem : ∀ n : ℕ, MemLp (g n) 2 μ := fun n ↦ by
    have heq : g n = fun ω ↦ (n : ℝ)⁻¹ * (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂μ) := by
      ext ω; dsimp [g]; ring
    rw [heq]
    exact ((memLp_totalPathLength w hw n 2).sub (memLp_const _)).const_mul (n : ℝ)⁻¹
  have hvar_tendsto := ProbabilityTheory.tendsto_variance_of_tendsto_eLpNorm_sub
    (memLp_limitRandomVar hw hp) hg_mem (tendsto_eLpNorm_centeredPathLength_div hw hp)
  rw [variance_limitRandomVar_eq hw hp] at hvar_tendsto
  refine hvar_tendsto.congr fun n ↦ ?_
  have hg_eq : g n =
      fun ω ↦ (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂μ) * (n : ℝ)⁻¹ := by
    ext ω; simp [g, div_eq_mul_inv]
  rw [hg_eq, variance_mul_const,
    variance_sub_const (measurable_totalPathLength n).aestronglyMeasurable, inv_pow,
    div_eq_mul_inv]

/-- Under $p_n = O(n^{-1})$, $\mathrm{Var}(T_n) \sim \sigma^2 n^2$ as $n \to \infty$. -/
theorem variance_totalPathLength_isEquivalent {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    (hp : (fun n : ℕ ↦ attachmentProb w n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    (fun n : ℕ ↦ ProbabilityTheory.variance (totalPathLength n) (treeMeasure w hw)) ~[Filter.atTop]
      (fun n : ℕ ↦ asymptoticVarCoeff w hw * (n : ℝ) ^ 2) := by
  have hσ : 0 < asymptoticVarCoeff w hw := asymptoticVarCoeff_pos hw hp
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := (tendsto_variance_totalPathLength_div_sq hw hp).div_const (asymptoticVarCoeff w hw)
    rw [div_self hσ.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    simp only [Pi.div_apply]; field_simp [hσ.ne', hn0]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hσ.ne' (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))

/-! ### Power-Weight Path-Length Limit Corollary -/

/-- Almost-sure and $L^2$ martingale limit random variable $Z_\alpha$ for power weights
$w_j = j^\alpha$. -/
noncomputable def powerLimitRandomVar (α : ℝ) : TreeSampleSpace → ℝ :=
  limitRandomVar (powerWeight α) (powerWeight_pos α)

/-- Unfolding identity for `powerLimitRandomVar`. -/
theorem powerLimitRandomVar_def (α : ℝ) :
    powerLimitRandomVar α = limitRandomVar (powerWeight α) (powerWeight_pos α) := by rfl

/-- Asymptotic variance coefficient $\sigma_\alpha^2 = \sum_{j=2}^\infty p_j^2 v_j$ for power
weights $w_j = j^\alpha$. -/
noncomputable def powerAsymptoticVarCoeff (α : ℝ) : ℝ :=
  asymptoticVarCoeff (powerWeight α) (powerWeight_pos α)

/-- Unfolding identity for `powerAsymptoticVarCoeff`. -/
theorem powerAsymptoticVarCoeff_def (α : ℝ) :
    powerAsymptoticVarCoeff α = asymptoticVarCoeff (powerWeight α) (powerWeight_pos α) := by rfl

/-- Explicit series representation of `powerAsymptoticVarCoeff`. -/
theorem powerAsymptoticVarCoeff_eq_tsum (α : ℝ) :
    powerAsymptoticVarCoeff α =
      ∑' j : ℕ, (powerAttachmentProb α (j + 2)) ^ 2 *
        innovationVar (powerWeight α) (powerWeight_pos α) (j + 2) := by
  simp only [powerAsymptoticVarCoeff_def, asymptoticVarCoeff_def, powerAttachmentProb_def]

/-- For every real exponent $\alpha \in \mathbb{R}$, the power-weight Bernoulli parameters satisfy
$p_n = O(n^{-1})$. -/
theorem powerAttachmentProb_isBigO_inv (α : ℝ) :
    (fun n : ℕ ↦ powerAttachmentProb α n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  rcases lt_trichotomy α (-1) with hlt | rfl | hgt
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by rw [powerAttachmentProb_def]; exact
      (attachmentProb_pos (powerWeight_pos α) hn).le),
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), one_mul]
    have hW1 : 1 ≤ cumulativeWeight (powerWeight α) n := by
      have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      simpa [cumulativeWeight_def, powerWeight_def] using
        Finset.single_le_sum (fun i hi ↦ (powerWeight_pos α i (Finset.mem_Icc.mp hi).1).le) hmem
    rw [powerAttachmentProb_def, attachmentProb_def, powerWeight_def]
    exact (div_le_self (Real.rpow_nonneg hn_pos.le α) hW1).trans
      ((Real.rpow_le_rpow_of_exponent_le hn1 hlt.le).trans_eq (Real.rpow_neg_one (n : ℝ)))
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hH1 : (1 : ℝ) ≤ (harmonic n : ℝ) := by
      have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      have hq : (1 : ℚ) ≤ harmonic n := by
        rw [harmonic_eq_sum_Icc]
        simpa using Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℚ)⁻¹)
          (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg i)) hmem
      exact_mod_cast hq
    rw [Real.norm_of_nonneg (by rw [powerAttachmentProb_def]; exact
      (attachmentProb_pos (powerWeight_pos (-1)) hn).le),
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), one_mul, powerAttachmentProb_neg_one hn,
      ← one_div]
    exact one_div_le_one_div_of_le hn_pos (le_mul_of_one_le_right hn_pos.le hH1)
  · obtain ⟨δ, hδ, hbig⟩ := exists_powerAttachmentProb_sub_isBigO hgt
    have hrem : (fun n : ℕ ↦ (n : ℝ) ^ (-1 - δ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), one_mul, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hmain : (fun n : ℕ ↦ (α + 1) / (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound |α + 1| ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
      rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    simpa only [sub_add_cancel] using (hbig.trans hrem).add hmain

private theorem attachmentProb_powerWeight_isBigO_inv (α : ℝ) :
    (fun n : ℕ ↦ attachmentProb (powerWeight α) n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  simpa only [powerAttachmentProb_def] using powerAttachmentProb_isBigO_inv α

/-- For every $\alpha \in \mathbb{R}$, `powerLimitRandomVar α` belongs to $L^2$. -/
theorem memLp_powerLimitRandomVar (α : ℝ) :
    MeasureTheory.MemLp (powerLimitRandomVar α) 2 (powerTreeMeasure α) := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact memLp_limitRandomVar (powerWeight_pos α) (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, `weightedDepthMartingale` for power weights converges almost
surely to `powerLimitRandomVar α`. -/
theorem ae_tendsto_powerWeightedDepthMartingale' (α : ℝ) :
    ∀ᵐ ω ∂powerTreeMeasure α, Filter.Tendsto
      (fun n : ℕ ↦ weightedDepthMartingale (powerWeight α) (powerWeight_pos α) n ω)
      Filter.atTop (nhds (powerLimitRandomVar α ω)) := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact ae_tendsto_weightedDepthMartingale' (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, the power-weight martingale series $\sum_{j=2}^n p_j \xi_j$
converges almost surely to `powerLimitRandomVar α`. -/
theorem ae_tendsto_powerWeightedDepthMartingale (α : ℝ) :
    ∀ᵐ ω ∂powerTreeMeasure α, Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 2 n,
      powerAttachmentProb α j * innovation (powerWeight α) (powerWeight_pos α) j ω)
      Filter.atTop (nhds (powerLimitRandomVar α ω)) := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  simpa only [powerAttachmentProb_def] using
    ae_tendsto_weightedDepthMartingale (powerWeight_pos α) (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, `weightedDepthMartingale` for power weights converges in
$L^2$ to `powerLimitRandomVar α`. -/
theorem tendsto_eLpNorm_powerWeightedDepthMartingale (α : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.eLpNorm
      (weightedDepthMartingale (powerWeight α) (powerWeight_pos α) n - powerLimitRandomVar α)
      2 (powerTreeMeasure α)) Filter.atTop (nhds 0) := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact tendsto_eLpNorm_weightedDepthMartingale (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $(T_n - \mathbb{E}[T_n]) / n$ under `powerTreeMeasure α`
converges almost surely to `powerLimitRandomVar α`. -/
theorem ae_tendsto_powerCenteredPathLength_div (α : ℝ) :
    ∀ᵐ ω ∂powerTreeMeasure α, Filter.Tendsto (fun n : ℕ ↦
      (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂powerTreeMeasure α) / (n : ℝ))
      Filter.atTop (nhds (powerLimitRandomVar α ω)) := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact ae_tendsto_centeredPathLength_div (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $(T_n - \mathbb{E}[T_n]) / n$ under `powerTreeMeasure α`
converges in $L^2$ to `powerLimitRandomVar α`. -/
theorem tendsto_eLpNorm_powerCenteredPathLength_div (α : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.eLpNorm ((fun ω ↦
      (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂powerTreeMeasure α) / (n : ℝ)) -
      powerLimitRandomVar α) 2 (powerTreeMeasure α)) Filter.atTop (nhds 0) := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact tendsto_eLpNorm_centeredPathLength_div (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $\mathbb{E}[Z_\alpha] = 0$. -/
theorem integral_powerLimitRandomVar_eq_zero (α : ℝ) :
    (∫ ω, powerLimitRandomVar α ω ∂powerTreeMeasure α) = 0 := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact integral_limitRandomVar_eq_zero (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $\mathbb{E}[Z_\alpha^2] = \sigma_\alpha^2$. -/
theorem integral_powerLimitRandomVar_sq_eq (α : ℝ) :
    (∫ ω, (powerLimitRandomVar α ω) ^ 2 ∂powerTreeMeasure α) = powerAsymptoticVarCoeff α := by
  rw [powerLimitRandomVar_def, powerAsymptoticVarCoeff_def, powerTreeMeasure_def]
  exact integral_limitRandomVar_sq_eq (powerWeight_pos α) (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $\mathrm{Var}(Z_\alpha) = \sigma_\alpha^2$. -/
theorem variance_powerLimitRandomVar_eq (α : ℝ) :
    ProbabilityTheory.variance (powerLimitRandomVar α) (powerTreeMeasure α) =
      powerAsymptoticVarCoeff α := by
  rw [powerLimitRandomVar_def, powerAsymptoticVarCoeff_def, powerTreeMeasure_def]
  exact variance_limitRandomVar_eq (powerWeight_pos α) (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $\sigma_\alpha^2 > 0$. -/
theorem powerAsymptoticVarCoeff_pos (α : ℝ) : 0 < powerAsymptoticVarCoeff α := by
  rw [powerAsymptoticVarCoeff_def]
  exact asymptoticVarCoeff_pos (powerWeight_pos α) (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, the power-weight limit $Z_\alpha$ is nondegenerate. -/
theorem not_ae_eq_const_powerLimitRandomVar (α : ℝ) :
    ¬ ∃ c : ℝ, powerLimitRandomVar α =ᵐ[powerTreeMeasure α] Function.const TreeSampleSpace c := by
  rw [powerLimitRandomVar_def, powerTreeMeasure_def]
  exact not_ae_eq_const_limitRandomVar (powerWeight_pos α) (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $\mathrm{Var}(T_n) / n^2 \to \sigma_\alpha^2$ under
`powerTreeMeasure α`. -/
theorem tendsto_variance_powerTotalPathLength_div_sq (α : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure α) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (powerAsymptoticVarCoeff α)) := by
  rw [powerAsymptoticVarCoeff_def, powerTreeMeasure_def]
  exact tendsto_variance_totalPathLength_div_sq (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-- For every $\alpha \in \mathbb{R}$, $\mathrm{Var}(T_n) \sim \sigma_\alpha^2 n^2$ under
`powerTreeMeasure α`. -/
theorem variance_powerTotalPathLength_isEquivalent (α : ℝ) :
    (fun n : ℕ ↦ ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure α))
      ~[Filter.atTop] (fun n : ℕ ↦ powerAsymptoticVarCoeff α * (n : ℝ) ^ 2) := by
  rw [powerAsymptoticVarCoeff_def, powerTreeMeasure_def]
  exact variance_totalPathLength_isEquivalent (powerWeight_pos α)
    (attachmentProb_powerWeight_isBigO_inv α)

/-! ### Irregular Oscillating Cumulative Weights Benchmark -/

/-- Bounded oscillating deterministic attachment weight $w_n = 1 + \frac{1}{2} \sin(\log n)$ whose
cumulative sums have no regular power-law asymptotic. -/
noncomputable def oscillatingWeight (n : ℕ) : ℝ := 1 + (1 / 2 : ℝ) * Real.sin (Real.log n)

/-- Unfolding identity for `oscillatingWeight`. -/
theorem oscillatingWeight_def (n : ℕ) :
    oscillatingWeight n = 1 + (1 / 2 : ℝ) * Real.sin (Real.log n) := by rfl

/-- Uniform two-sided bounds $\frac{1}{2} \le w_n \le \frac{3}{2}$ for `oscillatingWeight`. -/
theorem oscillatingWeight_bounds (n : ℕ) :
    1 / 2 ≤ oscillatingWeight n ∧ oscillatingWeight n ≤ 3 / 2 := by
  rw [oscillatingWeight_def]
  exact ⟨by linarith [Real.neg_one_le_sin (Real.log n)], by linarith [Real.sin_le_one (Real.log n)]⟩

/-- `oscillatingWeight` is strictly positive for all $i \ge 1$. -/
theorem oscillatingWeight_pos : ∀ i, 1 ≤ i → 0 < oscillatingWeight i :=
  fun i _ ↦ lt_of_lt_of_le (by norm_num) (oscillatingWeight_bounds i).1

/-- For $n \ge 1$, the cumulative oscillating weight satisfies $n / 2 \le W_n \le 3 n / 2$. -/
theorem cumulativeWeight_oscillatingWeight_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 2 ≤ cumulativeWeight oscillatingWeight n ∧
      cumulativeWeight oscillatingWeight n ≤ 3 * (n : ℝ) / 2 := by
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  refine ⟨?_, ?_⟩
  · calc
      (n : ℝ) / 2 = ∑ _i ∈ Finset.Icc 1 n, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv, one_div]
      _ ≤ cumulativeWeight oscillatingWeight n := by
        rw [cumulativeWeight_def]; exact Finset.sum_le_sum fun i _ ↦ (oscillatingWeight_bounds i).1
  · calc
      cumulativeWeight oscillatingWeight n ≤ ∑ _i ∈ Finset.Icc 1 n, (3 / 2 : ℝ) := by
        rw [cumulativeWeight_def]; exact Finset.sum_le_sum fun i _ ↦ (oscillatingWeight_bounds i).2
      _ = 3 * (n : ℝ) / 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring

/-- For $n \ge 1$, `attachmentProb oscillatingWeight n ≤ 3 / n`. -/
theorem attachmentProb_oscillatingWeight_le {n : ℕ} (hn : 1 ≤ n) :
    attachmentProb oscillatingWeight n ≤ 3 / (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hW := (cumulativeWeight_oscillatingWeight_bounds hn).1
  have hw := (oscillatingWeight_bounds n).2
  rw [attachmentProb_def]
  calc
    oscillatingWeight n / cumulativeWeight oscillatingWeight n
      ≤ (3 / 2 : ℝ) / ((n : ℝ) / 2) := by gcongr
    _ = 3 / (n : ℝ) := by field_simp [hn_pos.ne']

/-- `oscillatingWeight` satisfies the attachment-probability bound $p_n = O(n^{-1})$, so the
general martingale limit theorem applies directly to `oscillatingWeight`. -/
theorem attachmentProb_oscillatingWeight_isBigO_inv :
    (fun n : ℕ ↦ attachmentProb oscillatingWeight n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (attachmentProb_pos oscillatingWeight_pos hn).le,
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), ← div_eq_mul_inv]
  exact attachmentProb_oscillatingWeight_le hn

private noncomputable def sinLogPrimitive (x : ℝ) : ℝ :=
  (x / 2) * (Real.sin (Real.log x) - Real.cos (Real.log x))

private theorem hasDerivAt_sinLogPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt sinLogPrimitive (Real.sin (Real.log x)) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  refine (((hasDerivAt_id x).div_const 2).mul (hlog.sin.sub hlog.cos)).congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  dsimp only [Pi.sub_apply, id_eq]; field_simp [hx0]; ring

private theorem abs_sinLogPrimitive_step_sub_le {k : ℕ} (hk : 1 ≤ k) :
    |sinLogPrimitive ((k + 1 : ℕ) : ℝ) - sinLogPrimitive (k : ℝ) - Real.sin (Real.log k)| ≤
      1 / (k : ℝ) := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  let h : ℝ → ℝ := fun x ↦ sinLogPrimitive x - x * Real.sin (Real.log k)
  have hh_deriv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivWithinAt h (Real.sin (Real.log x) - Real.sin (Real.log k))
        (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) x := fun x hx ↦
    (((hasDerivAt_sinLogPrimitive (lt_of_lt_of_le hk_pos hx.1)).sub
      ((hasDerivAt_id x).mul_const (Real.sin (Real.log k)))).congr_deriv (by ring))
      |>.hasDerivWithinAt
  have hh_bound : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖Real.sin (Real.log x) - Real.sin (Real.log k)‖ ≤ 1 / (k : ℝ) := fun x ⟨hx1, hx2⟩ ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx1
    have hlog_nn : 0 ≤ Real.log x - Real.log k := sub_nonneg.mpr (Real.log_le_log hk_pos hx1)
    have hlog_ub : Real.log x - Real.log k ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hx_pos.ne' hk_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hx_pos hk_pos)).trans ?_
      have hx2' : x ≤ (k : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hx2
      rw [div_sub_one hk_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    rw [Real.norm_eq_abs]
    exact (Real.abs_sin_sub_sin_le (Real.log x) (Real.log k)).trans
      ((abs_of_nonneg hlog_nn).trans_le hlog_ub)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh_deriv hh_bound
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ k))
    (Set.right_mem_Icc.mpr (by exact_mod_cast Nat.le_succ k))
  have hdiff_h : h ((k + 1 : ℕ) : ℝ) - h (k : ℝ) =
      sinLogPrimitive ((k + 1 : ℕ) : ℝ) - sinLogPrimitive (k : ℝ) - Real.sin (Real.log k) := by
    dsimp [h]; push_cast; ring
  have hdiff_x : ‖((k + 1 : ℕ) : ℝ) - (k : ℝ)‖ = 1 := by
    push_cast; rw [add_sub_cancel_left, Real.norm_eq_abs, abs_one]
  rwa [hdiff_h, hdiff_x, mul_one, Real.norm_eq_abs] at hmvt

private theorem abs_oscillatingWeight_cumulative_div_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |cumulativeWeight oscillatingWeight n / (n : ℝ) -
        (1 + (1 / 4 : ℝ) * (Real.sin (Real.log n) - Real.cos (Real.log n)))| ≤
      (Real.log n + 7 / 2) / (2 * (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have htel : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (sinLogPrimitive ((k + 1 : ℕ) : ℝ) - sinLogPrimitive (k : ℝ)) =
        if m = 0 then 0 else sinLogPrimitive ((m + 1 : ℕ) : ℝ) - sinLogPrimitive (1 : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp only [hm0, ite_false, Nat.succ_ne_zero]; ring
  have hsum_err : |(∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) -
      (sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (1 : ℝ))| ≤ 1 + Real.log n := by
    have heq : (∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) -
          (sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (1 : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 n,
          (sinLogPrimitive ((k + 1 : ℕ) : ℝ) - sinLogPrimitive (k : ℝ) -
            Real.sin (Real.log k))) := by
      rw [Finset.sum_sub_distrib, htel n, ite_eq_right (by omega : ¬ n = 0)]; ring
    rw [heq, abs_neg]
    calc
      |∑ k ∈ Finset.Icc 1 n, (sinLogPrimitive ((k + 1 : ℕ) : ℝ) - sinLogPrimitive (k : ℝ) -
          Real.sin (Real.log k))|
        ≤ ∑ k ∈ Finset.Icc 1 n, |sinLogPrimitive ((k + 1 : ℕ) : ℝ) - sinLogPrimitive (k : ℝ) -
            Real.sin (Real.log k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ abs_sinLogPrimitive_step_sub_le (Finset.mem_Icc.mp hk).1
      _ = (harmonic n : ℝ) := by
          simp only [one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hF1 : |sinLogPrimitive (1 : ℝ)| = 1 / 2 := by simp [sinLogPrimitive]
  have hstep_n : |sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (n : ℝ)| ≤ 2 := by
    have h1 := abs_sinLogPrimitive_step_sub_le hn
    have h2 : |Real.sin (Real.log n)| ≤ 1 := Real.abs_sin_le_one _
    have h3 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    have htr := abs_add_le
      (sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (n : ℝ) - Real.sin (Real.log n))
      (Real.sin (Real.log n))
    rw [sub_add_cancel] at htr; linarith
  have hsin_err : |(∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) - sinLogPrimitive (n : ℝ)| ≤
      Real.log n + 7 / 2 := by
    have hsplit : (∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) - sinLogPrimitive (n : ℝ) =
        ((∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) -
            (sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (1 : ℝ))) +
          ((sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (n : ℝ)) -
            sinLogPrimitive (1 : ℝ)) := by ring
    rw [hsplit]
    have ha := abs_add_le
      ((∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) -
        (sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (1 : ℝ)))
      ((sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (n : ℝ)) - sinLogPrimitive (1 : ℝ))
    have hb := abs_sub (sinLogPrimitive ((n + 1 : ℕ) : ℝ) - sinLogPrimitive (n : ℝ))
      (sinLogPrimitive (1 : ℝ))
    linarith
  have hW_eq : cumulativeWeight oscillatingWeight n =
      (n : ℝ) + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k) := by
    have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    simp only [cumulativeWeight_def, oscillatingWeight_def, Finset.sum_add_distrib,
      Finset.sum_const, hcard, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hident : cumulativeWeight oscillatingWeight n / (n : ℝ) -
        (1 + (1 / 4 : ℝ) * (Real.sin (Real.log n) - Real.cos (Real.log n))) =
      ((∑ k ∈ Finset.Icc 1 n, Real.sin (Real.log k)) - sinLogPrimitive (n : ℝ)) /
        (2 * (n : ℝ)) := by
    rw [hW_eq, sinLogPrimitive]; field_simp [hn_pos.ne']; ring
  rw [hident, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
  exact div_le_div_of_nonneg_right hsin_err (by positivity)

/-- Asymptotic expansion
$W_n / n = 1 + \frac{1}{4} (\sin(\log n) - \cos(\log n)) + O((\log n) / n)$ for the oscillating
weights $w_n = 1 + \frac{1}{2} \sin(\log n)$. -/
theorem oscillatingWeight_cumulative_div_sub_isBigO :
    (fun n : ℕ ↦ cumulativeWeight oscillatingWeight n / (n : ℝ) -
      (1 + (1 / 4 : ℝ) * (Real.sin (Real.log n) - Real.cos (Real.log n)))) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log n / (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Asymptotics.IsBigO.of_bound ((1 + (7 / 2 : ℝ) / Real.log 2) / 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hconst_le : (7 / 2 : ℝ) ≤ ((7 / 2 : ℝ) / Real.log 2) * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlog_ge (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast
    (by omega : 1 ≤ n))) hn_pos.le)]
  refine (abs_oscillatingWeight_cumulative_div_sub_le (by omega)).trans ?_
  calc
    (Real.log n + 7 / 2) / (2 * (n : ℝ))
      ≤ (Real.log n + ((7 / 2 : ℝ) / Real.log 2) * Real.log n) / (2 * (n : ℝ)) := by gcongr
    _ = ((1 + (7 / 2 : ℝ) / Real.log 2) / 2) * (Real.log n / (n : ℝ)) := by
        field_simp [hn_pos.ne']

private theorem tendsto_phase_subseq (q : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ ⌊Real.exp (q + (m : ℝ) * (2 * Real.pi))⌋₊)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m : ℕ ↦ 1 + (1 / 4 : ℝ) *
        (Real.sin (Real.log (⌊Real.exp (q + (m : ℝ) * (2 * Real.pi))⌋₊ : ℝ)) -
          Real.cos (Real.log (⌊Real.exp (q + (m : ℝ) * (2 * Real.pi))⌋₊ : ℝ))))
        Filter.atTop (nhds (1 + (1 / 4 : ℝ) * (Real.sin q - Real.cos q))) := by
  let θ : ℕ → ℝ := fun m ↦ q + (m : ℝ) * (2 * Real.pi)
  let k : ℕ → ℕ := fun m ↦ ⌊Real.exp (θ m)⌋₊
  have hθ_top : Filter.Tendsto θ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ q
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi))
  have hk_top : Filter.Tendsto k Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((Real.tendsto_exp_atTop.comp hθ_top).eventually (eventually_ge_atTop (N : ℝ)))
      exact ⟨M, fun m hm ↦ Nat.le_floor (hM m hm)⟩
  have hlog_diff : Filter.Tendsto (fun m : ℕ ↦ Real.log (k m : ℝ) - θ m + q)
      Filter.atTop (nhds q) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)
    have h0 : Filter.Tendsto (fun m : ℕ ↦ Real.log (k m : ℝ) - θ m) Filter.atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
      filter_upwards [hk_top.eventually (eventually_ge_atTop 1)] with m hm
      have hm_pos : 0 < (k m : ℝ) := by exact_mod_cast hm
      have h1 : Real.log (k m : ℝ) ≤ θ m := by
        simpa only [Real.log_exp] using
          Real.log_le_log hm_pos (Nat.floor_le (Real.exp_pos (θ m)).le)
      have h2 : θ m ≤ Real.log ((k m : ℝ) + 1) := by
        simpa only [Real.log_exp] using
          Real.log_le_log (Real.exp_pos (θ m)) (Nat.lt_floor_add_one (Real.exp (θ m))).le
      have h3 : Real.log ((k m : ℝ) + 1) - Real.log (k m : ℝ) ≤ (k m : ℝ)⁻¹ := by
        rw [← Real.log_div (by positivity) hm_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hm_pos)).trans ?_
        rw [add_div, div_self hm_pos.ne', add_sub_cancel_left, one_div]
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    simpa only [zero_add] using h0.add_const q
  refine ⟨hk_top, ?_⟩
  have hsin : Filter.Tendsto (fun m : ℕ ↦ Real.sin (Real.log (k m : ℝ)))
      Filter.atTop (nhds (Real.sin q)) := by
    refine ((Real.continuous_sin.tendsto q).comp hlog_diff).congr fun m ↦ ?_
    have harg : Real.log (k m : ℝ) = (Real.log (k m : ℝ) - θ m + q) + (m : ℤ) * (2 * Real.pi) := by
      dsimp [θ]; push_cast; ring
    conv_rhs => rw [harg]
    exact (Real.sin_add_int_mul_two_pi _ m).symm
  have hcos : Filter.Tendsto (fun m : ℕ ↦ Real.cos (Real.log (k m : ℝ)))
      Filter.atTop (nhds (Real.cos q)) := by
    refine ((Real.continuous_cos.tendsto q).comp hlog_diff).congr fun m ↦ ?_
    have harg : Real.log (k m : ℝ) = (Real.log (k m : ℝ) - θ m + q) + (m : ℤ) * (2 * Real.pi) := by
      dsimp [θ]; push_cast; ring
    conv_rhs => rw [harg]
    exact (Real.cos_add_int_mul_two_pi _ m).symm
  exact (tendsto_const_nhds (x := (1 : ℝ))).add ((hsin.sub hcos).const_mul (1 / 4 : ℝ))

/-- For `oscillatingWeight`, the normalized cumulative weight $W_n / n$ has no finite limit as
$n \to \infty$. -/
theorem not_exists_tendsto_oscillatingWeight_cumulative_div :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ cumulativeWeight oscillatingWeight n / (n : ℝ)) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have herr : Filter.Tendsto (fun n : ℕ ↦ cumulativeWeight oscillatingWeight n / (n : ℝ) -
      (1 + (1 / 4 : ℝ) * (Real.sin (Real.log n) - Real.cos (Real.log n))))
      Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun n : ℕ ↦ (Real.log n + 7 / 2) / (2 * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log n / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_log_div_atTop_nhds_zero.const_mul (1 / 2 : ℝ)
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (7 / 4 : ℝ) * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (7 / 4 : ℝ)
      have h12 := h1.add h2; rw [add_zero] at h12
      refine h12.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]; ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
          rw [Real.norm_eq_abs]; exact abs_oscillatingWeight_cumulative_div_sub_le hn) hub
  have hosc : Filter.Tendsto
      (fun n : ℕ ↦ 1 + (1 / 4 : ℝ) * (Real.sin (Real.log n) - Real.cos (Real.log n)))
      Filter.atTop (nhds L) := by
    simpa only [sub_zero, sub_sub_cancel] using hL.sub herr
  obtain ⟨hk0_top, hk0_lim⟩ := tendsto_phase_subseq 0
  obtain ⟨hkpi_top, hkpi_lim⟩ := tendsto_phase_subseq Real.pi
  have hL0 : L = 1 + (1 / 4 : ℝ) * (Real.sin 0 - Real.cos 0) :=
    tendsto_nhds_unique (hosc.comp hk0_top) hk0_lim
  have hLpi : L = 1 + (1 / 4 : ℝ) * (Real.sin Real.pi - Real.cos Real.pi) :=
    tendsto_nhds_unique (hosc.comp hkpi_top) hkpi_lim
  rw [Real.sin_zero, Real.cos_zero] at hL0
  rw [Real.sin_pi, Real.cos_pi] at hLpi
  linarith

/-- For `oscillatingWeight`, every polynomial cumulative-weight asymptotic $W_n \sim c n^\gamma$
($c > 0$, $\gamma > 0$) fails. -/
theorem not_isEquivalent_oscillatingWeight_cumulative_rpow {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ¬ (fun n : ℕ ↦ cumulativeWeight oscillatingWeight n) ~[Filter.atTop]
      (fun n : ℕ ↦ c * (n : ℝ) ^ γ) := by
  intro heq
  have hne : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ γ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) γ).ne'
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ cumulativeWeight oscillatingWeight n / (c * (n : ℝ) ^ γ))
      Filter.atTop (nhds 1) := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · have htop : Filter.Tendsto (fun n : ℕ ↦ (1 / (2 * c)) * (n : ℝ) ^ (1 - γ))
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - γ)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have hle : ∀ᶠ n : ℕ in Filter.atTop, (1 / (2 * c)) * (n : ℝ) ^ (1 - γ) ≤
        cumulativeWeight oscillatingWeight n / (c * (n : ℝ) ^ γ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
      calc
        (1 / (2 * c)) * (n : ℝ) ^ (1 - γ) = ((n : ℝ) / 2) / (c * (n : ℝ) ^ γ) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
          field_simp [hc.ne', (Real.rpow_pos_of_pos hn_pos γ).ne']
        _ ≤ cumulativeWeight oscillatingWeight n / (c * (n : ℝ) ^ γ) :=
          div_le_div_of_nonneg_right (cumulativeWeight_oscillatingWeight_bounds hn).1
            (by positivity)
    exact not_tendsto_atTop_of_tendsto_nhds hratio (Filter.tendsto_atTop_mono' _ hle htop)
  · apply not_exists_tendsto_oscillatingWeight_cumulative_div
    refine ⟨c, ?_⟩
    have hmul := hratio.const_mul c; rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [Real.rpow_one]; field_simp [hc.ne', hn_pos.ne']
  · have hzero : Filter.Tendsto (fun n : ℕ ↦ (3 / (2 * c)) * (n : ℝ) ^ (-(γ - 1)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).comp
          tendsto_natCast_atTop_atTop).const_mul (3 / (2 * c))
    have h0 : Filter.Tendsto (fun n : ℕ ↦ cumulativeWeight oscillatingWeight n / (c * (n : ℝ) ^ γ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hzero
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (cumulativeWeight_pos oscillatingWeight_pos hn).le (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
        calc
          cumulativeWeight oscillatingWeight n / (c * (n : ℝ) ^ γ)
            ≤ (3 * (n : ℝ) / 2) / (c * (n : ℝ) ^ γ) :=
              div_le_div_of_nonneg_right (cumulativeWeight_oscillatingWeight_bounds hn).2
                (by positivity)
          _ = (3 / (2 * c)) * (n : ℝ) ^ (-(γ - 1)) := by
              rw [show -(γ - 1) = 1 - γ by ring, Real.rpow_sub hn_pos, Real.rpow_one]
              field_simp [hc.ne', (Real.rpow_pos_of_pos hn_pos γ).ne']
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hratio h0
    norm_num at h10

/-! ### Classical Uniform Recursive Tree Benchmark ($\alpha = 0$) -/

/-- For the uniform recursive tree ($\alpha = 0$), the cumulative weight equals $n$. -/
theorem powerCumulativeWeight_zero (n : ℕ) : powerCumulativeWeight 0 n = (n : ℝ) := by
  rw [powerCumulativeWeight_def, cumulativeWeight_def]
  have h1 : ∀ i ∈ Finset.Icc 1 n, powerWeight 0 i = 1 :=
    fun i _ ↦ by rw [powerWeight_def, Real.rpow_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  rcases n with _ | m <;> simp

/-- For the uniform recursive tree ($\alpha = 0$) and $j \ge 1$, the Bernoulli attachment parameter
is $p_j = 1 / j$. -/
theorem powerAttachmentProb_zero {j : ℕ} (hj : 1 ≤ j) :
    powerAttachmentProb 0 j = 1 / (j : ℝ) := by
  have hj_card : (Finset.Icc 1 j).card = j := by rw [Nat.card_Icc]; omega
  rw [powerAttachmentProb_def, attachmentProb_def, cumulativeWeight_def, powerWeight_def,
    Real.rpow_zero]
  have h1 : ∀ i ∈ Finset.Icc 1 j, powerWeight 0 i = 1 :=
    fun i _ ↦ by rw [powerWeight_def, Real.rpow_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, hj_card, nsmul_eq_mul, mul_one]

/-- Exact expected total path length $\mathbb{E}[T_n] = n (H_n - 1)$ for the uniform recursive tree
($\alpha = 0$) and every $n \ge 1$. -/
theorem integral_uniform_totalPathLength {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, totalPathLength n ω ∂powerTreeMeasure 0) = (n : ℝ) * ((harmonic n : ℝ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hTm_int : Integrable (totalPathLength m) (powerTreeMeasure 0) := by
      rw [powerTreeMeasure_def]
      exact (memLp_totalPathLength (powerWeight 0) (powerWeight_pos 0) m 1).integrable le_rfl
    have hDm_int : Integrable (fun ω ↦ (vertexDepth (m + 1) ω : ℝ)) (powerTreeMeasure 0) := by
      rw [powerTreeMeasure_def]
      exact (memLp_vertexDepth (powerWeight 0) (powerWeight_pos 0) (m + 1) 1).integrable le_rfl
    have hDm_eq : (∫ ω, (vertexDepth (m + 1) ω : ℝ) ∂powerTreeMeasure 0) = (harmonic m : ℝ) := by
      rw [powerTreeMeasure_def, integral_vertexDepth_eq (powerWeight_pos 0) (by omega : 1 ≤ m + 1)]
      simp only [Nat.add_sub_cancel]
      have hp_eq : ∀ j ∈ Finset.Icc 1 m, attachmentProb (powerWeight 0) j = (j : ℝ)⁻¹ := fun j hj ↦
        by rw [← powerAttachmentProb_def, powerAttachmentProb_zero (Finset.mem_Icc.mp hj).1,
          one_div]
      rw [Finset.sum_congr rfl hp_eq]; simp [harmonic_eq_sum_Icc]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [funext (totalPathLength_succ m), integral_add hTm_int hDm_int, ih, hDm_eq,
      harmonic_succ m, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast at hm1_ne ⊢; field_simp [hm1_ne]; ring

/-- Exact martingale representation $(T_n - \mathbb{E}[T_n]) / n = \sum_{j=2}^n \xi_j / j$ for the
uniform recursive tree ($\alpha = 0$) and every $n \ge 2$. -/
theorem uniform_centeredPathLength_div_eq_sum {n : ℕ} (hn : 2 ≤ n) (ω : TreeSampleSpace) :
    (totalPathLength n ω - ∫ ω', totalPathLength n ω' ∂powerTreeMeasure 0) / (n : ℝ) =
      ∑ j ∈ Finset.Icc 2 n, innovation (powerWeight 0) (powerWeight_pos 0) j ω / (j : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [powerTreeMeasure_def,
    totalPathLength_sub_integral_eq_sum (powerWeight_pos 0) (by omega : 1 ≤ n) ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← powerAttachmentProb_def, powerAttachmentProb_zero (by omega : 1 ≤ j), Nat.cast_sub hjn]
  field_simp [hn0, hj0]; ring

/-- Exact innovation variance $v_n = \frac{n}{n - 1} H_{n-1} - 2$ for the uniform recursive tree
($\alpha = 0$) and every $n \ge 2$. -/
theorem uniform_innovationVar_eq {n : ℕ} (hn : 2 ≤ n) :
    innovationVar (powerWeight 0) (powerWeight_pos 0) n =
      ((n : ℝ) / (n - 1 : ℝ)) * (harmonic (n - 1) : ℝ) - 2 := by
  induction n, hn using Nat.le_induction with
  | base => rw [innovationVar_two]; norm_num
  | succ m hm ih =>
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hpm : attachmentProb (powerWeight 0) m = 1 / (m : ℝ) := by
      rw [← powerAttachmentProb_def, powerAttachmentProb_zero (by omega)]
    have hharm : (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + 1 / (m : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [harmonic_succ, show m - 1 + 1 = m by omega, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        one_div]
    rw [innovationVar_succ (powerWeight_pos 0) hm, ih, hpm]
    simp only [Nat.add_sub_cancel, hharm]; push_cast; field_simp [hm_ne, hm1_ne]; ring

/-- Exact normalized total-path-length variance
$\mathrm{Var}(T_n) / n^2 = 2 - H_n^{(2)} - H_n / n$ for the uniform recursive tree ($\alpha = 0$)
and every $n \ge 2$. -/
theorem uniform_variance_totalPathLength_div_sq_eq {n : ℕ} (hn : 2 ≤ n) :
    ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 0) / (n : ℝ) ^ 2 =
      2 - secondHarmonic n - (harmonic n : ℝ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_var : ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 0) / (n : ℝ) ^ 2
      = ∑ j ∈ Finset.Icc 2 n, (attachmentProb (powerWeight 0) j) ^ 2 *
          innovationVar (powerWeight 0) (powerWeight_pos 0) j := by
    rw [powerTreeMeasure_def,
      variance_totalPathLength_eq_sum (powerWeight_pos 0) (by omega : 1 ≤ n), Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpj : attachmentProb (powerWeight 0) j = 1 / (j : ℝ) := by
      rw [← powerAttachmentProb_def, powerAttachmentProb_zero (by omega)]
    rw [hpj, Nat.cast_sub hjn]; field_simp [hn0, hj0]; ring
  have hv_ident :=
    innovationVar_eq_variance_vertexDepth_sub (powerWeight_pos 0) (by omega : 2 ≤ n + 1)
  simp only [Nat.add_sub_cancel] at hv_ident
  have hVD : ProbabilityTheory.variance (fun ω ↦ (vertexDepth (n + 1) ω : ℝ))
        (treeMeasure (powerWeight 0) (powerWeight_pos 0)) =
      (harmonic n : ℝ) - secondHarmonic n := by
    rw [variance_vertexDepth_eq (powerWeight_pos 0) (by omega : 1 ≤ n + 1)]
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        attachmentProb (powerWeight 0) j * (1 - attachmentProb (powerWeight 0) j) =
          (j : ℝ)⁻¹ - 1 / (j : ℝ) ^ 2 := fun j hj ↦ by
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [← powerAttachmentProb_def, powerAttachmentProb_zero (Finset.mem_Icc.mp hj).1]
      field_simp [hj0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← secondHarmonic_def]
    simp [harmonic_eq_sum_Icc]
  have hvn1 := uniform_innovationVar_eq (by omega : 2 ≤ n + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hvn1
  rw [hsum_var]
  have hrel : ∑ j ∈ Finset.Icc 2 n,
      (attachmentProb (powerWeight 0) j) ^ 2 *
        innovationVar (powerWeight 0) (powerWeight_pos 0) j =
      ((harmonic n : ℝ) - secondHarmonic n) -
        (((n : ℝ) + 1) / (n : ℝ) * (harmonic n : ℝ) - 2) := by linarith [hv_ident, hVD, hvn1]
  rw [hrel]; field_simp [hn0]; ring

/-- Limiting variance constant $\sigma_0^2 = 2 - \pi^2 / 6$ for the uniform recursive tree
($\alpha = 0$). -/
theorem powerAsymptoticVarCoeff_zero : powerAsymptoticVarCoeff 0 = 2 - Real.pi ^ 2 / 6 := by
  have hharm_div : Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + Real.log n / (n : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, add_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
          tendsto_log_div_atTop_nhds_zero
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (by exact_mod_cast (show (0 : ℚ) ≤ harmonic n by
        rw [harmonic_eq_sum_Icc]; positivity)) (Nat.cast_nonneg n)) ?_ hub
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      (harmonic n : ℝ) / (n : ℝ) ≤ (1 + Real.log n) / (n : ℝ) :=
        div_le_div_of_nonneg_right (harmonic_le_one_add_log n) hn_pos.le
      _ = (n : ℝ)⁻¹ + Real.log n / (n : ℝ) := by rw [add_div, one_div]
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ 2 - secondHarmonic n - (harmonic n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (2 - Real.pi ^ 2 / 6)) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_secondHarmonic).sub hharm_div
  have heq : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 0) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (2 - Real.pi ^ 2 / 6)) := by
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (uniform_variance_totalPathLength_div_sq_eq hn).symm
  exact tendsto_nhds_unique (tendsto_variance_powerTotalPathLength_div_sq 0) heq

/-- Almost-sure convergence $(T_n - n (H_n - 1)) / n \to Z_0$ for the uniform recursive tree
($\alpha = 0$). -/
theorem ae_tendsto_uniform_centeredPathLength :
    ∀ᵐ ω ∂powerTreeMeasure 0, Filter.Tendsto
      (fun n : ℕ ↦ (totalPathLength n ω - (n : ℝ) * ((harmonic n : ℝ) - 1)) / (n : ℝ))
      Filter.atTop (nhds (powerLimitRandomVar 0 ω)) := by
  refine (ae_tendsto_powerCenteredPathLength_div 0).mono fun ω hω ↦ hω.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [integral_uniform_totalPathLength hn]

/-- $L^2$ convergence $(T_n - n (H_n - 1)) / n \to Z_0$ for the uniform recursive tree
($\alpha = 0$). -/
theorem tendsto_eLpNorm_uniform_centeredPathLength :
    Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.eLpNorm
      ((fun ω ↦ (totalPathLength n ω - (n : ℝ) * ((harmonic n : ℝ) - 1)) / (n : ℝ)) -
        powerLimitRandomVar 0) 2 (powerTreeMeasure 0)) Filter.atTop (nhds 0) := by
  refine (tendsto_eLpNorm_powerCenteredPathLength_div 0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [integral_uniform_totalPathLength hn]

/-- Asymptotic total-path-length variance $\mathrm{Var}(T_n) \sim (2 - \pi^2 / 6) n^2$ for the
uniform recursive tree ($\alpha = 0$). -/
theorem variance_uniform_totalPathLength_isEquivalent :
    (fun n : ℕ ↦ ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 0))
      ~[Filter.atTop] (fun n : ℕ ↦ (2 - Real.pi ^ 2 / 6) * (n : ℝ) ^ 2) := by
  simpa only [powerAsymptoticVarCoeff_zero] using variance_powerTotalPathLength_isEquivalent 0

end Papers.arxiv_2610_00614
