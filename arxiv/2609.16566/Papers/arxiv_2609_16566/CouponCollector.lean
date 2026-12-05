module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.CouponCollectorModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Coupon Collector with Reset: Perturbation Parameter, Moment Ratios, and Regimes

This module formalizes §§6.4.1–6.4.3 of `arXiv:2609.16566` under standard Lean axioms, publicly
re-exporting `CouponCollectorModel` (the Gumbel limit for `m = 0` and the sharp two-sided Theorem
6.4 bound are completed in `CouponCollectorSharp`):
1. **CCP perturbation parameter**: derives `α = (s - m * H) / (C - 1)`,
   `|α_n| ~ m! * m * log n / n ^ m`, and `p_n / |α_n| → 0`.
2. **Failed-attempt moment-ratio control**: proves
   `E[A^k] ≤ C_k * q ^ (-k)`, `E[A] ≥ c_m / q`, and uniform boundedness of moment ratios.
3. **Reset regime and classical variance**: proves Kolmogorov and weak
   convergence of `W_n` to `Exp(1)` (`CV → 1`) for `m ≥ 1`, and classical `m = 0` mean `n * H_n`,
   variance `Θ(n^2)`, and vanishing coefficient of variation (`CV → 0`).

## Main declarations

* `Papers.arxiv_2609_16566.memAlpha_ccpBaseLaw`,
  `tendsto_abs_memAlpha_ccpBaseLaw_div`, `tendsto_memSuccessProb_div_abs_memAlpha_ccpBaseLaw`
* `Papers.arxiv_2609_16566.eventually_failedSecondMomentRatio_ccpBaseLaw_le`
* `Papers.arxiv_2609_16566.tendsto_kolmogorovSmirnovDist_ccpCompletionLaw_zero`,
  `tendsto_normalizedCompletionLaw_ccpBaseLaw_expMeasure`,
  `tendsto_coeffVar_ccpCompletionLaw_one`, `integral_ccpBaseLaw`, `variance_ccpBaseLaw`,
  `tendsto_coeffVar_ccpBaseLaw_zero`

## Source correspondence

* `arXiv:2609.16566`, §1.3 part V, §6.4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma tendsto_log_natCast : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_ccpSurvivalProb_one (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ccpSurvivalProb n m) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 + (m : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (m : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using h0.inv₀ (by norm_num)
  refine h1.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only; rw [ccpSurvivalProb_apply]; field_simp

/-! ### §6.4.1 CCP Perturbation Parameter and Asymptotics -/

/-- Closed-form CCP perturbation parameter:
`memAlpha (ccpBaseLaw n) (ccpResetRate n m) = (s - m * H) / (C - 1)`. -/
theorem memAlpha_ccpBaseLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    memAlpha (ccpBaseLaw n) (ccpResetRate n m) =
      (ccpSurvivalProb n m - (m : ℝ) * ccpHarmonic n m 1) / ((ccpBinom n m : ℝ) - 1) := by
  have hc_gt : (1 : ℝ) < (ccpBinom n m : ℝ) := by exact_mod_cast one_lt_ccpBinom hn hm
  have hc1_ne : (ccpBinom n m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hc_gt.ne'
  have hc_ne : (ccpBinom n m : ℝ) ≠ 0 := by linarith
  have hden_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [memAlpha_apply, one_sub_ccpResetRate (by omega), memSuccessProb_ccpBaseLaw hn hm,
    memJet_ccpBaseLaw_one hn hm, ccpResetRate_apply, ccpSurvivalProb_apply]
  field_simp

private lemma tendsto_ccpHarmonic_div_log (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ccpHarmonic n m 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog_sub : Tendsto (fun n : ℕ ↦ Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 0) :=
    ((Real.tendsto_log_comp_add_sub_log (m : ℝ)).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by push_cast; rfl
  have hharm : Tendsto (fun n : ℕ ↦ (harmonic (n + m) : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    simpa [Function.comp_def, add_sub_assoc] using
      ((Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat m)).add hlog_sub).congr
        fun n ↦ by dsimp [Function.comp_def]; ring
  have hcomb : Tendsto (fun n : ℕ ↦ 1 + ((harmonic (n + m) : ℝ) - Real.log (n : ℝ)) /
      Real.log (n : ℝ) - (harmonic m : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hharm.div_atTop tendsto_log_natCast)).sub
      ((tendsto_const_nhds (x := (harmonic m : ℝ))).div_atTop tendsto_log_natCast)
  refine hcomb.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  dsimp only; rw [ccpHarmonic_one_eq_sub]; field_simp; ring

private lemma tendsto_ccpBinom_sub_one_div (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ ((ccpBinom n m : ℝ) - 1) / ((n : ℝ) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 1) := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hinv_n : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop (by omega : m ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const hfac_pos)
  have ht : Tendsto (fun n : ℕ ↦ (ccpBinom n m : ℝ) / ((n : ℝ) ^ m / (m.factorial : ℝ)) -
      ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_ccpBinom_div m).sub hinv_n
  refine ht.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne : (n : ℝ) ^ m / (m.factorial : ℝ) ≠ 0 := by positivity
  dsimp only; field_simp

/-- Asymptotic magnitude of `memAlpha` in the CCP: for fixed `m ≥ 1`,
`|memAlpha (ccpBaseLaw n) (ccpResetRate n m)| / (m! * m * Real.log n / n ^ m) → 1`. -/
theorem tendsto_abs_memAlpha_ccpBaseLaw_div {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ |memAlpha (ccpBaseLaw n) (ccpResetRate n m)| /
        ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m)) atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hs_div_log : Tendsto (fun n : ℕ ↦ ccpSurvivalProb n m / ((m : ℝ) * Real.log (n : ℝ))) atTop
      (𝓝 0) := by
    simpa using (tendsto_ccpSurvivalProb_one m).div_atTop
      (tendsto_log_natCast.const_mul_atTop hm_pos)
  have hnum_rat : Tendsto (fun n : ℕ ↦ |ccpSurvivalProb n m - (m : ℝ) * ccpHarmonic n m 1| /
      ((m : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hinner : Tendsto (fun n : ℕ ↦
        |ccpHarmonic n m 1 / Real.log (n : ℝ) -
          ccpSurvivalProb n m / ((m : ℝ) * Real.log (n : ℝ))|) atTop (𝓝 1) := by
      simpa using ((tendsto_ccpHarmonic_div_log m).sub hs_div_log).abs
    refine hinner.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (m : ℝ) * Real.log (n : ℝ) := mul_pos hm_pos hlog_pos
    dsimp only
    rw [show ccpHarmonic n m 1 / Real.log (n : ℝ) - ccpSurvivalProb n m /
        ((m : ℝ) * Real.log (n : ℝ)) = (-(ccpSurvivalProb n m - (m : ℝ) * ccpHarmonic n m 1)) /
        ((m : ℝ) * Real.log (n : ℝ)) by field_simp; ring, abs_div, abs_neg, abs_of_pos hden_pos]
  have hdiv : Tendsto (fun n : ℕ ↦ (|ccpSurvivalProb n m - (m : ℝ) * ccpHarmonic n m 1| /
      ((m : ℝ) * Real.log (n : ℝ))) /
      (((ccpBinom n m : ℝ) - 1) / ((n : ℝ) ^ m / (m.factorial : ℝ)))) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using
      hnum_rat.div (tendsto_ccpBinom_sub_one_div m hm) one_ne_zero
  refine hdiv.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := by omega
  have hc1_pos : 0 < (ccpBinom n m : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast one_lt_ccpBinom hn1 hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  dsimp only; rw [memAlpha_ccpBaseLaw hn1 hm, abs_div, abs_of_pos hc1_pos]; field_simp

private lemma one_le_mul_ccpHarmonic_of_three_le {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) :
    (1 : ℝ) ≤ (m : ℝ) * ccpHarmonic n m 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : ({m + 1, m + 2, m + 3} : Finset ℕ) ⊆ Finset.Icc (m + 1) (n + m) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [Finset.mem_Icc] <;> omega
  have h3 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 1 + (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 1 +
      (1 : ℝ) / ((m + 3 : ℕ) : ℝ) ^ 1 ≤ ccpHarmonic n m 1 := by
    rw [ccpHarmonic_apply]
    calc (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 1 + (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 1 +
          (1 : ℝ) / ((m + 3 : ℕ) : ℝ) ^ 1
        = ∑ j ∈ ({m + 1, m + 2, m + 3} : Finset ℕ), (1 : ℝ) / (j : ℝ) ^ 1 := by
          rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega), add_assoc]
      _ ≤ ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hmul : 1 ≤ (m : ℝ) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 1 +
      (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 1 + (1 : ℝ) / ((m + 3 : ℕ) : ℝ) ^ 1) := by
    push_cast; simp only [pow_one]
    rw [← sub_nonneg, show (m : ℝ) * (1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2) +
        1 / ((m : ℝ) + 3)) - 1 = (2 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 - 6) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) by field_simp; ring]
    exact div_nonneg (by nlinarith) (by positivity)
  exact hmul.trans (mul_le_mul_of_nonneg_left h3 hm_pos.le)

/-- Dominance of the perturbation term: for fixed `m ≥ 1`,
`memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) / |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|
→ 0`. -/
theorem tendsto_memSuccessProb_div_abs_memAlpha_ccpBaseLaw {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) /
        |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : Tendsto (fun n : ℕ ↦ ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m) /
      |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|) atTop (𝓝 1) := by
    simpa using (tendsto_abs_memAlpha_ccpBaseLaw_div hm).inv₀ one_ne_zero
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ)) / (ccpBinom n m : ℝ)) atTop
      (𝓝 1) := by simpa using (tendsto_ccpBinom_div m).inv₀ one_ne_zero
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((m : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_natCast.const_mul_atTop hm_pos)
  have hprod : Tendsto
      (fun n : ℕ ↦ (((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m) /
      |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|) *
      (((n : ℝ) ^ m / (m.factorial : ℝ)) / (ccpBinom n m : ℝ)) *
      (1 / ((m : ℝ) * Real.log (n : ℝ)))) atTop (𝓝 0) := by simpa using (h1.mul h2).mul h3
  refine hprod.congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := by omega
  have hsub : 0 < |ccpSurvivalProb n m - (m : ℝ) * ccpHarmonic n m 1| := by
    rw [abs_pos]; linarith [one_le_mul_ccpHarmonic_of_three_le hn hm,
      (ccpSurvivalProb_mem_Ioo hn1 hm).2]
  have hc1_pos : 0 < (ccpBinom n m : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast one_lt_ccpBinom hn1 hm)
  have hα_pos : 0 < |memAlpha (ccpBaseLaw n) (ccpResetRate n m)| := by
    rw [memAlpha_ccpBaseLaw hn1 hm, abs_div, abs_of_pos hc1_pos]; exact div_pos hsub hc1_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_pos : 0 < (ccpBinom n m : ℝ) := Nat.cast_pos.mpr (one_le_ccpBinom n m)
  dsimp only; rw [memSuccessProb_ccpBaseLaw hn1 hm]
  field_simp [hα_pos.ne', hn_pos.ne', hlog_pos.ne', hc_pos.ne', hm_pos.ne', hfac_pos.ne']

/-! ### §6.4.2 Uniform Failed-Attempt Moment-Ratio Control -/

private lemma geom_weighted_sum_id (s : ℝ) (hs : s ≠ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * s ^ j =
      (1 - ((N + 1 : ℕ) : ℝ) * s ^ N + (N : ℝ) * s ^ (N + 1)) / (1 - s) ^ 2 := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp [h1s]; ring

/-- Closed-form polynomial upper bound `failedMomentBound q k ≤ C_k * q ^ (-k)` for all
`q ∈ (0, 1)`. -/
theorem failedMomentBound_le_mul_pow_neg {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_k > 0, ∀ {q : ℝ}, q ∈ Set.Ioo (0 : ℝ) 1 → failedMomentBound q k ≤ C_k * q ^ (-(k : ℤ)) := by
  let M : ℝ := ∑ j ∈ Finset.range k, ((Nat.stirlingSecond (k - 1) j * j.factorial : ℕ) : ℝ)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨(k : ℝ) * (2 : ℝ) ^ (k - 1) * (M + 1), by positivity, fun {q} hq ↦ ?_⟩
  have hq_pos : 0 < q := hq.1
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hs_lt : 1 - q < 1 := by linarith
  have hnorm : ‖1 - q‖ < 1 := by rw [Real.norm_of_nonneg hs_pos.le]; exact hs_lt
  have hsum_main := summable_pow_mul_geometric_of_norm_lt_one (k - 1) hnorm
  have hsum_geom : Summable fun t : ℕ ↦ (1 - q) ^ t := summable_geometric_of_lt_one hs_pos.le hs_lt
  have hterm_pt : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t ≤
      (2 : ℝ) ^ (k - 1) * ((t : ℝ) ^ (k - 1) * (1 - q) ^ t + (1 - q) ^ t) := fun t ↦ by
    have hpow : ((t + 1 : ℕ) : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) * ((t : ℝ) ^ (k - 1) + 1) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa using mul_le_mul (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ (k - 1))
          (by linarith [pow_nonneg (le_refl (0 : ℝ)) (k - 1)] : (1 : ℝ) ≤ (0 : ℝ) ^ (k - 1) + 1)
          zero_le_one (by positivity)
      · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht0
        calc ((t + 1 : ℕ) : ℝ) ^ (k - 1) ≤ (2 * (t : ℝ)) ^ (k - 1) := by gcongr; push_cast; linarith
          _ = (2 : ℝ) ^ (k - 1) * (t : ℝ) ^ (k - 1) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (k - 1) * ((t : ℝ) ^ (k - 1) + 1) := by gcongr; linarith
    exact (mul_le_mul_of_nonneg_right hpow (pow_nonneg hs_pos.le t)).trans_eq (by ring)
  have hsum_stirling : (∑' n : ℕ, (n : ℝ) ^ (k - 1) * (1 - q) ^ n) ≤ M * q ^ (-(k : ℤ)) := by
    rw [tsum_pow_mul_geometric_of_norm_lt_one (k - 1) hnorm,
      show Finset.range (k - 1 + 1) = Finset.range k by congr 1; omega, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j + 1 ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [show 1 - (1 - q) = q by ring, zpow_neg, zpow_natCast]
    have hdiv_le : (1 - q) ^ j / q ^ (j + 1) ≤ (q ^ k)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hq_pos (j + 1))]
      calc (1 - q) ^ j ≤ 1 := pow_le_one₀ hs_pos.le hs_lt.le
        _ = (q ^ k)⁻¹ * q ^ k := (inv_mul_cancel₀ (pow_pos hq_pos k).ne').symm
        _ ≤ (q ^ k)⁻¹ * q ^ (j + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_pos.le hq.2.le hj_le) (by positivity)
    calc (Nat.stirlingSecond (k - 1) j : ℝ) * (j.factorial : ℝ) * (1 - q) ^ j / q ^ (j + 1)
        = ((Nat.stirlingSecond (k - 1) j * j.factorial : ℕ) : ℝ) *
            ((1 - q) ^ j / q ^ (j + 1)) := by push_cast; ring
      _ ≤ ((Nat.stirlingSecond (k - 1) j * j.factorial : ℕ) : ℝ) * (q ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
  have hgeom_le : ∑' t : ℕ, (1 - q) ^ t ≤ q ^ (-(k : ℤ)) := by
    rw [tsum_geometric_of_lt_one hs_pos.le hs_lt, show 1 - (1 - q) = q by ring, zpow_neg,
      zpow_natCast]
    exact inv_anti₀ (pow_pos hq_pos k) (by simpa using pow_le_pow_of_le_one hq_pos.le hq.2.le hk)
  have hs1 : Summable fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t :=
    ((summable_failedMomentBound hq k).mul_left (k : ℝ)⁻¹).congr fun t ↦ by
      simp [mul_assoc, (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))]
  have hsh_le : ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t ≤
      (2 : ℝ) ^ (k - 1) * ((M + 1) * q ^ (-(k : ℤ))) :=
    (hs1.tsum_le_tsum hterm_pt ((hsum_main.add hsum_geom).mul_left _)).trans
      (by rw [tsum_mul_left, hsum_main.tsum_add hsum_geom]
          exact (mul_le_mul_of_nonneg_left (add_le_add hsum_stirling hgeom_le)
            (by positivity)).trans_eq (by ring))
  rw [failedMomentBound_apply, show (fun t : ℕ ↦ (k : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (k - 1) *
      (1 - q) ^ t) = fun t ↦ (k : ℝ) * (((t + 1 : ℕ) : ℝ) ^ (k - 1) * (1 - q) ^ t) from
      funext fun t ↦ by ring, tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hsh_le (Nat.cast_nonneg k)).trans_eq (by ring)

/-- Uniform upper bound `E[A ^ k] ≤ C_k * q ^ (-k)` for CCP failed attempts: `C_k` depends only
on `k`, uniformly over all `n ≥ 1` and `m ≥ 1`. -/
theorem integral_pow_failedAttemptLaw_ccp_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_k > 0, ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
      ∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw (ccpBaseLaw n) (ccpResetRate n m)) ≤
        C_k * (ccpResetRate n m) ^ (-(k : ℤ)) := by
  obtain ⟨C_k, hCk, hbound⟩ := failedMomentBound_le_mul_pow_neg hk
  refine ⟨C_k, hCk, fun {n m} hn hm ↦ ?_⟩
  let _ := isProbabilityMeasure_ccpBaseLaw n
  exact (integral_pow_failedAttemptLaw_le (ccpBaseLaw_singleton_zero hn)
    (ccpResetRate_mem_Ioo hn hm) hk).trans (hbound (ccpResetRate_mem_Ioo hn hm))

/-- Uniform lower bound `E[A] ≥ c_m / q` eventually for CCP failed attempts (`m ≥ 1`). -/
theorem integral_failedAttemptLaw_ccp_ge {m : ℕ} (hm : 1 ≤ m) :
    ∃ c_m > 0, ∀ᶠ n : ℕ in atTop,
      c_m / ccpResetRate n m ≤
        ∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw (ccpBaseLaw n) (ccpResetRate n m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m_lt : (m : ℝ) + 1 < Real.exp (m : ℝ) := by
    have hq := Real.quadratic_le_exp_of_nonneg hm_pos.le
    have hsq : (0 : ℝ) < (m : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hlim_pos : 0 < 1 - ((m : ℝ) + 1) * Real.exp (-(m : ℝ)) := by
    rw [Real.exp_neg, sub_pos, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]; exact h1m_lt
  let c_m := (1 - ((m : ℝ) + 1) * Real.exp (-(m : ℝ))) / 2
  have hsurv_tend : Tendsto (fun n : ℕ ↦ ccpSurvivalProb n m ^ n) atTop
      (𝓝 (Real.exp (-(m : ℝ)))) := by
    have hinv_exp : Tendsto (fun n : ℕ ↦ ((1 + (m : ℝ) / (n : ℝ)) ^ n)⁻¹) atTop
        (𝓝 (Real.exp (-(m : ℝ)))) := by
      simpa [← Real.exp_neg] using (Real.tendsto_one_add_div_pow_exp (m : ℝ)).inv₀
        (Real.exp_pos _).ne'
    refine hinv_exp.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only; rw [ccpSurvivalProb_apply, ← inv_pow, show (1 + (m : ℝ) / (n : ℝ))⁻¹ =
      (n : ℝ) / ((n : ℝ) + (m : ℝ)) by field_simp]
  have hpow1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ccpSurvivalProb n m ^ (n - 1) -
      ((n : ℝ) - 1) * ccpSurvivalProb n m ^ n) atTop
      (𝓝 (((m : ℝ) + 1) * Real.exp (-(m : ℝ)))) := by
    refine (hsurv_tend.const_mul ((m : ℝ) + 1)).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    rcases n with _ | k; · omega
    dsimp only; simp only [Nat.add_sub_cancel]
    have hden_ne : ((k + 1 : ℕ) : ℝ) + (m : ℝ) ≠ 0 := by positivity
    rw [pow_succ _ k, ccpSurvivalProb_apply]
    have hlin : ((m : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ)) =
        ((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) *
          (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ))) := by
      field_simp; ring
    calc ((m : ℝ) + 1) * ((((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ))) ^ k *
          (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ))))
        = (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ))) ^ k *
            (((m : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ))) := by ring
      _ = (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ))) ^ k *
            (((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) *
              (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (m : ℝ)))) := by rw [hlin]
      _ = _ := by ring
  have hmain_tend : Tendsto (fun n : ℕ ↦
      1 - ((n : ℝ) * ccpSurvivalProb n m ^ (n - 1) - ((n : ℝ) - 1) * ccpSurvivalProb n m ^ n))
      atTop (𝓝 (1 - ((m : ℝ) + 1) * Real.exp (-(m : ℝ)))) := tendsto_const_nhds.sub hpow1
  have hlim_gt : c_m < 1 - ((m : ℝ) + 1) * Real.exp (-(m : ℝ)) := by
    dsimp [c_m]; linarith [hlim_pos]
  refine ⟨c_m, by dsimp [c_m]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hmain_tend.eventually (le_mem_nhds hlim_gt)] with n hn hge
  rcases n with _ | k; · omega
  let _ := isProbabilityMeasure_ccpBaseLaw (k + 1)
  have hq := ccpResetRate_mem_Ioo (by omega : 1 ≤ k + 1) hm
  have hs_mem := ccpSurvivalProb_mem_Ioo (by omega : 1 ≤ k + 1) hm
  have hint : Integrable (fun a : ℕ ↦ (a : ℝ))
      (failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)) := by
    simpa using integrable_pow_natCast_failedAttemptLaw (ccpBaseLaw_singleton_zero (by omega)) hq 1
  have hp_mem := memSuccessProb_mem_Ioo (ccpBaseLaw_singleton_zero (by omega)) hq
  have hp1_pos : 0 < 1 - memSuccessProb (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m) :=
    sub_pos.mpr hp_mem.2
  have h1q : 1 - ccpResetRate (k + 1) m = ccpSurvivalProb (k + 1) m :=
    one_sub_ccpResetRate (by omega)
  have hterm_ge : ∀ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * (ccpResetRate (k + 1) m *
      ccpSurvivalProb (k + 1) m ^ j) ≤ ((j + 1 : ℕ) : ℝ) *
      (failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)).real {j + 1} := by
    intro j hj
    have hj_lt : j + 1 < k + 1 := by have := Finset.mem_range.mp hj; omega
    have hnull : (ccpBaseLaw (k + 1)) (Set.Ici (j + 1))ᶜ = 0 :=
      measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ici, not_le, Set.mem_Iio] at hx ⊢; omega)
        (ccpBaseLaw_Iio_self (k + 1))
    have hpi_one : (ccpBaseLaw (k + 1)).real (Set.Ici (j + 1)) = 1 := by
      rw [← compl_compl (Set.Ici (j + 1)), probReal_compl_eq_one_sub measurableSet_Ici.compl,
        measureReal_def, hnull, ENNReal.toReal_zero, sub_zero]
    rw [failedAttemptLaw_real_singleton_succ (ccpBaseLaw_singleton_zero (by omega)) hq j, h1q,
      hpi_one, mul_one]
    exact mul_le_mul_of_nonneg_left (le_div_self (mul_nonneg hq.1.le (pow_nonneg hs_mem.1.le j))
      hp1_pos (by linarith [hp_mem.1])) (Nat.cast_nonneg _)
  have hsum_ge : (1 - (((k + 1 : ℕ) : ℝ) * ccpSurvivalProb (k + 1) m ^ (k + 1 - 1) -
        (((k + 1 : ℕ) : ℝ) - 1) * ccpSurvivalProb (k + 1) m ^ (k + 1))) / ccpResetRate (k + 1) m ≤
      ∑ j ∈ Finset.range k,
        (failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)).real {j + 1} *
          ((j + 1 : ℕ) : ℝ) := by
    have hmul : ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) *
        (ccpResetRate (k + 1) m * ccpSurvivalProb (k + 1) m ^ j) =
        ccpResetRate (k + 1) m * ∑ j ∈ Finset.range k,
          ((j + 1 : ℕ) : ℝ) * ccpSurvivalProb (k + 1) m ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have heq : (1 - (((k + 1 : ℕ) : ℝ) * ccpSurvivalProb (k + 1) m ^ (k + 1 - 1) -
        (((k + 1 : ℕ) : ℝ) - 1) * ccpSurvivalProb (k + 1) m ^ (k + 1))) / ccpResetRate (k + 1) m =
        ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) *
          (ccpResetRate (k + 1) m * ccpSurvivalProb (k + 1) m ^ j) := by
      rw [hmul, geom_weighted_sum_id (ccpSurvivalProb (k + 1) m) hs_mem.2.ne k,
        show 1 - ccpSurvivalProb (k + 1) m = ccpResetRate (k + 1) m by linarith]
      simp only [Nat.add_sub_cancel]; push_cast
      have hq_ne : ccpResetRate (k + 1) m ≠ 0 := hq.1.ne'; field_simp; ring
    rw [heq]
    exact (Finset.sum_le_sum hterm_ge).trans_eq (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hEA_ge : ∑ j ∈ Finset.range k,
      (failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)).real {j + 1} *
        ((j + 1 : ℕ) : ℝ) ≤
      ∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)) := by
    let s : Finset ℕ := (Finset.range k).image (· + 1)
    rw [show ∑ j ∈ Finset.range k,
        (failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)).real {j + 1} *
          ((j + 1 : ℕ) : ℝ) = ∫ a in (s : Set ℕ), (a : ℝ)
        ∂(failedAttemptLaw (ccpBaseLaw (k + 1)) (ccpResetRate (k + 1) m)) by
      rw [setIntegral_finset s hint.integrableOn]
      dsimp [s]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun a ↦ Nat.cast_nonneg a)
  exact (div_le_div_of_nonneg_right hge hq.1.le).trans (hsum_ge.trans hEA_ge)

/-- Uniform eventual bound on all failed-attempt moment ratios `E[A ^ k] / E[A] ^ k ≤ C_{k,m}`
in the CCP for fixed `m ≥ 1`. -/
theorem eventually_failedMomentRatio_ccpBaseLaw_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ C_km > 0, ∀ᶠ n : ℕ in atTop,
      (∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw (ccpBaseLaw n) (ccpResetRate n m))) /
        (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw (ccpBaseLaw n) (ccpResetRate n m))) ^ k ≤ C_km := by
  obtain ⟨C_k, hCk, hbound⟩ := failedMomentBound_le_mul_pow_neg hk
  obtain ⟨c_m, hcm, hge⟩ := integral_failedAttemptLaw_ccp_ge hm
  refine ⟨C_k / c_m ^ k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hge] with n hn hEA
  let _ := isProbabilityMeasure_ccpBaseLaw n
  have hq := ccpResetRate_mem_Ioo hn hm
  have hnum := (integral_pow_failedAttemptLaw_le (ccpBaseLaw_singleton_zero hn) hq hk).trans
    (hbound hq)
  have hden := pow_le_pow_left₀ (div_nonneg hcm.le hq.1.le) hEA k
  have hq_ne : ccpResetRate n m ≠ 0 := hq.1.ne'
  calc (∫ a : ℕ, (a : ℝ) ^ k ∂(failedAttemptLaw (ccpBaseLaw n) (ccpResetRate n m))) /
        (∫ a : ℕ, (a : ℝ) ∂(failedAttemptLaw (ccpBaseLaw n) (ccpResetRate n m))) ^ k
      ≤ (C_k * (ccpResetRate n m) ^ (-(k : ℤ))) / (c_m / ccpResetRate n m) ^ k :=
        div_le_div₀ (mul_nonneg hCk.le (zpow_nonneg hq.1.le _)) hnum
          (pow_pos (div_pos hcm hq.1) k) hden
    _ = C_k / c_m ^ k := by rw [zpow_neg, zpow_natCast, div_pow]; field_simp

/-- Uniform eventual bound on `failedSecondMomentRatio (ccpBaseLaw n) (ccpResetRate n m)` for fixed
`m ≥ 1`. -/
theorem eventually_failedSecondMomentRatio_ccpBaseLaw_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_m > 0, ∀ᶠ n : ℕ in atTop,
      failedSecondMomentRatio (ccpBaseLaw n) (ccpResetRate n m) ≤ C_m := by
  obtain ⟨C_m, hCm, hev⟩ := eventually_failedMomentRatio_ccpBaseLaw_le hm (k := 2) (by norm_num)
  exact ⟨C_m, hCm, hev.mono fun n hn ↦ by simpa [failedSecondMomentRatio_apply] using hn⟩

/-! ### §6.4.3 Discontinuous Gumbel-to-Exponential Phase Transition -/

private lemma tendsto_memSuccessProb_ccpBaseLaw_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)) atTop (𝓝 0) := by
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hC_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ)) / (ccpBinom n m : ℝ))
      atTop (𝓝 1) := by simpa using (tendsto_ccpBinom_div m).inv₀ one_ne_zero
  have hpow_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop (by omega : m ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const hm_fac)
  have hprod : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ m / (m.factorial : ℝ)) / (ccpBinom n m : ℝ)) *
      ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹) atTop (𝓝 0) := by simpa using hC_inv.mul hpow_inv
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hc_ne : (ccpBinom n m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_ccpBinom n m))
  dsimp only; rw [memSuccessProb_ccpBaseLaw hn hm]; field_simp

private lemma tendsto_abs_memAlpha_ccpBaseLaw_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ)) /
      (n : ℝ) ^ m) atTop (𝓝 0) := by
    have hlo :=
      (isLittleO_log_rpow_atTop (r := (m : ℝ)) (Nat.cast_pos.mpr hm)).tendsto_div_nhds_zero
    have h1 := (hlo.comp tendsto_natCast_atTop_atTop).const_mul ((m.factorial : ℝ) * (m : ℝ))
    rw [mul_zero] at h1
    exact h1.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      rw [Function.comp_apply, Real.rpow_natCast]; ring)
  have hmul : Tendsto (fun n : ℕ ↦ (|memAlpha (ccpBaseLaw n) (ccpResetRate n m)| /
      ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m)) *
      (((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa using (tendsto_abs_memAlpha_ccpBaseLaw_div hm).mul hlog_div
  refine hmul.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact div_mul_cancel₀ _ (by positivity)

private lemma tendsto_succAttemptMean_div_memMean_ccp_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (ccpBaseLaw n)
        (ccpResetRate n m))) / memMean (ccpBaseLaw n) (ccpResetRate n m)) atTop (𝓝 0) := by
  have hp := tendsto_memSuccessProb_ccpBaseLaw_zero hm
  have hq0 : Tendsto (fun n : ℕ ↦ ccpResetRate n m) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (m : ℝ)))
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hadd).const_mul (m : ℝ)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by rw [ccpResetRate_apply]; ring
  have h1q : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ccpResetRate n m) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq0
  have hden : Tendsto (fun n : ℕ ↦ 1 - memSuccessProb (ccpBaseLaw n) (ccpResetRate n m))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hp
  have hα0 : Tendsto (fun n : ℕ ↦ memAlpha (ccpBaseLaw n) (ccpResetRate n m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_abs_memAlpha_ccpBaseLaw_zero hm).congr fun n ↦ by rw [Real.norm_eq_abs]
  have hrhs : Tendsto (fun n : ℕ ↦ (1 - ccpResetRate n m) *
      memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) /
      (1 - memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)) -
      memAlpha (ccpBaseLaw n) (ccpResetRate n m)) atTop (𝓝 0) := by
    simpa using ((h1q.mul hp).div hden one_ne_zero).sub hα0
  refine hrhs.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  let _ := isProbabilityMeasure_ccpBaseLaw n
  exact (succAttemptMean_div_memMean (ccpBaseLaw_singleton_zero hn)
    (ccpResetRate_mem_Ioo hn hm)).symm

/-- Reset-regime Kolmogorov convergence:
for fixed `m ≥ 1`, `d_K(W_n, Exp(1)) → 0` as `n → ∞`. -/
theorem tendsto_kolmogorovSmirnovDist_ccpCompletionLaw_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ kolmogorovSmirnovDist
      (normalizedCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)) (expMeasure 1))
      atTop (𝓝 0) := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (ccpBaseLaw n) := isProbabilityMeasure_ccpBaseLaw
  obtain ⟨_, _, hρ_bdd⟩ := eventually_failedSecondMomentRatio_ccpBaseLaw_le hm
  exact tendsto_kolmogorovSmirnovDist_normalizedCompletionLaw_zero_of_bdd
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ccpBaseLaw_singleton_zero hn)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ccpResetRate_mem_Ioo hn hm)
    (tendsto_memSuccessProb_ccpBaseLaw_zero hm) hρ_bdd
    (tendsto_succAttemptMean_div_memMean_ccp_zero hm)

/-- Reset-regime weak convergence: for fixed `m ≥ 1`,
`normalizedCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)` converges weakly in
`ProbabilityMeasure ℝ` to `expMeasure 1`. -/
theorem tendsto_normalizedCompletionLaw_ccpBaseLaw_expMeasure {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨normalizedCompletionLaw (ccpBaseLaw (n + 1)) (ccpResetRate (n + 1) m),
        let _ := isProbabilityMeasure_ccpBaseLaw (n + 1)
        isProbabilityMeasure_normalizedCompletionLaw
          (ccpBaseLaw_singleton_zero (by omega)) (ccpResetRate_mem_Ioo (by omega) hm)⟩)
      atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (ccpBaseLaw (n + 1)) := fun n ↦
    isProbabilityMeasure_ccpBaseLaw (n + 1)
  obtain ⟨C_m, _, hρ_bdd⟩ := eventually_failedSecondMomentRatio_ccpBaseLaw_le hm
  exact tendsto_normalizedCompletionLaw_expMeasure_of_bdd
    (fun n ↦ ccpBaseLaw_singleton_zero (by omega)) (fun n ↦ ccpResetRate_mem_Ioo (by omega) hm)
    ((tendsto_memSuccessProb_ccpBaseLaw_zero hm).comp (tendsto_add_atTop_nat 1))
    ((tendsto_add_atTop_nat 1).eventually hρ_bdd)
    ((tendsto_succAttemptMean_div_memMean_ccp_zero hm).comp (tendsto_add_atTop_nat 1))

/-- Reset-regime coefficient of variation convergence: for fixed
`m ≥ 1`, `Var(T_n) / E[T_n] ^ 2 → 1` as `n → ∞`. -/
theorem tendsto_coeffVar_ccpCompletionLaw_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ variance (fun t : ℕ ↦ (t : ℝ)) (ccpCompletionLaw n m) /
        (∫ t : ℕ, (t : ℝ) ∂(ccpCompletionLaw n m)) ^ 2) atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hC := tendsto_ccpBinom_div m
  have hc_atTop : Tendsto (fun n : ℕ ↦ (ccpBinom n m : ℝ)) atTop atTop :=
    (hC.pos_mul_atTop zero_lt_one (((tendsto_pow_atTop (by omega : m ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const hm_fac)).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        dsimp only; exact div_mul_cancel₀ _ (by positivity))
  have hrat_n : Tendsto (fun n : ℕ ↦ (ccpBinom n m : ℝ) / ((ccpBinom n m : ℝ) - 1))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (ccpBinom n m : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hc_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (ccpBinom n m : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using hsub.inv₀ (by norm_num)
    refine h2.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hc_gt : (1 : ℝ) < (ccpBinom n m : ℝ) := by exact_mod_cast one_lt_ccpBinom hn hm
    have hc_ne : (ccpBinom n m : ℝ) ≠ 0 := by linarith
    dsimp only; field_simp
  have ht2 : Tendsto (fun n : ℕ ↦ ccpSurvivalProb n m * (1 / ((ccpBinom n m : ℝ) - 1))) atTop
      (𝓝 0) := by
    have hc_inv : Tendsto (fun n : ℕ ↦ 1 / ((ccpBinom n m : ℝ) - 1)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (hc_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr fun n ↦ by
        dsimp [Function.comp_def]; rw [one_div, sub_eq_add_neg]
    simpa using (tendsto_ccpSurvivalProb_one m).mul hc_inv
  have hH_div_C : Tendsto (fun n : ℕ ↦ ccpHarmonic n m 1 / (ccpBinom n m : ℝ)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ m) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (r := (m : ℝ)) hm_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
        rw [Function.comp_apply, Real.rpow_natCast])
    have hC_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ)) / (ccpBinom n m : ℝ))
        atTop (𝓝 1) := by simpa using hC.inv₀ one_ne_zero
    have hmul : Tendsto (fun n : ℕ ↦ (ccpHarmonic n m 1 / Real.log (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ) ^ m) *
        (((n : ℝ) ^ m / (m.factorial : ℝ)) / (ccpBinom n m : ℝ)) * (m.factorial : ℝ))
        atTop (𝓝 0) := by
      simpa using (((tendsto_ccpHarmonic_div_log m).mul hlog_div).mul hC_inv).mul_const
        (m.factorial : ℝ)
    refine hmul.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_pos : (0 : ℝ) < (ccpBinom n m : ℝ) := Nat.cast_pos.mpr (one_le_ccpBinom n m)
    dsimp only; field_simp
  have ht3 : Tendsto (fun n : ℕ ↦ 2 * (m : ℝ) * (ccpHarmonic n m 1 / (ccpBinom n m : ℝ)) *
      ((ccpBinom n m : ℝ) / ((ccpBinom n m : ℝ) - 1)) ^ 2) atTop (𝓝 0) := by
    simpa [mul_assoc] using (hH_div_C.const_mul (2 * (m : ℝ))).mul (hrat_n.pow 2)
  have hcomb : Tendsto (fun n : ℕ ↦ (ccpBinom n m : ℝ) / ((ccpBinom n m : ℝ) - 1) +
      ccpSurvivalProb n m * (1 / ((ccpBinom n m : ℝ) - 1)) -
      2 * (m : ℝ) * (ccpHarmonic n m 1 / (ccpBinom n m : ℝ)) *
        ((ccpBinom n m : ℝ) / ((ccpBinom n m : ℝ) - 1)) ^ 2) atTop (𝓝 1) := by
    simpa using (hrat_n.add ht2).sub ht3
  refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hc_gt : (1 : ℝ) < (ccpBinom n m : ℝ) := by exact_mod_cast one_lt_ccpBinom hn hm
  have hc_ne : (ccpBinom n m : ℝ) ≠ 0 := by linarith
  have hc1_ne : (ccpBinom n m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hc_gt.ne'
  have hnm_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  dsimp only; rw [variance_ccpCompletionLaw hn hm, integral_ccpCompletionLaw hn hm,
    ccpSurvivalProb_apply]
  field_simp

private lemma memLp_and_moments_geom1Law_ccp {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun x : ℕ ↦ (x : ℝ)) 2 (geom1Law pStep) ∧
      ∫ x : ℕ, (x : ℝ) ∂(geom1Law pStep) = 1 / pStep ∧
      variance (fun x : ℕ ↦ (x : ℝ)) (geom1Law pStep) = (1 - pStep) / pStep ^ 2 := by
  let _ := isProbabilityMeasure_geom1Law pStep
  let p_ui : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one pStep
  have hp_coe : (p_ui : ℝ) = pStep := by
    dsimp [p_ui]; rw [Set.coe_projIcc, min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hp_ne : p_ui ≠ 0 := fun h0 ↦ hp.1.ne' (by rw [← hp_coe, h0]; rfl)
  have hcast : (geom1Law pStep).map (Nat.cast : ℕ → ℝ) =
      ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x + 1) := by
    rw [geom1Law_apply_eq, Measure.map_map .of_discrete .of_discrete,
      Measure.map_map (by fun_prop) .of_discrete]; congr 1; ext k; simp
  have hmem2 : MemLp (id : ℝ → ℝ) 2 ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)) := by
    rw [geometricMeasure_eq_negativeBinomialMeasure_one p_ui hp_ne]
    exact memLp_id_map_cast_negativeBinomialMeasure 2
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id .of_discrete).mp (by
      rw [hcast, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
      exact hmem2.add (memLp_const _)), ?_, ?_⟩
  · rw [← integral_map (f := fun y : ℝ ↦ y) .of_discrete aestronglyMeasurable_id,
      hcast, integral_map (f := fun y : ℝ ↦ y) (by fun_prop) aestronglyMeasurable_id]
    change (∫ x : ℝ, (id x + (1 : ℝ)) ∂((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ))) = 1 / pStep
    rw [integral_add (hmem2.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ x : ℝ, x ∂((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ))) + 1 = 1 / pStep
    rw [integral_id_map_cast_geometricMeasure, hp_coe]
    have hp0 : pStep ≠ 0 := hp.1.ne'; field_simp; ring
  · have hid1 : IdentDistrib (fun x : ℕ ↦ (x : ℝ)) (id : ℝ → ℝ)
        (geom1Law pStep) ((geom1Law pStep).map (Nat.cast : ℕ → ℝ)) :=
      ⟨Measurable.of_discrete.aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
    have hid2 : IdentDistrib (id : ℝ → ℝ) (fun x : ℝ ↦ x + 1)
        (((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x + 1))
        ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)) :=
      ⟨aemeasurable_id, (by fun_prop : Measurable fun x : ℝ ↦ x + 1).aemeasurable, by simp⟩
    rw [hid1.variance_eq, hcast, hid2.variance_eq,
      show (fun x : ℝ ↦ x + (1 : ℝ)) = fun x : ℝ ↦ id x + 1 from rfl,
      variance_add_const hmem2.aestronglyMeasurable 1, variance_id_map_cast_geometricMeasure,
        hp_coe]

private lemma memLp_and_moments_ccpBaseLawAux {n i : ℕ} (hi : i ≤ n) :
    MemLp (fun t : ℕ ↦ (t : ℝ)) 2 (ccpBaseLawAux n i) ∧
      ∫ t : ℕ, (t : ℝ) ∂(ccpBaseLawAux n i) =
        ∑ k ∈ Finset.range i, (n : ℝ) / ((n - k : ℕ) : ℝ) ∧
      variance (fun t : ℕ ↦ (t : ℝ)) (ccpBaseLawAux n i) =
        ∑ k ∈ Finset.range i, ((n : ℝ) * (k : ℝ)) / ((n - k : ℕ) : ℝ) ^ 2 := by
  induction i with
  | zero =>
    rw [ccpBaseLawAux_zero]; exact ⟨memLp_dirac (by norm_num), by simp, by simp [variance_dirac]⟩
  | succ i ih =>
    have hi_le : i ≤ n := Nat.le_of_succ_le hi
    obtain ⟨hm_l, hint_l, hvar_l⟩ := ih hi_le
    let _ := isProbabilityMeasure_ccpBaseLawAux n i
    let p_i : ℝ := ((n - i : ℕ) : ℝ) / (n : ℝ)
    let _ := isProbabilityMeasure_geom1Law p_i
    have hp_eq : p_i = ((n - i : ℕ) : ℝ) / (n : ℝ) := rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp1_dirac : i = 0 → geom1Law p_i = Measure.dirac 1 := fun hi0 ↦ by
      subst hi0
      rw [show p_i = 1 by rw [hp_eq]; simp [hn_pos.ne'], geom1Law_apply_eq,
        show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 by ext; simp,
        geometricMeasure_one, Measure.map_dirac' (by fun_prop)]
    have hmom_r : MemLp (fun x : ℕ ↦ (x : ℝ)) 2 (geom1Law p_i) ∧
        ∫ x : ℕ, (x : ℝ) ∂(geom1Law p_i) = (n : ℝ) / ((n - i : ℕ) : ℝ) ∧
        variance (fun x : ℕ ↦ (x : ℝ)) (geom1Law p_i) =
          ((n : ℝ) * (i : ℝ)) / ((n - i : ℕ) : ℝ) ^ 2 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [hp1_dirac rfl]; exact ⟨memLp_dirac (by norm_num), by simp [hn_pos.ne'],
          by simp [variance_dirac]⟩
      · have hpi_pos : 0 < p_i := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
        have hpi_lt : p_i < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : n - i < n))
        have hmom := memLp_and_moments_geom1Law_ccp ⟨hpi_pos, hpi_lt⟩
        refine ⟨hmom.1, by rw [hmom.2.1, hp_eq, one_div_div], ?_⟩
        rw [hmom.2.2, hp_eq, Nat.cast_sub hi_le]
        have hni_ne : (n : ℝ) - (i : ℝ) ≠ 0 := by
          have : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Nat.cast_sub hi_le] at this; exact this.ne'
        field_simp; ring
    obtain ⟨hm_r, hint_r, hvar_r⟩ := hmom_r
    let μl := ccpBaseLawAux n i; let μr := geom1Law p_i
    have hconv : ccpBaseLawAux n (i + 1) = (μl.prod μr).map (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
      rw [ccpBaseLawAux_succ, Measure.conv]
    have hm_sum : MemLp (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ)) 2 (μl.prod μr) :=
      (hm_l.comp_fst μr).add (hm_r.comp_snd μl)
    refine ⟨?_, ?_, ?_⟩
    · rw [hconv, memLp_map_measure_iff .of_discrete .of_discrete]
      exact hm_sum.ae_eq (ae_of_all _ fun p ↦ by simp)
    · rw [hconv, integral_map .of_discrete .of_discrete]
      have hadd : ∫ p : ℕ × ℕ, ((p.1 + p.2 : ℕ) : ℝ) ∂(μl.prod μr) =
          ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂(μl.prod μr) + ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂(μl.prod μr) := by
        simpa [Nat.cast_add] using integral_add ((hm_l.comp_fst μr).integrable one_le_two)
          ((hm_r.comp_snd μl).integrable one_le_two)
      have hl_int : ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂(μl.prod μr) = ∫ t : ℕ, (t : ℝ) ∂μl := by
        simpa [integral_const, probReal_univ, smul_eq_mul, mul_one] using
          integral_prod_mul (μ := μl) (ν := μr) (fun x : ℕ ↦ (x : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))
      have hr_int : ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂(μl.prod μr) = ∫ x : ℕ, (x : ℝ) ∂μr := by
        simpa [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_prod_mul (μ := μl) (ν := μr) (fun _ : ℕ ↦ (1 : ℝ)) (fun y : ℕ ↦ (y : ℝ))
      rw [hadd, hl_int, hr_int, hint_l, hint_r, Finset.sum_range_succ]
    · rw [hconv, variance_map (Measurable.of_discrete).aemeasurable
        (Measurable.of_discrete).aemeasurable, show ((fun t : ℕ ↦ (t : ℝ)) ∘
        fun p : ℕ × ℕ ↦ p.1 + p.2) = fun p ↦ (p.1 : ℝ) + (p.2 : ℝ) by ext p; simp,
        variance_add_prod hm_l hm_r, hvar_l, hvar_r, Finset.sum_range_succ]

/-- Exact mean of the classical (`m = 0`) coupon collector base time:
`E[T₀] = n * harmonic n`. -/
theorem integral_ccpBaseLaw (n : ℕ) :
    ∫ t : ℕ, (t : ℝ) ∂(ccpBaseLaw n) = (n : ℝ) * (harmonic n : ℝ) := by
  rw [ccpBaseLaw_def, (memLp_and_moments_ccpBaseLawAux le_rfl).2.1, harmonic_eq_sum_Icc]
  push_cast; rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [Finset.mul_sum]
    exact Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact ⟨n - j,
        Finset.mem_range.mpr (by omega), by omega⟩) fun k _ ↦ by simp [div_eq_mul_inv]

/-- Exact variance of the classical (`m = 0`) coupon collector base time:
`Var(T₀) = n ^ 2 * ∑ j ∈ Icc 1 n, 1 / j ^ 2 - n * harmonic n`. -/
theorem variance_ccpBaseLaw (n : ℕ) :
    variance (fun t : ℕ ↦ (t : ℝ)) (ccpBaseLaw n) =
      (n : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) -
        (n : ℝ) * (harmonic n : ℝ) := by
  rw [ccpBaseLaw_def, (memLp_and_moments_ccpBaseLawAux le_rfl).2.2, harmonic_eq_sum_Icc]
  push_cast
  have hbij : ∑ k ∈ Finset.range n, ((n : ℝ) * (k : ℝ)) / ((n - k : ℕ) : ℝ) ^ 2 =
      ∑ j ∈ Finset.Icc 1 n, ((n : ℝ) ^ 2 / (j : ℝ) ^ 2 - (n : ℝ) / (j : ℝ)) :=
    Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact ⟨n - j,
        Finset.mem_range.mpr (by omega), by omega⟩)
      fun k hk ↦ by
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hj_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk_eq : (k : ℝ) = (n : ℝ) - ((n - k : ℕ) : ℝ) := by
          have := Nat.add_sub_of_le hk_lt.le
          exact_mod_cast (by linarith : (k : ℤ) = (n : ℤ) - ((n - k : ℕ) : ℤ))
        rw [hk_eq]; field_simp
  rw [hbij, Finset.sum_sub_distrib,
    show ∑ x ∈ Finset.Icc 1 n, (n : ℝ) ^ 2 / (x : ℝ) ^ 2 =
      (n : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ x ∈ Finset.Icc 1 n, (n : ℝ) / (x : ℝ) =
      (n : ℝ) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]]

/-- Classical (`m = 0`) coefficient of variation vanishes:
`Var(T₀) / E[T₀] ^ 2 → 0` as `n → ∞`. -/
theorem tendsto_coeffVar_ccpBaseLaw_zero :
    Tendsto (fun n : ℕ ↦ variance (fun t : ℕ ↦ (t : ℝ)) (ccpBaseLaw n) /
        (∫ t : ℕ, (t : ℝ) ∂(ccpBaseLaw n)) ^ 2) atTop (𝓝 0) := by
  have hharm_div_log : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) :=
    (tendsto_ccpHarmonic_div_log 0).congr fun n ↦ by
      rw [ccpHarmonic_one_eq_sub, harmonic_zero, Rat.cast_zero, sub_zero, add_zero]
  have hharm_atTop : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop :=
    (hharm_div_log.pos_mul_atTop zero_lt_one tendsto_log_natCast).congr'
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ div_mul_cancel₀ _
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne')
  have hzeta_tend : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
    refine (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [Function.comp_def]; rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      add_zero]
    exact Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩) fun _ _ ↦ rfl
  have h1 : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) /
      (harmonic n : ℝ) ^ 2) atTop (𝓝 0) :=
    hzeta_tend.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hharm_atTop)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (harmonic n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hharm_atTop)
  have hcomb : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) /
      (harmonic n : ℝ) ^ 2 - ((n : ℝ) * (harmonic n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using h1.sub h2
  refine hcomb.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hh_pos : 0 < (harmonic n : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 1)))
    have hharm_le := log_add_one_le_harmonic n
    push_cast at hharm_le; linarith
  dsimp only; rw [variance_ccpBaseLaw, integral_ccpBaseLaw]; field_simp

end Papers.arxiv_2609_16566
