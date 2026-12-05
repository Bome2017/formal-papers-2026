module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28249.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence and Uniqueness of the Saddle Point for $h_q$

Existence, uniqueness, strict monotonicity, and boundary asymptotics of Hayman's tilted mean
`(hqSeries q).tiltedMean r = r * h'_q(r) / h_q(r)` on `(0, 1)` for `1 ≤ q`, together with
Lemma 3.5 (`lem:3.5`) of Dymowski's paper and the canonical saddle-point map `saddlePoint q α`.

## Main declarations

- `Papers.arxiv_2608_28249.hq_evalAt_eq_one_add_two_tsum`: real series expansion of
  `(hqSeries q).evalAt r`.
- `Papers.arxiv_2608_28249.hq_evalAt_ge_one`, `Papers.arxiv_2608_28249.hq_evalAt_pos`:
  positivity and lower bound `1 ≤ (hqSeries q).evalAt r` on `[0, 1)`.
- `Papers.arxiv_2608_28249.tiltedMean_hqSeries_strictMonoOn`,
  `Papers.arxiv_2608_28249.tiltedMean_hqSeries_continuousOn`,
  `Papers.arxiv_2608_28249.tiltedMean_pos_on_Ioo`: strict monotonicity, continuity, and
  positivity of `(hqSeries q).tiltedMean` on `(0, 1)`.
- `Papers.arxiv_2608_28249.tendsto_tiltedMean_hqSeries_nhdsGT_zero`,
  `Papers.arxiv_2608_28249.tendsto_tiltedMean_hqSeries_nhdsLT_one`: boundary limits `0` at `0⁺`
  and `∞` at `1⁻`.
- `Papers.arxiv_2608_28249.tiltedMean_hqSeries_eq_complex_ratio`: compatibility of
  `PowerSeries.tiltedMean` with `(r : ℂ) * deriv (hq q) r / hq q r`.
- `Papers.arxiv_2608_28249.existsUnique_saddlePoint_of_pos`,
  `Papers.arxiv_2608_28249.lem_3_5`, `Papers.arxiv_2608_28249.lem_3_5_complex`:
  existence and uniqueness of the saddle point `r ∈ (0, 1)` for `0 < α` (`lem:3.5` for `q ≥ 2`,
  `0 < α < 1`).
- `Papers.arxiv_2608_28249.saddlePoint`: canonical choice of the unique saddle point in `(0, 1)`
  with `saddlePoint_mem_Ioo`, `tiltedMean_saddlePoint`, `saddlePoint_eq_of_tiltedMean_eq`,
  `saddlePoint_strictMonoOn`, and `hq_saddlePoint_complex_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`), Section 3
(lines 255–285): `\label{lem:3.5}`.

## Formalization Notes

None in this module; formalized under standard Lean axioms.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators PowerSeries

namespace Papers.arxiv_2608_28249

/-! ### 1. Real Evaluation, Positivity, Monotonicity, and Continuity of `tiltedMean` -/

section RealSeries

/-- Real series expansion `(hqSeries q).evalAt r = 1 + 2 * ∑' k, r ^ ((k + 1) ^ q)` for `1 ≤ q`
and `|r| < 1`. -/
theorem hq_evalAt_eq_one_add_two_tsum {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr : |r| < 1) :
    (hqSeries q).evalAt r = 1 + 2 * ∑' k : ℕ, r ^ ((k + 1) ^ q) := by
  have hz : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr
  have h := hq_eq_one_add_two_tsum hq1 hz
  rw [hq_def, PowerSeries.evalAt_complex_ofReal] at h
  have hcast : ∑' k : ℕ, (r : ℂ) ^ ((k + 1) ^ q) =
      ((∑' k : ℕ, r ^ ((k + 1) ^ q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast
    rfl
  rw [hcast] at h
  exact_mod_cast h

/-- Lower bound `1 ≤ (hqSeries q).evalAt r` for `1 ≤ q` and `0 ≤ r < 1`. -/
theorem hq_evalAt_ge_one {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ (hqSeries q).evalAt r := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  rw [hq_evalAt_eq_one_add_two_tsum hq1 hr]
  have htsum : 0 ≤ ∑' k : ℕ, r ^ ((k + 1) ^ q) :=
    tsum_nonneg fun k ↦ pow_nonneg hr0 _
  linarith

/-- Strict positivity `0 < (hqSeries q).evalAt r` for `1 ≤ q` and `0 ≤ r < 1`. -/
theorem hq_evalAt_pos {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (hqSeries q).evalAt r :=
  zero_lt_one.trans_le (hq_evalAt_ge_one hq1 hr0 hr1)

/-- Nonvanishing of `hq q (r : ℂ)` for `1 ≤ q` and `0 ≤ r < 1`. -/
theorem hq_ofReal_ne_zero {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    hq q (r : ℂ) ≠ 0 := by
  rw [hq_def, PowerSeries.evalAt_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (hq_evalAt_pos hq1 hr0 hr1).ne'

/-- Lower bound `2 ≤ (d⁄dX (hqSeries q)).evalAt r` for `1 ≤ q` and `0 ≤ r < 1`. -/
theorem two_le_evalAt_derivative_hqSeries {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    2 ≤ (d⁄dX (hqSeries q)).evalAt r := by
  have hle := PowerSeries.coeff_mul_pow_le_evalAt (hqSeries_onOpenDisc q).derivative hr0 hr1 0
  simpa [PowerSeries.coeff_derivative, coeff_one_hqSeries hq1] using hle

/-- Strict positivity of `(hqSeries q).tiltedMean` on `(0, 1)` for `1 ≤ q`. -/
theorem tiltedMean_pos_on_Ioo {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (hqSeries q).tiltedMean r := by
  rw [PowerSeries.tiltedMean_def]
  have hden : 0 < (hqSeries q).evalAt r := hq_evalAt_pos hq1 hr.1.le hr.2
  have hderiv : 2 ≤ (d⁄dX (hqSeries q)).evalAt r :=
    two_le_evalAt_derivative_hqSeries hq1 hr.1.le hr.2
  exact div_pos (mul_pos hr.1 (by linarith)) hden

/-- Strict monotonicity of `(hqSeries q).tiltedMean` on `(0, 1)` for `1 ≤ q`. -/
theorem tiltedMean_hqSeries_strictMonoOn {q : ℕ} (hq1 : 1 ≤ q) :
    StrictMonoOn (hqSeries q).tiltedMean (Set.Ioo (0 : ℝ) 1) := by
  have : PowerSeries.HasTwoPosCoeffs (hqSeries q) := hasTwoPosCoeffs_hqSeries hq1
  exact PowerSeries.strictMonoOn_tiltedMean (hqSeries_onOpenDisc q)

/-- Differentiability of `(hqSeries q).tiltedMean` on `(0, 1)` with derivative
`tiltedVar r / r`. -/
theorem hasDerivAt_tiltedMean_hqSeries {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (hqSeries q).tiltedMean ((hqSeries q).tiltedVar r / r) r := by
  have : PowerSeries.HasTwoPosCoeffs (hqSeries q) := hasTwoPosCoeffs_hqSeries hq1
  exact PowerSeries.hasDerivAt_tiltedMean (hqSeries_onOpenDisc q) hr.1 hr.2
    (PowerSeries.evalAt_pos_of_hasTwoPosCoeffs (hqSeries_onOpenDisc q) hr.1 hr.2).ne'

/-- Continuity of `(hqSeries q).tiltedMean` on `(0, 1)` for `1 ≤ q`. -/
theorem tiltedMean_hqSeries_continuousOn {q : ℕ} (hq1 : 1 ≤ q) :
    ContinuousOn (hqSeries q).tiltedMean (Set.Ioo (0 : ℝ) 1) :=
  fun _ hr ↦ (hasDerivAt_tiltedMean_hqSeries hq1 hr).continuousAt.continuousWithinAt

end RealSeries

/-! ### 2. Boundary Limits at `0⁺` and `1⁻` and Complex Ratio Compatibility -/

section LimitsAndComplex

private lemma hasSum_hqSeries_nat {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℝ) else 2) * r ^ (k ^ q))
      ((hqSeries q).evalAt r) := by
  have hz : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr
  have hc := Complex.reCLM.hasSum (hasSum_hq_nat hq1 hz)
  have hre : Complex.reCLM (hq q (r : ℂ)) = (hqSeries q).evalAt r := by
    rw [Complex.reCLM_apply, hq_def, PowerSeries.evalAt_complex_ofReal, Complex.ofReal_re]
  rw [hre] at hc
  classical
  refine hc.congr_fun fun k ↦ ?_
  rw [Complex.reCLM_apply]
  split_ifs <;> simp [← Complex.ofReal_pow]

private lemma hasSum_deriv_hqSeries_nat {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ q * ((if k = 0 then (1 : ℝ) else 2) * r ^ (k ^ q)))
      (r * (d⁄dX (hqSeries q)).evalAt r) := by
  have hsum := (hqSeries_onOpenDisc q).hasSum_mul_evalAt_derivative hr
  have hinj : Function.Injective (fun k : ℕ ↦ k ^ q) :=
    fun _ _ hab ↦ Nat.pow_left_injective (by omega : q ≠ 0) hab
  have hpull : HasSum (fun k : ℕ ↦ ((k ^ q : ℕ) : ℝ) *
      PowerSeries.coeff (k ^ q) (hqSeries q) * r ^ (k ^ q))
      (r * (d⁄dX (hqSeries q)).evalAt r) := by
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mpr hsum
    have h0 : hqCoeff q n = 0 := hqCoeff_eq_zero_of_not_pow hq1 (by simpa using hn)
    simp [coeff_hqSeries, h0]
  refine hpull.congr_fun fun k ↦ ?_
  rw [coeff_hqSeries, hqCoeff_pow q k hq1]
  push_cast
  split_ifs <;> ring

/-- Right-hand limit at zero: `(hqSeries q).tiltedMean r → 0` as `r → 0⁺`. -/
theorem tendsto_tiltedMean_hqSeries_nhdsGT_zero {q : ℕ} (hq1 : 1 ≤ q) :
    Tendsto (hqSeries q).tiltedMean (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C : ℝ := (d⁄dX (hqSeries q)).evalAt (1 / 2)
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 ≤ (hqSeries q).tiltedMean r ∧ (hqSeries q).tiltedMean r ≤ r * C := by
    filter_upwards [hIoo] with r hr
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    refine ⟨(tiltedMean_pos_on_Ioo hq1 ⟨hr.1, hr1⟩).le, ?_⟩
    have hden : 1 ≤ (hqSeries q).evalAt r := hq_evalAt_ge_one hq1 hr.1.le hr1
    have hd_nonneg : 0 ≤ (d⁄dX (hqSeries q)).evalAt r :=
      PowerSeries.evalAt_nonneg (hqSeries_onOpenDisc q).derivative hr.1.le hr1
    have hd_mono : (d⁄dX (hqSeries q)).evalAt r ≤ C :=
      PowerSeries.evalAt_mono (hqSeries_onOpenDisc q).derivative hr.1.le hr.2.le (by norm_num)
    rw [PowerSeries.tiltedMean_def, mul_div_assoc]
    calc
      r * ((d⁄dX (hqSeries q)).evalAt r / (hqSeries q).evalAt r)
          ≤ r * ((d⁄dX (hqSeries q)).evalAt r / 1) := by
            gcongr
            exact hr.1.le
      _ = r * (d⁄dX (hqSeries q)).evalAt r := by rw [div_one]
      _ ≤ r * C := mul_le_mul_of_nonneg_left hd_mono hr.1.le
  have hlim : Tendsto (fun r : ℝ ↦ r * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    simpa only [zero_mul] using (hid.mono_left nhdsWithin_le_nhds).mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Left-hand limit at one: `(hqSeries q).tiltedMean r → ∞` as `r → 1⁻`. -/
theorem tendsto_tiltedMean_hqSeries_nhdsLT_one {q : ℕ} (hq1 : 1 ≤ q) :
    Tendsto (hqSeries q).tiltedMean (𝓝[<] (1 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set K : ℕ := Nat.ceil (2 * max M 0 + 2)
  have hK_real : 2 * max M 0 + 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pow : (K + 1 : ℝ) ≤ (K + 1 : ℝ) ^ q := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (K + 1 : ℝ)) hq1
  have hM_bound : M < (K + 1 : ℝ) ^ q / 2 := by
    have hM0 : M ≤ max M 0 := le_max_left M 0
    linarith
  let F : ℝ → ℝ := fun r ↦ ∑ j ∈ Finset.range (K + 1), 2 * r ^ ((j + (K + 1)) ^ q)
  have hF_cont : Continuous F := by fun_prop
  have hF1 : F 1 = 2 * (K : ℝ) + 2 := by
    simp [F]
    ring
  have hF_tend : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (2 * (K : ℝ) + 2)) := by
    rw [← hF1]
    exact hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 2 * (K : ℝ) + 1 < F r :=
    hF_tend.eventually (lt_mem_nhds (by linarith))
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  classical
  filter_upwards [hIoo, hF_ev] with r hr hFr
  rcases hr with ⟨hr0, hr1⟩
  have hr_abs : |r| < 1 := by rwa [abs_of_pos hr0]
  let a : ℕ → ℝ := fun k ↦ (if k = 0 then (1 : ℝ) else 2) * r ^ (k ^ q)
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) ^ q * a k
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp only [a]
    split_ifs <;> positivity
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) q) (ha_nonneg k)
  have ha_sum : Summable a := (hasSum_hqSeries_nat hq1 hr_abs).summable
  have hb_sum : Summable b := (hasSum_deriv_hqSeries_nat hq1 hr_abs).summable
  have ha_eq : (hqSeries q).evalAt r =
      (∑ k ∈ Finset.range (K + 1), a k) + ∑' k : ℕ, a (k + (K + 1)) := by
    rw [← (hasSum_hqSeries_nat hq1 hr_abs).tsum_eq]
    exact (ha_sum.sum_add_tsum_nat_add (K + 1)).symm
  have hS_le : ∑ k ∈ Finset.range (K + 1), a k ≤ 2 * (K : ℝ) + 1 := by
    rw [Finset.sum_range_succ']
    have ha0 : a 0 = 1 := by simp [a, Nat.zero_pow (by omega : 0 < q)]
    have hsum_tail : ∑ k ∈ Finset.range K, a (k + 1) ≤ ∑ _k ∈ Finset.range K, (2 : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpow_le : r ^ ((k + 1) ^ q) ≤ 1 := pow_le_one₀ hr0.le hr1.le
      dsimp only [a]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
      linarith
    rw [ha0]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_tail
    linarith
  have ha_shift : Summable (fun k : ℕ ↦ a (k + (K + 1))) :=
    (summable_nat_add_iff (K + 1)).mpr ha_sum
  have hF_le_T : F r ≤ ∑' k : ℕ, a (k + (K + 1)) := by
    have hF_eq : F r = ∑ j ∈ Finset.range (K + 1), a (j + (K + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    rw [hF_eq]
    exact ha_shift.sum_le_tsum (Finset.range (K + 1)) fun j _ ↦ ha_nonneg (j + (K + 1))
  set T : ℝ := ∑' k : ℕ, a (k + (K + 1))
  have hT_pos : 0 < T := by linarith
  have hS_le_T : ∑ k ∈ Finset.range (K + 1), a k ≤ T := by linarith
  have heval_le : (hqSeries q).evalAt r ≤ 2 * T := by linarith
  have hb_shift : Summable (fun k : ℕ ↦ b (k + (K + 1))) :=
    (summable_nat_add_iff (K + 1)).mpr hb_sum
  have hderiv_ge : ∑' k : ℕ, b (k + (K + 1)) ≤ r * (d⁄dX (hqSeries q)).evalAt r := by
    rw [← (hasSum_deriv_hqSeries_nat hq1 hr_abs).tsum_eq,
      ← hb_sum.sum_add_tsum_nat_add (K + 1)]
    have hfin_nonneg : 0 ≤ ∑ k ∈ Finset.range (K + 1), b k :=
      Finset.sum_nonneg fun k _ ↦ hb_nonneg k
    linarith
  have htail_ge : (K + 1 : ℝ) ^ q * T ≤ ∑' k : ℕ, b (k + (K + 1)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (ha_shift.mul_left _) hb_shift
    have hbase : (K + 1 : ℝ) ≤ ((k + (K + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpow : (K + 1 : ℝ) ^ q ≤ ((k + (K + 1) : ℕ) : ℝ) ^ q :=
      pow_le_pow_left₀ (by positivity) hbase q
    exact mul_le_mul_of_nonneg_right hpow (ha_nonneg (k + (K + 1)))
  have hnum_ge : (K + 1 : ℝ) ^ q * T ≤ r * (d⁄dX (hqSeries q)).evalAt r :=
    htail_ge.trans hderiv_ge
  have hden_pos : 0 < (hqSeries q).evalAt r := hq_evalAt_pos hq1 hr0.le hr1
  have hratio : (K + 1 : ℝ) ^ q / 2 ≤ (hqSeries q).tiltedMean r := by
    have h1 : (K + 1 : ℝ) ^ q / 2 = ((K + 1 : ℝ) ^ q * T) / (2 * T) := by
      have hT_ne : T ≠ 0 := hT_pos.ne'
      field_simp
    have hnum_nonneg : 0 ≤ r * (d⁄dX (hqSeries q)).evalAt r :=
      (mul_nonneg (by positivity) hT_pos.le).trans hnum_ge
    rw [h1, PowerSeries.tiltedMean_def]
    exact div_le_div₀ hnum_nonneg hnum_ge hden_pos heval_le
  exact hM_bound.le.trans hratio

/-- Compatibility of `(hqSeries q).tiltedMean r` with the complex logarithmic derivative
`(r : ℂ) * deriv (hq q) (r : ℂ) / hq q (r : ℂ)` for `|r| < 1`. -/
theorem tiltedMean_hqSeries_eq_complex_ratio {q : ℕ} {r : ℝ} (hr : |r| < 1) :
    ((hqSeries q).tiltedMean r : ℂ) = (r : ℂ) * deriv (hq q) (r : ℂ) / hq q (r : ℂ) := by
  have hz : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr
  have hderiv : deriv (hq q) (r : ℂ) = (((d⁄dX (hqSeries q)).evalAt r : ℝ) : ℂ) := by
    rw [(hasDerivAt_hq q hz).deriv, PowerSeries.evalAt_complex_ofReal]
  have hval : hq q (r : ℂ) = (((hqSeries q).evalAt r : ℝ) : ℂ) := by
    rw [hq_def, PowerSeries.evalAt_complex_ofReal]
  rw [PowerSeries.tiltedMean_def, hderiv, hval]
  push_cast
  rfl

end LimitsAndComplex

/-! ### 3. Lemma 3.5 and Canonical `saddlePoint` -/

section SaddlePoint

/-- Existence and uniqueness of the saddle point `r ∈ (0, 1)` solving
`(hqSeries q).tiltedMean r = α` for every `1 ≤ q` and `0 < α`. -/
theorem existsUnique_saddlePoint_of_pos {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ (hqSeries q).tiltedMean r = α := by
  have hIoo_gt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have h_low_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ∈ Set.Ioo (0 : ℝ) 1 ∧ (hqSeries q).tiltedMean r < α :=
    hIoo_gt.and ((tendsto_tiltedMean_hqSeries_nhdsGT_zero hq1).eventually (gt_mem_nhds hα))
  obtain ⟨a, ha_mem, ha_lt⟩ := h_low_ev.exists
  have hIoo_lt : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have h_high_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      r ∈ Set.Ioo (0 : ℝ) 1 ∧ α < (hqSeries q).tiltedMean r :=
    hIoo_lt.and ((tendsto_tiltedMean_hqSeries_nhdsLT_one hq1).eventually (eventually_gt_atTop α))
  obtain ⟨b, hb_mem, hb_gt⟩ := h_high_ev.exists
  have hab : a ≤ b := by
    by_contra hba
    push Not at hba
    have hmono := (tiltedMean_hqSeries_strictMonoOn hq1) hb_mem ha_mem hba
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  have hcont : ContinuousOn (hqSeries q).tiltedMean (Set.Icc a b) :=
    (tiltedMean_hqSeries_continuousOn hq1).mono hsub
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  refine ⟨r, ⟨hsub hr_icc, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ ?_⟩
  have : PowerSeries.HasTwoPosCoeffs (hqSeries q) := hasTwoPosCoeffs_hqSeries hq1
  exact PowerSeries.eq_of_tiltedMean_eq (hqSeries_onOpenDisc q) hr'_mem (hsub hr_icc) hr'_eq hr_eq

/-- **Lemma 3.5** (`\label{lem:3.5}`, tilted-mean formulation): for every `q ≥ 2` and `0 < α < 1`,
there exists a unique `r ∈ (0, 1)` satisfying `(hqSeries q).tiltedMean r = α`. -/
theorem lem_3_5 {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ (hqSeries q).tiltedMean r = α :=
  existsUnique_saddlePoint_of_pos (by omega : 1 ≤ q) hα0

/-- **Lemma 3.5** (`\label{lem:3.5}`, complex derivative formulation): for every `q ≥ 2` and
`0 < α < 1`, there exists a unique `r ∈ (0, 1)` satisfying
`(r : ℂ) * deriv (hq q) (r : ℂ) / hq q (r : ℂ) = (α : ℂ)`. -/
theorem lem_3_5_complex {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧
      (r : ℂ) * deriv (hq q) (r : ℂ) / hq q (r : ℂ) = (α : ℂ) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨r, ⟨hr_mem, hr_eq⟩, huniq⟩ := existsUnique_saddlePoint_of_pos hq1 hα0
  refine ⟨r, ⟨hr_mem, ?_⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ huniq r' ⟨hr'_mem, ?_⟩⟩
  · have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr_mem.1], hr_mem.2⟩
    rw [← tiltedMean_hqSeries_eq_complex_ratio hr_abs, hr_eq]
  · have hr'_abs : |r'| < 1 := abs_lt.mpr ⟨by linarith [hr'_mem.1], hr'_mem.2⟩
    rw [← tiltedMean_hqSeries_eq_complex_ratio hr'_abs] at hr'_eq
    exact Complex.ofReal_inj.mp hr'_eq

/-- Canonical saddle-point function `r_q(α)` returning the unique solution `r ∈ (0, 1)` to
`r * h'_q(r) / h_q(r) = α` when `1 ≤ q` and `0 < α`, and `0` outside that domain. -/
noncomputable def saddlePoint (q : ℕ) (α : ℝ) : ℝ :=
  @dite ℝ (1 ≤ q ∧ 0 < α) (Classical.dec _)
    (fun h ↦ Classical.choose (existsUnique_saddlePoint_of_pos h.1 h.2).exists)
    (fun _ ↦ 0)

/-- Definitional unfolding of `saddlePoint`. -/
theorem saddlePoint_def (q : ℕ) (α : ℝ) :
    saddlePoint q α =
      @dite ℝ (1 ≤ q ∧ 0 < α) (Classical.dec _)
        (fun h ↦ Classical.choose (existsUnique_saddlePoint_of_pos h.1 h.2).exists)
        (fun _ ↦ 0) := by
  rfl

/-- Default value of `saddlePoint` outside its intended domain `1 ≤ q ∧ 0 < α`. -/
theorem saddlePoint_of_not {q : ℕ} {α : ℝ} (h : ¬(1 ≤ q ∧ 0 < α)) :
    saddlePoint q α = 0 := by
  rw [saddlePoint_def]
  exact dite_eq_right h

/-- Defining specification of `saddlePoint q α` when `1 ≤ q` and `0 < α`:
`saddlePoint q α ∈ Set.Ioo 0 1` and `(hqSeries q).tiltedMean (saddlePoint q α) = α`. -/
theorem saddlePoint_spec {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    saddlePoint q α ∈ Set.Ioo (0 : ℝ) 1 ∧ (hqSeries q).tiltedMean (saddlePoint q α) = α := by
  rw [saddlePoint_def, dite_eq_left ⟨hq1, hα⟩]
  exact Classical.choose_spec (existsUnique_saddlePoint_of_pos hq1 hα).exists

/-- The canonical saddle point `saddlePoint q α` lies in `(0, 1)` for `1 ≤ q` and `0 < α`. -/
theorem saddlePoint_mem_Ioo {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    saddlePoint q α ∈ Set.Ioo (0 : ℝ) 1 :=
  (saddlePoint_spec hq1 hα).1

/-- Positivity `0 < saddlePoint q α` for `1 ≤ q` and `0 < α`. -/
theorem saddlePoint_pos {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    0 < saddlePoint q α :=
  (saddlePoint_mem_Ioo hq1 hα).1

/-- Upper bound `saddlePoint q α < 1` for `1 ≤ q` and `0 < α`. -/
theorem saddlePoint_lt_one {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    saddlePoint q α < 1 :=
  (saddlePoint_mem_Ioo hq1 hα).2

/-- Defining saddle-point equation `(hqSeries q).tiltedMean (saddlePoint q α) = α` for
`1 ≤ q` and `0 < α`. -/
@[simp, grind =]
theorem tiltedMean_saddlePoint {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    (hqSeries q).tiltedMean (saddlePoint q α) = α :=
  (saddlePoint_spec hq1 hα).2

/-- Uniqueness characterization: any `r ∈ (0, 1)` solving `(hqSeries q).tiltedMean r = α`
equals `saddlePoint q α`. -/
theorem saddlePoint_eq_of_tiltedMean_eq {q : ℕ} (hq1 : 1 ≤ q) {α r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : (hqSeries q).tiltedMean r = α) :
    r = saddlePoint q α := by
  have hα : 0 < α := h ▸ tiltedMean_pos_on_Ioo hq1 hr
  have : PowerSeries.HasTwoPosCoeffs (hqSeries q) := hasTwoPosCoeffs_hqSeries hq1
  exact PowerSeries.eq_of_tiltedMean_eq (hqSeries_onOpenDisc q) hr
    (saddlePoint_mem_Ioo hq1 hα) h (tiltedMean_saddlePoint hq1 hα)

/-- Left-inverse identity for `saddlePoint`: `saddlePoint q ((hqSeries q).tiltedMean r) = r` for
`1 ≤ q` and `r ∈ (0, 1)`. -/
@[simp, grind =]
theorem saddlePoint_tiltedMean {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    saddlePoint q ((hqSeries q).tiltedMean r) = r :=
  (saddlePoint_eq_of_tiltedMean_eq hq1 hr rfl).symm

/-- Strict monotonicity of `saddlePoint q` on `(0, ∞)` for `1 ≤ q`. -/
theorem saddlePoint_strictMonoOn {q : ℕ} (hq1 : 1 ≤ q) :
    StrictMonoOn (saddlePoint q) (Set.Ioi (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  by_contra hle
  push Not at hle
  have hmem₁ := saddlePoint_mem_Ioo hq1 hα₁
  have hmem₂ := saddlePoint_mem_Ioo hq1 hα₂
  have hmono : (hqSeries q).tiltedMean (saddlePoint q α₂) ≤
      (hqSeries q).tiltedMean (saddlePoint q α₁) :=
    (tiltedMean_hqSeries_strictMonoOn hq1).monotoneOn hmem₂ hmem₁ hle
  rw [tiltedMean_saddlePoint hq1 hα₂, tiltedMean_saddlePoint hq1 hα₁] at hmono
  linarith

/-- Complex logarithmic derivative equation at the saddle point:
`(saddlePoint q α : ℂ) * deriv (hq q) (saddlePoint q α) / hq q (saddlePoint q α) = (α : ℂ)`
for `1 ≤ q` and `0 < α`. -/
theorem hq_saddlePoint_complex_eq {q : ℕ} (hq1 : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    (saddlePoint q α : ℂ) * deriv (hq q) (saddlePoint q α) / hq q (saddlePoint q α) =
      (α : ℂ) := by
  have hmem := saddlePoint_mem_Ioo hq1 hα
  have hr_abs : |saddlePoint q α| < 1 := abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
  rw [← tiltedMean_hqSeries_eq_complex_ratio hr_abs, tiltedMean_saddlePoint hq1 hα]

end SaddlePoint

end Papers.arxiv_2608_28249
