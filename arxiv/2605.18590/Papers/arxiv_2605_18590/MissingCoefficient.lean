module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Nunokawa, Janusz Sokół, "On
   starlikeness of $p$-valent analytic functions", arXiv:2605.18590,
   https://arxiv.org/abs/2605.18590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.18590/README.md.
-/

public import Papers.arxiv_2605_18590.ArgSequence

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Missing-Coefficient Argument Criterion, Remark 3, and Errata Counterexamples

This module formalizes the missing-coefficient angular bound of Theorem 2.6 (`\label{t5}`) in both
its rotation-invariant form (valid for all nonzero `a s`) and its repaired form for positive real
`a s`, the corrected Remark 3 special case (`s = 2`, `δ = √3 / 3`) together with a proof of the
arithmetic discrepancy in the printed Remark 3 bound, and explicit holomorphic counterexamples on
`Metric.ball (0 : ℂ) 1` witnessing the two mathematical errata in Lemma 1.3 (`\label{l3}`) and
Theorem 2.6 (`\label{t5}`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.18590».theorem_t5_div`: sharp rotation-invariant form of Theorem 2.6 valid
  for every `a s ≠ 0`.
- `Papers.«arxiv-2605.18590».theorem_t5_repaired`: repaired Theorem 2.6 under the positivity
  condition `0 < (a s).re ∧ (a s).im = 0`.
- `Papers.«arxiv-2605.18590».remark3_repaired`,
  `Papers.«arxiv-2605.18590».remark3_typo_strict_lt`: corrected Remark 3 specialization at
  `s = 2`, `δ = √3 / 3`, and verification that the printed coefficient `(2 + √3) / 6` is strictly
  smaller than `(1 + 2 √3) / 6`.
- `Papers.«arxiv-2605.18590».lemma_l3_counterexample`: explicit holomorphic counterexample in
  $\mathcal{A}_2$ to the stated Lemma 1.3 implication.
- `Papers.«arxiv-2605.18590».theorem_t5_counterexample`: explicit holomorphic counterexample on
  `Metric.ball (0 : ℂ) 1` showing that Theorem 2.6 fails for complex `a s ≠ 0` without a phase
  normalization on `a s`.

## Source correspondence

In `MN_JS96.tex` (`arXiv:2605.18590`):

- Theorem 2.6 (`\label{t5}`, lines 640–658): `theorem_t5_div`, `theorem_t5_repaired`,
  `theorem_t5_counterexample`.
- Remark 3 (lines 757–773): `remark3_repaired`, `remark3_typo_strict_lt`.
- Lemma 1.3 (`\label{l3}`, lines 149–164): `lemma_l3_counterexample`.

## Formalization notes

- Lemma 1.3 (`\label{l3}`) is false as stated (`lemma_l3_counterexample`).
- Theorem 2.6 (`\label{t5}`) omits a phase/positivity hypothesis on `a s`
  (`theorem_t5_counterexample`, repaired in `theorem_t5_div` and `theorem_t5_repaired`).
- Remark 3 (line 771) prints `(2 + √3) π / 6` instead of `(1 + 2 √3) π / 6`
  (`remark3_repaired`, `remark3_typo_strict_lt`).
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_2605_18590

/-! ### Power-series coefficient identity and Theorem 2.6 -/

section TheoremT5

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball 0 1)
  | 0 => hf
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_ball hf n).deriv isOpen_ball

private lemma coeff_eq_zero_of_hasSum_zero {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) 0) :
    ∀ m : ℕ, c m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hshift : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ c (k + m) * z ^ (k + m)) 0 := fun z hz ↦ by
      have h0 : ∑ i ∈ Finset.range m, c i * z ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      simpa [h0] using (hasSum_nat_add_iff' m).mpr (hsum z hz)
    have hdiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        HasSum (fun k : ℕ ↦ c (k + m) * z ^ k) 0 := fun z hz hz0 ↦ by
      have h := (hshift z hz).div_const (z ^ m)
      rw [zero_div] at h
      exact h.congr_fun fun k ↦ by
        rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero m hz0)]
    have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hhalf_tail : HasSum (fun k : ℕ ↦ c (k + 1 + m) * ((1 / 2 : ℝ) : ℂ) ^ (k + 1)) (-c m) := by
      simpa [Finset.sum_range_one, add_assoc, add_comm, add_left_comm] using
        (hasSum_nat_add_iff' 1).mpr (hdiv _ hhalf_mem (by norm_num))
    have hsumm_half :
        Summable (fun k : ℕ ↦ ‖c (k + 1 + m) * ((1 / 2 : ℝ) : ℂ) ^ (k + 1)‖) :=
      hhalf_tail.summable.norm
    set M : ℝ := ∑' k : ℕ, ‖c (k + 1 + m) * ((1 / 2 : ℝ) : ℂ) ^ (k + 1)‖
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun _ ↦ norm_nonneg _
    have hbound : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ‖c m‖ ≤ 2 * r * M := fun r hr0 hr1 ↦ by
      have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; linarith
      have htail : HasSum (fun k : ℕ ↦ c (k + 1 + m) * (r : ℂ) ^ (k + 1)) (-c m) := by
        simpa [Finset.sum_range_one, add_assoc, add_comm, add_left_comm] using
          (hasSum_nat_add_iff' 1).mpr (hdiv _ hr_mem (Complex.ofReal_ne_zero.mpr hr0.ne'))
      have hle : ∀ k : ℕ, ‖c (k + 1 + m) * (r : ℂ) ^ (k + 1)‖ ≤
          (2 * r) * ‖c (k + 1 + m) * ((1 / 2 : ℝ) : ℂ) ^ (k + 1)‖ := fun k ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          norm_mul, norm_pow, show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num]
        have hpow : r ^ (k + 1) ≤ (2 * r) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ', pow_succ']
          have h1 : (2 * r) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = r * (1 / 2 : ℝ) ^ k := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr1 k) hr0.le
        linarith [mul_le_mul_of_nonneg_left hpow (norm_nonneg (c (k + 1 + m)))]
      have hns : Summable (fun k : ℕ ↦ ‖c (k + 1 + m) * (r : ℂ) ^ (k + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hsumm_half.mul_left _)
      calc ‖c m‖ = ‖-c m‖ := (norm_neg _).symm
        _ = ‖∑' k : ℕ, c (k + 1 + m) * (r : ℂ) ^ (k + 1)‖ := by rw [htail.tsum_eq]
        _ ≤ ∑' k : ℕ, ‖c (k + 1 + m) * (r : ℂ) ^ (k + 1)‖ := norm_tsum_le_tsum_norm hns
        _ ≤ ∑' k : ℕ, (2 * r) * ‖c (k + 1 + m) * ((1 / 2 : ℝ) : ℂ) ^ (k + 1)‖ :=
          hns.tsum_le_tsum hle (hsumm_half.mul_left _)
        _ = 2 * r * M := tsum_mul_left
    by_contra hne
    have hpos : 0 < ‖c m‖ := norm_pos_iff.mpr hne
    set r : ℝ := min (1 / 2) (‖c m‖ / (4 * (M + 1)))
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hle := hbound r hr0 (min_le_left _ _)
    have hr2 : r ≤ ‖c m‖ / (4 * (M + 1)) := min_le_right _ _
    have hmul : 2 * r * M ≤ ‖c m‖ / 2 := by
      have h1 : 2 * r * M ≤ 2 * (‖c m‖ / (4 * (M + 1))) * M := by gcongr
      have h2 : 2 * (‖c m‖ / (4 * (M + 1))) * M = (‖c m‖ / 2) * (M / (M + 1)) := by
        field_simp [(by linarith : M + 1 ≠ 0)]; ring
      have h3 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    linarith

private lemma iteratedDeriv_zero_eq_factorial_mul_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (f z)) :
    ∀ n : ℕ, 1 ≤ n → iteratedDeriv n f 0 = (n ! : ℂ) * a n := by
  let b : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a n
  let c : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 - b n
  have hcz : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) 0 := fun z hz ↦ by
    have ht : HasSum (fun n : ℕ ↦ ((n ! : ℂ)⁻¹ * iteratedDeriv n f 0) * z ^ n) (f z) :=
      (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ by
        simp only [sub_zero, smul_eq_mul]; ring
    have hb : HasSum (fun n : ℕ ↦ b n * z ^ n) (f z) :=
      (hasSum_nat_add_iff' 1).mp (by simpa [b, Finset.sum_range_one] using hsum z hz)
    simpa [c, sub_mul] using ht.sub hb
  intro n hn
  have hcm : c n = 0 := coeff_eq_zero_of_hasSum_zero hcz n
  have hn0 : n ≠ 0 := by omega
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp [c, b] at hcm
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), sub_eq_zero] at hcm
  calc iteratedDeriv n f 0
      = (n ! : ℂ) * ((n ! : ℂ)⁻¹ * iteratedDeriv n f 0) := by
          rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    _ = (n ! : ℂ) * a n := by rw [hcm]

private lemma arg_mul_natCast_factorial {s : ℕ} (w : ℂ) :
    Complex.arg ((s ! : ℂ) * w) = Complex.arg w := by
  simpa [Complex.ofReal_natCast] using
    Complex.arg_real_mul w (Nat.cast_pos.mpr (Nat.factorial_pos s) : (0 : ℝ) < (s ! : ℝ))

private lemma arg_div_natCast_factorial {s : ℕ} (w : ℂ) :
    Complex.arg (w / (s ! : ℂ)) = Complex.arg w := by
  have hpos : (0 : ℝ) < ((s ! : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos s))
  rw [show w / (s ! : ℂ) = (((s ! : ℝ)⁻¹ : ℝ) : ℂ) * w by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]]
  exact Complex.arg_real_mul w hpos

/-- Sharp rotation-invariant form of Theorem 2.6 (`\label{t5}`): if `f` is holomorphic on
`Metric.ball (0 : ℂ) 1` with power series `∑_{k ≥ 1} a_k z^k`, `2 ≤ s`, `a (s - 1) = 0`,
`a s ≠ 0`, `0 < δ`, `2 δ + (2 / π) arctan δ < 2`, and
`|arg (f^{(s)}(z) / a_s)| < (π / 2) * (δ + (2 / π) arctan δ)` on the unit disc, then for every
nonzero `z ∈ Metric.ball (0 : ℂ) 1`, `f^{(s - 1)}(z) ≠ 0` and
`|arg (z f^{(s)}(z) / f^{(s - 1)}(z))| < (π / 2) * (2 δ + (2 / π) arctan δ)`. -/
theorem theorem_t5_div {f : ℂ → ℂ} {a : ℕ → ℂ} {s : ℕ} {δ : ℝ}
    (hs : 2 ≤ s) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (f z))
    (ha_prev : a (s - 1) = 0) (ha_ne : a s ≠ 0)
    (hδ0 : 0 < δ) (hδ_bound : 2 * δ + (2 / Real.pi) * Real.arctan δ < 2)
    (hf_arg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv s f z / a s)| <
        (Real.pi / 2) * (δ + (2 / Real.pi) * Real.arctan δ)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (s - 1) f z ≠ 0 ∧
        |Complex.arg (z * iteratedDeriv s f z / iteratedDeriv (s - 1) f z)| <
          (Real.pi / 2) * (2 * δ + (2 / Real.pi) * Real.arctan δ) := by
  have hprev0 : iteratedDeriv (s - 1) f 0 = 0 := by
    rw [iteratedDeriv_zero_eq_factorial_mul_of_hasSum hf hsum (s - 1) (by omega), ha_prev, mul_zero]
  have hs0 : iteratedDeriv s f 0 = (s ! : ℂ) * a s :=
    iteratedDeriv_zero_eq_factorial_mul_of_hasSum hf hsum s (by omega)
  have hfac_ne : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  set c : ℂ := (s ! : ℂ) * a s
  have hc_ne : c ≠ 0 := mul_ne_zero hfac_ne ha_ne
  let g : ℂ → ℂ := iteratedDeriv (s - 1) f
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_iteratedDeriv_ball hf (s - 1)
  have hdg : deriv g = iteratedDeriv s f := by
    rw [← show s - 1 + 1 = s by omega, iteratedDeriv_succ]
  let q : ℂ → ℂ := fun z ↦ dslope g 0 z / c
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg_diff).div_const c
  have hq0 : q 0 = 1 := by
    dsimp [q]; rw [dslope_same, hdg, hs0, div_self hc_ne]
  have hg_fac : ∀ z : ℂ, g z = c * (z * q z) := fun z ↦ by
    have h := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul, show g 0 = 0 from hprev0, sub_zero] at h
    dsimp [q]; rw [← h]; field_simp [hc_ne]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((1 : ℕ) : ℂ) * q z + z * deriv q z = (iteratedDeriv s f z / a s) / (s ! : ℂ) := by
    intro z hz
    have hq_at : DifferentiableAt ℂ q z := hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hmul : HasDerivAt (fun w : ℂ ↦ c * (w * q w))
        (c * (1 * q z + z * deriv q z)) z := by
      simpa using ((hasDerivAt_id z).mul hq_at.hasDerivAt).const_mul c
    have hderiv_eq : deriv g z = c * (1 * q z + z * deriv q z) := by
      rw [← hmul.deriv]
      exact Filter.EventuallyEq.deriv_eq (Eventually.of_forall hg_fac)
    rw [hdg] at hderiv_eq
    simp only [Nat.cast_one]
    rw [hderiv_eq]
    dsimp [c]
    field_simp [hfac_ne, ha_ne]
  have hδ1 : δ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hat : Real.pi / 4 < Real.arctan δ := Real.arctan_one ▸ Real.arctan_strictMono hgt
    have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity [Real.pi_pos]
    have hprod : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    nlinarith
  have hq_arg_step : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (((1 : ℕ) : ℂ) * q z + z * deriv q z)| <
        (Real.pi / 2) * (δ + (2 / Real.pi) * Real.arctan (δ / ((1 : ℕ) : ℝ))) := fun z hz ↦ by
    rw [hode z hz, arg_div_natCast_factorial, Nat.cast_one, div_one]
    exact hf_arg z hz
  have hq_bound := differential_arg_bound_step le_rfl hq_diff hq0 hδ0 hδ1 hq_arg_step
  have hfs_diff : DifferentiableOn ℂ (fun z ↦ iteratedDeriv s f z / a s) (Metric.ball 0 1) :=
    (differentiableOn_iteratedDeriv_ball hf s).div_const (a s)
  have hfs0 : iteratedDeriv s f 0 / a s ≠ 0 := by
    rw [hs0, mul_div_cancel_right₀ _ ha_ne]; exact hfac_ne
  have hfs_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv s f z / a s ≠ 0 :=
    ne_zero_of_abs_arg_lt_pi hfs_diff hfs0 (by nlinarith [Real.pi_pos]) hf_arg
  intro z hz hz0
  obtain ⟨hqz_ne, hqz_arg⟩ := hq_bound z hz
  have hg_ne : iteratedDeriv (s - 1) f z ≠ 0 := by
    change g z ≠ 0; rw [hg_fac z]; exact mul_ne_zero hc_ne (mul_ne_zero hz0 hqz_ne)
  refine ⟨hg_ne, ?_⟩
  have hquot : z * iteratedDeriv s f z / iteratedDeriv (s - 1) f z =
      (iteratedDeriv s f z / a s) / ((s ! : ℂ) * q z) := by
    have hg_eq : iteratedDeriv (s - 1) f z = (s ! : ℂ) * a s * (z * q z) := hg_fac z
    rw [hg_eq]; field_simp [hfac_ne, ha_ne, hz0, hqz_ne]
  rw [hquot]
  have hden_ne : (s ! : ℂ) * q z ≠ 0 := mul_ne_zero hfac_ne hqz_ne
  have hsum_lt : |Complex.arg (iteratedDeriv s f z / a s)| +
      |Complex.arg ((s ! : ℂ) * q z)| <
        (Real.pi / 2) * (2 * δ + (2 / Real.pi) * Real.arctan δ) := by
    rw [arg_mul_natCast_factorial]; linarith [hf_arg z hz]
  exact (abs_arg_div_le (hfs_ne z hz) hden_ne
    (hsum_lt.trans (by nlinarith [Real.pi_pos]))).trans_lt hsum_lt

/-- Repaired Theorem 2.6 (`\label{t5}`): adding the missing positivity hypothesis `a_s > 0`
(`0 < (a s).re ∧ (a s).im = 0`) makes the original unnormalized angular hypothesis on `f^{(s)}(z)`
imply `f^{(s - 1)}(z) ≠ 0` and the sharp bound on `|arg (z f^{(s)}(z) / f^{(s - 1)}(z))|`. -/
theorem theorem_t5_repaired {f : ℂ → ℂ} {a : ℕ → ℂ} {s : ℕ} {δ : ℝ}
    (hs : 2 ≤ s) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (f z))
    (ha_prev : a (s - 1) = 0) (ha_pos : 0 < (a s).re ∧ (a s).im = 0)
    (hδ0 : 0 < δ) (hδ_bound : 2 * δ + (2 / Real.pi) * Real.arctan δ < 2)
    (hf_arg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv s f z)| <
        (Real.pi / 2) * (δ + (2 / Real.pi) * Real.arctan δ)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (s - 1) f z ≠ 0 ∧
        |Complex.arg (z * iteratedDeriv s f z / iteratedDeriv (s - 1) f z)| <
          (Real.pi / 2) * (2 * δ + (2 / Real.pi) * Real.arctan δ) := by
  set r : ℝ := (a s).re
  have ha_eq : a s = (r : ℂ) := Complex.ext rfl ha_pos.2
  have ha_ne : a s ≠ 0 := ha_eq ▸ Complex.ofReal_ne_zero.mpr ha_pos.1.ne'
  refine theorem_t5_div hs hf hsum ha_prev ha_ne hδ0 hδ_bound fun z hz ↦ ?_
  have hdiv : iteratedDeriv s f z / a s = ((r⁻¹ : ℝ) : ℂ) * iteratedDeriv s f z := by
    rw [ha_eq, Complex.ofReal_inv, div_eq_inv_mul]
  rw [hdiv, Complex.arg_real_mul _ (inv_pos.mpr ha_pos.1)]
  exact hf_arg z hz

end TheoremT5

/-! ### Remark 3: specialization `s = 2`, `δ = √3 / 3` -/

section Remark3

private lemma tan_pi_div_six_eq : Real.tan (Real.pi / 6) = Real.sqrt 3 / 3 := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; linarith

private lemma arctan_sqrt_three_div_three : Real.arctan (Real.sqrt 3 / 3) = Real.pi / 6 := by
  rw [← tan_pi_div_six_eq]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Corrected Remark 3 specialization (`s = 2`, `δ = √3 / 3`, `a 1 = 0`, `a 2 > 0`): if
`|arg (f''(z))| < π (1 + √3) / 6` on `Metric.ball (0 : ℂ) 1`, then for every nonzero
`z ∈ Metric.ball (0 : ℂ) 1`, `f'(z) ≠ 0` and
`|arg (z f''(z) / f'(z))| < π (1 + 2 √3) / 6`. -/
theorem remark3_repaired {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (f z))
    (ha1 : a 1 = 0) (ha2 : 0 < (a 2).re ∧ (a 2).im = 0)
    (hf_arg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv 2 f z)| < Real.pi * (1 + Real.sqrt 3) / 6) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      deriv f z ≠ 0 ∧
        |Complex.arg (z * iteratedDeriv 2 f z / deriv f z)| <
          Real.pi * (1 + 2 * Real.sqrt 3) / 6 := by
  set δ : ℝ := Real.sqrt 3 / 3
  have hδ0 : 0 < δ := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hat : Real.arctan δ = Real.pi / 6 := arctan_sqrt_three_div_three
  have hsq3 : Real.sqrt 3 < 5 / 2 := by
    have h : Real.sqrt 3 ^ 2 < (5 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hδ_bound : 2 * δ + (2 / Real.pi) * Real.arctan δ < 2 := by
    rw [hat, show (2 / Real.pi) * (Real.pi / 6) = 1 / 3 by field_simp [Real.pi_pos.ne']; ring]
    dsimp [δ]; linarith
  have hhyp_eq : (Real.pi / 2) * (δ + (2 / Real.pi) * Real.arctan δ) =
      Real.pi * (1 + Real.sqrt 3) / 6 := by
    rw [hat]; dsimp [δ]; field_simp [Real.pi_pos.ne']; ring
  have hconcl_eq : (Real.pi / 2) * (2 * δ + (2 / Real.pi) * Real.arctan δ) =
      Real.pi * (1 + 2 * Real.sqrt 3) / 6 := by
    rw [hat]; dsimp [δ]; field_simp [Real.pi_pos.ne']; ring
  intro z hz hz0
  have hres := theorem_t5_repaired (s := 2) le_rfl hf hsum ha1 ha2 hδ0 hδ_bound
    (fun w hw ↦ hhyp_eq ▸ hf_arg w hw) z hz hz0
  simpa only [Nat.reduceSub, iteratedDeriv_one, hconcl_eq] using hres

/-- Witness of the arithmetic discrepancy in Remark 3: at `δ = √3 / 3`, the printed bound
`π (2 + √3) / 6` is strictly smaller than the true Theorem 2.6 output
`(π / 2) * (2 δ + (2 / π) arctan δ) = π (1 + 2 √3) / 6`. -/
theorem remark3_typo_strict_lt :
    Real.pi * (2 + Real.sqrt 3) / 6 <
      (Real.pi / 2) *
        (2 * (Real.sqrt 3 / 3) + (2 / Real.pi) * Real.arctan (Real.sqrt 3 / 3)) := by
  rw [arctan_sqrt_three_div_three]
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    have h : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  rw [show (Real.pi / 2) * (2 * (Real.sqrt 3 / 3) + (2 / Real.pi) * (Real.pi / 6)) =
      Real.pi * (1 + 2 * Real.sqrt 3) / 6 by field_simp [Real.pi_pos.ne']; ring]
  nlinarith [Real.pi_pos]

end Remark3

/-! ### Errata counterexamples on `Metric.ball (0 : ℂ) 1` -/

section ErrataCounterexamples

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1, mem_ball_zero_iff, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma re_one_add_div_one_sub_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + z) / (1 - z)).re := by
  have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hnsq_lt : Complex.normSq z < 1 := by
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  rw [Complex.div_re, ← add_div]
  have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - Complex.normSq z := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    ring
  rw [hnum]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hne)

private lemma hasDerivAt_inv_one_sub_pow {z : ℂ} (hz : 1 - z ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ ((1 - w) ^ n)⁻¹) ((n : ℂ) * ((1 - z) ^ (n + 1))⁻¹) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  refine ((hsub.pow n).inv (pow_ne_zero n hz)).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    have hm : (1 - z) ^ m ≠ 0 := pow_ne_zero m hz
    rw [pow_succ (1 - z) m, pow_succ (1 - z) (m + 1), pow_succ (1 - z) m]
    field_simp [hz, hm]

/-- Erratum 1 counterexample (Lemma 1.3, `\label{l3}`): the holomorphic function
`f(z) = (1 / 3) ((1 - z)^{-2} - 1 - 2 z)` lies in $\mathcal{A}_2$ and satisfies
`f''(z) ≠ 0` and `Re (2 + z f'''(z) / f''(z)) > 0` on `Metric.ball (0 : ℂ) 1`, yet at
`z₀ = 4 / 5 + (11 / 20) i ∈ Metric.ball (0 : ℂ) 1` we have `f'(z₀) ≠ 0` and
`Re (1 + z₀ f''(z₀) / f'(z₀)) < 0`. -/
theorem lemma_l3_counterexample :
    ∃ f : ℂ → ℂ, IsPNormalizedAnalytic 2 f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv 2 f z ≠ 0 ∧
          0 < (2 + z * iteratedDeriv 3 f z / iteratedDeriv 2 f z).re) ∧
      ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, z₀ ≠ 0 ∧
        deriv f z₀ ≠ 0 ∧
        (1 + z₀ * iteratedDeriv 2 f z₀ / deriv f z₀).re < 0 := by
  let f : ℂ → ℂ := fun z ↦ (1 / 3 : ℂ) * (((1 - z) ^ 2)⁻¹ - 1 - 2 * z)
  let g₁ : ℂ → ℂ := fun z ↦ (2 / 3 : ℂ) * (((1 - z) ^ 3)⁻¹ - 1)
  let g₂ : ℂ → ℂ := fun z ↦ 2 * ((1 - z) ^ 4)⁻¹
  let g₃ : ℂ → ℂ := fun z ↦ 8 * ((1 - z) ^ 5)⁻¹
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (g₁ z) z := fun z hz ↦ by
    have h1 := hasDerivAt_inv_one_sub_pow (one_sub_ne_zero_of_mem_ball hz) 2
    have h2 := (h1.sub (hasDerivAt_const z (1 : ℂ))).sub ((hasDerivAt_id z).const_mul (2 : ℂ))
    exact (h2.const_mul (1 / 3 : ℂ)).congr_deriv (by dsimp [g₁]; ring)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz ↦
    (hf_d z hz).differentiableAt.differentiableWithinAt
  have hderiv1 : Set.EqOn (deriv f) g₁ (Metric.ball 0 1) := fun z hz ↦ (hf_d z hz).deriv
  have hg1_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g₁ (g₂ z) z := fun z hz ↦ by
    have h1 := hasDerivAt_inv_one_sub_pow (one_sub_ne_zero_of_mem_ball hz) 3
    exact ((h1.sub (hasDerivAt_const z (1 : ℂ))).const_mul (2 / 3 : ℂ)).congr_deriv
      (by dsimp [g₂]; ring)
  have hderiv2 : Set.EqOn (iteratedDeriv 2 f) g₂ (Metric.ball 0 1) := fun z hz ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hderiv1).deriv_eq, (hg1_d z hz).deriv]
  have hg2_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g₂ (g₃ z) z := fun z hz ↦
    ((hasDerivAt_inv_one_sub_pow (one_sub_ne_zero_of_mem_ball hz) 4).const_mul 2).congr_deriv
      (by dsimp [g₃]; ring)
  have hderiv3 : Set.EqOn (iteratedDeriv 3 f) g₃ (Metric.ball 0 1) := fun z hz ↦ by
    rw [iteratedDeriv_succ,
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hderiv2).deriv_eq, (hg2_d z hz).deriv]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_norm : IsPNormalizedAnalytic 2 f := by
    refine ⟨by omega, hf_diff, fun k hk ↦ ?_, by rw [hderiv2 h0_mem]; norm_num [g₂]⟩
    interval_cases k
    · simp [f]
    · rw [iteratedDeriv_one, hderiv1 h0_mem]; simp [g₁]
  have hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 2 f z ≠ 0 ∧
        0 < (2 + z * iteratedDeriv 3 f z / iteratedDeriv 2 f z).re := by
    intro z hz
    have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    rw [hderiv2 hz, hderiv3 hz]
    refine ⟨mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 4 hne)), ?_⟩
    have halg : (2 : ℂ) + z * g₃ z / g₂ z = (2 : ℂ) * ((1 + z) / (1 - z)) := by
      dsimp [g₂, g₃]; field_simp [hne]; ring
    rw [halg, show ((2 : ℂ) * ((1 + z) / (1 - z))).re = 2 * ((1 + z) / (1 - z)).re by simp]
    exact mul_pos two_pos (re_one_add_div_one_sub_pos hz)
  let z₀ : ℂ := (4 / 5 : ℂ) + (11 / 20 : ℂ) * Complex.I
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 < 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₀]; norm_num
    nlinarith [norm_nonneg z₀]
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp [z₀] at hre
  have h1z₀_ne : 1 - z₀ ≠ 0 := one_sub_ne_zero_of_mem_ball hz₀_mem
  have hd1_ne : deriv f z₀ ≠ 0 := by
    rw [hderiv1 hz₀_mem]
    intro h0
    have hpow : (1 - z₀) ^ 3 = 1 :=
      inv_eq_one.mp (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num)))
    have hre := congrArg Complex.re hpow
    have hre_val : ((1 - z₀) ^ 3).re = -1388 / 8000 := by
      simp [z₀, pow_succ]; norm_num
    rw [hre_val, Complex.one_re] at hre
    norm_num at hre
  have hneg : (1 + z₀ * iteratedDeriv 2 f z₀ / deriv f z₀).re < 0 := by
    rw [hderiv1 hz₀_mem, hderiv2 hz₀_mem]
    have hq_eq : (1 : ℂ) + z₀ * g₂ z₀ / g₁ z₀ =
        1 + 3 * z₀ / ((1 - z₀) * (1 - (1 - z₀) ^ 3)) := by
      have hg1_ne : g₁ z₀ ≠ 0 := hderiv1 hz₀_mem ▸ hd1_ne
      have hden_ne : (1 - z₀) * (1 - (1 - z₀) ^ 3) ≠ 0 :=
        mul_ne_zero h1z₀_ne fun h0 ↦ hg1_ne (by simp [g₁, (sub_eq_zero.mp h0).symm])
      dsimp [g₁, g₂]; field_simp [h1z₀_ne, hden_ne]
    rw [hq_eq, Complex.add_re, Complex.one_re, Complex.div_re, Complex.normSq_apply]
    have hnum_re : (3 * z₀).re = 12 / 5 := by simp [z₀]; norm_num
    have hnum_im : (3 * z₀).im = 33 / 20 := by simp [z₀]; norm_num
    have hden_re : ((1 - z₀) * (1 - (1 - z₀) ^ 3)).re = 28719 / 160000 := by
      simp [z₀, pow_succ]; norm_num
    have hden_im : ((1 - z₀) * (1 - (1 - z₀) ^ 3)).im = -106480 / 160000 := by
      simp [z₀, pow_succ]; norm_num
    rw [hnum_re, hnum_im, hden_re, hden_im]
    norm_num
  exact ⟨f, hf_norm, hpos, z₀, hz₀_mem, hz₀_ne, hd1_ne, hneg⟩

private lemma quarter_lt_tan_pi_div_twelve : (1 / 4 : ℝ) < Real.tan (Real.pi / 12) := by
  set t : ℝ := Real.tan (Real.pi / 12)
  have ht_pos : 0 < t :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2mul : Real.tan (Real.pi / 6) = 2 * t / (1 - t ^ 2) := by
    rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.tan_two_mul]
  by_contra hle
  push Not at hle
  have hle_frac : 2 * t / (1 - t ^ 2) ≤ 8 / 15 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have hsq3 : Real.sqrt 3 / 3 ≤ 8 / 15 := by rw [← tan_pi_div_six_eq, h2mul]; exact hle_frac
  have hsq : Real.sqrt 3 ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private lemma eleven_pi_div_twelve_lt_abs_arg {w : ℂ}
    (hre : 0 < (-w).re) (him : |(-w).im| < (-w).re * (1 / 4)) :
    11 * Real.pi / 12 < |Complex.arg w| := by
  have harg_half : |Complex.arg (-w)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan_abs : |Real.tan (Complex.arg (-w))| < Real.tan (Real.pi / 12) := by
    rw [Complex.tan_arg, abs_div, abs_of_pos hre, div_lt_iff₀ hre]
    nlinarith [quarter_lt_tan_pi_div_twelve]
  have htan_Ioo := abs_lt.mp htan_abs
  have harg_Ioo := abs_lt.mp harg_half
  have hlt1 : Complex.arg (-w) < Real.pi / 12 := by
    have h := Real.arctan_strictMono htan_Ioo.2
    rwa [Real.arctan_tan harg_Ioo.1 harg_Ioo.2,
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
  have hlt2 : -(Real.pi / 12) < Complex.arg (-w) := by
    have h := Real.arctan_strictMono (Real.tan_neg (Real.pi / 12) ▸ htan_Ioo.1)
    rwa [Real.arctan_tan harg_Ioo.1 harg_Ioo.2,
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
  rcases le_or_gt (-w).im 0 with hle | hgt
  · have hadd : Complex.arg (-(-w)) = Complex.arg (-w) + Real.pi :=
      Complex.arg_neg_eq_arg_add_pi_iff.mpr (hle.lt_or_eq.imp_right fun h0 ↦ ⟨h0, hre⟩)
    rw [neg_neg] at hadd
    linarith [le_abs_self (Complex.arg w)]
  · have hsub : Complex.arg (-(-w)) = Complex.arg (-w) - Real.pi :=
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hgt
    rw [neg_neg] at hsub
    linarith [neg_le_abs (Complex.arg w)]

/-- Erratum 2 counterexample (Theorem 2.6, `\label{t5}`): without a positivity or phase condition
on `a s`, the stated unnormalized angular bound fails for `s = 2`, `δ = 2 / 3`, and
`f(z) = ((500 i - 1) / 2) z² + 2 (1 - z) log(1 - z) + 2 z` at
`z₀ = 9999 / 10000 - (1 / 1000) i ∈ Metric.ball (0 : ℂ) 1`. -/
theorem theorem_t5_counterexample :
    ∃ f : ℂ → ℂ, ∃ a : ℕ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (f z)) ∧
      a 1 = 0 ∧ a 2 ≠ 0 ∧
      (0 : ℝ) < 2 / 3 ∧
      2 * (2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3) < 2 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv 2 f z ≠ 0 ∧
          |Complex.arg (iteratedDeriv 2 f z)| <
            (Real.pi / 2) * ((2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3))) ∧
      ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, z₀ ≠ 0 ∧
        deriv f z₀ ≠ 0 ∧
        (Real.pi / 2) * (2 * (2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3)) ≤
          |Complex.arg (z₀ * iteratedDeriv 2 f z₀ / deriv f z₀)| := by
  let f : ℂ → ℂ := fun z ↦
    ((500 * Complex.I - 1) / 2) * z ^ 2 + 2 * (1 - z) * Complex.log (1 - z) + 2 * z
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n ! : ℂ)
  let g₁ : ℂ → ℂ := fun z ↦ (500 * Complex.I - 1) * z - 2 * Complex.log (1 - z)
  let g₂ : ℂ → ℂ := fun z ↦ 500 * Complex.I + (1 + z) / (1 - z)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦
    Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith
      [(Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)])
  have hlog_d : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((-1 : ℂ) / (1 - z)) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
    exact ((Complex.hasDerivAt_log (hslit z hz)).comp z hsub).congr_deriv (by ring)
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (g₁ z) z := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    have h1 := (hasDerivAt_pow 2 z).const_mul ((500 * Complex.I - 1) / 2)
    have hsub : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * (1 - w)) (-2 : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_sub (1 : ℂ)).const_mul (2 : ℂ)
    have h3 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    refine ((h1.add (hsub.mul (hlog_d z hz))).add h3).congr_deriv ?_
    dsimp [g₁]; field_simp [hne]; ring
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz ↦
    (hf_d z hz).differentiableAt.differentiableWithinAt
  have hderiv1 : Set.EqOn (deriv f) g₁ (Metric.ball 0 1) := fun z hz ↦ (hf_d z hz).deriv
  have hg1_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g₁ (g₂ z) z := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    have h1 : HasDerivAt (fun w : ℂ ↦ (500 * Complex.I - 1) * w) (500 * Complex.I - 1) z := by
      simpa using (hasDerivAt_id z).const_mul (500 * Complex.I - 1)
    refine (h1.sub ((hlog_d z hz).const_mul (2 : ℂ))).congr_deriv ?_
    dsimp [g₂]; field_simp [hne]; ring
  have hderiv2 : Set.EqOn (iteratedDeriv 2 f) g₂ (Metric.ball 0 1) := fun z hz ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hderiv1).deriv_eq, (hg1_d z hz).deriv]
  have hf0 : f 0 = 0 := by simp [f]
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (f z) := fun z hz ↦ by
    have ht : HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) :=
      (Complex.hasSum_taylorSeries_on_ball hf_diff hz).congr_fun fun n ↦ by
        simp only [a, sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
    simpa [a, hf0, Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr ht
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hderiv1 h0_mem, g₁]
  have ha2 : a 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [a, hderiv2 h0_mem, g₂, Nat.factorial_two, Nat.cast_ofNat] at hre
    norm_num at hre
  have hat_lt : Real.arctan (2 / 3) < Real.pi / 4 :=
    Real.arctan_one ▸ Real.arctan_strictMono (by norm_num)
  have hbound_11_6 : 2 * (2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3) < 11 / 6 := by
    have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity [Real.pi_pos]
    have hprod : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    nlinarith
  have hat_gt : Real.pi / 6 < Real.arctan (2 / 3) := by
    rw [← arctan_sqrt_three_div_three]
    refine Real.arctan_strictMono ?_
    have hsq3 : Real.sqrt 3 < 2 := by
      have h : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hpi_half_lt :
      Real.pi / 2 < (Real.pi / 2) * ((2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3)) := by
    have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity [Real.pi_pos]
    have hprod : (2 / Real.pi) * (Real.pi / 6) = 1 / 3 := by
      field_simp [Real.pi_pos.ne']; ring
    have hgt1 : 1 < (2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3) := by nlinarith
    nlinarith [Real.pi_pos]
  have hf_arg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 2 f z ≠ 0 ∧
        |Complex.arg (iteratedDeriv 2 f z)| <
          (Real.pi / 2) * ((2 / 3 : ℝ) + (2 / Real.pi) * Real.arctan (2 / 3)) := fun z hz ↦ by
    rw [hderiv2 hz]
    have hre : 0 < (g₂ z).re := by simpa [g₂] using re_one_add_div_one_sub_pos hz
    have hne : g₂ z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    exact ⟨hne, ((abs_arg_lt_pi_div_two_iff_re_pos hne).mpr hre).trans hpi_half_lt⟩
  let z₀ : ℂ := (9999 / 10000 : ℂ) - (1 / 1000 : ℂ) * Complex.I
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 < 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₀]; norm_num
    nlinarith [norm_nonneg z₀]
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp [z₀] at hre
  have h1z₀_norm_gt : (1 / 1000 : ℝ) < ‖1 - z₀‖ := by
    have hsq : (1 / 1000 : ℝ) ^ 2 < ‖1 - z₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₀]; norm_num
    nlinarith [norm_nonneg (1 - z₀)]
  have h1z₀_norm_lt : ‖1 - z₀‖ < 1 := by
    have hsq : ‖1 - z₀‖ ^ 2 < 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₀]; norm_num
    nlinarith [norm_nonneg (1 - z₀)]
  have hlog_re_lt : Real.log ‖1 - z₀‖ < 0 := Real.log_neg (by linarith) h1z₀_norm_lt
  have hlog_re_gt : -10 < Real.log ‖1 - z₀‖ := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp10 : (1000 : ℝ) < Real.exp 10 := by
      have h1 : (2 : ℝ) ^ 10 < Real.exp 1 ^ 10 := pow_lt_pow_left₀ hexp1 (by norm_num) (by omega)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1 ⊢; linarith
    have hinv : Real.exp (-10) < ‖1 - z₀‖ := by
      rw [Real.exp_neg]
      linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1000) hexp10]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hinv
  have hlog_im_abs : |Complex.arg (1 - z₀)| < 4 :=
    (Complex.abs_arg_le_pi _).trans_lt Real.pi_lt_four
  set den : ℂ := deriv f z₀
  set num : ℂ := z₀ * iteratedDeriv 2 f z₀
  have hden_re_eq : den.re = -4999 / 10000 - 2 * Real.log ‖1 - z₀‖ := by
    change (deriv f z₀).re = _
    rw [hderiv1 hz₀_mem]
    dsimp [g₁]
    have h1 : ((500 * Complex.I - 1) * z₀).re = -4999 / 10000 := by simp [z₀]; norm_num
    rw [h1]
    simp [Complex.log_re]
  have hden_im_eq : den.im = 499951 / 1000 - 2 * Complex.arg (1 - z₀) := by
    change (deriv f z₀).im = _
    rw [hderiv1 hz₀_mem]
    dsimp [g₁]
    have h1 : ((500 * Complex.I - 1) * z₀).im = 499951 / 1000 := by simp [z₀]; norm_num
    rw [h1]
    simp [Complex.log_im]
  have hden_re_gt : -1 < den.re := by linarith
  have hden_re_lt : den.re < 20 := by linarith
  have hden_im_gt : 491 < den.im := by linarith [(abs_lt.mp hlog_im_abs).2]
  have hden_im_lt : den.im < 508 := by linarith [(abs_lt.mp hlog_im_abs).1]
  have hden_ne : den ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hden_im_gt; linarith
  have hg2_re : (iteratedDeriv 2 f z₀).re = 19899 / 101 := by
    rw [hderiv2 hz₀_mem]; simp [g₂, z₀, Complex.div_re, Complex.normSq_apply]; norm_num
  have hg2_im : (iteratedDeriv 2 f z₀).im = -149500 / 101 := by
    rw [hderiv2 hz₀_mem]; simp [g₂, z₀, Complex.div_im, Complex.normSq_apply]; norm_num
  have hnum_re : num.re = (9999 / 10000) * (19899 / 101) - (1 / 1000) * (149500 / 101) := by
    dsimp [num]; rw [Complex.mul_re, hg2_re, hg2_im]; simp [z₀]; norm_num
  have hnum_im : num.im = (9999 / 10000) * (-149500 / 101) - (1 / 1000) * (19899 / 101) := by
    dsimp [num]; rw [Complex.mul_im, hg2_re, hg2_im]; simp [z₀]; norm_num
  set w : ℂ := num / den
  have hnsq_den : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden_ne
  have hnegw_re : 0 < (-w).re := by
    rw [show -w = (-num) / den from (neg_div _ _).symm, Complex.div_re, ← add_div,
      Complex.neg_re, Complex.neg_im]
    exact div_pos (by nlinarith) hnsq_den
  have hnegw_im : |(-w).im| < (-w).re * (1 / 4) := by
    rw [show -w = (-num) / den from (neg_div _ _).symm, Complex.div_im, Complex.div_re,
      ← sub_div, ← add_div, Complex.neg_re, Complex.neg_im, abs_div, abs_of_pos hnsq_den,
      div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hnsq_den, abs_lt]
    constructor <;> nlinarith
  have harg_gt : 11 * Real.pi / 12 < |Complex.arg w| :=
    eleven_pi_div_twelve_lt_abs_arg hnegw_re hnegw_im
  exact ⟨f, a, hf_diff, hsum, ha1, ha2, by norm_num, by linarith, hf_arg,
    z₀, hz₀_mem, hz₀_ne, hden_ne, by nlinarith [Real.pi_pos]⟩

end ErrataCounterexamples

end Papers.arxiv_2605_18590
