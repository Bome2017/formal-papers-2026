module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2601_13296.PsiMixing

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Real.Irrational

/-!
# Failure of the Strong Law of Large Numbers for $\theta$-Expansions

This module establishes the Philipp-type dichotomy for the failure of the strong law of large
numbers for partial sums $S_{n,\theta}(x) = \sum_{k=1}^n \ell_k(x)$ of $\theta$-expansion digits
under the invariant measure $\gamma_\theta$, together with the unconditional divergent branch
requiring no regularity hypothesis on the norming sequence, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.not_summable_thetaGaussMeasure_real_thetaDigit_ge_mul`,
  `Papers.arxiv_2601_13296.ae_frequently_le_thetaDigitSum_div`,
  `Papers.arxiv_2601_13296.ae_limsup_thetaDigitSum_div_eq_top`: Case 1 (divergent series
  $\sum_{n \ge 1} 1 / a(n) = \infty$), proving $\limsup_{n \to \infty} S_{n,\theta}(x) / a(n) =
  \infty$ for $\gamma_\theta$-a.e. $x$ without any monotonicity assumption on $a(n) / n$.
- `Papers.arxiv_2601_13296.monotoneOn_of_regular`,
  `Papers.arxiv_2601_13296.tendsto_log_div_ratio_zero`,
  `Papers.arxiv_2601_13296.tendsto_ratio_atTop`,
  `Papers.arxiv_2601_13296.tendsto_seq_atTop`,
  `Papers.arxiv_2601_13296.kronecker_lemma`: growth consequences for regular norming sequences
  with $\sum_{n \ge 1} 1 / a(n) < \infty$ and Kronecker's lemma via summation by parts.
- `Papers.arxiv_2601_13296.truncDigitAt`, `Papers.arxiv_2601_13296.truncSumAt`,
  `Papers.arxiv_2601_13296.ae_eventually_thetaDigit_le`,
  `Papers.arxiv_2601_13296.ae_tendsto_thetaDigitSum_sub_truncSumAt_div_zero`,
  `Papers.arxiv_2601_13296.integral_truncDigitAt_le`,
  `Papers.arxiv_2601_13296.tendsto_sum_integral_truncDigitAt_div_zero`,
  `Papers.arxiv_2601_13296.variance_truncDigitAt_le`,
  `Papers.arxiv_2601_13296.summable_variance_truncDigitAt_div_sq`,
  `Papers.arxiv_2601_13296.summable_covariance_truncDigitAt_div_prod`,
  `Papers.arxiv_2601_13296.ae_tendsto_centered_truncSumAt_div_zero`,
  `Papers.arxiv_2601_13296.ae_tendsto_thetaDigitSum_div_zero`: Case 2 (convergent series
  $\sum_{n \ge 1} 1 / a(n) < \infty$), proving $S_{n,\theta}(x) / a(n) \to 0$ for
  $\gamma_\theta$-a.e. $x$.
- `Papers.arxiv_2601_13296.failure_of_strong_law`,
  `Papers.arxiv_2601_13296.failure_of_strong_law_witness`: combined dichotomy and joint
  non-vacuity witness at $m = 2$, $\theta = 1 / \sqrt{2}$.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Theorem `\label{thm:philipp}` (`RSL-2025.tex:181-190`):
    `Papers.arxiv_2601_13296.failure_of_strong_law`.
  - Remark 1.9 (`RSL-2025.tex:196-198`) and Section 5.1 (`RSL-2025.tex:636-670`):
    `Papers.arxiv_2601_13296.ae_frequently_le_thetaDigitSum_div`,
    `Papers.arxiv_2601_13296.ae_limsup_thetaDigitSum_div_eq_top`.
  - Section 5.2 (`RSL-2025.tex:672-810`):
    - Truncation and Borel–Cantelli (`RSL-2025.tex:677-702`):
      `Papers.arxiv_2601_13296.truncDigitAt`, `Papers.arxiv_2601_13296.truncSumAt`,
      `Papers.arxiv_2601_13296.ae_eventually_thetaDigit_le`,
      `Papers.arxiv_2601_13296.ae_tendsto_thetaDigitSum_sub_truncSumAt_div_zero`.
    - Mean term `\eqref{eq:mean-term}` (`RSL-2025.tex:705-722`):
      `Papers.arxiv_2601_13296.integral_truncDigitAt_le`,
      `Papers.arxiv_2601_13296.tendsto_sum_integral_truncDigitAt_div_zero`.
    - Kronecker's lemma (`RSL-2025.tex:724`): `Papers.arxiv_2601_13296.kronecker_lemma`.
    - Variance and covariance series `\eqref{5.3}` (`RSL-2025.tex:726-798`):
      `Papers.arxiv_2601_13296.variance_truncDigitAt_le`,
      `Papers.arxiv_2601_13296.summable_variance_truncDigitAt_div_sq`,
      `Papers.arxiv_2601_13296.summable_covariance_truncDigitAt_div_prod`.
    - Centered term `\eqref{eq:centered-term}` and conclusion (`RSL-2025.tex:798-810`):
      `Papers.arxiv_2601_13296.ae_tendsto_centered_truncSumAt_div_zero`,
      `Papers.arxiv_2601_13296.ae_tendsto_thetaDigitSum_div_zero`.

## Formalization Notes

- In `RSL-2025.tex:774-775` (`arXiv:2601.13296v1`), the secondary denominator bound
  $1/\sqrt{a(p)a(p+k)} \le 1/a(p)^{3/2}$ does not hold in general (cf.
  `Papers.arxiv_2601_13296.erratum_cov_denominator_three_halves`); the first bound
  $1/\sqrt{a(p)a(p+k)} \le 1/a(p)$ already suffices for
  `Papers.arxiv_2601_13296.summable_covariance_truncDigitAt_div_prod`.
- In `RSL-2025.tex:726` and `RSL-2025.tex:798` (`arXiv:2601.13296v1`), almost-sure convergence of
  $\sum_{n \ge 1} X_n / a(n)$ does not follow from $L^2$ convergence alone without a maximal
  inequality; here it is deduced directly from the $\psi$-mixing Kolmogorov two-series theorem
  `ProbabilityTheory.IsPsiMixing.ae_tendsto_sum_of_summable_variance`.
-/

public section

namespace Papers.arxiv_2601_13296

open GenContFract ProbabilityTheory Filter Function MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Case 1: Divergent Series (`∑ 1 / a(n) = ∞`) -/

section DivergentCase

private lemma half_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
  exact ((div_le_div_of_nonneg_left hu0 hpos (by linarith)).trans_eq heq.symm).trans
    (Real.one_sub_inv_le_log_of_pos hpos)

/-- For `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, `M > 0`, and any positive sequence `a` with
`¬ Summable (fun n ↦ 1 / a (n + 1))`, the digit-exceedance probabilities
`(thetaGaussMeasure θ).real {x | M * a (n + 1) ≤ (thetaDigit θ (n + 1) x : ℝ)}` are not summable.
No regularity condition on `a` is required. -/
theorem not_summable_thetaGaussMeasure_real_thetaDigit_ge_mul {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 1 ≤ m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ 1 / a (n + 1))) {M : ℝ} (hM : 0 < M) :
    ¬ Summable (fun n : ℕ ↦
      (thetaGaussMeasure θ).real {x : ℝ | M * a (n + 1) ≤ (thetaDigit θ (n + 1) x : ℝ)}) := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  intro hsum
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, M * a (n + 1) ≤ (m : ℝ)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨n, hnN, hle_m⟩ := hinf N
    have hsub : {x : ℝ | m ≤ thetaDigit θ (n + 1) x} ⊆
        {x : ℝ | M * a (n + 1) ≤ (thetaDigit θ (n + 1) x : ℝ)} :=
      fun _ hx ↦ hle_m.trans (Nat.cast_le.mpr hx)
    have hm_prob : (thetaGaussMeasure θ).real {x : ℝ | m ≤ thetaDigit θ (n + 1) x} = 1 := by
      rw [thetaGaussMeasure_real_thetaDigit_ge_univ hθ hm hθm (Nat.succ_pos n) le_rfl, ← hθm,
        div_self hlog_pos.ne']
    exact not_lt_of_ge (hm_prob ▸ measureReal_mono hsub) (hN n hnN)
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    let c : ℝ := 1 / (4 * M * Real.log (1 + θ ^ 2))
    have hc_pos : 0 < c := by positivity
    have hle_tail : ∀ j : ℕ, c * (1 / a (j + N + 1)) ≤
        (thetaGaussMeasure θ).real
          {x : ℝ | M * a (j + N + 1) ≤ (thetaDigit θ (j + N + 1) x : ℝ)} := by
      intro j
      have hgt : (m : ℝ) < M * a (j + N + 1) := hN (j + N) (Nat.le_add_left N j)
      have ha_j : 0 < a (j + N + 1) := ha_pos (j + N + 1) (Nat.succ_pos _)
      let k : ℕ := Nat.ceil (M * a (j + N + 1))
      have hm_le_k : m ≤ k := Nat.cast_le.mp (hgt.le.trans (Nat.le_ceil _))
      have hk1 : 1 ≤ k := hm.trans hm_le_k
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hk_le : (k : ℝ) ≤ 2 * (M * a (j + N + 1)) := by
        have hceil := Nat.ceil_lt_add_one (mul_pos hM ha_j).le
        dsimp only [k]; linarith
      have hsub : {x : ℝ | k ≤ thetaDigit θ (j + N + 1) x} ⊆
          {x : ℝ | M * a (j + N + 1) ≤ (thetaDigit θ (j + N + 1) x : ℝ)} :=
        fun _ hx ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr hx)
      have hprob_k := thetaGaussMeasure_real_thetaDigit_ge_univ hθ hm hθm (Nat.succ_pos (j + N))
        hm_le_k
      have hlog_lb : 1 / (2 * (k : ℝ)) ≤ Real.log (1 + 1 / (k : ℝ)) := by
        have h1 := half_le_log_one_add (by positivity : 0 ≤ 1 / (k : ℝ))
          (div_le_one_of_le₀ (by exact_mod_cast hk1) hk_pos.le)
        linarith [show 1 / (2 * (k : ℝ)) = (1 / (k : ℝ)) / 2 by ring]
      have hlow : c * (1 / a (j + N + 1)) ≤
          Real.log (1 + 1 / (k : ℝ)) / Real.log (1 + θ ^ 2) := by
        have hden : 1 / (4 * M * a (j + N + 1)) ≤ 1 / (2 * (k : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have heq : c * (1 / a (j + N + 1)) =
            1 / (4 * M * a (j + N + 1)) / Real.log (1 + θ ^ 2) := by dsimp only [c]; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (hden.trans hlog_lb) hlog_pos.le
      exact hlow.trans (hprob_k ▸ measureReal_mono hsub)
    have hsum_shift : Summable (fun j : ℕ ↦
        (thetaGaussMeasure θ).real
          {x : ℝ | M * a (j + N + 1) ≤ (thetaDigit θ (j + N + 1) x : ℝ)}) :=
      ((summable_nat_add_iff N).mpr hsum).congr fun j ↦ by
        simp only [Nat.add_assoc, Nat.add_comm N 1]
    have hsum_c : Summable (fun j : ℕ ↦ c * (1 / a (j + N + 1))) :=
      Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg hc_pos.le (one_div_nonneg.mpr (ha_pos _ (Nat.succ_pos _)).le))
        hle_tail hsum_shift
    have hsum_tail : Summable (fun j : ℕ ↦ 1 / a (j + N + 1)) := by
      simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹
    exact hdiv ((summable_nat_add_iff N).mp (hsum_tail.congr fun j ↦ by
      simp only [Nat.add_assoc, Nat.add_comm N 1]))

/-- Unboundedness along subsequences in the divergent case: when `∑ 1 / a (n + 1)` diverges,
for `thetaGaussMeasure θ`-almost every `x` and every `M : ℝ`, the normalized partial sums
`S_{n,θ}(x) / a(n)` exceed `M` for infinitely many `n`. No regularity assumption on `a` is
required. -/
theorem ae_frequently_le_thetaDigitSum_div {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    ∀ᵐ x ∂thetaGaussMeasure θ, ∀ M : ℝ, ∃ᶠ n in atTop, M ≤ (thetaDigitSum θ n x : ℝ) / a n := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  have h_one : ∀ k : ℕ, ∀ᵐ x ∂thetaGaussMeasure θ,
      ∃ᶠ n in atTop, ((k : ℝ) + 1) ≤ (thetaDigitSum θ n x : ℝ) / a n := by
    intro k
    let M : ℝ := (k : ℝ) + 1
    let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | M * a (n + 1) ≤ (thetaDigit θ (n + 1) x : ℝ)}
    have hA_blk : ∀ n : ℕ,
        MeasurableSet[TauCeti.Probability.blockSigma (fun j x ↦ thetaDigit θ (j + 1) x) {n}]
          (A n) := fun n ↦
      (MeasurableSet.of_discrete (s := {d : ℕ | M * a (n + 1) ≤ (d : ℝ)})).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun j x ↦ thetaDigit θ (j + 1) x) (Set.mem_singleton n))
    have hA_m : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
      TauCeti.Probability.blockSigma_le _ (fun j _ ↦ measurable_thetaDigit θ (j + 1)) _ (hA_blk n)
    have hlim_one : thetaGaussMeasure θ (limsup A atTop) = 1 :=
      (isPsiMixing_thetaDigit hθ hm hθm).measure_limsup_eq_one_of_not_summable
        (fun j ↦ measurable_thetaDigit θ (j + 1)) (tendsto_thetaPsiRate_zero hm) hA_blk
        (not_summable_thetaGaussMeasure_real_thetaDigit_ge_mul hθ hm hθm ha_pos hdiv
          (by positivity))
    have hlim_meas : MeasurableSet (limsup A atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter]
      refine MeasurableSet.iInter fun n ↦ ?_
      simp only [Set.iSup_eq_iUnion]
      exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hA_m j
    have hae_lim : ∀ᵐ x ∂thetaGaussMeasure θ, x ∈ limsup A atTop := by
      rw [ae_iff]
      change thetaGaussMeasure θ (limsup A atTop)ᶜ = 0
      rw [prob_compl_eq_one_sub hlim_meas, hlim_one, tsub_self]
    filter_upwards [hae_lim] with x hx
    rw [limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hx
    rw [Filter.frequently_atTop]
    intro N
    have hxN := Set.mem_iInter.mp hx N
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hxN
    obtain ⟨j, hNj, hAj⟩ := hxN
    refine ⟨j + 1, by omega, ?_⟩
    have hdig_le : (thetaDigit θ (j + 1) x : ℝ) ≤ (thetaDigitSum θ (j + 1) x : ℝ) := by
      exact_mod_cast thetaDigit_le_thetaDigitSum θ (Nat.succ_pos j) le_rfl x
    exact (le_div_iff₀ (ha_pos (j + 1) (Nat.succ_pos j))).mpr (hAj.trans hdig_le)
  filter_upwards [ae_all_iff.mpr h_one] with x hx M
  obtain ⟨k, hk⟩ := exists_nat_ge M
  exact (hx k).mono fun n hn ↦ (hk.trans (by linarith)).trans hn

/-- Infinite `limsup` in the divergent case: when `∑ 1 / a (n + 1)` diverges,
`limsup (fun n ↦ ((thetaDigitSum θ n x : ℝ) / a n : EReal)) atTop = ⊤` for
`thetaGaussMeasure θ`-almost every `x`. No regularity condition on `a` is needed. -/
theorem ae_limsup_thetaDigitSum_div_eq_top {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    ∀ᵐ x ∂thetaGaussMeasure θ,
      limsup (fun n : ℕ ↦ ((thetaDigitSum θ n x : ℝ) / a n : EReal)) atTop = ⊤ := by
  filter_upwards [ae_frequently_le_thetaDigitSum_div hθ hm hθm ha_pos hdiv] with x hx
  have hle_all : ∀ M : ℝ, (M : EReal) ≤
      limsup (fun n : ℕ ↦ ((thetaDigitSum θ n x : ℝ) / a n : EReal)) atTop := fun M ↦ by
    rw [limsup_eq_iInf_iSup_of_nat]
    refine le_iInf fun N ↦ ?_
    obtain ⟨n, hnN, hMn⟩ := Filter.frequently_atTop.mp (hx M) N
    exact le_iSup₂_of_le n hnN (EReal.coe_le_coe_iff.mpr hMn)
  generalize hL : limsup (fun n : ℕ ↦ ((thetaDigitSum θ n x : ℝ) / a n : EReal)) atTop = L at *
  induction L with
  | bot => exact absurd (hle_all 0) (by simp)
  | top => rfl
  | coe r => linarith [EReal.coe_le_coe_iff.mp (hle_all (r + 1))]

end DivergentCase

/-! ### 2. Regular Norming Sequences and Kronecker's Lemma -/

section RegularSequencesAndKronecker

private lemma sum_Ico_telescope (f : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ k ∈ Finset.Ico p q, (f (k + 1) - f k) = f q - f p := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ k hpk ih => rw [Finset.sum_Ico_succ_top hpk, ih]; ring

/-- If `a n > 0` for `n ≥ 1` and `n ↦ a n / n` is non-decreasing on `{n | 1 ≤ n}`, then `a` itself
is non-decreasing on `{n | 1 ≤ n}`. -/
theorem monotoneOn_of_regular {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n}) :
    MonotoneOn a {n : ℕ | 1 ≤ n} := by
  intro p hp q hq hpq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← div_mul_cancel₀ (a p) hp_pos.ne', ← div_mul_cancel₀ (a q) hq_pos.ne']
  exact mul_le_mul (ha_reg hp hq hpq) (Nat.cast_le.mpr hpq) hp_pos.le
    (div_nonneg (ha_pos q hq).le hq_pos.le)

/-- For a positive regular sequence `a` (`n ↦ a n / n` non-decreasing on `n ≥ 1`) with
`∑ 1 / a (n + 1) < ∞`, the ratio `Real.log N / (a N / N)` tends to `0`. -/
theorem tendsto_log_div_ratio_zero {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (a N / (N : ℝ))) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun j ↦ 1 / a (j + 1)
  have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ one_div_nonneg.mpr (ha_pos (j + 1) (Nat.succ_pos j)).le
  have htail_lim : Tendsto (fun N : ℕ ↦ 2 * ∑' k : ℕ, f (k + (Nat.sqrt N - 1))) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun N : ℕ ↦ Nat.sqrt N - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨(B + 1) * (B + 1), fun N hN ↦ by
        have := Nat.le_sqrt.mpr hN; omega⟩
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_sum_nat_add f).comp hsqrt_top).const_mul 2
  refine squeeze_zero' ?_ ?_ htail_lim
  · exact eventually_atTop.mpr ⟨1, fun N hN ↦
      div_nonneg (Real.log_nonneg (by exact_mod_cast hN))
        (div_nonneg (ha_pos N hN).le (Nat.cast_nonneg N))⟩
  · refine eventually_atTop.mpr ⟨4, fun N hN ↦ ?_⟩
    let M : ℕ := Nat.sqrt N
    have hM2 : 2 ≤ M := Nat.le_sqrt.mpr (by omega)
    have hMN : M ≤ N := Nat.sqrt_le_self N
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hb_pos : 0 < a N / (N : ℝ) := div_pos (ha_pos N hN1) hN_pos
    have hlogM_le : Real.log (M : ℝ) ≤ (1 / 2) * Real.log (N : ℝ) := by
      have hsq : (M : ℝ) ^ 2 ≤ (N : ℝ) := by
        simpa only [Nat.cast_mul, sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le N)
      have hlog_sq := Real.log_le_log (sq_pos_of_pos hM_pos) hsq
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq; linarith
    have hharm_lb : (1 / 2) * Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Ico M (N + 1), (1 / (n : ℝ)) := by
      have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_le_log hN_pos (by exact_mod_cast Nat.le_succ N)
      have htele := sum_Ico_telescope (fun k : ℕ ↦ Real.log (k : ℝ)) (Nat.le_succ_of_le hMN)
      have hterm : ∀ n ∈ Finset.Ico M (N + 1),
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := fun n hn ↦ by
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hquot : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']
        rw [← Real.log_div (by positivity) hn_pos.ne', hquot]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))]
      linarith [htele ▸ Finset.sum_le_sum hterm]
    have hsum_le_inv : (1 / (a N / (N : ℝ))) * ∑ n ∈ Finset.Ico M (N + 1), (1 / (n : ℝ)) ≤
        ∑ n ∈ Finset.Ico M (N + 1), (1 / a n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have ha_le : a n ≤ (n : ℝ) * (a N / (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (ha_reg hn1 hN1 hnN) hn_pos.le
        rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
      calc 1 / (a N / (N : ℝ)) * (1 / (n : ℝ)) = 1 / ((n : ℝ) * (a N / (N : ℝ))) := by ring
        _ ≤ 1 / a n := one_div_le_one_div_of_le (ha_pos n hn1) ha_le
    have hsum_le_tail : ∑ n ∈ Finset.Ico M (N + 1), (1 / a n) ≤
        ∑' k : ℕ, f (k + (M - 1)) := by
      have hrew : ∑ n ∈ Finset.Ico M (N + 1), (1 / a n) =
          ∑ k ∈ Finset.range (N + 1 - M), f (k + (M - 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f]; congr 2; omega
      rw [hrew]
      exact ((summable_nat_add_iff (M - 1)).mpr hconv).sum_le_tsum _ fun _ _ ↦ hf_nn _
    have hmul := mul_le_mul_of_nonneg_left hharm_lb (one_div_nonneg.mpr hb_pos.le)
    have heq : 1 / (a N / (N : ℝ)) * ((1 / 2) * Real.log (N : ℝ)) =
        (1 / 2) * (Real.log (N : ℝ) / (a N / (N : ℝ))) := by ring
    linarith [heq ▸ hmul, hsum_le_inv, hsum_le_tail]

/-- For a positive regular sequence `a` with `∑ 1 / a (n + 1) < ∞`, the ratio `a N / N → ∞`. -/
theorem tendsto_ratio_atTop {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Tendsto (fun N : ℕ ↦ a N / (N : ℝ)) atTop atTop := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [tendsto_atTop_atTop]
  intro B
  let C : ℝ := max B 1 + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith [le_max_right B 1]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_log_div_ratio_zero ha_pos ha_reg hconv).eventually
      (gt_mem_nhds (div_pos hlog2_pos hC_pos)))
  refine ⟨max N₀ 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
  have hN1 : 1 ≤ N := by omega
  have hb_pos : 0 < a N / (N : ℝ) := div_pos (ha_pos N hN1) (Nat.cast_pos.mpr hN1)
  have hlog_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN2)
  have hlt : Real.log 2 / (a N / (N : ℝ)) < Real.log 2 / C :=
    (div_le_div_of_nonneg_right hlog_ge hb_pos.le).trans_lt (hN₀ N ((le_max_left N₀ 2).trans hN))
  have hC_lt : C < a N / (N : ℝ) :=
    (mul_lt_mul_iff_right₀ hlog2_pos).mp ((div_lt_div_iff₀ hb_pos hC_pos).mp hlt)
  exact (by dsimp only [C]; linarith [le_max_left B 1] : B ≤ C).trans hC_lt.le

/-- For a positive regular sequence `a` with `∑ 1 / a (n + 1) < ∞`, we have `a N → ∞`. -/
theorem tendsto_seq_atTop {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Tendsto a atTop atTop :=
  tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨1, fun N hN ↦ div_le_self (ha_pos N hN).le (by exact_mod_cast hN)⟩)
    (tendsto_ratio_atTop ha_pos ha_reg hconv)

private lemma tendsto_log_ratio_div_ratio_zero {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Tendsto (fun N : ℕ ↦ Real.log (a N / (N : ℝ)) / (a N / (N : ℝ))) atTop (𝓝 0) := by
  have hrat := tendsto_ratio_atTop ha_pos ha_reg hconv
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (a N / (N : ℝ))) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hrat (max B 0 ^ 2)
      exact ⟨N₀, fun N hN ↦ (le_max_left B 0).trans (Real.le_sqrt_of_sq_le (hN₀ N hN))⟩
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsqrt_top)
  · filter_upwards [hrat.eventually (eventually_ge_atTop (1 : ℝ))] with N hN
    exact div_nonneg (Real.log_nonneg hN) (by linarith)
  · filter_upwards [hrat.eventually (eventually_ge_atTop (1 : ℝ))] with N hN
    set y : ℝ := a N / (N : ℝ)
    have hy_pos : 0 < y := by linarith
    have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_eq : Real.log y = 2 * Real.log (Real.sqrt y) := by
      conv_lhs => rw [← Real.sq_sqrt hy_pos.le]
      rw [Real.log_pow, Nat.cast_ofNat]
    have hlog_le : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc Real.log y / y = (2 * Real.log (Real.sqrt y)) / (Real.sqrt y ^ 2) := by
          rw [hlog_eq, Real.sq_sqrt hy_pos.le]
      _ ≤ (2 * Real.sqrt y) / (Real.sqrt y ^ 2) := by gcongr
      _ = 2 / Real.sqrt y := by field_simp [hs_pos.ne']

/-- **Kronecker's lemma**: if `a n > 0` is non-decreasing on `{n | 1 ≤ n}` with `a N → ∞` and the
series `∑_{n=1}^N x n / a n` converges to a finite limit `L`, then
`(∑_{n=1}^N x n) / a N → 0` as `N → ∞`. -/
theorem kronecker_lemma {x a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_mono : MonotoneOn a {n : ℕ | 1 ≤ n}) (ha_top : Tendsto a atTop atTop)
    (hsum : ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, x n / a n) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, x n) / a N) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hsum
  let s : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, x n / a n
  have hsbp : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, x n =
        a N * (s N - L) - ∑ n ∈ Finset.Ico 1 N, (a (n + 1) - a n) * (s n - L) + a 1 * L := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      have hs1 : s 1 = x 1 / a 1 := by simp [s]
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
        sub_zero, hs1]
      field_simp [(ha_pos 1 le_rfl).ne']; ring
    | succ N hN ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hs_diff : s (N + 1) - s N = x (N + 1) / a (N + 1) := by
        dsimp only [s]; rw [hIcc, Finset.sum_insert (by simp), add_sub_cancel_right]
      have hxN1 : x (N + 1) = a (N + 1) * (s (N + 1) - s N) := by
        rw [hs_diff, mul_div_cancel₀ _ (ha_pos (N + 1) (by omega)).ne']
      rw [hIcc, Finset.sum_insert (by simp), ih, hxN1, Finset.sum_Ico_succ_top hN]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀', hN₀'⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by linarith)
  let N₀ : ℕ := max N₀' 1
  have hN₀1 : 1 ≤ N₀ := le_max_right N₀' 1
  have hN₀_bound : ∀ n : ℕ, N₀ ≤ n → |s n - L| < ε / 3 := fun n hn ↦ by
    simpa only [Real.dist_eq] using hN₀' n ((le_max_left N₀' 1).trans hn)
  let C : ℝ := |a 1 * L| + |∑ n ∈ Finset.Ico 1 N₀, (a (n + 1) - a n) * (s n - L)|
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((tendsto_const_nhds (x := C)).div_atTop ha_top).eventually
      (gt_mem_nhds (by linarith : 0 < ε / 3)))
  refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := (le_max_left N₀ N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right N₀ N₁).trans hN
  have hN1 : 1 ≤ N := hN₀1.trans hNN₀
  have haN_pos : 0 < a N := ha_pos N hN1
  have htail_le : |∑ n ∈ Finset.Ico N₀ N, (a (n + 1) - a n) * (s n - L)| ≤ a N * (ε / 3) := by
    have h2 : ∑ n ∈ Finset.Ico N₀ N, |(a (n + 1) - a n) * (s n - L)| ≤
        ∑ n ∈ Finset.Ico N₀ N, (a (n + 1) - a n) * (ε / 3) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnN₀ : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
      have hdiff_nn : 0 ≤ a (n + 1) - a n :=
        sub_nonneg.mpr (ha_mono (hN₀1.trans hnN₀) (Nat.succ_pos n) (Nat.le_succ n))
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_left (hN₀_bound n hnN₀).le hdiff_nn
    have h3 : ∑ n ∈ Finset.Ico N₀ N, (a (n + 1) - a n) * (ε / 3) = (a N - a N₀) * (ε / 3) := by
      rw [← Finset.sum_mul, sum_Ico_telescope a hNN₀]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (h2.trans (h3.le.trans (by
      have := ha_pos N₀ hN₀1; nlinarith)))
  have hhead_le : |a N * (s N - L)| ≤ a N * (ε / 3) := by
    rw [abs_mul, abs_of_pos haN_pos]
    exact mul_le_mul_of_nonneg_left (hN₀_bound N hNN₀).le haN_pos.le
  have hsum_abs : |∑ n ∈ Finset.Icc 1 N, x n| ≤ 2 * (a N * (ε / 3)) + C := by
    rw [hsbp N hN1, ← Finset.sum_Ico_consecutive (fun n ↦ (a (n + 1) - a n) * (s n - L)) hN₀1 hNN₀]
    set P₁ := ∑ n ∈ Finset.Ico 1 N₀, (a (n + 1) - a n) * (s n - L)
    set P₂ := ∑ n ∈ Finset.Ico N₀ N, (a (n + 1) - a n) * (s n - L)
    have hrew : a N * (s N - L) - (P₁ + P₂) + a 1 * L =
        (a N * (s N - L) - P₂) + (a 1 * L - P₁) := by ring
    rw [hrew]
    have h1 := abs_add_le (a N * (s N - L) - P₂) (a 1 * L - P₁)
    have h2 := abs_sub (a N * (s N - L)) P₂
    have h3 := abs_sub (a 1 * L) P₁
    dsimp only [C]
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos haN_pos]
  have hdiv_le : |∑ n ∈ Finset.Icc 1 N, x n| / a N ≤ 2 * (ε / 3) + C / a N := by
    have h := div_le_div_of_nonneg_right hsum_abs haN_pos.le
    rwa [show (2 * (a N * (ε / 3)) + C) / a N = 2 * (ε / 3) + C / a N by
      field_simp [haN_pos.ne']] at h
  linarith [hN₁ N hNN₁]

end RegularSequencesAndKronecker

/-! ### 3. Case 2: Convergent Series (`∑ 1 / a(n) < ∞`) -/

section ConvergentCase

/-- Truncated $n$-th digit $\ell_n^*(x) = \ell_n(x) \cdot \mathbf{1}_{\{\ell_n(x) \le a(n)\}}$
at level `a n`. -/
noncomputable def truncDigitAt (θ : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if (thetaDigit θ n x : ℝ) ≤ a n then (thetaDigit θ n x : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2601_13296.truncDigitAt`. -/
theorem truncDigitAt_def (θ : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    truncDigitAt θ a n x =
      if (thetaDigit θ n x : ℝ) ≤ a n then (thetaDigit θ n x : ℝ) else 0 := by rfl

@[simp, grind =]
theorem truncDigitAt_zero_left (θ : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    truncDigitAt θ a 0 x = 0 := by simp [truncDigitAt_def]

/-- Partial sum $S_N^*(x) = \sum_{n=1}^N \ell_n^*(x)$ of truncated digits. -/
noncomputable def truncSumAt (θ : ℝ) (a : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, truncDigitAt θ a n x

/-- Definitional unfolding of `Papers.arxiv_2601_13296.truncSumAt`. -/
theorem truncSumAt_def (θ : ℝ) (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    truncSumAt θ a N x = ∑ n ∈ Finset.Icc 1 N, truncDigitAt θ a n x := by rfl

@[simp, grind =]
theorem truncSumAt_zero (θ : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    truncSumAt θ a 0 x = 0 := by simp [truncSumAt_def]

/-- Nonnegativity of `truncDigitAt`. -/
theorem truncDigitAt_nonneg (θ : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ truncDigitAt θ a n x := by
  rw [truncDigitAt_def]; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Pointwise comparison `truncDigitAt θ a n x ≤ (thetaDigit θ n x : ℝ)`. -/
theorem truncDigitAt_le_thetaDigit (θ : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    truncDigitAt θ a n x ≤ (thetaDigit θ n x : ℝ) := by
  rw [truncDigitAt_def]; split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

private lemma truncDigitAt_le_max (θ : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    truncDigitAt θ a n x ≤ max 0 (a n) := by
  rw [truncDigitAt_def]; split_ifs with h
  · exact h.trans (le_max_right 0 (a n))
  · exact le_max_left 0 (a n)

private lemma measurable_truncDigitAt_blockSigma (θ : ℝ) (a : ℕ → ℝ) (j : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i x ↦ thetaDigit θ (i + 1) x) {j}]
      (truncDigitAt θ a (j + 1)) := by
  let g : ℕ → ℝ := fun k ↦ if (k : ℝ) ≤ a (j + 1) then (k : ℝ) else 0
  have hcomp : truncDigitAt θ a (j + 1) = g ∘ fun x ↦ thetaDigit θ (j + 1) x := rfl
  rw [hcomp]
  exact (measurable_of_countable g).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i x ↦ thetaDigit θ (i + 1) x) (Set.mem_singleton j))

/-- Global Borel measurability of `truncDigitAt θ a n`. -/
theorem measurable_truncDigitAt (θ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (truncDigitAt θ a n) := by
  let g : ℕ → ℝ := fun k ↦ if (k : ℝ) ≤ a n then (k : ℝ) else 0
  have hcomp : truncDigitAt θ a n = g ∘ thetaDigit θ n := rfl
  rw [hcomp]
  exact (measurable_of_countable g).comp (measurable_thetaDigit θ n)

/-- Square-integrability of `truncDigitAt θ a n` under `thetaGaussMeasure θ` (`0 < θ`). -/
theorem memLp_truncDigitAt {θ : ℝ} (hθ : 0 < θ) (a : ℕ → ℝ) (n : ℕ) :
    MemLp (truncDigitAt θ a n) 2 (thetaGaussMeasure θ) := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  refine MemLp.of_bound (measurable_truncDigitAt θ a n).aestronglyMeasurable (max 0 (a n))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (truncDigitAt_nonneg θ a n x)]
  exact truncDigitAt_le_max θ a n x

private lemma ae_le_thetaDigit {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x ∂thetaGaussMeasure θ, m ≤ thetaDigit θ n x := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hmeas : MeasurableSet {x : ℝ | m ≤ thetaDigit θ n x} :=
    (MeasurableSet.of_discrete (s := Set.Ici m)).preimage (measurable_thetaDigit θ n)
  have hprob : (thetaGaussMeasure θ).real {x : ℝ | m ≤ thetaDigit θ n x} = 1 := by
    rw [thetaGaussMeasure_real_thetaDigit_ge_univ hθ hm hθm hn le_rfl, ← hθm, div_self hlog_pos.ne']
  have hcompl : (thetaGaussMeasure θ).real {x : ℝ | m ≤ thetaDigit θ n x}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hmeas, hprob, sub_self]
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top (thetaGaussMeasure θ) _)).mp hcompl

private lemma integral_trunc_eq_sum {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (ha_n : 0 ≤ a n)
    (f : ℕ → ℝ) :
    ∫ x, (if (thetaDigit θ n x : ℝ) ≤ a n then f (thetaDigit θ n x) else 0)
        ∂(thetaGaussMeasure θ) =
      ∑ k ∈ Finset.Icc m (Nat.floor (a n)),
        f k * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + θ ^ 2)) := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  let K : ℕ := Nat.floor (a n)
  have hae : (fun x : ℝ ↦ if (thetaDigit θ n x : ℝ) ≤ a n then f (thetaDigit θ n x) else 0) =ᵐ[
      thetaGaussMeasure θ]
      fun x : ℝ ↦ ∑ k ∈ Finset.Icc m K,
        ({y : ℝ | thetaDigit θ n y = k}).indicator (fun _ ↦ f k) x := by
    filter_upwards [ae_le_thetaDigit hθ hm hθm hn] with x hxm
    by_cases hle : (thetaDigit θ n x : ℝ) ≤ a n
    · have hmem : thetaDigit θ n x ∈ Finset.Icc m K :=
        Finset.mem_Icc.mpr ⟨hxm, (Nat.le_floor_iff ha_n).mpr hle⟩
      simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (thetaDigit θ n x)]
      · simp
      · intro k _ hkne
        exact Set.indicator_of_notMem (fun (h : thetaDigit θ n x = k) ↦ hkne h.symm) _
      · intro hnot; exact absurd hmem hnot
    · have hnotmem : thetaDigit θ n x ∉ Finset.Icc m K := fun hmem ↦
        hle ((Nat.le_floor_iff ha_n).mp (Finset.mem_Icc.mp hmem).2)
      simp only [hle, ↓reduceIte]
      exact (Finset.sum_eq_zero fun k hk ↦
        Set.indicator_of_notMem (fun (h : thetaDigit θ n x = k) ↦ hnotmem (h ▸ hk)) _).symm
  rw [integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmeas_k : MeasurableSet {y : ℝ | thetaDigit θ n y = k} :=
      (MeasurableSet.of_discrete (s := {k})).preimage (measurable_thetaDigit θ n)
    rw [integral_indicator_const _ hmeas_k, smul_eq_mul, mul_comm,
      thetaGaussMeasure_real_thetaDigit_eq hθ hm hθm hn (Finset.mem_Icc.mp hk).1]
  · intro k _
    exact (integrable_const (f k)).indicator
      ((MeasurableSet.of_discrete (s := {k})).preimage (measurable_thetaDigit θ n))

private lemma log_cyl_le_inv_sq {k : ℕ} (hk : 1 ≤ k) :
    Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) ≤ 1 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)))]
  exact h1.trans (one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith))

private lemma harmonic_sum_le_one_add_log (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + Real.log (max 1 (K : ℝ)) := by
  rcases eq_or_ne K 0 with rfl | hK0
  · simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    have hrew : ∑ k ∈ Finset.Icc 2 K, (1 / (k : ℝ)) =
        ∑ j ∈ Finset.Ico 1 K, (1 / ((j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range, show Finset.Icc 2 K = Finset.Ico 2 (K + 1) by rfl,
        Finset.sum_Ico_eq_sum_range, show K + 1 - 2 = K - 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 2; omega
    have hstep : ∀ j ∈ Finset.Ico 1 K,
        1 / ((j + 1 : ℕ) : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1
      have hlb := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((j + 1 : ℕ) : ℝ) / (j : ℝ))
      rw [Real.log_div (by positivity) hj_pos.ne'] at hlb
      rwa [show 1 - (((j + 1 : ℕ) : ℝ) / (j : ℝ))⁻¹ = 1 / ((j + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hj_pos.ne']; ring] at hlb
    have hsum_le : ∑ j ∈ Finset.Ico 1 K, (1 / ((j + 1 : ℕ) : ℝ)) ≤ Real.log (K : ℝ) := by
      have htele := sum_Ico_telescope (fun k : ℕ ↦ Real.log (k : ℝ)) hK1
      simpa only [Nat.cast_one, Real.log_one, sub_zero] using
        (Finset.sum_le_sum hstep).trans_eq htele
    rw [hrew, max_eq_right (by exact_mod_cast hK1 : (1 : ℝ) ≤ K)]
    linarith

/-- First Borel–Cantelli lemma for the truncation events: when `∑ 1 / a (n + 1) < ∞` and `a` is
positive and regular, for `thetaGaussMeasure θ`-almost every `x`, eventually
`(thetaDigit θ n x : ℝ) ≤ a n`. -/
theorem ae_eventually_thetaDigit_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    ∀ᵐ x ∂thetaGaussMeasure θ, ∀ᶠ n in atTop, (thetaDigit θ n x : ℝ) ≤ a n := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  let B : ℕ → Set ℝ := fun n ↦ {x : ℝ | a (n + 1) < (thetaDigit θ (n + 1) x : ℝ)}
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_seq_atTop ha_pos ha_reg hconv).eventually (eventually_ge_atTop (m : ℝ)))
  have hB_tail : ∀ j : ℕ, (thetaGaussMeasure θ).real (B (j + N)) ≤
      (1 / Real.log (1 + θ ^ 2)) * (1 / a (j + N + 1)) := fun j ↦ by
    have ha_j : 0 < a (j + N + 1) := ha_pos (j + N + 1) (Nat.succ_pos _)
    let k : ℕ := Nat.floor (a (j + N + 1))
    have hmk : m ≤ k := Nat.le_floor (hN (j + N + 1) (by omega))
    have hset : B (j + N) = {x : ℝ | k < thetaDigit θ (j + N + 1) x} := by
      ext x; simp only [B, Set.mem_ofPred_eq]; rw [← not_le, ← not_le, Nat.le_floor_iff ha_j.le]
    rw [hset, thetaGaussMeasure_real_thetaDigit_gt hθ hm hθm (Nat.succ_pos _) (by omega),
      div_eq_mul_inv, mul_comm, one_div (Real.log (1 + θ ^ 2))]
    have hlog_ub : Real.log (1 + 1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((k : ℝ) + 1))]
    exact mul_le_mul_of_nonneg_left
      (hlog_ub.trans (one_div_le_one_div_of_le ha_j (Nat.lt_floor_add_one _).le))
      (inv_nonneg.mpr hlog_pos.le)
  have hB_sum : Summable (fun n : ℕ ↦ (thetaGaussMeasure θ).real (B n)) :=
    (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hB_tail
      ((((summable_nat_add_iff N).mpr hconv).mul_left (1 / Real.log (1 + θ ^ 2))).congr fun j ↦ by
        simp only [Nat.add_assoc, Nat.add_comm N 1]))
  have hae_not : ∀ᵐ x ∂thetaGaussMeasure θ, x ∉ limsup B atTop := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      measure_limsup_eq_zero_of_summable_measureReal hB_sum
  filter_upwards [hae_not] with x hx
  rw [limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.mem_iInter] at hx
  push Not at hx
  obtain ⟨N₀, hN₀⟩ := hx
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hN₀
  push Not at hN₀
  refine eventually_atTop.mpr ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hnotB := hN₀ (n - 1) (by omega)
  simp only [B, Set.mem_ofPred_eq, not_lt, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hnotB
  exact hnotB

/-- Negligibility of the untruncated remainder: under `∑ 1 / a(n) < ∞` and regularity of `a`,
`((thetaDigitSum θ N x : ℝ) - truncSumAt θ a N x) / a N → 0` `thetaGaussMeasure θ`-almost
surely. -/
theorem ae_tendsto_thetaDigitSum_sub_truncSumAt_div_zero {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    ∀ᵐ x ∂thetaGaussMeasure θ,
      Tendsto (fun N : ℕ ↦ ((thetaDigitSum θ N x : ℝ) - truncSumAt θ a N x) / a N)
        atTop (𝓝 0) := by
  have ha_top := tendsto_seq_atTop ha_pos ha_reg hconv
  filter_upwards [ae_eventually_thetaDigit_le hθ hm hθm ha_pos ha_reg hconv] with x hx
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hx
  let R : ℝ := (thetaDigitSum θ N₀ x : ℝ) - truncSumAt θ a N₀ x
  have hev : (fun N : ℕ ↦ ((thetaDigitSum θ N x : ℝ) - truncSumAt θ a N x) / a N) =ᶠ[atTop]
      fun N : ℕ ↦ R / a N := by
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    dsimp only; congr 1; dsimp only [R]
    rw [thetaDigitSum_def, truncSumAt_def, thetaDigitSum_def, truncSumAt_def,
      Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (f := fun n ↦ (thetaDigit θ n x : ℝ) - truncDigitAt θ a n x)
      (Finset.Icc_subset_Icc_right hN) fun n hn hn0 ↦ ?_).symm
    have hn_gt : N₀ < n := by
      have h1 := Finset.mem_Icc.mp hn
      by_contra hle; exact hn0 (Finset.mem_Icc.mpr ⟨h1.1, not_lt.mp hle⟩)
    simp only [truncDigitAt_def, hN₀ n hn_gt.le, ↓reduceIte, sub_self]
  exact (tendsto_const_nhds.div_atTop ha_top).congr' hev.symm

/-- Mean bound for a single truncated digit: for `1 ≤ n` and `0 < a n`,
`∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ) ≤
(1 / Real.log (1 + θ ^ 2)) * (1 + Real.log (max 1 (a n)))`. -/
theorem integral_truncDigitAt_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ) ≤
      (1 / Real.log (1 + θ ^ 2)) * (1 + Real.log (max 1 (a n))) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have ha_n : 0 < a n := ha_pos n hn
  change ∫ x, (if (thetaDigit θ n x : ℝ) ≤ a n then (thetaDigit θ n x : ℝ) else 0)
      ∂(thetaGaussMeasure θ) ≤ _
  rw [integral_trunc_eq_sum hθ hm hθm hn ha_n.le (fun k : ℕ ↦ (k : ℝ))]
  let K : ℕ := Nat.floor (a n)
  have h1 : ∑ k ∈ Finset.Icc m K,
      (k : ℝ) * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + θ ^ 2)) ≤
      (1 / Real.log (1 + θ ^ 2)) * ∑ k ∈ Finset.Icc m K, (1 / (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := hm.trans (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    calc (k : ℝ) * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + θ ^ 2))
        ≤ (k : ℝ) * ((1 / (k : ℝ) ^ 2) / Real.log (1 + θ ^ 2)) := by
          gcongr; exact log_cyl_le_inv_sq hk1
      _ = 1 / Real.log (1 + θ ^ 2) * (1 / (k : ℝ)) := by field_simp [hk_pos.ne', hlog_pos.ne']
  have h2 : ∑ k ∈ Finset.Icc m K, (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hm) fun _ _ _ ↦ by positivity
  have h3 : Real.log (max 1 (K : ℝ)) ≤ Real.log (max 1 (a n)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
      (max_le_max_left 1 (Nat.floor_le ha_n.le))
  exact h1.trans (mul_le_mul_of_nonneg_left
    (h2.trans ((harmonic_sum_le_one_add_log K).trans (by linarith)))
    (one_div_nonneg.mpr hlog_pos.le))

/-- Mean term convergence: under `∑ 1 / a (n + 1) < ∞` and regularity of `a`, the normalized sum
of truncated expectations
`(∑ n ∈ Finset.Icc 1 N, ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ)) / a N` tends to `0`. -/
theorem tendsto_sum_integral_truncDigitAt_div_zero {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ)) / a N)
      atTop (𝓝 0) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have ha_mono := monotoneOn_of_regular ha_pos ha_reg
  have hrat := tendsto_ratio_atTop ha_pos ha_reg hconv
  have hseq := tendsto_seq_atTop ha_pos ha_reg hconv
  let C : ℝ := 1 / Real.log (1 + θ ^ 2)
  have hC_nn : 0 ≤ C := one_div_nonneg.mpr hlog_pos.le
  have hupper : Tendsto (fun N : ℕ ↦ C * (1 / (a N / (N : ℝ)) +
      Real.log (N : ℝ) / (a N / (N : ℝ)) +
      Real.log (a N / (N : ℝ)) / (a N / (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (((tendsto_const_nhds.div_atTop hrat).add
        (tendsto_log_div_ratio_zero ha_pos ha_reg hconv)).add
        (tendsto_log_ratio_div_ratio_zero ha_pos ha_reg hconv)).const_mul C
  refine squeeze_zero' ?_ ?_ hupper
  · exact eventually_atTop.mpr ⟨1, fun N hN ↦ div_nonneg
      (Finset.sum_nonneg fun n _ ↦ integral_nonneg fun x ↦ truncDigitAt_nonneg θ a n x)
      (ha_pos N hN).le⟩
  · filter_upwards [eventually_ge_atTop 1, hseq.eventually (eventually_ge_atTop (1 : ℝ)),
      hrat.eventually (eventually_ge_atTop (1 : ℝ))] with N hN1 haN_ge hbN_ge
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have haN_pos : 0 < a N := ha_pos N hN1
    have hbN_pos : 0 < a N / (N : ℝ) := div_pos haN_pos hN_pos
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ) ≤
        (N : ℝ) * (C * (1 + Real.log (a N))) := by
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ) ≤ C * (1 + Real.log (a N)) :=
        fun n hn ↦ by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hlog_le : Real.log (max 1 (a n)) ≤ Real.log (a N) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
              (max_le haN_ge (ha_mono hn1 hN1 (Finset.mem_Icc.mp hn).2))
          exact (integral_truncDigitAt_le hθ hm hθm ha_pos hn1).trans
            (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
      calc ∑ n ∈ Finset.Icc 1 N, ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ)
          ≤ ∑ _n ∈ Finset.Icc 1 N, (C * (1 + Real.log (a N))) := Finset.sum_le_sum hterm
        _ = (N : ℝ) * (C * (1 + Real.log (a N))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hlog_split : Real.log (a N) = Real.log (N : ℝ) + Real.log (a N / (N : ℝ)) := by
      conv_lhs => rw [← mul_div_cancel₀ (a N) hN_pos.ne']
      exact Real.log_mul hN_pos.ne' hbN_pos.ne'
    calc (∑ n ∈ Finset.Icc 1 N, ∫ x, truncDigitAt θ a n x ∂(thetaGaussMeasure θ)) / a N
        ≤ ((N : ℝ) * (C * (1 + Real.log (a N)))) / a N :=
          div_le_div_of_nonneg_right hsum_le haN_pos.le
      _ = C * ((1 + Real.log (a N)) / (a N / (N : ℝ))) := by
          field_simp [hN_pos.ne', haN_pos.ne']
      _ = C * (1 / (a N / (N : ℝ)) + Real.log (N : ℝ) / (a N / (N : ℝ)) +
            Real.log (a N / (N : ℝ)) / (a N / (N : ℝ))) := by rw [hlog_split]; ring

/-- Variance bound for a single truncated digit: for `1 ≤ n` and `0 < a n`,
`Var[truncDigitAt θ a n; thetaGaussMeasure θ] ≤ (1 / Real.log (1 + θ ^ 2)) * a n`. -/
theorem variance_truncDigitAt_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    {n : ℕ} (hn : 1 ≤ n) :
    Var[truncDigitAt θ a n; thetaGaussMeasure θ] ≤ (1 / Real.log (1 + θ ^ 2)) * a n := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have ha_n : 0 < a n := ha_pos n hn
  have hvar_le : Var[truncDigitAt θ a n; thetaGaussMeasure θ] ≤
      ∫ x, (truncDigitAt θ a n x) ^ 2 ∂(thetaGaussMeasure θ) := by
    rw [variance_eq_sub (memLp_truncDigitAt hθ a n)]
    simpa only [Pi.pow_apply] using sub_le_self _ (sq_nonneg _)
  have hsq_eq : (fun x ↦ (truncDigitAt θ a n x) ^ 2) =
      fun x ↦ if (thetaDigit θ n x : ℝ) ≤ a n then (thetaDigit θ n x : ℝ) ^ 2 else 0 := by
    ext x; rw [truncDigitAt_def]; split_ifs <;> simp
  rw [hsq_eq, integral_trunc_eq_sum hθ hm hθm hn ha_n.le (fun k : ℕ ↦ (k : ℝ) ^ 2)] at hvar_le
  let K : ℕ := Nat.floor (a n)
  have h1 : ∑ k ∈ Finset.Icc m K,
      (k : ℝ) ^ 2 * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + θ ^ 2)) ≤
      ∑ _k ∈ Finset.Icc m K, (1 / Real.log (1 + θ ^ 2)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := hm.trans (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    calc (k : ℝ) ^ 2 * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + θ ^ 2))
        ≤ (k : ℝ) ^ 2 * ((1 / (k : ℝ) ^ 2) / Real.log (1 + θ ^ 2)) := by
          gcongr; exact log_cyl_le_inv_sq hk1
      _ = 1 / Real.log (1 + θ ^ 2) := by field_simp [hk_pos.ne', hlog_pos.ne']
  have hcard : ((Finset.Icc m K).card : ℝ) ≤ a n :=
    (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega : (Finset.Icc m K).card ≤ K)).trans
      (Nat.floor_le ha_n.le)
  exact hvar_le.trans (by
    calc ∑ k ∈ Finset.Icc m K,
          (k : ℝ) ^ 2 * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + θ ^ 2))
        ≤ ((Finset.Icc m K).card : ℝ) * (1 / Real.log (1 + θ ^ 2)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using h1
      _ = (1 / Real.log (1 + θ ^ 2)) * ((Finset.Icc m K).card : ℝ) := mul_comm _ _
      _ ≤ (1 / Real.log (1 + θ ^ 2)) * a n :=
          mul_le_mul_of_nonneg_left hcard (one_div_nonneg.mpr hlog_pos.le))

/-- Summability of normalized variances: under `∑ 1 / a (n + 1) < ∞`, the series
`∑ Var[truncDigitAt θ a (n + 1)] / a (n + 1) ^ 2` converges. -/
theorem summable_variance_truncDigitAt_div_sq {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Summable (fun n : ℕ ↦
      Var[truncDigitAt θ a (n + 1); thetaGaussMeasure θ] / (a (n + 1)) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (fun n ↦ ?_) (hconv.mul_left (1 / Real.log (1 + θ ^ 2)))
  have ha_n : 0 < a (n + 1) := ha_pos (n + 1) (Nat.succ_pos n)
  calc Var[truncDigitAt θ a (n + 1); thetaGaussMeasure θ] / (a (n + 1)) ^ 2
      ≤ ((1 / Real.log (1 + θ ^ 2)) * a (n + 1)) / (a (n + 1)) ^ 2 :=
        div_le_div_of_nonneg_right
          (variance_truncDigitAt_le hθ hm hθm ha_pos (Nat.succ_pos n)) (sq_nonneg _)
    _ = 1 / Real.log (1 + θ ^ 2) * (1 / a (n + 1)) := by field_simp [ha_n.ne']

/-- Summability of normalized off-diagonal covariances: under `∑ 1 / a (n + 1) < ∞` and regularity
of `a`, `∑_{p < q} |cov[ℓ*_{p+1}, ℓ*_{q+1}]| / (a(p+1) a(q+1))` is summable. -/
theorem summable_covariance_truncDigitAt_div_prod {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    Summable (fun p : ℕ × ℕ ↦
      if p.1 < p.2 then
        |cov[truncDigitAt θ a (p.1 + 1), truncDigitAt θ a (p.2 + 1); thetaGaussMeasure θ]| /
          (a (p.1 + 1) * a (p.2 + 1))
      else 0) := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have ha_mono := monotoneOn_of_regular ha_pos ha_reg
  let C : ℝ := 1 / Real.log (1 + θ ^ 2)
  have hC_pos : 0 < C := one_div_pos.mpr hlog_pos
  have hpsi_sum : Summable (fun k : ℕ ↦ thetaPsiRate m (k + 1)) :=
    (summable_thetaPsiRate hm).comp_injective Nat.succ_injective
  let g : ℕ × ℕ → ℝ := fun p ↦
    if p.1 < p.2 then C * (1 / a (p.1 + 1)) * thetaPsiRate m (p.2 - p.1) else 0
  have hterm_le : ∀ p : ℕ × ℕ,
      (if p.1 < p.2 then
          |cov[truncDigitAt θ a (p.1 + 1), truncDigitAt θ a (p.2 + 1); thetaGaussMeasure θ]| /
            (a (p.1 + 1) * a (p.2 + 1))
        else 0) ≤ g p := fun p ↦ by
    dsimp only [g]; split_ifs with hlt
    · have ha1 : 0 < a (p.1 + 1) := ha_pos (p.1 + 1) (Nat.succ_pos _)
      have ha2 : 0 < a (p.2 + 1) := ha_pos (p.2 + 1) (Nat.succ_pos _)
      have hprod_pos : 0 < a (p.1 + 1) * a (p.2 + 1) := mul_pos ha1 ha2
      have hcov := psiMixing_covariance_bound (isPsiMixing_thetaDigit hθ hm hθm)
        (fun j ↦ measurable_thetaDigit θ (j + 1)) (one_le_thetaPsiRate_zero hm)
        (fun j ↦ measurable_truncDigitAt_blockSigma θ a j)
        (memLp_truncDigitAt hθ a (p.1 + 1)) (memLp_truncDigitAt hθ a (p.2 + 1))
      rw [Nat.dist_eq_sub_of_le hlt.le] at hcov
      have hsqrt_le : √(Var[truncDigitAt θ a (p.1 + 1); thetaGaussMeasure θ] *
            Var[truncDigitAt θ a (p.2 + 1); thetaGaussMeasure θ]) ≤
          C * √(a (p.1 + 1) * a (p.2 + 1)) := by
        have hmul := mul_le_mul (variance_truncDigitAt_le hθ hm hθm ha_pos (Nat.succ_pos p.1))
          (variance_truncDigitAt_le hθ hm hθm ha_pos (Nat.succ_pos p.2))
          (variance_nonneg _ _) (mul_nonneg hC_pos.le ha1.le)
        calc √(Var[truncDigitAt θ a (p.1 + 1); thetaGaussMeasure θ] *
              Var[truncDigitAt θ a (p.2 + 1); thetaGaussMeasure θ])
            ≤ √(C ^ 2 * (a (p.1 + 1) * a (p.2 + 1))) :=
              (Real.sqrt_le_sqrt hmul).trans_eq (congrArg Real.sqrt (by dsimp only [C]; ring))
          _ = C * √(a (p.1 + 1) * a (p.2 + 1)) := by
              rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le]
      have ha12 : a (p.1 + 1) ≤ a (p.2 + 1) :=
        ha_mono (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
      have hdiv_sqrt : √(a (p.1 + 1) * a (p.2 + 1)) / (a (p.1 + 1) * a (p.2 + 1)) ≤
          1 / a (p.1 + 1) := by
        rw [div_le_div_iff₀ hprod_pos ha1, one_mul]
        calc √(a (p.1 + 1) * a (p.2 + 1)) * a (p.1 + 1)
            ≤ √(a (p.1 + 1) * a (p.2 + 1)) * √(a (p.1 + 1) * a (p.2 + 1)) :=
              mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) (Real.sqrt_nonneg _)
          _ = a (p.1 + 1) * a (p.2 + 1) := Real.mul_self_sqrt hprod_pos.le
      calc |cov[truncDigitAt θ a (p.1 + 1), truncDigitAt θ a (p.2 + 1); thetaGaussMeasure θ]| /
            (a (p.1 + 1) * a (p.2 + 1))
          ≤ (thetaPsiRate m (p.2 - p.1) * (C * √(a (p.1 + 1) * a (p.2 + 1)))) /
              (a (p.1 + 1) * a (p.2 + 1)) :=
            div_le_div_of_nonneg_right
              (hcov.trans (mul_le_mul_of_nonneg_left hsqrt_le (thetaPsiRate_pos m _).le))
              hprod_pos.le
        _ = C * (√(a (p.1 + 1) * a (p.2 + 1)) / (a (p.1 + 1) * a (p.2 + 1))) *
              thetaPsiRate m (p.2 - p.1) := by ring
        _ ≤ C * (1 / a (p.1 + 1)) * thetaPsiRate m (p.2 - p.1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_sqrt hC_pos.le) (thetaPsiRate_pos m _).le
    · exact le_rfl
  have hg_sum : Summable g := by
    refine summable_of_sum_le
      (c := (C * ∑' i : ℕ, 1 / a (i + 1)) * ∑' k : ℕ, thetaPsiRate m (k + 1))
      (fun p ↦ by
        dsimp only [g]; split_ifs
        · exact mul_nonneg (mul_nonneg hC_pos.le
            (one_div_nonneg.mpr (ha_pos _ (Nat.succ_pos _)).le)) (thetaPsiRate_pos m _).le
        · exact le_rfl)
      fun s ↦ ?_
    let s₀ : Finset (ℕ × ℕ) := s.filter (fun p ↦ p.1 < p.2)
    let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 - p.1 - 1)
    have hφ_inj : Set.InjOn φ (s₀ : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
      dsimp only [φ] at hf hs; exact Prod.ext hf (by omega)
    let s' : Finset (ℕ × ℕ) := s₀.image φ
    let A : Finset ℕ := s'.image Prod.fst
    let B : Finset ℕ := s'.image Prod.snd
    have hs_eq : ∑ p ∈ s, g p = ∑ q ∈ s', (C * (1 / a (q.1 + 1))) * thetaPsiRate m (q.2 + 1) := by
      dsimp only [g, s₀]; rw [← Finset.sum_filter]
      calc ∑ p ∈ s₀, C * (1 / a (p.1 + 1)) * thetaPsiRate m (p.2 - p.1)
          = ∑ p ∈ s₀, C * (1 / a (p.1 + 1)) * thetaPsiRate m ((p.2 - p.1 - 1) + 1) :=
            Finset.sum_congr rfl fun p hp ↦ by
              have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              rw [show p.2 - p.1 - 1 + 1 = p.2 - p.1 by omega]
        _ = ∑ q ∈ s', (C * (1 / a (q.1 + 1))) * thetaPsiRate m (q.2 + 1) :=
            (Finset.sum_image (f := fun q : ℕ × ℕ ↦
              (C * (1 / a (q.1 + 1))) * thetaPsiRate m (q.2 + 1)) hφ_inj).symm
    have hle_prod : ∑ q ∈ s', (C * (1 / a (q.1 + 1))) * thetaPsiRate m (q.2 + 1) ≤
        (∑ i ∈ A, C * (1 / a (i + 1))) * ∑ k ∈ B, thetaPsiRate m (k + 1) := by
      have hsub : s' ⊆ A ×ˢ B := fun q hq ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
      calc ∑ q ∈ s', (C * (1 / a (q.1 + 1))) * thetaPsiRate m (q.2 + 1)
          ≤ ∑ q ∈ A ×ˢ B, (C * (1 / a (q.1 + 1))) * thetaPsiRate m (q.2 + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              mul_nonneg (mul_nonneg hC_pos.le (one_div_nonneg.mpr (ha_pos _ (Nat.succ_pos _)).le))
                (thetaPsiRate_pos m _).le
        _ = (∑ i ∈ A, C * (1 / a (i + 1))) * ∑ k ∈ B, thetaPsiRate m (k + 1) := by
            simp only [Finset.sum_product, ← Finset.sum_mul_sum]
    rw [hs_eq]
    refine hle_prod.trans (mul_le_mul ?_
      (hpsi_sum.sum_le_tsum B fun _ _ ↦ (thetaPsiRate_pos m _).le)
      (Finset.sum_nonneg fun _ _ ↦ (thetaPsiRate_pos m _).le)
      (mul_nonneg hC_pos.le (tsum_nonneg fun _ ↦
        one_div_nonneg.mpr (ha_pos _ (Nat.succ_pos _)).le)))
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hconv.sum_le_tsum A fun _ _ ↦ one_div_nonneg.mpr (ha_pos _ (Nat.succ_pos _)).le) hC_pos.le
  refine Summable.of_nonneg_of_le (fun _ ↦ ?_) hterm_le hg_sum
  split_ifs
  · exact div_nonneg (abs_nonneg _)
      (mul_pos (ha_pos _ (Nat.succ_pos _)) (ha_pos _ (Nat.succ_pos _))).le
  · exact le_rfl

/-- Centered truncated sum convergence: under `∑ 1 / a (n + 1) < ∞` and regularity of `a`,
`(truncSumAt θ a N x - ∑ n ∈ Finset.Icc 1 N, ∫ y, truncDigitAt θ a n y ∂(thetaGaussMeasure θ)) /
a N → 0` for `thetaGaussMeasure θ`-almost every `x`. -/
theorem ae_tendsto_centered_truncSumAt_div_zero {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    ∀ᵐ x ∂thetaGaussMeasure θ,
      Tendsto
        (fun N : ℕ ↦
          (truncSumAt θ a N x -
              ∑ n ∈ Finset.Icc 1 N, ∫ y, truncDigitAt θ a n y ∂(thetaGaussMeasure θ)) / a N)
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  let μ : Measure ℝ := thetaGaussMeasure θ
  let Y : ℕ → ℝ → ℝ := fun j x ↦
    (truncDigitAt θ a (j + 1) x - ∫ y, truncDigitAt θ a (j + 1) y ∂μ) / a (j + 1)
  have hY_rew : ∀ j : ℕ, Y j = fun x ↦ (a (j + 1))⁻¹ *
      (truncDigitAt θ a (j + 1) x - ∫ y, truncDigitAt θ a (j + 1) y ∂μ) := fun j ↦ by
    ext x; simp [Y, div_eq_inv_mul]
  have hY_blk : ∀ j : ℕ,
      Measurable[TauCeti.Probability.blockSigma (fun i x ↦ thetaDigit θ (i + 1) x) {j}] (Y j) :=
    fun j ↦ ((continuous_sub_right _).div_const _).measurable.comp
      (measurable_truncDigitAt_blockSigma θ a j)
  have hY2 : ∀ j : ℕ, MemLp (Y j) 2 μ := fun j ↦ by
    rw [hY_rew j]; exact ((memLp_truncDigitAt hθ a (j + 1)).sub (memLp_const _)).const_mul _
  have hY0 : ∀ j : ℕ, ∫ x, Y j x ∂μ = 0 := fun j ↦ by
    dsimp only [Y]
    rw [integral_div, integral_sub ((memLp_truncDigitAt hθ a (j + 1)).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hY_var : Summable (fun j : ℕ ↦ Var[Y j; μ]) := by
    have hvar_eq : ∀ j : ℕ,
        Var[Y j; μ] = Var[truncDigitAt θ a (j + 1); μ] / (a (j + 1)) ^ 2 := fun j ↦ by
      rw [hY_rew j, variance_const_mul,
        variance_sub_const (measurable_truncDigitAt θ a (j + 1)).aestronglyMeasurable,
        inv_pow, div_eq_inv_mul]
    simp_rw [hvar_eq]
    exact summable_variance_truncDigitAt_div_sq hθ hm hθm ha_pos hconv
  have hae_series := (isPsiMixing_thetaDigit hθ hm hθm).ae_tendsto_sum_of_summable_variance
    (fun j ↦ measurable_thetaDigit θ (j + 1))
    ((summable_thetaPsiRate hm).comp_injective Nat.succ_injective) hY_blk hY2 hY0 hY_var
  filter_upwards [hae_series] with x ⟨L, hL⟩
  have hsum_Icc : ∃ L' : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (truncDigitAt θ a n x - ∫ y, truncDigitAt θ a n y ∂μ) / a n) atTop (𝓝 L') :=
    ⟨L, hL.congr fun N ↦ by
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Y]; rw [Nat.add_comm 1 j]⟩
  exact (kronecker_lemma ha_pos (monotoneOn_of_regular ha_pos ha_reg)
    (tendsto_seq_atTop ha_pos ha_reg hconv) hsum_Icc).congr fun N ↦ by
      rw [Finset.sum_sub_distrib, truncSumAt_def]

/-- Almost-sure convergence to `0` in the convergent case: when `a` is a positive regular norming
sequence with `∑ 1 / a (n + 1) < ∞`, `(thetaDigitSum θ n x : ℝ) / a n → 0` for
`thetaGaussMeasure θ`-almost every `x`. -/
theorem ae_tendsto_thetaDigitSum_div_zero {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n})
    (hconv : Summable (fun n : ℕ ↦ 1 / a (n + 1))) :
    ∀ᵐ x ∂thetaGaussMeasure θ,
      Tendsto (fun n : ℕ ↦ (thetaDigitSum θ n x : ℝ) / a n) atTop (𝓝 0) := by
  have hmean := tendsto_sum_integral_truncDigitAt_div_zero hθ hm hθm ha_pos ha_reg hconv
  filter_upwards [ae_tendsto_thetaDigitSum_sub_truncSumAt_div_zero hθ hm hθm ha_pos ha_reg hconv,
    ae_tendsto_centered_truncSumAt_div_zero hθ hm hθm ha_pos ha_reg hconv] with x hrem hcent
  have hsum := (hrem.add hcent).add hmean
  simp only [add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring

end ConvergentCase

/-! ### 4. Failure of the Strong Law Dichotomy and Non-Vacuity Witness -/

section MainTheorem

/-- **Failure of the Strong Law for $\theta$-Expansions**: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`,
and any positive regular norming sequence `a` (`n ↦ a n / n` non-decreasing on `{n | 1 ≤ n}`),
- if `∑ 1 / a (n + 1) < ∞`, then `S_{n,θ}(x) / a(n) → 0` for `γ_θ`-almost every `x`;
- if `∑ 1 / a (n + 1) = ∞`, then `limsup S_{n,θ}(x) / a(n) = ⊤` for `γ_θ`-almost every `x`. -/
theorem failure_of_strong_law {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℝ} (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_reg : MonotoneOn (fun n : ℕ ↦ a n / (n : ℝ)) {n : ℕ | 1 ≤ n}) :
    (Summable (fun n : ℕ ↦ 1 / a (n + 1)) →
      ∀ᵐ x ∂thetaGaussMeasure θ,
        Tendsto (fun n : ℕ ↦ (thetaDigitSum θ n x : ℝ) / a n) atTop (𝓝 0)) ∧
    (¬ Summable (fun n : ℕ ↦ 1 / a (n + 1)) →
      ∀ᵐ x ∂thetaGaussMeasure θ,
        limsup (fun n : ℕ ↦ ((thetaDigitSum θ n x : ℝ) / a n : EReal)) atTop = ⊤) :=
  ⟨ae_tendsto_thetaDigitSum_div_zero hθ hm hθm ha_pos ha_reg,
    ae_limsup_thetaDigitSum_div_eq_top hθ hm hθm ha_pos⟩

/-- Concrete non-vacuity witness for `Papers.arxiv_2601_13296.failure_of_strong_law` at
$m = 2$, $\theta = 1 / \sqrt{2}$, instantiating both the convergent branch ($a_1(n) = n^2$) and
the divergent branch ($a_2(n) = n$) on genuine regular norming sequences. -/
theorem failure_of_strong_law_witness :
    let θ : ℝ := 1 / Real.sqrt 2
    let a₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
    let a₂ : ℕ → ℝ := fun n ↦ (n : ℝ)
    (0 < θ ∧ θ < 1 ∧ Irrational θ ∧ θ ^ 2 = 1 / (2 : ℝ)) ∧
      ((∀ n, 1 ≤ n → 0 < a₁ n) ∧
        MonotoneOn (fun n : ℕ ↦ a₁ n / (n : ℝ)) {n : ℕ | 1 ≤ n} ∧
        Summable (fun n : ℕ ↦ 1 / a₁ (n + 1)) ∧
        ∀ᵐ x ∂thetaGaussMeasure θ,
          Tendsto (fun n : ℕ ↦ (thetaDigitSum θ n x : ℝ) / a₁ n) atTop (𝓝 0)) ∧
      ((∀ n, 1 ≤ n → 0 < a₂ n) ∧
        MonotoneOn (fun n : ℕ ↦ a₂ n / (n : ℝ)) {n : ℕ | 1 ≤ n} ∧
        ¬ Summable (fun n : ℕ ↦ 1 / a₂ (n + 1)) ∧
        ∀ᵐ x ∂thetaGaussMeasure θ,
          limsup (fun n : ℕ ↦ ((thetaDigitSum θ n x : ℝ) / a₂ n : EReal)) atTop = ⊤) := by
  let θ : ℝ := 1 / Real.sqrt 2
  let a₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
  let a₂ : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hsqrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_pos : 0 < θ := one_div_pos.mpr (zero_lt_one.trans hsqrt)
  have hθ_lt : θ < 1 := (div_lt_one (zero_lt_one.trans hsqrt)).mpr hsqrt
  have hθ_irr : Irrational θ := by
    rw [show θ = (Real.sqrt 2)⁻¹ from one_div _]; exact irrational_sqrt_two.inv
  have hθ_sq : θ ^ 2 = 1 / (2 : ℝ) := by
    dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hm2 : 1 ≤ (2 : ℕ) := by decide
  have ha₁_pos : ∀ n, 1 ≤ n → 0 < a₁ n := fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp only [a₁]; positivity
  have ha₁_reg : MonotoneOn (fun n : ℕ ↦ a₁ n / (n : ℝ)) {n : ℕ | 1 ≤ n} := fun p hp q hq hpq ↦ by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    dsimp only [a₁]; rw [sq, mul_div_cancel_right₀ _ hp0, sq, mul_div_cancel_right₀ _ hq0]
    exact_mod_cast hpq
  have ha₁_conv : Summable (fun n : ℕ ↦ 1 / a₁ (n + 1)) := by
    simpa only [a₁, one_div] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  have ha₂_pos : ∀ n, 1 ≤ n → 0 < a₂ n := fun n hn ↦ Nat.cast_pos.mpr hn
  have ha₂_reg : MonotoneOn (fun n : ℕ ↦ a₂ n / (n : ℝ)) {n : ℕ | 1 ≤ n} := fun p hp q hq _ ↦ by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    dsimp only [a₂]; rw [div_self hp0, div_self hq0]
  have ha₂_div : ¬ Summable (fun n : ℕ ↦ 1 / a₂ (n + 1)) := by
    simpa only [a₂, one_div] using (summable_nat_add_iff 1).not.mpr Real.not_summable_natCast_inv
  exact ⟨⟨hθ_pos, hθ_lt, hθ_irr, hθ_sq⟩,
    ⟨ha₁_pos, ha₁_reg, ha₁_conv,
      (failure_of_strong_law hθ_pos hm2 hθ_sq ha₁_pos ha₁_reg).1 ha₁_conv⟩,
    ⟨ha₂_pos, ha₂_reg, ha₂_div,
      (failure_of_strong_law hθ_pos hm2 hθ_sq ha₂_pos ha₂_reg).2 ha₂_div⟩⟩

end MainTheorem

end Papers.arxiv_2601_13296
