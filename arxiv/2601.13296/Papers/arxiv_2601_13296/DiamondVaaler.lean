module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_13296.Khinchine

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

/-!
# Diamond–Vaaler Strong Law of Large Numbers for $\theta$-Expansions

This module establishes the negligibility of the maximal partial quotient $L_{n,\theta}$ in
$\gamma_\theta$-probability (Lemma 4.1) and gives a complete almost-sure proof of the
Diamond–Vaaler Strong Law of Large Numbers for the trimmed digit sum
$(S_{n,\theta}(x) - L_{n,\theta}(x)) / (n \log n)$ (Theorem 1.4), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.tendsto_measureReal_thetaDigitMax_div_gt`,
  `Papers.arxiv_2601_13296.tendsto_measure_thetaDigitMax_div_gt`: convergence in
  $\gamma_\theta$-probability of $L_{n,\theta} / (n \log n)$ to $0$ (Lemma 4.1), in real-valued
  and `ℝ≥0∞`-valued measure forms.
- `Papers.arxiv_2601_13296.truncDigitSum_sub_le_sub_max_and_le`: deterministic sandwich relating
  $S_{n,\theta} - L_{n,\theta}$ to the truncated sum $S_{n,\theta}^{(b)}$ when at most one digit in
  $\{1, \ldots, n\}$ exceeds $b$.
- `Papers.arxiv_2601_13296.measureReal_two_digits_gt_le`: $\psi$-mixing double-exceedance tail
  bound on the probability that two distinct digits in $\{1, \ldots, n\}$ exceed $b$.
- `Papers.arxiv_2601_13296.ae_tendsto_subseq_thetaDigitSum_sub_thetaDigitMax`: almost-sure
  convergence of $(S_{n_k,\theta} - L_{n_k,\theta}) / (n_k \log n_k)$ along every lacunary
  subsequence $n_k = \lfloor (1 + \delta)^k \rfloor$ ($\delta > 0$).
- `Papers.arxiv_2601_13296.diamond_vaaler_strong_law`,
  `Papers.arxiv_2601_13296.diamond_vaaler_strong_law_Icc`,
  `Papers.arxiv_2601_13296.diamond_vaaler_strong_law_witness`: the Diamond–Vaaler Strong Law
  (Theorem 1.4) and its non-vacuity witness at $m = 2$, $\theta = 1 / \sqrt{2}$.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Section 4, Lemma `\label{lem:max-negligible}` (`RSL-2025.tex:582-624`):
    `Papers.arxiv_2601_13296.tendsto_measureReal_thetaDigitMax_div_gt`,
    `Papers.arxiv_2601_13296.tendsto_measure_thetaDigitMax_div_gt`.
  - Theorem `\label{thm:diamondvaaler}` (`RSL-2025.tex:147-156`) and Section 4
    (`RSL-2025.tex:565-624`): `Papers.arxiv_2601_13296.truncDigitSum_sub_le_sub_max_and_le`,
    `Papers.arxiv_2601_13296.measureReal_two_digits_gt_le`,
    `Papers.arxiv_2601_13296.ae_tendsto_subseq_thetaDigitSum_sub_thetaDigitMax`,
    `Papers.arxiv_2601_13296.diamond_vaaler_strong_law`,
    `Papers.arxiv_2601_13296.diamond_vaaler_strong_law_Icc`.

## Formalization Notes

- In `RSL-2025.tex:576-579` (`arXiv:2601.13296v1`), Section 4 deduces almost-sure convergence of
  $(S_{n,\theta} - L_{n,\theta}) / (n \log n)$ directly from convergence in $\gamma_\theta$-measure
  of $S_{n,\theta} / (n \log n)$ and $L_{n,\theta} / (n \log n)$, which does not imply almost-sure
  convergence in general. Here Lemma 4.1 is formalized faithfully as stated, and Theorem 1.4 is
  proved almost surely via $\psi$-mixing double-exceedance Borel–Cantelli, Chebyshev variance
  bounds along lacunary subsequences $n_k = \lfloor (1 + \delta)^k \rfloor$, and a monotonicity
  sandwich.
-/

public section

namespace Papers.arxiv_2601_13296

open GenContFract ProbabilityTheory Filter Function MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Lemma 4.1: Negligibility of the Maximal Digit in Probability -/

section MaximalDigitNegligible

private lemma tendsto_log_nat_atTop_dv : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Convergence in $\gamma_\theta$-probability of the normalized maximal digit (real-measure form):
for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, and `ε > 0`,
`(thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | ε < L_{n,θ}(x) / (n log n)} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_thetaDigitMax_div_gt {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (thetaGaussMeasure θ).real
          {x ∈ Set.Icc 0 θ |
            ε < (thetaDigitMax θ n x : ℝ) / ((n : ℝ) * Real.log (n : ℝ))})
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hdom : Tendsto
      (fun n : ℕ ↦ (1 / Real.log (1 + θ ^ 2)) * (1 / (ε * Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    have hεlog : Tendsto (fun n : ℕ ↦ ε * Real.log (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hε tendsto_log_nat_atTop_dv
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop hεlog).const_mul (1 / Real.log (1 + θ ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
  have hlog1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop_dv.eventually (eventually_ge_atTop (1 : ℝ))
  have hεn_top : Tendsto (fun n : ℕ ↦ ε * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hε tendsto_natCast_atTop_atTop
  have hεn_ge : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ ε * (n : ℝ) :=
    hεn_top.eventually (eventually_ge_atTop (m : ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog1, hεn_ge] with n hn hlog1_n hεn_m
  let a : ℝ := (n : ℝ) * Real.log (n : ℝ)
  let k : ℕ := Nat.floor (ε * a) + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have ha_pos : 0 < a := mul_pos hn_pos hlogn_pos
  have hεa_pos : 0 < ε * a := mul_pos hε ha_pos
  have hεa_ge_m : (m : ℝ) ≤ ε * a := by
    calc (m : ℝ) ≤ ε * (n : ℝ) := hεn_m
      _ ≤ ε * (n : ℝ) * Real.log (n : ℝ) := le_mul_of_one_le_right (by positivity) hlog1_n
      _ = ε * a := by dsimp only [a]; ring
  have hk_gt : ε * a < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (ε * a)
  have hm_le_k : m ≤ k := Nat.cast_le.mp (hεa_ge_m.trans hk_gt.le)
  have hsub :
      {x ∈ Set.Icc 0 θ | ε < (thetaDigitMax θ n x : ℝ) / a} ⊆
        ⋃ j ∈ Finset.Icc 1 n, {x : ℝ | k ≤ thetaDigit θ j x} := by
    intro x hx
    have hLgt : ε * a < (thetaDigitMax θ n x : ℝ) := (lt_div_iff₀ ha_pos).mp hx.2
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hLle : thetaDigitMax θ n x ≤ Nat.floor (ε * a) := by
      rw [thetaDigitMax_def]
      exact Finset.sup_le fun j hj ↦ Nat.lt_succ_iff.mp (hnot j hj)
    have hLle_real : (thetaDigitMax θ n x : ℝ) ≤ ε * a :=
      (Nat.cast_le.mpr hLle).trans (Nat.floor_le hεa_pos.le)
    linarith
  have hstat :
      ∑ j ∈ Finset.Icc 1 n, (thetaGaussMeasure θ).real {x : ℝ | k ≤ thetaDigit θ j x} =
        (n : ℝ) * (thetaGaussMeasure θ).real {x : ℝ | k ≤ thetaDigit θ 1 x} := by
    have hcongr :
        ∑ j ∈ Finset.Icc 1 n, (thetaGaussMeasure θ).real {x : ℝ | k ≤ thetaDigit θ j x} =
          ∑ _ ∈ Finset.Icc 1 n, (thetaGaussMeasure θ).real {x : ℝ | k ≤ thetaDigit θ 1 x} :=
      Finset.sum_congr rfl fun j hj ↦
        thetaGaussMeasure_real_thetaDigit_eq_first hθ hm hθm (Finset.mem_Icc.mp hj).1 (Set.Ici k)
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have htail :
      (thetaGaussMeasure θ).real {x : ℝ | k ≤ thetaDigit θ 1 x} ≤
        (1 / Real.log (1 + θ ^ 2)) * (1 / (ε * a)) := by
    rw [thetaGaussMeasure_real_thetaDigit_ge_univ hθ hm hθm le_rfl hm_le_k,
      div_eq_mul_inv, mul_comm, one_div (Real.log (1 + θ ^ 2))]
    have hk_pos : (0 : ℝ) < k := hεa_pos.trans hk_gt
    have hlog_ub : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (k : ℝ))]
    have hdiv_le : 1 / (k : ℝ) ≤ 1 / (ε * a) := one_div_le_one_div_of_le hεa_pos hk_gt.le
    exact mul_le_mul_of_nonneg_left (hlog_ub.trans hdiv_le) (inv_nonneg.mpr hlog_pos.le)
  have halg :
      (n : ℝ) * ((1 / Real.log (1 + θ ^ 2)) * (1 / (ε * a))) =
        (1 / Real.log (1 + θ ^ 2)) * (1 / (ε * Real.log (n : ℝ))) := by
    dsimp only [a]; field_simp [hn_pos.ne', hlogn_pos.ne', hε.ne', hlog_pos.ne']
  calc (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | ε < (thetaDigitMax θ n x : ℝ) / a}
      ≤ (n : ℝ) * (thetaGaussMeasure θ).real {x : ℝ | k ≤ thetaDigit θ 1 x} := by
        refine ((measureReal_mono hsub (measure_ne_top _ _)).trans ?_).trans_eq hstat
        exact measureReal_biUnion_finset_le _ _
    _ ≤ (n : ℝ) * ((1 / Real.log (1 + θ ^ 2)) * (1 / (ε * a))) :=
        mul_le_mul_of_nonneg_left htail hn_pos.le
    _ = (1 / Real.log (1 + θ ^ 2)) * (1 / (ε * Real.log (n : ℝ))) := halg

/-- Convergence in $\gamma_\theta$-probability of the normalized maximal digit
(`ℝ≥0∞`-measure form): for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, and `ε > 0`,
`thetaGaussMeasure θ {x ∈ Set.Icc 0 θ | ε < L_{n,θ}(x) / (n log n)} → 0` as `n → ∞`. -/
theorem tendsto_measure_thetaDigitMax_div_gt {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        thetaGaussMeasure θ
          {x ∈ Set.Icc 0 θ |
            ε < (thetaDigitMax θ n x : ℝ) / ((n : ℝ) * Real.log (n : ℝ))})
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_measureReal_thetaDigitMax_div_gt hθ hm hθm hε)
  rw [ENNReal.ofReal_zero] at h
  exact h.congr fun n ↦ ofReal_measureReal (h := measure_ne_top _ _)

end MaximalDigitNegligible

/-! ### 2. Deterministic Sandwich and Double-Exceedance Bound -/

section SandwichAndDoubleExceedance

/-- **Deterministic sandwich when at most one digit exceeds `b`**: if at most one index
`i ∈ Finset.Icc 1 n` satisfies `b < thetaDigit θ i x`, then the trimmed digit sum
`S_{n,θ}(x) - L_{n,θ}(x)` lies between `truncDigitSum θ b n x - b` and `truncDigitSum θ b n x`. -/
theorem truncDigitSum_sub_le_sub_max_and_le (θ : ℝ) (b n : ℕ) (x : ℝ)
    (huniq : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      b < thetaDigit θ i x → b < thetaDigit θ j x → i = j) :
    truncDigitSum θ b n x - (b : ℝ) ≤
        ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) ∧
      ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) ≤
        truncDigitSum θ b n x := by
  have hdecomp := truncDigitSum_add_remainderDigitSum θ b n x
  by_cases hex : ∃ i ∈ Finset.Icc 1 n, b < thetaDigit θ i x
  · obtain ⟨i₀, hi₀_mem, hi₀_gt⟩ := hex
    have hmax_eq : thetaDigitMax θ n x = thetaDigit θ i₀ x := by
      refine le_antisymm ?_
        (thetaDigit_le_thetaDigitMax θ (Finset.mem_Icc.mp hi₀_mem).1
          (Finset.mem_Icc.mp hi₀_mem).2 x)
      rw [thetaDigitMax_def]
      refine Finset.sup_le fun j hj ↦ ?_
      by_cases hjb : b < thetaDigit θ j x
      · rw [huniq j hj i₀ hi₀_mem hjb hi₀_gt]
      · exact (not_lt.mp hjb).trans hi₀_gt.le
    have hrem_eq : remainderDigitSum θ b n x = (thetaDigit θ i₀ x : ℝ) := by
      rw [remainderDigitSum_def]
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀_gt]
      · intro j hj hne
        have hnot : ¬ b < thetaDigit θ j x := fun hjb ↦ hne (huniq j hj i₀ hi₀_mem hjb hi₀_gt)
        simp [hnot]
      · intro hnot; exact absurd hi₀_mem hnot
    have heq : (thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ) = truncDigitSum θ b n x := by
      rw [hmax_eq, ← hrem_eq]; linarith
    rw [heq]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) b], le_rfl⟩
  · push Not at hex
    have hrem_zero : remainderDigitSum θ b n x = 0 := by
      rw [remainderDigitSum_def]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [not_lt.mpr (hex j hj)]
    have hsum_eq : truncDigitSum θ b n x = (thetaDigitSum θ n x : ℝ) := by linarith
    have hmax_le : thetaDigitMax θ n x ≤ b := by
      rw [thetaDigitMax_def]; exact Finset.sup_le hex
    have hmax_le_real : (thetaDigitMax θ n x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmax_le
    rw [hsum_eq]
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (thetaDigitMax θ n x)]⟩

private lemma thetaPsiRate_le_one {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : 1 ≤ r) :
    thetaPsiRate m r ≤ thetaPsiRate m 1 := by
  rw [thetaPsiRate_def, thetaPsiRate_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (genKuzminRate_nonneg m) (genKuzminRate_lt_one hm).le hr)
    (div_nonneg (by norm_num) (genKuzminRate_pos m).le)

/-- **$\psi$-mixing double-exceedance probability bound**: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`,
`1 ≤ b`, and `m ≤ b + 1`, the probability that at least two distinct digits in `{1, ..., n}` exceed
`b` is at most `(1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 * (n / b) ^ 2`. -/
theorem measureReal_two_digits_gt_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (n : ℕ) {b : ℕ} (hb1 : 1 ≤ b) (hbm : m ≤ b + 1) :
    (thetaGaussMeasure θ).real
        {x : ℝ | ∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n,
          i < j ∧ b < thetaDigit θ i x ∧ b < thetaDigit θ j x} ≤
      (1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 * ((n : ℝ) / (b : ℝ)) ^ 2 := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  let X : ℕ → ℝ → ℕ := fun k x ↦ thetaDigit θ (k + 1) x
  let E : ℕ → Set ℝ := fun k ↦ {x : ℝ | b < thetaDigit θ k x}
  let M : ℝ := (1 + thetaPsiRate m 1) * ((1 / Real.log (1 + θ ^ 2)) * (1 / (b : ℝ))) ^ 2
  have hM_nn : 0 ≤ M := by
    have hψ : 0 < thetaPsiRate m 1 := thetaPsiRate_pos m 1
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hsub :
      {x : ℝ | ∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n,
          i < j ∧ b < thetaDigit θ i x ∧ b < thetaDigit θ j x} ⊆
        ⋃ i ∈ Finset.Icc 1 n, ⋃ j ∈ Finset.Icc (i + 1) n, E i ∩ E j := by
    rintro x ⟨i, hi, j, hj, hij, hbi, hbj⟩
    exact Set.mem_biUnion hi
      (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hij, (Finset.mem_Icc.mp hj).2⟩)
        ⟨hbi, hbj⟩)
  have hpair : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc (i + 1) n,
      (thetaGaussMeasure θ).real (E i ∩ E j) ≤ M := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hij : i < j := Nat.lt_of_succ_le (Finset.mem_Icc.mp hj).1
    have hj1 : 1 ≤ j := hi1.trans hij.le
    have hA_meas : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc (i - 1) (i - 1))]
        (E i) := by
      have hpre : E i = X (i - 1) ⁻¹' Set.Ioi b := by
        ext x; simp only [E, X, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq,
          Nat.sub_add_cancel hi1]
      rw [hpre]
      exact (MeasurableSet.of_discrete (s := Set.Ioi b)).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
          (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
    have hB_meas : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc (j - 1) (j - 1))]
        (E j) := by
      have hpre : E j = X (j - 1) ⁻¹' Set.Ioi b := by
        ext x; simp only [E, X, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq,
          Nat.sub_add_cancel hj1]
      rw [hpre]
      exact (MeasurableSet.of_discrete (s := Set.Ioi b)).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
          (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
    have hmix := (isPsiMixing_iff.mp (isPsiMixing_thetaDigit hθ hm hθm))
      (a := i - 1) (b := i - 1) (c := j - 1) (d := j - 1)
      le_rfl (by omega) le_rfl hA_meas hB_meas
    have hAB_le :
        (thetaGaussMeasure θ).real (E i ∩ E j) ≤
          (1 + thetaPsiRate m ((j - 1) - (i - 1))) *
            ((thetaGaussMeasure θ).real (E i) * (thetaGaussMeasure θ).real (E j)) := by
      have h1 := (abs_le.mp hmix).2
      linarith
    have hψ_le : 1 + thetaPsiRate m ((j - 1) - (i - 1)) ≤ 1 + thetaPsiRate m 1 := by
      linarith [thetaPsiRate_le_one hm (by omega : 1 ≤ (j - 1) - (i - 1))]
    have hEi := thetaGaussMeasure_real_thetaDigit_gt_le hθ hm hθm hi1 hb1 hbm
    have hEj := thetaGaussMeasure_real_thetaDigit_gt_le hθ hm hθm hj1 hb1 hbm
    have hprod_le :
        (thetaGaussMeasure θ).real (E i) * (thetaGaussMeasure θ).real (E j) ≤
          ((1 / Real.log (1 + θ ^ 2)) * (1 / (b : ℝ))) ^ 2 := by
      rw [sq]
      exact mul_le_mul hEi hEj measureReal_nonneg
        (mul_nonneg (one_div_nonneg.mpr (Real.log_pos (by nlinarith)).le) (by positivity))
    calc (thetaGaussMeasure θ).real (E i ∩ E j)
        ≤ (1 + thetaPsiRate m ((j - 1) - (i - 1))) *
            ((thetaGaussMeasure θ).real (E i) * (thetaGaussMeasure θ).real (E j)) := hAB_le
      _ ≤ (1 + thetaPsiRate m 1) *
            ((thetaGaussMeasure θ).real (E i) * (thetaGaussMeasure θ).real (E j)) :=
          mul_le_mul_of_nonneg_right hψ_le (mul_nonneg measureReal_nonneg measureReal_nonneg)
      _ ≤ M := mul_le_mul_of_nonneg_left hprod_le (by linarith [thetaPsiRate_pos m 1])
  have hunion :
      (thetaGaussMeasure θ).real
          (⋃ i ∈ Finset.Icc 1 n, ⋃ j ∈ Finset.Icc (i + 1) n, E i ∩ E j) ≤
        ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n,
          (thetaGaussMeasure θ).real (E i ∩ E j) :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n,
          (thetaGaussMeasure θ).real (E i ∩ E j) ≤
        (n : ℝ) ^ 2 * M := by
    calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n,
            (thetaGaussMeasure θ).real (E i ∩ E j)
        ≤ ∑ i ∈ Finset.Icc 1 n, ∑ _ ∈ Finset.Icc (i + 1) n, M :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
      _ ≤ ∑ i ∈ Finset.Icc 1 n, ∑ _ ∈ Finset.Icc 1 n, M :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_left (by have := (Finset.mem_Icc.mp hi).1; omega))
            (fun _ _ _ ↦ hM_nn)
      _ = (n : ℝ) ^ 2 * M := by
          simp [Finset.sum_const, Nat.card_Icc, sq, mul_assoc]
  have hrhs : (n : ℝ) ^ 2 * M =
      (1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 * ((n : ℝ) / (b : ℝ)) ^ 2 := by
    dsimp only [M]; ring
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans hunion).trans (hsum_le.trans_eq hrhs)

end SandwichAndDoubleExceedance

/-! ### 3. Lacunary Subsequence Almost-Sure Convergence -/

section LacunarySubsequence

private noncomputable def dvSubseq (δ : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((1 + δ) ^ k)

private noncomputable def dvTrunc (δ : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ))

private lemma monotone_dvSubseq {δ : ℝ} (hδ : 0 < δ) : Monotone (dvSubseq δ) := by
  intro a b hab
  exact Nat.floor_mono (pow_le_pow_right₀ (by linarith) hab)

private lemma eventually_dvSubseq_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      1 ≤ k ∧ 2 ≤ dvSubseq δ k ∧ (2 : ℝ) ≤ Real.log (dvSubseq δ k : ℝ) ∧
        (1 / 2 : ℝ) * (1 + δ) ^ k ≤ (dvSubseq δ k : ℝ) ∧
        (dvSubseq δ k : ℝ) ≤ (1 + δ) ^ k ∧
        (Real.log (1 + δ) / 2) * (k : ℝ) ≤ Real.log (dvSubseq δ k : ℝ) ∧
        Real.log (dvSubseq δ k : ℝ) ≤ Real.log (1 + δ) * (k : ℝ) := by
  have h1 : 1 < 1 + δ := by linarith
  have hlogr : 0 < Real.log (1 + δ) := Real.log_pos h1
  have hpow_top : Tendsto (fun k : ℕ ↦ (1 + δ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h1
  have hpow_big : ∀ᶠ k : ℕ in atTop, max (4 : ℝ) (2 * Real.exp 2) ≤ (1 + δ) ^ k :=
    hpow_top.eventually (eventually_ge_atTop _)
  have hk_big : ∀ᶠ k : ℕ in atTop, Real.log 2 ≤ (Real.log (1 + δ) / 2) * (k : ℝ) :=
    (Filter.Tendsto.const_mul_atTop (half_pos hlogr) tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.log 2))
  filter_upwards [eventually_ge_atTop 1, hpow_big, hk_big] with k hk hpow hkl
  have h4 : (4 : ℝ) ≤ (1 + δ) ^ k := (le_max_left _ _).trans hpow
  have hexp : 2 * Real.exp 2 ≤ (1 + δ) ^ k := (le_max_right _ _).trans hpow
  have hfl_gt : (1 + δ) ^ k - 1 < (dvSubseq δ k : ℝ) := Nat.sub_one_lt_floor _
  have hfl_le : (dvSubseq δ k : ℝ) ≤ (1 + δ) ^ k := Nat.floor_le (by positivity)
  have hhalf : (1 / 2 : ℝ) * (1 + δ) ^ k ≤ (dvSubseq δ k : ℝ) := by linarith
  have hn2 : 2 ≤ dvSubseq δ k := by
    have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by linarith
    exact_mod_cast this
  have hlog2 : (2 : ℝ) ≤ Real.log (dvSubseq δ k : ℝ) := by
    have hle : Real.exp 2 ≤ (dvSubseq δ k : ℝ) := by linarith
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hle
  have hlog_hi : Real.log (dvSubseq δ k : ℝ) ≤ Real.log (1 + δ) * (k : ℝ) := by
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by linarith
    calc Real.log (dvSubseq δ k : ℝ)
        ≤ Real.log ((1 + δ) ^ k) := Real.log_le_log hn_pos hfl_le
      _ = (k : ℝ) * Real.log (1 + δ) := Real.log_pow _ _
      _ = Real.log (1 + δ) * (k : ℝ) := mul_comm _ _
  have hlog_lo : (Real.log (1 + δ) / 2) * (k : ℝ) ≤ Real.log (dvSubseq δ k : ℝ) := by
    have hhalf_pos : 0 < (1 / 2 : ℝ) * (1 + δ) ^ k := by positivity
    have hlog_half :
        Real.log ((1 / 2 : ℝ) * (1 + δ) ^ k) = (k : ℝ) * Real.log (1 + δ) - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow]
      ring
    have hle := Real.log_le_log hhalf_pos hhalf
    rw [hlog_half] at hle
    linarith
  exact ⟨hk, hn2, hlog2, hhalf, hfl_le, hlog_lo, hlog_hi⟩

private lemma tendsto_dvSubseq_atTop {δ : ℝ} (hδ : 0 < δ) : Tendsto (dvSubseq δ) atTop atTop := by
  have hreal : Tendsto (fun k : ℕ ↦ (dvSubseq δ k : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_dvSubseq_bounds hδ).mono fun _ h ↦ h.2.2.2.1)
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        (tendsto_pow_atTop_atTop_of_one_lt (by linarith)))
  exact Filter.tendsto_atTop_atTop.mpr fun N ↦ by
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hreal (N : ℝ)
    exact ⟨K, fun k hk ↦ Nat.cast_le.mp (hK k hk)⟩

private lemma tendsto_log_dvSubseq_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦ Real.log (dvSubseq δ k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_dvSubseq_atTop hδ))

private lemma eventually_dvTrunc_bounds {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      1 ≤ dvTrunc δ k ∧ m ≤ dvTrunc δ k ∧
        (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) ≤
          (dvTrunc δ k : ℝ) ∧
        (dvTrunc δ k : ℝ) ≤
          (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) := by
  have hn_big : ∀ᶠ k : ℕ in atTop, 2 * max m 1 ≤ dvSubseq δ k :=
    (tendsto_dvSubseq_atTop hδ).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_dvSubseq_bounds hδ, hn_big] with k hsub hnbig
  have hn2 : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
  have hlog2 : (2 : ℝ) ≤ Real.log (dvSubseq δ k : ℝ) := hsub.2.2.1
  have hrpow1 : (1 : ℝ) ≤ (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hprod_ge : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) := by
    nlinarith
  have hfl_gt := Nat.sub_one_lt_floor
    ((dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ))
  have hfl_le : (dvTrunc δ k : ℝ) ≤
      (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) :=
    Nat.floor_le (by linarith)
  have hhalf : (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) ≤
      (dvTrunc δ k : ℝ) := by
    change (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) ≤
      (Nat.floor ((dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ)) : ℝ)
    linarith
  have hge_half_n : (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) ≤ (dvTrunc δ k : ℝ) := by
    have hmul : (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) ≤
        (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) :=
      le_mul_of_one_le_right (by positivity) hrpow1
    exact hmul.trans hhalf
  have hnbig_real : (2 : ℝ) * (max m 1 : ℕ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hnbig
  have hm_le : m ≤ dvTrunc δ k := by
    have : (m : ℝ) ≤ (dvTrunc δ k : ℝ) := by
      have hm_max : (m : ℝ) ≤ (max m 1 : ℕ) := by exact_mod_cast le_max_left m 1
      linarith
    exact_mod_cast this
  have h1_le : 1 ≤ dvTrunc δ k := by
    have : (1 : ℝ) ≤ (dvTrunc δ k : ℝ) := by
      have h1_max : (1 : ℝ) ≤ (max m 1 : ℕ) := by exact_mod_cast le_max_right m 1
      linarith
    exact_mod_cast this
  exact ⟨h1_le, hm_le, hhalf, hfl_le⟩

private lemma tendsto_dvTrunc_atTop {δ : ℝ} (hδ : 0 < δ) : Tendsto (dvTrunc δ) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_dvTrunc_bounds hδ M)
    exact ⟨K, fun k hk ↦ (hK k hk).2.1⟩

private lemma tendsto_log_dvTrunc_div_log_dvSubseq {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦ Real.log (dvTrunc δ k : ℝ) / Real.log (dvSubseq δ k : ℝ))
      atTop (𝓝 1) := by
  have hL_top := tendsto_log_dvSubseq_atTop hδ
  have hsqrt_top : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (dvSubseq δ k : ℝ))) atTop atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun B ↦
      ⟨max B 0 ^ 2, fun x hx ↦ (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp hL_top
  have hlo : Tendsto (fun k : ℕ ↦ 1 - Real.log 2 / Real.log (dvSubseq δ k : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hL_top)
  have hhi : Tendsto
      (fun k : ℕ ↦ 1 + 2 / Real.sqrt (Real.log (dvSubseq δ k : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_dvSubseq_bounds hδ, eventually_dvTrunc_bounds hδ 1] with k hsub htr
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
    have hrpow1 : (1 : ℝ) ≤ (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [hsub.2.2.1]) (by norm_num)
    have hge : (1 / 2 : ℝ) * (dvSubseq δ k : ℝ) ≤ (dvTrunc δ k : ℝ) :=
      (le_mul_of_one_le_right (by positivity) hrpow1).trans htr.2.2.1
    have hlog_ge : Real.log (dvSubseq δ k : ℝ) - Real.log 2 ≤ Real.log (dvTrunc δ k : ℝ) := by
      have h1 := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * (dvSubseq δ k : ℝ)) hge
      rw [Real.log_mul (by norm_num) hn_pos.ne', one_div, Real.log_inv] at h1
      linarith
    have hdiv := div_le_div_of_nonneg_right hlog_ge hL_pos.le
    rwa [sub_div, div_self hL_pos.ne'] at hdiv
  · filter_upwards [eventually_dvSubseq_bounds hδ, eventually_dvTrunc_bounds hδ 1] with k hsub htr
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
    have hb_pos : (0 : ℝ) < (dvTrunc δ k : ℝ) := Nat.cast_pos.mpr htr.1
    have hrpow_le : (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) ≤ Real.log (dvSubseq δ k : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith [hsub.2.2.1]) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hle : (dvTrunc δ k : ℝ) ≤ (dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ) :=
      htr.2.2.2.trans (mul_le_mul_of_nonneg_left hrpow_le hn_pos.le)
    have hlog_le : Real.log (dvTrunc δ k : ℝ) ≤
        Real.log (dvSubseq δ k : ℝ) + Real.log (Real.log (dvSubseq δ k : ℝ)) :=
      (Real.log_le_log hb_pos hle).trans_eq (Real.log_mul hn_pos.ne' hL_pos.ne')
    have hloglog_le :
        Real.log (Real.log (dvSubseq δ k : ℝ)) ≤ 2 * Real.sqrt (Real.log (dvSubseq δ k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le] at h1; linarith
    have hdiv_sqrt :
        2 * Real.sqrt (Real.log (dvSubseq δ k : ℝ)) / Real.log (dvSubseq δ k : ℝ) =
          2 / Real.sqrt (Real.log (dvSubseq δ k : ℝ)) := by
      have hsq_ne : Real.sqrt (Real.log (dvSubseq δ k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      have hsq_eq := Real.mul_self_sqrt hL_pos.le
      field_simp [hL_pos.ne', hsq_ne]; linarith
    calc Real.log (dvTrunc δ k : ℝ) / Real.log (dvSubseq δ k : ℝ)
        ≤ (Real.log (dvSubseq δ k : ℝ) + Real.log (Real.log (dvSubseq δ k : ℝ))) /
            Real.log (dvSubseq δ k : ℝ) := div_le_div_of_nonneg_right hlog_le hL_pos.le
      _ = 1 + Real.log (Real.log (dvSubseq δ k : ℝ)) / Real.log (dvSubseq δ k : ℝ) := by
          rw [add_div, div_self hL_pos.ne']
      _ ≤ 1 + 2 * Real.sqrt (Real.log (dvSubseq δ k : ℝ)) / Real.log (dvSubseq δ k : ℝ) := by
          gcongr
      _ = 1 + 2 / Real.sqrt (Real.log (dvSubseq δ k : ℝ)) := by rw [hdiv_sqrt]

private lemma tendsto_dvTrunc_div_norm {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k : ℕ ↦ (dvTrunc δ k : ℝ) / ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)))
      atTop (𝓝 0) := by
  have hL_top := tendsto_log_dvSubseq_atTop hδ
  have hrpow_top : Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦
      ⟨(max B 0) ^ (4 : ℕ), fun x hx ↦ by
        have hB : 0 ≤ max B 0 := le_max_right B 0
        have hpow : ((max B 0) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = max B 0 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
          norm_num
        calc B ≤ max B 0 := le_max_left B 0
          _ = ((max B 0) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := hpow.symm
          _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)⟩
  have hdom : Tendsto (fun k : ℕ ↦ 1 / (Real.log (dvSubseq δ k : ℝ)) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hrpow_top.comp hL_top)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_dvSubseq_bounds hδ] with k hsub
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
    exact div_nonneg (Nat.cast_nonneg _) (mul_pos hn_pos hL_pos).le
  · filter_upwards [eventually_dvSubseq_bounds hδ, eventually_dvTrunc_bounds hδ 1] with k hsub htr
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
    have hmul : (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) *
        (Real.log (dvSubseq δ k : ℝ)) ^ (1 / 4 : ℝ) = Real.log (dvSubseq δ k : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hq_pos : 0 < (Real.log (dvSubseq δ k : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    calc (dvTrunc δ k : ℝ) / ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ))
        ≤ ((dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ)) /
            ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)) :=
          div_le_div_of_nonneg_right htr.2.2.2 (mul_pos hn_pos hL_pos).le
      _ = 1 / (Real.log (dvSubseq δ k : ℝ)) ^ (1 / 4 : ℝ) := by
          field_simp [hn_pos.ne', hL_pos.ne', hq_pos.ne']; linarith

private lemma tendsto_dvNorm_ratio {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k : ℕ ↦
        ((dvSubseq δ (k + 1) : ℝ) * Real.log (dvSubseq δ (k + 1) : ℝ)) /
          ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)))
      atTop (𝓝 (1 + δ)) := by
  have hr_pos : 0 < 1 + δ := by linarith
  have hpow_top : Tendsto (fun k : ℕ ↦ (1 + δ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hratio_pow : Tendsto (fun k : ℕ ↦ (dvSubseq δ k : ℝ) / (1 + δ) ^ k) atTop (𝓝 1) := by
    have hlo : Tendsto (fun k : ℕ ↦ 1 - 1 / (1 + δ) ^ k) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have hpk : 0 < (1 + δ) ^ k := pow_pos hr_pos k
      have hfl := Nat.sub_one_lt_floor ((1 + δ) ^ k)
      rw [show (1 : ℝ) - 1 / (1 + δ) ^ k = ((1 + δ) ^ k - 1) / (1 + δ) ^ k by
        field_simp [hpk.ne']]
      exact div_le_div_of_nonneg_right hfl.le hpk.le
    · refine Eventually.of_forall fun k ↦ ?_
      exact (div_le_one (pow_pos hr_pos k)).mpr (Nat.floor_le (pow_nonneg hr_pos.le k))
  have hn_ratio : Tendsto (fun k : ℕ ↦ (dvSubseq δ (k + 1) : ℝ) / (dvSubseq δ k : ℝ))
      atTop (𝓝 (1 + δ)) := by
    have h1 := ((hratio_pow.comp (tendsto_add_atTop_nat 1)).div hratio_pow one_ne_zero).mul_const
      (1 + δ)
    simp only [Function.comp_def, div_one, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_dvSubseq_bounds hδ] with k hsub
    have hpk_ne : (1 + δ) ^ k ≠ 0 := (pow_pos hr_pos k).ne'
    have hnk_ne : (dvSubseq δ k : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    dsimp only [Pi.div_apply]
    rw [pow_succ]
    field_simp [hpk_ne, hr_pos.ne', hnk_ne]
  have hlog_ratio :
      Tendsto (fun k : ℕ ↦ Real.log (dvSubseq δ (k + 1) : ℝ) / Real.log (dvSubseq δ k : ℝ))
        atTop (𝓝 1) := by
    have hhi : Tendsto
        (fun k : ℕ ↦ 1 + Real.log (2 * (1 + δ)) / Real.log (dvSubseq δ k : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_log_dvSubseq_atTop hδ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_dvSubseq_bounds hδ] with k hsub
      have hnk_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
        have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
        linarith
      have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
      exact (one_le_div hL_pos).mpr
        (Real.log_le_log hnk_pos (Nat.cast_le.mpr (monotone_dvSubseq hδ (Nat.le_succ k))))
    · filter_upwards [eventually_dvSubseq_bounds hδ,
        (tendsto_add_atTop_nat 1).eventually (eventually_dvSubseq_bounds hδ)] with k hsub hsub1
      have hnk_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
        have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
        linarith
      have hnk1_pos : (0 : ℝ) < (dvSubseq δ (k + 1) : ℝ) := by
        have : (2 : ℝ) ≤ (dvSubseq δ (k + 1) : ℝ) := by exact_mod_cast hsub1.2.1
        linarith
      have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
      have hle : (dvSubseq δ (k + 1) : ℝ) ≤ 2 * (1 + δ) * (dvSubseq δ k : ℝ) := by
        have h1 : (dvSubseq δ (k + 1) : ℝ) ≤ (1 + δ) ^ (k + 1) := hsub1.2.2.2.2.1
        have h2 : (1 / 2 : ℝ) * (1 + δ) ^ k ≤ (dvSubseq δ k : ℝ) := hsub.2.2.2.1
        rw [pow_succ'] at h1
        nlinarith
      have hlog_le : Real.log (dvSubseq δ (k + 1) : ℝ) ≤
          Real.log (2 * (1 + δ)) + Real.log (dvSubseq δ k : ℝ) :=
        (Real.log_le_log hnk1_pos hle).trans_eq (Real.log_mul (by positivity) hnk_pos.ne')
      have hdiv := div_le_div_of_nonneg_right hlog_le hL_pos.le
      rwa [add_div, div_self hL_pos.ne', add_comm _ (1 : ℝ)] at hdiv
  have hprod := hn_ratio.mul hlog_ratio
  rw [mul_one] at hprod
  exact hprod.congr fun k ↦ by rw [mul_div_mul_comm]

private lemma ae_eventually_notMem_of_summable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : ℕ → Set ℝ} (hsum : Summable (fun k ↦ μ.real (E k))) :
    ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∉ E k := by
  have hzero : μ (limsup E atTop) = 0 := measure_limsup_eq_zero_of_summable_measureReal hsum
  rw [ae_iff]
  refine measure_mono_null ?_ hzero
  intro x hx
  have hfreq : ∃ᶠ k in atTop, x ∈ E k := by
    simpa only [Set.mem_ofPred_eq, Filter.not_eventually, not_not] using hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
  intro N
  obtain ⟨k, hkN, hxk⟩ := (Filter.frequently_atTop.mp hfreq) N
  exact ⟨k, hkN, hxk⟩

private lemma ae_eventually_atMostOne_dvTrunc {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(thetaGaussMeasure θ),
      ∀ᶠ k in atTop,
        ∀ i ∈ Finset.Icc 1 (dvSubseq δ k), ∀ j ∈ Finset.Icc 1 (dvSubseq δ k),
          dvTrunc δ k < thetaDigit θ i x → dvTrunc δ k < thetaDigit θ j x → i = j := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  let Bad : ℕ → Set ℝ := fun k ↦
    {x : ℝ | ∃ i ∈ Finset.Icc 1 (dvSubseq δ k), ∃ j ∈ Finset.Icc 1 (dvSubseq δ k),
      i < j ∧ dvTrunc δ k < thetaDigit θ i x ∧ dvTrunc δ k < thetaDigit θ j x}
  have hlogr : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  let c₀ : ℝ := Real.log (1 + δ) / 2
  have hc₀ : 0 < c₀ := half_pos hlogr
  let C : ℝ := (1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 *
    (4 / c₀ ^ (3 / 2 : ℝ))
  have hev_le : ∀ᶠ k : ℕ in atTop,
      (thetaGaussMeasure θ).real (Bad k) ≤ C * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    filter_upwards [eventually_dvSubseq_bounds hδ, eventually_dvTrunc_bounds hδ m] with k hsub htr
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hsub.1
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
    have hb_pos : (0 : ℝ) < (dvTrunc δ k : ℝ) := Nat.cast_pos.mpr htr.1
    have htwo := measureReal_two_digits_gt_le hθ hm hθm (dvSubseq δ k) htr.1
      (htr.2.1.trans (Nat.le_succ _))
    have hratio : (dvSubseq δ k : ℝ) / (dvTrunc δ k : ℝ) ≤
        2 / (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [div_le_div_iff₀ hb_pos (Real.rpow_pos_of_pos hL_pos _)]
      linarith [htr.2.2.1]
    have hsq : ((dvSubseq δ k : ℝ) / (dvTrunc δ k : ℝ)) ^ 2 ≤
        4 / (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 2 : ℝ) := by
      have h1 : ((dvSubseq δ k : ℝ) / (dvTrunc δ k : ℝ)) ^ 2 ≤
          (2 / (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hn_pos.le hb_pos.le) hratio 2
      have hrp : ((Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) =
          (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      refine h1.trans_eq ?_
      rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hrp]
    have hL_lb : c₀ ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) ≤
        (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow hc₀.le hk_pos.le]
      exact Real.rpow_le_rpow (mul_pos hc₀ hk_pos).le hsub.2.2.2.2.2.1 (by norm_num)
    have h4L : 4 / (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 2 : ℝ) ≤
        (4 / c₀ ^ (3 / 2 : ℝ)) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      have hden_pos : 0 < c₀ ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hk_pos _)
      calc 4 / (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 2 : ℝ)
          ≤ 4 / (c₀ ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hL_lb
        _ = (4 / c₀ ^ (3 / 2 : ℝ)) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]
    have hfac_nn : 0 ≤ (1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 :=
      mul_nonneg (by linarith [thetaPsiRate_pos m 1]) (sq_nonneg _)
    calc (thetaGaussMeasure θ).real (Bad k)
        ≤ (1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 *
            ((dvSubseq δ k : ℝ) / (dvTrunc δ k : ℝ)) ^ 2 := htwo
      _ ≤ (1 + thetaPsiRate m 1) * (1 / Real.log (1 + θ ^ 2)) ^ 2 *
            ((4 / c₀ ^ (3 / 2 : ℝ)) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left (hsq.trans h4L) hfac_nn
      _ = C * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by dsimp only [C]; ring
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_le
  have hsum_p : Summable (fun k : ℕ ↦ C * (((k + K : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((summable_nat_add_iff K).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))).mul_left C
  have hsum_tail : Summable (fun k : ℕ ↦ (thetaGaussMeasure θ).real (Bad (k + K))) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hK (k + K) (Nat.le_add_left K k)) hsum_p
  have hsum : Summable (fun k : ℕ ↦ (thetaGaussMeasure θ).real (Bad k)) :=
    (summable_nat_add_iff K).mp hsum_tail
  filter_upwards [ae_eventually_notMem_of_summable hsum] with x hx
  filter_upwards [hx] with k hnot i hi j hj hbi hbj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hnot ⟨i, hi, j, hj, hij, hbi, hbj⟩
  · exact hnot ⟨j, hj, i, hi, hji, hbj, hbi⟩

private lemma ae_tendsto_centered_truncDigitSum_dvSubseq {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(thetaGaussMeasure θ),
      Tendsto
        (fun k : ℕ ↦
          (truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x -
              ∫ y, truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) y ∂(thetaGaussMeasure θ)) /
            ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)))
        atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlogr : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  let c₀ : ℝ := Real.log (1 + δ) / 2
  have hc₀ : 0 < c₀ := half_pos hlogr
  let C₀ : ℝ := (1 + 2 * ∑' r : ℕ, thetaPsiRate m (r + 1)) * (1 / Real.log (1 + θ ^ 2))
  have hC₀_nn : 0 ≤ C₀ := by
    have htsum : 0 ≤ ∑' r : ℕ, thetaPsiRate m (r + 1) :=
      tsum_nonneg fun r ↦ (thetaPsiRate_pos m (r + 1)).le
    exact mul_nonneg (by linarith) (one_div_nonneg.mpr (Real.log_pos (by nlinarith)).le)
  have h_for_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ x ∂(thetaGaussMeasure θ),
        ∀ᶠ k in atTop,
          |(truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x -
              ∫ y, truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) y ∂(thetaGaussMeasure θ)) /
            ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ))| < ε := by
    intro ε hε
    let a : ℕ → ℝ := fun k ↦ (dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)
    let μk : ℕ → ℝ := fun k ↦
      ∫ y, truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) y ∂(thetaGaussMeasure θ)
    let Bad : ℕ → Set ℝ := fun k ↦
      {x : ℝ | ε * a k ≤ |truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x - μk k|}
    let C : ℝ := (C₀ / ε ^ 2) / c₀ ^ (5 / 4 : ℝ)
    have hev_le : ∀ᶠ k : ℕ in atTop,
        (thetaGaussMeasure θ).real (Bad k) ≤ C * ((k : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      filter_upwards [eventually_dvSubseq_bounds hδ, eventually_dvTrunc_bounds hδ 1] with k hsub htr
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hsub.1
      have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
        have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
        linarith
      have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
      have ha_pos : 0 < a k := mul_pos hn_pos hL_pos
      have hcheb :
          (thetaGaussMeasure θ).real (Bad k) ≤
            Var[truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k); thetaGaussMeasure θ] /
              (ε * a k) ^ 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (meas_ge_le_variance_div_sq (memLp_truncDigitSum hθ (dvTrunc δ k) (dvSubseq δ k))
              (mul_pos hε ha_pos))).trans_eq
          (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
      have hvar :
          Var[truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k); thetaGaussMeasure θ] ≤
            C₀ * (dvSubseq δ k : ℝ) *
              ((dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ)) :=
        (variance_truncDigitSum_le hθ hm hθm (dvTrunc δ k) (dvSubseq δ k)).trans
          (mul_le_mul_of_nonneg_left htr.2.2.2 (mul_nonneg hC₀_nn hn_pos.le))
      have hrp_mul :
          (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ) *
            (Real.log (dvSubseq δ k : ℝ)) ^ (5 / 4 : ℝ) = (Real.log (dvSubseq δ k : ℝ)) ^ 2 := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hL54_pos : 0 < (Real.log (dvSubseq δ k : ℝ)) ^ (5 / 4 : ℝ) :=
        Real.rpow_pos_of_pos hL_pos _
      have halg :
          C₀ * (dvSubseq δ k : ℝ) *
              ((dvSubseq δ k : ℝ) * (Real.log (dvSubseq δ k : ℝ)) ^ (3 / 4 : ℝ)) /
              (ε * a k) ^ 2 =
            (C₀ / ε ^ 2) / (Real.log (dvSubseq δ k : ℝ)) ^ (5 / 4 : ℝ) := by
        dsimp only [a]
        field_simp [hn_pos.ne', hL_pos.ne', hε.ne', hL54_pos.ne']
        nlinarith [hrp_mul]
      have hL_lb : c₀ ^ (5 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ) ≤
          (Real.log (dvSubseq δ k : ℝ)) ^ (5 / 4 : ℝ) := by
        rw [← Real.mul_rpow hc₀.le hk_pos.le]
        exact Real.rpow_le_rpow (mul_pos hc₀ hk_pos).le hsub.2.2.2.2.2.1 (by norm_num)
      have hden_pos : 0 < c₀ ^ (5 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hk_pos _)
      calc (thetaGaussMeasure θ).real (Bad k)
          ≤ (C₀ / ε ^ 2) / (Real.log (dvSubseq δ k : ℝ)) ^ (5 / 4 : ℝ) :=
            hcheb.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq halg)
        _ ≤ (C₀ / ε ^ 2) / (c₀ ^ (5 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (div_nonneg hC₀_nn (sq_nonneg _)) hden_pos hL_lb
        _ = C * ((k : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
            dsimp only [C]; rw [div_mul_eq_div_div, div_eq_mul_inv]
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_le
    have hsum_p : Summable (fun k : ℕ ↦ C * (((k + K : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      ((summable_nat_add_iff K).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))).mul_left C
    have hsum_tail : Summable (fun k : ℕ ↦ (thetaGaussMeasure θ).real (Bad (k + K))) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ hK (k + K) (Nat.le_add_left K k)) hsum_p
    have hsum : Summable (fun k : ℕ ↦ (thetaGaussMeasure θ).real (Bad k)) :=
      (summable_nat_add_iff K).mp hsum_tail
    filter_upwards [ae_eventually_notMem_of_summable hsum] with x hx
    filter_upwards [hx, eventually_dvSubseq_bounds hδ] with k hnot hsub
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have hL_pos : 0 < Real.log (dvSubseq δ k : ℝ) := by linarith [hsub.2.2.1]
    have ha_pos : 0 < a k := mul_pos hn_pos hL_pos
    have hlt : |truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x - μk k| < ε * a k :=
      lt_of_not_ge hnot
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    exact hlt
  have hall : ∀ᵐ x ∂(thetaGaussMeasure θ), ∀ q : ℕ,
      ∀ᶠ k in atTop,
        |(truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x -
            ∫ y, truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) y ∂(thetaGaussMeasure θ)) /
          ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ))| < 1 / ((q : ℝ) + 1) :=
    ae_all_iff.mpr fun q ↦ h_for_eps (1 / ((q : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hx q)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hK k hk).trans hq

private lemma tendsto_mean_truncDigitSum_dvSubseq {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k : ℕ ↦
        (∫ y, truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) y ∂(thetaGaussMeasure θ)) /
          ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)))
      atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  have h1 := (tendsto_integral_truncDigit_div_log hθ hm hθm).comp (tendsto_dvTrunc_atTop hδ)
  have hprod :
      Tendsto
        (fun k : ℕ ↦
          ((∫ y, truncDigit θ (dvTrunc δ k) 1 y ∂(thetaGaussMeasure θ)) /
              Real.log (dvTrunc δ k : ℝ)) *
            (Real.log (dvTrunc δ k : ℝ) / Real.log (dvSubseq δ k : ℝ)))
        atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
    simpa only [Function.comp_def, mul_one] using h1.mul (tendsto_log_dvTrunc_div_log_dvSubseq hδ)
  refine hprod.congr' ?_
  filter_upwards [eventually_dvSubseq_bounds hδ, eventually_dvTrunc_bounds hδ 2] with k hsub htr
  have hn_ne : (dvSubseq δ k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
    linarith
  have hL_ne : Real.log (dvSubseq δ k : ℝ) ≠ 0 := by linarith [hsub.2.2.1]
  have hlogb_ne : Real.log (dvTrunc δ k : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < dvTrunc δ k by have := htr.2.1; omega))).ne'
  rw [integral_truncDigitSum hθ hm hθm (dvTrunc δ k) (dvSubseq δ k)]
  field_simp [hn_ne, hL_ne, hlogb_ne]

/-- **Lacunary subsequence almost-sure convergence**: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, and
any `δ > 0`, the trimmed normalized partial sums converge $\gamma_\theta$-almost surely to
`1 / Real.log (1 + θ ^ 2)` along $n_k = \lfloor (1 + \delta)^k \rfloor$. -/
theorem ae_tendsto_subseq_thetaDigitSum_sub_thetaDigitMax {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 1 ≤ m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(thetaGaussMeasure θ),
      Tendsto
        (fun k : ℕ ↦
          let n := Nat.floor ((1 + δ) ^ k)
          ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) /
            ((n : ℝ) * Real.log (n : ℝ)))
        atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  have hmean := tendsto_mean_truncDigitSum_dvSubseq hθ hm hθm hδ
  have hrem := tendsto_dvTrunc_div_norm hδ
  filter_upwards [ae_eventually_atMostOne_dvTrunc hθ hm hθm hδ,
    ae_tendsto_centered_truncDigitSum_dvSubseq hθ hm hθm hδ] with x hatMost hcent
  have htrunc :
      Tendsto
        (fun k : ℕ ↦
          truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x /
            ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)))
        atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
    have hadd := hcent.add hmean
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by rw [← add_div, sub_add_cancel]
  have hlo :
      Tendsto
        (fun k : ℕ ↦
          truncDigitSum θ (dvTrunc δ k) (dvSubseq δ k) x /
              ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)) -
            (dvTrunc δ k : ℝ) / ((dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ)))
        atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
    simpa only [sub_zero] using htrunc.sub hrem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo htrunc ?_ ?_
  · filter_upwards [hatMost, eventually_dvSubseq_bounds hδ] with k huniq hsub
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have ha_pos : 0 < (dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ) :=
      mul_pos hn_pos (by linarith [hsub.2.2.1])
    have hs := (truncDigitSum_sub_le_sub_max_and_le θ (dvTrunc δ k) (dvSubseq δ k) x huniq).1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hs ha_pos.le
  · filter_upwards [hatMost, eventually_dvSubseq_bounds hδ] with k huniq hsub
    have hn_pos : (0 : ℝ) < (dvSubseq δ k : ℝ) := by
      have : (2 : ℝ) ≤ (dvSubseq δ k : ℝ) := by exact_mod_cast hsub.2.1
      linarith
    have ha_pos : 0 < (dvSubseq δ k : ℝ) * Real.log (dvSubseq δ k : ℝ) :=
      mul_pos hn_pos (by linarith [hsub.2.2.1])
    have hs := (truncDigitSum_sub_le_sub_max_and_le θ (dvTrunc δ k) (dvSubseq δ k) x huniq).2
    exact div_le_div_of_nonneg_right hs ha_pos.le

end LacunarySubsequence

/-! ### 4. Monotonicity Sandwich and Theorem 1.4 (Diamond–Vaaler Strong Law) -/

section MainTheorem

private lemma exists_bracket_of_monotone_tendsto {f : ℕ → ℕ} (hf_mono : Monotone f)
    (hf_top : Tendsto f atTop atTop) (K₀ : ℕ) {n : ℕ} (hn : f K₀ ≤ n) :
    ∃ k ≥ K₀, f k ≤ n ∧ n ≤ f (k + 1) := by
  classical
  have hex : ∃ j : ℕ, n < f j := by
    obtain ⟨j, hj⟩ := Filter.tendsto_atTop_atTop.mp hf_top (n + 1)
    exact ⟨j, Nat.lt_of_succ_le (hj j le_rfl)⟩
  let j : ℕ := Nat.find hex
  have hj_gt : n < f j := Nat.find_spec hex
  have hK₀_lt : K₀ < j := by
    by_contra hle
    have := (hf_mono (not_lt.mp hle)).trans hn
    omega
  refine ⟨j - 1, by omega, ?_, ?_⟩
  · exact not_lt.mp (Nat.find_min hex (by omega : j - 1 < j))
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact hj_gt.le

private lemma thetaDigitSum_sub_thetaDigitMax_real_mono (θ : ℝ) (x : ℝ) :
    Monotone (fun n : ℕ ↦ (thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) := by
  intro a b hab
  dsimp only
  rw [← Nat.cast_sub (thetaDigitMax_le_thetaDigitSum θ a x),
    ← Nat.cast_sub (thetaDigitMax_le_thetaDigitSum θ b x)]
  exact Nat.cast_le.mpr (thetaDigitSum_sub_thetaDigitMax_mono θ x hab)

private lemma mul_log_mono_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (a : ℝ) * Real.log (a : ℝ) ≤ (b : ℝ) * Real.log (b : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  exact mul_le_mul (Nat.cast_le.mpr hab) (Real.log_le_log ha_pos (Nat.cast_le.mpr hab))
    hloga_pos.le (Nat.cast_nonneg b)

/-- **Diamond–Vaaler Strong Law for $\theta$-Expansions**: for `0 < θ`, `1 ≤ m`, and
`θ ^ 2 = 1 / m`, for $\gamma_\theta$-almost every $x$,
$\lim_{n \to \infty} (S_{n,\theta}(x) - L_{n,\theta}(x)) / (n \log n) = 1 / \log(1 + \theta^2)$. -/
theorem diamond_vaaler_strong_law {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ∀ᵐ x ∂(thetaGaussMeasure θ),
      Tendsto
        (fun n : ℕ ↦
          ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) /
            ((n : ℝ) * Real.log (n : ℝ)))
        atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  let c : ℝ := 1 / Real.log (1 + θ ^ 2)
  have hc_pos : 0 < c := one_div_pos.mpr (Real.log_pos (by nlinarith))
  have hall : ∀ᵐ x ∂(thetaGaussMeasure θ), ∀ r : ℕ,
      Tendsto
        (fun k : ℕ ↦
          let n := dvSubseq (1 / ((r : ℝ) + 1)) k
          ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) /
            ((n : ℝ) * Real.log (n : ℝ)))
        atTop (𝓝 c) :=
    ae_all_iff.mpr fun r ↦
      ae_tendsto_subseq_thetaDigitSum_sub_thetaDigitMax hθ hm hθm
        (by positivity : (0 : ℝ) < 1 / ((r : ℝ) + 1))
  filter_upwards [hall] with x hx
  let T : ℕ → ℝ := fun n ↦ (thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.log (n : ℝ)
  have hT_mono : Monotone T := thetaDigitSum_sub_thetaDigitMax_real_mono θ x
  have hT_nn : ∀ n, 0 ≤ T n := fun n ↦
    sub_nonneg.mpr (Nat.cast_le.mpr (thetaDigitMax_le_thetaDigitSum θ n x))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) hc_pos)
  let δ : ℝ := 1 / ((r : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hcδ : c * δ < ε / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc_pos).mp hr
  let f : ℕ → ℕ := dvSubseq δ
  have hsub_t : Tendsto (fun k : ℕ ↦ T (f k) / a (f k)) atTop (𝓝 c) := hx r
  have hrat : Tendsto (fun k : ℕ ↦ a (f (k + 1)) / a (f k)) atTop (𝓝 (1 + δ)) :=
    tendsto_dvNorm_ratio hδ
  have hrat_inv : Tendsto (fun k : ℕ ↦ a (f k) / a (f (k + 1))) atTop (𝓝 (1 / (1 + δ))) := by
    have h := hrat.inv₀ (by linarith)
    rw [← one_div] at h
    exact h.congr fun k ↦ by rw [inv_div]
  have hlo_t :
      Tendsto (fun k : ℕ ↦ (T (f k) / a (f k)) * (a (f k) / a (f (k + 1))))
        atTop (𝓝 (c / (1 + δ))) := by
    simpa only [mul_one_div] using hsub_t.mul hrat_inv
  have hhi_t :
      Tendsto (fun k : ℕ ↦ (T (f (k + 1)) / a (f (k + 1))) * (a (f (k + 1)) / a (f k)))
        atTop (𝓝 (c * (1 + δ))) :=
    (hsub_t.comp (tendsto_add_atTop_nat 1)).mul hrat
  have hlo_gt : c - ε < c / (1 + δ) := by
    have hdiff : c - c / (1 + δ) = c * δ / (1 + δ) := by
      field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
    have hlt : c * δ / (1 + δ) < c * δ :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [mul_pos hc_pos hδ])
    linarith
  have hhi_lt : c * (1 + δ) < c + ε := by nlinarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hlo_t.eventually (lt_mem_nhds hlo_gt))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hhi_t.eventually (gt_mem_nhds hhi_lt))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp (eventually_dvSubseq_bounds hδ)
  let K₀ : ℕ := max (max K₁ K₂) K₃
  refine ⟨f K₀, fun n hn ↦ ?_⟩
  obtain ⟨k, hkK₀, hfk_le, hn_le⟩ :=
    exists_bracket_of_monotone_tendsto (monotone_dvSubseq hδ) (tendsto_dvSubseq_atTop hδ) K₀ hn
  have hk1 : K₁ ≤ k := (le_trans (le_max_left K₁ K₂) (le_max_left _ K₃)).trans hkK₀
  have hk2 : K₂ ≤ k := (le_trans (le_max_right K₁ K₂) (le_max_left _ K₃)).trans hkK₀
  have hk3 : K₃ ≤ k := (le_max_right _ K₃).trans hkK₀
  have hfk2 : 2 ≤ f k := (hK₃ k hk3).2.1
  have hafk_pos : 0 < a (f k) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith [(hK₃ k hk3).2.2.1])
  have han_pos : 0 < a n := hafk_pos.trans_le (mul_log_mono_of_ge_two hfk2 hfk_le)
  have hafk1_pos : 0 < a (f (k + 1)) :=
    han_pos.trans_le (mul_log_mono_of_ge_two (hfk2.trans hfk_le) hn_le)
  have hlo_sand :
      (T (f k) / a (f k)) * (a (f k) / a (f (k + 1))) ≤ T n / a n := by
    rw [div_mul_div_cancel₀ hafk_pos.ne']
    exact (div_le_div_of_nonneg_right (hT_mono hfk_le) hafk1_pos.le).trans
      (div_le_div_of_nonneg_left (hT_nn n) han_pos
        (mul_log_mono_of_ge_two (hfk2.trans hfk_le) hn_le))
  have hhi_sand :
      T n / a n ≤ (T (f (k + 1)) / a (f (k + 1))) * (a (f (k + 1)) / a (f k)) := by
    rw [div_mul_div_cancel₀ hafk1_pos.ne']
    exact (div_le_div_of_nonneg_right (hT_mono hn_le) han_pos.le).trans
      (div_le_div_of_nonneg_left (hT_nn (f (k + 1))) hafk_pos
        (mul_log_mono_of_ge_two hfk2 hfk_le))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hK₁ k hk1, hlo_sand], by linarith [hK₂ k hk2, hhi_sand]⟩

/-- **Diamond–Vaaler Strong Law (`[0, θ]`-support form)**: for `0 < θ`, `1 ≤ m`, and
`θ ^ 2 = 1 / m`, for $\gamma_\theta$-almost every $x$, $x \in [0, \theta]$ and
$(S_{n,\theta}(x) - L_{n,\theta}(x)) / (n \log n) \to 1 / \log(1 + \theta^2)$. -/
theorem diamond_vaaler_strong_law_Icc {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ∀ᵐ x ∂(thetaGaussMeasure θ),
      x ∈ Set.Icc 0 θ ∧
        Tendsto
          (fun n : ℕ ↦
            ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) /
              ((n : ℝ) * Real.log (n : ℝ)))
          atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  have hIcc : ∀ᵐ x ∂(thetaGaussMeasure θ), x ∈ Set.Icc 0 θ :=
    ae_iff.mpr (thetaGaussMeasure_compl_Icc θ)
  filter_upwards [hIcc, diamond_vaaler_strong_law hθ hm hθm] with x hx hlim using ⟨hx, hlim⟩

/-- Concrete non-vacuity witness for maximal-digit negligibility and the Diamond–Vaaler Strong Law
at $m = 2$, $\theta = 1 / \sqrt{2}$. -/
theorem diamond_vaaler_strong_law_witness :
    let θ : ℝ := 1 / Real.sqrt 2
    (0 < θ ∧ θ < 1 ∧ Irrational θ ∧ θ ^ 2 = 1 / (2 : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto
          (fun n : ℕ ↦
            (thetaGaussMeasure θ).real
              {x ∈ Set.Icc 0 θ |
                ε < (thetaDigitMax θ n x : ℝ) / ((n : ℝ) * Real.log (n : ℝ))})
          atTop (𝓝 0)) ∧
      ∀ᵐ x ∂(thetaGaussMeasure θ),
        x ∈ Set.Icc 0 θ ∧
          Tendsto
            (fun n : ℕ ↦
              ((thetaDigitSum θ n x : ℝ) - (thetaDigitMax θ n x : ℝ)) /
                ((n : ℝ) * Real.log (n : ℝ)))
            atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  let θ : ℝ := 1 / Real.sqrt 2
  have hsqrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_pos : 0 < θ := one_div_pos.mpr (zero_lt_one.trans hsqrt)
  have hθ_lt : θ < 1 := (div_lt_one (zero_lt_one.trans hsqrt)).mpr hsqrt
  have hθ_irr : Irrational θ := by
    rw [show θ = (Real.sqrt 2)⁻¹ from one_div _]; exact irrational_sqrt_two.inv
  have hθ_sq : θ ^ 2 = 1 / (2 : ℝ) := by
    dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hm2 : 1 ≤ (2 : ℕ) := by decide
  exact ⟨⟨hθ_pos, hθ_lt, hθ_irr, hθ_sq⟩,
    fun _ hε ↦ tendsto_measureReal_thetaDigitMax_div_gt hθ_pos hm2 hθ_sq hε,
    diamond_vaaler_strong_law_Icc hθ_pos hm2 hθ_sq⟩

end MainTheorem

end Papers.arxiv_2601_13296
