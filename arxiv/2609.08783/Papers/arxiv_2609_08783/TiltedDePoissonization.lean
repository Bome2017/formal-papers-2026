module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ModelAndDesign
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Finite
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Tilted Poissonization and Anti-Concentration De-Poissonization

Formalizes the tilted Poissonization / de-Poissonization engine from Appendix A.2 and Appendix B.2
of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`): Stirling lower bounds for
`Po(n){n}`, Stirling upper bounds for `Bin(m, 1/2){k}`, a fair-Bernoulli/residual mixture
anti-concentration bound for sums of independent `ℕ`-valued random variables with positive mass at
`0` and `1`, and an exponential-tilting de-Poissonization inequality over disjoint cell
restrictions of `finitePoissonLaw`.

## Main declarations

* `Papers.«arxiv-2609.08783».poissonMeasure_self_ge`,
  `Papers.«arxiv-2609.08783».poissonMeasure_self_ge_inv_sqrt`: Stirling lower bound
  `Po(n).real {n} ≥ 1 / (exp 1 * √n)` (`m.tex:1337`).
* `Papers.«arxiv-2609.08783».binomial_half_singleton_le`,
  `Papers.«arxiv-2609.08783».binomial_half_singleton_le_inv_sqrt`: Stirling upper bound
  `Bin(m, 1/2).real {k} ≤ 2 / √(m + 1)` (`m.tex:1311`).
* `Papers.«arxiv-2609.08783».indep_nat_sum_singleton_le_of_zero_one_lb`: anti-concentration for
  independent `ℕ`-valued sums via `Bernoulli(1/2)` mixture coupling and Chebyshev (`m.tex:1309`).
* `Papers.«arxiv-2609.08783».finitePoissonLaw_real_eval_eq`,
  `Papers.«arxiv-2609.08783».depoissonizationConst`,
  `Papers.«arxiv-2609.08783».poisson_tilted_depoissonization`,
  `Papers.«arxiv-2609.08783».designPiMeasure_cellSet_tilted_depoissonization`: tilted
  `finitePoissonLaw` de-Poissonization (`m.tex:1281--1345, 2722--2733`).

## Source correspondence

* `m.tex`, Appendix A.2 (`lem:pe-availability` proof, `eq:poisson-tilt-normalizer-new`,
  `eq:tilted-total-anticoncentration-new`, `eq:joint-poisson-certificate-tail-new`, lines
  1281--1345).
* `m.tex`, Appendix B.2 (`prop:raw-close-pair` proof, `eq:direct-pair-availability`, lines
  2722--2733).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2609_08783

/-! ### 1. Stirling factorial and binomial anti-concentration bounds (`m.tex:1311, 1337`) -/

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hanti := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hanti
  have hform := Stirling.log_stirlingSeq_formula (m + 1)
  have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - 1 / 2 * Real.log 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
      (Real.sqrt_pos.mpr zero_lt_two).ne', Real.log_exp, Real.log_sqrt zero_le_two]
    ring
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hlog_le : Real.log ((m + 1)! : ℝ) ≤
      1 + 1 / 2 * Real.log ((m + 1 : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) := by
    have hmul2 : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_mul two_ne_zero hm_pos.ne'
    have htmp := hanti.trans_eq h1
    rw [hform] at htmp
    push_cast at htmp ⊢
    rw [show (2 : ℝ) * ((m : ℝ) + 1) = 2 * ((m + 1 : ℕ) : ℝ) by push_cast; ring, hmul2] at htmp
    push_cast at htmp
    linarith
  have hrhs_log :
      Real.log (Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
      1 + 1 / 2 * Real.log ((m + 1 : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) := by
    have hpow_pos : 0 < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
    have hmul_pos : 0 < Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_mul hmul_pos.ne' hpow_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr hm_pos).ne',
      Real.log_exp, Real.log_sqrt hm_pos.le, Real.log_pow]
    ring
  have hexp := Real.exp_le_exp.mpr (hlog_le.trans_eq hrhs_log.symm)
  have hfac_pos : (0 : ℝ) < ((m + 1)! : ℝ) := by positivity
  have hrhs_pos : 0 < Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  rwa [Real.exp_log hfac_pos, Real.exp_log hrhs_pos] at hexp

/-- Explicit Stirling lower bound on the self-atom probability `Po(n).real {n}` (`m.tex:1337`). -/
theorem poissonMeasure_self_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (Real.exp 1 * Real.sqrt n) ≤ (ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n} := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  have hup := factorial_le_stirling_upper hn
  have hpow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  rw [hpow] at hup
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < Real.exp 1 * Real.sqrt n := by positivity
  rw [div_le_div_iff₀ hden_pos hfac_pos]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hup

/-- Stirling lower bound `∃ c > 0, ∀ n ≥ 1, c / √n ≤ Po(n).real {n}` (`m.tex:1337`). -/
theorem poissonMeasure_self_ge_inv_sqrt :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c / Real.sqrt n ≤ (ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n} := by
  refine ⟨(Real.exp 1)⁻¹, by positivity, fun n hn => ?_⟩
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using poissonMeasure_self_ge hn

private lemma choose_two_mul_div_two_pow_le {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r) ≤ Real.exp 1 / (Real.pi * Real.sqrt (2 * r)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hchoose_nat : (2 * r).choose r * r ! * r ! = (2 * r)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    rwa [show 2 * r - r = r by omega] at h
  have hchoose_real : ((2 * r).choose r : ℝ) * (r ! : ℝ) ^ 2 = ((2 * r)! : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hchoose_nat
    push_cast at h
    linarith [h]
  have hup := factorial_le_stirling_upper (by omega : 1 ≤ 2 * r)
  have hlow_sq :
      2 * Real.pi * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ (2 * r) ≤ (r ! : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (Stirling.le_factorial_stirling r) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2] at h1
    exact h1
  have hpow_split :
      (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) =
        (2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r) := by
    rw [show ((2 * r : ℕ) : ℝ) / Real.exp 1 = 2 * ((r : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow]
  have hmain : ((2 * r).choose r : ℝ) *
      (2 * Real.pi * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ (2 * r)) ≤
      Real.exp 1 * Real.sqrt (2 * r) *
        ((2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r)) := by
    calc
      ((2 * r).choose r : ℝ) * (2 * Real.pi * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ (2 * r))
          ≤ ((2 * r).choose r : ℝ) * (r ! : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlow_sq (by positivity)
      _ = ((2 * r)! : ℝ) := hchoose_real
      _ ≤ Real.exp 1 * Real.sqrt ((2 * r : ℕ) : ℝ) *
            (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) := hup
      _ = Real.exp 1 * Real.sqrt (2 * r) *
            ((2 : ℝ) ^ (2 * r) * ((r : ℝ) / Real.exp 1) ^ (2 * r)) := by
          rw [hpow_split]; push_cast; rfl
  have hcancel : ((2 * r).choose r : ℝ) * (2 * Real.pi * (r : ℝ)) ≤
      Real.exp 1 * Real.sqrt (2 * r) * (2 : ℝ) ^ (2 * r) :=
    le_of_mul_le_mul_right (by linarith [hmain])
      (by positivity : 0 < ((r : ℝ) / Real.exp 1) ^ (2 * r))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (r : ℝ)))
  calc
    ((2 * r).choose r : ℝ) * (Real.pi * Real.sqrt (2 * r)) * Real.sqrt (2 * r)
        = ((2 * r).choose r : ℝ) * (Real.pi * (Real.sqrt (2 * r) * Real.sqrt (2 * r))) := by ring
    _ = ((2 * r).choose r : ℝ) * (2 * Real.pi * (r : ℝ)) := by
        rw [Real.mul_self_sqrt (by positivity)]; ring
    _ ≤ Real.exp 1 * Real.sqrt (2 * r) * (2 : ℝ) ^ (2 * r) := hcancel
    _ = Real.exp 1 * (2 : ℝ) ^ (2 * r) * Real.sqrt (2 * r) := by ring

/-- Explicit Stirling upper bound on the central/arbitrary atom of `Bin(m, 1/2)` (`m.tex:1311`). -/
theorem binomial_half_singleton_le (m k : ℕ) :
    (ProbabilityTheory.binomial m ⟨1 / 2, by norm_num, by norm_num⟩).real {k} ≤
      2 / Real.sqrt (m + 1) := by
  let halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change (ProbabilityTheory.binomial m halfI).real {k} ≤ 2 / Real.sqrt (m + 1)
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ProbabilityTheory.binomial_zero]
    exact measureReal_le_one.trans (by norm_num)
  by_cases hkm : m < k
  · rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt hkm]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have hk_le : k ≤ m := Nat.le_of_not_lt hkm
  rw [ProbabilityTheory.binomial_real_singleton]
  have hpow_half : ((halfI : ℝ) ^ k) * (1 - (halfI : ℝ)) ^ (m - k) = ((2 : ℝ) ^ m)⁻¹ := by
    have h1 : 1 - (halfI : ℝ) = (2 : ℝ)⁻¹ := by norm_num [halfI]
    have h0 : (halfI : ℝ) = (2 : ℝ)⁻¹ := by norm_num [halfI]
    rw [h1, h0, ← pow_add, Nat.add_sub_of_le hk_le, inv_pow]
  have hmid : (m.choose k : ℝ) ≤ (m.choose (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k m
  have hstep1 : (m.choose k : ℝ) * (halfI : ℝ) ^ k * (1 - (halfI : ℝ)) ^ (m - k) ≤
      (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m := by
    rw [mul_assoc, hpow_half, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hmid (by positivity)
  refine hstep1.trans ?_
  rcases eq_or_ne m 1 with rfl | hm1
  · norm_num
    linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  set r : ℕ := m / 2
  have hr1 : 1 ≤ r := by omega
  have hbound_r : (m.choose r : ℝ) / (2 : ℝ) ^ m ≤
      Real.exp 1 / (Real.pi * Real.sqrt (2 * r)) := by
    rcases (by omega : m = 2 * r ∨ m = 2 * r + 1) with hm_eq | hm_eq
    · rw [hm_eq]
      exact choose_two_mul_div_two_pow_le hr1
    · rw [hm_eq]
      have hrel : (r + 1) * (2 * r + 1).choose r = (2 * r + 1) * (2 * r).choose r := by
        rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1),
          show 2 * r + 1 - r = r + 1 by omega, mul_comm (r + 1),
          ← Nat.add_one_mul_choose_eq (2 * r) r]
      have hrel_real : ((r : ℝ) + 1) * ((2 * r + 1).choose r : ℝ) =
          (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hrel
        push_cast at h
        exact h
      have hle_ratio : ((2 * r + 1).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1) ≤
          ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r) := by
        have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        rw [pow_succ, div_mul_eq_div_div, div_le_iff₀ (by positivity)]
        calc
          ((2 * r + 1).choose r : ℝ) / (2 : ℝ) ^ (2 * r)
              = (((r : ℝ) + 1)⁻¹ * (((r : ℝ) + 1) * ((2 * r + 1).choose r : ℝ))) /
                  (2 : ℝ) ^ (2 * r) := by congr 1; field_simp [hr1_pos.ne']
          _ = (((r : ℝ) + 1)⁻¹ * ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ))) /
                  (2 : ℝ) ^ (2 * r) := by rw [hrel_real]
          _ ≤ (((r : ℝ) + 1)⁻¹ * ((2 * ((r : ℝ) + 1)) * ((2 * r).choose r : ℝ))) /
                  (2 : ℝ) ^ (2 * r) := by gcongr; linarith
          _ = (((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r)) * 2 := by field_simp [hr1_pos.ne']
      exact hle_ratio.trans (choose_two_mul_div_two_pow_le hr1)
  have hm_plus_le : (m : ℝ) + 1 ≤ 2 * (2 * (r : ℝ)) := by
    exact_mod_cast (by omega : m + 1 ≤ 2 * (2 * r))
  have hsqrt_le : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (2 * r) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hm_plus_le
  have hexp_sqrt2 : Real.exp 1 * Real.sqrt 2 ≤ 2 * Real.pi := by
    have he := Real.exp_one_lt_d9
    have hpi := Real.pi_gt_three
    have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg 2]
  refine hbound_r.trans ?_
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    Real.exp 1 * Real.sqrt ((m : ℝ) + 1)
        ≤ Real.exp 1 * (Real.sqrt 2 * Real.sqrt (2 * r)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos 1).le
    _ = (Real.exp 1 * Real.sqrt 2) * Real.sqrt (2 * r) := by ring
    _ ≤ (2 * Real.pi) * Real.sqrt (2 * r) :=
          mul_le_mul_of_nonneg_right hexp_sqrt2 (Real.sqrt_nonneg _)
    _ = 2 * (Real.pi * Real.sqrt (2 * r)) := by ring

/-- Stirling upper bound `∃ C > 0, ∀ m k, Bin(m, 1/2).real {k} ≤ C / √(m + 1)` (`m.tex:1311`). -/
theorem binomial_half_singleton_le_inv_sqrt :
    ∃ C > 0, ∀ m k : ℕ,
      (ProbabilityTheory.binomial m ⟨1 / 2, by norm_num, by norm_num⟩).real {k} ≤
        C / Real.sqrt (m + 1) :=
  ⟨2, by positivity, binomial_half_singleton_le⟩

/-! ### 2. Mixture anti-concentration for independent `ℕ`-valued sums (`m.tex:1303--1322`) -/

private noncomputable def residWeight (μ : Measure ℕ) (ρ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ k = 1 then (μ.real {k} - ρ / 2) / (1 - ρ) else μ.real {k} / (1 - ρ)

private lemma residWeight_nonneg {μ : Measure ℕ} {ρ : ℝ} (hρ1 : ρ < 1)
    (h0 : ρ / 2 ≤ μ.real {0}) (h1 : ρ / 2 ≤ μ.real {1}) (k : ℕ) :
    0 ≤ residWeight μ ρ k := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  simp only [residWeight]
  split_ifs with hk
  · rcases hk with rfl | rfl
    · exact div_nonneg (sub_nonneg.mpr h0) h1ρ.le
    · exact div_nonneg (sub_nonneg.mpr h1) h1ρ.le
  · exact div_nonneg measureReal_nonneg h1ρ.le

private lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun k : ℕ => μ.real {k}) 1 := by
  have htsum : (∑' k : ℕ, μ {k}) = 1 := by
    have h := (lintegral_countable' (μ := μ) (1 : ℕ → ℝ≥0∞)).symm
    simpa only [Pi.one_apply, one_mul, lintegral_one, measure_univ] using h
  have hsum := ENNReal.hasSum_toReal
    (by rw [htsum]; exact ENNReal.one_ne_top : (∑' k : ℕ, μ {k}) ≠ ⊤)
  rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ {k}),
    htsum, ENNReal.toReal_one] at hsum
  exact hsum

private lemma hasSum_residWeight {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hρ1 : ρ < 1) :
    HasSum (residWeight μ ρ) 1 := by
  have h1ρ : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ1).ne'
  have hdiff := (((hasSum_measureReal_singleton μ).sub (hasSum_ite_eq 0 (ρ / 2))).sub
    (hasSum_ite_eq 1 (ρ / 2))).div_const (1 - ρ)
  rw [show (1 - ρ / 2 - ρ / 2) / (1 - ρ) = 1 by
    rw [show 1 - ρ / 2 - ρ / 2 = 1 - ρ by ring, div_self h1ρ]] at hdiff
  refine hdiff.congr_fun fun k => ?_
  rcases k with _ | _ | k <;> simp [residWeight]

private noncomputable def residMeasure (μ : Measure ℕ) (ρ : ℝ) : Measure ℕ :=
  Measure.count.withDensity fun k => ENNReal.ofReal (residWeight μ ρ k)

private lemma isProbabilityMeasure_residMeasure {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hρ1 : ρ < 1) (h0 : ρ / 2 ≤ μ.real {0}) (h1 : ρ / 2 ≤ μ.real {1}) :
    IsProbabilityMeasure (residMeasure μ ρ) := by
  refine ⟨?_⟩
  rw [residMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count]
  have hsum := hasSum_residWeight (μ := μ) hρ1
  rw [← ENNReal.ofReal_tsum_of_nonneg (residWeight_nonneg hρ1 h0 h1) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

private lemma residMeasure_singleton (μ : Measure ℕ) (ρ : ℝ) (k : ℕ) :
    residMeasure μ ρ {k} = ENNReal.ofReal (residWeight μ ρ k) := by
  rw [residMeasure, withDensity_apply _ (measurableSet_singleton k),
    lintegral_singleton, Measure.count_singleton, mul_one]

private lemma map_mixture_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h0 : ρ / 2 ≤ μ.real {0}) (h1 : ρ / 2 ≤ μ.real {1}) :
    let p_ρ : unitInterval := ⟨ρ, hρ0.le, hρ1.le⟩
    let halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let berBool : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p_ρ
    let fair01 : Measure ℕ := ProbabilityTheory.bernoulliMeasure 1 0 halfI
    (berBool.prod (fair01.prod (residMeasure μ ρ))).map
      (fun p : Bool × ℕ × ℕ => if p.1 then p.2.1 else p.2.2) = μ := by
  intro p_ρ halfI berBool fair01
  have := isProbabilityMeasure_residMeasure hρ1 h0 h1
  have hm : Measurable (fun p : Bool × ℕ × ℕ => if p.1 then p.2.1 else p.2.2) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hm (measurableSet_singleton k)]
  have hpre : (fun p : Bool × ℕ × ℕ => if p.1 then p.2.1 else p.2.2) ⁻¹' {k} =
      ({true} ×ˢ ({k} ×ˢ Set.univ)) ∪ ({false} ×ˢ (Set.univ ×ˢ {k})) := by
    ext ⟨b, u, v⟩; cases b <;> simp
  have hdisj : Disjoint ({true} ×ˢ ({k} ×ˢ (Set.univ : Set ℕ)))
      ({false} ×ˢ ((Set.univ : Set ℕ) ×ˢ {k})) := by
    rw [Set.disjoint_left]; rintro ⟨b, u, v⟩ ⟨hb1, _⟩ ⟨hb2, _⟩; simp_all
  rw [hpre, measure_union hdisj
    ((measurableSet_singleton false).prod (MeasurableSet.univ.prod (measurableSet_singleton k))),
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]
  have hbt : berBool {true} = ENNReal.ofReal ρ := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p_ρ
      (measurableSet_singleton true) rfl (by decide),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  have hbf : berBool {false} = ENNReal.ofReal (1 - ρ) := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p_ρ
      (measurableSet_singleton false) (by decide) rfl,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hfair : fair01 {k} = ENNReal.ofReal (if k = 0 ∨ k = 1 then 1 / 2 else 0) := by
    rcases k with _ | _ | k
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem halfI
        (measurableSet_singleton 0) (by simp) rfl,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
        show (1 - (halfI : ℝ)) = (1 / 2 : ℝ) by norm_num [halfI]]
      simp
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem halfI
        (measurableSet_singleton 1) rfl (by simp),
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      simp [halfI]
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem halfI
        (measurableSet_singleton (k + 2)) (by simp) (by simp)]
      simp
  rw [hbt, hbf, hfair, residMeasure_singleton]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrw : 0 ≤ residWeight μ ρ k := residWeight_nonneg hρ1 h0 h1 k
  have hμk : ENNReal.ofReal (μ.real {k}) = μ {k} := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {k})]
  rw [← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_mul h1ρ.le,
    ← ENNReal.ofReal_add (mul_nonneg hρ0.le (by split_ifs <;> norm_num))
      (mul_nonneg h1ρ.le hrw), ← hμk]
  congr 1
  simp only [residWeight]
  split_ifs <;> field_simp [h1ρ.ne'] <;> ring

/-- Anti-concentration for a finite sum of independent `ℕ`-valued random variables whose laws each
place at least `ρ / 2` mass on both `0` and `1` (`m.tex:1309--1321`). -/
theorem indep_nat_sum_singleton_le_of_zero_one_lb {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) (μ : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h0 : ∀ i, ρ / 2 ≤ (μ i).real {0}) (h1 : ∀ i, ρ / 2 ≤ (μ i).real {1}) (n : ℕ) :
    (Measure.pi μ).real {x : ι → ℕ | ∑ i : ι, x i = n} ≤
      2 / Real.sqrt (1 + ρ * (Fintype.card ι : ℝ) / 2) +
        4 * (1 - ρ) / (ρ * (Fintype.card ι : ℝ)) := by
  classical
  let p_ρ : unitInterval := ⟨ρ, hρ0.le, hρ1.le⟩
  let halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let berBool : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p_ρ
  let fair01 : Measure ℕ := ProbabilityTheory.bernoulliMeasure 1 0 halfI
  have hres_prob : ∀ i, IsProbabilityMeasure (residMeasure (μ i) ρ) := fun i =>
    isProbabilityMeasure_residMeasure hρ1 (h0 i) (h1 i)
  let ν : ι → Measure (Bool × ℕ × ℕ) := fun i => berBool.prod (fair01.prod (residMeasure (μ i) ρ))
  let P_C : Measure (ι → Bool) := Measure.pi fun _ => berBool
  let P_U : Measure (ι → ℕ) := Measure.pi fun _ => fair01
  let P_V : Measure (ι → ℕ) := Measure.pi fun i => residMeasure (μ i) ρ
  let f_mix : Bool × ℕ × ℕ → ℕ := fun p => if p.1 then p.2.1 else p.2.2
  have hf_meas : Measurable f_mix :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hmap_pi : (Measure.pi ν).map (fun ω i => f_mix (ω i)) = Measure.pi μ := by
    rw [Measure.pi_map_pi (fun _ => hf_meas.aemeasurable)]
    exact congrArg Measure.pi (funext fun i => map_mixture_eq hρ0 hρ1 (h0 i) (h1 i))
  let E_sum : Set (ι → ℕ) := {x : ι → ℕ | ∑ i : ι, x i = n}
  have hm_mix : Measurable (fun (ω : ι → Bool × ℕ × ℕ) (i : ι) => f_mix (ω i)) :=
    measurable_pi_iff.mpr fun i => hf_meas.comp (measurable_pi_apply i)
  have hstep_map : (Measure.pi μ) E_sum =
      (Measure.pi ν) {ω : ι → Bool × ℕ × ℕ | ∑ i : ι, f_mix (ω i) = n} := by
    rw [← hmap_pi, Measure.map_apply hm_mix .of_discrete]; rfl
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow Bool (ℕ × ℕ) ι
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow ℕ ℕ ι
  let eAll := e1.trans ((MeasurableEquiv.refl (ι → Bool)).prodCongr e2)
  have hmpAll : MeasurePreserving eAll (Measure.pi ν) (P_C.prod (P_U.prod P_V)) :=
    ((MeasurePreserving.id P_C).prod
      (measurePreserving_arrowProdEquivProdArrow ℕ ℕ ι (fun _ => fair01)
        (fun i => residMeasure (μ i) ρ))).comp
      (measurePreserving_arrowProdEquivProdArrow Bool (ℕ × ℕ) ι (fun _ => berBool)
        (fun i => fair01.prod (residMeasure (μ i) ρ)))
  let S_prod : Set ((ι → Bool) × ((ι → ℕ) × (ι → ℕ))) :=
    {p | ∑ i : ι, (if p.1 i then p.2.1 i else p.2.2 i) = n}
  have hS_prod_meas : MeasurableSet S_prod :=
    (Finset.measurable_sum Finset.univ fun i _ => Measurable.ite
      (((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton true))
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
      (measurableSet_singleton n)
  have hpre_eAll : eAll ⁻¹' S_prod =
      {ω : ι → Bool × ℕ × ℕ | ∑ i : ι, f_mix (ω i) = n} := rfl
  have hmeas_eq : (Measure.pi μ) E_sum = (P_C.prod (P_U.prod P_V)) S_prod := by
    rw [hstep_map, ← hpre_eAll, ← hmpAll.measure_preimage hS_prod_meas.nullMeasurableSet]
  let J : ℝ := Fintype.card ι
  let M : (ι → Bool) → ℕ := fun c => (Finset.univ.filter fun i => c i = true).card
  let E_bad : Set (ι → Bool) := {c | (M c : ℝ) < ρ * J / 2}
  have hE_bad_meas : MeasurableSet E_bad :=
    measurableSet_lt (Measurable.of_discrete.comp (by fun_prop)) measurable_const
  have hprod_eval : (P_C.prod (P_U.prod P_V)) S_prod =
      ∫⁻ c, ∫⁻ v, P_U {u | ∑ i : ι, (if c i then u i else v i) = n} ∂P_V ∂P_C := by
    rw [Measure.prod_apply hS_prod_meas]
    refine lintegral_congr fun c => ?_
    rw [Measure.prod_apply_symm (measurable_prodMk_left hS_prod_meas)]
    rfl
  have h_inner_bound : ∀ (v : ι → ℕ) (cb : ι → Bool),
      P_U {u | ∑ i : ι, (if cb i then u i else v i) = n} ≤
        if (M cb : ℝ) < ρ * J / 2 then (1 : ℝ≥0∞)
        else ENNReal.ofReal (2 / Real.sqrt (1 + ρ * J / 2)) := by
    intro v cb
    split_ifs with hlt
    · exact prob_le_one
    · have hge : ρ * J / 2 ≤ (M cb : ℝ) := le_of_not_gt hlt
      let S_cb : Finset ι := Finset.univ.filter fun i => cb i = true
      let shift : ℕ := ∑ i ∈ Finset.univ \ S_cb, v i
      have hsplit_sum : ∀ u : ι → ℕ,
          ∑ i : ι, (if cb i then u i else v i) = (∑ i ∈ S_cb, u i) + shift := fun u => by
        rw [← Finset.sum_sdiff (Finset.subset_univ S_cb), add_comm]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
          (Finset.sum_congr rfl fun i hi => ?_)
        · simp [(Finset.mem_filter.mp hi).2]
        · have := (Finset.mem_sdiff.mp hi).2
          simp only [S_cb, Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [Bool.eq_false_iff.mpr this]
      by_cases hn_shift : n < shift
      · have hempty : {u : ι → ℕ | ∑ i : ι, (if cb i then u i else v i) = n} = ∅ := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hsplit_sum u]; omega
        rw [hempty, measure_empty]; exact bot_le
      · have hset_eq : {u : ι → ℕ | ∑ i : ι, (if cb i then u i else v i) = n} =
            {u : ι → ℕ | ∑ i : S_cb, u i.1 = n - shift} := by
          ext u; simp only [Set.mem_ofPred_eq, Finset.sum_coe_sort S_cb u]
          rw [hsplit_sum u]; omega
        have hind_sub : iIndepFun (fun (i : S_cb) (u : ι → ℕ) => u i.1) P_U :=
          (iIndepFun_pi (μ := fun _ => fair01) (X := fun _ x => x)
            fun _ => aemeasurable_id).precomp Subtype.val_injective
        have hlaw_sub : ∀ i : S_cb, HasLaw (fun u : ι → ℕ => u i.1)
            (ProbabilityTheory.bernoulliMeasure 1 0 halfI) P_U := fun i =>
          (measurePreserving_eval (fun _ => fair01) i.1).hasLaw
        have hlaw_sum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_sub hlaw_sub
        rw [Fintype.card_coe] at hlaw_sum
        rw [hset_eq, hlaw_sum.measure_eq (p := fun m => m = n - shift) .of_discrete]
        have hpos_den : 0 < Real.sqrt (1 + ρ * J / 2) := by
          have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
          have : 0 < ρ * J / 2 := by positivity
          positivity
        have hmon : 2 / Real.sqrt ((S_cb.card : ℝ) + 1) ≤ 2 / Real.sqrt (1 + ρ * J / 2) :=
          div_le_div_of_nonneg_left (by norm_num) hpos_den
            (Real.sqrt_le_sqrt (by linarith [show S_cb.card = M cb from rfl]))
        calc
          (ProbabilityTheory.binomial S_cb.card halfI) {m | m = n - shift}
              = ENNReal.ofReal ((ProbabilityTheory.binomial S_cb.card halfI).real {n - shift}) := by
                rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
          _ ≤ ENNReal.ofReal (2 / Real.sqrt (1 + ρ * J / 2)) :=
              ENNReal.ofReal_le_ofReal
                ((binomial_half_singleton_le S_cb.card (n - shift)).trans hmon)
  have h_outer_bound :
      (Measure.pi μ) E_sum ≤ P_C E_bad + ENNReal.ofReal (2 / Real.sqrt (1 + ρ * J / 2)) := by
    rw [hmeas_eq, hprod_eval]
    have hstep_c : (∫⁻ c, ∫⁻ v, P_U {u | ∑ i : ι, (if c i then u i else v i) = n} ∂P_V ∂P_C) ≤
        ∫⁻ c, (E_bad.indicator (fun _ => (1 : ℝ≥0∞)) c +
          E_badᶜ.indicator (fun _ => ENNReal.ofReal (2 / Real.sqrt (1 + ρ * J / 2))) c) ∂P_C := by
      refine lintegral_mono fun c => ?_
      have h_v : (∫⁻ v, P_U {u | ∑ i : ι, (if c i then u i else v i) = n} ∂P_V) ≤
          if (M c : ℝ) < ρ * J / 2 then (1 : ℝ≥0∞)
          else ENNReal.ofReal (2 / Real.sqrt (1 + ρ * J / 2)) := by
        calc
          (∫⁻ v, P_U {u | ∑ i : ι, (if c i then u i else v i) = n} ∂P_V)
              ≤ ∫⁻ _ : ι → ℕ, (if (M c : ℝ) < ρ * J / 2 then (1 : ℝ≥0∞)
                  else ENNReal.ofReal (2 / Real.sqrt (1 + ρ * J / 2))) ∂P_V :=
                lintegral_mono fun v => h_inner_bound v c
          _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      refine h_v.trans_eq ?_
      by_cases hc : (M c : ℝ) < ρ * J / 2 <;> simp [E_bad, hc]
    refine hstep_c.trans ?_
    rw [lintegral_add_left (measurable_const.indicator hE_bad_meas),
      lintegral_indicator hE_bad_meas, lintegral_indicator hE_bad_meas.compl,
      setLIntegral_const, setLIntegral_const, one_mul]
    gcongr
    exact mul_le_of_le_one_right bot_le prob_le_one
  -- Bound `P_C E_bad` via Chebyshev on `M ~ Bin(J, ρ)`
  have hM_fun : M = fun c : ι → Bool => ∑ i : ι, if c i = true then 1 else 0 :=
    funext fun c => by simp only [M, Finset.card_filter]
  have hB_law : ∀ i : ι, HasLaw (fun c : ι → Bool => if c i = true then (1 : ℕ) else 0)
      (ProbabilityTheory.bernoulliMeasure 1 0 p_ρ) P_C := fun i => by
    have h2 : HasLaw (fun b : Bool => if b = true then (1 : ℕ) else 0)
        (ProbabilityTheory.bernoulliMeasure 1 0 p_ρ) berBool := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      change berBool.map (fun b => if b then 1 else 0) = _
      rw [ProbabilityTheory.map_bernoulliMeasure' true false Measurable.of_discrete p_ρ]; rfl
    exact h2.comp (measurePreserving_eval (fun _ => berBool) i).hasLaw
  have hB_ind : iIndepFun (fun (i : ι) (c : ι → Bool) => if c i = true then (1 : ℕ) else 0) P_C :=
    iIndepFun_pi (μ := fun _ => berBool) (X := fun _ b => if b = true then (1 : ℕ) else 0)
      fun _ => Measurable.of_discrete.aemeasurable
  have hM_law : HasLaw M (ProbabilityTheory.binomial (Fintype.card ι) p_ρ) P_C := by
    rw [hM_fun]; exact TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hB_ind hB_law
  have hMR_law : HasLaw (fun c : ι → Bool => (M c : ℝ))
      ((ProbabilityTheory.binomial (Fintype.card ι) p_ρ).map (Nat.cast : ℕ → ℝ)) P_C :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ)
        ((ProbabilityTheory.binomial (Fintype.card ι) p_ρ).map (Nat.cast : ℕ → ℝ))
        (ProbabilityTheory.binomial (Fintype.card ι) p_ρ)).comp hM_law
  have hmean : P_C[fun c => (M c : ℝ)] = ρ * J :=
    ProbabilityTheory.integral_of_hasLaw_binomial hMR_law
  have hmemLp : MemLp (fun c : ι → Bool => (M c : ℝ)) 2 P_C := by
    refine memLp_of_bounded (a := 0) (b := J) ?_ Measurable.of_discrete.aestronglyMeasurable 2
    refine Filter.Eventually.of_forall fun c => ⟨Nat.cast_nonneg _, ?_⟩
    dsimp only [M, J]
    exact_mod_cast (Finset.card_filter_le Finset.univ fun i => c i = true).trans_eq Finset.card_univ
  have hJ_pos : (0 : ℝ) < J := by dsimp only [J]; exact_mod_cast hι
  have hsub_bad : E_bad ⊆ {c : ι → Bool | ρ * J / 2 ≤ |(M c : ℝ) - P_C[fun c => (M c : ℝ)]|} := by
    intro c hc
    have hlt : (M c : ℝ) < ρ * J / 2 := hc
    rw [Set.mem_ofPred_eq, hmean, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have hcheb : P_C E_bad ≤ ENNReal.ofReal (4 * (1 - ρ) / (ρ * J)) := by
    refine (measure_mono hsub_bad).trans
      ((ProbabilityTheory.meas_ge_le_variance_div_sq hmemLp (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_))
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hMR_law]
    have heq : ρ * (1 - ρ) * J / (ρ * J / 2) ^ 2 = 4 * (1 - ρ) / (ρ * J) := by
      field_simp [hρ0.ne', hJ_pos.ne']; norm_num
    rw [heq]
  have hreal := ENNReal.toReal_mono (by finiteness) (h_outer_bound.trans (add_le_add hcheb le_rfl))
  rw [← measureReal_def, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith [hreal]

/-! ### 3. Tilted `finitePoissonLaw` de-Poissonization (`m.tex:1281--1345, 2722--2733`) -/

/-- Closed-form cell-count probability under `finitePoissonLaw r P_X` for any measurable set `S`. -/
theorem finitePoissonLaw_real_eval_eq {X : Type*} [MeasurableSpace X] (r : ℝ≥0)
    (P_X : Measure X) [IsProbabilityMeasure P_X] {S : Set X} (hS : MeasurableSet S) (k : ℕ) :
    (TauCeti.Probability.finitePoissonLaw r P_X).real {ξ | ξ S = (k : ℝ≥0∞)} =
      (ProbabilityTheory.poissonMeasure (r * (P_X S).toNNReal)).real {k} := by
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw r P_X
  have hlaw := hPRM.hasLaw hS (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P_X S))
  have hrate : (((r : ℝ≥0∞) • P_X) S).toNNReal = r * (P_X S).toNNReal := by simp
  rw [hrate] at hlaw
  have hmeas_eq : (TauCeti.Probability.finitePoissonLaw r P_X) {ξ | ξ S = (k : ℝ≥0∞)} =
      ((ProbabilityTheory.poissonMeasure (r * (P_X S).toNNReal)).map (Nat.cast : ℕ → ℝ≥0∞))
        {(k : ℝ≥0∞)} := by
    simpa [id] using hlaw.measure_eq (p := fun z : ℝ≥0∞ => z = (k : ℝ≥0∞))
      (measurableSet_singleton _)
  rw [measureReal_def, hmeas_eq,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(k : ℝ≥0∞)} = {k} from by ext m; simp,
    ← measureReal_def]

/-- Universal constant `C(a₀, a₁, r_hi)` appearing in the tilted de-Poissonization tail bound. -/
noncomputable def depoissonizationConst (a0 a1 r_hi : ℝ) : ℝ :=
  let ρ := min (min (2 * a0) (2 * a1)) (1 / 2)
  Real.exp 1 * (2 * Real.sqrt (2 * r_hi / ρ) + 4 * (1 - ρ) * Real.sqrt r_hi / ρ)

lemma depoissonizationConst_def (a0 a1 r_hi : ℝ) :
    depoissonizationConst a0 a1 r_hi =
      let ρ := min (min (2 * a0) (2 * a1)) (1 / 2)
      Real.exp 1 * (2 * Real.sqrt (2 * r_hi / ρ) + 4 * (1 - ρ) * Real.sqrt r_hi / ρ) := by rfl

lemma depoissonizationConst_pos {a0 a1 r_hi : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hr_hi : 0 < r_hi) :
    0 < depoissonizationConst a0 a1 r_hi := by
  rw [depoissonizationConst_def]
  dsimp only
  set ρ := min (min (2 * a0) (2 * a1)) (1 / 2)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 < 1 - ρ := by linarith [min_le_right (min (2 * a0) (2 * a1)) (1 / 2)]
  have hs1 : 0 < Real.sqrt (2 * r_hi / ρ) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt r_hi := Real.sqrt_pos.mpr hr_hi
  positivity

private lemma measurable_restrict_set {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) :
    Measurable (fun ξ : Measure X => ξ.restrict A) :=
  Measure.measurable_measure.mpr fun s hs => by
    simpa only [Measure.restrict_apply hs, Function.comp_def] using
      Measure.measurable_coe (hs.inter hA)

private lemma lintegral_factor_mul_prod_erase {Ω Y ι : Type*} {mΩ : MeasurableSpace Ω}
    {mY : MeasurableSpace Y} {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : ι → Ω → Y} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ j, Measurable (Z j))
    {g : ι → Y → ℝ≥0∞} (hg_meas : ∀ j, Measurable (g j))
    (hg_int : ∀ j, ∫⁻ ω, g j (Z j ω) ∂P = 1)
    {i : ι} {f : Y → ℝ≥0∞} (hf_meas : Measurable f) :
    ∫⁻ ω, f (Z i ω) * ∏ j ∈ Finset.univ.erase i, g j (Z j ω) ∂P =
      ∫⁻ ω, f (Z i ω) ∂P := by
  let ψ : ι → Y → ℝ≥0∞ := fun j y => if j = i then f y else g j y
  have hψ_meas : ∀ j, Measurable (ψ j) := fun j => by
    dsimp [ψ]; split_ifs
    · exact hf_meas
    · exact hg_meas j
  have hψ_m : ∀ j, Measurable (fun ω => ψ j (Z j ω)) := fun j => (hψ_meas j).comp (hZ_meas j)
  have hind : IndepFun (fun ω => ψ i (Z i ω))
      (∏ j ∈ Finset.univ.erase i, fun ω => ψ j (Z j ω)) P :=
    ((hZ_ind.comp ψ hψ_meas).indepFun_finsetProd_of_notMem hψ_m
      (Finset.notMem_erase i Finset.univ)).symm
  have hfi : (fun ω => ψ i (Z i ω)) = fun ω => f (Z i ω) := by ext ω; simp [ψ]
  have hprod : (∏ j ∈ Finset.univ.erase i, fun ω => ψ j (Z j ω)) =
      fun ω => ∏ j ∈ Finset.univ.erase i, g j (Z j ω) := by
    ext ω; simp only [Finset.prod_apply]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [ψ, (Finset.mem_erase.mp hj).1]
  rw [hfi, hprod] at hind
  have hm1 : AEMeasurable (fun ω => f (Z i ω)) P := (hf_meas.comp (hZ_meas i)).aemeasurable
  have hm2 : AEMeasurable (fun ω => ∏ j ∈ Finset.univ.erase i, g j (Z j ω)) P :=
    (Finset.measurable_prod _ fun j _ => (hg_meas j).comp (hZ_meas j)).aemeasurable
  rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hm1 hm2 hind]
  have hg_all : iIndepFun (fun j ω => g j (Z j ω)) P := hZ_ind.comp g hg_meas
  have hg_m : ∀ j, Measurable (fun ω => g j (Z j ω)) := fun j => (hg_meas j).comp (hZ_meas j)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.univ.erase i) _ hg_all hg_m]
  simp [hg_int]

private lemma finitePoissonLaw_pi_eq_cond_univ {X : Type*} [MeasurableSpace X]
    (P_X : Measure X) [IsProbabilityMeasure P_X] (n : ℕ) {E : Set (Measure X)}
    (hE : MeasurableSet E) :
    (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X)
        (E ∩ {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)}) =
      (ProbabilityTheory.poissonMeasure (n : ℝ≥0)) {n} *
        (Measure.pi (fun _ : Fin n => P_X))
          {X_samp : Fin n → X | (∑ j : Fin n, Measure.dirac (X_samp j)) ∈ E} := by
  have huniv_meas : MeasurableSet {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _)
  rw [TauCeti.Probability.finitePoissonLaw_apply (n : ℝ≥0) P_X (hE.inter huniv_meas)]
  have hcard_range : ∀ (k : ℕ) (x : ℕ → X),
      (∑ j ∈ Finset.range k, Measure.dirac (x j)) Set.univ = (k : ℝ≥0∞) := fun k x => by simp
  have hintegrand : ∀ k : ℕ,
      Measure.infinitePi (fun _ : ℕ => P_X)
        {x : ℕ → X | (∑ j ∈ Finset.range k, Measure.dirac (x j)) ∈
          E ∩ {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)}} =
      ({n} : Set ℕ).indicator (fun _ =>
        Measure.infinitePi (fun _ : ℕ => P_X)
          {x : ℕ → X | (∑ j ∈ Finset.range n, Measure.dirac (x j)) ∈ E}) k := fun k => by
    by_cases hkn : k = n
    · subst k
      have hset : {x : ℕ → X | (∑ j ∈ Finset.range n, Measure.dirac (x j)) ∈
          E ∩ {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)}} =
          {x : ℕ → X | (∑ j ∈ Finset.range n, Measure.dirac (x j)) ∈ E} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_iff_left_iff_imp]
        intro _; exact hcard_range n x
      rw [hset, Set.indicator_of_mem (Set.mem_singleton n)]
    · have hempty : {x : ℕ → X | (∑ j ∈ Finset.range k, Measure.dirac (x j)) ∈
          E ∩ {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)}} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hmem; have hc := hmem.2; rw [hcard_range k x] at hc
        exact hkn (Nat.cast_injective hc)
      rw [hempty, measure_empty, Set.indicator_of_notMem hkn]
  simp_rw [hintegrand]
  rw [lintegral_indicator (measurableSet_singleton n), setLIntegral_const, mul_comm]
  congr 1
  have hind : iIndepFun (fun (j : Fin n) (x : ℕ → X) => x j.1)
      (Measure.infinitePi (fun _ : ℕ => P_X)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => P_X) (X := fun _ x => x)
      fun _ => measurable_id).precomp Fin.val_injective
  have hmap_inf :
      (Measure.infinitePi (fun _ : ℕ => P_X)).map (fun (x : ℕ → X) (j : Fin n) => x j.1) =
        Measure.pi (fun _ : Fin n => P_X) := by
    rw [hind.map_fun_eq_pi_map (fun j => (measurable_pi_apply j.1).aemeasurable)]
    exact congrArg Measure.pi (funext fun j =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P_X) j.1).map_eq)
  let sum_dirac : (Fin n → X) → Measure X := fun X_samp => ∑ j : Fin n, Measure.dirac (X_samp j)
  have hm_sum : Measurable sum_dirac :=
    Finset.measurable_sum Finset.univ fun j _ =>
      Measure.measurable_dirac.comp (measurable_pi_apply j)
  have hm_eval : Measurable (fun (x : ℕ → X) (j : Fin n) => x j.1) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.1
  rw [← hmap_inf]
  change (Measure.infinitePi (fun _ => P_X))
      {x : ℕ → X | (∑ j ∈ Finset.range n, Measure.dirac (x j)) ∈ E} =
    ((Measure.infinitePi (fun _ => P_X)).map (fun (x : ℕ → X) (j : Fin n) => x j.1))
      (sum_dirac ⁻¹' E)
  rw [Measure.map_apply hm_eval (hE.preimage hm_sum)]
  congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, sum_dirac]
  rw [Fin.sum_univ_eq_sum_range (fun j => Measure.dirac (x j)) n]

/-- Universal tilted `finitePoissonLaw` de-Poissonization inequality (`m.tex:1281--1345,
2722--2733`) for any measurable disjoint cell partition `A : ι → Set X` covering `P_X`-a.e. all
of `X` and any cell indicators `I i` depending only on `ξ.restrict (A i)` that vanish on `0` and
`1` points. -/
theorem poisson_tilted_depoissonization {X : Type*} [MeasurableSpace X] {P_X : Measure X}
    [IsProbabilityMeasure P_X] {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) {r_hi : ℝ} (h_ratio : (n : ℝ) / (Fintype.card ι : ℝ) ≤ r_hi)
    {A : ι → Set X} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) (hA_cov : ∀ᵐ x ∂P_X, x ∈ ⋃ i, A i)
    {I : ι → Measure X → Bool} (hI_meas : ∀ i, Measurable (I i))
    (hI_loc : ∀ i ξ, I i ξ = I i (ξ.restrict (A i)))
    (hI_count : ∀ i ξ, I i ξ = true → ξ (A i) ≠ 0 ∧ ξ (A i) ≠ 1)
    {a0 a1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (ha0_lb : ∀ i, a0 ≤ (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X).real
      {ξ | ξ (A i) = 0})
    (ha1_lb : ∀ i, a1 ≤ (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X).real
      {ξ | ξ (A i) = 1})
    {p_lo : ℝ} (hp_lb : ∀ i, p_lo ≤ (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X).real
      {ξ | I i ξ = true})
    {s : ℝ} (hs_le : s ≤ ((1 - Real.exp (-1)) / 2) * (Fintype.card ι : ℝ) * p_lo) :
    (Measure.pi (fun _ : Fin n => P_X)).real
      {X_samp : Fin n → X |
        ((Finset.univ.filter fun i =>
          I i (∑ j : Fin n, Measure.dirac (X_samp j)) = true).card : ℝ) < s} ≤
      depoissonizationConst a0 a1 r_hi *
        Real.exp (-((1 - Real.exp (-1)) / 2) * (Fintype.card ι : ℝ) * p_lo) := by
  classical
  let P_po : Measure (Measure X) := TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw (n : ℝ≥0) P_X
  have hRes_ind : iIndepFun (fun (i : ι) (ξ : Measure X) => ξ.restrict (A i)) P_po :=
    hPRM.iIndepFun_restrict hA_meas hA_disj
  have hRes_meas : ∀ i, Measurable (fun ξ : Measure X => ξ.restrict (A i)) := fun i =>
    measurable_restrict_set (hA_meas i)
  let ind : ι → Measure X → ℝ := fun i ξ => if I i ξ = true then 1 else 0
  let S : Measure X → ℝ := fun ξ => ∑ i : ι, ind i ξ
  let p_i : ι → ℝ := fun i => P_po.real {ξ | I i ξ = true}
  let ζ : ι → ℝ := fun i => 1 - (1 - Real.exp (-1)) * p_i i
  have hζ_bounds : ∀ i, Real.exp (-1) ≤ ζ i ∧ ζ i ≤ 1 := fun i => by
    have hp0 : 0 ≤ p_i i := measureReal_nonneg
    have hp1 : p_i i ≤ 1 := measureReal_le_one
    have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    exact ⟨by dsimp [ζ]; nlinarith, by dsimp [ζ]; nlinarith⟩
  have hζ_pos : ∀ i, 0 < ζ i := fun i => lt_of_lt_of_le (Real.exp_pos (-1)) (hζ_bounds i).1
  let L : ℝ := ∏ i : ι, ζ i
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => hζ_pos i
  have hL_le : L ≤ Real.exp (-((1 - Real.exp (-1)) * (Fintype.card ι : ℝ) * p_lo)) := by
    have hprod_le : L ≤ ∏ i : ι, Real.exp (-((1 - Real.exp (-1)) * p_i i)) := by
      refine Finset.prod_le_prod₀ (fun i _ => (hζ_pos i).le) fun i _ => ?_
      dsimp [ζ]; linarith [Real.add_one_le_exp (-((1 - Real.exp (-1)) * p_i i))]
    rw [← Real.exp_sum] at hprod_le
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    have hsum_ge : (Fintype.card ι : ℝ) * p_lo ≤ ∑ i : ι, p_i i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hp_lb i
    have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; nlinarith
  let g_w : ι → Measure X → ℝ≥0∞ :=
    fun i η => ENNReal.ofReal (Real.exp (-(if I i η = true then 1 else 0)) / ζ i)
  let w : ι → Measure X → ℝ≥0∞ := fun i ξ => g_w i (ξ.restrict (A i))
  have hg_meas : ∀ i, Measurable (g_w i) := fun i =>
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        ((Measurable.ite ((hI_meas i) (measurableSet_singleton true))
          measurable_const measurable_const).neg)).div_const (ζ i))
  have hw_meas : ∀ i, Measurable (w i) := fun i => (hg_meas i).comp (hRes_meas i)
  have hw_eq : ∀ i ξ, w i ξ = ENNReal.ofReal (Real.exp (-ind i ξ) / ζ i) := fun i ξ => by
    simp only [w, g_w, ind, ← hI_loc i ξ]
  have hw_ind : iIndepFun w P_po := hRes_ind.comp g_w hg_meas
  have hw_int : ∀ i, ∫⁻ ξ, w i ξ ∂P_po = 1 := fun i => by
    have hE_meas : MeasurableSet {ξ : Measure X | I i ξ = true} :=
      (hI_meas i) (measurableSet_singleton true)
    have hsplit : ∀ ξ, w i ξ =
        {ξ | I i ξ = true}.indicator (fun _ => ENNReal.ofReal (Real.exp (-1) / ζ i)) ξ +
        {ξ | I i ξ = true}ᶜ.indicator (fun _ => ENNReal.ofReal (1 / ζ i)) ξ := fun ξ => by
      rw [hw_eq i ξ]; by_cases hI : I i ξ = true <;> simp [hI, ind]
    simp_rw [hsplit]
    rw [lintegral_add_left (measurable_const.indicator hE_meas),
      lintegral_indicator hE_meas, lintegral_indicator hE_meas.compl,
      setLIntegral_const, setLIntegral_const]
    have hP_true : P_po {ξ | I i ξ = true} = ENNReal.ofReal (p_i i) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P_po _)]; rfl
    have hP_false : P_po {ξ | I i ξ = true}ᶜ = ENNReal.ofReal (1 - p_i i) := by
      rw [measure_compl hE_meas (measure_ne_top P_po _), measure_univ, hP_true,
        ENNReal.ofReal_sub 1 measureReal_nonneg, ENNReal.ofReal_one]
    have hp0 : 0 ≤ p_i i := measureReal_nonneg
    have hp1 : 0 ≤ 1 - p_i i := sub_nonneg.mpr measureReal_le_one
    have hζp : 0 ≤ ζ i := (hζ_pos i).le
    rw [hP_true, hP_false, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hζp),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hζp),
      ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (Real.exp_pos _).le hζp) hp0)
        (mul_nonneg (div_nonneg zero_le_one hζp) hp1)]
    have hnum : Real.exp (-1) / ζ i * p_i i + 1 / ζ i * (1 - p_i i) = 1 := by
      have hζ0 : ζ i ≠ 0 := (hζ_pos i).ne'
      dsimp [ζ] at hζ0 ⊢; field_simp [hζ0]; ring
    rw [hnum, ENNReal.ofReal_one]
  let W : Measure X → ℝ≥0∞ := fun ξ => ∏ i : ι, w i ξ
  have hW_eq : ∀ ξ, W ξ = ENNReal.ofReal (Real.exp (-S ξ) / L) := fun ξ => by
    dsimp [W]; simp_rw [hw_eq]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (hζ_pos i).le]
    congr 1; rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  have hW_meas : Measurable W := Finset.measurable_prod Finset.univ fun i _ => hw_meas i
  have hW_int : ∫⁻ ξ, W ξ ∂P_po = 1 := by
    rw [show W = fun ξ => ∏ i : ι, w i ξ from rfl,
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ w hw_ind hw_meas]
    simp [hw_int]
  let P_t : Measure (Measure X) := P_po.withDensity W
  have hPt_prob : IsProbabilityMeasure P_t :=
    ⟨by rw [withDensity_apply W MeasurableSet.univ, setLIntegral_univ, hW_int]⟩
  let k_fun : Measure X → ℕ := fun η => ⌊(η Set.univ).toReal⌋₊
  have hk_meas : Measurable k_fun :=
    Nat.measurable_floor.comp (Measure.measurable_coe MeasurableSet.univ).ennreal_toReal
  let K : ι → Measure X → ℕ := fun i ξ => k_fun (ξ.restrict (A i))
  have hK_eq : ∀ i ξ, K i ξ = ⌊(ξ (A i)).toReal⌋₊ := fun i ξ => by
    simp [K, k_fun, Measure.restrict_apply MeasurableSet.univ]
  have hK_meas : ∀ i, Measurable (K i) := fun i => hk_meas.comp (hRes_meas i)
  have hPt_pi : P_t.map (fun ξ i => K i ξ) = Measure.pi (fun i => P_t.map (K i)) := by
    symm; refine Measure.pi_eq fun t _ => ?_
    have hpre_all : (fun ξ i => K i ξ) ⁻¹' Set.univ.pi t = ⋂ i : ι, K i ⁻¹' t i := by ext ξ; simp
    rw [Measure.map_apply (measurable_pi_iff.mpr hK_meas) (.univ_pi fun _ => .of_discrete),
      hpre_all, withDensity_apply W (MeasurableSet.iInter fun i => (hK_meas i) .of_discrete),
      ← lintegral_indicator (MeasurableSet.iInter fun i => (hK_meas i) .of_discrete)]
    let F_t : ι → Measure X → ℝ≥0∞ :=
      fun i η => (t i).indicator (fun _ => (1 : ℝ≥0∞)) (k_fun η) * g_w i η
    have hF_t_meas : ∀ i, Measurable (F_t i) := fun i =>
      ((Measurable.of_discrete :
        Measurable ((t i).indicator (fun _ => (1 : ℝ≥0∞)))).comp hk_meas).mul (hg_meas i)
    let F_comp : ι → Measure X → ℝ≥0∞ := fun i ξ => F_t i (ξ.restrict (A i))
    have hF_ind : iIndepFun F_comp P_po := hRes_ind.comp F_t hF_t_meas
    have hF_m : ∀ i, Measurable (F_comp i) := fun i => (hF_t_meas i).comp (hRes_meas i)
    have hprod_ind : ∀ ξ,
        (⋂ i : ι, K i ⁻¹' t i).indicator W ξ = ∏ i : ι, F_comp i ξ := fun ξ => by
      by_cases hmem : ξ ∈ ⋂ i : ι, K i ⁻¹' t i
      · rw [Set.indicator_of_mem hmem]
        exact Finset.prod_congr rfl fun i _ => by
          dsimp [F_comp, F_t, w]
          rw [Set.indicator_of_mem (Set.mem_preimage.mp (Set.mem_iInter.mp hmem i)), one_mul]
      · rw [Set.indicator_of_notMem hmem]
        simp only [Set.mem_iInter, Set.mem_preimage, not_forall] at hmem
        rcases hmem with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [F_comp, F_t, K, Set.indicator_of_notMem hi₀])).symm
    simp_rw [hprod_ind]
    have hprod_lint := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F_comp hF_ind hF_m
    rw [hprod_lint]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hK_meas i) .of_discrete, withDensity_apply W ((hK_meas i) .of_discrete),
      ← lintegral_indicator ((hK_meas i) .of_discrete)]
    have hW_split : ∀ ξ, W ξ =
        g_w i (ξ.restrict (A i)) * ∏ j ∈ Finset.univ.erase i, g_w j (ξ.restrict (A j)) :=
      fun ξ => (Finset.mul_prod_erase Finset.univ
        (fun j => g_w j (ξ.restrict (A j))) (Finset.mem_univ i)).symm
    have hsplit_i : ∀ ξ, (K i ⁻¹' t i).indicator W ξ =
        F_t i (ξ.restrict (A i)) * ∏ j ∈ Finset.univ.erase i, g_w j (ξ.restrict (A j)) :=
      fun ξ => by
        by_cases hi : K i ξ ∈ t i
        · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hi), hW_split ξ]
          dsimp [F_t, K]
          rw [Set.indicator_of_mem hi, one_mul]
        · rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hi)]
          dsimp [F_t, K]
          rw [Set.indicator_of_notMem hi, zero_mul, zero_mul]
    simp_rw [hsplit_i]
    exact (lintegral_factor_mul_prod_erase hRes_ind hRes_meas hg_meas hw_int (hF_t_meas i)).symm
  have hPt_cell_lb : ∀ (i : ι) (k : ℕ), k ≤ 1 →
      P_po {ξ | ξ (A i) = (k : ℝ≥0∞)} ≤ (P_t.map (K i)) {k} := fun i k hk => by
    let T_i : Set (Measure X) := {ξ | ξ (A i) = (k : ℝ≥0∞)}
    have hT_meas : MeasurableSet T_i :=
      (Measure.measurable_coe (hA_meas i)) (measurableSet_singleton _)
    have hsub : T_i ⊆ K i ⁻¹' {k} := fun ξ hξ => by
      change ξ (A i) = (k : ℝ≥0∞) at hξ; simp [hK_eq i ξ, hξ]
    have hw_ge_one : ∀ ξ ∈ T_i, 1 ≤ w i ξ := fun ξ hξ => by
      have hnot : I i ξ = false := by
        by_contra htrue
        have hc := hI_count i ξ (Bool.eq_true_of_not_eq_false htrue)
        change ξ (A i) = (k : ℝ≥0∞) at hξ
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp_all
      rw [hw_eq i ξ]; simp only [ind, hnot, Bool.false_eq_true, ↓reduceIte, neg_zero, Real.exp_zero]
      exact ENNReal.one_le_ofReal.mpr ((one_le_div (hζ_pos i)).mpr (hζ_bounds i).2)
    let g_T : Measure X → ℝ≥0∞ :=
      {η : Measure X | η Set.univ = (k : ℝ≥0∞)}.indicator (g_w i)
    have hgT_meas : Measurable g_T := (hg_meas i).indicator
      ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _))
    have hT_eq : ∀ ξ, T_i.indicator (w i) ξ = g_T (ξ.restrict (A i)) := fun ξ => by
      dsimp [g_T, T_i, w]
      by_cases hξ : ξ (A i) = (k : ℝ≥0∞)
      · rw [Set.indicator_of_mem hξ,
          Set.indicator_of_mem (by simpa [Measure.restrict_apply MeasurableSet.univ] using hξ)]
      · rw [Set.indicator_of_notMem hξ,
          Set.indicator_of_notMem (by simpa [Measure.restrict_apply MeasurableSet.univ] using hξ)]
    have h_ind_factor : P_t T_i = ∫⁻ ξ in T_i, w i ξ ∂P_po := by
      rw [withDensity_apply W hT_meas, ← lintegral_indicator hT_meas]
      have hW_split : ∀ ξ, W ξ =
          g_w i (ξ.restrict (A i)) * ∏ j ∈ Finset.univ.erase i, g_w j (ξ.restrict (A j)) :=
        fun ξ => (Finset.mul_prod_erase Finset.univ
          (fun j => g_w j (ξ.restrict (A j))) (Finset.mem_univ i)).symm
      have hsplit : ∀ ξ, T_i.indicator W ξ =
          g_T (ξ.restrict (A i)) * ∏ j ∈ Finset.univ.erase i, g_w j (ξ.restrict (A j)) :=
        fun ξ => by
          rw [← hT_eq ξ]
          by_cases hξ : ξ ∈ T_i
          · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, hW_split ξ]
          · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, zero_mul]
      simp_rw [hsplit]
      rw [lintegral_factor_mul_prod_erase hRes_ind hRes_meas hg_meas hw_int hgT_meas]
      simp_rw [← hT_eq]; rw [lintegral_indicator hT_meas]
    calc
      P_po T_i = ∫⁻ _ in T_i, 1 ∂P_po := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ ξ in T_i, w i ξ ∂P_po := setLIntegral_mono' hT_meas hw_ge_one
      _ = P_t T_i := h_ind_factor.symm
      _ ≤ P_t (K i ⁻¹' {k}) := measure_mono hsub
      _ = (P_t.map (K i)) {k} := (Measure.map_apply (hK_meas i) .of_discrete).symm
  let ρ : ℝ := min (min (2 * a0) (2 * a1)) (1 / 2)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h0_pt : ∀ i, ρ / 2 ≤ (P_t.map (K i)).real {0} := fun i => by
    have h1 : ρ / 2 ≤ a0 := by
      dsimp [ρ]
      linarith [min_le_left (min (2 * a0) (2 * a1)) (1 / 2), min_le_left (2 * a0) (2 * a1)]
    have h2 : P_po.real {ξ | ξ (A i) = 0} ≤ (P_t.map (K i)).real {0} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (by simpa only [Nat.cast_zero] using hPt_cell_lb i 0 (by omega))
    exact h1.trans ((ha0_lb i).trans h2)
  have h1_pt : ∀ i, ρ / 2 ≤ (P_t.map (K i)).real {1} := fun i => by
    have h1 : ρ / 2 ≤ a1 := by
      dsimp [ρ]
      linarith [min_le_left (min (2 * a0) (2 * a1)) (1 / 2), min_le_right (2 * a0) (2 * a1)]
    have h2 : P_po.real {ξ | ξ (A i) = 1} ≤ (P_t.map (K i)).real {1} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (by simpa only [Nat.cast_one] using hPt_cell_lb i 1 (by omega))
    exact h1.trans ((ha1_lb i).trans h2)
  have hanti_K : P_t.real {ξ | ∑ i : ι, K i ξ = n} ≤
      2 / Real.sqrt (1 + ρ * (Fintype.card ι : ℝ) / 2) +
        4 * (1 - ρ) / (ρ * (Fintype.card ι : ℝ)) := by
    have heq_set : P_t.real {ξ | ∑ i : ι, K i ξ = n} =
        (Measure.pi fun i => P_t.map (K i)).real {x : ι → ℕ | ∑ i : ι, x i = n} := by
      rw [← hPt_pi, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_pi_iff.mpr hK_meas) .of_discrete]
      rfl
    rw [heq_set]
    exact indep_nat_sum_singleton_le_of_zero_one_lb hι
      (fun i => P_t.map (K i)) hρ0 hρ1 h0_pt h1_pt n
  have hae_sum_K : ∀ᵐ ξ ∂P_po, ξ Set.univ = (n : ℝ≥0∞) → ∑ i : ι, K i ξ = n := by
    have hnull_cov : P_X (⋃ i : ι, A i)ᶜ = 0 := ae_iff.mp hA_cov
    have hUc_meas : MeasurableSet (⋃ i : ι, A i)ᶜ := (MeasurableSet.iUnion hA_meas).compl
    have hlaw_Uc := hPRM.hasLaw hUc_meas (by
      rw [smul_apply, hnull_cov, smul_zero]; exact ENNReal.zero_lt_top)
    have hrate0 : (((n : ℝ≥0) : ℝ≥0∞) • P_X) (⋃ i : ι, A i)ᶜ = 0 := by
      rw [smul_apply, hnull_cov, smul_zero]
    have hae_Uc : ∀ᵐ ξ ∂P_po, ξ (⋃ i : ι, A i)ᶜ = 0 := by
      rw [ae_iff]
      have hset_eq : {ω : Measure X | ¬ω (⋃ i : ι, A i)ᶜ = 0} =
          {ω : Measure X | (id ω) (⋃ i : ι, A i)ᶜ ∉ ({0} : Set ℝ≥0∞)} := rfl
      change TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X
        {ω : Measure X | ¬ω (⋃ i : ι, A i)ᶜ = 0} = 0
      rw [hset_eq, hlaw_Uc.measure_eq (measurableSet_singleton (0 : ℝ≥0∞)).compl, hrate0,
        ENNReal.toNNReal_zero,
        show ({x : ℝ≥0∞ | x ∉ ({0} : Set ℝ≥0∞)} : Set ℝ≥0∞) = ({0} : Set ℝ≥0∞)ᶜ from rfl,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton (0 : ℝ≥0∞)).compl,
        TauCeti.Probability.poissonMeasure_zero]
      simp
    have hae_nat : ∀ᵐ ξ ∂P_po, ∀ i : ι, ∃ k : ℕ, ξ (A i) = (k : ℝ≥0∞) :=
      ae_all_iff.mpr fun i =>
        hPRM.ae_exists_eq_natCast (hA_meas i)
          (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P_X _))
    filter_upwards [hae_Uc, hae_nat] with ξ hUc hnat huniv
    have hunion_eq : ξ (⋃ i : ι, A i) = ∑ i : ι, ξ (A i) := by
      rw [measure_iUnion hA_disj hA_meas, tsum_fintype]
    have htot_eq : ξ Set.univ = ξ (⋃ i : ι, A i) + ξ (⋃ i : ι, A i)ᶜ := by
      rw [← measure_union disjoint_compl_right hUc_meas, Set.union_compl_self]
    rw [htot_eq, hUc, add_zero, hunion_eq] at huniv
    have hK_cast : ∀ i : ι, (K i ξ : ℝ≥0∞) = ξ (A i) := fun i => by
      obtain ⟨k, hk⟩ := hnat i; simp [hK_eq i ξ, hk]
    have hcast_sum : ((∑ i : ι, K i ξ : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) := by
      push_cast; simp_rw [hK_cast]; exact huniv
    exact Nat.cast_injective hcast_sum
  have hPt_univ_le : P_t {ξ | ξ Set.univ = (n : ℝ≥0∞)} ≤ P_t {ξ | ∑ i : ι, K i ξ = n} :=
    measure_mono_ae ((withDensity_absolutelyContinuous P_po W) hae_sum_K)
  let E_tail : Set (Measure X) := {ξ | S ξ < s}
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ =>
      Measurable.ite ((hI_meas i) (measurableSet_singleton true)) measurable_const measurable_const
  have hE_tail_meas : MeasurableSet E_tail := measurableSet_lt hS_meas measurable_const
  have huniv_meas : MeasurableSet {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _)
  have hmarkov : P_po (E_tail ∩ {ξ | ξ Set.univ = (n : ℝ≥0∞)}) ≤
      ENNReal.ofReal (Real.exp s * L) * P_t {ξ | ∑ i : ι, K i ξ = n} := by
    calc
      P_po (E_tail ∩ {ξ | ξ Set.univ = (n : ℝ≥0∞)})
          = ∫⁻ _ in E_tail ∩ {ξ | ξ Set.univ = (n : ℝ≥0∞)}, (1 : ℝ≥0∞) ∂P_po := by
            rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ ξ in {ξ | ξ Set.univ = (n : ℝ≥0∞)},
              ENNReal.ofReal (Real.exp s * Real.exp (-S ξ)) ∂P_po := by
            rw [← lintegral_indicator (hE_tail_meas.inter huniv_meas),
              ← lintegral_indicator huniv_meas]
            refine lintegral_mono fun ξ => ?_
            by_cases hmem : ξ ∈ E_tail ∩ {ξ | ξ Set.univ = (n : ℝ≥0∞)}
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.2]
              refine ENNReal.one_le_ofReal.mpr ?_
              rw [← Real.exp_add]
              exact Real.one_le_exp (by linarith [show S ξ < s from hmem.1])
            · rw [Set.indicator_of_notMem hmem]; exact bot_le
      _ = ∫⁻ ξ in {ξ | ξ Set.univ = (n : ℝ≥0∞)},
              ENNReal.ofReal (Real.exp s * L) * W ξ ∂P_po := by
            refine setLIntegral_congr_fun huniv_meas fun ξ _ => ?_
            rw [hW_eq ξ, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hL_pos.ne']
      _ = ENNReal.ofReal (Real.exp s * L) * P_t {ξ | ξ Set.univ = (n : ℝ≥0∞)} := by
            rw [lintegral_const_mul _ hW_meas, withDensity_apply W huniv_meas]
      _ ≤ ENNReal.ofReal (Real.exp s * L) * P_t {ξ | ∑ i : ι, K i ξ = n} := by gcongr
  have hbridge := finitePoissonLaw_pi_eq_cond_univ P_X n hE_tail_meas
  have hpo_ge := poissonMeasure_self_ge hn
  have hpo_pos : 0 < (ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n} :=
    lt_of_lt_of_le (by positivity) hpo_ge
  have hE_samp_eq :
      {X_samp : Fin n → X |
        ((Finset.univ.filter fun i =>
          I i (∑ j : Fin n, Measure.dirac (X_samp j)) = true).card : ℝ) < s} =
      {X_samp : Fin n → X | (∑ j : Fin n, Measure.dirac (X_samp j)) ∈ E_tail} := by
    ext X_samp
    simp only [E_tail, S, ind, Set.mem_ofPred_eq, Finset.card_filter, Nat.cast_sum,
      apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, Nat.cast_zero]
  rw [hE_samp_eq]
  have hreal_markov :
      (ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n} *
        (Measure.pi (fun _ : Fin n => P_X)).real
          {X_samp : Fin n → X | (∑ j : Fin n, Measure.dirac (X_samp j)) ∈ E_tail} ≤
      Real.exp s * L * P_t.real {ξ | ∑ i : ι, K i ξ = n} := by
    have h1 := ENNReal.toReal_mono (by finiteness) hmarkov
    rw [show P_po = TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X from rfl, hbridge,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    simpa only [measureReal_def] using h1
  have hexp_sL : Real.exp s * L ≤
      Real.exp (-((1 - Real.exp (-1)) / 2) * (Fintype.card ι : ℝ) * p_lo) := by
    calc
      Real.exp s * L ≤ Real.exp s *
          Real.exp (-((1 - Real.exp (-1)) * (Fintype.card ι : ℝ) * p_lo)) :=
            mul_le_mul_of_nonneg_left hL_le (Real.exp_pos s).le
      _ = Real.exp (s - (1 - Real.exp (-1)) * (Fintype.card ι : ℝ) * p_lo) := by
            rw [← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ Real.exp (-((1 - Real.exp (-1)) / 2) * (Fintype.card ι : ℝ) * p_lo) :=
            Real.exp_le_exp.mpr (by linarith [hs_le])
  have hJ_ge_1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hι
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le (div_pos hn_pos (by linarith)) h_ratio
  have hsqrt_term1 :
      Real.sqrt n / Real.sqrt (1 + ρ * (Fintype.card ι : ℝ) / 2) ≤ Real.sqrt (2 * r_hi / ρ) := by
    rw [← Real.sqrt_div hn_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have hden_le : ρ * (Fintype.card ι : ℝ) / 2 ≤ 1 + ρ * (Fintype.card ι : ℝ) / 2 := by linarith
    refine (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le).trans ?_
    rw [show (n : ℝ) / (ρ * (Fintype.card ι : ℝ) / 2) =
        2 * ((n : ℝ) / (Fintype.card ι : ℝ)) / ρ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_ratio zero_le_two) hρ0.le
  have hsqrt_term2 : Real.sqrt n / (Fintype.card ι : ℝ) ≤ Real.sqrt r_hi := by
    have hsq : (Real.sqrt n / (Fintype.card ι : ℝ)) ^ 2 ≤ (Real.sqrt r_hi) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hr_hi_pos.le]
      exact (div_le_div_of_nonneg_left hn_pos.le (by linarith) (by nlinarith)).trans h_ratio
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg r_hi)
  have hconst_bound :
      Real.sqrt n * P_t.real {ξ | ∑ i : ι, K i ξ = n} * Real.exp 1 ≤
        depoissonizationConst a0 a1 r_hi := by
    rw [depoissonizationConst_def]; dsimp only
    have h1ρ : 0 ≤ 1 - ρ := by linarith [min_le_right (min (2 * a0) (2 * a1)) (1 / 2)]
    calc
      Real.sqrt n * P_t.real {ξ | ∑ i : ι, K i ξ = n} * Real.exp 1
          ≤ Real.exp 1 * (Real.sqrt n *
              (2 / Real.sqrt (1 + ρ * (Fintype.card ι : ℝ) / 2) +
                4 * (1 - ρ) / (ρ * (Fintype.card ι : ℝ)))) := by
            rw [mul_comm (Real.sqrt n * _)]; gcongr
      _ = Real.exp 1 *
            (2 * (Real.sqrt n / Real.sqrt (1 + ρ * (Fintype.card ι : ℝ) / 2)) +
              4 * (1 - ρ) * (Real.sqrt n / (Fintype.card ι : ℝ)) / ρ) := by congr 1; ring
      _ ≤ Real.exp 1 * (2 * Real.sqrt (2 * r_hi / ρ) + 4 * (1 - ρ) * Real.sqrt r_hi / ρ) := by
            gcongr
  have hdiv_po :
      (Measure.pi (fun _ : Fin n => P_X)).real
        {X_samp : Fin n → X | (∑ j : Fin n, Measure.dirac (X_samp j)) ∈ E_tail} ≤
      (Real.exp s * L) * (Real.sqrt n * P_t.real {ξ | ∑ i : ι, K i ξ = n} * Real.exp 1) := by
    rw [← le_div_iff₀' hpo_pos] at hreal_markov
    refine hreal_markov.trans ?_
    have hinv_po : ((ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n})⁻¹ ≤
        Real.exp 1 * Real.sqrt n := by
      have := inv_anti₀ (by positivity) hpo_ge; rwa [one_div, inv_inv] at this
    calc
      Real.exp s * L * P_t.real {ξ | ∑ i : ι, K i ξ = n} /
          (ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n}
          = (Real.exp s * L * P_t.real {ξ | ∑ i : ι, K i ξ = n}) *
              ((ProbabilityTheory.poissonMeasure (n : ℝ≥0)).real {n})⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.exp s * L * P_t.real {ξ | ∑ i : ι, K i ξ = n}) * (Real.exp 1 * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hinv_po (by positivity)
      _ = (Real.exp s * L) * (Real.sqrt n * P_t.real {ξ | ∑ i : ι, K i ξ = n} * Real.exp 1) := by
            ring
  refine hdiv_po.trans ?_
  calc
    (Real.exp s * L) * (Real.sqrt n * P_t.real {ξ | ∑ i : ι, K i ξ = n} * Real.exp 1)
        ≤ Real.exp (-((1 - Real.exp (-1)) / 2) * (Fintype.card ι : ℝ) * p_lo) *
            depoissonizationConst a0 a1 r_hi :=
          mul_le_mul hexp_sL hconst_bound (by positivity) (by positivity)
    _ = depoissonizationConst a0 a1 r_hi *
          Real.exp (-((1 - Real.exp (-1)) / 2) * (Fintype.card ι : ℝ) * p_lo) := mul_comm _ _

/-- Specialization of `poisson_tilted_depoissonization` to the equal-volume dyadic cell
partition `CellIndex c.d (dyadicScaleExp lam0 n)` under `designPiMeasure θ.p n`, with universal
constant depending only on `(c.pMin, c.pMax, lam0)`. -/
theorem designPiMeasure_cellSet_tilted_depoissonization {c : ModelConstants} (hd : 0 < c.d)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) {lam0 : ℝ} (hlam : 0 < lam0)
    {n : ℕ} (hn : lam0 ≤ n) (hn1 : 1 ≤ n)
    {I : CellIndex c.d (dyadicScaleExp lam0 n) →
      Measure (EuclideanSpace ℝ (Fin c.d)) → Bool}
    (hI_meas : ∀ Q, Measurable (I Q))
    (hI_loc : ∀ Q ξ, I Q ξ = I Q (ξ.restrict (cellSet hd (dyadicScaleExp lam0 n) Q)))
    (hI_count : ∀ Q ξ,
      I Q ξ = true → ξ (cellSet hd (dyadicScaleExp lam0 n) Q) ≠ 0 ∧
        ξ (cellSet hd (dyadicScaleExp lam0 n) Q) ≠ 1)
    {p_lo : ℝ}
    (hp_lb : ∀ Q, p_lo ≤
      (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) (designMeasure θ.p)).real
        {ξ | I Q ξ = true})
    {s : ℝ}
    (hs_le : s ≤ ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo) :
    (designPiMeasure θ.p n).real
      {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
        ((Finset.univ.filter fun Q =>
          I Q (∑ j : Fin n, Measure.dirac (X j)) = true).card : ℝ) < s} ≤
      depoissonizationConst
        (Real.exp (-(2 * lam0 * c.pMax)))
        ((lam0 / 2 * c.pMin) * Real.exp (-(2 * lam0 * c.pMax)))
        (2 * lam0) *
        Real.exp (-((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo) := by
  let r := dyadicScaleExp lam0 n
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have hcard : Fintype.card (CellIndex c.d r) = cellCount lam0 n := by
    rw [card_cellIndex hd r, cellCount_def]
  have hι : 1 ≤ Fintype.card (CellIndex c.d r) := by rw [hcard]; exact cellCount_pos lam0 n
  obtain ⟨hJ_low, hJ_upp⟩ := cellCount_asymp hlam hn
  have hJ_pos : (0 : ℝ) < (cellCount lam0 n : ℝ) := Nat.cast_pos.mpr (cellCount_pos lam0 n)
  have h_ratio : (n : ℝ) / (Fintype.card (CellIndex c.d r) : ℝ) ≤ 2 * lam0 := by
    rw [hcard, div_le_iff₀ hJ_pos]
    have h1 := mul_le_mul_of_nonneg_left hJ_low (by positivity : (0 : ℝ) ≤ 2 * lam0)
    linarith [show 2 * lam0 * ((n : ℝ) / (2 * lam0)) = (n : ℝ) by field_simp [hlam.ne']]
  have hn_low : lam0 / 2 ≤ (n : ℝ) / (2 ^ r : ℝ) := by
    rw [show (2 ^ r : ℝ) = (cellCount lam0 n : ℝ) by rw [cellCount_def]; push_cast; rfl,
      le_div_iff₀ hJ_pos]
    have h1 := mul_le_mul_of_nonneg_left hJ_upp (by positivity : (0 : ℝ) ≤ lam0 / 2)
    linarith [show lam0 / 2 * (2 * (n : ℝ) / lam0) = (n : ℝ) by field_simp [hlam.ne']]
  have hn_upp : (n : ℝ) / (2 ^ r : ℝ) ≤ 2 * lam0 := by
    simpa only [hcard, cellCount_def, Nat.cast_pow, Nat.cast_ofNat] using h_ratio
  have hA_disj : Pairwise (Disjoint on cellSet hd r) := fun _ _ hne =>
    pairwise_disjoint_cellSet hd r (Set.mem_univ _) (Set.mem_univ _) hne
  have hA_cov : ∀ᵐ x ∂(designMeasure θ.p), x ∈ ⋃ Q : CellIndex c.d r, cellSet hd r Q := by
    rw [iUnion_cellSet_eq_unitCube hd r]; exact ae_mem_unitCube_designMeasure θ.p
  let a0 : ℝ := Real.exp (-(2 * lam0 * c.pMax))
  let a1 : ℝ := (lam0 / 2 * c.pMin) * Real.exp (-(2 * lam0 * c.pMax))
  have ha0 : 0 < a0 := Real.exp_pos _
  have ha1 : 0 < a1 := mul_pos (mul_pos (half_pos hlam) c.zero_lt_pMin) (Real.exp_pos _)
  have hμQ_bounds : ∀ Q : CellIndex c.d r,
      lam0 / 2 * c.pMin ≤ (n : ℝ) * (designMeasure θ.p).real (cellSet hd r Q) ∧
        (n : ℝ) * (designMeasure θ.p).real (cellSet hd r Q) ≤ 2 * lam0 * c.pMax := fun Q => by
    obtain ⟨hQ_lo, hQ_hi⟩ := designMeasure_real_cellSet_bounds hθ hd r Q
    refine ⟨?_, ?_⟩
    · calc
        lam0 / 2 * c.pMin ≤ ((n : ℝ) / (2 ^ r : ℝ)) * c.pMin :=
            mul_le_mul_of_nonneg_right hn_low c.zero_lt_pMin.le
        _ = (n : ℝ) * (c.pMin / (2 ^ r : ℝ)) := by ring
        _ ≤ (n : ℝ) * (designMeasure θ.p).real (cellSet hd r Q) :=
            mul_le_mul_of_nonneg_left hQ_lo (Nat.cast_nonneg n)
    · calc
        (n : ℝ) * (designMeasure θ.p).real (cellSet hd r Q)
            ≤ (n : ℝ) * (c.pMax / (2 ^ r : ℝ)) :=
              mul_le_mul_of_nonneg_left hQ_hi (Nat.cast_nonneg n)
        _ = ((n : ℝ) / (2 ^ r : ℝ)) * c.pMax := by ring
        _ ≤ (2 * lam0) * c.pMax :=
            mul_le_mul_of_nonneg_right hn_upp (lt_trans c.zero_lt_pMin c.pMin_lt_pMax).le
  have hrate_eq : ∀ Q : CellIndex c.d r,
      (((n : ℝ≥0) * ((designMeasure θ.p) (cellSet hd r Q)).toNNReal : ℝ≥0) : ℝ) =
        (n : ℝ) * (designMeasure θ.p).real (cellSet hd r Q) := fun Q => by
    rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
  have ha0_lb : ∀ Q : CellIndex c.d r,
      a0 ≤ (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) (designMeasure θ.p)).real
        {ξ | ξ (cellSet hd r Q) = 0} := fun Q => by
    rw [show ({ξ : Measure (EuclideanSpace ℝ (Fin c.d)) | ξ (cellSet hd r Q) = 0} : Set _) =
        {ξ | ξ (cellSet hd r Q) = ((0 : ℕ) : ℝ≥0∞)} from by simp]
    rw [finitePoissonLaw_real_eval_eq (n : ℝ≥0) (designMeasure θ.p)
        (measurableSet_cellSet hd r Q) 0,
      ProbabilityTheory.poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, hrate_eq Q]
    exact Real.exp_le_exp.mpr (neg_le_neg (hμQ_bounds Q).2)
  have ha1_lb : ∀ Q : CellIndex c.d r,
      a1 ≤ (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) (designMeasure θ.p)).real
        {ξ | ξ (cellSet hd r Q) = 1} := fun Q => by
    rw [show ({ξ : Measure (EuclideanSpace ℝ (Fin c.d)) | ξ (cellSet hd r Q) = 1} : Set _) =
        {ξ | ξ (cellSet hd r Q) = ((1 : ℕ) : ℝ≥0∞)} from by simp]
    rw [finitePoissonLaw_real_eval_eq (n : ℝ≥0) (designMeasure θ.p)
        (measurableSet_cellSet hd r Q) 1,
      ProbabilityTheory.poissonMeasure_real_singleton, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, hrate_eq Q, mul_comm (Real.exp _)]
    exact mul_le_mul (hμQ_bounds Q).1 (Real.exp_le_exp.mpr (neg_le_neg (hμQ_bounds Q).2))
      (Real.exp_pos _).le (by linarith [(hμQ_bounds Q).1, mul_pos (half_pos hlam) c.zero_lt_pMin])
  have hdepo := poisson_tilted_depoissonization hn1 hι h_ratio (measurableSet_cellSet hd r)
    hA_disj hA_cov hI_meas hI_loc hI_count ha0 ha1 ha0_lb ha1_lb hp_lb
    (by simpa only [hcard] using hs_le)
  simpa only [designPiMeasure_def, hcard] using hdepo

end Papers.arxiv_2609_08783
