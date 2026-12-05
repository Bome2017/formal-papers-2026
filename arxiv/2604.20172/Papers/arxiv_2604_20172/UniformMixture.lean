module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.BettingSetup

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Mixture Regret, Lower Bound, and Pathwise SLLN

Formalizes Section 3 and
Appendix A of
`arXiv:2604.20172v3`: log-wealth lower bound on `[-1, 1]`, unconditional `ln (1 + n) + 1` regret
and `1/2 ln V_n - ln (√(2π) max {m₀, 1 - m₀})` lower bound for `uniformMixtureWealth` (`eq:mixV`),
pathwise SLLN on `ℰ₀`, test-martingale/supermartingale properties, and `P(ℰ₀) = 1`.

## Main results

* Appendix A Lemma `\label{lem:lbwealthstar}`: `lowerBoundOptimalLogWealth`,
  `lowerBound_le_sSup_log_singleBetWealth_Icc`, `sSup_log_singleBetWealth_Icc_le_log_optimalWealth`.
* Section 3 `\label{eq:mixV}` and `\label{th:ville_gaussianmixture}`:
  `uniformMixtureWealth_zero`, `uniformMixtureWealth_ge`, `uniformMixture_regret_le_log_add_one`,
  `uniformMixture_regret_le`, `tendsto_abs_partialDrift_div_nat_of_limsupBounded`,
  `not_limsupBoundedEvent_of_not_tendsto_abs_partialDrift_div_nat`,
  `limsup_ennreal_uniformMixture_eq_top_of_not_tendsto`, `isTestMartingale_uniformMixtureWealth`,
  `ae_limsupBoundedEvent_and_slln_of_supermartingale_uniformMixture`.
* Section 3 Lemma 3.2:
  `singleBetWealth_le_optimalWealth_mul_exp`,
  `uniformMixtureWealth_le_sqrt_div_sqrt_intrinsicVariance_mul_optimalWealth`,
  `uniformMixture_regret_ge_half_log_intrinsicVariance_sub`,
  `uniformMixture_regret_bounds_of_intrinsicVariance_pos`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

/-! ### Appendix A Lemma `lem:lbwealthstar`: log-wealth lower bound -/

section LowerBoundOptimalLogWealth

private lemma neg_one_div_lt_neg_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) : -(1 / m₀) < -1 := by
  linarith [one_lt_one_div hm0 hm1]

private lemma one_lt_one_div_one_sub {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    1 < 1 / (1 - m₀) := one_lt_one_div (sub_pos.mpr hm1) (by linarith)

/-- The open interval `(-1, 1)` lies inside `I^\circ_{m₀}` for `m₀ ∈ (0, 1)`. -/
theorem Ioo_neg_one_one_subset_betIntervalInterior {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    Set.Ioo (-1 : ℝ) 1 ⊆ betIntervalInterior m₀ := fun _ h ↦
  ⟨(neg_one_div_lt_neg_one hm0 hm1).trans h.1, h.2.trans (one_lt_one_div_one_sub hm0 hm1)⟩

/-- The closed interval `[-1, 1]` lies inside `I^\circ_{m₀}` for `m₀ ∈ (0, 1)`. -/
theorem Icc_neg_one_one_subset_betIntervalInterior {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    Set.Icc (-1 : ℝ) 1 ⊆ betIntervalInterior m₀ := fun _ h ↦
  ⟨(neg_one_div_lt_neg_one hm0 hm1).trans_le h.1, h.2.trans_lt (one_lt_one_div_one_sub hm0 hm1)⟩

/-- The closed interval `[-1, 1]` lies inside `I_{m₀}` for `m₀ ∈ (0, 1)`. -/
theorem Icc_neg_one_one_subset_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    Set.Icc (-1 : ℝ) 1 ⊆ betInterval m₀ :=
  (Icc_neg_one_one_subset_betIntervalInterior hm0 hm1).trans
    (betIntervalInterior_subset_betInterval m₀)

/-- Every fixed-fraction wealth `W_n(λ)` with `λ ∈ [-1, 1]` is strictly positive when `m₀ ∈ (0, 1)`
and observations lie in `[0, 1]`. -/
theorem singleBetWealth_pos_of_mem_Icc_neg_one_one {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) : 0 < singleBetWealth X m₀ lam n :=
  singleBetWealth_pos_of_interior hm0 hm1 hX
    (Icc_neg_one_one_subset_betIntervalInterior hm0 hm1 hlam)

/-- Quadratic log-wealth lower bound for `|λ| < 1`:
`ln W_n(λ) ≥ -λ S_n + V_n (ln (1 - |λ|) + |λ|)`. -/
theorem log_singleBetWealth_ge_linear_add_sq {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) (hlam : |lam| < 1) :
    -lam * partialDrift X m₀ n +
        intrinsicVariance X m₀ n * (Real.log (1 - |lam|) + |lam|) ≤
      Real.log (singleBetWealth X m₀ lam n) := by
  have hmem := Ioo_neg_one_one_subset_betIntervalInterior hm0 hm1 (abs_lt.mp hlam)
  rw [log_singleBetWealth_eq_sum fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 hmem (hX i hi),
    partialDrift_def, intrinsicVariance_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hxi := hX i (Finset.mem_range.mp hi)
  have hx : |X i - m₀| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1, hm1], by linarith [hxi.2, hm0]⟩
  linarith [log_one_sub_ge_linear_add_sq hlam hx]

private lemma bddAbove_log_singleBetWealth_Icc {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Icc (-1 : ℝ) 1) :=
  ⟨Real.log (optimalWealth X m₀ n), by
    rintro _ ⟨lam, hlam, rfl⟩
    exact Real.log_le_log (singleBetWealth_pos_of_mem_Icc_neg_one_one hm0 hm1 hX hlam)
      (singleBetWealth_le_optimalWealth (Icc_neg_one_one_subset_betInterval hm0 hm1 hlam))⟩

/-- Monotonicity of the restricted log-wealth supremum from `(-1, 1)` to `[-1, 1]`. -/
theorem sSup_log_singleBetWealth_Ioo_le_sSup_Icc {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Ioo (-1 : ℝ) 1) ≤
      sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Icc (-1 : ℝ) 1) :=
  csSup_le_csSup (bddAbove_log_singleBetWealth_Icc hm0 hm1 hX)
    ⟨Real.log (singleBetWealth X m₀ 0 n), 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    (Set.image_mono Set.Ioo_subset_Icc_self)

/-- The supremum of log-wealth over `[-1, 1]` is bounded above by `ln W^*_n`. -/
theorem sSup_log_singleBetWealth_Icc_le_log_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Icc (-1 : ℝ) 1) ≤
      Real.log (optimalWealth X m₀ n) := by
  refine csSup_le ⟨Real.log (singleBetWealth X m₀ 0 n), 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact Real.log_le_log (singleBetWealth_pos_of_mem_Icc_neg_one_one hm0 hm1 hX hlam)
    (singleBetWealth_le_optimalWealth (Icc_neg_one_one_subset_betInterval hm0 hm1 hlam))

/-- The supremum of log-wealth over `(-1, 1)` is bounded above by `ln W^*_n`. -/
theorem sSup_log_singleBetWealth_Ioo_le_log_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Ioo (-1 : ℝ) 1) ≤
      Real.log (optimalWealth X m₀ n) :=
  (sSup_log_singleBetWealth_Ioo_le_sSup_Icc hm0 hm1 hX).trans
    (sSup_log_singleBetWealth_Icc_le_log_optimalWealth hm0 hm1 hX)

/-- Lower bound on `sup_{λ ∈ (-1, 1)} ln W_n(λ)` in terms of `S_n` and `V_n`. -/
theorem lowerBound_le_sSup_log_singleBetWealth_Ioo {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (partialDrift X m₀ n) ^ 2 /
        (4 / 3 * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n) ≤
      sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Ioo (-1 : ℝ) 1) := by
  set S := partialDrift X m₀ n; set V := intrinsicVariance X m₀ n
  have hbdd :
      BddAbove ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Ioo (-1 : ℝ) 1) :=
    (bddAbove_log_singleBetWealth_Icc hm0 hm1 hX).mono (Set.image_mono Set.Ioo_subset_Icc_self)
  by_cases hV : V = 0
  · have hS : S = 0 := partialDrift_eq_zero_of_intrinsicVariance_eq_zero hV
    have hsup0 : (0 : ℝ) ≤
        sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Ioo (-1 : ℝ) 1) := by
      simpa using le_csSup hbdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    simpa [S, V, hS, hV] using hsup0
  · have hVpos : 0 < V := lt_of_le_of_ne (intrinsicVariance_nonneg X m₀ n) (Ne.symm hV)
    have hden_pos : 0 < V + |S| := add_pos_of_pos_of_nonneg hVpos (abs_nonneg S)
    let lam : ℝ := -S / (V + |S|)
    have habs_lam : |lam| = |S| / (V + |S|) := by
      rw [show lam = -S / (V + |S|) from rfl, abs_div, abs_neg, abs_of_pos hden_pos]
    have hlam_lt : |lam| < 1 := by rw [habs_lam, div_lt_one hden_pos]; linarith
    have h1_sub : 1 - |lam| = (1 + |S| / V)⁻¹ := by
      rw [habs_lam]; field_simp [hVpos.ne', hden_pos.ne']; ring
    have hlin : -lam * S + V * |lam| = |S| := by
      have hS2 : S * S = |S| * |S| := by simpa only [sq] using (sq_abs S).symm
      calc -lam * S + V * |lam| = (S * S + V * |S|) / (V + |S|) := by
            rw [habs_lam]; dsimp only [lam]; ring
        _ = |S| := by rw [hS2]; field_simp [hden_pos.ne']; ring
    have hd1 : 0 < 4 / 3 * |S| + 2 * V := by positivity
    have hd2 : 0 < 6 + 4 * (|S| / V) := by positivity
    have halg : S ^ 2 / (4 / 3 * |S| + 2 * V) =
        |S| - V * ((|S| / V) * (6 + |S| / V) / (6 + 4 * (|S| / V))) := by
      rw [← sq_abs S]; field_simp [hVpos.ne', hd1.ne', hd2.ne']; ring
    have hlower :
        S ^ 2 / (4 / 3 * |S| + 2 * V) ≤ -lam * S + V * (Real.log (1 - |lam|) + |lam|) := by
      rw [show -lam * S + V * (Real.log (1 - |lam|) + |lam|) = |S| - V * Real.log (1 + |S| / V)
        by rw [h1_sub, Real.log_inv]; linarith, halg]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (log_one_add_le_rational (div_nonneg (abs_nonneg S) hVpos.le)) hVpos.le) _
    exact (hlower.trans (log_singleBetWealth_ge_linear_add_sq hm0 hm1 hX hlam_lt)).trans
      (le_csSup hbdd ⟨lam, abs_lt.mp hlam_lt, rfl⟩)

/-- Lower bound on `sup_{λ ∈ [-1, 1]} ln W_n(λ)` in terms of `S_n` and `V_n`. -/
theorem lowerBound_le_sSup_log_singleBetWealth_Icc {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (partialDrift X m₀ n) ^ 2 /
        (4 / 3 * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n) ≤
      sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n)) '' Set.Icc (-1 : ℝ) 1) :=
  (lowerBound_le_sSup_log_singleBetWealth_Ioo hm0 hm1 hX).trans
    (sSup_log_singleBetWealth_Ioo_le_sSup_Icc hm0 hm1 hX)

/-- Unconditional lower bound on the hindsight-optimal log-wealth `ln W^*_n`:
`S_n^2 / (4 / 3 * |S_n| + 2 * V_n) ≤ ln W^*_n`. -/
theorem lowerBoundOptimalLogWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (partialDrift X m₀ n) ^ 2 /
        (4 / 3 * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n) ≤
      Real.log (optimalWealth X m₀ n) :=
  (lowerBound_le_sSup_log_singleBetWealth_Icc hm0 hm1 hX).trans
    (sSup_log_singleBetWealth_Icc_le_log_optimalWealth hm0 hm1 hX)

end LowerBoundOptimalLogWealth

/-! ### Section 3 `eq:mixV` and `eq:regretbound`: unconditional uniform mixture regret -/

section UniformMixtureRegret

private lemma neg_one_div_lt_one_div_one_sub {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    -(1 / m₀) < 1 / (1 - m₀) := by linarith [one_div_pos.mpr hm0, one_div_pos.mpr (sub_pos.mpr hm1)]

private lemma one_div_one_sub_sub_neg_one_div {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    1 / (1 - m₀) - -(1 / m₀) = 1 / (m₀ * (1 - m₀)) := by
  field_simp [hm0.ne', (sub_pos.mpr hm1).ne']; ring

private lemma uniformPriorDensity_pos {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    0 < uniformPriorDensity m₀ := mul_pos hm0 (sub_pos.mpr hm1)

/-- Whenever `V_n = 0`, every `X_i = m₀` (`i < n`), so `W^*_n = 1`, `W_n^{(1)} = 1`,
and `R_n^{(1)} = 0` (`Bounded_CR_content_revised.tex:111`). -/
theorem uniformMixture_regret_eq_zero_of_intrinsicVariance_eq_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hV : intrinsicVariance X m₀ n = 0) :
    regret (uniformMixtureWealth X m₀) X m₀ n = 0 := by
  have hXeq : ∀ i ∈ Finset.range n, X i = m₀ := fun i hi ↦ by
    have hle : (X i - m₀) ^ 2 ≤ intrinsicVariance X m₀ n := by
      rw [intrinsicVariance_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (X j - m₀)) hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hV) (sq_nonneg _)))
  have hsingle : ∀ lam, singleBetWealth X m₀ lam n = 1 := fun lam ↦ by
    rw [singleBetWealth_def]
    exact Finset.prod_eq_one fun i hi ↦ by rw [hXeq i hi]; simp
  have hopt : optimalWealth X m₀ n = 1 := by
    refine le_antisymm ?_ (one_le_optimalWealth hm0 hm1 n)
    rw [optimalWealth_def]
    refine csSup_le ((nonempty_betInterval hm0 hm1).image _) ?_
    rintro _ ⟨lam, _, rfl⟩
    exact (hsingle lam).le
  have hleb : lebesgueMixtureWealth X m₀ n = 1 / (m₀ * (1 - m₀)) := by
    rw [lebesgueMixtureWealth_def, mixtureWealth_def, betInterval_def]
    have hc : Set.EqOn (fun lam ↦ singleBetWealth X m₀ lam n * 1) (fun _ ↦ (1 : ℝ))
        (Set.Icc (-(1 / m₀)) (1 / (1 - m₀))) := fun lam _ ↦ by
      dsimp only; rw [hsingle lam, mul_one]
    rw [setIntegral_congr_fun measurableSet_Icc hc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_one_div_lt_one_div_one_sub hm0 hm1).le)]
    exact one_div_one_sub_sub_neg_one_div hm0 hm1
  have hunif : uniformMixtureWealth X m₀ n = 1 := by
    rw [uniformMixtureWealth_eq_density_mul_lebesgue, hleb, uniformPriorDensity_def]
    field_simp [hm0.ne', (sub_pos.mpr hm1).ne']
  rw [regret_def, hopt, hunif, Real.log_one, sub_self]

/-- `ln W^*_n` equals `∑_{i < n} ln (1 - λ^*_n (X_i - m₀))`. -/
theorem log_optimalWealth_eq_sum {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (optimalWealth X m₀ n) =
      ∑ i ∈ Finset.range n, Real.log (1 - optimalBet X m₀ n * (X i - m₀)) := by
  rw [← singleBetWealth_optimalBet_eq hm0 hm1 n]
  exact log_singleBetWealth_eq_sum fun i hi ↦ one_sub_optimalBet_mul_pos hm0 hm1 hX hi

/-- Initial unnormalized Lebesgue mixture integral equals `1 / (m₀ (1 - m₀))`. -/
@[simp]
theorem lebesgueMixtureWealth_zero (X : ℕ → ℝ) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    lebesgueMixtureWealth X m₀ 0 = 1 / (m₀ * (1 - m₀)) := by
  rw [lebesgueMixtureWealth_def, mixtureWealth_def, betInterval_def]
  have hc : Set.EqOn (fun lam ↦ singleBetWealth X m₀ lam 0 * 1) (fun _ ↦ (1 : ℝ))
      (Set.Icc (-(1 / m₀)) (1 / (1 - m₀))) := fun _ _ ↦ by simp
  rw [setIntegral_congr_fun measurableSet_Icc hc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_one_div_lt_one_div_one_sub hm0 hm1).le)]
  exact one_div_one_sub_sub_neg_one_div hm0 hm1

/-- Initial normalized uniform mixture wealth equals `1`. -/
@[simp]
theorem uniformMixtureWealth_zero (X : ℕ → ℝ) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    uniformMixtureWealth X m₀ 0 = 1 := by
  rw [uniformMixtureWealth_eq_density_mul_lebesgue, lebesgueMixtureWealth_zero X hm0 hm1,
    uniformPriorDensity_def]
  field_simp [hm0.ne', (sub_pos.mpr hm1).ne']

/-- Convex combination lower bound on the fixed-fraction wealth polynomial:
for `a, q ∈ I_{m₀}` and `t ∈ [0, 1]`, `t^n W_n(q) ≤ W_n((1 - t) a + t q)`. -/
theorem singleBetWealth_convexComb_ge {X : ℕ → ℝ} {m₀ a q t : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ betInterval m₀) (hq : q ∈ betInterval m₀) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ^ n * singleBetWealth X m₀ q n ≤ singleBetWealth X m₀ ((1 - t) * a + t * q) n := by
  have hprod : t ^ n * singleBetWealth X m₀ q n =
      ∏ i ∈ Finset.range n, (t * (1 - q * (X i - m₀))) := by
    rw [singleBetWealth_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, singleBetWealth_def]
  refine Finset.prod_le_prod₀
    (fun i hi ↦ mul_nonneg ht.1 (one_sub_mul_nonneg hm0 hm1 hq (hX i (Finset.mem_range.mp hi))))
    fun i hi ↦ ?_
  rw [show 1 - ((1 - t) * a + t * q) * (X i - m₀) =
    (1 - t) * (1 - a * (X i - m₀)) + t * (1 - q * (X i - m₀)) by ring]
  linarith [mul_nonneg (sub_nonneg.mpr ht.2)
    (one_sub_mul_nonneg hm0 hm1 ha (hX i (Finset.mem_range.mp hi)))]

private lemma intervalIntegral_singleBetWealth_ge_of_le {X : ℕ → ℝ} {m₀ p q : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ betInterval m₀) (hq : q ∈ betInterval m₀) (hpq : p ≤ q) :
    ((q - p) / (1 + (n : ℝ)) * singleBetWealth X m₀ q n ≤
        ∫ lam in p..q, singleBetWealth X m₀ lam n) ∧
      ((q - p) / (1 + (n : ℝ)) * singleBetWealth X m₀ p n ≤
        ∫ lam in p..q, singleBetWealth X m₀ lam n) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · have hpos : 0 < q - p := sub_pos.mpr hlt
    let g : ℝ → ℝ := fun lam ↦ singleBetWealth X m₀ lam n
    have hg : Continuous g := continuous_singleBetWealth X m₀ n
    have hstep : ∀ a ∈ betInterval m₀, ∀ c ∈ betInterval m₀, a ≠ c →
        1 / (1 + (n : ℝ)) * g c ≤ (c - a)⁻¹ * ∫ lam in a..c, g lam := fun a ha c hc hac ↦ by
      have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ n * g c) volume 0 1 :=
        ((continuous_pow n).mul continuous_const).intervalIntegrable 0 1
      have hcomp : IntervalIntegrable (fun t : ℝ ↦ g (a + (c - a) * t)) volume 0 1 :=
        (hg.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      have hmono : ∫ t in (0 : ℝ)..1, t ^ n * g c ≤ ∫ t in (0 : ℝ)..1, g (a + (c - a) * t) :=
        intervalIntegral.integral_mono_on zero_le_one hpow hcomp fun t ht ↦ by
          simpa only [g, show a + (c - a) * t = (1 - t) * a + t * c by ring] using
            singleBetWealth_convexComb_ge hm0 hm1 hX ha hc ht
      have hlhs : ∫ t in (0 : ℝ)..1, t ^ n * g c = 1 / (1 + (n : ℝ)) * g c := by
        rw [intervalIntegral.integral_mul_const, integral_pow]; simp [add_comm]
      have hsub : ∫ t in (0 : ℝ)..1, g (a + (c - a) * t) = (c - a)⁻¹ * ∫ lam in a..c, g lam := by
        simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using
          intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g
            (sub_ne_zero.mpr hac.symm) a
      linarith
    have hfin : ∀ c, 1 / (1 + (n : ℝ)) * g c ≤ (q - p)⁻¹ * ∫ lam in p..q, g lam →
        (q - p) / (1 + (n : ℝ)) * g c ≤ ∫ lam in p..q, g lam := fun c hc ↦ by
      have hmul := mul_le_mul_of_nonneg_left hc hpos.le
      rw [mul_inv_cancel_left₀ hpos.ne'] at hmul
      linarith [show (q - p) * (1 / (1 + (n : ℝ)) * g c) = (q - p) / (1 + (n : ℝ)) * g c by ring]
    have hsymm : (p - q)⁻¹ * ∫ lam in q..p, g lam = (q - p)⁻¹ * ∫ lam in p..q, g lam := by
      rw [intervalIntegral.integral_symm p q, show p - q = -(q - p) by ring, inv_neg, neg_mul_neg]
    exact ⟨hfin q (hstep p hp q hq hlt.ne), hfin p (hsymm ▸ hstep q hq p hp hlt.ne')⟩

/-- Sharp linear-interval lower bound on the unnormalized Lebesgue mixture:
`(1 / (m₀ (1 - m₀))) * W^*_n / (1 + n) ≤ ∫_{I_{m₀}} W_n(λ) dλ`. -/
theorem lebesgueMixtureWealth_ge {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    1 / (m₀ * (1 - m₀)) * optimalWealth X m₀ n / (1 + (n : ℝ)) ≤
      lebesgueMixtureWealth X m₀ n := by
  let a : ℝ := -(1 / m₀); let b : ℝ := 1 / (1 - m₀); let q : ℝ := optimalBet X m₀ n
  let g : ℝ → ℝ := fun lam ↦ singleBetWealth X m₀ lam n
  have ha_mem : a ∈ betInterval m₀ := ⟨le_rfl, (neg_one_div_lt_one_div_one_sub hm0 hm1).le⟩
  have hb_mem : b ∈ betInterval m₀ := ⟨(neg_one_div_lt_one_div_one_sub hm0 hm1).le, le_rfl⟩
  have hq_mem := optimalBet_mem (X := X) hm0 hm1 n
  have haq : a ≤ q := (mem_betInterval_iff.mp hq_mem).1
  have hqb : q ≤ b := (mem_betInterval_iff.mp hq_mem).2
  have hleb_eq : lebesgueMixtureWealth X m₀ n = ∫ lam in a..b, g lam := by
    rw [lebesgueMixtureWealth_def, mixtureWealth_def, betInterval_def]; simp_rw [mul_one]
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (haq.trans hqb)]
  have hg := continuous_singleBetWealth X m₀ n
  have hsplit : ∫ lam in a..b, g lam = (∫ lam in a..q, g lam) + ∫ lam in q..b, g lam :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a q) (hg.intervalIntegrable q b)).symm
  have hadd := add_le_add
    (intervalIntegral_singleBetWealth_ge_of_le hm0 hm1 hX ha_mem hq_mem haq).1
    (intervalIntegral_singleBetWealth_ge_of_le hm0 hm1 hX hq_mem hb_mem hqb).2
  have hcomb : (q - a) / (1 + (n : ℝ)) * g q + (b - q) / (1 + (n : ℝ)) * g q =
      (b - a) / (1 + (n : ℝ)) * g q := by ring
  rw [hcomb, one_div_one_sub_sub_neg_one_div hm0 hm1, show g q = optimalWealth X m₀ n from
    singleBetWealth_optimalBet_eq hm0 hm1 n, ← hsplit, ← hleb_eq] at hadd
  linarith [show 1 / (m₀ * (1 - m₀)) * optimalWealth X m₀ n / (1 + (n : ℝ)) =
    1 / (m₀ * (1 - m₀)) / (1 + (n : ℝ)) * optimalWealth X m₀ n by ring]

/-- Lower bound on the unit-initialized uniform mixture wealth:
`W^*_n / (1 + n) ≤ W_n^{(1)}`. -/
theorem uniformMixtureWealth_ge {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    optimalWealth X m₀ n / (1 + (n : ℝ)) ≤ uniformMixtureWealth X m₀ n := by
  rw [uniformMixtureWealth_eq_density_mul_lebesgue]
  have hmul := mul_le_mul_of_nonneg_left (lebesgueMixtureWealth_ge hm0 hm1 hX)
    (uniformPriorDensity_pos hm0 hm1).le
  have hsimp : uniformPriorDensity m₀ *
      (1 / (m₀ * (1 - m₀)) * optimalWealth X m₀ n / (1 + (n : ℝ))) =
      optimalWealth X m₀ n / (1 + (n : ℝ)) := by
    rw [uniformPriorDensity_def]; field_simp [hm0.ne', (sub_pos.mpr hm1).ne']
  linarith

/-- Strict positivity of the unnormalized Lebesgue mixture integral. -/
theorem lebesgueMixtureWealth_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 < lebesgueMixtureWealth X m₀ n :=
  (div_pos (mul_pos (one_div_pos.mpr (uniformPriorDensity_pos hm0 hm1))
    (optimalWealth_pos hm0 hm1 n)) (by positivity)).trans_le (lebesgueMixtureWealth_ge hm0 hm1 hX)

/-- Strict positivity of the unit-initialized uniform mixture wealth. -/
theorem uniformMixtureWealth_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    0 < uniformMixtureWealth X m₀ n :=
  (div_pos (optimalWealth_pos hm0 hm1 n) (by positivity)).trans_le
    (uniformMixtureWealth_ge hm0 hm1 hX)

/-- Sharp pathwise regret bound for `uniformMixtureWealth`:
`R_n^{(1)} ≤ ln (1 + n)` for all `n ≥ 0`. -/
theorem uniformMixture_regret_le_log_add_one {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (uniformMixtureWealth X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) := by
  rw [regret_def]
  have hopt := optimalWealth_pos (X := X) hm0 hm1 n; have hden : (0 : ℝ) < 1 + n := by positivity
  have hle := Real.log_le_log (div_pos hopt hden) (uniformMixtureWealth_ge hm0 hm1 hX)
  rw [Real.log_div hopt.ne' hden.ne'] at hle; linarith

/-- Unconditional pathwise regret bound for `uniformMixtureWealth`:
`R_n^{(1)} ≤ ln (1 + n) + 1` for all `n ≥ 0`. -/
theorem uniformMixture_regret_le {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (uniformMixtureWealth X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) + 1 :=
  (uniformMixture_regret_le_log_add_one hm0 hm1 hX).trans (le_add_of_nonneg_right zero_le_one)

/-- Sharp pathwise regret bound for the unnormalized Lebesgue mixture `lebesgueMixtureWealth`:
`R_n ≤ ln (1 + n) - ln (1 / (m₀ (1 - m₀)))`. -/
theorem lebesgueMixture_regret_le_log_add_one_sub {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (lebesgueMixtureWealth X m₀) X m₀ n ≤
      Real.log (1 + (n : ℝ)) - Real.log (1 / (m₀ * (1 - m₀))) := by
  rw [regret_def]
  have hopt := optimalWealth_pos (X := X) hm0 hm1 n; have hden : (0 : ℝ) < 1 + n := by positivity
  have hlen : (0 : ℝ) < 1 / (m₀ * (1 - m₀)) := one_div_pos.mpr (uniformPriorDensity_pos hm0 hm1)
  have hle :=
    Real.log_le_log (div_pos (mul_pos hlen hopt) hden) (lebesgueMixtureWealth_ge hm0 hm1 hX)
  rw [Real.log_div (mul_pos hlen hopt).ne' hden.ne', Real.log_mul hlen.ne' hopt.ne'] at hle
  linarith

/-- Unconditional pathwise regret bound for the unnormalized Lebesgue mixture:
`R_n ≤ ln (1 + n) + 1` for all `n ≥ 0`. -/
theorem lebesgueMixture_regret_le {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    regret (lebesgueMixtureWealth X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) + 1 := by
  have hq : m₀ * (1 - m₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (m₀ - 1 / 2)]
  have hlog_pos : 0 < Real.log (1 / (m₀ * (1 - m₀))) :=
    Real.log_pos (one_lt_one_div (uniformPriorDensity_pos hm0 hm1) (hq.trans_lt (by norm_num)))
  linarith [lebesgueMixture_regret_le_log_add_one_sub hm0 hm1 hX]

end UniformMixtureRegret

/-! ### Section 3 `th:ville_gaussianmixture`: pathwise SLLN on `ℰ₀` -/

section PathwiseSLLN

/-- On `ℕ`, `limsupBoundedEvent W` holds iff `W` is globally bounded above. -/
theorem limsupBoundedEvent_iff_exists_forall_le {W : ℕ → ℝ} :
    limsupBoundedEvent W ↔ ∃ C : ℝ, ∀ n : ℕ, W n ≤ C := by
  simp only [limsupBoundedEvent_def, Filter.IsBoundedUnder, Filter.IsBounded, Filter.eventually_map,
    Filter.eventually_atTop]
  refine ⟨fun ⟨C, N, hN⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨C, 0, fun n _ ↦ hC n⟩⟩
  classical
  let M : ℝ := (insert 0 ((Finset.range N).image W)).max' (Finset.insert_nonempty _ _)
  exact ⟨max C M, fun n ↦ (lt_or_ge n N).elim (fun h ↦ (Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)))).trans
    (le_max_right _ _)) (fun h ↦ (hN n h).trans (le_max_left _ _))⟩

/-- Negation of `limsupBoundedEvent W`: `W` is unbounded above along `atTop`. -/
theorem not_limsupBoundedEvent_iff_unbounded {W : ℕ → ℝ} :
    ¬ limsupBoundedEvent W ↔ ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, C < W n := by
  simp only [limsupBoundedEvent_def, Filter.IsBoundedUnder, Filter.IsBounded, Filter.eventually_map,
    not_exists, not_eventually, Filter.frequently_atTop, not_le]

/-- Equivalence between `¬ limsupBoundedEvent W` and `limsup_{n → ∞} ENNReal.ofReal (W n) = ⊤`. -/
theorem not_limsupBoundedEvent_iff_limsup_ennreal_eq_top {W : ℕ → ℝ} :
    ¬ limsupBoundedEvent W ↔ Filter.limsup (fun n ↦ ENNReal.ofReal (W n)) Filter.atTop = ⊤ := by
  rw [not_limsupBoundedEvent_iff_unbounded, Filter.limsup_eq_iInf_iSup_of_nat]
  constructor
  · intro hunb
    rw [iInf_eq_top]; intro N; rw [iSup_eq_top]; intro b hb
    obtain ⟨n, hn, hgt⟩ := hunb b.toReal N
    have hlt : b < ENNReal.ofReal (W n) := (ENNReal.ofReal_toReal hb.ne).symm ▸
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hgt)).mpr hgt
    exact ⟨n, lt_of_lt_of_le hlt (le_iSup (fun (_ : N ≤ n) ↦ ENNReal.ofReal (W n)) hn)⟩
  · intro htop C N
    have hle : ENNReal.ofReal (max C 0 + 1) ≤ ⨆ i ≥ N, ENNReal.ofReal (W i) := by
      have h := iInf_le (fun m ↦ ⨆ i ≥ m, ENNReal.ofReal (W i)) N
      rw [htop] at h; exact le_top.trans h
    have hlt : ENNReal.ofReal (max C 0) < ⨆ i ≥ N, ENNReal.ofReal (W i) :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hle
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt; obtain ⟨hnN, hWn⟩ := lt_iSup_iff.mp hn
    have hWpos : 0 < W n := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hWn)
    exact ⟨n, hnN, (le_max_left C 0).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hWpos).mp hWn)⟩

/-- Shifting the index by `1` preserves `limsupBoundedEvent`. -/
theorem limsupBoundedEvent_shift (W : ℕ → ℝ) :
    limsupBoundedEvent (fun k ↦ W (k + 1)) ↔ limsupBoundedEvent W := by
  simp only [limsupBoundedEvent_def, Filter.IsBoundedUnder, Filter.IsBounded, Filter.eventually_map,
    Filter.eventually_atTop]
  exact ⟨fun ⟨C, N, hN⟩ ↦ ⟨C, N + 1, fun n hn ↦ by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN (n - 1) (by omega)⟩,
    fun ⟨C, N, hN⟩ ↦ ⟨C, N, fun k hk ↦ hN (k + 1) (hk.trans (Nat.le_succ k))⟩⟩

/-- `limsupBoundedEvent` coincides for `uniformMixtureWealth` and `lebesgueMixtureWealth`. -/
theorem limsupBoundedEvent_uniformMixture_iff_lebesgue {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    limsupBoundedEvent (uniformMixtureWealth X m₀) ↔
      limsupBoundedEvent (lebesgueMixtureWealth X m₀) := by
  have hd := uniformPriorDensity_pos hm0 hm1
  simp only [limsupBoundedEvent_def, Filter.IsBoundedUnder, Filter.IsBounded, Filter.eventually_map,
    Filter.eventually_atTop, uniformMixtureWealth_eq_density_mul_lebesgue]
  exact ⟨fun ⟨C, N, hN⟩ ↦ ⟨C / uniformPriorDensity m₀, N, fun n hn ↦
    (le_div_iff₀' hd).mpr (hN n hn)⟩, fun ⟨C, N, hN⟩ ↦ ⟨uniformPriorDensity m₀ * C, N,
    fun n hn ↦ mul_le_mul_of_nonneg_left (hN n hn) hd.le⟩⟩

private lemma tendsto_log_add_one_add_const_div_nat (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (1 + (n : ℝ)) + C) / (n : ℝ)) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ)) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (Filter.tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)).congr fun n ↦ by
      simp only [Function.comp_apply, pow_one, one_mul]; ring
  simpa only [add_div, add_zero] using h1.add (tendsto_const_div_atTop_nhds_zero_nat C)

/-- Pathwise limit `(f(a_n) * b_n) → 0` on `ℰ₀`, where `a_n = |S_n| / V_n`,
`b_n = |S_n| / n`, and `f(x) = x / (4/3 * x + 2)`. -/
theorem tendsto_selfNorm_drift_product_of_limsupBounded {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hE0 : limsupBoundedEvent (uniformMixtureWealth X m₀)) :
    Filter.Tendsto (fun n : ℕ ↦ ((|partialDrift X m₀ n| / intrinsicVariance X m₀ n) /
      (4 / 3 * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2)) *
        (|partialDrift X m₀ n| / (n : ℝ))) Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := limsupBoundedEvent_iff_exists_forall_le.mp hE0
  let C : ℝ := max M 1
  let g : ℕ → ℝ := fun n ↦ ((|partialDrift X m₀ n| / intrinsicVariance X m₀ n) /
    (4 / 3 * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2)) *
      (|partialDrift X m₀ n| / (n : ℝ))
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ g n ∧ g n ≤ (Real.log (1 + (n : ℝ)) + Real.log C) / (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      set S := partialDrift X m₀ n; set V := intrinsicVariance X m₀ n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ha : 0 ≤ |S| / V := div_nonneg (abs_nonneg S) (intrinsicVariance_nonneg X m₀ n)
      have hlogW := Real.log_le_log (uniformMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i)
        ((hM n).trans (le_max_left M 1))
      have hreg := uniformMixture_regret_le_log_add_one hm0 hm1 (fun i _ ↦ hX i) (n := n)
      rw [regret_def] at hreg
      have hq_le : S ^ 2 / (4 / 3 * |S| + 2 * V) ≤ Real.log (1 + (n : ℝ)) + Real.log C :=
        (lowerBoundOptimalLogWealth hm0 hm1 fun i _ ↦ hX i).trans (by linarith)
      have hge_eq : g n = (S ^ 2 / (4 / 3 * |S| + 2 * V)) / (n : ℝ) := by
        dsimp only [g]
        change ((|S| / V) / (4 / 3 * (|S| / V) + 2)) * (|S| / (n : ℝ)) = _
        by_cases hV : V = 0
        · have hS : S = 0 := partialDrift_eq_zero_of_intrinsicVariance_eq_zero hV; simp [hS, hV]
        · have hVpos : 0 < V := lt_of_le_of_ne (intrinsicVariance_nonneg X m₀ n) (Ne.symm hV)
          have hd1 : 4 / 3 * (|S| / V) + 2 ≠ 0 := by positivity
          have hd2 : 4 / 3 * |S| + 2 * V ≠ 0 := by positivity
          rw [← sq_abs S]; field_simp [hVpos.ne', hn_pos.ne', hd1, hd2]
      exact ⟨mul_nonneg (div_nonneg ha (by positivity)) (by positivity),
        hge_eq ▸ div_le_div_of_nonneg_right hq_le hn_pos.le⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_add_one_add_const_div_nat (Real.log C))
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Theorem (`\label{th:ville_gaussianmixture}`, pathwise SLLN on `ℰ₀`)**:
if `X` takes values in `[0, 1]` and `limsup_n W_n^{(1)} < ∞`, then `|S_n| / n → 0`. -/
theorem tendsto_abs_partialDrift_div_nat_of_limsupBounded {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hE0 : limsupBoundedEvent (uniformMixtureWealth X m₀)) :
    Filter.Tendsto (fun n : ℕ ↦ |partialDrift X m₀ n| / (n : ℝ)) Filter.atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ |partialDrift X m₀ n| / intrinsicVariance X m₀ n
  let b : ℕ → ℝ := fun n ↦ |partialDrift X m₀ n| / (n : ℝ)
  let f : ℝ → ℝ := fun x ↦ x / (4 / 3 * x + 2)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ div_nonneg (abs_nonneg _) (intrinsicVariance_nonneg X m₀ n)
  have hf_nn : ∀ n, 0 ≤ f (a n) := fun n ↦ div_nonneg (ha_nn n) (by linarith [ha_nn n])
  have hprod := tendsto_selfNorm_drift_product_of_limsupBounded hm0 hm1 hX hE0
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδpos, hδfreq⟩ := hnot
  have hfreq : ∃ᶠ n in Filter.atTop, δ ≤ b n := Filter.frequently_atTop.mpr fun N ↦ by
    obtain ⟨n, hnN, hdn⟩ := hδfreq N; refine ⟨n, hnN, ?_⟩
    change δ ≤ dist (b n) 0 at hdn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n))]
      at hdn
  obtain ⟨φ, hφmono, hφb⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hprod_sub : Filter.Tendsto (fun k ↦ f (a (φ k)) * b (φ k)) Filter.atTop (𝓝 0) :=
    hprod.comp hφmono.tendsto_atTop
  have hf_sub : Filter.Tendsto (fun k ↦ f (a (φ k))) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_div] using hprod_sub.div_const δ)
      (Eventually.of_forall fun k ↦ hf_nn (φ k))
      (Eventually.of_forall fun k ↦ (le_div_iff₀ hδpos).mpr
        (mul_le_mul_of_nonneg_left (hφb k) (hf_nn (φ k))))
  have ha_sub : Filter.Tendsto (fun k ↦ a (φ k)) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hf_sub ⊢; intro ε hε
    obtain ⟨K, hK⟩ := hf_sub (ε / (4 / 3 * ε + 2)) (div_pos hε (by positivity))
    refine ⟨K, fun k hk ↦ ?_⟩
    have hfk := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn (φ k))] at hfk
    have hcross : a (φ k) * (4 / 3 * ε + 2) < ε * (4 / 3 * a (φ k) + 2) :=
      (div_lt_div_iff₀ (by linarith [ha_nn (φ k)]) (by positivity)).mp hfk
    have halt : a (φ k) < ε := by linarith
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn (φ k))] using halt
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha_sub δ hδpos
  have hK_lt : a (φ K) < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn (φ K))] using hK K le_rfl
  have hφK_pos : 0 < φ K := by
    by_contra h0; have hbk := hφb K
    simp only [b, Nat.eq_zero_of_not_pos h0, Nat.cast_zero, div_zero] at hbk; linarith
  have hS_pos : 0 < |partialDrift X m₀ (φ K)| := (mul_pos hδpos (Nat.cast_pos.mpr hφK_pos)).trans_le
    ((le_div_iff₀ (Nat.cast_pos.mpr hφK_pos)).mp (hφb K))
  have hV_pos : 0 < intrinsicVariance X m₀ (φ K) :=
    lt_of_le_of_ne (intrinsicVariance_nonneg X m₀ (φ K)) fun h0 ↦ by
      simp [partialDrift_eq_zero_of_intrinsicVariance_eq_zero h0.symm] at hS_pos
  have ha_ge_b : b (φ K) ≤ a (φ K) := div_le_div_of_nonneg_left (abs_nonneg _) hV_pos
    (intrinsicVariance_le_mul hm0.le hm1.le fun i _ ↦ hX i)
  linarith [hφb K]

/-- Signed SLLN consequence on `ℰ₀`: `S_n / n → 0` pathwise when `limsup_n W_n^{(1)} < ∞`. -/
theorem tendsto_partialDrift_div_nat_of_limsupBounded {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hE0 : limsupBoundedEvent (uniformMixtureWealth X m₀)) :
    Filter.Tendsto (fun n : ℕ ↦ partialDrift X m₀ n / (n : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_abs_partialDrift_div_nat_of_limsupBounded hm0 hm1 hX hE0).congr fun n ↦ by
      simp only [Real.norm_eq_abs, abs_div, Nat.abs_cast])

/-- Pathwise SLLN on `ℰ₀` for the unnormalized Lebesgue mixture `lebesgueMixtureWealth`. -/
theorem tendsto_abs_partialDrift_div_nat_of_lebesgue_limsupBounded {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hE0 : limsupBoundedEvent (lebesgueMixtureWealth X m₀)) :
    Filter.Tendsto (fun n : ℕ ↦ |partialDrift X m₀ n| / (n : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_abs_partialDrift_div_nat_of_limsupBounded hm0 hm1 hX
    ((limsupBoundedEvent_uniformMixture_iff_lebesgue hm0 hm1).mpr hE0)

/-- Contrapositive form of Theorem `\label{th:ville_gaussianmixture}`: if `|S_n| / n ↛ 0`,
then `W_n^{(1)}` is unbounded above (`¬ limsupBoundedEvent`). -/
theorem not_limsupBoundedEvent_of_not_tendsto_abs_partialDrift_div_nat {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ Filter.Tendsto (fun n : ℕ ↦ |partialDrift X m₀ n| / (n : ℝ)) Filter.atTop (𝓝 0)) :
    ¬ limsupBoundedEvent (uniformMixtureWealth X m₀) :=
  fun hE0 ↦ hnot (tendsto_abs_partialDrift_div_nat_of_limsupBounded hm0 hm1 hX hE0)

/-- Extended-real contrapositive: if `|S_n| / n ↛ 0`, then `limsup_n W_n^{(1)} = ∞`. -/
theorem limsup_ennreal_uniformMixture_eq_top_of_not_tendsto {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ Filter.Tendsto (fun n : ℕ ↦ |partialDrift X m₀ n| / (n : ℝ)) Filter.atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ ENNReal.ofReal (uniformMixtureWealth X m₀ n)) Filter.atTop = ⊤ :=
  not_limsupBoundedEvent_iff_limsup_ennreal_eq_top.mp
    (not_limsupBoundedEvent_of_not_tendsto_abs_partialDrift_div_nat hm0 hm1 hX hnot)

/-- Contrapositive for `lebesgueMixtureWealth`: if `|S_n| / n ↛ 0`, then `limsup_n W_n = ∞`. -/
theorem not_limsupBoundedEvent_lebesgue_of_not_tendsto_abs_partialDrift_div_nat
    {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ Filter.Tendsto (fun n : ℕ ↦ |partialDrift X m₀ n| / (n : ℝ)) Filter.atTop (𝓝 0)) :
    ¬ limsupBoundedEvent (lebesgueMixtureWealth X m₀) :=
  fun hE0 ↦ hnot (tendsto_abs_partialDrift_div_nat_of_lebesgue_limsupBounded hm0 hm1 hX hE0)

/-- Concrete non-vacuity sanity check: along `X_i ≡ 1` with `m₀ = 1/2`, `|S_n| / n = 1/2 ↛ 0`,
so the uniform mixture wealth diverges (`¬ limsupBoundedEvent`). -/
theorem not_limsupBoundedEvent_uniformMixture_const_one :
    ¬ limsupBoundedEvent (uniformMixtureWealth (fun _ ↦ 1) (1 / 2)) := by
  refine not_limsupBoundedEvent_of_not_tendsto_abs_partialDrift_div_nat
    (by norm_num) (by norm_num) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) fun hlim ↦ ?_
  have hev : ∀ n ≥ 1, |partialDrift (fun _ ↦ (1 : ℝ)) (1 / 2) n| / (n : ℝ) = 1 / 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [partialDrift_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * (1 - 1 / 2))]
    field_simp [hn_pos.ne']; norm_num
  have hEq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    (hlim.congr' (Filter.eventually_atTop.mpr ⟨1, hev⟩))
  norm_num at hEq

end PathwiseSLLN

/-! ### Section 3 `th:ville_gaussianmixture`: NSM property and measure-1 `ℰ₀` -/

section StochasticMeasureOne

/-- Measurability of `ℰ₀ = {ω | limsup_n W_n(ω) < ∞}` for any measurable process. -/
theorem measurableSet_limsupBoundedEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℕ → Ω → ℝ} (hW : ∀ n, Measurable (W n)) :
    MeasurableSet {ω | limsupBoundedEvent (fun n ↦ W n ω)} := by
  have heq : {ω | limsupBoundedEvent (fun n ↦ W n ω)} =
      ⋃ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {ω | W n ω ≤ (k : ℝ)} := by
    ext ω
    simp only [mem_ofPred_eq, limsupBoundedEvent_def, Filter.IsBoundedUnder, Filter.IsBounded,
      Filter.eventually_map, Filter.eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun ⟨C, N, hN⟩ ↦ let ⟨k, hk⟩ := exists_nat_ge C; ⟨k, N, fun n hn ↦ (hN n hn).trans hk⟩,
      fun ⟨k, N, hN⟩ ↦ ⟨(k : ℝ), N, hN⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ measurableSet_le (hW n) measurable_const

/-- Nonnegative supermartingales on a probability space stay eventually bounded almost surely. -/
theorem ae_limsupBoundedEvent_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Supermartingale W ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] W n) :
    ∀ᵐ ω ∂P, limsupBoundedEvent (fun n ↦ W n ω) := by
  let B : Set Ω := ⋂ k : ℕ, {ω | ∃ n : ℕ, ((k : ℝ) + 1) ≤ W n ω}
  have hsub : {ω | ¬ limsupBoundedEvent (fun n ↦ W n ω)} ⊆ B := fun ω hω ↦ Set.mem_iInter.mpr
    fun k ↦ let ⟨n, _, hn⟩ := not_limsupBoundedEvent_iff_unbounded.mp hω ((k : ℝ) + 1) 0; ⟨n, hn.le⟩
  have hB_real : P.real B = 0 := by
    have hle : ∀ k : ℕ, P.real B ≤ (∫ ω, W 0 ω ∂P) / ((k : ℝ) + 1) := fun k ↦
      (measureReal_mono (Set.iInter_subset _ k) (measure_ne_top P _)).trans
        (hW.measureReal_exists_ge_le_div hnn (by positivity))
    have htend :
        Filter.Tendsto (fun k : ℕ ↦ (∫ ω, W 0 ω ∂P) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (∫ ω, W 0 ω ∂P)).comp
          (Filter.tendsto_add_atTop_nat 1)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) measureReal_nonneg
  exact ae_iff.mpr
    (measure_mono_null hsub ((measureReal_eq_zero_iff (measure_ne_top P B)).mp hB_real))

/-- Measure-1 formulation for `ℰ₀` for any nonnegative supermartingale on a probability space. -/
theorem measure_limsupBoundedEvent_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Supermartingale W ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] W n) :
    P {ω | limsupBoundedEvent (fun n ↦ W n ω)} = 1 :=
  (prob_compl_eq_zero_iff (measurableSet_limsupBoundedEvent
    fun n ↦ (hW.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl)).mp
    (ae_iff.mp (ae_limsupBoundedEvent_of_supermartingale hW hnn))

/-- Almost-sure eventual boundedness of `W` assuming `(W_n)_{n ≥ 1}` is a nonnegative
supermartingale (shifted index `k ↦ W (k + 1)`), without requiring any condition at `n = 0`. -/
theorem ae_limsupBoundedEvent_of_supermartingale_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ' : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Supermartingale (fun k ω ↦ W (k + 1) ω) ℱ' P) (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] W n) :
    ∀ᵐ ω ∂P, limsupBoundedEvent (fun n ↦ W n ω) :=
  (ae_limsupBoundedEvent_of_supermartingale hW fun k ↦ hnn (k + 1) (Nat.le_add_left 1 k)).mono
    fun ω hω ↦ (limsupBoundedEvent_shift (fun n ↦ W n ω)).mp hω

/-- Measure-1 formulation for `ℰ₀` when `(W_n)_{n ≥ 1}` is a nonnegative supermartingale. -/
theorem measure_limsupBoundedEvent_of_supermartingale_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ' : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Supermartingale (fun k ω ↦ W (k + 1) ω) ℱ' P) (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] W n) :
    P {ω | limsupBoundedEvent (fun n ↦ W n ω)} = 1 := by
  have heq : {ω | limsupBoundedEvent (fun n ↦ W n ω)} =
      {ω | limsupBoundedEvent (fun k ↦ W (k + 1) ω)} := by
    ext ω; exact (limsupBoundedEvent_shift (fun n ↦ W n ω)).symm
  rw [heq]
  exact measure_limsupBoundedEvent_of_supermartingale hW fun k ↦ hnn (k + 1) (Nat.le_add_left 1 k)

/-- Anytime-valid Ville coverage `P.real {ω | villeEvent (fun n ↦ W n ω) α} ≥ 1 - α` for any
test supermartingale `W`. -/
theorem measureReal_villeEvent_ge_of_isTestSupermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : IsTestSupermartingale W ℱ P) {α : ℝ} (hα : 0 < α) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ W n ω) α} := by
  let E : Set Ω := {ω | villeEvent (fun n ↦ W n ω) α}
  have hE_eq : E = ⋂ n ≥ 1, {ω | W n ω ≤ 1 / α} := by ext ω; simp [E, villeEvent_iff]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.biInter (Set.to_countable _)
    fun n _ ↦ measurableSet_le ((hW.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl)
      measurable_const
  have hcompl_sub : Eᶜ ⊆ {ω | ∃ n : ℕ, 1 / α ≤ W n ω} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_ofPred_eq, villeEvent_iff, not_forall, not_le, E] at hω
    exact let ⟨n, _, hn⟩ := hω; ⟨n, hn.le⟩
  have hbad := (measureReal_mono hcompl_sub (measure_ne_top P _)).trans
    (hW.isEProcess.measureReal_exists_one_div_le hα)
  rw [probReal_compl_eq_one_sub hE_meas] at hbad; linarith

/-- Strong adaptedness of `lebesgueMixtureWealth` when `X n` is `ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_lebesgueMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (m₀ : ℝ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) :
    StronglyAdapted ℱ (fun n ω ↦ lebesgueMixtureWealth (fun i ↦ X i ω) m₀ n) := by
  intro n; let _ : MeasurableSpace Ω := ℱ n
  let F : ℝ → Ω → ℝ := fun lam ω ↦ singleBetWealth (fun i ↦ X i ω) m₀ lam n * 1
  have hF_meas : Measurable (Function.uncurry F) := by
    simp only [F, Function.uncurry_def, singleBetWealth_def, mul_one]
    refine Finset.measurable_prod (Finset.range n) fun i hi ↦ ?_
    have hXi : Measurable (fun ω ↦ X i ω) :=
      (hX_meas i).measurable.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
    exact measurable_const.sub (measurable_fst.mul ((hXi.comp measurable_snd).sub measurable_const))
  simpa only [F, lebesgueMixtureWealth_def, mixtureWealth_def] using
    MeasureTheory.StronglyMeasurable.integral_prod_left
      (μ := volume.restrict (betInterval m₀)) hF_meas.stronglyMeasurable

/-- Strong adaptedness of `uniformMixtureWealth` when `X n` is `ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_uniformMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (m₀ : ℝ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) :
    StronglyAdapted ℱ (fun n ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n) := fun n ↦ by
  simpa only [uniformMixtureWealth_eq_density_mul_lebesgue] using
    (stronglyAdapted_lebesgueMixtureWealth m₀ hX_meas n).const_mul (uniformPriorDensity m₀)

/-- **Unit-initialized uniform mixture is a test martingale**:
if `X` is `[0, 1]`-valued `P`-a.e. with `P[X n | ℱ n] =ᵐ[P] m₀` for `m₀ ∈ (0, 1)`, then
`n ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n` is a test martingale under `P`. -/
theorem isTestMartingale_uniformMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestMartingale (fun n ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P := by
  classical
  let a : ℝ := -(1 / m₀); let b : ℝ := 1 / (1 - m₀)
  have hab : a < b := neg_one_div_lt_one_div_one_sub hm0 hm1
  let M : ℝ → ℕ → Ω → ℝ := fun lam n ω ↦
    if lam ∈ betInterval m₀ then singleBetWealth (fun i ↦ X i ω) m₀ lam n else 1
  have hX_int : ∀ n, Integrable (X n) P := fun n ↦ Integrable.of_bound
    ((hX_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
    ((hX_range n).mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have hmeas : ∀ n, Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
      (Function.uncurry fun lam ω ↦ M lam n ω) := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ n
    have hprod_meas : Measurable fun p : ℝ × Ω ↦ singleBetWealth (fun i ↦ X i p.2) m₀ p.1 n := by
      simp only [singleBetWealth_def]
      refine Finset.measurable_prod (Finset.range n) fun i hi ↦ ?_
      have hXi : Measurable fun ω ↦ X i ω :=
        (hX_meas i).measurable.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
      exact measurable_const.sub
        (measurable_fst.mul ((hXi.comp measurable_snd).sub measurable_const))
    change Measurable fun p : ℝ × Ω ↦
      if p.1 ∈ betInterval m₀ then singleBetWealth (fun i ↦ X i p.2) m₀ p.1 n else 1
    exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hprod_meas measurable_const
  have hM : ∀ lam, IsTestMartingale (M lam) ℱ P := fun lam ↦ by
    by_cases hlam : lam ∈ betInterval m₀
    · have hMeq : M lam = bettingWealthProcess X (fun _ _ ↦ -lam) m₀ := by
        ext n ω
        simp only [M, hlam, ↓reduceIte, singleBetWealth_def,
          ProbabilityTheory.bettingWealthProcess_eq_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hMeq]
      refine isTestMartingale_bettingWealthProcess hX_meas hX_int
        (fun _ ↦ stronglyMeasurable_const) (fun n ↦ ?_) hX_cond
      filter_upwards [hX_range n] with ω hω
      simpa only [Pi.zero_apply, neg_mul, ← sub_eq_add_neg] using
        one_sub_mul_nonneg hm0 hm1 hlam hω
    · have hMeq : M lam = 1 := by ext n ω; simp only [M, hlam, ↓reduceIte]; rfl
      exact hMeq ▸ isTestMartingale_one ℱ P
  have hmix : IsTestMartingale (mixtureProcess (uniformIccMeasure a b) M) ℱ P :=
    @isTestMartingale_mixtureProcess _ _ _ _ _ _ _ (uniformIccMeasure a b) _ _ hmeas hM
  have hae_eq : ∀ n, mixtureProcess (uniformIccMeasure a b) M n =ᵐ[P]
      fun ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n := fun n ↦ by
    filter_upwards [@ae_mixtureProcess_eq_integral _ _ _ _ _ _ _ (uniformIccMeasure a b) _ _
      hmeas (fun y ↦ (hM y).isTestSupermartingale) n] with ω hω
    have hcongr_pi : (fun lam ↦ M lam n ω) =ᵐ[uniformIccMeasure a b]
        fun lam ↦ singleBetWealth (fun i ↦ X i ω) m₀ lam n :=
      (ae_mem_Icc_uniformIccMeasure hab.le).mono fun lam (hlam : lam ∈ betInterval m₀) ↦ by
        simp only [M, hlam, ↓reduceIte]
    rw [hω.2, integral_congr_ae hcongr_pi]
    have hsmul : ∫ lam, singleBetWealth (fun i ↦ X i ω) m₀ lam n ∂uniformIccMeasure a b =
        uniformPriorDensity m₀ *
          ∫ lam in betInterval m₀, singleBetWealth (fun i ↦ X i ω) m₀ lam n := by
      rw [uniformIccMeasure_of_lt hab, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul, inv_eq_one_div,
        show b - a = 1 / (m₀ * (1 - m₀)) from one_div_one_sub_sub_neg_one_div hm0 hm1,
        one_div_one_div, uniformPriorDensity_def, betInterval_def]
    rw [hsmul, uniformMixtureWealth_eq_density_mul_lebesgue, lebesgueMixtureWealth_def,
      mixtureWealth_def]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ (mul_one _).symm)
  refine ⟨hmix.martingale.congr (stronglyAdapted_uniformMixtureWealth m₀ hX_meas) hae_eq,
    fun n ↦ ?_, by simp only [uniformMixtureWealth_zero _ hm0 hm1, integral_const, probReal_univ,
      smul_eq_mul, mul_one]⟩
  filter_upwards [hmix.ae_nonneg n, hae_eq n] with ω h1 h2; exact h2 ▸ h1

/-- Under conditional mean `m₀ ∈ (0, 1)`, `uniformMixtureWealth` is a test supermartingale. -/
theorem isTestSupermartingale_uniformMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestSupermartingale (fun n ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P :=
  (isTestMartingale_uniformMixtureWealth hm0 hm1 hX_meas hX_range hX_cond).isTestSupermartingale

/-- Under conditional mean `m₀ ∈ (0, 1)`, the unnormalized Lebesgue mixture `lebesgueMixtureWealth`
is a nonnegative martingale. -/
theorem martingale_lebesgueMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    Martingale (fun n ω ↦ lebesgueMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P := by
  have hmart := (isTestMartingale_uniformMixtureWealth hm0 hm1 hX_meas hX_range hX_cond).martingale
  have heq : (uniformPriorDensity m₀)⁻¹ • (fun n ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n) =
      fun n ω ↦ lebesgueMixtureWealth (fun i ↦ X i ω) m₀ n := by
    ext n ω
    simp only [Pi.smul_apply, smul_eq_mul, uniformMixtureWealth_eq_density_mul_lebesgue]
    rw [inv_mul_cancel_left₀ (uniformPriorDensity_pos hm0 hm1).ne']
  exact heq ▸ hmart.smul (uniformPriorDensity m₀)⁻¹

/-- Ville coverage `P.real {ω | villeEvent (W^{(1)}(ω)) α} ≥ 1 - α` for `uniformMixtureWealth`. -/
theorem measureReal_villeEvent_uniformMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ α : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n) α} :=
  measureReal_villeEvent_ge_of_isTestSupermartingale
    (isTestSupermartingale_uniformMixtureWealth hm0 hm1 hX_meas hX_range hX_cond) hα

/-- Almost-sure boundedness `ℰ₀` for `uniformMixtureWealth` under conditional mean `m₀`. -/
theorem ae_limsupBoundedEvent_uniformMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    ∀ᵐ ω ∂P, limsupBoundedEvent (fun n ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n) :=
  have htm := isTestSupermartingale_uniformMixtureWealth hm0 hm1 hX_meas hX_range hX_cond
  ae_limsupBoundedEvent_of_supermartingale htm.supermartingale htm.ae_nonneg

/-- Measure-1 formulation for `ℰ₀` for `uniformMixtureWealth` under conditional mean `m₀`. -/
theorem measure_limsupBoundedEvent_uniformMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    P {ω | limsupBoundedEvent (fun n ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n)} = 1 :=
  have htm := isTestSupermartingale_uniformMixtureWealth hm0 hm1 hX_meas hX_range hX_cond
  measure_limsupBoundedEvent_of_supermartingale htm.supermartingale htm.ae_nonneg

/-- Game-theoretic SLLN via the uniform mixture witness: under `[0, 1]`-valued observations with
conditional mean `m₀ ∈ (0, 1)`, `|S_n| / n → 0` `P`-almost surely. -/
theorem ae_tendsto_abs_partialDrift_div_nat_of_condExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ |partialDrift (fun i ↦ X i ω) m₀ n| / (n : ℝ))
      Filter.atTop (𝓝 0) :=
  (ae_all_iff.mpr hX_range).mp ((ae_limsupBoundedEvent_uniformMixtureWealth hm0 hm1 hX_meas
    hX_range hX_cond).mono fun _ hE0 hXω ↦
      tendsto_abs_partialDrift_div_nat_of_limsupBounded hm0 hm1 hXω hE0)

/-- **Theorem (`\label{th:ville_gaussianmixture}`, general NSM form for `eq:mixV`)**:
for any `[0, 1]`-supported data `X` under `P` making `(W_n^{(1)})_{n ≥ 1}` a supermartingale,
`ℰ₀` has `P`-measure `1` and `|S_n| / n → 0` `P`-almost surely. -/
theorem ae_limsupBoundedEvent_and_slln_of_supermartingale_uniformMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ' : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : Supermartingale (fun k ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ (k + 1)) ℱ' P) :
    P {ω | limsupBoundedEvent (fun n ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n)} = 1 ∧
      (∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ |partialDrift (fun i ↦ X i ω) m₀ n| / (n : ℝ))
        Filter.atTop (𝓝 0)) := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  have hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] fun ω ↦ uniformMixtureWealth (fun i ↦ X i ω) m₀ n := fun n _ ↦
    hae_X.mono fun ω hXω ↦ (uniformMixtureWealth_pos hm0 hm1 fun i _ ↦ hXω i).le
  exact ⟨measure_limsupBoundedEvent_of_supermartingale_succ hW hnn,
    hae_X.mp ((ae_limsupBoundedEvent_of_supermartingale_succ hW hnn).mono fun _ hE0 hXω ↦
      tendsto_abs_partialDrift_div_nat_of_limsupBounded hm0 hm1 hXω hE0)⟩

/-- **Theorem (`\label{th:ville_gaussianmixture}`, general NSM form for `lebesgueMixtureWealth`)**:
for `[0, 1]`-supported data `X` under `P` making the unnormalized Lebesgue mixture
`(W_n)_{n ≥ 1}` a supermartingale, `ℰ₀` has `P`-measure `1` and `|S_n| / n → 0` `P`-almost surely.
-/
theorem ae_limsupBoundedEvent_and_slln_of_supermartingale_lebesgueMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ' : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : Supermartingale (fun k ω ↦ lebesgueMixtureWealth (fun i ↦ X i ω) m₀ (k + 1)) ℱ' P) :
    P {ω | limsupBoundedEvent (fun n ↦ lebesgueMixtureWealth (fun i ↦ X i ω) m₀ n)} = 1 ∧
      (∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ |partialDrift (fun i ↦ X i ω) m₀ n| / (n : ℝ))
        Filter.atTop (𝓝 0)) := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  have hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] fun ω ↦ lebesgueMixtureWealth (fun i ↦ X i ω) m₀ n := fun n _ ↦
    hae_X.mono fun ω hXω ↦ (lebesgueMixtureWealth_pos hm0 hm1 fun i _ ↦ hXω i).le
  exact ⟨measure_limsupBoundedEvent_of_supermartingale_succ hW hnn,
    hae_X.mp ((ae_limsupBoundedEvent_of_supermartingale_succ hW hnn).mono fun _ hE0 hXω ↦
      tendsto_abs_partialDrift_div_nat_of_lebesgue_limsupBounded hm0 hm1 hXω hE0)⟩

end StochasticMeasureOne

/-! ### Section 3 Lemma 3.2 (`lem:cover-lower`, `eq:coverlower`): uniform mixture lower bound -/

section CoverLowerBound

private lemma one_sub_mul_le_inv_betaLow {m₀ lam x : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - lam * (x - m₀) ≤ 1 / betaLow m₀ := by
  rw [mem_betInterval_iff] at hlam
  have hbl : 0 < betaLow m₀ := betaLow_pos hm0 hm1
  by_cases h : 0 ≤ lam
  · have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
    have h1 : 1 - lam * (x - m₀) ≤ 1 / (1 - m₀) := by
      have hmx : m₀ - x ≤ m₀ := by linarith [hx.1]
      calc 1 - lam * (x - m₀) = 1 + lam * (m₀ - x) := by ring
        _ ≤ 1 + lam * m₀ := by linarith [mul_le_mul_of_nonneg_left hmx h]
        _ ≤ 1 + (1 / (1 - m₀)) * m₀ := by linarith [mul_le_mul_of_nonneg_right hlam.2 hm0.le]
        _ = 1 / (1 - m₀) := by field_simp [hm1_pos.ne']; ring
    exact h1.trans (one_div_le_one_div_of_le hbl (betaLow_le_one_sub m₀))
  · have hlt : lam < 0 := not_le.mp h
    have hm1_nn : 0 ≤ 1 - m₀ := (sub_pos.mpr hm1).le
    have h1 : 1 - lam * (x - m₀) ≤ 1 / m₀ := by
      have hxm : x - m₀ ≤ 1 - m₀ := by linarith [hx.2]
      have hnl_nn : 0 ≤ -lam := by linarith
      have hnl_le : -lam ≤ 1 / m₀ := by linarith [hlam.1]
      calc 1 - lam * (x - m₀) = 1 + (-lam) * (x - m₀) := by ring
        _ ≤ 1 + (-lam) * (1 - m₀) := by linarith [mul_le_mul_of_nonneg_left hxm hnl_nn]
        _ ≤ 1 + (1 / m₀) * (1 - m₀) := by linarith [mul_le_mul_of_nonneg_right hnl_le hm1_nn]
        _ = 1 / m₀ := by field_simp [hm0.ne']; ring
    exact h1.trans (one_div_le_one_div_of_le hbl (betaLow_le_left m₀))

private lemma log_one_sub_le_sub_half_mul_sq {c y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hy1 : y < 1) (hcy : c * (1 - y) ≤ 1) :
    Real.log (1 - y) ≤ -y - c ^ 2 * y ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + c ^ 2 * t ^ 2 / 2
  have hderiv : ∀ t < (1 : ℝ), HasDerivAt φ (t * (c ^ 2 * (1 - t) - 1) / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith
    have hd1 := ((hasDerivAt_id' t).const_sub 1).log ht1
    have hd2 := hasDerivAt_id' t
    have hd3 := ((hasDerivAt_pow 2 t).const_mul (c ^ 2)).div_const 2
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ht1]; ring
  have h0 : φ y ≤ φ 0 := by
    rcases le_total 0 y with hy0 | hy0
    · have hanti : AntitoneOn φ (Set.Ico 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
        · refine (ContinuousOn.add ?_ ?_).add ?_
          · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
              fun t ht ↦ by linarith [ht.2]
          · exact continuous_id.continuousOn
          · exact ((continuous_const.mul (continuous_id.pow 2)).div_const 2).continuousOn
        · intro t ht
          have ht' := interior_Ico (a := (0 : ℝ)) (b := 1) ▸ ht
          exact (hderiv t ht'.2).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_Ico (a := (0 : ℝ)) (b := 1) ▸ ht
          rw [(hderiv t ht'.2).deriv]
          have h1t_pos : 0 < 1 - t := by linarith [ht'.2]
          have h1t_le : 1 - t ≤ 1 := by linarith [ht'.1]
          have hc2_le : c ^ 2 ≤ 1 := by nlinarith
          have hnum : c ^ 2 * (1 - t) - 1 ≤ 0 := by nlinarith
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht'.1.le hnum)
            h1t_pos.le
      exact hanti ⟨le_rfl, zero_lt_one⟩ ⟨hy0, hy1⟩ hy0
    · let a : ℝ := 1 - 1 / c
      have ha_le_y : a ≤ y := by
        have h1y_le : 1 - y ≤ 1 / c := by
          calc 1 - y = c⁻¹ * (c * (1 - y)) := (inv_mul_cancel_left₀ hc0.ne' (1 - y)).symm
            _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hcy (inv_nonneg.mpr hc0.le)
            _ = 1 / c := by ring
        dsimp [a]; linarith
      have ha_nonpos : a ≤ 0 := ha_le_y.trans hy0
      have hmono : MonotoneOn φ (Set.Icc a 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a 0) ?_ ?_ ?_
        · refine (ContinuousOn.add ?_ ?_).add ?_
          · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
              fun t ht ↦ by linarith [ht.2]
          · exact continuous_id.continuousOn
          · exact ((continuous_const.mul (continuous_id.pow 2)).div_const 2).continuousOn
        · intro t ht
          have ht' := interior_Icc (a := a) (b := 0) ▸ ht
          exact (hderiv t (by linarith [ht'.2])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_Icc (a := a) (b := 0) ▸ ht
          rw [(hderiv t (by linarith [ht'.2])).deriv]
          have h1t_pos : 0 < 1 - t := by linarith [ht'.2]
          have hct_lt : c * (1 - t) < 1 := by
            have hlt : 1 - t < 1 / c := by dsimp [a] at ht'; linarith [ht'.1]
            calc c * (1 - t) < c * (1 / c) := mul_lt_mul_of_pos_left hlt hc0
              _ = 1 := mul_one_div_cancel hc0.ne'
          have hnum : c ^ 2 * (1 - t) - 1 ≤ 0 := by
            have hcc : c * (c * (1 - t)) ≤ 1 * 1 :=
              mul_le_mul hc1 hct_lt.le (mul_nonneg hc0.le h1t_pos.le) zero_le_one
            linarith [show c ^ 2 * (1 - t) = c * (c * (1 - t)) by ring]
          exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos ht'.2.le hnum) h1t_pos.le
      exact hmono ⟨ha_le_y, hy0⟩ ⟨ha_nonpos, le_rfl⟩ hy0
  simp only [φ, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_div] at h0
  linarith

private lemma hasDerivAt_singleBetWealth_line {X : ℕ → ℝ} {m₀ p d : ℝ} {n : ℕ}
    (hp_pos : ∀ i < n, 0 < 1 - p * (X i - m₀)) :
    ∀ k ≤ n, HasDerivAt (fun t : ℝ ↦ singleBetWealth X m₀ (p + t * d) k)
      (singleBetWealth X m₀ p k *
        (-d * ∑ i ∈ Finset.range k, (X i - m₀) / (1 - p * (X i - m₀)))) 0 := by
  intro k hk
  induction k with
  | zero => simp [hasDerivAt_const]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hk_lt : k < n := hk
    have ihk := ih hk_le
    have hL : HasDerivAt (fun t : ℝ ↦ 1 - (p + t * d) * (X k - m₀)) (-d * (X k - m₀)) 0 := by
      have hid := ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add p
      exact ((hid.mul_const (X k - m₀)).const_sub 1).congr_deriv (by ring)
    have hmul := ihk.mul hL
    have hu_ne : 1 - p * (X k - m₀) ≠ 0 := (hp_pos k hk_lt).ne'
    have heq : (fun t : ℝ ↦ singleBetWealth X m₀ (p + t * d) (k + 1)) =
        (fun t ↦ singleBetWealth X m₀ (p + t * d) k * (1 - (p + t * d) * (X k - m₀))) := by
      ext t; exact singleBetWealth_succ X m₀ (p + t * d) k
    rw [heq]
    refine hmul.congr_deriv ?_
    simp only [zero_mul, add_zero, singleBetWealth_succ, Finset.sum_range_succ]
    generalize ∑ i ∈ Finset.range k, (X i - m₀) / (1 - p * (X i - m₀)) = S
    field_simp [hu_ne]; ring

private lemma neg_sub_mul_sum_div_optimalBet_nonpos {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ betInterval m₀) :
    -(lam - optimalBet X m₀ n) *
      ∑ i ∈ Finset.range n, (X i - m₀) / (1 - optimalBet X m₀ n * (X i - m₀)) ≤ 0 := by
  set p := optimalBet X m₀ n
  set d := lam - p
  have hp_mem := optimalBet_mem (X := X) hm0 hm1 n
  have hmax := isMaxOn_optimalBet (X := X) hm0 hm1 n
  have hp_pos : ∀ i < n, 0 < 1 - p * (X i - m₀) :=
    fun i hi ↦ one_sub_optimalBet_mul_pos hm0 hm1 hX hi
  have hd := hasDerivAt_singleBetWealth_line (X := X) (d := d) hp_pos n le_rfl
  have hslope := hd.tendsto_slope_zero_right
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (singleBetWealth X m₀ (p + (0 + t) * d) n -
        singleBetWealth X m₀ (p + 0 * d) n) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_mem : p + t * d ∈ betInterval m₀ := by
      rw [mem_betInterval_iff] at hlam hp_mem ⊢
      have heq : p + t * d = (1 - t) * p + t * lam := by dsimp [d]; ring
      rw [heq]
      exact ⟨by nlinarith [ht.1, ht.2, hp_mem.1, hlam.1],
        by nlinarith [ht.1, ht.2, hp_mem.2, hlam.2]⟩
    have hle : singleBetWealth X m₀ (p + t * d) n ≤ singleBetWealth X m₀ p n := hmax ht_mem
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hle)
  have hderiv_nonpos : singleBetWealth X m₀ p n *
      (-d * ∑ i ∈ Finset.range n, (X i - m₀) / (1 - p * (X i - m₀))) ≤ 0 :=
    le_of_tendsto hslope hnonpos
  have hW_pos : 0 < singleBetWealth X m₀ p n := by
    rw [show singleBetWealth X m₀ p n = optimalWealth X m₀ n from
      singleBetWealth_optimalBet_eq hm0 hm1 n]
    exact optimalWealth_pos hm0 hm1 n
  by_contra hlt
  exact absurd (mul_pos hW_pos (not_le.mp hlt)) (not_lt.mpr hderiv_nonpos)

/-- Gaussian-envelope upper bound on the fixed-fraction wealth polynomial (`lem:cover-lower`):
for `λ ∈ I_{m₀}`, `W_n(λ) ≤ W^*_n exp(-β_l^2 V_n (λ - λ^*_n)^2 / 2)`. -/
theorem singleBetWealth_le_optimalWealth_mul_exp {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ betInterval m₀) :
    singleBetWealth X m₀ lam n ≤
      optimalWealth X m₀ n *
        Real.exp (-(betaLow m₀ ^ 2 * intrinsicVariance X m₀ n *
          (lam - optimalBet X m₀ n) ^ 2 / 2)) := by
  by_cases hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀)
  · set p := optimalBet X m₀ n
    have hW_pos : 0 < singleBetWealth X m₀ lam n :=
      Finset.prod_pos fun i hi ↦ hpos i (Finset.mem_range.mp hi)
    have hopt_pos : 0 < optimalWealth X m₀ n := optimalWealth_pos hm0 hm1 n
    have hp_pos : ∀ i < n, 0 < 1 - p * (X i - m₀) :=
      fun i hi ↦ one_sub_optimalBet_mul_pos hm0 hm1 hX hi
    have hbl_pos : 0 < betaLow m₀ := betaLow_pos hm0 hm1
    have hlog_sub : Real.log (singleBetWealth X m₀ lam n) - Real.log (optimalWealth X m₀ n) ≤
        -(betaLow m₀ ^ 2 * intrinsicVariance X m₀ n * (lam - p) ^ 2 / 2) := by
      rw [log_singleBetWealth_eq_sum hpos, log_optimalWealth_eq_sum hm0 hm1 hX,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.range n,
          Real.log (1 - lam * (X i - m₀)) - Real.log (1 - p * (X i - m₀)) ≤
            -(lam - p) * ((X i - m₀) / (1 - p * (X i - m₀))) -
              betaLow m₀ ^ 2 * (X i - m₀) ^ 2 * (lam - p) ^ 2 / 2 := by
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hxi := hX i hi_lt
        have hu : 0 < 1 - p * (X i - m₀) := hp_pos i hi_lt
        have hv : 0 < 1 - lam * (X i - m₀) := hpos i hi_lt
        set u := 1 - p * (X i - m₀)
        set v := 1 - lam * (X i - m₀)
        set c := betaLow m₀ * u
        set y := (lam - p) * (X i - m₀) / u
        have hc0 : 0 < c := mul_pos hbl_pos hu
        have hc1 : c ≤ 1 := by
          have hinv := one_sub_mul_le_inv_betaLow hm0 hm1 (optimalBet_mem (X := X) hm0 hm1 n) hxi
          calc c = betaLow m₀ * u := rfl
            _ ≤ betaLow m₀ * (1 / betaLow m₀) := mul_le_mul_of_nonneg_left hinv hbl_pos.le
            _ = 1 := mul_one_div_cancel hbl_pos.ne'
        have h1y_eq : 1 - y = v / u := by
          dsimp [y]; field_simp [hu.ne']; dsimp [u, v]; ring
        have hy1 : y < 1 := by linarith [show 0 < 1 - y from h1y_eq ▸ div_pos hv hu]
        have hcy : c * (1 - y) ≤ 1 := by
          rw [h1y_eq]
          have heq : c * (v / u) = betaLow m₀ * v := by dsimp [c]; field_simp [hu.ne']
          rw [heq]
          have hinv := one_sub_mul_le_inv_betaLow hm0 hm1 hlam hxi
          calc betaLow m₀ * v ≤ betaLow m₀ * (1 / betaLow m₀) :=
                mul_le_mul_of_nonneg_left hinv hbl_pos.le
            _ = 1 := mul_one_div_cancel hbl_pos.ne'
        have hlog_eq : Real.log v - Real.log u = Real.log (1 - y) := by
          rw [h1y_eq, Real.log_div hv.ne' hu.ne']
        have hcy_sq : c ^ 2 * y ^ 2 / 2 = betaLow m₀ ^ 2 * (X i - m₀) ^ 2 * (lam - p) ^ 2 / 2 := by
          dsimp [c, y]; field_simp [hu.ne']
        rw [hlog_eq, ← hcy_sq]
        have hbound := log_one_sub_le_sub_half_mul_sq hc0 hc1 hy1 hcy
        have hy_eq : -y = -(lam - p) * ((X i - m₀) / u) := by dsimp [y]; ring
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hsum_v : ∑ i ∈ Finset.range n,
          betaLow m₀ ^ 2 * (X i - m₀) ^ 2 * (lam - p) ^ 2 / 2 =
          betaLow m₀ ^ 2 * intrinsicVariance X m₀ n * (lam - p) ^ 2 / 2 := by
        rw [intrinsicVariance_def,
          Finset.sum_congr rfl fun i _ ↦
            show betaLow m₀ ^ 2 * (X i - m₀) ^ 2 * (lam - p) ^ 2 / 2 =
              (betaLow m₀ ^ 2 * (lam - p) ^ 2 / 2) * (X i - m₀) ^ 2 by ring,
          ← Finset.mul_sum]
        ring
      have hlin : ∑ i ∈ Finset.range n,
          (-(lam - p) * ((X i - m₀) / (1 - p * (X i - m₀))) -
            betaLow m₀ ^ 2 * (X i - m₀) ^ 2 * (lam - p) ^ 2 / 2) =
          -(lam - p) * ∑ i ∈ Finset.range n, (X i - m₀) / (1 - p * (X i - m₀)) -
            betaLow m₀ ^ 2 * intrinsicVariance X m₀ n * (lam - p) ^ 2 / 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_v]
      rw [hlin] at hsum
      have hfirst := neg_sub_mul_sum_div_optimalBet_nonpos hm0 hm1 hX hlam
      linarith
    calc singleBetWealth X m₀ lam n
        = Real.exp (Real.log (singleBetWealth X m₀ lam n)) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp (Real.log (optimalWealth X m₀ n) +
            (-(betaLow m₀ ^ 2 * intrinsicVariance X m₀ n * (lam - p) ^ 2 / 2))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = optimalWealth X m₀ n *
            Real.exp (-(betaLow m₀ ^ 2 * intrinsicVariance X m₀ n * (lam - p) ^ 2 / 2)) := by
          rw [Real.exp_add, Real.exp_log hopt_pos]
  · push Not at hpos
    obtain ⟨i, hi, hle⟩ := hpos
    have h0 : 1 - lam * (X i - m₀) = 0 :=
      le_antisymm hle (one_sub_mul_nonneg hm0 hm1 hlam (hX i hi))
    have hprod0 : singleBetWealth X m₀ lam n = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0
    rw [hprod0]
    exact mul_nonneg (optimalWealth_pos hm0 hm1 n).le (Real.exp_pos _).le

/-- Gaussian-integral upper bound on `uniformMixtureWealth` (`Bounded_CR_Appendix.tex:50–53`):
for `V_n > 0`, `W_n^{(1)} ≤ (√(2π) β_u / √V_n) W^*_n`. -/
theorem uniformMixtureWealth_le_sqrt_div_sqrt_intrinsicVariance_mul_optimalWealth
    {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) (hV : 0 < intrinsicVariance X m₀ n) :
    uniformMixtureWealth X m₀ n ≤
      Real.sqrt (2 * Real.pi) * betaHigh m₀ / Real.sqrt (intrinsicVariance X m₀ n) *
        optimalWealth X m₀ n := by
  set p := optimalBet X m₀ n
  set b := betaLow m₀ ^ 2 * intrinsicVariance X m₀ n / 2
  have hbl_pos : 0 < betaLow m₀ := betaLow_pos hm0 hm1
  have hb_pos : 0 < b := by positivity
  have hg_int : Integrable (fun lam : ℝ ↦ optimalWealth X m₀ n * Real.exp (-b * (lam - p) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb_pos).comp_sub_right p).const_mul (optimalWealth X m₀ n)
  have hf_int : IntegrableOn (fun lam : ℝ ↦ singleBetWealth X m₀ lam n) (betInterval m₀) := by
    rw [betInterval_def]
    exact (continuous_singleBetWealth X m₀ n).continuousOn.integrableOn_Icc
  have hmono : ∫ lam in betInterval m₀, singleBetWealth X m₀ lam n ≤
      ∫ lam in betInterval m₀, optimalWealth X m₀ n * Real.exp (-b * (lam - p) ^ 2) := by
    refine setIntegral_mono_on hf_int hg_int.integrableOn measurableSet_Icc fun lam hlam ↦ ?_
    have hexp := singleBetWealth_le_optimalWealth_mul_exp hm0 hm1 hX hlam
    simpa only [b, show -b * (lam - p) ^ 2 =
      -(betaLow m₀ ^ 2 * intrinsicVariance X m₀ n * (lam - p) ^ 2 / 2) by ring] using hexp
  have hle_full : ∫ lam in betInterval m₀, optimalWealth X m₀ n * Real.exp (-b * (lam - p) ^ 2) ≤
      ∫ lam : ℝ, optimalWealth X m₀ n * Real.exp (-b * (lam - p) ^ 2) :=
    setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦
      mul_nonneg (optimalWealth_pos hm0 hm1 n).le (Real.exp_pos _).le)
  have hfull_eq : (∫ lam : ℝ, optimalWealth X m₀ n * Real.exp (-b * (lam - p) ^ 2)) =
      optimalWealth X m₀ n * Real.sqrt (Real.pi / b) := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ Real.exp (-b * u ^ 2)) p,
      integral_gaussian b]
  have hleb_le : lebesgueMixtureWealth X m₀ n ≤ optimalWealth X m₀ n * Real.sqrt (Real.pi / b) := by
    have hleb_eq : lebesgueMixtureWealth X m₀ n =
        ∫ lam in betInterval m₀, singleBetWealth X m₀ lam n := by
      rw [lebesgueMixtureWealth_def, mixtureWealth_def]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_one _
    exact hleb_eq ▸ hmono.trans (hle_full.trans_eq hfull_eq)
  have hunif_le : uniformMixtureWealth X m₀ n ≤
      (betaLow m₀ * betaHigh m₀) * (optimalWealth X m₀ n * Real.sqrt (Real.pi / b)) := by
    rw [uniformMixtureWealth_eq_density_mul_lebesgue, uniformPriorDensity_def,
      ← betaLow_mul_betaHigh m₀]
    exact mul_le_mul_of_nonneg_left hleb_le (mul_pos hbl_pos (betaHigh_pos hm0 hm1)).le
  have hsqrt_eq : Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.pi) / (betaLow m₀ * Real.sqrt (intrinsicVariance X m₀ n)) := by
    have hdiv : Real.pi / b = (2 * Real.pi) / (betaLow m₀ ^ 2 * intrinsicVariance X m₀ n) := by
      dsimp [b]; field_simp
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbl_pos.le]
  rw [hsqrt_eq] at hunif_le
  refine hunif_le.trans_eq ?_
  field_simp [hbl_pos.ne']

/-- Lower bound half of Lemma 3.2:
for `V_n > 0`, `1/2 ln V_n - ln (√(2π) max {m₀, 1 - m₀}) ≤ R_n^{(1)}`. -/
theorem uniformMixture_regret_ge_half_log_intrinsicVariance_sub {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n) :
    (1 / 2 : ℝ) * Real.log (intrinsicVariance X m₀ n) -
        Real.log (Real.sqrt (2 * Real.pi) * betaHigh m₀) ≤
      regret (uniformMixtureWealth X m₀) X m₀ n := by
  have hW_pos : 0 < uniformMixtureWealth X m₀ n := uniformMixtureWealth_pos hm0 hm1 hX
  have hopt_pos : 0 < optimalWealth X m₀ n := optimalWealth_pos hm0 hm1 n
  have hbh_pos : 0 < betaHigh m₀ := betaHigh_pos hm0 hm1
  have hsqrt_V_pos : 0 < Real.sqrt (intrinsicVariance X m₀ n) := Real.sqrt_pos.mpr hV
  have hsqrt_2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hle :=
    uniformMixtureWealth_le_sqrt_div_sqrt_intrinsicVariance_mul_optimalWealth hm0 hm1 hX hV
  have hlog := Real.log_le_log hW_pos hle
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) * betaHigh m₀ := mul_pos hsqrt_2pi_pos hbh_pos
  rw [Real.log_mul (div_pos hc_pos hsqrt_V_pos).ne' hopt_pos.ne',
    Real.log_div hc_pos.ne' hsqrt_V_pos.ne', Real.log_sqrt hV.le] at hlog
  rw [regret_def]
  linarith

/-- Any index with strictly positive `intrinsicVariance` satisfies `1 ≤ n`. -/
theorem one_le_of_intrinsicVariance_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV : 0 < intrinsicVariance X m₀ n) : 1 ≤ n :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hV)

/-- **Lemma 3.2**:
for the uniform mixture wealth `\eqref{eq:mixV}`, every `n ≥ 1` with `V_n > 0`, and every
`[0, 1]`-valued path `X`,
`1/2 ln V_n - ln (√(2π) max {m₀, 1 - m₀}) ≤ R_n^{(1)} ≤ ln (1 + n) + 1`. -/
theorem uniformMixture_regret_bounds_of_intrinsicVariance_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n) :
    (1 / 2 : ℝ) * Real.log (intrinsicVariance X m₀ n) -
        Real.log (Real.sqrt (2 * Real.pi) * betaHigh m₀) ≤
      regret (uniformMixtureWealth X m₀) X m₀ n ∧
    regret (uniformMixtureWealth X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) + 1 :=
  ⟨uniformMixture_regret_ge_half_log_intrinsicVariance_sub hm0 hm1 hX hV,
    uniformMixture_regret_le hm0 hm1 hX⟩

/-- Concrete non-vacuity witness for Lemma 3.2: `m₀ = 1/2`, `n = 1`,
and `X ≡ 1` jointly satisfy `0 < m₀ < 1`, `1 ≤ n`, `X_i ∈ [0, 1]`, `V_n = 1/4 > 0`, and the
two-sided regret inequality `\eqref{eq:coverlower}`. -/
theorem exists_nontrivial_coverLower_example :
    ∃ (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ), 0 < m₀ ∧ m₀ < 1 ∧ 1 ≤ n ∧
      (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < intrinsicVariance X m₀ n ∧
      (1 / 2 : ℝ) * Real.log (intrinsicVariance X m₀ n) -
          Real.log (Real.sqrt (2 * Real.pi) * betaHigh m₀) ≤
        regret (uniformMixtureWealth X m₀) X m₀ n ∧
      regret (uniformMixtureWealth X m₀) X m₀ n ≤ Real.log (1 + (n : ℝ)) + 1 := by
  have hV : 0 < intrinsicVariance (fun _ ↦ (1 : ℝ)) (1 / 2) 1 := by
    simp [intrinsicVariance_def]; norm_num
  exact ⟨fun _ ↦ 1, 1 / 2, 1, by norm_num, by norm_num, one_le_of_intrinsicVariance_pos hV,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, hV,
    uniformMixture_regret_bounds_of_intrinsicVariance_pos (by norm_num) (by norm_num)
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hV⟩

end CoverLowerBound

end Papers.arxiv_2604_20172
