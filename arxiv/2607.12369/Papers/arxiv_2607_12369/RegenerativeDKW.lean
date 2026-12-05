module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12369.RegenerativeExcursionTail
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Regenerative Talagrand and Dvoretzky–Kiefer–Wolfowitz Concentration

Formalizes Lemma 9, Theorem 1,
Corollary 1, the uniform Kolmogorov–Smirnov regenerative DKW inequality,
and the piecewise-stationary subblock deviation tail bound for Banerjee, Lei, and Mehrotra,
*"Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering"*
(`arXiv:2607.12369v1`), under standard Lean axioms.

## Main declarations

- `lemma_talagrand`: universal-constant regenerative excursion Talagrand tail inequality for the
  rational half-interval sum discrepancy `ratHalfIntervalSumDiscrepancy`.
- `monotoneStepSumDiscrepancy_dkw_uniform`: uniform sub-Gaussian DKW tail bound for any countable
  monotone `[0, 1]`-valued family under a stationary regenerating Markov chain with uniform
  exponential regeneration-time bounds `(lamMin, M)`.
- `theorem_dkw_regenerative_uniform`, `theorem_dkw_regenerative`: uniform and single-chain
  regenerative DKW inequalities for `halfIntervalDiscrepancy`.
- `theorem_ks_dkw_regenerative_uniform`: uniform regenerative DKW inequality for the whole-line
  Kolmogorov–Smirnov distance `kolmogorovSmirnovDist`.
- `markovChainLaw_const_eq_infinitePi`, `corollary_dkw_iid`, `corollary_ks_dkw_iid`: universal
  constant i.i.d. DKW corollaries on `Measure.infinitePi`.
- `subblockTail_of_isMultiChangeRegenerative`: uniform subblock empirical `L²` CDF deviation tail
  bound under `IsMultiChangeRegenerative`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Elementary Logarithmic Helpers and Lemma 9 (`lemma_talagrand`) -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (hp.trans_le (by linarith))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)

private lemma log_cube_le_twenty_seven_mul {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 3 ≤ 27 * x := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hu : Real.log x / 3 ≤ Real.exp (Real.log x / 3) := by
    linarith [Real.add_one_le_exp (Real.log x / 3)]
  have hpow : (Real.log x / 3) ^ 3 ≤ x :=
    (pow_le_pow_left₀ (by positivity) hu 3).trans_eq (by
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (Real.log x / 3) = Real.log x by ring,
        Real.exp_log hx0])
  nlinarith

private lemma log_sq_le_six_sqrt_mul_log {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 6 * √(x * Real.log x) := by
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hcube := log_cube_le_twenty_seven_mul hx
  have hsq : (Real.log x ^ 2) ^ 2 ≤ (6 * √(x * Real.log x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx0 hL0)]
    have h4 : (Real.log x ^ 2) ^ 2 = Real.log x * Real.log x ^ 3 := by ring
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left hcube hL0]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Regenerative excursion Talagrand concentration inequality for the countable rational
half-interval empirical sum discrepancy `ratHalfIntervalSumDiscrepancy` on `ℝ`, with a universal
constant `c > 4 * Real.exp 1`. -/
theorem lemma_talagrand :
    ∃ c : ℝ, 4 * Real.exp 1 < c ∧
      ∀ {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {C : Set ℝ} {hC : MeasurableSet C}
        {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure ℝ}
        {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
        {π : Measure ℝ} [IsProbabilityMeasure π],
        κ.Invariant π →
        IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam →
        ∀ (n : ℕ) {κ_ρ : ℝ},
          √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ →
          ∀ {t : ℝ}, 0 < t →
            let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
            (markovChainLaw π κ).real
              {Y | t + c * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam c n κ_ρ <
                ratHalfIntervalSumDiscrepancy n Y π} ≤
              Real.exp (-(∫ ω, regenCycleReal ω ∂Pa) / c *
                min (t ^ 2 / ((n : ℝ) * ∫ ω, regenCycleReal ω ^ 2 ∂Pa))
                  (t / (regenOrliczMax κ hC δ hδ1 Ψ hmin π ^ 3 * Real.log (n : ℝ)))) := by
  refine ⟨talagrandConst, four_mul_exp_one_lt_talagrandConst, ?_⟩
  intro κ _ C hC δ hδ1 Ψ hmin lam π _ hinv hreg n κ_ρ hκ_ρ t ht
  exact ratHalfIntervalSumDiscrepancy_talagrand_tail hinv hreg n hκ_ρ ht

/-! ### 2. Uniform Regenerative DKW Concentration -/

private def dkwK0 (lamMin Mpos : ℝ) : ℝ :=
  √(2 * Mpos / lamMin ^ 2) + 2 / lamMin + 1

private def dkwB1 (lamMin Mpos : ℝ) : ℝ :=
  2 / lamMin + 2 * dkwK0 lamMin Mpos

private def dkwRConst (lamMin Mpos : ℝ) : ℝ :=
  2 * (Mpos / lamMin + 2 * max (2 * Mpos / lamMin) 2 / lamMin) +
    talagrandConst * (6 * dkwB1 lamMin Mpos * (2 * dkwB1 lamMin Mpos + 1) +
      √((2 * Mpos / lamMin ^ 2) * (2 * dkwB1 lamMin Mpos + 1))) +
    2 * Mpos / lamMin

private lemma dkwRConst_pos {lamMin Mpos : ℝ} (hlamMin : 0 < lamMin) (hMpos : 0 < Mpos) :
    0 < dkwRConst lamMin Mpos := by
  have hκ₀ : 0 < talagrandConst := by rw [talagrandConst_def]; norm_num
  have hK₀ : 0 < dkwK0 lamMin Mpos := by dsimp only [dkwK0]; positivity
  have hB₁ : 0 < dkwB1 lamMin Mpos := by dsimp only [dkwB1]; positivity
  dsimp only [dkwRConst]
  positivity

private lemma regenRademacherBound_le_const_sqrt {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C}
    {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ}
    {lam lamMin Mpos : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam)
    (hlamMin : 0 < lamMin) (hMpos_ge1 : 1 ≤ Mpos) (hlam_le : lamMin ≤ lam)
    (hM : ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ Mpos)
    {n : ℕ} (hn2 : 2 ≤ n) :
    let κ_ρ : ℝ := (2 / lamMin) * Real.log (n : ℝ) + dkwK0 lamMin Mpos
    √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ ∧
      talagrandConst * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ ≤
        talagrandConst * dkwRConst lamMin Mpos * √((n : ℝ) * Real.log (n : ℝ)) := by
  intro κ_ρ
  have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one hMpos_ge1
  have hκ₀_pos : 0 < talagrandConst := by rw [talagrandConst_def]; norm_num
  have hK₀_pos : 0 < dkwK0 lamMin Mpos := by dsimp only [dkwK0]; positivity
  have hB₁_pos : 0 < dkwB1 lamMin Mpos := by dsimp only [dkwB1]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  set L := Real.log (n : ℝ)
  have hL_ge_half : (1 / 2 : ℝ) ≤ L := half_le_log_two.trans (Real.log_le_log zero_lt_two hn_ge2)
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge_half
  have h1_le_2L : 1 ≤ 2 * L := by linarith
  have h1_le_sqrt_nL : 1 ≤ √((n : ℝ) * L) := Real.one_le_sqrt.mpr (by nlinarith)
  set Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
  set P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π
  set E₁ := ∫ ω, regenCycleReal ω ∂Pa
  set E₂ := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
  set E₀ := ∫ ω, regenCycleReal ω ∂P₀
  set κLam := regenKappaLambda κ hC δ hδ1 Ψ hmin lam
  obtain ⟨_, hκLam_le, hE1_le, hE2_le, hE0_le, _⟩ :=
    uniform_regen_bounds_of_invariant hinv hreg hlamMin hlam_le hM
  obtain ⟨_, _, _, hE2_ge1, _, _, _⟩ := integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  have hσ_ge1 : 1 ≤ √E₂ := Real.one_le_sqrt.mpr hE2_ge1
  have hσ_pos : 0 < √E₂ := lt_of_lt_of_le zero_lt_one hσ_ge1
  have hκ_ρ_gt : √E₂ < κ_ρ := by
    have hσ_le : √E₂ ≤ √(2 * Mpos / lamMin ^ 2) := Real.sqrt_le_sqrt hE2_le
    dsimp only [κ_ρ, dkwK0]
    nlinarith [div_pos zero_lt_two hlamMin, hL_pos]
  refine ⟨hκ_ρ_gt, ?_⟩
  have hκ_ρ_pos : 0 < κ_ρ := lt_trans hσ_pos hκ_ρ_gt
  set B₁ := dkwB1 lamMin Mpos
  have hκ_ρ_le : κ_ρ ≤ B₁ * L := by
    dsimp only [κ_ρ, B₁, dkwB1]
    nlinarith [mul_le_mul_of_nonneg_left h1_le_2L hK₀_pos.le]
  have hlog_ratio_le : Real.log (κ_ρ / √E₂) ≤ (2 * B₁ + 1) * L := by
    have hrat_pos : 0 < κ_ρ / √E₂ := div_pos hκ_ρ_pos hσ_pos
    have hrat_le : κ_ρ / √E₂ ≤ B₁ * L := (div_le_self hκ_ρ_pos.le hσ_ge1).trans hκ_ρ_le
    have h1' : Real.log (κ_ρ / √E₂) ≤ Real.log (B₁ * L) := Real.log_le_log hrat_pos hrat_le
    rw [Real.log_mul hB₁_pos.ne' hL_pos.ne'] at h1'
    have hlogB : Real.log B₁ ≤ B₁ := by linarith [Real.log_le_sub_one_of_pos hB₁_pos]
    have hlogL : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
    nlinarith [mul_le_mul_of_nonneg_left h1_le_2L hB₁_pos.le]
  have hlog_ratio_nn : 0 ≤ Real.log (κ_ρ / √E₂) :=
    Real.log_nonneg ((one_le_div hσ_pos).mpr hκ_ρ_gt.le)
  have hterm1 : κ_ρ * Real.log (κ_ρ / √E₂) ≤ 6 * B₁ * (2 * B₁ + 1) * √((n : ℝ) * L) := by
    have hmul : κ_ρ * Real.log (κ_ρ / √E₂) ≤ B₁ * (2 * B₁ + 1) * L ^ 2 := by
      calc κ_ρ * Real.log (κ_ρ / √E₂)
          ≤ (B₁ * L) * ((2 * B₁ + 1) * L) :=
            mul_le_mul hκ_ρ_le hlog_ratio_le hlog_ratio_nn (by positivity)
        _ = B₁ * (2 * B₁ + 1) * L ^ 2 := by ring
    have hc_nn : 0 ≤ B₁ * (2 * B₁ + 1) := by positivity
    exact (hmul.trans
      (mul_le_mul_of_nonneg_left (log_sq_le_six_sqrt_mul_log hn_ge1) hc_nn)).trans_eq (by ring)
  have hterm2 : √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)) ≤
      √((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1)) * √((n : ℝ) * L) := by
    have hrad : (n : ℝ) * E₂ * Real.log (κ_ρ / √E₂) ≤
        ((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1)) * ((n : ℝ) * L) := by
      have h1' : (n : ℝ) * E₂ ≤ (n : ℝ) * (2 * Mpos / lamMin ^ 2) :=
        mul_le_mul_of_nonneg_left hE2_le hn_pos.le
      calc (n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)
          ≤ ((n : ℝ) * (2 * Mpos / lamMin ^ 2)) * ((2 * B₁ + 1) * L) :=
            mul_le_mul h1' hlog_ratio_le hlog_ratio_nn (by positivity)
        _ = ((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1)) * ((n : ℝ) * L) := by ring
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_mul (by positivity) _)
  have hterm3 : (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam ≤
      (2 * Mpos / lamMin) * √((n : ℝ) * L) := by
    have harg : -κ_ρ * lam / 2 ≤ -L := by
      have hlam_mul : κ_ρ * lamMin ≤ κ_ρ * lam := mul_le_mul_of_nonneg_left hlam_le hκ_ρ_pos.le
      have hmin_ge : 2 * L ≤ κ_ρ * lamMin := by
        dsimp only [κ_ρ]
        have h1' : (2 / lamMin) * L * lamMin = 2 * L := by field_simp [hlamMin.ne']
        nlinarith [mul_pos hK₀_pos hlamMin]
      linarith
    have hexp_le : Real.exp (-κ_ρ * lam / 2) ≤ (n : ℝ)⁻¹ :=
      (Real.exp_le_exp.mpr harg).trans_eq (by rw [Real.exp_neg, Real.exp_log hn_pos])
    have hκLam_nn : 0 ≤ κLam := by linarith [hreg.2.2.2.2]
    have hmul_le : (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam ≤ κLam := by
      calc (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam
          ≤ (n : ℝ) * (n : ℝ)⁻¹ * κLam :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hn_pos.le) hκLam_nn
        _ = κLam := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact (hmul_le.trans hκLam_le).trans (le_mul_of_one_le_right (by positivity) h1_le_sqrt_nL)
  have hbase : 2 * (E₁ + E₀) ≤
      2 * (Mpos / lamMin + 2 * max (2 * Mpos / lamMin) 2 / lamMin) * √((n : ℝ) * L) :=
    (by linarith : 2 * (E₁ + E₀) ≤
        2 * (Mpos / lamMin + 2 * max (2 * Mpos / lamMin) 2 / lamMin)).trans
      (le_mul_of_one_le_right (by positivity) h1_le_sqrt_nL)
  have hmid : talagrandConst *
        (κ_ρ * Real.log (κ_ρ / √E₂) + √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂))) ≤
      talagrandConst * (6 * B₁ * (2 * B₁ + 1) + √((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1))) *
        √((n : ℝ) * L) := by
    calc talagrandConst * (κ_ρ * Real.log (κ_ρ / √E₂) + √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)))
        ≤ talagrandConst * (6 * B₁ * (2 * B₁ + 1) * √((n : ℝ) * L) +
            √((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1)) * √((n : ℝ) * L)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hκ₀_pos.le
      _ = talagrandConst * (6 * B₁ * (2 * B₁ + 1) + √((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1))) *
            √((n : ℝ) * L) := by ring
  have hrb : regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ ≤
      dkwRConst lamMin Mpos * √((n : ℝ) * L) := by
    rw [regenRademacherBound_def]
    calc 2 * (E₁ + E₀) +
            talagrandConst *
              (κ_ρ * Real.log (κ_ρ / √E₂) + √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂))) +
            (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam
        ≤ 2 * (Mpos / lamMin + 2 * max (2 * Mpos / lamMin) 2 / lamMin) * √((n : ℝ) * L) +
            talagrandConst * (6 * B₁ * (2 * B₁ + 1) + √((2 * Mpos / lamMin ^ 2) * (2 * B₁ + 1))) *
              √((n : ℝ) * L) +
            (2 * Mpos / lamMin) * √((n : ℝ) * L) := add_le_add (add_le_add hbase hmid) hterm3
      _ = dkwRConst lamMin Mpos * √((n : ℝ) * L) := by dsimp only [dkwRConst, B₁]; ring
  calc talagrandConst * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ
      ≤ talagrandConst * (dkwRConst lamMin Mpos * √((n : ℝ) * L)) :=
        mul_le_mul_of_nonneg_left hrb hκ₀_pos.le
    _ = talagrandConst * dkwRConst lamMin Mpos * √((n : ℝ) * L) := by ring

private lemma talagrand_exp_le_dkw_exp {n_r L t E₁ E₂ E2_max ρ_o ρ_max κ₀ : ℝ}
    (hn_pos : 0 < n_r) (h1_le_2L : 1 ≤ 2 * L) (ht_pos : 0 < t) (ht_lt1 : t < 1)
    (hE1_ge1 : 1 ≤ E₁) (hE2_pos : 0 < E₂) (hE2_le : E₂ ≤ E2_max)
    (hρ_pos : 0 < ρ_o) (hρ_le : ρ_o ≤ ρ_max) (hκ₀_pos : 0 < κ₀) :
    let t' := n_r * t / 2
    let C₂ := (1 / κ₀) * min (1 / (8 * E2_max)) (1 / (2 * ρ_max ^ 3))
    Real.exp (-E₁ / κ₀ * min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L))) ≤
      Real.exp (-C₂ * n_r * t ^ 2 / L) := by
  intro t' C₂
  have hL_pos : 0 < L := by linarith
  have hE2_max_pos : 0 < E2_max := lt_of_lt_of_le hE2_pos hE2_le
  have hρ_max_pos : 0 < ρ_max := lt_of_lt_of_le hρ_pos hρ_le
  have hmin1 : (1 / (8 * E2_max)) * (n_r * t ^ 2 / L) ≤ t' ^ 2 / (n_r * E₂) := by
    have hrew : t' ^ 2 / (n_r * E₂) = n_r * t ^ 2 / (4 * E₂) := by
      dsimp only [t']; field_simp [hn_pos.ne', hE2_pos.ne']; ring
    rw [hrew]
    have h1' : n_r * t ^ 2 / (4 * E2_max) ≤ n_r * t ^ 2 / (4 * E₂) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2' : (1 / (8 * E2_max)) * (n_r * t ^ 2 / L) ≤ n_r * t ^ 2 / (4 * E2_max) := by
      rw [show (1 / (8 * E2_max)) * (n_r * t ^ 2 / L) =
        (n_r * t ^ 2 / (4 * E2_max)) * (1 / (2 * L)) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h1_le_2L)
    exact h2'.trans h1'
  have hmin2 : (1 / (2 * ρ_max ^ 3)) * (n_r * t ^ 2 / L) ≤ t' / (ρ_o ^ 3 * L) := by
    have hrew : t' / (ρ_o ^ 3 * L) = n_r * t / (2 * ρ_o ^ 3 * L) := by
      dsimp only [t']; ring
    rw [hrew, show (1 / (2 * ρ_max ^ 3)) * (n_r * t ^ 2 / L) =
      n_r * t ^ 2 / (2 * ρ_max ^ 3 * L) by ring]
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    have hρ3 : ρ_o ^ 3 ≤ ρ_max ^ 3 := pow_le_pow_left₀ hρ_pos.le hρ_le 3
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht2_le_t hn_pos.le)
      (by positivity) (by nlinarith)
  have hmin_ge : min (1 / (8 * E2_max)) (1 / (2 * ρ_max ^ 3)) * (n_r * t ^ 2 / L) ≤
      min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L)) :=
    le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hmin1)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hmin2)
  have hmin_nn : 0 ≤ min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L)) :=
    le_min (by positivity) (by positivity)
  refine Real.exp_le_exp.mpr ?_
  have h1' : (1 / κ₀) * min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L)) ≤
      (E₁ / κ₀) * min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE1_ge1 hκ₀_pos.le) hmin_nn
  have h2' : C₂ * (n_r * t ^ 2 / L) ≤
      (1 / κ₀) * min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L)) := by
    dsimp only [C₂]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmin_ge (by positivity)
  have h3' : -E₁ / κ₀ * min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L)) =
      -((E₁ / κ₀) * min (t' ^ 2 / (n_r * E₂)) (t' / (ρ_o ^ 3 * L))) := by ring
  have h4' : -C₂ * n_r * t ^ 2 / L = -(C₂ * (n_r * t ^ 2 / L)) := by ring
  linarith

/-- Uniform sub-Gaussian regenerative Dvoretzky–Kiefer–Wolfowitz concentration inequality for any
countable linearly ordered monotone `[0, 1]`-valued measurable function class under a stationary
regenerating Markov chain with uniform exponential-moment parameters `(lamMin, M)`. -/
theorem monotoneStepSumDiscrepancy_dkw_uniform {lamMin M : ℝ} (hlamMin : 0 < lamMin) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {E ι : Type*} [MeasurableSpace E] [Countable ι] [Nonempty ι] [LinearOrder ι]
        {φ : ι → E → ℝ}, (∀ q, Measurable (φ q)) → (∀ q x, 0 ≤ φ q x) → (∀ q x, φ q x ≤ 1) →
        (∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x) →
        ∀ {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C}
          {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E}
          {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
          {π : Measure E} [IsProbabilityMeasure π],
          κ.Invariant π →
          IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam →
          lamMin ≤ lam →
          ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ M →
          ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 < t →
            (markovChainLaw π κ).real
              {Y | (n : ℝ) * t < monotoneStepSumDiscrepancy φ n Y π} ≤
              C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  let Mpos : ℝ := max M 1
  have hMpos_ge1 : 1 ≤ Mpos := le_max_right M 1
  have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one hMpos_ge1
  have hκ₀_pos : 0 < talagrandConst := by rw [talagrandConst_def]; norm_num
  let E2_max : ℝ := 2 * Mpos / lamMin ^ 2
  let ρ_max : ℝ := max (2 * max (2 * Mpos / lamMin) 2 / lamMin) (max Mpos 2 / lamMin)
  have hE2_max_pos : 0 < E2_max := by positivity
  have hρ_max_pos : 0 < ρ_max :=
    lt_of_lt_of_le (by positivity : 0 < max Mpos 2 / lamMin) (le_max_right _ _)
  let A : ℝ := talagrandConst * dkwRConst lamMin Mpos
  have hA_pos : 0 < A := mul_pos hκ₀_pos (dkwRConst_pos hlamMin hMpos)
  let C₂ : ℝ := (1 / talagrandConst) * min (1 / (8 * E2_max)) (1 / (2 * ρ_max ^ 3))
  have hC₂_pos : 0 < C₂ := mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  let C₁ : ℝ := Real.exp (4 * C₂ * A ^ 2)
  have hC₁_ge1 : 1 ≤ C₁ := Real.one_le_exp (by positivity)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, ?_⟩
  intro E ι _ _ _ _ φ hφ h0 h1 hmono κ _ C hC δ hδ1 Ψ hmin lam π _ hinv hreg hlam_le hM n hn2 t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set L := Real.log (n : ℝ)
  have hL_ge_half : (1 / 2 : ℝ) ≤ L := half_le_log_two.trans (Real.log_le_log zero_lt_two hn_ge2)
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge_half
  have h1_le_2L : 1 ≤ 2 * L := by linarith
  rcases le_or_gt 1 t with ht1 | ht_lt1
  · have hemp : {Y : ℕ → E | (n : ℝ) * t < monotoneStepSumDiscrepancy φ n Y π} = ∅ := by
      ext Y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (monotoneStepSumDiscrepancy_le hφ h0 h1 n Y π).trans (by nlinarith)
    rw [hemp, measureReal_empty]
    positivity
  rcases le_or_gt t (2 * A * √(L / (n : ℝ))) with ht_small | ht_large
  · have ht2 : t ^ 2 ≤ 4 * A ^ 2 * (L / (n : ℝ)) := by
      have hsq := pow_le_pow_left₀ ht.le ht_small 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hquad : (n : ℝ) * t ^ 2 / L ≤ 4 * A ^ 2 := by
      rw [div_le_iff₀ hL_pos]
      have hmul := mul_le_mul_of_nonneg_left ht2 hn_pos.le
      have hsimp : (n : ℝ) * (4 * A ^ 2 * (L / (n : ℝ))) = 4 * A ^ 2 * L := by
        field_simp [hn_pos.ne']
      linarith
    have hexp_ge1 : 1 ≤ C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / L) := by
      dsimp only [C₁]
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hrew : -C₂ * (n : ℝ) * t ^ 2 / L = -(C₂ * ((n : ℝ) * t ^ 2 / L)) := by ring
      rw [hrew]
      nlinarith [mul_le_mul_of_nonneg_left hquad hC₂_pos.le]
    exact measureReal_le_one.trans hexp_ge1
  have hM_le_Mpos : ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ Mpos :=
    hM.trans (le_max_left M 1)
  obtain ⟨hκ_ρ_gt, hR_le⟩ :=
    regenRademacherBound_le_const_sqrt hinv hreg hlamMin hMpos_ge1 hlam_le hM_le_Mpos hn2
  obtain ⟨_, _, _, hE2_le, _, hρ_le⟩ :=
    uniform_regen_bounds_of_invariant hinv hreg hlamMin hlam_le hM_le_Mpos
  obtain ⟨_, _, hE1_ge1, hE2_ge1, _, _, _⟩ :=
    integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  obtain ⟨hmA, _⟩ := memOrliczPsi_regenCycleReal_splitAtomLaw hreg
  have hρ_pos : 0 < regenOrliczMax κ hC δ hδ1 Ψ hmin π :=
    lt_trans zero_lt_one
      ((inv_log_two_le_psiOrliczNorm_regenCycleReal hreg.2.2.1 hmA).2.trans_le (le_max_right _ _))
  let κ_ρ : ℝ := (2 / lamMin) * L + dkwK0 lamMin Mpos
  set t' : ℝ := (n : ℝ) * t / 2
  have ht'_pos : 0 < t' := by positivity
  have hshift_lt : t' + talagrandConst *
      regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ < (n : ℝ) * t := by
    have hsqrt_id : (n : ℝ) * √(L / (n : ℝ)) = √((n : ℝ) * L) := by
      have hsq : ((n : ℝ) * √(L / (n : ℝ))) ^ 2 = (√((n : ℝ) * L)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hn_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hA_lt : A * √((n : ℝ) * L) < t' := by
      have h1' : (n : ℝ) * (2 * A * √(L / (n : ℝ))) < (n : ℝ) * t :=
        mul_lt_mul_of_pos_left ht_large hn_pos
      have h2' : (n : ℝ) * (2 * A * √(L / (n : ℝ))) = 2 * (A * √((n : ℝ) * L)) := by
        rw [← hsqrt_id]; ring
      dsimp only [t']; linarith
    have hadd : t' + talagrandConst *
        regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ ≤
        t' + A * √((n : ℝ) * L) := add_le_add le_rfl hR_le
    exact lt_of_le_of_lt hadd (by dsimp only [t'] at hA_lt ⊢; linarith)
  have hsub : {Y : ℕ → E | (n : ℝ) * t < monotoneStepSumDiscrepancy φ n Y π} ⊆
      {Y : ℕ → E | t' + talagrandConst *
        regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ <
        monotoneStepSumDiscrepancy φ n Y π} := fun Y hY ↦ lt_trans hshift_lt hY
  have htail := monotoneStepSumDiscrepancy_talagrand_tail hφ h0 h1 hmono hinv hreg n hκ_ρ_gt ht'_pos
  have hexp := talagrand_exp_le_dkw_exp hn_pos h1_le_2L ht ht_lt1 hE1_ge1
    (lt_of_lt_of_le zero_lt_one hE2_ge1) hE2_le hρ_pos hρ_le hκ₀_pos
  exact (measureReal_mono hsub).trans
    (htail.trans (hexp.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hC₁_ge1)))

private lemma monotoneStepSumDiscrepancy_eq {ι E : Type*} [MeasurableSpace E] (φ : ι → E → ℝ)
    (n : ℕ) (Y : ℕ → E) (π : Measure E) :
    monotoneStepSumDiscrepancy φ n Y π =
      ⨆ q : ι, |∑ i ∈ Finset.range n, (φ q (Y i) - ∫ y, φ q y ∂π)| :=
  rfl

/-- Uniform regenerative Dvoretzky–Kiefer–Wolfowitz concentration inequality for
`halfIntervalDiscrepancy` with constants depending only on `(lamMin, M)`. -/
theorem theorem_dkw_regenerative_uniform {lamMin M : ℝ} (hlamMin : 0 < lamMin) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {C : Set ℝ} {hC : MeasurableSet C}
        {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure ℝ}
        {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
        {π : Measure ℝ} [IsProbabilityMeasure π],
        κ.Invariant π →
        IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam →
        lamMin ≤ lam →
        ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ M →
        ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 < t →
          (markovChainLaw π κ).real {Y | t < halfIntervalDiscrepancy n Y π} ≤
            C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := monotoneStepSumDiscrepancy_dkw_uniform hlamMin (M := M)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro κ _ C hC δ hδ1 Ψ hmin lam π _ hinv hreg hlam_le hM n hn2 t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : UnitRat → ℝ → ℝ := fun q ↦ halfIntervalInd (q.1 : ℝ)
  have hφ_meas : ∀ q : UnitRat, Measurable (φ q) := fun q ↦ measurable_halfIntervalInd (q.1 : ℝ)
  have heq : {Y : ℕ → ℝ | t < halfIntervalDiscrepancy n Y π} =
      {Y : ℕ → ℝ | (n : ℝ) * t < monotoneStepSumDiscrepancy φ n Y π} := by
    ext Y
    simp only [mem_ofPred_eq]
    rw [← mul_lt_mul_iff_right₀ hn_pos,
      mul_halfIntervalDiscrepancy_eq_ratHalfIntervalSumDiscrepancy n Y π,
      ratHalfIntervalSumDiscrepancy_def, monotoneStepSumDiscrepancy_eq]
  rw [heq]
  exact hbound (φ := φ) hφ_meas
    (fun q x ↦ halfIntervalInd_nonneg (q.1 : ℝ) x)
    (fun q x ↦ halfIntervalInd_le_one (q.1 : ℝ) x)
    (fun q₁ q₂ hq x ↦ by
      dsimp only [φ]
      simp only [halfIntervalInd_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 (lt_of_lt_of_le h1 (Rat.cast_le.mpr hq))).elim
      · exact zero_le_one
      · exact le_rfl)
    hinv hreg hlam_le hM hn2 ht

/-- Regenerative Dvoretzky–Kiefer–Wolfowitz concentration inequality for a stationary
regenerating Markov chain on `ℝ`. -/
theorem theorem_dkw_regenerative {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {C : Set ℝ}
    {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure ℝ}
    {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
    {π : Measure ℝ} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
        (markovChainLaw π κ).real {Y | t < halfIntervalDiscrepancy n Y π} ≤
          C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := theorem_dkw_regenerative_uniform hreg.2.1
    (M := ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin)
  exact ⟨C₁, C₂, hC₁, hC₂, fun n hn2 t ht ↦ hbound hinv hreg le_rfl le_rfl hn2 ht⟩

/-- Uniform regenerative Dvoretzky–Kiefer–Wolfowitz concentration inequality for the whole-line
Kolmogorov–Smirnov distance `kolmogorovSmirnovDist` of empirical distributions, with constants
depending only on `(lamMin, M)`. -/
theorem theorem_ks_dkw_regenerative_uniform {lamMin M : ℝ} (hlamMin : 0 < lamMin) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {C : Set ℝ} {hC : MeasurableSet C}
        {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure ℝ}
        {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
        {π : Measure ℝ} [IsProbabilityMeasure π],
        κ.Invariant π →
        IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam →
        lamMin ≤ lam →
        ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ M →
        ∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ {t : ℝ}, 0 < t →
          (markovChainLaw π κ).real
            {Y | t < kolmogorovSmirnovDist
              (empiricalMeasureOfFintype (fun i : Fin n ↦ Y i.1) : Measure ℝ) π} ≤
            C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := monotoneStepSumDiscrepancy_dkw_uniform hlamMin (M := M)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro κ _ C hC δ hδ1 Ψ hmin lam π _ hinv hreg hlam_le hM n _ hn2 t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : ℚ → ℝ → ℝ := fun q x ↦ if x ≤ (q : ℝ) then (1 : ℝ) else 0
  have hφ_eq (q : ℚ) : φ q = (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) := by
    ext x; dsimp only [φ]; by_cases hx : x ≤ (q : ℝ) <;> simp [hx]
  have hφ_meas (q : ℚ) : Measurable (φ q) := by
    rw [hφ_eq q]; exact measurable_const.indicator measurableSet_Iic
  have hφ_int (q : ℚ) : ∫ y, φ q y ∂π = cdf π (q : ℝ) := by
    rw [hφ_eq q, Pi.one_def, integral_indicator_const 1 measurableSet_Iic, smul_eq_mul, mul_one,
      cdf_eq_real]
  have heq : {Y : ℕ → ℝ | t < kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i : Fin n ↦ Y i.1) : Measure ℝ) π} =
      {Y : ℕ → ℝ | (n : ℝ) * t < monotoneStepSumDiscrepancy φ n Y π} := by
    ext Y
    simp only [mem_ofPred_eq]
    rw [← mul_lt_mul_iff_right₀ hn_pos, mul_kolmogorovSmirnovDist_eq_ratCdfSumDiscrepancy n Y π,
      ratCdfSumDiscrepancy_def, monotoneStepSumDiscrepancy_eq]
    simp_rw [hφ_int]
    rfl
  rw [heq]
  exact hbound (φ := φ) hφ_meas (fun q x ↦ by dsimp only [φ]; split_ifs <;> norm_num)
    (fun q x ↦ by dsimp only [φ]; split_ifs <;> norm_num)
    (fun q₁ q₂ hq x ↦ by
      dsimp only [φ]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 (h1.trans (Rat.cast_le.mpr hq))).elim
      · exact zero_le_one
      · exact le_rfl)
    hinv hreg hlam_le hM hn2 ht

/-! ### 3. Universal-Constant i.i.d. Corollaries -/

/-- The Markov chain law of the constant kernel `Kernel.const E π` started from `π` equals the
i.i.d. infinite product measure `Measure.infinitePi (fun _ : ℕ ↦ π)`. -/
theorem markovChainLaw_const_eq_infinitePi {E : Type*} [MeasurableSpace E] (π : Measure E)
    [IsProbabilityMeasure π] :
    markovChainLaw π (Kernel.const E π) = Measure.infinitePi fun _ : ℕ ↦ π := by
  symm
  refine Measure.eq_markovChainLaw π _ (Measure.infinitePi_map_eval (fun _ : ℕ ↦ π) 0) fun k ↦ ?_
  let P_inf : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ π
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ π)
    (e := (Fin.val : Fin (k + 1) → ℕ)) (g := fun _ : Unit ↦ k + 1)
    (Function.injective_of_subsingleton _)
    (Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨_, hu⟩ ↦ by dsimp at hi hu; omega)
  have hlhs : P_inf.map (fun x : ℕ → E ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1))) =
      (P_inf.map (fun x ↦ (fun i : Fin (k + 1) ↦ x i.1, fun _ : Unit ↦ x (k + 1)))).map
        (Prod.map id fun f ↦ f ()) := by
    rw [Measure.map_map (measurable_id.prodMap (measurable_pi_apply ())) (by fun_prop)]
    rfl
  have hco : (Kernel.const E π).comap (fun w : Fin (k + 1) → E ↦ w (Fin.last k))
      (measurable_pi_apply (Fin.last k)) = Kernel.const (Fin (k + 1) → E) π := by
    ext; simp
  rw [hlhs, hpair, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()),
    Measure.map_id, Measure.infinitePi_map_eval (fun _ : Unit ↦ π) (), hco, Measure.compProd_const]

private lemma const_kernel_regenerative_unit (π : Measure ℝ) [IsProbabilityMeasure π] :
    ∃ (hmin : IsSmallSetDoeblinMinorized (Kernel.const ℝ π) Set.univ 1 π),
      (Kernel.const ℝ π).Invariant π ∧
      IsRegenerativeExpMoment (Kernel.const ℝ π) MeasurableSet.univ 1 le_rfl π hmin 1 ∧
      ∫ ω, Real.exp (1 * regenCycleReal ω)
        ∂splitAtomLaw (Kernel.const ℝ π) MeasurableSet.univ 1 le_rfl π hmin ≤ Real.exp 1 := by
  have hmin : IsSmallSetDoeblinMinorized (Kernel.const ℝ π) Set.univ 1 π :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, fun _ _ _ _ ↦ by simp⟩
  have hacc : IsAccessibleSmallSetMinorized (Kernel.const ℝ π) 1 Set.univ 1 π :=
    isAccessibleSmallSetMinorized_iff.mpr ⟨zero_lt_one, zero_lt_one, MeasurableSet.univ,
      by simpa only [pow_one] using hmin, fun _ ↦ ⟨1, by simp⟩⟩
  have _ := isMarkovKernel_nummelinSplitKernel (Kernel.const ℝ π) MeasurableSet.univ hmin le_rfl
  have _ := isProbabilityMeasure_nummelinLiftMeasure π MeasurableSet.univ zero_le_one le_rfl
  let Patom := splitAtomLaw (Kernel.const ℝ π) MeasurableSet.univ 1 le_rfl π hmin
  have _ : IsProbabilityMeasure Patom := by
    change IsProbabilityMeasure (markovChainLaw _ _); infer_instance
  have hatom : Patom {ω | (ω 0).2 = true} = 1 := by
    rw [show {ω : ℕ → ℝ × Bool | (ω 0).2 = true} =
          (fun ω : ℕ → ℝ × Bool ↦ ω 0) ⁻¹' (Set.univ ×ˢ ({true} : Set Bool)) by ext ω; simp,
      show Patom = markovChainLaw (nummelinLiftMeasure π MeasurableSet.univ 1) _ from rfl,
      ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ × Bool) 0)
        (MeasurableSet.univ.prod (measurableSet_singleton true)),
      markovChainLaw_map_eval_zero, nummelinLiftMeasure_atom, ENNReal.ofReal_one, measure_univ,
      mul_one]
  have hhit0 (ω : ℕ → ℝ × Bool) (hω : (ω 0).2 = true) : splitRegenTime ω = 1 := by
    have hh : hittingAfter (fun m (w : ℕ → ℝ × Bool) ↦ (w m).2) {true} 0 ω = 0 :=
      le_antisymm (hittingAfter_le_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hω⟩) bot_le
    rw [splitRegenTime_def, hh, zero_add]
  have hae : (fun ω ↦ Real.exp (1 * regenCycleReal ω)) =ᵐ[Patom] fun _ ↦ Real.exp 1 :=
    (ae_iff.mpr ((prob_compl_eq_zero_iff (((measurableSet_singleton true).preimage
      measurable_snd).preimage (measurable_pi_apply 0))).mpr hatom)).mono fun ω hω ↦ by
      dsimp only
      rw [regenCycleReal_def, hhit0 ω hω]
      change Real.exp (1 * (ENat.toENNReal (1 : ℕ∞)).toReal) = Real.exp 1
      simp
  have hint : ∫ ω, Real.exp (1 * regenCycleReal ω) ∂Patom = Real.exp 1 := by
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨hmin, by ext B hB; rw [Measure.bind_apply hB (Kernel.const ℝ π).aemeasurable]; simp,
    ⟨hacc, zero_lt_one, le_antisymm prob_le_one (hatom.symm.trans_le (measure_mono fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, hhit0 ω hω]; exact WithTop.one_ne_top)),
      (integrable_const _).congr hae.symm,
      by rw [regenKappaLambda_def, div_one, hint]; linarith [Real.add_one_le_exp 1]⟩, hint.le⟩

/-- Universal-constant i.i.d. Dvoretzky–Kiefer–Wolfowitz concentration inequality for
`halfIntervalDiscrepancy` on `Measure.infinitePi (fun _ : ℕ ↦ π)`. -/
theorem corollary_dkw_iid :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ), 2 ≤ n → ∀ t : ℝ, 0 < t →
        (Measure.infinitePi fun _ : ℕ ↦ π).real {Y | t < halfIntervalDiscrepancy n Y π} ≤
          C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    theorem_dkw_regenerative_uniform (lamMin := 1) (M := Real.exp 1) zero_lt_one
  refine ⟨C₁, C₂, hC₁, hC₂, fun π _ n hn2 t ht ↦ ?_⟩
  obtain ⟨hmin, hinv, hreg, hM⟩ := const_kernel_regenerative_unit π
  rw [← markovChainLaw_const_eq_infinitePi π]
  exact hbound hinv hreg le_rfl hM hn2 ht

/-- Universal-constant i.i.d. Dvoretzky–Kiefer–Wolfowitz concentration inequality for the
whole-line Kolmogorov–Smirnov distance on `Measure.infinitePi (fun _ : ℕ ↦ π)`. -/
theorem corollary_ks_dkw_iid :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) [NeZero n], 2 ≤ n → ∀ t : ℝ, 0 < t →
        (Measure.infinitePi fun _ : ℕ ↦ π).real
          {Y | t < kolmogorovSmirnovDist
            (empiricalMeasureOfFintype (fun i : Fin n ↦ Y i.1) : Measure ℝ) π} ≤
          C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    theorem_ks_dkw_regenerative_uniform (lamMin := 1) (M := Real.exp 1) zero_lt_one
  refine ⟨C₁, C₂, hC₁, hC₂, fun π _ n _ hn2 t ht ↦ ?_⟩
  obtain ⟨hmin, hinv, hreg, hM⟩ := const_kernel_regenerative_unit π
  rw [← markovChainLaw_const_eq_infinitePi π]
  exact hbound hinv hreg le_rfl hM hn2 ht

/-! ### 4. Subblock Deviation Tail Bound under `IsMultiChangeRegenerative` -/

private lemma shift_iterate_apply_add {α : Type*} (d : ℕ) (y : ℕ → α) (j : ℕ) :
    ((shift α)^[d] y) j = y (d + j) := by
  induction d generalizing y with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply]
    congr 1
    omega

private lemma segmentCdfDeviation_le_mul_ks_sq {n k l : ℕ} (hn : 1 ≤ n) (hkl : k < l) (hl : l ≤ n)
    (x : Fin n → ℝ) (ν : Measure ℝ) :
    let _ : NeZero (l - k) := ⟨by omega⟩
    let D := kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (subblockSample x k l hl) : Measure ℝ) ν
    segmentCdfDeviation x (cdf ν) k l ≤ ((l - k : ℕ) : ℝ) * D ^ 2 ∧ D ≤ 1 := by
  have _ : NeZero (l - k) := ⟨by omega⟩
  set D := kolmogorovSmirnovDist
    (empiricalMeasureOfFintype (subblockSample x k l hl) : Measure ℝ) ν
  have hD_eq : (⨆ u : ℝ, |segmentEmpiricalCdf x k l u - cdf ν u|) = D :=
    iSup_abs_segmentEmpiricalCdf_sub_cdf_eq_kolmogorovSmirnovDist x hl ν
  have hpt_le1 (u : ℝ) : |segmentEmpiricalCdf x k l u - cdf ν u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [segmentEmpiricalCdf_nonneg x k l u, cdf_le_one ν u],
      by linarith [segmentEmpiricalCdf_le_one x (k := k) hl u, cdf_nonneg ν u]⟩
  have hbdd : BddAbove (Set.range fun u : ℝ ↦ |segmentEmpiricalCdf x k l u - cdf ν u|) :=
    ⟨1, by rintro _ ⟨u, rfl⟩; exact hpt_le1 u⟩
  have hD_le1 : D ≤ 1 := by
    rw [← hD_eq]
    exact ciSup_le hpt_le1
  have hterm (j : Fin n) : (segmentEmpiricalCdf x k l (x j) - cdf ν (x j)) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]
    have hle : |segmentEmpiricalCdf x k l (x j) - cdf ν (x j)| ≤ D := by
      rw [← hD_eq]
      exact le_ciSup hbdd (x j)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have havg : (n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x k l (x j) - cdf ν (x j)) ^ 2 ≤
      D ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum : ∑ j : Fin n, (segmentEmpiricalCdf x k l (x j) - cdf ν (x j)) ^ 2 ≤
        (n : ℝ) * D ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x k l (x j) - cdf ν (x j)) ^ 2
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * D ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = D ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' (D ^ 2)
  refine ⟨?_, hD_le1⟩
  rw [segmentCdfDeviation_def]
  exact mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)

/-- Uniform exponential tail bound on all intra-segment subblock empirical `L²` CDF deviations
`segmentCdfDeviation` under the piecewise-stationary regenerating Markov assumption
`IsMultiChangeRegenerative`. -/
theorem subblockTail_of_isMultiChangeRegenerative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {lamMin M : ℝ}
    (hreg_mc : IsMultiChangeRegenerative P K τ X κ π lamMin M) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
        ∀ (m : Fin (K n + 1)) (k l : ℕ),
          extendEndpoints n (τ n) m.castSucc ≤ k → k < l →
          l ≤ extendEndpoints n (τ n) m.succ →
          ∀ {t : ℝ}, 0 < t →
            P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
              C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) := by
  obtain ⟨hP, hlamMin, hX_meas, _, hseg⟩ := hreg_mc
  obtain ⟨C₁₀, C₂, hC₁₀, hC₂, hks⟩ := theorem_ks_dkw_regenerative_uniform hlamMin (M := M)
  let C₁ : ℝ := max C₁₀ (Real.exp (C₂ / Real.log 2))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC₁₀ (le_max_left _ _)
  refine ⟨C₁, C₂, hC₁_pos, hC₂, ?_⟩
  intro n hn2 hτ m k l ha_le_k hkl hl_le_b t ht
  set a := extendEndpoints n (τ n) m.castSucc
  set b := extendEndpoints n (τ n) m.succ
  have hb : b ≤ n := extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ
  have hl : l ≤ n := hl_le_b.trans hb
  obtain ⟨hκm, hπm, C, hC, δ, hδ1, Ψ, hmin, lam, hlaw, hinv, hreg, hlam_le, hM_le⟩ := hseg n hτ m
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  set r : ℕ := l - k
  have hr_pos : 1 ≤ r := by omega
  have _ : NeZero r := ⟨by omega⟩
  rcases eq_or_lt_of_le hr_pos with hr1 | hr2
  · have hdev_le1 (ω : Ω) :
        segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l ≤ 1 := by
      have ⟨h1', h2'⟩ := segmentCdfDeviation_le_mul_ks_sq (by omega : 1 ≤ n) hkl hl
        (fun i ↦ X n i ω) (π n m)
      have hD_nn : 0 ≤ kolmogorovSmirnovDist
          (empiricalMeasureOfFintype (subblockSample (fun i ↦ X n i ω) k l hl) : Measure ℝ)
          (π n m) := by
        rw [← iSup_abs_segmentEmpiricalCdf_sub_cdf_eq_kolmogorovSmirnovDist _ hl]
        exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
      have hr_cast : ((l - k : ℕ) : ℝ) = 1 := by
        have : l - k = 1 := hr1.symm
        exact_mod_cast this
      rw [hr_cast, one_mul] at h1'
      exact h1'.trans (by nlinarith)
    rcases le_or_gt 1 t with ht1 | ht_lt1
    · have hemp : {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hdev_le1 ω).trans ht1
      rw [hemp, measureReal_empty]
      positivity
    · have hexp_ge1 : 1 ≤ C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) := by
        have hfrac : C₂ * t / Real.log (n : ℝ) ≤ C₂ / Real.log 2 :=
          (div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog2_le).trans
            (div_le_div_of_nonneg_right (by nlinarith) hlog2_pos.le)
        calc (1 : ℝ) = Real.exp (C₂ / Real.log 2) * Real.exp (-(C₂ / Real.log 2)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) :=
              mul_le_mul (le_max_right _ _)
                (Real.exp_le_exp.mpr (by
                  rw [show -C₂ * t / Real.log (n : ℝ) = -(C₂ * t / Real.log (n : ℝ)) by ring]
                  linarith))
                (Real.exp_nonneg _) hC₁_pos.le
      exact measureReal_le_one.trans hexp_ge1
  have hr_ge2 : 2 ≤ r := hr2
  have hr_cast_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_meas : Measurable (fun ω ↦ subblockSample (fun i ↦ X n i ω) k l hl) :=
    Measurable.of_eval fun j ↦ hX_meas n ⟨k + j.1, by omega⟩
  have hseg_meas : Measurable (fun ω ↦ subblockSample (fun i ↦ X n i ω) a b hb) :=
    Measurable.of_eval fun j ↦ hX_meas n ⟨a + j.1, by omega⟩
  let proj : (Fin (b - a) → ℝ) → (Fin r → ℝ) := fun v j ↦ v ⟨(k - a) + j.1, by omega⟩
  have hproj_meas : Measurable proj := Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hcomp_X : proj ∘ (fun ω ↦ subblockSample (fun i ↦ X n i ω) a b hb) =
      fun ω ↦ subblockSample (fun i ↦ X n i ω) k l hl := by
    ext ω j
    dsimp only [Function.comp_apply, proj, subblockSample_apply]
    congr 1; ext; dsimp only; omega
  have hcomp_Y : proj ∘ (fun y : ℕ → ℝ ↦ fun j : Fin (b - a) ↦ y j.1) =
      (fun y : ℕ → ℝ ↦ fun j : Fin r ↦ y j.1) ∘ (shift ℝ)^[k - a] := by
    ext y j
    dsimp only [Function.comp_apply, proj]
    rw [shift_iterate_apply_add]
  have hsub_law : P.map (fun ω ↦ subblockSample (fun i ↦ X n i ω) k l hl) =
      (markovChainLaw (π n m) (κ n m)).map (fun y (j : Fin r) ↦ y j.1) := by
    have hfin_ba : Measurable (fun y : ℕ → ℝ ↦ fun j : Fin (b - a) ↦ y j.1) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.1
    have hfin_r : Measurable (fun y : ℕ → ℝ ↦ fun j : Fin r ↦ y j.1) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.1
    rw [← hcomp_X, ← Measure.map_map hproj_meas hseg_meas, hlaw,
      Measure.map_map hproj_meas hfin_ba, hcomp_Y,
      ← Measure.map_map hfin_r (measurable_shift.iterate (k - a)),
      (hinv.measurePreserving_shift_markovChainLaw.iterate (k - a)).map_eq]
  set u : ℝ := √(t / (r : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos ht hr_cast_pos)
  have hru2 : (r : ℝ) * u ^ 2 = t := by
    rw [Real.sq_sqrt (div_nonneg ht.le hr_cast_pos.le)]
    field_simp [hr_cast_pos.ne']
  let S : Set (Fin r → ℝ) :=
    {v | u < kolmogorovSmirnovDist (empiricalMeasureOfFintype v : Measure ℝ) (π n m)}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioi.preimage (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (π n m))
  have hsubset : {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ⊆
      (fun ω ↦ subblockSample (fun i ↦ X n i ω) k l hl) ⁻¹' S := by
    intro ω hω
    change t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l at hω
    have hdev := (segmentCdfDeviation_le_mul_ks_sq (by omega : 1 ≤ n) hkl hl
      (fun i ↦ X n i ω) (π n m)).1
    have hD_nn : 0 ≤ kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (subblockSample (fun i ↦ X n i ω) k l hl) : Measure ℝ)
        (π n m) := by
      rw [← iSup_abs_segmentEmpiricalCdf_sub_cdf_eq_kolmogorovSmirnovDist _ hl]
      exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hsq_lt : u ^ 2 < kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (subblockSample (fun i ↦ X n i ω) k l hl) : Measure ℝ)
        (π n m) ^ 2 := by
      have h1' : (r : ℝ) * u ^ 2 < (r : ℝ) * kolmogorovSmirnovDist
          (empiricalMeasureOfFintype (subblockSample (fun i ↦ X n i ω) k l hl) : Measure ℝ)
          (π n m) ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left h1' hr_cast_pos.le
    change u < kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (subblockSample (fun i ↦ X n i ω) k l hl) : Measure ℝ) (π n m)
    nlinarith
  have hprob_eq : P.real ((fun ω ↦ subblockSample (fun i ↦ X n i ω) k l hl) ⁻¹' S) =
      (markovChainLaw (π n m) (κ n m)).real
        {Y | u < kolmogorovSmirnovDist
          (empiricalMeasureOfFintype (fun j : Fin r ↦ Y j.1) : Measure ℝ) (π n m)} := by
    have hfin_r : Measurable (fun y : ℕ → ℝ ↦ fun j : Fin r ↦ y j.1) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.1
    rw [measureReal_def, ← Measure.map_apply hsub_meas hS_meas, hsub_law,
      Measure.map_apply hfin_r hS_meas, ← measureReal_def]
    rfl
  have hks_bound := hks hinv hreg hlam_le hM_le hr_ge2 hu_pos
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hlogr_le : Real.log (r : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hr_cast_pos (by exact_mod_cast (by omega : r ≤ n))
  have hexp_mono : Real.exp (-C₂ * (r : ℝ) * u ^ 2 / Real.log (r : ℝ)) ≤
      Real.exp (-C₂ * t / Real.log (n : ℝ)) := by
    rw [show -C₂ * (r : ℝ) * u ^ 2 / Real.log (r : ℝ) = -(C₂ * t / Real.log (r : ℝ)) by
          rw [← hru2]; ring,
      show -C₂ * t / Real.log (n : ℝ) = -(C₂ * t / Real.log (n : ℝ)) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_left (by positivity) hlogr_pos hlogr_le))
  exact (measureReal_mono hsubset).trans
    (hprob_eq ▸ hks_bound.trans
      (mul_le_mul (le_max_left _ _) hexp_mono (Real.exp_nonneg _) hC₁_pos.le))

end Papers.arxiv_2607_12369
