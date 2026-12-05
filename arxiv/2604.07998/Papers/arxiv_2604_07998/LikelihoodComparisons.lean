module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Kei Hirose, "Consistency
   of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis",
   arXiv:2604.07998, https://arxiv.org/abs/2604.07998. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07998.Defs
public import Papers.arxiv_2604_07998.CovarianceCompactness
public import Papers.arxiv_2604_07998.EmpiricalBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Likelihood Comparisons for Suboptimal and Overfitted Factor Models

This module formalizes Appendix A.2.3 of Nguyen and Hirose (`arXiv:2604.07998`):
- Lemma `lem:suboptimal`: every suboptimal candidate model `k ∉ K_*` satisfies
  `n⁻¹ T_{k,n} → V_k` and `n⁻¹ (T_{k,n} - U_n) → -(V_* - V_k) < 0` almost surely, so
  `T_{k,n} - U_n` decays linearly in `n`.
- Lemma `lem:exactoverfit`: under Assumption `ass:miss`, every globally optimal model `k ∈ K_*`
  (including every exact overfit `k ∈ K_*` with `q_k > q_*`) satisfies
  `0 ≤ T_{k,n} - U_n ≤ C_k log log n` eventually almost surely.

## Main declarations

- `Papers.arxiv_2604_07998.pseudoTrueValue_lt_maxPseudoTrueValue_of_not_mem`: strict population
  criterion gap `V_k < V_*` for `k ∉ K_*`.
- `Papers.arxiv_2604_07998.optimalBenchmark_le_maxProfiledLogLik`: deterministic lower bound
  `U_n ≤ T_{k,n}` whenever `𝒢_* ⊆ ℱ_k`.
- `Papers.arxiv_2604_07998.tendsto_div_n_maxProfiledLogLik`,
  `Papers.arxiv_2604_07998.tendsto_div_n_optimalBenchmark`: almost-sure limits of
  `n⁻¹ T_{k,n}` and `n⁻¹ U_n`.
- `Papers.arxiv_2604_07998.tendsto_div_n_suboptimal_sub_optimalBenchmark`,
  `Papers.arxiv_2604_07998.suboptimal_sub_optimalBenchmark_ae_eventually_le`: Lemma
  `lem:suboptimal`.
- `Papers.arxiv_2604_07998.maxProfiledLogLik_sub_optimalBenchmark_ae_eventually_le_log_log`:
  Lemma `lem:exactoverfit`.

## Source correspondence

- Appendix A.2.3 (`lem:suboptimal`): `pseudoTrueValue_lt_maxPseudoTrueValue_of_not_mem`,
  `tendsto_div_n_maxProfiledLogLik`, `tendsto_div_n_optimalBenchmark`,
  `tendsto_div_n_suboptimal_sub_optimalBenchmark`,
  `suboptimal_sub_optimalBenchmark_ae_eventually_le`.
- Appendix A.2.3 (`lem:exactoverfit`): `optimalBenchmark_le_maxProfiledLogLik`,
  `maxProfiledLogLik_sub_optimalBenchmark_ae_eventually_le_log_log`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_07998

section OrderAndBenchmarkBounds

variable {Ω : Type*} {p q_max m : ℕ}

/-- Any suboptimal model `k ∉ K_*` has strictly suboptimal population criterion value
`V_k < V_*`. -/
theorem pseudoTrueValue_lt_maxPseudoTrueValue_of_not_mem [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) {k : Fin m}
    (hk : k ∉ optimalModelSet params models S₀) :
    pseudoTrueValue params models S₀ k < maxPseudoTrueValue params models S₀ := by
  have hle := pseudoTrueValue_le_maxPseudoTrueValue params models S₀ k
  have hne : pseudoTrueValue params models S₀ k ≠ maxPseudoTrueValue params models S₀ := by
    intro heq
    exact hk (mem_optimalModelSet_iff.mpr heq)
  exact lt_of_le_of_ne hle hne

/-- Whenever `𝒢_* ⊆ ℱ_k` and `𝒢_*` is nonempty, the optimal empirical benchmark `U_n` is bounded
above by `T_{k,n}` pointwise. -/
theorem optimalBenchmark_le_maxProfiledLogLik
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)} (hne : Gstar.Nonempty)
    {k : Fin m} (hsub : Gstar ⊆ covClass params (models k))
    (n : ℕ) (ω : Ω) :
    optimalBenchmark X Gstar n ω ≤ maxProfiledLogLik params models X k n ω := by
  rw [optimalBenchmark_def, maxProfiledLogLik_def]
  exact csSup_le_csSup (bddAbove_image_profiledLogLik params (models k) X n ω)
    (hne.image _) (Set.image_mono hsub)

end OrderAndBenchmarkBounds

section LikelihoodComparisons

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q_max m : ℕ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]

private lemma one_lt_log_of_sixteen_le' {n : ℕ} (hn : 16 ≤ n) :
    1 < Real.log (n : ℝ) := by
  have hexp1 : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn16)

private lemma zero_lt_log_log_of_sixteen_le' {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) :=
  Real.log_pos (one_lt_log_of_sixteen_le' hn)

private lemma inv_mul_sqrt_mul_log_log_eq' {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := (zero_lt_log_log_of_sixteen_le' hn).le
  calc
    (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
        = Real.sqrt (((n : ℝ)⁻¹) ^ 2) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          rw [Real.sqrt_sq (inv_nonneg.mpr hn_pos.le)]
    _ = Real.sqrt (((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
          congr 1
          field_simp [hn_pos.ne']

private lemma tendsto_sqrt_log_log_div_nat' :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)))
      atTop (nhds 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hll_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      exact div_nonneg (zero_lt_log_log_of_sixteen_le' hn16).le (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le' hn16)
      exact div_le_div_of_nonneg_right
        ((Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)) (Nat.cast_nonneg n)
  have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
  exact h0 ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hll_div)

/-- Under `(M1)`, `n⁻¹ T_{k,n} → V_k` almost surely for every candidate model `k`. -/
theorem tendsto_div_n_maxProfiledLogLik [NeZero m]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    (k : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * maxProfiledLogLik params models X k n ω)
      atTop (nhds (pseudoTrueValue params models S₀ k)) := by
  have : IsProbabilityMeasure P := hass.isProb
  have hunif : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ S ∈ covClass params (models k),
        |(1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S| <
          (1 : ℝ) / ((r : ℝ) + 1) := fun r ↦
    tendsto_uniform_div_n_profiledLogLik_sub_popCriterion
      hass.meas hass.indep hass.ident hass.fourthMoment hass.meanEq hass.covEq
      (isCompact_covClass params (models k)) (covClass_subset_posDef params (models k))
      (by positivity)
  obtain ⟨Spop, hSpop⟩ := pseudoTrueSet_nonempty params models S₀ k
  rw [mem_pseudoTrueSet_iff] at hSpop
  filter_upwards [ae_all_iff.mpr hunif] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  have hωr := hω r
  rw [Filter.eventually_atTop] at hωr
  obtain ⟨N₀, hN₀⟩ := hωr
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbound : ∀ S ∈ covClass params (models k),
      |(1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S| < ε := fun S hS ↦
    (hN₀ n (le_trans (le_max_left N₀ 1) hn) S hS).trans hr
  obtain ⟨Semp, hSemp, _, hmax_emp⟩ := exists_isMaxOn_profiledLogLik params models X k n ω
  have hlow : pseudoTrueValue params models S₀ k - ε <
      (1 / (n : ℝ)) * maxProfiledLogLik params models X k n ω := by
    have h1 := (abs_lt.mp (hbound Spop hSpop.1)).1
    have h2 : profiledLogLik X n ω Spop ≤ maxProfiledLogLik params models X k n ω := by
      rw [maxProfiledLogLik_def]
      exact le_csSup (bddAbove_image_profiledLogLik params (models k) X n ω)
        (Set.mem_image_of_mem _ hSpop.1)
    have h3 : (1 / (n : ℝ)) * profiledLogLik X n ω Spop ≤
        (1 / (n : ℝ)) * maxProfiledLogLik params models X k n ω :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [hSpop.2]
  have hhigh : (1 / (n : ℝ)) * maxProfiledLogLik params models X k n ω <
      pseudoTrueValue params models S₀ k + ε := by
    have h1 := (abs_lt.mp (hbound Semp hSemp)).2
    have h2 : popCriterion S₀ Semp ≤ pseudoTrueValue params models S₀ k := by
      rw [pseudoTrueValue_def]
      exact le_csSup (bddAbove_image_popCriterion params (models k) S₀)
        (Set.mem_image_of_mem _ hSemp)
    rw [← hmax_emp]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Under Assumption `ass:miss`, `n⁻¹ U_n → V_*` almost surely. -/
theorem tendsto_div_n_optimalBenchmark [NeZero m]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * optimalBenchmark X Gstar n ω)
      atTop (nhds (maxPseudoTrueValue params models S₀)) := by
  have : IsProbabilityMeasure P := hass.isProb
  obtain ⟨k₀, hk₀⟩ := optimalModelSet_nonempty params models S₀
  have hG_eq : pseudoTrueSet params models S₀ k₀ = Gstar := hass.commonSet_eq k₀ hk₀
  have hG_pos : ∀ S ∈ Gstar, S.PosDef := fun S hS ↦
    posDef_of_mem_unionCovClass (hass.commonSet_subset hS)
  have hunif : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop, ∀ S ∈ Gstar,
      |(1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S| <
        (1 : ℝ) / ((r : ℝ) + 1) := fun r ↦
    tendsto_uniform_div_n_profiledLogLik_sub_popCriterion
      hass.meas hass.indep hass.ident hass.fourthMoment hass.meanEq hass.covEq
      hass.commonSet_compact hG_pos (by positivity)
  obtain ⟨Sstar, hSstar⟩ := hass.commonSet_nonempty
  have hSstar_crit : popCriterion S₀ Sstar = maxPseudoTrueValue params models S₀ := by
    have hmem : Sstar ∈ pseudoTrueSet params models S₀ k₀ := hG_eq ▸ hSstar
    exact (mem_pseudoTrueSet_iff.mp hmem).2.trans (mem_optimalModelSet_iff.mp hk₀)
  filter_upwards [ae_all_iff.mpr hunif] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  have hωr := hω r
  rw [Filter.eventually_atTop] at hωr
  obtain ⟨N₀, hN₀⟩ := hωr
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbound : ∀ S ∈ Gstar,
      |(1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S| < ε := fun S hS ↦
    (hN₀ n (le_trans (le_max_left N₀ 1) hn) S hS).trans hr
  have hcont : ContinuousOn (profiledLogLik X n ω) Gstar :=
    (continuousOn_profiledLogLik X n ω).mono hG_pos
  have hbdd : BddAbove (profiledLogLik X n ω '' Gstar) :=
    hass.commonSet_compact.bddAbove_image hcont
  obtain ⟨Semp, hSemp, hmax_emp⟩ :=
    hass.commonSet_compact.exists_isMaxOn hass.commonSet_nonempty hcont
  have hU_eq : optimalBenchmark X Gstar n ω = profiledLogLik X n ω Semp := by
    rw [optimalBenchmark_def]
    refine le_antisymm ?_ (le_csSup hbdd (Set.mem_image_of_mem _ hSemp))
    refine csSup_le (hass.commonSet_nonempty.image _) ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact hmax_emp hΓ
  have hSemp_crit : popCriterion S₀ Semp = maxPseudoTrueValue params models S₀ := by
    have hmem : Semp ∈ pseudoTrueSet params models S₀ k₀ := hG_eq ▸ hSemp
    exact (mem_pseudoTrueSet_iff.mp hmem).2.trans (mem_optimalModelSet_iff.mp hk₀)
  have hlow : maxPseudoTrueValue params models S₀ - ε <
      (1 / (n : ℝ)) * optimalBenchmark X Gstar n ω := by
    have h1 := (abs_lt.mp (hbound Sstar hSstar)).1
    have h2 : profiledLogLik X n ω Sstar ≤ optimalBenchmark X Gstar n ω := by
      rw [optimalBenchmark_def]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hSstar)
    have h3 : (1 / (n : ℝ)) * profiledLogLik X n ω Sstar ≤
        (1 / (n : ℝ)) * optimalBenchmark X Gstar n ω :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hhigh : (1 / (n : ℝ)) * optimalBenchmark X Gstar n ω <
      maxPseudoTrueValue params models S₀ + ε := by
    have h1 := (abs_lt.mp (hbound Semp hSemp)).2
    rw [hU_eq]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Lemma `lem:suboptimal` (asymptotic slope)**: under Assumption `ass:miss`, for any suboptimal
candidate model `k ∉ K_*`,
`n⁻¹ (T_{k,n} - U_n) → -(V_* - V_k) < 0` almost surely. -/
theorem tendsto_div_n_suboptimal_sub_optimalBenchmark [NeZero m]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {k : Fin m} (_hk : k ∉ optimalModelSet params models S₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          (maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω))
      atTop
      (nhds (-(maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k))) := by
  filter_upwards [tendsto_div_n_maxProfiledLogLik params models hass k,
    tendsto_div_n_optimalBenchmark params models hass] with ω hT hU
  have hsub := hT.sub hU
  have hfun : (fun n : ℕ ↦
      (1 / (n : ℝ)) *
        (maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω)) =
      fun n : ℕ ↦
        (1 / (n : ℝ)) * maxProfiledLogLik params models X k n ω -
          (1 / (n : ℝ)) * optimalBenchmark X Gstar n ω := by
    ext n
    ring
  rw [hfun, show -(maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k) =
      pseudoTrueValue params models S₀ k - maxPseudoTrueValue params models S₀ by ring]
  exact hsub

/-- **Lemma `lem:suboptimal` (linear likelihood loss)**: under Assumption `ass:miss`, for any
suboptimal candidate model `k ∉ K_*` and any `0 < δ < V_* - V_k`, almost surely
`T_{k,n} - U_n ≤ -δ n` for all sufficiently large `n`. -/
theorem suboptimal_sub_optimalBenchmark_ae_eventually_le [NeZero m]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {k : Fin m} (hk : k ∉ optimalModelSet params models S₀)
    {δ : ℝ} (hδ_lt : δ < maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω ≤
        -δ * (n : ℝ) := by
  have hlim_lt : -(maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k) < -δ :=
    by linarith
  filter_upwards [tendsto_div_n_suboptimal_sub_optimalBenchmark params models hass hk] with ω hlim
  have hev := hlim.eventually (gt_mem_nhds hlim_lt)
  filter_upwards [hev, eventually_ge_atTop 1] with n hlt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hmul := mul_lt_mul_of_pos_left hlt hn_pos
  have hcancel : (n : ℝ) * ((1 / (n : ℝ)) *
      (maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω)) =
      maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω := by
    field_simp [hn_pos.ne']
  linarith

/-- **Lemma `lem:exactoverfit`**: under Assumption `ass:miss`, for every globally optimal model
`k ∈ K_*` (including every exact overfit `k ∈ K_*` with `q_k > q_*`), there exists a finite
positive constant `C_k` such that almost surely, for all sufficiently large `n`,
`0 ≤ T_{k,n} - U_n ≤ C_k log log n`. -/
theorem maxProfiledLogLik_sub_optimalBenchmark_ae_eventually_le_log_log [NeZero m]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {k : Fin m} (hk : k ∈ optimalModelSet params models S₀) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      0 ≤ maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω ∧
      maxProfiledLogLik params models X k n ω - optimalBenchmark X Gstar n ω ≤
        C * Real.log (Real.log (n : ℝ)) := by
  have : IsProbabilityMeasure P := hass.isProb
  have hG_eq : pseudoTrueSet params models S₀ k = Gstar := hass.commonSet_eq k hk
  have hG_sub_Fk : Gstar ⊆ covClass params (models k) := by
    intro S hS
    have hmem : S ∈ pseudoTrueSet params models S₀ k := hG_eq ▸ hS
    exact (mem_pseudoTrueSet_iff.mp hmem).1
  have hVk_eq : pseudoTrueValue params models S₀ k = maxPseudoTrueValue params models S₀ :=
    mem_optimalModelSet_iff.mp hk
  obtain ⟨ck, hck, ηk, hηk, hmargin⟩ := hass.quadMargin k hk
  obtain ⟨Ccov, hCcov, hae_cov⟩ := sampleCov_sub_cov_ae_eventually_le
    hass.meas hass.indep hass.ident hass.fourthMoment hass.meanEq hass.covEq
  let A₁ : ℝ := (1 / 2) * (params.psiMin⁻¹ ^ 2) * Ccov
  have hA₁_pos : 0 < A₁ := by
    have hpsi : 0 < params.psiMin := params.hpsiMin
    positivity
  let Cnear : ℝ := A₁ ^ 2 / (4 * ck)
  have hCnear_pos : 0 < Cnear := by positivity
  have hFk_comp : IsCompact (covClass params (models k)) := isCompact_covClass params (models k)
  have hFk_ne : (covClass params (models k)).Nonempty := covClass_nonempty params (models k)
  have hFk_pos : ∀ S ∈ covClass params (models k), S.PosDef :=
    covClass_subset_posDef params (models k)
  have hdist_cont : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ Metric.infDist S Gstar) :=
    Metric.continuous_infDist_pt Gstar
  let Ffar : Set (Matrix (Fin p) (Fin p) ℝ) :=
    covClass params (models k) ∩ {S | ηk ≤ Metric.infDist S Gstar}
  have hfar_bound : ∃ N_far : ℕ, ∀ (n : ℕ) (ω : Ω), N_far ≤ n →
      ‖sampleCov X n ω - S₀‖ ≤ Ccov * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) →
      ∀ S ∈ Ffar,
        profiledLogLik X n ω S - optimalBenchmark X Gstar n ω ≤
          Cnear * Real.log (Real.log (n : ℝ)) := by
    by_cases hfar_ne : Ffar.Nonempty
    · have hFfar_comp : IsCompact Ffar :=
        IsCompact.of_isClosed_subset hFk_comp
          (hFk_comp.isClosed.inter (isClosed_le continuous_const hdist_cont))
          Set.inter_subset_left
      have hQ_cont : ContinuousOn (popCriterion S₀) Ffar :=
        (continuousOn_popCriterion S₀).mono (Set.inter_subset_left.trans hFk_pos)
      obtain ⟨Sdag, hSdag, hSdag_max⟩ := hFfar_comp.exists_isMaxOn hfar_ne hQ_cont
      have hSdag_le : popCriterion S₀ Sdag ≤ maxPseudoTrueValue params models S₀ := by
        rw [← hVk_eq, pseudoTrueValue_def]
        exact le_csSup (bddAbove_image_popCriterion params (models k) S₀)
          (Set.mem_image_of_mem _ hSdag.1)
      have hSdag_lt : popCriterion S₀ Sdag < maxPseudoTrueValue params models S₀ := by
        refine lt_of_le_of_ne hSdag_le fun heq ↦ ?_
        have hmem_G : Sdag ∈ Gstar := by
          rw [← hG_eq, mem_pseudoTrueSet_iff]
          exact ⟨hSdag.1, heq.trans hVk_eq.symm⟩
        have hd0 : Metric.infDist Sdag Gstar = 0 :=
          (hass.commonSet_compact.isClosed.mem_iff_infDist_zero hass.commonSet_nonempty).mp hmem_G
        have hη_le : ηk ≤ Metric.infDist Sdag Gstar := hSdag.2
        linarith
      let bk : ℝ := maxPseudoTrueValue params models S₀ - popCriterion S₀ Sdag
      have hbk_pos : 0 < bk := sub_pos.mpr hSdag_lt
      obtain ⟨Mdist, hMdist⟩ := hFk_comp.bddAbove_image hdist_cont.continuousOn
      let Dstar : ℝ := max Mdist 1
      have hDstar_pos : 0 < Dstar := lt_of_lt_of_le zero_lt_one (le_max_right Mdist 1)
      have htend_far : Tendsto
          (fun n : ℕ ↦ A₁ * Dstar * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_sqrt_log_log_div_nat'.const_mul (A₁ * Dstar)
      have hev_far : ∀ᶠ (n : ℕ) in Filter.atTop,
          A₁ * Dstar * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) < bk :=
        htend_far.eventually (gt_mem_nhds hbk_pos)
      rw [Filter.eventually_atTop] at hev_far
      obtain ⟨N₀, hN₀⟩ := hev_far
      refine ⟨max N₀ 16, fun n ω hn hcov S hS ↦ ?_⟩
      have hn16 : 16 ≤ n := le_trans (le_max_right N₀ 16) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨PiS, hPiS, hPiS_dist⟩ :=
        hass.commonSet_compact.exists_infDist_eq_dist hass.commonSet_nonempty S
      have hPiS_Fk : PiS ∈ covClass params (models k) := hG_sub_Fk hPiS
      have hPiS_crit : popCriterion S₀ PiS = maxPseudoTrueValue params models S₀ := by
        have hmem : PiS ∈ pseudoTrueSet params models S₀ k := hG_eq ▸ hPiS
        exact (mem_pseudoTrueSet_iff.mp hmem).2.trans hVk_eq
      have hU_ge_PiS : profiledLogLik X n ω PiS ≤ optimalBenchmark X Gstar n ω := by
        rw [optimalBenchmark_def]
        have hcont_U : ContinuousOn (profiledLogLik X n ω) Gstar :=
          (continuousOn_profiledLogLik X n ω).mono
            (fun Γ hΓ ↦ posDef_of_mem_unionCovClass (hass.commonSet_subset hΓ))
        exact le_csSup (hass.commonSet_compact.bddAbove_image hcont_U)
          (Set.mem_image_of_mem _ hPiS)
      have hdiff_id : profiledLogLik X n ω S - profiledLogLik X n ω PiS =
          (n : ℝ) * (popCriterion S₀ S - maxPseudoTrueValue params models S₀) -
            ((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace := by
        have h1 := profiledLogLik_sub_mul_popCriterion_eq X n ω S₀ S
        have h2 := profiledLogLik_sub_mul_popCriterion_eq X n ω S₀ PiS
        rw [hPiS_crit] at h2
        rw [Matrix.mul_sub, Matrix.trace_sub]
        linarith
      have hinv_diff : ‖S⁻¹ - PiS⁻¹‖ ≤ params.psiMin⁻¹ ^ 2 * Metric.infDist S Gstar := by
        rw [hPiS_dist, dist_eq_norm]
        exact frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass
          (covClass_subset_unionCovClass params models k hS.1)
          (covClass_subset_unionCovClass params models k hPiS_Fk)
      have htr_bound :
          -((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace ≤
            A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * Metric.infDist S Gstar := by
        have hn_nn : 0 ≤ (n : ℝ) / 2 := by positivity
        calc
          -((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace
              ≤ (n : ℝ) / 2 * |((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace| := by
                have hneg : -(((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace) ≤
                    |((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace| :=
                  neg_le_abs _
                rw [abs_mul, abs_of_nonneg hn_nn] at hneg
                linarith
          _ ≤ (n : ℝ) / 2 * (‖sampleCov X n ω - S₀‖ * ‖S⁻¹ - PiS⁻¹‖) :=
                mul_le_mul_of_nonneg_left (abs_trace_mul_le_frobenius _ _) hn_nn
          _ ≤ (n : ℝ) / 2 *
                ((Ccov * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) *
                  (params.psiMin⁻¹ ^ 2 * Metric.infDist S Gstar)) := by
                gcongr
          _ = A₁ * ((n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) *
                Metric.infDist S Gstar := by
                dsimp only [A₁]; ring
          _ = A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) *
                Metric.infDist S Gstar := by
                rw [← inv_mul_sqrt_mul_log_log_eq' hn16]
                have hcancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
                calc
                  A₁ * ((n : ℝ) * ((n : ℝ)⁻¹ *
                      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))) *
                      Metric.infDist S Gstar
                      = A₁ * (((n : ℝ) * (n : ℝ)⁻¹) *
                          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) *
                          Metric.infDist S Gstar := by ring
                  _ = A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) *
                        Metric.infDist S Gstar := by rw [hcancel, one_mul]
      have hQ_far : popCriterion S₀ S - maxPseudoTrueValue params models S₀ ≤ -bk := by
        have h1 : popCriterion S₀ S ≤ popCriterion S₀ Sdag := hSdag_max hS
        dsimp only [bk]; linarith
      have hd_le_D : Metric.infDist S Gstar ≤ Dstar :=
        (hMdist (Set.mem_image_of_mem _ hS.1)).trans (le_max_left Mdist 1)
      have hneg_far : profiledLogLik X n ω S - optimalBenchmark X Gstar n ω ≤ 0 := by
        have h1 := hN₀ n (le_trans (le_max_left N₀ 16) hn)
        have h2 : A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * Dstar ≤
            bk * (n : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left h1 hn_pos
          rw [← inv_mul_sqrt_mul_log_log_eq' hn16] at hmul
          have hcancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
          have heq_lhs :
              (n : ℝ) * (A₁ * Dstar * ((n : ℝ)⁻¹ *
                Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))) =
              A₁ * Dstar * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            calc
              (n : ℝ) * (A₁ * Dstar * ((n : ℝ)⁻¹ *
                  Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))))
                  = ((n : ℝ) * (n : ℝ)⁻¹) *
                      (A₁ * Dstar * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
                    ring
              _ = A₁ * Dstar * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
                    rw [hcancel, one_mul]
          linarith
        calc
          profiledLogLik X n ω S - optimalBenchmark X Gstar n ω
              ≤ profiledLogLik X n ω S - profiledLogLik X n ω PiS := by linarith
          _ = (n : ℝ) * (popCriterion S₀ S - maxPseudoTrueValue params models S₀) -
                ((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace := hdiff_id
          _ ≤ (n : ℝ) * (-bk) +
                A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) *
                  Metric.infDist S Gstar := by
                have hmul : (n : ℝ) * (popCriterion S₀ S - maxPseudoTrueValue params models S₀) ≤
                    (n : ℝ) * (-bk) :=
                  mul_le_mul_of_nonneg_left hQ_far hn_pos.le
                linarith
          _ ≤ (n : ℝ) * (-bk) +
                A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * Dstar := by
                gcongr
          _ ≤ 0 := by linarith
      have hCnear_nn : 0 ≤ Cnear * Real.log (Real.log (n : ℝ)) :=
        mul_nonneg hCnear_pos.le (zero_lt_log_log_of_sixteen_le' hn16).le
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hfar_ne
      refine ⟨16, fun _ _ _ _ S hS ↦ ?_⟩
      rw [hfar_ne] at hS
      exact False.elim (Set.notMem_empty S hS)
  obtain ⟨N_far, hN_far⟩ := hfar_bound
  refine ⟨Cnear, hCnear_pos, ?_⟩
  filter_upwards [hae_cov] with ω hω
  filter_upwards [hω, eventually_ge_atTop (max N_far 16)] with n hn_cov hn
  have hn16 : 16 ≤ n := le_trans (le_max_right N_far 16) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := (zero_lt_log_log_of_sixteen_le' hn16).le
  refine ⟨sub_nonneg.mpr
    (optimalBenchmark_le_maxProfiledLogLik params models X hass.commonSet_nonempty hG_sub_Fk n ω),
    ?_⟩
  have hall_Fk : ∀ S ∈ covClass params (models k),
      profiledLogLik X n ω S ≤
        optimalBenchmark X Gstar n ω + Cnear * Real.log (Real.log (n : ℝ)) := by
    intro S hS
    by_cases hdist : Metric.infDist S Gstar < ηk
    · obtain ⟨PiS, hPiS, hPiS_dist⟩ :=
        hass.commonSet_compact.exists_infDist_eq_dist hass.commonSet_nonempty S
      have hPiS_Fk : PiS ∈ covClass params (models k) := hG_sub_Fk hPiS
      have hPiS_crit : popCriterion S₀ PiS = maxPseudoTrueValue params models S₀ := by
        have hmem : PiS ∈ pseudoTrueSet params models S₀ k := hG_eq ▸ hPiS
        exact (mem_pseudoTrueSet_iff.mp hmem).2.trans hVk_eq
      have hU_ge_PiS : profiledLogLik X n ω PiS ≤ optimalBenchmark X Gstar n ω := by
        rw [optimalBenchmark_def]
        have hcont_U : ContinuousOn (profiledLogLik X n ω) Gstar :=
          (continuousOn_profiledLogLik X n ω).mono
            (fun Γ hΓ ↦ posDef_of_mem_unionCovClass (hass.commonSet_subset hΓ))
        exact le_csSup (hass.commonSet_compact.bddAbove_image hcont_U)
          (Set.mem_image_of_mem _ hPiS)
      have hdiff_id : profiledLogLik X n ω S - profiledLogLik X n ω PiS =
          (n : ℝ) * (popCriterion S₀ S - maxPseudoTrueValue params models S₀) -
            ((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace := by
        have h1 := profiledLogLik_sub_mul_popCriterion_eq X n ω S₀ S
        have h2 := profiledLogLik_sub_mul_popCriterion_eq X n ω S₀ PiS
        rw [hPiS_crit] at h2
        rw [Matrix.mul_sub, Matrix.trace_sub]
        linarith
      have hinv_diff : ‖S⁻¹ - PiS⁻¹‖ ≤ params.psiMin⁻¹ ^ 2 * Metric.infDist S Gstar := by
        rw [hPiS_dist, dist_eq_norm]
        exact frobenius_norm_inv_sub_inv_le_of_mem_unionCovClass
          (covClass_subset_unionCovClass params models k hS)
          (covClass_subset_unionCovClass params models k hPiS_Fk)
      have htr_bound :
          -((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace ≤
            A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * Metric.infDist S Gstar := by
        have hn_nn : 0 ≤ (n : ℝ) / 2 := by positivity
        calc
          -((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace
              ≤ (n : ℝ) / 2 * |((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace| := by
                have hneg : -(((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace) ≤
                    |((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * (S⁻¹ - PiS⁻¹)).trace| :=
                  neg_le_abs _
                rw [abs_mul, abs_of_nonneg hn_nn] at hneg
                linarith
          _ ≤ (n : ℝ) / 2 * (‖sampleCov X n ω - S₀‖ * ‖S⁻¹ - PiS⁻¹‖) :=
                mul_le_mul_of_nonneg_left (abs_trace_mul_le_frobenius _ _) hn_nn
          _ ≤ (n : ℝ) / 2 *
                ((Ccov * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) *
                  (params.psiMin⁻¹ ^ 2 * Metric.infDist S Gstar)) := by
                gcongr
          _ = A₁ * ((n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) *
                Metric.infDist S Gstar := by
                dsimp only [A₁]; ring
          _ = A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) *
                Metric.infDist S Gstar := by
                rw [← inv_mul_sqrt_mul_log_log_eq' hn16]
                have hcancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
                calc
                  A₁ * ((n : ℝ) * ((n : ℝ)⁻¹ *
                      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))) *
                      Metric.infDist S Gstar
                      = A₁ * (((n : ℝ) * (n : ℝ)⁻¹) *
                          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) *
                          Metric.infDist S Gstar := by ring
                  _ = A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) *
                        Metric.infDist S Gstar := by rw [hcancel, one_mul]
      have hQ_near : popCriterion S₀ S - maxPseudoTrueValue params models S₀ ≤
          -ck * Metric.infDist S Gstar ^ 2 := by
        have h1 := hmargin S hS hdist
        linarith
      set d : ℝ := Metric.infDist S Gstar
      have hquad_complete :
          (n : ℝ) * (-ck * d ^ 2) + A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * d ≤
            Cnear * Real.log (Real.log (n : ℝ)) := by
        have hsq_nn : 0 ≤ (2 * (n : ℝ) * ck * d -
            A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 := sq_nonneg _
        have hsqrt_sq : Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ^ 2 =
            (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
          Real.sq_sqrt (mul_nonneg hn_pos.le hll_nn)
        have h_ident :
            4 * (n : ℝ) * ck *
              (Cnear * Real.log (Real.log (n : ℝ)) -
                ((n : ℝ) * (-ck * d ^ 2) +
                  A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * d)) =
              (2 * (n : ℝ) * ck * d -
                A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 := by
          dsimp only [Cnear]
          field_simp [hck.ne']
          linear_combination -A₁ ^ 2 * hsqrt_sq
        have hprod_nn : 0 ≤ 4 * (n : ℝ) * ck *
            (Cnear * Real.log (Real.log (n : ℝ)) -
              ((n : ℝ) * (-ck * d ^ 2) +
                A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * d)) := by
          linarith
        have h4nck_pos : 0 < 4 * (n : ℝ) * ck := by positivity
        have hdiff_nn : 0 ≤ Cnear * Real.log (Real.log (n : ℝ)) -
            ((n : ℝ) * (-ck * d ^ 2) +
              A₁ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * d) :=
          nonneg_of_mul_nonneg_right hprod_nn h4nck_pos
        linarith
      have hmul_Q : (n : ℝ) * (popCriterion S₀ S - maxPseudoTrueValue params models S₀) ≤
          (n : ℝ) * (-ck * d ^ 2) :=
        mul_le_mul_of_nonneg_left hQ_near hn_pos.le
      linarith
    · push Not at hdist
      have hS_far : S ∈ Ffar := ⟨hS, hdist⟩
      have hbound := hN_far n ω (le_trans (le_max_left N_far 16) hn) hn_cov S hS_far
      linarith
  rw [maxProfiledLogLik_def]
  have hcsup : sSup (profiledLogLik X n ω '' covClass params (models k)) ≤
      optimalBenchmark X Gstar n ω + Cnear * Real.log (Real.log (n : ℝ)) := by
    refine csSup_le (hFk_ne.image _) ?_
    rintro _ ⟨S, hS, rfl⟩
    exact hall_Fk S hS
  linarith

end LikelihoodComparisons

end Papers.arxiv_2604_07998
