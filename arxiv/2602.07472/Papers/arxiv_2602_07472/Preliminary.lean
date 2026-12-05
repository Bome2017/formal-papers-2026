module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilun Chen, Jiaqi Lu, "Bandit Allocational
   Instability", arXiv:2602.07472 (v1), https://arxiv.org/abs/2602.07472v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Bandit Allocational Instability: Preliminaries and Local Sensitivity Lower Bound

This module formalizes the foundational multi-armed bandit model, performance metrics, instance
and algorithm classes, and the information-theoretic local sensitivity lower bound on allocation
variability from:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_07472.BanditInstance`, `Papers.arxiv_2602_07472.armMean`,
  `Papers.arxiv_2602_07472.optMean`, `Papers.arxiv_2602_07472.armGap`: stochastic `K`-armed
  bandit instance, arm mean reward `μ_i`, optimal mean reward `μ^*`, and reward gap `Δ_i`.
* `Papers.arxiv_2602_07472.IsSubgaussianInstance`,
  `Papers.arxiv_2602_07472.SubgaussianClass`,
  `Papers.arxiv_2602_07472.BoundedArmSubgaussianClass`,
  `Papers.arxiv_2602_07472.twoArmGaussian`,
  `Papers.arxiv_2602_07472.twoArmGaussianScaled`: fixed-`K` and bounded-arm-count (`2 ≤ K ≤ K̄`)
  sub-Gaussian bandit instance classes `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})` and canonical
  two-armed Gaussian instances.
* `Papers.arxiv_2602_07472.History`, `Papers.arxiv_2602_07472.BanditAlgorithm`,
  `Papers.arxiv_2602_07472.BanditPolicy`,
  `Papers.arxiv_2602_07472.rewardKernel`, `Papers.arxiv_2602_07472.interactionMeasure`:
  inductive `t`-round trajectory spaces, Markov decision rules, multi-arm policy families, reward
  kernels, and the induced `T`-round interaction probability measure `P_{ν, π}`.
* `Papers.arxiv_2602_07472.pullCount`, `Papers.arxiv_2602_07472.rewardSum`,
  `Papers.arxiv_2602_07472.totalReward`, `Papers.arxiv_2602_07472.empiricalMean`,
  `Papers.arxiv_2602_07472.expectedPulls`, `Papers.arxiv_2602_07472.inferiorPulls`: arm pull
  counts `N_{i, t}`, cumulative rewards, total cumulative reward `\sum_{s=1}^t r_s`, empirical
  means `\widehat{μ}_{i, t}`, expected pull counts `𝔼_ν[N_{i, T}]`, and `g_T(Δ)`.
* `Papers.arxiv_2602_07472.pseudoRegret`, `Papers.arxiv_2602_07472.randomPseudoRegret`,
  `Papers.arxiv_2602_07472.integral_totalReward_add_pseudoRegret`,
  `Papers.arxiv_2602_07472.armPullStdDev`, `Papers.arxiv_2602_07472.allocVariability`,
  `Papers.arxiv_2602_07472.twoArmVariability`, `Papers.arxiv_2602_07472.regretVariability`,
  `Papers.arxiv_2602_07472.worstCaseRegret`, `Papers.arxiv_2602_07472.worstCaseVariability`,
  `Papers.arxiv_2602_07472.worstCaseRegretVariability`,
  `Papers.arxiv_2602_07472.policyWorstCaseRegret`,
  `Papers.arxiv_2602_07472.policyWorstCaseVariability`,
  `Papers.arxiv_2602_07472.policyWorstCaseRegretVariability`: instance-dependent and minimax
  regret and allocation variability metrics, together with Wald's identity relating expected
  cumulative reward and pseudo-regret.
* `Papers.arxiv_2602_07472.IsRegularAlgorithm`, `Papers.arxiv_2602_07472.IsRegularPolicy`,
  `Papers.arxiv_2602_07472.IsActiveLearning`,
  `Papers.arxiv_2602_07472.IsActiveLearningPolicy`: standing symmetry and exploration regularity
  conditions and active-learning sublinear regret.
* `Papers.arxiv_2602_07472.max_allocVariability_ge_of_le`,
  `Papers.arxiv_2602_07472.bretagnolle_huber_event`,
  `Papers.arxiv_2602_07472.max_exp_neg_klDiv_le_pullCount_tail_add`,
  `Papers.arxiv_2602_07472.klDiv_interactionMeasure`,
  `Papers.arxiv_2602_07472.toReal_klDiv_interactionMeasure_two_arm`,
  `Papers.arxiv_2602_07472.toReal_klDiv_interactionMeasure_twoArmGaussian`,
  `Papers.arxiv_2602_07472.half_mul_exp_neg_half_le_gaussian_tail_add`,
  `Papers.arxiv_2602_07472.half_mul_exp_neg_half_le_twoArmGaussian_tail_add`,
  `Papers.arxiv_2602_07472.max_twoArmVariability_ge_local_step`: variance-to-tail lower bound,
  Bretagnolle–Huber inequality, divergence decomposition, and local sensitivity lower bound.

## Source correspondence

* `Arxiv_main.tex`, Section 2:
  `BanditInstance`, `armMean`, `optMean`, `armGap`, `totalReward`,
  `integral_totalReward_add_pseudoRegret`, `allocVariability`, `IsSubgaussianInstance`,
  `SubgaussianClass`, `BoundedArmSubgaussianClass`, `worstCaseRegret`, `worstCaseVariability`,
  `policyWorstCaseRegret`, `policyWorstCaseVariability`, `IsRegularAlgorithm`, `IsRegularPolicy`,
  `IsActiveLearning`, `IsActiveLearningPolicy`.
* `Arxiv_main.tex`, Section 6:
  `twoArmGaussian`, `inferiorPulls`, `twoArmVariability`, `max_twoArmVariability_ge_local_step`.
* `Arxiv_main.tex`, Appendix A:
  `max_allocVariability_ge_of_le`,
  `bretagnolle_huber_event`,
  `max_exp_neg_klDiv_le_pullCount_tail_add`,
  `klDiv_interactionMeasure` and `toReal_klDiv_interactionMeasure_two_arm`,
  `half_mul_exp_neg_half_le_twoArmGaussian_tail_add`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Bandit Instances and the Sub-Gaussian Instance Class -/

/-- A `K`-armed stochastic bandit instance `ν = (ν_1, ..., ν_K)`, where each arm `i : Fin K` has a
reward distribution `ν.law i` on `ℝ` with finite first moment. -/
structure BanditInstance (K : ℕ) where
  /-- The reward probability measure `ν_i` of arm `i : Fin K`. -/
  law : Fin K → Measure ℝ
  /-- Each arm reward distribution is a probability measure. -/
  isProb : ∀ i : Fin K, IsProbabilityMeasure (law i)
  /-- Each arm reward distribution has finite first moment. -/
  integrable_id : ∀ i : Fin K, Integrable (id : ℝ → ℝ) (law i)
scoped[Papers.arxiv_2602_07472] attribute [instance] BanditInstance.isProb
open scoped Papers.arxiv_2602_07472
/-- The mean reward `μ_i = 𝔼_{X ∼ ν_i}[X]` of arm `i` in bandit instance `ν`. -/
noncomputable def armMean {K : ℕ} (ν : BanditInstance K) (i : Fin K) : ℝ := ∫ x, x ∂(ν.law i)
theorem armMean_def {K : ℕ} (ν : BanditInstance K) (i : Fin K) :
    armMean ν i = ∫ x, x ∂(ν.law i) := rfl
/-- The optimal mean reward `μ^* = \max_{i ∈ [K]} μ_i` of a bandit instance `ν`. -/
noncomputable def optMean {K : ℕ} (ν : BanditInstance K) : ℝ := ⨆ i : Fin K, armMean ν i
theorem optMean_def {K : ℕ} (ν : BanditInstance K) : optMean ν = ⨆ i : Fin K, armMean ν i := rfl
/-- Every arm's mean reward is at most the optimal mean reward `μ^*`. -/
theorem armMean_le_optMean {K : ℕ} (ν : BanditInstance K) (i : Fin K) :
    armMean ν i ≤ optMean ν := le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i
/-- Upper bound characterization of `optMean ν` when `Fin K` is nonempty. -/
theorem optMean_le_iff {K : ℕ} [Nonempty (Fin K)] (ν : BanditInstance K) (c : ℝ) :
    optMean ν ≤ c ↔ ∀ i : Fin K, armMean ν i ≤ c :=
  ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range _))
/-- When `Fin K` is nonempty, some arm attains the optimal mean reward `μ^*`. -/
theorem exists_armMean_eq_optMean {K : ℕ} [Nonempty (Fin K)] (ν : BanditInstance K) :
    ∃ i : Fin K, armMean ν i = optMean ν := exists_eq_ciSup_of_finite
/-- The mean reward gap `Δ_i = μ^* - μ_i` of arm `i` in bandit instance `ν`. -/
noncomputable def armGap {K : ℕ} (ν : BanditInstance K) (i : Fin K) : ℝ := optMean ν - armMean ν i
theorem armGap_def {K : ℕ} (ν : BanditInstance K) (i : Fin K) :
    armGap ν i = optMean ν - armMean ν i := rfl
/-- The mean reward gap `Δ_i = μ^* - μ_i` is always nonnegative. -/
theorem armGap_nonneg {K : ℕ} (ν : BanditInstance K) (i : Fin K) : 0 ≤ armGap ν i :=
  sub_nonneg.mpr (armMean_le_optMean ν i)
/-- When `Fin K` is nonempty, an optimal arm has reward gap `0`. -/
theorem exists_armGap_eq_zero {K : ℕ} [Nonempty (Fin K)] (ν : BanditInstance K) :
    ∃ i : Fin K, armGap ν i = 0 := by
  obtain ⟨i, hi⟩ := exists_armMean_eq_optMean ν
  exact ⟨i, sub_eq_zero.mpr hi.symm⟩
/-- Membership predicate for the sub-Gaussian bandit instance class
`\mathfrak{P}_{\mathrm{sg}}(M, σ, K)`: a `K`-armed bandit instance (`K ≥ 2`) with `M > 0`,
`σ > 0`, arm means `μ_i ∈ [-M, M]`, and centered reward distributions `X - μ_i` that are
`σ`-sub-Gaussian. -/
structure IsSubgaussianInstance (M σ : ℝ) {K : ℕ} (ν : BanditInstance K) : Prop where
  /-- The instance has at least two arms (`2 ≤ K`). -/
  two_le_arms : 2 ≤ K
  /-- The mean bound parameter `M` is strictly positive. -/
  M_pos : 0 < M
  /-- The sub-Gaussian scale parameter `σ` is strictly positive. -/
  σ_pos : 0 < σ
  /-- Every arm mean `μ_i` lies in `[-M, M]`. -/
  mean_mem_Icc : ∀ i : Fin K, armMean ν i ∈ Set.Icc (-M) M
  /-- For every arm `i`, the centered reward `x ↦ x - μ_i` has a sub-Gaussian moment-generating
  function with variance proxy `σ ^ 2`. -/
  hasSubgaussianMGF : ∀ i : Fin K,
    HasSubgaussianMGF (fun x ↦ x - armMean ν i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (ν.law i)
/-- The class `\mathfrak{P}_{\mathrm{sg}}(M, σ, K)` of `K`-armed `σ`-sub-Gaussian bandit instances
with arm means bounded in `[-M, M]`. -/
def SubgaussianClass (M σ : ℝ) (K : ℕ) : Set (BanditInstance K) := {ν | IsSubgaussianInstance M σ ν}
theorem subgaussianClass_def (M σ : ℝ) (K : ℕ) :
    SubgaussianClass M σ K = {ν | IsSubgaussianInstance M σ ν} := rfl
@[simp, grind =]
theorem mem_subgaussianClass_iff {M σ : ℝ} {K : ℕ} {ν : BanditInstance K} :
    ν ∈ SubgaussianClass M σ K ↔ IsSubgaussianInstance M σ ν := Iff.rfl
/-- In any instance `ν ∈ SubgaussianClass M σ K`, the optimal mean `μ^*` lies in `[-M, M]`. -/
theorem IsSubgaussianInstance.optMean_mem_Icc {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) : optMean ν ∈ Set.Icc (-M) M := by
  have hK : 2 ≤ K := hν.two_le_arms
  let i₀ : Fin K := ⟨0, by omega⟩
  have _ : Nonempty (Fin K) := ⟨i₀⟩
  exact ⟨(hν.mean_mem_Icc i₀).1.trans (armMean_le_optMean ν i₀),
    (optMean_le_iff ν M).mpr fun i ↦ (hν.mean_mem_Icc i).2⟩
/-- In any instance `ν ∈ SubgaussianClass M σ K`, every arm gap satisfies `Δ_i ≤ 2 * M`. -/
theorem IsSubgaussianInstance.armGap_le_two_mul {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) (i : Fin K) : armGap ν i ≤ 2 * M := by
  rw [armGap_def]; linarith [hν.optMean_mem_Icc.2, (hν.mean_mem_Icc i).1]
/-- For a univariate Gaussian distribution `gaussianReal m v` with `v ≤ c`, the centered random
variable `x ↦ x - m` has a sub-Gaussian MGF with parameter `c`. -/
theorem hasSubgaussianMGF_sub_mean_gaussianReal (m : ℝ) {v c : ℝ≥0} (hvc : v ≤ c) :
    HasSubgaussianMGF (fun x ↦ x - m) c (gaussianReal m v) := by
  rw [← HasSubgaussianMGF.id_map_iff (by fun_prop), gaussianReal_map_sub_const, sub_self]
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]; dsimp only; rw [zero_mul, zero_add]; gcongr
/-- Constant `K`-armed Gaussian bandit instance where every arm has distribution
`gaussianReal m v`. -/
noncomputable def constGaussianInstance (K : ℕ) (m : ℝ) (v : ℝ≥0) : BanditInstance K where
  law _ := gaussianReal m v
  isProb _ := inferInstance
  integrable_id _ := (memLp_id_gaussianReal 1).integrable le_rfl
@[simp]
theorem armMean_constGaussianInstance {K : ℕ} (m : ℝ) (v : ℝ≥0) (i : Fin K) :
    armMean (constGaussianInstance K m v) i = m := by simp [armMean_def, constGaussianInstance]
/-- The class `SubgaussianClass M σ K` is nonempty whenever `2 ≤ K`, `0 < M`, and `0 < σ`. -/
theorem subgaussianClass_nonempty {M σ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ) :
    (SubgaussianClass M σ K).Nonempty := by
  refine ⟨constGaussianInstance K 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)),
    hK, hM, hσ, fun _ ↦ by simp [hM.le], fun i ↦ ?_⟩
  rw [armMean_constGaussianInstance]; exact hasSubgaussianMGF_sub_mean_gaussianReal 0 le_rfl
/-- Canonical two-armed unit-variance Gaussian bandit instance `ν(Δ) = (𝒩(0, 1), 𝒩(-Δ, 1))`
parameterized by the mean reward gap `Δ`. -/
noncomputable def twoArmGaussian (Δ : ℝ) : BanditInstance 2 where
  law i := if i = 0 then gaussianReal 0 1 else gaussianReal (-Δ) 1
  isProb _ := by split_ifs <;> infer_instance
  integrable_id _ := by split_ifs <;> exact (memLp_id_gaussianReal 1).integrable le_rfl
/-- General variance-`σ^2` two-armed Gaussian bandit instance `(𝒩(0, σ^2), 𝒩(-Δ, σ^2))`. -/
noncomputable def twoArmGaussianScaled (σ Δ : ℝ) : BanditInstance 2 where
  law i :=
    if i = 0 then gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    else gaussianReal (-Δ) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  isProb _ := by split_ifs <;> infer_instance
  integrable_id _ := by split_ifs <;> exact (memLp_id_gaussianReal 1).integrable le_rfl
@[simp, grind =]
theorem twoArmGaussian_law_zero (Δ : ℝ) : (twoArmGaussian Δ).law 0 = gaussianReal 0 1 := rfl
@[simp, grind =]
theorem twoArmGaussian_law_one (Δ : ℝ) : (twoArmGaussian Δ).law 1 = gaussianReal (-Δ) 1 := rfl
@[simp, grind =]
theorem twoArmGaussianScaled_law_zero (σ Δ : ℝ) :
    (twoArmGaussianScaled σ Δ).law 0 = gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := rfl
@[simp, grind =]
theorem twoArmGaussianScaled_law_one (σ Δ : ℝ) :
    (twoArmGaussianScaled σ Δ).law 1 = gaussianReal (-Δ) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := rfl
theorem twoArmGaussianScaled_one (Δ : ℝ) : twoArmGaussianScaled 1 Δ = twoArmGaussian Δ := by
  have h1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
  simp only [twoArmGaussianScaled, twoArmGaussian, h1]
@[simp, grind =]
theorem armMean_twoArmGaussian_zero (Δ : ℝ) : armMean (twoArmGaussian Δ) 0 = 0 := by
  simp [armMean_def]
@[simp, grind =]
theorem armMean_twoArmGaussian_one (Δ : ℝ) : armMean (twoArmGaussian Δ) 1 = -Δ := by
  simp [armMean_def]
@[simp, grind =]
theorem armMean_twoArmGaussianScaled_zero (σ Δ : ℝ) :
    armMean (twoArmGaussianScaled σ Δ) 0 = 0 := by simp [armMean_def]
@[simp, grind =]
theorem armMean_twoArmGaussianScaled_one (σ Δ : ℝ) :
    armMean (twoArmGaussianScaled σ Δ) 1 = -Δ := by simp [armMean_def]
/-- For `Δ ≥ 0`, arm `0` is optimal in `twoArmGaussian Δ`, with optimal mean `0`. -/
@[simp]
theorem optMean_twoArmGaussian_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    optMean (twoArmGaussian Δ) = 0 := by
  refine le_antisymm ((optMean_le_iff _ 0).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [hΔ]
  · simpa using armMean_le_optMean (twoArmGaussian Δ) 0
/-- For `Δ ≥ 0`, arm `0` has reward gap `0` in `twoArmGaussian Δ`. -/
@[simp]
theorem armGap_twoArmGaussian_zero_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    armGap (twoArmGaussian Δ) 0 = 0 := by simp [armGap_def, optMean_twoArmGaussian_of_nonneg hΔ]
/-- For `Δ ≥ 0`, arm `1` (the inferior arm) has reward gap `Δ` in `twoArmGaussian Δ`. -/
@[simp]
theorem armGap_twoArmGaussian_one_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    armGap (twoArmGaussian Δ) 1 = Δ := by simp [armGap_def, optMean_twoArmGaussian_of_nonneg hΔ]
/-- For `0 < M`, `1 ≤ σ`, and `Δ ∈ [0, M]`, `twoArmGaussian Δ` belongs to
`SubgaussianClass M σ 2`. -/
theorem isSubgaussianInstance_twoArmGaussian {M σ Δ : ℝ} (hM : 0 < M) (hσ : 1 ≤ σ)
    (hΔ0 : 0 ≤ Δ) (hΔM : Δ ≤ M) : IsSubgaussianInstance M σ (twoArmGaussian Δ) where
  two_le_arms := le_rfl
  M_pos := hM
  σ_pos := zero_lt_one.trans_le hσ
  mean_mem_Icc i := by
    fin_cases i
    · simp [hM.le]
    · simp only [Fin.mk_one, armMean_twoArmGaussian_one, Set.mem_Icc, neg_le_neg_iff]
      exact ⟨hΔM, by linarith⟩
  hasSubgaussianMGF i := by
    have h1 : (1 : ℝ≥0) ≤ NNReal.mk (σ ^ 2) (sq_nonneg σ) := by exact_mod_cast one_le_pow₀ hσ
    fin_cases i
    · simpa using hasSubgaussianMGF_sub_mean_gaussianReal 0 h1
    · simpa using hasSubgaussianMGF_sub_mean_gaussianReal (-Δ) h1
/-- For any `0 < M`, `0 < σ`, and `Δ ∈ [0, M]`, the scaled two-armed Gaussian instance
`twoArmGaussianScaled σ Δ` belongs to `SubgaussianClass M σ 2`. -/
theorem isSubgaussianInstance_twoArmGaussianScaled {M σ Δ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hΔ0 : 0 ≤ Δ) (hΔM : Δ ≤ M) : IsSubgaussianInstance M σ (twoArmGaussianScaled σ Δ) where
  two_le_arms := le_rfl
  M_pos := hM
  σ_pos := hσ
  mean_mem_Icc i := by
    fin_cases i
    · simp [hM.le]
    · simp only [Fin.mk_one, armMean_twoArmGaussianScaled_one, Set.mem_Icc, neg_le_neg_iff]
      exact ⟨hΔM, by linarith⟩
  hasSubgaussianMGF i := by
    fin_cases i
    · simpa using hasSubgaussianMGF_sub_mean_gaussianReal 0 le_rfl
    · simpa using hasSubgaussianMGF_sub_mean_gaussianReal (-Δ) le_rfl

/-! ### 2. Histories, Bandit Algorithms, and Interaction Measures -/

/-- The observed `t`-round history space `\mathcal{H}_t` of a `K`-armed bandit process, defined
inductively so that `History K (t + 1) = (History K t × Fin K) × ℝ`. -/
@[reducible] def History (K : ℕ) : ℕ → Type
  | 0 => PUnit
  | t + 1 => (History K t × Fin K) × ℝ
/-- Product measurable space structure on `History K t`. -/
instance instMeasurableSpaceHistory (K : ℕ) : (t : ℕ) → MeasurableSpace (History K t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | t + 1 =>
    let _ : MeasurableSpace (History K t) := instMeasurableSpaceHistory K t
    inferInstanceAs (MeasurableSpace ((History K t × Fin K) × ℝ))
/-- Standard Borel space structure on `History K t`. -/
instance instStandardBorelSpaceHistory (K : ℕ) : (t : ℕ) → StandardBorelSpace (History K t)
  | 0 => inferInstanceAs (StandardBorelSpace PUnit)
  | t + 1 =>
    let _ : MeasurableSpace (History K t) := instMeasurableSpaceHistory K t
    have _ : StandardBorelSpace (History K t) := instStandardBorelSpaceHistory K t
    inferInstanceAs (StandardBorelSpace ((History K t × Fin K) × ℝ))
/-- A `K`-armed bandit algorithm `π`, specifying for each horizon `T` and round `t` a Markov
decision kernel `π.rule T t` from observed `t`-round histories `History K t` to actions `Fin K`. -/
structure BanditAlgorithm (K : ℕ) where
  /-- The decision kernel at round `t` for horizon `T`, mapping a `t`-round history to a
  probability distribution over arms `Fin K`. -/
  rule : (T : ℕ) → (t : ℕ) → Kernel (History K t) (Fin K)
  /-- Each decision kernel is a Markov kernel. -/
  isMarkovKernel : ∀ T t, IsMarkovKernel (rule T t)
scoped[Papers.arxiv_2602_07472] attribute [instance] BanditAlgorithm.isMarkovKernel
/-- The environment reward kernel at round `t`, which given a history-action pair
`(h, a) : History K t × Fin K` draws a reward from `ν.law a`. -/
noncomputable def rewardKernel {K : ℕ} (ν : BanditInstance K) (t : ℕ) :
    Kernel (History K t × Fin K) ℝ :=
  Kernel.comap (Kernel.ofFunOfCountable fun i : Fin K ↦ ν.law i) Prod.snd measurable_snd
@[simp, grind =]
theorem rewardKernel_apply {K : ℕ} (ν : BanditInstance K) (t : ℕ) (ha : History K t × Fin K) :
    rewardKernel ν t ha = ν.law ha.2 := rfl
instance instIsMarkovKernelRewardKernel {K : ℕ} (ν : BanditInstance K) (t : ℕ) :
    IsMarkovKernel (rewardKernel ν t) := ⟨fun ha ↦ by rw [rewardKernel_apply]; infer_instance⟩
/-- The probability measure on `t`-round histories `History K t` induced by running algorithm `π`
with horizon parameter `T` on bandit instance `ν` for `t` rounds. -/
noncomputable def interactionMeasureAux {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) : (t : ℕ) → Measure (History K t)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => (interactionMeasureAux π ν T t ⊗ₘ π.rule T t) ⊗ₘ rewardKernel ν t
@[simp]
theorem interactionMeasureAux_zero {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) : interactionMeasureAux π ν T 0 = Measure.dirac PUnit.unit := rfl
theorem interactionMeasureAux_succ {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T t : ℕ) :
    interactionMeasureAux π ν T (t + 1) =
      (interactionMeasureAux π ν T t ⊗ₘ π.rule T t) ⊗ₘ rewardKernel ν t := rfl
instance instIsProbabilityMeasureInteractionMeasureAux {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (T : ℕ) :
    (t : ℕ) → IsProbabilityMeasure (interactionMeasureAux π ν T t)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | t + 1 =>
    have _ : IsProbabilityMeasure (interactionMeasureAux π ν T t) :=
      instIsProbabilityMeasureInteractionMeasureAux π ν T t
    inferInstanceAs
      (IsProbabilityMeasure ((interactionMeasureAux π ν T t ⊗ₘ π.rule T t) ⊗ₘ rewardKernel ν t))
/-- The `T`-round interaction probability measure `P_{ν, π}` on `History K T` induced by running
bandit algorithm `π` on bandit instance `ν` over horizon `T`. -/
noncomputable def interactionMeasure {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) : Measure (History K T) := interactionMeasureAux π ν T T
theorem interactionMeasure_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    interactionMeasure π ν T = interactionMeasureAux π ν T T := rfl
instance instIsProbabilityMeasureInteractionMeasure {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (T : ℕ) : IsProbabilityMeasure (interactionMeasure π ν T) :=
  instIsProbabilityMeasureInteractionMeasureAux π ν T T
/-- The pull count `N_{i, t} = \sum_{s = 1}^t \mathbf{1}\{A_s = i\}` of arm `i` up to round `t`
along a `t`-round history. -/
def pullCount {K : ℕ} (i : Fin K) : (t : ℕ) → History K t → ℕ
  | 0, _ => 0
  | t + 1, ((h, a), _) => pullCount i t h + if a = i then 1 else 0
@[simp]
theorem pullCount_zero {K : ℕ} (i : Fin K) (h : History K 0) : pullCount i 0 h = 0 := rfl
@[simp]
theorem pullCount_succ {K : ℕ} (i : Fin K) (t : ℕ) (h : History K t) (a : Fin K) (r : ℝ) :
    pullCount i (t + 1) ((h, a), r) = pullCount i t h + if a = i then 1 else 0 := rfl
/-- The pull count `pullCount i t` is measurable for every arm `i` and round `t`. -/
@[fun_prop]
theorem measurable_pullCount {K : ℕ} (i : Fin K) : (t : ℕ) → Measurable (pullCount i t)
  | 0 => measurable_const
  | t + 1 => by
    have hm := measurable_pullCount i t; change Measurable (fun p : (History K t × Fin K) × ℝ ↦
      pullCount i t p.1.1 + if p.1.2 = i then 1 else 0)
    exact Measurable.add (hm.comp (measurable_fst.comp measurable_fst))
      (Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton i))
        measurable_const measurable_const)
/-- The real-valued pull count `fun h ↦ (pullCount i t h : ℝ)` is measurable. -/
@[fun_prop]
theorem measurable_coe_pullCount {K : ℕ} (i : Fin K) (t : ℕ) :
    Measurable (fun h : History K t ↦ (pullCount i t h : ℝ)) :=
  measurable_from_nat.comp (measurable_pullCount i t)
/-- At round `t`, each arm's pull count is at most `t`. -/
theorem pullCount_le {K : ℕ} (i : Fin K) : (t : ℕ) → (h : History K t) → pullCount i t h ≤ t
  | 0, _ => le_rfl
  | t + 1, ((h, a), _) => by
    simp only [pullCount_succ]; have ih := pullCount_le i t h; split_ifs <;> omega
/-- The sum of pull counts across all `K` arms after `t` rounds equals `t`. -/
theorem sum_pullCount {K : ℕ} : (t : ℕ) → (h : History K t) → ∑ i : Fin K, pullCount i t h = t
  | 0, _ => by simp
  | t + 1, ((h, a), r) => by
    simp only [pullCount_succ, Finset.sum_add_distrib, sum_pullCount t h, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
/-- In a two-armed bandit (`K = 2`), the pull counts of arm `0` and arm `1` sum to `t`. -/
theorem pullCount_zero_add_pullCount_one (t : ℕ) (h : History 2 t) :
    pullCount 0 t h + pullCount 1 t h = t := by simpa [Fin.sum_univ_two] using sum_pullCount t h
/-- The real-valued pull count `fun h ↦ (pullCount i t h : ℝ)` belongs to `L^p` for every `p` under
any finite measure on `History K t`. -/
theorem memLp_pullCount {K : ℕ} (i : Fin K) (t : ℕ) (μ : Measure (History K t))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) :
    MemLp (fun h : History K t ↦ (pullCount i t h : ℝ)) p μ :=
  memLp_of_bounded (a := 0) (b := (t : ℝ))
    (ae_of_all μ fun h ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (pullCount_le i t h)⟩)
    (measurable_coe_pullCount i t).aestronglyMeasurable p
/-- The real-valued pull count `fun h ↦ (pullCount i t h : ℝ)` is integrable under any finite
measure on `History K t`. -/
theorem integrable_pullCount {K : ℕ} (i : Fin K) (t : ℕ) (μ : Measure (History K t))
    [IsFiniteMeasure μ] : Integrable (fun h : History K t ↦ (pullCount i t h : ℝ)) μ :=
  (memLp_pullCount i t μ 1).integrable le_rfl
/-- The cumulative reward `\sum_{s = 1}^t r_s \mathbf{1}\{A_s = i\}` collected from arm `i` up to
round `t`. -/
def rewardSum {K : ℕ} (i : Fin K) : (t : ℕ) → History K t → ℝ
  | 0, _ => 0
  | t + 1, ((h, a), r) => rewardSum i t h + if a = i then r else 0
@[simp]
theorem rewardSum_zero {K : ℕ} (i : Fin K) (h : History K 0) : rewardSum i 0 h = 0 := rfl
@[simp]
theorem rewardSum_succ {K : ℕ} (i : Fin K) (t : ℕ) (h : History K t) (a : Fin K) (r : ℝ) :
    rewardSum i (t + 1) ((h, a), r) = rewardSum i t h + if a = i then r else 0 := rfl
@[fun_prop]
theorem measurable_rewardSum {K : ℕ} (i : Fin K) : (t : ℕ) → Measurable (rewardSum i t)
  | 0 => measurable_const
  | t + 1 => by
    have hm := measurable_rewardSum i t; change Measurable (fun p : (History K t × Fin K) × ℝ ↦
      rewardSum i t p.1.1 + if p.1.2 = i then p.2 else 0)
    exact Measurable.add (hm.comp (measurable_fst.comp measurable_fst))
      (Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton i))
        measurable_snd measurable_const)
/-- The total cumulative reward `\sum_{s = 1}^t r_s` collected across all arms up to round `t`. -/
def totalReward {K : ℕ} (t : ℕ) (h : History K t) : ℝ := ∑ i : Fin K, rewardSum i t h
theorem totalReward_def {K : ℕ} (t : ℕ) (h : History K t) :
    totalReward t h = ∑ i : Fin K, rewardSum i t h := rfl
@[simp]
theorem totalReward_zero {K : ℕ} (h : History K 0) : totalReward 0 h = 0 := by simp [totalReward]
@[simp]
theorem totalReward_succ {K : ℕ} (t : ℕ) (h : History K t) (a : Fin K) (r : ℝ) :
    totalReward (t + 1) ((h, a), r) = totalReward t h + r := by
  simp [totalReward, rewardSum_succ, Finset.sum_add_distrib]
@[fun_prop]
theorem measurable_totalReward {K : ℕ} (t : ℕ) : Measurable (totalReward (K := K) t) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_rewardSum i t
/-- The empirical mean reward `\widehat{μ}_{i, t}` of arm `i` after `t` rounds (taking value `0`
when `N_{i, t} = 0`). -/
noncomputable def empiricalMean {K : ℕ} (i : Fin K) (t : ℕ) (h : History K t) : ℝ :=
  rewardSum i t h / (pullCount i t h : ℝ)
theorem empiricalMean_def {K : ℕ} (i : Fin K) (t : ℕ) (h : History K t) :
    empiricalMean i t h = rewardSum i t h / (pullCount i t h : ℝ) := rfl
@[fun_prop]
theorem measurable_empiricalMean {K : ℕ} (i : Fin K) (t : ℕ) : Measurable (empiricalMean i t) :=
  (measurable_rewardSum i t).div (measurable_coe_pullCount i t)

/-! ### 3. Performance Metrics: Expected Pulls, Regret, and Allocation Variability -/

/-- Expected pull count `𝔼_{ν, π}[N_{i, t}]` of arm `i` after `t` rounds under horizon parameter
`T`. -/
noncomputable def expectedPullsAux {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T t : ℕ) (i : Fin K) : ℝ := ∫ h, (pullCount i t h : ℝ) ∂(interactionMeasureAux π ν T t)
/-- Expected pull count `𝔼_{ν, π}[N_{i, T}]` of arm `i` over horizon `T`. -/
noncomputable def expectedPulls {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : ℝ := ∫ h, (pullCount i T h : ℝ) ∂(interactionMeasure π ν T)
theorem expectedPulls_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) :
    expectedPulls π ν T i = ∫ h, (pullCount i T h : ℝ) ∂(interactionMeasure π ν T) := rfl
theorem expectedPulls_eq_expectedPullsAux {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : expectedPulls π ν T i = expectedPullsAux π ν T T i := rfl
@[simp]
theorem expectedPullsAux_zero {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : expectedPullsAux π ν T 0 i = 0 := by
  simp [expectedPullsAux, integral_zero]
@[simp]
theorem expectedPulls_zero {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (i : Fin K) :
    expectedPulls π ν 0 i = 0 := expectedPullsAux_zero π ν 0 i
theorem expectedPullsAux_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T t : ℕ) (i : Fin K) : 0 ≤ expectedPullsAux π ν T t i :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _
theorem expectedPulls_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : 0 ≤ expectedPulls π ν T i := expectedPullsAux_nonneg π ν T T i
theorem expectedPullsAux_le {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T t : ℕ) (i : Fin K) : expectedPullsAux π ν T t i ≤ t := by
  calc expectedPullsAux π ν T t i
      ≤ ∫ _, (t : ℝ) ∂(interactionMeasureAux π ν T t) :=
        integral_mono (integrable_pullCount i t _) (integrable_const _) fun h ↦
          Nat.cast_le.mpr (pullCount_le i t h)
    _ = t := by simp
theorem expectedPulls_le {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : expectedPulls π ν T i ≤ T := expectedPullsAux_le π ν T T i
/-- One-step recursion for expected pull counts:
`𝔼[N_{i, t + 1}] = 𝔼[N_{i, t}] + (P_t ⊗ₘ π_t)({(h, a) | a = i})`. -/
theorem expectedPullsAux_succ {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T t : ℕ) (i : Fin K) :
    expectedPullsAux π ν T (t + 1) i =
      expectedPullsAux π ν T t i +
        (interactionMeasureAux π ν T t ⊗ₘ π.rule T t).real {ha | ha.2 = i} := by
  set μt := interactionMeasureAux π ν T t
  set ρ := μt ⊗ₘ π.rule T t
  have hfst₁ : (ρ ⊗ₘ rewardKernel ν t).fst = ρ := Measure.fst_compProd ρ (rewardKernel ν t)
  have hfst₂ : ρ.fst = μt := Measure.fst_compProd μt (π.rule T t)
  let f : History K t × Fin K → ℝ :=
    fun ha ↦ (pullCount i t ha.1 : ℝ) + if ha.2 = i then 1 else 0
  have hf_meas : Measurable f :=
    Measurable.add ((measurable_coe_pullCount i t).comp measurable_fst)
      (Measurable.ite (measurable_snd (measurableSet_singleton i))
        measurable_const measurable_const)
  have hpull : (fun p : History K (t + 1) ↦ (pullCount i (t + 1) p : ℝ)) =
      fun p : (History K t × Fin K) × ℝ ↦ f p.1 := by
    ext ⟨⟨h, a⟩, r⟩; simp only [pullCount_succ, Nat.cast_add, f]; split_ifs <;> simp
  have hstep : expectedPullsAux π ν T (t + 1) i = ∫ ha, f ha ∂ρ := by
    unfold expectedPullsAux
    rw [interactionMeasureAux_succ, hpull, ← hfst₁, Measure.fst,
      integral_map measurable_fst.aemeasurable hf_meas.aestronglyMeasurable]
  rw [hstep]
  have hint₁ : Integrable (fun ha : History K t × Fin K ↦ (pullCount i t ha.1 : ℝ)) ρ := by
    have h := integrable_pullCount i t μt
    rwa [← hfst₂, Measure.fst, integrable_map_measure h.aestronglyMeasurable
      measurable_fst.aemeasurable] at h
  have hs_meas : MeasurableSet {ha : History K t × Fin K | ha.2 = i} :=
    measurable_snd (measurableSet_singleton i)
  have hind_eq : (fun ha : History K t × Fin K ↦ if ha.2 = i then (1 : ℝ) else 0) =
      Set.indicator {ha : History K t × Fin K | ha.2 = i} (fun _ ↦ (1 : ℝ)) := by
    ext ha; simp [Set.indicator]
  have hint₂ : Integrable (fun ha : History K t × Fin K ↦ if ha.2 = i then (1 : ℝ) else 0) ρ := by
    rw [hind_eq]; exact (integrable_const (1 : ℝ)).indicator hs_meas
  change ∫ ha, ((pullCount i t ha.1 : ℝ) + if ha.2 = i then (1 : ℝ) else 0) ∂ρ = _
  rw [integral_add hint₁ hint₂]
  congr 1
  · change ∫ ha, (pullCount i t ha.1 : ℝ) ∂ρ = ∫ h, (pullCount i t h : ℝ) ∂μt
    rw [← hfst₂, Measure.fst, integral_map measurable_fst.aemeasurable
      (measurable_coe_pullCount i t).aestronglyMeasurable]
  · rw [hind_eq, integral_indicator_const _ hs_meas, smul_eq_mul, mul_one]
/-- Integrability and Wald identity for `rewardSum i t` under `interactionMeasureAux π ν T t`. -/
theorem integrable_and_integral_rewardSumAux {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (T : ℕ) (i : Fin K) :
    (t : ℕ) → Integrable (rewardSum i t) (interactionMeasureAux π ν T t) ∧
      ∫ h, rewardSum i t h ∂(interactionMeasureAux π ν T t) =
        armMean ν i * expectedPullsAux π ν T t i
  | 0 => ⟨by simp [rewardSum], by simp⟩
  | t + 1 => by
    obtain ⟨ih_int, ih_eq⟩ := integrable_and_integral_rewardSumAux π ν T i t
    set μt := interactionMeasureAux π ν T t
    set ρ := μt ⊗ₘ π.rule T t
    set P := ρ ⊗ₘ rewardKernel ν t
    have hfst₁ : P.fst = ρ := Measure.fst_compProd ρ (rewardKernel ν t)
    have hfst₂ : ρ.fst = μt := Measure.fst_compProd μt (π.rule T t)
    let g₁ : (History K t × Fin K) × ℝ → ℝ := fun p ↦ rewardSum i t p.1.1
    let g₂ : (History K t × Fin K) × ℝ → ℝ := fun p ↦ if p.1.2 = i then p.2 else 0
    have hrew : rewardSum i (t + 1) = fun p ↦ g₁ p + g₂ p := by
      ext ⟨⟨h, a⟩, r⟩; rfl
    have hg₁_int_ρ : Integrable (fun ha : History K t × Fin K ↦ rewardSum i t ha.1) ρ := by
      rwa [← hfst₂, Measure.fst, integrable_map_measure ih_int.aestronglyMeasurable
        measurable_fst.aemeasurable] at ih_int
    have hg₁_int : Integrable g₁ P := by
      rwa [← hfst₁, Measure.fst, integrable_map_measure hg₁_int_ρ.aestronglyMeasurable
        measurable_fst.aemeasurable] at hg₁_int_ρ
    have hg₂_meas : Measurable g₂ :=
      Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton i))
        measurable_snd measurable_const
    have hs_meas : MeasurableSet {ha : History K t × Fin K | ha.2 = i} :=
      measurable_snd (measurableSet_singleton i)
    have hg₂_int : Integrable g₂ P := by
      rw [Measure.integrable_compProd_iff hg₂_meas.aestronglyMeasurable]
      refine ⟨ae_of_all ρ fun ha ↦ ?_, ?_⟩
      · dsimp [g₂]; split_ifs with hai
        · subst hai; exact ν.integrable_id _
        · exact integrable_zero _ _ _
      · have hnorm_eq : (fun ha : History K t × Fin K ↦ ∫ r, ‖g₂ (ha, r)‖ ∂(rewardKernel ν t ha)) =
            Set.indicator {ha | ha.2 = i} (fun _ ↦ ∫ r, ‖r‖ ∂(ν.law i)) := by
          ext ha; dsimp [g₂, Set.indicator]; split_ifs with hai
          · subst hai; rfl
          · simp
        rw [hnorm_eq]; exact (integrable_const _).indicator hs_meas
    rw [interactionMeasureAux_succ, hrew]
    refine ⟨hg₁_int.add hg₂_int, ?_⟩
    rw [integral_add hg₁_int hg₂_int]
    have hint₁ : ∫ p, g₁ p ∂P = armMean ν i * expectedPullsAux π ν T t i := by
      calc ∫ p, g₁ p ∂P
          = ∫ ha, rewardSum i t ha.1 ∂ρ := by
            rw [← hfst₁, Measure.fst]
            exact (integral_map measurable_fst.aemeasurable
              ((measurable_rewardSum i t).comp measurable_fst).aestronglyMeasurable).symm
        _ = ∫ h, rewardSum i t h ∂μt := by
            rw [← hfst₂, Measure.fst]
            exact (integral_map measurable_fst.aemeasurable
              (measurable_rewardSum i t).aestronglyMeasurable).symm
        _ = armMean ν i * expectedPullsAux π ν T t i := ih_eq
    have hint₂ : ∫ p, g₂ p ∂P = armMean ν i * ρ.real {ha | ha.2 = i} := by
      rw [Measure.integral_compProd hg₂_int]
      have hfib : (fun ha : History K t × Fin K ↦ ∫ r, g₂ (ha, r) ∂(rewardKernel ν t ha)) =
          Set.indicator {ha | ha.2 = i} (fun _ ↦ armMean ν i) := by
        ext ha; dsimp [g₂, Set.indicator]; split_ifs with hai
        · subst hai; rfl
        · simp
      rw [hfib, integral_indicator_const _ hs_meas, smul_eq_mul, mul_comm]
    rw [hint₁, hint₂, expectedPullsAux_succ, mul_add]
/-- Integrability of `rewardSum i T` under `interactionMeasure π ν T`. -/
theorem integrable_rewardSum {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : Integrable (rewardSum i T) (interactionMeasure π ν T) :=
  (integrable_and_integral_rewardSumAux π ν T i T).1
/-- Wald's identity for arm `i`: `𝔼_{ν, π}[rewardSum i T] = μ_i * 𝔼_{ν, π}[N_{i, T}]`. -/
theorem integral_rewardSum {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) :
    ∫ h, rewardSum i T h ∂(interactionMeasure π ν T) = armMean ν i * expectedPulls π ν T i :=
  (integrable_and_integral_rewardSumAux π ν T i T).2
/-- Integrability of `totalReward T` under `interactionMeasure π ν T`. -/
theorem integrable_totalReward {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    Integrable (totalReward T) (interactionMeasure π ν T) := by
  unfold totalReward
  induction (Finset.univ : Finset (Fin K)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp_rw [Finset.sum_cons]; exact (integrable_rewardSum π ν T a).add ih
/-- Wald's identity for total cumulative reward:
`𝔼_{ν, π}[\sum_{s = 1}^T r_s] = \sum_{i = 1}^K μ_i * 𝔼_{ν, π}[N_{i, T}]`. -/
theorem integral_totalReward {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    ∫ h, totalReward T h ∂(interactionMeasure π ν T) =
      ∑ i : Fin K, armMean ν i * expectedPulls π ν T i := by
  unfold totalReward
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_rewardSum π ν T i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_rewardSum π ν T i
/-- The sum of expected pull counts across all `K` arms after `t` rounds equals `t`. -/
theorem sum_expectedPullsAux {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T t : ℕ) : ∑ i : Fin K, expectedPullsAux π ν T t i = t := by
  unfold expectedPullsAux
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_pullCount i t _]
  have hsum : ∀ h : History K t, (∑ i : Fin K, (pullCount i t h : ℝ)) = (t : ℝ) := fun h ↦ by
    exact_mod_cast sum_pullCount t h
  simp_rw [hsum, integral_const, probReal_univ, one_smul]
/-- The sum of expected pull counts across all `K` arms over horizon `T` equals `T`. -/
theorem sum_expectedPulls {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    ∑ i : Fin K, expectedPulls π ν T i = T := sum_expectedPullsAux π ν T T
/-- In a two-armed bandit (`K = 2`), the expected pull counts of arm `0` and arm `1` sum to `T`. -/
theorem expectedPulls_zero_add_expectedPulls_one (π : BanditAlgorithm 2) (ν : BanditInstance 2)
    (T : ℕ) : expectedPulls π ν T 0 + expectedPulls π ν T 1 = T := by
  simpa [Fin.sum_univ_two] using sum_expectedPulls π ν T
theorem expectedPulls_zero_eq_sub (π : BanditAlgorithm 2) (ν : BanditInstance 2) (T : ℕ) :
    expectedPulls π ν T 0 = (T : ℝ) - expectedPulls π ν T 1 := by
  linarith [expectedPulls_zero_add_expectedPulls_one π ν T]
/-- The expected pull count `g_T(Δ) = 𝔼_Δ[N_{2, T}]` of the second (inferior) arm in the
two-armed Gaussian bandit instance `twoArmGaussian Δ`. -/
noncomputable def inferiorPulls (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) : ℝ :=
  expectedPulls π (twoArmGaussian Δ) T 1
theorem inferiorPulls_def (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) :
    inferiorPulls π T Δ = expectedPulls π (twoArmGaussian Δ) T 1 := rfl
theorem inferiorPulls_nonneg (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) : 0 ≤ inferiorPulls π T Δ :=
  expectedPulls_nonneg π (twoArmGaussian Δ) T 1
theorem inferiorPulls_le (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) : inferiorPulls π T Δ ≤ T :=
  expectedPulls_le π (twoArmGaussian Δ) T 1
theorem expectedPulls_twoArmGaussian_zero (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) :
    expectedPulls π (twoArmGaussian Δ) T 0 = (T : ℝ) - inferiorPulls π T Δ :=
  expectedPulls_zero_eq_sub π (twoArmGaussian Δ) T
/-- The expected pseudo-regret `R_T(ν) = \sum_{i = 1}^K Δ_i 𝔼_ν[N_{i, T}]`. -/
noncomputable def pseudoRegret {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    ℝ := ∑ i : Fin K, armGap ν i * expectedPulls π ν T i
theorem pseudoRegret_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    pseudoRegret π ν T = ∑ i : Fin K, armGap ν i * expectedPulls π ν T i := rfl
/-- The sum of expected cumulative reward and expected pseudo-regret equals `T * μ^*`:
`𝔼_{ν, π}[\sum_{s = 1}^T r_s] + R_T(ν) = T * μ^*`. -/
theorem integral_totalReward_add_pseudoRegret {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (T : ℕ) :
    (∫ h, totalReward T h ∂(interactionMeasure π ν T)) + pseudoRegret π ν T =
      (T : ℝ) * optMean ν := by
  rw [integral_totalReward, pseudoRegret_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin K,
      armMean ν i * expectedPulls π ν T i + armGap ν i * expectedPulls π ν T i =
        optMean ν * expectedPulls π ν T i := fun i ↦ by rw [armGap_def]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_expectedPulls, mul_comm]
/-- Equivalence of minimizing expected pseudo-regret `R_T(ν)` and maximizing expected cumulative
reward `𝔼_{ν, π}[\sum_{s = 1}^T r_s]`: `R_T(ν) = T * μ^* - 𝔼_{ν, π}[\sum_{s = 1}^T r_s]`. -/
theorem pseudoRegret_eq_optMean_mul_sub_integral_totalReward {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (T : ℕ) :
    pseudoRegret π ν T = (T : ℝ) * optMean ν - ∫ h, totalReward T h ∂(interactionMeasure π ν T) :=
  eq_sub_of_add_eq' (integral_totalReward_add_pseudoRegret π ν T)
theorem pseudoRegret_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    0 ≤ pseudoRegret π ν T :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (armGap_nonneg ν i) (expectedPulls_nonneg π ν T i)
/-- For `Δ ≥ 0`, the expected pseudo-regret on `twoArmGaussian Δ` is `Δ * g_T(Δ)`. -/
theorem pseudoRegret_twoArmGaussian_of_nonneg (π : BanditAlgorithm 2) (T : ℕ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) : pseudoRegret π (twoArmGaussian Δ) T = Δ * inferiorPulls π T Δ := by
  simp [pseudoRegret_def, Fin.sum_univ_two, armGap_twoArmGaussian_zero_of_nonneg hΔ,
    armGap_twoArmGaussian_one_of_nonneg hΔ, inferiorPulls_def]
/-- The random pseudo-regret `\hat{R}_T(ν) = \sum_{i = 1}^K Δ_i N_{i, T}` along a `T`-round
history. -/
noncomputable def randomPseudoRegret {K : ℕ} (ν : BanditInstance K) (T : ℕ) (h : History K T) :
    ℝ := ∑ i : Fin K, armGap ν i * (pullCount i T h : ℝ)
theorem randomPseudoRegret_def {K : ℕ} (ν : BanditInstance K) (T : ℕ) (h : History K T) :
    randomPseudoRegret ν T h = ∑ i : Fin K, armGap ν i * (pullCount i T h : ℝ) := rfl
@[fun_prop]
theorem measurable_randomPseudoRegret {K : ℕ} (ν : BanditInstance K) (T : ℕ) :
    Measurable (randomPseudoRegret ν T) := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_coe_pullCount i T)
theorem randomPseudoRegret_nonneg {K : ℕ} (ν : BanditInstance K) (T : ℕ) (h : History K T) :
    0 ≤ randomPseudoRegret ν T h :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (armGap_nonneg ν i) (Nat.cast_nonneg _)
/-- The expectation of `randomPseudoRegret ν T` under `interactionMeasure π ν T` equals
`pseudoRegret π ν T`. -/
theorem integral_randomPseudoRegret {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) :
    ∫ h, randomPseudoRegret ν T h ∂(interactionMeasure π ν T) = pseudoRegret π ν T := by
  unfold randomPseudoRegret pseudoRegret expectedPulls
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_pullCount i T _).const_mul (armGap ν i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (armGap ν i) _
/-- The standard deviation `\mathrm{sd}(N_{i, T}) = \sqrt{\mathrm{Var}(N_{i, T})}` of arm `i`'s
pull count over horizon `T`. -/
noncomputable def armPullStdDev {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : ℝ :=
  √(Var[fun h : History K T ↦ (pullCount i T h : ℝ); interactionMeasure π ν T])
theorem armPullStdDev_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) :
    armPullStdDev π ν T i =
      √(Var[fun h : History K T ↦ (pullCount i T h : ℝ); interactionMeasure π ν T]) := rfl
theorem armPullStdDev_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : 0 ≤ armPullStdDev π ν T i := Real.sqrt_nonneg _
theorem sq_armPullStdDev {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) :
    armPullStdDev π ν T i ^ 2 =
      Var[fun h : History K T ↦ (pullCount i T h : ℝ); interactionMeasure π ν T] :=
  Real.sq_sqrt (variance_nonneg _ _)
/-- Since `0 ≤ N_{i, T} ≤ T`, the standard deviation of `N_{i, T}` is at most `T`. -/
theorem armPullStdDev_le {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : armPullStdDev π ν T i ≤ T := by
  have hvar : Var[fun h : History K T ↦ (pullCount i T h : ℝ); interactionMeasure π ν T] ≤
      (((T : ℝ) - 0) / 2) ^ 2 := variance_le_sq_of_bounded
      (ae_of_all _ fun h ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (pullCount_le i T h)⟩)
      (measurable_coe_pullCount i T).aemeasurable
  have hle : Var[fun h : History K T ↦ (pullCount i T h : ℝ); interactionMeasure π ν T] ≤
      (T : ℝ) ^ 2 := hvar.trans (by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; nlinarith)
  simpa [armPullStdDev_def, Real.sqrt_sq (Nat.cast_nonneg T)] using Real.sqrt_le_sqrt hle
/-- **Allocation variability** (`S_T(ν) = \max_{i ∈ [K]} \mathrm{sd}(N_{i, T})`): the largest
standard deviation of the arm pull counts across all `K` arms by time `T`. -/
noncomputable def allocVariability {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) : ℝ := ⨆ i : Fin K, armPullStdDev π ν T i
theorem allocVariability_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    allocVariability π ν T = ⨆ i : Fin K, armPullStdDev π ν T i := rfl
theorem armPullStdDev_le_allocVariability {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) (i : Fin K) : armPullStdDev π ν T i ≤ allocVariability π ν T :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i
theorem allocVariability_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    0 ≤ allocVariability π ν T := Real.iSup_nonneg fun i ↦ armPullStdDev_nonneg π ν T i
theorem allocVariability_le {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    allocVariability π ν T ≤ T :=
  Real.iSup_le (fun i ↦ armPullStdDev_le π ν T i) (Nat.cast_nonneg T)
/-- In a two-armed bandit (`K = 2`), `N_{1, T} + N_{2, T} = T` implies
`\mathrm{Var}(N_{1, T}) = \mathrm{Var}(N_{2, T})`. -/
theorem variance_pullCount_zero_eq_one (π : BanditAlgorithm 2) (ν : BanditInstance 2) (T : ℕ) :
    Var[fun h : History 2 T ↦ (pullCount 0 T h : ℝ); interactionMeasure π ν T] =
      Var[fun h : History 2 T ↦ (pullCount 1 T h : ℝ); interactionMeasure π ν T] := by
  have heq : (fun h : History 2 T ↦ (pullCount 0 T h : ℝ)) =
      fun h : History 2 T ↦ (T : ℝ) - (pullCount 1 T h : ℝ) := by
    ext h
    have hsum : (pullCount 0 T h : ℝ) + (pullCount 1 T h : ℝ) = (T : ℝ) := by
      exact_mod_cast pullCount_zero_add_pullCount_one T h
    linarith
  rw [heq]
  exact variance_const_sub (measurable_coe_pullCount 1 T).aestronglyMeasurable (T : ℝ)
/-- In a two-armed bandit (`K = 2`), both arms have identical pull-count standard deviation. -/
theorem armPullStdDev_zero_eq_one (π : BanditAlgorithm 2) (ν : BanditInstance 2) (T : ℕ) :
    armPullStdDev π ν T 0 = armPullStdDev π ν T 1 := by
  simp [armPullStdDev_def, variance_pullCount_zero_eq_one]
/-- In a two-armed bandit (`K = 2`), the allocation variability `S_T(ν)` equals the standard
deviation of arm `1`'s pull count `\mathrm{sd}(N_{2, T})`. -/
theorem allocVariability_two_eq_armPullStdDev_one (π : BanditAlgorithm 2) (ν : BanditInstance 2)
    (T : ℕ) : allocVariability π ν T = armPullStdDev π ν T 1 := by
  refine le_antisymm (ciSup_le fun i ↦ ?_) (armPullStdDev_le_allocVariability π ν T 1)
  fin_cases i
  · exact (armPullStdDev_zero_eq_one π ν T).le
  · exact le_rfl
/-- Allocation variability `S_T(Δ)` on the two-armed Gaussian instance `twoArmGaussian Δ`. -/
noncomputable def twoArmVariability (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) : ℝ :=
  allocVariability π (twoArmGaussian Δ) T
theorem twoArmVariability_def (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) :
    twoArmVariability π T Δ = allocVariability π (twoArmGaussian Δ) T := rfl
theorem twoArmVariability_eq_armPullStdDev_one (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ) :
    twoArmVariability π T Δ = armPullStdDev π (twoArmGaussian Δ) T 1 :=
  allocVariability_two_eq_armPullStdDev_one π (twoArmGaussian Δ) T
/-- The standard deviation `\mathrm{sd}(\hat{R}_T(ν))` of the random pseudo-regret. -/
noncomputable def regretVariability {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T : ℕ) : ℝ := √(Var[randomPseudoRegret ν T; interactionMeasure π ν T])
theorem regretVariability_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    regretVariability π ν T = √(Var[randomPseudoRegret ν T; interactionMeasure π ν T]) := rfl
theorem regretVariability_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (T : ℕ) :
    0 ≤ regretVariability π ν T := Real.sqrt_nonneg _
/-- On `twoArmGaussian Δ` with `Δ ≥ 0`, `\hat{R}_T = Δ N_{2, T}`, so
`\mathrm{sd}(\hat{R}_T) = Δ S_T(Δ)`. -/
theorem regretVariability_twoArmGaussian_of_nonneg (π : BanditAlgorithm 2) (T : ℕ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    regretVariability π (twoArmGaussian Δ) T = Δ * twoArmVariability π T Δ := by
  have heq : randomPseudoRegret (twoArmGaussian Δ) T =
      fun h : History 2 T ↦ Δ * (pullCount 1 T h : ℝ) := by
    ext h
    simp [randomPseudoRegret_def, Fin.sum_univ_two, armGap_twoArmGaussian_zero_of_nonneg hΔ,
      armGap_twoArmGaussian_one_of_nonneg hΔ]
  rw [regretVariability_def, heq, variance_const_mul,
    Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ, ← armPullStdDev_def,
    ← twoArmVariability_eq_armPullStdDev_one]
/-- Worst-case expected pseudo-regret `\mathcal{R}_T = \sup_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} R_T(ν)`
over `SubgaussianClass M σ K`. -/
noncomputable def worstCaseRegret {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) : ℝ :=
  sSup ((fun ν ↦ pseudoRegret π ν T) '' SubgaussianClass M σ K)
theorem worstCaseRegret_def {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) :
    worstCaseRegret π M σ T = sSup ((fun ν ↦ pseudoRegret π ν T) '' SubgaussianClass M σ K) := rfl
/-- Worst-case allocation variability `\mathcal{S}_T = \sup_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} S_T(ν)`
over `SubgaussianClass M σ K`. -/
noncomputable def worstCaseVariability {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) : ℝ :=
  sSup ((fun ν ↦ allocVariability π ν T) '' SubgaussianClass M σ K)
theorem worstCaseVariability_def {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) :
    worstCaseVariability π M σ T =
      sSup ((fun ν ↦ allocVariability π ν T) '' SubgaussianClass M σ K) := rfl
/-- Worst-case random pseudo-regret standard deviation
`\sup_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} \mathrm{sd}(\hat{R}_T(ν))` over `SubgaussianClass M σ K`. -/
noncomputable def worstCaseRegretVariability {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) :
    ℝ := sSup ((fun ν ↦ regretVariability π ν T) '' SubgaussianClass M σ K)
theorem worstCaseRegretVariability_def {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) :
    worstCaseRegretVariability π M σ T =
      sSup ((fun ν ↦ regretVariability π ν T) '' SubgaussianClass M σ K) := rfl
/-- For any `ν ∈ SubgaussianClass M σ K` and `T`-round history `h`, the random pseudo-regret is
bounded by `2 * M * T`. -/
theorem IsSubgaussianInstance.randomPseudoRegret_le {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) (T : ℕ) (h : History K T) :
    randomPseudoRegret ν T h ≤ 2 * M * T := by
  calc randomPseudoRegret ν T h
      ≤ ∑ i : Fin K, (2 * M) * (pullCount i T h : ℝ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hν.armGap_le_two_mul i) (Nat.cast_nonneg _)
    _ = 2 * M * ∑ i : Fin K, (pullCount i T h : ℝ) := by rw [← Finset.mul_sum]
    _ = 2 * M * T := by congr 1; exact_mod_cast sum_pullCount T h
/-- For any `ν ∈ SubgaussianClass M σ K`, the expected pseudo-regret satisfies
`R_T(ν) ≤ 2 * M * T`. -/
theorem IsSubgaussianInstance.pseudoRegret_le {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) (π : BanditAlgorithm K) (T : ℕ) :
    pseudoRegret π ν T ≤ 2 * M * T := by
  calc pseudoRegret π ν T
      ≤ ∑ i : Fin K, (2 * M) * expectedPulls π ν T i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hν.armGap_le_two_mul i) (expectedPulls_nonneg π ν T i)
    _ = 2 * M * ∑ i : Fin K, expectedPulls π ν T i := by rw [← Finset.mul_sum]
    _ = 2 * M * T := by rw [sum_expectedPulls]
/-- For any `ν ∈ SubgaussianClass M σ K`, the random pseudo-regret standard deviation satisfies
`\mathrm{sd}(\hat{R}_T(ν)) ≤ 2 * M * T`. -/
theorem IsSubgaussianInstance.regretVariability_le {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) (π : BanditAlgorithm K) (T : ℕ) :
    regretVariability π ν T ≤ 2 * M * T := by
  have hM : 0 ≤ 2 * M * (T : ℝ) := by have := hν.M_pos.le; positivity
  have hvar : Var[randomPseudoRegret ν T; interactionMeasure π ν T] ≤
      ((2 * M * (T : ℝ) - 0) / 2) ^ 2 := variance_le_sq_of_bounded
      (ae_of_all _ fun h ↦ ⟨randomPseudoRegret_nonneg ν T h, hν.randomPseudoRegret_le T h⟩)
      (measurable_randomPseudoRegret ν T).aemeasurable
  have hle : Var[randomPseudoRegret ν T; interactionMeasure π ν T] ≤ (2 * M * (T : ℝ)) ^ 2 :=
    hvar.trans (by nlinarith)
  simpa [regretVariability_def, Real.sqrt_sq hM] using Real.sqrt_le_sqrt hle
theorem bddAbove_pseudoRegret_subgaussianClass {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) (T : ℕ) :
    BddAbove ((fun ν ↦ pseudoRegret π ν T) '' SubgaussianClass M σ K) := by
  refine ⟨2 * M * T, ?_⟩; rintro _ ⟨ν, hν, rfl⟩; exact hν.pseudoRegret_le π T
theorem bddAbove_allocVariability_subgaussianClass {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ)
    (T : ℕ) : BddAbove ((fun ν ↦ allocVariability π ν T) '' SubgaussianClass M σ K) := by
  refine ⟨T, ?_⟩; rintro _ ⟨ν, _, rfl⟩; exact allocVariability_le π ν T
theorem bddAbove_regretVariability_subgaussianClass {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ)
    (T : ℕ) : BddAbove ((fun ν ↦ regretVariability π ν T) '' SubgaussianClass M σ K) := by
  refine ⟨2 * M * T, ?_⟩; rintro _ ⟨ν, hν, rfl⟩; exact hν.regretVariability_le π T
theorem le_worstCaseRegret {K : ℕ} (π : BanditAlgorithm K) {M σ : ℝ} {ν : BanditInstance K}
    (hν : ν ∈ SubgaussianClass M σ K) (T : ℕ) :
    pseudoRegret π ν T ≤ worstCaseRegret π M σ T :=
  le_csSup (bddAbove_pseudoRegret_subgaussianClass π M σ T) ⟨ν, hν, rfl⟩
theorem le_worstCaseVariability {K : ℕ} (π : BanditAlgorithm K) {M σ : ℝ} {ν : BanditInstance K}
    (hν : ν ∈ SubgaussianClass M σ K) (T : ℕ) :
    allocVariability π ν T ≤ worstCaseVariability π M σ T :=
  le_csSup (bddAbove_allocVariability_subgaussianClass π M σ T) ⟨ν, hν, rfl⟩
theorem le_worstCaseRegretVariability {K : ℕ} (π : BanditAlgorithm K) {M σ : ℝ}
    {ν : BanditInstance K} (hν : ν ∈ SubgaussianClass M σ K) (T : ℕ) :
    regretVariability π ν T ≤ worstCaseRegretVariability π M σ T :=
  le_csSup (bddAbove_regretVariability_subgaussianClass π M σ T) ⟨ν, hν, rfl⟩
/-- Standing regularity conditions on a bandit algorithm `π`:
(i) symmetry under identical arm distributions (`ν_i = ν_j ⇒ 𝔼[N_{i, T}] = 𝔼[N_{j, T}]`);
(ii) minimum exploration (`𝔼[N_{i, T}] ≥ 1` whenever `T ≥ K`). -/
structure IsRegularAlgorithm {K : ℕ} (π : BanditAlgorithm K) : Prop where
  /-- If two arms have identical reward distributions, they have equal expected pull counts. -/
  symm_expectedPulls : ∀ (ν : BanditInstance K) (T : ℕ) (i j : Fin K),
    ν.law i = ν.law j → expectedPulls π ν T i = expectedPulls π ν T j
  /-- For horizon `T ≥ K`, every arm is pulled at least once in expectation. -/
  one_le_expectedPulls : ∀ (ν : BanditInstance K) (T : ℕ) (i : Fin K),
    K ≤ T → 1 ≤ expectedPulls π ν T i
/-- Under any regular two-armed bandit algorithm `π`, the expected pull count of arm `1` on the
zero-gap instance `twoArmGaussian 0` (where both arms have law `𝒩(0, 1)`) is `T / 2`. -/
theorem IsRegularAlgorithm.inferiorPulls_zero {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) (T : ℕ) : inferiorPulls π T 0 = (T : ℝ) / 2 := by
  have hsymm := hπ.symm_expectedPulls (twoArmGaussian 0) T 0 1 (by simp)
  have hsum := expectedPulls_zero_add_expectedPulls_one π (twoArmGaussian 0) T
  unfold inferiorPulls; linarith
/-- Under any regular two-armed bandit algorithm `π`, `g_T(Δ) ≥ 1` for all `T ≥ 2` and `Δ : ℝ`. -/
theorem IsRegularAlgorithm.one_le_inferiorPulls {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) {T : ℕ} (hT : 2 ≤ T) (Δ : ℝ) : 1 ≤ inferiorPulls π T Δ :=
  hπ.one_le_expectedPulls (twoArmGaussian Δ) T 1 hT
theorem IsRegularAlgorithm.inferiorPulls_pos {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) {T : ℕ} (hT : 2 ≤ T) (Δ : ℝ) : 0 < inferiorPulls π T Δ :=
  zero_lt_one.trans_le (hπ.one_le_inferiorPulls hT Δ)
/-- **Active-learning bandit algorithm**: a bandit algorithm `π` is active-learning over
`SubgaussianClass M σ K` if it achieves sublinear worst-case regret,
`\lim_{T \to \infty} \mathcal{R}_T / T = 0`. -/
def IsActiveLearning {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) : Prop :=
  Tendsto (fun T : ℕ ↦ worstCaseRegret π M σ T / (T : ℝ)) atTop (nhds 0)
theorem isActiveLearning_def {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ) :
    IsActiveLearning π M σ ↔
      Tendsto (fun T : ℕ ↦ worstCaseRegret π M σ T / (T : ℝ)) atTop (nhds 0) := Iff.rfl

/-- The full sub-Gaussian bandit instance class `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})` over all
arm counts `2 ≤ K ≤ \bar{K}` (`M, σ, \bar{K} > 0`), represented as pairs `⟨K, ν⟩` with
`IsSubgaussianInstance M σ ν` (`2 ≤ K`) and `(K : ℝ) ≤ Kbar`. -/
def BoundedArmSubgaussianClass (M σ Kbar : ℝ) : Set (Σ K : ℕ, BanditInstance K) :=
  {p | 0 < Kbar ∧ (p.1 : ℝ) ≤ Kbar ∧ IsSubgaussianInstance M σ p.2}
theorem boundedArmSubgaussianClass_def (M σ Kbar : ℝ) :
    BoundedArmSubgaussianClass M σ Kbar =
      {p | 0 < Kbar ∧ (p.1 : ℝ) ≤ Kbar ∧ IsSubgaussianInstance M σ p.2} := rfl
@[simp, grind =]
theorem mem_boundedArmSubgaussianClass_iff {M σ Kbar : ℝ} {p : Σ K : ℕ, BanditInstance K} :
    p ∈ BoundedArmSubgaussianClass M σ Kbar ↔
      0 < Kbar ∧ (p.1 : ℝ) ≤ Kbar ∧ IsSubgaussianInstance M σ p.2 := Iff.rfl
/-- Nonemptiness of `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})` whenever `0 < M`, `0 < σ`, and
`2 ≤ Kbar`. -/
theorem boundedArmSubgaussianClass_nonempty {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) : (BoundedArmSubgaussianClass M σ Kbar).Nonempty := by
  obtain ⟨ν, hν⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  exact ⟨⟨2, ν⟩, by linarith, by exact_mod_cast hKbar, hν⟩
/-- A multi-arm bandit policy family assigning a `K`-armed bandit algorithm `pol.alg K` to each
positive arm count `K : ℕ` (`[NeZero K]`). -/
structure BanditPolicy where
  /-- The `K`-armed bandit algorithm component of the policy family (`K ≥ 1`). -/
  alg : (K : ℕ) → [NeZero K] → BanditAlgorithm K
/-- Standing regularity conditions for a `BanditPolicy` across all arm counts `K ≥ 2`. -/
def IsRegularPolicy (pol : BanditPolicy) : Prop :=
  ∀ (K : ℕ) [NeZero K], 2 ≤ K → IsRegularAlgorithm (pol.alg K)
theorem isRegularPolicy_def (pol : BanditPolicy) :
    IsRegularPolicy pol ↔ ∀ (K : ℕ) [NeZero K], 2 ≤ K → IsRegularAlgorithm (pol.alg K) := Iff.rfl
/-- Worst-case expected pseudo-regret `\mathcal{R}_T(\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K}))` of
a `BanditPolicy` over all instances `⟨K, ν⟩` with `2 ≤ K ≤ \bar{K}`. -/
noncomputable def policyWorstCaseRegret (pol : BanditPolicy) (M σ Kbar : ℝ) (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
    ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = pseudoRegret (pol.alg K) ν T}
theorem policyWorstCaseRegret_def (pol : BanditPolicy) (M σ Kbar : ℝ) (T : ℕ) :
    policyWorstCaseRegret pol M σ Kbar T =
      sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
        ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = pseudoRegret (pol.alg K) ν T} := rfl
/-- Worst-case allocation variability `\mathcal{S}_T(\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K}))` of
a `BanditPolicy` over all instances `⟨K, ν⟩` with `2 ≤ K ≤ \bar{K}`. -/
noncomputable def policyWorstCaseVariability (pol : BanditPolicy) (M σ Kbar : ℝ) (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
    ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = allocVariability (pol.alg K) ν T}
theorem policyWorstCaseVariability_def (pol : BanditPolicy) (M σ Kbar : ℝ) (T : ℕ) :
    policyWorstCaseVariability pol M σ Kbar T =
      sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
        ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = allocVariability (pol.alg K) ν T} := rfl
/-- Worst-case random pseudo-regret standard deviation over `\mathfrak{P}_{\mathrm{sg}}(M, σ,
\bar{K})`. -/
noncomputable def policyWorstCaseRegretVariability (pol : BanditPolicy) (M σ Kbar : ℝ) (T : ℕ) :
    ℝ :=
  sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
    ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = regretVariability (pol.alg K) ν T}
theorem policyWorstCaseRegretVariability_def (pol : BanditPolicy) (M σ Kbar : ℝ) (T : ℕ) :
    policyWorstCaseRegretVariability pol M σ Kbar T =
      sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
        ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = regretVariability (pol.alg K) ν T} :=
  rfl
theorem bddAbove_pseudoRegret_boundedArmSubgaussianClass (pol : BanditPolicy) (M σ Kbar : ℝ)
    (T : ℕ) : BddAbove {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = pseudoRegret (pol.alg K) ν T} := by
  refine ⟨2 * M * T, ?_⟩; rintro _ ⟨K, _, ν, ⟨_, _, hν⟩, rfl⟩; exact hν.pseudoRegret_le _ T
theorem bddAbove_allocVariability_boundedArmSubgaussianClass (pol : BanditPolicy) (M σ Kbar : ℝ)
    (T : ℕ) : BddAbove {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = allocVariability (pol.alg K) ν T} := by
  refine ⟨T, ?_⟩; rintro _ ⟨K, _, ν, _, rfl⟩; exact allocVariability_le _ ν T
theorem bddAbove_regretVariability_boundedArmSubgaussianClass (pol : BanditPolicy) (M σ Kbar : ℝ)
    (T : ℕ) : BddAbove {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = regretVariability (pol.alg K) ν T} := by
  refine ⟨2 * M * T, ?_⟩; rintro _ ⟨K, _, ν, ⟨_, _, hν⟩, rfl⟩; exact hν.regretVariability_le _ T
theorem le_policyWorstCaseRegret (pol : BanditPolicy) {M σ Kbar : ℝ} {K : ℕ} [hK0 : NeZero K]
    {ν : BanditInstance K} (hp : ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar) (T : ℕ) :
    pseudoRegret (pol.alg K) ν T ≤ policyWorstCaseRegret pol M σ Kbar T :=
  le_csSup (bddAbove_pseudoRegret_boundedArmSubgaussianClass pol M σ Kbar T) ⟨K, hK0, ν, hp, rfl⟩
theorem le_policyWorstCaseVariability (pol : BanditPolicy) {M σ Kbar : ℝ} {K : ℕ} [hK0 : NeZero K]
    {ν : BanditInstance K} (hp : ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar) (T : ℕ) :
    allocVariability (pol.alg K) ν T ≤ policyWorstCaseVariability pol M σ Kbar T :=
  le_csSup (bddAbove_allocVariability_boundedArmSubgaussianClass pol M σ Kbar T)
    ⟨K, hK0, ν, hp, rfl⟩
theorem le_policyWorstCaseRegretVariability (pol : BanditPolicy) {M σ Kbar : ℝ} {K : ℕ}
    [hK0 : NeZero K] {ν : BanditInstance K} (hp : ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar)
    (T : ℕ) : regretVariability (pol.alg K) ν T ≤ policyWorstCaseRegretVariability pol M σ Kbar T :=
  le_csSup (bddAbove_regretVariability_boundedArmSubgaussianClass pol M σ Kbar T)
    ⟨K, hK0, ν, hp, rfl⟩
theorem worstCaseRegret_le_policyWorstCaseRegret (pol : BanditPolicy) {M σ Kbar : ℝ} {K : ℕ}
    [NeZero K] (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) (hKbar : (K : ℝ) ≤ Kbar) (T : ℕ) :
    worstCaseRegret (pol.alg K) M σ T ≤ policyWorstCaseRegret pol M σ Kbar T := by
  have hKbar_pos : 0 < Kbar := (by exact_mod_cast (by omega : 0 < K) : (0 : ℝ) < K).trans_le hKbar
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩; exact le_policyWorstCaseRegret pol ⟨hKbar_pos, hKbar, hν⟩ T
theorem worstCaseVariability_le_policyWorstCaseVariability (pol : BanditPolicy) {M σ Kbar : ℝ}
    {K : ℕ} [NeZero K] (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) (hKbar : (K : ℝ) ≤ Kbar) (T : ℕ) :
    worstCaseVariability (pol.alg K) M σ T ≤ policyWorstCaseVariability pol M σ Kbar T := by
  have hKbar_pos : 0 < Kbar := (by exact_mod_cast (by omega : 0 < K) : (0 : ℝ) < K).trans_le hKbar
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩; exact le_policyWorstCaseVariability pol ⟨hKbar_pos, hKbar, hν⟩ T
theorem worstCaseRegretVariability_le_policyWorstCaseRegretVariability (pol : BanditPolicy)
    {M σ Kbar : ℝ} {K : ℕ} [NeZero K] (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K)
    (hKbar : (K : ℝ) ≤ Kbar) (T : ℕ) :
    worstCaseRegretVariability (pol.alg K) M σ T ≤
      policyWorstCaseRegretVariability pol M σ Kbar T := by
  have hKbar_pos : 0 < Kbar := (by exact_mod_cast (by omega : 0 < K) : (0 : ℝ) < K).trans_le hKbar
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩; exact le_policyWorstCaseRegretVariability pol ⟨hKbar_pos, hKbar, hν⟩ T
private lemma boundedArmSet_nonempty {α : Type*} {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (F : (K : ℕ) → [NeZero K] → BanditInstance K → α) :
    {r : α | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = F K ν}.Nonempty := by
  obtain ⟨ν, hν⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  exact ⟨F 2 ν, 2, inferInstance, ν, ⟨by linarith, by exact_mod_cast hKbar, hν⟩, rfl⟩
theorem policyWorstCaseRegret_le_of_forall_arms (pol : BanditPolicy) {M σ Kbar B : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (T : ℕ)
    (hB : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc 2 ⌊Kbar⌋₊ →
      worstCaseRegret (pol.alg K) M σ T ≤ B) :
    policyWorstCaseRegret pol M σ Kbar T ≤ B := by
  refine csSup_le (boundedArmSet_nonempty hM hσ hKbar fun K _ ν ↦ pseudoRegret (pol.alg K) ν T) ?_
  rintro _ ⟨K, _, ν, ⟨_, hKle, hν⟩, rfl⟩
  exact (le_worstCaseRegret (pol.alg K) hν T).trans
    (hB K (Finset.mem_Icc.mpr ⟨hν.two_le_arms, Nat.le_floor hKle⟩))
theorem policyWorstCaseVariability_le_of_forall_arms (pol : BanditPolicy) {M σ Kbar B : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (T : ℕ)
    (hB : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc 2 ⌊Kbar⌋₊ →
      worstCaseVariability (pol.alg K) M σ T ≤ B) :
    policyWorstCaseVariability pol M σ Kbar T ≤ B := by
  refine csSup_le
    (boundedArmSet_nonempty hM hσ hKbar fun K _ ν ↦ allocVariability (pol.alg K) ν T) ?_
  rintro _ ⟨K, _, ν, ⟨_, hKle, hν⟩, rfl⟩
  exact (le_worstCaseVariability (pol.alg K) hν T).trans
    (hB K (Finset.mem_Icc.mpr ⟨hν.two_le_arms, Nat.le_floor hKle⟩))
theorem policyWorstCaseRegret_nonneg (pol : BanditPolicy) {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (T : ℕ) : 0 ≤ policyWorstCaseRegret pol M σ Kbar T := by
  obtain ⟨ν, hν⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  exact (pseudoRegret_nonneg (pol.alg 2) ν T).trans
    (le_policyWorstCaseRegret pol ⟨by linarith, by exact_mod_cast hKbar, hν⟩ T)
theorem policyWorstCaseVariability_nonneg (pol : BanditPolicy) {M σ Kbar : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (T : ℕ) : 0 ≤ policyWorstCaseVariability pol M σ Kbar T := by
  obtain ⟨ν, hν⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  exact (allocVariability_nonneg (pol.alg 2) ν T).trans
    (le_policyWorstCaseVariability pol ⟨by linarith, by exact_mod_cast hKbar, hν⟩ T)
theorem policyWorstCaseVariability_le (pol : BanditPolicy) {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (T : ℕ) : policyWorstCaseVariability pol M σ Kbar T ≤ T := by
  refine csSup_le
    (boundedArmSet_nonempty hM hσ hKbar fun K _ ν ↦ allocVariability (pol.alg K) ν T) ?_
  rintro _ ⟨K, _, ν, _, rfl⟩; exact allocVariability_le (pol.alg K) ν T
/-- **Active-learning bandit policy** over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`:
`\lim_{T \to \infty} \mathcal{R}_T(\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})) / T = 0`. -/
def IsActiveLearningPolicy (pol : BanditPolicy) (M σ Kbar : ℝ) : Prop :=
  Tendsto (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T / (T : ℝ)) atTop (nhds 0)
theorem isActiveLearningPolicy_def (pol : BanditPolicy) (M σ Kbar : ℝ) :
    IsActiveLearningPolicy pol M σ Kbar ↔
      Tendsto (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T / (T : ℝ)) atTop (nhds 0) :=
  Iff.rfl
/-- Any active-learning policy over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})` is active-learning
at every arm count `2 ≤ K` with `(K : ℝ) ≤ Kbar`. -/
theorem IsActiveLearningPolicy.at_arms {pol : BanditPolicy} {M σ Kbar : ℝ}
    (hact : IsActiveLearningPolicy pol M σ Kbar) (hM : 0 < M) (hσ : 0 < σ) {K : ℕ} [NeZero K]
    (hK : 2 ≤ K) (hKbar : (K : ℝ) ≤ Kbar) : IsActiveLearning (pol.alg K) M σ := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hact ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T _
    obtain ⟨ν, hν⟩ := subgaussianClass_nonempty hK hM hσ
    exact div_nonneg ((pseudoRegret_nonneg _ ν T).trans (le_worstCaseRegret _ hν T))
      (Nat.cast_nonneg T)
  · filter_upwards [eventually_ge_atTop 1] with T _
    exact div_le_div_of_nonneg_right
      (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ hK hKbar T) (Nat.cast_nonneg T)
/-- A policy family is active-learning over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})` (`2 ≤ Kbar`)
whenever each component `pol.alg K` (`2 ≤ K ≤ ⌊Kbar⌋₊`) is active-learning. -/
theorem isActiveLearningPolicy_of_forall_arms {pol : BanditPolicy} {M σ Kbar : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar)
    (hact : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc 2 ⌊Kbar⌋₊ →
      IsActiveLearning (pol.alg K) M σ) :
    IsActiveLearningPolicy pol M σ Kbar := by
  rw [isActiveLearningPolicy_def, Metric.tendsto_atTop]
  intro ε hε
  let S := (Finset.Icc 2 ⌊Kbar⌋₊).attach
  have hneK : ∀ k : {K // K ∈ Finset.Icc 2 ⌊Kbar⌋₊}, NeZero k.1 := fun k ↦
    ⟨by have := (Finset.mem_Icc.mp k.2).1; omega⟩
  have hev : ∀ k ∈ S, ∀ᶠ T : ℕ in atTop,
      worstCaseRegret (@BanditPolicy.alg pol k.1 (hneK k)) M σ T / (T : ℝ) < ε := fun k _ ↦
    (@hact k.1 (hneK k) k.2).eventually (gt_mem_nhds hε)
  have hall : ∀ᶠ T : ℕ in atTop, ∀ k ∈ S,
      worstCaseRegret (@BanditPolicy.alg pol k.1 (hneK k)) M σ T / (T : ℝ) < ε :=
    (Filter.eventually_all_finset _).mpr hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hall.and (eventually_ge_atTop 1))
  refine ⟨N, fun T hT ↦ ?_⟩
  obtain ⟨hKT, hT1⟩ := hN T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT1)
  have hnn : 0 ≤ policyWorstCaseRegret pol M σ Kbar T / (T : ℝ) :=
    div_nonneg (policyWorstCaseRegret_nonneg pol hM hσ hKbar T) hT_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hne : S.Nonempty :=
    ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hKbar⟩⟩, Finset.mem_attach _ _⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image S
    (fun k ↦ worstCaseRegret (@BanditPolicy.alg pol k.1 (hneK k)) M σ T) hne
  have hle : policyWorstCaseRegret pol M σ Kbar T ≤
      worstCaseRegret (@BanditPolicy.alg pol k₀.1 (hneK k₀)) M σ T :=
    policyWorstCaseRegret_le_of_forall_arms pol hM hσ hKbar T fun K _ hK ↦
      hmax ⟨K, hK⟩ (Finset.mem_attach _ _)
  exact (div_le_div_of_nonneg_right hle hT_pos.le).trans_lt (hKT k₀ hk₀)

/-! ### 4. Variance-to-Tail Lower Bound, Bretagnolle–Huber, and Divergence Decomposition -/

/-- One-sided Chebyshev lower bound on the standard deviation of a square-integrable random
variable `X`: if `(X ω - 𝔼[X]) ^ 2 ≥ c ^ 2` on a measurable event `s`, then
`c * √(μ.real s) ≤ √(Var[X; μ])`. -/
private lemma mul_sqrt_measureReal_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {s : Set Ω}
    (hs : MeasurableSet s) {c : ℝ} (hbound : ∀ ω ∈ s, c ^ 2 ≤ (X ω - μ[X]) ^ 2) :
    c * √(μ.real s) ≤ √(Var[X; μ]) := by
  have hsq_int : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2) μ :=
    (hX.sub (memLp_const μ[X])).integrable_sq
  have hind_int : Integrable (s.indicator fun _ ↦ c ^ 2) μ :=
    (integrable_const (c ^ 2)).indicator hs
  have hle : ∫ ω, s.indicator (fun _ ↦ c ^ 2) ω ∂μ ≤ Var[X; μ] := by
    rw [variance_eq_integral hX.aemeasurable]
    refine integral_mono hind_int hsq_int fun ω ↦ ?_
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, hbound ω hω]
    · simp [Set.indicator_of_notMem hω, sq_nonneg]
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm] at hle
  have hsq : (c * √(μ.real s)) ^ 2 ≤ Var[X; μ] := by
    rwa [mul_pow, Real.sq_sqrt measureReal_nonneg]
  exact Real.le_sqrt_of_sq_le hsq
/-- For any two-armed bandit instances `ν, ν'` and algorithm `π` with
`𝔼_{ν'}[N_{2, T}] ≤ 𝔼_ν[N_{2, T}]`, the maximum of `S_T(ν)` and `S_T(ν')` is bounded below by
`((g(ν) - g(ν')) / 4) * √(P_ν(N < (g(ν) + g(ν')) / 2) + P_{ν'}(N ≥ (g(ν) + g(ν')) / 2))`. -/
theorem max_allocVariability_ge_of_le (π : BanditAlgorithm 2) (ν ν' : BanditInstance 2) (T : ℕ)
    (hle : expectedPulls π ν' T 1 ≤ expectedPulls π ν T 1) :
    ((expectedPulls π ν T 1 - expectedPulls π ν' T 1) / 4) *
        √((interactionMeasure π ν T).real
            {h : History 2 T |
              (pullCount 1 T h : ℝ) < (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2} +
          (interactionMeasure π ν' T).real
            {h : History 2 T |
              (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2 ≤ (pullCount 1 T h : ℝ)}) ≤
      max (allocVariability π ν T) (allocVariability π ν' T) := by
  set g := expectedPulls π ν T 1
  set g' := expectedPulls π ν' T 1
  set P := interactionMeasure π ν T
  set P' := interactionMeasure π ν' T
  set N : History 2 T → ℝ := fun h ↦ (pullCount 1 T h : ℝ)
  set E : Set (History 2 T) := {h | N h < (g + g') / 2}
  set E' : Set (History 2 T) := {h | (g + g') / 2 ≤ N h}
  have hE : MeasurableSet E := measurableSet_lt (measurable_coe_pullCount 1 T) measurable_const
  have hE' : MeasurableSet E' := measurableSet_le measurable_const (measurable_coe_pullCount 1 T)
  have hS : ((g - g') / 2) * √(P.real E) ≤ allocVariability π ν T := by
    rw [allocVariability_two_eq_armPullStdDev_one, armPullStdDev_def]
    refine mul_sqrt_measureReal_le_sqrt_variance (memLp_pullCount 1 T P 2) hE fun h hh ↦ ?_
    have hh' : N h < (g + g') / 2 := hh; have hmean : P[N] = g := rfl; rw [hmean]; nlinarith
  have hS' : ((g - g') / 2) * √(P'.real E') ≤ allocVariability π ν' T := by
    rw [allocVariability_two_eq_armPullStdDev_one, armPullStdDev_def]
    refine mul_sqrt_measureReal_le_sqrt_variance (memLp_pullCount 1 T P' 2) hE' fun h hh ↦ ?_
    have hh' : (g + g') / 2 ≤ N h := hh; have hmean : P'[N] = g' := rfl; rw [hmean]; nlinarith
  have hsqrt_add : √(P.real E + P'.real E') ≤ √(P.real E) + √(P'.real E') := by
    have h1 : 0 ≤ √(P.real E) := Real.sqrt_nonneg _
    have h2 : 0 ≤ √(P'.real E') := Real.sqrt_nonneg _; rw [← Real.sqrt_sq (add_nonneg h1 h2)]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
    linarith [mul_nonneg h1 h2]
  have hmax : (allocVariability π ν T + allocVariability π ν' T) / 2 ≤
      max (allocVariability π ν T) (allocVariability π ν' T) := by
    linarith [le_max_left (allocVariability π ν T) (allocVariability π ν' T),
      le_max_right (allocVariability π ν T) (allocVariability π ν' T)]
  calc ((g - g') / 4) * √(P.real E + P'.real E')
      ≤ ((g - g') / 4) * (√(P.real E) + √(P'.real E')) :=
        mul_le_mul_of_nonneg_left hsqrt_add (by linarith)
    _ = (((g - g') / 2) * √(P.real E) + ((g - g') / 2) * √(P'.real E')) / 2 := by ring
    _ ≤ (allocVariability π ν T + allocVariability π ν' T) / 2 := by linarith
    _ ≤ max (allocVariability π ν T) (allocVariability π ν' T) := hmax
/-- **Bretagnolle–Huber inequality**: for any two probability measures `P, Q` on a measurable space
`Ω` and any measurable event `A`,
`(1 / 2) * exp (-(klDiv P Q).toReal) ≤ P.real A + Q.real Aᶜ` whenever `klDiv P Q ≠ ∞`. -/
theorem bretagnolle_huber_event {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    (hfin : klDiv P Q ≠ ∞) :
    (1 / 2 : ℝ) * Real.exp (-(klDiv P Q).toReal) ≤ P.real A + Q.real Aᶜ := by
  have h := InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
    (μ := P) (ν := Q) (s := Aᶜ) hfin hA.compl; simpa [compl_compl, one_div] using h
/-- Application of the Bretagnolle–Huber inequality to two interaction measures `P_{ν, π}` and
`P_{ν', π}` and the midpoint pull-count event `{N < (g(ν) + g(ν')) / 2}` in both orders `(P, Q)`
and `(Q, P)`. -/
theorem max_exp_neg_klDiv_le_pullCount_tail_add (π : BanditAlgorithm 2)
    (ν ν' : BanditInstance 2) (T : ℕ)
    (hfin₁ : klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T) ≠ ∞)
    (hfin₂ : klDiv (interactionMeasure π ν' T) (interactionMeasure π ν T) ≠ ∞) :
    max ((1 / 2 : ℝ) * Real.exp (-(klDiv (interactionMeasure π ν T)
          (interactionMeasure π ν' T)).toReal))
        ((1 / 2 : ℝ) * Real.exp (-(klDiv (interactionMeasure π ν' T)
          (interactionMeasure π ν T)).toReal)) ≤
      (interactionMeasure π ν T).real
        {h : History 2 T |
          (pullCount 1 T h : ℝ) < (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2} +
      (interactionMeasure π ν' T).real
        {h : History 2 T |
          (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2 ≤ (pullCount 1 T h : ℝ)} := by
  set c := (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2
  set A : Set (History 2 T) := {h | (pullCount 1 T h : ℝ) < c}
  have hA : MeasurableSet A := measurableSet_lt (measurable_coe_pullCount 1 T) measurable_const
  have hAc : Aᶜ = {h : History 2 T | c ≤ (pullCount 1 T h : ℝ)} := by ext h; simp [A]
  rw [← hAc]
  refine max_le (bretagnolle_huber_event _ _ hA hfin₁) ?_
  have h2 := bretagnolle_huber_event (interactionMeasure π ν' T) (interactionMeasure π ν T)
    hA.compl hfin₂
  simpa [compl_compl, add_comm] using h2
/-- Combined variance-to-tail and Bretagnolle–Huber lower bound for any two-armed bandit instances
`ν, ν'` (without ordering assumption on `g(ν)` and `g(ν')`). -/
theorem max_allocVariability_ge_of_klDiv_ne_top (π : BanditAlgorithm 2)
    (ν ν' : BanditInstance 2) (T : ℕ)
    (hfin : klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T) ≠ ∞) :
    (|expectedPulls π ν T 1 - expectedPulls π ν' T 1| / 4) *
        √((1 / 2 : ℝ) * Real.exp (-(klDiv (interactionMeasure π ν T)
          (interactionMeasure π ν' T)).toReal)) ≤
      max (allocVariability π ν T) (allocVariability π ν' T) := by
  rcases le_total (expectedPulls π ν' T 1) (expectedPulls π ν T 1) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    set c := (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2
    set A : Set (History 2 T) := {h | (pullCount 1 T h : ℝ) < c}
    have hA : MeasurableSet A := measurableSet_lt (measurable_coe_pullCount 1 T) measurable_const
    have hAc : Aᶜ = {h : History 2 T | c ≤ (pullCount 1 T h : ℝ)} := by ext h; simp [A]
    have hbh := bretagnolle_huber_event (interactionMeasure π ν T) (interactionMeasure π ν' T)
      hA hfin
    rw [hAc] at hbh
    refine (max_allocVariability_ge_of_le π ν ν' T hle).trans' ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbh) (by linarith)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), max_comm]
    set c := (expectedPulls π ν' T 1 + expectedPulls π ν T 1) / 2
    set A : Set (History 2 T) := {h | (pullCount 1 T h : ℝ) < c}
    have hA : MeasurableSet A := measurableSet_lt (measurable_coe_pullCount 1 T) measurable_const
    have hAc : Aᶜ = {h : History 2 T | c ≤ (pullCount 1 T h : ℝ)} := by ext h; simp [A]
    have hbh := bretagnolle_huber_event (interactionMeasure π ν T) (interactionMeasure π ν' T)
      hA.compl hfin
    rw [compl_compl, hAc, add_comm] at hbh
    refine (max_allocVariability_ge_of_le π ν' ν T hle).trans' ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbh) (by linarith)
/-- One-step conditional KL integral over the environment reward kernel:
`∫⁻ ha, klDiv (rewardKernel ν t ha) (rewardKernel ν' t ha) ∂ρ =
  ∑ i : Fin K, ρ {ha | ha.2 = i} * klDiv (ν.law i) (ν'.law i)`. -/
private lemma lintegral_klDiv_rewardKernel {K : ℕ} (ν ν' : BanditInstance K) (t : ℕ)
    (ρ : Measure (History K t × Fin K)) :
    ∫⁻ ha, klDiv (rewardKernel ν t ha) (rewardKernel ν' t ha) ∂ρ =
      ∑ i : Fin K, ρ {ha | ha.2 = i} * klDiv (ν.law i) (ν'.law i) := by
  let S : Fin K → Set (History K t × Fin K) := fun i ↦ {p | p.2 = i}
  have hS : ∀ i : Fin K, MeasurableSet (S i) := fun i ↦
    measurable_snd (measurableSet_singleton i)
  have hfun : (fun ha : History K t × Fin K ↦
      klDiv (rewardKernel ν t ha) (rewardKernel ν' t ha)) =
      fun ha ↦ ∑ i : Fin K, Set.indicator (S i) (fun _ ↦ klDiv (ν.law i) (ν'.law i)) ha := by
    ext ha; rw [rewardKernel_apply, rewardKernel_apply]; symm
    refine (Finset.sum_eq_single ha.2 (fun i _ hi ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · exact Set.indicator_of_notMem (by simp [S, hi.symm]) _
    · exact Set.indicator_of_mem (by simp [S]) _
  rw [hfun, lintegral_finsetSum Finset.univ fun i _ ↦ measurable_const.indicator (hS i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_const (hS i), mul_comm]
/-- **Divergence decomposition** at round `t` (`ℝ≥0∞`-valued form): for any `K`-armed bandit
instances `ν, ν'` and algorithm `π`,
`klDiv (interactionMeasureAux π ν T t) (interactionMeasureAux π ν' T t) =
  ∑ i : Fin K, ENNReal.ofReal (expectedPullsAux π ν T t i) * klDiv (ν.law i) (ν'.law i)`. -/
theorem klDiv_interactionMeasureAux {K : ℕ} (π : BanditAlgorithm K) (ν ν' : BanditInstance K)
    (T : ℕ) :
    (t : ℕ) →
      klDiv (interactionMeasureAux π ν T t) (interactionMeasureAux π ν' T t) =
        ∑ i : Fin K, ENNReal.ofReal (expectedPullsAux π ν T t i) * klDiv (ν.law i) (ν'.law i)
  | 0 => by simp [klDiv_self]
  | t + 1 => by
    rw [interactionMeasureAux_succ, interactionMeasureAux_succ,
      TauCeti.klDiv_compProd_eq_add_lintegral, InformationTheory.klDiv_compProd_left,
      klDiv_interactionMeasureAux π ν ν' T t, lintegral_klDiv_rewardKernel,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectedPullsAux_succ,
      ENNReal.ofReal_add (expectedPullsAux_nonneg π ν T t i) measureReal_nonneg,
      MeasureTheory.ofReal_measureReal, add_mul]
/-- **Divergence decomposition** over horizon `T` (`ℝ≥0∞`-valued form):
`klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T) =
  ∑ i : Fin K, ENNReal.ofReal (expectedPulls π ν T i) * klDiv (ν.law i) (ν'.law i)`. -/
theorem klDiv_interactionMeasure {K : ℕ} (π : BanditAlgorithm K) (ν ν' : BanditInstance K)
    (T : ℕ) :
    klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T) =
      ∑ i : Fin K, ENNReal.ofReal (expectedPulls π ν T i) * klDiv (ν.law i) (ν'.law i) :=
  klDiv_interactionMeasureAux π ν ν' T T
/-- Finiteness of `klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T)` whenever all
single-arm relative entropies `klDiv (ν.law i) (ν'.law i)` are finite. -/
theorem klDiv_interactionMeasure_ne_top {K : ℕ} (π : BanditAlgorithm K) (ν ν' : BanditInstance K)
    (T : ℕ) (hfin : ∀ i : Fin K, klDiv (ν.law i) (ν'.law i) ≠ ∞) :
    klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T) ≠ ∞ := by
  rw [klDiv_interactionMeasure]
  exact (ENNReal.sum_lt_top.mpr fun i _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin i).lt_top).ne
/-- Real-valued **divergence decomposition** over horizon `T`:
`(klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T)).toReal =
  ∑ i : Fin K, expectedPulls π ν T i * (klDiv (ν.law i) (ν'.law i)).toReal`. -/
theorem toReal_klDiv_interactionMeasure {K : ℕ} (π : BanditAlgorithm K) (ν ν' : BanditInstance K)
    (T : ℕ) (hfin : ∀ i : Fin K, klDiv (ν.law i) (ν'.law i) ≠ ∞) :
    (klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T)).toReal =
      ∑ i : Fin K, expectedPulls π ν T i * (klDiv (ν.law i) (ν'.law i)).toReal := by
  rw [klDiv_interactionMeasure,
    ENNReal.toReal_sum fun i _ ↦
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin i).lt_top).ne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (expectedPulls_nonneg π ν T i)]
/-- Two-armed real-valued **divergence decomposition**:
`D_{\mathrm{KL}}(P_{ν, π} ‖ P_{ν', π}) =
  (T - g(ν)) D_{\mathrm{KL}}(ν_1 ‖ ν'_1) + g(ν) D_{\mathrm{KL}}(ν_2 ‖ ν'_2)`. -/
theorem toReal_klDiv_interactionMeasure_two_arm (π : BanditAlgorithm 2) (ν ν' : BanditInstance 2)
    (T : ℕ) (hfin : ∀ i : Fin 2, klDiv (ν.law i) (ν'.law i) ≠ ∞) :
    (klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T)).toReal =
      ((T : ℝ) - expectedPulls π ν T 1) * (klDiv (ν.law 0) (ν'.law 0)).toReal +
        expectedPulls π ν T 1 * (klDiv (ν.law 1) (ν'.law 1)).toReal := by
  rw [toReal_klDiv_interactionMeasure π ν ν' T hfin, Fin.sum_univ_two, expectedPulls_zero_eq_sub]
/-- Finiteness of `klDiv` between interaction measures on two-armed Gaussian instances
`twoArmGaussian Δ` and `twoArmGaussian Δ'`. -/
theorem klDiv_interactionMeasure_twoArmGaussian_ne_top (π : BanditAlgorithm 2) (T : ℕ)
    (Δ Δ' : ℝ) :
    klDiv (interactionMeasure π (twoArmGaussian Δ) T)
      (interactionMeasure π (twoArmGaussian Δ') T) ≠ ∞ := by
  refine klDiv_interactionMeasure_ne_top π (twoArmGaussian Δ) (twoArmGaussian Δ') T fun i ↦ ?_
  fin_cases i
  · simp
  · simpa using InformationTheory.klDiv_gaussianReal_ne_top (m₁ := -Δ) (m₂ := -Δ')
      one_ne_zero one_ne_zero
/-- Exact relative entropy between `T`-round interaction measures on two-armed Gaussian instances
`twoArmGaussian Δ` and `twoArmGaussian Δ'`:
`D_{\mathrm{KL}}(P_{Δ, π} ‖ P_{Δ', π}) = g_T(Δ) * (Δ - Δ') ^ 2 / 2`. -/
theorem toReal_klDiv_interactionMeasure_twoArmGaussian (π : BanditAlgorithm 2) (T : ℕ)
    (Δ Δ' : ℝ) :
    (klDiv (interactionMeasure π (twoArmGaussian Δ) T)
        (interactionMeasure π (twoArmGaussian Δ') T)).toReal =
      inferiorPulls π T Δ * ((Δ - Δ') ^ 2 / 2) := by
  have hfin : ∀ i : Fin 2,
      klDiv ((twoArmGaussian Δ).law i) ((twoArmGaussian Δ').law i) ≠ ∞ := fun i ↦ by
    fin_cases i
    · simp
    · simpa using InformationTheory.klDiv_gaussianReal_ne_top (m₁ := -Δ) (m₂ := -Δ')
        one_ne_zero one_ne_zero
  rw [toReal_klDiv_interactionMeasure_two_arm π (twoArmGaussian Δ) (twoArmGaussian Δ') T hfin]
  simp only [twoArmGaussian_law_zero, klDiv_self, ENNReal.toReal_zero, mul_zero, zero_add,
    twoArmGaussian_law_one, inferiorPulls_def]
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var (-Δ) (-Δ') one_ne_zero]
  congr 1; simp only [NNReal.coe_one, mul_one]; ring
/-- **Gaussian midpoint tail probability lower bound**: for any
two-armed bandit algorithm `π`, horizon `T`, and unit-variance two-armed Gaussian instances
`ν = {𝒩(μ₁, 1), 𝒩(μ₂, 1)}` and `ν' = {𝒩(μ₁, 1), 𝒩(μ₂', 1)}` sharing an arbitrary arm-1 mean
`μ₁ : ℝ`, if `|μ₂ - μ₂'| = 1 / √(𝔼^ν[N_{2, T}])` (with `0 < 𝔼^ν[N_{2, T}]`) or
`|μ₂ - μ₂'| = 1 / √(𝔼^{ν'}[N_{2, T}])` (with `0 < 𝔼^{ν'}[N_{2, T}]`), then
`P_{ν, π}(N_{2, T} < m) + P_{ν', π}(N_{2, T} ≥ m) ≥ ½ e^{-1/2}` for
`m = (g(ν) + g(ν')) / 2`. -/
theorem half_mul_exp_neg_half_le_gaussian_tail_add (π : BanditAlgorithm 2)
    (ν ν' : BanditInstance 2) (T : ℕ) {μ₁ μ₂ μ₂' : ℝ}
    (h0 : ν.law 0 = gaussianReal μ₁ 1) (h0' : ν'.law 0 = gaussianReal μ₁ 1)
    (h1 : ν.law 1 = gaussianReal μ₂ 1) (h1' : ν'.law 1 = gaussianReal μ₂' 1)
    (hstep : (0 < expectedPulls π ν T 1 ∧ |μ₂ - μ₂'| = 1 / √(expectedPulls π ν T 1)) ∨
      (0 < expectedPulls π ν' T 1 ∧ |μ₂ - μ₂'| = 1 / √(expectedPulls π ν' T 1))) :
    (1 / 2 : ℝ) * Real.exp (-1 / 2) ≤
      (interactionMeasure π ν T).real
        {h : History 2 T |
          (pullCount 1 T h : ℝ) < (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2} +
      (interactionMeasure π ν' T).real
        {h : History 2 T |
          (expectedPulls π ν T 1 + expectedPulls π ν' T 1) / 2 ≤ (pullCount 1 T h : ℝ)} := by
  have hfin : ∀ i : Fin 2, klDiv (ν.law i) (ν'.law i) ≠ ∞ := fun i ↦ by
    fin_cases i
    · simp [h0, h0']
    · simpa [h1, h1'] using InformationTheory.klDiv_gaussianReal_ne_top (m₁ := μ₂) (m₂ := μ₂')
        one_ne_zero one_ne_zero
  have hfin' : ∀ i : Fin 2, klDiv (ν'.law i) (ν.law i) ≠ ∞ := fun i ↦ by
    fin_cases i
    · simp [h0, h0']
    · simpa [h1, h1'] using InformationTheory.klDiv_gaussianReal_ne_top (m₁ := μ₂') (m₂ := μ₂)
        one_ne_zero one_ne_zero
  have hbh := max_exp_neg_klDiv_le_pullCount_tail_add π ν ν' T
    (klDiv_interactionMeasure_ne_top π ν ν' T hfin)
    (klDiv_interactionMeasure_ne_top π ν' ν T hfin')
  rcases hstep with ⟨hpos, hgap⟩ | ⟨hpos', hgap'⟩
  · have hkl : (klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T)).toReal = 1 / 2 := by
      rw [toReal_klDiv_interactionMeasure_two_arm π ν ν' T hfin, h0, h0', klDiv_self,
        ENNReal.toReal_zero, mul_zero, zero_add, h1, h1',
        InformationTheory.toReal_klDiv_gaussianReal_same_var μ₂ μ₂' one_ne_zero]
      have hsq : (μ₂ - μ₂') ^ 2 = 1 / expectedPulls π ν T 1 := by
        rw [← sq_abs, hgap, div_pow, one_pow, Real.sq_sqrt hpos.le]
      simp only [NNReal.coe_one, mul_one]; rw [hsq]; field_simp [hpos.ne']
    have hle : (1 / 2 : ℝ) * Real.exp (-1 / 2) ≤
        (1 / 2 : ℝ) * Real.exp
          (-(klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T)).toReal) := by
      rw [hkl, neg_div]
    exact (hle.trans (le_max_left _ _)).trans hbh
  · have hkl : (klDiv (interactionMeasure π ν' T) (interactionMeasure π ν T)).toReal = 1 / 2 := by
      rw [toReal_klDiv_interactionMeasure_two_arm π ν' ν T hfin', h0, h0', klDiv_self,
        ENNReal.toReal_zero, mul_zero, zero_add, h1, h1',
        InformationTheory.toReal_klDiv_gaussianReal_same_var μ₂' μ₂ one_ne_zero]
      have hsq : (μ₂' - μ₂) ^ 2 = 1 / expectedPulls π ν' T 1 := by
        rw [← sq_abs, abs_sub_comm, hgap', div_pow, one_pow, Real.sq_sqrt hpos'.le]
      simp only [NNReal.coe_one, mul_one]; rw [hsq]; field_simp [hpos'.ne']
    have hle : (1 / 2 : ℝ) * Real.exp (-1 / 2) ≤
        (1 / 2 : ℝ) * Real.exp
          (-(klDiv (interactionMeasure π ν' T) (interactionMeasure π ν T)).toReal) := by
      rw [hkl, neg_div]
    exact (hle.trans (le_max_right _ _)).trans hbh
/-- Specialization of `half_mul_exp_neg_half_le_gaussian_tail_add` (`lem:tail-bound-gaussian`)
to `twoArmGaussian Δ` and `twoArmGaussian Δ'` (`μ₁ = μ₁' = 0`). -/
theorem half_mul_exp_neg_half_le_twoArmGaussian_tail_add (π : BanditAlgorithm 2) (T : ℕ)
    (Δ Δ' : ℝ)
    (hstep : (0 < inferiorPulls π T Δ ∧ |Δ - Δ'| = 1 / √(inferiorPulls π T Δ)) ∨
      (0 < inferiorPulls π T Δ' ∧ |Δ - Δ'| = 1 / √(inferiorPulls π T Δ'))) :
    (1 / 2 : ℝ) * Real.exp (-1 / 2) ≤
      (interactionMeasure π (twoArmGaussian Δ) T).real
        {h : History 2 T |
          (pullCount 1 T h : ℝ) < (inferiorPulls π T Δ + inferiorPulls π T Δ') / 2} +
      (interactionMeasure π (twoArmGaussian Δ') T).real
        {h : History 2 T |
          (inferiorPulls π T Δ + inferiorPulls π T Δ') / 2 ≤ (pullCount 1 T h : ℝ)} := by
  have habs : |(-Δ) - (-Δ')| = |Δ - Δ'| := by rw [← abs_neg]; ring_nf
  exact half_mul_exp_neg_half_le_gaussian_tail_add π (twoArmGaussian Δ) (twoArmGaussian Δ') T
    (twoArmGaussian_law_zero Δ) (twoArmGaussian_law_zero Δ')
    (twoArmGaussian_law_one Δ) (twoArmGaussian_law_one Δ')
    (hstep.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, habs.trans h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, habs.trans h2⟩))
/-- **Local sensitivity lower bound on allocation variability**: for any two-armed bandit algorithm
`π`, horizon `T`, and gap `Δ` with `0 < g_T(Δ)`, setting `Δ' = Δ + 1 / √(g_T(Δ))`,
`\max(S_T(Δ), S_T(Δ')) ≥ (\sqrt{(1 / 2) e^{-1 / 2}} / 4) * |g_T(Δ) - g_T(Δ')|`. -/
theorem max_twoArmVariability_ge_local_step (π : BanditAlgorithm 2) (T : ℕ) (Δ : ℝ)
    (hg : 0 < inferiorPulls π T Δ) :
    let Δ' := Δ + 1 / √(inferiorPulls π T Δ); (√((1 / 2 : ℝ) * Real.exp (-1 / 2)) / 4) *
        |inferiorPulls π T Δ - inferiorPulls π T Δ'| ≤
      max (twoArmVariability π T Δ) (twoArmVariability π T Δ') := by
  intro Δ'
  have hvar := max_allocVariability_ge_of_klDiv_ne_top π (twoArmGaussian Δ) (twoArmGaussian Δ') T
    (klDiv_interactionMeasure_twoArmGaussian_ne_top π T Δ Δ')
  have hkl : (klDiv (interactionMeasure π (twoArmGaussian Δ) T)
      (interactionMeasure π (twoArmGaussian Δ') T)).toReal = 1 / 2 := by
    rw [toReal_klDiv_interactionMeasure_twoArmGaussian]
    have hsub : Δ - Δ' = -(1 / √(inferiorPulls π T Δ)) := by dsimp [Δ']; ring
    have hsq : (Δ - Δ') ^ 2 = 1 / inferiorPulls π T Δ := by
      rw [hsub, neg_sq, div_pow, one_pow, Real.sq_sqrt hg.le]
    rw [hsq]; field_simp [hg.ne']
  rw [hkl, ← neg_div] at hvar
  change (√((1 / 2 : ℝ) * Real.exp (-1 / 2)) / 4) *
      |expectedPulls π (twoArmGaussian Δ) T 1 - expectedPulls π (twoArmGaussian Δ') T 1| ≤
    max (allocVariability π (twoArmGaussian Δ) T) (allocVariability π (twoArmGaussian Δ') T)
  linarith

end Papers.arxiv_2602_07472
