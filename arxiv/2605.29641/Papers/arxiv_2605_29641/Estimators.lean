module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanshan Jia, Ramesh Johari, Nian Si, Zeyu
   Zheng, "Experimentation for Different Scheduling Policies on Queues: Mixed Differences-in-Q
   Estimators Based on Little's Law", arXiv:2605.29641 (v2), https://arxiv.org/abs/2605.29641.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.LazyKernel
public import Papers.arxiv_2605_29641.EstimatorDefs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Naive, Differences-in-Q, and Mixed Differences-in-Q Estimators

Partial-observation unbiasedness, Rao-Blackwell variance reduction, Markovian interference bias
of the naive estimator, non-discounted `Q`-functions and Poisson/Bellman equations, the Farias
et al. (2022) second-order Differences-in-`Q` bias theorem, horizon-`L` truncation decay, and
Little's-Law mixed Differences-in-`Q` variance minimization and extrapolation
(`arXiv:2605.29641v2`, `paper.tex`, §4.1–4.3, §5.1, §5.7, Appendix C.1; standard Lean axioms).

* Sampled costs & Rao-Blackwell: `expected_sampledQueueCost_eq_avgQueueCost`,
  `expected_sampledResponseCost_powerOfD`, `expected_mjsqQueueObs_eq_avgQueueCost`,
  `expected_jiqDQueueObs_eq_avgQueueCost`, `covariance_eq_zero_of_condExp_eq_zero`,
  `variance_responseTime_decomp`, `variance_sampledResponseCost_le`,
  `variance_sampledResponseCost_lt`, `exists_raoBlackwell_strict_variance_reduction`.
* Naive & Differences-in-`Q`: `naiveAsymptoticLimit_sub_gteResponse`,
  `twoState_naive_strict_underestimation`, `trueQFunction_eq_bellman`, `stateValueV_poisson_eq`,
  `trueQFunction_sub_eq_poissonAdvantageDiff`, `gteResponse_eq_weighted_poissonAdvantageDiff`,
  `dq_asymptotic_bias_eq`, `abs_dq_asymptotic_bias_le_sq`, `twoState_dq_second_order_vs_naive`,
  `dqResponseEstimator_indep_cbar`, `dqQueueEstimator_indep_cbar`, `dqResponseEstimator_zero`,
  `abs_trueQFunction_sub_sum_qStepTerm_le`.
* Mixed Differences-in-`Q`: `variance_mixedTruncQ`, `variance_mixedTruncQ_quadratic`,
  `sampleVariance_mixedTruncQ`, `variance_mixedTruncQ_optimalDQMixWeight_le`,
  `sampleVariance_mixedTruncQ_optimalSampleDQMixWeight_le`, `dqMixedEstimator_eq_affineMix`,
  `one_lt_optimalDQMixWeight_iff`, `abs_affineMix_bias_lt_of_extrapolated`,
  `exists_joint_extrapolated_dqMix_strict_reduction`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology ProbabilityTheory
namespace Papers.arxiv_2605_29641
/-! ### Partial-observation unbiasedness and Rao-Blackwell variance reduction -/
section SampledCosts
variable {N d : ℕ}
private theorem sum_eval_coord_eq (k : Fin d) (f : Fin N → ℝ) :
    (∑ σ : Fin d → Fin N, f (σ k)) = ((N : ℝ) ^ (d - 1)) * ∑ i : Fin N, f i := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ m =>
    let e0 : (Fin N × (Fin m → Fin N)) ≃ (Fin (m + 1) → Fin N) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun σ ↦ (σ 0, Fin.tail σ),
        left_inv := fun p ↦ by simp, right_inv := Fin.cons_self_tail }
    let e := e0.trans (Equiv.arrowCongr (Equiv.swap k 0) (Equiv.refl (Fin N)))
    rw [Nat.add_sub_cancel, ← Fintype.sum_equiv e (fun p ↦ f p.1) (fun σ ↦ f (σ k))
      (fun p ↦ by simp [e, e0, Equiv.arrowCongr_apply]), Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← mul_sum]
/-- Uniform `d`-server sampling makes `sampledQueueCost` unbiased for `avgQueueCost q`. -/
theorem expected_sampledQueueCost_eq_avgQueueCost [NeZero d] (hN : 0 < N) (q : Fin N → ℕ) :
    (1 / (N : ℝ) ^ d) * ∑ σ : Fin d → Fin N, sampledQueueCost (q ∘ σ) = avgQueueCost q := by
  simp only [sampledQueueCost_apply, Function.comp_apply, ← mul_sum, avgQueueCost_apply]
  rw [sum_comm]; simp_rw [sum_eval_coord_eq (f := fun i : Fin N ↦ (q i : ℝ))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Nat.add_sub_cancel, pow_succ']
    field_simp [hN0, (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℝ) ≠ 0)]
/-- Under power-of-`d` sampling, `q (σ (shortestSampleIdx (q ∘ σ)))` equals the sample minimum. -/
theorem sampledQueue_shortestSampleIdx_eq_inf' [NeZero d] (q : Fin N → ℕ) (σ : Fin d → Fin N) :
    q (σ (shortestSampleIdx (q ∘ σ))) = Finset.univ.inf' Finset.univ_nonempty (q ∘ σ) :=
  shortestSampleIdx_val_eq_inf' (q ∘ σ)
/-- Averaging `sampledResponseCost` over `N^d` uniform samples recovers `policyResponseCost`. -/
theorem expected_sampledResponseCost_powerOfD [NeZero d] (μ : Fin N → ℝ) (q : Fin N → ℕ) :
    (1 / (N : ℝ) ^ d) * ∑ σ : Fin d → Fin N, sampledResponseCost μ
        (q (σ (shortestSampleIdx (q ∘ σ)))) (σ (shortestSampleIdx (q ∘ σ))) =
      policyResponseCost μ (powerOfDRouting N d) q := by
  rw [policyResponseCost_apply, sum_powerOfDRouting_mul]
  congr 1; exact sum_congr rfl fun σ _ ↦ sampledResponseCost_eq_serverResponseCost μ q _
/-- Observing all `N` servers makes `sampledQueueCost` identically equal to `avgQueueCost`. -/
theorem sampledQueueCost_full_eq_avgQueueCost (q : Fin N → ℕ) :
    sampledQueueCost q = avgQueueCost q := by rw [sampledQueueCost_apply, avgQueueCost_apply]
/-- Observing one uniformly drawn server yields conditional expectation `avgQueueCost q`. -/
theorem expected_single_sampledQueueCost_eq_avgQueueCost (q : Fin N → ℕ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, sampledQueueCost (fun _ : Fin 1 ↦ q i) = avgQueueCost q := by
  simp [sampledQueueCost_apply, avgQueueCost_apply]
/-- Conditional unbiasedness of the observed queue-length estimator under `MJSQ-r`. -/
theorem expected_mjsqQueueObs_eq_avgQueueCost (r : ℝ) (q : Fin N → ℕ) :
    r * ((1 / (N : ℝ)) * ∑ i : Fin N, sampledQueueCost (fun _ : Fin 1 ↦ q i)) +
      (1 - r) * sampledQueueCost q = avgQueueCost q := by
  rw [expected_single_sampledQueueCost_eq_avgQueueCost, sampledQueueCost_full_eq_avgQueueCost]
  ring
/-- Conditional unbiasedness of the observed queue-length estimator under `JIQ-d`. -/
theorem expected_jiqDQueueObs_eq_avgQueueCost [NeZero d] (hN : 0 < N) (q : Fin N → ℕ) :
    (if (Finset.univ.filter fun j : Fin N ↦ q j = 0).Nonempty then
      (1 / (N : ℝ)) * ∑ i : Fin N, sampledQueueCost (fun _ : Fin 1 ↦ q i)
    else (1 / (N : ℝ) ^ d) * ∑ σ : Fin d → Fin N, sampledQueueCost (q ∘ σ)) = avgQueueCost q := by
  split_ifs; · exact expected_single_sampledQueueCost_eq_avgQueueCost q
  · exact expected_sampledQueueCost_eq_avgQueueCost hN q
end SampledCosts
/-- Conditional-mean orthogonality: `P[ε | m] =ᵐ[P] 0` implies `cov[cHat, ε; P] = 0`. -/
theorem covariance_eq_zero_of_condExp_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {cHat ε : Ω → ℝ}
    (hcHat : MemLp cHat 2 P) (hε : MemLp ε 2 P) (hcHat_m : AEStronglyMeasurable[m] cHat P)
    (hcond : P[ε | m] =ᵐ[P] 0) : cov[cHat, ε; P] = 0 := by
  have hε_mean : ∫ ω, ε ω ∂P = 0 := by rw [← integral_condExp hm, integral_congr_ae hcond]; simp
  rw [covariance]; simp only [hε_mean, sub_zero]; let g : Ω → ℝ := fun ω ↦ cHat ω - ∫ x, cHat x ∂P
  have hg_m : AEStronglyMeasurable[m] g P := hcHat_m.sub aestronglyMeasurable_const
  have hint : Integrable (g * ε) P := (hcHat.sub (memLp_const _)).integrable_mul hε
  have hprod : P[g * ε | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hg_m hint (hε.integrable one_le_two),
      hcond] with ω hω h0
    change P[g * ε | m] ω = 0; rw [hω, Pi.mul_apply, h0]; simp
  change ∫ ω, (g * ε) ω ∂P = 0; rw [← integral_condExp hm, integral_congr_ae hprod]; simp
section RaoBlackwell
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {cHat ε : Ω → ℝ}
/-- Rao-Blackwell variance decomposition `Var[cHat + ε; P] = Var[cHat; P] + Var[ε; P]`. -/
theorem variance_responseTime_decomp (hcHat : MemLp cHat 2 P) (hε : MemLp ε 2 P)
    (hcov : cov[cHat, ε; P] = 0) : Var[cHat + ε; P] = Var[cHat; P] + Var[ε; P] := by
  rw [variance_add hcHat hε, hcov, mul_zero, add_zero]
/-- Arrival-time conditional response-time cost has variance at most `Var[cHat + ε; P]`. -/
theorem variance_sampledResponseCost_le (hcHat : MemLp cHat 2 P) (hε : MemLp ε 2 P)
    (hcov : cov[cHat, ε; P] = 0) : Var[cHat; P] ≤ Var[cHat + ε; P] := by
  rw [variance_responseTime_decomp hcHat hε hcov]
  exact le_add_of_nonneg_right (variance_nonneg _ _)
/-- Strict Rao-Blackwell variance reduction holds whenever `0 < Var[ε; P]`. -/
theorem variance_sampledResponseCost_lt (hcHat : MemLp cHat 2 P) (hε : MemLp ε 2 P)
    (hcov : cov[cHat, ε; P] = 0) (hpos : 0 < Var[ε; P]) : Var[cHat; P] < Var[cHat + ε; P] := by
  rw [variance_responseTime_decomp hcHat hε hcov]; linarith
end RaoBlackwell
/-- Non-vacuous witness on `Bool × Bool` satisfying `Var[cHat; P] < Var[cHat + ε; P]`. -/
theorem exists_raoBlackwell_strict_variance_reduction :
    ∃ (cHat ε : Bool × Bool → ℝ), let P := uniformOn (Set.univ : Set (Bool × Bool))
      MemLp cHat 2 P ∧ MemLp ε 2 P ∧ ∫ ω, (cHat + ε) ω ∂P = ∫ ω, cHat ω ∂P ∧
      cov[cHat, ε; P] = 0 ∧ 0 < Var[cHat; P] ∧ 0 < Var[ε; P] ∧
      Var[cHat; P] < Var[cHat + ε; P] := by
  let P : Measure (Bool × Bool) := uniformOn (Set.univ : Set (Bool × Bool))
  let cHat : Bool × Bool → ℝ := fun ω ↦ if ω.1 then 2 else 1
  let ε : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 / 2 else -1 / 2
  have hc : MemLp cHat 2 P := MemLp.of_discrete; have hε : MemLp ε 2 P := MemLp.of_discrete
  have hε0 : ∫ ω, ε ω ∂P = 0 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.sum_prod_type]; norm_num [ε]
  have hstat : cov[cHat, ε; P] = 0 ∧ 0 < Var[cHat; P] ∧ 0 < Var[ε; P] := by
    simp only [P, covariance_uniformOn_univ_eq_sampleCovariance,
      variance_uniformOn_univ_eq_sampleVariance, sampleCovariance_def, sampleVariance_def,
      sampleCentralMoment_def, sampleMean_apply, Fintype.sum_prod_type]; norm_num [cHat, ε]
  refine ⟨cHat, ε, hc, hε, ?_, hstat.1, hstat.2.1, hstat.2.2,
    variance_sampledResponseCost_lt hc hε hstat.1 hstat.2.2⟩
  change ∫ ω, (cHat ω + ε ω) ∂P = ∫ ω, cHat ω ∂P
  rw [integral_add (hc.integrable one_le_two) (hε.integrable one_le_two), hε0, add_zero]
/-! ### Markovian interference of the naive estimator -/
/-- Stationary limit `∫ (c₁ - c₀) ∂π_p` of `naiveEstimator` under mixed stationary law `π_p`. -/
def naiveAsymptoticLimit {S : Type*} [MeasurableSpace S] (πp : Measure S) (c₀ c₁ : S → ℝ) : ℝ :=
  ∫ s, (c₁ s - c₀ s) ∂πp
/-- Unapplied equation for `naiveAsymptoticLimit`. -/
theorem naiveAsymptoticLimit_def {S : Type*} [MeasurableSpace S] :
    @naiveAsymptoticLimit S _ = fun πp c₀ c₁ ↦ ∫ s, (c₁ s - c₀ s) ∂πp := by rfl
/-- Evaluation formula for `naiveAsymptoticLimit`. -/
@[simp, grind =] theorem naiveAsymptoticLimit_apply {S : Type*} [MeasurableSpace S]
    (πp : Measure S) (c₀ c₁ : S → ℝ) :
    naiveAsymptoticLimit πp c₀ c₁ = ∫ s, (c₁ s - c₀ s) ∂πp := by rfl
/-- Exact Markovian interference bias identity decomposing `naiveAsymptoticLimit - GTE`. -/
theorem naiveAsymptoticLimit_sub_gteResponse {S : Type*} [MeasurableSpace S]
    (π₀ π₁ πp : Measure S) {c₀ c₁ : S → ℝ} (hc₀ : Integrable c₀ πp) (hc₁ : Integrable c₁ πp) :
    naiveAsymptoticLimit πp c₀ c₁ - gteResponse (∫ s, c₀ s ∂π₀) (∫ s, c₁ s ∂π₁) =
      (∫ s, c₁ s ∂πp - ∫ s, c₁ s ∂π₁) - (∫ s, c₀ s ∂πp - ∫ s, c₀ s ∂π₀) := by
  rw [naiveAsymptoticLimit_apply, integral_sub hc₁ hc₀, gteResponse_apply]; ring
/-! ### Non-discounted Q-functions, Poisson equation, and second-order DQ bias -/
/-- Expected instantaneous step cost `(1 - p) * c₀ s + p * c₁ s` under Bernoulli mixing. -/
def mixedStepCost {S : Type*} (p : ℝ) (c₀ c₁ : S → ℝ) (s : S) : ℝ := (1 - p) * c₀ s + p * c₁ s
/-- Unapplied equation for `mixedStepCost`. -/
theorem mixedStepCost_def {S : Type*} :
    @mixedStepCost S = fun p c₀ c₁ s ↦ (1 - p) * c₀ s + p * c₁ s := by rfl
/-- Evaluation formula for `mixedStepCost`. -/
@[simp, grind =] theorem mixedStepCost_apply {S : Type*} (p : ℝ) (c₀ c₁ : S → ℝ) (s : S) :
    mixedStepCost p c₀ c₁ s = (1 - p) * c₀ s + p * c₁ s := by rfl
private theorem markovStepOp_mixKernel {S : Type*} [MeasurableSpace S] {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (κ₀ κ₁ : Kernel S S) {f : S → ℝ} {s : S}
    (hf₀ : Integrable f (κ₀ s)) (hf₁ : Integrable f (κ₁ s)) :
    markovStepOp (binaryMixtureKernel p κ₁ κ₀) f s =
      (1 - p) * markovStepOp κ₀ f s + p * markovStepOp κ₁ f s := by
  rw [markovStepOp_apply, binaryMixtureKernel_apply, binaryMixtureMeasure_def,
    integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₀.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁), smul_eq_mul,
    smul_eq_mul, ← markovStepOp_apply, ← markovStepOp_apply]; ring
section QDefs
variable {S : Type*} [MeasurableSpace S] (κ₀ κ₁ : Kernel S S) (p : ℝ) (c₀ c₁ : S → ℝ) (cbar : ℝ)
/-- Centered `k`-step expected cost conditioned on initial `(s, a)`. -/
def qStepTerm (s : S) (a : Bool) : ℕ → ℝ
  | 0 => (if a then c₁ s else c₀ s) - cbar
  | m + 1 => markovStepOp (if a then κ₁ else κ₀) ((markovStepOp
      (binaryMixtureKernel p κ₁ κ₀))^[m] (fun y ↦ mixedStepCost p c₀ c₁ y - cbar)) s
/-- Unapplied equation for `qStepTerm`. -/
theorem qStepTerm_def (s : S) (a : Bool) : qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a = fun
    | 0 => (if a then c₁ s else c₀ s) - cbar
    | m + 1 => markovStepOp (if a then κ₁ else κ₀) ((markovStepOp
        (binaryMixtureKernel p κ₁ κ₀))^[m] (fun y ↦ mixedStepCost p c₀ c₁ y - cbar)) s := by rfl
/-- Immediate (`k = 0`) centered cost term of `qStepTerm`. -/
@[simp, grind =] theorem qStepTerm_zero (s : S) (a : Bool) :
    qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a 0 = (if a then c₁ s else c₀ s) - cbar := by rfl
/-- Downstream (`k = m + 1`) centered cost term of `qStepTerm`. -/
@[simp, grind =] theorem qStepTerm_succ (s : S) (a : Bool) (m : ℕ) :
    qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a (m + 1) = markovStepOp (if a then κ₁ else κ₀) ((markovStepOp
      (binaryMixtureKernel p κ₁ κ₀))^[m] (fun y ↦ mixedStepCost p c₀ c₁ y - cbar)) s := by rfl
/-- Non-discounted `Q`-function summing all centered future expected costs given `(s, a)`. -/
def trueQFunction (s : S) (a : Bool) : ℝ := ∑' k : ℕ, qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a k
/-- Unapplied equation for `trueQFunction`. -/
theorem trueQFunction_def : trueQFunction κ₀ κ₁ p c₀ c₁ cbar =
    fun s a ↦ ∑' k, qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a k := by rfl
/-- Evaluation formula for `trueQFunction`. -/
@[grind =] theorem trueQFunction_apply (s : S) (a : Bool) :
    trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a = ∑' k : ℕ, qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a k := by rfl
/-- Markov time-homogeneity: `trueQFunction` depends only on the state-action pair. -/
theorem trueQFunction_congr_state_action {st : ℕ → S} {act : ℕ → Bool} {j j' : ℕ}
    (hst : st j = st j') (hact : act j = act j') :
    trueQFunction κ₀ κ₁ p c₀ c₁ cbar (st j) (act j) =
      trueQFunction κ₀ κ₁ p c₀ c₁ cbar (st j') (act j') := by rw [hst, hact]
/-- Action-averaged state value function `(1 - p) * Q(s, false) + p * Q(s, true)`. -/
def stateValueV (s : S) : ℝ :=
  (1 - p) * trueQFunction κ₀ κ₁ p c₀ c₁ cbar s false + p * trueQFunction κ₀ κ₁ p c₀ c₁ cbar s true
/-- Unapplied equation for `stateValueV`. -/
theorem stateValueV_def : stateValueV κ₀ κ₁ p c₀ c₁ cbar = fun s ↦
    (1 - p) * trueQFunction κ₀ κ₁ p c₀ c₁ cbar s false +
      p * trueQFunction κ₀ κ₁ p c₀ c₁ cbar s true := by rfl
/-- Evaluation formula for `stateValueV`. -/
@[grind =] theorem stateValueV_apply (s : S) : stateValueV κ₀ κ₁ p c₀ c₁ cbar s =
    (1 - p) * trueQFunction κ₀ κ₁ p c₀ c₁ cbar s false +
      p * trueQFunction κ₀ κ₁ p c₀ c₁ cbar s true := by rfl
end QDefs
/-- Action-difference `ΔQ(s) = (c₁(s) - c₀(s)) + (P₁ V(s) - P₀ V(s))` of a potential `V`. -/
def poissonAdvantageDiff {S : Type*} [MeasurableSpace S] (κ₀ κ₁ : Kernel S S) (c₀ c₁ V : S → ℝ)
    (s : S) : ℝ := (c₁ s - c₀ s) + (markovStepOp κ₁ V s - markovStepOp κ₀ V s)
/-- Unapplied equation for `poissonAdvantageDiff`. -/
theorem poissonAdvantageDiff_def {S : Type*} [MeasurableSpace S] (κ₀ κ₁ : Kernel S S)
    (c₀ c₁ V : S → ℝ) : poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V =
      fun s ↦ (c₁ s - c₀ s) + (markovStepOp κ₁ V s - markovStepOp κ₀ V s) := by rfl
/-- Evaluation formula for `poissonAdvantageDiff`. -/
@[simp, grind =] theorem poissonAdvantageDiff_apply {S : Type*} [MeasurableSpace S]
    (κ₀ κ₁ : Kernel S S) (c₀ c₁ V : S → ℝ) (s : S) : poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s =
      (c₁ s - c₀ s) + (markovStepOp κ₁ V s - markovStepOp κ₀ V s) := by rfl
private theorem summable_abs_and_tsum_le_geom {f : ℕ → ℝ} {C r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hf : ∀ m, |f m| ≤ C * r ^ m) : Summable (fun m ↦ |f m|) ∧ |∑' m, f m| ≤ C / (1 - r) := by
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hf
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C)
  have hn : ‖∑' m, f m‖ ≤ ∑' m, ‖f m‖ := norm_tsum_le_tsum_norm hsum
  simp only [Real.norm_eq_abs] at hn
  refine ⟨hsum, hn.trans ((hsum.tsum_le_tsum hf
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C)).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv]
section GeometricMixing
variable {S : Type*} [MeasurableSpace S] {κ₀ κ₁ : Kernel S S} {p : ℝ} {c₀ c₁ : S → ℝ} {cbar : ℝ}
/-- Absolute summability and `C(x) / (1 - r)` bound of the potential series under mixing. -/
theorem summable_and_abs_tsum_le_of_geom_mixing {C : S → ℝ} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hmix : ∀ m x, |(markovStepOp (binaryMixtureKernel p κ₁ κ₀))^[m]
      (fun y ↦ mixedStepCost p c₀ c₁ y - cbar) x| ≤ C x * r ^ m) (x : S) :
    let g := fun m : ℕ ↦ (markovStepOp (binaryMixtureKernel p κ₁ κ₀))^[m]
      (fun y ↦ mixedStepCost p c₀ c₁ y - cbar) x
    Summable (fun m ↦ |g m|) ∧ |∑' m, g m| ≤ C x / (1 - r) :=
  summable_abs_and_tsum_le_geom hr₀ hr₁ fun m ↦ hmix m x
variable [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
private abbrev mixIter (κ₀ κ₁ : Kernel S S) (p : ℝ) (c₀ c₁ : S → ℝ) (cbar : ℝ) (m : ℕ) : S → ℝ :=
  (markovStepOp (binaryMixtureKernel p κ₁ κ₀))^[m] (fun y ↦ mixedStepCost p c₀ c₁ y - cbar)
private abbrev potFn (κ₀ κ₁ : Kernel S S) (p : ℝ) (c₀ c₁ : S → ℝ) (cbar : ℝ) (x : S) : ℝ :=
  ∑' m : ℕ, mixIter κ₀ κ₁ p c₀ c₁ cbar m x
private theorem iterate_bm (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc₀ : IsBoundedMeasurable c₀)
    (hc₁ : IsBoundedMeasurable c₁) (m : ℕ) :
    IsBoundedMeasurable (mixIter κ₀ κ₁ p c₀ c₁ cbar m) := by
  have := isMarkovKernel_binaryMixtureKernel hp₀ hp₁ κ₁ κ₀
  have hg : IsBoundedMeasurable (fun y ↦ mixedStepCost p c₀ c₁ y - cbar) := by
    have hm : (fun y ↦ mixedStepCost p c₀ c₁ y) = ((1 - p) • c₀) + (p • c₁) := by
      ext y; simp [mixedStepCost_apply]
    rw [show (fun y ↦ mixedStepCost p c₀ c₁ y - cbar) =
      (fun y ↦ mixedStepCost p c₀ c₁ y) - fun _ ↦ cbar from rfl, hm]
    exact ((hc₀.smul (1 - p)).add (hc₁.smul p)).sub (isBoundedMeasurable_const cbar)
  induction m with
  | zero => simpa [mixIter] using hg
  | succ m ih => simpa only [mixIter, Function.iterate_succ_apply'] using
      isBoundedMeasurable_markovStepOp (binaryMixtureKernel p κ₁ κ₀) ih
section BellmanPoisson
variable (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc₀ : IsBoundedMeasurable c₀)
  (hc₁ : IsBoundedMeasurable c₁) {B r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
  (hmix : ∀ m x, |(markovStepOp (binaryMixtureKernel p κ₁ κ₀))^[m]
    (fun y ↦ mixedStepCost p c₀ c₁ y - cbar) x| ≤ B * r ^ m)
include hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix
private theorem pot_bm_and_step :
    IsBoundedMeasurable (potFn κ₀ κ₁ p c₀ c₁ cbar) ∧
    ∀ (κ : Kernel S S) [IsMarkovKernel κ] (s : S),
      markovStepOp κ (potFn κ₀ κ₁ p c₀ c₁ cbar) s =
        ∑' m : ℕ, markovStepOp κ (mixIter κ₀ κ₁ p c₀ c₁ cbar m) s := by
  refine ⟨⟨measurable_of_tendsto_metrizable (fun n ↦ Finset.measurable_sum (range n) fun m _ ↦
      (iterate_bm hp₀ hp₁ hc₀ hc₁ m).measurable) (tendsto_pi_nhds.mpr fun x ↦
      (summable_abs_and_tsum_le_geom hr₀ hr₁ fun m ↦ hmix m x).1.of_abs.hasSum.tendsto_sum_nat),
    B / (1 - r), fun x ↦ (summable_abs_and_tsum_le_geom hr₀ hr₁ fun m ↦ hmix m x).2⟩,
    fun κ _ s ↦ ?_⟩
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hmix 0 s)
  have hle : (fun m : ℕ ↦ ∫⁻ x, ‖mixIter κ₀ κ₁ p c₀ c₁ cbar m x‖₊ ∂(κ s)) ≤
      fun m ↦ ENNReal.ofReal (B * r ^ m) := fun m ↦ by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (B * r ^ m)) fun x ↦ ?_).trans_eq
      (by simp)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hmix m x)
  refine integral_tsum (fun m ↦ (iterate_bm hp₀ hp₁ hc₀ hc₁ m).measurable.aestronglyMeasurable)
    (ne_top_of_le_ne_top ?_ (tsum_le_tsum hle))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left B)]; exact ENNReal.ofReal_ne_top
private theorem trueQ_and_V_eq_pot :
    (∀ s a, trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a = ((if a then c₁ s else c₀ s) - cbar) +
      markovStepOp (if a then κ₁ else κ₀) (potFn κ₀ κ₁ p c₀ c₁ cbar) s) ∧
    (stateValueV κ₀ κ₁ p c₀ c₁ cbar = potFn κ₀ κ₁ p c₀ c₁ cbar) := by
  have hps := pot_bm_and_step hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix
  have hQ : ∀ s a, trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a = ((if a then c₁ s else c₀ s) - cbar) +
      markovStepOp (if a then κ₁ else κ₀) (potFn κ₀ κ₁ p c₀ c₁ cbar) s := fun s a ↦ by
    let κa : Kernel S S := if a then κ₁ else κ₀
    have : IsMarkovKernel κa := by cases a <;> dsimp [κa] <;> infer_instance
    have htail : Summable fun m : ℕ ↦ qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a (m + 1) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hr₀ hr₁).mul_left B) fun m ↦ by
        rw [Real.norm_eq_abs, qStepTerm_succ]; exact abs_markovStepOp_le κa (hmix m) s
    rw [trueQFunction_apply, ((summable_nat_add_iff 1).mp htail).tsum_eq_zero_add,
      qStepTerm_zero, hps.2 κa s]; rfl
  refine ⟨hQ, funext fun s ↦ ?_⟩
  have := isMarkovKernel_binaryMixtureKernel hp₀ hp₁ κ₁ κ₀
  let pot := potFn κ₀ κ₁ p c₀ c₁ cbar
  rw [stateValueV_apply, hQ s false, hQ s true]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hstep := markovStepOp_mixKernel hp₀ hp₁ κ₀ κ₁ (f := pot) (s := s)
    hps.1.integrable_finite hps.1.integrable_finite
  have hsum := (summable_abs_and_tsum_le_geom hr₀ hr₁ fun m ↦ hmix m s).1.of_abs
  have hshift : pot s = (mixedStepCost p c₀ c₁ s - cbar) +
      markovStepOp (binaryMixtureKernel p κ₁ κ₀) pot s := by
    rw [show pot s = ∑' m, mixIter κ₀ κ₁ p c₀ c₁ cbar m s from rfl, hsum.tsum_eq_zero_add,
      hps.2 (binaryMixtureKernel p κ₁ κ₀) s]; dsimp only [mixIter, Function.iterate_zero_apply]
    congr 1; exact tsum_congr fun m ↦ by rw [Function.iterate_succ_apply']
  change (1 - p) * (c₀ s - cbar + markovStepOp κ₀ pot s) +
    p * (c₁ s - cbar + markovStepOp κ₁ pot s) = pot s
  rw [hshift, hstep, mixedStepCost_apply]; ring
/-- Bellman equation expressing `trueQFunction` in terms of `stateValueV`. -/
theorem trueQFunction_eq_bellman (s : S) (a : Bool) :
    trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a = ((if a then c₁ s else c₀ s) - cbar) +
      markovStepOp (if a then κ₁ else κ₀) (stateValueV κ₀ κ₁ p c₀ c₁ cbar) s := by
  have h := trueQ_and_V_eq_pot hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix; rw [h.2]; exact h.1 s a
/-- Poisson equation `V(s) - P_p V(s) = f̄(s) - c̄` satisfied by `stateValueV`. -/
theorem stateValueV_poisson_eq (s : S) :
    stateValueV κ₀ κ₁ p c₀ c₁ cbar s -
        markovStepOp (binaryMixtureKernel p κ₁ κ₀) (stateValueV κ₀ κ₁ p c₀ c₁ cbar) s =
      mixedStepCost p c₀ c₁ s - cbar := by
  have hbm : IsBoundedMeasurable (stateValueV κ₀ κ₁ p c₀ c₁ cbar) := by
    rw [(trueQ_and_V_eq_pot hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix).2]
    exact (pot_bm_and_step hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix).1
  rw [stateValueV_apply, trueQFunction_eq_bellman hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix s false,
    trueQFunction_eq_bellman hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix s true,
    markovStepOp_mixKernel hp₀ hp₁ κ₀ κ₁ hbm.integrable_finite hbm.integrable_finite,
    mixedStepCost_apply]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
/-- Under geometric mixing, `Q(s, true) - Q(s, false)` equals `poissonAdvantageDiff` at `V`. -/
theorem trueQFunction_sub_eq_poissonAdvantageDiff (s : S) :
    trueQFunction κ₀ κ₁ p c₀ c₁ cbar s true - trueQFunction κ₀ κ₁ p c₀ c₁ cbar s false =
      poissonAdvantageDiff κ₀ κ₁ c₀ c₁ (stateValueV κ₀ κ₁ p c₀ c₁ cbar) s := by
  rw [trueQFunction_eq_bellman hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix s true,
    trueQFunction_eq_bellman hp₀ hp₁ hc₀ hc₁ hr₀ hr₁ hmix s false, poissonAdvantageDiff_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]; ring
end BellmanPoisson
end GeometricMixing
section FariasSecondOrderBias
variable {S : Type*} [MeasurableSpace S] {κ₀ κ₁ : Kernel S S} [IsMarkovKernel κ₀]
  [IsMarkovKernel κ₁] {p : ℝ} {c₀ c₁ V : S → ℝ} {cbar : ℝ}
private theorem integral_centered_sub_drift {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) {c : S → ℝ}
    (hc : IsBoundedMeasurable c) (hV : IsBoundedMeasurable V) :
    ∫ s, (c s - cbar - (V s - markovStepOp κ V s)) ∂π = (∫ s, c s ∂π) - cbar := by
  have hstep : ∫ s, markovStepOp κ V s ∂π = ∫ s, V s ∂π := by
    have hbind : Integrable V (π.bind κ) := by rw [hinv.def]; exact hV.integrable_finite
    have heq := Measure.integral_bind κ.aemeasurable hbind; rw [hinv.def] at heq; exact heq.symm
  have hVk := (isBoundedMeasurable_markovStepOp κ hV).integrable_finite (μ := π)
  have h1 : Integrable (fun s ↦ c s - cbar) π := hc.integrable_finite.sub (integrable_const cbar)
  have h2 : Integrable (fun s ↦ V s - markovStepOp κ V s) π := hV.integrable_finite.sub hVk
  rw [integral_sub h1 h2, integral_sub hc.integrable_finite (integrable_const cbar),
    integral_sub hV.integrable_finite hVk, hstep, integral_const, probReal_univ, one_smul,
    sub_self, sub_zero]
section FariasIdentities
variable (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hV : IsBoundedMeasurable V)
  (hpois : ∀ s, V s - markovStepOp (binaryMixtureKernel p κ₁ κ₀) V s =
    mixedStepCost p c₀ c₁ s - cbar)
include hp₀ hp₁ hV hpois
/-- Treatment stationary identity `(1 - p) * ∫ ΔQ ∂π₁ = (∫ c₁ ∂π₁) - c̄`. -/
theorem mul_integral_poissonAdvantageDiff_treatment {π₁ : Measure S} [IsProbabilityMeasure π₁]
    (hinv₁ : κ₁.Invariant π₁) (hc₁ : IsBoundedMeasurable c₁) :
    (1 - p) * ∫ s, poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s ∂π₁ = (∫ s, c₁ s ∂π₁) - cbar := by
  have hpt : ∀ s, (1 - p) * poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s =
      c₁ s - cbar - (V s - markovStepOp κ₁ V s) := fun s ↦ by
    have hp := hpois s; rw [markovStepOp_mixKernel hp₀ hp₁ κ₀ κ₁ hV.integrable_finite
      hV.integrable_finite, mixedStepCost_apply] at hp; rw [poissonAdvantageDiff_apply]; linarith
  rw [← integral_const_mul]; simp_rw [hpt]; exact integral_centered_sub_drift hinv₁ hc₁ hV
/-- Control stationary identity `-p * ∫ ΔQ ∂π₀ = (∫ c₀ ∂π₀) - c̄`. -/
theorem mul_integral_poissonAdvantageDiff_control {π₀ : Measure S} [IsProbabilityMeasure π₀]
    (hinv₀ : κ₀.Invariant π₀) (hc₀ : IsBoundedMeasurable c₀) :
    -p * ∫ s, poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s ∂π₀ = (∫ s, c₀ s ∂π₀) - cbar := by
  have hpt : ∀ s, -p * poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s =
      c₀ s - cbar - (V s - markovStepOp κ₀ V s) := fun s ↦ by
    have hp := hpois s; rw [markovStepOp_mixKernel hp₀ hp₁ κ₀ κ₁ hV.integrable_finite
      hV.integrable_finite, mixedStepCost_apply] at hp; rw [poissonAdvantageDiff_apply]; linarith
  rw [← integral_const_mul]; simp_rw [hpt]; exact integral_centered_sub_drift hinv₀ hc₀ hV
section FariasGTE
variable {π₀ π₁ : Measure S} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
  (hinv₀ : κ₀.Invariant π₀) (hinv₁ : κ₁.Invariant π₁)
  (hc₀ : IsBoundedMeasurable c₀) (hc₁ : IsBoundedMeasurable c₁)
include hinv₀ hinv₁ hc₀ hc₁
/-- Exact GTE representation `GTE = (1 - p) * ∫ ΔQ ∂π₁ + p * ∫ ΔQ ∂π₀` (Farias et al., 2022). -/
theorem gteResponse_eq_weighted_poissonAdvantageDiff :
    gteResponse (∫ s, c₀ s ∂π₀) (∫ s, c₁ s ∂π₁) =
      (1 - p) * (∫ s, poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s ∂π₁) +
        p * (∫ s, poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s ∂π₀) := by
  have h₁ := mul_integral_poissonAdvantageDiff_treatment hp₀ hp₁ hV hpois hinv₁ hc₁
  have h₀ := mul_integral_poissonAdvantageDiff_control hp₀ hp₁ hV hpois hinv₀ hc₀
  rw [gteResponse_apply]; linarith
/-- Exact Differences-in-`Q` asymptotic bias formula expressing `(∫ ΔQ ∂π_p) - GTE`. -/
theorem dq_asymptotic_bias_eq (πp : Measure S) :
    let ΔQ := poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V
    (∫ s, ΔQ s ∂πp) - gteResponse (∫ s, c₀ s ∂π₀) (∫ s, c₁ s ∂π₁) =
      (1 - p) * (∫ s, ΔQ s ∂πp - ∫ s, ΔQ s ∂π₁) + p * (∫ s, ΔQ s ∂πp - ∫ s, ΔQ s ∂π₀) := by
  dsimp only
  rw [gteResponse_eq_weighted_poissonAdvantageDiff hp₀ hp₁ hV hpois hinv₀ hinv₁ hc₀ hc₁]; ring
/-- Second-order `O(δ²)` perturbation bound on the asymptotic Differences-in-`Q` bias. -/
theorem abs_dq_asymptotic_bias_le_sq {πp : Measure S} {M_Q M_pi δ : ℝ}
    (hΔ : ∀ s, |poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s| ≤ M_Q * δ)
    (hshift₀ : ∀ (g : S → ℝ) (B : ℝ), (∀ s, |g s| ≤ B) →
      |∫ s, g s ∂π₀ - ∫ s, g s ∂πp| ≤ M_pi * δ * B)
    (hshift₁ : ∀ (g : S → ℝ) (B : ℝ), (∀ s, |g s| ≤ B) →
      |∫ s, g s ∂π₁ - ∫ s, g s ∂πp| ≤ M_pi * δ * B) :
    |(∫ s, poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s ∂πp) -
        gteResponse (∫ s, c₀ s ∂π₀) (∫ s, c₁ s ∂π₁)| ≤ M_pi * M_Q * δ ^ 2 := by
  set ΔQ := poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V
  rw [dq_asymptotic_bias_eq hp₀ hp₁ hV hpois hinv₀ hinv₁ hc₀ hc₁ πp]
  have hd₁ := (abs_sub_comm _ _).trans_le (hshift₁ ΔQ (M_Q * δ) hΔ)
  have hd₀ := (abs_sub_comm _ _).trans_le (hshift₀ ΔQ (M_Q * δ) hΔ)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp₁), abs_of_nonneg hp₀]
  exact (add_le_add (mul_le_mul_of_nonneg_left hd₁ (sub_nonneg.mpr hp₁))
    (mul_le_mul_of_nonneg_left hd₀ hp₀)).trans_eq (by ring)
end FariasGTE
end FariasIdentities
end FariasSecondOrderBias
/-! ### Concrete two-state Markov queueing witness: O(δ) naive bias vs O(δ²) DQ bias -/
private def twoStateStat (u : ℝ) : Measure Bool :=
  binaryMixtureMeasure u (Measure.dirac true) (Measure.dirac false)
private theorem isProb_twoStateStat {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    IsProbabilityMeasure (twoStateStat u) := by
  refine ⟨?_⟩; rw [twoStateStat, binaryMixtureMeasure_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, ← ENNReal.ofReal_add hu₀ (sub_nonneg.mpr hu₁)]; simp
private theorem integral_twoStateStat {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (f : Bool → ℝ) :
    ∫ s, f s ∂(twoStateStat u) = (1 - u) * f false + u * f true := by
  have hd : ∀ b, Integrable f (Measure.dirac b) := fun b ↦
    integrable_dirac' (measurable_of_finite f).stronglyMeasurable (by simp)
  rw [twoStateStat, binaryMixtureMeasure_def, integral_add_measure
      ((hd true).smul_measure ENNReal.ofReal_ne_top)
      ((hd false).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac' f true (measurable_of_finite f).stronglyMeasurable,
    integral_dirac' f false (measurable_of_finite f).stronglyMeasurable,
    ENNReal.toReal_ofReal hu₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hu₁), smul_eq_mul,
    smul_eq_mul]; ring
private def twoStateKernel (u : ℝ) : Kernel Bool Bool :=
  (Kernel.const Bool (twoStateStat u)).stdLazyKernel
private theorem inv_twoStateKernel {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    IsMarkovKernel (twoStateKernel u) ∧ (twoStateKernel u).Invariant (twoStateStat u) := by
  have : IsProbabilityMeasure (twoStateStat u) := isProb_twoStateStat hu₀ hu₁
  refine ⟨by rw [twoStateKernel]; infer_instance, Kernel.Invariant.stdLazyKernel ?_⟩
  rw [Kernel.Invariant]; ext A hA; rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [Kernel.const_apply, lintegral_const, measure_univ, mul_one]
private theorem step_twoState {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (f : Bool → ℝ) (s : Bool) :
    markovStepOp (twoStateKernel u) f s =
      (1 / 2) * f s + (1 / 2) * ((1 - u) * f false + u * f true) := by
  have : IsProbabilityMeasure (twoStateStat u) := isProb_twoStateStat hu₀ hu₁
  rw [twoStateKernel, Kernel.markovStepOp_stdLazyKernel_of_finite, markovStepOp_apply,
    Kernel.const_apply, integral_twoStateStat hu₀ hu₁]
private theorem mix_twoStateKernel {p : ℝ} (u₀ u₁ : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hu₀0 : 0 ≤ u₀) (hu₀1 : u₀ ≤ 1) (hu₁0 : 0 ≤ u₁) (hu₁1 : u₁ ≤ 1) :
    binaryMixtureKernel p (twoStateKernel u₁) (twoStateKernel u₀) =
      twoStateKernel ((1 - p) * u₀ + p * u₁) := by
  have := (inv_twoStateKernel hu₀0 hu₀1).1; have := (inv_twoStateKernel hu₁0 hu₁1).1
  have := isMarkovKernel_binaryMixtureKernel hp₀ hp₁ (twoStateKernel u₁) (twoStateKernel u₀)
  have := (inv_twoStateKernel (u := (1 - p) * u₀ + p * u₁) (by nlinarith) (by nlinarith)).1
  ext s : 1; rw [Measure.ext_iff_singleton]; intro b
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  have hind : ∀ μ : Measure Bool, (μ {b}).toReal = ∫ x, ({b} : Set Bool).indicator 1 x ∂μ :=
    fun μ ↦ by rw [integral_indicator_one (measurableSet_singleton b), Measure.real]
  rw [hind, hind, ← markovStepOp_apply, ← markovStepOp_apply,
    markovStepOp_mixKernel hp₀ hp₁ _ _ Integrable.of_finite Integrable.of_finite,
    step_twoState hu₀0 hu₀1, step_twoState hu₁0 hu₁1,
    step_twoState (by nlinarith) (by nlinarith)]; ring
private def twoStateC₀ : Bool → ℝ := fun s ↦ if s then 2 else 1
private def twoStateC₁ (δ : ℝ) : Bool → ℝ := fun s ↦ if s then 2 + δ else 1
private theorem twoState_nv_eq {p δ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    let u₁ := 1 / 4 + δ; let up := (1 - p) * (1 / 4) + p * u₁
    (0 ≤ u₁ ∧ u₁ ≤ 1) ∧ (0 ≤ up ∧ up ≤ 1) ∧
    naiveAsymptoticLimit (twoStateStat up) twoStateC₀ (twoStateC₁ δ) -
      gteResponse (∫ s, twoStateC₀ s ∂(twoStateStat (1 / 4)))
        (∫ s, twoStateC₁ δ s ∂(twoStateStat u₁)) = -δ - (1 - p) * δ ^ 2 := by
  let u₁ := 1 / 4 + δ; let up := (1 - p) * (1 / 4) + p * u₁
  have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1 := ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
  have hup : 0 ≤ up ∧ up ≤ 1 := ⟨by dsimp [up]; nlinarith, by dsimp [up, u₁]; nlinarith⟩
  refine ⟨hu₁, hup, ?_⟩
  rw [naiveAsymptoticLimit_apply, integral_twoStateStat (u := up) hup.1 hup.2, gteResponse_apply,
    integral_twoStateStat (u := u₁) hu₁.1 hu₁.2,
    integral_twoStateStat (u := 1 / 4) (by norm_num) (by norm_num)]
  dsimp [twoStateC₀, twoStateC₁, up, u₁]; ring
/-- Two-state Markov witness with `0 < GTE` and `naiveAsymptoticLimit < GTE` (`-O(δ)` bias). -/
theorem twoState_naive_strict_underestimation {p δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    ∃ (κ₀ κ₁ : Kernel Bool Bool) (π₀ π₁ πp : Measure Bool) (c₀ c₁ : Bool → ℝ),
      let gte := gteResponse (∫ s, c₀ s ∂π₀) (∫ s, c₁ s ∂π₁)
      IsMarkovKernel κ₀ ∧ IsMarkovKernel κ₁ ∧
      IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧ IsProbabilityMeasure πp ∧
      κ₀.Invariant π₀ ∧ κ₁.Invariant π₁ ∧ (binaryMixtureKernel p κ₁ κ₀).Invariant πp ∧
      0 < gte ∧ ∫ s, c₁ s ∂πp < ∫ s, c₁ s ∂π₁ ∧ ∫ s, c₀ s ∂π₀ < ∫ s, c₀ s ∂πp ∧
      naiveAsymptoticLimit πp c₀ c₁ < gte ∧
      naiveAsymptoticLimit πp c₀ c₁ - gte = -δ - (1 - p) * δ ^ 2 := by
  let u₁ := 1 / 4 + δ; let up := (1 - p) * (1 / 4) + p * u₁
  obtain ⟨hu₁, hup, hnv⟩ := twoState_nv_eq hp₀.le hp₁.le hδ₀.le hδ₁
  have h1pδ : 0 < (1 - p) * δ := mul_pos (sub_pos.mpr hp₁) hδ₀
  have hinv_p : (binaryMixtureKernel p (twoStateKernel u₁) (twoStateKernel (1 / 4))).Invariant
      (twoStateStat up) := by
    rw [mix_twoStateKernel (1 / 4) u₁ hp₀.le hp₁.le (by norm_num) (by norm_num) hu₁.1 hu₁.2]
    exact (inv_twoStateKernel hup.1 hup.2).2
  refine ⟨twoStateKernel (1 / 4), twoStateKernel u₁, twoStateStat (1 / 4), twoStateStat u₁,
    twoStateStat up, twoStateC₀, twoStateC₁ δ,
    (inv_twoStateKernel (by norm_num) (by norm_num)).1, (inv_twoStateKernel hu₁.1 hu₁.2).1,
    isProb_twoStateStat (by norm_num) (by norm_num), isProb_twoStateStat hu₁.1 hu₁.2,
    isProb_twoStateStat hup.1 hup.2, (inv_twoStateKernel (by norm_num) (by norm_num)).2,
    (inv_twoStateKernel hu₁.1 hu₁.2).2, hinv_p, ?_, ?_, ?_, ?_, hnv⟩
  · rw [gteResponse_apply, integral_twoStateStat (u := u₁) hu₁.1 hu₁.2,
      integral_twoStateStat (u := 1 / 4) (by norm_num) (by norm_num)]
    dsimp [twoStateC₀, twoStateC₁, u₁]; nlinarith
  · rw [integral_twoStateStat (u := up) hup.1 hup.2, integral_twoStateStat (u := u₁) hu₁.1 hu₁.2]
    dsimp [twoStateC₁, up, u₁]; nlinarith [mul_pos h1pδ hδ₀]
  · rw [integral_twoStateStat (u := 1 / 4) (by norm_num) (by norm_num),
      integral_twoStateStat (u := up) hup.1 hup.2]
    dsimp [twoStateC₀, up, u₁]; nlinarith [mul_pos hp₀ hδ₀]
  · linarith [mul_pos h1pδ hδ₀]
/-- Two-state witness showing `O(δ²)` Differences-in-`Q` bias strictly smaller than Naive bias. -/
theorem twoState_dq_second_order_vs_naive {p δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    ∃ (κ₀ κ₁ : Kernel Bool Bool) (π₀ π₁ πp : Measure Bool) (c₀ c₁ V : Bool → ℝ) (cbar : ℝ),
      let gte := gteResponse (∫ s, c₀ s ∂π₀) (∫ s, c₁ s ∂π₁)
      let dqBias := (∫ s, poissonAdvantageDiff κ₀ κ₁ c₀ c₁ V s ∂πp) - gte
      (∀ s, V s - markovStepOp (binaryMixtureKernel p κ₁ κ₀) V s =
        mixedStepCost p c₀ c₁ s - cbar) ∧
      dqBias = (2 * p - 1) * δ ^ 2 ∧ |dqBias| ≤ δ ^ 2 ∧
      |dqBias| < |naiveAsymptoticLimit πp c₀ c₁ - gte| := by
  let u₁ := 1 / 4 + δ; let up := (1 - p) * (1 / 4) + p * u₁
  obtain ⟨hu₁, hup, hnv⟩ := twoState_nv_eq hp₀.le hp₁.le hδ₀.le hδ₁
  have := (inv_twoStateKernel (u := 1 / 4) (by norm_num) (by norm_num)).1
  have := (inv_twoStateKernel hu₁.1 hu₁.2).1
  let cbar := (1 - up) * mixedStepCost p twoStateC₀ (twoStateC₁ δ) false +
    up * mixedStepCost p twoStateC₀ (twoStateC₁ δ) true
  let V : Bool → ℝ := fun s ↦ 2 * (mixedStepCost p twoStateC₀ (twoStateC₁ δ) s - cbar)
  have hpois (s : Bool) : V s - markovStepOp (binaryMixtureKernel p (twoStateKernel u₁)
      (twoStateKernel (1 / 4))) V s = mixedStepCost p twoStateC₀ (twoStateC₁ δ) s - cbar := by
    rw [markovStepOp_mixKernel hp₀.le hp₁.le _ _ Integrable.of_finite Integrable.of_finite,
      step_twoState (by norm_num) (by norm_num), step_twoState hu₁.1 hu₁.2]
    cases s <;> (dsimp [V, cbar, mixedStepCost, twoStateC₀, twoStateC₁, up, u₁]; ring)
  have hbias : (∫ s, poissonAdvantageDiff (twoStateKernel (1 / 4)) (twoStateKernel u₁)
      twoStateC₀ (twoStateC₁ δ) V s ∂(twoStateStat up)) -
      gteResponse (∫ s, twoStateC₀ s ∂(twoStateStat (1 / 4)))
        (∫ s, twoStateC₁ δ s ∂(twoStateStat u₁)) = (2 * p - 1) * δ ^ 2 := by
    rw [integral_twoStateStat (u := up) hup.1 hup.2, gteResponse_apply,
      integral_twoStateStat (u := u₁) hu₁.1 hu₁.2,
      integral_twoStateStat (u := 1 / 4) (by norm_num) (by norm_num)]
    simp only [poissonAdvantageDiff_apply]
    rw [step_twoState hu₁.1 hu₁.2 V false, step_twoState (by norm_num) (by norm_num) V false,
      step_twoState hu₁.1 hu₁.2 V true, step_twoState (by norm_num) (by norm_num) V true]
    dsimp [V, cbar, mixedStepCost, twoStateC₀, twoStateC₁, up, u₁]; ring
  have habs_dq : |(2 * p - 1) * δ ^ 2| ≤ δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    nlinarith [abs_le.mpr (⟨by linarith, by linarith⟩ : -1 ≤ 2 * p - 1 ∧ 2 * p - 1 ≤ 1),
      sq_nonneg δ]
  have hnn : 0 ≤ (1 - p) * δ ^ 2 := mul_nonneg (sub_nonneg.mpr hp₁.le) (sq_nonneg δ)
  have habs_nv : |-δ - (1 - p) * δ ^ 2| = δ + (1 - p) * δ ^ 2 := by
    rw [show -δ - (1 - p) * δ ^ 2 = -(δ + (1 - p) * δ ^ 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
  refine ⟨twoStateKernel (1 / 4), twoStateKernel u₁, twoStateStat (1 / 4), twoStateStat u₁,
    twoStateStat up, twoStateC₀, twoStateC₁ δ, V, cbar, hpois, hbias, ?_, ?_⟩
  · rw [hbias]; exact habs_dq
  · rw [hbias, hnv, habs_nv]; exact habs_dq.trans_lt (by nlinarith)
/-! ### Truncated Q-estimators, c̄-invariance, and geometric truncation bias decay -/
private theorem armMean_sub_const {ι : Type*} {A : Finset ι} (hA : A.Nonempty) (v : ι → ℝ)
    (c : ℝ) : armMean A (fun j ↦ v j - c) = armMean A v - c := by
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [armMean_apply, armMean_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp [hc]
private theorem truncQ_eq_zero_sub (c : ℕ → ℝ) (cbar : ℝ) (L : ℕ) :
    truncQ c cbar L = fun j ↦ truncQ c 0 L j - (L + 1 : ℝ) * cbar := by
  ext j; rw [truncQ_apply, truncQ_apply, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [sub_zero, Nat.cast_add, Nat.cast_one]
section TruncatedQ
variable {S : Finset ℕ} {a : ℕ → Bool} (hT : (treatmentTasks S a).Nonempty)
  (hC : (controlTasks S a).Nonempty)
include hT hC
/-- When both arms are nonempty, `dqResponseEstimator` is invariant to `cbar`. -/
theorem dqResponseEstimator_indep_cbar (cw : ℕ → ℝ) (cbar : ℝ) (L : ℕ) :
    dqResponseEstimator S a cw cbar L = dqResponseEstimator S a cw 0 L := by
  rw [dqResponseEstimator_apply, dqResponseEstimator_apply, truncQ_eq_zero_sub cw cbar L,
    armMean_sub_const hT, armMean_sub_const hC]; ring
/-- When both arms are nonempty, `dqQueueEstimator` is invariant to `cbar`. -/
theorem dqQueueEstimator_indep_cbar (lam : ℝ) (cq : ℕ → ℝ) (cbar : ℝ) (L : ℕ) :
    dqQueueEstimator S a lam cq cbar L = dqQueueEstimator S a lam cq 0 L := by
  rw [dqQueueEstimator_apply, dqQueueEstimator_apply, truncQ_eq_zero_sub cq cbar L,
    armMean_sub_const hT, armMean_sub_const hC]; congr 1; ring
/-- At horizon `L = 0` with nonempty arms, `dqResponseEstimator` reduces to `naiveEstimator`. -/
theorem dqResponseEstimator_zero (cw : ℕ → ℝ) (cbar : ℝ) :
    dqResponseEstimator S a cw cbar 0 = naiveEstimator S a cw := by
  have h0 : truncQ cw 0 0 = cw := funext fun j ↦ (truncQ_zero cw 0 j).trans (sub_zero _)
  rw [dqResponseEstimator_indep_cbar hT hC cw cbar 0, dqResponseEstimator_apply, h0,
    naiveEstimator_apply]
end TruncatedQ
/-- Exact truncation-bias tail identity from step `L + 1` onward. -/
theorem trueQFunction_sub_sum_qStepTerm {S : Type*} [MeasurableSpace S] {κ₀ κ₁ : Kernel S S}
    {p : ℝ} {c₀ c₁ : S → ℝ} {cbar : ℝ} {s : S} {a : Bool}
    (hsum : Summable (qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a)) (L : ℕ) :
    trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a -
        ∑ k ∈ range (L + 1), qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a k =
      ∑' m : ℕ, qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a (m + (L + 1)) := by
  rw [trueQFunction_apply, ← hsum.sum_add_tsum_nat_add (L + 1)]; ring
/-- Geometric truncation-bias bound `(C / (1 - r)) * r ^ (L + 1)` and convergence as `L → ∞`. -/
theorem abs_trueQFunction_sub_sum_qStepTerm_le {S : Type*} [MeasurableSpace S]
    {κ₀ κ₁ : Kernel S S} {p : ℝ} {c₀ c₁ : S → ℝ} {cbar C r : ℝ} {s : S} {a : Bool}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hstep : ∀ k : ℕ, |qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a k| ≤ C * r ^ k) (L : ℕ) :
    let S_Q := fun M ↦ ∑ k ∈ range (M + 1), qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a k
    |trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a - S_Q L| ≤ (C / (1 - r)) * r ^ (L + 1) ∧
    Tendsto S_Q atTop (nhds (trueQFunction κ₀ κ₁ p c₀ c₁ cbar s a)) := by
  have hsum := (summable_abs_and_tsum_le_geom hr₀ hr₁ hstep).1.of_abs
  refine ⟨?_, ?_⟩
  · dsimp only; rw [trueQFunction_sub_sum_qStepTerm hsum L]
    exact ((summable_abs_and_tsum_le_geom hr₀ hr₁
      (f := fun m ↦ qStepTerm κ₀ κ₁ p c₀ c₁ cbar s a (m + (L + 1))) (C := C * r ^ (L + 1))
      fun m ↦ (hstep (m + (L + 1))).trans_eq (by rw [pow_add]; ring)).2).trans_eq (by ring)
  · rw [trueQFunction_apply]; exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
/-! ### Little's-Law mixed Q-functions, variance optimality, and α > 1 extrapolation -/
section MixedDQ
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Bilinear variance expansion of `mixedTruncQ` in terms of `(α - 1)` and `λ`. -/
theorem variance_mixedTruncQ (lam α : ℝ) {Qw Qq : Ω → ℝ} (hQw : MemLp Qw 2 μ)
    (hQq : MemLp Qq 2 μ) : Var[fun ω ↦ mixedTruncQ lam α (Qw ω) (Qq ω); μ] =
      α ^ 2 * Var[Qw; μ] + ((α - 1) ^ 2 / lam ^ 2) * Var[Qq; μ] -
        (2 * α * (α - 1) / lam) * cov[Qw, Qq; μ] := by
  have hY : MemLp (fun ω ↦ Qq ω / lam) 2 μ := by simpa [div_eq_inv_mul] using hQq.const_mul lam⁻¹
  have hVY : Var[fun ω ↦ Qq ω / lam; μ] = Var[Qq; μ] / lam ^ 2 := by
    rw [show (fun ω ↦ Qq ω / lam) = fun ω ↦ lam⁻¹ * Qq ω by ext; ring, variance_const_mul,
      inv_pow, div_eq_mul_inv, mul_comm]
  simp only [mixedTruncQ_apply]
  rw [variance_affineMix α hQw hY, hVY, covariance_fun_div_right]; ring
/-- Univariate quadratic polynomial form in `α` of `Var[mixedTruncQ]`. -/
theorem variance_mixedTruncQ_quadratic (lam α : ℝ) {Qw Qq : Ω → ℝ} (hQw : MemLp Qw 2 μ)
    (hQq : MemLp Qq 2 μ) : Var[fun ω ↦ mixedTruncQ lam α (Qw ω) (Qq ω); μ] =
      α ^ 2 * (Var[Qw; μ] + Var[Qq; μ] / lam ^ 2 - 2 * cov[Qw, Qq; μ] / lam) +
        2 * α * (cov[Qw, Qq; μ] / lam - Var[Qq; μ] / lam ^ 2) + Var[Qq; μ] / lam ^ 2 := by
  rw [variance_mixedTruncQ lam α hQw hQq]; ring
/-- Global population variance optimality of `optimalDQMixWeight`, dominating both endpoints. -/
theorem variance_mixedTruncQ_optimalDQMixWeight_le {lam : ℝ} (hlam : lam ≠ 0) {Qw Qq : Ω → ℝ}
    (hQw : MemLp Qw 2 μ) (hQq : MemLp Qq 2 μ) (α : ℝ) :
    let QOpt := fun ω ↦ mixedTruncQ lam (optimalDQMixWeight lam Qw Qq μ) (Qw ω) (Qq ω)
    Var[QOpt; μ] ≤ Var[fun ω ↦ mixedTruncQ lam α (Qw ω) (Qq ω); μ] ∧
    Var[QOpt; μ] ≤ Var[Qw; μ] ∧ Var[QOpt; μ] ≤ Var[Qq; μ] / lam ^ 2 := by
  have hall (β : ℝ) : Var[fun ω ↦ mixedTruncQ lam (optimalDQMixWeight lam Qw Qq μ) (Qw ω) (Qq ω);
      μ] ≤ Var[fun ω ↦ mixedTruncQ lam β (Qw ω) (Qq ω); μ] := by
    simp only [mixedTruncQ_apply, optimalDQMixWeight_def]
    exact variance_affineMix_optimalScaledMixWeight_le hlam hQw hQq β
  refine ⟨hall α, by simpa [mixedTruncQ_apply] using hall 1, ?_⟩
  exact (hall 0).trans_eq (by rw [variance_mixedTruncQ lam 0 hQw hQq]; ring)
/-- Extrapolation criterion `1 < optimalDQMixWeight lam Qw Qq μ ↔ lam * Var[Qw] < cov[Qw, Qq]`. -/
theorem one_lt_optimalDQMixWeight_iff {lam : ℝ} (hlam : 0 < lam) {Qw Qq : Ω → ℝ}
    (hQw : MemLp Qw 2 μ) (hQq : MemLp Qq 2 μ) (hpos : 0 < Var[Qw - (fun ω ↦ Qq ω / lam); μ]) :
    1 < optimalDQMixWeight lam Qw Qq μ ↔ lam * Var[Qw; μ] < cov[Qw, Qq; μ] := by
  have hY : MemLp (fun ω ↦ Qq ω / lam) 2 μ := by simpa [div_eq_inv_mul] using hQq.const_mul lam⁻¹
  rw [optimalDQMixWeight_def, optimalScaledMixWeight_eq_optimalMixWeight_div hlam.ne',
    one_lt_optimalMixWeight_iff hQw hY hpos, covariance_fun_div_right, lt_div_iff₀ hlam, mul_comm]
end MixedDQ
/-- Bias decomposition and equal-bias retention of `affineMix α` for `dqMixedEstimator`. -/
theorem dqMixed_bias_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (α gte : ℝ)
    {dqW dqQ : Ω → ℝ} (hW : Integrable dqW μ) (hQ : Integrable dqQ μ) :
    ((∫ ω, affineMix α (dqW ω) (dqQ ω) ∂μ) - gte =
      α * ((∫ ω, dqW ω ∂μ) - gte) + (1 - α) * ((∫ ω, dqQ ω ∂μ) - gte)) ∧
    (∫ ω, dqW ω ∂μ = ∫ ω, dqQ ω ∂μ →
      (∫ ω, affineMix α (dqW ω) (dqQ ω) ∂μ) - gte = (∫ ω, dqW ω ∂μ) - gte) := by
  have h := (congrArg (· - gte) (integral_affineMix α hW hQ)).trans (affineMix_sub_target α _ _ _)
  exact ⟨h, fun heq ↦ by rw [h, heq]; ring⟩
/-- Empirical `sampleVariance` quadratic expansion for `mixedTruncQ`. -/
theorem sampleVariance_mixedTruncQ {κ : Type*} [Fintype κ] (lam α : ℝ) (qw qq : κ → ℝ) :
    sampleVariance (fun j ↦ mixedTruncQ lam α (qw j) (qq j)) =
      α ^ 2 * (sampleVariance qw + sampleVariance qq / lam ^ 2 -
          2 * sampleCovariance qw qq / lam) +
        2 * α * (sampleCovariance qw qq / lam - sampleVariance qq / lam ^ 2) +
        sampleVariance qq / lam ^ 2 := by
  have heq : (fun j ↦ qq j / lam) = fun j ↦ lam⁻¹ * qq j := by ext; ring
  simp only [mixedTruncQ_apply]; rw [sampleVariance_affineMix_quadratic α qw, heq,
    sampleVariance_const_mul, sampleCovariance_const_mul_right, inv_pow]; ring
/-- Global empirical `sampleVariance` optimality of `optimalSampleDQMixWeight` across `α ∈ ℝ`. -/
theorem sampleVariance_mixedTruncQ_optimalSampleDQMixWeight_le {κ : Type*} [Fintype κ] {lam : ℝ}
    (hlam : lam ≠ 0) (qw qq : κ → ℝ) (α : ℝ) :
    let qOpt := fun j ↦ mixedTruncQ lam (optimalSampleDQMixWeight lam qw qq) (qw j) (qq j)
    sampleVariance qOpt ≤ sampleVariance (fun j ↦ mixedTruncQ lam α (qw j) (qq j)) ∧
    sampleVariance qOpt ≤ sampleVariance qw ∧
    sampleVariance qOpt ≤ sampleVariance qq / lam ^ 2 := by
  have hall (β : ℝ) : sampleVariance (fun j ↦ mixedTruncQ lam (optimalSampleDQMixWeight lam qw qq)
      (qw j) (qq j)) ≤ sampleVariance (fun j ↦ mixedTruncQ lam β (qw j) (qq j)) := by
    simp only [mixedTruncQ_apply, optimalSampleDQMixWeight_def]
    exact sampleVariance_affineMix_optimalScaledSampleMixWeight_le hlam qw qq β
  refine ⟨hall α, by simpa [mixedTruncQ_apply] using hall 1, ?_⟩
  exact (hall 0).trans_eq (by rw [sampleVariance_mixedTruncQ lam 0 qw qq]; ring)
/-- Exact affine decomposition `DQ̂_mix^L = α * DQ̂_w^L + (1 - α) * DQ̂_q^L`. -/
theorem dqMixedEstimator_eq_affineMix (S : Finset ℕ) (a : ℕ → Bool) (lam α : ℝ)
    (cw cq : ℕ → ℝ) (cbarw cbarq : ℝ) (L : ℕ) :
    dqMixedEstimator S a lam α cw cq cbarw cbarq L =
      affineMix α (dqResponseEstimator S a cw cbarw L) (dqQueueEstimator S a lam cq cbarq L) := by
  simp only [dqMixedEstimator_apply, dqResponseEstimator_apply, dqQueueEstimator_apply,
    armMean_apply, mixedTruncQ_apply, affineMix_def, sum_add_distrib, ← mul_sum, ← sum_div]
  ring
/-- When both arms are nonempty, `dqMixedEstimator` is invariant to `cbarw` and `cbarq`. -/
theorem dqMixedEstimator_indep_cbar {S : Finset ℕ} {a : ℕ → Bool}
    (hT : (treatmentTasks S a).Nonempty) (hC : (controlTasks S a).Nonempty) (lam α : ℝ)
    (cw cq : ℕ → ℝ) (cbarw cbarq : ℝ) (L : ℕ) :
    dqMixedEstimator S a lam α cw cq cbarw cbarq L = dqMixedEstimator S a lam α cw cq 0 0 L := by
  rw [dqMixedEstimator_eq_affineMix, dqMixedEstimator_eq_affineMix,
    dqResponseEstimator_indep_cbar hT hC, dqQueueEstimator_indep_cbar hT hC]
/-- Simultaneous bias reduction on `(1, 1 + bw / (bq - bw)]` whenever `0 < bw < bq`. -/
theorem abs_affineMix_bias_lt_of_extrapolated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {gte : ℝ} {dqW dqQ : Ω → ℝ} (hW : Integrable dqW μ) (hQ : Integrable dqQ μ)
    (hbw : 0 < (∫ ω, dqW ω ∂μ) - gte) (hbq : (∫ ω, dqW ω ∂μ) - gte < (∫ ω, dqQ ω ∂μ) - gte) :
    let bw := (∫ ω, dqW ω ∂μ) - gte; let bq := (∫ ω, dqQ ω ∂μ) - gte
    1 < 1 + bw / (bq - bw) ∧ ∀ α : ℝ, 1 < α → α ≤ 1 + bw / (bq - bw) →
      0 ≤ (∫ ω, affineMix α (dqW ω) (dqQ ω) ∂μ) - gte ∧
      |(∫ ω, affineMix α (dqW ω) (dqQ ω) ∂μ) - gte| < bw ∧ bw < bq := by
  set bw := (∫ ω, dqW ω ∂μ) - gte; set bq := (∫ ω, dqQ ω ∂μ) - gte
  have hdiff : 0 < bq - bw := sub_pos.mpr hbq
  refine ⟨lt_add_of_pos_right 1 (div_pos hbw hdiff), fun α hα₁ hα₂ ↦ ?_⟩
  have hle : (α - 1) * (bq - bw) ≤ bw := (le_div_iff₀ hdiff).mp (by linarith)
  have hgt : 0 < (α - 1) * (bq - bw) := mul_pos (sub_pos.mpr hα₁) hdiff
  have hid : (∫ ω, affineMix α (dqW ω) (dqQ ω) ∂μ) - gte = bw - (α - 1) * (bq - bw) := by
    rw [(dqMixed_bias_decomp α gte hW hQ).1]; ring
  have hnn : 0 ≤ (∫ ω, affineMix α (dqW ω) (dqQ ω) ∂μ) - gte := by linarith
  exact ⟨hnn, by rw [abs_of_nonneg hnn]; linarith, hbq⟩
/-- Joint `Fin 3` witness with `1 < α̂` and strict variance/bias gains over `wDQ` and `qDQ`. -/
theorem exists_joint_extrapolated_dqMix_strict_reduction :
    ∃ (lam gte : ℝ) (qw qq : Fin 3 → ℝ),
      let αHat := optimalSampleDQMixWeight lam qw qq
      let qmix := fun j ↦ mixedTruncQ lam αHat (qw j) (qq j)
      0 < lam ∧ 1 < αHat ∧ 0 < sampleVariance qmix ∧ sampleVariance qmix < sampleVariance qw ∧
      sampleVariance qmix < sampleVariance (fun j ↦ qq j / lam) ∧
      |sampleMean qmix - gte| < |sampleMean qw - gte| ∧
      |sampleMean qw - gte| < |sampleMean (fun j ↦ qq j / lam) - gte| := by
  let qw : Fin 3 → ℝ := ![3 / 2, 5 / 2, 7 / 2]; let qq : Fin 3 → ℝ := ![0, 8, 10]
  have hm : sampleMean qw = 5 / 2 ∧ sampleMean qq = 6 ∧ sampleMean (fun j ↦ qq j / 2) = 3 := by
    simp only [sampleMean_apply, Fin.sum_univ_three]; norm_num [qw, qq]
  have hmom : sampleVariance qw = 2 / 3 ∧ sampleVariance qq = 56 / 3 ∧
      sampleCovariance qw qq = 10 / 3 := by
    simp only [sampleVariance_def, sampleCentralMoment_def, sampleCovariance_def, hm.1, hm.2.1,
      Fin.sum_univ_three]; norm_num [qw, qq]
  have hα : optimalSampleDQMixWeight 2 qw qq = 3 / 2 := by
    rw [optimalSampleDQMixWeight_eq, hmom.1, hmom.2.1, hmom.2.2]; norm_num
  have hv : sampleVariance (fun j ↦ mixedTruncQ 2 (3 / 2) (qw j) (qq j)) = 1 / 6 ∧
      sampleVariance (fun j ↦ qq j / 2) = 14 / 3 :=
    ⟨by rw [sampleVariance_mixedTruncQ, hmom.1, hmom.2.1, hmom.2.2]; norm_num, by
      rw [show (fun j ↦ qq j / 2) = fun j ↦ (2⁻¹ : ℝ) * qq j by ext; ring,
        sampleVariance_const_mul, hmom.2.1]; norm_num⟩
  refine ⟨2, 2, qw, qq, ?_⟩; dsimp only
  rw [hα, hv.1, hmom.1, hv.2, hm.1, hm.2.2]; simp only [mixedTruncQ_apply]
  rw [sampleMean_affineMix, hm.1, hm.2.2, affineMix_def]; norm_num
end Papers.arxiv_2605_29641
