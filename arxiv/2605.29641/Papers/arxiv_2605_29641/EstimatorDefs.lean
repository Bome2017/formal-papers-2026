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

public import PaperLib.Probability.MonteCarlo.ControlVariate
public import Papers.arxiv_2605_29641.Policies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shared Experimentation Data, Naive, and Differences-in-Q Estimator Definitions

Canonical definitions and basic evaluation APIs for Bernoulli scheduling experiments, partially
observed sample cost estimators, control and treatment task partitions, the naive
difference-in-means estimator, truncated Monte Carlo `Q`-estimators, response-time and
queue-length Differences-in-`Q` (DQ) estimators, and Little's-Law mixed Differences-in-`Q`
estimators (`arXiv:2605.29641v2`, §4).

## Main definitions

* `Papers.«arxiv-2605.29641».sampledResponseCost`, `Papers.«arxiv-2605.29641».sampledQueueCost`:
  arrival-time data-oriented response-time and queue-length cost estimators.
* `Papers.«arxiv-2605.29641».controlTasks`, `Papers.«arxiv-2605.29641».treatmentTasks`,
  `Papers.«arxiv-2605.29641».armMean`, `Papers.«arxiv-2605.29641».naiveEstimator`:
  control/treatment index sets, arm sample averages, and the naive estimator.
* `Papers.«arxiv-2605.29641».truncQ`, `Papers.«arxiv-2605.29641».dqQueueEstimator`,
  `Papers.«arxiv-2605.29641».dqResponseEstimator`: truncated `Q`-functions and `qDQ`/`wDQ`
  estimators.
* `Papers.«arxiv-2605.29641».mixedTruncQ`, `Papers.«arxiv-2605.29641».optimalDQMixWeight`,
  `Papers.«arxiv-2605.29641».optimalSampleDQMixWeight`,
  `Papers.«arxiv-2605.29641».dqMixedEstimator`: Little's-Law mixed `Q`-functions, optimal mixing
  weights, and `mixDQ` estimator.

## Source correspondence

* `paper.tex` §4.1 (`\label{observe;state;power-of-d1d2}`,
  `\label{def;est;qcost}`, `\label{def nv est.}`), §4.2 (`\label{def;qq;hat}`,
  `\label{def;qdq}`, `\label{def;wdq}`), and §4.3 (`\label{def;mixQ}`, `\label{optimal;k}`,
  `\label{def;qmix;hat}`, `\label{def;mixdq}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_29641

/-! ### Instantaneous arrival-time cost estimators -/

/-- Estimated FIFO response-time cost `μ_{ι}⁻¹ * (q_{ι} + 1)` for a task routed to server `ι`
at pre-arrival queue length `q_ι` (equivalently `min_{1 ≤ k ≤ d} l_k` under power-of-`d`). -/
def sampledResponseCost {N : ℕ} (μ : Fin N → ℝ) (assignedQueue : ℕ) (ι : Fin N) : ℝ :=
  (μ ι)⁻¹ * ((assignedQueue : ℝ) + 1)
/-- Unapplied equation for `sampledResponseCost`. -/
theorem sampledResponseCost_def {N : ℕ} (μ : Fin N → ℝ) :
    sampledResponseCost μ = fun (assignedQueue : ℕ) ι ↦ (μ ι)⁻¹ * ((assignedQueue : ℝ) + 1) := by
  rfl
/-- Pointwise evaluation formula for `sampledResponseCost`. -/
@[simp, grind =] theorem sampledResponseCost_apply {N : ℕ} (μ : Fin N → ℝ) (assignedQueue : ℕ)
    (ι : Fin N) : sampledResponseCost μ assignedQueue ι = (μ ι)⁻¹ * ((assignedQueue : ℝ) + 1) := by
  rfl

/-- Agreement of `sampledResponseCost` with `serverResponseCost` when `assignedQueue = q ι`. -/
theorem sampledResponseCost_eq_serverResponseCost {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ)
    (ι : Fin N) : sampledResponseCost μ (q ι) ι = serverResponseCost μ q ι := by simp

/-- Sample-average queue-length cost `(1 / d) * ∑_{k=1}^d l_k` across `d` observed servers. -/
def sampledQueueCost {d : ℕ} (l : Fin d → ℕ) : ℝ :=
  (1 / (d : ℝ)) * ∑ k : Fin d, (l k : ℝ)
/-- Unapplied equation for `sampledQueueCost`. -/
theorem sampledQueueCost_def {d : ℕ} :
    @sampledQueueCost d = fun l ↦ (1 / (d : ℝ)) * ∑ k : Fin d, (l k : ℝ) := by rfl
/-- Evaluation formula for `sampledQueueCost`. -/
@[simp, grind =] theorem sampledQueueCost_apply {d : ℕ} (l : Fin d → ℕ) :
    sampledQueueCost l = (1 / (d : ℝ)) * ∑ k : Fin d, (l k : ℝ) := by rfl

/-- Observed queue-length cost extracted from a partially observed arrival record. -/
def arrivalObsQueueCost {N d₁ d₂ : ℕ} (obs : ArrivalObs N d₁ d₂) : ℝ :=
  sampledQueueCost obs.observedQueues
/-- Unapplied equation for `arrivalObsQueueCost`. -/
theorem arrivalObsQueueCost_def {N d₁ d₂ : ℕ} :
    @arrivalObsQueueCost N d₁ d₂ = fun obs ↦ sampledQueueCost obs.observedQueues := by rfl
/-- Evaluation formula for `arrivalObsQueueCost`. -/
@[simp, grind =] theorem arrivalObsQueueCost_apply {N d₁ d₂ : ℕ} (obs : ArrivalObs N d₁ d₂) :
    arrivalObsQueueCost obs = sampledQueueCost obs.observedQueues := by rfl

/-- The sampled-queue index set of any `ArrivalObs` is nonempty when `d₁, d₂ ≠ 0`. -/
theorem arrivalObs_nonempty {N d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (obs : ArrivalObs N d₁ d₂) :
    (Finset.univ : Finset (Fin (if obs.action then d₂ else d₁))).Nonempty :=
  ⟨⟨0, by cases obs.action <;> simp [NeZero.pos]⟩, Finset.mem_univ _⟩

/-- Observed response-time cost extracted from a partially observed arrival record using the
minimum observed queue length across the sampled servers and the assigned server
`obs.assignedServer`. -/
def arrivalObsResponseCost {N d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (μ : Fin N → ℝ)
    (obs : ArrivalObs N d₁ d₂) : ℝ :=
  sampledResponseCost μ
    (Finset.univ.inf' (arrivalObs_nonempty obs) obs.observedQueues) obs.assignedServer
/-- Unapplied equation for `arrivalObsResponseCost`. -/
theorem arrivalObsResponseCost_def {N d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (μ : Fin N → ℝ) :
    @arrivalObsResponseCost N d₁ d₂ _ _ μ = fun obs ↦
      sampledResponseCost μ
        (Finset.univ.inf' (arrivalObs_nonempty obs) obs.observedQueues) obs.assignedServer := by
  rfl
/-- Evaluation formula for `arrivalObsResponseCost`. -/
@[simp, grind =] theorem arrivalObsResponseCost_apply {N d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (μ : Fin N → ℝ) (obs : ArrivalObs N d₁ d₂) :
    arrivalObsResponseCost μ obs =
      (μ obs.assignedServer)⁻¹ *
        (((Finset.univ.inf' (arrivalObs_nonempty obs) obs.observedQueues : ℕ) : ℝ) + 1) := by rfl

/-! ### Control/treatment task partitions and the naive estimator -/

/-- Subset `𝒞 = {j ∈ S : a_j = false}` of control-assigned tasks within window index set `S`. -/
def controlTasks {ι : Type*} (S : Finset ι) (a : ι → Bool) : Finset ι :=
  S.filter fun j ↦ a j = false
/-- Unapplied equation for `controlTasks`. -/
theorem controlTasks_def {ι : Type*} :
    @controlTasks ι = fun S a ↦ S.filter fun j ↦ a j = false := by rfl
/-- Membership characterization for `controlTasks`. -/
@[simp, grind =] theorem mem_controlTasks_iff {ι : Type*} {S : Finset ι} {a : ι → Bool} {j : ι} :
    j ∈ controlTasks S a ↔ j ∈ S ∧ a j = false := Finset.mem_filter

/-- Subset `𝒯 = {j ∈ S : a_j = true}` of treatment-assigned tasks within window index set `S`. -/
def treatmentTasks {ι : Type*} (S : Finset ι) (a : ι → Bool) : Finset ι :=
  S.filter fun j ↦ a j = true
/-- Unapplied equation for `treatmentTasks`. -/
theorem treatmentTasks_def {ι : Type*} :
    @treatmentTasks ι = fun S a ↦ S.filter fun j ↦ a j = true := by rfl
/-- Membership characterization for `treatmentTasks`. -/
@[simp, grind =] theorem mem_treatmentTasks_iff {ι : Type*} {S : Finset ι} {a : ι → Bool} {j : ι} :
    j ∈ treatmentTasks S a ↔ j ∈ S ∧ a j = true := Finset.mem_filter

/-- Control and treatment task subsets are disjoint. -/
theorem disjoint_controlTasks_treatmentTasks {ι : Type*} (S : Finset ι) (a : ι → Bool) :
    Disjoint (controlTasks S a) (treatmentTasks S a) := by
  rw [Finset.disjoint_left]; intro j hjc hjt; rw [mem_controlTasks_iff] at hjc
  rw [mem_treatmentTasks_iff] at hjt; exact Bool.false_ne_true (hjc.2.symm.trans hjt.2)

/-- Control and treatment task subsets partition `S`. -/
@[simp] theorem controlTasks_union_treatmentTasks {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → Bool) : controlTasks S a ∪ treatmentTasks S a = S := by
  ext j; simp only [Finset.mem_union, mem_controlTasks_iff, mem_treatmentTasks_iff]
  cases a j <;> simp

/-- Cardinalities of control and treatment task subsets sum to `S.card`. -/
theorem card_controlTasks_add_card_treatmentTasks {ι : Type*} (S : Finset ι) (a : ι → Bool) :
    (controlTasks S a).card + (treatmentTasks S a).card = S.card := by
  classical rw [← Finset.card_union_of_disjoint (disjoint_controlTasks_treatmentTasks S a),
    controlTasks_union_treatmentTasks]

/-- Empirical average `(1 / |A|) * ∑_{j ∈ A} v_j` over a finite task index subset `A`. -/
def armMean {ι : Type*} (A : Finset ι) (v : ι → ℝ) : ℝ :=
  (1 / (A.card : ℝ)) * ∑ j ∈ A, v j
/-- Unapplied equation for `armMean`. -/
theorem armMean_def {ι : Type*} :
    @armMean ι = fun A v ↦ (1 / (A.card : ℝ)) * ∑ j ∈ A, v j := by rfl
/-- Evaluation formula for `armMean`. -/
@[grind =] theorem armMean_apply {ι : Type*} (A : Finset ι) (v : ι → ℝ) :
    armMean A v = (1 / (A.card : ℝ)) * ∑ j ∈ A, v j := by rfl
/-- Empty arm subsets evaluate to `0`. -/
@[simp, grind =] theorem armMean_empty {ι : Type*} (v : ι → ℝ) : armMean (∅ : Finset ι) v = 0 := by
  simp [armMean_apply]

/-- Naive difference-in-means GTE estimator
`GTE_NV = (1 / n_T) * ∑_{j ∈ 𝒯} ĉ_{w,j} - (1 / n_C) * ∑_{j ∈ 𝒞} ĉ_{w,j}`. -/
def naiveEstimator {ι : Type*} (S : Finset ι) (a : ι → Bool) (cw : ι → ℝ) : ℝ :=
  armMean (treatmentTasks S a) cw - armMean (controlTasks S a) cw
/-- Unapplied equation for `naiveEstimator`. -/
theorem naiveEstimator_def {ι : Type*} : @naiveEstimator ι =
    fun S a cw ↦ armMean (treatmentTasks S a) cw - armMean (controlTasks S a) cw := by rfl
/-- Evaluation formula for `naiveEstimator`. -/
@[simp, grind =] theorem naiveEstimator_apply {ι : Type*} (S : Finset ι) (a : ι → Bool)
    (cw : ι → ℝ) :
    naiveEstimator S a cw = armMean (treatmentTasks S a) cw - armMean (controlTasks S a) cw := by
  rfl

/-! ### Truncated Monte Carlo Q-functions and Differences-in-Q estimators -/

/-- Horizon-`L` truncated Monte Carlo `Q`-estimator `Q̂_j^L = ∑_{k=0}^L (ĉ_{j+k} - c̄)`. -/
def truncQ (c : ℕ → ℝ) (cbar : ℝ) (L j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (L + 1), (c (j + k) - cbar)
/-- Unapplied equation for `truncQ`. -/
theorem truncQ_def :
    truncQ = fun c cbar L j ↦ ∑ k ∈ Finset.range (L + 1), (c (j + k) - cbar) := by rfl
/-- Evaluation formula for `truncQ`. -/
@[grind =] theorem truncQ_apply (c : ℕ → ℝ) (cbar : ℝ) (L j : ℕ) :
    truncQ c cbar L j = ∑ k ∈ Finset.range (L + 1), (c (j + k) - cbar) := by rfl
/-- At truncation horizon `L = 0`, `truncQ` reduces to `c j - cbar`. -/
@[simp, grind =] theorem truncQ_zero (c : ℕ → ℝ) (cbar : ℝ) (j : ℕ) :
    truncQ c cbar 0 j = c j - cbar := by simp [truncQ_apply]

/-- Queue-length-based Differences-in-`Q` estimator
`DQ̂_q^L = (1 / (n_T * λ)) * ∑_{j ∈ 𝒯} Q̂_{q,j}^L - (1 / (n_C * λ)) * ∑_{j ∈ 𝒞} Q̂_{q,j}^L`. -/
def dqQueueEstimator (S : Finset ℕ) (a : ℕ → Bool) (lam : ℝ) (cq : ℕ → ℝ) (cbar : ℝ)
    (L : ℕ) : ℝ :=
  (armMean (treatmentTasks S a) (truncQ cq cbar L) -
      armMean (controlTasks S a) (truncQ cq cbar L)) / lam
/-- Unapplied equation for `dqQueueEstimator`. -/
theorem dqQueueEstimator_def : dqQueueEstimator = fun S a lam cq cbar L ↦
    (armMean (treatmentTasks S a) (truncQ cq cbar L) -
      armMean (controlTasks S a) (truncQ cq cbar L)) / lam := by rfl
/-- Evaluation formula for `dqQueueEstimator`. -/
@[simp, grind =] theorem dqQueueEstimator_apply (S : Finset ℕ) (a : ℕ → Bool) (lam : ℝ)
    (cq : ℕ → ℝ) (cbar : ℝ) (L : ℕ) :
    dqQueueEstimator S a lam cq cbar L =
      (armMean (treatmentTasks S a) (truncQ cq cbar L) -
        armMean (controlTasks S a) (truncQ cq cbar L)) / lam := by rfl

/-- Response-time-based Differences-in-`Q` estimator
`DQ̂_w^L = (1 / n_T) * ∑_{j ∈ 𝒯} Q̂_{w,j}^L - (1 / n_C) * ∑_{j ∈ 𝒞} Q̂_{w,j}^L`. -/
def dqResponseEstimator (S : Finset ℕ) (a : ℕ → Bool) (cw : ℕ → ℝ) (cbar : ℝ) (L : ℕ) : ℝ :=
  armMean (treatmentTasks S a) (truncQ cw cbar L) -
    armMean (controlTasks S a) (truncQ cw cbar L)
/-- Unapplied equation for `dqResponseEstimator`. -/
theorem dqResponseEstimator_def : dqResponseEstimator = fun S a cw cbar L ↦
    armMean (treatmentTasks S a) (truncQ cw cbar L) -
      armMean (controlTasks S a) (truncQ cw cbar L) := by rfl
/-- Evaluation formula for `dqResponseEstimator`. -/
@[simp, grind =] theorem dqResponseEstimator_apply (S : Finset ℕ) (a : ℕ → Bool) (cw : ℕ → ℝ)
    (cbar : ℝ) (L : ℕ) :
    dqResponseEstimator S a cw cbar L =
      armMean (treatmentTasks S a) (truncQ cw cbar L) -
        armMean (controlTasks S a) (truncQ cw cbar L) := by rfl

/-! ### Little's-Law mixed Q-functions and mixed Differences-in-Q estimator -/

/-- Little's-Law mixed `Q`-value `Q̂_mix^{α,L} = α * Q̂_w^L + (1 - α) * (Q̂_q^L / λ)` built on
`ProbabilityTheory.affineMix`. -/
def mixedTruncQ (lam α Qw Qq : ℝ) : ℝ := affineMix α Qw (Qq / lam)
/-- Unapplied equation for `mixedTruncQ`. -/
theorem mixedTruncQ_def : mixedTruncQ = fun lam α Qw Qq ↦ affineMix α Qw (Qq / lam) := by rfl
/-- Evaluation formula for `mixedTruncQ`. -/
@[simp, grind =] theorem mixedTruncQ_apply (lam α Qw Qq : ℝ) :
    mixedTruncQ lam α Qw Qq = affineMix α Qw (Qq / lam) := by rfl

/-- Equivalent algebraic form `α * Q̂_w - ((α - 1) / λ) * Q̂_q` used in the pre-limit plug-in
definition of `Q̂_{mix,j}^{α̂,L}`. -/
theorem mixedTruncQ_eq_sub_div (lam α Qw Qq : ℝ) :
    mixedTruncQ lam α Qw Qq = α * Qw - ((α - 1) / lam) * Qq := by
  rw [mixedTruncQ_apply, affineMix_def]; ring

/-- Population variance-minimizing mixing weight
`α* = (Var(Q̂_q) - λ Cov(Q̂_w, Q̂_q)) / (λ² Var(Q̂_w) + Var(Q̂_q) - 2 λ Cov(Q̂_w, Q̂_q))`. -/
def optimalDQMixWeight {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (Qw Qq : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  optimalScaledMixWeight lam Qw Qq μ
/-- Unapplied equation for `optimalDQMixWeight`. -/
theorem optimalDQMixWeight_def {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (Qw Qq : Ω → ℝ)
    (μ : Measure Ω) : optimalDQMixWeight lam Qw Qq μ = optimalScaledMixWeight lam Qw Qq μ := by
  rfl
/-- Explicit variance-covariance formula for `optimalDQMixWeight`. -/
theorem optimalDQMixWeight_eq {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (Qw Qq : Ω → ℝ)
    (μ : Measure Ω) :
    optimalDQMixWeight lam Qw Qq μ =
      (Var[Qq; μ] - lam * cov[Qw, Qq; μ]) /
        (lam ^ 2 * Var[Qw; μ] + Var[Qq; μ] - 2 * lam * cov[Qw, Qq; μ]) :=
  optimalScaledMixWeight_def lam Qw Qq μ

/-- Sample-moment variance-minimizing mixing weight `α̂` over a finite task index type `κ`. -/
def optimalSampleDQMixWeight {κ : Type*} [Fintype κ] (lam : ℝ) (qw qq : κ → ℝ) : ℝ :=
  optimalScaledSampleMixWeight lam qw qq
/-- Unapplied equation for `optimalSampleDQMixWeight`. -/
theorem optimalSampleDQMixWeight_def {κ : Type*} [Fintype κ] (lam : ℝ) (qw qq : κ → ℝ) :
    optimalSampleDQMixWeight lam qw qq = optimalScaledSampleMixWeight lam qw qq := by rfl
/-- Explicit sample variance-covariance formula for `optimalSampleDQMixWeight`. -/
theorem optimalSampleDQMixWeight_eq {κ : Type*} [Fintype κ] (lam : ℝ) (qw qq : κ → ℝ) :
    optimalSampleDQMixWeight lam qw qq =
      (sampleVariance qq - lam * sampleCovariance qw qq) /
        (lam ^ 2 * sampleVariance qw + sampleVariance qq - 2 * lam * sampleCovariance qw qq) :=
  optimalScaledSampleMixWeight_def lam qw qq

/-- Mixed Differences-in-`Q` estimator
`DQ̂_mix^L = (1 / n_T) * ∑_{j ∈ 𝒯} Q̂_{mix,j}^{α,L} - (1 / n_C) * ∑_{j ∈ 𝒞} Q̂_{mix,j}^{α,L}`. -/
def dqMixedEstimator (S : Finset ℕ) (a : ℕ → Bool) (lam α : ℝ) (cw cq : ℕ → ℝ)
    (cbarw cbarq : ℝ) (L : ℕ) : ℝ :=
  let qmix := fun j ↦ mixedTruncQ lam α (truncQ cw cbarw L j) (truncQ cq cbarq L j)
  armMean (treatmentTasks S a) qmix - armMean (controlTasks S a) qmix
/-- Unapplied equation for `dqMixedEstimator`. -/
theorem dqMixedEstimator_def : dqMixedEstimator = fun S a lam α cw cq cbarw cbarq L ↦
    let qmix := fun j ↦ mixedTruncQ lam α (truncQ cw cbarw L j) (truncQ cq cbarq L j)
    armMean (treatmentTasks S a) qmix - armMean (controlTasks S a) qmix := by rfl
/-- Evaluation formula for `dqMixedEstimator`. -/
@[simp, grind =] theorem dqMixedEstimator_apply (S : Finset ℕ) (a : ℕ → Bool) (lam α : ℝ)
    (cw cq : ℕ → ℝ) (cbarw cbarq : ℝ) (L : ℕ) :
    dqMixedEstimator S a lam α cw cq cbarw cbarq L =
      armMean (treatmentTasks S a)
        (fun j ↦ mixedTruncQ lam α (truncQ cw cbarw L j) (truncQ cq cbarq L j)) -
      armMean (controlTasks S a)
        (fun j ↦ mixedTruncQ lam α (truncQ cw cbarw L j) (truncQ cq cbarq L j)) := by rfl

end Papers.arxiv_2605_29641
