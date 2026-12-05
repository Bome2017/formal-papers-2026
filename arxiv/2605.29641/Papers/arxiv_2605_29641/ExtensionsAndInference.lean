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

public import PaperLib.Probability.Queueing.LittlesLaw
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2605_29641.EstimatorDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Extensions, Heavy-Tailed Service, Implementation Consistency, Inference, and Doubly Robust DQ

Formalization of operational extensions, heavy-tailed service laws, empirical rate estimation,
asymptotic standard errors and confidence intervals, and doubly robust Differences-in-`Q`
estimators (`arXiv:2605.29641v2`).

## Main definitions and results

* **Group estimator & heterogeneous service**: `balancedPartitions`, `groupEstimator`,
  `groupAsymptoticMean`, `queueUpdate_eq_on_compl_of_mem`,
  `sampleVariance_groupAsymptoticMean_pos`, `variance_groupEstimator_ge_partitionVariance_pos`.
* **Communication delay**: `dispatcherDelay`, `delayResponseCost`, `delayQueueCost`,
  `dispatcherDelay_mono_sampleSize`, `gteResponse_delay_eq_gteQueue_delay`.
* **Heavy-tailed Pareto service**: `heavyTailServiceMeasure`, `cdf_heavyTailServiceMeasure_of_gt`,
  `integral_id_heavyTailServiceMeasure`, `variance_id_heavyTailServiceMeasure`,
  `not_integrable_pow_four_heavyTailServiceMeasure`,
  `not_integrable_exp_mul_heavyTailServiceMeasure`.
* **Rate estimation & SLLN consistency**: `literalArrivalRateEst`, `repairedArrivalRateEst`,
  `serviceRateEst`, `plugInResponseCost`, `errata_eq27_literalArrivalRateEst_inconsistent`,
  `tendsto_serviceRateEst`, `tendsto_serviceRateEst_ae_of_iid`.
* **Standard errors & CIs**: `seResponse`, `seQueue`, `seMixed`, `seTwoSample`, `ciLower`,
  `ciUpper`, `seResponse_eq_seTwoSample_balanced`,
  `seMixed_optimalSampleDQMixWeight_le_seResponse`, `seMixed_optimalSampleDQMixWeight_le_seQueue`,
  `gaussian_ci_coverage`.
* **Doubly robust DQ**: `empiricalPropensity`, `lag5QueueRegression`, `literalDoublyRobustQ`,
  `doublyRobustQ`, `doublyRobustDQEstimator`, `errata_eq35_literalIndicator_not_doublyRobust`,
  `doublyRobustQ_expectation_eq_iff`, `doublyRobustQ_unbiased_of_propensity_or_regression`,
  `integral_doublyRobustQ_diff_eq_of_propensity_or_regression`.

## Source correspondence

* `paper.tex` §5.2 (`\label{heter;res}`, `\label{group estimator}`),
  §5.5 (`\label{app:delay}`), §5.6.2 (`\label{sec:numerical:heavy-tailed}`),
  Appendix C.2 (`\label{subsec:DQ-implement}`, `\label{def;cw;hat}`), Appendix C.3
  (`\label{def;Q;se}`), and Appendix D.2 (`\label{Doubly Robust Differences-in-Q Estimator}`,
  `\label{def;dr;q}`, `\label{def;dr;q;data}`, `\label{regression;model}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

* Appendix C.2 (`\label{subsec:DQ-implement}`, `arXiv:2605.29641v2`, `paper.tex:669`): writes
  `\hat{\lambda} = (n_C + n_T) / T` as consistent for per-server `\lambda`, whereas total arrivals
  scale as `N \lambda T` (matching `T N \hat\lambda` in Appendix C.3, `\label{def;Q;se}`). For
  `N ≥ 2` and `\lambda > 0`, `(n_C + n_T) / T → N \lambda ≠ \lambda`; the consistent per-server
  estimator is `(n_C + n_T) / (N T)` (`errata_eq27_literalArrivalRateEst_inconsistent`).
* Appendix D.2 (`\label{def;dr;q}`, `\label{def;dr;q;data}`, `arXiv:2605.29641v2`,
  `paper.tex:753, 758`): writes the indicator `1_{\{p = a\}}` comparing probability `p ∈ (0, 1)`
  to `a ∈ {0, 1}`, which vanishes identically and fails double robustness
  (`errata_eq35_literalIndicator_not_doublyRobust`). Using the realized-action indicator
  `1_{\{A_j = a\}}` restores exact double robustness
  (`doublyRobustQ_unbiased_of_propensity_or_regression`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2605_29641

/-! ### 1. Heterogeneous Service Rates and the Group Estimator -/

/-- Balanced server-group partitions: `m`-element control groups `G ⊆ Fin (2 * m)` with treatment
group `Gᶜ`. -/
def balancedPartitions (m : ℕ) : Finset (Finset (Fin (2 * m))) :=
  Finset.univ.filter fun G ↦ G.card = m
/-- Definitional equation for `balancedPartitions`. -/
theorem balancedPartitions_def (m : ℕ) :
    balancedPartitions m = Finset.univ.filter fun G : Finset (Fin (2 * m)) ↦ G.card = m := by rfl
/-- Membership characterization for `balancedPartitions`. -/
@[simp, grind =] theorem mem_balancedPartitions_iff {m : ℕ} {G : Finset (Fin (2 * m))} :
    G ∈ balancedPartitions m ↔ G.card = m := by
  rw [balancedPartitions_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ G, h⟩⟩

/-- For every `m`, `balancedPartitions m` is nonempty. -/
theorem balancedPartitions_nonempty (m : ℕ) : (balancedPartitions m).Nonempty :=
  ⟨(Finset.univ : Finset (Fin m)).map ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩,
    mem_balancedPartitions_iff.mpr (by simp)⟩

/-- Group estimator comparing average treatment-group and control-group response costs under a
fixed disjoint server partition. -/
def groupEstimator {ι : Type*} (S : Finset ι) (a : ι → Bool) (cw : ι → ℝ) : ℝ :=
  naiveEstimator S a cw
/-- Evaluation formula for `groupEstimator`. -/
@[simp, grind =] theorem groupEstimator_apply {ι : Type*} (S : Finset ι) (a : ι → Bool)
    (cw : ι → ℝ) : groupEstimator S a cw = naiveEstimator S a cw := by rfl

/-- Zero cross-group interference from control to treatment: routing to `ι ∈ G` leaves `q |_{Gᶜ}`
unchanged. -/
theorem queueUpdate_eq_on_compl_of_mem {N : ℕ} {G : Finset (Fin N)} (q : Fin N → ℕ)
    {ι : Fin N} (hι : ι ∈ G) {k : Fin N} (hk : k ∈ Gᶜ) :
    (q + (Pi.single ι 1 : Fin N → ℕ)) k = q k := by
  have hne : k ≠ ι := fun h ↦ (Finset.mem_compl.mp hk) (h ▸ hι)
  rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]

/-- Zero cross-group interference from treatment to control: routing to `ι ∈ Gᶜ` leaves `q |_G`
unchanged. -/
theorem queueUpdate_eq_on_group_of_mem_compl {N : ℕ} {G : Finset (Fin N)} (q : Fin N → ℕ)
    {ι : Fin N} (hι : ι ∈ Gᶜ) {k : Fin N} (hk : k ∈ G) :
    (q + (Pi.single ι 1 : Fin N → ℕ)) k = q k := by
  have hne : k ≠ ι := fun h ↦ (Finset.mem_compl.mp hι) (h ▸ hk)
  rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]

/-- Conditional asymptotic mean of the group estimator on balanced partition `(G, Gᶜ)` for
server-level cost profile `ψ : Fin (2 * m) → ℝ`. -/
def groupAsymptoticMean (m : ℕ) (ψ : Fin (2 * m) → ℝ) (G : Finset (Fin (2 * m))) : ℝ :=
  (1 / (m : ℝ)) * (∑ i ∈ Gᶜ, ψ i) - (1 / (m : ℝ)) * (∑ i ∈ G, ψ i)
/-- Definitional equation for `groupAsymptoticMean`. -/
theorem groupAsymptoticMean_def (m : ℕ) (ψ : Fin (2 * m) → ℝ) (G : Finset (Fin (2 * m))) :
    groupAsymptoticMean m ψ G =
      (1 / (m : ℝ)) * (∑ i ∈ Gᶜ, ψ i) - (1 / (m : ℝ)) * (∑ i ∈ G, ψ i) := by rfl

private theorem groupAsymptoticMean_eq_total_sub (m : ℕ) (ψ : Fin (2 * m) → ℝ)
    (G : Finset (Fin (2 * m))) : groupAsymptoticMean m ψ G =
      (1 / (m : ℝ)) * (∑ i : Fin (2 * m), ψ i) - (2 / (m : ℝ)) * (∑ i ∈ G, ψ i) := by
  rw [groupAsymptoticMean_def, ← Finset.sum_compl_add_sum G ψ]; ring

/-- Whenever server cost contributions `ψ` are heterogeneous (`∃ i j, ψ i ≠ ψ j`) and `0 < m`,
`groupAsymptoticMean m ψ` has strictly positive variance over `balancedPartitions m`. -/
theorem sampleVariance_groupAsymptoticMean_pos {m : ℕ} (hm : 0 < m) {ψ : Fin (2 * m) → ℝ}
    (hhet : ∃ i j : Fin (2 * m), ψ i ≠ ψ j) :
    0 < sampleVariance (fun G : balancedPartitions m ↦ groupAsymptoticMean m ψ G.1) := by
  rcases hhet with ⟨i, j, hij⟩
  have hne : i ≠ j := fun h ↦ hij (h ▸ rfl)
  let S : Finset (Fin (2 * m)) := (Finset.univ.erase i).erase j
  have hScard : m - 1 ≤ S.card := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    have : S.card = 2 * m - 2 := by
      simp [S, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]; omega
    omega
  rcases Finset.exists_subset_card_eq hScard with ⟨R, hRS, hRcard⟩
  have hiR : i ∉ R := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hRS hi)).2).1 rfl
  have hjR : j ∉ R := fun hj ↦ (Finset.mem_erase.mp (hRS hj)).1 rfl
  have hG₁ : insert i R ∈ balancedPartitions m := by
    rw [mem_balancedPartitions_iff, Finset.card_insert_of_notMem hiR, hRcard]; omega
  have hG₂ : insert j R ∈ balancedPartitions m := by
    rw [mem_balancedPartitions_iff, Finset.card_insert_of_notMem hjR, hRcard]; omega
  rw [sampleVariance_pos_iff]
  refine ⟨⟨insert i R, hG₁⟩, ⟨insert j R, hG₂⟩, fun heq ↦ hij ?_⟩
  have hdiff : groupAsymptoticMean m ψ (insert i R) - groupAsymptoticMean m ψ (insert j R) = 0 :=
    sub_eq_zero.mpr heq
  rw [groupAsymptoticMean_eq_total_sub, groupAsymptoticMean_eq_total_sub,
    Finset.sum_insert hiR, Finset.sum_insert hjR] at hdiff
  have hmul : (2 / (m : ℝ)) * (ψ j - ψ i) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h2m | hsub
  · exact absurd h2m (div_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  · linarith

/-- Specialization to heterogeneous service rates `μ`: under stable random routing (`lam < μ i`),
expected server response times `(μ i - lam)⁻¹` are positive with strictly positive partition
variance. -/
theorem sampleVariance_groupAsymptoticMean_heterogeneousRates_pos {m : ℕ} (hm : 0 < m)
    {lam : ℝ} {μ : Fin (2 * m) → ℝ} (hstab : ∀ i, lam < μ i)
    (hhet : ∃ i j : Fin (2 * m), μ i ≠ μ j) :
    (∀ i, 0 < (μ i - lam)⁻¹) ∧ 0 < sampleVariance
      (fun G : balancedPartitions m ↦ groupAsymptoticMean m (fun i ↦ (μ i - lam)⁻¹) G.1) := by
  refine ⟨fun i ↦ inv_pos.mpr (sub_pos.mpr (hstab i)),
    sampleVariance_groupAsymptoticMean_pos hm ?_⟩
  rcases hhet with ⟨i, j, hij⟩
  exact ⟨i, j, fun heq ↦ hij (by have := inv_injective heq; linarith)⟩

private theorem integral_condVar_nonneg {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 P) : 0 ≤ P[Var[X; P | m]] := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hint : Integrable ((X - P[X | m]) ^ 2) P :=
    (hX.sub (MemLp.condExp (by norm_num) hX)).integrable_sq
  have hset := ProbabilityTheory.setIntegral_condVar (m := m) (m₀ := m₀) (μ := P)
    (X := X) hint MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hset
  rw [hset]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Non-vanishing variance of the group estimator across all simulation horizons**: by the law
of total variance, if the initial balanced partition `G` is uniform on `balancedPartitions m`, any
square-integrable estimator `Est` with conditional mean `groupAsymptoticMean m ψ (G ω).1` given
`mG` has variance bounded below by the strictly positive partition variance. -/
theorem variance_groupEstimator_ge_partitionVariance_pos {Ω : Type*} {mG : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hmG : mG ≤ m₀)
    {m : ℕ} (hm : 0 < m) {ψ : Fin (2 * m) → ℝ} (hhet : ∃ i j : Fin (2 * m), ψ i ≠ ψ j)
    [MeasurableSpace (balancedPartitions m)] [DiscreteMeasurableSpace (balancedPartitions m)]
    {G : Ω → balancedPartitions m}
    (hGLaw : HasLaw G (uniformOn (Set.univ : Set (balancedPartitions m))) P)
    {Est : Ω → ℝ} (hEst : MemLp Est 2 P)
    (hCond : P[Est | mG] =ᵐ[P] fun ω ↦ groupAsymptoticMean m ψ (G ω).1) :
    0 < sampleVariance (fun g : balancedPartitions m ↦ groupAsymptoticMean m ψ g.1) ∧
      sampleVariance (fun g : balancedPartitions m ↦ groupAsymptoticMean m ψ g.1) ≤
        Var[Est; P] := by
  let f : balancedPartitions m → ℝ := fun g ↦ groupAsymptoticMean m ψ g.1
  refine ⟨sampleVariance_groupAsymptoticMean_pos hm hhet, ?_⟩
  have hltv := ProbabilityTheory.integral_condVar_add_variance_condExp
    (m := mG) (m₀ := m₀) (μ := P) (X := Est) hmG hEst
  have hnonneg : 0 ≤ P[Var[Est; P | mG]] := integral_condVar_nonneg hmG hEst
  have hvar_eq : Var[P[Est | mG]; P] = sampleVariance f := by
    rw [variance_congr hCond]
    have hcomp : (fun ω ↦ groupAsymptoticMean m ψ (G ω).1) = f ∘ G := rfl
    rw [hcomp, ← variance_map Measurable.of_discrete.aemeasurable hGLaw.aemeasurable,
      hGLaw.map_eq, variance_uniformOn_univ_eq_sampleVariance]
  linarith

/-! ### 2. Communication Delay Cost Adjustment -/

/-- Maximum communication delay `max_{1 ≤ k ≤ d} q_k` waiting for `d` sampled servers. -/
def dispatcherDelay {d : ℕ} [NeZero d] (delays : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty delays
/-- Definitional equation for `dispatcherDelay`. -/
theorem dispatcherDelay_def {d : ℕ} [NeZero d] (delays : Fin d → ℝ) :
    dispatcherDelay delays = Finset.univ.sup' Finset.univ_nonempty delays := by rfl

/-- Monotonicity of dispatcher delay in sample size `d₁ ≤ d₂` via `Fin.castLE`. -/
theorem dispatcherDelay_mono_sampleSize {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ ≤ d₂)
    (delays : Fin d₂ → ℝ) :
    dispatcherDelay (delays ∘ Fin.castLE h) ≤ dispatcherDelay delays := by
  rw [dispatcherDelay_def, dispatcherDelay_def, Finset.sup'_le_iff]
  exact fun k _ ↦ Finset.le_sup' delays (Finset.mem_univ (Fin.castLE h k))

/-- Delay-adjusted response-time cost `(t' - t) + ĉ_w`. -/
def delayResponseCost (waitDisp cHatW : ℝ) : ℝ := waitDisp + cHatW
/-- Evaluation formula for `delayResponseCost`. -/
@[simp, grind =] theorem delayResponseCost_apply (waitDisp cHatW : ℝ) :
    delayResponseCost waitDisp cHatW = waitDisp + cHatW := by rfl

/-- Delay-adjusted per-server queue-length cost `n / N + ĉ_q`. -/
def delayQueueCost (N nDisp : ℕ) (cHatQ : ℝ) : ℝ := (nDisp : ℝ) / (N : ℝ) + cHatQ
/-- Evaluation formula for `delayQueueCost`. -/
@[simp, grind =] theorem delayQueueCost_apply (N nDisp : ℕ) (cHatQ : ℝ) :
    delayQueueCost N nDisp cHatQ = (nDisp : ℝ) / (N : ℝ) + cHatQ := by rfl

/-- Combined-system Little's Law preservation under communication delay (`0 < N`). -/
theorem delayCost_littlesLaw_preservation {N : ℕ} (hN : 0 < N) {lam eWaitDisp eNDisp Cw Cq : ℝ}
    (hDisp : eNDisp = ((N : ℝ) * lam) * eWaitDisp) (hServ : Cq = lam * Cw) :
    eNDisp / (N : ℝ) + Cq = lam * delayResponseCost eWaitDisp Cw := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [delayResponseCost_apply, hDisp, hServ]; field_simp [hN0]

/-- Equality of delay-adjusted response-time and queue-length GTEs under dispatcher and server
Little's Law (`0 < N`, `λ ≠ 0`). -/
theorem gteResponse_delay_eq_gteQueue_delay {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : lam ≠ 0)
    {eWait₀ eWait₁ eNDisp₀ eNDisp₁ C₀w C₁w C₀q C₁q : ℝ}
    (hDisp₀ : eNDisp₀ = ((N : ℝ) * lam) * eWait₀) (hDisp₁ : eNDisp₁ = ((N : ℝ) * lam) * eWait₁)
    (hServ₀ : C₀q = lam * C₀w) (hServ₁ : C₁q = lam * C₁w) :
    gteResponse (delayResponseCost eWait₀ C₀w) (delayResponseCost eWait₁ C₁w) =
      gteQueue lam (eNDisp₀ / (N : ℝ) + C₀q) (eNDisp₁ / (N : ℝ) + C₁q) :=
  gteResponse_eq_gteQueue_of_littlesLaw hlam
    (delayCost_littlesLaw_preservation hN hDisp₀ hServ₀)
    (delayCost_littlesLaw_preservation hN hDisp₁ hServ₁)

/-! ### 3. Heavy-Tailed Scaled Pareto Service Distribution -/

/-- Scaled Pareto service-time law with threshold `3 / 4` and tail exponent `4`. -/
def heavyTailServiceMeasure : Measure ℝ := ProbabilityTheory.paretoMeasure (3 / 4) 4
/-- Definitional equation for `heavyTailServiceMeasure`. -/
theorem heavyTailServiceMeasure_def :
    heavyTailServiceMeasure = ProbabilityTheory.paretoMeasure (3 / 4) 4 := by rfl

/-- The heavy-tailed scaled Pareto service distribution is a probability measure. -/
theorem isProbabilityMeasure_heavyTailServiceMeasure :
    IsProbabilityMeasure heavyTailServiceMeasure := by
  rw [heavyTailServiceMeasure_def]
  exact isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)

/-- Exact CDF `F(x) = 1 - (3 / (4 * x)) ^ 4` above the support threshold `3 / 4`. -/
theorem cdf_heavyTailServiceMeasure_of_gt {x : ℝ} (hx : 3 / 4 < x) :
    cdf heavyTailServiceMeasure x = 1 - (3 / (4 * x)) ^ 4 := by
  rw [heavyTailServiceMeasure_def,
    TauCeti.Probability.cdf_paretoMeasure_eq (by norm_num) (by norm_num) x,
    ite_eq_right (not_lt.mpr hx.le), div_div]
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast]

/-- Unit mean service time under `heavyTailServiceMeasure`. -/
theorem integral_id_heavyTailServiceMeasure : ∫ x : ℝ, x ∂heavyTailServiceMeasure = 1 := by
  rw [heavyTailServiceMeasure_def,
    TauCeti.Probability.integral_id_paretoMeasure (by norm_num) (by norm_num)]; norm_num

/-- Exact finite variance `1 / 8` of `heavyTailServiceMeasure`. -/
theorem variance_id_heavyTailServiceMeasure : Var[id; heavyTailServiceMeasure] = 1 / 8 := by
  rw [heavyTailServiceMeasure_def,
    TauCeti.Probability.variance_id_paretoMeasure (by norm_num) (by norm_num)]; norm_num

/-- Heavy-tailed fourth-moment divergence: `x ↦ x ^ 4` is not integrable under
`heavyTailServiceMeasure`. -/
theorem not_integrable_pow_four_heavyTailServiceMeasure :
    ¬ Integrable (fun x : ℝ ↦ x ^ 4) heavyTailServiceMeasure := by
  rw [heavyTailServiceMeasure_def]
  have h := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff
    (t := 3 / 4) (r := 4) (by norm_num) (by norm_num) 4).not.mpr (lt_irrefl 4)
  have heq : (fun x : ℝ ↦ x ^ (4 : ℝ)) = fun x : ℝ ↦ x ^ (4 : ℕ) := by
    ext x
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
  rwa [heq] at h

/-- Heavy-tailed exponential-moment divergence: for every `0 < u`, `x ↦ exp (u * x)` is not
integrable under `heavyTailServiceMeasure`. -/
theorem not_integrable_exp_mul_heavyTailServiceMeasure {u : ℝ} (hu : 0 < u) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (u * x)) heavyTailServiceMeasure := by
  rw [heavyTailServiceMeasure_def]
  exact (TauCeti.Probability.integrable_exp_mul_id_paretoMeasure_iff
    (t := 3 / 4) (r := 4) (by norm_num) (by norm_num) u).not.mpr (not_le.mpr hu)

/-! ### 4. Rate Estimation, SLLN Consistency, and Arrival-Rate Normalization -/

/-- Empirical total arrival-rate ratio `(n_C + n_T) / T`. -/
def literalArrivalRateEst (nC nT : ℕ) (T : ℝ) : ℝ := ((nC + nT : ℕ) : ℝ) / T
/-- Definitional equation for `literalArrivalRateEst`. -/
theorem literalArrivalRateEst_def (nC nT : ℕ) (T : ℝ) :
    literalArrivalRateEst nC nT T = ((nC + nT : ℕ) : ℝ) / T := by rfl

/-- Per-server arrival-rate estimator `(n_C + n_T) / (N * T)` normalized by `N`. -/
def repairedArrivalRateEst (N nC nT : ℕ) (T : ℝ) : ℝ := ((nC + nT : ℕ) : ℝ) / ((N : ℝ) * T)
/-- Definitional equation for `repairedArrivalRateEst`. -/
theorem repairedArrivalRateEst_def (N nC nT : ℕ) (T : ℝ) :
    repairedArrivalRateEst N nC nT T = ((nC + nT : ℕ) : ℝ) / ((N : ℝ) * T) := by rfl

/-- For any `N`-server arrival stream with `arrivalCount t T / T → N * λ` (`0 < N`) and any binary
assignment sequence `a`, `literalArrivalRateEst → N * λ` while `repairedArrivalRateEst → λ`. -/
theorem tendsto_literalArrivalRateEst_and_repairedArrivalRateEst {N : ℕ} (hN : 0 < N) {lam : ℝ}
    {t : ℕ → ℝ}
    (hRate : Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds ((N : ℝ) * lam)))
    (a : ℕ → Bool) :
    Tendsto (fun T ↦ literalArrivalRateEst
      (controlTasks (Finset.range (arrivalCount t T)) a).card
      (treatmentTasks (Finset.range (arrivalCount t T)) a).card T) atTop (nhds ((N : ℝ) * lam)) ∧
    Tendsto (fun T ↦ repairedArrivalRateEst N
      (controlTasks (Finset.range (arrivalCount t T)) a).card
      (treatmentTasks (Finset.range (arrivalCount t T)) a).card T) atTop (nhds lam) := by
  have hcard : ∀ T, (controlTasks (Finset.range (arrivalCount t T)) a).card +
      (treatmentTasks (Finset.range (arrivalCount t T)) a).card = arrivalCount t T := fun T ↦ by
    rw [card_controlTasks_add_card_treatmentTasks, Finset.card_range]
  have hdiv := hRate.div_const (N : ℝ)
  rw [mul_div_cancel_left₀ lam (Nat.cast_ne_zero.mpr hN.ne')] at hdiv
  refine ⟨hRate.congr fun T ↦ by rw [literalArrivalRateEst_def, hcard T],
    hdiv.congr fun T ↦ by rw [repairedArrivalRateEst_def, hcard T, div_div, mul_comm]⟩

private theorem tendsto_arrivalCount_regularStream {r : ℝ} (hr : 0 < r) :
    let t : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) / r
    Monotone t ∧ (∀ j, 0 ≤ t j) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds r) := by
  intro t
  have ht_mono : Monotone t := fun i j hij ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hr.le
  have ht_top : Tendsto t atTop atTop := Filter.Tendsto.atTop_div_const hr
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine ⟨ht_mono, fun j ↦ div_nonneg (Nat.cast_nonneg _) hr.le, ht_top, ?_⟩
  have hlow : Tendsto (fun T : ℝ ↦ r - 1 / T) atTop (nhds r) := by
    have h := (tendsto_const_nhds (x := r)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hle : T ≤ t (arrivalCount t T) := (arrivalCount_le_iff ht_mono ht_top).mp le_rfl
    have h1 := (le_div_iff₀ hr).mp hle
    push_cast at h1
    rw [show r - 1 / T = (r * T - 1) / T by field_simp [hT.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [div_le_iff₀ hT]
    rcases Nat.eq_zero_or_pos (arrivalCount t T) with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · have hlt : (arrivalCount t T : ℝ) / r < T := by
        simpa only [t, Nat.sub_add_cancel hpos] using
          (lt_arrivalCount_iff ht_mono ht_top).mp (Nat.sub_lt hpos Nat.one_pos)
      exact ((div_lt_iff₀ hr).mp hlt).le.trans_eq (mul_comm T r)

/-- Compiling counterexample for the unnormalized arrival-rate estimator on any `N ≥ 2`-server
system with `λ > 0`: along a regular total-rate-`N λ` arrival stream and arbitrary binary action
sequence `a`, `literalArrivalRateEst → N λ ≠ λ`, whereas `repairedArrivalRateEst → λ`. -/
theorem errata_eq27_literalArrivalRateEst_inconsistent {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (a : ℕ → Bool) :
    ∃ t : ℕ → ℝ, Monotone t ∧ (∀ j, 0 ≤ t j) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds ((N : ℝ) * lam)) ∧
      Tendsto (fun T ↦ literalArrivalRateEst
        (controlTasks (Finset.range (arrivalCount t T)) a).card
        (treatmentTasks (Finset.range (arrivalCount t T)) a).card T)
        atTop (nhds ((N : ℝ) * lam)) ∧
      ¬ Tendsto (fun T ↦ literalArrivalRateEst
        (controlTasks (Finset.range (arrivalCount t T)) a).card
        (treatmentTasks (Finset.range (arrivalCount t T)) a).card T) atTop (nhds lam) ∧
      Tendsto (fun T ↦ repairedArrivalRateEst N
        (controlTasks (Finset.range (arrivalCount t T)) a).card
        (treatmentTasks (Finset.range (arrivalCount t T)) a).card T) atTop (nhds lam) := by
  have hNpos : 0 < N := by omega
  obtain ⟨ht_mono, ht_nonneg, ht_top, hRate⟩ :=
    tendsto_arrivalCount_regularStream (mul_pos (Nat.cast_pos.mpr hNpos) hlam)
  obtain ⟨hlit, hrep⟩ := tendsto_literalArrivalRateEst_and_repairedArrivalRateEst hNpos hRate a
  refine ⟨fun j ↦ ((j + 1 : ℕ) : ℝ) / ((N : ℝ) * lam), ht_mono, ht_nonneg, ht_top, hRate,
    hlit, fun hbad ↦ ?_, hrep⟩
  have heq : (N : ℝ) * lam = lam := tendsto_nhds_unique hlit hbad
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- Empirical service-rate estimator `(∑_{j ∈ A_i} (min_k l_k + 1)) / (∑_{j ∈ A_i} w_j)`. -/
def serviceRateEst {ι : Type*} (Ai : Finset ι) (minQueuePlusOne : ι → ℕ) (w : ι → ℝ) : ℝ :=
  (∑ j ∈ Ai, (minQueuePlusOne j : ℝ)) / (∑ j ∈ Ai, w j)
/-- Definitional equation for `serviceRateEst`. -/
theorem serviceRateEst_def {ι : Type*} (Ai : Finset ι) (minQueuePlusOne : ι → ℕ) (w : ι → ℝ) :
    serviceRateEst Ai minQueuePlusOne w =
      (∑ j ∈ Ai, (minQueuePlusOne j : ℝ)) / (∑ j ∈ Ai, w j) := by rfl

/-- Plug-in response-time cost `μ̂_i⁻¹ * (min_{1 ≤ k ≤ d} l_k + 1)`. -/
def plugInResponseCost {N d : ℕ} [NeZero d] (muHat : Fin N → ℝ) (l : Fin d → ℕ) (i : Fin N) : ℝ :=
  (muHat i)⁻¹ * (((Finset.univ.inf' Finset.univ_nonempty l : ℕ) : ℝ) + 1)
/-- Definitional equation for `plugInResponseCost`. -/
theorem plugInResponseCost_def {N d : ℕ} [NeZero d] (muHat : Fin N → ℝ) (l : Fin d → ℕ)
    (i : Fin N) : plugInResponseCost muHat l i =
      (muHat i)⁻¹ * (((Finset.univ.inf' Finset.univ_nonempty l : ℕ) : ℝ) + 1) := by rfl

/-- Deterministic pathwise consistency of `serviceRateEst`: whenever `1 ≤ M m`,
`W m = μ_i⁻¹ * M m + ε m` (`0 < μ_i`), and `(∑_{m < K} ε m) / K → 0`,
`serviceRateEst (range K) M W → μ_i`. -/
theorem tendsto_serviceRateEst {μi : ℝ} (hμi : 0 < μi) {M : ℕ → ℕ} (hM : ∀ m, 1 ≤ M m)
    {W ε : ℕ → ℝ} (hW : ∀ m, W m = μi⁻¹ * (M m : ℝ) + ε m)
    (hε : Tendsto (fun K : ℕ ↦ (∑ m ∈ Finset.range K, ε m) / (K : ℝ)) atTop (nhds 0)) :
    Tendsto (fun K : ℕ ↦ serviceRateEst (Finset.range K) M W) atTop (nhds μi) := by
  have hSM_ge : ∀ K : ℕ, (K : ℝ) ≤ ∑ m ∈ Finset.range K, (M m : ℝ) := fun K ↦ by
    rw [show (K : ℝ) = ∑ _m ∈ Finset.range K, (1 : ℝ) by simp]
    exact Finset.sum_le_sum fun m _ ↦ by exact_mod_cast hM m
  have hnoise : Tendsto (fun K : ℕ ↦
      (∑ m ∈ Finset.range K, ε m) / (∑ m ∈ Finset.range K, (M m : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hε.norm)
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSMpos : (0 : ℝ) < ∑ m ∈ Finset.range K, (M m : ℝ) := lt_of_lt_of_le hKpos (hSM_ge K)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hSMpos, abs_of_pos hKpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hKpos (hSM_ge K)
  have hrecip : Tendsto (fun K : ℕ ↦
      (∑ m ∈ Finset.range K, W m) / (∑ m ∈ Finset.range K, (M m : ℝ))) atTop (nhds μi⁻¹) := by
    have hadd := (tendsto_const_nhds (x := μi⁻¹)).add hnoise
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hSM0 : (∑ m ∈ Finset.range K, (M m : ℝ)) ≠ 0 :=
      (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (hSM_ge K)).ne'
    simp_rw [hW, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_cancel_right₀ _ hSM0]
  have hinv := hrecip.inv₀ (inv_ne_zero hμi.ne')
  rw [inv_inv] at hinv
  exact hinv.congr fun K ↦ by rw [serviceRateEst_def, inv_div]

/-- Almost-sure strong consistency of `serviceRateEst` via the Strong Law of Large Numbers:
for i.i.d. zero-mean integrable noise `ε` and `1 ≤ M m ω`, `serviceRateEst → μ_i` a.s. -/
theorem tendsto_serviceRateEst_ae_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μi : ℝ} (hμi : 0 < μi) {M : ℕ → Ω → ℕ} (hM : ∀ m ω, 1 ≤ M m ω)
    {W ε : ℕ → Ω → ℝ} (hW : ∀ m ω, W m ω = μi⁻¹ * (M m ω : ℝ) + ε m ω)
    (hint : Integrable (ε 0) P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on ε)) (hident : ∀ m, IdentDistrib (ε m) (ε 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦ serviceRateEst (Finset.range K) (fun m ↦ M m ω) (fun m ↦ W m ω))
      atTop (nhds μi) := by
  have hslln := ProbabilityTheory.strong_law_ae_real ε hint hindep hident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  exact tendsto_serviceRateEst hμi (fun m ↦ hM m ω) (fun m ↦ hW m ω) hω

/-! ### 5. Standard Errors and Asymptotic Confidence Intervals -/

/-- Simplified standard error `2 * √(Var(Q̂_w) / (T * N * λ̂))` for response-time DQ. -/
def seResponse (varQw T : ℝ) (N : ℕ) (lamHat : ℝ) : ℝ :=
  2 * Real.sqrt (varQw / (T * (N : ℝ) * lamHat))
/-- Definitional equation for `seResponse`. -/
theorem seResponse_def (varQw T : ℝ) (N : ℕ) (lamHat : ℝ) :
    seResponse varQw T N lamHat = 2 * Real.sqrt (varQw / (T * (N : ℝ) * lamHat)) := by rfl

/-- Simplified standard error `(2 / λ̂) * √(Var(Q̂_q) / (T * N * λ̂))` for queue-length DQ. -/
def seQueue (varQq T : ℝ) (N : ℕ) (lamHat : ℝ) : ℝ :=
  (2 / lamHat) * Real.sqrt (varQq / (T * (N : ℝ) * lamHat))
/-- Definitional equation for `seQueue`. -/
theorem seQueue_def (varQq T : ℝ) (N : ℕ) (lamHat : ℝ) :
    seQueue varQq T N lamHat = (2 / lamHat) * Real.sqrt (varQq / (T * (N : ℝ) * lamHat)) := by rfl

/-- Simplified standard error `2 * √(Var(Q̂_mix) / (T * N * λ̂))` for mixed DQ. -/
def seMixed (varQmix T : ℝ) (N : ℕ) (lamHat : ℝ) : ℝ :=
  2 * Real.sqrt (varQmix / (T * (N : ℝ) * lamHat))
/-- Definitional equation for `seMixed`. -/
theorem seMixed_def (varQmix T : ℝ) (N : ℕ) (lamHat : ℝ) :
    seMixed varQmix T N lamHat = 2 * Real.sqrt (varQmix / (T * (N : ℝ) * lamHat)) := by rfl

/-- Two-sample standard error `√(Var_0 / n_C + Var_1 / n_T)` for naive and group estimators. -/
def seTwoSample (var0 var1 : ℝ) (nC nT : ℕ) : ℝ := Real.sqrt (var0 / (nC : ℝ) + var1 / (nT : ℝ))
/-- Definitional equation for `seTwoSample`. -/
theorem seTwoSample_def (var0 var1 : ℝ) (nC nT : ℕ) :
    seTwoSample var0 var1 nC nT = Real.sqrt (var0 / (nC : ℝ) + var1 / (nT : ℝ)) := by rfl

/-- Balanced-design reconciliation: `seResponse = seTwoSample` when `T * N * λ̂ = 2 * M`. -/
theorem seResponse_eq_seTwoSample_balanced {σ2 T lamHat : ℝ} {N M : ℕ}
    (hTN : T * (N : ℝ) * lamHat = 2 * (M : ℝ)) :
    seResponse σ2 T N lamHat = seTwoSample σ2 σ2 M M := by
  rw [seResponse_def, seTwoSample_def, hTN]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    2 * Real.sqrt (σ2 / (2 * (M : ℝ)))
        = Real.sqrt 4 * Real.sqrt (σ2 / (2 * (M : ℝ))) := by rw [h4]
    _ = Real.sqrt (4 * (σ2 / (2 * (M : ℝ)))) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (σ2 / (M : ℝ) + σ2 / (M : ℝ)) := by
      congr 1; by_cases hM : (M : ℝ) = 0
      · simp [hM]
      · field_simp [hM]; ring

/-- Mixed-estimator SE dominance over response-time DQ under `optimalSampleDQMixWeight`. -/
theorem seMixed_optimalSampleDQMixWeight_le_seResponse {κ : Type*} [Fintype κ]
    {T lamHat : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (hlam : 0 < lamHat) (qw qq : κ → ℝ) :
    let αHat := optimalSampleDQMixWeight lamHat qw qq
    let qmix := fun j ↦ mixedTruncQ lamHat αHat (qw j) (qq j)
    seMixed (sampleVariance qmix) T N lamHat ≤ seResponse (sampleVariance qw) T N lamHat := by
  intro αHat qmix; rw [seMixed_def, seResponse_def]
  have hden : 0 < T * (N : ℝ) * lamHat := by positivity
  have hvar : sampleVariance qmix ≤ sampleVariance qw := by
    simpa only [qmix, αHat, mixedTruncQ_apply, optimalSampleDQMixWeight_def, affineMix_one_left]
      using sampleVariance_affineMix_optimalScaledSampleMixWeight_le hlam.ne' qw qq 1
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hden.le)) (by norm_num)

/-- Mixed-estimator SE dominance over queue-length DQ under `optimalSampleDQMixWeight`. -/
theorem seMixed_optimalSampleDQMixWeight_le_seQueue {κ : Type*} [Fintype κ]
    {T lamHat : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (hlam : 0 < lamHat) (qw qq : κ → ℝ) :
    let αHat := optimalSampleDQMixWeight lamHat qw qq
    let qmix := fun j ↦ mixedTruncQ lamHat αHat (qw j) (qq j)
    seMixed (sampleVariance qmix) T N lamHat ≤ seQueue (sampleVariance qq) T N lamHat := by
  intro αHat qmix; rw [seMixed_def, seQueue_def]
  have hden : 0 < T * (N : ℝ) * lamHat := by positivity
  have hvar : sampleVariance qmix ≤ sampleVariance qq / lamHat ^ 2 := by
    have hright : sampleVariance (fun j ↦ qq j / lamHat) = sampleVariance qq / lamHat ^ 2 := by
      have heq : (fun j ↦ qq j / lamHat) = fun j ↦ lamHat⁻¹ * qq j := by ext j; ring
      rw [heq, sampleVariance_const_mul, inv_pow, div_eq_mul_inv, mul_comm]
    simpa only [qmix, αHat, mixedTruncQ_apply, optimalSampleDQMixWeight_def, affineMix_zero_left,
      hright] using sampleVariance_affineMix_optimalScaledSampleMixWeight_le hlam.ne' qw qq 0
  have hscale : Real.sqrt ((sampleVariance qq / lamHat ^ 2) / (T * (N : ℝ) * lamHat)) =
      (1 / lamHat) * Real.sqrt (sampleVariance qq / (T * (N : ℝ) * lamHat)) := by
    rw [show (sampleVariance qq / lamHat ^ 2) / (T * (N : ℝ) * lamHat) =
        (1 / lamHat) ^ 2 * (sampleVariance qq / (T * (N : ℝ) * lamHat)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (one_div_nonneg.mpr hlam.le)]
  have hle := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hden.le)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hscale] at hle; exact hle.trans_eq (by ring)

/-- Lower endpoint `est - z * se` of a symmetric confidence interval. -/
def ciLower (est z se : ℝ) : ℝ := est - z * se
/-- Evaluation formula for `ciLower`. -/
@[simp, grind =] theorem ciLower_apply (est z se : ℝ) : ciLower est z se = est - z * se := by rfl

/-- Upper endpoint `est + z * se` of a symmetric confidence interval. -/
def ciUpper (est z se : ℝ) : ℝ := est + z * se
/-- Evaluation formula for `ciUpper`. -/
@[simp, grind =] theorem ciUpper_apply (est z se : ℝ) : ciUpper est z se = est + z * se := by rfl

/-- The width of `[ciLower, ciUpper]` equals `2 * z * se`. -/
theorem ciUpper_sub_ciLower (est z se : ℝ) :
    ciUpper est z se - ciLower est z se = 2 * z * se := by
  rw [ciUpper_apply, ciLower_apply]; ring

/-- Smaller standard error yields a narrower confidence interval for nonnegative quantile `z`. -/
theorem ciWidth_mono {est₁ est₂ z se₁ se₂ : ℝ} (hz : 0 ≤ z) (hse : se₁ ≤ se₂) :
    ciUpper est₁ z se₁ - ciLower est₁ z se₁ ≤ ciUpper est₂ z se₂ - ciLower est₂ z se₂ := by
  rw [ciUpper_sub_ciLower, ciUpper_sub_ciLower]
  exact mul_le_mul_of_nonneg_left hse (by linarith)

/-- Exact Gaussian pivot coverage: if `0 < se`, `(Est - θ) / se` has law `N(0, 1)`, and `z` is the
`1 - δ` two-sided standard normal critical value, then `[ciLower, ciUpper]` covers `θ` with exact
probability `1 - δ`. -/
theorem gaussian_ci_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Est : Ω → ℝ} {θ se z δ : ℝ} (hse : 0 < se)
    (hLaw : HasLaw (fun ω ↦ (Est ω - θ) / se) (gaussianReal 0 1) P)
    (hCrit : (gaussianReal 0 1) (Set.Icc (-z) z) = ENNReal.ofReal (1 - δ)) :
    P {ω | θ ∈ Set.Icc (ciLower (Est ω) z se) (ciUpper (Est ω) z se)} =
      ENNReal.ofReal (1 - δ) := by
  have hset : {ω | θ ∈ Set.Icc (ciLower (Est ω) z se) (ciUpper (Est ω) z se)} =
      {ω | (Est ω - θ) / se ∈ Set.Icc (-z) z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ciLower_apply, ciUpper_apply,
      le_div_iff₀ hse, div_le_iff₀ hse]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset]
  exact (hLaw.measure_eq (p := fun x ↦ x ∈ Set.Icc (-z) z) measurableSet_Icc).trans hCrit

/-! ### 6. Doubly Robust Differences-in-Q Estimator -/

/-- Empirical assignment propensity `n_C / (n_C + n_T)` for control and `n_T / (n_C + n_T)` for
treatment. -/
def empiricalPropensity (nC nT : ℕ) (a : Bool) : ℝ :=
  if a then (nT : ℝ) / ((nC + nT : ℕ) : ℝ) else (nC : ℝ) / ((nC + nT : ℕ) : ℝ)
/-- Definitional equation for `empiricalPropensity`. -/
theorem empiricalPropensity_def (nC nT : ℕ) (a : Bool) : empiricalPropensity nC nT a =
    if a then (nT : ℝ) / ((nC + nT : ℕ) : ℝ) else (nC : ℝ) / ((nC + nT : ℕ) : ℝ) := by rfl

/-- Empirical control propensity evaluates to `n_C / (n_C + n_T)`. -/
@[simp, grind =] theorem empiricalPropensity_false (nC nT : ℕ) :
    empiricalPropensity nC nT false = (nC : ℝ) / ((nC + nT : ℕ) : ℝ) := by
  rw [empiricalPropensity_def, ite_eq_right Bool.false_ne_true]

/-- Empirical treatment propensity evaluates to `n_T / (n_C + n_T)`. -/
@[simp, grind =] theorem empiricalPropensity_true (nC nT : ℕ) :
    empiricalPropensity nC nT true = (nT : ℝ) / ((nC + nT : ℕ) : ℝ) := by
  rw [empiricalPropensity_def, ite_eq_left rfl]

/-- Empirical control and treatment propensities sum to `1` whenever `0 < n_C + n_T`. -/
theorem empiricalPropensity_false_add_true {nC nT : ℕ} (h : 0 < nC + nT) :
    empiricalPropensity nC nT false + empiricalPropensity nC nT true = 1 := by
  rw [empiricalPropensity_false, empiricalPropensity_true, ← add_div, ← Nat.cast_add]
  exact div_self (Nat.cast_ne_zero.mpr h.ne')

/-- Five-lag linear regression approximator `β₀ + ∑_{u=0}^4 β_u * c_{q, j - u}` for `j ≥ 4`. -/
def lag5QueueRegression (β₀ : ℝ) (β : Fin 5 → ℝ) (cq : ℕ → ℝ) (j : ℕ) : ℝ :=
  β₀ + ∑ u : Fin 5, β u * cq (j - u.1)
/-- Definitional equation for `lag5QueueRegression`. -/
theorem lag5QueueRegression_def (β₀ : ℝ) (β : Fin 5 → ℝ) (cq : ℕ → ℝ) (j : ℕ) :
    lag5QueueRegression β₀ β cq j = β₀ + ∑ u : Fin 5, β u * cq (j - u.1) := by rfl

/-- Literal doubly robust `Q`-formula using `1_{p = a}` comparing `p` to binary `a ∈ {0, 1}`. -/
def literalDoublyRobustQ (p qReg qVal pCond : ℝ) (a : Bool) : ℝ :=
  qReg + (if p = (if a then (1 : ℝ) else 0) then (1 : ℝ) else 0) / pCond * (qVal - qReg)
/-- Definitional equation for `literalDoublyRobustQ`. -/
theorem literalDoublyRobustQ_def (p qReg qVal pCond : ℝ) (a : Bool) :
    literalDoublyRobustQ p qReg qVal pCond a =
      qReg + (if p = (if a then (1 : ℝ) else 0) then (1 : ℝ) else 0) / pCond * (qVal - qReg) := by
  rfl

/-- Compiling counterexample for the literal indicator `1_{p = a}`: for every interior Bernoulli
probability `p ∈ (0, 1)`, `literalDoublyRobustQ` collapses to `qReg`; whenever `qReg ≠ qTrue`, it
remains biased even under the exact true propensity. -/
theorem errata_eq35_literalIndicator_not_doublyRobust {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (a : Bool) (qReg qVal qTrue : ℝ) :
    literalDoublyRobustQ p qReg qVal (if a then p else 1 - p) a = qReg ∧
      (qReg ≠ qTrue → literalDoublyRobustQ p qReg qVal (if a then p else 1 - p) a ≠ qTrue) := by
  have hcol : literalDoublyRobustQ p qReg qVal (if a then p else 1 - p) a = qReg := by
    rw [literalDoublyRobustQ_def]; cases a
    · simp [ne_of_gt hp.1]
    · simp [ne_of_lt hp.2]
  exact ⟨hcol, fun hne ↦ by rw [hcol]; exact hne⟩

/-- Realized-action doubly robust (AIPW) `Q`-function
`Q_reg + (1_{realizedAction = targetAction} / pCond) * (Q_val - Q_reg)`. -/
def doublyRobustQ (realizedAction targetAction : Bool) (qReg qVal pCond : ℝ) : ℝ :=
  qReg + (if realizedAction = targetAction then (1 : ℝ) else 0) / pCond * (qVal - qReg)
/-- Definitional equation for `doublyRobustQ`. -/
theorem doublyRobustQ_def (realizedAction targetAction : Bool) (qReg qVal pCond : ℝ) :
    doublyRobustQ realizedAction targetAction qReg qVal pCond =
      qReg + (if realizedAction = targetAction then (1 : ℝ) else 0) / pCond * (qVal - qReg) := by
  rfl

/-- When the realized action matches the target action, `doublyRobustQ` adds the IPW residual. -/
@[simp, grind =] theorem doublyRobustQ_self (a : Bool) (qReg qVal pCond : ℝ) :
    doublyRobustQ a a qReg qVal pCond = qReg + pCond⁻¹ * (qVal - qReg) := by
  rw [doublyRobustQ_def, ite_eq_left rfl, one_div]

/-- When the realized action differs from the target action, `doublyRobustQ` equals `qReg`. -/
theorem doublyRobustQ_of_ne {a b : Bool} (hab : a ≠ b) (qReg qVal pCond : ℝ) :
    doublyRobustQ a b qReg qVal pCond = qReg := by
  rw [doublyRobustQ_def, ite_eq_right hab, zero_div, zero_mul, add_zero]

/-- Doubly robust Differences-in-`Q` estimator averaged over an index window `S`:
`(1 / |S|) * ∑_{j ∈ S} (Q̂^{DR}_j(true) - Q̂^{DR}_j(false))`. -/
def doublyRobustDQEstimator (S : Finset ℕ) (a : ℕ → Bool) (qReg qVal : Bool → ℕ → ℝ)
    (pHat : Bool → ℝ) : ℝ :=
  armMean S fun j ↦
    doublyRobustQ (a j) true (qReg true j) (qVal true j) (pHat true) -
      doublyRobustQ (a j) false (qReg false j) (qVal false j) (pHat false)
/-- Definitional equation for `doublyRobustDQEstimator`. -/
theorem doublyRobustDQEstimator_def (S : Finset ℕ) (a : ℕ → Bool) (qReg qVal : Bool → ℕ → ℝ)
    (pHat : Bool → ℝ) : doublyRobustDQEstimator S a qReg qVal pHat = armMean S fun j ↦
      doublyRobustQ (a j) true (qReg true j) (qVal true j) (pHat true) -
        doublyRobustQ (a j) false (qReg false j) (qVal false j) (pHat false) := by rfl

/-- On `Finset.Ico 4 (nC + nT - L)`, the normalizing denominator of `doublyRobustDQEstimator`
equals `nC + nT - 4 - L`. -/
theorem doublyRobustDQEstimator_Ico (nC nT L : ℕ) (a : ℕ → Bool) (qReg qVal : Bool → ℕ → ℝ)
    (pHat : Bool → ℝ) :
    doublyRobustDQEstimator (Finset.Ico 4 (nC + nT - L)) a qReg qVal pHat =
      (1 / ((nC + nT - 4 - L : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico 4 (nC + nT - L),
        (doublyRobustQ (a j) true (qReg true j) (qVal true j) (pHat true) -
          doublyRobustQ (a j) false (qReg false j) (qVal false j) (pHat false)) := by
  rw [doublyRobustDQEstimator_def, armMean_apply, Nat.card_Ico, Nat.sub_right_comm]

/-- Exact Bernoulli bias factorization and double-robustness equivalence for `doublyRobustQ`:
under true assignment probabilities `(1 - pTrue, pTrue)` and nonzero posited propensity `pHat`,
the expected value of `doublyRobustQ A a` equals `qTrue` iff `pHat = pTrue_a ∨ qReg = qTrue`. -/
theorem doublyRobustQ_expectation_eq_iff (pTrue : ℝ) (a : Bool) (qReg qTrue qOther pHat : ℝ)
    (hpHat : pHat ≠ 0) :
    ((1 - pTrue) * doublyRobustQ false a qReg (if a then qOther else qTrue) pHat +
        pTrue * doublyRobustQ true a qReg (if a then qTrue else qOther) pHat = qTrue) ↔
      (pHat = (if a then pTrue else 1 - pTrue) ∨ qReg = qTrue) := by
  have hbias :
      (1 - pTrue) * doublyRobustQ false a qReg (if a then qOther else qTrue) pHat +
        pTrue * doublyRobustQ true a qReg (if a then qTrue else qOther) pHat - qTrue =
      (((if a then pTrue else 1 - pTrue) - pHat) / pHat) * (qTrue - qReg) := by
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, doublyRobustQ_self,
        doublyRobustQ_of_ne Bool.false_ne_true.symm]
      field_simp [hpHat]; ring
    · simp only [↓reduceIte, doublyRobustQ_self, doublyRobustQ_of_ne Bool.false_ne_true]
      field_simp [hpHat]; ring
  rw [← sub_eq_zero, hbias, mul_eq_zero, div_eq_zero_iff]
  simp only [hpHat, or_false, sub_eq_zero]
  exact or_congr eq_comm eq_comm

/-- **Double Robustness Theorem for Bernoulli Treatment-minus-Control `Q`-Differences**: the
expected doubly robust `Q`-difference equals `qTrue true - qTrue false` whenever either the
propensity model is exact or the regression model is exact. -/
theorem doublyRobustQ_unbiased_of_propensity_or_regression (pTrue : ℝ)
    (qReg qTrue pHat : Bool → ℝ) (hpF : pHat false ≠ 0) (hpT : pHat true ≠ 0)
    (hDR : (pHat false = 1 - pTrue ∧ pHat true = pTrue) ∨
      (qReg false = qTrue false ∧ qReg true = qTrue true)) :
    (1 - pTrue) * (doublyRobustQ false true (qReg true) (qTrue false) (pHat true) -
        doublyRobustQ false false (qReg false) (qTrue false) (pHat false)) +
      pTrue * (doublyRobustQ true true (qReg true) (qTrue true) (pHat true) -
        doublyRobustQ true false (qReg false) (qTrue true) (pHat false)) =
      qTrue true - qTrue false := by
  have hT := (doublyRobustQ_expectation_eq_iff pTrue true (qReg true) (qTrue true) (qTrue false)
    (pHat true) hpT).mpr (by rcases hDR with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h])
  have hF := (doublyRobustQ_expectation_eq_iff pTrue false (qReg false) (qTrue false) (qTrue true)
    (pHat false) hpF).mpr
    (by rcases hDR with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h])
  simp only [↓reduceIte, Bool.false_eq_true] at hT hF; linarith

private theorem integrable_and_integral_doublyRobustQ_arm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Bool} (hA : Measurable A) (a : Bool)
    {Qhat : Ω → ℝ} (hQint : Integrable Qhat P) {pTrue qReg qTrue pHat : ℝ}
    (hprob : P.real {ω | A ω = a} = pTrue)
    (hcond : ∫ ω in {ω | A ω = a}, Qhat ω ∂P = pTrue * qTrue) :
    Integrable (fun ω ↦ doublyRobustQ (A ω) a qReg (Qhat ω) pHat) P ∧
      ∫ ω, doublyRobustQ (A ω) a qReg (Qhat ω) pHat ∂P =
        qReg + (pTrue / pHat) * (qTrue - qReg) := by
  have hs : MeasurableSet {ω | A ω = a} := hA (MeasurableSet.singleton a)
  have heq : (fun ω ↦ doublyRobustQ (A ω) a qReg (Qhat ω) pHat) =
      fun ω ↦ qReg + ({ω | A ω = a} : Set Ω).indicator (fun ω ↦ pHat⁻¹ * (Qhat ω - qReg)) ω := by
    ext ω; rw [doublyRobustQ_def]
    by_cases h : A ω = a
    · simp [h, Set.indicator_of_mem, one_div]
    · simp [h, Set.indicator_of_notMem]
  have hint : Integrable (({ω | A ω = a} : Set Ω).indicator fun ω ↦ pHat⁻¹ * (Qhat ω - qReg)) P :=
    ((hQint.sub (integrable_const qReg)).const_mul pHat⁻¹).indicator hs
  refine ⟨heq ▸ (integrable_const qReg).add hint, ?_⟩
  rw [heq, integral_add (integrable_const qReg) hint, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_indicator hs, integral_const_mul,
    integral_sub hQint.integrableOn (integrable_const qReg).integrableOn, hcond,
    setIntegral_const, smul_eq_mul, hprob]
  ring

/-- Measure-theoretic Double Robustness Theorem on `(Ω, P)`: the Bochner expectation of the doubly
robust `Q`-difference equals `qTrue true - qTrue false` whenever either the posited propensities
match `P(A = a)` or the regression models match the true conditional means `qTrue a`. -/
theorem integral_doublyRobustQ_diff_eq_of_propensity_or_regression {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Bool} (hA : Measurable A)
    {Qhat : Ω → ℝ} (hQint : Integrable Qhat P) {pTrue : ℝ} {qReg qTrue pHat : Bool → ℝ}
    (hpF : pHat false ≠ 0) (hpT : pHat true ≠ 0)
    (hprobF : P.real {ω | A ω = false} = 1 - pTrue) (hprobT : P.real {ω | A ω = true} = pTrue)
    (hcondF : ∫ ω in {ω | A ω = false}, Qhat ω ∂P = (1 - pTrue) * qTrue false)
    (hcondT : ∫ ω in {ω | A ω = true}, Qhat ω ∂P = pTrue * qTrue true)
    (hDR : (pHat false = 1 - pTrue ∧ pHat true = pTrue) ∨
      (qReg false = qTrue false ∧ qReg true = qTrue true)) :
    ∫ ω, (doublyRobustQ (A ω) true (qReg true) (Qhat ω) (pHat true) -
        doublyRobustQ (A ω) false (qReg false) (Qhat ω) (pHat false)) ∂P =
      qTrue true - qTrue false := by
  obtain ⟨hintT, hT⟩ := integrable_and_integral_doublyRobustQ_arm hA true hQint hprobT hcondT
  obtain ⟨hintF, hF⟩ := integrable_and_integral_doublyRobustQ_arm hA false hQint hprobF hcondF
  rw [integral_sub hintT hintF, hT, hF]
  rcases hDR with ⟨hp1, hp2⟩ | ⟨hr1, hr2⟩
  · rw [← hp1, ← hp2, div_self hpT, div_self hpF]; ring
  · rw [hr1, hr2]; ring

end Papers.arxiv_2605_29641
