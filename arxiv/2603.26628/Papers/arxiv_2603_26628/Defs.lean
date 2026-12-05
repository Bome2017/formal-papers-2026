module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Gidlund, "USAM: A Unified Safety-Age
   metric for Timeliness in Heterogeneous IoT Systems", arXiv:2603.26628 (v1),
   https://arxiv.org/abs/2603.26628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# USAM System Model and Metric Definitions

Core definitions, canonical carriers, and simplification APIs for the heterogeneous IoT system
model, intermittent receiver readiness, fixed-priority worst-case response times (WCRT), the
Unified Safety–Age Metric (USAM), ultra-sparse asymptotic profiles, and receiver duty-cycle
feasibility thresholds (`arXiv:2603.26628v1`).

## Main declarations

- `Papers.arxiv_2603_26628.TrafficClass`,
  `Papers.arxiv_2603_26628.trafficPriority`,
  `Papers.arxiv_2603_26628.monitoringClasses`,
  `Papers.arxiv_2603_26628.higherPrioritySet`,
  `Papers.arxiv_2603_26628.wcrtBaseline`,
  `Papers.arxiv_2603_26628.wcrtBound`: traffic classes $\mathcal{K} = \{M, SC, FC, S\}$,
  priority hierarchy $S \succ FC \succ SC \succ M$, higher-priority sets $\mathrm{hp}(k)$, and
  worst-case response-time bounds $B_k^{(0)}$ and $B_k(\delta)$.
- `Papers.arxiv_2603_26628.HasDutyCycle`,
  `Papers.arxiv_2603_26628.periodicReadiness`,
  `Papers.arxiv_2603_26628.periodicActivationDelay`: Cesàro receiver duty cycle $\delta$ and
  periodic readiness/activation-latency waveforms.
- `Papers.arxiv_2603_26628.aggArrivalRate`,
  `Papers.arxiv_2603_26628.linearArrivalRate`,
  `Papers.arxiv_2603_26628.nominalServiceTime`,
  `Papers.arxiv_2603_26628.effServiceRate`,
  `Papers.arxiv_2603_26628.utilization`,
  `Papers.arxiv_2603_26628.responseTime`: arrival scaling, effective service rate
  $\mu_{\mathrm{eff}} = \mu \delta$, utilization $\varrho(\rho)$, and packet response time
  $T_k = V + W + S$.
- `Papers.arxiv_2603_26628.freshnessFactor`,
  `Papers.arxiv_2603_26628.monitoringFreshness`,
  `Papers.arxiv_2603_26628.spdp`,
  `Papers.arxiv_2603_26628.reliabilityComp`,
  `Papers.arxiv_2603_26628.safetyComp`,
  `Papers.arxiv_2603_26628.usam`,
  `Papers.arxiv_2603_26628.systemUsam`: normalized freshness $F(\rho)$, Safe Packet Delivery
  Probability $\mathrm{SPDP}_k(\rho)$, reliability $R(\rho)$, deterministic safety $S(\rho)$, and
  weighted geometric USAM $\Psi(\rho)$.
- `Papers.arxiv_2603_26628.expectedAoS`,
  `Papers.arxiv_2603_26628.asympExpectedAoS`,
  `Papers.arxiv_2603_26628.asympFreshness`,
  `Papers.arxiv_2603_26628.asympUsam`,
  `Papers.arxiv_2603_26628.queueDutyThreshold`,
  `Papers.arxiv_2603_26628.wcrtDutyThreshold`,
  `Papers.arxiv_2603_26628.safeDutyThreshold`,
  `Papers.arxiv_2603_26628.rhoSafe`: ultra-sparse AoS/USAM asymptotics and feasibility
  thresholds $\delta_{\mathrm{queue}}$, $\delta_{\mathrm{wcrt}}$, $\delta_{\mathrm{safe}}$, and
  $\rho_{\mathrm{safe}}$.

## Source correspondence

- Section II (System Model), Section III (Unified
  Safety--Age Metric), and Section IV (Asymptotic Feasibility in the
  Ultra-Sparse Regime) of `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2603_26628

/-! ### 1. Heterogeneous IoT Traffic Classes, Priorities, and WCRT Bounds -/

section TrafficAndWCRT

/-- The four heterogeneous IoT traffic classes $\mathcal{K} = \{M, SC, FC, S\}$: monitoring (`M`),
slow control (`SC`), fast control (`FC`), and safety (`S`). -/
inductive TrafficClass
  | M
  | SC
  | FC
  | S
  deriving DecidableEq, Inhabited, Repr

/-- Explicit finite enumeration of `TrafficClass`. -/
instance instFintypeTrafficClass : Fintype TrafficClass where
  elems := {.M, .SC, .FC, .S}
  complete k := by cases k <;> simp

@[simp]
lemma card_trafficClass : Fintype.card TrafficClass = 4 := by decide

/-- Fixed-priority rank encoding the scheduling hierarchy $S \succ FC \succ SC \succ M$. -/
def trafficPriority : TrafficClass → ℕ
  | .M => 0
  | .SC => 1
  | .FC => 2
  | .S => 3

lemma trafficPriority_def (k : TrafficClass) :
    trafficPriority k = match k with | .M => 0 | .SC => 1 | .FC => 2 | .S => 3 := by
  cases k <;> rfl

@[simp, grind =] lemma trafficPriority_M : trafficPriority .M = 0 := by rfl
@[simp, grind =] lemma trafficPriority_SC : trafficPriority .SC = 1 := by rfl
@[simp, grind =] lemma trafficPriority_FC : trafficPriority .FC = 2 := by rfl
@[simp, grind =] lemma trafficPriority_S : trafficPriority .S = 3 := by rfl

/-- `trafficPriority` assigns distinct priorities to distinct traffic classes. -/
theorem trafficPriority_injective : Function.Injective trafficPriority := by
  intro a b h
  cases a <;> cases b <;> simp_all [trafficPriority]

/-- Canonical singleton monitoring class set $\mathcal{K}_M = \{M\} \subseteq \mathcal{K}$. -/
def monitoringClasses : Finset TrafficClass := {.M}

lemma monitoringClasses_def : monitoringClasses = ({.M} : Finset TrafficClass) := by rfl

@[simp, grind =]
lemma mem_monitoringClasses {k : TrafficClass} : k ∈ monitoringClasses ↔ k = .M := by
  simp [monitoringClasses_def]

/-- `monitoringClasses` is nonempty. -/
theorem monitoringClasses_nonempty : monitoringClasses.Nonempty := ⟨.M, by simp⟩

/-- Set $\mathrm{hp}(k) = \{i \in \mathcal{K} \mid \mathrm{prio}(i) > \mathrm{prio}(k)\}$ of
traffic classes with strictly higher scheduling priority than class $k$. -/
def higherPrioritySet {ι : Type*} [Fintype ι] (prio : ι → ℕ) (k : ι) : Finset ι :=
  Finset.univ.filter fun i ↦ prio k < prio i

lemma higherPrioritySet_def {ι : Type*} [Fintype ι] (prio : ι → ℕ) (k : ι) :
    higherPrioritySet prio k = Finset.univ.filter fun i ↦ prio k < prio i := by rfl

@[simp, grind =]
lemma mem_higherPrioritySet {ι : Type*} [Fintype ι] {prio : ι → ℕ} {k i : ι} :
    i ∈ higherPrioritySet prio k ↔ prio k < prio i := by
  simp [higherPrioritySet_def]

lemma self_notMem_higherPrioritySet {ι : Type*} [Fintype ι] (prio : ι → ℕ) (k : ι) :
    k ∉ higherPrioritySet prio k := by
  simp

/-- Baseline fixed-priority WCRT workload $B_k^{(0)} = \sum_{i \in \mathrm{hp}(k)} C_i + C_k$. -/
def wcrtBaseline {ι : Type*} [Fintype ι] (prio : ι → ℕ) (C : ι → ℝ) (k : ι) : ℝ :=
  (∑ i ∈ higherPrioritySet prio k, C i) + C k

lemma wcrtBaseline_def {ι : Type*} [Fintype ι] (prio : ι → ℕ) (C : ι → ℝ) (k : ι) :
    wcrtBaseline prio C k = (∑ i ∈ higherPrioritySet prio k, C i) + C k := by rfl

@[simp, grind =]
lemma wcrtBaseline_zero {ι : Type*} [Fintype ι] (prio : ι → ℕ) (k : ι) :
    wcrtBaseline prio (fun _ ↦ 0) k = 0 := by
  simp [wcrtBaseline_def]

/-- Deterministic fixed-priority worst-case response-time bound
$B_k(\delta) = V_{\max}(1 - \delta) + \sum_{i \in \mathrm{hp}(k)} C_i + C_k$. -/
def wcrtBound {ι : Type*} [Fintype ι] (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (k : ι) : ℝ :=
  Vmax * (1 - δ) + wcrtBaseline prio C k

lemma wcrtBound_def {ι : Type*} [Fintype ι] (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (k : ι) :
    wcrtBound Vmax δ prio C k = Vmax * (1 - δ) + wcrtBaseline prio C k := by rfl

@[simp, grind =]
lemma wcrtBound_one_dutyCycle {ι : Type*} [Fintype ι] (Vmax : ℝ) (prio : ι → ℕ) (C : ι → ℝ)
    (k : ι) :
    wcrtBound Vmax 1 prio C k = wcrtBaseline prio C k := by
  simp [wcrtBound_def]

end TrafficAndWCRT

/-! ### 2. Intermittent Receiver Readiness and Activation Latency -/

section IntermittentReadiness

/-- Long-term Cesàro receiver duty cycle $\delta = \lim_{T \to \infty} \frac{1}{T}
\int_0^T R(t)\,\mathrm{d}t$ of a gateway readiness signal $R : \mathbb{R} \to \mathbb{R}$. -/
def HasDutyCycle (R : ℝ → ℝ) (δ : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, R t) / T) atTop (𝓝 δ)

lemma hasDutyCycle_def (R : ℝ → ℝ) (δ : ℝ) :
    HasDutyCycle R δ =
      Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, R t) / T) atTop (𝓝 δ) := by rfl

@[simp, grind =]
lemma hasDutyCycle_iff (R : ℝ → ℝ) (δ : ℝ) :
    HasDutyCycle R δ ↔
      Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, R t) / T) atTop (𝓝 δ) := by rfl

/-- Canonical periodic gateway readiness waveform $R(t) \in \{0, 1\}$ with cycle period $V_{\max}$
and active fraction $\delta$: equal to $1$ on $\mathrm{fract}(t / V_{\max}) < \delta$ and $0$
otherwise. -/
def periodicReadiness (Vmax δ t : ℝ) : ℝ :=
  if Int.fract (t / Vmax) < δ then 1 else 0

lemma periodicReadiness_def (Vmax δ t : ℝ) :
    periodicReadiness Vmax δ t = if Int.fract (t / Vmax) < δ then 1 else 0 := by rfl

@[simp, grind =]
lemma periodicReadiness_zero_dutyCycle (Vmax t : ℝ) : periodicReadiness Vmax 0 t = 0 := by
  rw [periodicReadiness_def, ite_eq_right_iff]
  intro hlt
  exact absurd hlt (not_lt.mpr (Int.fract_nonneg _))

@[simp, grind =]
lemma periodicReadiness_one_dutyCycle (Vmax t : ℝ) : periodicReadiness Vmax 1 t = 1 := by
  rw [periodicReadiness_def, ite_eq_left_iff]
  intro hnlt
  exact absurd (Int.fract_lt_one _) hnlt

/-- Remaining activation latency $V(\delta)(t)$ before the next active gateway epoch for an arrival
at time $t$ under periodic readiness of cycle $V_{\max}$ and duty cycle $\delta$. -/
def periodicActivationDelay (Vmax δ t : ℝ) : ℝ :=
  if Int.fract (t / Vmax) < δ then 0 else Vmax * (1 - Int.fract (t / Vmax))

lemma periodicActivationDelay_def (Vmax δ t : ℝ) :
    periodicActivationDelay Vmax δ t =
      if Int.fract (t / Vmax) < δ then 0 else Vmax * (1 - Int.fract (t / Vmax)) := by rfl

@[simp, grind =]
lemma periodicActivationDelay_zero_vmax (δ t : ℝ) :
    periodicActivationDelay 0 δ t = 0 := by
  simp [periodicActivationDelay_def]

@[simp, grind =]
lemma periodicActivationDelay_one_dutyCycle (Vmax t : ℝ) :
    periodicActivationDelay Vmax 1 t = 0 := by
  rw [periodicActivationDelay_def, ite_eq_left_iff]
  intro hnlt
  exact absurd (Int.fract_lt_one _) hnlt

end IntermittentReadiness

/-! ### 3. Arrival Rates, Effective Service Rate, Utilization, and Response Time -/

section SystemQuantities

/-- Aggregate arrival rate $\lambda(\rho) = \sum_{k \in \mathcal{K}} \lambda_k(\rho)$. -/
def aggArrivalRate {ι : Type*} [Fintype ι] (lam : ι → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∑ k : ι, lam k ρ

lemma aggArrivalRate_def {ι : Type*} [Fintype ι] (lam : ι → ℝ → ℝ) (ρ : ℝ) :
    aggArrivalRate lam ρ = ∑ k : ι, lam k ρ := by rfl

/-- Linear ultra-sparse class arrival rate $\lambda_k(\rho) = \rho \lambda_s \pi_k$. -/
def linearArrivalRate {ι : Type*} (lamS : ℝ) (mix : ι → ℝ) (k : ι) (ρ : ℝ) : ℝ :=
  ρ * lamS * mix k

lemma linearArrivalRate_def {ι : Type*} (lamS : ℝ) (mix : ι → ℝ) (k : ι) (ρ : ℝ) :
    linearArrivalRate lamS mix k ρ = ρ * lamS * mix k := by rfl

@[simp, grind =]
lemma linearArrivalRate_zero_rho {ι : Type*} (lamS : ℝ) (mix : ι → ℝ) (k : ι) :
    linearArrivalRate lamS mix k 0 = 0 := by
  simp [linearArrivalRate_def]

/-- Cumulative arrival rate $\Lambda_k(\rho) = \sum_{\mathrm{prio}(i) \ge \mathrm{prio}(k)}
\lambda_i(\rho)$ of classes that can delay class $k$ under preemptive fixed-priority scheduling. -/
def cumulPriorityRate {ι : Type*} [Fintype ι] (prio : ι → ℕ) (lam : ι → ℝ → ℝ) (k : ι)
    (ρ : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ prio k ≤ prio i), lam i ρ

lemma cumulPriorityRate_def {ι : Type*} [Fintype ι] (prio : ι → ℕ) (lam : ι → ℝ → ℝ) (k : ι)
    (ρ : ℝ) :
    cumulPriorityRate prio lam k ρ =
      ∑ i ∈ Finset.univ.filter (fun i ↦ prio k ≤ prio i), lam i ρ := by rfl

/-- Nominal active-gateway service time $S = 1 / \mu$. -/
def nominalServiceTime (μ : ℝ) : ℝ := 1 / μ

lemma nominalServiceTime_def (μ : ℝ) : nominalServiceTime μ = 1 / μ := by rfl

/-- Effective gateway service rate $\mu_{\mathrm{eff}} = \mu \delta$ under duty cycle $\delta$. -/
def effServiceRate (μ δ : ℝ) : ℝ := μ * δ

lemma effServiceRate_def (μ δ : ℝ) : effServiceRate μ δ = μ * δ := by rfl

@[simp, grind =]
lemma effServiceRate_one (μ : ℝ) : effServiceRate μ 1 = μ := by
  simp [effServiceRate_def]

@[simp, grind =]
lemma effServiceRate_zero_right (μ : ℝ) : effServiceRate μ 0 = 0 := by
  simp [effServiceRate_def]

/-- System utilization $\varrho(\rho) = \lambda(\rho) / \mu_{\mathrm{eff}} =
\lambda(\rho) / (\mu \delta)$. -/
def utilization (lamTot μ δ : ℝ) : ℝ := lamTot / effServiceRate μ δ

lemma utilization_def (lamTot μ δ : ℝ) :
    utilization lamTot μ δ = lamTot / effServiceRate μ δ := by rfl

@[simp, grind =]
lemma utilization_zero_left (μ δ : ℝ) : utilization 0 μ δ = 0 := by
  simp [utilization_def]

/-- Total class-$k$ packet response time $T_k(\omega) = V(\omega) + W(\omega) + S(\omega)$
combining activation latency, queueing delay, and service time. -/
def responseTime {Ω : Type*} (V W S : Ω → ℝ) (ω : Ω) : ℝ :=
  V ω + W ω + S ω

lemma responseTime_def {Ω : Type*} (V W S : Ω → ℝ) (ω : Ω) :
    responseTime V W S ω = V ω + W ω + S ω := by rfl

end SystemQuantities

/-! ### 4. Unified Safety–Age Metric (USAM) Components and Aggregation -/

section MetricComponents

/-- Normalized freshness factor $F = \min(1, \Delta_{\mathrm{tar}} / \mathbb{E}[\mathrm{AoS}])$. -/
def freshnessFactor (Δtar aos : ℝ) : ℝ := min 1 (Δtar / aos)

lemma freshnessFactor_def (Δtar aos : ℝ) : freshnessFactor Δtar aos = min 1 (Δtar / aos) := by rfl

@[simp, grind =]
lemma freshnessFactor_zero_left {aos : ℝ} : freshnessFactor 0 aos = 0 := by
  simp [freshnessFactor_def]

/-- Normalized freshness across an arbitrary subset $\mathcal{K}_M \subseteq \mathcal{K}$ of
monitoring classes (infimum in $(-\infty, 1]$ of per-class freshness factors, equal to
`freshnessFactor Δtar (Km.sup' hKm aosClass)` when $\mathcal{K}_M \neq \emptyset$ and `1` when
monitoring traffic is absent, $\mathcal{K}_M = \emptyset$). -/
def monitoringFreshness {ι : Type*} (Km : Finset ι) (Δtar : ℝ) (aosClass : ι → ℝ) : ℝ :=
  if hKm : Km.Nonempty then freshnessFactor Δtar (Km.sup' hKm aosClass) else 1

lemma monitoringFreshness_def {ι : Type*} (Km : Finset ι) (Δtar : ℝ) (aosClass : ι → ℝ) :
    monitoringFreshness Km Δtar aosClass =
      if hKm : Km.Nonempty then freshnessFactor Δtar (Km.sup' hKm aosClass) else 1 := by rfl

@[simp, grind =]
lemma monitoringFreshness_empty {ι : Type*} (Δtar : ℝ) (aosClass : ι → ℝ) :
    monitoringFreshness (∅ : Finset ι) Δtar aosClass = 1 := by
  simp [monitoringFreshness_def]

lemma monitoringFreshness_of_nonempty {ι : Type*} {Km : Finset ι} (hKm : Km.Nonempty) (Δtar : ℝ)
    (aosClass : ι → ℝ) :
    monitoringFreshness Km Δtar aosClass = freshnessFactor Δtar (Km.sup' hKm aosClass) := by
  simp [monitoringFreshness_def, hKm]

/-- Safe Packet Delivery Probability $\mathrm{SPDP}_k = (1 - \mathbb{P}(T_k > D_k)) \Gamma_k$. -/
def spdp {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (T : Ω → ℝ) (D Γ : ℝ) : ℝ :=
  (1 - ℙ.real {ω | D < T ω}) * Γ

lemma spdp_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (T : Ω → ℝ) (D Γ : ℝ) :
    spdp ℙ T D Γ = (1 - ℙ.real {ω | D < T ω}) * Γ := by rfl

@[simp, grind =]
lemma spdp_zero_gamma {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (T : Ω → ℝ) (D : ℝ) :
    spdp ℙ T D 0 = 0 := by
  simp [spdp_def]

/-- Reliability component $R = \min_{k \in \mathcal{K}} \mathrm{SPDP}_k$ across all classes. -/
def reliabilityComp {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ spdp ℙ (T k) (D k) (Γ k)

lemma reliabilityComp_def {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ) :
    reliabilityComp ℙ T D Γ =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ spdp ℙ (T k) (D k) (Γ k) := by rfl

/-- Deterministic safety component $S = \exp(-(\max_{k \in \mathcal{K}} B_k(\delta)) /
\mathrm{SFRT}^*)$. -/
def safetyComp {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax δ : ℝ) (prio : ι → ℕ)
    (C : ι → ℝ) (sfrtStar : ℝ) : ℝ :=
  Real.exp (- (Finset.univ.sup' Finset.univ_nonempty (wcrtBound Vmax δ prio C)) / sfrtStar)

lemma safetyComp_def {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax δ : ℝ) (prio : ι → ℕ)
    (C : ι → ℝ) (sfrtStar : ℝ) :
    safetyComp Vmax δ prio C sfrtStar =
      Real.exp (- (Finset.univ.sup' Finset.univ_nonempty (wcrtBound Vmax δ prio C)) /
        sfrtStar) := by rfl

/-- Weighted geometric USAM aggregation $\Psi = F^{w_1} R^{w_2} S^{w_3}$. -/
def usam (F R S w₁ w₂ w₃ : ℝ) : ℝ :=
  F ^ w₁ * R ^ w₂ * S ^ w₃

lemma usam_def (F R S w₁ w₂ w₃ : ℝ) : usam F R S w₁ w₂ w₃ = F ^ w₁ * R ^ w₂ * S ^ w₃ := by rfl

lemma usam_zero_weights_two_three (F R S w₁ : ℝ) : usam F R S w₁ 0 0 = F ^ w₁ := by
  simp [usam_def]

@[simp, grind =]
lemma usam_zero_weight_three (F R S w₁ w₂ : ℝ) : usam F R S w₁ w₂ 0 = F ^ w₁ * R ^ w₂ := by
  simp [usam_def]

@[simp, grind =]
lemma usam_zero_weight_one (F R S w₂ w₃ : ℝ) : usam F R S 0 w₂ w₃ = R ^ w₂ * S ^ w₃ := by
  simp [usam_def]

@[simp, grind =]
lemma usam_one_freshness (R S w₁ w₂ w₃ : ℝ) : usam 1 R S w₁ w₂ w₃ = R ^ w₂ * S ^ w₃ := by
  simp [usam_def]

/-- Full system-level USAM evaluation $\Psi(\rho) = F(\rho)^{w_1} R(\rho)^{w_2} S(\rho)^{w_3}$. -/
def systemUsam {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (Δtar aos : ℝ) (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ)
    (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ w₂ w₃ : ℝ) : ℝ :=
  usam (freshnessFactor Δtar aos) (reliabilityComp ℙ T D Γ)
    (safetyComp Vmax δ prio C sfrtStar) w₁ w₂ w₃

lemma systemUsam_def {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (Δtar aos : ℝ) (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ)
    (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ w₂ w₃ : ℝ) :
    systemUsam Δtar aos ℙ T D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ =
      usam (freshnessFactor Δtar aos) (reliabilityComp ℙ T D Γ)
        (safetyComp Vmax δ prio C sfrtStar) w₁ w₂ w₃ := by rfl

end MetricComponents

/-! ### 5. Ultra-Sparse Asymptotic Profiles and Duty-Cycle Thresholds -/

section AsymptoticsAndThresholds

/-- Expected Age of Synchronization across monitoring classes $\mathcal{K}_M$:
$\max_{k \in \mathcal{K}_M} (1 / \lambda_k(\rho) + \mathbb{E}[W_k^{(q)}(\rho)] / 2
+ 1 / (\mu \delta))$. -/
def expectedAoS {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty) (lam : ι → ℝ → ℝ)
    (ewq : ι → ℝ → ℝ) (μ δ ρ : ℝ) : ℝ :=
  Km.sup' hKm fun k ↦ 1 / lam k ρ + ewq k ρ / 2 + 1 / effServiceRate μ δ

lemma expectedAoS_def {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty) (lam : ι → ℝ → ℝ)
    (ewq : ι → ℝ → ℝ) (μ δ ρ : ℝ) :
    expectedAoS Km hKm lam ewq μ δ ρ =
      Km.sup' hKm fun k ↦ 1 / lam k ρ + ewq k ρ / 2 + 1 / effServiceRate μ δ := by rfl

/-- Leading ultra-sparse AoS expression $\max_{k \in \mathcal{K}_M} (1 / (\rho \lambda_s \pi_k) +
1 / (\mu \delta))$ dropping the vanishing queueing term. -/
def asympExpectedAoS {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty) (lamS : ℝ)
    (mix : ι → ℝ) (μ δ ρ : ℝ) : ℝ :=
  Km.sup' hKm fun k ↦ 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ

lemma asympExpectedAoS_def {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty) (lamS : ℝ)
    (mix : ι → ℝ) (μ δ ρ : ℝ) :
    asympExpectedAoS Km hKm lamS mix μ δ ρ =
      Km.sup' hKm fun k ↦ 1 / linearArrivalRate lamS mix k ρ + 1 / effServiceRate μ δ := by rfl

/-- Leading-order asymptotic freshness factor $F_0(\rho) = \min(1, \Delta_{\mathrm{tar}} /
\max_{k \in \mathcal{K}_M}(1/(\rho \lambda_s \pi_k) + 1/(\mu \delta)))$. -/
def asympFreshness {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty) (Δtar lamS : ℝ)
    (mix : ι → ℝ) (μ δ ρ : ℝ) : ℝ :=
  freshnessFactor Δtar (asympExpectedAoS Km hKm lamS mix μ δ ρ)

lemma asympFreshness_def {ι : Type*} (Km : Finset ι) (hKm : Km.Nonempty) (Δtar lamS : ℝ)
    (mix : ι → ℝ) (μ δ ρ : ℝ) :
    asympFreshness Km hKm Δtar lamS mix μ δ ρ =
      freshnessFactor Δtar (asympExpectedAoS Km hKm lamS mix μ δ ρ) := by rfl

/-- Leading-order ultra-sparse USAM profile
$F_0(\rho)^{w_1} \Gamma_{\min}^{w_2} \exp(-w_3 \max_k B_k(\delta) / \mathrm{SFRT}^*)$. -/
def asympUsam {ι : Type*} [Fintype ι] [Nonempty ι] (Km : Finset ι) (hKm : Km.Nonempty)
    (Δtar lamS : ℝ) (mix : ι → ℝ) (μ δ : ℝ) (prio : ι → ℕ) (C Γ : ι → ℝ)
    (Vmax sfrtStar w₁ w₂ w₃ ρ : ℝ) : ℝ :=
  usam (asympFreshness Km hKm Δtar lamS mix μ δ ρ)
    (Finset.univ.inf' Finset.univ_nonempty Γ) (safetyComp Vmax δ prio C sfrtStar) w₁ w₂ w₃

lemma asympUsam_def {ι : Type*} [Fintype ι] [Nonempty ι] (Km : Finset ι) (hKm : Km.Nonempty)
    (Δtar lamS : ℝ) (mix : ι → ℝ) (μ δ : ℝ) (prio : ι → ℕ) (C Γ : ι → ℝ)
    (Vmax sfrtStar w₁ w₂ w₃ ρ : ℝ) :
    asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃ ρ =
      usam (asympFreshness Km hKm Δtar lamS mix μ δ ρ)
        (Finset.univ.inf' Finset.univ_nonempty Γ) (safetyComp Vmax δ prio C sfrtStar) w₁ w₂ w₃ := by
  rfl

/-- Queue-stability receiver duty-cycle bound
$\delta_{\mathrm{queue}} = \rho_{\max} \lambda_s / (\varepsilon \mu)$. -/
def queueDutyThreshold (ρmax lamS ε μ : ℝ) : ℝ :=
  ρmax * lamS / (ε * μ)

lemma queueDutyThreshold_def (ρmax lamS ε μ : ℝ) :
    queueDutyThreshold ρmax lamS ε μ = ρmax * lamS / (ε * μ) := by rfl

@[simp, grind =]
lemma queueDutyThreshold_zero_rho (lamS ε μ : ℝ) : queueDutyThreshold 0 lamS ε μ = 0 := by
  simp [queueDutyThreshold_def]

/-- Deterministic WCRT duty-cycle threshold
$\delta_{\mathrm{wcrt}} = \max_{k \in \mathcal{K}} \max\{1 - (D_k - B_k^{(0)}) / V_{\max}, 0\}$. -/
def wcrtDutyThreshold {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax : ℝ) (prio : ι → ℕ)
    (C D : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    max 0 (1 - (D k - wcrtBaseline prio C k) / Vmax)

lemma wcrtDutyThreshold_def {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax : ℝ) (prio : ι → ℕ)
    (C D : ι → ℝ) :
    wcrtDutyThreshold Vmax prio C D =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        max 0 (1 - (D k - wcrtBaseline prio C k) / Vmax) := by rfl

/-- Minimum safe receiver duty cycle
$\delta_{\mathrm{safe}} = \max(\delta_{\mathrm{wcrt}}, \alpha \delta_{\mathrm{queue}})$. -/
def safeDutyThreshold {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax ρmax lamS ε μ α : ℝ)
    (prio : ι → ℕ) (C D : ι → ℝ) : ℝ :=
  max (wcrtDutyThreshold Vmax prio C D) (α * queueDutyThreshold ρmax lamS ε μ)

lemma safeDutyThreshold_def {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax ρmax lamS ε μ α : ℝ)
    (prio : ι → ℕ) (C D : ι → ℝ) :
    safeDutyThreshold Vmax ρmax lamS ε μ α prio C D =
      max (wcrtDutyThreshold Vmax prio C D) (α * queueDutyThreshold ρmax lamS ε μ) := by rfl

/-- Maximum queue-safe activity factor $\rho_{\mathrm{safe}}(\delta) =
\delta \varepsilon \mu / (\alpha \lambda_s)$ dual to $\delta \ge \alpha \delta_{\mathrm{queue}}$. -/
def rhoSafe (δ α ε μ lamS : ℝ) : ℝ :=
  δ * ε * μ / (α * lamS)

lemma rhoSafe_def (δ α ε μ lamS : ℝ) : rhoSafe δ α ε μ lamS = δ * ε * μ / (α * lamS) := by rfl

@[simp, grind =]
lemma rhoSafe_zero_delta (α ε μ lamS : ℝ) : rhoSafe 0 α ε μ lamS = 0 := by
  simp [rhoSafe_def]

end AsymptoticsAndThresholds

end Papers.arxiv_2603_26628

end
