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

public import PaperLib.Probability.Queueing.LightTrafficLindley
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2603_26628.Metric

/-!
# Multi-Class Intermittent-Gateway $M/G/1$ Queueing Model and Light-Traffic Bounds

Constructs the multi-class intermittent-gateway $M/G/1$ priority queueing carrier for Section IV
of `arXiv:2603.26628v1` and establishes the light-traffic queueing-delay and deadline-miss
asymptotics:

1. **Markov deadline-miss bound** (`measureReal_responseTime_gt_le`):
   $\mathbb{P}(D < V + W + S) \le \mathbb{E}[W] / (D - (V_{\max}(1 - \delta) + C))$.
2. **Multi-class intermittent-gateway $M/G/1$ space** (`gatewayMeasure`): product probability
   measure on `GatewaySpace ι` coupling uniform arrival phase on $(0, V_{\max}]$,
   priority-filtered stationary Lindley waiting laws `mg1StationaryWaitLaw` under stretched
   service `stretchedServiceLaw`, and Borel per-class service distributions $\mu_{S,k}$ on
   $[0, C_k]$ (`map_gatewayServiceTime_eq`).
3. **Light-traffic $O(\varrho(\rho))$ scaling and deadline reliability**:
   $\mathbb{E}[W_k^{(q)}(\rho)] = O(\varrho(\rho))$
   (`isBigO_gatewayExpectedQueueDelay_utilization`), $\mathbb{E}[W_k^{(q)}(\rho)] \to 0$
   (`tendsto_gatewayExpectedQueueDelay_zero`), $\mathbb{P}_\rho(T_k(\rho) > D_k) \to 0$
   (`tendsto_gatewayDeadlineMiss_zero`), and $\mathrm{SPDP}_k(\rho) \to \Gamma_k$
   (`tendsto_gatewaySpdp_gamma`).

## Main declarations

- `Papers.arxiv_2603_26628.measureReal_responseTime_gt_le`,
  `Papers.arxiv_2603_26628.stretchedServiceLaw`,
  `Papers.arxiv_2603_26628.mg1StationaryWaitLaw`,
  `Papers.arxiv_2603_26628.GatewaySpace`,
  `Papers.arxiv_2603_26628.gatewayMeasure`,
  `Papers.arxiv_2603_26628.gatewayActDelay`,
  `Papers.arxiv_2603_26628.gatewayQueueDelay`,
  `Papers.arxiv_2603_26628.gatewayServiceTime`,
  `Papers.arxiv_2603_26628.gatewayExpectedQueueDelay`,
  `Papers.arxiv_2603_26628.map_gatewayServiceTime_eq`.
- `Papers.arxiv_2603_26628.isBigO_gatewayExpectedQueueDelay_utilization`,
  `Papers.arxiv_2603_26628.tendsto_gatewayExpectedQueueDelay_zero`,
  `Papers.arxiv_2603_26628.tendsto_gatewayDeadlineMiss_zero`,
  `Papers.arxiv_2603_26628.tendsto_gatewaySpdp_gamma`.

## Source correspondence

- Section IV (Equations (19)–(22) and (26)–(28)) of `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace Papers.arxiv_2603_26628

/-! ### 1. Markov Deadline-Miss Bound and Multi-Class Gateway Measure -/

section GatewayCarrier

/-- Markov's inequality for total response time $T = V + W + S$: whenever
$0 \le V \le V_{\max}(1 - \delta)$, $0 \le S \le C$, $0 \le W$, and deterministic slack
$V_{\max}(1 - \delta) + C < D$ holds,
$\mathbb{P}(D < T) \le \mathbb{E}[W] / (D - (V_{\max}(1 - \delta) + C))$. -/
theorem measureReal_responseTime_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V W S : Ω → ℝ} {Vmax δ C D : ℝ}
    (hV : ∀ ω, 0 ≤ V ω ∧ V ω ≤ Vmax * (1 - δ))
    (hS : ∀ ω, 0 ≤ S ω ∧ S ω ≤ C)
    (hW : ∀ ω, 0 ≤ W ω)
    (hMeas : Measurable (responseTime V W S))
    (hInt : Integrable W P)
    (hD : Vmax * (1 - δ) + C < D) :
    P.real {ω | D < responseTime V W S ω} ≤ (∫ ω, W ω ∂P) / (D - (Vmax * (1 - δ) + C)) := by
  let s : Set Ω := {ω | D < responseTime V W S ω}
  let ε : ℝ := D - (Vmax * (1 - δ) + C)
  have hε : 0 < ε := sub_pos.mpr hD
  have hs : MeasurableSet s := measurableSet_lt measurable_const hMeas
  have hle : ∀ ω, s.indicator (fun _ ↦ ε) ω ≤ W ω := fun ω ↦ by
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      have hω' : D < V ω + W ω + S ω := by
        simpa only [s, Set.mem_ofPred_eq, responseTime_def] using hω
      dsimp only [ε]
      linarith [(hV ω).2, (hS ω).2]
    · rw [Set.indicator_of_notMem hω]
      exact hW ω
  have hmul : ε * P.real s ≤ ∫ ω, W ω ∂P := by
    calc ε * P.real s = P.real s • ε := by rw [smul_eq_mul, mul_comm]
      _ = ∫ ω, s.indicator (fun _ ↦ ε) ω ∂P := (integral_indicator_const ε hs).symm
      _ ≤ ∫ ω, W ω ∂P := integral_mono ((integrable_const ε).indicator hs) hInt hle
  exact (le_div_iff₀' hε).mpr hmul

/-- Effective service-time distribution $\mu_S$ stretched by duty cycle $1 / \delta$ under
effective service rate $\mu_{\mathrm{eff}} = \mu \delta$. -/
def stretchedServiceLaw (μS : Measure ℝ) (δ : ℝ) : Measure ℝ :=
  μS.map (fun s : ℝ ↦ s / δ)

lemma stretchedServiceLaw_def (μS : Measure ℝ) (δ : ℝ) :
    stretchedServiceLaw μS δ = μS.map (fun s : ℝ ↦ s / δ) := by rfl

/-- `stretchedServiceLaw μS δ` is a probability measure whenever `μS` is a probability measure. -/
instance instIsProbabilityMeasureStretchedServiceLaw (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (δ : ℝ) : IsProbabilityMeasure (stretchedServiceLaw μS δ) :=
  ⟨by rw [stretchedServiceLaw_def, Measure.map_apply (by fun_prop) .univ]; simp⟩

/-- Stationary $M/G/1$ Lindley waiting-time distribution at arrival rate `rate` (equal to
`Measure.dirac 0` when `rate ≤ 0`, i.e. when no interfering traffic arrives). -/
def mg1StationaryWaitLaw (μEff : Measure ℝ) (rate : ℝ) : Measure ℝ :=
  if 0 < rate then lindleyStationaryMeasure (mg1IncrementMeasure μEff rate)
  else Measure.dirac 0

lemma mg1StationaryWaitLaw_def (μEff : Measure ℝ) (rate : ℝ) :
    mg1StationaryWaitLaw μEff rate =
      if 0 < rate then lindleyStationaryMeasure (mg1IncrementMeasure μEff rate)
      else Measure.dirac 0 := by rfl

/-- `mg1StationaryWaitLaw μEff rate` is a probability measure for every `rate : ℝ` whenever
`μEff` is a probability measure. -/
instance instIsProbabilityMeasureMg1StationaryWaitLaw (μEff : Measure ℝ)
    [IsProbabilityMeasure μEff] (rate : ℝ) :
    IsProbabilityMeasure (mg1StationaryWaitLaw μEff rate) := by
  rw [mg1StationaryWaitLaw_def]
  split_ifs with hr
  · have _ := isProbabilityMeasure_mg1IncrementMeasure μEff hr
    infer_instance
  · infer_instance

/-- Canonical sample space $\mathbb{R} \times ((\iota \to \mathbb{R}) \times (\iota \to
\mathbb{R}))$ for a multi-class intermittent-gateway queueing system: arrival phase, per-class
stationary queueing waits, and per-class packet service times. -/
abbrev GatewaySpace (ι : Type*) : Type _ := ℝ × (ι → ℝ) × (ι → ℝ)

/-- Joint product probability measure on `GatewaySpace ι` coupling uniform arrival phase on
$(0, V_{\max}]$, priority-filtered stationary $M/G/1$ waiting laws, and per-class service-time
laws $\mu_{S,k}$. -/
def gatewayMeasure {ι : Type*} [Fintype ι] (Vmax δ : ℝ) (prio : ι → ℕ) (μS : ι → Measure ℝ)
    (lam : ι → ℝ → ℝ) (ρ : ℝ) : Measure (GatewaySpace ι) :=
  (TauCeti.Probability.uniformMeasure 0 Vmax).prod
    ((Measure.pi fun k ↦
        mg1StationaryWaitLaw (stretchedServiceLaw (μS k) δ) (cumulPriorityRate prio lam k ρ)).prod
      (Measure.pi μS))

lemma gatewayMeasure_def {ι : Type*} [Fintype ι] (Vmax δ : ℝ) (prio : ι → ℕ) (μS : ι → Measure ℝ)
    (lam : ι → ℝ → ℝ) (ρ : ℝ) :
    gatewayMeasure Vmax δ prio μS lam ρ =
      (TauCeti.Probability.uniformMeasure 0 Vmax).prod
        ((Measure.pi fun k ↦
            mg1StationaryWaitLaw (stretchedServiceLaw (μS k) δ)
              (cumulPriorityRate prio lam k ρ)).prod
          (Measure.pi μS)) := by rfl

/-- `gatewayMeasure` is a probability measure whenever $V_{\max} > 0$ and each $\mu_{S,k}$ is a
probability measure. -/
theorem isProbabilityMeasure_gatewayMeasure {ι : Type*} [Fintype ι] {Vmax : ℝ} (hV : 0 < Vmax)
    (δ : ℝ) (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (μS k)]
    (lam : ι → ℝ → ℝ) (ρ : ℝ) :
    IsProbabilityMeasure (gatewayMeasure Vmax δ prio μS lam ρ) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hV
  rw [gatewayMeasure_def]
  infer_instance

/-- Arrival activation latency $V(\delta)(\omega)$ on `GatewaySpace ι`. -/
def gatewayActDelay {ι : Type*} (Vmax δ : ℝ) (ω : GatewaySpace ι) : ℝ :=
  periodicActivationDelay Vmax δ ω.1

lemma gatewayActDelay_def {ι : Type*} (Vmax δ : ℝ) (ω : GatewaySpace ι) :
    gatewayActDelay Vmax δ ω = periodicActivationDelay Vmax δ ω.1 := by rfl

/-- Class-$k$ queueing delay $W_k^{(q)}(\omega)$ on `GatewaySpace ι`. -/
def gatewayQueueDelay {ι : Type*} (k : ι) (ω : GatewaySpace ι) : ℝ :=
  max 0 (ω.2.1 k)

lemma gatewayQueueDelay_def {ι : Type*} (k : ι) (ω : GatewaySpace ι) :
    gatewayQueueDelay k ω = max 0 (ω.2.1 k) := by rfl

/-- Class-$k$ packet service duration $S_k(\omega) \in [0, C_k]$ on `GatewaySpace ι`. -/
def gatewayServiceTime {ι : Type*} (C : ι → ℝ) (k : ι) (ω : GatewaySpace ι) : ℝ :=
  max 0 (min (C k) (ω.2.2 k))

lemma gatewayServiceTime_def {ι : Type*} (C : ι → ℝ) (k : ι) (ω : GatewaySpace ι) :
    gatewayServiceTime C k ω = max 0 (min (C k) (ω.2.2 k)) := by rfl

/-- Expected class-$k$ queueing delay $\mathbb{E}[W_k^{(q)}(\rho)]$ under `gatewayMeasure`. -/
def gatewayExpectedQueueDelay {ι : Type*} [Fintype ι] (Vmax δ : ℝ) (prio : ι → ℕ)
    (μS : ι → Measure ℝ) (lam : ι → ℝ → ℝ) (k : ι) (ρ : ℝ) : ℝ :=
  ∫ ω, gatewayQueueDelay k ω ∂(gatewayMeasure Vmax δ prio μS lam ρ)

lemma gatewayExpectedQueueDelay_def {ι : Type*} [Fintype ι] (Vmax δ : ℝ) (prio : ι → ℕ)
    (μS : ι → Measure ℝ) (lam : ι → ℝ → ℝ) (k : ι) (ρ : ℝ) :
    gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ =
      ∫ ω, gatewayQueueDelay k ω ∂(gatewayMeasure Vmax δ prio μS lam ρ) := by rfl

private lemma measurePreserving_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ :=
  ⟨measurable_fst, Measure.ext fun s hs ↦ by
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext p; simp
    rw [Measure.map_apply measurable_fst hs, hpre, Measure.prod_prod, measure_univ, mul_one]⟩

private lemma measurePreserving_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν :=
  ⟨measurable_snd, Measure.ext fun s hs ↦ by
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set α) ×ˢ s := by ext p; simp
    rw [Measure.map_apply measurable_snd hs, hpre, Measure.prod_prod, measure_univ, one_mul]⟩

/-- When $\mu_{S,k}$ is supported a.e. on $[0, C_k]$ and $V_{\max} > 0$, the pushforward law of
`gatewayServiceTime C k` under `gatewayMeasure` equals $\mu_{S,k}$. -/
theorem map_gatewayServiceTime_eq {ι : Type*} [Fintype ι] {Vmax : ℝ} (hV : 0 < Vmax)
    (δ : ℝ) (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    (lam : ι → ℝ → ℝ) (ρ : ℝ) {C : ι → ℝ} (k : ι)
    (hS : ∀ᵐ s ∂(μS k), 0 ≤ s ∧ s ≤ C k) :
    (gatewayMeasure Vmax δ prio μS lam ρ).map (gatewayServiceTime C k) = μS k := by
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hV
  have hmp1 : MeasurePreserving (fun ω : GatewaySpace ι ↦ ω.2.2 k)
      (gatewayMeasure Vmax δ prio μS lam ρ) (μS k) := by
    rw [gatewayMeasure_def]
    exact (measurePreserving_eval (μ := μS) k).comp
      ((measurePreserving_prod_snd _ _).comp (measurePreserving_prod_snd _ _))
  have hclamp : (fun s : ℝ ↦ max 0 (min (C k) s)) =ᵐ[μS k] id :=
    hS.mono fun s hs ↦ by dsimp only; rw [min_eq_right hs.2, max_eq_right hs.1]; rfl
  have hmeas_proj : Measurable (fun ω : GatewaySpace ι ↦ ω.2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hmeas_clamp : Measurable (fun s : ℝ ↦ max 0 (min (C k) s)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hcomp : gatewayServiceTime C k = (fun s : ℝ ↦ max 0 (min (C k) s)) ∘
      (fun ω : GatewaySpace ι ↦ ω.2.2 k) := by
    ext ω; rfl
  rw [hcomp, ← Measure.map_map hmeas_clamp hmeas_proj, hmp1.map_eq, Measure.map_congr hclamp,
    Measure.map_id]

end GatewayCarrier

/-! ### 2. Light-Traffic $O(\varrho(\rho))$ Queueing Scaling and Deadline Reliability -/

section LightTrafficQueueing

private lemma ae_mem_Icc_stretchedServiceLaw {μ : Measure ℝ} {C δ : ℝ}
    (hS : ∀ᵐ s ∂μ, 0 ≤ s ∧ s ≤ C) (hδ : 0 < δ) :
    ∀ᵐ u ∂(stretchedServiceLaw μ δ), 0 ≤ u ∧ u ≤ C / δ := by
  have hset : MeasurableSet {u : ℝ | 0 ≤ u ∧ u ≤ C / δ} :=
    (measurableSet_Ici (a := (0 : ℝ))).inter (measurableSet_Iic (a := C / δ))
  rw [stretchedServiceLaw_def, ae_map_iff (p := fun u : ℝ ↦ 0 ≤ u ∧ u ≤ C / δ)
      (by fun_prop) hset]
  exact hS.mono fun s hs ↦ ⟨div_nonneg hs.1 hδ.le, div_le_div_of_nonneg_right hs.2 hδ.le⟩

private lemma ae_nonneg_lindleyStationaryMeasure (μZ : Measure ℝ) :
    ∀ᵐ w ∂(lindleyStationaryMeasure μZ), (0 : ℝ) ≤ w := by
  rw [ae_iff, show {w : ℝ | ¬ (0 : ℝ) ≤ w} = Set.Iio 0 by ext w; simp,
    lindleyStationaryMeasure_Iio_zero]

private lemma ae_nonneg_mg1StationaryWaitLaw (μEff : Measure ℝ)
    (rate : ℝ) : ∀ᵐ w ∂(mg1StationaryWaitLaw μEff rate), (0 : ℝ) ≤ w := by
  rw [mg1StationaryWaitLaw_def]
  split_ifs with hr
  · exact ae_nonneg_lindleyStationaryMeasure _
  · simp [Filter.Eventually, ae_dirac_eq]

private lemma integrable_max_zero_mg1StationaryWaitLaw {μEff : Measure ℝ}
    [IsProbabilityMeasure μEff] {Ceff rate : ℝ} (hS : ∀ᵐ u ∂μEff, 0 ≤ u ∧ u ≤ Ceff)
    (hrate : rate ≤ 1 / (2 * Real.exp Ceff)) :
    Integrable (fun w : ℝ ↦ max 0 w) (mg1StationaryWaitLaw μEff rate) := by
  rw [mg1StationaryWaitLaw_def]
  split_ifs with hr
  · have hlt : Real.exp (1 * Ceff) * (rate / (rate + 1)) < 1 := by
      have hmul : Real.exp Ceff * rate ≤ 1 / 2 := by
        calc Real.exp Ceff * rate ≤ Real.exp Ceff * (1 / (2 * Real.exp Ceff)) :=
              mul_le_mul_of_nonneg_left hrate (Real.exp_pos Ceff).le
          _ = 1 / 2 := by field_simp [(Real.exp_pos Ceff).ne']
      rw [one_mul, mul_div_assoc', div_lt_one (by linarith)]
      linarith
    have hint := integrable_id_lindleyStationaryMeasure_mg1 hS zero_lt_one hr hlt
    have hae : (fun w : ℝ ↦ max 0 w) =ᵐ[lindleyStationaryMeasure (mg1IncrementMeasure μEff rate)]
        id :=
      (ae_nonneg_lindleyStationaryMeasure _).mono fun w hw ↦ max_eq_right hw
    exact hint.congr hae.symm
  · exact integrable_dirac (by simp)

private lemma integral_max_zero_mg1StationaryWaitLaw_le {μEff : Measure ℝ}
    [IsProbabilityMeasure μEff] {Ceff rate : ℝ} (hS : ∀ᵐ u ∂μEff, 0 ≤ u ∧ u ≤ Ceff)
    (hr0 : 0 ≤ rate) (hrate : rate ≤ 1 / (2 * Real.exp Ceff)) :
    ∫ w, max 0 w ∂(mg1StationaryWaitLaw μEff rate) ≤ (2 * Real.exp Ceff) * rate := by
  have hae : (fun w : ℝ ↦ max 0 w) =ᵐ[mg1StationaryWaitLaw μEff rate] (fun w : ℝ ↦ w) :=
    (ae_nonneg_mg1StationaryWaitLaw μEff rate).mono fun w hw ↦ max_eq_right hw
  rw [integral_congr_ae hae, mg1StationaryWaitLaw_def]
  split_ifs with hr
  · simpa only [one_mul, one_pow, div_one] using
      integral_id_lindleyStationaryMeasure_mg1_le_mul hS zero_lt_one hr
        (by simpa only [one_mul, one_div] using hrate)
  · have hzero : rate = 0 := le_antisymm (not_lt.mp hr) hr0
    subst hzero
    simp

private lemma measurePreserving_wait_proj {ι : Type*} [Fintype ι] {Vmax : ℝ} (hV : 0 < Vmax)
    (δ : ℝ) (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    (lam : ι → ℝ → ℝ) (k : ι) (ρ : ℝ) :
    MeasurePreserving (fun ω : GatewaySpace ι ↦ ω.2.1 k)
      (gatewayMeasure Vmax δ prio μS lam ρ)
      (mg1StationaryWaitLaw (stretchedServiceLaw (μS k) δ) (cumulPriorityRate prio lam k ρ)) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hV
  let ν : ι → Measure ℝ := fun j ↦
    mg1StationaryWaitLaw (stretchedServiceLaw (μS j) δ) (cumulPriorityRate prio lam j ρ)
  rw [gatewayMeasure_def]
  exact (measurePreserving_eval (μ := ν) k).comp
    ((measurePreserving_prod_fst _ _).comp (measurePreserving_prod_snd _ _))

private lemma gatewayExpectedQueueDelay_eq_single {ι : Type*} [Fintype ι] {Vmax : ℝ}
    (hV : 0 < Vmax) (δ : ℝ) (prio : ι → ℕ) (μS : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μS j)] (lam : ι → ℝ → ℝ) (k : ι) (ρ : ℝ) :
    gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ =
      ∫ w, max 0 w ∂(mg1StationaryWaitLaw (stretchedServiceLaw (μS k) δ)
        (cumulPriorityRate prio lam k ρ)) := by
  have hmp := measurePreserving_wait_proj hV δ prio μS lam k ρ
  have hmeas_g : AEStronglyMeasurable (fun w : ℝ ↦ max 0 w)
      ((gatewayMeasure Vmax δ prio μS lam ρ).map (fun ω : GatewaySpace ι ↦ ω.2.1 k)) :=
    (measurable_const.max measurable_id).aestronglyMeasurable
  calc gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ
      = ∫ ω, (fun w : ℝ ↦ max 0 w) (ω.2.1 k) ∂(gatewayMeasure Vmax δ prio μS lam ρ) := by
          simp_rw [gatewayExpectedQueueDelay_def, gatewayQueueDelay_def]
    _ = ∫ w, max 0 w ∂((gatewayMeasure Vmax δ prio μS lam ρ).map (fun ω ↦ ω.2.1 k)) :=
          (integral_map hmp.measurable.aemeasurable hmeas_g).symm
    _ = ∫ w, max 0 w ∂(mg1StationaryWaitLaw (stretchedServiceLaw (μS k) δ)
          (cumulPriorityRate prio lam k ρ)) := by rw [hmp.map_eq]

private lemma cumulPriorityRate_bounds {ι : Type*} [Fintype ι] (prio : ι → ℕ)
    {lam : ι → ℝ → ℝ} {ρ : ℝ} (hlam : ∀ i, 0 ≤ lam i ρ) (k : ι) :
    0 ≤ cumulPriorityRate prio lam k ρ ∧
      cumulPriorityRate prio lam k ρ ≤ aggArrivalRate lam ρ := by
  rw [cumulPriorityRate_def, aggArrivalRate_def]
  exact ⟨Finset.sum_nonneg fun i _ ↦ hlam i, Finset.sum_le_univ_sum_of_nonneg hlam⟩

/-- **Light-traffic $O(\varrho(\rho))$ scaling**: on `gatewayMeasure`, whenever $V_{\max}, \mu,
\delta > 0$, service times satisfy $0 \le S_k \le C_k$ a.e., arrival rates are nonnegative near
$0^+$, and utilization vanishes ($\varrho(\rho) \to 0$), the expected queueing delay satisfies
$\mathbb{E}[W_k^{(q)}(\rho)] = O(\varrho(\rho))$ as $\rho \to 0^+$. -/
theorem isBigO_gatewayExpectedQueueDelay_utilization {ι : Type*} [Fintype ι]
    {Vmax μ δ : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ) (hδ : 0 < δ) (prio : ι → ℕ)
    (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)] {C : ι → ℝ}
    (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) {lam : ι → ℝ → ℝ}
    (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ι) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (gatewayExpectedQueueDelay Vmax δ prio μS lam k)
      (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) := by
  let Ceff : ℝ := C k / δ
  have hμδ : 0 < μ * δ := mul_pos hμ hδ
  have hthresh : 0 < 1 / (2 * Real.exp Ceff * (μ * δ)) := by positivity
  refine Asymptotics.IsBigO.of_bound (2 * Real.exp Ceff * (μ * δ)) ?_
  filter_upwards [hlam, hUtil.eventually (Iic_mem_nhds hthresh)] with ρ hlamρ huρ
  have hagg_nn : 0 ≤ aggArrivalRate lam ρ := by
    rw [aggArrivalRate_def]
    exact Finset.sum_nonneg fun i _ ↦ hlamρ i
  have hu_nn : 0 ≤ utilization (aggArrivalRate lam ρ) μ δ := by
    rw [utilization_def, effServiceRate_def]
    exact div_nonneg hagg_nn hμδ.le
  obtain ⟨hc_nn, hc_le⟩ := cumulPriorityRate_bounds prio hlamρ k
  have hagg_eq : aggArrivalRate lam ρ = (μ * δ) * utilization (aggArrivalRate lam ρ) μ δ := by
    rw [utilization_def, effServiceRate_def, mul_div_cancel₀ _ hμδ.ne']
  have hrate_le : cumulPriorityRate prio lam k ρ ≤ 1 / (2 * Real.exp Ceff) := by
    calc cumulPriorityRate prio lam k ρ ≤ aggArrivalRate lam ρ := hc_le
      _ = (μ * δ) * utilization (aggArrivalRate lam ρ) μ δ := hagg_eq
      _ ≤ (μ * δ) * (1 / (2 * Real.exp Ceff * (μ * δ))) :=
          mul_le_mul_of_nonneg_left huρ hμδ.le
      _ = 1 / (2 * Real.exp Ceff) := by field_simp [hμδ.ne', (Real.exp_pos Ceff).ne']
  have hwait_nn : 0 ≤ gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ := by
    rw [gatewayExpectedQueueDelay_def]
    exact integral_nonneg fun ω ↦ by rw [gatewayQueueDelay_def]; exact le_max_left 0 _
  have hwait_le : gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ ≤
      (2 * Real.exp Ceff * (μ * δ)) * utilization (aggArrivalRate lam ρ) μ δ := by
    rw [gatewayExpectedQueueDelay_eq_single hV]
    calc ∫ w, max 0 w ∂(mg1StationaryWaitLaw (stretchedServiceLaw (μS k) δ)
            (cumulPriorityRate prio lam k ρ))
        ≤ (2 * Real.exp Ceff) * cumulPriorityRate prio lam k ρ :=
          integral_max_zero_mg1StationaryWaitLaw_le
            (ae_mem_Icc_stretchedServiceLaw (hS k) hδ) hc_nn hrate_le
      _ ≤ (2 * Real.exp Ceff) * aggArrivalRate lam ρ :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = (2 * Real.exp Ceff * (μ * δ)) * utilization (aggArrivalRate lam ρ) μ δ := by
          conv_lhs => rw [hagg_eq]
          ring
  rw [Real.norm_of_nonneg hwait_nn, Real.norm_of_nonneg hu_nn]
  exact hwait_le

/-- **Light-traffic vanishing queueing delay**: if $\varrho(\rho) \to 0$ as $\rho \to 0^+$, then
$\mathbb{E}[W_k^{(q)}(\rho)] \to 0$ as $\rho \to 0^+$. -/
theorem tendsto_gatewayExpectedQueueDelay_zero {ι : Type*} [Fintype ι]
    {Vmax μ δ : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ) (hδ : 0 < δ) (prio : ι → ℕ)
    (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)] {C : ι → ℝ}
    (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) {lam : ι → ℝ → ℝ}
    (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ι) :
    Tendsto (gatewayExpectedQueueDelay Vmax δ prio μS lam k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isBigO_gatewayExpectedQueueDelay_utilization hV hμ hδ prio μS hS hlam hUtil k).trans_tendsto
    hUtil

private lemma eventually_integrable_gatewayQueueDelay {ι : Type*} [Fintype ι]
    {Vmax μ δ : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ) (hδ : 0 < δ) (prio : ι → ℕ)
    (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)] {C : ι → ℝ}
    (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) {lam : ι → ℝ → ℝ}
    (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ι) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Integrable (gatewayQueueDelay k) (gatewayMeasure Vmax δ prio μS lam ρ) := by
  let Ceff : ℝ := C k / δ
  have hμδ : 0 < μ * δ := mul_pos hμ hδ
  have hthresh : 0 < 1 / (2 * Real.exp Ceff * (μ * δ)) := by positivity
  filter_upwards [hlam, hUtil.eventually (Iic_mem_nhds hthresh)] with ρ hlamρ huρ
  obtain ⟨_, hc_le⟩ := cumulPriorityRate_bounds prio hlamρ k
  have hagg_eq : aggArrivalRate lam ρ = (μ * δ) * utilization (aggArrivalRate lam ρ) μ δ := by
    rw [utilization_def, effServiceRate_def, mul_div_cancel₀ _ hμδ.ne']
  have hrate_le : cumulPriorityRate prio lam k ρ ≤ 1 / (2 * Real.exp Ceff) := by
    calc cumulPriorityRate prio lam k ρ ≤ aggArrivalRate lam ρ := hc_le
      _ = (μ * δ) * utilization (aggArrivalRate lam ρ) μ δ := hagg_eq
      _ ≤ (μ * δ) * (1 / (2 * Real.exp Ceff * (μ * δ))) :=
          mul_le_mul_of_nonneg_left huρ hμδ.le
      _ = 1 / (2 * Real.exp Ceff) := by field_simp [hμδ.ne', (Real.exp_pos Ceff).ne']
  have hmp := measurePreserving_wait_proj hV δ prio μS lam k ρ
  have hint1 := integrable_max_zero_mg1StationaryWaitLaw
    (ae_mem_Icc_stretchedServiceLaw (hS k) hδ) hrate_le
  have hcomp : gatewayQueueDelay k = (fun w : ℝ ↦ max 0 w) ∘ (fun ω : GatewaySpace ι ↦ ω.2.1 k) :=
    by ext ω; rfl
  rw [hcomp]
  exact hmp.integrable_comp_of_integrable hint1

/-- **Vanishing light-traffic deadline-miss probability**: under deterministic slack
$D_k > V_{\max}(1 - \delta) + C_k$ and $\varrho(\rho) \to 0$,
$\mathbb{P}_\rho(T_k(\rho) > D_k) \to 0$ as $\rho \to 0^+$. -/
theorem tendsto_gatewayDeadlineMiss_zero {ι : Type*} [Fintype ι]
    {Vmax μ δ : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    {lam : ι → ℝ → ℝ} (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ι) (hD : Vmax * (1 - δ) + C k < D k) :
    Tendsto
      (fun ρ ↦ (gatewayMeasure Vmax δ prio μS lam ρ).real
        {ω | D k < responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
          (gatewayServiceTime C k) ω})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hLim := tendsto_gatewayExpectedQueueDelay_zero hV hμ hδ₀ prio μS hS hlam hUtil k
  have hhi : Tendsto
      (fun ρ ↦ gatewayExpectedQueueDelay Vmax δ prio μS lam k ρ /
        (D k - (Vmax * (1 - δ) + C k)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hLim.div_const (D k - (Vmax * (1 - δ) + C k))
  have hInt := eventually_integrable_gatewayQueueDelay hV hμ hδ₀ prio μS hS hlam hUtil k
  have hMeas : Measurable (responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
      (gatewayServiceTime C k)) := by
    have heq : responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
        (gatewayServiceTime C k) = fun ω : GatewaySpace ι ↦
        periodicActivationDelay Vmax δ ω.1 + max 0 (ω.2.1 k) + max 0 (min (C k) (ω.2.2 k)) := by
      ext ω
      simp [responseTime_def, gatewayActDelay_def, gatewayQueueDelay_def, gatewayServiceTime_def]
    rw [heq]
    exact ((measurable_periodicActivationDelay Vmax δ).comp measurable_fst).add
      (measurable_const.max ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))
      |>.add (measurable_const.max (measurable_const.min
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hInt] with ρ hIntρ
  have _ := isProbabilityMeasure_gatewayMeasure hV δ prio μS lam ρ
  rw [gatewayExpectedQueueDelay_def]
  exact measureReal_responseTime_gt_le
    (fun ω ↦ by
      rw [gatewayActDelay_def]
      exact ⟨periodicActivationDelay_nonneg hV.le δ ω.1,
        periodicActivationDelay_le hV.le hδ₁ ω.1⟩)
    (fun ω ↦ by
      rw [gatewayServiceTime_def]
      exact ⟨le_max_left 0 _, max_le (hC k) (min_le_left _ _)⟩)
    (fun ω ↦ by rw [gatewayQueueDelay_def]; exact le_max_left 0 _)
    hMeas hIntρ hD

/-- Under deterministic slack $D_k > V_{\max}(1 - \delta) + C_k$ and $\varrho(\rho) \to 0$,
$\mathrm{SPDP}_k(\rho) \to \Gamma_k$ as $\rho \to 0^+$. -/
theorem tendsto_gatewaySpdp_gamma {ι : Type*} [Fintype ι]
    {Vmax μ δ : ℝ} (hV : 0 < Vmax) (hμ : 0 < μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (prio : ι → ℕ) (μS : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μS j)]
    {C D Γ : ι → ℝ} (hS : ∀ j, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j) (hC : ∀ j, 0 ≤ C j)
    {lam : ι → ℝ → ℝ} (hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ)
    (hUtil : Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ι) (hD : Vmax * (1 - δ) + C k < D k) :
    Tendsto
      (fun ρ ↦ spdp (gatewayMeasure Vmax δ prio μS lam ρ)
        (responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k) (gatewayServiceTime C k))
        (D k) (Γ k))
      (𝓝[>] (0 : ℝ)) (𝓝 (Γ k)) := by
  have hp := tendsto_gatewayDeadlineMiss_zero hV hμ hδ₀ hδ₁ prio μS hS hC hlam hUtil k hD
  have hsp : Tendsto
      (fun ρ ↦ (1 - (gatewayMeasure Vmax δ prio μS lam ρ).real
        {ω | D k < responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
          (gatewayServiceTime C k) ω}) * Γ k)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0) * Γ k)) :=
    (tendsto_const_nhds.sub hp).mul_const (Γ k)
  simpa [spdp_def] using hsp

end LightTrafficQueueing

end Papers.arxiv_2603_26628

end
