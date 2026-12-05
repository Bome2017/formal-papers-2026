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

public import Papers.arxiv_2603_26628.Feasibility

/-!
# Numerical Parameters, Threshold Evaluations, and Phase-Diagram Checks

Formalizes the concrete numerical setting and evaluations of Section V (together with the
feasibility boundaries depicted in Figs. 2–6) of `arXiv:2603.26628v1`:

1. **System parameters and mixed-criticality profiles**: worst-case service requirements
   $C_M = 0.20, C_{SC} = 0.15, C_{FC} = 0.12, C_S = 0.10$\,ms, deadlines
   $D_M = 80, D_{SC} = 20, D_{FC} = 8, D_S = 5$\,ms, $V_{\max} = 1.5$\,ms,
   $\mathrm{SFRT}^* = 6$\,ms, weights $(w_1, w_2, w_3) = (0.34, 0.33, 0.33)$,
   $\lambda_s = 120\,\mathrm{s}^{-1}$, $\mu = 10^3\,\mathrm{s}^{-1}$, $\rho_{\max} = 0.28$,
   $\varepsilon = 0.2$, $\alpha = 1.37$, and the four traffic mixtures $\pi^{(A)}, \pi^{(B)},
   \pi^{(C)}, \pi^{(D)}$.
2. **Exact threshold evaluations**: baseline WCRTs $(0.10, 0.22, 0.37, 0.57)$\,ms,
   $\delta_{\mathrm{wcrt}} = 0$, $\delta_{\mathrm{queue}} = 0.168$, and
   $\delta_{\mathrm{safe}} = 0.23016$ (within $1.6 \times 10^{-4}$ of the rounded value $0.23$).
3. **Phase-diagram boundaries, monotonicity, and cliff behavior**: exact $\rho_{\mathrm{safe}}$
   duality identity, upper boundary $\rho_{\mathrm{safe}}(0.6) = 1$ at $\alpha = 1$, universal
   queue-stability clearance across all four traffic mixtures for $\delta \ge
   \delta_{\mathrm{safe}}$, strict duty-cycle monotonicity of the deterministic safety component,
   and deadline-cliff collapse of USAM when $\mathrm{SPDP}_k = 0$ while freshness stays positive.

## Main declarations

- `Papers.arxiv_2603_26628.numC`, `Papers.arxiv_2603_26628.numD`,
  `Papers.arxiv_2603_26628.numVmax`, `Papers.arxiv_2603_26628.numSfrtStar`,
  `Papers.arxiv_2603_26628.numW1`, `Papers.arxiv_2603_26628.numW2`,
  `Papers.arxiv_2603_26628.numW3`, `Papers.arxiv_2603_26628.numGamma`,
  `Papers.arxiv_2603_26628.numLamS`, `Papers.arxiv_2603_26628.numRhoMax`,
  `Papers.arxiv_2603_26628.numEps`, `Papers.arxiv_2603_26628.numMu`,
  `Papers.arxiv_2603_26628.numAlpha`.
- `Papers.arxiv_2603_26628.mixA`, `Papers.arxiv_2603_26628.mixB`,
  `Papers.arxiv_2603_26628.mixC`, `Papers.arxiv_2603_26628.mixD`,
  `Papers.arxiv_2603_26628.numParam_checks`, `Papers.arxiv_2603_26628.numMix_valid`.
- `Papers.arxiv_2603_26628.numWcrtBaseline_eval`,
  `Papers.arxiv_2603_26628.numWcrtDutyThreshold_eq_zero`,
  `Papers.arxiv_2603_26628.numQueueDutyThreshold_eq`,
  `Papers.arxiv_2603_26628.numSafeDutyThreshold_eq`,
  `Papers.arxiv_2603_26628.numSafeDutyThreshold_approx`,
  `Papers.arxiv_2603_26628.rhoSafe_mul_queueDutyThreshold`,
  `Papers.arxiv_2603_26628.numMix_feasible_utilization`,
  `Papers.arxiv_2603_26628.numPhaseDiagram_boundary_checks`,
  `Papers.arxiv_2603_26628.numSafetyComp_eval_and_strictMono`,
  `Papers.arxiv_2603_26628.numUsam_safety_cliff_collapse`.

## Source correspondence

- Section V (Numerical Evaluation) and Figs. 2–6 of `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2603_26628

/-! ### 1. Numerical Parameters and Traffic Mixtures -/

section Parameters

/-- Worst-case per-class service requirements $C_k$ (in ms): $C_M = 0.20$, $C_{SC} = 0.15$,
$C_{FC} = 0.12$, $C_S = 0.10$. -/
def numC : TrafficClass → ℝ
  | .M => 1 / 5
  | .SC => 3 / 20
  | .FC => 3 / 25
  | .S => 1 / 10

/-- Definitional unfolding of `numC`. -/
lemma numC_def (k : TrafficClass) :
    numC k = match k with | .M => 1 / 5 | .SC => 3 / 20 | .FC => 3 / 25 | .S => 1 / 10 := by
  cases k <;> rfl

@[simp, grind =] lemma numC_M : numC .M = 1 / 5 := by rfl
@[simp, grind =] lemma numC_SC : numC .SC = 3 / 20 := by rfl
@[simp, grind =] lemma numC_FC : numC .FC = 3 / 25 := by rfl
@[simp, grind =] lemma numC_S : numC .S = 1 / 10 := by rfl

/-- Per-class deadlines $D_k$ (in ms): $D_M = 80$, $D_{SC} = 20$, $D_{FC} = 8$, $D_S = 5$. -/
def numD : TrafficClass → ℝ
  | .M => 80
  | .SC => 20
  | .FC => 8
  | .S => 5

/-- Definitional unfolding of `numD`. -/
lemma numD_def (k : TrafficClass) :
    numD k = match k with | .M => 80 | .SC => 20 | .FC => 8 | .S => 5 := by
  cases k <;> rfl

@[simp, grind =] lemma numD_M : numD .M = 80 := by rfl
@[simp, grind =] lemma numD_SC : numD .SC = 20 := by rfl
@[simp, grind =] lemma numD_FC : numD .FC = 8 := by rfl
@[simp, grind =] lemma numD_S : numD .S = 5 := by rfl

/-- Maximum activation latency $V_{\max} = 1.5$\,ms. -/
def numVmax : ℝ := 3 / 2
/-- Reference Safety Functional Response Time $\mathrm{SFRT}^* = 6$\,ms. -/
def numSfrtStar : ℝ := 6
/-- Freshness weight $w_1 = 0.34$. -/
def numW1 : ℝ := 17 / 50
/-- Reliability weight $w_2 = 0.33$. -/
def numW2 : ℝ := 33 / 100
/-- Deterministic safety weight $w_3 = 0.33$. -/
def numW3 : ℝ := 33 / 100
/-- Unit residual safety factors $\Gamma_k = 1$ for all classes. -/
def numGamma : TrafficClass → ℝ := fun _ ↦ 1
/-- Per-unit arrival-rate scale $\lambda_s = 120\,\mathrm{s}^{-1}$. -/
def numLamS : ℝ := 120
/-- Maximum activity factor $\rho_{\max} = 0.28$. -/
def numRhoMax : ℝ := 7 / 25
/-- Queue-stability utilization margin $\varepsilon = 0.2$. -/
def numEps : ℝ := 1 / 5
/-- Receiver service rate $\mu = 10^3\,\mathrm{s}^{-1}$. -/
def numMu : ℝ := 1000
/-- Burstiness and channel-impairment design margin $\alpha = 1.37$. -/
def numAlpha : ℝ := 137 / 100

lemma numVmax_def : numVmax = 3 / 2 := by rfl
lemma numSfrtStar_def : numSfrtStar = 6 := by rfl
lemma numW1_def : numW1 = 17 / 50 := by rfl
lemma numW2_def : numW2 = 33 / 100 := by rfl
lemma numW3_def : numW3 = 33 / 100 := by rfl
lemma numGamma_def (k : TrafficClass) : numGamma k = 1 := by rfl
lemma numLamS_def : numLamS = 120 := by rfl
lemma numRhoMax_def : numRhoMax = 7 / 25 := by rfl
lemma numEps_def : numEps = 1 / 5 := by rfl
lemma numMu_def : numMu = 1000 := by rfl
lemma numAlpha_def : numAlpha = 137 / 100 := by rfl

/-- Monitoring-dominated traffic mixture $\pi^{(A)} = \{0.95, 0.05, 0, 0\}$. -/
def mixA : TrafficClass → ℝ
  | .M => 19 / 20
  | .SC => 1 / 20
  | .FC => 0
  | .S => 0

/-- Balanced mixed-criticality traffic mixture $\pi^{(B)} = \{0.25, 0.25, 0.25, 0.25\}$. -/
def mixB : TrafficClass → ℝ
  | .M => 1 / 4
  | .SC => 1 / 4
  | .FC => 1 / 4
  | .S => 1 / 4

/-- Representative industrial IoT traffic mixture $\pi^{(C)} = \{0.70, 0.15, 0.10, 0.05\}$. -/
def mixC : TrafficClass → ℝ
  | .M => 7 / 10
  | .SC => 3 / 20
  | .FC => 1 / 10
  | .S => 1 / 20

/-- Safety-intensive traffic mixture $\pi^{(D)} = \{0.50, 0.25, 0.10, 0.15\}$. -/
def mixD : TrafficClass → ℝ
  | .M => 1 / 2
  | .SC => 1 / 4
  | .FC => 1 / 10
  | .S => 3 / 20

lemma mixA_def (k : TrafficClass) :
    mixA k = match k with | .M => 19 / 20 | .SC => 1 / 20 | .FC => 0 | .S => 0 := by
  cases k <;> rfl

lemma mixB_def (k : TrafficClass) :
    mixB k = match k with | .M => 1 / 4 | .SC => 1 / 4 | .FC => 1 / 4 | .S => 1 / 4 := by
  cases k <;> rfl

lemma mixC_def (k : TrafficClass) :
    mixC k = match k with | .M => 7 / 10 | .SC => 3 / 20 | .FC => 1 / 10 | .S => 1 / 20 := by
  cases k <;> rfl

lemma mixD_def (k : TrafficClass) :
    mixD k = match k with | .M => 1 / 2 | .SC => 1 / 4 | .FC => 1 / 10 | .S => 3 / 20 := by
  cases k <;> rfl

/-- Basic parameter identities: weights sum to `1`, nominal service time equals $1 / 1000$\,s,
and every class has $0 < C_k \le 0.20 < D_k$. -/
theorem numParam_checks :
    numW1 + numW2 + numW3 = 1 ∧
      nominalServiceTime numMu = 1 / 1000 ∧
      (∀ k, 0 < numC k ∧ numC k ≤ 1 / 5 ∧ numC k < numD k) := by
  refine ⟨by norm_num [numW1_def, numW2_def, numW3_def],
    by rw [nominalServiceTime_def, numMu_def], fun k ↦ ?_⟩
  cases k <;> norm_num

private lemma sum_trafficClass (f : TrafficClass → ℝ) :
    ∑ k : TrafficClass, f k = f .M + f .SC + f .FC + f .S := by
  have huniv : (Finset.univ : Finset TrafficClass) = {.M, .SC, .FC, .S} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Each traffic mixture $\pi^{(A)}, \pi^{(B)}, \pi^{(C)}, \pi^{(D)}$ is nonnegative, sums to
`1`, and places positive weight on monitoring class `.M`. -/
theorem numMix_valid :
    ((∀ k, 0 ≤ mixA k) ∧ ∑ k : TrafficClass, mixA k = 1 ∧ 0 < mixA .M) ∧
    ((∀ k, 0 ≤ mixB k) ∧ ∑ k : TrafficClass, mixB k = 1 ∧ 0 < mixB .M) ∧
    ((∀ k, 0 ≤ mixC k) ∧ ∑ k : TrafficClass, mixC k = 1 ∧ 0 < mixC .M) ∧
    ((∀ k, 0 ≤ mixD k) ∧ ∑ k : TrafficClass, mixD k = 1 ∧ 0 < mixD .M) := by
  refine ⟨⟨fun k ↦ by cases k <;> norm_num [mixA_def],
      by rw [sum_trafficClass]; norm_num [mixA_def], by norm_num [mixA_def]⟩,
    ⟨fun k ↦ by cases k <;> norm_num [mixB_def],
      by rw [sum_trafficClass]; norm_num [mixB_def], by norm_num [mixB_def]⟩,
    ⟨fun k ↦ by cases k <;> norm_num [mixC_def],
      by rw [sum_trafficClass]; norm_num [mixC_def], by norm_num [mixC_def]⟩,
    ⟨fun k ↦ by cases k <;> norm_num [mixD_def],
      by rw [sum_trafficClass]; norm_num [mixD_def], by norm_num [mixD_def]⟩⟩

end Parameters

/-! ### 2. Exact Baseline WCRTs and Duty-Cycle Threshold Evaluations -/

section ThresholdEvaluations

/-- Exact baseline WCRT values (in ms): $B_S^{(0)} = 0.10$, $B_{FC}^{(0)} = 0.22$,
$B_{SC}^{(0)} = 0.37$, $B_M^{(0)} = 0.57$. -/
theorem numWcrtBaseline_eval :
    wcrtBaseline trafficPriority numC .S = 1 / 10 ∧
      wcrtBaseline trafficPriority numC .FC = 11 / 50 ∧
      wcrtBaseline trafficPriority numC .SC = 37 / 100 ∧
      wcrtBaseline trafficPriority numC .M = 57 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [wcrtBaseline_S]
  · simp [wcrtBaseline_FC]; norm_num
  · simp [wcrtBaseline_SC]; norm_num
  · simp [wcrtBaseline_M]; norm_num

/-- In the numerical parameter regime, deterministic response-time slack absorbs the full
activation delay even at $\delta = 0$, so $\delta_{\mathrm{wcrt}} = 0$. -/
theorem numWcrtDutyThreshold_eq_zero :
    wcrtDutyThreshold numVmax trafficPriority numC numD = 0 := by
  have hV : 0 < numVmax := by norm_num [numVmax_def]
  apply le_antisymm
  · rw [← wcrtBound_le_iff_wcrtDutyThreshold_le hV]
    refine ⟨le_rfl, fun k ↦ ?_⟩
    cases k <;>
      simp only [wcrtBound_def, wcrtBaseline_M, wcrtBaseline_SC, wcrtBaseline_FC,
        wcrtBaseline_S, numVmax_def, numC_M, numC_SC, numC_FC, numC_S, numD_M, numD_SC,
        numD_FC, numD_S] <;>
      norm_num
  · exact wcrtDutyThreshold_nonneg _ _ _ _

/-- Exact queue-stability threshold $\delta_{\mathrm{queue}} = 0.168 = 21 / 125$. -/
theorem numQueueDutyThreshold_eq :
    queueDutyThreshold numRhoMax numLamS numEps numMu = 21 / 125 := by
  rw [queueDutyThreshold_def, numRhoMax_def, numLamS_def, numEps_def, numMu_def]
  norm_num

/-- Exact safety feasibility threshold $\delta_{\mathrm{safe}} = 1.37 \times 0.168 = 0.23016
= 2877 / 12500$. -/
theorem numSafeDutyThreshold_eq :
    safeDutyThreshold numVmax numRhoMax numLamS numEps numMu numAlpha
      trafficPriority numC numD = 2877 / 12500 := by
  rw [safeDutyThreshold_def, numWcrtDutyThreshold_eq_zero, numQueueDutyThreshold_eq,
    numAlpha_def]
  norm_num

/-- Two-decimal proximity $|\delta_{\mathrm{safe}} - 0.23| = 0.00016 < 2 \times 10^{-4}$. -/
theorem numSafeDutyThreshold_approx :
    |safeDutyThreshold numVmax numRhoMax numLamS numEps numMu numAlpha
      trafficPriority numC numD - 23 / 100| = 1 / 6250 := by
  rw [numSafeDutyThreshold_eq]
  norm_num

end ThresholdEvaluations

/-! ### 3. Phase-Diagram Boundaries, Mixed-Criticality Clearance, and Cliff Behavior -/

section PhaseDiagramAndCliff

/-- General duality identity: evaluating $\rho_{\mathrm{safe}}$ at $\delta = \alpha
\delta_{\mathrm{queue}}(\rho_{\max})$ recovers $\rho_{\max}$ whenever $\alpha \neq 0$,
$\varepsilon \neq 0$, $\mu \neq 0$, and $\lambda_s \neq 0$. -/
theorem rhoSafe_mul_queueDutyThreshold {ρmax lamS ε μ α : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (hμ : μ ≠ 0) (hlamS : lamS ≠ 0) :
    rhoSafe (α * queueDutyThreshold ρmax lamS ε μ) α ε μ lamS = ρmax := by
  rw [rhoSafe_def, queueDutyThreshold_def]
  field_simp [hα, hε, hμ, hlamS]

/-- Phase-diagram boundary checks:
1. With $\alpha = 1$, the queue-stability boundary reaches $\rho_{\mathrm{safe}}(0.6) = 1$ and
   intersects $\delta = 0.23$ at $\rho_{\mathrm{safe}}(0.23) = 23 / 60 \approx 0.3833$.
2. With $\alpha = 1.37$, $\rho_{\mathrm{safe}}(\delta_{\mathrm{safe}}) = \rho_{\max} = 0.28$. -/
theorem numPhaseDiagram_boundary_checks :
    rhoSafe (3 / 5) 1 numEps numMu numLamS = 1 ∧
      rhoSafe (23 / 100) 1 numEps numMu numLamS = 23 / 60 ∧
      rhoSafe (safeDutyThreshold numVmax numRhoMax numLamS numEps numMu numAlpha
        trafficPriority numC numD) numAlpha numEps numMu numLamS = numRhoMax := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rhoSafe_def, numEps_def, numMu_def, numLamS_def]; norm_num
  · rw [rhoSafe_def, numEps_def, numMu_def, numLamS_def]; norm_num
  · rw [numSafeDutyThreshold_eq, rhoSafe_def, numAlpha_def, numEps_def, numMu_def, numLamS_def,
      numRhoMax_def]
    norm_num

/-- Universal mixed-criticality clearance across all four mixtures $\pi^{(A)}, \pi^{(B)},
\pi^{(C)}, \pi^{(D)}$: whenever $\delta \ge \delta_{\mathrm{safe}}$ and $\rho \in [0, 0.28]$,
system utilization satisfies $\varrho(\rho) < \varepsilon = 0.2$ and all deterministic WCRT
deadlines hold. -/
theorem numMix_feasible_utilization {δ : ℝ}
    (hδ : safeDutyThreshold numVmax numRhoMax numLamS numEps numMu numAlpha
      trafficPriority numC numD ≤ δ)
    {mix : TrafficClass → ℝ}
    (hmix : mix = mixA ∨ mix = mixB ∨ mix = mixC ∨ mix = mixD)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 numRhoMax) :
    (∀ k, wcrtBound numVmax δ trafficPriority numC k ≤ numD k) ∧
      utilization (aggArrivalRate (linearArrivalRate numLamS mix) ρ) numMu δ < numEps := by
  have hcons := safeDutyThreshold_feasible_consequences
    (by norm_num [numVmax_def] : 0 < numVmax)
    (by norm_num [numEps_def] : 0 < numEps)
    (by norm_num [numMu_def] : 0 < numMu)
    (by norm_num [numLamS_def] : 0 < numLamS)
    (by norm_num [numRhoMax_def] : 0 < numRhoMax)
    (by norm_num [numAlpha_def] : 1 < numAlpha)
    trafficPriority numC numD hδ
  have hsum : ∑ k : TrafficClass, mix k = 1 := by
    rcases hmix with rfl | rfl | rfl | rfl
    · exact numMix_valid.1.2.1
    · exact numMix_valid.2.1.2.1
    · exact numMix_valid.2.2.1.2.1
    · exact numMix_valid.2.2.2.2.1
  refine ⟨hcons.2.1, ?_⟩
  rw [utilization_def, aggArrivalRate_linearArrivalRate numLamS mix hsum ρ, ← utilization_def]
  exact hcons.2.2.2 ρ hρ

/-- Exact numerical evaluation and strict duty-cycle monotonicity of the deterministic safety
component $S = \exp(-(1.5 (1 - \delta) + 0.57) / 6)$. -/
theorem numSafetyComp_eval_and_strictMono :
    (∀ δ : ℝ, safetyComp numVmax δ trafficPriority numC numSfrtStar =
        Real.exp (- (numVmax * (1 - δ) + 57 / 100) / numSfrtStar)) ∧
      StrictMono (fun δ : ℝ ↦ safetyComp numVmax δ trafficPriority numC numSfrtStar) := by
  have hsup : ∀ δ : ℝ, Finset.univ.sup' Finset.univ_nonempty
      (wcrtBound numVmax δ trafficPriority numC) = numVmax * (1 - δ) + 57 / 100 := by
    intro δ
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      cases k <;>
        simp only [wcrtBound_def, wcrtBaseline_M, wcrtBaseline_SC, wcrtBaseline_FC,
          wcrtBaseline_S, numC_M, numC_SC, numC_FC, numC_S] <;>
        linarith
    · have hM : wcrtBound numVmax δ trafficPriority numC .M = numVmax * (1 - δ) + 57 / 100 := by
        simp only [wcrtBound_def, wcrtBaseline_M, numC_M, numC_SC, numC_FC, numC_S]
        ring
      exact hM ▸ Finset.le_sup' (wcrtBound numVmax δ trafficPriority numC) (Finset.mem_univ .M)
  refine ⟨fun δ ↦ ?_, fun δ₁ δ₂ hδ ↦ ?_⟩
  · rw [safetyComp_def, hsup δ]
  · dsimp only
    rw [safetyComp_def, hsup δ₁, safetyComp_def, hsup δ₂, Real.exp_lt_exp]
    have hV : 0 < numVmax := by norm_num [numVmax_def]
    have hS : 0 < numSfrtStar := by norm_num [numSfrtStar_def]
    exact div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_left (sub_lt_sub_left hδ 1) hV])
      hS

/-- Safety-cliff collapse behavior: when any class misses its deadline almost surely
($\mathbb{P}(D_k < T_k) = 1$) while freshness and deterministic safety remain strictly positive,
the full USAM value collapses to `0` (`systemUsam = 0`) for any $w_2 > 0$, even though the
freshness component stays strictly positive. -/
theorem numUsam_safety_cliff_collapse {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {Δtar aos : ℝ} (hΔ : 0 < Δtar) (haos : 0 < aos) {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ι → Ω → ℝ) (D Γ : ι → ℝ) {k₀ : ι}
    (hmiss : P.real {ω | D k₀ < T k₀ ω} = 1)
    (hΓ : ∀ k, 0 ≤ Γ k) (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar : ℝ)
    {w₂ : ℝ} (hw₂ : 0 < w₂) (w₁ w₃ : ℝ) :
    0 < freshnessFactor Δtar aos ∧
      0 < safetyComp Vmax δ prio C sfrtStar ∧
      systemUsam Δtar aos P T D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ = 0 := by
  have hF : 0 < freshnessFactor Δtar aos := freshnessFactor_pos hΔ haos
  have hS : 0 < safetyComp Vmax δ prio C sfrtStar := safetyComp_pos Vmax δ prio C sfrtStar
  have hspdp0 : spdp P (T k₀) (D k₀) (Γ k₀) = 0 := by
    rw [spdp_def, hmiss, sub_self, zero_mul]
  have hR_le : reliabilityComp P T D Γ ≤ 0 := by
    rw [reliabilityComp_def, ← hspdp0]
    exact Finset.inf'_le (fun k ↦ spdp P (T k) (D k) (Γ k)) (Finset.mem_univ k₀)
  have hR_eq : reliabilityComp P T D Γ = 0 :=
    le_antisymm hR_le (reliabilityComp_nonneg T D hΓ)
  refine ⟨hF, hS, ?_⟩
  rw [systemUsam_def, usam_def, hR_eq, Real.zero_rpow hw₂.ne', mul_zero, zero_mul]

end PhaseDiagramAndCliff

end Papers.arxiv_2603_26628

end
