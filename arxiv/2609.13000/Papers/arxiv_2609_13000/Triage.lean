module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ye Liang, "Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete
Monitoring Systems", arXiv:2609.13000v1, https://arxiv.org/abs/2609.13000v1.
Original paper copyright (c) 2026 Ye Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_13000.Calibration

/-!
# Operational Telemetry Triage, Cross-Phenotype Personalization, Classification, and Cohort Burden

This module formalizes the operational telemetry decision variables (including the time-varying
rolling risk score $\pi_t(H)$), cross-phenotype personalization formulas and calendar-day
efficiency-gain invariance, binary triage classification operating characteristics, and cohort
burden summary statistics for `arxiv.tex`.

## Main declarations

* **Operational triage and time-varying rolling risk score**:
  `triageRiskScore`, `rollingTriageRiskScore`, `rulIntensity`, `normPreventiveAge`,
  `triageDecision`, `triageRiskScore_eq_measureReal_le`, `triageRiskScore_eq_pow_mulVec_one`,
  `rollingTriageRiskScore_eq_pow_mulVec_one`, `rulIntensity_eq_inv_resolvent`,
  `triageDecision_monotone`, `triageDecision_eq_zero_iff`, `triageDecision_eq_one_iff`,
  `triageDecision_eq_two_iff`.
* **Cross-phenotype personalization and calendar-day invariance**:
  `phenotypeMeanAlarmDays`, `phenotypeCostRate`, `phenotypeMeanAlarmDays_eq_ite`,
  `efficiencyGain_calendar_day_invariant`.
* **Binary triage classification metrics and cohort burden standard error**:
  `binaryTriageRule`, `empPrevalence`, `empFlaggedRate`, `empSensitivity`, `empFNR`,
  `empSpecificity`, `empFPR`, `empPPV`, `empFDR`, `empNPV`, `empFOR`,
  `empSensitivity_add_empFNR`, `empSpecificity_add_empFPR`, `empPPV_add_empFDR`,
  `empNPV_add_empFOR`, `empFlaggedRate_mul_empPPV`, `cohortMeanCost`, `cohortStdError`,
  `cohortStdError_eq_zero_iff`.

## Source correspondence

`arxiv.tex` (`arXiv:2609.13000`):
* Section 3.1 (lines 514–520): `rollingTriageRiskScore`,
  `rollingTriageRiskScore_eq_pow_mulVec_one`.
* Section 5.1 (`\label{sec:case}`, lines 1106–1128): `triageRiskScore`, `rulIntensity`,
  `normPreventiveAge`, `triageDecision`, `triageRiskScore_eq_measureReal_le`,
  `triageRiskScore_eq_pow_mulVec_one`, `rulIntensity_eq_inv_resolvent`,
  `triageDecision_monotone`, `triageDecision_eq_zero_iff`, `triageDecision_eq_one_iff`,
  `triageDecision_eq_two_iff`.
* Section 5.4 & Section 5.7 (`\label{sec:case_phenotype}`, lines 1157–1160 & 1175–1201):
  `phenotypeMeanAlarmDays`, `phenotypeCostRate`, `phenotypeMeanAlarmDays_eq_ite`,
  `efficiencyGain_calendar_day_invariant`.
* Section 5.9 (`\label{sec:case_triage}`, lines 1242–1280): `binaryTriageRule`, `empPrevalence`,
  `empFlaggedRate`, `empSensitivity`, `empFNR`, `empSpecificity`, `empFPR`, `empPPV`, `empFDR`,
  `empNPV`, `empFOR`, `empSensitivity_add_empFNR`, `empSpecificity_add_empFPR`,
  `empPPV_add_empFDR`, `empNPV_add_empFOR`, `empFlaggedRate_mul_empPPV`.
* Section 5.11 (`\label{sec:case_cohort}`, lines 1322–1346): `cohortMeanCost`, `cohortStdError`,
  `cohortStdError_nonneg`, `cohortStdError_eq_zero_iff`, `cohortStdError_add_const`,
  `cohortStdError_const_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13000

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Operational triage, rolling risk score, and cross-phenotype personalization -/

section OperationalTriageAndPersonalization

/-- Finite-horizon escalation risk score $\pi_H(s) = 1 - \mathbb{P}_s(N_k > H)$. -/
noncomputable def triageRiskScore (p : unitInterval) (k : ℕ) (s : ℤ) (H : ℕ) : ℝ :=
  1 - rawExitSurv p k s H

theorem triageRiskScore_def (p : unitInterval) (k : ℕ) (s : ℤ) (H : ℕ) :
    triageRiskScore p k s H = 1 - rawExitSurv p k s H := rfl

/-- `triageRiskScore p k s H` equals the first-passage probability $\mathbb{P}_s(N_k \le H)$. -/
theorem triageRiskScore_eq_measureReal_le (p : unitInterval) (k : ℕ) (s : ℤ) (H : ℕ) :
    triageRiskScore p k s H =
      (markovChainLaw (Measure.dirac s) (integerWalk p)).real
        {ω | rawExitTime k ω ≤ (H : WithTop ℕ)} := by
  have hmeas : MeasurableSet {ω : ℕ → ℤ | (H : WithTop ℕ) < rawExitTime k ω} :=
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (H : WithTop ℕ))).preimage
      (measurable_rawExitTime k)
  have hcompl : {ω : ℕ → ℤ | rawExitTime k ω ≤ (H : WithTop ℕ)} =
      {ω : ℕ → ℤ | (H : WithTop ℕ) < rawExitTime k ω}ᶜ := by ext ω; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hmeas, ← rawExitSurv_def, ← triageRiskScore_def]

/-- `triageRiskScore` is everywhere nonnegative. -/
theorem triageRiskScore_nonneg (p : unitInterval) (k : ℕ) (s : ℤ) (H : ℕ) :
    0 ≤ triageRiskScore p k s H := sub_nonneg.mpr (rawExitSurv_le_one p k s H)

/-- `triageRiskScore` is everywhere bounded above by `1`. -/
theorem triageRiskScore_le_one (p : unitInterval) (k : ℕ) (s : ℤ) (H : ℕ) :
    triageRiskScore p k s H ≤ 1 := sub_le_self 1 (rawExitSurv_nonneg p k s H)

/-- `triageRiskScore p k s` is monotone nondecreasing in the horizon `H`. -/
theorem triageRiskScore_monotone (p : unitInterval) (k : ℕ) (s : ℤ) :
    Monotone (triageRiskScore p k s) := fun _ _ hmn ↦
  sub_le_sub_left (rawExitSurv_antitone p k s hmn) 1

/-- **Exact signed-matrix formula**: $\pi_H(s) = 1 - (\mathbf{P}_{\mathrm{sgn}}^H \mathbf{1})_s$. -/
theorem triageRiskScore_eq_pow_mulVec_one (p : unitInterval) (k : ℕ) (s : SignedState k) (H : ℕ) :
    triageRiskScore p k s.1 H = 1 - ((signedTransientMatrix p k) ^ H *ᵥ (fun _ ↦ 1)) s := by
  rw [triageRiskScore_def, rawExitSurv_eq_pow_mulVec_one]

/-- At horizon $H = 0$, any interior signed state has zero escalation probability. -/
@[simp]
theorem triageRiskScore_zero_of_lt {k : ℕ} {s : ℤ} (hs : s.natAbs < k) (p : unitInterval) :
    triageRiskScore p k s 0 = 0 := by
  let st : SignedState k := ⟨s, hs⟩
  change triageRiskScore p k st.1 0 = 0
  rw [triageRiskScore_eq_pow_mulVec_one, pow_zero, Matrix.one_mulVec, sub_self]

/-- For $k \ge 1$ and $|s| < k$, `triageRiskScore p k s H` converges to `1` as $H \to \infty$. -/
theorem tendsto_triageRiskScore_atTop (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {s : ℤ}
    (hs : s.natAbs < k) : Tendsto (triageRiskScore p k s) atTop (𝓝 1) := by
  rw [funext (triageRiskScore_def p k s)]
  simpa using tendsto_const_nhds.sub (summable_rawExitSurv p hk hs).tendsto_atTop_zero

/-- Time-varying rolling-window risk score $\pi_t(H) = 1 - \mathbb{P}_{S_t}(N_{k_t} > H)$ calibrated
at epoch $t$ (`arxiv.tex`, Section 3.1, line 515). -/
noncomputable def rollingTriageRiskScore (X : ℤ → ℝ) (W : ℕ) (L : ℝ) (t : ℤ) (s : ℤ) (H : ℕ) :
    ℝ :=
  triageRiskScore (rollingCalibratedProb X W t) (rollingCalibratedBuffer X W L t) s H

theorem rollingTriageRiskScore_def (X : ℤ → ℝ) (W : ℕ) (L : ℝ) (t : ℤ) (s : ℤ) (H : ℕ) :
    rollingTriageRiskScore X W L t s H =
      triageRiskScore (rollingCalibratedProb X W t) (rollingCalibratedBuffer X W L t) s H := rfl

/-- **Exact rolling signed-matrix risk score formula (`arxiv.tex`, line 515)**:
$\pi_t(H) = 1 - (\mathbf{P}_{\mathrm{sgn}}(p_t, k_t)^H \mathbf{1})_{S_t}$. -/
theorem rollingTriageRiskScore_eq_pow_mulVec_one (X : ℤ → ℝ) (W : ℕ) (L : ℝ) (t : ℤ)
    (s : SignedState (rollingCalibratedBuffer X W L t)) (H : ℕ) :
    rollingTriageRiskScore X W L t s.1 H =
      1 - ((signedTransientMatrix (rollingCalibratedProb X W t)
        (rollingCalibratedBuffer X W L t)) ^ H *ᵥ (fun _ ↦ 1)) s :=
  triageRiskScore_eq_pow_mulVec_one _ _ s H

/-- Instantaneous remaining-useful-life (RUL) intensity $\rho_t = (\mathbb{E}_s[N_k])^{-1}$. -/
noncomputable def rulIntensity (p : unitInterval) (k : ℕ) (s : ℤ) : ℝ :=
  (∑' n : ℕ, rawExitSurv p k s n)⁻¹

theorem rulIntensity_def (p : unitInterval) (k : ℕ) (s : ℤ) :
    rulIntensity p k s = (∑' n : ℕ, rawExitSurv p k s n)⁻¹ := rfl

/-- **Exact signed-matrix resolvent formula**:
$\rho_s = (((I - \mathbf{P}_{\mathrm{sgn}})^{-1} \mathbf{1})_s)^{-1}$. -/
theorem rulIntensity_eq_inv_resolvent (p : unitInterval) (k : ℕ) (s : SignedState k) :
    rulIntensity p k s.1 = (((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s)⁻¹ := by
  rw [rulIntensity_def, tsum_rawExitSurv_eq_inv_mulVec_one]

/-- For every interior state $s \in \mathrm{SignedState}\,k$, $0 < \rho_s \le 1$. -/
theorem rulIntensity_pos_and_le_one (p : unitInterval) (k : ℕ) (s : SignedState k) :
    0 < rulIntensity p k s.1 ∧ rulIntensity p k s.1 ≤ 1 := by
  have h0 : rawExitSurv p k s.1 0 = 1 := by
    rw [rawExitSurv_eq_pow_mulVec_one, pow_zero, Matrix.one_mulVec]
  have hge1 : 1 ≤ ∑' n : ℕ, rawExitSurv p k s.1 n :=
    h0 ▸ (hasSum_rawExitSurv p k s).summable.le_tsum 0 fun n _ ↦ rawExitSurv_nonneg p k s.1 n
  rw [rulIntensity_def]
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hge1), inv_le_one_of_one_le₀ hge1⟩

/-- Normalized preventive-review age $\eta = \tau / \mathbb{E}_0[N_k]$. -/
noncomputable def normPreventiveAge (p : unitInterval) (k : ℕ) (τ : ℕ) : ℝ :=
  (τ : ℝ) / ∑' n : ℕ, rawExitSurv p k 0 n

theorem normPreventiveAge_def (p : unitInterval) (k : ℕ) (τ : ℕ) :
    normPreventiveAge p k τ = (τ : ℝ) / ∑' n : ℕ, rawExitSurv p k 0 n := rfl

/-- `normPreventiveAge` factors as $\tau \cdot \rho_0$. -/
theorem normPreventiveAge_eq_mul_rulIntensity (p : unitInterval) (k : ℕ) (τ : ℕ) :
    normPreventiveAge p k τ = (τ : ℝ) * rulIntensity p k 0 := by
  rw [normPreventiveAge_def, rulIntensity_def, div_eq_mul_inv]

/-- `normPreventiveAge` is everywhere nonnegative. -/
theorem normPreventiveAge_nonneg (p : unitInterval) (k : ℕ) (τ : ℕ) :
    0 ≤ normPreventiveAge p k τ :=
  div_nonneg (Nat.cast_nonneg τ) (tsum_nonneg fun n ↦ rawExitSurv_nonneg p k 0 n)

/-- Explainable three-tier triage decision rule $d \in \{0, 1, 2\}$ for risk thresholds
$\theta_1, \theta_2$. -/
noncomputable def triageDecision (θ₁ θ₂ π : ℝ) : ℕ :=
  if π < θ₁ then 0 else if π < θ₂ then 1 else 2

theorem triageDecision_def (θ₁ θ₂ π : ℝ) :
    triageDecision θ₁ θ₂ π = if π < θ₁ then 0 else if π < θ₂ then 1 else 2 := rfl

/-- `triageDecision θ₁ θ₂ π` always takes values in $\{0, 1, 2\}$. -/
theorem triageDecision_le_two (θ₁ θ₂ π : ℝ) : triageDecision θ₁ θ₂ π ≤ 2 := by
  rw [triageDecision_def]; split_ifs <;> omega

/-- `triageDecision θ₁ θ₂` is monotone nondecreasing in the risk score $\pi$. -/
theorem triageDecision_monotone (θ₁ θ₂ : ℝ) : Monotone (triageDecision θ₁ θ₂) := by
  intro x y hxy
  rw [triageDecision_def, triageDecision_def]
  split_ifs <;> first | omega | linarith

@[simp, grind =]
theorem triageDecision_eq_zero_iff {θ₁ θ₂ π : ℝ} :
    triageDecision θ₁ θ₂ π = 0 ↔ π < θ₁ := by
  rw [triageDecision_def]; split_ifs <;> simp_all

@[simp, grind =]
theorem triageDecision_eq_one_iff {θ₁ θ₂ π : ℝ} :
    triageDecision θ₁ θ₂ π = 1 ↔ θ₁ ≤ π ∧ π < θ₂ := by
  rw [triageDecision_def]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) fun h ↦ not_lt_of_ge h.1 h1
  · exact iff_of_true rfl ⟨not_lt.mp h1, h2⟩
  · exact iff_of_false (by decide) fun h ↦ h2 h.2

/-- When $\theta_1 \le \theta_2$, `triageDecision θ₁ θ₂ π = 2` iff $\theta_2 \le \pi$. -/
theorem triageDecision_eq_two_iff {θ₁ θ₂ π : ℝ} (hθ : θ₁ ≤ θ₂) :
    triageDecision θ₁ θ₂ π = 2 ↔ θ₂ ≤ π := by
  rw [triageDecision_def]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) fun h ↦ by linarith
  · exact iff_of_false (by decide) fun h ↦ not_lt_of_ge h h2
  · exact iff_of_true rfl (not_lt.mp h2)

/-! #### Cross-phenotype personalization and calendar-day efficiency invariance -/

/-- Phenotype-specific expected raw days-to-alarm $\mathbb{E}_0[N_{k_g}]$ calibrated from
$(\mu, \sigma, L)$. -/
noncomputable def phenotypeMeanAlarmDays (μ σ L : ℝ) : ℝ :=
  ∑' n : ℕ, rawExitSurv (calibratedProb μ σ) (calibratedBuffer μ σ L) 0 n

theorem phenotypeMeanAlarmDays_def (μ σ L : ℝ) :
    phenotypeMeanAlarmDays μ σ L =
      ∑' n : ℕ, rawExitSurv (calibratedProb μ σ) (calibratedBuffer μ σ L) 0 n := rfl

/-- **Exact parity formula for `phenotypeMeanAlarmDays`**: when $k_g \ge 1$,
$\mathbb{E}_0[N_{k_g}] = 2\mathbb{E}_0[T_{k_g}]$ if $k_g$ is even and $2\mathbb{E}_0[T_{k_g}] - 1$
if $k_g$ is odd. -/
theorem phenotypeMeanAlarmDays_eq_ite {μ σ L : ℝ} (hk : 1 ≤ calibratedBuffer μ σ L) :
    phenotypeMeanAlarmDays μ σ L =
      if Even (calibratedBuffer μ σ L) then
        2 * ∑' n : ℕ, paritySurv (calibratedProb μ σ) (calibratedBuffer μ σ L) n
      else
        2 * ∑' n : ℕ, paritySurv (calibratedProb μ σ) (calibratedBuffer μ σ L) n - 1 := by
  rw [phenotypeMeanAlarmDays_def]
  by_cases he : Even (calibratedBuffer μ σ L)
  · rw [ite_eq_left he, tsum_rawExitSurv_of_even _ hk he]
  · rw [ite_eq_right he, tsum_rawExitSurv_of_odd _ hk he]

/-- Phenotype-specific renewal cost rate $J_g(\tau)$ on the parity-corrected lifetime scale. -/
noncomputable def phenotypeCostRate (μ σ L cP cF : ℝ) (τ : ℕ) : ℝ :=
  ageReplacementCost (paritySurv (calibratedProb μ σ) (calibratedBuffer μ σ L)) cP cF τ

theorem phenotypeCostRate_def (μ σ L cP cF : ℝ) (τ : ℕ) :
    phenotypeCostRate μ σ L cP cF τ =
      ageReplacementCost (paritySurv (calibratedProb μ σ) (calibratedBuffer μ σ L)) cP cF τ := rfl

/-- **Calendar-day conversion invariance of efficiency gain**: for even $k \ge 1$, converting the
reactive-care baseline $C_F / \mathbb{E}_0[N_k]$ and proactive cost rate $J_{T_k}(\tau) / 2$ to
calendar days divides both by $2$ and leaves `efficiencyGain` unchanged. -/
theorem efficiencyGain_calendar_day_invariant (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even k) (cP cF : ℝ) (τ : ℕ) :
    cF / (∑' n : ℕ, rawExitSurv p k 0 n) = reactiveCostRate (paritySurv p k) cF / 2 ∧
      ((cF / ∑' n : ℕ, rawExitSurv p k 0 n) -
          ageReplacementCost (paritySurv p k) cP cF τ / 2) /
          (cF / ∑' n : ℕ, rawExitSurv p k 0 n) =
        efficiencyGain (paritySurv p k) cP cF τ := by
  have hrw : cF / (∑' n : ℕ, rawExitSurv p k 0 n) = reactiveCostRate (paritySurv p k) cF / 2 := by
    rw [tsum_rawExitSurv_of_even p hk heven, reactiveCostRate_def, div_mul_eq_div_div_swap]
  refine ⟨hrw, ?_⟩
  rw [hrw, efficiencyGain_def]
  set R := reactiveCostRate (paritySurv p k) cF
  by_cases hR : R = 0
  · simp [hR]
  · field_simp [hR]

end OperationalTriageAndPersonalization

/-! ### 2. Binary triage classification metrics and cohort burden standard error -/

section ClassificationAndCohortMetrics

/-- Binary threshold triage classifier $D_\theta(\pi) = \mathbf{1}\{\pi \ge \theta\}$. -/
noncomputable def binaryTriageRule (θ π : ℝ) : Bool := (Classical.propDecidable (θ ≤ π)).decide

theorem binaryTriageRule_def (θ π : ℝ) :
    binaryTriageRule θ π = (Classical.propDecidable (θ ≤ π)).decide := rfl

@[simp, grind =]
theorem binaryTriageRule_eq_true_iff (θ π : ℝ) : binaryTriageRule θ π = true ↔ θ ≤ π := by
  rw [binaryTriageRule_def]; exact @decide_eq_true_iff (θ ≤ π) (Classical.propDecidable _)

@[simp, grind =]
theorem binaryTriageRule_eq_false_iff (θ π : ℝ) : binaryTriageRule θ π = false ↔ π < θ := by
  rw [binaryTriageRule_def, ← Bool.not_eq_true,
    @decide_eq_true_iff (θ ≤ π) (Classical.propDecidable _), not_le]

/-- Compatibility between `binaryTriageRule` and `triageDecision` when $\theta_1 \le \theta_2$. -/
theorem binaryTriageRule_iff_triageDecision {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (π : ℝ) :
    (binaryTriageRule θ₁ π = false ↔ triageDecision θ₁ θ₂ π = 0) ∧
      (binaryTriageRule θ₂ π = true ↔ triageDecision θ₁ θ₂ π = 2) :=
  ⟨(binaryTriageRule_eq_false_iff θ₁ π).trans triageDecision_eq_zero_iff.symm,
    (binaryTriageRule_eq_true_iff θ₂ π).trans (triageDecision_eq_two_iff hθ).symm⟩

section FiniteSample

variable {ι : Type*} [Fintype ι]

/-- Empirical base prevalence $\frac{1}{n} \sum_i \mathbf{1}\{Y_i = 1\}$. -/
noncomputable def empPrevalence (label : ι → Bool) : ℝ :=
  ((Finset.univ.filter fun i ↦ label i = true).card : ℝ) / (Fintype.card ι : ℝ)

theorem empPrevalence_def (label : ι → Bool) :
    empPrevalence label =
      ((Finset.univ.filter fun i ↦ label i = true).card : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Empirical flagged fraction $\frac{1}{n} \sum_i \mathbf{1}\{D_\theta(s_i) = 1\}$. -/
noncomputable def empFlaggedRate (score : ι → ℝ) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card : ℝ) /
    (Fintype.card ι : ℝ)

theorem empFlaggedRate_def (score : ι → ℝ) (θ : ℝ) :
    empFlaggedRate score θ =
      ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card : ℝ) /
        (Fintype.card ι : ℝ) := rfl

/-- Empirical sensitivity $\mathrm{Sens}(\theta) = \#\{D_\theta = 1, Y = 1\} / \#\{Y = 1\}$. -/
noncomputable def empSensitivity (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true ∧ label i = true).card : ℝ) /
    ((Finset.univ.filter fun i ↦ label i = true).card : ℝ)

theorem empSensitivity_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empSensitivity score label θ =
      ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true ∧ label i = true).card : ℝ) /
        ((Finset.univ.filter fun i ↦ label i = true).card : ℝ) := rfl

/-- Empirical false negative rate $\mathrm{FNR}(\theta) = \#\{D_\theta = 0, Y = 1\} / \#\{Y = 1\}$.
-/
noncomputable def empFNR (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false ∧ label i = true).card : ℝ) /
    ((Finset.univ.filter fun i ↦ label i = true).card : ℝ)

theorem empFNR_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empFNR score label θ =
      ((Finset.univ.filter fun i ↦
          binaryTriageRule θ (score i) = false ∧ label i = true).card : ℝ) /
        ((Finset.univ.filter fun i ↦ label i = true).card : ℝ) := rfl

/-- Empirical specificity $\mathrm{Spec}(\theta) = \#\{D_\theta = 0, Y = 0\} / \#\{Y = 0\}$. -/
noncomputable def empSpecificity (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false ∧ label i = false).card : ℝ) /
    ((Finset.univ.filter fun i ↦ label i = false).card : ℝ)

theorem empSpecificity_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empSpecificity score label θ =
      ((Finset.univ.filter fun i ↦
          binaryTriageRule θ (score i) = false ∧ label i = false).card : ℝ) /
        ((Finset.univ.filter fun i ↦ label i = false).card : ℝ) := rfl

/-- Empirical false positive rate $\mathrm{FPR}(\theta) = \#\{D_\theta = 1, Y = 0\} / \#\{Y = 0\}$.
-/
noncomputable def empFPR (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true ∧ label i = false).card : ℝ) /
    ((Finset.univ.filter fun i ↦ label i = false).card : ℝ)

theorem empFPR_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empFPR score label θ =
      ((Finset.univ.filter fun i ↦
          binaryTriageRule θ (score i) = true ∧ label i = false).card : ℝ) /
        ((Finset.univ.filter fun i ↦ label i = false).card : ℝ) := rfl

/-- Empirical positive predictive value
$\mathrm{PPV}(\theta) = \#\{D_\theta = 1, Y = 1\} / \#\{D_\theta = 1\}$. -/
noncomputable def empPPV (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true ∧ label i = true).card : ℝ) /
    ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card : ℝ)

theorem empPPV_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empPPV score label θ =
      ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true ∧ label i = true).card : ℝ) /
        ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card : ℝ) := rfl

/-- Empirical false discovery rate
$\mathrm{FDR}(\theta) = \#\{D_\theta = 1, Y = 0\} / \#\{D_\theta = 1\}$. -/
noncomputable def empFDR (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true ∧ label i = false).card : ℝ) /
    ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card : ℝ)

theorem empFDR_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empFDR score label θ =
      ((Finset.univ.filter fun i ↦
          binaryTriageRule θ (score i) = true ∧ label i = false).card : ℝ) /
        ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card : ℝ) := rfl

/-- Empirical negative predictive value
$\mathrm{NPV}(\theta) = \#\{D_\theta = 0, Y = 0\} / \#\{D_\theta = 0\}$. -/
noncomputable def empNPV (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false ∧ label i = false).card : ℝ) /
    ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false).card : ℝ)

theorem empNPV_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empNPV score label θ =
      ((Finset.univ.filter fun i ↦
          binaryTriageRule θ (score i) = false ∧ label i = false).card : ℝ) /
        ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false).card : ℝ) := rfl

/-- Empirical false omission rate
$\mathrm{FOR}(\theta) = \#\{D_\theta = 0, Y = 1\} / \#\{D_\theta = 0\}$. -/
noncomputable def empFOR (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false ∧ label i = true).card : ℝ) /
    ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false).card : ℝ)

theorem empFOR_def (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empFOR score label θ =
      ((Finset.univ.filter fun i ↦
          binaryTriageRule θ (score i) = false ∧ label i = true).card : ℝ) /
        ((Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = false).card : ℝ) := rfl

private lemma filter_sub_ratio_mem_Icc (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (himp : ∀ i, p i → q i) :
    (((Finset.univ.filter p).card : ℝ) / ((Finset.univ.filter q).card : ℝ)) ∈
      Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (Finset.univ.filter q).card with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, himp i (Finset.mem_filter.mp hi).2⟩)

/-- `empSensitivity`, `empSpecificity`, `empPPV`, and `empNPV` all lie in $[0, 1]$. -/
theorem empClassificationMetrics_mem_Icc (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empSensitivity score label θ ∈ Set.Icc (0 : ℝ) 1 ∧
      empSpecificity score label θ ∈ Set.Icc (0 : ℝ) 1 ∧
      empPPV score label θ ∈ Set.Icc (0 : ℝ) 1 ∧
      empNPV score label θ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  exact ⟨filter_sub_ratio_mem_Icc _ _ fun _ h ↦ h.2, filter_sub_ratio_mem_Icc _ _ fun _ h ↦ h.2,
    filter_sub_ratio_mem_Icc _ _ fun _ h ↦ h.1, filter_sub_ratio_mem_Icc _ _ fun _ h ↦ h.1⟩

/-- `empSensitivity score label` is antitone in the threshold $\theta$. -/
theorem empSensitivity_antitone (score : ι → ℝ) (label : ι → Bool) :
    Antitone (empSensitivity score label) := fun θ₁ θ₂ hle ↦ by
  rw [empSensitivity_def, empSensitivity_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    (Nat.cast_nonneg _)
  obtain ⟨_, h2, hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (binaryTriageRule_eq_true_iff _ _).mpr (hle.trans ((binaryTriageRule_eq_true_iff _ _).mp h2)),
    hl⟩

/-- `empSpecificity score label` is monotone nondecreasing in the threshold $\theta$. -/
theorem empSpecificity_monotone (score : ι → ℝ) (label : ι → Bool) :
    Monotone (empSpecificity score label) := fun θ₁ θ₂ hle ↦ by
  rw [empSpecificity_def, empSpecificity_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    (Nat.cast_nonneg _)
  obtain ⟨_, h1, hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (binaryTriageRule_eq_false_iff _ _).mpr
      (((binaryTriageRule_eq_false_iff _ _).mp h1).trans_le hle), hl⟩

private lemma filter_bool_ratio_add (b : ι → Bool) (q : ι → Prop) [DecidablePred q]
    (hq : ∃ i : ι, q i) :
    ((Finset.univ.filter fun i ↦ b i = true ∧ q i).card : ℝ) /
        ((Finset.univ.filter q).card : ℝ) +
      ((Finset.univ.filter fun i ↦ b i = false ∧ q i).card : ℝ) /
        ((Finset.univ.filter q).card : ℝ) = 1 := by
  obtain ⟨i₀, hi₀⟩ := hq
  have hcard : 0 < (Finset.univ.filter q).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have h1 : (Finset.univ.filter fun i ↦ b i = true ∧ q i) =
      (Finset.univ.filter q).filter fun i ↦ b i = true := by ext i; simp [and_comm]
  have h2 : (Finset.univ.filter fun i ↦ b i = false ∧ q i) =
      (Finset.univ.filter q).filter fun i ↦ ¬ (b i = true) := by ext i; simp [and_comm]
  rw [← add_div, ← Nat.cast_add, h1, h2, Finset.card_filter_add_card_filter_not,
    div_self (Nat.cast_ne_zero.mpr hcard.ne')]

/-- **Conditional-probability complement for sensitivity**: when at least one positive case exists,
$\mathrm{Sens}(\theta) + \mathrm{FNR}(\theta) = 1$. -/
theorem empSensitivity_add_empFNR {score : ι → ℝ} {label : ι → Bool} (θ : ℝ)
    (hpos : ∃ i : ι, label i = true) :
    empSensitivity score label θ + empFNR score label θ = 1 := by
  rw [empSensitivity_def, empFNR_def]
  exact filter_bool_ratio_add (fun i ↦ binaryTriageRule θ (score i)) _ hpos

/-- **Conditional-probability complement for specificity**: when at least one negative case exists,
$\mathrm{Spec}(\theta) + \mathrm{FPR}(\theta) = 1$. -/
theorem empSpecificity_add_empFPR {score : ι → ℝ} {label : ι → Bool} (θ : ℝ)
    (hneg : ∃ i : ι, label i = false) :
    empSpecificity score label θ + empFPR score label θ = 1 := by
  rw [empSpecificity_def, empFPR_def, add_comm]
  exact filter_bool_ratio_add (fun i ↦ binaryTriageRule θ (score i)) _ hneg

/-- **Conditional-probability complement for PPV**: when at least one case is flagged,
$\mathrm{PPV}(\theta) + \mathrm{FDR}(\theta) = 1$. -/
theorem empPPV_add_empFDR {score : ι → ℝ} {label : ι → Bool} {θ : ℝ}
    (hflag : ∃ i : ι, binaryTriageRule θ (score i) = true) :
    empPPV score label θ + empFDR score label θ = 1 := by
  rw [empPPV_def, empFDR_def]
  simpa only [and_comm] using filter_bool_ratio_add label _ hflag

/-- **Conditional-probability complement for NPV**: when at least one case is unflagged,
$\mathrm{NPV}(\theta) + \mathrm{FOR}(\theta) = 1$. -/
theorem empNPV_add_empFOR {score : ι → ℝ} {label : ι → Bool} {θ : ℝ}
    (hunflag : ∃ i : ι, binaryTriageRule θ (score i) = false) :
    empNPV score label θ + empFOR score label θ = 1 := by
  rw [empNPV_def, empFOR_def, add_comm]
  simpa only [and_comm] using filter_bool_ratio_add label _ hunflag

/-- **Empirical Bayes product identity**:
$\mathrm{Flagged}(\theta) \cdot \mathrm{PPV}(\theta) = \mathrm{Prev} \cdot \mathrm{Sens}(\theta)$.
-/
theorem empFlaggedRate_mul_empPPV (score : ι → ℝ) (label : ι → Bool) (θ : ℝ) :
    empFlaggedRate score θ * empPPV score label θ =
      empPrevalence label * empSensitivity score label θ := by
  rw [empFlaggedRate_def, empPPV_def, empPrevalence_def, empSensitivity_def]
  let tpN : ℕ := (Finset.univ.filter fun i ↦
    binaryTriageRule θ (score i) = true ∧ label i = true).card
  let flN : ℕ := (Finset.univ.filter fun i ↦ binaryTriageRule θ (score i) = true).card
  let posN : ℕ := (Finset.univ.filter fun i ↦ label i = true).card
  have hle_fl : tpN ≤ flN := Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have hle_pos : tpN ≤ posN := Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
  change (flN : ℝ) / (Fintype.card ι : ℝ) * ((tpN : ℝ) / (flN : ℝ)) =
    (posN : ℝ) / (Fintype.card ι : ℝ) * ((tpN : ℝ) / (posN : ℝ))
  have hlhs : (flN : ℝ) / (Fintype.card ι : ℝ) * ((tpN : ℝ) / (flN : ℝ)) =
      (tpN : ℝ) / (Fintype.card ι : ℝ) := by
    rcases Nat.eq_zero_or_pos flN with h0 | hpos
    · have htp : tpN = 0 := Nat.le_zero.mp (h0 ▸ hle_fl)
      simp [h0, htp]
    · exact div_mul_div_cancel₀' (Nat.cast_ne_zero.mpr hpos.ne') _ _
  have hrhs : (posN : ℝ) / (Fintype.card ι : ℝ) * ((tpN : ℝ) / (posN : ℝ)) =
      (tpN : ℝ) / (Fintype.card ι : ℝ) := by
    rcases Nat.eq_zero_or_pos posN with h0 | hpos
    · have htp : tpN = 0 := Nat.le_zero.mp (h0 ▸ hle_pos)
      simp [h0, htp]
    · exact div_mul_div_cancel₀' (Nat.cast_ne_zero.mpr hpos.ne') _ _
  rw [hlhs, hrhs]

/-! #### Population-level cohort burden mean and standard error -/

/-- Empirical cohort mean burden $\widehat C^\pi = \frac{1}{N} \sum_{i=1}^N C_i^\pi$. -/
noncomputable def cohortMeanCost (cost : ι → ℝ) : ℝ :=
  (∑ i : ι, cost i) / (Fintype.card ι : ℝ)

theorem cohortMeanCost_def (cost : ι → ℝ) :
    cohortMeanCost cost = (∑ i : ι, cost i) / (Fintype.card ι : ℝ) := rfl

/-- On a nonempty cohort, a constant per-patient cost $c$ has mean burden $c$. -/
@[simp]
theorem cohortMeanCost_const [Nonempty ι] (c : ℝ) : cohortMeanCost (fun _ : ι ↦ c) = c := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cohortMeanCost_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne]

/-- If every patient cost is nonnegative, `cohortMeanCost cost` is nonnegative. -/
theorem cohortMeanCost_nonneg {cost : ι → ℝ} (hnn : ∀ i, 0 ≤ cost i) :
    0 ≤ cohortMeanCost cost :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i) (Nat.cast_nonneg _)

/-- Adding a constant $c$ to every patient's cost shifts `cohortMeanCost` by $c$. -/
theorem cohortMeanCost_add_const [Nonempty ι] (cost : ι → ℝ) (c : ℝ) :
    cohortMeanCost (fun i ↦ cost i + c) = cohortMeanCost cost + c := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cohortMeanCost_def, cohortMeanCost_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hne]

/-- Scaling every patient's cost by $c$ scales `cohortMeanCost` by $c$. -/
theorem cohortMeanCost_const_mul (c : ℝ) (cost : ι → ℝ) :
    cohortMeanCost (fun i ↦ c * cost i) = c * cohortMeanCost cost := by
  rw [cohortMeanCost_def, cohortMeanCost_def, ← Finset.mul_sum, mul_div_assoc]

/-- Empirical cohort standard error
$\mathrm{SE}(\widehat C^\pi) =
\sqrt{\frac{1}{N(N-1)} \sum_{i=1}^N (C_i^\pi - \widehat C^\pi)^2}$. -/
noncomputable def cohortStdError (cost : ι → ℝ) : ℝ :=
  √((∑ i : ι, (cost i - cohortMeanCost cost) ^ 2) /
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)))

theorem cohortStdError_def (cost : ι → ℝ) :
    cohortStdError cost =
      √((∑ i : ι, (cost i - cohortMeanCost cost) ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) := rfl

/-- `cohortStdError cost` is unconditionally nonnegative. -/
theorem cohortStdError_nonneg (cost : ι → ℝ) : 0 ≤ cohortStdError cost := Real.sqrt_nonneg _

private lemma cohortStdError_radicand_nonneg (cost : ι → ℝ) :
    0 ≤ (∑ i : ι, (cost i - cohortMeanCost cost) ^ 2) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0; simp
  · have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hpos
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1))

/-- Squaring `cohortStdError cost` recovers the sample mean-variance quotient. -/
@[simp, grind =]
theorem sq_cohortStdError (cost : ι → ℝ) :
    (cohortStdError cost) ^ 2 =
      (∑ i : ι, (cost i - cohortMeanCost cost) ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  rw [cohortStdError_def, Real.sq_sqrt (cohortStdError_radicand_nonneg cost)]

/-- **Characterization of zero standard error**: `cohortStdError cost = 0` if and only if all
patient costs agree (`∀ i j, cost i = cost j`). -/
theorem cohortStdError_eq_zero_iff (cost : ι → ℝ) :
    cohortStdError cost = 0 ↔ ∀ i j : ι, cost i = cost j := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hN2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    have hden_pos : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rw [cohortStdError_def, Real.sqrt_eq_zero (cohortStdError_radicand_nonneg cost),
      div_eq_zero_iff, or_iff_left hden_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine ⟨fun hall i j ↦ ?_, fun hall i _ ↦ ?_⟩
    · have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
      have hj := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j)))
      exact hi.trans hj.symm
    · have hconst : cost = fun _ ↦ cost i := funext fun j ↦ hall j i
      rw [hconst, cohortMeanCost_const]; ring
  · have hle1 : Fintype.card ι ≤ 1 := by omega
    refine iff_of_true ?_ fun i j ↦ congrArg cost (Fintype.card_le_one_iff.mp hle1 i j)
    rw [cohortStdError_def]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0; simp
    · have h1 : Fintype.card ι = 1 := by omega
      rw [h1]; simp

/-- Strict positivity characterization: `0 < cohortStdError cost` iff at least two patients have
distinct costs. -/
theorem cohortStdError_pos_iff (cost : ι → ℝ) :
    0 < cohortStdError cost ↔ ∃ i j : ι, cost i ≠ cost j := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, cohortStdError_eq_zero_iff]
  simp only [cohortStdError_nonneg, true_and]
  push Not
  rfl

/-- Translation invariance of `cohortStdError`. -/
theorem cohortStdError_add_const (cost : ι → ℝ) (c : ℝ) :
    cohortStdError (fun i ↦ cost i + c) = cohortStdError cost := by
  by_cases hne : Nonempty ι
  · rw [cohortStdError_def, cohortStdError_def]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cohortMeanCost_add_const]; ring
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    simp [cohortStdError_def]

/-- Scaling homogeneity of `cohortStdError`. -/
theorem cohortStdError_const_mul (c : ℝ) (cost : ι → ℝ) :
    cohortStdError (fun i ↦ c * cost i) = |c| * cohortStdError cost := by
  rw [cohortStdError_def, cohortStdError_def]
  have hsum : (∑ i : ι, (c * cost i - cohortMeanCost (fun j ↦ c * cost j)) ^ 2) =
      c ^ 2 * ∑ i : ι, (cost i - cohortMeanCost cost) ^ 2 := by
    rw [cohortMeanCost_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end FiniteSample

end ClassificationAndCohortMetrics

end Papers.arxiv_2609_13000
