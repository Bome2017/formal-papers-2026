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

public import Papers.arxiv_2603_26628.Asymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Safety Feasibility Threshold, Phase Diagram, Witnesses, and Counterexamples

Formalizes the deterministic safety insensitivity implication, the Safety Feasibility Threshold
theorem, the $(\delta, \rho)$ phase-diagram partition, a non-degenerate continuous-service
$M/G/1$ + periodic-readiness joint witness, and compiling statement-discrepancy counterexamples for
Section IV of `arXiv:2603.26628v1`:

1. **Safety insensitivity of expectation-based metrics** (`exists_stochastic_safety_blind_witness`):
   for any $\mathrm{SFRT} > 0$ and $\varepsilon > 0$, existence of a probability space and
   response time $T \ge 0$ with $\mathbb{E}[T] < \varepsilon\,\mathrm{SFRT}$ and
   $\mathbb{P}(T > \mathrm{SFRT}) > 0$.
2. **Queue-stability equivalence and Safety Feasibility Threshold**:
   $\varrho(\rho \lambda_s) < \varepsilon \iff \rho \lambda_s / (\varepsilon \mu) < \delta$
   (`utilization_lt_iff_dutyCycle_gt`), exact characterization of `safeDutyThreshold`
   (`dutyCycle_safe_iff`), strict queue stability for $\alpha > 1$
   (`safeDutyThreshold_feasible_consequences`) and $\delta > \delta_{\mathrm{safe}}$
   (`safeDutyThreshold_strict_feasible_consequences`), strict USAM positivity, and infeasibility
   below $\delta_{\mathrm{safe}}$ (`infeasible_of_lt_safeDutyThreshold`).
3. **Phase-diagram partition** (`phaseDiagram_partition`): exhaustive and pairwise-disjoint
   classification of $(\delta, \rho)$ into safety-infeasible, queue-limited, and USAM-feasible
   regimes.
4. **Non-degenerate intended-domain witness and discrepancy counterexamples**:
   `uniformGatewayWitness_usam_asymptotic_and_pos` (continuous Uniform service on $[0.05, C_k]$\,ms
   across all 4 classes) and counterexamples `exists_not_wcrtBaseline_le_of_prio_le`,
   `erratum_thm1_requires_deterministic_slack`, `erratum_thm1_asympFreshness_tends_to_zero`, and
   `erratum_thm2_strict_stability_boundary_alpha_one`.

## Main declarations

- `Papers.arxiv_2603_26628.exists_stochastic_safety_blind_witness`,
  `Papers.arxiv_2603_26628.utilization_lt_iff_dutyCycle_gt`,
  `Papers.arxiv_2603_26628.dutyCycle_safe_iff`,
  `Papers.arxiv_2603_26628.safeDutyThreshold_feasible_consequences`,
  `Papers.arxiv_2603_26628.safeDutyThreshold_strict_feasible_consequences`,
  `Papers.arxiv_2603_26628.systemUsam_pos_of_feasible`,
  `Papers.arxiv_2603_26628.systemUsam_pos_of_wcrt_feasible`,
  `Papers.arxiv_2603_26628.infeasible_of_lt_safeDutyThreshold`,
  `Papers.arxiv_2603_26628.phaseDiagram_partition`.
- `Papers.arxiv_2603_26628.uniformGatewayWitness_usam_asymptotic_and_pos`,
  `Papers.arxiv_2603_26628.exists_not_wcrtBaseline_le_of_prio_le`,
  `Papers.arxiv_2603_26628.erratum_thm1_requires_deterministic_slack`,
  `Papers.arxiv_2603_26628.erratum_thm1_asympFreshness_tends_to_zero`,
  `Papers.arxiv_2603_26628.erratum_thm2_strict_stability_boundary_alpha_one`.

## Source correspondence

- Section IV (Safety Feasibility Threshold theorem and Fig. 6 phase diagram) of
  `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace Papers.arxiv_2603_26628

/-! ### 1. Safety Insensitivity, Duty-Cycle Thresholds, and Phase Diagram -/

section SafetyFeasibilityAndPhaseDiagram

/-- **Safety insensitivity of expectation-based metrics**: for every safety limit
$\mathrm{SFRT} > 0$ and every $\varepsilon > 0$, there exists a probability space $(\Omega, P)$
and a nonnegative integrable response time $T \ge 0$ satisfying
$\mathbb{E}[T] < \varepsilon\,\mathrm{SFRT}$ while $P(T > \mathrm{SFRT}) > 0$. -/
theorem exists_stochastic_safety_blind_witness {sfrt ε : ℝ} (hsfrt : 0 < sfrt) (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Ω → ℝ), Measurable T ∧ (∀ ω, 0 ≤ T ω) ∧ Integrable T P ∧
      (∫ ω, T ω ∂P) < ε * sfrt ∧ 0 < P.real {ω | sfrt < T ω} := by
  let p : ℝ := min (1 / 2 : ℝ) (ε / 4)
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_le_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_le_eps : p ≤ ε / 4 := min_le_right _ _
  have hp_le_one : p ≤ 1 := hp_le_half.trans (by norm_num)
  let P : Measure ℝ :=
    ENNReal.ofReal p • Measure.dirac (2 * sfrt) +
      ENNReal.ofReal (1 - p) • Measure.dirac 0
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_le_one), add_sub_cancel,
      ENNReal.ofReal_one]
  have h1 : Integrable (fun x : ℝ ↦ max 0 x)
      (ENNReal.ofReal p • Measure.dirac (2 * sfrt)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ max 0 x)
      (ENNReal.ofReal (1 - p) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have heq_int : ∫ x : ℝ, max 0 x ∂P = 2 * p * sfrt := by
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp_pos.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp_le_one)]
    simp only [smul_eq_mul, max_self, mul_zero, add_zero,
      max_eq_right (by linarith : 0 ≤ 2 * sfrt)]
    ring
  have hlt : ∫ x : ℝ, max 0 x ∂P < ε * sfrt := by
    rw [heq_int]
    have hmul : 2 * p * sfrt ≤ (ε / 2) * sfrt :=
      mul_le_mul_of_nonneg_right (by linarith) hsfrt.le
    linarith [mul_pos hε hsfrt]
  have htail : 0 < P.real {x : ℝ | sfrt < max 0 x} := by
    have hmeas_eq : P {x : ℝ | sfrt < max 0 x} = ENNReal.ofReal p := by
      have hm1 : Measure.dirac (2 * sfrt) {x : ℝ | sfrt < max 0 x} = 1 := by
        rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop))]
        have hmem : (2 * sfrt) ∈ {x : ℝ | sfrt < max 0 x} := by
          simp only [Set.mem_ofPred_eq]
          linarith [max_eq_right (by linarith : 0 ≤ 2 * sfrt)]
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hm2 : Measure.dirac (0 : ℝ) {x : ℝ | sfrt < max 0 x} = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop))]
        have hnmem : (0 : ℝ) ∉ {x : ℝ | sfrt < max 0 x} := by simp [not_lt.mpr hsfrt.le]
        rw [Set.indicator_of_notMem hnmem]
      dsimp only [P]
      rw [add_apply, smul_apply, smul_apply, hm1, hm2,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [Measure.real, hmeas_eq, ENNReal.toReal_ofReal hp_pos.le]
    exact hp_pos
  exact ⟨ℝ, inferInstance, P, hprob, (fun x ↦ max 0 x), by fun_prop,
    (fun x ↦ le_max_left 0 x), h1.add_measure h2, hlt, htail⟩

/-- Queue-stability equivalence: for $\mu > 0$, $\delta > 0$, and $\varepsilon > 0$,
$\varrho(\rho \lambda_s) < \varepsilon \iff \delta_{\mathrm{queue}}(\rho) < \delta$ (i.e.
$\delta > \rho \lambda_s / (\varepsilon \mu)$). -/
theorem utilization_lt_iff_dutyCycle_gt (ρ lamS : ℝ) {ε μ δ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hδ : 0 < δ) :
    utilization (ρ * lamS) μ δ < ε ↔ queueDutyThreshold ρ lamS ε μ < δ := by
  rw [utilization_def, effServiceRate_def, queueDutyThreshold_def,
    div_lt_iff₀ (mul_pos hμ hδ), div_lt_iff₀ (mul_pos hε hμ)]
  constructor <;> intro h <;> linarith

/-- **Safety feasibility threshold**: for $V_{\max} > 0$, a nonnegative receiver duty cycle
$\delta \ge 0$ satisfies both deterministic WCRT constraints $B_k(\delta) \le D_k$ ($\forall k$)
and the scaled queue-stability bound $\alpha \delta_{\mathrm{queue}} \le \delta$ if and only if
$\delta_{\mathrm{safe}} \le \delta$. -/
theorem dutyCycle_safe_iff {ι : Type*} [Fintype ι] [Nonempty ι] {Vmax : ℝ} (hV : 0 < Vmax)
    (δ ρmax lamS ε μ α : ℝ) (prio : ι → ℕ) (C D : ι → ℝ) :
    (0 ≤ δ ∧ (∀ k, wcrtBound Vmax δ prio C k ≤ D k) ∧
        α * queueDutyThreshold ρmax lamS ε μ ≤ δ) ↔
      safeDutyThreshold Vmax ρmax lamS ε μ α prio C D ≤ δ := by
  rw [safeDutyThreshold_def, max_le_iff, ← wcrtBound_le_iff_wcrtDutyThreshold_le hV δ prio C D]
  tauto

/-- **Feasibility consequences above `safeDutyThreshold` for $\alpha > 1$**: if
$\delta_{\mathrm{safe}} \le \delta$, $V_{\max}, \varepsilon, \mu, \lambda_s, \rho_{\max} > 0$,
and $\alpha > 1$, then $\delta > 0$, every class satisfies $B_k(\delta) \le D_k$, and every
$\rho \in [0, \rho_{\max}]$ satisfies strict queue stability $\varrho(\rho \lambda_s) <
\varepsilon$. -/
theorem safeDutyThreshold_feasible_consequences {ι : Type*} [Fintype ι] [Nonempty ι]
    {Vmax δ ρmax lamS ε μ α : ℝ} (hV : 0 < Vmax) (hε : 0 < ε) (hμ : 0 < μ)
    (hlamS : 0 < lamS) (hρmax : 0 < ρmax) (hα : 1 < α)
    (prio : ι → ℕ) (C D : ι → ℝ)
    (hsafe : safeDutyThreshold Vmax ρmax lamS ε μ α prio C D ≤ δ) :
    0 < δ ∧ (∀ k, wcrtBound Vmax δ prio C k ≤ D k) ∧
      queueDutyThreshold ρmax lamS ε μ < δ ∧
      ∀ ρ ∈ Icc 0 ρmax, utilization (ρ * lamS) μ δ < ε := by
  have hiff := (dutyCycle_safe_iff hV δ ρmax lamS ε μ α prio C D).mpr hsafe
  have hq_pos : 0 < queueDutyThreshold ρmax lamS ε μ := by
    rw [queueDutyThreshold_def]; positivity
  have hq_lt : queueDutyThreshold ρmax lamS ε μ < δ :=
    (lt_mul_of_one_lt_left hq_pos hα).trans_le hiff.2.2
  have hδ_pos : 0 < δ := hq_pos.trans hq_lt
  refine ⟨hδ_pos, hiff.2.1, hq_lt, fun ρ hρ ↦ ?_⟩
  rw [utilization_lt_iff_dutyCycle_gt ρ lamS hε hμ hδ_pos]
  have hle : queueDutyThreshold ρ lamS ε μ ≤ queueDutyThreshold ρmax lamS ε μ := by
    rw [queueDutyThreshold_def, queueDutyThreshold_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hρ.2 hlamS.le) (by positivity)
  exact hle.trans_lt hq_lt

/-- **Strict-margin feasibility consequences above `safeDutyThreshold` for $\alpha \ge 1$**: if
$\delta_{\mathrm{safe}} < \delta$, $V_{\max}, \varepsilon, \mu, \lambda_s > 0$, $\rho_{\max}
\ge 0$, and $\alpha \ge 1$, then $\delta > 0$, every class satisfies $B_k(\delta) \le D_k$, and
every $\rho \in [0, \rho_{\max}]$ satisfies $\varrho(\rho \lambda_s) < \varepsilon$. -/
theorem safeDutyThreshold_strict_feasible_consequences {ι : Type*} [Fintype ι] [Nonempty ι]
    {Vmax δ ρmax lamS ε μ α : ℝ} (hV : 0 < Vmax) (hε : 0 < ε) (hμ : 0 < μ)
    (hlamS : 0 < lamS) (hρmax : 0 ≤ ρmax) (hα : 1 ≤ α)
    (prio : ι → ℕ) (C D : ι → ℝ)
    (hsafe : safeDutyThreshold Vmax ρmax lamS ε μ α prio C D < δ) :
    0 < δ ∧ (∀ k, wcrtBound Vmax δ prio C k ≤ D k) ∧
      queueDutyThreshold ρmax lamS ε μ < δ ∧
      ∀ ρ ∈ Icc 0 ρmax, utilization (ρ * lamS) μ δ < ε := by
  have hiff := (dutyCycle_safe_iff hV δ ρmax lamS ε μ α prio C D).mpr hsafe.le
  have hq_nn : 0 ≤ queueDutyThreshold ρmax lamS ε μ := by
    rw [queueDutyThreshold_def]; positivity
  have hq_le_safe :
      queueDutyThreshold ρmax lamS ε μ ≤ safeDutyThreshold Vmax ρmax lamS ε μ α prio C D := by
    rw [safeDutyThreshold_def]
    exact (le_mul_of_one_le_left hq_nn hα).trans (le_max_right _ _)
  have hq_lt : queueDutyThreshold ρmax lamS ε μ < δ := hq_le_safe.trans_lt hsafe
  have hδ_pos : 0 < δ := hq_nn.trans_lt hq_lt
  refine ⟨hδ_pos, hiff.2.1, hq_lt, fun ρ hρ ↦ ?_⟩
  rw [utilization_lt_iff_dutyCycle_gt ρ lamS hε hμ hδ_pos]
  have hle : queueDutyThreshold ρ lamS ε μ ≤ queueDutyThreshold ρmax lamS ε μ := by
    rw [queueDutyThreshold_def, queueDutyThreshold_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hρ.2 hlamS.le) (by positivity)
  exact hle.trans_lt hq_lt

/-- Strict positivity of `systemUsam` whenever $0 < \Delta_{\mathrm{tar}}$, $0 < \mathrm{aos}$,
all $\Gamma_k > 0$, and every class satisfies $P(T_k > D_k) < 1$. -/
theorem systemUsam_pos_of_feasible {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {Δtar aos : ℝ} (hΔ : 0 < Δtar) (haos : 0 < aos) {P : Measure Ω}
    {T : ι → Ω → ℝ} {D Γ : ι → ℝ} (hΓ : ∀ k, 0 < Γ k)
    (hp : ∀ k, P {ω | D k < T k ω} < 1)
    (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ w₂ w₃ : ℝ) :
    0 < systemUsam Δtar aos P T D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ := by
  rw [systemUsam_def]
  exact usam_pos (freshnessFactor_pos hΔ haos) (reliabilityComp_pos T D hΓ hp)
    (safetyComp_pos Vmax δ prio C sfrtStar) w₁ w₂ w₃

/-- Strict positivity of `systemUsam` under deterministic WCRT feasibility at
$\delta \ge \delta_{\mathrm{safe}}$. -/
theorem systemUsam_pos_of_wcrt_feasible {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {Vmax δ ρmax lamS ε μ α Δtar aos : ℝ}
    (hV : 0 < Vmax) (hΔ : 0 < Δtar) (haos : 0 < aos) (P : Measure Ω)
    {V W S : ι → Ω → ℝ} (prio : ι → ℕ) {C D Γ : ι → ℝ}
    (hBound : ∀ k ω, responseTime (V k) (W k) (S k) ω ≤ wcrtBound Vmax δ prio C k)
    (hsafe : safeDutyThreshold Vmax ρmax lamS ε μ α prio C D ≤ δ)
    (hΓ : ∀ k, 0 < Γ k) (sfrtStar w₁ w₂ w₃ : ℝ) :
    0 < systemUsam Δtar aos P (fun k ω ↦ responseTime (V k) (W k) (S k) ω) D Γ
      Vmax δ prio C sfrtStar w₁ w₂ w₃ := by
  have hD := ((dutyCycle_safe_iff hV δ ρmax lamS ε μ α prio C D).mpr hsafe).2.1
  refine systemUsam_pos_of_feasible hΔ haos hΓ (fun k ↦ ?_) Vmax δ prio C sfrtStar w₁ w₂ w₃
  rw [measure_responseTime_gt_sfrt_eq_zero P k (hBound k) (hD k)]
  exact zero_lt_one

/-- **Infeasibility below `safeDutyThreshold`**: if $0 \le \delta < \delta_{\mathrm{safe}}$ with
$V_{\max} > 0$, then either some class violates $B_k(\delta) \le D_k$ or
$\delta < \alpha \delta_{\mathrm{queue}}$. -/
theorem infeasible_of_lt_safeDutyThreshold {ι : Type*} [Fintype ι] [Nonempty ι]
    {Vmax : ℝ} (hV : 0 < Vmax) {δ ρmax lamS ε μ α : ℝ} (hδ₀ : 0 ≤ δ)
    (prio : ι → ℕ) (C D : ι → ℝ)
    (hlt : δ < safeDutyThreshold Vmax ρmax lamS ε μ α prio C D) :
    (∃ k, D k < wcrtBound Vmax δ prio C k) ∨ δ < α * queueDutyThreshold ρmax lamS ε μ := by
  by_contra! hnot
  exact hlt.not_ge ((dutyCycle_safe_iff hV δ ρmax lamS ε μ α prio C D).mp
    ⟨hδ₀, fun k ↦ hnot.1 k, hnot.2⟩)

/-- **Phase-diagram trichotomy and mutual exclusivity in the $(\delta, \rho)$ plane**: for
$V_{\max}, \alpha, \varepsilon, \mu, \lambda_s > 0$ and $\delta \ge 0$, every $(\delta, \rho)$
belongs to at least one and at most one of the three regimes:
1. Safety-infeasible ($\exists k,\, D_k < B_k(\delta)$ and $\delta < \delta_{\mathrm{wcrt}}$),
2. Queue-limited ($\forall k,\, B_k(\delta) \le D_k$ and $\rho \ge \rho_{\mathrm{safe}}(\delta)$,
   equivalently $\delta \le \alpha \delta_{\mathrm{queue}}(\rho)$),
3. USAM-feasible ($\forall k,\, B_k(\delta) \le D_k$ and $\rho < \rho_{\mathrm{safe}}(\delta)$,
   equivalently $\alpha \delta_{\mathrm{queue}}(\rho) < \delta$). -/
theorem phaseDiagram_partition {ι : Type*} [Fintype ι] [Nonempty ι] {Vmax α ε μ lamS : ℝ}
    (hV : 0 < Vmax) (hα : 0 < α) (hε : 0 < ε) (hμ : 0 < μ) (hlamS : 0 < lamS)
    {δ ρ : ℝ} (hδ₀ : 0 ≤ δ) (prio : ι → ℕ) (C D : ι → ℝ) :
    let R₁ : Prop := (∃ k, D k < wcrtBound Vmax δ prio C k) ∧ δ < wcrtDutyThreshold Vmax prio C D
    let R₂ : Prop := (∀ k, wcrtBound Vmax δ prio C k ≤ D k) ∧ rhoSafe δ α ε μ lamS ≤ ρ ∧
      δ ≤ α * queueDutyThreshold ρ lamS ε μ
    let R₃ : Prop := (∀ k, wcrtBound Vmax δ prio C k ≤ D k) ∧ ρ < rhoSafe δ α ε μ lamS ∧
      α * queueDutyThreshold ρ lamS ε μ < δ
    (R₁ ∨ R₂ ∨ R₃) ∧ ¬ (R₁ ∧ R₂) ∧ ¬ (R₁ ∧ R₃) ∧ ¬ (R₂ ∧ R₃) := by
  intro R₁ R₂ R₃
  have hden : 0 < α * lamS := mul_pos hα hlamS
  have heq_iff : rhoSafe δ α ε μ lamS ≤ ρ ↔ δ ≤ α * queueDutyThreshold ρ lamS ε μ := by
    rw [rhoSafe_def, queueDutyThreshold_def, div_le_iff₀ hden]
    have hmul : α * (ρ * lamS / (ε * μ)) = (ρ * (α * lamS)) / (ε * μ) := by ring
    rw [hmul, le_div_iff₀ (mul_pos hε hμ)]
    constructor <;> intro h <;> linarith
  have hlt_iff : ρ < rhoSafe δ α ε μ lamS ↔ α * queueDutyThreshold ρ lamS ε μ < δ := by
    rw [← not_le, ← not_le, heq_iff]
  have hdisj12 : ¬ (R₁ ∧ R₂) := by
    rintro ⟨⟨⟨k, hk⟩, _⟩, ⟨hall, _⟩⟩
    exact hk.not_ge (hall k)
  have hdisj13 : ¬ (R₁ ∧ R₃) := by
    rintro ⟨⟨⟨k, hk⟩, _⟩, ⟨hall, _⟩⟩
    exact hk.not_ge (hall k)
  have hdisj23 : ¬ (R₂ ∧ R₃) := by
    rintro ⟨⟨_, hle, _⟩, ⟨_, hlt, _⟩⟩
    exact hlt.not_ge hle
  refine ⟨?_, hdisj12, hdisj13, hdisj23⟩
  by_cases hwcrt : δ < wcrtDutyThreshold Vmax prio C D
  · left
    refine ⟨?_, hwcrt⟩
    by_contra! hall
    exact hwcrt.not_ge ((wcrtBound_le_iff_wcrtDutyThreshold_le hV δ prio C D).mp ⟨hδ₀, hall⟩)
  · right
    have hbounds : ∀ k, wcrtBound Vmax δ prio C k ≤ D k :=
      ((wcrtBound_le_iff_wcrtDutyThreshold_le hV δ prio C D).mpr (not_lt.mp hwcrt)).2
    by_cases hrho : rhoSafe δ α ε μ lamS ≤ ρ
    · left; exact ⟨hbounds, hrho, heq_iff.mp hrho⟩
    · right
      have hrlt : ρ < rhoSafe δ α ε μ lamS := not_le.mp hrho
      exact ⟨hbounds, hrlt, hlt_iff.mp hrlt⟩

end SafetyFeasibilityAndPhaseDiagram

/-! ### 2. Non-Degenerate Intended-Domain Witness and Counterexamples -/

section WitnessAndCounterexamples

/-- **Non-degenerate intended-domain witness**: on the 4-class `TrafficClass` IoT gateway with
continuous Uniform service distributions $\mathrm{Unif}(0.05, C_k)$ on $[0.05, C_k]$\,ms across
all four classes, periodic readiness `periodicReadiness 1.5 0.25` ($\delta = 0.25 \ge
\delta_{\mathrm{safe}}$), arrival scale $\lambda_s = 120$, and industrial IoT mixture $\pi^{(C)}$,
duty-cycle feasibility holds, each class's service time has exact continuous law
$\mathrm{Unif}(0.05, C_k)$, $\mathbb{E}[W_k^{(q)}(\rho)] = O(\varrho(\rho))$, `systemUsam` is
strictly positive for small $\rho > 0$, and $\Psi(\rho) / \Psi_0(\rho) \to 1$ as $\rho \to 0^+$. -/
theorem uniformGatewayWitness_usam_asymptotic_and_pos :
    let Vmax : ℝ := 3 / 2
    let δ : ℝ := 1 / 4
    let μ : ℝ := 1000
    let lamS : ℝ := 120
    let mix : TrafficClass → ℝ
      | .M => 7 / 10 | .SC => 3 / 20 | .FC => 1 / 10 | .S => 1 / 20
    let C : TrafficClass → ℝ
      | .M => 1 / 5 | .SC => 3 / 20 | .FC => 3 / 25 | .S => 1 / 10
    let D : TrafficClass → ℝ
      | .M => 80 | .SC => 20 | .FC => 8 | .S => 5
    let Γ : TrafficClass → ℝ := fun _ ↦ 1
    let μS : TrafficClass → Measure ℝ := fun k ↦ TauCeti.Probability.uniformMeasure (1 / 20) (C k)
    let lam := linearArrivalRate lamS mix
    HasDutyCycle (periodicReadiness Vmax δ) δ ∧
      safeDutyThreshold Vmax (7 / 25) lamS (1 / 5) μ (137 / 100) trafficPriority C D ≤ δ ∧
      (∀ k ρ, (gatewayMeasure Vmax δ trafficPriority μS lam ρ).map (gatewayServiceTime C k) =
        μS k) ∧
      (∀ k, Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam k)
        (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ)) ∧
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < systemUsam 1
        (expectedAoS monitoringClasses monitoringClasses_nonempty lam
          (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
        (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
        (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
          (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 (17 / 50) (33 / 100)
          (33 / 100)) ∧
      Tendsto
        (fun ρ ↦
          systemUsam 1 (expectedAoS monitoringClasses monitoringClasses_nonempty lam
            (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
            (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
            (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
              (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 (17 / 50) (33 / 100)
              (33 / 100) /
          asympUsam monitoringClasses monitoringClasses_nonempty 1 lamS mix μ δ
            trafficPriority C Γ Vmax 6 (17 / 50) (33 / 100) (33 / 100) ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  intro Vmax δ μ lamS mix C D Γ μS lam
  have hVmax : 0 < Vmax := by norm_num [Vmax]
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  have hμ : 0 < μ := by norm_num [μ]
  have hlamS : 0 < lamS := by norm_num [lamS]
  have hprobS : ∀ j : TrafficClass, IsProbabilityMeasure (μS j) := fun j ↦ by
    dsimp only [μS]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure
      (by cases j <;> norm_num [C])
  have hS : ∀ j : TrafficClass, ∀ᵐ s ∂(μS j), 0 ≤ s ∧ s ≤ C j := fun j ↦ by
    have _ := hprobS j
    have hlt : (1 : ℝ) / 20 < C j := by cases j <;> norm_num [C]
    exact (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 / 20) (b := C j)).mono
      fun s hs ↦ ⟨by linarith [hs.1, hlt], hs.2⟩
  have hC : ∀ j : TrafficClass, 0 ≤ C j := fun j ↦ by cases j <;> norm_num [C]
  have hmix_nn : ∀ i : TrafficClass, 0 ≤ mix i := fun i ↦ by cases i <;> norm_num [mix]
  have hmix_sum : ∑ i : TrafficClass, mix i = 1 := by
    have huniv : (Finset.univ : Finset TrafficClass) = {.M, .SC, .FC, .S} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [mix]
  have hmix_pos : ∀ k ∈ monitoringClasses, 0 < mix k := by
    intro k hk; rw [mem_monitoringClasses] at hk; subst hk; norm_num [mix]
  have hD : ∀ k : TrafficClass, Vmax * (1 - δ) + C k < D k := fun k ↦ by
    cases k <;> norm_num [Vmax, δ, C, D]
  have hduty : HasDutyCycle (periodicReadiness Vmax δ) δ :=
    hasDutyCycle_periodicReadiness hVmax hδ0.le hδ1
  have hsafe_le :
      safeDutyThreshold Vmax (7 / 25) lamS (1 / 5) μ (137 / 100) trafficPriority C D ≤ δ := by
    rw [← dutyCycle_safe_iff hVmax δ (7 / 25) lamS (1 / 5) μ (137 / 100) trafficPriority C D]
    refine ⟨hδ0.le, fun k ↦ ?_, ?_⟩
    · cases k <;>
        simp only [wcrtBound_def, wcrtBaseline_M, wcrtBaseline_SC, wcrtBaseline_FC,
          wcrtBaseline_S, Vmax, δ, C, D] <;> norm_num
    · rw [queueDutyThreshold_def]; norm_num [lamS, μ]
  have hlam : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lam i ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ i
    dsimp only [lam]; rw [linearArrivalRate_def]
    exact mul_nonneg (mul_nonneg hρ.le hlamS.le) (hmix_nn i)
  have hUtil := tendsto_utilization_linearArrivalRate_zero lamS mix hmix_sum hμ hδ0
  have hRatio := tendsto_systemUsam_div_asympUsam_linear (Γ := Γ) monitoringClasses
    monitoringClasses_nonempty one_pos hVmax hμ hδ0 hδ1 hlamS hmix_nn hmix_sum hmix_pos
    trafficPriority μS hS hC hD (fun _ ↦ by norm_num [Γ]) 6 (17 / 50) (33 / 100) (33 / 100)
  have hPos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < systemUsam 1
      (expectedAoS monitoringClasses monitoringClasses_nonempty lam
        (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
      (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
      (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
        (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 (17 / 50) (33 / 100)
        (33 / 100) := by
    have htop := tendsto_asympExpectedAoS_atTop monitoringClasses monitoringClasses_nonempty
      hlamS hmix_pos hμ hδ0
    have hasym_pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        0 < asympUsam monitoringClasses monitoringClasses_nonempty 1 lamS mix μ δ
          trafficPriority C Γ Vmax 6 (17 / 50) (33 / 100) (33 / 100) ρ := by
      filter_upwards [htop.eventually_gt_atTop 0] with ρ ha0
      rw [asympUsam_def]
      exact usam_pos (by rw [asympFreshness_def]; exact freshnessFactor_pos one_pos ha0)
        ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun _ _ ↦ by norm_num [Γ])
        (safetyComp_pos Vmax δ trafficPriority C 6) _ _ _
    filter_upwards [hRatio.eventually (eventually_gt_nhds zero_lt_one), hasym_pos]
      with ρ hr_pos ha_pos
    have hmul := mul_pos hr_pos ha_pos
    rwa [div_mul_cancel₀ _ ha_pos.ne'] at hmul
  exact ⟨hduty, hsafe_le,
    (fun k ρ ↦ map_gatewayServiceTime_eq hVmax δ trafficPriority μS lam ρ k (hS k)),
    (fun k ↦ isBigO_gatewayExpectedQueueDelay_utilization hVmax hμ hδ0 trafficPriority μS hS
      hlam hUtil k),
    hPos, hRatio⟩

/-- Sharpness of `Function.Injective prio` in `wcrtBaseline_le_of_prio_le`: tied priorities with
distinct service times can reverse `wcrtBaseline`. -/
theorem exists_not_wcrtBaseline_le_of_prio_le :
    ∃ (ι : Type) (_ : Fintype ι) (prio : ι → ℕ) (C : ι → ℝ) (j k : ι),
      (∀ i, 0 ≤ C i) ∧ prio j ≤ prio k ∧ wcrtBaseline prio C j < wcrtBaseline prio C k := by
  refine ⟨Bool, inferInstance, fun _ ↦ 0, fun b ↦ if b then 1 else 0, false, true, ?_, le_rfl, ?_⟩
  · intro b; cases b <;> norm_num
  · simp [wcrtBaseline_def, higherPrioritySet_def]

/-- **Deterministic-slack counterexample for Infrastructure-Dominated Timeliness**: on the 4-class
`TrafficClass` gateway carrier `gatewayMeasure` with periodic readiness ($V_{\max} = 2$,
$\delta = 1/2$), continuous Uniform service $\mathrm{Unif}(7/8, 1)$ on $[0, 1]$, positive
deadlines $C_k < D_k$ ($D_S = 3/2$, $D_k = 10$ for $k \neq S$), weights $(0, 1, 0)$, and
$\Gamma_k = 1$, utilization vanishes ($\varrho(\rho) \to 0$), yet because deterministic slack
$D_S > V_{\max}(1 - \delta) + C_S$ fails ($3/2 < 2(1 - 1/2) + 1 = 2$), $\Psi(\rho) \le 13 / 16$
for all $\rho > 0$ while $\Psi_0(\rho) = 1$, refuting $\Psi(\rho) \to \Psi_0$. -/
theorem erratum_thm1_requires_deterministic_slack :
    let Vmax : ℝ := 2
    let δ : ℝ := 1 / 2
    let μ : ℝ := 1000
    let lamS : ℝ := 120
    let mix : TrafficClass → ℝ
      | .M => 7 / 10 | .SC => 3 / 20 | .FC => 1 / 10 | .S => 1 / 20
    let C : TrafficClass → ℝ := fun _ ↦ 1
    let D : TrafficClass → ℝ
      | .S => 3 / 2 | _ => 10
    let Γ : TrafficClass → ℝ := fun _ ↦ 1
    let μS : TrafficClass → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure (7 / 8) 1
    let lam := linearArrivalRate lamS mix
    HasDutyCycle (periodicReadiness Vmax δ) δ ∧
      (∀ k, 0 < C k ∧ C k < D k) ∧
      Tendsto (fun ρ ↦ utilization (aggArrivalRate lam ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ ρ > 0, systemUsam 1
        (expectedAoS monitoringClasses monitoringClasses_nonempty lam
          (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
        (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
        (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
          (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 0 1 0 ≤ 13 / 16) ∧
      (∀ ρ > 0, asympUsam monitoringClasses monitoringClasses_nonempty 1 lamS mix μ δ
        trafficPriority C Γ Vmax 6 0 1 0 ρ = 1) ∧
      ¬ Tendsto (fun ρ ↦ systemUsam 1
        (expectedAoS monitoringClasses monitoringClasses_nonempty lam
          (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
        (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
        (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
          (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 0 1 0)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  intro Vmax δ μ lamS mix C D Γ μS lam
  have hduty : HasDutyCycle (periodicReadiness Vmax δ) δ :=
    hasDutyCycle_periodicReadiness (by norm_num [Vmax]) (by norm_num [δ]) (by norm_num [δ])
  have hCD : ∀ k, 0 < C k ∧ C k < D k := fun k ↦ by cases k <;> norm_num [C, D]
  have hmix_sum : ∑ k : TrafficClass, mix k = 1 := by
    have huniv : (Finset.univ : Finset TrafficClass) = {.M, .SC, .FC, .S} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [mix]
  have hutil0 := tendsto_utilization_linearArrivalRate_zero lamS mix hmix_sum
    (by norm_num [μ] : 0 < μ) (by norm_num [δ] : 0 < δ)
  have hprobU : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (7 / 8) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprobS : ∀ j : TrafficClass, IsProbabilityMeasure (μS j) := fun _ ↦ hprobU
  have hprobV : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Vmax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num [Vmax])
  have htail_ge : ∀ ρ, (3 / 16 : ℝ) ≤ (gatewayMeasure Vmax δ trafficPriority μS lam ρ).real
      {ω | D .S < responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay .S)
        (gatewayServiceTime C .S) ω} := by
    intro ρ
    let Pρ := gatewayMeasure Vmax δ trafficPriority μS lam ρ
    have _ : IsProbabilityMeasure Pρ :=
      isProbabilityMeasure_gatewayMeasure (by norm_num [Vmax]) δ trafficPriority μS lam ρ
    let E : Set (GatewaySpace TrafficClass) :=
      Ioo (1 : ℝ) (11 / 8) ×ˢ (Set.univ ×ˢ {f : TrafficClass → ℝ | f .S ∈ Ioc (7 / 8 : ℝ) 1})
    have hsub : E ⊆ {ω | D .S < responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay .S)
        (gatewayServiceTime C .S) ω} := by
      rintro ⟨t, w, s⟩ ⟨⟨ht1, ht2⟩, -, hsS⟩
      have hact : periodicActivationDelay Vmax δ t = 2 - t := by
        dsimp only [Vmax, δ]
        rw [periodicActivationDelay_def,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith))]
        ring
      have hserv : max 0 (min (C .S) (s .S)) = s .S := by
        dsimp only [C]
        rw [min_eq_right hsS.2, max_eq_right (by linarith [hsS.1])]
      have hwait : 0 ≤ max 0 (w .S) := le_max_left 0 _
      simp only [Set.mem_ofPred_eq, responseTime_def, gatewayActDelay_def, gatewayQueueDelay_def,
        gatewayServiceTime_def, hact, hserv, D]
      linarith [hsS.1]
    have hS_full : (Measure.pi μS) {f : TrafficClass → ℝ | f .S ∈ Ioc (7 / 8 : ℝ) 1} = 1 := by
      have hmp := measurePreserving_eval (μ := μS) TrafficClass.S
      have hpre : {f : TrafficClass → ℝ | f .S ∈ Ioc (7 / 8 : ℝ) 1} =
          (Function.eval TrafficClass.S) ⁻¹' Ioc (7 / 8 : ℝ) 1 := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioc, hmp.map_eq]
      dsimp only [μS]
      have huniv_eq : (TauCeti.Probability.uniformMeasure (7 / 8) 1) (Ioc (7 / 8) 1) =
          (TauCeti.Probability.uniformMeasure (7 / 8) 1) Set.univ := by
        rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
          Set.inter_self, Set.univ_inter]
      rw [huniv_eq, measure_univ]
    have hIoo : (TauCeti.Probability.uniformMeasure 0 Vmax) (Ioo (1 : ℝ) (11 / 8)) =
        ENNReal.ofReal (3 / 16) := by
      have hinter : Ioo (1 : ℝ) (11 / 8) ∩ Ioc (0 : ℝ) 2 = Ioo 1 (11 / 8) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, by linarith, by linarith⟩⟩
      dsimp only [Vmax]
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioo,
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hE_real : Pρ.real E = 3 / 16 := by
      dsimp only [Pρ, E]
      rw [Measure.real, gatewayMeasure_def, Measure.prod_prod, Measure.prod_prod,
        measure_univ, hS_full, one_mul, mul_one, hIoo, ENNReal.toReal_ofReal (by norm_num)]
    calc (3 / 16 : ℝ) = Pρ.real E := hE_real.symm
      _ ≤ Pρ.real {ω | D .S < responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay .S)
            (gatewayServiceTime C .S) ω} := measureReal_mono hsub
  have hsys_le : ∀ ρ > 0, systemUsam 1
      (expectedAoS monitoringClasses monitoringClasses_nonempty lam
        (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
      (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
      (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
        (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 0 1 0 ≤ 13 / 16 := by
    intro ρ _
    rw [systemUsam_def, usam_def, Real.rpow_zero, one_mul, Real.rpow_zero, mul_one,
      Real.rpow_one, reliabilityComp_def]
    refine (Finset.inf'_le (fun k ↦ spdp (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
      (responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k) (gatewayServiceTime C k))
      (D k) (Γ k)) (Finset.mem_univ .S)).trans ?_
    rw [spdp_def]
    linarith [htail_ge ρ, show Γ .S = 1 from rfl]
  have hasym_eq : ∀ ρ > 0, asympUsam monitoringClasses monitoringClasses_nonempty 1 lamS mix μ δ
      trafficPriority C Γ Vmax 6 0 1 0 ρ = 1 := by
    intro ρ _
    have hΓeq : Finset.univ.inf' Finset.univ_nonempty Γ = 1 :=
      le_antisymm (Finset.inf'_le Γ (Finset.mem_univ .S))
        ((Finset.le_inf'_iff Finset.univ_nonempty Γ).mpr fun _ _ ↦ le_rfl)
    rw [asympUsam_def, usam_zero_weight_one, hΓeq, Real.one_rpow, Real.rpow_zero, mul_one]
  have hnot_lim : ¬ Tendsto (fun ρ ↦ systemUsam 1
      (expectedAoS monitoringClasses monitoringClasses_nonempty lam
        (gatewayExpectedQueueDelay Vmax δ trafficPriority μS lam) μ δ ρ)
      (gatewayMeasure Vmax δ trafficPriority μS lam ρ)
      (fun k ↦ responseTime (gatewayActDelay Vmax δ) (gatewayQueueDelay k)
        (gatewayServiceTime C k)) D Γ Vmax δ trafficPriority C 6 0 1 0)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro htend
    have hle1 : (1 : ℝ) ≤ 13 / 16 :=
      le_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact hsys_le ρ hρ)
    linarith
  exact ⟨hduty, hCD, hutil0, hsys_le, hasym_eq, hnot_lim⟩

/-- **Vanishing literal limit of $F_0(\rho)$ and $\Psi_0(\rho)$ when $w_1 > 0$**: whenever
$\mathcal{K}_M \neq \emptyset$, $\Delta_{\mathrm{tar}} > 0$, $\lambda_s > 0$, $\pi_k > 0$
($k \in \mathcal{K}_M$), $\mu > 0$, $\delta > 0$, and $w_1 > 0$, both $F_0(\rho) \to 0$ and
$\Psi_0(\rho) \to 0$ as $\rho \to 0^+$. -/
theorem erratum_thm1_asympFreshness_tends_to_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (Km : Finset ι) (hKm : Km.Nonempty) {Δtar lamS : ℝ} (hΔ : 0 < Δtar) (hlamS : 0 < lamS)
    {mix : ι → ℝ} (hmix : ∀ k ∈ Km, 0 < mix k) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (prio : ι → ℕ) (C Γ : ι → ℝ) (Vmax sfrtStar : ℝ) {w₁ : ℝ} (hw₁ : 0 < w₁) (w₂ w₃ : ℝ) :
    Tendsto (asympFreshness Km hKm Δtar lamS mix μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hF0 := tendsto_asympFreshness_zero Km hKm hΔ hlamS hmix hμ hδ
  refine ⟨hF0, ?_⟩
  have hrew : asympUsam Km hKm Δtar lamS mix μ δ prio C Γ Vmax sfrtStar w₁ w₂ w₃ =
      fun ρ ↦ (asympFreshness Km hKm Δtar lamS mix μ δ ρ) ^ w₁ *
        (Finset.univ.inf' Finset.univ_nonempty Γ) ^ w₂ *
        (safetyComp Vmax δ prio C sfrtStar) ^ w₃ := by
    ext ρ; rw [asympUsam_def, usam_def]
  rw [hrew]
  simpa using ((hF0.rpow_const_nhds_zero hw₁).mul_const
    ((Finset.univ.inf' Finset.univ_nonempty Γ) ^ w₂)).mul_const
    ((safetyComp Vmax δ prio C sfrtStar) ^ w₃)

/-- **Strict queue-stability boundary counterexample at $\alpha = 1$**: under the Section V
parameters with $\alpha = 1$, $\delta = \delta_{\mathrm{safe}} = \delta_{\mathrm{queue}} = 0.168$
satisfies $\delta_{\mathrm{safe}} \le \delta$ and all WCRT constraints $B_k(\delta) \le D_k$, yet
violates the strict queue-stability condition $\delta > \rho_{\max} \lambda_s / (\varepsilon \mu)$
with $\varrho(\rho_{\max}) = \varepsilon$. -/
theorem erratum_thm2_strict_stability_boundary_alpha_one :
    let Vmax : ℝ := 3 / 2
    let ρmax : ℝ := 7 / 25
    let lamS : ℝ := 120
    let ε : ℝ := 1 / 5
    let μ : ℝ := 1000
    let mix : TrafficClass → ℝ
      | .M => 7 / 10 | .SC => 3 / 20 | .FC => 1 / 10 | .S => 1 / 20
    let C : TrafficClass → ℝ
      | .M => 1 / 5 | .SC => 3 / 20 | .FC => 3 / 25 | .S => 1 / 10
    let D : TrafficClass → ℝ
      | .M => 80 | .SC => 20 | .FC => 8 | .S => 5
    let δ : ℝ := safeDutyThreshold Vmax ρmax lamS ε μ 1 trafficPriority C D
    δ = 21 / 125 ∧
      safeDutyThreshold Vmax ρmax lamS ε μ 1 trafficPriority C D ≤ δ ∧
      (∀ k, wcrtBound Vmax δ trafficPriority C k ≤ D k) ∧
      ¬ (queueDutyThreshold ρmax lamS ε μ < δ) ∧
      utilization (aggArrivalRate (linearArrivalRate lamS mix) ρmax) μ δ = ε := by
  intro Vmax ρmax lamS ε μ mix C D δ
  have hVmax : 0 < Vmax := by norm_num [Vmax]
  have hq : queueDutyThreshold ρmax lamS ε μ = 21 / 125 := by
    rw [queueDutyThreshold_def]; norm_num [ρmax, lamS, ε, μ]
  have hwcrt_le : ∀ k, wcrtBound Vmax (21 / 125) trafficPriority C k ≤ D k := fun k ↦ by
    cases k <;>
      simp only [wcrtBound_def, wcrtBaseline_M, wcrtBaseline_SC, wcrtBaseline_FC,
        wcrtBaseline_S, Vmax, C, D] <;> norm_num
  have hwcrt_thresh_le : wcrtDutyThreshold Vmax trafficPriority C D ≤ 21 / 125 :=
    (wcrtBound_le_iff_wcrtDutyThreshold_le hVmax _ _ _ _).mp ⟨by norm_num, hwcrt_le⟩
  have hδ : δ = 21 / 125 := by
    dsimp only [δ]
    rw [safeDutyThreshold_def, one_mul, hq, max_eq_right hwcrt_thresh_le]
  have hmix_sum : ∑ k : TrafficClass, mix k = 1 := by
    have huniv : (Finset.univ : Finset TrafficClass) = {.M, .SC, .FC, .S} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [mix]
  have hutil : utilization (aggArrivalRate (linearArrivalRate lamS mix) ρmax) μ δ = ε := by
    rw [utilization_linearArrivalRate lamS mix hmix_sum (by norm_num [μ]) (by rw [hδ]; norm_num)
      ρmax, hδ]
    norm_num [lamS, μ, ρmax, ε]
  exact ⟨hδ, le_rfl, (hδ ▸ hwcrt_le), by rw [hδ, hq]; exact lt_irrefl _, hutil⟩

end WitnessAndCounterexamples

end Papers.arxiv_2603_26628

end
