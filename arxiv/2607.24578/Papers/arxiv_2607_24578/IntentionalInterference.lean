module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.RayleighOutage

/-!
# Co-Located Intentional Interference and Worst-Case Eavesdropper Outage Cap

Formalizes the co-located transmit-antenna simplification (`\Omega_{\mathrm{AN}} = \Omega`) of
Section V-A and the infinite-channel-gain worst-case eavesdropper analysis (`\Omega_{\mathrm{E}}
\to \infty`) of Section V-D of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication
Security via Temporal Dependency* (`arXiv:2607.24578v1`) under standard Lean axioms.

## Main declarations

* `packetSuccessColocated` and `packetSuccessGeneral_same_gain`: co-located antenna simplification
  ($\Omega_{\mathrm{AN}} = \Omega$), sharp $(0, 1)$ range bounds, strict monotonicity in
  transmit power $P$, large-scale channel gain $\Omega$, and power-allocation factor $\alpha$, and
  vanishing limits as $P \to 0^+$ and $\alpha \to 0^+$.
* `packetSuccessEveWorstCase`, `tendsto_packetSuccessColocated_gain_atTop`, and
  `packetSuccessColocated_le_eveWorstCase`: worst-case eavesdropper limit
  $\mathrm{P}_{\mathrm{E}}^{\infty}(\alpha, R_t) = \frac{\alpha}{\alpha +
  \nu(R_t)(1 - \alpha)}$ as $\Omega_{\mathrm{E}} \to \infty$, uniform upper bound across
  all finite channel gains, strict capping below $1$ for $\alpha \in (0, 1)$, and concrete
  Section VI evaluations.

## Source correspondence

* Section V-A, `\label{eq:PtP_P_succ}`: `packetSuccessColocated`,
  `packetSuccessGeneral_same_gain`, `measureReal_rayleighPairMeasure_same_gain_channelSINR`.
* Section V-D, `\label{eq:PtP_P_succ_Eve_upperbound}`: `packetSuccessEveWorstCase`,
  `tendsto_packetSuccessColocated_gain_atTop`, `packetSuccessColocated_le_eveWorstCase`,
  `strictMonoOn_packetSuccessEveWorstCase_alloc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal ComplexOrder Matrix

/-! ### 4. Co-Located Antenna Simplification and Worst-Case Eavesdropper Limit -/

section ColocatedAndWorstCase

/-- Simplified packet success probability under co-located transmit antennas
($\Omega_{\mathrm{AN}} = \Omega$). -/
def packetSuccessColocated (α P Ω σSq Rt : ℝ) : ℝ :=
  α * Real.exp (- (sinrThreshold Rt * σSq) / (α * P * Ω)) /
    (α + sinrThreshold Rt * (1 - α))

/-- Definitional unfolding of `packetSuccessColocated`. -/
theorem packetSuccessColocated_def (α P Ω σSq Rt : ℝ) :
    packetSuccessColocated α P Ω σSq Rt =
      α * Real.exp (- (sinrThreshold Rt * σSq) / (α * P * Ω)) /
        (α + sinrThreshold Rt * (1 - α)) := (rfl)

/-- Worst-case eavesdropper packet success probability in the infinite-channel-gain limit
$\Omega_{\mathrm{E}} \to \infty$:
$\mathrm{P}_{\mathrm{E}}^{\infty}(\alpha, R_t) = \frac{\alpha}{\alpha + \nu(R_t)(1 - \alpha)}$. -/
def packetSuccessEveWorstCase (α Rt : ℝ) : ℝ :=
  α / (α + sinrThreshold Rt * (1 - α))

/-- Definitional unfolding of `packetSuccessEveWorstCase`. -/
theorem packetSuccessEveWorstCase_def (α Rt : ℝ) :
    packetSuccessEveWorstCase α Rt = α / (α + sinrThreshold Rt * (1 - α)) := (rfl)

/-- Co-located antenna simplification: when $\Omega > 0$ and $\alpha > 0$, `packetSuccessGeneral`
at equal gains $\Omega_{\mathrm{sig}} = \Omega_{\mathrm{an}} = \Omega$ reduces to
`packetSuccessColocated`. -/
theorem packetSuccessGeneral_same_gain {α : ℝ} (P : ℝ) {Ω : ℝ} (σSq Rt : ℝ)
    (hα : 0 < α) (hΩ : 0 < Ω) :
    packetSuccessGeneral α P Ω Ω σSq Rt = packetSuccessColocated α P Ω σSq Rt := by
  rw [packetSuccessGeneral_def, packetSuccessColocated_def]
  have hfrac : 1 + sinrThreshold Rt * (1 - α) * Ω / (α * Ω) =
      (α + sinrThreshold Rt * (1 - α)) / α := by
    field_simp [hα.ne', hΩ.ne']
  rw [hfrac, div_div_eq_mul_div, mul_comm (Real.exp _) α]

/-- Exact packet success probability under co-located Rayleigh fading
(`rayleighPairMeasure Ω Ω`). -/
theorem measureReal_rayleighPairMeasure_same_gain_channelSINR {α P Ω σSq Rt : ℝ}
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt)
    (hden : 0 < σSq ∨ α < 1) :
    (rayleighPairMeasure Ω Ω).real
        { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) } =
      packetSuccessColocated α P Ω σSq Rt := by
  rw [measureReal_rayleighPairMeasure_channelSINR hP hα hΩ hΩ hσ hRt hden,
    packetSuccessGeneral_same_gain P σSq Rt hα.1 hΩ]

/-- Multiplicative factorization of `packetSuccessColocated` into `packetSuccessEveWorstCase` and
the thermal-noise exponential attenuation factor. -/
theorem packetSuccessColocated_eq_worstCase_mul_exp (α P Ω σSq Rt : ℝ) :
    packetSuccessColocated α P Ω σSq Rt =
      packetSuccessEveWorstCase α Rt * Real.exp (- (sinrThreshold Rt * σSq) / (α * P * Ω)) := by
  rw [packetSuccessColocated_def, packetSuccessEveWorstCase_def, div_mul_eq_mul_div]

@[simp, grind =] theorem packetSuccessColocated_one_alloc (P Ω σSq Rt : ℝ) :
    packetSuccessColocated 1 P Ω σSq Rt =
      Real.exp (- (sinrThreshold Rt * σSq) / (P * Ω)) := by simp [packetSuccessColocated]

/-- At zero target rate $R_t = 0$ and $\alpha \ne 0$, `packetSuccessColocated` equals $1$. -/
theorem packetSuccessColocated_zero_rate {α : ℝ} (hα : α ≠ 0) (P Ω σSq : ℝ) :
    packetSuccessColocated α P Ω σSq 0 = 1 := by simp [packetSuccessColocated, div_self hα]

@[simp, grind =] theorem packetSuccessEveWorstCase_one_alloc (Rt : ℝ) :
    packetSuccessEveWorstCase 1 Rt = 1 := by simp [packetSuccessEveWorstCase]

@[simp, grind =] theorem packetSuccessEveWorstCase_zero_alloc (Rt : ℝ) :
    packetSuccessEveWorstCase 0 Rt = 0 := by simp [packetSuccessEveWorstCase]

/-- At zero target rate $R_t = 0$ and $\alpha \ne 0$, `packetSuccessEveWorstCase` equals $1$. -/
theorem packetSuccessEveWorstCase_zero_rate {α : ℝ} (hα : α ≠ 0) :
    packetSuccessEveWorstCase α 0 = 1 := by simp [packetSuccessEveWorstCase, div_self hα]

private lemma colocatedDenom_pos_of_Ioc {α Rt : ℝ} (hα : α ∈ Ioc 0 1) (hRt : 0 ≤ Rt) :
    0 < α + sinrThreshold Rt * (1 - α) := by
  have hα0 : 0 < α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hν : 0 ≤ sinrThreshold Rt := sinrThreshold_nonneg hRt
  positivity

private lemma colocatedDenom_pos_of_Icc {α Rt : ℝ} (hα : α ∈ Icc 0 1) (hRt : 0 < Rt) :
    0 < α + sinrThreshold Rt * (1 - α) := by
  rcases hα.1.eq_or_lt with rfl | hαpos
  · simpa using sinrThreshold_pos hRt
  · exact colocatedDenom_pos_of_Ioc ⟨hαpos, hα.2⟩ hRt.le

private lemma exp_neg_div_le_of_le {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    Real.exp (-a / b₁) ≤ Real.exp (-a / b₂) := by
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ha hb₁ hb

/-- Strict positivity of `packetSuccessEveWorstCase` for $\alpha \in (0, 1]$ and $R_t \ge 0$. -/
theorem packetSuccessEveWorstCase_pos {α Rt : ℝ} (hα : α ∈ Ioc 0 1) (hRt : 0 ≤ Rt) :
    0 < packetSuccessEveWorstCase α Rt :=
  div_pos hα.1 (colocatedDenom_pos_of_Ioc hα hRt)

/-- Upper bound $\mathrm{packetSuccessEveWorstCase}(\alpha, R_t) \le 1$ for $\alpha \in [0, 1]$
and $R_t \ge 0$. -/
theorem packetSuccessEveWorstCase_le_one {α Rt : ℝ} (hα : α ∈ Icc 0 1) (hRt : 0 ≤ Rt) :
    packetSuccessEveWorstCase α Rt ≤ 1 := by
  rcases hα.1.eq_or_lt with rfl | hαpos
  · simp
  · rw [packetSuccessEveWorstCase_def, div_le_one (colocatedDenom_pos_of_Ioc ⟨hαpos, hα.2⟩ hRt)]
    linarith [mul_nonneg (sinrThreshold_nonneg hRt) (sub_nonneg.mpr hα.2)]

/-- Intentional-interference cap: for $0 < \alpha < 1$ and $R_t > 0$, Eve's worst-case packet
success probability is strictly less than $1$. -/
theorem packetSuccessEveWorstCase_lt_one {α Rt : ℝ} (hα : α ∈ Ioo 0 1) (hRt : 0 < Rt) :
    packetSuccessEveWorstCase α Rt < 1 := by
  rw [packetSuccessEveWorstCase_def,
    div_lt_one (colocatedDenom_pos_of_Ioc ⟨hα.1, hα.2.le⟩ hRt.le)]
  linarith [mul_pos (sinrThreshold_pos hRt) (sub_pos.mpr hα.2)]

/-- Under strict intentional interference $\alpha \in (0, 1)$ and $R_t > 0$,
`packetSuccessEveWorstCase α Rt` lies strictly in $(0, 1)$. -/
theorem packetSuccessEveWorstCase_mem_Ioo {α Rt : ℝ} (hα : α ∈ Ioo 0 1) (hRt : 0 < Rt) :
    packetSuccessEveWorstCase α Rt ∈ Ioo 0 1 :=
  ⟨packetSuccessEveWorstCase_pos ⟨hα.1, hα.2.le⟩ hRt.le,
    packetSuccessEveWorstCase_lt_one hα hRt⟩

/-- Monotonicity of `α ↦ packetSuccessEveWorstCase α Rt` on `(0, 1]` for $R_t \ge 0$. -/
theorem monotoneOn_packetSuccessEveWorstCase_alloc {Rt : ℝ} (hRt : 0 ≤ Rt) :
    MonotoneOn (fun α ↦ packetSuccessEveWorstCase α Rt) (Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only
  rw [packetSuccessEveWorstCase_def, packetSuccessEveWorstCase_def,
    div_le_div_iff₀ (colocatedDenom_pos_of_Ioc hα₁ hRt) (colocatedDenom_pos_of_Ioc hα₂ hRt)]
  linarith [mul_nonneg (sinrThreshold_nonneg hRt) (sub_nonneg.mpr hle)]

/-- Strict monotonicity of `α ↦ packetSuccessEveWorstCase α Rt` on $[0, 1]$ whenever $R_t > 0$. -/
theorem strictMonoOn_packetSuccessEveWorstCase_alloc {Rt : ℝ} (hRt : 0 < Rt) :
    StrictMonoOn (fun α ↦ packetSuccessEveWorstCase α Rt) (Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [packetSuccessEveWorstCase_def, packetSuccessEveWorstCase_def,
    div_lt_div_iff₀ (colocatedDenom_pos_of_Icc hα₁ hRt) (colocatedDenom_pos_of_Icc hα₂ hRt)]
  linarith [mul_pos (sinrThreshold_pos hRt) (sub_pos.mpr hlt)]

/-- Continuity of `α ↦ packetSuccessEveWorstCase α Rt` on $[0, 1]$ for $R_t > 0$. -/
theorem continuousOn_packetSuccessEveWorstCase_alloc {Rt : ℝ} (hRt : 0 < Rt) :
    ContinuousOn (fun α ↦ packetSuccessEveWorstCase α Rt) (Icc 0 1) := by
  unfold packetSuccessEveWorstCase
  refine ContinuousOn.div continuousOn_id
    (continuousOn_id.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    fun α hα ↦ (colocatedDenom_pos_of_Icc hα hRt).ne'

/-- Every target worst-case eavesdropper packet success probability $p \in [0, 1]$ is achieved at a
unique power-allocation factor $\alpha \in [0, 1]$ when $R_t > 0$. -/
theorem existsUnique_alloc_packetSuccessEveWorstCase_eq {Rt p : ℝ} (hRt : 0 < Rt)
    (hp : p ∈ Icc 0 1) :
    ∃! α, α ∈ Icc 0 1 ∧ packetSuccessEveWorstCase α Rt = p := by
  have hν : 0 < sinrThreshold Rt := sinrThreshold_pos hRt
  let D : ℝ := p * sinrThreshold Rt + (1 - p)
  have hD : 0 < D := by
    rcases hp.1.eq_or_lt with rfl | hp_pos
    · simp [D]
    · have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      positivity
  let α₀ : ℝ := p * sinrThreshold Rt / D
  have hα₀_mem : α₀ ∈ Icc 0 1 :=
    ⟨div_nonneg (mul_nonneg hp.1 hν.le) hD.le, (div_le_one hD).mpr (by linarith [hp.2])⟩
  have hden_eq : α₀ + sinrThreshold Rt * (1 - α₀) = sinrThreshold Rt / D := by
    rw [eq_div_iff hD.ne']
    have hαD : α₀ * D = p * sinrThreshold Rt := div_mul_cancel₀ _ hD.ne'
    have hD_def : D = p * sinrThreshold Rt + (1 - p) := rfl
    linear_combination (1 - sinrThreshold Rt) * hαD + sinrThreshold Rt * hD_def
  have hα₀_eq : packetSuccessEveWorstCase α₀ Rt = p := by
    rw [packetSuccessEveWorstCase_def, hden_eq, div_div_eq_mul_div,
      div_mul_cancel₀ _ hD.ne', mul_div_cancel_right₀ _ hν.ne']
  refine ⟨α₀, ⟨hα₀_mem, hα₀_eq⟩, fun α ⟨hα_mem, hα_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_packetSuccessEveWorstCase_alloc hRt).injOn hα_mem hα₀_mem
    (hα_eq.trans hα₀_eq.symm)

/-- Strict positivity of `packetSuccessColocated` for $\alpha \in (0, 1]$ and $R_t \ge 0$. -/
theorem packetSuccessColocated_pos {α Rt : ℝ} (P Ω σSq : ℝ)
    (hα : α ∈ Ioc 0 1) (hRt : 0 ≤ Rt) :
    0 < packetSuccessColocated α P Ω σSq Rt := by
  rw [packetSuccessColocated_eq_worstCase_mul_exp]
  exact mul_pos (packetSuccessEveWorstCase_pos hα hRt) (Real.exp_pos _)

/-- Uniform upper bound: for all $\alpha \in (0, 1]$, $P > 0$, $\Omega_{\mathrm{E}} > 0$,
$\sigma^2 \ge 0$, and $R_t \ge 0$, `packetSuccessColocated` never exceeds
`packetSuccessEveWorstCase α Rt`. -/
theorem packetSuccessColocated_le_eveWorstCase {α P ΩE σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hΩE : 0 < ΩE) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    packetSuccessColocated α P ΩE σSq Rt ≤ packetSuccessEveWorstCase α Rt := by
  rw [packetSuccessColocated_eq_worstCase_mul_exp]
  have hexp_arg : -(sinrThreshold Rt * σSq) / (α * P * ΩE) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sinrThreshold_nonneg hRt) hσ)
      (mul_pos (mul_pos hα.1 hP) hΩE).le)
  exact mul_le_of_le_one_right (packetSuccessEveWorstCase_pos hα hRt).le
    (Real.exp_le_one_iff.mpr hexp_arg)

/-- Strict inequality below `packetSuccessEveWorstCase α Rt` whenever $\sigma^2 > 0$ and
$R_t > 0$. -/
theorem packetSuccessColocated_lt_eveWorstCase {α P ΩE σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hΩE : 0 < ΩE) (hσ : 0 < σSq) (hRt : 0 < Rt) :
    packetSuccessColocated α P ΩE σSq Rt < packetSuccessEveWorstCase α Rt := by
  rw [packetSuccessColocated_eq_worstCase_mul_exp]
  have hexp_arg : -(sinrThreshold Rt * σSq) / (α * P * ΩE) < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (div_pos (mul_pos (sinrThreshold_pos hRt) hσ)
      (mul_pos (mul_pos hα.1 hP) hΩE))
  exact mul_lt_of_lt_one_right (packetSuccessEveWorstCase_pos hα hRt.le)
    (Real.exp_lt_one_iff.mpr hexp_arg)

/-- Upper bound $\mathrm{packetSuccessColocated}(\alpha, P, \Omega, \sigma^2, R_t) \le 1$ for
$\alpha \in (0, 1]$, $P > 0$, $\Omega > 0$, $\sigma^2 \ge 0$, and $R_t \ge 0$. -/
theorem packetSuccessColocated_le_one {α P Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    packetSuccessColocated α P Ω σSq Rt ≤ 1 :=
  (packetSuccessColocated_le_eveWorstCase hα hP hΩ hσ hRt).trans
    (packetSuccessEveWorstCase_le_one ⟨hα.1.le, hα.2⟩ hRt)

/-- Range membership
$\mathrm{packetSuccessColocated}(\alpha, P, \Omega, \sigma^2, R_t) \in (0, 1]$. -/
theorem packetSuccessColocated_mem_Ioc {α P Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    packetSuccessColocated α P Ω σSq Rt ∈ Ioc 0 1 :=
  ⟨packetSuccessColocated_pos P Ω σSq hα hRt, packetSuccessColocated_le_one hα hP hΩ hσ hRt⟩

/-- Strict upper bound $\mathrm{packetSuccessColocated}(\alpha, P, \Omega, \sigma^2, R_t) < 1$
whenever $R_t > 0$ and either $\sigma^2 > 0$ or $\alpha < 1$. -/
theorem packetSuccessColocated_lt_one {α P Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 < Rt)
    (himp : 0 < σSq ∨ α < 1) :
    packetSuccessColocated α P Ω σSq Rt < 1 := by
  rcases himp with hσpos | hαlt
  · exact (packetSuccessColocated_lt_eveWorstCase hα hP hΩ hσpos hRt).trans_le
      (packetSuccessEveWorstCase_le_one ⟨hα.1.le, hα.2⟩ hRt.le)
  · exact (packetSuccessColocated_le_eveWorstCase hα hP hΩ hσ hRt.le).trans_lt
      (packetSuccessEveWorstCase_lt_one ⟨hα.1, hαlt⟩ hRt)

/-- Continuity of `P ↦ packetSuccessColocated α P Ω σSq Rt` on $(0, \infty)$. -/
theorem continuousOn_packetSuccessColocated_power {α Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hΩ : 0 < Ω) :
    ContinuousOn (fun P ↦ packetSuccessColocated α P Ω σSq Rt) (Ioi 0) := by
  simp_rw [packetSuccessColocated_eq_worstCase_mul_exp]
  refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
  exact continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
    fun _ hP ↦ (mul_pos (mul_pos hα.1 hP) hΩ).ne'

/-- Continuity of `Ω ↦ packetSuccessColocated α P Ω σSq Rt` on $(0, \infty)$. -/
theorem continuousOn_packetSuccessColocated_gain {α P σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) :
    ContinuousOn (fun Ω ↦ packetSuccessColocated α P Ω σSq Rt) (Ioi 0) := by
  simp_rw [packetSuccessColocated_eq_worstCase_mul_exp]
  refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
  exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    fun _ hΩ ↦ (mul_pos (mul_pos hα.1 hP) hΩ).ne'

/-- Continuity of `α ↦ packetSuccessColocated α P Ω σSq Rt` on $(0, 1]$. -/
theorem continuousOn_packetSuccessColocated_alloc {P Ω σSq Rt : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω) (hRt : 0 ≤ Rt) :
    ContinuousOn (fun α ↦ packetSuccessColocated α P Ω σSq Rt) (Ioc 0 1) := by
  unfold packetSuccessColocated
  refine ContinuousOn.div ?_
    (continuousOn_id.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    (fun _ hα ↦ (colocatedDenom_pos_of_Ioc hα hRt).ne')
  refine continuousOn_id.mul (Real.continuous_exp.comp_continuousOn ?_)
  exact continuousOn_const.div ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)
    fun _ hα ↦ (mul_pos (mul_pos hα.1 hP) hΩ).ne'

/-- Monotonicity of `packetSuccessColocated` in transmit power $P \in (0, \infty)$. -/
theorem monotoneOn_packetSuccessColocated_power {α Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    MonotoneOn (fun P ↦ packetSuccessColocated α P Ω σSq Rt) (Ioi 0) := by
  intro P₁ hP₁ P₂ _ hle
  dsimp only
  rw [packetSuccessColocated_eq_worstCase_mul_exp, packetSuccessColocated_eq_worstCase_mul_exp]
  refine mul_le_mul_of_nonneg_left ?_ (packetSuccessEveWorstCase_pos hα hRt).le
  exact exp_neg_div_le_of_le (mul_nonneg (sinrThreshold_nonneg hRt) hσ)
    (mul_pos (mul_pos hα.1 hP₁) hΩ)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hα.1.le) hΩ.le)

/-- Strict monotonicity of `packetSuccessColocated` in transmit power $P \in (0, \infty)$ when
$\sigma^2 > 0$ and $R_t > 0$. -/
theorem strictMonoOn_packetSuccessColocated_power {α Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hΩ : 0 < Ω) (hσ : 0 < σSq) (hRt : 0 < Rt) :
    StrictMonoOn (fun P ↦ packetSuccessColocated α P Ω σSq Rt) (Ioi 0) := by
  intro P₁ hP₁ P₂ _ hlt
  dsimp only
  rw [packetSuccessColocated_eq_worstCase_mul_exp, packetSuccessColocated_eq_worstCase_mul_exp]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
    (packetSuccessEveWorstCase_pos hα hRt.le)
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (mul_pos (sinrThreshold_pos hRt) hσ)
    (mul_pos (mul_pos hα.1 hP₁) hΩ)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hα.1) hΩ)

private lemma packetSuccessColocated_comm_power_gain (α P Ω σSq Rt : ℝ) :
    packetSuccessColocated α P Ω σSq Rt = packetSuccessColocated α Ω P σSq Rt := by
  simp only [packetSuccessColocated_def]
  congr 3
  ring

/-- Monotonicity of `packetSuccessColocated` in mean channel gain $\Omega \in (0, \infty)$. -/
theorem monotoneOn_packetSuccessColocated_gain {α P σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    MonotoneOn (fun Ω ↦ packetSuccessColocated α P Ω σSq Rt) (Ioi 0) := by
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hle
  dsimp only
  rw [packetSuccessColocated_comm_power_gain α P Ω₁, packetSuccessColocated_comm_power_gain α P Ω₂]
  exact monotoneOn_packetSuccessColocated_power hα hP hσ hRt hΩ₁ hΩ₂ hle

/-- Strict monotonicity of `packetSuccessColocated` in mean channel gain $\Omega \in (0, \infty)$
when $\sigma^2 > 0$ and $R_t > 0$. -/
theorem strictMonoOn_packetSuccessColocated_gain {α P σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hσ : 0 < σSq) (hRt : 0 < Rt) :
    StrictMonoOn (fun Ω ↦ packetSuccessColocated α P Ω σSq Rt) (Ioi 0) := by
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hlt
  dsimp only
  rw [packetSuccessColocated_comm_power_gain α P Ω₁, packetSuccessColocated_comm_power_gain α P Ω₂]
  exact strictMonoOn_packetSuccessColocated_power hα hP hσ hRt hΩ₁ hΩ₂ hlt

/-- Monotonicity of `packetSuccessColocated` in $\alpha \in (0, 1]$. -/
theorem monotoneOn_packetSuccessColocated_alloc {P Ω σSq Rt : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    MonotoneOn (fun α ↦ packetSuccessColocated α P Ω σSq Rt) (Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only
  rw [packetSuccessColocated_eq_worstCase_mul_exp, packetSuccessColocated_eq_worstCase_mul_exp]
  have hexp_le := exp_neg_div_le_of_le (mul_nonneg (sinrThreshold_nonneg hRt) hσ)
    (mul_pos (mul_pos hα₁.1 hP) hΩ)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hP.le) hΩ.le)
  exact mul_le_mul (monotoneOn_packetSuccessEveWorstCase_alloc hRt hα₁ hα₂ hle) hexp_le
    (Real.exp_nonneg _) (packetSuccessEveWorstCase_pos hα₂ hRt).le

/-- Strict monotonicity of `packetSuccessColocated` in $\alpha \in (0, 1]$ whenever $P > 0$,
$\Omega > 0$, $\sigma^2 \ge 0$, and $R_t > 0$. -/
theorem strictMonoOn_packetSuccessColocated_alloc {P Ω σSq Rt : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 < Rt) :
    StrictMonoOn (fun α ↦ packetSuccessColocated α P Ω σSq Rt) (Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [packetSuccessColocated_eq_worstCase_mul_exp, packetSuccessColocated_eq_worstCase_mul_exp]
  have hwc_lt : packetSuccessEveWorstCase α₁ Rt < packetSuccessEveWorstCase α₂ Rt :=
    strictMonoOn_packetSuccessEveWorstCase_alloc hRt ⟨hα₁.1.le, hα₁.2⟩ ⟨hα₂.1.le, hα₂.2⟩ hlt
  have hexp_le := exp_neg_div_le_of_le (mul_nonneg (sinrThreshold_nonneg hRt.le) hσ)
    (mul_pos (mul_pos hα₁.1 hP) hΩ)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le hP.le) hΩ.le)
  exact (mul_lt_mul_of_pos_right hwc_lt (Real.exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left hexp_le (packetSuccessEveWorstCase_pos hα₂ hRt.le).le)

/-- Antitonicity of `packetSuccessColocated` in thermal noise power $\sigma^2 \ge 0$. -/
theorem antitoneOn_packetSuccessColocated_noise {α P Ω Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hP : 0 < P) (hΩ : 0 < Ω) (hRt : 0 ≤ Rt) :
    AntitoneOn (fun σSq ↦ packetSuccessColocated α P Ω σSq Rt) (Ici 0) := by
  intro σ₁ _ σ₂ _ hle
  dsimp only
  rw [packetSuccessColocated_eq_worstCase_mul_exp, packetSuccessColocated_eq_worstCase_mul_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (packetSuccessEveWorstCase_pos hα hRt).le
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sinrThreshold_nonneg hRt))
    (mul_pos (mul_pos hα.1 hP) hΩ).le

/-- Vanishing packet success probability in the zero-power limit $P \to 0^+$ when
$\alpha \in (0, 1]$, $\Omega > 0$, $\sigma^2 > 0$, and $R_t > 0$. -/
theorem tendsto_packetSuccessColocated_power_nhdsGT_zero {α Ω σSq Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hΩ : 0 < Ω) (hσ : 0 < σSq) (hRt : 0 < Rt) :
    Tendsto (fun P ↦ packetSuccessColocated α P Ω σSq Rt) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := sinrThreshold Rt * σSq / (α * Ω)
  have hc : 0 < c := div_pos (mul_pos (sinrThreshold_pos hRt) hσ) (mul_pos hα.1 hΩ)
  have hexp : Tendsto (fun P : ℝ ↦ Real.exp (-(c * P⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)
  have hmul : Tendsto (fun P : ℝ ↦ packetSuccessEveWorstCase α Rt * Real.exp (-(c * P⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by simpa using hexp.const_mul (packetSuccessEveWorstCase α Rt)
  refine hmul.congr fun P ↦ ?_
  rw [packetSuccessColocated_eq_worstCase_mul_exp]
  congr 2
  simp only [c]
  ring

/-- Vanishing packet success probability in the zero-signal-allocation limit $\alpha \to 0^+$ when
$P > 0$, $\Omega > 0$, $\sigma^2 \ge 0$, and $R_t > 0$. -/
theorem tendsto_packetSuccessColocated_alloc_nhdsGT_zero {P Ω σSq Rt : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 ≤ σSq) (hRt : 0 < Rt) :
    Tendsto (fun α ↦ packetSuccessColocated α P Ω σSq Rt) (𝓝[>] 0) (𝓝 0) := by
  have hwc0 : Tendsto (fun α ↦ packetSuccessEveWorstCase α Rt) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Tendsto (fun α ↦ packetSuccessEveWorstCase α Rt) (𝓝[Icc 0 1] 0)
        (𝓝 (packetSuccessEveWorstCase 0 Rt)) :=
      (continuousOn_packetSuccessEveWorstCase_alloc hRt).continuousWithinAt
        (left_mem_Icc.mpr zero_le_one)
    rw [packetSuccessEveWorstCase_zero_alloc] at hcont
    exact hcont.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT zero_lt_one))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwc0 ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    exact (packetSuccessColocated_pos P Ω σSq ⟨hα.1, hα.2.le⟩ hRt.le).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    exact packetSuccessColocated_le_eveWorstCase ⟨hα.1, hα.2.le⟩ hP hΩ hσ hRt.le

/-- Worst-case eavesdropper limit: as Eve's average channel gain $\Omega_{\mathrm{E}} \to \infty$,
her co-located packet success probability converges to
$\mathrm{packetSuccessEveWorstCase}(\alpha, R_t) = \frac{\alpha}{\alpha + \nu(R_t)(1 - \alpha)}$. -/
theorem tendsto_packetSuccessColocated_gain_atTop (α P σSq Rt : ℝ) :
    Tendsto (fun ΩE ↦ packetSuccessColocated α P ΩE σSq Rt) atTop
      (𝓝 (packetSuccessEveWorstCase α Rt)) := by
  let c : ℝ := -(sinrThreshold Rt * σSq) / (α * P)
  have harg : Tendsto (fun ΩE : ℝ ↦ c * ΩE⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul c
  have hexp : Tendsto (fun ΩE : ℝ ↦ Real.exp (c * ΩE⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  have hmul : Tendsto (fun ΩE : ℝ ↦ packetSuccessEveWorstCase α Rt * Real.exp (c * ΩE⁻¹))
      atTop (𝓝 (packetSuccessEveWorstCase α Rt)) := by
    simpa using hexp.const_mul (packetSuccessEveWorstCase α Rt)
  refine hmul.congr fun ΩE ↦ ?_
  rw [packetSuccessColocated_eq_worstCase_mul_exp]
  congr 2
  simp only [c]
  ring

/-- High-power saturation limit: as total transmit power $P \to \infty$, `packetSuccessColocated`
converges to `packetSuccessEveWorstCase α Rt`. -/
theorem tendsto_packetSuccessColocated_power_atTop (α Ω σSq Rt : ℝ) :
    Tendsto (fun P ↦ packetSuccessColocated α P Ω σSq Rt) atTop
      (𝓝 (packetSuccessEveWorstCase α Rt)) := by
  simpa only [packetSuccessColocated_comm_power_gain α _ Ω] using
    tendsto_packetSuccessColocated_gain_atTop α Ω σSq Rt

end ColocatedAndWorstCase

/-! ### 5. Section VI Numerical Benchmarks -/

section Benchmarks

/-- Uncoded QPSK ($R_c = 1$, $M_{\mathrm{mod}} = 4$) yields the Section VI target rate
$R_t = 2$ bits per channel use. -/
theorem targetRate_uncoded_qpsk : targetRate 1 4 = 2 := by
  simpa using targetRate_two_pow 1 2

/-- Rate-$1/2$ 16-QAM ($R_c = 1/2$, $M_{\mathrm{mod}} = 16$) yields the Section VI target rate
$R_t = 2$ bits per channel use. -/
theorem targetRate_half_qam16 : targetRate (1 / 2) 16 = 2 := by
  have h := targetRate_two_pow (1 / 2) 4
  norm_num at h ⊢
  exact h

/-- Equal power allocation ($\alpha = 1/2$) at the Section VI target rate $R_t = 2$
($\nu(2) = 3$) caps Eve's packet success probability at $1/4$ even as
$\Omega_{\mathrm{E}} \to \infty$. -/
@[simp, grind =] theorem packetSuccessEveWorstCase_half_two :
    packetSuccessEveWorstCase 2⁻¹ 2 = 1 / 4 := by
  norm_num [packetSuccessEveWorstCase, sinrThreshold_two]

/-- Quarter signal-power allocation ($\alpha = 1/4$) at $R_t = 2$ caps Eve's worst-case packet
success probability at $1/10$. -/
@[simp, grind =] theorem packetSuccessEveWorstCase_quarter_two :
    packetSuccessEveWorstCase 4⁻¹ 2 = 1 / 10 := by
  norm_num [packetSuccessEveWorstCase, sinrThreshold_two]

/-- Concrete probability evaluation under the Section VI parameters ($P = 1\,\mathrm{W}$,
$R_t = 2\,\mathrm{bpcu}$, $\sigma^2 = 10^{-13}\,\mathrm{W}$ corresponding to $-100\,\mathrm{dBm}$)
at $\alpha = 1/2$ and unit mean channel gain $\Omega = 1$: the genuine proper complex Gaussian
channel probability is strictly positive and strictly below the $1/4$ worst-case ceiling. -/
theorem rayleighPairMeasure_section6_benchmark :
    (rayleighPairMeasure 1 1).real
        { z : Fin 2 → ℂ |
          sinrThreshold 2 < channelSINR (1 / 2) 1 ((10 : ℝ) ^ (-13 : ℤ)) (z 0) (z 1) } ∈
      Ioo 0 (1 / 4) := by
  have hα : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hσ : 0 < (10 : ℝ) ^ (-13 : ℤ) := by positivity
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  rw [measureReal_rayleighPairMeasure_same_gain_channelSINR h1 hα h1 hσ.le
    (by norm_num) (Or.inl hσ)]
  refine ⟨packetSuccessColocated_pos 1 1 _ hα (by norm_num), ?_⟩
  simpa only [one_div, packetSuccessEveWorstCase_half_two] using
    packetSuccessColocated_lt_eveWorstCase hα h1 h1 hσ (by norm_num : (0 : ℝ) < 2)

end Benchmarks


end Papers.arxiv_2607_24578

end
