module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao
   Cao, Guannan Zhang, "Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control
   under Load Uncertainty", arXiv:2609.27229 (v1), https://arxiv.org/abs/2609.27229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   equations, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy Storage Dynamics, Recovery Control, and Transmission Line Protection

Formalization of the energy storage dynamics, passive power-balancing dispatch, storage-aware
state-of-charge recovery control, and transmission line overload protection, cooldown, and
reconnection state machine from Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao Cao, and Guannan Zhang,
*Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control under Load Uncertainty*
(`arXiv:2609.27229v1`).

## Main declarations

- **Energy storage model, operating bounds, and round-trip dissipation**:
  - `PowerGrid.StorageSpec`, `PowerGrid.IsPhysicalStorageSpec`,
    `PowerGrid.exp1StorageSpec`, `PowerGrid.isPhysicalStorageSpec_exp1StorageSpec`,
    `PowerGrid.exp2StorageSpec`, `PowerGrid.isPhysicalStorageSpec_exp2StorageSpec`.
  - `PowerGrid.storageNextEnergy`, `PowerGrid.IsWithinStorageBounds`,
    `PowerGrid.storageNetPower`, `PowerGrid.stateOfCharge`,
    `PowerGrid.stateOfCharge_mem_Icc`.
  - `PowerGrid.storageNetPower_max_sub`, `PowerGrid.isWithinStorageBounds_max_sub`,
    `PowerGrid.storageNextEnergy_lt_max_sub`, `PowerGrid.roundTrip_dissipation_strict`,
    `PowerGrid.storageNextEnergy_exp1_lt_max_sub`,
    `PowerGrid.storageNextEnergy_exp2_lt_max_sub`.
- **Passive storage power balancing and residual mismatch**:
  - `PowerGrid.maxFeasibleCharge`, `PowerGrid.maxFeasibleDischarge`,
    `PowerGrid.passiveChargePower`, `PowerGrid.passiveDischargePower`,
    `PowerGrid.passiveStoragePower`, `PowerGrid.passiveNextEnergy`,
    `PowerGrid.residualPowerMismatch`.
  - `PowerGrid.isWithinStorageBounds_passive`, `PowerGrid.passiveNextEnergy_mem_Icc`,
    `PowerGrid.passiveChargePower_mul_passiveDischargePower_eq_zero`,
    `PowerGrid.residualPowerMismatch_eq_zero_iff`,
    `PowerGrid.abs_residualPowerMismatch_le_abs`.
- **Storage-aware recovery control and strict Lyapunov contraction toward $50\%$ SOC**:
  - `PowerGrid.storageRecoveryPower`, `PowerGrid.storageAwareTarget`,
    `PowerGrid.storageRecoveryPower_mem_Icc`, `PowerGrid.storageRecoveryPower_eq_zero_iff`,
    `PowerGrid.storageRecoveryPower_pos_iff`, `PowerGrid.storageRecoveryPower_neg_iff`,
    `PowerGrid.storageAwareTarget_surplus_eq`.
  - `PowerGrid.residualPowerMismatch_exp2_storageRecoveryPower_eq_zero`,
    `PowerGrid.passiveNextEnergy_exp2_storageRecoveryPower_fixed_point`,
    `PowerGrid.abs_passiveNextEnergy_exp2_sub_half_cap_le`,
    `PowerGrid.abs_passiveNextEnergy_exp2_sub_half_cap_lt`,
    `PowerGrid.exp2_storageRecovery_lyapunov_contraction`.
- **Transmission line overload timer, trip, cooldown, and reconnection state machine**:
  - `PowerGrid.ProtectionSpec`, `PowerGrid.exp1ProtectionSpec`, `PowerGrid.exp2ProtectionSpec`,
    `PowerGrid.LineRelayState`, `PowerGrid.healthyRelayState`.
  - `PowerGrid.isReconnectionAdmissible`, `PowerGrid.applyLineReconnection`,
    `PowerGrid.stepLineProtection`, `PowerGrid.runLineRelay`,
    `PowerGrid.selectsLineReconnection`.
  - `PowerGrid.stepLineProtection_of_online_of_le`,
    `PowerGrid.stepLineProtection_applyLineReconnection_of_online_of_le`,
    `PowerGrid.runLineRelay_eq_of_sustained_overload_lt`,
    `PowerGrid.runLineRelay_trip_at_protectionSteps`,
    `PowerGrid.runLineRelay_cooldown_countdown`,
    `PowerGrid.runLineRelay_not_admissible_of_lt_cooldownSteps`,
    `PowerGrid.runLineRelay_admissible_at_cooldownSteps`,
    `PowerGrid.applyLineReconnection_runLineRelay_at_cooldownSteps`,
    `PowerGrid.exp2_sustained_overload_trip_and_cooldown`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.27229v1`):
- Section 2 (`\label{sec:grid_control_problem}`, lines 461–500):
  - `\label{eq:storage_energy}`: `storageNextEnergy`, `storageNextEnergy_lt_max_sub`,
    `roundTrip_dissipation_strict`.
  - `\label{eq:storage_constraints}`: `StorageSpec`, `IsPhysicalStorageSpec`,
    `IsWithinStorageBounds`.
  - `\label{eq:storage_net_power}`: `storageNetPower`, `storageNetPower_pos_iff`,
    `storageNetPower_neg_iff`, `storageNetPower_max_sub`.
- Section 4.2 (`\label{sec:numerical_network_dynamics}`, lines 968–994), Section 5.1 (lines
  1260–1270), and Section 5.2 (lines 1423–1430, 1455–1460, 1583–1589):
  - Experiment storage parameters: `exp1StorageSpec`, `exp2StorageSpec`, `stateOfCharge`,
    `stateOfCharge_mem_Icc`.
  - Passive storage power balancing and residual mismatch: `maxFeasibleCharge`,
    `maxFeasibleDischarge`, `passiveChargePower`, `passiveDischargePower`, `passiveStoragePower`,
    `passiveNextEnergy`, `residualPowerMismatch`, `isWithinStorageBounds_passive`,
    `passiveNextEnergy_mem_Icc`, `passiveChargePower_mul_passiveDischargePower_eq_zero`,
    `residualPowerMismatch_eq_zero_iff`, `abs_residualPowerMismatch_le_abs`.
  - Line overload protection, cooldown, and reconnection: `ProtectionSpec`, `exp1ProtectionSpec`,
    `exp2ProtectionSpec`, `LineRelayState`, `healthyRelayState`, `isReconnectionAdmissible`,
    `applyLineReconnection`, `stepLineProtection`, `runLineRelay`, `selectsLineReconnection`,
    `runLineRelay_trip_at_protectionSteps`, `runLineRelay_cooldown_countdown`.
- Section 5.2 (`\label{sec:ppo_results}`, lines 1495–1526):
  - `\label{eq:storage_recovery}`: `storageRecoveryPower`, `storageRecoveryPower_mem_Icc`,
    `storageRecoveryPower_eq_zero_iff`, `storageRecoveryPower_pos_iff`,
    `storageRecoveryPower_neg_iff`.
  - `\label{eq:storage_aware_target}`: `storageAwareTarget`, `storageAwareTarget_surplus_eq`,
    `exp2_storageRecovery_lyapunov_contraction`.
-/

@[expose] public section

namespace Papers.arxiv_2609_27229

namespace PowerGrid

/-! ### 1. Energy Storage Model, Operating Bounds, and Round-Trip Dissipation -/

/-- Physical parameters of a grid-connected energy storage device: energy capacity $\overline{E}$,
maximum charging power $\overline{P}^{\mathrm{ch}}$, maximum discharging power
$\overline{P}^{\mathrm{dis}}$, charging efficiency $\eta_{\mathrm{ch}}$, discharging efficiency
$\eta_{\mathrm{dis}}$, and physical time step duration $\Delta t$. -/
@[ext]
structure StorageSpec where
  /-- Storage energy capacity $\overline{E}$ (in MWh). -/
  cap : ℝ
  /-- Maximum charging power $\overline{P}^{\mathrm{ch}}$ (in MW). -/
  maxCharge : ℝ
  /-- Maximum discharging power $\overline{P}^{\mathrm{dis}}$ (in MW). -/
  maxDischarge : ℝ
  /-- Charging efficiency $\eta_{\mathrm{ch}}$. -/
  etaCharge : ℝ
  /-- Discharging efficiency $\eta_{\mathrm{dis}}$. -/
  etaDischarge : ℝ
  /-- Physical time step duration $\Delta t$ (in hours). -/
  dt : ℝ

/-- Physical admissibility of a storage specification: positive energy capacity $\overline{E} > 0$,
nonnegative power limits $\overline{P}^{\mathrm{ch}}, \overline{P}^{\mathrm{dis}} \ge 0$,
efficiencies $\eta_{\mathrm{ch}}, \eta_{\mathrm{dis}} \in (0, 1]$, and positive time step
$\Delta t > 0$. -/
def IsPhysicalStorageSpec (sp : StorageSpec) : Prop :=
  0 < sp.cap ∧ 0 ≤ sp.maxCharge ∧ 0 ≤ sp.maxDischarge ∧ 0 < sp.etaCharge ∧ sp.etaCharge ≤ 1 ∧
    0 < sp.etaDischarge ∧ sp.etaDischarge ≤ 1 ∧ 0 < sp.dt

/-- Explicit unfolding of `IsPhysicalStorageSpec`. -/
theorem isPhysicalStorageSpec_def (sp : StorageSpec) :
    IsPhysicalStorageSpec sp = (0 < sp.cap ∧ 0 ≤ sp.maxCharge ∧ 0 ≤ sp.maxDischarge ∧
      0 < sp.etaCharge ∧ sp.etaCharge ≤ 1 ∧ 0 < sp.etaDischarge ∧ sp.etaDischarge ≤ 1 ∧
      0 < sp.dt) := rfl
@[simp, grind =] theorem isPhysicalStorageSpec_iff (sp : StorageSpec) :
    IsPhysicalStorageSpec sp ↔ 0 < sp.cap ∧ 0 ≤ sp.maxCharge ∧ 0 ≤ sp.maxDischarge ∧
      0 < sp.etaCharge ∧ sp.etaCharge ≤ 1 ∧ 0 < sp.etaDischarge ∧ sp.etaDischarge ≤ 1 ∧
      0 < sp.dt := Iff.rfl

/-- Experiment 1 heuristic-control storage specification: capacity $4000\;\mathrm{MWh}$, maximum
charge/discharge power $1000\;\mathrm{MW}$, efficiencies $0.95$, and $5$-minute step
$\Delta t = 1 / 12\;\mathrm{h}$. -/
noncomputable def exp1StorageSpec : StorageSpec :=
  ⟨4000, 1000, 1000, 0.95, 0.95, 1 / 12⟩

/-- Explicit unfolding of `exp1StorageSpec`. -/
theorem exp1StorageSpec_def : exp1StorageSpec = ⟨4000, 1000, 1000, 0.95, 0.95, 1 / 12⟩ := rfl

@[simp, grind =] theorem exp1StorageSpec_cap : exp1StorageSpec.cap = 4000 := rfl
@[simp, grind =] theorem exp1StorageSpec_maxCharge : exp1StorageSpec.maxCharge = 1000 := rfl
@[simp, grind =] theorem exp1StorageSpec_maxDischarge : exp1StorageSpec.maxDischarge = 1000 := rfl
@[simp, grind =] theorem exp1StorageSpec_etaCharge : exp1StorageSpec.etaCharge = 0.95 := rfl
@[simp, grind =] theorem exp1StorageSpec_etaDischarge : exp1StorageSpec.etaDischarge = 0.95 := rfl
@[simp, grind =] theorem exp1StorageSpec_dt : exp1StorageSpec.dt = 1 / 12 := rfl

/-- The Experiment 1 storage specification satisfies all physical parameter bounds. -/
theorem isPhysicalStorageSpec_exp1StorageSpec : IsPhysicalStorageSpec exp1StorageSpec := by
  simp only [isPhysicalStorageSpec_iff, exp1StorageSpec_cap, exp1StorageSpec_maxCharge,
    exp1StorageSpec_maxDischarge, exp1StorageSpec_etaCharge, exp1StorageSpec_etaDischarge,
    exp1StorageSpec_dt]
  norm_num

/-- Experiment 2 reinforcement-learning storage specification: capacity $2000\;\mathrm{MWh}$,
maximum charge/discharge power $1000\;\mathrm{MW}$, efficiencies $0.95$, and $5$-minute step
$\Delta t = 1 / 12\;\mathrm{h}$. -/
noncomputable def exp2StorageSpec : StorageSpec :=
  ⟨2000, 1000, 1000, 0.95, 0.95, 1 / 12⟩

/-- Explicit unfolding of `exp2StorageSpec`. -/
theorem exp2StorageSpec_def : exp2StorageSpec = ⟨2000, 1000, 1000, 0.95, 0.95, 1 / 12⟩ := rfl

@[simp, grind =] theorem exp2StorageSpec_cap : exp2StorageSpec.cap = 2000 := rfl
@[simp, grind =] theorem exp2StorageSpec_maxCharge : exp2StorageSpec.maxCharge = 1000 := rfl
@[simp, grind =] theorem exp2StorageSpec_maxDischarge : exp2StorageSpec.maxDischarge = 1000 := rfl
@[simp, grind =] theorem exp2StorageSpec_etaCharge : exp2StorageSpec.etaCharge = 0.95 := rfl
@[simp, grind =] theorem exp2StorageSpec_etaDischarge : exp2StorageSpec.etaDischarge = 0.95 := rfl
@[simp, grind =] theorem exp2StorageSpec_dt : exp2StorageSpec.dt = 1 / 12 := rfl

/-- The Experiment 2 storage specification satisfies all physical parameter bounds. -/
theorem isPhysicalStorageSpec_exp2StorageSpec : IsPhysicalStorageSpec exp2StorageSpec := by
  simp only [isPhysicalStorageSpec_iff, exp2StorageSpec_cap, exp2StorageSpec_maxCharge,
    exp2StorageSpec_maxDischarge, exp2StorageSpec_etaCharge, exp2StorageSpec_etaDischarge,
    exp2StorageSpec_dt]
  norm_num

/-- Discrete-time stored energy evolution
$E_{n+1} = E_n + \Delta t (\eta_{\mathrm{ch}} P_n^{\mathrm{ch}} -
P_n^{\mathrm{dis}} / \eta_{\mathrm{dis}})$. -/
noncomputable def storageNextEnergy (sp : StorageSpec) (E pCh pDis : ℝ) : ℝ :=
  E + sp.dt * (sp.etaCharge * pCh - pDis / sp.etaDischarge)

/-- Explicit unfolding of `storageNextEnergy`. -/
theorem storageNextEnergy_def (sp : StorageSpec) (E pCh pDis : ℝ) :
    storageNextEnergy sp E pCh pDis =
      E + sp.dt * (sp.etaCharge * pCh - pDis / sp.etaDischarge) := rfl
@[simp, grind =] theorem storageNextEnergy_zero_zero (sp : StorageSpec) (E : ℝ) :
    storageNextEnergy sp E 0 0 = E := by simp [storageNextEnergy]

/-- Instantaneous box bounds on stored energy, charging power, and discharging power:
$0 \le E \le \overline{E}$, $0 \le P^{\mathrm{ch}} \le \overline{P}^{\mathrm{ch}}$, and
$0 \le P^{\mathrm{dis}} \le \overline{P}^{\mathrm{dis}}$. -/
def IsWithinStorageBounds (sp : StorageSpec) (E pCh pDis : ℝ) : Prop :=
  0 ≤ E ∧ E ≤ sp.cap ∧ 0 ≤ pCh ∧ pCh ≤ sp.maxCharge ∧ 0 ≤ pDis ∧ pDis ≤ sp.maxDischarge
/-- Explicit unfolding of `IsWithinStorageBounds`. -/
theorem isWithinStorageBounds_def (sp : StorageSpec) (E pCh pDis : ℝ) :
    IsWithinStorageBounds sp E pCh pDis =
      (0 ≤ E ∧ E ≤ sp.cap ∧ 0 ≤ pCh ∧ pCh ≤ sp.maxCharge ∧ 0 ≤ pDis ∧ pDis ≤ sp.maxDischarge) := rfl
@[simp, grind =] theorem isWithinStorageBounds_iff (sp : StorageSpec) (E pCh pDis : ℝ) :
    IsWithinStorageBounds sp E pCh pDis ↔
      0 ≤ E ∧ E ≤ sp.cap ∧ 0 ≤ pCh ∧ pCh ≤ sp.maxCharge ∧ 0 ≤ pDis ∧ pDis ≤ sp.maxDischarge :=
  Iff.rfl

/-- Net active power injected into the grid by storage: $P^s = P^{\mathrm{dis}} - P^{\mathrm{ch}}$,
so positive values represent net discharge and negative values represent net charging. -/
def storageNetPower (pCh pDis : ℝ) : ℝ := pDis - pCh
/-- Explicit unfolding of `storageNetPower`. -/
theorem storageNetPower_def (pCh pDis : ℝ) : storageNetPower pCh pDis = pDis - pCh := rfl
@[simp, grind =] theorem storageNetPower_zero_zero : storageNetPower 0 0 = 0 := sub_zero 0
@[simp, grind =] theorem storageNetPower_pos_iff (pCh pDis : ℝ) :
    0 < storageNetPower pCh pDis ↔ pCh < pDis := sub_pos
@[simp, grind =] theorem storageNetPower_neg_iff (pCh pDis : ℝ) :
    storageNetPower pCh pDis < 0 ↔ pDis < pCh := sub_neg

/-- Normalized storage state of charge $q = E / \overline{E}$. -/
noncomputable def stateOfCharge (sp : StorageSpec) (E : ℝ) : ℝ := E / sp.cap
/-- Explicit unfolding of `stateOfCharge`. -/
theorem stateOfCharge_def (sp : StorageSpec) (E : ℝ) : stateOfCharge sp E = E / sp.cap := rfl
@[simp, grind =] theorem stateOfCharge_zero (sp : StorageSpec) : stateOfCharge sp 0 = 0 :=
  zero_div sp.cap

/-- For positive capacity $\overline{E} > 0$, a stored energy $E \in [0, \overline{E}]$ has
normalized state of charge $q = E / \overline{E} \in [0, 1]$. -/
theorem stateOfCharge_mem_Icc {sp : StorageSpec} {E : ℝ}
    (hcap : 0 < sp.cap) (hE0 : 0 ≤ E) (hEcap : E ≤ sp.cap) :
    0 ≤ stateOfCharge sp E ∧ stateOfCharge sp E ≤ 1 :=
  ⟨div_nonneg hE0 hcap.le, (div_le_one hcap).mpr hEcap⟩

/-- Canceling common simultaneous charge and discharge preserves net grid power injection
$P^{\mathrm{dis}} - P^{\mathrm{ch}}$ identically. -/
@[simp, grind =]
theorem storageNetPower_max_sub (pCh pDis : ℝ) :
    storageNetPower (max (pCh - pDis) 0) (max (pDis - pCh) 0) = storageNetPower pCh pDis := by
  rcases le_total pDis pCh with h | h
  · rw [storageNetPower, storageNetPower, max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [storageNetPower, storageNetPower, max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Canceling simultaneous charge and discharge preserves storage box bounds. -/
theorem isWithinStorageBounds_max_sub {sp : StorageSpec} {E pCh pDis : ℝ}
    (hb : IsWithinStorageBounds sp E pCh pDis) :
    IsWithinStorageBounds sp E (max (pCh - pDis) 0) (max (pDis - pCh) 0) := by
  rcases hb with ⟨hE0, hEcap, hCh0, hChMax, hDis0, hDisMax⟩
  exact ⟨hE0, hEcap, le_max_right _ _, max_le (by linarith) (hCh0.trans hChMax),
    le_max_right _ _, max_le (by linarith) (hDis0.trans hDisMax)⟩

/-- Under sub-unit round-trip efficiency $\eta_{\mathrm{ch}} \eta_{\mathrm{dis}} < 1$ with
$\Delta t > 0$ and $\eta_{\mathrm{dis}} > 0$, replacing simultaneous positive charge and discharge
$(P^{\mathrm{ch}}, P^{\mathrm{dis}})$ by $(\max(P^{\mathrm{ch}} - P^{\mathrm{dis}}, 0),
\max(P^{\mathrm{dis}} - P^{\mathrm{ch}}, 0))$ strictly increases next-step stored energy. -/
theorem storageNextEnergy_lt_max_sub {sp : StorageSpec} (E : ℝ) {pCh pDis : ℝ}
    (hDt : 0 < sp.dt) (hEtaDis : 0 < sp.etaDischarge)
    (hRoundTrip : sp.etaCharge * sp.etaDischarge < 1) (hCh : 0 < pCh) (hDis : 0 < pDis) :
    storageNextEnergy sp E pCh pDis <
      storageNextEnergy sp E (max (pCh - pDis) 0) (max (pDis - pCh) 0) := by
  rw [storageNextEnergy, storageNextEnergy]
  refine (add_lt_add_iff_left E).mpr (mul_lt_mul_of_pos_left ?_ hDt)
  refine lt_of_mul_lt_mul_right ?_ hEtaDis.le
  have hSub : (sp.etaCharge * pCh - pDis / sp.etaDischarge) * sp.etaDischarge =
      sp.etaCharge * sp.etaDischarge * pCh - pDis := by
    rw [sub_mul, div_mul_cancel₀ _ hEtaDis.ne']
    ring
  rw [hSub]
  rcases le_total pDis pCh with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_div, sub_zero]
    have hDiff : 0 < (1 - sp.etaCharge * sp.etaDischarge) * pDis :=
      mul_pos (sub_pos.mpr hRoundTrip) hDis
    nlinarith
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), mul_zero, zero_sub,
      neg_mul, div_mul_cancel₀ _ hEtaDis.ne']
    have hDiff : 0 < (1 - sp.etaCharge * sp.etaDischarge) * pCh :=
      mul_pos (sub_pos.mpr hRoundTrip) hCh
    nlinarith

/-- Round-trip dissipation theorem: for any physical storage specification with strict round-trip
loss $\eta_{\mathrm{ch}} \eta_{\mathrm{dis}} < 1$, canceling simultaneous positive charge and
discharge yields the exact same `storageNetPower` while achieving strictly larger
`storageNextEnergy`. -/
theorem roundTrip_dissipation_strict {sp : StorageSpec} (E : ℝ) {pCh pDis : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hRoundTrip : sp.etaCharge * sp.etaDischarge < 1)
    (hCh : 0 < pCh) (hDis : 0 < pDis) :
    storageNetPower (max (pCh - pDis) 0) (max (pDis - pCh) 0) = storageNetPower pCh pDis ∧
      storageNextEnergy sp E pCh pDis <
        storageNextEnergy sp E (max (pCh - pDis) 0) (max (pDis - pCh) 0) :=
  ⟨storageNetPower_max_sub pCh pDis,
    storageNextEnergy_lt_max_sub E hsp.2.2.2.2.2.2.2 hsp.2.2.2.2.2.1 hRoundTrip hCh hDis⟩

/-- Concrete round-trip dissipation for the Experiment 1 storage device
($\eta_{\mathrm{ch}} \eta_{\mathrm{dis}} = 0.9025 < 1$). -/
theorem storageNextEnergy_exp1_lt_max_sub (E : ℝ) {pCh pDis : ℝ}
    (hCh : 0 < pCh) (hDis : 0 < pDis) :
    storageNextEnergy exp1StorageSpec E pCh pDis <
      storageNextEnergy exp1StorageSpec E (max (pCh - pDis) 0) (max (pDis - pCh) 0) :=
  storageNextEnergy_lt_max_sub E (by norm_num [exp1StorageSpec]) (by norm_num [exp1StorageSpec])
    (by norm_num [exp1StorageSpec]) hCh hDis

/-- Concrete round-trip dissipation for the Experiment 2 storage device
($\eta_{\mathrm{ch}} \eta_{\mathrm{dis}} = 0.9025 < 1$). -/
theorem storageNextEnergy_exp2_lt_max_sub (E : ℝ) {pCh pDis : ℝ}
    (hCh : 0 < pCh) (hDis : 0 < pDis) :
    storageNextEnergy exp2StorageSpec E pCh pDis <
      storageNextEnergy exp2StorageSpec E (max (pCh - pDis) 0) (max (pDis - pCh) 0) :=
  storageNextEnergy_lt_max_sub E (by norm_num [exp2StorageSpec]) (by norm_num [exp2StorageSpec])
    (by norm_num [exp2StorageSpec]) hCh hDis

/-! ### 2. Passive Storage Power Balancing and Residual Mismatch -/

/-- Maximum single-step charging power jointly respecting $\overline{P}^{\mathrm{ch}}$ and
remaining energy headroom $(\overline{E} - E) / (\Delta t \, \eta_{\mathrm{ch}})$. -/
noncomputable def maxFeasibleCharge (sp : StorageSpec) (E : ℝ) : ℝ :=
  min sp.maxCharge ((sp.cap - E) / (sp.dt * sp.etaCharge))
/-- Explicit unfolding of `maxFeasibleCharge`. -/
theorem maxFeasibleCharge_def (sp : StorageSpec) (E : ℝ) :
    maxFeasibleCharge sp E = min sp.maxCharge ((sp.cap - E) / (sp.dt * sp.etaCharge)) := rfl

/-- Maximum single-step discharging power jointly respecting $\overline{P}^{\mathrm{dis}}$ and
available stored energy $\eta_{\mathrm{dis}} E / \Delta t$. -/
noncomputable def maxFeasibleDischarge (sp : StorageSpec) (E : ℝ) : ℝ :=
  min sp.maxDischarge (sp.etaDischarge * E / sp.dt)
/-- Explicit unfolding of `maxFeasibleDischarge`. -/
theorem maxFeasibleDischarge_def (sp : StorageSpec) (E : ℝ) :
    maxFeasibleDischarge sp E = min sp.maxDischarge (sp.etaDischarge * E / sp.dt) := rfl

/-- Passive charging power absorbing a positive pre-storage surplus up to `maxFeasibleCharge`. -/
noncomputable def passiveChargePower (sp : StorageSpec) (E surplus : ℝ) : ℝ :=
  min (max surplus 0) (maxFeasibleCharge sp E)
/-- Explicit unfolding of `passiveChargePower`. -/
theorem passiveChargePower_def (sp : StorageSpec) (E surplus : ℝ) :
    passiveChargePower sp E surplus = min (max surplus 0) (maxFeasibleCharge sp E) := rfl

/-- Passive discharging power supplying a pre-storage deficit up to `maxFeasibleDischarge`. -/
noncomputable def passiveDischargePower (sp : StorageSpec) (E surplus : ℝ) : ℝ :=
  min (max (-surplus) 0) (maxFeasibleDischarge sp E)
/-- Explicit unfolding of `passiveDischargePower`. -/
theorem passiveDischargePower_def (sp : StorageSpec) (E surplus : ℝ) :
    passiveDischargePower sp E surplus = min (max (-surplus) 0) (maxFeasibleDischarge sp E) := rfl

/-- Net active power injected into the grid under passive storage balancing. -/
noncomputable def passiveStoragePower (sp : StorageSpec) (E surplus : ℝ) : ℝ :=
  storageNetPower (passiveChargePower sp E surplus) (passiveDischargePower sp E surplus)
/-- Explicit unfolding of `passiveStoragePower`. -/
theorem passiveStoragePower_def (sp : StorageSpec) (E surplus : ℝ) :
    passiveStoragePower sp E surplus =
      storageNetPower (passiveChargePower sp E surplus) (passiveDischargePower sp E surplus) := rfl

/-- Next-step stored energy resulting from passive storage power balancing. -/
noncomputable def passiveNextEnergy (sp : StorageSpec) (E surplus : ℝ) : ℝ :=
  storageNextEnergy sp E (passiveChargePower sp E surplus) (passiveDischargePower sp E surplus)
/-- Explicit unfolding of `passiveNextEnergy`. -/
theorem passiveNextEnergy_def (sp : StorageSpec) (E surplus : ℝ) :
    passiveNextEnergy sp E surplus =
      storageNextEnergy sp E (passiveChargePower sp E surplus)
        (passiveDischargePower sp E surplus) := rfl

/-- Residual active power mismatch $\delta = \mathrm{surplus} + P^s$ after passive storage
balancing. -/
noncomputable def residualPowerMismatch (sp : StorageSpec) (E surplus : ℝ) : ℝ :=
  surplus + passiveStoragePower sp E surplus
/-- Explicit unfolding of `residualPowerMismatch`. -/
theorem residualPowerMismatch_def (sp : StorageSpec) (E surplus : ℝ) :
    residualPowerMismatch sp E surplus = surplus + passiveStoragePower sp E surplus := rfl

private lemma maxFeasibleCharge_nonneg {sp : StorageSpec} {E : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hEcap : E ≤ sp.cap) : 0 ≤ maxFeasibleCharge sp E :=
  le_min hsp.2.1 (div_nonneg (sub_nonneg.mpr hEcap) (mul_pos hsp.2.2.2.2.2.2.2 hsp.2.2.2.1).le)

private lemma maxFeasibleDischarge_nonneg {sp : StorageSpec} {E : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) : 0 ≤ maxFeasibleDischarge sp E :=
  le_min hsp.2.2.1 (div_nonneg (mul_nonneg hsp.2.2.2.2.2.1.le hE0) hsp.2.2.2.2.2.2.2.le)

private lemma passiveDischargePower_eq_zero_of_nonneg {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) (hSur : 0 ≤ surplus) :
    passiveDischargePower sp E surplus = 0 := by
  rw [passiveDischargePower, max_eq_right (neg_nonpos.mpr hSur),
    min_eq_left (maxFeasibleDischarge_nonneg hsp hE0)]

private lemma passiveChargePower_eq_zero_of_nonpos {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hEcap : E ≤ sp.cap) (hSur : surplus ≤ 0) :
    passiveChargePower sp E surplus = 0 := by
  rw [passiveChargePower, max_eq_right hSur, min_eq_left (maxFeasibleCharge_nonneg hsp hEcap)]

/-- Passive charge and discharge powers always satisfy the storage operating bounds whenever
$0 \le E \le \overline{E}$. -/
theorem isWithinStorageBounds_passive {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) (hEcap : E ≤ sp.cap) :
    IsWithinStorageBounds sp E (passiveChargePower sp E surplus)
      (passiveDischargePower sp E surplus) :=
  ⟨hE0, hEcap, le_min (le_max_right _ _) (maxFeasibleCharge_nonneg hsp hEcap),
    (min_le_right _ _).trans (min_le_left _ _),
    le_min (le_max_right _ _) (maxFeasibleDischarge_nonneg hsp hE0),
    (min_le_right _ _).trans (min_le_left _ _)⟩

/-- Passive storage power balancing never simultaneously charges and discharges. -/
theorem passiveChargePower_mul_passiveDischargePower_eq_zero {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) (hEcap : E ≤ sp.cap) :
    passiveChargePower sp E surplus * passiveDischargePower sp E surplus = 0 := by
  rcases le_total 0 surplus with hSur | hSur
  · rw [passiveDischargePower_eq_zero_of_nonneg hsp hE0 hSur, mul_zero]
  · rw [passiveChargePower_eq_zero_of_nonpos hsp hEcap hSur, zero_mul]

/-- Forward invariance of the energy interval $[0, \overline{E}]$ under passive storage
balancing. -/
theorem passiveNextEnergy_mem_Icc {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) (hEcap : E ≤ sp.cap) :
    0 ≤ passiveNextEnergy sp E surplus ∧ passiveNextEnergy sp E surplus ≤ sp.cap := by
  have hDt : 0 < sp.dt := hsp.2.2.2.2.2.2.2
  have hEtaCh : 0 < sp.etaCharge := hsp.2.2.2.1
  have hEtaDis : 0 < sp.etaDischarge := hsp.2.2.2.2.2.1
  rcases le_total 0 surplus with hSur | hSur
  · rw [passiveNextEnergy, storageNextEnergy,
      passiveDischargePower_eq_zero_of_nonneg hsp hE0 hSur, zero_div, sub_zero]
    have hCh0 : 0 ≤ passiveChargePower sp E surplus :=
      le_min (le_max_right _ _) (maxFeasibleCharge_nonneg hsp hEcap)
    have hChHead : passiveChargePower sp E surplus ≤ (sp.cap - E) / (sp.dt * sp.etaCharge) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hDtEta : 0 < sp.dt * sp.etaCharge := mul_pos hDt hEtaCh
    have hGainNonneg : 0 ≤ sp.dt * (sp.etaCharge * passiveChargePower sp E surplus) :=
      mul_nonneg hDt.le (mul_nonneg hEtaCh.le hCh0)
    have hGainLe : sp.dt * (sp.etaCharge * passiveChargePower sp E surplus) ≤ sp.cap - E := by
      calc
        sp.dt * (sp.etaCharge * passiveChargePower sp E surplus) =
            (sp.dt * sp.etaCharge) * passiveChargePower sp E surplus := by ring
        _ ≤ (sp.dt * sp.etaCharge) * ((sp.cap - E) / (sp.dt * sp.etaCharge)) :=
            mul_le_mul_of_nonneg_left hChHead hDtEta.le
        _ = sp.cap - E := mul_div_cancel₀ (sp.cap - E) hDtEta.ne'
    exact ⟨by linarith, by linarith⟩
  · rw [passiveNextEnergy, storageNextEnergy,
      passiveChargePower_eq_zero_of_nonpos hsp hEcap hSur, mul_zero, zero_sub, mul_neg]
    have hDis0 : 0 ≤ passiveDischargePower sp E surplus :=
      le_min (le_max_right _ _) (maxFeasibleDischarge_nonneg hsp hE0)
    have hDisHead : passiveDischargePower sp E surplus ≤ sp.etaDischarge * E / sp.dt :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hLossNonneg : 0 ≤ sp.dt * (passiveDischargePower sp E surplus / sp.etaDischarge) :=
      mul_nonneg hDt.le (div_nonneg hDis0 hEtaDis.le)
    have hLossLe : sp.dt * (passiveDischargePower sp E surplus / sp.etaDischarge) ≤ E := by
      calc
        sp.dt * (passiveDischargePower sp E surplus / sp.etaDischarge) ≤
            sp.dt * ((sp.etaDischarge * E / sp.dt) / sp.etaDischarge) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDisHead hEtaDis.le) hDt.le
        _ = sp.dt * (E / sp.dt) := by rw [div_right_comm, mul_div_cancel_left₀ E hEtaDis.ne']
        _ = E := mul_div_cancel₀ E hDt.ne'
    exact ⟨by linarith, by linarith⟩

/-- Exact characterization of zero post-storage residual mismatch: passive storage completely
absorbs or supplies `surplus` if and only if `surplus` lies within
$[-\mathrm{maxFeasibleDischarge}(E), \mathrm{maxFeasibleCharge}(E)]$. -/
theorem residualPowerMismatch_eq_zero_iff {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) (hEcap : E ≤ sp.cap) :
    residualPowerMismatch sp E surplus = 0 ↔
      -maxFeasibleDischarge sp E ≤ surplus ∧ surplus ≤ maxFeasibleCharge sp E := by
  have hChMax0 : 0 ≤ maxFeasibleCharge sp E := maxFeasibleCharge_nonneg hsp hEcap
  have hDisMax0 : 0 ≤ maxFeasibleDischarge sp E := maxFeasibleDischarge_nonneg hsp hE0
  rcases le_total 0 surplus with hSur | hSur
  · rw [residualPowerMismatch, passiveStoragePower, storageNetPower,
      passiveDischargePower_eq_zero_of_nonneg hsp hE0 hSur,
      passiveChargePower, max_eq_left hSur, zero_sub]
    constructor
    · intro hZero
      have hEq : min surplus (maxFeasibleCharge sp E) = surplus := by linarith
      exact ⟨by linarith, hEq ▸ min_le_right surplus (maxFeasibleCharge sp E)⟩
    · rintro ⟨_, hUpper⟩
      rw [min_eq_left hUpper]
      ring
  · rw [residualPowerMismatch, passiveStoragePower, storageNetPower,
      passiveChargePower_eq_zero_of_nonpos hsp hEcap hSur,
      passiveDischargePower, max_eq_left (neg_nonneg.mpr hSur), sub_zero]
    constructor
    · intro hZero
      have hEq : min (-surplus) (maxFeasibleDischarge sp E) = -surplus := by linarith
      have hLe : -surplus ≤ maxFeasibleDischarge sp E :=
        hEq ▸ min_le_right (-surplus) (maxFeasibleDischarge sp E)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hLower, _⟩
      have hNegLe : -surplus ≤ maxFeasibleDischarge sp E := by linarith
      rw [min_eq_left hNegLe]
      ring

/-- Passive storage balancing never amplifies grid power mismatch:
$|\mathrm{residualPowerMismatch}| \le |\mathrm{surplus}|$. -/
theorem abs_residualPowerMismatch_le_abs {sp : StorageSpec} {E surplus : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE0 : 0 ≤ E) (hEcap : E ≤ sp.cap) :
    |residualPowerMismatch sp E surplus| ≤ |surplus| := by
  have hChMax0 : 0 ≤ maxFeasibleCharge sp E := maxFeasibleCharge_nonneg hsp hEcap
  have hDisMax0 : 0 ≤ maxFeasibleDischarge sp E := maxFeasibleDischarge_nonneg hsp hE0
  rcases le_total 0 surplus with hSur | hSur
  · rw [residualPowerMismatch, passiveStoragePower, storageNetPower,
      passiveDischargePower_eq_zero_of_nonneg hsp hE0 hSur,
      passiveChargePower, max_eq_left hSur, zero_sub]
    have hMin0 : 0 ≤ min surplus (maxFeasibleCharge sp E) := le_min hSur hChMax0
    have hMinLe : min surplus (maxFeasibleCharge sp E) ≤ surplus := min_le_left _ _
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hSur]
    linarith
  · rw [residualPowerMismatch, passiveStoragePower, storageNetPower,
      passiveChargePower_eq_zero_of_nonpos hsp hEcap hSur,
      passiveDischargePower, max_eq_left (neg_nonneg.mpr hSur), sub_zero]
    have hMin0 : 0 ≤ min (-surplus) (maxFeasibleDischarge sp E) :=
      le_min (neg_nonneg.mpr hSur) hDisMax0
    have hMinLe : min (-surplus) (maxFeasibleDischarge sp E) ≤ -surplus := min_le_left _ _
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hSur]
    linarith

/-! ### 3. Storage-Aware Recovery Control and Strict Lyapunov Contraction toward $50\%$ SOC -/

/-- Clipped proportional state-of-charge recovery power
$P^{\mathrm{rec}} = \mathrm{clip}((0.5 \overline{E} - E) / 12, -100, 100)$ (in MW) steering stored
energy toward $50\%$ capacity. -/
noncomputable def storageRecoveryPower (cap E : ℝ) : ℝ :=
  max (-100) (min 100 ((0.5 * cap - E) / 12))
/-- Explicit unfolding of `storageRecoveryPower`. -/
theorem storageRecoveryPower_def (cap E : ℝ) :
    storageRecoveryPower cap E = max (-100) (min 100 ((0.5 * cap - E) / 12)) := rfl

/-- Storage-aware controllable generation target
$P^{\mathrm{target}} = P^{\mathrm{true}} - P^{\mathrm{ren}} + P^{\mathrm{rec}}$. -/
noncomputable def storageAwareTarget (cap pTrue pRen E : ℝ) : ℝ :=
  pTrue - pRen + storageRecoveryPower cap E
/-- Explicit unfolding of `storageAwareTarget`. -/
theorem storageAwareTarget_def (cap pTrue pRen E : ℝ) :
    storageAwareTarget cap pTrue pRen E = pTrue - pRen + storageRecoveryPower cap E := rfl

/-- `storageRecoveryPower` always lies in $[-100, 100]\;\mathrm{MW}$. -/
theorem storageRecoveryPower_mem_Icc (cap E : ℝ) :
    -100 ≤ storageRecoveryPower cap E ∧ storageRecoveryPower cap E ≤ 100 :=
  ⟨le_max_left (-100) _, max_le (by norm_num) (min_le_left 100 _)⟩

/-- `storageRecoveryPower cap E` vanishes if and only if $E = 0.5 \overline{E}$ ($50\%$ SOC). -/
@[simp, grind =] theorem storageRecoveryPower_eq_zero_iff (cap E : ℝ) :
    storageRecoveryPower cap E = 0 ↔ E = 0.5 * cap := by
  rw [storageRecoveryPower]
  constructor
  · intro hZero
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · have hPos : 0 < min 100 ((0.5 * cap - E) / 12) := lt_min (by norm_num) (by linarith)
      have hMaxPos : 0 < max (-100) (min 100 ((0.5 * cap - E) / 12)) :=
        hPos.trans_le (le_max_right _ _)
      linarith
    · have hNeg : min 100 ((0.5 * cap - E) / 12) < 0 := (min_le_right 100 _).trans_lt (by linarith)
      have hMaxNeg : max (-100) (min 100 ((0.5 * cap - E) / 12)) < 0 := max_lt (by norm_num) hNeg
      linarith
  · intro hEq; subst hEq; norm_num

/-- `storageRecoveryPower cap E` is strictly positive if and only if $E < 0.5 \overline{E}$. -/
@[simp, grind =] theorem storageRecoveryPower_pos_iff (cap E : ℝ) :
    0 < storageRecoveryPower cap E ↔ E < 0.5 * cap := by
  rw [storageRecoveryPower]
  constructor
  · intro hPos
    by_contra hNotLt
    have hGe : 0.5 * cap ≤ E := le_of_not_gt hNotLt
    have hNonpos : max (-100) (min 100 ((0.5 * cap - E) / 12)) ≤ 0 :=
      max_le (by norm_num) ((min_le_right 100 _).trans (by linarith))
    linarith
  · exact fun hLt ↦ (lt_min (by norm_num) (by linarith)).trans_le (le_max_right _ _)

/-- `storageRecoveryPower cap E` is strictly negative if and only if $0.5 \overline{E} < E$. -/
@[simp, grind =] theorem storageRecoveryPower_neg_iff (cap E : ℝ) :
    storageRecoveryPower cap E < 0 ↔ 0.5 * cap < E := by
  rw [storageRecoveryPower]
  constructor
  · intro hNeg
    by_contra hNotGt
    have hLe : E ≤ 0.5 * cap := le_of_not_gt hNotGt
    have hNonneg : 0 ≤ max (-100) (min 100 ((0.5 * cap - E) / 12)) :=
      (le_min (by norm_num) (by linarith)).trans (le_max_right _ _)
    linarith
  · exact fun hGt ↦ max_lt (by norm_num) ((min_le_right 100 _).trans_lt (by linarith))

/-- When controllable dispatch equals `storageAwareTarget`, the pre-storage system surplus
$P^{\mathrm{target}} + P^{\mathrm{ren}} - P^{\mathrm{true}}$ equals `storageRecoveryPower`. -/
@[simp, grind =] theorem storageAwareTarget_surplus_eq (cap pTrue pRen E : ℝ) :
    storageAwareTarget cap pTrue pRen E + pRen - pTrue = storageRecoveryPower cap E := by
  rw [storageAwareTarget]; ring

private lemma storageRecoveryPower_exp2_eq {E : ℝ} (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) :
    storageRecoveryPower exp2StorageSpec.cap E = (1000 - E) / 12 := by
  rcases hE with ⟨hE0, hEcap⟩
  rw [exp2StorageSpec_cap] at hEcap ⊢
  rw [storageRecoveryPower]
  have hSub : 0.5 * (2000 : ℝ) - E = 1000 - E := by ring
  rw [hSub, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma storageRecoveryPower_exp2_le_maxFeasibleCharge {E : ℝ}
    (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) :
    storageRecoveryPower exp2StorageSpec.cap E ≤ maxFeasibleCharge exp2StorageSpec E := by
  rw [storageRecoveryPower_exp2_eq hE]
  rcases hE with ⟨hE0, hEcap⟩
  rw [exp2StorageSpec_cap] at hEcap
  rw [maxFeasibleCharge, exp2StorageSpec_maxCharge, exp2StorageSpec_cap, exp2StorageSpec_dt,
    exp2StorageSpec_etaCharge]
  have hDiv : (2000 - E) / (1 / 12 * (0.95 : ℝ)) = (480000 - 240 * E) / 19 := by ring
  rw [hDiv]
  exact le_min (by linarith) (by linarith)

private lemma neg_maxFeasibleDischarge_le_storageRecoveryPower_exp2 {E : ℝ}
    (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) :
    -maxFeasibleDischarge exp2StorageSpec E ≤ storageRecoveryPower exp2StorageSpec.cap E := by
  rw [storageRecoveryPower_exp2_eq hE]
  rcases hE with ⟨hE0, hEcap⟩
  rw [exp2StorageSpec_cap] at hEcap
  rw [maxFeasibleDischarge, exp2StorageSpec_maxDischarge, exp2StorageSpec_etaDischarge,
    exp2StorageSpec_dt]
  have hMin : (E - 1000) / 12 ≤ min 1000 (0.95 * E / (1 / 12)) :=
    le_min (by linarith) (by linarith)
  linarith

/-- On the Experiment 2 storage specification, `storageRecoveryPower` is completely absorbed or
supplied by passive storage with zero residual mismatch across all $E \in [0, \overline{E}]$. -/
theorem residualPowerMismatch_exp2_storageRecoveryPower_eq_zero {E : ℝ}
    (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) :
    residualPowerMismatch exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) = 0 :=
  (residualPowerMismatch_eq_zero_iff isPhysicalStorageSpec_exp2StorageSpec hE.1 hE.2).mpr
    ⟨neg_maxFeasibleDischarge_le_storageRecoveryPower_exp2 hE,
      storageRecoveryPower_exp2_le_maxFeasibleCharge hE⟩

/-- Half capacity $0.5 \overline{E} = 1000\;\mathrm{MWh}$ ($50\%$ SOC) is an exact fixed point of
passive storage evolution under `storageRecoveryPower` in Experiment 2. -/
theorem passiveNextEnergy_exp2_storageRecoveryPower_fixed_point :
    passiveNextEnergy exp2StorageSpec (0.5 * exp2StorageSpec.cap)
        (storageRecoveryPower exp2StorageSpec.cap (0.5 * exp2StorageSpec.cap)) =
      0.5 * exp2StorageSpec.cap := by
  rw [(storageRecoveryPower_eq_zero_iff _ _).mpr rfl]
  have hHalf : (0.5 * exp2StorageSpec.cap) ∈ Set.Icc 0 exp2StorageSpec.cap := by
    rw [Set.mem_Icc, exp2StorageSpec_cap]
    norm_num
  rw [passiveNextEnergy,
    passiveChargePower_eq_zero_of_nonpos isPhysicalStorageSpec_exp2StorageSpec hHalf.2 le_rfl,
    passiveDischargePower_eq_zero_of_nonneg isPhysicalStorageSpec_exp2StorageSpec hHalf.1 le_rfl,
    storageNextEnergy_zero_zero]

/-- Quantitative linear contraction of stored energy toward $50\%$ SOC ($0.5 \overline{E}$) under
Experiment 2 storage-aware recovery control with uniform factor $2861 / 2880 < 1$. -/
theorem abs_passiveNextEnergy_exp2_sub_half_cap_le {E : ℝ}
    (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) :
    |passiveNextEnergy exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) -
        0.5 * exp2StorageSpec.cap| ≤
      (2861 / 2880) * |E - 0.5 * exp2StorageSpec.cap| := by
  have hRecLeCh := storageRecoveryPower_exp2_le_maxFeasibleCharge hE
  have hRecGeDis := neg_maxFeasibleDischarge_le_storageRecoveryPower_exp2 hE
  have hRec := storageRecoveryPower_exp2_eq hE
  have hHalf : (0.5 : ℝ) * exp2StorageSpec.cap = 1000 := by rw [exp2StorageSpec_cap]; norm_num
  rcases le_total E 1000 with hLow | hHigh
  · have hSur0 : 0 ≤ storageRecoveryPower exp2StorageSpec.cap E := by rw [hRec]; linarith
    have hDis0 := passiveDischargePower_eq_zero_of_nonneg
      isPhysicalStorageSpec_exp2StorageSpec hE.1 hSur0
    have hChEq : passiveChargePower exp2StorageSpec E
        (storageRecoveryPower exp2StorageSpec.cap E) = (1000 - E) / 12 := by
      rw [passiveChargePower, max_eq_left hSur0, min_eq_left hRecLeCh, hRec]
    have hStep : passiveNextEnergy exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) -
        0.5 * exp2StorageSpec.cap = (2861 / 2880) * (E - 0.5 * exp2StorageSpec.cap) := by
      rw [passiveNextEnergy, storageNextEnergy, hChEq, hDis0, hHalf, exp2StorageSpec_dt,
        exp2StorageSpec_etaCharge, exp2StorageSpec_etaDischarge]
      ring
    rw [hStep, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2861 / 2880)]
  · have hSur0 : storageRecoveryPower exp2StorageSpec.cap E ≤ 0 := by rw [hRec]; linarith
    have hCh0 := passiveChargePower_eq_zero_of_nonpos
      isPhysicalStorageSpec_exp2StorageSpec hE.2 hSur0
    have hNegLe : -storageRecoveryPower exp2StorageSpec.cap E ≤
        maxFeasibleDischarge exp2StorageSpec E := by linarith
    have hDisEq : passiveDischargePower exp2StorageSpec E
        (storageRecoveryPower exp2StorageSpec.cap E) = (E - 1000) / 12 := by
      rw [passiveDischargePower, max_eq_left (neg_nonneg.mpr hSur0), min_eq_left hNegLe, hRec]
      ring
    have hStep : passiveNextEnergy exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) -
        0.5 * exp2StorageSpec.cap = (679 / 684) * (E - 0.5 * exp2StorageSpec.cap) := by
      rw [passiveNextEnergy, storageNextEnergy, hCh0, hDisEq, hHalf, exp2StorageSpec_dt,
        exp2StorageSpec_etaCharge, exp2StorageSpec_etaDischarge]
      ring
    rw [hStep, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 679 / 684)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- Strict Lyapunov contraction toward $50\%$ SOC ($0.5 \overline{E}$) under Experiment 2
storage-aware recovery control whenever $E \in [0, \overline{E}]$ and $E \neq 0.5 \overline{E}$. -/
theorem abs_passiveNextEnergy_exp2_sub_half_cap_lt {E : ℝ}
    (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) (hne : E ≠ 0.5 * exp2StorageSpec.cap) :
    |passiveNextEnergy exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) -
        0.5 * exp2StorageSpec.cap| <
      |E - 0.5 * exp2StorageSpec.cap| := by
  have hPos : 0 < |E - 0.5 * exp2StorageSpec.cap| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact (abs_passiveNextEnergy_exp2_sub_half_cap_le hE).trans_lt (by linarith)

/-- Complete Lyapunov recovery guarantee for Experiment 2 storage-aware dispatch: across all
$E \in [0, \overline{E}]$, residual grid mismatch vanishes, stored energy remains in
$[0, \overline{E}]$, and every off-target state strictly contracts toward $0.5 \overline{E}$. -/
theorem exp2_storageRecovery_lyapunov_contraction {E : ℝ}
    (hE : E ∈ Set.Icc 0 exp2StorageSpec.cap) :
    residualPowerMismatch exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) = 0 ∧
      passiveNextEnergy exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) ∈
        Set.Icc 0 exp2StorageSpec.cap ∧
      (E ≠ 0.5 * exp2StorageSpec.cap →
        |passiveNextEnergy exp2StorageSpec E (storageRecoveryPower exp2StorageSpec.cap E) -
            0.5 * exp2StorageSpec.cap| <
          |E - 0.5 * exp2StorageSpec.cap|) :=
  ⟨residualPowerMismatch_exp2_storageRecoveryPower_eq_zero hE,
    passiveNextEnergy_mem_Icc isPhysicalStorageSpec_exp2StorageSpec hE.1 hE.2,
    abs_passiveNextEnergy_exp2_sub_half_cap_lt hE⟩

/-! ### 4. Transmission Line Overload Timer, Trip, Cooldown, and Reconnection State Machine -/

/-- Numerical parameters of a transmission line overload protection and cooldown relay: loading
ratio threshold, consecutive overloaded step count before trip, and post-trip cooldown steps. -/
@[ext]
structure ProtectionSpec where
  /-- Loading ratio threshold above which an online line increments its overload timer. -/
  overloadThreshold : ℝ
  /-- Sustained overload duration (in steps) causing an online line to trip. -/
  protectionSteps : ℕ
  /-- Post-trip cooldown duration (in steps) during which reconnection is prohibited. -/
  cooldownSteps : ℕ

/-- Experiment 1 line protection specification at loading threshold `thresh` ($1.00$, $1.05$, or
$1.10$): $30\;\mathrm{min} = 6$ protection steps and $240\;\mathrm{min} = 48$ cooldown steps. -/
def exp1ProtectionSpec (thresh : ℝ) : ProtectionSpec := ⟨thresh, 6, 48⟩
/-- Explicit unfolding of `exp1ProtectionSpec`. -/
theorem exp1ProtectionSpec_def (thresh : ℝ) : exp1ProtectionSpec thresh = ⟨thresh, 6, 48⟩ := rfl
@[simp, grind =] theorem exp1ProtectionSpec_overloadThreshold (thresh : ℝ) :
    (exp1ProtectionSpec thresh).overloadThreshold = thresh := rfl
@[simp, grind =] theorem exp1ProtectionSpec_protectionSteps (thresh : ℝ) :
    (exp1ProtectionSpec thresh).protectionSteps = 6 := rfl
@[simp, grind =] theorem exp1ProtectionSpec_cooldownSteps (thresh : ℝ) :
    (exp1ProtectionSpec thresh).cooldownSteps = 48 := rfl

/-- Experiment 2 line protection specification: loading threshold $1$, $6$ protection steps
($30\;\mathrm{min}$), and $48$ cooldown steps ($240\;\mathrm{min}$). -/
def exp2ProtectionSpec : ProtectionSpec := ⟨1, 6, 48⟩
/-- Explicit unfolding of `exp2ProtectionSpec`. -/
theorem exp2ProtectionSpec_def : exp2ProtectionSpec = ⟨1, 6, 48⟩ := rfl
@[simp, grind =] theorem exp2ProtectionSpec_overloadThreshold :
    exp2ProtectionSpec.overloadThreshold = 1 := rfl
@[simp, grind =] theorem exp2ProtectionSpec_protectionSteps :
    exp2ProtectionSpec.protectionSteps = 6 := rfl
@[simp, grind =] theorem exp2ProtectionSpec_cooldownSteps :
    exp2ProtectionSpec.cooldownSteps = 48 := rfl

/-- Operational relay state of a single transmission line: connection status `online`, consecutive
overload counter `overloadTimer`, and remaining post-trip lockout counter `cooldownTimer`. -/
@[ext]
structure LineRelayState where
  /-- Whether the transmission line is connected (`true`) or tripped offline (`false`). -/
  online : Bool
  /-- Number of consecutive steps the online line's loading ratio has exceeded threshold. -/
  overloadTimer : ℕ
  /-- Remaining cooldown steps before an offline line becomes eligible for reconnection. -/
  cooldownTimer : ℕ
  deriving DecidableEq

/-- Nominal online relay state with zero accumulated overload and zero cooldown. -/
def healthyRelayState : LineRelayState := ⟨true, 0, 0⟩
/-- Explicit unfolding of `healthyRelayState`. -/
theorem healthyRelayState_def : healthyRelayState = ⟨true, 0, 0⟩ := rfl
@[simp, grind =] theorem healthyRelayState_online : healthyRelayState.online = true := rfl
@[simp, grind =] theorem healthyRelayState_overloadTimer :
    healthyRelayState.overloadTimer = 0 := rfl
@[simp, grind =] theorem healthyRelayState_cooldownTimer :
    healthyRelayState.cooldownTimer = 0 := rfl

/-- Whether a controller reconnection request is admissible for relay state `st`: the line must be
offline (`online = false`) and its post-trip cooldown must have expired (`cooldownTimer = 0`). -/
def isReconnectionAdmissible (st : LineRelayState) : Bool :=
  !st.online && st.cooldownTimer == 0

/-- Explicit unfolding of `isReconnectionAdmissible`. -/
theorem isReconnectionAdmissible_def (st : LineRelayState) :
    isReconnectionAdmissible st = (!st.online && st.cooldownTimer == 0) := rfl
@[simp, grind =] theorem isReconnectionAdmissible_eq_true_iff (st : LineRelayState) :
    isReconnectionAdmissible st = true ↔ st.online = false ∧ st.cooldownTimer = 0 := by
  simp [isReconnectionAdmissible]
@[simp, grind =] theorem isReconnectionAdmissible_eq_false_iff (st : LineRelayState) :
    isReconnectionAdmissible st = false ↔ st.online = true ∨ st.cooldownTimer ≠ 0 := by
  cases h : st.online <;> simp [isReconnectionAdmissible, h]
@[simp, grind =] theorem isReconnectionAdmissible_healthyRelayState :
    isReconnectionAdmissible healthyRelayState = false := rfl

/-- Applies a controller reconnection request prior to power-flow evaluation: reconnects to
`healthyRelayState` if and only if `request = true` and `isReconnectionAdmissible st = true`. -/
def applyLineReconnection (st : LineRelayState) (request : Bool) : LineRelayState :=
  if request && isReconnectionAdmissible st then healthyRelayState else st
/-- Explicit unfolding of `applyLineReconnection`. -/
theorem applyLineReconnection_def (st : LineRelayState) (request : Bool) :
    applyLineReconnection st request =
      if request && isReconnectionAdmissible st then healthyRelayState else st := rfl
@[simp, grind =] theorem applyLineReconnection_false (st : LineRelayState) :
    applyLineReconnection st false = st := rfl
@[simp, grind =] theorem applyLineReconnection_of_online {st : LineRelayState}
    (hOn : st.online = true) (request : Bool) : applyLineReconnection st request = st := by
  simp [applyLineReconnection, isReconnectionAdmissible, hOn]
@[simp, grind =] theorem applyLineReconnection_of_cooldown_pos {st : LineRelayState}
    (hCool : 0 < st.cooldownTimer) (request : Bool) : applyLineReconnection st request = st := by
  have hNe : st.cooldownTimer ≠ 0 := Nat.pos_iff_ne_zero.mp hCool
  simp [applyLineReconnection, isReconnectionAdmissible, hNe]
@[simp, grind =] theorem applyLineReconnection_true_of_admissible {st : LineRelayState}
    (hAdm : isReconnectionAdmissible st = true) :
    applyLineReconnection st true = healthyRelayState := by simp [applyLineReconnection, hAdm]

/-- Decodes the discrete reconnection component $a^{\mathrm{rec}} \in \{0, 1, \ldots, N_{\ell}\}$:
$a^{\mathrm{rec}} = 0$ selects no line, while $a^{\mathrm{rec}} > 0$ requests reconnection of line
$a^{\mathrm{rec}} - 1$. -/
def selectsLineReconnection {nLines : ℕ} (aRec : Fin (nLines + 1)) (ℓ : Fin nLines) : Bool :=
  aRec.val == ℓ.val + 1
/-- Explicit unfolding of `selectsLineReconnection`. -/
theorem selectsLineReconnection_def {nLines : ℕ} (aRec : Fin (nLines + 1)) (ℓ : Fin nLines) :
    selectsLineReconnection aRec ℓ = (aRec.val == ℓ.val + 1) := rfl
@[simp, grind =] theorem selectsLineReconnection_zero {nLines : ℕ} (ℓ : Fin nLines) :
    selectsLineReconnection 0 ℓ = false := by simp [selectsLineReconnection]
@[simp, grind =] theorem selectsLineReconnection_succ {nLines : ℕ} (j ℓ : Fin nLines) :
    selectsLineReconnection j.succ ℓ = (j == ℓ) := by simp [selectsLineReconnection, Fin.ext_iff]

/-- Single-step post-power-flow protection and cooldown update for a transmission line with loading
ratio `rho`: increments `overloadTimer` when `st.online = true` and `rho > ps.overloadThreshold`
(tripping to `⟨false, 0, ps.cooldownSteps⟩` once `overloadTimer + 1 ≥ ps.protectionSteps`), resets
`overloadTimer` to `0` when `rho ≤ ps.overloadThreshold`, and decrements `cooldownTimer` offline. -/
noncomputable def stepLineProtection (ps : ProtectionSpec) (st : LineRelayState)
    (rho : ℝ) : LineRelayState :=
  if st.online then
    if ps.overloadThreshold < rho then
      if ps.protectionSteps ≤ st.overloadTimer + 1 then ⟨false, 0, ps.cooldownSteps⟩
      else ⟨true, st.overloadTimer + 1, 0⟩
    else healthyRelayState
  else ⟨false, 0, st.cooldownTimer - 1⟩

/-- Explicit unfolding of `stepLineProtection`. -/
theorem stepLineProtection_def (ps : ProtectionSpec) (st : LineRelayState) (rho : ℝ) :
    stepLineProtection ps st rho =
      if st.online then
        if ps.overloadThreshold < rho then
          if ps.protectionSteps ≤ st.overloadTimer + 1 then ⟨false, 0, ps.cooldownSteps⟩
          else ⟨true, st.overloadTimer + 1, 0⟩
        else healthyRelayState
      else ⟨false, 0, st.cooldownTimer - 1⟩ := rfl

/-- When an online line's loading ratio returns to or below `ps.overloadThreshold`, its overload
timer immediately resets to `0` and the line remains online (`healthyRelayState`). -/
@[simp, grind =]
theorem stepLineProtection_of_online_of_le (ps : ProtectionSpec) {st : LineRelayState} {rho : ℝ}
    (hOn : st.online = true) (hLe : rho ≤ ps.overloadThreshold) :
    stepLineProtection ps st rho = healthyRelayState := by
  rw [stepLineProtection, ite_eq_left hOn, ite_eq_right (not_lt.mpr hLe)]

/-- Full single-step timer reset: for any online line and any reconnection request, a loading ratio
`rho ≤ ps.overloadThreshold` resets the relay to `healthyRelayState`. -/
theorem stepLineProtection_applyLineReconnection_of_online_of_le (ps : ProtectionSpec)
    {st : LineRelayState} (request : Bool) {rho : ℝ}
    (hOn : st.online = true) (hLe : rho ≤ ps.overloadThreshold) :
    stepLineProtection ps (applyLineReconnection st request) rho = healthyRelayState := by
  rw [applyLineReconnection_of_online hOn, stepLineProtection_of_online_of_le ps hOn hLe]

@[simp, grind =]
theorem stepLineProtection_of_offline (ps : ProtectionSpec) {st : LineRelayState}
    (hOff : st.online = false) (rho : ℝ) :
    stepLineProtection ps st rho = ⟨false, 0, st.cooldownTimer - 1⟩ := by
  simp [stepLineProtection, hOff]

/-- Closed-loop multi-step relay evolution from initial state `st₀` under per-step reconnection
requests `req` (applied prior to power flow) and realized loading ratios `rho`. -/
noncomputable def runLineRelay (ps : ProtectionSpec) (st₀ : LineRelayState)
    (req : ℕ → Bool) (rho : ℕ → ℝ) : ℕ → LineRelayState
  | 0 => st₀
  | n + 1 => stepLineProtection ps (applyLineReconnection (runLineRelay ps st₀ req rho n) (req n))
      (rho n)

@[simp, grind =]
theorem runLineRelay_zero (ps : ProtectionSpec) (st₀ : LineRelayState)
    (req : ℕ → Bool) (rho : ℕ → ℝ) : runLineRelay ps st₀ req rho 0 = st₀ := rfl

@[simp, grind =]
theorem runLineRelay_succ (ps : ProtectionSpec) (st₀ : LineRelayState)
    (req : ℕ → Bool) (rho : ℕ → ℝ) (n : ℕ) :
    runLineRelay ps st₀ req rho (n + 1) =
      stepLineProtection ps (applyLineReconnection (runLineRelay ps st₀ req rho n) (req n))
        (rho n) := rfl

/-- Before sustained overload reaches `ps.protectionSteps`, the line stays online and accumulates
exact consecutive overload count `k`. -/
theorem runLineRelay_eq_of_sustained_overload_lt (ps : ProtectionSpec) (req : ℕ → Bool)
    (rho : ℕ → ℝ) {k : ℕ} (hk : k < ps.protectionSteps)
    (hOver : ∀ j < k, ps.overloadThreshold < rho j) :
    runLineRelay ps healthyRelayState req rho k = ⟨true, k, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < ps.protectionSteps := Nat.lt_of_succ_lt hk
    have hPrev := ih hk' (fun j hj ↦ hOver j (Nat.lt_succ_of_lt hj))
    rw [runLineRelay_succ, hPrev, applyLineReconnection_of_online rfl,
      stepLineProtection, ite_eq_left rfl, ite_eq_left (hOver k (Nat.lt_succ_self k)),
      ite_eq_right (Nat.not_le.mpr hk)]

/-- Sustained-overload trip theorem: when `0 < ps.protectionSteps` and loading exceeds
`ps.overloadThreshold` for `ps.protectionSteps` consecutive steps from `healthyRelayState`, the line
trips offline at step `ps.protectionSteps` with cooldown initialized to `ps.cooldownSteps`. -/
theorem runLineRelay_trip_at_protectionSteps {ps : ProtectionSpec} (req : ℕ → Bool)
    (rho : ℕ → ℝ) (hPos : 0 < ps.protectionSteps)
    (hOver : ∀ j < ps.protectionSteps, ps.overloadThreshold < rho j) :
    runLineRelay ps healthyRelayState req rho ps.protectionSteps =
      ⟨false, 0, ps.cooldownSteps⟩ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hPos
  have hBefore : runLineRelay ps healthyRelayState req rho m = ⟨true, m, 0⟩ :=
    runLineRelay_eq_of_sustained_overload_lt ps req rho (by omega) (fun j hj ↦ hOver j (by omega))
  have hOverM : ps.overloadThreshold < rho m := hOver m (by omega)
  rw [hm, runLineRelay_succ, hBefore, applyLineReconnection_of_online rfl,
    stepLineProtection, ite_eq_left rfl, ite_eq_left hOverM]
  dsimp only
  rw [← hm, ite_eq_left le_rfl]

/-- Cooldown countdown theorem: starting from a newly tripped state `⟨false, 0, c⟩`, for every
`k ≤ c` steps and regardless of controller reconnection requests `req`, the line remains offline
with remaining cooldown `c - k`. -/
theorem runLineRelay_cooldown_countdown (ps : ProtectionSpec) (req : ℕ → Bool)
    (rho : ℕ → ℝ) {c k : ℕ} (hk : k ≤ c) :
    runLineRelay ps ⟨false, 0, c⟩ req rho k = ⟨false, 0, c - k⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ c := Nat.le_of_succ_le hk
    have hPos : 0 < c - k := by omega
    rw [runLineRelay_succ, ih hk', applyLineReconnection_of_cooldown_pos hPos,
      stepLineProtection_of_offline ps rfl]
    ext <;> simp
    omega

/-- Throughout all `k < ps.cooldownSteps` steps after a trip, reconnection remains inadmissible
regardless of controller requests. -/
theorem runLineRelay_not_admissible_of_lt_cooldownSteps (ps : ProtectionSpec) (req : ℕ → Bool)
    (rho : ℕ → ℝ) {k : ℕ} (hk : k < ps.cooldownSteps) :
    isReconnectionAdmissible
        (runLineRelay ps ⟨false, 0, ps.cooldownSteps⟩ req rho k) = false := by
  rw [runLineRelay_cooldown_countdown ps req rho hk.le]
  simp only [isReconnectionAdmissible_eq_false_iff]
  right
  omega

/-- Immediately after `ps.cooldownSteps` offline steps, the cooldown expires (`cooldownTimer = 0`)
and the tripped line becomes eligible for controller reconnection. -/
theorem runLineRelay_admissible_at_cooldownSteps (ps : ProtectionSpec) (req : ℕ → Bool)
    (rho : ℕ → ℝ) :
    isReconnectionAdmissible
        (runLineRelay ps ⟨false, 0, ps.cooldownSteps⟩ req rho ps.cooldownSteps) = true := by
  rw [runLineRelay_cooldown_countdown ps req rho le_rfl, Nat.sub_self]
  rfl

/-- Applying a reconnection request immediately after `ps.cooldownSteps` offline steps restores the
line to `healthyRelayState`. -/
theorem applyLineReconnection_runLineRelay_at_cooldownSteps (ps : ProtectionSpec)
    (req : ℕ → Bool) (rho : ℕ → ℝ) :
    applyLineReconnection
        (runLineRelay ps ⟨false, 0, ps.cooldownSteps⟩ req rho ps.cooldownSteps) true =
      healthyRelayState :=
  applyLineReconnection_true_of_admissible (runLineRelay_admissible_at_cooldownSteps ps req rho)

/-- Complete Experiment 2 ($6$-step / $30\;\mathrm{min}$ sustained overload trip and $48$-step /
$240\;\mathrm{min}$ cooldown lockout) lifecycle from `healthyRelayState`. -/
theorem exp2_sustained_overload_trip_and_cooldown (req : ℕ → Bool) (rho : ℕ → ℝ)
    (hOver : ∀ j < 6, 1 < rho j) :
    (∀ k < 6, (runLineRelay exp2ProtectionSpec healthyRelayState req rho k).online = true) ∧
      runLineRelay exp2ProtectionSpec healthyRelayState req rho 6 = ⟨false, 0, 48⟩ ∧
      (∀ k < 48,
        isReconnectionAdmissible
          (runLineRelay exp2ProtectionSpec ⟨false, 0, 48⟩ req rho k) = false) ∧
      isReconnectionAdmissible
        (runLineRelay exp2ProtectionSpec ⟨false, 0, 48⟩ req rho 48) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hEq := runLineRelay_eq_of_sustained_overload_lt exp2ProtectionSpec req rho hk
      (fun j hj ↦ hOver j (hj.trans hk))
    rw [hEq]
  · exact runLineRelay_trip_at_protectionSteps req rho (by decide) hOver
  · intro k hk
    exact runLineRelay_not_admissible_of_lt_cooldownSteps exp2ProtectionSpec req rho hk
  · exact runLineRelay_admissible_at_cooldownSteps exp2ProtectionSpec req rho

end PowerGrid

end Papers.arxiv_2609_27229
end
