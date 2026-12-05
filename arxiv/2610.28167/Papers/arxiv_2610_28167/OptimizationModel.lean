module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wang, Robert Mieth, Ahmed Aziz Ezzat,
   "From Market Signals to Maintenance Decisions: Grid-Informed Maintenance Optimization in
   Offshore Wind Farms", arXiv:2610.28167 (v1), https://arxiv.org/abs/2610.28167v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grid-Informed Maintenance Optimization Formulation and Rolling-Horizon Algorithm

This module formalizes the mixed-integer linear programming formulation for Grid-Informed
Maintenance Scheduling (GIMS) from Section 2.2 (`s:formulation`) and the iterative rolling-horizon
solution procedure from Section 2.3 (`S:algorithm`, Algorithm 1 `alg:GIMS`) of Wang, Mieth, and
Ezzat (`arXiv:2610.28167v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28167.GimsProblem`, `Papers.arxiv_2610_28167.GimsSchedule`:
  offshore wind farm maintenance optimization instance and two-stage STH/LTH decision schedule.
* `Papers.arxiv_2610_28167.sthProfit`, `Papers.arxiv_2610_28167.lthProfit`,
  `Papers.arxiv_2610_28167.totalProfit`: day-ahead STH profit $z$, daily LTH profit $z_d$, and
  combined objective $z + \sum_{d \in \mathcal{D}} z_d$.
* `Papers.arxiv_2610_28167.GimsFeasible`, `Papers.arxiv_2610_28167.gimsFeasible_iff`:
  complete feasibility predicate encoding all generation, curtailment, health, downtime,
  extension, vessel, crew, overtime, availability, and travel-time constraints.
* `Papers.arxiv_2610_28167.sth_effective_generation_bound`,
  `Papers.arxiv_2610_28167.lth_effective_generation_bound`,
  `Papers.arxiv_2610_28167.curtailment_absorbs_outage_sth`,
  `Papers.arxiv_2610_28167.sth_outage_cap_loss_eq_posPart`: farm-grid generation bounds and
  curtailment absorption of maintenance outages.
* `Papers.arxiv_2610_28167.unfinished_zero_optimal_of_remTime_zero`,
  `Papers.arxiv_2610_28167.vesselSth_zero_optimal_of_no_sth_maint`,
  `Papers.arxiv_2610_28167.vesselLth_zero_optimal_of_no_lth_maint`: optimality of zeroing
  big-$M$ binary indicators when complementary lower triggers vanish.
* `Papers.arxiv_2610_28167.sthWindow`, `Papers.arxiv_2610_28167.lthWindow`,
  `Papers.arxiv_2610_28167.TurbineHealth`, `Papers.arxiv_2610_28167.gimsTurbineUpdate`,
  `Papers.arxiv_2610_28167.gimsRollingRun`: rolling-horizon time windows, post-execution turbine
  state transition, and multi-day schedule concatenation.
* `Papers.arxiv_2610_28167.exists_feasible_gimsSchedule`,
  `Papers.arxiv_2610_28167.not_feasible_gimsSchedule_unscheduled`: concrete two-turbine
  positive and negative feasibility benchmarks.

## Source correspondence

* `IISE_Transactions_Latex_Template.tex` (`arXiv:2610.28167v1`):
  - `\label{eq:obj_fun}`, `\label{LTH_prof}`:
    `sthStatus`, `extLostProd`, `sthProfit`, `lthProfit`, `totalProfit`.
  - `\label{eq:nom_power_STH}`,
    `\label{eq:cur_power_LTH}`: `nomPowerSth`, `postCurtailedSth`, `nomPowerLth`,
    `postCurtailedLth`.
  - `\label{requirment}`, `\label{eq:travel time}`: `maintReq`, `GimsFeasible`.
  - `\label{S:farm-grid interaction}`, `\label{subsec:log}`:
    `sth_effective_generation_bound`, `lth_effective_generation_bound`,
    `curtailment_absorbs_outage_sth`, `sth_outage_cap_loss_eq_posPart`,
    `unfinished_zero_optimal_of_remTime_zero`, `vesselSth_zero_optimal_of_no_sth_maint`,
    `vesselLth_zero_optimal_of_no_lth_maint`.
  - `\label{alg:GIMS}`: `sthWindow`, `lthWindow`, `TurbineHealth`, `gimsTurbineUpdate`,
    `gimsRollingRun`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Proposition 1
(`prop:aware_vs_blind`).
-/

public section

namespace Papers.arxiv_2610_28167

/-! ### Binary-to-Real Indicator Coercion and Problem Structures -/

/-- Real-valued $\{0, 1\}$ encoding of a Boolean decision or status indicator. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
lemma boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := by rfl

/-- Evaluation of `boolToReal` at `false`. -/
@[simp]
lemma boolToReal_false : boolToReal false = 0 := by rfl

/-- Evaluation of `boolToReal` at `true`. -/
@[simp]
lemma boolToReal_true : boolToReal true = 1 := by rfl

/-- `boolToReal` is nonnegative for every Boolean input. -/
@[simp]
lemma boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by cases b <;> simp

/-- `boolToReal` never exceeds $1$. -/
@[simp]
lemma boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by cases b <;> simp

/-- Complement identity $1 - \mathbf{1}_b = \mathbf{1}_{\neg b}$ for Boolean indicators. -/
lemma one_sub_boolToReal (b : Bool) : 1 - boolToReal b = boolToReal (!b) := by
  cases b <;> norm_num

/-- Parameters and exogenous forecasts defining a single rolling-horizon instance of the GIMS
offshore wind farm optimization problem over turbine index type `ι` and long-term horizon length
`N_D` (in days). -/
@[ext]
structure GimsProblem (ι : Type*) (N_D : ℕ) where
  /-- Marginal economic value $C^\lambda$ assigned to preserving one day of usable turbine life. -/
  cLambda : ℝ
  /-- Preventive maintenance repair cost $C^{\mathrm{PM}}$. -/
  cPM : ℝ
  /-- Corrective maintenance repair cost $C^{\mathrm{CM}}$. -/
  cCM : ℝ
  /-- Hourly maintenance crew cost rate $C^c$. -/
  cCrew : ℝ
  /-- Hourly maintenance overtime cost rate $C^o$. -/
  cOvertime : ℝ
  /-- Daily vessel charter cost rate $C^v$. -/
  cVessel : ℝ
  /-- Rated power capacity $R$ of an individual wind turbine (in MW). -/
  ratedCap : ℝ
  /-- One-way vessel travel time $T$ between port and wind farm (in hours). -/
  travelTime : ℝ
  /-- Remaining-useful-life threshold $N^\lambda$ triggering required maintenance. -/
  rulThresh : ℝ
  /-- Maximum number $N^c$ of maintenance crews available. -/
  maxCrews : ℝ
  /-- Regular daily working hours $N^w$ per crew. -/
  workHours : ℝ
  /-- Daily overtime hour cap $N^o$ per crew. -/
  overtimeCap : ℝ
  /-- Big-$M$ upper bound $M_1$ linking remaining maintenance duration to the extension binary. -/
  bigM1 : ℝ
  /-- Big-$M$ upper bound $M_2$ linking scheduled maintenance counts to daily vessel chartering. -/
  bigM2 : ℝ
  /-- Initial remaining useful life $\lambda_i$ (in days) of turbine $i$. -/
  rul : ι → ℝ
  /-- Post-ante indicator $\rho_i$ that maintenance on turbine $i$ carries over from the prior
  day. -/
  ongoing : ι → Bool
  /-- Operational status indicator $s_{d,i}$ of turbine $i$ on LTH day $d$. -/
  lthStatus : Fin N_D → ι → Bool
  /-- Day-ahead electricity market price $\kappa_t$ at STH hour $t$. -/
  sthPrice : Fin 24 → ℝ
  /-- Daily electricity market price $\kappa_d$ on LTH day $d$. -/
  lthPrice : Fin N_D → ℝ
  /-- Grid curtailment fraction $C_t \in [0, 1]$ at STH hour $t$. -/
  sthCurtail : Fin 24 → ℝ
  /-- Daily grid curtailment fraction $C_d \in [0, 1]$ on LTH day $d$. -/
  lthCurtail : Fin N_D → ℝ
  /-- Weather-dependent hourly turbine capacity factor $f_{t,i}$ at STH hour $t$. -/
  sthCapFactor : Fin 24 → ι → ℝ
  /-- Weather-dependent daily turbine capacity factor $f_{d,i}$ on LTH day $d$. -/
  lthCapFactor : Fin N_D → ι → ℝ
  /-- Weather-adjusted expected maintenance duration $\theta_{t,i}$ (in hours) at STH hour $t$. -/
  sthDuration : Fin 24 → ι → ℕ
  /-- Weather-adjusted expected maintenance duration $\theta_{d,i}$ (in hours) on LTH day $d$. -/
  lthDuration : Fin N_D → ι → ℕ

/-- Decision variables of the two-horizon GIMS optimization schedule over turbine set `ι` and
long-term horizon length `N_D`. -/
@[ext]
structure GimsSchedule (ι : Type*) (N_D : ℕ) where
  /-- Average power $p_{t,i}$ generated by turbine $i$ during STH hour $t$. -/
  pSth : Fin 24 → ι → ℝ
  /-- Daily energy production $p_{d,i}$ generated by turbine $i$ on LTH day $d$. -/
  pLth : Fin N_D → ι → ℝ
  /-- Binary decision $m_{t,i}$ scheduling maintenance on turbine $i$ to start at STH hour $t$. -/
  mSth : Fin 24 → ι → Bool
  /-- Binary decision $m_{d,i}$ scheduling maintenance on turbine $i$ on LTH day $d$. -/
  mLth : Fin N_D → ι → Bool
  /-- Binary indicator $a_{t,i}$ that turbine $i$ is available during STH hour $t$. -/
  aSth : Fin 24 → ι → Bool
  /-- Binary indicator $a_{d,i}$ that turbine $i$ is available during LTH day $d$. -/
  aLth : Fin N_D → ι → Bool
  /-- Binary indicator $u_{t,i}$ that turbine $i$ is shut down under maintenance at STH hour $t$. -/
  uSth : Fin 24 → ι → Bool
  /-- Binary decision $x_{t,i}$ dispatching a maintenance crew to turbine $i$ at STH hour $t$. -/
  xSth : Fin 24 → ι → Bool
  /-- Binary indicator $\pi_i$ that STH maintenance on turbine $i$ extends beyond the STH. -/
  unfinished : ι → Bool
  /-- Remaining maintenance duration $r_i$ (in hours) spilling beyond the STH for turbine $i$. -/
  remTime : ι → ℝ
  /-- Total crew overtime hours $o$ accrued during the STH. -/
  overtimeSth : ℝ
  /-- Total crew overtime hours $o_d$ accrued on LTH day $d$. -/
  overtimeLth : Fin N_D → ℝ
  /-- Binary decision $v$ chartering a maintenance vessel for the STH. -/
  vesselSth : Bool
  /-- Binary decision $v_d$ chartering a maintenance vessel on LTH day $d$. -/
  vesselLth : Fin N_D → Bool

/-! ### Status Indicators, Generation Limits, Profit Objective, and Feasibility -/

variable {ι : Type*} {N_D : ℕ}

/-- Short-term turbine operational status indicator $s_i = \mathbf{1}\{\lambda_i > 1\}$. -/
noncomputable def sthStatus (rul : ℝ) : ℝ :=
  if 1 < rul then 1 else 0

/-- Definitional unfolding of `sthStatus`. -/
lemma sthStatus_def (rul : ℝ) : sthStatus rul = if 1 < rul then 1 else 0 := by rfl

/-- Evaluation of `sthStatus` when $1 < \lambda_i$. -/
@[simp]
lemma sthStatus_of_lt {rul : ℝ} (h : 1 < rul) : sthStatus rul = 1 := by
  rw [sthStatus_def]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

/-- Evaluation of `sthStatus` when $\lambda_i \le 1$. -/
@[simp]
lemma sthStatus_of_le {rul : ℝ} (h : rul ≤ 1) : sthStatus rul = 0 := by
  rw [sthStatus_def]; exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_lt.mpr h))

/-- Maintenance requirement indicator $\chi_i = \mathbf{1}\{\lambda_i \le N^\lambda\}$. -/
noncomputable def maintReq (rulThresh rul : ℝ) : ℝ :=
  if rul ≤ rulThresh then 1 else 0

/-- Definitional unfolding of `maintReq`. -/
lemma maintReq_def (rulThresh rul : ℝ) :
    maintReq rulThresh rul = if rul ≤ rulThresh then 1 else 0 := by rfl

/-- Evaluation of `maintReq` when $\lambda_i \le N^\lambda$. -/
@[simp]
lemma maintReq_of_le {rulThresh rul : ℝ} (h : rul ≤ rulThresh) : maintReq rulThresh rul = 1 := by
  rw [maintReq_def]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

/-- Evaluation of `maintReq` when $N^\lambda < \lambda_i$. -/
@[simp]
lemma maintReq_of_gt {rulThresh rul : ℝ} (h : rulThresh < rul) : maintReq rulThresh rul = 0 := by
  rw [maintReq_def]; exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_le.mpr h))

/-- Nominal pre-curtailed and pre-maintenance farm power $P^{\mathrm{nom}}_t = R \sum_i f_{t,i}$
at STH hour $t$. -/
def nomPowerSth [Fintype ι] (P : GimsProblem ι N_D) (t : Fin 24) : ℝ :=
  P.ratedCap * ∑ i : ι, P.sthCapFactor t i

/-- Definitional unfolding of `nomPowerSth`. -/
lemma nomPowerSth_def [Fintype ι] (P : GimsProblem ι N_D) (t : Fin 24) :
    nomPowerSth P t = P.ratedCap * ∑ i : ι, P.sthCapFactor t i := by rfl

/-- Post-curtailed farm generation limit $P_t = (1 - C_t) P^{\mathrm{nom}}_t$ at STH hour $t$. -/
def postCurtailedSth [Fintype ι] (P : GimsProblem ι N_D) (t : Fin 24) : ℝ :=
  (1 - P.sthCurtail t) * nomPowerSth P t

/-- Definitional unfolding of `postCurtailedSth`. -/
lemma postCurtailedSth_def [Fintype ι] (P : GimsProblem ι N_D) (t : Fin 24) :
    postCurtailedSth P t = (1 - P.sthCurtail t) * nomPowerSth P t := by rfl

/-- Nominal daily farm energy $P^{\mathrm{nom}}_d = 24 R \sum_i f_{d,i}$ on LTH day $d$. -/
def nomPowerLth [Fintype ι] (P : GimsProblem ι N_D) (d : Fin N_D) : ℝ :=
  24 * P.ratedCap * ∑ i : ι, P.lthCapFactor d i

/-- Definitional unfolding of `nomPowerLth`. -/
lemma nomPowerLth_def [Fintype ι] (P : GimsProblem ι N_D) (d : Fin N_D) :
    nomPowerLth P d = 24 * P.ratedCap * ∑ i : ι, P.lthCapFactor d i := by rfl

/-- Post-curtailed daily farm generation limit $P_d = (1 - C_d) P^{\mathrm{nom}}_d$ on LTH day
$d$. -/
def postCurtailedLth [Fintype ι] (P : GimsProblem ι N_D) (d : Fin N_D) : ℝ :=
  (1 - P.lthCurtail d) * nomPowerLth P d

/-- Definitional unfolding of `postCurtailedLth`. -/
lemma postCurtailedLth_def [Fintype ι] (P : GimsProblem ι N_D) (d : Fin N_D) :
    postCurtailedLth P d = (1 - P.lthCurtail d) * nomPowerLth P d := by rfl

/-- Expected lost production $\tilde{p}_{1,i} = a_{1,i} f_{1,i} R (2 T \pi_i + r_i)$ on the first
day of the LTH caused by extending unfinished STH maintenance on turbine $i$. -/
def extLostProd [NeZero N_D] (P : GimsProblem ι N_D) (S : GimsSchedule ι N_D) (i : ι) : ℝ :=
  boolToReal (S.aLth 0 i) * P.lthCapFactor 0 i * P.ratedCap *
    (2 * P.travelTime * boolToReal (S.unfinished i) + S.remTime i)

/-- Definitional unfolding of `extLostProd`. -/
lemma extLostProd_def [NeZero N_D] (P : GimsProblem ι N_D) (S : GimsSchedule ι N_D) (i : ι) :
    extLostProd P S i = boolToReal (S.aLth 0 i) * P.lthCapFactor 0 i * P.ratedCap *
      (2 * P.travelTime * boolToReal (S.unfinished i) + S.remTime i) := by rfl

/-- Day-ahead short-term horizon profit $z$, combining operating revenue minus crew dispatch,
preventive/corrective repair, maintenance extension, overtime, and vessel charter costs. -/
noncomputable def sthProfit [Fintype ι] [NeZero N_D] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) : ℝ :=
  (∑ i : ι, ((∑ t : Fin 24,
      (P.sthPrice t * S.pSth t i - P.cCrew * boolToReal (S.xSth t i) -
        (1 - boolToReal (P.ongoing i)) *
          (sthStatus (P.rul i) * P.cPM + (1 - sthStatus (P.rul i)) * P.cCM) *
          boolToReal (S.mSth t i))) -
      (P.cVessel * boolToReal (S.unfinished i) + P.lthPrice 0 * extLostProd P S i))) -
    P.cOvertime * S.overtimeSth - P.cVessel * boolToReal S.vesselSth

/-- Definitional unfolding of `sthProfit`. -/
lemma sthProfit_def [Fintype ι] [NeZero N_D] (P : GimsProblem ι N_D) (S : GimsSchedule ι N_D) :
    sthProfit P S =
      (∑ i : ι, ((∑ t : Fin 24,
          (P.sthPrice t * S.pSth t i - P.cCrew * boolToReal (S.xSth t i) -
            (1 - boolToReal (P.ongoing i)) *
              (sthStatus (P.rul i) * P.cPM + (1 - sthStatus (P.rul i)) * P.cCM) *
              boolToReal (S.mSth t i))) -
          (P.cVessel * boolToReal (S.unfinished i) + P.lthPrice 0 * extLostProd P S i))) -
        P.cOvertime * S.overtimeSth - P.cVessel * boolToReal S.vesselSth := by rfl

/-- Long-term horizon profit $z_d$ on day $d$, combining daily operating revenue minus crew work,
preventive/corrective repair, deferred-maintenance penalty, overtime, and vessel charter costs. -/
def lthProfit [Fintype ι] (P : GimsProblem ι N_D) (S : GimsSchedule ι N_D) (d : Fin N_D) : ℝ :=
  (∑ i : ι, (P.lthPrice d * S.pLth d i -
      P.cCrew * (P.lthDuration d i : ℝ) * boolToReal (S.mLth d i) -
      (1 - boolToReal (P.ongoing i)) *
        (boolToReal (P.lthStatus d i) * P.cPM + (1 - boolToReal (P.lthStatus d i)) * P.cCM) *
        boolToReal (S.mLth d i) -
      P.cLambda * (P.rul i - (d.val + 1 : ℝ)) * boolToReal (S.mLth d i))) -
    P.cOvertime * S.overtimeLth d - P.cVessel * boolToReal (S.vesselLth d)

/-- Definitional unfolding of `lthProfit`. -/
lemma lthProfit_def [Fintype ι] (P : GimsProblem ι N_D) (S : GimsSchedule ι N_D) (d : Fin N_D) :
    lthProfit P S d =
      (∑ i : ι, (P.lthPrice d * S.pLth d i -
          P.cCrew * (P.lthDuration d i : ℝ) * boolToReal (S.mLth d i) -
          (1 - boolToReal (P.ongoing i)) *
            (boolToReal (P.lthStatus d i) * P.cPM + (1 - boolToReal (P.lthStatus d i)) * P.cCM) *
            boolToReal (S.mLth d i) -
          P.cLambda * (P.rul i - (d.val + 1 : ℝ)) * boolToReal (S.mLth d i))) -
        P.cOvertime * S.overtimeLth d - P.cVessel * boolToReal (S.vesselLth d) := by rfl

/-- Combined STH and LTH objective $z + \sum_{d \in \mathcal{D}} z_d$ maximized by GIMS. -/
noncomputable def totalProfit [Fintype ι] [NeZero N_D] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) : ℝ :=
  sthProfit P S + ∑ d : Fin N_D, lthProfit P S d

/-- Definitional unfolding of `totalProfit`. -/
lemma totalProfit_def [Fintype ι] [NeZero N_D] (P : GimsProblem ι N_D) (S : GimsSchedule ι N_D) :
    totalProfit P S = sthProfit P S + ∑ d : Fin N_D, lthProfit P S d := by rfl

/-- Complete MILP feasibility predicate for a GIMS schedule `S` with respect to problem `P`,
comprising variable nonnegativity, farm-grid power generation bounds, turbine health scheduling,
shutdown duration, unfinished maintenance and vessel big-$M$ coupling, crew dispatch, regular and
overtime working-hour budgets, turbine availability restoration, and vessel travel-time bounds. -/
def GimsFeasible [Fintype ι] [NeZero N_D] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) : Prop :=
  (∀ t i, 0 ≤ S.pSth t i) ∧
  (∀ d i, 0 ≤ S.pLth d i) ∧
  (∀ i, 0 ≤ S.remTime i) ∧
  0 ≤ S.overtimeSth ∧
  (∀ d, 0 ≤ S.overtimeLth d) ∧
  (∀ t i, S.pSth t i ≤ boolToReal (S.aSth t i) * P.sthCapFactor t i * P.ratedCap) ∧
  (∀ d i, S.pLth d i ≤ 24 * boolToReal (S.aLth d i) * P.lthCapFactor d i * P.ratedCap) ∧
  (∀ d i, S.pLth d i ≤
    P.lthCapFactor d i * (24 - (P.lthDuration d i : ℝ) * boolToReal (S.mLth d i)) * P.ratedCap) ∧
  (∀ t, (∑ i : ι, S.pSth t i) ≤ postCurtailedSth P t) ∧
  (∀ d, (∑ i : ι, S.pLth d i) ≤ postCurtailedLth P d) ∧
  (∀ i, (∑ t : Fin 24, boolToReal (S.mSth t i)) + (∑ d : Fin N_D, boolToReal (S.mLth d i)) =
    maintReq P.rulThresh (P.rul i)) ∧
  (∀ t i, min (24 - (t.val + 1 : ℝ)) (P.sthDuration t i : ℝ) * boolToReal (S.mSth t i) ≤
    ∑ t' ∈ Finset.univ.filter (fun t' : Fin 24 ↦
      t.val ≤ t'.val ∧ t'.val + 1 ≤ min 24 (t.val + 1 + P.sthDuration t i)),
      boolToReal (S.uSth t' i)) ∧
  (∀ i, (∑ t : Fin 24,
    boolToReal (S.mSth t i) * max ((P.sthDuration t i : ℝ) - 24 + (t.val + 1 : ℝ)) 0) ≤
    S.remTime i) ∧
  (∀ i, S.remTime i ≤ P.bigM1 * boolToReal (S.unfinished i)) ∧
  ((∑ t : Fin 24, ∑ i : ι, boolToReal (S.mSth t i)) ≤ P.bigM2 * boolToReal S.vesselSth) ∧
  (∀ d, (∑ i : ι, boolToReal (S.mLth d i)) ≤ P.bigM2 * boolToReal (S.vesselLth d)) ∧
  (∀ t, (∑ i : ι, boolToReal (S.xSth t i)) ≤ P.maxCrews) ∧
  ((∑ t : Fin 24, ∑ i : ι, boolToReal (S.xSth t i)) ≤ P.maxCrews * P.workHours + S.overtimeSth) ∧
  (S.overtimeSth ≤ P.maxCrews * P.overtimeCap) ∧
  ((∑ i : ι, ((P.lthDuration 0 i : ℝ) * boolToReal (S.mLth 0 i) +
    (2 * P.travelTime * boolToReal (S.unfinished i) + S.remTime i))) ≤
    P.maxCrews * P.workHours + S.overtimeLth 0) ∧
  (∀ d : Fin N_D, 1 ≤ d.val →
    (∑ i : ι, (P.lthDuration d i : ℝ) * boolToReal (S.mLth d i)) ≤
      P.maxCrews * P.workHours + S.overtimeLth d) ∧
  (∀ d : Fin N_D, S.overtimeLth d ≤ P.maxCrews * P.overtimeCap) ∧
  (∀ t : Fin 24, t.val + 1 < 24 → ∀ i : ι,
    boolToReal (S.aSth t i) ≤ sthStatus (P.rul i) * (1 - boolToReal (P.ongoing i)) +
      ∑ t' : Fin 24, ((24 - (t'.val + 1 : ℝ)) / (24 - (t.val + 1 : ℝ))) *
        boolToReal (S.mSth t' i)) ∧
  (∀ d : Fin N_D, d.val + 1 < N_D → ∀ i : ι,
    boolToReal (S.aLth d i) ≤ boolToReal (P.lthStatus d i) * (1 - boolToReal (P.ongoing i)) +
      ∑ d' : Fin N_D, (((N_D : ℝ) - (d'.val + 1 : ℝ)) / ((N_D : ℝ) - (d.val + 1 : ℝ))) *
        boolToReal (S.mLth d' i)) ∧
  (∀ t i, boolToReal (S.aSth t i) ≤ 1 - boolToReal (S.uSth t i)) ∧
  (∀ t i, boolToReal (S.uSth t i) ≤ boolToReal (S.xSth t i)) ∧
  (∀ i, (2 * P.travelTime + 1) *
    ((∑ t : Fin 24, boolToReal (S.mSth t i)) + boolToReal (P.ongoing i)) ≤
    ∑ t : Fin 24, boolToReal (S.xSth t i))

/-- Logical characterization of `GimsFeasible` as the conjunction of all GIMS constraints. -/
theorem gimsFeasible_iff [Fintype ι] [NeZero N_D] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) :
    GimsFeasible P S ↔
      (∀ t i, 0 ≤ S.pSth t i) ∧
      (∀ d i, 0 ≤ S.pLth d i) ∧
      (∀ i, 0 ≤ S.remTime i) ∧
      0 ≤ S.overtimeSth ∧
      (∀ d, 0 ≤ S.overtimeLth d) ∧
      (∀ t i, S.pSth t i ≤ boolToReal (S.aSth t i) * P.sthCapFactor t i * P.ratedCap) ∧
      (∀ d i, S.pLth d i ≤ 24 * boolToReal (S.aLth d i) * P.lthCapFactor d i * P.ratedCap) ∧
      (∀ d i, S.pLth d i ≤ P.lthCapFactor d i *
        (24 - (P.lthDuration d i : ℝ) * boolToReal (S.mLth d i)) * P.ratedCap) ∧
      (∀ t, (∑ i : ι, S.pSth t i) ≤ postCurtailedSth P t) ∧
      (∀ d, (∑ i : ι, S.pLth d i) ≤ postCurtailedLth P d) ∧
      (∀ i, (∑ t : Fin 24, boolToReal (S.mSth t i)) + (∑ d : Fin N_D, boolToReal (S.mLth d i)) =
        maintReq P.rulThresh (P.rul i)) ∧
      (∀ t i, min (24 - (t.val + 1 : ℝ)) (P.sthDuration t i : ℝ) * boolToReal (S.mSth t i) ≤
        ∑ t' ∈ Finset.univ.filter (fun t' : Fin 24 ↦
          t.val ≤ t'.val ∧ t'.val + 1 ≤ min 24 (t.val + 1 + P.sthDuration t i)),
          boolToReal (S.uSth t' i)) ∧
      (∀ i, (∑ t : Fin 24,
        boolToReal (S.mSth t i) * max ((P.sthDuration t i : ℝ) - 24 + (t.val + 1 : ℝ)) 0) ≤
        S.remTime i) ∧
      (∀ i, S.remTime i ≤ P.bigM1 * boolToReal (S.unfinished i)) ∧
      ((∑ t : Fin 24, ∑ i : ι, boolToReal (S.mSth t i)) ≤ P.bigM2 * boolToReal S.vesselSth) ∧
      (∀ d, (∑ i : ι, boolToReal (S.mLth d i)) ≤ P.bigM2 * boolToReal (S.vesselLth d)) ∧
      (∀ t, (∑ i : ι, boolToReal (S.xSth t i)) ≤ P.maxCrews) ∧
      ((∑ t : Fin 24, ∑ i : ι, boolToReal (S.xSth t i)) ≤
        P.maxCrews * P.workHours + S.overtimeSth) ∧
      (S.overtimeSth ≤ P.maxCrews * P.overtimeCap) ∧
      ((∑ i : ι, ((P.lthDuration 0 i : ℝ) * boolToReal (S.mLth 0 i) +
        (2 * P.travelTime * boolToReal (S.unfinished i) + S.remTime i))) ≤
        P.maxCrews * P.workHours + S.overtimeLth 0) ∧
      (∀ d : Fin N_D, 1 ≤ d.val →
        (∑ i : ι, (P.lthDuration d i : ℝ) * boolToReal (S.mLth d i)) ≤
          P.maxCrews * P.workHours + S.overtimeLth d) ∧
      (∀ d : Fin N_D, S.overtimeLth d ≤ P.maxCrews * P.overtimeCap) ∧
      (∀ t : Fin 24, t.val + 1 < 24 → ∀ i : ι,
        boolToReal (S.aSth t i) ≤ sthStatus (P.rul i) * (1 - boolToReal (P.ongoing i)) +
          ∑ t' : Fin 24, ((24 - (t'.val + 1 : ℝ)) / (24 - (t.val + 1 : ℝ))) *
            boolToReal (S.mSth t' i)) ∧
      (∀ d : Fin N_D, d.val + 1 < N_D → ∀ i : ι,
        boolToReal (S.aLth d i) ≤ boolToReal (P.lthStatus d i) * (1 - boolToReal (P.ongoing i)) +
          ∑ d' : Fin N_D, (((N_D : ℝ) - (d'.val + 1 : ℝ)) / ((N_D : ℝ) - (d.val + 1 : ℝ))) *
            boolToReal (S.mLth d' i)) ∧
      (∀ t i, boolToReal (S.aSth t i) ≤ 1 - boolToReal (S.uSth t i)) ∧
      (∀ t i, boolToReal (S.uSth t i) ≤ boolToReal (S.xSth t i)) ∧
      (∀ i, (2 * P.travelTime + 1) *
        ((∑ t : Fin 24, boolToReal (S.mSth t i)) + boolToReal (P.ongoing i)) ≤
        ∑ t : Fin 24, boolToReal (S.xSth t i)) := by rfl

/-! ### Farm-Grid Generation Bounds, Curtailment Absorption, and Big-$M$ Optimality -/

/-- Any feasible GIMS schedule satisfies the joint STH generation bound governed by the minimum of
grid-imposed post-curtailed power and farm-informed available turbine capacity. -/
theorem sth_effective_generation_bound [Fintype ι] [NeZero N_D] {P : GimsProblem ι N_D}
    {S : GimsSchedule ι N_D} (hFeas : GimsFeasible P S) (t : Fin 24) :
    (∑ i : ι, S.pSth t i) ≤
      min (postCurtailedSth P t)
        (P.ratedCap * ∑ i : ι, boolToReal (S.aSth t i) * P.sthCapFactor t i) := by
  rcases hFeas with ⟨_, _, _, _, _, hYawSth, _, _, hPowSth, _⟩
  refine le_min (hPowSth t) ((Finset.sum_le_sum (fun i _ ↦ hYawSth t i)).trans_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Any feasible GIMS schedule satisfies the joint LTH daily energy bound governed by the minimum
of grid-imposed post-curtailed daily energy and farm-informed available daily capacity. -/
theorem lth_effective_generation_bound [Fintype ι] [NeZero N_D] {P : GimsProblem ι N_D}
    {S : GimsSchedule ι N_D} (hFeas : GimsFeasible P S) (d : Fin N_D) :
    (∑ i : ι, S.pLth d i) ≤
      min (postCurtailedLth P d)
        (24 * P.ratedCap * ∑ i : ι, boolToReal (S.aLth d i) * P.lthCapFactor d i) := by
  rcases hFeas with ⟨_, _, _, _, _, _, hYawLth, _, _, hPowLth, _⟩
  refine le_min (hPowLth d) ((Finset.sum_le_sum (fun i _ ↦ hYawLth d i)).trans_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private lemma avail_add_outage_eq_nomPowerSth [Fintype ι] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) (t : Fin 24) :
    P.ratedCap * (∑ i : ι, boolToReal (S.aSth t i) * P.sthCapFactor t i) +
      P.ratedCap * (∑ i : ι, (1 - boolToReal (S.aSth t i)) * P.sthCapFactor t i) =
      nomPowerSth P t := by
  rw [nomPowerSth_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (P.ratedCap * ·) (Finset.sum_congr rfl (fun _ _ ↦ by ring))

/-- When unavailable turbine capacity at STH hour $t$ does not exceed the curtailed nominal power
$C_t P^{\mathrm{nom}}_t$, existing curtailment fully absorbs the outage so the effective upper
bound equals $P_t$. -/
theorem curtailment_absorbs_outage_sth [Fintype ι] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) (t : Fin 24)
    (hAbsorb : P.ratedCap * ∑ i : ι, (1 - boolToReal (S.aSth t i)) * P.sthCapFactor t i ≤
      P.sthCurtail t * nomPowerSth P t) :
    min (postCurtailedSth P t)
      (P.ratedCap * ∑ i : ι, boolToReal (S.aSth t i) * P.sthCapFactor t i) =
      postCurtailedSth P t := by
  have hSum := avail_add_outage_eq_nomPowerSth P S t
  rw [postCurtailedSth_def]
  exact min_eq_left (by linarith)

/-- Exact positive-part formula for the STH effective generation cap reduction relative to
post-curtailed power $P_t$: only outage capacity exceeding $C_t P^{\mathrm{nom}}_t$ reduces the
effective generation ceiling. -/
theorem sth_outage_cap_loss_eq_posPart [Fintype ι] (P : GimsProblem ι N_D)
    (S : GimsSchedule ι N_D) (t : Fin 24) :
    postCurtailedSth P t -
      min (postCurtailedSth P t)
        (P.ratedCap * ∑ i : ι, boolToReal (S.aSth t i) * P.sthCapFactor t i) =
      max (P.ratedCap * ∑ i : ι, (1 - boolToReal (S.aSth t i)) * P.sthCapFactor t i -
        P.sthCurtail t * nomPowerSth P t) 0 := by
  have hSum := avail_add_outage_eq_nomPowerSth P S t
  rw [postCurtailedSth_def]
  rcases le_total ((1 - P.sthCurtail t) * nomPowerSth P t)
      (P.ratedCap * ∑ i : ι, boolToReal (S.aSth t i) * P.sthCapFactor t i) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]; linarith

/-- When turbine `i` has zero remaining maintenance time $r_i = 0$, nonnegative travel time, and
nonnegative marginal extension penalty, setting $\pi_i = 0$ preserves feasibility and weakly
increases total profit. -/
theorem unfinished_zero_optimal_of_remTime_zero [Fintype ι] [DecidableEq ι] [NeZero N_D]
    {P : GimsProblem ι N_D} {S : GimsSchedule ι N_D} (hFeas : GimsFeasible P S) (i : ι)
    (hRem : S.remTime i = 0) (hTravel : 0 ≤ P.travelTime)
    (hPen : 0 ≤ P.cVessel + 2 * P.travelTime * P.lthPrice 0 * boolToReal (S.aLth 0 i) *
      P.lthCapFactor 0 i * P.ratedCap) :
    GimsFeasible P { S with unfinished := Function.update S.unfinished i false } ∧
      totalProfit P S ≤
        totalProfit P { S with unfinished := Function.update S.unfinished i false } := by
  let S' : GimsSchedule ι N_D := { S with unfinished := Function.update S.unfinished i false }
  have hUnfLe : ∀ j : ι, boolToReal (S'.unfinished j) ≤ boolToReal (S.unfinished j) := by
    intro j; by_cases hj : j = i
    · subst hj; simp [S']
    · simp [S', hj]
  constructor
  · rcases hFeas with
      ⟨hpS, hpL, hr, hoS, hoL, hyS, hyL, hmL, hPS, hPL, hreq, hDown, hInc2, hInc1,
       hV1, hV2, hC2, hWH, hO1, hWH2, hWH3, hO2, hAv1, hAv2, hMt, hCr, hTr⟩
    refine ⟨hpS, hpL, hr, hoS, hoL, hyS, hyL, hmL, hPS, hPL, hreq, hDown, hInc2, ?_,
      hV1, hV2, hC2, hWH, hO1, ?_, hWH3, hO2, hAv1, hAv2, hMt, hCr, hTr⟩
    · intro j; by_cases hj : j = i
      · subst hj; simp [hRem]
      · simpa [S', hj] using hInc1 j
    · refine (Finset.sum_le_sum (fun j _ ↦ ?_)).trans hWH2
      have hMul : 2 * P.travelTime * boolToReal (S'.unfinished j) ≤
          2 * P.travelTime * boolToReal (S.unfinished j) :=
        mul_le_mul_of_nonneg_left (hUnfLe j) (by linarith)
      simpa [S'] using hMul
  · rw [totalProfit_def, totalProfit_def]
    have hLthEq : (∑ d : Fin N_D, lthProfit P S' d) = ∑ d : Fin N_D, lthProfit P S d := rfl
    rw [hLthEq]
    suffices hSth : sthProfit P S ≤ sthProfit P S' by linarith
    rw [sthProfit_def, sthProfit_def]
    suffices hSum :
        (∑ j : ι, ((∑ t : Fin 24,
            (P.sthPrice t * S.pSth t j - P.cCrew * boolToReal (S.xSth t j) -
              (1 - boolToReal (P.ongoing j)) *
                (sthStatus (P.rul j) * P.cPM + (1 - sthStatus (P.rul j)) * P.cCM) *
                boolToReal (S.mSth t j))) -
          (P.cVessel * boolToReal (S.unfinished j) + P.lthPrice 0 * extLostProd P S j))) ≤
        ∑ j : ι, ((∑ t : Fin 24,
            (P.sthPrice t * S.pSth t j - P.cCrew * boolToReal (S.xSth t j) -
              (1 - boolToReal (P.ongoing j)) *
                (sthStatus (P.rul j) * P.cPM + (1 - sthStatus (P.rul j)) * P.cCM) *
                boolToReal (S.mSth t j))) -
          (P.cVessel * boolToReal (S'.unfinished j) + P.lthPrice 0 * extLostProd P S' j)) by
      change _ - P.cOvertime * S.overtimeSth - P.cVessel * boolToReal S.vesselSth ≤
        _ - P.cOvertime * S.overtimeSth - P.cVessel * boolToReal S.vesselSth
      linarith
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    by_cases hj : j = i
    · subst hj
      have hDiff :
          (P.cVessel * boolToReal (S.unfinished j) + P.lthPrice 0 * extLostProd P S j) -
            (P.cVessel * boolToReal (S'.unfinished j) + P.lthPrice 0 * extLostProd P S' j) =
          (P.cVessel + 2 * P.travelTime * P.lthPrice 0 * boolToReal (S.aLth 0 j) *
            P.lthCapFactor 0 j * P.ratedCap) * boolToReal (S.unfinished j) := by
        simp only [S', extLostProd_def, Function.update_self, boolToReal_false]; ring
      have hNonneg : 0 ≤ (P.cVessel + 2 * P.travelTime * P.lthPrice 0 *
          boolToReal (S.aLth 0 j) * P.lthCapFactor 0 j * P.ratedCap) *
          boolToReal (S.unfinished j) := mul_nonneg hPen (boolToReal_nonneg _)
      linarith
    · simp [S', extLostProd_def, hj]

/-- When no maintenance starts during the STH and vessel rental cost is nonnegative, setting
$v = 0$ preserves feasibility and weakly increases total profit. -/
theorem vesselSth_zero_optimal_of_no_sth_maint [Fintype ι] [NeZero N_D]
    {P : GimsProblem ι N_D} {S : GimsSchedule ι N_D} (hFeas : GimsFeasible P S)
    (hNoMaint : ∀ t i, S.mSth t i = false) (hcVessel : 0 ≤ P.cVessel) :
    GimsFeasible P { S with vesselSth := false } ∧
      totalProfit P S ≤ totalProfit P { S with vesselSth := false } := by
  constructor
  · rcases hFeas with
      ⟨hpS, hpL, hr, hoS, hoL, hyS, hyL, hmL, hPS, hPL, hreq, hDown, hInc2, hInc1,
       _, hV2, hC2, hWH, hO1, hWH2, hWH3, hO2, hAv1, hAv2, hMt, hCr, hTr⟩
    exact ⟨hpS, hpL, hr, hoS, hoL, hyS, hyL, hmL, hPS, hPL, hreq, hDown, hInc2, hInc1,
      by simp [hNoMaint], hV2, hC2, hWH, hO1, hWH2, hWH3, hO2, hAv1, hAv2, hMt, hCr, hTr⟩
  · rw [totalProfit_def, totalProfit_def]
    have hLthEq : (∑ d : Fin N_D, lthProfit P { S with vesselSth := false } d) =
        ∑ d : Fin N_D, lthProfit P S d := rfl
    rw [hLthEq, sthProfit_def, sthProfit_def]
    have hNonneg : 0 ≤ P.cVessel * boolToReal S.vesselSth :=
      mul_nonneg hcVessel (boolToReal_nonneg _)
    simp only [extLostProd_def, boolToReal_false, mul_zero, sub_zero]
    linarith

/-- When no maintenance starts on LTH day `d` and vessel rental cost is nonnegative, setting
$v_d = 0$ preserves feasibility and weakly increases total profit. -/
theorem vesselLth_zero_optimal_of_no_lth_maint [Fintype ι] [NeZero N_D]
    {P : GimsProblem ι N_D} {S : GimsSchedule ι N_D} (hFeas : GimsFeasible P S) (d : Fin N_D)
    (hNoMaint : ∀ i, S.mLth d i = false) (hcVessel : 0 ≤ P.cVessel) :
    GimsFeasible P { S with vesselLth := Function.update S.vesselLth d false } ∧
      totalProfit P S ≤
        totalProfit P { S with vesselLth := Function.update S.vesselLth d false } := by
  let S' : GimsSchedule ι N_D := { S with vesselLth := Function.update S.vesselLth d false }
  constructor
  · rcases hFeas with
      ⟨hpS, hpL, hr, hoS, hoL, hyS, hyL, hmL, hPS, hPL, hreq, hDown, hInc2, hInc1,
       hV1, hV2, hC2, hWH, hO1, hWH2, hWH3, hO2, hAv1, hAv2, hMt, hCr, hTr⟩
    refine ⟨hpS, hpL, hr, hoS, hoL, hyS, hyL, hmL, hPS, hPL, hreq, hDown, hInc2, hInc1,
      hV1, ?_, hC2, hWH, hO1, hWH2, hWH3, hO2, hAv1, hAv2, hMt, hCr, hTr⟩
    intro d'; by_cases hd : d' = d
    · subst hd; simp [hNoMaint]
    · simpa [S', hd] using hV2 d'
  · rw [totalProfit_def, totalProfit_def]
    have hSthEq : sthProfit P S' = sthProfit P S := rfl
    rw [hSthEq]
    suffices hLth : (∑ d' : Fin N_D, lthProfit P S d') ≤
        ∑ d' : Fin N_D, lthProfit P S' d' by linarith
    refine Finset.sum_le_sum (fun d' _ ↦ ?_)
    by_cases hd : d' = d
    · subst hd
      rw [lthProfit_def, lthProfit_def]
      have hNonneg : 0 ≤ P.cVessel * boolToReal (S.vesselLth d') :=
        mul_nonneg hcVessel (boolToReal_nonneg _)
      simp only [S', Function.update_self, boolToReal_false, mul_zero, sub_zero]
      linarith
    · simp [lthProfit_def, S', hd]

/-! ### Iterative Rolling-Horizon Solution Procedure -/

/-- Hourly short-term horizon index window $\{24\ell + 1, \dots, 24(\ell + 1)\}$ at 0-based
rolling-horizon iteration `ℓ` (corresponding to iteration $\ell + 1$). -/
def sthWindow (ℓ : ℕ) : Finset ℕ :=
  Finset.Icc (24 * ℓ + 1) (24 * (ℓ + 1))

/-- Definitional unfolding of `sthWindow`. -/
lemma sthWindow_def (ℓ : ℕ) : sthWindow ℓ = Finset.Icc (24 * ℓ + 1) (24 * (ℓ + 1)) := by rfl

/-- Daily long-term horizon index window $\{\ell + 2, \dots, \ell + 1 + N_{\mathcal{D}}\}$ at
0-based rolling-horizon iteration `ℓ`. -/
def lthWindow (N_D ℓ : ℕ) : Finset ℕ :=
  Finset.Icc (ℓ + 2) (ℓ + 1 + N_D)

/-- Definitional unfolding of `lthWindow`. -/
lemma lthWindow_def (N_D ℓ : ℕ) : lthWindow N_D ℓ = Finset.Icc (ℓ + 2) (ℓ + 1 + N_D) := by rfl

/-- Every short-term rolling window consists of exactly $24$ hourly periods. -/
@[simp]
theorem sthWindow_card (ℓ : ℕ) : (sthWindow ℓ).card = 24 := by
  rw [sthWindow_def, Nat.card_Icc]; omega

/-- Every long-term rolling window consists of exactly $N_{\mathcal{D}}$ daily periods. -/
@[simp]
theorem lthWindow_card (N_D ℓ : ℕ) : (lthWindow N_D ℓ).card = N_D := by
  rw [lthWindow_def, Nat.card_Icc]; omega

/-- Distinct rolling-horizon iterations act on pairwise disjoint 24-hour execution windows. -/
theorem sthWindow_pairwise_disjoint {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≠ ℓ₂) :
    Disjoint (sthWindow ℓ₁) (sthWindow ℓ₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [sthWindow_def, Finset.mem_Icc] at hx₁ hx₂
  omega

/-- The union of the first `k` executed 24-hour STH windows partitions $\{1, \dots, 24k\}$. -/
theorem biUnion_sthWindow (k : ℕ) :
    (Finset.range k).biUnion sthWindow = Finset.Icc 1 (24 * k) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, sthWindow_def, Finset.mem_Icc]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨(x - 1) / 24, by omega, by omega, by omega⟩⟩

/-- Mutable turbine health state carried between consecutive days of the rolling-horizon GIMS
procedure: remaining useful life $\lambda_i$, expected repair time $\tau_i$, and ongoing
maintenance indicator $\rho_i$. -/
@[ext]
structure TurbineHealth (ι : Type*) where
  /-- Current remaining useful life $\lambda_i$ of turbine $i$. -/
  rul : ι → ℝ
  /-- Current baseline repair time $\tau_i$ of turbine $i$. -/
  repairTime : ι → ℝ
  /-- Indicator $\rho_i$ that maintenance on turbine $i$ carries over as unfinished. -/
  ongoing : ι → Bool

/-- Equivalence between positive total STH maintenance indicator sum and existence of a scheduled
STH start hour. -/
lemma sum_boolToReal_mSth_pos_iff (mSth : Fin 24 → ι → Bool) (i : ι) :
    (0 < ∑ t : Fin 24, boolToReal (mSth t i)) ↔ ∃ t : Fin 24, mSth t i = true := by
  constructor
  · intro hPos
    by_contra hNone
    push Not at hNone
    have hZero : (∑ t : Fin 24, boolToReal (mSth t i)) = 0 :=
      Finset.sum_eq_zero (fun t _ ↦ by simp [Bool.eq_false_iff.mpr (hNone t)])
    linarith
  · rintro ⟨t₀, ht₀⟩
    have hLe := Finset.single_le_sum (fun t _ ↦ boolToReal_nonneg (mSth t i)) (Finset.mem_univ t₀)
    simp only [ht₀, boolToReal_true] at hLe
    linarith

/-- Post-execution turbine health transition after implementing day-ahead STH decisions: turbines
with completed STH maintenance ($\pi_i = 0$) reset $\rho_i = 0$ and receive fresh RUL, turbines
with unfinished STH maintenance ($\pi_i = 1$) set $\rho_i = 1$ and update repair time to
$2T + r_i$, and unscheduled turbines keep their prior state. -/
def gimsTurbineUpdate (H : TurbineHealth ι) (T : ℝ) (mSth : Fin 24 → ι → Bool)
    (unfinished : ι → Bool) (remTime resetRul : ι → ℝ) : TurbineHealth ι where
  rul i := if ∃ t : Fin 24, mSth t i = true then
      if !unfinished i then resetRul i else H.rul i else H.rul i
  repairTime i := if ∃ t : Fin 24, mSth t i = true then
      if !unfinished i then H.repairTime i else 2 * T + remTime i else H.repairTime i
  ongoing i := if ∃ t : Fin 24, mSth t i = true then
      if !unfinished i then false else true else H.ongoing i

/-- Definitional unfolding of `gimsTurbineUpdate`. -/
lemma gimsTurbineUpdate_def (H : TurbineHealth ι) (T : ℝ) (mSth : Fin 24 → ι → Bool)
    (unfinished : ι → Bool) (remTime resetRul : ι → ℝ) :
    gimsTurbineUpdate H T mSth unfinished remTime resetRul =
      { rul := fun i ↦ if ∃ t : Fin 24, mSth t i = true then
          if !unfinished i then resetRul i else H.rul i else H.rul i
        repairTime := fun i ↦ if ∃ t : Fin 24, mSth t i = true then
          if !unfinished i then H.repairTime i else 2 * T + remTime i else H.repairTime i
        ongoing := fun i ↦ if ∃ t : Fin 24, mSth t i = true then
          if !unfinished i then false else true else H.ongoing i } := by rfl

/-- When STH maintenance is scheduled on turbine `i` and finishes within the STH, the update
clears `ongoing`, resets `rul` to `resetRul i`, and preserves `repairTime`. -/
theorem gimsTurbineUpdate_finished_reset (H : TurbineHealth ι) (T : ℝ)
    (mSth : Fin 24 → ι → Bool) (unfinished : ι → Bool) (remTime resetRul : ι → ℝ) (i : ι)
    (hMaint : ∃ t : Fin 24, mSth t i = true) (hFin : unfinished i = false) :
    (gimsTurbineUpdate H T mSth unfinished remTime resetRul).ongoing i = false ∧
      (gimsTurbineUpdate H T mSth unfinished remTime resetRul).rul i = resetRul i ∧
      (gimsTurbineUpdate H T mSth unfinished remTime resetRul).repairTime i = H.repairTime i := by
  simp [gimsTurbineUpdate, hMaint, hFin]

/-- When STH maintenance is scheduled on turbine `i` and extends beyond the STH, the update sets
`ongoing` to `true`, updates `repairTime` to $2T + r_i$, and preserves `rul`. -/
theorem gimsTurbineUpdate_extended (H : TurbineHealth ι) (T : ℝ)
    (mSth : Fin 24 → ι → Bool) (unfinished : ι → Bool) (remTime resetRul : ι → ℝ) (i : ι)
    (hMaint : ∃ t : Fin 24, mSth t i = true) (hUnf : unfinished i = true) :
    (gimsTurbineUpdate H T mSth unfinished remTime resetRul).ongoing i = true ∧
      (gimsTurbineUpdate H T mSth unfinished remTime resetRul).repairTime i =
        2 * T + remTime i ∧
      (gimsTurbineUpdate H T mSth unfinished remTime resetRul).rul i = H.rul i := by
  simp [gimsTurbineUpdate, hMaint, hUnf]

/-- When no STH maintenance is scheduled on turbine `i`, `gimsTurbineUpdate` leaves all three
health components unchanged. -/
theorem gimsTurbineUpdate_idle (H : TurbineHealth ι) (T : ℝ)
    (mSth : Fin 24 → ι → Bool) (unfinished : ι → Bool) (remTime resetRul : ι → ℝ) (i : ι)
    (hIdle : ∀ t : Fin 24, mSth t i = false) :
    (gimsTurbineUpdate H T mSth unfinished remTime resetRul).rul i = H.rul i ∧
      (gimsTurbineUpdate H T mSth unfinished remTime resetRul).repairTime i = H.repairTime i ∧
      (gimsTurbineUpdate H T mSth unfinished remTime resetRul).ongoing i = H.ongoing i := by
  have hNo : ¬∃ t : Fin 24, mSth t i = true := fun ⟨t, ht⟩ ↦
    Bool.false_ne_true (hIdle t ▸ ht)
  simp [gimsTurbineUpdate, hNo]

private def gimsRollingAux (N_D : ℕ) (T : ℝ)
    (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D) (resetRul : ℕ → ι → ℝ) :
    ℕ → ℕ → TurbineHealth ι → List (Fin 24 → ι → Bool)
  | _, 0, _ => []
  | ℓ, k + 1, H =>
    let S := solve ℓ H
    S.mSth :: gimsRollingAux N_D T solve resetRul (ℓ + 1) k
      (gimsTurbineUpdate H T S.mSth S.unfinished S.remTime (resetRul ℓ))

private lemma gimsRollingAux_length (N_D : ℕ) (T : ℝ)
    (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D) (resetRul : ℕ → ι → ℝ) :
    ∀ ℓ steps H, (gimsRollingAux N_D T solve resetRul ℓ steps H).length = steps
  | _, 0, _ => rfl
  | ℓ, k + 1, H => by simp [gimsRollingAux, gimsRollingAux_length N_D T solve resetRul (ℓ + 1) k]

private lemma gimsRollingAux_shift (N_D : ℕ) (T : ℝ)
    (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D) (resetRul : ℕ → ι → ℝ) :
    ∀ ℓ steps H, gimsRollingAux N_D T solve resetRul (ℓ + 1) steps H =
      gimsRollingAux N_D T (fun m ↦ solve (m + 1)) (fun m ↦ resetRul (m + 1)) ℓ steps H
  | _, 0, _ => rfl
  | ℓ, k + 1, H => by
    simp only [gimsRollingAux, gimsRollingAux_shift N_D T solve resetRul (ℓ + 1) k]

/-- Rolling-horizon execution of GIMS over `L - N_D` daily iterations, solving the two-stage
problem at each step, updating turbine health states, and concatenating the executed day-ahead
STH schedules $S^* = (S^1_{\mathrm{STH}}, \dots, S^{L - N_{\mathcal{D}}}_{\mathrm{STH}})$. -/
def gimsRollingRun (N_D L : ℕ) (T : ℝ) (initHealth : TurbineHealth ι)
    (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D) (resetRul : ℕ → ι → ℝ) :
    List (Fin 24 → ι → Bool) :=
  gimsRollingAux N_D T solve resetRul 0 (L - N_D) initHealth

/-- When $L \le N_{\mathcal{D}}$, no rolling-horizon execution days remain and `gimsRollingRun`
returns the empty list. -/
theorem gimsRollingRun_eq_nil_of_le {N_D L : ℕ} (hL : L ≤ N_D) (T : ℝ)
    (initHealth : TurbineHealth ι) (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D)
    (resetRul : ℕ → ι → ℝ) :
    gimsRollingRun N_D L T initHealth solve resetRul = [] := by
  simp [gimsRollingRun, Nat.sub_eq_zero_of_le hL, gimsRollingAux]

/-- Step-unfolding recurrence for `gimsRollingRun` over $k + 1$ execution days: executes the first
day's STH schedule, transitions `initHealth` via `gimsTurbineUpdate`, and advances the solver and
reset forecasts by one day. -/
theorem gimsRollingRun_add_succ (N_D k : ℕ) (T : ℝ) (initHealth : TurbineHealth ι)
    (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D) (resetRul : ℕ → ι → ℝ) :
    gimsRollingRun N_D (N_D + (k + 1)) T initHealth solve resetRul =
      (solve 0 initHealth).mSth ::
        gimsRollingRun N_D (N_D + k) T
          (gimsTurbineUpdate initHealth T (solve 0 initHealth).mSth
            (solve 0 initHealth).unfinished (solve 0 initHealth).remTime (resetRul 0))
          (fun ℓ ↦ solve (ℓ + 1)) (fun ℓ ↦ resetRul (ℓ + 1)) := by
  simp only [gimsRollingRun, Nat.add_sub_cancel_left, gimsRollingAux]
  rw [gimsRollingAux_shift]

/-- The concatenated STH maintenance plan returned by `gimsRollingRun` contains exactly `L - N_D`
daily 24-hour schedules. -/
@[simp]
theorem gimsRollingRun_length (N_D L : ℕ) (T : ℝ) (initHealth : TurbineHealth ι)
    (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D) (resetRul : ℕ → ι → ℝ) :
    (gimsRollingRun N_D L T initHealth solve resetRul).length = L - N_D := by
  exact gimsRollingAux_length N_D T solve resetRul 0 (L - N_D) initHealth

/-- When $N_{\mathcal{D}} \le L$, the number of executed STH schedules plus the look-ahead LTH
length recovers the full planning horizon $L$. -/
theorem gimsRollingRun_length_add {N_D L : ℕ} (hL : N_D ≤ L) (T : ℝ)
    (initHealth : TurbineHealth ι) (solve : ℕ → TurbineHealth ι → GimsSchedule ι N_D)
    (resetRul : ℕ → ι → ℝ) :
    (gimsRollingRun N_D L T initHealth solve resetRul).length + N_D = L := by
  rw [gimsRollingRun_length]; omega

/-! ### Concrete Non-Degenerate Feasibility Benchmarks -/

/-- Concrete two-turbine, two-day LTH wind farm problem in which turbine `0` has remaining useful
life $10 \le 30$ (requiring maintenance) and turbine `1` has remaining useful life $50 > 30$
(requiring no maintenance), under $50\%$ STH curtailment that absorbs a single-turbine outage. -/
noncomputable def benchmarkGimsProblem : GimsProblem (Fin 2) 2 where
  cLambda := 100
  cPM := 1000
  cCM := 5000
  cCrew := 50
  cOvertime := 80
  cVessel := 500
  ratedCap := 10
  travelTime := 1
  rulThresh := 30
  maxCrews := 2
  workHours := 8
  overtimeCap := 4
  bigM1 := 24
  bigM2 := 24
  rul i := if i = 0 then 10 else 50
  ongoing _ := false
  lthStatus _ _ := true
  sthPrice _ := 40
  lthPrice _ := 40
  sthCurtail _ := 1 / 2
  lthCurtail _ := 1 / 5
  sthCapFactor _ _ := 1 / 2
  lthCapFactor _ _ := 1 / 2
  sthDuration _ _ := 2
  lthDuration _ _ := 2

/-- RUL parameters of `benchmarkGimsProblem`: turbine `0` is below threshold ($10 \le 30$) while
turbine `1` is strictly above threshold ($50 > 30$). -/
lemma benchmarkGimsProblem_rul_spec :
    benchmarkGimsProblem.rul 0 = 10 ∧
      benchmarkGimsProblem.rul 1 = 50 ∧
      benchmarkGimsProblem.rulThresh = 30 := by
  norm_num [benchmarkGimsProblem]

/-- Concrete feasible GIMS schedule for `benchmarkGimsProblem` scheduling preventive maintenance
on turbine `0` at STH hour `0` while turbine `1` delivers the full post-curtailed $5\text{ MW}$
farm limit. -/
def benchmarkGimsSchedule : GimsSchedule (Fin 2) 2 where
  pSth _ i := if i = 1 then 5 else 0
  pLth _ _ := 96
  mSth t i := decide (t = 0 ∧ i = 0)
  mLth _ _ := false
  aSth t i := decide (2 < t.val ∨ i = 1)
  aLth _ _ := true
  uSth t i := decide (t.val ≤ 2 ∧ i = 0)
  xSth t i := decide (t.val ≤ 2 ∧ i = 0)
  unfinished _ := false
  remTime _ := 0
  overtimeSth := 0
  overtimeLth _ := 0
  vesselSth := true
  vesselLth _ := false

/-- Existence of a feasible GIMS schedule on the non-degenerate two-turbine wind farm benchmark
`benchmarkGimsProblem`. -/
theorem exists_feasible_gimsSchedule :
    ∃ S : GimsSchedule (Fin 2) 2, GimsFeasible benchmarkGimsProblem S := by
  refine ⟨benchmarkGimsSchedule, ?_⟩
  have hSumM0 : (∑ t : Fin 24, boolToReal (benchmarkGimsSchedule.mSth t 0)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [benchmarkGimsSchedule]
    · intro t _ ht; simp [benchmarkGimsSchedule, ht]
    · simp
  have hSumM1 : (∑ t : Fin 24, boolToReal (benchmarkGimsSchedule.mSth t 1)) = 0 :=
    Finset.sum_eq_zero (fun _ _ ↦ by simp [benchmarkGimsSchedule])
  have hSumX0 : (∑ t : Fin 24, boolToReal (benchmarkGimsSchedule.xSth t 0)) = 3 := by
    have hSplit :
        (Finset.univ : Finset (Fin 24)).filter (fun t : Fin 24 ↦ t.val ≤ 2) = {0, 1, 2} := by
      ext t; fin_cases t <;> simp
    calc
      (∑ t : Fin 24, boolToReal (benchmarkGimsSchedule.xSth t 0)) =
          ∑ t ∈ (Finset.univ : Finset (Fin 24)).filter (fun t : Fin 24 ↦ t.val ≤ 2), (1 : ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun t _ ↦ by
          by_cases ht : t.val ≤ 2 <;> simp [benchmarkGimsSchedule, ht])
      _ = 3 := by rw [hSplit]; norm_num
  have hSumX1 : (∑ t : Fin 24, boolToReal (benchmarkGimsSchedule.xSth t 1)) = 0 :=
    Finset.sum_eq_zero (fun _ _ ↦ by simp [benchmarkGimsSchedule])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t i; fin_cases i <;> simp [benchmarkGimsSchedule]
  · intro d i; simp [benchmarkGimsSchedule]
  · intro i; simp [benchmarkGimsSchedule]
  · simp [benchmarkGimsSchedule]
  · intro d; simp [benchmarkGimsSchedule]
  · intro t i; fin_cases i <;> norm_num [benchmarkGimsSchedule, benchmarkGimsProblem]
  · intro d i; norm_num [benchmarkGimsSchedule, benchmarkGimsProblem]
  · intro d i; norm_num [benchmarkGimsSchedule, benchmarkGimsProblem]
  · intro t
    norm_num [Fin.sum_univ_two, postCurtailedSth, nomPowerSth, benchmarkGimsSchedule,
      benchmarkGimsProblem]
  · intro d
    norm_num [Fin.sum_univ_two, postCurtailedLth, nomPowerLth, benchmarkGimsSchedule,
      benchmarkGimsProblem]
  · intro i
    by_cases hi : i = 0
    · subst hi; rw [hSumM0]
      norm_num [Fin.sum_univ_two, maintReq, benchmarkGimsSchedule, benchmarkGimsProblem]
    · have hi1 : i = 1 := by omega
      subst hi1; rw [hSumM1]
      norm_num [Fin.sum_univ_two, maintReq, benchmarkGimsSchedule, benchmarkGimsProblem]
  · intro t i
    by_cases hti : t = 0 ∧ i = 0
    · rcases hti with ⟨rfl, rfl⟩
      have hFilt :
          (Finset.univ : Finset (Fin 24)).filter
            (fun t' : Fin 24 ↦ (0 : Fin 24).val ≤ t'.val ∧
              t'.val + 1 ≤ min 24 ((0 : Fin 24).val + 1 +
                benchmarkGimsProblem.sthDuration 0 0)) = {0, 1, 2} := by
        ext t'; fin_cases t' <;> simp [benchmarkGimsProblem]
      rw [hFilt]; norm_num [benchmarkGimsProblem, benchmarkGimsSchedule]
    · have hm : benchmarkGimsSchedule.mSth t i = false := decide_eq_false hti
      rw [hm, boolToReal_false, mul_zero]
      exact Finset.sum_nonneg (fun _ _ ↦ boolToReal_nonneg _)
  · intro i
    have hZero :
        (∑ t : Fin 24, boolToReal (benchmarkGimsSchedule.mSth t i) *
          max ((benchmarkGimsProblem.sthDuration t i : ℝ) - 24 + (t.val + 1 : ℝ)) 0) = 0 := by
      refine Finset.sum_eq_zero (fun t _ ↦ ?_)
      by_cases hti : t = 0 ∧ i = 0
      · rcases hti with ⟨rfl, rfl⟩; norm_num [benchmarkGimsProblem, benchmarkGimsSchedule]
      · have hm : benchmarkGimsSchedule.mSth t i = false := decide_eq_false hti
        simp [hm]
    rw [hZero]; simp [benchmarkGimsSchedule]
  · intro i; simp [benchmarkGimsSchedule]
  · rw [Finset.sum_comm]
    simp only [Fin.sum_univ_two, hSumM0, hSumM1]
    norm_num [benchmarkGimsProblem, benchmarkGimsSchedule]
  · intro d; simp [benchmarkGimsSchedule]
  · intro t
    by_cases ht : t.val ≤ 2 <;>
      norm_num [Fin.sum_univ_two, benchmarkGimsProblem, benchmarkGimsSchedule, ht]
  · rw [Finset.sum_comm]
    simp only [Fin.sum_univ_two, hSumX0, hSumX1]
    norm_num [benchmarkGimsProblem, benchmarkGimsSchedule]
  · norm_num [benchmarkGimsProblem, benchmarkGimsSchedule]
  · norm_num [Fin.sum_univ_two, benchmarkGimsProblem, benchmarkGimsSchedule]
  · intro d _; norm_num [Fin.sum_univ_two, benchmarkGimsProblem, benchmarkGimsSchedule]
  · intro d; norm_num [benchmarkGimsProblem, benchmarkGimsSchedule]
  · intro t ht i
    have hStatus : sthStatus (benchmarkGimsProblem.rul i) = 1 := by
      fin_cases i <;> norm_num [sthStatus, benchmarkGimsProblem]
    have hNonneg : 0 ≤ ∑ t' : Fin 24,
        ((24 - (t'.val + 1 : ℝ)) / (24 - (t.val + 1 : ℝ))) *
          boolToReal (benchmarkGimsSchedule.mSth t' i) := by
      refine Finset.sum_nonneg (fun t' _ ↦ mul_nonneg ?_ (boolToReal_nonneg _))
      have ht1 : (t.val + 1 : ℝ) < 24 := by exact_mod_cast ht
      have ht2 : (t'.val + 1 : ℝ) ≤ 24 := by exact_mod_cast t'.isLt
      exact div_nonneg (by linarith) (by linarith)
    have ha : boolToReal (benchmarkGimsSchedule.aSth t i) ≤ 1 := boolToReal_le_one _
    rw [hStatus]; simp only [benchmarkGimsProblem, boolToReal_false, sub_zero, mul_one]; linarith
  · intro d _ i
    have hNonneg : 0 ≤ ∑ d' : Fin 2,
        (((2 : ℝ) - (d'.val + 1 : ℝ)) / ((2 : ℝ) - (d.val + 1 : ℝ))) *
          boolToReal (benchmarkGimsSchedule.mLth d' i) := by simp [benchmarkGimsSchedule]
    have ha : boolToReal (benchmarkGimsSchedule.aLth d i) ≤ 1 := boolToReal_le_one _
    simp only [benchmarkGimsProblem, boolToReal_true, boolToReal_false, sub_zero, mul_one]
    linarith
  · intro t i
    fin_cases i
    · by_cases ht : t.val ≤ 2
      · have hnot : ¬(2 < t.val) := by omega
        simp [benchmarkGimsSchedule, ht, hnot]
      · have hgt : 2 < t.val := by omega
        simp [benchmarkGimsSchedule, ht, hgt]
    · simp [benchmarkGimsSchedule]
  · intro t i; simp [benchmarkGimsSchedule]
  · intro i
    by_cases hi : i = 0
    · subst hi; rw [hSumM0, hSumX0]; norm_num [benchmarkGimsProblem]
    · have hi1 : i = 1 := by omega
      subst hi1; rw [hSumM1, hSumX1]; norm_num [benchmarkGimsProblem]

/-- Leaving required maintenance on turbine `0` (`rul 0 = 10 ≤ 30`) unscheduled across both STH
and LTH violates `GimsFeasible`. -/
theorem not_feasible_gimsSchedule_unscheduled :
    ¬GimsFeasible benchmarkGimsProblem { benchmarkGimsSchedule with mSth := fun _ _ ↦ false } := by
  intro hFeas
  rcases hFeas with ⟨_, _, _, _, _, _, _, _, _, _, hMaintReq, _⟩
  have h0 := hMaintReq 0
  norm_num [benchmarkGimsProblem, benchmarkGimsSchedule, maintReq] at h0

end Papers.arxiv_2610_28167
