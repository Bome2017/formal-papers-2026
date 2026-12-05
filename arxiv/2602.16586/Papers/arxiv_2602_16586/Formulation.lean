module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Logan, Ning Qi, Bolun Xu,
   "Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked
   Services", arXiv:2602.16586, https://arxiv.org/abs/2602.16586. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peak Shaving and Energy Arbitrage Optimization Formulations

This module formalizes the deterministic joint peak shaving and energy arbitrage linear program
and its two-stage decomposition from Section II of Emily Logan, Ning Qi, and Bolun Xu,
*Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked Services*
(`arXiv:2602.16586`, IEEE PES GM 2026).

## Main declarations

- `BatteryStorage`: physical parameters `(e₀, E̲, Ē, P̄, η)` of a behind-the-meter battery energy
  storage system.
- `TariffSchedule`: time-varying building demand `D`, real-time electricity price `λ`, battery
  degradation cost `c`, and peak demand charge `κ` over a finite horizon `Fin T`.
- `socTrajectory`: state-of-charge trajectory `eₖ` defined recursively by
  `e_{t+1} = e_t - d_t / η + η * q_t` from initial state `e₀`.
- `IsFeasibleSchedule`: joint peak, power, and energy feasibility predicate `S`.
- `combinedObj`, `IsCombinedOptimal`: combined peak shaving and arbitrage objective `F_comb`
  and optimality predicate.
- `psStage1Obj`, `IsPSStage1Optimal`: Stage 1 peak shaving objective `F_PS(·; δ)` with SoC
  tie-breaking penalty `δ` and optimality predicate.
- `arbStage2Obj`, `IsArbStage2Feasible`, `IsArbStage2Optimal`: Stage 2 arbitrage objective `F_arb`,
  restricted feasible set respecting `(p*, e*)`, and optimality predicate.
- `combinedObj_eq_demand_add_arb_add_ps`: algebraic decomposition of `F_comb` into fixed baseline
  demand cost, Stage 2 arbitrage cost, and peak demand charge `κ * p`.
- `feasibleScheduleMatrix`, `feasibleScheduleRhs`, `mem_feasibleSchedulePolyhedron_iff`: exact
  presentation of the feasible schedule set `S` as a `Matrix.halfspacePolyhedron` in
  `Unit ⊕ (Fin T ⊕ Fin T) → ℝ`.

## Source correspondence

From `PS.tex` (`arXiv:2602.16586`):

- `\label{PS_and_Arb_Formulation}` (`\label{det_obj}`, Eqs. (1a)–(1e), lines 126–141):
  `BatteryStorage`, `TariffSchedule`, `socTrajectory`, `IsFeasibleSchedule`, `combinedObj`,
  `IsCombinedOptimal`.
- `\label{PS_Only_Formulation}` (Eq. (2), lines 154–160): `psStage1Obj`, `IsPSStage1Optimal`.
- `\label{Arb_Formulation_Stage2}` (`\label{arb_obj_min}`, Eqs. (3a)–(3c), lines 166–179):
  `arbStage2Obj`,
  `IsArbStage2Feasible`, `IsArbStage2Optimal`.
- Proof of Proposition 1 (`PS.tex:210–212`): `combinedObj_eq_demand_add_arb_add_ps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16586

open Finset BigOperators

/-- Physical parameters of a behind-the-meter battery energy storage system: initial state of
charge `initialSoC` ($e_0$), lower and upper energy bounds `minSoC` ($\underline{E}$) and
`maxSoC` ($\overline{E}$), charge/discharge power bound `maxPower` ($\overline{P}$), and
charging/discharging efficiency `efficiency` ($\eta$). -/
@[ext]
structure BatteryStorage where
  /-- Initial state of charge $e_0$. -/
  initialSoC : ℝ
  /-- Minimum state-of-charge bound $\underline{E}$. -/
  minSoC : ℝ
  /-- Maximum energy capacity $\overline{E}$. -/
  maxSoC : ℝ
  /-- Maximum charge and discharge energy per timestep $\overline{P}$. -/
  maxPower : ℝ
  /-- Charging and discharging efficiency $\eta$. -/
  efficiency : ℝ

/-- Time-varying demand, electricity prices, battery degradation cost, and peak demand charge
over a horizon of `T` timesteps. -/
@[ext]
structure TariffSchedule (T : ℕ) where
  /-- Building electricity demand $D_t$ at each timestep $t \in \{0, \dots, T-1\}$. -/
  demand : Fin T → ℝ
  /-- Real-time electricity price $\lambda_t$ at each timestep $t \in \{0, \dots, T-1\}$. -/
  price : Fin T → ℝ
  /-- Battery degradation cost coefficient $c$. -/
  degradationCost : ℝ
  /-- Peak demand charge coefficient $\kappa$. -/
  peakCharge : ℝ

section Trajectory

variable {T : ℕ}

private noncomputable def socTrajectoryAux (bat : BatteryStorage) (d q : Fin T → ℝ) : ℕ → ℝ
  | 0 => bat.initialSoC
  | k + 1 =>
      if hk : k < T then
        socTrajectoryAux bat d q k - d ⟨k, hk⟩ / bat.efficiency + bat.efficiency * q ⟨k, hk⟩
      else socTrajectoryAux bat d q k

/-- State-of-charge trajectory $(e_0, e_1, \dots, e_T)$ determined recursively by
$e_{t+1} = e_t - d_t / \eta + \eta q_t$ starting from $e_0 = \mathrm{initialSoC}$. -/
noncomputable def socTrajectory (bat : BatteryStorage) (d q : Fin T → ℝ) (k : Fin (T + 1)) : ℝ :=
  socTrajectoryAux bat d q k

/-- Initial condition $e_0 = \mathrm{initialSoC}$ of `socTrajectory`. -/
@[simp]
lemma socTrajectory_zero (bat : BatteryStorage) (d q : Fin T → ℝ) :
    socTrajectory bat d q 0 = bat.initialSoC := by
  simp [socTrajectory, socTrajectoryAux]

/-- One-step state-of-charge recurrence $e_{t+1} = e_t - d_t / \eta + \eta q_t$. -/
@[simp]
lemma socTrajectory_succ (bat : BatteryStorage) (d q : Fin T → ℝ) (t : Fin T) :
    socTrajectory bat d q t.succ =
      socTrajectory bat d q t.castSucc - d t / bat.efficiency + bat.efficiency * q t := by
  simp [socTrajectory, socTrajectoryAux, t.2]

private lemma socTrajectory_mk_succ (bat : BatteryStorage) (d q : Fin T → ℝ)
    (m : ℕ) (hm : m + 1 < T + 1) :
    socTrajectory bat d q ⟨m + 1, hm⟩ =
      socTrajectory bat d q ⟨m, Nat.lt_of_succ_lt hm⟩ -
        d ⟨m, Nat.lt_of_succ_lt_succ hm⟩ / bat.efficiency +
        bat.efficiency * q ⟨m, Nat.lt_of_succ_lt_succ hm⟩ :=
  socTrajectory_succ bat d q ⟨m, Nat.lt_of_succ_lt_succ hm⟩

/-- Closed-form sum representation of `socTrajectory` at step `k ≤ T`. -/
theorem socTrajectory_eq_initialSoC_add_sum (bat : BatteryStorage) (d q : Fin T → ℝ)
    (k : Fin (T + 1)) :
    socTrajectory bat d q k =
      bat.initialSoC +
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < (k : ℕ)),
          (-d s / bat.efficiency + bat.efficiency * q s) := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
      simp [socTrajectory_zero]
  | succ m ih =>
      have hm' : m < T + 1 := Nat.lt_of_succ_lt hm
      rw [socTrajectory_mk_succ, ih hm']
      have hsplit :
          Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < m + 1) =
            insert ⟨m, Nat.lt_of_succ_lt_succ hm⟩
              (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < m)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem :
          (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin T) ∉
            Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      ring

/-- Pointwise affine dependence of `socTrajectory` on `(d, q)`. -/
theorem socTrajectory_convexCombo (bat : BatteryStorage) (d₁ q₁ d₂ q₂ : Fin T → ℝ)
    {a b : ℝ} (hab : a + b = 1) (k : Fin (T + 1)) :
    socTrajectory bat (fun t ↦ a * d₁ t + b * d₂ t) (fun t ↦ a * q₁ t + b * q₂ t) k =
      a * socTrajectory bat d₁ q₁ k + b * socTrajectory bat d₂ q₂ k := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
      change socTrajectory bat _ _ 0 = a * socTrajectory bat d₁ q₁ 0 + b * socTrajectory bat d₂ q₂ 0
      simp only [socTrajectory_zero]
      calc bat.initialSoC = (a + b) * bat.initialSoC := by rw [hab, one_mul]
        _ = a * bat.initialSoC + b * bat.initialSoC := by ring
  | succ m ih =>
      have hm' : m < T + 1 := Nat.lt_of_succ_lt hm
      rw [socTrajectory_mk_succ, ih hm', socTrajectory_mk_succ bat d₁ q₁,
        socTrajectory_mk_succ bat d₂ q₂]
      ring

end Trajectory

section Formulations

variable {T : ℕ}

/-- Joint feasible region $S$ of peak demand `p`, discharge schedule `d`, and charge schedule `q`:
peak bound $p \ge D_t - d_t + q_t$, power limits $0 \le d_t, q_t \le \overline{P}$, and post-step
state-of-charge limits $\underline{E} \le e_{t+1} \le \overline{E}$. -/
def IsFeasibleSchedule (bat : BatteryStorage) (D : Fin T → ℝ)
    (p : ℝ) (d q : Fin T → ℝ) : Prop :=
  (∀ t : Fin T, D t - d t + q t ≤ p) ∧
  (∀ t : Fin T, 0 ≤ d t ∧ d t ≤ bat.maxPower) ∧
  (∀ t : Fin T, 0 ≤ q t ∧ q t ≤ bat.maxPower) ∧
  (∀ t : Fin T, bat.minSoC ≤ socTrajectory bat d q t.succ ∧
    socTrajectory bat d q t.succ ≤ bat.maxSoC)

/-- Unfolding lemma for `IsFeasibleSchedule`. -/
lemma isFeasibleSchedule_def (bat : BatteryStorage) (D : Fin T → ℝ)
    (p : ℝ) (d q : Fin T → ℝ) :
    IsFeasibleSchedule bat D p d q =
      ((∀ t : Fin T, D t - d t + q t ≤ p) ∧
      (∀ t : Fin T, 0 ≤ d t ∧ d t ≤ bat.maxPower) ∧
      (∀ t : Fin T, 0 ≤ q t ∧ q t ≤ bat.maxPower) ∧
      (∀ t : Fin T, bat.minSoC ≤ socTrajectory bat d q t.succ ∧
        socTrajectory bat d q t.succ ≤ bat.maxSoC)) := by
  unfold IsFeasibleSchedule
  rfl

/-- Characterization of `IsFeasibleSchedule`. -/
@[simp]
lemma isFeasibleSchedule_iff (bat : BatteryStorage) (D : Fin T → ℝ)
    (p : ℝ) (d q : Fin T → ℝ) :
    IsFeasibleSchedule bat D p d q ↔
      (∀ t : Fin T, D t - d t + q t ≤ p) ∧
      (∀ t : Fin T, 0 ≤ d t ∧ d t ≤ bat.maxPower) ∧
      (∀ t : Fin T, 0 ≤ q t ∧ q t ≤ bat.maxPower) ∧
      (∀ t : Fin T, bat.minSoC ≤ socTrajectory bat d q t.succ ∧
        socTrajectory bat d q t.succ ≤ bat.maxSoC) := by
  rw [isFeasibleSchedule_def]

/-- Convexity of the feasible schedule set $S$. -/
theorem IsFeasibleSchedule.convexCombo {bat : BatteryStorage} {D : Fin T → ℝ}
    {p₁ p₂ : ℝ} {d₁ q₁ d₂ q₂ : Fin T → ℝ}
    (h₁ : IsFeasibleSchedule bat D p₁ d₁ q₁) (h₂ : IsFeasibleSchedule bat D p₂ d₂ q₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleSchedule bat D (a * p₁ + b * p₂)
      (fun t ↦ a * d₁ t + b * d₂ t) (fun t ↦ a * q₁ t + b * q₂ t) := by
  rw [isFeasibleSchedule_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hp₁, hd₁, hq₁, he₁⟩
  rcases h₂ with ⟨hp₂, hd₂, hq₂, he₂⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · have h1 := hp₁ t
    have h2 := hp₂ t
    calc D t - (a * d₁ t + b * d₂ t) + (a * q₁ t + b * q₂ t)
        = (a + b) * D t - (a * d₁ t + b * d₂ t) + (a * q₁ t + b * q₂ t) := by rw [hab, one_mul]
      _ = a * (D t - d₁ t + q₁ t) + b * (D t - d₂ t + q₂ t) := by ring
      _ ≤ a * p₁ + b * p₂ := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
  · exact add_nonneg (mul_nonneg ha (hd₁ t).1) (mul_nonneg hb (hd₂ t).1)
  · calc a * d₁ t + b * d₂ t ≤ a * bat.maxPower + b * bat.maxPower :=
          add_le_add (mul_le_mul_of_nonneg_left (hd₁ t).2 ha)
            (mul_le_mul_of_nonneg_left (hd₂ t).2 hb)
      _ = (a + b) * bat.maxPower := by ring
      _ = bat.maxPower := by rw [hab, one_mul]
  · exact add_nonneg (mul_nonneg ha (hq₁ t).1) (mul_nonneg hb (hq₂ t).1)
  · calc a * q₁ t + b * q₂ t ≤ a * bat.maxPower + b * bat.maxPower :=
          add_le_add (mul_le_mul_of_nonneg_left (hq₁ t).2 ha)
            (mul_le_mul_of_nonneg_left (hq₂ t).2 hb)
      _ = (a + b) * bat.maxPower := by ring
      _ = bat.maxPower := by rw [hab, one_mul]
  · rw [socTrajectory_convexCombo bat d₁ q₁ d₂ q₂ hab]
    calc bat.minSoC = (a + b) * bat.minSoC := by rw [hab, one_mul]
      _ = a * bat.minSoC + b * bat.minSoC := by ring
      _ ≤ a * socTrajectory bat d₁ q₁ t.succ + b * socTrajectory bat d₂ q₂ t.succ :=
          add_le_add (mul_le_mul_of_nonneg_left (he₁ t).1 ha)
            (mul_le_mul_of_nonneg_left (he₂ t).1 hb)
  · rw [socTrajectory_convexCombo bat d₁ q₁ d₂ q₂ hab]
    calc a * socTrajectory bat d₁ q₁ t.succ + b * socTrajectory bat d₂ q₂ t.succ
        ≤ a * bat.maxSoC + b * bat.maxSoC :=
          add_le_add (mul_le_mul_of_nonneg_left (he₁ t).2 ha)
            (mul_le_mul_of_nonneg_left (he₂ t).2 hb)
      _ = (a + b) * bat.maxSoC := by ring
      _ = bat.maxSoC := by rw [hab, one_mul]

/-- Baseline existence of a feasible zero-dispatch schedule whenever `0 ≤ maxPower` and
`minSoC ≤ initialSoC ≤ maxSoC`. -/
theorem exists_isFeasibleSchedule_zero (bat : BatteryStorage) (D : Fin T → ℝ)
    (hP : 0 ≤ bat.maxPower) (hE₁ : bat.minSoC ≤ bat.initialSoC)
    (hE₂ : bat.initialSoC ≤ bat.maxSoC) :
    ∃ p : ℝ, IsFeasibleSchedule bat D p 0 0 := by
  have hsoc : ∀ k : Fin (T + 1), socTrajectory bat 0 0 k = bat.initialSoC := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact socTrajectory_zero bat 0 0
    | succ m ih =>
        have hm' : m < T + 1 := Nat.lt_of_succ_lt hm
        rw [socTrajectory_mk_succ, ih hm']
        simp only [Pi.zero_apply]
        ring
  refine ⟨∑ s : Fin T, |D s|, ?_⟩
  rw [isFeasibleSchedule_iff]
  refine ⟨fun t ↦ ?_, fun _ ↦ ⟨le_rfl, hP⟩, fun _ ↦ ⟨le_rfl, hP⟩, fun t ↦ ?_⟩
  · simp only [Pi.zero_apply, sub_zero, add_zero]
    exact (le_abs_self (D t)).trans
      (Finset.single_le_sum (fun s _ ↦ abs_nonneg (D s)) (Finset.mem_univ t))
  · rw [hsoc t.succ]
    exact ⟨hE₁, hE₂⟩

/-- Combined peak shaving and energy arbitrage objective
$$F_{\mathrm{comb}}(p, d, q) =
  \sum_{t=1}^T \bigl[c d_t + \lambda_t (D_t - d_t + q_t)\bigr] + \kappa p.$$ -/
def combinedObj (tar : TariffSchedule T) (p : ℝ) (d q : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, (tar.degradationCost * d t + tar.price t * (tar.demand t - d t + q t))) +
    tar.peakCharge * p

/-- Unfolding lemma for `combinedObj`. -/
lemma combinedObj_def (tar : TariffSchedule T) (p : ℝ) (d q : Fin T → ℝ) :
    combinedObj tar p d q =
      (∑ t : Fin T, (tar.degradationCost * d t + tar.price t * (tar.demand t - d t + q t))) +
        tar.peakCharge * p := by
  unfold combinedObj
  rfl

/-- Optimality predicate for the deterministic joint peak shaving and arbitrage problem. -/
def IsCombinedOptimal (bat : BatteryStorage) (tar : TariffSchedule T)
    (p : ℝ) (d q : Fin T → ℝ) : Prop :=
  IsFeasibleSchedule bat tar.demand p d q ∧
    ∀ p' d' q', IsFeasibleSchedule bat tar.demand p' d' q' →
      combinedObj tar p d q ≤ combinedObj tar p' d' q'

/-- Characterization of `IsCombinedOptimal`. -/
@[simp]
theorem isCombinedOptimal_iff (bat : BatteryStorage) (tar : TariffSchedule T)
    (p : ℝ) (d q : Fin T → ℝ) :
    IsCombinedOptimal bat tar p d q ↔
      IsFeasibleSchedule bat tar.demand p d q ∧
        ∀ p' d' q', IsFeasibleSchedule bat tar.demand p' d' q' →
          combinedObj tar p d q ≤ combinedObj tar p' d' q' := by
  unfold IsCombinedOptimal
  rfl

/-- Stage 1 peak shaving objective
$F_{\mathrm{PS}}(p, d, q; \delta) = p + \delta \sum_{t=1}^T e_{t+1}$ with tie-breaking weight
$\delta$. -/
noncomputable def psStage1Obj (bat : BatteryStorage) (δ : ℝ) (p : ℝ) (d q : Fin T → ℝ) : ℝ :=
  p + δ * ∑ t : Fin T, socTrajectory bat d q t.succ

/-- Unfolding lemma for `psStage1Obj`. -/
lemma psStage1Obj_def (bat : BatteryStorage) (δ : ℝ) (p : ℝ) (d q : Fin T → ℝ) :
    psStage1Obj bat δ p d q = p + δ * ∑ t : Fin T, socTrajectory bat d q t.succ := by
  unfold psStage1Obj
  rfl

/-- Optimality predicate for the Stage 1 peak shaving subproblem. -/
def IsPSStage1Optimal (bat : BatteryStorage) (D : Fin T → ℝ) (δ : ℝ)
    (p : ℝ) (d q : Fin T → ℝ) : Prop :=
  IsFeasibleSchedule bat D p d q ∧
    ∀ p' d' q', IsFeasibleSchedule bat D p' d' q' →
      psStage1Obj bat δ p d q ≤ psStage1Obj bat δ p' d' q'

/-- Characterization of `IsPSStage1Optimal`. -/
@[simp]
theorem isPSStage1Optimal_iff (bat : BatteryStorage) (D : Fin T → ℝ) (δ : ℝ)
    (p : ℝ) (d q : Fin T → ℝ) :
    IsPSStage1Optimal bat D δ p d q ↔
      IsFeasibleSchedule bat D p d q ∧
        ∀ p' d' q', IsFeasibleSchedule bat D p' d' q' →
          psStage1Obj bat δ p d q ≤ psStage1Obj bat δ p' d' q' := by
  unfold IsPSStage1Optimal
  rfl

/-- Stage 2 energy arbitrage objective
$F_{\mathrm{arb}}(d, q) = \sum_{t=1}^T [c d_t - \lambda_t (d_t - q_t)]$. -/
def arbStage2Obj (tar : TariffSchedule T) (d q : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (tar.degradationCost * d t - tar.price t * (d t - q t))

/-- Unfolding lemma for `arbStage2Obj`. -/
lemma arbStage2Obj_def (tar : TariffSchedule T) (d q : Fin T → ℝ) :
    arbStage2Obj tar d q =
      ∑ t : Fin T, (tar.degradationCost * d t - tar.price t * (d t - q t)) := by
  unfold arbStage2Obj
  rfl

/-- Stage 2 feasibility predicate given Stage 1 peak target $p^*$ and minimum state-of-charge
reserve trajectory $e^*$: joint schedule feasibility at peak $p^*$ together with
$e^*_{t+1} \le e_{t+1}$. -/
def IsArbStage2Feasible (bat : BatteryStorage) (D : Fin T → ℝ)
    (pStar : ℝ) (eStar : Fin (T + 1) → ℝ) (d q : Fin T → ℝ) : Prop :=
  IsFeasibleSchedule bat D pStar d q ∧
    ∀ t : Fin T, eStar t.succ ≤ socTrajectory bat d q t.succ

/-- Unfolding lemma for `IsArbStage2Feasible`. -/
lemma isArbStage2Feasible_def (bat : BatteryStorage) (D : Fin T → ℝ)
    (pStar : ℝ) (eStar : Fin (T + 1) → ℝ) (d q : Fin T → ℝ) :
    IsArbStage2Feasible bat D pStar eStar d q =
      (IsFeasibleSchedule bat D pStar d q ∧
        ∀ t : Fin T, eStar t.succ ≤ socTrajectory bat d q t.succ) := by
  unfold IsArbStage2Feasible
  rfl

/-- Characterization of `IsArbStage2Feasible`. -/
@[simp]
lemma isArbStage2Feasible_iff (bat : BatteryStorage) (D : Fin T → ℝ)
    (pStar : ℝ) (eStar : Fin (T + 1) → ℝ) (d q : Fin T → ℝ) :
    IsArbStage2Feasible bat D pStar eStar d q ↔
      IsFeasibleSchedule bat D pStar d q ∧
        ∀ t : Fin T, eStar t.succ ≤ socTrajectory bat d q t.succ := by
  rw [isArbStage2Feasible_def]

/-- Optimality predicate for the Stage 2 arbitrage subproblem. -/
def IsArbStage2Optimal (bat : BatteryStorage) (tar : TariffSchedule T)
    (pStar : ℝ) (eStar : Fin (T + 1) → ℝ) (d q : Fin T → ℝ) : Prop :=
  IsArbStage2Feasible bat tar.demand pStar eStar d q ∧
    ∀ d' q', IsArbStage2Feasible bat tar.demand pStar eStar d' q' →
      arbStage2Obj tar d q ≤ arbStage2Obj tar d' q'

/-- Characterization of `IsArbStage2Optimal`. -/
@[simp]
theorem isArbStage2Optimal_iff (bat : BatteryStorage) (tar : TariffSchedule T)
    (pStar : ℝ) (eStar : Fin (T + 1) → ℝ) (d q : Fin T → ℝ) :
    IsArbStage2Optimal bat tar pStar eStar d q ↔
      IsArbStage2Feasible bat tar.demand pStar eStar d q ∧
        ∀ d' q', IsArbStage2Feasible bat tar.demand pStar eStar d' q' →
          arbStage2Obj tar d q ≤ arbStage2Obj tar d' q' := by
  unfold IsArbStage2Optimal
  rfl

/-- Exact algebraic decomposition of the combined objective into baseline demand energy cost,
Stage 2 arbitrage cost, and peak demand charge. -/
theorem combinedObj_eq_demand_add_arb_add_ps (tar : TariffSchedule T) (p : ℝ) (d q : Fin T → ℝ) :
    combinedObj tar p d q =
      (∑ t : Fin T, tar.price t * tar.demand t) + arbStage2Obj tar d q + tar.peakCharge * p := by
  rw [combinedObj_def, arbStage2Obj_def, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end Formulations

section PolyhedralEncoding

variable {T : ℕ}

/-- Coordinate index type `Unit ⊕ (Fin T ⊕ Fin T)` for decision vector
$x = (p, d, q) \in \mathbb{R}^{1 + 2T}$, where `Sum.inl ()` indexes peak demand $p$,
`Sum.inr (Sum.inl t)` indexes discharge $d_t$, and `Sum.inr (Sum.inr t)` indexes charge $q_t$. -/
abbrev ScheduleCoord (T : ℕ) : Type := Unit ⊕ (Fin T ⊕ Fin T)

/-- Inequality row index type for linear constraints of `IsFeasibleSchedule`:
- `Sum.inl t`: peak constraint $D_t - d_t + q_t - p \le 0$
- `Sum.inr (Sum.inl (Sum.inl t))`: discharge nonnegativity $-d_t \le 0$
- `Sum.inr (Sum.inl (Sum.inr t))`: discharge upper bound $d_t \le \overline{P}$
- `Sum.inr (Sum.inr (Sum.inl (Sum.inl t)))`: charge nonnegativity $-q_t \le 0$
- `Sum.inr (Sum.inr (Sum.inl (Sum.inr t)))`: charge upper bound $q_t \le \overline{P}$
- `Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))`: SoC lower bound $\underline{E} \le e_{t+1}$
- `Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))`: SoC upper bound $e_{t+1} \le \overline{E}$. -/
abbrev ScheduleRow (T : ℕ) : Type :=
  Fin T ⊕ ((Fin T ⊕ Fin T) ⊕ ((Fin T ⊕ Fin T) ⊕ (Fin T ⊕ Fin T)))

/-- Pack `(p, d, q)` into a coordinate vector on `ScheduleCoord T`. -/
def packSchedule (p : ℝ) (d q : Fin T → ℝ) : ScheduleCoord T → ℝ
  | Sum.inl () => p
  | Sum.inr (Sum.inl t) => d t
  | Sum.inr (Sum.inr t) => q t

/-- Extract peak demand $p$ from `x : ScheduleCoord T → ℝ`. -/
def unpackPeak (x : ScheduleCoord T → ℝ) : ℝ := x (Sum.inl ())

@[simp]
theorem unpackPeak_apply (x : ScheduleCoord T → ℝ) : unpackPeak x = x (Sum.inl ()) := by
  unfold unpackPeak
  rfl

/-- Extract discharge vector $d : \mathrm{Fin}\,T \to \mathbb{R}$ from `x : ScheduleCoord T → ℝ`. -/
def unpackDischarge (x : ScheduleCoord T → ℝ) (t : Fin T) : ℝ := x (Sum.inr (Sum.inl t))

@[simp]
theorem unpackDischarge_apply (x : ScheduleCoord T → ℝ) (t : Fin T) :
    unpackDischarge x t = x (Sum.inr (Sum.inl t)) := by
  unfold unpackDischarge
  rfl

/-- Extract charge vector $q : \mathrm{Fin}\,T \to \mathbb{R}$ from `x : ScheduleCoord T → ℝ`. -/
def unpackCharge (x : ScheduleCoord T → ℝ) (t : Fin T) : ℝ := x (Sum.inr (Sum.inr t))

@[simp]
theorem unpackCharge_apply (x : ScheduleCoord T → ℝ) (t : Fin T) :
    unpackCharge x t = x (Sum.inr (Sum.inr t)) := by
  unfold unpackCharge
  rfl

lemma unpackPeak_packSchedule (p : ℝ) (d q : Fin T → ℝ) :
    unpackPeak (packSchedule p d q) = p := by
  unfold unpackPeak packSchedule
  rfl

@[simp]
lemma unpackDischarge_packSchedule (p : ℝ) (d q : Fin T → ℝ) :
    unpackDischarge (packSchedule p d q) = d := by
  ext t
  unfold unpackDischarge packSchedule
  rfl

@[simp]
lemma unpackCharge_packSchedule (p : ℝ) (d q : Fin T → ℝ) :
    unpackCharge (packSchedule p d q) = q := by
  ext t
  unfold unpackCharge packSchedule
  rfl

lemma packSchedule_unpack (x : ScheduleCoord T → ℝ) :
    packSchedule (unpackPeak x) (unpackDischarge x) (unpackCharge x) = x := by
  ext j
  rcases j with ⟨⟩ | t | t <;> rfl

/-- Constraint matrix $A$ encoding peak, power, and energy limits as $A x \le b$. -/
noncomputable def feasibleScheduleMatrix (bat : BatteryStorage) :
    Matrix (ScheduleRow T) (ScheduleCoord T) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl t =>
        match col with
        | Sum.inl () => -1
        | Sum.inr (Sum.inl s) => if s = t then -1 else 0
        | Sum.inr (Sum.inr s) => if s = t then 1 else 0
    | Sum.inr (Sum.inl (Sum.inl t)) =>
        match col with
        | Sum.inr (Sum.inl s) => if s = t then -1 else 0
        | _ => 0
    | Sum.inr (Sum.inl (Sum.inr t)) =>
        match col with
        | Sum.inr (Sum.inl s) => if s = t then 1 else 0
        | _ => 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl t))) =>
        match col with
        | Sum.inr (Sum.inr s) => if s = t then -1 else 0
        | _ => 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr t))) =>
        match col with
        | Sum.inr (Sum.inr s) => if s = t then 1 else 0
        | _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) =>
        match col with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl s) => if (s : ℕ) ≤ (t : ℕ) then 1 / bat.efficiency else 0
        | Sum.inr (Sum.inr s) => if (s : ℕ) ≤ (t : ℕ) then -bat.efficiency else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) =>
        match col with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl s) => if (s : ℕ) ≤ (t : ℕ) then -1 / bat.efficiency else 0
        | Sum.inr (Sum.inr s) => if (s : ℕ) ≤ (t : ℕ) then bat.efficiency else 0

/-- Right-hand side vector $b$ encoding peak, power, and energy limits as $A x \le b$. -/
def feasibleScheduleRhs (bat : BatteryStorage) (D : Fin T → ℝ) : ScheduleRow T → ℝ
  | Sum.inl t => -D t
  | Sum.inr (Sum.inl (Sum.inl _)) => 0
  | Sum.inr (Sum.inl (Sum.inr _)) => bat.maxPower
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => bat.maxPower
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => bat.initialSoC - bat.minSoC
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => bat.maxSoC - bat.initialSoC

private lemma sum_step_eq_soc_sub_initialSoC (bat : BatteryStorage) (d q : Fin T → ℝ)
    (t : Fin T) :
    (∑ s : Fin T,
      ((if (s : ℕ) ≤ (t : ℕ) then -1 / bat.efficiency else 0) * d s +
       (if (s : ℕ) ≤ (t : ℕ) then bat.efficiency else 0) * q s)) =
      socTrajectory bat d q t.succ - bat.initialSoC := by
  rw [socTrajectory_eq_initialSoC_add_sum]
  have hfilter :
      Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < (t.succ : ℕ)) =
        Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) ≤ (t : ℕ)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    omega
  rw [hfilter, Finset.sum_filter]
  have hterm : ∀ s : Fin T,
      ((if (s : ℕ) ≤ (t : ℕ) then -1 / bat.efficiency else 0) * d s +
       (if (s : ℕ) ≤ (t : ℕ) then bat.efficiency else 0) * q s) =
        if (s : ℕ) ≤ (t : ℕ) then (-d s / bat.efficiency + bat.efficiency * q s) else 0 := by
    intro s
    split_ifs <;> ring
  simp_rw [hterm]
  ring

private lemma feasibleScheduleMatrix_mulVec_row (bat : BatteryStorage)
    (x : ScheduleCoord T → ℝ) (row : ScheduleRow T) :
    (feasibleScheduleMatrix bat).mulVec x row =
      match row with
      | Sum.inl t => -(unpackPeak x) - unpackDischarge x t + unpackCharge x t
      | Sum.inr (Sum.inl (Sum.inl t)) => -(unpackDischarge x t)
      | Sum.inr (Sum.inl (Sum.inr t)) => unpackDischarge x t
      | Sum.inr (Sum.inr (Sum.inl (Sum.inl t))) => -(unpackCharge x t)
      | Sum.inr (Sum.inr (Sum.inl (Sum.inr t))) => unpackCharge x t
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) =>
          -(socTrajectory bat (unpackDischarge x) (unpackCharge x) t.succ - bat.initialSoC)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) =>
          socTrajectory bat (unpackDischarge x) (unpackCharge x) t.succ - bat.initialSoC := by
  change dotProduct (feasibleScheduleMatrix bat row) x = _
  rw [dotProduct]
  dsimp only [ScheduleCoord]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
  unfold feasibleScheduleMatrix unpackPeak unpackDischarge unpackCharge
  simp only [Matrix.of_apply]
  rcases row with t | (t | t) | ((t | t) | (t | t))
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, zero_add]
    ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, zero_add]
    ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, zero_add]
    ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, zero_add]
    ring
  · simp only [zero_mul, zero_add]
    have hsum := sum_step_eq_soc_sub_initialSoC bat
      (fun s ↦ x (Sum.inr (Sum.inl s))) (fun s ↦ x (Sum.inr (Sum.inr s))) t
    rw [← hsum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1
    ext s
    split_ifs <;> ring
  · simp only [zero_mul, zero_add]
    have hsum := sum_step_eq_soc_sub_initialSoC bat
      (fun s ↦ x (Sum.inr (Sum.inl s))) (fun s ↦ x (Sum.inr (Sum.inr s))) t
    rw [← hsum, ← Finset.sum_add_distrib]

/-- Equivalence between membership in `Matrix.halfspacePolyhedron` and `IsFeasibleSchedule`. -/
theorem mem_feasibleSchedulePolyhedron_iff (bat : BatteryStorage) (D : Fin T → ℝ)
    (x : ScheduleCoord T → ℝ) :
    x ∈ (feasibleScheduleMatrix bat).halfspacePolyhedron (feasibleScheduleRhs bat D) ↔
      IsFeasibleSchedule bat D (unpackPeak x) (unpackDischarge x) (unpackCharge x) := by
  rw [Matrix.mem_halfspacePolyhedron_iff, isFeasibleSchedule_iff]
  simp only [Pi.le_def, feasibleScheduleMatrix_mulVec_row, feasibleScheduleRhs]
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩
    · have h1 := h (Sum.inl t); dsimp at h1; linarith
    · have h1 := h (Sum.inr (Sum.inl (Sum.inl t))); dsimp at h1; linarith
    · have h1 := h (Sum.inr (Sum.inl (Sum.inr t))); dsimp at h1; linarith
    · have h1 := h (Sum.inr (Sum.inr (Sum.inl (Sum.inl t)))); dsimp at h1; linarith
    · have h1 := h (Sum.inr (Sum.inr (Sum.inl (Sum.inr t)))); dsimp at h1; linarith
    · have h1 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))); dsimp at h1; linarith
    · have h1 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))); dsimp at h1; linarith
  · rintro ⟨hp, hd, hq, he⟩ row
    rcases row with t | (t | t) | ((t | t) | (t | t)) <;> dsimp
    · linarith [hp t]
    · linarith [(hd t).1]
    · linarith [(hd t).2]
    · linarith [(hq t).1]
    · linarith [(hq t).2]
    · linarith [(he t).1]
    · linarith [(he t).2]

end PolyhedralEncoding

end Papers.arxiv_2602_16586

end
