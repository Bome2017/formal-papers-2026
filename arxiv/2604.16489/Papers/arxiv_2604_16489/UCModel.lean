module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng
   Hao, "Generalizing Unit Commitment Problem Solving via SAT-based Decoupling",
   arXiv:2604.16489, https://arxiv.org/abs/2604.16489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical and Ramping Unit Commitment Mathematical Models

This module formalizes the classical Unit Commitment (UC) formulation (Formulas `eq:UC-1`–`eq:UC-7`,
`main.tex:197-225`), its ramping-constrained variant (Formulas `eq:UCR-1`–`eq:UCR-4`,
`main.tex:231-241`), and the algebraic capacity-constraint reformulations used in the SAT-based
reduction pipeline (Formulas `eq:UC-constraint-example-1`–`eq:UC-constraint-final-rule-5`,
`main.tex:411-443`) of Zhao, Huang, Fu, and Hao (`arXiv:2604.16489`).

## Main definitions

- `Papers.arxiv_2604_16489.UnitParams`, `UCInstance`, `UCSchedule`: classical UC instance and
  binary/power schedule carriers.
- `Papers.arxiv_2604_16489.onlineDuration`, `offlineDuration`: continuous online and offline
  durations `X_{i,t}^{on}` and `X_{i,t}^{off}`.
- `Papers.arxiv_2604_16489.literalObjective`, `standardObjective`: literal `eq:UC-1` objective
  and the standard startup-cost objective using `(1 - S_{i,t-1}) S_{i,t}`.
- `Papers.arxiv_2604_16489.ClassicalUCFeasible`, `RampingUCFeasible`: feasibility predicates for
  the classical UC and ramping-constrained UC formulations.

## Main results

- `Papers.arxiv_2604_16489.literalObjective_eq_fuelCost` and
  `literalObjective_counterexample_ignores_startup`: proof that the literal startup term
  `C_{i,t} (1 - S_{i,t}) S_{i,t}` in `eq:UC-1` vanishes identically for binary `S_{i,t}`, together
  with a concrete counterexample separating `literalObjective` and `standardObjective`.
- `Papers.arxiv_2604_16489.minUpTimeConstraint_iff` and `minDownTimeConstraint_iff`: equivalence
  of the quadratic sign constraints `eq:UC-4`–`eq:UC-5` with operational minimum up/down times.
- `Papers.arxiv_2604_16489.ramping_indicators_unique_iff`, `ramping_startup_power_eq_pMin`,
  `ramping_shutdown_power_eq_pMin`, and `ramping_continuous_bounds`: verification of startup/
  shutdown indicator uniqueness and ramping claims (1)–(2) (`main.tex:229-230`).
- `Papers.arxiv_2604_16489.capacityConstraint_equiv_chain`: four-way equivalence of original,
  automated, structural, and clausal capacity constraints (`main.tex:413-441`).
- `Papers.arxiv_2604_16489.classicalUC_and_rampingUC_nonvacuous` and
  `ramping_strictly_stronger_than_classical`: non-degenerate 2-unit, 3-period witnesses.
-/

public section

namespace Papers.arxiv_2604_16489

/-- Real numeric indicator `{0, 1}` of a Boolean on/off status variable `S_{i,t}`. -/
@[expose] def boolVal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp] theorem boolVal_false : boolVal false = 0 := rfl

@[simp] theorem boolVal_true : boolVal true = 1 := rfl

/-- `boolVal b` is nonnegative. -/
theorem boolVal_nonneg (b : Bool) : 0 ≤ boolVal b := by
  cases b <;> norm_num

/-- `boolVal b` is at most `1`. -/
theorem boolVal_le_one (b : Bool) : boolVal b ≤ 1 := by
  cases b <;> norm_num

/-- For any binary value `b ∈ {0, 1}`, `(1 - b) * b = 0`. -/
@[simp] theorem one_sub_boolVal_mul_boolVal (b : Bool) :
    (1 - boolVal b) * boolVal b = 0 := by
  cases b <;> norm_num

/-- Parameters of a single thermal generating unit `i` in the classical UC formulation
(`main.tex:210-219`). -/
@[ext] structure UnitParams where
  /-- No-load fixed operating cost coefficient `a_i`. -/
  a : ℝ
  /-- Linear fuel cost coefficient `b_i`. -/
  b : ℝ
  /-- Quadratic fuel cost coefficient `c_i`. -/
  c : ℝ
  /-- Cold-start cost `C_i^{cold}`. -/
  cCold : ℝ
  /-- Hot-start cost `C_i^{hot}`. -/
  cHot : ℝ
  /-- Cold-start offline threshold `T_i^{cold}`. -/
  tCold : ℕ
  /-- Minimum output power limit `P_i^{min}`. -/
  pMin : ℝ
  /-- Maximum output power limit `P_i^{max}`. -/
  pMax : ℝ
  /-- Minimum continuous up time `H_i^{on}`. -/
  hOn : ℕ
  /-- Minimum continuous down time `H_i^{off}`. -/
  hOff : ℕ
  /-- Continuous online duration strictly before period `1` (`t = 0`). -/
  initOn : ℕ
  /-- Continuous offline duration strictly before period `1` (`t = 0`). -/
  initOff : ℕ

/-- An instance of the classical Unit Commitment Problem (`eq:UC-1`–`eq:UC-7`, `main.tex:197-225`)
with `N` generating units and `T` scheduling periods (indexed by `Fin N` and `Fin T`, where
`t : Fin T` corresponds to 1-based period `t.val + 1`). -/
@[ext] structure UCInstance (N T : ℕ) where
  /-- Per-unit physical and cost parameters. -/
  unit : Fin N → UnitParams
  /-- System load demand `R_t` at each period `t`. -/
  load : Fin T → ℝ
  /-- Spinning reserve margin factor `E`. -/
  reserveFactor : ℝ

/-- A candidate schedule `(S_{i,t}, P_{i,t})` for an `N`-unit, `T`-period UC instance. -/
@[ext] structure UCSchedule (N T : ℕ) where
  /-- Binary commitment status `S_{i,t} ∈ {0, 1}`. -/
  status : Fin N → Fin T → Bool
  /-- Output power `P_{i,t} ∈ ℝ`. -/
  power : Fin N → Fin T → ℝ

/-- Helper computing continuous online duration up to `k` given initial online duration `initOn`. -/
private def onlineDurationAux {T : ℕ} (S : Fin T → Bool) (initOn : ℕ) :
    ∀ k : ℕ, k < T → ℕ
  | 0, h => if S ⟨0, h⟩ then initOn + 1 else 0
  | k + 1, h =>
      if S ⟨k + 1, h⟩ then onlineDurationAux S initOn k (Nat.lt_of_succ_lt h) + 1 else 0

/-- Continuous online duration `X_{i,t}^{on}` of a unit up to period `t` (`main.tex:217`). -/
def onlineDuration {T : ℕ} (S : Fin T → Bool) (initOn : ℕ) (t : Fin T) : ℕ :=
  onlineDurationAux S initOn t.val t.isLt

/-- Helper computing continuous offline duration up to `k` given initial offline duration. -/
private def offlineDurationAux {T : ℕ} (S : Fin T → Bool) (initOff : ℕ) :
    ∀ k : ℕ, k < T → ℕ
  | 0, h => if S ⟨0, h⟩ then 0 else initOff + 1
  | k + 1, h =>
      if S ⟨k + 1, h⟩ then 0 else offlineDurationAux S initOff k (Nat.lt_of_succ_lt h) + 1

/-- Continuous offline duration `X_{i,t}^{off}` of a unit up to period `t` (`main.tex:217`). -/
def offlineDuration {T : ℕ} (S : Fin T → Bool) (initOff : ℕ) (t : Fin T) : ℕ :=
  offlineDurationAux S initOff t.val t.isLt

/-- Value of `onlineDuration` at period `0` (1-based `t = 1`). -/
theorem onlineDuration_zero {T : ℕ} (S : Fin T → Bool) (initOn : ℕ) (h0 : 0 < T) :
    onlineDuration S initOn ⟨0, h0⟩ = if S ⟨0, h0⟩ then initOn + 1 else 0 := by
  rfl

/-- Recurrence for `onlineDuration` at period `k + 1`. -/
theorem onlineDuration_succ {T : ℕ} (S : Fin T → Bool) (initOn k : ℕ) (hk : k + 1 < T) :
    onlineDuration S initOn ⟨k + 1, hk⟩ =
      if S ⟨k + 1, hk⟩ then
        onlineDuration S initOn ⟨k, Nat.lt_of_succ_lt hk⟩ + 1
      else 0 := by
  rfl

/-- Value of `offlineDuration` at period `0` (1-based `t = 1`). -/
theorem offlineDuration_zero {T : ℕ} (S : Fin T → Bool) (initOff : ℕ) (h0 : 0 < T) :
    offlineDuration S initOff ⟨0, h0⟩ = if S ⟨0, h0⟩ then 0 else initOff + 1 := by
  rfl

/-- Recurrence for `offlineDuration` at period `k + 1`. -/
theorem offlineDuration_succ {T : ℕ} (S : Fin T → Bool) (initOff k : ℕ) (hk : k + 1 < T) :
    offlineDuration S initOff ⟨k + 1, hk⟩ =
      if S ⟨k + 1, hk⟩ then 0
      else offlineDuration S initOff ⟨k, Nat.lt_of_succ_lt hk⟩ + 1 := by
  rfl

/-- When a unit is offline at period `t`, its continuous online duration at `t` is `0`. -/
theorem onlineDuration_eq_zero_of_false {T : ℕ} (S : Fin T → Bool) (initOn : ℕ) {t : Fin T}
    (ht : S t = false) : onlineDuration S initOn t = 0 := by
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => simp [onlineDuration_zero, ht]
  | succ k => simp [onlineDuration_succ, ht]

/-- When a unit is online at period `t`, its continuous offline duration at `t` is `0`. -/
theorem offlineDuration_eq_zero_of_true {T : ℕ} (S : Fin T → Bool) (initOff : ℕ) {t : Fin T}
    (ht : S t = true) : offlineDuration S initOff t = 0 := by
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => simp [offlineDuration_zero, ht]
  | succ k => simp [offlineDuration_succ, ht]

/-- Exact Boolean-window characterization of `h ≤ onlineDuration S initOn t`, which underlies the
clause-level encoding of minimum up-time constraints. -/
theorem le_onlineDuration_iff {T : ℕ} (S : Fin T → Bool) (initOn : ℕ) (t : Fin T) (h : ℕ) :
    h ≤ onlineDuration S initOn t ↔
      (∀ d : ℕ, d < min (t.val + 1) h → S ⟨t.val - d, by omega⟩ = true) ∧
        (t.val + 1 < h → h ≤ initOn + (t.val + 1)) := by
  rcases t with ⟨k, hk⟩
  induction k generalizing h with
  | zero =>
    rw [onlineDuration_zero]
    dsimp only
    cases h with
    | zero => simp
    | succ h' =>
      cases hS : S ⟨0, hk⟩
      · constructor
        · intro hle
          simp at hle
        · intro ⟨hall, _⟩
          have h0 := hall 0 (by omega)
          simp [hS] at h0
      · simp only [↓reduceIte]
        constructor
        · intro hle
          refine ⟨fun d hd => ?_, fun _ => by omega⟩
          have hd0 : d = 0 := by omega
          subst hd0
          simpa using hS
        · intro ⟨_, hinit⟩
          by_cases h1 : 1 < h' + 1
          · have := hinit h1
            omega
          · omega
  | succ k ih =>
    rw [onlineDuration_succ]
    dsimp only
    cases h with
    | zero => simp
    | succ h' =>
      cases hS : S ⟨k + 1, hk⟩
      · constructor
        · intro hle
          simp at hle
        · intro ⟨hall, _⟩
          have h0 := hall 0 (by omega)
          simp [hS] at h0
      · simp only [↓reduceIte, Nat.add_le_add_iff_right]
        rw [ih h' (Nat.lt_of_succ_lt hk)]
        dsimp only
        constructor
        · rintro ⟨hall, hinit⟩
          refine ⟨fun d hd => ?_, fun hlt => by
            have := hinit (by omega)
            omega⟩
          cases d with
          | zero => simpa using hS
          | succ d' =>
            have hsub : k + 1 - (d' + 1) = k - d' := by omega
            simpa [hsub] using hall d' (by omega)
        · rintro ⟨hall, hinit⟩
          refine ⟨fun d hd => ?_, fun hlt => by
            have := hinit (by omega)
            omega⟩
          have hsub : k + 1 - (d + 1) = k - d := by omega
          simpa [hsub] using hall (d + 1) (by omega)

/-- Exact Boolean-window characterization of `h ≤ offlineDuration S initOff t`, which underlies the
clause-level encoding of minimum down-time and cold-start threshold conditions. -/
theorem le_offlineDuration_iff {T : ℕ} (S : Fin T → Bool) (initOff : ℕ) (t : Fin T) (h : ℕ) :
    h ≤ offlineDuration S initOff t ↔
      (∀ d : ℕ, d < min (t.val + 1) h → S ⟨t.val - d, by omega⟩ = false) ∧
        (t.val + 1 < h → h ≤ initOff + (t.val + 1)) := by
  rcases t with ⟨k, hk⟩
  induction k generalizing h with
  | zero =>
    rw [offlineDuration_zero]
    dsimp only
    cases h with
    | zero => simp
    | succ h' =>
      cases hS : S ⟨0, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hle
          refine ⟨fun d hd => ?_, fun _ => by omega⟩
          have hd0 : d = 0 := by omega
          subst hd0
          simpa using hS
        · intro ⟨_, hinit⟩
          by_cases h1 : 1 < h' + 1
          · have := hinit h1
            omega
          · omega
      · constructor
        · intro hle
          simp at hle
        · intro ⟨hall, _⟩
          have h0 := hall 0 (by omega)
          simp [hS] at h0
  | succ k ih =>
    rw [offlineDuration_succ]
    dsimp only
    cases h with
    | zero => simp
    | succ h' =>
      cases hS : S ⟨k + 1, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_right]
        rw [ih h' (Nat.lt_of_succ_lt hk)]
        dsimp only
        constructor
        · rintro ⟨hall, hinit⟩
          refine ⟨fun d hd => ?_, fun hlt => by
            have := hinit (by omega)
            omega⟩
          cases d with
          | zero => simpa using hS
          | succ d' =>
            have hsub : k + 1 - (d' + 1) = k - d' := by omega
            simpa [hsub] using hall d' (by omega)
        · rintro ⟨hall, hinit⟩
          refine ⟨fun d hd => ?_, fun hlt => by
            have := hinit (by omega)
            omega⟩
          have hsub : k + 1 - (d + 1) = k - d := by omega
          simpa [hsub] using hall (d + 1) (by omega)
      · constructor
        · intro hle
          simp at hle
        · intro ⟨hall, _⟩
          have h0 := hall 0 (by omega)
          simp [hS] at h0

/-- Startup cost `C_{i,t}` determined by Formula `eq:UC-7` (`main.tex:204-208`). For `t = 0`
(1-based `t = 1`), the pre-horizon offline duration `initOff` is tested against `H_i^{off} +
T_i^{cold}`; for `t = k + 1` (1-based `t ≥ 2`), `X_{i,t-1}^{off}` is tested. -/
def startupCost {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (t : Fin T) : ℝ :=
  let u := inst.unit i
  let prevOff :=
    match t with
    | ⟨0, _⟩ => u.initOff
    | ⟨k + 1, hk⟩ => offlineDuration (sched.status i) u.initOff ⟨k, Nat.lt_of_succ_lt hk⟩
  if u.hOff + u.tCold ≤ prevOff then u.cCold else u.cHot

/-- Startup cost at the first period `t = 0` (`eq:UC-7`). -/
@[simp] theorem startupCost_zero {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (h0 : 0 < T) :
    startupCost inst sched i ⟨0, h0⟩ =
      if (inst.unit i).hOff + (inst.unit i).tCold ≤ (inst.unit i).initOff then
        (inst.unit i).cCold
      else (inst.unit i).cHot := by rfl

/-- Startup cost at period `k + 1` (`eq:UC-7`). -/
@[simp] theorem startupCost_succ {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (k : ℕ) (hk : k + 1 < T) :
    startupCost inst sched i ⟨k + 1, hk⟩ =
      if (inst.unit i).hOff + (inst.unit i).tCold ≤
          offlineDuration (sched.status i) (inst.unit i).initOff ⟨k, Nat.lt_of_succ_lt hk⟩ then
        (inst.unit i).cCold
      else (inst.unit i).cHot := by rfl

/-- Fuel and fixed no-load operating cost
`∑_{i,t} (a_i S_{i,t} + b_i P_{i,t} + c_i P_{i,t}^2)`. -/
def fuelCost {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) : ℝ :=
  ∑ i : Fin N, ∑ t : Fin T,
    ((inst.unit i).a * boolVal (sched.status i t) +
      (inst.unit i).b * sched.power i t +
      (inst.unit i).c * (sched.power i t) ^ 2)

/-- Literal objective expression from Formula `eq:UC-1` (`main.tex:198`), containing the literal
startup factor `C_{i,t} (1 - S_{i,t}) S_{i,t}`. -/
def literalObjective {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) : ℝ :=
  ∑ i : Fin N, ∑ t : Fin T,
    ((inst.unit i).a * boolVal (sched.status i t) +
      (inst.unit i).b * sched.power i t +
      (inst.unit i).c * (sched.power i t) ^ 2 +
      startupCost inst sched i t *
        (1 - boolVal (sched.status i t)) * boolVal (sched.status i t))

/-- Previous period's binary status `S_{i,t-1}` for `t = k + 1`, and pre-horizon online status
`0 < initOn` at `t = 0`. -/
def prevStatus {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (t : Fin T) : Bool :=
  match t with
  | ⟨0, _⟩ => decide (0 < (inst.unit i).initOn)
  | ⟨k + 1, hk⟩ => sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Pre-horizon status at `t = 0`. -/
@[simp] theorem prevStatus_zero {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (h0 : 0 < T) :
    prevStatus inst sched i ⟨0, h0⟩ = decide (0 < (inst.unit i).initOn) := by rfl

/-- Previous period's status at `t = k + 1`. -/
@[simp] theorem prevStatus_succ {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (k : ℕ) (hk : k + 1 < T) :
    prevStatus inst sched i ⟨k + 1, hk⟩ = sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ := by rfl

/-- Transition startup cost term `C_{i,t} (1 - S_{i,t-1}) S_{i,t}` over transitions
`t = 2, ..., T` (`t = k + 1` in 0-based `Fin T`), and `0` at period `1` (`t = 0`), matching the
indexing `t = 2, 3, ..., T` of `eq:UC-7` (`main.tex:204-208`). -/
def startupTerm {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (t : Fin T) : ℝ :=
  match t with
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hk⟩ =>
      startupCost inst sched i ⟨k + 1, hk⟩ *
        (1 - boolVal (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩)) *
        boolVal (sched.status i ⟨k + 1, hk⟩)

/-- No startup transition cost is charged at the initial period `t = 0` (`t = 1`). -/
@[simp] theorem startupTerm_zero {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (h0 : 0 < T) :
    startupTerm inst sched i ⟨0, h0⟩ = 0 := by rfl

/-- Transition startup cost at period `k + 1` (`t = 2, ..., T`). -/
@[simp] theorem startupTerm_succ {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (i : Fin N) (k : ℕ) (hk : k + 1 < T) :
    startupTerm inst sched i ⟨k + 1, hk⟩ =
      startupCost inst sched i ⟨k + 1, hk⟩ *
        (1 - boolVal (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩)) *
        boolVal (sched.status i ⟨k + 1, hk⟩) := by rfl

/-- Standard repaired UC objective replacing the vanishing literal factor `(1 - S_{i,t}) S_{i,t}`
in `eq:UC-1` with the standard startup transition term `C_{i,t} (1 - S_{i,t-1}) S_{i,t}` over
transitions `t = 2, ..., T` (`main.tex:198, 204-208`). -/
def standardObjective {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) : ℝ :=
  ∑ i : Fin N, ∑ t : Fin T,
    ((inst.unit i).a * boolVal (sched.status i t) +
      (inst.unit i).b * sched.power i t +
      (inst.unit i).c * (sched.power i t) ^ 2 +
      startupTerm inst sched i t)

/-- Per-unit decomposition of `standardObjective` into fuel and transition startup costs. -/
theorem standardObjective_eq_sum {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) :
    standardObjective inst sched =
      ∑ i : Fin N, ∑ t : Fin T,
        ((inst.unit i).a * boolVal (sched.status i t) +
          (inst.unit i).b * sched.power i t +
          (inst.unit i).c * (sched.power i t) ^ 2 +
          startupTerm inst sched i t) := by rfl

/-- Formalization Note (`eq:UC-1`, `main.tex:198`): because `S_{i,t} ∈ {0, 1}`, the literal startup
cost term `C_{i,t} (1 - S_{i,t}) S_{i,t}` vanishes identically, so `literalObjective` equals
`fuelCost` regardless of `C_i^{cold}`, `C_i^{hot}`, and `T_i^{cold}`. -/
theorem literalObjective_eq_fuelCost {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) :
    literalObjective inst sched = fuelCost inst sched := by
  unfold literalObjective fuelCost
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  have hzero :
      startupCost inst sched i t *
        (1 - boolVal (sched.status i t)) * boolVal (sched.status i t) = 0 := by
    rw [mul_assoc, one_sub_boolVal_mul_boolVal, mul_zero]
  linarith

/-- Capacity constraint `eq:UC-2` (`main.tex:199`):
`P_i^{min} S_{i,t} ≤ P_{i,t} ≤ P_i^{max} S_{i,t}`. -/
@[expose] def CapacityConstraint {N T : ℕ} (inst : UCInstance N T)
    (sched : UCSchedule N T) : Prop :=
  ∀ i : Fin N, ∀ t : Fin T,
    (inst.unit i).pMin * boolVal (sched.status i t) ≤ sched.power i t ∧
      sched.power i t ≤ (inst.unit i).pMax * boolVal (sched.status i t)

/-- Load balance constraint `eq:UC-3` (`main.tex:200`): `∑_i S_{i,t} P_{i,t} = R_t`. -/
@[expose] def LoadBalanceConstraint {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) :
    Prop :=
  ∀ t : Fin T, (∑ i : Fin N, boolVal (sched.status i t) * sched.power i t) = inst.load t

/-- Minimum up-time constraint `eq:UC-4` (`main.tex:201`):
`(X_{i,t-1}^{on} - H_i^{on})(S_{i,t-1} - S_{i,t}) ≥ 0` for `t = 2, ..., T`. -/
def MinUpTimeConstraint {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
    0 ≤ ((onlineDuration (sched.status i) (inst.unit i).initOn
            ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) - ((inst.unit i).hOn : ℝ)) *
          (boolVal (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩) -
            boolVal (sched.status i ⟨k + 1, hk⟩))

/-- Minimum down-time constraint `eq:UC-5` (`main.tex:202`):
`(X_{i,t-1}^{off} - H_i^{off})(S_{i,t} - S_{i,t-1}) ≥ 0` for `t = 2, ..., T`. -/
def MinDownTimeConstraint {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
    0 ≤ ((offlineDuration (sched.status i) (inst.unit i).initOff
            ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) - ((inst.unit i).hOff : ℝ)) *
          (boolVal (sched.status i ⟨k + 1, hk⟩) -
            boolVal (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩))

/-- Spinning reserve constraint `eq:UC-6` (`main.tex:203`):
`∑_i S_{i,t} P_i^{max} ≥ R_t E`. -/
@[expose] def SpinningReserveConstraint {N T : ℕ} (inst : UCInstance N T)
    (sched : UCSchedule N T) : Prop :=
  ∀ t : Fin T,
    inst.load t * inst.reserveFactor ≤
      ∑ i : Fin N, boolVal (sched.status i t) * (inst.unit i).pMax

/-- Complete feasibility predicate for the classical Unit Commitment Problem
(`eq:UC-2`–`eq:UC-6`). -/
structure ClassicalUCFeasible {N T : ℕ} (inst : UCInstance N T)
    (sched : UCSchedule N T) : Prop where
  /-- Capacity bounds `eq:UC-2`. -/
  capacity : CapacityConstraint inst sched
  /-- System load balance `eq:UC-3`. -/
  loadBalance : LoadBalanceConstraint inst sched
  /-- Minimum continuous up time `eq:UC-4`. -/
  minUpTime : MinUpTimeConstraint inst sched
  /-- Minimum continuous down time `eq:UC-5`. -/
  minDownTime : MinDownTimeConstraint inst sched
  /-- Spinning reserve requirement `eq:UC-6`. -/
  spinningReserve : SpinningReserveConstraint inst sched

/-- Under `CapacityConstraint`, `S_{i,t} = 0` forces `P_{i,t} = 0`. -/
theorem power_eq_zero_of_status_false {N T : ℕ} {inst : UCInstance N T} {sched : UCSchedule N T}
    (hcap : CapacityConstraint inst sched) {i : Fin N} {t : Fin T}
    (hoff : sched.status i t = false) : sched.power i t = 0 := by
  have h := hcap i t
  simp [hoff] at h
  linarith

/-- Under `CapacityConstraint`, `S_{i,t} P_{i,t} = P_{i,t}`, so load balance `eq:UC-3` simplifies to
`∑_i P_{i,t} = R_t`. -/
theorem loadBalanceConstraint_iff_sum_power {N T : ℕ} {inst : UCInstance N T}
    {sched : UCSchedule N T} (hcap : CapacityConstraint inst sched) :
    LoadBalanceConstraint inst sched ↔
      ∀ t : Fin T, (∑ i : Fin N, sched.power i t) = inst.load t := by
  constructor <;> intro h t
  · rw [← h t]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hs : sched.status i t
    · simp [power_eq_zero_of_status_false hcap hs]
    · simp
  · rw [← h t]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hs : sched.status i t
    · simp [power_eq_zero_of_status_false hcap hs]
    · simp

/-- Equivalence of the algebraic minimum up-time constraint `eq:UC-4` with the operational rule:
unit `i` can shut down from period `k` to `k + 1` only if its continuous online duration up to `k`
is at least `H_i^{on}`. -/
theorem minUpTimeConstraint_iff {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) :
    MinUpTimeConstraint inst sched ↔
      ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
        sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = true →
        sched.status i ⟨k + 1, hk⟩ = false →
        (inst.unit i).hOn ≤
          onlineDuration (sched.status i) (inst.unit i).initOn ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  constructor
  · intro h i k hk hprev hnext
    have hineq := h i k hk
    rw [hprev, hnext, boolVal_true, boolVal_false] at hineq
    have hreal : ((inst.unit i).hOn : ℝ) ≤
        (onlineDuration (sched.status i) (inst.unit i).initOn ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) := by
      linarith
    exact_mod_cast hreal
  · intro h i k hk
    cases hprev : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
      cases hnext : sched.status i ⟨k + 1, hk⟩
    · simp
    · have hdur :
          onlineDuration (sched.status i) (inst.unit i).initOn ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 :=
        onlineDuration_eq_zero_of_false _ _ hprev
      rw [hdur]
      simp only [boolVal_false, boolVal_true, Nat.cast_zero]
      have hnonneg : (0 : ℝ) ≤ ((inst.unit i).hOn : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hle : ((inst.unit i).hOn : ℝ) ≤
          (onlineDuration (sched.status i) (inst.unit i).initOn ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) := by
        exact_mod_cast h i k hk hprev hnext
      simp only [boolVal_true, boolVal_false]
      linarith
    · simp

/-- Equivalence of the algebraic minimum down-time constraint `eq:UC-5` with the operational rule:
unit `i` can start up from period `k` to `k + 1` only if its continuous offline duration up to `k`
is at least `H_i^{off}`. -/
theorem minDownTimeConstraint_iff {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) :
    MinDownTimeConstraint inst sched ↔
      ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
        sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = false →
        sched.status i ⟨k + 1, hk⟩ = true →
        (inst.unit i).hOff ≤
          offlineDuration (sched.status i) (inst.unit i).initOff ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  constructor
  · intro h i k hk hprev hnext
    have hineq := h i k hk
    rw [hprev, hnext, boolVal_false, boolVal_true] at hineq
    have hreal : ((inst.unit i).hOff : ℝ) ≤
        (offlineDuration (sched.status i) (inst.unit i).initOff ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) := by
      linarith
    exact_mod_cast hreal
  · intro h i k hk
    cases hprev : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
      cases hnext : sched.status i ⟨k + 1, hk⟩
    · simp
    · have hle : ((inst.unit i).hOff : ℝ) ≤
          (offlineDuration (sched.status i) (inst.unit i).initOff
            ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) := by
        exact_mod_cast h i k hk hprev hnext
      simp only [boolVal_true, boolVal_false]
      linarith
    · have hdur :
          offlineDuration (sched.status i) (inst.unit i).initOff ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 :=
        offlineDuration_eq_zero_of_true _ _ hprev
      rw [hdur]
      simp only [boolVal_false, boolVal_true, Nat.cast_zero]
      have hnonneg : (0 : ℝ) ≤ ((inst.unit i).hOff : ℝ) := Nat.cast_nonneg _
      nlinarith
    · simp

/-! ### Capacity-constraint reformulations (`main.tex:411-443`) -/

/-- Automated capacity reduction (`eq:UC-constraint-origin-rule-1`–`4`, `main.tex:422-425`),
introducing auxiliary lower/upper bound arrays `pMinAux` and `pMaxAux`. -/
def AutomatedCapacityConstraint {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T)
    (pMinAux pMaxAux : Fin N → Fin T → ℝ) : Prop :=
  (∀ i t, (inst.unit i).pMin * boolVal (sched.status i t) = pMinAux i t) ∧
  (∀ i t, (inst.unit i).pMax * boolVal (sched.status i t) = pMaxAux i t) ∧
  (∀ i t, pMinAux i t ≤ sched.power i t) ∧
  (∀ i t, sched.power i t ≤ pMaxAux i t)

/-- Structural implication reformulation of the capacity constraint
(`eq:UC-constraint-final-rule-1`–`2`, `main.tex:432-433`). -/
def StructuralCapacityConstraint {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) :
    Prop :=
  (∀ i t, sched.status i t = false → sched.power i t = 0) ∧
  (∀ i t, sched.status i t = true →
    (inst.unit i).pMin ≤ sched.power i t ∧ sched.power i t ≤ (inst.unit i).pMax)

/-- Clausal reformulation of the capacity constraint (`eq:UC-constraint-final-rule-3`–`5`,
`main.tex:438-440`). -/
def ClausalCapacityConstraint {N T : ℕ} (inst : UCInstance N T) (sched : UCSchedule N T) : Prop :=
  (∀ i t, sched.status i t = true ∨ sched.power i t = 0) ∧
  (∀ i t, sched.status i t = false ∨ (inst.unit i).pMin ≤ sched.power i t) ∧
  (∀ i t, sched.status i t = false ∨ sched.power i t ≤ (inst.unit i).pMax)

/-- Exact four-way equivalence of the original (`eq:UC-constraint-example-1`), automated
(`eq:UC-constraint-origin-rule-1`–`4`), structural (`eq:UC-constraint-final-rule-1`–`2`), and
clausal (`eq:UC-constraint-final-rule-3`–`5`) capacity constraints (`main.tex:413-441`). -/
theorem capacityConstraint_equiv_chain {N T : ℕ} (inst : UCInstance N T)
    (sched : UCSchedule N T) :
    (CapacityConstraint inst sched ↔
      ∃ pMinAux pMaxAux, AutomatedCapacityConstraint inst sched pMinAux pMaxAux) ∧
    (CapacityConstraint inst sched ↔ StructuralCapacityConstraint inst sched) ∧
    (StructuralCapacityConstraint inst sched ↔ ClausalCapacityConstraint inst sched) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      refine ⟨fun i t => (inst.unit i).pMin * boolVal (sched.status i t),
        fun i t => (inst.unit i).pMax * boolVal (sched.status i t),
        fun _ _ => rfl, fun _ _ => rfl, fun i t => (h i t).1, fun i t => (h i t).2⟩
    · rintro ⟨pMinAux, pMaxAux, h1, h2, h3, h4⟩ i t
      exact ⟨(h1 i t).symm ▸ h3 i t, (h2 i t).symm ▸ h4 i t⟩
  · constructor
    · intro h
      refine ⟨fun i t hoff => power_eq_zero_of_status_false h hoff, fun i t hon => ?_⟩
      simpa [hon] using h i t
    · rintro ⟨hoff, hon⟩ i t
      cases hs : sched.status i t
      · simp [hoff i t hs]
      · simpa [hs] using hon i t hs
  · constructor
    · rintro ⟨hoff, hon⟩
      refine ⟨fun i t => ?_, fun i t => ?_, fun i t => ?_⟩
      · cases hs : sched.status i t
        · exact Or.inr (hoff i t hs)
        · exact Or.inl rfl
      · cases hs : sched.status i t
        · exact Or.inl rfl
        · exact Or.inr (hon i t hs).1
      · cases hs : sched.status i t
        · exact Or.inl rfl
        · exact Or.inr (hon i t hs).2
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i t hs => ?_, fun i t hs => ⟨?_, ?_⟩⟩
      · rcases h1 i t with htrue | hzero
        · simp [hs] at htrue
        · exact hzero
      · rcases h2 i t with hfalse | hmin
        · simp [hs] at hfalse
        · exact hmin
      · rcases h3 i t with hfalse | hmax
        · simp [hs] at hfalse
        · exact hmax

/-! ### UC with Ramping Constraints (`eq:UCR-1`–`eq:UCR-4`, `main.tex:227-241`) -/

/-- Ramping rate parameters `(R_i^{up}, R_i^{down})` for the ramping-constrained UC variant
(`main.tex:238`, where startup and shutdown ramping limits satisfy
`P_i^{up} = P_i^{down} = P_i^{min}`). -/
@[ext] structure RampingParams (N : ℕ) where
  /-- Maximum upward ramping rate `R_i^{up}`. -/
  rUp : Fin N → ℝ
  /-- Maximum downward ramping rate `R_i^{down}`. -/
  rDown : Fin N → ℝ

/-- Binary startup (`y_{i,t}`) and shutdown (`z_{i,t}`) indicator arrays (`main.tex:238`). -/
@[ext] structure RampingIndicators (N T : ℕ) where
  /-- Binary startup indicator `y_{i,t}`. -/
  startup : Fin N → Fin T → Bool
  /-- Binary shutdown indicator `z_{i,t}`. -/
  shutdown : Fin N → Fin T → Bool

/-- Canonical startup/shutdown indicators determined directly from a schedule `S`. -/
def canonicalRampingIndicators {N T : ℕ} (sched : UCSchedule N T) :
    RampingIndicators N T where
  startup i t :=
    match t with
    | ⟨0, _⟩ => false
    | ⟨k + 1, hk⟩ => !sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ && sched.status i ⟨k + 1, hk⟩
  shutdown i t :=
    match t with
    | ⟨0, _⟩ => false
    | ⟨k + 1, hk⟩ => sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ && !sched.status i ⟨k + 1, hk⟩

/-- Canonical startup indicator at `t = 0`. -/
@[simp] theorem canonicalRampingIndicators_startup_zero {N T : ℕ} (sched : UCSchedule N T)
    (i : Fin N) (h0 : 0 < T) :
    (canonicalRampingIndicators sched).startup i ⟨0, h0⟩ = false := by rfl

/-- Canonical startup indicator at `t = k + 1`. -/
@[simp] theorem canonicalRampingIndicators_startup_succ {N T : ℕ} (sched : UCSchedule N T)
    (i : Fin N) (k : ℕ) (hk : k + 1 < T) :
    (canonicalRampingIndicators sched).startup i ⟨k + 1, hk⟩ =
      (!sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ && sched.status i ⟨k + 1, hk⟩) := by rfl

/-- Canonical shutdown indicator at `t = 0`. -/
@[simp] theorem canonicalRampingIndicators_shutdown_zero {N T : ℕ} (sched : UCSchedule N T)
    (i : Fin N) (h0 : 0 < T) :
    (canonicalRampingIndicators sched).shutdown i ⟨0, h0⟩ = false := by rfl

/-- Canonical shutdown indicator at `t = k + 1`. -/
@[simp] theorem canonicalRampingIndicators_shutdown_succ {N T : ℕ} (sched : UCSchedule N T)
    (i : Fin N) (k : ℕ) (hk : k + 1 < T) :
    (canonicalRampingIndicators sched).shutdown i ⟨k + 1, hk⟩ =
      (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ && !sched.status i ⟨k + 1, hk⟩) := by rfl

/-- Constraint `eq:UCR-1` (`main.tex:233`): `y_{i,t} - z_{i,t} = S_{i,t} - S_{i,t-1}`. -/
def RampingIndicatorEq {N T : ℕ} (sched : UCSchedule N T) (ind : RampingIndicators N T) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
    boolVal (ind.startup i ⟨k + 1, hk⟩) - boolVal (ind.shutdown i ⟨k + 1, hk⟩) =
      boolVal (sched.status i ⟨k + 1, hk⟩) -
        boolVal (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- Constraint `eq:UCR-2` (`main.tex:234`): `y_{i,t} + z_{i,t} ≤ 1`. -/
def RampingIndicatorExcl {N T : ℕ} (ind : RampingIndicators N T) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
    boolVal (ind.startup i ⟨k + 1, hk⟩) + boolVal (ind.shutdown i ⟨k + 1, hk⟩) ≤ 1

/-- Constraint `eq:UCR-3` (`main.tex:235`, with `P_i^{up} = P_i^{min}`):
`P_{i,t} - P_{i,t-1} ≤ S_{i,t-1} R_i^{up} + y_{i,t} P_i^{min}`. -/
@[expose] def RampUpConstraint {N T : ℕ} (inst : UCInstance N T) (ramp : RampingParams N)
    (sched : UCSchedule N T) (ind : RampingIndicators N T) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
    sched.power i ⟨k + 1, hk⟩ - sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
      boolVal (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩) * ramp.rUp i +
        boolVal (ind.startup i ⟨k + 1, hk⟩) * (inst.unit i).pMin

/-- Constraint `eq:UCR-4` (`main.tex:236`, with `P_i^{down} = P_i^{min}`):
`P_{i,t-1} - P_{i,t} ≤ S_{i,t} R_i^{down} + z_{i,t} P_i^{min}`. -/
@[expose] def RampDownConstraint {N T : ℕ} (inst : UCInstance N T) (ramp : RampingParams N)
    (sched : UCSchedule N T) (ind : RampingIndicators N T) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
    sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ - sched.power i ⟨k + 1, hk⟩ ≤
      boolVal (sched.status i ⟨k + 1, hk⟩) * ramp.rDown i +
        boolVal (ind.shutdown i ⟨k + 1, hk⟩) * (inst.unit i).pMin

/-- Complete feasibility predicate for the UC with ramping constraints
(`eq:UC-2`–`eq:UC-6` and `eq:UCR-1`–`eq:UCR-4`, `main.tex:199-238`). -/
structure RampingUCFeasible {N T : ℕ} (inst : UCInstance N T) (ramp : RampingParams N)
    (sched : UCSchedule N T) (ind : RampingIndicators N T) : Prop where
  /-- Classical UC feasibility (`eq:UC-2`–`eq:UC-6`). -/
  classical : ClassicalUCFeasible inst sched
  /-- Indicator balance `eq:UCR-1`. -/
  indicatorEq : RampingIndicatorEq sched ind
  /-- Indicator mutual exclusion `eq:UCR-2`. -/
  indicatorExcl : RampingIndicatorExcl ind
  /-- Upward ramping limit `eq:UCR-3`. -/
  rampUp : RampUpConstraint inst ramp sched ind
  /-- Downward ramping limit `eq:UCR-4`. -/
  rampDown : RampDownConstraint inst ramp sched ind

/-- Constraints `eq:UCR-1` and `eq:UCR-2` uniquely determine the binary startup/shutdown indicators
`y_{i,t}` and `z_{i,t}` for every `t = 2, ..., T` (`main.tex:239-240`). -/
theorem ramping_indicators_unique_iff {N T : ℕ} (sched : UCSchedule N T)
    (ind : RampingIndicators N T) :
    (RampingIndicatorEq sched ind ∧ RampingIndicatorExcl ind) ↔
      ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
        ind.startup i ⟨k + 1, hk⟩ =
          (!sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ && sched.status i ⟨k + 1, hk⟩) ∧
        ind.shutdown i ⟨k + 1, hk⟩ =
          (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ && !sched.status i ⟨k + 1, hk⟩) := by
  constructor
  · rintro ⟨heq, hexcl⟩ i k hk
    have h1 := heq i k hk
    have h2 := hexcl i k hk
    cases hprev : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
      cases hnext : sched.status i ⟨k + 1, hk⟩ <;>
      cases hy : ind.startup i ⟨k + 1, hk⟩ <;>
      cases hz : ind.shutdown i ⟨k + 1, hk⟩ <;>
      simp [hprev, hnext, hy, hz] at h1 h2 ⊢ <;>
      linarith
  · intro h
    refine ⟨fun i k hk => ?_, fun i k hk => ?_⟩
    · rcases h i k hk with ⟨hy, hz⟩
      rw [hy, hz]
      cases sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
        cases sched.status i ⟨k + 1, hk⟩ <;> norm_num
    · rcases h i k hk with ⟨hy, hz⟩
      rw [hy, hz]
      cases sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
        cases sched.status i ⟨k + 1, hk⟩ <;> norm_num

/-- Ramping claim (1), startup case (`main.tex:229`): when unit `i` starts up at period `k + 1`
(`S_{i,k} = 0, S_{i,k+1} = 1`), its output power must equal `P_i^{min}`. -/
theorem ramping_startup_power_eq_pMin {N T : ℕ} {inst : UCInstance N T} {ramp : RampingParams N}
    {sched : UCSchedule N T} {ind : RampingIndicators N T}
    (hfeas : RampingUCFeasible inst ramp sched ind) {i : Fin N} {k : ℕ} (hk : k + 1 < T)
    (hoff : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = false)
    (hon : sched.status i ⟨k + 1, hk⟩ = true) :
    sched.power i ⟨k + 1, hk⟩ = (inst.unit i).pMin := by
  have hind := (ramping_indicators_unique_iff sched ind).mp
    ⟨hfeas.indicatorEq, hfeas.indicatorExcl⟩ i k hk
  have hy : ind.startup i ⟨k + 1, hk⟩ = true := by simp [hind.1, hoff, hon]
  have hp0 : sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 :=
    power_eq_zero_of_status_false hfeas.classical.capacity hoff
  have hlow : (inst.unit i).pMin ≤ sched.power i ⟨k + 1, hk⟩ := by
    simpa [hon] using (hfeas.classical.capacity i ⟨k + 1, hk⟩).1
  have hup := hfeas.rampUp i k hk
  simp [hoff, hy, hp0] at hup
  linarith

/-- Ramping claim (1), shutdown case (`main.tex:229`): when unit `i` shuts down at period `k + 1`
(`S_{i,k} = 1, S_{i,k+1} = 0`), its pre-shutdown output power `P_{i,k}` must equal `P_i^{min}` (and
its offline output `P_{i,k+1}` is `0`). -/
theorem ramping_shutdown_power_eq_pMin {N T : ℕ} {inst : UCInstance N T} {ramp : RampingParams N}
    {sched : UCSchedule N T} {ind : RampingIndicators N T}
    (hfeas : RampingUCFeasible inst ramp sched ind) {i : Fin N} {k : ℕ} (hk : k + 1 < T)
    (hon : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = true)
    (hoff : sched.status i ⟨k + 1, hk⟩ = false) :
    sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ = (inst.unit i).pMin ∧
      sched.power i ⟨k + 1, hk⟩ = 0 := by
  have hind := (ramping_indicators_unique_iff sched ind).mp
    ⟨hfeas.indicatorEq, hfeas.indicatorExcl⟩ i k hk
  have hz : ind.shutdown i ⟨k + 1, hk⟩ = true := by simp [hind.2, hon, hoff]
  have hp1 : sched.power i ⟨k + 1, hk⟩ = 0 :=
    power_eq_zero_of_status_false hfeas.classical.capacity hoff
  have hlow : (inst.unit i).pMin ≤ sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    simpa [hon] using (hfeas.classical.capacity i ⟨k, Nat.lt_of_succ_lt hk⟩).1
  have hdn := hfeas.rampDown i k hk
  simp [hoff, hz, hp1] at hdn
  exact ⟨by linarith, hp1⟩

/-- Ramping claim (2) (`main.tex:230`): when unit `i` runs continuously across periods `k` and
`k + 1` (`S_{i,k} = S_{i,k+1} = 1`), its power change lies in `[-R_i^{down}, R_i^{up}]`. -/
theorem ramping_continuous_bounds {N T : ℕ} {inst : UCInstance N T} {ramp : RampingParams N}
    {sched : UCSchedule N T} {ind : RampingIndicators N T}
    (hfeas : RampingUCFeasible inst ramp sched ind) {i : Fin N} {k : ℕ} (hk : k + 1 < T)
    (hon1 : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = true)
    (hon2 : sched.status i ⟨k + 1, hk⟩ = true) :
    -ramp.rDown i ≤ sched.power i ⟨k + 1, hk⟩ - sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
      sched.power i ⟨k + 1, hk⟩ - sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ ramp.rUp i := by
  have hind := (ramping_indicators_unique_iff sched ind).mp
    ⟨hfeas.indicatorEq, hfeas.indicatorExcl⟩ i k hk
  have hy : ind.startup i ⟨k + 1, hk⟩ = false := by simp [hind.1, hon1, hon2]
  have hz : ind.shutdown i ⟨k + 1, hk⟩ = false := by simp [hind.2, hon1, hon2]
  have hup := hfeas.rampUp i k hk
  have hdn := hfeas.rampDown i k hk
  simp [hon1, hy] at hup
  simp [hon2, hz] at hdn
  exact ⟨by linarith, by linarith⟩

/-- Exact operational characterization of when a classically feasible schedule admits valid ramping
indicators satisfying `eq:UCR-1`–`eq:UCR-4` under nonnegative `P_i^{min}, R_i^{up}, R_i^{down}`. -/
theorem exists_rampingUCFeasible_iff {N T : ℕ} {inst : UCInstance N T} {ramp : RampingParams N}
    {sched : UCSchedule N T}
    (hpMin : ∀ i, 0 ≤ (inst.unit i).pMin)
    (hrUp : ∀ i, 0 ≤ ramp.rUp i)
    (hrDown : ∀ i, 0 ≤ ramp.rDown i) :
    (∃ ind, RampingUCFeasible inst ramp sched ind) ↔
      ClassicalUCFeasible inst sched ∧
        ∀ i : Fin N, ∀ k : ℕ, ∀ hk : k + 1 < T,
          (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = false →
            sched.status i ⟨k + 1, hk⟩ = true →
            sched.power i ⟨k + 1, hk⟩ = (inst.unit i).pMin) ∧
          (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = true →
            sched.status i ⟨k + 1, hk⟩ = false →
            sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ = (inst.unit i).pMin) ∧
          (sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = true →
            sched.status i ⟨k + 1, hk⟩ = true →
            -ramp.rDown i ≤
                sched.power i ⟨k + 1, hk⟩ - sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
              sched.power i ⟨k + 1, hk⟩ - sched.power i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
                ramp.rUp i) := by
  constructor
  · rintro ⟨ind, hfeas⟩
    refine ⟨hfeas.classical, fun i k hk => ⟨?_, ?_, ?_⟩⟩
    · exact fun h1 h2 => ramping_startup_power_eq_pMin hfeas hk h1 h2
    · exact fun h1 h2 => (ramping_shutdown_power_eq_pMin hfeas hk h1 h2).1
    · exact fun h1 h2 => ramping_continuous_bounds hfeas hk h1 h2
  · rintro ⟨hclass, hop⟩
    refine ⟨canonicalRampingIndicators sched, ?_⟩
    have hind : RampingIndicatorEq sched (canonicalRampingIndicators sched) ∧
        RampingIndicatorExcl (canonicalRampingIndicators sched) :=
      (ramping_indicators_unique_iff sched (canonicalRampingIndicators sched)).mpr
        (fun _ _ _ => ⟨rfl, rfl⟩)
    refine ⟨hclass, hind.1, hind.2, fun i k hk => ?_, fun i k hk => ?_⟩
    · rcases hop i k hk with ⟨hsu, hsd, hcont⟩
      cases h1 : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
        cases h2 : sched.status i ⟨k + 1, hk⟩
      · have p1 := power_eq_zero_of_status_false hclass.capacity h1
        have p2 := power_eq_zero_of_status_false hclass.capacity h2
        simp [canonicalRampingIndicators, h1, h2, p1, p2]
      · have p1 := power_eq_zero_of_status_false hclass.capacity h1
        have p2 := hsu h1 h2
        simp [canonicalRampingIndicators, h1, h2, p1, p2]
      · have p1 := hsd h1 h2
        have p2 := power_eq_zero_of_status_false hclass.capacity h2
        simp only [canonicalRampingIndicators, h1, h2, p1, p2, boolVal_true, boolVal_false,
          Bool.not_true, Bool.false_and, one_mul, zero_mul, add_zero, zero_sub]
        linarith [hpMin i, hrUp i]
      · have hc := hcont h1 h2
        simp only [canonicalRampingIndicators, h1, h2, boolVal_true, boolVal_false,
          Bool.not_true, Bool.false_and, one_mul, zero_mul, add_zero]
        exact hc.2
    · rcases hop i k hk with ⟨hsu, hsd, hcont⟩
      cases h1 : sched.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;>
        cases h2 : sched.status i ⟨k + 1, hk⟩
      · have p1 := power_eq_zero_of_status_false hclass.capacity h1
        have p2 := power_eq_zero_of_status_false hclass.capacity h2
        simp [canonicalRampingIndicators, h1, h2, p1, p2]
      · have p1 := power_eq_zero_of_status_false hclass.capacity h1
        have p2 := hsu h1 h2
        simp only [canonicalRampingIndicators, h1, h2, p1, p2, boolVal_true, boolVal_false,
          Bool.false_and, one_mul, zero_mul, add_zero, zero_sub]
        linarith [hpMin i, hrDown i]
      · have p1 := hsd h1 h2
        have p2 := power_eq_zero_of_status_false hclass.capacity h2
        simp [canonicalRampingIndicators, h1, h2, p1, p2]
      · have hc := hcont h1 h2
        simp only [canonicalRampingIndicators, h1, h2, boolVal_true, boolVal_false,
          Bool.not_true, Bool.and_false, one_mul, zero_mul, add_zero]
        linarith [hc.1]

/-! ### Non-degenerate intended-domain witnesses and `eq:UC-1` counterexample -/

/-- Non-degenerate 2-unit, 3-period UC instance with distinct generators, nontrivial minimum
up/down times, cold/hot startup costs, and spinning reserve factor `E = 11 / 10`. -/
private noncomputable def sampleUCInstance : UCInstance 2 3 where
  unit i :=
    if i = 0 then
      { a := 100, b := 10, c := 1, cCold := 500, cHot := 200, tCold := 2,
        pMin := 20, pMax := 80, hOn := 2, hOff := 1, initOn := 1, initOff := 0 }
    else
      { a := 80, b := 15, c := 2, cCold := 400, cHot := 150, tCold := 1,
        pMin := 10, pMax := 50, hOn := 1, hOff := 1, initOn := 0, initOff := 2 }
  load t :=
    match t with
    | ⟨0, _⟩ => 40
    | ⟨1, _⟩ => 70
    | ⟨2, _⟩ => 60
  reserveFactor := 11 / 10

/-- Ramping parameters for `sampleUCInstance` (`R_0^{up} = R_0^{down} = 20`,
`R_1^{up} = R_1^{down} = 15`). -/
private def sampleRampingParams : RampingParams 2 where
  rUp i := if i = 0 then 20 else 15
  rDown i := if i = 0 then 20 else 15

/-- Schedule on `sampleUCInstance` where unit `0` stays online (`40 → 60 → 50`) and unit `1`
starts up at `t = 1` at `P_1^{min} = 10` (`0 → 10 → 10`), feasible for both Classical and Ramping
UC. -/
private def sampleRampingSchedule : UCSchedule 2 3 where
  status i t :=
    if i = 0 then true
    else
      match t with
      | ⟨0, _⟩ => false
      | ⟨1, _⟩ => true
      | ⟨2, _⟩ => true
  power i t :=
    if i = 0 then
      match t with
      | ⟨0, _⟩ => 40
      | ⟨1, _⟩ => 60
      | ⟨2, _⟩ => 50
    else
      match t with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 10
      | ⟨2, _⟩ => 10

/-- Schedule on `sampleUCInstance` where unit `1` starts up at `t = 1` with output `25 > P_1^{min}`,
feasible for Classical UC yet infeasible for Ramping UC. -/
private def sampleClassicalOnlySchedule : UCSchedule 2 3 where
  status := sampleRampingSchedule.status
  power i t :=
    if i = 0 then
      match t with
      | ⟨0, _⟩ => 40
      | ⟨1, _⟩ => 45
      | ⟨2, _⟩ => 50
    else
      match t with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 25
      | ⟨2, _⟩ => 10

private theorem sampleRampingSchedule_classical :
    ClassicalUCFeasible sampleUCInstance sampleRampingSchedule := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    fin_cases i <;> fin_cases t <;>
      simp [sampleUCInstance, sampleRampingSchedule] <;> norm_num
  · intro t
    fin_cases t <;>
      simp [Fin.sum_univ_two, sampleUCInstance, sampleRampingSchedule] <;> norm_num
  · rw [minUpTimeConstraint_iff]
    intro i k hk hprev hnext
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      fin_cases i <;> simp [sampleRampingSchedule] at hprev hnext
  · rw [minDownTimeConstraint_iff]
    intro i k hk hprev hnext
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> fin_cases i
    · simp [sampleRampingSchedule] at hprev hnext
    · simp [sampleUCInstance, sampleRampingSchedule, offlineDuration, offlineDurationAux]
    · simp [sampleRampingSchedule] at hprev hnext
    · simp [sampleRampingSchedule] at hprev hnext
  · intro t
    fin_cases t <;>
      simp [Fin.sum_univ_two, sampleUCInstance, sampleRampingSchedule] <;> norm_num

/-- Joint non-vacuity witness: there exists a concrete non-degenerate 2-unit, 3-period UC instance
with nontrivial minimum up/down times, spinning reserve `E > 1`, and ramping parameters admitting a
ramping-feasible (hence classically feasible) schedule. -/
theorem classicalUC_and_rampingUC_nonvacuous :
    ∃ (inst : UCInstance 2 3) (ramp : RampingParams 2)
      (sched : UCSchedule 2 3) (ind : RampingIndicators 2 3),
      1 < inst.reserveFactor ∧
      RampingUCFeasible inst ramp sched ind := by
  refine ⟨sampleUCInstance, sampleRampingParams, sampleRampingSchedule,
    canonicalRampingIndicators sampleRampingSchedule, ?_, ?_⟩
  · simp [sampleUCInstance]; norm_num
  · have hind : RampingIndicatorEq sampleRampingSchedule
        (canonicalRampingIndicators sampleRampingSchedule) ∧
        RampingIndicatorExcl (canonicalRampingIndicators sampleRampingSchedule) :=
      (ramping_indicators_unique_iff _ _).mpr (fun _ _ _ => ⟨rfl, rfl⟩)
    refine ⟨sampleRampingSchedule_classical, hind.1, hind.2, ?_, ?_⟩
    · intro i k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> fin_cases i <;>
        simp [sampleUCInstance, sampleRampingParams, sampleRampingSchedule,
          canonicalRampingIndicators] <;> norm_num
    · intro i k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> fin_cases i <;>
        simp [sampleUCInstance, sampleRampingParams, sampleRampingSchedule,
          canonicalRampingIndicators] <;> norm_num

/-- Strict separation between Classical UC and Ramping UC: there exists a 2-unit, 3-period instance
and a schedule that is feasible for Classical UC (`eq:UC-2`–`eq:UC-6`) yet admits no valid ramping
indicators satisfying `eq:UCR-1`–`eq:UCR-4`. -/
theorem ramping_strictly_stronger_than_classical :
    ∃ (inst : UCInstance 2 3) (ramp : RampingParams 2) (sched : UCSchedule 2 3),
      ClassicalUCFeasible inst sched ∧ ¬ ∃ ind, RampingUCFeasible inst ramp sched ind := by
  refine ⟨sampleUCInstance, sampleRampingParams, sampleClassicalOnlySchedule, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i t
      fin_cases i <;> fin_cases t <;>
        simp [sampleUCInstance, sampleClassicalOnlySchedule, sampleRampingSchedule] <;> norm_num
    · intro t
      fin_cases t <;>
        simp [Fin.sum_univ_two, sampleUCInstance, sampleClassicalOnlySchedule,
          sampleRampingSchedule] <;> norm_num
    · exact sampleRampingSchedule_classical.minUpTime
    · exact sampleRampingSchedule_classical.minDownTime
    · exact sampleRampingSchedule_classical.spinningReserve
  · rintro ⟨ind, hfeas⟩
    have hEq := ramping_startup_power_eq_pMin hfeas (i := 1) (k := 0) (by decide)
      (by simp [sampleClassicalOnlySchedule, sampleRampingSchedule])
      (by simp [sampleClassicalOnlySchedule, sampleRampingSchedule])
    simp [sampleClassicalOnlySchedule, sampleUCInstance] at hEq

/-- Concrete witness for the `eq:UC-1` startup-term discrepancy (`main.tex:198`): on a feasible
2-unit, 3-period schedule in which unit `1` cold-starts at `t = 2` with `C_1^{cold} = 400`, the
literal objective `eq:UC-1` omits the startup cost completely (`literalObjective <
standardObjective`, differing by `400`). -/
theorem literalObjective_counterexample_ignores_startup :
    ∃ (inst : UCInstance 2 3) (sched : UCSchedule 2 3),
      ClassicalUCFeasible inst sched ∧
      literalObjective inst sched + 400 = standardObjective inst sched := by
  refine ⟨sampleUCInstance, sampleRampingSchedule, sampleRampingSchedule_classical, ?_⟩
  rw [literalObjective_eq_fuelCost]
  unfold fuelCost standardObjective
  simp [Fin.sum_univ_two, Fin.sum_univ_three, sampleUCInstance, sampleRampingSchedule,
    startupTerm, startupCost, offlineDuration, offlineDurationAux]
  norm_num

end Papers.arxiv_2604_16489
