module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_16055.ProblemFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Experiment Robust CUSUM (`m`E-RCUSUM) State Machine and Sojourn Potential

This module formalizes the state space, recursive transitions, and deterministic sub-zero
sojourn budget `K_{m-1}` of the `m`E-RCUSUM algorithm (`\label{alg:me-rcusum}`) from Section 3
of Lubenia and Banerjee, *Robust Quickest Change Detection with Cost-Efficient Experiment
Design and Unknown Post-Change Model* (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».MERCUSUMParams`, `Papers.«arxiv-2610.16055».sojournBound`,
  `Papers.«arxiv-2610.16055».sojournBound_eq_sum_prod` — design parameters
  `(A, a_1, ..., a_m, N_0, ..., N_{m-1}, μ)` and the maximum sub-zero excursion length `K_{m-1}`.
* `Papers.«arxiv-2610.16055».MERCUSUMState`, `Papers.«arxiv-2610.16055».stateAction`,
  `Papers.«arxiv-2610.16055».unwind`, `Papers.«arxiv-2610.16055».stepAtLevel`,
  `Papers.«arxiv-2610.16055».stepState` — explicit Markov state machine realizing the recursive
  truncated `(m-1)`E-RCUSUM transitions of `\label{alg:me-rcusum}`.
* `Papers.«arxiv-2610.16055».ValidSubState`, `Papers.«arxiv-2610.16055».sojournPotential`,
  `Papers.«arxiv-2610.16055».sojournPotential_le_sojournBound`,
  `Papers.«arxiv-2610.16055».stepState_sojournPotential_lt` — budget-validity invariant and
  strictly decreasing weighted remaining-step potential.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055


section ParametersAndSojournBound

/-- Design parameters `(A, a_1, ..., a_m, N_0, ..., N_{m-1}, μ)` of the `m`E-RCUSUM algorithm
(`\label{alg:me-rcusum}`). -/
structure MERCUSUMParams (m : ℕ) where
  /-- Detection stopping threshold `A > 0`. -/
  A : ℝ
  hA : 0 < A
  /-- Undershoot scaling factors `a_i > 0` for each experiment `i : Fin m`. -/
  a : Fin m → ℝ
  ha : ∀ i : Fin m, 0 < a i
  /-- Consecutive observation budgets `N_j ≥ 1` (`N_0` deterministic, `N_1, ..., N_{m-1}`). -/
  N : Fin m → ℕ
  hN : ∀ j : Fin m, 1 ≤ N j
  /-- Positive deterministic drift step `μ > 0` at level `0`. -/
  μ : ℝ
  hμ : 0 < μ

/-- Recursive sojourn budget `K_j` for sub-levels `0, ..., j`: `K_0 = N_0` and
`K_{j+1} = N_{j+1} (1 + K_j)` for `j + 1 < m` (`0` when `m ≤ j`). -/
def sojournBound {m : ℕ} (N : Fin m → ℕ) : ℕ → ℕ
  | 0 => if h : 0 < m then N ⟨0, h⟩ else 0
  | j + 1 => if h : j + 1 < m then N ⟨j + 1, h⟩ * (1 + sojournBound N j) else 0

theorem sojournBound_def {m : ℕ} (N : Fin m → ℕ) :
    sojournBound N = fun
      | 0 => if h : 0 < m then N ⟨0, h⟩ else 0
      | j + 1 => if h : j + 1 < m then N ⟨j + 1, h⟩ * (1 + sojournBound N j) else 0 := by
  funext j; cases j <;> rfl

@[simp]
theorem sojournBound_zero {m : ℕ} (N : Fin m → ℕ) (h : 0 < m) :
    sojournBound N 0 = N ⟨0, h⟩ := by simp [sojournBound, h]

@[simp]
theorem sojournBound_succ {m : ℕ} (N : Fin m → ℕ) (j : ℕ) (h : j + 1 < m) :
    sojournBound N (j + 1) = N ⟨j + 1, h⟩ * (1 + sojournBound N j) := by simp [sojournBound, h]

@[simp]
theorem sojournBound_of_ge {m : ℕ} (N : Fin m → ℕ) {j : ℕ} (h : m ≤ j) :
    sojournBound N j = 0 := by cases j <;> simp [sojournBound, not_lt.mpr h]

theorem sojournBound_pos {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k : Fin m, 1 ≤ N k) :
    ∀ {j : ℕ}, j < m → 1 ≤ sojournBound N j
  | 0, hj => by rw [sojournBound_zero N hj]; exact hN ⟨0, hj⟩
  | j + 1, hj => by
    rw [sojournBound_succ N j hj]
    exact Nat.mul_pos (hN ⟨j + 1, hj⟩) (by omega)

/-- Closed-form sum-of-products formula `K_j = ∑_{r=0}^j ∏_{t=0}^r N_{j-t}` matching
`\sum_{r=0}^{m-1} \prod_{k=(m-1)-r}^{m-1} N_k` from Section 4 of `arXiv:2610.16055v1`. -/
theorem sojournBound_eq_sum_prod {m : ℕ} (N : Fin m → ℕ) :
    ∀ {j : ℕ} (hj : j < m),
      sojournBound N j =
        ∑ r ∈ Finset.range (j + 1), ∏ t ∈ Finset.range (r + 1), N ⟨j - t, by omega⟩
  | 0, hj => by simp [sojournBound_zero N hj]
  | j + 1, hj => by
    rw [sojournBound_succ N j hj, sojournBound_eq_sum_prod N (by omega : j < m),
      mul_add, mul_one, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, Nat.sub_zero]
    refine congrArg (N ⟨j + 1, hj⟩ + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    conv_rhs => rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.sub_zero, Nat.add_sub_add_right]

end ParametersAndSojournBound

/-! ### Explicit Markov State Machine for `m`E-RCUSUM -/

section StateMachine

/-- Markov state of the `m`E-RCUSUM algorithm. -/
structure MERCUSUMState (m : ℕ) where
  /-- Current test statistic value `D_n`. -/
  stat : ℝ
  /-- Active recursion level (`m` at top level, `1 ≤ l < m` lower experiments, `0` drift). -/
  lvl : ℕ
  /-- Sub-level reset floor `a_l U_l` indexed by recursion level `l`. -/
  zeroLvl : ℕ → ℝ
  /-- Remaining observation/step budget `N_l` at recursion level `l`. -/
  rem : ℕ → ℕ

@[ext]
theorem MERCUSUMState.ext {m : ℕ} {s₁ s₂ : MERCUSUMState m}
    (hstat : s₁.stat = s₂.stat) (hlvl : s₁.lvl = s₂.lvl)
    (hzero : s₁.zeroLvl = s₂.zeroLvl) (hrem : s₁.rem = s₂.rem) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hstat; cases hlvl; cases hzero; cases hrem; rfl

@[simp] theorem MERCUSUMState.mk_stat {m : ℕ} (st : ℝ) (l : ℕ) (z : ℕ → ℝ) (r : ℕ → ℕ) :
    ({ stat := st, lvl := l, zeroLvl := z, rem := r } : MERCUSUMState m).stat = st := rfl
@[simp] theorem MERCUSUMState.mk_lvl {m : ℕ} (st : ℝ) (l : ℕ) (z : ℕ → ℝ) (r : ℕ → ℕ) :
    ({ stat := st, lvl := l, zeroLvl := z, rem := r } : MERCUSUMState m).lvl = l := rfl
@[simp] theorem MERCUSUMState.mk_zeroLvl {m : ℕ} (st : ℝ) (l : ℕ) (z : ℕ → ℝ) (r : ℕ → ℕ) :
    ({ stat := st, lvl := l, zeroLvl := z, rem := r } : MERCUSUMState m).zeroLvl = z := rfl
@[simp] theorem MERCUSUMState.mk_rem {m : ℕ} (st : ℝ) (l : ℕ) (z : ℕ → ℝ) (r : ℕ → ℕ) :
    ({ stat := st, lvl := l, zeroLvl := z, rem := r } : MERCUSUMState m).rem = r := rfl

/-- Initial state of `m`E-RCUSUM at time `0`: `D_0 = 0` at the top level `m`. -/
def mercInitState (m : ℕ) : MERCUSUMState m :=
  { stat := 0, lvl := m, zeroLvl := fun _ ↦ 0, rem := fun _ ↦ 0 }

theorem mercInitState_def (m : ℕ) :
    mercInitState m = { stat := 0, lvl := m, zeroLvl := fun _ ↦ 0, rem := fun _ ↦ 0 } := by
  rw [mercInitState]

@[simp] theorem mercInitState_stat (m : ℕ) : (mercInitState m).stat = 0 := by rw [mercInitState_def]
@[simp] theorem mercInitState_lvl (m : ℕ) : (mercInitState m).lvl = m := by rw [mercInitState_def]
@[simp] theorem mercInitState_zeroLvl (m l : ℕ) : (mercInitState m).zeroLvl l = 0 := by
  rw [mercInitState_def]
@[simp] theorem mercInitState_rem (m l : ℕ) : (mercInitState m).rem l = 0 := by
  rw [mercInitState_def]

/-- Experiment selected in state `s`. -/
def stateAction {m : ℕ} (hm : 2 ≤ m) (s : MERCUSUMState m) : ExpAction m :=
  if s.lvl = 0 then none else some ⟨min (s.lvl - 1) (m - 1), by omega⟩

theorem stateAction_def {m : ℕ} (hm : 2 ≤ m) (s : MERCUSUMState m) :
    stateAction hm s = if s.lvl = 0 then none else some ⟨min (s.lvl - 1) (m - 1), by omega⟩ := by
  rw [stateAction]

@[simp] theorem stateAction_apply {m : ℕ} (hm : 2 ≤ m) (s : MERCUSUMState m) :
    stateAction hm s = if s.lvl = 0 then none else some ⟨min (s.lvl - 1) (m - 1), by omega⟩ := by
  rw [stateAction]

theorem stateAction_of_lvl_eq_top {m : ℕ} (hm : 2 ≤ m) {s : MERCUSUMState m}
    (hl : s.lvl = m) : stateAction hm s = some ⟨m - 1, by omega⟩ := by
  rw [stateAction_apply]; split_ifs with h0
  · omega
  · simp [hl]

theorem stateAction_of_lvl_sub {m : ℕ} (hm : 2 ≤ m) {s : MERCUSUMState m}
    (hl1 : 1 ≤ s.lvl) (hl2 : s.lvl < m) : stateAction hm s = some ⟨s.lvl - 1, by omega⟩ := by
  rw [stateAction_apply]; split_ifs with h0
  · omega
  · have hmin : min (s.lvl - 1) (m - 1) = s.lvl - 1 := by omega
    simp [hmin]

theorem stateAction_of_lvl_eq_zero {m : ℕ} (hm : 2 ≤ m) {s : MERCUSUMState m}
    (hl : s.lvl = 0) : stateAction hm s = none := by rw [stateAction_apply]; simp [hl]

/-- Structural upward unwinding from completed sub-level `l < m`. -/
def unwind {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) : ℕ → MERCUSUMState m
  | 0 => { stat := 0, lvl := m, zeroLvl := zeroLvl, rem := rem }
  | k + 1 =>
    if 0 < rem (m - (k + 1)) then
      { stat := zeroLvl (m - (k + 1)), lvl := m - (k + 1), zeroLvl := zeroLvl, rem := rem }
    else unwind zeroLvl rem k

@[simp] theorem unwind_zero {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    unwind (m := m) zeroLvl rem 0 = { stat := 0, lvl := m, zeroLvl := zeroLvl, rem := rem } := by
  simp [unwind]

@[simp] theorem unwind_succ {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) (k : ℕ) :
    unwind (m := m) zeroLvl rem (k + 1) =
      if 0 < rem (m - (k + 1)) then
        { stat := zeroLvl (m - (k + 1)), lvl := m - (k + 1), zeroLvl := zeroLvl, rem := rem }
      else unwind zeroLvl rem k := by simp [unwind]

@[simp] theorem unwind_zeroLvl {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    ∀ k : ℕ, (unwind (m := m) zeroLvl rem k).zeroLvl = zeroLvl
  | 0 => by simp
  | k + 1 => by rw [unwind_succ]; split_ifs <;> [simp; exact unwind_zeroLvl zeroLvl rem k]

@[simp] theorem unwind_rem {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    ∀ k : ℕ, (unwind (m := m) zeroLvl rem k).rem = rem
  | 0 => by simp
  | k + 1 => by rw [unwind_succ]; split_ifs <;> [simp; exact unwind_rem zeroLvl rem k]

theorem unwind_lvl_le {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    ∀ k : ℕ, (unwind (m := m) zeroLvl rem k).lvl ≤ m
  | 0 => by simp
  | k + 1 => by rw [unwind_succ]; split_ifs <;> [simp; exact unwind_lvl_le zeroLvl rem k]

theorem le_unwind_lvl {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    ∀ {k : ℕ}, k < m → m - k ≤ (unwind (m := m) zeroLvl rem k).lvl
  | 0, _ => by simp
  | k + 1, hk => by
    rw [unwind_succ]; split_ifs
    · dsimp only; omega
    · exact le_trans (by omega) (le_unwind_lvl zeroLvl rem (by omega))

theorem unwind_stat_eq_zero_of_lvl_eq_top {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    ∀ {k : ℕ}, k ≤ m → (unwind (m := m) zeroLvl rem k).lvl = m →
      (unwind (m := m) zeroLvl rem k).stat = 0
  | 0, _, _ => by simp
  | k + 1, hk, h => by
    rw [unwind_succ] at h ⊢; split_ifs at h ⊢
    · dsimp only at h; omega
    · exact unwind_stat_eq_zero_of_lvl_eq_top zeroLvl rem (by omega) h

theorem unwind_sublevel_props {m : ℕ} (zeroLvl : ℕ → ℝ) (rem : ℕ → ℕ) :
    ∀ {k : ℕ}, (unwind (m := m) zeroLvl rem k).lvl < m →
      0 < rem (unwind (m := m) zeroLvl rem k).lvl ∧
        (unwind (m := m) zeroLvl rem k).stat = zeroLvl (unwind (m := m) zeroLvl rem k).lvl
  | 0, h => by simp at h
  | k + 1, h => by
    rw [unwind_succ] at h ⊢; split_ifs at h ⊢ with hpos
    · exact ⟨hpos, rfl⟩
    · exact unwind_sublevel_props zeroLvl rem h

/-- Single-step observation from action `a : ExpAction m` and sample vector `x`. -/
def stepObs {m : ℕ} {𝓧 : Fin m → Type*} (a : ExpAction m) (x : ∀ i : Fin m, 𝓧 i) :
    Option ((i : Fin m) × 𝓧 i) :=
  match a with | none => none | some i => some ⟨i, x i⟩

theorem stepObs_def {m : ℕ} {𝓧 : Fin m → Type*} (a : ExpAction m) (x : ∀ i : Fin m, 𝓧 i) :
    stepObs a x = match a with | none => none | some i => some ⟨i, x i⟩ := by
  cases a <;> rfl

@[simp] theorem stepObs_none {m : ℕ} {𝓧 : Fin m → Type*} (x : ∀ i : Fin m, 𝓧 i) :
    stepObs (none : ExpAction m) x = none := by rw [stepObs_def]
@[simp] theorem stepObs_some {m : ℕ} {𝓧 : Fin m → Type*} (i : Fin m) (x : ∀ i : Fin m, 𝓧 i) :
    stepObs (some i) x = some ⟨i, x i⟩ := by rw [stepObs_def]

theorem obsAt_eq_stepObs {m : ℕ} {𝓧 : Fin m → Type*}
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) (k : ℕ) (ω : ExpSample m 𝓧) :
    obsAt act k ω = stepObs (act k ω) (ω k) := by rw [obsAt_apply, stepObs_def]; rfl

/-- LLR increment extracted from an optional observation `obs` for target experiment `iTarget`. -/
def obsInc {m : ℕ} {𝓧 : Fin m → Type*} (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    (iTarget : Fin m) : Option ((i : Fin m) × 𝓧 i) → ℝ
  | some ⟨i, x⟩ => if h : i = iTarget then llrFn iTarget (h ▸ x) else 0
  | none => 0

theorem obsInc_def {m : ℕ} {𝓧 : Fin m → Type*} (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (iTarget : Fin m) :
    obsInc llrFn iTarget = fun
      | some ⟨i, x⟩ => if h : i = iTarget then llrFn iTarget (h ▸ x) else 0
      | none => 0 := by funext obs; cases obs <;> rfl

@[simp]
theorem obsInc_none {m : ℕ} {𝓧 : Fin m → Type*} (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (iTarget : Fin m) :
    obsInc llrFn iTarget none = 0 := by rw [obsInc_def]

@[simp]
theorem obsInc_some_self {m : ℕ} {𝓧 : Fin m → Type*} (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    (iTarget : Fin m) (x : 𝓧 iTarget) :
    obsInc llrFn iTarget (some ⟨iTarget, x⟩) = llrFn iTarget x := by rw [obsInc_def]; simp

/-- Transition of `m`E-RCUSUM at fixed level `l : ℕ` (`\label{alg:me-rcusum}`). For interior
levels `1 ≤ l < m`, undershoot drops below `z := s.zeroLvl l` initialize the child zero level at
the shifted value `z + p.a iCur * (d₁ - z)` (`main.tex:938–945`), which equals `p.a iCur * d₁`
when `z = 0` or `p.a iCur = 1`. -/
noncomputable def stepAtLevel {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (l : ℕ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) : MERCUSUMState m :=
  if l = m then
    let iTop : Fin m := ⟨m - 1, by omega⟩
    let d₁ := s.stat + obsInc llrFn iTop obs
    if 0 ≤ d₁ then { stat := d₁, lvl := m, zeroLvl := s.zeroLvl, rem := s.rem }
    else
      let zChild := p.a iTop * d₁
      { stat := zChild, lvl := m - 1, zeroLvl := Function.update s.zeroLvl (m - 1) zChild,
        rem := Function.update s.rem (m - 1) (p.N iTop) }
  else if 1 ≤ l then
    let iCur : Fin m := ⟨min (l - 1) (m - 1), by omega⟩
    let d₁ := s.stat + obsInc llrFn iCur obs
    let z := s.zeroLvl l
    let r' := s.rem l - 1
    let rem' := Function.update s.rem l r'
    if s.zeroLvl (l + 1) ≤ d₁ ∨ r' = 0 ∧ z ≤ d₁ then unwind s.zeroLvl rem' (m - (l + 1))
    else if z ≤ d₁ then { stat := d₁, lvl := l, zeroLvl := s.zeroLvl, rem := rem' }
    else
      let zChild := z + p.a iCur * (d₁ - z)
      { stat := zChild, lvl := l - 1, zeroLvl := Function.update s.zeroLvl (l - 1) zChild,
        rem := Function.update rem' (l - 1) (p.N iCur) }
  else
    let d₁ := s.stat + p.μ
    let r' := s.rem 0 - 1
    let rem' := Function.update s.rem 0 r'
    if s.zeroLvl 1 ≤ d₁ ∨ r' = 0 then unwind s.zeroLvl rem' (m - 1)
    else { stat := d₁, lvl := 0, zeroLvl := s.zeroLvl, rem := rem' }

theorem stepAtLevel_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (l : ℕ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    stepAtLevel hm p llrFn l s obs =
      if l = m then
        let iTop : Fin m := ⟨m - 1, by omega⟩
        let d₁ := s.stat + obsInc llrFn iTop obs
        if 0 ≤ d₁ then { stat := d₁, lvl := m, zeroLvl := s.zeroLvl, rem := s.rem }
        else
          let zChild := p.a iTop * d₁
          { stat := zChild, lvl := m - 1, zeroLvl := Function.update s.zeroLvl (m - 1) zChild,
            rem := Function.update s.rem (m - 1) (p.N iTop) }
      else if 1 ≤ l then
        let iCur : Fin m := ⟨min (l - 1) (m - 1), by omega⟩
        let d₁ := s.stat + obsInc llrFn iCur obs
        let z := s.zeroLvl l
        let r' := s.rem l - 1
        let rem' := Function.update s.rem l r'
        if s.zeroLvl (l + 1) ≤ d₁ ∨ r' = 0 ∧ z ≤ d₁ then unwind s.zeroLvl rem' (m - (l + 1))
        else if z ≤ d₁ then { stat := d₁, lvl := l, zeroLvl := s.zeroLvl, rem := rem' }
        else
          let zChild := z + p.a iCur * (d₁ - z)
          { stat := zChild, lvl := l - 1, zeroLvl := Function.update s.zeroLvl (l - 1) zChild,
            rem := Function.update rem' (l - 1) (p.N iCur) }
      else
        let d₁ := s.stat + p.μ
        let r' := s.rem 0 - 1
        let rem' := Function.update s.rem 0 r'
        if s.zeroLvl 1 ≤ d₁ ∨ r' = 0 then unwind s.zeroLvl rem' (m - 1)
        else { stat := d₁, lvl := 0, zeroLvl := s.zeroLvl, rem := rem' } := by
  rw [stepAtLevel]

/-- Single-step state transition of the `m`E-RCUSUM Markov chain (`\label{alg:me-rcusum}`). -/
noncomputable def stepState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) : MERCUSUMState m :=
  stepAtLevel hm p llrFn s.lvl s obs

theorem stepState_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    stepState hm p llrFn s obs = stepAtLevel hm p llrFn s.lvl s obs := by rw [stepState]

@[simp]
theorem stepState_apply {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    stepState hm p llrFn s obs = stepAtLevel hm p llrFn s.lvl s obs := by rw [stepState]

theorem stepState_top_nonneg {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s : MERCUSUMState m} (hl : s.lvl = m)
    {obs : Option ((i : Fin m) × 𝓧 i)}
    (hd : 0 ≤ s.stat + obsInc llrFn ⟨m - 1, by omega⟩ obs) :
    stepState hm p llrFn s obs =
      { stat := s.stat + obsInc llrFn ⟨m - 1, by omega⟩ obs, lvl := m,
        zeroLvl := s.zeroLvl, rem := s.rem } := by
  rw [stepState_def, hl, stepAtLevel_def]; simp [hd]

theorem stepState_top_neg {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s : MERCUSUMState m} (hl : s.lvl = m)
    {obs : Option ((i : Fin m) × 𝓧 i)}
    (hd : s.stat + obsInc llrFn ⟨m - 1, by omega⟩ obs < 0) :
    stepState hm p llrFn s obs =
      let iTop : Fin m := ⟨m - 1, by omega⟩
      let zChild := p.a iTop * (s.stat + obsInc llrFn iTop obs)
      { stat := zChild, lvl := m - 1, zeroLvl := Function.update s.zeroLvl (m - 1) zChild,
        rem := Function.update s.rem (m - 1) (p.N iTop) } := by
  rw [stepState_def, hl, stepAtLevel_def]; simp [not_le.mpr hd]

theorem stepState_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s : MERCUSUMState m} (hl : s.lvl = 0)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    stepState hm p llrFn s obs =
      let d₁ := s.stat + p.μ
      let r' := s.rem 0 - 1
      let rem' := Function.update s.rem 0 r'
      if s.zeroLvl 1 ≤ d₁ ∨ r' = 0 then unwind s.zeroLvl rem' (m - 1)
      else { stat := d₁, lvl := 0, zeroLvl := s.zeroLvl, rem := rem' } := by
  rw [stepState_def, hl, stepAtLevel_def]
  have hm0 : (0 : ℕ) ≠ m := by omega
  simp [hm0]

end StateMachine

/-! ### Deterministic `K_{m-1}` Sub-Zero Sojourn Bound -/

section SojournBoundProof

/-- Step-count weight of state level `l < m`: `1` at `l = 0` and `1 + K_{l-1}` at `l ≥ 1`. -/
def levelWeight {m : ℕ} (N : Fin m → ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => 1 + sojournBound N l

theorem levelWeight_def {m : ℕ} (N : Fin m → ℕ) :
    levelWeight N = fun | 0 => 1 | l + 1 => 1 + sojournBound N l := by
  funext l; cases l <;> rfl

@[simp] theorem levelWeight_zero {m : ℕ} (N : Fin m → ℕ) : levelWeight N 0 = 1 := by
  rw [levelWeight_def]
@[simp] theorem levelWeight_succ {m : ℕ} (N : Fin m → ℕ) (l : ℕ) :
    levelWeight N (l + 1) = 1 + sojournBound N l := by rw [levelWeight_def]

private theorem mul_levelWeight_eq_sojournBound {m : ℕ} (N : Fin m → ℕ) :
    ∀ {l : ℕ} (hl : l < m), N ⟨l, hl⟩ * levelWeight N l = sojournBound N l
  | 0, hl => by simp [sojournBound_zero N hl]
  | l + 1, hl => by simp [sojournBound_succ N l hl]

theorem levelWeight_pos {m : ℕ} (N : Fin m → ℕ) (l : ℕ) : 1 ≤ levelWeight N l := by
  cases l <;> simp

/-- Budget-validity invariant on sub-zero states (`s.lvl ≤ m`). -/
def ValidSubState {m : ℕ} (p : MERCUSUMParams m) (s : MERCUSUMState m) : Prop :=
  s.lvl ≤ m ∧
    ∀ hl : s.lvl < m,
      1 ≤ s.rem s.lvl ∧ s.rem s.lvl ≤ p.N ⟨s.lvl, hl⟩ ∧
        ∀ (j : ℕ), s.lvl < j → ∀ (hj2 : j < m), s.rem j ≤ p.N ⟨j, hj2⟩ - 1

theorem validSubState_def {m : ℕ} (p : MERCUSUMParams m) (s : MERCUSUMState m) :
    ValidSubState p s =
      (s.lvl ≤ m ∧
        ∀ hl : s.lvl < m,
          1 ≤ s.rem s.lvl ∧ s.rem s.lvl ≤ p.N ⟨s.lvl, hl⟩ ∧
            ∀ (j : ℕ), s.lvl < j → ∀ (hj2 : j < m), s.rem j ≤ p.N ⟨j, hj2⟩ - 1) := by
  rw [ValidSubState]

theorem ValidSubState.lvl_le {m : ℕ} {p : MERCUSUMParams m} {s : MERCUSUMState m}
    (hs : ValidSubState p s) : s.lvl ≤ m := by
  rw [validSubState_def] at hs; exact hs.1

theorem ValidSubState.rem_bounds {m : ℕ} {p : MERCUSUMParams m} {s : MERCUSUMState m}
    (hs : ValidSubState p s) (hl : s.lvl < m) :
    1 ≤ s.rem s.lvl ∧ s.rem s.lvl ≤ p.N ⟨s.lvl, hl⟩ ∧
      ∀ (j : ℕ), s.lvl < j → ∀ (hj2 : j < m), s.rem j ≤ p.N ⟨j, hj2⟩ - 1 := by
  rw [validSubState_def] at hs; exact hs.2 hl

theorem validSubState_mercInitState {m : ℕ} (p : MERCUSUMParams m) :
    ValidSubState p (mercInitState m) :=
  ⟨by simp, fun hl ↦ by simp at hl⟩

theorem validSubState_stepState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hs : ValidSubState p s) (obs : Option ((i : Fin m) × 𝓧 i)) :
    ValidSubState p (stepState hm p llrFn s obs) := by
  rcases hs with ⟨hlvl_le, hsub⟩
  rw [stepState_def, stepAtLevel_def]
  split_ifs with htop hpos
  · dsimp only; split_ifs with hd
    · exact ⟨le_rfl, fun hl ↦ False.elim (lt_irrefl m hl)⟩
    · simp only [ValidSubState, MERCUSUMState.mk_lvl]
      refine ⟨by omega, fun hl ↦ ?_⟩
      rw [Function.update_self]
      exact ⟨p.hN ⟨m - 1, hl⟩, le_rfl, fun _ _ _ ↦ by omega⟩
  · dsimp only
    have hl_lt : s.lvl < m := lt_of_le_of_ne hlvl_le htop
    rcases hsub hl_lt with ⟨hrem_pos, hrem_le, hrem_above⟩
    set r' := s.rem s.lvl - 1; set rem' := Function.update s.rem s.lvl r'
    split_ifs with hunw hstay
    · set u := unwind s.zeroLvl rem' (m - (s.lvl + 1))
      refine ⟨unwind_lvl_le s.zeroLvl rem' _, fun hu_lt ↦ ?_⟩
      have hu_ge : s.lvl + 1 ≤ u.lvl := by
        have h1 : m - (m - (s.lvl + 1)) ≤ u.lvl := le_unwind_lvl s.zeroLvl rem' (by omega); omega
      rcases unwind_sublevel_props s.zeroLvl rem' hu_lt with ⟨hu_pos, _⟩
      dsimp only [rem'] at hu_pos
      rw [Function.update_of_ne (by omega : u.lvl ≠ s.lvl)] at hu_pos
      rw [unwind_rem]; dsimp only [rem']; rw [Function.update_of_ne (by omega : u.lvl ≠ s.lvl)]
      have hbound := hrem_above u.lvl (by omega) hu_lt
      refine ⟨hu_pos, le_trans hbound (Nat.sub_le _ 1), fun j hj1 hj2 ↦ ?_⟩
      rw [Function.update_of_ne (by omega : j ≠ s.lvl)]; exact hrem_above j (by omega) hj2
    · have hr'_ne : r' ≠ 0 := fun h ↦ hunw (Or.inr ⟨h, hstay⟩)
      refine ⟨hlvl_le, fun hl ↦ ?_⟩
      dsimp only [rem']; rw [Function.update_self]
      have hrem_le' : s.rem s.lvl ≤ p.N ⟨s.lvl, hl⟩ := hrem_le
      refine ⟨by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
      rw [Function.update_of_ne (ne_of_gt hj1)]; exact hrem_above j hj1 hj2
    · simp only [ValidSubState, MERCUSUMState.mk_lvl]
      refine ⟨by omega, fun hl ↦ ?_⟩
      have hidx : (⟨min (s.lvl - 1) (m - 1), by omega⟩ : Fin m) = ⟨s.lvl - 1, hl⟩ := by
        ext; simp; omega
      rw [Function.update_self, hidx]
      refine ⟨p.hN ⟨s.lvl - 1, hl⟩, le_rfl, fun j hj1 hj2 ↦ ?_⟩
      by_cases hjl : j = s.lvl
      · subst hjl; dsimp only [rem']
        rw [Function.update_of_ne (by omega : s.lvl ≠ s.lvl - 1), Function.update_self]; omega
      · dsimp only [rem']
        rw [Function.update_of_ne (by omega : j ≠ s.lvl - 1), Function.update_of_ne hjl]
        exact hrem_above j (by omega) hj2
  · dsimp only
    have hl_zero : s.lvl = 0 := by omega
    have hl_lt : s.lvl < m := by omega
    rcases hsub hl_lt with ⟨hrem_pos, hrem_le, hrem_above⟩
    set r' := s.rem 0 - 1; set rem' := Function.update s.rem 0 r'
    split_ifs with hunw0
    · set u := unwind s.zeroLvl rem' (m - 1)
      refine ⟨unwind_lvl_le s.zeroLvl rem' _, fun hu_lt ↦ ?_⟩
      have hu_ge : 1 ≤ u.lvl := by
        have h1 : m - (m - 1) ≤ u.lvl := le_unwind_lvl s.zeroLvl rem' (by omega); omega
      rcases unwind_sublevel_props s.zeroLvl rem' hu_lt with ⟨hu_pos, _⟩
      dsimp only [rem'] at hu_pos
      rw [Function.update_of_ne (by omega : u.lvl ≠ 0)] at hu_pos
      rw [unwind_rem]; dsimp only [rem']; rw [Function.update_of_ne (by omega : u.lvl ≠ 0)]
      have hbound := hrem_above u.lvl (by omega) hu_lt
      refine ⟨hu_pos, le_trans hbound (Nat.sub_le _ 1), fun j hj1 hj2 ↦ ?_⟩
      rw [Function.update_of_ne (by omega : j ≠ 0)]; exact hrem_above j (by omega) hj2
    · have hr'_ne : r' ≠ 0 := fun h ↦ hunw0 (Or.inr h)
      refine ⟨Nat.zero_le m, fun hl ↦ ?_⟩
      dsimp only [rem']; rw [Function.update_self]
      have hrem_le' : s.rem 0 ≤ p.N ⟨0, hl⟩ := by simpa [hl_zero] using hrem_le
      refine ⟨by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
      rw [Function.update_of_ne (by omega : j ≠ 0)]; exact hrem_above j (by omega) hj2

/-- Weighted remaining-step potential `Φ(s) = ∑_{l ∈ [s.lvl, m)} s.rem l * levelWeight p.N l`. -/
def sojournPotential {m : ℕ} (p : MERCUSUMParams m) (s : MERCUSUMState m) : ℕ :=
  ∑ l ∈ Finset.Ico s.lvl m, s.rem l * levelWeight p.N l

theorem sojournPotential_def {m : ℕ} (p : MERCUSUMParams m) (s : MERCUSUMState m) :
    sojournPotential p s = ∑ l ∈ Finset.Ico s.lvl m, s.rem l * levelWeight p.N l := by
  rw [sojournPotential]

@[simp]
theorem sojournPotential_eq_zero_of_lvl_eq_top {m : ℕ} (p : MERCUSUMParams m)
    {s : MERCUSUMState m} (hl : s.lvl = m) :
    sojournPotential p s = 0 := by simp [sojournPotential, hl]

private def upperCapTerm {m : ℕ} (N : Fin m → ℕ) (l : ℕ) : ℕ :=
  if h : l < m then (N ⟨l, h⟩ - 1) * levelWeight N l else 0

private theorem sum_telescoping_sojourn {m : ℕ} (N : Fin m → ℕ) (hN : ∀ k : Fin m, 1 ≤ N k) :
    ∀ {l₀ : ℕ} (_ : l₀ < m),
      sojournBound N l₀ + ∑ l ∈ Finset.Ico (l₀ + 1) m, upperCapTerm N l ≤
        sojournBound N (m - 1) := by
  intro l₀ hl₀
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m - 1 = l₀ + d := ⟨m - 1 - l₀, by omega⟩
  induction d generalizing l₀ with
  | zero => rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero, hd, add_zero]
  | succ d ih =>
    have hl₁ : l₀ + 1 < m := by omega
    have hsplit : Finset.Ico (l₀ + 1) m = insert (l₀ + 1) (Finset.Ico (l₀ + 2) m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hterm : upperCapTerm N (l₀ + 1) + (1 + sojournBound N l₀) = sojournBound N (l₀ + 1) := by
      simp only [upperCapTerm, hl₁, ↓reduceDIte, levelWeight_succ, Nat.sub_mul, one_mul,
        sojournBound_succ N l₀ hl₁]
      have h1 : 1 ≤ N ⟨l₀ + 1, hl₁⟩ := hN ⟨l₀ + 1, hl₁⟩
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))
    have hstep : sojournBound N l₀ + upperCapTerm N (l₀ + 1) ≤ sojournBound N (l₀ + 1) := by
      linarith
    calc
      sojournBound N l₀ + (upperCapTerm N (l₀ + 1) + ∑ l ∈ Finset.Ico (l₀ + 2) m, upperCapTerm N l)
        = (sojournBound N l₀ + upperCapTerm N (l₀ + 1)) +
            ∑ l ∈ Finset.Ico (l₀ + 2) m, upperCapTerm N l := by ring
      _ ≤ sojournBound N (l₀ + 1) + ∑ l ∈ Finset.Ico (l₀ + 2) m, upperCapTerm N l :=
          Nat.add_le_add_right hstep _
      _ ≤ sojournBound N (m - 1) := ih hl₁ (by omega)

theorem sojournPotential_le_sojournBound {m : ℕ} (p : MERCUSUMParams m)
    {s : MERCUSUMState m} (hs : ValidSubState p s) :
    sojournPotential p s ≤ sojournBound p.N (m - 1) := by
  rcases hs with ⟨hlvl_le, hsub⟩
  by_cases htop : s.lvl = m
  · rw [sojournPotential_eq_zero_of_lvl_eq_top p htop]; exact Nat.zero_le _
  · have hl_lt : s.lvl < m := lt_of_le_of_ne hlvl_le htop
    rcases hsub hl_lt with ⟨_, hrem_le, hrem_above⟩
    rw [sojournPotential_def]
    have hsplit : Finset.Ico s.lvl m = insert s.lvl (Finset.Ico (s.lvl + 1) m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hhead : s.rem s.lvl * levelWeight p.N s.lvl ≤ sojournBound p.N s.lvl :=
      (Nat.mul_le_mul_right _ hrem_le).trans_eq (mul_levelWeight_eq_sojournBound p.N hl_lt)
    have htail :
        ∑ l ∈ Finset.Ico (s.lvl + 1) m, s.rem l * levelWeight p.N l ≤
          ∑ l ∈ Finset.Ico (s.lvl + 1) m, upperCapTerm p.N l := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      simp only [Finset.mem_Ico] at hl
      simp only [upperCapTerm, hl.2, ↓reduceDIte]
      exact Nat.mul_le_mul_right _ (hrem_above l hl.1 hl.2)
    exact le_trans (Nat.add_le_add hhead htail) (sum_telescoping_sojourn p.N p.hN hl_lt)

theorem stepState_sojournPotential_lt {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hs : ValidSubState p s) (hl : s.lvl < m)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    ((stepState hm p llrFn s obs).lvl = m ∧ (stepState hm p llrFn s obs).stat = 0) ∨
      sojournPotential p (stepState hm p llrFn s obs) + 1 ≤ sojournPotential p s := by
  have hne_m : s.lvl ≠ m := ne_of_lt hl
  rcases hs.2 hl with ⟨hrem_pos, _, _⟩
  rw [stepState_def, stepAtLevel_def]
  split_ifs with htop hpos
  · exact False.elim (hne_m htop)
  · dsimp only
    set l := s.lvl; set r' := s.rem l - 1; set rem' := Function.update s.rem l r'
    split_ifs with hunw hstay
    · set u := unwind s.zeroLvl rem' (m - (l + 1))
      by_cases hutop : u.lvl = m
      · exact Or.inl ⟨hutop, unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl rem' (by omega) hutop⟩
      · right
        have hu_ge : l + 1 ≤ u.lvl := by
          have h1 : m - (m - (l + 1)) ≤ u.lvl := le_unwind_lvl s.zeroLvl rem' (by omega); omega
        rw [sojournPotential_def, sojournPotential_def, unwind_rem]
        have hsum_le :
            ∑ j ∈ Finset.Ico u.lvl m, rem' j * levelWeight p.N j ≤
              ∑ j ∈ Finset.Ico (l + 1) m, s.rem j * levelWeight p.N j := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hu_ge le_rfl)
            fun _ _ _ ↦ Nat.zero_le _).trans_eq ?_
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Ico] at hj; dsimp only [rem']
          rw [Function.update_of_ne (by omega : j ≠ l)]
        have hsplit : Finset.Ico l m = insert l (Finset.Ico (l + 1) m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hhead_pos := Nat.mul_pos hrem_pos (levelWeight_pos p.N l); omega
    · right
      rw [sojournPotential_def, sojournPotential_def]; dsimp only
      have hsplit : Finset.Ico l m = insert l (Finset.Ico (l + 1) m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [rem', Function.update_self]
      have htail :
          ∑ j ∈ Finset.Ico (l + 1) m, Function.update s.rem l r' j * levelWeight p.N j =
            ∑ j ∈ Finset.Ico (l + 1) m, s.rem j * levelWeight p.N j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj; rw [Function.update_of_ne (by omega : j ≠ l)]
      rw [htail]
      have hrem_eq : s.rem l = r' + 1 := by omega
      have hdiff : s.rem l * levelWeight p.N l = r' * levelWeight p.N l + levelWeight p.N l := by
        rw [hrem_eq, Nat.add_mul, one_mul]
      have hw_pos := levelWeight_pos p.N l; omega
    · right
      set iCur : Fin m := ⟨min (l - 1) (m - 1), by omega⟩
      set rem'' := Function.update rem' (l - 1) (p.N iCur)
      rw [sojournPotential_def, sojournPotential_def]; dsimp only
      have hsplit1 : Finset.Ico (l - 1) m = insert (l - 1) (Finset.Ico l m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hsplit2 : Finset.Ico l m = insert l (Finset.Ico (l + 1) m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_mem1 : l - 1 ∉ Finset.Ico l m := by simp; omega
      have hnot_mem2 : l ∉ Finset.Ico (l + 1) m := by simp [Finset.mem_Ico]
      rw [hsplit1, Finset.sum_insert hnot_mem1, hsplit2,
        Finset.sum_insert hnot_mem2, Finset.sum_insert hnot_mem2]
      have hrem_l1 : rem'' (l - 1) = p.N ⟨l - 1, by omega⟩ := by
        have hidx : iCur = ⟨l - 1, by omega⟩ := by ext; dsimp only [iCur]; omega
        simp [rem'', hidx]
      have hrem_l : rem'' l = r' := by
        simp [rem'', rem', Function.update_of_ne (by omega : l ≠ l - 1)]
      have htail :
          ∑ j ∈ Finset.Ico (l + 1) m, rem'' j * levelWeight p.N j =
            ∑ j ∈ Finset.Ico (l + 1) m, s.rem j * levelWeight p.N j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        simp [rem'', rem', Function.update_of_ne (by omega : j ≠ l - 1),
          Function.update_of_ne (by omega : j ≠ l)]
      rw [hrem_l1, hrem_l, htail, mul_levelWeight_eq_sojournBound p.N (by omega : l - 1 < m)]
      have hl_eq : l = (l - 1) + 1 := by omega
      have hw_eq : levelWeight p.N l = 1 + sojournBound p.N (l - 1) := by
        conv_lhs => rw [hl_eq]; rw [levelWeight_succ]
      have hrem_eq : s.rem l = r' + 1 := by omega
      exact le_of_eq (by rw [hrem_eq, hw_eq]; ring)
  · dsimp only
    have hl_zero : s.lvl = 0 := by omega
    set r' := s.rem 0 - 1; set rem' := Function.update s.rem 0 r'
    split_ifs with hunw0
    · set u := unwind s.zeroLvl rem' (m - 1)
      by_cases hutop : u.lvl = m
      · exact Or.inl ⟨hutop, unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl rem' (by omega) hutop⟩
      · right
        have hu_ge : 1 ≤ u.lvl := by
          have h1 : m - (m - 1) ≤ u.lvl := le_unwind_lvl s.zeroLvl rem' (by omega); omega
        rw [sojournPotential_def, sojournPotential_def, unwind_rem, hl_zero]
        have hsum_le :
            ∑ j ∈ Finset.Ico u.lvl m, rem' j * levelWeight p.N j ≤
              ∑ j ∈ Finset.Ico 1 m, s.rem j * levelWeight p.N j := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hu_ge le_rfl)
            fun _ _ _ ↦ Nat.zero_le _).trans_eq ?_
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Ico] at hj; dsimp only [rem']
          rw [Function.update_of_ne (by omega : j ≠ 0)]
        have hsplit : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico])]
        rw [hl_zero] at hrem_pos
        have hhead_pos := Nat.mul_pos hrem_pos (levelWeight_pos p.N 0); omega
    · right
      rw [sojournPotential_def, sojournPotential_def, hl_zero]; dsimp only [rem']
      have hsplit : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Function.update_self]
      have htail :
          ∑ j ∈ Finset.Ico 1 m, Function.update s.rem 0 r' j * levelWeight p.N j =
            ∑ j ∈ Finset.Ico 1 m, s.rem j * levelWeight p.N j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj; rw [Function.update_of_ne (by omega : j ≠ 0)]
      rw [htail]; rw [hl_zero] at hrem_pos; simp only [levelWeight_zero, mul_one]; omega

end SojournBoundProof

end Papers.arxiv_2610_16055
