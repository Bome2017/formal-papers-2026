module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.BilevelModel

import Mathlib.Tactic.Linarith

/-!
# Maximum Forbidden Attractor Length Verification IP (`arXiv:2604.01018`)

Formalizes the mixed-integer linear programming model and exact minimal-period soundness theorem
from Appendix D.2 of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel Integer Programming
Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`), which certifies the length
of a forbidden attractor of period at most `Tmax` admitted by any control of size at most
`targetSizeMax`.

## Main declarations

- **Verification IP variables, objective, and feasibility**: `MaxLengthVars`,
  `MaxLengthVars.IsBinary`, `maxLengthObj`, `IsMaxLengthFeasible`.
- **Indicator and subcycle-elimination characterizations**: `maxLengthVars_q_eq_ite`,
  `maxLengthVars_delta_eq_ite`.
- **Exact minimal-period soundness**: `isMaxLengthFeasible_exact_minimalPeriod`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Appendix D.2 (`\label{appendix:verification}`, lines 2126–2167):
  - Objective `\label{ip:max-forbidden-attractor-obj}` (line 2131): `maxLengthObj`.
  - Lower- and upper-level feasibility constraints (lines 2133–2137, including
    `\label{ip:max-forbidden-attractor}` and `\label{ip:max-forbidden-attractor-control-size}`),
    length-threshold indicator `\label{ip:max-forbidden-attractor-q-def}` (line 2139),
    state-difference linearization `\label{ip:max-forbidden-attractor-delta-lb}`–
    `\label{ip:max-forbidden-attractor-delta-ub}` (lines 2142–2148), subcycle elimination
    `\label{ip:max-forbidden-attractor-subcycle}` (lines 2150–2152), and binary variable domains
    `\label{ip:max-forbidden-attractor-domain}` (lines 2153–2156): `MaxLengthVars`,
    `MaxLengthVars.IsBinary`, `IsMaxLengthFeasible`.
  - Soundness direction of the exact minimal-period characterization (lines 2159–2166):
    `maxLengthVars_q_eq_ite`, `maxLengthVars_delta_eq_ite`,
    `isMaxLengthFeasible_exact_minimalPeriod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Verification IP Decision Variables, Objective, and Feasibility -/

section VariablesAndFeasibility

/-- Decision variables `(d, sol, q, delta)` of the maximum-forbidden-attractor-length
verification IP over CNF Boolean network `N` and maximum attractor length `Tmax`. -/
@[ext]
structure MaxLengthVars {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    (N : CNFBooleanNetwork Gene) (Tmax : ℕ) where
  /-- Control decision vector `d_j^k` over controllable genes `j ∈ N.ctrl`. -/
  d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ
  /-- Embedded lower-level decision variables `(x, y, w, p)`. -/
  sol : LLPVars N Tmax
  /-- Length-exceedance indicators `q_t` (`t : Fin (Tmax - 1)` corresponds to 1-based `t + 1`). -/
  q : Fin (Tmax - 1) → ℝ
  /-- State-difference indicators `δ_{i,t}` comparing gene `i` at time `t` against time `0`. -/
  delta : Gene → Fin Tmax → ℝ

namespace MaxLengthVars

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene] {N : CNFBooleanNetwork Gene} {Tmax : ℕ}

/-- Binary domain constraint requiring all variables of `v` (`d`, `sol`, `q`, `delta`) to lie in
`{0, 1}`. -/
def IsBinary (v : MaxLengthVars N Tmax) : Prop :=
  IsBinaryControl v.d ∧ v.sol.IsBinary ∧ (∀ t, Optimization.IsBinary (v.q t)) ∧
    (∀ i t, Optimization.IsBinary (v.delta i t))

lemma isBinary_def (v : MaxLengthVars N Tmax) :
    v.IsBinary = (IsBinaryControl v.d ∧ v.sol.IsBinary ∧ (∀ t, Optimization.IsBinary (v.q t)) ∧
      (∀ i t, Optimization.IsBinary (v.delta i t))) := rfl

@[simp, grind =]
lemma isBinary_iff {v : MaxLengthVars N Tmax} :
    v.IsBinary ↔ IsBinaryControl v.d ∧ v.sol.IsBinary ∧ (∀ t, Optimization.IsBinary (v.q t)) ∧
      (∀ i t, Optimization.IsBinary (v.delta i t)) := Iff.rfl

/-- Control variables of a binary `MaxLengthVars` satisfy `IsBinaryControl`. -/
lemma IsBinary.d {v : MaxLengthVars N Tmax} (h : v.IsBinary) : IsBinaryControl v.d := h.1

/-- Embedded LLP variables of a binary `MaxLengthVars` satisfy `LLPVars.IsBinary`. -/
lemma IsBinary.sol {v : MaxLengthVars N Tmax} (h : v.IsBinary) : v.sol.IsBinary := h.2.1

/-- Length-exceedance indicators `v.q t` of a binary `MaxLengthVars` are binary. -/
lemma IsBinary.q {v : MaxLengthVars N Tmax} (h : v.IsBinary) (t : Fin (Tmax - 1)) :
    Optimization.IsBinary (v.q t) := h.2.2.1 t

/-- State-difference indicators `v.delta i t` of a binary `MaxLengthVars` are binary. -/
lemma IsBinary.delta {v : MaxLengthVars N Tmax} (h : v.IsBinary) (i : Gene) (t : Fin Tmax) :
    Optimization.IsBinary (v.delta i t) := h.2.2.2 i t

end MaxLengthVars

/-- Objective value `∑ t, (t.val + 1) * v.sol.w t` of the verification IP. -/
def maxLengthObj {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (v : MaxLengthVars N Tmax) : ℝ :=
  ∑ t : Fin Tmax, ((t.val : ℝ) + 1) * v.sol.w t

lemma maxLengthObj_def {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (v : MaxLengthVars N Tmax) :
    maxLengthObj v = ∑ t : Fin Tmax, ((t.val : ℝ) + 1) * v.sol.w t := rfl

@[simp, grind =]
lemma maxLengthObj_apply {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (v : MaxLengthVars N Tmax) :
    maxLengthObj v = ∑ t : Fin Tmax, ((t.val : ℝ) + 1) * v.sol.w t := rfl

/-- Feasibility of `v` for the maximum-forbidden-attractor-length verification IP over `N` with
maximum attractor length `Tmax` and upper bound `targetSizeMax` on control size. -/
def IsMaxLengthFeasible {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    (N : CNFBooleanNetwork Gene) (Tmax targetSizeMax : ℕ) (v : MaxLengthVars N Tmax) : Prop :=
  IsLLPFeasible N Tmax v.d v.sol ∧
    IsControl v.d ∧
    v.sol.p = 0 ∧
    controlSize v.d ≤ (targetSizeMax : ℝ) ∧
    (∀ t : Fin (Tmax - 1), v.q t = ∑ r : Fin Tmax, if t.val < r.val then v.sol.w r else 0) ∧
    (∀ i (t : Fin Tmax),
      v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ≤ v.delta i t ∧
        v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ - v.sol.x i t ≤ v.delta i t) ∧
    (∀ i (t : Fin Tmax),
      v.delta i t ≤ v.sol.x i t + v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ∧
        v.delta i t ≤ 2 - v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩) ∧
    (∀ (t : Fin Tmax) (ht : 0 < t.val),
      v.q ⟨t.val - 1, by omega⟩ ≤ ∑ i : Gene, v.delta i t) ∧
    v.IsBinary

lemma isMaxLengthFeasible_def {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    (N : CNFBooleanNetwork Gene) (Tmax targetSizeMax : ℕ) (v : MaxLengthVars N Tmax) :
    IsMaxLengthFeasible N Tmax targetSizeMax v =
      (IsLLPFeasible N Tmax v.d v.sol ∧
        IsControl v.d ∧
        v.sol.p = 0 ∧
        controlSize v.d ≤ (targetSizeMax : ℝ) ∧
        (∀ t : Fin (Tmax - 1), v.q t = ∑ r : Fin Tmax, if t.val < r.val then v.sol.w r else 0) ∧
        (∀ i (t : Fin Tmax),
          v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ≤ v.delta i t ∧
            v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ - v.sol.x i t ≤ v.delta i t) ∧
        (∀ i (t : Fin Tmax),
          v.delta i t ≤ v.sol.x i t + v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ∧
            v.delta i t ≤ 2 - v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩) ∧
        (∀ (t : Fin Tmax) (ht : 0 < t.val),
          v.q ⟨t.val - 1, by omega⟩ ≤ ∑ i : Gene, v.delta i t) ∧
        v.IsBinary) := rfl

@[simp, grind =]
lemma isMaxLengthFeasible_iff {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax targetSizeMax : ℕ} {v : MaxLengthVars N Tmax} :
    IsMaxLengthFeasible N Tmax targetSizeMax v ↔
      IsLLPFeasible N Tmax v.d v.sol ∧
        IsControl v.d ∧
        v.sol.p = 0 ∧
        controlSize v.d ≤ (targetSizeMax : ℝ) ∧
        (∀ t : Fin (Tmax - 1), v.q t = ∑ r : Fin Tmax, if t.val < r.val then v.sol.w r else 0) ∧
        (∀ i (t : Fin Tmax),
          v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ≤ v.delta i t ∧
            v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ - v.sol.x i t ≤ v.delta i t) ∧
        (∀ i (t : Fin Tmax),
          v.delta i t ≤ v.sol.x i t + v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ∧
            v.delta i t ≤ 2 - v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩) ∧
        (∀ (t : Fin Tmax) (ht : 0 < t.val),
          v.q ⟨t.val - 1, by omega⟩ ≤ ∑ i : Gene, v.delta i t) ∧
        v.IsBinary := Iff.rfl

section Projections

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
  {N : CNFBooleanNetwork Gene} {Tmax targetSizeMax : ℕ} {v : MaxLengthVars N Tmax}

/-- Embedded LLP feasibility projection from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.llp (h : IsMaxLengthFeasible N Tmax targetSizeMax v) :
    IsLLPFeasible N Tmax v.d v.sol := h.1

/-- Control validity projection from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.ctrl (h : IsMaxLengthFeasible N Tmax targetSizeMax v) :
    IsControl v.d := h.2.1

/-- Forbidden-attractor condition `v.sol.p = 0` from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.p_eq_zero (h : IsMaxLengthFeasible N Tmax targetSizeMax v) :
    v.sol.p = 0 := h.2.2.1

/-- Control-size upper bound `controlSize v.d ≤ targetSizeMax` from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.controlSize_le (h : IsMaxLengthFeasible N Tmax targetSizeMax v) :
    controlSize v.d ≤ (targetSizeMax : ℝ) := h.2.2.2.1

/-- Length-exceedance indicator definition from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.q_eq (h : IsMaxLengthFeasible N Tmax targetSizeMax v)
    (t : Fin (Tmax - 1)) :
    v.q t = ∑ r : Fin Tmax, if t.val < r.val then v.sol.w r else 0 := h.2.2.2.2.1 t

/-- Lower bounds on `v.delta i t` from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.delta_lb (h : IsMaxLengthFeasible N Tmax targetSizeMax v)
    (i : Gene) (t : Fin Tmax) :
    v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ≤ v.delta i t ∧
      v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ - v.sol.x i t ≤ v.delta i t :=
  h.2.2.2.2.2.1 i t

/-- Upper bounds on `v.delta i t` from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.delta_ub (h : IsMaxLengthFeasible N Tmax targetSizeMax v)
    (i : Gene) (t : Fin Tmax) :
    v.delta i t ≤ v.sol.x i t + v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ∧
      v.delta i t ≤ 2 - v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ :=
  h.2.2.2.2.2.2.1 i t

/-- Subcycle-elimination inequality from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.subcycle (h : IsMaxLengthFeasible N Tmax targetSizeMax v)
    (t : Fin Tmax) (ht : 0 < t.val) :
    v.q ⟨t.val - 1, by omega⟩ ≤ ∑ i : Gene, v.delta i t := h.2.2.2.2.2.2.2.1 t ht

/-- Binary variable domain projection from `IsMaxLengthFeasible`. -/
lemma IsMaxLengthFeasible.isBinary (h : IsMaxLengthFeasible N Tmax targetSizeMax v) :
    v.IsBinary := h.2.2.2.2.2.2.2.2

end Projections

end VariablesAndFeasibility

/-! ### Exact Indicator Characterizations and Soundness -/

section Soundness

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

private lemma unique_w_eq_zero_of_ne {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {sol : LLPVars N Tmax} (hbin : sol.IsBinary) (hsum : ∑ t : Fin Tmax, sol.w t = 1)
    (hwrap : ∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
      sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t)
    {T : Fin Tmax} (hT : sol.w T = 1) :
    ∀ r ≠ T, sol.w r = 0 := by
  obtain ⟨T', ⟨_, hT'0, _⟩, _⟩ :=
    (llp_w_sum_and_wrap_iff hbin.w (fun c t ↦ (hbin.y c t).mem_Icc)).mp ⟨hsum, hwrap⟩
  have hTT' : T = T' := by
    by_contra hne
    linarith [hT'0 T hne, hT]
  intro r hr
  exact hT'0 r (hTT' ▸ hr)

/-- If `v` is feasible for the verification IP and selects length `T.val + 1` via `v.sol.w T = 1`,
then `v.q t = 1` if `t.val < T.val` and `0` otherwise. -/
theorem maxLengthVars_q_eq_ite {N : CNFBooleanNetwork Gene} {Tmax targetSizeMax : ℕ}
    {v : MaxLengthVars N Tmax} (hv : IsMaxLengthFeasible N Tmax targetSizeMax v)
    {T : Fin Tmax} (hT : v.sol.w T = 1) :
    ∀ t : Fin (Tmax - 1), v.q t = if t.val < T.val then 1 else 0 := by
  have hw0 := unique_w_eq_zero_of_ne hv.llp.isBinary hv.llp.base.2.2.2.2.2.1
    hv.llp.base.2.2.2.2.2.2.1 hT
  intro t
  rw [hv.q_eq t, Finset.sum_eq_single T]
  · simp [hT]
  · intro r _ hr
    simp [hw0 r hr]
  · intro hmem
    exact absurd (Finset.mem_univ T) hmem

private lemma ite_delta_eq_and_bounds {a b d : ℝ} (ha : Optimization.IsBinary a)
    (hb : Optimization.IsBinary b) (hlb : a - b ≤ d ∧ b - a ≤ d)
    (hub : d ≤ a + b ∧ d ≤ 2 - a - b) :
    d = if decide (a = 1) = decide (b = 1) then 0 else 1 := by
  rcases (Optimization.isBinary_iff _).mp ha with rfl | rfl <;>
    rcases (Optimization.isBinary_iff _).mp hb with rfl | rfl
  · simp only [zero_ne_one, decide_false, ↓reduceIte]; linarith
  · simp only [zero_ne_one, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [decide_true, zero_ne_one, decide_false, Bool.true_eq_false, ↓reduceIte]; linarith
  · simp only [decide_true, ↓reduceIte]; linarith

/-- For any feasible verification IP solution `v`, `v.delta i t` equals `0` if gene `i` agrees at
times `t` and `0` and `1` otherwise. -/
theorem maxLengthVars_delta_eq_ite {N : CNFBooleanNetwork Gene} {Tmax targetSizeMax : ℕ}
    {v : MaxLengthVars N Tmax} (hv : IsMaxLengthFeasible N Tmax targetSizeMax v) :
    ∀ i (t : Fin Tmax),
      v.delta i t =
        if v.sol.stateAt t i = v.sol.stateAt ⟨0, Nat.zero_lt_of_lt t.isLt⟩ i then 0 else 1 := by
  intro i t
  rw [LLPVars.stateAt_apply, LLPVars.stateAt_apply]
  exact ite_delta_eq_and_bounds (hv.isBinary.sol.x i t)
    (hv.isBinary.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩) (hv.delta_lb i t) (hv.delta_ub i t)

/-- Soundness of the verification IP: if `v` is feasible and selects `v.sol.w T = 1`, then the
initial state `v.sol.stateAt ⟨0, _⟩` is periodic under `N.toBooleanNetwork.controlledUpdate v.d`
with exact minimal period `T.val + 1`, its attractor orbit contains a state violating the phenotype,
and `maxLengthObj v = T.val + 1`. -/
theorem isMaxLengthFeasible_exact_minimalPeriod {N : CNFBooleanNetwork Gene}
    {Tmax targetSizeMax : ℕ} {v : MaxLengthVars N Tmax}
    (hv : IsMaxLengthFeasible N Tmax targetSizeMax v) {T : Fin Tmax} (hT : v.sol.w T = 1) :
    v.sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩ ∈
        Function.periodicPts (N.toBooleanNetwork.controlledUpdate v.d) ∧
      Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate v.d)
          (v.sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩) = T.val + 1 ∧
      (∃ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate v.d)
          (v.sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩),
        N.toBooleanNetwork.phenotype y = false) ∧
      maxLengthObj v = (T.val : ℝ) + 1 := by
  set g := N.toBooleanNetwork.controlledUpdate v.d
  let t₀ : Fin Tmax := ⟨0, Nat.zero_lt_of_lt T.isLt⟩
  let x₀ := v.sol.stateAt t₀
  obtain ⟨T', _, hT'0, h0, _, hiter, _, hrep⟩ := isLLPFeasible_periodic_cycle hv.ctrl hv.llp
  have hTT' : T' = T := by
    by_contra hne
    linarith [hT'0 T (Ne.symm hne), hT]
  rw [hTT'] at hT'0 h0 hiter hrep
  have hx₀_iter : ∀ t : Fin Tmax, v.sol.stateAt t = (g^[t.val]) x₀ := fun t ↦ by
    rw [hiter t, Function.iterate_succ_apply]
    exact congrArg (g^[t.val]) h0.symm
  have hper_x₀ : Function.IsPeriodicPt g (T.val + 1) x₀ := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      ← hx₀_iter T]
    exact h0.symm
  have hx₀_per : x₀ ∈ Function.periodicPts g := ⟨T.val + 1, Nat.succ_pos T.val, hper_x₀⟩
  have hmin_le : Function.minimalPeriod g x₀ ≤ T.val + 1 :=
    Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos T.val) hper_x₀
  have hmin_eq : Function.minimalPeriod g x₀ = T.val + 1 := by
    refine le_antisymm hmin_le ?_
    by_contra hlt
    push Not at hlt
    set m := Function.minimalPeriod g x₀
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx₀_per
    let tm : Fin Tmax := ⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hlt) T.isLt⟩
    have hq1 : v.q ⟨tm.val - 1, by omega⟩ = 1 := by
      rw [maxLengthVars_q_eq_ite hv hT]
      have hltT : (⟨tm.val - 1, by omega⟩ : Fin (Tmax - 1)).val < T.val := by
        change m - 1 < T.val; omega
      simp [hltT]
    have hsub := hv.subcycle tm hm_pos
    have hstate_eq : v.sol.stateAt tm = v.sol.stateAt ⟨0, Nat.zero_lt_of_lt tm.isLt⟩ := by
      rw [hx₀_iter tm, hx₀_iter ⟨0, Nat.zero_lt_of_lt tm.isLt⟩]
      change (g^[m]) x₀ = (g^[0]) x₀
      rw [Function.iterate_zero_apply, Function.iterate_minimalPeriod]
    have hsum0 : ∑ i : Gene, v.delta i tm = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [maxLengthVars_delta_eq_ite hv i tm, congrFun hstate_eq i]
    linarith
  have hforb : ∃ y ∈ attractorOrbit g x₀, N.toBooleanNetwork.phenotype y = false := by
    have hp_iff := (llp_ph_iff hv.llp.isBinary).mp
      ⟨hv.llp.base.2.2.2.2.2.2.2.1, hv.llp.base.2.2.2.2.2.2.2.2.1⟩
    have hnot_all : ¬ ∀ t : Fin Tmax, v.sol.stateAt t N.phenGene = true := fun hall ↦ by
      linarith [hp_iff.mpr hall, hv.p_eq_zero]
    push Not at hnot_all
    obtain ⟨t, ht⟩ := hnot_all
    let r : Fin Tmax := ⟨t.val % (T.val + 1),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos T.val)) T.isLt⟩
    have hz_mem : (g^[r.val]) x₀ ∈ attractorOrbit g x₀ := iterate_mem_attractorOrbit hx₀_per r.val
    have hz_eq : (g^[r.val]) x₀ = v.sol.stateAt t := by
      rw [← hx₀_iter r, ← hrep t]
    have hnot_phenGene : ¬ ∀ y ∈ attractorOrbit g x₀, y N.phenGene = true := fun hall ↦
      ht (by rw [← hz_eq]; exact hall _ hz_mem)
    have hnot_phen : ¬ ∀ y ∈ attractorOrbit g x₀, N.toBooleanNetwork.phenotype y = true :=
      fun hall ↦ hnot_phenGene
        ((forall_phenGene_eq_true_iff_forall_phenotype_eq_true N v.d hx₀_per).mpr hall)
    push Not at hnot_phen
    obtain ⟨y, hy_mem, hy_ne⟩ := hnot_phen
    exact ⟨y, hy_mem, Bool.eq_false_iff.mpr hy_ne⟩
  have hobj : maxLengthObj v = (T.val : ℝ) + 1 := by
    rw [maxLengthObj_apply, Finset.sum_eq_single T]
    · rw [hT, mul_one]
    · intro t _ ht
      rw [hT'0 t ht, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ T) hmem
  exact ⟨hx₀_per, hmin_eq, hforb, hobj⟩

end Soundness

end Papers.arxiv_2604_01018
