module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.Defs
public import Papers.arxiv_2607_22088.GrowthStep
public import Papers.arxiv_2607_22088.MaintainingGrowing
public import Mathlib.Probability.Martingale.Basic
import Papers.arxiv_2607_22088.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step 2 Growth Phase: Algorithm, Potential Supermartingale, and Growth Bound (`arXiv:2607.22088`)

Formalizes the four-type algorithmic growth process, its potential function `W_k`, and
Propositions `prop:success_prob`, `prop:success_result`, and `proposition:second_step`
(`main.tex:707-828`) of `arXiv:2607.22088`.

## Main definitions

* `Papers.arxiv_2607_22088.Step2Action`: the five mutually exclusive outcomes at each step
  (Types I–IV and Failure, `main.tex:719-729`).
* `Papers.arxiv_2607_22088.Step2State` and `Papers.arxiv_2607_22088.step2State`: tracked
  state `(alive, N_k, λ_k, W_k, W̃_k, S_I, S_IV)` from `k₀ = ⌊ε n⌋` to `k₁ = ⌊(1 - ε) n⌋`.
* `Papers.arxiv_2607_22088.step2Succeeds`: event that the algorithm completes all `k₁ - k₀`
  steps without failure and achieves `W_{k₁} ≤ ε' n / 2` (`main.tex:745-749`).

## Main results

* `Papers.arxiv_2607_22088.step2_success_prob`: `Pr(step2Succeeds) ≥ 1 - exp(-c ε' n)`
  (`prop:success_prob`, `main.tex:740-742`).
* `Papers.arxiv_2607_22088.step2_success_result`: `step2Succeeds → E_{k₁, 1, n^{(1/2-α)n}}`
  (`prop:success_result`, `main.tex:801-803`).
* `Papers.arxiv_2607_22088.prop_second_step`: `Pr(E_{k₁, 1, n^{(1/2-α)n}}) ≥ 1 - exp(-c ε' n)`
  (`proposition:second_step`, `main.tex:822-828`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-! ### Finite-trace state machine for Step 2 (`main.tex:710-738`) -/

/-- Outcome of a single row exposure `k → k + 1` in the Step 2 growth algorithm
(`main.tex:719-729`). -/
inductive Step2Action : Type
  | typeI
  | typeII
  | typeIII
  | typeIV
  | fail
  deriving DecidableEq

instance instFintypeStep2Action : Fintype Step2Action where
  elems := {.typeI, .typeII, .typeIII, .typeIV, .fail}
  complete a := by cases a <;> simp

instance instMeasurableSpaceStep2Action : MeasurableSpace Step2Action := ⊤

instance instMeasurableSingletonClassStep2Action : MeasurableSingletonClass Step2Action :=
  ⟨fun _ ↦ trivial⟩

/-- Tracked state of the Step 2 algorithm (`main.tex:712-738`), including the drifted potential
`Wtilde` used to sharpen the supermartingale tail exponent to `Ω(ε² n)`. -/
@[ext]
structure Step2State where
  /-- Whether the algorithm has survived all steps so far without failing maintenance. -/
  alive : Bool
  /-- Tracked heavy-minor count threshold `N_k`. -/
  N : ℝ
  /-- Tracked permanent magnitude threshold `λ_k`. -/
  lam : ℝ
  /-- Paper potential function `W_k` (`eq:potential_Wk`, `main.tex:736`). -/
  W : ℝ
  /-- Shifted potential `W̃_k = W_k + (ε / 4) * (# alive steps)` with nonpositive drift. -/
  Wtilde : ℝ
  /-- Cumulative count `S_I` of Type I steps. -/
  countI : ℕ
  /-- Cumulative count `S_IV` of Type IV steps. -/
  countIV : ℕ

/-- Initial state at `k₀ = ⌊ε n⌋` (`N_{k₀} = 1`, `λ_{k₀} = 1`, `W_{k₀} = 0`). -/
def step2InitState (alive0 : Bool) : Step2State where
  alive := alive0
  N := 1
  lam := 1
  W := 0
  Wtilde := 0
  countI := 0
  countIV := 0

/-- Deterministic state update for one action (`main.tex:720-738`). -/
def step2ApplyAction (n : ℕ) (ε ε' : ℝ) (s : Step2State) (a : Step2Action) : Step2State :=
  if !s.alive then s
  else
    match a with
    | .typeI =>
      { alive := true
        N := (n : ℝ) ^ ε' * s.N
        lam := s.lam
        W := s.W + (1 - ε / 2) - 3
        Wtilde := s.Wtilde + (1 - ε / 2) - 3 + ε / 4
        countI := s.countI + 1
        countIV := s.countIV }
    | .typeII =>
      { alive := true
        N := ε * s.N / 6
        lam := s.lam
        W := s.W + (1 - ε / 2)
        Wtilde := s.Wtilde + (1 - ε / 2) + ε / 4
        countI := s.countI
        countIV := s.countIV }
    | .typeIII =>
      { alive := true
        N := ε * s.N / 6
        lam := s.lam
        W := s.W + (1 - ε / 2)
        Wtilde := s.Wtilde + (1 - ε / 2) + ε / 4
        countI := s.countI
        countIV := s.countIV }
    | .typeIV =>
      { alive := true
        N := ε * s.N / 4
        lam := (n : ℝ) ^ ((1 : ℝ) / 2 - ε') * s.lam
        W := s.W + (1 - ε / 2) - 1
        Wtilde := s.Wtilde + (1 - ε / 2) - 1 + ε / 4
        countI := s.countI
        countIV := s.countIV + 1 }
    | .fail =>
      { alive := false
        N := s.N
        lam := s.lam
        W := s.W + (1 - ε / 2)
        Wtilde := s.Wtilde + (1 - ε / 2) + ε / 4
        countI := s.countI
        countIV := s.countIV }

/-- Classify the transition at row `k → k + 1` given the current state `s` and the `(k + 1) × n`
prefix matrix `M₁` (`main.tex:719-729`). -/
def step2Classify (n k : ℕ) (ε ε' : ℝ) (s : Step2State)
    (M₁ : Matrix (Fin (k + 1)) (Fin n) ℂ) : Step2Action := by
  classical
  let M₀ : Matrix (Fin k) (Fin n) ℂ := prefixMatrix k (Nat.le_succ k) M₁
  exact
    if !s.alive then .fail
    else if M₀ ∈ eventEPrimePrefix n k s.N s.lam ε ε' then
      if M₁ ∈ eventEPrefix n (k + 1) ((n : ℝ) ^ ε' * s.N) s.lam then .typeI
      else if M₁ ∈ eventEPrefix n (k + 1) (ε * s.N / 6) s.lam then .typeII
      else .fail
    else
      if M₁ ∈ eventEPrefix n (k + 1) (ε * s.N / 4) ((n : ℝ) ^ ((1 : ℝ) / 2 - ε') * s.lam) then
        .typeIV
      else if M₁ ∈ eventEPrefix n (k + 1) (ε * s.N / 6) s.lam then .typeIII
      else .fail

/-- Run the Step 2 algorithm for `t` steps starting from `k₀ = ⌊ε n⌋`, returning both the
trace of actions and the resulting state. When `k₀ + t > n`, subsequent steps freeze. -/
def step2TraceState (n : ℕ) (ε ε' : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (t : ℕ) → Step2State
  | 0 => by
    classical
    exact step2InitState <|
      if hk₀ : Nat.floor (ε * n) ≤ n then
        decide (M ∈ eventE n (Nat.floor (ε * n)) hk₀ 1 1)
      else false
  | t + 1 =>
    let s := step2TraceState n ε ε' M t
    if hk : Nat.floor (ε * n) + t + 1 ≤ n then
      let a := step2Classify n (Nat.floor (ε * n) + t) ε ε' s
        (prefixMatrix (Nat.floor (ε * n) + t + 1) hk M)
      step2ApplyAction n ε ε' s a
    else s

/-- Convenience alias for the Step 2 state at step `t`. -/
abbrev step2State (n : ℕ) (ε ε' : ℝ) (t : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Step2State :=
  step2TraceState n ε ε' M t

/-- Number of steps `m := k₁ - k₀ = ⌊(1 - ε) n⌋ - ⌊ε n⌋` in Step 2. -/
def step2Steps (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((1 - ε) * n) - Nat.floor (ε * n)

/-- The algorithm succeeds if (I) all `k₁ - k₀` steps complete without failure (`alive = true`)
and (II) `W_{k₁} ≤ ε' n / 2` (`main.tex:745-749`). -/
def step2Succeeds (n : ℕ) (ε ε' : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | (step2State n ε ε' (step2Steps n ε) M).alive = true ∧
       (step2State n ε ε' (step2Steps n ε) M).W ≤ ε' * (n : ℝ) / 2}

/-! ### Invariants of `step2State` -/

/-- State computed purely from an initial `Bool` and a finite list of `t` actions. -/
def stateOfTrace (n : ℕ) (ε ε' : ℝ) (alive0 : Bool) : List Step2Action → Step2State
  | [] => step2InitState alive0
  | a :: rest => step2ApplyAction n ε ε' (stateOfTrace n ε ε' alive0 rest) a

/-- Finite trace `Bool × (Fin t → Step2Action)` extracted from the first `k₀ + t` rows of `M`. -/
def step2Trace (n : ℕ) (ε ε' : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (t : ℕ) → Bool × List Step2Action
  | 0 => by
    classical
    exact (if hk₀ : Nat.floor (ε * n) ≤ n then
        decide (M ∈ eventE n (Nat.floor (ε * n)) hk₀ 1 1)
      else false, [])
  | t + 1 =>
    let tr := step2Trace n ε ε' M t
    let s := stateOfTrace n ε ε' tr.1 tr.2
    if hk : Nat.floor (ε * n) + t + 1 ≤ n then
      let a := step2Classify n (Nat.floor (ε * n) + t) ε ε' s
        (prefixMatrix (Nat.floor (ε * n) + t + 1) hk M)
      (tr.1, a :: tr.2)
    else tr

theorem stateOfTrace_step2Trace (n : ℕ) (ε ε' : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) :
    stateOfTrace n ε ε' (step2Trace n ε ε' M t).1 (step2Trace n ε ε' M t).2 =
      step2State n ε ε' t M := by
  induction t with
  | zero =>
    simp [step2Trace, step2TraceState, stateOfTrace]
  | succ t ih =>
    simp only [step2Trace, step2TraceState]
    split_ifs with hk
    · simp only [stateOfTrace, ih]
    · exact ih

/-- Prefix-matrix version of `step2Trace` (depends only on the first `k₀ + t` rows). -/
def step2TracePrefix (n : ℕ) (ε ε' : ℝ) :
    (t : ℕ) → Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ → Bool × List Step2Action
  | 0, M₀ => by
    classical
    exact (decide (M₀ ∈ eventEPrefix n (Nat.floor (ε * n)) 1 1), [])
  | t + 1, M₁ =>
    let M₀ : Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ :=
      prefixMatrix (Nat.floor (ε * n) + t) (Nat.le_succ _) M₁
    let tr := step2TracePrefix n ε ε' t M₀
    let s := stateOfTrace n ε ε' tr.1 tr.2
    let a := step2Classify n (Nat.floor (ε * n) + t) ε ε' s M₁
    (tr.1, a :: tr.2)

theorem step2Trace_eq_prefix {n : ℕ} {ε ε' : ℝ} {t : ℕ}
    (ht : Nat.floor (ε * n) + t ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    step2Trace n ε ε' M t =
      step2TracePrefix n ε ε' t (prefixMatrix (Nat.floor (ε * n) + t) ht M) := by
  induction t with
  | zero =>
    have hk₀ : Nat.floor (ε * n) ≤ n := by simpa using ht
    simp only [step2Trace, step2TracePrefix, dite_eq_left hk₀]
    congr 1
    simp [eventE_eq_preimage_prefix]
  | succ t ih =>
    have ht' : Nat.floor (ε * n) + t ≤ n := Nat.le_of_succ_le ht
    have ht1 : Nat.floor (ε * n) + t + 1 ≤ n := by omega
    simp only [step2Trace, dite_eq_left ht1, step2TracePrefix]
    have hpm : prefixMatrix (Nat.floor (ε * n) + t) (Nat.le_succ _)
        (prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M) =
        prefixMatrix (Nat.floor (ε * n) + t) ht' M := by
      ext i j; simp [prefixMatrix_apply]
    have hpm' : prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M =
        prefixMatrix (Nat.floor (ε * n) + (t + 1)) ht M := by
      ext i j; simp [prefixMatrix_apply]
    rw [ih ht', ← hpm, hpm']

/-- `step2State` invariant: while `alive = true`, `N > 0`, `lam > 0`, `M ∈ eventE (k₀ + t) N lam`,
and the exact potential/counter/growth identities hold. -/
theorem step2State_invariants {n : ℕ} {ε ε' : ℝ} (hε : 0 < ε) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) (ht : Nat.floor (ε * n) + t ≤ n) :
    let s := step2State n ε ε' t M
    s.alive = true →
      0 < s.N ∧ 0 < s.lam ∧
      M ∈ eventE n (Nat.floor (ε * n) + t) ht s.N s.lam ∧
      s.W = (t : ℝ) * (1 - ε / 2) - 3 * (s.countI : ℝ) - (s.countIV : ℝ) ∧
      s.Wtilde = s.W + (ε / 4) * (t : ℝ) ∧
      s.countI ≤ t ∧
      ((n : ℝ) ^ ε') ^ s.countI * (ε / 6) ^ (t - s.countI) ≤ s.N ∧
      ((n : ℝ) ^ ((1 : ℝ) / 2 - ε')) ^ s.countIV ≤ s.lam := by
  induction t with
  | zero =>
    intro s halive
    have hk₀ : Nat.floor (ε * n) ≤ n := by simpa using ht
    have hinit : s = step2InitState
        (by classical exact decide (M ∈ eventE n (Nat.floor (ε * n)) hk₀ 1 1)) := by
      simp [s, step2TraceState, dite_eq_left hk₀]
    rw [hinit] at halive ⊢
    simp only [step2InitState] at halive ⊢
    have hmem : M ∈ eventE n (Nat.floor (ε * n)) hk₀ 1 1 := by
      classical exact of_decide_eq_true halive
    refine ⟨zero_lt_one, zero_lt_one, by simpa using hmem, by ring, by ring, le_rfl, by simp,
      by simp⟩
  | succ t ih =>
    intro s halive
    have ht' : Nat.floor (ε * n) + t ≤ n := Nat.le_of_succ_le ht
    have ht1 : Nat.floor (ε * n) + t + 1 ≤ n := by omega
    let sPrev := step2State n ε ε' t M
    let a := step2Classify n (Nat.floor (ε * n) + t) ε ε' sPrev
      (prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M)
    have hs_eq : s = step2ApplyAction n ε ε' sPrev a := by
      simp only [s, sPrev, a, step2State, step2TraceState, dite_eq_left ht1]
    have hprev_alive : sPrev.alive = true := by
      by_contra hfalse
      have hbf : sPrev.alive = false := Bool.eq_false_iff.mpr hfalse
      rw [hs_eq] at halive
      simp [step2ApplyAction, hbf] at halive
    obtain ⟨hN, hlam, hmem, hW, hWt, hcnt, hNlb, hlamlb⟩ := ih ht' hprev_alive
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_pos : 0 < (n : ℝ) ^ ε' := Real.rpow_pos_of_pos hn_pos _
    have hpow2_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2 - ε') := Real.rpow_pos_of_pos hn_pos _
    have ha_ne_fail : a ≠ .fail := by
      intro hfail
      rw [hs_eq, hfail] at halive
      simp [step2ApplyAction, hprev_alive] at halive
    have ha_def : a = step2Classify n (Nat.floor (ε * n) + t) ε ε' sPrev
        (prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M) := rfl
    cases ha : a with
    | fail => exact (ha_ne_fail ha).elim
    | typeI =>
      have hsI : s = Step2State.mk true ((n : ℝ) ^ ε' * sPrev.N) sPrev.lam
          (sPrev.W + (1 - ε / 2) - 3) (sPrev.Wtilde + (1 - ε / 2) - 3 + ε / 4)
          (sPrev.countI + 1) sPrev.countIV := by
        rw [hs_eq, ha]; simp [step2ApplyAction, hprev_alive]
      have hM1 : prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M ∈
          eventEPrefix n (Nat.floor (ε * n) + t + 1) ((n : ℝ) ^ ε' * sPrev.N) sPrev.lam := by
        classical
        unfold step2Classify at ha_def; rw [ha, hprev_alive] at ha_def
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha_def
        split_ifs at ha_def with _ h2 _ _ _; exact h2
      rw [hsI]; dsimp only
      refine ⟨mul_pos hpow_pos hN, hlam, by rwa [eventE_eq_preimage_prefix],
        by push_cast; linarith, by push_cast; linarith, by dsimp only [sPrev] at hcnt ⊢; omega,
        ?_, hlamlb⟩
      have hsub : t + 1 - (sPrev.countI + 1) = t - sPrev.countI := by
        dsimp only [sPrev] at hcnt ⊢; omega
      rw [hsub, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hNlb hpow_pos.le
    | typeII =>
      have hsII : s = Step2State.mk true (ε * sPrev.N / 6) sPrev.lam
          (sPrev.W + (1 - ε / 2)) (sPrev.Wtilde + (1 - ε / 2) + ε / 4)
          sPrev.countI sPrev.countIV := by
        rw [hs_eq, ha]; simp [step2ApplyAction, hprev_alive]
      have hM1 : prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M ∈
          eventEPrefix n (Nat.floor (ε * n) + t + 1) (ε * sPrev.N / 6) sPrev.lam := by
        classical
        unfold step2Classify at ha_def; rw [ha, hprev_alive] at ha_def
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha_def
        split_ifs at ha_def with _ _ h3 _ _; exact h3
      rw [hsII]; dsimp only
      refine ⟨by positivity, hlam, by rwa [eventE_eq_preimage_prefix],
        by push_cast; linarith, by push_cast; linarith, by dsimp only [sPrev] at hcnt ⊢; omega,
        ?_, hlamlb⟩
      have hsub : t + 1 - sPrev.countI = (t - sPrev.countI) + 1 := by
        dsimp only [sPrev] at hcnt ⊢; omega
      rw [hsub, pow_succ, ← mul_assoc]
      calc ((n : ℝ) ^ ε') ^ sPrev.countI * (ε / 6) ^ (t - sPrev.countI) * (ε / 6)
          ≤ sPrev.N * (ε / 6) := mul_le_mul_of_nonneg_right hNlb (by positivity)
        _ = ε * sPrev.N / 6 := by ring
    | typeIII =>
      have hsIII : s = Step2State.mk true (ε * sPrev.N / 6) sPrev.lam
          (sPrev.W + (1 - ε / 2)) (sPrev.Wtilde + (1 - ε / 2) + ε / 4)
          sPrev.countI sPrev.countIV := by
        rw [hs_eq, ha]; simp [step2ApplyAction, hprev_alive]
      have hM1 : prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M ∈
          eventEPrefix n (Nat.floor (ε * n) + t + 1) (ε * sPrev.N / 6) sPrev.lam := by
        classical
        unfold step2Classify at ha_def; rw [ha, hprev_alive] at ha_def
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha_def
        split_ifs at ha_def with _ _ _ _ h5; exact h5
      rw [hsIII]; dsimp only
      refine ⟨by positivity, hlam, by rwa [eventE_eq_preimage_prefix],
        by push_cast; linarith, by push_cast; linarith, by dsimp only [sPrev] at hcnt ⊢; omega,
        ?_, hlamlb⟩
      have hsub : t + 1 - sPrev.countI = (t - sPrev.countI) + 1 := by
        dsimp only [sPrev] at hcnt ⊢; omega
      rw [hsub, pow_succ, ← mul_assoc]
      calc ((n : ℝ) ^ ε') ^ sPrev.countI * (ε / 6) ^ (t - sPrev.countI) * (ε / 6)
          ≤ sPrev.N * (ε / 6) := mul_le_mul_of_nonneg_right hNlb (by positivity)
        _ = ε * sPrev.N / 6 := by ring
    | typeIV =>
      have hsIV : s = Step2State.mk true (ε * sPrev.N / 4)
          ((n : ℝ) ^ ((1 : ℝ) / 2 - ε') * sPrev.lam)
          (sPrev.W + (1 - ε / 2) - 1) (sPrev.Wtilde + (1 - ε / 2) - 1 + ε / 4)
          sPrev.countI (sPrev.countIV + 1) := by
        rw [hs_eq, ha]; simp [step2ApplyAction, hprev_alive]
      have hM1 : prefixMatrix (Nat.floor (ε * n) + t + 1) ht1 M ∈
          eventEPrefix n (Nat.floor (ε * n) + t + 1) (ε * sPrev.N / 4)
            ((n : ℝ) ^ ((1 : ℝ) / 2 - ε') * sPrev.lam) := by
        classical
        unfold step2Classify at ha_def; rw [ha, hprev_alive] at ha_def
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha_def
        split_ifs at ha_def with _ _ _ h4 _; exact h4
      rw [hsIV]; dsimp only
      refine ⟨by positivity, mul_pos hpow2_pos hlam, by rwa [eventE_eq_preimage_prefix],
        by push_cast; linarith, by push_cast; linarith, by dsimp only [sPrev] at hcnt ⊢; omega,
        ?_, by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hlamlb hpow2_pos.le⟩
      have hsub : t + 1 - sPrev.countI = (t - sPrev.countI) + 1 := by
        dsimp only [sPrev] at hcnt ⊢; omega
      rw [hsub, pow_succ, ← mul_assoc]
      calc ((n : ℝ) ^ ε') ^ sPrev.countI * (ε / 6) ^ (t - sPrev.countI) * (ε / 6)
          ≤ sPrev.N * (ε / 6) := mul_le_mul_of_nonneg_right hNlb (by positivity)
        _ ≤ sPrev.N * (ε / 4) := by nlinarith
        _ = ε * sPrev.N / 4 := by ring

private theorem abs_step2ApplyAction_Wtilde_sub_le {n : ℕ} {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (s : Step2State) (a : Step2Action) :
    |(step2ApplyAction n ε ε' s a).Wtilde - s.Wtilde| ≤ 4 := by
  unfold step2ApplyAction
  cases hal : s.alive with
  | false => simp
  | true =>
    cases a <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      rw [abs_le] <;> constructor <;> linarith

/-- Bounded increment of `Wtilde`: `|Wtilde_{t+1} - Wtilde_t| ≤ 4` for `0 < ε ≤ 1`. -/
theorem abs_step2State_Wtilde_sub_le {n : ℕ} {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) :
    |(step2State n ε ε' (t + 1) M).Wtilde - (step2State n ε ε' t M).Wtilde| ≤ 4 := by
  simp only [step2State, step2TraceState]
  split_ifs with hk
  · exact abs_step2ApplyAction_Wtilde_sub_le hε0 hε1 _ _
  · simp

/-! ### Row-exposure filtration and measurability of `step2Trace` -/

/-- The row-exposure filtration `ℱ_t := comap (prefixMatrix (min (k₀ + t) n))` on `n × n`
matrices (`main.tex:762-765`). -/
def rowFiltration (n : ℕ) (k₀ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ)) where
  seq t := MeasurableSpace.comap
    (prefixMatrix (min (k₀ + t) n) (Nat.min_le_right _ _)) inferInstance
  mono' := by
    intro i j hij
    have hle : min (k₀ + i) n ≤ min (k₀ + j) n := by omega
    have hcomp : prefixMatrix (m := n) (n := n) (min (k₀ + i) n) (Nat.min_le_right _ _) =
        prefixMatrix (min (k₀ + i) n) hle ∘
          prefixMatrix (min (k₀ + j) n) (Nat.min_le_right _ _) := by
      funext M; exact (prefixMatrix_prefixMatrix hle (Nat.min_le_right _ _) M).symm
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_prefixMatrix _ hle).comap_le
  le' t := (measurable_prefixMatrix (min (k₀ + t) n) (Nat.min_le_right _ _)).comap_le

private theorem measurable_step2Classify (n k : ℕ) (ε ε' : ℝ) (s : Step2State) :
    Measurable (step2Classify n k ε ε' s) := by
  classical
  unfold step2Classify
  have hP : MeasurableSet {M₁ : Matrix (Fin (k + 1)) (Fin n) ℂ |
      prefixMatrix k (Nat.le_succ k) M₁ ∈ eventEPrimePrefix n k s.N s.lam ε ε'} :=
    (measurableSet_eventEPrimePrefix n k s.N s.lam ε ε').preimage
      (measurable_prefixMatrix k (Nat.le_succ k))
  refine Measurable.ite (MeasurableSet.const _) measurable_const ?_
  refine Measurable.ite hP ?_ ?_
  · exact Measurable.ite (measurableSet_eventEPrefix _ _ _ _) measurable_const
      (Measurable.ite (measurableSet_eventEPrefix _ _ _ _) measurable_const measurable_const)
  · exact Measurable.ite (measurableSet_eventEPrefix _ _ _ _) measurable_const
      (Measurable.ite (measurableSet_eventEPrefix _ _ _ _) measurable_const measurable_const)

/-- Measurability of each fiber `{M₀ | step2TracePrefix t M₀ = tr}`. -/
theorem measurableSet_step2TracePrefix_eq (n : ℕ) (ε ε' : ℝ) (t : ℕ)
    (tr : Bool × List Step2Action) :
    MeasurableSet {M₀ : Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ |
      step2TracePrefix n ε ε' t M₀ = tr} := by
  induction t generalizing tr with
  | zero =>
    rcases tr with ⟨b, l⟩
    cases l with
    | cons a rest =>
      have hempty : {M₀ : Matrix (Fin (Nat.floor (ε * n) + 0)) (Fin n) ℂ |
          step2TracePrefix n ε ε' 0 M₀ = (b, a :: rest)} = ∅ := by
        ext M₀; simp [step2TracePrefix]
      rw [hempty]; exact MeasurableSet.empty
    | nil =>
      cases b with
      | true =>
        have heq : {M₀ : Matrix (Fin (Nat.floor (ε * n) + 0)) (Fin n) ℂ |
            step2TracePrefix n ε ε' 0 M₀ = (true, [])} =
            eventEPrefix n (Nat.floor (ε * n)) 1 1 := by
          ext M₀; classical simp [step2TracePrefix]
        rw [heq]; exact measurableSet_eventEPrefix n (Nat.floor (ε * n)) 1 1
      | false =>
        have heq : {M₀ : Matrix (Fin (Nat.floor (ε * n) + 0)) (Fin n) ℂ |
            step2TracePrefix n ε ε' 0 M₀ = (false, [])} =
            (eventEPrefix n (Nat.floor (ε * n)) 1 1)ᶜ := by
          ext M₀; classical simp [step2TracePrefix]
        rw [heq]; exact (measurableSet_eventEPrefix n (Nat.floor (ε * n)) 1 1).compl
  | succ t ih =>
    rcases tr with ⟨b, l⟩
    cases l with
    | nil =>
      have hempty : {M₁ : Matrix (Fin (Nat.floor (ε * n) + (t + 1))) (Fin n) ℂ |
          step2TracePrefix n ε ε' (t + 1) M₁ = (b, [])} = ∅ := by
        ext M₁; simp [step2TracePrefix]
      rw [hempty]; exact MeasurableSet.empty
    | cons a rest =>
      have heq : {M₁ : Matrix (Fin (Nat.floor (ε * n) + (t + 1))) (Fin n) ℂ |
          step2TracePrefix n ε ε' (t + 1) M₁ = (b, a :: rest)} =
          (prefixMatrix (Nat.floor (ε * n) + t) (Nat.le_succ _) ⁻¹'
            {M₀ | step2TracePrefix n ε ε' t M₀ = (b, rest)}) ∩
          {M₁ | step2Classify n (Nat.floor (ε * n) + t) ε ε'
            (stateOfTrace n ε ε' b rest) M₁ = a} := by
        ext M₁
        simp only [step2TracePrefix, Prod.mk.injEq, List.cons.injEq, Set.mem_ofPred_eq,
          Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨hb, ha, hrest⟩
          refine ⟨Prod.ext hb hrest, ?_⟩
          rwa [hb, hrest] at ha
        · rintro ⟨htr, ha⟩
          have hb := congrArg Prod.fst htr
          have hrest := congrArg Prod.snd htr
          refine ⟨hb, ?_, hrest⟩
          rwa [hb, hrest]
      rw [heq]
      exact ((ih (b, rest)).preimage (measurable_prefixMatrix _ (Nat.le_succ _))).inter
        ((measurable_step2Classify n (Nat.floor (ε * n) + t) ε ε'
          (stateOfTrace n ε ε' b rest)) (measurableSet_singleton a))

/-- There are only finitely many traces of length `t`: every `step2TracePrefix t M₀` lies in
a finite `Finset` of `Bool × List Step2Action`. -/
def allTraces : (t : ℕ) → Finset (Bool × List Step2Action)
  | 0 => {(true, []), (false, [])}
  | t + 1 => (allTraces t).biUnion fun tr ↦
      (Finset.univ : Finset Step2Action).image fun a ↦ (tr.1, a :: tr.2)

theorem step2TracePrefix_mem_allTraces (n : ℕ) (ε ε' : ℝ) (t : ℕ)
    (M₀ : Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ) :
    step2TracePrefix n ε ε' t M₀ ∈ allTraces t := by
  induction t with
  | zero =>
    classical
    simp only [step2TracePrefix, allTraces, Finset.mem_insert, Finset.mem_singleton]
    cases decide (M₀ ∈ eventEPrefix n (Nat.floor (ε * n)) 1 1) <;> simp
  | succ t ih =>
    simp only [step2TracePrefix, allTraces, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨step2TracePrefix n ε ε' t (prefixMatrix (Nat.floor (ε * n) + t) (Nat.le_succ _) M₀),
      ih _, _, rfl⟩

/-- Any function of `step2State n ε ε' t` is strongly measurable with respect to `rowFiltration`
and bounded (hence integrable). -/
theorem stronglyMeasurable_step2State_Wtilde (n : ℕ) (ε ε' : ℝ) (t : ℕ) :
    StronglyMeasurable[rowFiltration n (Nat.floor (ε * n)) t]
      (fun M ↦ (step2State n ε ε' t M).Wtilde) := by
  -- Factor through the finite set of possible traces at step `t₀ = min t (n - k₀)`.
  have hmeas_trace : ∀ (u : ℕ) (hu : Nat.floor (ε * n) + u ≤ n),
      Measurable[rowFiltration n (Nat.floor (ε * n)) u]
        (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (step2State n ε ε' u M).Wtilde) := by
    intro u hu
    have hmin : min (Nat.floor (ε * n) + u) n = Nat.floor (ε * n) + u := Nat.min_eq_left hu
    -- Express as a finite sum of indicator functions over `allTraces u`.
    have hsum : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (step2State n ε ε' u M).Wtilde) =
        fun M ↦ ∑ tr ∈ allTraces u,
          (prefixMatrix (Nat.floor (ε * n) + u) hu ⁻¹'
            {M₀ | step2TracePrefix n ε ε' u M₀ = tr}).indicator
            (fun _ ↦ (stateOfTrace n ε ε' tr.1 tr.2).Wtilde) M := by
      funext M
      rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix hu]
      set tr₀ := step2TracePrefix n ε ε' u (prefixMatrix (Nat.floor (ε * n) + u) hu M)
      rw [Finset.sum_eq_single tr₀]
      · simp [Set.indicator_of_mem, tr₀]
      · intro tr _ hne
        simp [Set.indicator_of_notMem, tr₀, Ne.symm hne]
      · intro hnot
        exact (hnot (step2TracePrefix_mem_allTraces n ε ε' u _)).elim
    rw [hsum]
    refine Finset.measurable_sum _ fun tr _ ↦ ?_
    refine measurable_const.indicator ?_
    have hpre_meas : MeasurableSet[rowFiltration n (Nat.floor (ε * n)) u]
        (prefixMatrix (Nat.floor (ε * n) + u) hu ⁻¹'
          {M₀ | step2TracePrefix n ε ε' u M₀ = tr}) := by
      refine ⟨{M₀ | step2TracePrefix n ε ε' u (Matrix.of fun i j ↦
          M₀ ⟨i.val, by omega⟩ j) = tr}, ?_, ?_⟩
      · exact (measurableSet_step2TracePrefix_eq n ε ε' u tr).preimage
          ((continuous_matrix fun i j ↦ (continuous_apply j).comp
            (continuous_apply (⟨i.val, by omega⟩ :
              Fin (min (Nat.floor (ε * n) + u) n)))).measurable)
      · ext M
        have hmat : (Matrix.of fun (i : Fin (Nat.floor (ε * n) + u)) (j : Fin n) ↦
            prefixMatrix (min (Nat.floor (ε * n) + u) n) (Nat.min_le_right _ _) M
              ⟨i.val, by omega⟩ j) = prefixMatrix (Nat.floor (ε * n) + u) hu M := by
          ext i j; simp [prefixMatrix_apply]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmat]
    exact hpre_meas
  by_cases ht : Nat.floor (ε * n) + t ≤ n
  · exact (hmeas_trace t ht).stronglyMeasurable
  · -- When `k₀ + t > n`, `step2State` has frozen at the last valid step (or `0` if `k₀ > n`).
    by_cases hk₀ : Nat.floor (ε * n) ≤ n
    · have hfreeze : ∀ s ≥ n - Nat.floor (ε * n),
          step2State n ε ε' s = step2State n ε ε' (n - Nat.floor (ε * n)) := by
        intro s hs
        induction s with
        | zero =>
          have : n - Nat.floor (ε * n) = 0 := by omega
          rw [this]
        | succ s ih =>
          by_cases hgt : n - Nat.floor (ε * n) ≤ s
          · funext M
            have hnot : ¬ (Nat.floor (ε * n) + s + 1 ≤ n) := by omega
            simp only [step2TraceState, dite_eq_right hnot]
            exact congrFun (ih hgt) M
          · have heq : s + 1 = n - Nat.floor (ε * n) := by omega
            rw [heq]
      rw [hfreeze t (by omega)]
      exact ((hmeas_trace (n - Nat.floor (ε * n)) (by omega)).stronglyMeasurable).mono
        ((rowFiltration n (Nat.floor (ε * n))).mono (by omega))
    · have hconst : ∀ s, step2State n ε ε' s = fun _ ↦ step2InitState false := by
        intro s
        induction s with
        | zero => funext M; simp [step2TraceState, dite_eq_right hk₀]
        | succ s ih =>
          funext M
          have hnot : ¬ (Nat.floor (ε * n) + s + 1 ≤ n) := by omega
          simp only [step2TraceState, dite_eq_right hnot]
          exact congrFun ih M
      rw [hconst t]
      exact stronglyMeasurable_const

theorem integrable_step2State_Wtilde {n : ℕ} {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ) :
    Integrable (fun M ↦ (step2State n ε ε' t M).Wtilde) (ginibreComplex n n) := by
  have hbdd : ∀ M, |(step2State n ε ε' t M).Wtilde| ≤ 4 * (t : ℝ) := by
    intro M
    induction t with
    | zero =>
      simp [step2TraceState, step2InitState]
    | succ t ih =>
      have hstep := abs_step2State_Wtilde_sub_le (ε' := ε') hε0 hε1 M t
      have htri : |(step2State n ε ε' (t + 1) M).Wtilde| ≤
          |(step2State n ε ε' (t + 1) M).Wtilde - (step2State n ε ε' t M).Wtilde| +
          |(step2State n ε ε' t M).Wtilde| := by
        simpa using abs_add_le ((step2State n ε ε' (t + 1) M).Wtilde -
          (step2State n ε ε' t M).Wtilde) (step2State n ε ε' t M).Wtilde
      push_cast
      linarith
  refine (integrable_const (4 * (t : ℝ))).mono'
    ((stronglyMeasurable_step2State_Wtilde n ε ε' t).mono
      ((rowFiltration n (Nat.floor (ε * n))).le t)).aestronglyMeasurable
    (ae_of_all _ fun M ↦ by simpa [Real.norm_eq_abs] using hbdd M)

/-! ### Supermartingale property of `Wtilde` and Condition I failure bound -/

private theorem step2TracePrefix_length (n : ℕ) (ε ε' : ℝ) (t : ℕ)
    (M₀ : Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ) :
    (step2TracePrefix n ε ε' t M₀).2.length = t := by
  induction t with
  | zero => simp [step2TracePrefix]
  | succ t ih => simp [step2TracePrefix, ih]

private theorem abs_stateOfTrace_Wtilde_le {n : ℕ} {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (b : Bool) (l : List Step2Action) :
    |(stateOfTrace n ε ε' b l).Wtilde| ≤ 4 * (l.length : ℝ) := by
  induction l with
  | nil => simp [stateOfTrace, step2InitState]
  | cons a rest ih =>
    simp only [stateOfTrace, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep := abs_step2ApplyAction_Wtilde_sub_le (n := n) (ε' := ε') hε0 hε1
      (stateOfTrace n ε ε' b rest) a
    have htri : |(step2ApplyAction n ε ε' (stateOfTrace n ε ε' b rest) a).Wtilde| ≤
        |(step2ApplyAction n ε ε' (stateOfTrace n ε ε' b rest) a).Wtilde -
          (stateOfTrace n ε ε' b rest).Wtilde| + |(stateOfTrace n ε ε' b rest).Wtilde| := by
      simpa using abs_add_le
        ((step2ApplyAction n ε ε' (stateOfTrace n ε ε' b rest) a).Wtilde -
          (stateOfTrace n ε ε' b rest).Wtilde) (stateOfTrace n ε ε' b rest).Wtilde
    linarith

private theorem measurable_step2TracePrefix_Wtilde (n : ℕ) (ε ε' : ℝ) (t : ℕ) :
    Measurable fun M₀ : Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ ↦
      let tr := step2TracePrefix n ε ε' t M₀
      (stateOfTrace n ε ε' tr.1 tr.2).Wtilde := by
  have hsum : (fun M₀ : Matrix (Fin (Nat.floor (ε * n) + t)) (Fin n) ℂ ↦
      let tr := step2TracePrefix n ε ε' t M₀
      (stateOfTrace n ε ε' tr.1 tr.2).Wtilde) =
      fun M₀ ↦ ∑ tr ∈ allTraces t,
        {M₀' | step2TracePrefix n ε ε' t M₀' = tr}.indicator
          (fun _ ↦ (stateOfTrace n ε ε' tr.1 tr.2).Wtilde) M₀ := by
    funext M₀
    set tr₀ := step2TracePrefix n ε ε' t M₀
    rw [Finset.sum_eq_single tr₀]
    · simp [Set.indicator_of_mem, tr₀]
    · intro tr _ hne
      simp [Set.indicator_of_notMem, tr₀, Ne.symm hne]
    · intro hnot
      exact (hnot (step2TracePrefix_mem_allTraces n ε ε' t M₀)).elim
  rw [hsum]
  exact Finset.measurable_sum _ fun tr _ ↦
    measurable_const.indicator (measurableSet_step2TracePrefix_eq n ε ε' t tr)

/-- Supermartingale property of `Wtilde` (`main.tex:762-792`): under the growth thresholds
`1 ≤ growthK`, `2 n^{1 - 2 ε'} / growthK ≤ n^{-ε' / 4}`, and `n^{-ε' / 4} ≤ ε / 4`, we have
`𝔼[Wtilde_{t+1} | ℱ_t] ≤ Wtilde_t` for every `t < k₁ - k₀`. -/
theorem supermartingale_step2_Wtilde {n : ℕ} {ε ε' : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hn : 1 ≤ n)
    (hK1 : 1 ≤ growthK n ε ε')
    (hthresh : 2 * (n : ℝ) ^ (1 - 2 * ε') / (growthK n ε ε' : ℝ) ≤ (n : ℝ) ^ (-ε' / 4))
    (hdrift : (n : ℝ) ^ (-ε' / 4) ≤ ε / 4)
    (t : ℕ) (ht : t < step2Steps n ε) :
    (ginibreComplex n n)[fun M ↦ (step2State n ε ε' (t + 1) M).Wtilde |
        rowFiltration n (Nat.floor (ε * n)) t] ≤ᵐ[ginibreComplex n n]
      fun M ↦ (step2State n ε ε' t M).Wtilde := by
  let k₀ : ℕ := Nat.floor (ε * n)
  let k₁ : ℕ := Nat.floor ((1 - ε) * n)
  let k : ℕ := k₀ + t
  have hk₁_le : k₁ ≤ n := floor_mul_le_self (by linarith) n
  have hk_lt_k₁ : k < k₁ := by
    have : t < k₁ - k₀ := ht
    omega
  have hk_succ : k + 1 ≤ n := by omega
  have hk_le : k ≤ n := Nat.le_of_succ_le hk_succ
  have hkε : (k : ℝ) ≤ (1 - ε) * n := by
    have hk_le_k₁ : (k : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk_lt_k₁.le
    exact hk_le_k₁.trans (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
  -- Verify `∫ M in S, Wtilde(t+1) M ≤ ∫ M in S, Wtilde(t) M` for every `ℱ_t`-measurable set `S`.
  have hsetInt : ∀ S : Set (Matrix (Fin n) (Fin n) ℂ),
      MeasurableSet[rowFiltration n k₀ t] S →
      ∫ M in S, (step2State n ε ε' (t + 1) M).Wtilde ∂ginibreComplex n n ≤
        ∫ M in S, (step2State n ε ε' t M).Wtilde ∂ginibreComplex n n := by
    intro S hS
    rcases hS with ⟨S₀_raw, hS₀_meas_raw, rfl⟩
    let S₀ : Set (Matrix (Fin k) (Fin n) ℂ) :=
      (fun M₀ : Matrix (Fin k) (Fin n) ℂ ↦ Matrix.of fun i j ↦ M₀ ⟨i.val, by omega⟩ j) ⁻¹' S₀_raw
    have hS₀_meas : MeasurableSet S₀ :=
      hS₀_meas_raw.preimage ((continuous_matrix fun i j ↦
        (continuous_apply j).comp (continuous_apply (⟨i.val, by omega⟩ : Fin k))).measurable)
    have hpre_eq :
        prefixMatrix (min (k₀ + t) n) (Nat.min_le_right _ _) ⁻¹' S₀_raw =
          prefixMatrix k hk_le ⁻¹' S₀ := by
      ext M
      have hmat : (Matrix.of fun (i : Fin (min (k₀ + t) n)) (j : Fin n) ↦
          prefixMatrix k hk_le M ⟨i.val, by omega⟩ j) =
          prefixMatrix (min (k₀ + t) n) (Nat.min_le_right _ _) M := by
        ext i j; simp [prefixMatrix_apply]
      simp only [S₀, Set.mem_preimage, hmat]
    rw [hpre_eq]
    let f₀ : Matrix (Fin k) (Fin n) ℂ → ℝ := fun M₀ ↦
      let tr := step2TracePrefix n ε ε' t M₀
      (stateOfTrace n ε ε' tr.1 tr.2).Wtilde
    let f₁ : Matrix (Fin (k + 1)) (Fin n) ℂ → ℝ := fun M₁ ↦
      let tr := step2TracePrefix n ε ε' (t + 1) M₁
      (stateOfTrace n ε ε' tr.1 tr.2).Wtilde
    have hf₀_meas : Measurable f₀ := measurable_step2TracePrefix_Wtilde n ε ε' t
    have hf₁_meas : Measurable f₁ := measurable_step2TracePrefix_Wtilde n ε ε' (t + 1)
    have hf₀_bdd : ∀ M₀, |f₀ M₀| ≤ 4 * (t : ℝ) := fun M₀ ↦ by
      simpa [f₀, step2TracePrefix_length] using
        abs_stateOfTrace_Wtilde_le hε0 (by linarith) (step2TracePrefix n ε ε' t M₀).1
          (step2TracePrefix n ε ε' t M₀).2
    have hf₁_bdd : ∀ M₁, |f₁ M₁| ≤ 4 * ((t + 1 : ℕ) : ℝ) := fun M₁ ↦ by
      simpa [f₁, step2TracePrefix_length] using
        abs_stateOfTrace_Wtilde_le hε0 (by linarith) (step2TracePrefix n ε ε' (t + 1) M₁).1
          (step2TracePrefix n ε ε' (t + 1) M₁).2
    have hf₀_eq : ∀ M, (step2State n ε ε' t M).Wtilde = f₀ (prefixMatrix k hk_le M) := fun M ↦ by
      rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix hk_le]
    have hf₁_eq : ∀ M, (step2State n ε ε' (t + 1) M).Wtilde =
        f₁ (prefixMatrix (k + 1) hk_succ M) := fun M ↦ by
      rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix hk_succ]; rfl
    simp_rw [hf₀_eq, hf₁_eq]
    -- Show `f₁ (appendRow M₀ x)` integrates over `x ~ rowVector n` to `≤ f₀ M₀` for EVERY `M₀`.
    have hpoint : ∀ M₀ : Matrix (Fin k) (Fin n) ℂ,
        ∫ x, f₁ (appendRow M₀ x) ∂rowVector n ≤ f₀ M₀ := by
      intro M₀
      let tr := step2TracePrefix n ε ε' t M₀
      let s := stateOfTrace n ε ε' tr.1 tr.2
      have htr_next : ∀ x : Fin n → ℂ,
          f₁ (appendRow M₀ x) =
            (step2ApplyAction n ε ε' s (step2Classify n k ε ε' s (appendRow M₀ x))).Wtilde := by
        intro x
        simp only [f₁, step2TracePrefix, prefixMatrix_appendRow, stateOfTrace, tr, s]; rfl
      simp_rw [htr_next]
      change ∫ x, (step2ApplyAction n ε ε' s
        (step2Classify n k ε ε' s (appendRow M₀ x))).Wtilde ∂rowVector n ≤ s.Wtilde
      cases hal : s.alive with
      | false =>
        simp [step2ApplyAction, hal]
      | true =>
        let M_ext : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
          if hi : i.val < k then M₀ ⟨i.val, hi⟩ j else 0
        have hpref : prefixMatrix k hk_le M_ext = M₀ := by
          ext i j; simp [prefixMatrix_apply, M_ext, i.isLt]
        have hs_ext : step2State n ε ε' t M_ext = s := by
          rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix hk_le, hpref]
        obtain ⟨hN_pos, hlam_pos, hmem_ext, _, _, _, _, _⟩ :=
          step2State_invariants hε0 hn M_ext t hk_le (by rwa [hs_ext])
        rw [hs_ext] at hN_pos hlam_pos hmem_ext
        have hM₀_mem : M₀ ∈ eventEPrefix n k s.N s.lam := by
          rw [eventE_eq_preimage_prefix, Set.mem_preimage, hpref] at hmem_ext
          exact hmem_ext
        by_cases hprime : M₀ ∈ eventEPrimePrefix n k s.N s.lam ε ε'
        · let A₁ : Set (Fin n → ℂ) :=
            {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) ((n : ℝ) ^ ε' * s.N) s.lam}
          have hA₁_meas : MeasurableSet A₁ :=
            (measurableSet_eventEPrefix n (k + 1) _ _).preimage
              (measurable_appendRow.comp (measurable_const.prodMk measurable_id))
          have hval : ∀ x : Fin n → ℂ,
              (step2ApplyAction n ε ε' s (step2Classify n k ε ε' s (appendRow M₀ x))).Wtilde =
                s.Wtilde + (1 - ε / 4) - 3 * A₁.indicator (fun _ ↦ (1 : ℝ)) x := by
            intro x
            classical
            unfold step2Classify
            simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              prefixMatrix_appendRow, hprime]
            by_cases hx1 : appendRow M₀ x ∈ eventEPrefix n (k + 1) ((n : ℝ) ^ ε' * s.N) s.lam
            · have hxA : x ∈ A₁ := hx1
              simp only [ite_eq_left hx1, step2ApplyAction, hal, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, Set.indicator_of_mem hxA, mul_one]
              ring
            · have hxA : x ∉ A₁ := hx1
              simp only [ite_eq_right hx1, Set.indicator_of_notMem hxA, mul_zero, sub_zero]
              by_cases hx2 : appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * s.N / 6) s.lam
              · simp only [ite_eq_left hx2, step2ApplyAction, hal, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]; ring
              · simp only [ite_eq_right hx2, step2ApplyAction, hal, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]; ring
          simp_rw [hval]
          have hint1 : Integrable (fun _ : Fin n → ℂ ↦ s.Wtilde + (1 - ε / 4)) (rowVector n) :=
            integrable_const _
          have hint2 : Integrable (fun x ↦ 3 * A₁.indicator (fun _ ↦ (1 : ℝ)) x) (rowVector n) :=
            ((integrable_const (1 : ℝ)).indicator hA₁_meas).const_mul 3
          rw [integral_sub hint1 hint2, integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_indicator hA₁_meas, setIntegral_const, smul_eq_mul,
            mul_one]
          have hprob := growing_many_large_minors_row_prime hk_succ hε0 hN_pos hK1 hprime
          linarith
        · have hdouble : M₀ ∈ eventEDoublePrimePrefix n k s.N s.lam ε ε' :=
            mem_eventEDoublePrimePrefix_iff.mpr ⟨hM₀_mem, hprime⟩
          let A₄ : Set (Fin n → ℂ) :=
            {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * s.N / 4)
              ((n : ℝ) ^ ((1 : ℝ) / 2 - ε') * s.lam)}
          have hA₄_meas : MeasurableSet A₄ :=
            (measurableSet_eventEPrefix n (k + 1) _ _).preimage
              (measurable_appendRow.comp (measurable_const.prodMk measurable_id))
          have hval : ∀ x : Fin n → ℂ,
              (step2ApplyAction n ε ε' s (step2Classify n k ε ε' s (appendRow M₀ x))).Wtilde =
                s.Wtilde + (1 - ε / 4) - A₄.indicator (fun _ ↦ (1 : ℝ)) x := by
            intro x
            classical
            unfold step2Classify
            simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              prefixMatrix_appendRow, hprime]
            by_cases hx4 : appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * s.N / 4)
                ((n : ℝ) ^ ((1 : ℝ) / 2 - ε') * s.lam)
            · have hxA : x ∈ A₄ := hx4
              simp only [ite_eq_left hx4, step2ApplyAction, hal, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, Set.indicator_of_mem hxA]
              ring
            · have hxA : x ∉ A₄ := hx4
              simp only [ite_eq_right hx4, Set.indicator_of_notMem hxA, sub_zero]
              by_cases hx2 : appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * s.N / 6) s.lam
              · simp only [ite_eq_left hx2, step2ApplyAction, hal, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]; ring
              · simp only [ite_eq_right hx2, step2ApplyAction, hal, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]; ring
          simp_rw [hval]
          have hint1 : Integrable (fun _ : Fin n → ℂ ↦ s.Wtilde + (1 - ε / 4)) (rowVector n) :=
            integrable_const _
          have hint2 : Integrable (A₄.indicator (fun _ ↦ (1 : ℝ))) (rowVector n) :=
            (integrable_const (1 : ℝ)).indicator hA₄_meas
          rw [integral_sub hint1 hint2, integral_const, probReal_univ, one_smul,
            integral_indicator hA₄_meas, setIntegral_const, smul_eq_mul, mul_one]
          have hprob := growing_many_large_minors_row_doublePrime hk_succ hε0 hkε hN_pos hlam_pos
            hK1 hthresh hdouble
          linarith
    -- Transport both set integrals via `measurePreserving_prefixMatrix`,
    -- `measurePreserving_appendRow`, and Fubini (`MeasureTheory.integral_prod`).
    have hmpk := measurePreserving_prefixMatrix (m := n) (n := n) k hk_le
    have hmpk1 := measurePreserving_prefixMatrix (m := n) (n := n) (k + 1) hk_succ
    have hmpapp := measurePreserving_appendRow k n
    have hRHS_eq :
        ∫ M in prefixMatrix k hk_le ⁻¹' S₀, f₀ (prefixMatrix k hk_le M) ∂ginibreComplex n n =
          ∫ M₀, S₀.indicator f₀ M₀ ∂ginibreComplex k n := by
      rw [← integral_indicator (hS₀_meas.preimage (measurable_prefixMatrix k hk_le)),
        ← hmpk.map_eq, integral_map hmpk.measurable.aemeasurable
          (hf₀_meas.indicator hS₀_meas).aestronglyMeasurable]
      rfl
    let S₁ : Set (Matrix (Fin (k + 1)) (Fin n) ℂ) := prefixMatrix k (Nat.le_succ k) ⁻¹' S₀
    have hS₁_meas : MeasurableSet S₁ :=
      hS₀_meas.preimage (measurable_prefixMatrix k (Nat.le_succ k))
    have hpre_split : prefixMatrix k hk_le ⁻¹' S₀ = prefixMatrix (k + 1) hk_succ ⁻¹' S₁ := by
      ext M; simp [S₁, prefixMatrix_prefixMatrix]
    have hLHS_eq :
        ∫ M in prefixMatrix k hk_le ⁻¹' S₀,
            f₁ (prefixMatrix (k + 1) hk_succ M) ∂ginibreComplex n n =
          ∫ M₀, (∫ x, S₁.indicator f₁ (appendRow M₀ x) ∂rowVector n) ∂ginibreComplex k n := by
      rw [hpre_split,
        ← integral_indicator (hS₁_meas.preimage (measurable_prefixMatrix (k + 1) hk_succ))]
      have hstep1 :
          ∫ M, S₁.indicator f₁ (prefixMatrix (k + 1) hk_succ M) ∂ginibreComplex n n =
            ∫ M₁, S₁.indicator f₁ M₁ ∂ginibreComplex (k + 1) n := by
        rw [← hmpk1.map_eq, integral_map hmpk1.measurable.aemeasurable
          (hf₁_meas.indicator hS₁_meas).aestronglyMeasurable]
      have hcomp_eq :
          ∫ M, (prefixMatrix (k + 1) hk_succ ⁻¹' S₁).indicator
              (fun M ↦ f₁ (prefixMatrix (k + 1) hk_succ M)) M ∂ginibreComplex n n =
            ∫ M, S₁.indicator f₁ (prefixMatrix (k + 1) hk_succ M) ∂ginibreComplex n n := rfl
      rw [hcomp_eq, hstep1, ← hmpapp.map_eq, integral_map hmpapp.measurable.aemeasurable
        (hf₁_meas.indicator hS₁_meas).aestronglyMeasurable]
      have hint_prod : Integrable (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin n → ℂ) ↦
          S₁.indicator f₁ (appendRow p.1 p.2)) ((ginibreComplex k n).prod (rowVector n)) := by
        refine (integrable_const (4 * ((t + 1 : ℕ) : ℝ))).mono'
          ((hf₁_meas.indicator hS₁_meas).comp measurable_appendRow).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        by_cases hp : appendRow p.1 p.2 ∈ S₁
        · rw [Set.indicator_of_mem hp]; exact hf₁_bdd _
        · rw [Set.indicator_of_notMem hp, abs_zero]; positivity
      exact MeasureTheory.integral_prod _ hint_prod
    rw [hLHS_eq, hRHS_eq]
    have hint_L : Integrable
        (fun M₀ : Matrix (Fin k) (Fin n) ℂ ↦ ∫ x, S₁.indicator f₁ (appendRow M₀ x) ∂rowVector n)
        (ginibreComplex k n) := by
      have hint_prod : Integrable (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin n → ℂ) ↦
          S₁.indicator f₁ (appendRow p.1 p.2)) ((ginibreComplex k n).prod (rowVector n)) := by
        refine (integrable_const (4 * ((t + 1 : ℕ) : ℝ))).mono'
          ((hf₁_meas.indicator hS₁_meas).comp measurable_appendRow).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        by_cases hp : appendRow p.1 p.2 ∈ S₁
        · rw [Set.indicator_of_mem hp]; exact hf₁_bdd _
        · rw [Set.indicator_of_notMem hp, abs_zero]; positivity
      exact hint_prod.integral_prod_left
    have hint_R : Integrable (S₀.indicator f₀) (ginibreComplex k n) := by
      refine (integrable_const (4 * (t : ℝ))).mono'
        (hf₀_meas.indicator hS₀_meas).aestronglyMeasurable (ae_of_all _ fun M₀ ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hM : M₀ ∈ S₀
      · rw [Set.indicator_of_mem hM]; exact hf₀_bdd M₀
      · rw [Set.indicator_of_notMem hM, abs_zero]; positivity
    refine integral_mono hint_L hint_R fun M₀ ↦ ?_
    by_cases hM : M₀ ∈ S₀
    · have hind : ∀ x : Fin n → ℂ, S₁.indicator f₁ (appendRow M₀ x) = f₁ (appendRow M₀ x) :=
        fun x ↦ Set.indicator_of_mem (by simpa [S₁] using hM) _
      simp_rw [hind]
      rw [Set.indicator_of_mem hM]
      exact hpoint M₀
    · have hind : ∀ x : Fin n → ℂ, S₁.indicator f₁ (appendRow M₀ x) = 0 :=
        fun x ↦ Set.indicator_of_notMem (by simpa [S₁] using hM) _
      simp_rw [hind]
      rw [integral_zero, Set.indicator_of_notMem hM]
  -- Deduce `μ[Wtilde_{t+1} | ℱ_t] ≤ᵐ[μ] Wtilde_t` from set-integral domination on `ℱ_t`.
  have hm : rowFiltration n k₀ t ≤ Matrix.instMeasurableSpace := (rowFiltration n k₀).le t
  have hg₁_int :=
    integrable_step2State_Wtilde (n := n) (ε := ε) (ε' := ε') hε0 (by linarith) (t + 1)
  have hg₀_int := integrable_step2State_Wtilde (n := n) (ε := ε) (ε' := ε') hε0 (by linarith) t
  have hg₀_sm : StronglyMeasurable[rowFiltration n k₀ t]
      (fun M ↦ (step2State n ε ε' t M).Wtilde) :=
    stronglyMeasurable_step2State_Wtilde n ε ε' t
  have : IsFiniteMeasure ((ginibreComplex n n).trim hm) := isFiniteMeasure_trim hm
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (hg₀_int.trim hm hg₀_sm) fun S hS _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hS, ← setIntegral_trim hm hg₀_sm hS,
    setIntegral_condExp hm hg₁_int hS]
  exact hsetInt S hS

/-! ### Propositions `prop:success_prob`, `prop:success_result`, and `proposition:second_step` -/

/-- Condition I failure bound:
`Pr((step2State m M).alive = false) ≤ exp(-c₁ n) + 2 n exp(-cGrow ε n)`. -/
private theorem step2_failI_bound {n : ℕ} {ε ε' c₁ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hn_pos : 1 ≤ n)
    (hstep1 : 1 - Real.exp (-c₁ * n) ≤
      (ginibreComplex n n).real
        (eventE n (Nat.floor (ε * n)) (floor_mul_le_self (by linarith) n) 1 1)) :
    (ginibreComplex n n).real {M | (step2State n ε ε' (step2Steps n ε) M).alive = false} ≤
      Real.exp (-c₁ * n) + 2 * (n : ℝ) * Real.exp (-cGrow * (ε * n)) := by
  let k₀ : ℕ := Nat.floor (ε * n)
  let k₁ : ℕ := Nat.floor ((1 - ε) * n)
  let m : ℕ := step2Steps n ε
  have hk₀_le : k₀ ≤ n := floor_mul_le_self (by linarith) n
  have hk₁_le : k₁ ≤ n := floor_mul_le_self (by linarith) n
  have hm_le_n : m ≤ n := by have : m = k₁ - k₀ := rfl; omega
  let FailI : Set (Matrix (Fin n) (Fin n) ℂ) := {M | (step2State n ε ε' m M).alive = false}
  let F₀ : Set (Matrix (Fin n) (Fin n) ℂ) := (eventE n k₀ hk₀_le 1 1)ᶜ
  let Fstep : ℕ → Set (Matrix (Fin n) (Fin n) ℂ) := fun t ↦
    {M | (step2State n ε ε' t M).alive = true ∧ (step2State n ε ε' (t + 1) M).alive = false}
  have hsub_union : FailI ⊆ F₀ ∪ ⋃ t ∈ Finset.range m, Fstep t := by
    intro M hM
    simp only [FailI, Set.mem_ofPred_eq] at hM
    by_cases h0 : M ∈ eventE n k₀ hk₀_le 1 1
    · right
      have hal0 : (step2State n ε ε' 0 M).alive = true := by
        classical
        have hk₀' : Nat.floor (ε * n) ≤ n := hk₀_le
        have hdec : decide (M ∈ eventE n (Nat.floor (ε * n)) hk₀' 1 1) = true :=
          decide_eq_true h0
        simp only [step2State, step2TraceState, dite_eq_left hk₀', step2InitState]
        exact hdec
      have hex : ∀ u, (step2State n ε ε' u M).alive = false →
          ∃ t < u, (step2State n ε ε' t M).alive = true ∧
            (step2State n ε ε' (t + 1) M).alive = false := by
        intro u
        induction u with
        | zero => intro hf; rw [hal0] at hf; cases hf
        | succ u ih =>
          intro hf
          cases hu : (step2State n ε ε' u M).alive with
          | true => exact ⟨u, Nat.lt_succ_self u, hu, hf⟩
          | false =>
            obtain ⟨t, htu, ht1, ht2⟩ := ih hu
            exact ⟨t, Nat.lt_succ_of_lt htu, ht1, ht2⟩
      obtain ⟨t, htm, ht1, ht2⟩ := hex m hM
      exact Set.mem_biUnion (Finset.mem_range.mpr htm) ⟨ht1, ht2⟩
    · exact Or.inl h0
  have hF₀_le : (ginibreComplex n n).real F₀ ≤ Real.exp (-c₁ * n) := by
    rw [measureReal_compl (measurableSet_eventE n k₀ hk₀_le 1 1), probReal_univ]
    linarith [hstep1]
  have hFstep_le : ∀ t ∈ Finset.range m,
      (ginibreComplex n n).real (Fstep t) ≤ 2 * Real.exp (-cGrow * (ε * n)) := by
    intro t ht_mem
    have htm : t < m := Finset.mem_range.mp ht_mem
    let k := k₀ + t
    have hk_lt_k₁ : k < k₁ := by have : m = k₁ - k₀ := rfl; omega
    have hk_succ : k + 1 ≤ n := by omega
    have hk_le : k ≤ n := Nat.le_of_succ_le hk_succ
    have hkε : (k : ℝ) ≤ (1 - ε) * n := by
      have : (k : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk_lt_k₁.le
      exact this.trans (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
    let Tlive := (allTraces t).filter fun tr ↦ (stateOfTrace n ε ε' tr.1 tr.2).alive = true
    let B : (Bool × List Step2Action) → Set (Matrix (Fin k) (Fin n) ℂ) := fun tr ↦
      {M₀ | step2TracePrefix n ε ε' t M₀ = tr}
    let Good : (Bool × List Step2Action) → Set (Matrix (Fin (k + 1)) (Fin n) ℂ) := fun tr ↦
      {M₁ | step2Classify n k ε ε' (stateOfTrace n ε ε' tr.1 tr.2) M₁ ≠ .fail}
    have hsub_tr : Fstep t ⊆
        ⋃ tr ∈ Tlive,
          (prefixMatrix k hk_le ⁻¹' B tr) \ (prefixMatrix (k + 1) hk_succ ⁻¹' Good tr) := by
      intro M ⟨hal_t, hfail_t1⟩
      let tr := step2TracePrefix n ε ε' t (prefixMatrix k hk_le M)
      have hs_eq : stateOfTrace n ε ε' tr.1 tr.2 = step2State n ε ε' t M := by
        dsimp only [tr]
        rw [← step2Trace_eq_prefix (t := t) hk_le, stateOfTrace_step2Trace]
      have htr_mem : tr ∈ Tlive :=
        Finset.mem_filter.mpr
          ⟨step2TracePrefix_mem_allTraces n ε ε' t _, by rw [hs_eq]; exact hal_t⟩
      refine Set.mem_biUnion htr_mem ⟨rfl, ?_⟩
      simp only [Set.mem_preimage, Good, Set.mem_ofPred_eq, not_not, hs_eq]
      by_contra hne
      have hnext : step2State n ε ε' (t + 1) M =
          step2ApplyAction n ε ε' (step2State n ε ε' t M)
            (step2Classify n k ε ε' (step2State n ε ε' t M) (prefixMatrix (k + 1) hk_succ M)) := by
        have hk_succ' : Nat.floor (ε * n) + t + 1 ≤ n := hk_succ
        dsimp only [k, k₀]
        simp only [step2State, step2TraceState, dite_eq_left hk_succ']
      rw [hnext] at hfail_t1
      cases ha : step2Classify n k ε ε' (step2State n ε ε' t M)
          (prefixMatrix (k + 1) hk_succ M) with
      | fail => exact hne ha
      | typeI => simp [ha, step2ApplyAction, hal_t] at hfail_t1
      | typeII => simp [ha, step2ApplyAction, hal_t] at hfail_t1
      | typeIII => simp [ha, step2ApplyAction, hal_t] at hfail_t1
      | typeIV => simp [ha, step2ApplyAction, hal_t] at hfail_t1
    have hGood_meas : ∀ tr, MeasurableSet (Good tr) := fun tr ↦
      ((measurable_step2Classify n k ε ε' (stateOfTrace n ε ε' tr.1 tr.2))
        (measurableSet_singleton Step2Action.fail)).compl
    have hterm_le : ∀ tr ∈ Tlive,
        (ginibreComplex n n).real
          ((prefixMatrix k hk_le ⁻¹' B tr) \ (prefixMatrix (k + 1) hk_succ ⁻¹' Good tr)) ≤
        2 * Real.exp (-cGrow * (ε * n)) *
          (ginibreComplex n n).real (prefixMatrix k hk_le ⁻¹' B tr) := by
      intro tr htr
      have hal_tr : (stateOfTrace n ε ε' tr.1 tr.2).alive = true := (Finset.mem_filter.mp htr).2
      by_cases hp : 0 ≤ 1 - 2 * Real.exp (-cGrow * (ε * n))
      · have hinter := measureReal_inter_ge_of_row_bound hk_succ
          (measurableSet_step2TracePrefix_eq n ε ε' t tr) (hGood_meas tr) hp fun M₀ hM₀ ↦ by
            let M_ext : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
              if hi : i.val < k then M₀ ⟨i.val, hi⟩ j else 0
            have hpref : prefixMatrix k hk_le M_ext = M₀ := by
              ext i j; simp [prefixMatrix_apply, M_ext, i.isLt]
            have hs_ext : step2State n ε ε' t M_ext = stateOfTrace n ε ε' tr.1 tr.2 := by
              rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix (t := t) hk_le, hpref, hM₀]
            obtain ⟨hN_pos, _, hmem_ext, _, _, _, _, _⟩ :=
              step2State_invariants hε0 hn_pos M_ext t hk_le (by rwa [hs_ext])
            rw [hs_ext] at hN_pos hmem_ext
            have hM₀_mem : M₀ ∈ eventEPrefix n k (stateOfTrace n ε ε' tr.1 tr.2).N
                (stateOfTrace n ε ε' tr.1 tr.2).lam := by
              rw [eventE_eq_preimage_prefix, Set.mem_preimage, hpref] at hmem_ext
              exact hmem_ext
            refine (maintaining_many_large_minors_row hk_succ hε0 hkε hN_pos hM₀_mem).trans
              (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _))
            simp only [Set.mem_ofPred_eq, Good] at hx ⊢
            classical
            unfold step2Classify
            simp only [hal_tr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp_all
        have hdiff := measureReal_sdiff_add_inter (μ := ginibreComplex n n)
          (s := prefixMatrix k hk_le ⁻¹' B tr)
          ((hGood_meas tr).preimage (measurable_prefixMatrix (k + 1) hk_succ)) (measure_ne_top _ _)
        linarith
      · push Not at hp
        have hle1 : (ginibreComplex n n).real
            ((prefixMatrix k hk_le ⁻¹' B tr) \ (prefixMatrix (k + 1) hk_succ ⁻¹' Good tr)) ≤
            (ginibreComplex n n).real (prefixMatrix k hk_le ⁻¹' B tr) :=
          measureReal_mono Set.sdiff_subset (measure_ne_top _ _)
        have hnn : 0 ≤ (ginibreComplex n n).real (prefixMatrix k hk_le ⁻¹' B tr) :=
          measureReal_nonneg
        nlinarith
    have hdisj : Set.PairwiseDisjoint (Tlive : Set (Bool × List Step2Action))
        fun tr ↦ prefixMatrix k hk_le ⁻¹' B tr := by
      intro tr₁ _ tr₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro M h1 h2
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq] at h1 h2
      exact hne (h1.symm.trans h2)
    have hsum_B : ∑ tr ∈ Tlive, (ginibreComplex n n).real (prefixMatrix k hk_le ⁻¹' B tr) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj (fun tr _ ↦
        (measurableSet_step2TracePrefix_eq n ε ε' t tr).preimage (measurable_prefixMatrix k hk_le))
        (fun _ _ ↦ measure_ne_top _ _)]
      exact measureReal_le_one
    calc (ginibreComplex n n).real (Fstep t)
        ≤ (ginibreComplex n n).real
            (⋃ tr ∈ Tlive, (prefixMatrix k hk_le ⁻¹' B tr) \
              (prefixMatrix (k + 1) hk_succ ⁻¹' Good tr)) :=
          measureReal_mono hsub_tr (measure_ne_top _ _)
      _ ≤ ∑ tr ∈ Tlive, (ginibreComplex n n).real
            ((prefixMatrix k hk_le ⁻¹' B tr) \ (prefixMatrix (k + 1) hk_succ ⁻¹' Good tr)) :=
          measureReal_biUnion_finset_le Tlive _
      _ ≤ ∑ tr ∈ Tlive, 2 * Real.exp (-cGrow * (ε * n)) *
            (ginibreComplex n n).real (prefixMatrix k hk_le ⁻¹' B tr) :=
          Finset.sum_le_sum fun tr htr ↦ hterm_le tr htr
      _ = 2 * Real.exp (-cGrow * (ε * n)) *
            ∑ tr ∈ Tlive, (ginibreComplex n n).real (prefixMatrix k hk_le ⁻¹' B tr) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.exp (-cGrow * (ε * n)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_B (by positivity)
      _ = 2 * Real.exp (-cGrow * (ε * n)) := mul_one _
  calc (ginibreComplex n n).real FailI
      ≤ (ginibreComplex n n).real (F₀ ∪ ⋃ t ∈ Finset.range m, Fstep t) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ (ginibreComplex n n).real F₀ +
          (ginibreComplex n n).real (⋃ t ∈ Finset.range m, Fstep t) :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-c₁ * n) + ∑ t ∈ Finset.range m, (ginibreComplex n n).real (Fstep t) :=
        add_le_add hF₀_le (measureReal_biUnion_finset_le (Finset.range m) _)
    _ ≤ Real.exp (-c₁ * n) + ∑ _ ∈ Finset.range m, (2 * Real.exp (-cGrow * (ε * n))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun t ht ↦ hFstep_le t ht)
    _ = Real.exp (-c₁ * n) + (m : ℝ) * (2 * Real.exp (-cGrow * (ε * n))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Real.exp (-c₁ * n) + 2 * (n : ℝ) * Real.exp (-cGrow * (ε * n)) := by
        have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
        nlinarith [Real.exp_pos (-cGrow * (ε * n))]

/-- Proposition (`prop:success_prob`, `main.tex:740-742`): for `0 < ε < 1 / 4` and `0 < ε' < 1`,
the Step 2 algorithm succeeds with probability at least `1 - exp(-c * ε' * n)` for some
`c > 0` and all sufficiently large `n`. -/
theorem step2_success_prob {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 - Real.exp (-c * ε' * n) ≤ (ginibreComplex n n).real (step2Succeeds n ε ε') := by
  obtain ⟨c₁, hc₁_pos, N₁, hN₁⟩ := prop_step_1 hε0 (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_growth_threshold hε0 hε'0 hε'1
  have hdrift_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ε' / 4)) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by positivity : 0 < ε' / 4)).comp tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp only [Function.comp_apply, neg_div]
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hdrift_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  let r : ℝ := min c₁ (min (cGrow * ε) (ε ^ 2 / 1536))
  have hr_pos : 0 < r := lt_min hc₁_pos (lt_min (mul_pos cGrow_pos hε0) (by positivity))
  let c : ℝ := r / (2 * ε')
  have hc_pos : 0 < c := by positivity
  have hlin_lim : Filter.Tendsto (fun n : ℕ ↦ (2 + 2 * (n : ℝ)) * Real.exp (-(r / 2) * n))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (r / 2) * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have h3 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(r / 2) * n))
        Filter.atTop (nhds 0) := by
      have hmul := (h1.comp h2).const_mul (r / 2)⁻¹
      simp only [mul_zero] at hmul
      refine hmul.congr fun n ↦ ?_
      simp only [Function.comp_apply, pow_one, neg_mul]
      field_simp [(by positivity : r / 2 ≠ 0)]
    have h4 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(r / 2) * n)) Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).congr fun n ↦ by simp [neg_mul]
    have hsum := (h4.const_mul 2).add (h3.const_mul 2)
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ by ring
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp (hlin_lim.eventually (gt_mem_nhds zero_lt_one))
  let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) 12)
  refine ⟨c, hc_pos, N₀, fun n hn ↦ ?_⟩
  have hn1 : n ≥ N₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ N₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n ≥ N₃ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn4 : n ≥ N₄ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn12 : 12 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨hK1, hthresh⟩ := hN₂ n hn2
  have hdrift : (n : ℝ) ^ (-ε' / 4) ≤ ε / 4 := (hN₃ n hn3).le
  let k₀ : ℕ := Nat.floor (ε * n)
  let k₁ : ℕ := Nat.floor ((1 - ε) * n)
  let m : ℕ := step2Steps n ε
  have hk₁_le : k₁ ≤ n := floor_mul_le_self (by linarith) n
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have hk₀_ub : (k₀ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
    have hk₁_lb : (1 - ε) * (n : ℝ) - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ε) * (n : ℝ)); linarith
    have hn12r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    have : (k₀ : ℝ) < (k₁ : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hk_m : k₀ + m ≤ n := by have : m = k₁ - k₀ := rfl; omega
  have hm_ge : (n : ℝ) / 3 ≤ (m : ℝ) := by
    have hk₀_ub : (k₀ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
    have hk₁_lb : (1 - ε) * (n : ℝ) - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ε) * (n : ℝ)); linarith
    have hsub : (m : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) := Nat.cast_sub hk₀_le_k₁
    have hn12r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    nlinarith
  have hm_pos : 1 ≤ m := by
    have hn12r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  -- Condition I failure bound.
  let FailI : Set (Matrix (Fin n) (Fin n) ℂ) := {M | (step2State n ε ε' m M).alive = false}
  have hFailI_le : (ginibreComplex n n).real FailI ≤
      Real.exp (-c₁ * n) + 2 * (n : ℝ) * Real.exp (-cGrow * (ε * n)) :=
    step2_failI_bound hε0 hε1 hn_pos (hN₁ n hn1)
  -- Condition II failure bound via `supermartingale_concentration`.
  let FailII : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {M | (step2State n ε ε' m M).alive = true ∧ ε' * (n : ℝ) / 2 < (step2State n ε ε' m M).W}
  have hFailII_le : (ginibreComplex n n).real FailII ≤ Real.exp (-(ε ^ 2 / 1536) * n) := by
    let lam : ℝ := (ε / 4) * (m : ℝ)
    have hlam_pos : 0 < lam := by positivity
    have hsub_sm : FailII ⊆ {M | lam ≤ (step2State n ε ε' m M).Wtilde -
        (step2State n ε ε' 0 M).Wtilde} := by
      intro M ⟨hal, hW⟩
      simp only [Set.mem_ofPred_eq]
      obtain ⟨_, _, _, _, hWt, _, _, _⟩ :=
        step2State_invariants hε0 hn_pos M m hk_m hal
      have hW0 : (step2State n ε ε' 0 M).Wtilde = 0 := by
        simp [step2State, step2TraceState, step2InitState]
      rw [hW0, sub_zero, hWt]
      dsimp only [lam]
      have : 0 < ε' * (n : ℝ) / 2 := by positivity
      linarith
    have hconc := supermartingale_concentration (μ := ginibreComplex n n)
      (ℱ := rowFiltration n k₀) (W := fun t M ↦ (step2State n ε ε' t M).Wtilde)
      (c := 4) (by norm_num) (m := m)
      (fun t ↦ stronglyMeasurable_step2State_Wtilde n ε ε' t)
      (fun t _ ↦ integrable_step2State_Wtilde hε0 (by linarith) t)
      (fun t ht ↦ supermartingale_step2_Wtilde hε0 (by linarith) hn_pos hK1 hthresh hdrift t ht)
      (fun t _ ↦ ae_of_all _ fun M ↦ abs_step2State_Wtilde_sub_le hε0 (by linarith) M t)
      hlam_pos.le
    refine (measureReal_mono hsub_sm (measure_ne_top _ _)).trans
      (hconc.trans (Real.exp_le_exp.mpr ?_))
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hEq : -lam ^ 2 / (2 * 4 ^ 2 * (m : ℝ)) = -(ε ^ 2 / 512) * (m : ℝ) := by
      dsimp only [lam]
      field_simp [hm_pos_r.ne']
      ring
    rw [hEq]
    nlinarith [sq_nonneg ε]
  -- Measurability of `step2Succeeds n ε ε'` and union bound.
  have hsucc_meas : MeasurableSet (step2Succeeds n ε ε') := by
    have halive_meas : MeasurableSet {M : Matrix (Fin n) (Fin n) ℂ |
        (step2State n ε ε' m M).alive = true} := by
      have heq : {M : Matrix (Fin n) (Fin n) ℂ | (step2State n ε ε' m M).alive = true} =
          ⋃ tr ∈ (allTraces m).filter (fun tr ↦ (stateOfTrace n ε ε' tr.1 tr.2).alive = true),
            prefixMatrix (k₀ + m) hk_m ⁻¹' {M₀ | step2TracePrefix n ε ε' m M₀ = tr} := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Finset.mem_filter]
        constructor
        · intro h
          refine ⟨step2TracePrefix n ε ε' m (prefixMatrix (k₀ + m) hk_m M),
            ⟨step2TracePrefix_mem_allTraces n ε ε' m _, ?_⟩, rfl⟩
          rw [← step2Trace_eq_prefix (t := m) hk_m, stateOfTrace_step2Trace]
          exact h
        · rintro ⟨tr, ⟨_, hal⟩, htr⟩
          rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix (t := m) hk_m, htr]
          exact hal
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun tr _ ↦
        (measurableSet_step2TracePrefix_eq n ε ε' m tr).preimage (measurable_prefixMatrix _ hk_m)
    have hW_meas : Measurable (fun M ↦ (step2State n ε ε' m M).W) := by
      have hsum : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (step2State n ε ε' m M).W) =
          fun M ↦ ∑ tr ∈ allTraces m,
            (prefixMatrix (k₀ + m) hk_m ⁻¹'
              {M₀ | step2TracePrefix n ε ε' m M₀ = tr}).indicator
              (fun _ ↦ (stateOfTrace n ε ε' tr.1 tr.2).W) M := by
        funext M
        rw [← stateOfTrace_step2Trace, step2Trace_eq_prefix (t := m) hk_m]
        set tr₀ := step2TracePrefix n ε ε' m (prefixMatrix (k₀ + m) hk_m M)
        rw [Finset.sum_eq_single tr₀]
        · simp [Set.indicator_of_mem, tr₀]
        · intro tr _ hne; simp [Set.indicator_of_notMem, tr₀, Ne.symm hne]
        · intro hnot; exact (hnot (step2TracePrefix_mem_allTraces n ε ε' m _)).elim
      rw [hsum]
      exact Finset.measurable_sum _ fun tr _ ↦ measurable_const.indicator
        ((measurableSet_step2TracePrefix_eq n ε ε' m tr).preimage (measurable_prefixMatrix _ hk_m))
    exact halive_meas.inter (measurableSet_le hW_meas measurable_const)
  have hcompl_sub : (step2Succeeds n ε ε')ᶜ ⊆ FailI ∪ FailII := by
    intro M hM
    simp only [step2Succeeds, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hM
    cases hal : (step2State n ε ε' m M).alive with
    | false => exact Or.inl hal
    | true =>
      rcases hM with h1 | h2
      · exact (h1 hal).elim
      · exact Or.inr ⟨hal, h2⟩
  have hfail_total : (ginibreComplex n n).real (step2Succeeds n ε ε')ᶜ ≤
      Real.exp (-c * ε' * n) := by
    have hr1 : r ≤ c₁ := min_le_left _ _
    have hr2 : r ≤ cGrow * ε := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ ε ^ 2 / 1536 := (min_le_right _ _).trans (min_le_right _ _)
    have hexp1 : Real.exp (-c₁ * n) ≤ Real.exp (-r * n) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp2 : Real.exp (-cGrow * (ε * n)) ≤ Real.exp (-r * n) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp3 : Real.exp (-(ε ^ 2 / 1536) * n) ≤ Real.exp (-r * n) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hcr : -c * ε' * (n : ℝ) = -(r / 2) * (n : ℝ) := by
      dsimp only [c]; field_simp [hε'0.ne']
    have hlin_le : (2 + 2 * (n : ℝ)) * Real.exp (-(r / 2) * n) ≤ 1 := (hN₄ n hn4).le
    calc (ginibreComplex n n).real (step2Succeeds n ε ε')ᶜ
        ≤ (ginibreComplex n n).real (FailI ∪ FailII) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (ginibreComplex n n).real FailI + (ginibreComplex n n).real FailII :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-c₁ * n) + 2 * (n : ℝ) * Real.exp (-cGrow * (ε * n)) +
            Real.exp (-(ε ^ 2 / 1536) * n) := add_le_add hFailI_le hFailII_le
      _ ≤ Real.exp (-r * n) + 2 * (n : ℝ) * Real.exp (-r * n) + Real.exp (-r * n) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = ((2 + 2 * (n : ℝ)) * Real.exp (-(r / 2) * n)) * Real.exp (-(r / 2) * n) := by
          have hadd : Real.exp (-r * n) = Real.exp (-(r / 2) * n) * Real.exp (-(r / 2) * n) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hadd]; ring
      _ ≤ 1 * Real.exp (-(r / 2) * n) :=
          mul_le_mul_of_nonneg_right hlin_le (Real.exp_pos _).le
      _ = Real.exp (-c * ε' * n) := by rw [one_mul, hcr]
  rw [measureReal_compl hsucc_meas, probReal_univ] at hfail_total
  linarith

/-- Proposition (`prop:success_result`, `main.tex:801-803`): for `α > 0`, `0 < ε ≤ α / 2`,
`ε < 1 / 4`, and `0 < ε' ≤ ε / 4`, for all sufficiently large `n`, every matrix `M` in
`step2Succeeds n ε ε'` lies in `E_{k₁, 1, n^{(1/2 - α) n}}`. -/
theorem step2_success_result {α ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hεα : ε ≤ α / 2) (hε'0 : 0 < ε') (hε'ε : ε' ≤ ε / 4) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      step2Succeeds n ε ε' ⊆
        eventE n (Nat.floor ((1 - ε) * n)) (floor_mul_le_self (by linarith) n) 1
          ((n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))) := by
  let B : ℝ := 12 * Real.log (12 / ε) / (ε * ε')
  have hlog_lim : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlog_lim.eventually_ge_atTop (max B 1))
  let N₀ : ℕ := max N₁ (max (Nat.ceil (8 / ε)) 2)
  refine ⟨N₀, fun n hn M hM ↦ ?_⟩
  have hn1 : n ≥ N₁ := le_trans (le_max_left _ _) hn
  have hn_eps : 8 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil (8 / ε)).trans
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) (hN₁ n hn1)
  have hlogn_geB : B ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) (hN₁ n hn1)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  let k₀ : ℕ := Nat.floor (ε * n)
  let k₁ : ℕ := Nat.floor ((1 - ε) * n)
  let m : ℕ := step2Steps n ε
  have hk₁_le : k₁ ≤ n := floor_mul_le_self (by linarith) n
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have hk₀_ub : (k₀ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
    have hk₁_lb : (1 - ε) * (n : ℝ) - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ε) * (n : ℝ)); linarith
    have h1 : 8 ≤ ε * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_eps hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    have hn_ge8 : 32 ≤ (n : ℝ) := by nlinarith
    have : (k₀ : ℝ) < (k₁ : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hk_m_eq : k₀ + m = k₁ := Nat.add_sub_of_le hk₀_le_k₁
  have hk_m : k₀ + m ≤ n := hk_m_eq ▸ hk₁_le
  rcases hM with ⟨hal, hW_le⟩
  obtain ⟨hN_pos, _, hmem_m, hW_eq, _, hcntI_le, hNlb, hlamlb⟩ :=
    step2State_invariants hε0 (by omega : 1 ≤ n) M m hk_m hal
  set s := step2State n ε ε' m M
  have hN_le_two : s.N ≤ (2 : ℝ) ^ n := by
    have h1 : s.N ≤ (heavyMinorCount M (k₀ + m) hk_m s.lam : ℝ) := mem_eventE_iff.mp hmem_m
    have h2 : heavyMinorCount M (k₀ + m) hk_m s.lam ≤ Nat.choose n (k₀ + m) :=
      heavyMinorCount_le_choose M (k₀ + m) hk_m s.lam
    have h3 : Nat.choose n (k₀ + m) ≤ 2 ^ n := Nat.choose_le_two_pow n (k₀ + m)
    exact h1.trans (by exact_mod_cast h2.trans h3)
  have h3SI : 3 * (s.countI : ℝ) ≤ ε * (n : ℝ) / 4 := by
    have hm_le_n : m ≤ n := by omega
    have hε6_pos : 0 < ε / 6 := by positivity
    have hε6_le1 : ε / 6 ≤ 1 := by linarith
    have hpow_le : (ε / 6) ^ n ≤ (ε / 6) ^ (m - s.countI) :=
      pow_le_pow_of_le_one hε6_pos.le hε6_le1 (by omega)
    have hprod_le : ((n : ℝ) ^ ε') ^ s.countI * (ε / 6) ^ n ≤ (2 : ℝ) ^ n := by
      calc ((n : ℝ) ^ ε') ^ s.countI * (ε / 6) ^ n
          ≤ ((n : ℝ) ^ ε') ^ s.countI * (ε / 6) ^ (m - s.countI) :=
            mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (Real.rpow_nonneg hn_pos.le _) _)
        _ ≤ s.N := hNlb
        _ ≤ (2 : ℝ) ^ n := hN_le_two
    have hdiv_le : ((n : ℝ) ^ ε') ^ s.countI ≤ (12 / ε) ^ n := by
      have hpos_pow : 0 < (ε / 6) ^ n := pow_pos hε6_pos n
      have h1 : ((n : ℝ) ^ ε') ^ s.countI ≤ (2 : ℝ) ^ n / (ε / 6) ^ n :=
        (le_div_iff₀ hpos_pow).mpr hprod_le
      have h2 : (2 : ℝ) ^ n / (ε / 6) ^ n = (12 / ε) ^ n := by
        rw [← div_pow]; congr 1; field_simp [hε0.ne']; ring
      rwa [h2] at h1
    have hlog_ineq : (s.countI : ℝ) * (ε' * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (12 / ε) := by
      have hL_pos : 0 < ((n : ℝ) ^ ε') ^ s.countI :=
        pow_pos (Real.rpow_pos_of_pos hn_pos _) _
      have hmono := Real.log_le_log hL_pos hdiv_le
      rw [Real.log_pow, Real.log_rpow hn_pos, Real.log_pow] at hmono
      exact hmono
    have hB_mul : 12 * Real.log (12 / ε) ≤ ε * ε' * Real.log (n : ℝ) := by
      have := (div_le_iff₀ (mul_pos hε0 hε'0)).mp hlogn_geB
      linarith
    have hmul_pos : 0 < ε' * Real.log (n : ℝ) := mul_pos hε'0 hlogn_pos
    nlinarith
  have hSIV : (1 - 3 * ε) * (n : ℝ) ≤ (s.countIV : ℝ) := by
    have hk₀_ub : (k₀ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
    have hk₁_lb : (1 - ε) * (n : ℝ) - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ε) * (n : ℝ)); linarith
    have hm_eq : (m : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) := Nat.cast_sub hk₀_le_k₁
    have hm_lb : (1 - 2 * ε) * (n : ℝ) - 1 ≤ (m : ℝ) := by linarith
    have h1_le : 1 ≤ ε * (n : ℝ) / 8 := by
      have := mul_le_mul_of_nonneg_left hn_eps hε0.le
      rw [mul_div_cancel₀ _ hε0.ne'] at this
      linarith
    have hm_mul : ((1 - 2 * ε) * (n : ℝ) - 1) * (1 - ε / 2) ≤ (m : ℝ) * (1 - ε / 2) :=
      mul_le_mul_of_nonneg_right hm_lb (by linarith)
    nlinarith [sq_nonneg ε]
  have hlam_ge : (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)) ≤ s.lam := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hhalf_pos : 0 ≤ (1 : ℝ) / 2 - ε' := by linarith
    have hexp_le : ((1 : ℝ) / 2 - α) * (n : ℝ) ≤ ((1 : ℝ) / 2 - ε') * (s.countIV : ℝ) := by
      have h1 : ((1 : ℝ) / 2 - α) ≤ ((1 : ℝ) / 2 - ε') * (1 - 3 * ε) := by
        have : 0 ≤ 3 * ε * ε' := by positivity
        nlinarith
      calc ((1 : ℝ) / 2 - α) * (n : ℝ)
          ≤ ((1 : ℝ) / 2 - ε') * (1 - 3 * ε) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hn_pos.le
        _ = ((1 : ℝ) / 2 - ε') * ((1 - 3 * ε) * (n : ℝ)) := by ring
        _ ≤ ((1 : ℝ) / 2 - ε') * (s.countIV : ℝ) :=
            mul_le_mul_of_nonneg_left hSIV hhalf_pos
    calc (n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ))
        ≤ (n : ℝ) ^ (((1 : ℝ) / 2 - ε') * (s.countIV : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1_r hexp_le
      _ = ((n : ℝ) ^ ((1 : ℝ) / 2 - ε')) ^ s.countIV := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ ≤ s.lam := hlamlb
  have hcnt_pos : 1 ≤ heavyMinorCount M k₁ hk₁_le s.lam := by
    have h1 : s.N ≤ (heavyMinorCount M (k₀ + m) hk_m s.lam : ℝ) := mem_eventE_iff.mp hmem_m
    have hgt : (0 : ℝ) < (heavyMinorCount M (k₀ + m) hk_m s.lam : ℝ) := lt_of_lt_of_le hN_pos h1
    have hpos : 0 < heavyMinorCount M (k₀ + m) hk_m s.lam := by exact_mod_cast hgt
    have heq : ∀ (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n), a = b →
        heavyMinorCount M a ha s.lam = heavyMinorCount M b hb s.lam := by
      rintro a _ ha hb rfl; rfl
    rw [← heq (k₀ + m) k₁ hk_m hk₁_le hk_m_eq]
    omega
  have hmem_one : M ∈ eventE n k₁ hk₁_le 1 s.lam := by
    rw [mem_eventE_iff]
    exact_mod_cast hcnt_pos
  exact eventE_mono_lam hlam_ge hmem_one

/-- Proposition (`proposition:second_step`, `main.tex:822-828`): for any `α > 0` and any
sufficiently small `ε > 0` (`ε ≤ α / 2` and `ε < 1 / 4`), with `k₁ = ⌊(1 - ε) n⌋`, there exist
`ε' > 0` (with `ε' ≤ ε / 4`), `c > 0`, and `N₀` such that for all `n ≥ N₀`,
`Pr(E_{k₁, 1, n^{(1/2 - α) n}}) ≥ 1 - exp(-c * ε' * n)`. -/
theorem prop_second_step {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hεα : ε ≤ α / 2) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 4 ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 - Real.exp (-c * ε' * n) ≤
        (ginibreComplex n n).real
          (eventE n (Nat.floor ((1 - ε) * n)) (floor_mul_le_self (by linarith) n) 1
            ((n : ℝ) ^ (((1 : ℝ) / 2 - α) * (n : ℝ)))) := by
  let ε' : ℝ := ε / 4
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  obtain ⟨c, hc, N₁, hN₁⟩ := step2_success_prob hε0 hε1 hε'0 hε'1
  obtain ⟨N₂, hN₂⟩ := step2_success_result hε0 hε1 hεα hε'0 le_rfl
  refine ⟨ε', hε'0, le_rfl, c, hc, max N₁ N₂, fun n hn ↦ ?_⟩
  exact (hN₁ n (le_trans (le_max_left _ _) hn)).trans
    (measureReal_mono (hN₂ n (le_trans (le_max_right _ _) hn)) (measure_ne_top _ _))

end Papers.arxiv_2607_22088
