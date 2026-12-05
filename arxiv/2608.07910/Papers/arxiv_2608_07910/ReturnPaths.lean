module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07910.Recurrence

import Mathlib.Tactic.Linarith

/-!
# First-Return Paths, Multipliers, and Reciprocal-Slope Law

This module formalizes the family $\mathcal{R}$ of first-return block paths to `baseState`,
their recorded underlying interval states, feedback assignments, multipliers, and slopes
$q^m$ ($m \ge 1$), the reciprocal-slope probability identity $\mathbb{P}(\gamma) = q^{-m}$,
and the prime-multiplicity length inequalities $L \le 69 m \le 2 L$.

## Main declarations

* `Papers.«arxiv-2608.07910».BlockChoiceSeq`, `Papers.«arxiv-2608.07910».IsReturnPath`,
  `Papers.«arxiv-2608.07910».ReturnPath`: data and first-return predicate capturing a concrete
  first-return path of $r \ge 1$ blocks from `baseState` back to `baseState`, along with its
  intermediate block states and allowed-step validity.
* `Papers.«arxiv-2608.07910».ReturnPath.steps`, `Papers.«arxiv-2608.07910».ReturnPath.states`,
  `Papers.«arxiv-2608.07910».ReturnPath.alphas`, `Papers.«arxiv-2608.07910».ReturnPath.mults`,
  `Papers.«arxiv-2608.07910».ReturnPath.prob`, `Papers.«arxiv-2608.07910».ReturnPath.exp`:
  underlying interval steps $L = r N$, state sequence, assignment sequence, multipliers,
  path transition probability, and unique exponent $m \ge 1$ with `mults.prod = qSlope ^ m`.
* `Papers.«arxiv-2608.07910».ReturnPath.prob_eq_inv_qSlope_pow`,
  `Papers.«arxiv-2608.07910».ReturnPath.steps_le_sixty_nine_mul_exp`,
  `Papers.«arxiv-2608.07910».ReturnPath.blocks_le_sixty_nine_mul_exp`: reciprocal-slope probability
  formula (`\label{eq:telescope}`) and prime-multiplicity length bounds $L \le 69 m \le 2 L$.

## Source correspondence

* Section 4 (Return Paths and Renewal): first-return family $\mathcal{R}$,
  $Q_\gamma = q^m$ ($m \ge 1$), $\mathbb{P}(\gamma) = Q_\gamma^{-1}$, and $L \le 69 m \le 2 L$.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2608_07910

/-! ### 1. Deterministic block-path trace and `ReturnPath` structure -/

/-- Recursive `BlockState` trace along a prefix `u : Fin r → Fin blockSteps → Fin 19` starting from
`baseState`. -/
noncomputable def blockTraceAux {r : ℕ} (u : Fin r → Fin blockSteps → Fin 19) :
    (k : ℕ) → k ≤ r → BlockState
  | 0, _ => baseState
  | k + 1, hk => blockEndState (blockTraceAux u k (by omega)) (u ⟨k, by omega⟩)

/-- The sequence of `BlockState`s visited at block boundaries $0, \dots, r$ when starting at
`baseState` and taking block step choices `u : Fin r → Fin blockSteps → Fin 19`. -/
noncomputable def blockTrace {r : ℕ} (u : Fin r → Fin blockSteps → Fin 19)
    (k : Fin (r + 1)) : BlockState :=
  blockTraceAux u k.val (Nat.lt_succ_iff.mp k.isLt)

/-- At block index `0`, `blockTrace u 0 = baseState`. -/
@[simp, grind =]
theorem blockTrace_zero {r : ℕ} (u : Fin r → Fin blockSteps → Fin 19) :
    blockTrace u 0 = baseState :=
  rfl

/-- At successor block index `k.succ`, `blockTrace u k.succ` is the `blockEndState` from
`blockTrace u k.castSucc` along `u k`. -/
@[simp, grind =]
theorem blockTrace_succ {r : ℕ} (u : Fin r → Fin blockSteps → Fin 19) (k : Fin r) :
    blockTrace u k.succ = blockEndState (blockTrace u k.castSucc) (u k) :=
  rfl

private theorem blockTraceAux_eq_of_eq_lt {r₁ r₂ : ℕ}
    (u₁ : Fin r₁ → Fin blockSteps → Fin 19) (u₂ : Fin r₂ → Fin blockSteps → Fin 19) :
    ∀ (k : ℕ) (hk₁ : k ≤ r₁) (hk₂ : k ≤ r₂),
      (∀ j (hj₁ : j < r₁) (hj₂ : j < r₂), j < k → u₁ ⟨j, hj₁⟩ = u₂ ⟨j, hj₂⟩) →
      blockTraceAux u₁ k hk₁ = blockTraceAux u₂ k hk₂
  | 0, _, _, _ => rfl
  | k + 1, hk₁, hk₂, hu => by
    rw [blockTraceAux, blockTraceAux]
    have htr := blockTraceAux_eq_of_eq_lt u₁ u₂ k (by omega) (by omega)
      fun j hj₁ hj₂ hjk ↦ hu j hj₁ hj₂ (by omega)
    have hu_k : u₁ ⟨k, by omega⟩ = u₂ ⟨k, by omega⟩ := hu k (by omega) (by omega) (by omega)
    exact congrArg₂ blockEndState htr hu_k

/-- Two block choice sequences agreeing on all indices `< k` determine the same `blockTrace` at
index `k`. -/
theorem blockTrace_eq_of_eq_lt {r₁ r₂ : ℕ}
    (u₁ : Fin r₁ → Fin blockSteps → Fin 19) (u₂ : Fin r₂ → Fin blockSteps → Fin 19)
    {k : ℕ} (hk₁ : k ≤ r₁) (hk₂ : k ≤ r₂)
    (hu : ∀ j (hj₁ : j < r₁) (hj₂ : j < r₂), j < k → u₁ ⟨j, hj₁⟩ = u₂ ⟨j, hj₂⟩) :
    blockTrace u₁ ⟨k, Nat.lt_succ_of_le hk₁⟩ = blockTrace u₂ ⟨k, Nat.lt_succ_of_le hk₂⟩ :=
  blockTraceAux_eq_of_eq_lt u₁ u₂ k hk₁ hk₂ hu

/-- Compatibility of `blockTrace` under taking a `Fin.castSucc` prefix of block choices. -/
theorem blockTrace_castSucc_prefix {r : ℕ} (u : Fin (r + 1) → Fin blockSteps → Fin 19)
    (k : Fin (r + 1)) :
    blockTrace (fun t : Fin r ↦ u t.castSucc) k = blockTrace u k.castSucc :=
  blockTraceAux_eq_of_eq_lt (fun t : Fin r ↦ u t.castSucc) u k.val
    (Nat.lt_succ_iff.mp k.isLt) (by omega) fun _ _ _ _ ↦ rfl

/-- Data carrier for a sequence of `blocks` block-level interval choices in `Fin 19`. -/
structure BlockChoiceSeq where
  /-- Number of $N$-step blocks $r = \tau$. -/
  blocks : ℕ
  /-- Underlying interval state choices across the `blocks` blocks of length `blockSteps`. -/
  choices : Fin blocks → Fin blockSteps → Fin 19

/-- First-return validity predicate for a `BlockChoiceSeq`: positive block count, allowed-step
validity under the block feedback assignment, return to `baseState` at `blocks`, and no intermediate
visit to `baseState` at `0 < k < blocks`. -/
def IsReturnPath (p : BlockChoiceSeq) : Prop :=
  1 ≤ p.blocks ∧
    (∀ (k : Fin p.blocks) (t : Fin blockSteps),
      IsAllowedStep (chooseAssignment (blockTrace p.choices k.castSucc).2)
        ((blockPathStates (blockTrace p.choices k.castSucc).1 (p.choices k)) t.castSucc)
        ((blockPathStates (blockTrace p.choices k.castSucc).1 (p.choices k)) t.succ)) ∧
    blockTrace p.choices (Fin.last p.blocks) = baseState ∧
    ∀ k : Fin p.blocks, 0 < k.val → blockTrace p.choices k.castSucc ≠ baseState

/-- Explicit first-return path $\gamma \in \mathcal{R}$ of the $N$-step block Markov chain to
`baseState`, recording its block length $r \ge 1$ and the $N$-step interval choices
`u : Fin r → Fin blockSteps → Fin 19` along the first return. -/
abbrev ReturnPath : Type := {p : BlockChoiceSeq // IsReturnPath p}

/-- Number of $N$-step blocks $r = \tau \ge 1$ until the first return to `baseState`. -/
noncomputable def ReturnPath.blocks (γ : ReturnPath) : ℕ :=
  γ.1.blocks

/-- Underlying interval state choices across the `γ.blocks` blocks of length `blockSteps`. -/
noncomputable def ReturnPath.choices (γ : ReturnPath) : Fin γ.blocks → Fin blockSteps → Fin 19 :=
  γ.1.choices

/-- Positivity $r \ge 1$ of the first return block count. -/
theorem ReturnPath.one_le_blocks (γ : ReturnPath) : 1 ≤ γ.blocks :=
  γ.2.1

/-- Every underlying step is allowed under the feedback assignment of its block. -/
theorem ReturnPath.step_allowed (γ : ReturnPath) (k : Fin γ.blocks) (t : Fin blockSteps) :
    IsAllowedStep (chooseAssignment (blockTrace γ.choices k.castSucc).2)
      ((blockPathStates (blockTrace γ.choices k.castSucc).1 (γ.choices k)) t.castSucc)
      ((blockPathStates (blockTrace γ.choices k.castSucc).1 (γ.choices k)) t.succ) :=
  γ.2.2.1 k t

/-- First-return boundary condition: at block time `γ.blocks`, the chain reaches `baseState`. -/
theorem ReturnPath.return_last (γ : ReturnPath) :
    blockTrace γ.choices (Fin.last γ.blocks) = baseState :=
  γ.2.2.2.1

/-- Minimality (first-return condition): no strictly intermediate block `0 < k < γ.blocks`
visits `baseState`. -/
theorem ReturnPath.avoid_mid (γ : ReturnPath) (k : Fin γ.blocks) (hk : 0 < k.val) :
    blockTrace γ.choices k.castSucc ≠ baseState :=
  γ.2.2.2.2 k hk

/-- Canonical constructor for `ReturnPath`. -/
noncomputable def ReturnPath.mk' (blocks : ℕ) (one_le_blocks : 1 ≤ blocks)
    (choices : Fin blocks → Fin blockSteps → Fin 19)
    (step_allowed :
      ∀ (k : Fin blocks) (t : Fin blockSteps),
        IsAllowedStep (chooseAssignment (blockTrace choices k.castSucc).2)
          ((blockPathStates (blockTrace choices k.castSucc).1 (choices k)) t.castSucc)
          ((blockPathStates (blockTrace choices k.castSucc).1 (choices k)) t.succ))
    (return_last : blockTrace choices (Fin.last blocks) = baseState)
    (avoid_mid : ∀ k : Fin blocks, 0 < k.val → blockTrace choices k.castSucc ≠ baseState) :
    ReturnPath :=
  ⟨⟨blocks, choices⟩, one_le_blocks, step_allowed, return_last, avoid_mid⟩

/-- Canonical extensionality for `ReturnPath`: equality is determined by `blocks` and `choices`. -/
@[ext]
theorem ReturnPath.ext {γ₁ γ₂ : ReturnPath} (hb : γ₁.blocks = γ₂.blocks)
    (hc : ∀ k (hk₁ : k < γ₁.blocks) (hk₂ : k < γ₂.blocks),
      γ₁.choices ⟨k, hk₁⟩ = γ₂.choices ⟨k, hk₂⟩) :
    γ₁ = γ₂ := by
  rcases γ₁ with ⟨⟨b₁, c₁⟩, h₁⟩
  rcases γ₂ with ⟨⟨b₂, c₂⟩, h₂⟩
  change b₁ = b₂ at hb
  subst hb
  have hce : c₁ = c₂ := funext fun k ↦ hc k.val k.isLt k.isLt
  subst hce
  rfl

/-- A `ReturnPath` always has positive block count `0 < γ.blocks`. -/
theorem ReturnPath.blocks_pos (γ : ReturnPath) : 0 < γ.blocks :=
  γ.one_le_blocks

private theorem blockIndex_lt_of_step {b t : ℕ} (ht : t < b * blockSteps) :
    t / blockSteps < b :=
  (Nat.div_lt_iff_lt_mul one_le_blockSteps).mpr ht

private theorem stepMod_lt {t : ℕ} : t % blockSteps < blockSteps :=
  Nat.mod_lt t one_le_blockSteps

namespace ReturnPath

/-- Total number of underlying interval steps $L = N \cdot \tau$ of a first-return path. -/
noncomputable def steps (γ : ReturnPath) : ℕ :=
  γ.blocks * blockSteps

/-- Definitional equality for `ReturnPath.steps`. -/
theorem steps_def (γ : ReturnPath) : γ.steps = γ.blocks * blockSteps :=
  rfl

/-- Every `ReturnPath` has at least one underlying interval step. -/
theorem one_le_steps (γ : ReturnPath) : 1 ≤ γ.steps :=
  Nat.mul_pos γ.one_le_blocks one_le_blockSteps

/-- Underlying interval step count `γ.steps` is positive. -/
theorem steps_pos (γ : ReturnPath) : 0 < γ.steps :=
  γ.one_le_steps

/-- Underlying interval state at step $0 \le s \le \gamma.\mathrm{steps}$: at $s = L$, returns
`baseState.1`; at $s < L$, decomposes $s = k N + t$ ($0 \le t < N$) and reads
`blockPathStates (blockTrace γ.choices k).1 (γ.choices k) t`. -/
noncomputable def states (γ : ReturnPath) (s : Fin (γ.steps + 1)) : Fin 19 :=
  if h : s.val < γ.steps then
    let k : Fin γ.blocks := ⟨s.val / blockSteps, (Nat.div_lt_iff_lt_mul one_le_blockSteps).mpr h⟩
    let t : Fin (blockSteps + 1) :=
      ⟨s.val % blockSteps, Nat.lt_trans (Nat.mod_lt _ one_le_blockSteps) (Nat.lt_succ_self _)⟩
    blockPathStates (blockTrace γ.choices k.castSucc).1 (γ.choices k) t
  else
    baseState.1

/-- Definitional equality for `ReturnPath.states`. -/
theorem states_def (γ : ReturnPath) (s : Fin (γ.steps + 1)) :
    γ.states s =
      if h : s.val < γ.steps then
        let k : Fin γ.blocks :=
          ⟨s.val / blockSteps, (Nat.div_lt_iff_lt_mul one_le_blockSteps).mpr h⟩
        let t : Fin (blockSteps + 1) :=
          ⟨s.val % blockSteps,
            Nat.lt_trans (Nat.mod_lt _ one_le_blockSteps) (Nat.lt_succ_self _)⟩
        blockPathStates (blockTrace γ.choices k.castSucc).1 (γ.choices k) t
      else
        baseState.1 :=
  rfl

/-- Assignment used at underlying step $0 \le s < \gamma.\mathrm{steps}$. -/
noncomputable def alphas (γ : ReturnPath) (s : Fin γ.steps) : Fin 4 :=
  let k : Fin γ.blocks := ⟨s.val / blockSteps, (Nat.div_lt_iff_lt_mul one_le_blockSteps).mpr s.isLt⟩
  chooseAssignment (blockTrace γ.choices k.castSucc).2

/-- Definitional equality for `ReturnPath.alphas`. -/
theorem alphas_def (γ : ReturnPath) (s : Fin γ.steps) :
    γ.alphas s =
      chooseAssignment (blockTrace γ.choices
        (⟨s.val / blockSteps, (Nat.div_lt_iff_lt_mul one_le_blockSteps).mpr s.isLt⟩ :
          Fin γ.blocks).castSucc).2 :=
  rfl

/-- Initial interval state of `γ` is `baseState.1`. -/
@[simp, grind =]
theorem states_zero (γ : ReturnPath) : γ.states 0 = baseState.1 := by
  have hpos : (0 : ℕ) < γ.steps := γ.steps_pos
  simp [states, hpos, Nat.zero_div, Nat.zero_mod]

/-- Final interval state of `γ` is `baseState.1`. -/
@[simp, grind =]
theorem states_last (γ : ReturnPath) : γ.states (Fin.last γ.steps) = baseState.1 := by
  simp [states]

/-- Block-boundary agreement between `γ.states` and `blockTrace γ.choices`: for all $0 \le k \le
\gamma.\mathrm{blocks}$, `γ.states ⟨k * blockSteps, ...⟩ = (blockTrace γ.choices k).1`. -/
theorem states_mul_blockSteps (γ : ReturnPath) (k : ℕ) (hk : k ≤ γ.blocks) :
    γ.states ⟨k * blockSteps, by
      have : k * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk
      exact Nat.lt_succ_of_le this⟩ =
      (blockTrace γ.choices ⟨k, Nat.lt_succ_of_le hk⟩).1 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have heq : (⟨γ.blocks * blockSteps, by
        have : γ.blocks * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps le_rfl
        exact Nat.lt_succ_of_le this⟩ : Fin (γ.steps + 1)) = Fin.last γ.steps :=
      Fin.ext rfl
    have hlast : (⟨γ.blocks, Nat.lt_succ_self γ.blocks⟩ : Fin (γ.blocks + 1)) = Fin.last γ.blocks :=
      Fin.ext rfl
    rw [heq, states_last, hlast, γ.return_last]
  · have hs : k * blockSteps < γ.steps :=
      (Nat.mul_lt_mul_right one_le_blockSteps).mpr hlt
    have hdiv : (k * blockSteps) / blockSteps = k := Nat.mul_div_left k one_le_blockSteps
    have hmod : (k * blockSteps) % blockSteps = 0 := Nat.mul_mod_left k blockSteps
    simp only [states, hs, ↓reduceDIte]
    have hkfin :
        (⟨(k * blockSteps) / blockSteps, blockIndex_lt_of_step hs⟩ : Fin γ.blocks).castSucc =
          ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext hdiv
    have htfin : (⟨(k * blockSteps) % blockSteps,
        Nat.lt_trans stepMod_lt (Nat.lt_succ_self blockSteps)⟩ : Fin (blockSteps + 1)) = 0 :=
      Fin.ext hmod
    rw [hkfin, htfin, blockPathStates_zero]

/-- Inside block `k : Fin γ.blocks` at offset `t : Fin (blockSteps + 1)`, `γ.states` matches
`blockPathStates (blockTrace γ.choices k.castSucc).1 (γ.choices k) t`. -/
theorem states_mul_add (γ : ReturnPath) (k : Fin γ.blocks) (t : Fin (blockSteps + 1)) :
    γ.states ⟨k.val * blockSteps + t.val, by
      have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
      have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
      have h2 : k.val * blockSteps + t.val ≤ (k.val + 1) * blockSteps := by
        rw [Nat.add_mul, one_mul]
        have ht : t.val ≤ blockSteps := Nat.lt_succ_iff.mp t.isLt
        omega
      exact Nat.lt_succ_of_le (h2.trans h1)⟩ =
      blockPathStates (blockTrace γ.choices k.castSucc).1 (γ.choices k) t := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp t.isLt) with ht_eq | ht_lt
  · have hlast : t = Fin.last blockSteps := Fin.ext ht_eq
    have hmul : k.val * blockSteps + t.val = (k.val + 1) * blockSteps := by
      rw [ht_eq, Nat.add_mul, one_mul]
    have hfin : (⟨k.val * blockSteps + t.val, by
        have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
        have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
        have h2 : k.val * blockSteps + t.val ≤ (k.val + 1) * blockSteps := by
          rw [Nat.add_mul, one_mul]
          have ht : t.val ≤ blockSteps := Nat.lt_succ_iff.mp t.isLt
          omega
        exact Nat.lt_succ_of_le (h2.trans h1)⟩ : Fin (γ.steps + 1)) =
        ⟨(k.val + 1) * blockSteps, by
          have : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps k.isLt
          exact Nat.lt_succ_of_le this⟩ := Fin.ext hmul
    rw [hfin, states_mul_blockSteps γ (k.val + 1) k.isLt, hlast]
    have hk_succ : (⟨k.val + 1, Nat.lt_succ_of_le k.isLt⟩ : Fin (γ.blocks + 1)) = k.succ :=
      Fin.ext rfl
    rw [hk_succ, blockTrace_succ, blockEndState_def]
  · have hs : k.val * blockSteps + t.val < γ.steps := by
      have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
      have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
      rw [Nat.add_mul, one_mul] at h1
      omega
    have hdiv : (k.val * blockSteps + t.val) / blockSteps = k.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ one_le_blockSteps, Nat.div_eq_of_lt ht_lt, zero_add]
    have hmod : (k.val * blockSteps + t.val) % blockSteps = t.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]
    simp only [states, hs, ↓reduceDIte]
    have hk0 : (⟨(k.val * blockSteps + t.val) / blockSteps,
        blockIndex_lt_of_step hs⟩ : Fin γ.blocks) = k := Fin.ext hdiv
    have htfin : (⟨(k.val * blockSteps + t.val) % blockSteps,
        Nat.lt_trans stepMod_lt (Nat.lt_succ_self blockSteps)⟩ : Fin (blockSteps + 1)) = t :=
      Fin.ext hmod
    rw [hk0, htfin]

/-- Every underlying transition $s \to s + 1$ of `γ` is allowed under `γ.alphas s`. -/
theorem isAllowedStep_states (γ : ReturnPath) (s : Fin γ.steps) :
    IsAllowedStep (γ.alphas s) (γ.states s.castSucc) (γ.states s.succ) := by
  let k : Fin γ.blocks := ⟨s.val / blockSteps, blockIndex_lt_of_step s.isLt⟩
  let t : Fin blockSteps := ⟨s.val % blockSteps, stepMod_lt⟩
  have hst : k.val * blockSteps + t.val = s.val := by
    have hdiv := Nat.div_add_mod s.val blockSteps
    have hmul : k.val * blockSteps = blockSteps * (s.val / blockSteps) := by
      simpa [k] using Nat.mul_comm (s.val / blockSteps) blockSteps
    have htval : t.val = s.val % blockSteps := rfl
    omega
  have hcs : s.castSucc =
      ⟨k.val * blockSteps + t.castSucc.val, by
        have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
        have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
        have h2 : k.val * blockSteps + t.castSucc.val ≤ (k.val + 1) * blockSteps := by
          rw [Nat.add_mul, one_mul]
          have ht : t.castSucc.val ≤ blockSteps := t.isLt.le
          omega
        exact Nat.lt_succ_of_le (h2.trans h1)⟩ := Fin.ext hst.symm
  have hsc : s.succ =
      ⟨k.val * blockSteps + t.succ.val, by
        have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
        have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
        have h2 : k.val * blockSteps + t.succ.val ≤ (k.val + 1) * blockSteps := by
          rw [Nat.add_mul, one_mul]
          have ht : t.succ.val ≤ blockSteps := Nat.succ_le_of_lt t.isLt
          omega
        exact Nat.lt_succ_of_le (h2.trans h1)⟩ := Fin.ext (by
    change s.val + 1 = k.val * blockSteps + (t.val + 1)
    omega)
  rw [hcs, hsc, states_mul_add, states_mul_add]
  exact γ.step_allowed k t

/-- Accumulated integer imbalance vector along the underlying steps `[0, m)` of `γ`. -/
noncomputable def imbalancePrefix (γ : ReturnPath) (m : ℕ) (hm : m ≤ γ.steps) : Fin 3 → ℤ :=
  baseState.2 + ∑ r : Fin m,
    stepImbalance (γ.alphas ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
      (γ.states ⟨r.val, Nat.lt_succ_of_lt (lt_of_lt_of_le r.isLt hm)⟩)

/-- Accumulated integer imbalance vector along the underlying steps $[0, s)$ of `γ`. -/
noncomputable def imbalanceAt (γ : ReturnPath) (s : Fin (γ.steps + 1)) : Fin 3 → ℤ :=
  γ.imbalancePrefix s.val (Nat.lt_succ_iff.mp s.isLt)

/-- Proof-irrelevance for `imbalancePrefix`. -/
theorem imbalancePrefix_congr (γ : ReturnPath) {m₁ m₂ : ℕ} (h12 : m₁ = m₂)
    (hm₁ : m₁ ≤ γ.steps) (hm₂ : m₂ ≤ γ.steps) :
    γ.imbalancePrefix m₁ hm₁ = γ.imbalancePrefix m₂ hm₂ := by
  subst h12
  rfl

/-- At step `0`, `imbalanceAt` is `baseState.2`. -/
@[simp, grind =]
theorem imbalanceAt_zero (γ : ReturnPath) : γ.imbalanceAt 0 = baseState.2 := by
  change baseState.2 + ∑ r : Fin 0, _ = baseState.2
  simp

/-- One-step recurrence for `imbalanceAt`. -/
theorem imbalanceAt_succ (γ : ReturnPath) (s : Fin γ.steps) :
    γ.imbalanceAt s.succ =
      γ.imbalanceAt s.castSucc + stepImbalance (γ.alphas s) (γ.states s.castSucc) := by
  simp only [imbalanceAt, imbalancePrefix, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.sum_univ_castSucc, add_assoc]
  rfl

/-- At block boundaries `k * blockSteps`, `imbalanceAt` equals the block-chain imbalance
`(blockTrace γ.choices k).2`. -/
theorem imbalanceAt_mul_blockSteps (γ : ReturnPath) (k : ℕ) (hk : k ≤ γ.blocks) :
    γ.imbalanceAt ⟨k * blockSteps, by
      have : k * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk
      exact Nat.lt_succ_of_le this⟩ =
      (blockTrace γ.choices ⟨k, Nat.lt_succ_of_le hk⟩).2 := by
  induction k with
  | zero =>
    have h0 : (⟨0 * blockSteps, by
        have : 0 * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk
        exact Nat.lt_succ_of_le this⟩ : Fin (γ.steps + 1)) = 0 := Fin.ext (Nat.zero_mul _)
    have h0' : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (γ.blocks + 1)) = 0 := Fin.ext rfl
    rw [h0, h0', imbalanceAt_zero]
    rfl
  | succ k ih =>
    have ih' := ih (by omega)
    let kFin : Fin γ.blocks := ⟨k, by omega⟩
    have hkm_le : k * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps (by omega)
    have hkp1m_le : (k + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk
    have hsplit :
        γ.imbalancePrefix ((k + 1) * blockSteps) hkp1m_le =
          γ.imbalancePrefix (k * blockSteps) hkm_le +
            ∑ t : Fin blockSteps,
              stepImbalance (chooseAssignment (blockTrace γ.choices kFin.castSucc).2)
                (blockPathStates (blockTrace γ.choices kFin.castSucc).1 (γ.choices kFin)
                  t.castSucc) := by
      have heq_len : k * blockSteps + blockSteps = (k + 1) * blockSteps := by
        rw [Nat.add_mul, one_mul]
      rw [γ.imbalancePrefix_congr heq_len.symm hkp1m_le (heq_len ▸ hkp1m_le)]
      simp only [imbalancePrefix, add_assoc]
      congr 1
      rw [Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hdiv : (k * blockSteps + t.val) / blockSteps = k := by
        rw [add_comm, Nat.add_mul_div_right _ _ one_le_blockSteps,
          Nat.div_eq_of_lt t.isLt, zero_add]
      have hk_eq : (⟨(Fin.natAdd (k * blockSteps) t).val / blockSteps,
          (Nat.div_lt_iff_lt_mul one_le_blockSteps).mpr
            (lt_of_lt_of_le (Fin.natAdd (k * blockSteps) t).isLt
              (heq_len ▸ hkp1m_le))⟩ : Fin γ.blocks) = kFin :=
        Fin.ext (by simp [Fin.val_natAdd, hdiv, kFin])
      have halpha : γ.alphas ⟨(Fin.natAdd (k * blockSteps) t).val,
          lt_of_lt_of_le (Fin.natAdd (k * blockSteps) t).isLt (heq_len ▸ hkp1m_le)⟩ =
          chooseAssignment (blockTrace γ.choices kFin.castSucc).2 := by
        simp only [alphas, hk_eq]
      have hst : γ.states ⟨(Fin.natAdd (k * blockSteps) t).val,
          Nat.lt_succ_of_lt (lt_of_lt_of_le (Fin.natAdd (k * blockSteps) t).isLt
            (heq_len ▸ hkp1m_le))⟩ =
          blockPathStates (blockTrace γ.choices kFin.castSucc).1 (γ.choices kFin) t.castSucc := by
        simpa [Fin.val_natAdd] using γ.states_mul_add kFin t.castSucc
      rw [halpha, hst]
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (γ.blocks + 1)) = kFin.succ := Fin.ext rfl
    have hcast : kFin.castSucc = ⟨k, Nat.lt_succ_of_le (by omega : k ≤ γ.blocks)⟩ := Fin.ext rfl
    rw [hsucc, blockTrace_succ, blockEndState_def, hcast]
    dsimp only
    change γ.imbalancePrefix ((k + 1) * blockSteps) hkp1m_le = _
    rw [hsplit]
    have ih'' : γ.imbalancePrefix (k * blockSteps) hkm_le =
        (blockTrace γ.choices ⟨k, Nat.lt_succ_of_le (by omega : k ≤ γ.blocks)⟩).2 := ih'
    rw [ih'', hcast]

/-- Within a block `k` at step offset `t : Fin blockSteps`, the assignment `γ.alphas` equals
`chooseAssignment` evaluated on `γ.imbalanceAt` at the block start `k * blockSteps`. -/
theorem alphas_eq_chooseAssignment_imbalanceAt (γ : ReturnPath) (s : Fin γ.steps) :
    γ.alphas s = chooseAssignment (γ.imbalanceAt ⟨(s.val / blockSteps) * blockSteps, by
      have hdiv_le : (s.val / blockSteps) * blockSteps ≤ s.val := Nat.div_mul_le_self _ _
      exact Nat.lt_succ_of_le (hdiv_le.trans s.isLt.le)⟩) := by
  have hk_le : s.val / blockSteps ≤ γ.blocks := (blockIndex_lt_of_step s.isLt).le
  rw [γ.imbalanceAt_mul_blockSteps (s.val / blockSteps) hk_le]
  rfl

/-- Total step imbalance across `γ.steps` vanishes because `blockTrace` returns to `baseState`. -/
theorem sum_stepImbalance_eq_zero (γ : ReturnPath) :
    ∑ s : Fin γ.steps, stepImbalance (γ.alphas s) (γ.states s.castSucc) = 0 := by
  have hlast := γ.imbalanceAt_mul_blockSteps γ.blocks le_rfl
  have hfl : (⟨γ.blocks, Nat.lt_succ_self γ.blocks⟩ : Fin (γ.blocks + 1)) = Fin.last γ.blocks :=
    Fin.ext rfl
  rw [hfl, γ.return_last] at hlast
  have heq : γ.imbalanceAt ⟨γ.blocks * blockSteps, by
      rw [steps_def]; omega⟩ =
      baseState.2 + ∑ s : Fin γ.steps, stepImbalance (γ.alphas s) (γ.states s.castSucc) := rfl
  rw [heq] at hlast
  simpa using hlast.symm

/-- Recorded multiplier list `[a₀, ..., a_{L-1}]` of a `ReturnPath`. -/
noncomputable def mults (γ : ReturnPath) : List ℕ :=
  pathMultipliers γ.states γ.alphas

/-- Definitional equality for `ReturnPath.mults`. -/
theorem mults_def (γ : ReturnPath) : γ.mults = pathMultipliers γ.states γ.alphas :=
  rfl

/-- Length of `γ.mults` equals `γ.steps`. -/
@[simp, grind =]
theorem mults_length (γ : ReturnPath) : γ.mults.length = γ.steps :=
  pathMultipliers_length _ _

/-- `γ.mults` is nonempty. -/
theorem mults_ne_nil (γ : ReturnPath) : γ.mults ≠ [] := by
  rw [← List.length_pos_iff, mults_length]
  exact γ.steps_pos

/-- Every multiplier in `γ.mults` is allowed in `{2, 3, 5, 9, 14}`. -/
theorem forall_isAllowedMultiplier_mults (γ : ReturnPath) :
    ∀ a ∈ γ.mults, isAllowedMultiplier a :=
  forall_isAllowedMultiplier_pathMultipliers γ.states γ.alphas

/-- Every multiplier in `γ.mults` is at least $2$. -/
theorem two_le_of_mem_mults (γ : ReturnPath) : ∀ a ∈ γ.mults, 2 ≤ a :=
  fun a ha ↦ two_le_of_isAllowedMultiplier (γ.forall_isAllowedMultiplier_mults a ha)

/-- Existence and uniqueness of the positive exponent $m \ge 1$ such that
`γ.mults.prod = qSlope ^ m`. -/
theorem exists_unique_exp (γ : ReturnPath) :
    ∃! m : ℕ, 1 ≤ m ∧ γ.mults.prod = qSlope ^ m := by
  obtain ⟨m, hm⟩ := exists_pathMultipliers_prod_eq_qSlope_pow γ.states γ.alphas
    γ.sum_stepImbalance_eq_zero
  have hm1 : 1 ≤ m := one_le_of_listProd_eq_qSlope_pow γ.mults_ne_nil
    γ.forall_isAllowedMultiplier_mults hm
  exact ⟨m, ⟨hm1, hm⟩, fun n ⟨_, hn⟩ ↦ qSlope_pow_inj.mp (hn.symm.trans hm)⟩

/-- Unique slope exponent $m \ge 1$ such that `γ.mults.prod = qSlope ^ m`. -/
noncomputable def exp (γ : ReturnPath) : ℕ :=
  Classical.choose γ.exists_unique_exp

/-- Definitional equality for `ReturnPath.exp`. -/
theorem exp_def (γ : ReturnPath) : γ.exp = Classical.choose γ.exists_unique_exp :=
  rfl

/-- Positivity $m \ge 1$ of `γ.exp`. -/
theorem one_le_exp (γ : ReturnPath) : 1 ≤ γ.exp :=
  (Classical.choose_spec γ.exists_unique_exp).1.1

/-- Slope identity $Q_\gamma = q^{m_\gamma}$. -/
@[simp, grind =]
theorem mults_prod_eq_qSlope_pow (γ : ReturnPath) : γ.mults.prod = qSlope ^ γ.exp :=
  (Classical.choose_spec γ.exists_unique_exp).1.2

/-- Prime-multiplicity bounds $L \le 69 m \le 2 L$ relating `γ.steps` and `γ.exp`. -/
theorem steps_le_sixty_nine_mul_exp (γ : ReturnPath) :
    γ.steps ≤ 69 * γ.exp ∧ 69 * γ.exp ≤ 2 * γ.steps := by
  simpa only [mults_length] using
    length_le_sixty_nine_mul_and_le_two_mul_length γ.forall_isAllowedMultiplier_mults
      γ.mults_prod_eq_qSlope_pow

/-- Block length bound `γ.blocks ≤ 69 * γ.exp`. -/
theorem blocks_le_sixty_nine_mul_exp (γ : ReturnPath) : γ.blocks ≤ 69 * γ.exp := by
  have h1 : γ.blocks ≤ γ.blocks * blockSteps := Nat.le_mul_of_pos_right γ.blocks one_le_blockSteps
  exact h1.trans γ.steps_le_sixty_nine_mul_exp.1

/-- Path transition probability along the blocks of `γ`. -/
noncomputable def prob (γ : ReturnPath) : ℝ :=
  ∏ k : Fin γ.blocks, blockPathWeight (blockTrace γ.choices k.castSucc) (γ.choices k)

/-- Definitional equality for `ReturnPath.prob`. -/
theorem prob_def (γ : ReturnPath) :
    γ.prob = ∏ k : Fin γ.blocks, blockPathWeight (blockTrace γ.choices k.castSucc) (γ.choices k) :=
  rfl

/-- Nonnegativity of `γ.prob`. -/
theorem prob_nonneg (γ : ReturnPath) : 0 ≤ γ.prob :=
  Finset.prod_nonneg fun _ _ ↦ blockPathWeight_nonneg _ _

private noncomputable def stepToBlockEquiv (b : ℕ) :
    Fin (b * blockSteps) ≃ Fin b × Fin blockSteps where
  toFun s :=
    ⟨⟨s.val / blockSteps, blockIndex_lt_of_step s.isLt⟩, ⟨s.val % blockSteps, stepMod_lt⟩⟩
  invFun p := ⟨p.1.val * blockSteps + p.2.val, by
    have h1 : (p.1.val + 1) * blockSteps ≤ b * blockSteps :=
      Nat.mul_le_mul_right blockSteps p.1.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega⟩
  left_inv s := Fin.ext <| by
    have hdiv := Nat.div_add_mod s.val blockSteps
    linarith [Nat.mul_comm blockSteps (s.val / blockSteps)]
  right_inv p := by
    ext
    · change (p.1.val * blockSteps + p.2.val) / blockSteps = p.1.val
      rw [add_comm, Nat.add_mul_div_right _ _ one_le_blockSteps,
        Nat.div_eq_of_lt p.2.isLt, zero_add]
    · change (p.1.val * blockSteps + p.2.val) % blockSteps = p.2.val
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

private noncomputable def blockStepWeight (γ : ReturnPath) (p : Fin γ.blocks × Fin blockSteps) :
    ℝ :=
  let x := blockTrace γ.choices p.1.castSucc
  transMatrix (chooseAssignment x.2)
    (blockPathStates x.1 (γ.choices p.1) p.2.castSucc)
    (blockPathStates x.1 (γ.choices p.1) p.2.succ)

/-- Splitting the product of `γ.steps` transition weights across blocks equals `γ.prob`. -/
theorem prod_transMatrix_states_eq_prob (γ : ReturnPath) :
    ∏ s : Fin γ.steps, transMatrix (γ.alphas s) (γ.states s.castSucc) (γ.states s.succ) =
      γ.prob := by
  rw [prob_def]
  let he : Fin γ.steps ≃ Fin γ.blocks × Fin blockSteps := stepToBlockEquiv γ.blocks
  have hcongr : ∀ s : Fin γ.steps,
      transMatrix (γ.alphas s) (γ.states s.castSucc) (γ.states s.succ) =
        blockStepWeight γ (he s) := by
    intro s
    let k : Fin γ.blocks := (he s).1
    let t : Fin blockSteps := (he s).2
    have hst : k.val * blockSteps + t.val = s.val := congrArg Fin.val (he.left_inv s)
    have hcs : s.castSucc =
        ⟨k.val * blockSteps + t.castSucc.val, by
          have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
          have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
          have h2 : k.val * blockSteps + t.castSucc.val ≤ (k.val + 1) * blockSteps := by
            rw [Nat.add_mul, one_mul]
            have ht : t.castSucc.val ≤ blockSteps := t.isLt.le
            omega
          exact Nat.lt_succ_of_le (h2.trans h1)⟩ := Fin.ext hst.symm
    have hsc : s.succ =
        ⟨k.val * blockSteps + t.succ.val, by
          have hk1 : k.val + 1 ≤ γ.blocks := k.isLt
          have h1 : (k.val + 1) * blockSteps ≤ γ.steps := Nat.mul_le_mul_right blockSteps hk1
          have h2 : k.val * blockSteps + t.succ.val ≤ (k.val + 1) * blockSteps := by
            rw [Nat.add_mul, one_mul]
            have ht : t.succ.val ≤ blockSteps := Nat.succ_le_of_lt t.isLt
            omega
          exact Nat.lt_succ_of_le (h2.trans h1)⟩ := Fin.ext (by
      change s.val + 1 = k.val * blockSteps + (t.val + 1)
      omega)
    rw [hcs, hsc, states_mul_add, states_mul_add]
    rfl
  rw [Finset.prod_congr rfl fun s _ ↦ hcongr s]
  rw [Fintype.prod_equiv he (fun s ↦ blockStepWeight γ (he s)) (blockStepWeight γ) fun _ ↦ rfl,
    Fintype.prod_prod_type]
  rfl

/-- **Reciprocal-slope return law (`\label{eq:telescope}`):** $\mathbb{P}(\gamma) =
(q^{m_\gamma})^{-1}$. -/
theorem prob_eq_inv_qSlope_pow (γ : ReturnPath) : γ.prob = ((qSlope ^ γ.exp : ℕ) : ℝ)⁻¹ := by
  rw [← γ.prod_transMatrix_states_eq_prob,
    prod_transMatrix_return_eq_inv_pathMultipliers_prod γ.states γ.alphas γ.isAllowedStep_states
      (by simp [states_last, states_zero]),
    ← mults_def, mults_prod_eq_qSlope_pow]

end ReturnPath

end Papers.arxiv_2608_07910
