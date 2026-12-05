module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Bienkowski, Julien Dallot, Dominik
   Danelski, Maciej Pacut, Stefan Schmid, "Competitive Transaction Admission in PCNs: Online
   Knapsack with Positive and Negative Items", arXiv:2604.08205,
   https://arxiv.org/abs/2604.08205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Online Knapsack with Positive and Negative Items: Model

This module formalizes the online knapsack model with signed items and competitive analysis
framework from Section 3 of Bienkowski, Dallot, Danelski, Pacut, and
Schmid, *Competitive Transaction Admission in PCNs: Online Knapsack with Positive and Negative
Items* (`arXiv:2604.08205`).

## Main definitions

* `Papers.arxiv_2604_08205.ValidItem`, `ValidSeq`, `ValidState`: item size bounds `[1, m]`
  and knapsack capacity bounds `[-B, B]`.
* `Papers.arxiv_2604_08205.ValidSchedule`, `scheduleState`, `scheduleGain`, `optGain`:
  offline feasibility, state evolution, gain, and optimal offline gain `OPT(σ)`.
* `Papers.arxiv_2604_08205.DetAlg`, `DetAlg.ofMemoryless`: deterministic online algorithms
  (history-dependent, with a helper constructor for memoryless state-based rules).
* `Papers.arxiv_2604_08205.RandAlg`, `RandAlg.expectedGain`: randomized online algorithms
  against an oblivious adversary, modeled as discrete mixtures (`PMF`) of deterministic
  online algorithms.
* `Papers.arxiv_2604_08205.DetAlg.IsCompetitiveFrom`, `DetAlg.IsCompetitive`,
  `RandAlg.IsCompetitiveFrom`, `RandAlg.IsCompetitive`: competitive analysis in maximization
  form `c * ALG(σ) ≥ OPT(σ) - β`.

## Main results

* `Papers.arxiv_2604_08205.scheduleGain_le_optGain`,
  `Papers.arxiv_2604_08205.exists_validSchedule_optGain`: characterization of `optGain` as
  the maximum gain over valid offline schedules.
* `Papers.arxiv_2604_08205.DetAlg.runChoices_append`,
  `Papers.arxiv_2604_08205.DetAlg.gain_append`: online causality and gain additivity.
* `Papers.arxiv_2604_08205.RandAlg.expectedGain_pure`,
  `Papers.arxiv_2604_08205.RandAlg.isCompetitiveFrom_pure_iff`: embedding of deterministic
  algorithms as point-mass randomized algorithms.
-/

public section

namespace Papers.arxiv_2604_08205

/-! ### Items, sequences, states, and offline schedules -/

/-- An item `x : ℝ` is valid for maximum absolute size `m` if `1 ≤ |x| ≤ m`. -/
@[expose] def ValidItem (m x : ℝ) : Prop :=
  1 ≤ |x| ∧ |x| ≤ m

/-- A sequence of items is valid for maximum absolute size `m` if every item is valid. -/
@[expose] def ValidSeq (m : ℝ) (σ : List ℝ) : Prop :=
  ∀ x ∈ σ, ValidItem m x

/-- A knapsack state `s` is valid for capacity `B` if `s ∈ [-B, B]`, i.e., `|s| ≤ B`. -/
@[expose] def ValidState (B s : ℝ) : Prop :=
  |s| ≤ B

theorem validState_iff {B s : ℝ} : ValidState B s ↔ -B ≤ s ∧ s ≤ B :=
  abs_le

theorem validState_zero {B : ℝ} (hB : 0 ≤ B) : ValidState B 0 := by
  simpa [ValidState] using hB

@[simp] theorem validState_neg_iff {B s : ℝ} : ValidState B (-s) ↔ ValidState B s := by
  simp [ValidState]

theorem validItem_of_pos {m x : ℝ} (h1 : 1 ≤ x) (hm : x ≤ m) : ValidItem m x := by
  refine ⟨?_, ?_⟩ <;> rwa [abs_of_nonneg (by linarith)]

theorem validItem_of_neg {m x : ℝ} (h1 : 1 ≤ -x) (hm : -x ≤ m) : ValidItem m x := by
  refine ⟨?_, ?_⟩ <;> rwa [abs_of_neg (by linarith)]

theorem validSeq_nil (m : ℝ) : ValidSeq m [] := by
  intro x hx
  simp at hx

theorem validSeq_cons {m x : ℝ} {σ : List ℝ} :
    ValidSeq m (x :: σ) ↔ ValidItem m x ∧ ValidSeq m σ := by
  simp [ValidSeq]

theorem validSeq_append {m : ℝ} {σ₁ σ₂ : List ℝ} :
    ValidSeq m (σ₁ ++ σ₂) ↔ ValidSeq m σ₁ ∧ ValidSeq m σ₂ := by
  simp only [ValidSeq, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h₁, h₂⟩ x (hx | hx)
    · exact h₁ x hx
    · exact h₂ x hx

theorem validSeq_replicate {m x : ℝ} (n : ℕ) (hx : ValidItem m x) :
    ValidSeq m (List.replicate n x) := by
  intro y hy
  rw [List.mem_replicate] at hy
  exact hy.2 ▸ hx

theorem validItem_neg {m x : ℝ} (hx : ValidItem m x) : ValidItem m (-x) := by
  simpa [ValidItem, abs_neg] using hx

theorem validSeq_map_neg {m : ℝ} {σ : List ℝ} (hσ : ValidSeq m σ) :
    ValidSeq m (σ.map Neg.neg) := by
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact validItem_neg (hσ x hx)

/-- Update the knapsack state after deciding whether to accept item `x`. -/
@[expose] def stepState (s x : ℝ) (acc : Bool) : ℝ :=
  if acc then s + x else s

@[simp] theorem stepState_true (s x : ℝ) : stepState s x true = s + x := rfl

@[simp] theorem stepState_false (s x : ℝ) : stepState s x false = s := rfl

theorem stepState_neg (s x : ℝ) (c : Bool) :
    stepState (-s) (-x) c = -stepState s x c := by
  cases c <;> simp [stepState]
  ring

/-- Final knapsack state after processing `σ` with acceptance decisions `choices` from `s₀`. -/
@[expose] def scheduleState : ℝ → List ℝ → List Bool → ℝ
  | s, [], _ => s
  | s, _, [] => s
  | s, x :: σ, c :: cs => scheduleState (stepState s x c) σ cs

@[simp] theorem scheduleState_nil (s : ℝ) : scheduleState s [] [] = s := rfl

@[simp] theorem scheduleState_cons (s x : ℝ) (σ : List ℝ) (c : Bool) (cs : List Bool) :
    scheduleState s (x :: σ) (c :: cs) = scheduleState (stepState s x c) σ cs := rfl

theorem scheduleState_append (s : ℝ) {σ₁ σ₂ : List ℝ} {cs₁ cs₂ : List Bool}
    (hlen : cs₁.length = σ₁.length) :
    scheduleState s (σ₁ ++ σ₂) (cs₁ ++ cs₂) =
      scheduleState (scheduleState s σ₁ cs₁) σ₂ cs₂ := by
  induction σ₁ generalizing s cs₁ with
  | nil =>
    cases cs₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x σ₁ ih =>
    cases cs₁ with
    | nil => simp at hlen
    | cons c cs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact ih (stepState s x c) hlen

/-- Total number of accepted items in an acceptance schedule. -/
@[expose] def scheduleGain (choices : List Bool) : ℕ :=
  choices.count true

@[simp] theorem scheduleGain_nil : scheduleGain [] = 0 := rfl

@[simp] theorem scheduleGain_cons (c : Bool) (cs : List Bool) :
    scheduleGain (c :: cs) = (if c then 1 else 0) + scheduleGain cs := by
  cases c <;> simp [scheduleGain, Nat.add_comm]

theorem scheduleGain_append (cs₁ cs₂ : List Bool) :
    scheduleGain (cs₁ ++ cs₂) = scheduleGain cs₁ + scheduleGain cs₂ := by
  simp [scheduleGain, List.count_append]

theorem scheduleGain_le_length (choices : List Bool) : scheduleGain choices ≤ choices.length :=
  List.count_le_length

/-- A schedule `choices` is valid for capacity `B`, initial state `s₀`, and item sequence `σ`
if `choices` has the same length as `σ`, starts in `[-B, B]`, and keeps the state in
`[-B, B]` after every step. -/
@[expose] def ValidSchedule (B : ℝ) : ℝ → List ℝ → List Bool → Prop
  | s, [], [] => ValidState B s
  | s, x :: σ, c :: cs => ValidState B s ∧ ValidSchedule B (stepState s x c) σ cs
  | _, _, _ => False

theorem validSchedule_nil_iff {B s : ℝ} :
    ValidSchedule B s [] [] ↔ ValidState B s := Iff.rfl

theorem validSchedule_cons_iff {B s x : ℝ} {σ : List ℝ} {c : Bool} {cs : List Bool} :
    ValidSchedule B s (x :: σ) (c :: cs) ↔
      ValidState B s ∧ ValidSchedule B (stepState s x c) σ cs := Iff.rfl

theorem ValidSchedule.length_eq {B s : ℝ} {σ : List ℝ} {cs : List Bool}
    (h : ValidSchedule B s σ cs) : cs.length = σ.length := by
  induction σ generalizing s cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons x σ ih =>
    cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      simp [ih h.2]

theorem ValidSchedule.init_valid {B s : ℝ} {σ : List ℝ} {cs : List Bool}
    (h : ValidSchedule B s σ cs) : ValidState B s := by
  cases σ with
  | nil =>
    cases cs with
    | nil => exact h
    | cons _ _ => exact False.elim h
  | cons x σ =>
    cases cs with
    | nil => exact False.elim h
    | cons c cs => exact h.1

theorem ValidSchedule.final_valid {B s : ℝ} {σ : List ℝ} {cs : List Bool}
    (h : ValidSchedule B s σ cs) : ValidState B (scheduleState s σ cs) := by
  induction σ generalizing s cs with
  | nil =>
    cases cs with
    | nil => exact h
    | cons _ _ => exact False.elim h
  | cons x σ ih =>
    cases cs with
    | nil => exact False.elim h
    | cons c cs => exact ih h.2

theorem ValidSchedule.append {B s : ℝ} {σ₁ σ₂ : List ℝ} {cs₁ cs₂ : List Bool}
    (h₁ : ValidSchedule B s σ₁ cs₁)
    (h₂ : ValidSchedule B (scheduleState s σ₁ cs₁) σ₂ cs₂) :
    ValidSchedule B s (σ₁ ++ σ₂) (cs₁ ++ cs₂) := by
  induction σ₁ generalizing s cs₁ with
  | nil =>
    cases cs₁ with
    | nil => exact h₂
    | cons _ _ => exact False.elim h₁
  | cons x σ₁ ih =>
    cases cs₁ with
    | nil => exact False.elim h₁
    | cons c cs₁ => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem validSchedule_append_iff {B s : ℝ} {σ₁ σ₂ : List ℝ} {cs₁ cs₂ : List Bool}
    (hlen : cs₁.length = σ₁.length) :
    ValidSchedule B s (σ₁ ++ σ₂) (cs₁ ++ cs₂) ↔
      ValidSchedule B s σ₁ cs₁ ∧ ValidSchedule B (scheduleState s σ₁ cs₁) σ₂ cs₂ := by
  induction σ₁ generalizing s cs₁ with
  | nil =>
    cases cs₁ with
    | nil =>
      constructor
      · intro h
        exact ⟨h.init_valid, h⟩
      · exact fun h => h.2
    | cons _ _ => simp at hlen
  | cons x σ₁ ih =>
    cases cs₁ with
    | nil => simp at hlen
    | cons c cs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, validSchedule_cons_iff, scheduleState_cons, ih hlen]
      tauto

theorem validSchedule_replicate_false {B s : ℝ} (hs : ValidState B s) (σ : List ℝ) :
    ValidSchedule B s σ (List.replicate σ.length false) := by
  induction σ with
  | nil => exact hs
  | cons x σ ih => exact ⟨hs, ih⟩

theorem scheduleState_replicate_false (s : ℝ) (σ : List ℝ) :
    scheduleState s σ (List.replicate σ.length false) = s := by
  induction σ with
  | nil => rfl
  | cons x σ ih => exact ih

theorem scheduleGain_replicate_false (n : ℕ) :
    scheduleGain (List.replicate n false) = 0 := by
  simp [scheduleGain, List.count_replicate]

theorem scheduleGain_replicate_true (n : ℕ) :
    scheduleGain (List.replicate n true) = n := by
  simp [scheduleGain]

theorem scheduleState_neg (s : ℝ) (σ : List ℝ) (cs : List Bool) :
    scheduleState (-s) (σ.map Neg.neg) cs = -(scheduleState s σ cs) := by
  induction σ generalizing s cs with
  | nil =>
    cases cs <;> rfl
  | cons x σ ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [List.map_cons, scheduleState_cons]
      have hstep : stepState (-s) (-x) c = -(stepState s x c) := by
        cases c
        · simp [stepState]
        · simp [stepState]; ring
      rw [hstep, ih]

theorem validSchedule_neg_iff {B s : ℝ} {σ : List ℝ} {cs : List Bool} :
    ValidSchedule B (-s) (σ.map Neg.neg) cs ↔ ValidSchedule B s σ cs := by
  induction σ generalizing s cs with
  | nil =>
    cases cs with
    | nil => simp [ValidSchedule, ValidState]
    | cons _ _ => simp [ValidSchedule]
  | cons x σ ih =>
    cases cs with
    | nil => simp [ValidSchedule]
    | cons c cs =>
      simp only [List.map_cons, validSchedule_cons_iff]
      have hstep : stepState (-s) (-x) c = -(stepState s x c) := by
        cases c
        · simp [stepState]
        · simp [stepState]; ring
      rw [hstep, ih]
      simp [ValidState]

/-- The optimal offline gain `OPT(σ)` starting from initial state `s₀` with capacity `B`:
the supremum of `scheduleGain choices` over all valid offline schedules `choices`. -/
noncomputable def optGain (B s₀ : ℝ) (σ : List ℝ) : ℕ :=
  sSup { k : ℕ | ∃ cs, ValidSchedule B s₀ σ cs ∧ scheduleGain cs = k }

private theorem optGain_bddAbove (B s₀ : ℝ) (σ : List ℝ) :
    BddAbove { k : ℕ | ∃ cs, ValidSchedule B s₀ σ cs ∧ scheduleGain cs = k } := by
  refine ⟨σ.length, ?_⟩
  rintro k ⟨cs, hcs, rfl⟩
  exact (scheduleGain_le_length cs).trans_eq hcs.length_eq

theorem scheduleGain_le_optGain {B s₀ : ℝ} {σ : List ℝ} {cs : List Bool}
    (h : ValidSchedule B s₀ σ cs) :
    scheduleGain cs ≤ optGain B s₀ σ :=
  le_csSup (optGain_bddAbove B s₀ σ) ⟨cs, h, rfl⟩

theorem optGain_le_length (B s₀ : ℝ) (σ : List ℝ) : optGain B s₀ σ ≤ σ.length := by
  by_cases hne : { k : ℕ | ∃ cs, ValidSchedule B s₀ σ cs ∧ scheduleGain cs = k }.Nonempty
  · exact csSup_le hne (by
      rintro k ⟨cs, hcs, rfl⟩
      exact (scheduleGain_le_length cs).trans_eq hcs.length_eq)
  · rw [optGain, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

theorem exists_validSchedule_optGain {B s₀ : ℝ} (hs₀ : ValidState B s₀) (σ : List ℝ) :
    ∃ cs, ValidSchedule B s₀ σ cs ∧ scheduleGain cs = optGain B s₀ σ := by
  have hne : { k : ℕ | ∃ cs, ValidSchedule B s₀ σ cs ∧ scheduleGain cs = k }.Nonempty :=
    ⟨0, List.replicate σ.length false, validSchedule_replicate_false hs₀ σ,
      scheduleGain_replicate_false σ.length⟩
  exact Nat.sSup_mem hne (optGain_bddAbove B s₀ σ)

theorem optGain_neg (B s₀ : ℝ) (σ : List ℝ) :
    optGain B (-s₀) (σ.map Neg.neg) = optGain B s₀ σ := by
  simp only [optGain, validSchedule_neg_iff]

/-! ### Deterministic online algorithms -/

/-- A deterministic online algorithm for the signed knapsack problem with capacity `B` and
maximum absolute item size `m`. Given initial state `s₀`, prefix of previously revealed items
`hist`, and the incoming item `x`, `decide s₀ hist x` returns `true` to accept or `false` to
reject, and must produce a valid schedule on every valid initial state and valid sequence. -/
@[ext] structure DetAlg (B m : ℝ) where
  /-- Online decision rule depending only on initial state, past items, and current item. -/
  decide : ℝ → List ℝ → ℝ → Bool
  /-- Soundness: the induced schedule stays in `[-B, B]` on all valid inputs. -/
  valid_run : ∀ s₀, ValidState B s₀ → ∀ σ, ValidSeq m σ →
    ValidSchedule B s₀ σ
      ((List.range σ.length).map fun i => decide s₀ (σ.take i) (σ.getD i 0))

namespace DetAlg

variable {B m : ℝ} (A : DetAlg B m)

/-- Run `A` from initial state `s₀` and already-seen prefix `hist` on remaining items `rest`. -/
@[expose] def runChoicesFrom (s₀ : ℝ) : List ℝ → List ℝ → List Bool
  | _, [] => []
  | hist, x :: rest => A.decide s₀ hist x :: runChoicesFrom s₀ (hist ++ [x]) rest

/-- Decisions made by `A` on sequence `σ` starting from `s₀`. -/
@[expose] def runChoices (s₀ : ℝ) (σ : List ℝ) : List Bool :=
  A.runChoicesFrom s₀ [] σ

/-- Number of items accepted by `A` on `σ` starting from `s₀`. -/
@[expose] def gain (s₀ : ℝ) (σ : List ℝ) : ℕ :=
  scheduleGain (A.runChoices s₀ σ)

/-- Final knapsack state of `A` after serving `σ` starting from `s₀`. -/
@[expose] def finalState (s₀ : ℝ) (σ : List ℝ) : ℝ :=
  scheduleState s₀ σ (A.runChoices s₀ σ)

@[simp] theorem runChoicesFrom_nil (s₀ : ℝ) (hist : List ℝ) :
    A.runChoicesFrom s₀ hist [] = [] := rfl

@[simp] theorem runChoices_nil (s₀ : ℝ) : A.runChoices s₀ [] = [] := rfl

@[simp] theorem gain_nil (s₀ : ℝ) : A.gain s₀ [] = 0 := rfl

theorem gain_eq_of_runChoices_eq {A₁ A₂ : DetAlg B m} {s₁ s₂ : ℝ} {σ₁ σ₂ : List ℝ}
    (h : A₁.runChoices s₁ σ₁ = A₂.runChoices s₂ σ₂) :
    A₁.gain s₁ σ₁ = A₂.gain s₂ σ₂ :=
  congrArg scheduleGain h

@[simp] theorem length_runChoicesFrom (s₀ : ℝ) (hist rest : List ℝ) :
    (A.runChoicesFrom s₀ hist rest).length = rest.length := by
  induction rest generalizing hist with
  | nil => rfl
  | cons x rest ih => simp [runChoicesFrom, ih]

@[simp] theorem length_runChoices (s₀ : ℝ) (σ : List ℝ) :
    (A.runChoices s₀ σ).length = σ.length :=
  A.length_runChoicesFrom s₀ [] σ

theorem gain_le_length (s₀ : ℝ) (σ : List ℝ) : A.gain s₀ σ ≤ σ.length :=
  (scheduleGain_le_length _).trans_eq (A.length_runChoices s₀ σ)

/-- **Online causality**: `A`'s choices on `σ₁ ++ σ₂` extend its choices on `σ₁` without
depending on `σ₂`. -/
theorem runChoicesFrom_append (s₀ : ℝ) (hist σ₁ σ₂ : List ℝ) :
    A.runChoicesFrom s₀ hist (σ₁ ++ σ₂) =
      A.runChoicesFrom s₀ hist σ₁ ++ A.runChoicesFrom s₀ (hist ++ σ₁) σ₂ := by
  induction σ₁ generalizing hist with
  | nil => simp [runChoicesFrom]
  | cons x σ₁ ih =>
    simp [runChoicesFrom, ih, List.append_assoc]

theorem runChoices_append (s₀ : ℝ) (σ₁ σ₂ : List ℝ) :
    A.runChoices s₀ (σ₁ ++ σ₂) =
      A.runChoices s₀ σ₁ ++ A.runChoicesFrom s₀ σ₁ σ₂ := by
  simpa [runChoices] using A.runChoicesFrom_append s₀ [] σ₁ σ₂

theorem gain_append (s₀ : ℝ) (σ₁ σ₂ : List ℝ) :
    A.gain s₀ (σ₁ ++ σ₂) =
      A.gain s₀ σ₁ + scheduleGain (A.runChoicesFrom s₀ σ₁ σ₂) := by
  rw [gain, runChoices_append, scheduleGain_append, gain]

theorem finalState_append (s₀ : ℝ) (σ₁ σ₂ : List ℝ) :
    A.finalState s₀ (σ₁ ++ σ₂) =
      scheduleState (A.finalState s₀ σ₁) σ₂ (A.runChoicesFrom s₀ σ₁ σ₂) := by
  rw [finalState, runChoices_append, scheduleState_append s₀ (A.length_runChoices s₀ σ₁),
    finalState]

private theorem runChoicesFrom_eq_range_map (s₀ : ℝ) (hist rest : List ℝ) :
    A.runChoicesFrom s₀ hist rest =
      (List.range rest.length).map fun i => A.decide s₀ (hist ++ rest.take i) (rest.getD i 0) := by
  induction rest generalizing hist with
  | nil => rfl
  | cons x rest ih =>
    rw [runChoicesFrom, ih (hist ++ [x]), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.take_zero, List.append_nil, List.getD_cons_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp [Function.comp, List.append_assoc]

theorem runChoices_eq_range_map (s₀ : ℝ) (σ : List ℝ) :
    A.runChoices s₀ σ =
      (List.range σ.length).map fun i => A.decide s₀ (σ.take i) (σ.getD i 0) := by
  simpa [runChoices] using A.runChoicesFrom_eq_range_map s₀ [] σ

/-- Running `A` on any valid initial state and valid sequence yields a valid schedule. -/
theorem validSchedule_runChoices {s₀ : ℝ} (hs₀ : ValidState B s₀) {σ : List ℝ}
    (hσ : ValidSeq m σ) :
    ValidSchedule B s₀ σ (A.runChoices s₀ σ) := by
  rw [A.runChoices_eq_range_map]
  exact A.valid_run s₀ hs₀ σ hσ

theorem validState_finalState {s₀ : ℝ} (hs₀ : ValidState B s₀) {σ : List ℝ}
    (hσ : ValidSeq m σ) :
    ValidState B (A.finalState s₀ σ) :=
  (A.validSchedule_runChoices hs₀ hσ).final_valid

theorem gain_le_optGain {s₀ : ℝ} (hs₀ : ValidState B s₀) {σ : List ℝ} (hσ : ValidSeq m σ) :
    A.gain s₀ σ ≤ optGain B s₀ σ :=
  scheduleGain_le_optGain (A.validSchedule_runChoices hs₀ hσ)

/-- Competitive ratio for a fixed initial state `s₀` (maximization form, Section 3):
there exists `β` independent of `σ` such that `c * A.gain s₀ σ ≥ optGain B s₀ σ - β`. -/
@[expose] def IsCompetitiveFrom (s₀ : ℝ) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ σ, ValidSeq m σ → (optGain B s₀ σ : ℝ) - β ≤ c * (A.gain s₀ σ : ℝ)

/-- Uniform `c`-competitiveness over all valid initial states `s₀ ∈ [-B, B]`. -/
@[expose] def IsCompetitive (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ s₀, ValidState B s₀ → ∀ σ, ValidSeq m σ →
    (optGain B s₀ σ : ℝ) - β ≤ c * (A.gain s₀ σ : ℝ)

theorem IsCompetitive.toFrom {c : ℝ} (h : A.IsCompetitive c) {s₀ : ℝ} (hs₀ : ValidState B s₀) :
    A.IsCompetitiveFrom s₀ c := by
  rcases h with ⟨β, hβ⟩
  exact ⟨β, fun σ hσ => hβ s₀ hs₀ σ hσ⟩

/-! ### Memoryless state-based algorithms -/

/-- State evolution of a memoryless rule `rule : ℝ → ℝ → Bool` from `s₀` over `σ`. -/
@[expose] def memorylessState (rule : ℝ → ℝ → Bool) (s₀ : ℝ) (σ : List ℝ) : ℝ :=
  σ.foldl (fun s x => stepState s x (rule s x)) s₀

@[simp] theorem memorylessState_nil (rule : ℝ → ℝ → Bool) (s₀ : ℝ) :
    memorylessState rule s₀ [] = s₀ := rfl

@[simp] theorem memorylessState_cons (rule : ℝ → ℝ → Bool) (s₀ x : ℝ) (σ : List ℝ) :
    memorylessState rule s₀ (x :: σ) =
      memorylessState rule (stepState s₀ x (rule s₀ x)) σ := rfl

theorem memorylessState_append (rule : ℝ → ℝ → Bool) (s₀ : ℝ) (σ₁ σ₂ : List ℝ) :
    memorylessState rule s₀ (σ₁ ++ σ₂) =
      memorylessState rule (memorylessState rule s₀ σ₁) σ₂ :=
  List.foldl_append

/-- Choices produced by running a memoryless rule `rule` step-by-step from state `s`. -/
@[expose] def memorylessChoices (rule : ℝ → ℝ → Bool) : ℝ → List ℝ → List Bool
  | _, [] => []
  | s, x :: σ => rule s x :: memorylessChoices rule (stepState s x (rule s x)) σ

@[simp] theorem memorylessChoices_nil (rule : ℝ → ℝ → Bool) (s : ℝ) :
    memorylessChoices rule s [] = [] := rfl

@[simp] theorem memorylessChoices_cons (rule : ℝ → ℝ → Bool) (s x : ℝ) (σ : List ℝ) :
    memorylessChoices rule s (x :: σ) =
      rule s x :: memorylessChoices rule (stepState s x (rule s x)) σ := rfl

@[simp] theorem length_memorylessChoices (rule : ℝ → ℝ → Bool) (s : ℝ) (σ : List ℝ) :
    (memorylessChoices rule s σ).length = σ.length := by
  induction σ generalizing s with
  | nil => rfl
  | cons x σ ih => simp [memorylessChoices, ih]

theorem memorylessChoices_append (rule : ℝ → ℝ → Bool) (s : ℝ) (σ₁ σ₂ : List ℝ) :
    memorylessChoices rule s (σ₁ ++ σ₂) =
      memorylessChoices rule s σ₁ ++ memorylessChoices rule (memorylessState rule s σ₁) σ₂ := by
  induction σ₁ generalizing s with
  | nil => rfl
  | cons x σ₁ ih => simp [memorylessChoices, memorylessState, ih]

theorem scheduleState_memorylessChoices (rule : ℝ → ℝ → Bool) (s : ℝ) (σ : List ℝ) :
    scheduleState s σ (memorylessChoices rule s σ) = memorylessState rule s σ := by
  induction σ generalizing s with
  | nil => rfl
  | cons x σ ih => exact ih (stepState s x (rule s x))

theorem validSchedule_memorylessChoices {B m : ℝ} (rule : ℝ → ℝ → Bool)
    (hstep : ∀ s x, ValidState B s → ValidItem m x → ValidState B (stepState s x (rule s x)))
    {s : ℝ} (hs : ValidState B s) {σ : List ℝ} (hσ : ValidSeq m σ) :
    ValidSchedule B s σ (memorylessChoices rule s σ) := by
  induction σ generalizing s with
  | nil => exact hs
  | cons x σ ih =>
    rw [validSeq_cons] at hσ
    exact ⟨hs, ih (hstep s x hs hσ.1) hσ.2⟩

private theorem memorylessChoices_eq_range_map (rule : ℝ → ℝ → Bool) (s₀ : ℝ) (hist rest : List ℝ) :
    memorylessChoices rule (memorylessState rule s₀ hist) rest =
      (List.range rest.length).map fun i =>
        rule (memorylessState rule s₀ (hist ++ rest.take i)) (rest.getD i 0) := by
  induction rest generalizing hist with
  | nil => rfl
  | cons x rest ih =>
    rw [memorylessChoices_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.take_zero, List.append_nil, List.getD_cons_zero, List.cons.injEq, true_and]
    have hstep : stepState (memorylessState rule s₀ hist) x
        (rule (memorylessState rule s₀ hist) x) = memorylessState rule s₀ (hist ++ [x]) := by
      rw [memorylessState_append]
      rfl
    rw [hstep, ih (hist ++ [x])]
    refine List.map_congr_left fun i _ => ?_
    simp [Function.comp, List.append_assoc]

/-- Lift any capacity-preserving memoryless decision rule `rule : ℝ → ℝ → Bool` to a `DetAlg`. -/
@[expose] def ofMemoryless {B m : ℝ} (rule : ℝ → ℝ → Bool)
    (hstep : ∀ s x, ValidState B s → ValidItem m x → ValidState B (stepState s x (rule s x))) :
    DetAlg B m where
  decide s₀ hist x := rule (memorylessState rule s₀ hist) x
  valid_run s₀ hs₀ σ hσ := by
    have heq := memorylessChoices_eq_range_map rule s₀ [] σ
    simp only [memorylessState_nil, List.nil_append] at heq
    rw [← heq]
    exact validSchedule_memorylessChoices rule hstep hs₀ hσ

theorem runChoices_ofMemoryless {B m : ℝ} (rule : ℝ → ℝ → Bool)
    (hstep : ∀ s x, ValidState B s → ValidItem m x → ValidState B (stepState s x (rule s x)))
    (s₀ : ℝ) (σ : List ℝ) :
    (ofMemoryless rule hstep).runChoices s₀ σ = memorylessChoices rule s₀ σ := by
  rw [runChoices_eq_range_map]
  have heq := memorylessChoices_eq_range_map rule s₀ [] σ
  simpa [ofMemoryless] using heq.symm

theorem finalState_ofMemoryless {B m : ℝ} (rule : ℝ → ℝ → Bool)
    (hstep : ∀ s x, ValidState B s → ValidItem m x → ValidState B (stepState s x (rule s x)))
    (s₀ : ℝ) (σ : List ℝ) :
    (ofMemoryless rule hstep).finalState s₀ σ = memorylessState rule s₀ σ := by
  rw [finalState, runChoices_ofMemoryless, scheduleState_memorylessChoices]

theorem gain_ofMemoryless {B m : ℝ} (rule : ℝ → ℝ → Bool)
    (hstep : ∀ s x, ValidState B s → ValidItem m x → ValidState B (stepState s x (rule s x)))
    (s₀ : ℝ) (σ : List ℝ) :
    (ofMemoryless rule hstep).gain s₀ σ = scheduleGain (memorylessChoices rule s₀ σ) := by
  rw [gain, runChoices_ofMemoryless]

end DetAlg

/-! ### Randomized online algorithms (oblivious adversary) -/

/-- A randomized online algorithm against an oblivious adversary: a discrete (countably
supported) probability distribution (`PMF`) over deterministic online algorithms. -/
abbrev RandAlg (B m : ℝ) : Type := PMF (DetAlg B m)

namespace RandAlg

variable {B m : ℝ}

/-- Expected number of accepted items of randomized algorithm `μ` from initial state `s₀` on
input sequence `σ`. -/
@[expose] noncomputable def expectedGain (μ : RandAlg B m) (s₀ : ℝ) (σ : List ℝ) : ℝ :=
  ∑' A : DetAlg B m, (μ A).toReal * (A.gain s₀ σ : ℝ)

theorem summable_toReal (μ : RandAlg B m) : Summable (fun A => (μ A).toReal) := by
  refine ENNReal.summable_toReal ?_
  rw [μ.tsum_coe]
  exact ENNReal.one_ne_top

theorem tsum_toReal (μ : RandAlg B m) : (∑' A, (μ A).toReal) = 1 := by
  have h : ENNReal.ofReal (∑' A, (μ A).toReal) = ∑' A, μ A := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) (summable_toReal μ)]
    exact tsum_congr fun A => ENNReal.ofReal_toReal (μ.apply_ne_top A)
  rw [μ.tsum_coe] at h
  have hnn : 0 ≤ ∑' A, (μ A).toReal := tsum_nonneg fun _ => ENNReal.toReal_nonneg
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h

theorem summable_expectedGain (μ : RandAlg B m) (s₀ : ℝ) (σ : List ℝ) :
    Summable (fun A : DetAlg B m => (μ A).toReal * (A.gain s₀ σ : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun A => by positivity) (fun A => ?_)
    ((summable_toReal μ).mul_right (σ.length : ℝ))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.gain_le_length s₀ σ)) ENNReal.toReal_nonneg

theorem expectedGain_nonneg (μ : RandAlg B m) (s₀ : ℝ) (σ : List ℝ) :
    0 ≤ μ.expectedGain s₀ σ :=
  tsum_nonneg fun _ => by positivity

theorem expectedGain_le_length (μ : RandAlg B m) (s₀ : ℝ) (σ : List ℝ) :
    μ.expectedGain s₀ σ ≤ σ.length := by
  calc μ.expectedGain s₀ σ
      ≤ ∑' A : DetAlg B m, (μ A).toReal * (σ.length : ℝ) :=
        (summable_expectedGain μ s₀ σ).tsum_le_tsum
          (fun A => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.gain_le_length s₀ σ))
            ENNReal.toReal_nonneg)
          ((summable_toReal μ).mul_right _)
    _ = (∑' A : DetAlg B m, (μ A).toReal) * (σ.length : ℝ) := tsum_mul_right
    _ = σ.length := by rw [tsum_toReal, one_mul]

@[simp] theorem expectedGain_pure (A : DetAlg B m) (s₀ : ℝ) (σ : List ℝ) :
    expectedGain (PMF.pure A) s₀ σ = (A.gain s₀ σ : ℝ) := by
  rw [expectedGain, tsum_eq_single A]
  · simp
  · intro A' hA'
    simp [PMF.pure_apply, hA']

theorem mul_expectedGain (μ : RandAlg B m) (c s₀ : ℝ) (σ : List ℝ) :
    c * μ.expectedGain s₀ σ =
      ∑' A : DetAlg B m, c * ((μ A).toReal * (A.gain s₀ σ : ℝ)) := by
  rw [expectedGain, ← tsum_mul_left]

theorem ofReal_expectedGain (μ : RandAlg B m) (s₀ : ℝ) (σ : List ℝ) :
    ENNReal.ofReal (μ.expectedGain s₀ σ) =
      ∑' A : DetAlg B m, μ A * (A.gain s₀ σ : ENNReal) := by
  rw [expectedGain, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (μ.summable_expectedGain s₀ σ)]
  refine tsum_congr fun A => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (μ.apply_ne_top A), ENNReal.ofReal_natCast]

/-- Competitive ratio for a randomized algorithm `μ` from initial state `s₀` (Section 3):
there exists `β` independent of `σ` such that `c * E[μ(σ)] ≥ OPT(σ) - β`. -/
@[expose] def IsCompetitiveFrom (μ : RandAlg B m) (s₀ : ℝ) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ σ, ValidSeq m σ → (optGain B s₀ σ : ℝ) - β ≤ c * μ.expectedGain s₀ σ

/-- Uniform `c`-competitiveness of `μ` across all valid initial states `s₀ ∈ [-B, B]`. -/
@[expose] def IsCompetitive (μ : RandAlg B m) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ s₀, ValidState B s₀ → ∀ σ, ValidSeq m σ →
    (optGain B s₀ σ : ℝ) - β ≤ c * μ.expectedGain s₀ σ

theorem isCompetitiveFrom_pure_iff (A : DetAlg B m) (s₀ c : ℝ) :
    IsCompetitiveFrom (PMF.pure A) s₀ c ↔ A.IsCompetitiveFrom s₀ c := by
  simp [IsCompetitiveFrom, DetAlg.IsCompetitiveFrom]

theorem isCompetitive_pure_iff (A : DetAlg B m) (c : ℝ) :
    IsCompetitive (PMF.pure A) c ↔ A.IsCompetitive c := by
  simp [IsCompetitive, DetAlg.IsCompetitive]

end RandAlg

/-! ### Non-vacuity witness for the model -/

/-- The trivial reject-all algorithm is a valid deterministic algorithm for any `B ≥ 0`. -/
noncomputable def rejectAllAlg (B m : ℝ) : DetAlg B m :=
  DetAlg.ofMemoryless (fun _ _ => false) (fun _ _ hs _ => hs)

theorem model_nonvacuous :
    ValidState 10 0 ∧ ValidSeq 5 [3, -2, 4] ∧
      ValidSchedule 10 0 [3, -2, 4] [true, true, true] ∧
      optGain 10 0 [3, -2, 4] = 3 := by
  have hvs : ValidState 10 0 := by simp [ValidState]
  have hvseq : ValidSeq 5 [3, -2, 4] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  have hsched : ValidSchedule 10 0 [3, -2, 4] [true, true, true] := by
    simp [ValidSchedule, ValidState, stepState]
    norm_num
  refine ⟨hvs, hvseq, hsched, ?_⟩
  exact le_antisymm (optGain_le_length 10 0 [3, -2, 4]) (scheduleGain_le_optGain hsched)

end Papers.arxiv_2604_08205
