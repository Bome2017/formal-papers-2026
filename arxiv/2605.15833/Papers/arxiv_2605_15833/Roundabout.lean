module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Papers.arxiv_2605_15833.Tour

/-!
# Roundabout Exploration Process

This module formalizes Section 2.1 (*"Roundabout exploration process"*) of Ivan Lahtin and
Viktor Zamaraev,
*"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`):

* Movement phase (`agentMoves`, `agentState`) and visited state sets `D_i(t)` (`visitedStates`).
* Elimination phase (`IsRedundantIn`, `eliminateRedundant`, `activeAgents` `A(t)`).
* **Observation 2.1** (`\label{obs:all-states-visited}`, `biUnion_visitedStates_activeAgents`):
  for every `t`, `⋃_{a_i ∈ A(t)} D_i(t) = [N]`.
* **Lemma 2.2** (`\label{obs:diff-states}`, `agentState_injOn_activeAgents`):
  for every `t`, no two active agents are in the same state after step `t`.
* **Lemma 2.3** (`\label{obs:1-state-3-agents}`, `disjoint_three_visitedStates_activeAgents`):
  for every `t`, no state has been visited by three distinct active agents in `A(t)`.
* **Lemma 2.4** (`\label{lem:sum-of-states}`, `sum_card_visitedStates_activeAgents_le`):
  for every `t`, `∑_{a_i ∈ A(t)} |D_i(t)| ≤ 2N - |A(t)|`.
* **Lemma 2.5** (`\label{lem:agents-after-N-steps}`, `steps_le_of_card_activeAgents_ge`):
  if `N ≥ r ≥ 2k + 1` and `|A(t)| ≥ r`, then `t ≤ (2N - r) / (r - 2k)`.
* **Corollary 2.6** (`\label{cor:active-agents}`, `card_activeAgents_le_six_mul`):
  for `t = ⌊N / (2k)⌋`, at most `6k` agents remain active after `t` steps (`|A(t)| ≤ 6k`).
* **Lemma 2.7** (`\label{cl:interval-cover}`, `cico_subset_visitedStates_of_disjoint_activeAgents`):
  each active agent in `A(t)` covers the circular interval `[i_ℓ, i_{ℓ+1})_↻` up to the initial
  state of the next active agent along the DFS tour.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V} {N : ℕ}

/-! ### Phase 1: Movement of Virtual Agents Along the DFS Tour -/

/-- The number of forward moves performed by virtual agent `a_i` during the first `t` steps of
the roundabout exploration process on snapshot sequence `snap` (Section 2.1, p. 4). -/
noncomputable def agentMoves (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let m := agentMoves tour snap i t
    let q := advanceState i m
    @ite _ ((snap t).Adj (tour.vertex q) (tour.vertex (nextState q)))
      (Classical.propDecidable _) (m + 1) m

/-- The state `s_i(t) ∈ Fin N` of virtual agent `a_i` after step `t` of the roundabout exploration
process (Section 2.1, p. 4). -/
noncomputable def agentState (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) : Fin N :=
  advanceState i (agentMoves tour snap i t)

theorem agentState_def (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) (t : ℕ) :
    agentState tour snap i t = advanceState i (agentMoves tour snap i t) := by rfl

@[simp]
theorem agentMoves_zero (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) :
    agentMoves tour snap i 0 = 0 := by rfl

@[simp]
theorem agentState_zero (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) :
    agentState tour snap i 0 = i := by
  simp [agentState]

theorem agentMoves_succ (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) (t : ℕ) :
    agentMoves tour snap i (t + 1) =
      @ite _ ((snap t).Adj (tour.vertex (agentState tour snap i t))
          (tour.vertex (nextState (agentState tour snap i t))))
        (Classical.propDecidable _) (agentMoves tour snap i t + 1)
        (agentMoves tour snap i t) := by rfl

theorem agentMoves_succ_of_adj (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ)
    (hadj : (snap t).Adj (tour.vertex (agentState tour snap i t))
      (tour.vertex (nextState (agentState tour snap i t)))) :
    agentMoves tour snap i (t + 1) = agentMoves tour snap i t + 1 := by
  simp [agentMoves_succ, hadj]

theorem agentMoves_succ_of_not_adj (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ)
    (hadj : ¬ (snap t).Adj (tour.vertex (agentState tour snap i t))
      (tour.vertex (nextState (agentState tour snap i t)))) :
    agentMoves tour snap i (t + 1) = agentMoves tour snap i t := by
  simp [agentMoves_succ, hadj]

/-- Movement rule for `s_i(t + 1)` from `q = s_i(t)`: the agent advances to `nextState q` if and
only if the tour edge `e_q` is present in snapshot `G_{t+1}` (Section 2.1, p. 4). -/
theorem agentState_succ (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) (t : ℕ) :
    agentState tour snap i (t + 1) =
      @ite _ ((snap t).Adj (tour.vertex (agentState tour snap i t))
          (tour.vertex (nextState (agentState tour snap i t))))
        (Classical.propDecidable _) (nextState (agentState tour snap i t))
        (agentState tour snap i t) := by
  classical
  rw [agentState, agentMoves_succ]
  split_ifs with h
  · exact advanceState_succ i (agentMoves tour snap i t)
  · rfl

theorem agentState_succ_of_adj (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ)
    (hadj : (snap t).Adj (tour.vertex (agentState tour snap i t))
      (tour.vertex (nextState (agentState tour snap i t)))) :
    agentState tour snap i (t + 1) = nextState (agentState tour snap i t) := by
  simp [agentState_succ, hadj]

theorem agentState_succ_of_not_adj (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ)
    (hadj : ¬ (snap t).Adj (tour.vertex (agentState tour snap i t))
      (tour.vertex (nextState (agentState tour snap i t)))) :
    agentState tour snap i (t + 1) = agentState tour snap i t := by
  simp [agentState_succ, hadj]

theorem agentMoves_le (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) (t : ℕ) :
    agentMoves tour snap i t ≤ t := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [agentMoves_succ]
    split_ifs <;> omega

theorem agentMoves_mono (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N)
    {s t : ℕ} (hst : s ≤ t) :
    agentMoves tour snap i s ≤ agentMoves tour snap i t := by
  classical
  induction hst with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [agentMoves_succ]
    split_ifs <;> omega

/-- The set `D_i(t)` of states visited by agent `a_i` up to time `t`. Whenever the agent has made
fewer than `N` moves (in particular for all `t < N`, or whenever `|A(t)| ≥ 2`), `D_i(t)` is the
circular interval `[i, s_i(t)]_↻` (Section 2.1, p. 4). -/
noncomputable def visitedStates (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.image (fun d : Fin (agentMoves tour snap i t + 1) => advanceState i d.1)

theorem visitedStates_def (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) :
    visitedStates tour snap i t =
      Finset.univ.image (fun d : Fin (agentMoves tour snap i t + 1) => advanceState i d.1) := by rfl

theorem mem_visitedStates_iff (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) (x : Fin N) :
    x ∈ visitedStates tour snap i t ↔
      ∃ d ≤ agentMoves tour snap i t, advanceState i d = x := by
  rw [visitedStates, Finset.mem_image]
  constructor
  · rintro ⟨d, _, rfl⟩
    exact ⟨d.1, Nat.lt_succ_iff.mp d.2, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d, Nat.lt_succ_of_le hd⟩, Finset.mem_univ _, rfl⟩

@[simp]
theorem visitedStates_zero (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N) :
    visitedStates tour snap i 0 = {i} := by
  rw [visitedStates, agentMoves_zero, ← cicc_advanceState_eq_image i tour.pos,
    advanceState_zero, cicc_self]

theorem self_mem_visitedStates (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) :
    i ∈ visitedStates tour snap i t := by
  rw [visitedStates, Finset.mem_image]
  exact ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, advanceState_zero i⟩

theorem agentState_mem_visitedStates (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) :
    agentState tour snap i t ∈ visitedStates tour snap i t := by
  rw [visitedStates, Finset.mem_image]
  exact ⟨⟨agentMoves tour snap i t, Nat.lt_succ_self _⟩, Finset.mem_univ _, rfl⟩

theorem visitedStates_mono (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (i : Fin N)
    {s t : ℕ} (hst : s ≤ t) :
    visitedStates tour snap i s ⊆ visitedStates tour snap i t := by
  have hm := agentMoves_mono tour snap i hst
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
  rw [visitedStates, Finset.mem_image]
  exact ⟨⟨d.1, lt_of_lt_of_le d.2 (Nat.add_le_add_right hm 1)⟩, Finset.mem_univ _, rfl⟩

/-- When agent `a_i` has made fewer than `N` moves by step `t`, `D_i(t)` is equal to the circular
interval `[i, s_i(t)]_↻` (Section 2.1, p. 4). -/
theorem visitedStates_eq_cicc (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) (hm : agentMoves tour snap i t < N) :
    visitedStates tour snap i t = cicc i (agentState tour snap i t) := by
  rw [visitedStates, agentState, cicc_advanceState_eq_image i hm]

/-- When agent `a_i` has made at least `N - 1` moves by step `t`, `D_i(t)` covers all `[N]`. -/
theorem visitedStates_eq_univ_of_ge (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) (hm : N - 1 ≤ agentMoves tour snap i t) :
    visitedStates tour snap i t = Finset.univ := by
  ext x
  simp only [visitedStates, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  have hd : cdist i x < N := cdist_lt i x
  have hPos : 0 < N := tour.pos
  refine ⟨⟨cdist i x, by omega⟩, advanceState_cdist i x⟩

theorem card_visitedStates_eq_moves_add_one (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (i : Fin N) (t : ℕ) (hm : agentMoves tour snap i t < N) :
    (visitedStates tour snap i t).card = agentMoves tour snap i t + 1 := by
  rw [visitedStates_eq_cicc tour snap i t hm, agentState, card_cicc_advanceState i hm]

/-! ### Phase 2: Elimination of Redundant Agents -/

/-- An agent `i ∈ S` is redundant in `S` with respect to visited state sets `D` if `D i` is covered
by the union of `D j` over all other agents `j ∈ S \ {i}` (Section 2.1, p. 4). -/
def IsRedundantIn (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) (i : Fin N) : Prop :=
  D i ⊆ (S.erase i).biUnion D

@[simp]
theorem isRedundantIn_iff (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) (i : Fin N) :
    IsRedundantIn D S i ↔ D i ⊆ (S.erase i).biUnion D := by rfl

instance instDecidablePredIsRedundantIn (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    DecidablePred (IsRedundantIn D S) :=
  fun i => inferInstanceAs (Decidable (D i ⊆ (S.erase i).biUnion D))

/-- Iteratively remove a redundant agent from `S` until no redundant agent remains
(Section 2.1, p. 4). -/
def eliminateRedundant (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) :=
  let red := S.filter (IsRedundantIn D S)
  if h : red.Nonempty then
    have hmem : red.min' h ∈ S := (Finset.mem_filter.mp (Finset.min'_mem red h)).1
    have _hcard_lt : (S.erase (red.min' h)).card < S.card := Finset.card_erase_lt_of_mem hmem
    eliminateRedundant D (S.erase (red.min' h))
  else
    S
termination_by S.card

theorem eliminateRedundant_def (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    eliminateRedundant D S =
      let red := S.filter (IsRedundantIn D S)
      if h : red.Nonempty then
        eliminateRedundant D (S.erase (red.min' h))
      else
        S := by
  rw [eliminateRedundant]

theorem eliminateRedundant_subset (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    eliminateRedundant D S ⊆ S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    unfold eliminateRedundant
    dsimp
    split_ifs with h
    · have hmem : (S.filter (IsRedundantIn D S)).min' h ∈ S :=
        (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
      exact Finset.Subset.trans (ih _ (Finset.erase_ssubset hmem)) (Finset.erase_subset _ S)
    · exact Finset.Subset.rfl

theorem biUnion_eliminateRedundant (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    (eliminateRedundant D S).biUnion D = S.biUnion D := by
  induction S using Finset.strongInduction with
  | H S ih =>
    unfold eliminateRedundant
    dsimp
    split_ifs with h
    · let r := (S.filter (IsRedundantIn D S)).min' h
      have hr_filt : r ∈ S.filter (IsRedundantIn D S) := Finset.min'_mem _ h
      have hrS : r ∈ S := (Finset.mem_filter.mp hr_filt).1
      have hr_red : D r ⊆ (S.erase r).biUnion D := (Finset.mem_filter.mp hr_filt).2
      rw [ih (S.erase r) (Finset.erase_ssubset hrS)]
      ext x
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨j, hj, hx⟩
        exact ⟨j, Finset.mem_of_mem_erase hj, hx⟩
      · rintro ⟨j, hj, hx⟩
        by_cases hjr : j = r
        · subst hjr
          exact Finset.mem_biUnion.mp (hr_red hx)
        · exact ⟨j, Finset.mem_erase.mpr ⟨hjr, hj⟩, hx⟩
    · rfl

theorem not_isRedundantIn_eliminateRedundant (D : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    ∀ i ∈ eliminateRedundant D S, ¬ IsRedundantIn D (eliminateRedundant D S) i := by
  induction S using Finset.strongInduction with
  | H S ih =>
    unfold eliminateRedundant
    dsimp
    split_ifs with h
    · have hmem : (S.filter (IsRedundantIn D S)).min' h ∈ S :=
        (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
      exact ih _ (Finset.erase_ssubset hmem)
    · intro i hi hred
      apply h
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hred⟩⟩

/-- The set `A(t)` of active agents after step `t` of the roundabout exploration process, starting
from `A(0) = A = Finset.univ` (Section 2.1, p. 4). -/
noncomputable def activeAgents (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) :
    ℕ → Finset (Fin N)
  | 0 => Finset.univ
  | t + 1 =>
    eliminateRedundant (fun i => visitedStates tour snap i (t + 1)) (activeAgents tour snap t)

@[simp]
theorem activeAgents_zero (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) :
    activeAgents tour snap 0 = Finset.univ := by rfl

theorem activeAgents_succ (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (t : ℕ) :
    activeAgents tour snap (t + 1) =
      eliminateRedundant (fun i => visitedStates tour snap i (t + 1))
        (activeAgents tour snap t) := by rfl

theorem activeAgents_succ_subset (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (t : ℕ) :
    activeAgents tour snap (t + 1) ⊆ activeAgents tour snap t :=
  eliminateRedundant_subset _ _

theorem activeAgents_antitone (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    {s t : ℕ} (hst : s ≤ t) :
    activeAgents tour snap t ⊆ activeAgents tour snap s := by
  induction hst with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact Finset.Subset.trans (activeAgents_succ_subset tour snap m) ih

/-- By the end of the elimination phase at step `t`, no active agent `a_i ∈ A(t)` is redundant:
`D_i(t) ⊈ ⋃_{j ≠ i, a_j ∈ A(t)} D_j(t)` (Equation on lines 283–285, p. 4). -/
theorem not_isRedundantIn_activeAgents (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (t : ℕ) {i : Fin N} (hi : i ∈ activeAgents tour snap t) :
    ¬ IsRedundantIn (fun j => visitedStates tour snap j t) (activeAgents tour snap t) i := by
  cases t with
  | zero =>
    intro hred
    have hi_mem : i ∈ visitedStates tour snap i 0 := self_mem_visitedStates tour snap i 0
    have hcov := hred hi_mem
    simp only [activeAgents_zero, Finset.mem_biUnion, Finset.mem_erase, visitedStates_zero,
      Finset.mem_singleton] at hcov
    rcases hcov with ⟨j, ⟨hne, _⟩, rfl⟩
    exact hne rfl
  | succ t =>
    exact not_isRedundantIn_eliminateRedundant _ _ i hi

/-- Every active agent `a_i ∈ A(t)` has at least one state `q ∈ D_i(t)` visited by no other active
agent `a_j ∈ A(t)` (`j ≠ i`). -/
theorem exists_uniquely_visited_state_of_active (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (t : ℕ) {i : Fin N} (hi : i ∈ activeAgents tour snap t) :
    ∃ q ∈ visitedStates tour snap i t,
      ∀ j ∈ activeAgents tour snap t, j ≠ i → q ∉ visitedStates tour snap j t := by
  have hnot := not_isRedundantIn_activeAgents tour snap t hi
  rw [IsRedundantIn, Finset.not_subset] at hnot
  rcases hnot with ⟨q, hq_i, hq_not⟩
  refine ⟨q, hq_i, ?_⟩
  intro j hj hji hq_j
  apply hq_not
  rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hq_j⟩

/-- In particular, no active agent `a_i ∈ A(t)` has `D_i(t) ⊆ D_j(t)` for any distinct active
agent `a_j ∈ A(t)` (`j ≠ i`). -/
theorem not_visitedStates_subset_of_active (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (t : ℕ) {i j : Fin N} (hi : i ∈ activeAgents tour snap t)
    (hj : j ∈ activeAgents tour snap t) (hij : i ≠ j) :
    ¬ (visitedStates tour snap i t ⊆ visitedStates tour snap j t) := by
  obtain ⟨q, hq_i, hq_uniq⟩ := exists_uniquely_visited_state_of_active tour snap t hi
  intro hsub
  exact hq_uniq j hj hij.symm (hsub hq_i)

/-! ### Observation 2.1, Lemmas 2.2–2.5, Corollary 2.6, and Lemma 2.7 -/

/-- **Observation 2.1** (`\label{obs:all-states-visited}`, Section 2.1, p. 4):
For every step `t`, the union of the sets of visited states of the active agents covers all states:
`⋃_{a_i ∈ A(t)} D_i(t) = [N]`. -/
theorem biUnion_visitedStates_activeAgents (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (t : ℕ) :
    (activeAgents tour snap t).biUnion (fun i => visitedStates tour snap i t) = Finset.univ := by
  induction t with
  | zero =>
    ext x
    simp only [activeAgents_zero, visitedStates_zero, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_singleton, true_and, exists_eq']
  | succ t ih =>
    dsimp [activeAgents]
    rw [biUnion_eliminateRedundant]
    apply Finset.eq_univ_of_forall
    intro x
    have hx : x ∈ (activeAgents tour snap t).biUnion (fun i => visitedStates tour snap i t) := by
      rw [ih]
      exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rw [Finset.mem_biUnion]
    exact ⟨i, hi, visitedStates_mono tour snap i (Nat.le_succ t) hxi⟩

theorem activeAgents_nonempty (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (t : ℕ) :
    (activeAgents tour snap t).Nonempty := by
  have h0 : (⟨0, tour.pos⟩ : Fin N) ∈
      (activeAgents tour snap t).biUnion (fun i => visitedStates tour snap i t) := by
    rw [biUnion_visitedStates_activeAgents]
    exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp h0 with ⟨i, hi, _⟩
  exact ⟨i, hi⟩

/-- Whenever at least two agents are active after step `t` (`|A(t)| ≥ 2`), every active agent
`a_i ∈ A(t)` has made fewer than `N - 1` moves (since an agent with `≥ N - 1` moves has
`D_i(t) = [N]` and would make all other active agents redundant). -/
theorem agentMoves_lt_of_two_le_card_activeAgents (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) (t : ℕ)
    (hcard : 2 ≤ (activeAgents tour snap t).card)
    {i : Fin N} (hi : i ∈ activeAgents tour snap t) :
    agentMoves tour snap i t < N - 1 := by
  by_contra! hge
  have huniv : visitedStates tour snap i t = Finset.univ :=
    visitedStates_eq_univ_of_ge tour snap i t hge
  obtain ⟨j, hj, hji⟩ : ∃ j ∈ activeAgents tour snap t, j ≠ i :=
    Finset.exists_mem_ne (by omega) i
  apply not_visitedStates_subset_of_active tour snap t hj hi hji
  rw [huniv]
  exact Finset.subset_univ _

theorem agentMoves_lt_N_of_two_le_card_activeAgents (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) (t : ℕ)
    (hcard : 2 ≤ (activeAgents tour snap t).card)
    {i : Fin N} (hi : i ∈ activeAgents tour snap t) :
    agentMoves tour snap i t < N := by
  have h1 := agentMoves_lt_of_two_le_card_activeAgents tour snap t hcard hi
  have hpos := tour.pos
  omega

/-- **Lemma 2.2** (`\label{obs:diff-states}`, Section 2.1, p. 4):
For every step `t`, no two distinct active agents in `A(t)` are in the same state after step `t`. -/
theorem agentState_injOn_activeAgents (tour : DFSTour T N) (snap : ℕ → SimpleGraph V) (t : ℕ) :
    Set.InjOn (fun i => agentState tour snap i t) (activeAgents tour snap t) := by
  intro i hi j hj hstate
  by_contra hij
  have hcard : 2 ≤ (activeAgents tour snap t).card :=
    Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
  have hmi : agentMoves tour snap i t < N :=
    agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hi
  have hmj : agentMoves tour snap j t < N :=
    agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hj
  have hDi : visitedStates tour snap i t = cicc i (agentState tour snap i t) :=
    visitedStates_eq_cicc tour snap i t hmi
  have hDj : visitedStates tour snap j t = cicc j (agentState tour snap j t) :=
    visitedStates_eq_cicc tour snap j t hmj
  dsimp at hstate
  rw [hstate] at hDi
  rcases cicc_subset_or_subset_of_same_right i j (agentState tour snap j t) with hsub | hsub
  · rw [← hDi, ← hDj] at hsub
    exact not_visitedStates_subset_of_active tour snap t hi hj hij hsub
  · rw [← hDi, ← hDj] at hsub
    exact not_visitedStates_subset_of_active tour snap t hj hi (Ne.symm hij) hsub

/-- **Lemma 2.3** (`\label{obs:1-state-3-agents}`, Section 2.1, p. 4):
For every step `t`, no state has been visited by three distinct agents that are active after
step `t`: there do not exist pairwise distinct `a_i, a_j, a_k ∈ A(t)` with
`D_i(t) ∩ D_j(t) ∩ D_k(t) ≠ ∅`. -/
theorem disjoint_three_visitedStates_activeAgents (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) (t : ℕ)
    {i j k : Fin N} (hi : i ∈ activeAgents tour snap t)
    (hj : j ∈ activeAgents tour snap t) (hk : k ∈ activeAgents tour snap t)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    visitedStates tour snap i t ∩ visitedStates tour snap j t ∩
      visitedStates tour snap k t = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [Finset.mem_inter] at hq
  rcases hq with ⟨⟨hqi, hqj⟩, hqk⟩
  have hcard : 2 ≤ (activeAgents tour snap t).card :=
    Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
  have horder : ∀ {a b : Fin N}, a ∈ activeAgents tour snap t → b ∈ activeAgents tour snap t →
      a ≠ b → q ∈ visitedStates tour snap a t → q ∈ visitedStates tour snap b t →
      cdist b q ≤ cdist a q → cdist q (agentState tour snap a t) <
        cdist q (agentState tour snap b t) := by
    intro a b ha hb hab hqa hqb hdist
    have hma := agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard ha
    have hmb := agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hb
    have hDa := visitedStates_eq_cicc tour snap a t hma
    have hDb := visitedStates_eq_cicc tour snap b t hmb
    by_contra! hle
    apply not_visitedStates_subset_of_active tour snap t hb ha hab.symm
    rw [hDa, hDb]
    have hqa' : q ∈ cicc a (agentState tour snap a t) := by rwa [← hDa]
    have hqb' : q ∈ cicc b (agentState tour snap b t) := by rwa [← hDb]
    rw [cicc_eq_union_of_mem hqa', cicc_eq_union_of_mem hqb']
    have h1 : cicc b q ⊆ cicc a q := (cicc_subset_cicc_right_iff b a q).mpr hdist
    have h2 : cicc q (agentState tour snap b t) ⊆ cicc q (agentState tour snap a t) :=
      (cicc_subset_cicc_left_iff q _ _).mpr hle
    exact Finset.union_subset_union h1 h2
  have htriple : ∀ {a b c : Fin N},
      a ∈ activeAgents tour snap t → b ∈ activeAgents tour snap t →
      c ∈ activeAgents tour snap t →
      a ≠ b → a ≠ c → b ≠ c →
      q ∈ visitedStates tour snap a t → q ∈ visitedStates tour snap b t →
      q ∈ visitedStates tour snap c t →
      cdist c q ≤ cdist b q → cdist b q ≤ cdist a q → False := by
    intro a b c ha hb hc hab _ hbc hqa hqb hqc hcb hba
    have h_bc := horder hb hc hbc hqb hqc hcb
    have hma := agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard ha
    have hmb := agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hb
    have hmc := agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hc
    have hDa := visitedStates_eq_cicc tour snap a t hma
    have hDb := visitedStates_eq_cicc tour snap b t hmb
    have hDc := visitedStates_eq_cicc tour snap c t hmc
    have hqa' : q ∈ cicc a (agentState tour snap a t) := by rwa [← hDa]
    have hqb' : q ∈ cicc b (agentState tour snap b t) := by rwa [← hDb]
    have hqc' : q ∈ cicc c (agentState tour snap c t) := by rwa [← hDc]
    have hsub : visitedStates tour snap b t ⊆
        visitedStates tour snap a t ∪ visitedStates tour snap c t := by
      rw [hDa, hDb, hDc, cicc_eq_union_of_mem hqb']
      apply Finset.union_subset
      · refine Finset.Subset.trans ((cicc_subset_cicc_right_iff b a q).mpr hba) ?_
        rw [cicc_eq_union_of_mem hqa']
        exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
      · refine Finset.Subset.trans ((cicc_subset_cicc_left_iff q _ _).mpr (le_of_lt h_bc)) ?_
        rw [cicc_eq_union_of_mem hqc']
        exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
    apply not_isRedundantIn_activeAgents tour snap t hb
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hxa | hxc
    · rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, hxa⟩
    · rw [Finset.mem_biUnion]
      exact ⟨c, Finset.mem_erase.mpr ⟨hbc.symm, hc⟩, hxc⟩
  rcases le_total (cdist i q) (cdist j q) with hij_le | hji_le
  · rcases le_total (cdist j q) (cdist k q) with hjk_le | hkj_le
    · exact htriple hk hj hi hjk.symm hik.symm hij.symm hqk hqj hqi hij_le hjk_le
    · rcases le_total (cdist i q) (cdist k q) with hik_le | hki_le
      · exact htriple hj hk hi hjk hij.symm hik.symm hqj hqk hqi hik_le hkj_le
      · exact htriple hj hi hk hij.symm hjk hik hqj hqi hqk hki_le hij_le
  · rcases le_total (cdist i q) (cdist k q) with hik_le | hki_le
    · exact htriple hk hi hj hik.symm hjk.symm hij hqk hqi hqj hji_le hik_le
    · rcases le_total (cdist j q) (cdist k q) with hjk_le | hkj_le
      · exact htriple hi hk hj hik hij hjk.symm hqi hqk hqj hjk_le hki_le
      · exact htriple hi hj hk hij hik hjk hqi hqj hqk hkj_le hji_le

/-- By Lemma 2.3, every state `q ∈ Fin N` is visited by at most 2 active agents in `A(t)`. -/
theorem card_activeAgents_visiting_le_two (tour : DFSTour T N) (snap : ℕ → SimpleGraph V)
    (t : ℕ) (q : Fin N) :
    ((activeAgents tour snap t).filter fun i => q ∈ visitedStates tour snap i t).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter] at hi hj hk
  have hmem : q ∈ visitedStates tour snap i t ∩ visitedStates tour snap j t ∩
      visitedStates tour snap k t := by
    simp [hi.2, hj.2, hk.2]
  rw [disjoint_three_visitedStates_activeAgents tour snap t hi.1 hj.1 hk.1 hij hik hjk] at hmem
  exact Finset.notMem_empty q hmem

/-- **Lemma 2.4** (`\label{lem:sum-of-states}`, Section 2.1, p. 5):
For every step `t`,
`∑_{a_i ∈ A(t)} |D_i(t)| ≤ 2N - |A(t)|`. -/
theorem sum_card_visitedStates_activeAgents_le (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) (t : ℕ) :
    ∑ i ∈ activeAgents tour snap t, (visitedStates tour snap i t).card ≤
      2 * N - (activeAgents tour snap t).card := by
  let A := activeAgents tour snap t
  let D (i : Fin N) := visitedStates tour snap i t
  let deg (q : Fin N) : ℕ := (A.filter fun i => q ∈ D i).card
  -- Double counting: `∑_{i ∈ A} |D_i(t)| = ∑_{q ∈ Fin N} deg(q)`.
  have hdouble : ∑ i ∈ A, (D i).card = ∑ q : Fin N, deg q := by
    have h1 : ∀ i ∈ A, (D i).card = ∑ q : Fin N, (if q ∈ D i then 1 else 0) := by
      intro i _
      simp
    have h2 : ∀ q : Fin N, deg q = ∑ i ∈ A, (if q ∈ D i then 1 else 0) := by
      intro q
      simp [deg]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_comm]
  -- Let `Q₁` be the set of states visited by at most 1 active agent in `A`.
  let Q₁ : Finset (Fin N) := Finset.univ.filter fun q : Fin N => deg q ≤ 1
  have hQ₁_card : A.card ≤ Q₁.card := by
    have hex : ∀ i ∈ A, ∃ q ∈ Q₁, q ∈ D i ∧ ∀ j ∈ A, j ≠ i → q ∉ D j := by
      intro i hi
      obtain ⟨q, hq_i, hq_uniq⟩ := exists_uniquely_visited_state_of_active tour snap t hi
      have hdeg : deg q ≤ 1 := by
        have hsub : (A.filter fun j => q ∈ D j) ⊆ {i} := by
          intro j hj
          simp only [Finset.mem_filter] at hj
          rw [Finset.mem_singleton]
          by_contra hji
          exact hq_uniq j hj.1 hji hj.2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hdeg⟩, hq_i, hq_uniq⟩
    choose f hf_Q₁ hf_Di hf_uniq using hex
    let g (x : {i // i ∈ A}) : Fin N := f x.1 x.2
    have hg_img : A.attach.image g ⊆ Q₁ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
      exact hf_Q₁ x.1 x.2
    have hg_inj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      have hmem_y : f x.1 x.2 ∈ D y.1 := by
        change g x ∈ D y.1
        rw [hxy]
        exact hf_Di y.1 y.2
      exact hf_uniq x.1 x.2 y.1 y.2 (Ne.symm hne) hmem_y
    rw [← Finset.card_attach (s := A), ← Finset.card_image_of_injective _ hg_inj]
    exact Finset.card_le_card hg_img
  have hsum_le : ∑ q : Fin N, deg q ≤ ∑ q : Fin N, (if q ∈ Q₁ then 1 else 2) := by
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs with hq
    · exact (Finset.mem_filter.mp hq).2
    · exact card_activeAgents_visiting_le_two tour snap t q
  have hsum_eval : ∑ q : Fin N, (if q ∈ Q₁ then 1 else 2) = 2 * N - Q₁.card := by
    have hsplit : ∑ q : Fin N, (if q ∈ Q₁ then 1 else 2) + Q₁.card = 2 * N := by
      have h1 : Q₁.card = ∑ q : Fin N, (if q ∈ Q₁ then 1 else 0) := by
        simp
      rw [h1, ← Finset.sum_add_distrib]
      have h2 : ∀ q : Fin N, (if q ∈ Q₁ then 1 else 2) + (if q ∈ Q₁ then 1 else 0) = 2 := by
        intro q
        split_ifs <;> rfl
      simp [h2, mul_comm]
    omega
  change ∑ i ∈ A, (D i).card ≤ 2 * N - A.card
  rw [hdouble]
  omega

/-- At each step `s < t`, if snapshot `snap s` is `$k$-edge-deficient` with respect to `T`, then
among the agents in `A(t)` (which are all active at step `s` since `A(t) ⊆ A(s)`), at most `2k`
fail to move at step `s + 1`. -/
private theorem sum_moves_step_activeAgents_ge (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) {k t : ℕ}
    (hdef : ∀ s < t, IsKEdgeDeficientSnapshot k T (snap s)) :
    t * ((activeAgents tour snap t).card - 2 * k) ≤
      ∑ i ∈ activeAgents tour snap t, agentMoves tour snap i t := by
  classical
  let A := activeAgents tour snap t
  have hstep : ∀ s < t,
      A.card - 2 * k + ∑ i ∈ A, agentMoves tour snap i s ≤
        ∑ i ∈ A, agentMoves tour snap i (s + 1) := by
    intro s hs
    have hsub : A ⊆ activeAgents tour snap s :=
      activeAgents_antitone tour snap (le_of_lt hs)
    have hinj : Set.InjOn (fun i => agentState tour snap i s) A :=
      (agentState_injOn_activeAgents tour snap s).mono hsub
    let blocked : Finset (Fin N) :=
      A.filter fun i =>
        ¬ (snap s).Adj (tour.vertex (agentState tour snap i s))
          (tour.vertex (nextState (agentState tour snap i s)))
    let badStates : Finset (Fin N) :=
      Finset.univ.filter fun q : Fin N =>
        ¬ (snap s).Adj (tour.vertex q) (tour.vertex (nextState q))
    have hblocked_img : blocked.image (fun i => agentState tour snap i s) ⊆ badStates := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      simp only [blocked, Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
    have hblocked_inj : Set.InjOn (fun i => agentState tour snap i s) blocked :=
      hinj.mono (Finset.filter_subset _ A)
    have hblocked_card : blocked.card ≤ 2 * k := by
      rw [← Finset.card_image_of_injOn hblocked_inj]
      exact le_trans (Finset.card_le_card hblocked_img)
        (tour.card_missing_states_le_two_mul (hdef s hs))
    let moving : Finset (Fin N) :=
      A.filter fun i =>
        (snap s).Adj (tour.vertex (agentState tour snap i s))
          (tour.vertex (nextState (agentState tour snap i s)))
    have hpart : moving.card + blocked.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have hmoving_ge : A.card - 2 * k ≤ moving.card := by omega
    have hsum_succ : ∑ i ∈ A, agentMoves tour snap i (s + 1) =
        ∑ i ∈ A, agentMoves tour snap i s + moving.card := by
      have hpoint : ∀ i ∈ A, agentMoves tour snap i (s + 1) =
          agentMoves tour snap i s +
            (if (snap s).Adj (tour.vertex (agentState tour snap i s))
                (tour.vertex (nextState (agentState tour snap i s))) then 1 else 0) := by
        intro i _
        rw [agentMoves_succ]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
      have hmov_sum : (∑ i ∈ A,
          if (snap s).Adj (tour.vertex (agentState tour snap i s))
              (tour.vertex (nextState (agentState tour snap i s))) then 1 else 0) =
          moving.card := by
        simp [moving]
      rw [hmov_sum]
    omega
  have hind : ∀ s ≤ t,
      s * (A.card - 2 * k) ≤ ∑ i ∈ A, agentMoves tour snap i s := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have ihs := ih (le_of_lt hs)
      have hst := hstep s hs
      calc
        (s + 1) * (A.card - 2 * k) = s * (A.card - 2 * k) + (A.card - 2 * k) := by ring
        _ ≤ ∑ i ∈ A, agentMoves tour snap i s + (A.card - 2 * k) := by omega
        _ ≤ ∑ i ∈ A, agentMoves tour snap i (s + 1) := by omega
  exact hind t (le_refl t)

/-- **Lemma 2.5** (`\label{lem:agents-after-N-steps}`, Section 2.1, p. 5) — natural-number product
form when `2 ≤ r`: if `r ≥ 2`: `|A(t)| ≥ r` implies `t * (r - 2k) ≤ 2N - r`. -/
theorem steps_mul_le_of_card_activeAgents_ge (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) {k t r : ℕ}
    (hr2 : 2 ≤ r)
    (hdef : ∀ s < t, IsKEdgeDeficientSnapshot k T (snap s))
    (hcard : r ≤ (activeAgents tour snap t).card) :
    t * (r - 2 * k) ≤ 2 * N - r := by
  have hA2 : 2 ≤ (activeAgents tour snap t).card := le_trans hr2 hcard
  have hmoves_sum := sum_moves_step_activeAgents_ge tour snap hdef
  have hcard_eq : ∀ i ∈ activeAgents tour snap t,
      (visitedStates tour snap i t).card = agentMoves tour snap i t + 1 := by
    intro i hi
    exact card_visitedStates_eq_moves_add_one tour snap i t
      (agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hA2 hi)
  have hsum_D : ∑ i ∈ activeAgents tour snap t, (visitedStates tour snap i t).card =
      ∑ i ∈ activeAgents tour snap t, agentMoves tour snap i t +
        (activeAgents tour snap t).card := by
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_add_distrib]
    simp
  have hupper := sum_card_visitedStates_activeAgents_le tour snap t
  have hmono : t * (r - 2 * k) ≤ t * ((activeAgents tour snap t).card - 2 * k) :=
    Nat.mul_le_mul_left t (Nat.sub_le_sub_right hcard (2 * k))
  omega

/-- **Lemma 2.5** (`\label{lem:agents-after-N-steps}`, Section 2.1, p. 5):
Let `t ≤ N` and `N ≥ r ≥ 2k + 1`. If `|A(t)| ≥ r`, then `t ≤ (2N - r) / (r - 2k)`. -/
theorem steps_le_of_card_activeAgents_ge (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) {k t r : ℕ}
    (ht : t ≤ N) (hr_le : r ≤ N) (hr_ge : 2 * k + 1 ≤ r)
    (hdef : ∀ s < t, IsKEdgeDeficientSnapshot k T (snap s))
    (hcard : r ≤ (activeAgents tour snap t).card) :
    (t : ℝ) ≤ (2 * (N : ℝ) - (r : ℝ)) / ((r : ℝ) - 2 * (k : ℝ)) := by
  have hprod : t * (r - 2 * k) ≤ 2 * N - r := by
    by_cases hr2 : 2 ≤ r
    · exact steps_mul_le_of_card_activeAgents_ge tour snap hr2 hdef hcard
    · have hr1 : r = 1 := by omega
      have hk0 : k = 0 := by omega
      subst hr1 hk0
      omega
  have hpos_real : (0 : ℝ) < (r : ℝ) - 2 * (k : ℝ) := by
    have : (2 * k + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    linarith
  rw [le_div_iff₀ hpos_real]
  have hcast : (t : ℝ) * ((r - 2 * k : ℕ) : ℝ) ≤ ((2 * N - r : ℕ) : ℝ) := by
    exact_mod_cast hprod
  have hsub1 : ((r - 2 * k : ℕ) : ℝ) = (r : ℝ) - 2 * (k : ℝ) := by
    have : 2 * k ≤ r := by omega
    push_cast [this]
    ring
  have hsub2 : ((2 * N - r : ℕ) : ℝ) = 2 * (N : ℝ) - (r : ℝ) := by
    have : r ≤ 2 * N := by omega
    push_cast [this]
    ring
  rw [hsub1, hsub2] at hcast
  exact hcast

/-- **Corollary 2.6** (`\label{cor:active-agents}`, Section 2.1, p. 5):
Let `t = N / (2 * k)` (`⌊N / (2k)⌋`). Then at most `6k` agents remain active after `t` steps,
i.e., `|A(t)| ≤ 6k`. -/
theorem card_activeAgents_le_six_mul (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (hdef : ∀ s < N / (2 * k), IsKEdgeDeficientSnapshot k T (snap s)) :
    (activeAgents tour snap (N / (2 * k))).card ≤ 6 * k := by
  by_contra! hgt
  have hA_le_N : (activeAgents tour snap (N / (2 * k))).card ≤ N := by
    simpa using Finset.card_le_univ (activeAgents tour snap (N / (2 * k)))
  have h6k_le : 6 * k ≤ (activeAgents tour snap (N / (2 * k))).card := le_of_lt hgt
  have hr2 : 2 ≤ 6 * k := by omega
  have hprod := steps_mul_le_of_card_activeAgents_ge tour snap hr2 hdef h6k_le
  have hdiv : N < (N / (2 * k) + 1) * (2 * k) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ N (by omega : 0 < 2 * k)
  have h1 : (N / (2 * k)) * (6 * k - 2 * k) = 2 * ((N / (2 * k)) * (2 * k)) := by
    have hsub : 6 * k - 2 * k = 2 * (2 * k) := by omega
    rw [hsub]
    ring
  have h2 : (N / (2 * k) + 1) * (2 * k) = (N / (2 * k)) * (2 * k) + 2 * k := by ring
  omega

/-- **Lemma 2.7** (`\label{cl:interval-cover}`, Section 2.1, p. 5):
For any step `t`, any active agent `p ∈ A(t)`, and any state `q ∈ A(t)` such that no active agent
in `A(t)` starts strictly between `p` and `q` along the cycle (i.e., `cico p q ∩ A(t) = {p}` when
`p ≠ q`, or `q` is the next active agent after `p`), agent `a_p` visits the entire circular
interval `[p, q)_↻`: `cico p q ⊆ D_p(t)`. -/
theorem cico_subset_visitedStates_of_disjoint_activeAgents (tour : DFSTour T N)
    (snap : ℕ → SimpleGraph V) (t : ℕ)
    {p q : Fin N} (hp : p ∈ activeAgents tour snap t)
    (hgap : ∀ r ∈ activeAgents tour snap t, r ∈ cico p q → r = p) :
    cico p q ⊆ visitedStates tour snap p t := by
  by_cases hpq : p = q
  · subst hpq
    simp
  by_cases hcard : 2 ≤ (activeAgents tour snap t).card
  · have hmp : agentMoves tour snap p t < N :=
      agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hp
    have hDp : visitedStates tour snap p t = cicc p (agentState tour snap p t) :=
      visitedStates_eq_cicc tour snap p t hmp
    rw [hDp]
    by_contra hnot_sub
    rcases Finset.not_subset.mp hnot_sub with ⟨z, hz_cico, hz_not_cicc⟩
    have hz_lt : cdist p z < cdist p q := mem_cico_iff_cdist_lt.mp hz_cico
    have hz_gt : cdist p (agentState tour snap p t) < cdist p z := by
      have := mt mem_cicc_iff_cdist_le.mpr hz_not_cicc
      omega
    have hlt_dist : cdist p (agentState tour snap p t) + 1 < cdist p q := by omega
    let x := nextState (agentState tour snap p t)
    have hcdist_lt : cdist p (agentState tour snap p t) + 1 < N :=
      lt_trans hlt_dist (cdist_lt p q)
    have hcdist_x : cdist p x = cdist p (agentState tour snap p t) + 1 :=
      cdist_advanceState_add_one p (agentState tour snap p t) hcdist_lt
    have hx_cico : x ∈ cico p q := by
      rw [mem_cico_iff_cdist_lt, hcdist_x]
      exact hlt_dist
    have hx_not_Dp : x ∉ visitedStates tour snap p t := by
      rw [hDp, mem_cicc_iff_cdist_le, hcdist_x]
      omega
    have hx_univ : x ∈ (activeAgents tour snap t).biUnion
        (fun r => visitedStates tour snap r t) := by
      rw [biUnion_visitedStates_activeAgents]
      exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx_univ with ⟨r, hr, hxr⟩
    have hrp : r ≠ p := by
      rintro rfl
      exact hx_not_Dp hxr
    have hmr : agentMoves tour snap r t < N :=
      agentMoves_lt_N_of_two_le_card_activeAgents tour snap t hcard hr
    have hDr : visitedStates tour snap r t = cicc r (agentState tour snap r t) :=
      visitedStates_eq_cicc tour snap r t hmr
    have hr_not_cico : r ∉ cico p q := fun hrc => hrp (hgap r hr hrc)
    have hpr_ge : cdist p q ≤ cdist p r := by
      by_contra! hlt
      exact hr_not_cico (mem_cico_iff_cdist_lt.mpr hlt)
    have hDp_sub_Dr : visitedStates tour snap p t ⊆ visitedStates tour snap r t := by
      rw [hDp, hDr]
      intro y hy
      rw [mem_cicc_iff_cdist_le] at hy ⊢
      have hxr' : cdist r x ≤ cdist r (agentState tour snap r t) := by
        rw [← mem_cicc_iff_cdist_le, ← hDr]
        exact hxr
      refine le_trans ?_ hxr'
      have hy_x : cdist p y ≤ cdist p x := by
        rw [hcdist_x]
        exact le_trans hy (Nat.le_succ _)
      have hx_r : cdist p x < cdist p r := by
        rw [hcdist_x]
        exact lt_of_lt_of_le hlt_dist hpr_ge
      exact cdist_le_cdist_of_between p y x r hy_x hx_r
    exact not_visitedStates_subset_of_active tour snap t hp hr hrp.symm hDp_sub_Dr
  · have hpos : 0 < (activeAgents tour snap t).card :=
      Finset.card_pos.mpr ⟨p, hp⟩
    have h1 : (activeAgents tour snap t).card = 1 := by omega
    have hA_eq : activeAgents tour snap t = {p} := by
      rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at hp
      subst hp
      exact ha
    have hDp_univ : visitedStates tour snap p t = Finset.univ := by
      have := biUnion_visitedStates_activeAgents tour snap t
      simpa [hA_eq] using this
    rw [hDp_univ]
    exact Finset.subset_univ _

/-! ### Single-Agent Temporal Walk Simulation of a Virtual Agent -/

/-- Re-type the terminal vertex of a temporal walk along an equality `u₁ = u₂` without altering
`length`, `vertices`, `times`, or `visitedSet`. -/
@[expose]
def TemporalGraph.TemporalWalk.castEnd {G : TemporalGraph V} {v u₁ u₂ : V}
    (p : G.TemporalWalk v u₁) (h : u₁ = u₂) : G.TemporalWalk v u₂ where
  length := p.length
  vertices := p.vertices
  times := p.times
  start_eq := p.start_eq
  end_eq := p.end_eq.trans h
  times_strictMono := p.times_strictMono
  adj_step := p.adj_step

@[simp]
theorem TemporalGraph.TemporalWalk.castEnd_length {G : TemporalGraph V} {v u₁ u₂ : V}
    (p : G.TemporalWalk v u₁) (h : u₁ = u₂) :
    (p.castEnd h).length = p.length := by rfl

@[simp]
theorem TemporalGraph.TemporalWalk.castEnd_times {G : TemporalGraph V} {v u₁ u₂ : V}
    (p : G.TemporalWalk v u₁) (h : u₁ = u₂) (k : Fin p.length) :
    (p.castEnd h).times k = p.times k := by rfl

@[simp]
theorem TemporalGraph.TemporalWalk.castEnd_visitedSet {G : TemporalGraph V} {v u₁ u₂ : V}
    (p : G.TemporalWalk v u₁) (h : u₁ = u₂) :
    (p.castEnd h).visitedSet = p.visitedSet := by
  simp [TemporalGraph.TemporalWalk.visitedSet_def, TemporalGraph.TemporalWalk.castEnd]

/-- A single explorer positioned at `tour.vertex i` at the start of a sequence of `t` selected
snapshots `τ : Fin t → Fin G.lifetime` (`StrictMono τ`) can replicate the movements of virtual
agent `a_i` to produce a valid temporal walk in `G` whose timestamps all lie in `Set.range τ`
and whose visited vertices include `{tour.vertex q | q ∈ D_i(t)}` (used in Section 2.3,
Lemma 2.10, p. 7). -/
theorem exists_temporalWalk_simulating_agent {G : TemporalGraph V}
    (tour : DFSTour T N) {t : ℕ} (τ : Fin t → Fin G.lifetime) (hτ : StrictMono τ)
    (snap : ℕ → SimpleGraph V) (hsnap : ∀ s : Fin t, snap s.1 = G.snapshot (τ s))
    (i : Fin N) :
    ∃ p : G.TemporalWalk (tour.vertex i) (tour.vertex (agentState tour snap i t)),
      (∀ k : Fin p.length, ∃ s : Fin t, p.times k = τ s) ∧
      (∀ q ∈ visitedStates tour snap i t, tour.vertex q ∈ p.visitedSet) := by
  classical
  have hind : ∀ m ≤ t,
      ∃ p : G.TemporalWalk (tour.vertex i) (tour.vertex (agentState tour snap i m)),
        (∀ k : Fin p.length, ∃ s : Fin t, s.1 < m ∧ p.times k = τ s) ∧
        (∀ q ∈ visitedStates tour snap i m, tour.vertex q ∈ p.visitedSet) := by
    intro m hm
    induction m with
    | zero =>
      let p₀ := (TemporalGraph.TemporalWalk.nil G (tour.vertex i)).castEnd
        (congrArg tour.vertex (agentState_zero tour snap i).symm)
      refine ⟨p₀, ?_, ?_⟩
      · intro k
        exact Fin.elim0 k
      · intro q hq
        rw [visitedStates_zero, Finset.mem_singleton] at hq
        subst hq
        exact p₀.start_mem_visitedSet
    | succ m ih =>
      obtain ⟨pm, htimes_m, hvis_m⟩ := ih (le_of_lt hm)
      let sm : Fin t := ⟨m, hm⟩
      let q := agentState tour snap i m
      have hsnap_m : snap m = G.snapshot (τ sm) := hsnap sm
      by_cases hadj : (snap m).Adj (tour.vertex q) (tour.vertex (nextState q))
      · have hadj_G : (G.snapshot (τ sm)).Adj (tour.vertex q) (tour.vertex (nextState q)) := by
          rwa [← hsnap_m]
        let stepWalk := TemporalGraph.TemporalWalk.single G (τ sm) hadj_G
        have hlt_time : ∀ (k₁ : Fin pm.length) (k₂ : Fin stepWalk.length),
            pm.times k₁ < stepWalk.times k₂ := by
          intro k₁ k₂
          rcases htimes_m k₁ with ⟨s, hs_lt, hs_eq⟩
          rw [hs_eq]
          change τ s < τ sm
          exact hτ hs_lt
        let p_next := pm.append stepWalk hlt_time
        have hstate_succ : nextState q = agentState tour snap i (m + 1) := by
          rw [agentState_succ]
          simp [q, hadj]
        refine ⟨p_next.castEnd (congrArg tour.vertex hstate_succ), ?_, ?_⟩
        · intro k
          rcases TemporalGraph.TemporalWalk.append_times_mem pm stepWalk hlt_time k with
            ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
          · rcases htimes_m i₁ with ⟨s, hs_lt, hs_eq⟩
            exact ⟨s, lt_trans hs_lt (Nat.lt_succ_self m), hi₁.trans hs_eq⟩
          · refine ⟨sm, Nat.lt_succ_self m, ?_⟩
            change (pm.append stepWalk hlt_time).times k = τ sm
            rw [hj₁]
            exact TemporalGraph.TemporalWalk.single_times G (τ sm) hadj_G j₁
        · intro x hx
          rw [TemporalGraph.TemporalWalk.castEnd_visitedSet]
          rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
          have hmoves_succ : agentMoves tour snap i (m + 1) = agentMoves tour snap i m + 1 := by
            rw [agentMoves_succ]
            simp [q, hadj]
          by_cases hd_last : d.1 = agentMoves tour snap i m + 1
          · rw [hd_last, advanceState_succ]
            apply TemporalGraph.TemporalWalk.visitedSet_subset_append_right pm stepWalk hlt_time
            exact TemporalGraph.TemporalWalk.mem_single_visitedSet_right G (τ sm) hadj_G
          · have hd_le : d.1 < agentMoves tour snap i m + 1 := by omega
            apply TemporalGraph.TemporalWalk.visitedSet_subset_append_left pm stepWalk hlt_time
            apply hvis_m
            rw [visitedStates, Finset.mem_image]
            exact ⟨⟨d.1, hd_le⟩, Finset.mem_univ _, rfl⟩
      · have hstate_succ : q = agentState tour snap i (m + 1) := by
          rw [agentState_succ]
          simp [q, hadj]
        have hmoves_succ : agentMoves tour snap i (m + 1) = agentMoves tour snap i m := by
          rw [agentMoves_succ]
          simp [q, hadj]
        have hvis_succ : visitedStates tour snap i (m + 1) ⊆ visitedStates tour snap i m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
          rw [visitedStates, Finset.mem_image]
          exact ⟨⟨d.1, by omega⟩, Finset.mem_univ _, rfl⟩
        refine ⟨pm.castEnd (congrArg tour.vertex hstate_succ), ?_, ?_⟩
        · intro k
          rcases htimes_m k with ⟨s, hs_lt, hs_eq⟩
          exact ⟨s, lt_trans hs_lt (Nat.lt_succ_self m), hs_eq⟩
        · intro x hx
          rw [TemporalGraph.TemporalWalk.castEnd_visitedSet]
          exact hvis_m x (hvis_succ hx)
  obtain ⟨p, htimes, hvis⟩ := hind t (le_refl t)
  exact ⟨p, fun k => let ⟨s, _, hs⟩ := htimes k; ⟨s, hs⟩, hvis⟩

end Papers.arxiv_2605_15833
