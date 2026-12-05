module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwook Kim, "The Cross-Domain State
   Preservation Functor: A Mechanized Theory of Regulatory State Synchronization in
   Isabelle/HOL", arXiv:2604.03844, https://arxiv.org/abs/2604.03844. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Generic Liveness Locales: Priority Resolution, Deadlock Freedom, and Fair Leader Scheduling

This module formalizes Section 5.1 (`Priority_Resolution.thy`) of Jinwook Kim's paper
*The Cross-Domain State Preservation Functor: A Mechanized Theory of Regulatory State
Synchronization in Isabelle/HOL* (`arXiv:2604.03844`, compiled `main.tex:724-878`). As in Figure 6
(`main.tex:1259-1281`), this module is domain-independent and does not import
`RegulatoryInstance`.

## Main definitions

* `Papers.arxiv_2604_03844.PrioritySystem`: deterministic priority selection via an injective
  map into a linear order (`priority_system`, `main.tex:772-776`), with
  `PrioritySystem.selectHighest`.
* `Papers.arxiv_2604_03844.DeadlockFreeLocking`: timeout-bounded single-resource locking
  (`deadlock_free_locking`, `main.tex:799-809`), with `DeadlockFreeLocking.lockEffective`.
* `Papers.arxiv_2604_03844.FairLeaderSystem`: periodic honest leader scheduling and pending
  request progress (`fair_leader_system`, `main.tex:830-847`).

## Main results

* `Papers.arxiv_2604_03844.PrioritySystem.highest_priority_exists`
  (`thm:deterministic`, `main.tex:780-790`): every nonempty finite set has a unique maximum
  priority element.
* `Papers.arxiv_2604_03844.PrioritySystem.select_highest_deterministic` (`main.tex:792, 1248`):
  `selectHighest` returns the unique maximum element deterministically.
* `Papers.arxiv_2604_03844.DeadlockFreeLocking.deadlock_freedom`
  (`thm:deadlock`, `main.tex:811-821`): an effective lock expires strictly after `currentTime`
  and at or before `lockTime + timeout`.
* `Papers.arxiv_2604_03844.FairLeaderSystem.starvation_bound`
  (`thm:starvation-bound`, `main.tex:851-862`): if `pending epoch > 0`, at least one request is
  processed within `fairnessBound` epochs.
* `Papers.arxiv_2604_03844.FairLeaderSystem.eventual_completion` and
  `Papers.arxiv_2604_03844.FairLeaderSystem.eventual_completion_bounded`
  (`thm:eventual`, `main.tex:866-876`): all pending requests are eventually processed (within
  `pending epoch * fairnessBound` epochs).
-/

public section

namespace Papers.arxiv_2604_03844

universe u v

/-- Priority-based deterministic selection system over messages `M` with injective priority keys in
a linear order `K`, formalizing Isabelle locale `priority_system` (`main.tex:772-776`). -/
@[ext]
structure PrioritySystem (M : Type u) (K : Type v) [LinearOrder K] where
  /-- Priority assignment from messages to totally ordered keys. -/
  priority : M → K
  /-- Distinct messages have distinct priority keys (tiebreaking guarantee). -/
  priority_injective : Function.Injective priority

namespace PrioritySystem

variable {M : Type u} {K : Type v} [LinearOrder K]

/-- Theorem 5.1 (`thm:deterministic`, `highest_priority_exists`, `main.tex:780-790`):
every nonempty finite set `S` has a unique element of maximum priority. -/
theorem highest_priority_exists (ps : PrioritySystem M K) {S : Set M}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃! m, m ∈ S ∧ ∀ m' ∈ S, ps.priority m' ≤ ps.priority m := by
  have hsne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset ps.priority hsne
  refine ⟨m, ⟨hfin.mem_toFinset.mp hm,
    fun m' hm' ↦ hmax m' (hfin.mem_toFinset.mpr hm')⟩, ?_⟩
  intro m₂ ⟨hm₂, hmax₂⟩
  apply ps.priority_injective
  exact le_antisymm (hmax m₂ (hfin.mem_toFinset.mpr hm₂)) (hmax₂ m (hfin.mem_toFinset.mp hm))

/-- Deterministic selection of the unique maximum-priority element of `S` when `S` is finite and
nonempty, returning `none` otherwise (`select_highest`, `main.tex:792`). -/
noncomputable def selectHighest (ps : PrioritySystem M K) (S : Set M) : Option M :=
  @dite _ (S.Finite ∧ S.Nonempty) (Classical.propDecidable _)
    (fun h ↦ some (ps.highest_priority_exists h.1 h.2).choose)
    (fun _ ↦ none)

/-- `selectHighest` returns `some m` with `m ∈ S` maximizing `ps.priority` whenever `S` is finite
and nonempty. -/
theorem selectHighest_spec (ps : PrioritySystem M K) {S : Set M}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ m, ps.selectHighest S = some m ∧ m ∈ S ∧
      ∀ m' ∈ S, ps.priority m' ≤ ps.priority m := by
  classical
  have h : S.Finite ∧ S.Nonempty := ⟨hfin, hne⟩
  refine ⟨(ps.highest_priority_exists hfin hne).choose, ?_, ?_⟩
  · simp [selectHighest, h]
  · exact (ps.highest_priority_exists hfin hne).choose_spec.1

/-- Deterministic selection (`select_highest_deterministic`, `main.tex:792, 1248`):
for any finite set `S`, if `m ∈ S` achieves the maximum priority in `S`, then `selectHighest S`
deterministically selects `some m`. -/
theorem select_highest_deterministic (ps : PrioritySystem M K) {S : Set M} {m : M}
    (hfin : S.Finite) (hm : m ∈ S) (hmax : ∀ m' ∈ S, ps.priority m' ≤ ps.priority m) :
    ps.selectHighest S = some m := by
  obtain ⟨m₀, hsel, hm₀, hmax₀⟩ := ps.selectHighest_spec hfin ⟨m, hm⟩
  have heq : m₀ = m := by
    apply ps.priority_injective
    exact le_antisymm (hmax m₀ hm₀) (hmax₀ m hm)
  exact heq ▸ hsel

end PrioritySystem

/-- Timeout-based single-resource locking preventing indefinite lock retention even under
Byzantine holders, formalizing Isabelle locale `deadlock_free_locking` (`main.tex:799-802`). -/
@[ext]
structure DeadlockFreeLocking where
  /-- Positive lock timeout duration. -/
  timeout : ℕ
  /-- The timeout duration is strictly positive. -/
  timeout_positive : 0 < timeout

namespace DeadlockFreeLocking

/-- Predicate asserting that a lock acquired at `lockTime` is still effective at `currentTime`
(`lock_effective`, `main.tex:805-809`). -/
def lockEffective (d : DeadlockFreeLocking) (lockTime currentTime : ℕ) : Prop :=
  currentTime < lockTime + d.timeout

/-- A newly acquired lock is immediately effective at acquisition time (using `timeout_positive`).
-/
theorem lockEffective_at_acquisition (d : DeadlockFreeLocking) (lockTime : ℕ) :
    d.lockEffective lockTime lockTime := by
  have := d.timeout_positive
  simp only [lockEffective]
  linarith

/-- Any lock has expired once `currentTime ≥ lockTime + timeout`. -/
theorem not_lockEffective_of_le (d : DeadlockFreeLocking) {lockTime currentTime : ℕ}
    (h : lockTime + d.timeout ≤ currentTime) :
    ¬ d.lockEffective lockTime currentTime := by
  simp only [lockEffective, not_lt]
  exact h

/-- Theorem 5.2 (`thm:deadlock`, `deadlock_freedom`, `main.tex:811-821`):
an effective lock expires at some future time `t'` with `currentTime < t' ≤ lockTime + timeout`.
Strengthens `main.tex:817-821` by additionally recording `currentTime < t'`. -/
theorem deadlock_freedom (d : DeadlockFreeLocking) {lockTime currentTime : ℕ}
    (heff : d.lockEffective lockTime currentTime) :
    ∃ t', currentTime < t' ∧ t' ≤ lockTime + d.timeout ∧ ¬ d.lockEffective lockTime t' :=
  ⟨lockTime + d.timeout, heff, le_rfl, d.not_lockEffective_of_le le_rfl⟩

end DeadlockFreeLocking

/-- Periodic honest-leader scheduling system guaranteeing starvation freedom, formalizing Isabelle
locale `fair_leader_system` (`main.tex:830-847`). -/
@[ext]
structure FairLeaderSystem (N : Type u) where
  /-- Leader node elected at each epoch. -/
  leaderAt : ℕ → N
  /-- Honesty predicate on nodes. -/
  isHonest : N → Prop
  /-- Number of pending requests at each epoch. -/
  pending : ℕ → ℕ
  /-- Upper bound on consecutive epochs before an honest leader is elected. -/
  fairnessBound : ℕ
  /-- The fairness bound is strictly positive. -/
  fairness_bound_positive : 0 < fairnessBound
  /-- Within every window of `fairnessBound` epochs, at least one honest leader is elected. -/
  fair_leader :
    ∀ epoch, ∃ e, epoch ≤ e ∧ e < epoch + fairnessBound ∧ isHonest (leaderAt e)
  /-- An honest leader strictly decreases a positive pending request count. -/
  honest_progress :
    ∀ {e}, isHonest (leaderAt e) → 0 < pending e → pending (e + 1) < pending e
  /-- Non-honest (and honest) epochs never increase the pending count (closed system). -/
  non_honest_bounded : ∀ e, pending (e + 1) ≤ pending e

namespace FairLeaderSystem

variable {N : Type u}

/-- Helper lemma: if a function `f : ℕ → ℕ` drops strictly between `a` and `b` (`a ≤ b` and
`f b < f a`), there exists a step `e ∈ [a, b)` with `f (e + 1) < f e`. -/
private theorem exists_strict_drop_in_interval {f : ℕ → ℕ} {a b : ℕ}
    (hab : a ≤ b) (hlt : f b < f a) :
    ∃ e, a ≤ e ∧ e < b ∧ f (e + 1) < f e := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact absurd hlt (lt_irrefl _)
  | succ k ih =>
    by_cases hstep : f (k + 1) < f k
    · by_cases hak : a ≤ k
      · exact ⟨k, hak, Nat.lt_succ_self k, hstep⟩
      · have heq : a = k + 1 := by omega
        subst heq
        exact absurd hlt (lt_irrefl _)
    · have hfk : f k < f a := by omega
      have hak : a ≤ k := by
        by_contra hgt
        have heq : a = k + 1 := by omega
        subst heq
        exact absurd hlt (lt_irrefl _)
      obtain ⟨e, hae, hek, hdrop⟩ := ih hak hfk
      exact ⟨e, hae, Nat.lt_succ_of_lt hek, hdrop⟩

/-- The pending request count is antitone in the epoch index. -/
theorem pending_antitone (fls : FairLeaderSystem N) : Antitone fls.pending := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact (fls.non_honest_bounded _).trans ih

/-- Theorem 5.3 (`thm:starvation-bound`, `starvation_bound`, `main.tex:851-862`):
if there are pending requests at `epoch`, at least one request is processed within
`fairnessBound` epochs. -/
theorem starvation_bound (fls : FairLeaderSystem N) {epoch : ℕ} (hp : 0 < fls.pending epoch) :
    ∃ e, epoch ≤ e ∧ e < epoch + fls.fairnessBound ∧
      fls.pending (e + 1) < fls.pending e := by
  obtain ⟨h, heh, hlt, hhonest⟩ := fls.fair_leader epoch
  by_cases hph : 0 < fls.pending h
  · exact ⟨h, heh, hlt, fls.honest_progress hhonest hph⟩
  · have hdrop : fls.pending h < fls.pending epoch :=
      lt_of_eq_of_lt (Nat.eq_zero_of_not_pos hph) hp
    obtain ⟨e, hae, heh', hstep⟩ := exists_strict_drop_in_interval heh hdrop
    exact ⟨e, hae, lt_trans heh' hlt, hstep⟩

/-- Quantitative starvation freedom (`main.tex:941, 1021`): starting from any `epoch`, all pending
requests complete by some epoch `eFinal ≤ epoch + fls.pending epoch * fls.fairnessBound`. -/
theorem eventual_completion_bounded (fls : FairLeaderSystem N) (epoch : ℕ) :
    ∃ eFinal, epoch ≤ eFinal ∧
      eFinal ≤ epoch + fls.pending epoch * fls.fairnessBound ∧
      fls.pending eFinal = 0 := by
  suffices h : ∀ n epoch, fls.pending epoch ≤ n →
      ∃ eFinal, epoch ≤ eFinal ∧
        eFinal ≤ epoch + n * fls.fairnessBound ∧
        fls.pending eFinal = 0 from
    h (fls.pending epoch) epoch le_rfl
  intro n
  induction n with
  | zero =>
    intro epoch hle
    exact ⟨epoch, le_rfl, by simp, Nat.eq_zero_of_le_zero hle⟩
  | succ k ih =>
    intro epoch hle
    by_cases hzero : fls.pending epoch = 0
    · exact ⟨epoch, le_rfl, Nat.le_add_right _ _, hzero⟩
    · have hpos : 0 < fls.pending epoch := Nat.pos_of_ne_zero hzero
      obtain ⟨e, hepoch, hlt, hstep⟩ := fls.starvation_bound hpos
      have hpe : fls.pending e ≤ fls.pending epoch := fls.pending_antitone hepoch
      have hnext : fls.pending (e + 1) ≤ k := by omega
      obtain ⟨eFinal, heFinal, hbound, hdone⟩ := ih (e + 1) hnext
      refine ⟨eFinal, le_trans (Nat.le_succ_of_le hepoch) heFinal, ?_, hdone⟩
      have hstepBound : e + 1 ≤ epoch + fls.fairnessBound := hlt
      calc
        eFinal ≤ e + 1 + k * fls.fairnessBound := hbound
        _ ≤ epoch + fls.fairnessBound + k * fls.fairnessBound := by
          exact Nat.add_le_add_right hstepBound _
        _ = epoch + (k + 1) * fls.fairnessBound := by
          rw [Nat.succ_mul, Nat.add_comm (k * fls.fairnessBound), Nat.add_assoc]

/-- Theorem 5.4 (`thm:eventual`, `eventual_completion`, `main.tex:866-876`):
all pending requests are eventually processed. -/
theorem eventual_completion (fls : FairLeaderSystem N) :
    ∃ eFinal, fls.pending eFinal = 0 := by
  obtain ⟨eFinal, _, _, hdone⟩ := fls.eventual_completion_bounded 0
  exact ⟨eFinal, hdone⟩

end FairLeaderSystem

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness showing `PrioritySystem`, `DeadlockFreeLocking`, and
`FairLeaderSystem` are all jointly inhabited on concrete nontrivial instances (with 4 nodes,
1 Byzantine node elected every 4th epoch, fairness bound 2, lock timeout 5, and 3 initial pending
requests). -/
theorem liveness_locales_nonvacuous :
    (∃ ps : PrioritySystem ℕ ℕ, ps.selectHighest ({1, 5, 3} : Set ℕ) = some 5) ∧
    (∃ d : DeadlockFreeLocking, d.timeout = 5 ∧ d.lockEffective 10 12 ∧
      ¬ d.lockEffective 10 15) ∧
    (∃ fls : FairLeaderSystem (Fin 4),
      fls.pending 0 = 3 ∧ fls.fairnessBound = 2 ∧ ∃ eFinal, fls.pending eFinal = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · let ps : PrioritySystem ℕ ℕ := ⟨id, Function.injective_id⟩
    refine ⟨ps, ps.select_highest_deterministic ?_ ?_ ?_⟩
    · exact (Set.finite_singleton 3).insert 5 |>.insert 1
    · simp
    · intro m' hm'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
      rcases hm' with rfl | rfl | rfl <;> decide
  · let d : DeadlockFreeLocking := ⟨5, by decide⟩
    exact ⟨d, rfl, by simp [DeadlockFreeLocking.lockEffective, d],
      d.not_lockEffective_of_le le_rfl⟩
  · -- 4 nodes: node 0 is Byzantine, nodes 1, 2, 3 are honest; cyclic leader rotation;
    -- pending drops by 1 whenever an honest leader runs (for e < 4: e=0 Byz -> 3, e=1 -> 2,
    -- e=2 -> 1, e=3 -> 0).
    let leader : ℕ → Fin 4 := fun e ↦ ⟨e % 4, Nat.mod_lt e (by decide)⟩
    let honest : Fin 4 → Prop := fun n ↦ n.val ≠ 0
    let pend : ℕ → ℕ := fun e ↦
      if e = 0 then 3 else if e = 1 then 3 else if e = 2 then 2 else if e = 3 then 1 else 0
    let fls : FairLeaderSystem (Fin 4) :=
      { leaderAt := leader
        isHonest := honest
        pending := pend
        fairnessBound := 2
        fairness_bound_positive := by decide
        fair_leader := by
          intro epoch
          by_cases h0 : epoch % 4 = 0
          · refine ⟨epoch + 1, Nat.le_succ _, by omega, ?_⟩
            simp only [leader, honest]
            omega
          · exact ⟨epoch, le_rfl, by omega, h0⟩
        honest_progress := by
          intro e hhon hpos
          simp only [leader, honest] at hhon
          simp only [pend] at hpos ⊢
          by_cases h0 : e = 0
          · subst h0
            exact absurd rfl hhon
          · by_cases h1 : e = 1
            · subst h1; decide
            · by_cases h2 : e = 2
              · subst h2; decide
              · by_cases h3 : e = 3
                · subst h3; decide
                · simp [h0, h1, h2, h3] at hpos
        non_honest_bounded := by
          intro e
          simp only [pend]
          by_cases h0 : e = 0
          · subst h0; decide
          · by_cases h1 : e = 1
            · subst h1; decide
            · by_cases h2 : e = 2
              · subst h2; decide
              · by_cases h3 : e = 3
                · subst h3; decide
                · simp [h0, h1, h2, h3] }
    exact ⟨fls, rfl, rfl, fls.eventual_completion⟩

end Papers.arxiv_2604_03844
