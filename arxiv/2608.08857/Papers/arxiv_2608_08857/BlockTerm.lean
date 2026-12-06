module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Britikov, Martin Blicha, Grigory
   Fedyukovich, Natasha Sharygina, "Termination analysis with interpolation-based transition
   invariant generation", arXiv:2608.08857v1, https://arxiv.org/abs/2608.08857. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08857.Defs
import Mathlib.Data.Fin.Basic

/-!
# `BlockTerm` (Algorithm 2, `Alg:SNABlock`) and Termination Preservation

This module formalizes Algorithm 2 (`BlockTerm`, `Alg:SNABlock`, `main.tex:552-596`) of
Britikov, Blicha, Fedyukovich, and Sharygina (`arXiv:2608.08857v1`):

- `traceSlice P n k` encodes the state formula `S_k(X)` of states reachable at step `k` along an
  `n`-step trace from `P.init` to `P.bad` (`main.tex:572-573`).
- `blockTerm` formalizes Algorithm 2 with the repaired loop condition `i ≥ 0` (matching the prose
  at `main.tex:594-595` and the proofs of Lemmas 3 and 5), and proves that under `P.SinkSound`,
  `blockTerm` preserves both termination and nontermination (`blockTerm_terminating_iff`).
- `blockTermLiteral` formalizes the literal pseudocode of Algorithm 2 with `while i > 0`
  (`main.tex:571`), proving that it still shrinks `init` and `tr` (hence preserves nontermination
  backward for Lemmas 1, 4, and 6), while exposing the exact step-0 behavior used in
  `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2608_08857

universe u

/-- The slice predicate `S_k(X)` (`main.tex:572-573`): states occurring at position `k` along some
`n`-step trace of `P` starting in `P.init` and ending in `P.bad`. -/
def traceSlice {State : Type u} (P : SafetyProblem State) (n k : ℕ) (x : State) : Prop :=
  (∃ x₀, x₀ ∈ P.init ∧ Relation.RelatesInSteps P.step x₀ x k) ∧
  (∃ xₙ, Relation.RelatesInSteps P.step x xₙ (n - k) ∧ xₙ ∈ P.bad)

/-- Characterization of `traceSlice`. -/
theorem traceSlice_iff {State : Type u} {P : SafetyProblem State} {n k : ℕ} {x : State} :
    traceSlice P n k x ↔
      (∃ x₀, x₀ ∈ P.init ∧ Relation.RelatesInSteps P.step x₀ x k) ∧
      (∃ xₙ, Relation.RelatesInSteps P.step x xₙ (n - k) ∧ xₙ ∈ P.bad) :=
  Iff.rfl

/-- Equivalence of `traceSlice P n k x` (for `k ≤ n`) with the explicit quantifier-elimination
formula `∃ X⁽⁰⁾ ... X⁽ⁿ⁾, Init(X⁽⁰⁾) ∧ Trⁿ ∧ Bad(X⁽ⁿ⁾) ∧ X⁽ᵏ⁾ = x` (`main.tex:572-573`). -/
theorem traceSlice_iff_exists_trace {State : Type u} {P : SafetyProblem State} {n k : ℕ}
    (hk : k ≤ n) {x : State} :
    traceSlice P n k x ↔
      ∃ xs : Fin (n + 1) → State,
        xs 0 ∈ P.init ∧ P.Trace n xs ∧ xs (Fin.last n) ∈ P.bad ∧ xs ⟨k, by omega⟩ = x := by
  constructor
  · rintro ⟨⟨x₀, hinit, hpre⟩, ⟨xₙ, hpost, hbad⟩⟩
    obtain ⟨xs₁, h₁0, h₁last, h₁tr⟩ :=
      (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mpr hpre
    obtain ⟨xs₂, h₂0, h₂last, h₂tr⟩ :=
      (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mpr hpost
    let xs : Fin (n + 1) → State := fun i ↦
      if hi : i.val ≤ k then xs₁ ⟨i.val, by omega⟩ else xs₂ ⟨i.val - k, by omega⟩
    have hxs_le : ∀ (j : Fin (n + 1)) (hj : j.val ≤ k), xs j = xs₁ ⟨j.val, by omega⟩ := by
      intro j hj; simp [xs, hj]
    have hxs_ge : ∀ (j : Fin (n + 1)) (hj : k ≤ j.val), xs j = xs₂ ⟨j.val - k, by omega⟩ := by
      intro j hj
      by_cases hlt : j.val ≤ k
      · have hEq : j.val = k := by omega
        have h1 : (⟨j.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; exact hEq
        have h2 : (⟨j.val - k, by omega⟩ : Fin (n - k + 1)) = 0 := by ext; simp [hEq]
        rw [hxs_le j hlt, h1, h₁last, h2, h₂0]
      · simp [xs, hlt]
    refine ⟨xs, ?_, ?_, ?_, ?_⟩
    · rw [hxs_le 0 (Nat.zero_le k)]
      exact h₁0.symm ▸ hinit
    · rw [TransitionSystem.trace_iff]
      intro i
      by_cases hi : i.val < k
      · rw [hxs_le i.castSucc (by simp; omega), hxs_le i.succ (by simp; omega)]
        exact (P.toTransitionSystem.trace_iff.mp h₁tr) ⟨i.val, hi⟩
      · rw [hxs_ge i.castSucc (by simp; omega), hxs_ge i.succ (by simp; omega)]
        have hstep := (P.toTransitionSystem.trace_iff.mp h₂tr) ⟨i.val - k, by omega⟩
        have h1 : (⟨i.val - k, by omega⟩ : Fin (n - k)).castSucc =
            ⟨i.castSucc.val - k, by omega⟩ := by ext; simp
        have h2 : (⟨i.val - k, by omega⟩ : Fin (n - k)).succ =
            ⟨i.succ.val - k, by omega⟩ := by ext; simp; omega
        rw [← h1, ← h2]
        exact hstep
    · rw [hxs_ge (Fin.last n) (by simp [hk])]
      have hlast : (⟨(Fin.last n).val - k, by omega⟩ : Fin (n - k + 1)) = Fin.last (n - k) := by
        ext; simp
      rw [hlast, h₂last]
      exact hbad
    · rw [hxs_le ⟨k, by omega⟩ (le_refl k)]
      exact h₁last
  · rintro ⟨xs, hinit, htr, hbad, hxk⟩
    have htr' := (P.toTransitionSystem.trace_iff).mp htr
    constructor
    · refine ⟨xs 0, hinit, (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mp ?_⟩
      refine ⟨fun i ↦ xs ⟨i.val, by omega⟩, rfl, ?_, ?_⟩
      · simpa using hxk
      · rw [TransitionSystem.trace_iff]
        intro i
        exact htr' ⟨i.val, by omega⟩
    · refine ⟨xs (Fin.last n), (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mp ?_, hbad⟩
      refine ⟨fun i ↦ xs ⟨k + i.val, by omega⟩, ?_, ?_, ?_⟩
      · simpa using hxk
      · simp only [Fin.val_last]
        have hEq : (⟨k + (n - k), by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
        rw [hEq]
      · rw [TransitionSystem.trace_iff]
        intro i
        have hstep := htr' ⟨k + i.val, by omega⟩
        have h1 : (⟨k + i.val, by omega⟩ : Fin n).castSucc =
            ⟨k + i.castSucc.val, by omega⟩ := by ext; simp
        have h2 : (⟨k + i.val, by omega⟩ : Fin n).succ =
            ⟨k + i.succ.val, by omega⟩ := by ext; simp; omega
        rw [← h1, ← h2]
        exact hstep

/-- For `k = 0`, `traceSlice P n 0 x` matches the initial-state projection in line 580 of
Algorithm 2 (`Init(x) ∧ ∃ x₁ ... xₙ, Trⁿ(x, ..., xₙ) ∧ Bad(xₙ)`). -/
theorem traceSlice_zero_iff {State : Type u} {P : SafetyProblem State} {n : ℕ} {x : State} :
    traceSlice P n 0 x ↔
      x ∈ P.init ∧ ∃ xₙ, Relation.RelatesInSteps P.step x xₙ n ∧ xₙ ∈ P.bad := by
  simp only [traceSlice, Relation.RelatesInSteps.zero_iff, Nat.sub_zero]
  constructor
  · rintro ⟨⟨x₀, hinit, rfl⟩, hpost⟩
    exact ⟨hinit, hpost⟩
  · rintro ⟨hinit, hpost⟩
    exact ⟨⟨x, hinit, rfl⟩, hpost⟩

/-- Every state in the final slice `traceSlice P n n` lies in `P.bad`. -/
theorem traceSlice_last_bad {State : Type u} {P : SafetyProblem State} {n : ℕ} {x : State}
    (hx : traceSlice P n n x) : x ∈ P.bad := by
  obtain ⟨_, xₙ, hsteps, hbad⟩ := hx
  rw [Nat.sub_self, Relation.RelatesInSteps.zero_iff] at hsteps
  exact hsteps ▸ hbad

/-! ## Repaired `BlockTerm` (`i` from `n - 1` down to `0`) -/

/-- Recursive backwards scan for Algorithm 2 (`BlockTerm`) scanning `k = m - 1` down to `0`,
checking step `k` (`S_k → S_{k+1}`) for an alternative transition before falling back to
blocking `S_0` from `P.init`. -/
noncomputable def blockTermLoop {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ℕ → SafetyProblem State
  | 0 => { P with init := { x | x ∈ P.init ∧ ¬ traceSlice P n 0 x } }
  | k + 1 =>
      @ite _ (∃ x x', traceSlice P n k x ∧ P.step x x' ∧ ¬ traceSlice P n (k + 1) x')
        (Classical.propDecidable _)
        { P with tr := { p | P.step p.1 p.2 ∧ ¬ traceSlice P n (k + 1) p.2 } }
        (blockTermLoop P n k)

/-- Algorithm 2 (`BlockTerm`, repaired with `while i ≥ 0`): refines `P` along an `n`-step trace
to `P.bad` by blocking states that deterministically lead to `P.bad`. -/
noncomputable def blockTerm {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    SafetyProblem State :=
  blockTermLoop P n n

/-- Base equation for `blockTerm` at `n = 0`: removes `traceSlice P 0 0` from `P.init`. -/
theorem blockTerm_zero {State : Type u} (P : SafetyProblem State) :
    blockTerm P 0 = { P with init := { x | x ∈ P.init ∧ ¬ traceSlice P 0 0 x } } := by
  rfl

/-- Equation for `blockTerm` at `n = 1` when an alternative transition exists at step 0. -/
theorem blockTerm_one_of_sat {State : Type u} (P : SafetyProblem State)
    (hsat : ∃ x x', traceSlice P 1 0 x ∧ P.step x x' ∧ ¬ traceSlice P 1 1 x') :
    blockTerm P 1 =
      { P with tr := { p | P.step p.1 p.2 ∧ ¬ traceSlice P 1 1 p.2 } } := by
  classical
  simp only [blockTerm, blockTermLoop, ite_eq_left hsat]

/-- Equation for `blockTerm` at `n = 1` when no alternative transition exists at step 0. -/
theorem blockTerm_one_of_not_sat {State : Type u} (P : SafetyProblem State)
    (hunsat : ¬ ∃ x x', traceSlice P 1 0 x ∧ P.step x x' ∧ ¬ traceSlice P 1 1 x') :
    blockTerm P 1 = { P with init := { x | x ∈ P.init ∧ ¬ traceSlice P 1 0 x } } := by
  classical
  simp only [blockTerm, blockTermLoop, ite_eq_right hunsat]

/-- `blockTermLoop` only shrinks `P.init`. -/
theorem blockTermLoop_init_subset {State : Type u} (P : SafetyProblem State) (n m : ℕ) :
    ∀ x, x ∈ (blockTermLoop P n m).init → x ∈ P.init := by
  induction m with
  | zero => intro x hx; exact hx.1
  | succ k ih =>
    classical
    intro x hx
    simp only [blockTermLoop] at hx
    split_ifs at hx
    · exact hx
    · exact ih x hx

/-- `blockTermLoop` only shrinks `P.tr`. -/
theorem blockTermLoop_tr_subset {State : Type u} (P : SafetyProblem State) (n m : ℕ) :
    ∀ x x', (blockTermLoop P n m).step x x' → P.step x x' := by
  induction m with
  | zero => intro x x' h; exact h
  | succ k ih =>
    classical
    intro x x' h
    rw [TransitionSystem.step_iff] at h ⊢
    simp only [blockTermLoop] at h
    split_ifs at h
    · exact h.1
    · exact ih x x' h

/-- `blockTermLoop` leaves `P.bad` unchanged. -/
theorem blockTermLoop_bad_eq {State : Type u} (P : SafetyProblem State) (n m : ℕ) :
    (blockTermLoop P n m).bad = P.bad := by
  induction m with
  | zero => rfl
  | succ k ih =>
    classical
    simp only [blockTermLoop]
    split_ifs
    · rfl
    · exact ih

/-- `blockTerm` only shrinks `P.init`. -/
theorem blockTerm_init_subset {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ∀ x, x ∈ (blockTerm P n).init → x ∈ P.init :=
  blockTermLoop_init_subset P n n

/-- `blockTerm` only shrinks `P.tr`. -/
theorem blockTerm_tr_subset {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ∀ x x', (blockTerm P n).step x x' → P.step x x' :=
  blockTermLoop_tr_subset P n n

/-- `blockTerm` leaves `P.bad` unchanged. -/
theorem blockTerm_bad_eq {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    (blockTerm P n).bad = P.bad :=
  blockTermLoop_bad_eq P n n

/-- `blockTerm` preserves `SinkSound`. -/
theorem blockTerm_sinkSound {State : Type u} {P : SafetyProblem State}
    (hsink : P.SinkSound) (n : ℕ) : (blockTerm P n).SinkSound := by
  rw [SafetyProblem.sinkSound_iff] at hsink ⊢
  intro s hbad ⟨s', htr⟩
  rw [blockTerm_bad_eq] at hbad
  exact hsink s hbad ⟨s', blockTerm_tr_subset P n s s' htr⟩

/-- Core induction for `blockTermLoop`: if every state in slice `m` terminates in `P`, then
termination of `blockTermLoop P n m` implies termination of `P`. -/
private theorem blockTermLoop_terminating_imp {State : Type u} {P : SafetyProblem State}
    {n m : ℕ} (hslice : ∀ x, traceSlice P n m x → P.toTransitionSystem.StateTerminates x)
    (hterm : (blockTermLoop P n m).toTransitionSystem.Terminating) :
    P.toTransitionSystem.Terminating := by
  induction m with
  | zero =>
    rw [TransitionSystem.terminating_iff, TransitionSystem.nonterminating_iff] at hterm ⊢
    rintro ⟨f, hf⟩
    by_cases h0 : traceSlice P n 0 (f 0)
    · exact (P.toTransitionSystem.stateTerminates_iff.mp (hslice (f 0) h0)) ⟨f, rfl, hf.step⟩
    · exact hterm ⟨f, ⟨⟨hf.init_zero, h0⟩, hf.step⟩⟩
  | succ k ih =>
    classical
    by_cases hsat : ∃ x x', traceSlice P n k x ∧ P.step x x' ∧ ¬ traceSlice P n (k + 1) x'
    · have hloop : blockTermLoop P n (k + 1) =
          { P with tr := { p | P.step p.1 p.2 ∧ ¬ traceSlice P n (k + 1) p.2 } } := by
        simp only [blockTermLoop, ite_eq_left hsat]
      rw [hloop] at hterm
      rw [TransitionSystem.terminating_iff, TransitionSystem.nonterminating_iff] at hterm ⊢
      rintro ⟨f, hf⟩
      by_cases hall : ∀ i, ¬ traceSlice P n (k + 1) (f (i + 1))
      · exact hterm ⟨f, ⟨hf.init_zero, fun i ↦ ⟨hf.step i, hall i⟩⟩⟩
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact (P.toTransitionSystem.stateTerminates_iff.mp (hslice (f (i + 1)) hi))
          ⟨fun j ↦ f (i + 1 + j), rfl, fun j ↦ hf.step (i + 1 + j)⟩
    · have hloop : blockTermLoop P n (k + 1) = blockTermLoop P n k := by
        simp only [blockTermLoop, ite_eq_right hsat]
      rw [hloop] at hterm
      apply ih _ hterm
      intro x hx
      rw [TransitionSystem.stateTerminates_iff]
      rintro ⟨f, hf0, hfstep⟩
      have hnext : traceSlice P n (k + 1) (f 1) := by
        by_contra hnot
        exact hsat ⟨f 0, f 1, hf0 ▸ hx, hfstep 0, hnot⟩
      exact (P.toTransitionSystem.stateTerminates_iff.mp (hslice (f 1) hnext))
        ⟨fun j ↦ f (j + 1), rfl, fun j ↦ hfstep (j + 1)⟩

/-- Soundness of repaired `blockTerm`: under `P.SinkSound`, if `blockTerm P n` is terminating,
then `P` is terminating. -/
theorem blockTerm_terminating_imp {State : Type u} {P : SafetyProblem State}
    (hsink : P.SinkSound) (n : ℕ)
    (hterm : (blockTerm P n).toTransitionSystem.Terminating) :
    P.toTransitionSystem.Terminating := by
  apply blockTermLoop_terminating_imp _ hterm
  intro x hx
  rw [TransitionSystem.stateTerminates_iff]
  rintro ⟨f, hf0, hfstep⟩
  exact (P.sinkSound_iff.mp hsink) x (traceSlice_last_bad hx) ⟨f 1, hf0 ▸ hfstep 0⟩

/-- Under `P.SinkSound`, `blockTerm P n` is terminating if and only if `P` is terminating. -/
theorem blockTerm_terminating_iff {State : Type u} {P : SafetyProblem State}
    (hsink : P.SinkSound) (n : ℕ) :
    (blockTerm P n).toTransitionSystem.Terminating ↔ P.toTransitionSystem.Terminating := by
  constructor
  · exact blockTerm_terminating_imp hsink n
  · intro hterm
    rw [TransitionSystem.terminating_iff, TransitionSystem.nonterminating_iff] at hterm ⊢
    rintro ⟨f, hf⟩
    exact hterm ⟨f, ⟨blockTerm_init_subset P n (f 0) hf.init_zero,
      fun i ↦ blockTerm_tr_subset P n _ _ (hf.step i)⟩⟩

/-- Nontermination of `blockTerm P n` implies nontermination of `P` (unconditionally, without
requiring `SinkSound`). -/
theorem blockTerm_nonterminating_imp {State : Type u} {P : SafetyProblem State} (n : ℕ)
    (hnt : (blockTerm P n).toTransitionSystem.Nonterminating) :
    P.toTransitionSystem.Nonterminating := by
  obtain ⟨f, hf⟩ := (blockTerm P n).toTransitionSystem.nonterminating_iff.mp hnt
  exact P.toTransitionSystem.nonterminating_iff.mpr
    ⟨f, ⟨blockTerm_init_subset P n (f 0) hf.init_zero,
      fun i ↦ blockTerm_tr_subset P n _ _ (hf.step i)⟩⟩

/-! ## Literal `BlockTerm` (`while i > 0`, `main.tex:571`) -/

/-- Recursive loop for the literal Algorithm 2 pseudocode (`while i > 0`, `main.tex:571`):
scans `i = m` down to `1` (skipping `i = 0`) before blocking `S_0` from `P.init`. -/
noncomputable def blockTermLiteralLoop {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ℕ → SafetyProblem State
  | 0 => { P with init := { x | x ∈ P.init ∧ ¬ traceSlice P n 0 x } }
  | i + 1 =>
      @ite _ (∃ x x', traceSlice P n (i + 1) x ∧ P.step x x' ∧ ¬ traceSlice P n (i + 2) x')
        (Classical.propDecidable _)
        { P with tr := { p | P.step p.1 p.2 ∧ ¬ traceSlice P n (i + 2) p.2 } }
        (blockTermLiteralLoop P n i)

/-- Literal Algorithm 2 (`main.tex:552-583`) starting at `i = n - 1` with `while i > 0`. -/
noncomputable def blockTermLiteral {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    SafetyProblem State :=
  blockTermLiteralLoop P n (n - 1)

/-- For `n ≤ 1`, `blockTermLiteral P n` skips the `while i > 0` loop and directly removes
`traceSlice P n 0` from `P.init`. -/
theorem blockTermLiteral_of_le_one {State : Type u} (P : SafetyProblem State) {n : ℕ}
    (hn : n ≤ 1) :
    blockTermLiteral P n =
      { P with init := { x | x ∈ P.init ∧ ¬ traceSlice P n 0 x } } := by
  have hsub : n - 1 = 0 := by omega
  simp only [blockTermLiteral, hsub, blockTermLiteralLoop]

/-- `blockTermLiteralLoop` only shrinks `P.init`. -/
theorem blockTermLiteralLoop_init_subset {State : Type u} (P : SafetyProblem State) (n m : ℕ) :
    ∀ x, x ∈ (blockTermLiteralLoop P n m).init → x ∈ P.init := by
  induction m with
  | zero => intro x hx; exact hx.1
  | succ i ih =>
    classical
    intro x hx
    simp only [blockTermLiteralLoop] at hx
    split_ifs at hx
    · exact hx
    · exact ih x hx

/-- `blockTermLiteralLoop` only shrinks `P.tr`. -/
theorem blockTermLiteralLoop_tr_subset {State : Type u} (P : SafetyProblem State) (n m : ℕ) :
    ∀ x x', (blockTermLiteralLoop P n m).step x x' → P.step x x' := by
  induction m with
  | zero => intro x x' h; exact h
  | succ i ih =>
    classical
    intro x x' h
    rw [TransitionSystem.step_iff] at h ⊢
    simp only [blockTermLiteralLoop] at h
    split_ifs at h
    · exact h.1
    · exact ih x x' h

/-- `blockTermLiteral` only shrinks `P.init`. -/
theorem blockTermLiteral_init_subset {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ∀ x, x ∈ (blockTermLiteral P n).init → x ∈ P.init :=
  blockTermLiteralLoop_init_subset P n (n - 1)

/-- `blockTermLiteral` only shrinks `P.tr`. -/
theorem blockTermLiteral_tr_subset {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ∀ x x', (blockTermLiteral P n).step x x' → P.step x x' :=
  blockTermLiteralLoop_tr_subset P n (n - 1)

/-- `blockTermLiteral` preserves nontermination backward (so `while i > 0` does not break
soundness of `NONTERM`). -/
theorem blockTermLiteral_nonterminating_imp {State : Type u} {P : SafetyProblem State} (n : ℕ)
    (hnt : (blockTermLiteral P n).toTransitionSystem.Nonterminating) :
    P.toTransitionSystem.Nonterminating := by
  obtain ⟨f, hf⟩ := (blockTermLiteral P n).toTransitionSystem.nonterminating_iff.mp hnt
  exact P.toTransitionSystem.nonterminating_iff.mpr
    ⟨f, ⟨blockTermLiteral_init_subset P n (f 0) hf.init_zero,
      fun i ↦ blockTermLiteral_tr_subset P n _ _ (hf.step i)⟩⟩

end Papers.arxiv_2608_08857
