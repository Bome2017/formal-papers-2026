module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna D'Agostino, Andrea Paradiso,
   "Finite-State Transducers in the Wheeler Setting", arXiv:2606.29405,
   https://arxiv.org/abs/2606.29405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29405.Order
public import Papers.arxiv_2606_29405.Defs
import Mathlib.Tactic.FinCases

/-!
# Worked Example of a Wheeler Transducer (Example 1 and Figure 1)

This module formalizes the 8-state Wheeler transducer of Example 1 and Figure 1
(`main.tex:114-157, 337-339`) from *Finite-State Transducers in the Wheeler Setting*
(`arXiv:2606.29405`), providing both exact domain/output formulas and a non-degenerate
intended-domain witness for `SubsequentialTransducer.IsWheeler` and `IsWheelerFunction`.

## Main definitions

- `repeatList`: `k`-fold concatenation `u^k` of a word `u`.
- `exampleTransducer`: the 8-state Wheeler transducer of Example 1 / Figure 1 over
  `Fin 4` (`a < b < c < d`) and `Fin 2` (`0 < 1`).

## Main results

- `exampleTransducer_compute_branchA`: `||T||(aab(ab)^k d) = 000(010)^k 01`.
- `exampleTransducer_compute_branchC`: `||T||(cab(ab)^k d) = 110(110)^k 11`.
- `exampleTransducer_partDom`: `dom(||T||) = aab(ab)*d ∪ cab(ab)*d`.
- `exampleTransducer_isWheeler`: `exampleTransducer` is a Wheeler transducer.
-/

public section

namespace Papers.arxiv_2606_29405

/-! ### Auxiliary Repetition and Co-lexicographic Helpers -/

/-- `repeatList u k` is the `k`-fold concatenation `u^k` of a word `u`. -/
def repeatList {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => repeatList u k ++ u

theorem repeatList_zero {α : Type*} (u : List α) : repeatList u 0 = [] := by rfl

theorem repeatList_succ {α : Type*} (u : List α) (k : ℕ) :
    repeatList u (k + 1) = repeatList u k ++ u := by rfl

theorem repeatList_succ_left {α : Type*} (u : List α) (k : ℕ) :
    repeatList u (k + 1) = u ++ repeatList u k := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    calc repeatList u (k + 1 + 1)
        = repeatList u (k + 1) ++ u := rfl
      _ = (u ++ repeatList u k) ++ u := by rw [ih]
      _ = u ++ (repeatList u k ++ u) := List.append_assoc _ _ _
      _ = u ++ repeatList u (k + 1) := rfl

theorem repeatList_reverse {α : Type*} (u : List α) (k : ℕ) :
    (repeatList u k).reverse = repeatList u.reverse k := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList_succ, List.reverse_append, ih, ← repeatList_succ_left]

theorem repeatList_length {α : Type*} (u : List α) (k : ℕ) :
    (repeatList u k).length = k * u.length := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList_succ, List.length_append, ih, Nat.add_mul, Nat.one_mul]

private theorem lex_cons_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (l₁ l₂ : List α) : List.Lex (· < ·) (a :: l₁) (b :: l₂) :=
  List.Lex.rel hab

private theorem lex_cons_eq {α : Type*} [LinearOrder α] (a : α) {l₁ l₂ : List α}
    (h : List.Lex (· < ·) l₁ l₂) : List.Lex (· < ·) (a :: l₁) (a :: l₂) :=
  List.Lex.cons h

private theorem lex_append_left {α : Type*} [LinearOrder α] (p : List α) {l₁ l₂ : List α}
    (h : List.Lex (· < ·) l₁ l₂) : List.Lex (· < ·) (p ++ l₁) (p ++ l₂) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Lex.cons ih

private theorem list_append_singleton_inj {α : Type*} {u v : List α} {a b : α}
    (h : u ++ [a] = v ++ [b]) : u = v ∧ a = b := by
  simpa using List.append_inj' h rfl

private theorem colexLT_iff_lex {α : Type*} [LinearOrder α] {u v : List α} :
    colexLT u v ↔ List.Lex (· < ·) u.reverse v.reverse :=
  colexLT_iff_reverse

private theorem lex_head_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (l₁ l₂ : List α) : List.Lex (· < ·) (a :: l₁) (b :: l₂) :=
  List.Lex.rel hab

/-! ### Example 1 and Figure 1 (`main.tex:114-157, 337-339`) -/

/-- The 8-state Wheeler transducer of Example 1 / Figure 1 (`main.tex:114-157`), over
`Fin 4` (`0 = a < 1 = b < 2 = c < 3 = d`) and `Fin 2` (`0 < 1`). -/
def exampleTransducer : SubsequentialTransducer (Fin 4) (Fin 2) (Fin 8) where
  start := 0
  trans q a :=
    match q.val, a.val with
    | 0, 0 => some (1, [0])
    | 1, 0 => some (2, [0])
    | 2, 1 => some (3, [0])
    | 3, 0 => some (2, [0, 1])
    | 3, 3 => some (7, [0])
    | 0, 2 => some (4, [1])
    | 4, 0 => some (5, [1])
    | 5, 1 => some (6, [0])
    | 6, 0 => some (5, [1, 1])
    | 6, 3 => some (7, [1])
    | _, _ => none
  term q := if q = 7 then some [1] else none

private theorem exampleTransducer_start : exampleTransducer.start = 0 := by rfl

private theorem exampleTransducer_term (q : Fin 8) :
    exampleTransducer.term q = if q = 7 then some [1] else none := by rfl

private theorem runFrom_repeatList_loop {α β Q : Type*} (T : SubsequentialTransducer α β Q)
    {q : Q} {u : List α} {v : List β} (h : T.runFrom q u = some (q, v)) (k : ℕ) :
    T.runFrom q (repeatList u k) = some (q, repeatList v k) := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList_succ, repeatList_succ, SubsequentialTransducer.runFrom_append, ih,
      Option.bind_some]
    dsimp only
    rw [h, Option.map_some]

private theorem exampleTransducer_run_q2_loop (k : ℕ) :
    exampleTransducer.runFrom 2 (repeatList [1, 0] k) = some (2, repeatList [0, 0, 1] k) :=
  runFrom_repeatList_loop exampleTransducer (by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]) k

private theorem exampleTransducer_run_q5_loop (k : ℕ) :
    exampleTransducer.runFrom 5 (repeatList [1, 0] k) = some (5, repeatList [0, 1, 1] k) :=
  runFrom_repeatList_loop exampleTransducer (by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]) k

private theorem exampleTransducer_run_q3_loop (k : ℕ) :
    exampleTransducer.runFrom 3 (repeatList [0, 1] k) = some (3, repeatList [0, 1, 0] k) :=
  runFrom_repeatList_loop exampleTransducer (by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]) k

private theorem exampleTransducer_run_q6_loop (k : ℕ) :
    exampleTransducer.runFrom 6 (repeatList [0, 1] k) = some (6, repeatList [1, 1, 0] k) :=
  runFrom_repeatList_loop exampleTransducer (by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]) k

private theorem exampleTransducer_run_branchA (k : ℕ) :
    exampleTransducer.runFrom 0 ([0, 0, 1] ++ repeatList [0, 1] k ++ [3]) =
      some (7, [0, 0, 0] ++ repeatList [0, 1, 0] k ++ [0]) := by
  rw [SubsequentialTransducer.runFrom_append, SubsequentialTransducer.runFrom_append]
  have h1 : exampleTransducer.runFrom 0 [0, 0, 1] = some (3, [0, 0, 0]) := by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]
  have h2 : exampleTransducer.runFrom 3 [3] = some (7, [0]) := by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]
  rw [h1]
  dsimp only [Option.bind]
  rw [exampleTransducer_run_q3_loop]
  dsimp only [Option.map, Option.bind]
  rw [h2]

private theorem exampleTransducer_run_branchC (k : ℕ) :
    exampleTransducer.runFrom 0 ([2, 0, 1] ++ repeatList [0, 1] k ++ [3]) =
      some (7, [1, 1, 0] ++ repeatList [1, 1, 0] k ++ [1]) := by
  rw [SubsequentialTransducer.runFrom_append, SubsequentialTransducer.runFrom_append]
  have h1 : exampleTransducer.runFrom 0 [2, 0, 1] = some (6, [1, 1, 0]) := by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]
  have h2 : exampleTransducer.runFrom 6 [3] = some (7, [1]) := by
    simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
      exampleTransducer]
  rw [h1]
  dsimp only [Option.bind]
  rw [exampleTransducer_run_q6_loop]
  dsimp only [Option.map, Option.bind]
  rw [h2]

/-- Example 1 (`main.tex:116`): `||T||(aab(ab)^k d) = 000(010)^k 01`. -/
theorem exampleTransducer_compute_branchA (k : ℕ) :
    exampleTransducer.compute ([0, 0, 1] ++ repeatList [0, 1] k ++ [3]) =
      some ([0, 0, 0] ++ repeatList [0, 1, 0] k ++ [0, 1]) := by
  rw [SubsequentialTransducer.compute_eq_bind, exampleTransducer_start,
    exampleTransducer_run_branchA]
  simp [exampleTransducer_term, List.append_assoc]

/-- Example 1 (`main.tex:116`): `||T||(cab(ab)^k d) = 110(110)^k 11`. -/
theorem exampleTransducer_compute_branchC (k : ℕ) :
    exampleTransducer.compute ([2, 0, 1] ++ repeatList [0, 1] k ++ [3]) =
      some ([1, 1, 0] ++ repeatList [1, 1, 0] k ++ [1, 1]) := by
  rw [SubsequentialTransducer.compute_eq_bind, exampleTransducer_start,
    exampleTransducer_run_branchC]
  simp [exampleTransducer_term, List.append_assoc]

/-- Exact characterization of all reachable pairs `(q, w)` of `exampleTransducer`. -/
private theorem exampleTransducer_eval_iff (w : List (Fin 4)) (q : Fin 8) :
    exampleTransducer.toPartialDFA.eval w = some q ↔
      (q = 0 ∧ w = []) ∨
      (q = 1 ∧ w = [0]) ∨
      (q = 2 ∧ ∃ k, w = [0, 0] ++ repeatList [1, 0] k) ∨
      (q = 3 ∧ ∃ k, w = [0, 0, 1] ++ repeatList [0, 1] k) ∨
      (q = 4 ∧ w = [2]) ∨
      (q = 5 ∧ ∃ k, w = [2, 0] ++ repeatList [1, 0] k) ∨
      (q = 6 ∧ ∃ k, w = [2, 0, 1] ++ repeatList [0, 1] k) ∨
      (q = 7 ∧ ((∃ k, w = [0, 0, 1] ++ repeatList [0, 1] k ++ [3]) ∨
        (∃ k, w = [2, 0, 1] ++ repeatList [0, 1] k ++ [3]))) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [PartialDFA.eval_nil, SubsequentialTransducer.toPartialDFA_start, exampleTransducer_start]
    constructor
    · intro h
      left
      exact ⟨(Option.some.inj h).symm, rfl⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, h⟩ | ⟨rfl, k, h⟩ |
        ⟨rfl, k, h⟩ | ⟨rfl, ⟨k, h⟩ | ⟨k, h⟩⟩)
      · rfl
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · simp at h
      · simp at h
  | append_singleton w a ih =>
    rw [PartialDFA.eval_append_singleton]
    have hstep : ∀ (p : Fin 8) (a : Fin 4) (q : Fin 8),
        exampleTransducer.toPartialDFA.step p a = some q ↔
          (p = 0 ∧ a = 0 ∧ q = 1) ∨
          (p = 1 ∧ a = 0 ∧ q = 2) ∨
          (p = 2 ∧ a = 1 ∧ q = 3) ∨
          (p = 3 ∧ a = 0 ∧ q = 2) ∨
          (p = 3 ∧ a = 3 ∧ q = 7) ∨
          (p = 0 ∧ a = 2 ∧ q = 4) ∨
          (p = 4 ∧ a = 0 ∧ q = 5) ∨
          (p = 5 ∧ a = 1 ∧ q = 6) ∨
          (p = 6 ∧ a = 0 ∧ q = 5) ∨
          (p = 6 ∧ a = 3 ∧ q = 7) := by
      intro p a q
      rw [SubsequentialTransducer.toPartialDFA_step]
      fin_cases p <;> fin_cases a <;> simp [exampleTransducer, eq_comm]
    have hshift : ∀ (u : List (Fin 4)) (k : ℕ),
        u ++ [1] ++ repeatList [0, 1] k = u ++ repeatList [1, 0] k ++ [1] := by
      intro u k
      induction k with
      | zero => simp [repeatList]
      | succ k ihk =>
        calc u ++ [1] ++ repeatList [0, 1] (k + 1)
            = (u ++ [1] ++ repeatList [0, 1] k) ++ [0, 1] := by
              rw [repeatList_succ]; simp [List.append_assoc]
          _ = (u ++ repeatList [1, 0] k ++ [1]) ++ [0, 1] := by rw [ihk]
          _ = u ++ (repeatList [1, 0] k ++ [1, 0]) ++ [1] := by simp [List.append_assoc]
          _ = u ++ repeatList [1, 0] (k + 1) ++ [1] := rfl
    constructor
    · intro h
      cases hev : exampleTransducer.toPartialDFA.eval w with
      | none => simp [hev] at h
      | some p =>
        simp only [hev, Option.bind_some] at h
        have hp := (ih p).mp hev
        rcases (hstep p a q).mp h with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rcases hp with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> first | exact Or.inr (Or.inl ⟨rfl, rfl⟩) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> first | exact Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, k, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> try cases h0
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, ?_⟩)))
          have := hshift [0, 0] k
          simpa [List.append_assoc] using this.symm
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, k, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> try cases h0
          refine Or.inr (Or.inr (Or.inl ⟨rfl, k + 1, ?_⟩))
          have := hshift [0, 0] k
          rw [repeatList_succ]
          simpa [List.append_assoc] using congrArg (· ++ [0]) this
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, k, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> try cases h0
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨k, rfl⟩⟩))))))
        · rcases hp with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> first
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> first
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))))) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, k, rfl⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ <;> try cases h0
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, ?_⟩))))))
          have := hshift [2, 0] k
          simpa [List.append_assoc] using this.symm
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨_, k, rfl⟩ | ⟨h0, _⟩ <;> try cases h0
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k + 1, ?_⟩)))))
          have := hshift [2, 0] k
          rw [repeatList_succ]
          simpa [List.append_assoc] using congrArg (· ++ [0]) this
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨_, k, rfl⟩ | ⟨h0, _⟩ <;> try cases h0
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨k, rfl⟩⟩))))))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, h⟩ | ⟨rfl, k, h⟩ |
        ⟨rfl, k, h⟩ | ⟨rfl, ⟨k, h⟩ | ⟨k, h⟩⟩)
      · simp at h
      · have h' : w ++ [a] = [] ++ [0] := by simpa using h
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
        simp [PartialDFA.eval_nil, SubsequentialTransducer.toPartialDFA_start,
          SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · cases k with
        | zero =>
          have h' : w ++ [a] = [0] ++ [0] := by simpa [repeatList] using h
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
          rw [(ih 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Option.bind_some]
          simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
        | succ k =>
          rw [repeatList_succ] at h
          have h' : w ++ [a] = ([0, 0, 1] ++ repeatList [0, 1] k) ++ [0] := by
            have := hshift [0, 0] k
            simpa [List.append_assoc] using h.trans (by
              simpa [List.append_assoc] using (congrArg (· ++ [0]) this).symm)
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
          rw [(ih 3).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)))), Option.bind_some]
          simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · have h' : w ++ [a] = ([0, 0] ++ repeatList [1, 0] k) ++ [1] := by
          have := hshift [0, 0] k
          simpa [List.append_assoc] using h.trans (by simpa [List.append_assoc] using this)
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
        rw [(ih 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))), Option.bind_some]
        simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · have h' : w ++ [a] = [] ++ [2] := by simpa using h
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
        simp [PartialDFA.eval_nil, SubsequentialTransducer.toPartialDFA_start,
          SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · cases k with
        | zero =>
          have h' : w ++ [a] = [2] ++ [0] := by simpa [repeatList] using h
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
          rw [(ih 4).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
            Option.bind_some]
          simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
        | succ k =>
          rw [repeatList_succ] at h
          have h' : w ++ [a] = ([2, 0, 1] ++ repeatList [0, 1] k) ++ [0] := by
            have := hshift [2, 0] k
            simpa [List.append_assoc] using h.trans (by
              simpa [List.append_assoc] using (congrArg (· ++ [0]) this).symm)
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
          rw [(ih 6).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))))))),
            Option.bind_some]
          simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · have h' : w ++ [a] = ([2, 0] ++ repeatList [1, 0] k) ++ [1] := by
          have := hshift [2, 0] k
          simpa [List.append_assoc] using h.trans (by simpa [List.append_assoc] using this)
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'
        rw [(ih 5).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)))))),
          Option.bind_some]
        simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h
        rw [(ih 3).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)))), Option.bind_some]
        simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]
      · obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h
        rw [(ih 6).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))))))),
          Option.bind_some]
        simp [SubsequentialTransducer.toPartialDFA_step, exampleTransducer]

/-- Example 1 (`main.tex:115`): `dom(||T||) = aab(ab)*d ∪ cab(ab)*d`. -/
theorem exampleTransducer_partDom :
    partDom exampleTransducer.compute =
      {w | (∃ k, w = [0, 0, 1] ++ repeatList [0, 1] k ++ [3]) ∨
           (∃ k, w = [2, 0, 1] ++ repeatList [0, 1] k ++ [3])} := by
  ext w
  rw [exampleTransducer.partDom_compute_eq_accepts]
  change w ∈ exampleTransducer.toPartialDFA.accepts ↔ _
  rw [PartialDFA.mem_accepts]
  constructor
  · rintro ⟨q, hq, hev⟩
    have hq7 : q = 7 := by
      have hterm := (exampleTransducer.mem_toPartialDFA_accept q).mp hq
      rw [exampleTransducer_term] at hterm
      by_contra hne
      simp [hne] at hterm
    subst hq7
    rcases (exampleTransducer_eval_iff w 7).mp hev with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    all_goals first | exact h | cases h
  · intro hw
    refine ⟨7, (exampleTransducer.mem_toPartialDFA_accept 7).mpr (by
      rw [exampleTransducer_term]; simp), ?_⟩
    exact (exampleTransducer_eval_iff w 7).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hw⟩)))))))

/-- Lex comparison for alternating-pair prefixes with differing trailing letters. -/
private theorem lex_repeat_pair_cmp {α : Type*} [LinearOrder α] {x y c₁ c₂ : α}
    (hxy : c₁ < y) (hyc : y < c₂) (hc : c₁ < c₂) (j k : ℕ) :
    List.Lex (· < ·) (repeatList [x, y] j ++ [x, c₁]) (repeatList [x, y] k ++ [x, c₂]) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [repeatList, List.nil_append]
      exact lex_cons_eq x (lex_cons_lt hc [] [])
    | succ k =>
      rw [repeatList_zero, List.nil_append, repeatList_succ_left, List.append_assoc]
      exact lex_cons_eq x (lex_cons_lt hxy [] _)
  | succ j ih =>
    cases k with
    | zero =>
      rw [repeatList_zero, List.nil_append, repeatList_succ_left, List.append_assoc]
      exact lex_cons_eq x (lex_cons_lt hyc _ [])
    | succ k =>
      rw [repeatList_succ_left, repeatList_succ_left, List.append_assoc, List.append_assoc]
      exact lex_append_left [x, y] (ih k)

private theorem lex_repeat_pair_mono {α : Type*} [LinearOrder α] {x y c : α} (hcy : c < y)
    {j k : ℕ} (hjk : j < k) :
    List.Lex (· < ·) (repeatList [x, y] j ++ [x, c]) (repeatList [x, y] k ++ [x, c]) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [repeatList_zero, List.nil_append, repeatList_succ_left, List.append_assoc]
      exact lex_cons_eq x (lex_cons_lt hcy [] _)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [repeatList_succ_left, repeatList_succ_left, List.append_assoc, List.append_assoc]
      exact lex_append_left [x, y] (ih (by omega))

private theorem lex_repeat_pair_anti {α : Type*} [LinearOrder α] {x y c : α} (hyc : y < c)
    {j k : ℕ} (hjk : j < k) :
    List.Lex (· < ·) (repeatList [x, y] k ++ [x, c]) (repeatList [x, y] j ++ [x, c]) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [repeatList_zero, List.nil_append, repeatList_succ_left, List.append_assoc]
      exact lex_cons_eq x (lex_cons_lt hyc _ [])
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [repeatList_succ_left, repeatList_succ_left, List.append_assoc, List.append_assoc]
      exact lex_append_left [x, y] (ih (by omega))

private theorem lex_repeat_prefix {α : Type*} [LinearOrder α] {u v : List α}
    {j k : ℕ} (hjk : j < k) :
    List.Lex (· < ·) (repeatList u j ++ v) (repeatList u k ++ v) ↔
      List.Lex (· < ·) v (repeatList u (k - j) ++ v) := by
  induction j generalizing k with
  | zero => simp [repeatList]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [repeatList_succ_left, repeatList_succ_left, List.append_assoc, List.append_assoc]
      have h1 : ∀ (p l₁ l₂ : List α), List.Lex (· < ·) (p ++ l₁) (p ++ l₂) ↔
          List.Lex (· < ·) l₁ l₂ := by
        intro p l₁ l₂
        induction p with
        | nil => rfl
        | cons a p ihp =>
          constructor
          · intro h
            cases h with
            | rel hlt => exact (lt_irrefl a hlt).elim
            | cons h' => exact ihp.mp h'
          · exact fun h ↦ List.Lex.cons (ihp.mpr h)
      rw [h1 u, ih (by omega), Nat.succ_sub_succ_eq_sub]

private theorem lex_repeat_append_self {α : Type*} [LinearOrder α] {u : List α} (hu : u ≠ [])
    {j k : ℕ} (hjk : j < k) :
    List.Lex (· < ·) (repeatList u j) (repeatList u k) := by
  have h := (lex_repeat_prefix (u := u) (v := []) hjk).mpr
  simp only [List.append_nil] at h
  apply h
  have hne : k - j ≠ 0 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hm, repeatList_succ_left]
  cases hu' : u with
  | nil => exact (hu hu').elim
  | cons a t => exact List.Lex.nil

private theorem lex_repeat_tail {α : Type*} [LinearOrder α] {u v : List α}
    (hstep : ∀ t, List.Lex (· < ·) v (u ++ t)) {j k : ℕ} (hjk : j < k) :
    List.Lex (· < ·) (repeatList u j ++ v) (repeatList u k ++ v) := by
  rw [lex_repeat_prefix hjk]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
  rw [hm, repeatList_succ_left, List.append_assoc]
  exact hstep _

private theorem repeatList_pair_head {α : Type*} (a b : α) (n : ℕ) (t : List α) :
    ∃ l, repeatList [a, b] n ++ (a :: t) = a :: l := by
  cases n with
  | zero => exact ⟨t, rfl⟩
  | succ n =>
    rw [repeatList_succ_left]
    exact ⟨b :: repeatList [a, b] n ++ (a :: t), rfl⟩

/-- Helper: strict order between two states of `exampleTransducer` via their exact reach sets. -/
private theorem exampleTransducer_stateLT_chain :
    let A := exampleTransducer.toPartialDFA
    A.stateLT 0 1 ∧ A.stateLT 1 2 ∧ A.stateLT 2 5 ∧ A.stateLT 5 3 ∧
      A.stateLT 3 6 ∧ A.stateLT 6 4 ∧ A.stateLT 4 7 := by
  dsimp only
  have hreach := fun q w ↦ (PartialDFA.mem_reachSet (A := exampleTransducer.toPartialDFA) (q := q)
    (w := w)).trans (exampleTransducer_eval_iff w q)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q0 < q1: `[] < [0]`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 0 u).mp hu with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 1 v).mp hv with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [colexLT_iff_lex]; exact List.Lex.nil
  · -- q1 < q2: `[0] < [0, 0] ++ (1,0)^k`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 1 u).mp hu with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 2 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [colexLT_iff_lex, List.reverse_append, repeatList_reverse]
    cases k with
    | zero =>
      simp only [repeatList, List.nil_append, List.reverse_cons, List.reverse_nil, List.nil_append]
      exact lex_cons_eq 0 List.Lex.nil
    | succ k =>
      rw [repeatList_succ_left]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact lex_cons_eq 0 List.Lex.nil
  · -- q2 < q5: `[0, 0] ++ (1,0)^j < [2, 0] ++ (1,0)^k`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 2 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 5 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
      repeatList_reverse]
    exact lex_repeat_pair_cmp (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
      (by decide : (0 : Fin 4) < 2) j k
  · -- q5 < q3: reverse starts with `0` vs `1`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 5 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 3 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
      repeatList_reverse]
    obtain ⟨l₁, hl₁⟩ := repeatList_pair_head (0 : Fin 4) 1 j [2]
    obtain ⟨l₂, hl₂⟩ := repeatList_pair_head (1 : Fin 4) 0 k [0, 0]
    have hrev1 : ([1, 0] : List (Fin 4)).reverse = [0, 1] := by rfl
    have hrev2 : ([2, 0] : List (Fin 4)).reverse = [0, 2] := by rfl
    have hrev3 : ([0, 1] : List (Fin 4)).reverse = [1, 0] := by rfl
    have hrev4 : ([0, 0, 1] : List (Fin 4)).reverse = [1, 0, 0] := by rfl
    rw [hrev1, hrev2, hrev3, hrev4, hl₁, hl₂]
    exact lex_head_lt (by decide : (0 : Fin 4) < 1) l₁ l₂
  · -- q3 < q6: `[0, 0, 1] ++ (0,1)^j < [2, 0, 1] ++ (0,1)^k`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 3 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 6 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨_, k, rfl⟩ | ⟨h, _⟩ <;> try cases h
    rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
      repeatList_reverse]
    have h1 : ([0, 1] : List (Fin 4)).reverse = [1, 0] := by rfl
    have h2 : ([0, 0, 1] : List (Fin 4)).reverse = [1, 0, 0] := by rfl
    have h3 : ([2, 0, 1] : List (Fin 4)).reverse = [1, 0, 2] := by rfl
    rw [h1, h2, h3]
    have hshift : ∀ (c : Fin 4) (n : ℕ),
        repeatList [1, 0] n ++ [1, 0, c] = 1 :: (repeatList [0, 1] n ++ [0, c]) := by
      intro c n
      induction n with
      | zero => simp [repeatList]
      | succ n ihn =>
        rw [repeatList_succ_left, repeatList_succ_left]
        simpa [List.cons_append] using ihn
    rw [hshift 0 j, hshift 2 k]
    exact lex_cons_eq 1 (lex_repeat_pair_cmp (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2) (by decide : (0 : Fin 4) < 2) j k)
  · -- q6 < q4: reverse starts with `1` vs `2`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 6 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨_, j, rfl⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 4 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [colexLT_iff_lex, List.reverse_append, repeatList_reverse]
    obtain ⟨l₁, hl₁⟩ := repeatList_pair_head (1 : Fin 4) 0 j [0, 2]
    have hrev1 : ([0, 1] : List (Fin 4)).reverse = [1, 0] := by rfl
    have hrev2 : ([2, 0, 1] : List (Fin 4)).reverse = [1, 0, 2] := by rfl
    rw [hrev1, hrev2, hl₁]
    exact lex_head_lt (by decide : (1 : Fin 4) < 2) l₁ []
  · -- q4 < q7: reverse starts with `2` vs `3`
    rw [PartialDFA.stateLT_iff]
    intro u hu v hv
    rcases (hreach 4 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 7 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ <;> try cases h
    · rw [colexLT_iff_lex, List.reverse_append]
      exact lex_head_lt (by decide : (2 : Fin 4) < 3) _ _
    · rw [colexLT_iff_lex, List.reverse_append]
      exact lex_head_lt (by decide : (2 : Fin 4) < 3) _ _

/-- Example 1 / Figure 1 (`main.tex:337-339`): `exampleTransducer` is a Wheeler transducer. -/
theorem exampleTransducer_isWheeler : exampleTransducer.IsWheeler := by
  let A := exampleTransducer.toPartialDFA
  have hacc : A.IsAccessible := by
    rw [PartialDFA.isAccessible_iff]
    intro q
    fin_cases q
    · exact ⟨[], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [] 0).mpr
        (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨[0], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [0] 1).mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨[0, 0], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [0, 0] 2).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))))⟩
    · exact ⟨[0, 0, 1], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [0, 0, 1] 3).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)))))⟩
    · exact ⟨[2], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [2] 4).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
    · exact ⟨[2, 0], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [2, 0] 5).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)))))))⟩
    · exact ⟨[2, 0, 1], PartialDFA.mem_reachSet.mpr ((exampleTransducer_eval_iff [2, 0, 1] 6).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))))))))⟩
    · exact ⟨[0, 0, 1, 3], PartialDFA.mem_reachSet.mpr
        ((exampleTransducer_eval_iff [0, 0, 1, 3] 7).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨0, rfl⟩⟩))))))))⟩
  have htrans : ∀ {p q r : Fin 8}, A.stateLT p q → A.stateLT q r → A.stateLT p r := by
    intro p q r hpq hqr
    rw [PartialDFA.stateLT_iff] at hpq hqr ⊢
    obtain ⟨w, hw⟩ := (PartialDFA.isAccessible_iff.mp hacc) q
    intro u hu v hv
    exact colexLT_trans (hpq hu hw) (hqr hw hv)
  have hchain := exampleTransducer_stateLT_chain
  -- Rank states in the order `q0 < q1 < q2 < q5 < q3 < q6 < q4 < q7`.
  let ord : Fin 8 → Fin 8 := fun i ↦
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 5
    | 4 => 3
    | 5 => 6
    | 6 => 4
    | _ => 7
  have hord_step : ∀ i : Fin 7, A.stateLT (ord i.castSucc) (ord i.succ) := by
    intro i
    fin_cases i
    · exact hchain.1
    · exact hchain.2.1
    · exact hchain.2.2.1
    · exact hchain.2.2.2.1
    · exact hchain.2.2.2.2.1
    · exact hchain.2.2.2.2.2.1
    · exact hchain.2.2.2.2.2.2
  have hord_lt : ∀ {i j : Fin 8}, i < j → A.stateLT (ord i) (ord j) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i j with
    | zero =>
      have hi7 : i.val < 7 := by omega
      have h1 : (⟨i.val, hi7⟩ : Fin 7).castSucc = i := by ext; rfl
      have h2 : (⟨i.val, hi7⟩ : Fin 7).succ = j := by ext; simp [Fin.succ]; omega
      rw [← h1, ← h2]
      exact hord_step ⟨i.val, hi7⟩
    | succ d ih =>
      have hm_lt : i.val + 1 < 8 := by omega
      let m : Fin 8 := ⟨i.val + 1, hm_lt⟩
      have hi7 : i.val < 7 := by omega
      have h1 : (⟨i.val, hi7⟩ : Fin 7).castSucc = i := by ext; rfl
      have h2 : (⟨i.val, hi7⟩ : Fin 7).succ = m := by ext; rfl
      have hstep : A.stateLT (ord i) (ord m) := by
        rw [← h1, ← h2]; exact hord_step ⟨i.val, hi7⟩
      exact htrans hstep (ih (by change m.val < j.val; dsimp [m]; omega) (by dsimp [m]; omega))
  have hord_surj : Function.Surjective ord := by
    intro q
    fin_cases q
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨7, rfl⟩
  have hDFA : A.IsWheelerDFA := by
    rw [PartialDFA.isWheelerDFA_iff]
    refine ⟨inferInstance, hacc, fun p q hpq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hord_surj p
    obtain ⟨j, rfl⟩ := hord_surj q
    have hij : i ≠ j := fun h ↦ hpq (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hord_lt hlt)
    · exact Or.inr (hord_lt hgt)
  rw [SubsequentialTransducer.isWheeler_iff]
  refine ⟨hDFA, fun q ↦ ?_⟩
  have hreach := fun q w ↦ (PartialDFA.mem_reachSet (A := A) (q := q) (w := w)).trans
    (exampleTransducer_eval_iff w q)
  have hout_q2 : ∀ k, exampleTransducer.output ([0, 0] ++ repeatList [1, 0] k) =
      some ([0, 0] ++ repeatList [0, 0, 1] k) := by
    intro k
    rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
      exampleTransducer_start, SubsequentialTransducer.runFrom_append]
    have h0 : exampleTransducer.runFrom 0 [0, 0] = some (2, [0, 0]) := by
      simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
        exampleTransducer]
    rw [h0]; dsimp only [Option.bind]; rw [exampleTransducer_run_q2_loop]; rfl
  have hout_q3 : ∀ k, exampleTransducer.output ([0, 0, 1] ++ repeatList [0, 1] k) =
      some ([0, 0, 0] ++ repeatList [0, 1, 0] k) := by
    intro k
    rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
      exampleTransducer_start, SubsequentialTransducer.runFrom_append]
    have h0 : exampleTransducer.runFrom 0 [0, 0, 1] = some (3, [0, 0, 0]) := by
      simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
        exampleTransducer]
    rw [h0]; dsimp only [Option.bind]; rw [exampleTransducer_run_q3_loop]; rfl
  have hout_q5 : ∀ k, exampleTransducer.output ([2, 0] ++ repeatList [1, 0] k) =
      some ([1, 1] ++ repeatList [0, 1, 1] k) := by
    intro k
    rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
      exampleTransducer_start, SubsequentialTransducer.runFrom_append]
    have h0 : exampleTransducer.runFrom 0 [2, 0] = some (5, [1, 1]) := by
      simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
        exampleTransducer]
    rw [h0]; dsimp only [Option.bind]; rw [exampleTransducer_run_q5_loop]; rfl
  have hout_q6 : ∀ k, exampleTransducer.output ([2, 0, 1] ++ repeatList [0, 1] k) =
      some ([1, 1, 0] ++ repeatList [1, 1, 0] k) := by
    intro k
    rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
      exampleTransducer_start, SubsequentialTransducer.runFrom_append]
    have h0 : exampleTransducer.runFrom 0 [2, 0, 1] = some (6, [1, 1, 0]) := by
      simp [SubsequentialTransducer.runFrom_cons, SubsequentialTransducer.runFrom_nil,
        exampleTransducer]
    rw [h0]; dsimp only [Option.bind]; rw [exampleTransducer_run_q6_loop]; rfl
  have hmono_one : ∀ {S : Set (List (Fin 4))},
      IsColexMonotoneOn exampleTransducer.output S →
      IsColexPiecewiseMonotoneOn exampleTransducer.output S := fun {S} hM ↦ by
    rw [isColexPiecewiseMonotoneOn_iff]
    exact ⟨{S}, Set.finite_singleton S,
      fun C hC ↦ by
        rw [Set.mem_singleton_iff.mp hC]
        exact ⟨isColexConvexIn_iff.mpr ⟨Set.Subset.rfl, fun _ _ _ _ _ hz _ _ ↦ hz⟩, hM⟩,
      fun x hx ↦ ⟨S, Set.mem_singleton S, hx⟩, Set.pairwiseDisjoint_singleton S id⟩
  have hq3_inc : IsColexMonotoneOn exampleTransducer.output (A.reachSet 3) := by
    rw [isColexMonotoneOn_iff]
    left
    intro u v hu hv huv y₁ y₂ hy₁ hy₂
    rcases (hreach 3 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 3 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [hout_q3 j] at hy₁; rw [hout_q3 k] at hy₂
    obtain rfl := Option.some.inj hy₁
    obtain rfl := Option.some.inj hy₂
    have hjk : j ≤ k := by
      by_contra hgt
      have hkj : k < j := by omega
      have hlt : colexLT (([0, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] k)
          (([0, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] j) := by
        rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
          repeatList_reverse]
        have h1 : ([0, 1] : List (Fin 4)).reverse = [1, 0] := by rfl
        have h2 : ([0, 0, 1] : List (Fin 4)).reverse = [1, 0, 0] := by rfl
        rw [h1, h2]
        have hsh : ∀ n, repeatList [1, 0] n ++ [1, 0, 0] =
            1 :: (repeatList [0, 1] n ++ ([0, 0] : List (Fin 4))) := by
          intro n; induction n with
          | zero => simp [repeatList]
          | succ n ihn =>
            rw [repeatList_succ_left, repeatList_succ_left]; simpa [List.cons_append] using ihn
        rw [hsh k, hsh j]
        exact lex_cons_eq 1 (lex_repeat_pair_mono (by decide : (0 : Fin 4) < 1) hkj)
      exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt huv)
    rcases hjk.eq_or_lt with rfl | hlt
    · exact colexLE_refl _
    · apply colexLE_of_lt
      rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
        repeatList_reverse]
      have h1 : ([0, 1, 0] : List (Fin 2)).reverse = [0, 1, 0] := by rfl
      have h2 : ([0, 0, 0] : List (Fin 2)).reverse = [0, 0, 0] := by rfl
      rw [h1, h2]
      exact lex_repeat_tail
        (fun t ↦ lex_cons_eq 0 (lex_cons_lt (by decide : (0 : Fin 2) < 1) [0] (0 :: t))) hlt
  have hq6_dec : IsColexMonotoneOn exampleTransducer.output (A.reachSet 6) := by
    rw [isColexMonotoneOn_iff]
    right
    intro u v hu hv huv y₁ y₂ hy₁ hy₂
    rcases (hreach 6 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨_, j, rfl⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 6 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨_, k, rfl⟩ | ⟨h, _⟩ <;> try cases h
    rw [hout_q6 j] at hy₁; rw [hout_q6 k] at hy₂
    obtain rfl := Option.some.inj hy₁
    obtain rfl := Option.some.inj hy₂
    have hkj : k ≤ j := by
      by_contra hgt
      have hjk : j < k := by omega
      have hlt : colexLT (([2, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] k)
          (([2, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] j) := by
        rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
          repeatList_reverse]
        have h1 : ([0, 1] : List (Fin 4)).reverse = [1, 0] := by rfl
        have h2 : ([2, 0, 1] : List (Fin 4)).reverse = [1, 0, 2] := by rfl
        rw [h1, h2]
        have hsh : ∀ n, repeatList [1, 0] n ++ [1, 0, 2] =
            1 :: (repeatList [0, 1] n ++ ([0, 2] : List (Fin 4))) := by
          intro n; induction n with
          | zero => simp [repeatList]
          | succ n ihn =>
            rw [repeatList_succ_left, repeatList_succ_left]; simpa [List.cons_append] using ihn
        rw [hsh k, hsh j]
        exact lex_cons_eq 1 (lex_repeat_pair_anti (by decide : (1 : Fin 4) < 2) hjk)
      exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt huv)
    rcases hkj.eq_or_lt with rfl | hlt
    · exact colexLE_refl _
    · apply colexLE_of_lt
      rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
        repeatList_reverse]
      have h1 : ([1, 1, 0] : List (Fin 2)).reverse = [0, 1, 1] := by rfl
      rw [h1, ← repeatList_succ, ← repeatList_succ]
      exact lex_repeat_append_self (by decide) (Nat.succ_lt_succ hlt)
  fin_cases q
  · -- q0: singleton `{[]}`
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 0)
    have hsing : A.reachSet 0 = {[]} := by
      ext w; rw [hreach 0 w, Set.mem_singleton_iff]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
          first | rfl | cases h
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    rw [hsing]; exact isColexPiecewiseMonotoneOn_singleton _ _
  · -- q1: singleton `{[0]}`
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 1)
    have hsing : A.reachSet 1 = {[0]} := by
      ext w; rw [hreach 1 w, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
          first | rfl | cases h
      · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [hsing]; exact isColexPiecewiseMonotoneOn_singleton _ _
  · -- q2: strictly increasing
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 2)
    apply hmono_one
    rw [isColexMonotoneOn_iff]
    left
    intro u v hu hv huv y₁ y₂ hy₁ hy₂
    rcases (hreach 2 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 2 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [hout_q2 j] at hy₁; rw [hout_q2 k] at hy₂
    obtain rfl := Option.some.inj hy₁
    obtain rfl := Option.some.inj hy₂
    have hjk : j ≤ k := by
      by_contra hgt
      have hkj : k < j := by omega
      have hlt : colexLT (([0, 0] : List (Fin 4)) ++ repeatList [1, 0] k)
          (([0, 0] : List (Fin 4)) ++ repeatList [1, 0] j) := by
        rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
          repeatList_reverse]
        have h1 : ([1, 0] : List (Fin 4)).reverse = [0, 1] := by rfl
        have h2 : ([0, 0] : List (Fin 4)).reverse = [0, 0] := by rfl
        rw [h1, h2]
        exact lex_repeat_pair_mono (by decide : (0 : Fin 4) < 1) hkj
      exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt huv)
    rcases hjk.eq_or_lt with rfl | hlt
    · exact colexLE_refl _
    · apply colexLE_of_lt
      rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
        repeatList_reverse]
      have h1 : ([0, 0, 1] : List (Fin 2)).reverse = [1, 0, 0] := by rfl
      have h2 : ([0, 0] : List (Fin 2)).reverse = [0, 0] := by rfl
      rw [h1, h2]
      exact lex_repeat_tail
        (fun t ↦ lex_cons_lt (by decide : (0 : Fin 2) < 1) [0] (0 :: 0 :: t)) hlt
  · -- q3: increasing
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 3)
    exact hmono_one hq3_inc
  · -- q4: singleton `{[2]}`
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 4)
    have hsing : A.reachSet 4 = {[2]} := by
      ext w; rw [hreach 4 w, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
          first | rfl | cases h
      · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    rw [hsing]; exact isColexPiecewiseMonotoneOn_singleton _ _
  · -- q5: strictly decreasing (`main.tex:339`)
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 5)
    apply hmono_one
    rw [isColexMonotoneOn_iff]
    right
    intro u v hu hv huv y₁ y₂ hy₁ hy₂
    rcases (hreach 5 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases (hreach 5 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rw [hout_q5 j] at hy₁; rw [hout_q5 k] at hy₂
    obtain rfl := Option.some.inj hy₁
    obtain rfl := Option.some.inj hy₂
    have hkj : k ≤ j := by
      by_contra hgt
      have hjk : j < k := by omega
      have hlt : colexLT (([2, 0] : List (Fin 4)) ++ repeatList [1, 0] k)
          (([2, 0] : List (Fin 4)) ++ repeatList [1, 0] j) := by
        rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
          repeatList_reverse]
        have h1 : ([1, 0] : List (Fin 4)).reverse = [0, 1] := by rfl
        have h2 : ([2, 0] : List (Fin 4)).reverse = [0, 2] := by rfl
        rw [h1, h2]
        exact lex_repeat_pair_anti (by decide : (1 : Fin 4) < 2) hjk
      exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt huv)
    rcases hkj.eq_or_lt with rfl | hlt
    · exact colexLE_refl _
    · apply colexLE_of_lt
      rw [colexLT_iff_lex, List.reverse_append, List.reverse_append, repeatList_reverse,
        repeatList_reverse]
      have h1 : ([0, 1, 1] : List (Fin 2)).reverse = [1, 1, 0] := by rfl
      have h2 : ([1, 1] : List (Fin 2)).reverse = [1, 1] := by rfl
      rw [h1, h2]
      exact lex_repeat_tail (fun _ ↦ lex_cons_eq 1 (lex_cons_eq 1 List.Lex.nil)) hlt
  · -- q6: decreasing
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 6)
    exact hmono_one hq6_dec
  · -- q7: two convex pieces `I_3 · d` (increasing) and `I_6 · d` (decreasing) (`main.tex:339`)
    let C₁ : Set (List (Fin 4)) := (· ++ [3]) '' A.reachSet 3
    let C₂ : Set (List (Fin 4)) := (· ++ [3]) '' A.reachSet 6
    have hsep : ∀ x ∈ C₁, ∀ y ∈ C₂, colexLT x y := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact (colexLT_append_right_iff u v [3]).mpr
        (PartialDFA.stateLT_iff.mp hchain.2.2.2.2.1 hu hv)
    have hcov : A.reachSet 7 = C₁ ∪ C₂ := by
      ext w
      rw [hreach 7 w, Set.mem_union]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩) <;> try cases h
        · exact Or.inl ⟨[0, 0, 1] ++ repeatList [0, 1] k,
            (hreach 3 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)))), rfl⟩
        · exact Or.inr ⟨[2, 0, 1] ++ repeatList [0, 1] k,
            (hreach 6 _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))))))), rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · rcases (hreach 3 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨k, rfl⟩⟩))))))
        · rcases (hreach 6 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, k, rfl⟩ | ⟨h, _⟩ <;> try cases h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨k, rfl⟩⟩))))))
    have hC₁_conv : IsColexConvexIn (A.reachSet 7) C₁ := by
      rw [isColexConvexIn_iff, hcov]
      refine ⟨Set.subset_union_left, fun x _ y hy z hz _ hzy ↦ ?_⟩
      rcases hz with hz1 | hz2
      · exact hz1
      · exact (colexLT_irrefl y (colexLT_of_lt_of_le (hsep y hy z hz2) hzy)).elim
    have hC₂_conv : IsColexConvexIn (A.reachSet 7) C₂ := by
      rw [isColexConvexIn_iff, hcov]
      refine ⟨Set.subset_union_right, fun x hx _ _ z hz hxz _ ↦ ?_⟩
      rcases hz with hz1 | hz2
      · exact (colexLT_irrefl z (colexLT_of_lt_of_le (hsep z hz1 x hx) hxz)).elim
      · exact hz2
    have hC₁_mon : IsColexMonotoneOn exampleTransducer.output C₁ := by
      rw [isColexMonotoneOn_iff]
      left
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv y₁ y₂ hy₁ hy₂
      rcases (hreach 3 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
      rcases (hreach 3 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
      have hy₁' : y₁ = [0, 0, 0] ++ repeatList [0, 1, 0] j ++ [0] := by
        rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
          exampleTransducer_start, exampleTransducer_run_branchA] at hy₁
        exact (Option.some.inj hy₁).symm
      have hy₂' : y₂ = [0, 0, 0] ++ repeatList [0, 1, 0] k ++ [0] := by
        rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
          exampleTransducer_start, exampleTransducer_run_branchA] at hy₂
        exact (Option.some.inj hy₂).symm
      rw [hy₁', hy₂', colexLE_append_right_iff]
      have h1 := (isColexMonotoneOn_iff.mp hq3_inc).resolve_right (by
        intro hdec
        have h0 : [0, 0, 1] ++ repeatList [0, 1] 0 ∈ A.reachSet 3 :=
          (hreach 3 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))))
        have h1' : [0, 0, 1] ++ repeatList [0, 1] 1 ∈ A.reachSet 3 :=
          (hreach 3 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, rfl⟩))))
        have hle : colexLE (([0, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] 0)
            (([0, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] 1) := by
          apply colexLE_of_lt; rw [colexLT_iff_lex]; decide
        have hge := hdec h0 h1' hle _ _ (hout_q3 0) (hout_q3 1)
        have hlt : colexLT (([0, 0, 0] : List (Fin 2)) ++ repeatList [0, 1, 0] 0)
            (([0, 0, 0] : List (Fin 2)) ++ repeatList [0, 1, 0] 1) := by
          rw [colexLT_iff_lex]; decide
        exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt hge))
      exact h1 hu hv ((colexLE_append_right_iff _ _ [3]).mp huv) _ _ (hout_q3 j) (hout_q3 k)
    have hC₂_mon : IsColexMonotoneOn exampleTransducer.output C₂ := by
      rw [isColexMonotoneOn_iff]
      right
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv y₁ y₂ hy₁ hy₂
      rcases (hreach 6 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, j, rfl⟩ | ⟨h, _⟩ <;> try cases h
      rcases (hreach 6 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, k, rfl⟩ | ⟨h, _⟩ <;> try cases h
      have hy₁' : y₁ = [1, 1, 0] ++ repeatList [1, 1, 0] j ++ [1] := by
        rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
          exampleTransducer_start, exampleTransducer_run_branchC] at hy₁
        exact (Option.some.inj hy₁).symm
      have hy₂' : y₂ = [1, 1, 0] ++ repeatList [1, 1, 0] k ++ [1] := by
        rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd,
          exampleTransducer_start, exampleTransducer_run_branchC] at hy₂
        exact (Option.some.inj hy₂).symm
      rw [hy₁', hy₂', colexLE_append_right_iff]
      have h1 := (isColexMonotoneOn_iff.mp hq6_dec).resolve_left (by
        intro hinc
        have h0 : [2, 0, 1] ++ repeatList [0, 1] 0 ∈ A.reachSet 6 :=
          (hreach 6 _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)))))))
        have h1' : [2, 0, 1] ++ repeatList [0, 1] 1 ∈ A.reachSet 6 :=
          (hreach 6 _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, rfl⟩)))))))
        have hle : colexLE (([2, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] 1)
            (([2, 0, 1] : List (Fin 4)) ++ repeatList [0, 1] 0) := by
          apply colexLE_of_lt; rw [colexLT_iff_lex]; decide
        have hge := hinc h1' h0 hle _ _ (hout_q6 1) (hout_q6 0)
        have hlt : colexLT (([1, 1, 0] : List (Fin 2)) ++ repeatList [1, 1, 0] 0)
            (([1, 1, 0] : List (Fin 2)) ++ repeatList [1, 1, 0] 1) := by
          rw [colexLT_iff_lex]; decide
        exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt hge))
      exact h1 hu hv ((colexLE_append_right_iff _ _ [3]).mp huv) _ _ (hout_q6 j) (hout_q6 k)
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact colexLT_irrefl x (hsep x hx1 x hx2)
    change IsColexPiecewiseMonotoneOn exampleTransducer.output (A.reachSet 7)
    rw [isColexPiecewiseMonotoneOn_iff]
    refine ⟨{C₁, C₂}, Set.toFinite _, ?_, ?_, ?_⟩
    · rintro C (rfl | rfl)
      · exact ⟨hC₁_conv, hC₁_mon⟩
      · exact ⟨hC₂_conv, hC₂_mon⟩
    · intro x hx
      rw [hcov] at hx
      rcases hx with hx1 | hx2
      · exact ⟨C₁, by simp, hx1⟩
      · exact ⟨C₂, by simp, hx2⟩
    · intro C hC D hD hne
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hne rfl).elim

end Papers.arxiv_2606_29405
