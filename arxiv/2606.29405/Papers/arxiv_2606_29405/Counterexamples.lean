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
public import Papers.arxiv_2606_29405.WheelerLanguage
import Papers.arxiv_2606_29405.Examples
import Mathlib.Tactic.FinCases

/-!
# Separation Counterexamples for Wheeler Transducers (Remark `rem:not_all`)

This module formalizes all three separation counterexamples from Remark `rem:not_all`
(`main.tex:1084-1230`) of *Finite-State Transducers in the Wheeler Setting* (`arXiv:2606.29405`):

## Main definitions

- `evenIdentityTransducer`: the 2-state unary parity identity transducer (`main.tex:1086-1087`).
- `bitFlip`, `bitComplement`, `bitComplementTransducer`, `ex2Lang`, `ex2DFA`: the 1-state
  bit-complementation transducer and the Wheeler language `L = 0* ∪ 110*1` (`main.tex:1089-1188`).
- `halfUnaryFunction`, `halfUnaryTransducer`: the monotone subsequential unary function
  `f(a^n) = a^⌊n/2⌋` (`main.tex:1190-1230`).

## Main results

- `evenIdentityTransducer_piecewiseMonotone`, `evenIdentityTransducer_not_isWheelerDFA`,
  `evenIdentityTransducer_not_wheelerContinuous`: dropping Condition 1 loses Wheeler-continuity.
- `bitComplementTransducer_isWheelerDFA`, `bitComplement_not_piecewiseMonotone`,
  `ex2Lang_isWheelerLanguage`, `bitComplement_preimage_ex2Lang_not_wheeler`,
  `bitComplement_not_wheelerContinuous`: dropping Condition 2 loses Wheeler-continuity.
- `halfUnaryFunction_isSubsequential`, `halfUnaryFunction_isColexPiecewiseMonotone`,
  `halfUnaryFunction_wheelerContinuous`, `halfUnaryFunction_not_isWheelerFunction`:
  not every monotone subsequential Wheeler-continuous function is a Wheeler function.
-/

public section

namespace Papers.arxiv_2606_29405

private theorem list_append_singleton_inj' {α : Type*} {u v : List α} {a b : α}
    (h : u ++ [a] = v ++ [b]) : u = v ∧ a = b := by
  simpa using List.append_inj' h rfl

private theorem colexLT_iff_lex' {α : Type*} [LinearOrder α] {u v : List α} :
    colexLT u v ↔ List.Lex (· < ·) u.reverse v.reverse :=
  colexLT_iff_reverse

private theorem lex_cons_lt' {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (l₁ l₂ : List α) : List.Lex (· < ·) (a :: l₁) (b :: l₂) :=
  List.Lex.rel hab

private theorem lex_cons_eq' {α : Type*} [LinearOrder α] (a : α) {l₁ l₂ : List α}
    (h : List.Lex (· < ·) l₁ l₂) : List.Lex (· < ·) (a :: l₁) (a :: l₂) :=
  List.Lex.cons h

private theorem lex_append_left' {α : Type*} [LinearOrder α] (p : List α) {l₁ l₂ : List α}
    (h : List.Lex (· < ·) l₁ l₂) : List.Lex (· < ·) (p ++ l₁) (p ++ l₂) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Lex.cons ih

/-! ### Counterexample 1: Dropping Condition 1 (`main.tex:1086-1087`) -/

/-- Unary 2-state parity identity transducer `(q_0, a, a, q_1), (q_1, a, a, q_0), t(q_0) = ε`
from Remark `rem:not_all` (`main.tex:1086-1087`). -/
def evenIdentityTransducer : SubsequentialTransducer Unit Unit Bool where
  start := false
  trans q _ := some (!q, [()])
  term q := if !q then some [] else none

private theorem evenIdentityTransducer_runFrom (q : Bool) (w : List Unit) :
    evenIdentityTransducer.runFrom q w =
      some (if Even w.length then q else !q, w) := by
  induction w generalizing q with
  | nil => simp [SubsequentialTransducer.runFrom_nil]
  | cons a w ih =>
    cases a
    rw [SubsequentialTransducer.runFrom_cons]
    change (some (!q, [()])).bind _ = _
    rw [Option.bind_some]
    dsimp only
    rw [ih (!q), Option.map_some]
    simp only [List.length_cons, Nat.even_add_one, Option.some.injEq, Prod.mk.injEq,
      List.singleton_append, and_true]
    by_cases he : Even w.length
    · simp [he]
    · simp [he]

theorem evenIdentityTransducer_output (w : List Unit) :
    evenIdentityTransducer.output w = some w := by
  rw [SubsequentialTransducer.output_eq_outFrom, SubsequentialTransducer.outFrom_eq_map_snd]
  change (evenIdentityTransducer.runFrom false w).map Prod.snd = some w
  rw [evenIdentityTransducer_runFrom]
  rfl

theorem evenIdentityTransducer_compute (w : List Unit) :
    evenIdentityTransducer.compute w = if Even w.length then some w else none := by
  rw [SubsequentialTransducer.compute_eq_bind]
  change (evenIdentityTransducer.runFrom false w).bind _ = _
  rw [evenIdentityTransducer_runFrom, Option.bind_some]
  by_cases he : Even w.length
  · simp [he, evenIdentityTransducer]
  · simp [he, evenIdentityTransducer]

/-- Remark `rem:not_all` (`main.tex:1087`): `evenIdentityTransducer` satisfies Condition 2
(output is piecewise monotone — indeed identity — on every state reaching set). -/
theorem evenIdentityTransducer_piecewiseMonotone (q : Bool) :
    IsColexPiecewiseMonotoneOn evenIdentityTransducer.output
      (evenIdentityTransducer.toPartialDFA.reachSet q) := by
  rw [isColexPiecewiseMonotoneOn_iff]
  refine ⟨{evenIdentityTransducer.toPartialDFA.reachSet q}, Set.finite_singleton _, ?_, ?_,
    Set.pairwiseDisjoint_singleton _ id⟩
  · intro C hC
    rw [Set.mem_singleton_iff.mp hC]
    refine ⟨isColexConvexIn_iff.mpr ⟨Set.Subset.rfl, fun _ _ _ _ _ hz _ _ ↦ hz⟩, ?_⟩
    rw [isColexMonotoneOn_iff]
    left
    intro u v _ _ huv y₁ y₂ hy₁ hy₂
    rw [evenIdentityTransducer_output] at hy₁ hy₂
    obtain rfl := Option.some.inj hy₁
    obtain rfl := Option.some.inj hy₂
    exact huv
  · intro x hx
    exact ⟨_, Set.mem_singleton _, hx⟩

/-- Remark `rem:not_all` (`main.tex:1087`): the underlying DFA of `evenIdentityTransducer` is not
a Wheeler DFA. -/
theorem evenIdentityTransducer_not_isWheelerDFA :
    ¬ evenIdentityTransducer.toPartialDFA.IsWheelerDFA := by
  intro hW
  have htot := (PartialDFA.isWheelerDFA_iff.mp hW).2.2 false true (by decide)
  have h0 : [] ∈ evenIdentityTransducer.toPartialDFA.reachSet false := by
    rw [PartialDFA.mem_reachSet, PartialDFA.eval_nil, SubsequentialTransducer.toPartialDFA_start]
    rfl
  have h1 : [()] ∈ evenIdentityTransducer.toPartialDFA.reachSet true := by
    rw [PartialDFA.mem_reachSet, PartialDFA.eval_eq_evalFrom,
      SubsequentialTransducer.toPartialDFA_start, PartialDFA.evalFrom_cons,
      SubsequentialTransducer.toPartialDFA_step]
    simp [evenIdentityTransducer, PartialDFA.evalFrom_nil]
  have h2 : [(), ()] ∈ evenIdentityTransducer.toPartialDFA.reachSet false := by
    rw [PartialDFA.mem_reachSet, PartialDFA.eval_eq_evalFrom,
      SubsequentialTransducer.toPartialDFA_start, PartialDFA.evalFrom_cons,
      SubsequentialTransducer.toPartialDFA_step]
    simp [evenIdentityTransducer, PartialDFA.evalFrom_cons, PartialDFA.evalFrom_nil,
      SubsequentialTransducer.toPartialDFA_step]
  rcases htot with hlt | hgt
  · have h21 := PartialDFA.stateLT_iff.mp hlt h2 h1
    have h12 : colexLT ([()] : List Unit) [(), ()] := by rw [colexLT_iff_lex']; decide
    exact colexLT_asymm h21 h12
  · have h10 := PartialDFA.stateLT_iff.mp hgt h1 h0
    have h01 : colexLT ([] : List Unit) [()] := by rw [colexLT_iff_lex']; decide
    exact colexLT_asymm h10 h01

private theorem unary_list_eq_replicate (w : List Unit) :
    w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (() :: ·) ih

private theorem unary_colexLE_iff (u v : List Unit) :
    colexLE u v ↔ u.length ≤ v.length := by
  have hlt : ∀ a b : List Unit, colexLT a b ↔ a.length < b.length := by
    intro a b
    rw [colexLT_iff_lex']
    conv_lhs => rw [unary_list_eq_replicate a, unary_list_eq_replicate b]
    simp only [List.reverse_replicate]
    generalize a.length = m
    generalize b.length = n
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [List.replicate_zero, List.replicate_succ, Nat.zero_lt_succ, iff_true]
        exact List.Lex.nil
    | succ m ih =>
      cases n with
      | zero =>
        simp only [List.replicate_succ, List.replicate_zero, Nat.not_lt_zero, iff_false]
        intro h; cases h
      | succ n =>
        simp only [List.replicate_succ, Nat.succ_lt_succ_iff]
        constructor
        · intro h
          cases h with
          | rel hlt => exact (lt_irrefl () hlt).elim
          | cons h' => exact (ih n).mp h'
        · intro h
          exact List.Lex.cons ((ih n).mpr h)
  rw [colexLE_iff_lt_or_eq, hlt, le_iff_lt_or_eq]
  constructor
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr rfl
  · rintro (h | heq)
    · exact Or.inl h
    · right
      rw [unary_list_eq_replicate u, unary_list_eq_replicate v, heq]

/-- Remark `rem:not_all` (`main.tex:1087`): `||evenIdentityTransducer||` is not
Wheeler-continuous because `dom(||T||) = {a^{2n}}` is not a Wheeler language. -/
theorem evenIdentityTransducer_not_wheelerContinuous :
    ¬ IsWheelerContinuous evenIdentityTransducer.compute := by
  intro hcont
  let D_all : PartialDFA Unit Unit := { start := (), step := fun _ _ ↦ some (), accept := {()} }
  have hD_all : D_all.IsWheelerDFA := by
    rw [PartialDFA.isWheelerDFA_iff]
    refine ⟨inferInstance, ?_, fun p q hpq ↦ (hpq (Subsingleton.elim p q)).elim⟩
    rw [PartialDFA.isAccessible_iff]
    intro q
    exact ⟨[], by cases q; rw [PartialDFA.mem_reachSet, PartialDFA.eval_nil]⟩
  have hL : IsWheelerLanguage D_all.accepts := isWheelerLanguage_of_partialDFA hD_all
  let Dset : Set (List Unit) := D_all.accepts
  have hK : IsWheelerLanguage (partPreimage evenIdentityTransducer.compute Dset : Language Unit) :=
    (isWheelerContinuous_iff.mp hcont) D_all.accepts hL
  have hK_eq : (partPreimage evenIdentityTransducer.compute Dset : Set (List Unit)) =
      {w | Even w.length} := by
    ext w
    rw [mem_partPreimage, evenIdentityTransducer_compute]
    have hmem : ∀ y : List Unit, y ∈ Dset := by
      intro y
      change y ∈ D_all.accepts
      rw [PartialDFA.mem_accepts]
      refine ⟨(), Set.mem_singleton (), ?_⟩
      induction y with
      | nil => rw [PartialDFA.eval_nil]
      | cons a y ih =>
        rw [PartialDFA.eval_eq_evalFrom] at ih ⊢
        simpa [PartialDFA.evalFrom_cons, D_all] using ih
    by_cases he : Even w.length
    · simp [he, hmem]
    · simp [he]
  have hfc := (isWheelerLanguage_unary_iff_finite_or_cofinite
    (partPreimage evenIdentityTransducer.compute Dset : Language Unit)).mp hK
  rw [hK_eq] at hfc
  rcases hfc with hfin | hcofin
  · have hinj : Function.Injective (fun n : ℕ ↦ List.replicate (2 * n) ()) := by
      intro i j hij
      have hlen := congr_arg List.length hij
      simp only [List.length_replicate] at hlen
      omega
    have hinf : ({w : List Unit | Even w.length}).Infinite := by
      refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
      simp [List.length_replicate]
    exact hinf hfin
  · have hinj : Function.Injective (fun n : ℕ ↦ List.replicate (2 * n + 1) ()) := by
      intro i j hij
      have hlen := congr_arg List.length hij
      simp only [List.length_replicate] at hlen
      omega
    have hinf : ({w : List Unit | Even w.length}ᶜ).Infinite := by
      refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
      simp [List.length_replicate]
    exact hinf hcofin

/-! ### Counterexample 2: Dropping Condition 2 (`main.tex:1089-1188`) -/

/-- Letterwise bit complementation on `Fin 2`. -/
def bitFlip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

/-- Total partial function `f(w) = w̄` (`main.tex:1098-1105`). -/
def bitComplement (w : List (Fin 2)) : Option (List (Fin 2)) :=
  some (w.map bitFlip)

/-- The 1-state bit-complementation transducer `(q, 0, 1, q), (q, 1, 0, q)` (`main.tex:1107`). -/
def bitComplementTransducer : SubsequentialTransducer (Fin 2) (Fin 2) Unit where
  start := ()
  trans _ a := some ((), [bitFlip a])
  term _ := some []

private theorem bitComplementTransducer_runFrom (w : List (Fin 2)) :
    bitComplementTransducer.runFrom () w = some ((), w.map bitFlip) := by
  induction w with
  | nil => simp [SubsequentialTransducer.runFrom_nil]
  | cons a w ih =>
    rw [SubsequentialTransducer.runFrom_cons]
    change (some ((), [bitFlip a])).bind _ = _
    rw [Option.bind_some]
    dsimp only
    rw [ih, Option.map_some]
    rfl

theorem bitComplementTransducer_compute :
    bitComplementTransducer.compute = bitComplement := by
  funext w
  rw [SubsequentialTransducer.compute_eq_bind]
  change (bitComplementTransducer.runFrom () w).bind _ = _
  rw [bitComplementTransducer_runFrom, Option.bind_some]
  simp [bitComplementTransducer, bitComplement]

/-- Remark `rem:not_all` (`main.tex:1107`): the underlying DFA of `bitComplementTransducer` is
a Wheeler DFA. -/
theorem bitComplementTransducer_isWheelerDFA :
    bitComplementTransducer.toPartialDFA.IsWheelerDFA := by
  rw [PartialDFA.isWheelerDFA_iff]
  refine ⟨inferInstance, ?_, fun p q hpq ↦ (hpq (Subsingleton.elim p q)).elim⟩
  rw [PartialDFA.isAccessible_iff]
  intro q
  exact ⟨[], by
    cases q
    rw [PartialDFA.mem_reachSet, PartialDFA.eval_nil, SubsequentialTransducer.toPartialDFA_start]⟩

/-- Alternating test sequence `α_{2k} = 001^k`, `α_{2k+1} = 1^{k+1}` (`main.tex:1109-1112`). -/
private def altSeq (n : ℕ) : List (Fin 2) :=
  if n % 2 = 0 then [0, 0] ++ List.replicate (n / 2) 1 else List.replicate (n / 2 + 1) 1

private theorem altSeq_even (k : ℕ) : altSeq (2 * k) = [0, 0] ++ List.replicate k 1 := by
  simp [altSeq]

private theorem altSeq_odd (k : ℕ) : altSeq (2 * k + 1) = List.replicate (k + 1) 1 := by
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [altSeq, h2]

private theorem altSeq_strictMono : StrictMono (fun n ↦ ColexWord.mk (altSeq n)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ colexWord_lt_iff.mpr ?_
  by_cases hpar : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [altSeq_even, altSeq_odd, colexLT_iff_lex', List.reverse_append, List.reverse_replicate,
      List.reverse_replicate, List.replicate_succ']
    exact lex_append_left' (List.replicate k 1)
      (lex_cons_lt' (by decide : (0 : Fin 2) < 1) [0] [])
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, altSeq_odd, altSeq_even, colexLT_iff_lex', List.reverse_append, List.reverse_replicate]
    have hnil : List.Lex (· < ·) ([] : List (Fin 2)) [0, 0] := List.Lex.nil
    simpa using lex_append_left' (List.replicate (k + 1) 1) hnil

/-- Remark `rem:not_all` (`main.tex:1108-1117`): `bitComplement` is not piecewise monotone. -/
theorem bitComplement_not_piecewiseMonotone : ¬ IsColexPiecewiseMonotone bitComplement := by
  intro hpm
  have hdom : ∀ n, altSeq n ∈ partDom bitComplement := fun n ↦
    mem_partDom.mpr ⟨(altSeq n).map bitFlip, rfl⟩
  have hmono : IsColexMonotoneSeq altSeq := by
    rw [isColexMonotoneSeq_iff]
    exact Or.inl fun i j hij ↦ colexWord_le_iff.mp (altSeq_strictMono.monotone hij)
  obtain ⟨N, hN⟩ := (isColexPiecewiseMonotone_iff.mp hpm).eventually_monotone_seq
    hdom hmono (fun n ↦ rfl)
  have hlt1 : colexLT ((altSeq (2 * N + 1)).map bitFlip) ((altSeq (2 * N)).map bitFlip) := by
    rw [altSeq_odd, altSeq_even, colexLT_iff_lex']
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, bitFlip,
      ↓reduceIte, one_ne_zero, List.reverse_append, List.reverse_replicate]
    rw [List.replicate_succ']
    exact lex_append_left' (List.replicate N 0)
      (lex_cons_lt' (by decide : (0 : Fin 2) < 1) [] [1])
  have hlt2 : colexLT ((altSeq (2 * N + 1)).map bitFlip) ((altSeq (2 * N + 2)).map bitFlip) := by
    have h2 : 2 * N + 2 = 2 * (N + 1) := by omega
    rw [h2, altSeq_odd, altSeq_even, colexLT_iff_lex']
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, bitFlip,
      ↓reduceIte, one_ne_zero, List.reverse_append, List.reverse_replicate]
    have hnil : List.Lex (· < ·) ([] : List (Fin 2)) [1, 1] := List.Lex.nil
    simpa using lex_append_left' (List.replicate (N + 1) 0) hnil
  rcases isColexMonotoneSeq_iff.mp hN with hinc | hdec
  · have hle := hinc (i := N) (j := N + 1) (by omega)
    have heq1 : N + N = 2 * N := by omega
    have heq2 : N + (N + 1) = 2 * N + 1 := by omega
    rw [heq1, heq2] at hle
    exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt1 hle)
  · have hle := hdec (i := N + 1) (j := N + 2) (by omega)
    have heq1 : N + (N + 1) = 2 * N + 1 := by omega
    have heq2 : N + (N + 2) = 2 * N + 2 := by omega
    rw [heq1, heq2] at hle
    exact colexLT_irrefl _ (colexLT_of_lt_of_le hlt2 hle)

/-- The Wheeler language `L = 0* ∪ 110*1` (`main.tex:1121`). -/
def ex2Lang : Language (Fin 2) :=
  {w | (∃ k, w = List.replicate k 0) ∨ (∃ k, w = [1, 1] ++ List.replicate k 0 ++ [1])}

/-- A 7-state Wheeler DFA recognizing `ex2Lang = 0* ∪ 110*1`, with co-lex state order
`0 ({ε}) < 1 (0⁺) < 2 (110⁺) < 3 ({1}) < 4 (110⁺1) < 5 ({11}) < 6 ({111})`. -/
def ex2DFA : PartialDFA (Fin 2) (Fin 7) where
  start := 0
  step q a :=
    match q.val, a.val with
    | 0, 0 => some 1
    | 0, 1 => some 3
    | 1, 0 => some 1
    | 3, 1 => some 5
    | 5, 0 => some 2
    | 5, 1 => some 6
    | 2, 0 => some 2
    | 2, 1 => some 4
    | _, _ => none
  accept := {0, 1, 4, 6}

private theorem ex2DFA_eval_iff (w : List (Fin 2)) (q : Fin 7) :
    ex2DFA.eval w = some q ↔
      (q = 0 ∧ w = []) ∨
      (q = 1 ∧ ∃ k, w = List.replicate (k + 1) 0) ∨
      (q = 2 ∧ ∃ k, w = [1, 1] ++ List.replicate (k + 1) 0) ∨
      (q = 3 ∧ w = [1]) ∨
      (q = 4 ∧ ∃ k, w = [1, 1] ++ List.replicate (k + 1) 0 ++ [1]) ∨
      (q = 5 ∧ w = [1, 1]) ∨
      (q = 6 ∧ w = [1, 1, 1]) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [PartialDFA.eval_nil]
    change (some (0 : Fin 7) = some q) ↔ _
    constructor
    · intro h
      exact Or.inl ⟨(Option.some.inj h).symm, rfl⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, k, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · rfl
      · simp at h
      · simp at h
      · cases h
      · simp at h
      · cases h
      · cases h
  | append_singleton w a ih =>
    rw [PartialDFA.eval_append_singleton]
    have hstep : ∀ (p : Fin 7) (a : Fin 2) (q : Fin 7),
        ex2DFA.step p a = some q ↔
          (p = 0 ∧ a = 0 ∧ q = 1) ∨ (p = 0 ∧ a = 1 ∧ q = 3) ∨
          (p = 1 ∧ a = 0 ∧ q = 1) ∨ (p = 3 ∧ a = 1 ∧ q = 5) ∨
          (p = 5 ∧ a = 0 ∧ q = 2) ∨ (p = 5 ∧ a = 1 ∧ q = 6) ∨
          (p = 2 ∧ a = 0 ∧ q = 2) ∨ (p = 2 ∧ a = 1 ∧ q = 4) := by
      intro p a q
      fin_cases p <;> fin_cases a <;> simp [ex2DFA, eq_comm]
    constructor
    · intro h
      cases hev : ex2DFA.eval w with
      | none => simp [hev] at h
      | some p =>
        simp only [hev, Option.bind_some] at h
        have hp := (ih p).mp hev
        rcases (hstep p a q).mp h with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rcases hp with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
            first | exact Or.inr (Or.inl ⟨rfl, 0, rfl⟩) | cases h0
        · rcases hp with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
            first | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨_, k, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ <;> try cases h0
          exact Or.inr (Or.inl ⟨rfl, k + 1, by simp [List.replicate_succ']⟩)
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
            first | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ <;>
            first | exact Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ <;>
            first
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) | cases h0
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, k, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ <;> try cases h0
          exact Or.inr (Or.inr (Or.inl
            ⟨rfl, k + 1, by simp [List.replicate_succ', List.append_assoc]⟩))
        · rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, k, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ <;> try cases h0
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))))
    · rintro (⟨rfl, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, h⟩ | ⟨rfl, k, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · simp at h
      · cases k with
        | zero =>
          have h' : w ++ [a] = [] ++ [0] := by simpa using h
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h'
          simp [PartialDFA.eval_nil, ex2DFA]
        | succ k =>
          rw [List.replicate_succ'] at h
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h
          rw [(ih 1).mpr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)), Option.bind_some]
          rfl
      · cases k with
        | zero =>
          have h' : w ++ [a] = [1, 1] ++ [0] := by simpa using h
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h'
          rw [(ih 5).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
            Option.bind_some]
          rfl
        | succ k =>
          have h' : w ++ [a] = ([1, 1] ++ List.replicate (k + 1) 0) ++ [0] := by
            simpa [List.replicate_succ', List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h'
          rw [(ih 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))), Option.bind_some]
          rfl
      · have h' : w ++ [a] = [] ++ [1] := by simpa using h
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h'
        simp [PartialDFA.eval_nil, ex2DFA]
      · obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h
        rw [(ih 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))), Option.bind_some]
        rfl
      · have h' : w ++ [a] = [1] ++ [1] := by simpa using h
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h'
        rw [(ih 3).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), Option.bind_some]
        rfl
      · have h' : w ++ [a] = [1, 1] ++ [1] := by simpa using h
        obtain ⟨rfl, rfl⟩ := list_append_singleton_inj' h'
        rw [(ih 5).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
          Option.bind_some]
        rfl

/-- Remark `rem:not_all` (`main.tex:1119-1122`): `L = 0* ∪ 110*1` is a Wheeler language. -/
theorem ex2Lang_isWheelerLanguage : IsWheelerLanguage ex2Lang := by
  have hacc : ex2DFA.IsAccessible := by
    rw [PartialDFA.isAccessible_iff]
    intro q
    fin_cases q
    · exact ⟨[], PartialDFA.mem_reachSet.mpr ((ex2DFA_eval_iff [] 0).mpr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨[0], PartialDFA.mem_reachSet.mpr
        ((ex2DFA_eval_iff [0] 1).mpr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)))⟩
    · exact ⟨[1, 1, 0], PartialDFA.mem_reachSet.mpr ((ex2DFA_eval_iff [1, 1, 0] 2).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))))⟩
    · exact ⟨[1], PartialDFA.mem_reachSet.mpr ((ex2DFA_eval_iff [1] 3).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
    · exact ⟨[1, 1, 0, 1], PartialDFA.mem_reachSet.mpr ((ex2DFA_eval_iff [1, 1, 0, 1] 4).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩))))))⟩
    · exact ⟨[1, 1], PartialDFA.mem_reachSet.mpr ((ex2DFA_eval_iff [1, 1] 5).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
    · exact ⟨[1, 1, 1], PartialDFA.mem_reachSet.mpr ((ex2DFA_eval_iff [1, 1, 1] 6).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))⟩
  have hreach := fun q w ↦ (PartialDFA.mem_reachSet (A := ex2DFA) (q := q) (w := w)).trans
    (ex2DFA_eval_iff w q)
  have hstep : ∀ i : Fin 6, ex2DFA.stateLT i.castSucc i.succ := by
    intro i
    fin_cases i
    · -- 0 < 1
      rw [PartialDFA.stateLT_iff]
      intro u hu v hv
      rcases (hreach 0 u).mp hu with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rcases (hreach 1 v).mp hv with ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rw [colexLT_iff_lex', List.reverse_replicate, List.replicate_succ]
      exact List.Lex.nil
    · -- 1 < 2: `0^{j+1} < 0^{k+1} 11`
      rw [PartialDFA.stateLT_iff]
      intro u hu v hv
      rcases (hreach 1 u).mp hu with ⟨h, _⟩ | ⟨_, j, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rcases (hreach 2 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rw [colexLT_iff_lex', List.reverse_append, List.reverse_replicate, List.reverse_replicate]
      have hcmp : ∀ m n : ℕ,
          List.Lex (· < ·) (List.replicate m (0 : Fin 2)) (List.replicate n 0 ++ [1, 1]) := by
        intro m n
        induction m generalizing n with
        | zero =>
          cases n <;> simp [List.replicate_succ]
        | succ m ihm =>
          cases n with
          | zero => exact lex_cons_lt' (by decide : (0 : Fin 2) < 1) _ [1]
          | succ n => exact lex_cons_eq' 0 (ihm n)
      exact hcmp (j + 1) (k + 1)
    · -- 2 < 3: `0^{k+1} 11 < [1]`
      rw [PartialDFA.stateLT_iff]
      intro u hu v hv
      rcases (hreach 2 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rcases (hreach 3 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rw [colexLT_iff_lex', List.reverse_append, List.reverse_replicate, List.replicate_succ]
      exact lex_cons_lt' (by decide : (0 : Fin 2) < 1) _ []
    · -- 3 < 4: `[1] < 1 0^{k+1} 11`
      rw [PartialDFA.stateLT_iff]
      intro u hu v hv
      rcases (hreach 3 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rcases (hreach 4 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rw [colexLT_iff_lex', List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.replicate_succ]
      exact lex_cons_eq' 1 List.Lex.nil
    · -- 4 < 5: `1 0^{k+1} 11 < [1, 1]`
      rw [PartialDFA.stateLT_iff]
      intro u hu v hv
      rcases (hreach 4 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k, rfl⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try cases h
      rcases (hreach 5 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ |
        ⟨h, _⟩ <;> try cases h
      rw [colexLT_iff_lex', List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.replicate_succ]
      exact lex_cons_eq' 1 (lex_cons_lt' (by decide : (0 : Fin 2) < 1) _ [])
    · -- 5 < 6: `[1, 1] < [1, 1, 1]`
      rw [PartialDFA.stateLT_iff]
      intro u hu v hv
      rcases (hreach 5 u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ |
        ⟨h, _⟩ <;> try cases h
      rcases (hreach 6 v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, rfl⟩ <;> try cases h
      rw [colexLT_iff_lex']; decide
  have htrans : ∀ {p q r : Fin 7},
      ex2DFA.stateLT p q → ex2DFA.stateLT q r → ex2DFA.stateLT p r := by
    intro p q r hpq hqr
    rw [PartialDFA.stateLT_iff] at hpq hqr ⊢
    obtain ⟨w, hw⟩ := (PartialDFA.isAccessible_iff.mp hacc) q
    intro u hu v hv
    exact colexLT_trans (hpq hu hw) (hqr hw hv)
  have hlt_all : ∀ {i j : Fin 7}, i < j → ex2DFA.stateLT i j := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i j with
    | zero =>
      have hi6 : i.val < 6 := by omega
      have h1 : (⟨i.val, hi6⟩ : Fin 6).castSucc = i := by ext; rfl
      have h2 : (⟨i.val, hi6⟩ : Fin 6).succ = j := by ext; simp [Fin.succ]; omega
      rw [← h1, ← h2]
      exact hstep ⟨i.val, hi6⟩
    | succ d ih =>
      have hm_lt : i.val + 1 < 7 := by omega
      let m : Fin 7 := ⟨i.val + 1, hm_lt⟩
      have hi6 : i.val < 6 := by omega
      have h1 : (⟨i.val, hi6⟩ : Fin 6).castSucc = i := by ext; rfl
      have h2 : (⟨i.val, hi6⟩ : Fin 6).succ = m := by ext; rfl
      have hs : ex2DFA.stateLT i m := by rw [← h1, ← h2]; exact hstep ⟨i.val, hi6⟩
      exact htrans hs (ih (by change m.val < j.val; dsimp [m]; omega) (by dsimp [m]; omega))
  have hDFA : ex2DFA.IsWheelerDFA := by
    rw [PartialDFA.isWheelerDFA_iff]
    refine ⟨inferInstance, hacc, fun p q hpq ↦ ?_⟩
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact Or.inl (hlt_all hlt)
    · exact Or.inr (hlt_all hgt)
  have hacc_eq : ex2DFA.accepts = ex2Lang := by
    ext w
    rw [PartialDFA.mem_accepts]
    constructor
    · rintro ⟨q, hq, hev⟩
      rcases (ex2DFA_eval_iff w q).mp hev with
        ⟨rfl, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, k, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨k + 1, rfl⟩
      · simp [ex2DFA] at hq
      · simp [ex2DFA] at hq
      · exact Or.inr ⟨k + 1, rfl⟩
      · simp [ex2DFA] at hq
      · exact Or.inr ⟨0, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · cases k with
        | zero =>
          exact ⟨0, by simp [ex2DFA], (ex2DFA_eval_iff _ 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        | succ k =>
          exact ⟨1, by simp [ex2DFA], (ex2DFA_eval_iff _ 1).mpr (Or.inr (Or.inl ⟨rfl, k, rfl⟩))⟩
      · cases k with
        | zero =>
          exact ⟨6, by simp [ex2DFA], (ex2DFA_eval_iff _ 6).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩
        | succ k =>
          exact ⟨4, by simp [ex2DFA], (ex2DFA_eval_iff _ 4).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, rfl⟩)))))⟩
  rw [← hacc_eq]
  exact isWheelerLanguage_of_partialDFA hDFA

/-- Remark `rem:not_all` (`main.tex:1153-1187`): `f⁻¹(0* ∪ 110*1) = 1* ∪ 001*0` is not a
Wheeler language. -/
theorem bitComplement_preimage_ex2Lang_not_wheeler :
    ¬ IsWheelerLanguage (partPreimage bitComplement ex2Lang : Language (Fin 2)) := by
  let Lset : Set (List (Fin 2)) := ex2Lang
  let K : Language (Fin 2) := partPreimage bitComplement Lset
  change ¬ IsWheelerLanguage K
  intro hW
  have hner := ((isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode K).mp hW).2
  have hK_mem : ∀ w, w ∈ K ↔ w.map bitFlip ∈ ex2Lang := by
    intro w
    change w ∈ partPreimage bitComplement Lset ↔ _
    rw [mem_partPreimage]
    simp only [bitComplement, Option.some.injEq, exists_eq_right', Lset]
    rfl
  have hpref : ∀ n, altSeq n ∈ prefSet (K : Set (List (Fin 2))) := by
    intro n
    rw [mem_prefSet]
    by_cases hpar : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      refine ⟨[0], (hK_mem _).mpr (Or.inr ⟨k, ?_⟩)⟩
      rw [altSeq_even]
      simp [bitFlip]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      refine ⟨[], (hK_mem _).mpr (Or.inl ⟨k + 1, ?_⟩)⟩
      rw [altSeq_odd]
      simp [bitFlip]
  have hmono : IsColexMonotoneSeq altSeq := by
    rw [isColexMonotoneSeq_iff]
    exact Or.inl fun i j hij ↦ colexWord_le_iff.mp (altSeq_strictMono.monotone hij)
  obtain ⟨N, hN⟩ := hner altSeq hpref hmono
  have heq := (nerodeEquiv_iff.mp (hN (2 * N) (by omega) (2 * N + 1) (by omega))) []
  simp only [List.append_nil] at heq
  have hodd : altSeq (2 * N + 1) ∈ K := by
    rw [hK_mem, altSeq_odd]
    exact Or.inl ⟨N + 1, by simp [bitFlip]⟩
  have heven : altSeq (2 * N) ∉ K := by
    rw [hK_mem, altSeq_even]
    rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · have h0 : (1 : Fin 2) = 0 := by
        have := congr_arg List.head? hm
        cases m <;> simp [bitFlip, List.replicate_succ] at this
      exact one_ne_zero h0
    · cases N with
      | zero =>
        have hlen := congr_arg List.length hm
        simp [bitFlip] at hlen
      | succ N =>
        have hlast := congr_arg List.getLast? hm
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, bitFlip,
          ↓reduceIte, one_ne_zero, List.replicate_succ', ← List.append_assoc,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton,
          Option.some.injEq] at hlast
        exact zero_ne_one hlast
  exact heven (heq.mpr hodd)

/-- Remark `rem:not_all` (`main.tex:1107, 1189`): `bitComplement` is not Wheeler-continuous. -/
theorem bitComplement_not_wheelerContinuous : ¬ IsWheelerContinuous bitComplement := by
  intro hcont
  exact bitComplement_preimage_ex2Lang_not_wheeler
    ((isWheelerContinuous_iff.mp hcont) ex2Lang ex2Lang_isWheelerLanguage)

/-! ### Counterexample 3: Wheeler-Continuous Yet Not Wheeler (`main.tex:1190-1230`) -/

/-- The unary partial function `f(a^n) = a^⌊n/2⌋` (`main.tex:1198`). -/
def halfUnaryFunction (w : List Unit) : Option (List Unit) :=
  some (List.replicate (w.length / 2) ())

/-- The 2-state transducer realizing `f(a^n) = a^⌊n/2⌋` (`main.tex:1209-1215`). -/
def halfUnaryTransducer : SubsequentialTransducer Unit Unit Bool where
  start := false
  trans q _ := if !q then some (true, []) else some (false, [()])
  term _ := some []

private theorem halfUnaryTransducer_runFrom (q : Bool) (w : List Unit) :
    halfUnaryTransducer.runFrom q w =
      some (if Even w.length then q else !q,
        List.replicate ((w.length + if q then 1 else 0) / 2) ()) := by
  induction w generalizing q with
  | nil =>
    cases q <;> simp [SubsequentialTransducer.runFrom_nil]
  | cons a w ih =>
    cases a
    rw [SubsequentialTransducer.runFrom_cons]
    cases q
    · change (some (true, [])).bind _ = _
      rw [Option.bind_some]
      dsimp only
      rw [ih true, Option.map_some]
      simp only [List.length_cons, Nat.even_add_one, List.nil_append, ↓reduceIte,
        Bool.false_eq_true, Nat.add_zero, Option.some.injEq, Prod.mk.injEq, and_true]
      by_cases he : Even w.length <;> simp [he]
    · change (some (false, [()])).bind _ = _
      rw [Option.bind_some]
      dsimp only
      rw [ih false, Option.map_some]
      simp only [List.length_cons, Nat.even_add_one, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        List.singleton_append, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by by_cases he : Even w.length <;> simp [he], ?_⟩
      have hdiv : (w.length + 1 + 1) / 2 = w.length / 2 + 1 := by omega
      rw [hdiv, List.replicate_succ]

theorem halfUnaryTransducer_compute : halfUnaryTransducer.compute = halfUnaryFunction := by
  funext w
  rw [SubsequentialTransducer.compute_eq_bind]
  change (halfUnaryTransducer.runFrom false w).bind _ = _
  rw [halfUnaryTransducer_runFrom, Option.bind_some]
  simp [halfUnaryTransducer, halfUnaryFunction]

/-- Remark `rem:not_all` (`main.tex:1209`): `f(a^n) = a^⌊n/2⌋` is subsequential. -/
theorem halfUnaryFunction_isSubsequential : IsSubsequential halfUnaryFunction := by
  rw [← halfUnaryTransducer_compute]
  exact isSubsequential_of_transducer (T := halfUnaryTransducer)

/-- Remark `rem:not_all` (`main.tex:1216`): `f(a^n) = a^⌊n/2⌋` is monotone nondecreasing
(hence piecewise monotone). -/
theorem halfUnaryFunction_isColexPiecewiseMonotone :
    IsColexPiecewiseMonotone halfUnaryFunction := by
  rw [isColexPiecewiseMonotone_iff, isColexPiecewiseMonotoneOn_iff]
  refine ⟨{partDom halfUnaryFunction}, Set.finite_singleton _, ?_, ?_,
    Set.pairwiseDisjoint_singleton _ id⟩
  · intro C hC
    rw [Set.mem_singleton_iff.mp hC]
    refine ⟨isColexConvexIn_iff.mpr ⟨Set.Subset.rfl, fun _ _ _ _ _ hz _ _ ↦ hz⟩, ?_⟩
    rw [isColexMonotoneOn_iff]
    left
    intro u v _ _ huv y₁ y₂ hy₁ hy₂
    obtain rfl := Option.some.inj hy₁
    obtain rfl := Option.some.inj hy₂
    rw [unary_colexLE_iff] at huv ⊢
    simp only [List.length_replicate]
    exact Nat.div_le_div_right huv
  · intro x hx
    exact ⟨_, Set.mem_singleton _, hx⟩

/-- Remark `rem:not_all` (`main.tex:1217`): `f(a^n) = a^⌊n/2⌋` is Wheeler-continuous. -/
theorem halfUnaryFunction_wheelerContinuous : IsWheelerContinuous halfUnaryFunction := by
  rw [isWheelerContinuous_iff]
  intro L hL
  let Lset : Set (List Unit) := L
  let K : Language Unit := partPreimage halfUnaryFunction Lset
  change IsWheelerLanguage K
  rw [isWheelerLanguage_unary_iff_finite_or_cofinite]
  have hK_mem : ∀ w, w ∈ (K : Set (List Unit)) ↔ List.replicate (w.length / 2) () ∈ L := by
    intro w
    change w ∈ partPreimage halfUnaryFunction Lset ↔ _
    rw [mem_partPreimage]
    simp only [halfUnaryFunction, Option.some.injEq, exists_eq_right', Lset]
    rfl
  have hbound_fin : ∀ M : ℕ, ({w : List Unit | w.length < M}).Finite := by
    intro M
    have hsub : {w : List Unit | w.length < M} ⊆
        (fun k : Fin M ↦ List.replicate k.val ()) '' Set.univ := by
      intro w hw
      exact ⟨⟨w.length, hw⟩, Set.mem_univ _, (unary_list_eq_replicate w).symm⟩
    exact (Set.finite_univ.image _).subset hsub
  rcases (isWheelerLanguage_unary_iff_finite_or_cofinite L).mp hL with hfin | hcofin
  · left
    obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ L, y.length < M := by
      let S : Finset ℕ := hfin.toFinset.image List.length
      refine ⟨S.sup id + 1, fun y hy ↦ ?_⟩
      have hmem : y.length ∈ S := Finset.mem_image.mpr ⟨y, hfin.mem_toFinset.mpr hy, rfl⟩
      have hle : y.length ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    refine (hbound_fin (2 * M)).subset fun w hw ↦ ?_
    have hy := hM _ ((hK_mem w).mp hw)
    simp only [List.length_replicate] at hy
    change w.length < 2 * M
    omega
  · right
    obtain ⟨M, hM⟩ : ∃ M, ∀ y ∉ L, y.length < M := by
      let S : Finset ℕ := hcofin.toFinset.image List.length
      refine ⟨S.sup id + 1, fun y hy ↦ ?_⟩
      have hmem : y.length ∈ S := Finset.mem_image.mpr ⟨y, hcofin.mem_toFinset.mpr hy, rfl⟩
      have hle : y.length ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    refine (hbound_fin (2 * M)).subset fun w hw ↦ ?_
    have hy := hM _ (fun h ↦ hw ((hK_mem w).mpr h))
    simp only [List.length_replicate] at hy
    change w.length < 2 * M
    omega

/-- Remark `rem:not_all` (`main.tex:1219-1230`): `f(a^n) = a^⌊n/2⌋` is not computed by any
Wheeler transducer. -/
theorem halfUnaryFunction_not_isWheelerFunction : ¬ IsWheelerFunction halfUnaryFunction := by
  intro hW
  obtain ⟨Q, T, hWT, hcomp⟩ := isWheelerFunction_iff.mp hW
  obtain ⟨hDFA, _⟩ := SubsequentialTransducer.isWheeler_iff.mp hWT
  have hdef : ∀ n, (T.toPartialDFA.eval (List.replicate n ())).isSome := by
    intro n
    have hc : T.compute (List.replicate n ()) = some (List.replicate (n / 2) ()) := by
      simp [hcomp, halfUnaryFunction]
    obtain ⟨r, _, _, hrun, _, _⟩ := T.compute_eq_some_iff.mp hc
    have hev : T.toPartialDFA.eval (List.replicate n ()) = some r := by
      rw [← T.runFrom_start_fst_eq_eval, hrun]; rfl
    simp [hev]
  have hmono : IsColexMonotoneSeq (fun n ↦ List.replicate n ()) := by
    rw [isColexMonotoneSeq_iff]
    left
    intro i j hij
    rw [unary_colexLE_iff, List.length_replicate, List.length_replicate]
    exact hij
  obtain ⟨N, q, hN⟩ := hDFA.eventually_const_eval hdef hmono
  -- Extract the self-loop `(q, (), α, q)` and terminal output `t(q) = α'`.
  have hN0 : T.toPartialDFA.eval (List.replicate N ()) = some q := hN N le_rfl
  have hN1 : T.toPartialDFA.eval (List.replicate (N + 1) ()) = some q := hN (N + 1) (by omega)
  rw [List.replicate_succ', PartialDFA.eval_append_singleton, hN0, Option.bind_some] at hN1
  have htr_ex : ∃ α, T.trans q () = some (q, α) := by
    rw [SubsequentialTransducer.toPartialDFA_step] at hN1
    cases ht : T.trans q () with
    | none => simp [ht] at hN1
    | some p =>
      rcases p with ⟨q', α⟩
      simp only [ht, Option.map_some, Option.some.injEq] at hN1
      subst hN1
      exact ⟨α, rfl⟩
  obtain ⟨α, hα⟩ := htr_ex
  have hrunN_ex : ∃ outN, T.runFrom T.start (List.replicate N ()) = some (q, outN) := by
    rw [← T.runFrom_start_fst_eq_eval] at hN0
    cases hr : T.runFrom T.start (List.replicate N ()) with
    | none => simp [hr] at hN0
    | some p =>
      rcases p with ⟨q', outN⟩
      simp only [hr, Option.map_some, Option.some.injEq] at hN0
      subst hN0
      exact ⟨outN, rfl⟩
  obtain ⟨outN, houtN⟩ := hrunN_ex
  have hterm_ex : ∃ α', T.term q = some α' := by
    have hc : T.compute (List.replicate N ()) = some (List.replicate (N / 2) ()) := by
      simp [hcomp, halfUnaryFunction]
    rw [T.compute_eq_bind, houtN, Option.bind_some] at hc
    cases ht : T.term q with
    | none => simp [ht] at hc
    | some α' => exact ⟨α', rfl⟩
  obtain ⟨α', hα'⟩ := hterm_ex
  have hrun_loop : ∀ k, T.runFrom q (List.replicate k ()) = some (q, repeatList α k) := by
    intro k
    induction k with
    | zero => simp [repeatList_zero]
    | succ k ih =>
      rw [List.replicate_succ, repeatList_succ_left, SubsequentialTransducer.runFrom_cons, hα,
        Option.bind_some]
      dsimp only
      rw [ih, Option.map_some]
  have hlen : ∀ k, (N + k) / 2 = outN.length + k * α.length + α'.length := by
    intro k
    have hc : T.compute (List.replicate (N + k) ()) = some (List.replicate ((N + k) / 2) ()) := by
      simp [hcomp, halfUnaryFunction]
    rw [T.compute_eq_bind, List.replicate_add, T.runFrom_append, houtN, Option.bind_some] at hc
    dsimp only at hc
    rw [hrun_loop k, Option.map_some, Option.bind_some] at hc
    dsimp only at hc
    rw [hα', Option.map_some, Option.some.injEq] at hc
    have h1 := congr_arg List.length hc
    simp only [List.length_append, repeatList_length, List.length_replicate] at h1
    exact h1.symm
  have h0 := hlen 0
  have h2 := hlen 2
  omega

end Papers.arxiv_2606_29405
