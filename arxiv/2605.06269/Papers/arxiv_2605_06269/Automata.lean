module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.RelationDist
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Finite State Automata and Computable Regular-Language Toolkit

This module formalizes Definition `def:fsa` (`main.tex:139-150`) for nondeterministic and
deterministic (sequential) finite state automata, bridged to CSLib's
`Cslib.Automata.NA.FinAcc` and `Cslib.Automata.DA.FinAcc`.

It provides a fully computable finite-automata toolkit: finite-graph reachability, trimming,
powerset determinization, complementation, Boolean product, emptiness, inclusion, and NFA language
equivalence (`main.tex:150, 311`).

## Main definitions

* `Papers.arxiv_2605_06269.EpsilonNFA`, `Papers.arxiv_2605_06269.RealTimeNFA`,
  `Papers.arxiv_2605_06269.SeqAutomaton`, `Papers.arxiv_2605_06269.TotalDFA`:
  finite state automata models matching Definition `def:fsa`.
* `Papers.arxiv_2605_06269.reachableSet`: computable fixed-point reachability in finite directed
  graphs.
* `Papers.arxiv_2605_06269.RealTimeNFA.toDFA`,
  `Papers.arxiv_2605_06269.RealTimeNFA.equivDecide`,
  `Papers.arxiv_2605_06269.SeqAutomaton.trimStates`: powerset construction, equivalence testing,
  and trimming.

## Main results

* `Papers.arxiv_2605_06269.mem_reachableSet_iff`: exact characterization of `reachableSet`.
* `Papers.arxiv_2605_06269.RealTimeNFA.toDFA_lang`: exact language preservation of powerset
  determinization.
* `Papers.arxiv_2605_06269.RealTimeNFA.equivDecide_eq_true_iff`: decidability of NFA language
  equivalence (`main.tex:150, 311`).
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Graph paths and computable finite-state reachability -/

section GraphReach

variable {Q : Type*}

/-- A walk of length `n` in a directed graph `edge` from `p` to `q`. -/
inductive GraphWalk (edge : Q → Q → Bool) : Q → Q → ℕ → Prop
  | nil (q : Q) : GraphWalk edge q q 0
  | cons {p r q : Q} {n : ℕ} : edge p r = true → GraphWalk edge r q n → GraphWalk edge p q (n + 1)

/-- Concatenate two walks in `edge`. -/
theorem GraphWalk.trans {edge : Q → Q → Bool} {p r q : Q} {m n : ℕ}
    (h1 : GraphWalk edge p r m) (h2 : GraphWalk edge r q n) :
    GraphWalk edge p q (m + n) := by
  induction h1 with
  | nil => simpa using h2
  | cons he _ ih =>
    rw [Nat.succ_add]
    exact .cons he (ih h2)

/-- A walk reversed in the transposed graph. -/
theorem GraphWalk.reverse {edge : Q → Q → Bool} {p q : Q} {n : ℕ}
    (h : GraphWalk edge p q n) : GraphWalk (fun a b ↦ edge b a) q p n := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih =>
    simpa [Nat.add_comm] using ih.trans (.cons he (.nil _))

/-- Equivalence between `GraphWalk` and a vertex list `vs` of length `n` starting from `p`. -/
def IsEdgePath (edge : Q → Q → Bool) : Q → List Q → Prop
  | _, [] => True
  | p, q :: qs => edge p q = true ∧ IsEdgePath edge q qs

/-- Final vertex of a non-empty or empty step sequence starting at `p`. -/
@[expose] def pathEnd (p : Q) : List Q → Q
  | [] => p
  | q :: qs => pathEnd q qs

@[simp] theorem pathEnd_nil (p : Q) : pathEnd p [] = p := rfl

@[simp] theorem pathEnd_cons (p q : Q) (qs : List Q) : pathEnd p (q :: qs) = pathEnd q qs := rfl

theorem pathEnd_append (p : Q) (xs ys : List Q) :
    pathEnd p (xs ++ ys) = pathEnd (pathEnd p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem isEdgePath_append {edge : Q → Q → Bool} {p : Q} {xs ys : List Q} :
    IsEdgePath edge p (xs ++ ys) ↔ IsEdgePath edge p xs ∧ IsEdgePath edge (pathEnd p xs) ys := by
  induction xs generalizing p with
  | nil => simp [IsEdgePath]
  | cons x xs ih =>
    simp only [List.cons_append, IsEdgePath, pathEnd_cons, ih, and_assoc]

theorem graphWalk_iff_exists_isEdgePath {edge : Q → Q → Bool} {p q : Q} {n : ℕ} :
    GraphWalk edge p q n ↔
      ∃ qs : List Q, qs.length = n ∧ IsEdgePath edge p qs ∧ pathEnd p qs = q := by
  constructor
  · intro h
    induction h with
    | nil r => exact ⟨[], rfl, trivial, rfl⟩
    | cons he _ ih =>
      obtain ⟨qs, hlen, hpath, hend⟩ := ih
      exact ⟨_ :: qs, by simp [hlen], ⟨he, hpath⟩, hend⟩
  · rintro ⟨qs, hlen, hpath, hend⟩
    induction qs generalizing p n with
    | nil =>
      cases hlen; cases hend
      exact .nil p
    | cons r qs ih =>
      cases hlen
      exact .cons hpath.1 (ih rfl hpath.2 hend)

/-- Every walk in a finite directed graph can be shortened to length strictly less than `|Q|`. -/
theorem exists_short_graphWalk [Fintype Q] {edge : Q → Q → Bool} {p q : Q} {n : ℕ}
    (h : GraphWalk edge p q n) :
    ∃ m < Fintype.card Q, GraphWalk edge p q m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < Fintype.card Q
    · exact ⟨n, hlt, h⟩
    · obtain ⟨qs, hlen, hpath, hend⟩ := graphWalk_iff_exists_isEdgePath.mp h
      let vs : List Q := p :: qs
      have hvs_len : Fintype.card Q < vs.length := by simp [vs, hlen]; omega
      have hnot_nodup : ¬ vs.Nodup := by
        intro hnd
        have hle := hnd.length_le_card
        omega
      have hdup : ∃ i j : Fin vs.length, i < j ∧ vs[i.1] = vs[j.1] := by
        by_contra hno
        push Not at hno
        apply hnot_nodup
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        rcases lt_trichotomy i j with hlt' | heq | hgt'
        · exact absurd hij (hno i j hlt')
        · exact heq
        · exact absurd hij.symm (hno j i hgt')
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, heqv⟩ := hdup
      have hij' : i < j := hij
      have hqs_eq : qs = qs.take i ++ (qs.drop i).take (j - i) ++ qs.drop j := by
        have h2 : qs.drop i = (qs.drop i).take (j - i) ++ qs.drop j := by
          have h := (List.take_append_drop (j - i) (qs.drop i)).symm
          rwa [List.drop_drop, Nat.add_sub_of_le (Nat.le_of_lt hij')] at h
        calc qs = qs.take i ++ qs.drop i := (List.take_append_drop i qs).symm
          _ = qs.take i ++ ((qs.drop i).take (j - i) ++ qs.drop j) := congrArg (qs.take i ++ ·) h2
          _ = qs.take i ++ (qs.drop i).take (j - i) ++ qs.drop j := (List.append_assoc _ _ _).symm
      have hpath1 : IsEdgePath edge p (qs.take i) ∧
          IsEdgePath edge (pathEnd p (qs.take i)) ((qs.drop i).take (j - i)) ∧
          IsEdgePath edge (pathEnd p (qs.take i ++ (qs.drop i).take (j - i))) (qs.drop j) := by
        rw [hqs_eq, isEdgePath_append, isEdgePath_append] at hpath
        exact ⟨hpath.1.1, hpath.1.2, hpath.2⟩
      have hend_eq : ∀ k (hk : k < vs.length), pathEnd p (qs.take k) = vs[k]'hk := by
        intro k hk
        cases k with
        | zero => rfl
        | succ k' =>
          have hk' : k' < qs.length := by simp [vs] at hk; omega
          have htake : qs.take (k' + 1) = qs.take k' ++ [qs[k']'hk'] :=
            List.take_succ_eq_append_getElem hk'
          rw [htake, pathEnd_append]
          rfl
      have hmid_eq : qs.take i ++ (qs.drop i).take (j - i) = qs.take j := by
        have h1 : (qs.take j).take i = qs.take i := by
          rw [List.take_take, min_eq_left (Nat.le_of_lt hij')]
        have h2 : (qs.take j).drop i = (qs.drop i).take (j - i) := by
          rw [List.drop_take]
        rw [← h1, ← h2, List.take_append_drop]
      have hvi : pathEnd p (qs.take i) = vs[i]'hi := hend_eq i hi
      have hvj : pathEnd p (qs.take i ++ (qs.drop i).take (j - i)) = vs[j]'hj := by
        rw [hmid_eq]; exact hend_eq j hj
      have hsame : pathEnd p (qs.take i) = pathEnd p (qs.take i ++ (qs.drop i).take (j - i)) := by
        rw [hvi, hvj, heqv]
      let qs' := qs.take i ++ qs.drop j
      have hpath' : IsEdgePath edge p qs' := by
        rw [isEdgePath_append]
        exact ⟨hpath1.1, hsame ▸ hpath1.2.2⟩
      have hend' : pathEnd p qs' = q := by
        simp only [qs']
        rw [pathEnd_append, hsame, ← pathEnd_append, ← hqs_eq, hend]
      have hlen' : qs'.length < n := by
        simp only [qs', List.length_append, List.length_take, List.length_drop, vs,
          List.length_cons] at hi hj ⊢
        omega
      exact ih qs'.length hlen' (graphWalk_iff_exists_isEdgePath.mpr ⟨qs', rfl, hpath', hend'⟩)

/-- One step of BFS expansion along `edge` in a finite state type `Q`. -/
def reachStep [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) (S : Finset Q) : Finset Q :=
  S ∪ Finset.univ.filter fun q ↦ ∃ p ∈ S, edge p q = true

/-- `k` iterations of `reachStep`. -/
def reachIter [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) : ℕ → Finset Q → Finset Q
  | 0, S => S
  | k + 1, S => reachIter edge k (reachStep edge S)

/-- Computable set of all states reachable from `S` along `edge`. -/
def reachableSet [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) (S : Finset Q) : Finset Q :=
  reachIter edge (Fintype.card Q) S

theorem mem_reachStep_iff [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) (S : Finset Q) (q : Q) :
    q ∈ reachStep edge S ↔ q ∈ S ∨ ∃ p ∈ S, edge p q = true := by
  simp [reachStep]

theorem mem_reachIter_iff [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) (k : ℕ)
    (S : Finset Q) (q : Q) :
    q ∈ reachIter edge k S ↔ ∃ p ∈ S, ∃ m ≤ k, GraphWalk edge p q m := by
  induction k generalizing S with
  | zero =>
    constructor
    · intro hq; exact ⟨q, hq, 0, le_rfl, .nil q⟩
    · rintro ⟨p, hp, m, hm, hw⟩
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; cases hw; exact hp
  | succ k ih =>
    rw [reachIter, ih]
    constructor
    · rintro ⟨r, hr, m, hm, hw⟩
      rw [mem_reachStep_iff] at hr
      rcases hr with hrS | ⟨p, hpS, hed⟩
      · exact ⟨r, hrS, m, by omega, hw⟩
      · exact ⟨p, hpS, m + 1, by omega, .cons hed hw⟩
    · rintro ⟨p, hp, m, hm, hw⟩
      cases hw with
      | nil => exact ⟨_, (mem_reachStep_iff _ _ _).mpr (Or.inl hp), 0, by omega, .nil _⟩
      | cons hed hw' =>
        exact ⟨_, (mem_reachStep_iff _ _ _).mpr (Or.inr ⟨p, hp, hed⟩), _, by omega, hw'⟩

/-- Exact characterization of `reachableSet`: `q ∈ reachableSet edge S` iff there exists a walk
from some `p ∈ S` to `q`. -/
theorem mem_reachableSet_iff [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool)
    (S : Finset Q) (q : Q) :
    q ∈ reachableSet edge S ↔ ∃ p ∈ S, ∃ n, GraphWalk edge p q n := by
  rw [reachableSet, mem_reachIter_iff]
  constructor
  · rintro ⟨p, hp, m, _, hw⟩
    exact ⟨p, hp, m, hw⟩
  · rintro ⟨p, hp, n, hw⟩
    obtain ⟨m, hm, hw'⟩ := exists_short_graphWalk hw
    exact ⟨p, hp, m, Nat.le_of_lt hm, hw'⟩

end GraphReach

/-! ### Finite state automata (Definition `def:fsa`, `main.tex:139-150`) -/

section Automata

variable {Q Q₁ Q₂ A : Type*}

/-- Nondeterministic finite state automaton with optional ε-transitions (Definition `def:fsa`,
`main.tex:139-146`). -/
@[ext] structure EpsilonNFA (Q A : Type*) where
  /-- Initial state predicate (`I ⊆ Q`). -/
  init : Q → Bool
  /-- Transition relation (`Δ ⊆ Q × (A ∪ {ε}) × Q`). -/
  step : Q → Option A → Q → Bool
  /-- Final state predicate (`F ⊆ Q`). -/
  accept : Q → Bool

/-- An `EpsilonNFA` is real-time if it has no ε-transitions (`main.tex:149`). -/
def EpsilonNFA.IsRealTime {Q A : Type*} (M : EpsilonNFA Q A) : Prop :=
  ∀ p q, M.step p none q = false

/-- A real-time nondeterministic finite state automaton (`main.tex:141-149`). -/
@[ext] structure RealTimeNFA (Q A : Type*) where
  /-- Initial state predicate (`I ⊆ Q`). -/
  init : Q → Bool
  /-- Transition relation (`Δ ⊆ Q × A × Q`). -/
  step : Q → A → Q → Bool
  /-- Final state predicate (`F ⊆ Q`). -/
  accept : Q → Bool

/-- Embed a real-time NFA into `EpsilonNFA`. -/
def RealTimeNFA.toEpsilonNFA {Q A : Type*} (M : RealTimeNFA Q A) : EpsilonNFA Q A where
  init := M.init
  step p oa q := match oa with | none => false | some a => M.step p a q
  accept := M.accept

theorem RealTimeNFA.toEpsilonNFA_isRealTime {Q A : Type*} (M : RealTimeNFA Q A) :
    M.toEpsilonNFA.IsRealTime := fun _ _ ↦ rfl

/-- Bridge from `RealTimeNFA` to CSLib's `Cslib.Automata.NA.FinAcc`. -/
def RealTimeNFA.toCslibNA {Q A : Type*} (M : RealTimeNFA Q A) : Cslib.Automata.NA.FinAcc Q A where
  Tr p a q := M.step p a q = true
  start := {q | M.init q = true}
  accept := {q | M.accept q = true}

/-- Valid state sequence `qs` from `p` on input word `w` in a `RealTimeNFA`. -/
@[expose] def RealTimeNFA.IsRunFrom {Q A : Type*} (M : RealTimeNFA Q A) : Q → List A → List Q → Prop
  | _, [], [] => True
  | p, a :: w, q :: qs => M.step p a q = true ∧ M.IsRunFrom q w qs
  | _, _, _ => False

@[simp] theorem RealTimeNFA.isRunFrom_nil_nil {Q A : Type*} (M : RealTimeNFA Q A) (p : Q) :
    M.IsRunFrom p [] [] ↔ True := Iff.rfl

@[simp] theorem RealTimeNFA.isRunFrom_nil_cons {Q A : Type*} (M : RealTimeNFA Q A)
    (p q : Q) (qs : List Q) : M.IsRunFrom p [] (q :: qs) ↔ False := Iff.rfl

@[simp] theorem RealTimeNFA.isRunFrom_cons_nil {Q A : Type*} (M : RealTimeNFA Q A)
    (p : Q) (a : A) (w : List A) : M.IsRunFrom p (a :: w) [] ↔ False := Iff.rfl

theorem RealTimeNFA.isRunFrom_cons_cons {Q A : Type*} (M : RealTimeNFA Q A)
    (p q : Q) (a : A) (w : List A) (qs : List Q) :
    M.IsRunFrom p (a :: w) (q :: qs) ↔ M.step p a q = true ∧ M.IsRunFrom q w qs := Iff.rfl

theorem RealTimeNFA.isRunFrom_length {Q A : Type*} {M : RealTimeNFA Q A}
    {p : Q} {w : List A} {qs : List Q} (h : M.IsRunFrom p w qs) : qs.length = w.length := by
  induction w generalizing p qs with
  | nil => cases qs with | nil => rfl | cons _ _ => exact h.elim
  | cons a w ih =>
    cases qs with
    | nil => exact h.elim
    | cons q qs => simp [ih h.2]

theorem RealTimeNFA.isRunFrom_append {Q A : Type*} {M : RealTimeNFA Q A}
    {p : Q} {w₁ w₂ : List A} {qs₁ qs₂ : List Q} (hlen : qs₁.length = w₁.length) :
    M.IsRunFrom p (w₁ ++ w₂) (qs₁ ++ qs₂) ↔
      M.IsRunFrom p w₁ qs₁ ∧ M.IsRunFrom (pathEnd p qs₁) w₂ qs₂ := by
  induction w₁ generalizing p qs₁ with
  | nil =>
    cases qs₁ with
    | nil => simp [IsRunFrom]
    | cons _ _ => simp at hlen
  | cons a w₁ ih =>
    cases qs₁ with
    | nil => simp at hlen
    | cons q qs₁ =>
      simp only [List.cons_append, IsRunFrom, pathEnd_cons,
        ih (Nat.succ.inj hlen), and_assoc]

/-- Accepting run of a `RealTimeNFA` on `w`. -/
@[expose] def RealTimeNFA.IsAcceptingRun {Q A : Type*} (M : RealTimeNFA Q A)
    (q₀ : Q) (w : List A) (qs : List Q) : Prop :=
  M.init q₀ = true ∧ M.IsRunFrom q₀ w qs ∧ M.accept (pathEnd q₀ qs) = true

/-- Language recognized by a `RealTimeNFA` (`main.tex:147`). -/
@[expose] def RealTimeNFA.lang {Q A : Type*} (M : RealTimeNFA Q A) : Set (List A) :=
  {w | ∃ q₀ qs, M.IsAcceptingRun q₀ w qs}

theorem RealTimeNFA.mem_lang_iff {Q A : Type*} (M : RealTimeNFA Q A) (w : List A) :
    w ∈ M.lang ↔ ∃ q₀ qs, M.IsAcceptingRun q₀ w qs := Iff.rfl

/-- A `RealTimeNFA` is complete if every state has an outgoing transition on every letter
(`main.tex:149`). -/
@[expose] def RealTimeNFA.IsComplete {Q A : Type*} (M : RealTimeNFA Q A) : Prop :=
  ∀ q a, ∃ q', M.step q a q' = true

/-- A `RealTimeNFA` is trim if every state is visited by some accepting run (`main.tex:150`). -/
@[expose] def RealTimeNFA.IsTrim {Q A : Type*} (M : RealTimeNFA Q A) : Prop :=
  ∀ q, (∃ q₀ w qs, M.init q₀ = true ∧ M.IsRunFrom q₀ w qs ∧ pathEnd q₀ qs = q) ∧
       (∃ w qs, M.IsRunFrom q w qs ∧ M.accept (pathEnd q qs) = true)

/-- A `RealTimeNFA` is unambiguous if every word has at most one accepting run (`main.tex:173`). -/
@[expose] def RealTimeNFA.IsUnambiguous {Q A : Type*} (M : RealTimeNFA Q A) : Prop :=
  ∀ w q₁ qs₁ q₂ qs₂, M.IsAcceptingRun q₁ w qs₁ → M.IsAcceptingRun q₂ w qs₂ →
    q₁ = q₂ ∧ qs₁ = qs₂

/-- A total deterministic finite automaton (complete DFA). -/
@[ext] structure TotalDFA (Q A : Type*) where
  /-- Unique initial state. -/
  start : Q
  /-- Total transition function. -/
  step : Q → A → Q
  /-- Final state predicate. -/
  accept : Q → Bool

/-- Bridge from `TotalDFA` to CSLib's `Cslib.Automata.DA.FinAcc`. -/
def TotalDFA.toCslibDA {Q A : Type*} (D : TotalDFA Q A) : Cslib.Automata.DA.FinAcc Q A where
  tr := D.step
  start := D.start
  accept := {q | D.accept q = true}

/-- Evaluate a `TotalDFA` from state `q` on word `w`. -/
@[expose] def TotalDFA.evalFrom {Q A : Type*} (D : TotalDFA Q A) (q : Q) : List A → Q
  | [] => q
  | a :: w => D.evalFrom (D.step q a) w

@[simp] theorem TotalDFA.evalFrom_nil {Q A : Type*} (D : TotalDFA Q A) (q : Q) :
    D.evalFrom q [] = q := rfl

@[simp] theorem TotalDFA.evalFrom_cons {Q A : Type*} (D : TotalDFA Q A) (q : Q) (a : A)
    (w : List A) : D.evalFrom q (a :: w) = D.evalFrom (D.step q a) w := rfl

theorem TotalDFA.evalFrom_append {Q A : Type*} (D : TotalDFA Q A) (q : Q) (w₁ w₂ : List A) :
    D.evalFrom q (w₁ ++ w₂) = D.evalFrom (D.evalFrom q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons a w₁ ih => exact ih (D.step q a)

/-- Language recognized by a `TotalDFA`. -/
@[expose] def TotalDFA.lang {Q A : Type*} (D : TotalDFA Q A) : Set (List A) :=
  {w | D.accept (D.evalFrom D.start w) = true}

theorem TotalDFA.mem_lang_iff {Q A : Type*} (D : TotalDFA Q A) (w : List A) :
    w ∈ D.lang ↔ D.accept (D.evalFrom D.start w) = true := Iff.rfl

/-- Complement of a `TotalDFA`. -/
def TotalDFA.complement {Q A : Type*} (D : TotalDFA Q A) : TotalDFA Q A where
  start := D.start
  step := D.step
  accept q := !D.accept q

theorem TotalDFA.complement_lang {Q A : Type*} (D : TotalDFA Q A) :
    D.complement.lang = D.langᶜ := by
  ext w
  have heval : ∀ q, D.complement.evalFrom q w = D.evalFrom q w := by
    induction w with
    | nil => intro _; rfl
    | cons a w ih => intro q; exact ih (D.step q a)
  simp only [lang, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [heval]
  simp [complement]

/-- Boolean product of two `TotalDFA`s. -/
def TotalDFA.prod {Q₁ Q₂ A : Type*} (D₁ : TotalDFA Q₁ A) (D₂ : TotalDFA Q₂ A)
    (comb : Bool → Bool → Bool) : TotalDFA (Q₁ × Q₂) A where
  start := (D₁.start, D₂.start)
  step p a := (D₁.step p.1 a, D₂.step p.2 a)
  accept p := comb (D₁.accept p.1) (D₂.accept p.2)

theorem TotalDFA.prod_evalFrom {Q₁ Q₂ A : Type*} (D₁ : TotalDFA Q₁ A) (D₂ : TotalDFA Q₂ A)
    (comb : Bool → Bool → Bool) (p : Q₁ × Q₂) (w : List A) :
    (D₁.prod D₂ comb).evalFrom p w = (D₁.evalFrom p.1 w, D₂.evalFrom p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (D₁.step p.1 a, D₂.step p.2 a)

theorem TotalDFA.prod_and_lang {Q₁ Q₂ A : Type*} (D₁ : TotalDFA Q₁ A) (D₂ : TotalDFA Q₂ A) :
    (D₁.prod D₂ (· && ·)).lang = D₁.lang ∩ D₂.lang := by
  ext w
  simp only [lang, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [prod_evalFrom]
  simp [prod]

/-- Underlying graph edge relation of a `TotalDFA`. -/
def TotalDFA.edge [Fintype A] {Q : Type*} (D : TotalDFA Q A) [DecidableEq Q] (p q : Q) : Bool :=
  decide (∃ a : A, D.step p a = q)

/-- Computable emptiness test for a `TotalDFA`. -/
def TotalDFA.isEmptyDecide [Fintype Q] [DecidableEq Q] [Fintype A]
    (D : TotalDFA Q A) : Bool :=
  decide (∀ q ∈ reachableSet D.edge {D.start}, D.accept q = false)

theorem TotalDFA.graphWalk_iff_exists_word [Fintype A] {Q : Type*} [DecidableEq Q]
    (D : TotalDFA Q A) {p q : Q} {n : ℕ} :
    GraphWalk D.edge p q n ↔ ∃ w : List A, w.length = n ∧ D.evalFrom p w = q := by
  constructor
  · intro h
    induction h with
    | nil r => exact ⟨[], rfl, rfl⟩
    | cons he _ ih =>
      simp only [edge, decide_eq_true_eq] at he
      obtain ⟨a, ha⟩ := he
      obtain ⟨w, hlen, hev⟩ := ih
      exact ⟨a :: w, by simp [hlen], by simp [ha, hev]⟩
  · rintro ⟨w, hlen, hev⟩
    induction w generalizing p n with
    | nil => cases hlen; cases hev; exact .nil p
    | cons a w ih =>
      cases hlen
      exact .cons (by simp [edge]) (ih rfl hev)

theorem TotalDFA.isEmptyDecide_eq_true_iff [Fintype Q] [DecidableEq Q] [Fintype A]
    (D : TotalDFA Q A) :
    D.isEmptyDecide = true ↔ D.lang = ∅ := by
  simp only [isEmptyDecide, decide_eq_true_eq, Set.eq_empty_iff_forall_notMem, lang,
    Set.mem_ofPred_eq]
  constructor
  · intro h w hw
    have hmem : D.evalFrom D.start w ∈ reachableSet D.edge {D.start} := by
      rw [mem_reachableSet_iff]
      exact ⟨D.start, Finset.mem_singleton_self _, w.length,
        (D.graphWalk_iff_exists_word).mpr ⟨w, rfl, rfl⟩⟩
    have := h _ hmem
    rw [hw] at this
    exact Bool.noConfusion this
  · intro h q hq
    rw [mem_reachableSet_iff] at hq
    obtain ⟨p, hp, n, hw⟩ := hq
    rw [Finset.mem_singleton] at hp
    subst hp
    obtain ⟨w, _, rfl⟩ := (D.graphWalk_iff_exists_word).mp hw
    cases hacc : D.accept (D.evalFrom D.start w)
    · rfl
    · exact absurd hacc (h w)

/-- Powerset determinization of a `RealTimeNFA` into a `TotalDFA` on `Finset Q`. -/
def RealTimeNFA.toDFA [Fintype Q] (M : RealTimeNFA Q A) :
    TotalDFA (Finset Q) A where
  start := Finset.univ.filter fun q ↦ M.init q = true
  step S a := Finset.univ.filter fun q' ↦ ∃ q ∈ S, M.step q a q' = true
  accept S := decide (∃ q ∈ S, M.accept q = true)

theorem RealTimeNFA.mem_toDFA_evalFrom_iff [Fintype Q] (M : RealTimeNFA Q A)
    (S : Finset Q) (w : List A) (q : Q) :
    q ∈ M.toDFA.evalFrom S w ↔ ∃ p ∈ S, ∃ qs, M.IsRunFrom p w qs ∧ pathEnd p qs = q := by
  induction w generalizing S with
  | nil =>
    simp only [TotalDFA.evalFrom_nil]
    constructor
    · intro hq; exact ⟨q, hq, [], trivial, rfl⟩
    · rintro ⟨p, hp, qs, hrun, hend⟩
      cases qs with
      | nil => cases hend; exact hp
      | cons _ _ => exact hrun.elim
  | cons a w ih =>
    rw [TotalDFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨r, hr, qs, hrun, hend⟩
      simp only [toDFA, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨p, hp, hstep⟩ := hr
      exact ⟨p, hp, r :: qs, ⟨hstep, hrun⟩, hend⟩
    · rintro ⟨p, hp, qs, hrun, hend⟩
      cases qs with
      | nil => exact hrun.elim
      | cons r qs =>
        refine ⟨r, ?_, qs, hrun.2, hend⟩
        simp only [toDFA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p, hp, hrun.1⟩

/-- Exact language preservation of the powerset construction. -/
theorem RealTimeNFA.toDFA_lang [Fintype Q] (M : RealTimeNFA Q A) :
    M.toDFA.lang = M.lang := by
  ext w
  simp only [TotalDFA.lang, Set.mem_ofPred_eq]
  change decide (∃ q ∈ M.toDFA.evalFrom M.toDFA.start w, M.accept q = true) = true ↔ _
  rw [decide_eq_true_eq]
  simp only [mem_toDFA_evalFrom_iff, lang, IsAcceptingRun, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨p, hp, qs, hrun, rfl⟩, hacc⟩
    simp only [toDFA, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p, qs, hp, hrun, hacc⟩
  · rintro ⟨p, qs, hinit, hrun, hacc⟩
    exact ⟨pathEnd p qs, ⟨p, by simp [toDFA, hinit], qs, hrun, rfl⟩, hacc⟩

/-- Computable language inclusion test `L(M₁) ⊆ L(M₂)` for real-time NFAs. -/
def RealTimeNFA.subsetDecide [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] (M₁ : RealTimeNFA Q₁ A) (M₂ : RealTimeNFA Q₂ A) : Bool :=
  (M₁.toDFA.prod M₂.toDFA.complement (· && ·)).isEmptyDecide

theorem RealTimeNFA.subsetDecide_eq_true_iff [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [Fintype A]
    (M₁ : RealTimeNFA Q₁ A) (M₂ : RealTimeNFA Q₂ A) :
    M₁.subsetDecide M₂ = true ↔ M₁.lang ⊆ M₂.lang := by
  rw [subsetDecide, TotalDFA.isEmptyDecide_eq_true_iff, TotalDFA.prod_and_lang,
    TotalDFA.complement_lang, M₁.toDFA_lang, M₂.toDFA_lang, ← Set.sdiff_eq, Set.sdiff_eq_empty]

/-- Computable NFA equivalence test `L(M₁) = L(M₂)` (`main.tex:150, 311`). -/
def RealTimeNFA.equivDecide [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] (M₁ : RealTimeNFA Q₁ A) (M₂ : RealTimeNFA Q₂ A) : Bool :=
  M₁.subsetDecide M₂ && M₂.subsetDecide M₁

theorem RealTimeNFA.equivDecide_eq_true_iff [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [Fintype A]
    (M₁ : RealTimeNFA Q₁ A) (M₂ : RealTimeNFA Q₂ A) :
    M₁.equivDecide M₂ = true ↔ M₁.lang = M₂.lang := by
  rw [equivDecide, Bool.and_eq_true, M₁.subsetDecide_eq_true_iff, M₂.subsetDecide_eq_true_iff,
    Set.Subset.antisymm_iff]

/-- Deterministic finite automaton with partial transitions (`main.tex:150`). -/
@[ext] structure SeqAutomaton (Q A : Type*) where
  /-- Unique initial state. -/
  start : Q
  /-- Partial transition function `Q × A ⇀ Q`. -/
  step : Q → A → Option Q
  /-- Final state predicate. -/
  accept : Q → Bool

/-- Run a `SeqAutomaton` from `q` on word `w`. -/
@[expose] def SeqAutomaton.runFrom {Q A : Type*} (M : SeqAutomaton Q A) :
    Q → List A → Option Q
  | q, [] => some q
  | q, a :: w => match M.step q a with
    | none => none
    | some q' => M.runFrom q' w

@[simp] theorem SeqAutomaton.runFrom_nil {Q A : Type*} (M : SeqAutomaton Q A) (q : Q) :
    M.runFrom q [] = some q := rfl

theorem SeqAutomaton.runFrom_cons {Q A : Type*} (M : SeqAutomaton Q A) (q : Q) (a : A)
    (w : List A) :
    M.runFrom q (a :: w) =
      match M.step q a with | none => none | some q' => M.runFrom q' w := rfl

theorem SeqAutomaton.runFrom_append {Q A : Type*} (M : SeqAutomaton Q A) (q : Q)
    (w₁ w₂ : List A) :
    M.runFrom q (w₁ ++ w₂) = (M.runFrom q w₁).bind (fun r ↦ M.runFrom r w₂) := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons a w₁ ih =>
    simp only [List.cons_append, runFrom]
    cases M.step q a with
    | none => rfl
    | some q' => exact ih q'

/-- Language recognized by a `SeqAutomaton`. -/
@[expose] def SeqAutomaton.lang {Q A : Type*} (M : SeqAutomaton Q A) : Set (List A) :=
  {w | ∃ q, M.runFrom M.start w = some q ∧ M.accept q = true}

theorem SeqAutomaton.mem_lang_iff {Q A : Type*} (M : SeqAutomaton Q A) (w : List A) :
    w ∈ M.lang ↔ ∃ q, M.runFrom M.start w = some q ∧ M.accept q = true := Iff.rfl

/-- A `SeqAutomaton` is trim if every state is both reachable from `start` and co-reachable
to an accepting state (`main.tex:150`). -/
@[expose] def SeqAutomaton.IsTrim {Q A : Type*} (M : SeqAutomaton Q A) : Prop :=
  ∀ q, (∃ w, M.runFrom M.start w = some q) ∧
       (∃ w q', M.runFrom q w = some q' ∧ M.accept q' = true)

/-- Underlying graph edge relation of a `SeqAutomaton`. -/
def SeqAutomaton.edge [Fintype A] {Q : Type*} [DecidableEq Q] (M : SeqAutomaton Q A)
    (p q : Q) : Bool :=
  decide (∃ a : A, M.step p a = some q)

theorem SeqAutomaton.graphWalk_iff_exists_word [Fintype A] {Q : Type*} [DecidableEq Q]
    (M : SeqAutomaton Q A) {p q : Q} {n : ℕ} :
    GraphWalk M.edge p q n ↔ ∃ w : List A, w.length = n ∧ M.runFrom p w = some q := by
  constructor
  · intro h
    induction h with
    | nil r => exact ⟨[], rfl, rfl⟩
    | cons he _ ih =>
      simp only [edge, decide_eq_true_eq] at he
      obtain ⟨a, ha⟩ := he
      obtain ⟨w, hlen, hrun⟩ := ih
      exact ⟨a :: w, by simp [hlen], by simp [runFrom, ha, hrun]⟩
  · rintro ⟨w, hlen, hrun⟩
    induction w generalizing p n with
    | nil =>
      cases hlen
      simp only [runFrom_nil, Option.some.injEq] at hrun
      subst hrun; exact .nil p
    | cons a w ih =>
      cases hlen
      simp only [runFrom] at hrun
      cases hs : M.step p a with
      | none => simp [hs] at hrun
      | some r =>
        rw [hs] at hrun
        exact .cons (by simp only [edge, decide_eq_true_eq]; exact ⟨a, hs⟩) (ih rfl hrun)

/-- Computable set of trim (reachable and co-reachable) states of a `SeqAutomaton`. -/
def SeqAutomaton.trimStates [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) : Finset Q :=
  reachableSet M.edge {M.start} ∩
    reachableSet (fun p q ↦ M.edge q p) (Finset.univ.filter fun q ↦ M.accept q = true)

theorem SeqAutomaton.mem_trimStates_iff [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) (q : Q) :
    q ∈ M.trimStates ↔
      (∃ w, M.runFrom M.start w = some q) ∧
      (∃ w q', M.runFrom q w = some q' ∧ M.accept q' = true) := by
  simp only [trimStates, Finset.mem_inter, mem_reachableSet_iff, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, rfl, n, hw1⟩, ⟨f, hf, m, hw2⟩⟩
    obtain ⟨w₁, _, h1⟩ := M.graphWalk_iff_exists_word.mp hw1
    obtain ⟨w₂, _, h2⟩ := M.graphWalk_iff_exists_word.mp hw2.reverse
    exact ⟨⟨w₁, h1⟩, ⟨w₂, f, h2, hf⟩⟩
  · rintro ⟨⟨w₁, h1⟩, ⟨w₂, f, h2, hf⟩⟩
    refine ⟨⟨M.start, rfl, w₁.length, M.graphWalk_iff_exists_word.mpr ⟨w₁, rfl, h1⟩⟩,
      ⟨f, hf, w₂.length, (M.graphWalk_iff_exists_word.mpr ⟨w₂, rfl, h2⟩).reverse⟩⟩

/-- Convert a `SeqAutomaton` to a `TotalDFA` by adjoining a dead sink state `none`. -/
def SeqAutomaton.toTotalDFA {Q A : Type*} (M : SeqAutomaton Q A) : TotalDFA (Option Q) A where
  start := some M.start
  step oq a := oq.bind fun q ↦ M.step q a
  accept oq := match oq with | none => false | some q => M.accept q

theorem SeqAutomaton.toTotalDFA_evalFrom {Q A : Type*} (M : SeqAutomaton Q A)
    (oq : Option Q) (w : List A) :
    M.toTotalDFA.evalFrom oq w = oq.bind (fun q ↦ M.runFrom q w) := by
  induction w generalizing oq with
  | nil => cases oq <;> rfl
  | cons a w ih =>
    cases oq with
    | none =>
      rw [TotalDFA.evalFrom_cons]
      exact ih none
    | some q =>
      rw [TotalDFA.evalFrom_cons]
      change M.toTotalDFA.evalFrom (M.step q a) w = _
      simp only [Option.bind_some, runFrom]
      cases hs : M.step q a with
      | none => exact ih none
      | some q' => exact ih (some q')

theorem SeqAutomaton.toTotalDFA_lang {Q A : Type*} (M : SeqAutomaton Q A) :
    M.toTotalDFA.lang = M.lang := by
  ext w
  simp only [TotalDFA.lang, Set.mem_ofPred_eq, lang]
  rw [toTotalDFA_evalFrom]
  change (match M.runFrom M.start w with | none => false | some q => M.accept q) = true ↔ _
  cases M.runFrom M.start w with
  | none => simp
  | some q => simp

end Automata


end Papers.arxiv_2605_06269
