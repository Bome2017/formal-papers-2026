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

public import Papers.arxiv_2605_06269.Automata
public import Cslib.Computability.Automata.Transducers.Transducer
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Finite State Transducers, Multi-Sequential Transducers, and Eilenberg's Theorem

This module formalizes Definition 2 (`main.tex:153-185`) for real-time, unambiguous, functional,
sequential, multi-sequential, and finite-valued transducers, bridged to CSLib's
`Cslib.Automata.Transducer`. It also proves Eilenberg's theorem (`functionalToUnambig`,
`main.tex:173`) converting any functional real-time transducer over a linearly ordered finite state
type into an equivalent unambiguous transducer.

## Main definitions

* `Papers.arxiv_2605_06269.RealTimeTransducer`: real-time finite state transducers with
  transition output `out` and final-state output `finalOut`.
* `Papers.arxiv_2605_06269.SeqTransducer`, `Papers.arxiv_2605_06269.MultiSeqTransducer`,
  `Papers.arxiv_2605_06269.UnambigUnion`, `Papers.arxiv_2605_06269.FunctionalUnion`:
  sequential, multi-sequential, and finite-valued transducers.
* `Papers.arxiv_2605_06269.RealTimeTransducer.functionalToUnambig`: computable Eilenberg
  unambiguization of a functional real-time transducer.

## Main results

* `Papers.arxiv_2605_06269.RealTimeTransducer.complete_rel`,
  `Papers.arxiv_2605_06269.RealTimeTransducer.complete_isUnambiguous`: totalization preserves
  recognized relations and unambiguity.
* `Papers.arxiv_2605_06269.RealTimeTransducer.functionalToUnambig_isUnambiguous`,
  `Papers.arxiv_2605_06269.RealTimeTransducer.functionalToUnambig_rel`: Eilenberg's theorem
  (`main.tex:173`).
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Finite state transducers (Definition 2, `main.tex:153-185`) -/

section Transducers

universe v
variable {Q Q₁ Q₂ A B : Type*}

/-- A real-time finite state transducer (`main.tex:153-158`). -/
@[ext] structure RealTimeTransducer (Q A B : Type*) where
  /-- Initial states `I ⊆ Q`. -/
  init : Q → Bool
  /-- Transition relation `Δ ⊆ Q × A × Q`. -/
  step : Q → A → Q → Bool
  /-- Final states `F ⊆ Q`. -/
  accept : Q → Bool
  /-- Transition output labelling `λ : Δ → B^*`. -/
  out : Q → A → Q → List B
  /-- Final-state output labelling `o : Q → B^*`. -/
  finalOut : Q → List B

/-- Underlying automaton of a `RealTimeTransducer` (`main.tex:155`). -/
@[expose] def RealTimeTransducer.underlying {Q A B : Type*} (T : RealTimeTransducer Q A B) :
    RealTimeNFA Q A where
  init := T.init
  step := T.step
  accept := T.accept

@[simp] theorem RealTimeTransducer.underlying_init {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (q : Q) : T.underlying.init q = T.init q := rfl

@[simp] theorem RealTimeTransducer.underlying_step {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (p : Q) (a : A) (q : Q) : T.underlying.step p a q = T.step p a q := rfl

@[simp] theorem RealTimeTransducer.underlying_accept {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (q : Q) : T.underlying.accept q = T.accept q := rfl

/-- Output word accumulated along transitions of a run `qs` starting from `p` on input `w`. -/
@[expose] def RealTimeTransducer.runOut {Q A B : Type*} (T : RealTimeTransducer Q A B) :
    Q → List A → List Q → List B
  | _, [], [] => []
  | p, a :: w, q :: qs => T.out p a q ++ T.runOut q w qs
  | _, _, _ => []

@[simp] theorem RealTimeTransducer.runOut_nil_nil {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (p : Q) : T.runOut p [] [] = [] := rfl

@[simp] theorem RealTimeTransducer.runOut_cons_cons {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (p q : Q) (a : A) (w : List A) (qs : List Q) :
    T.runOut p (a :: w) (q :: qs) = T.out p a q ++ T.runOut q w qs := rfl

theorem RealTimeTransducer.runOut_append {Q A B : Type*} (T : RealTimeTransducer Q A B)
    {p : Q} {w₁ w₂ : List A} {qs₁ qs₂ : List Q} (hlen : qs₁.length = w₁.length) :
    T.runOut p (w₁ ++ w₂) (qs₁ ++ qs₂) =
      T.runOut p w₁ qs₁ ++ T.runOut (pathEnd p qs₁) w₂ qs₂ := by
  induction w₁ generalizing p qs₁ with
  | nil =>
    cases qs₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a w₁ ih =>
    cases qs₁ with
    | nil => simp at hlen
    | cons q qs₁ =>
      simp only [List.cons_append, runOut, pathEnd_cons, ih (Nat.succ.inj hlen), List.append_assoc]

/-- Complete output along an accepting run `q₀ →* pathEnd q₀ qs` (`main.tex:160`). -/
@[expose] def RealTimeTransducer.acceptingOutput {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (q₀ : Q) (w : List A) (qs : List Q) : List B :=
  T.runOut q₀ w qs ++ T.finalOut (pathEnd q₀ qs)

theorem RealTimeTransducer.acceptingOutput_eq_append {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (q₀ : Q) (w : List A) (qs : List Q) :
    T.acceptingOutput q₀ w qs = T.runOut q₀ w qs ++ T.finalOut (pathEnd q₀ qs) := rfl

/-- Rational relation `⟦T⟧ ⊆ A^* × B^*` recognized by `T` (`main.tex:161-164`). -/
@[expose] def RealTimeTransducer.rel {Q A B : Type*} (T : RealTimeTransducer Q A B) :
    WordRel A B :=
  {p | ∃ q₀ qs, T.underlying.IsAcceptingRun q₀ p.1 qs ∧ p.2 = T.acceptingOutput q₀ p.1 qs}

theorem RealTimeTransducer.mem_rel_iff {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (w : List A) (v : List B) :
    (w, v) ∈ T.rel ↔ ∃ q₀ qs, T.underlying.IsAcceptingRun q₀ w qs ∧
      v = T.acceptingOutput q₀ w qs := Iff.rfl

/-- Bridge to upstream `Cslib.Automata.Transducer`. -/
instance {Q : Type*} {A B : Type v} :
    Cslib.Automata.Transducer (RealTimeTransducer Q A B) A B where
  Translates T w v := (w, v) ∈ T.rel

/-- Domain of a `RealTimeTransducer` equals the language of its underlying NFA. -/
theorem RealTimeTransducer.dom_eq_underlying_lang {Q A B : Type*}
    (T : RealTimeTransducer Q A B) :
    relDom T.rel = T.underlying.lang := by
  ext w
  simp only [mem_relDom_iff, Set.Nonempty, mem_relImage_iff, mem_rel_iff, RealTimeNFA.mem_lang_iff]
  constructor
  · rintro ⟨_, q₀, qs, hrun, _⟩; exact ⟨q₀, qs, hrun⟩
  · rintro ⟨q₀, qs, hrun⟩; exact ⟨T.acceptingOutput q₀ w qs, q₀, qs, hrun, rfl⟩

/-- `T` is complete if its underlying NFA is complete (`main.tex:166`). -/
@[expose] def RealTimeTransducer.IsComplete {Q A B : Type*} (T : RealTimeTransducer Q A B) : Prop :=
  T.underlying.IsComplete

/-- `T` is trim if its underlying NFA is trim (`main.tex:166`). -/
@[expose] def RealTimeTransducer.IsTrim {Q A B : Type*} (T : RealTimeTransducer Q A B) : Prop :=
  T.underlying.IsTrim

/-- `T` is unambiguous if its underlying NFA is unambiguous (`main.tex:173`). -/
@[expose] def RealTimeTransducer.IsUnambiguous {Q A B : Type*}
    (T : RealTimeTransducer Q A B) : Prop :=
  T.underlying.IsUnambiguous

/-- Every unambiguous transducer is functional (`main.tex:173`). -/
theorem RealTimeTransducer.IsUnambiguous.isFunctional {Q A B : Type*}
    {T : RealTimeTransducer Q A B} (hu : T.IsUnambiguous) : IsFunctional T.rel := by
  intro w v₁ v₂ h1 h2
  obtain ⟨q₁, qs₁, hr₁, hv₁⟩ := h1
  obtain ⟨q₂, qs₂, hr₂, hv₂⟩ := h2
  obtain ⟨rfl, rfl⟩ := hu w q₁ qs₁ q₂ qs₂ hr₁ hr₂
  exact hv₁.trans hv₂.symm

/-- Totalize a real-time transducer by adjoining a non-accepting sink state `none`. -/
def RealTimeTransducer.complete {Q A B : Type*} (T : RealTimeTransducer Q A B) :
    RealTimeTransducer (Option Q) A B where
  init oq := match oq with | none => false | some q => T.init q
  step op a oq := match op, oq with
    | some p, some q => T.step p a q
    | _, none => true
    | none, some _ => false
  accept oq := match oq with | none => false | some q => T.accept q
  out op a oq := match op, oq with
    | some p, some q => T.out p a q
    | _, _ => []
  finalOut oq := match oq with | none => [] | some q => T.finalOut q

theorem RealTimeTransducer.complete_isComplete {Q A B : Type*} (T : RealTimeTransducer Q A B) :
    T.complete.IsComplete := fun _ _ ↦ ⟨none, by cases ‹Option Q› <;> rfl⟩

private theorem complete_run_some_of_end_some {Q A B : Type*} (T : RealTimeTransducer Q A B)
    {p : Q} {w : List A} {oqs : List (Option Q)}
    (hrun : T.complete.underlying.IsRunFrom (some p) w oqs)
    (hend : ∃ q, pathEnd (some p) oqs = some q) :
    ∃ qs : List Q, oqs = qs.map some ∧ T.underlying.IsRunFrom p w qs := by
  induction w generalizing p oqs with
  | nil =>
    cases oqs with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons _ _ => exact hrun.elim
  | cons a w ih =>
    cases oqs with
    | nil => exact hrun.elim
    | cons oq oqs =>
      cases oq with
      | none =>
        exfalso
        have hstay : ∀ (w' : List A) (rs : List (Option Q)),
            T.complete.underlying.IsRunFrom none w' rs → pathEnd none rs = none := by
          intro w'
          induction w' with
          | nil => intro rs hr; cases rs with | nil => rfl | cons _ _ => exact hr.elim
          | cons b w' ih' =>
            intro rs hr
            cases rs with
            | nil => exact hr.elim
            | cons r rs =>
              cases r with
              | none => exact ih' rs hr.2
              | some _ =>
                simp [RealTimeTransducer.complete, RealTimeTransducer.underlying,
                  RealTimeNFA.isRunFrom_cons_cons] at hr
        obtain ⟨q, hq⟩ := hend
        rw [pathEnd_cons, hstay w oqs hrun.2] at hq
        cases hq
      | some q =>
        obtain ⟨qs, rfl, hrun'⟩ := ih hrun.2 hend
        exact ⟨q :: qs, rfl, hrun.1, hrun'⟩

private theorem complete_runOut_map_some {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (p : Q) (w : List A) (qs : List Q) :
    T.complete.runOut (some p) w (qs.map some) = T.runOut p w qs := by
  induction w generalizing p qs with
  | nil => cases qs <;> rfl
  | cons a w ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      simp only [List.map_cons, RealTimeTransducer.runOut]
      rw [ih q qs]
      rfl

private theorem complete_pathEnd_map_some {Q : Type*} (p : Q) (qs : List Q) :
    pathEnd (some p) (qs.map some) = some (pathEnd p qs) := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => exact ih q

private theorem complete_isRunFrom_map_some {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (p : Q) (w : List A) (qs : List Q) :
    T.complete.underlying.IsRunFrom (some p) w (qs.map some) ↔ T.underlying.IsRunFrom p w qs := by
  induction w generalizing p qs with
  | nil => cases qs <;> simp
  | cons a w ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      simp only [List.map_cons, RealTimeNFA.isRunFrom_cons_cons]
      rw [ih q qs]
      rfl

theorem RealTimeTransducer.complete_rel {Q A B : Type*} (T : RealTimeTransducer Q A B) :
    T.complete.rel = T.rel := by
  ext ⟨w, v⟩
  simp only [rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨oq₀, oqs, ⟨hinit, hrun, hacc⟩, hv⟩
    cases oq₀ with
    | none => simp [complete, underlying] at hinit
    | some q₀ =>
      have hend : ∃ q, pathEnd (some q₀) oqs = some q := by
        cases h : pathEnd (some q₀) oqs with
        | none => rw [h] at hacc; simp [complete, underlying] at hacc
        | some q => exact ⟨q, rfl⟩
      obtain ⟨qs, rfl, hrun'⟩ := complete_run_some_of_end_some T hrun hend
      refine ⟨q₀, qs, ⟨hinit, hrun', ?_⟩, ?_⟩
      · rw [complete_pathEnd_map_some] at hacc; exact hacc
      · rw [hv, acceptingOutput, acceptingOutput, complete_runOut_map_some,
          complete_pathEnd_map_some]
        rfl
  · rintro ⟨q₀, qs, ⟨hinit, hrun, hacc⟩, hv⟩
    refine ⟨some q₀, qs.map some, ⟨hinit, (complete_isRunFrom_map_some T q₀ w qs).mpr hrun, ?_⟩, ?_⟩
    · rw [complete_pathEnd_map_some]; exact hacc
    · rw [hv, acceptingOutput, acceptingOutput, complete_runOut_map_some,
        complete_pathEnd_map_some]
      rfl

theorem RealTimeTransducer.complete_isUnambiguous {Q A B : Type*}
    {T : RealTimeTransducer Q A B} (hu : T.IsUnambiguous) : T.complete.IsUnambiguous := by
  intro w oq₁ oqs₁ oq₂ oqs₂ h1 h2
  rcases h1 with ⟨hi1, hr1, ha1⟩
  rcases h2 with ⟨hi2, hr2, ha2⟩
  cases oq₁ with
  | none => simp [complete, underlying] at hi1
  | some q₁ =>
    cases oq₂ with
    | none => simp [complete, underlying] at hi2
    | some q₂ =>
      have he1 : ∃ q, pathEnd (some q₁) oqs₁ = some q := by
        cases h : pathEnd (some q₁) oqs₁ with
        | none => rw [h] at ha1; simp [complete, underlying] at ha1
        | some q => exact ⟨q, rfl⟩
      have he2 : ∃ q, pathEnd (some q₂) oqs₂ = some q := by
        cases h : pathEnd (some q₂) oqs₂ with
        | none => rw [h] at ha2; simp [complete, underlying] at ha2
        | some q => exact ⟨q, rfl⟩
      obtain ⟨qs₁, rfl, hr1'⟩ := complete_run_some_of_end_some T hr1 he1
      obtain ⟨qs₂, rfl, hr2'⟩ := complete_run_some_of_end_some T hr2 he2
      rw [complete_pathEnd_map_some] at ha1 ha2
      obtain ⟨rfl, rfl⟩ := hu w q₁ qs₁ q₂ qs₂ ⟨hi1, hr1', ha1⟩ ⟨hi2, hr2', ha2⟩
      exact ⟨rfl, rfl⟩

/-- Restrict a transducer's initial states to a single state `q₀`. -/
def RealTimeTransducer.withSingleInit {Q A B : Type*} [DecidableEq Q]
    (T : RealTimeTransducer Q A B) (q₀ : Q) : RealTimeTransducer Q A B where
  init q := decide (q = q₀)
  step := T.step
  accept := T.accept
  out := T.out
  finalOut := T.finalOut

/-- **Eilenberg's theorem** (`main.tex:173`): computable conversion of any real-time transducer
over a linearly ordered finite state type `Q` into an unambiguous transducer accepting the
lexicographically minimal accepting run on every word in `dom(T)`. When `T` is functional,
the recognized relation is identical. -/
def RealTimeTransducer.functionalToUnambig [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (T : RealTimeTransducer Q A B) : RealTimeTransducer (Q × Finset Q) A B where
  init s := T.init s.1 && decide (s.2 = Finset.univ.filter fun p ↦ T.init p = true ∧ p < s.1)
  step s a s' :=
    T.step s.1 a s'.1 &&
    decide (s'.2 =
      (Finset.univ.filter fun r ↦ ∃ b ∈ s.2, T.step b a r = true) ∪
      (Finset.univ.filter fun r ↦ T.step s.1 a r = true ∧ r < s'.1))
  accept s := T.accept s.1 && decide (∀ b ∈ s.2, T.accept b = false)
  out s a s' := T.out s.1 a s'.1
  finalOut s := T.finalOut s.1

/-- Lexicographic strict order on state runs `(q₀, qs)` of the same length. -/
private def RunLexLt [LinearOrder Q] : (Q × List Q) → (Q × List Q) → Prop
  | (p₀, ps), (q₀, qs) => p₀ < q₀ ∨ (p₀ = q₀ ∧ List.Lex (· < ·) ps qs)

private theorem runLexLt_irrefl [LinearOrder Q] (r : Q × List Q) : ¬ RunLexLt r r := by
  rcases r with ⟨q₀, qs⟩
  rintro (hlt | ⟨_, hlex⟩)
  · exact lt_irrefl q₀ hlt
  · induction qs with
    | nil => cases hlex
    | cons q qs ih =>
      cases hlex with
      | rel h => exact lt_irrefl q h
      | cons h => exact ih h

private theorem runLexLt_total [LinearOrder Q] {p₀ q₀ : Q} {ps qs : List Q}
    (hlen : ps.length = qs.length) (hne : p₀ ≠ q₀ ∨ ps ≠ qs) :
    RunLexLt (p₀, ps) (q₀, qs) ∨ RunLexLt (q₀, qs) (p₀, ps) := by
  rcases lt_trichotomy p₀ q₀ with hlt | rfl | hgt
  · exact Or.inl (Or.inl hlt)
  · have hps : ps ≠ qs := hne.resolve_left (not_not.mpr rfl)
    suffices ∀ {l₁ l₂ : List Q}, l₁.length = l₂.length → l₁ ≠ l₂ →
        List.Lex (· < ·) l₁ l₂ ∨ List.Lex (· < ·) l₂ l₁ by
      rcases this hlen hps with h1 | h2
      · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      · exact Or.inr (Or.inr ⟨rfl, h2⟩)
    intro l₁ l₂
    induction l₁ generalizing l₂ with
    | nil =>
      intro hl hne'
      cases l₂ with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp at hl
    | cons a l₁ ih =>
      intro hl hne'
      cases l₂ with
      | nil => simp at hl
      | cons b l₂ =>
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact Or.inl (.rel hab)
        · have hne'' : l₁ ≠ l₂ := fun h ↦ hne' (congrArg (a :: ·) h)
          rcases ih (Nat.succ.inj hl) hne'' with h1 | h2
          · exact Or.inl (.cons h1)
          · exact Or.inr (.cons h2)
        · exact Or.inr (.rel hba)
  · exact Or.inr (Or.inl hgt)

private theorem runLexLt_trans [LinearOrder Q] {r₁ r₂ r₃ : Q × List Q}
    (h12 : RunLexLt r₁ r₂) (h23 : RunLexLt r₂ r₃) : RunLexLt r₁ r₃ := by
  rcases r₁ with ⟨p₁, l₁⟩; rcases r₂ with ⟨p₂, l₂⟩; rcases r₃ with ⟨p₃, l₃⟩
  rcases h12 with h1 | ⟨rfl, h1⟩
  · rcases h23 with h2 | ⟨rfl, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
  · rcases h23 with h2 | ⟨rfl, h2⟩
    · exact Or.inl h2
    · refine Or.inr ⟨rfl, ?_⟩
      induction h1 generalizing l₃ with
      | nil => cases h2 <;> exact .nil
      | rel h =>
        cases h2 with
        | rel h' => exact .rel (lt_trans h h')
        | cons _ => exact .rel h
      | cons _ ih =>
        cases h2 with
        | rel h' => exact .rel h'
        | cons h2' => exact .cons (ih _ h2')

private theorem eilenberg_blocked_mem [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (T : RealTimeTransducer Q A B) {w : List A} :
    ∀ {q₀ : Q} {S : Finset Q} {qs : List Q} {ss : List (Q × Finset Q)},
      T.functionalToUnambig.underlying.IsRunFrom (q₀, S) w ss →
      ss.map Prod.fst = qs →
      ∀ (p₀ : Q) (ps : List Q), T.underlying.IsRunFrom p₀ w ps →
        (p₀ ∈ S ∨ (p₀ = q₀ ∧ List.Lex (· < ·) ps qs)) →
        pathEnd p₀ ps ∈ (pathEnd (q₀, S) ss).2 := by
  induction w with
  | nil =>
    intro q₀ S qs ss hrun hmap p₀ ps hprun hcond
    cases ss with
    | cons _ _ => exact hrun.elim
    | nil =>
      cases qs with
      | cons _ _ => simp at hmap
      | nil =>
        cases ps with
        | cons _ _ => exact hprun.elim
        | nil =>
          rcases hcond with hpS | ⟨_, hlex⟩
          · exact hpS
          · cases hlex
  | cons a w ih =>
    intro q₀ S qs ss hrun hmap p₀ ps hprun hcond
    cases ss with
    | nil => exact hrun.elim
    | cons s' ss' =>
      cases qs with
      | nil => simp at hmap
      | cons q' qs' =>
        cases ps with
        | nil => exact hprun.elim
        | cons p' ps' =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases hmap with ⟨hs'1, hmap'⟩
          rcases hrun with ⟨hstep, hrun'⟩
          simp only [RealTimeTransducer.functionalToUnambig, RealTimeTransducer.underlying,
            Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hp'_cond : p' ∈ s'.2 ∨ (p' = s'.1 ∧ List.Lex (· < ·) ps' qs') := by
            rcases hcond with hpS | ⟨rfl, hlex⟩
            · left
              rw [hstep.2]
              exact Finset.mem_union_left _ (by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨p₀, hpS, hprun.1⟩)
            · cases hlex with
              | rel hlt =>
                left
                rw [hstep.2]
                exact Finset.mem_union_right _ (by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hprun.1, hs'1 ▸ hlt⟩)
              | cons hlex' =>
                exact Or.inr ⟨hs'1.symm, hlex'⟩
          exact ih hrun' hmap' p' ps' hprun.2 hp'_cond

private theorem eilenberg_blocked_sound [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (T : RealTimeTransducer Q A B) {w : List A} :
    ∀ {q₀ : Q} {S : Finset Q} {ss : List (Q × Finset Q)},
      T.functionalToUnambig.underlying.IsRunFrom (q₀, S) w ss →
      ∀ b ∈ (pathEnd (q₀, S) ss).2,
        ∃ p₀ ps, T.underlying.IsRunFrom p₀ w ps ∧ pathEnd p₀ ps = b ∧
          (p₀ ∈ S ∨ (p₀ = q₀ ∧ List.Lex (· < ·) ps (ss.map Prod.fst))) := by
  induction w with
  | nil =>
    intro q₀ S ss hrun b hb
    cases ss with
    | cons _ _ => exact hrun.elim
    | nil => exact ⟨b, [], trivial, rfl, Or.inl hb⟩
  | cons a w ih =>
    intro q₀ S ss hrun b hb
    cases ss with
    | nil => exact hrun.elim
    | cons s' ss' =>
      rcases hrun with ⟨hstep, hrun'⟩
      simp only [RealTimeTransducer.functionalToUnambig, RealTimeTransducer.underlying,
        Bool.and_eq_true, decide_eq_true_eq] at hstep
      obtain ⟨p', ps', hprun', hpend', hp'cond⟩ := ih hrun' b hb
      rcases hp'cond with hp'S | ⟨rfl, hlex⟩
      · rw [hstep.2, Finset.mem_union] at hp'S
        rcases hp'S with h1 | h2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
          obtain ⟨p₀, hp₀S, hpstep⟩ := h1
          exact ⟨p₀, p' :: ps', ⟨hpstep, hprun'⟩, hpend', Or.inl hp₀S⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
          exact ⟨q₀, p' :: ps', ⟨h2.1, hprun'⟩, hpend', Or.inr ⟨rfl, .rel h2.2⟩⟩
      · exact ⟨q₀, s'.1 :: ps', ⟨hstep.1, hprun'⟩, hpend', Or.inr ⟨rfl, .cons hlex⟩⟩

private theorem eilenberg_lift_run [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (T : RealTimeTransducer Q A B) {w : List A} :
    ∀ {q₀ : Q} (S : Finset Q) {qs : List Q},
      T.underlying.IsRunFrom q₀ w qs →
      ∃ ss : List (Q × Finset Q),
        T.functionalToUnambig.underlying.IsRunFrom (q₀, S) w ss ∧
        ss.map Prod.fst = qs ∧
        T.functionalToUnambig.runOut (q₀, S) w ss = T.runOut q₀ w qs := by
  induction w with
  | nil =>
    intro q₀ S qs hrun
    cases qs with
    | cons _ _ => exact hrun.elim
    | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons a w ih =>
    intro q₀ S qs hrun
    cases qs with
    | nil => exact hrun.elim
    | cons q' qs' =>
      let S' : Finset Q :=
        (Finset.univ.filter fun r ↦ ∃ b ∈ S, T.step b a r = true) ∪
        (Finset.univ.filter fun r ↦ T.step q₀ a r = true ∧ r < q')
      obtain ⟨ss', hrun', hmap', hout'⟩ := ih S' hrun.2
      refine ⟨(q', S') :: ss', ⟨?_, hrun'⟩, by simp [hmap'], ?_⟩
      · simp only [RealTimeTransducer.functionalToUnambig, RealTimeTransducer.underlying,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hrun.1, rfl⟩
      · simp only [RealTimeTransducer.runOut]
        rw [hout']
        rfl

private theorem eilenberg_proj_run [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (T : RealTimeTransducer Q A B) {w : List A} :
    ∀ {s₀ : Q × Finset Q} {ss : List (Q × Finset Q)},
      T.functionalToUnambig.underlying.IsRunFrom s₀ w ss →
      T.underlying.IsRunFrom s₀.1 w (ss.map Prod.fst) ∧
      (pathEnd s₀ ss).1 = pathEnd s₀.1 (ss.map Prod.fst) ∧
      T.functionalToUnambig.runOut s₀ w ss = T.runOut s₀.1 w (ss.map Prod.fst) := by
  induction w with
  | nil =>
    intro s₀ ss hrun
    cases ss with
    | cons _ _ => exact hrun.elim
    | nil => exact ⟨trivial, rfl, rfl⟩
  | cons a w ih =>
    intro s₀ ss hrun
    cases ss with
    | nil => exact hrun.elim
    | cons s' ss' =>
      rcases hrun with ⟨hstep, hrun'⟩
      simp only [RealTimeTransducer.functionalToUnambig, RealTimeTransducer.underlying,
        Bool.and_eq_true] at hstep
      obtain ⟨h1, h2, h3⟩ := ih hrun'
      refine ⟨⟨hstep.1, h1⟩, h2, ?_⟩
      simp only [List.map_cons, RealTimeTransducer.runOut]
      rw [h3]
      rfl

private theorem eilenberg_blocked_det [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (T : RealTimeTransducer Q A B) {w : List A} :
    ∀ {s₀ : Q × Finset Q} {ss₁ ss₂ : List (Q × Finset Q)},
      T.functionalToUnambig.underlying.IsRunFrom s₀ w ss₁ →
      T.functionalToUnambig.underlying.IsRunFrom s₀ w ss₂ →
      ss₁.map Prod.fst = ss₂.map Prod.fst → ss₁ = ss₂ := by
  induction w with
  | nil =>
    intro s₀ ss₁ ss₂ h1 h2 _
    cases ss₁ <;> cases ss₂ <;> first | rfl | exact h1.elim | exact h2.elim
  | cons a w ih =>
    intro s₀ ss₁ ss₂ h1 h2 hmap
    cases ss₁ with
    | nil => exact h1.elim
    | cons x₁ t₁ =>
      cases ss₂ with
      | nil => exact h2.elim
      | cons x₂ t₂ =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases h1 with ⟨hs1, ht1⟩
        rcases h2 with ⟨hs2, ht2⟩
        simp only [RealTimeTransducer.functionalToUnambig, RealTimeTransducer.underlying,
          Bool.and_eq_true, decide_eq_true_eq] at hs1 hs2
        have hx : x₁ = x₂ := Prod.ext hmap.1 (by rw [hs1.2, hs2.2, hmap.1])
        subst hx
        exact congrArg (x₁ :: ·) (ih ht1 ht2 hmap.2)

/-- `T.functionalToUnambig` is always unambiguous (`main.tex:173`). -/
theorem RealTimeTransducer.functionalToUnambig_isUnambiguous
    [Fintype Q] [DecidableEq Q] [LinearOrder Q] (T : RealTimeTransducer Q A B) :
    T.functionalToUnambig.IsUnambiguous := by
  intro w s₁ ss₁ s₂ ss₂ h1 h2
  rcases h1 with ⟨hi1, hr1, ha1⟩
  rcases h2 with ⟨hi2, hr2, ha2⟩
  simp only [functionalToUnambig, underlying, Bool.and_eq_true,
    decide_eq_true_eq] at hi1 hi2 ha1 ha2
  obtain ⟨hpr1, hpe1, _⟩ := eilenberg_proj_run T hr1
  obtain ⟨hpr2, hpe2, _⟩ := eilenberg_proj_run T hr2
  have hqs_eq : s₁.1 = s₂.1 ∧ ss₁.map Prod.fst = ss₂.map Prod.fst := by
    by_contra hne
    have hne' : s₁.1 ≠ s₂.1 ∨ ss₁.map Prod.fst ≠ ss₂.map Prod.fst := by
      by_cases h1 : s₁.1 = s₂.1
      · exact Or.inr fun h2 ↦ hne ⟨h1, h2⟩
      · exact Or.inl h1
    have hlen : (ss₁.map Prod.fst).length = (ss₂.map Prod.fst).length := by
      rw [List.length_map, List.length_map, RealTimeNFA.isRunFrom_length hr1,
        RealTimeNFA.isRunFrom_length hr2]
    rcases runLexLt_total hlen hne' with hlt | hlt
    · have hcond : s₁.1 ∈ s₂.2 ∨ (s₁.1 = s₂.1 ∧ List.Lex (· < ·) (ss₁.map Prod.fst)
          (ss₂.map Prod.fst)) := by
        rcases hlt with hlt0 | hlt1
        · exact Or.inl (by rw [hi2.2]; simp [hi1.1, hlt0])
        · exact Or.inr hlt1
      have hmem := eilenberg_blocked_mem T hr2 rfl s₁.1 (ss₁.map Prod.fst) hpr1 hcond
      have hfalse := ha2.2 _ hmem
      rw [← hpe1] at hfalse
      rw [ha1.1] at hfalse
      exact Bool.noConfusion hfalse
    · have hcond : s₂.1 ∈ s₁.2 ∨ (s₂.1 = s₁.1 ∧ List.Lex (· < ·) (ss₂.map Prod.fst)
          (ss₁.map Prod.fst)) := by
        rcases hlt with hlt0 | hlt1
        · exact Or.inl (by rw [hi1.2]; simp [hi2.1, hlt0])
        · exact Or.inr hlt1
      have hmem := eilenberg_blocked_mem T hr1 rfl s₂.1 (ss₂.map Prod.fst) hpr2 hcond
      have hfalse := ha1.2 _ hmem
      rw [← hpe2] at hfalse
      rw [ha2.1] at hfalse
      exact Bool.noConfusion hfalse
  have hs_eq : s₁ = s₂ := Prod.ext hqs_eq.1 (by rw [hi1.2, hi2.2, hqs_eq.1])
  subst hs_eq
  exact ⟨rfl, eilenberg_blocked_det T hr1 hr2 hqs_eq.2⟩

/-- `T.functionalToUnambig` preserves the domain of `T` and produces a subset of `T.rel`. -/
theorem RealTimeTransducer.functionalToUnambig_rel_subset
    [Fintype Q] [DecidableEq Q] [LinearOrder Q] (T : RealTimeTransducer Q A B) :
    T.functionalToUnambig.rel ⊆ T.rel := by
  rintro ⟨w, v⟩ ⟨s₀, ss, ⟨hi, hr, ha⟩, hv⟩
  simp only [functionalToUnambig, underlying, Bool.and_eq_true] at hi ha
  obtain ⟨hpr, hpe, hout⟩ := eilenberg_proj_run T hr
  refine ⟨s₀.1, ss.map Prod.fst, ⟨hi.1, hpr, hpe ▸ ha.1⟩, ?_⟩
  rw [hv, acceptingOutput, acceptingOutput, hout]
  simp only [functionalToUnambig, hpe]

/-- `T.functionalToUnambig` has the exact same domain as `T`. -/
theorem RealTimeTransducer.functionalToUnambig_dom
    [Fintype Q] [DecidableEq Q] [LinearOrder Q] (T : RealTimeTransducer Q A B) :
    relDom T.functionalToUnambig.rel = relDom T.rel := by
  classical
  ext w
  simp only [mem_relDom_iff, Set.Nonempty, mem_relImage_iff]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, T.functionalToUnambig_rel_subset hv⟩
  · rintro ⟨v, q₀, qs, hacc, _⟩
    -- Among all accepting runs of length `w.length`, pick a `RunLexLt`-minimal one.
    have hex_min : ∃ r : Q × List Q,
        T.underlying.IsAcceptingRun r.1 w r.2 ∧
        ∀ r', T.underlying.IsAcceptingRun r'.1 w r'.2 → ¬ RunLexLt r' r := by
      let AccF : Finset (Q × (Fin w.length → Q)) :=
        Finset.univ.filter fun p ↦ T.underlying.IsAcceptingRun p.1 w (List.ofFn p.2)
      have hne : AccF.Nonempty := by
        refine ⟨(q₀, fun i ↦ qs[i.1]'(by
            rw [RealTimeNFA.isRunFrom_length hacc.2.1]; exact i.2)), ?_⟩
        simp only [AccF, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : List.ofFn (fun i : Fin w.length ↦ qs[i.1]'(by
            rw [RealTimeNFA.isRunFrom_length hacc.2.1]; exact i.2)) = qs := by
          apply List.ext_getElem
          · simp [RealTimeNFA.isRunFrom_length hacc.2.1]
          · intro i hi1 hi2; simp
        rwa [heq]
      have hfin_min : ∀ (F : Finset (Q × (Fin w.length → Q))), F.Nonempty →
          ∃ x ∈ F, ∀ y ∈ F, ¬ RunLexLt (y.1, List.ofFn y.2) (x.1, List.ofFn x.2) := by
        intro F
        induction hcard : F.card using Nat.strong_induction_on generalizing F with
        | _ n ih =>
          intro hFne
          obtain ⟨x, hx⟩ := hFne
          let F' := F.erase x
          by_cases hF' : F'.Nonempty
          · obtain ⟨y, hyF', hymin⟩ := ih F'.card (by
              rw [← hcard]; exact Finset.card_erase_lt_of_mem hx) F' rfl hF'
            have hyF : y ∈ F := Finset.mem_of_mem_erase hyF'
            by_cases hxy : RunLexLt (x.1, List.ofFn x.2) (y.1, List.ofFn y.2)
            · refine ⟨x, hx, fun z hz hzx ↦ ?_⟩
              by_cases hze : z = x
              · subst hze; exact runLexLt_irrefl _ hzx
              · exact hymin z (Finset.mem_erase.mpr ⟨hze, hz⟩) (runLexLt_trans hzx hxy)
            · refine ⟨y, hyF, fun z hz hzy ↦ ?_⟩
              by_cases hze : z = x
              · subst hze; exact hxy hzy
              · exact hymin z (Finset.mem_erase.mpr ⟨hze, hz⟩) hzy
          · rw [Finset.not_nonempty_iff_eq_empty] at hF'
            refine ⟨x, hx, fun z hz ↦ ?_⟩
            have hzx : z = x := by
              by_contra hne'
              have : z ∈ F' := Finset.mem_erase.mpr ⟨hne', hz⟩
              rw [hF'] at this; exact Finset.notMem_empty z this
            subst hzx
            exact runLexLt_irrefl _
      obtain ⟨x, hxF, hxmin⟩ := hfin_min AccF hne
      simp only [AccF, Finset.mem_filter, Finset.mem_univ, true_and] at hxF
      refine ⟨(x.1, List.ofFn x.2), hxF, fun r' hr' hlt ↦ ?_⟩
      let y : Q × (Fin w.length → Q) :=
        (r'.1, fun i ↦ r'.2[i.1]'(by rw [RealTimeNFA.isRunFrom_length hr'.2.1]; exact i.2))
      have hy_eq : List.ofFn y.2 = r'.2 := by
        apply List.ext_getElem
        · simp [RealTimeNFA.isRunFrom_length hr'.2.1]
        · intro i hi1 hi2; simp [y]
      have hyF : y ∈ AccF := by
        simp only [AccF, Finset.mem_filter, Finset.mem_univ, true_and, hy_eq]
        exact hr'
      exact hxmin y hyF (by simpa [y, hy_eq] using hlt)
    obtain ⟨⟨r₀, rs⟩, ⟨hrinit, hrrun, hracc⟩, hrmin⟩ := hex_min
    let S₀ : Finset Q := Finset.univ.filter fun p ↦ T.init p = true ∧ p < r₀
    obtain ⟨ss, hss_run, hss_map, _⟩ := eilenberg_lift_run T S₀ hrrun
    refine ⟨T.functionalToUnambig.acceptingOutput (r₀, S₀) w ss,
      (r₀, S₀), ss, ⟨?_, hss_run, ?_⟩, rfl⟩
    · simp only [functionalToUnambig, underlying, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hrinit, rfl⟩
    · simp only [functionalToUnambig, underlying, Bool.and_eq_true, decide_eq_true_eq]
      obtain ⟨_, hpe, _⟩ := eilenberg_proj_run T hss_run
      refine ⟨by rw [hpe, hss_map]; exact hracc, fun b hb ↦ ?_⟩
      cases hba : T.accept b
      · rfl
      · exfalso
        obtain ⟨p₀, ps, hprun, hpend, hpcond⟩ := eilenberg_blocked_sound T hss_run b hb
        have hp_acc : T.underlying.IsAcceptingRun p₀ w ps := by
          rcases hpcond with hpS | ⟨rfl, _⟩
          · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
            exact ⟨hpS.1, hprun, hpend ▸ hba⟩
          · exact ⟨hrinit, hprun, hpend ▸ hba⟩
        have hlt : RunLexLt (p₀, ps) (r₀, rs) := by
          rcases hpcond with hpS | ⟨rfl, hlex⟩
          · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
            exact Or.inl hpS.2
          · refine Or.inr ⟨rfl, ?_⟩
            rwa [hss_map] at hlex
        exact hrmin (p₀, ps) hp_acc hlt

/-- **Eilenberg's theorem** (`main.tex:173`): if `T` is functional, then `T.functionalToUnambig`
is unambiguous and recognizes the exact same relation `T.rel`. -/
theorem RealTimeTransducer.functionalToUnambig_rel
    [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    {T : RealTimeTransducer Q A B} (hf : IsFunctional T.rel) :
    T.functionalToUnambig.rel = T.rel := by
  ext ⟨w, v⟩
  constructor
  · exact fun h ↦ T.functionalToUnambig_rel_subset h
  · intro hv
    have hdom : w ∈ relDom T.functionalToUnambig.rel := by
      rw [T.functionalToUnambig_dom]; exact ⟨v, hv⟩
    obtain ⟨v', hv'⟩ := hdom
    have heq : v' = v := hf w v' v (T.functionalToUnambig_rel_subset hv') hv
    rwa [← heq]

/-- Sequential finite state transducer (`main.tex:176-179`): deterministic partial transitions
emitting output words, plus final-state output words. -/
@[ext] structure SeqTransducer (Q A B : Type*) where
  /-- Unique initial state. -/
  start : Q
  /-- Partial transition function returning next state and output word. -/
  step : Q → A → Option (Q × List B)
  /-- Final state predicate. -/
  accept : Q → Bool
  /-- Final-state output word `o(q)`. -/
  finalOut : Q → List B

/-- Underlying deterministic automaton of a `SeqTransducer`. -/
@[expose] def SeqTransducer.underlying {Q A B : Type*} (T : SeqTransducer Q A B) :
    SeqAutomaton Q A where
  start := T.start
  step q a := (T.step q a).map Prod.fst
  accept := T.accept

@[simp] theorem SeqTransducer.underlying_start {Q A B : Type*} (T : SeqTransducer Q A B) :
    T.underlying.start = T.start := rfl

@[simp] theorem SeqTransducer.underlying_step {Q A B : Type*} (T : SeqTransducer Q A B)
    (q : Q) (a : A) : T.underlying.step q a = (T.step q a).map Prod.fst := rfl

@[simp] theorem SeqTransducer.underlying_accept {Q A B : Type*} (T : SeqTransducer Q A B)
    (q : Q) : T.underlying.accept q = T.accept q := rfl

/-- Run a `SeqTransducer` from state `q` on word `w`, returning `(endState, transitionOutput)`. -/
@[expose] def SeqTransducer.runFrom {Q A B : Type*} (T : SeqTransducer Q A B) :
    Q → List A → Option (Q × List B)
  | q, [] => some (q, [])
  | q, a :: w => match T.step q a with
    | none => none
    | some (q', v) => (T.runFrom q' w).map fun p ↦ (p.1, v ++ p.2)

@[simp] theorem SeqTransducer.runFrom_nil {Q A B : Type*} (T : SeqTransducer Q A B) (q : Q) :
    T.runFrom q [] = some (q, []) := rfl

theorem SeqTransducer.runFrom_cons {Q A B : Type*} (T : SeqTransducer Q A B) (q : Q) (a : A)
    (w : List A) :
    T.runFrom q (a :: w) =
      match T.step q a with
      | none => none
      | some (q', v) => (T.runFrom q' w).map fun p ↦ (p.1, v ++ p.2) := rfl

theorem SeqTransducer.runFrom_fst {Q A B : Type*} (T : SeqTransducer Q A B) (q : Q) (w : List A) :
    (T.runFrom q w).map Prod.fst = T.underlying.runFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [runFrom, SeqAutomaton.runFrom_cons]
    change (match T.step q a with
      | none => none
      | some (q', v) => (T.runFrom q' w).map fun p : Q × List B ↦ (p.1, v ++ p.2)).map Prod.fst =
      match (T.step q a).map Prod.fst with
      | none => none
      | some q' => T.underlying.runFrom q' w
    cases hs : T.step q a with
    | none => rfl
    | some p =>
      rcases p with ⟨q', v⟩
      simp only [Option.map_some, Option.map_map]
      rw [← ih q']
      cases T.runFrom q' w <;> rfl

theorem SeqTransducer.runFrom_append {Q A B : Type*} (T : SeqTransducer Q A B) (q : Q)
    (w₁ w₂ : List A) :
    T.runFrom q (w₁ ++ w₂) =
      (T.runFrom q w₁).bind fun p₁ ↦ (T.runFrom p₁.1 w₂).map fun p₂ ↦ (p₂.1, p₁.2 ++ p₂.2) := by
  induction w₁ generalizing q with
  | nil =>
    simp only [List.nil_append, runFrom_nil, Option.bind_some]
    cases T.runFrom q w₂ <;> simp
  | cons a w₁ ih =>
    simp only [List.cons_append, runFrom]
    cases hs : T.step q a with
    | none => rfl
    | some p =>
      rcases p with ⟨q', v⟩
      dsimp only
      rw [ih q']
      cases T.runFrom q' w₁ with
      | none => rfl
      | some p₁ =>
        simp only [Option.map_some, Option.bind_some, Option.map_map]
        cases T.runFrom p₁.1 w₂ <;> simp [List.append_assoc]

/-- Partial function evaluated by a `SeqTransducer`. -/
@[expose] def SeqTransducer.eval {Q A B : Type*} (T : SeqTransducer Q A B) (w : List A) :
    Option (List B) :=
  match T.runFrom T.start w with
  | none => none
  | some (q, v) => if T.accept q then some (v ++ T.finalOut q) else none

@[simp] theorem SeqTransducer.eval_nil {Q A B : Type*} (T : SeqTransducer Q A B) :
    T.eval [] = if T.accept T.start then some (T.finalOut T.start) else none := by
  simp [eval]

theorem SeqTransducer.eval_of_runFrom_none {Q A B : Type*} (T : SeqTransducer Q A B)
    {w : List A} (h : T.runFrom T.start w = none) : T.eval w = none := by
  rw [eval, h]

theorem SeqTransducer.eval_of_runFrom_some {Q A B : Type*} (T : SeqTransducer Q A B)
    {w : List A} {q : Q} {v : List B} (h : T.runFrom T.start w = some (q, v)) :
    T.eval w = if T.accept q then some (v ++ T.finalOut q) else none := by
  rw [eval, h]

theorem SeqTransducer.eval_eq_some_iff {Q A B : Type*} (T : SeqTransducer Q A B)
    {w : List A} {v : List B} :
    T.eval w = some v ↔
      ∃ q out, T.runFrom T.start w = some (q, out) ∧ T.accept q = true ∧
        v = out ++ T.finalOut q := by
  rw [eval]
  cases hrun : T.runFrom T.start w with
  | none => simp
  | some p =>
    rcases p with ⟨q₀, out₀⟩
    dsimp only
    cases hacc : T.accept q₀ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨q, out, h, hacc', _⟩
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact Bool.false_ne_true (hacc.symm.trans hacc')
    | true =>
      simp only [↓reduceIte]
      constructor
      · intro hv
        exact ⟨q₀, out₀, rfl, hacc, (Option.some.inj hv).symm⟩
      · rintro ⟨q, out, h, _, hv⟩
        rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
        exact congrArg some hv.symm

/-- Rational relation recognized by a `SeqTransducer`. -/
@[expose] def SeqTransducer.rel {Q A B : Type*} (T : SeqTransducer Q A B) : WordRel A B :=
  partialFunRel T.eval

theorem SeqTransducer.mem_rel_iff {Q A B : Type*} (T : SeqTransducer Q A B)
    (w : List A) (v : List B) : (w, v) ∈ T.rel ↔ T.eval w = some v := Iff.rfl

/-- Bridge to upstream `Cslib.Automata.Transducer`. -/
instance {Q : Type*} {A B : Type v} :
    Cslib.Automata.Transducer (SeqTransducer Q A B) A B where
  Translates T w v := (w, v) ∈ T.rel

theorem SeqTransducer.isFunctional {Q A B : Type*} (T : SeqTransducer Q A B) :
    IsFunctional T.rel :=
  isFunctional_partialFunRel T.eval

theorem SeqTransducer.dom_eq_underlying_lang {Q A B : Type*} (T : SeqTransducer Q A B) :
    relDom T.rel = T.underlying.lang := by
  ext w
  simp only [mem_relDom_iff, Set.Nonempty, mem_relImage_iff, mem_rel_iff, SeqAutomaton.mem_lang_iff]
  change (∃ v, (match T.runFrom T.start w with
    | none => none
    | some (q, v') => if T.accept q = true then some (v' ++ T.finalOut q) else none) = some v) ↔
    ∃ q, T.underlying.runFrom T.start w = some q ∧ T.accept q = true
  rw [← T.runFrom_fst]
  cases T.runFrom T.start w with
  | none => simp
  | some p =>
    rcases p with ⟨q, v⟩
    cases hacc : T.accept q <;> simp

/-- A `SeqTransducer` is trim if its underlying deterministic automaton is trim. -/
@[expose] def SeqTransducer.IsTrim {Q A B : Type*} (T : SeqTransducer Q A B) : Prop :=
  T.underlying.IsTrim

/-- Embed a `SeqTransducer` into `RealTimeTransducer`. -/
def SeqTransducer.toRealTime {Q A B : Type*} [DecidableEq Q] (T : SeqTransducer Q A B) :
    RealTimeTransducer Q A B where
  init q := decide (q = T.start)
  step p a q := match T.step p a with | none => false | some (q', _) => decide (q = q')
  accept := T.accept
  out p a _ := match T.step p a with | none => [] | some (_, v) => v
  finalOut := T.finalOut

/-- A multi-sequential transducer: finite union of sequential transducers (`main.tex:184`). -/
@[ext] structure MultiSeqTransducer (Q A B : Type*) where
  /-- Component sequential transducers. -/
  components : List (SeqTransducer Q A B)

/-- Relation recognized by a multi-sequential transducer: union of its sequential components. -/
@[expose] def MultiSeqTransducer.rel {Q A B : Type*} (M : MultiSeqTransducer Q A B) :
    WordRel A B :=
  {p | ∃ T ∈ M.components, p ∈ T.rel}

theorem MultiSeqTransducer.mem_rel_iff {Q A B : Type*} (M : MultiSeqTransducer Q A B)
    (w : List A) (v : List B) : (w, v) ∈ M.rel ↔ ∃ T ∈ M.components, (w, v) ∈ T.rel := Iff.rfl

/-- Bridge to upstream `Cslib.Automata.Transducer`. -/
instance {Q : Type*} {A B : Type v} :
    Cslib.Automata.Transducer (MultiSeqTransducer Q A B) A B where
  Translates M w v := (w, v) ∈ M.rel

theorem MultiSeqTransducer.isFiniteValued {Q A B : Type*} (M : MultiSeqTransducer Q A B) :
    IsFiniteValued M.rel := by
  classical
  refine ⟨M.components.length, fun w ↦ ?_⟩
  let S : Finset (List B) := M.components.toFinset.biUnion fun T ↦
    match T.eval w with | none => ∅ | some v => {v}
  refine ⟨S, ?_, ?_⟩
  · calc S.card
        ≤ ∑ T ∈ M.components.toFinset,
            (match T.eval w with | none => (∅ : Finset (List B)) | some v => {v}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ M.components.toFinset, 1 := by
          apply Finset.sum_le_sum
          intro T _
          cases T.eval w <;> simp
      _ = M.components.toFinset.card := by simp
      _ ≤ M.components.length := List.toFinset_card_le _
  · intro v ⟨T, hTm, hTv⟩
    simp only [S, Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨T, hTm, by rw [SeqTransducer.mem_rel_iff] at hTv; rw [hTv]; simp⟩

/-- A finite-valued transducer represented as a finite union of unambiguous real-time transducers
(matching the standing assumption at `main.tex:310`). -/
@[ext] structure UnambigUnion (Q A B : Type*) where
  /-- Component unambiguous real-time transducers. -/
  components : List (RealTimeTransducer Q A B)
  /-- Proof that every component is unambiguous. -/
  unambig : ∀ T ∈ components, T.IsUnambiguous

/-- Relation recognized by a union of unambiguous transducers. -/
@[expose] def UnambigUnion.rel {Q A B : Type*} (U : UnambigUnion Q A B) : WordRel A B :=
  {p | ∃ T ∈ U.components, p ∈ T.rel}

theorem UnambigUnion.mem_rel_iff {Q A B : Type*} (U : UnambigUnion Q A B)
    (w : List A) (v : List B) : (w, v) ∈ U.rel ↔ ∃ T ∈ U.components, (w, v) ∈ T.rel := Iff.rfl

/-- Bridge to upstream `Cslib.Automata.Transducer`. -/
instance {Q : Type*} {A B : Type v} :
    Cslib.Automata.Transducer (UnambigUnion Q A B) A B where
  Translates U w v := (w, v) ∈ U.rel

theorem UnambigUnion.isFiniteValued {Q A B : Type*} (U : UnambigUnion Q A B) :
    IsFiniteValued U.rel := by
  classical
  refine ⟨U.components.length, fun w ↦ ?_⟩
  let f : RealTimeTransducer Q A B → Finset (List B) := fun T ↦
    if h : ∃ v, (w, v) ∈ T.rel then {Classical.choose h} else ∅
  let S : Finset (List B) := U.components.toFinset.biUnion f
  refine ⟨S, ?_, ?_⟩
  · calc S.card
        ≤ ∑ T ∈ U.components.toFinset, (f T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ U.components.toFinset, 1 := by
          apply Finset.sum_le_sum
          intro T _
          by_cases h : ∃ v, (w, v) ∈ T.rel <;> simp [f, h]
      _ = U.components.toFinset.card := by simp
      _ ≤ U.components.length := List.toFinset_card_le _
  · intro v ⟨T, hTm, hTv⟩
    simp only [S, Finset.mem_biUnion, List.mem_toFinset]
    refine ⟨T, hTm, ?_⟩
    have hex : ∃ v', (w, v') ∈ T.rel := ⟨v, hTv⟩
    simp only [f, hex, ↓reduceDIte, Finset.mem_singleton]
    exact (U.unambig T hTm).isFunctional w v _ hTv (Classical.choose_spec hex)

/-- Disjoint-union underlying NFA of an `UnambigUnion`, whose language equals `relDom U.rel`. -/
def UnambigUnion.underlying {Q A B : Type*} (U : UnambigUnion Q A B) :
    RealTimeNFA (Fin U.components.length × Q) A where
  init p := (U.components[p.1]).init p.2
  step p a q := decide (p.1 = q.1) && (U.components[p.1]).step p.2 a q.2
  accept p := (U.components[p.1]).accept p.2

theorem UnambigUnion.dom_eq_underlying_lang {Q A B : Type*} (U : UnambigUnion Q A B) :
    relDom U.rel = U.underlying.lang := by
  ext w
  simp only [mem_relDom_iff, Set.Nonempty, mem_relImage_iff, mem_rel_iff, RealTimeNFA.mem_lang_iff]
  constructor
  · rintro ⟨v, T, hTm, q₀, qs, ⟨hi, hr, ha⟩, _⟩
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hTm
    have hlift : ∀ (w' : List A) (p : Q) (ps : List Q),
        (U.components[i]).underlying.IsRunFrom p w' ps →
        U.underlying.IsRunFrom ((⟨i, hi_lt⟩ : Fin U.components.length), p) w'
          (ps.map fun q ↦ ((⟨i, hi_lt⟩ : Fin U.components.length), q)) := by
      intro w'
      induction w' with
      | nil => intro p ps h; cases ps with | nil => trivial | cons _ _ => exact h.elim
      | cons a w' ih =>
        intro p ps h
        cases ps with
        | nil => exact h.elim
        | cons q ps =>
          refine ⟨?_, ih q ps h.2⟩
          simp only [underlying, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨trivial, h.1⟩
    let idx : Fin U.components.length := ⟨i, hi_lt⟩
    refine ⟨(idx, q₀), qs.map (fun q ↦ (idx, q)), ⟨hi, hlift w q₀ qs hr, ?_⟩⟩
    have hend : ∀ (p : Q) (ps : List Q),
        pathEnd (idx, p) (ps.map fun q ↦ (idx, q)) = (idx, pathEnd p ps) := by
      intro p ps
      induction ps generalizing p with
      | nil => rfl
      | cons q ps ih => exact ih q
    rw [hend q₀ qs]; exact ha
  · rintro ⟨⟨i, q₀⟩, qs, ⟨hi, hr, ha⟩⟩
    have hproj : ∀ {w' : List A} {q : Q} {ps : List (Fin U.components.length × Q)},
        U.underlying.IsRunFrom (i, q) w' ps →
        (U.components[i]).underlying.IsRunFrom q w' (ps.map Prod.snd) ∧
        pathEnd (i, q) ps = (i, pathEnd q (ps.map Prod.snd)) := by
      intro w'
      induction w' with
      | nil =>
        intro q ps h
        cases ps with | nil => exact ⟨trivial, rfl⟩ | cons _ _ => exact h.elim
      | cons a w' ih =>
        intro q ps h
        cases ps with
        | nil => exact h.elim
        | cons p ps =>
          rcases h with ⟨hs, hrest⟩
          simp only [underlying, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases p with ⟨j, q'⟩
          have hij : i = j := hs.1
          subst hij
          obtain ⟨h1, h2⟩ := ih hrest
          exact ⟨⟨hs.2, h1⟩, h2⟩
    obtain ⟨hpr, hpe⟩ := hproj hr
    rw [hpe] at ha
    exact ⟨(U.components[i]).acceptingOutput q₀ w (qs.map Prod.snd),
      U.components[i], List.getElem_mem i.2, q₀, qs.map Prod.snd, ⟨hi, hpr, ha⟩, rfl⟩

/-- Cartesian product of two real-time transducers (`main.tex:166`). -/
@[expose] def RealTimeTransducer.prod {Q₁ Q₂ A B : Type*}
    (T₁ : RealTimeTransducer Q₁ A B) (T₂ : RealTimeTransducer Q₂ A B) :
    RealTimeTransducer (Q₁ × Q₂) A (List B × List B) where
  init p := T₁.init p.1 && T₂.init p.2
  step p a q := T₁.step p.1 a q.1 && T₂.step p.2 a q.2
  accept p := T₁.accept p.1 && T₂.accept p.2
  out p a q := [(T₁.out p.1 a q.1, T₂.out p.2 a q.2)]
  finalOut p := [(T₁.finalOut p.1, T₂.finalOut p.2)]

@[simp] theorem RealTimeTransducer.prod_init {Q₁ Q₂ A B : Type*}
    (T₁ : RealTimeTransducer Q₁ A B) (T₂ : RealTimeTransducer Q₂ A B) (p : Q₁ × Q₂) :
    (T₁.prod T₂).init p = (T₁.init p.1 && T₂.init p.2) := rfl

@[simp] theorem RealTimeTransducer.prod_step {Q₁ Q₂ A B : Type*}
    (T₁ : RealTimeTransducer Q₁ A B) (T₂ : RealTimeTransducer Q₂ A B) (p : Q₁ × Q₂) (a : A)
    (q : Q₁ × Q₂) :
    (T₁.prod T₂).step p a q = (T₁.step p.1 a q.1 && T₂.step p.2 a q.2) := rfl

@[simp] theorem RealTimeTransducer.prod_accept {Q₁ Q₂ A B : Type*}
    (T₁ : RealTimeTransducer Q₁ A B) (T₂ : RealTimeTransducer Q₂ A B) (p : Q₁ × Q₂) :
    (T₁.prod T₂).accept p = (T₁.accept p.1 && T₂.accept p.2) := rfl

/-- Finite-valued transducer given as a finite union of functional real-time transducers
(`main.tex:752`), convertible via Eilenberg's theorem to an `UnambigUnion`. -/
@[ext] structure FunctionalUnion (Q A B : Type*) where
  /-- Component functional real-time transducers. -/
  components : List (RealTimeTransducer Q A B)
  /-- Proof that every component is functional. -/
  functional : ∀ T ∈ components, IsFunctional T.rel

/-- Relation recognized by a union of functional transducers. -/
@[expose] def FunctionalUnion.rel {Q A B : Type*} (U : FunctionalUnion Q A B) : WordRel A B :=
  {p | ∃ T ∈ U.components, p ∈ T.rel}

/-- Convert a `FunctionalUnion` to an equivalent `UnambigUnion` via Eilenberg's theorem. -/
def FunctionalUnion.toUnambigUnion [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (U : FunctionalUnion Q A B) : UnambigUnion (Q × Finset Q) A B where
  components := U.components.map RealTimeTransducer.functionalToUnambig
  unambig := by
    intro T hT
    rw [List.mem_map] at hT
    obtain ⟨T₀, _, rfl⟩ := hT
    exact T₀.functionalToUnambig_isUnambiguous

theorem FunctionalUnion.toUnambigUnion_rel [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    (U : FunctionalUnion Q A B) : U.toUnambigUnion.rel = U.rel := by
  ext ⟨w, v⟩
  simp only [UnambigUnion.rel, toUnambigUnion, rel, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨T, hTm, rfl⟩, hTv⟩
    rw [T.functionalToUnambig_rel (U.functional T hTm)] at hTv
    exact ⟨T, hTm, hTv⟩
  · rintro ⟨T, hTm, hTv⟩
    refine ⟨T.functionalToUnambig, ⟨T, hTm, rfl⟩, ?_⟩
    rwa [T.functionalToUnambig_rel (U.functional T hTm)]

end Transducers

end Papers.arxiv_2605_06269
