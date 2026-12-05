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

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Computability.Language
public import Papers.arxiv_2606_29405.Order
import Mathlib.Data.Fintype.Card

/-!
# Partial DFAs, Wheeler Automata, and Subsequential / Wheeler Transducers

This module defines the automata and transducer carriers for
*Finite-State Transducers in the Wheeler Setting* (`arXiv:2606.29405`, Sections 2.1, 3, and 3.1):

## Main definitions

- `prefSet`: prefix closure `Pref(L)` of a set of words `L ⊆ α*`.
- `PartialDFA`, `PartialDFA.stateLT`, `PartialDFA.IsWheelerDFA`, `IsWheelerLanguage`:
  partial deterministic finite-state automata, the induced co-lexicographic state order `<_A`,
  Wheeler DFAs, and Wheeler languages (Section 2.1).
- `SubsequentialTransducer`, `IsSubsequential`, `SubsequentialTransducer.IsWheeler`,
  `IsWheelerFunction`: one-way subsequential transducers, subsequential functions, Wheeler
  transducers, and Wheeler functions (`def:WheelerTransducers`).
- `identityTransducer`: the identity transducer `Id_D` associated with a partial DFA `D` (`rem:1`).
- `IsWheelerContinuous`: Wheeler-continuity of partial word functions (Section 3.1).

## Main results

- `PartialDFA.IsWheelerDFA.isStrictTotalOrder`: `<_A` on a Wheeler DFA is a strict total order.
- `PartialDFA.IsWheelerDFA.reachSet_convex`, `PartialDFA.IsWheelerDFA.eventually_const_eval`:
  reaching sets `I_q` are convex and monotone readable sequences eventually stay in a single state.
- `isWheelerDFA_iff_identityTransducer_isWheeler`: `D` is a Wheeler DFA iff `Id_D` is a Wheeler
  transducer (`rem:1`).
-/

public section

namespace Papers.arxiv_2606_29405

universe u v w

/-! ### Prefix Closure -/

/-- Prefix closure `Pref(L)` of a set of words `L ⊆ α*`. -/
def prefSet {α : Type u} (L : Set (List α)) : Set (List α) :=
  {u | ∃ v, u ++ v ∈ L}

theorem mem_prefSet {α : Type u} {L : Set (List α)} {u : List α} :
    u ∈ prefSet L ↔ ∃ v, u ++ v ∈ L := Iff.rfl

theorem subset_prefSet {α : Type u} {L : Set (List α)} : L ⊆ prefSet L :=
  fun u hu ↦ ⟨[], by simpa using hu⟩

theorem prefSet_prefix_closed {α : Type u} {L : Set (List α)} {u v : List α}
    (h : u ++ v ∈ prefSet L) : u ∈ prefSet L := by
  obtain ⟨w, hw⟩ := h
  exact ⟨v ++ w, by simpa [List.append_assoc] using hw⟩

theorem nil_mem_prefSet_iff {α : Type u} {L : Set (List α)} :
    [] ∈ prefSet L ↔ L.Nonempty := by
  simp [prefSet, Set.Nonempty]

theorem prefSet_mono {α : Type u} {L₁ L₂ : Set (List α)} (h : L₁ ⊆ L₂) :
    prefSet L₁ ⊆ prefSet L₂ :=
  fun _ ⟨v, hv⟩ ↦ ⟨v, h hv⟩

/-! ### Partial DFAs and Wheeler Languages (Section 2.1) -/

/-- A deterministic finite-state automaton with a partial transition function `δ : Q × α ⇀ Q`
(Section 2.1 of `main.tex`). -/
@[ext]
structure PartialDFA (α : Type u) (Q : Type v) where
  /-- Initial state `s ∈ Q`. -/
  start : Q
  /-- Partial transition function `δ : Q × α ⇀ Q`. -/
  step : Q → α → Option Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q

namespace PartialDFA

variable {α : Type u} {Q : Type v}

/-- Extended partial transition function `δ(q, w)`. -/
def evalFrom (A : PartialDFA α Q) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: w => (A.step q a).bind (fun q' ↦ A.evalFrom q' w)

/-- State reached from the start state upon reading `w`, if defined. -/
def eval (A : PartialDFA α Q) (w : List α) : Option Q :=
  A.evalFrom A.start w

/-- Set `I_q = {w ∈ α* | δ(s, w) = q}` of strings reaching state `q`. -/
def reachSet (A : PartialDFA α Q) (q : Q) : Set (List α) :=
  {w | A.eval w = some q}

/-- Language `L(A)` accepted by a partial DFA `A`. -/
def accepts (A : PartialDFA α Q) : Language α :=
  {w | ∃ q ∈ A.accept, A.eval w = some q}

instance instAcceptor : Cslib.Automata.Acceptor (PartialDFA α Q) α where
  Accepts A w := w ∈ A.accepts

@[simp]
theorem evalFrom_nil (A : PartialDFA α Q) (q : Q) : A.evalFrom q [] = some q := by
  rw [evalFrom]

@[simp]
theorem evalFrom_cons (A : PartialDFA α Q) (q : Q) (a : α) (w : List α) :
    A.evalFrom q (a :: w) = (A.step q a).bind (fun q' ↦ A.evalFrom q' w) := by
  rw [evalFrom]

theorem evalFrom_singleton (A : PartialDFA α Q) (q : Q) (a : α) :
    A.evalFrom q [a] = A.step q a := by
  rw [evalFrom_cons]
  cases A.step q a <;> simp

theorem evalFrom_append (A : PartialDFA α Q) (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = (A.evalFrom q u).bind (fun q' ↦ A.evalFrom q' v) := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases A.step q a with
    | none => rfl
    | some q' => exact ih q'

@[simp]
theorem eval_nil (A : PartialDFA α Q) : A.eval [] = some A.start := by
  rw [eval, evalFrom_nil]

theorem eval_eq_evalFrom (A : PartialDFA α Q) (w : List α) :
    A.eval w = A.evalFrom A.start w := by rfl

theorem eval_append (A : PartialDFA α Q) (u v : List α) :
    A.eval (u ++ v) = (A.eval u).bind (fun q ↦ A.evalFrom q v) :=
  A.evalFrom_append A.start u v

theorem eval_append_singleton (A : PartialDFA α Q) (u : List α) (a : α) :
    A.eval (u ++ [a]) = (A.eval u).bind (fun q ↦ A.step q a) := by
  rw [eval_append]
  cases A.eval u <;> simp

theorem mem_reachSet {A : PartialDFA α Q} {q : Q} {w : List α} :
    w ∈ A.reachSet q ↔ A.eval w = some q := Iff.rfl

theorem mem_accepts {A : PartialDFA α Q} {w : List α} :
    w ∈ A.accepts ↔ ∃ q ∈ A.accept, A.eval w = some q := Iff.rfl

theorem eval_isSome_of_mem_prefSet_accepts {A : PartialDFA α Q} {u : List α}
    (hu : u ∈ prefSet A.accepts) : ∃ q, A.eval u = some q := by
  obtain ⟨v, q, _, hq⟩ := hu
  rw [eval_append] at hq
  cases h : A.eval u with
  | none => simp [h] at hq
  | some q' => exact ⟨q', rfl⟩

/-- Every state is reachable from the initial state. -/
def IsAccessible (A : PartialDFA α Q) : Prop :=
  ∀ q : Q, (A.reachSet q).Nonempty

theorem isAccessible_iff {A : PartialDFA α Q} :
    A.IsAccessible ↔ ∀ q : Q, (A.reachSet q).Nonempty := Iff.rfl

/-- Every state can reach an accepting state. -/
def IsCoaccessible (A : PartialDFA α Q) : Prop :=
  ∀ q : Q, ∃ w r, A.evalFrom q w = some r ∧ r ∈ A.accept

/-- A partial DFA is trimmed if every state is accessible and co-accessible (Section 2.1). -/
def IsTrimmed (A : PartialDFA α Q) : Prop :=
  A.IsAccessible ∧ A.IsCoaccessible

theorem IsTrimmed.accepts_nonempty {A : PartialDFA α Q} (h : A.IsTrimmed) :
    A.accepts.Nonempty := by
  obtain ⟨w, r, hr, hacc⟩ := h.2 A.start
  exact ⟨w, r, hacc, hr⟩

/-- The co-lexicographic state order `p <_A q` induced by `A`: `∀ u ∈ I_p, ∀ v ∈ I_q, u ≺ v`
(Section 2.1 of `main.tex`). -/
def stateLT [LinearOrder α] (A : PartialDFA α Q) (p q : Q) : Prop :=
  ∀ ⦃u⦄, u ∈ A.reachSet p → ∀ ⦃v⦄, v ∈ A.reachSet q → colexLT u v

theorem stateLT_iff [LinearOrder α] {A : PartialDFA α Q} {p q : Q} :
    A.stateLT p q ↔ ∀ ⦃u⦄, u ∈ A.reachSet p → ∀ ⦃v⦄, v ∈ A.reachSet q → colexLT u v := Iff.rfl

/-- A partial DFA `A` is a Wheeler DFA if `Q` is finite, every state is reachable (so `<_A` is
irreflexive), and `<_A` is total on distinct states (equivalently, `<_A` is a strict total order on
`Q`; Section 2.1 of `main.tex`). -/
def IsWheelerDFA [LinearOrder α] (A : PartialDFA α Q) : Prop :=
  Finite Q ∧ A.IsAccessible ∧ ∀ p q : Q, p ≠ q → A.stateLT p q ∨ A.stateLT q p

theorem isWheelerDFA_iff [LinearOrder α] {A : PartialDFA α Q} :
    A.IsWheelerDFA ↔
      Finite Q ∧ A.IsAccessible ∧ ∀ p q : Q, p ≠ q → A.stateLT p q ∨ A.stateLT q p := Iff.rfl

theorem IsWheelerDFA.irrefl [LinearOrder α] {A : PartialDFA α Q} (hW : A.IsWheelerDFA) (q : Q) :
    ¬ A.stateLT q q := by
  obtain ⟨u, hu⟩ := hW.2.1 q
  exact fun h ↦ colexLT_irrefl u (h hu hu)

theorem IsWheelerDFA.asymm [LinearOrder α] {A : PartialDFA α Q} (hW : A.IsWheelerDFA)
    {p q : Q} (h : A.stateLT p q) : ¬ A.stateLT q p := by
  obtain ⟨u, hu⟩ := hW.2.1 p
  obtain ⟨v, hv⟩ := hW.2.1 q
  exact fun h' ↦ colexLT_asymm (h hu hv) (h' hv hu)

theorem IsWheelerDFA.trans [LinearOrder α] {A : PartialDFA α Q} (hW : A.IsWheelerDFA)
    {p q r : Q} (h1 : A.stateLT p q) (h2 : A.stateLT q r) : A.stateLT p r := by
  obtain ⟨v, hv⟩ := hW.2.1 q
  intro u hu w hw
  exact colexLT_trans (h1 hu hv) (h2 hv hw)

theorem IsWheelerDFA.isStrictTotalOrder [LinearOrder α] {A : PartialDFA α Q}
    (hW : A.IsWheelerDFA) : IsStrictTotalOrder Q A.stateLT := by
  have hirr : Std.Irrefl A.stateLT := ⟨hW.irrefl⟩
  have htr : IsTrans Q A.stateLT := ⟨fun _ _ _ h1 h2 ↦ hW.trans h1 h2⟩
  have htri : Std.Trichotomous A.stateLT := ⟨fun p q h1 h2 ↦ by
    by_contra hne
    rcases hW.2.2 p q hne with h | h
    · exact h1 h
    · exact h2 h⟩
  have hconn : IsOrderConnected Q A.stateLT := ⟨fun p q r hpr ↦ by
    by_cases hpq : p = q
    · exact Or.inr (hpq ▸ hpr)
    · rcases hW.2.2 p q hpq with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (hW.trans hgt hpr)⟩
  exact {}

/-- Equivalence between `IsWheelerDFA` and `Finite Q ∧ IsStrictTotalOrder Q A.stateLT`. -/
theorem isWheelerDFA_iff_strictTotalOrder [LinearOrder α] (A : PartialDFA α Q) :
    A.IsWheelerDFA ↔ Finite Q ∧ IsStrictTotalOrder Q A.stateLT := by
  constructor
  · intro hW
    exact ⟨hW.1, hW.isStrictTotalOrder⟩
  · rintro ⟨hfin, hSTO⟩
    refine ⟨hfin, ?_, ?_⟩
    · intro q
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hqq : A.stateLT q q := fun u hu ↦ by rw [h] at hu; exact hu.elim
      exact irrefl q hqq
    · intro p q hne
      by_contra h
      push Not at h
      exact hne (Std.Trichotomous.trichotomous p q h.1 h.2)

theorem IsWheelerDFA.stateLT_or_eq [LinearOrder α] {A : PartialDFA α Q}
    (hW : A.IsWheelerDFA) {p q : Q} {u v : List α}
    (hu : u ∈ A.reachSet p) (hv : v ∈ A.reachSet q) (hle : colexLE u v) :
    A.stateLT p q ∨ p = q := by
  by_cases hpq : p = q
  · exact Or.inr hpq
  · rcases hW.2.2 p q hpq with hlt | hgt
    · exact Or.inl hlt
    · exact (not_colexLT_iff_le.mpr hle (hgt hv hu)).elim

/-- In a Wheeler DFA, each state's reaching set `I_q` is co-lexicographically convex inside the
set of readable words (and hence inside `Pref(L(A))`). -/
theorem IsWheelerDFA.reachSet_convex [LinearOrder α] {A : PartialDFA α Q}
    (hW : A.IsWheelerDFA) (q : Q) :
    IsColexConvexIn {w | (A.eval w).isSome} (A.reachSet q) := by
  rw [isColexConvexIn_iff]
  refine ⟨fun w hw ↦ by simp [mem_reachSet.mp hw], fun x hx y hy z hz hxz hzy ↦ ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hz
  change A.eval z = some r at hr
  rcases hW.stateLT_or_eq hx hr hxz with hqr | rfl
  · exfalso
    rcases hW.stateLT_or_eq hr hy hzy with hrq | rfl
    · exact hW.asymm hqr hrq
    · exact hW.irrefl r hqr
  · exact hr

/-- Any monotone sequence of readable words in a Wheeler DFA eventually stays in a single state. -/
theorem IsWheelerDFA.eventually_const_eval [LinearOrder α] {A : PartialDFA α Q}
    (hW : A.IsWheelerDFA) {s : ℕ → List α} (hdef : ∀ n, (A.eval (s n)).isSome)
    (hmono : IsColexMonotoneSeq s) :
    ∃ N q, ∀ n ≥ N, A.eval (s n) = some q := by
  classical
  have : Finite Q := hW.1
  have : IsStrictTotalOrder Q A.stateLT := hW.isStrictTotalOrder
  let : LinearOrder Q := linearOrderOfSTO A.stateLT
  let qseq : ℕ → Q := fun n ↦ (Option.isSome_iff_exists.mp (hdef n)).choose
  have hqseq : ∀ n, A.eval (s n) = some (qseq n) :=
    fun n ↦ (Option.isSome_iff_exists.mp (hdef n)).choose_spec
  have hle_iff : ∀ p q : Q, p ≤ q ↔ A.stateLT p q ∨ p = q := fun p q ↦ le_iff_lt_or_eq
  have hqmono : IsOrderMonotoneSeq qseq := by
    rw [isOrderMonotoneSeq_iff]
    rcases isColexMonotoneSeq_iff.mp hmono with hinc | hdec
    · left
      intro i j hij
      rw [hle_iff]
      exact hW.stateLT_or_eq (hqseq i) (hqseq j) (hinc hij)
    · right
      intro i j hij
      rw [hle_iff]
      exact hW.stateLT_or_eq (hqseq j) (hqseq i) (hdec hij)
  obtain ⟨N, hN⟩ := eventually_const_of_monotone_finite hqmono
  exact ⟨N, qseq N, fun n hn ↦ by rw [hqseq n, hN n hn]⟩

/-- The canonical 1-state empty-language Wheeler DFA. -/
def emptyDFA (α : Type u) : PartialDFA α Unit where
  start := ()
  step _ _ := none
  accept := ∅

theorem emptyDFA_accepts (α : Type u) : (emptyDFA α).accepts = (0 : Language α) := by
  ext w
  change (∃ q ∈ (∅ : Set Unit), (emptyDFA α).eval w = some q) ↔ False
  simp

theorem emptyDFA_isWheeler [LinearOrder α] : (emptyDFA α).IsWheelerDFA := by
  refine ⟨inferInstance, fun q ↦ ⟨[], ?_⟩, fun p q hne ↦ (hne (Subsingleton.elim p q)).elim⟩
  rw [mem_reachSet, eval_nil]

/-- Relabeling states along an equivalence preserves `IsWheelerDFA` and accepted language. -/
def reindex {Q' : Type w} (A : PartialDFA α Q) (e : Q ≃ Q') : PartialDFA α Q' where
  start := e A.start
  step q' a := (A.step (e.symm q') a).map e
  accept := e.symm ⁻¹' A.accept

theorem reindex_evalFrom {Q' : Type w} (A : PartialDFA α Q) (e : Q ≃ Q') (q : Q) (w : List α) :
    (A.reindex e).evalFrom (e q) w = (A.evalFrom q w).map e := by
  induction w generalizing q with
  | nil => simp [reindex]
  | cons a w ih =>
    simp only [evalFrom_cons, reindex, Equiv.symm_apply_apply]
    cases h : A.step q a with
    | none => simp
    | some q' =>
      simp only [Option.map_some, Option.bind_some]
      exact ih q'

theorem reindex_eval {Q' : Type w} (A : PartialDFA α Q) (e : Q ≃ Q') (w : List α) :
    (A.reindex e).eval w = (A.eval w).map e :=
  A.reindex_evalFrom e A.start w

theorem reindex_accepts {Q' : Type w} (A : PartialDFA α Q) (e : Q ≃ Q') :
    (A.reindex e).accepts = A.accepts := by
  ext w
  simp only [mem_accepts, reindex_eval, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q', hq', q, hq, rfl⟩
    exact ⟨q, by simpa [reindex] using hq', hq⟩
  · rintro ⟨q, hq, hev⟩
    exact ⟨e q, by simpa [reindex] using hq, q, hev, rfl⟩

theorem reindex_reachSet {Q' : Type w} (A : PartialDFA α Q) (e : Q ≃ Q') (q : Q) :
    (A.reindex e).reachSet (e q) = A.reachSet q := by
  ext w
  simp only [mem_reachSet, reindex_eval, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q', hq', heq⟩
    rw [e.injective heq] at hq'
    exact hq'
  · intro h
    exact ⟨q, h, rfl⟩

theorem reindex_isWheelerDFA [LinearOrder α] {Q' : Type w} {A : PartialDFA α Q} (e : Q ≃ Q')
    (hW : A.IsWheelerDFA) : (A.reindex e).IsWheelerDFA := by
  have hreach : ∀ p' : Q', (A.reindex e).reachSet p' = A.reachSet (e.symm p') := fun p' ↦ by
    simpa using A.reindex_reachSet e (e.symm p')
  have hlt_iff : ∀ p' q' : Q', (A.reindex e).stateLT p' q' ↔ A.stateLT (e.symm p') (e.symm q') :=
    fun p' q' ↦ by simp only [stateLT, hreach]
  have : Finite Q := hW.1
  refine ⟨Finite.of_equiv Q e, fun p' ↦ ?_, fun p' q' hne ↦ ?_⟩
  · rw [hreach]; exact hW.2.1 (e.symm p')
  · have hne' : e.symm p' ≠ e.symm q' := fun h ↦ hne (e.symm.injective h)
    rcases hW.2.2 (e.symm p') (e.symm q') hne' with hlt | hgt
    · exact Or.inl ((hlt_iff p' q').mpr hlt)
    · exact Or.inr ((hlt_iff q' p').mpr hgt)

end PartialDFA

/-- A language `L ⊆ α*` is a Wheeler language if it is recognized by a finite Wheeler DFA
(Section 2.1 of `main.tex`). -/
def IsWheelerLanguage {α : Type u} [LinearOrder α] (L : Language α) : Prop :=
  ∃ (Q : Type) (A : PartialDFA α Q), A.IsWheelerDFA ∧ A.accepts = L

theorem isWheelerLanguage_iff {α : Type u} [LinearOrder α] {L : Language α} :
    IsWheelerLanguage L ↔ ∃ (Q : Type) (A : PartialDFA α Q), A.IsWheelerDFA ∧ A.accepts = L :=
  Iff.rfl

/-- Any finite Wheeler DFA in an arbitrary universe witnesses `IsWheelerLanguage`. -/
theorem isWheelerLanguage_of_partialDFA {α : Type u} [LinearOrder α] {Q : Type v}
    {A : PartialDFA α Q} (hW : A.IsWheelerDFA) : IsWheelerLanguage A.accepts := by
  have : Finite Q := hW.1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨ULift (Fin n), A.reindex (e.trans Equiv.ulift.symm),
    A.reindex_isWheelerDFA _ hW, A.reindex_accepts _⟩

theorem isWheelerLanguage_empty {α : Type u} [LinearOrder α] :
    IsWheelerLanguage (0 : Language α) :=
  ⟨Unit, PartialDFA.emptyDFA α, PartialDFA.emptyDFA_isWheeler, PartialDFA.emptyDFA_accepts α⟩

/-! ### Subsequential Transducers and Wheeler Transducers (Sections 2.1 & 3) -/

/-- A one-way deterministic subsequential transducer `T = (Q, s, α, β, δ, ω, F, t)`
(Section 2.1 of `main.tex`). Combining `δ` and `ω` into `trans : Q → α → Option (Q × List β)`
enforces `dom(ω) = dom(δ)` structurally, and `term : Q → Option (List β)` simultaneously encodes
the accepting set `F = dom(term)` and terminal output function `t : F → β*`. -/
@[ext]
structure SubsequentialTransducer (α : Type u) (β : Type v) (Q : Type w) where
  /-- Initial state `s ∈ Q`. -/
  start : Q
  /-- Combined partial input/output transition function `(δ, ω) : Q × α ⇀ Q × β*`. -/
  trans : Q → α → Option (Q × List β)
  /-- Partial terminal output function `t : F → β*` with domain `F ⊆ Q`. -/
  term : Q → Option (List β)

namespace SubsequentialTransducer

variable {α : Type u} {β : Type v} {Q : Type w}

/-- Underlying partial DFA `A_T = (Q, s, α, δ, F)` of a transducer `T`. -/
def toPartialDFA (T : SubsequentialTransducer α β Q) : PartialDFA α Q where
  start := T.start
  step q a := (T.trans q a).map Prod.fst
  accept := {q | (T.term q).isSome}

/-- Extended run `(δ(q, w), ω(q, w))` starting from state `q` on input `w`. -/
def runFrom (T : SubsequentialTransducer α β Q) : Q → List α → Option (Q × List β)
  | q, [] => some (q, [])
  | q, a :: w =>
    (T.trans q a).bind fun (q', out₁) ↦
      (T.runFrom q' w).map fun (q'', out₂) ↦ (q'', out₁ ++ out₂)

/-- Extended output transition function `ω(q, w)`. -/
def outFrom (T : SubsequentialTransducer α β Q) (q : Q) (w : List α) : Option (List β) :=
  (T.runFrom q w).map Prod.snd

/-- Output `ω(s, w)` produced from the start state while reading `w`. -/
def output (T : SubsequentialTransducer α β Q) (w : List α) : Option (List β) :=
  T.outFrom T.start w

/-- Partial function `||T|| : α* ⇀ β*` computed by `T`:
`w ↦ ω(s, w) · t(δ(s, w))` on accepted words (Section 2.1 of `main.tex`). -/
def compute (T : SubsequentialTransducer α β Q) (w : List α) : Option (List β) :=
  (T.runFrom T.start w).bind fun (q, out₁) ↦ (T.term q).map fun out₂ ↦ out₁ ++ out₂

/-- State-equivalence relation `~_T` (`eq:simT` of `main.tex`). -/
def stateEquiv (T : SubsequentialTransducer α β Q) (u v : List α) : Prop :=
  T.toPartialDFA.eval u = T.toPartialDFA.eval v

theorem stateEquiv_iff {T : SubsequentialTransducer α β Q} {u v : List α} :
    T.stateEquiv u v ↔ T.toPartialDFA.eval u = T.toPartialDFA.eval v := Iff.rfl

instance instTransducer {α β : Type v} {Q : Type u} :
    Cslib.Automata.Transducer (SubsequentialTransducer α β Q) α β where
  Translates T xs ys := T.compute xs = some ys

@[simp]
theorem runFrom_nil (T : SubsequentialTransducer α β Q) (q : Q) :
    T.runFrom q [] = some (q, []) := by
  rw [runFrom]

@[simp]
theorem runFrom_cons (T : SubsequentialTransducer α β Q) (q : Q) (a : α) (w : List α) :
    T.runFrom q (a :: w) =
      (T.trans q a).bind fun (q', out₁) ↦
        (T.runFrom q' w).map fun (q'', out₂) ↦ (q'', out₁ ++ out₂) := by
  rw [runFrom]

theorem runFrom_singleton (T : SubsequentialTransducer α β Q) (q : Q) (a : α) :
    T.runFrom q [a] = T.trans q a := by
  rw [runFrom_cons]
  cases h : T.trans q a with
  | none => rfl
  | some p => simp

theorem runFrom_append (T : SubsequentialTransducer α β Q) (q : Q) (u v : List α) :
    T.runFrom q (u ++ v) =
      (T.runFrom q u).bind fun (q', out₁) ↦
        (T.runFrom q' v).map fun (q'', out₂) ↦ (q'', out₁ ++ out₂) := by
  induction u generalizing q with
  | nil =>
    cases T.runFrom q v <;> simp
  | cons a u ih =>
    simp only [List.cons_append, runFrom_cons]
    cases h : T.trans q a with
    | none => rfl
    | some p =>
      rcases p with ⟨q₁, out₁⟩
      simp only [Option.bind_some]
      rw [ih q₁]
      cases h2 : T.runFrom q₁ u with
      | none => simp
      | some p2 =>
        rcases p2 with ⟨q₂, out₂⟩
        simp only [Option.bind_some, Option.map_some]
        cases h3 : T.runFrom q₂ v with
        | none => simp
        | some p3 =>
          rcases p3 with ⟨q₃, out₃⟩
          simp [List.append_assoc]

theorem runFrom_fst_eq_evalFrom (T : SubsequentialTransducer α β Q) (q : Q) (w : List α) :
    (T.runFrom q w).map Prod.fst = T.toPartialDFA.evalFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [runFrom_cons, PartialDFA.evalFrom_cons]
    change _ = ((T.trans q a).map Prod.fst).bind (fun q' ↦ T.toPartialDFA.evalFrom q' w)
    cases h : T.trans q a with
    | none => rfl
    | some p =>
      rcases p with ⟨q₁, out₁⟩
      simp only [Option.bind_some, Option.map_some]
      rw [← ih q₁]
      cases T.runFrom q₁ w <;> simp

theorem runFrom_start_fst_eq_eval (T : SubsequentialTransducer α β Q) (w : List α) :
    (T.runFrom T.start w).map Prod.fst = T.toPartialDFA.eval w :=
  T.runFrom_fst_eq_evalFrom T.start w

theorem runFrom_eq_some_iff (T : SubsequentialTransducer α β Q) {q : Q} {w : List α}
    {q' : Q} {out : List β} :
    T.runFrom q w = some (q', out) ↔
      T.toPartialDFA.evalFrom q w = some q' ∧ T.outFrom q w = some out := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← T.runFrom_fst_eq_evalFrom, h]; rfl
    · simp [outFrom, h]
  · rintro ⟨hev, hout⟩
    rw [← T.runFrom_fst_eq_evalFrom] at hev
    cases h : T.runFrom q w with
    | none => simp [h] at hev
    | some p =>
      simp only [h, Option.map_some, Option.some.injEq] at hev
      simp only [outFrom, h, Option.map_some, Option.some.injEq] at hout
      rcases p with ⟨p1, p2⟩
      simp only at hev hout
      subst hev; subst hout
      rfl

@[simp]
theorem toPartialDFA_start (T : SubsequentialTransducer α β Q) :
    T.toPartialDFA.start = T.start := by rfl

theorem toPartialDFA_step (T : SubsequentialTransducer α β Q) (q : Q) (a : α) :
    T.toPartialDFA.step q a = (T.trans q a).map Prod.fst := by rfl

theorem mem_toPartialDFA_accept (T : SubsequentialTransducer α β Q) (q : Q) :
    q ∈ T.toPartialDFA.accept ↔ (T.term q).isSome := by rfl

theorem outFrom_eq_map_snd (T : SubsequentialTransducer α β Q) (q : Q) (w : List α) :
    T.outFrom q w = (T.runFrom q w).map Prod.snd := by rfl

theorem outFrom_singleton (T : SubsequentialTransducer α β Q) (q : Q) (a : α) :
    T.outFrom q [a] = (T.trans q a).map Prod.snd := by
  rw [outFrom_eq_map_snd, runFrom_singleton]

theorem output_eq_outFrom (T : SubsequentialTransducer α β Q) (w : List α) :
    T.output w = T.outFrom T.start w := by rfl

theorem compute_eq_bind (T : SubsequentialTransducer α β Q) (w : List α) :
    T.compute w = (T.runFrom T.start w).bind fun (q, out₁) ↦
      (T.term q).map fun out₂ ↦ out₁ ++ out₂ := by rfl

@[simp]
theorem outFrom_nil (T : SubsequentialTransducer α β Q) (q : Q) :
    T.outFrom q [] = some [] := by
  simp [outFrom]

theorem outFrom_append (T : SubsequentialTransducer α β Q) (q : Q) (u v : List α) :
    T.outFrom q (u ++ v) =
      (T.runFrom q u).bind fun (q', out₁) ↦
        (T.outFrom q' v).map fun out₂ ↦ out₁ ++ out₂ := by
  simp only [outFrom, runFrom_append]
  cases h : T.runFrom q u with
  | none => rfl
  | some p =>
    rcases p with ⟨q', out₁⟩
    cases h' : T.runFrom q' v <;> simp [Option.bind_some, h']

theorem compute_eq_some_iff (T : SubsequentialTransducer α β Q) {w : List α} {y : List β} :
    T.compute w = some y ↔
      ∃ q out₁ out₂, T.runFrom T.start w = some (q, out₁) ∧
        T.term q = some out₂ ∧ y = out₁ ++ out₂ := by
  simp only [compute]
  cases h : T.runFrom T.start w with
  | none => simp
  | some p =>
    rcases p with ⟨q, out₁⟩
    simp only [Option.bind_some, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨out₂, ht, rfl⟩
      exact ⟨q, out₁, out₂, ⟨rfl, rfl⟩, ht, rfl⟩
    · rintro ⟨q', out₁', out₂, ⟨rfl, rfl⟩, ht, rfl⟩
      exact ⟨out₂, ht, rfl⟩

theorem partDom_compute_eq_accepts (T : SubsequentialTransducer α β Q) :
    partDom T.compute = (T.toPartialDFA.accepts : Set (List α)) := by
  ext w
  change w ∈ partDom T.compute ↔ w ∈ T.toPartialDFA.accepts
  simp only [mem_partDom, compute_eq_some_iff]
  rw [PartialDFA.mem_accepts]
  constructor
  · rintro ⟨y, q, out₁, out₂, hrun, ht, _⟩
    have hacc : q ∈ T.toPartialDFA.accept := by
      change (T.term q).isSome
      simp [ht]
    exact ⟨q, hacc, (T.runFrom_eq_some_iff.mp hrun).1⟩
  · rintro ⟨q, hacc, hev⟩
    have hterm : (T.term q).isSome := hacc
    obtain ⟨out₂, ht⟩ := Option.isSome_iff_exists.mp hterm
    rw [← T.runFrom_start_fst_eq_eval] at hev
    cases h : T.runFrom T.start w with
    | none => simp [h] at hev
    | some p =>
      rcases p with ⟨q', out₁⟩
      simp only [h, Option.map_some, Option.some.injEq] at hev
      subst hev
      exact ⟨out₁ ++ out₂, q', out₁, out₂, rfl, ht, rfl⟩

/-- Definition `def:WheelerTransducers` (`main.tex:323-334`): a transducer `T` is a Wheeler
transducer if its underlying DFA `A_T` is a Wheeler DFA and `ω(s, ·)` is piecewise monotone on
every state's reaching set `I_q`. -/
def IsWheeler [LinearOrder α] [LinearOrder β] (T : SubsequentialTransducer α β Q) : Prop :=
  T.toPartialDFA.IsWheelerDFA ∧
    ∀ q : Q, IsColexPiecewiseMonotoneOn T.output (T.toPartialDFA.reachSet q)

theorem isWheeler_iff [LinearOrder α] [LinearOrder β] {T : SubsequentialTransducer α β Q} :
    T.IsWheeler ↔ T.toPartialDFA.IsWheelerDFA ∧
      ∀ q : Q, IsColexPiecewiseMonotoneOn T.output (T.toPartialDFA.reachSet q) := Iff.rfl

/-- Relabeling states along an equivalence preserves `compute` and `IsWheeler`. -/
def reindex {Q' : Type*} (T : SubsequentialTransducer α β Q) (e : Q ≃ Q') :
    SubsequentialTransducer α β Q' where
  start := e T.start
  trans q' a := (T.trans (e.symm q') a).map fun (p, out) ↦ (e p, out)
  term q' := T.term (e.symm q')

theorem reindex_toPartialDFA {Q' : Type*} (T : SubsequentialTransducer α β Q) (e : Q ≃ Q') :
    (T.reindex e).toPartialDFA = T.toPartialDFA.reindex e := by
  ext
  · rfl
  · rename_i q' a
    simp only [reindex, toPartialDFA, PartialDFA.reindex, Option.map_map]
    rfl
  · rename_i q'
    simp [reindex, toPartialDFA, PartialDFA.reindex]

theorem reindex_runFrom {Q' : Type*} (T : SubsequentialTransducer α β Q) (e : Q ≃ Q')
    (q : Q) (w : List α) :
    (T.reindex e).runFrom (e q) w = (T.runFrom q w).map fun (p, out) ↦ (e p, out) := by
  induction w generalizing q with
  | nil => simp [reindex]
  | cons a w ih =>
    simp only [runFrom_cons]
    change ((T.trans (e.symm (e q)) a).map fun (p, out) ↦ (e p, out)).bind _ = _
    rw [Equiv.symm_apply_apply]
    cases h : T.trans q a with
    | none => simp
    | some p =>
      rcases p with ⟨q₁, out₁⟩
      simp only [Option.map_some, Option.bind_some]
      rw [ih q₁]
      cases T.runFrom q₁ w <;> simp

theorem reindex_output {Q' : Type*} (T : SubsequentialTransducer α β Q) (e : Q ≃ Q')
    (w : List α) : (T.reindex e).output w = T.output w := by
  change ((T.reindex e).runFrom (e T.start) w).map Prod.snd = _
  rw [T.reindex_runFrom e T.start w]
  cases h : T.runFrom T.start w <;> simp [output, outFrom, h]

theorem reindex_compute {Q' : Type*} (T : SubsequentialTransducer α β Q) (e : Q ≃ Q') :
    (T.reindex e).compute = T.compute := by
  funext w
  change ((T.reindex e).runFrom (e T.start) w).bind _ = _
  rw [T.reindex_runFrom e T.start w]
  cases h : T.runFrom T.start w with
  | none => simp [compute, h]
  | some p =>
    rcases p with ⟨q, out₁⟩
    simp [compute, h, reindex]

theorem reindex_isWheeler [LinearOrder α] [LinearOrder β] {Q' : Type*}
    {T : SubsequentialTransducer α β Q} (e : Q ≃ Q') (hW : T.IsWheeler) :
    (T.reindex e).IsWheeler := by
  refine ⟨?_, ?_⟩
  · rw [reindex_toPartialDFA]
    exact T.toPartialDFA.reindex_isWheelerDFA e hW.1
  · intro q'
    have hreach : (T.reindex e).toPartialDFA.reachSet q' = T.toPartialDFA.reachSet (e.symm q') := by
      rw [reindex_toPartialDFA]
      simpa using T.toPartialDFA.reindex_reachSet e (e.symm q')
    rw [hreach]
    exact (hW.2 (e.symm q')).congr fun w _ ↦ (T.reindex_output e w).symm

/-- Canonical 1-state empty-domain Wheeler transducer computing the everywhere-undefined partial
function. -/
def emptyTransducer (α : Type u) (β : Type v) : SubsequentialTransducer α β Unit where
  start := ()
  trans _ _ := none
  term _ := none

theorem emptyTransducer_compute (α : Type u) (β : Type v) (w : List α) :
    (emptyTransducer α β).compute w = none := by
  cases w <;> simp [compute, emptyTransducer]

theorem emptyTransducer_isWheeler [LinearOrder α] [LinearOrder β] :
    (emptyTransducer α β).IsWheeler := by
  refine ⟨?_, fun q ↦ ?_⟩
  · have hdfa : (emptyTransducer α β).toPartialDFA = PartialDFA.emptyDFA α := by
      ext <;> simp [toPartialDFA, emptyTransducer, PartialDFA.emptyDFA]
    rw [hdfa]
    exact PartialDFA.emptyDFA_isWheeler
  · have hreach : (emptyTransducer α β).toPartialDFA.reachSet q = {[]} := by
      ext w
      cases w with
      | nil => simp [PartialDFA.mem_reachSet, emptyTransducer, toPartialDFA]
      | cons a w =>
        simp [PartialDFA.mem_reachSet, PartialDFA.eval, emptyTransducer, toPartialDFA]
    rw [hreach]
    exact isColexPiecewiseMonotoneOn_singleton _ []

end SubsequentialTransducer

/-- A partial function `f : α* ⇀ β*` is subsequential if it is realized by some finite-state
subsequential transducer (Section 2.1 of `main.tex`). -/
def IsSubsequential {α : Type u} {β : Type v} (f : List α → Option (List β)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (T : SubsequentialTransducer α β Q), T.compute = f

theorem isSubsequential_iff {α : Type u} {β : Type v} {f : List α → Option (List β)} :
    IsSubsequential f ↔
      ∃ (Q : Type) (_ : Finite Q) (T : SubsequentialTransducer α β Q), T.compute = f := Iff.rfl

/-- Any finite-state transducer in an arbitrary universe witnesses `IsSubsequential`. -/
theorem isSubsequential_of_transducer {α : Type u} {β : Type v} {Q : Type w} [Finite Q]
    {T : SubsequentialTransducer α β Q} : IsSubsequential T.compute := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨ULift (Fin n), inferInstance, T.reindex (e.trans Equiv.ulift.symm), T.reindex_compute _⟩

/-- A partial function `f : α* ⇀ β*` is a Wheeler function if it is realized by some Wheeler
transducer (`def:WheelerTransducers` of `main.tex`). -/
def IsWheelerFunction {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) : Prop :=
  ∃ (Q : Type) (T : SubsequentialTransducer α β Q), T.IsWheeler ∧ T.compute = f

theorem isWheelerFunction_iff {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    {f : List α → Option (List β)} :
    IsWheelerFunction f ↔
      ∃ (Q : Type) (T : SubsequentialTransducer α β Q), T.IsWheeler ∧ T.compute = f := Iff.rfl

/-- Any Wheeler transducer in an arbitrary universe witnesses `IsWheelerFunction`. -/
theorem isWheelerFunction_of_transducer {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    {Q : Type w} {T : SubsequentialTransducer α β Q} (hW : T.IsWheeler) :
    IsWheelerFunction T.compute := by
  have : Finite Q := hW.1.1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨ULift (Fin n), T.reindex (e.trans Equiv.ulift.symm),
    T.reindex_isWheeler _ hW, T.reindex_compute _⟩

theorem IsWheelerFunction.isSubsequential {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {f : List α → Option (List β)}
    (hf : IsWheelerFunction f) : IsSubsequential f := by
  obtain ⟨Q, T, hW, rfl⟩ := hf
  exact ⟨Q, hW.1.1, T, rfl⟩

theorem isWheelerFunction_none {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] :
    IsWheelerFunction (fun _ : List α ↦ (none : Option (List β))) :=
  ⟨Unit, SubsequentialTransducer.emptyTransducer α β,
    SubsequentialTransducer.emptyTransducer_isWheeler,
    funext (SubsequentialTransducer.emptyTransducer_compute α β)⟩

/-- Remark `rem:1` (`main.tex:343-347`): identity transducer `Id_D` associated with a partial
DFA `D = (Q, s, α, δ, F)`. -/
noncomputable def identityTransducer {α : Type u} {Q : Type v} (D : PartialDFA α Q) :
    SubsequentialTransducer α α Q where
  start := D.start
  trans q a := (D.step q a).map fun q' ↦ (q', [a])
  term q := by
    classical
    exact if q ∈ D.accept then some [] else none

theorem identityTransducer_toPartialDFA {α : Type u} {Q : Type v} (D : PartialDFA α Q) :
    (identityTransducer D).toPartialDFA = D := by
  classical
  ext
  · rfl
  · rename_i q a
    simp [identityTransducer, SubsequentialTransducer.toPartialDFA, Option.map_map,
      Function.comp_def]
  · rename_i q
    simp [identityTransducer, SubsequentialTransducer.toPartialDFA]

theorem identityTransducer_runFrom {α : Type u} {Q : Type v} (D : PartialDFA α Q)
    (q : Q) (w : List α) :
    (identityTransducer D).runFrom q w = (D.evalFrom q w).map fun q' ↦ (q', w) := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [SubsequentialTransducer.runFrom_cons, PartialDFA.evalFrom_cons]
    change ((D.step q a).map fun q' ↦ (q', [a])).bind _ = _
    cases h : D.step q a with
    | none => simp
    | some q' =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih q']
      cases D.evalFrom q' w <;> simp

theorem identityTransducer_output {α : Type u} {Q : Type v} (D : PartialDFA α Q) (w : List α) :
    (identityTransducer D).output w = if (D.eval w).isSome then some w else none := by
  change ((identityTransducer D).runFrom D.start w).map Prod.snd = _
  rw [identityTransducer_runFrom]
  change ((D.eval w).map fun q' ↦ (q', w)).map Prod.snd = _
  cases D.eval w <;> simp

theorem identityTransducer_compute {α : Type u} {Q : Type v} (D : PartialDFA α Q) (w : List α) :
    (identityTransducer D).compute w = by
      classical exact if w ∈ D.accepts then some w else none := by
  classical
  change ((identityTransducer D).runFrom D.start w).bind _ = _
  rw [identityTransducer_runFrom]
  change ((D.eval w).map fun q' ↦ (q', w)).bind _ = _
  cases h : D.eval w with
  | none =>
    have hnot : w ∉ D.accepts := by
      rintro ⟨q, _, hq⟩; rw [h] at hq; cases hq
    simp [hnot]
  | some q =>
    have hmem : w ∈ D.accepts ↔ q ∈ D.accept := by
      simp [PartialDFA.mem_accepts, h]
    by_cases hq : q ∈ D.accept <;> simp [identityTransducer, hq, hmem]

/-- Remark `rem:1` (`main.tex:346`): a partial DFA `D` is a Wheeler DFA if and only if its
identity transducer `Id_D` is a Wheeler transducer. -/
theorem isWheelerDFA_iff_identityTransducer_isWheeler {α : Type u} {Q : Type v} [LinearOrder α]
    (D : PartialDFA α Q) :
    D.IsWheelerDFA ↔ (identityTransducer D).IsWheeler := by
  constructor
  · intro hW
    refine ⟨by rwa [identityTransducer_toPartialDFA], fun q ↦ ?_⟩
    refine isColexPiecewiseMonotoneOn_of_monotoneOn (isColexMonotoneOn_iff.mpr (Or.inl ?_))
    intro x y hx hy hxy u v hu hv
    rw [identityTransducer_toPartialDFA] at hx hy
    have hx' : (D.eval x).isSome := by simp [PartialDFA.mem_reachSet.mp hx]
    have hy' : (D.eval y).isSome := by simp [PartialDFA.mem_reachSet.mp hy]
    simp only [identityTransducer_output, hx', hy', ite_true, Option.some.injEq] at hu hv
    subst hu; subst hv
    exact hxy
  · intro hW
    simpa [identityTransducer_toPartialDFA] using hW.1

/-- Definition (`main.tex:351-353`): a partial function `f : α* ⇀ β*` is Wheeler-continuous if the
preimage `f⁻¹(L)` of every Wheeler language `L ⊆ β*` is a Wheeler language. -/
def IsWheelerContinuous {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) : Prop :=
  ∀ L : Language β, IsWheelerLanguage L → IsWheelerLanguage (partPreimage f L)

theorem isWheelerContinuous_iff {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    {f : List α → Option (List β)} :
    IsWheelerContinuous f ↔
      ∀ L : Language β, IsWheelerLanguage L → IsWheelerLanguage (partPreimage f L) := Iff.rfl

end Papers.arxiv_2606_29405
