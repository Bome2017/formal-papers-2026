module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.GroupTheory.GeometricGroupTheory.Shortlex
public import Mathlib.Computability.NFA

import Mathlib.Computability.MyhillNerode

/-!
# Finite State Automata and Lexicographical / Shortlex Word Orderings

This module formalizes the automata and word-ordering preliminaries of Section 2
(`defs.tex`, lines 1–32) of Lucía Asencio-Martín and Paloma
López-Larios, *Groups with finitely many shortlex cones* (`arXiv:2607.14036v1`):

- **Finite state automata and regular languages**: edge-set automaton tuple
  `FiniteStateAutomaton S V` with transitions `edges : Set (V × S × V)`, accepting states
  `accept : Set V`, and initial state `start : V`; labelled path reachability
  `FiniteStateAutomaton.ReachesBy`; accepted languages `FiniteStateAutomaton.acceptsFrom` and
  `FiniteStateAutomaton.accepts`; bridges `FiniteStateAutomaton.toNFA` and
  `FiniteStateAutomaton.ofDFA`; regularity characterizations `isRegular_of_finiteStateAutomaton`
  and `isRegular_iff_exists_finiteStateAutomaton`; and regularity closure helpers
  `isRegular_singleton_char`, `isRegular_kstar_singleton_char`, and `isRegular_mul`.
- **Lexicographical and shortlex orderings**: prefix-or-first-difference characterization
  `list_lex_lt_iff_prefix_or_first_diff`, concatenation lemmas `list_lex_append_left_iff`,
  `list_lex_append_right_of_length_eq`, `list_lex_append_of_not_prefix`, and
  `list_exists_eq_append_cons_of_lex_of_length_eq`, and well-ordering `isWellOrder_shortlex` over
  finite linearly ordered alphabets.

## Main declarations

- `Papers.arxiv_2607_14036.FiniteStateAutomaton`, `FiniteStateAutomaton.ReachesBy`,
  `FiniteStateAutomaton.acceptsFrom`, `FiniteStateAutomaton.accepts`,
  `FiniteStateAutomaton.toNFA`, `FiniteStateAutomaton.ofDFA`,
  `Papers.arxiv_2607_14036.isRegular_of_finiteStateAutomaton`,
  `Papers.arxiv_2607_14036.isRegular_iff_exists_finiteStateAutomaton`,
  `Papers.arxiv_2607_14036.mem_kstar_singleton_char_iff`,
  `Papers.arxiv_2607_14036.isRegular_singleton_char`,
  `Papers.arxiv_2607_14036.isRegular_kstar_singleton_char`,
  `Papers.arxiv_2607_14036.isRegular_mul`.
- `Papers.arxiv_2607_14036.list_lex_lt_iff_prefix_or_first_diff`,
  `Papers.arxiv_2607_14036.list_lex_append_left_iff`,
  `Papers.arxiv_2607_14036.list_lex_append_right_of_length_eq`,
  `Papers.arxiv_2607_14036.list_lex_append_of_not_prefix`,
  `Papers.arxiv_2607_14036.list_exists_eq_append_cons_of_lex_of_length_eq`,
  `Papers.arxiv_2607_14036.isWellOrder_shortlex`.

## Source correspondence

Corresponds to Section 2 (`defs.tex`, lines 1–32):
- Definitions 2.1–2.2 (`defs.tex:1-16`):
  `FiniteStateAutomaton`, `FiniteStateAutomaton.ReachesBy`, `FiniteStateAutomaton.accepts`,
  `FiniteStateAutomaton.toNFA`, `FiniteStateAutomaton.ofDFA`,
  `isRegular_of_finiteStateAutomaton`, `isRegular_iff_exists_finiteStateAutomaton`.
- Definition 2.3 (`defs.tex:21-27`): `list_lex_lt_iff_prefix_or_first_diff`,
  `list_lex_append_left_iff`, `list_lex_append_right_of_length_eq`,
  `list_lex_append_of_not_prefix`, `list_exists_eq_append_cons_of_lex_of_length_eq`.
- Notation 2.4 well-ordering claim (`defs.tex:30`): `isWellOrder_shortlex`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability

universe u

/-! ### Finite state automata and regular languages -/

/-- A finite state automaton tuple $\mathcal{A} = (S, V, E, V_F, v_0)$ over alphabet $S$ and state
type $V$, consisting of labelled transitions $E \subseteq V \times S \times V$, accepting states
$V_F \subseteq V$, and initial state $v_0 \in V$. -/
@[ext] structure FiniteStateAutomaton (S V : Type*) where
  /-- Set of labelled transitions $(u, s, v) \in V \times S \times V$. -/
  edges : Set (V × S × V)
  /-- Set of accepting states $V_F \subseteq V$. -/
  accept : Set V
  /-- Initial state $v_0 \in V$. -/
  start : V

namespace FiniteStateAutomaton

section Basic
variable {S V : Type*}

/-- Default automaton with no transitions and no accepting states on an inhabited state type. -/
instance instInhabited [Inhabited V] : Inhabited (FiniteStateAutomaton S V) := ⟨⟨∅, ∅, default⟩⟩

/-- `A.ReachesBy u w z` holds when there is a directed path in `A` from state `u` to state `z`
whose concatenated edge labels form the word `w : List S`. -/
inductive ReachesBy (A : FiniteStateAutomaton S V) : V → List S → V → Prop
  /-- Empty path at state `v` labelled by `[]`. -/
  | nil (v : V) : A.ReachesBy v [] v
  /-- Prepending an `s`-labelled edge `(u, s, v) ∈ A.edges` to a path from `v` to `z` labelled by
  `w`. -/
  | cons {u v z : V} {s : S} {w : List S} :
      (u, s, v) ∈ A.edges → A.ReachesBy v w z → A.ReachesBy u (s :: w) z

@[simp, grind =] lemma reachesBy_nil_iff (A : FiniteStateAutomaton S V) {u v : V} :
    A.ReachesBy u [] v ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil u⟩

@[simp, grind =] lemma reachesBy_cons_iff (A : FiniteStateAutomaton S V) {u z : V} {s : S}
    {w : List S} :
    A.ReachesBy u (s :: w) z ↔ ∃ v, (u, s, v) ∈ A.edges ∧ A.ReachesBy v w z :=
  ⟨fun h ↦ by cases h with | cons he hr => exact ⟨_, he, hr⟩, fun ⟨_, he, hr⟩ ↦ .cons he hr⟩

/-- Single-letter reachability in `A` corresponds to membership in `A.edges`. -/
lemma reachesBy_singleton_iff (A : FiniteStateAutomaton S V) {u v : V} {s : S} :
    A.ReachesBy u [s] v ↔ (u, s, v) ∈ A.edges := by simp

/-- Path concatenation characterization of `FiniteStateAutomaton.ReachesBy` on `w₁ ++ w₂`. -/
@[simp] theorem reachesBy_append (A : FiniteStateAutomaton S V) {u z : V} {w₁ w₂ : List S} :
    A.ReachesBy u (w₁ ++ w₂) z ↔ ∃ v, A.ReachesBy u w₁ v ∧ A.ReachesBy v w₂ z := by
  induction w₁ generalizing u with
  | nil => simp
  | cons s w₁ ih =>
    simp only [List.cons_append, reachesBy_cons_iff, ih]
    exact ⟨fun ⟨v, he, v', hr₁, hr₂⟩ ↦ ⟨v', ⟨v, he, hr₁⟩, hr₂⟩,
      fun ⟨v', ⟨v, he, hr₁⟩, hr₂⟩ ↦ ⟨v, he, v', hr₁, hr₂⟩⟩

/-- Language of words labelling paths in `A` from a given state `u` to an accepting state. -/
def acceptsFrom (A : FiniteStateAutomaton S V) (u : V) : Language S :=
  {w | ∃ v ∈ A.accept, A.ReachesBy u w v}

lemma acceptsFrom_def (A : FiniteStateAutomaton S V) (u : V) :
    A.acceptsFrom u = {w | ∃ v ∈ A.accept, A.ReachesBy u w v} := rfl

@[simp, grind =] lemma mem_acceptsFrom_iff (A : FiniteStateAutomaton S V) {u : V} {w : List S} :
    w ∈ A.acceptsFrom u ↔ ∃ v ∈ A.accept, A.ReachesBy u w v := Iff.rfl

/-- The language $L(\mathcal{A}) \subseteq S^*$ accepted by a finite state automaton `A`,
consisting of all words labelling paths from `A.start` to a state in `A.accept`. -/
def accepts (A : FiniteStateAutomaton S V) : Language S :=
  {w | ∃ v ∈ A.accept, A.ReachesBy A.start w v}

lemma accepts_def (A : FiniteStateAutomaton S V) :
    A.accepts = {w | ∃ v ∈ A.accept, A.ReachesBy A.start w v} := rfl

@[simp, grind =] lemma mem_accepts_iff (A : FiniteStateAutomaton S V) {w : List S} :
    w ∈ A.accepts ↔ ∃ v ∈ A.accept, A.ReachesBy A.start w v := Iff.rfl

lemma accepts_eq_acceptsFrom_start (A : FiniteStateAutomaton S V) :
    A.accepts = A.acceptsFrom A.start := rfl

/-- Associated Mathlib `NFA` of a `FiniteStateAutomaton`, with `step v s = {w | (v, s, w) ∈ edges}`,
initial singleton `{A.start}`, and accepting set `A.accept`. -/
def toNFA (A : FiniteStateAutomaton S V) : NFA S V where
  step v s := {w | (v, s, w) ∈ A.edges}
  start := {A.start}
  accept := A.accept

lemma toNFA_def (A : FiniteStateAutomaton S V) :
    A.toNFA = ⟨fun v s ↦ {w | (v, s, w) ∈ A.edges}, {A.start}, A.accept⟩ := rfl

@[simp, grind =] lemma mem_toNFA_step_iff (A : FiniteStateAutomaton S V) {u v : V} {s : S} :
    v ∈ A.toNFA.step u s ↔ (u, s, v) ∈ A.edges := Iff.rfl

@[simp, grind =] lemma toNFA_start (A : FiniteStateAutomaton S V) : A.toNFA.start = {A.start} :=
  rfl

@[simp, grind =] lemma toNFA_accept (A : FiniteStateAutomaton S V) : A.toNFA.accept = A.accept :=
  rfl

/-- State `z` lies in `A.toNFA.evalFrom {u} w` if and only if `A.ReachesBy u w z`. -/
@[simp] theorem mem_evalFrom_singleton_toNFA_iff (A : FiniteStateAutomaton S V) {u z : V}
    {w : List S} :
    z ∈ A.toNFA.evalFrom {u} w ↔ A.ReachesBy u w z := by
  induction w generalizing u with
  | nil => simp [eq_comm]
  | cons s w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists, reachesBy_cons_iff]
    exact exists_congr fun v ↦ and_congr Iff.rfl ih

/-- `A.toNFA` accepts from `{u}` the exact language `A.acceptsFrom u`. -/
@[simp] theorem toNFA_acceptsFrom (A : FiniteStateAutomaton S V) (u : V) :
    A.toNFA.acceptsFrom {u} = A.acceptsFrom u := by ext w; simp [NFA.mem_acceptsFrom]

/-- `A.toNFA` accepts the exact language `A.accepts`. -/
@[simp] theorem toNFA_accepts (A : FiniteStateAutomaton S V) : A.toNFA.accepts = A.accepts := by
  rw [NFA.accepts_eq_acceptsFrom_start, toNFA_start, toNFA_acceptsFrom,
    accepts_eq_acceptsFrom_start]

/-- Views a deterministic automaton `M : DFA S V` as a `FiniteStateAutomaton S V` whose edges are
the graph of `M.step`. -/
def ofDFA (M : DFA S V) : FiniteStateAutomaton S V where
  edges := {t | M.step t.1 t.2.1 = t.2.2}
  accept := M.accept
  start := M.start

lemma ofDFA_def (M : DFA S V) :
    ofDFA M = ⟨{t | M.step t.1 t.2.1 = t.2.2}, M.accept, M.start⟩ := rfl

@[simp, grind =] lemma mem_ofDFA_edges_iff (M : DFA S V) {u v : V} {s : S} :
    (u, s, v) ∈ (ofDFA M).edges ↔ M.step u s = v := Iff.rfl

@[simp, grind =] lemma ofDFA_accept (M : DFA S V) : (ofDFA M).accept = M.accept := rfl

@[simp, grind =] lemma ofDFA_start (M : DFA S V) : (ofDFA M).start = M.start := rfl

/-- Path reachability in `FiniteStateAutomaton.ofDFA M` coincides with deterministic evaluation
`M.evalFrom`. -/
@[simp] theorem reachesBy_ofDFA_iff (M : DFA S V) {u z : V} {w : List S} :
    (ofDFA M).ReachesBy u w z ↔ M.evalFrom u w = z := by
  induction w generalizing u with
  | nil => simp
  | cons s w ih =>
    simp only [reachesBy_cons_iff, mem_ofDFA_edges_iff, DFA.evalFrom_cons, ih, exists_eq_left']

/-- `FiniteStateAutomaton.ofDFA M` accepts `M.acceptsFrom u` from any starting state `u`. -/
@[simp] theorem ofDFA_acceptsFrom (M : DFA S V) (u : V) :
    (ofDFA M).acceptsFrom u = M.acceptsFrom u := by ext w; simp [DFA.mem_acceptsFrom]

/-- `FiniteStateAutomaton.ofDFA M` accepts the exact language `M.accepts`. -/
@[simp] theorem ofDFA_accepts (M : DFA S V) : (ofDFA M).accepts = M.accepts := by
  rw [accepts_eq_acceptsFrom_start, ofDFA_start, ofDFA_acceptsFrom, DFA.accepts]

end Basic

end FiniteStateAutomaton

/-- Every language accepted by a `FiniteStateAutomaton` with a finite state type is regular. -/
theorem isRegular_of_finiteStateAutomaton {S V : Type*} [Finite V]
    (A : FiniteStateAutomaton S V) : A.accepts.IsRegular := by
  have := Fintype.ofFinite V
  exact Language.isRegular_iff.mpr ⟨Set V, inferInstance, A.toNFA.toDFA, by simp⟩

/-- A language $L \subseteq S^*$ is regular if and only if $L = L(\mathcal{A})$ for some
`FiniteStateAutomaton` $\mathcal{A}$ over $S$ on a finite state type. -/
theorem isRegular_iff_exists_finiteStateAutomaton {S : Type u} {L : Language S} :
    L.IsRegular ↔
      ∃ (V : Type u) (_ : Fintype V) (A : FiniteStateAutomaton S V), A.accepts = L := by
  refine ⟨fun hL ↦ ?_, fun ⟨V, hV, A, hA⟩ ↦ ?_⟩
  · obtain ⟨V, hV, M, hM⟩ := Language.isRegular_iff.mp hL
    exact ⟨V, hV, FiniteStateAutomaton.ofDFA M, by simp [hM]⟩
  · have := hV
    exact hA ▸ isRegular_of_finiteStateAutomaton A

/-! ### Lexicographical and shortlex orderings -/

section LexAndShortlex
variable {S : Type*} [LinearOrder S]

/-- Over a linearly ordered alphabet $S$, $w_1 <_{\mathrm{lex}} w_2$ holds if and only if $w_1$ is
a strict prefix of $w_2$ or $w_1$ is smaller than $w_2$ at the first index where they differ. -/
theorem list_lex_lt_iff_prefix_or_first_diff {w₁ w₂ : List S} :
    List.Lex (· < ·) w₁ w₂ ↔
      (w₁ <+: w₂ ∧ w₁ ≠ w₂) ∨
        ∃ (i : ℕ) (h₁ : i < w₁.length) (h₂ : i < w₂.length),
          (∀ j (hj : j < i), w₁[j]'(hj.trans h₁) = w₂[j]'(hj.trans h₂)) ∧
            w₁[i]'h₁ < w₂[i]'h₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil =>
      refine iff_of_false (fun h ↦ by cases h) ?_
      rintro (⟨_, hne⟩ | ⟨i, h₁, _⟩)
      · exact hne rfl
      · exact Nat.not_lt_zero i h₁
    | cons b l₂ => exact iff_of_true .nil (Or.inl ⟨List.nil_prefix, fun h ↦ by cases h⟩)
  | cons a l₁ ih =>
    cases w₂ with
    | nil =>
      refine iff_of_false (fun h ↦ by cases h) ?_
      rintro (⟨hp, _⟩ | ⟨i, _, h₂, _⟩)
      · simp at hp
      · exact Nat.not_lt_zero i h₂
    | cons b l₂ =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · cases h with
        | rel hab =>
          exact Or.inr ⟨0, Nat.succ_pos _, Nat.succ_pos _,
            fun j hj ↦ (Nat.not_lt_zero j hj).elim, hab⟩
        | cons hlex =>
          rcases ih.mp hlex with ⟨hp, hne⟩ | ⟨i, h₁, h₂, heq, hlt⟩
          · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, fun heq ↦ hne (List.cons.inj heq).2⟩
          · refine Or.inr ⟨i + 1, Nat.succ_lt_succ h₁, Nat.succ_lt_succ h₂, fun j hj ↦ ?_, hlt⟩
            cases j with
            | zero => rfl
            | succ k => exact heq k (Nat.lt_of_succ_lt_succ hj)
      · rcases h with ⟨hp, hne⟩ | ⟨i, h₁, h₂, heq, hlt⟩
        · obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
          exact .cons (ih.mpr (Or.inl ⟨hp', fun heq ↦ hne (congrArg (a :: ·) heq)⟩))
        · cases i with
          | zero => exact .rel hlt
          | succ k =>
            have hab : a = b := heq 0 (Nat.succ_pos k)
            subst hab
            exact .cons (ih.mpr (Or.inr ⟨k, Nat.lt_of_succ_lt_succ h₁, Nat.lt_of_succ_lt_succ h₂,
              fun j hj ↦ heq (j + 1) (Nat.succ_lt_succ hj), hlt⟩))

/-- Left concatenation preserves and reflects `List.Lex (· < ·)`. -/
theorem list_lex_append_left_iff (u w₁ w₂ : List S) :
    List.Lex (· < ·) (u ++ w₁) (u ++ w₂) ↔ List.Lex (· < ·) w₁ w₂ := by
  induction u with
  | nil => simp
  | cons a u ih => rw [List.cons_append, List.cons_append, List.lex_cons_iff, ih]

/-- For equal-length words $w_1, w_2$, right concatenation by $u$ preserves and reflects
`List.Lex (· < ·)`. -/
theorem list_lex_append_right_of_length_eq {w₁ w₂ u : List S} (hlen : w₁.length = w₂.length) :
    List.Lex (· < ·) (w₁ ++ u) (w₂ ++ u) ↔ List.Lex (· < ·) w₁ w₂ := by
  rw [← List.shortlex_iff_lex (by simp [hlen]), ← List.shortlex_iff_lex hlen,
    Monoid.shortlex_append_right_iff]

/-- If $u_1 <_{\mathrm{lex}} u_2$ and $u_1$ is not a prefix of $u_2$, then
$u_1 v_1 <_{\mathrm{lex}} u_2 v_2$ for arbitrary suffixes $v_1, v_2$. -/
theorem list_lex_append_of_not_prefix {u₁ u₂ : List S} (hlex : List.Lex (· < ·) u₁ u₂)
    (hnp : ¬ u₁ <+: u₂) (v₁ v₂ : List S) :
    List.Lex (· < ·) (u₁ ++ v₁) (u₂ ++ v₂) := by
  induction hlex with
  | nil => exact (hnp List.nil_prefix).elim
  | rel hab => exact .rel hab
  | cons _ ih => exact .cons (ih fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

/-- Equal-length words $u <_{\mathrm{lex}} w$ decompose at their first differing position as
$u = p x u_2$ and $w = p y w_2$ with $x < y$ and $|u_2| = |w_2|$. -/
theorem list_exists_eq_append_cons_of_lex_of_length_eq {u w : List S}
    (hlex : List.Lex (· < ·) u w) (hlen : u.length = w.length) :
    ∃ (p u₂ w₂ : List S) (x y : S),
      x < y ∧ u = p ++ x :: u₂ ∧ w = p ++ y :: w₂ ∧ u₂.length = w₂.length := by
  induction hlex with
  | nil => simp at hlen
  | @rel a l₁ b l₂ hab => exact ⟨[], l₁, l₂, a, b, hab, rfl, rfl, Nat.succ.inj hlen⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨p, u₂, w₂, x, y, hxy, rfl, rfl, hlen'⟩ := ih (Nat.succ.inj hlen)
    exact ⟨a :: p, u₂, w₂, x, y, hxy, rfl, rfl, hlen'⟩

end LexAndShortlex

/-- Over a finite linearly ordered alphabet $S$, the shortlex order `List.Shortlex (· < ·)` is a
well-ordering on `List S`. -/
theorem isWellOrder_shortlex {S : Type*} [Finite S] [LinearOrder S] :
    IsWellOrder (List S) (List.Shortlex (· < ·)) where
  wf := List.Shortlex.wf (Finite.wellFounded_of_trans_of_irrefl (· < ·))

/-! ### Regular language building blocks -/

lemma mem_kstar_singleton_char_iff {α : Type*} {w : List α} {a : α} :
    w ∈ (({[a]} : Language α)∗) ↔ ∀ c ∈ w, c = a := by
  rw [Language.mem_kstar]
  refine ⟨fun ⟨S, hw, hS⟩ c hc ↦ ?_, fun hw ↦ ?_⟩
  · subst hw; obtain ⟨y, hyS, hcy⟩ := List.mem_flatten.mp hc
    rw [Set.mem_singleton_iff.mp (hS y hyS)] at hcy
    exact List.mem_singleton.mp hcy
  · induction w with
    | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons c ws ih =>
      rw [hw c List.mem_cons_self]
      obtain ⟨S, rfl, hS⟩ := ih fun x hx ↦ hw x (List.mem_cons_of_mem c hx)
      exact ⟨[a] :: S, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ rfl) (hS y)⟩

lemma isRegular_singleton_char {α : Type*} (a : α) : ({[a]} : Language α).IsRegular := by
  have hmem (x y : List α) : x ∈ ({y} : Language α) ↔ x = y := Iff.rfl
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  refine (((Set.finite_singleton (0 : Language α)).insert 1).insert {[a]}).subset ?_
  rintro _ ⟨u, rfl⟩
  rcases u with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · exact Set.mem_insert _ _
  · by_cases hba : b = a
    · subst hba
      refine Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl ?_))
      ext v; simp [Language.mem_leftQuotient, Language.mem_one, hmem]
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
      ext v; simp [Language.mem_leftQuotient, Language.notMem_zero, hmem, hba]
  · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
    ext v; simp [Language.mem_leftQuotient, Language.notMem_zero, hmem]

lemma isRegular_kstar_singleton_char {α : Type*} (a : α) :
    (({[a]} : Language α)∗).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  let S : Language α := ({[a]} : Language α)∗
  refine ((Set.finite_singleton (0 : Language α)).insert S).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : ∀ c ∈ u, c = a
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    ext v
    simp only [Language.mem_leftQuotient, S, mem_kstar_singleton_char_iff, List.mem_append]
    exact ⟨fun h c hc ↦ h c (Or.inr hc), fun h c hc ↦ hc.elim (hu c) (h c)⟩
  · refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)
    ext v
    simp only [Language.mem_leftQuotient, mem_kstar_singleton_char_iff, List.mem_append,
      Language.notMem_zero, iff_false]
    exact fun h ↦ hu fun c hc ↦ h c (Or.inl hc)

lemma isRegular_mul {α : Type*} {L₁ L₂ : Language α}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (L₁ * L₂).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  let R₁ := Set.range L₁.leftQuotient; let R₂ := Set.range L₂.leftQuotient
  have := h₁.finite_range_leftQuotient.to_subtype
  have := h₂.finite_range_leftQuotient.fintype
  let tail : Set R₂ → Language α := fun s ↦ {v | ∃ b ∈ s, v ∈ b.1}
  let Φ : R₁ × Set R₂ → Language α := fun p ↦ p.1.1 * L₂ + tail p.2
  refine (Set.finite_range Φ).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨(⟨L₁.leftQuotient u, ⟨u, rfl⟩⟩,
    {b | ∃ x ∈ L₁, ∃ a', u = x ++ a' ∧ b.1 = L₂.leftQuotient a'}), ?_⟩
  ext v
  have htail (s : Set R₂) : v ∈ tail s ↔ ∃ b ∈ s, v ∈ b.1 := Iff.rfl
  have hb_mem (b : R₂) :
      b ∈ ({b : R₂ | ∃ x ∈ L₁, ∃ a', u = x ++ a' ∧ b.1 = L₂.leftQuotient a'} : Set R₂) ↔
        ∃ x ∈ L₁, ∃ a', u = x ++ a' ∧ b.1 = L₂.leftQuotient a' := Iff.rfl
  simp only [Φ, Language.mem_add, Language.mem_mul, Language.mem_leftQuotient, htail, hb_mem,
    List.append_eq_append_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨c, hc, y, hy, rfl⟩ | ⟨b, ⟨x, hx, a', rfl, hb⟩, hvb⟩)
    · exact ⟨u ++ c, hc, y, hy, Or.inr ⟨c, rfl, rfl⟩⟩
    · rw [hb, Language.mem_leftQuotient] at hvb
      exact ⟨x, hx, a' ++ v, hvb, Or.inl ⟨a', rfl, rfl⟩⟩
  · rintro ⟨x, hx, y, hy, (⟨a', rfl, rfl⟩ | ⟨c, rfl, rfl⟩)⟩
    · exact Or.inr ⟨⟨L₂.leftQuotient a', ⟨a', rfl⟩⟩, ⟨x, hx, a', rfl, rfl⟩, hy⟩
    · exact Or.inl ⟨c, hx, y, hy, rfl⟩

end Papers.arxiv_2607_14036

end
