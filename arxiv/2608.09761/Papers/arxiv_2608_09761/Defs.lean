module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Nidhögg, "Certified Split Windows
   for Parallel Lexing: Recovering Boundaries Where No Byte Certifies", arXiv:2608.09761,
   https://arxiv.org/abs/2608.09761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Maximal-Munch Semantics, and the Cloud Model

This module formalizes Sections 2 and 3 of Nicklas Nidhögg, *Certified Split Windows for Parallel
Lexing: Recovering Boundaries Where No Byte Certifies* (`arXiv:2608.09761`).

## Main definitions

- `IsNonNullable`, `IsReachable`, `IsCoaccessible`, `IsLive`, `LiveState`, `IsReentrant`: the live
  subautomaton $A^+$ of a `DFA` and re-entrancy of the initial state `M.start`.
- `IsLongestAcceptingPrefix`, `IsMaximalMunchTokenization`, `IsCompletelyTokenizable`,
  `coveringTokenStart`, `ContainsAt`: maximal-munch tokenization semantics.
- `IsCertifiedSplitWindow` (Definition 1, `def:window`) and `IsWitnessedWindow`
  (Definition 2, `def:witnessed`).
- `Origin`, `Cloud`, `initCloud`, `directOrigin`, `cloudStep`, `runCloudFrom`, `runCloud`,
  `ModelCertifies`, `ModelAdmitsWindow`: the conservative acceptance-gated cloud model.

## Main results

- `isReentrant_iff_nonempty_live_cycle`: equivalence of edge-based and path-based re-entrancy.
- `isMaximalMunchTokenization_unique`: uniqueness of maximal-munch tokenizations for non-nullable
  DFAs.
- `exists_covering_span`: every position in a completely tokenizable input lies in a unique
  maximal-munch token whose prefixes remain in live states.
- `certifiedSplitWindow_parallel_cut`: Section 8 boundary-to-cut corollary showing that scanning
  from the recovered origin reproduces the exact suffix of the serial token stream.
- `allLive_runCloud`, `origin_lt_length_of_mem_runCloud`,
  `not_mem_runCloud_start_offset_of_not_isReentrant`: basic structural invariants of reachable
  clouds.
-/

public section

namespace Papers.arxiv_2608_09761

universe u v

/-! ### Live subautomaton $A^+$ and re-entrancy -/

section LiveAutomaton

variable {α : Type u} {σ : Type v}

/-- A DFA is *non-nullable* when no token matches the empty string, i.e., its initial state is not
accepting (`[] ∉ M.accepts`). -/
def IsNonNullable (M : DFA α σ) : Prop :=
  M.start ∉ M.accept

/-- A state `q` is *reachable* in `M` when some finite input reaches `q` from `M.start`. -/
def IsReachable (M : DFA α σ) (q : σ) : Prop :=
  ∃ w : List α, M.eval w = q

/-- A state `q` is *co-accessible* in `M` when some finite continuation from `q` reaches an
accepting state. -/
def IsCoaccessible (M : DFA α σ) (q : σ) : Prop :=
  ∃ w : List α, M.evalFrom q w ∈ M.accept

/-- A state `q` is *live* (belongs to $A^+$) when it is both reachable from `M.start` and
co-accessible to `M.accept`. -/
def IsLive (M : DFA α σ) (q : σ) : Prop :=
  IsReachable M q ∧ IsCoaccessible M q

/-- The subtype of live states $Q^+$ of a DFA `M`. -/
abbrev LiveState (M : DFA α σ) : Type v :=
  { q : σ // IsLive M q }

/-- The initial state `M.start` is *re-entrant* in $A^+$ when some live transition of $A^+$
targets `M.start`. -/
def IsReentrant (M : DFA α σ) : Prop :=
  ∃ q : σ, ∃ b : α, IsLive M q ∧ IsLive M M.start ∧ M.step q b = M.start

/-- Non-nullability is equivalent to the initial state not being accepting. -/
theorem isNonNullable_iff (M : DFA α σ) : IsNonNullable M ↔ M.start ∉ M.accept :=
  Iff.rfl

/-- Characterization of `IsReachable`. -/
theorem isReachable_iff {M : DFA α σ} {q : σ} :
    IsReachable M q ↔ ∃ w : List α, M.eval w = q :=
  Iff.rfl

/-- Characterization of `IsCoaccessible`. -/
theorem isCoaccessible_iff {M : DFA α σ} {q : σ} :
    IsCoaccessible M q ↔ ∃ w : List α, M.evalFrom q w ∈ M.accept :=
  Iff.rfl

/-- Characterization of `IsLive`. -/
theorem isLive_iff {M : DFA α σ} {q : σ} :
    IsLive M q ↔ IsReachable M q ∧ IsCoaccessible M q :=
  Iff.rfl

/-- Characterization of `IsReentrant`. -/
theorem isReentrant_iff (M : DFA α σ) :
    IsReentrant M ↔ ∃ q : σ, ∃ b : α, IsLive M q ∧ IsLive M M.start ∧ M.step q b = M.start :=
  Iff.rfl

/-- Non-nullability is equivalent to the empty word not being accepted. -/
theorem isNonNullable_iff_nil_not_mem (M : DFA α σ) :
    IsNonNullable M ↔ [] ∉ M.accepts := by
  simp [IsNonNullable, DFA.mem_accepts]

/-- The initial state is always reachable. -/
@[simp]
theorem isReachable_start (M : DFA α σ) : IsReachable M M.start :=
  ⟨[], rfl⟩

/-- Any transition from a reachable state yields a reachable state. -/
theorem isReachable_step {M : DFA α σ} {q : σ} (hq : IsReachable M q) (b : α) :
    IsReachable M (M.step q b) := by
  rcases hq with ⟨w, rfl⟩
  exact ⟨w ++ [b], by simp⟩

/-- Running any word from a reachable state yields a reachable state. -/
theorem isReachable_evalFrom {M : DFA α σ} {q : σ} (hq : IsReachable M q) (u : List α) :
    IsReachable M (M.evalFrom q u) := by
  rcases hq with ⟨w, rfl⟩
  exact ⟨w ++ u, by simp [DFA.eval, DFA.evalFrom_of_append]⟩

/-- Any accepting state is co-accessible via the empty word. -/
theorem isCoaccessible_of_mem_accept {M : DFA α σ} {q : σ} (hq : q ∈ M.accept) :
    IsCoaccessible M q :=
  ⟨[], hq⟩

/-- If `M.step q b` is co-accessible, then `q` is co-accessible. -/
theorem isCoaccessible_of_step {M : DFA α σ} {q : σ} {b : α}
    (h : IsCoaccessible M (M.step q b)) : IsCoaccessible M q := by
  rcases h with ⟨w, hw⟩
  exact ⟨b :: w, by simpa using hw⟩

/-- If `M.evalFrom q u` is co-accessible, then `q` is co-accessible. -/
theorem isCoaccessible_of_evalFrom {M : DFA α σ} {q : σ} {u : List α}
    (h : IsCoaccessible M (M.evalFrom q u)) : IsCoaccessible M q := by
  rcases h with ⟨w, hw⟩
  exact ⟨u ++ w, by simpa [DFA.evalFrom_of_append] using hw⟩

/-- A reachable state with a live-target transition is itself live (Section 6 quantifier
equivalence). -/
theorem isLive_of_isReachable_step_isLive {M : DFA α σ} {q : σ} {b : α}
    (hreach : IsReachable M q) (hstep : IsLive M (M.step q b)) : IsLive M q :=
  ⟨hreach, isCoaccessible_of_step hstep.2⟩

/-- Every prefix state of an accepted word is live. -/
theorem isLive_eval_prefix_of_accepts {M : DFA α σ} {u v : List α}
    (hacc : u ++ v ∈ M.accepts) : IsLive M (M.eval u) := by
  refine ⟨⟨u, rfl⟩, ⟨v, ?_⟩⟩
  rw [DFA.mem_accepts] at hacc
  simpa [DFA.eval, DFA.evalFrom_of_append] using hacc

/-- If any state is live, then `M.start` is live. -/
theorem isLive_start_of_isLive {M : DFA α σ} {q : σ} (hq : IsLive M q) :
    IsLive M M.start := by
  rcases hq with ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
  refine ⟨isReachable_start M, ⟨u ++ v, ?_⟩⟩
  simpa [DFA.eval, DFA.evalFrom_of_append] using hv

/-- The initial state is live if and only if the DFA accepts at least one word. -/
theorem isLive_start_iff (M : DFA α σ) :
    IsLive M M.start ↔ ∃ w : List α, w ∈ M.accepts := by
  constructor
  · rintro ⟨_, ⟨w, hw⟩⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨isReachable_start M, ⟨w, hw⟩⟩

/-- When `M.start` is live, there exists a live accepting state. -/
theorem exists_live_accepting_of_isLive_start {M : DFA α σ} (h : IsLive M M.start) :
    ∃ q : σ, IsLive M q ∧ q ∈ M.accept := by
  rcases h.2 with ⟨w, hw⟩
  exact ⟨M.eval w, ⟨⟨w, rfl⟩, isCoaccessible_of_mem_accept hw⟩, hw⟩

/-- Re-entrancy via an entering live edge in $A^+$ is equivalent to existence of a non-empty live
path returning to `M.start`. -/
theorem isReentrant_iff_nonempty_live_cycle (M : DFA α σ) :
    IsReentrant M ↔
      ∃ w : List α, w ≠ [] ∧ M.eval w = M.start ∧ IsLive M M.start := by
  constructor
  · rintro ⟨q, b, ⟨⟨u, rfl⟩, _⟩, hstart, hstep⟩
    refine ⟨u ++ [b], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, hstart⟩
    simpa [DFA.eval_append_singleton] using hstep
  · rintro ⟨w, hne, heval, hstart⟩
    cases w using List.reverseRecOn with
    | nil => exact absurd rfl hne
    | append_singleton u b =>
      rw [DFA.eval_append_singleton] at heval
      refine ⟨M.eval u, b, ?_, hstart, heval⟩
      exact isLive_of_isReachable_step_isLive ⟨u, rfl⟩ (heval ▸ hstart)

end LiveAutomaton

/-! ### Maximal-munch tokenization and certified split windows -/

section MaximalMunch

variable {α : Type u} {σ : Type v}

/-- `tok` is a longest accepting prefix of `s` under `M`. -/
def IsLongestAcceptingPrefix (M : DFA α σ) (s tok : List α) : Prop :=
  tok <+: s ∧ tok ∈ M.accepts ∧ ∀ u : List α, u <+: s → u ∈ M.accepts → u.length ≤ tok.length

/-- Inductive specification of maximal-munch tokenization: `ts` is a sequence of longest accepting
prefixes consuming `x` completely. -/
inductive IsMaximalMunchTokenization (M : DFA α σ) : List α → List (List α) → Prop
  | nil : IsMaximalMunchTokenization M [] []
  | cons {tok rest : List α} {ts : List (List α)}
      (hmax : IsLongestAcceptingPrefix M (tok ++ rest) tok)
      (htail : IsMaximalMunchTokenization M rest ts) :
      IsMaximalMunchTokenization M (tok ++ rest) (tok :: ts)

/-- An input word `x` is *completely tokenizable* under `M` when maximal munch consumes `x`
exactly. -/
def IsCompletelyTokenizable (M : DFA α σ) (x : List α) : Prop :=
  ∃ ts : List (List α), IsMaximalMunchTokenization M x ts

/-- Starting byte offset in `ts.flatten` of the token covering byte offset `i`. -/
@[expose]
def coveringTokenStart : List (List α) → ℕ → ℕ
  | [], _ => 0
  | t :: ts, i => if i < t.length then 0 else t.length + coveringTokenStart ts (i - t.length)

/-- Word `x` contains window `W` starting at byte offset `t`. -/
def ContainsAt (x W : List α) (t : ℕ) : Prop :=
  t + W.length ≤ x.length ∧ x.extract t (t + W.length) = W

/-- **Definition 1 (`def:window`, Certified split window)**: `W` has length $k \ge 1$,
$o \in \{0, \dots, k - 1\}$, and for every completely tokenizable input `x` containing `W` at
offset `t`, the token of the maximal-munch tokenization of `x` covering byte offset `t + k - 1`
begins at `t + o`. -/
def IsCertifiedSplitWindow (M : DFA α σ) (W : List α) (o : ℕ) : Prop :=
  W ≠ [] ∧ o < W.length ∧
    ∀ (x : List α) (ts : List (List α)) (t : ℕ),
      IsMaximalMunchTokenization M x ts →
      ContainsAt x W t →
      coveringTokenStart ts (t + W.length - 1) = t + o

/-- **Definition 2 (`def:witnessed`, Witnessed window)**: a certified split window `(W, o)` that
occurs in at least one completely tokenizable input. -/
def IsWitnessedWindow (M : DFA α σ) (W : List α) (o : ℕ) : Prop :=
  IsCertifiedSplitWindow M W o ∧
    ∃ (x : List α) (t : ℕ), IsCompletelyTokenizable M x ∧ ContainsAt x W t

/-- Characterization of `IsLongestAcceptingPrefix`. -/
theorem isLongestAcceptingPrefix_iff {M : DFA α σ} {s tok : List α} :
    IsLongestAcceptingPrefix M s tok ↔
      tok <+: s ∧ tok ∈ M.accepts ∧
        ∀ u : List α, u <+: s → u ∈ M.accepts → u.length ≤ tok.length := by
  rfl

/-- Characterization of `IsCompletelyTokenizable`. -/
theorem isCompletelyTokenizable_iff {M : DFA α σ} {x : List α} :
    IsCompletelyTokenizable M x ↔ ∃ ts : List (List α), IsMaximalMunchTokenization M x ts := by
  rfl

/-- Characterization of `ContainsAt`. -/
theorem containsAt_iff {x W : List α} {t : ℕ} :
    ContainsAt x W t ↔ t + W.length ≤ x.length ∧ x.extract t (t + W.length) = W := by
  rfl

/-- Length bound implied by `ContainsAt`. -/
theorem ContainsAt.length_le {x W : List α} {t : ℕ} (h : ContainsAt x W t) :
    t + W.length ≤ x.length :=
  h.1

/-- Characterization of `IsCertifiedSplitWindow`. -/
theorem isCertifiedSplitWindow_iff {M : DFA α σ} {W : List α} {o : ℕ} :
    IsCertifiedSplitWindow M W o ↔
      W ≠ [] ∧ o < W.length ∧
        ∀ (x : List α) (ts : List (List α)) (t : ℕ),
          IsMaximalMunchTokenization M x ts →
          ContainsAt x W t →
          coveringTokenStart ts (t + W.length - 1) = t + o := by
  rfl

/-- Characterization of `IsWitnessedWindow`. -/
theorem isWitnessedWindow_iff {M : DFA α σ} {W : List α} {o : ℕ} :
    IsWitnessedWindow M W o ↔
      IsCertifiedSplitWindow M W o ∧
        ∃ (x : List α) (t : ℕ), IsCompletelyTokenizable M x ∧ ContainsAt x W t := by
  rfl

/-- `ContainsAt x W t` is equivalent to decomposing `x = pre ++ W ++ suf` with
`pre.length = t`. -/
theorem containsAt_iff_exists_append {x W : List α} {t : ℕ} :
    ContainsAt x W t ↔ ∃ pre suf : List α, x = pre ++ W ++ suf ∧ pre.length = t := by
  constructor
  · rintro ⟨hle, hextr⟩
    refine ⟨x.take t, x.drop (t + W.length), ?_, ?_⟩
    · have h1 : x.extract t (t + W.length) = (x.drop t).take W.length := by
        rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
      rw [h1] at hextr
      calc
        x = x.take t ++ x.drop t := (List.take_append_drop t x).symm
        _ = x.take t ++ ((x.drop t).take W.length ++ (x.drop t).drop W.length) := by
              congr 1
              exact (List.take_append_drop W.length (x.drop t)).symm
        _ = x.take t ++ W ++ x.drop (t + W.length) := by
              rw [hextr, List.drop_drop, List.append_assoc, Nat.add_comm]
    · exact List.length_take_of_le (Nat.le_trans (Nat.le_add_right t W.length) hle)
  · rintro ⟨pre, suf, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    simp [List.append_assoc]

/-- The byte at offset `t + j` inside an occurrence of `W` at offset `t` equals `W[j]`. -/
theorem getElem_of_containsAt {x W : List α} {t j : ℕ}
    (h : ContainsAt x W t) (hj : j < W.length) :
    x[t + j]'(by have := h.1; omega) = W[j] := by
  rcases containsAt_iff_exists_append.mp h with ⟨pre, suf, rfl, rfl⟩
  simp [List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_left hj]

/-- Extracting a prefix of `W` from `x` at offset `t` yields `W.take j`. -/
theorem extract_of_containsAt {x W : List α} {t j : ℕ}
    (h : ContainsAt x W t) (hj : j ≤ W.length) :
    x.extract t (t + j) = W.take j := by
  rcases containsAt_iff_exists_append.mp h with ⟨pre, suf, rfl, rfl⟩
  rw [List.extract_eq_take_drop, List.append_assoc, List.drop_left]
  simp only [Nat.add_sub_cancel_left]
  rw [List.take_append_of_le_length hj]

/-- Any two longest accepting prefixes of the same word are equal. -/
theorem isLongestAcceptingPrefix_unique {M : DFA α σ} {s tok₁ tok₂ : List α}
    (h₁ : IsLongestAcceptingPrefix M s tok₁) (h₂ : IsLongestAcceptingPrefix M s tok₂) :
    tok₁ = tok₂ := by
  have hlen : tok₁.length = tok₂.length :=
    Nat.le_antisymm (h₂.2.2 tok₁ h₁.1 h₁.2.1) (h₁.2.2 tok₂ h₂.1 h₂.2.1)
  rcases h₁.1 with ⟨r₁, hr₁⟩
  rcases h₂.1 with ⟨r₂, hr₂⟩
  have ht₁ : s.take tok₁.length = tok₁ := by rw [← hr₁]; exact List.take_left
  have ht₂ : s.take tok₂.length = tok₂ := by rw [← hr₂]; exact List.take_left
  rw [← ht₁, ← ht₂, hlen]

/-- Any accepted word of a non-nullable DFA is non-empty. -/
theorem ne_nil_of_mem_accepts {M : DFA α σ} (hnn : IsNonNullable M) {w : List α}
    (hw : w ∈ M.accepts) : w ≠ [] := by
  intro hnil
  subst hnil
  exact hnn hw

/-- A single accepted word forms its own maximal-munch tokenization. -/
theorem isMaximalMunchTokenization_singleton {M : DFA α σ} {w : List α}
    (hw : w ∈ M.accepts) : IsMaximalMunchTokenization M w [w] := by
  have hmax : IsLongestAcceptingPrefix M (w ++ []) w := by
    refine ⟨⟨[], rfl⟩, hw, fun u hu _ ↦ ?_⟩
    simpa using hu.length_le
  simpa using IsMaximalMunchTokenization.cons hmax IsMaximalMunchTokenization.nil

/-- Sufficient condition for `IsLongestAcceptingPrefix M (tok ++ rest) tok` by ruling out strictly
longer accepting prefixes. -/
theorem isLongestAcceptingPrefix_of_take_not_mem {M : DFA α σ} {tok rest : List α}
    (hacc : tok ∈ M.accepts)
    (hno : ∀ n : ℕ, tok.length < n → n ≤ (tok ++ rest).length →
      (tok ++ rest).take n ∉ M.accepts) :
    IsLongestAcceptingPrefix M (tok ++ rest) tok := by
  refine ⟨⟨rest, rfl⟩, hacc, fun u hu huacc ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hle : u.length ≤ (tok ++ rest).length := hu.length_le
  rcases hu with ⟨r, hr⟩
  have htake : (tok ++ rest).take u.length = u := by rw [← hr]; exact List.take_left
  exact hno u.length hgt hle (htake.symm ▸ huacc)

/-- `coveringTokenStart` on an empty token list is `0`. -/
@[simp]
theorem coveringTokenStart_nil (i : ℕ) : coveringTokenStart ([] : List (List α)) i = 0 := by
  rfl

/-- If `i` lies strictly inside the first token `t`, its covering token starts at `0`. -/
theorem coveringTokenStart_cons_of_lt (t : List α) (ts : List (List α)) {i : ℕ}
    (hi : i < t.length) : coveringTokenStart (t :: ts) i = 0 := by
  simp [coveringTokenStart, hi]

/-- If `i` is at or past the end of the first token `t`, `coveringTokenStart` shifts by
`t.length`. -/
theorem coveringTokenStart_cons_of_le (t : List α) (ts : List (List α)) {i : ℕ}
    (hi : t.length ≤ i) :
    coveringTokenStart (t :: ts) i = t.length + coveringTokenStart ts (i - t.length) := by
  have hnotlt : ¬ i < t.length := Nat.not_lt.mpr hi
  simp [coveringTokenStart, hnotlt]

/-- `coveringTokenStart` shifts additively past any prefix token list `l₁` whose flattened length
does not exceed `k`. -/
theorem coveringTokenStart_append (l₁ l₂ : List (List α)) (k : ℕ)
    (hk : l₁.flatten.length ≤ k) :
    coveringTokenStart (l₁ ++ l₂) k =
      l₁.flatten.length + coveringTokenStart l₂ (k - l₁.flatten.length) := by
  induction l₁ generalizing k with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, coveringTokenStart, List.flatten_cons, List.length_append] at hk ⊢
    have hnotlt : ¬ k < a.length := by omega
    simp only [hnotlt, ↓reduceIte]
    have hsub : k - a.length - l₁.flatten.length = k - (a.length + l₁.flatten.length) := by omega
    rw [ih (k - a.length) (by omega), hsub]
    omega

/-- The tokens of a maximal-munch tokenization concatenate back to the input word. -/
theorem IsMaximalMunchTokenization.flatten_eq {M : DFA α σ} {x : List α} {ts : List (List α)}
    (h : IsMaximalMunchTokenization M x ts) : ts.flatten = x := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Every token in a maximal-munch tokenization is accepted by `M`. -/
theorem IsMaximalMunchTokenization.mem_accepts {M : DFA α σ} {x : List α} {ts : List (List α)}
    (h : IsMaximalMunchTokenization M x ts) {t : List α} (ht : t ∈ ts) :
    t ∈ M.accepts := by
  induction h with
  | nil => simp at ht
  | cons hmax _ ih =>
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hmax.2.1
    · exact ih ht'

/-- For a non-nullable DFA, every token in a maximal-munch tokenization is non-empty. -/
theorem IsMaximalMunchTokenization.ne_nil_of_mem {M : DFA α σ} (hnn : IsNonNullable M)
    {x : List α} {ts : List (List α)} (h : IsMaximalMunchTokenization M x ts)
    {t : List α} (ht : t ∈ ts) : t ≠ [] :=
  ne_nil_of_mem_accepts hnn (h.mem_accepts ht)

/-- For a non-nullable DFA, the empty input has only the empty maximal-munch tokenization. -/
theorem isMaximalMunchTokenization_nil_iff {M : DFA α σ} (hnn : IsNonNullable M)
    {ts : List (List α)} :
    IsMaximalMunchTokenization M [] ts ↔ ts = [] := by
  constructor
  · intro h
    generalize hx : ([] : List α) = x at h
    cases h with
    | nil => rfl
    | @cons tok rest _ hmax _ =>
      have hne := ne_nil_of_mem_accepts hnn hmax.2.1
      have : tok = [] := (List.append_eq_nil_iff.mp hx.symm).1
      exact absurd this hne
  · rintro rfl
    exact IsMaximalMunchTokenization.nil

/-- For a non-nullable DFA, maximal-munch tokenization is unique. -/
theorem isMaximalMunchTokenization_unique {M : DFA α σ} (hnn : IsNonNullable M)
    {x : List α} {ts₁ ts₂ : List (List α)}
    (h₁ : IsMaximalMunchTokenization M x ts₁) (h₂ : IsMaximalMunchTokenization M x ts₂) :
    ts₁ = ts₂ := by
  induction h₁ generalizing ts₂ with
  | nil =>
    exact ((isMaximalMunchTokenization_nil_iff hnn).mp h₂).symm
  | @cons tok₁ rest₁ ts₁' hmax₁ htail₁ ih =>
    generalize hx : tok₁ ++ rest₁ = y at h₂
    cases h₂ with
    | nil =>
      have hne := ne_nil_of_mem_accepts hnn hmax₁.2.1
      exact absurd (List.append_eq_nil_iff.mp hx).1 hne
    | @cons tok₂ rest₂ ts₂' hmax₂ htail₂ =>
      have hmax₂' : IsLongestAcceptingPrefix M (tok₁ ++ rest₁) tok₂ := hx ▸ hmax₂
      have htok : tok₁ = tok₂ := isLongestAcceptingPrefix_unique hmax₁ hmax₂'
      subst htok
      have hrest : rest₁ = rest₂ := List.append_cancel_left hx
      subst hrest
      exact congrArg (tok₁ :: ·) (ih htail₂)

/-- If a non-empty word is completely tokenizable, `M.start` is live. -/
theorem isLive_start_of_isMaximalMunchTokenization_ne_nil {M : DFA α σ} {x : List α}
    {ts : List (List α)} (h : IsMaximalMunchTokenization M x ts) (hne : x ≠ []) :
    IsLive M M.start := by
  cases h with
  | nil => exact absurd rfl hne
  | cons hmax _ => exact (isLive_start_iff M).mpr ⟨_, hmax.2.1⟩

/-- Every byte position `i < x.length` in a maximal-munch tokenization lies in a token spanning
`[s, e)` with `s = coveringTokenStart ts i`, `s ≤ i < e ≤ x.length`, and `x.extract s e` accepted
by `M`. Moreover, any position `k` with `s ≤ k < e` has the same `coveringTokenStart`, while if
`e < x.length` then `coveringTokenStart ts e = e`. -/
theorem exists_covering_span {M : DFA α σ} (hnn : IsNonNullable M)
    {x : List α} {ts : List (List α)} (h : IsMaximalMunchTokenization M x ts)
    {i : ℕ} (hi : i < x.length) :
    ∃ e : ℕ,
      let s := coveringTokenStart ts i
      s ≤ i ∧ i < e ∧ e ≤ x.length ∧
      x.extract s e ∈ M.accepts ∧
      (∀ k : ℕ, s ≤ k → k < e → coveringTokenStart ts k = s) ∧
      (e < x.length → coveringTokenStart ts e = e) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons tok rest ts' hmax htail ih =>
    have htok_ne : tok ≠ [] := ne_nil_of_mem_accepts hnn hmax.2.1
    have htok_pos : 0 < tok.length := List.length_pos_of_ne_nil htok_ne
    by_cases hlt : i < tok.length
    · refine ⟨tok.length, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [coveringTokenStart, hlt]
      · simp [hlt]
      · simp
      · simp only [coveringTokenStart, hlt, ↓reduceIte]
        rw [List.extract_eq_take_drop]
        simpa using hmax.2.1
      · intro k _ hk
        simp [coveringTokenStart, hlt, hk]
      · intro hrest_lt
        simp only [coveringTokenStart, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
        have hrest_pos : 0 < rest.length := by
          simp only [List.length_append] at hrest_lt
          omega
        cases htail with
        | nil => simp at hrest_pos
        | @cons tok' rest' ts'' hmax' _ =>
          have htok'_pos : 0 < tok'.length :=
            List.length_pos_of_ne_nil (ne_nil_of_mem_accepts hnn hmax'.2.1)
          simp [coveringTokenStart, htok'_pos]
    · have hi' : i - tok.length < rest.length := by
        simp only [List.length_append] at hi
        omega
      obtain ⟨e', hs', hlt', he', hacc', hconst', hnext'⟩ := ih hi'
      refine ⟨tok.length + e', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [coveringTokenStart, hlt, ↓reduceIte]
        omega
      · omega
      · rw [List.length_append]
        omega
      · simp only [coveringTokenStart, hlt, ↓reduceIte]
        rw [List.extract_eq_take_drop, Nat.add_sub_add_left, List.drop_append]
        have hdrop_tok : tok.drop (tok.length + coveringTokenStart ts' (i - tok.length)) = [] :=
          List.drop_eq_nil_of_le (Nat.le_add_right _ _)
        rw [hdrop_tok, List.nil_append, Nat.add_sub_cancel_left]
        simpa [List.extract_eq_take_drop] using hacc'
      · intro k hk1 hk2
        simp only [coveringTokenStart, hlt, ↓reduceIte] at hk1 ⊢
        have hk_not_lt : ¬ k < tok.length := by omega
        simp only [hk_not_lt, ↓reduceIte]
        have hk_eq := hconst' (k - tok.length) (by omega) (by omega)
        omega
      · intro he_lt
        have he_not_lt : ¬ tok.length + e' < tok.length := by omega
        simp only [coveringTokenStart, he_not_lt, ↓reduceIte, Nat.add_sub_cancel_left]
        have he'_lt : e' < rest.length := by
          simp only [List.length_append] at he_lt
          omega
        rw [hnext' he'_lt]

/-- Dropping up to any token start `s = coveringTokenStart ts i` preserves maximal-munch
tokenizability and produces the exact suffix of the serial token stream (Section 8 parallel-cut
composition). -/
theorem exists_suffix_tokenization_of_coveringTokenStart {M : DFA α σ}
    {x : List α} {ts : List (List α)} (h : IsMaximalMunchTokenization M x ts)
    {i : ℕ} (hi : i < x.length) :
    ∃ ts₁ ts₂ : List (List α),
      ts = ts₁ ++ ts₂ ∧
      ts₁.flatten.length = coveringTokenStart ts i ∧
      IsMaximalMunchTokenization M (x.drop (coveringTokenStart ts i)) ts₂ := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons tok rest ts' hmax htail ih =>
    by_cases hlt : i < tok.length
    · refine ⟨[], tok :: ts', rfl, ?_, ?_⟩
      · simp [coveringTokenStart, hlt]
      · simpa [coveringTokenStart, hlt] using IsMaximalMunchTokenization.cons hmax htail
    · have hi' : i - tok.length < rest.length := by
        simp only [List.length_append] at hi
        omega
      obtain ⟨ts₁, ts₂, hts', hlen, hdrop⟩ := ih hi'
      refine ⟨tok :: ts₁, ts₂, by simp [hts'], ?_, ?_⟩
      · simp [coveringTokenStart, hlt, hlen]
      · simp only [coveringTokenStart, hlt, ↓reduceIte]
        rw [List.drop_append,
          List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left]
        exact hdrop

/-- **Section 8 corollary (From a boundary to a parallel cut)**: at any occurrence of a certified
split window `(W, o)` at offset `t` in a completely tokenizable input `x`, scanning `x.drop (t + o)`
from `M.start` produces the exact suffix of the serial maximal-munch token stream starting at
boundary `t + o`. -/
theorem certifiedSplitWindow_parallel_cut {M : DFA α σ}
    {W : List α} {o : ℕ} (hcert : IsCertifiedSplitWindow M W o)
    {x : List α} {ts : List (List α)} {t : ℕ}
    (htok : IsMaximalMunchTokenization M x ts) (hocc : ContainsAt x W t) :
    ∃ ts₁ ts₂ : List (List α),
      ts = ts₁ ++ ts₂ ∧
      ts₁.flatten.length = t + o ∧
      IsMaximalMunchTokenization M (x.drop (t + o)) ts₂ := by
  have hWpos : 0 < W.length := List.length_pos_of_ne_nil hcert.1
  have hi : t + W.length - 1 < x.length := by
    have := hocc.1
    omega
  have hstart := hcert.2.2 x ts t htok hocc
  rw [← hstart]
  exact exists_suffix_tokenization_of_coveringTokenStart htok hi

end MaximalMunch

/-! ### Executable maximal-munch scanner (for decidable acceptance) -/

section ComputableScanner

variable {α : Type u} {σ : Type v}

/-- Compute the length of the longest accepting prefix of `s` from state `q`, given current
position `pos` and last accepting length `best`. -/
private def longestAcceptingLenAux (M : DFA α σ) [DecidablePred (· ∈ M.accept)] :
    σ → List α → ℕ → Option ℕ → Option ℕ
  | _, [], _, best => best
  | q, a :: rest, pos, best =>
    let q' := M.step q a
    let best' := if q' ∈ M.accept then some (pos + 1) else best
    longestAcceptingLenAux M q' rest (pos + 1) best'

private theorem longestAcceptingLenAux_spec (M : DFA α σ) [DecidablePred (· ∈ M.accept)]
    (q : σ) (s : List α) (pos : ℕ) (best : Option ℕ)
    (hbest : ∀ m, best = some m → m ≤ pos) :
    (∀ m, longestAcceptingLenAux M q s pos best = some m →
      (best = some m ∧ ∀ k, 1 ≤ k → k ≤ s.length → M.evalFrom q (s.take k) ∉ M.accept) ∨
      (pos < m ∧ m ≤ pos + s.length ∧
        M.evalFrom q (s.take (m - pos)) ∈ M.accept ∧
        ∀ k, m - pos < k → k ≤ s.length → M.evalFrom q (s.take k) ∉ M.accept)) ∧
    (longestAcceptingLenAux M q s pos best = none →
      best = none ∧ ∀ k, 1 ≤ k → k ≤ s.length → M.evalFrom q (s.take k) ∉ M.accept) := by
  induction s generalizing q pos best with
  | nil =>
    constructor
    · intro m hm
      left
      exact ⟨hm, fun k hk1 hk2 ↦ by simp at hk2; omega⟩
    · intro hm
      exact ⟨hm, fun k hk1 hk2 ↦ by simp at hk2; omega⟩
  | cons a rest ih =>
    simp only [longestAcceptingLenAux]
    set q' := M.step q a
    set best' : Option ℕ := if q' ∈ M.accept then some (pos + 1) else best
    have hbest' : ∀ m, best' = some m → m ≤ pos + 1 := by
      intro m hm
      by_cases hq' : q' ∈ M.accept
      · simp only [best', hq', ↓reduceIte, Option.some.injEq] at hm
        omega
      · simp only [best', hq', ↓reduceIte] at hm
        exact Nat.le_succ_of_le (hbest m hm)
    obtain ⟨ih_some, ih_none⟩ := ih q' (pos + 1) best' hbest'
    constructor
    · intro m hm
      rcases ih_some m hm with ⟨hb', hno⟩ | ⟨hgt, hle, hacc, hno⟩
      · by_cases hq' : q' ∈ M.accept
        · simp only [best', hq', ↓reduceIte, Option.some.injEq] at hb'
          subst hb'
          right
          refine ⟨by omega, by simp, ?_, ?_⟩
          · simpa [q'] using hq'
          · intro k hk1 hk2
            have hk_eq : k = (k - 1) + 1 := by omega
            rw [hk_eq, List.take_succ_cons, DFA.evalFrom_cons]
            exact hno (k - 1) (by omega) (by simp at hk2; omega)
        · simp only [best', hq', ↓reduceIte] at hb'
          left
          refine ⟨hb', fun k hk1 hk2 ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hk_gt
          · simpa [q'] using hq'
          · have hk_eq : k = (k - 1) + 1 := by omega
            rw [hk_eq, List.take_succ_cons, DFA.evalFrom_cons]
            exact hno (k - 1) (by omega) (by simp at hk2; omega)
      · right
        refine ⟨by omega, by simp; omega, ?_, ?_⟩
        · have hsub : m - pos = (m - (pos + 1)) + 1 := by omega
          rw [hsub, List.take_succ_cons, DFA.evalFrom_cons]
          exact hacc
        · intro k hk1 hk2
          have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq, List.take_succ_cons, DFA.evalFrom_cons]
          exact hno (k - 1) (by omega) (by simp at hk2; omega)
    · intro hnone
      obtain ⟨hb', hno⟩ := ih_none hnone
      by_cases hq' : q' ∈ M.accept
      · simp [best', hq'] at hb'
      · simp only [best', hq', ↓reduceIte] at hb'
        refine ⟨hb', fun k hk1 hk2 ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hk_gt
        · simpa [q'] using hq'
        · have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq, List.take_succ_cons, DFA.evalFrom_cons]
          exact hno (k - 1) (by omega) (by simp at hk2; omega)

/-- Compute the length of the longest non-empty accepting prefix of `s` under `M`. -/
def longestAcceptingLen (M : DFA α σ) [DecidablePred (· ∈ M.accept)] (s : List α) : Option ℕ :=
  longestAcceptingLenAux M M.start s 0 none

/-- `longestAcceptingLen M s = some m` characterizes `IsLongestAcceptingPrefix M s (s.take m)`
for positive `m`. -/
theorem longestAcceptingLen_eq_some_iff {M : DFA α σ} [DecidablePred (· ∈ M.accept)]
    {s : List α} {m : ℕ} :
    longestAcceptingLen M s = some m ↔
      0 < m ∧ m ≤ s.length ∧ IsLongestAcceptingPrefix M s (s.take m) := by
  have hspec := longestAcceptingLenAux_spec M M.start s 0 none (fun _ h ↦ by simp at h)
  constructor
  · intro hm
    rcases hspec.1 m hm with ⟨hnone, _⟩ | ⟨hpos, hle, hacc, hno⟩
    · simp at hnone
    · refine ⟨hpos, by simpa using hle, List.take_prefix m s, ?_, ?_⟩
      · simpa [DFA.mem_accepts, DFA.eval] using hacc
      · intro u hu huacc
        have hule : u.length ≤ s.length := hu.length_le
        rcases hu with ⟨r, rfl⟩
        have hutake : (u ++ r).take u.length = u := List.take_left
        rw [List.length_take_of_le (by simpa using hle)]
        by_contra hgt
        push Not at hgt
        have := hno u.length (by omega) hule
        rw [hutake] at this
        exact this huacc
  · rintro ⟨hpos, hle, _, hacc, hmax⟩
    cases hres : longestAcceptingLen M s with
    | none =>
      have hno := (hspec.2 hres).2 m hpos hle
      exact absurd hacc hno
    | some m' =>
      rcases hspec.1 m' hres with ⟨hnone, _⟩ | ⟨hpos', hle', hacc', hno'⟩
      · simp at hnone
      · have hle1 : m' ≤ m := by
          have := hmax (s.take m') (List.take_prefix m' s)
            (by simpa [DFA.mem_accepts, DFA.eval] using hacc')
          rw [List.length_take_of_le (by simpa using hle'), List.length_take_of_le hle] at this
          exact this
        have hle2 : m ≤ m' := by
          by_contra hgt
          push Not at hgt
          exact hno' m (by omega) hle hacc
        exact congrArg some (Nat.le_antisymm hle1 hle2)

/-- Executable maximal-munch scanner returning `some ts` when `x` is completely tokenizable. -/
def maximalMunchScan (M : DFA α σ) [DecidablePred (· ∈ M.accept)] :
    List α → Option (List (List α))
  | [] => some []
  | a :: rest =>
    match longestAcceptingLen M (a :: rest) with
    | none => none
    | some m =>
      if hm : 0 < m then
        let tok := (a :: rest).take m
        let rem := (a :: rest).drop m
        have : rem.length < (a :: rest).length := by
          simp only [rem, List.length_drop, List.length_cons]
          omega
        (maximalMunchScan M rem).map (tok :: ·)
      else none
termination_by x => x.length

/-- For a non-nullable DFA with decidable acceptance, `maximalMunchScan M x = some ts` if and only
if `IsMaximalMunchTokenization M x ts`. -/
theorem maximalMunchScan_eq_some_iff {M : DFA α σ} [DecidablePred (· ∈ M.accept)]
    (hnn : IsNonNullable M) {x : List α} {ts : List (List α)} :
    maximalMunchScan M x = some ts ↔ IsMaximalMunchTokenization M x ts := by
  induction hn : x.length using Nat.strong_induction_on generalizing x ts with
  | _ n ih =>
    cases x with
    | nil =>
      rw [maximalMunchScan, isMaximalMunchTokenization_nil_iff hnn]
      simp [eq_comm]
    | cons a rest =>
      rw [maximalMunchScan]
      constructor
      · intro hscan
        cases hlen : longestAcceptingLen M (a :: rest) with
        | none => rw [hlen] at hscan; simp at hscan
        | some m =>
          rw [hlen] at hscan
          dsimp only at hscan
          split_ifs at hscan with hm
          · simp only [Option.map_eq_some_iff] at hscan
            rcases hscan with ⟨ts', hrem, rfl⟩
            obtain ⟨_, _, hmax⟩ := longestAcceptingLen_eq_some_iff.mp hlen
            have hlt : ((a :: rest).drop m).length < n := by
              rw [← hn, List.length_drop, List.length_cons]
              omega
            have htail := (ih _ hlt rfl).mp hrem
            have hsplit : (a :: rest).take m ++ (a :: rest).drop m = a :: rest :=
              List.take_append_drop m (a :: rest)
            have hmax' : IsLongestAcceptingPrefix M
                ((a :: rest).take m ++ (a :: rest).drop m) ((a :: rest).take m) := by
              rw [hsplit]
              exact hmax
            have hcons := IsMaximalMunchTokenization.cons hmax' htail
            rwa [hsplit] at hcons
      · intro htok
        have hdecomp : ∀ {y : List α}, IsMaximalMunchTokenization M y ts → y = a :: rest →
            ∃ tok rem ts',
              a :: rest = tok ++ rem ∧ ts = tok :: ts' ∧
              IsLongestAcceptingPrefix M (tok ++ rem) tok ∧
              IsMaximalMunchTokenization M rem ts' := by
          intro y hy heq
          cases hy with
          | nil => simp at heq
          | @cons tok rem ts' hmax htail => exact ⟨tok, rem, ts', heq.symm, rfl, hmax, htail⟩
        rcases hdecomp htok rfl with ⟨tok, rem, ts', hy, rfl, hmax, htail⟩
        have htok_ne : tok ≠ [] := ne_nil_of_mem_accepts hnn hmax.2.1
        have htok_pos : 0 < tok.length := List.length_pos_of_ne_nil htok_ne
        have hle : tok.length ≤ (a :: rest).length := by
          rw [hy, List.length_append]
          exact Nat.le_add_right _ _
        have htake : (a :: rest).take tok.length = tok := by
          rw [hy]
          exact List.take_left
        have hdrop : (a :: rest).drop tok.length = rem := by
          rw [hy]
          exact List.drop_left
        have hlen : longestAcceptingLen M (a :: rest) = some tok.length := by
          rw [longestAcceptingLen_eq_some_iff]
          refine ⟨htok_pos, hle, ?_⟩
          rw [htake, hy]
          exact hmax
        rw [hlen]
        simp only [htok_pos, ↓reduceDIte, htake, hdrop, Option.map_eq_some_iff]
        refine ⟨ts', ?_, rfl⟩
        have hlt : rem.length < n := by
          rw [← hn, hy, List.length_append]
          omega
        exact (ih _ hlt rfl).mpr htail

end ComputableScanner

/-! ### The conservative acceptance-gated cloud model (Section 3) -/

section CloudModel

variable {α : Type u} {σ : Type v}

/-- Origin tag attached to a live state in a cloud: either `before` (the token began before the
window) or `offset j` (the token began at in-window offset `j`). -/
inductive Origin : Type
  | before
  | offset (n : ℕ)
  deriving DecidableEq, Repr

/-- A *cloud* is a set of `(state, origin)` pairs. -/
abbrev Cloud (σ : Type v) : Type v :=
  Set (σ × Origin)

/-- The initial cloud $C_0$: every live state paired with `Origin.before`. -/
def initCloud (M : DFA α σ) : Cloud σ :=
  { p | IsLive M p.1 ∧ p.2 = Origin.before }

/-- Direct-step origin update: when `M.start` is not re-entrant in $A^+$, stepping from `M.start`
renames the origin to the current offset `j`; otherwise the origin is unchanged. -/
noncomputable def directOrigin (M : DFA α σ) (q : σ) (ω : Origin) (j : ℕ) : Origin := by
  classical
  exact if ¬ IsReentrant M ∧ q = M.start then Origin.offset j else ω

/-- One step of the conservative cloud model reading byte `b` at offset `j`:
1. **Direct step (with non-re-entrant `M.start` rename)**: every `(q, ω) ∈ C` with `q` and
   `M.step q b` live advances to `(M.step q b, directOrigin M q ω j)`.
2. **Acceptance-gated seed**: if some live pair in `C` has an accepting state and `M.step M.start b`
   is live, seed `(M.step M.start b, Origin.offset j)`. -/
def cloudStep (M : DFA α σ) (C : Cloud σ) (b : α) (j : ℕ) : Cloud σ :=
  { p |
    (∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ IsLive M (M.step q b) ∧
      p = (M.step q b, directOrigin M q ω j)) ∨
    ((∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ q ∈ M.accept) ∧
      IsLive M (M.step M.start b) ∧
      p = (M.step M.start b, Origin.offset j)) }

/-- Run the cloud model over a word `w` starting from cloud `C` at offset `j`. -/
def runCloudFrom (M : DFA α σ) : Cloud σ → List α → ℕ → Cloud σ
  | C, [], _ => C
  | C, b :: w, j => runCloudFrom M (cloudStep M C b j) w (j + 1)

/-- The cloud $C_k$ reached by the model after reading window `W` from `initCloud M`. -/
def runCloud (M : DFA α σ) (W : List α) : Cloud σ :=
  runCloudFrom M (initCloud M) W 0

/-- The cloud model *certifies* `(W, o)` when $k = |W| \ge 1$, $o \in \{0, \dots, k - 1\}$,
$C_k \neq \varnothing$, and every pair in $C_k$ carries origin `Origin.offset o`. -/
def ModelCertifies (M : DFA α σ) (W : List α) (o : ℕ) : Prop :=
  W ≠ [] ∧ o < W.length ∧ (runCloud M W).Nonempty ∧
    ∀ p ∈ runCloud M W, p.2 = Origin.offset o

/-- The cloud model admits at least one certified window for `M`. -/
def ModelAdmitsWindow (M : DFA α σ) : Prop :=
  ∃ (W : List α) (o : ℕ), ModelCertifies M W o

/-- Characterization of membership in `cloudStep`. -/
theorem mem_cloudStep_iff {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ} {p : σ × Origin} :
    p ∈ cloudStep M C b j ↔
      (∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ IsLive M (M.step q b) ∧
        p = (M.step q b, directOrigin M q ω j)) ∨
      ((∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ q ∈ M.accept) ∧
        IsLive M (M.step M.start b) ∧
        p = (M.step M.start b, Origin.offset j)) := by
  rfl

/-- Direct-step introduction rule for `cloudStep`. -/
theorem mem_cloudStep_of_direct {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ}
    {q : σ} {ω : Origin} (hmem : (q, ω) ∈ C) (hq : IsLive M q) (hstep : IsLive M (M.step q b)) :
    (M.step q b, directOrigin M q ω j) ∈ cloudStep M C b j :=
  Or.inl ⟨q, ω, hmem, hq, hstep, rfl⟩

/-- Acceptance-gated seed introduction rule for `cloudStep`. -/
theorem mem_cloudStep_of_seed {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ}
    {q : σ} {ω : Origin} (hmem : (q, ω) ∈ C) (hq : IsLive M q) (hacc : q ∈ M.accept)
    (hstep : IsLive M (M.step M.start b)) :
    (M.step M.start b, Origin.offset j) ∈ cloudStep M C b j :=
  Or.inr ⟨⟨q, ω, hmem, hq, hacc⟩, hstep, rfl⟩

/-- Characterization of `ModelCertifies`. -/
theorem modelCertifies_iff {M : DFA α σ} {W : List α} {o : ℕ} :
    ModelCertifies M W o ↔
      W ≠ [] ∧ o < W.length ∧ (runCloud M W).Nonempty ∧
        ∀ p ∈ runCloud M W, p.2 = Origin.offset o := by
  rfl

/-- Characterization of `ModelAdmitsWindow`. -/
theorem modelAdmitsWindow_iff {M : DFA α σ} :
    ModelAdmitsWindow M ↔ ∃ (W : List α) (o : ℕ), ModelCertifies M W o := by
  rfl

/-- Running the cloud model on a length-one window `[b]`. -/
theorem runCloud_singleton (M : DFA α σ) (b : α) :
    runCloud M [b] = cloudStep M (initCloud M) b 0 := by
  rfl

@[simp]
theorem mem_initCloud {M : DFA α σ} {p : σ × Origin} :
    p ∈ initCloud M ↔ IsLive M p.1 ∧ p.2 = Origin.before := by
  rfl

@[simp]
theorem runCloudFrom_nil (M : DFA α σ) (C : Cloud σ) (j : ℕ) :
    runCloudFrom M C [] j = C := by
  rfl

@[simp]
theorem runCloudFrom_cons (M : DFA α σ) (C : Cloud σ) (b : α) (w : List α) (j : ℕ) :
    runCloudFrom M C (b :: w) j = runCloudFrom M (cloudStep M C b j) w (j + 1) := by
  rfl

theorem runCloudFrom_append (M : DFA α σ) (C : Cloud σ) (u v : List α) (j : ℕ) :
    runCloudFrom M C (u ++ v) j = runCloudFrom M (runCloudFrom M C u j) v (j + u.length) := by
  induction u generalizing C j with
  | nil => simp
  | cons b u ih =>
    simp only [List.cons_append, runCloudFrom_cons, List.length_cons, ih]
    congr 1
    omega

theorem runCloud_nil (M : DFA α σ) : runCloud M [] = initCloud M := by
  rfl

theorem runCloud_append (M : DFA α σ) (u v : List α) :
    runCloud M (u ++ v) = runCloudFrom M (runCloud M u) v u.length := by
  simpa [runCloud] using runCloudFrom_append M (initCloud M) u v 0

theorem runCloud_append_singleton (M : DFA α σ) (u : List α) (b : α) :
    runCloud M (u ++ [b]) = cloudStep M (runCloud M u) b u.length := by
  simp [runCloud_append]

/-- The empty cloud is absorbing under `cloudStep`. -/
@[simp]
theorem cloudStep_empty (M : DFA α σ) (b : α) (j : ℕ) :
    cloudStep M ∅ b j = ∅ := by
  ext p
  simp [cloudStep]

/-- The empty cloud is absorbing under `runCloudFrom`. -/
@[simp]
theorem runCloudFrom_empty (M : DFA α σ) (w : List α) (j : ℕ) :
    runCloudFrom M ∅ w j = ∅ := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih => simp [ih]

/-- When `M.start` is re-entrant or `q ≠ M.start`, `directOrigin` leaves `ω` unchanged. -/
theorem directOrigin_eq_self {M : DFA α σ} {q : σ} {ω : Origin} {j : ℕ}
    (h : IsReentrant M ∨ q ≠ M.start) : directOrigin M q ω j = ω := by
  classical
  have hnot : ¬ (¬ IsReentrant M ∧ q = M.start) := by
    rintro ⟨hnr, hq⟩
    rcases h with hr | hne
    · exact hnr hr
    · exact hne hq
  simp [directOrigin, hnot]

/-- When `M.start` is not re-entrant, stepping from `M.start` renames the origin to `j`. -/
theorem directOrigin_start_of_not_isReentrant {M : DFA α σ} (hnr : ¬ IsReentrant M)
    (ω : Origin) (j : ℕ) : directOrigin M M.start ω j = Origin.offset j := by
  classical
  simp [directOrigin, hnr]

/-- Variant of `directOrigin_start_of_not_isReentrant` matching any term equal to `M.start`. -/
theorem directOrigin_eq_offset_of_not_isReentrant {M : DFA α σ} (hnr : ¬ IsReentrant M)
    {q : σ} (hq : q = M.start) (ω : Origin) (j : ℕ) :
    directOrigin M q ω j = Origin.offset j :=
  hq ▸ directOrigin_start_of_not_isReentrant hnr ω j

/-- Every state appearing in `cloudStep` is live. -/
theorem isLive_of_mem_cloudStep {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ} {p : σ × Origin}
    (hp : p ∈ cloudStep M C b j) : IsLive M p.1 := by
  rcases hp with ⟨q, ω, _, _, hlive, rfl⟩ | ⟨_, hlive, rfl⟩
  · exact hlive
  · exact hlive

/-- Every state appearing in `runCloud M w` is live. -/
theorem allLive_runCloud (M : DFA α σ) (w : List α) :
    ∀ p ∈ runCloud M w, IsLive M p.1 := by
  induction w using List.reverseRecOn with
  | nil =>
    intro p hp
    exact hp.1
  | append_singleton u b _ =>
    intro p hp
    rw [runCloud_append_singleton] at hp
    exact isLive_of_mem_cloudStep hp

/-- Every in-window origin in `runCloud M w` is strictly less than `w.length`. -/
theorem origin_lt_length_of_mem_runCloud {M : DFA α σ} {w : List α} {q : σ} {o : ℕ}
    (h : (q, Origin.offset o) ∈ runCloud M w) : o < w.length := by
  induction w using List.reverseRecOn generalizing q o with
  | nil =>
    simp [runCloud_nil] at h
  | append_singleton u b ih =>
    rw [runCloud_append_singleton] at h
    rw [List.length_append, List.length_singleton]
    rcases h with ⟨q₀, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩
    · have hω : Origin.offset o = directOrigin M q₀ ω₀ u.length := congrArg Prod.snd heq
      by_cases hren : ¬ IsReentrant M ∧ q₀ = M.start
      · rw [hren.2, directOrigin_start_of_not_isReentrant hren.1] at hω
        injection hω with ho
        omega
      · have hkeep : IsReentrant M ∨ q₀ ≠ M.start := by tauto
        rw [directOrigin_eq_self hkeep] at hω
        subst hω
        exact Nat.lt_succ_of_lt (ih hmem)
    · have hω : Origin.offset o = Origin.offset u.length := congrArg Prod.snd heq
      injection hω with ho
      omega

/-- If `M.start` is not re-entrant, no pair in `cloudStep M C b j` has state `M.start`. -/
theorem not_mem_cloudStep_start_of_not_isReentrant {M : DFA α σ} (hnr : ¬ IsReentrant M)
    {C : Cloud σ} {b : α} {j : ℕ} (ω : Origin) :
    (M.start, ω) ∉ cloudStep M C b j := by
  rintro (⟨q, ω₀, _, hq_live, hstep_live, heq⟩ | ⟨⟨q, ω₀, _, hq_live, _⟩, hstep_live, heq⟩)
  · have hstep : M.step q b = M.start := (congrArg Prod.fst heq).symm
    exact hnr ⟨q, b, hq_live, hstep ▸ hstep_live, hstep⟩
  · have hstep : M.step M.start b = M.start := (congrArg Prod.fst heq).symm
    exact hnr ⟨M.start, b, isLive_start_of_isLive hq_live, hstep ▸ hstep_live, hstep⟩

/-- If `M.start` is not re-entrant, no reachable cloud contains `M.start` paired with an in-window
origin. -/
theorem not_mem_runCloud_start_offset_of_not_isReentrant {M : DFA α σ} (hnr : ¬ IsReentrant M)
    (w : List α) (o : ℕ) : (M.start, Origin.offset o) ∉ runCloud M w := by
  cases w using List.reverseRecOn with
  | nil => simp [runCloud_nil]
  | append_singleton u b =>
    rw [runCloud_append_singleton]
    exact not_mem_cloudStep_start_of_not_isReentrant hnr (Origin.offset o)

end CloudModel

end Papers.arxiv_2608_09761

end
