module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Da-Jung Cho, Szilárd Zsolt Fazekas, Max
   Wiedenhöft, "Deterministic Bandwidth of Finite Languages", arXiv:2608.24246,
   https://arxiv.org/abs/2608.24246, DOI: https://doi.org/10.4204/EPTCS.451.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24246.Defs
public import Papers.arxiv_2608_24246.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-! # Positional Characterization of Bandwidth-1 Finite Languages

Formalization of the structural characterization and layered dynamic programming recurrences in
Section 4 (*Testing bandwidth 1 for finite languages*, `main.tex:398-492`) of `arXiv:2608.24246`.
The Word RAM $O(|Q|^3|\Sigma|)$ decision algorithm and its instruction-count proof are in
`Papers.arxiv_2608_24246.BandwidthOneWordRAM`.

## Main definitions

* `wordInPositional`, `positionalPrefixLang`, `positionalLang`: positional language
  $\bigcup_{i \in I} A_1 A_2 \cdots A_i$ (`main.tex:423`).
* `positionalDFA`: canonical layered 1-BW-DFA with states `0, ..., N` (`main.tex:466-478`).
* `fwdLayer`, `backLayer`: forward and backward reachability layers $\mathrm{Fwd}[t]$ and
  $\mathrm{Back}[t]$ (`main.tex:432-451`).
* `maxLenLetters`, `acceptedLengths`, `canonicalBandwidthOneDFA`: canonical letter sets $A_i$,
  accepted length set $I$, and candidate 1-BW-DFA $B$ (`main.tex:453-478`).
* `reachIn`, `reachOut`, `fallOffIn`: layered product-automaton DP deciding $L(M) = L(B)$ in
  $O(|Q|^2 |\Sigma|)$ steps without an auxiliary queue.

## Main results

* `positionalDFA_hasBandwidth_one`, `positionalDFA_accepts`: the positional automaton is a
  1-BW-DFA accepting $\bigcup_{i \in I} A_1 \cdots A_i$.
* `isBandwidthOne_iff_eq_canonical`: $L(M)$ is accepted by a 1-BW-DFA iff $L(M) = L(B)$
  (`main.tex:480-489`).
* `isBandwidthOne_iff_layeredCheck`: exact equivalence between `IsBandwidthDFALanguage 1 M.accepts`
  and the finite layered DP check used by the Word RAM decider.
-/

public section

namespace Papers.arxiv_2608_24246

/-! ## Positional Languages and Canonical 1-BW-DFAs -/

/-- Predicate asserting that every symbol `w[i]` lies in the $i$-th letter set `A i`
(0-indexed, corresponding to $A_{i+1}$ in `main.tex:419`). -/
def wordInPositional {α : Type*} (A : ℕ → Set α) (w : List α) : Prop :=
  ∀ i (hi : i < w.length), w[i] ∈ A i

theorem wordInPositional_iff {α : Type*} (A : ℕ → Set α) (w : List α) :
    wordInPositional A w ↔ ∀ i (hi : i < w.length), w[i] ∈ A i := by rfl

@[simp]
theorem wordInPositional_nil {α : Type*} (A : ℕ → Set α) : wordInPositional A [] :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

theorem wordInPositional_append_singleton {α : Type*} (A : ℕ → Set α) (u : List α) (a : α) :
    wordInPositional A (u ++ [a]) ↔ wordInPositional A u ∧ a ∈ A u.length := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i < (u ++ [a]).length := by simp; omega
      have hget := h i hi'
      simpa [List.getElem_append_left hi] using hget
    · have hi' : u.length < (u ++ [a]).length := by simp
      have hget := h u.length hi'
      simpa [List.getElem_append_right le_rfl] using hget
  · rintro ⟨hu, ha⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < u.length
    · simpa [List.getElem_append_left hlt] using hu i hlt
    · have heq : i = u.length := by omega
      subst i
      simpa [List.getElem_append_right le_rfl] using ha

/-- Single-letter language `{[a] | a ∈ S}` associated to a letter set `S : Set α`. -/
def langOfSet {α : Type*} (S : Set α) : Language α :=
  {w | ∃ a ∈ S, w = [a]}

/-- Concatenation product $A_1 A_2 \cdots A_k$ (`main.tex:423`). -/
def positionalPrefixLang {α : Type*} (A : ℕ → Set α) : ℕ → Language α
  | 0 => 1
  | k + 1 => positionalPrefixLang A k * langOfSet (A k)

theorem mem_positionalPrefixLang_iff {α : Type*} (A : ℕ → Set α) (k : ℕ) (w : List α) :
    w ∈ positionalPrefixLang A k ↔ w.length = k ∧ wordInPositional A w := by
  induction k generalizing w with
  | zero =>
    simp only [positionalPrefixLang, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨rfl, wordInPositional_nil A⟩
    · rintro ⟨hlen, -⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [positionalPrefixLang, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨hulen, hupos⟩ := (ih u).mp hu
      refine ⟨by simp [hulen], (wordInPositional_append_singleton A u a).mpr ⟨hupos, hulen ▸ ha⟩⟩
    · rintro ⟨hlen, hpos⟩
      have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let u := w.dropLast
      let a := w.getLast hne
      have hw : u ++ [a] = w := List.dropLast_append_getLast hne
      have hulen : u.length = k := by
        have := congrArg List.length hw
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [← hw] at hpos
      obtain ⟨hupos, ha⟩ := (wordInPositional_append_singleton A u a).mp hpos
      exact ⟨u, (ih u).mpr ⟨hulen, hupos⟩, [a], ⟨a, hulen ▸ ha, rfl⟩, hw⟩

/-- Positional language $\bigcup_{i \in I \cap \{0, \dots, N\}} A_1 A_2 \cdots A_i$
(`main.tex:423, 477`). -/
def positionalLang {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ) : Language α :=
  {w | w.length ≤ N ∧ w.length ∈ I ∧ wordInPositional A w}

theorem mem_positionalLang_iff {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ) (w : List α) :
    w ∈ positionalLang N A I ↔ w.length ≤ N ∧ w.length ∈ I ∧ wordInPositional A w := by rfl

/-- Exact union-of-products formula $L = \bigcup_{i \in I \cap \{0, \dots, N\}} A_1 \cdots A_i$. -/
theorem positionalLang_eq_biUnion {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ) :
    positionalLang N A I = ⨆ i ∈ (I ∩ Set.Iic N), positionalPrefixLang A i := by
  ext w
  simp only [mem_positionalLang_iff, Language.mem_iSup, mem_positionalPrefixLang_iff,
    Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨hle, hmem, hpos⟩
    exact ⟨w.length, ⟨hmem, hle⟩, rfl, hpos⟩
  · rintro ⟨i, ⟨hmem, hle⟩, rfl, hpos⟩
    exact ⟨hle, hmem, hpos⟩

/-- Canonical layered 1-BW-DFA with states `0, 1, ..., N` (`main.tex:466-478`). -/
noncomputable def positionalDFA {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ) :
    PartialDFA (Fin (N + 1)) α where
  start := ⟨0, Nat.zero_lt_succ N⟩
  accept := {i | i.val ∈ I}
  step i a :=
    let := Classical.dec (a ∈ A i.val)
    if h : i.val < N ∧ a ∈ A i.val then
      some ⟨i.val + 1, by omega⟩
    else none

/-- `positionalDFA N A I` is always a 1-BW-DFA (`main.tex:488-489`). -/
theorem positionalDFA_hasBandwidth_one {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ) :
    (positionalDFA N A I).HasBandwidth 1 := by
  classical
  refine (PartialDFA.hasBandwidth_iff _ 1).mpr ⟨Nat.zero_lt_one, N + 1, Equiv.refl _, ?_⟩
  intro i a j hstep
  dsimp only [positionalDFA] at hstep
  split_ifs at hstep with h
  · simp only [Option.some.injEq] at hstep
    subst j
    dsimp only [Equiv.refl_apply]
    rw [circularDist_eq_sub (by omega) (by simp; omega)]
    simp

/-- Run characterization for `positionalDFA`. -/
theorem positionalDFA_eval_iff {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ)
    (w : List α) (i : Fin (N + 1)) :
    (positionalDFA N A I).eval w = some i ↔ w.length = i.val ∧ wordInPositional A w := by
  classical
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    simp only [PartialDFA.eval_nil, Option.some.injEq, List.length_nil, wordInPositional_nil,
      and_true]
    constructor
    · intro h; subst h; rfl
    · intro h; exact Fin.ext h
  | append_singleton u a ih =>
    rw [PartialDFA.eval_append_singleton, wordInPositional_append_singleton]
    constructor
    · intro h
      cases hu : (positionalDFA N A I).eval u with
      | none => simp [hu] at h
      | some j =>
        simp only [hu, Option.bind_some] at h
        obtain ⟨hulen, hupos⟩ := (ih j).mp hu
        dsimp only [positionalDFA] at h
        split_ifs at h with hstep
        · simp only [Option.some.injEq] at h
          subst i
          refine ⟨by simp [hulen], hupos, hulen.symm ▸ hstep.2⟩
    · rintro ⟨hlen, hupos, ha⟩
      simp only [List.length_append, List.length_singleton] at hlen
      have hj_lt : u.length < N + 1 := by omega
      let j : Fin (N + 1) := ⟨u.length, hj_lt⟩
      have hu : (positionalDFA N A I).eval u = some j := (ih j).mpr ⟨rfl, hupos⟩
      rw [hu, Option.bind_some]
      dsimp only [positionalDFA]
      have hcond : j.val < N ∧ a ∈ A j.val := ⟨by simp [j]; omega, by simpa [j] using ha⟩
      simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by simp [j]; omega)

/-- `positionalDFA N A I` accepts `positionalLang N A I` (`main.tex:476-478`). -/
theorem positionalDFA_accepts {α : Type*} (N : ℕ) (A : ℕ → Set α) (I : Set ℕ) :
    (positionalDFA N A I).accepts = positionalLang N A I := by
  ext w
  rw [PartialDFA.mem_accepts, mem_positionalLang_iff]
  constructor
  · rintro ⟨i, hi_acc, hi_eval⟩
    obtain ⟨hlen, hpos⟩ := (positionalDFA_eval_iff N A I w i).mp hi_eval
    have hi_I : i.val ∈ I := hi_acc
    exact ⟨by omega, hlen.symm ▸ hi_I, hpos⟩
  · rintro ⟨hle, hmem, hpos⟩
    let i : Fin (N + 1) := ⟨w.length, by omega⟩
    exact ⟨i, hmem, (positionalDFA_eval_iff N A I w i).mpr ⟨rfl, hpos⟩⟩

/-! ## Forward/Backward Layers and Canonical Candidate DFA $B$ -/

section Layers

variable {Q α : Type*}

/-- Forward reachability layer $\mathrm{Fwd}[t]$ (`main.tex:433, 441-443`). -/
def fwdLayer (M : PartialDFA Q α) : ℕ → Set Q
  | 0 => {M.start}
  | t + 1 => {q' | ∃ q ∈ fwdLayer M t, ∃ a, M.step q a = some q'}

@[simp]
theorem fwdLayer_zero (M : PartialDFA Q α) : fwdLayer M 0 = {M.start} := by rfl

theorem fwdLayer_succ (M : PartialDFA Q α) (t : ℕ) :
    fwdLayer M (t + 1) = {q' | ∃ q ∈ fwdLayer M t, ∃ a, M.step q a = some q'} := by rfl

theorem mem_fwdLayer_iff (M : PartialDFA Q α) (t : ℕ) (q : Q) :
    q ∈ fwdLayer M t ↔ ∃ x : List α, x.length = t ∧ M.eval x = some q := by
  induction t generalizing q with
  | zero =>
    simp only [fwdLayer_zero, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨x, hlen, hx⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this
      simpa [PartialDFA.eval_nil] using hx.symm
  | succ t ih =>
    rw [fwdLayer_succ]
    constructor
    · rintro ⟨p, hp, a, hstep⟩
      obtain ⟨x, hlen, hx⟩ := (ih p).mp hp
      refine ⟨x ++ [a], by simp [hlen], ?_⟩
      rw [PartialDFA.eval_append_singleton, hx, Option.bind_some]
      exact hstep
    · rintro ⟨w, hlen, hw⟩
      have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let x := w.dropLast
      let a := w.getLast hne
      have hx_eq : x ++ [a] = w := List.dropLast_append_getLast hne
      have hxlen : x.length = t := by
        have := congrArg List.length hx_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [← hx_eq, PartialDFA.eval_append_singleton] at hw
      cases hx : M.eval x with
      | none => simp [hx] at hw
      | some p =>
        simp only [hx, Option.bind_some] at hw
        exact ⟨p, (ih p).mpr ⟨x, hxlen, hx⟩, a, hw⟩

/-- Backward reachability layer $\mathrm{Back}[t]$ (`main.tex:437, 447-450`). -/
def backLayer (M : PartialDFA Q α) : ℕ → Set Q
  | 0 => M.accept
  | t + 1 => {q | ∃ a q', M.step q a = some q' ∧ q' ∈ backLayer M t}

@[simp]
theorem backLayer_zero (M : PartialDFA Q α) : backLayer M 0 = M.accept := by rfl

theorem backLayer_succ (M : PartialDFA Q α) (t : ℕ) :
    backLayer M (t + 1) = {q | ∃ a q', M.step q a = some q' ∧ q' ∈ backLayer M t} := by rfl

theorem mem_backLayer_iff (M : PartialDFA Q α) (t : ℕ) (q : Q) :
    q ∈ backLayer M t ↔ ∃ y : List α, y.length = t ∧ y ∈ M.acceptsFrom q := by
  induction t generalizing q with
  | zero =>
    simp only [backLayer_zero]
    constructor
    · intro hq
      exact ⟨[], rfl, (M.nil_mem_acceptsFrom q).mpr hq⟩
    · rintro ⟨y, hlen, hy⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this
      exact (M.nil_mem_acceptsFrom q).mp hy
  | succ t ih =>
    rw [backLayer_succ]
    constructor
    · rintro ⟨a, q', hstep, hq'⟩
      obtain ⟨y, hlen, hy⟩ := (ih q').mp hq'
      refine ⟨a :: y, by simp [hlen], ?_⟩
      obtain ⟨r, hr_acc, hr_eval⟩ := (M.mem_acceptsFrom q' y).mp hy
      exact (M.mem_acceptsFrom q (a :: y)).mpr
        ⟨r, hr_acc, by rw [PartialDFA.evalFrom_cons, hstep]; exact hr_eval⟩
    · rintro ⟨y, hlen, hy⟩
      cases y with
      | nil => simp at hlen
      | cons a y =>
        obtain ⟨r, hr_acc, hr_eval⟩ := (M.mem_acceptsFrom q (a :: y)).mp hy
        rw [PartialDFA.evalFrom_cons] at hr_eval
        cases hs : M.step q a with
        | none => simp [hs] at hr_eval
        | some q' =>
          simp only [hs, Option.bind_some] at hr_eval
          refine ⟨a, q', hs, (ih q').mpr ⟨y, by simpa using hlen, ?_⟩⟩
          exact (M.mem_acceptsFrom q' y).mpr ⟨r, hr_acc, hr_eval⟩

/-- Canonical letter set $A_{i+1}$ occurring at 0-based position `i` among accepted words of
maximum length `N` (`main.tex:455`). -/
def maxLenLetters (M : PartialDFA Q α) (N i : ℕ) : Set α :=
  {a | ∃ q ∈ fwdLayer M i, ∃ q' ∈ backLayer M (N - 1 - i), M.step q a = some q'}

/-- Layer characterization of `maxLenLetters` (`main.tex:455`). -/
theorem mem_maxLenLetters_layer_iff (M : PartialDFA Q α) (N i : ℕ) (a : α) :
    a ∈ maxLenLetters M N i ↔
      ∃ q ∈ fwdLayer M i, ∃ q' ∈ backLayer M (N - 1 - i), M.step q a = some q' := by rfl

theorem mem_maxLenLetters_iff (M : PartialDFA Q α) {N i : ℕ} (hi : i < N) (a : α) :
    a ∈ maxLenLetters M N i ↔
      ∃ w ∈ M.accepts, w.length = N ∧ ∃ h : i < w.length, w[i] = a := by
  constructor
  · rintro ⟨q, hq, q', hq', hstep⟩
    obtain ⟨x, hxlen, hx⟩ := (mem_fwdLayer_iff M i q).mp hq
    obtain ⟨y, hylen, hy⟩ := (mem_backLayer_iff M (N - 1 - i) q').mp hq'
    obtain ⟨r, hr_acc, hr_eval⟩ := (M.mem_acceptsFrom q' y).mp hy
    let w := x ++ a :: y
    have hwlen : w.length = N := by simp [w, hxlen, hylen]; omega
    have hw_eval : M.eval w = some r := by
      simp only [w, PartialDFA.eval_append, hx, Option.bind_some, PartialDFA.evalFrom_cons,
        hstep, hr_eval]
    have hget : w[i]'(by omega) = a := by
      have hge : x.length ≤ i := by omega
      simp [w, List.getElem_append_right hge, hxlen]
    exact ⟨w, (M.mem_accepts w).mpr ⟨r, hr_acc, hw_eval⟩, hwlen, by omega, hget⟩
  · rintro ⟨w, hw, hwlen, hlt, hget⟩
    obtain ⟨r, hr_acc, hr_eval⟩ := (M.mem_accepts w).mp hw
    let x := w.take i
    let y := w.drop (i + 1)
    have hsplit : x ++ a :: y = w := by
      have h1 : w.take i ++ w.drop i = w := List.take_append_drop i w
      have hdrop : w.drop i = w[i]'hlt :: w.drop (i + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, hget] at h1
      exact h1
    rw [← hsplit, PartialDFA.eval_append] at hr_eval
    cases hx : M.eval x with
    | none => simp [hx] at hr_eval
    | some q =>
      simp only [hx, Option.bind_some, PartialDFA.evalFrom_cons] at hr_eval
      cases hs : M.step q a with
      | none => simp [hs] at hr_eval
      | some q' =>
        simp only [hs, Option.bind_some] at hr_eval
        refine ⟨q, (mem_fwdLayer_iff M i q).mpr ⟨x, by simp [x, hwlen]; omega, hx⟩,
          q', (mem_backLayer_iff M (N - 1 - i) q').mpr
            ⟨y, by simp [y, hwlen]; omega, (M.mem_acceptsFrom q' y).mpr ⟨r, hr_acc, hr_eval⟩⟩, hs⟩

theorem maxLenLetters_nonempty (M : PartialDFA Q α) {N i : ℕ} (hi : i < N)
    (hex : ∃ w ∈ M.accepts, w.length = N) :
    (maxLenLetters M N i).Nonempty := by
  obtain ⟨w, hw, hwlen⟩ := hex
  have hlt : i < w.length := by omega
  exact ⟨w[i]'hlt, (mem_maxLenLetters_iff M hi _).mpr ⟨w, hw, hwlen, hlt, rfl⟩⟩

/-- Canonical set of accepted word lengths
$I = \{t \le N \mid \mathrm{Fwd}[t] \cap F \ne \emptyset\}$ (`main.tex:463`). -/
def acceptedLengths (M : PartialDFA Q α) (N : ℕ) : Set ℕ :=
  {t | t ≤ N ∧ (fwdLayer M t ∩ M.accept).Nonempty}

/-- Layer characterization of `acceptedLengths` (`main.tex:463`). -/
theorem mem_acceptedLengths_layer_iff (M : PartialDFA Q α) (N t : ℕ) :
    t ∈ acceptedLengths M N ↔ t ≤ N ∧ (fwdLayer M t ∩ M.accept).Nonempty := by rfl

theorem mem_acceptedLengths_iff (M : PartialDFA Q α) {N t : ℕ} (ht : t ≤ N) :
    t ∈ acceptedLengths M N ↔ ∃ w ∈ M.accepts, w.length = t := by
  constructor
  · rintro ⟨-, q, hqfwd, hqacc⟩
    obtain ⟨w, hwlen, hw⟩ := (mem_fwdLayer_iff M t q).mp hqfwd
    exact ⟨w, (M.mem_accepts w).mpr ⟨q, hqacc, hw⟩, hwlen⟩
  · rintro ⟨w, hw, hwlen⟩
    obtain ⟨q, hqacc, hqeval⟩ := (M.mem_accepts w).mp hw
    exact ⟨ht, q, (mem_fwdLayer_iff M t q).mpr ⟨w, hwlen, hqeval⟩, hqacc⟩

/-- Canonical candidate 1-BW-DFA $B$ built from $M$ and $N$ (`main.tex:466-478`). -/
noncomputable def canonicalBandwidthOneDFA (M : PartialDFA Q α) (N : ℕ) :
    PartialDFA (Fin (N + 1)) α :=
  positionalDFA N (maxLenLetters M N) (acceptedLengths M N)

theorem canonicalBandwidthOneDFA_hasBandwidth_one (M : PartialDFA Q α) (N : ℕ) :
    (canonicalBandwidthOneDFA M N).HasBandwidth 1 :=
  positionalDFA_hasBandwidth_one N _ _

theorem canonicalBandwidthOneDFA_accepts (M : PartialDFA Q α) (N : ℕ) :
    (canonicalBandwidthOneDFA M N).accepts =
      positionalLang N (maxLenLetters M N) (acceptedLengths M N) :=
  positionalDFA_accepts N _ _

/-! ## Main Structural Characterization of Bandwidth-1 Finite Languages -/

/-- Every 1-BW-DFA accepting a finite nonempty language has a positional representation
$L(C) = \bigcup_{i \in J} C_1 \cdots C_i$ with all letter sets $C_1, \dots, C_r$ nonempty
(`main.tex:416-424`). -/
private theorem exists_positional_of_bandwidth_one_finite {m : ℕ} {C : PartialDFA (Fin m) α}
    (hbw : C.HasBandwidth 1) (hfin : C.accepts.Finite) (hne : C.accepts.Nonempty) :
    ∃ (r : ℕ) (A : ℕ → Set α) (J : Set ℕ),
      (∀ i < r, (A i).Nonempty) ∧ C.accepts = positionalLang r A J := by
  classical
  obtain ⟨m', idx, hstart0, hstep⟩ := PartialDFA.hasBandwidth_exists_idx_zero hbw C.start
  have hm' : m' = m := by
    have := Fintype.card_congr idx
    simpa using this.symm
  subst m'
  have hm_pos : 0 < m := by simpa using Fintype.card_pos_iff.mpr ⟨C.start⟩
  -- Every transition advances idx by exactly +1 mod m.
  have hstep_next : ∀ (p q : Fin m) (a : α), C.step p a = some q →
      (idx q : ℕ) = ((idx p : ℕ) + 1) % m := by
    intro p q a hs
    have ⟨hpos, hle⟩ := hstep p a q hs
    have hd1 : circularDist m (idx p) (idx q) = 1 := by omega
    rw [← hd1]
    exact (circularDist_add_mod (idx p).isLt (idx q).isLt).symm
  -- Some state must have no outgoing transition; otherwise a full cycle makes L(C) infinite.
  have hex_dead : ∃ j : Fin m, ∀ a : α, C.step (idx.symm j) a = none := by
    by_contra hall
    push Not at hall
    have hstep_all : ∀ q : Fin m, ∃ a q', C.step q a = some q' := by
      intro q
      obtain ⟨a, ha⟩ := hall (idx q)
      rw [Equiv.symm_apply_apply] at ha
      cases hs : C.step q a with
      | none => exact absurd hs ha
      | some q' => exact ⟨a, q', hs⟩
    -- Build a word of any length k from any state q, advancing index by +k mod m.
    have hwalk : ∀ (k : ℕ) (q : Fin m),
        ∃ z : List α, ∃ q' : Fin m, z.length = k ∧ C.evalFrom q z = some q' ∧
          (idx q' : ℕ) = ((idx q : ℕ) + k) % m := by
      intro k
      induction k with
      | zero =>
        intro q
        exact ⟨[], q, rfl, rfl, by simp [Nat.mod_eq_of_lt (idx q).isLt]⟩
      | succ k ih =>
        intro q
        obtain ⟨a, q₁, hs⟩ := hstep_all q
        obtain ⟨z, q', hzlen, hz, hidx'⟩ := ih q₁
        refine ⟨a :: z, q', by simp [hzlen], ?_, ?_⟩
        · rw [PartialDFA.evalFrom_cons, hs, Option.bind_some]; exact hz
        · rw [hidx', hstep_next q q₁ a hs, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    obtain ⟨w, hw⟩ := hne
    obtain ⟨f, hf_acc, hf_eval⟩ := (C.mem_accepts w).mp hw
    obtain ⟨z, f', hzlen, hz_eval, hz_idx⟩ := hwalk m f
    have hf'_eq : f' = f := by
      apply idx.injective
      apply Fin.ext
      rw [hz_idx, Nat.add_mod_right, Nat.mod_eq_of_lt (idx f).isLt]
    subst f'
    have hpow : ∀ t : ℕ, C.evalFrom f (List.replicate t z).flatten = some f := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [List.replicate_succ, List.flatten_cons, PartialDFA.evalFrom_append, hz_eval,
          Option.bind_some, ih]
    let pump : ℕ → List α := fun t ↦ w ++ (List.replicate t z).flatten
    have hpump_mem : ∀ t, pump t ∈ C.accepts := by
      intro t
      exact (C.mem_accepts _).mpr ⟨f, hf_acc, by
        rw [PartialDFA.eval_append, hf_eval, Option.bind_some, hpow t]⟩
    have hpump_inj : Function.Injective pump := by
      intro t₁ t₂ heq
      have hlen := congrArg List.length heq
      simp only [pump, List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, smul_eq_mul, hzlen] at hlen
      nlinarith
    exact Set.infinite_range_of_injective hpump_inj
      (hfin.subset (Set.range_subset_iff.mpr hpump_mem))
  -- Take the smallest index r < m with no outgoing transition.
  have hex_nat : ∃ r : ℕ, ∃ hr : r < m, ∀ a : α, C.step (idx.symm ⟨r, hr⟩) a = none := by
    obtain ⟨j, hj⟩ := hex_dead
    exact ⟨j.val, j.isLt, hj⟩
  let r := Nat.find hex_nat
  obtain ⟨hr_lt, hr_dead⟩ := Nat.find_spec hex_nat
  let A : ℕ → Set α := fun i ↦
    if hi : i < m then {a | (C.step (idx.symm ⟨i, hi⟩) a).isSome} else ∅
  let J : Set ℕ := {i | ∃ hi : i < m, idx.symm ⟨i, hi⟩ ∈ C.accept}
  have hA_ne : ∀ i < r, (A i).Nonempty := by
    intro i hir
    have hi_m : i < m := lt_trans hir hr_lt
    have hmin := Nat.find_min hex_nat hir
    push Not at hmin
    obtain ⟨a, ha⟩ := hmin hi_m
    refine ⟨a, ?_⟩
    simp only [A, hi_m, ↓reduceDIte, Set.mem_ofPred_eq]
    cases hs : C.step (idx.symm ⟨i, hi_m⟩) a with
    | none => exact absurd hs ha
    | some _ => rfl
  -- Characterize C.eval w: stays strictly in indices 0 .. r without wraparound.
  have heval_iff : ∀ (w : List α) (q : Fin m),
      C.eval w = some q ↔
        ∃ hle : w.length ≤ r, wordInPositional A w ∧ q = idx.symm ⟨w.length, by omega⟩ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro q
      simp only [PartialDFA.eval_nil, Option.some.injEq, List.length_nil, Nat.zero_le,
        wordInPositional_nil, true_and, exists_true_left]
      have h0 : idx.symm ⟨0, hm_pos⟩ = C.start := by
        apply idx.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext hstart0.symm
      rw [h0, eq_comm]
    | append_singleton u a ih =>
      intro q
      rw [PartialDFA.eval_append_singleton, wordInPositional_append_singleton]
      constructor
      · intro h
        cases hu : C.eval u with
        | none => simp [hu] at h
        | some p =>
          simp only [hu, Option.bind_some] at h
          obtain ⟨hule, hupos, rfl⟩ := (ih p).mp hu
          have hult : u.length < r := by
            by_contra hge
            have hueq : u.length = r := by omega
            have hidx_eq : (⟨u.length, by omega⟩ : Fin m) = ⟨r, hr_lt⟩ := Fin.ext hueq
            rw [hidx_eq, hr_dead a] at h
            cases h
          have ha_mem : a ∈ A u.length := by
            simp only [A, show u.length < m by omega, ↓reduceDIte, Set.mem_ofPred_eq, h,
              Option.isSome_some]
          have hq_idx : (idx q : ℕ) = u.length + 1 := by
            have hn := hstep_next (idx.symm ⟨u.length, by omega⟩) q a h
            rw [Equiv.apply_symm_apply] at hn
            simp only at hn
            rw [Nat.mod_eq_of_lt (by omega)] at hn
            exact hn
          have hq_eq : q = idx.symm ⟨(u ++ [a]).length, by simp; omega⟩ := by
            apply idx.injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext (by simp [hq_idx])
          exact ⟨by simp; omega, ⟨hupos, ha_mem⟩, hq_eq⟩
      · rintro ⟨hlen, ⟨hupos, ha⟩, rfl⟩
        simp only [List.length_append, List.length_singleton] at hlen
        have hu_m : u.length < m := by omega
        have hu : C.eval u = some (idx.symm ⟨u.length, hu_m⟩) :=
          (ih _).mpr ⟨by omega, hupos, rfl⟩
        rw [hu, Option.bind_some]
        simp only [A, hu_m, ↓reduceDIte, Set.mem_ofPred_eq] at ha
        cases hs : C.step (idx.symm ⟨u.length, hu_m⟩) a with
        | none => simp [hs] at ha
        | some q' =>
          congr 1
          apply idx.injective
          rw [Equiv.apply_symm_apply]
          have hn := hstep_next (idx.symm ⟨u.length, hu_m⟩) q' a hs
          rw [Equiv.apply_symm_apply] at hn
          dsimp only at hn
          apply Fin.ext
          rw [hn, Nat.mod_eq_of_lt (by omega)]
          simp
  refine ⟨r, A, J, hA_ne, ?_⟩
  ext w
  rw [C.mem_accepts, mem_positionalLang_iff]
  constructor
  · rintro ⟨q, hq_acc, hq_eval⟩
    obtain ⟨hle, hpos, rfl⟩ := (heval_iff w q).mp hq_eval
    exact ⟨hle, ⟨by omega, hq_acc⟩, hpos⟩
  · rintro ⟨hle, ⟨hm, hacc⟩, hpos⟩
    exact ⟨idx.symm ⟨w.length, hm⟩, hacc, (heval_iff w _).mpr ⟨hle, hpos, rfl⟩⟩

/-- Main characterization (`main.tex:480-489`):
For a finite-state partial DFA `M` accepting a finite nonempty language, `L(M)` is accepted by a
bandwidth-1 partial DFA if and only if `L(M) = L(B)`, where `B = canonicalBandwidthOneDFA M N`
and `N = maxWordLen M.accepts`. -/
theorem isBandwidthOne_iff_eq_canonical (M : PartialDFA Q α)
    (hfin : M.accepts.Finite) (hne : M.accepts.Nonempty) :
    IsBandwidthDFALanguage 1 M.accepts ↔
      M.accepts = (canonicalBandwidthOneDFA M (maxWordLen M.accepts)).accepts := by
  set N := maxWordLen M.accepts
  constructor
  · intro h1
    obtain ⟨m, C, hCbw, hCacc⟩ := isBandwidthDFALanguage_iff.mp h1
    have hCfin : C.accepts.Finite := hCacc.symm ▸ hfin
    have hCne : C.accepts.Nonempty := hCacc.symm ▸ hne
    obtain ⟨r, A, J, hAne, hCpos⟩ := exists_positional_of_bandwidth_one_finite hCbw hCfin hCne
    have hML : M.accepts = positionalLang r A J := hCacc.symm.trans hCpos
    obtain ⟨wmax, hwmax_M, hwmax_len⟩ := exists_mem_length_eq_maxWordLen hfin hne
    have hwmax_pos : wmax ∈ positionalLang r A J := hML ▸ hwmax_M
    obtain ⟨hNr, hNJ, _⟩ := (mem_positionalLang_iff r A J wmax).mp hwmax_pos
    rw [hwmax_len] at hNr hNJ
    -- Show A i = maxLenLetters M N i for every i < N.
    have hA_eq : ∀ i < N, A i = maxLenLetters M N i := by
      intro i hiN
      ext a
      rw [mem_maxLenLetters_iff M hiN]
      constructor
      · intro ha
        -- Build a word of length N in A_0 ... A_{N-1} with letter a at position i.
        have hex_at : ∀ k ≤ N, ∃ w : List α, ∃ hwlen : w.length = k, wordInPositional A w ∧
            ∀ h : i < k, w[i]'(hwlen.symm ▸ h) = a := by
          intro k hk
          induction k with
          | zero => exact ⟨[], rfl, wordInPositional_nil A, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
          | succ k ih =>
            obtain ⟨u, hulen, hupos, huget⟩ := ih (by omega)
            by_cases hki : k = i
            · rw [hki] at hulen
              refine ⟨u ++ [a], by simp [hulen, hki],
                (wordInPositional_append_singleton A u a).mpr ⟨hupos, hulen.symm ▸ ha⟩, ?_⟩
              intro _
              simp [List.getElem_append_right (show u.length ≤ i by omega), hulen]
            · obtain ⟨b, hb⟩ := hAne k (by omega)
              refine ⟨u ++ [b], by simp [hulen],
                (wordInPositional_append_singleton A u b).mpr ⟨hupos, hulen.symm ▸ hb⟩, ?_⟩
              intro hlt
              have hilt : i < k := by omega
              have hi_u : i < u.length := by omega
              simpa [List.getElem_append_left hi_u] using huget hilt
        obtain ⟨w, hwlen, hwpos, hwg⟩ := hex_at N le_rfl
        have hwM : w ∈ M.accepts := by
          rw [hML, mem_positionalLang_iff]
          exact ⟨by omega, hwlen.symm ▸ hNJ, hwpos⟩
        exact ⟨w, hwM, hwlen, by omega, hwg hiN⟩
      · rintro ⟨w, hwM, hwlen, hlt, rfl⟩
        have hwpos := ((mem_positionalLang_iff r A J w).mp (hML ▸ hwM)).2.2
        exact hwpos i hlt
    -- Show w ∈ M.accepts ↔ w ∈ (canonicalBandwidthOneDFA M N).accepts.
    rw [canonicalBandwidthOneDFA_accepts]
    ext w
    rw [mem_positionalLang_iff]
    constructor
    · intro hwM
      have hwle : w.length ≤ N := le_maxWordLen_of_mem hfin hwM
      have hwI : w.length ∈ acceptedLengths M N :=
        (mem_acceptedLengths_iff M hwle).mpr ⟨w, hwM, rfl⟩
      have hwposA := ((mem_positionalLang_iff r A J w).mp (hML ▸ hwM)).2.2
      refine ⟨hwle, hwI, fun i hi ↦ ?_⟩
      rw [← hA_eq i (by omega)]
      exact hwposA i hi
    · rintro ⟨hwle, hwI, hwpos⟩
      rw [hML, mem_positionalLang_iff]
      obtain ⟨u, huM, hulen⟩ := (mem_acceptedLengths_iff M hwle).mp hwI
      have huJ : w.length ∈ J := hulen ▸ ((mem_positionalLang_iff r A J u).mp (hML ▸ huM)).2.1
      refine ⟨hwle.trans hNr, huJ, fun i hi ↦ ?_⟩
      rw [hA_eq i (by omega)]
      exact hwpos i hi
  · intro heq
    rw [heq]
    exact IsBandwidthDFALanguage.of_partialDFA (canonicalBandwidthOneDFA_hasBandwidth_one M N)

/-! ## Layered Equivalence Dynamic Program (Bridge to Word RAM) -/

/-- States of `M` reachable by a length-`t` word inside $A_1 \cdots A_t$. -/
def reachIn (M : PartialDFA Q α) (A : ℕ → Set α) : ℕ → Set Q
  | 0 => {M.start}
  | t + 1 => {q' | ∃ q ∈ reachIn M A t, ∃ a ∈ A t, M.step q a = some q'}

/-- States of `M` reachable by a length-`t` word outside $A_1 \cdots A_t$. -/
def reachOut (M : PartialDFA Q α) (A : ℕ → Set α) : ℕ → Set Q
  | 0 => ∅
  | t + 1 =>
      {q' | (∃ q ∈ reachOut M A t, ∃ a, M.step q a = some q') ∨
        (∃ q ∈ reachIn M A t, ∃ a, a ∉ A t ∧ M.step q a = some q')}

/-- Whether some length-`t` word in $A_1 \cdots A_t$ has undefined run in `M`. -/
def fallOffIn (M : PartialDFA Q α) (A : ℕ → Set α) : ℕ → Prop
  | 0 => False
  | t + 1 => fallOffIn M A t ∨ ∃ q ∈ reachIn M A t, ∃ a ∈ A t, M.step q a = none

/-- Base layer of `reachIn`. -/
theorem reachIn_zero (M : PartialDFA Q α) (A : ℕ → Set α) : reachIn M A 0 = {M.start} := by rfl

/-- Step recurrence of `reachIn`. -/
theorem mem_reachIn_succ (M : PartialDFA Q α) (A : ℕ → Set α) (t : ℕ) (q' : Q) :
    q' ∈ reachIn M A (t + 1) ↔
      ∃ q ∈ reachIn M A t, ∃ a ∈ A t, M.step q a = some q' := by rfl

/-- Base layer of `reachOut`. -/
theorem reachOut_zero (M : PartialDFA Q α) (A : ℕ → Set α) : reachOut M A 0 = ∅ := by rfl

/-- Step recurrence of `reachOut`. -/
theorem mem_reachOut_succ (M : PartialDFA Q α) (A : ℕ → Set α) (t : ℕ) (q' : Q) :
    q' ∈ reachOut M A (t + 1) ↔
      (∃ q ∈ reachOut M A t, ∃ a, M.step q a = some q') ∨
        (∃ q ∈ reachIn M A t, ∃ a, a ∉ A t ∧ M.step q a = some q') := by rfl

/-- Base case of `fallOffIn`. -/
theorem fallOffIn_zero (M : PartialDFA Q α) (A : ℕ → Set α) : fallOffIn M A 0 ↔ False := by rfl

/-- Step recurrence of `fallOffIn`. -/
theorem fallOffIn_succ (M : PartialDFA Q α) (A : ℕ → Set α) (t : ℕ) :
    fallOffIn M A (t + 1) ↔
      fallOffIn M A t ∨ ∃ q ∈ reachIn M A t, ∃ a ∈ A t, M.step q a = none := by rfl

theorem mem_reachIn_iff (M : PartialDFA Q α) (A : ℕ → Set α) (t : ℕ) (q : Q) :
    q ∈ reachIn M A t ↔
      ∃ w : List α, w.length = t ∧ wordInPositional A w ∧ M.eval w = some q := by
  induction t generalizing q with
  | zero =>
    simp only [reachIn, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, wordInPositional_nil A, rfl⟩
    · rintro ⟨w, hlen, -, hw⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this
      simpa [PartialDFA.eval_nil] using hw.symm
  | succ t ih =>
    simp only [reachIn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, a, ha, hstep⟩
      obtain ⟨u, hulen, hupos, hu⟩ := (ih p).mp hp
      refine ⟨u ++ [a], by simp [hulen],
        (wordInPositional_append_singleton A u a).mpr ⟨hupos, hulen.symm ▸ ha⟩, ?_⟩
      rw [PartialDFA.eval_append_singleton, hu, Option.bind_some]
      exact hstep
    · rintro ⟨w, hwlen, hwpos, hweval⟩
      have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let u := w.dropLast
      let a := w.getLast hne
      have hu_eq : u ++ [a] = w := List.dropLast_append_getLast hne
      have hulen : u.length = t := by
        have := congrArg List.length hu_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [← hu_eq] at hwpos hweval
      obtain ⟨hupos, ha⟩ := (wordInPositional_append_singleton A u a).mp hwpos
      rw [PartialDFA.eval_append_singleton] at hweval
      cases hu : M.eval u with
      | none => simp [hu] at hweval
      | some p =>
        simp only [hu, Option.bind_some] at hweval
        exact ⟨p, (ih p).mpr ⟨u, hulen, hupos, hu⟩, a, hulen ▸ ha, hweval⟩

theorem mem_reachOut_iff (M : PartialDFA Q α) (A : ℕ → Set α) (t : ℕ) (q : Q) :
    q ∈ reachOut M A t ↔
      ∃ w : List α, w.length = t ∧ ¬ wordInPositional A w ∧ M.eval w = some q := by
  induction t generalizing q with
  | zero =>
    simp only [reachOut, Set.mem_empty_iff_false, false_iff]
    rintro ⟨w, hlen, hnot, -⟩
    have := List.eq_nil_of_length_eq_zero hlen
    subst this
    exact hnot (wordInPositional_nil A)
  | succ t ih =>
    simp only [reachOut, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨p, hp, a, hstep⟩ | ⟨p, hp, a, hna, hstep⟩)
      · obtain ⟨u, hulen, hunot, hu⟩ := (ih p).mp hp
        refine ⟨u ++ [a], by simp [hulen], ?_, ?_⟩
        · rw [wordInPositional_append_singleton]; exact fun h ↦ hunot h.1
        · rw [PartialDFA.eval_append_singleton, hu, Option.bind_some]; exact hstep
      · obtain ⟨u, hulen, hupos, hu⟩ := (mem_reachIn_iff M A t p).mp hp
        refine ⟨u ++ [a], by simp [hulen], ?_, ?_⟩
        · rw [wordInPositional_append_singleton]; exact fun h ↦ hna (hulen ▸ h.2)
        · rw [PartialDFA.eval_append_singleton, hu, Option.bind_some]; exact hstep
    · rintro ⟨w, hwlen, hwnot, hweval⟩
      have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let u := w.dropLast
      let a := w.getLast hne
      have hu_eq : u ++ [a] = w := List.dropLast_append_getLast hne
      have hulen : u.length = t := by
        have := congrArg List.length hu_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [← hu_eq] at hwnot hweval
      rw [wordInPositional_append_singleton] at hwnot
      rw [PartialDFA.eval_append_singleton] at hweval
      cases hu : M.eval u with
      | none => simp [hu] at hweval
      | some p =>
        simp only [hu, Option.bind_some] at hweval
        by_cases hupos : wordInPositional A u
        · exact Or.inr ⟨p, (mem_reachIn_iff M A t p).mpr ⟨u, hulen, hupos, hu⟩,
            a, fun ha ↦ hwnot ⟨hupos, hulen.symm ▸ ha⟩, hweval⟩
        · exact Or.inl ⟨p, (ih p).mpr ⟨u, hulen, hupos, hu⟩, a, hweval⟩

theorem fallOffIn_iff (M : PartialDFA Q α) (A : ℕ → Set α) {t : ℕ}
    (hne : ∀ i < t, (A i).Nonempty) :
    fallOffIn M A t ↔
      ∃ w : List α, w.length = t ∧ wordInPositional A w ∧ M.eval w = none := by
  induction t with
  | zero =>
    simp only [fallOffIn, false_iff]
    rintro ⟨w, hlen, -, hnone⟩
    have := List.eq_nil_of_length_eq_zero hlen
    subst this
    simp at hnone
  | succ t ih =>
    simp only [fallOffIn]
    constructor
    · rintro (hprev | ⟨p, hp, a, ha, hnone⟩)
      · obtain ⟨u, hulen, hupos, hu_none⟩ := (ih (fun i hi ↦ hne i (by omega))).mp hprev
        obtain ⟨a, ha⟩ := hne t (Nat.lt_succ_self t)
        refine ⟨u ++ [a], by simp [hulen],
          (wordInPositional_append_singleton A u a).mpr ⟨hupos, hulen.symm ▸ ha⟩, ?_⟩
        rw [PartialDFA.eval_append_singleton, hu_none, Option.bind_none]
      · obtain ⟨u, hulen, hupos, hu⟩ := (mem_reachIn_iff M A t p).mp hp
        refine ⟨u ++ [a], by simp [hulen],
          (wordInPositional_append_singleton A u a).mpr ⟨hupos, hulen.symm ▸ ha⟩, ?_⟩
        rw [PartialDFA.eval_append_singleton, hu, Option.bind_some]
        exact hnone
    · rintro ⟨w, hwlen, hwpos, hwnone⟩
      have hne_w : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let u := w.dropLast
      let a := w.getLast hne_w
      have hu_eq : u ++ [a] = w := List.dropLast_append_getLast hne_w
      have hulen : u.length = t := by
        have := congrArg List.length hu_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [← hu_eq] at hwpos hwnone
      obtain ⟨hupos, ha⟩ := (wordInPositional_append_singleton A u a).mp hwpos
      rw [PartialDFA.eval_append_singleton] at hwnone
      cases hu : M.eval u with
      | none =>
        exact Or.inl ((ih (fun i hi ↦ hne i (by omega))).mpr ⟨u, hulen, hupos, hu⟩)
      | some p =>
        simp only [hu, Option.bind_some] at hwnone
        exact Or.inr ⟨p, (mem_reachIn_iff M A t p).mpr ⟨u, hulen, hupos, hu⟩,
          a, hulen ▸ ha, hwnone⟩

/-- Complete finite layered-DP decision criterion for bandwidth-1 recognizability of finite
nonempty languages (`main.tex:480-491`). -/
theorem isBandwidthOne_iff_layeredCheck (M : PartialDFA Q α)
    (hfin : M.accepts.Finite) (hne : M.accepts.Nonempty) :
    let N := maxWordLen M.accepts
    let A := maxLenLetters M N
    let I := acceptedLengths M N
    IsBandwidthDFALanguage 1 M.accepts ↔
      (∀ t ≤ N, ∀ q ∈ reachOut M A t, q ∉ M.accept) ∧
      (∀ t ≤ N, t ∈ I → ¬ fallOffIn M A t ∧ ∀ q ∈ reachIn M A t, q ∈ M.accept) := by
  intro N A I
  rw [isBandwidthOne_iff_eq_canonical M hfin hne, canonicalBandwidthOneDFA_accepts]
  have hexN : ∃ w ∈ M.accepts, w.length = N := exists_mem_length_eq_maxWordLen hfin hne
  have hAne : ∀ i < N, (A i).Nonempty := fun i hi ↦ maxLenLetters_nonempty M hi hexN
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · intro t ht q hq hqacc
      obtain ⟨w, hwlen, hwnot, hweval⟩ := (mem_reachOut_iff M A t q).mp hq
      have hwM : w ∈ M.accepts := (M.mem_accepts w).mpr ⟨q, hqacc, hweval⟩
      rw [heq, mem_positionalLang_iff] at hwM
      exact hwnot hwM.2.2
    · intro t ht htI
      refine ⟨?_, ?_⟩
      · intro hfall
        obtain ⟨w, hwlen, hwpos, hwnone⟩ :=
          (fallOffIn_iff M A (fun i hi ↦ hAne i (by omega))).mp hfall
        have hwB : w ∈ positionalLang N A I :=
          (mem_positionalLang_iff N A I w).mpr ⟨by omega, hwlen.symm ▸ htI, hwpos⟩
        rw [← heq, M.mem_accepts] at hwB
        obtain ⟨r, -, hr⟩ := hwB
        rw [hwnone] at hr
        cases hr
      · intro q hq
        obtain ⟨w, hwlen, hwpos, hweval⟩ := (mem_reachIn_iff M A t q).mp hq
        have hwB : w ∈ positionalLang N A I :=
          (mem_positionalLang_iff N A I w).mpr ⟨by omega, hwlen.symm ▸ htI, hwpos⟩
        rw [← heq, M.mem_accepts] at hwB
        obtain ⟨r, hr_acc, hr_eval⟩ := hwB
        rw [hweval, Option.some.injEq] at hr_eval
        exact hr_eval ▸ hr_acc
  · rintro ⟨hout, hin⟩
    ext w
    rw [mem_positionalLang_iff]
    constructor
    · intro hwM
      have hwle : w.length ≤ N := le_maxWordLen_of_mem hfin hwM
      have hwI : w.length ∈ I := (mem_acceptedLengths_iff M hwle).mpr ⟨w, hwM, rfl⟩
      refine ⟨hwle, hwI, ?_⟩
      by_contra hwnot
      obtain ⟨q, hq_acc, hq_eval⟩ := (M.mem_accepts w).mp hwM
      have hqout : q ∈ reachOut M A w.length :=
        (mem_reachOut_iff M A w.length q).mpr ⟨w, rfl, hwnot, hq_eval⟩
      exact hout w.length hwle q hqout hq_acc
    · rintro ⟨hwle, hwI, hwpos⟩
      have ⟨hnofall, hallin⟩ := hin w.length hwle hwI
      cases hweval : M.eval w with
      | none =>
        have hfall : fallOffIn M A w.length :=
          (fallOffIn_iff M A (fun i hi ↦ hAne i (by omega))).mpr ⟨w, rfl, hwpos, hweval⟩
        exact absurd hfall hnofall
      | some q =>
        have hqin : q ∈ reachIn M A w.length :=
          (mem_reachIn_iff M A w.length q).mpr ⟨w, rfl, hwpos, hweval⟩
        exact (M.mem_accepts w).mpr ⟨q, hallin q hqin, hweval⟩

end Layers

end Papers.arxiv_2608_24246
