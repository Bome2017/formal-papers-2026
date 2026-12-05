module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Computability.Language
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Symbolic C-Regexes and Counter Automata

This module formalizes Section 2 of Martin Berglund, Brink van der Merwe, and Sicheol Sung,
*Efficient Regex Matching with Sparse Counting-Sets* (`arXiv:2606.26679`, `main.tex:320-688`,
`887-891`).

## Main definitions

- `EffectiveBooleanAlgebra`: effective Boolean algebra of character predicates (`main.tex:368-378`).
- `CRegex`, `CRegex.language`, `CRegex.predCount`, `CRegex.countingHeight`, `CRegex.IsFlat`,
  `CRegex.maxFiniteBound`, `CRegex.rewriteInf`: symbolic regular expressions with counting
  operations, their languages in `Mathlib.Computability.Language`, and structural metrics
  (`main.tex:385-416`).
- `CounterPred`, `Guard`, `CounterOp`, `Action`, `CounterAutomaton`: guards, actions, and
  nondeterministic symbolic counter automata (`main.tex:426-498`), endowed with `Cslib.LTS` and
  `Cslib.Automata.Acceptor` semantics.
- `SuperConfig`, `CounterAutomaton.superStep`, `CounterAutomaton.superRun`: Thompson-like
  super-configuration transitions (`main.tex:573-596`).
- `CounterAutomaton.InScope`, `TransitionType`, `CounterAutomaton.SatisfiesTransitionProperty`,
  `CounterAutomaton.SatisfiesScopeProperty`, `CounterAutomaton.IsFlatCA`,
  `CounterAutomaton.IsReplicating`: counter scopes, transition types T0–T4, Properties 1–2,
  flatness, and replication (`main.tex:625-688`, `887-891`).

## Main results

- `CounterAutomaton.mem_superRun_singleton_iff`: super-configuration equivalence with multi-step
  configuration transitions (`main.tex:592-593`).
- `CounterAutomaton.mem_language_iff_superRun`: acceptance via super-configurations
  (`main.tex:593-595`).
- `CounterAutomaton.satisfiesScopeProperty_of_transitionProperty`: Property 2 derived for all
  reachable configurations from Property 1 and initial-state non-membership in scopes
  (`main.tex:656-678`).
- `CRegex.rewriteInf_language`, `CRegex.rewriteInf_isFlat`, `CRegex.rewriteInf_predCount_le`,
  `CRegex.rewriteInf_maxFiniteBound`: properties of rewriting `r^{l, ∞}` as `r^{l, l} · r*`
  (`main.tex:414-416`, `918-928`).
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib Cslib.Automata

universe u v w

/-! ### Effective Boolean Algebras (`main.tex:368-378`) -/

/-- An *effective Boolean algebra* `(A, Σ, ⟦_⟧, ⊥, ⊤, ∨, ∧, ¬)` over a domain `A`
(`main.tex:368-378`). -/
@[ext]
structure EffectiveBooleanAlgebra (A : Type u) (P : Type v) where
  /-- The denotation `⟦σ⟧ ⊆ A` of a predicate `σ : P`. -/
  denote : P → Set A
  /-- Bottom predicate denoting `∅`. -/
  bot : P
  /-- Top predicate denoting `Set.univ`. -/
  top : P
  /-- Disjunction predicate denoting union. -/
  or : P → P → P
  /-- Conjunction predicate denoting intersection. -/
  and : P → P → P
  /-- Negation predicate denoting complement. -/
  not : P → P
  /-- Denotation of `bot` is empty. -/
  denote_bot : denote bot = ∅
  /-- Denotation of `top` is `Set.univ`. -/
  denote_top : denote top = Set.univ
  /-- Denotation preserves disjunction as union. -/
  denote_or (φ ψ : P) : denote (or φ ψ) = denote φ ∪ denote ψ
  /-- Denotation preserves conjunction as intersection. -/
  denote_and (φ ψ : P) : denote (and φ ψ) = denote φ ∩ denote ψ
  /-- Denotation preserves negation as complement. -/
  denote_not (φ : P) : denote (not φ) = (denote φ)ᶜ

/-- The canonical powerset effective Boolean algebra over any alphabet `A`. -/
@[expose]
def EffectiveBooleanAlgebra.ofSet (A : Type u) : EffectiveBooleanAlgebra A (Set A) where
  denote := id
  bot := ∅
  top := Set.univ
  or := (· ∪ ·)
  and := (· ∩ ·)
  not := compl
  denote_bot := rfl
  denote_top := rfl
  denote_or _ _ := rfl
  denote_and _ _ := rfl
  denote_not _ := rfl

/-- The computable effective Boolean algebra of Boolean character predicates `A → Bool`. -/
@[expose]
def EffectiveBooleanAlgebra.ofBoolPred (A : Type u) : EffectiveBooleanAlgebra A (A → Bool) where
  denote p := {a | p a = true}
  bot _ := false
  top _ := true
  or p q a := p a || q a
  and p q a := p a && q a
  not p a := !(p a)
  denote_bot := by ext a; simp
  denote_top := by ext a; simp
  denote_or p q := by ext a; simp [Bool.or_eq_true]
  denote_and p q := by ext a; simp [Bool.and_eq_true]
  denote_not p := by ext a; simp

/-- Decidable membership for the Boolean-predicate effective Boolean algebra. -/
instance EffectiveBooleanAlgebra.instDecidableMemOfBoolPred {A : Type u} (p : A → Bool) :
    DecidablePred (· ∈ (EffectiveBooleanAlgebra.ofBoolPred A).denote p) :=
  fun a ↦ inferInstanceAs (Decidable (p a = true))

/-! ### Symbolic Regular Expressions with Counting Operations (`main.tex:385-416`) -/

/-- A *symbolic regular expression with counting operations* (c-regex) over predicate set `P`
(`main.tex:385-393`). -/
inductive CRegex (P : Type v) : Type v where
  /-- Empty string `ε`. -/
  | eps : CRegex P
  /-- Single character predicate `σ ∈ P`. -/
  | pred (σ : P) : CRegex P
  /-- Concatenation `r₁ · r₂`. -/
  | concat (r₁ r₂ : CRegex P) : CRegex P
  /-- Alternation `r₁ | r₂`. -/
  | alt (r₁ r₂ : CRegex P) : CRegex P
  /-- Kleene star `r*`. -/
  | star (r : CRegex P) : CRegex P
  /-- Kleene plus `r+`. -/
  | plus (r : CRegex P) : CRegex P
  /-- Optionality `r?`. -/
  | opt (r : CRegex P) : CRegex P
  /-- Counting operator `r^{l, h}` with `l ∈ ℕ`, `h ∈ ℕ∞`, and `l ≤ h`. -/
  | count (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) : CRegex P

namespace CRegex

variable {A : Type u} {P : Type v}

/-- The language `L(r) : Language A` associated with a c-regex `r` over an effective Boolean
algebra `B` (`main.tex:395-402`). -/
def language (B : EffectiveBooleanAlgebra A P) : CRegex P → Language A
  | .eps => 1
  | .pred σ => {w | ∃ a ∈ B.denote σ, w = [a]}
  | .concat r₁ r₂ => language B r₁ * language B r₂
  | .alt r₁ r₂ => language B r₁ + language B r₂
  | .star r => KStar.kstar (language B r)
  | .plus r => language B r * KStar.kstar (language B r)
  | .opt r => language B r + 1
  | .count r l h _ => {w | ∃ i : ℕ, l ≤ i ∧ (i : ℕ∞) ≤ h ∧ w ∈ (language B r) ^ i}

@[simp]
theorem language_eps (B : EffectiveBooleanAlgebra A P) :
    language B (.eps : CRegex P) = 1 := by
  rw [language]

@[simp]
theorem language_pred (B : EffectiveBooleanAlgebra A P) (σ : P) :
    language B (.pred σ) = {w | ∃ a ∈ B.denote σ, w = [a]} := by
  rw [language]

@[simp]
theorem language_concat (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P) :
    language B (.concat r₁ r₂) = language B r₁ * language B r₂ := by
  rw [language]

@[simp]
theorem language_alt (B : EffectiveBooleanAlgebra A P) (r₁ r₂ : CRegex P) :
    language B (.alt r₁ r₂) = language B r₁ + language B r₂ := by
  rw [language]

@[simp]
theorem language_star (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    language B (.star r) = KStar.kstar (language B r) := by
  rw [language]

@[simp]
theorem language_plus (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    language B (.plus r) = language B r * KStar.kstar (language B r) := by
  rw [language]

@[simp]
theorem language_opt (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    language B (.opt r) = language B r + 1 := by
  rw [language]

@[simp]
theorem language_count (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) :
    language B (.count r l h hlh) =
      {w | ∃ i : ℕ, l ≤ i ∧ (i : ℕ∞) ≤ h ∧ w ∈ (language B r) ^ i} := by
  rw [language]

/-- Membership in `L(r^{l, h})` is equivalent to membership in `L(r)^i` for some `i ∈ [l, h]`. -/
theorem mem_language_count_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) (w : List A) :
    w ∈ language B (.count r l h hlh) ↔
      ∃ i : ℕ, l ≤ i ∧ (i : ℕ∞) ≤ h ∧ w ∈ (language B r) ^ i := by
  rw [language_count]; rfl

/-- Membership in `L^k` characterized via flattening `k` words in `L`. -/
theorem mem_pow_iff_exists_list (L : Language A) (k : ℕ) (w : List A) :
    w ∈ L ^ k ↔ ∃ ws : List (List A), ws.length = k ∧ w = ws.flatten ∧ ∀ u ∈ ws, u ∈ L := by
  induction k generalizing w with
  | zero =>
    simp only [pow_zero, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, fun _ h ↦ by cases h⟩
    · rintro ⟨ws, hlen, rfl, _⟩
      cases ws with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
    rw [pow_succ, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨ws, hlen, rfl, hws⟩ := (ih u).mp hu
      refine ⟨ws ++ [v], by simp [hlen], by simp, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hws x hx
      · exact hv
    · rintro ⟨ws, hlen, rfl, hws⟩
      cases hrev : ws.reverse with
      | nil =>
        have : ws = [] := by
          have := congrArg List.reverse hrev
          simpa using this
        subst this; simp at hlen
      | cons v vs =>
        have hws_eq : ws = vs.reverse ++ [v] := by
          have := congrArg List.reverse hrev
          simpa using this
        rw [hws_eq] at hlen hws ⊢
        have hlen' : vs.reverse.length = k := by simpa using hlen
        refine ⟨vs.reverse.flatten, (ih _).mpr ⟨vs.reverse, hlen', rfl, fun u hu ↦
          hws u (List.mem_append_left _ hu)⟩, v, hws v (by simp), by simp⟩

/-- Kleene star of a language equals the union of all finite powers `L^i`. -/
theorem mem_kstar_iff_exists_pow (L : Language A) (w : List A) :
    w ∈ KStar.kstar L ↔ ∃ i : ℕ, w ∈ L ^ i := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨ws, rfl, hws⟩
    exact ⟨ws.length, (mem_pow_iff_exists_list L ws.length ws.flatten).mpr ⟨ws, rfl, rfl, hws⟩⟩
  · rintro ⟨i, hw⟩
    obtain ⟨ws, _, rfl, hws⟩ := (mem_pow_iff_exists_list L i w).mp hw
    exact ⟨ws, rfl, hws⟩

/-- Kleene plus of a c-regex equals `⋃_{i ≥ 1} L(r)^i` (`main.tex:352-353`). -/
theorem mem_language_plus_iff (B : EffectiveBooleanAlgebra A P) (r : CRegex P) (w : List A) :
    w ∈ language B (.plus r) ↔ ∃ i : ℕ, 1 ≤ i ∧ w ∈ (language B r) ^ i := by
  rw [language_plus, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨k, hvk⟩ := (mem_kstar_iff_exists_pow _ v).mp hv
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    rw [pow_succ']
    exact Language.append_mem_mul hu hvk
  · rintro ⟨i, hi, hw⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    rw [pow_succ', Language.mem_mul] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    exact ⟨u, hu, v, (mem_kstar_iff_exists_pow _ v).mpr ⟨k, hv⟩, rfl⟩

/-- Number of occurrences `|r|_Σ` of predicates in `r` (`main.tex:404`). -/
@[expose]
def predCount : CRegex P → ℕ
  | .eps => 0
  | .pred _ => 1
  | .concat r₁ r₂ => predCount r₁ + predCount r₂
  | .alt r₁ r₂ => predCount r₁ + predCount r₂
  | .star r => predCount r
  | .plus r => predCount r
  | .opt r => predCount r
  | .count r _ _ _ => predCount r

/-- Counting-height of `r`: maximum depth of nested counting operators (`main.tex:405-406`). -/
@[expose]
def countingHeight : CRegex P → ℕ
  | .eps => 0
  | .pred _ => 0
  | .concat r₁ r₂ => max (countingHeight r₁) (countingHeight r₂)
  | .alt r₁ r₂ => max (countingHeight r₁) (countingHeight r₂)
  | .star r => countingHeight r
  | .plus r => countingHeight r
  | .opt r => countingHeight r
  | .count r _ _ _ => countingHeight r + 1

@[simp] theorem countingHeight_eps : countingHeight (.eps : CRegex P) = 0 := rfl
@[simp] theorem countingHeight_pred (σ : P) : countingHeight (.pred σ) = 0 := rfl
@[simp] theorem countingHeight_concat (r₁ r₂ : CRegex P) :
    countingHeight (.concat r₁ r₂) = max (countingHeight r₁) (countingHeight r₂) := rfl
@[simp] theorem countingHeight_alt (r₁ r₂ : CRegex P) :
    countingHeight (.alt r₁ r₂) = max (countingHeight r₁) (countingHeight r₂) := rfl
@[simp] theorem countingHeight_star (r : CRegex P) :
    countingHeight (.star r) = countingHeight r := rfl
@[simp] theorem countingHeight_plus (r : CRegex P) :
    countingHeight (.plus r) = countingHeight r := rfl
@[simp] theorem countingHeight_opt (r : CRegex P) :
    countingHeight (.opt r) = countingHeight r := rfl
@[simp] theorem countingHeight_count (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) :
    countingHeight (.count r l h hlh) = countingHeight r + 1 := rfl

/-- A c-regex is *flat* if its counting-height is at most `1` (`main.tex:407-408`). -/
@[expose]
def IsFlat (r : CRegex P) : Prop :=
  countingHeight r ≤ 1

theorem isFlat_eps : IsFlat (.eps : CRegex P) := Nat.zero_le 1

theorem isFlat_pred (σ : P) : IsFlat (.pred σ) := Nat.zero_le 1

theorem isFlat_concat_iff {r₁ r₂ : CRegex P} :
    IsFlat (.concat r₁ r₂) ↔ IsFlat r₁ ∧ IsFlat r₂ := by
  exact Nat.max_le

theorem isFlat_alt_iff {r₁ r₂ : CRegex P} :
    IsFlat (.alt r₁ r₂) ↔ IsFlat r₁ ∧ IsFlat r₂ := by
  exact Nat.max_le

theorem isFlat_star_iff {r : CRegex P} : IsFlat (.star r) ↔ IsFlat r := Iff.rfl

theorem isFlat_plus_iff {r : CRegex P} : IsFlat (.plus r) ↔ IsFlat r := Iff.rfl

theorem isFlat_opt_iff {r : CRegex P} : IsFlat (.opt r) ↔ IsFlat r := Iff.rfl

theorem isFlat_count_iff {r : CRegex P} {l : ℕ} {h : ℕ∞} {hlh : (l : ℕ∞) ≤ h} :
    IsFlat (.count r l h hlh) ↔ countingHeight r = 0 := by
  change countingHeight r + 1 ≤ 1 ↔ countingHeight r = 0
  omega

/-- Largest finite bound `H(r)` appearing in a counter range of `r` (`main.tex:408-410`). -/
@[expose]
def maxFiniteBound : CRegex P → ℕ
  | .eps => 0
  | .pred _ => 0
  | .concat r₁ r₂ => max (maxFiniteBound r₁) (maxFiniteBound r₂)
  | .alt r₁ r₂ => max (maxFiniteBound r₁) (maxFiniteBound r₂)
  | .star r => maxFiniteBound r
  | .plus r => maxFiniteBound r
  | .opt r => maxFiniteBound r
  | .count r l h _ =>
    max (maxFiniteBound r) (match h with | none => l | some n => max l n)

/-- Predicate stating that every counting operator `s^{l, h}` in `r` has a finite upper bound
`h ≠ ⊤`. -/
@[expose]
def AllFiniteBounds : CRegex P → Prop
  | .eps => True
  | .pred _ => True
  | .concat r₁ r₂ => AllFiniteBounds r₁ ∧ AllFiniteBounds r₂
  | .alt r₁ r₂ => AllFiniteBounds r₁ ∧ AllFiniteBounds r₂
  | .star r => AllFiniteBounds r
  | .plus r => AllFiniteBounds r
  | .opt r => AllFiniteBounds r
  | .count r _ h _ => AllFiniteBounds r ∧ h ≠ ⊤

/-- Rewriting every unbounded counting operator `s^{l, ∞}` as `s^{l, l} · s*`
(`main.tex:414-416`, `918`). -/
@[expose]
def rewriteInf : CRegex P → CRegex P
  | .eps => .eps
  | .pred σ => .pred σ
  | .concat r₁ r₂ => .concat (rewriteInf r₁) (rewriteInf r₂)
  | .alt r₁ r₂ => .alt (rewriteInf r₁) (rewriteInf r₂)
  | .star r => .star (rewriteInf r)
  | .plus r => .plus (rewriteInf r)
  | .opt r => .opt (rewriteInf r)
  | .count r l h hlh =>
    let r' := rewriteInf r
    match h, hlh with
    | none, _ => .concat (.count r' l (l : ℕ∞) le_rfl) (.star r')
    | some n, hlh' => .count r' l (n : ℕ∞) hlh'

@[simp] theorem rewriteInf_eps : rewriteInf (.eps : CRegex P) = .eps := rfl
@[simp] theorem rewriteInf_pred (σ : P) : rewriteInf (.pred σ) = .pred σ := rfl
@[simp] theorem rewriteInf_concat (r₁ r₂ : CRegex P) :
    rewriteInf (.concat r₁ r₂) = .concat (rewriteInf r₁) (rewriteInf r₂) := rfl
@[simp] theorem rewriteInf_alt (r₁ r₂ : CRegex P) :
    rewriteInf (.alt r₁ r₂) = .alt (rewriteInf r₁) (rewriteInf r₂) := rfl
@[simp] theorem rewriteInf_star (r : CRegex P) :
    rewriteInf (.star r) = .star (rewriteInf r) := rfl
@[simp] theorem rewriteInf_plus (r : CRegex P) :
    rewriteInf (.plus r) = .plus (rewriteInf r) := rfl
@[simp] theorem rewriteInf_opt (r : CRegex P) :
    rewriteInf (.opt r) = .opt (rewriteInf r) := rfl
@[simp] theorem rewriteInf_count_top (r : CRegex P) (l : ℕ) (hlh : (l : ℕ∞) ≤ ⊤) :
    rewriteInf (.count r l ⊤ hlh) =
      .concat (.count (rewriteInf r) l (l : ℕ∞) le_rfl) (.star (rewriteInf r)) := rfl
@[simp] theorem rewriteInf_count_coe (r : CRegex P) (l n : ℕ) (hlh : (l : ℕ∞) ≤ (n : ℕ∞)) :
    rewriteInf (.count r l (n : ℕ∞) hlh) = .count (rewriteInf r) l (n : ℕ∞) hlh := rfl

/-- Rewriting `r^{l, ∞}` as `r^{l, l} · r*` preserves the denoted language (`main.tex:414-416`). -/
theorem rewriteInf_language (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    language B (rewriteInf r) = language B r := by
  induction r with
  | eps => rfl
  | pred σ => rfl
  | concat r₁ r₂ ih₁ ih₂ => simp [rewriteInf, ih₁, ih₂]
  | alt r₁ r₂ ih₁ ih₂ => simp [rewriteInf, ih₁, ih₂]
  | star r ih => simp [rewriteInf, ih]
  | plus r ih => simp [rewriteInf, ih]
  | opt r ih => simp [rewriteInf, ih]
  | count r l h hlh ih =>
    cases h with
    | top =>
      ext w
      change w ∈ language B (.concat (.count (rewriteInf r) l (l : ℕ∞) le_rfl)
        (.star (rewriteInf r))) ↔ w ∈ language B (.count r l ⊤ hlh)
      simp only [language_concat, language_star, ih, Language.mem_mul,
        mem_language_count_iff, le_top, true_and, mem_kstar_iff_exists_pow]
      constructor
      · rintro ⟨u, ⟨i, hli, hil, hu⟩, v, ⟨j, hv⟩, rfl⟩
        have hil' : i ≤ l := by exact_mod_cast hil
        have hi : i = l := Nat.le_antisymm hil' hli
        rw [hi] at hu
        refine ⟨l + j, Nat.le_add_right l j, ?_⟩
        rw [pow_add]
        exact Language.append_mem_mul hu hv
      · rintro ⟨i, hli, hw⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hli
        rw [pow_add, Language.mem_mul] at hw
        obtain ⟨u, hu, v, hv, rfl⟩ := hw
        exact ⟨u, ⟨l, le_rfl, le_rfl, hu⟩, v, ⟨j, hv⟩, rfl⟩
    | coe n =>
      ext w
      change w ∈ language B (.count (rewriteInf r) l (n : ℕ∞) hlh) ↔
        w ∈ language B (.count r l (n : ℕ∞) hlh)
      simp only [mem_language_count_iff, ih]

/-- `rewriteInf` preserves counting-height, and hence flatness. -/
theorem rewriteInf_countingHeight (r : CRegex P) :
    countingHeight (rewriteInf r) = countingHeight r := by
  induction r with
  | eps => rfl
  | pred _ => rfl
  | concat _ _ ih₁ ih₂ => simp [rewriteInf, countingHeight, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [rewriteInf, countingHeight, ih₁, ih₂]
  | star _ ih | plus _ ih | opt _ ih => simp [rewriteInf, countingHeight, ih]
  | count r l h hlh ih =>
    cases h with
    | top =>
      change countingHeight (.concat (.count (rewriteInf r) l (l : ℕ∞) le_rfl)
        (.star (rewriteInf r))) = countingHeight r + 1
      simp only [countingHeight, ih]
      omega
    | coe n =>
      change countingHeight (.count (rewriteInf r) l (n : ℕ∞) hlh) = countingHeight r + 1
      simp only [countingHeight, ih]

/-- `rewriteInf` preserves flatness. -/
theorem rewriteInf_isFlat {r : CRegex P} (hf : r.IsFlat) : (rewriteInf r).IsFlat := by
  simpa [IsFlat, rewriteInf_countingHeight] using hf

/-- `rewriteInf` eliminates all infinite upper bounds. -/
theorem rewriteInf_allFiniteBounds (r : CRegex P) : AllFiniteBounds (rewriteInf r) := by
  induction r with
  | eps => trivial
  | pred _ => trivial
  | concat _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | alt _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | star _ ih | plus _ ih | opt _ ih => exact ih
  | count r l h hlh ih =>
    cases h with
    | top => exact ⟨⟨ih, ENat.natCast_ne_top l⟩, ih⟩
    | coe n => exact ⟨ih, ENat.natCast_ne_top n⟩

/-- `rewriteInf` preserves `H(r)` (`maxFiniteBound`). -/
theorem rewriteInf_maxFiniteBound (r : CRegex P) :
    maxFiniteBound (rewriteInf r) = maxFiniteBound r := by
  induction r with
  | eps => rfl
  | pred _ => rfl
  | concat _ _ ih₁ ih₂ => simp [rewriteInf, maxFiniteBound, ih₁, ih₂]
  | alt _ _ ih₁ ih₂ => simp [rewriteInf, maxFiniteBound, ih₁, ih₂]
  | star _ ih | plus _ ih | opt _ ih => simp [rewriteInf, maxFiniteBound, ih]
  | count r l h hlh ih =>
    cases h with
    | top =>
      change maxFiniteBound (.concat (.count (rewriteInf r) l (l : ℕ∞) le_rfl)
        (.star (rewriteInf r))) = max (maxFiniteBound r) l
      simp only [maxFiniteBound, ih]
      omega
    | coe n =>
      change maxFiniteBound (.count (rewriteInf r) l (n : ℕ∞) hlh) =
        max (maxFiniteBound r) (max l n)
      simp only [maxFiniteBound, ih]

/-- `rewriteInf` at most doubles the predicate count `|r|_Σ` when `r` is flat. -/
theorem rewriteInf_predCount_le {r : CRegex P} (hf : r.IsFlat) :
    predCount (rewriteInf r) ≤ 2 * predCount r := by
  induction r with
  | eps => simp [rewriteInf, predCount]
  | pred _ => simp [rewriteInf, predCount]
  | concat r₁ r₂ ih₁ ih₂ =>
    simp only [IsFlat, countingHeight, max_le_iff] at hf
    simp only [rewriteInf, predCount]
    have h₁ := ih₁ hf.1
    have h₂ := ih₂ hf.2
    omega
  | alt r₁ r₂ ih₁ ih₂ =>
    simp only [IsFlat, countingHeight, max_le_iff] at hf
    simp only [rewriteInf, predCount]
    have h₁ := ih₁ hf.1
    have h₂ := ih₂ hf.2
    omega
  | star r ih | plus r ih | opt r ih =>
    exact ih hf
  | count r l h hlh _ =>
    simp only [IsFlat, countingHeight] at hf
    have h0 : countingHeight r = 0 := by omega
    have hrw : ∀ s : CRegex P, countingHeight s = 0 → rewriteInf s = s := by
      intro s hs
      induction s with
      | eps => rfl
      | pred _ => rfl
      | concat s₁ s₂ ih₁ ih₂ =>
        simp only [countingHeight] at hs
        have h₁ : s₁.countingHeight = 0 := by omega
        have h₂ : s₂.countingHeight = 0 := by omega
        simp [rewriteInf, ih₁ h₁, ih₂ h₂]
      | alt s₁ s₂ ih₁ ih₂ =>
        simp only [countingHeight] at hs
        have h₁ : s₁.countingHeight = 0 := by omega
        have h₂ : s₂.countingHeight = 0 := by omega
        simp [rewriteInf, ih₁ h₁, ih₂ h₂]
      | star _ ih | plus _ ih | opt _ ih =>
        simp [rewriteInf, ih hs]
      | count _ _ _ _ => simp [countingHeight] at hs
    cases h with
    | top =>
      change predCount (.concat (.count (rewriteInf r) l (l : ℕ∞) le_rfl)
        (.star (rewriteInf r))) ≤ 2 * predCount r
      simp only [predCount, hrw r h0]
      omega
    | coe n =>
      change predCount (.count (rewriteInf r) l (n : ℕ∞) hlh) ≤ 2 * predCount r
      simp only [predCount, hrw r h0]
      omega

end CRegex

/-! ### Counter Guards, Actions, and Counter Automata (`main.tex:426-498`) -/

/-- A Boolean predicate over a single counter variable `c_i`, built from `⊤`, `⊥`, `c_i ≤ h`,
and `l ≤ c_i` with `l ∈ ℕ` and `h ∈ ℕ∞` (`main.tex:429-435`). -/
inductive CounterPred : Type where
  /-- Always true (`⊤`). -/
  | top : CounterPred
  /-- Always false (`⊥`). -/
  | bot : CounterPred
  /-- Upper bound `c ≤ h` with `h ∈ ℕ∞`. -/
  | leUpper (h : ℕ∞) : CounterPred
  /-- Lower bound `l ≤ c` with `l ∈ ℕ`. -/
  | geLower (l : ℕ) : CounterPred
  /-- Conjunction. -/
  | and (p₁ p₂ : CounterPred) : CounterPred
  /-- Disjunction. -/
  | or (p₁ p₂ : CounterPred) : CounterPred
  /-- Negation. -/
  | not (p : CounterPred) : CounterPred
  deriving DecidableEq

namespace CounterPred

/-- Strict upper bound `c < h` encoded as a Boolean combination of `⊤` and `¬(h ≤ c)`. -/
@[expose]
def ltUpper : ℕ∞ → CounterPred
  | ⊤ => .top
  | (n : ℕ) => .not (.geLower n)

/-- Evaluation of a single-counter predicate on a counter value `n : ℕ` (`main.tex:431-435`). -/
@[expose]
def eval : CounterPred → ℕ → Bool
  | .top, _ => true
  | .bot, _ => false
  | .leUpper h, n => decide ((n : ℕ∞) ≤ h)
  | .geLower l, n => decide (l ≤ n)
  | .and p₁ p₂, n => eval p₁ n && eval p₂ n
  | .or p₁ p₂, n => eval p₁ n || eval p₂ n
  | .not p, n => !(eval p n)

@[simp]
theorem eval_top (n : ℕ) : eval .top n = true := rfl

@[simp]
theorem eval_bot (n : ℕ) : eval .bot n = false := rfl

@[simp]
theorem eval_leUpper (h : ℕ∞) (n : ℕ) : eval (.leUpper h) n = true ↔ (n : ℕ∞) ≤ h := by
  simp [eval]

@[simp]
theorem eval_geLower (l n : ℕ) : eval (.geLower l) n = true ↔ l ≤ n := by
  simp [eval]

@[simp]
theorem eval_and (p₁ p₂ : CounterPred) (n : ℕ) :
    eval (.and p₁ p₂) n = (eval p₁ n && eval p₂ n) := rfl

@[simp]
theorem eval_or (p₁ p₂ : CounterPred) (n : ℕ) :
    eval (.or p₁ p₂) n = (eval p₁ n || eval p₂ n) := rfl

@[simp]
theorem eval_not (p : CounterPred) (n : ℕ) :
    eval (.not p) n = !(eval p n) := rfl

@[simp]
theorem eval_ltUpper (h : ℕ∞) (n : ℕ) : eval (ltUpper h) n = true ↔ (n : ℕ∞) < h := by
  cases h with
  | top =>
    change eval .top n = true ↔ (n : ℕ∞) < ⊤
    simp [ENat.natCast_lt_top]
  | coe m =>
    change eval (.not (.geLower m)) n = true ↔ (n : ℕ∞) < (m : ℕ∞)
    simp only [eval, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

end CounterPred

/-- A counter assignment `α : C → ℕ` (`main.tex:427-428`). -/
abbrev Assign (C : Type w) : Type w := C → ℕ

/-- A guard `ψ : C → CounterPred` over counter variables `C` (`main.tex:429-435`). -/
abbrev Guard (C : Type w) : Type w := C → CounterPred

/-- Satisfaction `α ⊨ ψ` of a guard `ψ` by an assignment `α` (`main.tex:431-435`). -/
@[expose]
def Guard.Satisfies {C : Type w} (α : Assign C) (ψ : Guard C) : Prop :=
  ∀ c : C, (ψ c).eval (α c) = true

theorem Guard.satisfies_iff {C : Type w} (α : Assign C) (ψ : Guard C) :
    Guard.Satisfies α ψ ↔ ∀ c : C, (ψ c).eval (α c) = true := Iff.rfl

/-- A single-counter action in `{nop, reset, inc, inact}` (`main.tex:437-440`). -/
inductive CounterOp : Type where
  /-- No operation: `n ↦ n`. -/
  | nop : CounterOp
  /-- Reset counter to `1`: `n ↦ 1`. -/
  | reset : CounterOp
  /-- Increment counter by `1`: `n ↦ n + 1`. -/
  | inc : CounterOp
  /-- Deactivate counter to `0`: `n ↦ 0`. -/
  | inact : CounterOp
  deriving DecidableEq

namespace CounterOp

/-- Semantics of a single-counter action (`main.tex:438-440`). -/
@[expose]
def apply : CounterOp → ℕ → ℕ
  | .nop, n => n
  | .reset, _ => 1
  | .inc, n => n + 1
  | .inact, _ => 0

@[simp] theorem apply_nop (n : ℕ) : apply .nop n = n := rfl
@[simp] theorem apply_reset (n : ℕ) : apply .reset n = 1 := rfl
@[simp] theorem apply_inc (n : ℕ) : apply .inc n = n + 1 := rfl
@[simp] theorem apply_inact (n : ℕ) : apply .inact n = 0 := rfl

end CounterOp

/-- An action `θ : C → CounterOp` over counter variables `C` (`main.tex:437-443`). -/
abbrev Action (C : Type w) : Type w := C → CounterOp

/-- Application `⟦α⟧_θ` of an action `θ` to an assignment `α` (`main.tex:440-442`). -/
@[expose]
def Action.apply {C : Type w} (θ : Action C) (α : Assign C) : Assign C :=
  fun c ↦ (θ c).apply (α c)

@[simp]
theorem Action.apply_eval {C : Type w} (θ : Action C) (α : Assign C) (c : C) :
    Action.apply θ α c = (θ c).apply (α c) := rfl

/-- A single transition `(p, σ, ψ, θ, q)` of a symbolic counter automaton (`main.tex:467-468`). -/
@[ext]
structure Transition (Q : Type*) (P : Type v) (C : Type w) where
  /-- Source state `p`. -/
  src : Q
  /-- Character predicate `σ ∈ P`. -/
  pred : P
  /-- Counter guard `ψ ∈ Guard(C)`. -/
  guard : Guard C
  /-- Counter action `θ ∈ Action(C)`. -/
  action : Action C
  /-- Destination state `q`. -/
  dst : Q

/-- A *nondeterministic symbolic counter automaton* (CA) `M = (Q, Σ, C, q_init, Δ, F)` over an
effective Boolean algebra `B` (`main.tex:462-470`). The Boolean predicate `isFinalState` records
state-level finality so that non-final states remain rejecting even when `C` is empty; for every
accepting state `q`, `acceptGuard q` gives the acceptance guard `F(q)`. -/
structure CounterAutomaton {A : Type u} {P : Type v} (B : EffectiveBooleanAlgebra A P)
    (Q : Type*) (C : Type w) where
  /-- Initial state `q_init`. -/
  init : Q
  /-- Transition list `Δ`. -/
  transitions : List (Transition Q P C)
  /-- Whether state `q` is eligible to accept (`q ∈ F` in Algorithm 1, `main.tex:986`). -/
  isFinalState : Q → Bool
  /-- Acceptance guard `F : Q → Guard(C)`. -/
  acceptGuard : Q → Guard C

namespace CounterAutomaton

variable {A : Type u} {P : Type v} {B : EffectiveBooleanAlgebra A P}
  {Q : Type*} {C : Type w}

/-- A configuration `(q, α) ∈ Q × Assign(C)` of a CA (`main.tex:474-475`). -/
abbrev Config (Q : Type*) (C : Type w) := Q × Assign C

/-- The initial assignment `α_init(c) = 0` (`main.tex:491-492`). -/
@[expose]
def initAssign : Assign C := fun _ ↦ 0

@[simp] theorem initAssign_apply (c : C) : (initAssign : Assign C) c = 0 := rfl

/-- The initial configuration `(q_init, α_init)` (`main.tex:491-492`). -/
@[expose]
def initConfig (M : CounterAutomaton B Q C) : Config Q C :=
  (M.init, initAssign)

@[simp] theorem initConfig_fst (M : CounterAutomaton B Q C) : M.initConfig.1 = M.init := rfl
@[simp] theorem initConfig_snd (M : CounterAutomaton B Q C) : M.initConfig.2 = initAssign := rfl

theorem initConfig_eq (M : CounterAutomaton B Q C) : M.initConfig = (M.init, initAssign) := rfl

/-- A configuration `(q, α)` is final iff `q` is a final state and `α ⊨ F(q)`
(`main.tex:492-493`, `986-988`). -/
@[expose]
def IsFinal (M : CounterAutomaton B Q C) (cfg : Config Q C) : Prop :=
  M.isFinalState cfg.1 = true ∧ Guard.Satisfies cfg.2 (M.acceptGuard cfg.1)

theorem isFinal_iff (M : CounterAutomaton B Q C) (cfg : Config Q C) :
    M.IsFinal cfg ↔ M.isFinalState cfg.1 = true ∧ Guard.Satisfies cfg.2 (M.acceptGuard cfg.1) :=
  Iff.rfl

/-- Single-character transition relation `(p, α) →_{(M, a)} (q, β)` (`main.tex:475-481`). -/
@[expose]
def Step (M : CounterAutomaton B Q C) (cfg₁ : Config Q C) (a : A) (cfg₂ : Config Q C) : Prop :=
  ∃ t ∈ M.transitions,
    t.src = cfg₁.1 ∧ t.dst = cfg₂.1 ∧
    Guard.Satisfies cfg₁.2 t.guard ∧
    a ∈ B.denote t.pred ∧
    cfg₂.2 = Action.apply t.action cfg₁.2

/-- Labelled transition system induced by a counter automaton on its configurations. -/
@[expose]
def toLTS (M : CounterAutomaton B Q C) : LTS (Config Q C) A where
  Tr := M.Step

/-- A configuration is *reachable* if `(q_init, α_init) →_w cfg` for some string `w`
(`main.tex:493-495`). -/
@[expose]
def Reachable (M : CounterAutomaton B Q C) (cfg : Config Q C) : Prop :=
  ∃ w : List A, M.toLTS.MTr M.initConfig w cfg

/-- `CounterAutomaton` is a `Cslib.Automata.Acceptor` (`main.tex:495-497`). -/
instance instAcceptor : Acceptor (CounterAutomaton B Q C) A where
  Accepts M w := ∃ cfg, M.toLTS.MTr M.initConfig w cfg ∧ M.IsFinal cfg

theorem mem_language_iff (M : CounterAutomaton B Q C) (w : List A) :
    w ∈ Acceptor.language M ↔ ∃ cfg, M.toLTS.MTr M.initConfig w cfg ∧ M.IsFinal cfg :=
  Iff.rfl

/-! ### Super-Configurations (`main.tex:573-596`) -/

/-- A *super-configuration* is a set of configurations (`main.tex:577-578`). -/
abbrev SuperConfig (Q : Type*) (C : Type w) := Set (Config Q C)

/-- Single-character super-configuration transition `S ⇒_{(M, a)} S'` (`main.tex:581-585`). -/
def superStep (M : CounterAutomaton B Q C) (a : A) (S : SuperConfig Q C) : SuperConfig Q C :=
  {cfg₂ | ∃ cfg₁ ∈ S, M.Step cfg₁ a cfg₂}

/-- Multi-character super-configuration transition `S ⇒_{(M, w)} S'` (`main.tex:586-589`). -/
def superRun (M : CounterAutomaton B Q C) (w : List A) (S : SuperConfig Q C) : SuperConfig Q C :=
  w.foldl (fun acc a ↦ M.superStep a acc) S

/-- Initial super-configuration `S_init = {(q_init, α_init)}` (`main.tex:594`). -/
@[expose]
def initSuperConfig (M : CounterAutomaton B Q C) : SuperConfig Q C :=
  {M.initConfig}

theorem mem_initSuperConfig_iff (M : CounterAutomaton B Q C) (cfg : Config Q C) :
    cfg ∈ M.initSuperConfig ↔ cfg = M.initConfig := Set.mem_singleton_iff

@[simp]
theorem superRun_nil (M : CounterAutomaton B Q C) (S : SuperConfig Q C) :
    M.superRun [] S = S := by
  simp [superRun]

@[simp]
theorem superRun_cons (M : CounterAutomaton B Q C) (a : A) (w : List A) (S : SuperConfig Q C) :
    M.superRun (a :: w) S = M.superRun w (M.superStep a S) := by
  simp [superRun]

theorem superRun_append (M : CounterAutomaton B Q C) (w₁ w₂ : List A) (S : SuperConfig Q C) :
    M.superRun (w₁ ++ w₂) S = M.superRun w₂ (M.superRun w₁ S) := by
  simp [superRun, List.foldl_append]

theorem mem_superStep_iff (M : CounterAutomaton B Q C) (a : A) (S : SuperConfig Q C)
    (cfg₂ : Config Q C) :
    cfg₂ ∈ M.superStep a S ↔ ∃ cfg₁ ∈ S, M.Step cfg₁ a cfg₂ := Iff.rfl

/-- Characterization of `superRun` via multi-step transitions `MTr` (`main.tex:592-593`). -/
theorem mem_superRun_iff (M : CounterAutomaton B Q C) (w : List A) (S : SuperConfig Q C)
    (cfg₂ : Config Q C) :
    cfg₂ ∈ M.superRun w S ↔ ∃ cfg₁ ∈ S, M.toLTS.MTr cfg₁ w cfg₂ := by
  induction w generalizing S with
  | nil =>
    simp only [superRun_nil, LTS.MTr.nil_iff]
    constructor
    · intro h; exact ⟨cfg₂, h, rfl⟩
    · rintro ⟨cfg₁, h₁, rfl⟩; exact h₁
  | cons a w ih =>
    rw [superRun_cons, ih]
    constructor
    · rintro ⟨cfgm, ⟨cfg₁, h₁, hstep⟩, hmtr⟩
      exact ⟨cfg₁, h₁, LTS.MTr.stepL hstep hmtr⟩
    · rintro ⟨cfg₁, h₁, hmtr⟩
      rw [LTS.MTr.cons_iff] at hmtr
      obtain ⟨cfgm, hstep, hmtr'⟩ := hmtr
      exact ⟨cfgm, ⟨cfg₁, h₁, hstep⟩, hmtr'⟩

/-- Equivalence between `{(p, α)} ⇒_w T` and `(p, α) →_w (q, β)` (`main.tex:592-593`). -/
theorem mem_superRun_singleton_iff (M : CounterAutomaton B Q C) (w : List A)
    (cfg₁ cfg₂ : Config Q C) :
    cfg₂ ∈ M.superRun w {cfg₁} ↔ M.toLTS.MTr cfg₁ w cfg₂ := by
  rw [mem_superRun_iff]
  simp

/-- A word `w` is accepted by `M` iff `M.superRun w {M.initConfig}` contains a final
configuration (`main.tex:593-595`). -/
theorem mem_language_iff_superRun (M : CounterAutomaton B Q C) (w : List A) :
    w ∈ Acceptor.language M ↔ ∃ cfg ∈ M.superRun w M.initSuperConfig, M.IsFinal cfg := by
  simp only [mem_language_iff, initSuperConfig, mem_superRun_singleton_iff]

/-! ### Counter Scopes, Transition Types, and Flat Counter Automata (`main.tex:625-688`) -/

/-- Inductive scope `Q_i ⊆ Q` of a counter variable `c : C` (`main.tex:625-631`). -/
inductive InScope (M : CounterAutomaton B Q C) (c : C) : Q → Prop where
  /-- Rule (1): a transition entering `q` resets counter `c`. -/
  | of_reset {t : Transition Q P C} (ht : t ∈ M.transitions) (hact : t.action c = .reset) :
      InScope M c t.dst
  /-- Rule (2): a transition from `p ∈ Q_i` to `q` does not deactivate `c`. -/
  | of_step {t : Transition Q P C} (ht : t ∈ M.transitions) (hp : InScope M c t.src)
      (hact : t.action c ≠ .inact) :
      InScope M c t.dst

/-- The five transition types T0–T4 for a counter variable with bounds `(l, h)`
(`main.tex:638-651`). -/
inductive TransitionType : Type where
  /-- T0: `(⊤, nop)`. -/
  | t0 : TransitionType
  /-- T1: `(⊤, reset)`. -/
  | t1 : TransitionType
  /-- T2: `(c < h, inc)`. -/
  | t2 : TransitionType
  /-- T3: `(l ≤ c, reset)`. -/
  | t3 : TransitionType
  /-- T4: `(l ≤ c, inact)`. -/
  | t4 : TransitionType
  deriving DecidableEq

/-- The guard-action pair `(ψ(c), θ(c))` associated with a transition type for bounds `(l, h)`
(`main.tex:645-650`). -/
@[expose]
def TransitionType.pair (l : ℕ) (h : ℕ∞) : TransitionType → CounterPred × CounterOp
  | .t0 => (.top, .nop)
  | .t1 => (.top, .reset)
  | .t2 => (.ltUpper h, .inc)
  | .t3 => (.geLower l, .reset)
  | .t4 => (.geLower l, .inact)

@[simp] theorem TransitionType.pair_t0 (l : ℕ) (h : ℕ∞) :
    TransitionType.t0.pair l h = (.top, .nop) := rfl
@[simp] theorem TransitionType.pair_t1 (l : ℕ) (h : ℕ∞) :
    TransitionType.t1.pair l h = (.top, .reset) := rfl
@[simp] theorem TransitionType.pair_t2 (l : ℕ) (h : ℕ∞) :
    TransitionType.t2.pair l h = (.ltUpper h, .inc) := rfl
@[simp] theorem TransitionType.pair_t3 (l : ℕ) (h : ℕ∞) :
    TransitionType.t3.pair l h = (.geLower l, .reset) := rfl
@[simp] theorem TransitionType.pair_t4 (l : ℕ) (h : ℕ∞) :
    TransitionType.t4.pair l h = (.geLower l, .inact) := rfl

/-- Property 1 (`property:transition`, `main.tex:656-672`): every transition's guard-action pair
for each counter `c` is determined by whether source and target lie in `Q_c`. -/
@[expose]
def SatisfiesTransitionProperty (M : CounterAutomaton B Q C)
    (low : C → ℕ) (high : C → ℕ∞) : Prop :=
  ∀ t ∈ M.transitions, ∀ c : C,
    let p := (t.guard c, t.action c)
    (¬ M.InScope c t.src ∧ ¬ M.InScope c t.dst → p = TransitionType.t0.pair (low c) (high c)) ∧
    (¬ M.InScope c t.src ∧ M.InScope c t.dst → p = TransitionType.t1.pair (low c) (high c)) ∧
    (M.InScope c t.src ∧ M.InScope c t.dst →
      p = TransitionType.t0.pair (low c) (high c) ∨
      p = TransitionType.t2.pair (low c) (high c) ∨
      p = TransitionType.t3.pair (low c) (high c)) ∧
    (M.InScope c t.src ∧ ¬ M.InScope c t.dst → p = TransitionType.t4.pair (low c) (high c))

/-- Property 2 (`property:scope`, `main.tex:675-678`): for every reachable configuration `(q, α)`
and counter `c`, `α c ≠ 0 ↔ q ∈ Q_c`. -/
@[expose]
def SatisfiesScopeProperty (M : CounterAutomaton B Q C) : Prop :=
  ∀ cfg : Config Q C, M.Reachable cfg → ∀ c : C, cfg.2 c ≠ 0 ↔ M.InScope c cfg.1

/-- Property 2 follows from Property 1 whenever the initial state lies outside every counter
scope (`main.tex:656-678`). -/
theorem satisfiesScopeProperty_of_transitionProperty {M : CounterAutomaton B Q C}
    {low : C → ℕ} {high : C → ℕ∞}
    (htr : M.SatisfiesTransitionProperty low high)
    (hinit : ∀ c : C, ¬ M.InScope c M.init) :
    M.SatisfiesScopeProperty := by
  intro cfg ⟨w, hmtr⟩
  suffices ∀ cfg₁ cfg₂, M.toLTS.MTr cfg₁ w cfg₂ →
      (∀ c, cfg₁.2 c ≠ 0 ↔ M.InScope c cfg₁.1) →
      (∀ c, cfg₂.2 c ≠ 0 ↔ M.InScope c cfg₂.1) by
    refine this M.initConfig cfg hmtr (fun c ↦ ?_)
    simp [initConfig, initAssign, hinit c]
  clear hmtr
  induction w with
  | nil =>
    intro cfg₁ cfg₂ hmtr h₁
    cases hmtr
    exact h₁
  | cons a w ih =>
    intro cfg₁ cfg₂ hmtr h₁
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨cfgm, ⟨t, ht, hsrc, hdst, _, _, hact⟩, hmtr'⟩ := hmtr
    refine ih cfgm cfg₂ hmtr' (fun c ↦ ?_)
    have hprop := htr t ht c
    rw [hact, Action.apply_eval, ← hdst]
    by_cases hs : M.InScope c t.src <;> by_cases hd : M.InScope c t.dst
    · rcases hprop.2.2.1 ⟨hs, hd⟩ with h | h | h
      · have hθ : t.action c = .nop := congrArg Prod.snd h
        rw [hθ, CounterOp.apply_nop]
        exact ⟨fun _ ↦ hd, fun _ ↦ (h₁ c).mpr (hsrc ▸ hs)⟩
      · have hθ : t.action c = .inc := congrArg Prod.snd h
        rw [hθ, CounterOp.apply_inc]
        exact ⟨fun _ ↦ hd, fun _ ↦ Nat.succ_ne_zero _⟩
      · have hθ : t.action c = .reset := congrArg Prod.snd h
        rw [hθ, CounterOp.apply_reset]
        exact ⟨fun _ ↦ hd, fun _ ↦ one_ne_zero⟩
    · have hθ : t.action c = .inact := congrArg Prod.snd (hprop.2.2.2 ⟨hs, hd⟩)
      rw [hθ, CounterOp.apply_inact]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hd⟩
    · have hθ : t.action c = .reset := congrArg Prod.snd (hprop.2.1 ⟨hs, hd⟩)
      rw [hθ, CounterOp.apply_reset]
      exact ⟨fun _ ↦ hd, fun _ ↦ one_ne_zero⟩
    · have hθ : t.action c = .nop := congrArg Prod.snd (hprop.1 ⟨hs, hd⟩)
      rw [hθ, CounterOp.apply_nop]
      have h0 : cfg₁.2 c = 0 := by
        by_contra hne
        exact hs (hsrc ▸ (h₁ c).mp hne)
      rw [h0]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hd⟩

/-- A CA is *flat* if every state belongs to the scope of at most one counter variable
(`main.tex:680-681`). -/
@[expose]
def IsFlatCA (M : CounterAutomaton B Q C) : Prop :=
  ∀ q : Q, ∀ c₁ c₂ : C, M.InScope c₁ q → M.InScope c₂ q → c₁ = c₂

/-- A CA is *replicating* if some state `p ∈ Q_c` has two distinct outgoing transitions in `Δ`
whose actions on `c` belong to `{nop, inc}` and whose character predicates have nonempty
intersection (`main.tex:887-891`). -/
@[expose]
def IsReplicating (M : CounterAutomaton B Q C) : Prop :=
  ∃ (c : C) (p : Q), M.InScope c p ∧
    ∃ (i j : Fin M.transitions.length), i ≠ j ∧
      (M.transitions[i]).src = p ∧ (M.transitions[j]).src = p ∧
      ((M.transitions[i]).action c = .nop ∨ (M.transitions[i]).action c = .inc) ∧
      ((M.transitions[j]).action c = .nop ∨ (M.transitions[j]).action c = .inc) ∧
      (B.denote (M.transitions[i]).pred ∩ B.denote (M.transitions[j]).pred).Nonempty

end CounterAutomaton

end Papers.arxiv_2606_26679
