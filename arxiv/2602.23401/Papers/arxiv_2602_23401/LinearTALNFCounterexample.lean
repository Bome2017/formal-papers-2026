module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Counterexample to the Linear-Size Claim of Lemma 3.1

This module formally refutes the `O(|P|)` (and `O(grammarSize g)`) size claim in Lemma 3.1
(`lem:talnf`, `main.tex:289-342`) of Alpay & Sarioglu (`arXiv:2602.23401`).

For every `k ≥ 1`, the linear CFG `talnfCounterexample k` over `Fin k ⊕ Fin k` has
`numProductions ≤ 3 * k`, `grammarSize ≤ 9 * k`, and language
`{ [a_i, b_j] : 0 ≤ i < j < k }`. Any equivalent TALNF grammar `g'` induces a bipartite
covering of the complete graph `K_k` of total vertex weight `≤ numProductions g'`; by Hansel's
lemma (1964), `k * Real.log k ≤ Real.log 2 * numProductions g'`. Consequently, no linear size
bound `O(|P|)` or `O(grammarSize g)` can hold for general linear CFGs into TALNF.

Sharp positive repairs for both unit-free/`ε`-free and general finite linear CFGs are proved
in `Papers.arxiv_2602_23401.LinearTALNF`.
-/

namespace Papers.arxiv_2602_23401

public section

private theorem not_derivesIn_zero_nt_terminal {T : Type*} {g : ContextFreeGrammar T}
    (A : g.NT) (w : List T) (h : DerivesIn g 0 [.nonterminal A] (w.map .terminal)) : False := by
  generalize hs : [Symbol.nonterminal A] = s at h
  generalize ht : w.map Symbol.terminal = t at h
  cases h
  rw [← hs] at ht
  cases w <;> simp at ht

private theorem derivesIn_succ_elim {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    {u v : List (Symbol T g.NT)} (h : DerivesIn g (m + 1) u v) :
    ∃ mid, g.Produces u mid ∧ DerivesIn g m mid v := by
  cases h with
  | head hp hr => exact ⟨_, hp, hr⟩

/-- Counterexample linear CFG `G_k` over `Fin k ⊕ Fin k` with nonterminals `Option (Fin k)`
(`none` = start symbol `S`, `some i` = `A_i`) and productions:
- `S → a_i A_{i+1}` for `i + 1 < k`,
- `A_i → A_{i+1}` for `i + 1 < k`,
- `A_j → b_j` for all `j : Fin k`.
Its language is `{ [a_i, b_j] : i < j }` while `|P_k| ≤ 3 k` and `grammarSize G_k ≤ 9 k`. -/
def talnfCounterexample (k : ℕ) : ContextFreeGrammar (Fin k ⊕ Fin k) where
  NT := Option (Fin k)
  initial := none
  rules :=
    let startRules : Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))) :=
      Finset.univ.biUnion fun i : Fin k ↦
        if h : i.1 + 1 < k then
          {⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, h⟩)]⟩}
        else ∅
    let unitRules : Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))) :=
      Finset.univ.biUnion fun i : Fin k ↦
        if h : i.1 + 1 < k then
          {⟨some i, [.nonterminal (some ⟨i.1 + 1, h⟩)]⟩}
        else ∅
    let termRules : Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))) :=
      Finset.univ.image fun j : Fin k ↦ ⟨some j, [.terminal (.inr j)]⟩
    startRules ∪ unitRules ∪ termRules

private theorem mem_talnfCounterexample_rules {k : ℕ}
    {r : ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))} :
    r ∈ (talnfCounterexample k).rules ↔
      (∃ (i : Fin k) (h : i.1 + 1 < k),
        r = ⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, h⟩)]⟩) ∨
      (∃ (i : Fin k) (h : i.1 + 1 < k),
        r = ⟨some i, [.nonterminal (some ⟨i.1 + 1, h⟩)]⟩) ∨
      (∃ j : Fin k, r = ⟨some j, [.terminal (.inr j)]⟩) := by
  unfold talnfCounterexample
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨j, rfl⟩)
    · split_ifs at hi with h
      · exact Or.inl ⟨i, h, Finset.mem_singleton.mp hi⟩
      · exact absurd hi (Finset.notMem_empty _)
    · split_ifs at hi with h
      · exact Or.inr (Or.inl ⟨i, h, Finset.mem_singleton.mp hi⟩)
      · exact absurd hi (Finset.notMem_empty _)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
  · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, by simp [h]⟩)
    · exact Or.inl (Or.inr ⟨i, by simp [h]⟩)
    · exact Or.inr ⟨j, rfl⟩

/-- Every `talnfCounterexample k` is a linear CFG. -/
theorem talnfCounterexample_isLinear (k : ℕ) : IsLinearCFG (talnfCounterexample k) := by
  rw [isLinearCFG_iff]
  intro r hr
  rw [isLinearRule_iff]
  rcases mem_talnfCounterexample_rules.mp hr with
    ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inr ⟨[.inl i], [], some ⟨i.1 + 1, h⟩, rfl⟩
  · exact Or.inr ⟨[], [], some ⟨i.1 + 1, h⟩, rfl⟩
  · exact Or.inl ⟨[.inr j], rfl⟩

/-- Production count bound for `talnfCounterexample k`: `|P_k| ≤ 3 * k`. -/
theorem talnfCounterexample_numProductions_le (k : ℕ) :
    numProductions (talnfCounterexample k) ≤ 3 * k := by
  rw [numProductions_eq_card]
  unfold talnfCounterexample
  dsimp only
  have h1 : (Finset.univ.biUnion fun i : Fin k ↦
      if h : i.1 + 1 < k then
        ({⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
          Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
      else ∅).card ≤ k := by
    calc _ ≤ ∑ i : Fin k, (if h : i.1 + 1 < k then
          ({⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
            Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
      _ = k := by simp
  have h2 : (Finset.univ.biUnion fun i : Fin k ↦
      if h : i.1 + 1 < k then
        ({⟨some i, [.nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
          Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
      else ∅).card ≤ k := by
    calc _ ≤ ∑ i : Fin k, (if h : i.1 + 1 < k then
          ({⟨some i, [.nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
            Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
      _ = k := by simp
  have h3 : (Finset.univ.image fun j : Fin k ↦
      (⟨some j, [.terminal (.inr j)]⟩ :
        ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k)))).card ≤ k :=
    Nat.le_trans Finset.card_image_le (by simp)
  have hu1 := Finset.card_union_le
    (Finset.univ.biUnion fun i : Fin k ↦
      if h : i.1 + 1 < k then
        ({⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
          Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
      else ∅)
    (Finset.univ.biUnion fun i : Fin k ↦
      if h : i.1 + 1 < k then
        ({⟨some i, [.nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
          Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
      else ∅)
  have hu2 := Finset.card_union_le
    ((Finset.univ.biUnion fun i : Fin k ↦
      if h : i.1 + 1 < k then
        ({⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
          Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
      else ∅) ∪
    (Finset.univ.biUnion fun i : Fin k ↦
      if h : i.1 + 1 < k then
        ({⟨some i, [.nonterminal (some ⟨i.1 + 1, h⟩)]⟩} :
          Finset (ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
      else ∅))
    (Finset.univ.image fun j : Fin k ↦
      (⟨some j, [.terminal (.inr j)]⟩ :
        ContextFreeRule (Fin k ⊕ Fin k) (Option (Fin k))))
  omega

/-- Description-size bound for `talnfCounterexample k`: `grammarSize G_k ≤ 9 * k`. -/
theorem talnfCounterexample_grammarSize_le (k : ℕ) :
    grammarSize (talnfCounterexample k) ≤ 9 * k := by
  rw [grammarSize_eq_sum]
  have hlen : ∀ r ∈ (talnfCounterexample k).rules, 1 + r.output.length ≤ 3 := by
    intro r hr
    rcases mem_talnfCounterexample_rules.mp hr with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact Nat.le_refl 3
    · exact Nat.le_succ 2
    · exact Nat.le_succ 2
  calc ∑ r ∈ (talnfCounterexample k).rules, (1 + r.output.length)
      ≤ ∑ _r ∈ (talnfCounterexample k).rules, 3 := Finset.sum_le_sum hlen
    _ = (talnfCounterexample k).rules.card * 3 := by simp
    _ ≤ 3 * k * 3 := Nat.mul_le_mul_right 3 (talnfCounterexample_numProductions_le k)
    _ = 9 * k := by omega

private theorem talnfCounterexample_some_derives {k : ℕ} (i j : Fin k) (hij : i.1 ≤ j.1) :
    (talnfCounterexample k).Derives [.nonterminal (some i)] [.terminal (.inr j)] := by
  have haux : ∀ d (i : Fin k), i.1 + d = j.1 →
      (talnfCounterexample k).Derives [.nonterminal (some i)] [.terminal (.inr j)] := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have heq : i = j := Fin.ext (by omega)
      subst heq
      have hr : ⟨some i, [.terminal (.inr i)]⟩ ∈ (talnfCounterexample k).rules :=
        mem_talnfCounterexample_rules.mpr (Or.inr (Or.inr ⟨i, rfl⟩))
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < k := by omega
      let i' : Fin k := ⟨i.1 + 1, hlt⟩
      have hr : ⟨some i, [.nonterminal (some i')]⟩ ∈ (talnfCounterexample k).rules :=
        mem_talnfCounterexample_rules.mpr (Or.inr (Or.inl ⟨i, hlt, rfl⟩))
      have hp : (talnfCounterexample k).Produces [.nonterminal (some i)] [.nonterminal (some i')] :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
      exact hp.trans_derives (ih i' (by dsimp [i']; omega))
  exact haux (j.1 - i.1) i (by omega)

private theorem talnfCounterexample_some_sound {k : ℕ} :
    ∀ (m : ℕ) (i : Fin k) (w : List (Fin k ⊕ Fin k)),
      DerivesIn (talnfCounterexample k) m [.nonterminal (some i)] (w.map .terminal) →
      ∃ j : Fin k, i.1 ≤ j.1 ∧ w = [.inr j]
  | 0, i, w, h => absurd h (not_derivesIn_zero_nt_terminal (g := talnfCounterexample k) (some i) w)
  | m + 1, i, w, h => by
    obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim h
    obtain ⟨r, hr, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
    rcases mem_talnfCounterexample_rules.mp hr with
      ⟨_, _, rfl⟩ | ⟨i', h', rfl⟩ | ⟨j, rfl⟩
    · cases hin
    · have hi : i' = i := Option.some.inj hin
      subst hi hout
      obtain ⟨j, hle, hw⟩ := talnfCounterexample_some_sound m ⟨i'.1 + 1, h'⟩ w hrest
      exact ⟨j, by dsimp at hle; omega, hw⟩
    · have hj : j = i := Option.some.inj hin
      subst hj hout
      have hmap :=
        (ContextFreeGrammar.derives_map_terminal_iff
          (w := [Sum.inr j])).mp hrest.to_derives
      have hw : w = [.inr j] :=
        List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
      exact ⟨j, le_rfl, hw⟩

/-- Exact language of `talnfCounterexample k`: `{ [a_i, b_j] : i < j }`. -/
theorem talnfCounterexample_language (k : ℕ) (w : List (Fin k ⊕ Fin k)) :
    w ∈ (talnfCounterexample k).language ↔
      ∃ i j : Fin k, i.1 < j.1 ∧ w = [.inl i, .inr j] := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := DerivesIn.of_derives h
    cases m with
    | zero => exact absurd hm (not_derivesIn_zero_nt_terminal _ w)
    | succ m' =>
      obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim hm
      obtain ⟨r, hr, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      rcases mem_talnfCounterexample_rules.mp hr with
        ⟨i, hlt, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · subst hout
        have hrest' : DerivesIn (talnfCounterexample k) m'
            ([.terminal (.inl i)] ++ [.nonterminal (some ⟨i.1 + 1, hlt⟩)])
            (w.map .terminal) := hrest
        obtain ⟨k₁, k₂, x, y, -, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
        obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
        have hw₁ : w₁ = [.inl i] := by
          have hm1 :=
            (ContextFreeGrammar.derives_map_terminal_iff
              (w := [Sum.inl i])).mp hx.to_derives
          exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hm1
        obtain ⟨j, hle, hw₂⟩ := talnfCounterexample_some_sound k₂ ⟨i.1 + 1, hlt⟩ w₂ hy
        exact ⟨i, j, by dsimp at hle; omega, by rw [htr, hw₁, hw₂]; rfl⟩
      · cases hin
      · cases hin
  · rintro ⟨i, j, hij, rfl⟩
    have hlt : i.1 + 1 < k := by omega
    have hr : ⟨none, [.terminal (.inl i), .nonterminal (some ⟨i.1 + 1, hlt⟩)]⟩ ∈
        (talnfCounterexample k).rules :=
      mem_talnfCounterexample_rules.mpr (Or.inl ⟨i, hlt, rfl⟩)
    have hp : (talnfCounterexample k).Produces [.nonterminal (talnfCounterexample k).initial]
        ([.terminal (.inl i)] ++ [.nonterminal (some ⟨i.1 + 1, hlt⟩)]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
    have htail := talnfCounterexample_some_derives ⟨i.1 + 1, hlt⟩ j (by dsimp; omega)
    have happ := ContextFreeGrammar.Derives.append
      (ContextFreeGrammar.Derives.refl [.terminal (.inl i)]) htail
    exact hp.trans_derives happ

/-- Number of terminal symbols in a sentential form. -/
private def terminalCount {T N : Type*} (s : List (Symbol T N)) : ℕ :=
  (s.filter fun sym ↦ match sym with | .terminal _ => true | .nonterminal _ => false).length

private theorem terminalCount_append {T N : Type*} (u v : List (Symbol T N)) :
    terminalCount (u ++ v) = terminalCount u + terminalCount v := by
  simp [terminalCount, List.filter_append]

private theorem terminalCount_map_terminal {T N : Type*} (w : List T) :
    terminalCount (N := N) (w.map .terminal) = w.length := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    unfold terminalCount at ih ⊢
    simp [ih]

private theorem talnf_produces_terminalCount {T : Type*} {g : ContextFreeGrammar T}
    (htal : IsTALNF g) (hnoeps : ⟨g.initial, []⟩ ∉ g.rules)
    {u v : List (Symbol T g.NT)} (hp : g.Produces u v) :
    terminalCount v = terminalCount u + 1 := by
  obtain ⟨r, hr, hrw⟩ := hp
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  have hr_tc : terminalCount r.output = 1 := by
    rcases htal.rule hr with ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨B, a, hout⟩ | ⟨hinit, hout⟩
    · simp [terminalCount, hout]
    · simp [terminalCount, hout]
    · simp [terminalCount, hout]
    · exfalso
      rcases r with ⟨inp, out⟩
      dsimp only at hinit hout
      subst hinit hout
      exact hnoeps hr
  simp only [terminalCount_append, hr_tc]
  have hnt : terminalCount (T := T) [.nonterminal r.input] = 0 := by simp [terminalCount]
  omega

private theorem talnf_derivesIn_terminalCount {T : Type*} {g : ContextFreeGrammar T}
    (htal : IsTALNF g) (hnoeps : ⟨g.initial, []⟩ ∉ g.rules) :
    ∀ {m : ℕ} {u v : List (Symbol T g.NT)},
      DerivesIn g m u v → terminalCount v = terminalCount u + m
  | 0, _, _, .refl _ => by omega
  | m + 1, _, _, .head hp hrest => by
    have h1 := talnf_produces_terminalCount htal hnoeps hp
    have h2 := talnf_derivesIn_terminalCount htal hnoeps hrest
    omega

private theorem talnf_derives_singleton_iff {T : Type*} {g : ContextFreeGrammar T}
    (htal : IsTALNF g) (hnoeps : ⟨g.initial, []⟩ ∉ g.rules) (X : g.NT) (a : T) :
    g.Derives [.nonterminal X] [.terminal a] ↔ ⟨X, [.terminal a]⟩ ∈ g.rules := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := DerivesIn.of_derives h
    have htc := talnf_derivesIn_terminalCount htal hnoeps hm
    have hm1 : m = 1 := by
      have hL : terminalCount (T := T) (N := g.NT) [.terminal a] = 1 := by simp [terminalCount]
      have hR : terminalCount (T := T) (N := g.NT) [.nonterminal X] = 0 := by simp [terminalCount]
      omega
    subst hm1
    obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim hm
    cases hrest with
    | refl =>
      obtain ⟨r, hr, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      rcases r with ⟨inp, out⟩
      dsimp only at hin hout
      subst hin hout
      exact hr
  · intro hr
    exact ContextFreeGrammar.Produces.single
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)

private theorem talnf_derives_pair {T : Type*} {g : ContextFreeGrammar T}
    (htal : IsTALNF g) (hnoeps : ⟨g.initial, []⟩ ∉ g.rules) (a b : T)
    (h : [a, b] ∈ g.language) :
    (∃ X : g.NT, ⟨g.initial, [.terminal a, .nonterminal X]⟩ ∈ g.rules ∧
      ⟨X, [.terminal b]⟩ ∈ g.rules) ∨
    (∃ X : g.NT, ⟨g.initial, [.nonterminal X, .terminal b]⟩ ∈ g.rules ∧
      ⟨X, [.terminal a]⟩ ∈ g.rules) := by
  rw [ContextFreeGrammar.mem_language_iff] at h
  obtain ⟨m, hm⟩ := DerivesIn.of_derives h
  have htc := talnf_derivesIn_terminalCount htal hnoeps hm
  have hm2 : m = 2 := by
    have hL : terminalCount (T := T) (N := g.NT) ([a, b].map .terminal) = 2 := by
      rw [terminalCount_map_terminal]; rfl
    have hR : terminalCount (T := T) (N := g.NT) [.nonterminal g.initial] = 0 := by
      simp [terminalCount]
    omega
  subst hm2
  obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim hm
  obtain ⟨r, hr, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
  rcases r with ⟨inp, out⟩
  dsimp only at hin hout
  subst hin hout
  rcases htal.rule hr with ⟨c, hout⟩ | ⟨c, X, hout⟩ | ⟨X, c, hout⟩ | ⟨-, hout⟩
  · dsimp only at hout; subst hout
    have hmap :=
      (ContextFreeGrammar.derives_map_terminal_iff (w := [c])).mp hrest.to_derives
    have hlen := congrArg List.length hmap
    simp at hlen
  · dsimp only at hout; subst hout
    have hrest' : DerivesIn g 1 ([.terminal c] ++ [.nonterminal X]) ([a, b].map .terminal) :=
      hrest
    obtain ⟨k₁, k₂, x, y, -, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
    obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
    have hw₁ : w₁ = [c] := by
      have hm1 := (ContextFreeGrammar.derives_map_terminal_iff (w := [c])).mp hx.to_derives
      exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hm1
    rw [hw₁] at htr
    have hca : c = a ∧ w₂ = [b] := by
      cases htr; exact ⟨rfl, rfl⟩
    rcases hca with ⟨rfl, rfl⟩
    have hXb : ⟨X, [.terminal b]⟩ ∈ g.rules :=
      (talnf_derives_singleton_iff htal hnoeps X b).mp hy.to_derives
    exact Or.inl ⟨X, hr, hXb⟩
  · dsimp only at hout; subst hout
    have hrest' : DerivesIn g 1 ([.nonterminal X] ++ [.terminal c]) ([a, b].map .terminal) :=
      hrest
    obtain ⟨k₁, k₂, x, y, -, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
    obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
    have hw₂ : w₂ = [c] := by
      have hm2' := (ContextFreeGrammar.derives_map_terminal_iff (w := [c])).mp hy.to_derives
      exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hm2'
    rw [hw₂] at htr
    have hcb : w₁ = [a] ∧ c = b := by
      cases w₁ with
      | nil => simp at htr
      | cons u rest =>
        cases rest with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at htr
          exact ⟨by rw [htr.1], htr.2.symm⟩
        | cons _ _ => simp at htr
    rcases hcb with ⟨rfl, rfl⟩
    have hXa : ⟨X, [.terminal a]⟩ ∈ g.rules :=
      (talnf_derives_singleton_iff htal hnoeps X a).mp hx.to_derives
    exact Or.inr ⟨X, hr, hXa⟩
  · dsimp only at hout; subst hout
    exact absurd hr hnoeps

/-- **Hansel's biclique-cover lemma (1964)**: if a finite family of bipartite graphs
`(L t, R t)` (`t ∈ I`) covers every ordered pair `(i, j)` of `Fin k` with `i < j` while
preserving `Disjoint (L t) (R t)` for each `t`, then
`k * Real.log k ≤ Real.log 2 * ∑ t ∈ I, (|L t| + |R t|)`. -/
private theorem hansel_biclique_cover {ι : Type*} {k : ℕ} (hk : 1 ≤ k)
    (I : Finset ι) (L R : ι → Finset (Fin k))
    (hdisj : ∀ t ∈ I, Disjoint (L t) (R t))
    (hcover : ∀ i j : Fin k, i.1 < j.1 → ∃ t ∈ I, i ∈ L t ∧ j ∈ R t) :
    (k : ℝ) * Real.log k ≤
      Real.log 2 * ((∑ t ∈ I, ((L t).card + (R t).card) : ℕ) : ℝ) := by
  classical
  let d : Fin k → ℕ := fun v ↦ (I.filter fun t ↦ v ∈ L t ∨ v ∈ R t).card
  let C : Fin k → Finset (I → Bool) := fun v ↦
    Finset.univ.filter fun f ↦
      ∀ t : I, (v ∈ L t.1 → f t = false) ∧ (v ∈ R t.1 → f t = true)
  have hC_disj : ∀ u v : Fin k, u ≠ v → Disjoint (C u) (C v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro f hfu hfv
    have hlt : u.1 < v.1 ∨ v.1 < u.1 := by
      have : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      omega
    rcases hlt with h1 | h2
    · obtain ⟨t, ht, huL, hvR⟩ := hcover u v h1
      have h1' := ((Finset.mem_filter.mp hfu).2 ⟨t, ht⟩).1 huL
      have h2' := ((Finset.mem_filter.mp hfv).2 ⟨t, ht⟩).2 hvR
      rw [h1'] at h2'; cases h2'
    · obtain ⟨t, ht, hvL, huR⟩ := hcover v u h2
      have h1' := ((Finset.mem_filter.mp hfv).2 ⟨t, ht⟩).1 hvL
      have h2' := ((Finset.mem_filter.mp hfu).2 ⟨t, ht⟩).2 huR
      rw [h1'] at h2'; cases h2'
  have hC_card : ∀ v : Fin k, (C v).card = 2 ^ (I.card - d v) := by
    intro v
    let freeT : Type _ := { t : I // ¬ (v ∈ L t.1 ∨ v ∈ R t.1) }
    let toFun : (freeT → Bool) → (I → Bool) := fun g t ↦
      if h : v ∈ L t.1 ∨ v ∈ R t.1 then
        if v ∈ L t.1 then false else true
      else g ⟨t, h⟩
    have hbij : (C v).card = Fintype.card (freeT → Bool) := by
      symm
      refine Finset.card_bij (fun g _ ↦ toFun g) ?_ ?_ ?_
      · intro g _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun t ↦ ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩⟩
        · simp [toFun, hL]
        · have hnotL : v ∉ L t.1 := Finset.disjoint_right.mp (hdisj t.1 t.2) hR
          simp [toFun, hR, hnotL]
      · intro g₁ _ g₂ _ heq
        funext ⟨t, ht⟩
        have hval := congrFun heq t
        simp only [toFun, ht, ↓reduceDIte] at hval
        exact hval
      · intro f hf
        have hfp := (Finset.mem_filter.mp hf).2
        refine ⟨fun ⟨t, _⟩ ↦ f t, Finset.mem_univ _, ?_⟩
        funext t
        by_cases h : v ∈ L t.1 ∨ v ∈ R t.1
        · rcases h with hL | hR
          · simp [toFun, hL, (hfp t).1 hL]
          · have hnotL : v ∉ L t.1 := Finset.disjoint_right.mp (hdisj t.1 t.2) hR
            simp [toFun, hR, hnotL, (hfp t).2 hR]
        · simp [toFun, h]
    rw [hbij, Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hcard_free : Fintype.card freeT =
        (Finset.univ.filter fun t : I ↦ ¬ (v ∈ L t.1 ∨ v ∈ R t.1)).card :=
      Fintype.card_subtype _
    have hcard_fix : (Finset.univ.filter fun t : I ↦ v ∈ L t.1 ∨ v ∈ R t.1).card = d v := by
      dsimp only [d]
      refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_filter.mpr ⟨t.2, (Finset.mem_filter.mp ht).2⟩
      · intro t₁ _ t₂ _ h; exact Subtype.ext h
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htI, hLR⟩
        exact ⟨⟨t, htI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLR⟩, rfl⟩
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset I)) (p := fun t : I ↦ v ∈ L t.1 ∨ v ∈ R t.1)
    rw [Finset.card_univ, Fintype.card_coe, hcard_fix] at hsum
    omega
  have hkraft_nat : ∑ v : Fin k, 2 ^ (I.card - d v) ≤ 2 ^ I.card := by
    have h1 : (Finset.univ.biUnion C).card = ∑ v : Fin k, (C v).card :=
      Finset.card_biUnion fun u _ v _ huv ↦ hC_disj u v huv
    have h2 : (Finset.univ.biUnion C).card ≤ (Finset.univ : Finset (I → Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h2
    simpa [hC_card] using h1.symm.le.trans h2
  have hdv_le : ∀ v : Fin k, d v ≤ I.card := fun v ↦ Finset.card_filter_le _ _
  have hkraft_real : ∑ v : Fin k, ((2 : ℝ) ^ (d v))⁻¹ ≤ 1 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
    have hcast : ∑ v : Fin k, ((2 : ℝ) ^ (I.card - d v)) ≤ (2 : ℝ) ^ I.card := by
      exact_mod_cast hkraft_nat
    have hdiv : (∑ v : Fin k, (2 : ℝ) ^ (I.card - d v)) * ((2 : ℝ) ^ I.card)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hpos).mpr hcast
    rw [Finset.sum_mul] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    apply Finset.sum_congr rfl
    intro v _
    have hle := hdv_le v
    have hmul : (2 : ℝ) ^ (I.card - d v) * (2 : ℝ) ^ (d v) = (2 : ℝ) ^ I.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hne : (2 : ℝ) ^ I.card ≠ 0 := ne_of_gt hpos
    have hne2 : (2 : ℝ) ^ (d v) ≠ 0 := by positivity
    field_simp
    linarith [hmul]
  have hsum_d : ∑ v : Fin k, d v = ∑ t ∈ I, ((L t).card + (R t).card) := by
    have h1 : ∀ v : Fin k, d v = (∑ t ∈ I, if v ∈ L t then 1 else 0) +
        (∑ t ∈ I, if v ∈ R t then 1 else 0) := by
      intro v
      rw [← Finset.sum_add_distrib]
      dsimp only [d]
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hL : v ∈ L t
      · have hnotR : v ∉ R t := Finset.disjoint_left.mp (hdisj t ht) hL
        simp [hL, hnotR]
      · by_cases hR : v ∈ R t <;> simp [hL, hR]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := I),
      Finset.sum_comm (s := Finset.univ) (t := I), ← Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp
  let M : ℕ := ∑ t ∈ I, ((L t).card + (R t).card)
  let μ : ℝ := (M : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsum_d_real : (∑ v : Fin k, (d v : ℝ)) = (M : ℝ) := by
    exact_mod_cast hsum_d
  have hexp_step : ∀ v : Fin k,
      1 + Real.log 2 * (μ - (d v : ℝ)) ≤
        Real.exp (Real.log 2 * μ) * ((2 : ℝ) ^ (d v))⁻¹ := by
    intro v
    have h1 := Real.add_one_le_exp (Real.log 2 * (μ - (d v : ℝ)))
    have h2 : Real.exp (Real.log 2 * (μ - (d v : ℝ))) =
        Real.exp (Real.log 2 * μ) * ((2 : ℝ) ^ (d v))⁻¹ := by
      rw [mul_sub, Real.exp_sub, div_eq_mul_inv]
      congr 2
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum_ineq : (k : ℝ) ≤ Real.exp (Real.log 2 * μ) := by
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      fun v _ ↦ hexp_step v
    have hLHS : ∑ v : Fin k, (1 + Real.log 2 * (μ - (d v : ℝ))) = (k : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_d_real]
      have hkm : (k : ℝ) * μ = (M : ℝ) := mul_div_cancel₀ (M : ℝ) hk_ne
      rw [hkm]
      ring
    have hRHS : ∑ v : Fin k, Real.exp (Real.log 2 * μ) * ((2 : ℝ) ^ (d v))⁻¹ ≤
        Real.exp (Real.log 2 * μ) := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hkraft_real
    linarith
  have hlog : Real.log k ≤ Real.log 2 * μ := by
    have := Real.log_le_log hk_pos hsum_ineq
    rwa [Real.log_exp] at this
  have hfinal : (k : ℝ) * Real.log k ≤ (k : ℝ) * (Real.log 2 * μ) :=
    mul_le_mul_of_nonneg_left hlog hk_pos.le
  have hsimp : (k : ℝ) * (Real.log 2 * μ) = Real.log 2 * (M : ℝ) := by
    dsimp only [μ]
    field_simp [hk_ne]
  linarith

/-- Quantitative superlinear lower bound on any TALNF grammar equivalent to
`talnfCounterexample k`: `k * log k ≤ log 2 * |P'|`. -/
theorem talnf_counterexample_lower_bound (k : ℕ) (hk : 1 ≤ k)
    (g' : ContextFreeGrammar (Fin k ⊕ Fin k))
    (htal : IsTALNF g') (hlang : g'.language = (talnfCounterexample k).language) :
    (k : ℝ) * Real.log k ≤ Real.log 2 * (numProductions g' : ℝ) := by
  classical
  have hnoeps : ⟨g'.initial, []⟩ ∉ g'.rules := by
    intro hr
    have hmem : [] ∈ g'.language := by
      rw [ContextFreeGrammar.mem_language_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    rw [hlang, talnfCounterexample_language] at hmem
    rcases hmem with ⟨_, _, _, hnil⟩
    cases hnil
  let activeNT : Finset g'.NT :=
    g'.rules.biUnion fun r ↦
      {r.input} ∪ (r.output.filterMap fun s ↦
        match s with | .nonterminal X => some X | .terminal _ => none).toFinset
  let I : Finset (g'.NT × Bool) := activeNT ×ˢ ({false, true} : Finset Bool)
  let L : g'.NT × Bool → Finset (Fin k) := fun t ↦
    if t.2 = false then
      Finset.univ.filter fun i : Fin k ↦
        ⟨g'.initial, [.terminal (.inl i), .nonterminal t.1]⟩ ∈ g'.rules
    else
      Finset.univ.filter fun i : Fin k ↦ ⟨t.1, [.terminal (.inl i)]⟩ ∈ g'.rules
  let R : g'.NT × Bool → Finset (Fin k) := fun t ↦
    if t.2 = false then
      Finset.univ.filter fun j : Fin k ↦ ⟨t.1, [.terminal (.inr j)]⟩ ∈ g'.rules
    else
      Finset.univ.filter fun j : Fin k ↦
        ⟨g'.initial, [.nonterminal t.1, .terminal (.inr j)]⟩ ∈ g'.rules
  have hdisj : ∀ t ∈ I, Disjoint (L t) (R t) := by
    intro ⟨X, b⟩ _
    rw [Finset.disjoint_left]
    intro i hiL hiR
    have hmem : [.inl i, .inr i] ∈ g'.language := by
      rw [ContextFreeGrammar.mem_language_iff]
      cases b
      · simp only [L, R, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiR
        have hp1 : g'.Produces [.nonterminal g'.initial]
            ([.terminal (.inl i)] ++ [.nonterminal X]) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hiL, rfl, rfl⟩
        have hp2 : g'.Derives [.nonterminal X] [.terminal (.inr i)] :=
          ContextFreeGrammar.Produces.single
            (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hiR, rfl, rfl⟩)
        exact hp1.trans_derives (ContextFreeGrammar.Derives.append (.refl _) hp2)
      · simp only [L, R, Bool.true_eq_false, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and] at hiL hiR
        have hp1 : g'.Produces [.nonterminal g'.initial]
            ([.nonterminal X] ++ [.terminal (.inr i)]) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hiR, rfl, rfl⟩
        have hp2 : g'.Derives [.nonterminal X] [.terminal (.inl i)] :=
          ContextFreeGrammar.Produces.single
            (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hiL, rfl, rfl⟩)
        exact hp1.trans_derives (ContextFreeGrammar.Derives.append hp2 (.refl _))
    rw [hlang, talnfCounterexample_language] at hmem
    rcases hmem with ⟨i', j', hij, heq⟩
    simp only [List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at heq
    rcases heq with ⟨rfl, rfl⟩
    omega
  have hcover : ∀ i j : Fin k, i.1 < j.1 → ∃ t ∈ I, i ∈ L t ∧ j ∈ R t := by
    intro i j hij
    have hmem : [.inl i, .inr j] ∈ g'.language := by
      rw [hlang, talnfCounterexample_language]
      exact ⟨i, j, hij, rfl⟩
    rcases talnf_derives_pair htal hnoeps (.inl i) (.inr j) hmem with
      ⟨X, hr1, hr2⟩ | ⟨X, hr1, hr2⟩
    · refine ⟨(X, false), Finset.mem_product.mpr ⟨?_, by simp⟩, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨_, hr2, Finset.mem_union_left _ (Finset.mem_singleton_self X)⟩
      · simp [L, hr1]
      · simp [R, hr2]
    · refine ⟨(X, true), Finset.mem_product.mpr ⟨?_, by simp⟩, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨_, hr2, Finset.mem_union_left _ (Finset.mem_singleton_self X)⟩
      · simp [L, hr2]
      · simp [R, hr1]
  have hhansel := hansel_biclique_cover hk I L R hdisj hcover
  have hweight_le : ∑ t ∈ I, ((L t).card + (R t).card) ≤ numProductions g' := by
    let S1 : Finset (ContextFreeRule (Fin k ⊕ Fin k) g'.NT) :=
      activeNT.biUnion fun X ↦
        (L (X, false)).image fun i ↦ ⟨g'.initial, [.terminal (.inl i), .nonterminal X]⟩
    let S2 : Finset (ContextFreeRule (Fin k ⊕ Fin k) g'.NT) :=
      activeNT.biUnion fun X ↦ (R (X, false)).image fun j ↦ ⟨X, [.terminal (.inr j)]⟩
    let S3 : Finset (ContextFreeRule (Fin k ⊕ Fin k) g'.NT) :=
      activeNT.biUnion fun X ↦ (L (X, true)).image fun i ↦ ⟨X, [.terminal (.inl i)]⟩
    let S4 : Finset (ContextFreeRule (Fin k ⊕ Fin k) g'.NT) :=
      activeNT.biUnion fun X ↦
        (R (X, true)).image fun j ↦ ⟨g'.initial, [.nonterminal X, .terminal (.inr j)]⟩
    have hS1_sub : S1 ⊆ g'.rules := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨X, _, hrX⟩
      rcases Finset.mem_image.mp hrX with ⟨i, hi, rfl⟩
      simpa [L] using hi
    have hS2_sub : S2 ⊆ g'.rules := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨X, _, hrX⟩
      rcases Finset.mem_image.mp hrX with ⟨j, hj, rfl⟩
      simpa [R] using hj
    have hS3_sub : S3 ⊆ g'.rules := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨X, _, hrX⟩
      rcases Finset.mem_image.mp hrX with ⟨i, hi, rfl⟩
      simpa [L] using hi
    have hS4_sub : S4 ⊆ g'.rules := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨X, _, hrX⟩
      rcases Finset.mem_image.mp hrX with ⟨j, hj, rfl⟩
      simpa [R] using hj
    have hS1_card : S1.card = ∑ X ∈ activeNT, (L (X, false)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro X _
        exact Finset.card_image_of_injective _ fun i₁ i₂ h ↦ by cases h; rfl
      · intro X₁ _ X₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_image.mp hr1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hr2 with ⟨i₂, _, heq⟩
        cases heq; exact hne rfl
    have hS2_card : S2.card = ∑ X ∈ activeNT, (R (X, false)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro X _
        exact Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by cases h; rfl
      · intro X₁ _ X₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_image.mp hr1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hr2 with ⟨j₂, _, heq⟩
        cases heq; exact hne rfl
    have hS3_card : S3.card = ∑ X ∈ activeNT, (L (X, true)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro X _
        exact Finset.card_image_of_injective _ fun i₁ i₂ h ↦ by cases h; rfl
      · intro X₁ _ X₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_image.mp hr1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hr2 with ⟨i₂, _, heq⟩
        cases heq; exact hne rfl
    have hS4_card : S4.card = ∑ X ∈ activeNT, (R (X, true)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro X _
        exact Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by cases h; rfl
      · intro X₁ _ X₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_image.mp hr1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hr2 with ⟨j₂, _, heq⟩
        cases heq; exact hne rfl
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      cases heq
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      cases heq
    have hd14 : Disjoint S1 S4 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      cases heq
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      cases heq
    have hd24 : Disjoint S2 S4 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      cases heq
    have hd34 : Disjoint S3 S4 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      cases heq
    have hcard_union : (S1 ∪ S2 ∪ S3 ∪ S4).card = S1.card + S2.card + S3.card + S4.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint]
      · exact hd12
      · exact Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
    have hsub : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ g'.rules :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub)
        hS4_sub
    have hsumI : ∑ t ∈ I, ((L t).card + (R t).card) =
        S1.card + S2.card + S3.card + S4.card := by
      dsimp only [I]
      rw [Finset.sum_product]
      simp only [Finset.sum_pair (by decide : false ≠ true), Finset.sum_add_distrib,
        hS1_card, hS2_card, hS3_card, hS4_card]
      omega
    rw [hsumI, ← hcard_union]
    exact Finset.card_le_card hsub
  have hlog2_pos : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcast : ((∑ t ∈ I, ((L t).card + (R t).card) : ℕ) : ℝ) ≤ (numProductions g' : ℝ) :=
    Nat.cast_le.mpr hweight_le
  exact le_trans hhansel (mul_le_mul_of_nonneg_left hcast hlog2_pos)

/-- **Unconditional disproof of the `O(|P|)` / `O(grammarSize)` size claim in Lemma 3.1
(`lem:talnf`, `main.tex:289-342`)**: for every linear constant `C : ℝ`, there exists a finite
linear CFG `g` such that every equivalent TALNF grammar `g'` satisfies
`(numProductions g' : ℝ) > C * grammarSize g` (and hence `> C * numProductions g`). -/
theorem talnf_linear_size_refutation (C : ℝ) :
    ∃ (T : Type) (_ : Fintype T) (g : ContextFreeGrammar T),
      IsLinearCFG g ∧
      (∀ g' : ContextFreeGrammar T, IsTALNF g' → g'.language = g.language →
        (numProductions g' : ℝ) > C * (grammarSize g : ℝ)) := by
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℕ := Nat.ceil (Real.exp (9 * Real.log 2 * M + 1))
  let k : ℕ := c + 2
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_lt : Real.exp (9 * Real.log 2 * M + 1) < (k : ℝ) := by
    have hceil : Real.exp (9 * Real.log 2 * M + 1) ≤ (c : ℝ) := Nat.le_ceil _
    have hck : (c : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : c < k)
    linarith
  have hlogk : 9 * Real.log 2 * M + 1 < Real.log k := by
    have := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at this
  refine ⟨Fin k ⊕ Fin k, inferInstance, talnfCounterexample k, talnfCounterexample_isLinear k, ?_⟩
  intro g' htal hlang
  have hlb := talnf_counterexample_lower_bound k hk_ge1 g' htal hlang
  have hgs : (grammarSize (talnfCounterexample k) : ℝ) ≤ 9 * (k : ℝ) := by
    exact_mod_cast talnfCounterexample_grammarSize_le k
  have hCM : C * (grammarSize (talnfCounterexample k) : ℝ) ≤ M * (9 * (k : ℝ)) := by
    have h1 : C * (grammarSize (talnfCounterexample k) : ℝ) ≤
        M * (grammarSize (talnfCounterexample k) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _)
    have h2 : M * (grammarSize (talnfCounterexample k) : ℝ) ≤ M * (9 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hgs hM_pos.le
    linarith
  have hstrict : Real.log 2 * (M * (9 * (k : ℝ))) < (k : ℝ) * Real.log k := by
    have h1 : (k : ℝ) * (9 * Real.log 2 * M) < (k : ℝ) * Real.log k :=
      mul_lt_mul_of_pos_left (by linarith) hk_pos
    have h2 : Real.log 2 * (M * (9 * (k : ℝ))) = (k : ℝ) * (9 * Real.log 2 * M) := by ring
    linarith
  have hlt_prod : Real.log 2 * (C * (grammarSize (talnfCounterexample k) : ℝ)) <
      Real.log 2 * (numProductions g' : ℝ) := by
    have h1 : Real.log 2 * (C * (grammarSize (talnfCounterexample k) : ℝ)) ≤
        Real.log 2 * (M * (9 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hCM hlog2_pos.le
    linarith
  exact lt_of_mul_lt_mul_left hlt_prod hlog2_pos.le

/-- Non-vacuity witness for the Lemma 3.1 counterexample family at `k = 4`. -/
theorem talnf_counterexample_nonvacuous :
    IsLinearCFG (talnfCounterexample 4) ∧
    [.inl ⟨0, by omega⟩, .inr ⟨3, by omega⟩] ∈ (talnfCounterexample 4).language ∧
    numProductions (talnfCounterexample 4) ≤ 12 := by
  refine ⟨talnfCounterexample_isLinear 4, ?_, talnfCounterexample_numProductions_le 4⟩
  rw [talnfCounterexample_language]
  exact ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by decide, rfl⟩

end

end Papers.arxiv_2602_23401
