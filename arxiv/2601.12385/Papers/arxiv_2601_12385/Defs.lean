module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feifei Li, Xiao Chen, Xiaoyu Sun, Xi Xiao,
   Shaohua Wang, Yong Ding, Sheng Wen, Qing Li, "Context-Free Grammar Inference for Complex
   Programming Languages in Black Box Settings", arXiv:2601.12385,
   https://arxiv.org/abs/2601.12385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Infix

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Black-Box Context-Free Grammar Inference (`arXiv:2601.12385`)

This module formalizes the foundational objects from Sections 2 and 3.3 of
*Context-Free Grammar Inference for Complex Programming Languages in Black Box Settings*
(`arXiv:2601.12385`):

- **Section 2** (`main.tex:232-236`): The canonical `Mathlib` context-free grammar carrier
  `ContextFreeGrammar` and the running example grammar `S → a S b | a b` generating
  `{a^n b^n | n ≥ 1}`.
- **Section 3.3** (`main.tex:589-602`, `main.tex:665-675`): Contexts `p □ q`, string plugging
  `u ⊙ (p □ q) = p ++ u ++ q`, substrings and contexts of words, concrete parse trees
  `ParseTree`, flat parse trees, first-order swap sets, and extraction of a `ContextFreeGrammar`
  from a parse-tree forest together with derivation soundness theorems.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section ExampleCFG

/-- The nonterminal type `{S}` for the Section 2 example grammar (`main.tex:234-236`). -/
inductive ABNonterminal : Type
  | S
  deriving DecidableEq, Repr

/-- Production rules `{S → a S b, S → a b}` for the Section 2 example grammar
(`main.tex:234-236`). -/
@[expose] def abRules {T : Type*} [DecidableEq T] (a b : T) :
    Finset (ContextFreeRule T ABNonterminal) :=
  { ⟨ABNonterminal.S, [.terminal a, .nonterminal ABNonterminal.S, .terminal b]⟩,
    ⟨ABNonterminal.S, [.terminal a, .terminal b]⟩ }

/-- The Section 2 example context-free grammar `S → a S b | a b` (`main.tex:234-236`). -/
abbrev abGrammar {T : Type*} [DecidableEq T] (a b : T) : ContextFreeGrammar T :=
  ⟨ABNonterminal, ABNonterminal.S, abRules a b⟩

/-- The formal language `{a^n b^n | n ≥ 1}` from Section 2 (`main.tex:236`). -/
def abLanguage {T : Type*} (a b : T) : Language T :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b }

/-- Membership characterization for `abLanguage`. -/
theorem mem_abLanguage_iff {T : Type*} {a b : T} {w : List T} :
    w ∈ abLanguage a b ↔ ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b :=
  Iff.rfl

private lemma abGrammar_derives_replicate {T : Type*} [DecidableEq T] (a b : T) :
    ∀ n : ℕ, 1 ≤ n →
      (abGrammar a b).Derives [.nonterminal ABNonterminal.S]
        ((List.replicate n a ++ List.replicate n b).map Symbol.terminal)
  | 0, h => by omega
  | 1, _ => by
    have hrule :
        (⟨ABNonterminal.S, [.terminal a, .terminal b]⟩ :
          ContextFreeRule T ABNonterminal) ∈ (abGrammar a b).rules :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hprod :
        (abGrammar a b).Produces [.nonterminal ABNonterminal.S]
          [.terminal a, .terminal b] :=
      ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩
    simpa using hprod.single
  | n + 2, _ => by
    have ih := abGrammar_derives_replicate a b (n + 1) (by omega)
    have hrule :
        (⟨ABNonterminal.S,
          [.terminal a, .nonterminal ABNonterminal.S, .terminal b]⟩ :
          ContextFreeRule T ABNonterminal) ∈ (abGrammar a b).rules :=
      Finset.mem_insert_self _ _
    have hstep :
        (abGrammar a b).Produces [.nonterminal ABNonterminal.S]
          [.terminal a, .nonterminal ABNonterminal.S, .terminal b] :=
      ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩
    have hmid :
        (abGrammar a b).Derives
          ([.terminal a] ++ [.nonterminal ABNonterminal.S] ++ [.terminal b])
          ([.terminal a] ++
            (List.replicate (n + 1) a ++ List.replicate (n + 1) b).map Symbol.terminal ++
            [.terminal b]) :=
      (ih.append_left [.terminal a]).append_right [.terminal b]
    have hder := hstep.trans_derives (by simpa [List.append_assoc] using hmid)
    have hword :
        ((List.replicate (n + 2) a ++ List.replicate (n + 2) b).map Symbol.terminal :
          List (Symbol T ABNonterminal)) =
          Symbol.terminal a ::
            (List.replicate (n + 1) (Symbol.terminal a) ++
              (List.replicate (n + 1) (Symbol.terminal b) ++ [Symbol.terminal b])) := by
      rw [List.map_append, List.map_replicate, List.map_replicate,
        List.replicate_succ (n := n + 1) (a := Symbol.terminal a),
        List.replicate_succ' (n := n + 1) (a := Symbol.terminal b),
        List.cons_append]
    rw [hword]
    exact hder

private lemma abGrammar_derives_mem_abLanguage {T : Type*} [DecidableEq T] {a b : T} :
    ∀ {s : List (Symbol T ABNonterminal)},
      (abGrammar a b).Derives [.nonterminal ABNonterminal.S] s →
      (∃ n : ℕ, s = (List.replicate n a).map Symbol.terminal ++
          [.nonterminal ABNonterminal.S] ++ (List.replicate n b).map Symbol.terminal) ∨
      (∃ n : ℕ, 1 ≤ n ∧
          s = (List.replicate n a ++ List.replicate n b).map Symbol.terminal) := by
  intro s h
  induction h with
  | refl =>
    left
    exact ⟨0, by simp⟩
  | @tail u v _ hprod ih =>
    rcases hprod with ⟨r, hr, hrw⟩
    rw [ContextFreeRule.rewrites_iff] at hrw
    rcases hrw with ⟨p, q, hu, hv⟩
    rcases ih with ⟨n, rfl⟩ | ⟨n, hn, rfl⟩
    · have hS : r.input = ABNonterminal.S := by cases r.input; rfl
      have hnt_notin_a : Symbol.nonterminal ABNonterminal.S ∉
          (List.replicate n a).map Symbol.terminal := by
        simp
      have hnt_notin_b : Symbol.nonterminal ABNonterminal.S ∉
          (List.replicate n b).map Symbol.terminal := by
        simp
      have hsplit : p = (List.replicate n a).map Symbol.terminal ∧
          q = (List.replicate n b).map Symbol.terminal := by
        have hu' :
            (List.replicate n a).map Symbol.terminal ++
              (Symbol.nonterminal ABNonterminal.S ::
                (List.replicate n b).map Symbol.terminal) =
            p ++ (Symbol.nonterminal ABNonterminal.S :: q) := by
          simpa [hS, List.append_assoc] using hu
        have hlen : p.length =
            ((List.replicate n a).map (Symbol.terminal : T → Symbol T ABNonterminal)).length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : Symbol.nonterminal ABNonterminal.S ∈
                (List.replicate n a).map (Symbol.terminal : T → Symbol T ABNonterminal) := by
              have hidx := congrArg (fun l ↦ l[p.length]?) hu'
              rw [List.getElem?_append_left hlt,
                List.getElem?_append_right le_rfl] at hidx
              simp only [Nat.sub_self, List.getElem?_cons_zero] at hidx
              exact List.mem_of_getElem? hidx
            exact hnt_notin_a hmem
          · have hmem : Symbol.nonterminal ABNonterminal.S ∈
                (List.replicate n b).map (Symbol.terminal : T → Symbol T ABNonterminal) := by
              have hidx := congrArg (fun l ↦ l[p.length]?) hu'
              rw [List.getElem?_append_right le_rfl,
                List.getElem?_append_right (le_of_lt hgt)] at hidx
              have hpos :
                  p.length - ((List.replicate n a).map
                    (Symbol.terminal : T → Symbol T ABNonterminal)).length ≠ 0 := by
                omega
              cases hsub : p.length - ((List.replicate n a).map
                  (Symbol.terminal : T → Symbol T ABNonterminal)).length with
              | zero => exact absurd hsub hpos
              | succ k =>
                rw [hsub, List.getElem?_cons_succ] at hidx
                simp only [Nat.sub_self, List.getElem?_cons_zero] at hidx
                exact List.mem_of_getElem? hidx
            exact hnt_notin_b hmem
        have h1 := List.append_inj hu' hlen.symm
        exact ⟨h1.1.symm, (List.cons.inj h1.2).2.symm⟩
      rcases hsplit with ⟨rfl, rfl⟩
      have hr' : r = ⟨ABNonterminal.S,
          [.terminal a, .nonterminal ABNonterminal.S, .terminal b]⟩ ∨
        r = ⟨ABNonterminal.S, [.terminal a, .terminal b]⟩ := by
        simpa [abRules] using hr
      rcases hr' with rfl | rfl
      · left
        refine ⟨n + 1, ?_⟩
        rw [hv]
        simp only [List.map_replicate, List.replicate_succ' (n := n) (a := a),
          List.replicate_succ (n := n) (a := b), List.map_append, List.map_cons,
          List.map_nil, List.cons_append, List.append_assoc, List.nil_append]
      · right
        refine ⟨n + 1, by omega, ?_⟩
        rw [hv]
        simp only [List.map_append, List.map_replicate, List.replicate_succ' (n := n) (a := a),
          List.replicate_succ (n := n) (a := b), List.map_cons, List.cons_append,
          List.append_assoc, List.nil_append]
    · exfalso
      have hmem : Symbol.nonterminal r.input ∈
          (List.replicate n a ++ List.replicate n b).map Symbol.terminal := by
        rw [hu]
        simp
      simp at hmem

/-- **Section 2 CFG Example (`main.tex:234-236`)**: The grammar `S → a S b | a b` generates
precisely `{a^n b^n | n ≥ 1}`. -/
theorem abGrammar_language {T : Type*} [DecidableEq T] (a b : T) :
    (abGrammar a b).language = abLanguage a b := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (abGrammar a b).Derives [.nonterminal ABNonterminal.S] (w.map Symbol.terminal) ↔
    ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b
  constructor
  · intro h
    rcases abGrammar_derives_mem_abLanguage h with ⟨n, heq⟩ | ⟨n, hn, heq⟩
    · exfalso
      have hmem : Symbol.nonterminal ABNonterminal.S ∈
          (w.map Symbol.terminal : List (Symbol T ABNonterminal)) := by
        rw [heq]
        simp
      simp at hmem
    · refine ⟨n, hn, ?_⟩
      exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) heq
  · rintro ⟨n, hn, rfl⟩
    exact abGrammar_derives_replicate a b n hn

/-- The language `{a^n b^n | n ≥ 1}` is context-free (`main.tex:234-236`). -/
theorem abLanguage_isContextFree {T : Type*} (a b : T) :
    (abLanguage a b).IsContextFree := by
  classical
  exact ⟨abGrammar a b, abGrammar_language a b⟩

end ExampleCFG

section ContextsAndSubstrings

/-- A string context `p □ q`, represented by its prefix `p` and suffix `q` (`main.tex:591`). -/
@[ext]
structure Context (T : Type*) where
  /-- Tokens preceding the hole `□`. -/
  prefixWord : List T
  /-- Tokens following the hole `□`. -/
  suffixWord : List T
  deriving DecidableEq, Repr

namespace Context

/-- The empty context `□` with empty prefix and empty suffix. -/
@[expose] def empty {T : Type*} : Context T := ⟨[], []⟩

/-- Plug a substring `u` into the hole of context `c = p □ q`, yielding `p ++ u ++ q`
(`main.tex:593,608`). -/
@[expose] def plug {T : Type*} (c : Context T) (u : List T) : List T :=
  c.prefixWord ++ u ++ c.suffixWord

/-- Extend context `c` inward with an inner prefix `l` and inner suffix `r`. -/
@[expose] def shift {T : Type*} (c : Context T) (l r : List T) : Context T :=
  ⟨c.prefixWord ++ l, r ++ c.suffixWord⟩

@[simp]
theorem plug_empty {T : Type*} (u : List T) : (empty : Context T).plug u = u := by
  simp [empty, plug]

@[simp]
theorem plug_mk {T : Type*} (p q u : List T) : (Context.mk p q).plug u = p ++ u ++ q :=
  rfl

@[simp]
theorem shift_empty_left_right {T : Type*} (c : Context T) : c.shift [] [] = c := by
  ext <;> simp [shift]

@[simp]
theorem shift_plug {T : Type*} (c : Context T) (l r u : List T) :
    (c.shift l r).plug u = c.plug (l ++ u ++ r) := by
  simp [shift, plug, List.append_assoc]

@[simp]
theorem shift_shift {T : Type*} (c : Context T) (l₁ r₁ l₂ r₂ : List T) :
    (c.shift l₁ r₁).shift l₂ r₂ = c.shift (l₁ ++ l₂) (r₂ ++ r₁) := by
  ext <;> simp [shift, List.append_assoc]

/-- Shifting the empty context yields `⟨l, r⟩`. -/
@[simp]
theorem shift_empty {T : Type*} (l r : List T) :
    (empty : Context T).shift l r = ⟨l, r⟩ := by
  ext <;> simp [empty, shift]

/-- Shifting a concrete context `⟨p, q⟩` extends prefix on the right and suffix on the left. -/
@[simp]
theorem shift_mk {T : Type*} (p q l r : List T) :
    (Context.mk p q).shift l r = ⟨p ++ l, r ++ q⟩ :=
  rfl

/-- Plugging `u` into `c` equals `c.prefixWord ++ u ++ c.suffixWord`. -/
theorem plug_eq_append {T : Type*} (c : Context T) (u : List T) :
    c.plug u = c.prefixWord ++ u ++ c.suffixWord :=
  rfl

/-- Length of plugging `u` into context `c`. -/
theorem plug_length {T : Type*} (c : Context T) (u : List T) :
    (c.plug u).length = c.prefixWord.length + u.length + c.suffixWord.length := by
  simp [plug]
  omega

end Context

/-- Set-level concatenation `S ⊙ C = { p ++ u ++ q | u ∈ S, p □ q ∈ C }` (`main.tex:593`). -/
@[expose] def contextProduct {T : Type*} (S : Set (List T)) (C : Set (Context T)) :
    Set (List T) :=
  { w | ∃ u ∈ S, ∃ c ∈ C, c.plug u = w }

/-- Membership characterization for `contextProduct`. -/
theorem mem_contextProduct_iff {T : Type*} {S : Set (List T)} {C : Set (Context T)}
    {w : List T} :
    w ∈ contextProduct S C ↔ ∃ u ∈ S, ∃ c ∈ C, c.plug u = w :=
  Iff.rfl

/-- Finset-level concatenation `S ⊙ C` (`main.tex:593`). -/
@[expose] def contextProductFinset {T : Type*} [DecidableEq T]
    (S : Finset (List T)) (C : Finset (Context T)) : Finset (List T) :=
  S.biUnion fun u ↦ C.image fun c ↦ c.plug u

/-- Membership characterization for `contextProductFinset`. -/
theorem mem_contextProductFinset_iff {T : Type*} [DecidableEq T]
    {S : Finset (List T)} {C : Finset (Context T)} {w : List T} :
    w ∈ contextProductFinset S C ↔ ∃ u ∈ S, ∃ c ∈ C, c.plug u = w := by
  simp [contextProductFinset]

/-- Coercion of `contextProductFinset S C` to `Set` equals `contextProduct ↑S ↑C`. -/
theorem coe_contextProductFinset {T : Type*} [DecidableEq T]
    (S : Finset (List T)) (C : Finset (Context T)) :
    (contextProductFinset S C : Set (List T)) =
      contextProduct (S : Set (List T)) (C : Set (Context T)) := by
  ext w
  simp [mem_contextProductFinset_iff, mem_contextProduct_iff]

/-- Plugging an element of `S` into an element of `C` lies in `contextProductFinset S C`. -/
theorem plug_mem_contextProductFinset {T : Type*} [DecidableEq T]
    {S : Finset (List T)} {C : Finset (Context T)} {u : List T} {c : Context T}
    (hu : u ∈ S) (hc : c ∈ C) : c.plug u ∈ contextProductFinset S C :=
  mem_contextProductFinset_iff.mpr ⟨u, hu, c, hc, rfl⟩

/-- `contextProductFinset` is monotone in both arguments. -/
theorem contextProductFinset_mono {T : Type*} [DecidableEq T]
    {S₁ S₂ : Finset (List T)} {C₁ C₂ : Finset (Context T)}
    (hS : S₁ ⊆ S₂) (hC : C₁ ⊆ C₂) :
    contextProductFinset S₁ C₁ ⊆ contextProductFinset S₂ C₂ := by
  intro w hw
  rw [mem_contextProductFinset_iff] at hw ⊢
  rcases hw with ⟨u, hu, c, hc, rfl⟩
  exact ⟨u, hS hu, c, hC hc, rfl⟩

/-- All contiguous substrings of `w`, including the empty string. -/
@[expose] def allSubstrings {T : Type*} [DecidableEq T] (w : List T) : Finset (List T) :=
  (Finset.range (w.length + 1)).biUnion fun i ↦
    (Finset.range (w.length + 1)).image fun j ↦ (w.drop i).take (j - i)

/-- All nonempty contiguous substrings of `w` (`main.tex:590`). -/
@[expose] def nonemptySubstrings {T : Type*} [DecidableEq T] (w : List T) : Finset (List T) :=
  (allSubstrings w).filter fun u ↦ u ≠ []

/-- All contexts `p □ q` obtained by deleting a contiguous substring from `w` (`main.tex:591`). -/
@[expose] def allContexts {T : Type*} [DecidableEq T] (w : List T) : Finset (Context T) :=
  (Finset.range (w.length + 1)).biUnion fun i ↦
    ((Finset.range (w.length + 1)).filter (i ≤ ·)).image fun j ↦
      Context.mk (w.take i) (w.drop j)

/-- All contexts `p □ q` obtained by deleting a nonempty contiguous substring from `w`
(`main.tex:591`). -/
@[expose] def nonemptyContexts {T : Type*} [DecidableEq T] (w : List T) : Finset (Context T) :=
  (Finset.range (w.length + 1)).biUnion fun i ↦
    ((Finset.range (w.length + 1)).filter (i < ·)).image fun j ↦
      Context.mk (w.take i) (w.drop j)

/-- A string belongs to `allSubstrings w` iff it is a contiguous substring (`List.IsInfix`) of
`w`. -/
theorem mem_allSubstrings_iff {T : Type*} [DecidableEq T] {w u : List T} :
    u ∈ allSubstrings w ↔ u <:+: w := by
  simp only [allSubstrings, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, _, j, _, rfl⟩
    refine ⟨w.take i, w.drop (i + (j - i)), ?_⟩
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rintro ⟨p, q, rfl⟩
    refine ⟨p.length, ?_, p.length + u.length, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · rw [List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

/-- A string belongs to `nonemptySubstrings w` iff it is nonempty and a contiguous substring of
`w`. -/
theorem mem_nonemptySubstrings_iff {T : Type*} [DecidableEq T] {w u : List T} :
    u ∈ nonemptySubstrings w ↔ u ≠ [] ∧ u <:+: w := by
  simp [nonemptySubstrings, mem_allSubstrings_iff, and_comm]

/-- A context belongs to `allContexts w` iff plugging some string into it recovers `w`. -/
theorem mem_allContexts_iff {T : Type*} [DecidableEq T] {w : List T} {c : Context T} :
    c ∈ allContexts w ↔ ∃ u : List T, c.plug u = w := by
  simp only [allContexts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, _, j, ⟨_, hij⟩, rfl⟩
    refine ⟨(w.drop i).take (j - i), ?_⟩
    simp only [Context.plug_mk]
    have h1 : w.take i ++ (w.drop i).take (j - i) ++ w.drop j =
        w.take i ++ ((w.drop i).take (j - i) ++ (w.drop i).drop (j - i)) := by
      rw [List.drop_drop, Nat.add_sub_of_le hij, List.append_assoc]
    rw [h1, List.take_append_drop, List.take_append_drop]
  · rintro ⟨u, hu⟩
    rcases c with ⟨p, q⟩
    simp only [Context.plug_mk] at hu
    refine ⟨p.length, ?_, p.length + u.length, ⟨?_, Nat.le_add_right _ _⟩, ?_⟩
    · rw [← hu]; simp; omega
    · rw [← hu]; simp; omega
    · ext
      · rw [← hu, List.append_assoc, List.take_left]
      · rw [← hu, ← List.length_append, List.drop_left]

/-- A context belongs to `nonemptyContexts w` iff plugging some nonempty string recovers `w`. -/
theorem mem_nonemptyContexts_iff {T : Type*} [DecidableEq T] {w : List T} {c : Context T} :
    c ∈ nonemptyContexts w ↔ ∃ u : List T, u ≠ [] ∧ c.plug u = w := by
  simp only [nonemptyContexts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij⟩, rfl⟩
    refine ⟨(w.drop i).take (j - i), ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_drop, List.length_nil] at hlen
      omega
    · simp only [Context.plug_mk]
      have h1 : w.take i ++ (w.drop i).take (j - i) ++ w.drop j =
          w.take i ++ ((w.drop i).take (j - i) ++ (w.drop i).drop (j - i)) := by
        rw [List.drop_drop, Nat.add_sub_of_le (le_of_lt hij), List.append_assoc]
      rw [h1, List.take_append_drop, List.take_append_drop]
  · rintro ⟨u, hne, hu⟩
    rcases c with ⟨p, q⟩
    simp only [Context.plug_mk] at hu
    have hulen : 0 < u.length := List.length_pos_iff.mpr hne
    refine ⟨p.length, ?_, p.length + u.length, ⟨?_, by omega⟩, ?_⟩
    · rw [← hu]; simp; omega
    · rw [← hu]; simp; omega
    · ext
      · rw [← hu, List.append_assoc, List.take_left]
      · rw [← hu, ← List.length_append, List.drop_left]

/-- All substrings across a list of example strings `E` (`main.tex:621`). -/
@[expose] def exampleSubstrings {T : Type*} [DecidableEq T] (E : List (List T)) :
    Finset (List T) :=
  E.foldr (fun w acc ↦ allSubstrings w ∪ acc) ∅

/-- All contexts across a list of example strings `E` (`main.tex:621`). -/
@[expose] def exampleContexts {T : Type*} [DecidableEq T] (E : List (List T)) :
    Finset (Context T) :=
  E.foldr (fun w acc ↦ allContexts w ∪ acc) ∅

/-- Membership in `exampleSubstrings E`. -/
theorem mem_exampleSubstrings_iff {T : Type*} [DecidableEq T] {E : List (List T)} {u : List T} :
    u ∈ exampleSubstrings E ↔ ∃ w ∈ E, u <:+: w := by
  induction E with
  | nil => simp [exampleSubstrings]
  | cons hd tl ih =>
    change u ∈ allSubstrings hd ∪ exampleSubstrings tl ↔ _
    rw [Finset.mem_union, mem_allSubstrings_iff, ih]
    simp

/-- Membership in `exampleContexts E`. -/
theorem mem_exampleContexts_iff {T : Type*} [DecidableEq T] {E : List (List T)}
    {c : Context T} :
    c ∈ exampleContexts E ↔ ∃ w ∈ E, ∃ u : List T, c.plug u = w := by
  induction E with
  | nil => simp [exampleContexts]
  | cons hd tl ih =>
    change c ∈ allContexts hd ∪ exampleContexts tl ↔ _
    rw [Finset.mem_union, mem_allContexts_iff, ih]
    constructor
    · rintro (⟨u, hu⟩ | ⟨w, hw, u, hu⟩)
      · exact ⟨hd, List.mem_cons_self, u, hu⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, u, hu⟩
    · rintro ⟨w, hw, u, hu⟩
      rcases List.mem_cons.mp hw with rfl | htl
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨w, htl, u, hu⟩

end ContextsAndSubstrings

section ParseTrees

/-- A concrete syntax / parse tree with terminal leaves in `T` and internal nonterminal nodes
in `NT` (`main.tex:595-602,665-675`). -/
inductive ParseTree (T NT : Type*) where
  /-- A terminal leaf carrying a single token. -/
  | leaf (a : T) : ParseTree T NT
  /-- An internal node labeled by nonterminal `nt` with ordered child subtrees. -/
  | node (nt : NT) (children : List (ParseTree T NT)) : ParseTree T NT

namespace ParseTree

mutual
  /-- Computable decidable equality for `ParseTree`. -/
  @[expose] def decEq {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
      (t₁ t₂ : ParseTree T NT) → Decidable (t₁ = t₂)
    | .leaf a, .leaf b =>
      if h : a = b then isTrue (by rw [h]) else isFalse (fun heq ↦ h (by injection heq))
    | .leaf _, .node _ _ => isFalse (fun h ↦ by cases h)
    | .node _ _, .leaf _ => isFalse (fun h ↦ by cases h)
    | .node x cs₁, .node y cs₂ =>
      if hx : x = y then
        match decEqList cs₁ cs₂ with
        | isTrue hcs => isTrue (by rw [hx, hcs])
        | isFalse hcs => isFalse (fun heq ↦ hcs (by injection heq))
      else isFalse (fun heq ↦ hx (by injection heq))

  /-- Computable decidable equality for lists of `ParseTree`s. -/
  @[expose] def decEqList {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
      (l₁ l₂ : List (ParseTree T NT)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h ↦ by cases h)
    | _ :: _, [] => isFalse (fun h ↦ by cases h)
    | a :: l₁, b :: l₂ =>
      match decEq a b, decEqList l₁ l₂ with
      | isTrue ha, isTrue hl => isTrue (by rw [ha, hl])
      | isFalse ha, _ => isFalse (fun heq ↦ ha (by injection heq))
      | _, isFalse hl => isFalse (fun heq ↦ hl (by injection heq))
end

instance instDecidableEq {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
    DecidableEq (ParseTree T NT) :=
  decEq

/-- The root symbol (terminal or nonterminal) of a parse tree. -/
@[expose] def rootSymbol {T NT : Type*} : ParseTree T NT → Symbol T NT
  | .leaf a => .terminal a
  | .node nt _ => .nonterminal nt

mutual
  /-- The terminal yield (frontier) of a parse tree, concatenating leaves left to right. -/
  @[expose] def yield {T NT : Type*} : ParseTree T NT → List T
    | .leaf a => [a]
    | .node _ cs => yieldList cs

  /-- Concatenated yields of a list of sibling parse trees. -/
  @[expose] def yieldList {T NT : Type*} : List (ParseTree T NT) → List T
    | [] => []
    | c :: cs => c.yield ++ yieldList cs
end

@[simp]
theorem rootSymbol_leaf {T NT : Type*} (a : T) :
    (ParseTree.leaf a : ParseTree T NT).rootSymbol = .terminal a :=
  rfl

@[simp]
theorem rootSymbol_node {T NT : Type*} (nt : NT) (cs : List (ParseTree T NT)) :
    (ParseTree.node nt cs).rootSymbol = .nonterminal nt :=
  rfl

@[simp]
theorem yield_leaf {T NT : Type*} (a : T) : (ParseTree.leaf a : ParseTree T NT).yield = [a] :=
  rfl

@[simp]
theorem yield_node {T NT : Type*} (nt : NT) (cs : List (ParseTree T NT)) :
    (ParseTree.node nt cs).yield = yieldList cs :=
  rfl

@[simp]
theorem yieldList_nil {T NT : Type*} :
    (yieldList ([] : List (ParseTree T NT))) = [] :=
  rfl

@[simp]
theorem yieldList_cons {T NT : Type*} (c : ParseTree T NT) (cs : List (ParseTree T NT)) :
    yieldList (c :: cs) = c.yield ++ yieldList cs :=
  rfl

@[simp]
theorem yieldList_append {T NT : Type*} (cs₁ cs₂ : List (ParseTree T NT)) :
    yieldList (cs₁ ++ cs₂) = yieldList cs₁ ++ yieldList cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [ih, List.append_assoc]

mutual
  /-- The set of nonterminal symbols `NT(t)` occurring in parse tree `t` (`main.tex:596`). -/
  @[expose] def nonterminals {T NT : Type*} [DecidableEq NT] : ParseTree T NT → Finset NT
    | .leaf _ => ∅
    | .node nt cs => insert nt (nonterminalsList cs)

  /-- Union of nonterminals across a list of sibling trees. -/
  @[expose] def nonterminalsList {T NT : Type*} [DecidableEq NT] :
      List (ParseTree T NT) → Finset NT
    | [] => ∅
    | c :: cs => c.nonterminals ∪ nonterminalsList cs
end

@[simp]
theorem nonterminals_leaf {T NT : Type*} [DecidableEq NT] (a : T) :
    (ParseTree.leaf a : ParseTree T NT).nonterminals = ∅ :=
  rfl

@[simp]
theorem nonterminals_node {T NT : Type*} [DecidableEq NT] (nt : NT) (cs : List (ParseTree T NT)) :
    (ParseTree.node nt cs).nonterminals = insert nt (nonterminalsList cs) :=
  rfl

@[simp]
theorem nonterminalsList_nil {T NT : Type*} [DecidableEq NT] :
    nonterminalsList ([] : List (ParseTree T NT)) = ∅ :=
  rfl

@[simp]
theorem nonterminalsList_cons {T NT : Type*} [DecidableEq NT]
    (c : ParseTree T NT) (cs : List (ParseTree T NT)) :
    nonterminalsList (c :: cs) = c.nonterminals ∪ nonterminalsList cs :=
  rfl

@[simp]
theorem nonterminalsList_append {T NT : Type*} [DecidableEq NT]
    (cs₁ cs₂ : List (ParseTree T NT)) :
    nonterminalsList (cs₁ ++ cs₂) = nonterminalsList cs₁ ∪ nonterminalsList cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [ih, Finset.union_assoc]

mutual
  /-- The finset of terminal yields derived from occurrences of nonterminal `x` in `t`
  (`main.tex:598`). -/
  @[expose] def substringsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (x : NT) :
      ParseTree T NT → Finset (List T)
    | .leaf _ => ∅
    | .node nt cs =>
      (if nt = x then {yieldList cs} else ∅) ∪ substringsOfList x cs

  /-- Union of `substringsOf x` across sibling trees. -/
  @[expose] def substringsOfList {T NT : Type*} [DecidableEq T] [DecidableEq NT] (x : NT) :
      List (ParseTree T NT) → Finset (List T)
    | [] => ∅
    | c :: cs => c.substringsOf x ∪ substringsOfList x cs
end

@[simp]
theorem substringsOf_leaf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (x : NT) (a : T) :
    (ParseTree.leaf a : ParseTree T NT).substringsOf x = ∅ :=
  rfl

@[simp]
theorem substringsOf_node {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x nt : NT) (cs : List (ParseTree T NT)) :
    (ParseTree.node nt cs).substringsOf x =
      (if nt = x then {yieldList cs} else ∅) ∪ substringsOfList x cs :=
  rfl

@[simp]
theorem substringsOfList_nil {T NT : Type*} [DecidableEq T] [DecidableEq NT] (x : NT) :
    substringsOfList x ([] : List (ParseTree T NT)) = ∅ :=
  rfl

@[simp]
theorem substringsOfList_cons {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (c : ParseTree T NT) (cs : List (ParseTree T NT)) :
    substringsOfList x (c :: cs) = c.substringsOf x ∪ substringsOfList x cs :=
  rfl

@[simp]
theorem substringsOfList_append {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (cs₁ cs₂ : List (ParseTree T NT)) :
    substringsOfList x (cs₁ ++ cs₂) = substringsOfList x cs₁ ∪ substringsOfList x cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [ih, Finset.union_assoc]

mutual
  /-- The finset of terminal contexts in which nonterminal `x` appears inside `t`, relative to an
  ambient outer context `outer` (`main.tex:598`). -/
  @[expose] def contextsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT]
      (x : NT) (outer : Context T) : ParseTree T NT → Finset (Context T)
    | .leaf _ => ∅
    | .node nt cs =>
      (if nt = x then {outer} else ∅) ∪ contextsOfList x outer [] cs

  /-- Collect contexts of `x` across a list of sibling subtrees with accumulated left yield `l`. -/
  @[expose] def contextsOfList {T NT : Type*} [DecidableEq T] [DecidableEq NT]
      (x : NT) (outer : Context T) (l : List T) :
      List (ParseTree T NT) → Finset (Context T)
    | [] => ∅
    | c :: cs =>
      c.contextsOf x (outer.shift l (yieldList cs)) ∪
        contextsOfList x outer (l ++ c.yield) cs
end

@[simp]
theorem contextsOf_leaf {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (outer : Context T) (a : T) :
    (ParseTree.leaf a : ParseTree T NT).contextsOf x outer = ∅ :=
  rfl

@[simp]
theorem contextsOf_node {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (outer : Context T) (nt : NT) (cs : List (ParseTree T NT)) :
    (ParseTree.node nt cs).contextsOf x outer =
      (if nt = x then {outer} else ∅) ∪ contextsOfList x outer [] cs :=
  rfl

@[simp]
theorem contextsOfList_nil {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (outer : Context T) (l : List T) :
    contextsOfList x outer l ([] : List (ParseTree T NT)) = ∅ :=
  rfl

@[simp]
theorem contextsOfList_cons {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (outer : Context T) (l : List T) (c : ParseTree T NT) (cs : List (ParseTree T NT)) :
    contextsOfList x outer l (c :: cs) =
      c.contextsOf x (outer.shift l (yieldList cs)) ∪
        contextsOfList x outer (l ++ c.yield) cs :=
  rfl

/-- Shifting the left accumulator into the outer context leaves `contextsOfList` invariant. -/
theorem contextsOfList_shift_left {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (outer : Context T) (l₁ l₂ r : List T) (cs : List (ParseTree T NT)) :
    contextsOfList x (outer.shift l₁ r) l₂ cs =
      contextsOfList x (outer.shift [] r) (l₁ ++ l₂) cs := by
  induction cs generalizing l₂ with
  | nil => simp
  | cons hd tl ih =>
    simp only [contextsOfList_cons, Context.shift_shift, List.nil_append]
    rw [ih (l₂ ++ hd.yield), List.append_assoc]

/-- Appending two sibling lists splits `contextsOfList` into a right-shifted prefix pass and a
left-shifted suffix pass. -/
theorem contextsOfList_append {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (x : NT) (outer : Context T) (l : List T) (cs₁ cs₂ : List (ParseTree T NT)) :
    contextsOfList x outer l (cs₁ ++ cs₂) =
      contextsOfList x (outer.shift [] (yieldList cs₂)) l cs₁ ∪
        contextsOfList x outer (l ++ yieldList cs₁) cs₂ := by
  induction cs₁ generalizing l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, contextsOfList_cons, yieldList_append, yieldList_cons]
    rw [ih (l ++ hd.yield), Finset.union_assoc, List.append_assoc]
    congr 2
    ext <;> simp [Context.shift, List.append_assoc]

mutual
  /-- Every substring of a nonterminal in `t` is a contiguous substring of `t.yield`. -/
  theorem mem_substringsOf_isInfix {T NT : Type*} [DecidableEq T] [DecidableEq NT]
      {x : NT} {u : List T} :
      ∀ {t : ParseTree T NT}, u ∈ t.substringsOf x → u <:+: t.yield
    | .leaf _, h => by simp at h
    | .node nt cs, hu => by
      simp only [substringsOf_node, Finset.mem_union] at hu
      rcases hu with hhere | hcs
      · split_ifs at hhere with hnt
        · simp only [Finset.mem_singleton] at hhere
          subst hhere
          exact List.infix_rfl
        · simp at hhere
      · exact mem_substringsOfList_isInfix hcs

  /-- List counterpart of `mem_substringsOf_isInfix`. -/
  theorem mem_substringsOfList_isInfix {T NT : Type*} [DecidableEq T] [DecidableEq NT]
      {x : NT} {u : List T} :
      ∀ {cs : List (ParseTree T NT)},
        u ∈ substringsOfList x cs → u <:+: yieldList cs
    | [], h => by simp at h
    | c :: cs, h => by
      simp only [substringsOfList_cons, Finset.mem_union] at h
      rcases h with hc | hcs
      · exact (mem_substringsOf_isInfix hc).trans List.infix_append_left
      · exact (mem_substringsOfList_isInfix hcs).trans List.infix_append_right
end

mutual
  /-- Every context of a nonterminal `x` in `t` plugs some substring of `x` in `t` to recover
  `outer.plug t.yield`. -/
  theorem mem_contextsOf_exists_plug {T NT : Type*} [DecidableEq T] [DecidableEq NT]
      {x : NT} :
      ∀ {t : ParseTree T NT} {outer c : Context T},
        c ∈ t.contextsOf x outer →
        ∃ u ∈ t.substringsOf x, c.plug u = outer.plug t.yield
    | .leaf _, _, _, hc => by simp at hc
    | .node nt cs, outer, c, hc => by
      simp only [contextsOf_node, Finset.mem_union] at hc
      rcases hc with hhere | hcs
      · split_ifs at hhere with hnt
        · simp only [Finset.mem_singleton] at hhere
          subst hhere
          refine ⟨yieldList cs, ?_, rfl⟩
          simp [hnt]
        · simp at hhere
      · obtain ⟨u, hu, hplug⟩ := mem_contextsOfList_exists_plug (l := []) hcs
        refine ⟨u, by simp [hu], ?_⟩
        simpa using hplug

  /-- List counterpart of `mem_contextsOf_exists_plug`. -/
  theorem mem_contextsOfList_exists_plug {T NT : Type*} [DecidableEq T] [DecidableEq NT]
      {x : NT} :
      ∀ {cs : List (ParseTree T NT)} {outer c : Context T} {l : List T},
        c ∈ contextsOfList x outer l cs →
        ∃ u ∈ substringsOfList x cs,
          c.plug u = outer.plug (l ++ yieldList cs)
    | [], _, _, _, h => by simp at h
    | hd :: tl, outer, c, l, h => by
      simp only [contextsOfList_cons, Finset.mem_union] at h
      rcases h with h1 | h2
      · obtain ⟨u, hu, hplug⟩ := mem_contextsOf_exists_plug h1
        refine ⟨u, by simp [hu], ?_⟩
        simpa [Context.shift_plug, List.append_assoc] using hplug
      · obtain ⟨u, hu, hplug⟩ := mem_contextsOfList_exists_plug h2
        refine ⟨u, by simp [hu], ?_⟩
        simpa [List.append_assoc] using hplug
end

mutual
  /-- A nonterminal occurs in `t` iff its substring set in `t` is nonempty. -/
  theorem mem_nonterminals_iff_substringsOf_nonempty {T NT : Type*} [DecidableEq T]
      [DecidableEq NT] {x : NT} :
      ∀ {t : ParseTree T NT}, x ∈ t.nonterminals ↔ (t.substringsOf x).Nonempty
    | .leaf _ => by simp
    | .node nt cs => by
      simp only [nonterminals_node, Finset.mem_insert, substringsOf_node, Finset.union_nonempty]
      constructor
      · rintro (rfl | hcs)
        · left; simp
        · right; exact mem_nonterminalsList_iff_substringsOfList_nonempty.mp hcs
      · rintro (hhere | hcs)
        · left
          split_ifs at hhere with hnt
          · exact hnt.symm
          · simp at hhere
        · right; exact mem_nonterminalsList_iff_substringsOfList_nonempty.mpr hcs

  /-- List counterpart of `mem_nonterminals_iff_substringsOf_nonempty`. -/
  theorem mem_nonterminalsList_iff_substringsOfList_nonempty {T NT : Type*} [DecidableEq T]
      [DecidableEq NT] {x : NT} :
      ∀ {cs : List (ParseTree T NT)},
        x ∈ nonterminalsList cs ↔ (substringsOfList x cs).Nonempty
    | [] => by simp
    | hd :: tl => by
      simp only [nonterminalsList_cons, Finset.mem_union, substringsOfList_cons,
        Finset.union_nonempty]
      rw [mem_nonterminals_iff_substringsOf_nonempty,
        mem_nonterminalsList_iff_substringsOfList_nonempty]
end

mutual
  /-- The finite set of context-free production rules extracted from a parse tree `t`
  (`main.tex:576`). -/
  @[expose] def rules {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
      ParseTree T NT → Finset (ContextFreeRule T NT)
    | .leaf _ => ∅
    | .node nt cs => insert ⟨nt, cs.map rootSymbol⟩ (rulesList cs)

  /-- Union of production rules across sibling parse trees. -/
  @[expose] def rulesList {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
      List (ParseTree T NT) → Finset (ContextFreeRule T NT)
    | [] => ∅
    | c :: cs => c.rules ∪ rulesList cs
end

@[simp]
theorem rules_leaf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (a : T) :
    (ParseTree.leaf a : ParseTree T NT).rules = ∅ :=
  rfl

@[simp]
theorem rules_node {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (nt : NT) (cs : List (ParseTree T NT)) :
    (ParseTree.node nt cs).rules =
      insert ⟨nt, cs.map rootSymbol⟩ (rulesList cs) :=
  rfl

@[simp]
theorem rulesList_nil {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
    rulesList ([] : List (ParseTree T NT)) = ∅ :=
  rfl

@[simp]
theorem rulesList_cons {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (c : ParseTree T NT) (cs : List (ParseTree T NT)) :
    rulesList (c :: cs) = c.rules ∪ rulesList cs :=
  rfl

@[simp]
theorem rulesList_append {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (cs₁ cs₂ : List (ParseTree T NT)) :
    rulesList (cs₁ ++ cs₂) = rulesList cs₁ ∪ rulesList cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih => simp [ih, Finset.union_assoc]

mutual
  /-- Any CFG containing all rules of a parse tree `t` derives `t.yield` from `t.rootSymbol`. -/
  theorem derives_yield {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
      ∀ {t : ParseTree T g.NT}, t.rules ⊆ g.rules →
        g.Derives [t.rootSymbol] (t.yield.map Symbol.terminal)
    | .leaf _, _ => ContextFreeGrammar.Derives.refl _
    | .node nt cs, hsub => by
      simp only [rules_node, Finset.insert_subset_iff] at hsub
      have hstep : g.Produces [.nonterminal nt] (cs.map rootSymbol) :=
        ⟨⟨nt, cs.map rootSymbol⟩, hsub.1, ContextFreeRule.Rewrites.input_output⟩
      exact hstep.trans_derives (derives_yieldList g hsub.2)

  /-- List counterpart of `derives_yield`. -/
  theorem derives_yieldList {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
      [DecidableEq g.NT] :
      ∀ {cs : List (ParseTree T g.NT)}, rulesList cs ⊆ g.rules →
        g.Derives (cs.map rootSymbol) ((yieldList cs).map Symbol.terminal)
    | [], _ => ContextFreeGrammar.Derives.refl []
    | hd :: tl, hsub => by
      simp only [rulesList_cons, Finset.union_subset_iff] at hsub
      have h1 := derives_yield g hsub.1
      have h2 := derives_yieldList g hsub.2
      simpa [List.map_append] using h1.append h2
end

mutual
  /-- Any CFG containing all rules of `t` derives every yield in `t.substringsOf x` from `x`. -/
  theorem derives_of_mem_substringsOf {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
      [DecidableEq g.NT] {x : g.NT} {u : List T} :
      ∀ {t : ParseTree T g.NT}, t.rules ⊆ g.rules → u ∈ t.substringsOf x →
        g.Derives [.nonterminal x] (u.map Symbol.terminal)
    | .leaf _, _, h => by simp at h
    | .node nt cs, hsub, hu => by
      simp only [substringsOf_node, Finset.mem_union] at hu
      rcases hu with hhere | hcs
      · split_ifs at hhere with hnt
        · simp only [Finset.mem_singleton] at hhere
          subst hnt hhere
          exact derives_yield g hsub
        · simp at hhere
      · simp only [rules_node, Finset.insert_subset_iff] at hsub
        exact derives_of_mem_substringsOfList g hsub.2 hcs

  /-- List counterpart of `derives_of_mem_substringsOf`. -/
  theorem derives_of_mem_substringsOfList {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
      [DecidableEq g.NT] {x : g.NT} {u : List T} :
      ∀ {cs : List (ParseTree T g.NT)}, rulesList cs ⊆ g.rules →
        u ∈ substringsOfList x cs →
        g.Derives [.nonterminal x] (u.map Symbol.terminal)
    | [], _, h => by simp at h
    | hd :: tl, hsub, h => by
      simp only [rulesList_cons, Finset.union_subset_iff] at hsub
      simp only [substringsOfList_cons, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact derives_of_mem_substringsOf g hsub.1 h1
      · exact derives_of_mem_substringsOfList g hsub.2 h2
end

mutual
  /-- Any CFG containing all rules of `t` derives the contextual sentential form
  `p ++ [x] ++ q` for every context `p □ q ∈ t.contextsOf x outer` shifted from `outer`. -/
  theorem derives_of_mem_contextsOf {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
      [DecidableEq g.NT] {x : g.NT} :
      ∀ {t : ParseTree T g.NT} {outer c : Context T},
        t.rules ⊆ g.rules → c ∈ t.contextsOf x outer →
        g.Derives
          (outer.prefixWord.map Symbol.terminal ++ [t.rootSymbol] ++
            outer.suffixWord.map Symbol.terminal)
          (c.prefixWord.map Symbol.terminal ++ [.nonterminal x] ++
            c.suffixWord.map Symbol.terminal)
    | .leaf _, _, _, _, hc => by simp at hc
    | .node nt cs, outer, c, hsub, hc => by
      simp only [contextsOf_node, Finset.mem_union] at hc
      rcases hc with hhere | hcs
      · split_ifs at hhere with hnt
        · simp only [Finset.mem_singleton] at hhere
          subst hnt hhere
          exact ContextFreeGrammar.Derives.refl _
        · simp at hhere
      · simp only [rules_node, Finset.insert_subset_iff] at hsub
        have hstep : g.Produces [.nonterminal nt] (cs.map rootSymbol) :=
          ⟨⟨nt, cs.map rootSymbol⟩, hsub.1, ContextFreeRule.Rewrites.input_output⟩
        have houter := (hstep.append_left (outer.prefixWord.map Symbol.terminal)).append_right
          (outer.suffixWord.map Symbol.terminal)
        have hrest := derives_of_mem_contextsOfList g (l := []) hsub.2 hcs
        exact houter.trans_derives (by simpa [List.append_assoc] using hrest)

  /-- List counterpart of `derives_of_mem_contextsOf`. -/
  theorem derives_of_mem_contextsOfList {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
      [DecidableEq g.NT] {x : g.NT} :
      ∀ {cs : List (ParseTree T g.NT)} {outer c : Context T} {l : List T},
        rulesList cs ⊆ g.rules → c ∈ contextsOfList x outer l cs →
        g.Derives
          ((outer.prefixWord ++ l).map Symbol.terminal ++ cs.map rootSymbol ++
            outer.suffixWord.map Symbol.terminal)
          (c.prefixWord.map Symbol.terminal ++ [.nonterminal x] ++
            c.suffixWord.map Symbol.terminal)
    | [], _, _, _, _, h => by simp at h
    | hd :: tl, outer, c, l, hsub, h => by
      simp only [rulesList_cons, Finset.union_subset_iff] at hsub
      simp only [contextsOfList_cons, Finset.mem_union] at h
      rcases h with h1 | h2
      · have htl := derives_yieldList g hsub.2
        have hstep1 :
            g.Derives
              ((outer.prefixWord ++ l).map Symbol.terminal ++
                (hd.rootSymbol :: tl.map rootSymbol) ++
                outer.suffixWord.map Symbol.terminal)
              ((outer.shift l (yieldList tl)).prefixWord.map Symbol.terminal ++
                [hd.rootSymbol] ++
                (outer.shift l (yieldList tl)).suffixWord.map Symbol.terminal) := by
          have haux := (htl.append_left
            ((outer.prefixWord ++ l).map Symbol.terminal ++ [hd.rootSymbol])).append_right
            (outer.suffixWord.map Symbol.terminal)
          simpa [Context.shift, List.map_append, List.append_assoc] using haux
        have hhd := derives_of_mem_contextsOf g hsub.1 h1
        exact hstep1.trans hhd
      · have hhd := derives_yield g hsub.1
        have hstep1 :
            g.Derives
              ((outer.prefixWord ++ l).map Symbol.terminal ++
                (hd.rootSymbol :: tl.map rootSymbol) ++
                outer.suffixWord.map Symbol.terminal)
              (((outer.prefixWord ++ (l ++ hd.yield)).map Symbol.terminal ++
                tl.map rootSymbol) ++ outer.suffixWord.map Symbol.terminal) := by
          have haux := (hhd.append_left ((outer.prefixWord ++ l).map Symbol.terminal)).append_right
            (tl.map rootSymbol ++ outer.suffixWord.map Symbol.terminal)
          simpa [List.map_append, List.append_assoc] using haux
        have htl := derives_of_mem_contextsOfList g hsub.2 h2
        exact hstep1.trans htl
end

/-- Construct the flat parse tree for an example string `w` under start symbol `start`
(`main.tex:666`). -/
@[expose] def flatParseTree {T NT : Type*} (start : NT) (w : List T) : ParseTree T NT :=
  .node start (w.map .leaf)

/-- The root symbol of `flatParseTree start w` is `.nonterminal start`. -/
@[simp]
theorem flatParseTree_rootSymbol {T NT : Type*} (start : NT) (w : List T) :
    (flatParseTree start w).rootSymbol = .nonterminal start :=
  rfl

@[simp]
theorem flatParseTree_yield {T NT : Type*} (start : NT) (w : List T) :
    (flatParseTree start w).yield = w := by
  simp only [flatParseTree, yield_node]
  induction w with
  | nil => rfl
  | cons a tl ih => simp [ih]

@[simp]
theorem flatParseTree_nonterminals {T NT : Type*} [DecidableEq NT] (start : NT) (w : List T) :
    (flatParseTree start w).nonterminals = {start} := by
  simp only [flatParseTree, nonterminals_node]
  suffices h : nonterminalsList (w.map (ParseTree.leaf : T → ParseTree T NT)) = ∅ by
    simp [h]
  induction w with
  | nil => rfl
  | cons a tl ih => simp [ih]

@[simp]
theorem flatParseTree_substringsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (start x : NT) (w : List T) :
    (flatParseTree start w).substringsOf x = if start = x then {w} else ∅ := by
  have hs : ∀ v : List T,
      substringsOfList x (v.map (ParseTree.leaf : T → ParseTree T NT)) = ∅ := by
    intro v
    induction v with
    | nil => rfl
    | cons a tl ih => simp [ih]
  have hy : yieldList (w.map (ParseTree.leaf : T → ParseTree T NT)) = w :=
    flatParseTree_yield start w
  simp [flatParseTree, hy, hs]

@[simp]
theorem flatParseTree_contextsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (start x : NT) (outer : Context T) (w : List T) :
    (flatParseTree start w).contextsOf x outer = if start = x then {outer} else ∅ := by
  have hc : ∀ (v : List T) (l : List T), contextsOfList x outer l
      (v.map (ParseTree.leaf : T → ParseTree T NT)) = ∅ := by
    intro v
    induction v with
    | nil => intro _; rfl
    | cons a tl ih => intro l; simp [ih]
  simp [flatParseTree, hc]

@[simp]
theorem flatParseTree_rules {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (start : NT) (w : List T) :
    (flatParseTree start w).rules = {⟨start, w.map Symbol.terminal⟩} := by
  have hr : ∀ v : List T, rulesList (v.map (ParseTree.leaf : T → ParseTree T NT)) = ∅ := by
    intro v
    induction v with
    | nil => rfl
    | cons a tl ih => simp [ih]
  have hm : ∀ v : List T, (v.map (ParseTree.leaf : T → ParseTree T NT)).map rootSymbol =
      v.map Symbol.terminal := by
    intro v
    induction v with
    | nil => rfl
    | cons a tl ih => simp [ih]
  simp [flatParseTree, hr, hm]

end ParseTree

end ParseTrees

section ForestOperations

/-- Build the initial forest of flat parse trees from a list of examples `E`
(`main.tex:565,666`). -/
@[expose] def buildFlatParseTrees {T NT : Type*} (start : NT) (E : List (List T)) :
    List (ParseTree T NT) :=
  E.map (ParseTree.flatParseTree start)

/-- Yields of `buildFlatParseTrees start E` recover the original example list `E`. -/
theorem buildFlatParseTrees_map_yield {T NT : Type*} (start : NT) (E : List (List T)) :
    (buildFlatParseTrees start E).map ParseTree.yield = E := by
  simp [buildFlatParseTrees, List.map_map, Function.comp_def]

/-- Membership characterization for `buildFlatParseTrees`. -/
theorem mem_buildFlatParseTrees_iff {T NT : Type*} {start : NT} {E : List (List T)}
    {t : ParseTree T NT} :
    t ∈ buildFlatParseTrees start E ↔ ∃ e ∈ E, t = ParseTree.flatParseTree start e := by
  simp [buildFlatParseTrees, eq_comm]

/-- Complete set of nonterminals `N = ⋃_{t ∈ F} NT(t)` across a parse-tree forest `F`
(`main.tex:597`). -/
@[expose] def forestNonterminals {T NT : Type*} [DecidableEq NT]
    (F : List (ParseTree T NT)) : Finset NT :=
  F.foldr (fun t acc ↦ t.nonterminals ∪ acc) ∅

/-- Every nonterminal occurring in `buildFlatParseTrees start E` equals `start`. -/
theorem eq_start_of_mem_forestNonterminals_buildFlatParseTrees {T NT : Type*} [DecidableEq NT]
    {start : NT} {E : List (List T)} {x : NT}
    (hx : x ∈ forestNonterminals (buildFlatParseTrees start E)) :
    x = start := by
  induction E with
  | nil => simp [forestNonterminals, buildFlatParseTrees] at hx
  | cons e es ih =>
    simp only [forestNonterminals, buildFlatParseTrees, List.map_cons, List.foldr_cons,
      Finset.mem_union, ParseTree.flatParseTree_nonterminals, Finset.mem_singleton] at hx
    rcases hx with rfl | hrest
    · rfl
    · exact ih hrest

/-- Set `Sub(x)` of all terminal yields derived from nonterminal `x` across `F`
(`main.tex:598`). -/
@[expose] def forestSubstrings {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (x : NT) : Finset (List T) :=
  F.foldr (fun t acc ↦ t.substringsOf x ∪ acc) ∅

/-- Set `Con(x)` of all contexts in which nonterminal `x` appears across `F` (`main.tex:598`). -/
@[expose] def forestContexts {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (x : NT) : Finset (Context T) :=
  F.foldr (fun t acc ↦ t.contextsOf x Context.empty ∪ acc) ∅

/-- First-order swap set `S = ⋃_{x ∈ N} (Sub(x) ⊙ Con(x))` of a parse-tree forest `F`
(`main.tex:599-601,874`). -/
@[expose] def swapSet {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) : Finset (List T) :=
  (forestNonterminals F).biUnion fun x ↦
    contextProductFinset (forestSubstrings F x) (forestContexts F x)

/-- **First-order Swap Correctness** (`main.tex:595-602`): a parse-tree forest `F` satisfies
first-order swap correctness with respect to target language `L` iff every string in `swapSet F`
belongs to `L`. -/
def FirstOrderSwapCorrect {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (L : Language T) : Prop :=
  ∀ w ∈ swapSet F, w ∈ L

/-- The formal language accepted by a Boolean membership oracle (`main.tex:207,614`). -/
def oracleLanguage {T : Type*} (oracle : List T → Bool) : Language T :=
  { w | oracle w = true }

@[simp]
theorem mem_oracleLanguage_iff {T : Type*} (oracle : List T → Bool) (w : List T) :
    w ∈ oracleLanguage oracle ↔ oracle w = true :=
  Iff.rfl

theorem FirstOrderSwapCorrect.mem {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {L : Language T}
    (h : FirstOrderSwapCorrect F L) {w : List T} (hw : w ∈ swapSet F) : w ∈ L :=
  h w hw

theorem FirstOrderSwapCorrect.of_forall {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {L : Language T}
    (h : ∀ w ∈ swapSet F, w ∈ L) : FirstOrderSwapCorrect F L :=
  h

/-- Union of all context-free production rules extracted from a forest `F` (`main.tex:576`). -/
@[expose] def forestRules {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) : Finset (ContextFreeRule T NT) :=
  F.foldr (fun t acc ↦ t.rules ∪ acc) ∅

/-- Extract a `Mathlib` `ContextFreeGrammar` (`ToGrammar(T)` in Algorithm 2, `main.tex:576`)
from a parse-tree forest `F` with designated start symbol `start`. -/
abbrev toGrammar {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (start : NT) (F : List (ParseTree T NT)) : ContextFreeGrammar T :=
  ⟨NT, start, forestRules F⟩

theorem mem_forestNonterminals_iff {T NT : Type*} [DecidableEq NT]
    {F : List (ParseTree T NT)} {x : NT} :
    x ∈ forestNonterminals F ↔ ∃ t ∈ F, x ∈ t.nonterminals := by
  induction F with
  | nil => simp [forestNonterminals]
  | cons hd tl ih =>
    change x ∈ hd.nonterminals ∪ forestNonterminals tl ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem mem_forestSubstrings_iff {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {x : NT} {u : List T} :
    u ∈ forestSubstrings F x ↔ ∃ t ∈ F, u ∈ t.substringsOf x := by
  induction F with
  | nil => simp [forestSubstrings]
  | cons hd tl ih =>
    change u ∈ hd.substringsOf x ∪ forestSubstrings tl x ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem mem_forestContexts_iff {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {x : NT} {c : Context T} :
    c ∈ forestContexts F x ↔ ∃ t ∈ F, c ∈ t.contextsOf x Context.empty := by
  induction F with
  | nil => simp [forestContexts]
  | cons hd tl ih =>
    change c ∈ hd.contextsOf x Context.empty ∪ forestContexts tl x ↔ _
    rw [Finset.mem_union, ih]
    simp

theorem mem_swapSet_iff {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {w : List T} :
    w ∈ swapSet F ↔
      ∃ x ∈ forestNonterminals F, ∃ u ∈ forestSubstrings F x, ∃ c ∈ forestContexts F x,
        c.plug u = w := by
  simp only [swapSet, Finset.mem_biUnion, mem_contextProductFinset_iff]

/-- Characterization of `FirstOrderSwapCorrect` by quantifying over nonterminals, substrings,
and contexts (`main.tex:595-602`). -/
theorem firstOrderSwapCorrect_iff {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {L : Language T} :
    FirstOrderSwapCorrect F L ↔
      ∀ x ∈ forestNonterminals F, ∀ u ∈ forestSubstrings F x, ∀ c ∈ forestContexts F x,
        c.plug u ∈ L := by
  constructor
  · intro h x hx u hu c hc
    exact h _ (mem_swapSet_iff.mpr ⟨x, hx, u, hu, c, hc, rfl⟩)
  · intro h w hw
    rcases mem_swapSet_iff.mp hw with ⟨x, hx, u, hu, c, hc, rfl⟩
    exact h x hx u hu c hc

theorem rules_subset_forestRules {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {t : ParseTree T NT} (ht : t ∈ F) :
    t.rules ⊆ forestRules F := by
  induction F with
  | nil => simp at ht
  | cons hd tl ih =>
    simp only [List.mem_cons] at ht
    change t.rules ⊆ hd.rules ∪ forestRules tl
    rcases ht with rfl | htl
    · exact Finset.subset_union_left
    · exact (ih htl).trans Finset.subset_union_right

theorem mem_forestRules_iff {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {r : ContextFreeRule T NT} :
    r ∈ forestRules F ↔ ∃ t ∈ F, r ∈ t.rules := by
  induction F with
  | nil => simp [forestRules]
  | cons hd tl ih =>
    change r ∈ hd.rules ∪ forestRules tl ↔ _
    rw [Finset.mem_union, ih]
    simp

/-- Every parse tree rooted at `start` in `F` has its yield in `(toGrammar start F).language`. -/
theorem yield_mem_toGrammar_language {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {start : NT} {F : List (ParseTree T NT)} {t : ParseTree T NT}
    (ht : t ∈ F) (hroot : t.rootSymbol = .nonterminal start) :
    t.yield ∈ (toGrammar start F).language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have h := ParseTree.derives_yield (toGrammar start F) (rules_subset_forestRules ht)
  simpa [hroot] using h

/-- **First-order Swap Derivability**: If every tree in `F` is rooted at `start`, then every
string in `swapSet F` is generated by `toGrammar start F`. -/
theorem swapSet_subset_toGrammar_language {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {start : NT} {F : List (ParseTree T NT)}
    (hroots : ∀ t ∈ F, t.rootSymbol = .nonterminal start) :
    ∀ w ∈ swapSet F, w ∈ (toGrammar start F).language := by
  intro w hw
  rcases mem_swapSet_iff.mp hw with ⟨x, _, u, hu, c, hc, rfl⟩
  rcases mem_forestSubstrings_iff.mp hu with ⟨t₁, ht₁, hu₁⟩
  rcases mem_forestContexts_iff.mp hc with ⟨t₂, ht₂, hc₂⟩
  have hctx := ParseTree.derives_of_mem_contextsOf (toGrammar start F)
    (rules_subset_forestRules ht₂) hc₂
  have hsub := ParseTree.derives_of_mem_substringsOf (toGrammar start F)
    (rules_subset_forestRules ht₁) hu₁
  have hctx' :
      (toGrammar start F).Derives [.nonterminal start]
        (c.prefixWord.map Symbol.terminal ++ [.nonterminal x] ++
          c.suffixWord.map Symbol.terminal) := by
    rw [hroots t₂ ht₂] at hctx
    simpa [Context.empty] using hctx
  have hplug := (hsub.append_left (c.prefixWord.map Symbol.terminal)).append_right
    (c.suffixWord.map Symbol.terminal)
  have htotal := hctx'.trans hplug
  rw [ContextFreeGrammar.mem_language_iff]
  simpa [Context.plug, List.map_append, List.append_assoc] using htotal

/-- Every tree yield in `F` belongs to `swapSet F` when all trees are rooted at `start`. -/
theorem yield_mem_swapSet {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {start : NT} {F : List (ParseTree T NT)} {t : ParseTree T NT}
    (ht : t ∈ F) (hroot : t.rootSymbol = .nonterminal start) :
    t.yield ∈ swapSet F := by
  cases t with
  | leaf a => simp at hroot
  | node nt cs =>
    simp only [ParseTree.rootSymbol_node, Symbol.nonterminal.injEq] at hroot
    subst hroot
    refine mem_swapSet_iff.mpr ⟨nt, ?_, ParseTree.yieldList cs, ?_,
      Context.empty, ?_, by simp⟩
    · exact mem_forestNonterminals_iff.mpr ⟨.node nt cs, ht, by simp⟩
    · exact mem_forestSubstrings_iff.mpr ⟨.node nt cs, ht, by simp⟩
    · exact mem_forestContexts_iff.mpr ⟨.node nt cs, ht, by simp⟩

/-- **Flat Parse Trees Exact Language (`main.tex:666`)**: The grammar extracted from flat parse
trees over `E` generates precisely the set of strings in `E`. -/
theorem toGrammar_buildFlatParseTrees_language {T : Type*} {NT : Type}
    [DecidableEq T] [DecidableEq NT] (start : NT) (E : List (List T)) :
    (toGrammar start (buildFlatParseTrees start E)).language = { w | w ∈ E } := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (toGrammar start (buildFlatParseTrees start E)).Derives
      [.nonterminal start] (w.map Symbol.terminal) ↔ w ∈ E
  constructor
  · intro hder
    rw [ContextFreeGrammar.derives_nonterminal_iff] at hder
    rcases hder with hnil | ⟨r, hr, _, hder'⟩
    · exfalso
      have hmem : Symbol.nonterminal start ∈
          (w.map Symbol.terminal : List (Symbol T NT)) := by
        rw [hnil]; simp
      simp at hmem
    · rw [mem_forestRules_iff] at hr
      rcases hr with ⟨t, ht, hrt⟩
      simp only [buildFlatParseTrees, List.mem_map] at ht
      rcases ht with ⟨e, he, rfl⟩
      simp only [ParseTree.flatParseTree_rules, Finset.mem_singleton] at hrt
      subst hrt
      rw [ContextFreeGrammar.derives_map_terminal_iff] at hder'
      have heq : w = e :=
        List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hder'
      simpa [heq] using he
  · intro hw
    have ht : ParseTree.flatParseTree start w ∈ buildFlatParseTrees start E :=
      List.mem_map.mpr ⟨w, hw, rfl⟩
    have h := yield_mem_toGrammar_language (start := start) ht rfl
    simpa [ParseTree.flatParseTree_yield] using h

/-- **Flat Parse Trees First-Order Swap Correctness (`main.tex:665-675`)**: Flat parse trees built
from valid examples `E ⊆ L` satisfy first-order swap correctness with respect to `L`. -/
theorem firstOrderSwapCorrect_buildFlatParseTrees {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (start : NT) (E : List (List T)) (L : Language T) (hE : ∀ e ∈ E, e ∈ L) :
    FirstOrderSwapCorrect (buildFlatParseTrees start E) L := by
  rw [firstOrderSwapCorrect_iff]
  intro x hx u hu c hc
  rcases mem_forestNonterminals_iff.mp hx with ⟨t₀, ht₀, hx₀⟩
  simp only [buildFlatParseTrees, List.mem_map] at ht₀
  rcases ht₀ with ⟨e₀, _, rfl⟩
  simp only [ParseTree.flatParseTree_nonterminals, Finset.mem_singleton] at hx₀
  subst hx₀
  rcases mem_forestSubstrings_iff.mp hu with ⟨t₁, ht₁, hu₁⟩
  simp only [buildFlatParseTrees, List.mem_map] at ht₁
  rcases ht₁ with ⟨e₁, he₁, rfl⟩
  simp only [ParseTree.flatParseTree_substringsOf, ↓reduceIte, Finset.mem_singleton] at hu₁
  subst hu₁
  rcases mem_forestContexts_iff.mp hc with ⟨t₂, ht₂, hc₂⟩
  simp only [buildFlatParseTrees, List.mem_map] at ht₂
  rcases ht₂ with ⟨e₂, _, rfl⟩
  simp only [ParseTree.flatParseTree_contextsOf, ↓reduceIte, Finset.mem_singleton] at hc₂
  subst hc₂
  simpa using hE u he₁

end ForestOperations

end Papers.arxiv_2601_12385
