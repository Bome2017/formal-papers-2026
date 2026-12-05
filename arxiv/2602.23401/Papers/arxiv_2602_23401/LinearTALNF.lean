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

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Terminal-Anchored Linear Normal Form (TALNF): Unit-Free Linear-Size Conversion

This module proves the sharp linear-size TALNF conversion for unit-free, `ε`-free (except
possibly `S → ε`) linear CFGs, corresponding to the prefix/suffix chaining phase of Lemma 3.1
(`lem:talnf`, `main.tex:298-341`) of Alpay & Sarioglu (`arXiv:2602.23401`).

- `linear_to_talnf_unit_eps_free`: every unit-free, `ε`-free (except possibly `S → ε`) linear
  CFG `g` over any alphabet `T` admits an equivalent finite-nonterminal TALNF grammar `g'` with
  `numProductions g' ≤ totalRhsLength g + 1`.

See `LinearTALNFCounterexample.lean` for the unconditional disproof of the `O(|P|)` claim when
unit rules are present, and `LinearTALNFGeneral.lean` for the `O(|N| · totalRhsLength g)`
conversion for general finite linear CFGs.
-/

namespace Papers.arxiv_2602_23401

public section

private theorem not_derivesIn_zero_nt_terminal' {T : Type*} {g : ContextFreeGrammar T}
    (A : g.NT) (w : List T) (h : DerivesIn g 0 [.nonterminal A] (w.map .terminal)) : False := by
  generalize hs : [Symbol.nonterminal A] = s at h
  generalize ht : w.map Symbol.terminal = t at h
  cases h
  rw [← hs] at ht
  cases w <;> simp at ht

private theorem derivesIn_succ_elim' {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    {u v : List (Symbol T g.NT)} (h : DerivesIn g (m + 1) u v) :
    ∃ mid, g.Produces u mid ∧ DerivesIn g m mid v := by
  cases h with
  | head hp hr => exact ⟨_, hp, hr⟩

private theorem derivesIn_singleton_terminal_eq_zero {T : Type*} {g : ContextFreeGrammar T}
    {k : ℕ} {a : T} {s : List (Symbol T g.NT)}
    (h : DerivesIn g k [.terminal a] s) : k = 0 := by
  generalize hu : [Symbol.terminal (N := g.NT) a] = u at h
  cases h with
  | refl => rfl
  | head hp _ =>
    obtain ⟨r, -, hrw⟩ := hp
    obtain ⟨p, q, hpq, -⟩ := hrw.exists_parts
    rw [← hu] at hpq
    cases p with
    | nil => cases hpq
    | cons _ p' => cases p' <;> cases hpq

/-- Canonical structural split of a linear production RHS into either a pure terminal list
`Sum.inl x` or `Sum.inr (x, B, y)`. -/
def splitLinearRhs {T N : Type*} :
    List (Symbol T N) → List T ⊕ (List T × N × List T)
  | [] => .inl []
  | .terminal a :: rest =>
    match splitLinearRhs rest with
    | .inl x => .inl (a :: x)
    | .inr (x, B, y) => .inr (a :: x, B, y)
  | .nonterminal B :: rest =>
    .inr ([], B, rest.filterMap fun s ↦ match s with | .terminal a => some a | _ => none)

/-- Correctness of `splitLinearRhs` on any linear production. -/
theorem splitLinearRhs_spec {T N : Type*} {A : N} {rhs : List (Symbol T N)}
    (hlin : IsLinearRule (⟨A, rhs⟩ : ContextFreeRule T N)) :
    match splitLinearRhs rhs with
    | .inl x => rhs = x.map .terminal
    | .inr (x, B, y) => rhs = x.map .terminal ++ [.nonterminal B] ++ y.map .terminal := by
  induction rhs with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | terminal a =>
      have hrest : IsLinearRule (⟨A, rest⟩ : ContextFreeRule T N) := by
        rw [isLinearRule_iff] at hlin ⊢
        rcases hlin with ⟨x, hx⟩ | ⟨x, y, B, hx⟩
        · cases x with
          | nil => cases hx
          | cons a' x' =>
            simp only [List.map_cons, List.cons.injEq] at hx
            exact Or.inl ⟨x', hx.2⟩
        · cases x with
          | nil => cases hx
          | cons a' x' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hx
            exact Or.inr ⟨x', y, B, hx.2⟩
      have hih := ih hrest
      dsimp only [splitLinearRhs]
      cases hs : splitLinearRhs rest with
      | inl x => rw [hs] at hih; simp [hih]
      | inr p => rcases p with ⟨x, B, y⟩; rw [hs] at hih; simp [hih]
    | nonterminal B =>
      dsimp only [splitLinearRhs]
      rw [isLinearRule_iff] at hlin
      rcases hlin with ⟨x, hx⟩ | ⟨x, y, B', hx⟩
      · cases x <;> cases hx
      · cases x with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append,
            List.cons.injEq, Symbol.nonterminal.injEq] at hx
          rcases hx with ⟨rfl, rfl⟩
          have hfm : (y.map (Symbol.terminal (N := N))).filterMap
              (fun s ↦ match s with | .terminal a => some a | _ => none) = y := by
            clear ih
            induction y with
            | nil => rfl
            | cons a t iht => rw [List.map_cons, List.filterMap_cons]; exact congrArg (a :: ·) iht
          simp [hfm]
        | cons _ _ => cases hx

/-! ### Part 1: Canonical Terminal Chaining over `Type 0` Alphabets -/

/-- Auxiliary nonterminal type for terminal-anchored prefix/suffix chaining (`main.tex:298-337`). -/
private inductive ChainNT (T N : Type) : Type
  | orig (A : N)
  | term (s : List T)
  | suf (B : N) (yrev : List T)
  | pre (x : List T) (B : N) (yrev : List T)
  deriving DecidableEq

private def termChainRules {T N : Type} :
    List T → List (ContextFreeRule T (ChainNT T N))
  | [] => []
  | [a] => [⟨.term [a], [.terminal a]⟩]
  | a :: b :: rest =>
    ⟨.term (a :: b :: rest), [.terminal a, .nonterminal (.term (b :: rest))]⟩ ::
      termChainRules (b :: rest)

private def sufChainRules {T N : Type} (B : N) :
    List T → List (ContextFreeRule T (ChainNT T N))
  | [] => []
  | [b] => [⟨.suf B [b], [.nonterminal (.orig B), .terminal b]⟩]
  | b :: c :: rest =>
    ⟨.suf B (b :: c :: rest), [.nonterminal (.suf B (c :: rest)), .terminal b]⟩ ::
      sufChainRules B (c :: rest)

private def preChainRules {T N : Type} :
    List T → N → List T → List (ContextFreeRule T (ChainNT T N))
  | [], _, _ => []
  | [a], B, [] => [⟨.pre [a] B [], [.terminal a, .nonterminal (.orig B)]⟩]
  | [a], B, b :: rest =>
    [⟨.pre [a] B (b :: rest), [.terminal a, .nonterminal (.suf B (b :: rest))]⟩]
  | a :: a' :: x', B, yrev =>
    ⟨.pre (a :: a' :: x') B yrev, [.terminal a, .nonterminal (.pre (a' :: x') B yrev)]⟩ ::
      preChainRules (a' :: x') B yrev

private def chainRuleToTALNF {T N : Type} (r : ContextFreeRule T N) :
    List (ContextFreeRule T (ChainNT T N)) :=
  match splitLinearRhs r.output with
  | .inl [] => [⟨.orig r.input, []⟩]
  | .inl [a] => [⟨.orig r.input, [.terminal a]⟩]
  | .inl (a :: b :: rest) =>
    ⟨.orig r.input, [.terminal a, .nonterminal (.term (b :: rest))]⟩ ::
      termChainRules (b :: rest)
  | .inr (x, B, y) =>
    let yrev := y.reverse
    match x, yrev with
    | [], [] => []
    | [], [b] => [⟨.orig r.input, [.nonterminal (.orig B), .terminal b]⟩]
    | [], b :: c :: rest =>
      ⟨.orig r.input, [.nonterminal (.suf B (c :: rest)), .terminal b]⟩ ::
        sufChainRules B (c :: rest)
    | [a], [] => [⟨.orig r.input, [.terminal a, .nonterminal (.orig B)]⟩]
    | [a], b :: rest =>
      ⟨.orig r.input, [.terminal a, .nonterminal (.suf B (b :: rest))]⟩ ::
        sufChainRules B (b :: rest)
    | a :: a' :: x', [] =>
      ⟨.orig r.input, [.terminal a, .nonterminal (.pre (a' :: x') B [])]⟩ ::
        preChainRules (a' :: x') B []
    | a :: a' :: x', b :: rest =>
      ⟨.orig r.input, [.terminal a, .nonterminal (.pre (a' :: x') B (b :: rest))]⟩ ::
        preChainRules (a' :: x') B (b :: rest) ++ sufChainRules B (b :: rest)

private theorem termChainRules_length {T N : Type} (s : List T) :
    (termChainRules (N := N) s).length = s.length := by
  match s with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [termChainRules, List.length_cons, termChainRules_length (b :: rest)]

private theorem sufChainRules_length {T N : Type} (B : N) (yrev : List T) :
    (sufChainRules B yrev).length = yrev.length := by
  match yrev with
  | [] => rfl
  | [b] => rfl
  | b :: c :: rest =>
    simp only [sufChainRules, List.length_cons, sufChainRules_length B (c :: rest)]

private theorem preChainRules_length {T N : Type} (x : List T) (B : N) (yrev : List T) :
    (preChainRules x B yrev).length = x.length := by
  match x with
  | [] => rfl
  | [a] => cases yrev <;> rfl
  | a :: a' :: x' =>
    simp only [preChainRules, List.length_cons, preChainRules_length (a' :: x') B yrev]

private theorem chainRuleToTALNF_length_le {T N : Type} {r : ContextFreeRule T N}
    (hlin : IsLinearRule r) :
    (chainRuleToTALNF r).length ≤ if r.output = [] then 1 else r.output.length := by
  have hsp := splitLinearRhs_spec (A := r.input) hlin
  unfold chainRuleToTALNF
  cases hs : splitLinearRhs r.output with
  | inl x =>
    rw [hs] at hsp
    match x with
    | [] => simp [hsp]
    | [a] => simp [hsp]
    | a :: b :: rest => simp [hsp, termChainRules_length]
  | inr p =>
    rcases p with ⟨x, B, y⟩
    rw [hs] at hsp
    have hlen : r.output.length = x.length + 1 + y.length := by simp [hsp]; omega
    have hne : r.output ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    simp only [hne, ↓reduceIte, hlen]
    have hrev : y.reverse.length = y.length := List.length_reverse
    cases x with
    | nil =>
      cases hy : y.reverse with
      | nil => simp
      | cons b rest =>
        cases rest with
        | nil => simp
        | cons c rest' =>
          rw [hy] at hrev
          simp only [List.length_cons, sufChainRules_length] at hrev ⊢
          omega
    | cons a x' =>
      cases x' with
      | nil =>
        cases hy : y.reverse with
        | nil => simp; omega
        | cons b rest =>
          rw [hy] at hrev
          simp only [List.length_cons, sufChainRules_length] at hrev ⊢
          omega
      | cons a' x'' =>
        cases hy : y.reverse with
        | nil =>
          simp only [List.length_cons, preChainRules_length]
          omega
        | cons b rest =>
          rw [hy] at hrev
          simp only [List.length_cons, List.length_append, preChainRules_length,
            sufChainRules_length] at hrev ⊢
          omega

private abbrev chainToTALNF {T : Type} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : ContextFreeGrammar T where
  NT := ChainNT T g.NT
  initial := .orig g.initial
  rules := g.rules.biUnion fun r ↦ (chainRuleToTALNF r).toFinset

private abbrev IsTALNFShape {T N : Type*} (init : N) (r : ContextFreeRule T N) : Prop :=
  (∃ a : T, r.output = [.terminal a]) ∨
  (∃ (a : T) (B : N), r.output = [.terminal a, .nonterminal B]) ∨
  (∃ (B : N) (a : T), r.output = [.nonterminal B, .terminal a]) ∨
  (r.input = init ∧ r.output = [])

private theorem termChainRules_isTALNF {T N : Type} (init : ChainNT T N) (s : List T)
    {r' : ContextFreeRule T (ChainNT T N)} (hr' : r' ∈ termChainRules s) :
    IsTALNFShape init r' := by
  match s with
  | [] => cases hr'
  | [a] =>
    simp only [termChainRules, List.mem_singleton] at hr'
    subst hr'; exact Or.inl ⟨a, rfl⟩
  | a :: b :: rest =>
    simp only [termChainRules, List.mem_cons] at hr'
    rcases hr' with rfl | hrest
    · exact Or.inr (Or.inl ⟨a, .term (b :: rest), rfl⟩)
    · exact termChainRules_isTALNF init (b :: rest) hrest

private theorem sufChainRules_isTALNF {T N : Type} (init : ChainNT T N) (B : N) (yrev : List T)
    {r' : ContextFreeRule T (ChainNT T N)} (hr' : r' ∈ sufChainRules B yrev) :
    IsTALNFShape init r' := by
  match yrev with
  | [] => cases hr'
  | [b] =>
    simp only [sufChainRules, List.mem_singleton] at hr'
    subst hr'; exact Or.inr (Or.inr (Or.inl ⟨.orig B, b, rfl⟩))
  | b :: c :: rest =>
    simp only [sufChainRules, List.mem_cons] at hr'
    rcases hr' with rfl | hrest
    · exact Or.inr (Or.inr (Or.inl ⟨.suf B (c :: rest), b, rfl⟩))
    · exact sufChainRules_isTALNF init B (c :: rest) hrest

private theorem preChainRules_isTALNF {T N : Type} (init : ChainNT T N)
    (x : List T) (B : N) (yrev : List T)
    {r' : ContextFreeRule T (ChainNT T N)} (hr' : r' ∈ preChainRules x B yrev) :
    IsTALNFShape init r' := by
  match x with
  | [] => cases hr'
  | [a] =>
    cases yrev with
    | nil =>
      simp only [preChainRules, List.mem_singleton] at hr'
      subst hr'; exact Or.inr (Or.inl ⟨a, .orig B, rfl⟩)
    | cons b rest =>
      simp only [preChainRules, List.mem_singleton] at hr'
      subst hr'; exact Or.inr (Or.inl ⟨a, .suf B (b :: rest), rfl⟩)
  | a :: a' :: x' =>
    simp only [preChainRules, List.mem_cons] at hr'
    rcases hr' with rfl | hrest
    · exact Or.inr (Or.inl ⟨a, .pre (a' :: x') B yrev, rfl⟩)
    · exact preChainRules_isTALNF init (a' :: x') B yrev hrest

private theorem chainToTALNF_isTALNF {T : Type} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (hlin : IsLinearCFG g)
    (heps : ∀ r ∈ g.rules, r.output = [] → r.input = g.initial) :
    IsTALNF (chainToTALNF g) := by
  rw [isTALNF_iff]
  intro r' hr'
  rcases Finset.mem_biUnion.mp hr' with ⟨r, hr, hr_mem⟩
  rw [List.mem_toFinset] at hr_mem
  have hsp := splitLinearRhs_spec (A := r.input) (hlin.rule hr)
  unfold chainRuleToTALNF at hr_mem
  cases hs : splitLinearRhs r.output with
  | inl x =>
    rw [hs] at hsp hr_mem
    match x with
    | [] =>
      simp only [List.mem_singleton] at hr_mem; subst hr_mem
      exact Or.inr (Or.inr (Or.inr ⟨congrArg ChainNT.orig (heps r hr hsp), rfl⟩))
    | [a] =>
      simp only [List.mem_singleton] at hr_mem; subst hr_mem
      exact Or.inl ⟨a, rfl⟩
    | a :: b :: rest =>
      simp only [List.mem_cons] at hr_mem
      rcases hr_mem with rfl | hrest
      · exact Or.inr (Or.inl ⟨a, .term (b :: rest), rfl⟩)
      · exact termChainRules_isTALNF _ _ hrest
  | inr p =>
    rcases p with ⟨x, B, y⟩
    rw [hs] at hr_mem
    dsimp only at hr_mem
    cases x with
    | nil =>
      cases hy : y.reverse with
      | nil => rw [hy] at hr_mem; cases hr_mem
      | cons b rest =>
        cases rest with
        | nil =>
          rw [hy] at hr_mem; simp only [List.mem_singleton] at hr_mem
          subst hr_mem; exact Or.inr (Or.inr (Or.inl ⟨.orig B, b, rfl⟩))
        | cons c rest' =>
          rw [hy] at hr_mem; simp only [List.mem_cons] at hr_mem
          rcases hr_mem with rfl | hrest
          · exact Or.inr (Or.inr (Or.inl ⟨.suf B (c :: rest'), b, rfl⟩))
          · exact sufChainRules_isTALNF _ _ _ hrest
    | cons a x' =>
      cases x' with
      | nil =>
        cases hy : y.reverse with
        | nil =>
          rw [hy] at hr_mem; simp only [List.mem_singleton] at hr_mem
          subst hr_mem; exact Or.inr (Or.inl ⟨a, .orig B, rfl⟩)
        | cons b rest =>
          rw [hy] at hr_mem; simp only [List.mem_cons] at hr_mem
          rcases hr_mem with rfl | hrest
          · exact Or.inr (Or.inl ⟨a, .suf B (b :: rest), rfl⟩)
          · exact sufChainRules_isTALNF _ _ _ hrest
      | cons a' x'' =>
        cases hy : y.reverse with
        | nil =>
          rw [hy] at hr_mem; simp only [List.mem_cons] at hr_mem
          rcases hr_mem with rfl | hrest
          · exact Or.inr (Or.inl ⟨a, .pre (a' :: x'') B [], rfl⟩)
          · exact preChainRules_isTALNF _ _ _ _ hrest
        | cons b rest =>
          rw [hy] at hr_mem; simp only [List.mem_cons, List.mem_append] at hr_mem
          rcases hr_mem with (rfl | hpre) | hsuf
          · exact Or.inr (Or.inl ⟨a, .pre (a' :: x'') B (b :: rest), rfl⟩)
          · exact preChainRules_isTALNF _ _ _ _ hpre
          · exact sufChainRules_isTALNF _ _ _ hsuf

private theorem chainToTALNF_numProductions_le {T : Type} [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (hlin : IsLinearCFG g)
    (heps : ∀ r ∈ g.rules, r.output = [] → r.input = g.initial) :
    numProductions (chainToTALNF g) ≤ totalRhsLength g + 1 := by
  rw [numProductions_eq_card, totalRhsLength_eq_sum]
  unfold chainToTALNF
  dsimp only
  calc (g.rules.biUnion fun r ↦ (chainRuleToTALNF r).toFinset).card
      ≤ ∑ r ∈ g.rules, (chainRuleToTALNF r).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ g.rules, (chainRuleToTALNF r).length :=
        Finset.sum_le_sum fun r _ ↦ List.toFinset_card_le _
    _ ≤ ∑ r ∈ g.rules, (if r.output = [] then 1 else r.output.length) :=
        Finset.sum_le_sum fun r hr ↦ chainRuleToTALNF_length_le (hlin.rule hr)
    _ ≤ (∑ r ∈ g.rules, r.output.length) +
        (∑ r ∈ g.rules, if r = ⟨g.initial, []⟩ then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro r hr
        by_cases h0 : r.output = []
        · have heq : r = ⟨g.initial, []⟩ := by
            rcases r with ⟨inp, out⟩
            dsimp only at h0
            have hi := heps ⟨inp, out⟩ hr h0
            subst h0 hi; rfl
          simp [heq]
        · simp [h0]
    _ ≤ (∑ r ∈ g.rules, r.output.length) + 1 := by
        have h1 : (∑ r ∈ g.rules, if r = ⟨g.initial, []⟩ then 1 else 0) ≤ 1 := by
          have hgen : ∀ s : Finset (ContextFreeRule T g.NT),
              (∑ r ∈ s, if r = ⟨g.initial, []⟩ then 1 else 0) ≤
                if ⟨g.initial, []⟩ ∈ s then 1 else 0 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              by_cases h0 : a = ⟨g.initial, []⟩
              · subst h0; simp [ha] at ih ⊢
              · simpa [h0, Ne.symm h0] using ih
          exact (hgen g.rules).trans (by split_ifs <;> omega)
        omega

private def ChainSem {T : Type} (g : ContextFreeGrammar T) :
    ChainNT T g.NT → List T → Prop
  | .orig A, w => g.Derives [.nonterminal A] (w.map .terminal)
  | .term s, w => w = s
  | .suf B yrev, w => ∃ u, w = u ++ yrev.reverse ∧ g.Derives [.nonterminal B] (u.map .terminal)
  | .pre x B yrev, w =>
    ∃ u, w = x ++ u ++ yrev.reverse ∧ g.Derives [.nonterminal B] (u.map .terminal)

private theorem termChainRules_sem {T : Type} {g : ContextFreeGrammar T} :
    ∀ (s : List T) {r' : ContextFreeRule T (ChainNT T g.NT)},
      r' ∈ termChainRules s →
      (∃ a, r'.input = .term [a] ∧ r'.output = [.terminal a]) ∨
      (∃ a b rest, r'.input = .term (a :: b :: rest) ∧
        r'.output = [.terminal a, .nonterminal (.term (b :: rest))])
  | [], _, h => by cases h
  | [a], _, h => by
    simp only [termChainRules, List.mem_singleton] at h; subst h
    exact Or.inl ⟨a, rfl, rfl⟩
  | a :: b :: rest, _, h => by
    simp only [termChainRules, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact Or.inr ⟨a, b, rest, rfl, rfl⟩
    · exact termChainRules_sem (b :: rest) hrest

private theorem sufChainRules_sem {T : Type} {g : ContextFreeGrammar T} (B : g.NT) :
    ∀ (yrev : List T) {r' : ContextFreeRule T (ChainNT T g.NT)},
      r' ∈ sufChainRules B yrev →
      (∃ b, r'.input = .suf B [b] ∧ r'.output = [.nonterminal (.orig B), .terminal b]) ∨
      (∃ b c rest, r'.input = .suf B (b :: c :: rest) ∧
        r'.output = [.nonterminal (.suf B (c :: rest)), .terminal b])
  | [], _, h => by cases h
  | [b], _, h => by
    simp only [sufChainRules, List.mem_singleton] at h; subst h
    exact Or.inl ⟨b, rfl, rfl⟩
  | b :: c :: rest, _, h => by
    simp only [sufChainRules, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact Or.inr ⟨b, c, rest, rfl, rfl⟩
    · exact sufChainRules_sem B (c :: rest) hrest

private theorem preChainRules_sem {T : Type} {g : ContextFreeGrammar T} :
    ∀ (x : List T) (B : g.NT) (yrev : List T) {r' : ContextFreeRule T (ChainNT T g.NT)},
      r' ∈ preChainRules x B yrev →
      (∃ a, r'.input = .pre [a] B [] ∧ r'.output = [.terminal a, .nonterminal (.orig B)]) ∨
      (∃ a b rest, r'.input = .pre [a] B (b :: rest) ∧
        r'.output = [.terminal a, .nonterminal (.suf B (b :: rest))]) ∨
      (∃ a a' x', r'.input = .pre (a :: a' :: x') B yrev ∧
        r'.output = [.terminal a, .nonterminal (.pre (a' :: x') B yrev)])
  | [], _, _, _, h => by cases h
  | [a], B, [], _, h => by
    simp only [preChainRules, List.mem_singleton] at h; subst h
    exact Or.inl ⟨a, rfl, rfl⟩
  | [a], B, b :: rest, _, h => by
    simp only [preChainRules, List.mem_singleton] at h; subst h
    exact Or.inr (Or.inl ⟨a, b, rest, rfl, rfl⟩)
  | a :: a' :: x', B, yrev, _, h => by
    simp only [preChainRules, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact Or.inr (Or.inr ⟨a, a', x', rfl, rfl⟩)
    · exact preChainRules_sem (a' :: x') B yrev hrest

private theorem chainToTALNF_rule_sound {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] (hlin : IsLinearCFG g)
    {r' : ContextFreeRule T (ChainNT T g.NT)} (hr' : r' ∈ (chainToTALNF g).rules)
    (w : List T)
    (hstep : (∀ a, r'.output = [.terminal a] → w = [a]) ∧
      (r'.output = [] → w = []) ∧
      (∀ a Y, r'.output = [.terminal a, .nonterminal Y] →
        ∃ w', w = a :: w' ∧ ChainSem g Y w') ∧
      (∀ Y a, r'.output = [.nonterminal Y, .terminal a] →
        ∃ w', w = w' ++ [a] ∧ ChainSem g Y w')) :
    ChainSem g r'.input w := by
  rcases hstep with ⟨ht, he, hl, hr⟩
  have hterm_ok : ∀ s, r' ∈ termChainRules s → ChainSem g r'.input w := by
    intro s hs
    rcases termChainRules_sem (g := g) s hs with ⟨a, hi, ho⟩ | ⟨a, b, rest, hi, ho⟩
    · rw [hi]; exact ht a ho
    · rw [hi]
      obtain ⟨w', hw, hsem⟩ := hl a (.term (b :: rest)) ho
      dsimp only [ChainSem] at hsem ⊢
      rw [hw, hsem]
  have hsuf_ok : ∀ B yrev, r' ∈ sufChainRules B yrev → ChainSem g r'.input w := by
    intro B yrev hs
    rcases sufChainRules_sem (g := g) B yrev hs with ⟨b, hi, ho⟩ | ⟨b, c, rest, hi, ho⟩
    · rw [hi]
      obtain ⟨w', hw, hsem⟩ := hr (.orig B) b ho
      exact ⟨w', by simpa using hw, hsem⟩
    · rw [hi]
      obtain ⟨w', hw, u, hu, hB⟩ := hr (.suf B (c :: rest)) b ho
      refine ⟨u, ?_, hB⟩
      rw [hw, hu, List.append_assoc]; simp [List.reverse_cons]
  have hpre_ok : ∀ x B yrev, r' ∈ preChainRules x B yrev → ChainSem g r'.input w := by
    intro x B yrev hs
    rcases preChainRules_sem (g := g) x B yrev hs with
      ⟨a, hi, ho⟩ | ⟨a, b, rest, hi, ho⟩ | ⟨a, a', x', hi, ho⟩
    · rw [hi]
      obtain ⟨w', hw, hsem⟩ := hl a (.orig B) ho
      exact ⟨w', by simpa using hw, hsem⟩
    · rw [hi]
      obtain ⟨w', hw, u, hu, hB⟩ := hl a (.suf B (b :: rest)) ho
      exact ⟨u, by simp [hw, hu], hB⟩
    · rw [hi]
      obtain ⟨w', hw, u, hu, hB⟩ := hl a (.pre (a' :: x') B yrev) ho
      exact ⟨u, by simp [hw, hu], hB⟩
  rcases Finset.mem_biUnion.mp hr' with ⟨r, hr_in, hrmem⟩
  rw [List.mem_toFinset] at hrmem
  have hsp := splitLinearRhs_spec (A := r.input) (hlin.rule hr_in)
  unfold chainRuleToTALNF at hrmem
  cases hs : splitLinearRhs r.output with
  | inl x =>
    rw [hs] at hsp hrmem
    have hprod : g.Produces [.nonterminal r.input] (x.map .terminal) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr_in, rfl, hsp.symm⟩
    match x with
    | [] =>
      simp only [List.mem_singleton] at hrmem; subst hrmem
      have hw := he rfl; subst hw
      exact ContextFreeGrammar.Produces.single hprod
    | [a] =>
      simp only [List.mem_singleton] at hrmem; subst hrmem
      have hw := ht a rfl; subst hw
      exact ContextFreeGrammar.Produces.single hprod
    | a :: b :: rest =>
      simp only [List.mem_cons] at hrmem
      rcases hrmem with rfl | hrest
      · obtain ⟨w', hw, hsem⟩ := hl a (.term (b :: rest)) rfl
        dsimp only [ChainSem] at hsem ⊢
        rw [hw, hsem]
        exact ContextFreeGrammar.Produces.single hprod
      · exact hterm_ok _ hrest
  | inr p =>
    rcases p with ⟨x, B, y⟩
    rw [hs] at hsp hrmem
    dsimp only at hrmem
    have hprod : g.Produces [.nonterminal r.input]
        (x.map .terminal ++ [.nonterminal B] ++ y.map .terminal) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr_in, rfl, hsp.symm⟩
    have hder_xBy : ∀ u, g.Derives [.nonterminal B] (u.map .terminal) →
        g.Derives [.nonterminal r.input] ((x ++ u ++ y).map .terminal) := by
      intro u hB
      rw [List.map_append, List.map_append]
      exact hprod.trans_derives (ContextFreeGrammar.Derives.append
        (ContextFreeGrammar.Derives.append (.refl _) hB) (.refl _))
    cases x with
    | nil =>
      cases hy : y.reverse with
      | nil => rw [hy] at hrmem; cases hrmem
      | cons b rest =>
        cases rest with
        | nil =>
          rw [hy] at hrmem; simp only [List.mem_singleton] at hrmem; subst hrmem
          obtain ⟨w', hw, hsem⟩ := hr (.orig B) b rfl
          have hy_eq : y = [b] := by have := congrArg List.reverse hy; simpa using this
          subst hy_eq; rw [hw]; exact hder_xBy w' hsem
        | cons c rest' =>
          rw [hy] at hrmem; simp only [List.mem_cons] at hrmem
          rcases hrmem with rfl | hrest
          · obtain ⟨w', hw, u, hu, hB⟩ := hr (.suf B (c :: rest')) b rfl
            have hy_eq : y = (c :: rest').reverse ++ [b] := by
              have := congrArg List.reverse hy; simpa using this
            have hw_eq : w = [] ++ u ++ y := by
              rw [hw, hu, hy_eq, List.nil_append, List.append_assoc]
            rw [hw_eq]; exact hder_xBy u hB
          · exact hsuf_ok _ _ hrest
    | cons a x' =>
      cases x' with
      | nil =>
        cases hy : y.reverse with
        | nil =>
          rw [hy] at hrmem; simp only [List.mem_singleton] at hrmem; subst hrmem
          obtain ⟨w', hw, hsem⟩ := hl a (.orig B) rfl
          have hy_eq : y = [] := List.reverse_eq_nil_iff.mp hy
          subst hy_eq; rw [hw]
          dsimp only [ChainSem]; simpa using hder_xBy w' hsem
        | cons b rest =>
          rw [hy] at hrmem; simp only [List.mem_cons] at hrmem
          rcases hrmem with rfl | hrest
          · obtain ⟨w', hw, u, hu, hB⟩ := hl a (.suf B (b :: rest)) rfl
            have hy_eq : y = (b :: rest).reverse := by
              have := congrArg List.reverse hy; simpa using this
            have hw_eq : w = [a] ++ u ++ y := by rw [hw, hu, hy_eq]; simp
            rw [hw_eq]; exact hder_xBy u hB
          · exact hsuf_ok _ _ hrest
      | cons a' x'' =>
        cases hy : y.reverse with
        | nil =>
          rw [hy] at hrmem; simp only [List.mem_cons] at hrmem
          rcases hrmem with rfl | hrest
          · obtain ⟨w', hw, u, hu, hB⟩ := hl a (.pre (a' :: x'') B []) rfl
            have hy_eq : y = [] := List.reverse_eq_nil_iff.mp hy
            have hw_eq : w = (a :: a' :: x'') ++ u ++ y := by rw [hw, hu, hy_eq]; simp
            rw [hw_eq]; exact hder_xBy u hB
          · exact hpre_ok _ _ _ hrest
        | cons b rest =>
          rw [hy] at hrmem; simp only [List.mem_cons, List.mem_append] at hrmem
          rcases hrmem with (rfl | hpre) | hsuf
          · obtain ⟨w', hw, u, hu, hB⟩ := hl a (.pre (a' :: x'') B (b :: rest)) rfl
            have hy_eq : y = (b :: rest).reverse := by
              have := congrArg List.reverse hy; simpa using this
            have hw_eq : w = (a :: a' :: x'') ++ u ++ y := by rw [hw, hu, hy_eq]; simp
            rw [hw_eq]; exact hder_xBy u hB
          · exact hpre_ok _ _ _ hpre
          · exact hsuf_ok _ _ hsuf

private theorem chainToTALNF_sound {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] (hlin : IsLinearCFG g) :
    ∀ (k : ℕ) (X : ChainNT T g.NT) (w : List T),
      DerivesIn (chainToTALNF g) k [.nonterminal X] (w.map .terminal) →
      ChainSem g X w
  | 0, X, w, h => absurd h (not_derivesIn_zero_nt_terminal' (g := chainToTALNF g) X w)
  | k + 1, X, w, h => by
    obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim' h
    obtain ⟨r', hr', hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
    subst hin hout
    refine chainToTALNF_rule_sound hlin hr' w ⟨?_, ?_, ?_, ?_⟩
    · intro a ho
      rw [ho] at hrest
      have hmap :=
        (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hrest.to_derives
      exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
    · intro ho
      rw [ho] at hrest
      have hmap :=
        (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
      exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
    · intro a Y ho
      rw [ho] at hrest
      have hrest' : DerivesIn (chainToTALNF g) k
          ([.terminal a] ++ [.nonterminal Y]) (w.map .terminal) := hrest
      obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
      obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      have hw₁ : w₁ = [a] := by
        have hm1 := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx.to_derives
        exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hm1
      have hk₁ : k₁ = 0 := derivesIn_singleton_terminal_eq_zero hx
      have hk₂_eq : k₂ = k := by omega
      exact ⟨w₂, by rw [htr, hw₁]; rfl, chainToTALNF_sound hlin k Y w₂ (hk₂_eq ▸ hy)⟩
    · intro Y a ho
      rw [ho] at hrest
      have hrest' : DerivesIn (chainToTALNF g) k
          ([.nonterminal Y] ++ [.terminal a]) (w.map .terminal) := hrest
      obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
      obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      have hw₂ : w₂ = [a] := by
        have hm2 := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hy.to_derives
        exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hm2
      have hk₂ : k₂ = 0 := derivesIn_singleton_terminal_eq_zero hy
      have hk₁_eq : k₁ = k := by omega
      exact ⟨w₁, by rw [htr, hw₂], chainToTALNF_sound hlin k Y w₁ (hk₁_eq ▸ hx)⟩

private theorem termChainRules_derives {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] :
    ∀ (s : List T), s ≠ [] →
      (∀ r ∈ termChainRules (N := g.NT) s, r ∈ (chainToTALNF g).rules) →
      (chainToTALNF g).Derives [.nonterminal (.term s)] (s.map .terminal)
  | [], h, _ => absurd rfl h
  | [a], _, hsub => by
    have hr := hsub ⟨.term [a], [.terminal a]⟩ (by simp [termChainRules])
    exact ContextFreeGrammar.Produces.single
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
  | a :: b :: rest, _, hsub => by
    have hr := hsub ⟨.term (a :: b :: rest), [.terminal a, .nonterminal (.term (b :: rest))]⟩
      (by simp [termChainRules])
    have hp : (chainToTALNF g).Produces [.nonterminal (.term (a :: b :: rest))]
        ([.terminal a] ++ [.nonterminal (.term (b :: rest))]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
    have htail := termChainRules_derives (b :: rest) (List.cons_ne_nil _ _)
      fun r hrm ↦ hsub r (List.mem_cons_of_mem _ hrm)
    exact hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) htail)

private theorem sufChainRules_derives {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] (B : g.NT) :
    ∀ (yrev : List T), yrev ≠ [] →
      (∀ r ∈ sufChainRules B yrev, r ∈ (chainToTALNF g).rules) →
      (chainToTALNF g).Derives [.nonterminal (.suf B yrev)]
        ([.nonterminal (.orig B)] ++ yrev.reverse.map .terminal)
  | [], h, _ => absurd rfl h
  | [b], _, hsub => by
    have hr := hsub ⟨.suf B [b], [.nonterminal (.orig B), .terminal b]⟩
      (by simp [sufChainRules])
    exact ContextFreeGrammar.Produces.single
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
  | b :: c :: rest, _, hsub => by
    have hr := hsub ⟨.suf B (b :: c :: rest), [.nonterminal (.suf B (c :: rest)), .terminal b]⟩
      (by simp [sufChainRules])
    have hp : (chainToTALNF g).Produces [.nonterminal (.suf B (b :: c :: rest))]
        ([.nonterminal (.suf B (c :: rest))] ++ [.terminal b]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
    have htail := sufChainRules_derives B (c :: rest) (List.cons_ne_nil _ _)
      fun r hrm ↦ hsub r (List.mem_cons_of_mem _ hrm)
    simpa [List.reverse_cons, List.append_assoc] using
      hp.trans_derives (ContextFreeGrammar.Derives.append htail (.refl _))

private theorem preChainRules_derives {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] :
    ∀ (x : List T) (B : g.NT) (yrev : List T), x ≠ [] →
      (∀ r ∈ preChainRules x B yrev, r ∈ (chainToTALNF g).rules) →
      (yrev ≠ [] → ∀ r ∈ sufChainRules B yrev, r ∈ (chainToTALNF g).rules) →
      (chainToTALNF g).Derives [.nonterminal (.pre x B yrev)]
        (x.map .terminal ++ [.nonterminal (.orig B)] ++ yrev.reverse.map .terminal)
  | [], _, _, h, _, _ => absurd rfl h
  | [a], B, [], _, hpre, _ => by
    have hr := hpre ⟨.pre [a] B [], [.terminal a, .nonterminal (.orig B)]⟩
      (by simp [preChainRules])
    have h1 : (chainToTALNF g).Derives [.nonterminal (.pre [a] B [])]
        [.terminal a, .nonterminal (.orig B)] :=
      ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    simpa using h1
  | [a], B, b :: rest, _, hpre, hsuf => by
    have hr := hpre ⟨.pre [a] B (b :: rest), [.terminal a, .nonterminal (.suf B (b :: rest))]⟩
      (by simp [preChainRules])
    have hp : (chainToTALNF g).Produces [.nonterminal (.pre [a] B (b :: rest))]
        ([.terminal a] ++ [.nonterminal (.suf B (b :: rest))]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
    have hs := sufChainRules_derives B (b :: rest) (List.cons_ne_nil _ _)
      (hsuf (List.cons_ne_nil _ _))
    simpa [List.append_assoc] using
      hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) hs)
  | a :: a' :: x', B, yrev, _, hpre, hsuf => by
    have hr := hpre ⟨.pre (a :: a' :: x') B yrev,
        [.terminal a, .nonterminal (.pre (a' :: x') B yrev)]⟩
      (by simp [preChainRules])
    have hp : (chainToTALNF g).Produces [.nonterminal (.pre (a :: a' :: x') B yrev)]
        ([.terminal a] ++ [.nonterminal (.pre (a' :: x') B yrev)]) :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
    have ht := preChainRules_derives (a' :: x') B yrev (List.cons_ne_nil _ _)
      (fun r hrm ↦ hpre r (List.mem_cons_of_mem _ hrm)) hsuf
    simpa [List.append_assoc] using
      hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) ht)

private def liftChainSym {T N : Type} : Symbol T N → Symbol T (ChainNT T N)
  | .terminal a => .terminal a
  | .nonterminal B => .nonterminal (.orig B)

private theorem chainToTALNF_rule_complete {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] (hlin : IsLinearCFG g)
    (hunit : ∀ r ∈ g.rules, ∀ B : g.NT, r.output ≠ [.nonterminal B])
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    (chainToTALNF g).Derives [.nonterminal (.orig r.input)] (r.output.map liftChainSym) := by
  have hmem : ∀ r' ∈ chainRuleToTALNF r, r' ∈ (chainToTALNF g).rules := fun r' h ↦
    Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr h⟩
  have hsp := splitLinearRhs_spec (A := r.input) (hlin.rule hr)
  cases hs : splitLinearRhs r.output with
  | inl x =>
    rw [hs] at hsp
    have hmap : r.output.map liftChainSym = x.map .terminal := by
      rw [hsp, List.map_map]; rfl
    rw [hmap]
    match x with
    | [] =>
      have hr' : ⟨.orig r.input, []⟩ ∈ (chainToTALNF g).rules :=
        hmem _ (by simp [chainRuleToTALNF, hs])
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
    | [a] =>
      have hr' : ⟨.orig r.input, [.terminal a]⟩ ∈ (chainToTALNF g).rules :=
        hmem _ (by simp [chainRuleToTALNF, hs])
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
    | a :: b :: rest =>
      have hr' : ⟨.orig r.input, [.terminal a, .nonterminal (.term (b :: rest))]⟩ ∈
          (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs])
      have hp : (chainToTALNF g).Produces [.nonterminal (.orig r.input)]
          ([.terminal a] ++ [.nonterminal (.term (b :: rest))]) :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩
      have ht := termChainRules_derives (g := g) (b :: rest) (List.cons_ne_nil _ _)
        (fun r'' h'' ↦ hmem _ (by simp [chainRuleToTALNF, hs, h'']))
      exact hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) ht)
  | inr p =>
    rcases p with ⟨x, B, y⟩
    rw [hs] at hsp
    have hmap : r.output.map liftChainSym =
        x.map .terminal ++ [.nonterminal (.orig B)] ++ y.map .terminal := by
      rw [hsp, List.map_append, List.map_append, List.map_map, List.map_map]; rfl
    rw [hmap]
    cases x with
    | nil =>
      cases hy : y.reverse with
      | nil =>
        exfalso
        have hy_nil : y = [] := List.reverse_eq_nil_iff.mp hy
        subst hy_nil
        exact hunit r hr B (by simpa using hsp)
      | cons b rest =>
        cases rest with
        | nil =>
          have hy_eq : y = [b] := by have := congrArg List.reverse hy; simpa using this
          subst hy_eq
          have hr' : ⟨.orig r.input, [.nonterminal (.orig B), .terminal b]⟩ ∈
              (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs, hy])
          exact ContextFreeGrammar.Produces.single
            (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
        | cons c rest' =>
          have hy_eq : y = (c :: rest').reverse ++ [b] := by
            have := congrArg List.reverse hy; simpa using this
          rw [hy_eq]
          have hr' : ⟨.orig r.input, [.nonterminal (.suf B (c :: rest')), .terminal b]⟩ ∈
              (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs, hy])
          have hp : (chainToTALNF g).Produces [.nonterminal (.orig r.input)]
              ([.nonterminal (.suf B (c :: rest'))] ++ [.terminal b]) :=
            ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩
          have hsuf := sufChainRules_derives (g := g) B (c :: rest') (List.cons_ne_nil _ _)
            (fun r'' h'' ↦ hmem _ (by simp [chainRuleToTALNF, hs, hy, h'']))
          simpa [List.append_assoc] using
            hp.trans_derives (ContextFreeGrammar.Derives.append hsuf (.refl _))
    | cons a x' =>
      cases x' with
      | nil =>
        cases hy : y.reverse with
        | nil =>
          have hy_eq : y = [] := List.reverse_eq_nil_iff.mp hy
          subst hy_eq
          have hr' : ⟨.orig r.input, [.terminal a, .nonterminal (.orig B)]⟩ ∈
              (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs, hy])
          have h1 : (chainToTALNF g).Derives [.nonterminal (.orig r.input)]
              [.terminal a, .nonterminal (.orig B)] :=
            ContextFreeGrammar.Produces.single
              (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
          simpa using h1
        | cons b rest =>
          have hy_eq : y = (b :: rest).reverse := by
            have := congrArg List.reverse hy; simpa using this
          rw [hy_eq]
          have hr' : ⟨.orig r.input, [.terminal a, .nonterminal (.suf B (b :: rest))]⟩ ∈
              (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs, hy])
          have hp : (chainToTALNF g).Produces [.nonterminal (.orig r.input)]
              ([.terminal a] ++ [.nonterminal (.suf B (b :: rest))]) :=
            ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩
          have hsuf := sufChainRules_derives (g := g) B (b :: rest) (List.cons_ne_nil _ _)
            (fun r'' h'' ↦ hmem _ (by simp [chainRuleToTALNF, hs, hy, h'']))
          simpa [List.append_assoc] using
            hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) hsuf)
      | cons a' x'' =>
        cases hy : y.reverse with
        | nil =>
          have hy_eq : y = [] := List.reverse_eq_nil_iff.mp hy
          subst hy_eq
          have hr' : ⟨.orig r.input, [.terminal a, .nonterminal (.pre (a' :: x'') B [])]⟩ ∈
              (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs, hy])
          have hp : (chainToTALNF g).Produces [.nonterminal (.orig r.input)]
              ([.terminal a] ++ [.nonterminal (.pre (a' :: x'') B [])]) :=
            ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩
          have hpre := preChainRules_derives (g := g) (a' :: x'') B [] (List.cons_ne_nil _ _)
            (fun r'' h'' ↦ hmem _ (by simp [chainRuleToTALNF, hs, hy, h'']))
            (fun hne ↦ absurd rfl hne)
          simpa [List.append_assoc] using
            hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) hpre)
        | cons b rest =>
          have hy_eq : y = (b :: rest).reverse := by
            have := congrArg List.reverse hy; simpa using this
          rw [hy_eq]
          have hr' : ⟨.orig r.input, [.terminal a, .nonterminal (.pre (a' :: x'') B (b :: rest))]⟩ ∈
              (chainToTALNF g).rules := hmem _ (by simp [chainRuleToTALNF, hs, hy])
          have hp : (chainToTALNF g).Produces [.nonterminal (.orig r.input)]
              ([.terminal a] ++ [.nonterminal (.pre (a' :: x'') B (b :: rest))]) :=
            ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩
          have hpre := preChainRules_derives (g := g) (a' :: x'') B (b :: rest)
            (List.cons_ne_nil _ _)
            (fun r'' h'' ↦ hmem _ (by simp [chainRuleToTALNF, hs, hy, h'']))
            (fun _ r'' h'' ↦ hmem _ (by simp [chainRuleToTALNF, hs, hy, h'']))
          simpa [List.append_assoc] using
            hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _) hpre)

private theorem chainToTALNF_complete {T : Type} [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] (hlin : IsLinearCFG g)
    (hunit : ∀ r ∈ g.rules, ∀ B : g.NT, r.output ≠ [.nonterminal B])
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    (chainToTALNF g).Derives (u.map liftChainSym) (v.map liftChainSym) := by
  induction h with
  | refl => exact .refl _
  | @tail b c _ hp ih =>
    apply ih.trans
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hsim := chainToTALNF_rule_complete hlin hunit hr
    have h1 : (p ++ [Symbol.nonterminal r.input] ++ q).map liftChainSym =
        p.map liftChainSym ++ [Symbol.nonterminal (.orig r.input)] ++ q.map liftChainSym := by
      simp [liftChainSym]
    have h2 : (p ++ r.output ++ q).map liftChainSym =
        p.map liftChainSym ++ r.output.map liftChainSym ++ q.map liftChainSym := by
      simp
    rw [h1, h2]
    exact ContextFreeGrammar.Derives.append
      (ContextFreeGrammar.Derives.append (.refl _) hsim) (.refl _)

private theorem chainToTALNF_language {T : Type} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (hlin : IsLinearCFG g)
    (hunit : ∀ r ∈ g.rules, ∀ B : g.NT, r.output ≠ [.nonterminal B]) :
    (chainToTALNF g).language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := DerivesIn.of_derives h
    exact chainToTALNF_sound hlin k (.orig g.initial) w hk
  · intro h
    have hc := chainToTALNF_complete hlin hunit h
    have hmap : (w.map (Symbol.terminal (N := g.NT))).map liftChainSym = w.map .terminal := by
      rw [List.map_map]; rfl
    simpa [chainToTALNF, liftChainSym, hmap] using hc

/-! ### Part 2: Active-Nonterminal Restriction and Alphabet Lifting -/

private noncomputable def activeNTs {T : Type*} (g : ContextFreeGrammar T) : Finset g.NT := by
  classical
  exact insert g.initial (g.rules.biUnion fun r ↦
    insert r.input (r.output.filterMap fun s ↦
      match s with | .nonterminal X => some X | .terminal _ => none).toFinset)

private theorem mem_activeNTs_input {T : Type*} (g : ContextFreeGrammar T)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) : r.input ∈ activeNTs g := by
  classical
  unfold activeNTs
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)

private theorem mem_activeNTs_output {T : Type*} (g : ContextFreeGrammar T)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {X : g.NT}
    (hX : Symbol.nonterminal X ∈ r.output) : X ∈ activeNTs g := by
  classical
  unfold activeNTs
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem
    (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.nonterminal X, hX, rfl⟩))⟩)

private noncomputable def restrictLiftRule {T : Type*} (g : ContextFreeGrammar T)
    (r : { r // r ∈ g.rules }) : ContextFreeRule T (activeNTs g) where
  input := ⟨r.1.input, mem_activeNTs_input g r.2⟩
  output := r.1.output.attach.map fun ⟨s, hs⟩ ↦
    match s with
    | .terminal a => .terminal a
    | .nonterminal X => .nonterminal ⟨X, mem_activeNTs_output g r.2 hs⟩

private noncomputable abbrev restrictNT {T : Type*} (g : ContextFreeGrammar T) :
    ContextFreeGrammar T where
  NT := activeNTs g
  initial := ⟨g.initial, by classical unfold activeNTs; exact Finset.mem_insert_self _ _⟩
  rules := by classical exact g.rules.attach.image (restrictLiftRule g)

private def projActiveSym {T : Type*} {g : ContextFreeGrammar T} :
    Symbol T (activeNTs g) → Symbol T g.NT
  | .terminal a => .terminal a
  | .nonterminal X => .nonterminal X.1

private theorem map_projActiveSym_restrictLiftRule {T : Type*} (g : ContextFreeGrammar T)
    (r : { r // r ∈ g.rules }) :
    (restrictLiftRule g r).output.map projActiveSym = r.1.output := by
  unfold restrictLiftRule
  dsimp only
  rw [List.map_map]
  trans r.1.output.attach.map Subtype.val
  · apply List.map_congr_left
    rintro ⟨s, hs⟩ -; cases s <;> rfl
  · simp

private theorem restrictNT_props {T : Type*} (g : ContextFreeGrammar T) :
    (restrictNT g).language = g.language ∧
    (IsTALNF g → IsTALNF (restrictNT g)) ∧
    numProductions (restrictNT g) ≤ numProductions g := by
  classical
  have hrule_proj : ∀ r' ∈ (restrictNT g).rules,
      ⟨r'.input.1, r'.output.map projActiveSym⟩ ∈ g.rules := by
    intro r' hr'
    rcases Finset.mem_image.mp hr' with ⟨⟨r, hr⟩, -, rfl⟩
    have hout := map_projActiveSym_restrictLiftRule g ⟨r, hr⟩
    rw [hout]
    exact hr
  have hrule_lift : ∀ r ∈ g.rules, ∃ r' ∈ (restrictNT g).rules,
      r'.input.1 = r.input ∧ r'.output.map projActiveSym = r.output := by
    intro r hr
    refine ⟨restrictLiftRule g ⟨r, hr⟩, ?_, rfl, map_projActiveSym_restrictLiftRule g ⟨r, hr⟩⟩
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩
  have hlang : (restrictNT g).language = g.language := by
    ext w
    simp only [ContextFreeGrammar.mem_language_iff]
    constructor
    · intro h
      have hmap : ∀ {u v : List (Symbol T (activeNTs g))},
          (restrictNT g).Derives u v →
          g.Derives (u.map projActiveSym) (v.map projActiveSym) := by
        intro u v hd
        induction hd with
        | refl => exact .refl _
        | @tail b c _ hp ih =>
          apply ih.trans
          obtain ⟨r', hr', hrw⟩ := hp
          obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
          have hrg := hrule_proj r' hr'
          have hstep : g.Produces
              (p.map projActiveSym ++ [.nonterminal r'.input.1] ++ q.map projActiveSym)
              (p.map projActiveSym ++ r'.output.map projActiveSym ++ q.map projActiveSym) :=
            ⟨⟨r'.input.1, r'.output.map projActiveSym⟩, hrg,
              ContextFreeRule.rewrites_of_exists_parts _ _ _⟩
          have hder : g.Derives
              (p.map projActiveSym ++ [.nonterminal r'.input.1] ++ q.map projActiveSym)
              (p.map projActiveSym ++ r'.output.map projActiveSym ++ q.map projActiveSym) :=
            ContextFreeGrammar.Produces.single hstep
          simpa [projActiveSym] using hder
      have h' := hmap h
      have hw : (w.map (Symbol.terminal (N := activeNTs g))).map projActiveSym =
          w.map .terminal := by rw [List.map_map]; rfl
      have hinit : ([Symbol.nonterminal (restrictNT g).initial]).map projActiveSym =
          [Symbol.nonterminal g.initial] := rfl
      rw [hw, hinit] at h'
      exact h'
    · intro h
      have hlift : ∀ {u v : List (Symbol T g.NT)}, g.Derives u v →
          ∀ u' : List (Symbol T (activeNTs g)), u'.map projActiveSym = u →
          ∃ v' : List (Symbol T (activeNTs g)),
            v'.map projActiveSym = v ∧ (restrictNT g).Derives u' v' := by
        intro u v hd
        induction hd with
        | refl => intro u' hu'; exact ⟨u', hu', .refl _⟩
        | @tail b c _ hp ih =>
          intro u' hu'
          obtain ⟨b', hb', hder⟩ := ih u' hu'
          obtain ⟨r, hr, hrw⟩ := hp
          obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
          obtain ⟨r', hr', hrin, hrout⟩ := hrule_lift r hr
          have hbp : b'.map projActiveSym = p ++ ([.nonterminal r.input] ++ q) := by
            rw [hb', hpq, List.append_assoc]
          obtain ⟨p', rest', hbp', hp'eq, hrest'eq⟩ := List.map_eq_append_iff.mp hbp
          obtain ⟨mid', q', hrq', hmid'eq, hq'eq⟩ := List.map_eq_append_iff.mp hrest'eq
          cases mid' with
          | nil => simp at hmid'eq
          | cons s0 rest0 =>
            cases rest0 with
            | cons _ _ => simp at hmid'eq
            | nil =>
              cases s0 with
              | terminal _ => simp [projActiveSym] at hmid'eq
              | nonterminal X =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq,
                  Symbol.nonterminal.injEq, projActiveSym, and_true] at hmid'eq
                have hXeq : X = r'.input := Subtype.ext (hmid'eq.trans hrin.symm)
                subst hXeq
                have hb'_eq : b' = p' ++ [.nonterminal r'.input] ++ q' := by
                  rw [hbp', hrq', List.append_assoc]
                refine ⟨p' ++ r'.output ++ q', ?_, hder.trans ?_⟩
                · simp [hp'eq, hrout, hq'eq]
                · rw [hb'_eq]
                  exact ContextFreeGrammar.Produces.single
                    ⟨r', hr', ContextFreeRule.rewrites_of_exists_parts r' p' q'⟩
      obtain ⟨v', hv', hder⟩ := hlift h [.nonterminal (restrictNT g).initial] rfl
      have hv'_eq : v' = w.map .terminal := by
        clear hder h
        induction v' generalizing w with
        | nil =>
          cases w with
          | nil => rfl
          | cons _ _ => simp at hv'
        | cons s rest ih =>
          cases w with
          | nil => simp at hv'
          | cons a w' =>
            cases s with
            | terminal b =>
              simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq,
                projActiveSym] at hv'
              rw [hv'.1, ih w' hv'.2]; rfl
            | nonterminal _ => simp [projActiveSym] at hv'
      rwa [hv'_eq] at hder
  refine ⟨hlang, ?_, ?_⟩
  · intro htal
    rw [isTALNF_iff]
    intro r' hr'
    have hrg := hrule_proj r' hr'
    rcases htal.rule hrg with ⟨a, ho⟩ | ⟨a, B, ho⟩ | ⟨B, a, ho⟩ | ⟨hi, ho⟩
    · cases hout : r'.output with
      | nil => rw [hout] at ho; simp at ho
      | cons s rest =>
        cases rest with
        | cons _ _ => rw [hout] at ho; simp at ho
        | nil =>
          cases s with
          | nonterminal _ => rw [hout] at ho; simp [projActiveSym] at ho
          | terminal b => exact Or.inl ⟨b, rfl⟩
    · cases hout : r'.output with
      | nil => rw [hout] at ho; simp at ho
      | cons s1 rest1 =>
        cases rest1 with
        | nil => rw [hout] at ho; simp at ho
        | cons s2 rest2 =>
          cases rest2 with
          | cons _ _ => rw [hout] at ho; simp at ho
          | nil =>
            cases s1 with
            | nonterminal _ => rw [hout] at ho; simp [projActiveSym] at ho
            | terminal a' =>
              cases s2 with
              | terminal _ => rw [hout] at ho; simp [projActiveSym] at ho
              | nonterminal B' => exact Or.inr (Or.inl ⟨a', B', rfl⟩)
    · cases hout : r'.output with
      | nil => rw [hout] at ho; simp at ho
      | cons s1 rest1 =>
        cases rest1 with
        | nil => rw [hout] at ho; simp at ho
        | cons s2 rest2 =>
          cases rest2 with
          | cons _ _ => rw [hout] at ho; simp at ho
          | nil =>
            cases s1 with
            | terminal _ => rw [hout] at ho; simp [projActiveSym] at ho
            | nonterminal B' =>
              cases s2 with
              | nonterminal _ => rw [hout] at ho; simp [projActiveSym] at ho
              | terminal a' => exact Or.inr (Or.inr (Or.inl ⟨B', a', rfl⟩))
    · have hnil : r'.output = [] := List.map_eq_nil_iff.mp ho
      have hinit : r'.input = (restrictNT g).initial := Subtype.ext hi
      exact Or.inr (Or.inr (Or.inr ⟨hinit, hnil⟩))
  · rw [numProductions_eq_card, numProductions_eq_card]
    exact Nat.le_trans Finset.card_image_le (by simp)

private def mapTermSym {T₀ T N : Type*} (f : T₀ → T) : Symbol T₀ N → Symbol T N
  | .terminal a => .terminal (f a)
  | .nonterminal B => .nonterminal B

private def mapTermRule {T₀ T N : Type*} (f : T₀ → T) (r : ContextFreeRule T₀ N) :
    ContextFreeRule T N :=
  ⟨r.input, r.output.map (mapTermSym f)⟩

private abbrev mapTerminals {T₀ T : Type*} [DecidableEq T] (f : T₀ → T)
    (g₀ : ContextFreeGrammar T₀) [DecidableEq g₀.NT] : ContextFreeGrammar T where
  NT := g₀.NT
  initial := g₀.initial
  rules := g₀.rules.image (mapTermRule f)

private theorem mapTerminals_props {T₀ T : Type*} [DecidableEq T] {f : T₀ → T}
    (g₀ : ContextFreeGrammar T₀) [DecidableEq g₀.NT] :
    (∀ w : List T, w ∈ (mapTerminals f g₀).language ↔
      ∃ w₀ ∈ g₀.language, w = w₀.map f) ∧
    (IsTALNF g₀ → IsTALNF (mapTerminals f g₀)) ∧
    numProductions (mapTerminals f g₀) ≤ numProductions g₀ := by
  have hlang : ∀ w : List T, w ∈ (mapTerminals f g₀).language ↔
      ∃ w₀ ∈ g₀.language, w = w₀.map f := by
    intro w
    simp only [ContextFreeGrammar.mem_language_iff]
    constructor
    · intro h
      have hpull : ∀ {u v : List (Symbol T g₀.NT)}, (mapTerminals f g₀).Derives u v →
          ∀ u₀ : List (Symbol T₀ g₀.NT), u₀.map (mapTermSym f) = u →
          ∃ v₀ : List (Symbol T₀ g₀.NT),
            v₀.map (mapTermSym f) = v ∧ g₀.Derives u₀ v₀ := by
        intro u v hd
        induction hd with
        | refl => intro u₀ hu₀; exact ⟨u₀, hu₀, .refl _⟩
        | @tail b c _ hp ih =>
          intro u₀ hu₀
          obtain ⟨b₀, hb₀, hder⟩ := ih u₀ hu₀
          obtain ⟨r', hr', hrw⟩ := hp
          rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
          obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
          have hbp : b₀.map (mapTermSym f) = p ++ ([.nonterminal r.input] ++ q) := by
            rw [hb₀, hpq, List.append_assoc]; rfl
          obtain ⟨p₀, rest₀, hbp₀, hp₀eq, hrest₀eq⟩ := List.map_eq_append_iff.mp hbp
          obtain ⟨mid₀, q₀, hrq₀, hmid₀eq, hq₀eq⟩ := List.map_eq_append_iff.mp hrest₀eq
          cases mid₀ with
          | nil => simp at hmid₀eq
          | cons s0 rest0 =>
            cases rest0 with
            | cons _ _ => simp at hmid₀eq
            | nil =>
              cases s0 with
              | terminal _ => simp [mapTermSym] at hmid₀eq
              | nonterminal X =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq,
                  Symbol.nonterminal.injEq, mapTermSym, and_true] at hmid₀eq
                subst hmid₀eq
                refine ⟨p₀ ++ r.output ++ q₀, ?_, hder.trans ?_⟩
                · simp [hp₀eq, hq₀eq, mapTermRule]
                · rw [hbp₀, hrq₀, ← List.append_assoc]
                  exact ContextFreeGrammar.Produces.single
                    ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p₀ q₀⟩
      obtain ⟨v₀, hv₀, hder⟩ := hpull h [.nonterminal g₀.initial] rfl
      have hv₀_term : ∃ w₀ : List T₀, v₀ = w₀.map .terminal ∧ w = w₀.map f := by
        clear hder h
        induction v₀ generalizing w with
        | nil =>
          cases w with
          | nil => exact ⟨[], rfl, rfl⟩
          | cons _ _ => simp at hv₀
        | cons s rest ih =>
          cases w with
          | nil => simp at hv₀
          | cons a w' =>
            cases s with
            | nonterminal _ => simp [mapTermSym] at hv₀
            | terminal a₀ =>
              simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq, mapTermSym] at hv₀
              obtain ⟨w₀', rfl, hw'⟩ := ih w' hv₀.2
              exact ⟨a₀ :: w₀', rfl, by rw [← hv₀.1, hw']; rfl⟩
      obtain ⟨w₀, rfl, hw⟩ := hv₀_term
      exact ⟨w₀, hder, hw⟩
    · rintro ⟨w₀, hder, rfl⟩
      have hpush : ∀ {u₀ v₀ : List (Symbol T₀ g₀.NT)}, g₀.Derives u₀ v₀ →
          (mapTerminals f g₀).Derives (u₀.map (mapTermSym f)) (v₀.map (mapTermSym f)) := by
        intro u₀ v₀ hd
        induction hd with
        | refl => exact .refl _
        | @tail b c _ hp ih =>
          apply ih.trans
          obtain ⟨r, hr, hrw⟩ := hp
          obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
          have hr' : mapTermRule f r ∈ (mapTerminals f g₀).rules :=
            Finset.mem_image.mpr ⟨r, hr, rfl⟩
          have hstep : (mapTerminals f g₀).Produces
              (p.map (mapTermSym f) ++ [.nonterminal r.input] ++ q.map (mapTermSym f))
              (p.map (mapTermSym f) ++ r.output.map (mapTermSym f) ++ q.map (mapTermSym f)) :=
            ⟨mapTermRule f r, hr', ContextFreeRule.rewrites_of_exists_parts _ _ _⟩
          have hder : (mapTerminals f g₀).Derives
              (p.map (mapTermSym f) ++ [.nonterminal r.input] ++ q.map (mapTermSym f))
              (p.map (mapTermSym f) ++ r.output.map (mapTermSym f) ++ q.map (mapTermSym f)) :=
            ContextFreeGrammar.Produces.single hstep
          simpa [mapTermSym] using hder
      have h' := hpush hder
      have hmap : (w₀.map (Symbol.terminal (N := g₀.NT))).map (mapTermSym f) =
          (w₀.map f).map .terminal := by rw [List.map_map, List.map_map]; rfl
      simpa [mapTermSym, hmap] using h'
  refine ⟨hlang, ?_, Finset.card_image_le⟩
  intro htal
  rw [isTALNF_iff]
  intro r' hr'
  rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
  rcases htal.rule hr with ⟨a, ho⟩ | ⟨a, B, ho⟩ | ⟨B, a, ho⟩ | ⟨hi, ho⟩
  · exact Or.inl ⟨f a, by simp [mapTermRule, mapTermSym, ho]⟩
  · exact Or.inr (Or.inl ⟨f a, B, by simp [mapTermRule, mapTermSym, ho]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨B, f a, by simp [mapTermRule, mapTermSym, ho]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hi, by simp [mapTermRule, ho]⟩))

/-- **Sharp Repair 2 for Lemma 3.1 (`main.tex:298-341`)**: every unit-free, `ε`-free (except
possibly `S → ε`) linear CFG `g` over any alphabet `T` admits an equivalent finite-nonterminal
TALNF grammar `g'` with `numProductions g' ≤ totalRhsLength g + 1`. -/
theorem linear_to_talnf_unit_eps_free {T : Type*} (g : ContextFreeGrammar T)
    (hlin : IsLinearCFG g)
    (hunit : ∀ r ∈ g.rules, ∀ B : g.NT, r.output ≠ [.nonterminal B])
    (heps : ∀ r ∈ g.rules, r.output = [] → r.input = g.initial) :
    ∃ (g' : ContextFreeGrammar T) (_ : Fintype g'.NT),
      IsTALNF g' ∧ g'.language = g.language ∧
      numProductions g' ≤ totalRhsLength g + 1 := by
  classical
  let activeT : Finset T :=
    g.rules.biUnion fun r ↦
      (r.output.filterMap fun s ↦ match s with | .terminal a => some a | _ => none).toFinset
  let e : activeT ≃ Fin activeT.card := activeT.equivFin
  let decode : Fin activeT.card → T := fun i ↦ (e.symm i).1
  have hmem_activeT : ∀ r ∈ g.rules, ∀ a, Symbol.terminal a ∈ r.output → a ∈ activeT := by
    intro r hr a ha
    exact Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨.terminal a, ha, rfl⟩)⟩
  let pullRule : { r // r ∈ g.rules } → ContextFreeRule (Fin activeT.card) g.NT := fun ⟨r, hr⟩ ↦
    { input := r.input
      output := r.output.attach.map fun ⟨s, hs⟩ ↦
        match s with
        | .terminal a => .terminal (e ⟨a, hmem_activeT r hr a hs⟩)
        | .nonterminal B => .nonterminal B }
  let g₀ : ContextFreeGrammar (Fin activeT.card) :=
    { NT := g.NT, initial := g.initial, rules := g.rules.attach.image pullRule }
  have hpull_map : ∀ r : { r // r ∈ g.rules }, mapTermRule decode (pullRule r) = r.1 := by
    rintro ⟨r, hr⟩
    cases r with
    | mk inp out =>
      simp only [mapTermRule, pullRule, ContextFreeRule.mk.injEq, true_and]
      rw [List.map_map]
      trans out.attach.map Subtype.val
      · apply List.map_congr_left
        rintro ⟨s, hs⟩ -
        cases s with
        | terminal a => simp [mapTermSym, decode]
        | nonterminal B => rfl
      · simp
  have hmap_eq : mapTerminals decode g₀ = g := by
    cases g with
    | mk NT init rules =>
      dsimp only [mapTerminals, g₀]
      congr 1
      ext r
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨r₀, ⟨r₁, hr₁, rfl⟩, rfl⟩
        rw [hpull_map ⟨r₁, hr₁⟩]; exact hr₁
      · intro hr
        exact ⟨pullRule ⟨r, hr⟩, ⟨r, hr, rfl⟩, hpull_map ⟨r, hr⟩⟩
  have hlin₀ : IsLinearCFG g₀ := by
    rw [isLinearCFG_iff]
    intro r₀ hr₀
    rcases Finset.mem_image.mp hr₀ with ⟨⟨r, hr⟩, -, rfl⟩
    have hmap := hpull_map ⟨r, hr⟩
    rw [isLinearRule_iff]
    rcases (isLinearRule_iff r).mp (hlin.rule hr) with ⟨x, hout⟩ | ⟨x, y, B, hout⟩
    · refine Or.inl ⟨(pullRule ⟨r, hr⟩).output.filterMap
        (fun s ↦ match s with | .terminal i => some i | _ => none), ?_⟩
      have hall : ∀ s ∈ (pullRule ⟨r, hr⟩).output, ∃ i, s = .terminal i := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨⟨s', hs'⟩, -, rfl⟩
        rw [hout] at hs'
        rcases List.mem_map.mp hs' with ⟨a, -, rfl⟩
        exact ⟨_, rfl⟩
      have hrec : ∀ l : List (Symbol (Fin activeT.card) g.NT),
          (∀ s ∈ l, ∃ i, s = .terminal i) →
          l = (l.filterMap fun s ↦ match s with | .terminal i => some i | _ => none).map
            .terminal := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons s rest ih =>
          intro h
          obtain ⟨i, rfl⟩ := h s List.mem_cons_self
          simp only [List.filterMap_cons, List.map_cons, List.cons.injEq, true_and]
          exact ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
      exact hrec _ hall
    · have hout_eq : (pullRule ⟨r, hr⟩).output.map (mapTermSym decode) =
          x.map .terminal ++ [.nonterminal B] ++ y.map .terminal := by
        have := congrArg ContextFreeRule.output hmap; simpa [mapTermRule, hout] using this
      have h1 : ∀ l : List (Symbol (Fin activeT.card) g.NT),
          l.map (mapTermSym decode) = x.map .terminal ++ [.nonterminal B] ++ y.map .terminal →
          ∃ x₀ y₀ : List (Fin activeT.card),
            l = x₀.map .terminal ++ [.nonterminal B] ++ y₀.map .terminal := by
        intro l hl
        obtain ⟨l₁, l₂, hl12, h1eq, h2eq⟩ := List.map_eq_append_iff.mp hl
        obtain ⟨l₁₁, l₁₂, hl112, h11eq, h12eq⟩ := List.map_eq_append_iff.mp h1eq
        have hterm_list : ∀ {m : List (Symbol (Fin activeT.card) g.NT)} {z : List T},
            m.map (mapTermSym decode) = z.map .terminal →
            ∃ z₀ : List (Fin activeT.card), m = z₀.map .terminal := by
          intro m
          induction m with
          | nil => intro _ _; exact ⟨[], rfl⟩
          | cons s rest ihm =>
            intro z hz
            cases z with
            | nil => simp at hz
            | cons a z' =>
              cases s with
              | nonterminal _ => simp [mapTermSym] at hz
              | terminal i =>
                simp only [List.map_cons, List.cons.injEq] at hz
                obtain ⟨z₀', rfl⟩ := ihm hz.2
                exact ⟨i :: z₀', rfl⟩
        obtain ⟨x₀, rfl⟩ := hterm_list h11eq
        obtain ⟨y₀, rfl⟩ := hterm_list h2eq
        have hl12_eq : l₁₂ = [.nonterminal B] := by
          cases l₁₂ with
          | nil => simp at h12eq
          | cons s rest =>
            cases rest with
            | cons _ _ => simp at h12eq
            | nil =>
              cases s with
              | terminal _ => simp [mapTermSym] at h12eq
              | nonterminal B' =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq,
                  Symbol.nonterminal.injEq, mapTermSym, and_true] at h12eq
                rw [h12eq]
        exact ⟨x₀, y₀, by rw [hl12, hl112, hl12_eq]⟩
      obtain ⟨x₀, y₀, hl⟩ := h1 _ hout_eq
      exact Or.inr ⟨x₀, y₀, B, hl⟩
  have hunit₀ : ∀ r₀ ∈ g₀.rules, ∀ B : g₀.NT, r₀.output ≠ [.nonterminal B] := by
    intro r₀ hr₀ B hEq
    rcases Finset.mem_image.mp hr₀ with ⟨⟨r, hr⟩, -, rfl⟩
    have hmap := congrArg ContextFreeRule.output (hpull_map ⟨r, hr⟩)
    simp only [mapTermRule, hEq, List.map_cons, List.map_nil, mapTermSym] at hmap
    exact hunit r hr B hmap.symm
  have heps₀ : ∀ r₀ ∈ g₀.rules, r₀.output = [] → r₀.input = g₀.initial := by
    intro r₀ hr₀ hEq
    rcases Finset.mem_image.mp hr₀ with ⟨⟨r, hr⟩, -, rfl⟩
    have hmap := congrArg ContextFreeRule.output (hpull_map ⟨r, hr⟩)
    simp only [mapTermRule, hEq, List.map_nil] at hmap
    exact heps r hr hmap.symm
  have htot₀ : totalRhsLength g₀ ≤ totalRhsLength g := by
    rw [totalRhsLength_eq_sum, totalRhsLength_eq_sum]
    dsimp only [g₀]
    have hlen : ∀ r : { r // r ∈ g.rules }, (pullRule r).output.length = r.1.output.length := by
      intro r; simp [pullRule]
    have hsum_img : ∀ (s : Finset { r // r ∈ g.rules }),
        ∑ r₀ ∈ s.image pullRule, r₀.output.length ≤ ∑ x ∈ s, (pullRule x).output.length := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.image_insert, Finset.sum_insert ha]
        by_cases hmem : pullRule a ∈ s.image pullRule
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]; omega
    have h1 := hsum_img g.rules.attach
    have h2 : ∑ x ∈ g.rules.attach, (pullRule x).output.length =
        ∑ r ∈ g.rules, r.output.length := by
      simp_rw [hlen]
      exact Finset.sum_attach g.rules (fun r ↦ r.output.length)
    omega
  let g1 := restrictNT (chainToTALNF g₀)
  let g' := mapTerminals decode g1
  obtain ⟨hlang1, htal1, hcard1⟩ := restrictNT_props (chainToTALNF g₀)
  obtain ⟨hlang2, htal2, hcard2⟩ := mapTerminals_props (f := decode) g1
  obtain ⟨hlang0, -, -⟩ := mapTerminals_props (f := decode) g₀
  have hlang' : g'.language = g.language := by
    ext w
    rw [hlang2, ← hmap_eq, hlang0, hlang1, chainToTALNF_language g₀ hlin₀ hunit₀]
  have hnum := chainToTALNF_numProductions_le g₀ hlin₀ heps₀
  refine ⟨g', inferInstance, htal2 (htal1 (chainToTALNF_isTALNF g₀ hlin₀ heps₀)), hlang', ?_⟩
  exact hcard2.trans (hcard1.trans (hnum.trans (Nat.add_le_add_right htot₀ 1)))

end

end Papers.arxiv_2602_23401
