module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Relation.FiniteClosure
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Lex
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2608_24259.PDA

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Order.FiniteFixedPoint

/-!
# Computable Context-Free Grammar Constructions: PDA-to-CFG, Emptiness, Reduction, and DFA Product

This module builds computable finite-grammar operations on top of Mathlib's `ContextFreeGrammar`
and `DFA`, reusing `CslibFrontier.Foundations.Computability.ContextFreeGrammar`,
`CslibFrontier.Foundations.Order.FiniteFixedPoint`, and
`CslibFrontier.Foundations.Relation.FiniteClosure`:

- `FinCFG`: a finite context-free grammar with explicit nonterminal type `NT`, embedded into
  Mathlib's `ContextFreeGrammar` via `FinCFG.toCFG`.
- `productiveNT`, `isEmptyCFG`, `findWordFrom`: computable productivity and emptiness decision
  procedure with constructive witness extraction.
- `pruneUnproductive`, `reachableNT`, `reduceCFG`: computable two-stage grammar reduction
  preserving the generated language and ensuring all active nonterminals are reachable and
  productive.
- `interDFA`: computable Bar-Hillel triple construction intersecting a CFG with a finite DFA, plus
  `findNonemptyWordCFG`.
- `pdaToCFG`: computable standard triple construction converting an empty-store PDA into an
  equivalent CFG (`pdaToCFG_language`).
-/

public section

namespace Papers.arxiv_2608_24259

/-! ### Finite context-free grammars -/

/-- A context-free grammar with explicit nonterminal type `NT : Type`, bridging cleanly to
Mathlib's `ContextFreeGrammar T`. -/
@[ext]
structure FinCFG (T NT : Type) where
  /-- Start nonterminal. -/
  initial : NT
  /-- Finite set of productions. -/
  rules : Finset (ContextFreeRule T NT)

namespace FinCFG

variable {T NT : Type}

/-- Embed `FinCFG T NT` as a Mathlib `ContextFreeGrammar T`. -/
abbrev toCFG (G : FinCFG T NT) : ContextFreeGrammar T where
  NT := NT
  initial := G.initial
  rules := G.rules

/-- Terminal words derivable from nonterminal `A` in `G`. -/
def langFrom (G : FinCFG T NT) (A : NT) : Language T :=
  {w | G.toCFG.Derives [.nonterminal A] (w.map .terminal)}

theorem mem_langFrom_iff (G : FinCFG T NT) (A : NT) (w : List T) :
    w ∈ G.langFrom A ↔ G.toCFG.Derives [.nonterminal A] (w.map .terminal) :=
  Iff.rfl

theorem mem_language_iff_mem_langFrom (G : FinCFG T NT) (w : List T) :
    w ∈ G.toCFG.language ↔ w ∈ G.langFrom G.initial :=
  G.toCFG.mem_language_iff w

/-- Exact `n`-step derivation relation in `G`. -/
inductive DerivesN (G : FinCFG T NT) : ℕ → List (Symbol T NT) → List (Symbol T NT) → Prop
  /-- Zero-step reflexive derivation. -/
  | refl (s : List (Symbol T NT)) : DerivesN G 0 s s
  /-- Prepending one production step to an `n`-step derivation. -/
  | step {n : ℕ} {u v w : List (Symbol T NT)}
      (h1 : G.toCFG.Produces u v) (h2 : DerivesN G n v w) : DerivesN G (n + 1) u w

theorem DerivesN.derives {G : FinCFG T NT} {n : ℕ} {u v : List (Symbol T NT)}
    (h : G.DerivesN n u v) : G.toCFG.Derives u v := by
  induction h with
  | refl _ => exact .refl _
  | step h1 _ ih => exact Relation.ReflTransGen.head h1 ih

theorem derives_iff_exists_derivesN {G : FinCFG T NT} {u v : List (Symbol T NT)} :
    G.toCFG.Derives u v ↔ ∃ n, G.DerivesN n u v := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head h1 _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .step h1 hn⟩
  · rintro ⟨_, hn⟩
    exact hn.derives

/-- Splitting an `n`-step derivation of a concatenated sentential form. -/
theorem derivesN_append_split {G : FinCFG T NT} :
    ∀ {n : ℕ} {u₁ u₂ v : List (Symbol T NT)},
      G.DerivesN n (u₁ ++ u₂) v →
      ∃ n₁ n₂ v₁ v₂, n₁ + n₂ = n ∧ v = v₁ ++ v₂ ∧ G.DerivesN n₁ u₁ v₁ ∧ G.DerivesN n₂ u₂ v₂
  | 0, u₁, u₂, _, .refl _ => ⟨0, 0, u₁, u₂, rfl, rfl, .refl _, .refl _⟩
  | n + 1, u₁, u₂, v, .step h1 h2 => by
    rcases h1 with ⟨r, hr, hrw⟩
    rcases hrw.exists_parts with ⟨p, q, hEq, hOut⟩
    by_cases hp : p.length < u₁.length
    · have htake : u₁ = p ++ [Symbol.nonterminal r.input] ++ u₁.drop (p.length + 1) := by
        have hpref := congrArg (List.take (p.length + 1)) hEq
        have hL : List.take (p.length + 1) (u₁ ++ u₂) = List.take (p.length + 1) u₁ :=
          List.take_append_of_le_length (by omega)
        have hR : List.take (p.length + 1) (p ++ [Symbol.nonterminal r.input] ++ q) =
            p ++ [Symbol.nonterminal r.input] :=
          List.take_left' (by simp)
        rw [hL, hR] at hpref
        have hsum : u₁.take (p.length + 1) ++ u₁.drop (p.length + 1) = u₁ :=
          List.take_append_drop _ _
        rw [hpref] at hsum
        simpa [List.append_assoc] using hsum.symm
      have hq : q = u₁.drop (p.length + 1) ++ u₂ := by
        have h1' : (p ++ [Symbol.nonterminal r.input]) ++ (u₁.drop (p.length + 1) ++ u₂) =
            (p ++ [Symbol.nonterminal r.input]) ++ q := by
          rw [← List.append_assoc, ← htake, hEq]
        exact (List.append_cancel_left h1').symm
      have hmid : p ++ r.output ++ q = (p ++ r.output ++ u₁.drop (p.length + 1)) ++ u₂ := by
        rw [hq]
        simp [List.append_assoc]
      rw [hOut, hmid] at h2
      rcases derivesN_append_split h2 with ⟨n₁, n₂, v₁, v₂, hsum, rfl, hd₁, hd₂⟩
      have hstep₁ : G.toCFG.Produces u₁ (p ++ r.output ++ u₁.drop (p.length + 1)) := by
        refine ⟨r, hr, ?_⟩
        conv_lhs => rw [htake]
        exact ContextFreeRule.rewrites_of_exists_parts r p (u₁.drop (p.length + 1))
      exact ⟨n₁ + 1, n₂, v₁, v₂, by omega, rfl, .step hstep₁ hd₁, hd₂⟩
    · have hle : u₁.length ≤ p.length := by omega
      have hu₁ : p = u₁ ++ p.drop u₁.length := by
        have hpref := congrArg (List.take u₁.length) hEq
        rw [List.take_left, List.take_append_of_le_length (by simp; omega),
          List.take_append_of_le_length hle] at hpref
        have hsum : p.take u₁.length ++ p.drop u₁.length = p := List.take_append_drop _ _
        rw [← hpref] at hsum
        exact hsum.symm
      have hu₂ : u₂ = p.drop u₁.length ++ [Symbol.nonterminal r.input] ++ q := by
        have h1' : u₁ ++ u₂ = u₁ ++ (p.drop u₁.length ++ [Symbol.nonterminal r.input] ++ q) := by
          rw [hEq, hu₁]
          simp [List.append_assoc]
        exact List.append_cancel_left h1'
      have hmid : p ++ r.output ++ q = u₁ ++ (p.drop u₁.length ++ r.output ++ q) := by
        rw [hu₁]
        simp [List.append_assoc]
      rw [hOut, hmid] at h2
      rcases derivesN_append_split h2 with ⟨n₁, n₂, v₁, v₂, hsum, rfl, hd₁, hd₂⟩
      have hstep₂ : G.toCFG.Produces u₂ (p.drop u₁.length ++ r.output ++ q) := by
        refine ⟨r, hr, ?_⟩
        rw [hu₂]
        exact ContextFreeRule.rewrites_of_exists_parts r (p.drop u₁.length) q
      exact ⟨n₁, n₂ + 1, v₁, v₂, by omega, rfl, hd₁, .step hstep₂ hd₂⟩

private lemma derivesN_nonterminal_elim {G : FinCFG T NT} {n : ℕ} {A : NT}
    {v : List (Symbol T NT)} (h : G.DerivesN n [.nonterminal A] v) :
    (n = 0 ∧ v = [.nonterminal A]) ∨
      ∃ m r, n = m + 1 ∧ r ∈ G.rules ∧ r.input = A ∧ G.DerivesN m r.output v := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @step m _ mid _ h1 h2 =>
    rcases h1 with ⟨r, hr, hrw⟩
    rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at hEq
      rcases hEq with ⟨rfl, hnil⟩
      have hl2 : l₂ = [] := hnil.symm
      subst hl2
      simp only [List.nil_append, List.append_nil] at hOut
      rw [hOut] at h2
      exact Or.inr ⟨m, r, rfl, hr, rfl, h2⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
      simp at this

/-- General sentential-form derivation of a terminal word splits cleanly across symbol lists. -/
theorem derives_list_terminal_iff (G : FinCFG T NT) (s : List (Symbol T NT)) (w : List T) :
    G.toCFG.Derives s (w.map .terminal) ↔
      ∃ (ws : List (List T)) (hlen : ws.length = s.length), w = ws.flatten ∧
        ∀ (i : ℕ) (hi : i < s.length),
          match s[i] with
          | .terminal a => ws[i]'(hlen.symm ▸ hi) = [a]
          | .nonterminal A => ws[i]'(hlen.symm ▸ hi) ∈ G.langFrom A := by
  induction s generalizing w with
  | nil =>
    simp only [List.length_nil]
    constructor
    · intro h
      have hw := (ContextFreeGrammar.derives_map_terminal_iff (g := G.toCFG) (w := [])).1 h
      have hnil : w = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hw
      exact ⟨[], rfl, by simp [hnil], fun i hi ↦ by omega⟩
    · rintro ⟨ws, hlen, rfl, _⟩
      have hws : ws = [] := List.eq_nil_of_length_eq_zero hlen
      subst hws
      exact .refl _
  | cons sym rest ih =>
    have hcons : sym :: rest = [sym] ++ rest := rfl
    rw [hcons, ContextFreeGrammar.derives_append_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
      rcases (ih v).1 hy with ⟨ws, hlen, rfl, hws⟩
      refine ⟨u :: ws, by simp [hlen], rfl, fun i hi ↦ ?_⟩
      cases i with
      | zero =>
        cases sym with
        | terminal a =>
          have hu := (ContextFreeGrammar.derives_map_terminal_iff (g := G.toCFG) (w := [a])).1 hx
          exact List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hu
        | nonterminal A => exact hx
      | succ j =>
        simpa using hws j (by simpa using hi)
    · rintro ⟨ws, hlen, rfl, hws⟩
      cases ws with
      | nil => simp at hlen
      | cons u ws' =>
        have hlen' : ws'.length = rest.length := by simpa using hlen
        have hu := hws 0 (by simp)
        have hrest : G.toCFG.Derives rest (ws'.flatten.map .terminal) :=
          (ih ws'.flatten).2 ⟨ws', hlen', rfl, fun j hj ↦ by
            simpa using hws (j + 1) (by simpa using hj)⟩
        refine ⟨u.map .terminal, ws'.flatten.map .terminal, ?_, hrest, by simp⟩
        cases sym with
        | terminal a =>
          simp only [List.singleton_append, List.getElem_cons_zero] at hu
          subst hu
          exact .refl _
        | nonterminal A =>
          exact hu

/-- Derive a terminal word from a symbol list whenever every nonterminal in it is productive. -/
theorem exists_derives_of_forall_langFrom (G : FinCFG T NT) (s : List (Symbol T NT))
    (hs : ∀ B, .nonterminal B ∈ s → (G.langFrom B : Set (List T)).Nonempty) :
    ∃ w : List T, G.toCFG.Derives s (w.map .terminal) := by
  induction s with
  | nil => exact ⟨[], .refl _⟩
  | cons sym rest ih =>
    rcases ih (fun B hmem ↦ hs B (List.mem_cons_of_mem _ hmem)) with ⟨v, hv⟩
    cases sym with
    | terminal a =>
      exact ⟨a :: v, ContextFreeGrammar.Derives.append (.refl [.terminal a]) hv⟩
    | nonterminal B =>
      rcases hs B List.mem_cons_self with ⟨u, hu⟩
      have happ := ContextFreeGrammar.Derives.append hu hv
      exact ⟨u ++ v, by simpa only [List.singleton_append, List.map_append] using happ⟩

private lemma derives_mono {G₁ G₂ : FinCFG T NT} (hsub : G₁.rules ⊆ G₂.rules)
    {u v : List (Symbol T NT)} (h : G₁.toCFG.Derives u v) : G₂.toCFG.Derives u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head h1 _ ih =>
    rcases h1 with ⟨r, hr, hrw⟩
    exact Relation.ReflTransGen.head ⟨r, hsub hr, hrw⟩ ih

/-- Substitute already-found witnesses into a rule's right-hand side. -/
@[expose] def evalRhs (f : NT → Option (List T)) : List (Symbol T NT) → Option (List T)
  | [] => some []
  | .terminal a :: rest => (evalRhs f rest).map (a :: ·)
  | .nonterminal B :: rest => (f B).bind fun u ↦ (evalRhs f rest).map (u ++ ·)

private lemma evalRhs_sound (G : FinCFG T NT) (f : NT → Option (List T))
    (hf : ∀ B w, f B = some w → w ∈ G.langFrom B) :
    ∀ s w, evalRhs f s = some w → G.toCFG.Derives s (w.map .terminal)
  | [], _, hw => by
    simp only [evalRhs, Option.some.injEq] at hw
    subst hw
    exact .refl _
  | .terminal a :: rest, w, hw => by
    simp only [evalRhs, Option.map_eq_some_iff] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact ContextFreeGrammar.Derives.append (.refl [.terminal a]) (evalRhs_sound G f hf rest v hv)
  | .nonterminal B :: rest, w, hw => by
    simp only [evalRhs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    have happ := ContextFreeGrammar.Derives.append (hf B u hu) (evalRhs_sound G f hf rest v hv)
    simpa only [List.singleton_append, List.map_append] using happ

private lemma evalRhs_isSome (f : NT → Option (List T)) :
    ∀ s : List (Symbol T NT),
      (∀ B, .nonterminal B ∈ s → (f B).isSome) →
      (evalRhs f s).isSome
  | [], _ => rfl
  | .terminal a :: rest, hs => by
    have hrest := evalRhs_isSome f rest fun B hmem ↦ hs B (List.mem_cons_of_mem _ hmem)
    rcases Option.isSome_iff_exists.1 hrest with ⟨v, hv⟩
    simp [evalRhs, hv]
  | .nonterminal B :: rest, hs => by
    have hB := hs B List.mem_cons_self
    rcases Option.isSome_iff_exists.1 hB with ⟨u, hu⟩
    have hrest := evalRhs_isSome f rest fun C hmem ↦ hs C (List.mem_cons_of_mem _ hmem)
    rcases Option.isSome_iff_exists.1 hrest with ⟨v, hv⟩
    simp [evalRhs, hu, hv]

/-! ### Productive nonterminals, emptiness, and witness extraction -/

/-- Monotone operator on `Set NT` generating productive nonterminals. -/
def productiveRule (G : FinCFG T NT) : Set NT →o Set NT where
  toFun S := {A | ∃ r ∈ G.rules, r.input = A ∧ ∀ B, .nonterminal B ∈ r.output → B ∈ S}
  monotone' _ _ hS _ := fun ⟨r, hr, hA, hB⟩ ↦ ⟨r, hr, hA, fun B hmem ↦ hS (hB B hmem)⟩

/-- Least fixed point of `productiveRule G` is the set of productive nonterminals. -/
theorem lfp_productiveRule (G : FinCFG T NT) :
    (productiveRule G).lfp = {A | (G.langFrom A : Set (List T)).Nonempty} := by
  apply le_antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro A ⟨r, hr, rfl, hB⟩
    rcases G.exists_derives_of_forall_langFrom r.output hB with ⟨w, hw⟩
    refine ⟨w, (ContextFreeGrammar.derives_nonterminal_iff (g := G.toCFG)).2
      (Or.inr ⟨r, hr, rfl, hw⟩)⟩
  · rintro A ⟨w, hw⟩
    have hgen : ∀ (u : List (Symbol T NT)) (v : List T),
        G.toCFG.Derives u (v.map .terminal) →
        ∀ B, .nonterminal B ∈ u → B ∈ (productiveRule G).lfp := by
      intro u v hd
      generalize hv_eq : v.map Symbol.terminal = target at hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro B hB
        rw [← hv_eq, List.mem_map] at hB
        rcases hB with ⟨_, _, hcontra⟩
        cases hcontra
      | head hprod _ ih =>
        rcases hprod with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨p, q, rfl, rfl⟩
        intro B hB
        simp only [List.mem_append, List.mem_singleton] at hB
        rcases hB with (hB | hB) | hB
        · exact ih B (List.mem_append_left _ (List.mem_append_left _ hB))
        · cases Symbol.nonterminal.inj hB
          rw [← (productiveRule G).map_lfp]
          refine ⟨r, hr, rfl, fun C hC ↦ ?_⟩
          exact ih C (List.mem_append_left _ (List.mem_append_right _ hC))
        · exact ih B (List.mem_append_right _ hB)
    exact hgen [.nonterminal A] w hw A List.mem_cons_self

/-- Boolean check whether every nonterminal in a symbol list belongs to `S`. -/
@[expose] def rhsIn [DecidableEq NT] (S : Finset NT) (s : List (Symbol T NT)) : Bool :=
  s.all fun sym ↦
    match sym with
    | .terminal _ => true
    | .nonterminal B => decide (B ∈ S)

theorem rhsIn_eq_true_iff [DecidableEq NT] (S : Finset NT) (s : List (Symbol T NT)) :
    rhsIn S s = true ↔ ∀ B, .nonterminal B ∈ s → B ∈ S := by
  simp only [rhsIn, List.all_eq_true]
  constructor
  · intro h B hB
    simpa using h (.nonterminal B) hB
  · intro h sym hsym
    cases sym with
    | terminal _ => rfl
    | nonterminal B => exact decide_eq_true (h B hsym)

/-- Constructive witness extraction table: computes a lexicographically minimal witness derived
from each productive nonterminal within height `h`. -/
@[expose] def findWordTable [DecidableEq NT] [LinearOrder T] (G : FinCFG T NT) :
    ℕ → NT → Option (List T)
  | 0, _ => none
  | h + 1, A =>
      let prev := findWordTable G h
      match prev A with
      | some w => some w
      | none =>
          let cands : Finset (List T) :=
            (G.rules.filter fun r ↦ r.input = A).biUnion fun r ↦
              match evalRhs prev r.output with
              | none => ∅
              | some w => {w}
          if hc : cands.Nonempty then some (cands.min' hc) else none

private lemma findWordTable_sound [DecidableEq NT] [LinearOrder T] (G : FinCFG T NT) :
    ∀ h A w, findWordTable G h A = some w → w ∈ G.langFrom A
  | 0, _, _, hw => by simp [findWordTable] at hw
  | h + 1, A, w, hw => by
    unfold findWordTable at hw
    dsimp only at hw
    cases hprev : findWordTable G h A with
    | some u =>
      simp only [hprev, Option.some.injEq] at hw
      subst hw
      exact findWordTable_sound G h A u hprev
    | none =>
      simp only [hprev] at hw
      split_ifs at hw with hc
      · simp only [Option.some.injEq] at hw
        subst hw
        have hmem := Finset.min'_mem _ hc
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hmem
        rcases hmem with ⟨r, ⟨hr, rfl⟩, hmin⟩
        cases hev : evalRhs (findWordTable G h) r.output with
        | none => simp [hev] at hmin
        | some u =>
          simp only [hev, Finset.mem_singleton] at hmin
          rw [hmin]
          exact (ContextFreeGrammar.derives_nonterminal_iff (g := G.toCFG)).2
            (Or.inr ⟨r, hr, rfl, evalRhs_sound G _ (findWordTable_sound G h) r.output u hev⟩)

section Computable

variable [Fintype NT] [DecidableEq NT]

/-- One computable step of productive nonterminals. -/
@[expose] def productiveStep (G : FinCFG T NT) (S : Finset NT) : Finset NT :=
  Finset.univ.filter fun A ↦
    ∃ r ∈ G.rules, r.input = A ∧ rhsIn S r.output = true

/-- Computable finite set of all productive nonterminals of `G`. -/
@[expose] def productiveNT (G : FinCFG T NT) : Finset NT :=
  ((productiveStep G)^[Fintype.card NT]) ∅

private lemma coe_iterate_productiveStep (G : FinCFG T NT) (k : ℕ) :
    (((productiveStep G)^[k] ∅ : Finset NT) : Set NT) = ((productiveRule G)^[k]) ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    ext A
    simp only [productiveStep, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      productiveRule, rhsIn_eq_true_iff]
    rfl

/-- `A ∈ productiveNT G` iff `A` derives at least one terminal word. -/
theorem mem_productiveNT_iff (G : FinCFG T NT) (A : NT) :
    A ∈ productiveNT G ↔ (G.langFrom A : Set (List T)).Nonempty := by
  rw [← Finset.mem_coe, productiveNT, coe_iterate_productiveStep,
    OrderHom.iterate_card_bot_eq_lfp, lfp_productiveRule]
  rfl

/-- Computable emptiness test for a finite context-free grammar. -/
@[expose] def isEmptyCFG (G : FinCFG T NT) : Bool :=
  !decide (G.initial ∈ productiveNT G)

/-- Soundness and completeness of `isEmptyCFG`. -/
theorem isEmptyCFG_eq_true_iff (G : FinCFG T NT) :
    isEmptyCFG G = true ↔ G.toCFG.language = 0 := by
  simp only [isEmptyCFG, Bool.not_eq_true', decide_eq_false_iff_not, mem_productiveNT_iff]
  constructor
  · intro hne
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    exact hne ⟨w, (G.mem_language_iff_mem_langFrom w).1 hw⟩
  · rintro hemp ⟨w, hw⟩
    have hw' : w ∈ G.toCFG.language := (G.mem_language_iff_mem_langFrom w).2 hw
    rw [hemp] at hw'
    exact Language.notMem_zero w hw'

/-- Computably extract a terminal word derivable from `A` in `G`, if any exists. -/
@[expose] def findWordFrom [LinearOrder T] (G : FinCFG T NT) (A : NT) : Option (List T) :=
  findWordTable G (Fintype.card NT) A

private lemma findWordTable_isSome_of_mem_iterate [LinearOrder T] (G : FinCFG T NT) :
    ∀ h A, A ∈ (productiveStep G)^[h] ∅ → (findWordTable G h A).isSome
  | 0, _, hA => by simp at hA
  | h + 1, A, hA => by
    rw [Function.iterate_succ_apply'] at hA
    simp only [productiveStep, Finset.mem_filter, Finset.mem_univ, true_and,
      rhsIn_eq_true_iff] at hA
    rcases hA with ⟨r, hr, rfl, hsym⟩
    unfold findWordTable
    dsimp only
    cases hprev : findWordTable G h r.input with
    | some _ => rfl
    | none =>
      have hev : (evalRhs (findWordTable G h) r.output).isSome :=
        evalRhs_isSome (findWordTable G h) r.output fun B hB ↦
          findWordTable_isSome_of_mem_iterate G h B (hsym B hB)
      rcases Option.isSome_iff_exists.1 hev with ⟨u, hu⟩
      have hne : ((G.rules.filter fun r' ↦ r'.input = r.input).biUnion fun r' ↦
          match evalRhs (findWordTable G h) r'.output with
          | none => ∅
          | some w => {w}).Nonempty := by
        refine ⟨u, Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨hr, rfl⟩, ?_⟩⟩
        simp [hu]
      simp [hne]

/-- Soundness of `findWordFrom`: every returned word is derivable from `A`. -/
theorem findWordFrom_sound [LinearOrder T] (G : FinCFG T NT) {A : NT} {w : List T}
    (hw : findWordFrom G A = some w) : w ∈ G.langFrom A :=
  findWordTable_sound G (Fintype.card NT) A w hw

/-- Completeness of `findWordFrom`: it returns `some _` iff `A` derives some word. -/
theorem findWordFrom_isSome_iff [LinearOrder T] (G : FinCFG T NT) (A : NT) :
    (findWordFrom G A).isSome ↔ (G.langFrom A : Set (List T)).Nonempty := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.1 h with ⟨w, hw⟩
    exact ⟨w, findWordFrom_sound G hw⟩
  · intro h
    exact findWordTable_isSome_of_mem_iterate G (Fintype.card NT) A
      ((mem_productiveNT_iff G A).2 h)

/-- `findWordFrom G A = none` iff `A` derives no terminal word. -/
theorem findWordFrom_eq_none_iff [LinearOrder T] (G : FinCFG T NT) (A : NT) :
    findWordFrom G A = none ↔ G.langFrom A = 0 := by
  constructor
  · intro h
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    have hs := (findWordFrom_isSome_iff G A).2 ⟨w, hw⟩
    simp [h] at hs
  · intro h
    by_contra hne
    rcases Option.ne_none_iff_exists'.1 hne with ⟨w, hw⟩
    have hmem : w ∈ G.langFrom A := findWordFrom_sound G hw
    rw [h] at hmem
    exact Language.notMem_zero w hmem

/-! ### Reachability and two-stage CFG reduction -/

/-- Direct dependency relation between nonterminals in `G`: `A` has a rule mentioning `B`. -/
@[expose] def directDep (G : FinCFG T NT) (A B : NT) : Prop :=
  ∃ r ∈ G.rules, r.input = A ∧ .nonterminal B ∈ r.output

instance instDecidableRelDirectDep [DecidableEq T] (G : FinCFG T NT) :
    DecidableRel (directDep G) := fun A B ↦
  let _ : DecidablePred fun r : ContextFreeRule T NT ↦
      r.input = A ∧ .nonterminal B ∈ r.output := fun _ ↦ inferInstance
  Finset.decidableExistsAndFinset

/-- Stage 1 of reduction: remove all rules involving non-productive nonterminals. -/
@[expose] def pruneUnproductive (G : FinCFG T NT) : FinCFG T NT where
  initial := G.initial
  rules :=
    let prod := productiveNT G
    G.rules.filter fun r ↦ r.input ∈ prod ∧ rhsIn prod r.output = true

/-- Nonterminals reachable from `G.initial` via `directDep G`. -/
@[expose] def reachableNT [DecidableEq T] (G : FinCFG T NT) : Finset NT :=
  Finset.univ.filter fun A ↦ (G.initial, A) ∈ Relation.reflTransGenFinset (directDep G)

theorem mem_reachableNT_iff [DecidableEq T] (G : FinCFG T NT) (A : NT) :
    A ∈ reachableNT G ↔ Relation.ReflTransGen (directDep G) G.initial A := by
  simp [reachableNT, Relation.mem_reflTransGenFinset]

/-- Active nonterminals: productive in `G` and reachable from `G.initial` using productive rules. -/
@[expose] def activeNT [DecidableEq T] (G : FinCFG T NT) : Finset NT :=
  reachableNT (pruneUnproductive G) ∩ productiveNT G

/-- Stage 2 of reduction: keep only rules of `pruneUnproductive G` whose LHS is active. -/
@[expose] def reduceCFG [DecidableEq T] (G : FinCFG T NT) : FinCFG T NT where
  initial := G.initial
  rules :=
    let act := activeNT G
    (pruneUnproductive G).rules.filter fun r ↦ r.input ∈ act

/-- Every rule of `reduceCFG G` has its LHS and all RHS nonterminals in `activeNT G`. -/
theorem reduceCFG_rule_mem_active [DecidableEq T] (G : FinCFG T NT) {r : ContextFreeRule T NT}
    (hr : r ∈ (reduceCFG G).rules) :
    r.input ∈ activeNT G ∧ ∀ B, .nonterminal B ∈ r.output → B ∈ activeNT G := by
  simp only [reduceCFG, pruneUnproductive, Finset.mem_filter] at hr
  rcases hr with ⟨⟨hrG, hprod_in, hprod_out⟩, hact_in⟩
  refine ⟨hact_in, fun B hB ↦ ?_⟩
  have hBprod : B ∈ productiveNT G := (rhsIn_eq_true_iff _ _).1 hprod_out B hB
  have hreach_in : Relation.ReflTransGen (directDep (pruneUnproductive G)) G.initial r.input :=
    (mem_reachableNT_iff _ _).1 (Finset.mem_inter.1 hact_in).1
  have hstep : directDep (pruneUnproductive G) r.input B := by
    refine ⟨r, ?_, rfl, hB⟩
    simp only [pruneUnproductive, Finset.mem_filter]
    exact ⟨hrG, hprod_in, hprod_out⟩
  exact Finset.mem_inter.2 ⟨(mem_reachableNT_iff _ _).2 (hreach_in.tail hstep), hBprod⟩

/-- Subgrammar monotonicity: rules of `reduceCFG G` are rules of `G`. -/
theorem reduceCFG_rules_subset [DecidableEq T] (G : FinCFG T NT) :
    (reduceCFG G).rules ⊆ G.rules := by
  intro r hr
  simp only [reduceCFG, pruneUnproductive, Finset.mem_filter] at hr
  exact hr.1.1

/-- For every active nonterminal `A`, `reduceCFG G` derives the exact same terminal words as `G`. -/
theorem reduceCFG_langFrom_eq [DecidableEq T] (G : FinCFG T NT) {A : NT} (hA : A ∈ activeNT G) :
    (reduceCFG G).langFrom A = G.langFrom A := by
  ext w
  constructor
  · exact derives_mono (reduceCFG_rules_subset G)
  · intro hw
    have hgen : ∀ (u : List (Symbol T NT)),
        G.toCFG.Derives u (w.map .terminal) →
        (∀ B, .nonterminal B ∈ u → B ∈ activeNT G) →
        (reduceCFG G).toCFG.Derives u (w.map .terminal) := by
      intro u hd
      generalize htarget : w.map Symbol.terminal = target at hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro _
        exact .refl _
      | head hprod hrest ih =>
        intro hu
        rcases hprod with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨p, q, rfl, rfl⟩
        have hrin : r.input ∈ activeNT G :=
          hu r.input (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        have hrout_prod : rhsIn (productiveNT G) r.output = true := by
          rw [rhsIn_eq_true_iff]
          intro B hB
          have hder : G.toCFG.Derives (p ++ r.output ++ q) (w.map .terminal) := htarget ▸ hrest
          rcases (G.derives_list_terminal_iff _ _).1 hder with ⟨ws, hlen, _, hws⟩
          have hmem : .nonterminal B ∈ p ++ r.output ++ q :=
            List.mem_append_left _ (List.mem_append_right _ hB)
          rcases List.getElem_of_mem hmem with ⟨i, hi, hget⟩
          have hBi := hws i hi
          rw [hget] at hBi
          exact (mem_productiveNT_iff G B).2 ⟨ws[i]'(hlen.symm ▸ hi), hBi⟩
        have hr_red : r ∈ (reduceCFG G).rules := by
          simp only [reduceCFG, pruneUnproductive, Finset.mem_filter]
          exact ⟨⟨hr, (Finset.mem_inter.1 hrin).2, hrout_prod⟩, hrin⟩
        have hu' : ∀ B, .nonterminal B ∈ p ++ r.output ++ q → B ∈ activeNT G := by
          intro B hB
          simp only [List.mem_append] at hB
          rcases hB with (hB | hB) | hB
          · exact hu B (List.mem_append_left _ (List.mem_append_left _ hB))
          · exact (reduceCFG_rule_mem_active G hr_red).2 B hB
          · exact hu B (List.mem_append_right _ hB)
        refine Relation.ReflTransGen.head ⟨r, hr_red, ?_⟩ (ih hu')
        exact ContextFreeRule.rewrites_of_exists_parts r p q
    exact hgen [.nonterminal A] hw fun B hB ↦ by
      simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hB
      exact hB ▸ hA

/-- `reduceCFG G` generates the exact same language as `G`. -/
theorem reduceCFG_language [DecidableEq T] (G : FinCFG T NT) :
    (reduceCFG G).toCFG.language = G.toCFG.language := by
  by_cases hprod : G.initial ∈ productiveNT G
  · have hact : G.initial ∈ activeNT G :=
      Finset.mem_inter.2 ⟨(mem_reachableNT_iff _ _).2 .refl, hprod⟩
    ext w
    rw [mem_language_iff_mem_langFrom, mem_language_iff_mem_langFrom]
    change w ∈ (reduceCFG G).langFrom G.initial ↔ w ∈ G.langFrom G.initial
    rw [reduceCFG_langFrom_eq G hact]
  · ext w
    constructor
    · intro hw
      exact derives_mono (reduceCFG_rules_subset G) hw
    · intro hw
      exact absurd ((mem_productiveNT_iff G G.initial).2 ⟨w, hw⟩) hprod

/-- Every active nonterminal derives at least one terminal word in `reduceCFG G`. -/
theorem reduceCFG_active_productive [DecidableEq T] (G : FinCFG T NT) {A : NT}
    (hA : A ∈ activeNT G) : ((reduceCFG G).langFrom A : Set (List T)).Nonempty := by
  rw [reduceCFG_langFrom_eq G hA]
  exact (mem_productiveNT_iff G A).1 (Finset.mem_inter.1 hA).2

/-- Every active nonterminal is reachable from `G.initial` inside `reduceCFG G` with terminal
flanking words. -/
theorem reduceCFG_active_reachable [DecidableEq T] (G : FinCFG T NT) {A : NT}
    (hA : A ∈ activeNT G) :
    ∃ u v : List T,
      (reduceCFG G).toCFG.Derives [.nonterminal G.initial]
        (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) := by
  have hreach : Relation.ReflTransGen (directDep (pruneUnproductive G)) G.initial A :=
    (mem_reachableNT_iff _ _).1 (Finset.mem_inter.1 hA).1
  induction hreach with
  | refl => exact ⟨[], [], by simpa using Relation.ReflTransGen.refl⟩
  | @tail B C hBC hstep ih =>
    have hB_reach : B ∈ reachableNT (pruneUnproductive G) :=
      (mem_reachableNT_iff _ _).2 hBC
    rcases hstep with ⟨r, hr_prune, rfl, hCmem⟩
    have hB_prod : r.input ∈ productiveNT G := by
      simp only [pruneUnproductive, Finset.mem_filter] at hr_prune
      exact hr_prune.2.1
    have hB_act : r.input ∈ activeNT G := Finset.mem_inter.2 ⟨hB_reach, hB_prod⟩
    rcases ih hB_act with ⟨u₁, v₁, hd₁⟩
    have hr_red : r ∈ (reduceCFG G).rules := Finset.mem_filter.2 ⟨hr_prune, hB_act⟩
    rcases List.append_of_mem hCmem with ⟨pre, suf, hsplit⟩
    have hpre_prod :
        ∀ D, .nonterminal D ∈ pre → ((reduceCFG G).langFrom D : Set (List T)).Nonempty :=
      fun D hD ↦ reduceCFG_active_productive G <|
        (reduceCFG_rule_mem_active G hr_red).2 D (hsplit ▸ List.mem_append_left _ hD)
    have hsuf_prod :
        ∀ D, .nonterminal D ∈ suf → ((reduceCFG G).langFrom D : Set (List T)).Nonempty :=
      fun D hD ↦ reduceCFG_active_productive G <|
        (reduceCFG_rule_mem_active G hr_red).2 D
          (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hD))
    rcases (reduceCFG G).exists_derives_of_forall_langFrom pre hpre_prod with ⟨u₂, hu₂⟩
    rcases (reduceCFG G).exists_derives_of_forall_langFrom suf hsuf_prod with ⟨v₂, hv₂⟩
    have hstep_red : (reduceCFG G).toCFG.Derives [.nonterminal r.input] r.output :=
      Relation.ReflTransGen.single ⟨r, hr_red, ContextFreeRule.Rewrites.input_output⟩
    have hmid : (reduceCFG G).toCFG.Derives r.output
        (u₂.map .terminal ++ [.nonterminal C] ++ v₂.map .terminal) := by
      rw [hsplit]
      have h1 := ContextFreeGrammar.Derives.append hu₂ (.refl [.nonterminal C])
      have h2 := ContextFreeGrammar.Derives.append h1 hv₂
      simpa [List.append_assoc] using h2
    have hB_to_C : (reduceCFG G).toCFG.Derives [.nonterminal r.input]
        (u₂.map .terminal ++ [.nonterminal C] ++ v₂.map .terminal) :=
      hstep_red.trans hmid
    have htotal := hd₁.trans <| by
      have hL := ContextFreeGrammar.Derives.append (.refl (u₁.map Symbol.terminal)) hB_to_C
      have hLR := ContextFreeGrammar.Derives.append hL (.refl (v₁.map Symbol.terminal))
      simpa [List.append_assoc] using hLR
    refine ⟨u₁ ++ u₂, v₂ ++ v₁, ?_⟩
    simpa [List.map_append, List.append_assoc] using htotal

end Computable

/-! ### Bar-Hillel CFG ∩ DFA product construction -/

/-- Nonterminals of the Bar-Hillel triple grammar `interDFA G D`. -/
inductive InterNT (S NT : Type)
  /-- Fresh start nonterminal. -/
  | start
  /-- Triple nonterminal `(p, A, q)` deriving words `w ∈ L(A)` with `D.evalFrom p w = q`. -/
  | triple (p : S) (A : NT) (q : S)
  deriving DecidableEq, Fintype

section InterDFA

variable {S : Type} [Fintype S] [DecidableEq S] [DecidableEq T] [DecidableEq NT]

/-- Expand a CFG right-hand side `s` starting at DFA state `p`, generating all valid pairs
`(q, rhs)` where `rhs` threads DFA states through every nonterminal of `s`. -/
def expandRhs (D : DFA T S) (p : S) :
    List (Symbol T NT) → Finset (S × List (Symbol T (InterNT S NT)))
  | [] => {(p, [])}
  | .terminal a :: rest =>
      (expandRhs D (D.step p a) rest).image fun x ↦ (x.1, .terminal a :: x.2)
  | .nonterminal B :: rest =>
      Finset.univ.biUnion fun mid ↦
        (expandRhs D mid rest).image fun x ↦ (x.1, .nonterminal (.triple p B mid) :: x.2)

/-- Computable Bar-Hillel triple grammar for `L(G) ∩ L(D)`. -/
def interDFA (G : FinCFG T NT) (D : DFA T S) [DecidablePred (· ∈ D.accept)] :
    FinCFG T (InterNT S NT) where
  initial := .start
  rules :=
    (Finset.univ.filter (· ∈ D.accept)).image (fun q ↦
      ⟨.start, [.nonterminal (.triple D.start G.initial q)]⟩) ∪
    G.rules.biUnion fun r ↦
      Finset.univ.biUnion fun p ↦
        (expandRhs D p r.output).image fun x ↦ ⟨.triple p r.input x.1, x.2⟩

private lemma mem_expandRhs_derivesN (G : FinCFG T NT) (D : DFA T S)
    [DecidablePred (· ∈ D.accept)]
    {N : ℕ}
    (hspec : ∀ (k : ℕ), k < N → ∀ (p q : S) (B : NT) (u : List T),
      (interDFA G D).DerivesN k [.nonterminal (.triple p B q)] (u.map .terminal) →
      u ∈ G.langFrom B ∧ D.evalFrom p u = q)
    (s : List (Symbol T NT)) (p q : S) (rhs : List (Symbol T (InterNT S NT)))
    (hmem : (q, rhs) ∈ expandRhs D p s) (m : ℕ) (hm : m < N) (w : List T)
    (hder : (interDFA G D).DerivesN m rhs (w.map .terminal)) :
    G.toCFG.Derives s (w.map .terminal) ∧ D.evalFrom p w = q := by
  induction s generalizing p rhs m w with
  | nil =>
    simp only [expandRhs, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hw := (ContextFreeGrammar.derives_map_terminal_iff
      (g := (interDFA G D).toCFG) (w := [])).1 hder.derives
    have hnil : w = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hw
    subst hnil
    exact ⟨.refl _, rfl⟩
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      simp only [expandRhs, Finset.mem_image] at hmem
      rcases hmem with ⟨⟨q', rhs'⟩, hrest, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hsplit : (.terminal a :: rhs') = [.terminal a] ++ rhs' := rfl
      rw [hsplit] at hder
      rcases derivesN_append_split hder with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
      obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
      have hu := (ContextFreeGrammar.derives_map_terminal_iff
        (g := (interDFA G D).toCFG) (w := [a])).1 hx.derives
      have hua : u = [a] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hu
      subst hua
      rcases ih (D.step p a) rhs' hrest n₂ (by omega) v hy with ⟨hvG, hvD⟩
      exact ⟨ContextFreeGrammar.Derives.append (.refl [.terminal a]) hvG, by
        simpa [DFA.evalFrom_cons] using hvD⟩
    | nonterminal B =>
      simp only [expandRhs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      rcases hmem with ⟨mid, ⟨q', rhs'⟩, hrest, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hsplit : (.nonterminal (.triple p B mid) :: rhs') =
          [.nonterminal (.triple p B mid)] ++ rhs' := rfl
      rw [hsplit] at hder
      rcases derivesN_append_split hder with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
      obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
      rcases hspec n₁ (by omega) p mid B u hx with ⟨huG, huD⟩
      rcases ih mid rhs' hrest n₂ (by omega) v hy with ⟨hvG, hvD⟩
      have happ := ContextFreeGrammar.Derives.append huG hvG
      refine ⟨by simpa only [List.singleton_append, List.map_append] using happ, ?_⟩
      rw [DFA.evalFrom_of_append, huD, hvD]

private lemma exists_expandRhs_derivesN (G : FinCFG T NT) (D : DFA T S)
    [DecidablePred (· ∈ D.accept)]
    {N : ℕ}
    (hcomp : ∀ (k : ℕ), k < N → ∀ (p q : S) (B : NT) (u : List T),
      G.DerivesN k [.nonterminal B] (u.map .terminal) →
      D.evalFrom p u = q → u ∈ (interDFA G D).langFrom (.triple p B q))
    (s : List (Symbol T NT)) (p : S) (m : ℕ) (hm : m < N) (w : List T)
    (hder : G.DerivesN m s (w.map .terminal)) :
    ∃ rhs, (D.evalFrom p w, rhs) ∈ expandRhs D p s ∧
      (interDFA G D).toCFG.Derives rhs (w.map .terminal) := by
  induction s generalizing p m w with
  | nil =>
    have hw := (ContextFreeGrammar.derives_map_terminal_iff (g := G.toCFG) (w := [])).1 hder.derives
    have hnil : w = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hw
    subst hnil
    exact ⟨[], by simp [expandRhs], .refl _⟩
  | cons sym rest ih =>
    have hsplit : sym :: rest = [sym] ++ rest := rfl
    rw [hsplit] at hder
    rcases derivesN_append_split hder with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
    obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
    cases sym with
    | terminal a =>
      have hu :=
        (ContextFreeGrammar.derives_map_terminal_iff (g := G.toCFG) (w := [a])).1 hx.derives
      have hua : u = [a] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hu
      subst hua
      rcases ih (D.step p a) n₂ (by omega) v hy with ⟨rhs', hmem', hder'⟩
      refine ⟨.terminal a :: rhs', ?_, ?_⟩
      · simp only [expandRhs, Finset.mem_image, List.singleton_append, DFA.evalFrom_cons]
        exact ⟨(D.evalFrom (D.step p a) v, rhs'), hmem', rfl⟩
      · have happ := ContextFreeGrammar.Derives.append (.refl [.terminal a]) hder'
        simpa only [List.singleton_append, List.map_cons] using happ
    | nonterminal B =>
      set mid := D.evalFrom p u
      rcases ih mid n₂ (by omega) v hy with ⟨rhs', hmem', hder'⟩
      have huI := hcomp n₁ (by omega) p mid B u hx rfl
      refine ⟨.nonterminal (.triple p B mid) :: rhs', ?_, ?_⟩
      · simp only [expandRhs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨mid, (D.evalFrom mid v, rhs'), hmem', ?_⟩
        simp [mid, DFA.evalFrom_of_append]
      · have happ := ContextFreeGrammar.Derives.append huI hder'
        simpa only [List.singleton_append, List.map_append] using happ

/-- Exact characterization of triple nonterminals in `interDFA G D`. -/
theorem interDFA_langFrom_triple (G : FinCFG T NT) (D : DFA T S) [DecidablePred (· ∈ D.accept)]
    (p q : S) (A : NT) (w : List T) :
    w ∈ (interDFA G D).langFrom (.triple p A q) ↔ w ∈ G.langFrom A ∧ D.evalFrom p w = q := by
  constructor
  · intro hw
    rcases derives_iff_exists_derivesN.1 hw with ⟨n, hn⟩
    clear hw
    revert p q A w
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p q A w hn
      rcases derivesN_nonterminal_elim hn with ⟨rfl, hEq⟩ | ⟨m, r, rfl, hr, hrin, hrest⟩
      · cases w <;> simp at hEq
      · simp only [interDFA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_biUnion] at hr
        rcases hr with ⟨q₀, _, rfl⟩ | ⟨rG, hrG, p', ⟨q', rhs'⟩, hexp, rfl⟩
        · cases hrin
        · cases hrin
          rcases mem_expandRhs_derivesN G D ih rG.output p q' rhs' hexp m (Nat.lt_succ_self m)
            w hrest with ⟨hG, hD⟩
          exact ⟨(ContextFreeGrammar.derives_nonterminal_iff (g := G.toCFG)).2
            (Or.inr ⟨rG, hrG, rfl, hG⟩), hD⟩
  · rintro ⟨hG, hD⟩
    rcases derives_iff_exists_derivesN.1 hG with ⟨n, hn⟩
    clear hG
    revert p q A w
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p q A w hD hn
      rcases derivesN_nonterminal_elim hn with ⟨rfl, hEq⟩ | ⟨m, rG, rfl, hrG, rfl, hrest⟩
      · cases w <;> simp at hEq
      · rcases exists_expandRhs_derivesN G D
            (fun k hk p' q' B' u' hu' hD' ↦ ih k hk p' q' B' u' hD' hu')
            rG.output p m (Nat.lt_succ_self m) w hrest with ⟨rhs, hexp, hder⟩
        rw [hD] at hexp
        have hr_mem : (⟨.triple p rG.input q, rhs⟩ :
            ContextFreeRule T (InterNT S NT)) ∈ (interDFA G D).rules := by
          simp only [interDFA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image]
          exact Or.inr ⟨rG, hrG, p, (q, rhs), hexp, rfl⟩
        exact (ContextFreeGrammar.derives_nonterminal_iff (g := (interDFA G D).toCFG)).2
          (Or.inr ⟨⟨.triple p rG.input q, rhs⟩, hr_mem, rfl, hder⟩)

/-- Correctness of Bar-Hillel intersection: `w ∈ L(interDFA G D) ↔ w ∈ L(G) ∧ w ∈ L(D)`. -/
theorem mem_interDFA_language (G : FinCFG T NT) (D : DFA T S) [DecidablePred (· ∈ D.accept)]
    (w : List T) :
    w ∈ (interDFA G D).toCFG.language ↔ w ∈ G.toCFG.language ∧ w ∈ D.accepts := by
  rw [mem_language_iff_mem_langFrom]
  change (interDFA G D).toCFG.Derives [.nonterminal .start] (w.map .terminal) ↔
    w ∈ G.toCFG.language ∧ w ∈ D.accepts
  rw [ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (hEq | ⟨r, hr, hrin, hder⟩)
    · cases w <;> simp at hEq
    · simp only [interDFA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_biUnion] at hr
      rcases hr with ⟨q, hq, rfl⟩ | ⟨rG, _, p', ⟨q', rhs'⟩, _, rfl⟩
      · rcases (interDFA_langFrom_triple G D D.start q G.initial w).1 hder with ⟨hG, hD⟩
        refine ⟨(G.mem_language_iff_mem_langFrom w).2 hG, ?_⟩
        rw [DFA.mem_accepts, DFA.eval, hD]
        exact hq
      · cases hrin
  · rintro ⟨hG, hD⟩
    rw [DFA.mem_accepts, DFA.eval] at hD
    set q := D.evalFrom D.start w
    have hr_mem : (⟨.start, [.nonterminal (.triple D.start G.initial q)]⟩ :
        ContextFreeRule T (InterNT S NT)) ∈ (interDFA G D).rules := by
      simp only [interDFA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl ⟨q, hD, rfl⟩
    refine Or.inr ⟨_, hr_mem, rfl, ?_⟩
    exact (interDFA_langFrom_triple G D D.start q G.initial w).2
      ⟨(G.mem_language_iff_mem_langFrom w).1 hG, rfl⟩

end InterDFA

/-- Two-state DFA accepting all nonempty words over `T`. -/
@[expose] def nonemptyDFA (T : Type) : DFA T Bool where
  step _ _ := true
  start := false
  accept := {true}

instance instDecidableMemNonemptyDFAAccept (T : Type) :
    DecidablePred (· ∈ (nonemptyDFA T).accept) := fun b ↦
  decidable_of_iff (b = true) (by simp [nonemptyDFA])

theorem mem_nonemptyDFA_accepts (w : List T) :
    w ∈ (nonemptyDFA T).accepts ↔ w ≠ [] := by
  rw [DFA.mem_accepts, DFA.eval]
  cases w with
  | nil => simp [nonemptyDFA]
  | cons a rest =>
    have htrue : ∀ (l : List T), (nonemptyDFA T).evalFrom true l = true := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simpa [DFA.evalFrom_cons, nonemptyDFA] using ih
    have hstep : (nonemptyDFA T).evalFrom (nonemptyDFA T).start (a :: rest) =
        (nonemptyDFA T).evalFrom true rest := by
      rw [DFA.evalFrom_cons]
      rfl
    rw [hstep, htrue]
    simp [nonemptyDFA]

/-- Computably find a nonempty word in `L(G)`, if one exists. -/
def findNonemptyWordCFG [Fintype NT] [DecidableEq NT] [LinearOrder T] (G : FinCFG T NT) :
    Option (List T) :=
  findWordFrom (interDFA G (nonemptyDFA T)) .start

theorem findNonemptyWordCFG_sound [Fintype NT] [DecidableEq NT] [LinearOrder T]
    (G : FinCFG T NT) {w : List T} (hw : findNonemptyWordCFG G = some w) :
    w ∈ G.toCFG.language ∧ w ≠ [] := by
  have hmem : w ∈ (interDFA G (nonemptyDFA T)).toCFG.language :=
    (mem_language_iff_mem_langFrom _ w).2 (findWordFrom_sound _ hw)
  rw [mem_interDFA_language] at hmem
  exact ⟨hmem.1, (mem_nonemptyDFA_accepts w).1 hmem.2⟩

theorem findNonemptyWordCFG_eq_none_iff [Fintype NT] [DecidableEq NT] [LinearOrder T]
    (G : FinCFG T NT) :
    findNonemptyWordCFG G = none ↔ ∀ w ∈ G.toCFG.language, w = [] := by
  rw [findNonemptyWordCFG, findWordFrom_eq_none_iff]
  constructor
  · intro hemp w hw
    by_contra hne
    have hmem : w ∈ (interDFA G (nonemptyDFA T)).langFrom .start := by
      change w ∈ (interDFA G (nonemptyDFA T)).langFrom (interDFA G (nonemptyDFA T)).initial
      rw [← mem_language_iff_mem_langFrom, mem_interDFA_language]
      exact ⟨hw, (mem_nonemptyDFA_accepts w).2 hne⟩
    rw [hemp] at hmem
    exact Language.notMem_zero w hmem
  · intro hall
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    have hmem : w ∈ (interDFA G (nonemptyDFA T)).toCFG.language :=
      (mem_language_iff_mem_langFrom _ w).2 hw
    rw [mem_interDFA_language] at hmem
    exact (mem_nonemptyDFA_accepts w).1 hmem.2 (hall w hmem.1)

end FinCFG

/-! ### Standard PDA-to-CFG triple construction -/

namespace PDA

variable {Q α Γ : Type}

/-- Exact `n`-step computation relation for a PDA. -/
inductive StepN (M : PDA Q α Γ) : ℕ → Config Q α Γ → Config Q α Γ → Prop
  /-- Zero-step computation. -/
  | refl (c : Config Q α Γ) : StepN M 0 c c
  /-- Prepending one transition step. -/
  | step {n : ℕ} {c d e : Config Q α Γ} (h1 : M.Step c d) (h2 : StepN M n d e) : StepN M (n + 1) c e

theorem StepN.reflTransGen {M : PDA Q α Γ} {n : ℕ} {c d : Config Q α Γ}
    (h : M.StepN n c d) : Relation.ReflTransGen M.Step c d := by
  induction h with
  | refl _ => exact .refl
  | step h1 _ ih => exact .head h1 ih

theorem reflTransGen_iff_exists_stepN {M : PDA Q α Γ} {c d : Config Q α Γ} :
    Relation.ReflTransGen M.Step c d ↔ ∃ n, M.StepN n c d := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head h1 _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .step h1 hn⟩
  · rintro ⟨_, hn⟩
    exact hn.reflTransGen

theorem Step.append_input_stack {M : PDA Q α Γ} {q p : Q} {u u' v : List α}
    {γ γ' rest : List Γ} (h : M.Step ⟨q, u, γ⟩ ⟨p, u', γ'⟩) :
    M.Step ⟨q, u ++ v, γ ++ rest⟩ ⟨p, u' ++ v, γ' ++ rest⟩ := by
  cases h with
  | eps ht =>
    simpa [List.append_assoc] using Step.eps (input := u ++ v) (rest := _ ++ rest) ht
  | sym ht =>
    simpa [List.append_assoc] using Step.sym (input := _ ++ v) (rest := _ ++ rest) ht

theorem reflTransGen_append_input_stack {M : PDA Q α Γ} {q p : Q} {u u' v : List α}
    {γ γ' rest : List Γ} (h : Relation.ReflTransGen M.Step ⟨q, u, γ⟩ ⟨p, u', γ'⟩) :
    Relation.ReflTransGen M.Step ⟨q, u ++ v, γ ++ rest⟩ ⟨p, u' ++ v, γ' ++ rest⟩ := by
  generalize hc : (⟨q, u, γ⟩ : Config Q α Γ) = c at h
  generalize hd : (⟨p, u', γ'⟩ : Config Q α Γ) = d at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q u γ with
  | refl =>
    rw [← hc] at hd
    cases hd
    exact .refl
  | @head c₁ c₂ hstep _ ih =>
    subst hc
    rcases c₂ with ⟨q₂, u₂, γ₂⟩
    exact .head (hstep.append_input_stack (v := v) (rest := rest)) (ih rfl)

private lemma stepN_append_stack_nil {M : PDA Q α Γ} :
    ∀ {n : ℕ} {q p : Q} {w : List α} {γ₁ γ₂ : List Γ},
      M.StepN n ⟨q, w, γ₁ ++ γ₂⟩ ⟨p, [], []⟩ →
      ∃ n₁ n₂ u v r, n₁ + n₂ = n ∧ w = u ++ v ∧
        M.StepN n₁ ⟨q, u, γ₁⟩ ⟨r, [], []⟩ ∧ M.StepN n₂ ⟨r, v, γ₂⟩ ⟨p, [], []⟩
  | n, q, p, w, [], γ₂, h => ⟨0, n, [], w, q, Nat.zero_add n, rfl, .refl _, h⟩
  | 0, q, p, w, A :: γ₁, γ₂, h => by cases h
  | n + 1, q, p, w, A :: γ₁, γ₂, .step h1 h2 => by
    cases h1 with
    | @eps _ q' _ _ _ push ht =>
      have h2' : M.StepN n ⟨q', w, (push ++ γ₁) ++ γ₂⟩ ⟨p, [], []⟩ := by
        simpa [List.append_assoc] using h2
      rcases stepN_append_stack_nil h2' with ⟨n₁, n₂, u, v, r, hsum, rfl, hd₁, hd₂⟩
      exact ⟨n₁ + 1, n₂, u, v, r, by omega, rfl, .step (.eps ht) hd₁, hd₂⟩
    | @sym _ q' a restInput _ _ push ht =>
      have h2' : M.StepN n ⟨q', restInput, (push ++ γ₁) ++ γ₂⟩ ⟨p, [], []⟩ := by
        simpa [List.append_assoc] using h2
      rcases stepN_append_stack_nil h2' with ⟨n₁, n₂, u, v, r, hsum, rfl, hd₁, hd₂⟩
      exact ⟨n₁ + 1, n₂, a :: u, v, r, by omega, rfl, .step (.sym ht) hd₁, hd₂⟩

/-- Nonterminals of the standard triple CFG `pdaToCFG M`. -/
inductive PDANT (Q Γ : Type)
  /-- Fresh start nonterminal. -/
  | start
  /-- Triple nonterminal `[q, A, p]` deriving words emptying `[A]` from state `q` to `p`. -/
  | triple (q : Q) (A : Γ) (p : Q)
  deriving DecidableEq, Fintype

/-- Expand a pushed stack word `γ` starting at state `r` into all state-threaded triple-nonterminal
right-hand sides. -/
def expandStack {Q α Γ : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α] [DecidableEq Γ]
    (r : Q) : List Γ → Finset (Q × List (Symbol α (PDANT Q Γ)))
  | [] => {(r, [])}
  | B :: rest =>
      Finset.univ.biUnion fun mid ↦
        (expandStack mid rest).image fun x ↦ (x.1, .nonterminal (.triple r B mid) :: x.2)

section PdaToCFG

variable [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] [Fintype Γ] [DecidableEq Γ]

/-- Computable standard triple construction converting an empty-store PDA `M` to an equivalent
`FinCFG`. -/
def pdaToCFG (M : PDA Q α Γ) : FinCFG α (PDANT Q Γ) where
  initial := .start
  rules :=
    (Finset.univ : Finset Q).image (fun p ↦
      ⟨.start, [.nonterminal (.triple M.start M.bottom p)]⟩) ∪
    (Finset.univ : Finset Q).biUnion fun q ↦
      (Finset.univ : Finset Γ).biUnion fun A ↦
        (Finset.univ : Finset (Option α)).biUnion fun a? ↦
          (M.transition q a? A).biUnion fun tr ↦
            (expandStack (α := α) tr.1 tr.2).image fun x ↦
              ⟨.triple q A x.1, match a? with | none => x.2 | some a => .terminal a :: x.2⟩

private lemma mem_expandStack_derivesN (M : PDA Q α Γ) {N : ℕ}
    (hspec : ∀ (k : ℕ), k < N → ∀ (q p : Q) (B : Γ) (u : List α),
      (pdaToCFG M).DerivesN k [.nonterminal (.triple q B p)] (u.map .terminal) →
      Relation.ReflTransGen M.Step ⟨q, u, [B]⟩ ⟨p, [], []⟩)
    (γ : List Γ) (r p : Q) (syms : List (Symbol α (PDANT Q Γ)))
    (hmem : (p, syms) ∈ expandStack (α := α) r γ) (m : ℕ) (hm : m < N) (w : List α)
    (hder : (pdaToCFG M).DerivesN m syms (w.map .terminal)) :
    Relation.ReflTransGen M.Step ⟨r, w, γ⟩ ⟨p, [], []⟩ := by
  induction γ generalizing r syms m w with
  | nil =>
    simp only [expandStack, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hw := (ContextFreeGrammar.derives_map_terminal_iff
      (g := (pdaToCFG M).toCFG) (w := [])).1 hder.derives
    have hnil : w = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hw
    subst hnil
    exact .refl
  | cons B rest ih =>
    simp only [expandStack, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hmem
    rcases hmem with ⟨mid, ⟨p', syms'⟩, hrest, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have hsplit : (.nonterminal (.triple r B mid) :: syms') =
        [.nonterminal (.triple r B mid)] ++ syms' := rfl
    rw [hsplit] at hder
    rcases FinCFG.derivesN_append_split hder with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
    obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
    have hu := hspec n₁ (by omega) r mid B u hx
    have hv := ih mid syms' hrest n₂ (by omega) v hy
    have hu' : Relation.ReflTransGen M.Step ⟨r, u ++ v, B :: rest⟩ ⟨mid, v, rest⟩ := by
      simpa using reflTransGen_append_input_stack hu (v := v) (rest := rest)
    exact hu'.trans hv

private lemma exists_expandStack_stepN (M : PDA Q α Γ) {N : ℕ}
    (hcomp : ∀ (k : ℕ), k < N → ∀ (q p : Q) (B : Γ) (u : List α),
      M.StepN k ⟨q, u, [B]⟩ ⟨p, [], []⟩ → u ∈ (pdaToCFG M).langFrom (.triple q B p))
    (γ : List Γ) (r p : Q) (m : ℕ) (hm : m < N) (w : List α)
    (hstep : M.StepN m ⟨r, w, γ⟩ ⟨p, [], []⟩) :
    ∃ syms, (p, syms) ∈ expandStack (α := α) r γ ∧
      (pdaToCFG M).toCFG.Derives syms (w.map .terminal) := by
  induction γ generalizing r m w with
  | nil =>
    cases hstep with
    | refl => exact ⟨[], by simp [expandStack], .refl _⟩
    | step h1 _ => exact absurd h1 M.not_step_of_stack_nil
  | cons B rest ih =>
    have hsplit : B :: rest = [B] ++ rest := rfl
    rw [hsplit] at hstep
    rcases stepN_append_stack_nil hstep with ⟨n₁, n₂, u, v, mid, hsum, rfl, hd₁, hd₂⟩
    have hu := hcomp n₁ (by omega) r mid B u hd₁
    rcases ih mid n₂ (by omega) v hd₂ with ⟨syms', hmem', hder'⟩
    refine ⟨.nonterminal (.triple r B mid) :: syms', ?_, ?_⟩
    · simp only [expandStack, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨mid, (p, syms'), hmem', rfl⟩
    · have happ := ContextFreeGrammar.Derives.append hu hder'
      simpa only [List.singleton_append, List.map_append] using happ

/-- Exact characterization of triple nonterminals in `pdaToCFG M`. -/
theorem pdaToCFG_langFrom_triple (M : PDA Q α Γ) (q p : Q) (A : Γ) (w : List α) :
    w ∈ (pdaToCFG M).langFrom (.triple q A p) ↔
      Relation.ReflTransGen M.Step ⟨q, w, [A]⟩ ⟨p, [], []⟩ := by
  constructor
  · intro hw
    rcases FinCFG.derives_iff_exists_derivesN.1 hw with ⟨n, hn⟩
    clear hw
    revert q p A w
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q p A w hn
      rcases FinCFG.derivesN_nonterminal_elim hn with ⟨rfl, hEq⟩ | ⟨m, r, rfl, hr, hrin, hrest⟩
      · cases w <;> simp at hEq
      · simp only [pdaToCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at hr
        rcases hr with ⟨p₀, rfl⟩ | ⟨q', A', a?, ⟨r', push⟩, htr, ⟨p', syms⟩, hexp, rfl⟩
        · cases hrin
        · cases hrin
          cases a? with
          | none =>
            dsimp only at hrest hexp ⊢
            have hrun := mem_expandStack_derivesN M ih push r' p' syms hexp m (Nat.lt_succ_self m)
              w hrest
            exact .head (by simpa using Step.eps (input := w) (rest := []) htr) hrun
          | some a =>
            dsimp only at hrest hexp ⊢
            have hsplit : (.terminal a :: syms) = [.terminal a] ++ syms := rfl
            rw [hsplit] at hrest
            rcases FinCFG.derivesN_append_split hrest with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
            obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
            have hu := (ContextFreeGrammar.derives_map_terminal_iff
              (g := (pdaToCFG M).toCFG) (w := [a])).1 hx.derives
            have hua : u = [a] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hu
            subst hua
            have hrun := mem_expandStack_derivesN M ih push r' p' syms hexp n₂ (by omega) v hy
            exact .head (by simpa using Step.sym (input := v) (rest := []) htr) hrun
  · intro hrun
    rcases reflTransGen_iff_exists_stepN.1 hrun with ⟨n, hn⟩
    clear hrun
    revert q p A w
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q p A w hn
      cases hn with
      | @step m _ mid _ h1 h2 =>
        cases h1 with
        | @eps _ r' _ _ _ push htr =>
          have h2' : M.StepN m ⟨r', w, push⟩ ⟨p, [], []⟩ := by simpa using h2
          rcases exists_expandStack_stepN M ih push r' p m (Nat.lt_succ_self m) w h2' with
            ⟨syms, hexp, hder⟩
          have hr_mem : (⟨.triple q A p, syms⟩ :
              ContextFreeRule α (PDANT Q Γ)) ∈ (pdaToCFG M).rules := by
            simp only [pdaToCFG, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image]
            exact Or.inr ⟨q, A, none, (r', push), htr, (p, syms), hexp, rfl⟩
          exact (ContextFreeGrammar.derives_nonterminal_iff (g := (pdaToCFG M).toCFG)).2
            (Or.inr ⟨⟨.triple q A p, syms⟩, hr_mem, rfl, hder⟩)
        | @sym _ r' a restInput _ _ push htr =>
          have h2' : M.StepN m ⟨r', restInput, push⟩ ⟨p, [], []⟩ := by simpa using h2
          rcases exists_expandStack_stepN M ih push r' p m (Nat.lt_succ_self m) restInput h2' with
            ⟨syms, hexp, hder⟩
          have hr_mem : (⟨.triple q A p, .terminal a :: syms⟩ :
              ContextFreeRule α (PDANT Q Γ)) ∈ (pdaToCFG M).rules := by
            simp only [pdaToCFG, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image]
            exact Or.inr ⟨q, A, some a, (r', push), htr, (p, syms), hexp, rfl⟩
          refine (ContextFreeGrammar.derives_nonterminal_iff (g := (pdaToCFG M).toCFG)).2
            (Or.inr ⟨⟨.triple q A p, .terminal a :: syms⟩, hr_mem, rfl, ?_⟩)
          have happ := ContextFreeGrammar.Derives.append (.refl [.terminal a]) hder
          simpa only [List.singleton_append, List.map_cons] using happ

/-- The triple CFG `pdaToCFG M` generates the exact empty-store language of `M`. -/
theorem pdaToCFG_language (M : PDA Q α Γ) :
    (pdaToCFG M).toCFG.language = M.language := by
  ext w
  rw [FinCFG.mem_language_iff_mem_langFrom, M.mem_language_iff_reflTransGen]
  change (pdaToCFG M).toCFG.Derives [.nonterminal .start] (w.map .terminal) ↔ _
  rw [ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (hEq | ⟨r, hr, hrin, hder⟩)
    · cases w <;> simp at hEq
    · simp only [pdaToCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at hr
      rcases hr with ⟨p, rfl⟩ | ⟨q', A', a?, ⟨r', push⟩, _, ⟨p', syms⟩, _, rfl⟩
      · exact ⟨p, (pdaToCFG_langFrom_triple M M.start p M.bottom w).1 hder⟩
      · cases hrin
  · rintro ⟨p, hrun⟩
    have hr_mem : (⟨.start, [.nonterminal (.triple M.start M.bottom p)]⟩ :
        ContextFreeRule α (PDANT Q Γ)) ∈ (pdaToCFG M).rules := by
      simp only [pdaToCFG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨p, rfl⟩
    exact Or.inr ⟨_, hr_mem, rfl, (pdaToCFG_langFrom_triple M M.start p M.bottom w).2 hrun⟩

end PdaToCFG

end PDA

end Papers.arxiv_2608_24259
