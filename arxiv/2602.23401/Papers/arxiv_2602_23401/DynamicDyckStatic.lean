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
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann

import CslibFrontier.DataStructure.DisjointSet.Tarjan
import CslibFrontier.DataStructure.DisjointSet.UnionFind
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Algebraic Reduction and Static `O(k · n · α(n))` Solver for Bidirected `Dyck_k` Reachability

This module establishes the core algebraic and algorithmic ingredients underlying Theorem 4.2
(`thm:dyn-dyck`, `main.tex:550-571`) of Alpay & Sarioglu (`arXiv:2602.23401`):

- **`MergeClosure`**: the smallest equivalence relation on `V` closed under merging sources of
  identically labeled open-parenthesis edges targeting equivalent destinations.
- **`cfrQuery_dyck_iff_mergeClosure`**: exact equivalence between `cfrQuery G (dyckGrammar k)`
  and `MergeClosure` for every bidirected `Dyck_k` graph (`IsBidirectedDyck G`).
- **Bipartite-partition reduction (`bipartiteEndpts`, `bipartitePartition`,
  `mergeClosure_iff_of_bipartitePartition`)**: proves that `MergeClosure` depends solely on
  the undirected connected-component partition of the bipartite port graph `B_G` on
  `(k + 1) · n` vertices (`V ⊕ (V × Fin k)`).
- **Static `O(k · n · α(n))` solver (`mergeClosureFromPartition`,
  `mergeClosureFromPartition_correct`, `mergeClosureFromPartition_steps_le`)**: executes
  `Cslib.DataStructure.DisjointSet.UnionFind` (`tarjan_run_correct`) to compute a vertex-level
  component table `comp : Fin n → Fin n` supporting `O(1)` (`1`-step) queries.
- **`inverseAckermann_mul_le`**: proves `α((k + 1) · n) ≤ max (α(n)) (α(k + 1)) + 1`.
-/

namespace Papers.arxiv_2602_23401

open Cslib.DataStructure.DisjointSet

public section

/-! ### Inverse-Ackermann product bound -/

/-- Product growth bound for `Nat.inverseAckermann`: for all `a, b : ℕ`,
`α(a · b) ≤ max (α(a)) (α(b)) + 1`. In particular, for fixed `k`, `α((k + 1) · n) = O(α(n))`. -/
theorem inverseAckermann_mul_le (a b : ℕ) :
    Nat.inverseAckermann (a * b) ≤ max (Nat.inverseAckermann a) (Nat.inverseAckermann b) + 1 := by
  set r := max (Nat.inverseAckermann a) (Nat.inverseAckermann b)
  have hr1 : 1 ≤ r := le_trans (Nat.one_le_inverseAckermann a) (le_max_left _ _)
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have ha : Nat.log 2 a + 1 < Nat.ackermann r 1 :=
    lt_of_lt_of_le (Nat.log_add_one_lt_ackermann_inverseAckermann a)
      (Nat.ackermann_monotone_left 1 (le_max_left _ _))
  have hb : Nat.log 2 b + 1 < Nat.ackermann r 1 :=
    lt_of_lt_of_le (Nat.log_add_one_lt_ackermann_inverseAckermann b)
      (Nat.ackermann_monotone_left 1 (le_max_right _ _))
  have hlog : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_cases hb0 : b = 0
      · simp [hb0]
      · have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
        have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
        have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
          calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
                Nat.mul_lt_mul_of_lt_of_lt h1 h2
            _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; congr 1; omega
        have hle := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha0 hb0) hmul
        omega
  have hack1 : 2 * Nat.ackermann r 1 + 1 ≤ Nat.ackermann (r + 1) 1 := by
    rw [Nat.ackermann_succ, Function.iterate_succ_apply', Function.iterate_one]
    calc 2 * Nat.ackermann r 1 + 1 = Nat.ackermann 1 (Nat.ackermann r 1) :=
          (Nat.ackermann_one _).symm
      _ ≤ Nat.ackermann r (Nat.ackermann r 1) := Nat.ackermann_monotone_left _ hr1
  omega

/-! ### `MergeClosure` and exact equivalence with bidirected `Dyck_k` reachability -/

/-- Open-parenthesis edge `(u, v, i)` representing `u -L_i-> v` (paired with `v -M_i-> u` in a
bidirected `Dyck_k` graph). -/
abbrev OpenEdge (n k : ℕ) : Type := Fin n × Fin n × Fin k

/-- Equivalence closure under bidirected `Dyck_k` open-parenthesis merges: the smallest
equivalence relation on `V` such that `u₁ -L_i-> w₁`, `u₂ -L_i-> w₂`, and `w₁ ~ w₂` imply
`u₁ ~ u₂`. -/
inductive MergeClosure {V : Type*} {k : ℕ} (hasOpen : V → V → Fin k → Prop) : V → V → Prop
  | refl (u : V) : MergeClosure hasOpen u u
  | symm {u v : V} : MergeClosure hasOpen u v → MergeClosure hasOpen v u
  | trans {u v w : V} : MergeClosure hasOpen u v → MergeClosure hasOpen v w →
      MergeClosure hasOpen u w
  | merge {u₁ u₂ w₁ w₂ : V} (i : Fin k) :
      hasOpen u₁ w₁ i → hasOpen u₂ w₂ i → MergeClosure hasOpen w₁ w₂ →
      MergeClosure hasOpen u₁ u₂

private def flipDyck {k : ℕ} : DyckSymbol k → DyckSymbol k
  | .inl i => .inr i
  | .inr i => .inl i

private theorem flipDyck_open {k : ℕ} (i : Fin k) : flipDyck (openParen i) = closeParen i := rfl

private theorem flipDyck_close {k : ℕ} (i : Fin k) : flipDyck (closeParen i) = openParen i := rfl

private theorem reverse_path_bidirected {V : Type*} {k : ℕ}
    {G : LabeledDigraph V (DyckSymbol k)} (hbi : IsBidirectedDyck G) :
    ∀ {u v : V} (π : LabeledPath G u v),
      ∃ π' : LabeledPath G v u, π'.trace = (π.trace.map flipDyck).reverse
  | _, _, .nil u => ⟨.nil u, by simp⟩
  | u, _, .cons (v := w) (a := a) he rest => by
    obtain ⟨π', htr'⟩ := reverse_path_bidirected hbi rest
    have hrev : G.edgeLabel w u = some (flipDyck a) := by
      cases a with
      | inl i => exact ((isBidirectedDyck_iff G).mp hbi u w i).mp he
      | inr i => exact ((isBidirectedDyck_iff G).mp hbi w u i).mpr he
    refine ⟨π'.snoc hrev, ?_⟩
    simp [htr']

private theorem eq_of_derivesIn_zero {T : Type*} {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (h : DerivesIn g 0 u v) : u = v := by
  cases h
  rfl

private theorem dyck_derives_reverse_flip {k : ℕ} :
    ∀ (steps : ℕ) (w : List (DyckSymbol k)),
      DerivesIn (dyckGrammar k) steps [.nonterminal ()] (w.map .terminal) →
      (w.map flipDyck).reverse ∈ (dyckGrammar k).language
  | 0, w, hk => by
    exfalso
    have heq := eq_of_derivesIn_zero hk
    cases w <;> simp at heq
  | steps + 1, w, hk => by
    cases hk with
    | head hp hrest =>
      obtain ⟨r, hr_mem, -, hr_out⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      subst hr_out
      rcases (mem_dyckGrammar_rules_iff k r).mp hr_mem with rfl | rfl | ⟨i, rfl⟩
      · have hmap := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
        have hw : w = [] := List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
        subst hw
        rw [ContextFreeGrammar.mem_language_iff]
        exact ContextFreeGrammar.Produces.single (ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨⟨(), []⟩, (mem_dyckGrammar_rules_iff k _).mpr (Or.inl rfl), rfl, rfl⟩)
      · have hrest' : DerivesIn (dyckGrammar k) steps
            ([.nonterminal ()] ++ [.nonterminal ()]) (w.map .terminal) := hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        have hk₁ : k₁ < steps + 1 := by omega
        have hk₂ : k₂ < steps + 1 := by omega
        have ih₁ := dyck_derives_reverse_flip k₁ w₁ (hw₁ ▸ hs₁)
        have ih₂ := dyck_derives_reverse_flip k₂ w₂ (hw₂ ▸ hs₂)
        rw [ContextFreeGrammar.mem_language_iff] at ih₁ ih₂ ⊢
        simp only [List.map_append, List.reverse_append]
        have hprod : (dyckGrammar k).Produces [.nonterminal ()]
            ([.nonterminal ()] ++ [.nonterminal ()]) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr
            ⟨_, (mem_dyckGrammar_rules_iff k _).mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩
        exact hprod.trans_derives (ContextFreeGrammar.Derives.append ih₂ ih₁)
      · have hrest' : DerivesIn (dyckGrammar k) steps
            ([.terminal (openParen i)] ++ ([.nonterminal ()] ++ [.terminal (closeParen i)]))
            (w.map .terminal) := hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        have hs₁_eq : s₁ = [.terminal (openParen i)] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [openParen i])).mp hs₁.to_derives
        subst hs₁_eq
        obtain ⟨k₂₁, k₂₂, s₂₁, s₂₂, hkk₂, hs₂₁, hs₂₂, h212⟩ := DerivesIn.append_split hs₂
        have hs₂₂_eq : s₂₂ = [.terminal (closeParen i)] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [closeParen i])).mp hs₂₂.to_derives
        subst hs₂₂_eq
        rw [h212] at h12
        obtain ⟨w₁, w₂, hw_eq, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        have hw₁_eq : w₁ = [openParen i] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₁
        subst hw₁_eq
        obtain ⟨w_mid, w₃, hw₂_eq, hw_mid, hw₃⟩ := List.map_eq_append_iff.mp hw₂
        have hw₃_eq : w₃ = [closeParen i] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₃
        subst hw₃_eq hw₂_eq hw_eq
        have hkmid : k₂₁ < steps + 1 := by omega
        have ih := dyck_derives_reverse_flip k₂₁ w_mid (hw_mid ▸ hs₂₁)
        rw [ContextFreeGrammar.mem_language_iff] at ih ⊢
        have hmap : ((([openParen i] ++ (w_mid ++ [closeParen i])).map flipDyck).reverse).map
            (Symbol.terminal (N := (dyckGrammar k).NT)) =
            [.terminal (openParen i)] ++
              (((w_mid.map flipDyck).reverse).map .terminal ++ [.terminal (closeParen i)]) := by
          simp [flipDyck_open, flipDyck_close]
        rw [hmap]
        have hprod : (dyckGrammar k).Produces [.nonterminal ()]
            ([.terminal (openParen i)] ++ ([.nonterminal ()] ++ [.terminal (closeParen i)])) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr
            ⟨_, (mem_dyckGrammar_rules_iff k _).mpr (Or.inr (Or.inr ⟨i, rfl⟩)), rfl, rfl⟩
        exact hprod.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
          (ContextFreeGrammar.Derives.append ih (.refl _)))
termination_by steps => steps

private theorem dyck_derives_to_mergeClosure {V : Type*} {k : ℕ}
    {G : LabeledDigraph V (DyckSymbol k)} (hbi : IsBidirectedDyck G) :
    ∀ (steps : ℕ) (u v : V) (π : LabeledPath G u v),
      DerivesIn (dyckGrammar k) steps [.nonterminal ()] (π.trace.map .terminal) →
      MergeClosure (fun x y i ↦ G.edgeLabel x y = some (openParen i)) u v
  | 0, u, v, π, hk => by
    exfalso
    have heq := eq_of_derivesIn_zero hk
    cases htr : π.trace <;> simp [htr] at heq
  | steps + 1, u, v, π, hk => by
    cases hk with
    | head hp hrest =>
      obtain ⟨r, hr_mem, -, hr_out⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      subst hr_out
      rcases (mem_dyckGrammar_rules_iff k r).mp hr_mem with rfl | rfl | ⟨i, rfl⟩
      · have hmap := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
        have htr : π.trace = [] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
        obtain rfl := LabeledPath.eq_of_trace_nil π htr
        exact .refl u
      · have hrest' : DerivesIn (dyckGrammar k) steps
            ([.nonterminal ()] ++ [.nonterminal ()]) (π.trace.map .terminal) := hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        obtain ⟨w₁, w₂, htr, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        obtain ⟨m, π₁, π₂, htr₁, htr₂, -⟩ := LabeledPath.split_of_trace_append π htr
        have hk₁ : k₁ < steps + 1 := by omega
        have hk₂ : k₂ < steps + 1 := by omega
        have ih₁ := dyck_derives_to_mergeClosure hbi k₁ u m π₁ (htr₁.symm ▸ hw₁ ▸ hs₁)
        have ih₂ := dyck_derives_to_mergeClosure hbi k₂ m v π₂ (htr₂.symm ▸ hw₂ ▸ hs₂)
        exact .trans ih₁ ih₂
      · have hrest' : DerivesIn (dyckGrammar k) steps
            ([.terminal (openParen i)] ++ ([.nonterminal ()] ++ [.terminal (closeParen i)]))
            (π.trace.map .terminal) := hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        have hs₁_eq : s₁ = [.terminal (openParen i)] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [openParen i])).mp hs₁.to_derives
        subst hs₁_eq
        obtain ⟨k₂₁, k₂₂, s₂₁, s₂₂, hkk₂, hs₂₁, hs₂₂, h212⟩ := DerivesIn.append_split hs₂
        have hs₂₂_eq : s₂₂ = [.terminal (closeParen i)] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [closeParen i])).mp hs₂₂.to_derives
        subst hs₂₂_eq
        rw [h212] at h12
        obtain ⟨w₁, w₂, htr, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        have hw₁_eq : w₁ = [openParen i] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₁
        subst hw₁_eq
        obtain ⟨w_mid, w₃, hw₂_eq, hw_mid, hw₃⟩ := List.map_eq_append_iff.mp hw₂
        have hw₃_eq : w₃ = [closeParen i] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₃
        subst hw₃_eq hw₂_eq
        simp only [List.singleton_append] at htr
        obtain ⟨w₁, he₁, π₁, htr₁, -⟩ := LabeledPath.split_head_of_trace_cons π htr
        obtain ⟨w₂, ⟨π_mid, htr_mid, -⟩, he₂_close⟩ :=
          LabeledPath.split_last_of_trace_concat π₁ htr₁
        have he₂ : G.edgeLabel v w₂ = some (openParen i) :=
          ((isBidirectedDyck_iff G).mp hbi v w₂ i).mpr he₂_close
        have hkmid : k₂₁ < steps + 1 := by omega
        have ih := dyck_derives_to_mergeClosure hbi k₂₁ w₁ w₂ π_mid
          (htr_mid.symm ▸ hw_mid ▸ hs₂₁)
        exact .merge i he₁ he₂ ih
termination_by steps => steps

/-- **Exact algebraic characterization of bidirected `Dyck_k` reachability**: for any bidirected
`Dyck_k` graph `G`, `cfrQuery G (dyckGrammar k) u v` holds iff `u` and `v` are equivalent in
`MergeClosure` over the open-parenthesis edges of `G`. -/
theorem cfrQuery_dyck_iff_mergeClosure {V : Type*} {k : ℕ}
    {G : LabeledDigraph V (DyckSymbol k)} (hbi : IsBidirectedDyck G) (u v : V) :
    cfrQuery G (dyckGrammar k) u v ↔
      MergeClosure (fun x y i ↦ G.edgeLabel x y = some (openParen i)) u v := by
  rw [cfrQuery_iff_mem_nonterminalRel, mem_nonterminalRel_iff]
  have hlang_iff : ∀ w, w ∈ nonterminalLanguage (dyckGrammar k) (dyckGrammar k).initial ↔
      w ∈ (dyckGrammar k).language := fun w ↦ by
    rw [mem_nonterminalLanguage_iff, ContextFreeGrammar.mem_language_iff]
  constructor
  · rintro ⟨π, hlang⟩
    obtain ⟨steps, hsteps⟩ :=
      DerivesIn.of_derives ((ContextFreeGrammar.mem_language_iff _ _).mp ((hlang_iff _).mp hlang))
    exact dyck_derives_to_mergeClosure hbi steps u v π hsteps
  · intro hm
    induction hm with
    | refl x =>
      refine ⟨LabeledPath.nil x, (hlang_iff _).mpr ?_⟩
      rw [LabeledPath.trace_nil, ContextFreeGrammar.mem_language_iff]
      exact ContextFreeGrammar.Produces.single (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨(), []⟩, (mem_dyckGrammar_rules_iff k _).mpr (Or.inl rfl), rfl, rfl⟩)
    | symm _ ih =>
      obtain ⟨π, hlang⟩ := ih
      obtain ⟨π', htr'⟩ := reverse_path_bidirected hbi π
      obtain ⟨steps, hsteps⟩ :=
        DerivesIn.of_derives ((ContextFreeGrammar.mem_language_iff _ _).mp ((hlang_iff _).mp hlang))
      exact ⟨π', (hlang_iff _).mpr (htr' ▸ dyck_derives_reverse_flip steps π.trace hsteps)⟩
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨π₁, h₁⟩ := ih₁
      obtain ⟨π₂, h₂⟩ := ih₂
      refine ⟨π₁.append π₂, (hlang_iff _).mpr ?_⟩
      rw [LabeledPath.trace_append, ContextFreeGrammar.mem_language_iff, List.map_append]
      have h₁' := (ContextFreeGrammar.mem_language_iff _ _).mp ((hlang_iff _).mp h₁)
      have h₂' := (ContextFreeGrammar.mem_language_iff _ _).mp ((hlang_iff _).mp h₂)
      have hprod : (dyckGrammar k).Produces [.nonterminal ()]
          ([.nonterminal ()] ++ [.nonterminal ()]) :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨_, (mem_dyckGrammar_rules_iff k _).mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩
      exact hprod.trans_derives (ContextFreeGrammar.Derives.append h₁' h₂')
    | @merge u₁ u₂ w₁ w₂ i h₁ h₂ _ ih =>
      obtain ⟨π, hlang⟩ := ih
      have h₂_close : G.edgeLabel w₂ u₂ = some (closeParen i) :=
        ((isBidirectedDyck_iff G).mp hbi u₂ w₂ i).mp h₂
      refine ⟨(LabeledPath.cons h₁ π).snoc h₂_close, (hlang_iff _).mpr ?_⟩
      rw [LabeledPath.trace_snoc, LabeledPath.trace_cons, ContextFreeGrammar.mem_language_iff]
      have hlang' := (ContextFreeGrammar.mem_language_iff _ _).mp ((hlang_iff _).mp hlang)
      have hprod : (dyckGrammar k).Produces [.nonterminal ()]
          ([.terminal (openParen i)] ++ ([.nonterminal ()] ++ [.terminal (closeParen i)])) :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨_, (mem_dyckGrammar_rules_iff k _).mpr (Or.inr (Or.inr ⟨i, rfl⟩)), rfl, rfl⟩
      have hmap : ((openParen i :: π.trace) ++ [closeParen i]).map
          (Symbol.terminal (N := (dyckGrammar k).NT)) =
          [.terminal (openParen i)] ++ (π.trace.map .terminal ++ [.terminal (closeParen i)]) := by
        simp
      rw [hmap]
      exact hprod.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
        (ContextFreeGrammar.Derives.append hlang' (.refl _)))

/-! ### Bipartite port-graph encoding `B_G` on `(k + 1) · n` vertices -/

/-- Number of vertices in the bipartite port graph `B_G`: `n` left vertices (`0 .. n-1`) plus
`k · n` right port vertices (`n .. (k+1)·n - 1`). -/
@[expose] def bipartiteSize (n k : ℕ) : ℕ := (k + 1) * n

/-- Left vertex index `inl u` in `Fin ((k + 1) * n)`. -/
@[expose] def leftVertex {n k : ℕ} (u : Fin n) : Fin (bipartiteSize n k) :=
  ⟨u.1, by
    have hu := u.2
    unfold bipartiteSize
    have : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos k)
    omega⟩

/-- Right port vertex index `inr (v, i)` in `Fin ((k + 1) * n)`, encoding the incoming
`L_i`-port at vertex `v`. -/
@[expose] def rightPort {n k : ℕ} (v : Fin n) (i : Fin k) : Fin (bipartiteSize n k) :=
  ⟨(i.1 + 1) * n + v.1, by
    have hv := v.2
    have hi := i.2
    unfold bipartiteSize
    have hmul : (i.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n hi
    have : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega⟩

theorem leftVertex_injective {n k : ℕ} : Function.Injective (leftVertex (n := n) (k := k)) := by
  intro u v h
  exact Fin.ext (congrArg (Fin.val (n := bipartiteSize n k)) h)

theorem leftVertex_ne_rightPort {n k : ℕ} (u v : Fin n) (i : Fin k) :
    leftVertex u ≠ rightPort v i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [leftVertex, rightPort] at hv
  have h1 : n ≤ (i.1 + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  have hu := u.2
  omega

theorem rightPort_injective {n k : ℕ} {v₁ v₂ : Fin n} {i₁ i₂ : Fin k}
    (h : rightPort v₁ i₁ = rightPort v₂ i₂) : v₁ = v₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  dsimp only [rightPort] at hv
  have h1 := v₁.2
  have h2 := v₂.2
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  have hdiv : (i₁.1 + 1) = (i₂.1 + 1) := by
    have q1 : ((i₁.1 + 1) * n + v₁.1) / n = i₁.1 + 1 := by
      rw [Nat.mul_comm (i₁.1 + 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt h1, Nat.add_zero]
    have q2 : ((i₂.1 + 1) * n + v₂.1) / n = i₂.1 + 1 := by
      rw [Nat.mul_comm (i₂.1 + 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt h2, Nat.add_zero]
    rw [← q1, ← q2, hv]
  have hi : i₁ = i₂ := Fin.ext (by omega)
  subst hi
  exact ⟨Fin.ext (by omega), rfl⟩

/-- Every left vertex index is strictly smaller than every right port index. -/
theorem leftVertex_val_lt_rightPort_val {n k : ℕ} (u v : Fin n) (i : Fin k) :
    (leftVertex (n := n) (k := k) u).1 < (rightPort v i).1 := by
  dsimp only [leftVertex, rightPort]
  have hu := u.2
  have h1 : n ≤ (i.1 + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  omega

/-- Undirected endpoints of an open-parenthesis edge `(u, v, i)` in the bipartite port graph
`B_G`: connects `leftVertex u` to `rightPort v i`. -/
@[expose] def bipartiteEndpts {n k : ℕ} (e : OpenEdge n k) :
    Fin (bipartiteSize n k) × Fin (bipartiteSize n k) :=
  (leftVertex e.1, rightPort e.2.1 e.2.2)

@[simp]
theorem bipartiteEndpts_fst {n k : ℕ} (e : OpenEdge n k) :
    (bipartiteEndpts e).1 = leftVertex e.1 :=
  rfl

@[simp]
theorem bipartiteEndpts_snd {n k : ℕ} (e : OpenEdge n k) :
    (bipartiteEndpts e).2 = rightPort e.2.1 e.2.2 :=
  rfl

theorem bipartiteEndpts_injective {n k : ℕ} :
    Function.Injective (bipartiteEndpts (n := n) (k := k)) := by
  rintro ⟨u₁, v₁, i₁⟩ ⟨u₂, v₂, i₂⟩ h
  have h1 : leftVertex (n := n) (k := k) u₁ = leftVertex u₂ := congrArg Prod.fst h
  have h2 : rightPort (n := n) (k := k) v₁ i₁ = rightPort v₂ i₂ := congrArg Prod.snd h
  obtain rfl := leftVertex_injective h1
  obtain ⟨rfl, rfl⟩ := rightPort_injective h2
  rfl

/-- Exact connected-component partition of `B_G` induced by an open-edge relation `hasOpen`. -/
def IsBipartitePartition {n k : ℕ} (hasOpen : Fin n → Fin n → Fin k → Prop)
    (P : Partition (bipartiteSize n k)) : Prop :=
  ∀ x y : Fin (bipartiteSize n k),
    P.rel x y = true ↔
      Relation.EqvGen
        (fun a b ↦ ∃ u v i, hasOpen u v i ∧ a = leftVertex u ∧ b = rightPort v i) x y

/-- Semantic characterization of `IsBipartitePartition`. -/
theorem isBipartitePartition_iff {n k : ℕ} (hasOpen : Fin n → Fin n → Fin k → Prop)
    (P : Partition (bipartiteSize n k)) :
    IsBipartitePartition hasOpen P ↔
      ∀ x y : Fin (bipartiteSize n k),
        P.rel x y = true ↔
          Relation.EqvGen
            (fun a b ↦ ∃ u v i, hasOpen u v i ∧ a = leftVertex u ∧ b = rightPort v i) x y :=
  Iff.rfl

/-- Partition-only merge closure `PortMerge P`: the smallest equivalence relation on `Fin n`
containing the left-vertex restriction of `P` and closed under merging `u₁ ~ u₂` whenever
`w₁ ~ w₂` and `leftVertex u₁ ~_P rightPort w₁ i`, `leftVertex u₂ ~_P rightPort w₂ i`. -/
inductive PortMerge {n k : ℕ} (P : Partition (bipartiteSize n k)) : Fin n → Fin n → Prop
  | base {u v : Fin n} : P.rel (leftVertex u) (leftVertex v) = true → PortMerge P u v
  | symm {u v : Fin n} : PortMerge P u v → PortMerge P v u
  | trans {u v w : Fin n} : PortMerge P u v → PortMerge P v w → PortMerge P u w
  | merge {u₁ u₂ w₁ w₂ : Fin n} (i : Fin k) :
      P.rel (leftVertex u₁) (rightPort w₁ i) = true →
      P.rel (leftVertex u₂) (rightPort w₂ i) = true →
      PortMerge P w₁ w₂ → PortMerge P u₁ u₂

/-- **Bipartite-partition equivalence theorem**: if `P` is the connected-component partition of
the bipartite port graph `B_G`, then `MergeClosure hasOpen` coincides identically with
`PortMerge P`. In particular, any spanning forest of `B_G` induces the exact same `Dyck_k`
reachability relation. -/
theorem mergeClosure_iff_portMerge {n k : ℕ} {hasOpen : Fin n → Fin n → Fin k → Prop}
    {P : Partition (bipartiteSize n k)} (hP : IsBipartitePartition hasOpen P) (a b : Fin n) :
    MergeClosure hasOpen a b ↔ PortMerge P a b := by
  -- Helper relation `R` on `Fin (bipartiteSize n k)` lifting `MergeClosure hasOpen`.
  let R : Fin (bipartiteSize n k) → Fin (bipartiteSize n k) → Prop := fun x y ↦
    (∃ u v, x = leftVertex u ∧ y = leftVertex v ∧ MergeClosure hasOpen u v) ∨
    (∃ u w i u', x = leftVertex u ∧ y = rightPort w i ∧ hasOpen u' w i ∧
      MergeClosure hasOpen u u') ∨
    (∃ w i v u', x = rightPort w i ∧ y = leftVertex v ∧ hasOpen u' w i ∧
      MergeClosure hasOpen u' v) ∨
    (x = y ∧ ∃ w i, x = rightPort w i) ∨
    (∃ w₁ i₁ w₂ i₂ u₁ u₂, x = rightPort w₁ i₁ ∧ y = rightPort w₂ i₂ ∧
      hasOpen u₁ w₁ i₁ ∧ hasOpen u₂ w₂ i₂ ∧ MergeClosure hasOpen u₁ u₂)
  have hcover : ∀ x : Fin (bipartiteSize n k),
      (∃ u, x = leftVertex u) ∨ (∃ w i, x = rightPort w i) := by
    intro x
    by_cases hlt : x.1 < n
    · exact Or.inl ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
    · have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        have hx : x.1 < (k + 1) * n := x.2
        have hm0 : (k + 1) * n = 0 := by rw [hn0, Nat.mul_zero]
        omega
      have hxlt : x.1 < (k + 1) * n := x.2
      have hq_pos : 1 ≤ x.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
      have hq_lt : x.1 / n < k + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hxlt
      refine Or.inr ⟨⟨x.1 % n, Nat.mod_lt x.1 hn⟩, ⟨x.1 / n - 1, by omega⟩, Fin.ext ?_⟩
      dsimp only [rightPort]
      have hdiv_mod := Nat.div_add_mod x.1 n
      have hmul : (x.1 / n - 1 + 1) * n = n * (x.1 / n) := by
        rw [Nat.sub_add_cancel hq_pos, Nat.mul_comm]
      omega
  have hR_refl : ∀ x, R x x := by
    intro x
    rcases hcover x with ⟨u, rfl⟩ | ⟨w, i, rfl⟩
    · exact Or.inl ⟨u, u, rfl, rfl, .refl u⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, w, i, rfl⟩)))
  have hR_symm : ∀ {x y}, R x y → R y x := by
    rintro x y (⟨u, v, rfl, rfl, hm⟩ | ⟨u, w, i, u', rfl, rfl, ho, hm⟩ |
      ⟨w, i, v, u', rfl, rfl, ho, hm⟩ | ⟨rfl, w, i, rfl⟩ |
      ⟨w₁, i₁, w₂, i₂, u₁, u₂, rfl, rfl, h1, h2, hm⟩)
    · exact Or.inl ⟨v, u, rfl, rfl, .symm hm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨w, i, u, u', rfl, rfl, ho, .symm hm⟩))
    · exact Or.inr (Or.inl ⟨v, w, i, u', rfl, rfl, ho, .symm hm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, w, i, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w₂, i₂, w₁, i₁, u₂, u₁, rfl, rfl, h2, h1, .symm hm⟩)))
  have hR_trans : ∀ {x y z}, R x y → R y z → R x z := by
    intro x y z hxy hyz
    rcases hxy with ⟨u, v, rfl, rfl, hm1⟩ | ⟨u, w, i, u', rfl, rfl, ho1, hm1⟩ |
      ⟨w, i, v, u', rfl, rfl, ho1, hm1⟩ | ⟨rfl, w, i, rfl⟩ |
      ⟨w₁, i₁, w₂, i₂, u₁, u₂, rfl, rfl, h1, h2, hm1⟩
    · rcases hyz with ⟨v', z', hv, rfl, hm2⟩ | ⟨v', w, i, u', hv, rfl, ho2, hm2⟩ |
        ⟨w, i, z', _, hv, _, _, _⟩ | ⟨_, w, i, hv⟩ | ⟨w₁, i₁, _, _, _, _, hv, _, _, _, _⟩
      · obtain rfl := leftVertex_injective hv
        exact Or.inl ⟨u, z', rfl, rfl, .trans hm1 hm2⟩
      · obtain rfl := leftVertex_injective hv
        exact Or.inr (Or.inl ⟨u, w, i, u', rfl, rfl, ho2, .trans hm1 hm2⟩)
      · exact absurd hv (leftVertex_ne_rightPort v w i)
      · exact absurd hv (leftVertex_ne_rightPort v w i)
      · exact absurd hv (leftVertex_ne_rightPort v w₁ i₁)
    · rcases hyz with ⟨v', _, hv, _, _⟩ | ⟨v', _, _, _, hv, _, _, _⟩ |
        ⟨w', i', z', u'', hw, rfl, ho2, hm2⟩ | ⟨rfl, _, _, _⟩ |
        ⟨w', i', w₂, i₂, u₁', u₂', hw, rfl, ho2, ho3, hm2⟩
      · exact absurd hv.symm (leftVertex_ne_rightPort v' w i)
      · exact absurd hv.symm (leftVertex_ne_rightPort v' w i)
      · obtain ⟨rfl, rfl⟩ := rightPort_injective hw
        exact Or.inl ⟨u, z', rfl, rfl,
          .trans hm1 (.trans (.merge i ho1 ho2 (.refl w)) hm2)⟩
      · exact Or.inr (Or.inl ⟨u, w, i, u', rfl, rfl, ho1, hm1⟩)
      · obtain ⟨rfl, rfl⟩ := rightPort_injective hw
        exact Or.inr (Or.inl ⟨u, w₂, i₂, u₂', rfl, rfl, ho3,
          .trans hm1 (.trans (.merge i ho1 ho2 (.refl w)) hm2)⟩)
    · rcases hyz with ⟨v', z', hv, rfl, hm2⟩ | ⟨v', w₂, i₂, u'', hv, rfl, ho2, hm2⟩ |
        ⟨w₂, i₂, _, _, hv, _, _, _⟩ | ⟨_, w₂, i₂, hv⟩ | ⟨w₂, i₂, _, _, _, _, hv, _, _, _, _⟩
      · obtain rfl := leftVertex_injective hv
        exact Or.inr (Or.inr (Or.inl ⟨w, i, z', u', rfl, rfl, ho1, .trans hm1 hm2⟩))
      · obtain rfl := leftVertex_injective hv
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨w, i, w₂, i₂, u', u'', rfl, rfl, ho1, ho2, .trans hm1 hm2⟩)))
      · exact absurd hv (leftVertex_ne_rightPort v w₂ i₂)
      · exact absurd hv (leftVertex_ne_rightPort v w₂ i₂)
      · exact absurd hv (leftVertex_ne_rightPort v w₂ i₂)
    · exact hyz
    · rcases hyz with ⟨v', _, hv, _, _⟩ | ⟨v', _, _, _, hv, _, _, _⟩ |
        ⟨w', i', z', u'', hw, rfl, ho2, hm2⟩ | ⟨rfl, _, _, _⟩ |
        ⟨w', i', w₃, i₃, u₁', u₃', hw, rfl, ho2, ho3, hm2⟩
      · exact absurd hv.symm (leftVertex_ne_rightPort v' w₂ i₂)
      · exact absurd hv.symm (leftVertex_ne_rightPort v' w₂ i₂)
      · obtain ⟨rfl, rfl⟩ := rightPort_injective hw
        exact Or.inr (Or.inr (Or.inl ⟨w₁, i₁, z', u₁, rfl, rfl, h1,
          .trans hm1 (.trans (.merge i₂ h2 ho2 (.refl w₂)) hm2)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w₁, i₁, w₂, i₂, u₁, u₂, rfl, rfl, h1, h2, hm1⟩)))
      · obtain ⟨rfl, rfl⟩ := rightPort_injective hw
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w₁, i₁, w₃, i₃, u₁, u₃', rfl, rfl, h1, ho3,
          .trans hm1 (.trans (.merge i₂ h2 ho2 (.refl w₂)) hm2)⟩)))
  have hP_to_R : ∀ x y, P.rel x y = true → R x y := by
    intro x y hrel
    have heqv := (hP x y).mp hrel
    clear hrel
    induction heqv with
    | rel a b hab =>
      rcases hab with ⟨u, v, i, ho, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨u, v, i, u, rfl, rfl, ho, .refl u⟩)
    | refl a => exact hR_refl a
    | symm _ _ _ ih => exact hR_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact hR_trans ih1 ih2
  constructor
  · intro hm
    induction hm with
    | refl u => exact .base (P.rel_refl (leftVertex u))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | @merge u₁ u₂ w₁ w₂ i h1 h2 _ ih =>
      have hp1 : P.rel (leftVertex u₁) (rightPort w₁ i) = true :=
        (hP _ _).mpr (.rel _ _ ⟨u₁, w₁, i, h1, rfl, rfl⟩)
      have hp2 : P.rel (leftVertex u₂) (rightPort w₂ i) = true :=
        (hP _ _).mpr (.rel _ _ ⟨u₂, w₂, i, h2, rfl, rfl⟩)
      exact .merge i hp1 hp2 ih
  · intro hpm
    induction hpm with
    | @base u v hrel =>
      rcases hP_to_R _ _ hrel with
        ⟨u', v', hu, hv, hm⟩ | ⟨_, w, i, _, _, hv, _, _⟩ | ⟨w, i, _, _, hu, _, _, _⟩ |
        ⟨_, w, i, hu⟩ | ⟨w, i, _, _, _, _, hu, _, _, _, _⟩
      · obtain rfl := leftVertex_injective hu
        obtain rfl := leftVertex_injective hv
        exact hm
      · exact absurd hv (leftVertex_ne_rightPort v w i)
      · exact absurd hu (leftVertex_ne_rightPort u w i)
      · exact absurd hu (leftVertex_ne_rightPort u w i)
      · exact absurd hu (leftVertex_ne_rightPort u w i)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | @merge u₁ u₂ w₁ w₂ i hp1 hp2 _ ih =>
      have hex : ∀ u w, P.rel (leftVertex u) (rightPort w i) = true →
          ∃ u', hasOpen u' w i ∧ MergeClosure hasOpen u u' := by
        intro u w hrel
        rcases hP_to_R _ _ hrel with
          ⟨_, v', _, hv, _⟩ | ⟨u', w', i', u'', hu, hw, ho, hm⟩ |
          ⟨w', i', _, _, hu, _, _, _⟩ | ⟨_, w', i', hu⟩ | ⟨w', i', _, _, _, _, hu, _, _, _, _⟩
        · exact absurd hv.symm (leftVertex_ne_rightPort v' w i)
        · obtain rfl := leftVertex_injective hu
          obtain ⟨rfl, rfl⟩ := rightPort_injective hw
          exact ⟨u'', ho, hm⟩
        · exact absurd hu (leftVertex_ne_rightPort u w' i')
        · exact absurd hu (leftVertex_ne_rightPort u w' i')
        · exact absurd hu (leftVertex_ne_rightPort u w' i')
      obtain ⟨u₁', ho1, hm1⟩ := hex u₁ w₁ hp1
      obtain ⟨u₂', ho2, hm2⟩ := hex u₂ w₂ hp2
      exact .trans hm1 (.trans (.merge i ho1 ho2 ih) (.symm hm2))

/-! ### Static `O(k · n · α(n))` `PortMerge` solver via `UnionFind` -/

/-- For a vertex-level partition `P_B` of `B_G`, compute a table `compRep : Fin _ → Option (Fin n)`
storing one vertex `u` with `compB (leftVertex u) = c`, if any exists. -/
private def buildCompRep {n k : ℕ} (compB : Fin (bipartiteSize n k) → Fin (bipartiteSize n k)) :
    Fin (bipartiteSize n k) → Option (Fin n) :=
  (List.finRange n).foldl
    (fun tbl u c ↦ if c = compB (leftVertex u) then some u else tbl c)
    (fun _ ↦ none)

private theorem buildCompRep_spec {n k : ℕ}
    (compB : Fin (bipartiteSize n k) → Fin (bipartiteSize n k))
    (c : Fin (bipartiteSize n k)) :
    (∀ u, buildCompRep compB c = some u → compB (leftVertex u) = c) ∧
    (buildCompRep compB c = none → ∀ u : Fin n, compB (leftVertex u) ≠ c) := by
  suffices h : ∀ (l : List (Fin n)) (tbl : Fin (bipartiteSize n k) → Option (Fin n)),
      (∀ u, tbl c = some u → compB (leftVertex u) = c) →
      let tbl' := l.foldl
        (fun t u x ↦ if x = compB (leftVertex u) then some u else t x) tbl
      (∀ u, tbl' c = some u → compB (leftVertex u) = c) ∧
      (tbl' c = none → tbl c = none ∧ ∀ u ∈ l, compB (leftVertex u) ≠ c) by
    have h0 := h (List.finRange n) (fun _ ↦ none) (fun _ h ↦ by cases h)
    exact ⟨h0.1, fun hnone u ↦ (h0.2 hnone).2 u (List.mem_finRange u)⟩
  intro l
  induction l with
  | nil =>
    intro tbl htbl
    exact ⟨htbl, fun hn ↦ ⟨hn, fun _ h ↦ by cases h⟩⟩
  | cons a rest ih =>
    intro tbl htbl
    set tbl1 : Fin (bipartiteSize n k) → Option (Fin n) :=
      fun x ↦ if x = compB (leftVertex a) then some a else tbl x
    have htbl1 : ∀ u, tbl1 c = some u → compB (leftVertex u) = c := by
      intro u hu
      dsimp only [tbl1] at hu
      split_ifs at hu with hca
      · have := Option.some.inj hu; subst this; exact hca.symm
      · exact htbl u hu
    obtain ⟨h1, h2⟩ := ih tbl1 htbl1
    refine ⟨h1, fun hn ↦ ?_⟩
    obtain ⟨hn1, hrest⟩ := h2 hn
    dsimp only [tbl1] at hn1
    by_cases hca : c = compB (leftVertex a)
    · simp [hca] at hn1
    · simp only [hca, ↓reduceIte] at hn1
      refine ⟨hn1, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hr
      · exact fun heq ↦ hca heq.symm
      · exact hrest u hr

private def ufRoot {n : ℕ} (s : UnionFind.State n) (x : Fin n) : Fin n :=
  ⟨s.uf.rootD x.1,
    Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr (Nat.lt_of_lt_of_eq x.2 s.size_eq.symm))
      s.size_eq⟩

private theorem ufRoot_val {n : ℕ} (s : UnionFind.State n) (x : Fin n) :
    (ufRoot s x).1 = s.uf.rootD x.1 := rfl

/-- Worklist state for computing `PortMerge P_B` on `Fin n` in `O((k + 1) · n · α(n))` steps
using `Cslib.DataStructure.DisjointSet.UnionFind` (`tarjanUniformAmortized`). -/
private structure MergeLoopState (n k : ℕ) where
  part : Partition n
  ufState : UnionFind.State n
  inRep : Fin n → Fin k → Option (Fin n)
  queue : List (Fin n × Fin n)
  ufSteps : ℕ
  auxSteps : ℕ
  ufOps : ℕ

private def mergeStep {n k : ℕ} (st : MergeLoopState n k) : MergeLoopState n k :=
  match st.queue with
  | [] => st
  | (x, y) :: qrest =>
    let r₁ : Fin n := ufRoot st.ufState x
    let r₂ : Fin n := ufRoot st.ufState y
    let res := UnionFind.step st.ufState (.union x y)
    let part' := st.part.merge x y
    if res.answer then
      let r : Fin n := ufRoot res.state x
      let newPairs : List (Fin n × Fin n) :=
        (List.finRange k).filterMap fun i ↦
          match st.inRep r₁ i, st.inRep r₂ i with
          | some u₁, some u₂ => some (u₁, u₂)
          | _, _ => none
      let newRow : Fin k → Option (Fin n) := fun i ↦
        match st.inRep r₁ i, st.inRep r₂ i with
        | some u₁, _ => some u₁
        | none, some u₂ => some u₂
        | none, none => none
      { part := part'
        ufState := res.state
        inRep := fun v i ↦ if v = r then newRow i else st.inRep v i
        queue := qrest ++ newPairs
        ufSteps := st.ufSteps + res.trace
        auxSteps := st.auxSteps + k + 1
        ufOps := st.ufOps + 1 }
    else
      { st with
        part := part'
        ufState := res.state
        queue := qrest
        ufSteps := st.ufSteps + res.trace
        auxSteps := st.auxSteps + 1
        ufOps := st.ufOps + 1 }

private def mergeLoop {n k : ℕ} : ℕ → MergeLoopState n k → MergeLoopState n k
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else mergeLoop fuel (mergeStep st)

private def mergeInitState {n k : ℕ}
    (compB : Fin (bipartiteSize n k) → Fin (bipartiteSize n k)) : MergeLoopState n k :=
  let compRep := buildCompRep compB
  let initPairs : List (Fin n × Fin n) :=
    (List.finRange n).filterMap fun u ↦
      match compRep (compB (leftVertex u)) with
      | some u₀ => some (u₀, u)
      | none => none
  { part := Partition.discrete n
    ufState := UnionFind.init n
    inRep := fun w i ↦ compRep (compB (rightPort w i))
    queue := initPairs
    ufSteps := 0
    auxSteps := (k + 2) * n
    ufOps := 0 }

/-- Static `O(k · n · α(n))` `PortMerge` solver: given a component table `compB` for the
bipartite port graph `B_G`, computes the vertex-level component table `comp : Fin n → Fin n`
(supporting `1`-step queries `comp u == comp v`) together with its exact elementary step count. -/
def mergeClosureFromComp {n k : ℕ}
    (compB : Fin (bipartiteSize n k) → Fin (bipartiteSize n k)) : (Fin n → Fin n) × ℕ :=
  let st0 := mergeInitState compB
  let stf := mergeLoop ((k + 1) * n) st0
  let comp : Fin n → Fin n := fun v ↦ ufRoot stf.ufState v
  (comp, stf.ufSteps + stf.auxSteps + n)

/-- Exact representation of a `Partition N` by a canonical component-ID function `Fin N → Fin N`. -/
def CompRepresents {N : ℕ} (P : Partition N) (comp : Fin N → Fin N) : Prop :=
  ∀ x y : Fin N, P.rel x y = true ↔ comp x = comp y

/-- Semantic characterization of `CompRepresents`. -/
theorem compRepresents_iff {N : ℕ} (P : Partition N) (comp : Fin N → Fin N) :
    CompRepresents P comp ↔ ∀ x y : Fin N, P.rel x y = true ↔ comp x = comp y :=
  Iff.rfl

private def mergeEqv {n k : ℕ} (st : MergeLoopState n k) : Fin n → Fin n → Prop :=
  Relation.EqvGen fun a b ↦ st.part.rel a b = true ∨ (a, b) ∈ st.queue

private theorem rep_rootD_eq_iff {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x y : Fin n) :
    p.rel x y = true ↔ s.uf.rootD x.1 = s.uf.rootD y.1 := by
  rw [hr.rel_iff_equiv]
  rfl

private theorem rep_rootD_rel_self {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x : Fin n) :
    p.rel x (ufRoot s x) = true := by
  rw [rep_rootD_eq_iff hr, ufRoot_val]
  exact (@Batteries.UnionFind.rootD_rootD s.uf x.1).symm

private theorem step_union_rootD {n : ℕ} (s : UnionFind.State n) (x y : Fin n) (i : ℕ) :
    (UnionFind.step s (.union x y)).state.uf.rootD i =
      if s.uf.rootD i = s.uf.rootD x.1 ∨ s.uf.rootD i = s.uf.rootD y.1 then
        (UnionFind.step s (.union x y)).state.uf.rootD x.1
      else
        s.uf.rootD i := by
  unfold UnionFind.step
  dsimp only
  set x' : Fin s.uf.size := ⟨x.1, by rw [s.size_eq]; exact x.2⟩
  set c₁ := UnionFind.compressWithSteps s.uf x'
  have hsz₁ : c₁.1.size = n := (UnionFind.compressWithSteps_size s.uf x').trans s.size_eq
  set y' : Fin c₁.1.size := ⟨y.1, by rw [hsz₁]; exact y.2⟩
  set c₂ := UnionFind.compressWithSteps c₁.1 y'
  have hrc₁ : ∀ j, c₁.1.rootD j = s.uf.rootD j := UnionFind.rootD_compressWithSteps s.uf x'
  have hrc₂ : ∀ j, c₂.1.rootD j = s.uf.rootD j := fun j ↦
    (UnionFind.rootD_compressWithSteps c₁.1 y' j).trans (hrc₁ j)
  have hr₁ : c₁.2.1.1 = s.uf.rootD x.1 := by
    have := UnionFind.compressWithSteps_eq s.uf x'
    exact congrArg (fun t ↦ t.2.1.1) this
  have hr₂ : c₂.2.1.1 = s.uf.rootD y.1 := by
    have := UnionFind.compressWithSteps_eq c₁.1 y'
    exact (congrArg (fun t ↦ t.2.1.1) this).trans (hrc₁ y.1)
  have hxroot : c₂.1.parent c₁.2.1.1 = c₁.2.1.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hrc₂, hr₁, Batteries.UnionFind.rootD_rootD]
  have hyroot : c₂.1.parent c₂.2.1.1 = c₂.2.1.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hrc₂, hr₂, Batteries.UnionFind.rootD_rootD]
  obtain ⟨r, -, hlink⟩ := Batteries.UnionFind.root_link (self := c₂.1)
    (x := ⟨c₁.2.1.1, by rw [UnionFind.compressWithSteps_size c₁.1 y',
      UnionFind.compressWithSteps_size s.uf x']; exact c₁.2.1.2⟩)
    (y := ⟨c₂.2.1.1, by rw [UnionFind.compressWithSteps_size c₁.1 y']; exact c₂.2.1.2⟩)
    hxroot hyroot
  have hlink_i := hlink i
  have hlink_x :
      (c₂.1.link
        ⟨c₁.2.1.1, by rw [UnionFind.compressWithSteps_size c₁.1 y',
          UnionFind.compressWithSteps_size s.uf x']; exact c₁.2.1.2⟩
        ⟨c₂.2.1.1, by rw [UnionFind.compressWithSteps_size c₁.1 y']; exact c₂.2.1.2⟩
        hyroot).rootD x.1 = r.1 := by
    rw [hlink x.1]
    have hcond : c₂.1.rootD x.1 = c₁.2.1.1 ∨ c₂.1.rootD x.1 = c₂.2.1.1 :=
      Or.inl ((hrc₂ x.1).trans hr₁.symm)
    simp only [hcond, ↓reduceIte]
  rw [hlink_i]
  change (if c₂.1.rootD i = c₁.2.1.1 ∨ c₂.1.rootD i = c₂.2.1.1 then r.1 else c₂.1.rootD i) =
    if s.uf.rootD i = s.uf.rootD x.1 ∨ s.uf.rootD i = s.uf.rootD y.1 then
      (c₂.1.link _ _ hyroot).rootD x.1
    else s.uf.rootD i
  rw [hlink_x]
  simp only [hrc₂, hr₁, hr₂]

private structure MergeLoopInv {n k : ℕ} (P_B : Partition (bipartiteSize n k))
    (st : MergeLoopState n k) : Prop where
  rep : UnionFind.Rep st.part st.ufState
  sound_part : ∀ x y : Fin n, st.part.rel x y = true → PortMerge P_B x y
  sound_queue : ∀ p ∈ st.queue, PortMerge P_B p.1 p.2
  inRep_sound : ∀ (v : Fin n) (i : Fin k) (u : Fin n),
    st.inRep v i = some u →
    ∃ w : Fin n, st.part.rel w v = true ∧ P_B.rel (leftVertex u) (rightPort w i) = true
  inRep_complete : ∀ (w : Fin n) (i : Fin k) (u' : Fin n),
    P_B.rel (leftVertex u') (rightPort w i) = true →
    ∃ u : Fin n, st.inRep (ufRoot st.ufState w) i = some u ∧ mergeEqv st u u'
  base_cov : ∀ u v : Fin n, P_B.rel (leftVertex u) (leftVertex v) = true → mergeEqv st u v
  pot_bound : st.ufSteps + UnionFind.tarjanPotential n st.part st.ufState ≤
    st.ufOps * (5 * Nat.inverseAckermann n + 2)
  queue_budget : st.ufOps + st.queue.length + k * st.part.numComponents ≤ (k + 1) * n
  aux_bound : st.auxSteps + k * st.part.numComponents ≤ (2 * k + 2) * n + st.ufOps

private theorem mergeStep_preserves {n k : ℕ} {P_B : Partition (bipartiteSize n k)}
    {st : MergeLoopState n k} (hinv : MergeLoopInv P_B st) (hne : st.queue.isEmpty = false) :
    MergeLoopInv P_B (mergeStep st) ∧ (mergeStep st).ufOps = st.ufOps + 1 := by
  cases hq : st.queue with
  | nil => simp [hq] at hne
  | cons hd qrest =>
    rcases hd with ⟨x, y⟩
    unfold mergeStep
    rw [hq]
    dsimp only
    have hxy_pm : PortMerge P_B x y :=
      hinv.sound_queue (x, y) (by rw [hq]; exact List.mem_cons_self)
    set r₁ : Fin n := ufRoot st.ufState x
    set r₂ : Fin n := ufRoot st.ufState y
    set res := UnionFind.step st.ufState (.union x y)
    have hrep0 : (UnionFind.impl n).rep st.part st.ufState := by
      rw [UnionFind.impl_rep]; exact hinv.rep
    have hexec : UnionFind.Exec n st.ufState (.union x y) res.answer res.state res.trace := rfl
    obtain ⟨p', hstep, hrep'_raw, hpot_step⟩ :=
      (UnionFind.tarjanUniformAmortized n).step hrep0 trivial hexec
    have hstep_eq : (p', res.answer) = (st.part.merge x y, !st.part.rel x y) :=
      ((spec n).step_iff_stepFn st.part (.union x y) p' res.answer).mp hstep
    have hp'_eq : p' = st.part.merge x y := congrArg Prod.fst hstep_eq
    have hout_eq : res.answer = !st.part.rel x y := congrArg Prod.snd hstep_eq
    have hrep' : UnionFind.Rep (st.part.merge x y) res.state := by
      rw [UnionFind.impl_rep] at hrep'_raw
      exact hp'_eq ▸ hrep'_raw
    have hpot_step' :
        res.trace + UnionFind.tarjanPotential n (st.part.merge x y) res.state ≤
          UnionFind.tarjanPotential n st.part st.ufState + (5 * Nat.inverseAckermann n + 2) := by
      rw [← hp'_eq]
      dsimp only [id] at hpot_step
      omega
    have hpart_sound : ∀ a b : Fin n, (st.part.merge x y).rel a b = true → PortMerge P_B a b := by
      intro a b hab
      rcases Partition.rel_merge_eq_true.mp hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinv.sound_part a b h
      · exact .trans (hinv.sound_part a x h1) (.trans hxy_pm (hinv.sound_part y b h2))
      · exact .trans (hinv.sound_part a y h1) (.trans (.symm hxy_pm) (hinv.sound_part x b h2))
    have hq_len : st.queue.length = qrest.length + 1 := by rw [hq, List.length_cons]
    have hpot_fin :
        st.ufSteps + res.trace + UnionFind.tarjanPotential n (st.part.merge x y) res.state ≤
          (st.ufOps + 1) * (5 * Nat.inverseAckermann n + 2) := by
      have h1 := hinv.pot_bound
      rw [Nat.add_mul, Nat.one_mul]
      omega
    split_ifs with hout
    · have hnotrel : st.part.rel x y = false := by
        rw [hout_eq] at hout; cases h : st.part.rel x y <;> simp_all
      have hnum : (st.part.merge x y).numComponents + 1 = st.part.numComponents :=
        Partition.numComponents_merge_of_not_rel hnotrel
      set r : Fin n := ufRoot res.state x
      set newPairs : List (Fin n × Fin n) :=
        (List.finRange k).filterMap fun i ↦
          match st.inRep r₁ i, st.inRep r₂ i with
          | some u₁, some u₂ => some (u₁, u₂)
          | _, _ => none
      set newRow : Fin k → Option (Fin n) := fun i ↦
        match st.inRep r₁ i, st.inRep r₂ i with
        | some u₁, _ => some u₁
        | none, some u₂ => some u₂
        | none, none => none
      set st' : MergeLoopState n k :=
        { part := st.part.merge x y, ufState := res.state,
          inRep := fun v i ↦ if v = r then newRow i else st.inRep v i,
          queue := qrest ++ newPairs, ufSteps := st.ufSteps + res.trace,
          auxSteps := st.auxSteps + k + 1, ufOps := st.ufOps + 1 }
      have heqv_mono : ∀ a b, mergeEqv st a b → mergeEqv st' a b := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          rcases huv with hrel | hmem
          · exact .rel u v (Or.inl (Partition.rel_merge_eq_true.mpr (Or.inl hrel)))
          · rw [hq] at hmem
            rcases List.mem_cons.mp hmem with heq | hqr
            · cases heq
              exact .rel x y (Or.inl (Partition.rel_merge_eq_true.mpr
                (Or.inr (Or.inl ⟨st.part.rel_refl x, st.part.rel_refl y⟩))))
            · exact .rel u v (Or.inr (List.mem_append_left _ hqr))
        | refl a => exact .refl a
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have hnew_sound : ∀ p ∈ newPairs, PortMerge P_B p.1 p.2 := by
        intro p hp
        rcases List.mem_filterMap.mp hp with ⟨i, -, hmatch⟩
        cases h1 : st.inRep r₁ i with
        | none => simp [h1] at hmatch
        | some u₁ =>
          cases h2 : st.inRep r₂ i with
          | none => simp [h1, h2] at hmatch
          | some u₂ =>
            simp only [h1, h2, Option.some.injEq] at hmatch
            subst hmatch
            obtain ⟨w₁, hw₁, hp₁⟩ := hinv.inRep_sound r₁ i u₁ h1
            obtain ⟨w₂, hw₂, hp₂⟩ := hinv.inRep_sound r₂ i u₂ h2
            have hw₁x : PortMerge P_B w₁ x :=
              hinv.sound_part _ _ (st.part.trans hw₁ (st.part.symm (rep_rootD_rel_self hinv.rep x)))
            have hw₂y : PortMerge P_B w₂ y :=
              hinv.sound_part _ _ (st.part.trans hw₂ (st.part.symm (rep_rootD_rel_self hinv.rep y)))
            exact .merge i hp₁ hp₂ (.trans hw₁x (.trans hxy_pm (.symm hw₂y)))
      have hq_sound : ∀ p ∈ st'.queue, PortMerge P_B p.1 p.2 := by
        intro p hp
        rcases List.mem_append.mp hp with hqr | hnp
        · exact hinv.sound_queue p (by rw [hq]; exact List.mem_cons_of_mem _ hqr)
        · exact hnew_sound p hnp
      have hinRep_sound : ∀ (v : Fin n) (i : Fin k) (u : Fin n), st'.inRep v i = some u →
          ∃ w : Fin n, st'.part.rel w v = true ∧ P_B.rel (leftVertex u) (rightPort w i) = true := by
        intro v i u hu
        dsimp only [st'] at hu
        split_ifs at hu with hvr
        · subst hvr
          dsimp only [newRow] at hu
          cases h1 : st.inRep r₁ i with
          | some u₁ =>
            simp only [h1, Option.some.injEq] at hu; subst hu
            obtain ⟨w₁, hw₁, hp₁⟩ := hinv.inRep_sound r₁ i u₁ h1
            have hw₁x : st.part.rel w₁ x = true :=
              st.part.trans hw₁ (st.part.symm (rep_rootD_rel_self hinv.rep x))
            have hx_r : (st.part.merge x y).rel x r = true := rep_rootD_rel_self hrep' x
            exact ⟨w₁, (st.part.merge x y).trans
              (Partition.rel_merge_eq_true.mpr (Or.inl hw₁x)) hx_r, hp₁⟩
          | none =>
            cases h2 : st.inRep r₂ i with
            | none => simp [h1, h2] at hu
            | some u₂ =>
              simp only [h1, h2, Option.some.injEq] at hu; subst hu
              obtain ⟨w₂, hw₂, hp₂⟩ := hinv.inRep_sound r₂ i u₂ h2
              have hw₂y : st.part.rel w₂ y = true :=
                st.part.trans hw₂ (st.part.symm (rep_rootD_rel_self hinv.rep y))
              have hyx : (st.part.merge x y).rel y x = true :=
                Partition.rel_merge_eq_true.mpr
                  (Or.inr (Or.inr ⟨st.part.rel_refl y, st.part.rel_refl x⟩))
              have hx_r : (st.part.merge x y).rel x r = true := rep_rootD_rel_self hrep' x
              exact ⟨w₂, (st.part.merge x y).trans
                (Partition.rel_merge_eq_true.mpr (Or.inl hw₂y))
                ((st.part.merge x y).trans hyx hx_r), hp₂⟩
        · obtain ⟨w, hw, hpb⟩ := hinv.inRep_sound v i u hu
          exact ⟨w, Partition.rel_merge_eq_true.mpr (Or.inl hw), hpb⟩
      have hinRep_comp : ∀ (w : Fin n) (i : Fin k) (u' : Fin n),
          P_B.rel (leftVertex u') (rightPort w i) = true →
          ∃ u : Fin n, st'.inRep (ufRoot st'.ufState w) i = some u ∧ mergeEqv st' u u' := by
        intro w i u' hpb
        obtain ⟨u, hu_eq, heqv⟩ := hinv.inRep_complete w i u' hpb
        have hroot_w := step_union_rootD st.ufState x y w.1
        set rw' : Fin n := ufRoot res.state w
        by_cases hwx : st.ufState.uf.rootD w.1 = st.ufState.uf.rootD x.1 ∨
            st.ufState.uf.rootD w.1 = st.ufState.uf.rootD y.1
        · have hrw_eq : rw' = r := Fin.ext (by
            change res.state.uf.rootD w.1 = res.state.uf.rootD x.1
            rw [hroot_w]; simp only [hwx, ↓reduceIte]; rfl)
          change ∃ u₀, (if rw' = r then newRow i else st.inRep rw' i) = some u₀ ∧ mergeEqv st' u₀ u'
          simp only [hrw_eq, ↓reduceIte]
          rcases hwx with h1 | h2
          · have h1' : ufRoot st.ufState w = r₁ := Fin.ext h1
            rw [h1'] at hu_eq
            exact ⟨u, by dsimp only [newRow]; rw [hu_eq], heqv_mono u u' heqv⟩
          · have h2' : ufRoot st.ufState w = r₂ := Fin.ext h2
            rw [h2'] at hu_eq
            cases hr1i : st.inRep r₁ i with
            | none =>
              exact ⟨u, by dsimp only [newRow]; rw [hr1i, hu_eq], heqv_mono u u' heqv⟩
            | some u₁ =>
              have hmem_pair : (u₁, u) ∈ newPairs :=
                List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hr1i, hu_eq]⟩
              have heqv_pair : mergeEqv st' u₁ u :=
                .rel u₁ u (Or.inr (List.mem_append_right _ hmem_pair))
              exact ⟨u₁, by dsimp only [newRow]; rw [hr1i],
                .trans _ _ _ heqv_pair (heqv_mono u u' heqv)⟩
        · have hrw_eq : rw' = ufRoot st.ufState w :=
            Fin.ext (by change res.state.uf.rootD w.1 = st.ufState.uf.rootD w.1
                        rw [hroot_w]; simp only [hwx, ↓reduceIte])
          have hrw_ne : rw' ≠ r := by
            intro heq
            have hrel_wx : (st.part.merge x y).rel w x = true := by
              rw [rep_rootD_eq_iff hrep']; exact congrArg Fin.val heq
            rcases Partition.rel_merge_eq_true.mp hrel_wx with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwx (Or.inl ((rep_rootD_eq_iff hinv.rep w x).mp h1))
            · exact hwx (Or.inl ((rep_rootD_eq_iff hinv.rep w x).mp h1))
            · exact hwx (Or.inr ((rep_rootD_eq_iff hinv.rep w y).mp h1))
          change ∃ u₀, (if rw' = r then newRow i else st.inRep rw' i) = some u₀ ∧ mergeEqv st' u₀ u'
          simp only [hrw_ne, ↓reduceIte]
          rw [hrw_eq]
          exact ⟨u, hu_eq, heqv_mono u u' heqv⟩
      have hnew_len : newPairs.length ≤ k := by
        have h1 := List.length_filterMap_le (fun i ↦ match st.inRep r₁ i, st.inRep r₂ i with
          | some u₁, some u₂ => some (u₁, u₂) | _, _ => none) (List.finRange k)
        simpa using h1
      have hq_bud : st'.ufOps + st'.queue.length + k * st'.part.numComponents ≤ (k + 1) * n := by
        have hlen' : st'.queue.length = qrest.length + newPairs.length := List.length_append
        have hmul : k * st.part.numComponents = k * (st.part.merge x y).numComponents + k := by
          rw [← hnum, Nat.mul_add, Nat.mul_one]
        have h0 := hinv.queue_budget
        change st.ufOps + 1 + st'.queue.length + k * (st.part.merge x y).numComponents ≤ (k + 1) * n
        omega
      have haux_b : st'.auxSteps + k * st'.part.numComponents ≤ (2 * k + 2) * n + st'.ufOps := by
        have hmul : k * st.part.numComponents = k * (st.part.merge x y).numComponents + k := by
          rw [← hnum, Nat.mul_add, Nat.mul_one]
        have h0 := hinv.aux_bound
        change st.auxSteps + k + 1 + k * (st.part.merge x y).numComponents ≤
          (2 * k + 2) * n + (st.ufOps + 1)
        omega
      exact ⟨⟨hrep', hpart_sound, hq_sound, hinRep_sound, hinRep_comp,
        fun u v huv ↦ heqv_mono u v (hinv.base_cov u v huv), hpot_fin, hq_bud, haux_b⟩, rfl⟩
    · have hrel : st.part.rel x y = true := by
        rw [hout_eq] at hout; cases h : st.part.rel x y <;> simp_all
      have hmerge_eq : st.part.merge x y = st.part := Partition.merge_of_rel hrel
      set st' : MergeLoopState n k :=
        { part := st.part.merge x y, ufState := res.state, inRep := st.inRep, queue := qrest,
          ufSteps := st.ufSteps + res.trace, auxSteps := st.auxSteps + 1, ufOps := st.ufOps + 1 }
      have heqv_mono : ∀ a b, mergeEqv st a b → mergeEqv st' a b := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          rcases huv with hrel0 | hmem
          · exact .rel u v (Or.inl (by change (st.part.merge x y).rel u v = true
                                       rw [hmerge_eq]; exact hrel0))
          · rw [hq] at hmem
            rcases List.mem_cons.mp hmem with heq | hqr
            · cases heq
              exact .rel x y (Or.inl (by change (st.part.merge x y).rel x y = true
                                         rw [hmerge_eq]; exact hrel))
            · exact .rel u v (Or.inr hqr)
        | refl a => exact .refl a
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have hroot_same : ∀ w : Fin n, res.state.uf.rootD w.1 = st.ufState.uf.rootD w.1 := by
        intro w
        have hrxy : st.ufState.uf.rootD x.1 = st.ufState.uf.rootD y.1 :=
          (rep_rootD_eq_iff hinv.rep x y).mp hrel
        have hrx_same : res.state.uf.rootD x.1 = st.ufState.uf.rootD x.1 := by
          unfold res UnionFind.step; dsimp only
          set x' : Fin st.ufState.uf.size := ⟨x.1, by rw [st.ufState.size_eq]; exact x.2⟩
          set c₁ := UnionFind.compressWithSteps st.ufState.uf x'
          have hsz₁ : c₁.1.size = n :=
            (UnionFind.compressWithSteps_size st.ufState.uf x').trans st.ufState.size_eq
          set y' : Fin c₁.1.size := ⟨y.1, by rw [hsz₁]; exact y.2⟩
          set c₂ := UnionFind.compressWithSteps c₁.1 y'
          have hrc₁ : ∀ j, c₁.1.rootD j = st.ufState.uf.rootD j :=
            UnionFind.rootD_compressWithSteps st.ufState.uf x'
          have hrc₂ : ∀ j, c₂.1.rootD j = st.ufState.uf.rootD j := fun j ↦
            (UnionFind.rootD_compressWithSteps c₁.1 y' j).trans (hrc₁ j)
          have hr₁ : c₁.2.1.1 = st.ufState.uf.rootD x.1 :=
            congrArg (fun t ↦ t.2.1.1) (UnionFind.compressWithSteps_eq st.ufState.uf x')
          have hr₂ : c₂.2.1.1 = st.ufState.uf.rootD y.1 :=
            (congrArg (fun t ↦ t.2.1.1) (UnionFind.compressWithSteps_eq c₁.1 y')).trans (hrc₁ y.1)
          have hself : c₁.2.1.1 = c₂.2.1.1 := hr₁.trans (hrxy.trans hr₂.symm)
          rw [UnionFind.link_self _ _ hself, hrc₂]
        have h := step_union_rootD st.ufState x y w.1
        rw [h, hrx_same, ← hrxy]
        split_ifs with hc
        · rcases hc with hc | hc <;> exact hc.symm
        · rfl
      refine ⟨⟨hrep', hpart_sound,
        fun p hp ↦ hinv.sound_queue p (by rw [hq]; exact List.mem_cons_of_mem _ hp),
        fun v i u hu ↦ by
          obtain ⟨w, hw, hpb⟩ := hinv.inRep_sound v i u hu
          exact ⟨w, by change (st.part.merge x y).rel w v = true; rw [hmerge_eq]; exact hw, hpb⟩,
        fun w i u' hpb ↦ by
          obtain ⟨u, hu, heqv⟩ := hinv.inRep_complete w i u' hpb
          have hfin : ufRoot res.state w = ufRoot st.ufState w := Fin.ext (hroot_same w)
          exact ⟨u, hfin ▸ hu, heqv_mono u u' heqv⟩,
        fun u v huv ↦ heqv_mono u v (hinv.base_cov u v huv),
        hpot_fin,
        by have h0 := hinv.queue_budget; change st.ufOps + 1 + qrest.length +
            k * (st.part.merge x y).numComponents ≤ (k + 1) * n; rw [hmerge_eq]; omega,
        by have h0 := hinv.aux_bound; change st.auxSteps + 1 +
            k * (st.part.merge x y).numComponents ≤ (2 * k + 2) * n + (st.ufOps + 1)
           rw [hmerge_eq]; omega⟩, rfl⟩

private theorem mergeLoop_preserves {n k : ℕ} {P_B : Partition (bipartiteSize n k)} :
    ∀ (fuel : ℕ) (st : MergeLoopState n k),
      MergeLoopInv P_B st →
      st.ufOps + fuel ≥ (k + 1) * n →
      MergeLoopInv P_B (mergeLoop fuel st) ∧ (mergeLoop fuel st).queue = []
  | 0, st, hinv, hfuel => by
    have hq : st.queue = [] := by
      have hb := hinv.queue_budget
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨hinv, hq⟩
  | fuel + 1, st, hinv, hfuel => by
    unfold mergeLoop
    split_ifs with hemp
    · exact ⟨hinv, List.isEmpty_iff.mp hemp⟩
    · have hne : st.queue.isEmpty = false := by cases h : st.queue.isEmpty <;> simp_all
      obtain ⟨hinv1, hops1⟩ := mergeStep_preserves hinv hne
      exact mergeLoop_preserves fuel (mergeStep st) hinv1 (by omega)

private theorem mergeInitState_inv {n k : ℕ} {P_B : Partition (bipartiteSize n k)}
    {compB : Fin (bipartiteSize n k) → Fin (bipartiteSize n k)}
    (hcomp : CompRepresents P_B compB) :
    MergeLoopInv P_B (mergeInitState compB) := by
  unfold mergeInitState
  dsimp only
  set compRep := buildCompRep compB
  set initPairs : List (Fin n × Fin n) :=
    (List.finRange n).filterMap fun u ↦
      match compRep (compB (leftVertex u)) with
      | some u₀ => some (u₀, u)
      | none => none
  have hq_sound : ∀ p ∈ initPairs, PortMerge P_B p.1 p.2 := by
    intro p hp
    rcases List.mem_filterMap.mp hp with ⟨u, -, hm⟩
    cases hr : compRep (compB (leftVertex u)) with
    | none => simp [hr] at hm
    | some u₀ =>
      simp only [hr, Option.some.injEq] at hm; subst hm
      have heq := (buildCompRep_spec compB (compB (leftVertex u))).1 u₀ hr
      exact .base ((hcomp _ _).mpr heq)
  have hlen : initPairs.length ≤ n := by
    have := List.length_filterMap_le (fun u ↦ match compRep (compB (leftVertex u)) with
      | some u₀ => some (u₀, u) | none => none) (List.finRange n)
    simpa using this
  refine ⟨UnionFind.rep_init n, ?_, hq_sound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hrel
    obtain rfl := Partition.rel_discrete_eq_true.mp hrel
    exact .base (P_B.rel_refl _)
  · intro v i u hu
    have heq := (buildCompRep_spec compB (compB (rightPort v i))).1 u hu
    exact ⟨v, Partition.rel_discrete_eq_true.mpr rfl, (hcomp _ _).mpr heq⟩
  · intro w i u' hpb
    have hcomp_eq : compB (leftVertex u') = compB (rightPort w i) := (hcomp _ _).mp hpb
    cases hr : compRep (compB (rightPort w i)) with
    | none =>
      exact absurd hcomp_eq ((buildCompRep_spec compB _).2 hr u')
    | some u =>
      have hru : compB (leftVertex u) = compB (rightPort w i) :=
        (buildCompRep_spec compB _).1 u hr
      have hfin : ufRoot (UnionFind.init n) w = w := Fin.ext (UnionFind.rootD_ofSize n w.1)
      refine ⟨u, by rw [hfin]; exact hr, ?_⟩
      cases h0 : compRep (compB (leftVertex u)) with
      | none => exact absurd rfl ((buildCompRep_spec compB _).2 h0 u)
      | some u₀ =>
        have hp1 : (u₀, u) ∈ initPairs :=
          List.mem_filterMap.mpr ⟨u, List.mem_finRange u, by simp [h0]⟩
        have h0' : compRep (compB (leftVertex u')) = some u₀ := by
          rw [hcomp_eq, ← hru, h0]
        have hp2 : (u₀, u') ∈ initPairs :=
          List.mem_filterMap.mpr ⟨u', List.mem_finRange u', by simp [h0']⟩
        exact .trans _ _ _ (.symm _ _ (.rel u₀ u (Or.inr hp1))) (.rel u₀ u' (Or.inr hp2))
  · intro u v huv
    have heq : compB (leftVertex u) = compB (leftVertex v) := (hcomp _ _).mp huv
    cases h0 : compRep (compB (leftVertex u)) with
    | none => exact absurd rfl ((buildCompRep_spec compB _).2 h0 u)
    | some u₀ =>
      have hp1 : (u₀, u) ∈ initPairs :=
        List.mem_filterMap.mpr ⟨u, List.mem_finRange u, by simp [h0]⟩
      have hp2 : (u₀, v) ∈ initPairs :=
        List.mem_filterMap.mpr ⟨v, List.mem_finRange v, by rw [← heq, h0]⟩
      exact .trans _ _ _ (.symm _ _ (.rel u₀ u (Or.inr hp1))) (.rel u₀ v (Or.inr hp2))
  · simp [UnionFind.tarjanPotential_init]
  · rw [Partition.numComponents_discrete]
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only; omega
  · rw [Partition.numComponents_discrete]
    have h1 : (k + 2) * n = k * n + 2 * n := by rw [Nat.add_mul]
    have h2 : (2 * k + 2) * n = 2 * (k * n) + 2 * n := by rw [Nat.add_mul, Nat.mul_assoc]
    dsimp only; omega

/-- **Correctness and `O(k · n · α(n))` time bound of `mergeClosureFromComp`**: given any
component table `compB` representing the bipartite port-graph partition `P_B`,
`mergeClosureFromComp compB` computes a vertex-level component table `comp : Fin n → Fin n`
whose equality `comp u = comp v` decides `PortMerge P_B u v` exactly, in at most
`(k + 1) · n · (5 · α(n) + 6)` elementary steps. -/
theorem mergeClosureFromComp_spec {n k : ℕ} {P_B : Partition (bipartiteSize n k)}
    {compB : Fin (bipartiteSize n k) → Fin (bipartiteSize n k)}
    (hcomp : CompRepresents P_B compB) :
    let res := mergeClosureFromComp compB
    (∀ u v : Fin n, res.1 u = res.1 v ↔ PortMerge P_B u v) ∧
    res.2 ≤ (k + 1) * n * (5 * Nat.inverseAckermann n + 6) := by
  unfold mergeClosureFromComp
  dsimp only
  set st0 := mergeInitState compB
  set stf := mergeLoop ((k + 1) * n) st0
  have hinv0 : MergeLoopInv P_B st0 := mergeInitState_inv hcomp
  obtain ⟨hinvf, hqf⟩ := mergeLoop_preserves ((k + 1) * n) st0 hinv0 (by simp [st0, mergeInitState])
  have heqv_eq_part : ∀ a b : Fin n, mergeEqv stf a b → stf.part.rel a b = true := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      rcases huv with hr | hm
      · exact hr
      · rw [hqf] at hm; cases hm
    | refl u => exact stf.part.rel_refl u
    | symm _ _ _ ih => exact stf.part.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact stf.part.trans ih1 ih2
  have hpart_iff : ∀ u v : Fin n, stf.part.rel u v = true ↔ PortMerge P_B u v := by
    intro u v
    constructor
    · exact hinvf.sound_part u v
    · intro hpm
      induction hpm with
      | base hpb => exact heqv_eq_part _ _ (hinvf.base_cov _ _ hpb)
      | symm _ ih => exact stf.part.symm ih
      | trans _ _ ih1 ih2 => exact stf.part.trans ih1 ih2
      | @merge u₁ u₂ w₁ w₂ i hp1 hp2 _ ih =>
        obtain ⟨r₁, hr₁, heqv₁⟩ := hinvf.inRep_complete w₁ i u₁ hp1
        obtain ⟨r₂, hr₂, heqv₂⟩ := hinvf.inRep_complete w₂ i u₂ hp2
        have hroot_eq : stf.ufState.uf.rootD w₁.1 = stf.ufState.uf.rootD w₂.1 :=
          (rep_rootD_eq_iff hinvf.rep w₁ w₂).mp ih
        have hfin : ufRoot stf.ufState w₁ = ufRoot stf.ufState w₂ := Fin.ext hroot_eq
        rw [hfin, hr₂] at hr₁
        have heq := Option.some.inj hr₁; subst heq
        exact stf.part.trans (stf.part.symm (heqv_eq_part _ _ heqv₁)) (heqv_eq_part _ _ heqv₂)
  refine ⟨?_, ?_⟩
  · intro u v
    rw [← hpart_iff u v, rep_rootD_eq_iff hinvf.rep u v]
    exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  · have hqbud : stf.ufOps + stf.queue.length + k * stf.part.numComponents ≤ (k + 1) * n :=
      hinvf.queue_budget
    have hauxb : stf.auxSteps + k * stf.part.numComponents ≤ (2 * k + 2) * n + stf.ufOps :=
      hinvf.aux_bound
    have hops : stf.ufOps ≤ (k + 1) * n := by omega
    have huf : stf.ufSteps ≤ (k + 1) * n * (5 * Nat.inverseAckermann n + 2) :=
      le_trans (le_trans (Nat.le_add_right _ _) hinvf.pot_bound) (Nat.mul_le_mul_right _ hops)
    have haux : stf.auxSteps ≤ (2 * k + 2) * n + (k + 1) * n := by omega
    have hadd : (k + 1) * n * (5 * Nat.inverseAckermann n + 6) =
        (k + 1) * n * (5 * Nat.inverseAckermann n + 2) + 4 * ((k + 1) * n) := by
      have h6 : 5 * Nat.inverseAckermann n + 6 = (5 * Nat.inverseAckermann n + 2) + 4 := by omega
      rw [h6, Nat.mul_add, Nat.mul_comm ((k + 1) * n) 4]
    have h4 : (2 * k + 2) * n + (k + 1) * n + n ≤ 4 * ((k + 1) * n) := by
      have h1 : (2 * k + 2) * n = 2 * ((k + 1) * n) := by
        have : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [this, Nat.mul_assoc]
      have h2 : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos k)
      omega
    omega

end

end Papers.arxiv_2602_23401
