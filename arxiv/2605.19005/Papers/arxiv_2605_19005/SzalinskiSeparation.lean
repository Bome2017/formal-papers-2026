module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiantan Hong, Rupanshu Soi, Yihong Zhang,
   Alex Aiken, "Rewrite System Showdown: Stochastic Search vs. EqSat", arXiv:2605.19005,
   https://arxiv.org/abs/2605.19005. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.HittingTime
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2605_19005.Defs
public import Papers.arxiv_2605_19005.HypercubeHitting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_19005.StochasticSearch

/-!
# Szalinski Exponential Separation: EqSat (2 Iterations) vs. Stochastic Search (Θ(2^N))

Formalization of the Section 3.4 abstract rewrite system separation (`sec:szalinski`,
`main.tex:532-539`) of Hong, Soi, Zhang, and Aiken,
*Rewrite System Showdown: Stochastic Search vs. EqSat* (`arXiv:2605.19005`).

Consider the three-rule system `{a ⇒ b, b ⇒ a, f(b,…,b) ⇒ g(b,…,b)}` of arity `N ≥ 1`, initial
term `f(a,…,a)`, target term `g(b,…,b)`, and sparse cost `C(g(b,…,b)) = 0` and `1` elsewhere.

## Main definitions

- `SzalinskiTerm`, `SzalinskiStep`, `szalinskiProposals`, `szalinskiCost`, `szalinskiChain`:
  the exact `N`-ary rewrite system, cost function, and Algorithm 1 Boltzmann Markov chain
  (`Cslib.Probability.MarkovChain`) at arbitrary inverse temperature `β : ℝ`.
- `SzENode`, `SzEGraph`, `szInitialEGraph`, `szEqsatStep`, `SzReprTerm`: operational e-graph
  and synchronous EqSat iteration over `{a, b, f/N, g/N}`.

## Main results

- `szEqsat_solves_in_two_iterations` and `szEqsat_not_solved_in_one_iteration`: for all `N ≥ 1`,
  EqSat proves `f(a,…,a) = g(b,…,b)` in **exactly 2 iterations** (independent of `N`), with
  monotonicity (`szEqsat_monotone`) and rewrite-equivalence (`szalinski_all_terms_rewriteEquiv`).
- `szalinski_survival_allB_eq_hypercube`: for every inverse temperature `β : ℝ`, the stochastic
  search chain's survival distribution before hitting `f(b,…,b)` matches the unbiased hypercube
  walk identically.
- `szalinski_hittingTime_goal_eq`: exact expected hitting time
  `hypercubeHittingFormula N 0 + 1 + N * exp(-(β / 2)) * 2 ^ N` to reach `g(b,…,b)` from
  `f(a,…,a)` at any inverse temperature `β : ℝ`.
- `szalinski_exponential_lower_bounds` and `szalinski_eqsat_vs_stochastic_separation`: for all
  `N ≥ 2` and `β : ℝ`, EqSat solves the instance in 2 iterations while stochastic search requires
  expected time at least `2 ^ N` to hit `f(b,…,b)` and at least `2 ^ N + 1` to hit `g(b,…,b)`.
-/

public section

namespace Papers.arxiv_2605_19005

open scoped ENNReal BigOperators

/-! ### Part 1: Szalinski abstract rewrite system (`main.tex:532-534`) -/

/-- Terms of the `N`-ary Szalinski abstract rewrite system (`main.tex:532`): `f(v_1, …, v_N)`
and `g(v_1, …, v_N)` where `false` encodes `a` and `true` encodes `b`. -/
public inductive SzalinskiTerm (N : ℕ) : Type
  | f (args : Fin N → Bool)
  | g (args : Fin N → Bool)
  deriving DecidableEq

/-- Equivalence `SzalinskiTerm N ≃ (Fin N → Bool) ⊕ (Fin N → Bool)` giving `Fintype`. -/
public def szalinskiTermEquivSum (N : ℕ) :
    SzalinskiTerm N ≃ (Fin N → Bool) ⊕ (Fin N → Bool) where
  toFun
    | .f v => Sum.inl v
    | .g v => Sum.inr v
  invFun
    | Sum.inl v => .f v
    | Sum.inr v => .g v
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- Finite enumeration instance for `SzalinskiTerm N`. -/
public instance instFintypeSzalinskiTerm (N : ℕ) : Fintype (SzalinskiTerm N) :=
  Fintype.ofEquiv _ (szalinskiTermEquivSum N).symm

/-- Initial term `f(a, …, a)` (`main.tex:533`). -/
public def szalinskiStart (N : ℕ) : SzalinskiTerm N := .f (allFalse N)

/-- Bridge term `f(b, …, b)` enabling the rule `f(b,…,b) ⇒ g(b,…,b)` (`main.tex:536-537`). -/
public def szalinskiAllB (N : ℕ) : SzalinskiTerm N := .f (allTrue N)

/-- Target term `g(b, …, b)` (`main.tex:533`). -/
public def szalinskiGoal (N : ℕ) : SzalinskiTerm N := .g (allTrue N)

/-- Sparse cost function `C(g(b,…,b)) = 0` and `C(t) = 1` otherwise (`main.tex:534`). -/
public def szalinskiCost {N : ℕ} (t : SzalinskiTerm N) : ℝ :=
  if t = szalinskiGoal N then 0 else 1

/-- Single-step rewrite relation `{a ⇒ b, b ⇒ a, f(b,…,b) ⇒ g(b,…,b)}` (`main.tex:532`). -/
public inductive SzalinskiStep {N : ℕ} : SzalinskiTerm N → SzalinskiTerm N → Prop
  | flipF (v : Fin N → Bool) (i : Fin N) :
      SzalinskiStep (.f v) (.f (Function.update v i (!v i)))
  | flipG (v : Fin N → Bool) (i : Fin N) :
      SzalinskiStep (.g v) (.g (Function.update v i (!v i)))
  | fireRoot :
      SzalinskiStep (szalinskiAllB N) (szalinskiGoal N)

/-- Finite proposal set `P(t)` of all terms reachable in one `SzalinskiStep` from `t`. -/
public def szalinskiProposals {N : ℕ} : SzalinskiTerm N → Finset (SzalinskiTerm N)
  | .f v =>
    let flips := Finset.univ.image (fun i : Fin N ↦ SzalinskiTerm.f (Function.update v i (!v i)))
    if v = allTrue N then insert (szalinskiGoal N) flips else flips
  | .g v =>
    Finset.univ.image (fun i : Fin N ↦ SzalinskiTerm.g (Function.update v i (!v i)))

/-- Membership in `szalinskiProposals t` coincides exactly with `SzalinskiStep t t'`. -/
public theorem mem_szalinskiProposals_iff {N : ℕ} (t t' : SzalinskiTerm N) :
    t' ∈ szalinskiProposals t ↔ SzalinskiStep t t' := by
  cases t with
  | f v =>
    simp only [szalinskiProposals]
    by_cases hv : v = allTrue N
    · subst hv
      simp only [↓reduceIte, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact SzalinskiStep.fireRoot
        · exact SzalinskiStep.flipF _ i
      · intro h
        cases h with
        | flipF _ i => exact Or.inr ⟨i, rfl⟩
        | fireRoot => exact Or.inl rfl
    · simp only [hv, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact SzalinskiStep.flipF v i
      · intro h
        cases h with
        | flipF _ i => exact ⟨i, rfl⟩
        | fireRoot => exact (hv rfl).elim
  | g v =>
    simp only [szalinskiProposals, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact SzalinskiStep.flipG v i
    · intro h
      cases h with
      | flipG _ i => exact ⟨i, rfl⟩

/-- Every term has a nonempty proposal set whenever `0 < N`. -/
public theorem szalinskiProposals_nonempty {N : ℕ} (hN : 0 < N) (t : SzalinskiTerm N) :
    (szalinskiProposals t).Nonempty := by
  let i₀ : Fin N := ⟨0, hN⟩
  cases t with
  | f v =>
    exact ⟨.f (Function.update v i₀ (!v i₀)),
      (mem_szalinskiProposals_iff _ _).mpr (SzalinskiStep.flipF v i₀)⟩
  | g v =>
    exact ⟨.g (Function.update v i₀ (!v i₀)),
      (mem_szalinskiProposals_iff _ _).mpr (SzalinskiStep.flipG v i₀)⟩

/-- The Algorithm 1 Boltzmann stochastic search Markov chain (`boltzmannChain`) instantiated on the
Szalinski ARS at inverse temperature `β : ℝ` (`main.tex:532-539`). -/
public noncomputable def szalinskiChain {N : ℕ} (hN : 0 < N) (β : ℝ) :
    Cslib.Probability.MarkovChain (SzalinskiTerm N) :=
  boltzmannChain szalinskiProposals (szalinskiProposals_nonempty hN) szalinskiCost β

/-! ### Part 2: Operational E-Graph & Exact 2-Iteration EqSat Proof (`main.tex:535`) -/

/-- E-nodes over the signature `{a, b, f/N, g/N}` parameterized by e-class identifiers `Id`. -/
public inductive SzENode (Id : Type*) (N : ℕ) : Type _
  | a
  | b
  | f (args : Fin N → Id)
  | g (args : Fin N → Id)

/-- Operational e-graph state mapping each e-class `c : Id` to its set of e-nodes. -/
@[ext]
public structure SzEGraph (Id : Type*) (N : ℕ) where
  /-- E-nodes stored in each e-class. -/
  nodes : Id → Set (SzENode Id N)

/-- Leaf representation: e-class `c` represents leaf symbol `s : Bool` (`false = a`, `true = b`). -/
public def SzReprLeaf {Id : Type*} {N : ℕ} (G : SzEGraph Id N) (c : Id) (s : Bool) : Prop :=
  (if s then SzENode.b else SzENode.a) ∈ G.nodes c

/-- Term representation: e-class `c` represents ground term `t : SzalinskiTerm N`. -/
public def SzReprTerm {Id : Type*} {N : ℕ} (G : SzEGraph Id N) (c : Id) :
    SzalinskiTerm N → Prop
  | .f v => ∃ args : Fin N → Id, SzENode.f args ∈ G.nodes c ∧ ∀ i, SzReprLeaf G (args i) (v i)
  | .g v => ∃ args : Fin N → Id, SzENode.g args ∈ G.nodes c ∧ ∀ i, SzReprLeaf G (args i) (v i)

/-- Synchronous single EqSat iteration on `G`: matches all three rules `{a ⇒ b, b ⇒ a,
f(b,…,b) ⇒ g(b,…,b)}` against the current e-graph `G` and inserts their RHS e-nodes into the
matched e-classes (`main.tex:532, 535`). -/
public def szEqsatStep {Id : Type*} {N : ℕ} (G : SzEGraph Id N) : SzEGraph Id N where
  nodes c :=
    G.nodes c ∪
      {n | (n = .b ∧ SzReprLeaf G c false) ∨
           (n = .a ∧ SzReprLeaf G c true) ∨
           (∃ args : Fin N → Id, n = .g args ∧ SzENode.f args ∈ G.nodes c ∧
             ∀ i, SzReprLeaf G (args i) true)}

/-- Initial e-graph for `f(a, …, a)`: e-class `0` holds `{a}` and root e-class `1` holds
`{f(0, …, 0)}` (`main.tex:533`). -/
public def szInitialEGraph (N : ℕ) : SzEGraph (Fin 2) N where
  nodes
    | 0 => {.a}
    | 1 => {.f (fun _ ↦ 0)}

/-- Monotonicity of `szEqsatStep`: every term represented in `G` remains represented in
`szEqsatStep G`. -/
public theorem szEqsat_monotone {Id : Type*} {N : ℕ} (G : SzEGraph Id N) (c : Id)
    (t : SzalinskiTerm N) (h : SzReprTerm G c t) : SzReprTerm (szEqsatStep G) c t := by
  cases t with
  | f v =>
    rcases h with ⟨args, hmem, hleaf⟩
    exact ⟨args, Or.inl hmem, fun i ↦ Or.inl (hleaf i)⟩
  | g v =>
    rcases h with ⟨args, hmem, hleaf⟩
    exact ⟨args, Or.inl hmem, fun i ↦ Or.inl (hleaf i)⟩

/-- After 0 EqSat iterations, the root e-class represents `f(a,…,a)` but not `g(b,…,b)`. -/
public theorem szEqsat_iter0 (N : ℕ) :
    SzReprTerm (szInitialEGraph N) 1 (szalinskiStart N) ∧
      ¬ SzReprTerm (szInitialEGraph N) 1 (szalinskiGoal N) := by
  constructor
  · exact ⟨fun _ ↦ 0, by simp [szInitialEGraph],
      fun i ↦ by simp [SzReprLeaf, szInitialEGraph]⟩
  · rintro ⟨args, hmem, _⟩
    simp [szInitialEGraph] at hmem

/-- After 1 EqSat iteration (for `0 < N`), `a` and `b` occupy e-class `0` so `f(b,…,b)` is now
represented, yet `g(b,…,b)` is still not represented because `f(b,…,b) ⇒ g(b,…,b)` could not
match `szInitialEGraph N`. -/
public theorem szEqsat_not_solved_in_one_iteration {N : ℕ} (hN : 0 < N) :
    SzReprTerm (szEqsatStep (szInitialEGraph N)) 1 (szalinskiAllB N) ∧
      ¬ SzReprTerm (szEqsatStep (szInitialEGraph N)) 1 (szalinskiGoal N) := by
  constructor
  · refine ⟨fun _ ↦ 0, Or.inl (by simp [szInitialEGraph]), fun i ↦ ?_⟩
    rw [SzReprLeaf, allTrue_apply]
    exact Or.inr (Or.inl ⟨rfl, by simp [SzReprLeaf, szInitialEGraph]⟩)
  · rintro ⟨args, hmem, _⟩
    rcases hmem with h0 | (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨args', _, hf, hrep⟩)
    · simp [szInitialEGraph] at h0
    · cases h0
    · cases h0
    · simp only [szInitialEGraph, Set.mem_singleton_iff] at hf
      have harg : args' ⟨0, hN⟩ = 0 := by
        have hfun := SzENode.f.inj hf
        exact congrFun hfun ⟨0, hN⟩
      have hb := hrep ⟨0, hN⟩
      rw [harg] at hb
      simp [SzReprLeaf, szInitialEGraph] at hb

/-- Sharpness of the `0 < N` hypothesis in `szEqsat_not_solved_in_one_iteration`: for arity
`N = 0`, `f()` already matches `f() ⇒ g()` in 1 EqSat iteration. -/
public theorem szEqsat_solves_zero_in_one_iteration :
    SzReprTerm (szEqsatStep (szInitialEGraph 0)) 1 (szalinskiGoal 0) :=
  ⟨fun i ↦ Fin.elim0 i,
    Or.inr (Or.inr (Or.inr ⟨fun i ↦ Fin.elim0 i, rfl,
      by simp [szInitialEGraph,
        Subsingleton.elim (fun _ : Fin 0 ↦ (0 : Fin 2)) (fun i ↦ Fin.elim0 i)],
      fun i ↦ Fin.elim0 i⟩)),
    fun i ↦ Fin.elim0 i⟩

/-- **EqSat 2-Iteration Theorem (`main.tex:535`)**: after exactly 2 EqSat iterations, both
`f(a, …, a)` and `g(b, …, b)` are represented in root e-class `1`, for every arity `N : ℕ`. -/
public theorem szEqsat_solves_in_two_iterations (N : ℕ) :
    SzReprTerm (szEqsatStep^[2] (szInitialEGraph N)) 1 (szalinskiStart N) ∧
      SzReprTerm (szEqsatStep^[2] (szInitialEGraph N)) 1 (szalinskiGoal N) := by
  have ha1 : SzReprLeaf (szEqsatStep (szInitialEGraph N)) 0 false :=
    Or.inl (by simp [szInitialEGraph])
  have hb1 : SzReprLeaf (szEqsatStep (szInitialEGraph N)) 0 true :=
    Or.inr (Or.inl ⟨rfl, by simp [SzReprLeaf, szInitialEGraph]⟩)
  have hf1 : SzENode.f (fun _ : Fin N ↦ (0 : Fin 2)) ∈
      (szEqsatStep (szInitialEGraph N)).nodes 1 :=
    Or.inl (by simp [szInitialEGraph])
  constructor
  · refine ⟨fun _ ↦ 0, Or.inl hf1, fun i ↦ ?_⟩
    rw [SzReprLeaf, allFalse_apply]
    exact Or.inl ha1
  · refine ⟨fun _ ↦ 0, Or.inr (Or.inr (Or.inr ⟨fun _ ↦ 0, rfl, hf1, fun _ ↦ hb1⟩)),
      fun i ↦ ?_⟩
    rw [SzReprLeaf, allTrue_apply]
    exact Or.inl hb1

/-- Helper: flipping coordinates connects any two `f`-terms via `Refines SzalinskiStep`. -/
private lemma refines_szalinski_f {N : ℕ} (v w : Fin N → Bool) :
    Refines SzalinskiStep (.f v) (.f w) := by
  have hwalk : ∀ (k : ℕ) (u : Fin N → Bool),
      (Finset.univ.filter fun i : Fin N ↦ u i ≠ w i).card = k →
      Refines SzalinskiStep (.f u) (.f w) := by
    intro k
    induction k with
    | zero =>
      intro u hk
      have heq : u = w := by
        funext i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N ↦ u j ≠ w j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin N ↦ u j ≠ w j).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [heq]
      exact refines_refl _ _
    | succ k ih =>
      intro u hk
      have hne : (Finset.univ.filter fun i : Fin N ↦ u i ≠ w i).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hui : u i ≠ w i := (Finset.mem_filter.mp hi).2
      let u' := Function.update u i (!u i)
      have hstep : SzalinskiStep (.f u) (.f u') := SzalinskiStep.flipF u i
      have hflt : (Finset.univ.filter fun j : Fin N ↦ u' j ≠ w j) =
          (Finset.univ.filter fun j : Fin N ↦ u j ≠ w j).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
          cases h1 : u j <;> cases h2 : w j <;> simp_all
        · simp [hj]
      have hcard' : (Finset.univ.filter fun j : Fin N ↦ u' j ≠ w j).card = k := by
        rw [hflt, Finset.card_erase_of_mem hi, hk]
        omega
      exact refines_trans (refines_single hstep) (ih u' hcard')
  exact hwalk _ v rfl

/-- Helper: flipping coordinates connects any two `g`-terms via `Refines SzalinskiStep`. -/
private lemma refines_szalinski_g {N : ℕ} (v w : Fin N → Bool) :
    Refines SzalinskiStep (.g v) (.g w) := by
  have hwalk : ∀ (k : ℕ) (u : Fin N → Bool),
      (Finset.univ.filter fun i : Fin N ↦ u i ≠ w i).card = k →
      Refines SzalinskiStep (.g u) (.g w) := by
    intro k
    induction k with
    | zero =>
      intro u hk
      have heq : u = w := by
        funext i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N ↦ u j ≠ w j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin N ↦ u j ≠ w j).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [heq]
      exact refines_refl _ _
    | succ k ih =>
      intro u hk
      have hne : (Finset.univ.filter fun i : Fin N ↦ u i ≠ w i).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hui : u i ≠ w i := (Finset.mem_filter.mp hi).2
      let u' := Function.update u i (!u i)
      have hstep : SzalinskiStep (.g u) (.g u') := SzalinskiStep.flipG u i
      have hflt : (Finset.univ.filter fun j : Fin N ↦ u' j ≠ w j) =
          (Finset.univ.filter fun j : Fin N ↦ u j ≠ w j).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
          cases h1 : u j <;> cases h2 : w j <;> simp_all
        · simp [hj]
      have hcard' : (Finset.univ.filter fun j : Fin N ↦ u' j ≠ w j).card = k := by
        rw [hflt, Finset.card_erase_of_mem hi, hk]
        omega
      exact refines_trans (refines_single hstep) (ih u' hcard')
  exact hwalk _ v rfl

/-- Every term in `SzalinskiTerm N` is rewrite-equivalent to `szalinskiStart N` (so every
e-graph equality in `szEqsatStep^[k] (szInitialEGraph N)` is sound). -/
public theorem szalinski_all_terms_rewriteEquiv (N : ℕ) (t : SzalinskiTerm N) :
    RewriteEquiv SzalinskiStep (szalinskiStart N) t := by
  cases t with
  | f v => exact refines_imp_rewriteEquiv (refines_szalinski_f (allFalse N) v)
  | g v =>
    have h1 := refines_szalinski_f (allFalse N) (allTrue N)
    have h2 : Refines SzalinskiStep (szalinskiAllB N) (szalinskiGoal N) :=
      refines_single SzalinskiStep.fireRoot
    have h3 := refines_szalinski_g (allTrue N) v
    exact refines_imp_rewriteEquiv (refines_trans h1 (refines_trans h2 h3))

/-! ### Part 3: Coupling Szalinski Stochastic Search to the Hypercube (`main.tex:536-539`) -/

/-- For every non-all-`b` state `f(v)` and every inverse temperature `β : ℝ`, the Szalinski
Boltzmann transition `szalinskiChain hN β (.f v)` is identical to the unbiased hypercube random
walk on `f`-states and assigns probability `0` to all `g`-states. -/
public theorem szalinskiChain_apply_f_of_ne {N : ℕ} (hN : 0 < N) (β : ℝ)
    {v : Fin N → Bool} (hv : v ≠ allTrue N) :
    (∀ w : Fin N → Bool,
      szalinskiChain hN β (.f v) (.f w) =
        Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N) v w) ∧
    (∀ w : Fin N → Bool, szalinskiChain hN β (.f v) (.g w) = 0) := by
  have hconst : ∀ u ∈ szalinskiProposals (.f v), szalinskiCost u = 1 := by
    intro u hu
    rw [mem_szalinskiProposals_iff] at hu
    cases hu with
    | flipF _ i => simp [szalinskiCost, szalinskiGoal]
    | fireRoot => exact (hv rfl).elim
  have hunif :
      boltzmannPMF szalinskiProposals (szalinskiProposals_nonempty hN) szalinskiCost β (.f v) =
      Cslib.Probability.PMF.uniformOfFinset (szalinskiProposals (.f v))
        (szalinskiProposals_nonempty hN (.f v)) :=
    boltzmannPMF_eq_uniformOfFinset_of_const_cost (szalinskiProposals_nonempty hN)
      szalinskiCost β hconst
  have hcard : (szalinskiProposals (.f v)).card = N := by
    simp only [szalinskiProposals, hv, ↓reduceIte]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin N
    · intro i j hij
      have hfun := SzalinskiTerm.f.inj hij
      by_contra hne
      have hval := congrFun hfun i
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      cases hvi : v i <;> simp [hvi] at hval
  constructor
  · intro w
    have hdeg : 0 < (SimpleGraph.hypercubeGraph N).degree v := by
      rw [SimpleGraph.degree_hypercubeGraph]; exact hN
    have hiff : SzalinskiTerm.f w ∈ szalinskiProposals (.f v) ↔
        (SimpleGraph.hypercubeGraph N).Adj v w := by
      rw [mem_szalinskiProposals_iff, SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
      constructor
      · intro h
        cases h with
        | flipF _ i => exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact SzalinskiStep.flipF v i
    rw [szalinskiChain, boltzmannChain_apply, hunif,
      Cslib.Probability.PMF.uniformOfFinset_apply, hcard]
    by_cases hadj : (SimpleGraph.hypercubeGraph N).Adj v w
    · rw [Cslib.Probability.MarkovChain.randomWalk_apply_of_adj hadj,
        SimpleGraph.degree_hypercubeGraph]
      simp [hiff.mpr hadj]
    · rw [Cslib.Probability.MarkovChain.randomWalk_apply_of_not_adj hdeg hadj]
      simp [mt hiff.mp hadj]
  · intro w
    have hnot : SzalinskiTerm.g w ∉ szalinskiProposals (.f v) := by
      rw [mem_szalinskiProposals_iff]
      intro h
      cases h with
      | fireRoot => exact hv rfl
    rw [szalinskiChain, boltzmannChain_apply]
    exact boltzmannPMF_apply_of_notMem (szalinskiProposals_nonempty hN) szalinskiCost β hnot

/-- Exact transition probabilities of `szalinskiChain hN β` out of the bridge state
`szalinskiAllB N = f(b, …, b)`. -/
private lemma szalinskiChain_apply_allB {N : ℕ} (hN : 0 < N) (β : ℝ) :
    let e := Real.exp (-(β / 2))
    szalinskiChain hN β (szalinskiAllB N) (szalinskiGoal N) =
      ENNReal.ofReal (1 / (1 + (N : ℝ) * e)) ∧
    (∀ w : Fin N → Bool, (SimpleGraph.hypercubeGraph N).Adj (allTrue N) w →
      szalinskiChain hN β (szalinskiAllB N) (.f w) =
        ENNReal.ofReal (e / (1 + (N : ℝ) * e))) ∧
    (∀ w : Fin N → Bool, ¬ (SimpleGraph.hypercubeGraph N).Adj (allTrue N) w →
      szalinskiChain hN β (szalinskiAllB N) (.f w) = 0) ∧
    (∀ w : Fin N → Bool, w ≠ allTrue N →
      szalinskiChain hN β (szalinskiAllB N) (.g w) = 0) := by
  intro e
  let flips : Finset (SzalinskiTerm N) :=
    Finset.univ.image
      (fun i : Fin N ↦ SzalinskiTerm.f (Function.update (allTrue N) i (!(allTrue N i))))
  have hP_eq : szalinskiProposals (szalinskiAllB N) = insert (szalinskiGoal N) flips := by
    simp [szalinskiAllB, szalinskiProposals, flips]
  have hg_not_mem : szalinskiGoal N ∉ flips := by
    simp [flips, szalinskiGoal]
  have hflips_card : flips.card = N := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin N
    · intro i j hij
      have hfun := SzalinskiTerm.f.inj hij
      by_contra hne
      have hval := congrFun hfun i
      simp only [Function.update_self, Function.update_of_ne hne, allTrue_apply,
        Bool.not_true] at hval
      cases hval
  have hZ : ∑ u ∈ szalinskiProposals (szalinskiAllB N),
      Real.exp (-(β / 2) * szalinskiCost u) = 1 + (N : ℝ) * e := by
    rw [hP_eq, Finset.sum_insert hg_not_mem]
    have hcostG : szalinskiCost (szalinskiGoal N) = 0 := by simp [szalinskiCost]
    have hsum_flips :
        ∑ u ∈ flips, Real.exp (-(β / 2) * szalinskiCost u) = (N : ℝ) * e := by
      have hconst : ∀ u ∈ flips, Real.exp (-(β / 2) * szalinskiCost u) = e := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
        simp [szalinskiCost, szalinskiGoal, e]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hflips_card, nsmul_eq_mul]
    rw [hcostG, mul_zero, Real.exp_zero, hsum_flips]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem : szalinskiGoal N ∈ szalinskiProposals (szalinskiAllB N) := by
      rw [hP_eq]; exact Finset.mem_insert_self _ _
    rw [szalinskiChain, boltzmannChain_apply, boltzmannPMF_apply_eq_exp_div _ _ _ hmem, hZ]
    simp [szalinskiCost]
  · intro w hadj
    rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not] at hadj
    rcases hadj with ⟨i, rfl⟩
    have hmem : SzalinskiTerm.f (Function.update (allTrue N) i (!allTrue N i)) ∈
        szalinskiProposals (szalinskiAllB N) := by
      rw [hP_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [szalinskiChain, boltzmannChain_apply, boltzmannPMF_apply_eq_exp_div _ _ _ hmem, hZ]
    simp [szalinskiCost, szalinskiGoal, e]
  · intro w hnadj
    have hnot : SzalinskiTerm.f w ∉ szalinskiProposals (szalinskiAllB N) := by
      rw [mem_szalinskiProposals_iff]
      intro h
      cases h with
      | flipF _ i =>
        exact hnadj ((SimpleGraph.hypercubeGraph_adj_iff_exists_update_not).mpr ⟨i, rfl⟩)
    rw [szalinskiChain, boltzmannChain_apply]
    exact boltzmannPMF_apply_of_notMem (szalinskiProposals_nonempty hN) szalinskiCost β hnot
  · intro w hw
    have hnot : SzalinskiTerm.g w ∉ szalinskiProposals (szalinskiAllB N) := by
      rw [mem_szalinskiProposals_iff]
      intro h
      cases h with
      | fireRoot => exact hw rfl
    rw [szalinskiChain, boltzmannChain_apply]
    exact boltzmannPMF_apply_of_notMem (szalinskiProposals_nonempty hN) szalinskiCost β hnot

/-- **Exact Survival Coupling (`main.tex:536-539`)**: for every `N ≥ 1`, every inverse temperature
`β : ℝ`, every time `t : ℕ`, and every vertex `v : Fin N → Bool`, the probability that Algorithm 1's
Boltzmann chain avoids `f(b, …, b)` for `t` steps is *identical* to the unbiased hypercube random
walk's survival probability. -/
public theorem szalinski_survival_allB_eq_hypercube {N : ℕ} (hN : 0 < N) (β : ℝ) :
    ∀ (t : ℕ) (v : Fin N → Bool),
      Cslib.Probability.MarkovChain.survival (szalinskiChain hN β) (szalinskiAllB N) t (.f v) =
        Cslib.Probability.MarkovChain.survival
          (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N)) (allTrue N) t v
  | 0, v => by
    by_cases hv : v = allTrue N
    · subst hv
      rw [szalinskiAllB, Cslib.Probability.MarkovChain.survival_self,
        Cslib.Probability.MarkovChain.survival_self]
    · have hne : SzalinskiTerm.f v ≠ szalinskiAllB N := fun h ↦ hv (SzalinskiTerm.f.inj h)
      rw [Cslib.Probability.MarkovChain.survival_zero_of_ne hne,
        Cslib.Probability.MarkovChain.survival_zero_of_ne hv]
  | t + 1, v => by
    by_cases hv : v = allTrue N
    · subst hv
      rw [szalinskiAllB, Cslib.Probability.MarkovChain.survival_self,
        Cslib.Probability.MarkovChain.survival_self]
    · have hne : SzalinskiTerm.f v ≠ szalinskiAllB N := fun h ↦ hv (SzalinskiTerm.f.inj h)
      rw [Cslib.Probability.MarkovChain.survival_succ_of_ne hne,
        Cslib.Probability.MarkovChain.survival_succ_of_ne hv]
      have htr := szalinskiChain_apply_f_of_ne hN β hv
      have hsum_split :
          ∑ y : SzalinskiTerm N,
            szalinskiChain hN β (.f v) y *
              Cslib.Probability.MarkovChain.survival (szalinskiChain hN β)
                (szalinskiAllB N) t y =
          (∑ w : Fin N → Bool,
            szalinskiChain hN β (.f v) (.f w) *
              Cslib.Probability.MarkovChain.survival (szalinskiChain hN β)
                (szalinskiAllB N) t (.f w)) +
          (∑ w : Fin N → Bool,
            szalinskiChain hN β (.f v) (.g w) *
              Cslib.Probability.MarkovChain.survival (szalinskiChain hN β)
                (szalinskiAllB N) t (.g w)) := by
        rw [← Equiv.sum_comp (szalinskiTermEquivSum N).symm, Fintype.sum_sum_type]
        rfl
      rw [hsum_split]
      have hzero :
          ∑ w : Fin N → Bool,
            szalinskiChain hN β (.f v) (.g w) *
              Cslib.Probability.MarkovChain.survival (szalinskiChain hN β)
                (szalinskiAllB N) t (.g w) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [htr.2 w, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [htr.1 w, szalinski_survival_allB_eq_hypercube hN β t w]

/-- Every state in `SzalinskiTerm N` reaches `szalinskiGoal N` with positive probability, so
`hittingTime (szalinskiChain hN β) (szalinskiGoal N) x ≠ ⊤`. -/
public theorem szalinski_hittingTime_goal_ne_top {N : ℕ} (hN : 0 < N) (β : ℝ)
    (x : SzalinskiTerm N) :
    Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hN β) (szalinskiGoal N) x ≠ ⊤ := by
  refine Cslib.Probability.MarkovChain.hittingTime_ne_top (S := Set.univ)
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun y _ ↦ ?_) (Set.mem_univ x)
  have hstep_pos : ∀ a b, SzalinskiStep a b → szalinskiChain hN β a b ≠ 0 := by
    intro a b hab
    rw [szalinskiChain, boltzmannChain_apply]
    exact (boltzmannPMF_pos_of_mem (szalinskiProposals_nonempty hN) szalinskiCost β
      ((mem_szalinskiProposals_iff a b).mpr hab)).ne'
  have href_pos : ∀ a b, Refines SzalinskiStep a b →
      Relation.ReflTransGen (fun u w ↦ szalinskiChain hN β u w ≠ 0) a b := by
    intro a b hr
    rw [refines_iff] at hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact Relation.ReflTransGen.tail ih (hstep_pos _ _ hst)
  cases y with
  | f v =>
    exact href_pos _ _ (refines_trans (refines_szalinski_f v (allTrue N))
      (refines_single SzalinskiStep.fireRoot))
  | g v =>
    exact href_pos _ _ (refines_szalinski_g v (allTrue N))

/-- Exact decomposition of the goal hitting time through `szalinskiAllB N`: for every `v`,
`hittingTime P (goal) (.f v) = hittingTime (randomWalk Q_N) allTrue v + hittingTime P (goal) allB`,
and `hittingTime P (goal) allB = 1 + N * exp(-(β / 2)) * 2 ^ N`. -/
public theorem szalinski_hittingTime_goal_from_allB {N : ℕ} (hN : 0 < N) (β : ℝ) :
    (∀ v : Fin N → Bool,
      Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hN β) (szalinskiGoal N) (.f v) =
        Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N)) (allTrue N) v +
        Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hN β) (szalinskiGoal N)
          (szalinskiAllB N)) ∧
    Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hN β) (szalinskiGoal N)
      (szalinskiAllB N) =
      ENNReal.ofReal (1 + (N : ℝ) * Real.exp (-(β / 2)) * (2 ^ N : ℝ)) := by
  let P := szalinskiChain hN β
  let G := SimpleGraph.hypercubeGraph N
  let T : (Fin N → Bool) → ℝ := fun v ↦
    (Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f v)).toReal
  let H : (Fin N → Bool) → ℝ := fun v ↦
    (Cslib.Probability.MarkovChain.hittingTime (Cslib.Probability.MarkovChain.randomWalk G)
      (allTrue N) v).toReal
  let Tstar : ℝ := T (allTrue N)
  -- Step 1: T v = H v + Tstar for every v : Fin N → Bool (by discrete harmonic uniqueness)
  have hdecomp : ∀ v : Fin N → Bool, T v = H v + Tstar := by
    have hdiff : ∀ v : Fin N → Bool, T v - (H v + Tstar) = 0 := by
      refine harmonic_eq_zero_of_connected (SimpleGraph.connected_hypercubeGraph N) (allTrue N) _
        ?_ ?_
      · have hHall : H (allTrue N) = 0 := by
          simp [H, Cslib.Probability.MarkovChain.hittingTime_self]
        simp [Tstar, hHall]
      · intro v hv
        have hfv_ne : SzalinskiTerm.f v ≠ szalinskiGoal N := by
          simp [szalinskiGoal]
        have hrecP := Cslib.Probability.MarkovChain.hittingTime_eq_of_ne (P := P) hfv_ne
        have htr := szalinskiChain_apply_f_of_ne hN β hv
        have hsum_split :
            ∑ y : SzalinskiTerm N,
              P (.f v) y * Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) y =
            ∑ w : Fin N → Bool,
              Cslib.Probability.MarkovChain.randomWalk G v w *
                Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) := by
          rw [← Equiv.sum_comp (szalinskiTermEquivSum N).symm, Fintype.sum_sum_type]
          have hzero :
              ∑ w : Fin N → Bool,
                P (.f v) (.g w) *
                  Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.g w) = 0 := by
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            rw [htr.2 w, zero_mul]
          dsimp only [szalinskiTermEquivSum, Equiv.coe_fn_symm_mk]
          rw [hzero, add_zero]
          exact Finset.sum_congr rfl fun w _ ↦ by rw [htr.1 w]
        rw [hsum_split] at hrecP
        have hdeg : 0 < G.degree v := by
          rw [SimpleGraph.degree_hypercubeGraph]; exact hN
        have hsum_nb :
            ∑ w : Fin N → Bool,
              Cslib.Probability.MarkovChain.randomWalk G v w *
                Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) =
            ((N : ℝ≥0∞)⁻¹) * ∑ w ∈ G.neighborFinset v,
              Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) := by
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
          · refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [Cslib.Probability.MarkovChain.randomWalk_apply_of_adj
              ((SimpleGraph.mem_neighborFinset G v w).mp hw), SimpleGraph.degree_hypercubeGraph]
          · intro w _ hw
            rw [Cslib.Probability.MarkovChain.randomWalk_apply_of_not_adj hdeg
              (by simpa [SimpleGraph.mem_neighborFinset] using hw), zero_mul]
        rw [hsum_nb] at hrecP
        have hfinP : ∀ w,
            Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) ≠ ⊤ :=
          fun w ↦ szalinski_hittingTime_goal_ne_top hN β (.f w)
        have hsum_fin :
            ∑ w ∈ G.neighborFinset v,
              Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun w _ ↦ hfinP w
        have hterm_fin :
            ((N : ℝ≥0∞)⁻¹) * ∑ w ∈ G.neighborFinset v,
              Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')) hsum_fin
        have htoR := congrArg ENNReal.toReal hrecP
        rw [ENNReal.toReal_add ENNReal.one_ne_top hterm_fin, ENNReal.toReal_one,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun w _ ↦ hfinP w)] at htoR
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hTP : (N : ℝ) * T v = (N : ℝ) + ∑ w ∈ G.neighborFinset v, T w := by
          calc
            (N : ℝ) * T v = (N : ℝ) * (1 + (N : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, T w) := by
              exact congrArg ((N : ℝ) * ·) htoR
            _ = (N : ℝ) + ∑ w ∈ G.neighborFinset v, T w := by field_simp [hNR]
        have hHP := hittingTime_randomWalk_real_eq (SimpleGraph.connected_hypercubeGraph N) hv
        rw [SimpleGraph.degree_hypercubeGraph] at hHP
        have hcard_nb : ((G.neighborFinset v).card : ℝ) = (N : ℝ) := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_hypercubeGraph]
        rw [SimpleGraph.degree_hypercubeGraph, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, hcard_nb, mul_sub, mul_add, hTP]
        change (N : ℝ) + ∑ w ∈ G.neighborFinset v, T w - ((N : ℝ) * H v + (N : ℝ) * Tstar) =
          ∑ w ∈ G.neighborFinset v, T w - (∑ w ∈ G.neighborFinset v, H w + (N : ℝ) * Tstar)
        change (N : ℝ) * H v = (N : ℝ) + ∑ w ∈ G.neighborFinset v, H w at hHP
        linarith
    intro v
    exact sub_eq_zero.mp (hdiff v)
  -- Step 2: Solve for Tstar = 1 + N * exp(-(β / 2)) * 2 ^ N
  let e : ℝ := Real.exp (-(β / 2))
  have he_pos : 0 < e := Real.exp_pos _
  have hden_pos : 0 < 1 + (N : ℝ) * e := by positivity
  have hTstar_eq : Tstar = 1 + (N : ℝ) * e * (2 ^ N : ℝ) := by
    have hallB_ne : szalinskiAllB N ≠ szalinskiGoal N := by
      simp [szalinskiAllB, szalinskiGoal]
    have hrecA := Cslib.Probability.MarkovChain.hittingTime_eq_of_ne (P := P) hallB_ne
    have hallB_tr := szalinskiChain_apply_allB hN β
    have hsum_allB :
        ∑ y : SzalinskiTerm N,
          P (szalinskiAllB N) y * Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) y =
        ∑ w ∈ G.neighborFinset (allTrue N),
          ENNReal.ofReal (e / (1 + (N : ℝ) * e)) *
            Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) := by
      rw [← Equiv.sum_comp (szalinskiTermEquivSum N).symm, Fintype.sum_sum_type]
      dsimp only [szalinskiTermEquivSum, Equiv.coe_fn_symm_mk]
      have hg_zero :
          ∑ w : Fin N → Bool,
            P (szalinskiAllB N) (.g w) *
              Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.g w) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hw : w = allTrue N
        · subst hw
          change P (szalinskiAllB N) (szalinskiGoal N) *
            Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (szalinskiGoal N) = 0
          rw [Cslib.Probability.MarkovChain.hittingTime_self, mul_zero]
        · rw [hallB_tr.2.2.2 w hw, zero_mul]
      rw [hg_zero, add_zero,
        ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset (allTrue N)))]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [hallB_tr.2.1 w ((SimpleGraph.mem_neighborFinset G (allTrue N) w).mp hw)]
      · intro w _ hw
        have hnadj : ¬ G.Adj (allTrue N) w := by
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact hw
        rw [hallB_tr.2.2.1 w hnadj, zero_mul]
    rw [hsum_allB] at hrecA
    have hfin_terms : ∀ w ∈ G.neighborFinset (allTrue N),
        ENNReal.ofReal (e / (1 + (N : ℝ) * e)) *
          Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w) ≠ ⊤ :=
      fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (szalinski_hittingTime_goal_ne_top hN β (.f w))
    have htoR := congrArg ENNReal.toReal hrecA
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr hfin_terms),
      ENNReal.toReal_one, ENNReal.toReal_sum hfin_terms] at htoR
    have hsum_nb :
        ∑ w ∈ G.neighborFinset (allTrue N),
          (ENNReal.ofReal (e / (1 + (N : ℝ) * e)) *
            Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w)).toReal =
        (N : ℝ) * (e / (1 + (N : ℝ) * e)) * (((2 ^ N : ℝ) - 1) + Tstar) := by
      have hterm : ∀ w ∈ G.neighborFinset (allTrue N),
          (ENNReal.ofReal (e / (1 + (N : ℝ) * e)) *
            Cslib.Probability.MarkovChain.hittingTime P (szalinskiGoal N) (.f w)).toReal =
          (e / (1 + (N : ℝ) * e)) * (((2 ^ N : ℝ) - 1) + Tstar) := by
        intro w hw
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg he_pos.le hden_pos.le)]
        congr 1
        have hadj := (SimpleGraph.mem_neighborFinset G (allTrue N) w).mp hw
        have hwt_w : hammingWeight w = N - 1 := by
          rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not] at hadj
          rcases hadj with ⟨i, rfl⟩
          exact hammingWeight_update_allTrue N i
        have hHw : H w = (2 ^ N : ℝ) - 1 := by
          have hex := hittingTime_hypercube_exact hN w
          have := congrArg ENNReal.toReal hex
          rw [hwt_w, hypercubeHittingFormula_pred hN] at this
          have hnn : 0 ≤ (2 ^ N : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (2 ^ N : ℝ) := one_le_pow₀ (by norm_num)
            linarith
          rw [ENNReal.toReal_ofReal hnn] at this
          exact this
        change T w = ((2 ^ N : ℝ) - 1) + Tstar
        rw [hdecomp w, hHw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_hypercubeGraph,
        nsmul_eq_mul, mul_assoc]
    rw [hsum_nb] at htoR
    have hmul : (1 + (N : ℝ) * e) * Tstar =
        (1 + (N : ℝ) * e) *
          (1 + (N : ℝ) * (e / (1 + (N : ℝ) * e)) * (((2 ^ N : ℝ) - 1) + Tstar)) :=
      congrArg ((1 + (N : ℝ) * e) * ·) htoR
    have hsimp :
        (1 + (N : ℝ) * e) *
          (1 + (N : ℝ) * (e / (1 + (N : ℝ) * e)) * (((2 ^ N : ℝ) - 1) + Tstar)) =
        (1 + (N : ℝ) * e) + (N : ℝ) * e * (((2 ^ N : ℝ) - 1) + Tstar) := by
      field_simp [hden_pos.ne']
    rw [hsimp] at hmul
    linarith
  constructor
  · intro v
    rw [← ENNReal.ofReal_toReal (szalinski_hittingTime_goal_ne_top hN β (.f v)),
      ← ENNReal.ofReal_toReal (Cslib.Probability.MarkovChain.hittingTime_randomWalk_ne_top
        (SimpleGraph.connected_hypercubeGraph N) (allTrue N) v),
      ← ENNReal.ofReal_toReal (szalinski_hittingTime_goal_ne_top hN β (szalinskiAllB N)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact congrArg ENNReal.ofReal (hdecomp v)
  · rw [← ENNReal.ofReal_toReal (szalinski_hittingTime_goal_ne_top hN β (szalinskiAllB N))]
    exact congrArg ENNReal.ofReal hTstar_eq

/-- **Exact Expected Hitting Time to `g(b, …, b)` (`main.tex:536-539`)**: for every arity `N ≥ 1`
and every inverse temperature `β : ℝ`, the expected hitting time of `szalinskiGoal N = g(b, …, b)`
from `szalinskiStart N = f(a, …, a)` under Algorithm 1's Boltzmann Markov chain is
`hypercubeHittingFormula N 0 + 1 + N * exp(-(β / 2)) * 2 ^ N`. -/
public theorem szalinski_hittingTime_goal_eq {N : ℕ} (hN : 0 < N) (β : ℝ) :
    Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hN β) (szalinskiGoal N)
      (szalinskiStart N) =
    ENNReal.ofReal
      (hypercubeHittingFormula N 0 + 1 + (N : ℝ) * Real.exp (-(β / 2)) * (2 ^ N : ℝ)) := by
  have hpair := szalinski_hittingTime_goal_from_allB hN β
  rw [szalinskiStart, hpair.1 (allFalse N), hpair.2, hittingTime_hypercube_exact hN (allFalse N),
    hammingWeight_allFalse]
  have hnn1 : 0 ≤ hypercubeHittingFormula N 0 := hypercubeHittingFormula_nonneg N 0
  have hnn2 : 0 ≤ 1 + (N : ℝ) * Real.exp (-(β / 2)) * (2 ^ N : ℝ) := by positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2, add_assoc]

/-- **Exponential Lower Bound for Stochastic Search on Szalinski (`main.tex:536`)**: for every
arity `N ≥ 2` and every inverse temperature `β : ℝ`, reaching `f(b, …, b)` from `f(a, …, a)`
requires expected time at least `2 ^ N`, and reaching `g(b, …, b)` requires expected time at
least `2 ^ N + 1`. -/
public theorem szalinski_exponential_lower_bounds {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    ((2 ^ N : ℝ≥0∞) ≤
        Cslib.Probability.MarkovChain.hittingTime
          (szalinskiChain (by omega : 0 < N) β) (szalinskiAllB N) (szalinskiStart N)) ∧
    ((2 ^ N + 1 : ℝ≥0∞) ≤
        Cslib.Probability.MarkovChain.hittingTime
          (szalinskiChain (by omega : 0 < N) β) (szalinskiGoal N) (szalinskiStart N)) := by
  have hpos : 0 < N := by omega
  have hlow := hypercubeHittingFormula_lower hN
  have hpair := szalinski_hittingTime_goal_from_allB hpos β
  have hex := szalinski_hittingTime_goal_eq hpos β
  have htri := Cslib.Probability.MarkovChain.hittingTime_le_add (P := szalinskiChain hpos β)
    (szalinskiAllB N) (szalinskiGoal N) (szalinskiStart N)
  have hpow_eq : (2 ^ N : ℝ≥0∞) = ENNReal.ofReal (2 ^ N : ℝ) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hhc_ge : (2 ^ N : ℝ≥0∞) ≤
      Cslib.Probability.MarkovChain.hittingTime
        (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N))
        (allTrue N) (allFalse N) := by
    rw [hittingTime_hypercube_exact hpos (allFalse N), hammingWeight_allFalse, hpow_eq]
    exact ENNReal.ofReal_le_ofReal hlow
  have hallB_ge : (2 ^ N : ℝ≥0∞) ≤
      Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hpos β)
        (szalinskiAllB N) (szalinskiStart N) := by
    have hle_sum :
        Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N))
          (allTrue N) (allFalse N) +
        Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hpos β)
          (szalinskiGoal N) (szalinskiAllB N) ≤
        Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hpos β)
          (szalinskiAllB N) (szalinskiStart N) +
        Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hpos β)
          (szalinskiGoal N) (szalinskiAllB N) := by
      rw [← hpair.1 (allFalse N)]
      exact htri
    have hfin := szalinski_hittingTime_goal_ne_top hpos β (szalinskiAllB N)
    exact hhc_ge.trans ((ENNReal.add_le_add_iff_right hfin).mp hle_sum)
  have hgoal_ge : (2 ^ N + 1 : ℝ≥0∞) ≤
      Cslib.Probability.MarkovChain.hittingTime (szalinskiChain hpos β)
        (szalinskiGoal N) (szalinskiStart N) := by
    rw [hex]
    have h1 : (2 ^ N + 1 : ℝ≥0∞) = ENNReal.ofReal ((2 ^ N : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_nn : 0 ≤ (N : ℝ) * Real.exp (-(β / 2)) * (2 ^ N : ℝ) := by positivity
    linarith
  exact ⟨hallB_ge, hgoal_ge⟩

/-- **Combined Separation Theorem (`main.tex:532-539`)**: for every arity `N ≥ 2` and every
inverse temperature `β : ℝ`:
1. EqSat fails to solve `f(a,…,a) = g(b,…,b)` in 1 iteration, and solves it in exactly 2
   iterations (independent of `N`);
2. The unbiased hypercube hitting time of `f(b,…,b)` from `f(a,…,a)` lies in `[2^N, 2 * 2^N]`;
3. Algorithm 1's Boltzmann stochastic search requires expected time at least `2^N` to reach
   `f(b,…,b)` and at least `2^N + 1` to reach `g(b,…,b)`. -/
public theorem szalinski_eqsat_vs_stochastic_separation {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    (¬ SzReprTerm (szEqsatStep (szInitialEGraph N)) 1 (szalinskiGoal N)) ∧
    (SzReprTerm (szEqsatStep^[2] (szInitialEGraph N)) 1 (szalinskiStart N) ∧
      SzReprTerm (szEqsatStep^[2] (szInitialEGraph N)) 1 (szalinskiGoal N)) ∧
    ((2 ^ N : ℝ) ≤ hypercubeHittingFormula N 0 ∧
      hypercubeHittingFormula N 0 ≤ 2 * (2 ^ N : ℝ)) ∧
    ((2 ^ N : ℝ≥0∞) ≤
      Cslib.Probability.MarkovChain.hittingTime
        (szalinskiChain (by omega : 0 < N) β) (szalinskiAllB N) (szalinskiStart N)) ∧
    ((2 ^ N + 1 : ℝ≥0∞) ≤
      Cslib.Probability.MarkovChain.hittingTime
        (szalinskiChain (by omega : 0 < N) β) (szalinskiGoal N) (szalinskiStart N)) := by
  have hpos : 0 < N := by omega
  have hsep := szalinski_exponential_lower_bounds hN β
  exact ⟨(szEqsat_not_solved_in_one_iteration hpos).2,
    szEqsat_solves_in_two_iterations N,
    ⟨hypercubeHittingFormula_lower hN, hypercubeHittingFormula_upper hpos⟩,
    hsep.1, hsep.2⟩

end Papers.arxiv_2605_19005

end
