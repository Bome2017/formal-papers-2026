module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.TreeLikeSpace
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Finset.Card

/-!
# Pebbling Formulas and Tree-Like Clause Space of `Peb_G[∨]`

This module defines the unlifted pebbling formula `Peb_G`, its literal negation `\widehat{Peb_G}`,
and the OR- and XOR-lifted pebbling formulas `Peb_G[∨]` and `Peb_G[⊕]`, establishes their
unsatisfiability and semantic lifting identities, and proves Theorem `thm:tree-cs-peb`:
`treeClauseSpace (Peb_G[∨]) = Θ(Blue(G))` (precisely
`Blue(G, z) + 1 ≤ T-CS(Peb_G[∨]) ≤ max 3 (Blue(G, z) + 1)`).

## Main definitions

* `Papers.arxiv_2608_06443.negateClause`, `Papers.arxiv_2608_06443.negateCNF`: literal
  negation of clauses and CNF formulas.
* `Papers.arxiv_2608_06443.liftOrClause`, `Papers.arxiv_2608_06443.liftOrCNF`: OR-lifting
  `F[∨]` over `V × Bool`.
* `Papers.arxiv_2608_06443.liftXorClause`, `Papers.arxiv_2608_06443.liftXorCNF`: XOR-lifting
  `F[⊕]` over `V × Bool`.
* `Papers.arxiv_2608_06443.pebFormula`, `Papers.arxiv_2608_06443.pebFormulaNeg`,
  `Papers.arxiv_2608_06443.pebOr`, `Papers.arxiv_2608_06443.pebXor`: the four pebbling
  formula families.

## Main results

* `Papers.arxiv_2608_06443.eval_liftOrCNF`, `Papers.arxiv_2608_06443.eval_liftXorCNF`:
  semantic evaluation identities for OR- and XOR-lifting.
* `Papers.arxiv_2608_06443.not_satisfiable_pebFormula`,
  `Papers.arxiv_2608_06443.not_satisfiable_pebOr`,
  `Papers.arxiv_2608_06443.not_satisfiable_pebXor`: unsatisfiability on finite acyclic digraphs.
* `Papers.arxiv_2608_06443.treeClauseSpace_pebOr_bounds`: Theorem `thm:tree-cs-peb`,
  `Blue(G, z) + 1 ≤ T-CS(Peb_G[∨]) ≤ max 3 (Blue(G, z) + 1)`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section PebblingFormulas

variable {V : Type*}

/-- Negating every literal in a clause. -/
@[expose] def negateClause (c : Clause V) : Clause V :=
  c.map fun l => (l.1, !l.2)

/-- List-map characterization of `negateClause`. -/
theorem negateClause_eq_map (c : Clause V) : negateClause c = c.map fun l => (l.1, !l.2) := rfl

/-- Negating every literal in every clause of a CNF formula (`\widehat{F}`). -/
@[expose] def negateCNF (φ : CNF V) : CNF V :=
  φ.map negateClause

/-- List-map characterization of `negateCNF`. -/
theorem negateCNF_eq_map (φ : CNF V) : negateCNF φ = φ.map negateClause := rfl

/-- OR-lifting of a single clause `C` into `C[∨]` over `V × Bool`: each positive literal `v`
expands to `v_false ∨ v_true`, and each negative literal `¬u` branches over `¬u_false` and
`¬u_true`. -/
@[expose] def liftOrClause : Clause V → CNF (V × Bool)
  | [] => [[]]
  | (v, true) :: rest =>
      (liftOrClause rest).map fun c => ((v, false), true) :: ((v, true), true) :: c
  | (v, false) :: rest =>
      (liftOrClause rest).map (fun c => ((v, false), false) :: c) ++
      (liftOrClause rest).map (fun c => ((v, true), false) :: c)

/-- Base equation for `liftOrClause` on the empty clause. -/
theorem liftOrClause_nil : liftOrClause ([] : Clause V) = [[]] := rfl

/-- Positive-literal step equation for `liftOrClause`. -/
theorem liftOrClause_cons_true (v : V) (rest : Clause V) :
    liftOrClause ((v, true) :: rest) =
      (liftOrClause rest).map fun c => ((v, false), true) :: ((v, true), true) :: c := rfl

/-- Negative-literal step equation for `liftOrClause`. -/
theorem liftOrClause_cons_false (v : V) (rest : Clause V) :
    liftOrClause ((v, false) :: rest) =
      (liftOrClause rest).map (fun c => ((v, false), false) :: c) ++
      (liftOrClause rest).map (fun c => ((v, true), false) :: c) := rfl

/-- OR-lifting `F[∨]` of a CNF formula `F`. -/
@[expose] def liftOrCNF (φ : CNF V) : CNF (V × Bool) :=
  φ.flatMap liftOrClause

/-- FlatMap characterization of `liftOrCNF`. -/
theorem liftOrCNF_eq_flatMap (φ : CNF V) : liftOrCNF φ = φ.flatMap liftOrClause := rfl

/-- XOR-lifting of a single clause `C` into `C[⊕]` over `V × Bool`. -/
@[expose] def liftXorClause : Clause V → CNF (V × Bool)
  | [] => [[]]
  | (v, true) :: rest =>
      (liftXorClause rest).map (fun c => ((v, false), true) :: ((v, true), true) :: c) ++
      (liftXorClause rest).map (fun c => ((v, false), false) :: ((v, true), false) :: c)
  | (v, false) :: rest =>
      (liftXorClause rest).map (fun c => ((v, false), true) :: ((v, true), false) :: c) ++
      (liftXorClause rest).map (fun c => ((v, false), false) :: ((v, true), true) :: c)

/-- Base equation for `liftXorClause` on the empty clause. -/
theorem liftXorClause_nil : liftXorClause ([] : Clause V) = [[]] := rfl

/-- Positive-literal step equation for `liftXorClause`. -/
theorem liftXorClause_cons_true (v : V) (rest : Clause V) :
    liftXorClause ((v, true) :: rest) =
      (liftXorClause rest).map (fun c => ((v, false), true) :: ((v, true), true) :: c) ++
      (liftXorClause rest).map (fun c => ((v, false), false) :: ((v, true), false) :: c) := rfl

/-- Negative-literal step equation for `liftXorClause`. -/
theorem liftXorClause_cons_false (v : V) (rest : Clause V) :
    liftXorClause ((v, false) :: rest) =
      (liftXorClause rest).map (fun c => ((v, false), true) :: ((v, true), false) :: c) ++
      (liftXorClause rest).map (fun c => ((v, false), false) :: ((v, true), true) :: c) := rfl

/-- XOR-lifting `F[⊕]` of a CNF formula `F`. -/
@[expose] def liftXorCNF (φ : CNF V) : CNF (V × Bool) :=
  φ.flatMap liftXorClause

/-- FlatMap characterization of `liftXorCNF`. -/
theorem liftXorCNF_eq_flatMap (φ : CNF V) : liftXorCNF φ = φ.flatMap liftXorClause := rfl

/-- Helper: prepending a single literal to every clause of a CNF. -/
private theorem eval_map_cons_literal {W : Type*} (l : Literal W) (ψ : CNF W) (σ : W → Bool) :
    CNF.eval σ (ψ.map (l :: ·)) = ((σ l.1 == l.2) || CNF.eval σ ψ) := by
  induction ψ with
  | nil => simp [CNF.eval]
  | cons c rest ih =>
    simp only [List.map_cons, CNF.eval, List.all_cons, Clause.eval, List.any_cons,
      Literal.eval] at ih ⊢
    rw [ih]
    cases σ l.1 <;> cases l.2 <;> simp

/-- Helper: prepending two literals to every clause of a CNF. -/
private theorem eval_map_cons2_literal {W : Type*} (l₁ l₂ : Literal W) (ψ : CNF W)
    (σ : W → Bool) :
    CNF.eval σ (ψ.map fun c => l₁ :: l₂ :: c) =
      ((σ l₁.1 == l₁.2) || (σ l₂.1 == l₂.2) || CNF.eval σ ψ) := by
  have h1 : ψ.map (fun c => l₁ :: l₂ :: c) = (ψ.map (l₂ :: ·)).map (l₁ :: ·) := by
    rw [List.map_map]; rfl
  rw [h1, eval_map_cons_literal, eval_map_cons_literal, Bool.or_assoc]

/-- Semantic equivalence of `liftOrClause`: `C[∨]` evaluates identically to `C` under
`v ↦ σ (v, false) || σ (v, true)`. -/
theorem eval_liftOrClause (c : Clause V) (σ : V × Bool → Bool) :
    CNF.eval σ (liftOrClause c) = Clause.eval (fun v => σ (v, false) || σ (v, true)) c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨v, _ | _⟩
    · simp only [liftOrClause, CNF.eval, List.all_append]
      change (CNF.eval σ ((liftOrClause rest).map (((v, false), false) :: ·)) &&
          CNF.eval σ ((liftOrClause rest).map (((v, true), false) :: ·))) = _
      rw [eval_map_cons_literal, eval_map_cons_literal, ih]
      simp only [Clause.eval, List.any_cons, Literal.eval]
      cases σ (v, false) <;> cases σ (v, true) <;> simp
    · simp only [liftOrClause]
      rw [eval_map_cons2_literal, ih]
      simp only [Clause.eval, List.any_cons, Literal.eval]
      cases σ (v, false) <;> cases σ (v, true) <;> simp

/-- Semantic equivalence of `liftOrCNF`. -/
theorem eval_liftOrCNF (φ : CNF V) (σ : V × Bool → Bool) :
    CNF.eval σ (liftOrCNF φ) = CNF.eval (fun v => σ (v, false) || σ (v, true)) φ := by
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    simp only [liftOrCNF, List.flatMap_cons, CNF.eval, List.all_append]
    change (CNF.eval σ (liftOrClause c) && CNF.eval σ (liftOrCNF rest)) = _
    rw [eval_liftOrClause, ih]
    simp [CNF.eval]

/-- Semantic equivalence of `liftXorClause`. -/
theorem eval_liftXorClause (c : Clause V) (σ : V × Bool → Bool) :
    CNF.eval σ (liftXorClause c) = Clause.eval (fun v => xor (σ (v, false)) (σ (v, true))) c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨v, _ | _⟩
    · simp only [liftXorClause, CNF.eval, List.all_append]
      change (CNF.eval σ ((liftXorClause rest).map
            fun c' => ((v, false), true) :: ((v, true), false) :: c') &&
          CNF.eval σ ((liftXorClause rest).map
            fun c' => ((v, false), false) :: ((v, true), true) :: c')) = _
      rw [eval_map_cons2_literal, eval_map_cons2_literal, ih]
      simp only [Clause.eval, List.any_cons, Literal.eval]
      cases σ (v, false) <;> cases σ (v, true) <;> simp
    · simp only [liftXorClause, CNF.eval, List.all_append]
      change (CNF.eval σ ((liftXorClause rest).map
            fun c' => ((v, false), true) :: ((v, true), true) :: c') &&
          CNF.eval σ ((liftXorClause rest).map
            fun c' => ((v, false), false) :: ((v, true), false) :: c')) = _
      rw [eval_map_cons2_literal, eval_map_cons2_literal, ih]
      simp only [Clause.eval, List.any_cons, Literal.eval]
      cases σ (v, false) <;> cases σ (v, true) <;> simp

/-- Semantic equivalence of `liftXorCNF`. -/
theorem eval_liftXorCNF (φ : CNF V) (σ : V × Bool → Bool) :
    CNF.eval σ (liftXorCNF φ) = CNF.eval (fun v => xor (σ (v, false)) (σ (v, true))) φ := by
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    simp only [liftXorCNF, List.flatMap_cons, CNF.eval, List.all_append]
    change (CNF.eval σ (liftXorClause c) && CNF.eval σ (liftXorCNF rest)) = _
    rw [eval_liftXorClause, ih]
    simp [CNF.eval]

/-- The immediate predecessors of `v` in a finite digraph `G` as a list. -/
@[expose] noncomputable def predList [Fintype V] (G : Digraph V) (v : V) : List V :=
  (@Finset.filter _ (fun u => G.Adj u v) (Classical.decPred _) Finset.univ).toList

/-- `predList G v` has no duplicate elements. -/
theorem nodup_predList [Fintype V] (G : Digraph V) (v : V) : (predList G v).Nodup := by
  classical
  exact Finset.nodup_toList _

/-- Membership in `predList G v` is equivalent to `G.Adj u v`. -/
theorem mem_predList [Fintype V] (G : Digraph V) {u v : V} :
    u ∈ predList G v ↔ G.Adj u v := by
  classical
  simp [predList]

/-- The Horn pebbling clause `⋁_{u → v} ¬u ∨ v` for vertex `v` in `G`. -/
@[expose] noncomputable def pebClause [Fintype V] (G : Digraph V) (v : V) : Clause V :=
  (predList G v).map (fun u => (u, false)) ++ [(v, true)]

/-- Append characterization of `pebClause`. -/
theorem pebClause_eq_append [Fintype V] (G : Digraph V) (v : V) :
    pebClause G v = (predList G v).map (fun u => (u, false)) ++ [(v, true)] := rfl

/-- The **pebbling formula** `Peb_G` for a finite digraph `G` with sink `z`. -/
@[expose] noncomputable def pebFormula [Fintype V] (G : Digraph V) (z : V) : CNF V :=
  [(z, false)] :: (Finset.univ : Finset V).toList.map (pebClause G)

/-- Cons characterization of `pebFormula`. -/
theorem pebFormula_eq_cons [Fintype V] (G : Digraph V) (z : V) :
    pebFormula G z = [(z, false)] :: (Finset.univ : Finset V).toList.map (pebClause G) := rfl

/-- The **negated pebbling formula** `\widehat{Peb_G}` obtained by flipping every literal of
`Peb_G`. -/
@[expose] noncomputable def pebFormulaNeg [Fintype V] (G : Digraph V) (z : V) : CNF V :=
  negateCNF (pebFormula G z)

/-- Characterization of `pebFormulaNeg` via `negateCNF`. -/
theorem pebFormulaNeg_eq_negateCNF [Fintype V] (G : Digraph V) (z : V) :
    pebFormulaNeg G z = negateCNF (pebFormula G z) := rfl

/-- The **OR-lifted pebbling formula** `Peb_G[∨]`. -/
@[expose] noncomputable def pebOr [Fintype V] (G : Digraph V) (z : V) : CNF (V × Bool) :=
  liftOrCNF (pebFormula G z)

/-- Characterization of `pebOr` via `liftOrCNF`. -/
theorem pebOr_eq_liftOrCNF [Fintype V] (G : Digraph V) (z : V) :
    pebOr G z = liftOrCNF (pebFormula G z) := rfl

/-- The **XOR-lifted pebbling formula** `Peb_G[⊕]`. -/
@[expose] noncomputable def pebXor [Fintype V] (G : Digraph V) (z : V) : CNF (V × Bool) :=
  liftXorCNF (pebFormula G z)

/-- Characterization of `pebXor` via `liftXorCNF`. -/
theorem pebXor_eq_liftXorCNF [Fintype V] (G : Digraph V) (z : V) :
    pebXor G z = liftXorCNF (pebFormula G z) := rfl

/-- `pebFormula G z` is unsatisfiable on any finite acyclic digraph `G`. -/
theorem not_satisfiable_pebFormula [Fintype V] {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    ¬ (pebFormula G z).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hall : ∀ v : V, σ v = true := by
    intro v
    induction v using hG.induction with
    | _ v ih =>
      have hmem : pebClause G v ∈ pebFormula G z :=
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), rfl⟩)
      obtain ⟨l, hl, htrue⟩ := (Clause.eval_eq_true_iff σ _).1 (hσ _ hmem)
      simp only [pebClause, List.mem_append, List.mem_map, List.mem_singleton] at hl
      rcases hl with ⟨u, hu, rfl⟩ | rfl
      · have huv : G.Adj u v := (mem_predList G).1 hu
        have := ih u huv
        simp [this] at htrue
      · simpa using htrue
  have hz := (Clause.eval_eq_true_iff σ [(z, false)]).1 (hσ _ List.mem_cons_self)
  obtain ⟨l, hl, htrue⟩ := hz
  rw [List.mem_singleton.1 hl] at htrue
  have := hall z
  simp [this] at htrue

/-- `pebFormulaNeg G z` is unsatisfiable on any finite acyclic digraph `G`. -/
theorem not_satisfiable_pebFormulaNeg [Fintype V] {G : Digraph V} (hG : WellFounded G.Adj)
    (z : V) : ¬ (pebFormulaNeg G z).Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine not_satisfiable_pebFormula hG z ⟨fun v => !σ v, ?_⟩
  rw [CNF.eval_eq_true_iff] at hσ ⊢
  intro c hc
  obtain ⟨l, hl, ht⟩ := (Clause.eval_eq_true_iff σ _).1
    (hσ (negateClause c) (List.mem_map.2 ⟨c, hc, rfl⟩))
  rcases List.mem_map.1 hl with ⟨l', hl', rfl⟩
  refine (Clause.eval_eq_true_iff _ _).2 ⟨l', hl', ?_⟩
  cases h1 : σ l'.1 <;> cases h2 : l'.2 <;> simp_all

/-- `pebOr G z` is unsatisfiable on any finite acyclic digraph `G`. -/
theorem not_satisfiable_pebOr [Fintype V] {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    ¬ (pebOr G z).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [pebOr, eval_liftOrCNF] at hσ
  exact not_satisfiable_pebFormula hG z ⟨_, hσ⟩

/-- `pebXor G z` is unsatisfiable on any finite acyclic digraph `G`. -/
theorem not_satisfiable_pebXor [Fintype V] {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    ¬ (pebXor G z).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [pebXor, eval_liftXorCNF] at hσ
  exact not_satisfiable_pebFormula hG z ⟨_, hσ⟩

private theorem nil_notMem_liftOrClause {c : Clause V} (hc : c ≠ []) : [] ∉ liftOrClause c := by
  cases c with
  | nil => exact (hc rfl).elim
  | cons l rest =>
    rcases l with ⟨v, _ | _⟩ <;> simp [liftOrClause]

/-- The empty clause does not belong to `pebOr G z`. -/
theorem nil_notMem_pebOr [Fintype V] (G : Digraph V) (z : V) : [] ∉ pebOr G z := by
  simp only [pebOr, liftOrCNF, List.mem_flatMap, not_exists, not_and]
  intro c hc
  apply nil_notMem_liftOrClause
  rcases List.mem_cons.1 hc with rfl | hrest
  · simp
  · rcases List.mem_map.1 hrest with ⟨v, _, rfl⟩
    simp [pebClause]

private theorem exists_falsified_liftOr_pebClause (ρ : V × Bool → Option Bool) (v : V)
    (hv0 : ρ (v, false) = some false) (hv1 : ρ (v, true) = some false) :
    ∀ (us : List V),
      (∀ u ∈ us, ρ (u, false) = some true ∨ ρ (u, true) = some true) →
      ∃ c ∈ liftOrClause (us.map (·, false) ++ [(v, true)]), Clause.FalsifiedBy ρ c := by
  intro us
  induction us with
  | nil =>
    intro _
    refine ⟨[((v, false), true), ((v, true), true)], ?_, fun l hl => ?_⟩
    · simp [liftOrClause]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [hv0, hv1]
  | cons u rest ih =>
    intro hus
    obtain ⟨c, hc, hcf⟩ := ih fun w hw => hus w (List.mem_cons_of_mem _ hw)
    rcases hus u List.mem_cons_self with hu0 | hu1
    · refine ⟨((u, false), false) :: c, ?_, fun l hl => ?_⟩
      · simp only [List.map_cons, List.cons_append, liftOrClause, List.mem_append, List.mem_map]
        exact Or.inl ⟨c, hc, rfl⟩
      · rcases List.mem_cons.1 hl with rfl | h'
        · simpa using hu0
        · exact hcf l h'
    · refine ⟨((u, true), false) :: c, ?_, fun l hl => ?_⟩
      · simp only [List.map_cons, List.cons_append, liftOrClause, List.mem_append, List.mem_map]
        exact Or.inr ⟨c, hc, rfl⟩
      · rcases List.mem_cons.1 hl with rfl | h'
        · simpa using hu1
        · exact hcf l h'

private theorem mem_liftOr_pebClause_spec (v : V) :
    ∀ (us : List V) {c : Clause (V × Bool)},
      c ∈ liftOrClause (us.map (·, false) ++ [(v, true)]) →
      ((v, false), true) ∈ c ∧ ((v, true), true) ∈ c ∧
        ∀ u ∈ us, ((u, false), false) ∈ c ∨ ((u, true), false) ∈ c := by
  intro us
  induction us with
  | nil =>
    intro c hc
    simp only [List.map_nil, List.nil_append, liftOrClause, List.map_cons, List.map_nil,
      List.mem_singleton] at hc
    subst hc
    exact ⟨by simp, by simp, fun _ h => absurd h List.not_mem_nil⟩
  | cons u rest ih =>
    intro c hc
    simp only [List.map_cons, List.cons_append, liftOrClause, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · obtain ⟨hv0, hv1, hrest⟩ := ih hc'
      refine ⟨List.mem_cons_of_mem _ hv0, List.mem_cons_of_mem _ hv1, fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact Or.inl List.mem_cons_self
      · exact (hrest w hw').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · obtain ⟨hv0, hv1, hrest⟩ := ih hc'
      refine ⟨List.mem_cons_of_mem _ hv0, List.mem_cons_of_mem _ hv1, fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact Or.inr List.mem_cons_self
      · exact (hrest w hw').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem pdWins_pebOr_of_blueWins [DecidableEq V] [Fintype V] {G : Digraph V} {z : V}
    {b : ℕ} {B R : Finset V} (h : BlueWins G b B R) :
    ∀ (ρ : V × Bool → Option Bool),
      (∀ u ∈ B, ρ (u, false) = some true ∨ ρ (u, true) = some true) →
      (∀ r ∈ R, ρ (r, false) = some false ∧ ρ (r, true) = some false) →
      PDWins (pebOr G z) b ρ := by
  induction h with
  | @win b B R r hr hpred =>
    intro ρ hB hR
    obtain ⟨hr0, hr1⟩ := hR r hr
    obtain ⟨c, hc, hcf⟩ := exists_falsified_liftOr_pebClause ρ r hr0 hr1 (predList G r)
      fun u hu => hB u (hpred u ((mem_predList G).1 hu))
    have hcmem : c ∈ pebOr G z := by
      simp only [pebOr, liftOrCNF, List.mem_flatMap]
      exact ⟨pebClause G r, List.mem_cons_of_mem _ (List.mem_map.2
        ⟨r, Finset.mem_toList.2 (Finset.mem_univ r), rfl⟩), hc⟩
    exact .win hcmem hcf
  | @step b B R v hvB hvR _ _ ihB ihR =>
    intro ρ hB hR
    have handle_true : ∀ (ρ₁ : V × Bool → Option Bool),
        (∀ u ∈ B, ρ₁ (u, false) = some true ∨ ρ₁ (u, true) = some true) →
        (∀ r ∈ R, ρ₁ (r, false) = some false ∧ ρ₁ (r, true) = some false) →
        ρ₁ (v, false) = some false → PDWins (pebOr G z) (b + 1) ρ₁ := by
      intro ρ₁ hB₁ hR₁ hv0
      cases hρ₁ : ρ₁ (v, true) with
      | some a =>
        cases a
        · refine ihR ρ₁ hB₁ fun r hr => ?_
          rcases Finset.mem_insert.1 hr with rfl | hr'
          · exact ⟨hv0, hρ₁⟩
          · exact hR₁ r hr'
        · refine (ihB ρ₁ (fun u hu => ?_) hR₁).mono (Nat.le_succ _)
          rcases Finset.mem_insert.1 hu with rfl | hu'
          · exact Or.inr hρ₁
          · exact hB₁ u hu'
      | none =>
        have hupd : ∀ a : Bool, ∀ p q, ρ₁ p = some q →
            Function.update ρ₁ (v, true) (some a) p = some q := by
          intro a p q hpq
          have hne : p ≠ (v, true) := fun he => by rw [he, hρ₁] at hpq; cases hpq
          rw [Function.update_of_ne hne]; exact hpq
        have h0' : PDWins (pebOr G z) (b + 1) (Function.update ρ₁ (v, true) (some false)) :=
          ihR _ (fun u hu => (hB₁ u hu).imp (hupd false _ _) (hupd false _ _))
            (fun r hr => by
              rcases Finset.mem_insert.1 hr with rfl | hr'
              · exact ⟨hupd false _ _ hv0, Function.update_self ..⟩
              · exact ⟨hupd false _ _ (hR₁ r hr').1, hupd false _ _ (hR₁ r hr').2⟩)
        have h1' : PDWins (pebOr G z) b (Function.update ρ₁ (v, true) (some true)) :=
          ihB _ (fun u hu => by
              rcases Finset.mem_insert.1 hu with rfl | hu'
              · exact Or.inr (Function.update_self ..)
              · exact (hB₁ u hu').imp (hupd true _ _) (hupd true _ _))
            (fun r hr => ⟨hupd true _ _ (hR₁ r hr).1, hupd true _ _ (hR₁ r hr).2⟩)
        exact .query (v, true) hρ₁ h0' (h1'.mono (Nat.le_succ _)) true h1'
    cases hρ0 : ρ (v, false) with
    | some a =>
      cases a
      · exact handle_true ρ hB hR hρ0
      · refine (ihB ρ (fun u hu => ?_) hR).mono (Nat.le_succ _)
        rcases Finset.mem_insert.1 hu with rfl | hu'
        · exact Or.inl hρ0
        · exact hB u hu'
    | none =>
      have hupd : ∀ a : Bool, ∀ p q, ρ p = some q →
          Function.update ρ (v, false) (some a) p = some q := by
        intro a p q hpq
        have hne : p ≠ (v, false) := fun he => by rw [he, hρ0] at hpq; cases hpq
        rw [Function.update_of_ne hne]; exact hpq
      have h0' : PDWins (pebOr G z) (b + 1) (Function.update ρ (v, false) (some false)) :=
        handle_true _ (fun u hu => (hB u hu).imp (hupd false _ _) (hupd false _ _))
          (fun r hr => ⟨hupd false _ _ (hR r hr).1, hupd false _ _ (hR r hr).2⟩)
          (Function.update_self ..)
      have h1' : PDWins (pebOr G z) b (Function.update ρ (v, false) (some true)) :=
        ihB _ (fun u hu => by
            rcases Finset.mem_insert.1 hu with rfl | hu'
            · exact Or.inl (Function.update_self ..)
            · exact (hB u hu').imp (hupd true _ _) (hupd true _ _))
          (fun r hr => ⟨hupd true _ _ (hR r hr).1, hupd true _ _ (hR r hr).2⟩)
      exact .query (v, false) hρ0 h0' (h1'.mono (Nat.le_succ _)) true h1'

private theorem blueWins_of_pdWins_pebOr [DecidableEq V] [Fintype V] {G : Digraph V} {z : V}
    {k : ℕ} {ρ : V × Bool → Option Bool} (h : PDWins (pebOr G z) k ρ) :
    ∀ (B R : Finset V), z ∈ R → z ∉ B →
      (∀ v, ρ (v, false) = some true ∨ ρ (v, true) = some true → v ∈ B) →
      (∀ v, ρ (v, false) = some false ∧ ρ (v, true) = some false → v ∈ R) →
      (∀ v, (ρ (v, false) = some false ∧ ρ (v, true) = none) ∨
            (ρ (v, false) = none ∧ ρ (v, true) = some false) → v ∈ B ∨ v ∈ R) →
      BlueWins G k B R := by
  induction h with
  | @win k ρ c hc hf =>
    intro B R _ hzB h1 h2 _
    simp only [pebOr, liftOrCNF, List.mem_flatMap] at hc
    obtain ⟨c₀, hc₀, hc_in⟩ := hc
    rcases List.mem_cons.1 hc₀ with rfl | hrest
    · simp only [liftOrClause, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc_in
      rcases hc_in with rfl | rfl
      · exact absurd (h1 z (Or.inl (by simpa using hf ((z, false), false) List.mem_cons_self))) hzB
      · exact absurd (h1 z (Or.inr (by simpa using hf ((z, true), false) List.mem_cons_self))) hzB
    · rcases List.mem_map.1 hrest with ⟨v, _, rfl⟩
      obtain ⟨hv0, hv1, hpreds⟩ := mem_liftOr_pebClause_spec v (predList G v) hc_in
      have hvR : v ∈ R := h2 v ⟨by simpa using hf _ hv0, by simpa using hf _ hv1⟩
      refine .win hvR fun u huv => ?_
      rcases hpreds u ((mem_predList G).2 huv) with hu0 | hu1
      · exact h1 u (Or.inl (by simpa using hf _ hu0))
      · exact h1 u (Or.inr (by simpa using hf _ hu1))
  | @query k ρ vi hvi _ _ b _ ih0 ih1 ihs =>
    intro B R hzR hzB h1 h2 h3
    rcases vi with ⟨v, i⟩
    by_cases hvB : v ∈ B
    · refine ih1 B R hzR hzB (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
      · by_cases hwv : w = v
        · exact hwv ▸ hvB
        · exact h1 w (by simpa [Function.update_of_ne, hwv] using hw)
      · by_cases hwv : w = v
        · subst hwv
          cases i
          · simp [Function.update_self] at hw
          · simp [Function.update_self] at hw
        · exact h2 w (by simpa [Function.update_of_ne, hwv] using hw)
      · by_cases hwv : w = v
        · exact Or.inl (hwv ▸ hvB)
        · exact h3 w (by simpa [Function.update_of_ne, hwv] using hw)
    · by_cases hvR : v ∈ R
      · refine ih0 B R hzR hzB (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
        · by_cases hwv : w = v
          · subst hwv
            cases i
            · rcases hw with hl | hr
              · simp [Function.update_self] at hl
              · exact h1 w (Or.inr (by rwa [Function.update_of_ne (by simp)] at hr))
            · rcases hw with hl | hr
              · exact h1 w (Or.inl (by rwa [Function.update_of_ne (by simp)] at hl))
              · simp [Function.update_self] at hr
          · exact h1 w (by simpa [Function.update_of_ne, hwv] using hw)
        · by_cases hwv : w = v
          · exact hwv ▸ hvR
          · exact h2 w (by simpa [Function.update_of_ne, hwv] using hw)
        · by_cases hwv : w = v
          · exact Or.inr (hwv ▸ hvR)
          · exact h3 w (by simpa [Function.update_of_ne, hwv] using hw)
      · have hvz : v ≠ z := fun he => hvR (he ▸ hzR)
        have hboth_none : ρ (v, !i) = none := by
          cases hother : ρ (v, !i) with
          | none => rfl
          | some a =>
            exfalso
            cases a
            · have hor : v ∈ B ∨ v ∈ R := by
                cases i
                · exact h3 v (Or.inr ⟨hvi, hother⟩)
                · exact h3 v (Or.inl ⟨hother, hvi⟩)
              exact hor.elim hvB hvR
            · exact hvB (h1 v (by
                cases i
                · exact Or.inr (by simpa using hother)
                · exact Or.inl (by simpa using hother)))
        refine .step_any v ?_ ?_
        · refine ihs (insert v B) R hzR (fun hm => (Finset.mem_insert.1 hm).elim hvz.symm hzB)
            (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
          · by_cases hwv : w = v
            · exact hwv ▸ Finset.mem_insert_self v B
            · exact Finset.mem_insert_of_mem (h1 w (by simpa [Function.update_of_ne, hwv] using hw))
          · by_cases hwv : w = v
            · subst hwv
              exfalso
              cases i
              · simp only [Bool.not_false] at hboth_none
                have := hw.2; rw [Function.update_of_ne (by simp), hboth_none] at this; cases this
              · simp only [Bool.not_true] at hboth_none
                have := hw.1; rw [Function.update_of_ne (by simp), hboth_none] at this; cases this
            · exact h2 w (by simpa [Function.update_of_ne, hwv] using hw)
          · by_cases hwv : w = v
            · exact Or.inl (hwv ▸ Finset.mem_insert_self v B)
            · exact (h3 w (by simpa [Function.update_of_ne, hwv] using hw)).imp
                (Finset.mem_insert_of_mem) id
        · refine ih0 B (insert v R) (Finset.mem_insert_of_mem hzR) hzB
            (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
          · by_cases hwv : w = v
            · subst hwv
              exfalso
              cases i
              · simp only [Bool.not_false] at hboth_none
                rcases hw with hl | hr
                · simp [Function.update_self] at hl
                · rw [Function.update_of_ne (by simp), hboth_none] at hr; cases hr
              · simp only [Bool.not_true] at hboth_none
                rcases hw with hl | hr
                · rw [Function.update_of_ne (by simp), hboth_none] at hl; cases hl
                · simp [Function.update_self] at hr
            · exact h1 w (by simpa [Function.update_of_ne, hwv] using hw)
          · by_cases hwv : w = v
            · exact hwv ▸ Finset.mem_insert_self v R
            · exact Finset.mem_insert_of_mem (h2 w (by simpa [Function.update_of_ne, hwv] using hw))
          · by_cases hwv : w = v
            · exact Or.inr (hwv ▸ Finset.mem_insert_self v R)
            · exact (h3 w (by simpa [Function.update_of_ne, hwv] using hw)).imp id
                (Finset.mem_insert_of_mem)

/-- **Theorem `thm:tree-cs-peb`**: for every finite acyclic digraph `G` with sink `z`, the
tree-like Resolution clause space of `Peb_G[∨]` is tightly characterized by `Blue(G, z)`:
`Blue(G, z) + 1 ≤ T-CS(Peb_G[∨]) ≤ max 3 (Blue(G, z) + 1) ≤ Blue(G, z) + 2`. -/
theorem treeClauseSpace_pebOr_bounds [DecidableEq V] [Fintype V] {G : Digraph V}
    (hG : WellFounded G.Adj) (z : V) :
    bluePrice G z + 1 ≤ treeClauseSpace (pebOr G z) ∧
      treeClauseSpace (pebOr G z) ≤ max 3 (bluePrice G z + 1) := by
  have hunsat := not_satisfiable_pebOr hG z
  have hnil := nil_notMem_pebOr G z
  have h1z := one_le_bluePriceFrom hG ∅ z
  constructor
  · have hlow := le_treeClauseSpace_of_not_pdWins hunsat hnil (k := bluePrice G z - 1)
      fun k' hk' hpd => by
        have hbw := blueWins_of_pdWins_pebOr hpd ∅ {z} (Finset.mem_singleton_self z)
          (Finset.notMem_empty z) (by simp) (by simp) (by simp)
        have hle := bluePriceFrom_le hbw
        rw [bluePrice_eq_bluePriceFrom] at hk'
        omega
    rw [bluePrice_eq_bluePriceFrom] at hlow ⊢
    omega
  · obtain ⟨_, hwin⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty z)
      (exists_blueWins hG ∅ z).choose_spec
    set b := max 1 (bluePrice G z - 1)
    have hwin_b : BlueWins G b ∅ {z} := hwin.mono (le_max_right _ _)
    have hbpos : 1 ≤ b := le_max_left _ _
    have hsink_f : [((z, false), false)] ∈ pebOr G z := by
      simp only [pebOr, liftOrCNF, List.mem_flatMap]
      exact ⟨[(z, false)], List.mem_cons_self, by simp [liftOrClause]⟩
    have hsink_t : [((z, true), false)] ∈ pebOr G z := by
      simp only [pebOr, liftOrCNF, List.mem_flatMap]
      exact ⟨[(z, false)], List.mem_cons_self, by simp [liftOrClause]⟩
    have hpd : PDWins (pebOr G z) b (fun _ => none) := by
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [hb']
      refine .query (z, false) rfl ?_
        (.win hsink_f fun l hl => by
          rw [List.mem_singleton.1 hl]; simp [Function.update_self])
        true
        (.win hsink_f fun l hl => by
          rw [List.mem_singleton.1 hl]; simp [Function.update_self])
      refine .query (z, true) (by simp [Function.update_of_ne]) ?_
        (.win hsink_t fun l hl => by
          rw [List.mem_singleton.1 hl]; simp [Function.update_self])
        true
        (.win hsink_t fun l hl => by
          rw [List.mem_singleton.1 hl]; simp [Function.update_self])
      rw [← hb']
      refine pdWins_pebOr_of_blueWins hwin_b _ (fun _ hu => absurd hu (Finset.notMem_empty _))
        (fun r hr => ?_)
      rw [Finset.mem_singleton.1 hr]
      exact ⟨by simp [Function.update_of_ne, Function.update_self], by simp [Function.update_self]⟩
    exact (treeClauseSpace_le_of_pdWins hpd).trans
      (by dsimp [b]; rw [bluePrice_eq_bluePriceFrom]; omega)

end PebblingFormulas

end Papers.arxiv_2608_06443
