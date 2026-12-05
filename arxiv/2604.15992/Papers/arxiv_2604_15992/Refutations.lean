module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo F. Castro, "Solving Fuzzy
   Satisfiability via Mixed-Integer Non-Linear Programming", arXiv:2604.15992,
   https://arxiv.org/abs/2604.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2604_15992.Encoding
public import Papers.arxiv_2604_15992.FuzzyLogic
public import Papers.arxiv_2604_15992.Minlp

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2604_15992.ContinuousFragment

/-!
# Formal Refutations of Lemma 1, Lemma 2, Theorem 1, Theorem 2 & Topological Obstruction
(`arXiv:2604.15992`)

This module proves, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that all four formal claims of Pablo F. Castro, *"Solving Fuzzy Satisfiability
via Mixed-Integer Non-Linear Programming"* (`arXiv:2604.15992`) fail as stated, both under the
charitable continuous-`x'` interpretation (`prodImpAuxInt = false`, Algorithm 1 line 204 and
Appendix `main.tex:433, 474`) and under the literal integer-`x'` interpretation
(`prodImpAuxInt = true`, Algorithm 1 line 210):

- **Standing-hypothesis non-vacuity** (`standing_hypotheses_nonvacuous`): concrete 2-variable
  clause set inhabiting all standing assumptions simultaneously.
- **Refutation of Lemma 1** (`lemma:MINLP-to-SAT`, `main.tex:408-412`):
  `refute_lemma_minlp_to_sat` (using `ψ = ¬_Π (¬_Π x₀)`), `refute_lemma_minlp_to_sat_fiberwise`
  (even under fiberwise optimality over fixed `v(x₀) = 0`), and
  `refute_lemma_minlp_to_sat_prodImp` (using `ψ = (x₀ ⇒_Π x₀) ⇒_Π 0`, without `¬_Π`).
- **Refutation of Lemma 2** (`lemma:SAT-to-MINLP`, `main.tex:447-451`):
  `refute_lemma_sat_to_minlp` and `refute_lemma_sat_to_minlp_exists` (even in pure Łukasiewicz
  logic via `φ = x₀ ⇒_Ł x₁` at `v(x₀) = 1, v(x₁) = 0`, where global minimization eliminates
  every extension of `v`), plus `refute_lemma_sat_to_minlp_fiberwise_unique` (uniqueness fails
  even fiberwise over `v(x₀) = 0` on `ψ = ¬_Π (¬_Π x₀)`).
- **Refutation of Theorem 1** (`th:iso`, `main.tex:275-278`):
  `refute_theorem_iso` (`Φ = { 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }`, LHS nonempty while RHS empty),
  `refute_theorem_iso_prodImp` (`Φ = { 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }`, without `¬_Π`), and
  `refute_theorem_iso_lukImp` (`Φ = { 1/2 ≤ (x₀ ⇒_Ł x₁) ≤ 1 }`, pure Łukasiewicz strict subset).
- **Refutation of Theorem 2** (`theorem:correctness`, `main.tex:280-281`):
  `refute_theorem_correctness` (`Φ = { 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }`, UNSAT yet `SAT` returns
  `"SAT"`), `refute_theorem_correctness_prodImp` (`Φ = { 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }`),
  `refute_theorem_correctness_literal_incomplete` (`Φ = { 1/2 ≤ (x₀ ⇒_Π x₁) ≤ 1/2 }` is SAT
  yet infeasible under literal line 210 `prodImpAuxInt = true`), and
  `footnoteOne_false_positive_sat` (even the paper's own Footnote 1 UNSAT example is falsely
  classified as SAT under continuous `x'`).
- **Topological obstruction** (`no_bounded_minlp_captures_prodNot_clause`): the satisfaction
  set of `{ 0 ≤ ¬_Π x₀ ≤ 0 }` is not closed in `[0, 1]^{{x₀}}`, whereas the projection of both
  `F(P)` and `O(P)` of ANY bounded polynomial MINLP with linear objective is closed — proving
  that Theorem 1 is fundamentally irreparable in bounded closed MINLP.
-/

public section

namespace Papers.arxiv_2604_15992

open scoped unitInterval

/-! ### Standing-hypothesis non-vacuity witness -/

/-- Non-degenerate standing-hypothesis witness: the 2-variable Łukasiewicz clause set
`Φ = { 1/2 ≤ (x₀ ⇒_Ł x₁) ≤ 1 }` has `|Var(Φ)| = 2`, nonempty `satisfyingValuations Φ`,
nonempty `F(P_Φ)`, and nonempty `O(P_Φ)` for both `prodImpAuxInt : Bool`. -/
theorem standing_hypotheses_nonvacuous (b : Bool) :
    ∃ Φ : Finset (FuzzyClause (Fin 2)),
      (clauseSetVars Φ).card = 2 ∧
      (satisfyingValuations Φ).Nonempty ∧
      (clauseSetMinlp b Φ).Feasible.Nonempty ∧
      (clauseSetMinlp b Φ).Optimal.Nonempty := by
  let φ : FuzzyFormula (Fin 2) := .lukImp (.var 0) (.var 1)
  let Φ : Finset (FuzzyClause (Fin 2)) := {⟨halfUnit, φ, 1⟩}
  have hvars : clauseSetVars Φ = ({0, 1} : Finset (Fin 2)) := by
    simp [Φ, φ]
  have hcard : (clauseSetVars Φ).card = 2 := by
    rw [hvars]
    decide
  have hsat : (satisfyingValuations Φ).Nonempty := by
    refine ⟨fun _ ↦ halfUnit, ?_⟩
    rw [mem_satisfyingValuations_iff, satisfiesClausesOn_iff]
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    have h0 : (0 : Fin 2) ∈ clauseSetVars Φ := by rw [hvars]; simp
    have h1 : (1 : Fin 2) ∈ clauseSetVars Φ := by rw [hvars]; simp
    simp only [φ, FuzzyFormula.evalOn_lukImp, FuzzyFormula.evalOn_var _ h0,
      FuzzyFormula.evalOn_var _ h1]
    have himp : lukImp halfUnit halfUnit = 1 := by
      ext
      rw [coe_lukImp]
      simp
    rw [himp]
    exact ⟨halfUnit.2.2, le_rfl⟩
  have hcont : ∀ c ∈ Φ, c.formula.IsContinuousFragment := by
    intro c hc
    rw [Finset.mem_singleton.mp hc, FuzzyFormula.isContinuousFragment_lukImp]
    exact ⟨FuzzyFormula.isContinuousFragment_var 0, FuzzyFormula.isContinuousFragment_var 1⟩
  have hfeas : (clauseSetMinlp b Φ).Feasible.Nonempty :=
    (satProcedure_iff b Φ).mp <|
      (theorem_correctness_of_continuous b Φ hcont).mp ((isSatInf_iff Φ).mpr hsat)
  have hopt : (clauseSetMinlp b Φ).Optimal.Nonempty :=
    (clauseSetMinlp_feasible_nonempty_iff_optimal_nonempty b Φ).mp hfeas
  exact ⟨Φ, hcard, hsat, hfeas, hopt⟩

/-! ### Helper for evaluating objectives on explicit formulas -/

private theorem sum_ite_two_vars {V : Type*} [DecidableEq V] {S : Finset V}
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (f : S → ℝ) :
    (∑ v : S, if v.1 ∈ ({a, b} : Finset V) then f v else 0) = f ⟨a, ha⟩ + f ⟨b, hb⟩ := by
  have hne : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  have hsplit :
      (∑ v : S, if v.1 ∈ ({a, b} : Finset V) then f v else 0) =
      ∑ v ∈ ({⟨a, ha⟩, ⟨b, hb⟩} : Finset S),
        if v.1 ∈ ({a, b} : Finset V) then f v else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    have hnot : v.1 ∉ ({a, b} : Finset V) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hv
      rcases hmem with h1 | h2
      · exact hv (Or.inl (Subtype.ext h1))
      · exact hv (Or.inr (Subtype.ext h2))
    simp [hnot]
  rw [hsplit, Finset.sum_pair hne]
  simp

private theorem sum_ite_one_var {V : Type*} [DecidableEq V] {S : Finset V}
    {a : V} (ha : a ∈ S) (f : S → ℝ) :
    (∑ v : S, if v.1 ∈ ({a} : Finset V) then f v else 0) = f ⟨a, ha⟩ := by
  have hsplit :
      (∑ v : S, if v.1 ∈ ({a} : Finset V) then f v else 0) =
      ∑ v ∈ ({⟨a, ha⟩} : Finset S), if v.1 ∈ ({a} : Finset V) then f v else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    have hnot : v.1 ∉ ({a} : Finset V) := by
      intro hmem
      simp only [Finset.mem_singleton] at hmem hv
      exact hv (Subtype.ext hmem)
    simp [hnot]
  rw [hsplit, Finset.sum_singleton]
  simp

/-! ### Refutation of Lemma 1 (`lemma:MINLP-to-SAT`, `main.tex:408-412`) -/

/-- Counterexample formula `ψ = ¬_Π (¬_Π x₀)` for refuting Lemma 1 (`main.tex:408-412`). -/
def doubleProdNotFormula : FuzzyFormula (Fin 1) :=
  .prodNot (.prodNot (.var 0))

/-- Inner subformula `φ = ¬_Π x₀` of `doubleProdNotFormula`. -/
def innerProdNotFormula : FuzzyFormula (Fin 1) :=
  .prodNot (.var 0)

/-- Bogus assignment for `P_{¬_Π (¬_Π x₀)}`: sets `x₀ = 0`, `ind(¬_Π x₀) = 1`, `x_{¬_Π x₀} = 0`,
`ind(¬_Π (¬_Π x₀)) = 0`, `x_{¬_Π (¬_Π x₀)} = 1`. -/
private def bogusDoubleNotVal : MinlpVar (Fin 1) → ℝ
  | .fuzzy _ => 0
  | .sub (.prodNot (.var 0)) => 0
  | .ind (.prodNot (.var 0)) => 1
  | .sub (.prodNot (.prodNot (.var 0))) => 1
  | .ind (.prodNot (.prodNot (.var 0))) => 0
  | _ => 0

/-- Objective value of any assignment on `P_{¬_Π (¬_Π x₀)}` equals `ind(¬_Π x₀) + ind(ψ)`. -/
private theorem doubleProdNot_obj_eq (b : Bool)
    (f : Assignment (formulaMinlp b doubleProdNotFormula)) :
    (formulaMinlp b doubleProdNotFormula).obj f =
      f ⟨.ind doubleProdNotFormula, (mem_formulaMinlp_vars_iff b _ _).mpr
        (by simp [doubleProdNotFormula])⟩ +
      f ⟨.ind innerProdNotFormula, (mem_formulaMinlp_vars_iff b _ _).mpr
        (by simp [doubleProdNotFormula, innerProdNotFormula])⟩ := by
  rw [formulaMinlp_obj_eq_sum_minVars]
  have hM :
      formulaMinVars doubleProdNotFormula =
        {.ind doubleProdNotFormula, .ind innerProdNotFormula} := by
    simp [doubleProdNotFormula, innerProdNotFormula]
  rw [hM]
  have hne :
      (MinlpVar.ind doubleProdNotFormula : MinlpVar (Fin 1)) ≠ .ind innerProdNotFormula := by
    intro h
    have := MinlpVar.ind.inj h
    simp [doubleProdNotFormula, innerProdNotFormula] at this
  exact sum_ite_two_vars
    ((mem_formulaMinlp_vars_iff b _ _).mpr (by simp [doubleProdNotFormula]))
    ((mem_formulaMinlp_vars_iff b _ _).mpr (by simp [doubleProdNotFormula, innerProdNotFormula]))
    hne f

/-- Every feasible assignment of `P_{¬_Π (¬_Π x₀)}` has objective `≥ 1`. -/
private theorem one_le_doubleProdNot_obj (b : Bool)
    {g : Assignment (formulaMinlp b doubleProdNotFormula)}
    (hg : g ∈ (formulaMinlp b doubleProdNotFormula).Feasible) :
    1 ≤ (formulaMinlp b doubleProdNotFormula).obj g := by
  obtain ⟨hcon, _⟩ := (mem_formulaMinlp_feasible_iff b doubleProdNotFormula).mp hg
  obtain ⟨_, _, hineq₂, _, hinner⟩ :=
    (holds_formulaConstraints_prodNot g.extendZero innerProdNotFormula).mp hcon
  obtain ⟨_, _, _, heq₁, _⟩ :=
    (holds_formulaConstraints_prodNot g.extendZero (.var 0)).mp hinner
  rw [doubleProdNot_obj_eq]
  have hmem₂ : MinlpVar.ind doubleProdNotFormula ∈ (formulaMinlp b doubleProdNotFormula).vars :=
    (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [doubleProdNotFormula])
  have hmem₁ : MinlpVar.ind innerProdNotFormula ∈ (formulaMinlp b doubleProdNotFormula).vars :=
    (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [doubleProdNotFormula, innerProdNotFormula])
  have hsub₁ : MinlpVar.sub innerProdNotFormula ∈ (formulaMinlp b doubleProdNotFormula).vars :=
    (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [doubleProdNotFormula, innerProdNotFormula])
  have hval_sub₁ : valVar innerProdNotFormula = MinlpVar.sub innerProdNotFormula := by
    unfold innerProdNotFormula
    exact valVar_prodNot (.var 0)
  have hext₂ : g.extendZero (MinlpVar.ind innerProdNotFormula.prodNot) =
      g ⟨.ind doubleProdNotFormula, hmem₂⟩ := Assignment.extendZero_of_mem g hmem₂
  have hext₁ : g.extendZero (MinlpVar.ind (.prodNot (.var 0))) =
      g ⟨.ind innerProdNotFormula, hmem₁⟩ := Assignment.extendZero_of_mem g hmem₁
  have hext_s₁ : g.extendZero (MinlpVar.sub (.prodNot (.var 0))) =
      g ⟨.sub innerProdNotFormula, hsub₁⟩ := Assignment.extendZero_of_mem g hsub₁
  rw [hval_sub₁, Assignment.extendZero_of_mem g hsub₁, hext₂] at hineq₂
  rw [hext_s₁, hext₁] at heq₁
  linarith

/-- The bogus assignment is optimal in `O(P_{¬_Π (¬_Π x₀)})`. -/
private theorem bogusDoubleNot_mem_optimal (b : Bool) :
    (fun u : (formulaMinlp b doubleProdNotFormula).vars ↦ bogusDoubleNotVal u.1) ∈
      (formulaMinlp b doubleProdNotFormula).Optimal := by
  let f : Assignment (formulaMinlp b doubleProdNotFormula) := fun u ↦ bogusDoubleNotVal u.1
  have hf_feas : f ∈ (formulaMinlp b doubleProdNotFormula).Feasible := by
    rw [mem_formulaMinlp_feasible_iff]
    refine ⟨?_, ?_⟩
    · have heq :
          ∀ q ∈ formulaConstraints doubleProdNotFormula,
            q.Holds f.extendZero ↔ q.Holds bogusDoubleNotVal := fun q hq ↦
        PolyConstraint.holds_iff_of_eq_on_vars q (fun u hu ↦
          Assignment.extendZero_of_mem f <| (mem_formulaMinlp_vars_iff b _ _).mpr <|
            formulaConstraints_vars_subset doubleProdNotFormula q hq hu)
      intro q hq
      rw [heq q hq]
      revert q hq
      rw [doubleProdNotFormula, holds_formulaConstraints_prodNot]
      refine ⟨by norm_num [bogusDoubleNotVal], by norm_num [bogusDoubleNotVal],
        by norm_num [bogusDoubleNotVal], by norm_num [bogusDoubleNotVal], ?_⟩
      rw [holds_formulaConstraints_prodNot]
      refine ⟨by norm_num [bogusDoubleNotVal], by norm_num [bogusDoubleNotVal],
        by norm_num [bogusDoubleNotVal], by norm_num [bogusDoubleNotVal], ?_⟩
      rw [holds_formulaConstraints_var]
      norm_num [bogusDoubleNotVal]
    · intro z hz
      rw [formulaMinlp_intVars_eq] at hz
      simp only [doubleProdNotFormula, formulaIntVars_prodNot, formulaIntVars_var,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by norm_num [f, bogusDoubleNotVal]⟩
      · exact ⟨1, by norm_num [f, bogusDoubleNotVal]⟩
  rw [MinlpProblem.mem_optimal_iff]
  refine ⟨hf_feas, fun g hg ↦ ?_⟩
  have hobj_f : (formulaMinlp b doubleProdNotFormula).obj f = 1 := by
    rw [doubleProdNot_obj_eq]
    norm_num [f, bogusDoubleNotVal, doubleProdNotFormula, innerProdNotFormula]
  rw [hobj_f]
  exact one_le_doubleProdNot_obj b hg

/-- **Disproof of Lemma 1 (`lemma:MINLP-to-SAT`, `main.tex:408-412`)**: for both
`prodImpAuxInt = false` (continuous `x'`) and `prodImpAuxInt = true` (literal line 210),
there exist a formula `ψ = ¬_Π (¬_Π x₀)`, a subformula `φ = ¬_Π x₀` of `ψ`, and an optimal
assignment `f ∈ O(P_ψ)` such that `f(x_φ) ≠ f|_X(φ)`. -/
theorem refute_lemma_minlp_to_sat (b : Bool) :
    ¬ ∀ (ψ : FuzzyFormula (Fin 1)) (φ : FuzzyFormula (Fin 1))
        (hφ : φ ∈ ψ.subformulas)
        (f : Assignment (formulaMinlp b ψ))
        (hf : f ∈ (formulaMinlp b ψ).Optimal),
        f ⟨valVar φ, valVar_mem_formulaMinlp_vars b hφ⟩ =
          (φ.evalOn (restrictFormulaValuation b ψ f
            ((formulaMinlp b ψ).mem_feasible_of_mem_optimal hf)) : ℝ) := by
  intro hclaim
  have hsub : innerProdNotFormula ∈ doubleProdNotFormula.subformulas := by
    simp [doubleProdNotFormula, innerProdNotFormula]
  let f : Assignment (formulaMinlp b doubleProdNotFormula) := fun u ↦ bogusDoubleNotVal u.1
  have hf : f ∈ (formulaMinlp b doubleProdNotFormula).Optimal := bogusDoubleNot_mem_optimal b
  have heq := hclaim doubleProdNotFormula innerProdNotFormula hsub f hf
  have h0mem : (0 : Fin 1) ∈ doubleProdNotFormula.vars := by
    simp [doubleProdNotFormula]
  have hlhs : f ⟨valVar innerProdNotFormula, valVar_mem_formulaMinlp_vars b hsub⟩ = 0 := by
    simp [f, bogusDoubleNotVal, innerProdNotFormula]
  have hv0 : restrictFormulaValuation b doubleProdNotFormula f
      ((formulaMinlp b doubleProdNotFormula).mem_feasible_of_mem_optimal hf) ⟨0, h0mem⟩ = 0 := by
    ext
    simp [f, bogusDoubleNotVal]
  have hrhs :
      (innerProdNotFormula.evalOn
        (restrictFormulaValuation b doubleProdNotFormula f
          ((formulaMinlp b doubleProdNotFormula).mem_feasible_of_mem_optimal hf)) : ℝ) = 1 := by
    simp [innerProdNotFormula, h0mem, hv0, coe_prodNot]
  linarith

/-- **Fiberwise strengthening of the Lemma 1 disproof**: even if optimality is weakened to
minimizing the objective over feasible extensions of a *fixed* fuzzy valuation `v`, the same
assignment on `ψ = ¬_Π (¬_Π x₀)` at `v(x₀) = 0` is fiberwise optimal yet assigns
`f(x_{¬_Π x₀}) = 0 ≠ 1 = v(¬_Π x₀)`. -/
theorem refute_lemma_minlp_to_sat_fiberwise (b : Bool) :
    ∃ (ψ φ : FuzzyFormula (Fin 1)) (hφ : φ ∈ ψ.subformulas)
      (v : Valuation ψ.vars) (f : Assignment (formulaMinlp b ψ))
      (hf : f ∈ (formulaMinlp b ψ).Feasible),
      restrictFormulaValuation b ψ f hf = v ∧
      (∀ (g : Assignment (formulaMinlp b ψ)) (hg : g ∈ (formulaMinlp b ψ).Feasible),
        restrictFormulaValuation b ψ g hg = v →
        (formulaMinlp b ψ).obj f ≤ (formulaMinlp b ψ).obj g) ∧
      f ⟨valVar φ, valVar_mem_formulaMinlp_vars b hφ⟩ ≠ (φ.evalOn v : ℝ) := by
  have hsub : innerProdNotFormula ∈ doubleProdNotFormula.subformulas := by
    simp [doubleProdNotFormula, innerProdNotFormula]
  let f : Assignment (formulaMinlp b doubleProdNotFormula) := fun u ↦ bogusDoubleNotVal u.1
  have hf_opt : f ∈ (formulaMinlp b doubleProdNotFormula).Optimal := bogusDoubleNot_mem_optimal b
  have hf_feas : f ∈ (formulaMinlp b doubleProdNotFormula).Feasible :=
    (formulaMinlp b doubleProdNotFormula).mem_feasible_of_mem_optimal hf_opt
  refine ⟨doubleProdNotFormula, innerProdNotFormula, hsub,
    restrictFormulaValuation b doubleProdNotFormula f hf_feas, f, hf_feas, rfl, ?_, ?_⟩
  · intro g hg _
    exact (MinlpProblem.mem_optimal_iff.mp hf_opt).2 g hg
  · have h0mem : (0 : Fin 1) ∈ doubleProdNotFormula.vars := by simp [doubleProdNotFormula]
    have hlhs : f ⟨valVar innerProdNotFormula, valVar_mem_formulaMinlp_vars b hsub⟩ = 0 := by
      simp [f, bogusDoubleNotVal, innerProdNotFormula]
    have hv0 : restrictFormulaValuation b doubleProdNotFormula f hf_feas ⟨0, h0mem⟩ = 0 := by
      ext
      simp [f, bogusDoubleNotVal]
    have hrhs :
        (innerProdNotFormula.evalOn
          (restrictFormulaValuation b doubleProdNotFormula f hf_feas) : ℝ) = 1 := by
      simp [innerProdNotFormula, h0mem, hv0, coe_prodNot]
    linarith

/-- Formula `(x₀ ⇒_Π x₀) ⇒_Π 0` refuting Lemma 1 using `⇒_Π` without `¬_Π`. -/
def nestedProdImpFormula : FuzzyFormula (Fin 1) :=
  .prodImp (.prodImp (.var 0) (.var 0)) (.const RatUnit.zero)

private def bogusNestedProdImpVal : MinlpVar (Fin 1) → ℝ
  | .fuzzy _ => 0
  | .sub (.const _) => 0
  | .sub (.prodImp (.var 0) (.var 0)) => 0
  | .ind (.prodImp (.var 0) (.var 0)) => 1
  | .aux (.prodImp (.var 0) (.var 0)) => 0
  | .sub (.prodImp (.prodImp (.var 0) (.var 0)) (.const _)) => 1
  | .ind (.prodImp (.prodImp (.var 0) (.var 0)) (.const _)) => 0
  | .aux (.prodImp (.prodImp (.var 0) (.var 0)) (.const _)) => 0
  | _ => 0

/-- **Product-implication disproof of Lemma 1 (without `¬_Π`)**: for both `b : Bool`,
`ψ = (x₀ ⇒_Π x₀) ⇒_Π 0` admits an optimal solution `f ∈ O(P_ψ)` with
`f(x_{x₀ ⇒_Π x₀}) = 0 ≠ 1 = f|_X(x₀ ⇒_Π x₀)`. -/
theorem refute_lemma_minlp_to_sat_prodImp (b : Bool) :
    ∃ (φ : FuzzyFormula (Fin 1)) (hφ : φ ∈ nestedProdImpFormula.subformulas)
      (f : Assignment (formulaMinlp b nestedProdImpFormula))
      (hf : f ∈ (formulaMinlp b nestedProdImpFormula).Optimal),
      f ⟨valVar φ, valVar_mem_formulaMinlp_vars b hφ⟩ ≠
        (φ.evalOn (restrictFormulaValuation b nestedProdImpFormula f
          ((formulaMinlp b nestedProdImpFormula).mem_feasible_of_mem_optimal hf)) : ℝ) := by
  let inner : FuzzyFormula (Fin 1) := .prodImp (.var 0) (.var 0)
  have hsub : inner ∈ nestedProdImpFormula.subformulas := by
    simp [nestedProdImpFormula, inner]
  let f : Assignment (formulaMinlp b nestedProdImpFormula) := fun u ↦ bogusNestedProdImpVal u.1
  have hM :
      formulaMinVars nestedProdImpFormula =
        {.ind nestedProdImpFormula, .ind inner} := by
    simp [nestedProdImpFormula, inner]
  have hne :
      (MinlpVar.ind nestedProdImpFormula : MinlpVar (Fin 1)) ≠ .ind inner := by
    intro h
    have := MinlpVar.ind.inj h
    simp [nestedProdImpFormula, inner] at this
  have hmem_out : MinlpVar.ind nestedProdImpFormula ∈ (formulaMinlp b nestedProdImpFormula).vars :=
    (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [nestedProdImpFormula])
  have hmem_in : MinlpVar.ind inner ∈ (formulaMinlp b nestedProdImpFormula).vars :=
    (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [nestedProdImpFormula, inner])
  have hobj_eq : ∀ g : Assignment (formulaMinlp b nestedProdImpFormula),
      (formulaMinlp b nestedProdImpFormula).obj g = g ⟨.ind nestedProdImpFormula, hmem_out⟩ +
        g ⟨.ind inner, hmem_in⟩ := fun g ↦ by
    rw [formulaMinlp_obj_eq_sum_minVars, hM]
    exact sum_ite_two_vars hmem_out hmem_in hne g
  have hf_feas : f ∈ (formulaMinlp b nestedProdImpFormula).Feasible := by
    rw [mem_formulaMinlp_feasible_iff]
    refine ⟨?_, ?_⟩
    · have heq :
          ∀ q ∈ formulaConstraints nestedProdImpFormula,
            q.Holds f.extendZero ↔ q.Holds bogusNestedProdImpVal := fun q hq ↦
        PolyConstraint.holds_iff_of_eq_on_vars q (fun u hu ↦
          Assignment.extendZero_of_mem f <| (mem_formulaMinlp_vars_iff b _ _).mpr <|
            formulaConstraints_vars_subset nestedProdImpFormula q hq hu)
      intro q hq
      rw [heq q hq]
      revert q hq
      rw [nestedProdImpFormula, holds_formulaConstraints_prodImp]
      refine ⟨by norm_num [bogusNestedProdImpVal], by norm_num [bogusNestedProdImpVal],
        by norm_num [bogusNestedProdImpVal], by norm_num [bogusNestedProdImpVal],
        by norm_num [bogusNestedProdImpVal], by norm_num [bogusNestedProdImpVal],
        by norm_num [bogusNestedProdImpVal], ?_, ?_⟩
      · rw [holds_formulaConstraints_prodImp]
        refine ⟨by norm_num [bogusNestedProdImpVal], by norm_num [bogusNestedProdImpVal],
          by norm_num [bogusNestedProdImpVal], by norm_num [bogusNestedProdImpVal],
          by norm_num [bogusNestedProdImpVal], by norm_num [bogusNestedProdImpVal],
          by norm_num [bogusNestedProdImpVal], ?_, ?_⟩ <;>
          (rw [holds_formulaConstraints_var]; norm_num [bogusNestedProdImpVal])
      · rw [holds_formulaConstraints_const]
        norm_num [bogusNestedProdImpVal]
    · intro z hz
      rw [formulaMinlp_intVars_eq] at hz
      cases b
      · simp only [nestedProdImpFormula, formulaIntVars_prodImp, formulaIntVars_var,
          formulaIntVars_const, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨0, by norm_num [f, bogusNestedProdImpVal]⟩
        · exact ⟨1, by norm_num [f, bogusNestedProdImpVal]⟩
      · simp only [nestedProdImpFormula, formulaIntVars_prodImp, formulaIntVars_var,
          formulaIntVars_const, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨0, by norm_num [f, bogusNestedProdImpVal]⟩
        · exact ⟨0, by norm_num [f, bogusNestedProdImpVal]⟩
        · exact ⟨1, by norm_num [f, bogusNestedProdImpVal]⟩
        · exact ⟨0, by norm_num [f, bogusNestedProdImpVal]⟩
  have hf_opt : f ∈ (formulaMinlp b nestedProdImpFormula).Optimal := by
    rw [MinlpProblem.mem_optimal_iff]
    refine ⟨hf_feas, fun g hg ↦ ?_⟩
    rw [hobj_eq f, hobj_eq g]
    have hf_val : f ⟨.ind nestedProdImpFormula, hmem_out⟩ + f ⟨.ind inner, hmem_in⟩ = 1 := by
      norm_num [f, bogusNestedProdImpVal, nestedProdImpFormula, inner]
    rw [hf_val]
    obtain ⟨hcon, _⟩ := (mem_formulaMinlp_feasible_iff b nestedProdImpFormula).mp hg
    obtain ⟨_, hgx_out, _, hineq_out, _, _, _, hcon_in, hcon_zero⟩ :=
      (holds_formulaConstraints_prodImp g.extendZero inner (.const RatUnit.zero)).mp hcon
    obtain ⟨_, hgx_in, _, _, _, _, heq_in, _, _⟩ :=
      (holds_formulaConstraints_prodImp g.extendZero (.var 0) (.var 0)).mp hcon_in
    obtain ⟨_, hzero_eq⟩ := (holds_formulaConstraints_const g.extendZero RatUnit.zero).mp hcon_zero
    have hzero_val : g.extendZero (valVar (.const RatUnit.zero)) = 0 := by
      rw [valVar_const]
      simpa using hzero_eq
    have hin_int : g ⟨.ind inner, hmem_in⟩ = 0 ∨ g ⟨.ind inner, hmem_in⟩ = 1 := by
      have hz : MinlpVar.ind inner ∈ (formulaMinlp b nestedProdImpFormula).intVars := by
        rw [formulaMinlp_intVars_eq]
        cases b <;> simp [nestedProdImpFormula, inner]
      exact clauseSetMinlp_intVar_eq_zero_or_one b _ hg hz
    have hsub_in : MinlpVar.sub inner ∈ (formulaMinlp b nestedProdImpFormula).vars :=
      (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [nestedProdImpFormula, inner])
    have hext_out : g.extendZero (MinlpVar.ind (inner.prodImp (.const RatUnit.zero))) =
        g ⟨.ind nestedProdImpFormula, hmem_out⟩ := Assignment.extendZero_of_mem g hmem_out
    have hext_in : g.extendZero (MinlpVar.ind ((FuzzyFormula.var 0).prodImp (.var 0))) =
        g ⟨.ind inner, hmem_in⟩ := Assignment.extendZero_of_mem g hmem_in
    have hext_sub : g.extendZero (MinlpVar.sub ((FuzzyFormula.var 0).prodImp (.var 0))) =
        g ⟨.sub inner, hsub_in⟩ := Assignment.extendZero_of_mem g hsub_in
    rw [hext_out] at hgx_out hineq_out
    rw [hext_in] at hgx_in heq_in
    have hval_in : valVar inner = MinlpVar.sub inner := valVar_prodImp (.var 0) (.var 0)
    rw [hval_in, Assignment.extendZero_of_mem g hsub_in, hzero_val] at hineq_out
    rw [hext_sub] at heq_in
    rcases hin_int with h0 | h1
    · rw [h0] at heq_in
      linarith
    · linarith [hgx_out.1]
  refine ⟨inner, hsub, f, hf_opt, ?_⟩
  have h0mem : (0 : Fin 1) ∈ nestedProdImpFormula.vars := by simp [nestedProdImpFormula]
  have hlhs : f ⟨valVar inner, valVar_mem_formulaMinlp_vars b hsub⟩ = 0 := by
    simp [f, bogusNestedProdImpVal, inner]
  have hrhs :
      (inner.evalOn (restrictFormulaValuation b nestedProdImpFormula f
        ((formulaMinlp b nestedProdImpFormula).mem_feasible_of_mem_optimal hf_opt)) : ℝ) = 1 := by
    simp [inner, coe_prodImp]
  linarith

/-! ### Refutation of Lemma 2 (`lemma:SAT-to-MINLP`, `main.tex:447-451`) -/

/-- Counterexample formula `φ = x₀ ⇒_Ł x₁` (pure Łukasiewicz logic) for refuting Lemma 2
(`main.tex:447-451`). -/
def lukImpFormula : FuzzyFormula (Fin 2) :=
  .lukImp (.var 0) (.var 1)

/-- **Disproof of Lemma 2 existence (`lemma:SAT-to-MINLP`, `main.tex:447-451`)**: even in
pure Łukasiewicz logic (`φ = x₀ ⇒_Ł x₁`, with no Product operators at all), the valuation
`v(x₀) = 1, v(x₁) = 0` has NO optimal extension `f ∈ O(P_φ)` because global minimization of
the indicator variable `x ∈ M` forces `f(x) = 0` (hence `f(x₀) ≤ f(x₁)`). -/
theorem refute_lemma_sat_to_minlp_exists (b : Bool) :
    ¬ ∀ (φ : FuzzyFormula (Fin 2)) (v : Valuation φ.vars),
        ∃ (f : Assignment (formulaMinlp b φ)) (hf : f ∈ (formulaMinlp b φ).Optimal),
          restrictFormulaValuation b φ f
            ((formulaMinlp b φ).mem_feasible_of_mem_optimal hf) = v := by
  intro hclaim
  let v : Valuation lukImpFormula.vars := fun x ↦ if x.1 = 0 then 1 else 0
  obtain ⟨f, hf_opt, hf_res⟩ := hclaim lukImpFormula v
  have hf_feas : f ∈ (formulaMinlp b lukImpFormula).Feasible :=
    (formulaMinlp b lukImpFormula).mem_feasible_of_mem_optimal hf_opt
  have hM : formulaMinVars lukImpFormula = {.ind lukImpFormula} := by
    simp [lukImpFormula]
  have hmem_ind : MinlpVar.ind lukImpFormula ∈ (formulaMinlp b lukImpFormula).vars :=
    (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [lukImpFormula])
  have hobj_eq : ∀ g : Assignment (formulaMinlp b lukImpFormula),
      (formulaMinlp b lukImpFormula).obj g = g ⟨.ind lukImpFormula, hmem_ind⟩ := fun g ↦ by
    rw [formulaMinlp_obj_eq_sum_minVars, hM]
    exact sum_ite_one_var hmem_ind g
  -- Step 1: construct a feasible solution `f₀` with `x₀ = x₁ = 0` and objective `0`.
  let f₀ : Assignment (formulaMinlp b lukImpFormula) := fun u ↦ canonicalVal (fun _ ↦ 0) u.1
  have hf₀_feas : f₀ ∈ (formulaMinlp b lukImpFormula).Feasible := by
    rw [mem_formulaMinlp_feasible_iff]
    refine ⟨?_, ?_⟩
    · intro q hq
      have hvars := (formulaConstraints_vars_subset lukImpFormula q hq)
      rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := canonicalVal (fun _ ↦ 0))]
      · exact holds_formulaConstraints_canonicalVal (fun _ ↦ 0) lukImpFormula q hq
      · intro u hu
        exact Assignment.extendZero_of_mem f₀ ((mem_formulaMinlp_vars_iff b _ _).mpr (hvars hu))
    · intro z hz
      have hcont_luk : lukImpFormula.IsContinuousFragment :=
        (FuzzyFormula.isContinuousFragment_lukImp _ _).mpr
          ⟨FuzzyFormula.isContinuousFragment_var 0, FuzzyFormula.isContinuousFragment_var 1⟩
      rw [formulaMinlp_intVars_eq, formulaIntVars_eq_of_continuous b hcont_luk] at hz
      exact canonicalVal_int_of_mem_formulaIntVars_false (fun _ ↦ 0) lukImpFormula hz
  have hobj_f₀ : (formulaMinlp b lukImpFormula).obj f₀ = 0 := by
    rw [hobj_eq f₀]
    simp [f₀, lukImpFormula]
  -- Step 2: any feasible `f` extending `v` has `f(ind) ≥ f(x₀) - f(x₁) = 1 > 0`.
  have hle : (formulaMinlp b lukImpFormula).obj f ≤ 0 := by
    rw [← hobj_f₀]
    exact (MinlpProblem.mem_optimal_iff.mp hf_opt).2 f₀ hf₀_feas
  rw [hobj_eq f] at hle
  obtain ⟨hcon, _⟩ := (mem_formulaMinlp_feasible_iff b lukImpFormula).mp hf_feas
  obtain ⟨_, _, hineq, _, _, _⟩ :=
    (holds_formulaConstraints_lukImp f.extendZero (.var 0) (.var 1)).mp hcon
  have h0mem : (0 : Fin 2) ∈ lukImpFormula.vars := by simp [lukImpFormula]
  have h1mem : (1 : Fin 2) ∈ lukImpFormula.vars := by simp [lukImpFormula]
  have hf0 : f ⟨.fuzzy 0, fuzzy_mem_formulaMinlp_vars b lukImpFormula h0mem⟩ = 1 := by
    have h := congrArg (fun w : Valuation lukImpFormula.vars ↦ (w ⟨0, h0mem⟩ : ℝ)) hf_res
    simpa [v] using h
  have hf1 : f ⟨.fuzzy 1, fuzzy_mem_formulaMinlp_vars b lukImpFormula h1mem⟩ = 0 := by
    have h := congrArg (fun w : Valuation lukImpFormula.vars ↦ (w ⟨1, h1mem⟩ : ℝ)) hf_res
    simpa [v] using h
  have hind_eq : f.extendZero (MinlpVar.ind ((FuzzyFormula.var 0).lukImp (.var 1))) =
      f ⟨.ind lukImpFormula, hmem_ind⟩ := Assignment.extendZero_of_mem f hmem_ind
  rw [valVar_var, valVar_var] at hineq
  rw [Assignment.extendZero_of_mem f (fuzzy_mem_formulaMinlp_vars b lukImpFormula h0mem),
    Assignment.extendZero_of_mem f (fuzzy_mem_formulaMinlp_vars b lukImpFormula h1mem),
    hind_eq, hf0, hf1] at hineq
  linarith

/-- **Disproof of Lemma 2 (`lemma:SAT-to-MINLP`, `main.tex:447-451`)**: the exact `∃!`
statement of Lemma 2 is false for both `prodImpAuxInt : Bool`. -/
theorem refute_lemma_sat_to_minlp (b : Bool) :
    ¬ ∀ (φ : FuzzyFormula (Fin 2)) (v : Valuation φ.vars),
        ∃! f : Assignment (formulaMinlp b φ),
          ∃ hf : f ∈ (formulaMinlp b φ).Optimal,
            restrictFormulaValuation b φ f
              ((formulaMinlp b φ).mem_feasible_of_mem_optimal hf) = v := by
  intro h
  apply refute_lemma_sat_to_minlp_exists b
  intro φ v
  obtain ⟨f, ⟨hf, hres⟩, _⟩ := h φ v
  exact ⟨f, hf, hres⟩

/-- **Fiberwise disproof of Lemma 2 uniqueness**: even restricting optimality to feasible
extensions of a fixed valuation `v(x₀) = 0` on `ψ = ¬_Π (¬_Π x₀)`, there are two distinct
fiberwise-optimal extensions (both achieving minimum objective `1`). -/
theorem refute_lemma_sat_to_minlp_fiberwise_unique (b : Bool) :
    ∃ (v : Valuation doubleProdNotFormula.vars)
      (f₁ f₂ : Assignment (formulaMinlp b doubleProdNotFormula))
      (hf₁ : f₁ ∈ (formulaMinlp b doubleProdNotFormula).Optimal)
      (hf₂ : f₂ ∈ (formulaMinlp b doubleProdNotFormula).Optimal),
      f₁ ≠ f₂ ∧
      restrictFormulaValuation b doubleProdNotFormula f₁
        ((formulaMinlp b doubleProdNotFormula).mem_feasible_of_mem_optimal hf₁) = v ∧
      restrictFormulaValuation b doubleProdNotFormula f₂
        ((formulaMinlp b doubleProdNotFormula).mem_feasible_of_mem_optimal hf₂) = v := by
  let v : Valuation doubleProdNotFormula.vars := fun _ ↦ 0
  let f₁ : Assignment (formulaMinlp b doubleProdNotFormula) :=
    fun u ↦ canonicalVal (fun _ ↦ 0) u.1
  let f₂ : Assignment (formulaMinlp b doubleProdNotFormula) := fun u ↦ bogusDoubleNotVal u.1
  have hf₁_feas : f₁ ∈ (formulaMinlp b doubleProdNotFormula).Feasible := by
    rw [mem_formulaMinlp_feasible_iff]
    refine ⟨?_, ?_⟩
    · intro q hq
      have hvars := formulaConstraints_vars_subset doubleProdNotFormula q hq
      rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := canonicalVal (fun _ ↦ 0))]
      · exact holds_formulaConstraints_canonicalVal (fun _ ↦ 0) doubleProdNotFormula q hq
      · intro u hu
        exact Assignment.extendZero_of_mem f₁ ((mem_formulaMinlp_vars_iff b _ _).mpr (hvars hu))
    · intro z hz
      rw [formulaMinlp_intVars_eq] at hz
      simp only [doubleProdNotFormula, formulaIntVars_prodNot, formulaIntVars_var,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      have hp0 : prodNot 0 ≠ 0 := by
        intro h
        have hcoe : (prodNot 0 : ℝ) = 0 := congrArg Subtype.val h
        simp [coe_prodNot] at hcoe
      rcases hz with rfl | rfl
      · exact ⟨1, by simp [f₁, hp0]⟩
      · exact ⟨0, by simp [f₁]⟩
  have hf₁_opt : f₁ ∈ (formulaMinlp b doubleProdNotFormula).Optimal := by
    rw [MinlpProblem.mem_optimal_iff]
    refine ⟨hf₁_feas, fun g hg ↦ ?_⟩
    have hobj₁ : (formulaMinlp b doubleProdNotFormula).obj f₁ = 1 := by
      rw [doubleProdNot_obj_eq]
      have hp0 : prodNot 0 ≠ 0 := by
        intro h
        have hcoe : (prodNot 0 : ℝ) = 0 := congrArg Subtype.val h
        simp [coe_prodNot] at hcoe
      simp [f₁, doubleProdNotFormula, innerProdNotFormula, hp0]
    rw [hobj₁]
    exact one_le_doubleProdNot_obj b hg
  have hf₂_opt : f₂ ∈ (formulaMinlp b doubleProdNotFormula).Optimal := bogusDoubleNot_mem_optimal b
  have hne : f₁ ≠ f₂ := by
    intro heq
    have hmem : MinlpVar.ind innerProdNotFormula ∈ (formulaMinlp b doubleProdNotFormula).vars :=
      (mem_formulaMinlp_vars_iff b _ _).mpr (by simp [doubleProdNotFormula, innerProdNotFormula])
    have hval := congrArg (fun f : Assignment (formulaMinlp b doubleProdNotFormula) ↦
      f ⟨.ind innerProdNotFormula, hmem⟩) heq
    simp [f₁, f₂, bogusDoubleNotVal, innerProdNotFormula] at hval
  refine ⟨v, f₁, f₂, hf₁_opt, hf₂_opt, hne, ?_, ?_⟩
  · funext x
    ext
    simp [f₁, v]
  · funext x
    ext
    simp [f₂, bogusDoubleNotVal, v]

/-! ### Refutation of Theorem 1 (`th:iso`) and Theorem 2 (`theorem:correctness`) -/

/-- Single-clause Product-negation counterexample `{ 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }`:
unsatisfiable (`v(φ) > 0` for all `v`), yet `P_Φ` is feasible and has an optimal solution. -/
def unsatProdNotClauseSet : Finset (FuzzyClause (Fin 1)) :=
  {⟨0, .prodOr (.prodNot (.var 0)) (.var 0), 0⟩}

/-- `{ 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }` is unsatisfiable (`¬ SAT_∞`). -/
theorem not_isSatInf_unsatProdNotClauseSet : ¬ IsSatInf unsatProdNotClauseSet := by
  rw [isSatInf_iff_exists_total]
  rintro ⟨v, hv⟩
  have h := hv _ (Finset.mem_singleton_self _)
  rw [FuzzyClause.satisfies_iff] at h
  have hle : ((FuzzyFormula.prodOr (.prodNot (.var 0)) (.var 0)).eval v : ℝ) ≤ 0 := h.2
  simp only [FuzzyFormula.eval_prodOr, FuzzyFormula.eval_prodNot, FuzzyFormula.eval_var,
    coe_prodOr, coe_prodNot] at hle
  split_ifs at hle with hz
  · have hz' : (v 0 : ℝ) = 0 := congrArg Subtype.val hz
    linarith
  · have hpos : (0 : ℝ) < (v 0 : ℝ) := lt_of_le_of_ne (v 0).2.1 (Ne.symm (by
      intro h0
      exact hz (Subtype.ext h0)))
    linarith

private def bogusProdNotOrVal : MinlpVar (Fin 1) → ℝ
  | .ind (.prodNot (.var 0)) => 1
  | _ => 0

/-- `P_Φ` for `unsatProdNotClauseSet` is feasible (hence `satProcedure b` returns `"SAT"`,
and `O(P_Φ)` is nonempty) for both `b : Bool`. -/
theorem satProcedure_unsatProdNotClauseSet (b : Bool) :
    satProcedure b unsatProdNotClauseSet := by
  rw [satProcedure_iff]
  let φ : FuzzyFormula (Fin 1) := .prodOr (.prodNot (.var 0)) (.var 0)
  let f : Assignment (clauseSetMinlp b unsatProdNotClauseSet) := fun u ↦ bogusProdNotOrVal u.1
  refine ⟨f, ?_⟩
  rw [mem_clauseSetMinlp_feasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton.mp hc]
    intro q hq
    have hvars := formulaConstraints_vars_subset φ q hq
    rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := bogusProdNotOrVal)]
    · clear hvars
      revert q hq
      rw [holds_formulaConstraints_prodOr]
      refine ⟨by norm_num [bogusProdNotOrVal], by norm_num [bogusProdNotOrVal], ?_, ?_⟩
      · rw [holds_formulaConstraints_prodNot]
        refine ⟨by norm_num [bogusProdNotOrVal], by norm_num [bogusProdNotOrVal],
          by norm_num [bogusProdNotOrVal], by norm_num [bogusProdNotOrVal], ?_⟩
        rw [holds_formulaConstraints_var]
        norm_num [bogusProdNotOrVal]
      · rw [holds_formulaConstraints_var]
        norm_num [bogusProdNotOrVal]
    · intro u hu
      have humem : u ∈ (clauseSetMinlp b unsatProdNotClauseSet).vars := by
        rw [clauseSetMinlp_vars_eq]
        exact Finset.mem_biUnion.mpr ⟨⟨0, φ, 0⟩, Finset.mem_singleton_self _, hvars hu⟩
      exact Assignment.extendZero_of_mem f humem
  · intro c hc
    rw [Finset.mem_singleton.mp hc]
    have hmem : valVar φ ∈ (clauseSetMinlp b unsatProdNotClauseSet).vars := by
      rw [clauseSetMinlp_vars_eq]
      exact Finset.mem_biUnion.mpr ⟨⟨0, φ, 0⟩, Finset.mem_singleton_self _,
        valVar_mem_formulaVars φ⟩
    rw [Assignment.extendZero_of_mem f hmem]
    norm_num [f, bogusProdNotOrVal, φ]
  · intro z hz
    rw [clauseSetMinlp_intVars_eq] at hz
    simp only [unsatProdNotClauseSet, Finset.singleton_biUnion, formulaIntVars_prodOr,
      formulaIntVars_prodNot, formulaIntVars_var, Finset.union_empty, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hz
    subst hz
    exact ⟨1, by norm_num [f, bogusProdNotOrVal]⟩

/-- **Disproof of Theorem 1 (`th:iso`, `main.tex:275-278`)**: for both `b : Bool`, the single
clause `Φ = { 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }` has nonempty `optimalValuations b Φ` while
`satisfyingValuations Φ = ∅`. -/
theorem refute_theorem_iso (b : Bool) :
    ¬ ∀ Φ : Finset (FuzzyClause (Fin 1)),
        optimalValuations b Φ = satisfyingValuations Φ := by
  intro hclaim
  have hopt := (clauseSetMinlp_feasible_nonempty_iff_optimal_nonempty b _).mp
    ((satProcedure_iff b _).mp (satProcedure_unsatProdNotClauseSet b))
  obtain ⟨f, hf⟩ := hopt
  have hmem : restrictClauseValuation b unsatProdNotClauseSet f
      ((clauseSetMinlp b unsatProdNotClauseSet).mem_feasible_of_mem_optimal hf) ∈
      optimalValuations b unsatProdNotClauseSet :=
    (mem_optimalValuations_iff b _ _).mpr ⟨f, hf, rfl⟩
  rw [hclaim unsatProdNotClauseSet] at hmem
  exact not_isSatInf_unsatProdNotClauseSet ((isSatInf_iff _).mpr ⟨_, hmem⟩)

/-- **Disproof of Theorem 2 (`theorem:correctness`, `main.tex:280-281`)**: for both `b : Bool`,
the single clause `Φ = { 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }` is unsatisfiable (`¬ IsSatInf Φ`), yet
Algorithm 2 (`satProcedure b Φ`) returns `"SAT"`. -/
theorem refute_theorem_correctness (b : Bool) :
    ¬ ∀ Φ : Finset (FuzzyClause (Fin 1)), IsSatInf Φ ↔ satProcedure b Φ := by
  intro hclaim
  exact not_isSatInf_unsatProdNotClauseSet
    ((hclaim unsatProdNotClauseSet).mpr (satProcedure_unsatProdNotClauseSet b))

/-- Single-clause Product-implication counterexample `{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }` (without `¬_Π`):
unsatisfiable (`x₀ ⇒_Π x₀ = 1` identically), yet feasible and optimal in `P_Φ` for both
`prodImpAuxInt : Bool`. -/
def unsatProdImpClauseSet : Finset (FuzzyClause (Fin 1)) :=
  {⟨0, .prodImp (.var 0) (.var 0), 0⟩}

/-- `{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }` is unsatisfiable (`¬ SAT_∞`). -/
theorem not_isSatInf_unsatProdImpClauseSet : ¬ IsSatInf unsatProdImpClauseSet := by
  rw [isSatInf_iff_exists_total]
  rintro ⟨v, hv⟩
  have h := hv _ (Finset.mem_singleton_self _)
  rw [FuzzyClause.satisfies_iff] at h
  have hle : ((FuzzyFormula.prodImp (.var 0) (.var 0)).eval v : ℝ) ≤ 0 := h.2
  simp [coe_prodImp] at hle
  linarith

private def bogusProdImpReflVal : MinlpVar (Fin 1) → ℝ
  | .ind (.prodImp (.var 0) (.var 0)) => 1
  | _ => 0

/-- `P_Φ` for `{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }` is feasible (and optimal) for both `b : Bool`. -/
theorem satProcedure_unsatProdImpClauseSet (b : Bool) :
    satProcedure b unsatProdImpClauseSet := by
  rw [satProcedure_iff]
  let φ : FuzzyFormula (Fin 1) := .prodImp (.var 0) (.var 0)
  let f : Assignment (clauseSetMinlp b unsatProdImpClauseSet) := fun u ↦ bogusProdImpReflVal u.1
  refine ⟨f, ?_⟩
  rw [mem_clauseSetMinlp_feasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton.mp hc]
    intro q hq
    have hvars := formulaConstraints_vars_subset φ q hq
    rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := bogusProdImpReflVal)]
    · clear hvars
      revert q hq
      rw [holds_formulaConstraints_prodImp]
      refine ⟨by norm_num [bogusProdImpReflVal], by norm_num [bogusProdImpReflVal],
        by norm_num [bogusProdImpReflVal], by norm_num [bogusProdImpReflVal],
        by norm_num [bogusProdImpReflVal], by norm_num [bogusProdImpReflVal],
        by norm_num [bogusProdImpReflVal], ?_, ?_⟩ <;>
        (rw [holds_formulaConstraints_var]; norm_num [bogusProdImpReflVal])
    · intro u hu
      have humem : u ∈ (clauseSetMinlp b unsatProdImpClauseSet).vars := by
        rw [clauseSetMinlp_vars_eq]
        exact Finset.mem_biUnion.mpr ⟨⟨0, φ, 0⟩, Finset.mem_singleton_self _, hvars hu⟩
      exact Assignment.extendZero_of_mem f humem
  · intro c hc
    rw [Finset.mem_singleton.mp hc]
    have hmem : valVar φ ∈ (clauseSetMinlp b unsatProdImpClauseSet).vars := by
      rw [clauseSetMinlp_vars_eq]
      exact Finset.mem_biUnion.mpr ⟨⟨0, φ, 0⟩, Finset.mem_singleton_self _,
        valVar_mem_formulaVars φ⟩
    rw [Assignment.extendZero_of_mem f hmem]
    norm_num [f, bogusProdImpReflVal, φ]
  · intro z hz
    rw [clauseSetMinlp_intVars_eq] at hz
    cases b
    · simp only [unsatProdImpClauseSet, Finset.singleton_biUnion, formulaIntVars_prodImp,
        formulaIntVars_var, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hz
      subst hz
      exact ⟨1, by norm_num [f, bogusProdImpReflVal]⟩
    · simp only [unsatProdImpClauseSet, Finset.singleton_biUnion, formulaIntVars_prodImp,
        formulaIntVars_var, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, by norm_num [f, bogusProdImpReflVal]⟩
      · exact ⟨0, by norm_num [f, bogusProdImpReflVal]⟩

/-- **Product-implication disproof of Theorem 1 and Theorem 2 (without `¬_Π`)**:
`{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }` is unsatisfiable yet feasible/optimal in `P_Φ` for both `b : Bool`. -/
theorem refute_theorem_iso_and_correctness_prodImp (b : Bool) :
    optimalValuations b unsatProdImpClauseSet ≠ satisfyingValuations unsatProdImpClauseSet ∧
    ¬ (IsSatInf unsatProdImpClauseSet ↔ satProcedure b unsatProdImpClauseSet) := by
  have hsat := satProcedure_unsatProdImpClauseSet b
  have hopt := (clauseSetMinlp_feasible_nonempty_iff_optimal_nonempty b _).mp
    ((satProcedure_iff b _).mp hsat)
  refine ⟨?_, ?_⟩
  · intro heq
    obtain ⟨f, hf⟩ := hopt
    have hmem : restrictClauseValuation b unsatProdImpClauseSet f
        ((clauseSetMinlp b unsatProdImpClauseSet).mem_feasible_of_mem_optimal hf) ∈
        optimalValuations b unsatProdImpClauseSet :=
      (mem_optimalValuations_iff b _ _).mpr ⟨f, hf, rfl⟩
    rw [heq] at hmem
    exact not_isSatInf_unsatProdImpClauseSet ((isSatInf_iff _).mpr ⟨_, hmem⟩)
  · intro hiff
    exact not_isSatInf_unsatProdImpClauseSet (hiff.mpr hsat)

/-- **Pure Łukasiewicz disproof of Theorem 1 (`⊇` failure)**: even for the single pure
Łukasiewicz clause `Φ = { 1/2 ≤ (x₀ ⇒_Ł x₁) ≤ 1 }`, global minimization eliminates valid
satisfying valuations such as `v(x₀) = 3/4, v(x₁) = 1/2`. -/
theorem refute_theorem_iso_lukImp (b : Bool) :
    ∃ Φ : Finset (FuzzyClause (Fin 2)),
      (∀ c ∈ Φ, c.formula.IsContinuousFragment) ∧
      optimalValuations b Φ ≠ satisfyingValuations Φ := by
  let Φ : Finset (FuzzyClause (Fin 2)) := {⟨halfUnit, lukImpFormula, 1⟩}
  have hcont : ∀ c ∈ Φ, c.formula.IsContinuousFragment := by
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    dsimp only [lukImpFormula]
    rw [FuzzyFormula.isContinuousFragment_lukImp]
    exact ⟨FuzzyFormula.isContinuousFragment_var 0, FuzzyFormula.isContinuousFragment_var 1⟩
  refine ⟨Φ, hcont, fun heq ↦ ?_⟩
  -- Construct `v(x₀) = 3/4, v(x₁) = 1/2`, which satisfies `1/2 ≤ x₀ ⇒_Ł x₁ = 3/4 ≤ 1`.
  let v : Valuation (clauseSetVars Φ) := fun x ↦ if x.1 = 0 then threeQuarters else halfUnit
  have h0mem : (0 : Fin 2) ∈ clauseSetVars Φ := by simp [Φ, lukImpFormula]
  have h1mem : (1 : Fin 2) ∈ clauseSetVars Φ := by simp [Φ, lukImpFormula]
  have hv_sat : v ∈ satisfyingValuations Φ := by
    rw [mem_satisfyingValuations_iff, satisfiesClausesOn_iff]
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    simp only [lukImpFormula, FuzzyFormula.evalOn_lukImp, FuzzyFormula.evalOn_var _ h0mem,
      FuzzyFormula.evalOn_var _ h1mem]
    have hnotle : ¬ (threeQuarters ≤ halfUnit) := by
      intro hle
      have hle' : (threeQuarters : ℝ) ≤ (halfUnit : ℝ) := hle
      simp only [coe_threeQuarters, coe_halfUnit] at hle'
      norm_num at hle'
    have hval : (lukImp (v ⟨0, h0mem⟩) (v ⟨1, h1mem⟩) : ℝ) = 3 / 4 := by
      simp only [v, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, coe_lukImp, hnotle,
        coe_threeQuarters, coe_halfUnit]
      norm_num
    refine ⟨?_, unitInterval.le_one'⟩
    change (halfUnit : ℝ) ≤ (lukImp (v ⟨0, h0mem⟩) (v ⟨1, h1mem⟩) : ℝ)
    rw [coe_halfUnit, hval]
    norm_num
  -- By `heq`, `v` would extend to an optimal `f ∈ O(P_Φ)`.
  rw [← heq, mem_optimalValuations_iff] at hv_sat
  obtain ⟨f, hf_opt, hf_res⟩ := hv_sat
  have hf_feas : f ∈ (clauseSetMinlp b Φ).Feasible :=
    (clauseSetMinlp b Φ).mem_feasible_of_mem_optimal hf_opt
  -- Yet `v₀ ≡ 0` gives a feasible assignment `f₀` with objective `0`.
  let f₀ : Assignment (clauseSetMinlp b Φ) := fun u ↦ canonicalVal (fun _ ↦ 0) u.1
  have hf₀_feas : f₀ ∈ (clauseSetMinlp b Φ).Feasible := by
    rw [mem_clauseSetMinlp_feasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      intro q hq
      have hvars := formulaConstraints_vars_subset lukImpFormula q hq
      rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := canonicalVal (fun _ ↦ 0))]
      · exact holds_formulaConstraints_canonicalVal (fun _ ↦ 0) lukImpFormula q hq
      · intro u hu
        have humem : u ∈ (clauseSetMinlp b Φ).vars := by
          rw [clauseSetMinlp_vars_eq]
          exact Finset.mem_biUnion.mpr
            ⟨⟨halfUnit, lukImpFormula, 1⟩, Finset.mem_singleton_self _, hvars hu⟩
        exact Assignment.extendZero_of_mem f₀ humem
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      have hmem : valVar lukImpFormula ∈ (clauseSetMinlp b Φ).vars := by
        rw [clauseSetMinlp_vars_eq]
        exact Finset.mem_biUnion.mpr ⟨⟨halfUnit, lukImpFormula, 1⟩, Finset.mem_singleton_self _,
          valVar_mem_formulaVars lukImpFormula⟩
      rw [Assignment.extendZero_of_mem f₀ hmem]
      change (halfUnit : ℝ) ≤ canonicalVal (fun _ ↦ 0) (valVar lukImpFormula) ∧
        canonicalVal (fun _ ↦ 0) (valVar lukImpFormula) ≤ ((1 : I) : ℝ)
      rw [canonicalVal_valVar, coe_halfUnit]
      simp only [lukImpFormula, FuzzyFormula.eval_lukImp, FuzzyFormula.eval_var, coe_lukImp,
        le_refl, ↓reduceIte]
      norm_num
    · intro z hz
      rw [clauseSetMinlp_intVars_eq] at hz
      simp only [Φ, Finset.singleton_biUnion, lukImpFormula, formulaIntVars_lukImp,
        formulaIntVars_var, Finset.union_empty, Finset.mem_insert, Finset.notMem_empty,
        or_false] at hz
      subst hz
      exact ⟨0, by simp [f₀]⟩
  have hmem_ind : MinlpVar.ind lukImpFormula ∈ (clauseSetMinlp b Φ).vars := by
    rw [clauseSetMinlp_vars_eq]
    exact Finset.mem_biUnion.mpr ⟨⟨halfUnit, lukImpFormula, 1⟩, Finset.mem_singleton_self _,
      by simp [lukImpFormula]⟩
  have hM : Φ.biUnion (fun c ↦ formulaMinVars c.formula) = {.ind lukImpFormula} := by
    simp [Φ, lukImpFormula]
  have hobj_eq : ∀ g : Assignment (clauseSetMinlp b Φ),
      (clauseSetMinlp b Φ).obj g = g ⟨.ind lukImpFormula, hmem_ind⟩ := fun g ↦ by
    rw [clauseSetMinlp_obj_eq_sum_minVars, hM]
    exact sum_ite_one_var hmem_ind g
  have hle : f ⟨.ind lukImpFormula, hmem_ind⟩ ≤ 0 := by
    have := (MinlpProblem.mem_optimal_iff.mp hf_opt).2 f₀ hf₀_feas
    rw [hobj_eq f, hobj_eq f₀] at this
    simpa [f₀, lukImpFormula] using this
  obtain ⟨hform, _, _⟩ := (mem_clauseSetMinlp_feasible_iff b Φ).mp hf_feas
  obtain ⟨_, _, hineq, _, _, _⟩ :=
    (holds_formulaConstraints_lukImp f.extendZero (.var 0) (.var 1)).mp
      (hform _ (Finset.mem_singleton_self _))
  have hf0 : f ⟨.fuzzy 0, fuzzy_mem_clauseSetMinlp_vars b Φ h0mem⟩ = 3 / 4 := by
    have h := congrArg (fun w : Valuation (clauseSetVars Φ) ↦ (w ⟨0, h0mem⟩ : ℝ)) hf_res
    simpa [v] using h
  have hf1 : f ⟨.fuzzy 1, fuzzy_mem_clauseSetMinlp_vars b Φ h1mem⟩ = 1 / 2 := by
    have h := congrArg (fun w : Valuation (clauseSetVars Φ) ↦ (w ⟨1, h1mem⟩ : ℝ)) hf_res
    simpa [v] using h
  have hind_eq : f.extendZero (MinlpVar.ind ((FuzzyFormula.var 0).lukImp (.var 1))) =
      f ⟨.ind lukImpFormula, hmem_ind⟩ := Assignment.extendZero_of_mem f hmem_ind
  rw [valVar_var, valVar_var] at hineq
  rw [Assignment.extendZero_of_mem f (fuzzy_mem_clauseSetMinlp_vars b Φ h0mem),
    Assignment.extendZero_of_mem f (fuzzy_mem_clauseSetMinlp_vars b Φ h1mem),
    hind_eq, hf0, hf1] at hineq
  linarith

/-- **Literal Algorithm 1 line 210 completeness failure (`prodImpAuxInt = true`)**:
the satisfiable clause `{ 1/2 ≤ (x₀ ⇒_Π x₁) ≤ 1/2 }` (witnessed by `v(x₀) = 1, v(x₁) = 1/2`)
has an empty feasible set when `x' ∈ Z` as literally written in line 210. -/
theorem refute_theorem_correctness_literal_incomplete :
    ∃ Φ : Finset (FuzzyClause (Fin 2)), IsSatInf Φ ∧ ¬ satProcedure true Φ := by
  let φ : FuzzyFormula (Fin 2) := .prodImp (.var 0) (.var 1)
  let Φ : Finset (FuzzyClause (Fin 2)) := {⟨halfUnit, φ, halfUnit⟩}
  refine ⟨Φ, ?_, ?_⟩
  · rw [isSatInf_iff_exists_total]
    refine ⟨fun i ↦ if i = 0 then 1 else halfUnit, fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton.mp hc]
    rw [FuzzyClause.satisfies_iff]
    have hval : (φ.eval (fun i ↦ if i = 0 then 1 else halfUnit) : ℝ) = 1 / 2 := by
      simp only [φ, FuzzyFormula.eval_prodImp, FuzzyFormula.eval_var, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, coe_prodImp]
      have hnotle : ¬ ((1 : I) ≤ halfUnit) := by
        intro hle
        have hle' : ((1 : I) : ℝ) ≤ (halfUnit : ℝ) := hle
        rw [coe_halfUnit] at hle'
        norm_num at hle'
      simp [hnotle]
    refine ⟨?_, ?_⟩
    · change (halfUnit : ℝ) ≤ (φ.eval (fun i ↦ if i = 0 then 1 else halfUnit) : ℝ)
      rw [coe_halfUnit, hval]
    · change (φ.eval (fun i ↦ if i = 0 then 1 else halfUnit) : ℝ) ≤ (halfUnit : ℝ)
      rw [coe_halfUnit, hval]
  · rw [satProcedure_iff]
    rintro ⟨f, hf⟩
    obtain ⟨hform, hbound, _⟩ := (mem_clauseSetMinlp_feasible_iff true Φ).mp hf
    obtain ⟨_, _, _, _, _, _, heq_r, _, _⟩ :=
      (holds_formulaConstraints_prodImp f.extendZero (.var 0) (.var 1)).mp
        (hform _ (Finset.mem_singleton_self _))
    have hbc := hbound _ (Finset.mem_singleton_self _)
    have hx_int :
        MinlpVar.ind φ ∈ (clauseSetMinlp true Φ).intVars := by
      rw [clauseSetMinlp_intVars_eq]
      simp [Φ, φ]
    have hx'_int :
        MinlpVar.aux φ ∈ (clauseSetMinlp true Φ).intVars := by
      rw [clauseSetMinlp_intVars_eq]
      simp [Φ, φ]
    have hx_bin := clauseSetMinlp_intVar_eq_zero_or_one true Φ hf hx_int
    have hx'_bin := clauseSetMinlp_intVar_eq_zero_or_one true Φ hf hx'_int
    have hr_mem : MinlpVar.sub φ ∈ (clauseSetMinlp true Φ).vars := by
      rw [clauseSetMinlp_vars_eq]
      refine Finset.mem_biUnion.mpr ⟨⟨halfUnit, φ, halfUnit⟩, Finset.mem_singleton_self _, ?_⟩
      simp [φ]
    rw [Assignment.extendZero_of_mem f hr_mem,
      Assignment.extendZero_of_mem f ((clauseSetMinlp true Φ).intVars_subset hx_int),
      Assignment.extendZero_of_mem f ((clauseSetMinlp true Φ).intVars_subset hx'_int)] at heq_r
    rw [valVar_prodImp, Assignment.extendZero_of_mem f hr_mem, coe_halfUnit] at hbc
    have hr_half : f ⟨.sub φ, hr_mem⟩ = 1 / 2 := le_antisymm hbc.2 hbc.1
    rcases hx_bin with hx0 | hx1 <;> rcases hx'_bin with hx'0 | hx'1
    · rw [hx0, hx'0] at heq_r; linarith
    · rw [hx0, hx'1] at heq_r; linarith
    · rw [hx1, hx'0] at heq_r; linarith
    · rw [hx1, hx'1] at heq_r; linarith

/-- **Footnote 1 false-positive SAT (`main.tex:95-98`)**: under continuous `x'`
(`prodImpAuxInt = false`), even the paper's own Footnote 1 unsatisfiable example
`{ 0.75 ≤ ¬_Π(x₁ ⇒_Π x₂) ⇒_Π x₃ ≤ 0.75, 0 ≤ x₃ ≤ 0.5 }` is falsely classified as SAT by
Algorithm 2 (`satProcedure false footnoteOneClauses`), while `¬ IsSatInf footnoteOneClauses`. -/
theorem footnoteOne_false_positive_sat :
    ¬ IsSatInf footnoteOneClauses ∧ satProcedure false footnoteOneClauses := by
  refine ⟨not_isSatInf_footnoteOneClauses, ?_⟩
  rw [satProcedure_iff]
  let φ₁ : FuzzyFormula (Fin 3) := .prodImp (.var 0) (.var 1)
  let φ₂ : FuzzyFormula (Fin 3) := .prodNot φ₁
  let φ₃ : FuzzyFormula (Fin 3) := .prodImp φ₂ (.var 2)
  let g : MinlpVar (Fin 3) → ℝ := fun v ↦
    if v = .sub φ₁ then 1
    else if v = .ind φ₂ then 1
    else if v = .ind φ₃ then 1
    else if v = .aux φ₃ then 3 / 4
    else if v = .sub φ₃ then 3 / 4
    else 0
  let f : Assignment (clauseSetMinlp false footnoteOneClauses) := fun u ↦ g u.1
  refine ⟨f, ?_⟩
  rw [mem_clauseSetMinlp_feasible_iff]
  have hc₁_eq : ∀ c ∈ footnoteOneClauses,
      c = ⟨threeQuarters, φ₃, threeQuarters⟩ ∨ c = ⟨0, .var 2, halfUnit⟩ := fun c hc ↦
    (mem_footnoteOneClauses_iff c).mp hc
  refine ⟨?_, ?_, ?_⟩
  · intro c hc q hq
    have hvars := formulaConstraints_vars_subset c.formula q hq
    rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := g)]
    · clear hvars
      rcases hc₁_eq c hc with rfl | rfl
      · revert q hq
        change ∀ q ∈ formulaConstraints φ₃, q.Holds g
        rw [holds_formulaConstraints_prodImp]
        refine ⟨by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
          by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
          by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
          by norm_num [g, φ₃, φ₂, φ₁], ?_, ?_⟩
        · rw [holds_formulaConstraints_prodNot]
          refine ⟨by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
            by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁], ?_⟩
          rw [holds_formulaConstraints_prodImp]
          refine ⟨by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
            by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
            by norm_num [g, φ₃, φ₂, φ₁], by norm_num [g, φ₃, φ₂, φ₁],
            by norm_num [g, φ₃, φ₂, φ₁], ?_, ?_⟩ <;>
            (rw [holds_formulaConstraints_var]; norm_num [g, φ₃, φ₂, φ₁])
        · rw [holds_formulaConstraints_var]
          norm_num [g, φ₃, φ₂, φ₁]
      · revert q hq
        change ∀ q ∈ formulaConstraints (.var 2), q.Holds g
        rw [holds_formulaConstraints_var]
        norm_num [g, φ₃, φ₂, φ₁]
    · intro u hu
      have humem : u ∈ (clauseSetMinlp false footnoteOneClauses).vars := by
        rw [clauseSetMinlp_vars_eq]
        exact Finset.mem_biUnion.mpr ⟨c, hc, hvars hu⟩
      exact Assignment.extendZero_of_mem f humem
  · intro c hc
    have hmem : valVar c.formula ∈ (clauseSetMinlp false footnoteOneClauses).vars := by
      rw [clauseSetMinlp_vars_eq]
      exact Finset.mem_biUnion.mpr ⟨c, hc, valVar_mem_formulaVars c.formula⟩
    rw [Assignment.extendZero_of_mem f hmem]
    rcases hc₁_eq c hc with rfl | rfl
    · norm_num [f, g, φ₃, φ₂, φ₁]
    · norm_num [f, g, φ₃, φ₂, φ₁]
  · intro z hz
    rw [clauseSetMinlp_intVars_eq] at hz
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
    rcases hc₁_eq c hc with rfl | rfl
    · simp only [φ₃, φ₂, φ₁, formulaIntVars_prodImp, formulaIntVars_prodNot, formulaIntVars_var,
        Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hzc
      rcases hzc with rfl | rfl | rfl
      · exact ⟨1, by norm_num [f, g, φ₃, φ₂, φ₁]⟩
      · exact ⟨1, by norm_num [f, g, φ₃, φ₂, φ₁]⟩
      · exact ⟨0, by norm_num [f, g, φ₃, φ₂, φ₁]⟩
    · simp at hzc

/-! ### Topological obstruction: irreparability of Theorem 1 in bounded closed MINLP -/

/-- Single Product-negation clause `Φ₀ = { 0 ≤ ¬_Π x₀ ≤ 0 }`, whose satisfying valuation set is
`{ v | v(x₀) > 0 }`, corresponding to the non-closed half-open interval `(0, 1] ⊆ [0, 1]`. -/
def nonClosedProdNotClauseSet : Finset (FuzzyClause (Fin 1)) :=
  {⟨0, .prodNot (.var 0), 0⟩}

/-- The set `{ v ∈ [0, 1]^{{x₀}} | v ⊨_∞ (0 ≤ ¬_Π x₀ ≤ 0) }` is NOT closed in the product
topology on `Valuation {0}`. -/
theorem not_isClosed_satisfyingValuations_prodNot :
    ¬ IsClosed (satisfyingValuations nonClosedProdNotClauseSet) := by
  intro hclosed
  have h0mem : (0 : Fin 1) ∈ clauseSetVars nonClosedProdNotClauseSet := by
    simp [nonClosedProdNotClauseSet]
  -- Embed `I` continuously into `Valuation (clauseSetVars nonClosedProdNotClauseSet)` as constants.
  let emb : I → Valuation (clauseSetVars nonClosedProdNotClauseSet) := fun t _ ↦ t
  have hemb : Continuous emb := continuous_pi fun _ ↦ continuous_id
  have hpre_closed : IsClosed (emb ⁻¹' satisfyingValuations nonClosedProdNotClauseSet) :=
    hclosed.preimage hemb
  have hpre_eq :
      emb ⁻¹' satisfyingValuations nonClosedProdNotClauseSet = {t : I | t ≠ 0} := by
    ext t
    rw [Set.mem_preimage, mem_satisfyingValuations_iff, satisfiesClausesOn_iff,
      Set.mem_ofPred_eq]
    have heval : ((FuzzyFormula.prodNot (.var 0)).evalOn (emb t) : ℝ) = if t = 0 then 1 else 0 := by
      simp [emb, h0mem, coe_prodNot]
    constructor
    · intro h ht0
      have h0 := (h ⟨0, .prodNot (.var 0), 0⟩ (Finset.mem_singleton_self _)).2
      have hle' : ((FuzzyFormula.prodNot (.var 0)).evalOn (emb t) : ℝ) ≤ 0 := h0
      rw [heval] at hle'
      simp only [ht0, ↓reduceIte] at hle'
      linarith
    · intro hne c hc
      rw [Finset.mem_singleton.mp hc]
      refine ⟨unitInterval.nonneg', ?_⟩
      change ((FuzzyFormula.prodNot (.var 0)).evalOn (emb t) : ℝ) ≤ 0
      rw [heval]
      simp [hne]
  rw [hpre_eq] at hpre_closed
  have hopen : IsOpen ({(0 : I)} : Set I) := by
    have hcompl : ({(0 : I)} : Set I) = ({t : I | t ≠ 0})ᶜ := by ext t; simp
    rw [hcompl]
    exact hpre_closed.isOpen_compl
  rcases isClopen_iff.mp ⟨isClosed_singleton, hopen⟩ with hemp | huniv
  · exact Set.singleton_ne_empty (0 : I) hemp
  · have h1 : (1 : I) ∈ ({(0 : I)} : Set I) := by rw [huniv]; trivial
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- **Topological impossibility theorem (irreparability of Theorem 1)**:
for the single Product-logic clause `Φ₀ = { 0 ≤ ¬_Π x₀ ≤ 0 }`, NO bounded polynomial MINLP
problem `P` (with arbitrary finite auxiliary variables, polynomial constraints, integer
variables, and linear objective) and NO coordinate projection `π` can have either
`π '' F(P) = satisfyingValuations Φ₀` or `π '' O(P) = satisfyingValuations Φ₀`. -/
theorem no_bounded_minlp_captures_prodNot_clause {V : Type*} [DecidableEq V]
    (P : MinlpProblem V) (a b : P.vars → ℝ)
    (hbdd : ∀ f ∈ P.Feasible, ∀ v : P.vars, f v ∈ Set.Icc (a v) (b v))
    (π : Assignment P → Valuation (clauseSetVars nonClosedProdNotClauseSet))
    (hπ : Continuous π) :
    π '' P.Feasible ≠ satisfyingValuations nonClosedProdNotClauseSet ∧
    π '' P.Optimal ≠ satisfyingValuations nonClosedProdNotClauseSet := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply not_isClosed_satisfyingValuations_prodNot
    rw [← h]
    exact P.isClosed_image_feasible_of_bounded a b hbdd hπ
  · apply not_isClosed_satisfyingValuations_prodNot
    rw [← h]
    exact P.isClosed_image_optimal_of_bounded a b hbdd hπ

end Papers.arxiv_2604_15992
