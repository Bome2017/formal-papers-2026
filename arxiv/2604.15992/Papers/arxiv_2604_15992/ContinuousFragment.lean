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
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Completeness and Continuous-Fragment Soundness (`arXiv:2604.15992`)

This module proves the positive theorems that DO hold for the MINLP translation of Pablo F.
Castro, *"Solving Fuzzy Satisfiability via Mixed-Integer Non-Linear Programming"*
(`arXiv:2604.15992`):

1. **Full-language feasibility completeness (continuous `x'`)**: under continuous `x' ∈ [0, 1]`
   (`prodImpAuxInt = false`, matching Algorithm 1 line 204 and the Appendix proofs), every
   satisfying valuation extends to a feasible assignment of `P_Φ` (`satProcedure_of_isSatInf`,
   `satisfyingValuations_subset_feasibleValuations`).
2. **Continuous-fragment soundness, solution preservation, and correctness**: for every
   formula and clause set in the continuous operator fragment `{var, const, ⇒_Ł, ∧_Π, ∨_Π}`
   (which expresses all of Łukasiewicz logic plus Gödel `min`/`max` and Product conjunction and
   disjunction), EVERY feasible solution `f ∈ F(P_Φ)` evaluates every subformula faithfully,
   yielding `feasibleValuations b Φ = satisfyingValuations Φ` and the exact SAT equivalence
   `IsSatInf Φ ↔ satProcedure b Φ` (Theorem 2 restricted to the continuous fragment).
3. **Pure positive Product fragment (`{var, const, ∧_Π, ∨_Π}`)**: since `M = ∅`, every
   feasible assignment is optimal and uniquely determined by its restriction to fuzzy
   variables, so the literal statements of Lemma 1, Lemma 2 (`∃!`), Theorem 1, and Theorem 2
   all hold on this fragment.

## Main results

- `satProcedure_of_isSatInf`: completeness of Algorithm 2 (full language, `prodImpAuxInt = false`).
- `lemma_minlp_to_sat_of_continuous`: feasible soundness of subformula variables on the
  continuous fragment (stronger than optimality).
- `feasibleValuations_eq_satisfyingValuations_of_continuous`: exact solution correspondence
  `{ f|_X | f ∈ F(P_Φ) } = { v ∈ [0, 1]^X | v ⊨_∞ Φ }` on the continuous fragment.
- `theorem_correctness_of_continuous`: `IsSatInf Φ ↔ satProcedure b Φ` on the continuous
  fragment.
- `lemma_sat_to_minlp_of_pureProductPos`, `theorem_iso_of_pureProductPos`: literal Lemma 2
  and Theorem 1 on `{var, const, ∧_Π, ∨_Π}`.
-/

public section

namespace Papers.arxiv_2604_15992

open scoped unitInterval

/-! ### Canonical feasible extension of any fuzzy valuation -/

/-- Canonical MINLP variable assignment induced by a total fuzzy valuation `v : α → [0, 1]`,
setting every subformula variable `x_φ` to `v(φ)` and every indicator/auxiliary variable to
its intended value in Algorithm 1 (`main.tex:167-223`, Appendix `main.tex:452-479`). -/
noncomputable def canonicalVal {α : Type*} (v : α → I) : MinlpVar α → ℝ
  | .fuzzy x => (v x : ℝ)
  | .sub φ => (φ.eval v : ℝ)
  | .ind (.lukImp φ ψ) => if φ.eval v ≤ ψ.eval v then 0 else 1
  | .ind (.prodImp φ ψ) => if φ.eval v ≤ ψ.eval v then 0 else 1
  | .ind (.prodNot φ) => if φ.eval v = 0 then 0 else 1
  | .ind _ => 0
  | .aux (.prodImp φ ψ) =>
      if φ.eval v ≤ ψ.eval v then 0 else (ψ.eval v : ℝ) / (φ.eval v : ℝ)
  | .aux _ => 0

@[simp]
theorem canonicalVal_fuzzy {α : Type*} (v : α → I) (x : α) :
    canonicalVal v (.fuzzy x) = (v x : ℝ) := by rfl

@[simp]
theorem canonicalVal_sub {α : Type*} (v : α → I) (φ : FuzzyFormula α) :
    canonicalVal v (.sub φ) = (φ.eval v : ℝ) := by rfl

@[simp]
theorem canonicalVal_ind_lukImp {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    canonicalVal v (.ind (.lukImp φ ψ)) = if φ.eval v ≤ ψ.eval v then 0 else 1 := by rfl

@[simp]
theorem canonicalVal_ind_prodImp {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    canonicalVal v (.ind (.prodImp φ ψ)) = if φ.eval v ≤ ψ.eval v then 0 else 1 := by rfl

@[simp]
theorem canonicalVal_ind_prodNot {α : Type*} (v : α → I) (φ : FuzzyFormula α) :
    canonicalVal v (.ind (.prodNot φ)) = if φ.eval v = 0 then 0 else 1 := by rfl

@[simp]
theorem canonicalVal_aux_prodImp {α : Type*} (v : α → I) (φ ψ : FuzzyFormula α) :
    canonicalVal v (.aux (.prodImp φ ψ)) =
      if φ.eval v ≤ ψ.eval v then 0 else (ψ.eval v : ℝ) / (φ.eval v : ℝ) := by rfl

@[simp]
theorem canonicalVal_valVar {α : Type*} (v : α → I) (φ : FuzzyFormula α) :
    canonicalVal v (valVar φ) = (φ.eval v : ℝ) := by
  cases φ <;> simp [canonicalVal]

/-- The canonical assignment satisfies every constraint of `formulaConstraints φ` for every
fuzzy formula `φ` in the full language. -/
theorem holds_formulaConstraints_canonicalVal {α : Type*} (v : α → I) (φ : FuzzyFormula α) :
    ∀ q ∈ formulaConstraints φ, q.Holds (canonicalVal v) := by
  induction φ with
  | var x =>
    rw [holds_formulaConstraints_var]
    exact (v x).2
  | const k =>
    rw [holds_formulaConstraints_const]
    have hmem : (k.toUnitInterval : ℝ) ∈ Set.Icc (0 : ℝ) 1 := k.toUnitInterval.2
    rw [RatUnit.coe_toUnitInterval] at hmem
    simp only [canonicalVal, FuzzyFormula.eval_const, RatUnit.coe_toUnitInterval, and_true]
    exact hmem
  | lukImp a b iha ihb =>
    rw [holds_formulaConstraints_lukImp]
    refine ⟨((FuzzyFormula.lukImp a b).eval v).2, ?_, ?_, ?_, iha, ihb⟩
    · simp only [canonicalVal]
      split_ifs <;> norm_num
    · rw [canonicalVal_valVar, canonicalVal_valVar]
      simp only [canonicalVal]
      split_ifs with hle
      · have hle' : (a.eval v : ℝ) ≤ (b.eval v : ℝ) := hle
        linarith
      · linarith [(a.eval v).2.2, (b.eval v).2.1]
    · rw [canonicalVal_valVar, canonicalVal_valVar]
      simp only [canonicalVal, FuzzyFormula.eval_lukImp, coe_lukImp]
      split_ifs <;> ring
  | prodAnd a b iha ihb =>
    rw [holds_formulaConstraints_prodAnd]
    refine ⟨((FuzzyFormula.prodAnd a b).eval v).2, ?_, iha, ihb⟩
    rw [canonicalVal_valVar, canonicalVal_valVar]
    simp [canonicalVal]
  | prodOr a b iha ihb =>
    rw [holds_formulaConstraints_prodOr]
    refine ⟨((FuzzyFormula.prodOr a b).eval v).2, ?_, iha, ihb⟩
    rw [canonicalVal_valVar, canonicalVal_valVar]
    simp [canonicalVal]
  | prodImp a b iha ihb =>
    rw [holds_formulaConstraints_prodImp]
    refine ⟨((FuzzyFormula.prodImp a b).eval v).2, ?_, ?_, ?_, ?_, ?_, ?_, iha, ihb⟩
    · simp only [canonicalVal]
      split_ifs <;> norm_num
    · simp only [canonicalVal]
      split_ifs with hle
      · norm_num
      · exact unitInterval.div_mem (b.eval v).2.1 (a.eval v).2.1
          (le_of_lt (not_le.mp hle))
    · rw [canonicalVal_valVar, canonicalVal_valVar]
      simp only [canonicalVal]
      split_ifs with hle
      · have hle' : (a.eval v : ℝ) ≤ (b.eval v : ℝ) := hle
        linarith
      · linarith [(a.eval v).2.2, (b.eval v).2.1]
    · simp only [canonicalVal]
      split_ifs with hle
      · norm_num
      · exact (unitInterval.div_mem (b.eval v).2.1 (a.eval v).2.1
          (le_of_lt (not_le.mp hle))).2
    · rw [canonicalVal_valVar, canonicalVal_valVar]
      simp only [canonicalVal]
      split_ifs with hle
      · ring
      · have hpos : (0 : ℝ) < (a.eval v : ℝ) :=
          lt_of_le_of_lt (b.eval v).2.1 (not_le.mp hle)
        have hne : (a.eval v : ℝ) ≠ 0 := ne_of_gt hpos
        field_simp [hne]
    · simp only [canonicalVal, FuzzyFormula.eval_prodImp, coe_prodImp]
      split_ifs <;> ring
  | prodNot a iha =>
    rw [holds_formulaConstraints_prodNot]
    refine ⟨((FuzzyFormula.prodNot a).eval v).2, ?_, ?_, ?_, iha⟩
    · simp only [canonicalVal]
      split_ifs <;> norm_num
    · rw [canonicalVal_valVar]
      simp only [canonicalVal]
      split_ifs with hzero
      · simp [hzero]
      · exact (a.eval v).2.2
    · simp only [canonicalVal, FuzzyFormula.eval_prodNot, coe_prodNot]
      split_ifs <;> ring

/-- On continuous-fragment formulas, `formulaIntVars` is independent of `prodImpAuxInt`. -/
theorem formulaIntVars_eq_of_continuous {α : Type*} [DecidableEq α] (b : Bool)
    {φ : FuzzyFormula α} (hφ : φ.IsContinuousFragment) :
    formulaIntVars b φ = formulaIntVars false φ := by
  induction φ with
  | var _ | const _ => simp
  | lukImp a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_lukImp] at hφ
    simp [iha hφ.1, ihc hφ.2]
  | prodAnd a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_prodAnd] at hφ
    simp [iha hφ.1, ihc hφ.2]
  | prodOr a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_prodOr] at hφ
    simp [iha hφ.1, ihc hφ.2]
  | prodImp _ _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodImp _ _) hφ)
  | prodNot _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodNot _) hφ)

/-- Under continuous `x'` (`prodImpAuxInt = false`), `canonicalVal v` assigns an integer
(`0` or `1`) to every integer variable in `formulaIntVars false φ`. -/
theorem canonicalVal_int_of_mem_formulaIntVars_false {α : Type*} [DecidableEq α]
    (v : α → I) (φ : FuzzyFormula α) {z : MinlpVar α} (hz : z ∈ formulaIntVars false φ) :
    ∃ k : ℤ, canonicalVal v z = k := by
  induction φ with
  | var _ | const _ => simp at hz
  | lukImp a c iha ihc =>
    simp only [formulaIntVars_lukImp, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | ha | hc
    · simp only [canonicalVal]
      split_ifs
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · exact iha ha
    · exact ihc hc
  | prodAnd a c iha ihc =>
    simp only [formulaIntVars_prodAnd, Finset.mem_union] at hz
    rcases hz with ha | hc
    · exact iha ha
    · exact ihc hc
  | prodOr a c iha ihc =>
    simp only [formulaIntVars_prodOr, Finset.mem_union] at hz
    rcases hz with ha | hc
    · exact iha ha
    · exact ihc hc
  | prodImp a c iha ihc =>
    simp only [formulaIntVars_prodImp, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | ha | hc
    · simp only [canonicalVal]
      split_ifs
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · exact iha ha
    · exact ihc hc
  | prodNot a iha =>
    simp only [formulaIntVars_prodNot, Finset.mem_insert] at hz
    rcases hz with rfl | ha
    · simp only [canonicalVal]
      split_ifs
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · exact iha ha

/-- Restriction of `canonicalVal v` to `P.vars` satisfies every constraint of `formulaConstraints φ`
whenever `formulaVars φ ⊆ P.vars`. -/
private theorem holds_extendZero_canonicalVal {α : Type*} [DecidableEq α]
    {P : MinlpProblem (MinlpVar α)} (v : α → I) {φ : FuzzyFormula α}
    (hsub : formulaVars φ ⊆ P.vars) :
    ∀ q ∈ formulaConstraints φ,
      q.Holds (Assignment.extendZero (P := P) (fun u ↦ canonicalVal v u.1)) := by
  intro q hq
  have hvars : q.vars ⊆ P.vars := (formulaConstraints_vars_subset φ q hq).trans hsub
  rw [PolyConstraint.holds_iff_of_eq_on_vars q (g := canonicalVal v)]
  · exact holds_formulaConstraints_canonicalVal v φ q hq
  · intro u hu
    exact Assignment.extendZero_of_mem _ (hvars hu)

/-- **Full-language feasibility completeness (continuous `x'`)**: every satisfying valuation
of a finite clause set `Φ` belongs to `feasibleValuations false Φ`. -/
theorem satisfyingValuations_subset_feasibleValuations {α : Type*} [DecidableEq α]
    (Φ : Finset (FuzzyClause α)) :
    satisfyingValuations Φ ⊆ feasibleValuations false Φ := by
  intro v hv
  rw [mem_satisfyingValuations_iff, satisfiesClausesOn_iff] at hv
  rw [mem_feasibleValuations_iff]
  let f : Assignment (clauseSetMinlp false Φ) := fun u ↦ canonicalVal v.extendZero u.1
  have hf : f ∈ (clauseSetMinlp false Φ).Feasible := by
    rw [mem_clauseSetMinlp_feasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      exact holds_extendZero_canonicalVal v.extendZero
        (by
          rw [clauseSetMinlp_vars_eq]
          exact Finset.subset_biUnion_of_mem (fun c ↦ formulaVars c.formula) hc)
    · intro c hc
      have hmem : valVar c.formula ∈ (clauseSetMinlp false Φ).vars := by
        rw [clauseSetMinlp_vars_eq]
        exact Finset.mem_biUnion.mpr ⟨c, hc, valVar_mem_formulaVars c.formula⟩
      rw [Assignment.extendZero_of_mem f hmem]
      change (c.lower : ℝ) ≤ canonicalVal v.extendZero (valVar c.formula) ∧
        canonicalVal v.extendZero (valVar c.formula) ≤ (c.upper : ℝ)
      rw [canonicalVal_valVar, ← FuzzyFormula.evalOn_eq_eval_extendZero]
      exact hv c hc
    · intro z hz
      rw [clauseSetMinlp_intVars_eq] at hz
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp hz
      exact canonicalVal_int_of_mem_formulaIntVars_false v.extendZero c.formula hzc
  refine ⟨f, hf, ?_⟩
  funext x
  ext
  simp [f, canonicalVal]

/-- **Completeness of Algorithm 2 under continuous `x'`**: if `Φ` is `SAT_∞`, then
`satProcedure false Φ` holds. -/
theorem satProcedure_of_isSatInf {α : Type*} [DecidableEq α]
    (Φ : Finset (FuzzyClause α)) (h : IsSatInf Φ) :
    satProcedure false Φ := by
  obtain ⟨v, hv⟩ := (isSatInf_iff Φ).mp h
  obtain ⟨f, hf, _⟩ := (mem_feasibleValuations_iff false Φ v).mp
    (satisfyingValuations_subset_feasibleValuations Φ hv)
  rw [satProcedure_iff]
  exact ⟨f, hf⟩

/-! ### Continuous-fragment soundness, solution preservation, and correctness -/

/-- Subformulas of a continuous-fragment formula belong to the continuous fragment. -/
theorem isContinuousFragment_of_mem_subformulas {α : Type*} [DecidableEq α]
    {φ ψ : FuzzyFormula α} (hψ : ψ.IsContinuousFragment) (hmem : φ ∈ ψ.subformulas) :
    φ.IsContinuousFragment := by
  induction ψ with
  | var x =>
    simp only [FuzzyFormula.subformulas_var, Finset.mem_singleton] at hmem
    subst hmem
    exact FuzzyFormula.isContinuousFragment_var x
  | const k =>
    simp only [FuzzyFormula.subformulas_const, Finset.mem_singleton] at hmem
    subst hmem
    exact FuzzyFormula.isContinuousFragment_const k
  | lukImp a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_lukImp] at hψ
    simp only [FuzzyFormula.subformulas_lukImp, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with rfl | ha | hc
    · exact (FuzzyFormula.isContinuousFragment_lukImp a c).mpr hψ
    · exact iha hψ.1 ha
    · exact ihc hψ.2 hc
  | prodAnd a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_prodAnd] at hψ
    simp only [FuzzyFormula.subformulas_prodAnd, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with rfl | ha | hc
    · exact (FuzzyFormula.isContinuousFragment_prodAnd a c).mpr hψ
    · exact iha hψ.1 ha
    · exact ihc hψ.2 hc
  | prodOr a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_prodOr] at hψ
    simp only [FuzzyFormula.subformulas_prodOr, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with rfl | ha | hc
    · exact (FuzzyFormula.isContinuousFragment_prodOr a c).mpr hψ
    · exact iha hψ.1 ha
    · exact ihc hψ.2 hc
  | prodImp _ _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodImp _ _) hψ)
  | prodNot _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodNot _) hψ)

/-- Core inductive soundness lemma on the continuous fragment `{var, const, ⇒_Ł, ∧_Π, ∨_Π}`:
for ANY assignment `g : MinlpVar α → ℝ` satisfying `formulaConstraints φ` and integrality on
`formulaIntVars b φ` (without any optimality assumption), `g (valVar φ) = φ.eval v` whenever
`g` agrees with `v` on `Var(φ)`. -/
theorem eval_eq_of_holds_continuous {α : Type*} [DecidableEq α] (b : Bool)
    {φ : FuzzyFormula α} (hφ : φ.IsContinuousFragment)
    {g : MinlpVar α → ℝ} (hg : ∀ q ∈ formulaConstraints φ, q.Holds g)
    (hint : ∀ z ∈ formulaIntVars b φ, ∃ k : ℤ, g z = k)
    {v : α → I} (hv : ∀ x ∈ φ.vars, g (.fuzzy x) = (v x : ℝ)) :
    g (valVar φ) = (φ.eval v : ℝ) := by
  induction φ with
  | var x =>
    rw [valVar_var, FuzzyFormula.eval_var]
    exact hv x (by simp)
  | const k =>
    have hc := (holds_formulaConstraints_const g k).mp hg
    simpa [valVar_const] using hc.2
  | lukImp a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_lukImp] at hφ
    obtain ⟨hr, hx, hineq, heq, hga, hgc⟩ := (holds_formulaConstraints_lukImp g a c).mp hg
    have hint_a : ∀ z ∈ formulaIntVars b a, ∃ k : ℤ, g z = k := fun z hz ↦
      hint z (by
        rw [formulaIntVars_lukImp]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
    have hint_c : ∀ z ∈ formulaIntVars b c, ∃ k : ℤ, g z = k := fun z hz ↦
      hint z (by
        rw [formulaIntVars_lukImp]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
    have ha := iha hφ.1 hga hint_a (fun x hxm ↦
      hv x (by rw [FuzzyFormula.vars_lukImp]; exact Finset.mem_union_left _ hxm))
    have hc := ihc hφ.2 hgc hint_c (fun x hxm ↦
      hv x (by rw [FuzzyFormula.vars_lukImp]; exact Finset.mem_union_right _ hxm))
    obtain ⟨k, hk⟩ := hint (.ind (.lukImp a c)) (by simp)
    have hbin : g (.ind (.lukImp a c)) = 0 ∨ g (.ind (.lukImp a c)) = 1 := by
      rw [hk] at hx
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hx.1
      have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hx.2
      have hor : k = 0 ∨ k = 1 := by omega
      rcases hor with rfl | rfl
      · left; simpa using hk
      · right; simpa using hk
    rw [ha, hc] at heq hineq
    rw [valVar_lukImp, FuzzyFormula.eval_lukImp, coe_lukImp]
    by_cases hle : a.eval v ≤ c.eval v
    · simp only [hle, ↓reduceIte]
      have hle' : (a.eval v : ℝ) ≤ (c.eval v : ℝ) := hle
      rcases hbin with hx0 | hx1
      · rw [hx0] at heq
        linarith
      · rw [hx1] at heq
        linarith [hr.2]
    · simp only [hle, ↓reduceIte]
      have hlt : (c.eval v : ℝ) < (a.eval v : ℝ) := not_le.mp hle
      rcases hbin with hx0 | hx1
      · linarith
      · rw [hx1] at heq
        linarith
  | prodAnd a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_prodAnd] at hφ
    obtain ⟨_, heq, hga, hgc⟩ := (holds_formulaConstraints_prodAnd g a c).mp hg
    have hint_a : ∀ z ∈ formulaIntVars b a, ∃ k : ℤ, g z = k := fun z hz ↦
      hint z (by rw [formulaIntVars_prodAnd]; exact Finset.mem_union_left _ hz)
    have hint_c : ∀ z ∈ formulaIntVars b c, ∃ k : ℤ, g z = k := fun z hz ↦
      hint z (by rw [formulaIntVars_prodAnd]; exact Finset.mem_union_right _ hz)
    have ha := iha hφ.1 hga hint_a (fun x hxm ↦
      hv x (by rw [FuzzyFormula.vars_prodAnd]; exact Finset.mem_union_left _ hxm))
    have hc := ihc hφ.2 hgc hint_c (fun x hxm ↦
      hv x (by rw [FuzzyFormula.vars_prodAnd]; exact Finset.mem_union_right _ hxm))
    rw [valVar_prodAnd, FuzzyFormula.eval_prodAnd, coe_prodAnd, heq, ha, hc]
  | prodOr a c iha ihc =>
    rw [FuzzyFormula.isContinuousFragment_prodOr] at hφ
    obtain ⟨_, heq, hga, hgc⟩ := (holds_formulaConstraints_prodOr g a c).mp hg
    have hint_a : ∀ z ∈ formulaIntVars b a, ∃ k : ℤ, g z = k := fun z hz ↦
      hint z (by rw [formulaIntVars_prodOr]; exact Finset.mem_union_left _ hz)
    have hint_c : ∀ z ∈ formulaIntVars b c, ∃ k : ℤ, g z = k := fun z hz ↦
      hint z (by rw [formulaIntVars_prodOr]; exact Finset.mem_union_right _ hz)
    have ha := iha hφ.1 hga hint_a (fun x hxm ↦
      hv x (by rw [FuzzyFormula.vars_prodOr]; exact Finset.mem_union_left _ hxm))
    have hc := ihc hφ.2 hgc hint_c (fun x hxm ↦
      hv x (by rw [FuzzyFormula.vars_prodOr]; exact Finset.mem_union_right _ hxm))
    rw [valVar_prodOr, FuzzyFormula.eval_prodOr, coe_prodOr, heq, ha, hc]
  | prodImp _ _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodImp _ _) hφ)
  | prodNot _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodNot _) hφ)

/-- **Positive Lemma 1 on the continuous fragment (even for all feasible assignments)**:
for any formula `ψ` in `{var, const, ⇒_Ł, ∧_Π, ∨_Π}`, any subformula `φ` of `ψ`, and any
feasible assignment `f ∈ F(P_ψ)`, `f(x_φ) = f|_X(φ)`. -/
theorem lemma_minlp_to_sat_of_continuous {α : Type*} [DecidableEq α] (b : Bool)
    {ψ : FuzzyFormula α} (hψ : ψ.IsContinuousFragment)
    {φ : FuzzyFormula α} (hφ : φ ∈ ψ.subformulas)
    (f : Assignment (formulaMinlp b ψ)) (hf : f ∈ (formulaMinlp b ψ).Feasible) :
    f ⟨valVar φ, valVar_mem_formulaMinlp_vars b hφ⟩ =
      (φ.evalOn (restrictFormulaValuation b ψ f hf) : ℝ) := by
  obtain ⟨hcon, hint⟩ := (mem_formulaMinlp_feasible_iff b ψ).mp hf
  have hcon_φ : ∀ q ∈ formulaConstraints φ, q.Holds f.extendZero := fun q hq ↦
    hcon q (formulaConstraints_subset_of_mem_subformulas hφ hq)
  have hint_φ : ∀ z ∈ formulaIntVars b φ, ∃ k : ℤ, f.extendZero z = k := by
    intro z hz
    have hsub : formulaIntVars b φ ⊆ formulaIntVars b ψ := by
      clear hcon hcon_φ hint hf f
      induction ψ with
      | var _ =>
        simp only [FuzzyFormula.subformulas_var, Finset.mem_singleton] at hφ
        subst hφ
        exact Finset.Subset.rfl
      | const _ =>
        simp only [FuzzyFormula.subformulas_const, Finset.mem_singleton] at hφ
        subst hφ
        exact Finset.Subset.rfl
      | lukImp a c iha ihc =>
        rw [FuzzyFormula.isContinuousFragment_lukImp] at hψ
        simp only [FuzzyFormula.subformulas_lukImp, Finset.mem_insert, Finset.mem_union] at hφ
        rcases hφ with rfl | ha | hc
        · exact Finset.Subset.rfl
        · rw [formulaIntVars_lukImp]
          exact (iha hψ.1 ha).trans <|
            Finset.subset_union_left.trans (Finset.subset_insert _ _)
        · rw [formulaIntVars_lukImp]
          exact (ihc hψ.2 hc).trans <|
            Finset.subset_union_right.trans (Finset.subset_insert _ _)
      | prodAnd a c iha ihc =>
        rw [FuzzyFormula.isContinuousFragment_prodAnd] at hψ
        simp only [FuzzyFormula.subformulas_prodAnd, Finset.mem_insert, Finset.mem_union] at hφ
        rcases hφ with rfl | ha | hc
        · exact Finset.Subset.rfl
        · rw [formulaIntVars_prodAnd]
          exact (iha hψ.1 ha).trans Finset.subset_union_left
        · rw [formulaIntVars_prodAnd]
          exact (ihc hψ.2 hc).trans Finset.subset_union_right
      | prodOr a c iha ihc =>
        rw [FuzzyFormula.isContinuousFragment_prodOr] at hψ
        simp only [FuzzyFormula.subformulas_prodOr, Finset.mem_insert, Finset.mem_union] at hφ
        rcases hφ with rfl | ha | hc
        · exact Finset.Subset.rfl
        · rw [formulaIntVars_prodOr]
          exact (iha hψ.1 ha).trans Finset.subset_union_left
        · rw [formulaIntVars_prodOr]
          exact (ihc hψ.2 hc).trans Finset.subset_union_right
      | prodImp _ _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodImp _ _) hψ)
      | prodNot _ => exact False.elim ((FuzzyFormula.not_isContinuousFragment_prodNot _) hψ)
    have hzψ : z ∈ (formulaMinlp b ψ).intVars := by
      rw [formulaMinlp_intVars_eq]
      exact hsub hz
    obtain ⟨k, hk⟩ := hint z hzψ
    exact ⟨k, by rw [Assignment.extendZero_of_mem _ ((formulaMinlp b ψ).intVars_subset hzψ), hk]⟩
  have heq := eval_eq_of_holds_continuous b (isContinuousFragment_of_mem_subformulas hψ hφ)
    hcon_φ hint_φ (v := (restrictFormulaValuation b ψ f hf).extendZero) (fun x hx ↦ by
      have hxψ : x ∈ ψ.vars := FuzzyFormula.vars_subset_of_mem_subformulas hφ hx
      rw [Assignment.extendZero_of_mem _ (fuzzy_mem_formulaMinlp_vars b ψ hxψ),
        Valuation.extendZero_apply_of_mem _ hxψ, coe_restrictFormulaValuation])
  rw [Assignment.extendZero_of_mem _ (valVar_mem_formulaMinlp_vars b hφ),
    ← FuzzyFormula.evalOn_eq_eval_extendZero] at heq
  exact heq

/-- **Exact solution preservation (under feasibility) on the continuous fragment**:
for any finite clause set `Φ` whose formulas lie in `{var, const, ⇒_Ł, ∧_Π, ∨_Π}`,
`{ f|_X | f ∈ F(P_Φ) } = { v ∈ [0, 1]^X | v ⊨_∞ Φ }`. -/
theorem feasibleValuations_eq_satisfyingValuations_of_continuous {α : Type*} [DecidableEq α]
    (b : Bool) (Φ : Finset (FuzzyClause α))
    (hΦ : ∀ c ∈ Φ, c.formula.IsContinuousFragment) :
    feasibleValuations b Φ = satisfyingValuations Φ := by
  ext v
  rw [mem_feasibleValuations_iff, mem_satisfyingValuations_iff, satisfiesClausesOn_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩ c hc
    obtain ⟨hform, hbound, hint⟩ := (mem_clauseSetMinlp_feasible_iff b Φ).mp hf
    have hint_c : ∀ z ∈ formulaIntVars b c.formula, ∃ k : ℤ, f.extendZero z = k := by
      intro z hz
      have hzΦ : z ∈ (clauseSetMinlp b Φ).intVars := by
        rw [clauseSetMinlp_intVars_eq]
        exact Finset.mem_biUnion.mpr ⟨c, hc, hz⟩
      obtain ⟨k, hk⟩ := hint z hzΦ
      exact ⟨k, by
        rw [Assignment.extendZero_of_mem _ ((clauseSetMinlp b Φ).intVars_subset hzΦ), hk]⟩
    have heval := eval_eq_of_holds_continuous b (hΦ c hc) (hform c hc) hint_c
      (v := (restrictClauseValuation b Φ f hf).extendZero) (fun x hx ↦ by
        have hxΦ : x ∈ clauseSetVars Φ := FuzzyClause.vars_subset_clauseSetVars hc hx
        rw [Assignment.extendZero_of_mem _ (fuzzy_mem_clauseSetMinlp_vars b Φ hxΦ),
          Valuation.extendZero_apply_of_mem _ hxΦ, coe_restrictClauseValuation])
    have hbc := hbound c hc
    rw [heval, ← FuzzyFormula.evalOn_eq_eval_extendZero] at hbc
    exact hbc
  · intro hv
    let f : Assignment (clauseSetMinlp b Φ) := fun u ↦ canonicalVal v.extendZero u.1
    have hf : f ∈ (clauseSetMinlp b Φ).Feasible := by
      rw [mem_clauseSetMinlp_feasible_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        exact holds_extendZero_canonicalVal v.extendZero
          (by
            rw [clauseSetMinlp_vars_eq]
            exact Finset.subset_biUnion_of_mem (fun c ↦ formulaVars c.formula) hc)
      · intro c hc
        have hmem : valVar c.formula ∈ (clauseSetMinlp b Φ).vars := by
          rw [clauseSetMinlp_vars_eq]
          exact Finset.mem_biUnion.mpr ⟨c, hc, valVar_mem_formulaVars c.formula⟩
        rw [Assignment.extendZero_of_mem f hmem]
        change (c.lower : ℝ) ≤ canonicalVal v.extendZero (valVar c.formula) ∧
          canonicalVal v.extendZero (valVar c.formula) ≤ (c.upper : ℝ)
        rw [canonicalVal_valVar, ← FuzzyFormula.evalOn_eq_eval_extendZero]
        exact hv c hc
      · intro z hz
        rw [clauseSetMinlp_intVars_eq] at hz
        obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
        rw [formulaIntVars_eq_of_continuous b (hΦ c hc)] at hzc
        exact canonicalVal_int_of_mem_formulaIntVars_false v.extendZero c.formula hzc
    refine ⟨f, hf, ?_⟩
    funext x
    ext
    simp [f, canonicalVal]

/-- **Positive Theorem 2 on the continuous fragment**: for any finite clause set `Φ` whose
formulas belong to `{var, const, ⇒_Ł, ∧_Π, ∨_Π}` (covering all of Łukasiewicz logic plus
Gödel `min`/`max` and Product conjunction/disjunction), `Φ` is `SAT_∞` iff Algorithm 2
returns `"SAT"`. -/
theorem theorem_correctness_of_continuous {α : Type*} [DecidableEq α] (b : Bool)
    (Φ : Finset (FuzzyClause α)) (hΦ : ∀ c ∈ Φ, c.formula.IsContinuousFragment) :
    IsSatInf Φ ↔ satProcedure b Φ := by
  rw [isSatInf_iff, satProcedure_iff,
    ← feasibleValuations_eq_satisfyingValuations_of_continuous b Φ hΦ]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨f, hf, _⟩ := (mem_feasibleValuations_iff b Φ v).mp hv
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨restrictClauseValuation b Φ f hf, (mem_feasibleValuations_iff b Φ _).mpr ⟨f, hf, rfl⟩⟩

/-! ### Pure positive Product fragment (`{var, const, ∧_Π, ∨_Π}`): literal Lemma 2 & Theorem 1 -/

/-- Pure positive Product formulas generate no minimized variables (`M = ∅`). -/
theorem formulaMinVars_eq_empty_of_pureProductPos {α : Type*} [DecidableEq α]
    {φ : FuzzyFormula α} (hφ : φ.IsPureProductPos) :
    formulaMinVars φ = ∅ := by
  induction φ with
  | var _ | const _ => simp
  | lukImp _ _ => exact False.elim ((FuzzyFormula.not_isPureProductPos_lukImp _ _) hφ)
  | prodImp _ _ => exact False.elim ((FuzzyFormula.not_isPureProductPos_prodImp _ _) hφ)
  | prodNot _ => exact False.elim ((FuzzyFormula.not_isPureProductPos_prodNot _) hφ)
  | prodAnd a c iha ihc =>
    rw [FuzzyFormula.isPureProductPos_prodAnd] at hφ
    simp [iha hφ.1, ihc hφ.2]
  | prodOr a c iha ihc =>
    rw [FuzzyFormula.isPureProductPos_prodOr] at hφ
    simp [iha hφ.1, ihc hφ.2]

/-- Pure positive Product formulas generate only `.fuzzy` and `.sub` variables (every variable
in `formulaVars φ` is `valVar ψ` for some subformula `ψ ∈ φ.subformulas`). -/
theorem exists_subformula_valVar_of_pureProductPos {α : Type*} [DecidableEq α]
    {φ : FuzzyFormula α} (hφ : φ.IsPureProductPos) {u : MinlpVar α} (hu : u ∈ formulaVars φ) :
    ∃ ψ ∈ φ.subformulas, valVar ψ = u := by
  induction φ with
  | var x =>
    simp only [formulaVars_var, Finset.mem_singleton] at hu
    exact ⟨.var x, FuzzyFormula.self_mem_subformulas _, by rw [valVar_var, hu]⟩
  | const k =>
    simp only [formulaVars_const, Finset.mem_singleton] at hu
    exact ⟨.const k, FuzzyFormula.self_mem_subformulas _, by rw [valVar_const, hu]⟩
  | lukImp _ _ => exact False.elim ((FuzzyFormula.not_isPureProductPos_lukImp _ _) hφ)
  | prodImp _ _ => exact False.elim ((FuzzyFormula.not_isPureProductPos_prodImp _ _) hφ)
  | prodNot _ => exact False.elim ((FuzzyFormula.not_isPureProductPos_prodNot _) hφ)
  | prodAnd a c iha ihc =>
    rw [FuzzyFormula.isPureProductPos_prodAnd] at hφ
    simp only [formulaVars_prodAnd, Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl | ha | hc
    · exact ⟨.prodAnd a c, FuzzyFormula.self_mem_subformulas _, valVar_prodAnd a c⟩
    · obtain ⟨ψ, hψ, heq⟩ := iha hφ.1 ha
      exact ⟨ψ, by rw [FuzzyFormula.subformulas_prodAnd]; exact
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hψ), heq⟩
    · obtain ⟨ψ, hψ, heq⟩ := ihc hφ.2 hc
      exact ⟨ψ, by rw [FuzzyFormula.subformulas_prodAnd]; exact
        Finset.mem_insert_of_mem (Finset.mem_union_right _ hψ), heq⟩
  | prodOr a c iha ihc =>
    rw [FuzzyFormula.isPureProductPos_prodOr] at hφ
    simp only [formulaVars_prodOr, Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl | ha | hc
    · exact ⟨.prodOr a c, FuzzyFormula.self_mem_subformulas _, valVar_prodOr a c⟩
    · obtain ⟨ψ, hψ, heq⟩ := iha hφ.1 ha
      exact ⟨ψ, by rw [FuzzyFormula.subformulas_prodOr]; exact
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hψ), heq⟩
    · obtain ⟨ψ, hψ, heq⟩ := ihc hφ.2 hc
      exact ⟨ψ, by rw [FuzzyFormula.subformulas_prodOr]; exact
        Finset.mem_insert_of_mem (Finset.mem_union_right _ hψ), heq⟩

/-- On pure positive Product clause sets, `O(P_Φ) = F(P_Φ)` because `M = ∅`. -/
theorem optimal_eq_feasible_of_pureProductPos {α : Type*} [DecidableEq α] (b : Bool)
    (Φ : Finset (FuzzyClause α)) (hΦ : ∀ c ∈ Φ, c.formula.IsPureProductPos) :
    (clauseSetMinlp b Φ).Optimal = (clauseSetMinlp b Φ).Feasible := by
  have hobj : ∀ f : Assignment (clauseSetMinlp b Φ), (clauseSetMinlp b Φ).obj f = 0 := by
    intro f
    rw [clauseSetMinlp_obj_eq_sum_minVars]
    have hM : Φ.biUnion (fun c ↦ formulaMinVars c.formula) = ∅ := by
      ext u
      simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro c hc
      rw [formulaMinVars_eq_empty_of_pureProductPos (hΦ c hc)]
      simp
    simp [hM]
  ext f
  rw [MinlpProblem.mem_optimal_iff]
  constructor
  · exact fun hf ↦ hf.1
  · intro hf
    exact ⟨hf, fun g _ ↦ by rw [hobj f, hobj g]⟩

/-- **Literal Theorem 1 (`th:iso`) on `{var, const, ∧_Π, ∨_Π}`**:
`optimalValuations b Φ = satisfyingValuations Φ`. -/
theorem theorem_iso_of_pureProductPos {α : Type*} [DecidableEq α] (b : Bool)
    (Φ : Finset (FuzzyClause α)) (hΦ : ∀ c ∈ Φ, c.formula.IsPureProductPos) :
    optimalValuations b Φ = satisfyingValuations Φ := by
  have heq : optimalValuations b Φ = feasibleValuations b Φ := by
    ext v
    rw [mem_optimalValuations_iff, mem_feasibleValuations_iff]
    constructor
    · rintro ⟨f, hf, hv⟩
      exact ⟨f, (clauseSetMinlp b Φ).mem_feasible_of_mem_optimal hf, hv⟩
    · rintro ⟨f, hf, hv⟩
      have hopt : f ∈ (clauseSetMinlp b Φ).Optimal := by
        rw [optimal_eq_feasible_of_pureProductPos b Φ hΦ]
        exact hf
      exact ⟨f, hopt, hv⟩
  rw [heq]
  exact feasibleValuations_eq_satisfyingValuations_of_continuous b Φ
    (fun c hc ↦ (hΦ c hc).isContinuousFragment)

/-- **Literal Lemma 2 (`lemma:SAT-to-MINLP`) with uniqueness (`∃!`) on `{var, const, ∧_Π, ∨_Π}`**:
every valuation `v ∈ [0, 1]^{Var(φ)}` extends uniquely to an optimal assignment `f ∈ O(P_φ)`. -/
theorem lemma_sat_to_minlp_of_pureProductPos {α : Type*} [DecidableEq α] (b : Bool)
    {φ : FuzzyFormula α} (hφ : φ.IsPureProductPos) (v : Valuation φ.vars) :
    ∃! f : Assignment (formulaMinlp b φ),
      ∃ hf : f ∈ (formulaMinlp b φ).Optimal,
        restrictFormulaValuation b φ f
          ((formulaMinlp b φ).mem_feasible_of_mem_optimal hf) = v := by
  let f₀ : Assignment (formulaMinlp b φ) := fun u ↦ canonicalVal v.extendZero u.1
  have hΦ : ∀ c ∈ ({⟨0, φ, 1⟩} : Finset (FuzzyClause α)), c.formula.IsPureProductPos := by
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    exact hφ
  have hf₀_feas : f₀ ∈ (formulaMinlp b φ).Feasible := by
    rw [mem_formulaMinlp_feasible_iff]
    refine ⟨?_, ?_⟩
    · exact holds_extendZero_canonicalVal v.extendZero
        (by intro u hu; exact (mem_formulaMinlp_vars_iff b φ u).mpr hu)
    · intro z hz
      rw [formulaMinlp_intVars_eq, formulaIntVars_eq_of_continuous b hφ.isContinuousFragment] at hz
      exact canonicalVal_int_of_mem_formulaIntVars_false v.extendZero φ hz
  have hf₀_opt : f₀ ∈ (formulaMinlp b φ).Optimal := by
    rw [optimal_eq_feasible_of_pureProductPos b _ hΦ]
    exact hf₀_feas
  refine ⟨f₀, ⟨hf₀_opt, ?_⟩, ?_⟩
  · funext x
    ext
    simp [f₀, canonicalVal]
  · rintro g ⟨hg_opt, hg_res⟩
    have hg_feas : g ∈ (formulaMinlp b φ).Feasible :=
      (formulaMinlp b φ).mem_feasible_of_mem_optimal hg_opt
    funext u
    have hu : u.1 ∈ formulaVars φ := (mem_formulaMinlp_vars_iff b φ u.1).mp u.2
    obtain ⟨ψ, hψ, heq_u⟩ := exists_subformula_valVar_of_pureProductPos hφ hu
    have hval := lemma_minlp_to_sat_of_continuous b hφ.isContinuousFragment hψ g hg_feas
    have hsub_eq : u = ⟨valVar ψ, valVar_mem_formulaMinlp_vars b hψ⟩ := Subtype.ext heq_u.symm
    rw [hsub_eq, hval, hg_res, FuzzyFormula.evalOn_eq_eval_extendZero]
    exact (canonicalVal_valVar v.extendZero ψ).symm

end Papers.arxiv_2604_15992
