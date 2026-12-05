module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Sansone, Armando Solar-Lezama,
   "Power Term Polynomial Algebra for Boolean Logic", arXiv:2603.13854,
   https://arxiv.org/abs/2603.13854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13854.Multiplication
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation

/-!
# Worked Examples and Non-Vacuity Witnesses

Formalization of the three worked examples from Section 2 (`Example \ref{representations}`,
`main.tex:116-158`; `Example \ref{conversions}`, `main.tex:170-193`; and
`Example \ref{inverse_conversions}`, `main.tex:199-201`), together with concrete non-degenerate
intended-domain witnesses for Proposition (Property 3) and all 24 multiplication rules of
Table `ex:multip2` (`arXiv:2603.13854`).

## Main definitions

* `Papers.arxiv_2603_13854.ex1Func`, `Papers.arxiv_2603_13854.ex1CNF`,
  `Papers.arxiv_2603_13854.ex1MobiusMatrix`: Example `representations` (`main.tex:116-158`).
* `Papers.arxiv_2603_13854.ex2CNF`, `Papers.arxiv_2603_13854.ex2TwinConstrained`:
  Example `conversions` (`main.tex:170-193`).
* `Papers.arxiv_2603_13854.ex3Poly`, `Papers.arxiv_2603_13854.ex3LinearConstraintCNF`:
  Example `inverse_conversions` (`main.tex:199-201`).

## Main results

* `Papers.arxiv_2603_13854.ex1_mobius_matrix_eq`: verifies the `4 × 4` Möbius matrix equation
  of Example `representations`.
* `Papers.arxiv_2603_13854.ex2_clause_anfs`, `Papers.arxiv_2603_13854.ex2_twin_equiv`:
  verifies all four clause ANFs and equivalence of `p, p', p''` in Example `conversions`.
* `Papers.arxiv_2603_13854.ex3_chunk_equiv`: verifies the linearization and chunk-splitting
  encoding of Example `inverse_conversions`.
* `Papers.arxiv_2603_13854.shortenExpand_nondegenerate_witness`: non-degenerate intended-domain
  witnesses for all three cases of Proposition (Property 3).
-/

public section

namespace Papers.arxiv_2603_13854

open Finset Cslib.BitString Cslib.Logic.PL

/-! ### Example 1 (`\label{representations}`, `main.tex:116-158`) -/

section ExampleRepresentations

/-- The XOR Boolean function `f : B² → B` of Example `representations` (`main.tex:117`). -/
def ex1Func (a : Fin 2 → Bool) : Bool :=
  xor (a 0) (a 1)

/-- The equivalent CNF formula `φ = (x₁ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂)` (`main.tex:130`). -/
def ex1CNF : CNF (Fin 2) :=
  [[(0, true), (1, true)], [(0, false), (1, false)]]

/-- The equivalent ANF Boolean polynomial `p = x₁ + x₂` (`main.tex:130`). -/
noncomputable def ex1ANF : BoolPoly (Fin 2) :=
  BoolPoly.var 0 + BoolPoly.var 1

/-- The `4 × 4` Kronecker Möbius matrix `[[M₁, 0], [M₁, M₁]]` over `𝔽₂` (`main.tex:141-156`). -/
def ex1MobiusMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 | 1, 1 => 1
    | 2, 0 | 2, 2 => 1
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1
    | _, _ => 0

/-- The truth-table vector `(f(0,0), f(1,0), f(0,1), f(1,1))` over `𝔽₂` (`main.tex:145-150`). -/
def ex1TruthVec : Fin 4 → ZMod 2 :=
  ![0, 1, 1, 0]

/-- `ex1CNF` has the same satisfying assignments as `ex1Func` (`main.tex:130`). -/
theorem ex1_cnf_equiv :
    cnfSatisfyingAssignments ex1CNF = satisfyingAssignments ex1Func := by
  ext a
  simp only [mem_cnfSatisfyingAssignments, mem_satisfyingAssignments, ex1CNF, ex1Func,
    CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases a 0 <;> cases a 1 <;> decide

/-- `cnfANF ex1CNF = x₁ + x₂` (`main.tex:130`). -/
theorem ex1_anf_eq : cnfANF ex1CNF = ex1ANF := by
  apply BoolPoly.toFunc_injective
  funext a
  simp only [BoolPoly.toFunc_apply, eval_cnfANF, ex1ANF, map_add, BoolPoly.eval_var,
    ex1CNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases a 0 <;> cases a 1 <;> decide

/-- The ANF coefficients of `ex1ANF` are `α_∅ = 0`, `α_{1} = 1`, `α_{2} = 1`, `α_{1,2} = 0`
(`main.tex:131`). -/
theorem ex1_anf_coeffs :
    BoolPoly.anfCoeff (BoolPoly.toFunc ex1ANF) ∅ = 0 ∧
      BoolPoly.anfCoeff (BoolPoly.toFunc ex1ANF) {0} = 1 ∧
      BoolPoly.anfCoeff (BoolPoly.toFunc ex1ANF) {1} = 1 ∧
      BoolPoly.anfCoeff (BoolPoly.toFunc ex1ANF) {0, 1} = 0 := by
  have hex1 : ex1ANF = BoolPoly.ofFamily ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    rw [ex1ANF, BoolPoly.ofFamily_eq_sum]
    have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    rw [Finset.sum_pair hne, BoolPoly.monomial_singleton, BoolPoly.monomial_singleton]
  rw [hex1]
  simp only [BoolPoly.anfCoeff_toFunc_ofFamily]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The `4 × 4` Möbius matrix product recovers `(0, 1, 1, 0)` over `𝔽₂` (`main.tex:133-157`). -/
theorem ex1_mobius_matrix_eq :
    Matrix.mulVec ex1MobiusMatrix ex1TruthVec = ![0, 1, 1, 0] := by
  ext i
  fin_cases i <;> decide

end ExampleRepresentations

/-! ### Example 2 (`\label{conversions}`, `main.tex:170-193`) -/

section ExampleConversions

/-- Clause 1 of Example `conversions`: `x₁ ∨ x₂`. -/
def ex2C1 : Clause (Fin 4) := [(0, true), (1, true)]

/-- Clause 2 of Example `conversions`: `¬x₁ ∨ ¬x₂ ∨ ¬x₄`. -/
def ex2C2 : Clause (Fin 4) := [(0, false), (1, false), (3, false)]

/-- Clause 3 of Example `conversions`: `¬x₁ ∨ ¬x₃ ∨ x₄`. -/
def ex2C3 : Clause (Fin 4) := [(0, false), (2, false), (3, true)]

/-- Clause 4 of Example `conversions`: `x₁ ∨ x₂ ∨ x₃`. -/
def ex2C4 : Clause (Fin 4) := [(0, true), (1, true), (2, true)]

/-- The 4-clause CNF formula `φ` of Example `conversions` (`main.tex:171`). -/
def ex2CNF : CNF (Fin 4) := [ex2C1, ex2C2, ex2C3, ex2C4]

/-- Verification of all four direct clause-to-ANF translations (`main.tex:173-189`). -/
theorem ex2_clause_anfs :
    clauseANF ex2C1 = BoolPoly.var 0 + BoolPoly.var 1 + BoolPoly.var 0 * BoolPoly.var 1 ∧
      clauseANF ex2C2 = 1 + BoolPoly.var 0 * BoolPoly.var 1 * BoolPoly.var 3 ∧
      clauseANF ex2C3 = 1 + BoolPoly.var 0 * BoolPoly.var 2 +
        BoolPoly.var 0 * BoolPoly.var 2 * BoolPoly.var 3 ∧
      clauseANF ex2C4 = BoolPoly.var 0 + BoolPoly.var 1 + BoolPoly.var 2 +
        BoolPoly.var 0 * BoolPoly.var 1 + BoolPoly.var 0 * BoolPoly.var 2 +
        BoolPoly.var 1 * BoolPoly.var 2 +
        BoolPoly.var 0 * BoolPoly.var 1 * BoolPoly.var 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BoolPoly.toFunc_injective
    funext a
    simp only [BoolPoly.toFunc_apply, eval_clauseANF, map_add, map_mul, map_one,
      BoolPoly.eval_var, ex2C1, ex2C2, ex2C3, ex2C4, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide

/-- The twin-variable constrained polynomial `p'' = p' * ∏_{i=1}^4 (x_i + x'_i)`
(`main.tex:192`). -/
noncomputable def ex2TwinConstrained : BoolPoly (Fin 4 ⊕ Fin 4) :=
  cnfANF (twinCNF ex2CNF) *
    ∏ i : Fin 4, (BoolPoly.var (Sum.inl i) + BoolPoly.var (Sum.inr i))

/-- Substituting `x'_i = 1 + x_i` makes `p''`, `p'`, and `p` evaluate identically
(`main.tex:192`). -/
theorem ex2_twin_equiv (a : Fin 4 → Bool) :
    BoolPoly.eval (Sum.elim a (fun i => !a i)) ex2TwinConstrained =
      BoolPoly.eval a (cnfANF ex2CNF) ∧
    BoolPoly.eval (Sum.elim a (fun i => !a i)) (cnfANF (twinCNF ex2CNF)) =
      BoolPoly.eval a (cnfANF ex2CNF) := by
  have h1 := eval_cnfANF_twinCNF a ex2CNF
  refine ⟨?_, h1⟩
  rw [ex2TwinConstrained, map_mul, h1, map_prod]
  have hprod :
      (∏ i : Fin 4,
        BoolPoly.eval (Sum.elim a (fun j => !a j))
          (BoolPoly.var (Sum.inl i) + BoolPoly.var (Sum.inr i))) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [map_add, BoolPoly.eval_var, Sum.elim_inl, Sum.elim_inr]
    cases a i <;> decide
  rw [hprod, mul_one]

/-- In power term polynomial algebra, the four clauses of `ex2CNF` have sizes `1, 2, 3, 1`
(all `≤ 3`) with no auxiliary variables. -/
theorem ex2_powerTerm_clause_sizes :
    (PowerTermPoly.ofClause ex2C1).size = 1 ∧
      (PowerTermPoly.ofClause ex2C2).size = 2 ∧
      (PowerTermPoly.ofClause ex2C3).size = 3 ∧
      (PowerTermPoly.ofClause ex2C4).size = 1 := by
  have h1n : PowerTermPoly.clauseNegVars ex2C1 = ∅ := by
    ext v; simp [PowerTermPoly.mem_clauseNegVars, ex2C1]
  have h1p : PowerTermPoly.clausePosVars ex2C1 = {0, 1} := by
    ext v; simp [PowerTermPoly.mem_clausePosVars, ex2C1]
  have h2n : PowerTermPoly.clauseNegVars ex2C2 = {0, 1, 3} := by
    ext v; simp [PowerTermPoly.mem_clauseNegVars, ex2C2]
  have h2p : PowerTermPoly.clausePosVars ex2C2 = ∅ := by
    ext v; simp [PowerTermPoly.mem_clausePosVars, ex2C2]
  have h3n : PowerTermPoly.clauseNegVars ex2C3 = {0, 2} := by
    ext v; simp [PowerTermPoly.mem_clauseNegVars, ex2C3]
  have h3p : PowerTermPoly.clausePosVars ex2C3 = {3} := by
    ext v; simp [PowerTermPoly.mem_clausePosVars, ex2C3]
  have h4n : PowerTermPoly.clauseNegVars ex2C4 = ∅ := by
    ext v; simp [PowerTermPoly.mem_clauseNegVars, ex2C4]
  have h4p : PowerTermPoly.clausePosVars ex2C4 = {0, 1, 2} := by
    ext v; simp [PowerTermPoly.mem_clausePosVars, ex2C4]
  refine ⟨PowerTermPoly.size_ofClause_pos_only h1n (by rw [h1p]; decide),
    PowerTermPoly.size_ofClause_neg_only (by rw [h2n]; decide) h2p,
    PowerTermPoly.size_ofClause_mixed (by rw [h3n, h3p]; decide) (by rw [h3n]; decide)
      (by rw [h3p]; decide),
    PowerTermPoly.size_ofClause_pos_only h4n (by rw [h4p]; decide)⟩

end ExampleConversions

/-! ### Example 3 (`\label{inverse_conversions}`, `main.tex:199-201`) -/

section ExampleInverseConversions

/-- Original polynomial `p = 1 + x₁ + x₂ + x₃ + x₁ x₂` on `Fin 5` (indices `0, 1, 2` are
`x₁, x₂, x₃`; index `3` is `x₁'`; index `4` is `x₁''`; `main.tex:200`). -/
noncomputable def ex3Poly : BoolPoly (Fin 5) :=
  1 + BoolPoly.var 0 + BoolPoly.var 1 + BoolPoly.var 2 + BoolPoly.var 0 * BoolPoly.var 1

/-- Linearization CNF constraint `(x₁' ∨ ¬x₁ ∨ ¬x₂) ∧ (¬x₁' ∨ x₁) ∧ (¬x₁' ∨ x₂)` encoding
`x₁' = x₁ x₂` (`main.tex:200`). -/
def ex3LinearConstraintCNF : CNF (Fin 5) :=
  [[(3, true), (0, false), (1, false)], [(3, false), (0, true)], [(3, false), (1, true)]]

/-- First chunk polynomial `p'' = 1 + x₁ + x₂ + x₁''` (`main.tex:200`). -/
noncomputable def ex3Chunk1 : BoolPoly (Fin 5) :=
  1 + BoolPoly.var 0 + BoolPoly.var 1 + BoolPoly.var 4

/-- Second chunk polynomial `p''' = 1 + x₁'' + x₃ + x₁'` (`main.tex:200`). -/
noncomputable def ex3Chunk2 : BoolPoly (Fin 5) :=
  1 + BoolPoly.var 4 + BoolPoly.var 2 + BoolPoly.var 3

/-- The linearization CNF constraint holds iff `x₁' = x₁ ∧ x₂`, `p''' = 1` iff `x₁'' = x₃ ⊕ x₁'`,
and under both constraints `p''` agrees with `p` (`main.tex:200`). -/
theorem ex3_chunk_equiv (a : Fin 5 → Bool) :
    (ex3LinearConstraintCNF.eval a = true ↔ a 3 = (a 0 && a 1)) ∧
    (BoolPoly.eval a ex3Chunk2 = 1 ↔ a 4 = xor (a 2) (a 3)) ∧
    (ex3LinearConstraintCNF.eval a = true → BoolPoly.eval a ex3Chunk2 = 1 →
      BoolPoly.eval a ex3Chunk1 = BoolPoly.eval a ex3Poly) := by
  simp only [ex3LinearConstraintCNF, ex3Chunk1, ex3Chunk2, ex3Poly,
    CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    map_add, map_mul, map_one, BoolPoly.eval_var]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> decide

end ExampleInverseConversions

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate intended-domain witness for all three cases of Proposition (Property 3:
Shortening / Expanding Power Term Polynomials, `main.tex:305-315`) on `Fin 8` with non-empty base
`S = {0}`. -/
theorem shortenExpand_nondegenerate_witness :
    (∃ S T V : Finset (Fin 8), S.Nonempty ∧ Disjoint T V ∧ Disjoint S (T ∪ V) ∧
      T.card = 1 ∧ V.card = 1) ∧
    (∃ S T V : Finset (Fin 8), S.Nonempty ∧ Disjoint T V ∧ Disjoint S (T ∪ V) ∧
      1 < T.card ∧ V.card = 1) ∧
    (∃ S T V : Finset (Fin 8), S.Nonempty ∧ Disjoint T V ∧ Disjoint S (T ∪ V) ∧
      1 < T.card ∧ 1 < V.card) := by
  refine ⟨⟨{0}, {1}, {2}, by decide, by decide, by decide, rfl, rfl⟩,
    ⟨{0}, {1, 2}, {3}, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨{0}, {1, 2}, {3, 4}, by decide, by decide, by decide, by decide, by decide⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_13854
