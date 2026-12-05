module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Hen, "Planted-solution SAT and Ising
   benchmarks from integer factorization", arXiv:2604.09837, https://arxiv.org/abs/2604.09837.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2604_09837.Circuit

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# DIMACS CNF Conversion, Boolean Preprocessing Soundness, and Exact Model Counting

This module formalizes Sections 2.2 (`subsec:preprocessing`), 2.3 (`subsec:cnf_conversion`), and
the CNF solution-counting results of Section 5.2 (`subsec:assembly`) of Itay Hen,
*"Planted-solution SAT and Ising benchmarks from integer factorization"* (`arXiv:2604.09837`),
reusing the canonical `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.CNF.modelCount` carriers from
`CslibFrontier`.

## Main definitions

- `Papers.arxiv_2604_09837.andClauseToCNF`, `Papers.arxiv_2604_09837.xorClauseToCNF`,
  `Papers.arxiv_2604_09837.pinToCNF`: exact 3-clause AND encoding (Eq. (5), `eq:and_cnf`),
  4-clause XOR encoding (Eq. (6), `eq:xor_cnf`), and pinning unit clauses in `Cslib.Logic.PL.CNF`.
- `Papers.arxiv_2604_09837.ConstraintSystem.toRawCNF` and
  `Papers.arxiv_2604_09837.ConstraintSystem.toCNF`: pre-reduction raw CNF (Eq. (15)) and full
  pinned CNF formula.
- `Papers.arxiv_2604_09837.simplifyClauseWithPins`,
  `Papers.arxiv_2604_09837.simplifyCNFWithPins`: constant-pin clause cleanup (Sec. 2.3).
- `Papers.arxiv_2604_09837.SignedRep`: signed union-find equivalence-class representative
  encoding `v = rep` or `v = ¬rep` (Sec. 2.2).

## Main results

- `eval_andClauseToCNF_eq_true_iff`, `eval_xorClauseToCNF_eq_true_iff`,
  `eval_toCNF_eq_true_iff`: exact logical equivalence between `ConstraintSystem.Satisfies` and
  `Cslib.Logic.PL.CNF.eval`.
- `length_toRawCNF_mulSystem_symm`: exact raw CNF clause count `3(d^2 + C(d)) + 4 C(d)` (Eq. (15)).
- `eval_simplifyCNFWithPins`, `modelCount_relabel`: soundness of pin substitution and contiguous
  variable reindexing (Sec. 2.3).
- Preprocessing soundness lemmas covering all four reduction rules of Sec. 2.2 (pin propagation,
  AND simplification, XOR simplification, cross-clause inference, and signed equivalence merging).
- `mulCNF_modelCount_symm_primes`, `mulCNF_modelCount_asymm_primes`, `mulCNF_modelCount_sq_prime`:
  exact `CNF.modelCount = 2` for symmetric distinct primes `p ≠ q` and `CNF.modelCount = 1` for
  asymmetric primes `n_p ≠ n_q` or prime squares `p = q` (Sec. 5.2).
-/

public section

namespace Papers.arxiv_2604_09837

open Cslib.Logic.PL

/-! ### CNF encodings of AND, XOR, and pinning constraints (`eq:and_cnf`, `eq:xor_cnf`) -/

/-- Exact 3-clause CNF encoding of an AND constraint `c = a ∧ b` (Eq. (5), `eq:and_cnf`):
`(¬a ∨ ¬b ∨ c) ∧ (a ∨ ¬c) ∧ (b ∨ ¬c)`. -/
def andClauseToCNF {V : Type*} (cl : AndClause V) : CNF V :=
  [[(cl.a, false), (cl.b, false), (cl.c, true)],
   [(cl.a, true), (cl.c, false)],
   [(cl.b, true), (cl.c, false)]]

/-- Exact 4-clause CNF encoding of an XOR constraint `c = a ⊕ b` (Eq. (6), `eq:xor_cnf`):
`(¬c ∨ ¬a ∨ ¬b) ∧ (¬c ∨ a ∨ b) ∧ (c ∨ ¬a ∨ b) ∧ (c ∨ a ∨ ¬b)`. -/
def xorClauseToCNF {V : Type*} (cl : XorClause V) : CNF V :=
  [[(cl.c, false), (cl.a, false), (cl.b, false)],
   [(cl.c, false), (cl.a, true), (cl.b, true)],
   [(cl.c, true), (cl.a, false), (cl.b, true)],
   [(cl.c, true), (cl.a, true), (cl.b, false)]]

/-- Unit CNF clause encoding a pinning constraint `v = val`. -/
def pinToCNF {V : Type*} (pin : PinConstraint V) : CNF V :=
  [[(pin.v, pin.val)]]

/-- Raw CNF encoding of all AND and XOR clauses of a constraint system (excluding pinning unit
clauses, matching Eq. (15) `eq:cnf_total`). -/
def ConstraintSystem.toRawCNF {V : Type*} (sys : ConstraintSystem V) : CNF V :=
  sys.andClauses.flatMap andClauseToCNF ++ sys.xorClauses.flatMap xorClauseToCNF

/-- Full CNF encoding of a constraint system (AND clauses, XOR clauses, and pinning unit
clauses). -/
def ConstraintSystem.toCNF {V : Type*} (sys : ConstraintSystem V) : CNF V :=
  sys.toRawCNF ++ sys.pins.flatMap pinToCNF

/-- Each AND clause expands to exactly 3 CNF clauses. -/
@[simp] theorem length_andClauseToCNF {V : Type*} (cl : AndClause V) :
    (andClauseToCNF cl).length = 3 := by
  unfold andClauseToCNF; rfl

/-- Each XOR clause expands to exactly 4 CNF clauses. -/
@[simp] theorem length_xorClauseToCNF {V : Type*} (cl : XorClause V) :
    (xorClauseToCNF cl).length = 4 := by
  unfold xorClauseToCNF; rfl

/-- Each pinning constraint expands to 1 unit CNF clause. -/
@[simp] theorem length_pinToCNF {V : Type*} (pin : PinConstraint V) :
    (pinToCNF pin).length = 1 := by
  unfold pinToCNF; rfl

/-- Exact raw CNF clause count for any constraint system:
`3 * |andClauses| + 4 * |xorClauses|`. -/
theorem length_toRawCNF {V : Type*} (sys : ConstraintSystem V) :
    sys.toRawCNF.length = 3 * sys.andClauses.length + 4 * sys.xorClauses.length := by
  unfold ConstraintSystem.toRawCNF
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  simp only [length_andClauseToCNF, length_xorClauseToCNF, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- Exact Eq. (15) (`eq:cnf_total`) clause count on the actual constructed multiplication circuit:
`(mulSystem d d N).toRawCNF.length = preRedRawCnfClauses d`. -/
theorem length_toRawCNF_mulSystem_symm (d N : ℕ) :
    (mulSystem d d N).toRawCNF.length = preRedRawCnfClauses d := by
  rw [length_toRawCNF, (mulSystem_symm_counts d N).1, (mulSystem_symm_counts d N).2.1,
    preRedRawCnfClauses_eq_sum]

/-- Exact semantics of `andClauseToCNF`: all 3 clauses hold iff `σ c = (σ a && σ b)`
(Eq. (5), `eq:and_cnf`). -/
theorem eval_andClauseToCNF_eq_true_iff {V : Type*} (cl : AndClause V) (σ : V → Bool) :
    (andClauseToCNF cl).eval σ = true ↔ cl.Satisfies σ := by
  unfold andClauseToCNF
  rw [AndClause.satisfies_iff]
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ cl.a <;> cases σ cl.b <;> cases σ cl.c <;> decide

/-- Exact semantics of `xorClauseToCNF`: all 4 clauses hold iff `σ c = xor (σ a) (σ b)`
(Eq. (6), `eq:xor_cnf`). -/
theorem eval_xorClauseToCNF_eq_true_iff {V : Type*} (cl : XorClause V) (σ : V → Bool) :
    (xorClauseToCNF cl).eval σ = true ↔ cl.Satisfies σ := by
  unfold xorClauseToCNF
  rw [XorClause.satisfies_iff]
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ cl.a <;> cases σ cl.b <;> cases σ cl.c <;> decide

/-- Exact semantics of `pinToCNF`: the unit clause holds iff `σ v = val`. -/
theorem eval_pinToCNF_eq_true_iff {V : Type*} (pin : PinConstraint V) (σ : V → Bool) :
    (pinToCNF pin).eval σ = true ↔ pin.Satisfies σ := by
  unfold pinToCNF
  rw [PinConstraint.satisfies_iff]
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ pin.v <;> cases pin.val <;> decide

/-- Exact semantics of `ConstraintSystem.toRawCNF`: holds iff all AND and XOR clauses hold. -/
theorem eval_toRawCNF_eq_true_iff {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) :
    sys.toRawCNF.eval σ = true ↔ sys.SatisfiesClauses σ := by
  unfold ConstraintSystem.toRawCNF
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_flatMap_eq_true_iff, ConstraintSystem.satisfiesClauses_iff]
  simp only [eval_andClauseToCNF_eq_true_iff, eval_xorClauseToCNF_eq_true_iff]

/-- Exact semantics of `ConstraintSystem.toCNF`: holds iff `sys.Satisfies σ`. -/
theorem eval_toCNF_eq_true_iff {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) :
    sys.toCNF.eval σ = true ↔ sys.Satisfies σ := by
  unfold ConstraintSystem.toCNF
  rw [ConstraintSystem.satisfies_iff_clauses_and_pins, ConstraintSystem.satisfiesPins_iff,
    CNF.eval_append, Bool.and_eq_true, eval_toRawCNF_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
  simp only [eval_pinToCNF_eq_true_iff]

/-! ### Constant-pin CNF simplification and contiguous reindexing (Sec. 2.3) -/

/-- Simplify a CNF clause under partial constant assignment `pinVal`: omit the clause (`none`) if
any literal is pinned true, otherwise drop all literals pinned false (Sec. 2.3). -/
def simplifyClauseWithPins {V : Type*} (pinVal : V → Option Bool) (c : Clause V) :
    Option (Clause V) :=
  if c.any fun l ↦ pinVal l.1 == some l.2 then
    none
  else
    some (c.filter fun l ↦ pinVal l.1 != some (!l.2))

/-- Simplify a CNF formula under partial constant assignment `pinVal` (Sec. 2.3). -/
def simplifyCNFWithPins {V : Type*} (pinVal : V → Option Bool) (φ : CNF V) : CNF V :=
  φ.filterMap (simplifyClauseWithPins pinVal)

/-- Soundness of constant-pin CNF cleanup: on any assignment agreeing with `pinVal`,
`simplifyCNFWithPins pinVal φ` has the exact same truth value as `φ`. -/
theorem eval_simplifyCNFWithPins {V : Type*} (pinVal : V → Option Bool) (φ : CNF V)
    {σ : V → Bool} (hpin : ∀ v b, pinVal v = some b → σ v = b) :
    (simplifyCNFWithPins pinVal φ).eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  unfold simplifyCNFWithPins
  have hcl : ∀ c : Clause V,
      (∀ c', simplifyClauseWithPins pinVal c = some c' → c'.eval σ = true) ↔ c.eval σ = true := by
    intro c
    unfold simplifyClauseWithPins
    by_cases hsat : (c.any fun l ↦ pinVal l.1 == some l.2) = true
    · simp only [hsat, ↓reduceIte]
      constructor
      · intro _
        rw [List.any_eq_true] at hsat
        rcases hsat with ⟨l, hl, hEq⟩
        rw [Clause.eval_eq_true_iff]
        exact ⟨l, hl, hpin l.1 l.2 (by simpa using hEq)⟩
      · intro _ c' hc'
        cases hc'
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, forall_eq',
        Clause.eval_eq_true_iff, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨l, ⟨hl, _⟩, hσ⟩
        exact ⟨l, hl, hσ⟩
      · rintro ⟨l, hl, hσ⟩
        refine ⟨l, ⟨hl, ?_⟩, hσ⟩
        intro hbad
        have hEq := hpin l.1 (!l.2) hbad
        rw [hEq] at hσ
        cases l.2 <;> simp at hσ
  constructor
  · intro h c hc
    rw [← hcl c]
    intro c' hc'
    exact h c' (List.mem_filterMap.mpr ⟨c, hc, hc'⟩)
  · intro h c' hc'
    rcases List.mem_filterMap.mp hc' with ⟨c, hc, hEq⟩
    exact (hcl c).mpr (h c hc) c' hEq

/-- Injective variable relabeling (including contiguous DIMACS reindexing into `ℕ`) preserves
`CNF.modelCount`. -/
theorem modelCount_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (φ : CNF V) :
    (φ.relabel f).modelCount = φ.modelCount := by
  classical
  have hcard := CNF.modelCount_eq_card_filter
    (φ := φ.relabel f)
    (ι := φ.vars.toFinset → Bool)
    (f := fun (σ : W → Bool) (v : φ.vars.toFinset) ↦ σ (f v.1))
    (P := fun τ ↦ φ.eval (φ.extendAssignment τ) = true)
    (hf := by
      intro σ τ _ _
      constructor
      · intro heq w hw
        rw [CNF.vars_relabel, List.mem_map] at hw
        rcases hw with ⟨v, hv, rfl⟩
        exact congrFun heq ⟨v, List.mem_toFinset.mpr hv⟩
      · intro hall
        funext ⟨v, hv⟩
        refine hall (f v) ?_
        rw [CNF.vars_relabel]
        exact List.mem_map.mpr ⟨v, List.mem_toFinset.mp hv, rfl⟩)
    (hP := by
      intro τ
      constructor
      · intro hτ
        refine ⟨Function.extend f (φ.extendAssignment τ) (fun _ ↦ false), ?_, ?_⟩
        · rw [CNF.eval_relabel, Function.extend_comp hf]
          exact hτ
        · funext ⟨v, hv⟩
          rw [hf.extend_apply, CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)]
      · rintro ⟨σ, hσ, rfl⟩
        rw [CNF.eval_relabel] at hσ
        simpa [Function.comp_def] using
          (CNF.eval_extendAssignment_restrict φ (σ ∘ f)).trans hσ)
  rw [hcard, CNF.modelCount]

/-! ### Boolean preprocessing rules and signed union-find soundness (Sec. 2.2) -/

/-- A signed equivalence-class representative `(rep, flip)` encoding `v = rep` (`flip = false`)
or `v = ¬rep` (`flip = true`), as maintained by the union-find structure of Section 2.2. -/
@[ext] structure SignedRep (V : Type*) where
  /-- Canonical representative variable of the equivalence class. -/
  rep : V
  /-- Sign bit: `false` for equality, `true` for negation. -/
  flip : Bool
deriving DecidableEq, Repr

/-- Boolean evaluation of a signed representative under assignment `σ`. -/
def SignedRep.eval {V : Type*} (σ : V → Bool) (r : SignedRep V) : Bool :=
  xor (σ r.rep) r.flip

/-- Evaluation equation for `SignedRep.eval`. -/
@[simp] theorem SignedRep.eval_mk {V : Type*} (σ : V → Bool) (rep : V) (flip : Bool) :
    SignedRep.eval σ ⟨rep, flip⟩ = xor (σ rep) flip := by
  unfold SignedRep.eval; rfl

/-- Preprocessing rule (ii): AND simplification identities — constant folding (`0 ∧ x = 0`,
`1 ∧ x = x`), idempotence (`x ∧ x = x`), complementary-pair detection (`x ∧ ¬x = 0`), and
output-1 forcing (`a ∧ b = 1 ↔ a = 1 ∧ b = 1`). -/
theorem preprocessing_and_rules (a b c : Bool) :
    ((false && b) = false) ∧
    ((true && b) = b) ∧
    ((a && a) = a) ∧
    ((a && !a) = false) ∧
    (((a && b) = true) ↔ (a = true ∧ b = true)) ∧
    ((c = (a && b) ∧ c = true) → (a = true ∧ b = true)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Preprocessing rule (iii): XOR simplification identities — constant folding (`0 ⊕ x = x`,
`1 ⊕ x = ¬x`), equal-variable detection (`x ⊕ x = 0`), anti-equal detection (`x ⊕ ¬x = 1`), and
output-pin equivalence/complement extraction (`a ⊕ b = 0 ↔ a = b`, `a ⊕ b = 1 ↔ a = ¬b`). -/
theorem preprocessing_xor_rules (a b c : Bool) :
    (xor false b = b) ∧
    (xor true b = !b) ∧
    (xor a a = false) ∧
    (xor a (!a) = true) ∧
    (xor a b = false ↔ a = b) ∧
    (xor a b = true ↔ a = !b) ∧
    ((c = xor a b ∧ c = false) → a = b) ∧
    ((c = xor a b ∧ c = true) → a = !b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Preprocessing rule (iv): cross-clause inference between shared AND and XOR constraints —
(1) a half-adder with sum pinned to `1` forces its carry to `0` and its inputs to be complements;
(2) an AND output feeding a pinned XOR clause forces both AND inputs to `1`. -/
theorem preprocessing_cross_clause_rules (a b s carry y z : Bool) :
    ((s = xor a b ∧ carry = (a && b) ∧ s = true) → (a = !b ∧ carry = false)) ∧
    ((carry = (a && b) ∧ z = xor carry y ∧ z = !y) → (a = true ∧ b = true)) := by
  cases a <;> cases b <;> cases s <;> cases carry <;> cases y <;> cases z <;> decide

/-- Signed union-find substitution soundness (Sec. 2.2): if an assignment `σ` satisfies a
constraint system `sys` and respects signed equivalence map `uf` (`∀ v, σ v = (uf v).eval σ`),
then every clause holds under the substituted representative assignment `fun v ↦ (uf v).eval σ`.
Conversely, any assignment `τ` on canonical representatives lifts via `fun v ↦ (uf v).eval τ` to
an assignment respecting `uf` whenever `uf` is idempotent on representatives. -/
theorem signed_union_find_sound {V : Type*} (sys : ConstraintSystem V) (uf : V → SignedRep V)
    (hidem : ∀ v, uf (uf v).rep = ⟨(uf v).rep, false⟩) :
    (∃ σ : V → Bool, sys.Satisfies σ ∧ ∀ v, σ v = (uf v).eval σ) ↔
    (∃ τ : V → Bool, sys.Satisfies (fun v ↦ (uf v).eval τ)) := by
  constructor
  · rintro ⟨σ, hsat, huf⟩
    refine ⟨σ, ?_⟩
    have heq : (fun v ↦ (uf v).eval σ) = σ := funext fun v ↦ (huf v).symm
    rwa [heq]
  · rintro ⟨τ, hsat⟩
    refine ⟨fun v ↦ (uf v).eval τ, hsat, ?_⟩
    intro v
    simp only [SignedRep.eval, hidem v, Bool.xor_false]

/-! ### Planted-solution CNF satisfiability and exact `modelCount` (Sec. 5.2) -/

/-- Every variable `v : MulVar n_p n_q` appears in `(mulSystem n_p n_q N).toCNF.vars` whenever
`1 ≤ n_p` and `1 ≤ n_q`. -/
theorem mem_vars_toCNF_mulSystem {n_p n_q N : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q)
    (v : MulVar n_p n_q) :
    v ∈ (mulSystem n_p n_q N).toCNF.vars := by
  rw [CNF.mem_vars]
  cases v with
  | pBit i =>
    let j0 : Fin n_q := ⟨0, hq⟩
    let cl : AndClause (MulVar n_p n_q) := ⟨.pBit i, .qBit j0, .pp i j0⟩
    have hcl : cl ∈ (mulSystem n_p n_q N).andClauses := mem_andClauses_pp n_p n_q N i j0
    refine ⟨[(cl.a, false), (cl.b, false), (cl.c, true)], ?_, false, List.mem_cons_self⟩
    unfold ConstraintSystem.toCNF ConstraintSystem.toRawCNF
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨cl, hcl, by unfold andClauseToCNF; exact List.mem_cons_self⟩))
  | qBit j =>
    let i0 : Fin n_p := ⟨0, hp⟩
    let cl : AndClause (MulVar n_p n_q) := ⟨.pBit i0, .qBit j, .pp i0 j⟩
    have hcl : cl ∈ (mulSystem n_p n_q N).andClauses := mem_andClauses_pp n_p n_q N i0 j
    refine ⟨[(cl.a, false), (cl.b, false), (cl.c, true)], ?_, false,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
    unfold ConstraintSystem.toCNF ConstraintSystem.toRawCNF
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨cl, hcl, by unfold andClauseToCNF; exact List.mem_cons_self⟩))
  | pp i j =>
    let cl : AndClause (MulVar n_p n_q) := ⟨.pBit i, .qBit j, .pp i j⟩
    have hcl : cl ∈ (mulSystem n_p n_q N).andClauses := mem_andClauses_pp n_p n_q N i j
    refine ⟨[(cl.a, false), (cl.b, false), (cl.c, true)], ?_, true,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    unfold ConstraintSystem.toCNF ConstraintSystem.toRawCNF
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨cl, hcl, by unfold andClauseToCNF; exact List.mem_cons_self⟩))
  | sumVar k t =>
    let cl : XorClause (MulVar n_p n_q) :=
      ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t, .sumVar k t⟩
    have hcl : cl ∈ (mulSystem n_p n_q N).xorClauses := mem_xorClauses_sum n_p n_q N k t
    refine ⟨[(cl.c, false), (cl.a, false), (cl.b, false)], ?_, false, List.mem_cons_self⟩
    unfold ConstraintSystem.toCNF ConstraintSystem.toRawCNF
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨cl, hcl, by unfold xorClauseToCNF; exact List.mem_cons_self⟩))
  | carryVar k t =>
    let cl : AndClause (MulVar n_p n_q) :=
      ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t, .carryVar k t⟩
    have hcl : cl ∈ (mulSystem n_p n_q N).andClauses := mem_andClauses_carry n_p n_q N k t
    refine ⟨[(cl.a, false), (cl.b, false), (cl.c, true)], ?_, true,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    unfold ConstraintSystem.toCNF ConstraintSystem.toRawCNF
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨cl, hcl, by unfold andClauseToCNF; exact List.mem_cons_self⟩))

/-- Planted satisfiability of the factorization CNF formula: for any `a < 2 ^ n_p` and
`b < 2 ^ n_q`, `(mulSystem n_p n_q (a * b)).toCNF` is satisfiable. -/
theorem mulCNF_satisfiable {n_p n_q a b : ℕ} (ha : a < 2 ^ n_p) (hb : b < 2 ^ n_q) :
    ((mulSystem n_p n_q (a * b)).toCNF).Satisfiable :=
  ⟨plantedAssignment (natToBits n_p a) (natToBits n_q b),
    (eval_toCNF_eq_true_iff _ _).mpr (plantedAssignment_satisfies_mulSystem ha hb)⟩

/-- Exact `CNF.modelCount` equals the number of ordered `(n_p, n_q)`-bit factorizations of `N`
whenever `1 ≤ n_p`, `1 ≤ n_q`, and `N < 2 ^ (n_p * n_q)`. -/
theorem mulCNF_modelCount_eq_factorizations {n_p n_q N : ℕ}
    (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) (hN : N < 2 ^ (n_p * n_q)) :
    ((mulSystem n_p n_q N).toCNF).modelCount =
      ((Finset.univ : Finset (Fin (2 ^ n_p) × Fin (2 ^ n_q))).filter
        (fun ab ↦ ab.1.val * ab.2.val = N)).card := by
  refine CNF.modelCount_eq_card_filter
    (f := fun σ ↦ (⟨bitsToNat (fun i ↦ σ (.pBit i)), bitsToNat_lt _⟩,
                   ⟨bitsToNat (fun j ↦ σ (.qBit j)), bitsToNat_lt _⟩))
    (P := fun ab : Fin (2 ^ n_p) × Fin (2 ^ n_q) ↦ ab.1.val * ab.2.val = N) ?_ ?_
  · intro σ τ hσ hτ
    rw [eval_toCNF_eq_true_iff, satisfies_mulSystem_iff hN] at hσ hτ
    constructor
    · intro hpair v _
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hpair
      have hp_eq : (fun i ↦ σ (.pBit i)) = (fun i ↦ τ (.pBit i)) := bitsToNat_injective hpair.1
      have hq_eq : (fun j ↦ σ (.qBit j)) = (fun j ↦ τ (.qBit j)) := bitsToNat_injective hpair.2
      rw [hσ.2, hτ.2, hp_eq, hq_eq]
    · intro hall
      have hp_eq : (fun i ↦ σ (.pBit i)) = (fun i ↦ τ (.pBit i)) :=
        funext fun i ↦ hall (.pBit i) (mem_vars_toCNF_mulSystem hp hq _)
      have hq_eq : (fun j ↦ σ (.qBit j)) = (fun j ↦ τ (.qBit j)) :=
        funext fun j ↦ hall (.qBit j) (mem_vars_toCNF_mulSystem hp hq _)
      simp [hp_eq, hq_eq]
  · intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    constructor
    · intro hab
      refine ⟨plantedAssignment (natToBits n_p a) (natToBits n_q b), ?_, ?_⟩
      · rw [eval_toCNF_eq_true_iff, ← hab]
        exact plantedAssignment_satisfies_mulSystem ha hb
      · simp only [plantedAssignment_pBit, plantedAssignment_qBit, bitsToNat_natToBits ha,
          bitsToNat_natToBits hb]
    · rintro ⟨σ, hσ, hpair⟩
      rw [eval_toCNF_eq_true_iff, satisfies_mulSystem_iff hN] at hσ
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hpair
      dsimp only
      rw [← hpair.1, ← hpair.2]
      exact hσ.1

/-- **Twofold Satisfying-Assignment Degeneracy for Symmetric Distinct Primes** (Sec. 5.2,
lines 727–731): for distinct `d`-bit primes `p ≠ q`, the factorization CNF formula has exact
`CNF.modelCount = 2`, corresponding to `(p, q)` and `(q, p)`. -/
theorem mulCNF_modelCount_symm_primes {d p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp_lo : 2 ^ (d - 1) ≤ p) (hp_hi : p < 2 ^ d)
    (hq_lo : 2 ^ (d - 1) ≤ q) (hq_hi : q < 2 ^ d) :
    ((mulSystem d d (p * q)).toCNF).modelCount = 2 := by
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    have := hp.two_le
    simp at hp_hi
    omega
  rw [mulCNF_modelCount_eq_factorizations hd hd (mul_lt_two_pow_mul hp_hi hq_hi)]
  have hset :
      (Finset.univ : Finset (Fin (2 ^ d) × Fin (2 ^ d))).filter
        (fun ab ↦ ab.1.val * ab.2.val = p * q) =
      {(⟨p, hp_hi⟩, ⟨q, hq_hi⟩), (⟨q, hq_hi⟩, ⟨p, hp_hi⟩)} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · intro hab
      rcases prime_factorizations_in_box hp hq hp_lo hp_hi hq_lo hq_hi ha hb hab with
        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩)
      · rw [ha_eq, hb_eq]
      · rw [ha_eq, hb_eq, mul_comm]
  rw [hset, Finset.card_pair]
  intro heq
  simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
  exact hne heq.1

/-- **Unique Satisfying Assignment for Asymmetric Primes** (Sec. 5.2, lines 731–733): for primes
`p` and `q` of unequal exact bit-lengths `n_p ≠ n_q`, the swapped pair `(q, p)` does not fit the
variable layout and the factorization CNF formula has exact `CNF.modelCount = 1`. -/
theorem mulCNF_modelCount_asymm_primes {n_p n_q p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : n_p ≠ n_q)
    (hp_lo : 2 ^ (n_p - 1) ≤ p) (hp_hi : p < 2 ^ n_p)
    (hq_lo : 2 ^ (n_q - 1) ≤ q) (hq_hi : q < 2 ^ n_q) :
    ((mulSystem n_p n_q (p * q)).toCNF).modelCount = 1 := by
  have hnp : 1 ≤ n_p := by
    by_contra h
    have h0 : n_p = 0 := by omega
    subst h0; have := hp.two_le; simp at hp_hi; omega
  have hnq : 1 ≤ n_q := by
    by_contra h
    have h0 : n_q = 0 := by omega
    subst h0; have := hq.two_le; simp at hq_hi; omega
  rw [mulCNF_modelCount_eq_factorizations hnp hnq (mul_lt_two_pow_mul hp_hi hq_hi)]
  have hset :
      (Finset.univ : Finset (Fin (2 ^ n_p) × Fin (2 ^ n_q))).filter
        (fun ab ↦ ab.1.val * ab.2.val = p * q) =
      {(⟨p, hp_hi⟩, ⟨q, hq_hi⟩)} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      Fin.mk.injEq]
    constructor
    · intro hab
      rcases prime_factorizations_in_box hp hq hp_lo hp_hi hq_lo hq_hi ha hb hab with
        ⟨rfl, rfl⟩ | ⟨heq_n, _, _⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd heq_n hne
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hset, Finset.card_singleton]

/-- **Unique Satisfying Assignment for a Prime Square**: for a `d`-bit prime `p`, the symmetric
factorization CNF formula for `N = p^2` has exact `CNF.modelCount = 1`. -/
theorem mulCNF_modelCount_sq_prime {d p : ℕ} (hp : p.Prime)
    (hp_lo : 2 ^ (d - 1) ≤ p) (hp_hi : p < 2 ^ d) :
    ((mulSystem d d (p * p)).toCNF).modelCount = 1 := by
  have hd : 1 ≤ d := by
    by_contra h
    have h0 : d = 0 := by omega
    subst h0; have := hp.two_le; simp at hp_hi; omega
  rw [mulCNF_modelCount_eq_factorizations hd hd (mul_lt_two_pow_mul hp_hi hp_hi)]
  have hset :
      (Finset.univ : Finset (Fin (2 ^ d) × Fin (2 ^ d))).filter
        (fun ab ↦ ab.1.val * ab.2.val = p * p) =
      {(⟨p, hp_hi⟩, ⟨p, hp_hi⟩)} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      Fin.mk.injEq]
    constructor
    · intro hab
      rcases prime_factorizations_in_box hp hp hp_lo hp_hi hp_lo hp_hi ha hb hab with
        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hset, Finset.card_singleton]

end Papers.arxiv_2604_09837
