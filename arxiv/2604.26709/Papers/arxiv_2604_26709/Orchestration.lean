module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2604_26709.Defs
public import Papers.arxiv_2604_26709.EquivalenceInference
public import Papers.arxiv_2604_26709.Groebner
public import Papers.arxiv_2604_26709.IntegerLinear
public import Papers.arxiv_2604_26709.LinearClauseInference
public import Papers.arxiv_2604_26709.PrimeFieldLinear
public import Papers.arxiv_2604_26709.RealNonLinear

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orchestration & End-to-End DPLL(T) Soundness (`arXiv:2604.26709`, §3.7)

Formalization of the 6-module orchestrated theory solver from Section 3.7 (`main.tex:972-992`),
wiring together the concrete verified modules from Sections 3.1–3.6 in exact priority order:

1. Equivalence Inference Module (§3.3)
2. Prime Field Linear Module (§3.2)
3. Integer Linear Module (§3.4)
4. Linear Clause Inference Module (§3.5)
5. Gröbner Bases Module (§3.1, leaf-only)
6. Real Non-Linear Module (§3.6, leaf-only last resort)

Also provides DPLL(T) clause-learning and refutation soundness plus concrete non-degenerate
end-to-end witnesses over `ZMod 7` and `ZMod 17` exercising all solver outcomes.

## Main definitions

- `OrchestraAction`: actions returned by the orchestrated theory solver (`sat`, `unsat`,
  `propagateEq`, `learnClause`, `unknown`).
- `EquivStageInput`, `LinearStageInput`, `IntLinearStageInput`, `LinearClauseDeriv`,
  `GroebnerStageInput`, `OrchestraInputs`: concrete proof-carrying stage inputs backed
  directly by the verified §3.1–§3.6 structures and derivations.
- `orchestrateCheck`: the 6-stage waterfall procedure (`main.tex:974-983`).

## Main results

- `orchestrateCheck_sat_sound`, `orchestrateCheck_leaf_sat_cnf`: every `sat α` verdict
  produces a genuine `ZMod p`-model of `A` (and of `φ` at a leaf).
- `orchestrateCheck_unsat_sound`: every `unsat E` verdict produces a sound conflict
  explanation `IsConflictExplanation A E`.
- `orchestrateCheck_propagate_sound`: every `propagateEq y y' E` verdict satisfies
  `IsPropagationExplanation A E (varEqLit y y')`.
- `orchestrateCheck_learnClause_sound`: every `learnClause C E` verdict satisfies
  `IsClauseExplanation A E C`.
- `orchestrated_learnedClause_valid`: every conflict/propagation/clause action yields a
  `ZMod p`-valid theory lemma for DPLL(T) learning.
- `witness_zmod7_realNL_sqrt_sat`, `witness_zmod7_linearClause_quadratic`,
  `witness_zmod17_groebner_unsat`, `witness_zmod7_equiv_unsat`,
  `witness_zmod7_pfLinear_sat`, `witness_zmod7_intLinear_unsat`: unconditional
  non-degenerate joint witnesses exercising all six stages of the orchestrated solver over
  `ZMod 7` and `ZMod 17`.
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial

section StageInputs

variable (σ : Type*) (p : ℕ)

/-- Concrete proof-carrying derivation for Stage 4 (Linear Clause Inference, §3.5),
covering Rules 3.5.1, 3.5.2, 3.5.3, and Tonelli–Shanks quadratic factorization
(`main.tex:750-810`). -/
public inductive LinearClauseDeriv [Fact p.Prime] (A : List (PolyLit σ p)) :
    List (PolyLit σ p) → PolyClause σ p → Prop
  | factor (E₁ E₂ : MvPolynomial σ (ZMod p))
      (hmem : eqZeroLit (E₁ * E₂) ∈ A) :
      LinearClauseDeriv A [eqZeroLit (E₁ * E₂)] [eqZeroLit E₁, eqZeroLit E₂]
  | roots {n : ℕ} (x : Fin n → σ) (a : Fin n → ZMod p)
      (hmem : eqZeroLit (∏ i : Fin n, (MvPolynomial.X (x i) - MvPolynomial.C (a i))) ∈ A) :
      LinearClauseDeriv A
        [eqZeroLit (∏ i : Fin n, (MvPolynomial.X (x i) - MvPolynomial.C (a i)))]
        ((List.finRange n).map fun i ↦ eqZeroLit (MvPolynomial.X (x i) - MvPolynomial.C (a i)))
  | commonFactor {n : ℕ} (x : σ) (E : Fin n → MvPolynomial σ (ZMod p))
      (hmem : eqZeroLit (∑ i : Fin n, MvPolynomial.X x * E i) ∈ A) :
      LinearClauseDeriv A
        [eqZeroLit (∑ i : Fin n, MvPolynomial.X x * E i)]
        [eqZeroLit (MvPolynomial.X x), eqZeroLit (∑ i : Fin n, E i)]
  | quadratic (hp : p ≠ 2) {a b c r₁ r₂ : ZMod p} (ha : a ≠ 0)
      (hfac : factorQuadraticRoots hp a b c = some (r₁, r₂))
      (E : MvPolynomial σ (ZMod p))
      (hmem : eqZeroLit (MvPolynomial.C a * E ^ 2 + MvPolynomial.C b * E + MvPolynomial.C c) ∈ A) :
      LinearClauseDeriv A
        [eqZeroLit (MvPolynomial.C a * E ^ 2 + MvPolynomial.C b * E + MvPolynomial.C c)]
        [eqZeroLit (E - MvPolynomial.C r₁), eqZeroLit (E - MvPolynomial.C r₂)]

/-- Soundness of every `LinearClauseDeriv` step (`main.tex:750-810`). -/
public theorem linearClauseDeriv_sound {σ : Type*} {p : ℕ} [Fact p.Prime]
    {A E : List (PolyLit σ p)} {C : PolyClause σ p}
    (h : LinearClauseDeriv σ p A E C) :
    IsClauseExplanation A E C := by
  rw [isClauseExplanation_iff]
  cases h with
  | factor E₁ E₂ hmem =>
    refine ⟨fun e he ↦ ?_, factorization_clause_entails E₁ E₂⟩
    rw [List.mem_singleton] at he; subst he; exact hmem
  | roots x a hmem =>
    refine ⟨fun e he ↦ ?_, roots_product_clause_entails x a⟩
    rw [List.mem_singleton] at he; subst he; exact hmem
  | commonFactor x E hmem =>
    refine ⟨fun e he ↦ ?_, common_factor_clause_entails x E⟩
    rw [List.mem_singleton] at he; subst he; exact hmem
  | quadratic hp ha hfac E hmem =>
    refine ⟨fun e he ↦ ?_, quadratic_clause_entails hp ha hfac E⟩
    rw [List.mem_singleton] at he; subst he; exact hmem

/-- Stage 1 (Equivalence Inference) concrete finding (`main.tex:974`). -/
public structure EquivStageInput (A : List (PolyLit σ p)) where
  /-- Left variable of inferred equivalence. -/
  lhs : σ
  /-- Right variable of inferred equivalence. -/
  rhs : σ
  /-- Supporting asserted literals. -/
  explanation : List (PolyLit σ p)
  /-- Proof-carrying equivalence derivation in `A`. -/
  deriv : EquivDeriv A lhs rhs explanation

/-- Stage 2 (Prime Field Linear) concrete finding (`main.tex:976`). -/
public inductive LinearStageInput (A : List (PolyLit σ p)) : Type _
  | conflict (E : List (PolyLit σ p))
      (hsub : ∀ ℓ ∈ E, ℓ ∈ A)
      (hunsat : ¬ ConjSat (E.map preprocessLit ++
        E.map fun ℓ ↦ slackEqLit (abstractLinForm ℓ.1)))
  | model (β : FullVar σ p → ZMod p)
      (hM : SatConj β (A.map preprocessLit))
      (hG : SatConj β (A.map fun ℓ ↦ slackEqLit (abstractLinForm ℓ.1)))
      (hH : SatConj β ((A.flatMap fun ℓ ↦ nonlinearMonomials ℓ.1).map monomialEqLit))

/-- Stage 3 (Integer Linear) concrete LIA unsatisfiable core with explanations (`main.tex:978`). -/
public structure IntLinearStageInput (A : List (PolyLit σ p)) where
  /-- Unsatisfiable core in LIA. -/
  core : List (IntLit σ)
  /-- Explanation map translating each LIA literal back to asserted `ZMod p`-literals. -/
  explain : IntLit σ → List (PolyLit σ p)
  /-- Soundness of each LIA-literal explanation. -/
  explain_sound : ∀ c ∈ core, IsIntLitExplanation A (explain c) c
  /-- Unsatisfiability of the core over `ℤ`. -/
  core_unsat : ¬ ∃ β : σ → ℤ, ∀ c ∈ core, SatIntLit β c

/-- Stage 4 (Linear Clause Inference) concrete finding (`main.tex:980`). -/
public structure LinClauseStageInput [Fact p.Prime] (A : List (PolyLit σ p)) where
  /-- Supporting asserted literals. -/
  explanation : List (PolyLit σ p)
  /-- Inferred linear clause. -/
  clause : PolyClause σ p
  /-- Proof-carrying linear-clause derivation in `A`. -/
  deriv : LinearClauseDeriv σ p A explanation clause

/-- Stage 5 (Gröbner Bases) concrete Rabinowitsch Nullstellensatz certificate (`main.tex:982`). -/
public structure GroebnerStageInput [Fact p.Prime] (A : List (PolyLit σ p)) where
  /-- Asserted polynomial equations extracted from `A`. -/
  eqs : List (MvPolynomial σ (ZMod p))
  /-- Asserted polynomial disequations extracted from `A`. -/
  diseqs : List (MvPolynomial σ (ZMod p))
  /-- All extracted equations belong to `A`. -/
  eqs_mem : ∀ f ∈ eqs, eqZeroLit f ∈ A
  /-- All extracted disequations belong to `A`. -/
  diseqs_mem : ∀ h ∈ diseqs, neZeroLit h ∈ A
  /-- Certificate multipliers proving `1 ∈ ⟨rabinowitschPolys eqs diseqs⟩`. -/
  multipliers : Fin (rabinowitschPolys eqs diseqs).length →
    MvPolynomial (σ ⊕ Fin diseqs.length) (ZMod p)
  /-- Verification that `multipliers` certify `1 = ∑ Rᵢ * Pᵢ`. -/
  cert : Cslib.Logic.PL.NS.IsProof (rabinowitschPolys eqs diseqs) multipliers 1

/-- Bundled concrete module findings supplied to `orchestrateCheck` for asserted literals `A`. -/
public structure OrchestraInputs [Fact p.Prime] (A : List (PolyLit σ p)) where
  /-- Stage 1: Equivalence Inference finding (optional). -/
  equiv : Option (EquivStageInput σ p A) := none
  /-- Stage 2: Prime Field Linear finding (optional). -/
  pfLinear : Option (LinearStageInput σ p A) := none
  /-- Stage 3: Integer Linear unsat core (optional). -/
  intLinear : Option (IntLinearStageInput σ p A) := none
  /-- Stage 4: Linear Clause Inference finding (optional). -/
  linClause : Option (LinClauseStageInput σ p A) := none
  /-- Stage 5: Gröbner Bases Rabinowitsch certificate (optional, consulted only at leaves). -/
  groebner : Option (GroebnerStageInput σ p A) := none
  /-- Stage 6: Real Non-Linear candidate model (optional, consulted only at leaves). -/
  realNL : Option (σ → RealModelVal) := none

/-- Action returned by the orchestrated theory solver (`main.tex:972-983`). -/
public inductive OrchestraAction (σ : Type*) (p : ℕ) : Type _
  | sat (model : σ → ZMod p)
  | unsat (explanation : List (PolyLit σ p))
  | propagateEq (lhs rhs : σ) (explanation : List (PolyLit σ p))
  | learnClause (clause : PolyClause σ p) (explanation : List (PolyLit σ p))
  | unknown

end StageInputs

section Orchestrator

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The 6-stage orchestrated theory solver (`main.tex:972-983`, Fig. 1):
1. Equivalence Inference (`unsat` if `lhs ≠ rhs ∈ A`, else `propagateEq`).
2. Prime Field Linear (`unsat` on linear conflict; `sat` on `H`-compatible model at a leaf).
3. Integer Linear (`unsat` via LIA unsatisfiable core).
4. Linear Clause Inference (`unsat` if every literal in the inferred clause has its negation
   in `A`, else `learnClause`).
5. Gröbner Bases (leaf-only: `unsat` via Rabinowitsch certificate).
6. Real Non-Linear (leaf-only: `sat` if translated model passes literal check, else `unknown`). -/
public noncomputable def orchestrateCheck (A : List (PolyLit σ p)) (atLeaf : Bool)
    (inp : OrchestraInputs σ p A) : OrchestraAction σ p := by
  classical
  -- Stage 1: Equivalence Inference Module (`main.tex:974`)
  exact match inp.equiv with
  | some eqIn =>
    if varNeLit eqIn.lhs eqIn.rhs ∈ A then
      .unsat (varNeLit eqIn.lhs eqIn.rhs :: eqIn.explanation)
    else
      .propagateEq eqIn.lhs eqIn.rhs eqIn.explanation
  | none =>
    -- Stage 2: Prime Field Linear Module (`main.tex:976`)
    match inp.pfLinear with
    | some (.conflict E _ _) => .unsat E
    | some (.model β _ _ _) =>
      if atLeaf then
        .sat (restrictAssign β)
      else
        -- Not at a leaf: continue to Stage 3 (`main.tex:978`)
        match inp.intLinear with
        | some intIn => .unsat (intIn.core.flatMap intIn.explain)
        | none =>
          match inp.linClause with
          | some lcIn =>
            if ∀ ℓ ∈ lcIn.clause, Std.Sat.Literal.negate ℓ ∈ A then
              .unsat (lcIn.explanation ++ lcIn.clause.map Std.Sat.Literal.negate)
            else
              .learnClause lcIn.clause lcIn.explanation
          | none => .unknown
    | none =>
      -- Stage 3: Integer Linear Module (`main.tex:978`)
      match inp.intLinear with
      | some intIn => .unsat (intIn.core.flatMap intIn.explain)
      | none =>
        -- Stage 4: Linear Clause Inference Module (`main.tex:980`)
        match inp.linClause with
        | some lcIn =>
          if ∀ ℓ ∈ lcIn.clause, Std.Sat.Literal.negate ℓ ∈ A then
            .unsat (lcIn.explanation ++ lcIn.clause.map Std.Sat.Literal.negate)
          else
            .learnClause lcIn.clause lcIn.explanation
        | none =>
          -- Stages 5 & 6 run ONLY at a leaf (`main.tex:982`)
          if atLeaf then
            match inp.groebner with
            | some gbIn => .unsat (rabinowitschExplanation gbIn.eqs gbIn.diseqs gbIn.multipliers)
            | none =>
              match inp.realNL with
              | some β =>
                match realNonLinearCheck p A β with
                | .sat α => .sat α
                | _ => .unknown
              | none => .unknown
          else
            .unknown

private lemma linClause_conflict_sound {A : List (PolyLit σ p)}
    (lcIn : LinClauseStageInput σ p A)
    (hfals : ∀ ℓ ∈ lcIn.clause, Std.Sat.Literal.negate ℓ ∈ A) :
    IsConflictExplanation A (lcIn.explanation ++ lcIn.clause.map Std.Sat.Literal.negate) := by
  have hcl := (isClauseExplanation_iff _ _ _).mp (linearClauseDeriv_sound lcIn.deriv)
  rw [isConflictExplanation_iff, conjSat_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hcl.1 e h1
    · rw [List.mem_map] at h2
      rcases h2 with ⟨ℓ, hℓ, rfl⟩
      exact hfals ℓ hℓ
  · rintro ⟨α, hα⟩
    rw [satConj_append] at hα
    have hsatC : SatClause α lcIn.clause := (conjEntailsClause_iff _ _).mp hcl.2 α hα.1
    rcases (satClause_iff _ _).mp hsatC with ⟨ℓ, hℓ, hsatℓ⟩
    have hneg : SatLit α (Std.Sat.Literal.negate ℓ) :=
      (satConj_iff _ _).mp hα.2 _ (List.mem_map_of_mem hℓ)
    exact ((satLit_negate α ℓ).mp hneg) hsatℓ

private lemma groebner_stage_conflict_sound {A : List (PolyLit σ p)}
    (gbIn : GroebnerStageInput σ p A) :
    IsConflictExplanation A (rabinowitschExplanation gbIn.eqs gbIn.diseqs gbIn.multipliers) := by
  have hbase := (isConflictExplanation_iff _ _).mp
    (rabinowitsch_certificate_explanation_sound gbIn.eqs gbIn.diseqs gbIn.multipliers gbIn.cert)
  refine (isConflictExplanation_iff A _).mpr ⟨fun ℓ hℓ ↦ ?_, hbase.2⟩
  rcases List.mem_append.mp (hbase.1 ℓ hℓ) with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨f, hf, rfl⟩
    exact gbIn.eqs_mem f hf
  · rw [List.mem_map] at h2
    rcases h2 with ⟨g, hg, rfl⟩
    exact gbIn.diseqs_mem g hg

private lemma orchestrateCheck_spec (A : List (PolyLit σ p)) (atLeaf : Bool)
    (inp : OrchestraInputs σ p A) :
    match orchestrateCheck A atLeaf inp with
    | .sat α => atLeaf = true ∧ SatConj α A
    | .unsat E => IsConflictExplanation A E
    | .propagateEq y y' E => IsPropagationExplanation A E (varEqLit y y')
    | .learnClause C E => IsClauseExplanation A E C
    | .unknown => True := by
  classical
  unfold orchestrateCheck
  rcases inp with ⟨equiv, pfLinear, intLinear, linClause, groebner, realNL⟩
  dsimp only
  cases equiv with
  | some eqIn =>
    dsimp only
    split_ifs with hne
    · exact equivConflict_sound eqIn.deriv hne
    · exact equivDeriv_sound eqIn.deriv
  | none =>
    dsimp only
    cases pfLinear with
    | some pf =>
      cases pf with
      | conflict E₀ hsub hunsat =>
        exact (isConflictExplanation_iff A E₀).mpr ⟨hsub, linear_abstraction_unsat_sound E₀ hunsat⟩
      | model β hM hG hH =>
        cases atLeaf
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases intLinear with
          | some intIn =>
            exact lia_unsat_core_explanation_sound intIn.core intIn.explain
              intIn.explain_sound intIn.core_unsat
          | none =>
            cases linClause with
            | some lcIn =>
              dsimp only
              split_ifs with hfals
              · exact linClause_conflict_sound lcIn hfals
              · exact linearClauseDeriv_sound lcIn.deriv
            | none => trivial
        · simp only [↓reduceIte]
          exact ⟨trivial, linear_abstraction_conj_sat_sound hM hG hH⟩
    | none =>
      dsimp only
      cases intLinear with
      | some intIn =>
        exact lia_unsat_core_explanation_sound intIn.core intIn.explain
          intIn.explain_sound intIn.core_unsat
      | none =>
        dsimp only
        cases linClause with
        | some lcIn =>
          dsimp only
          split_ifs with hfals
          · exact linClause_conflict_sound lcIn hfals
          · exact linearClauseDeriv_sound lcIn.deriv
        | none =>
          dsimp only
          cases atLeaf
          · trivial
          · simp only [↓reduceIte]
            cases groebner with
            | some gbIn => exact groebner_stage_conflict_sound gbIn
            | none =>
              dsimp only
              cases realNL with
              | none => trivial
              | some β =>
                dsimp only
                cases hchk : realNonLinearCheck p A β with
                | sat α' => exact ⟨trivial, (realNonLinearCheck_sound hchk).2⟩
                | unsat _ => trivial
                | unknown => trivial

/-- End-to-end SAT soundness of the orchestrated theory solver (`main.tex:972-983`):
whenever `orchestrateCheck A atLeaf inp` returns `sat α`, `α` is a genuine `ZMod p`-model
of all asserted literals `A` (and `atLeaf = true`). -/
public theorem orchestrateCheck_sat_sound {A : List (PolyLit σ p)} {atLeaf : Bool}
    {inp : OrchestraInputs σ p A} {α : σ → ZMod p}
    (h : orchestrateCheck A atLeaf inp = .sat α) :
    atLeaf = true ∧ SatConj α A := by
  have hspec := orchestrateCheck_spec A atLeaf inp
  rwa [h] at hspec

/-- Leaf CNF SAT soundness: if `A` covers every clause of `φ` and `orchestrateCheck A true inp`
returns `sat α`, then `α` satisfies the entire polynomial CNF `φ`. -/
public theorem orchestrateCheck_leaf_sat_cnf {φ : PolyCNF σ p} {A : List (PolyLit σ p)}
    {inp : OrchestraInputs σ p A} {α : σ → ZMod p}
    (hleaf : ∀ c ∈ φ, ∃ ℓ ∈ c, ℓ ∈ A)
    (h : orchestrateCheck A true inp = .sat α) :
    SatCNF α φ :=
  satCNF_of_leaf_assignment hleaf (orchestrateCheck_sat_sound h).2

/-- End-to-end UNSAT and conflict-explanation soundness of the orchestrated theory solver
(`main.tex:972-983`): whenever `orchestrateCheck A atLeaf inp` returns `unsat E`, `E` is a
sound conflict explanation (`E ⊆ A` and `¬ ConjSat E`, hence `¬ ConjSat A`). -/
public theorem orchestrateCheck_unsat_sound {A : List (PolyLit σ p)} {atLeaf : Bool}
    {inp : OrchestraInputs σ p A} {E : List (PolyLit σ p)}
    (h : orchestrateCheck A atLeaf inp = .unsat E) :
    IsConflictExplanation A E := by
  have hspec := orchestrateCheck_spec A atLeaf inp
  rwa [h] at hspec

/-- End-to-end equivalence propagation soundness (`main.tex:974`):
whenever `orchestrateCheck` returns `propagateEq y y' E`, `E ⊆ A` and `E ⊨ (y = y')`. -/
public theorem orchestrateCheck_propagate_sound {A : List (PolyLit σ p)} {atLeaf : Bool}
    {inp : OrchestraInputs σ p A} {y y' : σ} {E : List (PolyLit σ p)}
    (h : orchestrateCheck A atLeaf inp = .propagateEq y y' E) :
    IsPropagationExplanation A E (varEqLit y y') := by
  have hspec := orchestrateCheck_spec A atLeaf inp
  rwa [h] at hspec

/-- End-to-end linear-clause learning soundness (`main.tex:980`):
whenever `orchestrateCheck` returns `learnClause C E`, `E ⊆ A` and `E ⊨ C`. -/
public theorem orchestrateCheck_learnClause_sound {A : List (PolyLit σ p)} {atLeaf : Bool}
    {inp : OrchestraInputs σ p A} {C : PolyClause σ p} {E : List (PolyLit σ p)}
    (h : orchestrateCheck A atLeaf inp = .learnClause C E) :
    IsClauseExplanation A E C := by
  have hspec := orchestrateCheck_spec A atLeaf inp
  rwa [h] at hspec

/-- Extract the learned theory clause from an `OrchestraAction`, if any:
`negateClause E` for conflicts, `impClause E [varEqLit y y']` for propagated equalities,
and `impClause E C` for inferred linear clauses. -/
public noncomputable def OrchestraAction.learnedClause :
    OrchestraAction σ p → Option (PolyClause σ p)
  | .unsat E => some (negateClause E)
  | .propagateEq y y' E => some (impClause E [varEqLit y y'])
  | .learnClause C E => some (impClause E C)
  | _ => none

/-- Every theory clause emitted by `orchestrateCheck` is `ZMod p`-valid (so learning it
in DPLL(T) preserves the exact set of `ZMod p`-models of the formula). -/
public theorem orchestrated_learnedClause_valid {A : List (PolyLit σ p)} {atLeaf : Bool}
    {inp : OrchestraInputs σ p A} {c : PolyClause σ p}
    (hc : (orchestrateCheck A atLeaf inp).learnedClause = some c) (α : σ → ZMod p) :
    SatClause α c := by
  cases hact : orchestrateCheck A atLeaf inp with
  | sat _ => rw [hact] at hc; exact nomatch hc
  | unknown => rw [hact] at hc; exact nomatch hc
  | unsat E =>
    rw [hact] at hc
    injection hc with hEq; subst hEq
    exact satClause_negateClause_of_unsat
      ((isConflictExplanation_iff A E).mp (orchestrateCheck_unsat_sound hact)).2 α
  | propagateEq y y' E =>
    rw [hact] at hc
    injection hc with hEq; subst hEq
    have hprop := (isPropagationExplanation_iff A E (varEqLit y y')).mp
      (orchestrateCheck_propagate_sound hact)
    refine satClause_impClause_of_entails ?_ α
    rw [conjEntailsClause_iff]
    intro β hβ
    rw [satClause_iff]
    exact ⟨varEqLit y y', List.mem_singleton_self _, (conjEntailsLit_iff E _).mp hprop.2 β hβ⟩
  | learnClause C E =>
    rw [hact] at hc
    injection hc with hEq; subst hEq
    exact satClause_impClause_of_entails
      ((isClauseExplanation_iff A E C).mp (orchestrateCheck_learnClause_sound hact)).2 α

end Orchestrator

section NonDegenerateWitnesses

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Unconditional non-degenerate end-to-end witness over `ZMod 7` exercising Stage 6
(Real Non-Linear Module with both rational `3/2` and radical `√2`, since `3² = 4² = 2` in
`ZMod 7` and `3/2 = 5 ≠ 3, 4`): `orchestrateCheck` finds a genuine `ZMod 7`-model of
`{x² - 2 = 0, 2y - 3 = 0, x - y ≠ 0}`. -/
public theorem witness_zmod7_realNL_sqrt_sat :
    let A : List (PolyLit (Fin 2) 7) :=
      [eqZeroLit (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2),
       eqZeroLit (MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 3),
       neZeroLit (MvPolynomial.X 0 - MvPolynomial.X 1)]
    let β : Fin 2 → RealModelVal := ![.sqrtRat 2, .rat (3 / 2)]
    ∃ α : Fin 2 → ZMod 7,
      orchestrateCheck A true { realNL := some β } = .sat α ∧ SatConj α A := by
  intro A β
  have hsq : IsSquare (2 : ZMod 7) := ⟨3, by decide⟩
  have hsome := (sqrtZMod_isSome_iff (p := 7) (2 : ZMod 7)).mpr hsq
  rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr⟩
  have hr2 : r ^ 2 = (2 : ZMod 7) := sqrtZMod_sound hr
  have hrat2 : ratToZMod 7 (2 : ℚ) = some (2 : ZMod 7) := by
    simpa using ratToZMod_intCast 7 2
  have hrat32 : ratToZMod 7 (3 / 2 : ℚ) = some (5 : ZMod 7) := by
    have hdiv := ratToZMod_div_nat (p := 7) (a := 3) (b := 2) (by decide)
    have hinv : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    have hval : (3 : ZMod 7) * (2 : ZMod 7)⁻¹ = 5 := by rw [hinv]; decide
    simpa [hval] using hdiv
  let α : Fin 2 → ZMod 7 := ![r, 5]
  have htrans : ∀ i : Fin 2, translateRealVal 7 (β i) = some (α i) := by
    intro i
    fin_cases i
    · simp [β, α, hrat2, hr]
    · simp [β, α, hrat32]
  have hr_ne5 : r ≠ 5 := by
    intro heq
    rw [heq] at hr2
    exact absurd hr2 (by decide)
  have hsat : SatConj α A := by
    rw [satConj_iff]
    intro ℓ hℓ
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl | rfl
    · rw [satLit_eqZeroLit]
      simp [α, hr2]
    · rw [satLit_eqZeroLit]
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, α,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      decide
    · rw [satLit_neZeroLit]
      simp only [map_sub, MvPolynomial.eval_X, α, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact sub_ne_zero.mpr hr_ne5
  have hchk := realNonLinearCheck_eq_sat_of_model (p := 7) htrans hsat
  refine ⟨α, ?_, hsat⟩
  simp [orchestrateCheck, hchk]

/-- Unconditional non-degenerate witness over `ZMod 7` exercising Stage 4 (Linear Clause
Inference via computable Tonelli–Shanks quadratic factorization on `x² - 3x + 2 = 0`):
`orchestrateCheck` emits the implied linear clause `x - r₁ = 0 ∨ x - r₂ = 0` with
`{r₁, r₂} = {1, 2}`. -/
public theorem witness_zmod7_linearClause_quadratic :
    let A : List (PolyLit Unit 7) :=
      [eqZeroLit (MvPolynomial.C 1 * MvPolynomial.X () ^ 2 +
        MvPolynomial.C (-3) * MvPolynomial.X () + MvPolynomial.C 2)]
    ∃ inp : OrchestraInputs Unit 7 A, ∃ r₁ r₂ : ZMod 7,
      ((r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 1)) ∧
      orchestrateCheck A false inp =
        .learnClause
          [eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₁),
           eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₂)] A ∧
      IsClauseExplanation A A
        [eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₁),
         eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₂)] := by
  intro A
  have hp2 : (7 : ℕ) ≠ 2 := by decide
  have ha : (1 : ZMod 7) ≠ 0 := by decide
  have hdisc : IsSquare ((-3 : ZMod 7) ^ 2 - 4 * 1 * 2) := ⟨1, by decide⟩
  have hsome := (factorQuadraticRoots_isSome_iff hp2 (1 : ZMod 7) (-3) 2).mpr hdisc
  rcases Option.isSome_iff_exists.mp hsome with ⟨⟨r₁, r₂⟩, hfac⟩
  have hid := quadratic_factor_identity hp2 ha hfac (MvPolynomial.X () : MvPolynomial Unit (ZMod 7))
  have hroot1 : (1 - r₁) * (1 - r₂) = 0 := by
    have hev := congrArg (MvPolynomial.eval (fun _ : Unit ↦ (1 : ZMod 7))) hid
    simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      one_mul] at hev
    have h0 : (1 : ZMod 7) ^ 2 + (-3 : ZMod 7) * 1 + 2 = 0 := by decide
    rw [h0] at hev
    exact hev.symm
  have hroot0 : (-r₁) * (-r₂) = 2 := by
    have hev := congrArg (MvPolynomial.eval (fun _ : Unit ↦ (0 : ZMod 7))) hid
    simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      one_mul, zero_sub] at hev
    have h0 : (0 : ZMod 7) ^ 2 + (-3 : ZMod 7) * 0 + 2 = 2 := by decide
    rw [h0] at hev
    exact hev.symm
  have hroots : (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 1) := by
    rcases mul_eq_zero.mp hroot1 with h1 | h1
    · have hr1 : r₁ = 1 := (sub_eq_zero.mp h1).symm
      rw [hr1] at hroot0
      have hr2 : r₂ = 2 := by simpa using hroot0
      exact Or.inl ⟨hr1, hr2⟩
    · have hr2 : r₂ = 1 := (sub_eq_zero.mp h1).symm
      rw [hr2] at hroot0
      have hr1 : r₁ = 2 := by simpa using hroot0
      exact Or.inr ⟨hr1, hr2⟩
  let C : PolyClause Unit 7 :=
    [eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₁),
     eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₂)]
  let d : LinearClauseDeriv Unit 7 A A C :=
    LinearClauseDeriv.quadratic hp2 ha hfac (MvPolynomial.X ()) (List.mem_cons_self ..)
  let inp : OrchestraInputs Unit 7 A := { linClause := some ⟨A, C, d⟩ }
  have hnfals : ¬ ∀ ℓ ∈ C, Std.Sat.Literal.negate ℓ ∈ A := by
    intro hall
    have hmem := hall _ (List.mem_cons_self ..)
    simp only [A, List.mem_singleton] at hmem
    have h2 : (Std.Sat.Literal.negate
        (eqZeroLit (MvPolynomial.X () - MvPolynomial.C r₁))).2 = false := rfl
    rw [hmem] at h2
    exact Bool.false_ne_true h2.symm
  refine ⟨inp, r₁, r₂, hroots, ?_, linearClauseDeriv_sound d⟩
  unfold orchestrateCheck
  simp only [inp, hnfals, ↓reduceIte]
  rfl

/-- Unconditional non-degenerate witness over `ZMod 17` exercising Stage 5 (Gröbner Bases
Rabinowitsch certificate from Example 1): `orchestrateCheck` returns `unsat E` with a
verified conflict explanation on `{x(x - 1) = 0, x ≠ 0, x ≠ 1}`. -/
public theorem witness_zmod17_groebner_unsat :
    let A : List (PolyLit Unit 17) :=
      [eqZeroLit (MvPolynomial.X () * (MvPolynomial.X () - 1)),
       neZeroLit (MvPolynomial.X ()),
       neZeroLit (MvPolynomial.X () - 1)]
    ∃ inp : OrchestraInputs Unit 17 A, ∃ E : List (PolyLit Unit 17),
      orchestrateCheck A true inp = .unsat E ∧ IsConflictExplanation A E := by
  intro A
  let eqs : List (MvPolynomial Unit (ZMod 17)) := [MvPolynomial.X () * (MvPolynomial.X () - 1)]
  let diseqs : List (MvPolynomial Unit (ZMod 17)) := [MvPolynomial.X (), MvPolynomial.X () - 1]
  have hlen : (rabinowitschPolys eqs diseqs).length = 3 := by
    rw [rabinowitschPolys_length]
    simp [eqs, diseqs]
  let xVar : MvPolynomial (Unit ⊕ Fin 2) (ZMod 17) := MvPolynomial.X (Sum.inl ())
  let uVar : MvPolynomial (Unit ⊕ Fin 2) (ZMod 17) := MvPolynomial.X (Sum.inr 0)
  let vVar : MvPolynomial (Unit ⊕ Fin 2) (ZMod 17) := MvPolynomial.X (Sum.inr 1)
  let P : Fin (rabinowitschPolys eqs diseqs).length → MvPolynomial (Unit ⊕ Fin 2) (ZMod 17) :=
    fun i ↦
      if i.val = 0 then uVar * vVar
      else if i.val = 1 then -(vVar * (xVar - 1))
      else -1
  have hcert : Cslib.Logic.PL.NS.IsProof (rabinowitschPolys eqs diseqs) P 1 := by
    unfold Cslib.Logic.PL.NS.IsProof
    have h0 : (rabinowitschPolys eqs diseqs).get ⟨0, by omega⟩ = xVar * (xVar - 1) := by
      rw [rabinowitschPolys_get_left eqs diseqs ⟨0, by omega⟩ (by simp [eqs])]
      simp [eqs, xVar]
    have h1 : (rabinowitschPolys eqs diseqs).get ⟨1, by omega⟩ = uVar * xVar - 1 := by
      rw [rabinowitschPolys_get_right eqs diseqs ⟨0, by simp [diseqs]⟩ ⟨1, by omega⟩
        (by simp [eqs])]
      simp [diseqs, xVar, uVar]
    have h2 : (rabinowitschPolys eqs diseqs).get ⟨2, by omega⟩ = vVar * (xVar - 1) - 1 := by
      rw [rabinowitschPolys_get_right eqs diseqs ⟨1, by simp [diseqs]⟩ ⟨2, by omega⟩
        (by simp [eqs])]
      simp [diseqs, xVar, vVar]
    have hsum : ∑ i : Fin (rabinowitschPolys eqs diseqs).length,
        (rabinowitschPolys eqs diseqs).get i * P i =
        (rabinowitschPolys eqs diseqs).get ⟨0, by omega⟩ * P ⟨0, by omega⟩ +
        (rabinowitschPolys eqs diseqs).get ⟨1, by omega⟩ * P ⟨1, by omega⟩ +
        (rabinowitschPolys eqs diseqs).get ⟨2, by omega⟩ * P ⟨2, by omega⟩ := by
      have huniv : (Finset.univ : Finset (Fin (rabinowitschPolys eqs diseqs).length)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [huniv, Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
      ring
    rw [hsum, h0, h1, h2]
    simp only [P, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide]
    ring
  let gbIn : GroebnerStageInput Unit 17 A :=
    { eqs := eqs
      diseqs := diseqs
      eqs_mem := fun f hf ↦ by
        simp only [eqs, A, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rw [hf]; exact Or.inl rfl
      diseqs_mem := fun g hg ↦ by
        simp only [diseqs, A, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      multipliers := P
      cert := hcert }
  let inp : OrchestraInputs Unit 17 A := { groebner := some gbIn }
  have hact : orchestrateCheck A true inp =
      .unsat (rabinowitschExplanation eqs diseqs P) := by
    simp [orchestrateCheck, inp, gbIn]
  exact ⟨inp, rabinowitschExplanation eqs diseqs P, hact, orchestrateCheck_unsat_sound hact⟩

/-- Unconditional non-degenerate witness over `ZMod 7` exercising Stage 1 (Equivalence
Inference conflict on Example 4's circuit with `o₁ ≠ o₁'` asserted). -/
public theorem witness_zmod7_equiv_unsat :
    let A := varNeLit (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0)) :: example4UnitLiterals 7
    ∃ inp : OrchestraInputs (DoubledCircuitVar (Fin 2) (Fin 2) (Fin 2)) 7 A,
      ∃ E, orchestrateCheck A false inp = .unsat E ∧ IsConflictExplanation A E := by
  intro A
  rcases example4_equiv_o1 7 with ⟨E₀, hE₀⟩
  have hmono : ∀ {A₁ A₂ : List (PolyLit (DoubledCircuitVar (Fin 2) (Fin 2) (Fin 2)) 7)}
      {u v E}, (∀ ℓ ∈ A₁, ℓ ∈ A₂) → EquivDeriv A₁ u v E → EquivDeriv A₂ u v E := by
    intro A₁ A₂ u v E hsub hd
    induction hd with
    | refl x => exact EquivDeriv.refl x
    | symm _ ih => exact EquivDeriv.symm ih
    | trans _ _ ih₁ ih₂ => exact EquivDeriv.trans ih₁ ih₂
    | asserted hm => exact EquivDeriv.asserted (hsub _ hm)
    | congr f x x' y y' Es _ hy hy' ih =>
      exact EquivDeriv.congr f x x' y y' Es ih (hsub _ hy) (hsub _ hy')
  have hE : EquivDeriv A (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0)) E₀ :=
    hmono (fun ℓ hℓ ↦ List.mem_cons_of_mem _ hℓ) hE₀
  let eqIn : EquivStageInput _ 7 A :=
    ⟨Sum.inl (ex4Out 0), Sum.inr (ex4Out 0), E₀, hE⟩
  let inp : OrchestraInputs _ 7 A := { equiv := some eqIn }
  have hne : varNeLit (p := 7) (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0)) ∈ A :=
    List.mem_cons_self ..
  have hact : orchestrateCheck A false inp =
      .unsat (varNeLit (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0)) :: E₀) := by
    simp [orchestrateCheck, inp, eqIn, hne]
  exact ⟨inp, varNeLit (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0)) :: E₀, hact,
    orchestrateCheck_unsat_sound hact⟩

/-- Unconditional non-degenerate witness over `ZMod 7` exercising Stage 2 (Prime Field Linear
Module returning an `H`-compatible model at a leaf on `{x² - y = 0, x - 2 = 0}`). -/
public theorem witness_zmod7_pfLinear_sat :
    let A : List (PolyLit (Fin 2) 7) :=
      [eqZeroLit (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1),
       eqZeroLit (MvPolynomial.X 0 - MvPolynomial.C 2)]
    ∃ inp : OrchestraInputs (Fin 2) 7 A, ∃ α : Fin 2 → ZMod 7,
      orchestrateCheck A true inp = .sat α ∧ SatConj α A := by
  intro A
  let α : Fin 2 → ZMod 7 := ![2, 4]
  have hsat : SatConj α A := by
    rw [satConj_iff]
    intro ℓ hℓ
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl
    · rw [satLit_eqZeroLit]
      simp only [map_sub, map_pow, MvPolynomial.eval_X, α, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      decide
    · rw [satLit_eqZeroLit]
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, α, Matrix.cons_val_zero]
      decide
  rcases extendAssign_sat_abstraction hsat with ⟨hM, hG, hH⟩
  let inp : OrchestraInputs (Fin 2) 7 A :=
    { pfLinear := some (.model (extendAssign α) hM hG hH) }
  have hact : orchestrateCheck A true inp = .sat (restrictAssign (extendAssign α)) := by
    simp [orchestrateCheck, inp]
  exact ⟨inp, restrictAssign (extendAssign α), hact, (orchestrateCheck_sat_sound hact).2⟩

/-- Unconditional non-degenerate witness over `ZMod 7` exercising Stage 3 (Integer Linear
Module with `BoundDeriv` + `nonOverflowing_linEq_explain` + `IntLinearStageInput` on
`{x(x - 1) = 0, y(y - 1) = 0, x + 2y - 4 = 0}`). -/
public theorem witness_zmod7_intLinear_unsat :
    let e : IntLinExpr (Fin 2) := ⟨-4, Finsupp.single 0 1 + Finsupp.single 1 2⟩
    let A : List (PolyLit (Fin 2) 7) :=
      [eqZeroLit (∏ i : Fin 2, (MvPolynomial.X 0 - MvPolynomial.C (![(0 : ZMod 7), 1] i))),
       eqZeroLit (∏ i : Fin 2, (MvPolynomial.X 1 - MvPolynomial.C (![(0 : ZMod 7), 1] i))),
       eqZeroLit (e.toMvPoly 7)]
    ∃ inp : OrchestraInputs (Fin 2) 7 A, ∃ E : List (PolyLit (Fin 2) 7),
      orchestrateCheck A false inp = .unsat E ∧ IsConflictExplanation A E := by
  intro e A
  let roots : Fin 2 → ZMod 7 := ![0, 1]
  have hmono : ∀ i j : Fin 2, i ≤ j → (roots i).val ≤ (roots j).val := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [roots] at hij ⊢
  have hv0 : ((roots ⟨0, by decide⟩).val : ℤ) = 0 := by decide
  have hv1 : ((roots ⟨2 - 1, by decide⟩).val : ℤ) = 1 := by decide
  have hbd0 : BoundDeriv A 0 0 1
      [eqZeroLit (∏ i : Fin 2, (MvPolynomial.X 0 - MvPolynomial.C (roots i)))] := by
    rw [← hv0, ← hv1]
    exact BoundDeriv.roots (A := A) (by decide : 0 < 2) roots hmono 0 (by simp [A, roots])
  have hbd1 : BoundDeriv A 1 0 1
      [eqZeroLit (∏ i : Fin 2, (MvPolynomial.X 1 - MvPolynomial.C (roots i)))] := by
    rw [← hv0, ← hv1]
    exact BoundDeriv.roots (A := A) (by decide : 0 < 2) roots hmono 1 (by simp [A, roots])
  let B : VarBounds (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ 1⟩
  let Jvar : Fin 2 → List (PolyLit (Fin 2) 7) := fun y ↦
    [eqZeroLit (∏ i : Fin 2, (MvPolynomial.X y - MvPolynomial.C (roots i)))]
  have hvars : ∀ y ∈ e.coeffs.support,
      IsIntLitExplanation A (Jvar y) (.bound y (B.lo y) (B.hi y)) := by
    intro y _
    fin_cases y
    · exact boundDeriv_sound hbd0
    · exact boundDeriv_sound hbd1
  have hno : IsNonOverflowing 7 B e := by
    rw [isNonOverflowing_iff, exprLower_eq, exprUpper_eq]
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
    simp [e, B, Fin.sum_univ_two]
  have hlinExp := nonOverflowing_linEq_explain e B Jvar hvars hno (by simp [A])
  let core : List (IntLit (Fin 2)) := [.bound 0 0 1, .bound 1 0 1, .linEq e]
  let explain : IntLit (Fin 2) → List (PolyLit (Fin 2) 7)
    | .bound y _ _ => Jvar y
    | .linEq _ => eqZeroLit (e.toMvPoly 7) :: e.coeffs.support.toList.flatMap Jvar
    | .linNe _ => []
  have hexp : ∀ c ∈ core, IsIntLitExplanation A (explain c) c := by
    intro c hc
    simp only [core, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact boundDeriv_sound hbd0
    · exact boundDeriv_sound hbd1
    · exact hlinExp
  have hunsat : ¬ ∃ β : Fin 2 → ℤ, ∀ c ∈ core, SatIntLit β c := by
    rintro ⟨β, hβ⟩
    have h0 := (satIntLit_bound β 0 0 1).mp (hβ (.bound 0 0 1) (by simp [core]))
    have h1 := (satIntLit_bound β 1 0 1).mp (hβ (.bound 1 0 1) (by simp [core]))
    have he := (satIntLit_linEq β e).mp (hβ (.linEq e) (by simp [core]))
    rw [IntLinExpr.evalInt_eq, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      Fin.sum_univ_two] at he
    simp [e] at he
    omega
  let intIn : IntLinearStageInput (Fin 2) 7 A := ⟨core, explain, hexp, hunsat⟩
  let inp : OrchestraInputs (Fin 2) 7 A := { intLinear := some intIn }
  have hact : orchestrateCheck A false inp = .unsat (core.flatMap explain) := by
    simp [orchestrateCheck, inp, intIn]
  exact ⟨inp, core.flatMap explain, hact, orchestrateCheck_unsat_sound hact⟩

end NonDegenerateWitnesses

end Papers.arxiv_2604_26709

end
