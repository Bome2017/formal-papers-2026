module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kilby, Sevvandi Kandanaarachchi,
   Matthew J. Morgan, Amy M. Paten, Mariana Velasque, Andrew C. Warden, Juan P. Molina Ortiz, "A
   Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
   Models (GEMs)", arXiv:2604.25233v1, https://arxiv.org/abs/2604.25233v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2604_25233.Defs

/-!
# Multi-Factorial Metabolic Gap-Filling: Parsimonious FBA and LP Duality

Formalization of flux balance analysis (FBA), parsimonious FBA (`pFBA`), cost-weighted pFBA
(`pFBA(c)`), inequality-form linear programming strong duality, parameter/bound monotonicity,
Appendix C.2 network analysis, and the nonnegativity counterexample for
Kilby, Kandanaarachchi, Morgan, Paten, Velasque, Warden, and Molina Ortiz,
*A Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
Models (GEMs)* (`arXiv:2604.25233`).

## Main declarations

- **Flux and objective expressions**: `Papers.arxiv_2604_25233.MetabolicGapFill.stoichFluxSum`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaObj`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaObj`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaObj_eq_costPfbaObj_one`.
- **Feasibility, optimality, and optimal values**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsPfbaLiteralFeasible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsPfbaFeasible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsPfbaFeasible.mono_upperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.zero_isPfbaFeasible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsCostPfbaOptimal`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsPfbaOptimal`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaOptVal`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaMaxBiomass`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsCostPfbaOptimal.eq_costPfbaOptVal`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsPfbaOptimal.optVal_eq`.
- **Inequality-form LP strong duality bridge**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaConstraintMatrix`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaRhs`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaObjVec`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaObjVec_dotProduct_eq_costPfbaObj`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isIneqPrimalFeasible_pfba_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isIneqPrimalOptimal_pfba_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isCostPfbaOptimal_of_bddBelow`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.biomassUpperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.biomass_le_of_stoich_neg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaMaxBiomass_le_of_stoich_neg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaObj_bddBelow_of_stoich_neg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isCostPfbaOptimal_of_stoich_neg`.
- **Structural monotonicity**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaOptimal_biomass_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaOptimal_fluxCost_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsCostPfbaOptimal.le_of_upperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaOptVal_antitone_upperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaMaxBiomass_mono_upperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaMaxBiomass_mono_upperBound_of_stoich_neg`.
- **Appendix C.2 network & futile-cycle witness**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet_feasible_conservation`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet_feasible_diag`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet_pfbaOptimal_of_three_lt`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet_pfbaOptimal_of_lt_three`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet_knockout_zero`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleStoich`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleNet`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleMedium`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_pfbaLiteral_unboundedBelow`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleNet_optimal_exists`.

## Source correspondence (`main.tex`)

- Sec. 2 (`\label{sec:GEMs}`, `\label{eq:fbaobj}`–`\label{eq:fba2}`): `stoichFluxSum`,
  `pfbaObj`, `IsPfbaLiteralFeasible`, `IsPfbaFeasible`, `IsPfbaOptimal`, `pfbaMaxBiomass`,
  `zero_isPfbaFeasible`.
- Sec. 3.2 (`\label{sec:fba_c}`, `\label{eq:fbacobj}`): `costPfbaObj`,
  `pfbaObj_eq_costPfbaObj_one`, `IsCostPfbaOptimal`, `costPfbaOptVal`, `pfbaConstraintMatrix`,
  `pfbaRhs`, `pfbaObjVec`, `exists_isCostPfbaOptimal_of_bddBelow`,
  `exists_isCostPfbaOptimal_of_stoich_neg`, `costPfbaOptimal_biomass_mono`.
- Sec. 6.2 (`\label{sec:components}`): `IsPfbaFeasible.mono_upperBound`,
  `costPfbaOptVal_antitone_upperBound`, `pfbaMaxBiomass_mono_upperBound`.
- App. C.2 (`\label{app:metnet}`): `sampleMetNet_feasible_conservation`,
  `sampleMetNet_feasible_diag`, `sampleMetNet_pfbaOptimal_of_three_lt`,
  `sampleMetNet_pfbaOptimal_of_lt_three`, `sampleMetNet_knockout_zero`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Flux-balance sums and pFBA objective functionals -/

section FluxAndObjective
variable {M R : Type*} [Fintype R]

/-- Net stoichiometric flux rate `\sum_{r} a_{jr} x_r` for metabolite `j`. -/
def stoichFluxSum (net : MetabolicNetwork M R) (x : Option R → ℝ) (j : M) : ℝ :=
  ∑ r : Option R, net.stoich j r * x r

lemma stoichFluxSum_def (net : MetabolicNetwork M R) (x : Option R → ℝ) (j : M) :
    stoichFluxSum net x j = ∑ r : Option R, net.stoich j r * x r := rfl
@[simp, grind =] lemma stoichFluxSum_apply (net : MetabolicNetwork M R)
    (x : Option R → ℝ) (j : M) :
    stoichFluxSum net x j = ∑ r : Option R, net.stoich j r * x r := rfl

/-- Decomposition of `stoichFluxSum` into the biomass term and metabolic reaction sum. -/
lemma stoichFluxSum_eq_add (net : MetabolicNetwork M R) (x : Option R → ℝ) (j : M) :
    stoichFluxSum net x j =
      net.stoich j none * x none + ∑ i : R, net.stoich j (some i) * x (some i) := by
  rw [stoichFluxSum_apply, Fintype.sum_option]
lemma stoichFluxSum_zero (net : MetabolicNetwork M R) (j : M) :
    stoichFluxSum net 0 j = 0 := by simp
lemma stoichFluxSum_withTaxCost (net : MetabolicNetwork M R) (c : R → ℝ)
    (x : Option R → ℝ) (j : M) :
    stoichFluxSum (net.withTaxCost c) x j = stoichFluxSum net x j := by simp
lemma stoichFluxSum_withUpperBound (net : MetabolicNetwork M R) (u : R → ℝ)
    (x : Option R → ℝ) (j : M) :
    stoichFluxSum (net.withUpperBound u) x j = stoichFluxSum net x j := by simp

/-- Standard parsimonious FBA objective `\sum_{i \in R} x_i - \alpha x_0`. -/
def pfbaObj (alpha : ℝ) (x : Option R → ℝ) : ℝ :=
  (∑ i : R, x (some i)) - alpha * x none
lemma pfbaObj_def (alpha : ℝ) (x : Option R → ℝ) :
    pfbaObj alpha x = (∑ i : R, x (some i)) - alpha * x none := rfl
@[simp, grind =] lemma pfbaObj_apply (alpha : ℝ) (x : Option R → ℝ) :
    pfbaObj alpha x = (∑ i : R, x (some i)) - alpha * x none := rfl
lemma pfbaObj_zero (alpha : ℝ) : pfbaObj alpha (0 : Option R → ℝ) = 0 := by simp

/-- Cost-weighted parsimonious FBA objective `\sum_{i \in R} c_i x_i - \alpha x_0`. -/
def costPfbaObj (c : R → ℝ) (alpha : ℝ) (x : Option R → ℝ) : ℝ :=
  (∑ i : R, c i * x (some i)) - alpha * x none
lemma costPfbaObj_def (c : R → ℝ) (alpha : ℝ) (x : Option R → ℝ) :
    costPfbaObj c alpha x = (∑ i : R, c i * x (some i)) - alpha * x none := rfl
@[simp, grind =] lemma costPfbaObj_apply (c : R → ℝ) (alpha : ℝ) (x : Option R → ℝ) :
    costPfbaObj c alpha x = (∑ i : R, c i * x (some i)) - alpha * x none := rfl
lemma costPfbaObj_zero (c : R → ℝ) (alpha : ℝ) :
    costPfbaObj c alpha (0 : Option R → ℝ) = 0 := by simp

/-- Unweighted pFBA coincides with cost-weighted pFBA under uniform unit costs `c \equiv 1`. -/
theorem pfbaObj_eq_costPfbaObj_one (alpha : ℝ) (x : Option R → ℝ) :
    pfbaObj alpha x = costPfbaObj (fun _ ↦ 1) alpha x := by simp

end FluxAndObjective

/-! ### Literal vs. nonnegativity-guarded feasibility and optimality -/

section FeasibilityAndOptimality
variable {M R : Type*} [Fintype R]

/-- Literal pFBA constraints: `-S_j \le \sum_r a_{jr} x_r \le D_j` for all metabolites `j` and
`x_i \le U_i` for all metabolic reactions `i`, without explicit `0 \le x_r` constraints. -/
def IsPfbaLiteralFeasible (net : MetabolicNetwork M R) (med : MediumCondition M)
    (x : Option R → ℝ) : Prop :=
  (∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
    ∀ i, x (some i) ≤ net.upperBound i

lemma isPfbaLiteralFeasible_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (x : Option R → ℝ) :
    IsPfbaLiteralFeasible net med x =
      ((∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
        ∀ i, x (some i) ≤ net.upperBound i) := rfl

@[simp, grind =] lemma isPfbaLiteralFeasible_iff {net : MetabolicNetwork M R}
    {med : MediumCondition M} {x : Option R → ℝ} :
    IsPfbaLiteralFeasible net med x ↔
      (∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
        ∀ i, x (some i) ≤ net.upperBound i := Iff.rfl

/-- Lower uptake bound `-S_j \le \sum_r a_{jr} x_r` for a literally pFBA-feasible flux. -/
theorem IsPfbaLiteralFeasible.neg_supply_le {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaLiteralFeasible net med x) (j : M) :
    -med.supply j ≤ stoichFluxSum net x j := (hx.1 j).1

/-- Upper secretion bound `\sum_r a_{jr} x_r \le D_j` for a literally pFBA-feasible flux. -/
theorem IsPfbaLiteralFeasible.le_demand {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaLiteralFeasible net med x) (j : M) :
    stoichFluxSum net x j ≤ med.demand j := (hx.1 j).2

/-- Reaction upper bound `x_i \le U_i` for a literally pFBA-feasible flux. -/
theorem IsPfbaLiteralFeasible.le_upperBound {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaLiteralFeasible net med x) (i : R) :
    x (some i) ≤ net.upperBound i := hx.2 i

/-- Nonnegativity-guarded pFBA feasibility: literal steady-state and capacity bounds together
with `0 \le x_r` for every biomass and metabolic reaction `r`. -/
def IsPfbaFeasible (net : MetabolicNetwork M R) (med : MediumCondition M)
    (x : Option R → ℝ) : Prop :=
  IsPfbaLiteralFeasible net med x ∧ ∀ r : Option R, 0 ≤ x r

lemma isPfbaFeasible_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (x : Option R → ℝ) :
    IsPfbaFeasible net med x =
      (IsPfbaLiteralFeasible net med x ∧ ∀ r : Option R, 0 ≤ x r) := rfl

@[simp, grind =] lemma isPfbaFeasible_iff {net : MetabolicNetwork M R}
    {med : MediumCondition M} {x : Option R → ℝ} :
    IsPfbaFeasible net med x ↔
      IsPfbaLiteralFeasible net med x ∧ ∀ r : Option R, 0 ≤ x r := Iff.rfl

/-- Every pFBA-feasible flux vector satisfies `IsPfbaLiteralFeasible`. -/
theorem IsPfbaFeasible.isPfbaLiteralFeasible {net : MetabolicNetwork M R}
    {med : MediumCondition M} {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) :
    IsPfbaLiteralFeasible net med x := hx.1

/-- Every entry of a pFBA-feasible flux vector is nonnegative. -/
theorem IsPfbaFeasible.nonneg {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) (r : Option R) : 0 ≤ x r := hx.2 r

/-- Lower uptake bound `-S_j \le \sum_r a_{jr} x_r` for a pFBA-feasible flux. -/
theorem IsPfbaFeasible.neg_supply_le {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) (j : M) :
    -med.supply j ≤ stoichFluxSum net x j := hx.1.neg_supply_le j

/-- Upper secretion bound `\sum_r a_{jr} x_r \le D_j` for a pFBA-feasible flux. -/
theorem IsPfbaFeasible.le_demand {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) (j : M) :
    stoichFluxSum net x j ≤ med.demand j := hx.1.le_demand j

/-- Reaction upper bound `x_i \le U_i` for a pFBA-feasible flux. -/
theorem IsPfbaFeasible.le_upperBound {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) (i : R) :
    x (some i) ≤ net.upperBound i := hx.1.le_upperBound i

/-- Raising reaction flux upper bounds while preserving stoichiometry preserves `IsPfbaFeasible`. -/
theorem IsPfbaFeasible.mono_upperBound {net' net : MetabolicNetwork M R}
    {med : MediumCondition M} {x : Option R → ℝ} (hx : IsPfbaFeasible net' med x)
    (hstoich : net'.stoich = net.stoich) (hu : ∀ i, net'.upperBound i ≤ net.upperBound i) :
    IsPfbaFeasible net med x := by
  refine ⟨⟨fun j ↦ ?_, fun i ↦ (hx.le_upperBound i).trans (hu i)⟩, hx.nonneg⟩
  have hsum : stoichFluxSum net x j = stoichFluxSum net' x j := by
    simp [stoichFluxSum_apply, hstoich]
  rw [hsum]
  exact ⟨hx.neg_supply_le j, hx.le_demand j⟩

/-- Raising reaction flux upper bounds via `MetabolicNetwork.withUpperBound` preserves
`IsPfbaFeasible`. -/
theorem IsPfbaFeasible.mono_withUpperBound {net : MetabolicNetwork M R}
    {med : MediumCondition M} {u' u : R → ℝ} {x : Option R → ℝ}
    (hx : IsPfbaFeasible (net.withUpperBound u') med x) (hu : u' ≤ u) :
    IsPfbaFeasible (net.withUpperBound u) med x :=
  hx.mono_upperBound (by simp) fun i ↦ hu i

/-- The zero flux vector is pFBA-feasible whenever supply, demand, and upper bounds are
nonnegative. -/
theorem zero_isPfbaFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    (hS : ∀ j, 0 ≤ med.supply j) (hD : ∀ j, 0 ≤ med.demand j)
    (hU : ∀ i, 0 ≤ net.upperBound i) :
    IsPfbaFeasible net med (0 : Option R → ℝ) := by
  refine ⟨⟨fun j ↦ ?_, hU⟩, fun _ ↦ le_rfl⟩
  simp only [stoichFluxSum_zero]
  exact ⟨neg_nonpos.mpr (hS j), hD j⟩

/-- Cost-weighted pFBA optimality: `x` is pFBA-feasible and minimizes `costPfbaObj c alpha`. -/
def IsCostPfbaOptimal (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) (x : Option R → ℝ) : Prop :=
  IsPfbaFeasible net med x ∧
    ∀ x', IsPfbaFeasible net med x' → costPfbaObj c alpha x ≤ costPfbaObj c alpha x'

lemma isCostPfbaOptimal_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) (x : Option R → ℝ) :
    IsCostPfbaOptimal net med c alpha x =
      (IsPfbaFeasible net med x ∧
        ∀ x', IsPfbaFeasible net med x' → costPfbaObj c alpha x ≤ costPfbaObj c alpha x') := rfl

@[simp, grind =] lemma isCostPfbaOptimal_iff {net : MetabolicNetwork M R}
    {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ} {x : Option R → ℝ} :
    IsCostPfbaOptimal net med c alpha x ↔
      IsPfbaFeasible net med x ∧
        ∀ x', IsPfbaFeasible net med x' → costPfbaObj c alpha x ≤ costPfbaObj c alpha x' := Iff.rfl

/-- Every cost-weighted pFBA-optimal flux vector is pFBA-feasible. -/
theorem IsCostPfbaOptimal.isPfbaFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {x : Option R → ℝ} (hx : IsCostPfbaOptimal net med c alpha x) :
    IsPfbaFeasible net med x := hx.1

/-- Every cost-weighted pFBA-optimal flux vector attains at most the objective of any feasible
flux vector. -/
theorem IsCostPfbaOptimal.le_costPfbaObj {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {x x' : Option R → ℝ} (hx : IsCostPfbaOptimal net med c alpha x)
    (hx' : IsPfbaFeasible net med x') :
    costPfbaObj c alpha x ≤ costPfbaObj c alpha x' := hx.2 x' hx'

/-- Unweighted pFBA optimality (`c \equiv 1`). -/
def IsPfbaOptimal (net : MetabolicNetwork M R) (med : MediumCondition M)
    (alpha : ℝ) (x : Option R → ℝ) : Prop :=
  IsCostPfbaOptimal net med (fun _ ↦ 1) alpha x

lemma isPfbaOptimal_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (alpha : ℝ) (x : Option R → ℝ) :
    IsPfbaOptimal net med alpha x = IsCostPfbaOptimal net med (fun _ ↦ 1) alpha x := rfl

lemma isPfbaOptimal_iff_isCostPfbaOptimal {net : MetabolicNetwork M R}
    {med : MediumCondition M} {alpha : ℝ} {x : Option R → ℝ} :
    IsPfbaOptimal net med alpha x ↔ IsCostPfbaOptimal net med (fun _ ↦ 1) alpha x := Iff.rfl

@[simp, grind =] lemma isPfbaOptimal_iff {net : MetabolicNetwork M R}
    {med : MediumCondition M} {alpha : ℝ} {x : Option R → ℝ} :
    IsPfbaOptimal net med alpha x ↔
      IsPfbaFeasible net med x ∧
        ∀ x', IsPfbaFeasible net med x' → pfbaObj alpha x ≤ pfbaObj alpha x' := by
  simp only [isPfbaOptimal_iff_isCostPfbaOptimal, isCostPfbaOptimal_iff, pfbaObj_eq_costPfbaObj_one]

/-- Every unweighted pFBA-optimal flux vector is cost-weighted pFBA-optimal for `c \equiv 1`. -/
theorem IsPfbaOptimal.to_isCostPfbaOptimal {net : MetabolicNetwork M R} {med : MediumCondition M}
    {alpha : ℝ} {x : Option R → ℝ} (hx : IsPfbaOptimal net med alpha x) :
    IsCostPfbaOptimal net med (fun _ ↦ 1) alpha x := hx

/-- Every unweighted pFBA-optimal flux vector is pFBA-feasible. -/
theorem IsPfbaOptimal.isPfbaFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    {alpha : ℝ} {x : Option R → ℝ} (hx : IsPfbaOptimal net med alpha x) :
    IsPfbaFeasible net med x := hx.1

/-- Every unweighted pFBA-optimal flux vector minimizes `pfbaObj alpha` over feasible fluxes. -/
theorem IsPfbaOptimal.le_pfbaObj {net : MetabolicNetwork M R} {med : MediumCondition M}
    {alpha : ℝ} {x x' : Option R → ℝ} (hx : IsPfbaOptimal net med alpha x)
    (hx' : IsPfbaFeasible net med x') :
    pfbaObj alpha x ≤ pfbaObj alpha x' := (isPfbaOptimal_iff.mp hx).2 x' hx'

/-- Infimal cost-weighted pFBA objective value over all pFBA-feasible flux vectors. -/
noncomputable def costPfbaOptVal (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) : ℝ :=
  sInf ((costPfbaObj c alpha) '' {x | IsPfbaFeasible net med x})

lemma costPfbaOptVal_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) :
    costPfbaOptVal net med c alpha =
      sInf ((costPfbaObj c alpha) '' {x | IsPfbaFeasible net med x}) := rfl

/-- Any cost-weighted pFBA-optimal flux vector attains `costPfbaOptVal`. -/
theorem IsCostPfbaOptimal.eq_costPfbaOptVal {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {x : Option R → ℝ} (hx : IsCostPfbaOptimal net med c alpha x) :
    costPfbaObj c alpha x = costPfbaOptVal net med c alpha :=
  (show IsLeast ((costPfbaObj c alpha) '' {x' | IsPfbaFeasible net med x'})
      (costPfbaObj c alpha x) from
    ⟨⟨x, hx.isPfbaFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.le_costPfbaObj hx'⟩).csInf_eq.symm

/-- Any unweighted pFBA-optimal flux vector attains `costPfbaOptVal` with unit costs. -/
theorem IsPfbaOptimal.optVal_eq {net : MetabolicNetwork M R} {med : MediumCondition M}
    {alpha : ℝ} {x : Option R → ℝ} (hx : IsPfbaOptimal net med alpha x) :
    pfbaObj alpha x = costPfbaOptVal net med (fun _ ↦ 1) alpha := by
  rw [pfbaObj_eq_costPfbaObj_one]
  exact hx.to_isCostPfbaOptimal.eq_costPfbaOptVal

/-- When the cost-weighted pFBA objective image is bounded below, `costPfbaOptVal` is at most
the objective value of any pFBA-feasible flux vector. -/
theorem costPfbaOptVal_le_of_isPfbaFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ}
    (hbdd : BddBelow ((costPfbaObj c alpha) '' {x | IsPfbaFeasible net med x}))
    {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) :
    costPfbaOptVal net med c alpha ≤ costPfbaObj c alpha x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- When the pFBA-feasible set is nonempty and `b` is a lower bound on all feasible objectives,
`b \le costPfbaOptVal`. -/
theorem le_costPfbaOptVal {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha b : ℝ} (hfeas : ∃ x, IsPfbaFeasible net med x)
    (hle : ∀ x, IsPfbaFeasible net med x → b ≤ costPfbaObj c alpha x) :
    b ≤ costPfbaOptVal net med c alpha := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  exact le_csInf ⟨costPfbaObj c alpha x₀, x₀, hx₀, rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)

/-- Supremal achievable biomass flux `x none` over all pFBA-feasible flux vectors. -/
noncomputable def pfbaMaxBiomass (net : MetabolicNetwork M R) (med : MediumCondition M) : ℝ :=
  sSup ((fun x ↦ x none) '' {x | IsPfbaFeasible net med x})

lemma pfbaMaxBiomass_def (net : MetabolicNetwork M R) (med : MediumCondition M) :
    pfbaMaxBiomass net med = sSup ((fun x ↦ x none) '' {x | IsPfbaFeasible net med x}) := rfl

/-- When feasible biomass fluxes are bounded above, every pFBA-feasible flux satisfies
`x none \le pfbaMaxBiomass`. -/
theorem le_pfbaMaxBiomass_of_isPfbaFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    (hbdd : BddAbove ((fun x ↦ x none) '' {x | IsPfbaFeasible net med x}))
    {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) :
    x none ≤ pfbaMaxBiomass net med :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- When the pFBA-feasible set is nonempty and every feasible biomass flux is at most `b`,
`pfbaMaxBiomass \le b`. -/
theorem pfbaMaxBiomass_le {net : MetabolicNetwork M R} {med : MediumCondition M} {b : ℝ}
    (hfeas : ∃ x, IsPfbaFeasible net med x)
    (hle : ∀ x, IsPfbaFeasible net med x → x none ≤ b) :
    pfbaMaxBiomass net med ≤ b := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  exact csSup_le ⟨x₀ none, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)

end FeasibilityAndOptimality

/-! ### Unconditional strong LP duality bridge -/

section LPDualityBridge

/-- Inequality-form LP constraint matrix `A` for pFBA, encoding `-S_j \le A_j x`,
`-D_j \le -A_j x`, and `-U_i \le -x_i`. -/
noncomputable def pfbaConstraintMatrix {M R : Type*} (net : MetabolicNetwork M R) :
    Matrix ((M ⊕ M) ⊕ R) (Option R) ℝ :=
  let decR := Classical.decEq R
  Matrix.of fun row col ↦
    match row, col with
    | .inl (.inl j), r => net.stoich j r
    | .inl (.inr j), r => -net.stoich j r
    | .inr _, none => 0
    | .inr i, some i' => @ite ℝ (i = i') (decR i i') (-1) 0

lemma pfbaConstraintMatrix_def {M R : Type*} (net : MetabolicNetwork M R) :
    pfbaConstraintMatrix net =
      let decR := Classical.decEq R
      Matrix.of fun row col ↦
        match row, col with
        | .inl (.inl j), r => net.stoich j r
        | .inl (.inr j), r => -net.stoich j r
        | .inr _, none => 0
        | .inr i, some i' => @ite ℝ (i = i') (decR i i') (-1) 0 := rfl
@[simp, grind =] lemma pfbaConstraintMatrix_inl_inl {M R : Type*} (net : MetabolicNetwork M R)
    (j : M) (r : Option R) :
    pfbaConstraintMatrix net (.inl (.inl j)) r = net.stoich j r := rfl
@[simp, grind =] lemma pfbaConstraintMatrix_inl_inr {M R : Type*} (net : MetabolicNetwork M R)
    (j : M) (r : Option R) :
    pfbaConstraintMatrix net (.inl (.inr j)) r = -net.stoich j r := rfl
@[simp, grind =] lemma pfbaConstraintMatrix_inr_none {M R : Type*} (net : MetabolicNetwork M R)
    (i : R) :
    pfbaConstraintMatrix net (.inr i) none = 0 := rfl
@[simp, grind =] lemma pfbaConstraintMatrix_inr_some {M R : Type*} [DecidableEq R]
    (net : MetabolicNetwork M R) (i i' : R) :
    pfbaConstraintMatrix net (.inr i) (some i') = if i = i' then -1 else 0 := by
  dsimp [pfbaConstraintMatrix_def]
  split_ifs <;> rfl

/-- Inequality-form LP right-hand side `b` for pFBA: `-S_j`, `-D_j`, and `-U_i`. -/
def pfbaRhs {M R : Type*} (net : MetabolicNetwork M R) (med : MediumCondition M) :
    (M ⊕ M) ⊕ R → ℝ
  | .inl (.inl j) => -med.supply j
  | .inl (.inr j) => -med.demand j
  | .inr i => -net.upperBound i
lemma pfbaRhs_def {M R : Type*} (net : MetabolicNetwork M R) (med : MediumCondition M) :
    pfbaRhs net med = fun row ↦
      match row with
      | .inl (.inl j) => -med.supply j
      | .inl (.inr j) => -med.demand j
      | .inr i => -net.upperBound i := rfl
@[simp, grind =] lemma pfbaRhs_inl_inl {M R : Type*} (net : MetabolicNetwork M R)
    (med : MediumCondition M) (j : M) :
    pfbaRhs net med (.inl (.inl j)) = -med.supply j := rfl
@[simp, grind =] lemma pfbaRhs_inl_inr {M R : Type*} (net : MetabolicNetwork M R)
    (med : MediumCondition M) (j : M) :
    pfbaRhs net med (.inl (.inr j)) = -med.demand j := rfl
@[simp, grind =] lemma pfbaRhs_inr {M R : Type*} (net : MetabolicNetwork M R)
    (med : MediumCondition M) (i : R) :
    pfbaRhs net med (.inr i) = -net.upperBound i := rfl

/-- Inequality-form LP cost vector for cost-weighted pFBA: `none ↦ -alpha`, `some i ↦ c i`. -/
def pfbaObjVec {R : Type*} (c : R → ℝ) (alpha : ℝ) : Option R → ℝ
  | none => -alpha
  | some i => c i
lemma pfbaObjVec_def {R : Type*} (c : R → ℝ) (alpha : ℝ) :
    pfbaObjVec c alpha = fun r ↦ match r with | none => -alpha | some i => c i := rfl
@[simp, grind =] lemma pfbaObjVec_none {R : Type*} (c : R → ℝ) (alpha : ℝ) :
    pfbaObjVec c alpha none = -alpha := rfl
@[simp, grind =] lemma pfbaObjVec_some {R : Type*} (c : R → ℝ) (alpha : ℝ) (i : R) :
    pfbaObjVec c alpha (some i) = c i := rfl

section
variable {M R : Type*} [Fintype R]

/-- The LP inner product `pfbaObjVec c alpha ⬝ᵥ x` equals `costPfbaObj c alpha x`. -/
theorem pfbaObjVec_dotProduct_eq_costPfbaObj (c : R → ℝ) (alpha : ℝ) (x : Option R → ℝ) :
    pfbaObjVec c alpha ⬝ᵥ x = costPfbaObj c alpha x := by
  rw [dotProduct, Fintype.sum_option, pfbaObjVec_none]
  simp only [pfbaObjVec_some, costPfbaObj_apply]
  ring

@[simp] lemma pfbaConstraintMatrix_mulVec_inl_inl (net : MetabolicNetwork M R)
    (x : Option R → ℝ) (j : M) :
    (pfbaConstraintMatrix net *ᵥ x) (.inl (.inl j)) = stoichFluxSum net x j := by
  simp [Matrix.mulVec, dotProduct, stoichFluxSum_apply]

@[simp] lemma pfbaConstraintMatrix_mulVec_inl_inr (net : MetabolicNetwork M R)
    (x : Option R → ℝ) (j : M) :
    (pfbaConstraintMatrix net *ᵥ x) (.inl (.inr j)) = -stoichFluxSum net x j := by
  simp [Matrix.mulVec, dotProduct, stoichFluxSum_apply, Finset.sum_neg_distrib]

@[simp] lemma pfbaConstraintMatrix_mulVec_inr (net : MetabolicNetwork M R)
    (x : Option R → ℝ) (i : R) :
    (pfbaConstraintMatrix net *ᵥ x) (.inr i) = -x (some i) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option]

/-- Inequality-form LP primal feasibility for `(pfbaConstraintMatrix net, pfbaRhs net med)` is
equivalent to `IsPfbaFeasible net med`. -/
theorem isIneqPrimalFeasible_pfba_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {x : Option R → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (pfbaConstraintMatrix net) (pfbaRhs net med) x ↔
      IsPfbaFeasible net med x := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isPfbaFeasible_iff, isPfbaLiteralFeasible_iff]
  simp only [Sum.forall, pfbaRhs_inl_inl, pfbaRhs_inl_inr, pfbaRhs_inr,
    pfbaConstraintMatrix_mulVec_inl_inl, pfbaConstraintMatrix_mulVec_inl_inr,
    pfbaConstraintMatrix_mulVec_inr, neg_le_neg_iff]
  constructor
  · rintro ⟨⟨⟨hS, hD⟩, hU⟩, hx⟩
    exact ⟨⟨fun j ↦ ⟨hS j, hD j⟩, hU⟩, hx⟩
  · rintro ⟨⟨hSD, hU⟩, hx⟩
    exact ⟨⟨⟨fun j ↦ (hSD j).1, fun j ↦ (hSD j).2⟩, hU⟩, hx⟩

/-- Inequality-form LP primal optimality for `(pfbaConstraintMatrix net, pfbaRhs net med,
pfbaObjVec c alpha)` is equivalent to `IsCostPfbaOptimal net med c alpha`. -/
theorem isIneqPrimalOptimal_pfba_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {x : Option R → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal (pfbaConstraintMatrix net) (pfbaRhs net med)
        (pfbaObjVec c alpha) x ↔
      IsCostPfbaOptimal net med c alpha x := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff, isCostPfbaOptimal_iff,
    isIneqPrimalFeasible_pfba_iff]
  refine and_congr Iff.rfl (forall_congr' fun x' ↦ ?_)
  simp only [isIneqPrimalFeasible_pfba_iff, pfbaObjVec_dotProduct_eq_costPfbaObj]

/-- Strong LP duality for cost-weighted pFBA from primal feasibility and boundedness below: both
primal and dual optima exist with zero duality gap. -/
theorem exists_isCostPfbaOptimal_of_bddBelow [Fintype M]
    {net : MetabolicNetwork M R} {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ}
    (hfeas : ∃ x, IsPfbaFeasible net med x)
    (hbdd : BddBelow ((costPfbaObj c alpha) '' {x | IsPfbaFeasible net med x})) :
    ∃ x y, IsCostPfbaOptimal net med c alpha x ∧
      LinearProgramming.IsIneqDualOptimal (pfbaConstraintMatrix net) (pfbaRhs net med)
        (pfbaObjVec c alpha) y ∧
      costPfbaObj c alpha x = pfbaRhs net med ⬝ᵥ y := by
  have hfeas' : ∃ x, LinearProgramming.IsIneqPrimalFeasible
      (pfbaConstraintMatrix net) (pfbaRhs net med) x :=
    let ⟨x, hx⟩ := hfeas
    ⟨x, isIneqPrimalFeasible_pfba_iff.mpr hx⟩
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : BddBelow (((pfbaObjVec c alpha) ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible (pfbaConstraintMatrix net)
        (pfbaRhs net med) x}) :=
    ⟨δ, by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [pfbaObjVec_dotProduct_eq_costPfbaObj]
      exact hδ ⟨x, isIneqPrimalFeasible_pfba_iff.mp hx, rfl⟩⟩
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas' hbdd'
  rw [pfbaObjVec_dotProduct_eq_costPfbaObj] at hEq
  exact ⟨x, y, isIneqPrimalOptimal_pfba_iff.mp hx, hy, hEq⟩

/-- Explicit upper bound on biomass flux `x none` implied by metabolite `j₀` when
`net.stoich j₀ none < 0`. -/
noncomputable def biomassUpperBound (net : MetabolicNetwork M R) (med : MediumCondition M)
    (j₀ : M) : ℝ :=
  (med.supply j₀ + ∑ i : R, max (net.stoich j₀ (some i)) 0 * net.upperBound i) /
    (-net.stoich j₀ none)

lemma biomassUpperBound_def (net : MetabolicNetwork M R) (med : MediumCondition M) (j₀ : M) :
    biomassUpperBound net med j₀ =
      (med.supply j₀ + ∑ i : R, max (net.stoich j₀ (some i)) 0 * net.upperBound i) /
        (-net.stoich j₀ none) := rfl

/-- Whenever metabolite `j₀` is consumed by biomass (`net.stoich j₀ none < 0`), every
pFBA-feasible flux vector satisfies `x none \le biomassUpperBound net med j₀`. -/
theorem biomass_le_of_stoich_neg {net : MetabolicNetwork M R} {med : MediumCondition M}
    {j₀ : M} (hneg : net.stoich j₀ none < 0) {x : Option R → ℝ}
    (hx : IsPfbaFeasible net med x) :
    x none ≤ biomassUpperBound net med j₀ := by
  have hpos : 0 < -net.stoich j₀ none := neg_pos.mpr hneg
  have hsup := hx.neg_supply_le j₀
  rw [stoichFluxSum_eq_add] at hsup
  have hsum : ∑ i : R, net.stoich j₀ (some i) * x (some i) ≤
      ∑ i : R, max (net.stoich j₀ (some i)) 0 * net.upperBound i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx.nonneg (some i))).trans
      (mul_le_mul_of_nonneg_left (hx.le_upperBound i) (le_max_right _ _))
  rw [biomassUpperBound_def, le_div_iff₀ hpos]
  linarith

/-- Whenever a network is pFBA-feasible and biomass consumes metabolite `j₀`, `pfbaMaxBiomass`
is bounded above by `biomassUpperBound net med j₀`. -/
theorem pfbaMaxBiomass_le_of_stoich_neg {net : MetabolicNetwork M R} {med : MediumCondition M}
    {j₀ : M} (hfeas : ∃ x, IsPfbaFeasible net med x) (hneg : net.stoich j₀ none < 0) :
    pfbaMaxBiomass net med ≤ biomassUpperBound net med j₀ :=
  pfbaMaxBiomass_le hfeas fun _ hx ↦ biomass_le_of_stoich_neg hneg hx

/-- When reaction costs and `alpha` are nonnegative and biomass consumes some metabolite `j₀`,
the cost-weighted pFBA objective image is bounded below on pFBA-feasible fluxes. -/
theorem costPfbaObj_bddBelow_of_stoich_neg {net : MetabolicNetwork M R}
    {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ}
    (hc : ∀ i, 0 ≤ c i) (halpha : 0 ≤ alpha) (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    BddBelow ((costPfbaObj c alpha) '' {x | IsPfbaFeasible net med x}) := by
  obtain ⟨j₀, hj₀⟩ := hneg
  refine ⟨-alpha * biomassUpperBound net med j₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hcost : 0 ≤ ∑ i : R, c i * x (some i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hx.nonneg (some i))
  have hbio : x none ≤ biomassUpperBound net med j₀ := biomass_le_of_stoich_neg hj₀ hx
  rw [costPfbaObj_apply]
  nlinarith

/-- Unconditional existence of primal and dual cost-weighted pFBA optima whenever the problem is
pFBA-feasible, costs and `alpha` are nonnegative, and biomass consumes at least one metabolite. -/
theorem exists_isCostPfbaOptimal_of_stoich_neg [Fintype M]
    {net : MetabolicNetwork M R} {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ}
    (hfeas : ∃ x, IsPfbaFeasible net med x) (hc : ∀ i, 0 ≤ c i) (halpha : 0 ≤ alpha)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    ∃ x y, IsCostPfbaOptimal net med c alpha x ∧
      LinearProgramming.IsIneqDualOptimal (pfbaConstraintMatrix net) (pfbaRhs net med)
        (pfbaObjVec c alpha) y ∧
      costPfbaObj c alpha x = pfbaRhs net med ⬝ᵥ y :=
  exists_isCostPfbaOptimal_of_bddBelow hfeas (costPfbaObj_bddBelow_of_stoich_neg hc halpha hneg)

end

end LPDualityBridge

/-! ### Structural monotonicity theorems -/

section StructuralMonotonicity
variable {M R : Type*} [Fintype R]

/-- Increasing the biomass trade-off parameter `\alpha_1 < \alpha_2` cannot decrease the optimal
biomass flux. -/
theorem costPfbaOptimal_biomass_mono {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha₁ alpha₂ : ℝ} {x₁ x₂ : Option R → ℝ}
    (hx₁ : IsCostPfbaOptimal net med c alpha₁ x₁)
    (hx₂ : IsCostPfbaOptimal net med c alpha₂ x₂) (halpha : alpha₁ < alpha₂) :
    x₁ none ≤ x₂ none := by
  have h1 := hx₁.le_costPfbaObj hx₂.isPfbaFeasible
  have h2 := hx₂.le_costPfbaObj hx₁.isPfbaFeasible
  simp only [costPfbaObj_apply] at h1 h2
  nlinarith

/-- Increasing the biomass trade-off parameter `\alpha_1 < \alpha_2` with `0 \le \alpha_1` cannot
decrease the optimal total reaction cost `\sum_i c_i x_i`. -/
theorem costPfbaOptimal_fluxCost_mono {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha₁ alpha₂ : ℝ} {x₁ x₂ : Option R → ℝ}
    (hx₁ : IsCostPfbaOptimal net med c alpha₁ x₁)
    (hx₂ : IsCostPfbaOptimal net med c alpha₂ x₂) (halpha : alpha₁ < alpha₂)
    (halpha₁ : 0 ≤ alpha₁) :
    (∑ i : R, c i * x₁ (some i)) ≤ ∑ i : R, c i * x₂ (some i) := by
  have hbio := costPfbaOptimal_biomass_mono hx₁ hx₂ halpha
  have h1 := hx₁.le_costPfbaObj hx₂.isPfbaFeasible
  simp only [costPfbaObj_apply] at h1
  nlinarith

/-- Tightening reaction upper bounds (with fixed stoichiometry) cannot decrease the optimal
cost-weighted pFBA objective value. -/
theorem IsCostPfbaOptimal.le_of_upperBound {net' net : MetabolicNetwork M R}
    {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ} {x x' : Option R → ℝ}
    (hstoich : net'.stoich = net.stoich) (hu : ∀ i, net'.upperBound i ≤ net.upperBound i)
    (hx : IsCostPfbaOptimal net med c alpha x)
    (hx' : IsCostPfbaOptimal net' med c alpha x') :
    costPfbaObj c alpha x ≤ costPfbaObj c alpha x' :=
  hx.le_costPfbaObj (hx'.isPfbaFeasible.mono_upperBound hstoich hu)

/-- `costPfbaOptVal` is antitone with respect to reaction upper bounds when the tightened network
is feasible and the relaxed objective is bounded below. -/
theorem costPfbaOptVal_antitone_upperBound {net' net : MetabolicNetwork M R}
    {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ}
    (hstoich : net'.stoich = net.stoich) (hu : ∀ i, net'.upperBound i ≤ net.upperBound i)
    (hfeas' : ∃ x', IsPfbaFeasible net' med x')
    (hbdd : BddBelow ((costPfbaObj c alpha) '' {x | IsPfbaFeasible net med x})) :
    costPfbaOptVal net med c alpha ≤ costPfbaOptVal net' med c alpha := by
  obtain ⟨x', hx'⟩ := hfeas'
  exact csInf_le_csInf hbdd ⟨costPfbaObj c alpha x', x', hx', rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.mono_upperBound hstoich hu, rfl⟩)

/-- `pfbaMaxBiomass` is monotone with respect to reaction upper bounds when the tightened network
is feasible and the relaxed biomass image is bounded above. -/
theorem pfbaMaxBiomass_mono_upperBound {net' net : MetabolicNetwork M R}
    {med : MediumCondition M}
    (hstoich : net'.stoich = net.stoich) (hu : ∀ i, net'.upperBound i ≤ net.upperBound i)
    (hfeas' : ∃ x', IsPfbaFeasible net' med x')
    (hbdd : BddAbove ((fun x ↦ x none) '' {x | IsPfbaFeasible net med x})) :
    pfbaMaxBiomass net' med ≤ pfbaMaxBiomass net med := by
  obtain ⟨x', hx'⟩ := hfeas'
  exact csSup_le_csSup hbdd ⟨x' none, x', hx', rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.mono_upperBound hstoich hu, rfl⟩)

/-- `pfbaMaxBiomass` is monotone with respect to reaction upper bounds whenever the relaxed
network has a metabolite consumed by biomass (`\exists j_0, net.stoich j_0 none < 0`). -/
theorem pfbaMaxBiomass_mono_upperBound_of_stoich_neg {net' net : MetabolicNetwork M R}
    {med : MediumCondition M}
    (hstoich : net'.stoich = net.stoich) (hu : ∀ i, net'.upperBound i ≤ net.upperBound i)
    (hfeas' : ∃ x', IsPfbaFeasible net' med x')
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    pfbaMaxBiomass net' med ≤ pfbaMaxBiomass net med := by
  obtain ⟨j₀, hj₀⟩ := hneg
  exact pfbaMaxBiomass_mono_upperBound hstoich hu hfeas'
    ⟨biomassUpperBound net med j₀, by rintro _ ⟨x, hx, rfl⟩; exact biomass_le_of_stoich_neg hj₀ hx⟩

/-- Disabling any subset of reactions via `boolVec yHat` cannot increase `pfbaMaxBiomass`
(preprocessing upper bound property). -/
theorem pfbaMaxBiomass_boolVec_le {net : MetabolicNetwork M R} {med : MediumCondition M}
    (yHat : R → Bool) (hU : ∀ i, 0 ≤ net.upperBound i)
    (hfeas : ∃ x, IsPfbaFeasible
      (net.withUpperBound fun i ↦ boolVec yHat i * net.upperBound i) med x)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    pfbaMaxBiomass (net.withUpperBound fun i ↦ boolVec yHat i * net.upperBound i) med ≤
      pfbaMaxBiomass net med :=
  pfbaMaxBiomass_mono_upperBound_of_stoich_neg (by simp)
    (fun i ↦ by simpa using mul_le_of_le_one_left (hU i) (boolVec_le_one yHat i)) hfeas hneg

end StructuralMonotonicity

/-! ### Appendix C.2 seven-metabolite network (`sampleMetNet`) analysis -/

section SampleMetNet

private lemma sampleMetNet_stoichFluxSum (U₁ U₂ U₃ : ℝ) (x : Option (Fin 3) → ℝ) (j : Fin 7) :
    stoichFluxSum (sampleMetNet U₁ U₂ U₃) x j =
      ![-x (some 0), -x (some 0), x (some 0) - x (some 1), x (some 0) - x (some 2),
        x (some 1) - x (some 2), x (some 1) - x none, x (some 2) - x none] j := by
  fin_cases j <;>
    simp [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_three] <;> ring

/-- Every pFBA-feasible flux vector on `sampleMetNet` equalizes the three metabolic reactions
`R1`, `R2`, `R3` and bounds biomass by the shared reaction flux and medium/capacity bottleneck. -/
theorem sampleMetNet_feasible_conservation
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha : ℝ} {x : Option (Fin 3) → ℝ}
    (hx : IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) x) :
    x (some 1) = x (some 0) ∧ x (some 2) = x (some 0) ∧
      x none ≤ x (some 0) ∧ x (some 0) ≤ min (min S_A S_B) (min U₁ (min U₂ U₃)) := by
  have hS0 := hx.neg_supply_le 0
  have hS1 := hx.neg_supply_le 1
  have hS2 := hx.neg_supply_le 2
  have hD2 := hx.le_demand 2
  have hS3 := hx.neg_supply_le 3
  have hD3 := hx.le_demand 3
  have hS5 := hx.neg_supply_le 5
  have hU0 := hx.le_upperBound 0
  have hU1 := hx.le_upperBound 1
  have hU2 := hx.le_upperBound 2
  simp only [sampleMetNet_stoichFluxSum, sampleMetNetMedium_supply, sampleMetNetMedium_demand,
    sampleMetNet_upperBound, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hS0 hS1 hS2 hD2 hS3 hD3 hS5 hU0 hU1 hU2
  have hx1 : x (some 1) = x (some 0) := by linarith
  have hx2 : x (some 2) = x (some 0) := by linarith
  refine ⟨hx1, hx2, by linarith, ?_⟩
  simp only [le_min_iff]
  exact ⟨⟨by linarith, by linarith⟩, hU0, by linarith, by linarith⟩

/-- Any uniform flux `v` within `[0, min (min S_A S_B) (min U₁ (min U₂ U₃))]` is pFBA-feasible
on `sampleMetNet` whenever `0 \le D_F` and `0 \le D_G`. -/
theorem sampleMetNet_feasible_diag
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha v : ℝ}
    (hv0 : 0 ≤ v) (hvM : v ≤ min (min S_A S_B) (min U₁ (min U₂ U₃)))
    (hDF : 0 ≤ D_F) (hDG : 0 ≤ D_G) :
    IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) (fun _ ↦ v) := by
  simp only [le_min_iff] at hvM
  refine ⟨⟨?_, ?_⟩, fun _ ↦ hv0⟩
  · simp only [sampleMetNet_stoichFluxSum, sampleMetNetMedium_supply, sampleMetNetMedium_demand,
      Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      sub_self, and_true]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [sampleMetNet_upperBound, Fin.forall_fin_succ, Fin.forall_fin_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
    exact ⟨hvM.2.1, hvM.2.2.1, hvM.2.2.2⟩

/-- When `3 < alpha` and all medium/capacity bounds are nonnegative, the uniform bottleneck flux
`M = min (min S_A S_B) (min U₁ (min U₂ U₃))` is pFBA-optimal on `sampleMetNet`, and every
pFBA-optimal flux vector achieves exact biomass `x none = M`. -/
theorem sampleMetNet_pfbaOptimal_of_three_lt
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha : ℝ}
    (halpha : 3 < alpha) (hDF : 0 ≤ D_F) (hDG : 0 ≤ D_G)
    (hM : 0 ≤ min (min S_A S_B) (min U₁ (min U₂ U₃))) :
    IsPfbaOptimal (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) alpha
      (fun _ ↦ min (min S_A S_B) (min U₁ (min U₂ U₃))) ∧
      ∀ x, IsPfbaOptimal (sampleMetNet U₁ U₂ U₃)
        (sampleMetNetMedium S_A S_B D_F D_G g alpha) alpha x →
        x none = min (min S_A S_B) (min U₁ (min U₂ U₃)) := by
  set M := min (min S_A S_B) (min U₁ (min U₂ U₃))
  have hfeasM : IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) (fun _ ↦ M) :=
    sampleMetNet_feasible_diag hM le_rfl hDF hDG
  have hoptM : IsPfbaOptimal (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) alpha (fun _ ↦ M) := by
    refine isPfbaOptimal_iff.mpr ⟨hfeasM, fun x hx ↦ ?_⟩
    obtain ⟨hx1, hx2, hbx, hxM⟩ := sampleMetNet_feasible_conservation hx
    rw [pfbaObj_apply, pfbaObj_apply, Fin.sum_univ_three, Fin.sum_univ_three, hx1, hx2]
    nlinarith
  refine ⟨hoptM, fun x hx ↦ ?_⟩
  obtain ⟨hx1, hx2, hbx, hxM⟩ := sampleMetNet_feasible_conservation hx.isPfbaFeasible
  have hle := hx.le_pfbaObj hfeasM
  rw [pfbaObj_apply, pfbaObj_apply, Fin.sum_univ_three, Fin.sum_univ_three, hx1, hx2] at hle
  nlinarith

/-- Whenever `alpha < 3`, every pFBA-optimal flux vector on `sampleMetNet` produces zero biomass. -/
theorem sampleMetNet_pfbaOptimal_biomass_eq_zero_of_lt_three
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha : ℝ} {x : Option (Fin 3) → ℝ}
    (halpha : alpha < 3)
    (hx : IsPfbaOptimal (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) alpha x) :
    x none = 0 := by
  have hxf := hx.isPfbaFeasible
  obtain ⟨hx1, hx2, hbx, hxM⟩ := sampleMetNet_feasible_conservation hxf
  have hS0 := hxf.neg_supply_le 0
  have hS1 := hxf.neg_supply_le 1
  have hD5 := hxf.le_demand 5
  have hD6 := hxf.le_demand 6
  have hU0 := hxf.le_upperBound 0
  have hU1 := hxf.le_upperBound 1
  have hU2 := hxf.le_upperBound 2
  simp only [sampleMetNet_stoichFluxSum, sampleMetNetMedium_supply, sampleMetNetMedium_demand,
    sampleMetNet_upperBound, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hS0 hS1 hD5 hD6 hU0 hU1 hU2
  have h0b := hxf.nonneg none
  have h00 := hxf.nonneg (some 0)
  have hfeas0 : IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) 0 := by
    refine zero_isPfbaFeasible ?_ ?_ ?_
    · simp only [sampleMetNetMedium_supply, Fin.forall_fin_succ, Fin.forall_fin_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, le_refl, and_true]
      exact ⟨by linarith, by linarith⟩
    · simp only [sampleMetNetMedium_demand, Fin.forall_fin_succ, Fin.forall_fin_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, le_refl, true_and, and_true]
      exact ⟨by linarith, by linarith⟩
    · simp only [sampleMetNet_upperBound, Fin.forall_fin_succ, Fin.forall_fin_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hle := hx.le_pfbaObj hfeas0
  rw [pfbaObj_apply, pfbaObj_zero, Fin.sum_univ_three, hx1, hx2] at hle
  nlinarith

/-- When `alpha < 3` and all medium/capacity bounds are nonnegative, the zero flux vector is
pFBA-optimal on `sampleMetNet`, and every pFBA-optimal flux produces zero biomass. -/
theorem sampleMetNet_pfbaOptimal_of_lt_three
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha : ℝ}
    (halpha : alpha < 3) (hDF : 0 ≤ D_F) (hDG : 0 ≤ D_G)
    (hM : 0 ≤ min (min S_A S_B) (min U₁ (min U₂ U₃))) :
    IsPfbaOptimal (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) alpha 0 ∧
      ∀ x, IsPfbaOptimal (sampleMetNet U₁ U₂ U₃)
        (sampleMetNetMedium S_A S_B D_F D_G g alpha) alpha x →
        x none = 0 := by
  have hfeas0 : IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) 0 :=
    sampleMetNet_feasible_diag (g := g) (alpha := alpha) le_rfl hM hDF hDG
  refine ⟨isPfbaOptimal_iff.mpr ⟨hfeas0, fun x hx ↦ ?_⟩,
    fun x hx ↦ sampleMetNet_pfbaOptimal_biomass_eq_zero_of_lt_three halpha hx⟩
  obtain ⟨hx1, hx2, hbx, _⟩ := sampleMetNet_feasible_conservation hx
  have h0b := hx.nonneg none
  rw [pfbaObj_zero, pfbaObj_apply, Fin.sum_univ_three, hx1, hx2]
  nlinarith

/-- Knocking out any one of the three metabolic reactions (`U₁ = 0`, `U₂ = 0`, or `U₃ = 0`)
forces zero biomass flux for every pFBA-feasible flux vector on `sampleMetNet`. -/
theorem sampleMetNet_knockout_zero
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha : ℝ} {x : Option (Fin 3) → ℝ}
    (hko : U₁ = 0 ∨ U₂ = 0 ∨ U₃ = 0)
    (hx : IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) x) :
    x none = 0 := by
  obtain ⟨_, _, hbx, hxM⟩ := sampleMetNet_feasible_conservation hx
  have h0b := hx.nonneg none
  have hM0 : min (min S_A S_B) (min U₁ (min U₂ U₃)) ≤ 0 := by
    rcases hko with rfl | rfl | rfl
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  linarith

/-- Exact maximum achievable biomass `pfbaMaxBiomass` on `sampleMetNet`. -/
theorem sampleMetNet_pfbaMaxBiomass
    {U₁ U₂ U₃ S_A S_B D_F D_G g alpha : ℝ}
    (hDF : 0 ≤ D_F) (hDG : 0 ≤ D_G)
    (hM : 0 ≤ min (min S_A S_B) (min U₁ (min U₂ U₃))) :
    pfbaMaxBiomass (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) =
      min (min S_A S_B) (min U₁ (min U₂ U₃)) := by
  set M := min (min S_A S_B) (min U₁ (min U₂ U₃))
  have hfeasM : IsPfbaFeasible (sampleMetNet U₁ U₂ U₃)
      (sampleMetNetMedium S_A S_B D_F D_G g alpha) (fun _ ↦ M) :=
    sampleMetNet_feasible_diag hM le_rfl hDF hDG
  refine le_antisymm ?_ ?_
  · refine pfbaMaxBiomass_le ⟨_, hfeasM⟩ fun x hx ↦ ?_
    obtain ⟨_, _, hbx, hxM⟩ := sampleMetNet_feasible_conservation hx
    exact hbx.trans hxM
  · refine le_pfbaMaxBiomass_of_isPfbaFeasible ?_ hfeasM
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, _, hbx, hxM⟩ := sampleMetNet_feasible_conservation hx
    exact hbx.trans hxM

end SampleMetNet

/-! ### Reversible futile-cycle counterexample for unguarded literal feasibility -/

section FutileCycleCounterexample

/-- Stoichiometric matrix for a two-metabolite (`0: A`, `1: B`), two-reaction reversible futile
cycle (`R0: A → B`, `R1: B → A`) with biomass `A + B → ∅`. -/
def futileCycleStoich (j : Fin 2) (r : Option (Fin 2)) : ℝ :=
  match r, j with
  | none, 0 => -1 | none, 1 => -1
  | some 0, 0 => -1 | some 0, 1 => 1
  | some 1, 0 => 1 | some 1, 1 => -1

@[simp, grind =] lemma futileCycleStoich_none (j : Fin 2) :
    futileCycleStoich j none = ![-1, -1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma futileCycleStoich_zero (j : Fin 2) :
    futileCycleStoich j (some 0) = ![-1, 1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma futileCycleStoich_one (j : Fin 2) :
    futileCycleStoich j (some 1) = ![1, -1] j := by fin_cases j <;> rfl

/-- Two-metabolite, two-reaction reversible futile-cycle network with unit upper bounds `U = 1`
and unit taxonomic costs. -/
def futileCycleNet : MetabolicNetwork (Fin 2) (Fin 2) :=
  ⟨futileCycleStoich, ![1, 1], ![1, 1], fun _ ↦ False⟩

@[simp, grind =] lemma futileCycleNet_stoich (j : Fin 2) (r : Option (Fin 2)) :
    futileCycleNet.stoich j r = futileCycleStoich j r := rfl
@[simp, grind =] lemma futileCycleNet_upperBound :
    futileCycleNet.upperBound = ![1, 1] := rfl

/-- Unit medium condition for `futileCycleNet` (`S_A = S_B = D_A = D_B = 1`, `\alpha = 1`). -/
def futileCycleMedium : MediumCondition (Fin 2) :=
  ⟨![1, 1], ![1, 1], 1, 1⟩

@[simp, grind =] lemma futileCycleMedium_supply : futileCycleMedium.supply = ![1, 1] := rfl
@[simp, grind =] lemma futileCycleMedium_demand : futileCycleMedium.demand = ![1, 1] := rfl
@[simp, grind =] lemma futileCycleMedium_tradeoffAlpha :
    futileCycleMedium.tradeoffAlpha = 1 := rfl

/-- Without `0 \le x`, the literal pFBA system on `futileCycleNet` with strictly positive bounds,
costs `![1, 1]`, and `\alpha = 1` is unbounded below via the futile cycle `x_0 = x_1 = -t`. -/
theorem futileCycleNet_literal_unboundedBelow :
    ∀ B : ℝ, ∃ x : Option (Fin 2) → ℝ,
      IsPfbaLiteralFeasible futileCycleNet futileCycleMedium x ∧
        costPfbaObj (![1, 1] : Fin 2 → ℝ) 1 x < B ∧ pfbaObj 1 x < B := by
  intro B
  let t : ℝ := max 0 (-B) + 1
  let x : Option (Fin 2) → ℝ := fun r ↦ match r with | none => 0 | some _ => -t
  have ht : 1 ≤ t := by linarith [le_max_left 0 (-B)]
  have hBt : -B ≤ t - 1 := by linarith [le_max_right 0 (-B)]
  refine ⟨x, ⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
  · fin_cases j <;>
      simp only [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_two, futileCycleNet_stoich,
        futileCycleStoich_none, futileCycleStoich_zero, futileCycleStoich_one,
        futileCycleMedium_supply, futileCycleMedium_demand, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, x] <;>
      constructor <;> norm_num
  · fin_cases i <;>
      simp only [futileCycleNet_upperBound, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, x] <;>
      linarith
  · simp only [costPfbaObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, x]
    linarith
  · simp only [pfbaObj_apply, Fin.sum_univ_two, x]
    linarith

/-- Concrete non-degenerate counterexample showing that the literal pFBA system (omitting
`0 \le x`) can be unbounded below even when all supply, demand, upper bounds, reaction costs, and
`\alpha` are strictly positive, biomass consumes metabolites, and the guarded system is
feasible. -/
theorem exists_pfbaLiteral_unboundedBelow :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 2)) (med : MediumCondition (Fin 2))
      (c : Fin 2 → ℝ) (alpha : ℝ),
      (∀ j, 0 < med.supply j ∧ 0 < med.demand j) ∧
      (∀ i, 0 < net.upperBound i ∧ 0 < c i) ∧
      0 < alpha ∧
      (∃ j₀, net.stoich j₀ none < 0) ∧
      (∃ x₀, IsPfbaFeasible net med x₀) ∧
      ∀ B : ℝ, ∃ x : Option (Fin 2) → ℝ,
        IsPfbaLiteralFeasible net med x ∧ costPfbaObj c alpha x < B ∧ pfbaObj alpha x < B := by
  refine ⟨futileCycleNet, futileCycleMedium, ![1, 1], 1, fun j ↦ ?_, fun i ↦ ?_, zero_lt_one,
    ⟨0, by simp⟩, ⟨0, zero_isPfbaFeasible (fun j ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_)⟩,
    futileCycleNet_literal_unboundedBelow⟩
  · fin_cases j <;> simp
  · fin_cases i <;> simp
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · fin_cases i <;> simp

/-- Once `0 \le x` is imposed (`IsPfbaFeasible`), the exact same `futileCycleNet` problem admits
both primal and dual cost-weighted pFBA optima with zero duality gap. -/
theorem futileCycleNet_optimal_exists :
    ∃ x y, IsCostPfbaOptimal futileCycleNet futileCycleMedium ![1, 1] 1 x ∧
      LinearProgramming.IsIneqDualOptimal (pfbaConstraintMatrix futileCycleNet)
        (pfbaRhs futileCycleNet futileCycleMedium) (pfbaObjVec ![1, 1] 1) y ∧
      costPfbaObj ![1, 1] 1 x = pfbaRhs futileCycleNet futileCycleMedium ⬝ᵥ y := by
  refine exists_isCostPfbaOptimal_of_stoich_neg
    ⟨0, zero_isPfbaFeasible (fun j ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_)⟩
    (fun i ↦ ?_) zero_le_one ⟨0, by simp⟩
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · fin_cases i <;> simp
  · fin_cases i <;> simp

end FutileCycleCounterexample

end MetabolicGapFill

end Papers.arxiv_2604_25233

