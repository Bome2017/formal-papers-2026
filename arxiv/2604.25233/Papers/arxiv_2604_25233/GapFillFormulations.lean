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

public import Papers.arxiv_2604_25233.Pfba

/-!
# Multi-Factorial Metabolic Gap-Filling: Gap-Filling Formulations

Formalization of the single-medium gap-filling MILP, its mixed-binary LP relaxation bridge,
and the multi-factorial multi-medium pFBA formulation with preprocessing reductions for Kilby,
Kandanaarachchi, Morgan, Paten, Velasque, Warden, and Molina Ortiz, *A Combinatorial Optimisation
Approach to Multi-factorial Gap-filling in Genome-scale Metabolic Models (GEMs)*
(`arXiv:2604.25233`).

## Main declarations

- **Gated networks & single-medium MILP**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.gatedNetwork`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.gatedNetwork_boolAllAvailable`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.stoichFluxSum_gatedNetwork`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.gfObj`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsGfLiteralFeasible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsGfFeasible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isGfFeasible_gatedNetwork_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsGfFeasible.flux_eq_zero_of_eq_zero`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsGfOptimal`.
- **MILP bridge & literal witnesses**: `Papers.arxiv_2604_25233.MetabolicGapFill.gfProgram`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.bigMUpper_gf_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.bigMUpper_gf_iff_indUpper`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isMIPFeasible_gfProgram_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isLPRelaxFeasible_gfProgram_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.gfLpRelax_obj_le_isGfOptimal`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isGfOptimal_of_stoich_neg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_gfLiteral_nonzero_flux_of_y_eq_zero`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_gfLiteral_pos_biomass_of_y_eq_zero`.
- **Multi-medium & preprocessing**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMultiMediumFeasible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMultiMediumOptimal`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isMultiMediumOptimal_of_stoich_neg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.multiMediumMaxBiomass_le_full`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.activeMedia`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.biomass_eq_zero_of_not_mem_activeMedia`.

## Source correspondence (`main.tex`)

- Sec. 3.1 (`\label{sec:milp}`, `\label{eq:gfobj}`–`\label{eq:gfint}`): `gfObj`,
  `IsGfLiteralFeasible`, `IsGfFeasible`, `IsGfOptimal`, `gfProgram`,
  `exists_isGfOptimal_of_stoich_neg`.
- Sec. 4.1 (`\label{sec:mfgf}`, `\label{eq:mffbaobj}`–`\label{eq:mffba2}`): `gatedNetwork`,
  `IsMultiMediumFeasible`, `IsMultiMediumOptimal`, `exists_isMultiMediumOptimal_of_stoich_neg`.
- Sec. 6.2 (`\label{sec:components}`): `multiMediumMaxBiomass_le_full`, `activeMedia`,
  `biomass_eq_zero_of_not_mem_activeMedia`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Gated networks and single-medium gap-filling MILP -/

section GatedNetwork
variable {M R : Type*}

/-- Sub-network obtained from `net` by gating each metabolic reaction upper bound by `boolVec yHat`,
leaving stoichiometry, taxonomic costs, and gene-indication status unchanged. -/
def gatedNetwork (net : MetabolicNetwork M R) (yHat : R → Bool) : MetabolicNetwork M R :=
  net.withUpperBound fun i ↦ boolVec yHat i * net.upperBound i
lemma gatedNetwork_def (net : MetabolicNetwork M R) (yHat : R → Bool) :
    gatedNetwork net yHat = net.withUpperBound (fun i ↦ boolVec yHat i * net.upperBound i) := rfl
@[simp, grind =] lemma gatedNetwork_stoich (net : MetabolicNetwork M R) (yHat : R → Bool) :
    (gatedNetwork net yHat).stoich = net.stoich := rfl
@[simp, grind =] lemma gatedNetwork_upperBound (net : MetabolicNetwork M R) (yHat : R → Bool)
    (i : R) : (gatedNetwork net yHat).upperBound i = boolVec yHat i * net.upperBound i := rfl
@[simp, grind =] lemma gatedNetwork_taxCost (net : MetabolicNetwork M R) (yHat : R → Bool) :
    (gatedNetwork net yHat).taxCost = net.taxCost := rfl
@[simp, grind =] lemma gatedNetwork_geneIndicated (net : MetabolicNetwork M R) (yHat : R → Bool) :
    (gatedNetwork net yHat).geneIndicated = net.geneIndicated := rfl
/-- Enabling all reactions (`boolAllAvailable R`) recovers the full network `net`. -/
@[simp, grind =] theorem gatedNetwork_boolAllAvailable (net : MetabolicNetwork M R) :
    gatedNetwork net (boolAllAvailable R) = net := by ext <;> simp [gatedNetwork_def]
/-- Net stoichiometric flux sums are unchanged by reaction gating. -/
theorem stoichFluxSum_gatedNetwork [Fintype R] (net : MetabolicNetwork M R) (yHat : R → Bool)
    (x : Option R → ℝ) (j : M) :
    stoichFluxSum (gatedNetwork net yHat) x j = stoichFluxSum net x j := by
  simp [stoichFluxSum_apply]

end GatedNetwork

section SingleMediumMILP
variable {M R : Type*} [Fintype R]

/-- Single-medium gap-filling MILP objective `\sum_{i \in R} c_i y_i - \alpha x_0`. -/
def gfObj (c : R → ℝ) (alpha : ℝ) (y : R → ℝ) (x : Option R → ℝ) : ℝ :=
  (∑ i : R, c i * y i) - alpha * x none
lemma gfObj_def (c : R → ℝ) (alpha : ℝ) (y : R → ℝ) (x : Option R → ℝ) :
    gfObj c alpha y x = (∑ i : R, c i * y i) - alpha * x none := rfl
@[simp, grind =] lemma gfObj_apply (c : R → ℝ) (alpha : ℝ) (y : R → ℝ) (x : Option R → ℝ) :
    gfObj c alpha y x = (∑ i : R, c i * y i) - alpha * x none := rfl
lemma gfObj_eq_add_costPfbaObj_zero (c : R → ℝ) (alpha : ℝ) (y : R → ℝ) (x : Option R → ℝ) :
    gfObj c alpha y x = (∑ i : R, c i * y i) + costPfbaObj (fun _ ↦ 0) alpha x := by
  simp [gfObj_apply, costPfbaObj_apply]; ring

/-- Literal single-medium gap-filling MILP constraints: `y \in \{0, 1\}^R`, steady-state bounds
`-S_j \le \sum_r a_{jr} x_r \le D_j`, and `x_i \le y_i U_i`, without explicit `0 \le x_r`. -/
def IsGfLiteralFeasible (net : MetabolicNetwork M R) (med : MediumCondition M)
    (y : R → ℝ) (x : Option R → ℝ) : Prop :=
  Optimization.IsBinaryVec y ∧
    (∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
    ∀ i, x (some i) ≤ y i * net.upperBound i
lemma isGfLiteralFeasible_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (y : R → ℝ) (x : Option R → ℝ) :
    IsGfLiteralFeasible net med y x = (Optimization.IsBinaryVec y ∧
      (∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
      ∀ i, x (some i) ≤ y i * net.upperBound i) := rfl
@[simp, grind =] lemma isGfLiteralFeasible_iff {net : MetabolicNetwork M R}
    {med : MediumCondition M} {y : R → ℝ} {x : Option R → ℝ} :
    IsGfLiteralFeasible net med y x ↔ Optimization.IsBinaryVec y ∧
      (∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
      ∀ i, x (some i) ≤ y i * net.upperBound i := Iff.rfl
/-- Reaction selection vector of a literally feasible gap-filling point is binary. -/
theorem IsGfLiteralFeasible.isBinaryVec {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfLiteralFeasible net med y x) :
    Optimization.IsBinaryVec y := h.1
/-- Supply lower bound for a literally feasible gap-filling point. -/
theorem IsGfLiteralFeasible.neg_supply_le {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfLiteralFeasible net med y x) (j : M) :
    -med.supply j ≤ stoichFluxSum net x j := (h.2.1 j).1
/-- Demand upper bound for a literally feasible gap-filling point. -/
theorem IsGfLiteralFeasible.le_demand {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfLiteralFeasible net med y x) (j : M) :
    stoichFluxSum net x j ≤ med.demand j := (h.2.1 j).2
/-- Reaction activation upper bound `x_i \le y_i U_i` for `IsGfLiteralFeasible`. -/
theorem IsGfLiteralFeasible.le_mul_upperBound {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfLiteralFeasible net med y x) (i : R) :
    x (some i) ≤ y i * net.upperBound i := h.2.2 i

/-- Nonnegativity-guarded single-medium gap-filling MILP feasibility: literal constraints together
with explicit flux nonnegativity `0 \le x_r` for every biomass and metabolic reaction `r`. -/
def IsGfFeasible (net : MetabolicNetwork M R) (med : MediumCondition M)
    (y : R → ℝ) (x : Option R → ℝ) : Prop :=
  IsGfLiteralFeasible net med y x ∧ ∀ r : Option R, 0 ≤ x r
lemma isGfFeasible_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (y : R → ℝ) (x : Option R → ℝ) :
    IsGfFeasible net med y x = (IsGfLiteralFeasible net med y x ∧ ∀ r : Option R, 0 ≤ x r) := rfl
@[simp, grind =] lemma isGfFeasible_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} :
    IsGfFeasible net med y x ↔ IsGfLiteralFeasible net med y x ∧ ∀ r : Option R, 0 ≤ x r :=
  Iff.rfl
/-- Guarded gap-filling feasibility implies literal gap-filling feasibility. -/
theorem IsGfFeasible.isGfLiteralFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) :
    IsGfLiteralFeasible net med y x := h.1
/-- Reaction selection vector of a feasible gap-filling point is binary. -/
theorem IsGfFeasible.isBinaryVec {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) :
    Optimization.IsBinaryVec y := h.1.isBinaryVec
/-- Every flux variable is nonnegative under `IsGfFeasible`. -/
theorem IsGfFeasible.nonneg {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) (r : Option R) : 0 ≤ x r := h.2 r
/-- Supply lower bound for a guarded gap-filling feasible point. -/
theorem IsGfFeasible.neg_supply_le {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) (j : M) :
    -med.supply j ≤ stoichFluxSum net x j := h.1.neg_supply_le j
/-- Demand upper bound for a guarded gap-filling feasible point. -/
theorem IsGfFeasible.le_demand {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) (j : M) :
    stoichFluxSum net x j ≤ med.demand j := h.1.le_demand j
/-- Reaction activation upper bound `x_i \le y_i U_i` for `IsGfFeasible`. -/
theorem IsGfFeasible.le_mul_upperBound {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) (i : R) :
    x (some i) ≤ y i * net.upperBound i := h.1.le_mul_upperBound i
/-- Characterization of `IsGfFeasible` as a binary selection vector together with pFBA feasibility
on the scaled-upper-bound network. -/
theorem isGfFeasible_iff_isBinaryVec_and_isPfbaFeasible {net : MetabolicNetwork M R}
    {med : MediumCondition M} {y : R → ℝ} {x : Option R → ℝ} :
    IsGfFeasible net med y x ↔ Optimization.IsBinaryVec y ∧
      IsPfbaFeasible (net.withUpperBound fun i ↦ y i * net.upperBound i) med x := by
  simp only [isGfFeasible_iff, isGfLiteralFeasible_iff, isPfbaFeasible_iff,
    isPfbaLiteralFeasible_iff, stoichFluxSum_withUpperBound,
    MetabolicNetwork.withUpperBound_upperBound]
  tauto
/-- When `y = boolVec yHat`, `IsGfFeasible net med (boolVec yHat) x` is equivalent to pFBA
feasibility on `gatedNetwork net yHat`. -/
theorem isGfFeasible_gatedNetwork_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {yHat : R → Bool} {x : Option R → ℝ} :
    IsGfFeasible net med (boolVec yHat) x ↔ IsPfbaFeasible (gatedNetwork net yHat) med x := by
  rw [isGfFeasible_iff_isBinaryVec_and_isPfbaFeasible, gatedNetwork_def]
  exact and_iff_right (isBinaryVec_boolVec yHat)
/-- Under `IsGfFeasible`, disabling reaction `i` (`y i = 0`) forces zero flux `x (some i) = 0`. -/
theorem IsGfFeasible.flux_eq_zero_of_eq_zero {net : MetabolicNetwork M R} {med : MediumCondition M}
    {y : R → ℝ} {x : Option R → ℝ} (h : IsGfFeasible net med y x) {i : R} (hy : y i = 0) :
    x (some i) = 0 := by
  have hle := h.le_mul_upperBound i; rw [hy, zero_mul] at hle
  exact le_antisymm hle (h.nonneg (some i))
/-- Any pFBA-feasible flux on `net` is gap-filling feasible with all reactions enabled. -/
theorem IsPfbaFeasible.isGfFeasible_allAvailable {net : MetabolicNetwork M R}
    {med : MediumCondition M} {x : Option R → ℝ} (hx : IsPfbaFeasible net med x) :
    IsGfFeasible net med (boolVec (boolAllAvailable R)) x :=
  isGfFeasible_gatedNetwork_iff.mpr (by rwa [gatedNetwork_boolAllAvailable])

/-- Single-medium gap-filling MILP optimality: `(y, x)` is `IsGfFeasible` and minimizes
`gfObj c alpha` over all `IsGfFeasible` pairs. -/
def IsGfOptimal (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) (y : R → ℝ) (x : Option R → ℝ) : Prop :=
  IsGfFeasible net med y x ∧
    ∀ y' x', IsGfFeasible net med y' x' → gfObj c alpha y x ≤ gfObj c alpha y' x'
lemma isGfOptimal_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) (y : R → ℝ) (x : Option R → ℝ) :
    IsGfOptimal net med c alpha y x = (IsGfFeasible net med y x ∧
      ∀ y' x', IsGfFeasible net med y' x' → gfObj c alpha y x ≤ gfObj c alpha y' x') := rfl
@[simp, grind =] lemma isGfOptimal_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {y : R → ℝ} {x : Option R → ℝ} :
    IsGfOptimal net med c alpha y x ↔ IsGfFeasible net med y x ∧
      ∀ y' x', IsGfFeasible net med y' x' → gfObj c alpha y x ≤ gfObj c alpha y' x' := Iff.rfl
/-- Every single-medium gap-filling MILP optimum is feasible. -/
theorem IsGfOptimal.isGfFeasible {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {y : R → ℝ} {x : Option R → ℝ}
    (h : IsGfOptimal net med c alpha y x) : IsGfFeasible net med y x := h.1
/-- Objective optimality inequality for `IsGfOptimal`. -/
theorem IsGfOptimal.le_gfObj {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {y y' : R → ℝ} {x x' : Option R → ℝ}
    (h : IsGfOptimal net med c alpha y x) (h' : IsGfFeasible net med y' x') :
    gfObj c alpha y x ≤ gfObj c alpha y' x' := h.2 y' x' h'

end SingleMediumMILP

/-! ### Mixed-binary program bridge and unconditional MILP existence -/

section MixedBinaryBridge
variable {M R : Type*} [Fintype R]

/-- Canonical `Optimization.MixedBinaryProgram` representation of the single-medium gap-filling
MILP, expressing `x_i \le y_i U_i` as `Optimization.BigMUpper (x (some i)) 0 U_i (1 - y i)`. -/
def gfProgram (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) : Optimization.MixedBinaryProgram R (Option R → ℝ) where
  obj := gfObj c alpha
  constraintSet := {p | (∀ j, -med.supply j ≤ stoichFluxSum net p.2 j ∧
      stoichFluxSum net p.2 j ≤ med.demand j) ∧
    (∀ i, Optimization.BigMUpper (p.2 (some i)) 0 (net.upperBound i) (1 - p.1 i)) ∧
    ∀ r : Option R, 0 ≤ p.2 r}
lemma gfProgram_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) : gfProgram net med c alpha =
    { obj := gfObj c alpha, constraintSet := {p | (∀ j, -med.supply j ≤ stoichFluxSum net p.2 j ∧
          stoichFluxSum net p.2 j ≤ med.demand j) ∧
        (∀ i, Optimization.BigMUpper (p.2 (some i)) 0 (net.upperBound i) (1 - p.1 i)) ∧
        ∀ r : Option R, 0 ≤ p.2 r} } := rfl
@[simp, grind =] lemma gfProgram_obj (net : MetabolicNetwork M R) (med : MediumCondition M)
    (c : R → ℝ) (alpha : ℝ) : (gfProgram net med c alpha).obj = gfObj c alpha := rfl
@[simp, grind =] lemma gfProgram_constraintSet (net : MetabolicNetwork M R)
    (med : MediumCondition M) (c : R → ℝ) (alpha : ℝ) :
    (gfProgram net med c alpha).constraintSet = {p | (∀ j, -med.supply j ≤ stoichFluxSum net p.2 j ∧
        stoichFluxSum net p.2 j ≤ med.demand j) ∧
      (∀ i, Optimization.BigMUpper (p.2 (some i)) 0 (net.upperBound i) (1 - p.1 i)) ∧
      ∀ r : Option R, 0 ≤ p.2 r} := rfl

/-- Algebraic equivalence between `BigMUpper lhs 0 U (1 - y)` and `lhs \le y * U`. -/
theorem bigMUpper_gf_iff (lhs U y : ℝ) :
    Optimization.BigMUpper lhs 0 U (1 - y) ↔ lhs ≤ y * U := by
  rw [Optimization.bigMUpper_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Indicator equivalence for the gap-filling Big-$M$ constraint when `y` is binary and
`lhs \le U`. -/
theorem bigMUpper_gf_iff_indUpper {lhs U y : ℝ} (hy : Optimization.IsBinary y) (hU : lhs ≤ U) :
    Optimization.BigMUpper lhs 0 U (1 - y) ↔ Optimization.IndUpper lhs 0 (1 - y) :=
  Optimization.bigMUpper_iff_indUpper hy.one_sub (by linarith)

/-- Exact equivalence between MIP feasibility of `gfProgram` and `IsGfFeasible`. -/
theorem isMIPFeasible_gfProgram_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {y : R → ℝ} {x : Option R → ℝ} :
    (gfProgram net med c alpha).IsMIPFeasible y x ↔ IsGfFeasible net med y x := by
  rw [Optimization.MixedBinaryProgram.isMIPFeasible_iff,
    Optimization.MixedBinaryProgram.constraints_iff, gfProgram_constraintSet]
  simp only [Set.mem_ofPred_eq, bigMUpper_gf_iff, isGfFeasible_iff, isGfLiteralFeasible_iff]
  tauto

/-- Characterization of LP-relaxation feasibility of `gfProgram` with `y \in [0, 1]^R`. -/
theorem isLPRelaxFeasible_gfProgram_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {y : R → ℝ} {x : Option R → ℝ} :
    (gfProgram net med c alpha).IsLPRelaxFeasible y x ↔
      Optimization.IsUnitIntervalVec y ∧
        (∀ j, -med.supply j ≤ stoichFluxSum net x j ∧ stoichFluxSum net x j ≤ med.demand j) ∧
        (∀ i, x (some i) ≤ y i * net.upperBound i) ∧ ∀ r : Option R, 0 ≤ x r := by
  rw [Optimization.MixedBinaryProgram.isLPRelaxFeasible_iff,
    Optimization.MixedBinaryProgram.constraints_iff, gfProgram_constraintSet]
  simp only [Set.mem_ofPred_eq, bigMUpper_gf_iff]

/-- LP-relaxation lower bound: any minimizer of `gfProgram` over its LP relaxation bounds every
`IsGfOptimal` objective value from below. -/
theorem gfLpRelax_obj_le_isGfOptimal {net : MetabolicNetwork M R} {med : MediumCondition M}
    {c : R → ℝ} {alpha : ℝ} {yLP y : R → ℝ} {xLP x : Option R → ℝ}
    (hMin : IsMinOn (fun p ↦ (gfProgram net med c alpha).obj p.1 p.2)
      (gfProgram net med c alpha).lpRelaxFeasibleSet (yLP, xLP))
    (hOpt : IsGfOptimal net med c alpha y x) :
    gfObj c alpha yLP xLP ≤ gfObj c alpha y x := by
  simpa [gfProgram_obj] using
    (gfProgram net med c alpha).lpRelax_obj_le_mip_obj hMin
      (isMIPFeasible_gfProgram_iff.mpr hOpt.isGfFeasible)

omit [Fintype R] in
private lemma exists_boolVec_eq_of_isBinaryVec {y : R → ℝ} (hy : Optimization.IsBinaryVec y) :
    ∃ yHat : R → Bool, boolVec yHat = y := by
  classical
  refine ⟨fun i ↦ decide (y i = 1), funext fun i ↦ ?_⟩
  rcases hy i with h | h <;> simp [boolVec_apply, h]

/-- Unconditional existence of a single-medium gap-filling MILP optimum whenever the guarded
system is feasible, `\alpha \ge 0`, and biomass consumes at least one metabolite. -/
theorem exists_isGfOptimal_of_stoich_neg [Finite M]
    {net : MetabolicNetwork M R} {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ}
    (hfeas : ∃ y x, IsGfFeasible net med y x) (halpha : 0 ≤ alpha)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    ∃ y x, IsGfOptimal net med c alpha y x := by
  classical
  let feasSel : Finset (R → Bool) :=
    Finset.univ.filter fun yHat ↦ ∃ x, IsPfbaFeasible (gatedNetwork net yHat) med x
  have hNonempty : feasSel.Nonempty := by
    obtain ⟨y₀, x₀, h₀⟩ := hfeas
    obtain ⟨yHat₀, rfl⟩ := exists_boolVec_eq_of_isBinaryVec h₀.isBinaryVec
    exact ⟨yHat₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀,
      isGfFeasible_gatedNetwork_iff.mp h₀⟩⟩
  let val : (R → Bool) → ℝ := fun yHat ↦
    (∑ i : R, c i * boolVec yHat i) + costPfbaOptVal (gatedNetwork net yHat) med (fun _ ↦ 0) alpha
  obtain ⟨yHatStar, hyStarMem, hyStarMin⟩ := Finset.exists_min_image feasSel val hNonempty
  have hfeasStar := (Finset.mem_filter.mp hyStarMem).2
  have hnegStar : ∃ j₀, (gatedNetwork net yHatStar).stoich j₀ none < 0 := by
    simpa [gatedNetwork_stoich] using hneg
  obtain ⟨xStar, _, hxStarOpt, _, _⟩ := @exists_isCostPfbaOptimal_of_stoich_neg M R _
    (Fintype.ofFinite M) (gatedNetwork net yHatStar) med (fun _ ↦ 0) alpha
    hfeasStar (fun _ ↦ le_rfl) halpha hnegStar
  refine ⟨boolVec yHatStar, xStar, isGfFeasible_gatedNetwork_iff.mpr hxStarOpt.isPfbaFeasible,
    fun y' x' h' ↦ ?_⟩
  obtain ⟨yHat', rfl⟩ := exists_boolVec_eq_of_isBinaryVec h'.isBinaryVec
  have hyHat'Mem : yHat' ∈ feasSel :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', isGfFeasible_gatedNetwork_iff.mp h'⟩
  have hneg' : ∃ j₀, (gatedNetwork net yHat').stoich j₀ none < 0 := by
    simpa [gatedNetwork_stoich] using hneg
  have hbdd' := costPfbaObj_bddBelow_of_stoich_neg (net := gatedNetwork net yHat')
    (med := med) (c := fun _ ↦ 0) (alpha := alpha) (fun _ ↦ le_rfl) halpha hneg'
  have hle' := costPfbaOptVal_le_of_isPfbaFeasible hbdd' (isGfFeasible_gatedNetwork_iff.mp h')
  rw [gfObj_eq_add_costPfbaObj_zero, gfObj_eq_add_costPfbaObj_zero, hxStarOpt.eq_costPfbaOptVal]
  exact (hyStarMin yHat' hyHat'Mem).trans (add_le_add le_rfl hle')

end MixedBinaryBridge

/-! ### Literal nonnegativity counterexamples for the single-medium MILP -/

section LiteralCounterexamples

/-- Without `0 \le x`, setting `y = 0` in `IsGfLiteralFeasible` on `futileCycleNet` admits
arbitrarily large negative reaction fluxes `x (some 0) < B` (`x (some 0) \ne 0`). -/
theorem futileCycleNet_gfLiteral_nonzero_flux_of_y_eq_zero :
    ∀ B : ℝ, ∃ x : Option (Fin 2) → ℝ,
      IsGfLiteralFeasible futileCycleNet futileCycleMedium 0 x ∧
        x (some 0) < B ∧ x (some 0) ≠ 0 := by
  intro B
  let t : ℝ := max 0 (-B) + 1
  let x : Option (Fin 2) → ℝ := fun r ↦ match r with | none => 0 | some _ => -t
  have ht : 1 ≤ t := by linarith [le_max_left 0 (-B)]
  have hBt : -B ≤ t - 1 := by linarith [le_max_right 0 (-B)]
  refine ⟨x, ⟨Optimization.isBinaryVec_zero, fun j ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
  · fin_cases j <;>
      simp only [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_two, futileCycleNet_stoich,
        futileCycleStoich_none, futileCycleStoich_zero, futileCycleStoich_one,
        futileCycleMedium_supply, futileCycleMedium_demand, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, x] <;>
      constructor <;> norm_num
  · fin_cases i <;> simp only [Pi.zero_apply, zero_mul, x] <;> linarith
  · simp only [x]; linarith
  · simp only [x]; linarith

/-- Existential form: omitting `0 \le x` violates the prose claim that `x_i \le y_i U_i` forces
zero flux when `y_i = 0`, even with strictly positive bounds, costs, `\alpha`, and biomass
consumption, whereas `IsGfFeasible` forces `x (some i) = 0`. -/
theorem exists_gfLiteral_nonzero_flux_of_y_eq_zero :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 2)) (med : MediumCondition (Fin 2))
      (c : Fin 2 → ℝ) (alpha : ℝ),
      (∀ j, 0 < med.supply j ∧ 0 < med.demand j) ∧ (∀ i, 0 < net.upperBound i ∧ 0 < c i) ∧
      0 < alpha ∧ (∃ j₀, net.stoich j₀ none < 0) ∧
      (∀ x, IsGfFeasible net med 0 x → ∀ i, x (some i) = 0) ∧
      ∀ B : ℝ, ∃ x : Option (Fin 2) → ℝ,
        IsGfLiteralFeasible net med 0 x ∧ x (some 0) < B ∧ x (some 0) ≠ 0 := by
  refine ⟨futileCycleNet, futileCycleMedium, ![1, 1], 1, fun j ↦ ?_, fun i ↦ ?_, zero_lt_one,
    ⟨0, by simp⟩, fun x hx i ↦ hx.flux_eq_zero_of_eq_zero rfl,
    futileCycleNet_gfLiteral_nonzero_flux_of_y_eq_zero⟩
  · fin_cases j <;> simp
  · fin_cases i <;> simp

/-- Minimal one-metabolite, one-reaction network exhibiting spurious positive biomass under
`IsGfLiteralFeasible` with `y = 0`: `R0: A -> ∅` and biomass `A -> ∅`. -/
def literalBiomassLeakNet : MetabolicNetwork (Fin 1) (Fin 1) :=
  ⟨fun _ _ ↦ -1, ![1], ![1], fun _ ↦ False⟩
@[simp, grind =] lemma literalBiomassLeakNet_stoich (j : Fin 1) (r : Option (Fin 1)) :
    literalBiomassLeakNet.stoich j r = -1 := rfl
@[simp, grind =] lemma literalBiomassLeakNet_upperBound :
    literalBiomassLeakNet.upperBound = ![1] := rfl
@[simp, grind =] lemma literalBiomassLeakNet_taxCost :
    literalBiomassLeakNet.taxCost = ![1] := rfl

/-- Zero-uptake medium for `literalBiomassLeakNet` (`S = 0`, `D = 0`, `\alpha = 1`). -/
def literalBiomassLeakMedium : MediumCondition (Fin 1) := ⟨![0], ![0], 0, 1⟩
@[simp, grind =] lemma literalBiomassLeakMedium_supply :
    literalBiomassLeakMedium.supply = ![0] := rfl
@[simp, grind =] lemma literalBiomassLeakMedium_demand :
    literalBiomassLeakMedium.demand = ![0] := rfl
@[simp, grind =] lemma literalBiomassLeakMedium_tradeoffAlpha :
    literalBiomassLeakMedium.tradeoffAlpha = 1 := rfl

/-- Without `0 \le x`, `y = 0` in `IsGfLiteralFeasible` permits strictly positive biomass
`0 < x none` and unbounded-below objective values even on a single-metabolite network where
`IsGfFeasible` forces `x none = 0`. -/
theorem exists_gfLiteral_pos_biomass_of_y_eq_zero :
    ∃ (net : MetabolicNetwork (Fin 1) (Fin 1)) (med : MediumCondition (Fin 1))
      (c : Fin 1 → ℝ) (alpha : ℝ),
      (∀ j, 0 ≤ med.supply j ∧ 0 ≤ med.demand j) ∧ (∀ i, 0 < net.upperBound i ∧ 0 < c i) ∧
      0 < alpha ∧ (∃ j₀, net.stoich j₀ none < 0) ∧
      (∀ x, IsGfFeasible net med 0 x → x none = 0) ∧
      ∀ B : ℝ, ∃ x : Option (Fin 1) → ℝ,
        IsGfLiteralFeasible net med 0 x ∧ 0 < x none ∧ gfObj c alpha 0 x < B := by
  refine ⟨literalBiomassLeakNet, literalBiomassLeakMedium, ![1], 1, fun j ↦ by fin_cases j; simp,
    fun i ↦ by fin_cases i; simp, zero_lt_one, ⟨0, by simp⟩, fun x hx ↦ ?_, fun B ↦ ?_⟩
  · have hsup := hx.neg_supply_le 0
    have h0 : x (some 0) = 0 := hx.flux_eq_zero_of_eq_zero rfl
    have hnonneg := hx.nonneg none
    simp only [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_one,
      literalBiomassLeakNet_stoich, literalBiomassLeakMedium_supply, Matrix.cons_val_zero,
      h0, mul_zero, add_zero, neg_zero] at hsup
    linarith
  · let v : ℝ := max 1 (1 - B)
    let x : Option (Fin 1) → ℝ := fun r ↦ match r with | none => v | some _ => -v
    have hv1 : 1 ≤ v := le_max_left 1 (1 - B); have hvB : 1 - B ≤ v := le_max_right 1 (1 - B)
    refine ⟨x, ⟨Optimization.isBinaryVec_zero, fun j ↦ by
      fin_cases j; simp [stoichFluxSum_apply, Fintype.sum_option, x],
      fun i ↦ by fin_cases i; simp only [Pi.zero_apply, zero_mul, x]; linarith⟩,
      by simp only [x]; linarith, by simp only [gfObj_apply, Fin.sum_univ_one, Pi.zero_apply,
        mul_zero, zero_sub, one_mul, x]; linarith⟩

end LiteralCounterexamples

/-! ### Multi-factorial formulation and preprocessing reductions -/

section MultiMedium
variable {M R K : Type*} [Fintype R]

/-- Multi-medium feasibility for reaction selection `yHat` over `media`: every medium `k \in media`
has a pFBA-feasible flux vector on `gatedNetwork net yHat`. -/
def IsMultiMediumFeasible (net : MetabolicNetwork M R) (media : Finset K)
    (meds : K → MediumCondition M) (yHat : R → Bool) (xs : K → Option R → ℝ) : Prop :=
  ∀ k ∈ media, IsPfbaFeasible (gatedNetwork net yHat) (meds k) (xs k)
lemma isMultiMediumFeasible_def (net : MetabolicNetwork M R) (media : Finset K)
    (meds : K → MediumCondition M) (yHat : R → Bool) (xs : K → Option R → ℝ) :
    IsMultiMediumFeasible net media meds yHat xs =
      (∀ k ∈ media, IsPfbaFeasible (gatedNetwork net yHat) (meds k) (xs k)) := rfl
@[simp, grind =] lemma isMultiMediumFeasible_iff {net : MetabolicNetwork M R} {media : Finset K}
    {meds : K → MediumCondition M} {yHat : R → Bool} {xs : K → Option R → ℝ} :
    IsMultiMediumFeasible net media meds yHat xs ↔
      ∀ k ∈ media, IsPfbaFeasible (gatedNetwork net yHat) (meds k) (xs k) := Iff.rfl

/-- Multi-medium optimality for reaction selection `yHat` and cost vector `c`: for every
`k \in media`, `xs k` solves cost-weighted pFBA with trade-off `(meds k).tradeoffAlpha`. -/
def IsMultiMediumOptimal (net : MetabolicNetwork M R) (media : Finset K)
    (meds : K → MediumCondition M) (yHat : R → Bool) (c : R → ℝ)
    (xs : K → Option R → ℝ) : Prop :=
  ∀ k ∈ media,
    IsCostPfbaOptimal (gatedNetwork net yHat) (meds k) c (meds k).tradeoffAlpha (xs k)
lemma isMultiMediumOptimal_def (net : MetabolicNetwork M R) (media : Finset K)
    (meds : K → MediumCondition M) (yHat : R → Bool) (c : R → ℝ)
    (xs : K → Option R → ℝ) :
    IsMultiMediumOptimal net media meds yHat c xs = (∀ k ∈ media,
      IsCostPfbaOptimal (gatedNetwork net yHat) (meds k) c (meds k).tradeoffAlpha (xs k)) := rfl
@[simp, grind =] lemma isMultiMediumOptimal_iff {net : MetabolicNetwork M R} {media : Finset K}
    {meds : K → MediumCondition M} {yHat : R → Bool} {c : R → ℝ} {xs : K → Option R → ℝ} :
    IsMultiMediumOptimal net media meds yHat c xs ↔ ∀ k ∈ media,
      IsCostPfbaOptimal (gatedNetwork net yHat) (meds k) c (meds k).tradeoffAlpha (xs k) :=
  Iff.rfl
/-- Every multi-medium optimal flux family is multi-medium feasible. -/
theorem IsMultiMediumOptimal.isMultiMediumFeasible {net : MetabolicNetwork M R} {media : Finset K}
    {meds : K → MediumCondition M} {yHat : R → Bool} {c : R → ℝ} {xs : K → Option R → ℝ}
    (h : IsMultiMediumOptimal net media meds yHat c xs) :
    IsMultiMediumFeasible net media meds yHat xs :=
  fun k hk ↦ (h k hk).isPfbaFeasible

/-- Existence of a multi-medium optimal flux family whenever each medium in `media` is feasible on
`gatedNetwork net yHat`, costs and trade-off parameters are nonnegative, and biomass consumes a
metabolite. -/
theorem exists_isMultiMediumOptimal_of_stoich_neg [Finite M]
    {net : MetabolicNetwork M R} {media : Finset K} {meds : K → MediumCondition M}
    {yHat : R → Bool} {c : R → ℝ}
    (hfeas : ∀ k ∈ media, ∃ x, IsPfbaFeasible (gatedNetwork net yHat) (meds k) x)
    (hc : ∀ i, 0 ≤ c i) (halpha : ∀ k ∈ media, 0 ≤ (meds k).tradeoffAlpha)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    ∃ xs : K → Option R → ℝ, IsMultiMediumOptimal net media meds yHat c xs := by
  classical
  have hneg' : ∃ j₀, (gatedNetwork net yHat).stoich j₀ none < 0 := by
    simpa [gatedNetwork_stoich] using hneg
  have hex : ∀ k, k ∈ media →
      ∃ x, IsCostPfbaOptimal (gatedNetwork net yHat) (meds k) c (meds k).tradeoffAlpha x := by
    intro k hk
    obtain ⟨x, _, hOpt, _, _⟩ :=
      @exists_isCostPfbaOptimal_of_stoich_neg M R _ (Fintype.ofFinite M)
        (gatedNetwork net yHat) (meds k) c (meds k).tradeoffAlpha
        (hfeas k hk) hc (halpha k hk) hneg'
    exact ⟨x, hOpt⟩
  refine ⟨fun k ↦ if hk : k ∈ media then Classical.choose (hex k hk) else 0, fun k hk ↦ ?_⟩
  simp only [hk, ↓reduceDIte]
  exact Classical.choose_spec (hex k hk)

/-- Preprocessing upper bound: disabling reactions via `yHat` cannot exceed the full-network
maximum achievable biomass `pfbaMaxBiomass net (meds k)`. -/
theorem multiMediumMaxBiomass_le_full {net : MetabolicNetwork M R} (meds : K → MediumCondition M)
    (yHat : R → Bool) (k : K) (hU : ∀ i, 0 ≤ net.upperBound i)
    (hfeas : ∃ x, IsPfbaFeasible (gatedNetwork net yHat) (meds k) x)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    pfbaMaxBiomass (gatedNetwork net yHat) (meds k) ≤ pfbaMaxBiomass net (meds k) := by
  rw [gatedNetwork_def]
  exact pfbaMaxBiomass_boolVec_le yHat hU (by simpa [gatedNetwork_def] using hfeas) hneg

/-- Subset of media capable of strictly positive biomass production under the full network. -/
noncomputable def activeMedia (net : MetabolicNetwork M R) (meds : K → MediumCondition M)
    (media : Finset K) : Finset K :=
  @Finset.filter K (fun k ↦ 0 < pfbaMaxBiomass net (meds k)) (Classical.decPred _) media
lemma activeMedia_def (net : MetabolicNetwork M R) (meds : K → MediumCondition M)
    (media : Finset K) : activeMedia net meds media =
    @Finset.filter K (fun k ↦ 0 < pfbaMaxBiomass net (meds k)) (Classical.decPred _) media := rfl
@[simp, grind =] lemma mem_activeMedia_iff {net : MetabolicNetwork M R}
    {meds : K → MediumCondition M} {media : Finset K} {k : K} :
    k ∈ activeMedia net meds media ↔ k ∈ media ∧ 0 < pfbaMaxBiomass net (meds k) := by
  simp [activeMedia_def]
/-- Every active medium belongs to the original finite `media` set. -/
theorem activeMedia_subset (net : MetabolicNetwork M R) (meds : K → MediumCondition M)
    (media : Finset K) : activeMedia net meds media ⊆ media :=
  fun _ hk ↦ (mem_activeMedia_iff.mp hk).1

/-- Preprocessing exclusion soundness: on any excluded medium `k \in media \ activeMedia ...`,
every pFBA-feasible flux vector under any reaction selection `yHat` produces zero biomass. -/
theorem biomass_eq_zero_of_not_mem_activeMedia [DecidableEq K] {net : MetabolicNetwork M R}
    {meds : K → MediumCondition M} {media : Finset K} {k : K}
    (hk : k ∈ media \ activeMedia net meds media) (hU : ∀ i, 0 ≤ net.upperBound i)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) (yHat : R → Bool) {x : Option R → ℝ}
    (hx : IsPfbaFeasible (gatedNetwork net yHat) (meds k) x) : x none = 0 := by
  obtain ⟨hkMem, hkNotActive⟩ := Finset.mem_sdiff.mp hk
  have hkLeZero : pfbaMaxBiomass net (meds k) ≤ 0 := by
    by_contra hlt; exact hkNotActive (mem_activeMedia_iff.mpr ⟨hkMem, lt_of_not_ge hlt⟩)
  obtain ⟨j₀, hj₀⟩ := hneg
  have hbdd : BddAbove ((fun x' : Option R → ℝ ↦ x' none) ''
      {x' | IsPfbaFeasible (gatedNetwork net yHat) (meds k) x'}) :=
    ⟨biomassUpperBound (gatedNetwork net yHat) (meds k) j₀, by
      rintro _ ⟨x', hx', rfl⟩
      exact biomass_le_of_stoich_neg (by simpa [gatedNetwork_stoich] using hj₀) hx'⟩
  exact le_antisymm ((le_pfbaMaxBiomass_of_isPfbaFeasible hbdd hx).trans
    ((multiMediumMaxBiomass_le_full meds yHat k hU ⟨x, hx⟩ ⟨j₀, hj₀⟩).trans hkLeZero))
    (hx.nonneg none)

/-- On any excluded medium where the full network is pFBA-feasible and biomass consumes a
metabolite, `pfbaMaxBiomass net (meds k) = 0`. -/
theorem pfbaMaxBiomass_eq_zero_of_not_mem_activeMedia [DecidableEq K] {net : MetabolicNetwork M R}
    {meds : K → MediumCondition M} {media : Finset K} {k : K}
    (hk : k ∈ media \ activeMedia net meds media)
    (hfeas : ∃ x, IsPfbaFeasible net (meds k) x) (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    pfbaMaxBiomass net (meds k) = 0 := by
  obtain ⟨hkMem, hkNotActive⟩ := Finset.mem_sdiff.mp hk
  have hkLeZero : pfbaMaxBiomass net (meds k) ≤ 0 := by
    by_contra hlt; exact hkNotActive (mem_activeMedia_iff.mpr ⟨hkMem, lt_of_not_ge hlt⟩)
  obtain ⟨x₀, hx₀⟩ := hfeas; obtain ⟨j₀, hj₀⟩ := hneg
  have hbdd : BddAbove
      ((fun x' : Option R → ℝ ↦ x' none) '' {x' | IsPfbaFeasible net (meds k) x'}) :=
    ⟨biomassUpperBound net (meds k) j₀,
      by rintro _ ⟨x', hx', rfl⟩; exact biomass_le_of_stoich_neg hj₀ hx'⟩
  exact le_antisymm hkLeZero
    ((hx₀.nonneg none).trans (le_pfbaMaxBiomass_of_isPfbaFeasible hbdd hx₀))

end MultiMedium

end MetabolicGapFill

end Papers.arxiv_2604_25233
