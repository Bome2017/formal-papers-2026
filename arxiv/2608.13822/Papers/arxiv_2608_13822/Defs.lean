module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AiryLogDerivative
public import PaperLib.Analysis.SpecialFunctions.AirySpectral
public import PaperLib.Probability.Decision.FiniteQuadraticMinimax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Shared Definitions for "Sharp Minimax Theory for Randomized Experiments"

Core definitions and definitional/evaluation APIs for potential outcomes, randomized experimental
designs, estimators, minimax and Bayes risks, the reduced binomial model, Appendix A dual
quantities, the second-order Airy shrinkage procedure, Rademacher sums, and standard procedures
(`CRE`, `BRE`, `DIM`, `HT`, `cHT`), faithfully formalizing the setup of `arXiv:2608.13822`.

## Source correspondence

* `main.tex`:
  - Section 1 (`sec:introduction`): `PotentialOutcomes`, `IsBinaryOutcomes`,
    `IsBoundedOutcomes`, `sate`, `Design`, `observedOutcome`, `Estimator`, `experimentRisk`,
    `binaryMaxRisk`, `binaryMinimaxRisk`, `boundedMaxRisk`, `boundedMinimaxRisk`.
  - Section 2 (`sec:reduction_to_simplified_model`) and Appendix A (`sec:computation`):
    `classVar`, `classVarCount`, `iteStepPMF`, `iteObsPMF`, `iteEstimand`,
    `intermediateMinimaxRisk`, `ReducedPoint`, `reducedEstimand`, `unnormReducedEstimand`,
    `shiftedBinomialPMF`, `reducedObsPMF`, `reducedRisk`, `unnormReducedRisk`,
    `reducedMinimaxRisk`, `unnormalizedMinimaxRisk`, `optEstimator`, `bernoulliMixEstimator`,
    `dualMarginal`, `dualWeightedSum`, `dualSecondMoment`, `dualBayesRisk`.
  - Section 3 (`sec:second_order_risk`) and Section 6 (`thm:second_order_minimax_risk_behavior`):
    `airyMinimaxConst`, `airyGroundState`, `airyShrinkage`, `airyEstimator`, `SignedPoint`,
    `rademacherStepPMF`, `rademacherSumPMF`, `secondOrderObsPMF`, `secondOrderRisk`,
    `airyPriorMass`, `airyPriorNorm`, `airyPriorRho`, `symmetricPriorPMF`.
  - Section 4 (`sec:comparison_to_standard_methods`): `Dominates`, `IsAdmissibleProcedure`,
    `breDesign`, `creSupport`, `creDesign`, `dimEstimator`, `htEstimator`, `chtEstimator`,
    `binomialInverseMoment`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_13822

/-! ### Section 1: Potential Outcomes, Designs, Estimators, and Risk -/

/-- Potential outcome table `(Y_i(1), Y_i(0))` for `n` experimental units. -/
abbrev PotentialOutcomes (n : ℕ) : Type := Fin n → ℝ × ℝ

/-- Binary potential outcomes predicate: `Y_i(1), Y_i(0) ∈ {0, 1}` for every unit `i`. -/
def IsBinaryOutcomes {n : ℕ} (P : PotentialOutcomes n) : Prop :=
  ∀ i : Fin n, ((P i).1 = 0 ∨ (P i).1 = 1) ∧ ((P i).2 = 0 ∨ (P i).2 = 1)

/-- Definitional unfolding of `IsBinaryOutcomes`. -/
lemma isBinaryOutcomes_def {n : ℕ} (P : PotentialOutcomes n) :
    IsBinaryOutcomes P =
      ∀ i : Fin n, ((P i).1 = 0 ∨ (P i).1 = 1) ∧ ((P i).2 = 0 ∨ (P i).2 = 1) := by
  simp only [IsBinaryOutcomes]

/-- Characterization of binary potential outcomes. -/
@[simp]
lemma isBinaryOutcomes_iff {n : ℕ} (P : PotentialOutcomes n) :
    IsBinaryOutcomes P ↔
      ∀ i : Fin n, ((P i).1 = 0 ∨ (P i).1 = 1) ∧ ((P i).2 = 0 ∨ (P i).2 = 1) := by
  simp only [IsBinaryOutcomes]

/-- Bounded potential outcomes predicate: `Y_i(1), Y_i(0) ∈ [L, U]` for every unit `i`. -/
def IsBoundedOutcomes {n : ℕ} (L U : ℝ) (P : PotentialOutcomes n) : Prop :=
  ∀ i : Fin n, (P i).1 ∈ Set.Icc L U ∧ (P i).2 ∈ Set.Icc L U

/-- Definitional unfolding of `IsBoundedOutcomes`. -/
lemma isBoundedOutcomes_def {n : ℕ} (L U : ℝ) (P : PotentialOutcomes n) :
    IsBoundedOutcomes L U P = ∀ i : Fin n, (P i).1 ∈ Set.Icc L U ∧ (P i).2 ∈ Set.Icc L U := by
  simp only [IsBoundedOutcomes]

/-- Characterization of bounded potential outcomes. -/
@[simp]
lemma isBoundedOutcomes_iff {n : ℕ} (L U : ℝ) (P : PotentialOutcomes n) :
    IsBoundedOutcomes L U P ↔ ∀ i : Fin n, (P i).1 ∈ Set.Icc L U ∧ (P i).2 ∈ Set.Icc L U := by
  simp only [IsBoundedOutcomes]

/-- Sample average treatment effect `τ = (1 / n) ∑_i (Y_i(1) - Y_i(0))`. -/
def sate {n : ℕ} (P : PotentialOutcomes n) : ℝ :=
  (∑ i : Fin n, ((P i).1 - (P i).2)) / n

/-- Definitional unfolding of `sate`. -/
lemma sate_def {n : ℕ} (P : PotentialOutcomes n) :
    sate P = (∑ i : Fin n, ((P i).1 - (P i).2)) / n := by
  simp only [sate]

/-- Evaluation lemma for `sate`. -/
@[simp]
lemma sate_apply {n : ℕ} (P : PotentialOutcomes n) :
    sate P = (∑ i : Fin n, ((P i).1 - (P i).2)) / n := by
  simp only [sate]

/-- Experimental design: a probability distribution on treatment vectors `Fin n → Bool`. -/
abbrev Design (n : ℕ) : Type := PMF (Fin n → Bool)

/-- Realized outcomes `Y_i = A_i Y_i(1) + (1 - A_i) Y_i(0)` under assignment `a`. -/
def observedOutcome {n : ℕ} (P : PotentialOutcomes n) (a : Fin n → Bool) (i : Fin n) : ℝ :=
  if a i then (P i).1 else (P i).2

/-- Definitional unfolding of `observedOutcome`. -/
lemma observedOutcome_def {n : ℕ} (P : PotentialOutcomes n) (a : Fin n → Bool) :
    observedOutcome P a = fun i ↦ if a i then (P i).1 else (P i).2 := by
  ext i; simp only [observedOutcome]

/-- Pointwise evaluation of `observedOutcome`. -/
@[simp]
lemma observedOutcome_apply {n : ℕ} (P : PotentialOutcomes n) (a : Fin n → Bool) (i : Fin n) :
    observedOutcome P a i = if a i then (P i).1 else (P i).2 := by
  simp only [observedOutcome]

/-- Estimator mapping treatment assignment `a` and observed outcomes `y` to a real estimate. -/
abbrev Estimator (n : ℕ) : Type := (Fin n → Bool) → (Fin n → ℝ) → ℝ

/-- Mean squared error risk `R_n(A, τHat)` at potential outcome configuration `P`. -/
def experimentRisk {n : ℕ} (A : Design n) (τHat : Estimator n) (P : PotentialOutcomes n) : ℝ :=
  ∑ a : Fin n → Bool, (A a).toReal * (τHat a (observedOutcome P a) - sate P) ^ 2

/-- Definitional unfolding of `experimentRisk`. -/
lemma experimentRisk_def {n : ℕ} (A : Design n) (τHat : Estimator n) (P : PotentialOutcomes n) :
    experimentRisk A τHat P =
      ∑ a : Fin n → Bool, (A a).toReal * (τHat a (observedOutcome P a) - sate P) ^ 2 := by
  simp only [experimentRisk]

/-- Evaluation of `experimentRisk`. -/
@[simp]
lemma experimentRisk_apply {n : ℕ} (A : Design n) (τHat : Estimator n) (P : PotentialOutcomes n) :
    experimentRisk A τHat P =
      ∑ a : Fin n → Bool, (A a).toReal * (τHat a (observedOutcome P a) - sate P) ^ 2 := by
  simp only [experimentRisk]

/-- Frequentist experimental risk is always nonnegative. -/
lemma experimentRisk_nonneg {n : ℕ} (A : Design n) (τHat : Estimator n) (P : PotentialOutcomes n) :
    0 ≤ experimentRisk A τHat P := by
  rw [experimentRisk_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Maximum risk over binary potential outcomes `{0, 1}^{2n}`. -/
def binaryMaxRisk {n : ℕ} (A : Design n) (τHat : Estimator n) : ℝ :=
  ⨆ P : {P : PotentialOutcomes n // IsBinaryOutcomes P}, experimentRisk A τHat P.1

/-- Definitional unfolding of `binaryMaxRisk`. -/
lemma binaryMaxRisk_def {n : ℕ} (A : Design n) (τHat : Estimator n) :
    binaryMaxRisk A τHat =
      ⨆ P : {P : PotentialOutcomes n // IsBinaryOutcomes P}, experimentRisk A τHat P.1 := by
  simp only [binaryMaxRisk]

/-- The set of binary potential outcome tables on `n` units is finite. -/
lemma finite_binaryOutcomes (n : ℕ) :
    Finite {P : PotentialOutcomes n // IsBinaryOutcomes P} := by
  let f : (Fin n → Bool × Bool) → {P : PotentialOutcomes n // IsBinaryOutcomes P} :=
    fun b ↦ ⟨fun i ↦ (if (b i).1 then 1 else 0, if (b i).2 then 1 else 0), fun i ↦ by
      cases (b i).1 <;> cases (b i).2 <;> simp⟩
  refine Finite.of_surjective f fun ⟨P, hP⟩ ↦ ?_
  refine ⟨fun i ↦ (decide ((P i).1 = 1), decide ((P i).2 = 1)), Subtype.ext <| funext fun i ↦ ?_⟩
  rcases hP i with ⟨h1 | h1, h2 | h2⟩
  all_goals exact Prod.ext (by simp [f, h1]) (by simp [f, h2])

/-- Binary minimax risk `inf_{A, τHat} sup_{P ∈ {0, 1}^{2n}} R_n(A, τHat)`. -/
def binaryMinimaxRisk (n : ℕ) : ℝ :=
  ⨅ (A : Design n) (τHat : Estimator n), binaryMaxRisk A τHat

/-- Definitional unfolding of `binaryMinimaxRisk`. -/
lemma binaryMinimaxRisk_def (n : ℕ) :
    binaryMinimaxRisk n = ⨅ (A : Design n) (τHat : Estimator n), binaryMaxRisk A τHat := by
  simp only [binaryMinimaxRisk]

/-- Maximum risk over bounded potential outcomes `[L, U]^{2n}` in `ℝ≥0∞`. -/
def boundedMaxRisk {n : ℕ} (L U : ℝ) (A : Design n) (τHat : Estimator n) : ℝ≥0∞ :=
  ⨆ P : {P : PotentialOutcomes n // IsBoundedOutcomes L U P},
    ENNReal.ofReal (experimentRisk A τHat P.1)

/-- Definitional unfolding of `boundedMaxRisk`. -/
lemma boundedMaxRisk_def {n : ℕ} (L U : ℝ) (A : Design n) (τHat : Estimator n) :
    boundedMaxRisk L U A τHat =
      ⨆ P : {P : PotentialOutcomes n // IsBoundedOutcomes L U P},
        ENNReal.ofReal (experimentRisk A τHat P.1) := by
  simp only [boundedMaxRisk]

/-- Minimax risk over bounded potential outcomes `[L, U]^{2n}` in `ℝ≥0∞`. -/
def boundedMinimaxRisk (n : ℕ) (L U : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Design n) (τHat : Estimator n), boundedMaxRisk L U A τHat

/-- Definitional unfolding of `boundedMinimaxRisk`. -/
lemma boundedMinimaxRisk_def (n : ℕ) (L U : ℝ) :
    boundedMinimaxRisk n L U =
      ⨅ (A : Design n) (τHat : Estimator n), boundedMaxRisk L U A τHat := by
  simp only [boundedMinimaxRisk]

/-- Procedure `(A₁, τ₁)` dominates `(A₂, τ₂)` on binary outcomes `{0, 1}^{2n}`. -/
def Dominates {n : ℕ} (A₁ : Design n) (τ₁ : Estimator n)
    (A₂ : Design n) (τ₂ : Estimator n) : Prop :=
  (∀ P : PotentialOutcomes n, IsBinaryOutcomes P →
    experimentRisk A₁ τ₁ P ≤ experimentRisk A₂ τ₂ P) ∧
  ∃ P₀ : PotentialOutcomes n, IsBinaryOutcomes P₀ ∧
    experimentRisk A₁ τ₁ P₀ < experimentRisk A₂ τ₂ P₀

/-- Definitional unfolding of `Dominates`. -/
lemma dominates_def {n : ℕ} (A₁ : Design n) (τ₁ : Estimator n)
    (A₂ : Design n) (τ₂ : Estimator n) :
    Dominates A₁ τ₁ A₂ τ₂ =
      ((∀ P : PotentialOutcomes n, IsBinaryOutcomes P →
        experimentRisk A₁ τ₁ P ≤ experimentRisk A₂ τ₂ P) ∧
      ∃ P₀ : PotentialOutcomes n, IsBinaryOutcomes P₀ ∧
        experimentRisk A₁ τ₁ P₀ < experimentRisk A₂ τ₂ P₀) := by
  simp only [Dominates]

/-- Characterization of procedure dominance. -/
@[simp]
lemma dominates_iff {n : ℕ} (A₁ : Design n) (τ₁ : Estimator n)
    (A₂ : Design n) (τ₂ : Estimator n) :
    Dominates A₁ τ₁ A₂ τ₂ ↔
      (∀ P : PotentialOutcomes n, IsBinaryOutcomes P →
        experimentRisk A₁ τ₁ P ≤ experimentRisk A₂ τ₂ P) ∧
      ∃ P₀ : PotentialOutcomes n, IsBinaryOutcomes P₀ ∧
        experimentRisk A₁ τ₁ P₀ < experimentRisk A₂ τ₂ P₀ := by
  simp only [Dominates]

/-- Admissibility of a procedure `(A, τHat)` over binary potential outcomes `{0, 1}^{2n}`. -/
def IsAdmissibleProcedure {n : ℕ} (A : Design n) (τHat : Estimator n) : Prop :=
  ¬ ∃ (A' : Design n) (τ' : Estimator n), Dominates A' τ' A τHat

/-- Definitional unfolding of `IsAdmissibleProcedure`. -/
lemma isAdmissibleProcedure_def {n : ℕ} (A : Design n) (τHat : Estimator n) :
    IsAdmissibleProcedure A τHat =
      ¬ ∃ (A' : Design n) (τ' : Estimator n), Dominates A' τ' A τHat := by
  simp only [IsAdmissibleProcedure]

/-- Characterization of procedure admissibility. -/
@[simp]
lemma isAdmissibleProcedure_iff {n : ℕ} (A : Design n) (τHat : Estimator n) :
    IsAdmissibleProcedure A τHat ↔
      ¬ ∃ (A' : Design n) (τ' : Estimator n), Dominates A' τ' A τHat := by
  simp only [IsAdmissibleProcedure]

/-! ### Section 2: Class-Variable Transformation, Reduced Model, and Appendix A -/

/-- Class-variable transformation `S_i = A_i Y_i + (1 - A_i)(1 - Y_i)`. -/
def classVar {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if a i then y i else 1 - y i

/-- Definitional unfolding of `classVar`. -/
lemma classVar_def {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    classVar a y = fun i ↦ if a i then y i else 1 - y i := by
  ext i; simp only [classVar]

/-- Pointwise evaluation of `classVar`. -/
@[simp]
lemma classVar_apply {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) (i : Fin n) :
    classVar a y i = if a i then y i else 1 - y i := by
  simp only [classVar]

/-- Integer count of coordinates where `classVar a y i = 1`, valued in `Fin (n + 1)`. -/
def classVarCount {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) : Fin (n + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun i : Fin n ↦ classVar a y i = 1).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Definitional unfolding of `classVarCount`. -/
lemma classVarCount_def {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    (classVarCount a y : ℕ) =
      @Finset.card (Fin n) (@Finset.filter (Fin n) (fun i ↦ classVar a y i = 1)
        (Classical.decPred _) Finset.univ) := by
  simp only [classVarCount]

/-- On binary outcomes `y_i ∈ {0, 1}`, `classVarCount a y` equals `∑ i, classVar a y i`. -/
lemma classVarCount_eq_sum {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 0 ∨ y i = 1) :
    ((classVarCount a y : ℕ) : ℝ) = ∑ i : Fin n, classVar a y i := by
  classical
  rw [classVarCount_def]
  have hcast :
      ((@Finset.card (Fin n) (@Finset.filter (Fin n) (fun i ↦ classVar a y i = 1)
        (Classical.decPred _) Finset.univ) : ℕ) : ℝ) =
        ∑ i : Fin n, if classVar a y i = 1 then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]; simp
  rw [hcast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hy i with hi | hi <;> cases ha : a i <;> simp [classVar_apply, hi, ha]

/-- Single-coordinate reduced observation distribution given `Δ ∈ {-1, 0, 1}` encoded by
`Fin 3` (`0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`). -/
def iteStepPMF (δ : Fin 3) : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ match δ with
      | 0 => if b then 0 else 1
      | 1 => (2 : ℝ≥0∞)⁻¹
      | 2 => if b then 1 else 0)
    (by
      fin_cases δ
      · simp
      · simp only [Fintype.sum_bool]
        rw [← two_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      · simp)

/-- Pointwise evaluation of `iteStepPMF` at `0`. -/
@[simp]
lemma iteStepPMF_zero (b : Bool) : iteStepPMF 0 b = if b then 0 else 1 := by
  simp only [iteStepPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `iteStepPMF` at `1`. -/
@[simp]
lemma iteStepPMF_one (b : Bool) : iteStepPMF 1 b = (2 : ℝ≥0∞)⁻¹ := by
  simp only [iteStepPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `iteStepPMF` at `2`. -/
@[simp]
lemma iteStepPMF_two (b : Bool) : iteStepPMF 2 b = if b then 1 else 0 := by
  simp only [iteStepPMF, PMF.ofFintype_apply]

private lemma sum_iteObsPMF_prod {n : ℕ} (Δ : Fin n → Fin 3) :
    ∑ s : Fin n → Bool, ∏ i : Fin n, iteStepPMF (Δ i) (s i) = 1 := by
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦ iteStepPMF (Δ i) b]
  exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (PMF.tsum_coe _)

/-- Joint observation distribution of `(S_1, …, S_n)` given `Δ ∈ {-1, 0, 1}^n` (`Fin n → Fin 3`). -/
def iteObsPMF {n : ℕ} (Δ : Fin n → Fin 3) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun s ↦ ∏ i : Fin n, iteStepPMF (Δ i) (s i)) (sum_iteObsPMF_prod Δ)

/-- Pointwise evaluation of `iteObsPMF`. -/
@[simp]
lemma iteObsPMF_apply {n : ℕ} (Δ : Fin n → Fin 3) (s : Fin n → Bool) :
    iteObsPMF Δ s = ∏ i : Fin n, iteStepPMF (Δ i) (s i) := by
  simp only [iteObsPMF, PMF.ofFintype_apply]

/-- Estimand `(1 / n) ∑_i Δ_i` for the coordinate-wise intermediate model `Δ : Fin n → Fin 3`. -/
def iteEstimand {n : ℕ} (Δ : Fin n → Fin 3) : ℝ :=
  (∑ i : Fin n, ((Δ i : ℤ) - 1 : ℝ)) / n

/-- Definitional unfolding of `iteEstimand`. -/
lemma iteEstimand_def {n : ℕ} (Δ : Fin n → Fin 3) :
    iteEstimand Δ = (∑ i : Fin n, ((Δ i : ℤ) - 1 : ℝ)) / n := by
  simp only [iteEstimand]

/-- Evaluation of `iteEstimand`. -/
@[simp]
lemma iteEstimand_apply {n : ℕ} (Δ : Fin n → Fin 3) :
    iteEstimand Δ = (∑ i : Fin n, ((Δ i : ℤ) - 1 : ℝ)) / n := by
  simp only [iteEstimand]

/-- Minimax risk `r_n^*` of the intermediate `S_1, …, S_n` model. -/
def intermediateMinimaxRisk (n : ℕ) : ℝ :=
  ProbabilityTheory.finiteQuadMinimaxValue (@iteObsPMF n) (@iteEstimand n)

/-- Definitional unfolding of `intermediateMinimaxRisk`. -/
lemma intermediateMinimaxRisk_def (n : ℕ) :
    intermediateMinimaxRisk n =
      ProbabilityTheory.finiteQuadMinimaxValue (@iteObsPMF n) (@iteEstimand n) := by
  simp only [intermediateMinimaxRisk]

/-- Parameter point `(p, q, r) ∈ ℐ_n = {(p, q, r) ∈ ℕ^3 : p + q + r = n}` of the reduced
binomial experiment. -/
@[ext]
structure ReducedPoint (n : ℕ) : Type where
  /-- Number of units with individual treatment effect `+1`. -/
  p : ℕ
  /-- Number of units with individual treatment effect `-1`. -/
  q : ℕ
  /-- Number of units with individual treatment effect `0`. -/
  r : ℕ
  /-- Total population size constraint `p + q + r = n`. -/
  sum_eq : p + q + r = n
deriving DecidableEq

instance instFiniteReducedPoint (n : ℕ) : Finite (ReducedPoint n) :=
  Finite.of_injective
    (fun s : ReducedPoint n ↦
      ((⟨s.p, by have := s.sum_eq; omega⟩ : Fin (n + 1)),
       (⟨s.q, by have := s.sum_eq; omega⟩ : Fin (n + 1)),
       (⟨s.r, by have := s.sum_eq; omega⟩ : Fin (n + 1))))
    fun a b h ↦ by
      have hp : a.p = b.p := congrArg (fun x ↦ x.1.1) h
      have hq : a.q = b.q := congrArg (fun x ↦ x.2.1.1) h
      have hr : a.r = b.r := congrArg (fun x ↦ x.2.2.1) h
      exact ReducedPoint.ext hp hq hr

instance instFintypeReducedPoint (n : ℕ) : Fintype (ReducedPoint n) :=
  Fintype.ofFinite (ReducedPoint n)

instance instNonemptyReducedPoint (n : ℕ) : Nonempty (ReducedPoint n) :=
  ⟨⟨0, 0, n, by omega⟩⟩

/-- Estimand `(p - q) / n` in the reduced binomial model. -/
def reducedEstimand {n : ℕ} (s : ReducedPoint n) : ℝ :=
  ((s.p : ℝ) - (s.q : ℝ)) / n

/-- Definitional unfolding of `reducedEstimand`. -/
lemma reducedEstimand_def {n : ℕ} (s : ReducedPoint n) :
    reducedEstimand s = ((s.p : ℝ) - (s.q : ℝ)) / n := by
  simp only [reducedEstimand]

/-- Evaluation of `reducedEstimand`. -/
@[simp]
lemma reducedEstimand_apply {n : ℕ} (s : ReducedPoint n) :
    reducedEstimand s = ((s.p : ℝ) - (s.q : ℝ)) / n := by
  simp only [reducedEstimand]

/-- Unnormalized estimand `p - q` in the reduced binomial model. -/
def unnormReducedEstimand {n : ℕ} (s : ReducedPoint n) : ℝ :=
  (s.p : ℝ) - (s.q : ℝ)

/-- Definitional unfolding of `unnormReducedEstimand`. -/
lemma unnormReducedEstimand_def {n : ℕ} (s : ReducedPoint n) :
    unnormReducedEstimand s = (s.p : ℝ) - (s.q : ℝ) := by
  simp only [unnormReducedEstimand]

/-- Evaluation of `unnormReducedEstimand`. -/
@[simp]
lemma unnormReducedEstimand_apply {n : ℕ} (s : ReducedPoint n) :
    unnormReducedEstimand s = (s.p : ℝ) - (s.q : ℝ) := by
  simp only [unnormReducedEstimand]

private lemma sum_shiftedBinomial (n p r : ℕ) (hpr : p + r ≤ n) :
    ∑ k : Fin (n + 1),
      (if p ≤ k.1 ∧ k.1 ≤ p + r then
        ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k.1 - p) : ℝ≥0∞) else 0) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    if p ≤ k ∧ k ≤ p + r then ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k - p) : ℝ≥0∞) else 0)]
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (if p ≤ k ∧ k ≤ p + r then ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k - p) : ℝ≥0∞) else 0) =
      ∑ k ∈ Finset.Icc p (p + r),
        ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k - p) : ℝ≥0∞) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp; omega) fun k _ ↦ rfl
  rw [hsub]
  have hshift :
      ∑ j ∈ Finset.range (r + 1), ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose j : ℝ≥0∞) =
        ∑ k ∈ Finset.Icc p (p + r), ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k - p) : ℝ≥0∞) := by
    refine Finset.sum_bij (fun j _ ↦ p + j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      (fun k hk ↦ ⟨k - p, ?_, ?_⟩) (fun j _ ↦ ?_)
    · simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]; omega
    · omega
    · simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_Icc] at hk; omega
    · simp
  rw [← hshift, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- Shifted binomial distribution `p + Bin(r, 1/2)` on `{0, …, n}` when `p + r ≤ n`. -/
def shiftedBinomialPMF (n p r : ℕ) (hpr : p + r ≤ n) : PMF (Fin (n + 1)) :=
  PMF.ofFintype
    (fun k : Fin (n + 1) ↦
      if p ≤ k.1 ∧ k.1 ≤ p + r then
        ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k.1 - p) : ℝ≥0∞)
      else 0)
    (sum_shiftedBinomial n p r hpr)

/-- Definitional unfolding of `shiftedBinomialPMF`. -/
lemma shiftedBinomialPMF_def (n p r : ℕ) (hpr : p + r ≤ n) (k : Fin (n + 1)) :
    shiftedBinomialPMF n p r hpr k =
      if p ≤ k.1 ∧ k.1 ≤ p + r then
        ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k.1 - p) : ℝ≥0∞)
      else 0 := by
  simp only [shiftedBinomialPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `shiftedBinomialPMF` in `ℝ`. -/
@[simp]
lemma shiftedBinomialPMF_toReal_apply (n p r : ℕ) (hpr : p + r ≤ n) (k : Fin (n + 1)) :
    (shiftedBinomialPMF n p r hpr k).toReal =
      if p ≤ k.1 ∧ k.1 ≤ p + r then (2 : ℝ) ^ (-(r : ℤ)) * (r.choose (k.1 - p) : ℝ) else 0 := by
  rw [shiftedBinomialPMF_def]
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast, inv_eq_one_div, one_div, ← zpow_natCast, ← zpow_neg]
  · simp

/-- Observation distribution `X ~ p + Bin(r, 1/2)` in the reduced model. -/
def reducedObsPMF {n : ℕ} (s : ReducedPoint n) : PMF (Fin (n + 1)) :=
  shiftedBinomialPMF n s.p s.r (by have := s.sum_eq; omega)

/-- Definitional unfolding of `reducedObsPMF`. -/
lemma reducedObsPMF_def {n : ℕ} (s : ReducedPoint n) :
    reducedObsPMF s = shiftedBinomialPMF n s.p s.r (by have := s.sum_eq; omega) := by
  simp only [reducedObsPMF]

/-- Risk `R_s(f)` in the reduced binomial model. -/
def reducedRisk {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ReducedPoint n) : ℝ :=
  ProbabilityTheory.finiteQuadRisk reducedObsPMF reducedEstimand f s

/-- Definitional unfolding of `reducedRisk`. -/
lemma reducedRisk_def {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ReducedPoint n) :
    reducedRisk f s = ProbabilityTheory.finiteQuadRisk reducedObsPMF reducedEstimand f s := by
  simp only [reducedRisk]

/-- Evaluation of `reducedRisk`. -/
@[simp]
lemma reducedRisk_apply {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ReducedPoint n) :
    reducedRisk f s =
      ∑ k : Fin (n + 1), (reducedObsPMF s k).toReal * (f k - reducedEstimand s) ^ 2 := by
  rw [reducedRisk_def, ProbabilityTheory.finiteQuadRisk_apply]

/-- Unnormalized risk in the reduced binomial model. -/
def unnormReducedRisk {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ReducedPoint n) : ℝ :=
  ProbabilityTheory.finiteQuadRisk reducedObsPMF unnormReducedEstimand f s

/-- Definitional unfolding of `unnormReducedRisk`. -/
lemma unnormReducedRisk_def {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ReducedPoint n) :
    unnormReducedRisk f s =
      ProbabilityTheory.finiteQuadRisk reducedObsPMF unnormReducedEstimand f s := by
  simp only [unnormReducedRisk]

/-- Evaluation of `unnormReducedRisk`. -/
@[simp]
lemma unnormReducedRisk_apply {n : ℕ} (f : Fin (n + 1) → ℝ) (s : ReducedPoint n) :
    unnormReducedRisk f s =
      ∑ k : Fin (n + 1), (reducedObsPMF s k).toReal * (f k - unnormReducedEstimand s) ^ 2 := by
  rw [unnormReducedRisk_def, ProbabilityTheory.finiteQuadRisk_apply]

/-- Minimax risk `ρ_n^*` of the reduced binomial model. -/
def reducedMinimaxRisk (n : ℕ) : ℝ :=
  ProbabilityTheory.finiteQuadMinimaxValue (@reducedObsPMF n) (@reducedEstimand n)

/-- Definitional unfolding of `reducedMinimaxRisk`. -/
lemma reducedMinimaxRisk_def (n : ℕ) :
    reducedMinimaxRisk n =
      ProbabilityTheory.finiteQuadMinimaxValue (@reducedObsPMF n) (@reducedEstimand n) := by
  simp only [reducedMinimaxRisk]

/-- Unnormalized minimax risk `M_n^*` of the reduced binomial model. -/
def unnormalizedMinimaxRisk (n : ℕ) : ℝ :=
  ProbabilityTheory.finiteQuadMinimaxValue (@reducedObsPMF n) (@unnormReducedEstimand n)

/-- Definitional unfolding of `unnormalizedMinimaxRisk`. -/
lemma unnormalizedMinimaxRisk_def (n : ℕ) :
    unnormalizedMinimaxRisk n =
      ProbabilityTheory.finiteQuadMinimaxValue (@reducedObsPMF n) (@unnormReducedEstimand n) := by
  simp only [unnormalizedMinimaxRisk]

/-- Estimator `f(∑_i S_i)` on `(A, Y)` constructed from a reduced-model function `f`. -/
def optEstimator {n : ℕ} (f : Fin (n + 1) → ℝ) : Estimator n :=
  fun a y ↦ f (classVarCount a y)

/-- Definitional unfolding of `optEstimator`. -/
lemma optEstimator_def {n : ℕ} (f : Fin (n + 1) → ℝ) :
    optEstimator f = fun a y ↦ f (classVarCount a y) := by
  ext a y; simp only [optEstimator]

/-- Pointwise evaluation of `optEstimator`. -/
@[simp]
lemma optEstimator_apply {n : ℕ} (f : Fin (n + 1) → ℝ) (a : Fin n → Bool) (y : Fin n → ℝ) :
    optEstimator f a y = f (classVarCount a y) := by
  simp only [optEstimator]

/-- Conditional Bernoulli-mixture estimator `(U - L) * E[f(∑_i B_i) | S]` for bounded potential
outcomes in `[L, U]`. -/
def bernoulliMixEstimator {n : ℕ} (L U : ℝ) (f : Fin (n + 1) → ℝ) : Estimator n :=
  fun a y ↦
    (U - L) * ∑ b : Fin n → Bool,
      (∏ i : Fin n,
        if b i then max 0 (min 1 (classVar a (fun j ↦ (y j - L) / (U - L)) i))
        else 1 - max 0 (min 1 (classVar a (fun j ↦ (y j - L) / (U - L)) i))) *
      f ⟨(Finset.univ.filter fun i ↦ b i).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Pointwise evaluation of `bernoulliMixEstimator`. -/
lemma bernoulliMixEstimator_apply {n : ℕ} (L U : ℝ) (f : Fin (n + 1) → ℝ)
    (a : Fin n → Bool) (y : Fin n → ℝ) :
    bernoulliMixEstimator L U f a y =
      (U - L) * ∑ b : Fin n → Bool,
        (∏ i : Fin n,
          if b i then max 0 (min 1 (classVar a (fun j ↦ (y j - L) / (U - L)) i))
          else 1 - max 0 (min 1 (classVar a (fun j ↦ (y j - L) / (U - L)) i))) *
        f ⟨(Finset.univ.filter fun i ↦ b i).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ := by
  simp only [bernoulliMixEstimator]

/-- Marginal observation probability `a_k(π) = ∑_s π_s P_s(k)` in Appendix A. -/
def dualMarginal {n : ℕ} (π : PMF (ReducedPoint n)) (k : Fin (n + 1)) : ℝ :=
  ProbabilityTheory.finiteQuadMarginal reducedObsPMF π k

/-- Definitional unfolding of `dualMarginal`. -/
lemma dualMarginal_def {n : ℕ} (π : PMF (ReducedPoint n)) (k : Fin (n + 1)) :
    dualMarginal π k = ProbabilityTheory.finiteQuadMarginal reducedObsPMF π k := by
  simp only [dualMarginal]

/-- Numerator `b_k(π) = ∑_s π_s θ_s P_s(k)` for the posterior mean in Appendix A. -/
def dualWeightedSum {n : ℕ} (π : PMF (ReducedPoint n)) (k : Fin (n + 1)) : ℝ :=
  ∑ s : ReducedPoint n, (π s).toReal * reducedEstimand s * (reducedObsPMF s k).toReal

/-- Definitional unfolding of `dualWeightedSum`. -/
lemma dualWeightedSum_def {n : ℕ} (π : PMF (ReducedPoint n)) (k : Fin (n + 1)) :
    dualWeightedSum π k =
      ∑ s : ReducedPoint n, (π s).toReal * reducedEstimand s * (reducedObsPMF s k).toReal := by
  simp only [dualWeightedSum]

/-- Second moment `c(π) = ∑_s π_s θ_s^2` in Appendix A. -/
def dualSecondMoment {n : ℕ} (π : PMF (ReducedPoint n)) : ℝ :=
  ∑ s : ReducedPoint n, (π s).toReal * reducedEstimand s ^ 2

/-- Definitional unfolding of `dualSecondMoment`. -/
lemma dualSecondMoment_def {n : ℕ} (π : PMF (ReducedPoint n)) :
    dualSecondMoment π = ∑ s : ReducedPoint n, (π s).toReal * reducedEstimand s ^ 2 := by
  simp only [dualSecondMoment]

/-- Explicit Bayes risk objective `B_n(π) = c(π) - ∑_{a_k(π) > 0} b_k(π)^2 / a_k(π)`. -/
def dualBayesRisk {n : ℕ} (π : PMF (ReducedPoint n)) : ℝ :=
  dualSecondMoment π -
    ∑ k : Fin (n + 1),
      if 0 < dualMarginal π k then dualWeightedSum π k ^ 2 / dualMarginal π k else 0

/-- Definitional unfolding of `dualBayesRisk`. -/
lemma dualBayesRisk_def {n : ℕ} (π : PMF (ReducedPoint n)) :
    dualBayesRisk π =
      dualSecondMoment π -
        ∑ k : Fin (n + 1),
          if 0 < dualMarginal π k then dualWeightedSum π k ^ 2 / dualMarginal π k else 0 := by
  simp only [dualBayesRisk]

/-! ### Section 3: Airy Ground State, Second-Order Shrinkage, and Rademacher Sums -/

/-- Second-order minimax constant `C_A = -4^{1/3} a_1'`, where `a_1'` is the largest negative
zero of `Ai'`. -/
def airyMinimaxConst : ℝ :=
  (4 : ℝ) ^ (1 / 3 : ℝ) * Real.derivAiryAiNegZero 1

/-- Definitional unfolding of `airyMinimaxConst`. -/
lemma airyMinimaxConst_def :
    airyMinimaxConst = (4 : ℝ) ^ (1 / 3 : ℝ) * Real.derivAiryAiNegZero 1 := by
  simp only [airyMinimaxConst]

/-- Airy ground-state eigenfunction `φ_A(t)` normalized by `∫_0^∞ φ_A(t)^2 dt = 1`. -/
def airyGroundState (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.airySchrodingerEigenfun (1 / 4) 1 t

/-- Definitional unfolding of `airyGroundState`. -/
lemma airyGroundState_def (t : ℝ) :
    airyGroundState t = Real.sqrt 2 * Real.airySchrodingerEigenfun (1 / 4) 1 t := by
  simp only [airyGroundState]

/-- Second-order shrinkage perturbation `h_A(t) = -2 φ_A'(t) / φ_A(t)`. -/
def airyShrinkage (t : ℝ) : ℝ :=
  -2 * deriv airyGroundState t / airyGroundState t

/-- Definitional unfolding of `airyShrinkage`. -/
lemma airyShrinkage_def (t : ℝ) :
    airyShrinkage t = -2 * deriv airyGroundState t / airyGroundState t := by
  simp only [airyShrinkage]

/-- Second-order minimax candidate estimator `τHat_n^A(X) = X/n - n^{-2/3} h_A(X / n^{2/3})`. -/
def airyEstimator (n : ℕ) (x : ℝ) : ℝ :=
  x / n - (n : ℝ) ^ (-2 / 3 : ℝ) * airyShrinkage (x / (n : ℝ) ^ (2 / 3 : ℝ))

/-- Definitional unfolding of `airyEstimator`. -/
lemma airyEstimator_def (n : ℕ) (x : ℝ) :
    airyEstimator n x =
      x / n - (n : ℝ) ^ (-2 / 3 : ℝ) * airyShrinkage (x / (n : ℝ) ^ (2 / 3 : ℝ)) := by
  simp only [airyEstimator]

/-- Reparameterized parameter space `Θ_n = {(θ, r) : 0 ≤ r ≤ n, |θ| + r ≤ n, θ + r ≡ n mod 2}`. -/
@[ext]
structure SignedPoint (n : ℕ) : Type where
  /-- Signed treatment effect sum `θ = p - q`. -/
  theta : ℤ
  /-- Number of zero-ITE units `r`. -/
  r : ℕ
  /-- Upper bound `r ≤ n`. -/
  r_le : r ≤ n
  /-- Simplex bound `|θ| + r ≤ n`. -/
  abs_add_le : |theta| + (r : ℤ) ≤ n
  /-- Parity congruence `θ + r ≡ n mod 2`. -/
  parity_eq : (theta + (r : ℤ)) % 2 = (n : ℤ) % 2
deriving DecidableEq

instance instFiniteSignedPoint (n : ℕ) : Finite (SignedPoint n) :=
  Finite.of_injective
    (fun p : SignedPoint n ↦
      ((⟨p.theta, by
        have h := p.abs_add_le
        have hr : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
        rw [Finset.mem_Icc]
        exact abs_le.mp (by omega)⟩ : Finset.Icc (-(n : ℤ)) n),
       (⟨p.r, Nat.lt_succ_of_le p.r_le⟩ : Fin (n + 1))))
    fun a b h ↦ by
      have ht : a.theta = b.theta := congrArg (fun x ↦ x.1.1) h
      have hr : a.r = b.r := congrArg (fun x ↦ x.2.1) h
      exact SignedPoint.ext ht hr

instance instFintypeSignedPoint (n : ℕ) : Fintype (SignedPoint n) :=
  Fintype.ofFinite (SignedPoint n)

instance instNonemptySignedPoint (n : ℕ) : Nonempty (SignedPoint n) :=
  ⟨⟨0, n, le_rfl, by simp, by simp⟩⟩

/-- Single Rademacher step `±1` with equal probability `1/2` valued in `ℤ`. -/
def rademacherStepPMF : PMF ℤ :=
  PMF.ofFinset
    (fun z : ℤ ↦ if z = 1 ∨ z = -1 then (2 : ℝ≥0∞)⁻¹ else 0)
    ({1, -1} : Finset ℤ)
    (by
      rw [Finset.sum_pair (by norm_num)]
      simp only [true_or, or_true, ↓reduceIte]
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [hz.1, hz.2])

/-- Pointwise evaluation of `rademacherStepPMF`. -/
@[simp]
lemma rademacherStepPMF_apply (z : ℤ) :
    rademacherStepPMF z = if z = 1 ∨ z = -1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  simp only [rademacherStepPMF, PMF.ofFinset_apply]

/-- Distribution of the sum `U_r = ∑_{i=1}^r ε_i` of `r` i.i.d. Rademacher variables in `ℤ`. -/
def rademacherSumPMF : ℕ → PMF ℤ
  | 0 => PMF.pure 0
  | r + 1 => (rademacherSumPMF r).bind fun u ↦ rademacherStepPMF.map fun e ↦ u + e

/-- Evaluation of `rademacherSumPMF 0`. -/
@[simp]
lemma rademacherSumPMF_zero : rademacherSumPMF 0 = PMF.pure 0 := by
  simp [rademacherSumPMF]

/-- Recursion relation for `rademacherSumPMF (r + 1)`. -/
lemma rademacherSumPMF_succ (r : ℕ) :
    rademacherSumPMF (r + 1) =
      (rademacherSumPMF r).bind fun u ↦ rademacherStepPMF.map fun e ↦ u + e := by
  simp [rademacherSumPMF]

/-- Observation law `X = θ + U_r` for `(θ, r) ∈ Θ_n`. -/
def secondOrderObsPMF {n : ℕ} (p : SignedPoint n) : PMF ℤ :=
  (rademacherSumPMF p.r).map fun u ↦ p.theta + u

/-- Definitional unfolding of `secondOrderObsPMF`. -/
lemma secondOrderObsPMF_def {n : ℕ} (p : SignedPoint n) :
    secondOrderObsPMF p = (rademacherSumPMF p.r).map fun u ↦ p.theta + u := by
  simp only [secondOrderObsPMF]

/-- Frequentist risk of an estimator `δ : ℝ → ℝ` at `(θ, r) ∈ Θ_n`. -/
def secondOrderRisk (n : ℕ) (δ : ℝ → ℝ) (p : SignedPoint n) : ℝ :=
  ∑' x : ℤ, (secondOrderObsPMF p x).toReal * (δ (x : ℝ) - (p.theta : ℝ) / n) ^ 2

/-- Definitional unfolding of `secondOrderRisk`. -/
lemma secondOrderRisk_def (n : ℕ) (δ : ℝ → ℝ) (p : SignedPoint n) :
    secondOrderRisk n δ p =
      ∑' x : ℤ, (secondOrderObsPMF p x).toReal * (δ (x : ℝ) - (p.theta : ℝ) / n) ^ 2 := by
  simp only [secondOrderRisk]

/-- Unnormalized Airy prior weight `Q(k / n^{2/3}) = φ_A(k / n^{2/3})^2`. -/
def airyPriorMass (n k : ℕ) : ℝ :=
  airyGroundState ((k : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2

/-- Definitional unfolding of `airyPriorMass`. -/
lemma airyPriorMass_def (n k : ℕ) :
    airyPriorMass n k = airyGroundState ((k : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
  simp only [airyPriorMass]

/-- Normalization sum `Z_n = ∑_{k=0}^n Q(k / n^{2/3})`. -/
def airyPriorNorm (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), airyPriorMass n k

/-- Definitional unfolding of `airyPriorNorm`. -/
lemma airyPriorNorm_def (n : ℕ) :
    airyPriorNorm n = ∑ k ∈ Finset.range (n + 1), airyPriorMass n k := by
  simp only [airyPriorNorm]

/-- Probability vector `ρ_{n,k} = Q(k / n^{2/3}) / Z_n` on `{0, …, n}`. -/
def airyPriorRho (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  airyPriorMass n k.1 / airyPriorNorm n

/-- Definitional unfolding of `airyPriorRho`. -/
lemma airyPriorRho_def (n : ℕ) (k : Fin (n + 1)) :
    airyPriorRho n k = airyPriorMass n k.1 / airyPriorNorm n := by
  simp only [airyPriorRho]

/-- Symmetric boundary prior `Π_n` on `Θ_n` induced by a probability vector `ρ` on `{0, …, n}`:
`Π_n((0, n)) = ρ_0` and `Π_n((k, n - k)) = Π_n((-k, n - k)) = ρ_k / 2` for `1 ≤ k ≤ n`. -/
def symmetricPriorPMF (n : ℕ) (ρ : Fin (n + 1) → ℝ) (hρ : ProbabilityTheory.IsProbDist ρ) :
    PMF (SignedPoint n) := by
  classical
  let w : SignedPoint n → ℝ := fun p ↦
    if p.r = n - p.theta.natAbs then
      if p.theta = 0 then ρ 0
      else ρ ⟨p.theta.natAbs, by
        have h1 := p.abs_add_le
        have h2 : (p.theta.natAbs : ℤ) = |p.theta| := Int.natCast_natAbs _
        have h3 : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
        omega⟩ / 2
    else 0
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p ↦ by
    dsimp only [w]
    split_ifs
    · exact hρ.nonneg 0
    · exact div_nonneg (hρ.nonneg _) (by norm_num)
    · exact le_rfl
  have hw_sum : ∑ p : SignedPoint n, w p = 1 := by
    let p0 : SignedPoint n := ⟨0, n, le_rfl, by simp, by simp⟩
    let posP : Fin n → SignedPoint n := fun j ↦
      ⟨(j.1 + 1 : ℕ), n - (j.1 + 1), Nat.sub_le _ _, by
        have hj : j.1 + 1 ≤ n := j.isLt
        rw [abs_of_nonneg (by positivity)]
        omega, by
        have hj : j.1 + 1 ≤ n := j.isLt
        omega⟩
    let negP : Fin n → SignedPoint n := fun j ↦
      ⟨-((j.1 + 1 : ℕ) : ℤ), n - (j.1 + 1), Nat.sub_le _ _, by
        have hj : j.1 + 1 ≤ n := j.isLt
        rw [abs_neg, abs_of_nonneg (by positivity)]
        omega, by
        have hj : j.1 + 1 ≤ n := j.isLt
        have heq : -((j.1 + 1 : ℕ) : ℤ) + ((n - (j.1 + 1) : ℕ) : ℤ) =
            (n : ℤ) + 2 * (-(j.1 : ℤ) - 1) := by omega
        rw [heq, Int.add_mul_emod_self_left]⟩
    have hw_support : ∀ p : SignedPoint n,
        w p ≠ 0 → p = p0 ∨ (∃ j : Fin n, p = posP j) ∨ (∃ j : Fin n, p = negP j) := by
      intro p hp
      dsimp only [w] at hp
      split_ifs at hp with hr h0
      · left; exact SignedPoint.ext h0 (by rw [hr, h0]; simp [p0])
      · right
        have hpos : 0 < p.theta.natAbs := Int.natAbs_pos.mpr h0
        have habs : (p.theta.natAbs : ℤ) = |p.theta| := Int.natCast_natAbs _
        have hle : p.theta.natAbs ≤ n := by
          have := p.abs_add_le
          have : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
          omega
        let j : Fin n := ⟨p.theta.natAbs - 1, by omega⟩
        have hjp : j.1 + 1 = p.theta.natAbs := by simp [j]; omega
        rcases Int.natAbs_eq p.theta with hsign | hsign
        · left; refine ⟨j, SignedPoint.ext ?_ ?_⟩
          · simp [posP, hjp, hsign.symm]
          · simp [posP, hjp, hr]
        · right; refine ⟨j, SignedPoint.ext ?_ ?_⟩
          · simp only [negP, hjp]; exact hsign
          · simp [negP, hjp, hr]
      · exact False.elim (hp rfl)
    let S : Finset (SignedPoint n) :=
      insert p0 ((Finset.univ.image posP) ∪ (Finset.univ.image negP))
    have hsum_all :
        ∑ p : SignedPoint n, w p =
          w p0 + (∑ j : Fin n, w (posP j) + ∑ j : Fin n, w (negP j)) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun p _ hpS ↦ by
        by_contra hne
        rcases hw_support p hne with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [S] at hpS]
      have hp0_not : p0 ∉ Finset.univ.image posP ∪ Finset.univ.image negP := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists]
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · have := congrArg SignedPoint.theta hj
          simp [p0, posP] at this
          omega
        · have := congrArg SignedPoint.theta hj
          simp [p0, negP] at this
          omega
      have hdisj : Disjoint (Finset.univ.image posP) (Finset.univ.image negP) := by
        rw [Finset.disjoint_left]
        rintro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨j₂, _, h⟩
        have := congrArg SignedPoint.theta h
        simp [posP, negP] at this
        omega
      rw [Finset.sum_insert hp0_not, Finset.sum_union hdisj]
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by
        have := congrArg SignedPoint.theta h
        simp [posP] at this
        exact Fin.ext (by omega))]
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by
        have := congrArg SignedPoint.theta h
        simp [negP] at this
        exact Fin.ext (by omega))]
    rw [hsum_all]
    have hp0w : w p0 = ρ 0 := by simp [w, p0]
    have hposw : ∀ j : Fin n, w (posP j) = ρ ⟨j.1 + 1, by omega⟩ / 2 := fun j ↦ by
      have hn0 : ((j.1 + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      have hnat : ((j.1 + 1 : ℕ) : ℤ).natAbs = j.1 + 1 := Int.natAbs_natCast _
      dsimp only [w, posP]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by rw [hnat]) hne),
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hn0)]
      simp only [hnat]
    have hnegw : ∀ j : Fin n, w (negP j) = ρ ⟨j.1 + 1, by omega⟩ / 2 := fun j ↦ by
      have hn0 : -((j.1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hnat : (-((j.1 + 1 : ℕ) : ℤ)).natAbs = j.1 + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      dsimp only [w, negP]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by rw [hnat]) hne),
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hn0)]
      simp only [hnat]
    rw [hp0w, Finset.sum_congr rfl fun j _ ↦ hposw j, Finset.sum_congr rfl fun j _ ↦ hnegw j]
    rw [← Finset.sum_add_distrib]
    simp_rw [add_halves]
    have hsucc : ∑ j : Fin n, ρ ⟨j.1 + 1, by omega⟩ = ∑ j : Fin n, ρ j.succ := rfl
    rw [hsucc, ← Fin.sum_univ_succ ρ]
    exact hρ.sum_eq_one
  refine PMF.ofFintype (fun p ↦ ENNReal.ofReal (w p)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hw_nonneg p), hw_sum, ENNReal.ofReal_one]

/-- Evaluation of `symmetricPriorPMF` in `ℝ`. -/
lemma symmetricPriorPMF_toReal_apply (n : ℕ) (ρ : Fin (n + 1) → ℝ)
    (hρ : ProbabilityTheory.IsProbDist ρ) (p : SignedPoint n) :
    (symmetricPriorPMF n ρ hρ p).toReal =
      if p.r = n - p.theta.natAbs then
        if p.theta = 0 then ρ 0
        else ρ ⟨p.theta.natAbs, by
          have h1 := p.abs_add_le
          have h2 : (p.theta.natAbs : ℤ) = |p.theta| := Int.natCast_natAbs _
          have _ : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
          omega⟩ / 2
      else 0 := by
  classical
  dsimp only [symmetricPriorPMF]
  rw [PMF.ofFintype_apply]
  split_ifs with h1 h2
  · exact ENNReal.toReal_ofReal (hρ.nonneg 0)
  · exact ENNReal.toReal_ofReal (div_nonneg (hρ.nonneg _) (by norm_num))
  · simp

/-! ### Section 4: Standard Designs, Estimators, and Binomial Inverse Moment -/

private lemma sum_breDesign (n : ℕ) :
    ∑ _a : Fin n → Bool, ((2 : ℝ≥0∞) ^ n)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞) ^ n) (by simp) (by simp)

/-- Balanced Bernoulli randomized experiment (`BRE(1/2)`): uniform distribution over `{0, 1}^n`. -/
def breDesign (n : ℕ) : Design n :=
  PMF.ofFintype (fun _ : Fin n → Bool ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (sum_breDesign n)

/-- Evaluation of `breDesign` at any assignment vector `a`. -/
@[simp]
lemma breDesign_apply (n : ℕ) (a : Fin n → Bool) :
    breDesign n a = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simp only [breDesign, PMF.ofFintype_apply]

/-- Evaluation of `breDesign` in `ℝ`. -/
lemma breDesign_toReal_apply (n : ℕ) (a : Fin n → Bool) :
    (breDesign n a).toReal = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [breDesign_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    inv_eq_one_div, one_div, ← zpow_natCast, ← zpow_neg]

/-- Support of balanced complete randomization: assignments with `n / 2` treated units. -/
def creSupport (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun a ↦ (Finset.univ.filter fun i ↦ a i).card = n / 2

/-- Definitional unfolding of `creSupport`. -/
lemma creSupport_def (n : ℕ) :
    creSupport n = Finset.univ.filter fun a ↦ (Finset.univ.filter fun i ↦ a i).card = n / 2 := by
  simp only [creSupport]

/-- Balanced complete randomization (`CRE`): uniform on `creSupport n` when `creSupport n` is
nonempty (in particular for all even `n`), and `breDesign n` otherwise. -/
def creDesign (n : ℕ) : Design n :=
  if h : (creSupport n).Nonempty then
    PMF.ofFinset
      (fun a ↦ if a ∈ creSupport n then ((creSupport n).card : ℝ≥0∞)⁻¹ else 0)
      (creSupport n)
      (by
        rw [Finset.sum_congr rfl fun a ha ↦ by rw [ite_eq_left_iff.mpr (fun hna ↦ absurd ha hna)],
          Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h.card_pos.ne')
          (ENNReal.natCast_ne_top _))
      (fun _ ha ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem ha)
  else breDesign n

/-- Pointwise evaluation of `creDesign`. -/
@[simp]
lemma creDesign_apply (n : ℕ) (a : Fin n → Bool) :
    creDesign n a =
      if (creSupport n).Nonempty then
        if a ∈ creSupport n then ((creSupport n).card : ℝ≥0∞)⁻¹ else 0
      else ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simp only [creDesign]
  split_ifs with h ha
  · rw [PMF.ofFinset_apply, ite_eq_left_iff.mpr fun hna ↦ absurd ha hna]
  · rw [PMF.ofFinset_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem ha]
  · exact breDesign_apply n a

/-- Difference-in-means estimator (`DIM`), defaulted to `0` when `∑ a_i ∈ {0, n}`. -/
def dimEstimator {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) : ℝ :=
  let n1 := (Finset.univ.filter fun i ↦ a i).card
  if n1 = 0 ∨ n1 = n then 0
  else
    (∑ i : Fin n, if a i then y i else 0) / (n1 : ℝ) -
      (∑ i : Fin n, if a i then 0 else y i) / ((n - n1 : ℕ) : ℝ)

/-- Definitional unfolding of `dimEstimator`. -/
lemma dimEstimator_def {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    dimEstimator a y =
      let n1 := (Finset.univ.filter fun i ↦ a i).card
      if n1 = 0 ∨ n1 = n then 0
      else
        (∑ i : Fin n, if a i then y i else 0) / (n1 : ℝ) -
          (∑ i : Fin n, if a i then 0 else y i) / ((n - n1 : ℕ) : ℝ) := by
  simp only [dimEstimator]

/-- Standard Horvitz-Thompson estimator (`HT`) for balanced designs with treatment prob `1/2`. -/
def htEstimator {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, if a i then y i else -y i) / ((n : ℝ) / 2)

/-- Definitional unfolding of `htEstimator`. -/
lemma htEstimator_def {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    htEstimator a y = (∑ i : Fin n, if a i then y i else -y i) / ((n : ℝ) / 2) := by
  simp only [htEstimator]

/-- Centered Horvitz-Thompson estimator (`cHT`) for balanced designs with treatment prob `1/2`. -/
def chtEstimator {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, if a i then y i - 1 / 2 else -(y i - 1 / 2)) / ((n : ℝ) / 2)

/-- Definitional unfolding of `chtEstimator`. -/
lemma chtEstimator_def {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    chtEstimator a y =
      (∑ i : Fin n, if a i then y i - 1 / 2 else -(y i - 1 / 2)) / ((n : ℝ) / 2) := by
  simp only [chtEstimator]

/-- Exact algebraic equivalence `chtEstimator a y = (2 * ∑_i classVar a y i - n) / n`. -/
lemma chtEstimator_eq_classVar {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    chtEstimator a y = (2 * ∑ i : Fin n, classVar a y i - n) / n := by
  rw [chtEstimator_def]
  have hsum : (∑ i : Fin n, if a i then y i - 1 / 2 else -(y i - 1 / 2)) =
      ∑ i : Fin n, (classVar a y i - 1 / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases ha : a i <;> simp [classVar_apply, ha]; ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp [hn]

/-- Truncated inverse binomial moment `a_n = E[K^{-1}; K ∉ {0, n}]` for `K ~ Bin(n, 1/2)`. -/
def binomialInverseMoment (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) / (k : ℝ)

/-- Definitional unfolding of `binomialInverseMoment`. -/
lemma binomialInverseMoment_def (n : ℕ) :
    binomialInverseMoment n =
      ∑ k ∈ Finset.Ioo 0 n, (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) / (k : ℝ) := by
  simp only [binomialInverseMoment]

end Papers.arxiv_2608_13822
