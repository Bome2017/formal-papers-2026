module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.MeasureTheory.Measure.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.GaussianTail.SzarekWerner

/-!
# Core Definitions for Local Violation Certification (`arXiv:2608.04474v1`)

This module defines the shared mathematical predicates, linear-programming optimal-basis quantities,
Gaussian perturbation law, and Mahalanobis geometric quantities for formalizing Ş. İlker Birbil and
Wenhao Chi, *"Local Violation Certification for Linear Predict-Then-Optimize Pipelines"*
(`arXiv:2608.04474v1`).

## Main declarations

- **General Predict-Then-Optimize (PTO) pipeline**: `ptoDecision`, `violationIndicator`,
  `violationSet`, `violationRate`, `violationDistribution`.
- **Linear pipeline & LP optimal-basis geometry**: `affinePredictor`, `lpPrimalFeasible`,
  `lpPrimalOptimal`, `lpOptimalSol`, `basisRows`, `basisMatrix`, `basisRHS`, `basicSolution`,
  `IsNondegenerateVertexOptimal`, `nonbasicIdx`, `nonbasicConstraintMatrix`,
  `affineCoeffMatrix`, `affineOffsetVec`, `basisRegion`, `linearViolationSet`,
  `violationHalfspaceNormal`, `violationHalfspaceOffset`.
- **Gaussian perturbations & Mahalanobis geometry**: `localInputDist`, `mahalanobisStdDev`,
  `mahalanobisMargin`, `mahalanobisSignedDist`, `stdNormalCDF`, `mostSensitiveDir`,
  `invMillsRatio`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`):
- Section 2.
- Section 4.
- Section 5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_04474

/-! ### 1. General Predict-Then-Optimize (PTO) Pipeline -/

section GeneralPTO

variable {X D Z : Type*}

/-- The Predict-Then-Optimize (PTO) decision map `x ↦ z (θ x)` composing a predictor `θ : X → D`
with an optimizer `z : D → Z`. -/
def ptoDecision (θ : X → D) (z : D → Z) (x : X) : Z :=
  z (θ x)

lemma ptoDecision_def (θ : X → D) (z : D → Z) :
    ptoDecision θ z = fun x ↦ z (θ x) :=
  rfl

@[simp, grind =]
lemma ptoDecision_apply (θ : X → D) (z : D → Z) (x : X) :
    ptoDecision θ z x = z (θ x) :=
  rfl

/-- Real-valued violation indicator `V(x) = 1[g(x, z(θ(x))) ≥ 0]` for a criterion
`g : X → Z → ℝ`. -/
def violationIndicator (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (x : X) : ℝ :=
  by classical exact if 0 ≤ g x (z (θ x)) then 1 else 0

lemma violationIndicator_def (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (x : X) :
    violationIndicator g θ z x =
      by classical exact if 0 ≤ g x (z (θ x)) then 1 else 0 :=
  rfl

@[simp]
lemma violationIndicator_of_nonneg {g : X → Z → ℝ} {θ : X → D} {z : D → Z} {x : X}
    (hx : 0 ≤ g x (z (θ x))) :
    violationIndicator g θ z x = 1 := by
  classical
  simp [violationIndicator, hx]

@[simp]
lemma violationIndicator_of_lt {g : X → Z → ℝ} {θ : X → D} {z : D → Z} {x : X}
    (hx : g x (z (θ x)) < 0) :
    violationIndicator g θ z x = 0 := by
  classical
  simp [violationIndicator, not_le.mpr hx]

lemma violationIndicator_nonneg (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (x : X) :
    0 ≤ violationIndicator g θ z x := by
  classical
  dsimp [violationIndicator]
  split_ifs <;> norm_num

lemma violationIndicator_le_one (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (x : X) :
    violationIndicator g θ z x ≤ 1 := by
  classical
  dsimp [violationIndicator]
  split_ifs <;> norm_num

/-- The violation set `S = {x ∈ Xdom | 0 ≤ g x (z (θ x))}` in the input domain `Xdom`. -/
def violationSet (Xdom : Set X) (g : X → Z → ℝ) (θ : X → D) (z : D → Z) : Set X :=
  {x ∈ Xdom | 0 ≤ g x (z (θ x))}

lemma violationSet_def (Xdom : Set X) (g : X → Z → ℝ) (θ : X → D) (z : D → Z) :
    violationSet Xdom g θ z = {x ∈ Xdom | 0 ≤ g x (z (θ x))} :=
  rfl

@[simp, grind =]
lemma mem_violationSet_iff {Xdom : Set X} {g : X → Z → ℝ} {θ : X → D} {z : D → Z} {x : X} :
    x ∈ violationSet Xdom g θ z ↔ x ∈ Xdom ∧ 0 ≤ g x (z (θ x)) :=
  Iff.rfl

/-- On `Xdom = Set.univ`, `violationIndicator` equals the indicator of `violationSet Set.univ`. -/
lemma violationIndicator_eq_indicator_violationSet (g : X → Z → ℝ) (θ : X → D) (z : D → Z) :
    violationIndicator g θ z = (violationSet Set.univ g θ z).indicator (fun _ ↦ 1) := by
  classical
  ext x
  by_cases hx : 0 ≤ g x (z (θ x))
  · simp [violationIndicator, violationSet, hx]
  · simp [violationIndicator, violationSet, hx]

/-- Violation rate `ν = P.real S` of a violation set `S` under probability measure `P`. -/
def violationRate [MeasurableSpace X] (P : Measure X) (S : Set X) : ℝ :=
  P.real S

lemma violationRate_def [MeasurableSpace X] (P : Measure X) (S : Set X) :
    violationRate P S = P.real S :=
  rfl

@[simp, grind =]
lemma violationRate_eq_measureReal [MeasurableSpace X] (P : Measure X) (S : Set X) :
    violationRate P S = P.real S :=
  rfl

/-- For a measurable violation set `S`, the integral of the violation indicator equals the
violation rate. -/
lemma integral_violationIndicator_eq_violationRate [MeasurableSpace X] (P : Measure X)
    (g : X → Z → ℝ) (θ : X → D) (z : D → Z)
    (hS : MeasurableSet (violationSet Set.univ g θ z)) :
    ∫ x, violationIndicator g θ z x ∂P = violationRate P (violationSet Set.univ g θ z) := by
  rw [violationIndicator_eq_indicator_violationSet]
  change ∫ x, (violationSet Set.univ g θ z).indicator 1 x ∂P =
    violationRate P (violationSet Set.univ g θ z)
  rw [integral_indicator_one hS, violationRate_eq_measureReal]

/-- Conditional violation distribution `Q = P[|S]`, the input distribution conditioned on
triggering a violation. -/
def violationDistribution [MeasurableSpace X] (P : Measure X) (S : Set X) : Measure X :=
  P[|S]

lemma violationDistribution_def [MeasurableSpace X] (P : Measure X) (S : Set X) :
    violationDistribution P S = P[|S] :=
  rfl

@[simp, grind =]
lemma violationDistribution_eq_cond [MeasurableSpace X] (P : Measure X) (S : Set X) :
    violationDistribution P S = P[|S] :=
  rfl

end GeneralPTO

/-! ### 2. Affine Predictor, Inequality LP, Optimal Basis, and Local Affine Geometry -/

section LinearPipeline

/-- Affine predictor `θ(x) = B x + b` mapping input vectors `x : EuclideanSpace ℝ ιp` to
LP right-hand sides `ιd → ℝ`. -/
def affinePredictor {ιd ιp : Type*} [Fintype ιp] (B : Matrix ιd ιp ℝ) (b : ιd → ℝ)
    (x : EuclideanSpace ℝ ιp) : ιd → ℝ :=
  B *ᵥ x.ofLp + b

lemma affinePredictor_def {ιd ιp : Type*} [Fintype ιp] (B : Matrix ιd ιp ℝ) (b : ιd → ℝ)
    (x : EuclideanSpace ℝ ιp) :
    affinePredictor B b x = B *ᵥ x.ofLp + b :=
  rfl

@[simp, grind =]
lemma affinePredictor_apply {ιd ιp : Type*} [Fintype ιp] (B : Matrix ιd ιp ℝ) (b : ιd → ℝ)
    (x : EuclideanSpace ℝ ιp) (i : ιd) :
    affinePredictor B b x i = (B *ᵥ x.ofLp) i + b i :=
  rfl

lemma measurable_affinePredictor {ιd ιp : Type*} [Fintype ιp]
    (B : Matrix ιd ιp ℝ) (b : ιd → ℝ) :
    Measurable (affinePredictor B b) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable fun x : EuclideanSpace ℝ ιp ↦ (∑ j : ιp, B i j * x.ofLp j) + b i
  fun_prop

/-- Primal feasibility of `z` for the linear program `min {c ⬝ᵥ z | A *ᵥ z ≤ θ}`, encoded on
`LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-θ) z`. -/
def lpPrimalFeasible {ιd ιm : Type*} [Fintype ιm] (A : Matrix ιd ιm ℝ) (θ : ιd → ℝ)
    (z : ιm → ℝ) : Prop :=
  LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-θ) z

lemma lpPrimalFeasible_def {ιd ιm : Type*} [Fintype ιm] (A : Matrix ιd ιm ℝ) (θ : ιd → ℝ)
    (z : ιm → ℝ) :
    lpPrimalFeasible A θ z = LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-θ) z :=
  rfl

@[simp, grind =]
lemma lpPrimalFeasible_iff {ιd ιm : Type*} [Fintype ιm] {A : Matrix ιd ιm ℝ} {θ : ιd → ℝ}
    {z : ιm → ℝ} :
    lpPrimalFeasible A θ z ↔ A *ᵥ z ≤ θ := by
  simp only [lpPrimalFeasible, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
  rfl

/-- `lpPrimalFeasible A θ` coincides with membership in `A.matrixPolyhedron θ`. -/
lemma lpPrimalFeasible_iff_mem_matrixPolyhedron {ιd ιm : Type*} [Fintype ιm]
    {A : Matrix ιd ιm ℝ} {θ : ιd → ℝ} {z : ιm → ℝ} :
    lpPrimalFeasible A θ z ↔ z ∈ A.matrixPolyhedron θ := by
  rw [lpPrimalFeasible_iff, Matrix.mem_matrixPolyhedron_iff]

/-- Primal optimality of `z` for the linear program `min {c ⬝ᵥ z | A *ᵥ z ≤ θ}`, encoded on
`LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-θ) c z`. -/
def lpPrimalOptimal {ιd ιm : Type*} [Fintype ιm] (A : Matrix ιd ιm ℝ) (θ : ιd → ℝ)
    (c z : ιm → ℝ) : Prop :=
  LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-θ) c z

lemma lpPrimalOptimal_def {ιd ιm : Type*} [Fintype ιm] (A : Matrix ιd ιm ℝ) (θ : ιd → ℝ)
    (c z : ιm → ℝ) :
    lpPrimalOptimal A θ c z =
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-θ) c z :=
  rfl

@[simp, grind =]
lemma lpPrimalOptimal_iff {ιd ιm : Type*} [Fintype ιm] {A : Matrix ιd ιm ℝ} {θ : ιd → ℝ}
    {c z : ιm → ℝ} :
    lpPrimalOptimal A θ c z ↔
      lpPrimalFeasible A θ z ∧ ∀ z', lpPrimalFeasible A θ z' → c ⬝ᵥ z ≤ c ⬝ᵥ z' := by
  simp only [lpPrimalOptimal, LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff,
    lpPrimalFeasible_def]

/-- Canonical argmin map picking an optimal solution of `min {c ⬝ᵥ z | A *ᵥ z ≤ θ}` via
`Classical.epsilon` whenever one exists. -/
def lpOptimalSol {ιd ιm : Type*} [Fintype ιm] (A : Matrix ιd ιm ℝ) (c : ιm → ℝ)
    (θ : ιd → ℝ) : ιm → ℝ :=
  Classical.epsilon (lpPrimalOptimal A θ c)

lemma lpOptimalSol_def {ιd ιm : Type*} [Fintype ιm] (A : Matrix ιd ιm ℝ) (c : ιm → ℝ)
    (θ : ιd → ℝ) :
    lpOptimalSol A c θ = Classical.epsilon (lpPrimalOptimal A θ c) :=
  rfl

lemma lpOptimalSol_spec {ιd ιm : Type*} [Fintype ιm] {A : Matrix ιd ιm ℝ} {c : ιm → ℝ}
    {θ : ιd → ℝ} (h : ∃ z, lpPrimalOptimal A θ c z) :
    lpPrimalOptimal A θ c (lpOptimalSol A c θ) :=
  Classical.epsilon_spec h

lemma lpOptimalSol_eq_of_unique {ιd ιm : Type*} [Fintype ιm] {A : Matrix ιd ιm ℝ} {c : ιm → ℝ}
    {θ : ιd → ℝ} {z₀ : ιm → ℝ} (hz₀ : lpPrimalOptimal A θ c z₀)
    (huniq : ∀ z', lpPrimalOptimal A θ c z' → z' = z₀) :
    lpOptimalSol A c θ = z₀ :=
  huniq _ (lpOptimalSol_spec ⟨z₀, hz₀⟩)

/-- Canonical monotone indexing of the `m` active constraint rows in a basis `B₀ : Finset (Fin d)`
of cardinality `m`. -/
def basisRows {d m : ℕ} (B₀ : Finset (Fin d)) (hcard : B₀.card = m) : Fin m → Fin d :=
  B₀.orderEmbOfFin hcard

lemma basisRows_def {d m : ℕ} (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    basisRows B₀ hcard = B₀.orderEmbOfFin hcard :=
  rfl

lemma basisRows_injective {d m : ℕ} (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Function.Injective (basisRows B₀ hcard) :=
  (B₀.orderEmbOfFin hcard).injective

@[simp]
lemma basisRows_mem {d m : ℕ} (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (k : Fin m) :
    basisRows B₀ hcard k ∈ B₀ :=
  Finset.orderEmbOfFin_mem B₀ hcard k

@[simp, grind =]
lemma range_basisRows {d m : ℕ} (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Set.range (basisRows B₀ hcard) = (B₀ : Set (Fin d)) :=
  Finset.range_orderEmbOfFin B₀ hcard

/-- The `m × m` active basis submatrix `A_{B₀}` formed from the rows in `B₀`. -/
def basisMatrix {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) : Matrix (Fin m) (Fin m) ℝ :=
  A.submatrix (basisRows B₀ hcard) id

lemma basisMatrix_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) :
    basisMatrix A B₀ hcard = A.submatrix (basisRows B₀ hcard) id :=
  rfl

@[simp, grind =]
lemma basisMatrix_apply {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (k j : Fin m) :
    basisMatrix A B₀ hcard k j = A (basisRows B₀ hcard k) j :=
  rfl

/-- The `m`-vector `θ_{B₀}` restricting `θ : Fin d → ℝ` to the rows of `B₀`. -/
def basisRHS {d m : ℕ} (θ : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Fin m → ℝ :=
  θ ∘ basisRows B₀ hcard

lemma basisRHS_def {d m : ℕ} (θ : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    basisRHS θ B₀ hcard = θ ∘ basisRows B₀ hcard :=
  rfl

@[simp, grind =]
lemma basisRHS_apply {d m : ℕ} (θ : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m)
    (k : Fin m) :
    basisRHS θ B₀ hcard k = θ (basisRows B₀ hcard k) :=
  rfl

/-- The basic solution `A_{B₀}⁻¹ *ᵥ θ_{B₀}` determined by basis `B₀`. -/
def basicSolution {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) : Fin m → ℝ :=
  (basisMatrix A B₀ hcard)⁻¹ *ᵥ basisRHS θ B₀ hcard

lemma basicSolution_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    basicSolution A θ B₀ hcard = (basisMatrix A B₀ hcard)⁻¹ *ᵥ basisRHS θ B₀ hcard :=
  rfl

/-- Boundedness below, unique attainment, and non-degenerate vertex optimality of `z` at right-hand
side `θ`: `z` is the unique optimal solution to `min {c ⬝ᵥ z' | A *ᵥ z' ≤ θ}`, is an extreme
point of the feasible polyhedron `A.matrixPolyhedron θ`, and has at most `m` active constraints. -/
def IsNondegenerateVertexOptimal {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (c z : Fin m → ℝ) : Prop :=
  lpPrimalOptimal A θ c z ∧
    (∀ z', lpPrimalOptimal A θ c z' → z' = z) ∧
    z ∈ Set.extremePoints ℝ (A.matrixPolyhedron θ) ∧
    (Finset.univ.filter fun i : Fin d ↦ (A *ᵥ z) i = θ i).card ≤ m

lemma isNondegenerateVertexOptimal_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (c z : Fin m → ℝ) :
    IsNondegenerateVertexOptimal A θ c z =
      (lpPrimalOptimal A θ c z ∧
        (∀ z', lpPrimalOptimal A θ c z' → z' = z) ∧
        z ∈ Set.extremePoints ℝ (A.matrixPolyhedron θ) ∧
        (Finset.univ.filter fun i : Fin d ↦ (A *ᵥ z) i = θ i).card ≤ m) :=
  rfl

@[simp, grind =]
lemma isNondegenerateVertexOptimal_iff {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ}
    {c z : Fin m → ℝ} :
    IsNondegenerateVertexOptimal A θ c z ↔
      lpPrimalOptimal A θ c z ∧
        (∀ z', lpPrimalOptimal A θ c z' → z' = z) ∧
        z ∈ Set.extremePoints ℝ (A.matrixPolyhedron θ) ∧
        (Finset.univ.filter fun i : Fin d ↦ (A *ᵥ z) i = θ i).card ≤ m :=
  Iff.rfl

lemma IsNondegenerateVertexOptimal.bddBelow {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {c z : Fin m → ℝ} (h : IsNondegenerateVertexOptimal A θ c z) :
    BddBelow ((c ⬝ᵥ ·) '' A.matrixPolyhedron θ) := by
  refine ⟨c ⬝ᵥ z, ?_⟩
  rintro _ ⟨z', hz', rfl⟩
  exact h.1.2 z' (lpPrimalFeasible_iff_mem_matrixPolyhedron.mpr hz')

/-- Non-basic constraint index type `{i : Fin d // i ∉ B₀}`. -/
abbrev nonbasicIdx {d : ℕ} (B₀ : Finset (Fin d)) : Type :=
  {i : Fin d // i ∉ B₀}

/-- The `(d - m) × d` matrix `M` encoding the non-basic primal-feasibility conditions
`(M *ᵥ θ) i = A_i *ᵥ (A_{B₀}⁻¹ *ᵥ θ_{B₀}) - θ i ≤ 0` for all `i ∉ B₀`. -/
def nonbasicConstraintMatrix {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) : Matrix (nonbasicIdx B₀) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if hj : j ∈ B₀ then
      ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ A i.1) ((B₀.orderIsoOfFin hcard).symm ⟨j, hj⟩)
    else if j = i.1 then -1 else 0

lemma nonbasicConstraintMatrix_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) :
    nonbasicConstraintMatrix A B₀ hcard =
      Matrix.of fun i j ↦
        if hj : j ∈ B₀ then
          ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ A i.1) ((B₀.orderIsoOfFin hcard).symm ⟨j, hj⟩)
        else if j = i.1 then -1 else 0 :=
  rfl

/-- Evaluating `(nonbasicConstraintMatrix A B₀ hcard *ᵥ θ) i` equals
`A i.1 ⬝ᵥ basicSolution A θ B₀ hcard - θ i.1`. -/
@[simp, grind =]
lemma nonbasicConstraintMatrix_mulVec_apply {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (θ : Fin d → ℝ) (i : nonbasicIdx B₀) :
    (nonbasicConstraintMatrix A B₀ hcard *ᵥ θ) i =
      A i.1 ⬝ᵥ basicSolution A θ B₀ hcard - θ i.1 := by
  let f : Fin d → ℝ := fun j ↦
    if hj : j ∈ B₀ then
      ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ A i.1) ((B₀.orderIsoOfFin hcard).symm ⟨j, hj⟩) * θ j
    else 0
  have hsumB : (∑ j : Fin d, f j) =
      ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ A i.1) ⬝ᵥ basisRHS θ B₀ hcard := by
    calc
      ∑ j : Fin d, f j
          = ∑ j : Fin d, if j ∈ B₀ then f j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ B₀ <;> simp [f, hj]
      _ = ∑ j ∈ B₀, f j := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      _ = ∑ j ∈ B₀.attach, f j.1 := (Finset.sum_attach B₀ f).symm
      _ = ∑ j : B₀, f j.1 := rfl
      _ = ∑ k : Fin m, f (B₀.orderIsoOfFin hcard k).1 := by
            refine (Fintype.sum_equiv (B₀.orderIsoOfFin hcard).toEquiv _ _ fun k ↦ rfl).symm
      _ = ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ A i.1) ⬝ᵥ basisRHS θ B₀ hcard := by
            rw [dotProduct]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk : (B₀.orderIsoOfFin hcard k).1 ∈ B₀ := (B₀.orderIsoOfFin hcard k).2
            dsimp only [f]
            rw [dite_eq_left_of_eq_true (eq_true hk), Subtype.coe_eta,
              OrderIso.symm_apply_apply, basisRHS_apply, basisRows_def]
            simp [Finset.coe_orderIsoOfFin_apply]
  have hnonB :
      ∑ j : Fin d, (if j ∈ B₀ then (0 : ℝ) else if j = i.1 then (-1 : ℝ) * θ j else 0) =
        -θ i.1 := by
    have hsplit : ∀ j : Fin d,
        (if j ∈ B₀ then (0 : ℝ) else if j = i.1 then (-1 : ℝ) * θ j else 0) =
          if j = i.1 then -θ i.1 else 0 := fun j ↦ by
      by_cases hj : j ∈ B₀
      · have hne : j ≠ i.1 := fun hji ↦ i.2 (hji ▸ hj)
        simp [hj, hne]
      · by_cases hji : j = i.1
        · subst hji
          simp [i.2]
        · simp [hj, hji]
    simp_rw [hsplit]
    simp
  have hmul :
      (nonbasicConstraintMatrix A B₀ hcard *ᵥ θ) i =
        (∑ j : Fin d, f j) +
          ∑ j : Fin d, if j ∈ B₀ then (0 : ℝ) else if j = i.1 then (-1 : ℝ) * θ j else 0 := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, nonbasicConstraintMatrix, Matrix.of_apply]
    split_ifs <;> ring
  rw [hmul, hsumB, hnonB, ← sub_eq_add_neg,
    show ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ A i.1) ⬝ᵥ basisRHS θ B₀ hcard =
      A i.1 ⬝ᵥ basicSolution A θ B₀ hcard from by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, basicSolution_def,
        dotProduct_comm (A i.1)]]

/-- Local slope matrix `C₀ = A_{B₀}⁻¹ B_{B₀}` of the affine optimal-solution piece on `X₀`. -/
def affineCoeffMatrix {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) : Matrix (Fin m) (Fin p) ℝ :=
  (basisMatrix A B₀ hcard)⁻¹ * B.submatrix (basisRows B₀ hcard) id

lemma affineCoeffMatrix_def {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    affineCoeffMatrix A B B₀ hcard =
      (basisMatrix A B₀ hcard)⁻¹ * B.submatrix (basisRows B₀ hcard) id :=
  rfl

/-- Local intercept vector `d₀ = A_{B₀}⁻¹ b_{B₀}` of the affine optimal-solution piece on `X₀`. -/
def affineOffsetVec {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) : Fin m → ℝ :=
  (basisMatrix A B₀ hcard)⁻¹ *ᵥ basisRHS b B₀ hcard

lemma affineOffsetVec_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    affineOffsetVec A b B₀ hcard = (basisMatrix A B₀ hcard)⁻¹ *ᵥ basisRHS b B₀ hcard :=
  rfl

/-- On any input `x`, `basicSolution A (affinePredictor B b x) B₀ hcard = C₀ *ᵥ x.ofLp + d₀`. -/
lemma basicSolution_affinePredictor_eq {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m)
    (x : EuclideanSpace ℝ (Fin p)) :
    basicSolution A (affinePredictor B b x) B₀ hcard =
      affineCoeffMatrix A B B₀ hcard *ᵥ x.ofLp + affineOffsetVec A b B₀ hcard := by
  have hrhs : basisRHS (affinePredictor B b x) B₀ hcard =
      B.submatrix (basisRows B₀ hcard) id *ᵥ x.ofLp + basisRHS b B₀ hcard := by
    ext k
    simp [basisRHS, affinePredictor, Matrix.mulVec, dotProduct]
  rw [basicSolution_def, hrhs, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    affineCoeffMatrix_def, affineOffsetVec_def]

/-- The optimal-basis polyhedron `X₀ = {x | (M * B) *ᵥ x ≤ -(M *ᵥ b)}` in
`EuclideanSpace ℝ (Fin p)`. -/
def basisRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | (nonbasicConstraintMatrix A B₀ hcard * B) *ᵥ x.ofLp ≤
    -(nonbasicConstraintMatrix A B₀ hcard *ᵥ b)}

lemma basisRegion_def {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    basisRegion A B b B₀ hcard =
      {x | (nonbasicConstraintMatrix A B₀ hcard * B) *ᵥ x.ofLp ≤
        -(nonbasicConstraintMatrix A B₀ hcard *ᵥ b)} :=
  rfl

@[simp, grind =]
lemma mem_basisRegion_iff {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ basisRegion A B b B₀ hcard ↔
      (nonbasicConstraintMatrix A B₀ hcard * B) *ᵥ x.ofLp ≤
        -(nonbasicConstraintMatrix A B₀ hcard *ᵥ b) :=
  Iff.rfl

/-- Preimage characterization: `x ∈ basisRegion A B b B₀ hcard` iff `x.ofLp` belongs to the
canonical `Matrix.matrixPolyhedron (M * B) (-(M *ᵥ b))`. -/
lemma mem_basisRegion_iff_mem_matrixPolyhedron {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ basisRegion A B b B₀ hcard ↔
      x.ofLp ∈ (nonbasicConstraintMatrix A B₀ hcard * B).matrixPolyhedron
        (-(nonbasicConstraintMatrix A B₀ hcard *ᵥ b)) := by
  rw [mem_basisRegion_iff, Matrix.mem_matrixPolyhedron_iff]

/-- The linear violation set `S = {x | γ ≤ w ⬝ᵥ z x}` for a decision map `z`. -/
def linearViolationSet {ιp ιm : Type*} [Fintype ιm] (w : ιm → ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ ιp → ιm → ℝ) : Set (EuclideanSpace ℝ ιp) :=
  {x | γ ≤ w ⬝ᵥ z x}

lemma linearViolationSet_def {ιp ιm : Type*} [Fintype ιm] (w : ιm → ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ ιp → ιm → ℝ) :
    linearViolationSet w γ z = {x | γ ≤ w ⬝ᵥ z x} :=
  rfl

@[simp, grind =]
lemma mem_linearViolationSet_iff {ιp ιm : Type*} [Fintype ιm] {w : ιm → ℝ} {γ : ℝ}
    {z : EuclideanSpace ℝ ιp → ιm → ℝ} {x : EuclideanSpace ℝ ιp} :
    x ∈ linearViolationSet w γ z ↔ γ ≤ w ⬝ᵥ z x :=
  Iff.rfl

/-- Connection between `linearViolationSet` and `violationSet Set.univ` for linear criterion
`g _ z := w ⬝ᵥ z - γ`. -/
lemma linearViolationSet_eq_violationSet {ιp ιm : Type*} [Fintype ιm] (w : ιm → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ ιp → ιm → ℝ) :
    linearViolationSet w γ θ =
      violationSet Set.univ (fun _ z ↦ w ⬝ᵥ z - γ) id θ := by
  ext x
  simp [linearViolationSet, violationSet, sub_nonneg]

/-- Normal vector `a = (wᵀ C₀)ᵀ = C₀ᵀ *ᵥ w` of the local half-space violation boundary. -/
def violationHalfspaceNormal {m p : ℕ} (C₀ : Matrix (Fin m) (Fin p) ℝ) (w : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (C₀ᵀ *ᵥ w)

lemma violationHalfspaceNormal_def {m p : ℕ} (C₀ : Matrix (Fin m) (Fin p) ℝ) (w : Fin m → ℝ) :
    violationHalfspaceNormal C₀ w = WithLp.toLp 2 (C₀ᵀ *ᵥ w) :=
  rfl

@[simp, grind =]
lemma violationHalfspaceNormal_ofLp {m p : ℕ} (C₀ : Matrix (Fin m) (Fin p) ℝ) (w : Fin m → ℝ) :
    (violationHalfspaceNormal C₀ w).ofLp = C₀ᵀ *ᵥ w :=
  rfl

/-- Offset scalar `b₀ = γ - w ⬝ᵥ d₀` of the local half-space violation boundary `{aᵀ x ≥ b₀}`. -/
def violationHalfspaceOffset {ιm : Type*} [Fintype ιm] (w d₀ : ιm → ℝ) (γ : ℝ) : ℝ :=
  γ - w ⬝ᵥ d₀

lemma violationHalfspaceOffset_def {ιm : Type*} [Fintype ιm] (w d₀ : ιm → ℝ) (γ : ℝ) :
    violationHalfspaceOffset w d₀ γ = γ - w ⬝ᵥ d₀ :=
  rfl

/-- On the affine piece `z x = C₀ *ᵥ x.ofLp + d₀`, the linear violation margin
`w ⬝ᵥ z x - γ` equals `⟪a, x⟫ - b₀`. -/
lemma linear_violation_margin_eq_inner_sub {m p : ℕ} (C₀ : Matrix (Fin m) (Fin p) ℝ)
    (d₀ w : Fin m → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀) - γ =
      ⟪violationHalfspaceNormal C₀ w, x⟫ - violationHalfspaceOffset w d₀ γ := by
  have hdot : w ⬝ᵥ (C₀ *ᵥ x.ofLp) = ⟪violationHalfspaceNormal C₀ w, x⟫ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      violationHalfspaceNormal_ofLp, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [dotProduct_add, hdot, violationHalfspaceOffset_def]
  ring

end LinearPipeline

/-! ### 3. Gaussian Perturbations, Standard Normal CDF, and Mahalanobis Quantities -/

section GaussianMahalanobis

/-- Local Gaussian perturbation law `P_local = N(x₀, Σ)` on `EuclideanSpace ℝ ι`. -/
def localInputDist {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (Sigma : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian x₀ Sigma

lemma localInputDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (Sigma : Matrix ι ι ℝ) :
    localInputDist x₀ Sigma = multivariateGaussian x₀ Sigma :=
  rfl

instance instIsProbabilityMeasureLocalInputDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) :
    IsProbabilityMeasure (localInputDist x₀ Sigma) := by
  dsimp [localInputDist]
  infer_instance

/-- Dual `Σ`-norm `s = √(aᵀ Σ a)` of a direction/normal vector `a : EuclideanSpace ℝ ι`. -/
def mahalanobisStdDev {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt ⟪a, Sigma.toEuclideanLin a⟫

lemma mahalanobisStdDev_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) :
    mahalanobisStdDev Sigma a = Real.sqrt ⟪a, Sigma.toEuclideanLin a⟫ :=
  rfl

lemma mahalanobisStdDev_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) :
    0 ≤ mahalanobisStdDev Sigma a :=
  Real.sqrt_nonneg _

lemma inner_toEuclideanLin_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    0 < ⟪a, Sigma.toEuclideanLin a⟫ := by
  have ha' : a.ofLp ≠ 0 := fun h ↦ ha (WithLp.ofLp_injective 2 (by simpa using h))
  have hpos := hSigma.dotProduct_mulVec_pos ha'
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    star_trivial, dotProduct, mul_comm] using hpos

lemma mahalanobisStdDev_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    0 < mahalanobisStdDev Sigma a :=
  Real.sqrt_pos.mpr (inner_toEuclideanLin_pos_of_posDef hSigma ha)

lemma mahalanobisStdDev_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (a : EuclideanSpace ℝ ι) :
    mahalanobisStdDev Sigma a ^ 2 = ⟪a, Sigma.toEuclideanLin a⟫ := by
  refine Real.sq_sqrt ?_
  have hnn := hSigma.dotProduct_mulVec_nonneg a.ofLp
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    star_trivial, dotProduct, mul_comm] using hnn

lemma mahalanobisStdDev_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 ≤ σ)
    (a : EuclideanSpace ℝ ι) :
    mahalanobisStdDev (σ ^ 2 • (1 : Matrix ι ι ℝ)) a = σ * ‖a‖ := by
  rw [mahalanobisStdDev_def]
  have hlin : (σ ^ 2 • (1 : Matrix ι ι ℝ)).toEuclideanLin a = σ ^ 2 • a := by simp
  rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg hσ (norm_nonneg a))]

/-- Mahalanobis margin `ρ_j(x₀) = (h - ⟪n, x₀⟫) / √(nᵀ Σ n)` from `x₀` to half-space facet
`⟪n, x⟫ ≤ h`. -/
def mahalanobisMargin {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (x₀ n : EuclideanSpace ℝ ι) (h : ℝ) : ℝ :=
  (h - ⟪n, x₀⟫) / mahalanobisStdDev Sigma n

lemma mahalanobisMargin_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (x₀ n : EuclideanSpace ℝ ι) (h : ℝ) :
    mahalanobisMargin Sigma x₀ n h = (h - ⟪n, x₀⟫) / mahalanobisStdDev Sigma n :=
  rfl

/-- Signed Mahalanobis distance `d^*_Σ(x₀) = (b₀ - ⟪a, x₀⟫) / √(aᵀ Σ a)` from `x₀` to the
violation boundary `{x | ⟪a, x⟫ = b₀}`. -/
def mahalanobisSignedDist {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) : ℝ :=
  (b₀ - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a

lemma mahalanobisSignedDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    mahalanobisSignedDist Sigma x₀ a b₀ = (b₀ - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a :=
  rfl

/-- In the isotropic case `Σ = σ² I` (`σ > 0`), `d^*_Σ(x₀) = ((b₀ - ⟪a, x₀⟫) / ‖a‖) / σ`. -/
lemma mahalanobisSignedDist_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ)
    (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    mahalanobisSignedDist (σ ^ 2 • (1 : Matrix ι ι ℝ)) x₀ a b₀ =
      ((b₀ - ⟪a, x₀⟫) / ‖a‖) / σ := by
  rw [mahalanobisSignedDist_def, mahalanobisStdDev_smul_one hσ.le]
  rw [div_div, mul_comm σ ‖a‖]

/-- Standard normal cumulative distribution function `Φ(x) = cdf (gaussianReal 0 1) x`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

lemma stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = cdf (gaussianReal 0 1) x :=
  rfl

@[simp, grind =]
lemma stdNormalCDF_neg_eq_gaussianQ (x : ℝ) :
    stdNormalCDF (-x) = gaussianQ x := by
  rw [stdNormalCDF_def, gaussianQ_eq_cdf_neg]

lemma stdNormalCDF_eq_one_sub_gaussianQ (x : ℝ) :
    stdNormalCDF x = 1 - gaussianQ x := by
  rw [stdNormalCDF_def, gaussianQ_eq_one_sub_cdf]
  ring

lemma one_sub_stdNormalCDF_eq_gaussianQ (x : ℝ) :
    1 - stdNormalCDF x = gaussianQ x := by
  rw [stdNormalCDF_def, ← gaussianQ_eq_one_sub_cdf]

lemma stdNormalCDF_neg (x : ℝ) :
    stdNormalCDF (-x) = 1 - stdNormalCDF x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

lemma stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

lemma hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (gaussianPDFReal 0 1 x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Most-sensitive perturbation direction `v^* = Σ a / √(aᵀ Σ a)`. -/
def mostSensitiveDir {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (mahalanobisStdDev Sigma a)⁻¹ • Sigma.toEuclideanLin a

lemma mostSensitiveDir_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) :
    mostSensitiveDir Sigma a = (mahalanobisStdDev Sigma a)⁻¹ • Sigma.toEuclideanLin a :=
  rfl

/-- Inverse Mills ratio `λ(x) = φ(x) / (1 - Φ(x)) = φ(x) / gaussianQ x`. -/
def invMillsRatio (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x / gaussianQ x

lemma invMillsRatio_def (x : ℝ) :
    invMillsRatio x = gaussianPDFReal 0 1 x / gaussianQ x :=
  rfl

lemma invMillsRatio_eq_one_sub_cdf (x : ℝ) :
    invMillsRatio x = gaussianPDFReal 0 1 x / (1 - stdNormalCDF x) := by
  rw [invMillsRatio_def, one_sub_stdNormalCDF_eq_gaussianQ]

lemma invMillsRatio_eq_inv_millsRatio (x : ℝ) :
    invMillsRatio x = (millsRatio x)⁻¹ := by
  rw [invMillsRatio_def, millsRatio_def, inv_div]

lemma invMillsRatio_pos (x : ℝ) : 0 < invMillsRatio x := by
  rw [invMillsRatio_eq_inv_millsRatio]
  exact inv_pos.mpr (millsRatio_pos x)

lemma gt_invMillsRatio_sub_self (x : ℝ) :
    x < invMillsRatio x := by
  rw [invMillsRatio_def]
  exact (lt_div_iff₀ (gaussianQ_pos x)).mpr (mul_gaussianQ_lt_gaussianPDFReal x)

lemma zero_lt_invMillsRatio_mul_sub (x : ℝ) :
    0 < invMillsRatio x * (invMillsRatio x - x) :=
  mul_pos (invMillsRatio_pos x) (sub_pos.mpr (gt_invMillsRatio_sub_self x))

end GaussianMahalanobis

end Papers.arxiv_2608_04474
