module

/-
Source paper attribution (adapted work):
- Title: Constructal Evolution as a Nonsmooth Dynamical System:
  Stability and Selection of Flow Architectures
- Author: Pascal Stiefenhofer (Newcastle University, United Kingdom)
- Copyright: Copyright (c) 2026 Pascal Stiefenhofer
- Source: https://arxiv.org/abs/2603.06705 (arXiv:2603.06705v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
- Modifications: Adapted into a Lean 4 formalization and disproof suite;
  no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Dynamical Formulation of Constructal Law: Core Carriers and Standing Assumptions

This module formalizes the canonical mathematical carriers and standing assumptions from Section 2
of Pascal Stiefenhofer, *Constructal Evolution as a Nonsmooth Dynamical System: Stability and
Selection of Flow Architectures* (`arXiv:2603.06705v1`, `paper_00-5.tex`):

* `ArchSpace`: finite-dimensional Euclidean architectural state space `EuclideanSpace ℝ (Fin n)`.
* `IsFilippovSolutionOn` / `IsFilippovSolution`: absolutely continuous solutions of the autonomous
  differential inclusion $\dot{x}(t) \in F(x(t))$ (`paper_00-5.tex:200-205`).
* `IsFilippovRegularOn`: Assumption 2.1 (`ass:filippov_regularity`, `paper_00-5.tex:219-223`).
* `IsViableOn`: Assumption 2.2 (`ass:viability`, `paper_00-5.tex:236-243`).
* `clarkeDirDerivReal`, `HasConstructalDissipation`, and `stationaryBalanceSet`: Assumption 2.3 /
  Assumption 2.10 (`ass:dissipation`, `paper_00-5.tex:274-288, 731-753`).
* `IsFiniteArchitecture`: Assumption 2.5 (`ass:finite_architecture`, `paper_00-5.tex:458-462`).
* `IsForwardInvariant` and `IsForwardCompleteOn`: Properties 2.6 and 2.7
  (`prop:forward_invariance`, `prop:forward_completeness`, `paper_00-5.tex:516-532`).
* `constructalAccessFunctional`: global resistance induced by fast quasi-steady transport
  (`eq:access_functional`, `paper_00-5.tex:678-683`).
* `projectedSubgradientMap` and `kktResidualSq`: projected Clarke subgradient map and squared
  stationary residual (`eq:projected_subgradient`, `eq:KKT_residual`, `paper_00-5.tex:822-842`).
* `euclideanMatrixMeasure`, `filippovRegularization`, `clarkeLimitJacobian`,
  `IsResistanceDrivenAdjustment`, `HasUniformResistanceCurvature`, `IsMetricRegular`, and
  `conformalNorm`: Section 2.7--2.10 contraction, Filippov regularization, Clarke Jacobian, and
  metric definitions (`paper_00-5.tex:1008-1610`).

## Main declarations

* `Papers.arxiv_2603_06705.ArchSpace`
* `Papers.arxiv_2603_06705.IsFilippovSolution`
* `Papers.arxiv_2603_06705.IsFilippovRegularOn`
* `Papers.arxiv_2603_06705.IsViableOn`
* `Papers.arxiv_2603_06705.HasConstructalDissipation`
* `Papers.arxiv_2603_06705.stationaryBalanceSet`
* `Papers.arxiv_2603_06705.IsFiniteArchitecture`
* `Papers.arxiv_2603_06705.IsForwardInvariant`
* `Papers.arxiv_2603_06705.IsForwardCompleteOn`
* `Papers.arxiv_2603_06705.projectedSubgradientMap`
* `Papers.arxiv_2603_06705.kktResidualSq`
* `Papers.arxiv_2603_06705.euclideanMatrixMeasure`
* `Papers.arxiv_2603_06705.filippovRegularization`
* `Papers.arxiv_2603_06705.clarkeLimitJacobian`
* `Papers.arxiv_2603_06705.IsResistanceDrivenAdjustment`
* `Papers.arxiv_2603_06705.HasUniformResistanceCurvature`
* `Papers.arxiv_2603_06705.IsMetricRegular`
* `Papers.arxiv_2603_06705.conformalNorm`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_06705

open scoped InnerProductSpace Matrix Pointwise Topology
open Filter MeasureTheory Metric Set

/-- Finite-dimensional Euclidean architectural configuration space $\mathbb{R}^n$
(`paper_00-5.tex:185-196`). -/
abbrev ArchSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Finite-horizon absolutely continuous solution of the autonomous differential inclusion
$\dot{x}(t) \in F(x(t))$ on `[0, T]`, expressed via `ODE.IsDiffInclusionSolOn`
(`paper_00-5.tex:200-205`). -/
def IsFilippovSolutionOn {n : ℕ} (F : ArchSpace n → Set (ArchSpace n))
    (T : ℝ) (x : ℝ → ArchSpace n) : Prop :=
  ODE.IsDiffInclusionSolOn (fun y ↦ -F y) T x

/-- Definitional unfolding of `IsFilippovSolutionOn`. -/
theorem isFilippovSolutionOn_def {n : ℕ} (F : ArchSpace n → Set (ArchSpace n))
    (T : ℝ) (x : ℝ → ArchSpace n) :
    IsFilippovSolutionOn F T x = ODE.IsDiffInclusionSolOn (fun y ↦ -F y) T x :=
  rfl

/-- Integral-velocity characterization of `IsFilippovSolutionOn`. -/
@[simp]
theorem isFilippovSolutionOn_iff {n : ℕ} {F : ArchSpace n → Set (ArchSpace n)}
    {T : ℝ} {x : ℝ → ArchSpace n} :
    IsFilippovSolutionOn F T x ↔
      ∃ v : ℝ → ArchSpace n, IntervalIntegrable v volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, v s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ F (x t) := by
  simp [IsFilippovSolutionOn, ODE.isDiffInclusionSolOn_iff]

/-- Global forward absolutely continuous solution of the autonomous Filippov differential inclusion
$\dot{x}(t) \in F(x(t))$ on `[0, ∞)` (`eq:filippov_inclusion`, `paper_00-5.tex:200-205`). -/
def IsFilippovSolution {n : ℕ} (F : ArchSpace n → Set (ArchSpace n))
    (x : ℝ → ArchSpace n) : Prop :=
  ODE.IsDiffInclusionSol (fun y ↦ -F y) x

/-- Definitional unfolding of `IsFilippovSolution`. -/
theorem isFilippovSolution_def {n : ℕ} (F : ArchSpace n → Set (ArchSpace n))
    (x : ℝ → ArchSpace n) :
    IsFilippovSolution F x = ODE.IsDiffInclusionSol (fun y ↦ -F y) x :=
  rfl

/-- Characterization of `IsFilippovSolution` via continuity on `[0, ∞)` and finite-horizon
inclusion solutions on `[0, T]` for all `T > 0`. -/
@[simp]
theorem isFilippovSolution_iff {n : ℕ} {F : ArchSpace n → Set (ArchSpace n)}
    {x : ℝ → ArchSpace n} :
    IsFilippovSolution F x ↔
      ContinuousOn x (Set.Ici 0) ∧ ∀ T > 0, IsFilippovSolutionOn F T x :=
  Iff.rfl

/-- Any equilibrium `0 ∈ F xStar` induces a constant finite-horizon solution `fun _ ↦ xStar`
of $\dot{x}(t) \in F(x(t))$ on `[0, T]` (`paper_00-5.tex:356-360`). -/
theorem isFilippovSolutionOn_const_of_zero_mem {n : ℕ}
    {F : ArchSpace n → Set (ArchSpace n)} {xStar : ArchSpace n}
    (h0 : (0 : ArchSpace n) ∈ F xStar) (T : ℝ) :
    IsFilippovSolutionOn F T (fun _ ↦ xStar) := by
  rw [isFilippovSolutionOn_iff]
  exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
    Filter.Eventually.of_forall fun _ ↦ h0⟩

/-- Any equilibrium `0 ∈ F xStar` induces a constant global solution `fun _ ↦ xStar` of
$\dot{x}(t) \in F(x(t))$ (`eq:constructal_equilibrium`, `paper_00-5.tex:356-360`). -/
theorem isFilippovSolution_const_of_zero_mem {n : ℕ}
    {F : ArchSpace n → Set (ArchSpace n)} {xStar : ArchSpace n}
    (h0 : (0 : ArchSpace n) ∈ F xStar) :
    IsFilippovSolution F (fun _ ↦ xStar) := by
  rw [isFilippovSolution_iff]
  exact ⟨continuousOn_const, fun T _ ↦ isFilippovSolutionOn_const_of_zero_mem h0 T⟩

/-- Assumption 2.1 (`ass:filippov_regularity`, `paper_00-5.tex:219-223`): `F` has nonempty,
compact, convex values on `K`, is upper semicontinuous on `K`, and is locally bounded on `K`. -/
def IsFilippovRegularOn {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n)) : Prop :=
  (∀ x ∈ K, (F x).Nonempty) ∧
  (∀ x ∈ K, IsCompact (F x)) ∧
  (∀ x ∈ K, Convex ℝ (F x)) ∧
  (∀ x ∈ K, ∀ U : Set (ArchSpace n), IsOpen U → F x ⊆ U →
    ∃ δ > 0, ∀ y ∈ K, dist y x < δ → F y ⊆ U) ∧
  (∀ x ∈ K, ∃ δ > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, dist y x < δ → ∀ v ∈ F y, ‖v‖ ≤ B)

/-- Assumption 2.2 (`ass:viability`, `paper_00-5.tex:236-243`): Nagumo viability condition
$F(x) \cap T_K(x) \neq \emptyset$ for all $x \in K$, where $T_K(x)$ is the Bouligand (contingent)
tangent cone `Optimization.bouligandTangentCone K x`. -/
def IsViableOn {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n)) : Prop :=
  ∀ x ∈ K, (F x ∩ Optimization.bouligandTangentCone K x).Nonempty

/-- Membership characterization of `IsViableOn`. -/
@[simp]
theorem isViableOn_iff {n : ℕ} {K : Set (ArchSpace n)}
    {F : ArchSpace n → Set (ArchSpace n)} :
    IsViableOn K F ↔ ∀ x ∈ K, (F x ∩ Optimization.bouligandTangentCone K x).Nonempty :=
  Iff.rfl

/-- Real-valued Clarke generalized directional derivative $\mathcal{R}^\circ(x; v)$ obtained via
`EReal.toReal` of `VariationalAnalysis.clarkeDirDeriv` (`eq:Clarke_R`, `paper_00-5.tex:441-446`).
When `R` is locally Lipschitz at `x`, `VariationalAnalysis.clarkeDirDeriv R x v` is finite and
coincides with `(clarkeDirDerivReal R x v : EReal)`. -/
def clarkeDirDerivReal {n : ℕ} (R : ArchSpace n → ℝ) (x v : ArchSpace n) : ℝ :=
  (VariationalAnalysis.clarkeDirDeriv R x v).toReal

/-- Definitional unfolding of `clarkeDirDerivReal`. -/
theorem clarkeDirDerivReal_def {n : ℕ} (R : ArchSpace n → ℝ) (x v : ArchSpace n) :
    clarkeDirDerivReal R x v = (VariationalAnalysis.clarkeDirDeriv R x v).toReal :=
  rfl

/-- At a strict Fréchet differentiability point with gradient `g`, `clarkeDirDerivReal R x v`
equals the inner product `⟪g, v⟫_ℝ`. -/
theorem clarkeDirDerivReal_of_hasStrictFDerivAt {n : ℕ} {R : ArchSpace n → ℝ}
    {x g : ArchSpace n} (hR : HasStrictFDerivAt R (innerSL ℝ g) x) (v : ArchSpace n) :
    clarkeDirDerivReal R x v = ⟪g, v⟫_ℝ := by
  rw [clarkeDirDerivReal_def, hR.clarkeDirDeriv_eq]
  simp

/-- Assumption 2.3 / Assumption 2.10 (`ass:dissipation`, `paper_00-5.tex:274-288, 731-746`):
Constructal dissipation inequality $\sup_{v \in F(x)} \mathcal{R}^\circ(x; v) \le -\alpha \Psi(x)$
for all $x \in K$, with $\alpha > 0$, continuous $\Psi : K \to \mathbb{R}_{\ge 0}$, and locally
Lipschitz $\mathcal{R}$. -/
def HasConstructalDissipation {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n)) (R : ArchSpace n → ℝ)
    (α : ℝ) (Ψ : ArchSpace n → ℝ) : Prop :=
  0 < α ∧
  ContinuousOn Ψ K ∧
  (∀ x ∈ K, 0 ≤ Ψ x) ∧
  (∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt R x) ∧
  (∀ x ∈ K, ∀ v ∈ F x, clarkeDirDerivReal R x v ≤ -α * Ψ x)

/-- Stationary balance set $\mathcal{E} := \{x \in K : \Psi(x) = 0\}$
(`eq:balance_set_analysis`, `paper_00-5.tex:750-753`). -/
def stationaryBalanceSet {n : ℕ} (K : Set (ArchSpace n))
    (Ψ : ArchSpace n → ℝ) : Set (ArchSpace n) :=
  {x ∈ K | Ψ x = 0}

/-- Membership in `stationaryBalanceSet`. -/
@[simp]
theorem mem_stationaryBalanceSet_iff {n : ℕ} {K : Set (ArchSpace n)}
    {Ψ : ArchSpace n → ℝ} {x : ArchSpace n} :
    x ∈ stationaryBalanceSet K Ψ ↔ x ∈ K ∧ Ψ x = 0 :=
  Iff.rfl

/-- Assumption 2.5 (`ass:finite_architecture`, `paper_00-5.tex:458-462`): the admissible
architectural configuration set $K \subset \mathbb{R}^n$ is nonempty and compact. -/
def IsFiniteArchitecture {n : ℕ} (K : Set (ArchSpace n)) : Prop :=
  K.Nonempty ∧ IsCompact K

/-- Characterization of `IsFiniteArchitecture`. -/
@[simp]
theorem isFiniteArchitecture_iff {n : ℕ} {K : Set (ArchSpace n)} :
    IsFiniteArchitecture K ↔ K.Nonempty ∧ IsCompact K :=
  Iff.rfl

/-- Property 2.6 (`prop:forward_invariance`, `paper_00-5.tex:516-524`): every global Filippov
solution starting in $K$ remains in $K$ for all $t \ge 0$. -/
def IsForwardInvariant {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n)) : Prop :=
  ∀ x : ℝ → ArchSpace n, IsFilippovSolution F x → x 0 ∈ K → ∀ t ≥ 0, x t ∈ K

/-- Property 2.7 (`prop:forward_completeness`, `paper_00-5.tex:526-532`): for every initial
configuration $x_0 \in K$, there exists at least one global forward trajectory on $[0, \infty)$
remaining in $K$. -/
def IsForwardCompleteOn {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n)) : Prop :=
  ∀ x₀ ∈ K, ∃ x : ℝ → ArchSpace n, x 0 = x₀ ∧ IsFilippovSolution F x ∧ ∀ t ≥ 0, x t ∈ K

/-- Constructal access functional $\mathcal{R}(x) := \Phi(u(x), x)$ induced by the quasi-steady
fast transport response $u(x) \in V$ (`eq:access_functional`, `paper_00-5.tex:678-683`). -/
def constructalAccessFunctional {n : ℕ} {V : Type*} (u : ArchSpace n → V)
    (Φ : V × ArchSpace n → ℝ) (x : ArchSpace n) : ℝ :=
  Φ (u x, x)

/-- Evaluation of `constructalAccessFunctional`. -/
@[simp]
theorem constructalAccessFunctional_apply {n : ℕ} {V : Type*} (u : ArchSpace n → V)
    (Φ : V × ArchSpace n → ℝ) (x : ArchSpace n) :
    constructalAccessFunctional u Φ x = Φ (u x, x) :=
  rfl

/-- Projected Clarke subgradient set-valued map
$F(x) := \Pi_{T_K(x)}(-\partial_C \mathcal{R}(x))$ from Proposition 2.11
(`eq:projected_subgradient`, `paper_00-5.tex:822-830`). -/
def projectedSubgradientMap {n : ℕ} (K : Set (ArchSpace n))
    (R : ArchSpace n → ℝ) (x : ArchSpace n) : Set (ArchSpace n) :=
  Optimization.metricProj (Optimization.bouligandTangentCone K x) ''
    (-VariationalAnalysis.clarkeGradSubdiff R x)

/-- Membership in `projectedSubgradientMap`. -/
@[simp]
theorem mem_projectedSubgradientMap_iff {n : ℕ} {K : Set (ArchSpace n)}
    {R : ArchSpace n → ℝ} {x v : ArchSpace n} :
    v ∈ projectedSubgradientMap K R x ↔
      ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff R x,
        Optimization.metricProj (Optimization.bouligandTangentCone K x) (-ζ) = v := by
  simp only [projectedSubgradientMap, Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, hw, by simp⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨-ζ, by simpa using hζ, rfl⟩

/-- Squared Clarke KKT residual $\Psi(x) := \mathrm{dist}^2(0, \partial_C \mathcal{R}(x) + N_K(x))$
from Proposition 2.11 (`eq:KKT_residual`, `paper_00-5.tex:834-842`). -/
def kktResidualSq {n : ℕ} (K : Set (ArchSpace n))
    (R : ArchSpace n → ℝ) (x : ArchSpace n) : ℝ :=
  Metric.infDist (0 : ArchSpace n)
    (VariationalAnalysis.clarkeGradSubdiff R x + VariationalAnalysis.clarkeNormalCone K x) ^ 2

/-- Definitional unfolding of `kktResidualSq`. -/
theorem kktResidualSq_def {n : ℕ} (K : Set (ArchSpace n))
    (R : ArchSpace n → ℝ) (x : ArchSpace n) :
    kktResidualSq K R x =
      Metric.infDist (0 : ArchSpace n)
        (VariationalAnalysis.clarkeGradSubdiff R x +
          VariationalAnalysis.clarkeNormalCone K x) ^ 2 :=
  rfl

/-- Nonnegativity of `kktResidualSq`. -/
@[simp]
theorem kktResidualSq_nonneg {n : ℕ} (K : Set (ArchSpace n))
    (R : ArchSpace n → ℝ) (x : ArchSpace n) :
    0 ≤ kktResidualSq K R x :=
  sq_nonneg _

/-- Euclidean matrix measure (logarithmic norm) $\mu(A) := \lambda_{\max}((A + A^\top)/2)$
(`eq:matrix_measure_def`, `paper_00-5.tex:1103-1104`), realized via the canonical Hermitian maximum
eigenvalue `Matrix.IsHermitian.maxEigenvalue` (`PaperLib.Analysis.Matrix.HermitianInverse`),
with value `0` on the empty `0 × 0` matrix space. -/
def euclideanMatrixMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    let : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose_self A).maxEigenvalue
  else 0

/-- Spectral identity connecting `euclideanMatrixMeasure` to half the maximum eigenvalue of
`A + Aᴴ`, matching Eq. (46) (`eq:matrix_measure_def`, `paper_00-5.tex:1103-1104`). -/
theorem euclideanMatrixMeasure_eq_half_maxEigenvalue {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    euclideanMatrixMeasure A =
      (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose_self A).maxEigenvalue := by
  have h : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [euclideanMatrixMeasure, h, ↓reduceDIte]

private lemma maxEigenvalue_eq_of_eq {n : ℕ} [Nonempty (Fin n)]
    {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h
  rfl

/-- The Euclidean matrix measure of the zero matrix is zero. -/
@[simp]
theorem euclideanMatrixMeasure_zero {n : ℕ} :
    euclideanMatrixMeasure (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  by_cases h : 0 < n
  · let : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    have h0 :
        (Matrix.isHermitian_add_transpose_self (0 : Matrix (Fin n) (Fin n) ℝ)).maxEigenvalue =
        (Matrix.isHermitian_zero : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).maxEigenvalue :=
      maxEigenvalue_eq_of_eq (by simp) _ _
    simp only [euclideanMatrixMeasure, h, ↓reduceDIte]
    rw [h0, Matrix.IsHermitian.maxEigenvalue_zero, mul_zero]
  · simp [euclideanMatrixMeasure, h]

private lemma ofLp_toEuclideanLin_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : ArchSpace n) :
    (A.toEuclideanLin u).ofLp = A *ᵥ u.ofLp :=
  Matrix.ofLp_toEuclideanCLM A u

private lemma toEuclideanLin_eq_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : ArchSpace n) (h : A *ᵥ u.ofLp = v.ofLp) :
    A.toEuclideanLin u = v := by
  ext i
  have hi := congrFun (ofLp_toEuclideanLin_eq A u) i
  have h2 := congrFun h i
  exact hi.trans h2

private lemma inner_toEuclideanLin_add_conjTranspose {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ArchSpace n) :
    ⟪u, (A + Aᴴ).toEuclideanLin u⟫_ℝ = 2 * ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫_ℝ := by
  have hsym : ⟪u, Aᴴ.toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin u⟫_ℝ := by
    have h1 : ⟪u, Aᴴ.toEuclideanLin u⟫_ℝ = ⟪A.toEuclideanLin u, u⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, ofLp_toEuclideanLin_eq]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [h1, real_inner_comm]
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) A u = A.toEuclideanLin u := rfl
  rw [map_add, LinearMap.add_apply, inner_add_right, hsym, hclm]
  ring

/-- Rayleigh-quotient upper bound `⟪u, A u⟫ ≤ μ(A) ‖u‖²`. -/
theorem inner_le_euclideanMatrixMeasure_mul_norm_sq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ArchSpace n) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫_ℝ ≤ euclideanMatrixMeasure A * ‖u‖ ^ 2 := by
  by_cases h : 0 < n
  · let : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    have hray := (Matrix.isHermitian_add_transpose_self A).re_inner_le_maxEigenvalue_mul_norm_sq u
    simp only [RCLike.re_to_real] at hray
    rw [inner_toEuclideanLin_add_conjTranspose] at hray
    simp only [euclideanMatrixMeasure, h, ↓reduceDIte]
    linarith
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    have hu : u = 0 := Subsingleton.elim u 0
    simp [hu]

/-- Subadditivity of `euclideanMatrixMeasure`. -/
theorem euclideanMatrixMeasure_add_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    euclideanMatrixMeasure (A + B) ≤ euclideanMatrixMeasure A + euclideanMatrixMeasure B := by
  by_cases h : 0 < n
  · let : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    simp only [euclideanMatrixMeasure, h, ↓reduceDIte]
    have hsum : A + B + (A + B)ᴴ = (A + Aᴴ) + (B + Bᴴ) := by
      rw [Matrix.conjTranspose_add]
      abel
    have hcongr := maxEigenvalue_eq_of_eq hsum
      (Matrix.isHermitian_add_transpose_self (A + B))
      ((Matrix.isHermitian_add_transpose_self A).add (Matrix.isHermitian_add_transpose_self B))
    have hle := Matrix.IsHermitian.maxEigenvalue_add_le
      (Matrix.isHermitian_add_transpose_self A) (Matrix.isHermitian_add_transpose_self B)
    linarith
  · simp [euclideanMatrixMeasure, h]

/-- Positive homogeneity of `euclideanMatrixMeasure`. -/
theorem euclideanMatrixMeasure_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    euclideanMatrixMeasure (c • A) = c * euclideanMatrixMeasure A := by
  by_cases h : 0 < n
  · let : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    simp only [euclideanMatrixMeasure, h, ↓reduceDIte]
    set hA := Matrix.isHermitian_add_transpose_self A
    set hcA := Matrix.isHermitian_add_transpose_self (c • A)
    have hmat : c • A + (c • A)ᴴ = c • (A + Aᴴ) := by
      rw [Matrix.conjTranspose_smul, star_trivial, smul_add]
    have hle1 : c * hA.maxEigenvalue ≤ hcA.maxEigenvalue := by
      obtain ⟨i₀, hi₀⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
      let v : ArchSpace n := hA.eigenvectorBasis i₀
      have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
      have hv_eig : (A + Aᴴ).toEuclideanLin v = (hA.eigenvalues i₀) • v :=
        toEuclideanLin_eq_of_mulVec _ _ _ (hA.mulVec_eigenvectorBasis i₀)
      have hray := hcA.re_inner_le_maxEigenvalue_mul_norm_sq v
      simp only [RCLike.re_to_real, hv_norm, one_pow, mul_one] at hray
      have hlin : (c • A + (c • A)ᴴ).toEuclideanLin v = (c * hA.maxEigenvalue) • v := by
        rw [hmat, map_smul, LinearMap.smul_apply, hv_eig, hi₀, smul_smul]
      rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at hray
      exact hray
    have hle2 : hcA.maxEigenvalue ≤ c * hA.maxEigenvalue := by
      obtain ⟨j₀, hj₀⟩ := hcA.isGreatest_range_eigenvalues_maxEigenvalue.1
      let w : ArchSpace n := hcA.eigenvectorBasis j₀
      have hw_norm : ‖w‖ = 1 := hcA.eigenvectorBasis.orthonormal.1 j₀
      have hw_eig : (c • A + (c • A)ᴴ).toEuclideanLin w = (hcA.eigenvalues j₀) • w :=
        toEuclideanLin_eq_of_mulVec _ _ _ (hcA.mulVec_eigenvectorBasis j₀)
      have hray := hA.re_inner_le_maxEigenvalue_mul_norm_sq w
      simp only [RCLike.re_to_real, hw_norm, one_pow, mul_one] at hray
      have hval : hcA.maxEigenvalue = c * ⟪w, (A + Aᴴ).toEuclideanLin w⟫_ℝ := by
        have h1 : ⟪w, (c • A + (c • A)ᴴ).toEuclideanLin w⟫_ℝ = hcA.maxEigenvalue := by
          rw [hw_eig, hj₀, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
        rw [← h1, hmat, map_smul, LinearMap.smul_apply, inner_smul_right]
      rw [hval]
      exact mul_le_mul_of_nonneg_left hray hc
    have heq : hcA.maxEigenvalue = c * hA.maxEigenvalue := le_antisymm hle2 hle1
    rw [heq]
    ring
  · simp [euclideanMatrixMeasure, h]

/-- Exact value of `euclideanMatrixMeasure` on `1 × 1` real matrices. -/
theorem euclideanMatrixMeasure_fin_one (c : ℝ) :
    euclideanMatrixMeasure (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = c := by
  have h1 : (0 : ℕ) < 1 := Nat.one_pos
  simp only [euclideanMatrixMeasure, h1, ↓reduceDIte]
  set A : Matrix (Fin 1) (Fin 1) ℝ := !![c]
  set hA := Matrix.isHermitian_add_transpose_self A
  obtain ⟨i₀, hi₀⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : ArchSpace 1 := hA.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  have hv_eig : (A + Aᴴ).toEuclideanLin v = (hA.eigenvalues i₀) • v :=
    toEuclideanLin_eq_of_mulVec _ _ _ (hA.mulVec_eigenvectorBasis i₀)
  have hinner : ⟪v, (A + Aᴴ).toEuclideanLin v⟫_ℝ = (2 * c) * ‖v‖ ^ 2 := by
    rw [inner_toEuclideanLin_add_conjTranspose, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    simp [A, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs]
    ring
  have heq : hA.maxEigenvalue = 2 * c := by
    have h2 : ⟪v, (A + Aᴴ).toEuclideanLin v⟫_ℝ = hA.maxEigenvalue := by
      rw [hv_eig, hi₀, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rw [hinner, hv_norm, one_pow, mul_one] at h2
    exact h2.symm
  rw [heq]
  ring

/-- Filippov regularization of a piecewise-smooth regime vector field `f` across a switching
surface `S` (`paper_00-5.tex:198-218, 1000-1004`), defined at each point `x` as the convex hull
of sequential limits of `f (u k)` along sequences `u k → x` avoiding `S`. -/
def filippovRegularization {n : ℕ} (f : ArchSpace n → ArchSpace n)
    (S : Set (ArchSpace n)) (x : ArchSpace n) : Set (ArchSpace n) :=
  convexHull ℝ {w : ArchSpace n | ∃ u : ℕ → ArchSpace n,
    Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ S) ∧ Tendsto (fun k ↦ f (u k)) atTop (𝓝 w)}

/-- Definitional unfolding of `filippovRegularization`. -/
theorem filippovRegularization_def {n : ℕ} (f : ArchSpace n → ArchSpace n)
    (S : Set (ArchSpace n)) (x : ArchSpace n) :
    filippovRegularization f S x =
      convexHull ℝ {w : ArchSpace n | ∃ u : ℕ → ArchSpace n,
        Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ S) ∧ Tendsto (fun k ↦ f (u k)) atTop (𝓝 w)} :=
  rfl

/-- Clarke generalized Jacobian $\mathcal{A}(x) := \partial_C f(x) =
\mathrm{co}\{\lim_{k \to \infty} \nabla f(x_k) : x_k \to x,\; x_k \notin S\}$
from Eqs. (38)–(39) (`eq:clarke_jacobian`, `eq:linearization_set`, `paper_00-5.tex:1016-1028`),
where $\nabla f(x_k)$ is the matrix representing the Fréchet derivative `fderiv ℝ f (x_k)`. -/
def clarkeLimitJacobian {n : ℕ} (f : ArchSpace n → ArchSpace n)
    (S : Set (ArchSpace n)) (x : ArchSpace n) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  convexHull ℝ {A : Matrix (Fin n) (Fin n) ℝ | ∃ u : ℕ → ArchSpace n,
    Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ S) ∧
    Tendsto (fun k ↦ fderiv ℝ f (u k)) atTop (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) A))}

/-- Definitional unfolding of `clarkeLimitJacobian`. -/
theorem clarkeLimitJacobian_def {n : ℕ} (f : ArchSpace n → ArchSpace n)
    (S : Set (ArchSpace n)) (x : ArchSpace n) :
    clarkeLimitJacobian f S x =
      convexHull ℝ {A : Matrix (Fin n) (Fin n) ℝ | ∃ u : ℕ → ArchSpace n,
        Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ S) ∧
        Tendsto (fun k ↦ fderiv ℝ f (u k)) atTop (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) A))} :=
  rfl

/-- Assumption 2.12 (`ass:resistance_driven`, `paper_00-5.tex:1033-1056`): resistance-driven
architectural adjustment with symmetric uniformly positive-definite locally Lipschitz mobility
matrix $M(x) \succeq m I$ ($m > 0$), smooth-regime gradient identity Eq. (41)
$F(x) = \{-M(x) \nabla \mathcal{R}(x)\}$ on $\mathrm{int}(K)$, and tangent-cone inclusion
Eq. (42) $F(x) \subseteq -M(x) \partial_C \mathcal{R}(x) + T_K(x)$ on $K$. -/
def IsResistanceDrivenAdjustment {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n)) (R : ArchSpace n → ℝ)
    (M : ArchSpace n → Matrix (Fin n) (Fin n) ℝ) (m : ℝ) : Prop :=
  0 < m ∧
  LocallyLipschitz (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) ∧
  (∀ x ∈ K, (M x).IsSymm) ∧
  (∀ x ∈ K, ∀ v : ArchSpace n,
    m * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (M x) v⟫_ℝ) ∧
  (∀ x ∈ interior K, F x =
    {-Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)
      ((InnerProductSpace.toDual ℝ (ArchSpace n)).symm (fderiv ℝ R x))}) ∧
  (∀ x ∈ K, F x ⊆
    (fun g ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (M x) g) ''
      VariationalAnalysis.clarkeGradSubdiff R x +
    Optimization.bouligandTangentCone K x)

/-- Assumption 2.13 (`ass:R_curvature`, `paper_00-5.tex:1064-1074`): $\mathcal{R}$ is $C^2$ on an
open neighborhood of $K$ and satisfies the uniform strong convexity Hessian lower bound
$\nabla^2 \mathcal{R}(x) \succeq \lambda I$ ($\lambda > 0$) for all $x \in K$. -/
def HasUniformResistanceCurvature {n : ℕ} (K : Set (ArchSpace n))
    (R : ArchSpace n → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧
  ∃ U : Set (ArchSpace n), IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 2 R U ∧
    ∀ x ∈ K, ∀ v : ArchSpace n, lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ R) x v v

/-- Assumption 2.16 (`ass:metric_regular`, `paper_00-5.tex:1208-1233`): metric regularity for a
locally Lipschitz symmetric matrix field $W : K \to \mathbb{R}^{n \times n}$ satisfying
$\underline{\lambda} I \preceq W(x) \preceq \overline{\lambda} I$ ($0 < \underline{\lambda} \le
\overline{\lambda}$) and bounded entrywise Clarke directional derivatives on $K \times F(K)$. -/
def IsMetricRegular {n : ℕ} (K : Set (ArchSpace n))
    (F : ArchSpace n → Set (ArchSpace n))
    (W : ArchSpace n → Matrix (Fin n) (Fin n) ℝ)
    (lamLower lamUpper : ℝ) : Prop :=
  0 < lamLower ∧
  lamLower ≤ lamUpper ∧
  LocallyLipschitz (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (W x)) ∧
  (∀ x ∈ K, (W x).IsSymm) ∧
  (∀ x ∈ K, ∀ d : ArchSpace n,
    lamLower * ‖d‖ ^ 2 ≤ ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (W x) d⟫_ℝ ∧
    ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (W x) d⟫_ℝ ≤ lamUpper * ‖d‖ ^ 2) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ v ∈ F x, ∀ i j : Fin n,
    |clarkeDirDerivReal (fun y ↦ W y i j) x v| ≤ B)

/-- Conformally weighted norm $\|\delta\|_{W(x)} := e^{W(x)} \|\delta\|$
(`eq:conformal_norm`, `paper_00-5.tex:1596-1601`). -/
def conformalNorm {n : ℕ} (W : ArchSpace n → ℝ) (x δ : ArchSpace n) : ℝ :=
  Real.exp (W x) * ‖δ‖

/-- Evaluation of `conformalNorm`. -/
@[simp]
theorem conformalNorm_apply {n : ℕ} (W : ArchSpace n → ℝ) (x δ : ArchSpace n) :
    conformalNorm W x δ = Real.exp (W x) * ‖δ‖ :=
  rfl

/-- Nonnegativity of `conformalNorm`. -/
theorem conformalNorm_nonneg {n : ℕ} (W : ArchSpace n → ℝ) (x δ : ArchSpace n) :
    0 ≤ conformalNorm W x δ :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- Under Assumption 2.19 (`\label{ass:weight_regularity}`, `paper_00-5.tex:1616-1625`), if the
conformal weight `W` is continuous on `K`, then `x ↦ Real.exp (W x)` and `x ↦ conformalNorm W x δ`
are continuous on `K`. -/
theorem continuousOn_conformalNorm_of_continuousOn {n : ℕ} {K : Set (ArchSpace n)}
    {W : ArchSpace n → ℝ} (hW : ContinuousOn W K) (δ : ArchSpace n) :
    ContinuousOn (fun x ↦ Real.exp (W x)) K ∧
    ContinuousOn (fun x ↦ conformalNorm W x δ) K :=
  ⟨Real.continuous_exp.comp_continuousOn hW,
    (Real.continuous_exp.comp_continuousOn hW).mul continuousOn_const⟩

end Papers.arxiv_2603_06705

end
