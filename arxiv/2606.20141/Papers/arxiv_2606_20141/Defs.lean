module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinzhang Cheng, "DASH: A Dimensionality
   Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio
   Selection", arXiv:2606.20141, https://arxiv.org/abs/2606.20141. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for DASH Convex MIQP Relaxation

This module defines the constrained quadratic program `(P1.1)`, its sparse MIQP `(P1.2)`,
binary-parametrized formulation `(P1.3)`, continuous relaxation `(P1.4)` and subproblem `(P1.4.1)`,
the regularized covariance matrix `regCov`, the non-degeneracy condition (Assumption 1), LICQ,
the Lagrangian and KKT system (Lemma 1), optimal primal/dual selectors, and the closed-form
value-function gradient (Theorem 3) from `arXiv:2606.20141`.

## Main definitions

- `Papers.arxiv_2606_20141.regCov`: Regularized covariance matrix
  `T_t Σ T_t + δ (I - T_t²)`.
- `Papers.arxiv_2606_20141.feasibleSet`: Parameterized feasible set `X(t)`.
- `Papers.arxiv_2606_20141.simplexSlice`: Relaxed attention polytope `𝒯`.
- `Papers.arxiv_2606_20141.binarySlice`: Discrete `k`-sparse binary set `𝒮`.
- `Papers.arxiv_2606_20141.NonDegenerateFeasible`: Assumption 1 (`assp1`).
- `Papers.arxiv_2606_20141.IsLICQAt`: Linear independence constraint qualification.
- `Papers.arxiv_2606_20141.IsKKTPoint`: KKT optimality conditions for `(P1.4.1)`.
- `Papers.arxiv_2606_20141.valueFun`, `optimalPrimal`, `optimalDualIneq`, `optimalDualEq`:
  Optimal value and primal/dual solution selectors.
- `Papers.arxiv_2606_20141.valueGradFormula`, `valueGrad`: Envelope gradient expression.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_20141

/-- Box-constraint matrix `G = [-I; I] ∈ ℝ^{(p + p) × p}` encoding `l ≤ T_t x ≤ u`. -/
def boxMatrix (p : ℕ) : Matrix (Fin p ⊕ Fin p) (Fin p) ℝ :=
  Matrix.fromRows (-1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Box-constraint right-hand side `b = [-l; u] ∈ ℝ^{p + p}`. -/
def boxRhs {p : ℕ} (l u : Fin p → ℝ) : Fin p ⊕ Fin p → ℝ :=
  Sum.elim (-l) u

/-- Aggregate weight constraint matrix `A = 1ᵀ ∈ ℝ^{1 × p}`. -/
def weightMatrix (p : ℕ) : Matrix (Fin 1) (Fin p) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Aggregate weight right-hand side `c = 1 ∈ ℝ¹`. -/
def weightRhs : Fin 1 → ℝ :=
  fun _ ↦ (1 : ℝ)

/-- Diagonal scaling operator `T_t = diag(t) ∈ ℝ^{p × p}`. -/
def diagOp {p : ℕ} (t : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal t

/-- Regularized covariance matrix `Σ̃_t = T_t Σ T_t + δ (I - T_t²)` from `(P1.4)`. -/
def regCov {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (t : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  diagOp t * cov * diagOp t + δ • ((1 : Matrix (Fin p) (Fin p) ℝ) - diagOp t * diagOp t)

/-- Continuous relaxation polytope `𝒯 = {t ∈ [0, 1]^p : ∑ᵢ tᵢ = k}` from `(P1.4)`. -/
def simplexSlice (p k : ℕ) : Set (Fin p → ℝ) :=
  {t | (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∑ i : Fin p, t i = (k : ℝ)}

/-- Discrete `k`-sparse binary vertices `𝒮 = {s ∈ {0, 1}^p : ∑ᵢ sᵢ = k}` from `(P1.3)`. -/
def binarySlice (p k : ℕ) : Set (Fin p → ℝ) :=
  {s | (∀ i, s i = 0 ∨ s i = 1) ∧ ∑ i : Fin p, s i = (k : ℝ)}

/-- Compact hypercube domain `ℬ = [-M, M]^p` from Section 3.1. -/
def boxDomain (p : ℕ) (M : ℝ) : Set (Fin p → ℝ) :=
  {x | ∀ i, -M ≤ x i ∧ x i ≤ M}

/-- Parameterized feasible set `X(t) = {x ∈ ℝ^p : G T_t x - b ≤ 0, A T_t x - c = 0}`
from `(P1.4)`. -/
def feasibleSet {p : ℕ} (l u t : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {x | (∀ a, (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a ≤ 0) ∧
    weightMatrix p *ᵥ (diagOp t *ᵥ x) - weightRhs = 0}

/-- Standard quadratic objective `f(x) = xᵀ Σ x - μᵀ x` from `(P1.1)` and `(P1.2)`. -/
def qpObj {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ x : Fin p → ℝ) : ℝ :=
  dotProduct x (cov *ᵥ x) - dotProduct μ x

/-- Discrete parametrized objective `f(s, x) = (T_s x)ᵀ Σ (T_s x) - μᵀ (T_s x)` from `(P1.3)`. -/
def discreteObj {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ s x : Fin p → ℝ) : ℝ :=
  qpObj cov μ (diagOp s *ᵥ x)

/-- Relaxed objective `f(t, x) = xᵀ Σ̃_t x - μᵀ T_t x` from `(P1.4)` and `(P1.4.1)`. -/
def relaxedObj {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) : ℝ :=
  dotProduct x (regCov cov δ t *ᵥ x) - dotProduct μ (diagOp t *ᵥ x)

/-- Lagrangian `L(x, λ, ν; t)` of subproblem `(P1.4.1)` from Lemma 1(3). -/
def lagrangian {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) : ℝ :=
  relaxedObj cov μ δ t x +
    dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) +
    nu * (∑ i : Fin p, t i * x i - 1)

/-- Coordinate index set `ℐ(x) = {i : lᵢ - tᵢ xᵢ = 0 ∨ tᵢ xᵢ - uᵢ = 0}` of active box bounds
from Assumption 1 (`assp1`). -/
def activeBoxSet {p : ℕ} (l u t x : Fin p → ℝ) : Set (Fin p) :=
  {i | l i - t i * x i = 0 ∨ t i * x i - u i = 0}

/-- Pointwise non-degeneracy at `x`: `supp(t) \ ℐ(x) ≠ ∅`. -/
def NonDegenerateAt {p : ℕ} (l u t x : Fin p → ℝ) : Prop :=
  (Function.support t \ activeBoxSet l u t x).Nonempty

/-- **Assumption 1 (`assp1`)**: The feasible set `X(t)` is non-degenerate, meaning
`supp(t) \ ℐ(x) ≠ ∅` for every `x ∈ X(t)`. -/
def NonDegenerateFeasible {p : ℕ} (l u t : Fin p → ℝ) : Prop :=
  ∀ x ∈ feasibleSet l u t, NonDegenerateAt l u t x

/-- Active inequality constraint index set `𝒜 = {a : (G T_t x - b)_a = 0}` in `Fin p ⊕ Fin p`. -/
def activeIneqSet {p : ℕ} (l u t x : Fin p → ℝ) : Set (Fin p ⊕ Fin p) :=
  {a | (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a = 0}

/-- Gradient with respect to `x` of the `a`-th inequality constraint `(G T_t x - b)_a`. -/
def constraintGradIneq {p : ℕ} (t : Fin p → ℝ) : Fin p ⊕ Fin p → (Fin p → ℝ)
  | Sum.inl i => fun j ↦ if j = i then -t i else 0
  | Sum.inr i => fun j ↦ if j = i then t i else 0

/-- Linear Independence Constraint Qualification (LICQ) at `x` for `(P1.4.1)`:
the equality constraint gradient `t` and all active inequality constraint gradients are
linearly independent over `ℝ`. -/
def IsLICQAt {p : ℕ} (l u t x : Fin p → ℝ) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun _ : Unit ↦ t)
      (fun a : activeIneqSet l u t x ↦ constraintGradIneq t a.1))

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for subproblem `(P1.4.1)` from Lemma 1(3). -/
structure IsKKTPoint {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) : Prop where
  /-- Stationarity: `2 Σ̃_t x - T_t μ + T_t Gᵀ λ + ν t = 0`. -/
  stationarity :
    (2 : ℝ) • (regCov cov δ t *ᵥ x) - diagOp t *ᵥ μ +
      diagOp t *ᵥ ((boxMatrix p)ᵀ *ᵥ lam) + nu • t = 0
  /-- Primal feasibility: `x ∈ X(t)`. -/
  primal_mem : x ∈ feasibleSet l u t
  /-- Dual feasibility: `λ ≥ 0`. -/
  dual_nonneg : ∀ a, 0 ≤ lam a
  /-- Complementary slackness: `λᵀ (G T_t x - b) = 0`. -/
  comp_slack : dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) = 0

/-- Optimal value function `f*(t) = inf {f(t, x) : x ∈ X(t)}` of `(P1.4.1)`. -/
noncomputable def valueFun {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t : Fin p → ℝ) : ℝ :=
  sInf (relaxedObj cov μ δ t '' feasibleSet l u t)

/-- Argmin correspondence `X*(t) = {x ∈ X(t) : f(t, x) = f*(t)}` of `(P1.4.1)`. -/
noncomputable def argminSet {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {x ∈ feasibleSet l u t | relaxedObj cov μ δ t x = valueFun cov μ l u δ t}

/-- Canonical selector for the primal minimizer `x*(t)` of `(P1.4.1)`. -/
noncomputable def optimalPrimal {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ)
    (δ : ℝ) (t : Fin p → ℝ) : Fin p → ℝ := by
  classical
  exact if h : (argminSet cov μ l u δ t).Nonempty then h.choose else 0

/-- Canonical selector for the optimal inequality dual multiplier `λ*(t)` of `(P1.4.1)`. -/
noncomputable def optimalDualIneq {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ)
    (δ : ℝ) (t : Fin p → ℝ) : Fin p ⊕ Fin p → ℝ := by
  classical
  exact if h : ∃ pair : (Fin p ⊕ Fin p → ℝ) × ℝ,
      IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t) pair.1 pair.2
    then h.choose.1 else 0

/-- Canonical selector for the optimal equality dual multiplier `ν*(t)` of `(P1.4.1)`. -/
noncomputable def optimalDualEq {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ)
    (δ : ℝ) (t : Fin p → ℝ) : ℝ := by
  classical
  exact if h : ∃ pair : (Fin p ⊕ Fin p → ℝ) × ℝ,
      IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t) pair.1 pair.2
    then h.choose.2 else 0

/-- Closed-form envelope gradient expression from Theorem 3 (`theo3`):
`[2 tᵀ T_x (Σ - δ I) T_x - μᵀ T_x + λᵀ G T_x + νᵀ A T_x]ᵀ`. -/
def valueGradFormula {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) : Fin p → ℝ :=
  (2 : ℝ) • ((diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x) *ᵥ t) -
    diagOp x *ᵥ μ +
    diagOp x *ᵥ ((boxMatrix p)ᵀ *ᵥ lam) +
    nu • x

/-- Value-function gradient vector `∇_t f*(t)` evaluated at `(x*(t), λ*(t), ν*(t))`. -/
noncomputable def valueGrad {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ)
    (δ : ℝ) (t : Fin p → ℝ) : Fin p → ℝ :=
  valueGradFormula cov μ δ t
    (optimalPrimal cov μ l u δ t)
    (optimalDualIneq cov μ l u δ t)
    (optimalDualEq cov μ l u δ t)

/-- Linear functional `v ↦ g ⬝ᵥ v` on `Fin p → ℝ` as a continuous linear map. -/
noncomputable def dotProductCLM {p : ℕ} (g : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin p, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i

/-! ### Basic Semantic API Lemmas -/

@[simp]
theorem dotProductCLM_apply {p : ℕ} (g v : Fin p → ℝ) :
    dotProductCLM g v = dotProduct g v := by
  simp [dotProductCLM, dotProduct]

@[simp]
theorem diagOp_mulVec {p : ℕ} (t x : Fin p → ℝ) (i : Fin p) :
    (diagOp t *ᵥ x) i = t i * x i := by
  simp [diagOp, Matrix.mulVec_diagonal]

@[simp]
theorem diagOp_transpose {p : ℕ} (t : Fin p → ℝ) :
    (diagOp t)ᵀ = diagOp t := by
  simp [diagOp]

theorem boxMatrix_mulVec_inl {p : ℕ} (y : Fin p → ℝ) (i : Fin p) :
    (boxMatrix p *ᵥ y) (Sum.inl i) = -y i := by
  simp [boxMatrix, Matrix.fromRows_mulVec, Matrix.neg_mulVec]

theorem boxMatrix_mulVec_inr {p : ℕ} (y : Fin p → ℝ) (i : Fin p) :
    (boxMatrix p *ᵥ y) (Sum.inr i) = y i := by
  simp [boxMatrix, Matrix.fromRows_mulVec]

theorem boxMatrix_transpose_mulVec {p : ℕ} (lam : Fin p ⊕ Fin p → ℝ) (i : Fin p) :
    ((boxMatrix p)ᵀ *ᵥ lam) i = lam (Sum.inr i) - lam (Sum.inl i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, boxMatrix, Matrix.transpose_apply,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply]
  have h1 : ∑ j : Fin p, -(if j = i then (1 : ℝ) else 0) * lam (Sum.inl j) =
      -lam (Sum.inl i) := by
    simp
  have h2 : ∑ j : Fin p, (if j = i then (1 : ℝ) else 0) * lam (Sum.inr j) =
      lam (Sum.inr i) := by
    simp
  rw [h1, h2]
  ring

theorem weightMatrix_mulVec {p : ℕ} (y : Fin p → ℝ) (i : Fin 1) :
    (weightMatrix p *ᵥ y) i = ∑ j : Fin p, y j := by
  simp [weightMatrix, Matrix.mulVec, dotProduct]

theorem boxConstraint_inl {p : ℕ} (l u t x : Fin p → ℝ) (i : Fin p) :
    (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) (Sum.inl i) = l i - t i * x i := by
  simp only [Pi.sub_apply, boxMatrix_mulVec_inl, diagOp_mulVec, boxRhs, Sum.elim_inl, Pi.neg_apply]
  ring

theorem boxConstraint_inr {p : ℕ} (l u t x : Fin p → ℝ) (i : Fin p) :
    (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) (Sum.inr i) = t i * x i - u i := by
  simp only [Pi.sub_apply, boxMatrix_mulVec_inr, diagOp_mulVec, boxRhs, Sum.elim_inr]

/-- Coordinate characterization of membership in `feasibleSet l u t`. -/
theorem mem_feasibleSet_iff {p : ℕ} {l u t x : Fin p → ℝ} :
    x ∈ feasibleSet l u t ↔
      (∀ i, l i ≤ t i * x i ∧ t i * x i ≤ u i) ∧ ∑ i : Fin p, t i * x i = 1 := by
  rw [feasibleSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hineq, heq⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have h := hineq (Sum.inl i)
      rw [boxConstraint_inl] at h
      linarith
    · have h := hineq (Sum.inr i)
      rw [boxConstraint_inr] at h
      linarith
    · have h := congr_fun heq 0
      simp only [Pi.sub_apply, Pi.zero_apply, weightMatrix_mulVec, diagOp_mulVec, weightRhs] at h
      linarith
  · rintro ⟨hlu, hsum⟩
    refine ⟨fun a ↦ ?_, ?_⟩
    · cases a with
      | inl i =>
        rw [boxConstraint_inl]
        linarith [(hlu i).1]
      | inr i =>
        rw [boxConstraint_inr]
        linarith [(hlu i).2]
    · ext j
      simp only [Pi.sub_apply, Pi.zero_apply, weightMatrix_mulVec, diagOp_mulVec, weightRhs]
      linarith

/-- Coordinate formula for `regCov cov δ t *ᵥ x`. -/
theorem regCov_mulVec_apply {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) (i : Fin p) :
    (regCov cov δ t *ᵥ x) i =
      t i * (∑ j : Fin p, cov i j * (t j * x j)) + δ * (1 - t i ^ 2) * x i := by
  have h1 : ((diagOp t * cov * diagOp t) *ᵥ x) i =
      t i * ∑ j : Fin p, cov i j * (t j * x j) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagOp_mulVec]
    congr 1
    change ∑ j : Fin p, cov i j * (diagOp t *ᵥ x) j = _
    simp only [diagOp_mulVec]
  have h2 : (((1 : Matrix (Fin p) (Fin p) ℝ) - diagOp t * diagOp t) *ᵥ x) i =
      (1 - t i ^ 2) * x i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply, diagOp_mulVec]
    ring
  simp only [regCov, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h1, h2]
  ring

/-- Quadratic-form expansion of `xᵀ Σ̃_t x`. -/
theorem dotProduct_regCov_mulVec {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) :
    dotProduct x (regCov cov δ t *ᵥ x) =
      dotProduct (diagOp t *ᵥ x) (cov *ᵥ (diagOp t *ᵥ x)) +
        δ * ∑ i : Fin p, (1 - t i ^ 2) * x i ^ 2 := by
  rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [regCov_mulVec_apply, diagOp_mulVec]
  have hmv : (cov *ᵥ (diagOp t *ᵥ x)) i = ∑ j : Fin p, cov i j * (t j * x j) := by
    change ∑ j : Fin p, cov i j * (diagOp t *ᵥ x) j = _
    simp only [diagOp_mulVec]
  rw [hmv]
  ring

/-- Coordinate expansion of `relaxedObj cov μ δ t x`. -/
theorem relaxedObj_eq {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) :
    relaxedObj cov μ δ t x =
      dotProduct (diagOp t *ᵥ x) (cov *ᵥ (diagOp t *ᵥ x)) +
        δ * ∑ i : Fin p, (1 - t i ^ 2) * x i ^ 2 -
        ∑ i : Fin p, μ i * (t i * x i) := by
  rw [relaxedObj, dotProduct_regCov_mulVec]
  simp only [dotProduct, diagOp_mulVec]

/-- Symmetry of `regCov cov δ t` when `cov` is symmetric (`cov.IsHermitian`). -/
theorem regCov_isHermitian {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.IsHermitian)
    (δ : ℝ) (t : Fin p → ℝ) : (regCov cov δ t).IsHermitian := by
  have hcovT : covᵀ = cov := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hcov
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [regCov, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one, diagOp_transpose, hcovT, Matrix.mul_assoc]

/-- Coordinate form of KKT stationarity (line 741 of `main.tex`). -/
theorem isKKTPoint_stationarity_coord {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) (i : Fin p) :
    2 * t i * (∑ j : Fin p, cov i j * (t j * x j)) + 2 * δ * (1 - t i ^ 2) * x i -
      t i * μ i + t i * (lam (Sum.inr i) - lam (Sum.inl i)) + nu * t i = 0 := by
  have h := congr_fun hkkt.stationarity i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    regCov_mulVec_apply, diagOp_mulVec, boxMatrix_transpose_mulVec] at h
  linarith

/-- Row-vector form of KKT stationarity matching Lemma 1(3a) (line 193 of `main.tex`). -/
theorem isKKTPoint_stationarity_row {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    (hcov : cov.IsHermitian) {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ}
    {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ} (hkkt : IsKKTPoint cov μ l u δ t x lam nu) :
    (2 : ℝ) • (x ᵥ* regCov cov δ t) - μ ᵥ* diagOp t +
      lam ᵥ* (boxMatrix p * diagOp t) +
      (fun _ : Fin 1 ↦ nu) ᵥ* (weightMatrix p * diagOp t) = 0 := by
  have hregT : (regCov cov δ t)ᵀ = regCov cov δ t := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      regCov_isHermitian hcov δ t
  ext i
  have h := isKKTPoint_stationarity_coord hkkt i
  have hx : (x ᵥ* regCov cov δ t) i = (regCov cov δ t *ᵥ x) i := by
    rw [← Matrix.mulVec_transpose, hregT]
  have hμ : (μ ᵥ* diagOp t) i = t i * μ i := by
    rw [← Matrix.mulVec_transpose, diagOp_transpose, diagOp_mulVec]
  have hlam : (lam ᵥ* (boxMatrix p * diagOp t)) i =
      t i * (lam (Sum.inr i) - lam (Sum.inl i)) := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, diagOp_transpose, ← Matrix.mulVec_mulVec,
      diagOp_mulVec, boxMatrix_transpose_mulVec]
  have hnu : ((fun _ : Fin 1 ↦ nu) ᵥ* (weightMatrix p * diagOp t)) i = nu * t i := by
    simp [Matrix.vecMul, dotProduct, weightMatrix, diagOp, Matrix.mul_diagonal]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    hx, hμ, hlam, hnu, regCov_mulVec_apply]
  linarith

/-- Complementary slackness holds term-by-term for every constraint index `a`. -/
theorem isKKTPoint_comp_slack_each {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) (a : Fin p ⊕ Fin p) :
    lam a * (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a = 0 := by
  have hle : ∀ b : Fin p ⊕ Fin p,
      0 ≤ -(lam b * (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) b) := fun b ↦ by
    have h1 := hkkt.dual_nonneg b
    have h2 := hkkt.primal_mem.1 b
    nlinarith
  have hsum : ∑ b : Fin p ⊕ Fin p,
      -(lam b * (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) b) = 0 := by
    rw [Finset.sum_neg_distrib]
    have hcs : ∑ b : Fin p ⊕ Fin p,
        lam b * (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) b = 0 := hkkt.comp_slack
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hle b)).mp hsum a (Finset.mem_univ a)
  linarith

/-- Inactive lower bound implies zero lower-bound dual multiplier. -/
theorem isKKTPoint_lam_inl_eq_zero {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) {i : Fin p} (hlt : l i < t i * x i) :
    lam (Sum.inl i) = 0 := by
  have h := isKKTPoint_comp_slack_each hkkt (Sum.inl i)
  rw [boxConstraint_inl] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact h0
  · linarith

/-- Inactive upper bound implies zero upper-bound dual multiplier. -/
theorem isKKTPoint_lam_inr_eq_zero {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) {i : Fin p} (hlt : t i * x i < u i) :
    lam (Sum.inr i) = 0 := by
  have h := isKKTPoint_comp_slack_each hkkt (Sum.inr i)
  rw [boxConstraint_inr] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact h0
  · linarith

/-- Coordinate expansion of `valueGradFormula`, matching line 261 of `main.tex`. -/
theorem valueGradFormula_coord {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.IsHermitian)
    (μ : Fin p → ℝ) (δ : ℝ) (t x : Fin p → ℝ) (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) (i : Fin p) :
    valueGradFormula cov μ δ t x lam nu i =
      2 * (x i) ^ 2 * (cov i i - δ) * t i +
        x i * ((lam (Sum.inr i) - lam (Sum.inl i)) + nu - μ i +
          2 * ∑ j ∈ Finset.univ.erase i, t j * cov j i * x j) := by
  have hcovT : covᵀ = cov := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hcov
  have hsym : ∀ j, cov i j = cov j i := fun j ↦ by
    have h := congr_arg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j) hcovT
    simpa [Matrix.transpose_apply] using h.symm
  have hquad :
      ((diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x) *ᵥ t) i =
        x i * ∑ j : Fin p, (cov i j - δ * (if i = j then 1 else 0)) * (x j * t j) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagOp_mulVec]
    congr 1
    change ∑ j : Fin p, (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) i j * (diagOp x *ᵥ t) j = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, diagOp_mulVec]
  have hsplit :
      ∑ j : Fin p, (cov i j - δ * (if i = j then 1 else 0)) * (x j * t j) =
        (cov i i - δ) * (x i * t i) + ∑ j ∈ Finset.univ.erase i, t j * cov j i * x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [ite_eq_right (fun h ↦ absurd h hne), hsym j]
      ring
  simp only [valueGradFormula, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hquad, hsplit, diagOp_mulVec, boxMatrix_transpose_mulVec]
  ring

/-- Row-vector form of `valueGradFormula`, matching line 242 of `main.tex`. -/
theorem valueGradFormula_eq_vecMul {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    (hcov : cov.IsHermitian) (μ : Fin p → ℝ) (δ : ℝ) (t x : Fin p → ℝ)
    (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) :
    valueGradFormula cov μ δ t x lam nu =
      (2 : ℝ) • (t ᵥ* (diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x)) -
        μ ᵥ* diagOp x +
        lam ᵥ* (boxMatrix p * diagOp x) +
        (fun _ : Fin 1 ↦ nu) ᵥ* (weightMatrix p * diagOp x) := by
  have hcovT : covᵀ = cov := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hcov
  have hMT : (diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x)ᵀ =
      diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x := by
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, diagOp_transpose, hcovT, Matrix.mul_assoc]
  ext i
  have h1 : (t ᵥ* (diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x)) i =
      ((diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x) *ᵥ t) i := by
    rw [← Matrix.mulVec_transpose, hMT]
  have h2 : (μ ᵥ* diagOp x) i = (diagOp x *ᵥ μ) i := by
    rw [← Matrix.mulVec_transpose, diagOp_transpose]
  have h3 : (lam ᵥ* (boxMatrix p * diagOp x)) i = (diagOp x *ᵥ ((boxMatrix p)ᵀ *ᵥ lam)) i := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, diagOp_transpose, ← Matrix.mulVec_mulVec]
  have h4 : ((fun _ : Fin 1 ↦ nu) ᵥ* (weightMatrix p * diagOp x)) i = nu * x i := by
    simp [Matrix.vecMul, dotProduct, weightMatrix, diagOp, Matrix.mul_diagonal]
  simp only [valueGradFormula, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    h1, h2, h3, h4]

/-- The Lagrangian at any KKT point equals the objective value `f(t, x)`. -/
theorem lagrangian_eq_relaxedObj_of_isKKTPoint {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) :
    lagrangian cov μ l u δ t x lam nu = relaxedObj cov μ δ t x := by
  have heq := (mem_feasibleSet_iff.mp hkkt.primal_mem).2
  rw [lagrangian, hkkt.comp_slack, heq]
  ring

/-- `optimalPrimal` lies in `argminSet` whenever a minimizer exists. -/
theorem optimalPrimal_mem_argminSet {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t : Fin p → ℝ} (hne : (argminSet cov μ l u δ t).Nonempty) :
    optimalPrimal cov μ l u δ t ∈ argminSet cov μ l u δ t := by
  classical
  simp only [optimalPrimal, dite_eq_left hne]
  exact hne.choose_spec

/-- If `x` is the unique minimizer in `argminSet`, then `optimalPrimal = x`. -/
theorem optimalPrimal_eq_of_unique {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t x : Fin p → ℝ} (hx : x ∈ argminSet cov μ l u δ t)
    (huniq : ∀ y ∈ argminSet cov μ l u δ t, y = x) :
    optimalPrimal cov μ l u δ t = x :=
  huniq _ (optimalPrimal_mem_argminSet ⟨x, hx⟩)

/-- The selected `(optimalDualIneq, optimalDualEq)` satisfies KKT whenever any KKT pair exists. -/
theorem isKKTPoint_optimal {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t : Fin p → ℝ}
    (hex : ∃ lam nu, IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t) lam nu) :
    IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t)
      (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) := by
  classical
  have hex' : ∃ pair : (Fin p ⊕ Fin p → ℝ) × ℝ,
      IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t) pair.1 pair.2 := by
    rcases hex with ⟨lam, nu, h⟩
    exact ⟨⟨lam, nu⟩, h⟩
  simp only [optimalDualIneq, optimalDualEq, dite_eq_left hex']
  exact hex'.choose_spec

/-- `binarySlice p k` is a subset of `simplexSlice p k`. -/
theorem binarySlice_subset_simplexSlice (p k : ℕ) :
    binarySlice p k ⊆ simplexSlice p k := by
  rintro s ⟨hbin, hsum⟩
  refine ⟨fun i ↦ ?_, hsum⟩
  rcases hbin i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Semantic characterization of `qpObj` in matrix-vector form. -/
theorem qpObj_formula {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ x : Fin p → ℝ) :
    qpObj cov μ x = dotProduct x (cov *ᵥ x) - dotProduct μ x := by
  rfl

/-- Semantic characterization of `relaxedObj` in matrix-vector form. -/
theorem relaxedObj_formula {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) :
    relaxedObj cov μ δ t x =
      dotProduct x (regCov cov δ t *ᵥ x) - dotProduct μ (diagOp t *ᵥ x) := by
  rfl

/-- Semantic characterization of `discreteObj` in matrix-vector form. -/
theorem discreteObj_formula {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ s x : Fin p → ℝ) :
    discreteObj cov μ s x =
      dotProduct (diagOp s *ᵥ x) (cov *ᵥ (diagOp s *ᵥ x)) - dotProduct μ (diagOp s *ᵥ x) := by
  rfl

/-- Entrywise formula for `regCov cov δ t`. -/
theorem regCov_entry {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (t : Fin p → ℝ)
    (i j : Fin p) :
    regCov cov δ t i j =
      t i * cov i j * t j +
        δ * ((if i = j then (1 : ℝ) else 0) - t i * t j * (if i = j then 1 else 0)) := by
  simp only [regCov, diagOp, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Characterization of `valueFun` as the infimum over `feasibleSet`. -/
theorem valueFun_eq_sInf {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t : Fin p → ℝ) :
    valueFun cov μ l u δ t = sInf (relaxedObj cov μ δ t '' feasibleSet l u t) := by
  rfl

/-- Membership characterization for `argminSet`. -/
theorem mem_argminSet_iff {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ} {δ : ℝ}
    {t x : Fin p → ℝ} :
    x ∈ argminSet cov μ l u δ t ↔
      x ∈ feasibleSet l u t ∧ relaxedObj cov μ δ t x = valueFun cov μ l u δ t := by
  exact Iff.rfl

/-- Membership characterization for `simplexSlice`. -/
theorem mem_simplexSlice_iff {p k : ℕ} {t : Fin p → ℝ} :
    t ∈ simplexSlice p k ↔ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∑ i : Fin p, t i = (k : ℝ) := by
  exact Iff.rfl

/-- Membership characterization for `binarySlice`. -/
theorem mem_binarySlice_iff {p k : ℕ} {s : Fin p → ℝ} :
    s ∈ binarySlice p k ↔ (∀ i, s i = 0 ∨ s i = 1) ∧ ∑ i : Fin p, s i = (k : ℝ) := by
  exact Iff.rfl

/-- Membership characterization for `boxDomain`. -/
theorem mem_boxDomain_iff {p : ℕ} {M : ℝ} {x : Fin p → ℝ} :
    x ∈ boxDomain p M ↔ ∀ i, -M ≤ x i ∧ x i ≤ M := by
  exact Iff.rfl

/-- Membership characterization for `activeBoxSet`. -/
theorem mem_activeBoxSet_iff {p : ℕ} {l u t x : Fin p → ℝ} {i : Fin p} :
    i ∈ activeBoxSet l u t x ↔ l i - t i * x i = 0 ∨ t i * x i - u i = 0 := by
  exact Iff.rfl

/-- Membership characterization for `activeIneqSet`. -/
theorem mem_activeIneqSet_iff {p : ℕ} {l u t x : Fin p → ℝ} {a : Fin p ⊕ Fin p} :
    a ∈ activeIneqSet l u t x ↔ (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a = 0 := by
  exact Iff.rfl

/-- Evaluation of `constraintGradIneq` on a lower-bound index. -/
@[simp]
theorem constraintGradIneq_inl {p : ℕ} (t : Fin p → ℝ) (i j : Fin p) :
    constraintGradIneq t (Sum.inl i) j = if j = i then -t i else 0 := by
  rfl

/-- Evaluation of `constraintGradIneq` on an upper-bound index. -/
@[simp]
theorem constraintGradIneq_inr {p : ℕ} (t : Fin p → ℝ) (i j : Fin p) :
    constraintGradIneq t (Sum.inr i) j = if j = i then t i else 0 := by
  rfl

/-- Every feasible point satisfies all box inequality constraints `G T_t x - b ≤ 0`. -/
theorem feasibleSet_ineq_nonpos {p : ℕ} {l u t x : Fin p → ℝ} (hx : x ∈ feasibleSet l u t)
    (a : Fin p ⊕ Fin p) :
    (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a ≤ 0 :=
  hx.1 a

/-- Constructing membership in `feasibleSet` from the box inequalities and weight equality. -/
theorem mem_feasibleSet_of_ineq_sum {p : ℕ} {l u t x : Fin p → ℝ}
    (hineq : ∀ a, (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a ≤ 0)
    (hsum : ∑ i : Fin p, t i * x i = 1) :
    x ∈ feasibleSet l u t := by
  rw [mem_feasibleSet_iff]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, hsum⟩
  · have h := hineq (Sum.inl i); rw [boxConstraint_inl] at h; linarith
  · have h := hineq (Sum.inr i); rw [boxConstraint_inr] at h; linarith

/-- Feasibility depends on `x` only through `T_t x`. -/
theorem mem_feasibleSet_congr_diagOp {p : ℕ} {l u t x y : Fin p → ℝ}
    (h : diagOp t *ᵥ y = diagOp t *ᵥ x) :
    y ∈ feasibleSet l u t ↔ x ∈ feasibleSet l u t := by
  simp only [feasibleSet, Set.mem_ofPred_eq, h]

/-- Formula for `lagrangian`. -/
theorem lagrangian_formula {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t x : Fin p → ℝ) (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) :
    lagrangian cov μ l u δ t x lam nu =
      relaxedObj cov μ δ t x +
        dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) +
        nu * (∑ i : Fin p, t i * x i - 1) := by
  rfl

/-- Characterization of `IsLICQAt`. -/
theorem isLICQAt_iff {p : ℕ} {l u t x : Fin p → ℝ} :
    IsLICQAt l u t x ↔
      LinearIndependent ℝ
        (Sum.elim (fun _ : Unit ↦ t)
          (fun a : activeIneqSet l u t x ↦ constraintGradIneq t a.1)) := by
  exact Iff.rfl

/-- Characterization of `NonDegenerateAt`. -/
theorem nonDegenerateAt_iff {p : ℕ} {l u t x : Fin p → ℝ} :
    NonDegenerateAt l u t x ↔ (Function.support t \ activeBoxSet l u t x).Nonempty := by
  exact Iff.rfl

/-- Characterization of `NonDegenerateFeasible`. -/
theorem nonDegenerateFeasible_iff {p : ℕ} {l u t : Fin p → ℝ} :
    NonDegenerateFeasible l u t ↔ ∀ x ∈ feasibleSet l u t, NonDegenerateAt l u t x := by
  exact Iff.rfl

/-- Evaluation of `valueGrad` via `valueGradFormula`. -/
theorem valueGrad_eq {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t : Fin p → ℝ) :
    valueGrad cov μ l u δ t =
      valueGradFormula cov μ δ t
        (optimalPrimal cov μ l u δ t)
        (optimalDualIneq cov μ l u δ t)
        (optimalDualEq cov μ l u δ t) := by
  rfl

end Papers.arxiv_2606_20141
