/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Boyu Han, Ivano Notarnicola, Karl H.
   Johansson, Apostolos I. Rikos, "Affine-coupled Distributed Optimization via Distributed
   Proximal Jacobian ADMM with Quantized Communication", arXiv:2604.14861 (v1),
   https://arxiv.org/abs/2604.14861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Affine-Coupled Resource Allocation, Lagrangians, Network Assumptions, and Centralized PJ-ADMM

Problem formulation, Lagrangian and augmented Lagrangian saddle-point theory, digraph network and
convexity assumptions, quadratic weighted semi-norms, centralized Proximal Jacobian ADMM
(PJ-ADMM) step specification, convex-plus-quadratic first-order variational inequality, and
two-node intended-domain non-vacuity witnesses for distributed affine-coupled resource allocation.

## Main declarations

* **Linear action & problem structure**: `Papers.arxiv_2604_14861.matApply`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.totalObj`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.constraintResidual`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.IsFeasible`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.IsOptimal`.
* **Lagrangian & saddle points**: `Papers.arxiv_2604_14861.AffineCoupledProblem.lagrangian`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.augLagrangian`,
  `Papers.arxiv_2604_14861.IsSaddlePoint`,
  `Papers.arxiv_2604_14861.IsSaddlePoint.isFeasible`,
  `Papers.arxiv_2604_14861.IsSaddlePoint.isOptimal`,
  `Papers.arxiv_2604_14861.IsSaddlePoint.lagrangian_sub_nonneg`,
  `Papers.arxiv_2604_14861.IsSaddlePoint.lagrangian_eq_totalObj`.
* **Network & convexity assumptions**: `Papers.arxiv_2604_14861.IsStronglyConnectedNetwork`,
  `Papers.arxiv_2604_14861.IsStronglyConnectedNetwork.isStronglyConnected`,
  `Papers.arxiv_2604_14861.IsConvexProblem`.
* **Quadratic norms, centralized PJ-ADMM & variational optimality**:
  `Papers.arxiv_2604_14861.quadNormSq`,
  `Papers.arxiv_2604_14861.dotProduct_sub_mulVec_sub_eq`,
  `Papers.arxiv_2604_14861.IsCentralizedPJStep`,
  `Papers.arxiv_2604_14861.isMin_convex_add_quad_variational`.
* **Non-vacuity witnesses**: `Papers.arxiv_2604_14861.twoNodeQuadraticProblem`,
  `Papers.arxiv_2604_14861.twoNodeCompleteDigraph`,
  `Papers.arxiv_2604_14861.isStronglyConnectedNetwork_twoNodeCompleteDigraph`,
  `Papers.arxiv_2604_14861.isConvexProblem_twoNodeQuadraticProblem`,
  `Papers.arxiv_2604_14861.isSaddlePoint_twoNodeQuadraticProblem`.

## Source correspondence

Formalizes `arXiv:2604.14861v1`:

* Section 3.1 (Eqs. (2)–(3)): `Papers.arxiv_2604_14861.AffineCoupledProblem`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.totalObj`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.constraintResidual`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.IsFeasible`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.IsOptimal`.
* Section 3.2 (Eqs. (4)–(5)): `Papers.arxiv_2604_14861.AffineCoupledProblem.lagrangian`,
  `Papers.arxiv_2604_14861.AffineCoupledProblem.augLagrangian`,
  `Papers.arxiv_2604_14861.IsSaddlePoint`.
* Section 3.2 (Eq. (6)): `Papers.arxiv_2604_14861.IsCentralizedPJStep`.
* Section 4 (Assumptions 1–2, Eq. (7)): `Papers.arxiv_2604_14861.IsStronglyConnectedNetwork`,
  `Papers.arxiv_2604_14861.IsConvexProblem`.
* Section 4.1 (Eq. (8)): `Papers.arxiv_2604_14861.AffineCoupledProblem.constraintResidual`.
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2604_14861

/-! ### 1. Matrix-vector action and affine-coupled resource allocation problem -/

section MatrixAction

/-- Apply a real `m × d` matrix `A` to a vector `x : EuclideanSpace ℝ (Fin d)` in `L²` space. -/
def matApply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Unfolded formula for `Papers.arxiv_2604_14861.matApply`. -/
theorem matApply_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matApply A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem matApply_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    matApply A x i = (A *ᵥ x.ofLp) i := rfl

@[simp, grind =]
theorem matApply_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    matApply A 0 = 0 := by
  ext i; simp

@[simp, grind =]
theorem matApply_add {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    matApply A (x + y) = matApply A x + matApply A y := by
  ext i; simp [Matrix.mulVec_add]

@[simp, grind =]
theorem matApply_sub {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    matApply A (x - y) = matApply A x - matApply A y := by
  ext i; simp [Matrix.mulVec_sub]

@[simp, grind =]
theorem matApply_neg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matApply A (-x) = -matApply A x := by
  ext i; simp [Matrix.mulVec_neg]

@[simp, grind =]
theorem matApply_smul {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matApply A (c • x) = c • matApply A x := by
  ext i; simp [Matrix.mulVec_smul]

/-- Adjoint identity for `Papers.arxiv_2604_14861.matApply`:
`⟪y, matApply A x⟫_ℝ = ⟪matApply Aᵀ y, x⟫_ℝ`. -/
theorem inner_matApply_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪y, matApply A x⟫_ℝ = ⟪matApply Aᵀ y, x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matApply_apply]
  change (∑ i : Fin m, (A *ᵥ x.ofLp) i * y.ofLp i) =
    ∑ j : Fin d, x.ofLp j * (Aᵀ *ᵥ y.ofLp) j
  have hdot : dotProduct (A *ᵥ x.ofLp) y.ofLp = dotProduct x.ofLp (Aᵀ *ᵥ y.ofLp) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  simpa [dotProduct] using hdot

end MatrixAction

/-- Distributed affine-coupled resource allocation problem over a finite agent set `V`, with
local objective `obj i : ℝ^{n i} → ℝ`, coupling matrix `coupMat i : ℝ^{m × n i}`, and
global resource target `rhs : ℝ^m`. -/
@[ext]
structure AffineCoupledProblem (V : Type*) [Fintype V] (n : V → ℕ) (m : ℕ) where
  /-- Local cost function at agent `i`. -/
  obj : (i : V) → EuclideanSpace ℝ (Fin (n i)) → ℝ
  /-- Coupling matrix mapping agent `i`'s local decision into `ℝ^m`. -/
  coupMat : (i : V) → Matrix (Fin m) (Fin (n i)) ℝ
  /-- Global right-hand side resource vector in `ℝ^m`. -/
  rhs : EuclideanSpace ℝ (Fin m)

namespace AffineCoupledProblem

section ProblemDefs

variable {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m)

/-- Global objective `∑ i : V, P.obj i (x i)` of an affine-coupled resource allocation problem. -/
def totalObj (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) : ℝ :=
  ∑ i : V, P.obj i (x i)

/-- Unfolded formula for `Papers.arxiv_2604_14861.AffineCoupledProblem.totalObj`. -/
theorem totalObj_def : P.totalObj = fun x ↦ ∑ i : V, P.obj i (x i) := rfl

@[simp, grind =]
theorem totalObj_apply (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    P.totalObj x = ∑ i : V, P.obj i (x i) := rfl

/-- Global coupling constraint residual `(∑ i : V, matApply (P.coupMat i) (x i)) - P.rhs`. -/
def constraintResidual (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    EuclideanSpace ℝ (Fin m) :=
  (∑ i : V, matApply (P.coupMat i) (x i)) - P.rhs

/-- Unfolded formula for `Papers.arxiv_2604_14861.AffineCoupledProblem.constraintResidual`. -/
theorem constraintResidual_def (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    P.constraintResidual x = (∑ i : V, matApply (P.coupMat i) (x i)) - P.rhs := rfl

/-- Feasibility predicate: the global affine coupling residual vanishes. -/
def IsFeasible (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) : Prop :=
  P.constraintResidual x = 0

@[simp, grind =]
theorem isFeasible_iff (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    P.IsFeasible x ↔ P.constraintResidual x = 0 := Iff.rfl

/-- Alternative characterization of feasibility as
`∑ i : V, matApply (P.coupMat i) (x i) = P.rhs`. -/
theorem isFeasible_iff_sum_eq (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    P.IsFeasible x ↔ (∑ i : V, matApply (P.coupMat i) (x i)) = P.rhs :=
  sub_eq_zero

/-- Global constrained optimality predicate for `P`. -/
def IsOptimal (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) : Prop :=
  P.IsFeasible x ∧ ∀ y, P.IsFeasible y → P.totalObj x ≤ P.totalObj y

theorem isOptimal_iff (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    P.IsOptimal x ↔ P.IsFeasible x ∧ ∀ y, P.IsFeasible y → P.totalObj x ≤ P.totalObj y :=
  Iff.rfl

/-! ### 2. Lagrangian and augmented Lagrangian -/

/-- Ordinary Lagrangian `P.totalObj x + ⟪lam, P.constraintResidual x⟫_ℝ`. -/
def lagrangian (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.totalObj x + ⟪lam, P.constraintResidual x⟫_ℝ

/-- Unfolded formula for `Papers.arxiv_2604_14861.AffineCoupledProblem.lagrangian`. -/
theorem lagrangian_def (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x lam = P.totalObj x + ⟪lam, P.constraintResidual x⟫_ℝ := rfl

/-- At a feasible point, `P.lagrangian x lam` reduces to `P.totalObj x`. -/
theorem lagrangian_of_isFeasible {x : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    (hx : P.IsFeasible x) (lam : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x lam = P.totalObj x := by
  simp [lagrangian_def, (isFeasible_iff P x).mp hx]

/-- `rho`-augmented Lagrangian
`P.lagrangian x lam + (rho / 2) * ‖P.constraintResidual x‖ ^ 2`. -/
def augLagrangian (rho : ℝ) (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.lagrangian x lam + (rho / 2) * ‖P.constraintResidual x‖ ^ 2

/-- Unfolded formula for `Papers.arxiv_2604_14861.AffineCoupledProblem.augLagrangian`. -/
theorem augLagrangian_def (rho : ℝ) (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam : EuclideanSpace ℝ (Fin m)) :
    P.augLagrangian rho x lam =
      P.lagrangian x lam + (rho / 2) * ‖P.constraintResidual x‖ ^ 2 := rfl

/-- At a feasible point, `P.augLagrangian rho x lam` reduces to `P.totalObj x`. -/
theorem augLagrangian_of_isFeasible {x : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    (hx : P.IsFeasible x) (rho : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    P.augLagrangian rho x lam = P.totalObj x := by
  simp [augLagrangian_def, P.lagrangian_of_isFeasible hx, (isFeasible_iff P x).mp hx]

end ProblemDefs

end AffineCoupledProblem

section SaddlePoint

variable {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ} {P : AffineCoupledProblem V n m}

/-- Saddle-point condition for the Lagrangian of `P`: `(xStar, lamStar)` minimizes
`P.lagrangian · lamStar` and maximizes `P.lagrangian xStar ·`. -/
def IsSaddlePoint (P : AffineCoupledProblem V n m)
    (xStar : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ x, P.lagrangian xStar lamStar ≤ P.lagrangian x lamStar) ∧
    (∀ lam, P.lagrangian xStar lam ≤ P.lagrangian xStar lamStar)

/-- Characterization of `Papers.arxiv_2604_14861.IsSaddlePoint`. -/
theorem isSaddlePoint_iff (xStar : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint P xStar lamStar ↔
      (∀ x, P.lagrangian xStar lamStar ≤ P.lagrangian x lamStar) ∧
        (∀ lam, P.lagrangian xStar lam ≤ P.lagrangian xStar lamStar) :=
  Iff.rfl

/-- Dual maximality at a saddle point forces primal feasibility. -/
theorem IsSaddlePoint.isFeasible {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {lamStar : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePoint P xStar lamStar) :
    P.IsFeasible xStar := by
  have hle := h.2 (lamStar + P.constraintResidual xStar)
  simp only [AffineCoupledProblem.lagrangian_def, inner_add_left] at hle
  have hsq : ‖P.constraintResidual xStar‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]; linarith
  exact (P.isFeasible_iff xStar).mpr
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- At any saddle point, `P.lagrangian xStar lamStar` equals `P.totalObj xStar`. -/
theorem IsSaddlePoint.lagrangian_eq_totalObj {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {lamStar : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePoint P xStar lamStar) :
    P.lagrangian xStar lamStar = P.totalObj xStar :=
  P.lagrangian_of_isFeasible h.isFeasible lamStar

/-- Every saddle point yields a globally optimal primal solution `xStar`. -/
theorem IsSaddlePoint.isOptimal {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {lamStar : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePoint P xStar lamStar) :
    P.IsOptimal xStar := by
  refine ⟨h.isFeasible, fun y hy ↦ ?_⟩
  have hle := h.1 y
  rwa [h.lagrangian_eq_totalObj, P.lagrangian_of_isFeasible hy] at hle

/-- At any saddle point, the Lagrangian primal gap
`P.lagrangian x lamStar - P.lagrangian xStar lamStar` is nonnegative for every `x`. -/
theorem IsSaddlePoint.lagrangian_sub_nonneg {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {lamStar : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePoint P xStar lamStar)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    0 ≤ P.lagrangian x lamStar - P.lagrangian xStar lamStar :=
  sub_nonneg.mpr (h.1 x)

end SaddlePoint

/-! ### 3. Network and convexity assumptions -/

section Assumptions

/-- Communication network assumption: `G` is a digraph on at least two vertices (`Nontrivial V`),
with positive diameter bound `D`, virtual self-loops `G.Adj i i` at every vertex, and a directed
walk of length at most `D` between every ordered pair of vertices. -/
def IsStronglyConnectedNetwork {V : Type*} (G : Digraph V) (D : ℕ) : Prop :=
  Nontrivial V ∧ 0 < D ∧ (∀ i : V, G.Adj i i) ∧
    (∀ u v : V, ∃ w : TauCeti.ArrowWalk G.AdjHom u v, w.length ≤ D)

/-- Any digraph satisfying `IsStronglyConnectedNetwork` has a strongly connected
adjacency arrow family `@Quiver.IsStronglyConnected V ⟨G.AdjHom⟩`. -/
theorem IsStronglyConnectedNetwork.isStronglyConnected {V : Type*}
    {G : Digraph V} {D : ℕ} (h : IsStronglyConnectedNetwork G D) :
    @Quiver.IsStronglyConnected V ⟨G.AdjHom⟩ :=
  Digraph.isStronglyConnected_iff.mpr fun u v ↦
    let ⟨w, _⟩ := h.2.2.2 u v
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w⟩

/-- Convexity and solvability assumption on an affine-coupled resource allocation problem: every
local objective `P.obj i` is convex on `Set.univ`, and `P` admits at least one optimal point. -/
def IsConvexProblem {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) : Prop :=
  (∀ i : V, ConvexOn ℝ Set.univ (P.obj i)) ∧ ∃ x, P.IsOptimal x

end Assumptions

/-! ### 4. Quadratic norms, centralized PJ-ADMM, and convex variational inequality -/

section QuadraticAndPJADMM

/-- Weighted quadratic form `vᵀ M v` on `EuclideanSpace ℝ (Fin d)`. -/
def quadNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp (M *ᵥ v.ofLp)

/-- Unfolded formula for `Papers.arxiv_2604_14861.quadNormSq`. -/
theorem quadNormSq_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq M v = dotProduct v.ofLp (M *ᵥ v.ofLp) := rfl

@[simp, grind =]
theorem quadNormSq_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    quadNormSq M 0 = 0 := by
  simp [quadNormSq_def]

@[simp, grind =]
theorem quadNormSq_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq M (-v) = quadNormSq M v := by
  simp [quadNormSq_def, Matrix.mulVec_neg]

/-- Nonnegativity of `Papers.arxiv_2604_14861.quadNormSq` when `M` is positive semidefinite. -/
theorem quadNormSq_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadNormSq M v := by
  simpa [quadNormSq_def] using hM.dotProduct_mulVec_nonneg v.ofLp

/-- Symmetric three-point quadratic identity in the `M`-weighted form:
`(a - b)ᵀ M (b - c) = (1 / 2) * (‖a - c‖_M^2 - ‖a - b‖_M^2 - ‖b - c‖_M^2)`. -/
theorem dotProduct_sub_mulVec_sub_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (a b c : EuclideanSpace ℝ (Fin d)) :
    dotProduct (a - b).ofLp (M *ᵥ (b - c).ofLp) =
      (1 / 2) * (quadNormSq M (a - c) - quadNormSq M (a - b) - quadNormSq M (b - c)) := by
  have hac : a - c = (a - b) + (b - c) := by abel
  have hsym : dotProduct (b - c).ofLp (M *ᵥ (a - b).ofLp) =
      dotProduct (a - b).ofLp (M *ᵥ (b - c).ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [quadNormSq_def, quadNormSq_def, quadNormSq_def, hac, WithLp.ofLp_add, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, hsym]
  ring

/-- One iteration `(x, lam) ↦ (x', lam')` of centralized Proximal Jacobian ADMM (PJ-ADMM) for
`P` with penalty parameter `rho`, dual step size `gamma`, and local proximal matrices `proxMat`:
each `x' i` minimizes
`ξ ↦ P.obj i ξ + (1/2) * ‖ξ - x i‖_{proxMat i}^2 +`
`(rho/2) * ‖A_i ξ + ∑_{j ≠ i} A_j x_j - b + lam / rho‖^2`,
and `lam' = lam + (gamma * rho) • P.constraintResidual x'`. -/
def IsCentralizedPJStep {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) (lam : EuclideanSpace ℝ (Fin m))
    (x' : (i : V) → EuclideanSpace ℝ (Fin (n i))) (lam' : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : V, IsMinOn (fun ξ : EuclideanSpace ℝ (Fin (n i)) ↦
      P.obj i ξ + (1 / 2) * quadNormSq (proxMat i) (ξ - x i) +
        (rho / 2) * ‖matApply (P.coupMat i) ξ +
          (P.constraintResidual x - matApply (P.coupMat i) (x i)) + rho⁻¹ • lam‖ ^ 2)
    Set.univ (x' i)) ∧
  lam' = lam + (gamma * rho) • P.constraintResidual x'

/-- Equivalence rewriting the other-agents residual
`P.constraintResidual x - matApply (P.coupMat i) (x i)` as the explicit `Finset.univ.erase i`
sum `(∑ j ∈ Finset.univ.erase i, matApply (P.coupMat j) (x j)) - P.rhs`. -/
theorem constraintResidual_sub_matApply_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) :
    P.constraintResidual x - matApply (P.coupMat i) (x i) =
      (∑ j ∈ Finset.univ.erase i, matApply (P.coupMat j) (x j)) - P.rhs := by
  rw [P.constraintResidual_def, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  abel

/-- First-order variational inequality for minimizing a convex function `f` plus a symmetric
quadratic proximal term `(1/2) * quadNormSq Pmat (ξ - x)` and an affine-quadratic penalty
`(rho/2) * ‖matApply A ξ + r‖ ^ 2`. -/
theorem isMin_convex_add_quad_variational {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Pmat : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin m) (Fin d) ℝ}
    {rho : ℝ} {x x' : EuclideanSpace ℝ (Fin d)} {r : EuclideanSpace ℝ (Fin m)}
    (hf : ConvexOn ℝ Set.univ f) (hP : Pmat.IsSymm)
    (hmin : IsMinOn (fun ξ ↦ f ξ + (1 / 2) * quadNormSq Pmat (ξ - x) +
      (rho / 2) * ‖matApply A ξ + r‖ ^ 2) Set.univ x') :
    ∀ y : EuclideanSpace ℝ (Fin d),
      f x' + ⟪WithLp.toLp 2 (Pmat *ᵥ (x' - x).ofLp) +
          rho • matApply Aᵀ (matApply A x' + r), x'⟫_ℝ ≤
        f y + ⟪WithLp.toLp 2 (Pmat *ᵥ (x' - x).ofLp) +
          rho • matApply Aᵀ (matApply A x' + r), y⟫_ℝ := by
  intro y
  let v := y - x'
  let g := WithLp.toLp 2 (Pmat *ᵥ (x' - x).ofLp) + rho • matApply Aᵀ (matApply A x' + r)
  let c := (1 / 2) * quadNormSq Pmat v + (rho / 2) * ‖matApply A v‖ ^ 2
  have hquad_exp : ∀ t : ℝ,
      ((1 / 2) * quadNormSq Pmat (x' + t • v - x) +
          (rho / 2) * ‖matApply A (x' + t • v) + r‖ ^ 2) -
        ((1 / 2) * quadNormSq Pmat (x' - x) + (rho / 2) * ‖matApply A x' + r‖ ^ 2) =
      t * ⟪g, v⟫_ℝ + t ^ 2 * c := by
    intro t
    have hP_exp : quadNormSq Pmat (x' + t • v - x) =
        quadNormSq Pmat (x' - x) + 2 * t * ⟪WithLp.toLp 2 (Pmat *ᵥ (x' - x).ofLp), v⟫_ℝ +
          t ^ 2 * quadNormSq Pmat v := by
      have hsub : (x' + t • v - x).ofLp = (x' - x).ofLp + t • v.ofLp := by
        rw [show x' + t • v - x = (x' - x) + t • v by abel, WithLp.ofLp_add, WithLp.ofLp_smul]
      have hsym : dotProduct (x' - x).ofLp (Pmat *ᵥ v.ofLp) =
          dotProduct v.ofLp (Pmat *ᵥ (x' - x).ofLp) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
      have hinner : ⟪WithLp.toLp 2 (Pmat *ᵥ (x' - x).ofLp), v⟫_ℝ =
          dotProduct v.ofLp (Pmat *ᵥ (x' - x).ofLp) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
      simp only [quadNormSq_def, hsub, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hinner]
      ring
    have hA_exp : ‖matApply A (x' + t • v) + r‖ ^ 2 =
        ‖matApply A x' + r‖ ^ 2 + 2 * t * ⟪matApply Aᵀ (matApply A x' + r), v⟫_ℝ +
          t ^ 2 * ‖matApply A v‖ ^ 2 := by
      rw [matApply_add, matApply_smul, add_right_comm, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        inner_matApply_eq A (matApply A x' + r) v]
      ring
    have hg_inner : ⟪g, v⟫_ℝ =
        ⟪WithLp.toLp 2 (Pmat *ᵥ (x' - x).ofLp), v⟫_ℝ +
          rho * ⟪matApply Aᵀ (matApply A x' + r), v⟫_ℝ := by
      simp only [g, inner_add_left, real_inner_smul_left]
    rw [hP_exp, hA_exp, hg_inner]
    dsimp only [c]
    ring
  have hline : ∀ t : ℝ, 0 < t → t ≤ 1 → f x' - f y ≤ ⟪g, v⟫_ℝ + t * c := by
    intro t ht0 ht1
    have hcomb : x' + t • v = (1 - t) • x' + t • y := by
      dsimp only [v]; rw [smul_sub, sub_smul, one_smul]; abel
    have hf_conv := hf.2 (Set.mem_univ x') (Set.mem_univ y) (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, ← hcomb] at hf_conv
    have hmin_t : f x' + (1 / 2) * quadNormSq Pmat (x' - x) +
        (rho / 2) * ‖matApply A x' + r‖ ^ 2 ≤
        f (x' + t • v) + (1 / 2) * quadNormSq Pmat (x' + t • v - x) +
          (rho / 2) * ‖matApply A (x' + t • v) + r‖ ^ 2 :=
      hmin (Set.mem_univ (x' + t • v))
    have hdiff : t * (f x' - f y) ≤ t * ⟪g, v⟫_ℝ + t ^ 2 * c := by
      linarith [hquad_exp t]
    have hmul : t * (f x' - f y) ≤ t * (⟪g, v⟫_ℝ + t * c) := by
      linarith [show t * (⟪g, v⟫_ℝ + t * c) = t * ⟪g, v⟫_ℝ + t ^ 2 * c by ring]
    exact le_of_mul_le_mul_left hmul ht0
  by_contra! hlt
  set δ := (f x' + ⟪g, x'⟫_ℝ) - (f y + ⟪g, y⟫_ℝ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hv_inner : ⟪g, v⟫_ℝ = ⟪g, y⟫_ℝ - ⟪g, x'⟫_ℝ := by
    dsimp only [v]; rw [inner_sub_right]
  let C := |c| + 1
  have hC : 0 < C := by positivity
  let t := min (1 / 2) (δ / (2 * C))
  have ht0 : 0 < t := lt_min (by positivity) (div_pos hδ (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hstep := hline t ht0 ht1
  have htc : t * c ≤ δ / 2 := by
    have ht_le : t ≤ δ / (2 * C) := min_le_right _ _
    have hc_le : t * c ≤ t * C :=
      mul_le_mul_of_nonneg_left ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) ht0.le
    have hC_le : t * C ≤ (δ / (2 * C)) * C := mul_le_mul_of_nonneg_right ht_le hC.le
    have hEq : (δ / (2 * C)) * C = δ / 2 := by field_simp [hC.ne']
    linarith
  linarith [hv_inner]

end QuadraticAndPJADMM

/-! ### 5. Intended-domain non-vacuity witnesses -/

section NonVacuityWitness

/-- Two-node quadratic resource allocation problem: `n _ = 1`, `m = 1`,
`f_i(x) = (1 / 2) * (x 0)^2`, `A_i = I_1`, and `b = 2`. -/
def twoNodeQuadraticProblem : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1 where
  obj := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
  coupMat := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rhs := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))

@[simp]
theorem twoNodeQuadraticProblem_obj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    twoNodeQuadraticProblem.obj i x = (1 / 2 : ℝ) * (x 0) ^ 2 := rfl

@[simp]
theorem twoNodeQuadraticProblem_coupMat (i : Fin 2) :
    twoNodeQuadraticProblem.coupMat i = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp]
theorem twoNodeQuadraticProblem_rhs :
    twoNodeQuadraticProblem.rhs = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := rfl

/-- Two-node complete directed graph (including self-loops) on `Fin 2`. -/
def twoNodeCompleteDigraph : Digraph (Fin 2) where
  Adj _ _ := True

/-- `twoNodeCompleteDigraph` satisfies `Papers.arxiv_2604_14861.IsStronglyConnectedNetwork`
with diameter `1`. -/
theorem isStronglyConnectedNetwork_twoNodeCompleteDigraph :
    IsStronglyConnectedNetwork twoNodeCompleteDigraph 1 := by
  refine ⟨inferInstance, Nat.one_pos, fun _ ↦ trivial, fun u v ↦ ?_⟩
  refine ⟨(TauCeti.ArrowWalk.nil u).cons ⟨trivial⟩, ?_⟩
  simp

/-- `(x*, λ*) = ((1, 1), -1)` is a Lagrangian saddle point of `twoNodeQuadraticProblem`. -/
theorem isSaddlePoint_twoNodeQuadraticProblem :
    IsSaddlePoint twoNodeQuadraticProblem
      (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
      (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))) := by
  have hfeas : twoNodeQuadraticProblem.constraintResidual
      (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) = 0 := by
    ext i
    simp [AffineCoupledProblem.constraintResidual_def, twoNodeQuadraticProblem]
  refine ⟨fun x ↦ ?_, fun lam ↦ ?_⟩
  · have hxStar : twoNodeQuadraticProblem.lagrangian
        (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
        (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))) = 1 := by
      rw [AffineCoupledProblem.lagrangian_def, hfeas, inner_zero_right, add_zero]
      simp [twoNodeQuadraticProblem]
    have hx : twoNodeQuadraticProblem.lagrangian x (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))) =
        (1 / 2 : ℝ) * (x 0 0 - 1) ^ 2 + (1 / 2 : ℝ) * (x 1 0 - 1) ^ 2 + 1 := by
      simp only [AffineCoupledProblem.lagrangian_def, AffineCoupledProblem.totalObj_apply,
        AffineCoupledProblem.constraintResidual_def, twoNodeQuadraticProblem, Fin.sum_univ_two,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, matApply_apply,
        Matrix.one_mulVec]
      ring
    rw [hxStar, hx]
    nlinarith [sq_nonneg (x 0 0 - 1), sq_nonneg (x 1 0 - 1)]
  · simp [AffineCoupledProblem.lagrangian_def, hfeas]

/-- `twoNodeQuadraticProblem` satisfies `Papers.arxiv_2604_14861.IsConvexProblem`. -/
theorem isConvexProblem_twoNodeQuadraticProblem :
    IsConvexProblem twoNodeQuadraticProblem := by
  refine ⟨fun i ↦ ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩,
    ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
      isSaddlePoint_twoNodeQuadraticProblem.isOptimal⟩⟩
  simp only [twoNodeQuadraticProblem, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hsq : a * (u 0) ^ 2 + c * (v 0) ^ 2 - (a * u 0 + c * v 0) ^ 2 =
      a * c * (u 0 - v 0) ^ 2 := by
    linear_combination -(a * (u 0) ^ 2 + c * (v 0) ^ 2) * hac
  nlinarith [mul_nonneg ha hc, sq_nonneg (u 0 - v 0)]

end NonVacuityWitness

end Papers.arxiv_2604_14861
