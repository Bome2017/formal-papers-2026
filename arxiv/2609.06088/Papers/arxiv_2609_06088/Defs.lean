module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.PolyhedralErrorBound
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Indefinite Quadratic Programs and the Projected Dynamical System: Core Definitions

Core definitions, APIs, and basic ODE existence/uniqueness infrastructure for Nguyen Nang Thieu's
*Dynamical Systems and Nonconvex Quadratic Programs* (`arXiv:2609.06088`, 2026-09-05).

## Main declarations

* `Papers.arxiv_2609_06088.iqpObj`: quadratic objective $f(x) = \tfrac{1}{2} \langle x, Q x
  \rangle +
  \langle q, x \rangle$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2609_06088.iqpFeasible`: linearly constrained feasible polyhedron
  $C = \{x \in \mathbb{R}^n \mid A x \ge b\}$.
* `Papers.arxiv_2609_06088.iqpKKTSet`: Karush--Kuhn--Tucker point set $C_*$.
* `Papers.arxiv_2609_06088.iqpFlowField`, `Papers.arxiv_2609_06088.lipschitzWith_iqpFlowField`:
  vector field
  $F(x) = \eta^{-1} (P_C(x - \rho^{-1}(Q x + q)) - x)$ and its global Lipschitz bound.
* `Papers.arxiv_2609_06088.iqpTrajectory`: unique global solution of the continuous dynamical
  system
  $\dot{x}(t) = F(x(t))$, $x(0) = x^0$.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05):
  - `\eqref{QP problem}`: `Papers.arxiv_2609_06088.iqpObj`,
    `Papers.arxiv_2609_06088.iqpFeasible`.
  - `\eqref{KKT_Point_Set}`: `Papers.arxiv_2609_06088.iqpKKTSet`.
  - `\eqref{dynamic_sys_A}`, `\eqref{F(x)}`: `Papers.arxiv_2609_06088.iqpFlowField`,
    `Papers.arxiv_2609_06088.lipschitzWith_iqpFlowField`,
`Papers.arxiv_2609_06088.iqpTrajectory`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section ObjectiveAndFeasible

variable {m n : ℕ}

/-- The quadratic objective $f(x) = \tfrac{1}{2} x^\top Q x + q^\top x$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def iqpObj (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪q, x⟫_ℝ

lemma iqpObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q x = (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪q, x⟫_ℝ := rfl

@[simp, grind =] lemma iqpObj_zero (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q 0 = 0 := by simp [iqpObj_def]

/-- Bridge between `Papers.arxiv_2609_06088.iqpObj` and `Optimization.qpObj`. -/
lemma iqpObj_eq_qpObj (Q : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q x = Optimization.qpObj Q q.ofLp x.ofLp := by
  rw [iqpObj_def, Optimization.qpObj_def, add_comm]
  have h1 : ⟪q, x⟫_ℝ = q.ofLp ⬝ᵥ x.ofLp := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : ⟪x, Q.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    simpa using Matrix.inner_toEuclideanCLM Q x x
  rw [h1, h2]

/-- Continuity of `Papers.arxiv_2609_06088.iqpObj`. -/
theorem continuous_iqpObj (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    Continuous (iqpObj Q q) := by
  have h : iqpObj Q q = fun x ↦
      (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin.toContinuousLinearMap x⟫_ℝ + ⟪q, x⟫_ℝ := rfl
  rw [h]
  fun_prop

/-- The linearly constrained feasible set $C = \{x \in \mathbb{R}^n \mid A x \ge b\}$. -/
def iqpFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, b i ≤ (A *ᵥ x.ofLp) i}

lemma iqpFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpFeasible A b = {x | ∀ i, b i ≤ (A *ᵥ x.ofLp) i} := rfl

@[simp, grind =] lemma mem_iqpFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpFeasible A b ↔ ∀ i, b i ≤ (A *ᵥ x.ofLp) i := Iff.rfl

/-- Bridge between `Papers.arxiv_2609_06088.iqpFeasible` and `Optimization.IsQPFeasible` via
negation. -/
lemma mem_iqpFeasible_iff_isQPFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ iqpFeasible A b ↔ Optimization.IsQPFeasible (-A) (-b) x.ofLp := by
  rw [mem_iqpFeasible_iff, Optimization.isQPFeasible_iff]
  exact forall_congr' fun i ↦ by simp [neg_mulVec]

/-- Every feasible polyhedron `iqpFeasible A b` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_iqpFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (iqpFeasible A b) := by
  let a : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (-(A i))
  convert TauCeti.isConvexPolyhedron_halfspaceInter a (fun i ↦ -b i) using 1
  ext x
  rw [mem_iqpFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  have hinner : ⟪a i, x⟫_ℝ = -(A *ᵥ x.ofLp) i := by
    rw [PiLp.inner_apply]
    simp only [a, RCLike.inner_apply, conj_trivial, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  simp only [hinner, neg_le_neg_iff]

/-- Every feasible polyhedron `iqpFeasible A b` is closed. -/
theorem isClosed_iqpFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (iqpFeasible A b) :=
  (isConvexPolyhedron_iqpFeasible A b).isClosed

/-- Every feasible polyhedron `iqpFeasible A b` is convex. -/
theorem convex_iqpFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (iqpFeasible A b) :=
  (isConvexPolyhedron_iqpFeasible A b).convex

end ObjectiveAndFeasible

section KKTSet

variable {m n : ℕ}

/-- The Karush--Kuhn--Tucker point set $C_*$ of the indefinite quadratic program, consisting of
all $x \in \mathbb{R}^n$ admitting $\lambda \in \mathbb{R}^m$ with $Qx + q - A^\top \lambda = 0$,
$Ax \ge b$, $\lambda \ge 0$, and $\lambda^\top (Ax - b) = 0$. -/
def iqpKKTSet (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ lam : Fin m → ℝ,
    Q.toEuclideanLin x + q - WithLp.toLp 2 (Aᵀ *ᵥ lam) = 0 ∧
    (∀ i, b i ≤ (A *ᵥ x.ofLp) i) ∧
    (∀ i, 0 ≤ lam i) ∧
    lam ⬝ᵥ (A *ᵥ x.ofLp - b) = 0}

lemma iqpKKTSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpKKTSet Q q A b =
      {x | ∃ lam : Fin m → ℝ,
        Q.toEuclideanLin x + q - WithLp.toLp 2 (Aᵀ *ᵥ lam) = 0 ∧
        (∀ i, b i ≤ (A *ᵥ x.ofLp) i) ∧
        (∀ i, 0 ≤ lam i) ∧
        lam ⬝ᵥ (A *ᵥ x.ofLp - b) = 0} := rfl

@[simp, grind =] lemma mem_iqpKKTSet_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpKKTSet Q q A b ↔
      ∃ lam : Fin m → ℝ,
        Q.toEuclideanLin x + q - WithLp.toLp 2 (Aᵀ *ᵥ lam) = 0 ∧
        (∀ i, b i ≤ (A *ᵥ x.ofLp) i) ∧
        (∀ i, 0 ≤ lam i) ∧
        lam ⬝ᵥ (A *ᵥ x.ofLp - b) = 0 := Iff.rfl

/-- Coordinatewise equivalence for complementary slackness under nonnegativity and feasibility. -/
lemma dotProduct_sub_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpFeasible A b)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    lam ⬝ᵥ (A *ᵥ x.ofLp - b) = 0 ↔ ∀ i, lam i * ((A *ᵥ x.ofLp) i - b i) = 0 := by
  simp only [dotProduct, Pi.sub_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hlam i) (sub_nonneg.mpr (hx i))]
  simp

/-- Every KKT point is primal feasible ($C_* \subseteq C$). -/
theorem iqpKKTSet_subset_iqpFeasible (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpKKTSet Q q A b ⊆ iqpFeasible A b := fun _ ⟨_, _, hx, _⟩ ↦ hx

end KKTSet

section FlowFieldAndTrajectory

variable {m n : ℕ}

/-- Projection onto the feasible polyhedron `iqpFeasible A b`. -/
noncomputable def iqpProj (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection (iqpFeasible A b) hC
    (isClosed_iqpFeasible A b).isComplete (convex_iqpFeasible A b) z

lemma iqpProj_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    iqpProj A b hC z = GameTheory.hilbertProjection (iqpFeasible A b) hC
      (isClosed_iqpFeasible A b).isComplete (convex_iqpFeasible A b) z := rfl

lemma iqpProj_mem (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    iqpProj A b hC z ∈ iqpFeasible A b :=
  GameTheory.hilbertProjection_mem _ _ _ _ z

lemma inner_iqpProj_le_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (z : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ iqpFeasible A b) :
    ⟪z - iqpProj A b hC z, y - iqpProj A b hC z⟫_ℝ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hC
    (isClosed_iqpFeasible A b).isComplete (convex_iqpFeasible A b) z hy

lemma eq_iqpProj_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {z p : EuclideanSpace ℝ (Fin n)} :
    p = iqpProj A b hC z ↔ p ∈ iqpFeasible A b ∧ ∀ y ∈ iqpFeasible A b, ⟪z - p, y - p⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hC
    (isClosed_iqpFeasible A b).isComplete (convex_iqpFeasible A b)

/-- The right-hand vector field $F(x) = \eta^{-1} [P_C(x - \rho^{-1}(Q x + q)) - x]$ of the
continuous projected dynamical system. -/
noncomputable def iqpFlowField (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  η⁻¹ • (iqpProj A b hC (x - ρ⁻¹ • (Q.toEuclideanLin x + q)) - x)

lemma iqpFlowField_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iqpFlowField Q q A b hC η ρ x =
      η⁻¹ • (iqpProj A b hC (x - ρ⁻¹ • (Q.toEuclideanLin x + q)) - x) := rfl

/-- Global Lipschitz continuity of `Papers.arxiv_2609_06088.iqpFlowField` with explicit constant
$L = |\eta|^{-1} (|\rho|^{-1} \|Q\| + 2)$. -/
theorem lipschitzWith_iqpFlowField (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) :
    LipschitzWith (|η|⁻¹ * (|ρ|⁻¹ * ‖Q‖ + 2)).toNNReal
      (iqpFlowField Q q A b hC η ρ) := by
  have hnn : 0 ≤ |η|⁻¹ * (|ρ|⁻¹ * ‖Q‖ + 2) := by positivity
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hnn]
  intro x y
  let gx := x - ρ⁻¹ • (Q.toEuclideanLin x + q)
  let gy := y - ρ⁻¹ • (Q.toEuclideanLin y + q)
  have hproj : dist (iqpProj A b hC gx) (iqpProj A b hC gy) ≤ dist gx gy := by
    have h1 := GameTheory.lipschitzWith_one_hilbertProjection (iqpFeasible A b) hC
      (isClosed_iqpFeasible A b).isComplete (convex_iqpFeasible A b)
    simpa [iqpProj_def] using h1.dist_le_mul gx gy
  have hdiff_g : gx - gy = (x - y) - ρ⁻¹ • Q.toEuclideanLin (x - y) := by
    dsimp [gx, gy]
    rw [map_sub, smul_add, smul_add, smul_sub]
    abel
  have hQ_bd : ‖Q.toEuclideanLin (x - y)‖ ≤ ‖Q‖ * ‖x - y‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) Q]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm (x - y)
  have hg_bd : dist gx gy ≤ (1 + |ρ|⁻¹ * ‖Q‖) * ‖x - y‖ := by
    rw [dist_eq_norm, hdiff_g]
    calc ‖(x - y) - ρ⁻¹ • Q.toEuclideanLin (x - y)‖
        ≤ ‖x - y‖ + ‖ρ⁻¹ • Q.toEuclideanLin (x - y)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + |ρ|⁻¹ * ‖Q.toEuclideanLin (x - y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
      _ ≤ ‖x - y‖ + |ρ|⁻¹ * (‖Q‖ * ‖x - y‖) := by gcongr
      _ = (1 + |ρ|⁻¹ * ‖Q‖) * ‖x - y‖ := by ring
  rw [dist_eq_norm, iqpFlowField_def, iqpFlowField_def, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_inv]
  have hsub : (iqpProj A b hC gx - x) - (iqpProj A b hC gy - y) =
      (iqpProj A b hC gx - iqpProj A b hC gy) - (x - y) := by abel
  have hnorm_sub : ‖(iqpProj A b hC gx - x) - (iqpProj A b hC gy - y)‖ ≤
      (|ρ|⁻¹ * ‖Q‖ + 2) * ‖x - y‖ := by
    rw [hsub]
    calc ‖(iqpProj A b hC gx - iqpProj A b hC gy) - (x - y)‖
        ≤ ‖iqpProj A b hC gx - iqpProj A b hC gy‖ + ‖x - y‖ := norm_sub_le _ _
      _ = dist (iqpProj A b hC gx) (iqpProj A b hC gy) + ‖x - y‖ := by rw [dist_eq_norm]
      _ ≤ (1 + |ρ|⁻¹ * ‖Q‖) * ‖x - y‖ + ‖x - y‖ := add_le_add (hproj.trans hg_bd) le_rfl
      _ = (|ρ|⁻¹ * ‖Q‖ + 2) * ‖x - y‖ := by ring
  rw [dist_eq_norm]
  calc |η|⁻¹ * ‖(iqpProj A b hC gx - x) - (iqpProj A b hC gy - y)‖
      ≤ |η|⁻¹ * ((|ρ|⁻¹ * ‖Q‖ + 2) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr (abs_nonneg η))
    _ = |η|⁻¹ * (|ρ|⁻¹ * ‖Q‖ + 2) * ‖x - y‖ := by ring

/-- The unique global trajectory $x : \mathbb{R} \to \mathbb{R}^n$ of the projected dynamical
system starting at `x₀`. -/
noncomputable def iqpTrajectory (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  ODE.globalSolution (iqpFlowField Q q A b hC η ρ)
    (lipschitzWith_iqpFlowField Q q A b hC η ρ) x₀

lemma iqpTrajectory_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    iqpTrajectory Q q A b hC η ρ x₀ =
      ODE.globalSolution (iqpFlowField Q q A b hC η ρ)
        (lipschitzWith_iqpFlowField Q q A b hC η ρ) x₀ := rfl

@[simp, grind =] lemma iqpTrajectory_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    iqpTrajectory Q q A b hC η ρ x₀ 0 = x₀ :=
  ODE.globalSolution_zero _ _ x₀

theorem continuous_iqpTrajectory (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (iqpTrajectory Q q A b hC η ρ x₀) :=
  ODE.continuous_globalSolution_apply _ _ x₀

theorem hasDerivAt_iqpTrajectory (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (iqpTrajectory Q q A b hC η ρ x₀)
      (iqpFlowField Q q A b hC η ρ (iqpTrajectory Q q A b hC η ρ x₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ x₀ t

/-- Uniqueness of solutions on $[0, \infty)$: any curve `γ` continuous on `[0, ∞)` with `γ 0 = x₀`
and `HasDerivWithinAt γ (iqpFlowField ... (γ t)) (Ici 0) t` agrees with
`iqpTrajectory ... x₀` on `[0, ∞)`. -/
theorem eq_iqpTrajectory_of_hasDerivWithinAt_Ici (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Ici 0)) (h0 : γ 0 = x₀)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt γ (iqpFlowField Q q A b hC η ρ (γ t)) (Set.Ici (0 : ℝ)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), γ t = iqpTrajectory Q q A b hC η ρ x₀ t := by
  intro t ht
  have huniq := dist_le_of_trajectories_ODE
    (v := fun _ y ↦ iqpFlowField Q q A b hC η ρ y)
    (K := (|η|⁻¹ * (|ρ|⁻¹ * ‖Q‖ + 2)).toNNReal) (a := 0) (b := t)
    (f := γ) (g := iqpTrajectory Q q A b hC η ρ x₀) (δ := 0)
    (fun _ ↦ lipschitzWith_iqpFlowField Q q A b hC η ρ)
    (hcont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (continuous_iqpTrajectory Q q A b hC η ρ x₀).continuousOn
    (fun s _ ↦ (hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ s).hasDerivWithinAt)
    (by simp [h0]) t (Set.right_mem_Icc.mpr ht)
  simp only [zero_mul, dist_le_zero] at huniq
  exact huniq

end FlowFieldAndTrajectory

end Papers.arxiv_2609_06088
