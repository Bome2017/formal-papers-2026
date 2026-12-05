module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GulerProximal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2608_07336.QPReformulation

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Variable Elimination and Reduced Dual QP (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of Section 5.1 (Invertible $F$ and Variable
Elimination) and Appendix A.1 (Proof of Lemma `\label{lem:QP_dual}`) of Alberto Bemporad and
Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via
Quadratic Programming* (`arXiv:2608.07336v1`, `main.tex`,
lines 547–612 and 928–991).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Reduced dual QP definitions and empty-equality specializations: `schurEqMat`, `reducedProjMat`,
  `reducedBaseX`, `reducedDualMat`, `reducedDualSymMat`, `reducedDualVec`, `reducedDualQPObj`,
  `reducedDualQPEuclObj`, `IsReducedDualQPFeasible`, `reducedDualQPFeasibleSet`, `recoverPrimalX`,
  `recoverEqDualNu`, `isUnit_schurEqMat_of_isEmpty`, `reducedProjMat_of_isEmpty`,
  `reducedDualMat_of_isEmpty`, `reducedBaseX_of_isEmpty`, `injective_vecMul_of_isUnit_schurEqMat`.
- Positive semidefiniteness, convexity, and polyhedrality: `posSemidef_add_transpose_iff`,
  `posSemidef_symPart_inv`, `reducedProjMat_eq_conj_inv`,
  `posSemidef_symPart_reducedProjMat`, `posSemidef_reducedDualSymMat`,
  `convexOn_reducedDualQPEuclObj`, `continuous_reducedDualQPEuclObj`,
  `isConvexPolyhedron_reducedDualQPFeasibleSet`, `isClosed_reducedDualQPFeasibleSet`,
  `convex_reducedDualQPFeasibleSet`, `isComplete_reducedDualQPFeasibleSet`.
- Variable elimination and reduced dual QP reformulation:
  `stationarity_and_eq_iff_eq_recover`, `sub_mulVec_recoverPrimalX`,
  `isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible`,
  `primalDualQPObj_recover_eq_reducedDualQPObj`, `reducedDualQPObj_nonneg_of_feasible`,
  `bddBelow_reducedDualQPEuclObj`, `isMinOn_reducedDualQP_iff_isMinOn_primalDualQP`,
  `exists_isMinOn_reducedDualQP`, `isMinOn_reducedDualQP_iff_isJointKKT`,
  `isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP`,
  `exists_isMinOn_reducedDualQP_and_zero_iff_exists_isVGNE`, `lem_qp_dual`,
  `lem_qp_dual_of_isEmpty`.
- Full-row-rank equality-constraint reduction (lines 583–586):
  `inconsistent_or_exists_fullRowRank_eqConstraint`.
- Strict monotonicity invertibility criterion (lines 590–599): `posDef_add_transpose_iff`,
  `injective_vecMul_of_rank_eq_card`, `isUnit_and_isUnit_schurEqMat_of_posDef`,
  `isUnit_and_isUnit_schurEqMat_of_posDef_rank`.
- Reduced-QP accelerated proximal-point convergence and stopping identity (lines 608–611):
  `reducedDualGulerSeq`, `reducedDualGulerExtrap`, `reducedDualGuler_prox_stop_eq`,
  `isAppGNE_reducedDualGulerSeq`.
- Concrete benchmarks and counterexample: `exists_nonStrictlyMonotone_invertible_twoPlayer_game`
  (line 601), `exists_coupled_eq_ineq_reducedDualQP_sol`, and
  `exists_reducedDual_literal_stop_negative` (line 610).

## Source correspondence

Anchored to `main.tex` (lines 547–612 and 928–991):
- `\label{eq:QP_dual}` (lines 554–576): `schurEqMat`..`recoverEqDualNu`,
  `isUnit_schurEqMat_of_isEmpty`..`injective_vecMul_of_isUnit_schurEqMat`.
- `\label{app:QP_dual}`, `\label{eq:QGQ}` (lines 928–991): `posSemidef_symPart_inv`,
  `reducedProjMat_eq_conj_inv`, `posSemidef_symPart_reducedProjMat`,
  `posSemidef_reducedDualSymMat`, `convexOn_reducedDualQPEuclObj`,
  `stationarity_and_eq_iff_eq_recover`..`primalDualQPObj_recover_eq_reducedDualQPObj`.
- `\label{lem:QP_dual}` (lines 554–577): `isMinOn_reducedDualQP_iff_isJointKKT`,
  `isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP`,
  `exists_isMinOn_reducedDualQP_and_zero_iff_exists_isVGNE`, `lem_qp_dual`,
  `lem_qp_dual_of_isEmpty`.
- Full-row-rank equality-constraint remark (lines 583–586):
  `inconsistent_or_exists_fullRowRank_eqConstraint`.
- Strict-monotonicity invertibility lemma (lines 590–599): `posDef_add_transpose_iff`,
  `injective_vecMul_of_rank_eq_card`, `isUnit_and_isUnit_schurEqMat_of_posDef`,
  `isUnit_and_isUnit_schurEqMat_of_posDef_rank`.
- Non-strictly-monotone invertible two-player example (line 601):
  `exists_nonStrictlyMonotone_invertible_twoPlayer_game`.
- Reduced-QP accelerated proximal-point iterations and stopping criterion (lines 608–611):
  `reducedDualGulerSeq`, `reducedDualGulerExtrap`, `reducedDualGuler_prox_stop_eq`,
  `isAppGNE_reducedDualGulerSeq`, `exists_reducedDual_literal_stop_negative`.

## Formalization Notes

On line 610 (`main.tex`, Section 5.1), the displayed stopping
expression $\varepsilon^{k+1} = (\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0) -
\frac{\rho}{2} \|\lambda^{k+1} - \lambda^k\|_2^2$ subtracts the proximal quadratic penalty from
the unregularized dual QP objective rather than from the proximal subproblem optimal value
$V_{\mathrm{prox}}^{k+1} = (\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0) +
\frac{1}{2 \gamma_k} \|\lambda^{k+1} - \bar\lambda^k\|_2^2$. Subtracting the proximal penalty from
$V_{\mathrm{prox}}^{k+1}$ recovers the nonnegative complementarity gap
$(\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0)$ (`reducedDualGuler_prox_stop_eq`), whereas the
literal expression can be strictly negative and cannot certify an approximate GNE
(`exists_reducedDual_literal_stop_negative`).
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2608_07336

open GameTheory Optimization

/-! ### 1. Matrix Helper Lemmas -/

section MatrixHelpers

private lemma transpose_mulVec_dotProduct_ve {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (w : β → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma inv_mul_cancel_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_cancel_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mulVec_eq_iff_eq_inv_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) (x y : α → ℝ) : M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y :=
  ⟨fun h ↦ by rw [← h, mulVec_mulVec, inv_mul_cancel_of_isUnit hM, one_mulVec],
   fun h ↦ by rw [h, mulVec_mulVec, mul_inv_cancel_of_isUnit hM, one_mulVec]⟩

private lemma inv_congr_decidableEq {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α)
    (M : Matrix α α ℝ) :
    @Inv.inv (Matrix α α ℝ) (@Matrix.inv α ℝ _ d₁ _) M =
      @Inv.inv (Matrix α α ℝ) (@Matrix.inv α ℝ _ d₂ _) M := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma posSemidef_smul_real {α : Type*} {M : Matrix α α ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, hM.isHermitian.eq],
    fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (c • M) i j * xj) =
      c * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
    simp only [Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  exact mul_nonneg hc (hM.2 x)

private lemma posDef_smul_real {α : Type*} {M : Matrix α α ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, hM.isHermitian.eq],
    fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (c • M) i j * xj) =
      c * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
    simp only [Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  exact mul_pos hc (hM.2 hx)

end MatrixHelpers

/-! ### 2. Reduced Dual QP Definitions and Empty-Equality Specializations -/

section ReducedDualDefs
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

/-- Schur-complement equality matrix $M = E F^{-1} E^\top \in \mathbb{R}^{\kappa \times \kappa}$. -/
noncomputable def schurEqMat {κ : Type*} (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) : Matrix κ κ ℝ := by
  classical exact E * F⁻¹ * Eᵀ
theorem schurEqMat_def {κ : Type*} (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) :
    schurEqMat F E = by classical exact E * F⁻¹ * Eᵀ := by rfl

private lemma schurEqMat_eq_with_dec {κ : Type*} [DecidableEq (Σ k, ν k)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    schurEqMat F E = E * F⁻¹ * Eᵀ := by
  rw [schurEqMat_def]; congr 2; exact inv_congr_decidableEq _ _ F

/-- Reduced projection matrix $P = F^{-1} - F^{-1} E^\top M^{-1} E F^{-1}$ on the primal space. -/
noncomputable def reducedProjMat {κ : Type*} [Fintype κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    Matrix (Σ k, ν k) (Σ k, ν k) ℝ := by
  classical exact F⁻¹ - F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹ * E * F⁻¹
theorem reducedProjMat_def {κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedProjMat F E = by
      classical exact F⁻¹ - F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹ * E * F⁻¹ := by rfl

private lemma reducedProjMat_eq_with_dec {κ : Type*} [Fintype κ]
    [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedProjMat F E = F⁻¹ - F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹ * E * F⁻¹ := by
  rw [reducedProjMat_def]
  have h1 := inv_congr_decidableEq (fun a b ↦ @Sigma.instDecidableEqSigma _ _
    (Classical.decEq ι) (fun k ↦ Classical.decEq (ν k)) a b) inferInstance F
  have h2 := inv_congr_decidableEq (Classical.decEq κ) inferInstance (schurEqMat F E)
  exact congrArg₂ (· - ·) h1
    (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 rfl) h2) rfl) h1)

/-- Base primal point $x_0 = -P f + F^{-1} E^\top M^{-1} e$ obtained at $\lambda = 0$. -/
noncomputable def reducedBaseX {κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : (Σ k, ν k) → ℝ := by
  classical exact -(reducedProjMat F E *ᵥ f) + (F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹) *ᵥ e
theorem reducedBaseX_def {κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    reducedBaseX F f E e = by
      classical exact -(reducedProjMat F E *ᵥ f) + (F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹) *ᵥ e := by rfl

private lemma reducedBaseX_eq_with_dec {κ : Type*} [Fintype κ]
    [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    reducedBaseX F f E e = -(reducedProjMat F E *ᵥ f) + (F⁻¹ * Eᵀ * (schurEqMat F E)⁻¹) *ᵥ e := by
  rw [reducedBaseX_def]
  congr 1; congr 1; congr 1
  · congr 1; exact inv_congr_decidableEq _ _ F
  · exact inv_congr_decidableEq _ _ (schurEqMat F E)

/-- Reduced dual matrix $H = A P A^\top \in \mathbb{R}^{\mu \times \mu}$. -/
noncomputable def reducedDualMat {μ κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) : Matrix μ μ ℝ :=
  A * reducedProjMat F E * Aᵀ
theorem reducedDualMat_def {μ κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedDualMat F A E = A * reducedProjMat F E * Aᵀ := by rfl

/-- Symmetrized reduced dual Hessian $H_s = \frac{1}{2}(H + H^\top)$. -/
noncomputable def reducedDualSymMat {μ κ : Type*} [Fintype κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (A : Matrix μ (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) : Matrix μ μ ℝ :=
  Matrix.symPart (reducedDualMat F A E)
theorem reducedDualSymMat_def {μ κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedDualSymMat F A E = Matrix.symPart (reducedDualMat F A E) := by rfl

/-- Reduced dual linear term $q_0 = b - A x_0 \in \mathbb{R}^\mu$. -/
noncomputable def reducedDualVec {μ κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : μ → ℝ :=
  b - A *ᵥ reducedBaseX F f E e
theorem reducedDualVec_def {μ κ : Type*} [Fintype κ] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    reducedDualVec F f A b E e = b - A *ᵥ reducedBaseX F f E e := by rfl

section WithFintypeMuKappa
variable {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Reduced dual QP objective $\lambda^\top H_s \lambda + q_0^\top \lambda$ on `μ → ℝ`. -/
noncomputable def reducedDualQPObj (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) : ℝ :=
  lam ⬝ᵥ (reducedDualSymMat F A E *ᵥ lam) + reducedDualVec F f A b E e ⬝ᵥ lam
theorem reducedDualQPObj_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) :
    reducedDualQPObj F f A b E e lam =
      lam ⬝ᵥ (reducedDualSymMat F A E *ᵥ lam) + reducedDualVec F f A b E e ⬝ᵥ lam := by rfl

/-- Equivalent form of `reducedDualQPObj` written with unsymmetrized `reducedDualMat`:
$\lambda^\top (H \lambda + q_0)$. -/
theorem reducedDualQPObj_eq_mulVec (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) :
    reducedDualQPObj F f A b E e lam =
      lam ⬝ᵥ (reducedDualMat F A E *ᵥ lam + reducedDualVec F f A b E e) := by
  rw [reducedDualQPObj_def, reducedDualSymMat_def, dotProduct_symPart_mulVec, dotProduct_add,
    dotProduct_comm lam (reducedDualVec F f A b E e)]

/-- Euclidean-space version of `reducedDualQPObj` on `EuclideanSpace ℝ μ`. -/
noncomputable def reducedDualQPEuclObj (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : EuclideanSpace ℝ μ) : ℝ :=
  reducedDualQPObj F f A b E e lam.ofLp
theorem reducedDualQPEuclObj_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : EuclideanSpace ℝ μ) :
    reducedDualQPEuclObj F f A b E e lam = reducedDualQPObj F f A b E e lam.ofLp := by rfl
@[simp, grind =] theorem reducedDualQPEuclObj_toLp (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (lam : μ → ℝ) :
    reducedDualQPEuclObj F f A b E e (WithLp.toLp 2 lam) =
      reducedDualQPObj F f A b E e lam := by rfl

/-- Feasibility predicate for the reduced dual QP: $H \lambda + q_0 \ge 0$ and $\lambda \ge 0$. -/
def IsReducedDualQPFeasible (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) : Prop :=
  (∀ j, 0 ≤ (reducedDualMat F A E *ᵥ lam + reducedDualVec F f A b E e) j) ∧ (∀ j, 0 ≤ lam j)
theorem isReducedDualQPFeasible_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) :
    IsReducedDualQPFeasible F f A b E e lam =
      ((∀ j, 0 ≤ (reducedDualMat F A E *ᵥ lam + reducedDualVec F f A b E e) j) ∧
        (∀ j, 0 ≤ lam j)) := by rfl
@[simp, grind =] theorem isReducedDualQPFeasible_iff {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} {lam : μ → ℝ} :
    IsReducedDualQPFeasible F f A b E e lam ↔
      (∀ j, 0 ≤ (reducedDualMat F A E *ᵥ lam + reducedDualVec F f A b E e) j) ∧
        (∀ j, 0 ≤ lam j) := by exact Iff.rfl

/-- Feasible polyhedron of the reduced dual QP in `EuclideanSpace ℝ μ`. -/
def reducedDualQPFeasibleSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    Set (EuclideanSpace ℝ μ) :=
  {lam | IsReducedDualQPFeasible F f A b E e lam.ofLp}
theorem reducedDualQPFeasibleSet_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    reducedDualQPFeasibleSet F f A b E e =
      {lam | IsReducedDualQPFeasible F f A b E e lam.ofLp} := by rfl
@[simp, grind =] theorem mem_reducedDualQPFeasibleSet_iff {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} {lam : EuclideanSpace ℝ μ} :
    lam ∈ reducedDualQPFeasibleSet F f A b E e ↔
      IsReducedDualQPFeasible F f A b E e lam.ofLp := by exact Iff.rfl

/-- Primal recovery map $x(\lambda) = x_0 - P A^\top \lambda$ into `EuclideanSpace ℝ (Σ k, ν k)`. -/
noncomputable def recoverPrimalX (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) : EuclideanSpace ℝ (Σ k, ν k) :=
  WithLp.toLp 2 (reducedBaseX F f E e - (reducedProjMat F E * Aᵀ) *ᵥ lam)
theorem recoverPrimalX_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (lam : μ → ℝ) :
    recoverPrimalX F f A E e lam =
      WithLp.toLp 2 (reducedBaseX F f E e - (reducedProjMat F E * Aᵀ) *ᵥ lam) := by rfl
@[simp, grind =] theorem ofLp_recoverPrimalX (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) :
    (recoverPrimalX F f A E e lam).ofLp =
      reducedBaseX F f E e - (reducedProjMat F E * Aᵀ) *ᵥ lam := by rfl

/-- Equality-multiplier recovery map $\nu(\lambda) = -M^{-1}(E F^{-1}(f + A^\top \lambda) + e)$. -/
noncomputable def recoverEqDualNu (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) : κ → ℝ := by
  classical exact -((schurEqMat F E)⁻¹ *ᵥ ((E * F⁻¹) *ᵥ (f + Aᵀ *ᵥ lam) + e))
theorem recoverEqDualNu_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (lam : μ → ℝ) :
    recoverEqDualNu F f A E e lam = by
      classical exact -((schurEqMat F E)⁻¹ *ᵥ ((E * F⁻¹) *ᵥ (f + Aᵀ *ᵥ lam) + e)) := by rfl

private lemma recoverEqDualNu_eq_with_dec [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (lam : μ → ℝ) :
    recoverEqDualNu F f A E e lam =
      -((schurEqMat F E)⁻¹ *ᵥ ((E * F⁻¹) *ᵥ (f + Aᵀ *ᵥ lam) + e)) := by
  rw [recoverEqDualNu_def]
  congr 1; congr 1
  · exact inv_congr_decidableEq _ _ (schurEqMat F E)
  · congr 1; congr 1; congr 1; exact inv_congr_decidableEq _ _ F

end WithFintypeMuKappa

/-- When the equality index type `κ` is empty ($q = 0$), `schurEqMat F E` is a unit. -/
theorem isUnit_schurEqMat_of_isEmpty {κ : Type*} [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    IsUnit (schurEqMat F E) := by
  have h1 : schurEqMat F E = 1 := by ext r; exact isEmptyElim r
  rw [h1]; exact isUnit_one

/-- When `κ` is empty ($q = 0$), `reducedProjMat F E` collapses to $F^{-1}$. -/
theorem reducedProjMat_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedProjMat F E = by classical exact F⁻¹ := by
  classical
  rw [reducedProjMat_def]
  have hE : E = 0 := by ext r; exact isEmptyElim r
  rw [hE]; simp

/-- When `κ` is empty ($q = 0$), `reducedDualMat F A E` collapses to $A F^{-1} A^\top$. -/
theorem reducedDualMat_of_isEmpty {μ κ : Type*} [Fintype κ] [IsEmpty κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (A : Matrix μ (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) :
    reducedDualMat F A E = by classical exact A * F⁻¹ * Aᵀ := by
  classical rw [reducedDualMat_def, reducedProjMat_of_isEmpty]

/-- When `κ` is empty ($q = 0$), `reducedBaseX F f E e` collapses to $-F^{-1} f$. -/
theorem reducedBaseX_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    reducedBaseX F f E e = by classical exact -(F⁻¹ *ᵥ f) := by
  classical
  rw [reducedBaseX_def, reducedProjMat_of_isEmpty]
  have he : e = 0 := by ext r; exact isEmptyElim r
  rw [he, mulVec_zero, add_zero]

/-- Invertibility of $M = E F^{-1} E^\top$ automatically forces full row rank of $E$
(`Function.Injective E.vecMul`). -/
theorem injective_vecMul_of_isUnit_schurEqMat {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E : Matrix κ (Σ k, ν k) ℝ}
    (hM : IsUnit (schurEqMat F E)) : Function.Injective E.vecMul := by
  classical
  intro u v huv
  have huv' : u ᵥ* E = v ᵥ* E := huv
  have hET : Eᵀ *ᵥ (u - v) = 0 := by rw [mulVec_transpose, sub_vecMul, huv', sub_self]
  have hM0 : schurEqMat F E *ᵥ (u - v) = 0 := by
    rw [schurEqMat_def, ← mulVec_mulVec, hET, mulVec_zero]
  exact sub_eq_zero.mp (by simpa using (mulVec_eq_iff_eq_inv_mulVec hM (u - v) 0).mp hM0)

end ReducedDualDefs

/-! ### 3. Positive Semidefiniteness, Factorization Identity, and Convexity (Appendix A.1) -/

section PosSemidefAndConvexity

/-- `(F + Fᵀ).PosSemidef` is equivalent to `(Matrix.symPart F).PosSemidef`. -/
theorem posSemidef_add_transpose_iff {α : Type*} (F : Matrix α α ℝ) :
    (F + Fᵀ).PosSemidef ↔ (Matrix.symPart F).PosSemidef := by
  have h1 : Matrix.symPart F = (1 / 2 : ℝ) • (F + Fᵀ) := Matrix.symPart_def F
  have h2 : F + Fᵀ = (2 : ℝ) • Matrix.symPart F := by rw [h1, smul_smul]; norm_num
  exact ⟨fun h ↦ h1 ▸ posSemidef_smul_real h (by norm_num),
    fun h ↦ h2 ▸ posSemidef_smul_real h (by norm_num)⟩

/-- If `(Matrix.symPart F).PosSemidef` and `IsUnit F`, then `(Matrix.symPart F⁻¹).PosSemidef`
(using $x^\top (F^{-1} + F^{-\top}) x = 2 y^\top F_s y \ge 0$ with $y = F^{-1} x$). -/
theorem posSemidef_symPart_inv {α : Type*} [Fintype α] [DecidableEq α] {F : Matrix α α ℝ}
    (hFs : (Matrix.symPart F).PosSemidef) (hF : IsUnit F) : (Matrix.symPart F⁻¹).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
             exact (isSymm_symPart F⁻¹).eq, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_symPart_mulVec]
  set y := F⁻¹ *ᵥ x
  have hFy : F *ᵥ y = x := by
    dsimp only [y]; rw [mulVec_mulVec, mul_inv_cancel_of_isUnit hF, one_mulVec]
  have hquad : x ⬝ᵥ (F⁻¹ *ᵥ x) = y ⬝ᵥ (Matrix.symPart F *ᵥ y) := by
    calc x ⬝ᵥ (F⁻¹ *ᵥ x) = (F *ᵥ y) ⬝ᵥ y := by rw [hFy]
      _ = y ⬝ᵥ (F *ᵥ y) := dotProduct_comm _ _
      _ = y ⬝ᵥ (Matrix.symPart F *ᵥ y) := (dotProduct_symPart_mulVec F y).symm
  rw [hquad]; simpa [star_trivial] using hFs.dotProduct_mulVec_nonneg y

variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

/-- Congruence factorization identity: setting $R = E^\top M^{-1} E$ and
$Q = I - R F^{-1}$, under `IsUnit (schurEqMat F E)` one has $Q^\top F^{-1} Q = P$. -/
theorem reducedProjMat_eq_conj_inv {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E : Matrix κ (Σ k, ν k) ℝ}
    (hM : IsUnit (schurEqMat F E)) :
    let G := F⁻¹; let M := schurEqMat F E; let Q := 1 - Eᵀ * M⁻¹ * E * G
    Qᵀ * G * Q = reducedProjMat F E := by
  dsimp only; set G := F⁻¹; set M := schurEqMat F E; set R := Eᵀ * M⁻¹ * E
  have hM_mul : M * M⁻¹ = 1 := mul_inv_cancel_of_isUnit hM
  have hEGE : E * G * Eᵀ = M := (schurEqMat_eq_with_dec F E).symm
  have hQ_tr : (1 - R * G)ᵀ = 1 - Gᵀ * Rᵀ := by rw [transpose_sub, transpose_one, transpose_mul]
  have hR_tr : Rᵀ = Eᵀ * (M⁻¹)ᵀ * E := by
    dsimp only [R]; rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hcancel : Gᵀ * Rᵀ * G * R * G = Gᵀ * Rᵀ * G := by
    calc Gᵀ * Rᵀ * G * R * G
        = Gᵀ * Eᵀ * (M⁻¹)ᵀ * (E * G * Eᵀ) * M⁻¹ * E * G := by
          rw [hR_tr]; dsimp only [R]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * Eᵀ * (M⁻¹)ᵀ * (M * M⁻¹) * E * G := by rw [hEGE]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * Eᵀ * (M⁻¹)ᵀ * E * G := by rw [hM_mul, Matrix.mul_one]
      _ = Gᵀ * Rᵀ * G := by rw [hR_tr]; simp only [Matrix.mul_assoc]
  have hP : reducedProjMat F E = G - G * R * G := by
    rw [reducedProjMat_eq_with_dec]; dsimp only [G, M, R]; simp only [Matrix.mul_assoc]
  rw [hQ_tr, hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  simp only [Matrix.mul_assoc] at hcancel ⊢; rw [hcancel]; abel

/-- Positive semidefiniteness of `Matrix.symPart (reducedProjMat F E)` under
`(Matrix.symPart F).PosSemidef`, `IsUnit F`, and `IsUnit (schurEqMat F E)`. -/
theorem posSemidef_symPart_reducedProjMat {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)]
    [DecidableEq κ] {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E : Matrix κ (Σ k, ν k) ℝ}
    (hFs : (Matrix.symPart F).PosSemidef) (hF : IsUnit F) (hM : IsUnit (schurEqMat F E)) :
    (Matrix.symPart (reducedProjMat F E)).PosSemidef := by
  have hG : (Matrix.symPart F⁻¹).PosSemidef := posSemidef_symPart_inv hFs hF
  have hfac := reducedProjMat_eq_conj_inv (F := F) (E := E) hM; dsimp only at hfac
  set Q := 1 - Eᵀ * (schurEqMat F E)⁻¹ * E * F⁻¹
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
             exact (isSymm_symPart _).eq, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_symPart_mulVec]
  rw [← hfac, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct_ve,
    dotProduct_comm, ← dotProduct_symPart_mulVec]
  simpa [star_trivial] using hG.dotProduct_mulVec_nonneg (Q *ᵥ x)

/-- Positive semidefiniteness of `reducedDualSymMat F A E` ($H_s = (H + H^\top)/2$) under
`(Matrix.symPart F).PosSemidef`, `IsUnit F`, and `IsUnit (schurEqMat F E)`. -/
theorem posSemidef_reducedDualSymMat {μ κ : Type*} [Finite μ] [Fintype κ]
    [DecidableEq (Σ k, ν k)] [DecidableEq κ] {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    (A : Matrix μ (Σ k, ν k) ℝ) {E : Matrix κ (Σ k, ν k) ℝ}
    (hFs : (Matrix.symPart F).PosSemidef) (hF : IsUnit F) (hM : IsUnit (schurEqMat F E)) :
    (reducedDualSymMat F A E).PosSemidef := by
  have _ := Fintype.ofFinite μ
  have hP := posSemidef_symPart_reducedProjMat hFs hF hM
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
             exact (isSymm_symPart _).eq, fun u ↦ ?_⟩
  simp only [star_trivial, reducedDualSymMat_def, dotProduct_symPart_mulVec,
    reducedDualMat_def, ← mulVec_mulVec]
  rw [← transpose_mulVec_dotProduct_ve, ← dotProduct_symPart_mulVec]
  simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (Aᵀ *ᵥ u)

variable {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Convexity of `reducedDualQPEuclObj F f A b E e` on `Set.univ` under `IsMonotonePseudograd`,
`IsUnit F`, and `IsUnit (schurEqMat F E)`. -/
theorem convexOn_reducedDualQPEuclObj [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) {E : Matrix κ (Σ k, ν k) ℝ} (e : κ → ℝ)
    (hmon : IsMonotonePseudograd F f) (hF : IsUnit F) (hM : IsUnit (schurEqMat F E)) :
    ConvexOn ℝ Set.univ (reducedDualQPEuclObj F f A b E e) := by
  have hHs := posSemidef_reducedDualSymMat A
    ((isMonotonePseudograd_iff_posSemidef_symPart F f).mp hmon) hF hM
  have hconv := Optimization.convexOn_qpObj_of_posSemidef
    (posSemidef_smul_real hHs (by norm_num : (0 : ℝ) ≤ 2)) (reducedDualVec F f A b E e)
  refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
  have heq : ∀ w : EuclideanSpace ℝ μ, reducedDualQPEuclObj F f A b E e w =
      Optimization.qpObj ((2 : ℝ) • reducedDualSymMat F A E)
        (reducedDualVec F f A b E e) w.ofLp := fun w ↦ by
    rw [reducedDualQPEuclObj_def, reducedDualQPObj_def, Optimization.qpObj_def,
      smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  simpa [heq] using hconv.2 (mem_univ u.ofLp) (mem_univ v.ofLp) ha hc hac

/-- Continuity of `reducedDualQPEuclObj F f A b E e` on `EuclideanSpace ℝ μ`. -/
theorem continuous_reducedDualQPEuclObj (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    Continuous (reducedDualQPEuclObj F f A b E e) := by
  have hcomp : reducedDualQPEuclObj F f A b E e =
      (Optimization.qpObj ((2 : ℝ) • reducedDualSymMat F A E) (reducedDualVec F f A b E e)) ∘
        (WithLp.ofLp : EuclideanSpace ℝ μ → μ → ℝ) := by
    ext w; simp only [Function.comp_apply, reducedDualQPEuclObj_def, reducedDualQPObj_def,
      Optimization.qpObj_def, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  rw [hcomp]; exact (Optimization.continuous_qpObj _ _).comp (PiLp.continuous_ofLp 2 _)

private noncomputable def dualRowAffine {α : Type*} [Fintype α] (r : α → ℝ) (d : ℝ) :
    EuclideanSpace ℝ α →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 r)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ α) d

private lemma dualRowAffine_apply {α : Type*} [Fintype α] (r : α → ℝ) (d : ℝ)
    (x : EuclideanSpace ℝ α) : dualRowAffine r d x = r ⬝ᵥ x.ofLp - d := by
  simp [dualRowAffine, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `reducedDualQPFeasibleSet F f A b E e` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_reducedDualQPFeasibleSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    TauCeti.IsConvexPolyhedron (reducedDualQPFeasibleSet F f A b E e) := by
  classical
  let H := reducedDualMat F A E; let q₀ := reducedDualVec F f A b E e
  let g : μ ⊕ μ → (EuclideanSpace ℝ μ →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun j ↦ dualRowAffine (-H j) (q₀ j))
      (fun j ↦ dualRowAffine (fun j' ↦ if j' = j then -1 else 0) 0)
  have hset : reducedDualQPFeasibleSet F f A b E e = {lam | ∀ idx : μ ⊕ μ, g idx lam ≤ 0} := by
    ext lam
    simp only [mem_reducedDualQPFeasibleSet_iff, isReducedDualQPFeasible_iff, mem_ofPred_eq,
      Sum.forall, g, Sum.elim_inl, Sum.elim_inr, dualRowAffine_apply, neg_dotProduct, sub_zero,
      Pi.add_apply]
    have h1 : ∀ j : μ, 0 ≤ (H *ᵥ lam.ofLp) j + q₀ j ↔ -(H j ⬝ᵥ lam.ofLp) - q₀ j ≤ 0 :=
      fun j ↦ by change _ ↔ -(H *ᵥ lam.ofLp) j - q₀ j ≤ 0; constructor <;> intro h <;> linarith
    have h2 : ∀ j : μ, 0 ≤ lam.ofLp j ↔
        ((fun j' ↦ if j' = j then (-1 : ℝ) else 0) ⬝ᵥ lam.ofLp) ≤ 0 := fun j ↦ by
      simp only [dotProduct, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, neg_nonpos]
    exact and_congr (forall_congr' h1) (forall_congr' h2)
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Closedness of `reducedDualQPFeasibleSet F f A b E e`. -/
theorem isClosed_reducedDualQPFeasibleSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    IsClosed (reducedDualQPFeasibleSet F f A b E e) :=
  (isConvexPolyhedron_reducedDualQPFeasibleSet F f A b E e).isClosed

/-- Convexity of `reducedDualQPFeasibleSet F f A b E e`. -/
theorem convex_reducedDualQPFeasibleSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    Convex ℝ (reducedDualQPFeasibleSet F f A b E e) :=
  (isConvexPolyhedron_reducedDualQPFeasibleSet F f A b E e).convex

/-- Completeness of `reducedDualQPFeasibleSet F f A b E e`. -/
theorem isComplete_reducedDualQPFeasibleSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    IsComplete (reducedDualQPFeasibleSet F f A b E e) :=
  (isClosed_reducedDualQPFeasibleSet F f A b E e).isComplete

end PosSemidefAndConvexity

/-! ### 4. Variable Elimination and Reduced Dual QP Reformulation -/

section VariableEliminationTheorem
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]
  {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Exact variable elimination of `(x, nu)` from the stationarity and equality constraints:
under `IsUnit F` and `IsUnit (schurEqMat F E)`, a triple `(x, lam, nu)` satisfies
$F x + f + A^\top \lambda + E^\top \nu = 0$ and $E x = e$ if and only if
`x = recoverPrimalX F f A E e lam` and `nu = recoverEqDualNu F f A E e lam`. -/
theorem stationarity_and_eq_iff_eq_recover [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (hF : IsUnit F) (hM : IsUnit (schurEqMat F E))
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu = 0 ∧ E *ᵥ x.ofLp = e) ↔
      (x = recoverPrimalX F f A E e lam ∧ nu = recoverEqDualNu F f A E e lam) := by
  set G := F⁻¹; set M := schurEqMat F E
  have hFG : F * G = 1 := mul_inv_cancel_of_isUnit hF
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel_of_isUnit hM
  have hEGE : E * G * Eᵀ = M := (schurEqMat_eq_with_dec F E).symm
  have hrec_x_eq : (recoverPrimalX F f A E e lam).ofLp =
      -(G *ᵥ (f + Aᵀ *ᵥ lam + Eᵀ *ᵥ recoverEqDualNu F f A E e lam)) := by
    rw [ofLp_recoverPrimalX, reducedBaseX_eq_with_dec, reducedProjMat_eq_with_dec,
      recoverEqDualNu_eq_with_dec]
    dsimp only [G, M]; rw [Matrix.sub_mul, sub_mulVec, sub_mulVec]
    simp only [mulVec_add, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]; abel
  constructor
  · rintro ⟨hstat, heq⟩
    have hFx : F *ᵥ x.ofLp = -(f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu) := eq_neg_of_add_eq_zero_left
      (by calc F *ᵥ x.ofLp + (f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu)
              = F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu := by abel
            _ = 0 := hstat)
    have hxG : x.ofLp = -(G *ᵥ (f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu)) := by
      rw [(mulVec_eq_iff_eq_inv_mulVec hF x.ofLp _).mp hFx, mulVec_neg]
    have hMnu : M *ᵥ nu = -((E * G) *ᵥ (f + Aᵀ *ᵥ lam) + e) := by
      have hEx : E *ᵥ x.ofLp = -((E * G) *ᵥ (f + Aᵀ *ᵥ lam) + M *ᵥ nu) := by
        rw [hxG, mulVec_neg, mulVec_mulVec, mulVec_add, mulVec_mulVec, hEGE]
      rw [heq] at hEx
      exact eq_neg_of_add_eq_zero_left (by
        calc M *ᵥ nu + ((E * G) *ᵥ (f + Aᵀ *ᵥ lam) + e)
            = ((E * G) *ᵥ (f + Aᵀ *ᵥ lam) + M *ᵥ nu) + e := by abel
          _ = -e + e := by rw [← neg_eq_iff_eq_neg.mpr hEx]
          _ = 0 := neg_add_cancel e)
    have hnu : nu = recoverEqDualNu F f A E e lam := by
      rw [recoverEqDualNu_eq_with_dec, (mulVec_eq_iff_eq_inv_mulVec hM nu _).mp hMnu, mulVec_neg]
    exact ⟨WithLp.ofLp_injective 2 (by rw [hxG, hnu, hrec_x_eq]), hnu⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · have hFx : F *ᵥ (recoverPrimalX F f A E e lam).ofLp =
          -(f + Aᵀ *ᵥ lam + Eᵀ *ᵥ recoverEqDualNu F f A E e lam) := by
        rw [hrec_x_eq, mulVec_neg, mulVec_mulVec, hFG, one_mulVec]
      rw [hFx]; abel
    · rw [hrec_x_eq, mulVec_neg, mulVec_mulVec, mulVec_add, mulVec_mulVec, hEGE,
        recoverEqDualNu_eq_with_dec]
      dsimp only [G, M]; rw [mulVec_neg, mulVec_mulVec, hMM, one_mulVec]; abel

/-- Slack identity at the eliminated primal point: $b - A x(\lambda) = H \lambda + q_0$. -/
theorem sub_mulVec_recoverPrimalX (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (lam : μ → ℝ) :
    b - A *ᵥ (recoverPrimalX F f A E e lam).ofLp =
      reducedDualMat F A E *ᵥ lam + reducedDualVec F f A b E e := by
  rw [ofLp_recoverPrimalX, mulVec_sub, mulVec_mulVec, reducedDualMat_def, reducedDualVec_def,
    Matrix.mul_assoc]; abel

/-- Equivalence between primal-dual QP feasibility of `(x, lam, nu)` and reduced dual QP
feasibility of `lam` together with the recovery identities. -/
theorem isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible
    [DecidableEq (Σ k, ν k)] [DecidableEq κ] (hF : IsUnit F) (hM : IsUnit (schurEqMat F E))
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    IsPrimalDualQPFeasible F f A b E e x lam nu ↔
      (x = recoverPrimalX F f A E e lam ∧ nu = recoverEqDualNu F f A E e lam ∧
        IsReducedDualQPFeasible F f A b E e lam) := by
  rw [isPrimalDualQPFeasible_iff, isReducedDualQPFeasible_iff]
  constructor
  · rintro ⟨hstat, heq, hprim, hdual⟩
    obtain ⟨hx, hnu⟩ := (stationarity_and_eq_iff_eq_recover hF hM x lam nu).mp ⟨hstat, heq⟩
    refine ⟨hx, hnu, fun j ↦ ?_, hdual⟩
    have hslack := congrFun (sub_mulVec_recoverPrimalX F f A b E e lam) j
    rw [← hslack, Pi.sub_apply, sub_nonneg, ← hx]; exact hprim j
  · rintro ⟨rfl, rfl, hslack, hdual⟩
    obtain ⟨hstat, heq⟩ :=
      (stationarity_and_eq_iff_eq_recover hF hM (recoverPrimalX F f A E e lam) lam
        (recoverEqDualNu F f A E e lam)).mpr ⟨rfl, rfl⟩
    refine ⟨hstat, heq, fun j ↦ ?_, hdual⟩
    have hnn := hslack j
    rw [← congrFun (sub_mulVec_recoverPrimalX F f A b E e lam) j, Pi.sub_apply, sub_nonneg] at hnn
    exact hnn

/-- Objective identity between the primal-dual QP at
`(recoverPrimalX lam, lam, recoverEqDualNu lam)` and the reduced dual QP at `lam`. -/
theorem primalDualQPObj_recover_eq_reducedDualQPObj [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (hF : IsUnit F) (hM : IsUnit (schurEqMat F E)) (lam : μ → ℝ) :
    primalDualQPObj F f b e (recoverPrimalX F f A E e lam) lam (recoverEqDualNu F f A E e lam) =
      reducedDualQPObj F f A b E e lam := by
  set x := recoverPrimalX F f A E e lam; set nu := recoverEqDualNu F f A E e lam
  obtain ⟨hstat, heq⟩ := (stationarity_and_eq_iff_eq_recover hF hM x lam nu).mpr ⟨rfl, rfl⟩
  have hAl : Aᵀ *ᵥ lam = -(F *ᵥ x.ofLp + f + Eᵀ *ᵥ nu) := eq_neg_of_add_eq_zero_right
    (by calc (F *ᵥ x.ofLp + f + Eᵀ *ᵥ nu) + Aᵀ *ᵥ lam
            = F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu := by abel
          _ = 0 := hstat)
  have hAx : lam ⬝ᵥ (A *ᵥ x.ofLp) = -(x.ofLp ⬝ᵥ (F *ᵥ x.ofLp) + f ⬝ᵥ x.ofLp + e ⬝ᵥ nu) := by
    rw [← transpose_mulVec_dotProduct_ve, hAl, neg_dotProduct, add_dotProduct, add_dotProduct,
      transpose_mulVec_dotProduct_ve, heq]
    linarith [dotProduct_comm (F *ᵥ x.ofLp) x.ofLp, dotProduct_comm nu e]
  have hcomp : primalDualQPObj F f b e x lam nu = lam ⬝ᵥ (b - A *ᵥ x.ofLp) := by
    rw [primalDualQPObj_eq_mulVec, dotProduct_sub, hAx]; linarith [dotProduct_comm b lam]
  rw [hcomp, sub_mulVec_recoverPrimalX, reducedDualQPObj_eq_mulVec]

/-- Nonnegativity of `reducedDualQPObj` on every reduced-dual feasible `lam`. -/
theorem reducedDualQPObj_nonneg_of_feasible
    {lam : μ → ℝ} (hfeas : IsReducedDualQPFeasible F f A b E e lam) :
    0 ≤ reducedDualQPObj F f A b E e lam := by
  rw [reducedDualQPObj_eq_mulVec]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hfeas.2 j) (hfeas.1 j)

/-- `reducedDualQPEuclObj` is bounded below (by `0`) on `reducedDualQPFeasibleSet`. -/
theorem bddBelow_reducedDualQPEuclObj (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    BddBelow (reducedDualQPEuclObj F f A b E e '' reducedDualQPFeasibleSet F f A b E e) :=
  ⟨0, by rintro _ ⟨_, hlam, rfl⟩; exact reducedDualQPObj_nonneg_of_feasible hlam⟩

/-- Equivalence between `IsMinOn` on the reduced dual QP and `IsMinOn` on the primal-dual QP
at the recovered primal-dual triple. -/
theorem isMinOn_reducedDualQP_iff_isMinOn_primalDualQP [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (hF : IsUnit F) (hM : IsUnit (schurEqMat F E)) {lamStar : EuclideanSpace ℝ μ} :
    IsMinOn (reducedDualQPEuclObj F f A b E e) (reducedDualQPFeasibleSet F f A b E e) lamStar ↔
      IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e)
        (packPrimalDual (recoverPrimalX F f A E e lamStar.ofLp) lamStar.ofLp
          (recoverEqDualNu F f A E e lamStar.ofLp)) := by
  constructor
  · intro hmin z hz
    obtain ⟨hx, hnu, hlam_feas⟩ :=
      (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mp
        (mem_primalDualQPFeasibleSet_iff.mp hz)
    have hle := hmin (mem_reducedDualQPFeasibleSet_iff.mpr hlam_feas :
      WithLp.toLp 2 (unpackPrimalDual z).2.1 ∈ reducedDualQPFeasibleSet F f A b E e)
    change primalDualQPPackedObj F f b e (packPrimalDual _ _ _) ≤ primalDualQPPackedObj F f b e z
    rw [primalDualQPPackedObj_packPrimalDual, primalDualQPObj_recover_eq_reducedDualQPObj hF hM]
    conv_rhs => rw [← packPrimalDual_unpackPrimalDual z]
    rw [primalDualQPPackedObj_packPrimalDual, hx, hnu,
      primalDualQPObj_recover_eq_reducedDualQPObj hF hM]
    exact hle
  · intro hmin lam hlam
    have hpd_feas :=
      (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mpr
        ⟨rfl, rfl, hlam⟩
    have hle := hmin (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hpd_feas)
    change primalDualQPPackedObj F f b e (packPrimalDual _ _ _) ≤
      primalDualQPPackedObj F f b e (packPrimalDual _ _ _) at hle
    rw [primalDualQPPackedObj_packPrimalDual, primalDualQPPackedObj_packPrimalDual,
      primalDualQPObj_recover_eq_reducedDualQPObj hF hM,
      primalDualQPObj_recover_eq_reducedDualQPObj hF hM] at hle
    exact hle

/-- **Attainment for the reduced dual QP**: whenever `reducedDualQPFeasibleSet` is nonempty,
under `IsUnit F` and `IsUnit (schurEqMat F E)` a global minimizer exists. -/
theorem exists_isMinOn_reducedDualQP [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (hF : IsUnit F) (hM : IsUnit (schurEqMat F E))
    (hne : (reducedDualQPFeasibleSet F f A b E e).Nonempty) :
    ∃ lamStar ∈ reducedDualQPFeasibleSet F f A b E e,
      IsMinOn (reducedDualQPEuclObj F f A b E e)
        (reducedDualQPFeasibleSet F f A b E e) lamStar := by
  obtain ⟨lam₀, hlam₀⟩ := hne
  have hne_pd : (primalDualQPFeasibleSet F f A b E e).Nonempty :=
    ⟨packPrimalDual (recoverPrimalX F f A E e lam₀.ofLp) lam₀.ofLp
        (recoverEqDualNu F f A E e lam₀.ofLp),
      packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
        ((isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mpr
          ⟨rfl, rfl, hlam₀⟩)⟩
  obtain ⟨xStar, lamStar, nuStar, hfeas, hmin⟩ := exists_isMinOn_primalDualQP hne_pd
  obtain ⟨rfl, rfl, hlam_feas⟩ :=
    (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mp hfeas
  exact ⟨WithLp.toLp 2 lamStar, hlam_feas,
    (isMinOn_reducedDualQP_iff_isMinOn_primalDualQP hF hM (lamStar := WithLp.toLp 2 lamStar)).mpr
      hmin⟩

/-- **Exact KKT equivalence for reduced dual QP minimizers**: under `IsMonotonePseudograd F f`,
`IsUnit F`, and `IsUnit (schurEqMat F E)`, `lamStar` is feasible and minimizes
`reducedDualQPEuclObj` on `reducedDualQPFeasibleSet` if and only if the recovered triple
`(recoverPrimalX lamStar, lamStar, recoverEqDualNu lamStar)` satisfies `IsJointKKT`. -/
theorem isMinOn_reducedDualQP_iff_isJointKKT [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (hmon : IsMonotonePseudograd F f) (hF : IsUnit F) (hM : IsUnit (schurEqMat F E))
    (lamStar : EuclideanSpace ℝ μ) :
    (lamStar ∈ reducedDualQPFeasibleSet F f A b E e ∧
      IsMinOn (reducedDualQPEuclObj F f A b E e) (reducedDualQPFeasibleSet F f A b E e) lamStar) ↔
      IsJointKKT F f A b E e (recoverPrimalX F f A E e lamStar.ofLp) lamStar.ofLp
        (recoverEqDualNu F f A E e lamStar.ofLp) := by
  rw [← isMinOn_primalDualQP_iff_isJointKKT hmon A b E e]
  exact ⟨fun ⟨hfeas, hmin⟩ ↦
      ⟨(isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mpr
          ⟨rfl, rfl, hfeas⟩,
        (isMinOn_reducedDualQP_iff_isMinOn_primalDualQP hF hM).mp hmin⟩,
    fun ⟨hpd_feas, hpd_min⟩ ↦
      ⟨((isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mp
          hpd_feas).2.2,
        (isMinOn_reducedDualQP_iff_isMinOn_primalDualQP hF hM).mpr hpd_min⟩⟩

/-- Every feasible minimizer `lamStar` of the reduced dual QP under `IsMonotonePseudograd F f`,
`IsUnit F`, and `IsUnit (schurEqMat F E)` achieves objective value `0` and recovers a v-GNE
`recoverPrimalX F f A E e lamStar.ofLp`. -/
theorem isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    (hmon : IsMonotonePseudograd F f) (hF : IsUnit F) (hM : IsUnit (schurEqMat F E))
    {lamStar : EuclideanSpace ℝ μ} (hfeas : lamStar ∈ reducedDualQPFeasibleSet F f A b E e)
    (hmin : IsMinOn (reducedDualQPEuclObj F f A b E e)
      (reducedDualQPFeasibleSet F f A b E e) lamStar) :
    IsVGNE F f A b E e (recoverPrimalX F f A E e lamStar.ofLp) ∧
      reducedDualQPObj F f A b E e lamStar.ofLp = 0 := by
  have hkkt := (isMinOn_reducedDualQP_iff_isJointKKT hmon hF hM lamStar).mp ⟨hfeas, hmin⟩
  have hzero :=
    ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e _ _ _).mp hkkt).2
  rw [primalDualQPObj_recover_eq_reducedDualQPObj hF hM] at hzero
  exact ⟨(isVGNE_iff_exists_isJointKKT F f A b E e _).mpr ⟨lamStar.ofLp, _, hkkt⟩, hzero⟩

/-- Existence of a zero-value minimizer of the reduced dual QP is equivalent to existence of a
v-GNE under `IsMonotonePseudograd F f`, `IsUnit F`, and `IsUnit (schurEqMat F E)`. -/
theorem exists_isMinOn_reducedDualQP_and_zero_iff_exists_isVGNE [DecidableEq (Σ k, ν k)]
    [DecidableEq κ] (hmon : IsMonotonePseudograd F f) (hF : IsUnit F)
    (hM : IsUnit (schurEqMat F E)) :
    (∃ lamStar ∈ reducedDualQPFeasibleSet F f A b E e,
      IsMinOn (reducedDualQPEuclObj F f A b E e)
        (reducedDualQPFeasibleSet F f A b E e) lamStar ∧
      reducedDualQPObj F f A b E e lamStar.ofLp = 0) ↔
      ∃ xStar, IsVGNE F f A b E e xStar := by
  constructor
  · rintro ⟨lamStar, hfeas, hmin, -⟩
    exact ⟨recoverPrimalX F f A E e lamStar.ofLp,
      (isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP hmon hF hM hfeas hmin).1⟩
  · rintro ⟨xStar, hvgne⟩
    obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
    obtain ⟨hpd_feas, -⟩ :=
      (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e _ _ _).mp hkkt
    obtain ⟨rfl, rfl, -⟩ :=
      (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mp hpd_feas
    obtain ⟨hfeas, hmin⟩ :=
      (isMinOn_reducedDualQP_iff_isJointKKT hmon hF hM (WithLp.toLp 2 lamStar)).mpr hkkt
    exact ⟨WithLp.toLp 2 lamStar, hfeas, hmin,
      (isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP hmon hF hM hfeas hmin).2⟩

/-- **Variable-eliminated convex dual QP reformulation**: under
`(F + Fᵀ).PosSemidef`, `IsUnit F`, and `IsUnit (schurEqMat F E)`, `reducedDualSymMat F A E` is
positive semidefinite, `reducedDualQPEuclObj` is convex on `Set.univ`, `reducedDualQPFeasibleSet`
is a convex polyhedron, every feasible minimizer `lamStar` achieves objective `0` and recovers a
v-GNE and joint KKT triple `(recoverPrimalX lamStar, lamStar, recoverEqDualNu lamStar)`, and
conversely every v-GNE `xStar` arises as `recoverPrimalX` of a minimizer `lamStar`. -/
theorem lem_qp_dual [DecidableEq (Σ k, ν k)] [DecidableEq κ] (hFpos : (F + Fᵀ).PosSemidef)
    (hF : IsUnit F) (hM : IsUnit (schurEqMat F E)) :
    (reducedDualSymMat F A E).PosSemidef ∧
      ConvexOn ℝ Set.univ (reducedDualQPEuclObj F f A b E e) ∧
      TauCeti.IsConvexPolyhedron (reducedDualQPFeasibleSet F f A b E e) ∧
      (∀ lamStar ∈ reducedDualQPFeasibleSet F f A b E e,
        IsMinOn (reducedDualQPEuclObj F f A b E e)
          (reducedDualQPFeasibleSet F f A b E e) lamStar →
          IsVGNE F f A b E e (recoverPrimalX F f A E e lamStar.ofLp) ∧
            IsJointKKT F f A b E e (recoverPrimalX F f A E e lamStar.ofLp) lamStar.ofLp
              (recoverEqDualNu F f A E e lamStar.ofLp) ∧
            reducedDualQPObj F f A b E e lamStar.ofLp = 0) ∧
      (∀ xStar, IsVGNE F f A b E e xStar →
        ∃ lamStar ∈ reducedDualQPFeasibleSet F f A b E e,
          IsMinOn (reducedDualQPEuclObj F f A b E e)
            (reducedDualQPFeasibleSet F f A b E e) lamStar ∧
          xStar = recoverPrimalX F f A E e lamStar.ofLp) := by
  have hFs := (posSemidef_add_transpose_iff F).mp hFpos
  have hmon := (isMonotonePseudograd_iff_posSemidef_symPart F f).mpr hFs
  refine ⟨posSemidef_reducedDualSymMat A hFs hF hM, convexOn_reducedDualQPEuclObj A b e hmon hF hM,
    isConvexPolyhedron_reducedDualQPFeasibleSet F f A b E e,
    fun lamStar hfeas hmin ↦ ?_, fun xStar hvgne ↦ ?_⟩
  · have hkkt := (isMinOn_reducedDualQP_iff_isJointKKT hmon hF hM lamStar).mp ⟨hfeas, hmin⟩
    obtain ⟨hvgne, hzero⟩ := isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP hmon hF hM hfeas hmin
    exact ⟨hvgne, hkkt, hzero⟩
  · obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT F f A b E e xStar).mp hvgne
    obtain ⟨hpd_feas, -⟩ :=
      (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e _ _ _).mp hkkt
    obtain ⟨hx, hnu, -⟩ :=
      (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mp hpd_feas
    subst hx; subst hnu
    obtain ⟨hfeas, hmin⟩ :=
      (isMinOn_reducedDualQP_iff_isJointKKT hmon hF hM (WithLp.toLp 2 lamStar)).mpr hkkt
    exact ⟨WithLp.toLp 2 lamStar, hfeas, hmin, rfl⟩

/-- **Equality-free specialization (`q = 0`) of `lem_qp_dual`**: when `IsEmpty κ`, only
`(F + Fᵀ).PosSemidef` and `IsUnit F` are required. -/
theorem lem_qp_dual_of_isEmpty [DecidableEq (Σ k, ν k)] [IsEmpty κ]
    (hFpos : (F + Fᵀ).PosSemidef) (hF : IsUnit F) :
    (reducedDualSymMat F A E).PosSemidef ∧
      ConvexOn ℝ Set.univ (reducedDualQPEuclObj F f A b E e) ∧
      TauCeti.IsConvexPolyhedron (reducedDualQPFeasibleSet F f A b E e) ∧
      (∀ lamStar ∈ reducedDualQPFeasibleSet F f A b E e,
        IsMinOn (reducedDualQPEuclObj F f A b E e)
          (reducedDualQPFeasibleSet F f A b E e) lamStar →
          IsVGNE F f A b E e (recoverPrimalX F f A E e lamStar.ofLp) ∧
            IsJointKKT F f A b E e (recoverPrimalX F f A E e lamStar.ofLp) lamStar.ofLp
              (recoverEqDualNu F f A E e lamStar.ofLp) ∧
            reducedDualQPObj F f A b E e lamStar.ofLp = 0) ∧
      (∀ xStar, IsVGNE F f A b E e xStar →
        ∃ lamStar ∈ reducedDualQPFeasibleSet F f A b E e,
          IsMinOn (reducedDualQPEuclObj F f A b E e)
            (reducedDualQPFeasibleSet F f A b E e) lamStar ∧
          xStar = recoverPrimalX F f A E e lamStar.ofLp) := by
  classical exact lem_qp_dual hFpos hF (isUnit_schurEqMat_of_isEmpty F E)

end VariableEliminationTheorem

/-! ### 5. Full-Row-Rank Equality-Constraint Reduction (Lines 583–586) -/

section FullRowRankReduction
universe u
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {κ : Type*} [Finite κ]

/-- **Full-row-rank equality-constraint reduction (lines 583–586)**: for any finite equality
constraint system $E x = e$ (`E : Matrix κ (Σ k, ν k) ℝ`, `e : κ → ℝ`), either the affine locus
$\{x : E x = e\}$ is empty — in which case `sharedConstraintSet A b E e = ∅` and neither `IsGNE`
nor `IsVGNE` admits a solution — or there exist $r = \mathrm{rank}(E)$, a full-row-rank matrix
`E' : Matrix (Fin r) (Σ k, ν k) ℝ` (`E'.rank = Fintype.card (Fin r)` and
`Function.Injective E'.vecMul`), and `e' : Fin r → ℝ` defining the exact same equality-constraint
locus (`E' *ᵥ x.ofLp = e' ↔ E *ᵥ x.ofLp = e`) and preserving `sharedConstraintSet`, `IsGNE`,
`IsAppGNE`, and `IsVGNE`. -/
theorem inconsistent_or_exists_fullRowRank_eqConstraint
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    ({x : EuclideanSpace ℝ (Σ k, ν k) | E *ᵥ x.ofLp = e} = ∅ ∧
      ∀ {μ : Type u} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ),
        sharedConstraintSet A b E e = ∅ ∧
        (∀ (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (c : ∀ _ : ι, (Σ k, ν k) → ℝ),
          ¬ ∃ xStar, IsGNE Q c A b E e xStar) ∧
        (∀ (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ),
          ¬ ∃ xStar, IsVGNE F f A b E e xStar)) ∨
    ∃ (r : ℕ) (E' : Matrix (Fin r) (Σ k, ν k) ℝ) (e' : Fin r → ℝ),
      r = E.rank ∧ E'.rank = Fintype.card (Fin r) ∧ Function.Injective E'.vecMul ∧
      (∀ x : EuclideanSpace ℝ (Σ k, ν k), E' *ᵥ x.ofLp = e' ↔ E *ᵥ x.ofLp = e) ∧
      ∀ {μ : Type u} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ),
        sharedConstraintSet A b E' e' = sharedConstraintSet A b E e ∧
        (∀ (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (c : ∀ _ : ι, (Σ k, ν k) → ℝ),
          IsGNE Q c A b E' e' = IsGNE Q c A b E e ∧
          IsAppGNE Q c A b E' e' = IsAppGNE Q c A b E e) ∧
        (∀ (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ),
          IsVGNE F f A b E' e' = IsVGNE F f A b E e) := by
  rcases Set.eq_empty_or_nonempty {x : EuclideanSpace ℝ (Σ k, ν k) | E *ᵥ x.ofLp = e} with
    hempty | ⟨x₀, hx₀⟩
  · refine Or.inl ⟨hempty, fun A b ↦ ?_⟩
    have hset : sharedConstraintSet A b E e = ∅ := by
      ext x; simp only [mem_sharedConstraintSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      have hmem : x ∈ {z : EuclideanSpace ℝ (Σ k, ν k) | E *ᵥ z.ofLp = e} := hx
      rw [hempty] at hmem; exact hmem
    refine ⟨hset, fun Q c ⟨xStar, hgne⟩ ↦ ?_, fun F f ⟨xStar, hvgne⟩ ↦ ?_⟩
    · have hmem := (isGNE_iff.mp hgne).1; rw [hset] at hmem; exact hmem
    · have hmem := (isVGNE_iff.mp hvgne).1; rw [hset] at hmem; exact hmem
  · classical
    change E *ᵥ x₀.ofLp = e at hx₀
    obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℝ (Set.range E.row)
    have hB_fin : B.Finite := (Set.finite_range E.row).subset hB_sub
    have : Fintype B := hB_fin.fintype
    choose idx hidx using fun b : B ↦ hB_sub b.2
    let r : ℕ := Fintype.card B
    let eqv : B ≃ Fin r := Fintype.equivFin B
    let ι₀ : Fin r → κ := fun s ↦ idx (eqv.symm s)
    let E' : Matrix (Fin r) (Σ k, ν k) ℝ := E.submatrix ι₀ id
    let e' : Fin r → ℝ := fun s ↦ e (ι₀ s)
    have hrow : E'.row = ((↑) : B → ((Σ k, ν k) → ℝ)) ∘ eqv.symm := by
      ext s p; exact congrFun (hidx (eqv.symm s)) p
    have hli' : LinearIndependent ℝ E'.row := hrow ▸ hB_li.comp eqv.symm eqv.symm.injective
    have hr : r = E.rank := by
      have hcard := linearIndependent_iff_card_eq_finrank_span.mp hB_li
      rwa [Subtype.range_val, Set.finrank, hB_span, ← E.rank_eq_finrank_span_row] at hcard
    have hiff : ∀ x : EuclideanSpace ℝ (Σ k, ν k), E' *ᵥ x.ofLp = e' ↔ E *ᵥ x.ofLp = e := by
      intro x; refine ⟨fun hE'x ↦ ?_, fun hEx ↦ by ext s; exact congrFun hEx (ι₀ s)⟩
      let φ : ((Σ k, ν k) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun row ↦ row ⬝ᵥ (x.ofLp - x₀.ofLp)
          map_add' := fun u w ↦ add_dotProduct u w _
          map_smul' := fun c u ↦ smul_dotProduct c u _ }
      have hB_ker : B ≤ LinearMap.ker φ := fun row hrow_B ↦ by
        let s : Fin r := eqv ⟨row, hrow_B⟩
        have hs : E' s = row := by
          calc E' s = E.row (idx (eqv.symm s)) := rfl
            _ = (eqv.symm s).1 := hidx (eqv.symm s)
            _ = row := congrArg Subtype.val (eqv.symm_apply_apply ⟨row, hrow_B⟩)
        change φ row = 0
        rw [← hs]
        change E' s ⬝ᵥ (x.ofLp - x₀.ofLp) = 0
        rw [dotProduct_sub]
        have h1 : E' s ⬝ᵥ x.ofLp = e' s := congrFun hE'x s
        have h2 : E' s ⬝ᵥ x₀.ofLp = e' s := congrFun hx₀ (ι₀ s)
        linarith
      have hspan_ker : Submodule.span ℝ (Set.range E.row) ≤ LinearMap.ker φ :=
        hB_span ▸ Submodule.span_le.mpr hB_ker
      ext k
      have hk_ker : E.row k ⬝ᵥ (x.ofLp - x₀.ofLp) = 0 :=
        hspan_ker (Submodule.subset_span ⟨k, rfl⟩)
      rw [dotProduct_sub] at hk_ker
      have hk₀ : E.row k ⬝ᵥ x₀.ofLp = e k := congrFun hx₀ k
      change E.row k ⬝ᵥ x.ofLp = e k
      linarith
    refine Or.inr ⟨r, E', e', hr, hli'.rank_matrix, Matrix.vecMul_injective_iff.mpr hli', hiff,
      fun A b ↦ ?_⟩
    have hset : sharedConstraintSet A b E' e' = sharedConstraintSet A b E e := by
      ext x; simp only [mem_sharedConstraintSet_iff, hiff x]
    refine ⟨hset, fun Q c ↦ ⟨?_, ?_⟩, fun F f ↦ ?_⟩
    · ext xStar; simp only [isGNE_iff, hset]
    · ext ε xEps; simp only [isAppGNE_iff, hset]
    · ext xStar; simp only [isVGNE_iff, hset]

end FullRowRankReduction

/-! ### 6. Strict Monotonicity Implies Invertibility of $F$ and $M$ (Lines 590–599) -/

section StrictMonotonicityInvertibility

/-- `(F + Fᵀ).PosDef` is equivalent to `(Matrix.symPart F).PosDef`. -/
theorem posDef_add_transpose_iff {α : Type*} (F : Matrix α α ℝ) :
    (F + Fᵀ).PosDef ↔ (Matrix.symPart F).PosDef := by
  have h1 : Matrix.symPart F = (1 / 2 : ℝ) • (F + Fᵀ) := Matrix.symPart_def F
  have h2 : F + Fᵀ = (2 : ℝ) • Matrix.symPart F := by rw [h1, smul_smul]; norm_num
  exact ⟨fun h ↦ h1 ▸ posDef_smul_real h (by norm_num),
    fun h ↦ h2 ▸ posDef_smul_real h (by norm_num)⟩

/-- Full row rank (`E.rank = Fintype.card κ`) implies `Function.Injective E.vecMul`. -/
theorem injective_vecMul_of_rank_eq_card {α κ : Type*} [Fintype α] [Fintype κ]
    {E : Matrix κ α ℝ} (hrank : E.rank = Fintype.card κ) : Function.Injective E.vecMul := by
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  intro u v huv
  have huv' : u ᵥ* E = v ᵥ* E := huv
  have hsub : (u - v) ᵥ* E = 0 := by rw [sub_vecMul, huv', sub_self]
  ext r; by_contra hne; obtain ⟨w, hw⟩ := hsurj (u - v)
  have h0 : (u - v) ⬝ᵥ (u - v) = 0 := by
    calc (u - v) ⬝ᵥ (u - v) = (u - v) ⬝ᵥ (E *ᵥ w) := by rw [hw]
      _ = ((u - v) ᵥ* E) ⬝ᵥ w := dotProduct_mulVec (u - v) E w
      _ = 0 := by rw [hsub, zero_dotProduct]
  exact hne (sub_eq_zero.mp (congrFun (dotProduct_self_eq_zero.mp h0) r))

private lemma isUnit_of_posDef_symPart {α : Type*} [Fintype α] [DecidableEq α]
    {F : Matrix α α ℝ} (hpos : (Matrix.symPart F).PosDef) : IsUnit F := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hsub : F *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hgt : 0 < (x - y) ⬝ᵥ (Matrix.symPart F *ᵥ (x - y)) := by
    simpa [star_trivial] using hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [dotProduct_symPart_mulVec, hsub, dotProduct_zero] at hgt; exact lt_irrefl 0 hgt

/-- **Strict monotonicity implies invertibility of $F$ and $M = E F^{-1} E^\top$**
(lines 590–599): if `(F + Fᵀ).PosDef` and `E` has full row rank (`Function.Injective E.vecMul`),
then `IsUnit F`, `(Matrix.symPart (schurEqMat F E)).PosDef`, and `IsUnit (schurEqMat F E)`. -/
theorem isUnit_and_isUnit_schurEqMat_of_posDef {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E : Matrix κ (Σ k, ν k) ℝ}
    (hFpos : (F + Fᵀ).PosDef) (hE : Function.Injective E.vecMul) :
    IsUnit F ∧ (Matrix.symPart (schurEqMat F E)).PosDef ∧ IsUnit (schurEqMat F E) := by
  have hFs := (posDef_add_transpose_iff F).mp hFpos
  have hF : IsUnit F := isUnit_of_posDef_symPart hFs
  have hMpos : (Matrix.symPart (schurEqMat F E)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
               exact (isSymm_symPart _).eq, fun u hu ↦ ?_⟩
    simp only [star_trivial, dotProduct_symPart_mulVec]
    set y := Eᵀ *ᵥ u
    have hy0 : y ≠ 0 := fun h0 ↦ hu <| hE <| by
      change u ᵥ* E = (0 : κ → ℝ) ᵥ* E
      rw [← mulVec_transpose, show Eᵀ *ᵥ u = y from rfl, h0, zero_vecMul]
    set w := F⁻¹ *ᵥ y
    have hFw : F *ᵥ w = y := by
      dsimp only [w]; rw [mulVec_mulVec, mul_inv_cancel_of_isUnit hF, one_mulVec]
    have hw0 : w ≠ 0 := fun h0 ↦ hy0 <| by rw [h0, mulVec_zero] at hFw; exact hFw.symm
    have hquad : u ⬝ᵥ (schurEqMat F E *ᵥ u) = w ⬝ᵥ (Matrix.symPart F *ᵥ w) := by
      calc u ⬝ᵥ (schurEqMat F E *ᵥ u)
          = u ⬝ᵥ (E *ᵥ (F⁻¹ *ᵥ (Eᵀ *ᵥ u))) := by
            rw [schurEqMat_eq_with_dec, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = y ⬝ᵥ w := (transpose_mulVec_dotProduct_ve E u _).symm
        _ = (F *ᵥ w) ⬝ᵥ w := by rw [hFw]
        _ = w ⬝ᵥ (F *ᵥ w) := dotProduct_comm _ _
        _ = w ⬝ᵥ (Matrix.symPart F *ᵥ w) := (dotProduct_symPart_mulVec F w).symm
    rw [hquad]; simpa [star_trivial] using hFs.dotProduct_mulVec_pos hw0
  exact ⟨hF, hMpos, isUnit_of_posDef_symPart hMpos⟩

/-- Rank-hypothesis corollary of `isUnit_and_isUnit_schurEqMat_of_posDef`: `(F + Fᵀ).PosDef` and
`E.rank = Fintype.card κ` imply `IsUnit F`, `(Matrix.symPart (schurEqMat F E)).PosDef`, and
`IsUnit (schurEqMat F E)`. -/
theorem isUnit_and_isUnit_schurEqMat_of_posDef_rank {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] {κ : Type*} [Fintype κ] [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {E : Matrix κ (Σ k, ν k) ℝ}
    (hFpos : (F + Fᵀ).PosDef) (hrank : E.rank = Fintype.card κ) :
    IsUnit F ∧ (Matrix.symPart (schurEqMat F E)).PosDef ∧ IsUnit (schurEqMat F E) :=
  isUnit_and_isUnit_schurEqMat_of_posDef hFpos (injective_vecMul_of_rank_eq_card hrank)

end StrictMonotonicityInvertibility

/-! ### 7. Reduced-QP Accelerated Proximal-Point Convergence & Stopping Criterion (Lines 608–611) -/

section ReducedDualProximalPoint
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Güler accelerated proximal-point iterate sequence $\lambda^k$ on the reduced dual QP with
constant step size `γ > 0`. -/
noncomputable def reducedDualGulerSeq (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (γ : ℝ) (lam₀ : EuclideanSpace ℝ μ) (k : ℕ) : EuclideanSpace ℝ μ :=
  Optimization.gulerProxSeq (reducedDualQPFeasibleSet F f A b E e)
    (reducedDualQPEuclObj F f A b E e) (fun _ ↦ γ) lam₀ k
theorem reducedDualGulerSeq_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (γ : ℝ) (lam₀ : EuclideanSpace ℝ μ) (k : ℕ) :
    reducedDualGulerSeq F f A b E e γ lam₀ k =
      Optimization.gulerProxSeq (reducedDualQPFeasibleSet F f A b E e)
        (reducedDualQPEuclObj F f A b E e) (fun _ ↦ γ) lam₀ k := by rfl
@[simp, grind =] theorem reducedDualGulerSeq_zero (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (γ : ℝ) (lam₀ : EuclideanSpace ℝ μ) :
    reducedDualGulerSeq F f A b E e γ lam₀ 0 = lam₀ := by
  rw [reducedDualGulerSeq_def, Optimization.gulerProxSeq_zero]

/-- Güler extrapolated center sequence $\bar\lambda^k$ on the reduced dual QP with constant
step size `γ > 0`. -/
noncomputable def reducedDualGulerExtrap (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (γ : ℝ) (lam₀ : EuclideanSpace ℝ μ) (k : ℕ) :
    EuclideanSpace ℝ μ :=
  Optimization.gulerProxExtrap (reducedDualQPFeasibleSet F f A b E e)
    (reducedDualQPEuclObj F f A b E e) (fun _ ↦ γ) lam₀ k
theorem reducedDualGulerExtrap_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (γ : ℝ) (lam₀ : EuclideanSpace ℝ μ) (k : ℕ) :
    reducedDualGulerExtrap F f A b E e γ lam₀ k =
      Optimization.gulerProxExtrap (reducedDualQPFeasibleSet F f A b E e)
        (reducedDualQPEuclObj F f A b E e) (fun _ ↦ γ) lam₀ k := by rfl

/-- Exact stopping-criterion identity connecting the proximal subproblem optimal cost
$V^{k+1}_{\mathrm{prox}}$ and the unregularized reduced dual QP objective: subtracting
$\frac{1}{2\gamma}\|\lambda^{k+1} - \bar\lambda^k\|^2$ from $V^{k+1}_{\mathrm{prox}}$ recovers
the nonnegative complementarity gap $(\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0)$. -/
theorem reducedDualGuler_prox_stop_eq [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hmon : IsMonotonePseudograd F f) (hF : IsUnit F) (hM : IsUnit (schurEqMat F E))
    (hne : (reducedDualQPFeasibleSet F f A b E e).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (lam₀ : EuclideanSpace ℝ μ) (k : ℕ) :
    let lamNext := reducedDualGulerSeq F f A b E e γ lam₀ (k + 1)
    let lamBar := reducedDualGulerExtrap F f A b E e γ lam₀ k
    let vProx := reducedDualQPEuclObj F f A b E e lamNext + (1 / (2 * γ)) * ‖lamNext - lamBar‖ ^ 2
    vProx - (1 / (2 * γ)) * ‖lamNext - lamBar‖ ^ 2 =
        lamNext.ofLp ⬝ᵥ (reducedDualSymMat F A E *ᵥ lamNext.ofLp + reducedDualVec F f A b E e) ∧
      0 ≤ lamNext.ofLp ⬝ᵥ
        (reducedDualSymMat F A E *ᵥ lamNext.ofLp + reducedDualVec F f A b E e) := by
  have hg := Optimization.isGulerProxSeq_gulerProxSeq
    (isClosed_reducedDualQPFeasibleSet F f A b E e) hne
    (continuous_reducedDualQPEuclObj F f A b E e).continuousOn
    ((convexOn_reducedDualQPEuclObj A b e hmon hF hM).subset (subset_univ _)
      (convex_reducedDualQPFeasibleSet F f A b E e))
    (bddBelow_reducedDualQPEuclObj F f A b E e) (fun _ ↦ hγ) lam₀
  have hmem := hg.mem_of_one_le (Nat.succ_pos k)
  have hobj_eq : reducedDualQPEuclObj F f A b E e (reducedDualGulerSeq F f A b E e γ lam₀ (k + 1)) =
      (reducedDualGulerSeq F f A b E e γ lam₀ (k + 1)).ofLp ⬝ᵥ
        (reducedDualSymMat F A E *ᵥ (reducedDualGulerSeq F f A b E e γ lam₀ (k + 1)).ofLp +
          reducedDualVec F f A b E e) := by
    rw [reducedDualQPEuclObj_def, reducedDualQPObj_def, dotProduct_add,
      dotProduct_comm _ (reducedDualVec F f A b E e)]
  refine ⟨by dsimp only; rw [add_sub_cancel_right, hobj_eq], ?_⟩
  rw [← hobj_eq]; exact reducedDualQPObj_nonneg_of_feasible hmem

/-- **$\mathcal{O}(1/k^2)$ last-iterate appGNE guarantee for Güler's accelerated proximal-point
method on the reduced dual QP**: under symmetric player Hessians, monotone pseudogradient,
`IsUnit F`, `IsUnit (schurEqMat F E)`, and a reduced-dual minimizer `lamStar`, for every `k ≥ 1`
the recovered primal iterate $x^k = x_0 - P A^\top \lambda^k$ is an $\varepsilon^k$-appGNE with
$0 \le \varepsilon^k = (\lambda^k)^\top (H_s \lambda^k + q_0) \le
\frac{2 \|\lambda^0 - \lambda^\star\|^2}{\gamma k^2}$. -/
theorem isAppGNE_reducedDualGulerSeq [DecidableEq (Σ k, ν k)] [DecidableEq κ]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hF : IsUnit (pseudogradMat Q)) (hM : IsUnit (schurEqMat (pseudogradMat Q) E))
    {lamStar : EuclideanSpace ℝ μ}
    (hstar_feas : lamStar ∈ reducedDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e)
    (hstar_min : IsMinOn (reducedDualQPEuclObj (pseudogradMat Q) (pseudogradVec c) A b E e)
      (reducedDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e) lamStar)
    {γ : ℝ} (hγ : 0 < γ) (lam₀ : EuclideanSpace ℝ μ) {k : ℕ} (hk : 1 ≤ k) :
    let F := pseudogradMat Q; let f := pseudogradVec c
    let lamk := reducedDualGulerSeq F f A b E e γ lam₀ k
    let epsk := lamk.ofLp ⬝ᵥ (reducedDualSymMat F A E *ᵥ lamk.ofLp + reducedDualVec F f A b E e)
    lamk ∈ reducedDualQPFeasibleSet F f A b E e ∧ 0 ≤ epsk ∧
      epsk ≤ 2 * ‖lam₀ - lamStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      IsAppGNE Q c A b E e epsk (recoverPrimalX F f A E e lamk.ofLp) := by
  set F := pseudogradMat Q; set f := pseudogradVec c
  have hconv_on := (convexOn_reducedDualQPEuclObj A b e hmon hF hM).subset (subset_univ _)
    (convex_reducedDualQPFeasibleSet F f A b E e)
  have hg := Optimization.isGulerProxSeq_gulerProxSeq
    (isClosed_reducedDualQPFeasibleSet F f A b E e) ⟨lamStar, hstar_feas⟩
    (continuous_reducedDualQPEuclObj F f A b E e).continuousOn hconv_on
    (bddBelow_reducedDualQPEuclObj F f A b E e) (fun _ ↦ hγ) lam₀
  have hmem := hg.mem_of_one_le hk
  have hstar_zero : reducedDualQPEuclObj F f A b E e lamStar = 0 :=
    (isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP hmon hF hM hstar_feas hstar_min).2
  have hrate := Optimization.guler_prox_sub_le_const hconv_on hg hk hstar_feas
  rw [hstar_zero, sub_zero, Optimization.gulerProxSeq_zero, ← reducedDualGulerSeq_def] at hrate
  have hobj_eq : reducedDualQPEuclObj F f A b E e (reducedDualGulerSeq F f A b E e γ lam₀ k) =
      (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp ⬝ᵥ
        (reducedDualSymMat F A E *ᵥ (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp +
          reducedDualVec F f A b E e) := by
    rw [reducedDualQPEuclObj_def, reducedDualQPObj_def, dotProduct_add,
      dotProduct_comm _ (reducedDualVec F f A b E e)]
  have hpd_feas := (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM
    (recoverPrimalX F f A E e (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp)
    (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp
    (recoverEqDualNu F f A E e (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp)).mpr
      ⟨rfl, rfl, hmem⟩
  have hpd_obj : primalDualQPObj F f b e
      (recoverPrimalX F f A E e (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp)
      (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp
      (recoverEqDualNu F f A E e (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp) =
      (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp ⬝ᵥ
        (reducedDualSymMat F A E *ᵥ (reducedDualGulerSeq F f A b E e γ lam₀ k).ofLp +
          reducedDualVec F f A b E e) := by
    rw [primalDualQPObj_recover_eq_reducedDualQPObj hF hM, ← reducedDualQPEuclObj_def, hobj_eq]
  exact ⟨hmem, hobj_eq ▸ reducedDualQPObj_nonneg_of_feasible hmem, hobj_eq ▸ hrate,
    isAppGNE_of_primalDualQP_le hQ hmon hpd_feas hpd_obj.le⟩

end ReducedDualProximalPoint

/-! ### 8. Concrete Benchmarks and Literal Stopping-Criterion Counterexample -/

section ConcreteBenchmarks

private def nonStrictQ : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := fun i ↦
  if i = 0 then Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then (1 : ℝ) else 0
  else Matrix.of fun p q ↦
    if p.1 = 0 ∧ q.1 = 0 then (4 : ℝ) else if p.1 = 1 ∧ q.1 = 1 then (1 : ℝ) else (2 : ℝ)

private lemma nonStrictQ_isSymm (i : Fin 2) : (nonStrictQ i).IsSymm := by
  ext ⟨a, ja⟩ ⟨b, jb⟩; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [nonStrictQ]

private lemma pseudogradMat_nonStrictQ (p q : Σ _ : Fin 2, Fin 1) :
    pseudogradMat nonStrictQ p q = if p.1 = 0 ∧ q.1 = 0 then 1
      else if p.1 = 1 ∧ q.1 = 0 then 2 else if p.1 = 1 ∧ q.1 = 1 then 1 else 0 := by
  rcases p with ⟨a, ja⟩; rcases q with ⟨b, jb⟩
  fin_cases a <;> fin_cases b <;> simp [nonStrictQ]

private lemma symPart_nonStrictQ (p q : Σ _ : Fin 2, Fin 1) :
    Matrix.symPart (pseudogradMat nonStrictQ) p q = 1 := by
  rcases p with ⟨a, ja⟩; rcases q with ⟨b, jb⟩
  rw [symPart_apply, pseudogradMat_nonStrictQ, pseudogradMat_nonStrictQ]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma posDef_one_add_one {α : Type*} [Finite α] [DecidableEq α] :
    ((1 : Matrix α α ℝ) + (1 : Matrix α α ℝ)ᵀ).PosDef := by
  have _ := Fintype.ofFinite α
  rw [transpose_one, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add,
    transpose_one], fun v hv ↦ ?_⟩
  simp only [star_trivial, add_mulVec, one_mulVec, dotProduct_add]
  have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (fun h ↦ hv (dotProduct_self_eq_zero.mp h.symm))
  linarith

/-- **Non-strictly-monotone invertible two-player game (line 601)**:
with $Q^{(0)} = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$,
$Q^{(1)} = \begin{bmatrix} 4 & 2 \\ 2 & 1 \end{bmatrix}$, $c = 0$, the assembled pseudogradient
matrix $F = \begin{bmatrix} 1 & 0 \\ 2 & 1 \end{bmatrix}$ is invertible and monotone
(`IsMonotonePseudograd`), while its symmetric part $F_s$ with all entries `1` fails positive
definiteness and has nonzero eigenvectors for eigenvalues `0` and `2`. -/
theorem exists_nonStrictlyMonotone_invertible_twoPlayer_game :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ) (v₀ v₂ : (Σ _ : Fin 2, Fin 1) → ℝ),
      (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c) ∧
      IsUnit (pseudogradMat Q) ∧ ¬ (Matrix.symPart (pseudogradMat Q)).PosDef ∧
      v₀ ≠ 0 ∧ Matrix.symPart (pseudogradMat Q) *ᵥ v₀ = (0 : ℝ) • v₀ ∧
      v₂ ≠ 0 ∧ Matrix.symPart (pseudogradMat Q) *ᵥ v₂ = (2 : ℝ) • v₂ := by
  let c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ := fun _ _ ↦ 0
  let v₀ : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
  let v₂ : (Σ _ : Fin 2, Fin 1) → ℝ := fun _ ↦ 1
  have hmon : IsMonotonePseudograd (pseudogradMat nonStrictQ) (pseudogradVec c) := by
    rw [isMonotonePseudograd_iff_dotProduct_nonneg]; intro w; rw [← dotProduct_symPart_mulVec]
    have hsum : w ⬝ᵥ (Matrix.symPart (pseudogradMat nonStrictQ) *ᵥ w) =
        (w ⟨0, 0⟩ + w ⟨1, 0⟩) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
        symPart_nonStrictQ]; ring
    rw [hsum]; exact sq_nonneg _
  have hUnit : IsUnit (pseudogradMat nonStrictQ) := by
    let G : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
      Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then 1
        else if p.1 = 1 ∧ q.1 = 0 then -2 else if p.1 = 1 ∧ q.1 = 1 then 1 else 0
    refine isUnit_iff_exists.mpr ⟨G, ?_, ?_⟩
    · ext ⟨a, ja⟩ ⟨b, jb⟩
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
        pseudogradMat_nonStrictQ, G, Matrix.of_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> fin_cases ja <;> fin_cases jb <;> norm_num
    · ext ⟨a, ja⟩ ⟨b, jb⟩
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
        pseudogradMat_nonStrictQ, G, Matrix.of_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> fin_cases ja <;> fin_cases jb <;> norm_num
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by have := congrFun h ⟨0, 0⟩; norm_num [v₀] at this
  have hv₀_eig : Matrix.symPart (pseudogradMat nonStrictQ) *ᵥ v₀ = (0 : ℝ) • v₀ := by
    ext ⟨a, ja⟩; simp only [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, symPart_nonStrictQ, v₀, Pi.smul_apply, smul_eq_mul]
    fin_cases a <;> norm_num
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ by have := congrFun h ⟨0, 0⟩; norm_num [v₂] at this
  have hv₂_eig : Matrix.symPart (pseudogradMat nonStrictQ) *ᵥ v₂ = (2 : ℝ) • v₂ := by
    ext ⟨a, ja⟩; simp only [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, symPart_nonStrictQ, v₂, Pi.smul_apply, smul_eq_mul]
    fin_cases a <;> norm_num
  have hnot_pd : ¬ (Matrix.symPart (pseudogradMat nonStrictQ)).PosDef := fun hpd ↦ by
    have hgt : 0 < v₀ ⬝ᵥ (Matrix.symPart (pseudogradMat nonStrictQ) *ᵥ v₀) := by
      simpa [star_trivial] using hpd.dotProduct_mulVec_pos hv₀_ne
    rw [hv₀_eig, zero_smul, dotProduct_zero] at hgt; exact lt_irrefl 0 hgt
  exact ⟨nonStrictQ, c, v₀, v₂, nonStrictQ_isSymm, hmon, hUnit, hnot_pd, hv₀_ne, hv₀_eig,
    hv₂_ne, hv₂_eig⟩

/-- **Coupled equality-and-inequality reduced dual QP benchmark (`q = 1`, `m = 1`)**:
a two-player strictly monotone game (`ι = Fin 2`, `ν _ = Fin 1`) with shared equality
$x_0 + x_1 = 2$ and inequality $x_0 \le 0$ exercising `lem_qp_dual` with nonempty `κ = Fin 1`,
explicit Schur complement $M = [2]$, optimal dual multiplier $\lambda^\star = 2$, recovered
v-GNE $x^\star = (0, 2)$, and equality multiplier $\nu^\star = -2$. -/
theorem exists_coupled_eq_ineq_reducedDualQP_sol :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 1 → ℝ)
      (lamStar : EuclideanSpace ℝ (Fin 1)),
      (∀ i, (Q i).IsSymm) ∧ (pseudogradMat Q + (pseudogradMat Q)ᵀ).PosDef ∧
      E.rank = Fintype.card (Fin 1) ∧ IsUnit (pseudogradMat Q) ∧
      IsUnit (schurEqMat (pseudogradMat Q) E) ∧
      lamStar ∈ reducedDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e ∧
      IsMinOn (reducedDualQPEuclObj (pseudogradMat Q) (pseudogradVec c) A b E e)
        (reducedDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e) lamStar ∧
      reducedDualQPObj (pseudogradMat Q) (pseudogradVec c) A b E e lamStar.ofLp = 0 ∧
      IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e
        (recoverPrimalX (pseudogradMat Q) (pseudogradVec c) A E e lamStar.ofLp) ∧
      IsGNE Q c A b E e
        (recoverPrimalX (pseudogradMat Q) (pseudogradVec c) A E e lamStar.ofLp) := by
  let Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := fun _ ↦ 1
  let c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ := fun _ _ ↦ 0
  let A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun _ p ↦ if p.1 = 0 then (1 : ℝ) else 0
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let E : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let e : Fin 1 → ℝ := fun _ ↦ 2
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2)
  have hQ : ∀ i, (Q i).IsSymm := fun _ ↦ Matrix.isSymm_one
  have hF_eq : pseudogradMat Q = 1 := by
    ext ⟨a, ja⟩ ⟨b', jb⟩
    fin_cases a <;> fin_cases b' <;> fin_cases ja <;> fin_cases jb <;> simp [Q]
  have hFpos : (pseudogradMat Q + (pseudogradMat Q)ᵀ).PosDef := by
    rw [hF_eq]; exact posDef_one_add_one
  have hE_inj : Function.Injective E.vecMul := fun u v huv ↦ by
    ext r; fin_cases r; have h0 := congrFun huv ⟨0, 0⟩
    simp only [vecMul, dotProduct, Fin.sum_univ_one, E, Matrix.of_apply, mul_one] at h0; exact h0
  have hE_rank : E.rank = Fintype.card (Fin 1) := by
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card]
    exact fun y ↦ ⟨fun p ↦ if p.1 = 0 then y 0 else 0, by
      ext r; fin_cases r; simp [mulVec, dotProduct, Fintype.sum_sigma, E]⟩
  obtain ⟨hF, -, hM⟩ := isUnit_and_isUnit_schurEqMat_of_posDef hFpos hE_inj
  have hmon := (isMonotonePseudograd_iff_posSemidef_symPart (pseudogradMat Q)
    (pseudogradVec c)).mpr ((posDef_add_transpose_iff _).mp hFpos).posSemidef
  let xStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
    WithLp.toLp 2 (fun p ↦ if p.1 = 0 then (0 : ℝ) else 2)
  let nuStar : Fin 1 → ℝ := fun _ ↦ -2
  have hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar.ofLp nuStar := by
    rw [isJointKKT_iff, hF_eq, show pseudogradVec c = 0 from by ext p; simp [c]]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext ⟨a, ja⟩
      simp only [one_mulVec, Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one,
        transpose_apply, A, E, Matrix.of_apply, xStar, lamStar, nuStar]
      fin_cases a <;> norm_num
    · ext r; fin_cases r; simp only [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_one, E, Matrix.of_apply, xStar, e]; norm_num
    · intro j; fin_cases j; simp only [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_one, A, Matrix.of_apply, xStar, b]; norm_num
    · intro j; fin_cases j; norm_num [lamStar]
    · simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, mulVec, Fintype.sum_sigma,
        Fin.sum_univ_two, A, Matrix.of_apply, xStar, lamStar, b]; norm_num
  obtain ⟨hpd_feas, -⟩ :=
    (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero _ _ A b E e _ _ _).mp hkkt
  obtain ⟨hx_rec, hnu_rec, -⟩ :=
    (isPrimalDualQPFeasible_iff_eq_recover_and_isReducedDualQPFeasible hF hM _ _ _).mp hpd_feas
  rw [hx_rec, hnu_rec] at hkkt
  obtain ⟨hlam_feas, hlam_min⟩ :=
    (isMinOn_reducedDualQP_iff_isJointKKT hmon hF hM lamStar).mpr hkkt
  obtain ⟨hvgne, hzero⟩ :=
    isVGNE_recoverPrimalX_of_isMinOn_reducedDualQP hmon hF hM hlam_feas hlam_min
  exact ⟨Q, c, A, b, E, e, lamStar, hQ, hFpos, hE_rank, hF, hM, hlam_feas, hlam_min, hzero,
    hvgne, hvgne.isGNE hQ hmon⟩

/-- **Counterexample to the literal double-subtracted stopping-criterion display (line 610)**:
on a genuine 1-player strictly monotone constrained LQ-GNEP ($\min_{x \le 0} \frac{1}{2} x^2 + x$,
unique v-GNE $x^\star = -1$, optimal dual multiplier $\lambda^\star = 0$, $H = H_s = [1]$,
$q_0 = [1]$), starting from $\lambda^0 = 1 \ne \lambda^\star$ with proximal parameter $\rho = 1$
($\gamma = 1$) gives $\lambda^1 = 0 = \lambda^\star$ as the exact proximal minimizer of
$\lambda^\top (H_s \lambda + q_0) + \frac{\rho}{2} \|\lambda - \lambda^0\|_2^2$ on
`reducedDualQPFeasibleSet`. The literal display on line 610 evaluates to
$\varepsilon_{\mathrm{lit}}^1 = (\lambda^1)^\top(H_s \lambda^1 + q_0) -
\frac{\rho}{2} \|\lambda^1 - \lambda^0\|_2^2 = -\frac{1}{2} < 0$, which cannot certify
`IsAppGNE` for `recoverPrimalX ... λ¹` (every `IsAppGNE` tolerance satisfies $0 \le \varepsilon$).
-/
theorem exists_reducedDual_literal_stop_negative :
    ∃ (Q : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ)
      (c : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (γ : ℝ) (lam₀ : EuclideanSpace ℝ (Fin 1)),
      0 < γ ∧ (∀ i, (Q i).IsSymm) ∧ (pseudogradMat Q + (pseudogradMat Q)ᵀ).PosDef ∧
      IsUnit (pseudogradMat Q) ∧ IsUnit (schurEqMat (pseudogradMat Q) E) ∧
      let F := pseudogradMat Q; let f := pseudogradVec c
      let lam₁ := reducedDualGulerSeq F f A b E e γ lam₀ 1
      let epsLit :=
        lam₁.ofLp ⬝ᵥ (reducedDualSymMat F A E *ᵥ lam₁.ofLp + reducedDualVec F f A b E e) -
          (1 / (2 * γ)) * ‖lam₁ - lam₀‖ ^ 2
      lam₁ = 0 ∧ epsLit = -(1 / 2 : ℝ) ∧ epsLit < 0 ∧
      ¬ IsAppGNE Q c A b E e epsLit (recoverPrimalX F f A E e lam₁.ofLp) := by
  let Q : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := fun _ ↦ 1
  let c : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ := fun _ _ ↦ 1
  let A : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let E : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ := Matrix.of fun r _ ↦ isEmptyElim r
  let e : Fin 0 → ℝ := fun r ↦ isEmptyElim r
  let γ : ℝ := 1; let lam₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hQ : ∀ i, (Q i).IsSymm := fun _ ↦ Matrix.isSymm_one
  have hF_eq : pseudogradMat Q = 1 := by
    ext ⟨a, ja⟩ ⟨b', jb⟩; fin_cases a; fin_cases b'; fin_cases ja; fin_cases jb; simp [Q]
  have hf_eq : pseudogradVec c = fun _ ↦ 1 := by ext p; simp [c]
  have hFpos : (pseudogradMat Q + (pseudogradMat Q)ᵀ).PosDef := by
    rw [hF_eq]; exact posDef_one_add_one
  have hF : IsUnit (pseudogradMat Q) := by rw [hF_eq]; exact isUnit_one
  have hM : IsUnit (schurEqMat (pseudogradMat Q) E) := isUnit_schurEqMat_of_isEmpty _ E
  have hmon := (isMonotonePseudograd_iff_posSemidef_symPart (pseudogradMat Q)
    (pseudogradVec c)).mpr ((posDef_add_transpose_iff _).mp hFpos).posSemidef
  have hP_eq : reducedProjMat (pseudogradMat Q) E = 1 := by
    rw [reducedProjMat_eq_with_dec, hF_eq, inv_one]
    have hE0 : E = 0 := by ext r; exact isEmptyElim r
    rw [hE0]; simp
  have hH_eq : reducedDualMat (pseudogradMat Q) A E = 1 := by
    rw [reducedDualMat_def, hP_eq, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, A]
  have hHs_eq : reducedDualSymMat (pseudogradMat Q) A E = 1 := by
    rw [reducedDualSymMat_def, hH_eq, Matrix.symPart_def, transpose_one]
    ext i j; fin_cases i; fin_cases j; simp; ring
  have hq0_eq : reducedDualVec (pseudogradMat Q) (pseudogradVec c) A b E e = fun _ ↦ 1 := by
    rw [reducedDualVec_def, reducedBaseX_eq_with_dec, hP_eq, one_mulVec]
    have he0 : e = 0 := by ext r; exact isEmptyElim r
    rw [he0, mulVec_zero, add_zero]
    ext j; fin_cases j; simp [mulVec, dotProduct, A, b, hf_eq]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      reducedDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e := by
    rw [mem_reducedDualQPFeasibleSet_iff, isReducedDualQPFeasible_iff, hH_eq, hq0_eq]
    exact ⟨fun j ↦ by simp, fun j ↦ by simp⟩
  have hnorm01 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - lam₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, lam₀]
  have hlam1_eq : reducedDualGulerSeq (pseudogradMat Q) (pseudogradVec c) A b E e γ lam₀ 1 = 0 := by
    have hconv_on := (convexOn_reducedDualQPEuclObj A b e hmon hF hM).subset (subset_univ _)
      (convex_reducedDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e)
    rw [reducedDualGulerSeq_def, ← Optimization.gulerProxState_snd,
      Optimization.gulerProxState_zero]
    symm
    refine Optimization.eq_proxSetStep_of_isMinOn hconv_on one_pos h0_mem fun w hw ↦ ?_
    have hw0 : 0 ≤ w.ofLp 0 := (mem_reducedDualQPFeasibleSet_iff.mp hw).2 0
    have hobj_w : reducedDualQPEuclObj (pseudogradMat Q) (pseudogradVec c) A b E e w =
        (w.ofLp 0) ^ 2 + w.ofLp 0 := by
      rw [reducedDualQPEuclObj_def, reducedDualQPObj_def, hHs_eq, hq0_eq, one_mulVec]
      simp [dotProduct, sq]
    have hobj_0 : reducedDualQPEuclObj (pseudogradMat Q) (pseudogradVec c) A b E e 0 = 0 := by
      rw [reducedDualQPEuclObj_def, reducedDualQPObj_def, hHs_eq, hq0_eq, one_mulVec]
      simp [dotProduct]
    have hnorm_w : ‖w - lam₀‖ ^ 2 = (w.ofLp 0 - 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, lam₀, sq]
    change reducedDualQPEuclObj _ _ _ _ _ _ 0 + (1 / (2 * γ)) * ‖0 - lam₀‖ ^ 2 ≤
      reducedDualQPEuclObj _ _ _ _ _ _ w + (1 / (2 * γ)) * ‖w - lam₀‖ ^ 2
    rw [hobj_0, hobj_w, hnorm01, hnorm_w]; dsimp only [γ]; nlinarith [sq_nonneg (w.ofLp 0)]
  have heps_eq :
      (reducedDualGulerSeq (pseudogradMat Q) (pseudogradVec c) A b E e γ lam₀ 1).ofLp ⬝ᵥ
          (reducedDualSymMat (pseudogradMat Q) A E *ᵥ
              (reducedDualGulerSeq (pseudogradMat Q) (pseudogradVec c) A b E e γ lam₀ 1).ofLp +
            reducedDualVec (pseudogradMat Q) (pseudogradVec c) A b E e) -
        (1 / (2 * γ)) *
          ‖reducedDualGulerSeq (pseudogradMat Q) (pseudogradVec c) A b E e γ lam₀ 1 - lam₀‖ ^ 2 =
      -(1 / 2 : ℝ) := by rw [hlam1_eq, hnorm01]; simp [γ]
  have hnot_app :
      ¬ IsAppGNE Q c A b E e (-(1 / 2 : ℝ))
        (recoverPrimalX (pseudogradMat Q) (pseudogradVec c) A E e
          (reducedDualGulerSeq (pseudogradMat Q) (pseudogradVec c) A b E e γ lam₀ 1).ofLp) := by
    intro happ
    rw [isAppGNE_iff] at happ
    set x₁ := recoverPrimalX (pseudogradMat Q) (pseudogradVec c) A E e
      (reducedDualGulerSeq (pseudogradMat Q) (pseudogradVec c) A b E e γ lam₀ 1).ofLp
    have hself := happ.2 (0 : Fin 1) (playerSlice x₁ 0)
      (by rw [updatePlayer_playerSlice]; exact happ.1)
    rw [updatePlayer_playerSlice] at hself; linarith
  exact ⟨Q, c, A, b, E, e, γ, lam₀, one_pos, hQ, hFpos, hF, hM, hlam1_eq, heps_eq,
    by linarith, by rw [heps_eq]; exact hnot_app⟩

end ConcreteBenchmarks

end Papers.arxiv_2608_07336
