module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Learning Parametric Monotone Games", arXiv:2609.02494 (v1),
   https://arxiv.org/abs/2609.02494. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2609_02494.Penalties

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Monotone Quadratic Games and Inverse-Learning Formulations

Formalization of Lemma 4.4 and Section 5 of Alberto Bemporad and Tatiana Tatarenko,
*Learning Parametric Monotone Games* (`arXiv:2609.02494v1`), under standard Lean axioms:

1. **Completeness of monotone quadratic parameterization**:
   `IsBlockStrictlyUpperTriangular`, `quadraticPseudogradMatrix`, `quadraticNormalizedCost`,
   soundness `isParametricMonotoneGame_quadraticNormalizedCost`, and `lemma_quadratic_complete`.
2. **Zero-gradient best response and NLS** (Section 5.1.1):
   `posDef_agentBlock_quadraticPseudogradMatrix`, `quadraticAffineBR` (`\eqref{eq:zero-gradient}`),
   `quadraticNLSLoss` (`\eqref{eq:nls-monotone}`), and `quadraticNLSLoss_eq_bilevel`.
3. **Convex SDP and trace scaling** (Section 5.1.2): `IsSDPMonotoneFeasible`,
   `sdpMonotoneObjective` (`\eqref{eq:sdp-monotone}`), `convex_isSDPMonotoneFeasible`, dichotomy
   `nonempty_isSDPMonotoneFeasible_iff` (`μ ≤ 1`), counterexample
   `not_exists_isSDPMonotoneFeasible_fin2_mu_two`, and scaled repair `IsSDPMonotoneFeasibleScaled`.
4. **Two-stage LS + SDP cascade** (Section 5.1.3): `stage1TotalLSLoss`, `stage1AgentSumLoss`,
   decoupling `stage1TotalLSLoss_eq_sum_agents` (`\eqref{eq:ls}`), repaired substitution
   `(stage1RepairedP, stage1RepairedF0, stage1RepairedF1)` and `\eqref{eq:A-reconstruction}`,
   counterexample `erratum_stage1_literal_f1_counterexample`, and `stage2FrobeniusObjective`
   (`\eqref{eq:two-stage}`).
5. **Extensions** (Section 5.1.4): `nonquadraticResidualNLSLoss` (`\eqref{eq:nls-nonquadratic}`),
   `polyhedralSharedSet`, `IsConstrainedAgentBestResponse`,
   `existsUnique_isConstrainedAgentBestResponse` (`\eqref{eq:inner-qp}`), and
   `constrainedInverseBRLoss` (`\eqref{eq:bilevel-constrained}`).

## Source correspondence & errata

Anchored to `main.tex` (lines 414–459 and 472–589); see
`README.md#formalization-notes` for the trace-normalization `μ ≤ 1` dichotomy in `(15)` and
the `f_{1i} = -A_{ii}⁻¹ q_{1i} ∈ ℝ^{n_i × m}` correction in `(16)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_02494

open ContinuousLinearMap InnerProductSpace Matrix Set
open PaperLib.Optimization.FirstOrder
open scoped ComplexOrder Gradient Matrix

private lemma one_toEuclideanLin {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2; exact Matrix.one_mulVec v.ofLp

/-! ### 1. Monotone Quadratic Parameterization and Completeness (Lemma 4.4) -/

section MonotoneQuadraticCompleteness

variable {N m : ℕ} {n : Fin N → ℕ}

/-- Block strict upper-triangularity: `D_{ij} = 0` for `j ≤ i` (`main.tex` L423–426). -/
def IsBlockStrictlyUpperTriangular (D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) : Prop :=
  ∀ i j : Fin N, j ≤ i → agentBlock D i j = 0

theorem isBlockStrictlyUpperTriangular_def (D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    IsBlockStrictlyUpperTriangular D = ∀ i j : Fin N, j ≤ i → agentBlock D i j = 0 := by rfl

@[simp, grind =]
theorem isBlockStrictlyUpperTriangular_iff {D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} :
    IsBlockStrictlyUpperTriangular D ↔ ∀ i j : Fin N, j ≤ i → agentBlock D i j = 0 := Iff.rfl

/-- Parameterized monotone pseudogradient matrix `A = Cᵀ C + D - Dᵀ + μ I` (`(12a)`). -/
def quadraticPseudogradMatrix (μ : ℝ) (C D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ := Cᵀ * C + D - Dᵀ + μ • 1

theorem quadraticPseudogradMatrix_def (μ : ℝ)
    (C D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    quadraticPseudogradMatrix μ C D = Cᵀ * C + D - Dᵀ + μ • 1 := by rfl

/-- Symmetric part of `quadraticPseudogradMatrix μ C D` equals `Cᵀ * C + μ • 1`. -/
theorem symmPart_quadraticPseudogradMatrix (μ : ℝ)
    (C D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    (1 / 2 : ℝ) • (quadraticPseudogradMatrix μ C D + (quadraticPseudogradMatrix μ C D)ᵀ) =
      Cᵀ * C + μ • 1 := by
  ext r c; simp only [quadraticPseudogradMatrix_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  have hCtC : (Cᵀ * C) c r = (Cᵀ * C) r c := congrFun (congrFun
    (by rw [Matrix.transpose_mul, Matrix.transpose_transpose] : (Cᵀ * C)ᵀ = Cᵀ * C) r) c
  rw [hCtC]; rcases eq_or_ne r c with rfl | hne <;> [simp; simp [hne, Ne.symm hne]] <;> ring

/-- Skew-symmetric part of `quadraticPseudogradMatrix μ C D` equals `D - Dᵀ`. -/
theorem skewPart_quadraticPseudogradMatrix (μ : ℝ)
    (C D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    (1 / 2 : ℝ) • (quadraticPseudogradMatrix μ C D - (quadraticPseudogradMatrix μ C D)ᵀ) =
      D - Dᵀ := by
  ext r c; simp only [quadraticPseudogradMatrix_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  have hCtC : (Cᵀ * C) c r = (Cᵀ * C) r c := congrFun (congrFun
    (by rw [Matrix.transpose_mul, Matrix.transpose_transpose] : (Cᵀ * C)ᵀ = Cᵀ * C) r) c
  rw [hCtC]; rcases eq_or_ne r c with rfl | hne <;> [simp; (simp [hne, Ne.symm hne]; ring)]

/-- Shifted symmetric part of `quadraticPseudogradMatrix μ C D` is positive semidefinite. -/
theorem posSemidef_symmPart_quadraticPseudogradMatrix (μ : ℝ)
    (C D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    ((1 / 2 : ℝ) • (quadraticPseudogradMatrix μ C D + (quadraticPseudogradMatrix μ C D)ᵀ) -
      μ • 1).PosSemidef := by
  rw [symmPart_quadraticPseudogradMatrix, add_sub_cancel_right,
    show Cᵀ * C = Cᴴ * C by simp]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-- Diagonal blocks of `quadraticPseudogradMatrix μ C D` are symmetric when `D` is block strictly
upper-triangular. -/
theorem agentBlock_quadraticPseudogradMatrix_diag_transpose (μ : ℝ)
    (C : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (hD : IsBlockStrictlyUpperTriangular D) (i : Fin N) :
    (agentBlock (quadraticPseudogradMatrix μ C D) i i)ᵀ =
      agentBlock (quadraticPseudogradMatrix μ C D) i i := by
  have hCtC : (Cᵀ * C)ᵀ = Cᵀ * C := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [quadraticPseudogradMatrix_def]
  simp only [agentBlock_add, agentBlock_sub, hD i i le_rfl, agentBlock_transpose,
    Matrix.transpose_zero, sub_zero, add_zero, agentBlock_smul, agentBlock_one_self,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  rw [← agentBlock_transpose, hCtC]

/-- Normalized individual quadratic cost (`\eqref{eq:Ji-quadratic}`). -/
def quadraticNormalizedCost (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : AgentSpace n) (i : Fin N) (x : AgentSpace n) : ℝ :=
  (1 / 2 : ℝ) * ⟪x i, (agentBlock A i i).toEuclideanLin (x i)⟫_ℝ +
    (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock A i j).toEuclideanLin (x j)⟫_ℝ) +
    ⟪q i, x i⟫_ℝ +
    (1 / 2 : ℝ) * ⟪otherVec x i, (otherSubmatrix A i).toEuclideanLin (otherVec x i)⟫_ℝ

theorem quadraticNormalizedCost_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : AgentSpace n) (i : Fin N) (x : AgentSpace n) :
    quadraticNormalizedCost A q i x =
      (1 / 2 : ℝ) * ⟪x i, (agentBlock A i i).toEuclideanLin (x i)⟫_ℝ +
        (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock A i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪q i, x i⟫_ℝ +
        (1 / 2 : ℝ) * ⟪otherVec x i, (otherSubmatrix A i).toEuclideanLin (otherVec x i)⟫_ℝ := by rfl

private lemma quadraticNormalizedCost_agentUpdate_eq
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (q : AgentSpace n)
    (i : Fin N) (x : AgentSpace n) (y : EuclideanSpace ℝ (Fin (n i))) :
    quadraticNormalizedCost A q i (agentUpdate x i y) =
      (1 / 2 : ℝ) * ⟪y, (agentBlock A i i).toEuclideanLin y⟫_ℝ +
        ⟪(agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i, y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪otherVec x i, (otherSubmatrix A i).toEuclideanLin (otherVec x i)⟫_ℝ := by
  rw [quadraticNormalizedCost_def, agentUpdate_apply_self, otherVec_agentUpdate_self]
  have hcongr : ∑ j ∈ Finset.univ.erase i,
      ⟪y, (agentBlock A i j).toEuclideanLin (agentUpdate x i y j)⟫_ℝ =
      ∑ j ∈ Finset.univ.erase i, ⟪y, (agentBlock A i j).toEuclideanLin (x j)⟫_ℝ :=
    Finset.sum_congr rfl fun j hj ↦ by rw [agentUpdate_apply_ne x (Finset.ne_of_mem_erase hj)]
  rw [hcongr, ← inner_sum, ← agentOffDiagRow_toEuclideanLin_otherVec,
    real_inner_comm ((agentOffDiagRow A i).toEuclideanLin (otherVec x i)) y, inner_add_left]
  ring

/-- Unilateral slice gradient of `quadraticNormalizedCost A q i` when `A_{ii}` is symmetric. -/
theorem hasGradientAt_quadraticNormalizedCost_agentUpdate
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (q : AgentSpace n) {i : Fin N}
    (hsymm : (agentBlock A i i)ᵀ = agentBlock A i i)
    (x : AgentSpace n) (y : EuclideanSpace ℝ (Fin (n i))) :
    HasGradientAt (fun w ↦ quadraticNormalizedCost A q i (agentUpdate x i w))
      ((agentBlock A i i).toEuclideanLin y +
        (agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i) y := by
  let L := Matrix.toEuclideanCLM (n := Fin (n i)) (𝕜 := ℝ) (agentBlock A i i)
  let b := (agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i
  let c := (1 / 2 : ℝ) * ⟪otherVec x i, (otherSubmatrix A i).toEuclideanLin (otherVec x i)⟫_ℝ
  have hfun : (fun w ↦ quadraticNormalizedCost A q i (agentUpdate x i w)) =
      fun w ↦ (1 / 2 : ℝ) * ⟪w, L w⟫_ℝ + ⟪b, w⟫_ℝ + c :=
    funext fun w ↦ quadraticNormalizedCost_agentUpdate_eq A q i x w
  rw [hfun, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hquad : HasFDerivAt (fun w ↦ ⟪w, L w⟫_ℝ) ((innerSL ℝ y).comp L + innerSL ℝ (L y)) y :=
    ((hasFDerivAt_id y).inner ℝ L.hasFDerivAt).congr_fderiv (by
      ext v; change ⟪y, L v⟫_ℝ + ⟪v, L y⟫_ℝ = ⟪y, L v⟫_ℝ + ⟪L y, v⟫_ℝ
      rw [real_inner_comm v (L y)])
  exact (((hquad.const_mul (1 / 2 : ℝ)).add (innerSL ℝ b).hasFDerivAt).add_const c).congr_fderiv (by
    ext v
    have hLy : ⟪y, L v⟫_ℝ = ⟪(agentBlock A i i).toEuclideanLin y, v⟫_ℝ := by
      change ⟪y, (agentBlock A i i).toEuclideanLin v⟫_ℝ = _
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, hsymm]
    change 1 / 2 * (⟪y, L v⟫_ℝ + ⟪(agentBlock A i i).toEuclideanLin y, v⟫_ℝ) + ⟪b, v⟫_ℝ =
      ⟪(agentBlock A i i).toEuclideanLin y +
        (agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i, v⟫_ℝ
    dsimp only [b]
    rw [hLy]
    simp only [inner_add_left]
    ring)

/-- Pseudogradient of `quadraticNormalizedCost (A p) (q p)` equals `agentMatCLM (A p) x + q p`. -/
theorem pseudoGradient_quadraticNormalizedCost
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (hsymm : ∀ p i, (agentBlock (A p) i i)ᵀ = agentBlock (A p) i i)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    pseudoGradient (fun i z p' ↦ quadraticNormalizedCost (A p') (q p') i z) x p =
      agentMatCLM (A p) x + q p := by
  apply WithLp.ofLp_injective 2; funext i
  rw [pseudoGradient_apply,
    (hasGradientAt_quadraticNormalizedCost_agentUpdate (q p) (hsymm p i) x (x i)).gradient,
    PiLp.add_apply, agentMatCLM_apply_split]

/-- **Soundness of Lemma 4.4 (`(12a)`–`(12b)`)**: `quadraticNormalizedCost` on
`quadraticPseudogradMatrix μ (C p) (D p)` is `μ`-monotone for all `p`. -/
theorem isParametricMonotoneGame_quadraticNormalizedCost (μ : ℝ)
    (C : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {D : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (hD : ∀ p, IsBlockStrictlyUpperTriangular (D p)) :
    IsParametricMonotoneGame μ (fun i x p ↦
      quadraticNormalizedCost (quadraticPseudogradMatrix μ (C p) (D p)) (q p) i x) := by
  let A := fun p ↦ quadraticPseudogradMatrix μ (C p) (D p)
  have hpg : ∀ p, (fun x ↦
      pseudoGradient (fun i z p' ↦ quadraticNormalizedCost (A p') (q p') i z) x p) =
      fun x ↦ agentMatCLM (A p) x + q p := fun p ↦ funext fun x ↦
    pseudoGradient_quadraticNormalizedCost q
      (fun p' i ↦ agentBlock_quadraticPseudogradMatrix_diag_transpose μ (C p') (hD p') i) x p
  have hF_c1 : ∀ p, ContDiff ℝ 1
      (fun x ↦ pseudoGradient (fun i z p' ↦ quadraticNormalizedCost (A p') (q p') i z) x p) := by
    intro p; rw [hpg p]; exact (agentMatCLM (A p)).contDiff.add contDiff_const
  rw [isParametricMonotoneGame_iff_posSemidef_jacobianMatrix hF_c1]; intro p x
  rw [pseudoGradientJacobian_def, hpg p, agentJacobian_agentMatCLM_add_const]
  exact posSemidef_symmPart_quadraticPseudogradMatrix μ (C p) (D p)

/-- Unilateral convexity of `quadraticNormalizedCost` when `0 ≤ μ`. -/
theorem convexOn_quadraticNormalizedCost_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ)
    (C : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (q : AgentSpace n)
    (hD : IsBlockStrictlyUpperTriangular D) (i : Fin N) (x : AgentSpace n) :
    ConvexOn ℝ Set.univ (fun y ↦
      quadraticNormalizedCost (quadraticPseudogradMatrix μ C D) q i (agentUpdate x i y)) :=
  convexOn_agent_of_isParametricMonotoneGame hμ
    (isParametricMonotoneGame_quadraticNormalizedCost (m := 0) μ (fun _ ↦ C) (fun _ ↦ q)
      (fun _ ↦ hD)) i x 0 fun y ↦
    (hasGradientAt_quadraticNormalizedCost_agentUpdate q
      (agentBlock_quadraticPseudogradMatrix_diag_transpose μ C hD i) x y).differentiableAt

private def liftOtherVec (i : Fin N) (w : EuclideanSpace ℝ (OtherIdx n i)) : AgentSpace n :=
  insertAgent i 0 fun j ↦ WithLp.toLp 2 fun r ↦ w ⟨j, r⟩

private lemma liftOtherVec_otherVec (x : AgentSpace n) (i : Fin N) :
    liftOtherVec i (otherVec x i) = agentUpdate x i 0 := by
  apply WithLp.ofLp_injective 2; funext j
  rcases eq_or_ne j i with rfl | hne
  · simp [liftOtherVec]
  · apply WithLp.ofLp_injective 2; funext r; simp [liftOtherVec, hne]

/-- **Completeness of monotone quadratic parameterization (Lemma 4.4,
)**: any `C²` game at `p` with affine `μ`-monotone pseudogradient
`agentMatCLM A x + q` admits upper-triangular `C` and block strictly upper-triangular `D` with
`A = quadraticPseudogradMatrix μ C D`, symmetric/skew parts `Cᵀ * C + μ • 1` and `D - Dᵀ`, and
agent costs equal to `quadraticNormalizedCost A q i x + δ i (otherVec x i)`. -/
theorem lemma_quadratic_complete
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} {q : AgentSpace n} {μ : ℝ}
    (hJ : ∀ i : Fin N, ContDiff ℝ 2 (fun x ↦ J i x p))
    (haff : ∀ x : AgentSpace n, pseudoGradient J x p = agentMatCLM A x + q)
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (fun x ↦ pseudoGradient J x p)) :
    ∃ C D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ,
      C.IsUpperTriangular ∧ IsBlockStrictlyUpperTriangular D ∧
      A = quadraticPseudogradMatrix μ C D ∧
      (1 / 2 : ℝ) • (A + Aᵀ) = Cᵀ * C + μ • 1 ∧ (1 / 2 : ℝ) • (A - Aᵀ) = D - Dᵀ ∧
      ∃ δ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ,
        ∀ (i : Fin N) (x : AgentSpace n),
          J i x p = quadraticNormalizedCost A q i x + δ i (otherVec x i) := by
  have hjac : pseudoGradientJacobian J 0 p = A := by
    rw [pseudoGradientJacobian_def, show (fun y ↦ pseudoGradient J y p) =
        fun y ↦ agentMatCLM A y + q from funext haff, agentJacobian_agentMatCLM_add_const]
  have hdiag_symm : ∀ i : Fin N, (agentBlock A i i)ᵀ = agentBlock A i i := fun i ↦ by
    rw [← hjac]; exact agentBlock_pseudoGradientJacobian_diag_transpose hJ 0 i
  have hpsd : ((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef := by
    rw [← Matrix.forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef]; intro v
    let x : AgentSpace n := (agentFinEquiv n).symm v
    have hle := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hmono) x (mem_univ x) 0 (mem_univ 0)
    rw [haff x, haff 0, map_zero, zero_add, add_sub_cancel_right, sub_zero, inner_agentMatCLM,
      (agentFinEquiv n).apply_symm_apply, (agentFinEquiv n).symm.norm_map] at hle
    exact hle
  obtain ⟨C, hC_upper, _, hC_eq⟩ := hpsd.exists_isUpperTriangular_transpose_mul_self
  have hsymm_part : (1 / 2 : ℝ) • (A + Aᵀ) = Cᵀ * C + μ • 1 := eq_add_of_sub_eq hC_eq
  let D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ := matrixOfBlocks fun i j ↦
    if i < j then (1 / 2 : ℝ) • (agentBlock A i j - (agentBlock A j i)ᵀ) else 0
  have hD_strict : IsBlockStrictlyUpperTriangular D := fun i j hji ↦ by
    rw [agentBlock_matrixOfBlocks, ite_eq_right_iff.mpr fun hij ↦ absurd hij (not_lt.mpr hji)]
  have hskew_part : (1 / 2 : ℝ) • (A - Aᵀ) = D - Dᵀ := by
    rw [← matrixOfBlocks_agentBlock ((1 / 2 : ℝ) • (A - Aᵀ)),
      ← matrixOfBlocks_agentBlock (D - Dᵀ)]
    congr 1; funext i j
    rw [agentBlock_smul, agentBlock_sub, agentBlock_transpose, agentBlock_sub,
      agentBlock_transpose, agentBlock_matrixOfBlocks, agentBlock_matrixOfBlocks]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp [hdiag_symm i]
    · simp only [not_lt.mpr hji.le, ↓reduceIte, hji, zero_sub, Matrix.transpose_smul,
        Matrix.transpose_sub, Matrix.transpose_transpose]
      ext r c; simp; ring
  have hA_eq : A = quadraticPseudogradMatrix μ C D := by
    have hsplit : A = (1 / 2 : ℝ) • (A + Aᵀ) + (1 / 2 : ℝ) • (A - Aᵀ) := by ext r c; simp; ring
    rw [hsplit, hsymm_part, hskew_part, quadraticPseudogradMatrix_def]; ext r c; simp; ring
  let δ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ := fun i w ↦
    J i (liftOtherVec i w) p - quadraticNormalizedCost A q i (liftOtherVec i w)
  refine ⟨C, D, hC_upper, hD_strict, hA_eq, hsymm_part, hskew_part, δ, fun i x ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin (n i)) → ℝ := fun y ↦
    J i (agentUpdate x i y) p - quadraticNormalizedCost A q i (agentUpdate x i y)
  have hφ_fderiv : ∀ y : EuclideanSpace ℝ (Fin (n i)), HasFDerivAt φ 0 y := fun y ↦ by
    have hJ_diff : DifferentiableAt ℝ (fun w ↦ J i (agentUpdate x i w) p) y :=
      ((hJ i).differentiable (by norm_num) (agentUpdate x i y)).comp y
        (hasFDerivAt_agentUpdate x i y).differentiableAt
    have heq : gradient (fun w ↦ J i (agentUpdate x i w) p) y =
        (agentBlock A i i).toEuclideanLin y +
          (agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i := by
      have hpg := congrArg (fun v : AgentSpace n ↦ v i) (haff (agentUpdate x i y))
      simp only [pseudoGradient_apply, agentUpdate_apply_self, agentUpdate_agentUpdate_self,
        PiLp.add_apply, agentMatCLM_apply_split, otherVec_agentUpdate_self] at hpg
      exact hpg
    have hJ_grad : HasGradientAt (fun w ↦ J i (agentUpdate x i w) p)
        ((agentBlock A i i).toEuclideanLin y +
          (agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i) y :=
      heq ▸ hJ_diff.hasGradientAt
    have hsub := (hasGradientAt_iff_hasFDerivAt_innerSL.mp hJ_grad).sub
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_quadraticNormalizedCost_agentUpdate q (hdiag_symm i) x y))
    rw [sub_self] at hsub; exact hsub
  have hconst : φ (x i) = φ 0 := is_const_of_fderiv_eq_zero
    (fun y ↦ (hφ_fderiv y).differentiableAt) (fun y ↦ (hφ_fderiv y).fderiv) (x i) 0
  have h0 : φ 0 = δ i (otherVec x i) := by dsimp only [φ, δ]; rw [liftOtherVec_otherVec]
  have hxi : φ (x i) = J i x p - quadraticNormalizedCost A q i x := by
    dsimp only [φ]; rw [agentUpdate_self]
  linarith

end MonotoneQuadraticCompleteness

/-! ### 2. Zero-Gradient Best Response and Nonlinear Least-Squares (Section 5.1.1) -/

section ZeroGradientAndNLS

variable {N m K nTheta : ℕ} {n : Fin N → ℕ}

/-- Positive definiteness of diagonal blocks of `quadraticPseudogradMatrix μ C D` when `0 < μ`. -/
theorem posDef_agentBlock_quadraticPseudogradMatrix {μ : ℝ} (hμ : 0 < μ)
    (C : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {D : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (hD : IsBlockStrictlyUpperTriangular D) (i : Fin N) :
    (agentBlock (quadraticPseudogradMatrix μ C D) i i).PosDef := by
  have hsub : agentBlock (quadraticPseudogradMatrix μ C D) i i =
      (Cᵀ * C + μ • 1).submatrix (fun r ↦ finSigmaFinEquiv ⟨i, r⟩)
        (fun c ↦ finSigmaFinEquiv ⟨i, c⟩) := by
    rw [quadraticPseudogradMatrix_def, agentBlock_add, agentBlock_sub, agentBlock_add,
      agentBlock_transpose, hD i i le_rfl, Matrix.transpose_zero, sub_zero, add_zero,
      ← agentBlock_add]
    ext r c; simp [agentBlock_apply]
  have hCtC : (Cᵀ * C).PosSemidef := by
    rw [show Cᵀ * C = Cᴴ * C by simp]
    exact Matrix.posSemidef_conjTranspose_mul_self C
  have hmu1 : (μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)).PosDef := by
    rw [show μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) =
        Matrix.diagonal (fun _ ↦ μ) by
      ext r c; rcases eq_or_ne r c with rfl | hrc <;> [simp; simp [hrc]]]
    exact Matrix.PosDef.diagonal fun _ ↦ hμ
  rw [hsub]
  exact (Matrix.PosDef.posSemidef_add hCtC hmu1).submatrix fun r₁ r₂ h ↦
    eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2

/-- Any positive definite diagonal block `agentBlock A i i` is invertible (`IsUnit`). -/
theorem isUnit_agentBlock_of_posDef {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    {i : Fin N} (hpos : (agentBlock A i i).PosDef) : IsUnit (agentBlock A i i) := hpos.isUnit

private lemma inner_posDef_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : 0 < ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have hdot := hM.dotProduct_mulVec_pos (x := v.ofLp) fun h ↦ hv (WithLp.ofLp_injective 2 h)
  rw [star_trivial] at hdot
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact hdot

/-- Strict unilateral convexity of `quadraticNormalizedCost` under `(agentBlock A i i).PosDef`. -/
theorem strictConvexOn_quadraticNormalizedCost_of_posDef
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (q : AgentSpace n)
    {i : Fin N} (hpos : (agentBlock A i i).PosDef) (x : AgentSpace n) :
    StrictConvexOn ℝ Set.univ (fun y ↦ quadraticNormalizedCost A q i (agentUpdate x i y)) := by
  have hsymm : (agentBlock A i i).IsSymm := Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩
  have hdiff_pos : 0 < ⟪y₁ - y₂, (agentBlock A i i).toEuclideanLin (y₁ - y₂)⟫_ℝ :=
    inner_posDef_pos hpos (sub_ne_zero.mpr hne)
  have hsub := Matrix.inner_sub_toEuclideanLin_sub_of_isSymm hsymm y₁ y₂
  have hcomm := Matrix.inner_toEuclideanLin_comm_of_isSymm hsymm y₂ y₁
  dsimp only
  rw [quadraticNormalizedCost_agentUpdate_eq, quadraticNormalizedCost_agentUpdate_eq,
    quadraticNormalizedCost_agentUpdate_eq]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul, hcomm]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hprod : 0 < (1 / 2 : ℝ) * a * (1 - a) *
      ⟪y₁ - y₂, (agentBlock A i i).toEuclideanLin (y₁ - y₂)⟫_ℝ := by positivity
  nlinarith

/-- Closed-form affine best response `-A_{ii}⁻¹ (A_{i,-i} x_{-i} + q_i)`
(`\eqref{eq:zero-gradient}`). -/
def quadraticAffineBR (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (q : AgentSpace n)
    (i : Fin N) (x : AgentSpace n) : EuclideanSpace ℝ (Fin (n i)) :=
  -(agentBlock A i i)⁻¹.toEuclideanLin
    ((agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i)

theorem quadraticAffineBR_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : AgentSpace n) (i : Fin N) (x : AgentSpace n) :
    quadraticAffineBR A q i x = -(agentBlock A i i)⁻¹.toEuclideanLin
      ((agentOffDiagRow A i).toEuclideanLin (otherVec x i) + q i) := by rfl

/-- Zero-gradient best-response characterization (`\eqref{eq:zero-gradient}`). -/
theorem isAgentBestResponse_quadraticNormalizedCost_iff
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) {i : Fin N} {x : AgentSpace n}
    {p : EuclideanSpace ℝ (Fin m)} (hpos : (agentBlock (A p) i i).PosDef)
    {y : EuclideanSpace ℝ (Fin (n i))} :
    IsAgentBestResponse (fun j z p' ↦ quadraticNormalizedCost (A p') (q p') j z) i x p y ↔
      y = quadraticAffineBR (A p) (q p) i x := by
  have hsymm : (agentBlock (A p) i i)ᵀ = agentBlock (A p) i i :=
    Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  have hconv := (strictConvexOn_quadraticNormalizedCost_of_posDef (q p) hpos x).convexOn
  have hgrad := hasGradientAt_quadraticNormalizedCost_agentUpdate (q p) hsymm x y
  rw [isAgentBestResponse_iff_gradient_eq_zero hconv hgrad.differentiableAt, hgrad.gradient,
    add_assoc, quadraticAffineBR_def]
  have hdet : IsUnit (agentBlock (A p) i i).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
  · have hinv := congrArg (agentBlock (A p) i i)⁻¹.toEuclideanLin (eq_neg_of_add_eq_zero_left h0)
    rwa [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hdet, one_toEuclideanLin,
      map_neg] at hinv
  · rw [hy, map_neg, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hdet,
      one_toEuclideanLin, neg_add_cancel]

/-- Existence of best response for `quadraticNormalizedCost` under
`(agentBlock (A p) i i).PosDef`. -/
theorem exists_isAgentBestResponse_quadraticNormalizedCost
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) {i : Fin N} (x : AgentSpace n)
    {p : EuclideanSpace ℝ (Fin m)} (hpos : (agentBlock (A p) i i).PosDef) :
    ∃ y, IsAgentBestResponse (fun j z p' ↦ quadraticNormalizedCost (A p') (q p') j z) i x p y :=
  ⟨quadraticAffineBR (A p) (q p) i x,
    (isAgentBestResponse_quadraticNormalizedCost_iff q hpos).mpr rfl⟩

/-- `agentBestResponse` for `quadraticNormalizedCost` equals `quadraticAffineBR`. -/
theorem agentBestResponse_quadraticNormalizedCost
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) {i : Fin N} (x : AgentSpace n)
    {p : EuclideanSpace ℝ (Fin m)} (hpos : (agentBlock (A p) i i).PosDef)
    (hex : ∃ y,
      IsAgentBestResponse (fun j z p' ↦ quadraticNormalizedCost (A p') (q p') j z) i x p y) :
    agentBestResponse (fun j z p' ↦ quadraticNormalizedCost (A p') (q p') j z) i x p hex =
      quadraticAffineBR (A p) (q p) i x :=
  (isAgentBestResponse_quadraticNormalizedCost_iff q hpos).mp
    (agentBestResponse_spec (fun j z p' ↦ quadraticNormalizedCost (A p') (q p') j z) i x p hex)

/-- Single-level nonlinear least-squares objective (`\eqref{eq:nls-monotone}`). -/
def quadraticNLSLoss (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta))
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (ρ / 2) * ‖θ‖ ^ 2 + (1 / (K : ℝ)) * ∑ k : Fin K,
    ‖(agentBlock (A (p k)) (iSample k) (iSample k))⁻¹.toEuclideanLin
      ((agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin
        (otherVec (x k) (iSample k)) + q (p k) (iSample k)) + x k (iSample k)‖ ^ 2

theorem quadraticNLSLoss_def (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta))
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m)) :
    quadraticNLSLoss ρ θ A q iSample x p = (ρ / 2) * ‖θ‖ ^ 2 + (1 / (K : ℝ)) * ∑ k : Fin K,
      ‖(agentBlock (A (p k)) (iSample k) (iSample k))⁻¹.toEuclideanLin
        ((agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin
          (otherVec (x k) (iSample k)) + q (p k) (iSample k)) + x k (iSample k)‖ ^ 2 := by rfl

/-- **Exact equivalence of single-level NLS `\eqref{eq:nls-monotone}` and bilevel loss
`\eqref{eq:bilevel}`** for strongly monotone quadratic parameterizations (`0 < μ`). -/
theorem quadraticNLSLoss_eq_bilevel (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta))
    {μ : ℝ} (hμ : 0 < μ)
    (C : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {D : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (hD : ∀ p', IsBlockStrictlyUpperTriangular (D p'))
    (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K, ∃ y, IsAgentBestResponse
      (fun j z p' ↦ quadraticNormalizedCost
        (quadraticPseudogradMatrix μ (C p') (D p')) (q p') j z) (iSample k) (x k) (p k) y) :
    quadraticNLSLoss ρ θ (fun p' ↦ quadraticPseudogradMatrix μ (C p') (D p')) q iSample x p =
      (ρ / 2) * ‖θ‖ ^ 2 + inverseBRLoss
        (fun j z p' ↦ quadraticNormalizedCost
          (quadraticPseudogradMatrix μ (C p') (D p')) (q p') j z) iSample x p hex := by
  let A := fun p' ↦ quadraticPseudogradMatrix μ (C p') (D p')
  rw [quadraticNLSLoss_def, inverseBRLoss_def, one_div]; congr 1; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos := posDef_agentBlock_quadraticPseudogradMatrix hμ (C (p k)) (hD (p k)) (iSample k)
  rw [agentBestResponse_quadraticNormalizedCost q (x k) hpos (hex k), quadraticAffineBR_def]
  have hneg : -(agentBlock (A (p k)) (iSample k) (iSample k))⁻¹.toEuclideanLin
      ((agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin
        (otherVec (x k) (iSample k)) + q (p k) (iSample k)) - x k (iSample k) =
      -((agentBlock (A (p k)) (iSample k) (iSample k))⁻¹.toEuclideanLin
        ((agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin
          (otherVec (x k) (iSample k)) + q (p k) (iSample k)) + x k (iSample k)) := by abel
  rw [hneg, norm_neg]

end ZeroGradientAndNLS

/-! ### 3. Semidefinite Programming Formulation and Trace-Normalization Dichotomy (Section 5.1.2) -/

section SDPFormulation

variable {N m K : ℕ} {n : Fin N → ℕ}

/-- Constraint set of the monotone quadratic SDP (`\eqref{eq:sdp-monotone}`). -/
def IsSDPMonotoneFeasible (μ : ℝ) (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) : Prop :=
  ((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef ∧
    (∀ i : Fin N, agentBlock A i i = (agentBlock A i i)ᵀ) ∧ Matrix.trace A = (totalDim n : ℝ)

theorem isSDPMonotoneFeasible_def (μ : ℝ) (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    IsSDPMonotoneFeasible μ A = (((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef ∧
      (∀ i : Fin N, agentBlock A i i = (agentBlock A i i)ᵀ) ∧
      Matrix.trace A = (totalDim n : ℝ)) := by rfl

@[simp, grind =]
theorem isSDPMonotoneFeasible_iff {μ : ℝ} {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} :
    IsSDPMonotoneFeasible μ A ↔ ((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef ∧
      (∀ i : Fin N, agentBlock A i i = (agentBlock A i i)ᵀ) ∧
      Matrix.trace A = (totalDim n : ℝ) := Iff.rfl

/-- Objective of the convex SDP formulation (`\eqref{eq:sdp-monotone}`) with `θ = (A, q_0, q_1)`. -/
def sdpMonotoneObjective (ρ : ℝ) (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (ρ / 2) * (frobeniusNormSq A + ‖q0‖ ^ 2 + ∑ i : Fin N, frobeniusNormSq (q1 i)) +
    (1 / (K : ℝ)) * ∑ k : Fin K,
      ‖(agentOffDiagRow A (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
        q0 (iSample k) + (q1 (iSample k)).toEuclideanLin (p k) +
        (agentBlock A (iSample k) (iSample k)).toEuclideanLin (x k (iSample k))‖ ^ 2

theorem sdpMonotoneObjective_def (ρ : ℝ) (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m)) :
    sdpMonotoneObjective ρ A q0 q1 iSample x p =
      (ρ / 2) * (frobeniusNormSq A + ‖q0‖ ^ 2 + ∑ i : Fin N, frobeniusNormSq (q1 i)) +
        (1 / (K : ℝ)) * ∑ k : Fin K,
          ‖(agentOffDiagRow A (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
            q0 (iSample k) + (q1 (iSample k)).toEuclideanLin (p k) +
            (agentBlock A (iSample k) (iSample k)).toEuclideanLin (x k (iSample k))‖ ^ 2 := by rfl

/-- **Repaired scaled SDP constraint set** with `Matrix.trace A = τ`. -/
def IsSDPMonotoneFeasibleScaled (μ τ : ℝ)
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) : Prop :=
  ((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef ∧
    (∀ i : Fin N, agentBlock A i i = (agentBlock A i i)ᵀ) ∧ Matrix.trace A = τ

theorem isSDPMonotoneFeasibleScaled_def (μ τ : ℝ)
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    IsSDPMonotoneFeasibleScaled μ τ A = (((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef ∧
      (∀ i : Fin N, agentBlock A i i = (agentBlock A i i)ᵀ) ∧ Matrix.trace A = τ) := by rfl

@[simp, grind =]
theorem isSDPMonotoneFeasibleScaled_iff {μ τ : ℝ}
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} :
    IsSDPMonotoneFeasibleScaled μ τ A ↔ ((1 / 2 : ℝ) • (A + Aᵀ) - μ • 1).PosSemidef ∧
      (∀ i : Fin N, agentBlock A i i = (agentBlock A i i)ᵀ) ∧ Matrix.trace A = τ := Iff.rfl

/-- Convexity of the repaired SDP feasible set `IsSDPMonotoneFeasibleScaled μ τ`. -/
theorem convex_isSDPMonotoneFeasibleScaled (μ τ : ℝ) :
    Convex ℝ {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ |
      IsSDPMonotoneFeasibleScaled μ τ A} := by
  intro A₁ ⟨hpsd₁, hdiag₁, htr₁⟩ A₂ ⟨hpsd₂, hdiag₂, htr₂⟩ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hcomb : (1 / 2 : ℝ) • ((a • A₁ + b • A₂) + (a • A₁ + b • A₂)ᵀ) - μ • 1 =
        a • ((1 / 2 : ℝ) • (A₁ + A₁ᵀ) - μ • 1) + b • ((1 / 2 : ℝ) • (A₂ + A₂ᵀ) - μ • 1) := by
      subst hb'; ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul]; ring
    rw [hcomb]; exact (hpsd₁.smul ha).add (hpsd₂.smul hb)
  · intro i
    rw [agentBlock_add, agentBlock_smul, agentBlock_smul, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, ← hdiag₁ i, ← hdiag₂ i]
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr₁, htr₂]
    subst hb'; simp only [smul_eq_mul]; ring

/-- The SDP constraint set `{A | IsSDPMonotoneFeasible μ A}` is convex. -/
theorem convex_isSDPMonotoneFeasible (μ : ℝ) :
    Convex ℝ {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ | IsSDPMonotoneFeasible μ A} :=
  convex_isSDPMonotoneFeasibleScaled μ (totalDim n : ℝ)

/-- Any SDP-feasible `A` defines a `μ`-monotone quadratic game for any `q`. -/
theorem isParametricMonotoneGame_of_isSDPMonotoneFeasible {μ : ℝ}
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (hA : IsSDPMonotoneFeasible μ A)
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) :
    IsParametricMonotoneGame μ (fun i x p ↦ quadraticNormalizedCost A (q p) i x) := by
  have hpg : ∀ p, (fun x ↦
      pseudoGradient (fun i z p' ↦ quadraticNormalizedCost A (q p') i z) x p) =
      fun x ↦ agentMatCLM A x + q p := fun p ↦ funext fun x ↦
    pseudoGradient_quadraticNormalizedCost q (fun _ i ↦ (hA.2.1 i).symm) x p
  have hF_c1 : ∀ p, ContDiff ℝ 1
      (fun x ↦ pseudoGradient (fun i z p' ↦ quadraticNormalizedCost A (q p') i z) x p) := by
    intro p; rw [hpg p]; exact (agentMatCLM A).contDiff.add contDiff_const
  rw [isParametricMonotoneGame_iff_posSemidef_jacobianMatrix hF_c1]; intro p x
  rw [pseudoGradientJacobian_def, hpg p, agentJacobian_agentMatCLM_add_const]; exact hA.1

/-- **Sharp scaled SDP feasibility criterion**: `{A | IsSDPMonotoneFeasibleScaled μ τ A}` is
nonempty for `0 < totalDim n` if and only if `μ * totalDim n ≤ τ`. -/
theorem nonempty_isSDPMonotoneFeasibleScaled_iff (hd : 0 < totalDim n) (μ τ : ℝ) :
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ |
      IsSDPMonotoneFeasibleScaled μ τ A}.Nonempty ↔ μ * (totalDim n : ℝ) ≤ τ := by
  have hd_pos : (0 : ℝ) < (totalDim n : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · rintro ⟨A, hpsd, _, htr⟩
    have hdiag : ∀ r : Fin (totalDim n), μ ≤ A r r := fun r ↦ by
      have hnn := hpsd.diag_nonneg (i := r)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.one_apply_eq, smul_eq_mul] at hnn; linarith
    have hsum : (totalDim n : ℝ) * μ ≤ Matrix.trace A :=
      calc (totalDim n : ℝ) * μ = ∑ _r : Fin (totalDim n), μ := by simp
        _ ≤ ∑ r : Fin (totalDim n), A r r := Finset.sum_le_sum fun r _ ↦ hdiag r
    rw [htr] at hsum; linarith
  · intro hτ
    refine ⟨(τ / (totalDim n : ℝ)) • 1, ?_, fun i ↦ by simp, ?_⟩
    · have hid : (1 / 2 : ℝ) • (((τ / (totalDim n : ℝ)) •
          (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)) +
          ((τ / (totalDim n : ℝ)) • 1)ᵀ) - μ • 1 = (τ / (totalDim n : ℝ) - μ) • 1 := by
        ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_smul, Matrix.transpose_one, smul_eq_mul]; ring
      rw [hid]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr ((le_div_iff₀ hd_pos).mpr hτ))
    · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hd_pos.ne']

/-- **Trace-normalization feasibility dichotomy (Erratum 2)**: when `0 < totalDim n`,
`{A | IsSDPMonotoneFeasible μ A}` is nonempty if and only if `μ ≤ 1`. -/
theorem nonempty_isSDPMonotoneFeasible_iff (hd : 0 < totalDim n) (μ : ℝ) :
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ |
      IsSDPMonotoneFeasible μ A}.Nonempty ↔ μ ≤ 1 := by
  have hd_pos : (0 : ℝ) < (totalDim n : ℝ) := Nat.cast_pos.mpr hd
  exact (nonempty_isSDPMonotoneFeasibleScaled_iff hd μ (totalDim n : ℝ)).trans
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- **Erratum 2 counterexample**: on `N = 2, n = ![1, 1]` with `μ = 2`, no matrix `A` satisfies
`IsSDPMonotoneFeasible 2 A`. -/
theorem not_exists_isSDPMonotoneFeasible_fin2_mu_two :
    ¬ ∃ A : Matrix (Fin (totalDim ![1, 1])) (Fin (totalDim ![1, 1])) ℝ,
      IsSDPMonotoneFeasible 2 A := fun ⟨A, hA⟩ ↦ by
  have hle : (2 : ℝ) ≤ 1 :=
    (nonempty_isSDPMonotoneFeasible_iff (by decide : 0 < totalDim (![1, 1] : Fin 2 → ℕ)) 2).mp
      ⟨A, hA⟩
  norm_num at hle

/-- Setting `τ = max (totalDim n) (μ * totalDim n + 1)` yields a nonzero feasible `A` for all
`μ`. -/
theorem exists_isSDPMonotoneFeasibleScaled_max (hd : 0 < totalDim n) (μ : ℝ) :
    let τ := max (totalDim n : ℝ) (μ * (totalDim n : ℝ) + 1)
    ∃ A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ,
      IsSDPMonotoneFeasibleScaled μ τ A ∧ A ≠ 0 := by
  intro τ
  have hd_pos : (0 : ℝ) < (totalDim n : ℝ) := Nat.cast_pos.mpr hd
  have hτ_pos : 0 < τ := lt_of_lt_of_le hd_pos (le_max_left _ _)
  obtain ⟨A, hA⟩ := (nonempty_isSDPMonotoneFeasibleScaled_iff hd μ τ).mpr
    ((by linarith : μ * (totalDim n : ℝ) ≤ μ * (totalDim n : ℝ) + 1).trans (le_max_right _ _))
  refine ⟨A, hA, fun hzero ↦ ?_⟩
  have htr := hA.2.2; rw [hzero, Matrix.trace_zero] at htr; linarith

end SDPFormulation

/-! ### 4. Two-Stage LS + SDP Cascade and Erratum 3 (Section 5.1.3) -/

section TwoStageCascade

variable {N m K : ℕ} {n : Fin N → ℕ}

/-- Sample-averaged Stage-1 linear least-squares objective (`\eqref{eq:ls}`). -/
def stage1TotalLSLoss (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m))
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    ‖(P (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
      f0 (iSample k) + (f1 (iSample k)).toEuclideanLin (p k) - x k (iSample k)‖ ^ 2

theorem stage1TotalLSLoss_def (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m))
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) :
    stage1TotalLSLoss iSample x p P f0 f1 = (1 / (K : ℝ)) * ∑ k : Fin K,
      ‖(P (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
        f0 (iSample k) + (f1 (iSample k)).toEuclideanLin (p k) - x k (iSample k)‖ ^ 2 := by rfl

/-- Per-agent least-squares sum over `{k | iSample k = i}` in `\eqref{eq:ls}`. -/
def stage1AgentSumLoss (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m)) (i : Fin N)
    (Pi : Matrix (Fin (n i)) (OtherIdx n i) ℝ) (f0i : EuclideanSpace ℝ (Fin (n i)))
    (f1i : Matrix (Fin (n i)) (Fin m) ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ iSample k = i),
    ‖Pi.toEuclideanLin (otherVec (x k) i) + f0i + f1i.toEuclideanLin (p k) - x k i‖ ^ 2

theorem stage1AgentSumLoss_def (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m)) (i : Fin N)
    (Pi : Matrix (Fin (n i)) (OtherIdx n i) ℝ) (f0i : EuclideanSpace ℝ (Fin (n i)))
    (f1i : Matrix (Fin (n i)) (Fin m) ℝ) :
    stage1AgentSumLoss iSample x p i Pi f0i f1i = ∑ k ∈ Finset.univ.filter (fun k ↦ iSample k = i),
      ‖Pi.toEuclideanLin (otherVec (x k) i) + f0i + f1i.toEuclideanLin (p k) - x k i‖ ^ 2 := by rfl

/-- **Exact agent decoupling of Stage 1 (`\eqref{eq:ls}`)** across `(P i, f0 i, f1 i)`. -/
theorem stage1TotalLSLoss_eq_sum_agents (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n)
    (p : Fin K → EuclideanSpace ℝ (Fin m))
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) :
    stage1TotalLSLoss iSample x p P f0 f1 =
      (1 / (K : ℝ)) * ∑ i : Fin N, stage1AgentSumLoss iSample x p i (P i) (f0 i) (f1 i) := by
  rw [stage1TotalLSLoss_def]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := iSample) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stage1AgentSumLoss_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hik : iSample k = i := (Finset.mem_filter.mp hk).2; subst hik; rfl

/-- Stage-1 feedback gain `P_i = -A_{ii}⁻¹ A_{i,-i}` (`(16)`). -/
def stage1RepairedP (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N) :
    Matrix (Fin (n i)) (OtherIdx n i) ℝ := -(agentBlock A i i)⁻¹ * agentOffDiagRow A i

theorem stage1RepairedP_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N) :
    stage1RepairedP A i = -(agentBlock A i i)⁻¹ * agentOffDiagRow A i := by rfl

/-- Stage-1 constant intercept `f_{i0} = -A_{ii}⁻¹ q_{0i}` (`(16)`). -/
def stage1RepairedF0 (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (i : Fin N) : EuclideanSpace ℝ (Fin (n i)) :=
  -(agentBlock A i i)⁻¹.toEuclideanLin (q0 i)

theorem stage1RepairedF0_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (i : Fin N) :
    stage1RepairedF0 A q0 i = -(agentBlock A i i)⁻¹.toEuclideanLin (q0 i) := by rfl

/-- Repaired Stage-1 parameter gain `f_{i1} = -A_{ii}⁻¹ q_{1i} ∈ ℝ^{n_i × m}`. -/
def stage1RepairedF1 (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) (i : Fin N) : Matrix (Fin (n i)) (Fin m) ℝ :=
  -(agentBlock A i i)⁻¹ * q1 i

theorem stage1RepairedF1_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) (i : Fin N) :
    stage1RepairedF1 A q1 i = -(agentBlock A i i)⁻¹ * q1 i := by rfl

/-- **Linear reconstruction equations (`\eqref{eq:A-reconstruction}`)** under `IsUnit A_{ii}`. -/
theorem stage1Repaired_reconstruction {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    {i : Fin N} (hunit : IsUnit (agentBlock A i i)) :
    agentBlock A i i * stage1RepairedP A i = -agentOffDiagRow A i ∧
      (agentBlock A i i).toEuclideanLin (stage1RepairedF0 A q0 i) = -q0 i ∧
      agentBlock A i i * stage1RepairedF1 A q1 i = -q1 i := by
  have hdet : IsUnit (agentBlock A i i).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨?_, ?_, ?_⟩
  · rw [stage1RepairedP_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  · rw [stage1RepairedF0_def, map_neg, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ hdet, one_toEuclideanLin]
  · rw [stage1RepairedF1_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Repaired Stage-1 predictor equals `quadraticAffineBR A (q_0 + q_1 p) i x`. -/
theorem stage1Repaired_predict_eq_quadraticAffineBR
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (q0 : AgentSpace n)
    (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    (stage1RepairedP A i).toEuclideanLin (otherVec x i) +
      stage1RepairedF0 A q0 i + (stage1RepairedF1 A q1 i).toEuclideanLin p =
      quadraticAffineBR A (WithLp.toLp 2 fun j ↦ q0 j + (q1 j).toEuclideanLin p) i x := by
  rw [stage1RepairedP_def, stage1RepairedF0_def, stage1RepairedF1_def, quadraticAffineBR_def]
  simp only [Matrix.neg_mul, map_neg, LinearMap.neg_apply, Matrix.mul_toEuclideanLin_apply,
    map_add]; abel

/-- Under `(agentBlock A (iSample k) (iSample k)).PosDef`, `stage1TotalLSLoss` at the repaired
substitution equals `inverseBRLoss`. -/
theorem stage1TotalLSLoss_repaired_eq_inverseBRLoss
    {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (q0 : AgentSpace n)
    (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hpos : ∀ k : Fin K, (agentBlock A (iSample k) (iSample k)).PosDef)
    (hex : ∀ k : Fin K, ∃ y, IsAgentBestResponse
      (fun j z p' ↦ quadraticNormalizedCost A
        (WithLp.toLp 2 fun l ↦ q0 l + (q1 l).toEuclideanLin p') j z)
      (iSample k) (x k) (p k) y) :
    stage1TotalLSLoss iSample x p (stage1RepairedP A)
      (stage1RepairedF0 A q0) (stage1RepairedF1 A q1) =
      inverseBRLoss (fun j z p' ↦ quadraticNormalizedCost A
        (WithLp.toLp 2 fun l ↦ q0 l + (q1 l).toEuclideanLin p') j z) iSample x p hex := by
  rw [stage1TotalLSLoss_def, inverseBRLoss_def, one_div]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stage1Repaired_predict_eq_quadraticAffineBR,
    agentBestResponse_quadraticNormalizedCost (A := fun _ ↦ A)
      (fun p' ↦ WithLp.toLp 2 fun l ↦ q0 l + (q1 l).toEuclideanLin p') (x k) (hpos k) (hex k)]

/-- **Erratum 3 counterexample**: on `N = 2, n = ![1, 1], m = 1` with `A = 1`, `q0 = 0`, and
`q1 i = 1`, `f1Literal i = -A_{ii}⁻¹ q_{0i}` in `(16)` violates `(18)` and the best response. -/
theorem erratum_stage1_literal_f1_counterexample :
    let n : Fin 2 → ℕ := ![1, 1]
    let A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ := 1
    let q0 : AgentSpace n := 0
    let q1 : (i : Fin 2) → Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let f1Literal : (i : Fin 2) → EuclideanSpace ℝ (Fin (n i)) :=
      fun i ↦ -(agentBlock A i i)⁻¹.toEuclideanLin (q0 i)
    let p : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let x : AgentSpace n := 0
    IsSDPMonotoneFeasible 1 A ∧ (∀ i : Fin 2, (agentBlock A i i).PosDef) ∧
      (agentBlock A 0 0).toEuclideanLin (f1Literal 0) ≠ -(q1 0).toEuclideanLin p ∧
      (stage1RepairedP A 0).toEuclideanLin (otherVec x 0) +
        stage1RepairedF0 A q0 0 + (p 0) • f1Literal 0 ≠
        quadraticAffineBR A (WithLp.toLp 2 fun i ↦ q0 i + (q1 i).toEuclideanLin p) 0 x := by
  dsimp only
  let i0 : Fin (![1, 1] 0) := ⟨0, by decide⟩
  have hfeas : IsSDPMonotoneFeasible 1
      (1 : Matrix (Fin (totalDim ![1, 1])) (Fin (totalDim ![1, 1])) ℝ) := by
    refine ⟨?_, fun i ↦ by simp, by simp [Matrix.trace_one]⟩
    have hid : (1 / 2 : ℝ) •
        ((1 : Matrix (Fin (totalDim ![1, 1])) (Fin (totalDim ![1, 1])) ℝ) + 1ᵀ) -
        (1 : ℝ) • 1 = 0 := by ext r c; simp; ring
    rw [hid]; exact Matrix.PosSemidef.zero
  have hpos : ∀ i : Fin 2,
      (agentBlock (1 : Matrix (Fin (totalDim ![1, 1])) (Fin (totalDim ![1, 1])) ℝ) i i).PosDef :=
    fun i ↦ by rw [agentBlock_one_self]; exact Matrix.PosDef.one
  have hq1_p : ((Matrix.of fun (_ : Fin (![1, 1] 0)) (_ : Fin 1) ↦ (1 : ℝ)).toEuclideanLin
      (!₂[1] : EuclideanSpace ℝ (Fin 1))) i0 = 1 := by
    change ((Matrix.of fun (_ : Fin (![1, 1] 0)) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ (!₂[1]).ofLp) i0 = 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    exact one_mul 1
  have hx_other : otherVec (0 : AgentSpace ![1, 1]) 0 = 0 := by
    apply WithLp.ofLp_injective 2; funext idx; simp
  have hinv1 : (1 : Matrix (Fin (![1, 1] 0)) (Fin (![1, 1] 0)) ℝ)⁻¹ = 1 := inv_one
  refine ⟨hfeas, hpos, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin (![1, 1] 0)) ↦ v i0) heq
    simp only [agentBlock_one_self, PiLp.zero_apply, map_zero, neg_zero, hinv1] at hval
    change (0 : ℝ) = -(((Matrix.of fun (_ : Fin (![1, 1] 0)) (_ : Fin 1) ↦ (1 : ℝ)).toEuclideanLin
      (!₂[1] : EuclideanSpace ℝ (Fin 1))) i0) at hval
    rw [hq1_p] at hval; norm_num at hval
  · intro heq
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin (![1, 1] 0)) ↦ v i0) heq
    rw [quadraticAffineBR_def] at hval
    simp only [hx_other, stage1RepairedF0_def, PiLp.zero_apply, map_zero, neg_zero, smul_zero,
      add_zero, zero_add, agentBlock_one_self, hinv1, one_toEuclideanLin] at hval
    change (0 : ℝ) = -(((Matrix.of fun (_ : Fin (![1, 1] 0)) (_ : Fin 1) ↦ (1 : ℝ)).toEuclideanLin
      (!₂[1] : EuclideanSpace ℝ (Fin 1))) i0) at hval
    rw [hq1_p] at hval; norm_num at hval

/-- Stage-2 sample-count-independent Frobenius objective (`\eqref{eq:two-stage}`). -/
def stage2FrobeniusObjective (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin N, (frobeniusNormSq (agentBlock A i i * P i + agentOffDiagRow A i) +
    ‖(agentBlock A i i).toEuclideanLin (f0 i) + q0 i‖ ^ 2 +
    frobeniusNormSq (agentBlock A i i * f1 i + q1 i))

theorem stage2FrobeniusObjective_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) :
    stage2FrobeniusObjective A q0 q1 P f0 f1 =
      ∑ i : Fin N, (frobeniusNormSq (agentBlock A i i * P i + agentOffDiagRow A i) +
        ‖(agentBlock A i i).toEuclideanLin (f0 i) + q0 i‖ ^ 2 +
        frobeniusNormSq (agentBlock A i i * f1 i + q1 i)) := by rfl

private lemma frobeniusNormSq_fromCols {R C₁ C₂ : Type*} [Fintype R] [Fintype C₁] [Fintype C₂]
    (M₁ : Matrix R C₁ ℝ) (M₂ : Matrix R C₂ ℝ) :
    frobeniusNormSq (Matrix.fromCols M₁ M₂) = frobeniusNormSq M₁ + frobeniusNormSq M₂ := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ Fintype.sum_sum_type _

/-- Exact equivalence between `stage2FrobeniusObjective` and the block-concatenated Frobenius norm
`∑ i, ‖A_{ii} [P_i  f_{i0}  f_{i1}] + [A_{i,-i}  q_{i0}  q_{i1}]‖_F^2` (`\eqref{eq:two-stage}`). -/
theorem stage2FrobeniusObjective_eq_blockMatrix
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) :
    stage2FrobeniusObjective A q0 q1 P f0 f1 = ∑ i : Fin N, frobeniusNormSq
      (agentBlock A i i *
        Matrix.fromCols (Matrix.fromCols (P i) (Matrix.replicateCol Unit (f0 i).ofLp)) (f1 i) +
        Matrix.fromCols
          (Matrix.fromCols (agentOffDiagRow A i) (Matrix.replicateCol Unit (q0 i).ofLp))
          (q1 i)) := by
  rw [stage2FrobeniusObjective_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomb : agentBlock A i i *
      Matrix.fromCols (Matrix.fromCols (P i) (Matrix.replicateCol Unit (f0 i).ofLp)) (f1 i) +
      Matrix.fromCols
        (Matrix.fromCols (agentOffDiagRow A i) (Matrix.replicateCol Unit (q0 i).ofLp))
        (q1 i) =
      Matrix.fromCols
        (Matrix.fromCols (agentBlock A i i * P i + agentOffDiagRow A i)
          (agentBlock A i i * Matrix.replicateCol Unit (f0 i).ofLp +
            Matrix.replicateCol Unit (q0 i).ofLp))
        (agentBlock A i i * f1 i + q1 i) := by
    ext r c; rcases c with (c | c) | c <;> simp [Matrix.mul_apply]
  rw [hcomb, frobeniusNormSq_fromCols, frobeniusNormSq_fromCols]
  congr 1; congr 1
  rw [EuclideanSpace.real_norm_sq_eq, frobeniusNormSq_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_unique, ← Matrix.replicateCol_mulVec]
  change ((agentBlock A i i *ᵥ (f0 i).ofLp) r + (q0 i).ofLp r) ^ 2 = _
  simp

/-- Nonnegativity of `stage2FrobeniusObjective`. -/
theorem stage2FrobeniusObjective_nonneg (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) :
    0 ≤ stage2FrobeniusObjective A q0 q1 P f0 f1 := by
  rw [stage2FrobeniusObjective_def]
  exact Finset.sum_nonneg fun i _ ↦
    add_nonneg (add_nonneg (frobeniusNormSq_nonneg _) (sq_nonneg _)) (frobeniusNormSq_nonneg _)

/-- `stage2FrobeniusObjective` vanishes iff `\eqref{eq:A-reconstruction}` holds for all `i`. -/
theorem stage2FrobeniusObjective_eq_zero_iff (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q0 : AgentSpace n) (q1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ)
    (P : (i : Fin N) → Matrix (Fin (n i)) (OtherIdx n i) ℝ)
    (f0 : (i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    (f1 : (i : Fin N) → Matrix (Fin (n i)) (Fin m) ℝ) :
    stage2FrobeniusObjective A q0 q1 P f0 f1 = 0 ↔ ∀ i : Fin N,
      agentBlock A i i * P i = -agentOffDiagRow A i ∧
      (agentBlock A i i).toEuclideanLin (f0 i) = -q0 i ∧
      agentBlock A i i * f1 i = -q1 i := by
  rw [stage2FrobeniusObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    add_nonneg (add_nonneg (frobeniusNormSq_nonneg _) (sq_nonneg _)) (frobeniusNormSq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have hnn1 := frobeniusNormSq_nonneg (agentBlock A i i * P i + agentOffDiagRow A i)
    have hnn2 := sq_nonneg ‖(agentBlock A i i).toEuclideanLin (f0 i) + q0 i‖
    have hnn3 := frobeniusNormSq_nonneg (agentBlock A i i * f1 i + q1 i)
    exact ⟨eq_neg_of_add_eq_zero_left ((frobeniusNormSq_eq_zero_iff _).mp (by linarith)),
      eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      eq_neg_of_add_eq_zero_left ((frobeniusNormSq_eq_zero_iff _).mp (by linarith))⟩
  · rcases h i with ⟨hP, hf0, hf1⟩
    rw [hP, neg_add_cancel, frobeniusNormSq_def, hf0, neg_add_cancel, norm_zero,
      hf1, neg_add_cancel, frobeniusNormSq_def]; simp

end TwoStageCascade

/-! ### 5. Extensions: Non-Quadratic Residual NLS and Shared Polyhedral GNEP (Section 5.1.4) -/

section NonQuadraticAndPolyhedralExtensions

variable {N m mConstr K nTheta : ℕ} {n : Fin N → ℕ}

/-- First-order residual NLS loss for non-quadratic monotone games
(`\eqref{eq:nls-nonquadratic}`). -/
def nonquadraticResidualNLSLoss (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta))
    (Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (ρ / 2) * ‖θ‖ ^ 2 + (1 / (K : ℝ)) * ∑ k : Fin K,
    ‖gradient (fun y ↦ Ψ (agentUpdate (x k) (iSample k) y) (p k)) (x k (iSample k)) +
      (agentBlock (A (p k)) (iSample k) (iSample k)).toEuclideanLin (x k (iSample k)) +
      (agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
      q (p k) (iSample k)‖ ^ 2 +
    (1 / (K : ℝ)) * ∑ k : Fin K, (Matrix.trace (A (p k)) - (totalDim n : ℝ)) ^ 2

theorem nonquadraticResidualNLSLoss_def (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta))
    (Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m)) :
    nonquadraticResidualNLSLoss ρ θ Ψ A q iSample x p =
      (ρ / 2) * ‖θ‖ ^ 2 + (1 / (K : ℝ)) * ∑ k : Fin K,
        ‖gradient (fun y ↦ Ψ (agentUpdate (x k) (iSample k) y) (p k)) (x k (iSample k)) +
          (agentBlock (A (p k)) (iSample k) (iSample k)).toEuclideanLin (x k (iSample k)) +
          (agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
          q (p k) (iSample k)‖ ^ 2 +
        (1 / (K : ℝ)) * ∑ k : Fin K, (Matrix.trace (A (p k)) - (totalDim n : ℝ)) ^ 2 := by rfl

/-- Nonnegativity of `nonquadraticResidualNLSLoss` when `0 ≤ ρ`. -/
theorem nonquadraticResidualNLSLoss_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : EuclideanSpace ℝ (Fin nTheta)) (Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n) (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ nonquadraticResidualNLSLoss ρ θ Ψ A q iSample x p := by
  rw [nonquadraticResidualNLSLoss_def]; positivity

/-- Vanishing of `nonquadraticResidualNLSLoss` under `ρ = 0`, `trace (A (p k)) = totalDim n`, and
first-order zero-gradient optimality. -/
theorem nonquadraticResidualNLSLoss_eq_zero_of_zero_gradient (θ : EuclideanSpace ℝ (Fin nTheta))
    {Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → AgentSpace n} (iSample : Fin K → Fin N)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (htr : ∀ k : Fin K, Matrix.trace (A (p k)) = (totalDim n : ℝ))
    (hgrad : ∀ k : Fin K,
      gradient (fun y ↦ Ψ (agentUpdate (x k) (iSample k) y) (p k)) (x k (iSample k)) +
        (agentBlock (A (p k)) (iSample k) (iSample k)).toEuclideanLin (x k (iSample k)) +
        (agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
        q (p k) (iSample k) = 0) :
    nonquadraticResidualNLSLoss 0 θ Ψ A q iSample x p = 0 := by
  rw [nonquadraticResidualNLSLoss_def]
  have hs1 : ∑ k : Fin K,
      ‖gradient (fun y ↦ Ψ (agentUpdate (x k) (iSample k) y) (p k)) (x k (iSample k)) +
        (agentBlock (A (p k)) (iSample k) (iSample k)).toEuclideanLin (x k (iSample k)) +
        (agentOffDiagRow (A (p k)) (iSample k)).toEuclideanLin (otherVec (x k) (iSample k)) +
        q (p k) (iSample k)‖ ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hgrad k]; simp
  have hs2 : ∑ k : Fin K, (Matrix.trace (A (p k)) - (totalDim n : ℝ)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [htr k]; simp
  rw [hs1, hs2]; ring

/-- Shared polyhedral decision set `\mathcal{X} = \{x : A_x x ≤ b_x\}` (`(21)`). -/
def polyhedralSharedSet (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) : Set (AgentSpace n) :=
  {x : AgentSpace n | ∀ r : Fin mConstr, (Ax.toEuclideanLin (agentFinEquiv n x)) r ≤ bx r}

theorem polyhedralSharedSet_def (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) : polyhedralSharedSet Ax bx =
      {x : AgentSpace n | ∀ r : Fin mConstr, (Ax.toEuclideanLin (agentFinEquiv n x)) r ≤ bx r} :=
  by rfl

@[simp, grind =]
theorem mem_polyhedralSharedSet_iff {Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ}
    {bx : EuclideanSpace ℝ (Fin mConstr)} {x : AgentSpace n} :
    x ∈ polyhedralSharedSet Ax bx ↔
      ∀ r : Fin mConstr, (Ax.toEuclideanLin (agentFinEquiv n x)) r ≤ bx r := Iff.rfl

/-- `polyhedralSharedSet Ax bx` is closed. -/
theorem isClosed_polyhedralSharedSet (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) : IsClosed (polyhedralSharedSet Ax bx) := by
  have heq : polyhedralSharedSet Ax bx =
      ⋂ r : Fin mConstr, {x : AgentSpace n | (Ax.toEuclideanLin (agentFinEquiv n x)) r ≤ bx r} := by
    ext x; simp
  rw [heq]; refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin mConstr ↦ ℝ) r).comp
    Ax.toEuclideanLin.continuous_of_finiteDimensional).comp (agentFinEquiv n).continuous

/-- `polyhedralSharedSet Ax bx` is convex. -/
theorem convex_polyhedralSharedSet (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) : Convex ℝ (polyhedralSharedSet Ax bx) := by
  intro x hx y hy a b ha hb hab r
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * (Ax.toEuclideanLin (agentFinEquiv n x)) r +
        b * (Ax.toEuclideanLin (agentFinEquiv n y)) r
      ≤ a * bx r + b * bx r :=
        add_le_add (mul_le_mul_of_nonneg_left (hx r) ha) (mul_le_mul_of_nonneg_left (hy r) hb)
    _ = (a + b) * bx r := by ring
    _ = bx r := by rw [hab, one_mul]

/-- Unilateral polyhedral slice `{y | agentUpdate x i y ∈ polyhedralSharedSet Ax bx}`
(`\eqref{eq:inner-qp}`). -/
def polyhedralAgentSlice (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) (x : AgentSpace n) (i : Fin N) :
    Set (EuclideanSpace ℝ (Fin (n i))) :=
  {y : EuclideanSpace ℝ (Fin (n i)) | agentUpdate x i y ∈ polyhedralSharedSet Ax bx}

theorem polyhedralAgentSlice_def (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) (x : AgentSpace n) (i : Fin N) :
    polyhedralAgentSlice Ax bx x i =
      {y : EuclideanSpace ℝ (Fin (n i)) | agentUpdate x i y ∈ polyhedralSharedSet Ax bx} := by rfl

@[simp, grind =]
theorem mem_polyhedralAgentSlice_iff {Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ}
    {bx : EuclideanSpace ℝ (Fin mConstr)} {x : AgentSpace n} {i : Fin N}
    {y : EuclideanSpace ℝ (Fin (n i))} :
    y ∈ polyhedralAgentSlice Ax bx x i ↔ agentUpdate x i y ∈ polyhedralSharedSet Ax bx := Iff.rfl

/-- `polyhedralAgentSlice Ax bx x i` is closed. -/
theorem isClosed_polyhedralAgentSlice (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) (x : AgentSpace n) (i : Fin N) :
    IsClosed (polyhedralAgentSlice Ax bx x i) :=
  (isClosed_polyhedralSharedSet Ax bx).preimage
    (continuous_iff_continuousAt.mpr fun y ↦ (hasFDerivAt_agentUpdate x i y).continuousAt)

/-- `polyhedralAgentSlice Ax bx x i` is convex. -/
theorem convex_polyhedralAgentSlice (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ)
    (bx : EuclideanSpace ℝ (Fin mConstr)) (x : AgentSpace n) (i : Fin N) :
    Convex ℝ (polyhedralAgentSlice Ax bx x i) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hcomb : agentUpdate x i (a • y₁ + b • y₂) =
      a • agentUpdate x i y₁ + b • agentUpdate x i y₂ := by
    apply WithLp.ofLp_injective 2; funext j
    rcases eq_or_ne j i with rfl | hne
    · simp [PiLp.add_apply, PiLp.smul_apply]
    · simp only [agentUpdate_apply_ne _ hne, PiLp.add_apply, PiLp.smul_apply]
      rw [← add_smul, hab, one_smul]
  rw [mem_polyhedralAgentSlice_iff, hcomb]
  exact convex_polyhedralSharedSet Ax bx hy₁ hy₂ ha hb hab

/-- Constrained unilateral best response (`\eqref{eq:inner-qp}`). -/
def IsConstrainedAgentBestResponse
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (n i))) : Prop :=
  y ∈ polyhedralAgentSlice Ax bx x i ∧
    ∀ z ∈ polyhedralAgentSlice Ax bx x i, J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p

theorem isConstrainedAgentBestResponse_def
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (n i))) :
    IsConstrainedAgentBestResponse J Ax bx i x p y = (y ∈ polyhedralAgentSlice Ax bx x i ∧
      ∀ z ∈ polyhedralAgentSlice Ax bx x i,
        J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p) := by rfl

@[simp, grind =]
theorem isConstrainedAgentBestResponse_iff
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ} {bx : EuclideanSpace ℝ (Fin mConstr)}
    {i : Fin N} {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin (n i))} :
    IsConstrainedAgentBestResponse J Ax bx i x p y ↔ y ∈ polyhedralAgentSlice Ax bx x i ∧
      ∀ z ∈ polyhedralAgentSlice Ax bx x i,
        J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p := Iff.rfl

/-- **Unique existence of the inner constrained best response (`\eqref{eq:inner-qp}`)** when
`0 < μ` and the polyhedral slice is nonempty. -/
theorem existsUnique_isConstrainedAgentBestResponse
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hmono : IsParametricMonotoneGame μ J)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hdiff : Differentiable ℝ (fun y ↦ J i (agentUpdate x i y) p))
    (hne : (polyhedralAgentSlice Ax bx x i).Nonempty) :
    ∃! y : EuclideanSpace ℝ (Fin (n i)), IsConstrainedAgentBestResponse J Ax bx i x p y := by
  let f : EuclideanSpace ℝ (Fin (n i)) → ℝ := fun y ↦ J i (agentUpdate x i y) p
  have hf : StrongConvexOn Set.univ μ f :=
    strongConvexOn_agent_of_isParametricMonotoneGame hmono i x p hdiff
  obtain ⟨y₀, hy₀⟩ := hne
  let S : Set (EuclideanSpace ℝ (Fin (n i))) :=
    polyhedralAgentSlice Ax bx x i ∩ {y | f y ≤ f y₀}
  have hy₀_mem : y₀ ∈ S := ⟨hy₀, show f y₀ ≤ f y₀ from le_rfl⟩
  have hS_comp : IsCompact S := (isCompact_sublevel_of_strongConvexOn hμ hf (f y₀)).inter_left
    (isClosed_polyhedralAgentSlice Ax bx x i)
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨y₀, hy₀_mem⟩ hdiff.continuous.continuousOn
  have hyStar_br : IsConstrainedAgentBestResponse J Ax bx i x p yStar := by
    refine ⟨hyStar_mem.1, fun z hz ↦ ?_⟩
    by_cases hle : f z ≤ f y₀
    · exact hyStar_min ⟨hz, hle⟩
    · exact (hyStar_min hy₀_mem).trans (lt_of_not_ge hle).le
  refine ⟨yStar, hyStar_br, fun y hy ↦ ?_⟩
  by_contra hne_y
  have hmid_mem : (1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • y ∈ polyhedralAgentSlice Ax bx x i :=
    convex_polyhedralAgentSlice Ax bx x i hyStar_br.1 hy.1
      (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (hf.strictConvexOn hμ).2 (mem_univ yStar) (mem_univ y) (Ne.symm hne_y)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : f yStar ≤ f ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • y) := hyStar_br.2 _ hmid_mem
  have h2 : f yStar = f y := le_antisymm (hyStar_br.2 y hy.1) (hy.2 yStar hyStar_br.1)
  simp only [smul_eq_mul] at hstrict; linarith

/-- Specialization of `existsUnique_isConstrainedAgentBestResponse` to the quadratic model
`\eqref{eq:quadratic_model}` when `0 < μ`. -/
theorem existsUnique_isConstrainedAgentBestResponse_quadratic {μ : ℝ} (hμ : 0 < μ)
    (C : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {D : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (q : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (hD : ∀ p', IsBlockStrictlyUpperTriangular (D p'))
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hne : (polyhedralAgentSlice Ax bx x i).Nonempty) :
    ∃! y : EuclideanSpace ℝ (Fin (n i)), IsConstrainedAgentBestResponse
      (fun j z p' ↦ quadraticNormalizedCost
        (quadraticPseudogradMatrix μ (C p') (D p')) (q p') j z) Ax bx i x p y :=
  existsUnique_isConstrainedAgentBestResponse hμ
    (isParametricMonotoneGame_quadraticNormalizedCost μ C q hD) Ax bx i x p
    (fun y ↦ (hasGradientAt_quadraticNormalizedCost_agentUpdate (q p)
      (agentBlock_quadraticPseudogradMatrix_diag_transpose μ (C p) (hD p) i) x y).differentiableAt)
    hne

/-- Chosen polyhedral-constrained best response (`\eqref{eq:inner-qp}`). -/
def constrainedAgentBestResponse (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hex : ∃ y, IsConstrainedAgentBestResponse J Ax bx i x p y) : EuclideanSpace ℝ (Fin (n i)) :=
  hex.choose

theorem constrainedAgentBestResponse_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hex : ∃ y, IsConstrainedAgentBestResponse J Ax bx i x p y) :
    constrainedAgentBestResponse J Ax bx i x p hex = hex.choose := by rfl

/-- `constrainedAgentBestResponse` satisfies `IsConstrainedAgentBestResponse`. -/
theorem constrainedAgentBestResponse_spec (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hex : ∃ y, IsConstrainedAgentBestResponse J Ax bx i x p y) :
    IsConstrainedAgentBestResponse J Ax bx i x p
      (constrainedAgentBestResponse J Ax bx i x p hex) := hex.choose_spec

/-- Constrained bilevel inverse best-response loss (`\eqref{eq:bilevel-constrained}`). -/
def constrainedInverseBRLoss (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K,
      ∃ y, IsConstrainedAgentBestResponse J Ax bx (iSample k) (x k) (p k) y) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    ‖constrainedAgentBestResponse J Ax bx (iSample k) (x k) (p k) (hex k) - x k (iSample k)‖ ^ 2

theorem constrainedInverseBRLoss_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K,
      ∃ y, IsConstrainedAgentBestResponse J Ax bx (iSample k) (x k) (p k) y) :
    constrainedInverseBRLoss J Ax bx iSample x p hex = (1 / (K : ℝ)) * ∑ k : Fin K,
      ‖constrainedAgentBestResponse J Ax bx (iSample k) (x k) (p k) (hex k) -
        x k (iSample k)‖ ^ 2 := by rfl

/-- Nonnegativity of `constrainedInverseBRLoss`. -/
theorem constrainedInverseBRLoss_nonneg (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Ax : Matrix (Fin mConstr) (Fin (totalDim n)) ℝ) (bx : EuclideanSpace ℝ (Fin mConstr))
    (iSample : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K,
      ∃ y, IsConstrainedAgentBestResponse J Ax bx (iSample k) (x k) (p k) y) :
    0 ≤ constrainedInverseBRLoss J Ax bx iSample x p hex := by
  rw [constrainedInverseBRLoss_def]; positivity

end NonQuadraticAndPolyhedralExtensions

end Papers.arxiv_2609_02494
