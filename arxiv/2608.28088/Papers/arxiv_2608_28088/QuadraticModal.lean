module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "A Refined Parameter Condition
   in the Lyapunov Analysis of IGAHD", arXiv:2608.28088, https://arxiv.org/abs/2608.28088.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2608_28088.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Modal Decomposition and Jury Stability for IGAHD on Convex Quadratics

Finite-dimensional convex quadratic objectives on `EuclideanSpace ℝ (Fin n)`, orthonormal
eigenvector Parseval identities, decoupled scalar modal recurrence, $2 \times 2$ state-space
transition and limiting matrices, characteristic polynomial, and degree-two Jury Schur-stability
criteria under standard Lean axioms, following Samir Adly, *A Refined Parameter Condition in the
Lyapunov Analysis of IGAHD* (`arXiv:2608.28088`).

## Main declarations

* `Papers.arxiv_2608_28088.quadObj`, `Papers.arxiv_2608_28088.hasGradientAt_quadObj`,
  `Papers.arxiv_2608_28088.gradient_quadObj`, `Papers.arxiv_2608_28088.differentiable_quadObj`,
  `Papers.arxiv_2608_28088.convexOn_quadObj`,
  `Papers.arxiv_2608_28088.norm_gradient_quadObj_sub_le`,
  `Papers.arxiv_2608_28088.fStar_le_quadObj`,
  `Papers.arxiv_2608_28088.mem_argminSet_quadObj_self`,
  `Papers.arxiv_2608_28088.minVal_quadObj`,
  `Papers.arxiv_2608_28088.mem_argminSet_quadObj_iff`,
  `Papers.arxiv_2608_28088.eigenvalues_le_of_norm_le`,
  `Papers.arxiv_2608_28088.mem_spectrum_real_iff_exists_eigenvalues`:
  convex quadratic objective $f_Q(x) = \frac{1}{2}\langle Q(x - x^\star), x - x^\star\rangle +
  f^\star$ on `EuclideanSpace ℝ (Fin n)`, gradient smoothness, minimizer characterization, and
  eigenvalue bounds under the Euclidean operator norm.
* `Papers.arxiv_2608_28088.quadModeXi`, `Papers.arxiv_2608_28088.quadModeEta`,
  `Papers.arxiv_2608_28088.inner_eigenvectorBasis_toEuclideanCLM`,
  `Papers.arxiv_2608_28088.quadObj_sub_eq_sum_modes`,
  `Papers.arxiv_2608_28088.norm_gradient_quadObj_igahdX_sq_eq_sum_modes`,
  `Papers.arxiv_2608_28088.norm_gradient_quadObj_igahdY_sq_eq_sum_modes`,
  `Papers.arxiv_2608_28088.quadModeEta_eq`,
  `Papers.arxiv_2608_28088.quadModeXi_succ_eq_mul_eta`,
  `Papers.arxiv_2608_28088.quadModeXi_succ_eq`:
  orthonormal eigencoordinates $\xi_{k,j}$ and $\eta_{k,j}$, Parseval identities, and decoupled
  modal recurrence.
* `Papers.arxiv_2608_28088.companionMatTwo`, `Papers.arxiv_2608_28088.modalStepMat`,
  `Papers.arxiv_2608_28088.modalLimitMat`, `Papers.arxiv_2608_28088.quadModeState`,
  `Papers.arxiv_2608_28088.quadModeState_succ_eq`,
  `Papers.arxiv_2608_28088.tendsto_modalStepMat`,
  `Papers.arxiv_2608_28088.charpoly_companionMatTwo`,
  `Papers.arxiv_2608_28088.charpoly_modalLimitMat`,
  `Papers.arxiv_2608_28088.mem_spectrum_companionMatTwo_iff`,
  `Papers.arxiv_2608_28088.isSchurStable_companionMatTwo_iff`,
  `Papers.arxiv_2608_28088.isSchurStable_modalLimitMat_iff`,
  `Papers.arxiv_2608_28088.modalLimitMat_one_sq`,
  `Papers.arxiv_2608_28088.isSchurStable_modalLimitMat_one`:
  state-space transition $Z_{k+1,j} = A_{k,j} Z_{k,j}$, limiting modal matrix $A_{\infty,j}$,
  characteristic polynomial, degree-two Jury criterion, and modal Schur-stability equivalence.

## Source correspondence

From `refined_parameter_condition_igahd.tex`:

* Quadratic objective $f_Q$ and spectral decomposition: `quadObj`, `hasGradientAt_quadObj`,
  `gradient_quadObj`, `differentiable_quadObj`, `convexOn_quadObj`,
  `norm_gradient_quadObj_sub_le`, `fStar_le_quadObj`, `mem_argminSet_quadObj_self`,
  `minVal_quadObj`, `mem_argminSet_quadObj_iff`, `eigenvalues_le_of_norm_le`,
  `mem_spectrum_real_iff_exists_eigenvalues`, `quadModeXi`, `quadModeEta`,
  `quadObj_sub_eq_sum_modes`, `norm_gradient_quadObj_igahdX_sq_eq_sum_modes`,
  `norm_gradient_quadObj_igahdY_sq_eq_sum_modes`.
* : `quadModeEta_eq`, `quadModeXi_succ_eq_mul_eta`,
  `quadModeXi_succ_eq`, `modalStepMat`, `quadModeState`, `quadModeState_succ_eq`,
  `modalLimitMat`, `tendsto_modalStepMat`.
* , : `companionMatTwo`,
  `charpoly_companionMatTwo`, `charpoly_modalLimitMat`, `mem_spectrum_companionMatTwo_iff`,
  `isSchurStable_companionMatTwo_iff`, `isSchurStable_modalLimitMat_iff`,
  `modalLimitMat_one_sq`, `isSchurStable_modalLimitMat_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Polynomial
open scoped RealInnerProductSpace Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_28088

/-! ### Finite-dimensional convex quadratic objective $f_Q$ on `EuclideanSpace ℝ (Fin n)` -/

section QuadraticObjective

/-- Convex quadratic objective
$$f_Q(x) := \frac{1}{2}\langle Q(x - x^\star), x - x^\star \rangle + f^\star$$
on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q (x - xStar), x - xStar⟫ + fStar

/-- Defining equation for `quadObj`. -/
theorem quadObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObj Q xStar fStar x =
      1 / 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q (x - xStar), x - xStar⟫ + fStar := rfl

/-- Evaluation of `quadObj` at the anchor point `xStar` equals `fStar`. -/
@[simp, grind =]
theorem quadObj_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    quadObj Q xStar fStar xStar = fStar := by
  simp [quadObj]

private lemma inner_toEuclideanCLM_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q u, v⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) Q v⟫ := by
  have hsymm : Qᵀ = Q := Matrix.isHermitian_iff_isSymm.mp hQ
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

private lemma inner_toEuclideanCLM_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q u, u⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  exact hQ.dotProduct_mulVec_nonneg u.ofLp

open PaperLib.Optimization.FirstOrder in
/-- For positive semidefinite `Q`, the quadratic objective `quadObj Q xStar fStar` has gradient
`Q(x - xStar)` at every `x`. -/
theorem hasGradientAt_quadObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObj Q xStar fStar)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (x - xStar)) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - xStar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const xStar
  have hTsub : HasFDerivAt (fun z ↦ T (z - xStar))
      (T.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    T.hasFDerivAt.comp x hsub
  have hconst := ((hTsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)).add_const fStar
  refine hconst.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_apply, fderivInnerCLM_apply, innerSL_apply_apply,
    smul_eq_mul, T]
  have hsym := inner_toEuclideanCLM_symm hQ.isHermitian (x - xStar) v
  rw [hsym, real_inner_comm (x - xStar) (Matrix.toEuclideanCLM (𝕜 := ℝ) Q v)]
  rw [← hsym]
  ring

/-- Global Fréchet differentiability of `quadObj Q xStar fStar` for positive semidefinite `Q`. -/
theorem differentiable_quadObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    Differentiable ℝ (quadObj Q xStar fStar) :=
  fun x ↦ (hasGradientAt_quadObj hQ xStar fStar x).differentiableAt

/-- Explicit gradient formula $\nabla f_Q(x) = Q(x - x^\star)$ for positive semidefinite `Q`. -/
@[simp, grind =]
theorem gradient_quadObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadObj Q xStar fStar) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q (x - xStar) :=
  (hasGradientAt_quadObj hQ xStar fStar x).gradient

open PaperLib.Optimization.FirstOrder in
/-- Convexity of `quadObj Q xStar fStar` on `Set.univ` whenever `Q` is positive semidefinite. -/
theorem convexOn_quadObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ConvexOn ℝ Set.univ (quadObj Q xStar fStar) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_quadObj hQ xStar fStar x)]
  intro x _ y _
  rw [← map_sub, show (y - xStar) - (x - xStar) = y - x by abel]
  exact inner_toEuclideanCLM_nonneg hQ (y - x)

/-- $L$-Lipschitz continuity of $\nabla f_Q$ when `Q` is positive semidefinite and `‖Q‖ ≤ L` in the
Euclidean operator norm. -/
theorem norm_gradient_quadObj_sub_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hQ : Q.PosSemidef) (hQ_norm : ‖Q‖ ≤ L) (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (quadObj Q xStar fStar) u - gradient (quadObj Q xStar fStar) v‖ ≤
      L * ‖u - v‖ := by
  rw [gradient_quadObj hQ, gradient_quadObj hQ, ← map_sub,
    show (u - xStar) - (v - xStar) = u - v by abel]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q (u - v)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖u - v‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm (u - v)
    _ = ‖Q‖ * ‖u - v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ L * ‖u - v‖ := mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)

/-- Lower bound `fStar ≤ quadObj Q xStar fStar x` when `Q` is positive semidefinite. -/
theorem fStar_le_quadObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fStar ≤ quadObj Q xStar fStar x := by
  rw [quadObj_def]
  linarith [inner_toEuclideanCLM_nonneg hQ (x - xStar)]

/-- The anchor point `xStar` belongs to `argminSet (quadObj Q xStar fStar)` when `Q` is positive
semidefinite. -/
theorem mem_argminSet_quadObj_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    xStar ∈ argminSet (quadObj Q xStar fStar) := by
  rw [mem_argminSet_iff, quadObj_self]
  exact fStar_le_quadObj hQ xStar fStar

/-- The global minimum value `minVal (quadObj Q xStar fStar)` equals `fStar` when `Q` is positive
semidefinite. -/
@[simp, grind =]
theorem minVal_quadObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    minVal (quadObj Q xStar fStar) = fStar := by
  rw [minVal_eq_of_mem_argminSet (mem_argminSet_quadObj_self hQ xStar fStar), quadObj_self]

open PaperLib.Optimization.FirstOrder in
/-- Characterization of global minimizers of `quadObj Q xStar fStar` for positive semidefinite `Q`:
`x ∈ argminSet (quadObj Q xStar fStar)` if and only if `Q(x - xStar) = 0`. -/
theorem mem_argminSet_quadObj_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {xStar : EuclideanSpace ℝ (Fin n)} {fStar : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ argminSet (quadObj Q xStar fStar) ↔
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q (x - xStar) = 0 := by
  rw [mem_argminSet_iff_isMinOn]
  exact isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_quadObj hQ xStar fStar)
    (hasGradientAt_quadObj hQ xStar fStar) x

private lemma toEuclideanCLM_eigenvectorBasis {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (j : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) Q (hQ.eigenvectorBasis j) =
      (hQ.eigenvalues j) • hQ.eigenvectorBasis j :=
  PiLp.ext fun i ↦ by
    simpa [Matrix.ofLp_toEuclideanCLM] using congr_fun (hQ.mulVec_eigenvectorBasis j) i

/-- Every eigenvalue of a positive semidefinite matrix `Q` satisfying `‖Q‖ ≤ L` lies in `[0, L]`. -/
theorem eigenvalues_le_of_norm_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hQ : Q.PosSemidef) (hQ_norm : ‖Q‖ ≤ L) (j : Fin n) :
    0 ≤ hQ.isHermitian.eigenvalues j ∧ hQ.isHermitian.eigenvalues j ≤ L := by
  refine ⟨hQ.eigenvalues_nonneg j, ?_⟩
  let ej : EuclideanSpace ℝ (Fin n) := hQ.isHermitian.eigenvectorBasis j
  have hej_norm : ‖ej‖ = 1 := hQ.isHermitian.eigenvectorBasis.norm_eq_one j
  calc hQ.isHermitian.eigenvalues j
      ≤ |hQ.isHermitian.eigenvalues j| := le_abs_self _
    _ = ‖(hQ.isHermitian.eigenvalues j) • ej‖ := by
        rw [norm_smul, Real.norm_eq_abs, hej_norm, mul_one]
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q ej‖ := by
        rw [toEuclideanCLM_eigenvectorBasis hQ.isHermitian j]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖ej‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm ej
    _ = ‖Q‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hej_norm, mul_one]
    _ ≤ L := hQ_norm

/-- The real spectrum of a positive semidefinite matrix `Q` consists precisely of its Hermitian
eigenvalues `hQ.isHermitian.eigenvalues j`. -/
theorem mem_spectrum_real_iff_exists_eigenvalues {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {lam : ℝ} :
    lam ∈ spectrum ℝ Q ↔ ∃ j : Fin n, hQ.isHermitian.eigenvalues j = lam := by
  rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues, Set.mem_range]

end QuadraticObjective

/-! ### Modal coordinates, Parseval identities, modal matrices, and degree-two Jury criterion -/

section ModalAnalysis

/-- Primary eigencoordinate $\xi_{k,j} := \langle e_j, x_k - x^\star \rangle$ of the IGAHD iterate
`x_k` with respect to the orthonormal eigenvector basis of `Q`. -/
noncomputable def quadModeXi {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) : ℝ :=
  ⟪hQ.isHermitian.eigenvectorBasis j,
    igahdX (quadObj Q xStar fStar) α s β x₀ x₁ k - xStar⟫

/-- Defining equation for `quadModeXi`. -/
theorem quadModeXi_def {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) :
    quadModeXi hQ xStar fStar α s β x₀ x₁ k j =
      ⟪hQ.isHermitian.eigenvectorBasis j,
        igahdX (quadObj Q xStar fStar) α s β x₀ x₁ k - xStar⟫ := rfl

/-- Extrapolated eigencoordinate $\eta_{k,j} := \langle e_j, y_k - x^\star \rangle$ of the IGAHD
extrapolated iterate `y_k` with respect to the orthonormal eigenvector basis of `Q`. -/
noncomputable def quadModeEta {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) : ℝ :=
  ⟪hQ.isHermitian.eigenvectorBasis j,
    igahdY (quadObj Q xStar fStar) α s β x₀ x₁ k - xStar⟫

/-- Defining equation for `quadModeEta`. -/
theorem quadModeEta_def {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) :
    quadModeEta hQ xStar fStar α s β x₀ x₁ k j =
      ⟪hQ.isHermitian.eigenvectorBasis j,
        igahdY (quadObj Q xStar fStar) α s β x₀ x₁ k - xStar⟫ := rfl

/-- Modal action of a real symmetric matrix `Q` on its orthonormal eigenvector basis inner
products: $\langle e_j, Q v \rangle = \lambda_j \langle e_j, v \rangle$. -/
theorem inner_eigenvectorBasis_toEuclideanCLM {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ⟪hQ.eigenvectorBasis j, Matrix.toEuclideanCLM (𝕜 := ℝ) Q v⟫ =
      hQ.eigenvalues j * ⟪hQ.eigenvectorBasis j, v⟫ := by
  rw [← inner_toEuclideanCLM_symm hQ, toEuclideanCLM_eigenvectorBasis hQ, inner_smul_left]
  simp

private lemma norm_toEuclideanCLM_sq_eq_sum {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q v‖ ^ 2 =
      ∑ j : Fin n, (hQ.eigenvalues j) ^ 2 * ⟪hQ.eigenvectorBasis j, v⟫ ^ 2 := by
  rw [← hQ.eigenvectorBasis.sum_sq_inner_right (Matrix.toEuclideanCLM (𝕜 := ℝ) Q v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eigenvectorBasis_toEuclideanCLM hQ v j]
  ring

/-- Exact modal Parseval expansion of the quadratic objective residual:
$$f_Q(x_k) - f^\star = \frac{1}{2}\sum_{j=1}^n \lambda_j \xi_{k,j}^2.$$ -/
theorem quadObj_sub_eq_sum_modes {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    quadObj Q xStar fStar (igahdX (quadObj Q xStar fStar) α s β x₀ x₁ k) - fStar =
      1 / 2 * ∑ j : Fin n,
        hQ.isHermitian.eigenvalues j * (quadModeXi hQ xStar fStar α s β x₀ x₁ k j) ^ 2 := by
  let b := hQ.isHermitian.eigenvectorBasis
  let v := igahdX (quadObj Q xStar fStar) α s β x₀ x₁ k - xStar
  rw [quadObj_def, add_sub_cancel_right,
    ← b.sum_inner_mul_inner (Matrix.toEuclideanCLM (𝕜 := ℝ) Q v) v]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hL : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q v, b j⟫ =
      hQ.isHermitian.eigenvalues j * ⟪b j, v⟫ := by
    rw [real_inner_comm, inner_eigenvectorBasis_toEuclideanCLM hQ.isHermitian v j]
  rw [hL]
  simp only [quadModeXi_def, b, v]
  ring

/-- Exact modal Parseval expansion of the squared gradient norm at $x_k$:
$$\lVert \nabla f_Q(x_k) \rVert^2 = \sum_{j=1}^n \lambda_j^2 \xi_{k,j}^2.$$ -/
theorem norm_gradient_quadObj_igahdX_sq_eq_sum_modes {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖gradient (quadObj Q xStar fStar) (igahdX (quadObj Q xStar fStar) α s β x₀ x₁ k)‖ ^ 2 =
      ∑ j : Fin n,
        (hQ.isHermitian.eigenvalues j) ^ 2 *
          (quadModeXi hQ xStar fStar α s β x₀ x₁ k j) ^ 2 := by
  rw [gradient_quadObj hQ, norm_toEuclideanCLM_sq_eq_sum hQ.isHermitian]
  rfl

/-- Exact modal Parseval expansion of the squared gradient norm at $y_k$:
$$\lVert \nabla f_Q(y_k) \rVert^2 = \sum_{j=1}^n \lambda_j^2 \eta_{k,j}^2.$$ -/
theorem norm_gradient_quadObj_igahdY_sq_eq_sum_modes {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖gradient (quadObj Q xStar fStar) (igahdY (quadObj Q xStar fStar) α s β x₀ x₁ k)‖ ^ 2 =
      ∑ j : Fin n,
        (hQ.isHermitian.eigenvalues j) ^ 2 *
          (quadModeEta hQ xStar fStar α s β x₀ x₁ k j) ^ 2 := by
  rw [gradient_quadObj hQ, norm_toEuclideanCLM_sq_eq_sum hQ.isHermitian]
  rfl

/-- Exact modal formula for the extrapolated coordinate $\eta_{k,j}$ in terms of $\xi_{k,j}$ and
$\xi_{k-1,j}$, with $d_j = \beta \lambda_j \sqrt{s}$:
$$\eta_{k,j} = \Bigl(2 - d_j - \frac{\alpha}{k}\Bigr)\xi_{k,j}
  + \Bigl(-(1 - d_j) + \frac{\alpha - d_j}{k}\Bigr)\xi_{k-1,j}.$$ -/
theorem quadModeEta_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) :
    let d := β * hQ.isHermitian.eigenvalues j * √s
    quadModeEta hQ xStar fStar α s β x₀ x₁ k j =
      (2 - d - α / (k : ℝ)) * quadModeXi hQ xStar fStar α s β x₀ x₁ k j +
        (-(1 - d) + (α - d) / (k : ℝ)) * quadModeXi hQ xStar fStar α s β x₀ x₁ (k - 1) j := by
  intro d
  let fQ := quadObj Q xStar fStar
  let x := igahdX fQ α s β x₀ x₁
  let ej := hQ.isHermitian.eigenvectorBasis j
  rw [quadModeEta_def, igahdY_def, igahdExtrapStep_def, igahdInertialCoeff_def,
    quadModeXi_def, quadModeXi_def]
  change ⟪ej, x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) -
    (β * √s) • (gradient fQ (x k) - gradient fQ (x (k - 1))) -
    (β * √s / (k : ℝ)) • gradient fQ (x (k - 1)) - xStar⟫ =
    (2 - d - α / (k : ℝ)) * ⟪ej, x k - xStar⟫ +
      (-(1 - d) + (α - d) / (k : ℝ)) * ⟪ej, x (k - 1) - xStar⟫
  have hgk : ⟪ej, gradient fQ (x k)⟫ =
      hQ.isHermitian.eigenvalues j * (⟪ej, x k⟫ - ⟪ej, xStar⟫) := by
    dsimp only [ej, fQ]
    rw [gradient_quadObj hQ, inner_eigenvectorBasis_toEuclideanCLM hQ.isHermitian, inner_sub_right]
  have hgkm1 : ⟪ej, gradient fQ (x (k - 1))⟫ =
      hQ.isHermitian.eigenvalues j * (⟪ej, x (k - 1)⟫ - ⟪ej, xStar⟫) := by
    dsimp only [ej, fQ]
    rw [gradient_quadObj hQ, inner_eigenvectorBasis_toEuclideanCLM hQ.isHermitian, inner_sub_right]
  simp only [inner_sub_right, inner_add_right, inner_smul_right, hgk, hgkm1, d, div_eq_mul_inv]
  ring

/-- Modal gradient-step relation $\xi_{k+1,j} = (1 - s\lambda_j)\eta_{k,j}$ for all $k \ge 1$. -/
theorem quadModeXi_succ_eq_mul_eta {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    quadModeXi hQ xStar fStar α s β x₀ x₁ (k + 1) j =
      (1 - s * hQ.isHermitian.eigenvalues j) *
        quadModeEta hQ xStar fStar α s β x₀ x₁ k j := by
  rw [quadModeXi_def, igahdX_succ_of_one_le hk, quadModeEta_def]
  let fQ := quadObj Q xStar fStar
  let yk := igahdY fQ α s β x₀ x₁ k
  let ej := hQ.isHermitian.eigenvectorBasis j
  change ⟪ej, yk - s • gradient fQ yk - xStar⟫ =
    (1 - s * hQ.isHermitian.eigenvalues j) * ⟪ej, yk - xStar⟫
  have hgy : ⟪ej, gradient fQ yk⟫ = hQ.isHermitian.eigenvalues j * (⟪ej, yk⟫ - ⟪ej, xStar⟫) := by
    dsimp only [ej, fQ]
    rw [gradient_quadObj hQ, inner_eigenvectorBasis_toEuclideanCLM hQ.isHermitian, inner_sub_right]
  simp only [inner_sub_right, inner_smul_right, hgy]
  ring

/-- Decoupled second-order scalar modal recurrence for each eigencoordinate $j$ and all $k \ge 1$,
with $q_j = s\lambda_j$ and $d_j = \beta\lambda_j\sqrt{s}$:
$$\xi_{k+1,j} = (1 - q_j)\left[\Bigl(2 - d_j - \frac{\alpha}{k}\Bigr)\xi_{k,j}
  + \Bigl(-(1 - d_j) + \frac{\alpha - d_j}{k}\Bigr)\xi_{k-1,j}\right].$$ -/
theorem quadModeXi_succ_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    let q := s * hQ.isHermitian.eigenvalues j
    let d := β * hQ.isHermitian.eigenvalues j * √s
    quadModeXi hQ xStar fStar α s β x₀ x₁ (k + 1) j =
      (1 - q) *
        ((2 - d - α / (k : ℝ)) * quadModeXi hQ xStar fStar α s β x₀ x₁ k j +
          (-(1 - d) + (α - d) / (k : ℝ)) * quadModeXi hQ xStar fStar α s β x₀ x₁ (k - 1) j) := by
  intro q d
  rw [quadModeXi_succ_eq_mul_eta hQ xStar fStar α s β x₀ x₁ hk j,
    quadModeEta_eq hQ xStar fStar α s β x₀ x₁ k j]

/-- Companion matrix $\begin{pmatrix} A & -B \\ 1 & 0 \end{pmatrix}$ on `Fin 2` associated with the
quadratic polynomial $r^2 - A r + B$. -/
def companionMatTwo (A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then A else -B) else (if j = 0 then 1 else 0)

/-- Defining equation for `companionMatTwo`. -/
theorem companionMatTwo_def (A B : ℝ) :
    companionMatTwo A B =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then A else -B) else (if j = 0 then 1 else 0) := rfl

/-- Time-varying $2 \times 2$ modal transition matrix $A_{k,j}$ at iteration $k$ for modal
parameters $(q, d)$ and inertial parameter $\alpha$:
$$A_{k,j} := \begin{pmatrix}
  (1 - q)(2 - d - \alpha / k) & (1 - q)(-(1 - d) + (\alpha - d) / k) \\
  1 & 0
\end{pmatrix}.$$ -/
noncomputable def modalStepMat (α q d : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then (1 - q) * (2 - d - α / (k : ℝ))
      else (1 - q) * (-(1 - d) + (α - d) / (k : ℝ))
    else
      if j = 0 then 1 else 0

/-- Defining equation for `modalStepMat`. -/
theorem modalStepMat_def (α q d : ℝ) (k : ℕ) :
    modalStepMat α q d k =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then (1 - q) * (2 - d - α / (k : ℝ))
          else (1 - q) * (-(1 - d) + (α - d) / (k : ℝ))
        else
          if j = 0 then 1 else 0 := rfl

/-- Limiting $2 \times 2$ modal matrix $A_{\infty,j}$ as $k \to \infty$ for modal parameters
$(q, d)$:
$$A_{\infty,j} := \begin{pmatrix}
  (1 - q)(2 - d) & -(1 - q)(1 - d) \\
  1 & 0
\end{pmatrix}.$$ -/
def modalLimitMat (q d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then (1 - q) * (2 - d)
      else -((1 - q) * (1 - d))
    else
      if j = 0 then 1 else 0

/-- Defining equation for `modalLimitMat`. -/
theorem modalLimitMat_def (q d : ℝ) :
    modalLimitMat q d =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then (1 - q) * (2 - d)
          else -((1 - q) * (1 - d))
        else
          if j = 0 then 1 else 0 := rfl

/-- Identification of `modalLimitMat q d` with `companionMatTwo ((1 - q) * (2 - d))
((1 - q) * (1 - d))`. -/
theorem modalLimitMat_eq_companionMatTwo (q d : ℝ) :
    modalLimitMat q d = companionMatTwo ((1 - q) * (2 - d)) ((1 - q) * (1 - d)) := rfl

/-- Modal two-step state vector $Z_{k,j} := (\xi_{k,j}, \xi_{k-1,j})^\top \in \mathbb{R}^2$. -/
noncomputable def quadModeState {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then quadModeXi hQ xStar fStar α s β x₀ x₁ k j
    else quadModeXi hQ xStar fStar α s β x₀ x₁ (k - 1) j

/-- Defining equation for `quadModeState`. -/
theorem quadModeState_def {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) :
    quadModeState hQ xStar fStar α s β x₀ x₁ k j =
      fun i ↦
        if i = 0 then quadModeXi hQ xStar fStar α s β x₀ x₁ k j
        else quadModeXi hQ xStar fStar α s β x₀ x₁ (k - 1) j := rfl

/-- Exact first-order state-space transition $Z_{k+1,j} = A_{k,j} Z_{k,j}$ for all $k \ge 1$. -/
theorem quadModeState_succ_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar α s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    let q := s * hQ.isHermitian.eigenvalues j
    let d := β * hQ.isHermitian.eigenvalues j * √s
    quadModeState hQ xStar fStar α s β x₀ x₁ (k + 1) j =
      modalStepMat α q d k *ᵥ quadModeState hQ xStar fStar α s β x₀ x₁ k j := by
  intro q d
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, quadModeState_def, ↓reduceIte, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, modalStepMat_def, Matrix.of_apply, one_ne_zero]
    rw [quadModeXi_succ_eq hQ xStar fStar α s β x₀ x₁ hk j]
    ring
  · simp [quadModeState_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, modalStepMat_def]

/-- Convergence $A_{k,j} \to A_{\infty,j}$ of `modalStepMat α q d k` to `modalLimitMat q d` as
$k \to \infty$. -/
theorem tendsto_modalStepMat (α q d : ℝ) :
    Tendsto (modalStepMat α q d) atTop (𝓝 (modalLimitMat q d)) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -(1 - q) * α else (1 - q) * (α - d)) else 0
  have hdecomp : ∀ k : ℕ, modalStepMat α q d k = modalLimitMat q d + ((k : ℝ)⁻¹) • B := by
    intro k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [modalStepMat_def, modalLimitMat_def, B, div_eq_mul_inv] <;> ring
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) • B) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using h0.smul_const B
  have hsum := tendsto_const_nhds (x := modalLimitMat q d) |>.add hinv
  rw [add_zero] at hsum
  exact hsum.congr fun k ↦ (hdecomp k).symm

/-- Characteristic polynomial $\det(rI - C(A, B)) = r^2 - Ar + B$ of `companionMatTwo A B`. -/
theorem charpoly_companionMatTwo (A B : ℝ) :
    (companionMatTwo A B).charpoly = X ^ 2 - C A * X + C B := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Fin.isValue, Matrix.charmatrix_apply_ne _ _ _
    (by decide : (0 : Fin 2) ≠ 1), Matrix.charmatrix_apply_ne _ _ _
    (by decide : (1 : Fin 2) ≠ 0), companionMatTwo_def, Matrix.of_apply, ↓reduceIte,
    one_ne_zero, map_zero, sub_zero, map_neg, neg_neg, map_one]
  ring

/-- Characteristic polynomial $p_j(r) = r^2 - (1 - q)(2 - d)r + (1 - q)(1 - d)$ of the limiting
modal matrix `modalLimitMat q d`. -/
theorem charpoly_modalLimitMat (q d : ℝ) :
    (modalLimitMat q d).charpoly =
      X ^ 2 - C ((1 - q) * (2 - d)) * X + C ((1 - q) * (1 - d)) :=
  charpoly_companionMatTwo ((1 - q) * (2 - d)) ((1 - q) * (1 - d))

/-- Complex spectrum characterization for `companionMatTwo A B`: $\mu$ is an eigenvalue iff
$\mu^2 - A\mu + B = 0$. -/
theorem mem_spectrum_companionMatTwo_iff (A B : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((companionMatTwo A B).map Complex.ofRealHom) ↔
      μ ^ 2 - (A : ℂ) * μ + (B : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, charpoly_companionMatTwo]
  simp [Polynomial.IsRoot]

/-- **Degree-two Jury Schur-stability criterion**: the $2 \times 2$ companion matrix
`companionMatTwo A B` (with characteristic polynomial $r^2 - Ar + B$) is Schur stable if and only if
$$1 - A + B > 0, \qquad 1 + A + B > 0, \qquad 1 - B > 0.$$ -/
theorem isSchurStable_companionMatTwo_iff (A B : ℝ) :
    (companionMatTwo A B).IsSchurStable ↔
      0 < 1 - A + B ∧ 0 < 1 + A + B ∧ 0 < 1 - B := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  simp_rw [mem_spectrum_companionMatTwo_iff]
  by_cases hdisc : 0 ≤ A ^ 2 - 4 * B
  · let s : ℝ := √(A ^ 2 - 4 * B)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = A ^ 2 - 4 * B := Real.sq_sqrt hdisc
    let r₁ : ℝ := (A + s) / 2
    let r₂ : ℝ := (A - s) / 2
    have hprod : r₁ * r₂ = B := by
      have : r₁ * r₂ = (A ^ 2 - s ^ 2) / 4 := by dsimp [r₁, r₂]; ring
      rw [this, hs_sq]; ring
    have hfac : ∀ μ : ℂ, μ ^ 2 - (A : ℂ) * μ + (B : ℂ) = (μ - r₁) * (μ - r₂) := fun μ ↦ by
      have hsum : r₁ + r₂ = A := by dsimp [r₁, r₂]; ring
      rw [← hsum, ← hprod]
      push_cast; ring
    constructor
    · intro hroots
      have hr₁ : |r₁| < 1 := by
        have h1 := hroots (r₁ : ℂ) (by rw [hfac]; simp)
        rwa [Complex.norm_real, Real.norm_eq_abs] at h1
      have hr₂ : |r₂| < 1 := by
        have h2 := hroots (r₂ : ℂ) (by rw [hfac]; simp)
        rwa [Complex.norm_real, Real.norm_eq_abs] at h2
      have h2mA : s < 2 - A := by
        have h := (abs_lt.mp hr₁).2
        dsimp [r₁] at h
        linarith
      have h2pA : s < 2 + A := by
        have h := (abs_lt.mp hr₂).1
        dsimp [r₂] at h
        linarith
      have hr₁_b := abs_lt.mp hr₁
      have hr₂_b := abs_lt.mp hr₂
      exact ⟨by nlinarith [hs_sq, hs_nonneg, h2mA], by nlinarith [hs_sq, hs_nonneg, h2pA],
        by nlinarith [hr₁_b.1, hr₁_b.2, hr₂_b.1, hr₂_b.2, hprod]⟩
    · rintro ⟨hj1, hj2, hj3⟩ μ hμ
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      have h2mA_pos : 0 < 2 - A := by linarith
      have h2pA_pos : 0 < 2 + A := by linarith
      have hs_lt_m : s < 2 - A := by nlinarith [hs_sq, hs_nonneg, sq_nonneg (2 - A - s)]
      have hs_lt_p : s < 2 + A := by nlinarith [hs_sq, hs_nonneg, sq_nonneg (2 + A - s)]
      rcases hμ with rfl | rfl <;>
        (rw [Complex.norm_real, Real.norm_eq_abs, abs_lt];
          refine ⟨?_, ?_⟩ <;> (dsimp [r₁, r₂]; linarith))
  · push Not at hdisc
    let t : ℝ := √(4 * B - A ^ 2)
    have ht_sq : t ^ 2 = 4 * B - A ^ 2 := Real.sq_sqrt (by linarith)
    let z₁ : ℂ := (A / 2 : ℝ) + (t / 2 : ℝ) * Complex.I
    let z₂ : ℂ := (A / 2 : ℝ) - (t / 2 : ℝ) * Complex.I
    have hfac : ∀ μ : ℂ, μ ^ 2 - (A : ℂ) * μ + (B : ℂ) = (μ - z₁) * (μ - z₂) := fun μ ↦ by
      have hB_eq : (B : ℂ) = ((A / 2) ^ 2 + (t / 2) ^ 2 : ℝ) := by congr 1; nlinarith [ht_sq]
      rw [hB_eq]
      dsimp [z₁, z₂]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hnormSq₁ : Complex.normSq z₁ = B := by
      rw [Complex.normSq_apply, show z₁.re = A / 2 by simp [z₁], show z₁.im = t / 2 by simp [z₁]]
      nlinarith [ht_sq]
    have hnormSq₂ : Complex.normSq z₂ = B := by
      rw [Complex.normSq_apply, show z₂.re = A / 2 by simp [z₂],
        show z₂.im = -(t / 2) by simp [z₂]]
      nlinarith [ht_sq]
    constructor
    · intro hroots
      have hz₁ : ‖z₁‖ < 1 := hroots z₁ (by rw [hfac]; simp)
      have hB_lt : B < 1 := by
        have hsq : ‖z₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₁]
        rwa [← Complex.normSq_eq_norm_sq, hnormSq₁] at hsq
      exact ⟨by nlinarith [sq_nonneg (A - 2)], by nlinarith [sq_nonneg (A + 2)], by linarith⟩
    · rintro ⟨-, -, hj3⟩ μ hμ
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl
      · have hsq : ‖z₁‖ ^ 2 < 1 ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hnormSq₁]; linarith
        nlinarith [norm_nonneg z₁]
      · have hsq : ‖z₂‖ ^ 2 < 1 ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hnormSq₂]; linarith
        nlinarith [norm_nonneg z₂]

/-- Exact modal Schur-stability criterion for $0 < q < 1$ and $d \ge 0$: the limiting matrix
`modalLimitMat q d` is Schur stable if and only if
$$d < \frac{4 - 3q}{2(1 - q)}.$$ -/
theorem isSchurStable_modalLimitMat_iff {q d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd : 0 ≤ d) :
    (modalLimitMat q d).IsSchurStable ↔ d < (4 - 3 * q) / (2 * (1 - q)) := by
  rw [modalLimitMat_eq_companionMatTwo, isSchurStable_companionMatTwo_iff]
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hj1 : 1 - (1 - q) * (2 - d) + (1 - q) * (1 - d) = q := by ring
  have hj2 : 1 + (1 - q) * (2 - d) + (1 - q) * (1 - d) = 4 - 3 * q - 2 * (1 - q) * d := by ring
  have hj3 : 1 - (1 - q) * (1 - d) = q + (1 - q) * d := by ring
  rw [hj1, hj2, hj3]
  have hj3_pos : 0 < q + (1 - q) * d := add_pos_of_pos_of_nonneg hq0 (mul_nonneg h1mq.le hd)
  constructor
  · rintro ⟨-, h2, -⟩
    rw [lt_div_iff₀ (mul_pos two_pos h1mq)]; linarith
  · intro hd_lt
    rw [lt_div_iff₀ (mul_pos two_pos h1mq)] at hd_lt
    exact ⟨hq0, by linarith, hj3_pos⟩

/-- At the maximal normalized step size $q = 1$, the limiting modal matrix `modalLimitMat 1 d`
satisfies `(modalLimitMat 1 d) ^ 2 = 0` for every $d \in \mathbb{R}$. -/
theorem modalLimitMat_one_sq (d : ℝ) : modalLimitMat 1 d ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, modalLimitMat_def]

/-- At $q = 1$, `modalLimitMat 1 d` is nilpotent and therefore Schur stable for every
$d \in \mathbb{R}$. -/
theorem isSchurStable_modalLimitMat_one (d : ℝ) : (modalLimitMat 1 d).IsSchurStable :=
  IsNilpotent.isSchurStable ⟨2, modalLimitMat_one_sq d⟩

end ModalAnalysis

end Papers.arxiv_2608_28088
