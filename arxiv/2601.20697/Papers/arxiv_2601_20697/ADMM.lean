module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20697.Solvers
public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.ADMM.Pointwise
public import PaperLib.Optimization.FirstOrder.GroupSparse

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.RCLike.Basic

/-!
# ADMM and AdaDROPS Complexity Reduction for Overlapping Group Sparsity

Formalization of the Alternating Direction Method of Multipliers (ADMM), the AdaDROPS
subspace-restricted ADMM linear system and Sherman–Morrison–Woodbury reduction, convergence
guarantees, and an unconditional joint non-vacuity witness across the Primal–Dual, ADMM, and
AdaDROPS solvers (`main.tex`, Sections 5.2 and 5.4).

## Main declarations

* **Section 5.2 (ADMM)**: `admmObjAugLagrangian`, `liftMatrix_gram_posDef`, `admmPrimalMatrix`,
  `admmPrimalMatrix_posDef`, `admmPrimalMatrix_isUnit`,
  `proximalMap_liftedGroupL12Norm_eq_blockSoftThreshold`, `admmXUpdate`, `admmZUpdate`,
  `admmStep`, `admmIter`, `admmXUpdate_iff_isAdmmXMin`, `admmZUpdate_iff_isAdmmZMin`,
  `admmIter_isInexactAdmmTraj`, `isAdmmSaddlePoint_of_kkt`, `admmIter_ergodic_rate`,
  `admmIter_lyapunov_bounded`, `admmIter_pointwise_convergence`.
* **Section 5.4 (Complexity reduction via AdaDROPS)**: `admmRestrictedRhs`,
  `admmRestrictedRhs_mem_coordSubspace`, `submatrixCols`, `restrictVec`, `extendVec`,
  `submatrixCols_liftMatrix_transpose_mul_self`, `submatrixCols_liftMatrix_gram_posDef`,
  `admmRestrictedMatrix`, `admmRestrictedMatrix_posDef`, `admmRestrictedSystem_iff`,
  `admmRestrictedMatrix_inv_woodbury`, `admmRestrictedSolve_eq_woodbury`,
  `adaDropsSupportUpdate`, `admmAdaDropsStep`, `admmAdaDropsStep_subproblem_equiv`.
* **Non-vacuity witness**: `exists_solvers_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.20697v1`,
):
* Section 5.2: , augmented Lagrangian (`main.tex:1010-1013`), convergence
  (`main.tex:1039-1041`).
* Section 5.4: , Woodbury formula on $\mathcal{E}_x$ (`main.tex:1222-1226`),
  .

## Formalization notes

None.
-/

open Filter Finset Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace NNReal ComplexOrder

namespace Papers.arxiv_2601_20697

public section

noncomputable section

/-! ### Section 5.2: Alternating Direction Method of Multipliers (ADMM) -/

section ADMMMethod

section ADMMCore

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

/-- Augmented Lagrangian for overlapping group LASSO (`main.tex:1010-1013`):
$\mathcal{L}_\tau(x, z, \psi) = \frac{1}{2\lambda}\|Ax - y\|_2^2 + \|z\|_{1,2} +
\langle \psi, z - L x \rangle + \frac{\tau}{2}\|z - L x\|_2^2$. -/
def admmObjAugLagrangian (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (x : EuclideanSpace ℝ ι)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) : EReal :=
  ADMM.admmAugLagrangian
    (fun u ↦ (((1 / lam) * dataFidelity A y u : ℝ) : EReal))
    (fun v ↦ (liftedGroupL12Norm G v : EReal))
    (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G))) 0 tau x z psi

theorem admmObjAugLagrangian_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (x : EuclideanSpace ℝ ι)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmObjAugLagrangian G w A y lam tau x z psi =
      ADMM.admmAugLagrangian
        (fun u ↦ (((1 / lam) * dataFidelity A y u : ℝ) : EReal))
        (fun v ↦ (liftedGroupL12Norm G v : EReal))
        (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G)))
        0 tau x z psi := by rfl

theorem admmObjAugLagrangian_eq (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (x : EuclideanSpace ℝ ι)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmObjAugLagrangian G w A y lam tau x z psi =
      (((1 / lam) * dataFidelity A y x + liftedGroupL12Norm G z +
        ⟪psi, z - liftOp G w x⟫_ℝ + (tau / 2) * ‖z - liftOp G w x‖ ^ 2 : ℝ) : EReal) := by
  rw [admmObjAugLagrangian_def, ADMM.admmAugLagrangian_eq]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero]
  rw [show (-liftOp G w x) + z = z - liftOp G w x by abel]
  simp only [← EReal.coe_add]
  congr 1
  ring

end ADMMCore

/-- Positive definiteness of $L^\top L$ under full covering and nonzero weights. -/
theorem liftMatrix_gram_posDef {ι γ : Type*} [Fintype γ] (G : γ → Finset ι) {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0) :
    ((liftMatrix G w)ᵀ * liftMatrix G w).PosDef := by
  classical
  rw [liftMatrix_transpose_mul_self, Matrix.posDef_diagonal_iff]
  intro i
  obtain ⟨t, ht⟩ := hcov i
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (hw t))
    (Finset.single_le_sum (fun s _ ↦ sq_nonneg (w s)) (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      ht⟩))

section ADMMPrimalAndUpdates

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

/-- ADMM primal linear-system matrix $A^\top A + \lambda \tau L^\top L \in \mathbb{R}^{n \times n}$.
-/
def admmPrimalMatrix (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam tau : ℝ) : Matrix ι ι ℝ :=
  (solverDataMatrix A)ᵀ * solverDataMatrix A +
    (lam * tau) • ((liftMatrix G w)ᵀ * liftMatrix G w)

theorem admmPrimalMatrix_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam tau : ℝ) :
    admmPrimalMatrix G w A lam tau =
      (solverDataMatrix A)ᵀ * solverDataMatrix A +
        (lam * tau) • ((liftMatrix G w)ᵀ * liftMatrix G w) := by rfl

theorem admmPrimalMatrix_posDef (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam tau : ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) :
    (admmPrimalMatrix G w A lam tau).PosDef := by
  rw [admmPrimalMatrix_def, add_comm]
  exact ((liftMatrix_gram_posDef G hcov hw).smul (mul_pos hlam htau)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self (solverDataMatrix A))

theorem admmPrimalMatrix_isUnit (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam tau : ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) :
    IsUnit (admmPrimalMatrix G w A lam tau) :=
  (admmPrimalMatrix_posDef G A hcov hw hlam htau).isUnit

end ADMMPrimalAndUpdates

/-- Identification of $\mathrm{prox}_{\frac{1}{\tau}\|\cdot\|_{1,2}}$ with block soft-thresholding
`Optimization.blockSoftThreshold (1 / tau)` via `liftedEquiv G`. -/
theorem proximalMap_liftedGroupL12Norm_eq_blockSoftThreshold {ι γ : Type*} [Fintype γ]
    (G : γ → Finset ι) {tau : ℝ} (htau : 0 < tau) (v : EuclideanSpace ℝ (LiftedIdx G)) :
    TauCeti.proximalMap (fun z ↦ (liftedGroupL12Norm G z : EReal))
        (Real.toNNReal (1 / tau)) v =
      (liftedEquiv G).symm (Optimization.blockSoftThreshold (1 / tau) (liftedEquiv G v)) := by
  have hη : (0 : ℝ≥0) < Real.toNNReal (1 / tau) := Real.toNNReal_pos.mpr (one_div_pos.mpr htau)
  have hη_coe : (Real.toNNReal (1 / tau) : ℝ) = 1 / tau :=
    Real.coe_toNNReal (1 / tau) (one_div_pos.mpr htau).le
  set p : EuclideanSpace ℝ (LiftedIdx G) :=
    (liftedEquiv G).symm (Optimization.blockSoftThreshold (1 / tau) (liftedEquiv G v))
  have hp_equiv : liftedEquiv G p = Optimization.blockSoftThreshold (1 / tau) (liftedEquiv G v) :=
    (liftedEquiv G).apply_symm_apply _
  have hmem : ((Real.toNNReal (1 / tau) : ℝ)⁻¹ • (v - p)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, ← (liftedEquiv G).inner_map_map, map_sub, map_smul, map_sub,
      hp_equiv, hη_coe]
    have hsub := (TauCeti.mem_subdifferential_coe_iff
      (innerₗ (PiLp 2 (fun t : γ ↦ EuclideanSpace ℝ (G t))))
      (Optimization.weightedGroupL21 (1 / tau))).mp
      (Optimization.sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21
        (one_div_pos.mpr htau).le (liftedEquiv G v)) (liftedEquiv G z)
    rw [innerₗ_apply_apply] at hsub
    rw [real_inner_smul_right]
    simp only [liftedGroupL12Norm_eq_weightedGroupL21, Optimization.weightedGroupL21_def,
      one_mul, ← hp_equiv] at hsub ⊢
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (one_div_pos.mpr htau).le)
    have hinv : (1 / tau)⁻¹ * ((1 / tau) * ∑ t : γ, ‖(liftedEquiv G z) t‖ -
        (1 / tau) * ∑ t : γ, ‖(liftedEquiv G p) t‖) =
        ∑ t : γ, ‖(liftedEquiv G z) t‖ - ∑ t : γ, ‖(liftedEquiv G p) t‖ := by
      field_simp [htau.ne']
    linarith
  have hres : p ∈ TauCeti.moreauYosidaResolvent
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (Real.toNNReal (1 / tau)) v :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_liftedGroupL12Norm G) (convex_epigraph_liftedGroupL12Norm G) hη).mpr hmem
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_liftedGroupL12Norm G) (convex_epigraph_liftedGroupL12Norm G)
    (lowerSemicontinuous_liftedGroupL12Norm G) hη).mpr hres).symm

section ADMMUpdatesAndConvergence

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]

/-- ADMM `x`-update (`algo:admm` Line 2):
$x^{(k+1)} = (A^\top A + \lambda \tau L^\top L)^{-1}
(A^\top y + \lambda L^\top (\psi^{(k)} + \tau z^{(k)}))$. -/
def admmXUpdate [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau)⁻¹
    (A.adjoint y + lam • (liftOp G w).adjoint (psi + tau • z))

theorem admmXUpdate_def [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmXUpdate G w A y lam tau z psi =
      Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau)⁻¹
        (A.adjoint y + lam • (liftOp G w).adjoint (psi + tau • z)) := by rfl

/-- ADMM `z`-update (`algo:admm` Line 3):
$z^{(k+1)} = \mathrm{prox}_{\frac{1}{\tau}\|\cdot\|_{1,2}}
(L x^{(k+1)} - \frac{1}{\tau} \psi^{(k)})$. -/
def admmZUpdate (G : γ → Finset ι) (w : γ → ℝ) (tau : ℝ)
    (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    EuclideanSpace ℝ (LiftedIdx G) :=
  TauCeti.proximalMap (fun z ↦ (liftedGroupL12Norm G z : EReal))
    (Real.toNNReal (1 / tau)) (liftOp G w x - (1 / tau) • psi)

theorem admmZUpdate_def (G : γ → Finset ι) (w : γ → ℝ) (tau : ℝ)
    (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmZUpdate G w tau x psi =
      TauCeti.proximalMap (fun z ↦ (liftedGroupL12Norm G z : EReal))
        (Real.toNNReal (1 / tau)) (liftOp G w x - (1 / tau) • psi) := by rfl

theorem admmZUpdate_eq_blockSoftThreshold (G : γ → Finset ι) (w : γ → ℝ)
    {tau : ℝ} (htau : 0 < tau) (x : EuclideanSpace ℝ ι)
    (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmZUpdate G w tau x psi =
      (liftedEquiv G).symm (Optimization.blockSoftThreshold (1 / tau)
        (liftedEquiv G (liftOp G w x - (1 / tau) • psi))) :=
  proximalMap_liftedGroupL12Norm_eq_blockSoftThreshold G htau _

/-- Single step of `algo:admm` (`main.tex:1027-1031`) returning
$(x^{(k+1)}, z^{(k+1)}, \psi^{(k+1)})$. -/
def admmStep [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ (LiftedIdx G) × EuclideanSpace ℝ (LiftedIdx G) :=
  let xNew := admmXUpdate G w A y lam tau z psi
  let zNew := admmZUpdate G w tau xNew psi
  let psiNew := psi + tau • (zNew - liftOp G w xNew)
  (xNew, zNew, psiNew)

theorem admmStep_def [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmStep G w A y lam tau z psi =
      let xNew := admmXUpdate G w A y lam tau z psi
      let zNew := admmZUpdate G w tau xNew psi
      let psiNew := psi + tau • (zNew - liftOp G w xNew)
      (xNew, zNew, psiNew) := by rfl

/-- Sequence of iterates $(x^{(k)}, z^{(k)}, \psi^{(k)})$ generated by `algo:admm`. -/
def admmIter [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ (LiftedIdx G) × EuclideanSpace ℝ (LiftedIdx G)
  | 0 => (x₀, z₀, psi₀)
  | k + 1 =>
    let s := admmIter G w A y lam tau x₀ z₀ psi₀ k
    admmStep G w A y lam tau s.2.1 s.2.2

@[simp, grind =]
theorem admmIter_zero [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (x₀ : EuclideanSpace ℝ ι) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    admmIter G w A y lam tau x₀ z₀ psi₀ 0 = (x₀, z₀, psi₀) := by rfl

@[simp, grind =]
theorem admmIter_succ [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (x₀ : EuclideanSpace ℝ ι) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G))
    (k : ℕ) :
    admmIter G w A y lam tau x₀ z₀ psi₀ (k + 1) =
      let s := admmIter G w A y lam tau x₀ z₀ psi₀ k
      admmStep G w A y lam tau s.2.1 s.2.2 := by rfl

private lemma toEuclideanLin_admmPrimalMatrix_apply [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam tau : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau) x =
      A.adjoint (A x) + (lam * tau) • (liftOp G w).adjoint (liftOp G w x) := by
  classical
  rw [admmPrimalMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
    LinearMap.comp_apply, toEuclideanLin_solverDataMatrix,
    toEuclideanLin_solverDataMatrix_transpose, ← liftOp_toLinearMap,
    ← liftOp_adjoint_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]

/-- Characterization of `admmXUpdate` as the unique global minimizer of the ADMM `x`-subproblem.
-/
theorem admmXUpdate_iff_isAdmmXMin [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) (xNew : EuclideanSpace ℝ ι) :
    xNew = admmXUpdate G w A y lam tau z psi ↔
      ADMM.IsAdmmXMin (fun u ↦ (1 / lam) * dataFidelity A y u)
        (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G)))
        0 tau z psi xNew := by
  obtain ⟨hF_conv, hF_grad⟩ := scaled_dataFidelity_convex_and_grad A y hlam xNew
  rw [ADMM.isAdmmXMin_iff_mem_hilbertSubdiff htau hF_conv, Optimization.mem_hilbertSubdiff_iff]
  simp only [ContinuousLinearMap.id_apply, sub_zero]
  have hsub_iff : (∀ y_1 : EuclideanSpace ℝ ι, (1 / lam) * dataFidelity A y xNew +
      ⟪(-liftOp G w).adjoint (-psi - tau • ((-liftOp G w) xNew + z)), y_1 - xNew⟫_ℝ ≤
        (1 / lam) * dataFidelity A y y_1) ↔
      (-liftOp G w).adjoint (-psi - tau • ((-liftOp G w) xNew + z)) =
        (1 / lam) • A.adjoint (A xNew - y) := by
    have hmem := mem_subdifferential_iff_eq_of_hasGradientAt hF_conv hF_grad
      (v := (-liftOp G w).adjoint (-psi - tau • ((-liftOp G w) xNew + z)))
    rw [TauCeti.mem_subdifferential_coe_iff] at hmem
    simpa only [innerₗ_apply_apply, real_inner_comm] using hmem
  rw [hsub_iff]
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (admmPrimalMatrix_posDef G A hcov hw hlam htau).isUnit
  have hinv_iff : xNew = admmXUpdate G w A y lam tau z psi ↔
      Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau) xNew =
        A.adjoint y + lam • (liftOp G w).adjoint (psi + tau • z) := by
    rw [admmXUpdate_def]
    constructor
    · rintro rfl
      change (Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau) ∘ₗ
        Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau)⁻¹) _ = _
      rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hMdet, Matrix.toLpLin_one,
        LinearMap.id_apply]
    · intro h
      have h1 := congrArg (Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau)⁻¹) h
      change (Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau)⁻¹ ∘ₗ
        Matrix.toEuclideanLin (admmPrimalMatrix G w A lam tau)) xNew = _ at h1
      rwa [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hMdet, Matrix.toLpLin_one,
        LinearMap.id_apply] at h1
  rw [hinv_iff, toEuclideanLin_admmPrimalMatrix_apply]
  simp only [neg_apply, map_neg, map_sub, map_add, map_smul, neg_neg]
  constructor
  · intro h
    apply smul_right_injective (EuclideanSpace ℝ ι) hlam.ne'
    dsimp only
    simp only [smul_sub, smul_add, smul_smul, mul_one_div_cancel hlam.ne', one_smul]
    rw [← sub_eq_zero]
    rw [← sub_eq_zero, ← neg_eq_zero] at h
    convert h using 1
    module
  · intro h
    have h1 := congrArg (lam • ·) h
    simp only [smul_sub, smul_add, smul_smul, mul_one_div_cancel hlam.ne', one_smul] at h1
    rw [← sub_eq_zero] at h1
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert h1 using 1
    module

/-- Characterization of `admmZUpdate` as the unique global minimizer of the ADMM `z`-subproblem.
-/
theorem admmZUpdate_iff_isAdmmZMin (G : γ → Finset ι) (w : γ → ℝ)
    {tau : ℝ} (htau : 0 < tau)
    (xNew : EuclideanSpace ℝ ι) (psi zNew : EuclideanSpace ℝ (LiftedIdx G)) :
    zNew = admmZUpdate G w tau xNew psi ↔
      ADMM.IsAdmmZMin (fun z ↦ (liftedGroupL12Norm G z : EReal))
        (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G)))
        0 tau xNew psi zNew := by
  rw [admmZUpdate_eq_blockSoftThreshold G w htau, ADMM.isAdmmZMin_iff]
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp_rw [← add_assoc]
  set v : EuclideanSpace ℝ (LiftedIdx G) := liftOp G w xNew - (1 / tau) • psi
  have hobj : ∀ u : EuclideanSpace ℝ (LiftedIdx G),
      (1 / tau) * (liftedGroupL12Norm G u + ⟪psi, u⟫_ℝ +
        (tau / 2) * ‖-liftOp G w xNew + u‖ ^ 2) =
      ((1 / (2 * 1 : ℝ)) * ‖liftedEquiv G u - liftedEquiv G v‖ ^ 2 +
        Optimization.weightedGroupL21 (1 / tau) (liftedEquiv G u)) +
      (1 / tau) * (⟪psi, liftOp G w xNew⟫_ℝ - (1 / (2 * tau)) * ‖psi‖ ^ 2) := fun u ↦ by
    rw [← map_sub, (liftedEquiv G).norm_map, liftedGroupL12Norm_eq_weightedGroupL21,
      Optimization.weightedGroupL21_def, Optimization.weightedGroupL21_def]
    have hdiff : u - v = (u - liftOp G w xNew) + (1 / tau) • psi := by dsimp only [v]; abel
    have hnorm : ‖-liftOp G w xNew + u‖ ^ 2 = ‖u - liftOp G w xNew‖ ^ 2 := by
      rw [show -liftOp G w xNew + u = u - liftOp G w xNew by abel]
    rw [hdiff, hnorm, norm_add_sq_real, real_inner_smul_right, inner_sub_left, norm_smul,
      Real.norm_of_nonneg (one_div_pos.mpr htau).le, real_inner_comm (liftOp G w xNew) psi,
      real_inner_comm u psi]
    field_simp [htau.ne']
    ring
  have hmin_iff : (∀ u : EuclideanSpace ℝ (LiftedIdx G),
      liftedGroupL12Norm G zNew + ⟪psi, zNew⟫_ℝ + (tau / 2) * ‖-liftOp G w xNew + zNew‖ ^ 2 ≤
      liftedGroupL12Norm G u + ⟪psi, u⟫_ℝ + (tau / 2) * ‖-liftOp G w xNew + u‖ ^ 2) ↔
      IsMinOn (fun b : PiLp 2 (fun t : γ ↦ EuclideanSpace ℝ (G t)) ↦
        (1 / (2 * 1 : ℝ)) * ‖b - liftedEquiv G v‖ ^ 2 +
        Optimization.weightedGroupL21 (1 / tau) b) Set.univ (liftedEquiv G zNew) := by
    rw [isMinOn_univ_iff]
    constructor
    · intro h b
      obtain ⟨u, rfl⟩ := (liftedEquiv G).surjective b
      have hmul := mul_le_mul_of_nonneg_left (h u) (one_div_pos.mpr htau).le
      rw [hobj zNew, hobj u] at hmul
      linarith
    · intro h u
      have hu := h (liftedEquiv G u)
      have hmul : (1 / tau) * (liftedGroupL12Norm G zNew + ⟪psi, zNew⟫_ℝ +
          (tau / 2) * ‖-liftOp G w xNew + zNew‖ ^ 2) ≤
          (1 / tau) * (liftedGroupL12Norm G u + ⟪psi, u⟫_ℝ +
          (tau / 2) * ‖-liftOp G w xNew + u‖ ^ 2) := by
        rw [hobj zNew, hobj u]; linarith
      exact le_of_mul_le_mul_left hmul (one_div_pos.mpr htau)
  rw [hmin_iff, Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold
    zero_lt_one (one_div_pos.mpr htau).le, one_mul]
  exact ⟨fun h ↦ by rw [h, (liftedEquiv G).apply_symm_apply],
    fun h ↦ by rw [← (liftedEquiv G).symm_apply_apply zNew, h]⟩

/-- Proof that `admmIter` defines an exact ADMM trajectory `ADMM.IsInexactAdmmTraj` (with zero
perturbation `e = 0`). -/
theorem admmIter_isInexactAdmmTraj [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau)
    (x₀ : EuclideanSpace ℝ ι) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    let traj := admmIter G w A y lam tau x₀ z₀ psi₀
    ADMM.IsInexactAdmmTraj
      (fun u ↦ (1 / lam) * dataFidelity A y u)
      (fun v ↦ (liftedGroupL12Norm G v : EReal))
      (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G))) 0 tau
      (fun k ↦ (traj k).1) (fun k ↦ (traj k).2.1) (fun k ↦ (traj k).2.1) (fun _ ↦ 0)
      (fun k ↦ (traj k).2.2) := by
  intro traj k
  have hx : (traj (k + 1)).1 =
      admmXUpdate G w A y lam tau (traj k).2.1 (traj k).2.2 := rfl
  have hz : (traj (k + 1)).2.1 =
      admmZUpdate G w tau (traj (k + 1)).1 (traj k).2.2 := rfl
  have hpsi : (traj (k + 1)).2.2 =
      (traj k).2.2 + tau • ((traj (k + 1)).2.1 - liftOp G w (traj (k + 1)).1) := rfl
  refine ⟨(admmXUpdate_iff_isAdmmXMin G A y hcov hw hlam htau _ _ _).mp hx,
    ⟨(admmZUpdate_iff_isAdmmZMin G w htau _ _ _).mp hz, (add_zero _).symm⟩, ?_⟩
  dsimp only
  rw [hpsi, ADMM.admmDualUpdate_def]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero]
  rw [show (-liftOp G w (traj (k + 1)).1) + (traj (k + 1)).2.1 =
    (traj (k + 1)).2.1 - liftOp G w (traj (k + 1)).1 by abel]

/-- Construction of an ADMM saddle point `(xStar, L xStar, -uStar)` from a KKT pair
`(xStar, uStar)`. -/
theorem isAdmmSaddlePoint_of_kkt [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam)
    {xStar : EuclideanSpace ℝ ι} {uStar : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar))
    (hadj : (liftOp G w).adjoint uStar = lassoCert A y lam xStar) :
    ADMM.IsAdmmSaddlePoint
      (fun u ↦ (((1 / lam) * dataFidelity A y u : ℝ) : EReal))
      (fun v ↦ (liftedGroupL12Norm G v : EReal))
      (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G))) 0
      xStar (liftOp G w xStar) (-uStar) := by
  obtain ⟨hF_conv, hF_grad⟩ := scaled_dataFidelity_convex_and_grad A y hlam xStar
  refine ⟨fun psi ↦ ?_, fun x z ↦ ?_⟩
  · simp [ADMM.admmLagrangian_def]
  · rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def]
    simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero,
      neg_add_cancel, inner_zero_right, EReal.coe_zero, add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hgrad_sub : -((liftOp G w).adjoint uStar) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
          (fun u ↦ (((1 / lam) * dataFidelity A y u : ℝ) : EReal)) xStar := by
      rw [mem_subdifferential_iff_eq_of_hasGradientAt hF_conv hF_grad, hadj, lassoCert_def,
        neg_smul, neg_neg]
    have hx_ineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ ι))
      (fun u ↦ (1 / lam) * dataFidelity A y u)).mp hgrad_sub x
    have hz_ineq := (TauCeti.mem_subdifferential_coe_iff
      (innerₗ (EuclideanSpace ℝ (LiftedIdx G))) (liftedGroupL12Norm G)).mp hu z
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub] at hx_ineq
    rw [innerₗ_apply_apply] at hz_ineq
    have hinner_eq : ⟪-uStar, (-liftOp G w x) + z⟫_ℝ =
        ⟪liftOp G w x - liftOp G w xStar, uStar⟫_ℝ - ⟪z - liftOp G w xStar, uStar⟫_ℝ := by
      rw [← inner_sub_left, show (liftOp G w x - liftOp G w xStar) - (z - liftOp G w xStar) =
        -((-liftOp G w x) + z) by abel, inner_neg_left, inner_neg_left, real_inner_comm]
    linarith

/-- **$O(1/N)$ ergodic convergence rate of ADMM `algo:admm`** (`main.tex:1040`). -/
theorem admmIter_ergodic_rate [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau)
    {xStar : EuclideanSpace ℝ ι} {uStar : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar))
    (hadj : (liftOp G w).adjoint uStar = lassoCert A y lam xStar)
    (x₀ : EuclideanSpace ℝ ι) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G))
    {N : ℕ} (hN : 0 < N) :
    let traj := admmIter G w A y lam tau x₀ z₀ psi₀
    let xBar := ADMM.ergodicAvg (fun k ↦ (traj k).1) N
    let zBar := ADMM.ergodicAvg (fun k ↦ (traj k).2.1) N
    let D₀ : ℝ := (1 / (2 * tau)) * ‖psi₀ - (-uStar)‖ ^ 2 +
      (tau / 2) * ‖z₀ - liftOp G w xStar‖ ^ 2
    let D₀Plus : ℝ := (1 / (2 * tau)) * (‖psi₀ - (-uStar)‖ + 1) ^ 2 +
      (tau / 2) * ‖z₀ - liftOp G w xStar‖ ^ 2
    ‖zBar - liftOp G w xBar‖ ≤ D₀Plus / (N : ℝ) ∧
      |(1 / lam) * dataFidelity A y xBar + liftedGroupL12Norm G zBar -
        ((1 / lam) * dataFidelity A y xStar +
          liftedGroupL12Norm G (liftOp G w xStar))| ≤
        (D₀ + ‖uStar‖ * D₀Plus) / (N : ℝ) := by
  intro traj xBar zBar D₀ D₀Plus
  have hF_conv : ConvexOn ℝ Set.univ (fun u ↦ (1 / lam) * dataFidelity A y u) :=
    (scaled_dataFidelity_convex_and_grad A y hlam 0).1
  have htraj := admmIter_isInexactAdmmTraj G A y hcov hw hlam htau x₀ z₀ psi₀
  have hsad := isAdmmSaddlePoint_of_kkt G A y hlam hu hadj
  have hrate := ADMM.exact_admm_ergodic_rate htau hF_conv (convex_epigraph_liftedGroupL12Norm G)
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ htraj (fun _ ↦ rfl) hsad hN
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero,
    EReal.toReal_coe, norm_neg, admmIter_zero] at hrate
  refine ⟨?_, ?_⟩
  · convert hrate.2.2.1 using 2
    abel
  · convert hrate.2.2.2 using 2
    ring

/-- **Uniform Lyapunov boundedness of ADMM `algo:admm`** (`main.tex:1040`). -/
theorem admmIter_lyapunov_bounded [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau)
    {xStar : EuclideanSpace ℝ ι} {uStar : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar))
    (hadj : (liftOp G w).adjoint uStar = lassoCert A y lam xStar)
    (x₀ : EuclideanSpace ℝ ι) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    let traj := admmIter G w A y lam tau x₀ z₀ psi₀
    let M : ℝ := √((1 / tau) * ‖psi₀ - (-uStar)‖ ^ 2 +
      tau * ‖z₀ - liftOp G w xStar‖ ^ 2)
    ∀ k : ℕ, ‖(traj k).2.2 - (-uStar)‖ + tau * ‖(traj k).2.1 - liftOp G w xStar‖ ≤
      √(2 * tau) * M := by
  intro traj M k
  have hF_conv : ConvexOn ℝ Set.univ (fun u ↦ (1 / lam) * dataFidelity A y u) :=
    (scaled_dataFidelity_convex_and_grad A y hlam 0).1
  have htraj := admmIter_isInexactAdmmTraj G A y hcov hw hlam htau x₀ z₀ psi₀
  have hsad := isAdmmSaddlePoint_of_kkt G A y hlam hu hadj
  have hsum := (ADMM.summable_inexact_admm_rate htau hF_conv (convex_epigraph_liftedGroupL12Norm G)
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ htraj hsad
    (by simp)).1 k
  simpa [M, ADMM.admmLyapunovEnergy_def] using hsum.2

/-- **Pointwise convergence of ADMM `algo:admm`** (`main.tex:1040`): primal residual
$z^{(k)} - L x^{(k)} \to 0$, successive difference $z^{(k+1)} - z^{(k)} \to 0$, objective value
convergence to $\Phi(x^\star)$, and dual sequence convergence $\psi^{(k)} \to \psi^{\lim}$ to a
saddle multiplier. -/
theorem admmIter_pointwise_convergence [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau)
    {xStar : EuclideanSpace ℝ ι} {uStar : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar))
    (hadj : (liftOp G w).adjoint uStar = lassoCert A y lam xStar)
    (x₀ : EuclideanSpace ℝ ι) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    let traj := admmIter G w A y lam tau x₀ z₀ psi₀
    Tendsto (fun k ↦ (traj k).2.1 - liftOp G w (traj k).1) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (traj (k + 1)).2.1 - (traj k).2.1) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (1 / lam) * dataFidelity A y (traj k).1 +
        liftedGroupL12Norm G (traj k).2.1) atTop
        (𝓝 ((1 / lam) * dataFidelity A y xStar +
          liftedGroupL12Norm G (liftOp G w xStar))) ∧
      ∃ psiLimit : EuclideanSpace ℝ (LiftedIdx G),
        ADMM.IsAdmmSaddlePoint
          (fun u ↦ (((1 / lam) * dataFidelity A y u : ℝ) : EReal))
          (fun v ↦ (liftedGroupL12Norm G v : EReal))
          (-liftOp G w) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G))) 0
          xStar (liftOp G w xStar) psiLimit ∧
        Tendsto (fun k ↦ (traj k).2.2) atTop (𝓝 psiLimit) := by
  intro traj
  have hF_conv : ConvexOn ℝ Set.univ (fun u ↦ (1 / lam) * dataFidelity A y u) :=
    (scaled_dataFidelity_convex_and_grad A y hlam 0).1
  have htraj := admmIter_isInexactAdmmTraj G A y hcov hw hlam htau x₀ z₀ psi₀
  have hsad := isAdmmSaddlePoint_of_kkt G A y hlam hu hadj
  have hpt := ADMM.exact_admm_pointwise_convergence htau hF_conv
    (convex_epigraph_liftedGroupL12Norm G) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ htraj (fun _ ↦ rfl) hsad
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero, EReal.toReal_coe] at hpt
  refine ⟨?_, hpt.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩
  exact hpt.1.congr fun k ↦ by abel

end ADMMUpdatesAndConvergence

end ADMMMethod

/-! ### Section 5.4: Complexity Reduction via AdaDROPS -/

section AdaDropsADMM

section SubmatrixAndRestrictions

variable {α ι γ κ : Type*}

/-- Right-hand side $r^{(k+1)} = A_k^\top y + \lambda L_k^\top (\psi^{(k)} + \tau z^{(k)})$
of the restricted ADMM linear system (`main.tex:1208`). -/
def admmRestrictedRhs [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [Fintype κ]
    (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (I : Finset γ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    EuclideanSpace ℝ ι :=
  (A.comp (coordProj (extCoordSupp G I))).adjoint y +
    lam • ((liftOp G w).comp (coordProj (extCoordSupp G I))).adjoint (psi + tau • z)

theorem admmRestrictedRhs_def [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [Fintype κ]
    (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (I : Finset γ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmRestrictedRhs G w A y lam tau I z psi =
      (A.comp (coordProj (extCoordSupp G I))).adjoint y +
        lam • ((liftOp G w).comp (coordProj (extCoordSupp G I))).adjoint (psi + tau • z) := by rfl

/-- Membership $r^{(k+1)} \in \mathcal{T}_x^{(k)}$ (`main.tex:1208`). -/
theorem admmRestrictedRhs_mem_coordSubspace [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (I : Finset γ) (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    admmRestrictedRhs G w A y lam tau I z psi ∈ coordSubspace (extCoordSupp G I) := by
  rw [admmRestrictedRhs_def]
  simp only [ContinuousLinearMap.adjoint_comp, coordProj_adjoint, ContinuousLinearMap.comp_apply]
  exact add_mem (coordProj_mem_coordSubspace _ _)
    (Submodule.smul_mem _ _ (coordProj_mem_coordSubspace _ _))

/-- Column submatrix restriction $M_{\mathcal{E}}$ of $M \in \mathbb{R}^{\alpha \times \iota}$
to columns $j \in E$. -/
def submatrixCols (M : Matrix α ι ℝ) (E : Finset ι) : Matrix α E ℝ :=
  Matrix.of fun i j ↦ M i j.1

theorem submatrixCols_def (M : Matrix α ι ℝ) (E : Finset ι) :
    submatrixCols M E = Matrix.of fun i j ↦ M i j.1 := by rfl

@[simp, grind =]
theorem submatrixCols_apply (M : Matrix α ι ℝ) (E : Finset ι) (i : α) (j : E) :
    submatrixCols M E i j = M i j.1 := by rfl

/-- Coordinate restriction $x_E \in \mathbb{R}^{|E|}$ of $x \in \mathbb{R}^n$. -/
def restrictVec (E : Finset ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun j : E ↦ x j.1

theorem restrictVec_def (E : Finset ι) (x : EuclideanSpace ℝ ι) :
    restrictVec E x = WithLp.toLp 2 fun j : E ↦ x j.1 := by rfl

@[simp, grind =]
theorem restrictVec_apply (E : Finset ι) (x : EuclideanSpace ℝ ι) (j : E) :
    restrictVec E x j = x j.1 := by rfl

/-- Zero-padded extension of $u \in \mathbb{R}^{|E|}$ to $\mathbb{R}^n$ with $x_{E^c} = 0$. -/
def extendVec [DecidableEq ι] (E : Finset ι) (u : EuclideanSpace ℝ E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i : ι ↦ if hi : i ∈ E then u ⟨i, hi⟩ else 0

theorem extendVec_def [DecidableEq ι] (E : Finset ι) (u : EuclideanSpace ℝ E) :
    extendVec E u = WithLp.toLp 2 fun i : ι ↦ if hi : i ∈ E then u ⟨i, hi⟩ else 0 := by rfl

@[simp, grind =]
theorem extendVec_apply [DecidableEq ι] (E : Finset ι) (u : EuclideanSpace ℝ E) (i : ι) :
    extendVec E u i = if hi : i ∈ E then u ⟨i, hi⟩ else 0 := by rfl

theorem extendVec_mem_coordSubspace [DecidableEq ι] (E : Finset ι) (u : EuclideanSpace ℝ E) :
    extendVec E u ∈ coordSubspace E := by
  rw [mem_coordSubspace_iff]
  intro i hi
  simp [hi]

@[simp, grind =]
theorem restrictVec_extendVec [DecidableEq ι] (E : Finset ι) (u : EuclideanSpace ℝ E) :
    restrictVec E (extendVec E u) = u := by
  ext ⟨i, hi⟩; simp [hi]

theorem extendVec_restrictVec_of_mem [DecidableEq ι] {E : Finset ι} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordSubspace E) : extendVec E (restrictVec E x) = x := by
  rw [mem_coordSubspace_iff] at hx
  ext i
  by_cases hi : i ∈ E
  · simp [hi]
  · simp [hi, hx i hi]

private lemma toEuclideanLin_submatrixCols [Fintype ι] [DecidableEq ι]
    (M : Matrix α ι ℝ) (E : Finset ι) (u : EuclideanSpace ℝ E) :
    Matrix.toEuclideanLin (submatrixCols M E) u =
      Matrix.toEuclideanLin M (extendVec E u) := by
  ext i
  change (Matrix.toLpLin 2 2 (submatrixCols M E) u) i =
    (Matrix.toLpLin 2 2 M (extendVec E u)) i
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.toLp_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  symm
  calc ∑ j : ι, M i j * extendVec E u j
      = ∑ j ∈ E, M i j * extendVec E u j := by
        rw [← Finset.sum_subset (Finset.subset_univ E)]
        intro j _ hj; simp [hj]
    _ = ∑ j : E, M i j.1 * extendVec E u j.1 := (Finset.sum_coe_sort E _).symm
    _ = ∑ j : E, submatrixCols M E i j * u j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

private lemma toEuclideanLin_submatrixCols_transpose [Fintype α] [DecidableEq α]
    (M : Matrix α ι ℝ) (E : Finset ι) (z : EuclideanSpace ℝ α) :
    Matrix.toEuclideanLin (submatrixCols M E)ᵀ z =
      restrictVec E (Matrix.toEuclideanLin Mᵀ z) := by
  ext j
  change (Matrix.toLpLin 2 2 (submatrixCols M E)ᵀ z) j =
    restrictVec E (Matrix.toLpLin 2 2 Mᵀ z) j
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    restrictVec_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  simp

/-- Diagonal Gram identity $L_{\mathcal{E}_x}^\top L_{\mathcal{E}_x} =
\mathrm{diag}\big(\sum_{t : j \in G_t} w_t^2\big)_{j \in \mathcal{E}_x}$. -/
theorem submatrixCols_liftMatrix_transpose_mul_self [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) (w : γ → ℝ) (E : Finset ι) :
    (submatrixCols (liftMatrix G w) E)ᵀ * submatrixCols (liftMatrix G w) E =
      Matrix.diagonal fun j : E ↦ ∑ t : γ with j.1 ∈ G t, (w t) ^ 2 := by
  ext j₁ j₂
  have hent : ((submatrixCols (liftMatrix G w) E)ᵀ * submatrixCols (liftMatrix G w) E) j₁ j₂ =
      ((liftMatrix G w)ᵀ * liftMatrix G w) j₁.1 j₂.1 := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp
  rw [hent, liftMatrix_transpose_mul_self, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · have hj' : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h)
    simp [hj, hj']

/-- Positive definiteness of $L_{\mathcal{E}_x}^\top L_{\mathcal{E}_x}$ under full covering and
nonzero weights. -/
theorem submatrixCols_liftMatrix_gram_posDef [Fintype γ] (G : γ → Finset ι) {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0) (E : Finset ι) :
    ((submatrixCols (liftMatrix G w) E)ᵀ * submatrixCols (liftMatrix G w) E).PosDef := by
  classical
  rw [submatrixCols_liftMatrix_transpose_mul_self, Matrix.posDef_diagonal_iff]
  intro j
  obtain ⟨t, ht⟩ := hcov j.1
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (hw t))
    (Finset.single_le_sum (fun s _ ↦ sq_nonneg (w s))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩))

theorem submatrixCols_liftMatrix_gram_isUnit [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0) (E : Finset ι) :
    IsUnit ((submatrixCols (liftMatrix G w) E)ᵀ * submatrixCols (liftMatrix G w) E) :=
  (submatrixCols_liftMatrix_gram_posDef G hcov hw E).isUnit

end SubmatrixAndRestrictions

section RestrictedSystems

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

/-- Restricted ADMM system matrix
$A_{\mathcal{E}_x}^\top A_{\mathcal{E}_x} + \lambda \tau L_{\mathcal{E}_x}^\top L_{\mathcal{E}_x}
\in \mathbb{R}^{|\mathcal{E}_x| \times |\mathcal{E}_x|}$. -/
def admmRestrictedMatrix (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam tau : ℝ)
    (E : Finset ι) : Matrix E E ℝ :=
  (submatrixCols (solverDataMatrix A) E)ᵀ * submatrixCols (solverDataMatrix A) E +
    (lam * tau) • ((submatrixCols (liftMatrix G w) E)ᵀ * submatrixCols (liftMatrix G w) E)

theorem admmRestrictedMatrix_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam tau : ℝ)
    (E : Finset ι) :
    admmRestrictedMatrix G w A lam tau E =
      (submatrixCols (solverDataMatrix A) E)ᵀ * submatrixCols (solverDataMatrix A) E +
        (lam * tau) •
          ((submatrixCols (liftMatrix G w) E)ᵀ * submatrixCols (liftMatrix G w) E) := by rfl

theorem admmRestrictedMatrix_posDef (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam tau : ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) (E : Finset ι) :
    (admmRestrictedMatrix G w A lam tau E).PosDef := by
  rw [admmRestrictedMatrix_def, add_comm]
  exact ((submatrixCols_liftMatrix_gram_posDef G hcov hw E).smul (mul_pos hlam htau)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self (submatrixCols (solverDataMatrix A) E))

theorem admmRestrictedMatrix_isUnit (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam tau : ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) (E : Finset ι) :
    IsUnit (admmRestrictedMatrix G w A lam tau E) :=
  (admmRestrictedMatrix_posDef G A hcov hw hlam htau E).isUnit

private lemma toEuclideanLin_admmRestrictedMatrix_apply (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam tau : ℝ)
    (E : Finset ι) (u : EuclideanSpace ℝ E) :
    Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E) u =
      restrictVec E (A.adjoint (A (extendVec E u)) +
        (lam * tau) • (liftOp G w).adjoint (liftOp G w (extendVec E u))) := by
  classical
  rw [admmRestrictedMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
    LinearMap.comp_apply, toEuclideanLin_submatrixCols, toEuclideanLin_submatrixCols_transpose,
    toEuclideanLin_solverDataMatrix, toEuclideanLin_solverDataMatrix_transpose,
    toEuclideanLin_submatrixCols, toEuclideanLin_submatrixCols_transpose,
    ← liftOp_toLinearMap, ← liftOp_adjoint_toLinearMap]
  ext j; simp

/-- **Restricted ADMM linear system equivalence** (, `main.tex:1218-1221`):
solving $(A_k^\top A_k + \lambda \tau L_k^\top L_k) x = r$ on $\mathcal{T}_x^{(k)}$ is equivalent
to setting $x_{\mathcal{E}_x^c} = 0$ and
$x_{\mathcal{E}_x} = (A_{\mathcal{E}_x}^\top A_{\mathcal{E}_x} +
\lambda \tau L_{\mathcal{E}_x}^\top L_{\mathcal{E}_x})^{-1} r_{\mathcal{E}_x}$. -/
theorem admmRestrictedSystem_iff (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau)
    (E : Finset ι) {r : EuclideanSpace ℝ ι} (hr : r ∈ coordSubspace E)
    (x : EuclideanSpace ℝ ι) :
    (x ∈ coordSubspace E ∧
        (A.comp (coordProj E)).adjoint ((A.comp (coordProj E)) x) +
          (lam * tau) • ((liftOp G w).comp (coordProj E)).adjoint
            (((liftOp G w).comp (coordProj E)) x) = r) ↔
      x = extendVec E (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹
        (restrictVec E r)) := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (admmRestrictedMatrix_posDef G A hcov hw hlam htau E).isUnit
  have hop_eq : ∀ u : EuclideanSpace ℝ E,
      (A.comp (coordProj E)).adjoint ((A.comp (coordProj E)) (extendVec E u)) +
        (lam * tau) • ((liftOp G w).comp (coordProj E)).adjoint
          (((liftOp G w).comp (coordProj E)) (extendVec E u)) =
      extendVec E (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E) u) := fun u ↦ by
    have hproj : coordProj E (extendVec E u) = extendVec E u :=
      coordProj_eq_self_iff.mpr (extendVec_mem_coordSubspace E u)
    simp only [ContinuousLinearMap.adjoint_comp, coordProj_adjoint,
      ContinuousLinearMap.comp_apply, hproj]
    rw [toEuclideanLin_admmRestrictedMatrix_apply, ← map_smul, ← map_add]
    have hrestrict : restrictVec E (coordProj E (A.adjoint (A (extendVec E u)) +
        (lam * tau) • (liftOp G w).adjoint (liftOp G w (extendVec E u)))) =
        restrictVec E (A.adjoint (A (extendVec E u)) +
          (lam * tau) • (liftOp G w).adjoint (liftOp G w (extendVec E u))) := by
      ext ⟨j, hj⟩; simp [restrictVec_apply, coordProj_apply, hj]
    rw [← hrestrict]
    exact (extendVec_restrictVec_of_mem (coordProj_mem_coordSubspace E
      (A.adjoint (A (extendVec E u)) +
        (lam * tau) • (liftOp G w).adjoint (liftOp G w (extendVec E u))))).symm
  constructor
  · rintro ⟨hx, hsys⟩
    rw [← extendVec_restrictVec_of_mem hx, hop_eq] at hsys
    have hres := congrArg (restrictVec E) hsys
    rw [restrictVec_extendVec] at hres
    have hu : restrictVec E x = Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹
        (restrictVec E r) := by
      have h1 := congrArg (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹) hres
      change (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹ ∘ₗ
        Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)) (restrictVec E x) = _ at h1
      rwa [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hMdet, Matrix.toLpLin_one,
        LinearMap.id_apply] at h1
    rw [← extendVec_restrictVec_of_mem hx, hu]
  · rintro rfl
    refine ⟨extendVec_mem_coordSubspace E _, ?_⟩
    rw [hop_eq]
    have hcancel : Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)
        (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹ (restrictVec E r)) =
        restrictVec E r := by
      change (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E) ∘ₗ
        Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹) (restrictVec E r) = _
      rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hMdet, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hcancel, extendVec_restrictVec_of_mem hr]

/-- **Sherman–Morrison–Woodbury inverse identity on $\mathcal{E}_x$** (`main.tex:1222-1226`):
with $H = (L_{\mathcal{E}_x}^\top L_{\mathcal{E}_x})^{-1}$,
$(A_{\mathcal{E}_x}^\top A_{\mathcal{E}_x} + \lambda \tau L_{\mathcal{E}_x}^\top
L_{\mathcal{E}_x})^{-1}
= \frac{1}{\lambda \tau} H - \frac{1}{\lambda \tau} H A_{\mathcal{E}_x}^\top
(\lambda \tau I_m + A_{\mathcal{E}_x} H A_{\mathcal{E}_x}^\top)^{-1} A_{\mathcal{E}_x} H$. -/
theorem admmRestrictedMatrix_inv_woodbury [DecidableEq κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) (E : Finset ι) :
    let A_E := submatrixCols (solverDataMatrix A) E
    let L_E := submatrixCols (liftMatrix G w) E
    let H := (L_Eᵀ * L_E)⁻¹
    (admmRestrictedMatrix G w A lam tau E)⁻¹ =
      (1 / (lam * tau)) • H -
        (1 / (lam * tau)) • (H * A_Eᵀ *
          ((lam * tau) • (1 : Matrix κ κ ℝ) + A_E * H * A_Eᵀ)⁻¹ * A_E * H) := by
  intro A_E L_E H
  have hlt : 0 < lam * tau := mul_pos hlam htau
  have hG_pos : (L_Eᵀ * L_E).PosDef := submatrixCols_liftMatrix_gram_posDef G hcov hw E
  set P : Matrix E E ℝ := (lam * tau) • (L_Eᵀ * L_E)
  have hP : P.PosDef := hG_pos.smul hlt
  have hPinv : P⁻¹ = (lam * tau)⁻¹ • H := inv_smul_posDef' hlt.ne' hG_pos
  have hW := hP.woodbury_inv_add_div_smul_conjTranspose_mul_self zero_lt_one zero_le_one A_E
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one, one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  have hM_eq : P + A_Eᵀ * A_E = admmRestrictedMatrix G w A lam tau E := by
    rw [admmRestrictedMatrix_def, add_comm]
  rw [hM_eq, hPinv] at hW
  set C : Matrix κ κ ℝ := (lam * tau) • (1 : Matrix κ κ ℝ) + A_E * H * A_Eᵀ
  have hC : C.PosDef :=
    ((Matrix.PosDef.one (n := κ) (R := ℝ)).smul hlt).add_posSemidef
      (hG_pos.inv.posSemidef.mul_mul_conjTranspose_same A_E)
  have hcap_eq : (1 : Matrix κ κ ℝ) + A_E * ((lam * tau)⁻¹ • H) * A_Eᵀ =
      (lam * tau)⁻¹ • C := by
    simp only [C, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
      inv_mul_cancel₀ hlt.ne', one_smul]
  have hcap_inv : ((1 : Matrix κ κ ℝ) + A_E * ((lam * tau)⁻¹ • H) * A_Eᵀ)⁻¹ =
      (lam * tau) • C⁻¹ := by
    rw [hcap_eq, inv_smul_posDef' (inv_ne_zero hlt.ne') hC, inv_inv]
  rw [hW, hcap_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div]
  congr 2
  field_simp [hlt.ne']

/-- Vector form of the Sherman–Morrison–Woodbury solve on $\mathcal{E}_x$ (`main.tex:1225`):
$(A_{\mathcal{E}_x}^\top A_{\mathcal{E}_x} + \lambda \tau L_{\mathcal{E}_x}^\top
L_{\mathcal{E}_x})^{-1}
r_{\mathcal{E}_x} = \frac{1}{\lambda \tau} H \big( r_{\mathcal{E}_x} -
A_{\mathcal{E}_x}^\top (\lambda \tau I_m + A_{\mathcal{E}_x} H A_{\mathcal{E}_x}^\top)^{-1}
A_{\mathcal{E}_x} H r_{\mathcal{E}_x} \big)$. -/
theorem admmRestrictedSolve_eq_woodbury [DecidableEq κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) (E : Finset ι) (rE : E → ℝ) :
    let A_E := submatrixCols (solverDataMatrix A) E
    let L_E := submatrixCols (liftMatrix G w) E
    let H := (L_Eᵀ * L_E)⁻¹
    (admmRestrictedMatrix G w A lam tau E)⁻¹ *ᵥ rE =
      (1 / (lam * tau)) • (H *ᵥ (rE - A_Eᵀ *ᵥ
        (((lam * tau) • (1 : Matrix κ κ ℝ) + A_E * H * A_Eᵀ)⁻¹ *ᵥ (A_E *ᵥ (H *ᵥ rE))))) := by
  intro A_E L_E H
  rw [admmRestrictedMatrix_inv_woodbury G A hcov hw hlam htau E]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, smul_sub]
  congr 2
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

end RestrictedSystems

section AdaDropsStepSection

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [Fintype κ]

/-- AdaDROPS support update (`algo:admm-adadrops` Line 3 / `algo:adadrops` Lines 4–5) with
Option I (LASSO certificate, `useOgnCert = false`) or Option II (OGN certificate,
`useOgnCert = true`). -/
def adaDropsSupportUpdate (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) (useOgnCert : Bool) (I : Finset γ) (xNew : EuclideanSpace ℝ ι) : Finset γ :=
  let beta := lassoCert A y lam xNew
  if useOgnCert then
    let uHat := effLiftOp G w I
      (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta)
    I ∪ Finset.univ.filter fun t : γ ↦ 1 ≤ ‖liftedBlock G uHat t‖
  else
    I ∪ Finset.univ.filter fun t : γ ↦ w t ≤ ‖groupSlice G beta t‖

theorem adaDropsSupportUpdate_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) (useOgnCert : Bool) (I : Finset γ) (xNew : EuclideanSpace ℝ ι) :
    adaDropsSupportUpdate G w A y lam useOgnCert I xNew =
      let beta := lassoCert A y lam xNew
      if useOgnCert then
        let uHat := effLiftOp G w I
          (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta)
        I ∪ Finset.univ.filter fun t : γ ↦ 1 ≤ ‖liftedBlock G uHat t‖
      else
        I ∪ Finset.univ.filter fun t : γ ↦ w t ≤ ‖groupSlice G beta t‖ := by rfl

/-- Single step of ADMM with AdaDROPS (, `main.tex:1230-1260`)
mapping $(z^{(k)}, \psi^{(k)}, \mathcal{I}_x^{(k)})$ to
$(x^{(k+1)}, z^{(k+1)}, \psi^{(k+1)}, \mathcal{I}_x^{(k+1)})$. -/
def admmAdaDropsStep (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (useOgnCert : Bool)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) (I : Finset γ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ (LiftedIdx G) ×
      EuclideanSpace ℝ (LiftedIdx G) × Finset γ :=
  let E := extCoordSupp G I
  let L_k := (liftOp G w).comp (coordProj E)
  let r := admmRestrictedRhs G w A y lam tau I z psi
  let xNew := extendVec E (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹
    (restrictVec E r))
  let zNew := TauCeti.proximalMap (fun v ↦ (liftedGroupL12Norm G v : EReal))
    (Real.toNNReal (1 / tau)) (L_k xNew - (1 / tau) • psi)
  let psiNew := psi + tau • (zNew - L_k xNew)
  let INew := adaDropsSupportUpdate G w A y lam useOgnCert I xNew
  (xNew, zNew, psiNew, INew)

theorem admmAdaDropsStep_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam tau : ℝ) (useOgnCert : Bool)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) (I : Finset γ) :
    admmAdaDropsStep G w A y lam tau useOgnCert z psi I =
      let E := extCoordSupp G I
      let L_k := (liftOp G w).comp (coordProj E)
      let r := admmRestrictedRhs G w A y lam tau I z psi
      let xNew := extendVec E (Matrix.toEuclideanLin (admmRestrictedMatrix G w A lam tau E)⁻¹
        (restrictVec E r))
      let zNew := TauCeti.proximalMap (fun v ↦ (liftedGroupL12Norm G v : EReal))
        (Real.toNNReal (1 / tau)) (L_k xNew - (1 / tau) • psi)
      let psiNew := psi + tau • (zNew - L_k xNew)
      let INew := adaDropsSupportUpdate G w A y lam useOgnCert I xNew
      (xNew, zNew, psiNew, INew) := by rfl

/-- **Step-equivalence of `admmAdaDropsStep` with the restricted ADMM subproblem**:
at each step `(xNew, zNew, psiNew, INew) = admmAdaDropsStep G w A y lam tau useOgnCert z psi I`:
1. $x^{(k+1)} \in \mathcal{T}_x^{(k)}$ is the unique solution in $\mathcal{T}_x^{(k)}$ to
   $(A_k^\top A_k + \lambda \tau L_k^\top L_k) x = r^{(k+1)}$;
2. $x^{(k+1)}$ solves the restricted ADMM `x`-subproblem (`ADMM.IsAdmmXMin` for $A_k, L_k$);
3. $z^{(k+1)}$ solves the ADMM `z`-subproblem (`ADMM.IsAdmmZMin` for $L_k$ and $L$);
4. $\psi^{(k+1)} = \psi^{(k)} + \tau(z^{(k+1)} - L_k x^{(k+1)})$ and
   $\mathcal{I}_x^{(k)} \subseteq \mathcal{I}_x^{(k+1)}$. -/
theorem admmAdaDropsStep_subproblem_equiv (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam tau : ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (hlam : 0 < lam) (htau : 0 < tau) (useOgnCert : Bool)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) (I : Finset γ) :
    let E := extCoordSupp G I
    let A_k := A.comp (coordProj E)
    let L_k := (liftOp G w).comp (coordProj E)
    let r := admmRestrictedRhs G w A y lam tau I z psi
    let step := admmAdaDropsStep G w A y lam tau useOgnCert z psi I
    let xNew := step.1
    let zNew := step.2.1
    let psiNew := step.2.2.1
    let INew := step.2.2.2
    (xNew ∈ coordSubspace E ∧
      A_k.adjoint (A_k xNew) + (lam * tau) • L_k.adjoint (L_k xNew) = r) ∧
      ADMM.IsAdmmXMin (fun u ↦ (1 / lam) * dataFidelity A_k y u)
        (-L_k) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G)))
        0 tau z psi xNew ∧
      ADMM.IsAdmmZMin (fun v ↦ (liftedGroupL12Norm G v : EReal))
        (-L_k) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G)))
        0 tau xNew psi zNew ∧
      psiNew = ADMM.admmDualUpdate (-L_k)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (LiftedIdx G))) 0 tau xNew zNew psi ∧
      I ⊆ INew := by
  intro E A_k L_k r step xNew zNew psiNew INew
  have hr_mem : r ∈ coordSubspace E := admmRestrictedRhs_mem_coordSubspace G w A y lam tau I z psi
  have hsys : xNew ∈ coordSubspace E ∧
      A_k.adjoint (A_k xNew) + (lam * tau) • L_k.adjoint (L_k xNew) = r :=
    (admmRestrictedSystem_iff G A hcov hw hlam htau E hr_mem xNew).mpr rfl
  have hproj_xNew : coordProj E xNew = xNew := coordProj_eq_self_iff.mpr hsys.1
  have hLk_xNew : L_k xNew = liftOp G w xNew := by
    simp only [L_k, ContinuousLinearMap.comp_apply, hproj_xNew]
  refine ⟨hsys, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hFk_conv, hFk_grad⟩ := scaled_dataFidelity_convex_and_grad A_k y hlam xNew
    rw [ADMM.isAdmmXMin_iff_mem_hilbertSubdiff htau hFk_conv, Optimization.mem_hilbertSubdiff_iff]
    simp only [ContinuousLinearMap.id_apply, sub_zero]
    have hsub_iff : (∀ y_1 : EuclideanSpace ℝ ι, (1 / lam) * dataFidelity A_k y xNew +
        ⟪(-L_k).adjoint (-psi - tau • ((-L_k) xNew + z)), y_1 - xNew⟫_ℝ ≤
          (1 / lam) * dataFidelity A_k y y_1) ↔
        (-L_k).adjoint (-psi - tau • ((-L_k) xNew + z)) =
          (1 / lam) • A_k.adjoint (A_k xNew - y) := by
      have hmem := mem_subdifferential_iff_eq_of_hasGradientAt hFk_conv hFk_grad
        (v := (-L_k).adjoint (-psi - tau • ((-L_k) xNew + z)))
      rw [TauCeti.mem_subdifferential_coe_iff] at hmem
      simpa only [innerₗ_apply_apply, real_inner_comm] using hmem
    rw [hsub_iff]
    simp only [neg_apply, map_neg, map_sub, map_add, map_smul, neg_neg]
    apply smul_right_injective (EuclideanSpace ℝ ι) hlam.ne'
    dsimp only
    simp only [smul_sub, smul_add, smul_smul, mul_one_div_cancel hlam.ne', one_smul]
    rw [← sub_eq_zero]
    have hbal := hsys.2
    dsimp only [r] at hbal
    rw [admmRestrictedRhs_def] at hbal
    simp only [A_k, L_k, ContinuousLinearMap.adjoint_comp, coordProj_adjoint,
      ContinuousLinearMap.comp_apply, map_add, map_smul] at hbal ⊢
    rw [← sub_eq_zero, ← neg_eq_zero] at hbal
    convert hbal using 1
    module
  · have hz_eq : zNew = admmZUpdate G w tau xNew psi := by
      simp only [zNew, step, admmAdaDropsStep_def, admmZUpdate_def, ← hLk_xNew]; rfl
    have hz_min := (admmZUpdate_iff_isAdmmZMin G w htau xNew psi zNew).mp hz_eq
    simpa only [ADMM.isAdmmZMin_iff, neg_apply, hLk_xNew] using hz_min
  · simp only [psiNew, xNew, zNew, step, admmAdaDropsStep_def, ADMM.admmDualUpdate_def,
      neg_apply, ContinuousLinearMap.id_apply, sub_zero, E, L_k]
    congr 1; abel
  · rw [show INew = adaDropsSupportUpdate G w A y lam useOgnCert I xNew by rfl,
      adaDropsSupportUpdate_def]
    split_ifs <;> exact Finset.subset_union_left

end AdaDropsStepSection

end AdaDropsADMM

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

section Witness

/-- Unconditional non-degenerate joint-hypothesis witness on `Fin 3` (`n = 3, m = 2, N = 2`)
with overlapping groups $G_0 = \{0, 1\}, G_1 = \{1, 2\}$, nonzero data $A \neq 0, y \neq 0$,
and reduced support $\mathcal{E}_x(\{0\}) = \{0\}$ ($0 < |\mathcal{E}_x| < n$), verifying:
1. Primal–Dual convergence (`pdIter_tendsto`) to an exact KKT saddle point $(x^\star, \psi^\star)$;
2. Exact ADMM trajectory, $O(1/N)$ ergodic rate, and Lyapunov boundedness;
3. ADMM+AdaDROPS restricted subproblem equivalence and Woodbury formula on $\mathcal{E}_x$. -/
theorem exists_solvers_witness :
    ∃ (G : Fin 2 → Finset (Fin 3)) (w : Fin 2 → ℝ)
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 2)) (lam sigma tau : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)) (z₀ psi₀ : EuclideanSpace ℝ (LiftedIdx G))
      (I₀ : Finset (Fin 2)),
      (∀ i : Fin 3, ∃ t : Fin 2, i ∈ G t) ∧
      (G 0 ∩ G 1).Nonempty ∧
      (∀ t : Fin 2, 0 < w t) ∧
      0 < lam ∧ 0 < sigma ∧ 0 < tau ∧
      sigma * tau * ‖liftOp G w‖ ^ 2 < 1 ∧
      0 < (extCoordSupp G I₀).card ∧
      (extCoordSupp G I₀).card < Fintype.card (Fin 3) ∧
      (∃ xStar psiStar,
        xStar ≠ 0 ∧ psiStar ≠ 0 ∧
        Tendsto (pdIter G w A y lam sigma tau x₀ psi₀) atTop (𝓝 (xStar, xStar, psiStar)) ∧
        IsPdSaddlePoint G w A y lam xStar psiStar ∧
        IsMinOn (groupLassoObj G w A y lam) Set.univ xStar) ∧
      (∀ N : ℕ, 0 < N →
        ‖ADMM.ergodicAvg (fun k ↦ (admmIter G w A y lam tau x₀ z₀ psi₀ k).2.1) N -
          liftOp G w (ADMM.ergodicAvg (fun k ↦ (admmIter G w A y lam tau x₀ z₀ psi₀ k).1) N)‖ ≤
          ((1 / (2 * tau)) * (‖psi₀ - (- (WithLp.toLp 2 fun k : LiftedIdx G ↦
              if k.1 = 0 ∧ k.2.1 = 0 then (1 : ℝ) else 0))‖ + 1) ^ 2 +
            (tau / 2) * ‖z₀ - liftOp G w (WithLp.toLp 2 ![9, 0, 0])‖ ^ 2) / (N : ℝ)) ∧
      ((admmAdaDropsStep G w A y lam tau true z₀ psi₀ I₀).1 ∈
          coordSubspace (extCoordSupp G I₀) ∧
        (admmAdaDropsStep G w A y lam tau true z₀ psi₀ I₀).1 ≠ 0) := by
  let G : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 1]]
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let lam : ℝ := 1
  let sigma : ℝ := 1 / 4
  let tau : ℝ := 1 / 4
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  let z₀ : EuclideanSpace ℝ (LiftedIdx G) := 0
  let psi₀ : EuclideanSpace ℝ (LiftedIdx G) := 0
  let I₀ : Finset (Fin 2) := {0}
  have hcov : ∀ i : Fin 3, ∃ t : Fin 2, i ∈ G t := fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp [G]⟩
    · exact ⟨0, by simp [G]⟩
    · exact ⟨1, by simp [G]⟩
  have hover : (G 0 ∩ G 1).Nonempty := ⟨1, by simp [G]⟩
  have hw_pos : ∀ t : Fin 2, 0 < w t := fun _ ↦ zero_lt_one
  have hw_ne : ∀ t : Fin 2, w t ≠ 0 := fun _ ↦ one_ne_zero
  have hL_norm : ‖liftOp G w‖ ≤ Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_
    have hsq : ‖liftOp G w x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
      have h1 : ‖liftOp G w x‖ ^ 2 = ∑ t : Fin 2, ‖liftedBlock G (liftOp G w x) t‖ ^ 2 := by
        have heq : ‖liftedEquiv G (liftOp G w x)‖ ^ 2 = ‖liftOp G w x‖ ^ 2 := by
          rw [(liftedEquiv G).norm_map]
        rw [← heq, PiLp.norm_sq_eq_of_L2]; simp
      simp only [liftedBlock_liftOp, w, one_smul, norm_sq_groupSlice, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, G] at h1
      have hsum0 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), (x i) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [Finset.sum_pair (by decide)]
      have hsum1 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), (x i) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 := by
        rw [Finset.sum_pair (by decide)]
      have hx_norm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      rw [h1, hsum0, hsum1, mul_pow, Real.sq_sqrt (by norm_num), hx_norm]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hstep : sigma * tau * ‖liftOp G w‖ ^ 2 < 1 := by
    have h1 : ‖liftOp G w‖ ^ 2 ≤ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hL_norm 2
      rwa [Real.sq_sqrt (by norm_num)] at h
    calc sigma * tau * ‖liftOp G w‖ ^ 2
        ≤ sigma * tau * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < 1 := by norm_num [sigma, tau]
  have hE₀ : extCoordSupp G I₀ = ({0} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [extCoordSupp_def, G, I₀]
  have hcard_pos : 0 < (extCoordSupp G I₀).card := by rw [hE₀]; simp
  have hcard_lt : (extCoordSupp G I₀).card < Fintype.card (Fin 3) := by rw [hE₀]; simp
  let xK : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![9, 0, 0]
  let uK : EuclideanSpace ℝ (LiftedIdx G) := WithLp.toLp 2 fun k : LiftedIdx G ↦
    if k.1 = 0 ∧ k.2.1 = 0 then (1 : ℝ) else 0
  have huK_sub : uK ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xK) := by
    rw [mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw_pos xK uK]
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases t
      · have hsq : ‖liftedBlock G uK 0‖ ^ 2 = 1 := by
          rw [norm_sq_liftedBlock, Finset.sum_eq_single ⟨0, ⟨0, by simp [G]⟩⟩]
          · simp [uK]
          · rintro ⟨s, ⟨j, hj⟩⟩ hk hne
            rw [mem_liftedGroup_iff, groupOf_mk] at hk
            have hs0 : s = 0 := hk; subst hs0
            have hj0 : j ≠ 0 := fun h ↦ hne (by subst h; rfl)
            simp [uK, hj0]
          · intro hmem
            exact absurd (mem_liftedGroup_iff.mpr (groupOf_mk 0 ⟨0, by simp [G]⟩)) hmem
        exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq.le
      · have h0 : liftedBlock G uK 1 = 0 := by
          ext ⟨j, hj⟩; simp [uK]
        simp [h0]
    · fin_cases t
      · change liftedBlock G uK 0 = ‖groupSlice G xK 0‖⁻¹ • groupSlice G xK 0
        have hnorm : ‖groupSlice G xK 0‖ = 9 := by
          have hsq : ‖groupSlice G xK 0‖ ^ 2 = 9 ^ 2 := by
            rw [norm_sq_groupSlice]
            simp only [G, Matrix.cons_val_zero]
            rw [Finset.sum_pair (by decide)]
            simp [xK]
          exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
        rw [hnorm]
        ext ⟨j, hj⟩
        have hj01 : j = 0 ∨ j = 1 := by simpa [G] using hj
        rcases hj01 with rfl | rfl <;> simp [uK, xK]
      · change liftedBlock G uK 1 = ‖groupSlice G xK 1‖⁻¹ • groupSlice G xK 1
        exfalso
        have h0 : groupSlice G xK 1 = 0 := by
          rw [groupSlice_eq_zero_iff]
          intro j hj
          have hj12 : j = 1 ∨ j = 2 := by simpa [G] using hj
          rcases hj12 with rfl | rfl <;> simp [xK]
        exact absurd h0 (by
          intro heq
          change groupSlice G xK 1 ≠ 0 at ht
          exact ht heq)
  have hA_adj : ∀ v : EuclideanSpace ℝ (Fin 2), A.adjoint v = Matrix.toEuclideanLin Mᵀ v := by
    intro v
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, Matrix.toEuclideanLin M x⟫_ℝ = ⟪Matrix.toEuclideanLin Mᵀ v, x⟫_ℝ
    rw [show Mᵀ = Mᴴ from rfl, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  have hAxK : A xK - y = WithLp.toLp 2 ![-1, 0] := by
    ext i
    simp only [A, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.sub_apply,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply, xK, y, Fin.sum_univ_three]
    fin_cases i <;> norm_num
  have hadjK : (liftOp G w).adjoint uK = lassoCert A y lam xK := by
    ext i
    rw [liftOp_adjoint_apply, lassoCert_def, PiLp.smul_apply, smul_eq_mul, hA_adj (A xK - y), hAxK]
    fin_cases i <;>
      simp [G, w, uK, M, lam, Fin.sum_univ_two, Matrix.toLpLin_apply]
  obtain ⟨xStar, psiStar, hpd_lim, hpd_sad, hpd_min, hpsi_sub, hadj_star⟩ :=
    pdIter_tendsto G (fun t ↦ (hw_pos t).le) A y (lam := lam) (sigma := sigma) (tau := tau)
      (by norm_num [lam]) (by norm_num [sigma]) (by norm_num [tau])
      hstep ⟨xK, uK, huK_sub, hadjK⟩ x₀ psi₀
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have hmin0 : groupLassoObj G w A y lam xStar ≤ groupLassoObj G w A y lam xK :=
      hpd_min (Set.mem_univ xK)
    rw [h0] at hmin0
    have hval0 : groupLassoObj G w A y lam 0 = 50 := by
      simp only [groupLassoObj_def, dataFidelity_def, overlappingGroupNorm_def, map_zero,
        zero_sub, norm_neg, groupSlice_zero, norm_zero, mul_zero, Finset.sum_const_zero,
        add_zero, lam]
      have hy : ‖y‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [y]
        norm_num
      rw [hy]; norm_num
    have hvalK : groupLassoObj G w A y lam xK = 19 / 2 := by
      simp only [groupLassoObj_def, dataFidelity_def, overlappingGroupNorm_def,
        Fin.sum_univ_two, w, one_mul, lam]
      have hres : ‖A xK - y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, A, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, xK, y, Fin.sum_univ_three,
          Real.norm_eq_abs, sq_abs]
        norm_num
      have hg0 : ‖groupSlice G xK 0‖ = 9 := by
        have hsq : ‖groupSlice G xK 0‖ ^ 2 = 9 ^ 2 := by
          rw [norm_sq_groupSlice]
          simp only [G, Matrix.cons_val_zero]
          rw [Finset.sum_pair (by decide)]
          simp [xK]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      have hg1 : ‖groupSlice G xK 1‖ = 0 := by
        rw [norm_eq_zero, groupSlice_eq_zero_iff]
        intro j hj
        have hj12 : j = 1 ∨ j = 2 := by simpa [G] using hj
        rcases hj12 with rfl | rfl <;> simp [xK]
      rw [hres, hg0, hg1]; norm_num
    linarith
  have hpsiStar_ne : psiStar ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hadj_star
    have hAx : A.adjoint (A xStar - y) = 0 := by
      have h1 := congrArg ((-lam) • ·) hadj_star.symm
      simpa [lassoCert_def, smul_smul, lam] using h1
    have hgrp : ∀ t : Fin 2, ‖groupSlice G xStar t‖ = 0 := by
      have hsub0 := (mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw_pos xStar 0).mp
        (h0 ▸ hpsi_sub)
      intro t
      by_contra hnz
      have h1 := hsub0.2 t (norm_ne_zero_iff.mp hnz)
      have hn := congrArg norm h1
      simp only [liftedBlock_zero, norm_zero, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnz, zero_ne_one] at hn
    have hx0 : xStar = 0 := by
      ext i; obtain ⟨t, ht⟩ := hcov i
      have hgt : groupSlice G xStar t = 0 := norm_eq_zero.mp (hgrp t)
      exact (groupSlice_eq_zero_iff G xStar t).mp hgt i ht
    exact hxStar_ne hx0
  refine ⟨G, w, A, y, lam, sigma, tau, x₀, z₀, psi₀, I₀, hcov, hover, hw_pos, zero_lt_one,
    by norm_num, by norm_num, hstep, hcard_pos, hcard_lt,
    ⟨xStar, psiStar, hxStar_ne, hpsiStar_ne, hpd_lim, hpd_sad, hpd_min⟩,
    fun N hN ↦ ?_, ⟨?_, ?_⟩⟩
  · have hrate := admmIter_ergodic_rate G A y (lam := lam) (tau := tau) hcov hw_ne
      (by norm_num [lam]) (by norm_num [tau]) huK_sub hadjK x₀ z₀ psi₀ hN
    exact hrate.1
  · exact (admmAdaDropsStep_subproblem_equiv G A y (lam := lam) (tau := tau) hcov hw_ne
      (by norm_num [lam]) (by norm_num [tau]) true z₀ psi₀ I₀).1.1
  · intro h0
    have hsys := (admmAdaDropsStep_subproblem_equiv G A y (lam := lam) (tau := tau) hcov hw_ne
      (by norm_num [lam]) (by norm_num [tau]) true z₀ psi₀ I₀).1.2
    rw [h0, map_zero, map_zero, map_zero, map_zero, smul_zero, add_zero] at hsys
    have hr0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hsys.symm
    simp only [PiLp.zero_apply, admmRestrictedRhs_def, ContinuousLinearMap.adjoint_comp,
      coordProj_adjoint, ContinuousLinearMap.comp_apply, z₀, psi₀, smul_zero, add_zero, map_zero,
      coordProj_apply, hE₀, Finset.mem_singleton, ↓reduceIte] at hr0
    have hAy0 : (A.adjoint y) 0 = 10 := by
      rw [hA_adj y, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      simp [M, y, Fin.sum_univ_two]
    linarith

end Witness

end

end

end Papers.arxiv_2601_20697
