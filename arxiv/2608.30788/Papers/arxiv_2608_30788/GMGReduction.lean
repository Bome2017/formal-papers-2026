module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Alexander Heinlein, Harald
   Monsuur, Hongliang Mu, "Model reduction of port-Hamiltonian systems via neural networks",
   arXiv:2608.30788v1, https://arxiv.org/abs/2608.30788v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Generalized Manifold Galerkin and POD-Augmented Reduction of Port-Hamiltonian Systems

Formalization under standard Lean axioms of Section 2 of Glas, Heinlein, Monsuur, and Mu,
*"Model reduction of port-Hamiltonian systems via neural networks"* (`arXiv:2608.30788`), covering
nonlinear $C^1$ manifold state approximation, Petrov--Galerkin projection via the generalized
manifold Galerkin (GMG) test basis, structure-preserving linear GMG reduction with state-dependent
interconnection and dissipation matrices, and port-deflated proper orthogonal decomposition (POD)
basis construction on the real Stiefel manifold.

## Main declarations

- **Nonlinear $C^1$ state approximation & residual**: `gmgJacobianMatrix`,
  `gmgJacobianMatrix_hasFDerivAt_of_contDiff`, `gmgJacobianMatrix_continuous_of_contDiff`,
  `hasDerivAt_reconstructed_state`, `gmgResidual`, `gmgResidual_eq_along_trajectory`.
- **GMG test basis, biorthogonality & inverse-pencil identity**: `gmgInvT`,
  `IsGmgNonsingularAt`, `IsGmgNonsingular`, `gmgBasis`, `gmgReductionMap`,
  `gmgBasis_transpose_mul_jac`, `gmgReductionMap_comp_jac`, `gmgBasis_oblique_proj_idempotent`,
  `gmgReducedJ`, `gmgReducedR`, `gmgReducedJ_skewSymm`, `gmgReducedR_posSemidef`,
  `gmg_reduced_sub_eq_inv_pencil`, `gmg_reduced_sub_det_ne_zero`,
  `gmg_congruence_mul_transpose_jac`, `gmg_residual_vanish_iff`, `gmgReducedOutput`.
- **Linear GMG reduction & structure preservation**: `IsLinGmgNonsingularAt`,
  `IsLinGmgNonsingular`, `linGmgBasis`, `linGmgReducedJ`, `linGmgReducedR`, `linGmgHamiltonian`,
  `linGmgGradH`, `linGmgPortB`, `linGmgInitialState`, `range_mulVecLin_le_iff_exists_mul`,
  `linGmg_mul_pinv_mul_eq`, `mulVec_injective_of_isLinGmgNonsingular`,
  `linGmgPortB_eq_of_mul_eq`, `linGmgPortB_eq_pinv_mul`, `linGmg_output_eq_collocated`,
  `linGmgInitialState_normal_eq`, `linGmgInitialState_exact_of_mem_range`,
  `linGmg_structure_preservation_bddBelow`, `linGmg_hasMinimumCondition_of_mem_range`,
  `linGmg_hasMinimumCondition_of_coercive`, `linGmg_hasDerivAt_hamiltonian`.
- **Statement-discrepancy counterexamples**:
  `errata_nonsingular_without_inv_transpose_counterexample`,
  `errata_rom_minus_input_breaks_residual_and_passivity`,
  `errata_noncoercive_no_reduced_minimizer_counterexample`.
- **Port-deflated POD Stiefel optimization & augmented basis**: `podDeflatedSnapshots`,
  `podDeflatedSnapshots_transpose_port_mul`, `podDeflatedSnapshots_proj_idem`,
  `podBasisObjective`, `stiefelSet`, `isClosed_stiefelSet`, `isCompact_stiefelSet`,
  `stiefelSet_nonempty`, `stiefelSet_nonempty_iff`, `podBasisObjective_sq_eq`,
  `exists_podBasisMinimizer`, `choosePodBasis`, `choosePodBasis_mem_stiefelSet`,
  `choosePodBasis_le`, `podAugmentedBasis`, `podAugmentedBasis_range_port_le`,
  `podDeflatedSnapshots_orth_of_eq_mul`, `podAugmentedBasis_mulVec_injective`,
  `podAugmentedBasis_pinv_mul_port`, `podAugmentedBasis_linGmgPortB_eq`,
  `podAugmentedBasis_linGmg_witness_fin4`.

## Source correspondence

- Section `\label{Sec:GMG_proj}` (`pH_GMG_NN.tex`, lines 231--455):
  - `\eqref{equ:state_approximation}` and reconstructed evolution: `gmgJacobianMatrix`,
    `gmgJacobianMatrix_hasFDerivAt_of_contDiff`, `hasDerivAt_reconstructed_state`, `gmgResidual`,
    `gmgResidual_eq_along_trajectory`.
  - `\eqref{equ:non_singular_reduce_JR}` and `\eqref{equ:GMG_proj_basis}`: `gmgInvT`,
    `IsGmgNonsingularAt`, `IsGmgNonsingular`, `gmgBasis`, `gmgReductionMap`,
    `gmgBasis_transpose_mul_jac`, `gmgBasis_oblique_proj_idempotent`,
    `gmg_reduced_sub_eq_inv_pencil`, `gmg_reduced_sub_det_ne_zero`,
    `gmg_congruence_mul_transpose_jac`.
  - `\eqref{equ:residual_vanish}`, `\eqref{equ:ROM_dif_part}`, and `\eqref{equ:ROM_output_part}`:
    `gmgReducedJ`, `gmgReducedR`, `gmg_residual_vanish_iff`, `gmgReducedOutput`.
  - `\label{theo:GMG_state_dependent_JR}`: `linGmgBasis`, `linGmgReducedJ`, `linGmgReducedR`,
    `linGmgHamiltonian`, `linGmgGradH`, `linGmgPortB`, `linGmgInitialState`,
    `IsLinGmgNonsingular`, `range_mulVecLin_le_iff_exists_mul`,
    `mulVec_injective_of_isLinGmgNonsingular`, `linGmgPortB_eq_pinv_mul`,
    `linGmg_output_eq_collocated`, `linGmg_structure_preservation_bddBelow`,
    `linGmg_hasMinimumCondition_of_mem_range`, `linGmg_hasMinimumCondition_of_coercive`,
    `linGmg_hasDerivAt_hamiltonian`.
  - `\eqref{equ:GMG_approx_basis}`: `podDeflatedSnapshots`,
    `podDeflatedSnapshots_transpose_port_mul`, `podBasisObjective`, `stiefelSet`,
    `isCompact_stiefelSet`, `podBasisObjective_sq_eq`, `exists_podBasisMinimizer`,
    `choosePodBasis`, `podAugmentedBasis`, `podAugmentedBasis_range_port_le`,
    `podAugmentedBasis_mulVec_injective`, `podAugmentedBasis_pinv_mul_port`,
    `podAugmentedBasis_linGmg_witness_fin4`.

## Formalization notes

Four minor statement/notation discrepancies in Section 2 of `arXiv:2608.30788` are repaired:
(1) `\eqref{equ:non_singular_reduce_JR}` omits the exponent $-\top$ on $J - R$ needed by
`\eqref{equ:GMG_proj_basis}` (`errata_nonsingular_without_inv_transpose_counterexample`);
(2) `\eqref{equ:ROM_dif_part}` writes $-\mathcal{W}^\top B u$ instead of $+\mathcal{W}^\top B u$
from `\eqref{equ:residual_vanish}` (`errata_rom_minus_input_breaks_residual_and_passivity`);
(3) `\eqref{equ:ROM_output_part}` writes $\mathcal{H}(\varphi(\tilde{x}))$ where $\tilde{x} =
\varphi(\check{x})$ (`gmgReducedOutput`);
(4) `\label{theo:GMG_state_dependent_JR}` yields boundedness below of $\check{\mathcal{H}}$ from
`\eqref{equ:Ham-condition}`, whereas reduced minimum attainment requires $x_e \in \mathrm{range}(V)$
or coercivity (`errata_noncoercive_no_reduced_minimizer_counterexample`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2608_30788

/-! ### 1. Nonlinear $C^1$ Manifold Approximation, Chain Rule, and GMG Projection -/

section NonlinearGMG

/-- Jacobian matrix $D\varphi(z) \in \mathbb{R}^{N \times r}$ of $\varphi : \mathbb{R}^r \to
\mathbb{R}^N$ at $z \in \mathbb{R}^r$, with $(i, j)$-entry `fderiv ℝ φ z (Pi.single j 1) i`. -/
noncomputable def gmgJacobianMatrix {N r : Type*} [DecidableEq r]
    (φ : (r → ℝ) → (N → ℝ)) (z : r → ℝ) : Matrix N r ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ φ z (Pi.single j 1) i

/-- Definitional expansion of `gmgJacobianMatrix`. -/
theorem gmgJacobianMatrix_def {N r : Type*} [DecidableEq r]
    (φ : (r → ℝ) → (N → ℝ)) (z : r → ℝ) :
    gmgJacobianMatrix φ z = Matrix.of fun i j ↦ fderiv ℝ φ z (Pi.single j 1) i := by rfl

@[simp, grind =] theorem gmgJacobianMatrix_apply {N r : Type*} [DecidableEq r]
    (φ : (r → ℝ) → (N → ℝ)) (z : r → ℝ) (i : N) (j : r) :
    gmgJacobianMatrix φ z i j = fderiv ℝ φ z (Pi.single j 1) i := by rfl

private lemma mulVecCLM_matrix_of_clm {N r : Type*} [Fintype r] [DecidableEq r]
    (L : (r → ℝ) →L[ℝ] (N → ℝ)) :
    Dynamics.mulVecCLM (Matrix.of fun i j ↦ L (Pi.single j 1) i) = L := by
  ext v i
  have hv : v = ∑ j : r, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [Dynamics.mulVecCLM_apply]; conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ContinuousLinearMap.map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Every $C^1$ state approximation map $\varphi : \mathbb{R}^r \to \mathbb{R}^N$ admits at every
reduced state $z$ the Fréchet derivative `Dynamics.mulVecCLM (gmgJacobianMatrix φ z)`. -/
theorem gmgJacobianMatrix_hasFDerivAt_of_contDiff {N r : Type*}
    [Fintype N] [Fintype r] [DecidableEq r]
    {φ : (r → ℝ) → (N → ℝ)} (hφ : ContDiff ℝ 1 φ) (z : r → ℝ) :
    HasFDerivAt φ (Dynamics.mulVecCLM (gmgJacobianMatrix φ z)) z := by
  rw [gmgJacobianMatrix_def, mulVecCLM_matrix_of_clm]
  exact (hφ.differentiable one_ne_zero z).hasFDerivAt

/-- For a $C^1$ state approximation map $\varphi : \mathbb{R}^r \to \mathbb{R}^N$, the Jacobian
matrix map `gmgJacobianMatrix φ` is continuous. -/
theorem gmgJacobianMatrix_continuous_of_contDiff {N r : Type*}
    [Fintype N] [Fintype r] [DecidableEq r]
    {φ : (r → ℝ) → (N → ℝ)} (hφ : ContDiff ℝ 1 φ) : Continuous (gmgJacobianMatrix φ) := by
  have hf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  refine continuous_matrix fun i j ↦ ?_
  simpa only [gmgJacobianMatrix_apply, Function.comp_def, ContinuousLinearMap.apply_apply] using
    ((continuous_apply i).comp
      (ContinuousLinearMap.apply ℝ (N → ℝ) (Pi.single j 1)).continuous).comp hf

/-- Chain rule for the reconstructed state trajectory $\tilde{x}(s) = \varphi(x_r(s))$: if
$\varphi$ has Fréchet derivative `Dynamics.mulVecCLM (Dφ (x_r t))` at $x_r(t)$ and $x_r$ has time
derivative $v_r$ at $t$, then $s \mapsto \varphi(x_r(s))$ has derivative $D\varphi(x_r(t)) v_r$. -/
theorem hasDerivAt_reconstructed_state {N r : Type*} [Finite N] [Fintype r]
    {φ : (r → ℝ) → (N → ℝ)} {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : ℝ → r → ℝ} {v_r : r → ℝ} {t : ℝ}
    (hφ : HasFDerivAt φ (Dynamics.mulVecCLM (Dφ (x_r t))) (x_r t)) (hx : HasDerivAt x_r v_r t) :
    HasDerivAt (fun s ↦ φ (x_r s)) (Dφ (x_r t) *ᵥ v_r) t := by
  have := Fintype.ofFinite N
  have h : HasDerivAt (φ ∘ x_r) ((Dynamics.mulVecCLM (Dφ (x_r t))) v_r) t :=
    hφ.comp_hasDerivAt t hx
  rwa [Dynamics.mulVecCLM_apply] at h

/-- Time-continuous full-order residual $r(x_r, \dot{x}_r, u) = D\varphi(x_r)\dot{x}_r -
(J(\varphi(x_r)) - R(\varphi(x_r)))\nabla\mathcal{H}(\varphi(x_r)) - B u$. -/
def gmgResidual {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (φ : (r → ℝ) → (N → ℝ)) (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r dx_r : r → ℝ) (u : m → ℝ) : N → ℝ :=
  Dφ x_r *ᵥ dx_r - (J (φ x_r) - R (φ x_r)) *ᵥ gradH (φ x_r) - B *ᵥ u

/-- Definitional expansion of `gmgResidual`. -/
theorem gmgResidual_def {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (φ : (r → ℝ) → (N → ℝ)) (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r dx_r : r → ℝ) (u : m → ℝ) :
    gmgResidual J R B gradH φ Dφ x_r dx_r u =
      Dφ x_r *ᵥ dx_r - (J (φ x_r) - R (φ x_r)) *ᵥ gradH (φ x_r) - B *ᵥ u := by rfl

@[simp, grind =] theorem gmgResidual_apply {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    (φ : (r → ℝ) → (N → ℝ)) (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r dx_r : r → ℝ) (u : m → ℝ) (i : N) :
    gmgResidual J R B gradH φ Dφ x_r dx_r u i =
      (Dφ x_r *ᵥ dx_r) i - ((J (φ x_r) - R (φ x_r)) *ᵥ gradH (φ x_r)) i - (B *ᵥ u) i := by rfl

/-- Along a differentiable reduced curve $x_r$ with $\dot{x}_r(t) = v_r$, the full-order residual
$\frac{\mathrm{d}}{\mathrm{d}t}\varphi(x_r(t)) -
(J(\varphi(x_r(t))) - R(\varphi(x_r(t))))\nabla\mathcal{H}(\varphi(x_r(t))) - B u(t)$ equals
`gmgResidual J R B gradH φ Dφ (x_r t) v_r (u t)`. -/
theorem gmgResidual_eq_along_trajectory {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    {φ : (r → ℝ) → (N → ℝ)} {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : ℝ → r → ℝ} {v_r : r → ℝ}
    (u : ℝ → m → ℝ) {t : ℝ} (hφ : HasFDerivAt φ (Dynamics.mulVecCLM (Dφ (x_r t))) (x_r t))
    (hx : HasDerivAt x_r v_r t) :
    deriv (fun s ↦ φ (x_r s)) t - (J (φ (x_r t)) - R (φ (x_r t))) *ᵥ gradH (φ (x_r t)) - B *ᵥ u t =
      gmgResidual J R B gradH φ Dφ (x_r t) v_r (u t) := by
  rw [(hasDerivAt_reconstructed_state hφ hx).deriv, gmgResidual_def]

/-- Inverse-transpose matrix pencil $(J(x) - R(x))^{-\top} = ((J(x) - R(x))^{-1})^\top$. -/
noncomputable def gmgInvT {N : Type*} [Fintype N] [DecidableEq N]
    (J R : (N → ℝ) → Matrix N N ℝ) (x : N → ℝ) : Matrix N N ℝ := ((J x - R x)⁻¹)ᵀ

/-- Definitional expansion of `gmgInvT`. -/
theorem gmgInvT_def {N : Type*} [Fintype N] [DecidableEq N]
    (J R : (N → ℝ) → Matrix N N ℝ) (x : N → ℝ) : gmgInvT J R x = ((J x - R x)⁻¹)ᵀ := by rfl

/-- Commutation of nonsingular matrix inversion and transposition in `gmgInvT`. -/
theorem gmgInvT_eq_transpose_inv {N : Type*} [Fintype N] [DecidableEq N]
    (J R : (N → ℝ) → Matrix N N ℝ) (x : N → ℝ) : gmgInvT J R x = ((J x - R x)ᵀ)⁻¹ :=
  Matrix.transpose_nonsing_inv (J x - R x)

section NonsingularProjection

variable {N r : Type*} [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r]

/-- Pointwise GMG nonsingularity condition at $x_r \in \mathbb{R}^r$:
$\det(D\varphi(x_r)^\top (J(\varphi(x_r)) - R(\varphi(x_r)))^{-\top} D\varphi(x_r)) \neq 0$. -/
def IsGmgNonsingularAt (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) : Prop :=
  ((Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r).det ≠ 0

/-- Definitional expansion of `IsGmgNonsingularAt`. -/
theorem isGmgNonsingularAt_def (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) :
    IsGmgNonsingularAt J R φ Dφ x_r ↔
      ((Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r).det ≠ 0 := by rfl

@[simp, grind =] theorem isGmgNonsingularAt_iff {J R : (N → ℝ) → Matrix N N ℝ}
    {φ : (r → ℝ) → (N → ℝ)} {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ} :
    IsGmgNonsingularAt J R φ Dφ x_r ↔
      ((Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r).det ≠ 0 := by rfl

/-- Global GMG nonsingularity condition across all reduced states $x_r \in \mathbb{R}^r$. -/
def IsGmgNonsingular (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) : Prop :=
  ∀ x_r, IsGmgNonsingularAt J R φ Dφ x_r

/-- Definitional expansion of `IsGmgNonsingular`. -/
theorem isGmgNonsingular_def (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) :
    IsGmgNonsingular J R φ Dφ ↔ ∀ x_r, IsGmgNonsingularAt J R φ Dφ x_r := by rfl

@[simp, grind =] theorem isGmgNonsingular_iff {J R : (N → ℝ) → Matrix N N ℝ}
    {φ : (r → ℝ) → (N → ℝ)} {Dφ : (r → ℝ) → Matrix N r ℝ} :
    IsGmgNonsingular J R φ Dφ ↔ ∀ x_r, IsGmgNonsingularAt J R φ Dφ x_r := by rfl

/-- Generalized manifold Galerkin (GMG) state-dependent Petrov--Galerkin test basis
$\mathcal{W}(x_r) = (J(\varphi(x_r)) - R(\varphi(x_r)))^{-\top} D\varphi(x_r)
(D\varphi(x_r)^\top (J(\varphi(x_r)) - R(\varphi(x_r)))^{-\top} D\varphi(x_r))^{-1}$. -/
noncomputable def gmgBasis (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) : Matrix N r ℝ :=
  ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r *
    ((Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r)⁻¹

/-- Definitional expansion of `gmgBasis`. -/
theorem gmgBasis_def (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) :
    gmgBasis J R φ Dφ x_r =
      ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r *
        ((Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r)⁻¹ := by rfl

/-- Linear reduction map $\mathcal{R}_{x_r}(x) = \mathcal{W}(x_r)^\top x$ induced by `gmgBasis`. -/
noncomputable def gmgReductionMap (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) (x : N → ℝ) : r → ℝ :=
  (gmgBasis J R φ Dφ x_r)ᵀ *ᵥ x

/-- Definitional expansion of `gmgReductionMap`. -/
theorem gmgReductionMap_def (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) (x : N → ℝ) :
    gmgReductionMap J R φ Dφ x_r x = (gmgBasis J R φ Dφ x_r)ᵀ *ᵥ x := by rfl

@[simp, grind =] theorem gmgReductionMap_apply (J R : (N → ℝ) → Matrix N N ℝ)
    (φ : (r → ℝ) → (N → ℝ)) (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) (x : N → ℝ) :
    gmgReductionMap J R φ Dφ x_r x = (gmgBasis J R φ Dφ x_r)ᵀ *ᵥ x := by rfl

/-- Biorthogonality of the GMG test basis and the tangent Jacobian: whenever
`IsGmgNonsingularAt J R φ Dφ x_r` holds, $\mathcal{W}(x_r)^\top D\varphi(x_r) = I_r$. -/
theorem gmgBasis_transpose_mul_jac {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ} (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    (gmgBasis J R φ Dφ x_r)ᵀ * Dφ x_r = 1 := by
  set A : Matrix N N ℝ := J (φ x_r) - R (φ x_r)
  set D : Matrix N r ℝ := Dφ x_r
  set G : Matrix r r ℝ := Dᵀ * (A⁻¹)ᵀ * D
  have hGunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hWT : (gmgBasis J R φ Dφ x_r)ᵀ = (G⁻¹)ᵀ * (Dᵀ * A⁻¹) := by
    simp only [gmgBasis_def, A, D, G, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hGT : Gᵀ = Dᵀ * A⁻¹ * D := by
    simp only [G, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  calc (gmgBasis J R φ Dφ x_r)ᵀ * D
      = (G⁻¹)ᵀ * (Dᵀ * A⁻¹ * D) := by rw [hWT, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (G * G⁻¹)ᵀ := by rw [← hGT, ← transpose_mul]
    _ = 1 := by rw [Matrix.mul_nonsing_inv G hGunit, transpose_one]

/-- Tangent-space left-inverse property $\mathcal{R}_{x_r}(D\varphi(x_r) v_r) = v_r$ of
`gmgReductionMap` under `IsGmgNonsingularAt`. -/
theorem gmgReductionMap_comp_jac {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r v_r : r → ℝ} (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    gmgReductionMap J R φ Dφ x_r (Dφ x_r *ᵥ v_r) = v_r := by
  rw [gmgReductionMap_apply, mulVec_mulVec, gmgBasis_transpose_mul_jac hG, one_mulVec]

/-- Idempotence of the oblique tangent-space projector
$P(x_r) = D\varphi(x_r)\mathcal{W}(x_r)^\top$ under `IsGmgNonsingularAt`. -/
theorem gmgBasis_oblique_proj_idempotent {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ} (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    (Dφ x_r * (gmgBasis J R φ Dφ x_r)ᵀ) * (Dφ x_r * (gmgBasis J R φ Dφ x_r)ᵀ) =
      Dφ x_r * (gmgBasis J R φ Dφ x_r)ᵀ := by
  calc (Dφ x_r * (gmgBasis J R φ Dφ x_r)ᵀ) * (Dφ x_r * (gmgBasis J R φ Dφ x_r)ᵀ)
      = Dφ x_r * ((gmgBasis J R φ Dφ x_r)ᵀ * Dφ x_r) * (gmgBasis J R φ Dφ x_r)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Dφ x_r * (gmgBasis J R φ Dφ x_r)ᵀ := by
        rw [gmgBasis_transpose_mul_jac hG, Matrix.mul_one]

/-- Reduced GMG interconnection matrix
$\check{J}(x_r) = \mathcal{W}(x_r)^\top J(\varphi(x_r)) \mathcal{W}(x_r)$. -/
noncomputable def gmgReducedJ (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) : Matrix r r ℝ :=
  (gmgBasis J R φ Dφ x_r)ᵀ * J (φ x_r) * gmgBasis J R φ Dφ x_r

/-- Definitional expansion of `gmgReducedJ`. -/
theorem gmgReducedJ_def (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) :
    gmgReducedJ J R φ Dφ x_r =
      (gmgBasis J R φ Dφ x_r)ᵀ * J (φ x_r) * gmgBasis J R φ Dφ x_r := by rfl

/-- Reduced GMG dissipation matrix
$\check{R}(x_r) = \mathcal{W}(x_r)^\top R(\varphi(x_r)) \mathcal{W}(x_r)$. -/
noncomputable def gmgReducedR (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) : Matrix r r ℝ :=
  (gmgBasis J R φ Dφ x_r)ᵀ * R (φ x_r) * gmgBasis J R φ Dφ x_r

/-- Definitional expansion of `gmgReducedR`. -/
theorem gmgReducedR_def (J R : (N → ℝ) → Matrix N N ℝ) (φ : (r → ℝ) → (N → ℝ))
    (Dφ : (r → ℝ) → Matrix N r ℝ) (x_r : r → ℝ) :
    gmgReducedR J R φ Dφ x_r =
      (gmgBasis J R φ Dφ x_r)ᵀ * R (φ x_r) * gmgBasis J R φ Dφ x_r := by rfl

/-- Skew-symmetry of `gmgReducedJ` whenever $J(\varphi(x_r))$ is skew-symmetric. -/
theorem gmgReducedJ_skewSymm {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ} (hJ : (J (φ x_r))ᵀ = -J (φ x_r)) :
    (gmgReducedJ J R φ Dφ x_r)ᵀ = -gmgReducedJ J R φ Dφ x_r :=
  Dynamics.congruence_skewSymm hJ (gmgBasis J R φ Dφ x_r)

/-- Positive semidefiniteness of `gmgReducedR` whenever $R(\varphi(x_r))$ is positive
semidefinite. -/
theorem gmgReducedR_posSemidef {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ} (hR : (R (φ x_r)).PosSemidef) :
    (gmgReducedR J R φ Dφ x_r).PosSemidef :=
  Dynamics.congruence_posSemidef hR (gmgBasis J R φ Dφ x_r)

private lemma gmg_reduced_sub_eq_inv_transpose {J R : (N → ℝ) → Matrix N N ℝ}
    {φ : (r → ℝ) → (N → ℝ)} {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ}
    (hJR : (J (φ x_r) - R (φ x_r)).det ≠ 0) (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r =
      (((Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r)⁻¹)ᵀ := by
  set A : Matrix N N ℝ := J (φ x_r) - R (φ x_r)
  set D : Matrix N r ℝ := Dφ x_r
  set G : Matrix r r ℝ := Dᵀ * (A⁻¹)ᵀ * D
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hJR
  have hGunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hWT : (gmgBasis J R φ Dφ x_r)ᵀ = (G⁻¹)ᵀ * Dᵀ * A⁻¹ := by
    simp only [gmgBasis_def, A, D, G, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  calc gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r
      = (gmgBasis J R φ Dφ x_r)ᵀ * A * gmgBasis J R φ Dφ x_r := by
        simp only [gmgReducedJ_def, gmgReducedR_def, A, Matrix.mul_sub, Matrix.sub_mul]
    _ = ((G⁻¹)ᵀ * Dᵀ * (A⁻¹ * A)) * ((A⁻¹)ᵀ * D * G⁻¹) := by
        rw [hWT, gmgBasis_def]; simp only [A, D, G, Matrix.mul_assoc]
    _ = (G⁻¹)ᵀ * (G * G⁻¹) := by
        rw [Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]; simp only [G, Matrix.mul_assoc]
    _ = (G⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv G hGunit, Matrix.mul_one]

/-- Inverse-pencil identity for the reduced GMG operator:
$\check{J}(x_r) - \check{R}(x_r) =
(D\varphi(x_r)^\top (J(\varphi(x_r)) - R(\varphi(x_r)))^{-1} D\varphi(x_r))^{-1}$. -/
theorem gmg_reduced_sub_eq_inv_pencil {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ}
    (hJR : (J (φ x_r) - R (φ x_r)).det ≠ 0) (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r =
      ((Dφ x_r)ᵀ * (J (φ x_r) - R (φ x_r))⁻¹ * Dφ x_r)⁻¹ := by
  rw [gmg_reduced_sub_eq_inv_transpose hJR hG, Matrix.transpose_nonsing_inv]
  congr 1; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Nonsingularity $\det(\check{J}(x_r) - \check{R}(x_r)) \neq 0$ of the reduced GMG matrix
difference when $J(\varphi(x_r)) - R(\varphi(x_r))$ is nonsingular and `IsGmgNonsingularAt`
holds. -/
theorem gmg_reduced_sub_det_ne_zero {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ}
    (hJR : (J (φ x_r) - R (φ x_r)).det ≠ 0) (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    (gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r).det ≠ 0 := by
  rw [gmg_reduced_sub_eq_inv_transpose hJR hG, det_transpose]
  set G := (Dφ x_r)ᵀ * ((J (φ x_r) - R (φ x_r))⁻¹)ᵀ * Dφ x_r
  intro h0
  have h1 : (G⁻¹ * G).det = 1 := by
    rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG), det_one]
  rw [det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Key GMG congruence identity factoring
$\mathcal{W}(x_r)^\top (J(\varphi(x_r)) - R(\varphi(x_r)))$ through
$(\check{J}(x_r) - \check{R}(x_r)) D\varphi(x_r)^\top$. -/
theorem gmg_congruence_mul_transpose_jac {J R : (N → ℝ) → Matrix N N ℝ} {φ : (r → ℝ) → (N → ℝ)}
    {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r : r → ℝ}
    (hJR : (J (φ x_r) - R (φ x_r)).det ≠ 0) (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    (gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r) * (Dφ x_r)ᵀ =
      (gmgBasis J R φ Dφ x_r)ᵀ * (J (φ x_r) - R (φ x_r)) := by
  set A : Matrix N N ℝ := J (φ x_r) - R (φ x_r)
  set D : Matrix N r ℝ := Dφ x_r
  set G : Matrix r r ℝ := Dᵀ * (A⁻¹)ᵀ * D
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hJR
  rw [gmg_reduced_sub_eq_inv_transpose hJR hG]
  have hWT : (gmgBasis J R φ Dφ x_r)ᵀ = (G⁻¹)ᵀ * Dᵀ * A⁻¹ := by
    simp only [gmgBasis_def, A, D, G, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hWT, Matrix.mul_assoc ((G⁻¹)ᵀ * Dᵀ) A⁻¹ A, Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]

/-- Petrov--Galerkin residual vanishing equivalence for nonlinear GMG reduction: under nonsingular
$J(\varphi(x_r)) - R(\varphi(x_r))$ and `IsGmgNonsingularAt`, the projected residual
$\mathcal{W}(x_r)^\top r$ vanishes if and only if
$\dot{x}_r = (\check{J}(x_r) - \check{R}(x_r)) D\varphi(x_r)^\top \nabla\mathcal{H}(\varphi(x_r))
+ \mathcal{W}(x_r)^\top B u$. -/
theorem gmg_residual_vanish_iff {m : Type*} [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ))
    {φ : (r → ℝ) → (N → ℝ)} {Dφ : (r → ℝ) → Matrix N r ℝ} {x_r dx_r : r → ℝ} {u : m → ℝ}
    (hJR : (J (φ x_r) - R (φ x_r)).det ≠ 0) (hG : IsGmgNonsingularAt J R φ Dφ x_r) :
    (gmgBasis J R φ Dφ x_r)ᵀ *ᵥ gmgResidual J R B gradH φ Dφ x_r dx_r u = 0 ↔
      dx_r = (gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r) *ᵥ
          ((Dφ x_r)ᵀ *ᵥ gradH (φ x_r)) +
        ((gmgBasis J R φ Dφ x_r)ᵀ * B) *ᵥ u := by
  rw [gmgResidual_def, mulVec_sub, mulVec_sub, mulVec_mulVec, gmgBasis_transpose_mul_jac hG,
    one_mulVec]
  have h1 : (gmgBasis J R φ Dφ x_r)ᵀ *ᵥ ((J (φ x_r) - R (φ x_r)) *ᵥ gradH (φ x_r)) =
      (gmgReducedJ J R φ Dφ x_r - gmgReducedR J R φ Dφ x_r) *ᵥ ((Dφ x_r)ᵀ *ᵥ gradH (φ x_r)) := by
    rw [mulVec_mulVec, ← gmg_congruence_mul_transpose_jac hJR hG, mulVec_mulVec]
  have h2 : (gmgBasis J R φ Dφ x_r)ᵀ *ᵥ (B *ᵥ u) = ((gmgBasis J R φ Dφ x_r)ᵀ * B) *ᵥ u :=
    mulVec_mulVec u _ B
  rw [h1, h2, sub_sub, sub_eq_zero]

end NonsingularProjection

/-- Reconstructed full-order port output $\check{y}(x_r) = B^\top \nabla\mathcal{H}(\varphi(x_r))$
evaluated at the approximated state $\tilde{x} = \varphi(x_r)$. -/
def gmgReducedOutput {N r m : Type*} [Fintype N]
    (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ)) (φ : (r → ℝ) → (N → ℝ)) (x_r : r → ℝ) : m → ℝ :=
  Bᵀ *ᵥ gradH (φ x_r)

/-- Definitional expansion of `gmgReducedOutput`. -/
theorem gmgReducedOutput_def {N r m : Type*} [Fintype N]
    (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ)) (φ : (r → ℝ) → (N → ℝ)) (x_r : r → ℝ) :
    gmgReducedOutput B gradH φ x_r = Bᵀ *ᵥ gradH (φ x_r) := by rfl

@[simp, grind =] theorem gmgReducedOutput_apply {N r m : Type*} [Fintype N]
    (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ)) (φ : (r → ℝ) → (N → ℝ)) (x_r : r → ℝ) :
    gmgReducedOutput B gradH φ x_r = Bᵀ *ᵥ gradH (φ x_r) := by rfl

end NonlinearGMG

/-! ### 2. Linear GMG Reduction and Structure Preservation -/

section LinearGMG

section LinearDefs

variable {N r m : Type*} [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r]

/-- Pointwise GMG nonsingularity condition for a linear state approximation $\varphi(x_r) = V x_r$:
$\det(V^\top (J(V x_r) - R(V x_r))^{-\top} V) \neq 0$. -/
def IsLinGmgNonsingularAt (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) : Prop :=
  (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det ≠ 0

/-- Definitional expansion of `IsLinGmgNonsingularAt`. -/
theorem isLinGmgNonsingularAt_def (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    IsLinGmgNonsingularAt J R V x_r ↔
      (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det ≠ 0 := by rfl

@[simp, grind =] theorem isLinGmgNonsingularAt_iff {J R : (N → ℝ) → Matrix N N ℝ}
    {V : Matrix N r ℝ} {x_r : r → ℝ} :
    IsLinGmgNonsingularAt J R V x_r ↔
      (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det ≠ 0 := by rfl

/-- Global GMG nonsingularity condition for a linear basis $V \in \mathbb{R}^{N \times r}$. -/
def IsLinGmgNonsingular (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) : Prop :=
  ∀ x_r, (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det ≠ 0

/-- Definitional expansion of `IsLinGmgNonsingular`. -/
theorem isLinGmgNonsingular_def (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) :
    IsLinGmgNonsingular J R V ↔
      ∀ x_r, (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det ≠ 0 := by rfl

@[simp, grind =] theorem isLinGmgNonsingular_iff {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ} :
    IsLinGmgNonsingular J R V ↔
      ∀ x_r, (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det ≠ 0 := by rfl

/-- Equivalence between `IsLinGmgNonsingular J R V` and `IsGmgNonsingular` for
$\varphi(z) = V z$. -/
theorem isLinGmgNonsingular_iff_isGmgNonsingular
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) :
    IsLinGmgNonsingular J R V ↔ IsGmgNonsingular J R (fun z ↦ V *ᵥ z) (fun _ ↦ V) := by rfl

/-- Linear GMG test basis $\mathcal{W}(x_r) = (J(V x_r) - R(V x_r))^{-\top} V
(V^\top (J(V x_r) - R(V x_r))^{-\top} V)^{-1}$. -/
noncomputable def linGmgBasis (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ)
    (x_r : r → ℝ) : Matrix N r ℝ :=
  ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V * (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V)⁻¹

/-- Definitional expansion of `linGmgBasis`. -/
theorem linGmgBasis_def (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    linGmgBasis J R V x_r =
      ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V *
        (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V)⁻¹ := by rfl

/-- Identification of `linGmgBasis` with `gmgBasis` for $\varphi(z) = V z$. -/
theorem linGmgBasis_eq_gmgBasis (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    linGmgBasis J R V x_r = gmgBasis J R (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r := by rfl

/-- Reduced interconnection matrix $\check{J}(x_r) =
\mathcal{W}(x_r)^\top J(V x_r) \mathcal{W}(x_r)$ for linear GMG reduction. -/
noncomputable def linGmgReducedJ (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ)
    (x_r : r → ℝ) : Matrix r r ℝ :=
  (linGmgBasis J R V x_r)ᵀ * J (V *ᵥ x_r) * linGmgBasis J R V x_r

/-- Definitional expansion of `linGmgReducedJ`. -/
theorem linGmgReducedJ_def (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    linGmgReducedJ J R V x_r = (linGmgBasis J R V x_r)ᵀ * J (V *ᵥ x_r) * linGmgBasis J R V x_r :=
  by rfl

/-- Identification of `linGmgReducedJ` with `gmgReducedJ` for $\varphi(z) = V z$. -/
theorem linGmgReducedJ_eq_gmgReducedJ (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ)
    (x_r : r → ℝ) : linGmgReducedJ J R V x_r = gmgReducedJ J R (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r :=
  by rfl

/-- Reduced dissipation matrix $\check{R}(x_r) = \mathcal{W}(x_r)^\top R(V x_r) \mathcal{W}(x_r)$
for linear GMG reduction. -/
noncomputable def linGmgReducedR (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ)
    (x_r : r → ℝ) : Matrix r r ℝ :=
  (linGmgBasis J R V x_r)ᵀ * R (V *ᵥ x_r) * linGmgBasis J R V x_r

/-- Definitional expansion of `linGmgReducedR`. -/
theorem linGmgReducedR_def (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    linGmgReducedR J R V x_r = (linGmgBasis J R V x_r)ᵀ * R (V *ᵥ x_r) * linGmgBasis J R V x_r :=
  by rfl

/-- Identification of `linGmgReducedR` with `gmgReducedR` for $\varphi(z) = V z$. -/
theorem linGmgReducedR_eq_gmgReducedR (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ)
    (x_r : r → ℝ) : linGmgReducedR J R V x_r = gmgReducedR J R (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r :=
  by rfl

/-- Projected port matrix $\check{B}(x_r) = \mathcal{W}(x_r)^\top B$ of linear GMG reduction. -/
noncomputable def linGmgPortB (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (B : Matrix N m ℝ)
    (x_r : r → ℝ) : Matrix r m ℝ := (linGmgBasis J R V x_r)ᵀ * B

/-- Definitional expansion of `linGmgPortB`. -/
theorem linGmgPortB_def (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (B : Matrix N m ℝ)
    (x_r : r → ℝ) : linGmgPortB J R V B x_r = (linGmgBasis J R V x_r)ᵀ * B := by rfl

/-- Biorthogonality $\mathcal{W}(x_r)^\top V = I_r$ for `linGmgBasis`. -/
theorem linGmgBasis_transpose_mul {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ} {x_r : r → ℝ}
    (hG : IsLinGmgNonsingularAt J R V x_r) : (linGmgBasis J R V x_r)ᵀ * V = 1 := by
  rw [linGmgBasis_eq_gmgBasis]
  exact gmgBasis_transpose_mul_jac (φ := fun z ↦ V *ᵥ z) (Dφ := fun _ ↦ V) hG

/-- Inverse-pencil formula $\check{J}(x_r) - \check{R}(x_r) =
(V^\top (J(V x_r) - R(V x_r))^{-1} V)^{-1}$ for linear GMG reduction. -/
theorem linGmg_reduced_sub_eq_inv_pencil {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ}
    {x_r : r → ℝ} (hJR : (J (V *ᵥ x_r) - R (V *ᵥ x_r)).det ≠ 0)
    (hG : IsLinGmgNonsingularAt J R V x_r) :
    linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r =
      (Vᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹ * V)⁻¹ := by
  rw [linGmgReducedJ_eq_gmgReducedJ, linGmgReducedR_eq_gmgReducedR]
  exact gmg_reduced_sub_eq_inv_pencil (φ := fun z ↦ V *ᵥ z) (Dφ := fun _ ↦ V) hJR hG

/-- Nonsingularity $\det(\check{J}(x_r) - \check{R}(x_r)) \neq 0$ for linear GMG reduction. -/
theorem linGmg_reduced_sub_det_ne_zero {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ}
    {x_r : r → ℝ} (hJR : (J (V *ᵥ x_r) - R (V *ᵥ x_r)).det ≠ 0)
    (hG : IsLinGmgNonsingularAt J R V x_r) :
    (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r).det ≠ 0 := by
  rw [linGmgReducedJ_eq_gmgReducedJ, linGmgReducedR_eq_gmgReducedR]
  exact gmg_reduced_sub_det_ne_zero (φ := fun z ↦ V *ᵥ z) (Dφ := fun _ ↦ V) hJR hG

end LinearDefs

/-- Reduced Hamiltonian $\check{\mathcal{H}}(x_r) = \mathcal{H}(V x_r)$ for linear GMG reduction. -/
def linGmgHamiltonian {N r : Type*} [Fintype r]
    (H : (N → ℝ) → ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) : ℝ := H (V *ᵥ x_r)

/-- Definitional expansion of `linGmgHamiltonian`. -/
theorem linGmgHamiltonian_def {N r : Type*} [Fintype r]
    (H : (N → ℝ) → ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) : linGmgHamiltonian H V x_r = H (V *ᵥ x_r) :=
  by rfl

@[simp, grind =] theorem linGmgHamiltonian_apply {N r : Type*} [Fintype r]
    (H : (N → ℝ) → ℝ) (V : Matrix N r ℝ) (x_r : r → ℝ) : linGmgHamiltonian H V x_r = H (V *ᵥ x_r) :=
  by rfl

/-- Reduced Hamiltonian gradient $\nabla\check{\mathcal{H}}(x_r) = V^\top \nabla\mathcal{H}(V x_r)$
for linear GMG reduction. -/
def linGmgGradH {N r : Type*} [Fintype N] [Fintype r]
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) : r → ℝ := Vᵀ *ᵥ gradH (V *ᵥ x_r)

/-- Definitional expansion of `linGmgGradH`. -/
theorem linGmgGradH_def {N r : Type*} [Fintype N] [Fintype r]
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    linGmgGradH gradH V x_r = Vᵀ *ᵥ gradH (V *ᵥ x_r) := by rfl

@[simp, grind =] theorem linGmgGradH_apply {N r : Type*} [Fintype N] [Fintype r]
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) :
    linGmgGradH gradH V x_r = Vᵀ *ᵥ gradH (V *ᵥ x_r) := by rfl

/-- Reduced initial state $\check{x}(0) = V^\dagger x_0$ defined via `V.pinv`. -/
noncomputable def linGmgInitialState {N r : Type*} [Fintype N] [Fintype r]
    (V : Matrix N r ℝ) (x₀ : N → ℝ) : r → ℝ := V.pinv *ᵥ x₀

/-- Definitional expansion of `linGmgInitialState`. -/
theorem linGmgInitialState_def {N r : Type*} [Fintype N] [Fintype r]
    (V : Matrix N r ℝ) (x₀ : N → ℝ) : linGmgInitialState V x₀ = V.pinv *ᵥ x₀ := by rfl

@[simp, grind =] theorem linGmgInitialState_apply {N r : Type*} [Fintype N] [Fintype r]
    (V : Matrix N r ℝ) (x₀ : N → ℝ) : linGmgInitialState V x₀ = V.pinv *ᵥ x₀ := by rfl

/-- Column-space inclusion $\mathrm{span}(B) \subseteq \mathrm{span}(V)$ holds if and only if
$B = V C$ for some coefficient matrix $C \in \mathbb{R}^{r \times m}$. -/
theorem range_mulVecLin_le_iff_exists_mul {N r m : Type*} [Fintype r] [Fintype m]
    (B : Matrix N m ℝ) (V : Matrix N r ℝ) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin ↔ ∃ C : Matrix r m ℝ, V * C = B := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcol : ∀ j : m, ∃ c : r → ℝ, V *ᵥ c = B *ᵥ Pi.single j 1 := fun j ↦
      LinearMap.mem_range.mp (h (LinearMap.mem_range_self B.mulVecLin (Pi.single j 1)))
    choose c hc using hcol
    refine ⟨Matrix.of fun k j ↦ c j k, ?_⟩
    ext i j
    have hcj : (Matrix.of fun k l ↦ c l k) *ᵥ Pi.single j (1 : ℝ) = c j := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmul : ((V * Matrix.of fun k l ↦ c l k) *ᵥ Pi.single j (1 : ℝ)) i =
        (B *ᵥ Pi.single j (1 : ℝ)) i := by rw [← mulVec_mulVec, hcj, hc j]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hmul
  · rintro ⟨C, rfl⟩ y ⟨u, rfl⟩
    exact ⟨C *ᵥ u, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]⟩

/-- Under $\mathrm{span}(B) \subseteq \mathrm{span}(V)$, the Moore--Penrose pseudoinverse
projection reproduces $B$ identically: $V (V^\dagger B) = B$. -/
theorem linGmg_mul_pinv_mul_eq {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
    {B : Matrix N m ℝ} {V : Matrix N r ℝ}
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    V * (V.pinv * B) = B := by
  obtain ⟨C, rfl⟩ := (range_mulVecLin_le_iff_exists_mul B V).mp hBV
  calc V * (V.pinv * (V * C)) = (V * V.pinv * V) * C := by simp only [Matrix.mul_assoc]
    _ = V * C := by rw [Matrix.mul_pinv_mul_self]

private lemma mulVec_injective_of_det_transpose_mul_mul_ne_zero {N r : Type*}
    [Fintype N] [Fintype r] [DecidableEq r]
    {V : Matrix N r ℝ} {M : Matrix N N ℝ} (hdet : (Vᵀ * M * V).det ≠ 0) :
    Function.Injective V.mulVec := by
  have hunit : IsUnit (Vᵀ * M * V).det := isUnit_iff_ne_zero.mpr hdet
  intro z₁ z₂ hz
  have hsub : V *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, hz, sub_self]
  have hMv : (Vᵀ * M * V) *ᵥ (z₁ - z₂) = 0 := by
    rw [← mulVec_mulVec, hsub, mulVec_zero]
  have hz0 : z₁ - z₂ = 0 := by
    calc z₁ - z₂ = ((Vᵀ * M * V)⁻¹ * (Vᵀ * M * V)) *ᵥ (z₁ - z₂) := by
          rw [Matrix.nonsing_inv_mul _ hunit, one_mulVec]
      _ = (Vᵀ * M * V)⁻¹ *ᵥ ((Vᵀ * M * V) *ᵥ (z₁ - z₂)) := by rw [mulVec_mulVec]
      _ = 0 := by rw [hMv, mulVec_zero]
  exact sub_eq_zero.mp hz0

/-- Global linear GMG nonsingularity `IsLinGmgNonsingular J R V` implies that `V` has full column
rank (`Function.Injective V.mulVec`). -/
theorem mulVec_injective_of_isLinGmgNonsingular {N r : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r]
    {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ} (hG : IsLinGmgNonsingular J R V) :
    Function.Injective V.mulVec :=
  mulVec_injective_of_det_transpose_mul_mul_ne_zero (hG 0)

private lemma pinv_mul_self_of_mulVec_injective {N r : Type*}
    [Fintype N] [Fintype r] [DecidableEq r]
    {V : Matrix N r ℝ} (hV : Function.Injective V.mulVec) : V.pinv * V = 1 := by
  have hunit : IsUnit (Vᴴ * V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hV)
  rw [Matrix.pinv_eq_of_mulVec_injective hV, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

/-- Whenever `IsLinGmgNonsingularAt J R V x_r` holds and $V C = B$, the projected port matrix
`linGmgPortB J R V B x_r` equals the state-independent matrix $C$. -/
theorem linGmgPortB_eq_of_mul_eq {N r m : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r]
    {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ} {B : Matrix N m ℝ}
    {C : Matrix r m ℝ} {x_r : r → ℝ}
    (hG : IsLinGmgNonsingularAt J R V x_r) (hVC : V * C = B) :
    linGmgPortB J R V B x_r = C := by
  rw [linGmgPortB_def, ← hVC, ← Matrix.mul_assoc, linGmgBasis_transpose_mul hG, Matrix.one_mul]

/-- Under $\mathrm{span}(B) \subseteq \mathrm{span}(V)$ and `IsLinGmgNonsingular J R V`, the
reduced port matrix $\check{B}(x_r) = \mathcal{W}(x_r)^\top B$ equals the constant matrix
$V^\dagger B$ for all $x_r \in \mathbb{R}^r$. -/
theorem linGmgPortB_eq_pinv_mul {N r m : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ} {B : Matrix N m ℝ}
    (hG : IsLinGmgNonsingular J R V)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin) (x_r : r → ℝ) :
    linGmgPortB J R V B x_r = V.pinv * B :=
  linGmgPortB_eq_of_mul_eq (hG x_r) (linGmg_mul_pinv_mul_eq hBV)

/-- Collocated power-conjugate output identity: under $\mathrm{span}(B) \subseteq \mathrm{span}(V)$,
$(V^\dagger B)^\top \nabla\check{\mathcal{H}}(x_r) = B^\top \nabla\mathcal{H}(V x_r)$. -/
theorem linGmg_output_eq_collocated {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
    {B : Matrix N m ℝ} {V : Matrix N r ℝ} (gradH : (N → ℝ) → (N → ℝ))
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin) (x_r : r → ℝ) :
    (V.pinv * B)ᵀ *ᵥ linGmgGradH gradH V x_r = Bᵀ *ᵥ gradH (V *ᵥ x_r) := by
  rw [linGmgGradH_apply, mulVec_mulVec, ← transpose_mul, linGmg_mul_pinv_mul_eq hBV]

/-- Equality of the collocated reduced output $\check{B}(x_r)^\top \nabla\check{\mathcal{H}}(x_r)$
and `gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r` under $\mathrm{span}(B) \subseteq
\mathrm{span}(V)$ and `IsLinGmgNonsingular J R V`. -/
theorem linGmgPortB_output_eq_gmgReducedOutput {N r m : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ} {V : Matrix N r ℝ}
    (gradH : (N → ℝ) → (N → ℝ)) (hG : IsLinGmgNonsingular J R V)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin) (x_r : r → ℝ) :
    (linGmgPortB J R V B x_r)ᵀ *ᵥ linGmgGradH gradH V x_r =
      gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r := by
  rw [linGmgPortB_eq_pinv_mul hG hBV x_r, linGmg_output_eq_collocated gradH hBV x_r,
    gmgReducedOutput_apply]

/-- Normal-equation least-squares optimality of `linGmgInitialState V x₀`:
$(V^\top V)(V^\dagger x_0) = V^\top x_0$. -/
theorem linGmgInitialState_normal_eq {N r : Type*} [Fintype N] [Fintype r]
    (V : Matrix N r ℝ) (x₀ : N → ℝ) : (Vᵀ * V) *ᵥ linGmgInitialState V x₀ = Vᵀ *ᵥ x₀ := by
  simpa only [linGmgInitialState_apply, conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_mulVec_pinv V x₀

/-- Exact reconstruction $V \check{x}(0) = x_0$ of `linGmgInitialState V x₀` whenever
$x_0 \in \mathrm{range}(V)$. -/
theorem linGmgInitialState_exact_of_mem_range {N r : Type*} [Fintype N] [Fintype r]
    (V : Matrix N r ℝ) {x₀ : N → ℝ} (hx₀ : x₀ ∈ LinearMap.range V.mulVecLin) :
    V *ᵥ linGmgInitialState V x₀ = x₀ := by
  rw [linGmgInitialState_apply]
  exact (Matrix.isMoorePenroseInverse_pinv V).isInnerInverse.exists_mulVec_eq_iff.mp
    (LinearMap.mem_range.mp hx₀)

private lemma linGmg_residual_vanish_iff_aux {N r m : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) {V : Matrix N r ℝ} {x_r dx_r : r → ℝ} {u : m → ℝ}
    (hJR : (J (V *ᵥ x_r) - R (V *ᵥ x_r)).det ≠ 0)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hG : IsLinGmgNonsingularAt J R V x_r) :
    (linGmgBasis J R V x_r)ᵀ *ᵥ
        gmgResidual J R B gradH (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r dx_r u = 0 ↔
      dx_r = (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r) *ᵥ
          linGmgGradH gradH V x_r + (V.pinv * B) *ᵥ u := by
  have h1 := gmg_residual_vanish_iff (φ := fun z ↦ V *ᵥ z) (Dφ := fun _ ↦ V)
    (x_r := x_r) (dx_r := dx_r) (u := u) B gradH hJR hG
  rw [← linGmgBasis_eq_gmgBasis, ← linGmgReducedJ_eq_gmgReducedJ,
    ← linGmgReducedR_eq_gmgReducedR, ← linGmgGradH_apply, ← linGmgPortB_def,
    linGmgPortB_eq_of_mul_eq hG (linGmg_mul_pinv_mul_eq hBV)] at h1
  exact h1

/-- Structure-preserving linear GMG reduction of a state-dependent port-Hamiltonian system:
given skew-symmetric $J(x)$, positive semidefinite $R(x)$, differentiable Hamiltonian $\mathcal{H}$
with gradient $\nabla\mathcal{H}$ and global lower-bound equilibrium $x_e$, nonsingular
$J(x) - R(x)$, port-subspace inclusion $\mathrm{span}(B) \subseteq \mathrm{span}(V)$, and
`IsLinGmgNonsingular J R V`, the reduced system preserves skew-symmetry of $\check{J}$, positive
semidefiniteness of $\check{R}$, nonsingularity of $\check{J} - \check{R}$, exact gradient chain
rule for $\check{\mathcal{H}}$, boundedness below by $\mathcal{H}(x_e)$, state-independence of
$\check{B} = V^\dagger B$, collocated output equivalence, Petrov--Galerkin residual equivalence,
and least-squares initial-state projection. -/
theorem linGmg_structure_preservation_bddBelow {N r m : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r] [Fintype m]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (H : (N → ℝ) → ℝ) (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x₀ : N → ℝ)
    (hJ : ∀ x, (J x)ᵀ = -J x) (hR : ∀ x, (R x).PosSemidef)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (hmin : ∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x)
    (hJR : ∀ x, (J x - R x).det ≠ 0)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hG : IsLinGmgNonsingular J R V) :
    (∀ x_r, (linGmgReducedJ J R V x_r)ᵀ = -linGmgReducedJ J R V x_r) ∧
      (∀ x_r, (linGmgReducedR J R V x_r).PosSemidef) ∧
      (∀ x_r, (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r).det ≠ 0) ∧
      (∀ x_r, HasFDerivAt (linGmgHamiltonian H V)
        (Dynamics.dotProductCLM (linGmgGradH gradH V x_r)) x_r) ∧
      (∃ x_e, gradH x_e = 0 ∧ (∀ x_r, H x_e ≤ linGmgHamiltonian H V x_r) ∧
        (∀ z_e, V *ᵥ z_e = x_e → linGmgGradH gradH V z_e = 0 ∧
          ∀ x_r, linGmgHamiltonian H V z_e ≤ linGmgHamiltonian H V x_r)) ∧
      BddBelow (Set.range (linGmgHamiltonian H V)) ∧
      (∀ x_r, linGmgPortB J R V B x_r = V.pinv * B) ∧
      (∀ x_r, (V.pinv * B)ᵀ *ᵥ linGmgGradH gradH V x_r = Bᵀ *ᵥ gradH (V *ᵥ x_r)) ∧
      (∀ x_r dx_r u,
        (linGmgBasis J R V x_r)ᵀ *ᵥ
            gmgResidual J R B gradH (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r dx_r u = 0 ↔
          dx_r = (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r) *ᵥ
              linGmgGradH gradH V x_r + (V.pinv * B) *ᵥ u) ∧
      ((Vᵀ * V) *ᵥ linGmgInitialState V x₀ = Vᵀ *ᵥ x₀ ∧
        (x₀ ∈ LinearMap.range V.mulVecLin → V *ᵥ linGmgInitialState V x₀ = x₀)) := by
  obtain ⟨x_e, hgrad_xe, hle_xe⟩ := hmin
  refine ⟨?_, ?_, ?_, ?_, ⟨x_e, hgrad_xe, fun x_r ↦ hle_xe (V *ᵥ x_r), ?_⟩,
    ⟨H x_e, ?_⟩, linGmgPortB_eq_pinv_mul hG hBV, linGmg_output_eq_collocated gradH hBV,
    fun x_r dx_r u ↦ linGmg_residual_vanish_iff_aux B gradH (hJR (V *ᵥ x_r)) hBV (hG x_r),
    ⟨linGmgInitialState_normal_eq V x₀, linGmgInitialState_exact_of_mem_range V⟩⟩
  · intro x_r; rw [linGmgReducedJ_def]
    exact Dynamics.congruence_skewSymm (hJ (V *ᵥ x_r)) (linGmgBasis J R V x_r)
  · intro x_r; rw [linGmgReducedR_def]
    exact Dynamics.congruence_posSemidef (hR (V *ᵥ x_r)) (linGmgBasis J R V x_r)
  · exact fun x_r ↦ linGmg_reduced_sub_det_ne_zero (hJR (V *ᵥ x_r)) (hG x_r)
  · exact fun x_r ↦ Dynamics.hasFDerivAt_comp_mulVec V x_r (hH (V *ᵥ x_r))
  · intro z_e hz_e; refine ⟨?_, fun x_r ↦ ?_⟩
    · rw [linGmgGradH_apply, hz_e, hgrad_xe, mulVec_zero]
    · rw [linGmgHamiltonian_apply, linGmgHamiltonian_apply, hz_e]; exact hle_xe (V *ᵥ x_r)
  · rintro _ ⟨x_r, rfl⟩; exact hle_xe (V *ᵥ x_r)

/-- Preservation of the equilibrium-minimum Hamiltonian condition when a full-order minimizing
equilibrium $x_e$ lies in $\mathrm{range}(V)$. -/
theorem linGmg_hasMinimumCondition_of_mem_range {N r : Type*} [Fintype N] [Fintype r]
    {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N r ℝ} {x_e : N → ℝ}
    (hgrad : gradH x_e = 0) (hle : ∀ x, H x_e ≤ H x)
    (hrange : x_e ∈ LinearMap.range V.mulVecLin) :
    ∃ z_e : r → ℝ, linGmgGradH gradH V z_e = 0 ∧
      ∀ z : r → ℝ, linGmgHamiltonian H V z_e ≤ linGmgHamiltonian H V z := by
  obtain ⟨z_e, hz_e⟩ := LinearMap.mem_range.mp hrange
  rw [mulVecLin_apply] at hz_e
  refine ⟨z_e, ?_, fun z ↦ ?_⟩
  · rw [linGmgGradH_apply, hz_e, hgrad, mulVec_zero]
  · rw [linGmgHamiltonian_apply, linGmgHamiltonian_apply, hz_e]; exact hle (V *ᵥ z)

private lemma tendsto_cocompact_mulVec_of_injective {N r : Type*} [Finite N] [Fintype r]
    {V : Matrix N r ℝ} (hV : Function.Injective V.mulVec) :
    Filter.Tendsto (fun z ↦ V *ᵥ z) (Filter.cocompact (r → ℝ)) (Filter.cocompact (N → ℝ)) := by
  classical
  have := Fintype.ofFinite N
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  have hcont : Continuous (fun x : N → ℝ ↦ V.pinv *ᵥ x) :=
    continuous_const.matrix_mulVec continuous_id
  refine Filter.mem_cocompact.mpr ⟨(fun x ↦ V.pinv *ᵥ x) '' K,
    hK.image hcont, fun z hz ↦ hKs fun hVz ↦ hz ?_⟩
  refine ⟨V *ᵥ z, hVz, ?_⟩
  change V.pinv *ᵥ (V *ᵥ z) = z
  rw [mulVec_mulVec, pinv_mul_self_of_mulVec_injective hV, one_mulVec]

/-- Preservation of the equilibrium-minimum Hamiltonian condition under coercivity of $\mathcal{H}$
($\mathcal{H}(x) \to +\infty$ along `Filter.cocompact`) and `IsLinGmgNonsingular J R V`, without
requiring $x_e \in \mathrm{range}(V)$. -/
theorem linGmg_hasMinimumCondition_of_coercive {N r : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r]
    {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N r ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (hcoerc : Filter.Tendsto H (Filter.cocompact (N → ℝ)) Filter.atTop)
    (hG : IsLinGmgNonsingular J R V) :
    ∃ z_e : r → ℝ, linGmgGradH gradH V z_e = 0 ∧
      ∀ z : r → ℝ, linGmgHamiltonian H V z_e ≤ linGmgHamiltonian H V z := by
  have hV : Function.Injective V.mulVec := mulVec_injective_of_isLinGmgNonsingular hG
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt
  have hHr_cont : Continuous (linGmgHamiltonian H V) :=
    hH_cont.comp (continuous_const.matrix_mulVec continuous_id)
  have hHr_coerc : Filter.Tendsto (linGmgHamiltonian H V) (Filter.cocompact (r → ℝ)) Filter.atTop :=
    hcoerc.comp (tendsto_cocompact_mulVec_of_injective hV)
  obtain ⟨z_e, hz_min⟩ := hHr_cont.exists_forall_le hHr_coerc
  have hloc : IsLocalMin (linGmgHamiltonian H V) z_e := Filter.Eventually.of_forall hz_min
  have hfderiv : HasFDerivAt (linGmgHamiltonian H V)
      (Dynamics.dotProductCLM (linGmgGradH gradH V z_e)) z_e :=
    Dynamics.hasFDerivAt_comp_mulVec V z_e (hH (V *ᵥ z_e))
  have hclm0 : Dynamics.dotProductCLM (linGmgGradH gradH V z_e) = 0 :=
    hloc.hasFDerivAt_eq_zero hfderiv
  have hdot0 : linGmgGradH gradH V z_e ⬝ᵥ linGmgGradH gradH V z_e = 0 := by
    simpa only [Dynamics.dotProductCLM_apply, zero_apply] using
      DFunLike.congr_fun hclm0 (linGmgGradH gradH V z_e)
  exact ⟨z_e, dotProduct_self_eq_zero.mp hdot0, hz_min⟩

/-- Instantaneous power balance along any differentiable reduced trajectory $x_r$ solving the
linear GMG Petrov--Galerkin equation:
$\frac{\mathrm{d}}{\mathrm{d}t}\check{\mathcal{H}}(x_r(t)) =
\check{y}(t)^\top u(t) - \nabla\check{\mathcal{H}}(x_r(t))^\top \check{R}(x_r(t))
\nabla\check{\mathcal{H}}(x_r(t))$. -/
theorem linGmg_hasDerivAt_hamiltonian {N r m : Type*}
    [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r] [Fintype m]
    {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ}
    {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N r ℝ}
    {x_r : ℝ → r → ℝ} {dx_r : r → ℝ} {u : ℝ → m → ℝ} {t : ℝ}
    (hJ : (J (V *ᵥ x_r t))ᵀ = -J (V *ᵥ x_r t))
    (hH : HasFDerivAt H (Dynamics.dotProductCLM (gradH (V *ᵥ x_r t))) (V *ᵥ x_r t))
    (hJR : (J (V *ᵥ x_r t) - R (V *ᵥ x_r t)).det ≠ 0)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hG : IsLinGmgNonsingularAt J R V (x_r t)) (hx : HasDerivAt x_r dx_r t)
    (hres : (linGmgBasis J R V (x_r t))ᵀ *ᵥ
      gmgResidual J R B gradH (fun z ↦ V *ᵥ z) (fun _ ↦ V) (x_r t) dx_r (u t) = 0) :
    HasDerivAt (fun τ ↦ linGmgHamiltonian H V (x_r τ))
      (gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) (x_r t) ⬝ᵥ u t -
        linGmgGradH gradH V (x_r t) ⬝ᵥ
          linGmgReducedR J R V (x_r t) *ᵥ linGmgGradH gradH V (x_r t)) t := by
  have hdx : dx_r = Dynamics.phVectorField (linGmgReducedJ J R V (x_r t))
      (linGmgReducedR J R V (x_r t)) (V.pinv * B) (linGmgGradH gradH V) (x_r t) (u t) := by
    rw [Dynamics.phVectorField_def]
    exact (linGmg_residual_vanish_iff_aux B gradH hJR hBV hG).mp hres
  have hskew : (linGmgReducedJ J R V (x_r t))ᵀ = -linGmgReducedJ J R V (x_r t) := by
    rw [linGmgReducedJ_def]; exact Dynamics.congruence_skewSymm hJ (linGmgBasis J R V (x_r t))
  have hbal := Dynamics.dotProduct_gradH_phVectorField (R := linGmgReducedR J R V (x_r t))
    hskew (V.pinv * B) (linGmgGradH gradH V) (x_r t) (u t)
  rw [Dynamics.phOutput_def, linGmg_output_eq_collocated gradH hBV (x_r t),
    ← gmgReducedOutput_apply] at hbal
  rw [← hbal, ← hdx]
  exact Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hx
    (Dynamics.hasFDerivAt_comp_mulVec V (x_r t) hH)

end LinearGMG

/-! ### 3. Counterexamples Documenting Source Statement Discrepancies -/

section ErrataCounterexamples

private def errata1JMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, -2, 0]]

private noncomputable def errata1JInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -(1 / 2 : ℝ)], ![0, 0, (1 / 2 : ℝ), 0]]

private def errata1V : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 0], ![0, -2]]

private def errata1B : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![1], ![0], ![1], ![0]]

private lemma errata1JMat_mul_inv : errata1JMat * errata1JInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [errata1JMat, errata1JInv, Matrix.mul_apply, Fin.sum_univ_four]

private lemma det_block_skew_fin4 (a b : ℝ) :
    (Matrix.of ![![0, a, 0, 0], ![-a, 0, 0, 0], ![0, 0, 0, b], ![0, 0, -b, 0]]).det =
      a ^ 2 * b ^ 2 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hdet := Matrix.det_fromBlocks_zero₂₁
    (Matrix.of ![![(0 : ℝ), a], ![-a, 0]]) (0 : Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.of ![![(0 : ℝ), b], ![-b, 0]])
  have hsub :
      (Matrix.fromBlocks (Matrix.of ![![(0 : ℝ), a], ![-a, 0]]) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![(0 : ℝ), b], ![-b, 0]])).submatrix
        e.symm e.symm =
      Matrix.of ![![0, a, 0, 0], ![-a, 0, 0, 0], ![0, 0, 0, b], ![0, 0, -b, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self, hdet]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma errata1JMat_det : errata1JMat.det = 4 := by
  calc errata1JMat.det = 1 ^ 2 * 2 ^ 2 := det_block_skew_fin4 1 2
    _ = 4 := by norm_num

private lemma hasFDerivAt_half_dotProduct_self {n : Type*} [Fintype n] (x : n → ℝ) :
    HasFDerivAt (fun y : n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ y)) (Dynamics.dotProductCLM x) x := by
  classical
  simpa only [one_mulVec] using
    Dynamics.hasFDerivAt_quadraticForm (Matrix.transpose_one (n := n) (α := ℝ)) x

private lemma half_dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ (1 / 2 : ℝ) * (x ⬝ᵥ x) := by
  refine mul_nonneg (by norm_num) ?_; simpa only [star_trivial] using dotProduct_self_star_nonneg x

/-- Counterexample on $N = 4$, $r = 2$, $m = 1$ satisfying all full-order port-Hamiltonian
standing assumptions and $\mathrm{span}(B) \subseteq \mathrm{span}(V)$ for which
$\det(V^\top (J(V x_r) - R(V x_r)) V) = 9 \neq 0$, whereas
$V^\top (J(V x_r) - R(V x_r))^{-\top} V = 0$ is singular and every candidate basis of the form
$W = (J - R)^{-\top} V G$ produces $W^\top (J - R) W = 0$. -/
theorem errata_nonsingular_without_inv_transpose_counterexample :
    ∃ (J R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 1) ℝ)
      (H : (Fin 4 → ℝ) → ℝ) (gradH : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (V : Matrix (Fin 4) (Fin 2) ℝ),
      (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      (∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x) ∧
      (∀ x, (J x - R x).det = 4 ∧ (J x - R x).det ≠ 0) ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin ∧
      (∀ x_r, (Vᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r)) * V).det = 9 ∧
        (Vᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r)) * V).det ≠ 0) ∧
      (∀ x_r, Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V = 0 ∧
        (Vᵀ * ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V).det = 0) ∧
      (∀ x_r (G : Matrix (Fin 2) (Fin 2) ℝ),
        let W := ((J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹)ᵀ * V * G
        Wᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r)) * W = 0) := by
  have hinv : errata1JMat⁻¹ = errata1JInv := Matrix.inv_eq_right_inv errata1JMat_mul_inv
  have hzero : errata1Vᵀ * errata1JInvᵀ * errata1V = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errata1V, errata1JInv, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  refine ⟨fun _ ↦ errata1JMat, fun _ ↦ 0, errata1B, fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ x), id, errata1V,
    fun _ ↦ ?_, fun _ ↦ Matrix.PosSemidef.zero, hasFDerivAt_half_dotProduct_self,
    ⟨0, rfl, fun x ↦ ?_⟩, fun _ ↦ ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ G ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [errata1JMat]
  · simpa only [dotProduct_zero, mul_zero] using half_dotProduct_self_nonneg x
  · rw [sub_zero, errata1JMat_det]; exact ⟨rfl, by norm_num⟩
  · refine (range_mulVecLin_le_iff_exists_mul errata1B errata1V).mpr ⟨Matrix.of ![![1], ![0]], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errata1V, errata1B, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [sub_zero]
    have hprod : errata1Vᵀ * errata1JMat * errata1V = Matrix.of ![![(0 : ℝ), -3], ![3, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [errata1V, errata1JMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    rw [hprod]; norm_num [Matrix.det_fin_two]
  · rw [sub_zero, hinv]; exact ⟨hzero, by rw [hzero, Matrix.det_zero]⟩
  · dsimp only; rw [sub_zero]
    have hunit : IsUnit errata1JMat.det := by rw [errata1JMat_det]; norm_num
    calc (errata1JMat⁻¹ᵀ * errata1V * G)ᵀ * errata1JMat * (errata1JMat⁻¹ᵀ * errata1V * G)
        = Gᵀ * errata1Vᵀ * (errata1JMat⁻¹ * errata1JMat) * errata1JMat⁻¹ᵀ * errata1V * G := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Gᵀ * (errata1Vᵀ * errata1JInvᵀ * errata1V) * G := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one, hinv]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- Counterexample on $N = 2$, $r = 2$, $m = 1$ satisfying all full-order port-Hamiltonian
hypotheses, $\mathrm{span}(B) \subseteq \mathrm{span}(V)$, and both literal and repaired GMG
nonsingularity, for which replacing $+\mathcal{W}(x_r)^\top B u$ by $-\mathcal{W}(x_r)^\top B u$
yields a nonzero Petrov--Galerkin projected residual and strictly violates the port-Hamiltonian
power balance and passivity inequality. -/
theorem errata_rom_minus_input_breaks_residual_and_passivity :
    ∃ (J R : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (H : (Fin 2 → ℝ) → ℝ) (gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (V : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      (∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x) ∧ (∀ x, (J x - R x).det ≠ 0) ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin ∧ IsLinGmgNonsingular J R V ∧
      (∀ x_r, (Vᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r)) * V).det ≠ 0) ∧
      (∃ (x_r : Fin 2 → ℝ) (u : Fin 1 → ℝ),
        let dx_minus := (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r) *ᵥ
            linGmgGradH gradH V x_r - ((linGmgBasis J R V x_r)ᵀ * B) *ᵥ u
        (linGmgBasis J R V x_r)ᵀ *ᵥ
          gmgResidual J R B gradH (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r dx_minus u ≠ 0) ∧
      (∃ (x_r : Fin 2 → ℝ) (u : Fin 1 → ℝ),
        let dx_minus := (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r) *ᵥ
            linGmgGradH gradH V x_r - ((linGmgBasis J R V x_r)ᵀ * B) *ᵥ u
        gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r ⬝ᵥ u -
            linGmgGradH gradH V x_r ⬝ᵥ (linGmgReducedR J R V x_r *ᵥ linGmgGradH gradH V x_r) <
          linGmgGradH gradH V x_r ⬝ᵥ dx_minus) := by
  let J₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hJ₀det : J₀.det = 1 := by norm_num [J₀, Matrix.det_fin_two]
  have hJ₀inv : J₀⁻¹ = -J₀ := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J₀, Matrix.mul_apply, Fin.sum_univ_two])
  have hJ₀skew : J₀ᵀ = -J₀ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J₀]
  have hW_one : ∀ x_r : Fin 2 → ℝ, linGmgBasis (fun _ ↦ J₀) (fun _ ↦ 0) 1 x_r = 1 := fun x_r ↦ by
    rw [linGmgBasis_def]; simp only [sub_zero, transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hT : (J₀⁻¹)ᵀ = J₀ := by rw [hJ₀inv, transpose_neg, hJ₀skew, neg_neg]
    rw [hT, Matrix.mul_nonsing_inv J₀ (by rw [hJ₀det]; norm_num)]
  refine ⟨fun _ ↦ J₀, fun _ ↦ 0, B₀, fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ x), id, 1,
    fun _ ↦ hJ₀skew, fun _ ↦ Matrix.PosSemidef.zero, hasFDerivAt_half_dotProduct_self,
    ⟨0, rfl, fun x ↦ by simpa only [dotProduct_zero, mul_zero] using half_dotProduct_self_nonneg x⟩,
    fun _ ↦ by rw [sub_zero, hJ₀det]; exact one_ne_zero,
    (range_mulVecLin_le_iff_exists_mul B₀ 1).mpr ⟨B₀, Matrix.one_mul B₀⟩,
    fun _ ↦ ?_, fun _ ↦ ?_, ⟨![1, 0], ![1], ?_⟩, ⟨![1, 0], ![-1], ?_⟩⟩
  · simp only [sub_zero, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hJ₀inv, transpose_neg, hJ₀skew, neg_neg, hJ₀det]; exact one_ne_zero
  · simp only [sub_zero, transpose_one, Matrix.one_mul, Matrix.mul_one, hJ₀det]; exact one_ne_zero
  · dsimp only; rw [hW_one, linGmgReducedJ_def, linGmgReducedR_def, hW_one, gmgResidual_def]
    intro h0; have h00 := congrFun h0 0
    norm_num [J₀, B₀, linGmgGradH_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
  · dsimp only
    rw [hW_one, linGmgReducedJ_def, linGmgReducedR_def, hW_one, gmgReducedOutput_def,
      linGmgGradH_def]
    norm_num [J₀, B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def errata3H (x : Fin 4 → ℝ) : ℝ :=
  (Real.exp (x 0) - x 2) ^ 2 + (x 2 - 1) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 + (1 / 2 : ℝ) * (x 3) ^ 2

private noncomputable def errata3GradH (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * (Real.exp (x 0) - x 2) * Real.exp (x 0), x 1, 2 * (2 * x 2 - Real.exp (x 0) - 1), x 3]

private lemma hasFDerivAt_errata3H (x : Fin 4 → ℝ) :
    HasFDerivAt errata3H (Dynamics.dotProductCLM (errata3GradH x)) x := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hp : ∀ i : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i) (p i) x := fun i ↦ (p i).hasFDerivAt
  have hexp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.exp (y 0)) (Real.exp (x 0) • p 0) x := by
    refine (HasFDerivAt.comp x (Real.hasDerivAt_exp (x 0)).hasFDerivAt (hp 0)).congr_fderiv ?_
    ext h
    simp [p, mul_comm]
  have hf1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.exp (y 0) - y 2)
      (Real.exp (x 0) • p 0 - p 2) x := hexp.sub (hp 2)
  have hf2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2 - 1) (p 2) x := by
    simpa using (hp 2).sub_const (1 : ℝ)
  have hsq1 := hf1.fun_mul hf1
  have hsq2 := hf2.fun_mul hf2
  have hsq3 := ((hp 1).fun_mul (hp 1)).const_mul (1 / 2 : ℝ)
  have hsq4 := ((hp 3).fun_mul (hp 3)).const_mul (1 / 2 : ℝ)
  have htot := ((hsq1.fun_add hsq2).fun_add hsq3).fun_add hsq4
  have heq : errata3H = fun y : Fin 4 → ℝ ↦
      ((Real.exp (y 0) - y 2) * (Real.exp (y 0) - y 2) + (y 2 - 1) * (y 2 - 1)) +
        (1 / 2 : ℝ) * (y 1 * y 1) + (1 / 2 : ℝ) * (y 3 * y 3) := by ext y; simp only [errata3H, sq]
  rw [heq]; refine htot.congr_fderiv ?_; ext h
  have hg0 : errata3GradH x 0 = 2 * (Real.exp (x 0) - x 2) * Real.exp (x 0) := rfl
  have hg1 : errata3GradH x 1 = x 1 := rfl
  have hg2 : errata3GradH x 2 = 2 * (2 * x 2 - Real.exp (x 0) - 1) := rfl
  have hg3 : errata3GradH x 3 = x 3 := rfl
  simp only [Dynamics.dotProductCLM_apply, dotProduct, Fin.sum_univ_four,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, p, smul_eq_mul,
    hg0, hg1, hg2, hg3]
  ring

/-- Counterexample on $N = 4$, $r = 2$, $m = 1$ with smooth non-coercive Hamiltonian satisfying
every full-order port-Hamiltonian hypothesis, $\mathrm{span}(B) \subseteq \mathrm{span}(V)$, and
both literal and repaired GMG nonsingularity ($\det = 1$), for which the reduced Hamiltonian
$\check{\mathcal{H}}(z) = e^{2 z_0} + 1 + \frac{1}{2} z_1^2$ has no critical point
($\nabla\check{\mathcal{H}}(z) \neq 0$ for all $z \in \mathbb{R}^2$) and attains no global minimum
on $\mathbb{R}^2$. -/
theorem errata_noncoercive_no_reduced_minimizer_counterexample :
    ∃ (J R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 1) ℝ)
      (H : (Fin 4 → ℝ) → ℝ) (gradH : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (V : Matrix (Fin 4) (Fin 2) ℝ),
      (∀ x, (J x)ᵀ = -J x) ∧ (∀ x, (R x).PosSemidef) ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      (∃ x_e, gradH x_e = 0 ∧ ∀ x, H x_e ≤ H x) ∧
      (∀ x, (J x - R x).det = 1 ∧ (J x - R x).det ≠ 0) ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin ∧ IsLinGmgNonsingular J R V ∧
      (∀ x_r, (Vᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r)) * V).det = 1) ∧
      (∀ z : Fin 2 → ℝ,
        linGmgHamiltonian H V z = Real.exp (2 * z 0) + 1 + (1 / 2 : ℝ) * (z 1) ^ 2) ∧
      (∀ z : Fin 2 → ℝ, linGmgGradH gradH V z ≠ 0) ∧
      ¬ ∃ z_e : Fin 2 → ℝ, ∀ z : Fin 2 → ℝ,
        linGmgHamiltonian H V z_e ≤ linGmgHamiltonian H V z := by
  let J₃ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
  let V₃ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  let B₃ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0], ![0]]
  have hJ₃skew : J₃ᵀ = -J₃ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J₃]
  have hJ₃inv : J₃⁻¹ = -J₃ := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J₃, Matrix.mul_apply, Fin.sum_univ_four])
  have hJ₃det : J₃.det = 1 := by simpa [J₃] using det_block_skew_fin4 1 1
  have hVJ₃V : (V₃ᵀ * J₃ * V₃).det = 1 := by
    have hprod : V₃ᵀ * J₃ * V₃ = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [V₃, J₃, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    rw [hprod]; norm_num [Matrix.det_fin_two]
  have hVz_eval : ∀ z : Fin 2 → ℝ,
      (V₃ *ᵥ z) 0 = z 0 ∧ (V₃ *ᵥ z) 1 = z 1 ∧ (V₃ *ᵥ z) 2 = 0 ∧ (V₃ *ᵥ z) 3 = 0 := fun z ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [V₃, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hHr_formula : ∀ z : Fin 2 → ℝ,
      linGmgHamiltonian errata3H V₃ z = Real.exp (2 * z 0) + 1 + (1 / 2 : ℝ) * (z 1) ^ 2 := by
    intro z; obtain ⟨h0, h1, h2, h3⟩ := hVz_eval z
    rw [linGmgHamiltonian_apply, errata3H, h0, h1, h2, h3]
    have hexp2 : Real.exp (z 0) ^ 2 = Real.exp (2 * z 0) := by rw [sq, ← Real.exp_add, two_mul]
    linarith
  refine ⟨fun _ ↦ J₃, fun _ ↦ 0, B₃, errata3H, errata3GradH, V₃,
    fun _ ↦ hJ₃skew, fun _ ↦ Matrix.PosSemidef.zero, hasFDerivAt_errata3H,
    ⟨![0, 0, 1, 0], ?_, fun x ↦ ?_⟩,
    fun _ ↦ ⟨by rw [sub_zero, hJ₃det], by rw [sub_zero, hJ₃det]; exact one_ne_zero⟩,
    (range_mulVecLin_le_iff_exists_mul B₃ V₃).mpr ⟨Matrix.of ![![1], ![0]], ?_⟩,
    fun _ ↦ ?_, fun _ ↦ by rw [sub_zero, hVJ₃V], hHr_formula, fun z hz0 ↦ ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [errata3GradH]
  · have hxe0 : errata3H ![0, 0, 1, 0] = 0 := by
      change (Real.exp 0 - 1) ^ 2 + ((1 : ℝ) - 1) ^ 2 + (1 / 2 : ℝ) * 0 ^ 2 +
        (1 / 2 : ℝ) * 0 ^ 2 = 0
      norm_num
    rw [hxe0, errata3H]; positivity
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [V₃, B₃, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [sub_zero, hJ₃inv, transpose_neg, hJ₃skew, neg_neg, hVJ₃V]; exact one_ne_zero
  · obtain ⟨hv0, _, hv2, _⟩ := hVz_eval z
    have h0 : (linGmgGradH errata3GradH V₃ z) 0 = 0 := congrFun hz0 0
    have hcalc : (linGmgGradH errata3GradH V₃ z) 0 = 2 * Real.exp (z 0) * Real.exp (z 0) := by
      rw [linGmgGradH_apply]
      have hv0_row : V₃ᵀ 0 0 = 1 ∧ V₃ᵀ 0 1 = 0 ∧ V₃ᵀ 0 2 = 0 ∧ V₃ᵀ 0 3 = 0 :=
        ⟨rfl, rfl, rfl, rfl⟩
      have hg0 : errata3GradH (V₃ *ᵥ z) 0 = 2 * Real.exp (z 0) * Real.exp (z 0) := by
        change 2 * (Real.exp ((V₃ *ᵥ z) 0) - (V₃ *ᵥ z) 2) * Real.exp ((V₃ *ᵥ z) 0) = _
        rw [hv0, hv2, sub_zero]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0_row.1, hv0_row.2.1,
        hv0_row.2.2.1, hv0_row.2.2.2, one_mul, zero_mul, add_zero, hg0]
    rw [hcalc] at h0
    have hpos : 0 < 2 * Real.exp (z 0) * Real.exp (z 0) := by positivity
    linarith
  · rintro ⟨z_e, hz_min⟩
    have hle := hz_min ![z_e 0 - 1, 0]
    rw [hHr_formula z_e, hHr_formula ![z_e 0 - 1, 0]] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq (0 : ℝ), mul_zero, add_zero] at hle
    have hexp_lt : Real.exp (2 * (z_e 0 - 1)) < Real.exp (2 * z_e 0) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * (z_e 1) ^ 2 := by positivity
    linarith

end ErrataCounterexamples

/-! ### 4. Port-Deflated POD Stiefel Optimization and Augmented Basis -/

section PODAugmentedBasis

open scoped Matrix.Norms.Frobenius

/-- Port-deflated snapshot matrix $X - B B^\dagger X \in \mathbb{R}^{N \times s}$, projecting each
column of $X$ onto the orthogonal complement of $\mathrm{range}(B)$. -/
noncomputable def podDeflatedSnapshots {N m s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) : Matrix (Fin N) (Fin s) ℝ :=
  X - B * B.pinv * X

/-- Definitional expansion of `podDeflatedSnapshots`. -/
theorem podDeflatedSnapshots_def {N m s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    podDeflatedSnapshots B X = X - B * B.pinv * X := by rfl

/-- Exact port orthogonality $B^\top (X - B B^\dagger X) = 0$ of `podDeflatedSnapshots`. -/
theorem podDeflatedSnapshots_transpose_port_mul {N m s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    Bᵀ * podDeflatedSnapshots B X = 0 := by
  have hsym : (B * B.pinv)ᵀ = B * B.pinv := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_pinv B
  have hBB : Bᵀ * (B * B.pinv) = Bᵀ := by
    rw [← hsym, ← transpose_mul, Matrix.mul_pinv_mul_self]
  rw [podDeflatedSnapshots_def, Matrix.mul_sub, ← Matrix.mul_assoc, hBB, sub_self]

/-- Idempotence $(I_N - B B^\dagger)(X - B B^\dagger X) = X - B B^\dagger X$ of snapshot
port-deflation. -/
theorem podDeflatedSnapshots_proj_idem {N m s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    (1 - B * B.pinv) * podDeflatedSnapshots B X = podDeflatedSnapshots B X := by
  rw [podDeflatedSnapshots_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (B * B.pinv) B B.pinv, Matrix.mul_pinv_mul_self, sub_self, sub_zero]

/-- Frobenius-norm POD approximation objective $\|(I_N - A A^\top)(X - B B^\dagger X)\|_F$ over
candidate $k$-frames $A \in \mathbb{R}^{N \times k}$. -/
noncomputable def podBasisObjective {N m k s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ)
    (A : Matrix (Fin N) (Fin k) ℝ) : ℝ :=
  ‖(1 - A * Aᵀ) * podDeflatedSnapshots B X‖

/-- Definitional expansion of `podBasisObjective`. -/
theorem podBasisObjective_def {N m k s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) (A : Matrix (Fin N) (Fin k) ℝ) :
    podBasisObjective B X A = ‖(1 - A * Aᵀ) * podDeflatedSnapshots B X‖ := by rfl

/-- Real Stiefel set $\{A \in \mathbb{R}^{N \times k} \mid A^\top A = I_k\}$ of matrices with
orthonormal columns. -/
def stiefelSet (N k : ℕ) : Set (Matrix (Fin N) (Fin k) ℝ) := {A | Aᵀ * A = 1}

/-- Definitional expansion of `stiefelSet`. -/
theorem stiefelSet_def (N k : ℕ) : stiefelSet N k = {A | Aᵀ * A = 1} := by rfl

@[simp, grind =] theorem mem_stiefelSet_iff {N k : ℕ} {A : Matrix (Fin N) (Fin k) ℝ} :
    A ∈ stiefelSet N k ↔ Aᵀ * A = 1 := by rfl

/-- Equivalence between membership in `stiefelSet N k` and `Matrix.IsUnitaryCols`. -/
theorem mem_stiefelSet_iff_isUnitaryCols {N k : ℕ} {A : Matrix (Fin N) (Fin k) ℝ} :
    A ∈ stiefelSet N k ↔ A.IsUnitaryCols := by
  rw [mem_stiefelSet_iff, Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  open scoped InnerProductSpace in
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- The real Stiefel set `stiefelSet N k` is closed in `Matrix (Fin N) (Fin k) ℝ`. -/
theorem isClosed_stiefelSet (N k : ℕ) : IsClosed (stiefelSet N k) :=
  isClosed_singleton.preimage (continuous_id.matrix_transpose.matrix_mul continuous_id)

/-- The real Stiefel set `stiefelSet N k` is compact in `Matrix (Fin N) (Fin k) ℝ`. -/
theorem isCompact_stiefelSet (N k : ℕ) : IsCompact (stiefelSet N k) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_stiefelSet N k) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Matrix (Fin N) (Fin k) ℝ))
    (r := Real.sqrt k)).subset fun A hA ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖A‖ ^ 2 = (k : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, mem_stiefelSet_iff.mp hA, Matrix.trace_one,
      Fintype.card_fin]
  rw [← Real.sqrt_sq (norm_nonneg A), hsq]

/-- Nonemptiness of `stiefelSet N k` whenever $k \le N$. -/
theorem stiefelSet_nonempty {N k : ℕ} (hk : k ≤ N) : (stiefelSet N k).Nonempty := by
  refine ⟨(1 : Matrix (Fin N) (Fin N) ℝ).submatrix (Equiv.refl _) (Fin.castLE hk), ?_⟩
  rw [mem_stiefelSet_iff, transpose_submatrix, transpose_one,
    submatrix_mul_equiv 1 1 (Fin.castLE hk) (Equiv.refl _) (Fin.castLE hk), Matrix.mul_one]
  ext i j; simp [Matrix.one_apply, (Fin.castLE_injective hk).eq_iff]

/-- The real Stiefel set `stiefelSet N k` is nonempty if and only if $k \le N$. -/
theorem stiefelSet_nonempty_iff (N k : ℕ) : (stiefelSet N k).Nonempty ↔ k ≤ N :=
  ⟨fun ⟨_, hA⟩ ↦ by
    simpa only [Fintype.card_fin] using (mem_stiefelSet_iff_isUnitaryCols.mp hA).card_le,
   stiefelSet_nonempty⟩

/-- Pythagorean Frobenius identity on `stiefelSet N k`: for any $A$ with $A^\top A = I_k$,
$\|(I_N - A A^\top)(X - B B^\dagger X)\|_F^2 =
\|X - B B^\dagger X\|_F^2 - \|A^\top(X - B B^\dagger X)\|_F^2$. -/
theorem podBasisObjective_sq_eq {N m k s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ)
    {A : Matrix (Fin N) (Fin k) ℝ} (hA : A ∈ stiefelSet N k) :
    podBasisObjective B X A ^ 2 =
      ‖podDeflatedSnapshots B X‖ ^ 2 - ‖Aᵀ * podDeflatedSnapshots B X‖ ^ 2 := by
  set Y : Matrix (Fin N) (Fin s) ℝ := podDeflatedSnapshots B X
  set P : Matrix (Fin N) (Fin N) ℝ := 1 - A * Aᵀ
  have hPT : Pᵀ = P := by
    simp only [P, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have hPP : P * P = P := by
    calc (1 - A * Aᵀ) * (1 - A * Aᵀ) = 1 - A * Aᵀ - (A * Aᵀ - A * (Aᵀ * A) * Aᵀ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
      _ = 1 - A * Aᵀ := by rw [mem_stiefelSet_iff.mp hA, Matrix.mul_one, sub_self, sub_zero]
  rw [podBasisObjective_def, frobenius_norm_sq_eq_trace_transpose_mul (P * Y),
    frobenius_norm_sq_eq_trace_transpose_mul Y, frobenius_norm_sq_eq_trace_transpose_mul (Aᵀ * Y)]
  have hmul : (P * Y)ᵀ * (P * Y) = Yᵀ * Y - (Aᵀ * Y)ᵀ * (Aᵀ * Y) := by
    calc (P * Y)ᵀ * (P * Y) = Yᵀ * (Pᵀ * P) * Y := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Yᵀ * (1 - A * Aᵀ) * Y := by rw [hPT, hPP]
      _ = Yᵀ * Y - (Aᵀ * Y)ᵀ * (Aᵀ * Y) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, transpose_mul,
            transpose_transpose, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_sub]

/-- Existence of an optimal orthonormal POD basis $V_{\mathrm{POD}} \in \mathrm{St}(N, k)$
minimizing `podBasisObjective B X` whenever $k \le N$. -/
theorem exists_podBasisMinimizer {N m k s : ℕ} (hk : k ≤ N)
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    ∃ V_POD ∈ stiefelSet N k, IsMinOn (podBasisObjective B X) (stiefelSet N k) V_POD := by
  have hcont_mat : Continuous (fun A : Matrix (Fin N) (Fin k) ℝ ↦
      (1 - A * Aᵀ) * podDeflatedSnapshots B X) :=
    (continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_transpose)).matrix_mul
      continuous_const
  exact (isCompact_stiefelSet N k).exists_isMinOn (stiefelSet_nonempty hk)
    (continuous_norm.comp hcont_mat).continuousOn

/-- Canonical choice of an optimal POD basis $V_{\mathrm{POD}} \in \mathrm{St}(N, k)$ minimizing
`podBasisObjective B X` over `stiefelSet N k` for $k \le N$. -/
noncomputable def choosePodBasis {N m k s : ℕ} (hk : k ≤ N)
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) : Matrix (Fin N) (Fin k) ℝ :=
  (exists_podBasisMinimizer hk B X).choose

/-- Definitional expansion of `choosePodBasis`. -/
theorem choosePodBasis_def {N m k s : ℕ} (hk : k ≤ N)
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    choosePodBasis hk B X = (exists_podBasisMinimizer hk B X).choose := by rfl

/-- `choosePodBasis hk B X` has orthonormal columns (`choosePodBasis hk B X ∈ stiefelSet N k`). -/
theorem choosePodBasis_mem_stiefelSet {N m k s : ℕ} (hk : k ≤ N)
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    choosePodBasis hk B X ∈ stiefelSet N k := (exists_podBasisMinimizer hk B X).choose_spec.1

/-- Global optimality of `choosePodBasis hk B X` on `stiefelSet N k`. -/
theorem choosePodBasis_isMinOn {N m k s : ℕ} (hk : k ≤ N)
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ) :
    IsMinOn (podBasisObjective B X) (stiefelSet N k) (choosePodBasis hk B X) :=
  (exists_podBasisMinimizer hk B X).choose_spec.2

/-- `choosePodBasis hk B X` achieves no larger residual norm than any $A \in \mathrm{St}(N, k)$. -/
theorem choosePodBasis_le {N m k s : ℕ} (hk : k ≤ N)
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ)
    {A : Matrix (Fin N) (Fin k) ℝ} (hA : A ∈ stiefelSet N k) :
    podBasisObjective B X (choosePodBasis hk B X) ≤ podBasisObjective B X A :=
  choosePodBasis_isMinOn hk B X hA

/-- Any $V_{\mathrm{POD}} = (X - B B^\dagger X) C$ satisfies $B^\top V_{\mathrm{POD}} = 0$. -/
theorem podDeflatedSnapshots_orth_of_eq_mul {N m k s : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin N) (Fin s) ℝ)
    {V_POD : Matrix (Fin N) (Fin k) ℝ} {C : Matrix (Fin s) (Fin k) ℝ}
    (hV : V_POD = podDeflatedSnapshots B X * C) : Bᵀ * V_POD = 0 := by
  rw [hV, ← Matrix.mul_assoc, podDeflatedSnapshots_transpose_port_mul, Matrix.zero_mul]

/-- Port-augmented basis $V = [B, V_{\mathrm{POD}}] \in \mathbb{R}^{N \times (m + k)}$ via
`Matrix.fromCols`. -/
def podAugmentedBasis {N m k : ℕ} (B : Matrix (Fin N) (Fin m) ℝ)
    (V_POD : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ :=
  Matrix.fromCols B V_POD

/-- Definitional expansion of `podAugmentedBasis`. -/
theorem podAugmentedBasis_def {N m k : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) :
    podAugmentedBasis B V_POD = Matrix.fromCols B V_POD := by rfl

@[simp, grind =] theorem podAugmentedBasis_apply_inl {N m k : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) (i : Fin N) (j : Fin m) :
    podAugmentedBasis B V_POD i (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem podAugmentedBasis_apply_inr {N m k : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) (i : Fin N) (j : Fin k) :
    podAugmentedBasis B V_POD i (Sum.inr j) = V_POD i j := by rfl

@[simp, grind =] theorem podAugmentedBasis_mulVec {N m k : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) (v : Fin m ⊕ Fin k → ℝ) :
    podAugmentedBasis B V_POD *ᵥ v = B *ᵥ (v ∘ Sum.inl) + V_POD *ᵥ (v ∘ Sum.inr) :=
  Matrix.fromCols_mulVec B V_POD v

private lemma podAugmentedBasis_mul_fromRows_one_zero {N m k : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) :
    podAugmentedBasis B V_POD *
      Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin k) (Fin m) ℝ) = B := by
  rw [podAugmentedBasis_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero,
    add_zero]

/-- The port-subspace condition $\mathrm{span}(B) \subseteq \mathrm{span}([B, V_{\mathrm{POD}}])$
holds unconditionally for every port matrix $B$ and POD matrix $V_{\mathrm{POD}}$. -/
theorem podAugmentedBasis_range_port_le {N m k : ℕ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range (podAugmentedBasis B V_POD).mulVecLin :=
  (range_mulVecLin_le_iff_exists_mul B (podAugmentedBasis B V_POD)).mpr
    ⟨Matrix.fromRows 1 0, podAugmentedBasis_mul_fromRows_one_zero B V_POD⟩

/-- If $B$ has full column rank, $V_{\mathrm{POD}} \in \mathrm{St}(N, k)$, and
$B^\top V_{\mathrm{POD}} = 0$, then `podAugmentedBasis B V_POD` has full column rank. -/
theorem podAugmentedBasis_mulVec_injective {N m k : ℕ}
    {B : Matrix (Fin N) (Fin m) ℝ} {V_POD : Matrix (Fin N) (Fin k) ℝ}
    (hB : Function.Injective B.mulVec)
    (hV : V_POD ∈ stiefelSet N k) (horth : Bᵀ * V_POD = 0) :
    Function.Injective (podAugmentedBasis B V_POD).mulVec := by
  rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
    conjTranspose_eq_transpose_of_trivial]
  have hVB : V_PODᵀ * B = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose horth
  have hgram : (podAugmentedBasis B V_POD)ᵀ * podAugmentedBasis B V_POD =
      Matrix.fromBlocks (Bᵀ * B) 0 0 1 := by
    rw [podAugmentedBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, horth,
      hVB, mem_stiefelSet_iff.mp hV]
  rw [hgram]
  have hBunit : IsUnit (Bᵀ * B).det := by
    simpa only [conjTranspose_eq_transpose_of_trivial, ← Matrix.isUnit_iff_isUnit_det] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hB
  refine IsUnit.of_mul_eq_one (Matrix.fromBlocks (Bᵀ * B)⁻¹ 0 0 1) ?_
  rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hBunit]
  simp [Matrix.fromBlocks_one]

/-- When $B$ has full column rank, $V_{\mathrm{POD}} \in \mathrm{St}(N, k)$, and
$B^\top V_{\mathrm{POD}} = 0$, the reduced port matrix $[B, V_{\mathrm{POD}}]^\dagger B$ equals
the canonical block inclusion $[I_m, 0]^\top$ (`Matrix.fromRows 1 0`). -/
theorem podAugmentedBasis_pinv_mul_port {N m k : ℕ}
    {B : Matrix (Fin N) (Fin m) ℝ} {V_POD : Matrix (Fin N) (Fin k) ℝ}
    (hB : Function.Injective B.mulVec)
    (hV : V_POD ∈ stiefelSet N k) (horth : Bᵀ * V_POD = 0) :
    (podAugmentedBasis B V_POD).pinv * B =
      Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin k) (Fin m) ℝ) := by
  have hinj := podAugmentedBasis_mulVec_injective hB hV horth
  calc (podAugmentedBasis B V_POD).pinv * B
      = ((podAugmentedBasis B V_POD).pinv * podAugmentedBasis B V_POD) *
          Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin k) (Fin m) ℝ) := by
        rw [Matrix.mul_assoc, podAugmentedBasis_mul_fromRows_one_zero]
    _ = Matrix.fromRows 1 0 := by rw [pinv_mul_self_of_mulVec_injective hinj, Matrix.one_mul]

/-- Whenever `IsLinGmgNonsingularAt J R (podAugmentedBasis B V_POD) x_r` holds, the GMG projected
port matrix `linGmgPortB` equals $[I_m, 0]^\top$ (`Matrix.fromRows 1 0`). -/
theorem podAugmentedBasis_linGmgPortB_eq {N m k : ℕ}
    {J R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin m) ℝ) (V_POD : Matrix (Fin N) (Fin k) ℝ) {x_r : Fin m ⊕ Fin k → ℝ}
    (hG : IsLinGmgNonsingularAt J R (podAugmentedBasis B V_POD) x_r) :
    linGmgPortB J R (podAugmentedBasis B V_POD) B x_r =
      Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin k) (Fin m) ℝ) :=
  linGmgPortB_eq_of_mul_eq hG (podAugmentedBasis_mul_fromRows_one_zero B V_POD)

/-- Non-degenerate benchmark witness ($N = 4, m = 1, k = 1$) showing that `podAugmentedBasis`
constructed from a full-column-rank port matrix $B$ and an orthogonal Stiefel POD vector
$V_{\mathrm{POD}}$ jointly satisfies `stiefelSet`, $B^\top V_{\mathrm{POD}} = 0$,
`IsLinGmgNonsingular`, and $\check{B}(x_r) = [I_1, 0]^\top$. -/
theorem podAugmentedBasis_linGmg_witness_fin4 :
    let J : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    let B : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0], ![0]]
    let V_POD : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![0], ![1], ![0], ![0]]
    Function.Injective B.mulVec ∧ V_POD ∈ stiefelSet 4 1 ∧ Bᵀ * V_POD = 0 ∧
      IsLinGmgNonsingular J (fun _ ↦ 0) (podAugmentedBasis B V_POD) ∧
      ∀ x_r, linGmgPortB J (fun _ ↦ 0) (podAugmentedBasis B V_POD) B x_r =
        Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro J B V_POD
  have hB : Function.Injective B.mulVec := fun u v huv ↦ by
    ext j; fin_cases j; simpa [B, Matrix.mulVec, dotProduct] using congrFun huv 0
  have hVP : V_POD ∈ stiefelSet 4 1 := by
    rw [mem_stiefelSet_iff]; ext i j; fin_cases i; fin_cases j
    norm_num [V_POD, Matrix.mul_apply, Fin.sum_univ_four]
  have horth : Bᵀ * V_POD = 0 := by
    ext i j; fin_cases i; fin_cases j; norm_num [B, V_POD, Matrix.mul_apply, Fin.sum_univ_four]
  have hG : IsLinGmgNonsingular J (fun _ ↦ 0) (podAugmentedBasis B V_POD) := fun x_r ↦ by
    let J₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    have hJinv : (J (podAugmentedBasis B V_POD *ᵥ x_r) - 0)⁻¹ = -J₀ := by
      rw [sub_zero]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, J₀, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hJinv]
    have hblk : (podAugmentedBasis B V_POD)ᵀ * (-J₀)ᵀ * podAugmentedBasis B V_POD =
        Matrix.fromBlocks 0 1 (-1) 0 := by
      rw [podAugmentedBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul,
        Matrix.fromRows_mul_fromCols]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [J₀, B, V_POD, Matrix.mul_apply, Fin.sum_univ_four]
    have hmat : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 (-1) 0).submatrix
        (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm =
        Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    intro h0
    have hdet : (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]).det = 0 := by
      rw [← hmat, Matrix.det_submatrix_equiv_self, ← hblk, h0]
    norm_num [Matrix.det_fin_two] at hdet
  exact ⟨hB, hVP, horth, hG, fun x_r ↦ podAugmentedBasis_linGmgPortB_eq B V_POD (hG x_r)⟩

end PODAugmentedBasis

end Papers.arxiv_2608_30788
