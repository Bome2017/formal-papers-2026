module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo, "McLachlan-projected reduced
   dynamics for ill-posed Schrödingerized backward diffusion", arXiv:2605.17996,
   https://arxiv.org/abs/2605.17996v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo,
"McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion",
arXiv:2605.17996 (v1), https://arxiv.org/abs/2605.17996v1.
Original paper copyright (c) 2026 Jeongbin Jo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2605_17996/README.md.
-/
public import PaperLib.NumericalAnalysis.LinearAlgebra.McLachlanProjection.Pencil
public import Papers.arxiv_2605_17996.BackwardDiffusion

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# McLachlan-Projected Lifted Dynamics, Fixed-Frame Error Bounds, and Hadamard-Test Estimators

This module formalizes Section III (`McLachlan-projected lifted dynamics`), Section IV.A
(`Projection defect` and `Recovered-state error for a fixed frame`), Section V (`Estimator cost and
resource accounting`), and the snapshot-frame construction of Section VI of Jeongbin Jo,
*McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion*
(`arXiv:2605.17996v1`).

## Main declarations

* **Section III — McLachlan-projected lifted dynamics**:
  `Papers.arxiv_2605_17996.reducedAnsatz`,
  `Papers.arxiv_2605_17996.hasDerivAt_reducedAnsatz_apply`,
  `Papers.arxiv_2605_17996.hasDerivAt_reducedAnsatz`,
  `Papers.arxiv_2605_17996.projected_coefficient_dynamics_general`,
  `Papers.arxiv_2605_17996.projected_coefficient_dynamics`,
  `Papers.arxiv_2605_17996.gram_norm_deriv_eq_zero`,
  `Papers.arxiv_2605_17996.gram_norm_conserved`,
  `Papers.arxiv_2605_17996.orthonormal_projected_schrodinger`,
  `Papers.arxiv_2605_17996.classical_galerkin_projection_iff`, and
  `Papers.arxiv_2605_17996.classical_galerkin_post_lift_iff`.
* **Section IV.A — Snapshot frames, Arnoldi defect, and fixed-frame error bounds**:
  `Papers.arxiv_2605_17996.snapshotFrame`,
  `Papers.arxiv_2605_17996.snapshotFrame_mclachlanGram_apply`,
  `Papers.arxiv_2605_17996.snapshotFrame_mclachlanProjOp_apply`,
  `Papers.arxiv_2605_17996.arnoldi_projection_defect`,
  `Papers.arxiv_2605_17996.fixed_frame_lifted_error_bound`,
  `Papers.arxiv_2605_17996.fixed_frame_lifted_error_bound_stateFlow`,
  `Papers.arxiv_2605_17996.fixed_frame_recovered_error_bound`,
  `Papers.arxiv_2605_17996.fixed_frame_recovered_error_bound_stateFlow`,
  `Papers.arxiv_2605_17996.fixed_frame_recovered_error_bound_backwardDiffusion`, and
  `Papers.arxiv_2605_17996.fixed_frame_recovered_error_bound_benchmark_N7_Q16`.
* **Section V — Pauli linear-combination estimators and ancilla Hadamard-test schematics**:
  `Papers.arxiv_2605_17996.unitaryPreparedFrame`,
  `Papers.arxiv_2605_17996.unitaryPreparedFrame_mclachlanGram_apply`,
  `Papers.arxiv_2605_17996.unitaryPreparedFrame_mclachlanProjOp_apply`,
  `Papers.arxiv_2605_17996.unitaryPreparedFrame_mclachlanProjOp_sum_apply`,
  `Papers.arxiv_2605_17996.snapshotFrame_eq_unitaryPreparedFrame`,
  `Papers.arxiv_2605_17996.snapshotFrame_mclachlanProjOp_sum_apply`,
  `Papers.arxiv_2605_17996.hadamardTestRealState`,
  `Papers.arxiv_2605_17996.hadamardTestRealDiffProb`,
  `Papers.arxiv_2605_17996.hadamardTestRealDiffProb_eq_re`,
  `Papers.arxiv_2605_17996.hadamardTestReal_sum_norm_sq_eq_one`,
  `Papers.arxiv_2605_17996.hadamardTestImagState`,
  `Papers.arxiv_2605_17996.hadamardTestImagDiffProb`,
  `Papers.arxiv_2605_17996.hadamardTestImagDiffProb_eq_im`,
  `Papers.arxiv_2605_17996.hadamardTestImag_sum_norm_sq_eq_one`,
  `Papers.arxiv_2605_17996.inner_eq_hadamardTest_real_add_I_imag`,
  `Papers.arxiv_2605_17996.hadamardTest_overlap_block`, and
  `Papers.arxiv_2605_17996.hadamardTest_pauli_transition_block`.

## Source correspondence

* `main.tex`:
  * `\label{sec:projected}` (Section III): `\label{eq:pencil-projector}`, and the classical
    linear projection comparison remark.
  * `\label{sec:error}` (Section IV.A) and `\label{sec:numerics}` (Section VI):
    `\label{def:projection-defect}`, the Arnoldi and
    snapshot-frame defect remark,
    and `\label{eq:recovered-error-bound}`.
  * `\label{sec:hardware}` (Section V): Pauli-sum decomposition of projected matrix elements and
    `\label{fig:hadamard_schematic}` (ancilla-$|0\rangle_a$ real and imaginary Hadamard-test
    quadratures for overlap and controlled-Pauli blocks).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix
export PaperLib.Matrix (
  mclachlanGram mclachlanGram_apply mclachlanGram_of_conjTranspose_mul_self_eq_one
  posDef_mclachlanGram isUnit_mclachlanGram inner_mclachlanGram_eq_norm_sq
  hasDerivAt_inner_mclachlanGram_eq_zero inner_mclachlanGram_conserved
  mclachlanProjOp mclachlanProjOp_def isHermitian_mclachlanProjOp
  mclachlanRangeProj
  mclachlanGenerator mclachlanGenerator_def mclachlanGenerator_of_conjTranspose_mul_self_eq_one
  mulVec_injective_of_conjTranspose_mul_self_eq_one
  mclachlanCoeffFlow mclachlanCoeffFlow_def norm_mclachlanCoeffFlow_of_orthonormal
  mclachlanComplProj mclachlanComplProj_def mclachlanComplProj_mul_self
  norm_toEuclideanLin_mclachlanComplProj_le norm_mclachlanComplProj_arnoldi
  mclachlanResidual existsUnique_mclachlanResidual_minimizer mclachlan_variational_tfae
  mclachlanResidual_min_iff mclachlan_pencil_eq_iff_projected_state_eq
  mclachlan_pencil_eq_iff_galerkin_orthogonality mclachlanResidual_eq_galerkinLinearResidual
  galerkinLinearResidual galerkinLinearResidual_min_iff
  hasDerivAt_norm_sq_projected_eq_zero norm_projected_conserved
  mclachlanDefect mclachlanDefect_def mclachlanCumulError mclachlanCumulError_def
  mclachlanStateFlow schrodingerFlow_sub_eq_duhamel norm_schrodingerFlow_sub_mclachlanStateFlow_le
)
end Matrix

namespace Papers.arxiv_2605_17996

/-! ### 1. McLachlan-Projected Lifted Dynamics -/

section ReducedAnsatz

variable {M m : Type*} [Fintype m] [DecidableEq m]

/-- Reduced lifted trial trajectory $\Psi_m(t) = V c(t) \in \mathbb{C}^M$ associated with a fixed
frame matrix $V \in \mathbb{C}^{M \times m}$ and coefficient curve $c : \mathbb{R} \to
\mathbb{C}^m$. -/
noncomputable def reducedAnsatz (V : Matrix M m ℂ) (c : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    EuclideanSpace ℂ M :=
  V.toEuclideanLin (c t)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.reducedAnsatz`. -/
theorem reducedAnsatz_def (V : Matrix M m ℂ) (c : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    reducedAnsatz V c t = V.toEuclideanLin (c t) := rfl

@[simp, grind =]
theorem ofLp_reducedAnsatz (V : Matrix M m ℂ) (c : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    (reducedAnsatz V c t).ofLp = V *ᵥ (c t).ofLp := rfl

@[simp, grind =]
theorem reducedAnsatz_zero_coeff (V : Matrix M m ℂ) (t : ℝ) :
    reducedAnsatz V 0 t = 0 := by simp [reducedAnsatz_def]

/-- Coordinatewise time derivative of `reducedAnsatz V c`: if $c$ has derivative $\dot c$ at $t$,
then every lifted coordinate $s \mapsto (\Psi_m(s))_i$ has derivative $(V \dot c)_i$ at $t$. -/
theorem hasDerivAt_reducedAnsatz_apply (V : Matrix M m ℂ)
    {c : ℝ → EuclideanSpace ℂ m} {dc : EuclideanSpace ℂ m} {t : ℝ}
    (hc : HasDerivAt c dc t) (i : M) :
    HasDerivAt (fun s ↦ (reducedAnsatz V c s).ofLp i) ((V.toEuclideanLin dc).ofLp i) t := by
  let L_i : EuclideanSpace ℂ m →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun x ↦ (V.toEuclideanLin x).ofLp i
         map_add' := fun x y ↦ by rw [map_add]; rfl
         map_smul' := fun (z : ℂ) x ↦ by rw [map_smul]; rfl } :
        EuclideanSpace ℂ m →ₗ[ℂ] ℂ)).restrictScalars ℝ
  have hcomp := (L_i.hasFDerivAt (x := c t)).comp_hasDerivAt t hc
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [L_i])

end ReducedAnsatz

section ReducedAnsatzDeriv

/-- Time derivative of `reducedAnsatz V c` in the Euclidean space $\mathbb{C}^M$: if $c$ has
derivative $\dot c$ at $t$, then $\Psi_m(t) = V c(t)$ has derivative $V \dot c$ at $t$ (with
squared Euclidean speed $\lVert V \dot c\rVert_2^2 = \langle \dot c, S \dot c\rangle$). -/
theorem hasDerivAt_reducedAnsatz {M m : Type*} [Fintype M] [Fintype m] [DecidableEq m]
    (V : Matrix M m ℂ) {c : ℝ → EuclideanSpace ℂ m} {dc : EuclideanSpace ℂ m} {t : ℝ}
    (hc : HasDerivAt c dc t) :
    HasDerivAt (reducedAnsatz V c) (V.toEuclideanLin dc) t ∧
      (((‖V.toEuclideanLin dc‖ ^ 2 : ℝ) : ℂ) = ⟪dc, (V.mclachlanGram).toEuclideanLin dc⟫_ℂ) := by
  let Vclm : EuclideanSpace ℂ m →L[ℝ] EuclideanSpace ℂ M :=
    V.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ
  have hcomp := (Vclm.hasFDerivAt (x := c t)).comp_hasDerivAt t hc
  refine ⟨hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_),
    (V.inner_mclachlanGram_eq_norm_sq dc).symm⟩
  dsimp [Vclm]; rw [reducedAnsatz_def]

end ReducedAnsatzDeriv

section ProjectedDynamics

variable {M m : Type*} [Fintype M] [DecidableEq M] [Fintype m] [DecidableEq m]

/-- **General McLachlan projected coefficient dynamics** (without assuming $H$ is Hermitian):
for any full-column-rank frame $V \in \mathbb{C}^{M \times m}$, general matrix
$H \in \mathbb{C}^{M \times M}$, and reduced coordinate $c \in \mathbb{C}^m$, the velocity
functional $\dot c \mapsto \lVert V \dot c + i H V c\rVert_2^2$ has a unique global minimizer, and
any candidate velocity $\dot c$ satisfies the four-way equivalence between global residual
minimization, the projected pencil equation $i S \dot c = H_K c$, the projected state equation
$i \dot\Psi_m = P_V H \Psi_m$ (with $\Psi_m = V c$ and $\dot\Psi_m = V \dot c$), and the Galerkin
orthogonality condition $V^\dagger (\dot\Psi_m + i H \Psi_m) = 0$. -/
theorem projected_coefficient_dynamics_general {V : Matrix M m ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix M M ℂ) (dc c : EuclideanSpace ℂ m) :
    let Ψ_m : EuclideanSpace ℂ M := V.toEuclideanLin c
    let dΨ_m : EuclideanSpace ℂ M := V.toEuclideanLin dc
    (∃! w : EuclideanSpace ℂ m,
      ∀ u : EuclideanSpace ℂ m, V.mclachlanResidual H w c ≤ V.mclachlanResidual H u c) ∧
    List.TFAE
      [∀ u : EuclideanSpace ℂ m, V.mclachlanResidual H dc c ≤ V.mclachlanResidual H u c,
       Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c,
       Complex.I • dΨ_m = (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin Ψ_m),
       Vᴴ.toEuclideanLin (dΨ_m + Complex.I • H.toEuclideanLin Ψ_m) = 0] ∧
    ((∀ u : EuclideanSpace ℂ m, V.mclachlanResidual H dc c ≤ V.mclachlanResidual H u c) ↔
      Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c) ∧
    (Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c ↔
      Complex.I • dΨ_m = (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin Ψ_m)) ∧
    (Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c ↔
      Vᴴ.toEuclideanLin (dΨ_m + Complex.I • H.toEuclideanLin Ψ_m) = 0) :=
  ⟨V.existsUnique_mclachlanResidual_minimizer hV H c,
   V.mclachlan_variational_tfae hV H dc c,
   V.mclachlanResidual_min_iff hV H dc c,
   V.mclachlan_pencil_eq_iff_projected_state_eq hV H dc c,
   V.mclachlan_pencil_eq_iff_galerkin_orthogonality hV H dc c⟩

/-- **Hermitian McLachlan projected coefficient dynamics**: for a full-column-rank frame
$V \in \mathbb{C}^{M \times m}$ and Hermitian Hamiltonian $H \in \mathbb{C}^{M \times M}$, the
reduced pencil $(S, H_K) = (V^\dagger V, V^\dagger H V)$ consists of a positive definite overlap
matrix $S \succ 0$ and a Hermitian projected Hamiltonian $H_K^\dagger = H_K$, the McLachlan
residual functional admits a unique global velocity minimizer, and minimizing the McLachlan
residual is equivalent to the Hermitian pencil ODE $i S \dot c = H_K c$, the projected state ODE
$i \dot\Psi_m = P_V H \Psi_m$, and Galerkin orthogonality $V^\dagger(\dot\Psi_m + i H \Psi_m) = 0$.
-/
theorem projected_coefficient_dynamics {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    {H : Matrix M M ℂ} (hH : H.IsHermitian) (dc c : EuclideanSpace ℂ m) :
    let Ψ_m : EuclideanSpace ℂ M := V.toEuclideanLin c
    let dΨ_m : EuclideanSpace ℂ M := V.toEuclideanLin dc
    (V.mclachlanGram.PosDef ∧ (V.mclachlanProjOp H).IsHermitian) ∧
    (∃! w : EuclideanSpace ℂ m,
      ∀ u : EuclideanSpace ℂ m, V.mclachlanResidual H w c ≤ V.mclachlanResidual H u c) ∧
    ((∀ u : EuclideanSpace ℂ m, V.mclachlanResidual H dc c ≤ V.mclachlanResidual H u c) ↔
      Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c) ∧
    (Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c ↔
      Complex.I • dΨ_m = (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin Ψ_m)) ∧
    (Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c ↔
      Vᴴ.toEuclideanLin (dΨ_m + Complex.I • H.toEuclideanLin Ψ_m) = 0) :=
  ⟨⟨V.posDef_mclachlanGram hV, V.isHermitian_mclachlanProjOp hH⟩,
   V.existsUnique_mclachlanResidual_minimizer hV H c,
   V.mclachlanResidual_min_iff hV H dc c,
   V.mclachlan_pencil_eq_iff_projected_state_eq hV H dc c,
   V.mclachlan_pencil_eq_iff_galerkin_orthogonality hV H dc c⟩

/-- **Classical linear Galerkin projection**: applying residual minimization directly to a general
semidiscrete system $\dot u_h = A_h u_h$ on a full-column-rank frame $V$ characterizes minimizers of
$\lVert V \dot c - A_h V c\rVert_2^2$ by $S \dot c = A_K c$ with $A_K = V^\dagger A_h V$. -/
theorem classical_galerkin_projection_iff {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    (A_h : Matrix M M ℂ) (dc c : EuclideanSpace ℂ m) :
    (∀ w : EuclideanSpace ℂ m,
        V.galerkinLinearResidual A_h dc c ≤ V.galerkinLinearResidual A_h w c) ↔
      (V.mclachlanGram).toEuclideanLin dc = (Vᴴ * A_h * V).toEuclideanLin c :=
  V.galerkinLinearResidual_min_iff hV A_h dc c

/-- **Post-lift specialization of classical Galerkin projection**: substituting the skew-Hermitian
Schrödinger generator $A_h = -i H$ into classical linear Galerkin residual minimization recovers
the McLachlan pencil equation $i S \dot c = H_K c$. -/
theorem classical_galerkin_post_lift_iff {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    (H : Matrix M M ℂ) (dc c : EuclideanSpace ℂ m) :
    (∀ w : EuclideanSpace ℂ m,
        V.galerkinLinearResidual ((-Complex.I) • H) dc c ≤
          V.galerkinLinearResidual ((-Complex.I) • H) w c) ↔
      Complex.I • (V.mclachlanGram).toEuclideanLin dc =
        (V.mclachlanProjOp H).toEuclideanLin c := by
  simp_rw [← V.mclachlanResidual_eq_galerkinLinearResidual H]
  exact V.mclachlanResidual_min_iff hV H dc c

end ProjectedDynamics

section GramConservation

variable {M m : Type*} [Fintype M] [Fintype m] [DecidableEq m]

/-- **Instantaneous Gram-norm conservation**: along any differentiable reduced trajectory $c$
satisfying $i S \dot c(t) = H_K c(t)$ for Hermitian $H$, both the quadratic Gram form
$s \mapsto \langle c(s), S c(s)\rangle$ and the squared reduced state norm
$s \mapsto \lVert \Psi_m(s)\rVert_2^2$ have zero derivative at $t$. -/
theorem gram_norm_deriv_eq_zero (V : Matrix M m ℂ) {H : Matrix M M ℂ} (hH : H.IsHermitian)
    {c : ℝ → EuclideanSpace ℂ m} {dc : EuclideanSpace ℂ m} {t : ℝ}
    (hc : HasDerivAt c dc t)
    (hode : Complex.I • (V.mclachlanGram).toEuclideanLin dc =
      (V.mclachlanProjOp H).toEuclideanLin (c t)) :
    HasDerivAt (fun s ↦ ⟪c s, (V.mclachlanGram).toEuclideanLin (c s)⟫_ℂ) 0 t ∧
      HasDerivAt (fun s ↦ ‖reducedAnsatz V c s‖ ^ 2) 0 t := by
  refine ⟨V.hasDerivAt_inner_mclachlanGram_eq_zero hH hc hode, ?_⟩
  simpa only [reducedAnsatz_def] using V.hasDerivAt_norm_sq_projected_eq_zero hH hc hode

/-- **Global Gram-norm conservation**: if $c : \mathbb{R} \to \mathbb{C}^m$ solves the projected
Hermitian pencil ODE $i S \dot c(s) = H_K c(s)$ everywhere on $\mathbb{R}$, then both
$\langle c(t), S c(t)\rangle$ and $\lVert \Psi_m(t)\rVert_2 = \lVert V c(t)\rVert_2$ are conserved
for all $t \in \mathbb{R}$. -/
theorem gram_norm_conserved (V : Matrix M m ℂ) {H : Matrix M M ℂ} (hH : H.IsHermitian)
    {c : ℝ → EuclideanSpace ℂ m}
    (hc : ∀ s : ℝ, ∃ dc : EuclideanSpace ℂ m, HasDerivAt c dc s ∧
      Complex.I • (V.mclachlanGram).toEuclideanLin dc =
        (V.mclachlanProjOp H).toEuclideanLin (c s))
    (t : ℝ) :
    ⟪c t, (V.mclachlanGram).toEuclideanLin (c t)⟫_ℂ =
        ⟪c 0, (V.mclachlanGram).toEuclideanLin (c 0)⟫_ℂ ∧
      ‖reducedAnsatz V c t‖ = ‖reducedAnsatz V c 0‖ := by
  refine ⟨V.inner_mclachlanGram_conserved hH hc t, ?_⟩
  simpa only [reducedAnsatz_def] using V.norm_projected_conserved hH hc t

/-- **Orthonormal frame reduction to ordinary Schrödinger evolution**: when the frame $V$ has
orthonormal columns ($V^\dagger V = I$) and $H$ is Hermitian, the overlap matrix is $S = I$, the
projected Hamiltonian $H_K = V^\dagger H V$ is Hermitian, the pencil equation reduces to
$i \dot c = H_K c$, the reduced coefficient flow equals `liftedState (V.mclachlanProjOp H) c₀ t`,
and the Euclidean norm $\lVert c(t)\rVert_2 = \lVert c_0\rVert_2$ is preserved. -/
theorem orthonormal_projected_schrodinger {V : Matrix M m ℂ} (horth : Vᴴ * V = 1)
    {H : Matrix M M ℂ} (hH : H.IsHermitian)
    (dc c c₀ : EuclideanSpace ℂ m) (t : ℝ) :
    V.mclachlanGram = 1 ∧
      (V.mclachlanProjOp H).IsHermitian ∧
      (Complex.I • (V.mclachlanGram).toEuclideanLin dc = (V.mclachlanProjOp H).toEuclideanLin c ↔
        Complex.I • dc = (V.mclachlanProjOp H).toEuclideanLin c) ∧
      V.mclachlanCoeffFlow H c₀ t = liftedState (V.mclachlanProjOp H) c₀ t ∧
      ‖V.mclachlanCoeffFlow H c₀ t‖ = ‖c₀‖ := by
  have hS : V.mclachlanGram = 1 := V.mclachlanGram_of_conjTranspose_mul_self_eq_one horth
  refine ⟨hS, V.isHermitian_mclachlanProjOp hH, ?_, ?_,
    V.norm_mclachlanCoeffFlow_of_orthonormal horth hH c₀ t⟩
  · rw [hS, Matrix.toLpLin_one, LinearMap.id_apply]
  · rw [Matrix.mclachlanCoeffFlow_def, liftedState_def,
      V.mclachlanGenerator_of_conjTranspose_mul_self_eq_one horth]

end GramConservation

/-! ### 2. Snapshot Frames, Projection Defect, and Fixed-Frame Error Bounds -/

section SnapshotAndFixedFrameError

/-- Lifted snapshot frame $V = [\exp(-i \tau_1 H)\Psi_0, \ldots, \exp(-i \tau_m H)\Psi_0] \in
\mathbb{C}^{M \times m}$ assembled from lifted trajectory evaluations at snapshot times
$\tau : m \to \mathbb{R}$. -/
noncomputable def snapshotFrame {M m : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ) : Matrix M m ℂ :=
  Matrix.of fun i j ↦ (liftedState H Ψ₀ (τ j)).ofLp i

/-- Definitional unfolding of `Papers.arxiv_2605_17996.snapshotFrame`. -/
theorem snapshotFrame_def {M m : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ) :
    snapshotFrame H Ψ₀ τ = Matrix.of fun i j ↦ (liftedState H Ψ₀ (τ j)).ofLp i := rfl

@[simp, grind =]
theorem snapshotFrame_apply {M m : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ) (i : M) (j : m) :
    snapshotFrame H Ψ₀ τ i j = (liftedState H Ψ₀ (τ j)).ofLp i := rfl

private lemma euclid_inner_eq_sum {M : Type*} [Fintype M] (x y : EuclideanSpace ℂ M) :
    ⟪x, y⟫_ℂ = ∑ i : M, star (x.ofLp i) * y.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- For a Hermitian lifted Hamiltonian $H$, the $(j, k)$ entry of the snapshot overlap matrix
$S = V^\dagger V$ equals the time-lag autocorrelation $\langle \Psi_0, e^{-i(\tau_k - \tau_j)H}
\Psi_0\rangle$. -/
theorem snapshotFrame_mclachlanGram_apply {M m : Type*} [Fintype M] [DecidableEq M]
    {H : Matrix M M ℂ} (hH : H.IsHermitian) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ) (j k : m) :
    (snapshotFrame H Ψ₀ τ).mclachlanGram j k = ⟪Ψ₀, liftedState H Ψ₀ (τ k - τ j)⟫_ℂ := by
  have hgram : (snapshotFrame H Ψ₀ τ).mclachlanGram j k =
      ⟪liftedState H Ψ₀ (τ j), liftedState H Ψ₀ (τ k)⟫_ℂ := by
    rw [Matrix.mclachlanGram_apply, euclid_inner_eq_sum]
    simp only [snapshotFrame_apply]
  rw [hgram, liftedState_def, liftedState_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same]
  have hconj : (NormedSpace.exp ((-Complex.I * (τ j : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (τ j : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1; simp
  have hmul : NormedSpace.exp ((Complex.I * (τ j : ℂ)) • H) *
      NormedSpace.exp ((-Complex.I * (τ k : ℂ)) • H) =
      NormedSpace.exp ((-Complex.I * ((τ k - τ j : ℝ) : ℂ)) • H) := by
    rw [← NormedSpace.exp_add_smul, Complex.ofReal_sub]; congr 2; ring
  rw [hconj, hmul, ← liftedState_def]

/-- Entrywise representation of the projected Hamiltonian $H_K = V^\dagger H V$ for a snapshot
frame: $(H_K)_{j, k} = \langle \Psi(\tau_j), H \Psi(\tau_k)\rangle$. -/
theorem snapshotFrame_mclachlanProjOp_apply {M m : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ) (j k : m) :
    (snapshotFrame H Ψ₀ τ).mclachlanProjOp H j k =
      ⟪liftedState H Ψ₀ (τ j), H.toEuclideanLin (liftedState H Ψ₀ (τ k))⟫_ℂ := by
  rw [Matrix.mclachlanProjOp_def, Matrix.mul_assoc, Matrix.mul_apply, euclid_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, snapshotFrame_apply]
  simp only [Matrix.mul_apply, snapshotFrame_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

/-- **Orthonormal Arnoldi Krylov projection defect formula**: for an orthonormal Krylov frame
$V \in \mathbb{C}^{M \times m}$ satisfying the Arnoldi three-term/Hessenberg relation
$H V c = V H_K c + (h_{\mathrm{next}} \, e_{j_{\mathrm{last}}}^\dagger c) v_{\mathrm{next}}$ with a
unit vector $v_{\mathrm{next}} \perp \mathrm{Ran}(V)$ and coordinate basis index
$j_{\mathrm{last}}$, the instantaneous projection defect equals
$|h_{\mathrm{next}}|\,|c_{j_{\mathrm{last}}}|$. -/
theorem arnoldi_projection_defect {M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] {V : Matrix M m ℂ} (horth : Vᴴ * V = 1)
    (H : Matrix M M ℂ) {v_next : EuclideanSpace ℂ M} (hperp : Vᴴ.toEuclideanLin v_next = 0)
    (hunit : ‖v_next‖ = 1) (h_next : ℂ) (j_last : m)
    (harnoldi : ∀ c : EuclideanSpace ℂ m,
      H.toEuclideanLin (V.toEuclideanLin c) =
        V.toEuclideanLin ((V.mclachlanProjOp H).toEuclideanLin c) +
          (h_next * ⟪EuclideanSpace.single j_last (1 : ℂ), c⟫_ℂ) • v_next)
    (c : EuclideanSpace ℂ m) :
    ‖(V.mclachlanComplProj).toEuclideanLin (H.toEuclideanLin (V.toEuclideanLin c))‖ =
      ‖h_next‖ * ‖c.ofLp j_last‖ := by
  rw [V.norm_mclachlanComplProj_arnoldi horth H hperp hunit h_next
    (EuclideanSpace.single j_last 1) harnoldi c]
  have hinner : ⟪EuclideanSpace.single j_last (1 : ℂ), c⟫_ℂ = c.ofLp j_last := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hinner]

private lemma norm_matrix_toEuclideanLin_le {N M : Type*} [Fintype N]
    [Fintype M] [DecidableEq M] (R : Matrix N M ℂ) (x : EuclideanSpace ℂ M) :
    ‖R.toEuclideanLin x‖ ≤ ‖R‖ * ‖x‖ :=
  R.l2_opNorm_mulVec x

/-- **Fixed-frame lifted-state error bound**: for a full-column-rank frame $V$, Hermitian lifted
Hamiltonian $H$, initial lifted state $\Psi_0$, and reduced trajectory $\Psi_m$ solving
$i \dot\Psi_m(s) = P_V H \Psi_m(s)$ with $\Psi_m(0) = P_V \Psi_0$, the Euclidean gap between the
exact lifted trajectory $\Psi(t) = e^{-i t H}\Psi_0$ and $\Psi_m(t)$ is bounded by the cumulative
projection error $\delta_V(t)$ for all $t \ge 0$. -/
theorem fixed_frame_lifted_error_bound {M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    {H : Matrix M M ℂ} (hH : H.IsHermitian) (Ψ₀ : EuclideanSpace ℂ M)
    {Ψ_m : ℝ → EuclideanSpace ℂ M}
    (hΨ0 : Ψ_m 0 = (V.mclachlanRangeProj).toEuclideanLin Ψ₀)
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ M, HasDerivAt Ψ_m dΨ s ∧
      Complex.I • dΨ = (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖liftedState H Ψ₀ t - Ψ_m t‖ ≤ V.mclachlanCumulError H Ψ₀ Ψ_m t := by
  have he0 : Ψ₀ - Ψ_m 0 = (V.mclachlanComplProj).toEuclideanLin Ψ₀ := by
    rw [hΨ0, Matrix.mclachlanComplProj_def, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply]
  have hQe0 : (V.mclachlanComplProj).toEuclideanLin (Ψ₀ - Ψ_m 0) =
      (V.mclachlanComplProj).toEuclideanLin Ψ₀ := by
    rw [he0, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, V.mclachlanComplProj_mul_self hV]
  rw [liftedState_def, V.schrodingerFlow_sub_eq_duhamel H Ψ₀ hΨ0 hΨ t,
    Matrix.mclachlanCumulError_def, ← hQe0]
  refine (norm_sub_le _ _).trans ?_
  have hnorm_exp : ∀ (r : ℝ) (v : EuclideanSpace ℂ M),
      ‖(NormedSpace.exp ((-Complex.I * r) • H)).toEuclideanLin v‖ = ‖v‖ := fun r v ↦ by
    rw [← liftedState_def]; exact norm_liftedState_eq hH v r
  rw [hnorm_exp, norm_smul, Complex.norm_I, one_mul]
  have hint_le : ‖∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)).toEuclideanLin
        ((V.mclachlanComplProj).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))‖ ≤
      ∫ s in (0 : ℝ)..t, V.mclachlanDefect H Ψ_m s := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq ?_
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hnorm_exp, Matrix.mclachlanDefect_def]
  linarith [hint_le]

/-- **Closed-form fixed-frame lifted-state error bound** specialized to the canonical reduced flow
`V.mclachlanStateFlow H Ψ₀`. -/
theorem fixed_frame_lifted_error_bound_stateFlow {M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] (V : Matrix M m ℂ) {H : Matrix M M ℂ} (hH : H.IsHermitian)
    (Ψ₀ : EuclideanSpace ℂ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖liftedState H Ψ₀ t - V.mclachlanStateFlow H Ψ₀ t‖ ≤
      V.mclachlanCumulError H Ψ₀ (V.mclachlanStateFlow H Ψ₀) t := by
  rw [liftedState_def]
  exact V.norm_schrodingerFlow_sub_mclachlanStateFlow_le hH Ψ₀ ht

/-- **Fixed-frame recovered-state error bound**: under a validated lift–recovery realization
`IsLiftRealization u_h u₀ H J R T ε_lift` and a full-column-rank frame $V$, any reduced state
trajectory $\Psi_m$ solving $i \dot\Psi_m(s) = P_V H \Psi_m(s)$ from $\Psi_m(0) = P_V J u_0$
approximates the physical semidiscrete solution $u_h(t)$ on $[0, T]$ within
$\varepsilon_{\mathrm{lift}}(t) + \lVert R\rVert_2 \, \delta_V(t)$. -/
theorem fixed_frame_recovered_error_bound {N M m : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] [Fintype m] [DecidableEq m]
    {u_h : ℝ → EuclideanSpace ℂ N} {u₀ : EuclideanSpace ℂ N}
    {H : Matrix M M ℂ} {J : Matrix M N ℂ} {R : Matrix N M ℂ} {T : ℝ} {ε_lift : ℝ → ℝ}
    (hLift : IsLiftRealization u_h u₀ H J R T ε_lift)
    {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    {Ψ_m : ℝ → EuclideanSpace ℂ M}
    (hΨ0 : Ψ_m 0 = (V.mclachlanRangeProj).toEuclideanLin (liftedInitialState J u₀))
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ M, HasDerivAt Ψ_m dΨ s ∧
      Complex.I • dΨ = (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖u_h t - R.toEuclideanLin (Ψ_m t)‖ ≤
      ε_lift t + ‖R‖ * V.mclachlanCumulError H (liftedInitialState J u₀) Ψ_m t := by
  rw [isLiftRealization_iff] at hLift
  rcases hLift with ⟨hH, _, hbound⟩
  have hlifted := fixed_frame_lifted_error_bound hV hH (liftedInitialState J u₀) hΨ0 hΨ ht.1
  set Ψ_exact := liftedState H (liftedInitialState J u₀) t
  have hsplit : u_h t - R.toEuclideanLin (Ψ_m t) =
      (u_h t - R.toEuclideanLin Ψ_exact) + R.toEuclideanLin (Ψ_exact - Ψ_m t) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hR := norm_matrix_toEuclideanLin_le R (Ψ_exact - Ψ_m t)
  have hR' := mul_le_mul_of_nonneg_left hlifted (norm_nonneg R)
  linarith [norm_add_le (u_h t - R.toEuclideanLin Ψ_exact) (R.toEuclideanLin (Ψ_exact - Ψ_m t)),
    hbound t ht, hR, hR']

/-- **Closed-form fixed-frame recovered-state error bound** for `V.mclachlanStateFlow H (J u₀)`. -/
theorem fixed_frame_recovered_error_bound_stateFlow {N M m : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] [Fintype m] [DecidableEq m]
    {u_h : ℝ → EuclideanSpace ℂ N} {u₀ : EuclideanSpace ℂ N}
    {H : Matrix M M ℂ} {J : Matrix M N ℂ} {R : Matrix N M ℂ} {T : ℝ} {ε_lift : ℝ → ℝ}
    (hLift : IsLiftRealization u_h u₀ H J R T ε_lift)
    (V : Matrix M m ℂ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let Ψ₀ := liftedInitialState J u₀
    ‖u_h t - R.toEuclideanLin (V.mclachlanStateFlow H Ψ₀ t)‖ ≤
      ε_lift t + ‖R‖ * V.mclachlanCumulError H Ψ₀ (V.mclachlanStateFlow H Ψ₀) t := by
  intro Ψ₀
  rw [isLiftRealization_iff] at hLift
  rcases hLift with ⟨hH, _, hbound⟩
  have hlifted := fixed_frame_lifted_error_bound_stateFlow V hH Ψ₀ ht.1
  set Ψ_exact := liftedState H Ψ₀ t
  have hsplit : u_h t - R.toEuclideanLin (V.mclachlanStateFlow H Ψ₀ t) =
      (u_h t - R.toEuclideanLin Ψ_exact) +
        R.toEuclideanLin (Ψ_exact - V.mclachlanStateFlow H Ψ₀ t) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hR := norm_matrix_toEuclideanLin_le R (Ψ_exact - V.mclachlanStateFlow H Ψ₀ t)
  have hR' := mul_le_mul_of_nonneg_left hlifted (norm_nonneg R)
  have hb : ‖u_h t - R.toEuclideanLin Ψ_exact‖ ≤ ε_lift t := hbound t ht
  linarith [norm_add_le (u_h t - R.toEuclideanLin Ψ_exact)
    (R.toEuclideanLin (Ψ_exact - V.mclachlanStateFlow H Ψ₀ t)), hb, hR, hR']

/-- **Concrete fixed-frame recovered error bound for 1D Schrödingerized backward diffusion**:
instantiating `fixed_frame_recovered_error_bound_stateFlow` on the warped-phase Fourier lift of
`backwardDiffusionGen ν N_x h` bounds the Euclidean error between the physical backward-diffusion
flow and the recovered McLachlan reduced trajectory by `fourierModalLiftError` plus
`‖fourierLiftRecover N_x r‖ * δ_V(t)`. -/
theorem fixed_frame_recovered_error_bound_backwardDiffusion {m : Type*} [Fintype m] [DecidableEq m]
    (ν : ℝ) (N_x : ℕ) (h : ℝ) {Q : ℕ} (ξ : Fin Q → ℝ) {ψ : Fin Q → ℂ} (hψ : ψ ≠ 0)
    (r : Fin Q → ℂ) (u₀ : EuclideanSpace ℂ (Fin N_x))
    (V : Matrix (Fin N_x × Fin Q) m ℂ) {t T : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let H := fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) ξ
    let Ψ₀ := liftedInitialState (fourierLiftInject N_x ψ) u₀
    ‖semidiscreteFlow (backwardDiffusionGen ν N_x h) u₀ t -
        (fourierLiftRecover N_x r).toEuclideanLin (V.mclachlanStateFlow H Ψ₀ t)‖ ≤
      fourierModalLiftError ν N_x h ξ ψ r u₀ t +
        ‖fourierLiftRecover N_x r‖ *
          V.mclachlanCumulError H Ψ₀ (V.mclachlanStateFlow H Ψ₀) t :=
  fixed_frame_recovered_error_bound_stateFlow
    (isLiftRealization_backwardDiffusion_fourierLift ν N_x h ξ hψ r u₀ T) V ht

/-- **Benchmark instantiation ($N_x = 7$, $Q = 16$, $m = 4$, $\nu = 0.05$, $T = 0.3$)**:
recovered-state error bound on $[0, 0.3]$ for the 4-snapshot McLachlan reduced trajectory built
from $\tau_\ell \in \{0.0, 0.1, 0.2, 0.3\}$ on the 1D warped-phase Fourier lift. -/
theorem fixed_frame_recovered_error_bound_benchmark_N7_Q16 {L_p p_star : ℝ} (hp : -L_p < p_star)
    (u₀ : EuclideanSpace ℂ (Fin 7)) {t : ℝ} (ht : t ∈ Set.Icc 0 (3 / 10)) :
    let H := fourierLiftHamiltonian (backwardDiffusionGen (5 / 100) 7 (1 / 8))
      (warpedFourierFreq 16 L_p)
    let Ψ₀ := liftedInitialState (fourierLiftInject 7 (warpedFourierProfile 16 L_p p_star)) u₀
    let R := fourierLiftRecover 7 (warpedFourierRecoverWeight 16 L_p)
    let V := snapshotFrame H Ψ₀ ![0, 1 / 10, 2 / 10, 3 / 10]
    ‖semidiscreteFlow (backwardDiffusionGen (5 / 100) 7 (1 / 8)) u₀ t -
        R.toEuclideanLin (V.mclachlanStateFlow H Ψ₀ t)‖ ≤
      fourierModalLiftError (5 / 100) 7 (1 / 8) (warpedFourierFreq 16 L_p)
        (warpedFourierProfile 16 L_p p_star) (warpedFourierRecoverWeight 16 L_p) u₀ t +
        ‖R‖ * V.mclachlanCumulError H Ψ₀ (V.mclachlanStateFlow H Ψ₀) t :=
  fixed_frame_recovered_error_bound_stateFlow (isLiftRealization_benchmark_N7_Q16 hp u₀)
    (snapshotFrame _ _ ![0, 1 / 10, 2 / 10, 3 / 10]) ht

end SnapshotAndFixedFrameError

/-! ### 3. Pauli-Sum Estimator Interface and Ancilla Hadamard-Test Schematics -/

section EstimatorAndHadamardTest

/-- Frame matrix $V = [U_1 \phi, \ldots, U_m \phi] \in \mathbb{C}^{M \times m}$ whose columns are
prepared from a reference state $\phi \in \mathbb{C}^M$ by a family of matrices
$U : m \to \mathbb{C}^{M \times M}$. -/
noncomputable def unitaryPreparedFrame {M m : Type*} [Fintype M] [DecidableEq M]
    (U : m → Matrix M M ℂ) (φ : EuclideanSpace ℂ M) : Matrix M m ℂ :=
  Matrix.of fun i j ↦ ((U j).toEuclideanLin φ).ofLp i

/-- Definitional unfolding of `Papers.arxiv_2605_17996.unitaryPreparedFrame`. -/
theorem unitaryPreparedFrame_def {M m : Type*} [Fintype M] [DecidableEq M]
    (U : m → Matrix M M ℂ) (φ : EuclideanSpace ℂ M) :
    unitaryPreparedFrame U φ = Matrix.of fun i j ↦ ((U j).toEuclideanLin φ).ofLp i := rfl

@[simp, grind =]
theorem unitaryPreparedFrame_apply {M m : Type*} [Fintype M] [DecidableEq M]
    (U : m → Matrix M M ℂ) (φ : EuclideanSpace ℂ M) (i : M) (j : m) :
    unitaryPreparedFrame U φ i j = ((U j).toEuclideanLin φ).ofLp i := rfl

/-- Overlap matrix elements of a `unitaryPreparedFrame`:
$S_{j, k} = \langle U_j \phi, U_k \phi\rangle$. -/
theorem unitaryPreparedFrame_mclachlanGram_apply {M m : Type*} [Fintype M] [DecidableEq M]
    (U : m → Matrix M M ℂ) (φ : EuclideanSpace ℂ M) (j k : m) :
    (unitaryPreparedFrame U φ).mclachlanGram j k =
      ⟪(U j).toEuclideanLin φ, (U k).toEuclideanLin φ⟫_ℂ := by
  rw [Matrix.mclachlanGram_apply, euclid_inner_eq_sum]
  simp only [unitaryPreparedFrame_apply]

/-- Projected operator entry of a `unitaryPreparedFrame` for a single matrix $P$:
$(V^\dagger P V)_{j, k} = \langle U_j \phi, P U_k \phi\rangle$. -/
theorem unitaryPreparedFrame_mclachlanProjOp_apply {M m : Type*} [Fintype M] [DecidableEq M]
    (U : m → Matrix M M ℂ) (φ : EuclideanSpace ℂ M) (P : Matrix M M ℂ) (j k : m) :
    (unitaryPreparedFrame U φ).mclachlanProjOp P j k =
      ⟪(U j).toEuclideanLin φ, P.toEuclideanLin ((U k).toEuclideanLin φ)⟫_ℂ := by
  rw [Matrix.mclachlanProjOp_def, Matrix.mul_assoc, Matrix.mul_apply, euclid_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, unitaryPreparedFrame_apply]
  simp only [Matrix.mul_apply, unitaryPreparedFrame_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

/-- **Pauli / operator linear-combination decomposition of projected Hamiltonian entries**: when
$H = \sum_{a \in \alpha} h_a P_a$ and $|v_j\rangle = U_j |\phi\rangle$, each entry $(H_K)_{j, k}$
decomposes into the weighted sum of transition amplitudes
$\sum_{a \in \alpha} h_a \langle U_j \phi, P_a U_k \phi\rangle$. -/
theorem unitaryPreparedFrame_mclachlanProjOp_sum_apply {M m α : Type*}
    [Fintype M] [DecidableEq M] [Fintype α]
    (U : m → Matrix M M ℂ) (φ : EuclideanSpace ℂ M)
    (h_coeff : α → ℂ) (P : α → Matrix M M ℂ) (j k : m) :
    (unitaryPreparedFrame U φ).mclachlanProjOp (∑ a : α, h_coeff a • P a) j k =
      ∑ a : α, h_coeff a *
        ⟪(U j).toEuclideanLin φ, (P a).toEuclideanLin ((U k).toEuclideanLin φ)⟫_ℂ := by
  have hsum : (unitaryPreparedFrame U φ).mclachlanProjOp (∑ a : α, h_coeff a • P a) =
      ∑ a : α, h_coeff a • (unitaryPreparedFrame U φ).mclachlanProjOp (P a) := by
    rw [Matrix.mclachlanProjOp_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mclachlanProjOp_def]
  rw [hsum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, unitaryPreparedFrame_mclachlanProjOp_apply]

/-- `snapshotFrame H Ψ₀ τ` is the `unitaryPreparedFrame` generated by the Schrödinger propagators
$U_\ell = \exp(-i \tau_\ell H)$ acting on $\Psi_0$. -/
theorem snapshotFrame_eq_unitaryPreparedFrame {M m : Type*} [Fintype M] [DecidableEq M]
    (H : Matrix M M ℂ) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ) :
    snapshotFrame H Ψ₀ τ =
      unitaryPreparedFrame (fun ℓ ↦ NormedSpace.exp ((-Complex.I * τ ℓ) • H)) Ψ₀ := by
  ext i j; simp [snapshotFrame_apply, unitaryPreparedFrame_apply, liftedState_def]

/-- **Snapshot-frame Pauli-sum transition formula**: if a Hermitian lifted Hamiltonian $H$ admits a
linear decomposition $H = \sum_{a \in \alpha} h_a P_a$, then the $(j, k)$ entry of the snapshot
projected Hamiltonian equals
$\sum_{a \in \alpha} h_a \langle \Psi(\tau_j), P_a \Psi(\tau_k)\rangle$, which equals
$\sum_{a \in \alpha} h_a \langle \Psi_0, (e^{i \tau_j H} P_a e^{-i \tau_k H}) \Psi_0\rangle$. -/
theorem snapshotFrame_mclachlanProjOp_sum_apply {M m α : Type*}
    [Fintype M] [DecidableEq M] [Fintype α]
    {H : Matrix M M ℂ} (hH : H.IsHermitian) (Ψ₀ : EuclideanSpace ℂ M) (τ : m → ℝ)
    (h_coeff : α → ℂ) (P : α → Matrix M M ℂ) (hdecomp : H = ∑ a : α, h_coeff a • P a)
    (j k : m) :
    (snapshotFrame H Ψ₀ τ).mclachlanProjOp H j k =
      ∑ a : α, h_coeff a *
        ⟪liftedState H Ψ₀ (τ j), (P a).toEuclideanLin (liftedState H Ψ₀ (τ k))⟫_ℂ ∧
    (snapshotFrame H Ψ₀ τ).mclachlanProjOp H j k =
      ∑ a : α, h_coeff a *
        ⟪Ψ₀, (NormedSpace.exp ((Complex.I * τ j) • H) * P a *
          NormedSpace.exp ((-Complex.I * τ k) • H)).toEuclideanLin Ψ₀⟫_ℂ := by
  have h1 : (snapshotFrame H Ψ₀ τ).mclachlanProjOp H j k =
      ∑ a : α, h_coeff a *
        ⟪liftedState H Ψ₀ (τ j), (P a).toEuclideanLin (liftedState H Ψ₀ (τ k))⟫_ℂ := by
    rw [snapshotFrame_eq_unitaryPreparedFrame]
    nth_rw 2 [hdecomp]
    rw [unitaryPreparedFrame_mclachlanProjOp_sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← liftedState_def, ← liftedState_def]
  refine ⟨h1, h1.trans (Finset.sum_congr rfl fun a _ ↦ ?_)⟩
  congr 1
  have hconj : (NormedSpace.exp ((-Complex.I * (τ j : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (τ j : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1; simp
  rw [liftedState_def, liftedState_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]

/-! #### Ancilla-$|0\rangle_a$ Real and Imaginary Hadamard-Test Circuits -/

/-- Output two-branch ancilla-register state
$\bigl(\tfrac{1}{2}(\psi + W\psi),\, \tfrac{1}{2}(\psi - W\psi)\bigr) \in \mathbb{C}^M \times
\mathbb{C}^M$ of the real ancilla-$|0\rangle_a$ Hadamard-test circuit
$(H_a \otimes I)(|0\rangle\langle 0| \otimes I + |1\rangle\langle 1| \otimes W)(H_a \otimes I)
(|0\rangle_a \otimes |\psi\rangle)$. -/
noncomputable def hadamardTestRealState {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    EuclideanSpace ℂ M × EuclideanSpace ℂ M :=
  ((1 / 2 : ℂ) • (ψ + W.toEuclideanLin ψ), (1 / 2 : ℂ) • (ψ - W.toEuclideanLin ψ))

/-- Definitional unfolding of `Papers.arxiv_2605_17996.hadamardTestRealState`. -/
theorem hadamardTestRealState_def {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    hadamardTestRealState ψ W =
      ((1 / 2 : ℂ) • (ψ + W.toEuclideanLin ψ), (1 / 2 : ℂ) • (ψ - W.toEuclideanLin ψ)) := rfl

@[simp, grind =]
theorem hadamardTestRealState_fst {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    (hadamardTestRealState ψ W).1 = (1 / 2 : ℂ) • (ψ + W.toEuclideanLin ψ) := rfl

@[simp, grind =]
theorem hadamardTestRealState_snd {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    (hadamardTestRealState ψ W).2 = (1 / 2 : ℂ) • (ψ - W.toEuclideanLin ψ) := rfl

/-- Ancilla $Z$-measurement probability difference $P(0_a) - P(1_a) = \lVert \psi_{\mathrm{out},0}
\rVert_2^2 - \lVert \psi_{\mathrm{out},1}\rVert_2^2$ of the real Hadamard test. -/
noncomputable def hadamardTestRealDiffProb {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) : ℝ :=
  ‖(hadamardTestRealState ψ W).1‖ ^ 2 - ‖(hadamardTestRealState ψ W).2‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2605_17996.hadamardTestRealDiffProb`. -/
theorem hadamardTestRealDiffProb_def {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    hadamardTestRealDiffProb ψ W =
      ‖(hadamardTestRealState ψ W).1‖ ^ 2 - ‖(hadamardTestRealState ψ W).2‖ ^ 2 := rfl

/-- **Polarization identity for the real Hadamard test**: for any vector $\psi \in \mathbb{C}^M$
and matrix $W \in \mathbb{C}^{M \times M}$, `hadamardTestRealDiffProb ψ W` equals
$\mathrm{Re}\langle \psi, W \psi\rangle$. -/
theorem hadamardTestRealDiffProb_eq_re {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    hadamardTestRealDiffProb ψ W = (⟪ψ, W.toEuclideanLin ψ⟫_ℂ).re := by
  rw [hadamardTestRealDiffProb_def, hadamardTestRealState_fst, hadamardTestRealState_snd,
    norm_smul, norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, mul_pow, mul_pow, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex]; ring

/-- **Born-rule probability normalization of the real Hadamard test**: when
$\lVert \psi\rVert_2 = 1$ and $W \in \mathrm{U}(M)$ is unitary, the two ancilla branch probabilities
sum to $1$. -/
theorem hadamardTestReal_sum_norm_sq_eq_one {M : Type*} [Fintype M] [DecidableEq M]
    {ψ : EuclideanSpace ℂ M} (hψ : ‖ψ‖ = 1) {W : Matrix M M ℂ}
    (hW : W ∈ Matrix.unitaryGroup M ℂ) :
    ‖(hadamardTestRealState ψ W).1‖ ^ 2 + ‖(hadamardTestRealState ψ W).2‖ ^ 2 = 1 := by
  let U : Matrix.unitaryGroup M ℂ := ⟨W, hW⟩
  have hnormW : ‖W.toEuclideanLin ψ‖ = 1 := by
    have hact : W.toEuclideanLin ψ = Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ := by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]
    rw [hact, LinearIsometryEquiv.norm_map, hψ]
  rw [hadamardTestRealState_fst, hadamardTestRealState_snd, norm_smul, norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, mul_pow, mul_pow, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hψ, hnormW]
  ring

/-- Output two-branch ancilla-register state
$\bigl(\tfrac{1}{2}(\psi - i W\psi),\, \tfrac{1}{2}(\psi + i W\psi)\bigr) \in \mathbb{C}^M \times
\mathbb{C}^M$ of the imaginary ancilla-$|0\rangle_a$ Hadamard-test circuit obtained by inserting
$S^\dagger = \mathrm{diag}(1, -i)$ on the ancilla before the final Hadamard gate. -/
noncomputable def hadamardTestImagState {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    EuclideanSpace ℂ M × EuclideanSpace ℂ M :=
  ((1 / 2 : ℂ) • (ψ - Complex.I • W.toEuclideanLin ψ),
   (1 / 2 : ℂ) • (ψ + Complex.I • W.toEuclideanLin ψ))

/-- Definitional unfolding of `Papers.arxiv_2605_17996.hadamardTestImagState`. -/
theorem hadamardTestImagState_def {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    hadamardTestImagState ψ W =
      ((1 / 2 : ℂ) • (ψ - Complex.I • W.toEuclideanLin ψ),
       (1 / 2 : ℂ) • (ψ + Complex.I • W.toEuclideanLin ψ)) := rfl

@[simp, grind =]
theorem hadamardTestImagState_fst {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    (hadamardTestImagState ψ W).1 = (1 / 2 : ℂ) • (ψ - Complex.I • W.toEuclideanLin ψ) := rfl

@[simp, grind =]
theorem hadamardTestImagState_snd {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    (hadamardTestImagState ψ W).2 = (1 / 2 : ℂ) • (ψ + Complex.I • W.toEuclideanLin ψ) := rfl

/-- Ancilla $Z$-measurement probability difference $P(0_a) - P(1_a) = \lVert \psi_{\mathrm{out},0}
\rVert_2^2 - \lVert \psi_{\mathrm{out},1}\rVert_2^2$ of the imaginary Hadamard test. -/
noncomputable def hadamardTestImagDiffProb {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) : ℝ :=
  ‖(hadamardTestImagState ψ W).1‖ ^ 2 - ‖(hadamardTestImagState ψ W).2‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2605_17996.hadamardTestImagDiffProb`. -/
theorem hadamardTestImagDiffProb_def {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    hadamardTestImagDiffProb ψ W =
      ‖(hadamardTestImagState ψ W).1‖ ^ 2 - ‖(hadamardTestImagState ψ W).2‖ ^ 2 := rfl

/-- **Polarization identity for the imaginary Hadamard test**: inserting $S^\dagger$ before the
final ancilla Hadamard yields $P(0_a) - P(1_a) = \mathrm{Im}\langle \psi, W \psi\rangle$. -/
theorem hadamardTestImagDiffProb_eq_im {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    hadamardTestImagDiffProb ψ W = (⟪ψ, W.toEuclideanLin ψ⟫_ℂ).im := by
  have hreal : hadamardTestImagDiffProb ψ W = -hadamardTestRealDiffProb ψ (Complex.I • W) := by
    rw [hadamardTestImagDiffProb_def, hadamardTestRealDiffProb_def, hadamardTestImagState_fst,
      hadamardTestImagState_snd, hadamardTestRealState_fst, hadamardTestRealState_snd,
      map_smul, LinearMap.smul_apply]
    ring
  rw [hreal, hadamardTestRealDiffProb_eq_re, map_smul, LinearMap.smul_apply, inner_smul_right,
    Complex.I_mul_re, neg_neg]

/-- **Born-rule probability normalization of the imaginary Hadamard test**: when
$\lVert \psi\rVert_2 = 1$ and $W \in \mathrm{U}(M)$ is unitary, the two ancilla branch probabilities
sum to $1$. -/
theorem hadamardTestImag_sum_norm_sq_eq_one {M : Type*} [Fintype M] [DecidableEq M]
    {ψ : EuclideanSpace ℂ M} (hψ : ‖ψ‖ = 1) {W : Matrix M M ℂ}
    (hW : W ∈ Matrix.unitaryGroup M ℂ) :
    ‖(hadamardTestImagState ψ W).1‖ ^ 2 + ‖(hadamardTestImagState ψ W).2‖ ^ 2 = 1 := by
  have hIW : Complex.I • W ∈ Matrix.unitaryGroup M ℂ := by
    rw [Matrix.mem_unitaryGroup_iff'] at hW ⊢
    have hstarI : star (Complex.I : ℂ) * Complex.I = 1 := by simp
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hstarI, one_smul, ← Matrix.star_eq_conjTranspose, hW]
  have hsum : ‖(hadamardTestImagState ψ W).1‖ ^ 2 + ‖(hadamardTestImagState ψ W).2‖ ^ 2 =
      ‖(hadamardTestRealState ψ (Complex.I • W)).1‖ ^ 2 +
        ‖(hadamardTestRealState ψ (Complex.I • W)).2‖ ^ 2 := by
    rw [hadamardTestImagState_fst, hadamardTestImagState_snd, hadamardTestRealState_fst,
      hadamardTestRealState_snd, map_smul, LinearMap.smul_apply, add_comm]
  rw [hsum]
  exact hadamardTestReal_sum_norm_sq_eq_one hψ hIW

/-- **Full complex matrix-element reconstruction from the real and imaginary Hadamard tests**:
$\langle \psi, W \psi\rangle = \bigl(\mathrm{hadamardTestRealDiffProb}(\psi, W)\bigr) +
i\,\bigl(\mathrm{hadamardTestImagDiffProb}(\psi, W)\bigr)$. -/
theorem inner_eq_hadamardTest_real_add_I_imag {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ M) (W : Matrix M M ℂ) :
    ⟪ψ, W.toEuclideanLin ψ⟫_ℂ =
      (hadamardTestRealDiffProb ψ W : ℂ) + Complex.I * (hadamardTestImagDiffProb ψ W : ℂ) := by
  rw [hadamardTestRealDiffProb_eq_re, hadamardTestImagDiffProb_eq_im, mul_comm Complex.I,
    Complex.re_add_im]

/-- **Overlap-block Hadamard-test schematic** (`P' = I`, controlled $e^{-i H \delta}$ on unit
initial lifted state $\Psi_0$): for Hermitian $H$, unit state $\lVert \Psi_0\rVert_2 = 1$, and
time lag $\delta = \tau_k - \tau_j$, the real and imaginary Hadamard tests with
$W = \exp(-i \delta H)$ are normalized quantum state branches whose probability differences
reconstruct the exact snapshot Gram entry $S_{j, k} = \langle \Psi_0, e^{-i\delta H}\Psi_0\rangle$.
-/
theorem hadamardTest_overlap_block {M m : Type*} [Fintype M] [DecidableEq M]
    {H : Matrix M M ℂ} (hH : H.IsHermitian) {Ψ₀ : EuclideanSpace ℂ M} (hΨ₀ : ‖Ψ₀‖ = 1)
    (τ : m → ℝ) (j k : m) :
    let δ : ℝ := τ k - τ j
    let W : Matrix M M ℂ := NormedSpace.exp ((-Complex.I * δ) • H)
    ‖(hadamardTestRealState Ψ₀ W).1‖ ^ 2 + ‖(hadamardTestRealState Ψ₀ W).2‖ ^ 2 = 1 ∧
      ‖(hadamardTestImagState Ψ₀ W).1‖ ^ 2 + ‖(hadamardTestImagState Ψ₀ W).2‖ ^ 2 = 1 ∧
      (snapshotFrame H Ψ₀ τ).mclachlanGram j k =
        (hadamardTestRealDiffProb Ψ₀ W : ℂ) + Complex.I * (hadamardTestImagDiffProb Ψ₀ W : ℂ) := by
  intro δ W
  have hW : W ∈ Matrix.unitaryGroup M ℂ := exp_neg_I_mul_smul_mem_unitaryGroup hH δ
  refine ⟨hadamardTestReal_sum_norm_sq_eq_one hΨ₀ hW,
    hadamardTestImag_sum_norm_sq_eq_one hΨ₀ hW, ?_⟩
  rw [snapshotFrame_mclachlanGram_apply hH Ψ₀ τ j k, ← inner_eq_hadamardTest_real_add_I_imag Ψ₀ W,
    liftedState_def]

/-- **Controlled-Pauli Hadamard-test schematic** (controlled $e^{-i H \delta}$ followed by
controlled unitary Pauli term $P_a$, applied to the prepared snapshot state $\Psi(\tau_j)$): for
Hermitian $H = \sum_{a \in \alpha} h_a P_a$ with unitary terms $P_a \in \mathrm{U}(M)$ and unit
initial state $\lVert \Psi_0\rVert_2 = 1$, the controlled operator
$W_a = P_a \exp(-i (\tau_k - \tau_j) H)$ is unitary, both Hadamard-test quadratures on
$\Psi(\tau_j)$ have unit total Born probability, and their weighted sum over $a \in \alpha$
reconstructs the exact projected Hamiltonian entry $(H_K)_{j, k}$. -/
theorem hadamardTest_pauli_transition_block {M m α : Type*}
    [Fintype M] [DecidableEq M] [Fintype α]
    {H : Matrix M M ℂ} (hH : H.IsHermitian) {Ψ₀ : EuclideanSpace ℂ M} (hΨ₀ : ‖Ψ₀‖ = 1)
    (τ : m → ℝ) (h_coeff : α → ℂ) (P : α → Matrix M M ℂ)
    (hP : ∀ a : α, P a ∈ Matrix.unitaryGroup M ℂ)
    (hdecomp : H = ∑ a : α, h_coeff a • P a) (j k : m) :
    let ψ_j : EuclideanSpace ℂ M := liftedState H Ψ₀ (τ j)
    let δ : ℝ := τ k - τ j
    let W : α → Matrix M M ℂ := fun a ↦ P a * NormedSpace.exp ((-Complex.I * δ) • H)
    (∀ a : α,
      ‖(hadamardTestRealState ψ_j (W a)).1‖ ^ 2 +
        ‖(hadamardTestRealState ψ_j (W a)).2‖ ^ 2 = 1 ∧
      ‖(hadamardTestImagState ψ_j (W a)).1‖ ^ 2 +
        ‖(hadamardTestImagState ψ_j (W a)).2‖ ^ 2 = 1) ∧
    (snapshotFrame H Ψ₀ τ).mclachlanProjOp H j k =
      ∑ a : α, h_coeff a *
        ((hadamardTestRealDiffProb ψ_j (W a) : ℂ) +
          Complex.I * (hadamardTestImagDiffProb ψ_j (W a) : ℂ)) := by
  intro ψ_j δ W
  have hnorm_j : ‖ψ_j‖ = 1 := by dsimp [ψ_j]; rw [norm_liftedState_eq hH, hΨ₀]
  have hU_exp : NormedSpace.exp ((-Complex.I * (δ : ℂ)) • H) ∈ Matrix.unitaryGroup M ℂ :=
    exp_neg_I_mul_smul_mem_unitaryGroup hH δ
  have hW_unit (a : α) : W a ∈ Matrix.unitaryGroup M ℂ :=
    Submonoid.mul_mem _ (hP a) hU_exp
  refine ⟨fun a ↦ ⟨hadamardTestReal_sum_norm_sq_eq_one hnorm_j (hW_unit a),
    hadamardTestImag_sum_norm_sq_eq_one hnorm_j (hW_unit a)⟩, ?_⟩
  rw [(snapshotFrame_mclachlanProjOp_sum_apply hH Ψ₀ τ h_coeff P hdecomp j k).1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [← inner_eq_hadamardTest_real_add_I_imag ψ_j (W a)]
  congr 1
  have hstep : (NormedSpace.exp ((-Complex.I * (δ : ℂ)) • H)).toEuclideanLin ψ_j =
      liftedState H Ψ₀ (τ k) := by
    have hsc : (-Complex.I * (δ : ℂ)) + (-Complex.I * (τ j : ℂ)) = -Complex.I * (τ k : ℂ) := by
      dsimp [δ]; push_cast; ring
    dsimp [ψ_j]
    rw [liftedState_def, liftedState_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← NormedSpace.exp_add_smul, hsc]
  dsimp [W]
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hstep]

end EstimatorAndHadamardTest

end Papers.arxiv_2605_17996
