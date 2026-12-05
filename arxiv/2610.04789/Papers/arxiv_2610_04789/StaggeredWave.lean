

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solmaz Kia, "From Inverse Problems to
   Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
   Optimization", arXiv:2610.04789v1, https://arxiv.org/abs/2610.04789v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.TimeIntegration.FilteredTrigonometric
public import Papers.arxiv_2610_04789.BackwardRecursion
public import Papers.arxiv_2610_04789.ProblemFormulation

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Staggered Leapfrog Discretization, Adjoint Recursion, and CFL Stability

This module formalizes Section 6.2 (`sec:staggered`) and the Section 6.3 staggered leapfrog
CFL stability remark (`sec:numerical-demonstration`) of Solmaz Kia, *From Inverse
Problems to Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
Optimization* (`arXiv:2610.04789v1`, `Tutorial.tex`), including the
exact characterization and counterexample for the adjoint substitution discrepancy in Section 6.2.

## Main declarations

* `DiscreteAdjoint.staggeredSpatialOp`, `DiscreteAdjoint.staggeredBoundaryStencil`,
  `DiscreteAdjoint.staggeredSpatialOp_mulVec_eq_stencil`,
  `DiscreteAdjoint.staggeredSpatialOp_entry`,
  `DiscreteAdjoint.staggeredSpatialOp_five`, `DiscreteAdjoint.isSymm_staggeredSpatialOp`,
  `DiscreteAdjoint.posDef_neg_staggeredSpatialOp`, `DiscreteAdjoint.staggeredSpatialOp_const`:
  staggered half-node spatial operator, boundary stencil, symmetry, positivity, and uniform speed.
* `DiscreteAdjoint.staggeredVelStepMatrix`, `DiscreteAdjoint.staggeredDispStepMatrix`,
  `DiscreteAdjoint.staggeredStepMatrix`, `DiscreteAdjoint.staggeredStepMatrix_eq_fromBlocks`,
  `DiscreteAdjoint.staggeredVelStepMatrix_mul_staggeredDispStepMatrix_ne`,
  `DiscreteAdjoint.staggeredResidual`, `DiscreteAdjoint.partialJacX_staggeredResidual`,
  `DiscreteAdjoint.isUnit_partialJacX_staggeredResidual`, `DiscreteAdjoint.staggeredForwardTraj`:
  substep decomposition `A = A₂ A₁`, non-commutativity, space-time residual, and forward trajectory.
* `DiscreteAdjoint.isFirstOrderAdjoint_staggeredResidual_iff_components`,
  `DiscreteAdjoint.isFirstOrderAdjoint_staggeredResidual_quadMisfit_iff`,
  `DiscreteAdjoint.staggeredAdjoint_subst_defect`,
  `DiscreteAdjoint.isFirstOrderAdjoint_staggeredResidual_iff_twoStage`,
  `DiscreteAdjoint.staggered_subst_counterexample`: eliminated and two-stage adjoint recursions,
  exact substitution defect `-Δt L_stag (∂J/∂v^{k-1/2})`, repairs, and velocity counterexample.
* `DiscreteAdjoint.staggeredSpatialOpDeriv`, `DiscreteAdjoint.staggeredSpatialOpDeriv_eq_vecMulVec`,
  `DiscreteAdjoint.staggeredSpatialOp_eq_sum`, `DiscreteAdjoint.coordGrad_staggeredForwardTraj`:
  rank-1 parameter derivatives and exact discrete imaging condition `\eqref{eq:grad-stag}`.
* `DiscreteAdjoint.staggeredModifiedEnergy`, `DiscreteAdjoint.staggeredModifiedEnergy_step`,
  `DiscreteAdjoint.staggeredModifiedEnergy_forwardState`,
  `DiscreteAdjoint.staggeredModifiedEnergy_pos_of_cfl`, `DiscreteAdjoint.staggeredEigenFreq`,
  `DiscreteAdjoint.staggeredStep_const_dstOne_mode`,
  `DiscreteAdjoint.staggeredModifiedEnergy_const_eq_sum_stormerVerlet`,
  `DiscreteAdjoint.staggeredCfl_of_const_eigenFreq`,
  `DiscreteAdjoint.staggeredForwardState_const_mode_bounded`,
  `DiscreteAdjoint.exists_staggeredWitness_fin5_fin3`: modified leapfrog energy conservation,
  CFL stability, DST-I modal reduction to `stormerVerletOscillatorStep`, and `m = 5, N = 3` witness.

## Source correspondence

* Section 6.2 (`sec:staggered`): `eq:L-stag-stencil`,
  `eq:L-stag`, `eq:stag-v`–`eq:F-stag`,
  `eq:lam-u-stag`–`eq:lam-v-stag`, and `eq:grad-stag`, as well as the two-stage reverse sweep
  `isFirstOrderAdjoint_staggeredResidual_iff_twoStage` and velocity-objective substitution
  analysis (`staggeredAdjoint_subst_defect`, `staggered_subst_counterexample`).
* Section 6.3 (`sec:numerical-demonstration`): staggered leapfrog
  modified energy conservation and Courant–Friedrichs–Lewy stability.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open AdjointSensitivity Filter Set Topology
open scoped Matrix

/-! ### 1. Staggered Spatial Operator -/

section StaggeredSpatialOp

/-- Staggered divergence-form 1D discrete spatial operator
`L_stag(p) = -(1 / Δz²) R_m diag(p) R_mᵀ` on `m` interior displacement nodes, using half-node
wave-speed parameters `p : Fin (m + 1) → ℝ` (`c²_{1/2}, ..., c²_{m+1/2}`). -/
noncomputable def staggeredSpatialOp (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -(1 / dz ^ 2) • (Matrix.diffBidiagMatrix m * Matrix.diagonal p * (Matrix.diffBidiagMatrix m)ᵀ)
lemma staggeredSpatialOp_def (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) : staggeredSpatialOp m dz p =
    -(1 / dz ^ 2) •
      (Matrix.diffBidiagMatrix m * Matrix.diagonal p * (Matrix.diffBidiagMatrix m)ᵀ) :=
  rfl
@[simp, grind =] lemma staggeredSpatialOp_apply (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (i j : Fin m) : staggeredSpatialOp m dz p i j = -(1 / dz ^ 2) *
      (Matrix.diffBidiagMatrix m * Matrix.diagonal p * (Matrix.diffBidiagMatrix m)ᵀ) i j := rfl

/-- Boundary-coupled staggered spatial stencil
`(p_{i+1/2}(u_{i+1} - u_i) - p_{i-1/2}(u_i - u_{i-1})) / Δz²` with boundary values `u0, uL`. -/
noncomputable def staggeredBoundaryStencil (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u0 uL : ℝ) (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  let uLeft := if h0 : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else u0
  let uRight := if h1 : i.1 + 1 < m then u ⟨i.1 + 1, h1⟩ else uL
  (p i.succ * (uRight - u i) - p i.castSucc * (u i - uLeft)) / dz ^ 2
lemma staggeredBoundaryStencil_def (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u0 uL : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    staggeredBoundaryStencil m dz p u0 uL u i =
      (p i.succ * ((if h1 : i.1 + 1 < m then u ⟨i.1 + 1, h1⟩ else uL) - u i) -
        p i.castSucc * (u i - (if h0 : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else u0))) / dz ^ 2 := rfl
@[simp, grind =] lemma staggeredBoundaryStencil_apply (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u0 uL : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    staggeredBoundaryStencil m dz p u0 uL u i =
      (p i.succ * ((if h1 : i.1 + 1 < m then u ⟨i.1 + 1, h1⟩ else uL) - u i) -
        p i.castSucc * (u i - (if h0 : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else u0))) / dz ^ 2 := rfl

private lemma diffBidiagMatrix_mulVec_apply (m : ℕ) (g : Fin (m + 1) → ℝ) (i : Fin m) :
    (Matrix.diffBidiagMatrix m *ᵥ g) i = g i.castSucc - g i.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ k : Fin (m + 1), Matrix.diffBidiagMatrix m i k * g k =
      (if k = i.castSucc then g k else 0) + (if k = i.succ then -g k else 0) := fun k ↦ by
    rw [Matrix.diffBidiagMatrix_apply]
    have h1 : (i.1 = k.1) ↔ (k = i.castSucc) := ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by simp [h]⟩
    have h2 : (i.1 + 1 = k.1) ↔ (k = i.succ) :=
      ⟨fun h ↦ Fin.ext (by simp [Fin.val_succ, h]), fun h ↦ by simp [h]⟩
    have hne : i.castSucc ≠ i.succ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [Fin.val_castSucc, Fin.val_succ] at hv
    simp only [h1, h2]
    by_cases hk1 : k = i.castSucc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = i.succ
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]
  simp_rw [hpt, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

private lemma diffBidiagMatrix_transpose_mulVec_apply (m : ℕ) (u : Fin m → ℝ) (j : Fin (m + 1)) :
    ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j =
      (if hj : j.1 < m then u ⟨j.1, hj⟩ else 0) -
        (if hj0 : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ i : Fin m, (Matrix.diffBidiagMatrix m)ᵀ j i * u i =
      (if i.1 = j.1 then u i else 0) + (if i.1 + 1 = j.1 then -u i else 0) := fun i ↦ by
    rw [Matrix.transpose_apply, Matrix.diffBidiagMatrix_apply]
    by_cases h1 : i.1 = j.1
    · simp [h1]
    · by_cases h2 : i.1 + 1 = j.1 <;> simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 : (∑ i : Fin m, if i.1 = j.1 then u i else 0) =
      if hj : j.1 < m then u ⟨j.1, hj⟩ else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩] <;>
        [simp; (intro i _ hi; simp [show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]); simp]
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ j.1 by omega]
  have s2 : (∑ i : Fin m, if i.1 + 1 = j.1 then -u i else 0) =
      -(if hj0 : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 0) := by
    split_ifs with hj0
    · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩] <;>
        [simp [Nat.sub_add_cancel hj0];
         (intro i _ hi; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hi (Fin.ext (by dsimp; omega))]);
         simp]
    · simp only [neg_zero]; exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]
  rw [s1, s2, sub_eq_add_neg]

/-- Explicit tridiagonal entry formula for `staggeredSpatialOp m dz p`, matching
`\eqref{eq:L-stag}`: diagonal entries `-(p_{i-1/2} + p_{i+1/2}) / Δz²`, sub/superdiagonal entries
`p_{i±1/2} / Δz²`, and `0` elsewhere. -/
theorem staggeredSpatialOp_entry (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) (i j : Fin m) :
    staggeredSpatialOp m dz p i j =
      if i.1 = j.1 then -(p i.castSucc + p i.succ) / dz ^ 2
      else if i.1 + 1 = j.1 then p i.succ / dz ^ 2
      else if j.1 + 1 = i.1 then p i.castSucc / dz ^ 2
      else 0 := by
  have hrow : (Matrix.diffBidiagMatrix m * Matrix.diagonal p * (Matrix.diffBidiagMatrix m)ᵀ) i j =
      (Matrix.diffBidiagMatrix m *ᵥ fun k ↦ p k * Matrix.diffBidiagMatrix m j k) i := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [staggeredSpatialOp_apply, hrow, diffBidiagMatrix_mulVec_apply]
  simp only [Matrix.diffBidiagMatrix_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> ring_nf <;> omega

/-- Decomposition of the boundary-coupled stencil `\eqref{eq:L-stag-stencil}` into the interior
matrix-vector product `(staggeredSpatialOp m dz p *ᵥ u) i` plus explicit boundary terms
`(p 0 / Δz²) u₀` (at `i = 0`) and `(p (Fin.last m) / Δz²) u_L` (at `i = m - 1`). -/
theorem staggeredBoundaryStencil_eq_mulVec_add_boundary (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u0 uL : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    staggeredBoundaryStencil m dz p u0 uL u i =
      (staggeredSpatialOp m dz p *ᵥ u) i +
        (if i.1 = 0 then (p 0 / dz ^ 2) * u0 else 0) +
        (if i.1 + 1 = m then (p (Fin.last m) / dz ^ 2) * uL else 0) := by
  have hmul : (staggeredSpatialOp m dz p *ᵥ u) i =
      -(1 / dz ^ 2) * ((Matrix.diffBidiagMatrix m *ᵥ
        fun k ↦ p k * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) k) i) := by
    have hv : (Matrix.diffBidiagMatrix m * Matrix.diagonal p * (Matrix.diffBidiagMatrix m)ᵀ) *ᵥ u =
        Matrix.diffBidiagMatrix m *ᵥ fun k ↦ p k * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) k := by
      rw [← Matrix.mulVec_mulVec u, ← Matrix.mulVec_mulVec ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u)]
      congr 1; ext k; simp [Matrix.mulVec_diagonal]
    rw [staggeredSpatialOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hv]
  rw [staggeredBoundaryStencil_apply, hmul, diffBidiagMatrix_mulVec_apply,
    diffBidiagMatrix_transpose_mulVec_apply, diffBidiagMatrix_transpose_mulVec_apply]
  simp only [Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel]
  rw [show (⟨i.1, i.isLt⟩ : Fin m) = i from Fin.ext rfl]
  split_ifs <;> try omega
  · ring
  · rw [show i.castSucc = 0 from Fin.ext (by simp [Fin.val_castSucc]; omega)]; ring
  · rw [show i.succ = Fin.last m from Fin.ext (by simp [Fin.val_succ]; omega)]; ring
  · rw [show i.castSucc = 0 from Fin.ext (by simp [Fin.val_castSucc]; omega),
      show i.succ = Fin.last m from Fin.ext (by simp [Fin.val_succ]; omega)]; ring

/-- With homogeneous Dirichlet boundary data `u₀ = u_L = 0`, `(staggeredSpatialOp m dz p *ᵥ u) i`
equals `staggeredBoundaryStencil m dz p 0 0 u i` identically. -/
theorem staggeredSpatialOp_mulVec_eq_stencil (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u : Fin m → ℝ) (i : Fin m) :
    (staggeredSpatialOp m dz p *ᵥ u) i = staggeredBoundaryStencil m dz p 0 0 u i := by
  have h := staggeredBoundaryStencil_eq_mulVec_add_boundary m dz p 0 0 u i
  simp only [mul_zero, ite_self, add_zero] at h; exact h.symm

/-- Explicit `5 × 5` matrix check matching `\eqref{eq:L-stag}` for `m = 5` interior nodes and
`6` half-node wave speeds `p 0, ..., p 5`. -/
theorem staggeredSpatialOp_five (dz : ℝ) (p : Fin 6 → ℝ) :
    staggeredSpatialOp 5 dz p = (1 / dz ^ 2) • Matrix.of fun i j : Fin 5 ↦ match i, j with
      | 0, 0 => -(p 0 + p 1) | 0, 1 => p 1 | 1, 0 => p 1 | 1, 1 => -(p 1 + p 2) | 1, 2 => p 2
      | 2, 1 => p 2 | 2, 2 => -(p 2 + p 3) | 2, 3 => p 3 | 3, 2 => p 3 | 3, 3 => -(p 3 + p 4)
      | 3, 4 => p 4 | 4, 3 => p 4 | 4, 4 => -(p 4 + p 5) | _, _ => 0 := by
  ext i j; rw [staggeredSpatialOp_entry, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Symmetry of `staggeredSpatialOp m dz p` for all `m`, `dz`, and `p`. -/
theorem isSymm_staggeredSpatialOp (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) :
    (staggeredSpatialOp m dz p).IsSymm :=
  (Matrix.isSymm_diffBidiag_mul_diagonal_mul_transpose m p).smul _

/-- Transpose identity `(staggeredSpatialOp m dz p)ᵀ = staggeredSpatialOp m dz p`. -/
@[simp] theorem staggeredSpatialOp_transpose (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) :
    (staggeredSpatialOp m dz p)ᵀ = staggeredSpatialOp m dz p :=
  (isSymm_staggeredSpatialOp m dz p).eq

/-- Strict positive definiteness of `-staggeredSpatialOp m dz p` whenever `dz ≠ 0` and every
half-node squared wave speed `p j` is strictly positive. -/
theorem posDef_neg_staggeredSpatialOp (m : ℕ) {dz : ℝ} (hdz : dz ≠ 0)
    {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j) :
    (-staggeredSpatialOp m dz p).PosDef := by
  rw [staggeredSpatialOp_def, neg_smul, neg_neg]
  exact (Matrix.posDef_diffBidiag_mul_diagonal_mul_transpose m hp).smul
    (by positivity : (0 : ℝ) < 1 / dz ^ 2)

/-- Nonvanishing of `staggeredSpatialOp m dz p` when `0 < m`, `dz ≠ 0`, and `∀ j, 0 < p j`. -/
theorem staggeredSpatialOp_ne_zero {m : ℕ} (hm : 0 < m) {dz : ℝ} (hdz : dz ≠ 0)
    {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j) :
    staggeredSpatialOp m dz p ≠ 0 := fun h0 ↦ by
  have hdiag : (0 : ℝ) < (-staggeredSpatialOp m dz p) ⟨0, hm⟩ ⟨0, hm⟩ :=
    (posDef_neg_staggeredSpatialOp m hdz hp).diag_pos
  simp [h0] at hdiag

/-- Uniform-speed specialization: for `p = fun _ ↦ c²`, `staggeredSpatialOp m dz p` equals
`-(c²) • Matrix.dirichletLaplacian1D m dz`. -/
theorem staggeredSpatialOp_const (m : ℕ) (dz c : ℝ) :
    staggeredSpatialOp m dz (fun _ ↦ c ^ 2) = -(c ^ 2) • Matrix.dirichletLaplacian1D m dz := by
  have hdiag : Matrix.diagonal (fun _ : Fin (m + 1) ↦ c ^ 2) = c ^ 2 • 1 := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [staggeredSpatialOp_def, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.diffBidiagMatrix_mul_transpose, Matrix.dirichletLaplacian1D_def, smul_smul, smul_smul]
  congr 1; ring

end StaggeredSpatialOp

/-! ### 2. Substep Decomposition and Space-Time System -/

section SubstepAndResidual

/-- Velocity half-step matrix `A₁` updating `v^{k+1/2} = v^{k-1/2} + Δt L_stag(p) u^k` while
leaving `u^k` unchanged. -/
noncomputable def staggeredVelStepMatrix (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 (dt • staggeredSpatialOp m dz p) 1
lemma staggeredVelStepMatrix_def (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredVelStepMatrix m dt dz p =
      Matrix.fromBlocks 1 0 (dt • staggeredSpatialOp m dz p) 1 := rfl
@[simp, grind =] lemma staggeredVelStepMatrix_apply (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (r c : Fin m ⊕ Fin m) :
    staggeredVelStepMatrix m dt dz p r c =
      Matrix.fromBlocks 1 0 (dt • staggeredSpatialOp m dz p) 1 r c := rfl

/-- Displacement full-step matrix `A₂` updating `u^{k+1} = u^k + Δt v^{k+1/2}` while leaving
`v^{k+1/2}` unchanged. -/
def staggeredDispStepMatrix (m : ℕ) (dt : ℝ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (dt • 1) 0 1
lemma staggeredDispStepMatrix_def (m : ℕ) (dt : ℝ) :
    staggeredDispStepMatrix m dt = Matrix.fromBlocks 1 (dt • 1) 0 1 := rfl
@[simp, grind =] lemma staggeredDispStepMatrix_apply (m : ℕ) (dt : ℝ) (r c : Fin m ⊕ Fin m) :
    staggeredDispStepMatrix m dt r c = Matrix.fromBlocks 1 (dt • 1) 0 1 r c := rfl

/-- Eliminated staggered leapfrog single-step transition matrix `A(p) = A₂ A₁`. -/
noncomputable def staggeredStepMatrix (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  staggeredDispStepMatrix m dt * staggeredVelStepMatrix m dt dz p
lemma staggeredStepMatrix_def (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredStepMatrix m dt dz p =
      staggeredDispStepMatrix m dt * staggeredVelStepMatrix m dt dz p := rfl

/-- Explicit `2 × 2` block representation `\eqref{eq:A-stag}` of `staggeredStepMatrix`:
`fromBlocks (1 + Δt² L_stag) (Δt I) (Δt L_stag) I`. -/
theorem staggeredStepMatrix_eq_fromBlocks (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredStepMatrix m dt dz p =
      Matrix.fromBlocks (1 + dt ^ 2 • staggeredSpatialOp m dz p) (dt • 1)
        (dt • staggeredSpatialOp m dz p) 1 := by
  rw [staggeredStepMatrix_def, staggeredDispStepMatrix_def, staggeredVelStepMatrix_def,
    Matrix.fromBlocks_multiply]
  simp [smul_smul, sq]

@[simp, grind =] lemma staggeredStepMatrix_apply (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (r c : Fin m ⊕ Fin m) :
    staggeredStepMatrix m dt dz p r c =
      Matrix.fromBlocks (1 + dt ^ 2 • staggeredSpatialOp m dz p) (dt • 1)
        (dt • staggeredSpatialOp m dz p) 1 r c := by
  rw [staggeredStepMatrix_eq_fromBlocks]

/-- Action of the velocity half-step matrix `A₁` on `(u, v)`. -/
theorem staggeredVelStepMatrix_mulVec (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u v : Fin m → ℝ) :
    staggeredVelStepMatrix m dt dz p *ᵥ Sum.elim u v =
      Sum.elim u (v + dt • (staggeredSpatialOp m dz p *ᵥ u)) := by
  rw [staggeredVelStepMatrix_def, Matrix.fromBlocks_mulVec]; simp [Matrix.smul_mulVec, add_comm]

/-- Action of the displacement substep matrix `A₂` on `(u, v)`. -/
theorem staggeredDispStepMatrix_mulVec (m : ℕ) (dt : ℝ) (u v : Fin m → ℝ) :
    staggeredDispStepMatrix m dt *ᵥ Sum.elim u v = Sum.elim (u + dt • v) v := by
  rw [staggeredDispStepMatrix_def, Matrix.fromBlocks_mulVec]; simp [Matrix.smul_mulVec]

/-- Two-stage leapfrog interpretation of `staggeredStepMatrix *ᵥ Sum.elim u v`, matching
`\eqref{eq:stag-v}`–`\eqref{eq:stag-u}`: `vHalf = v + Δt L_stag u`, `uNext = u + Δt vHalf`. -/
theorem staggeredStepMatrix_mulVec (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u v : Fin m → ℝ) :
    let vHalf := v + dt • (staggeredSpatialOp m dz p *ᵥ u)
    staggeredStepMatrix m dt dz p *ᵥ Sum.elim u v = Sum.elim (u + dt • vHalf) vHalf := by
  rw [staggeredStepMatrix_def, ← Matrix.mulVec_mulVec, staggeredVelStepMatrix_mulVec,
    staggeredDispStepMatrix_mulVec]

theorem staggeredStepMatrix_mulVec_inl (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (z : Fin m ⊕ Fin m → ℝ) :
    (fun i ↦ (staggeredStepMatrix m dt dz p *ᵥ z) (Sum.inl i)) =
      (z ∘ Sum.inl) + dt • ((z ∘ Sum.inr) + dt • (staggeredSpatialOp m dz p *ᵥ (z ∘ Sum.inl))) := by
  conv_lhs => rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) by ext s; cases s <;> rfl,
    staggeredStepMatrix_mulVec]
  rfl

theorem staggeredStepMatrix_mulVec_inr (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (z : Fin m ⊕ Fin m → ℝ) :
    (fun i ↦ (staggeredStepMatrix m dt dz p *ᵥ z) (Sum.inr i)) =
      (z ∘ Sum.inr) + dt • (staggeredSpatialOp m dz p *ᵥ (z ∘ Sum.inl)) := by
  conv_lhs => rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) by ext s; cases s <;> rfl,
    staggeredStepMatrix_mulVec]
  rfl

/-- Non-commutativity of the velocity and displacement substeps: `A₁ * A₂ ≠ A₂ * A₁` whenever
`Δt ≠ 0` and `L_stag ≠ 0`. -/
theorem staggeredVelStepMatrix_mul_staggeredDispStepMatrix_ne {m : ℕ} {dt dz : ℝ}
    {p : Fin (m + 1) → ℝ} (hdt : dt ≠ 0) (hL : staggeredSpatialOp m dz p ≠ 0) :
    staggeredVelStepMatrix m dt dz p * staggeredDispStepMatrix m dt ≠
      staggeredDispStepMatrix m dt * staggeredVelStepMatrix m dt dz p := by
  rw [staggeredVelStepMatrix_def, staggeredDispStepMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    ne_eq, Matrix.fromBlocks_inj]
  rintro ⟨h11, -, -, -⟩
  have hsub := congrArg (fun M ↦ M - 1) h11.symm
  simp only [add_sub_cancel_left, sub_self, Matrix.smul_mul, Matrix.one_mul, smul_smul] at hsub
  rcases smul_eq_zero.mp hsub with hdt2 | hL0
  · exact hdt (mul_self_eq_zero.mp hdt2)
  · exact hL hL0

/-- Non-commutativity `A₁ * A₂ ≠ A₂ * A₁` under the physical grid hypotheses `0 < m`, `Δt ≠ 0`,
`Δz ≠ 0`, and `∀ j, 0 < p j`. -/
theorem staggeredVelStepMatrix_mul_staggeredDispStepMatrix_ne_of_pos {m : ℕ} (hm : 0 < m)
    {dt dz : ℝ} (hdt : dt ≠ 0) (hdz : dz ≠ 0) {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j) :
    staggeredVelStepMatrix m dt dz p * staggeredDispStepMatrix m dt ≠
      staggeredDispStepMatrix m dt * staggeredVelStepMatrix m dt dz p :=
  staggeredVelStepMatrix_mul_staggeredDispStepMatrix_ne hdt (staggeredSpatialOp_ne_zero hm hdz hp)

/-- Transpose of `staggeredStepMatrix`: `Aᵀ = A₁ᵀ * A₂ᵀ` equals
`fromBlocks (1 + Δt² L_stag) (Δt L_stag) (Δt I) I`. -/
theorem staggeredStepMatrix_transpose (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ) :
    (staggeredStepMatrix m dt dz p)ᵀ =
      (staggeredVelStepMatrix m dt dz p)ᵀ * (staggeredDispStepMatrix m dt)ᵀ ∧
    (staggeredStepMatrix m dt dz p)ᵀ =
      Matrix.fromBlocks (1 + dt ^ 2 • staggeredSpatialOp m dz p) (dt • staggeredSpatialOp m dz p)
        (dt • 1) 1 := by
  refine ⟨by rw [staggeredStepMatrix_def, Matrix.transpose_mul], ?_⟩
  rw [staggeredStepMatrix_eq_fromBlocks, Matrix.fromBlocks_transpose]
  simp [Matrix.transpose_smul, staggeredSpatialOp_transpose]

/-- Single-step residual `x_{k+1} - A(p) x_k` for the staggered leapfrog discretization. -/
noncomputable def staggeredStep (m : ℕ) (dt dz : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) : Fin m ⊕ Fin m → ℝ :=
  xNext - staggeredStepMatrix m dt dz p *ᵥ xCurr
lemma staggeredStep_def (m : ℕ) (dt dz : ℝ) (xNext xCurr : Fin m ⊕ Fin m → ℝ)
    (p : Fin (m + 1) → ℝ) :
    staggeredStep m dt dz xNext xCurr p = xNext - staggeredStepMatrix m dt dz p *ᵥ xCurr := rfl
@[simp, grind =] lemma staggeredStep_apply (m : ℕ) (dt dz : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) (s : Fin m ⊕ Fin m) :
    staggeredStep m dt dz xNext xCurr p s =
      xNext s - (staggeredStepMatrix m dt dz p *ᵥ xCurr) s := rfl

/-- Full space-time staggered constraint `\eqref{eq:F-stag}` assembled via
`BackwardRecursion.timeMarchResidual`. -/
noncomputable def staggeredResidual (N m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ) :
    (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin (m + 1) → ℝ) → (Fin N × (Fin m ⊕ Fin m) → ℝ) :=
  timeMarchResidual (fun _ ↦ staggeredStep m dt dz) x₀
lemma staggeredResidual_def (N m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ) :
    staggeredResidual N m dt dz x₀ = timeMarchResidual (fun _ ↦ staggeredStep m dt dz) x₀ := rfl
@[simp, grind =] lemma staggeredResidual_apply (N m : ℕ) (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin (m + 1) → ℝ)
    (k : Fin N) (s : Fin m ⊕ Fin m) :
    staggeredResidual N m dt dz x₀ x p (k, s) =
      staggeredStep m dt dz (fun j ↦ x (k, j)) (timeMarchPrevState x₀ x k) p s := by
  rw [staggeredResidual_def, timeMarchResidual_apply]

private lemma contDiff_staggeredStepMatrix_entry (m : ℕ) (dt dz : ℝ) (r c : Fin m ⊕ Fin m) :
    ContDiff ℝ ⊤ (fun p : Fin (m + 1) → ℝ ↦ staggeredStepMatrix m dt dz p r c) := by
  have hL : ∀ i j : Fin m, ContDiff ℝ ⊤ (fun p ↦ staggeredSpatialOp m dz p i j) := fun i j ↦ by
    have heq : (fun p ↦ staggeredSpatialOp m dz p i j) = fun p : Fin (m + 1) → ℝ ↦ ∑ k,
        -(1 / dz ^ 2) * Matrix.diffBidiagMatrix m i k * Matrix.diffBidiagMatrix m j k * p k := by
      ext p; rw [staggeredSpatialOp_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact ContDiff.sum fun k _ ↦
      contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).contDiff
  cases r <;> cases c <;> simp only [staggeredStepMatrix_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
    [exact contDiff_const.add (contDiff_const.mul (hL _ _)); exact contDiff_const;
     exact contDiff_const.mul (hL _ _); exact contDiff_const]

private lemma contDiff_staggeredStep_triple (m : ℕ) (dt dz : ℝ) :
    ContDiff ℝ ⊤ (fun q : (Fin m ⊕ Fin m → ℝ) × (Fin m ⊕ Fin m → ℝ) × (Fin (m + 1) → ℝ) ↦
      staggeredStep m dt dz q.1 q.2.1 q.2.2) := by
  rw [contDiff_pi]; intro s
  have h : ContDiff ℝ ⊤ (fun q : (Fin m ⊕ Fin m → ℝ) × (Fin m ⊕ Fin m → ℝ) × (Fin (m + 1) → ℝ) ↦
      q.1 s - ∑ c : Fin m ⊕ Fin m, staggeredStepMatrix m dt dz q.2.2 s c * q.2.1 c) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s).contDiff).comp contDiff_fst).sub
      (ContDiff.sum fun c _ ↦
        ((contDiff_staggeredStepMatrix_entry m dt dz s c).comp (contDiff_snd.comp contDiff_snd)).mul
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) c).contDiff).comp
            (contDiff_fst.comp contDiff_snd)))
  simpa only [staggeredStep_apply, Matrix.mulVec, dotProduct] using h

private lemma staggeredStep_differentiableAt (m : ℕ) (dt dz : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) :
    DifferentiableAt ℝ (fun q : (Fin m ⊕ Fin m → ℝ) × (Fin m ⊕ Fin m → ℝ) × (Fin (m + 1) → ℝ) ↦
      staggeredStep m dt dz q.1 q.2.1 q.2.2) (xNext, xCurr, p) :=
  (contDiff_staggeredStep_triple m dt dz).differentiable (by simp) _

private lemma staggeredStep_uncurry_diff (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (y z : Fin m ⊕ Fin m → ℝ) :
    DifferentiableAt ℝ (Function.uncurry fun y' z' ↦ staggeredStep m dt dz y' z' p) (y, z) :=
  ((contDiff_staggeredStep_triple m dt dz).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).differentiable (by simp) (y, z)

private lemma coordJacobian_staggeredStep_y (m : ℕ) (dt dz : ℝ)
    (y z : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) :
    coordJacobian (fun y' ↦ staggeredStep m dt dz y' z p) y = 1 := by
  have hf : HasFDerivAt (fun y' : Fin m ⊕ Fin m → ℝ ↦ y' - staggeredStepMatrix m dt dz p *ᵥ z)
      (ContinuousLinearMap.id ℝ (Fin m ⊕ Fin m → ℝ)) y := (hasFDerivAt_id y).sub_const _
  ext r c
  have heq : (fun y' ↦ staggeredStep m dt dz y' z p) =
      fun y' ↦ y' - staggeredStepMatrix m dt dz p *ᵥ z := by ext y' s; simp [staggeredStep_apply]
  rw [heq, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma coordJacobian_staggeredStep_z (m : ℕ) (dt dz : ℝ)
    (y z : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) :
    coordJacobian (fun z' ↦ staggeredStep m dt dz y z' p) z = -staggeredStepMatrix m dt dz p := by
  ext r c
  let L : (Fin m ⊕ Fin m → ℝ) →L[ℝ] ℝ := ∑ s : Fin m ⊕ Fin m,
    (-staggeredStepMatrix m dt dz p r s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s
  rw [coordJacobian_apply, show (fun z' ↦ staggeredStep m dt dz y z' p r) = fun z' ↦ y r + L z' by
    ext z'; simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, neg_mul, Finset.sum_neg_distrib, staggeredStep_apply,
      Matrix.mulVec, dotProduct, sub_eq_add_neg], (L.hasFDerivAt.const_add (y r)).fderiv]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single c] <;> [simp; (intro s _ hs; simp [hs.symm]); simp]

/-- State Jacobian of `staggeredResidual`: the block lower-bidiagonal matrix `\eqref{eq:F-stag}`
with identity diagonal blocks and `-staggeredStepMatrix m dt dz p` subdiagonal blocks. -/
theorem partialJacX_staggeredResidual (N m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin (m + 1) → ℝ) :
    partialJacX (staggeredResidual N m dt dz x₀) x p =
      blockLowerBidiag (fun _ ↦ 1) (fun _ ↦ -staggeredStepMatrix m dt dz p) := by
  rw [staggeredResidual_def, partialJacX_timeMarchResidual _ x₀ x p
    fun k ↦ staggeredStep_uncurry_diff m dt dz p _ _]
  congr 1 <;> funext k <;>
    [exact coordJacobian_staggeredStep_y m dt dz _ _ p;
     exact coordJacobian_staggeredStep_z m dt dz _ _ p]

/-- Unconditional invertibility of `partialJacX (staggeredResidual N m dt dz x₀) x p`. -/
theorem isUnit_partialJacX_staggeredResidual (N m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin (m + 1) → ℝ) :
    IsUnit (partialJacX (staggeredResidual N m dt dz x₀) x p) := by
  rw [partialJacX_staggeredResidual, isUnit_blockLowerBidiag_iff]
  intro _; exact isUnit_one

/-- Recursive forward state `x^k = A(p)^k x₀` for the staggered leapfrog time marching. -/
noncomputable def staggeredForwardState (m : ℕ) (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) : ℕ → (Fin m ⊕ Fin m → ℝ)
  | 0 => x₀
  | k + 1 => staggeredStepMatrix m dt dz p *ᵥ staggeredForwardState m dt dz x₀ p k
lemma staggeredForwardState_def (m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredForwardState m dt dz x₀ p =
      Nat.rec x₀ (fun _ prev ↦ staggeredStepMatrix m dt dz p *ᵥ prev) :=
  funext fun k ↦ Nat.recOn k rfl fun _ ih ↦ congrArg _ ih

@[simp, grind =] lemma staggeredForwardState_zero (m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ)
    (p : Fin (m + 1) → ℝ) :
    staggeredForwardState m dt dz x₀ p 0 = x₀ := rfl
@[simp, grind =] lemma staggeredForwardState_succ (m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ)
    (p : Fin (m + 1) → ℝ) (k : ℕ) :
    staggeredForwardState m dt dz x₀ p (k + 1) =
      staggeredStepMatrix m dt dz p *ᵥ staggeredForwardState m dt dz x₀ p k := rfl

/-- Exact stacked forward trajectory `(x^1, ..., x^N)` solving `staggeredResidual = 0`. -/
noncomputable def staggeredForwardTraj (N m : ℕ) (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) : Fin N × (Fin m ⊕ Fin m) → ℝ :=
  fun q ↦ staggeredForwardState m dt dz x₀ p (q.1.1 + 1) q.2
lemma staggeredForwardTraj_def (N m : ℕ) (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredForwardTraj N m dt dz x₀ p =
      fun q ↦ staggeredForwardState m dt dz x₀ p (q.1.1 + 1) q.2 := rfl
@[simp, grind =] lemma staggeredForwardTraj_apply (N m : ℕ) (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) (k : Fin N) (s : Fin m ⊕ Fin m) :
    staggeredForwardTraj N m dt dz x₀ p (k, s) =
      staggeredForwardState m dt dz x₀ p (k.1 + 1) s := rfl

/-- Exact satisfaction of `staggeredResidual` along `staggeredForwardTraj`. -/
@[simp] theorem staggeredResidual_staggeredForwardTraj (N m : ℕ) (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredResidual N m dt dz x₀ (staggeredForwardTraj N m dt dz x₀ p) p = 0 := by
  ext ⟨k, s⟩
  rw [staggeredResidual_apply, staggeredStep_apply, staggeredForwardTraj_apply,
    staggeredForwardState_succ, show timeMarchPrevState x₀ (staggeredForwardTraj N m dt dz x₀ p) k =
      staggeredForwardState m dt dz x₀ p k.1 by
      rw [timeMarchPrevState_def]; split_ifs with hk
      · simp [hk]
      · ext j; rw [staggeredForwardTraj_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)],
    sub_self, Pi.zero_apply]

/-- Uniqueness of the forward trajectory solving `staggeredResidual N m dt dz x₀ x p = 0`. -/
theorem eq_staggeredForwardTraj_of_staggeredResidual_eq_zero {N m : ℕ} {dt dz : ℝ}
    {x₀ : Fin m ⊕ Fin m → ℝ} {x : Fin N × (Fin m ⊕ Fin m) → ℝ} {p : Fin (m + 1) → ℝ}
    (h : staggeredResidual N m dt dz x₀ x p = 0) :
    x = staggeredForwardTraj N m dt dz x₀ p := by
  suffices hstep : ∀ (j : ℕ) (hj : j < N),
      (fun s ↦ x (⟨j, hj⟩, s)) = staggeredForwardState m dt dz x₀ p (j + 1) from
    funext fun ⟨k, s⟩ ↦ congrFun (hstep k.1 k.isLt) s
  intro j; induction j with
  | zero =>
    intro hj; ext s; have hrow := congrFun h (⟨0, hj⟩, s)
    simpa [staggeredResidual_apply, staggeredStep_apply, timeMarchPrevState_def, sub_eq_zero]
      using hrow
  | succ j ih =>
    intro hj; ext s; have hrow := congrFun h (⟨j + 1, hj⟩, s)
    simp only [staggeredResidual_apply, staggeredStep_apply, timeMarchPrevState_def,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Pi.zero_apply, sub_eq_zero] at hrow
    rw [hrow, staggeredForwardState_succ, ← ih (Nat.lt_of_succ_lt hj)]

/-- Smoothness (`ContDiff ℝ ⊤`) of the parameter-to-trajectory map
`p ↦ staggeredForwardTraj N m dt dz x₀ p`. -/
theorem contDiff_staggeredForwardTraj (N m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ) :
    ContDiff ℝ ⊤ (staggeredForwardTraj N m dt dz x₀) := by
  have hstate : ∀ k : ℕ, ContDiff ℝ ⊤ (fun p ↦ staggeredForwardState m dt dz x₀ p k) := fun k ↦ by
    induction k with
    | zero => simpa using contDiff_const
    | succ k ih =>
      rw [contDiff_pi]; intro r; simp only [staggeredForwardState_succ, Matrix.mulVec, dotProduct]
      exact ContDiff.sum fun c _ ↦
        (contDiff_staggeredStepMatrix_entry m dt dz r c).mul ((contDiff_pi.mp ih) c)
  rw [contDiff_pi]; rintro ⟨k, s⟩; exact (contDiff_pi.mp (hstate (k.1 + 1))) s

/-- Everywhere differentiability of `staggeredForwardTraj N m dt dz x₀` in `p`. -/
theorem differentiable_staggeredForwardTraj (N m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ) :
    Differentiable ℝ (staggeredForwardTraj N m dt dz x₀) :=
  (contDiff_staggeredForwardTraj N m dt dz x₀).differentiable (by simp)

end SubstepAndResidual

/-! ### 3. Eliminated and Two-Stage Adjoint Recursion & Source Erratum -/

section StaggeredAdjoint

/-- Componentwise characterization of `IsFirstOrderAdjoint` for `staggeredResidual` on `n + 1`
time steps, matching `\eqref{eq:lam-u-stag}`–`\eqref{eq:lam-v-stag}` (using `L_stagᵀ = L_stag`). -/
theorem isFirstOrderAdjoint_staggeredResidual_iff_components {n m : ℕ} (dt dz : ℝ)
    (J : (Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) → (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ)
    (p : Fin (m + 1) → ℝ) (lam : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) :
    IsFirstOrderAdjoint J (staggeredResidual (n + 1) m dt dz x₀) x p lam ↔
      ((fun i ↦ lam (Fin.last n, Sum.inl i)) =
          -(fun i ↦ partialGradX J x p (Fin.last n, Sum.inl i)) ∧
        (fun i ↦ lam (Fin.last n, Sum.inr i)) =
          -(fun i ↦ partialGradX J x p (Fin.last n, Sum.inr i))) ∧
      (∀ k : Fin n,
        let lamU_next := fun i ↦ lam (k.succ, Sum.inl i)
        let lamV_next := fun i ↦ lam (k.succ, Sum.inr i)
        let gradU := fun i ↦ partialGradX J x p (k.castSucc, Sum.inl i)
        let gradV := fun i ↦ partialGradX J x p (k.castSucc, Sum.inr i)
        (fun i ↦ lam (k.castSucc, Sum.inl i)) =
          (1 + dt ^ 2 • staggeredSpatialOp m dz p) *ᵥ lamU_next +
            (dt • staggeredSpatialOp m dz p) *ᵥ lamV_next - gradU ∧
        (fun i ↦ lam (k.castSucc, Sum.inr i)) = dt • lamU_next + lamV_next - gradV) := by
  rw [staggeredResidual_def, isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep _ _ _ _ _ _
    fun k ↦ staggeredStep_uncurry_diff m dt dz p _ _, isBackwardAdjointSweep_iff]
  have hB : ∀ k : Fin (n + 1),
      coordJacobian (fun y ↦ staggeredStep m dt dz y (timeMarchPrevState x₀ x k) p)
        (fun s ↦ x (k, s)) = 1 := fun k ↦ coordJacobian_staggeredStep_y m dt dz _ _ p
  have hA : ∀ k : Fin (n + 1),
      coordJacobian (fun z ↦ staggeredStep m dt dz (fun s ↦ x (k, s)) z p)
        (timeMarchPrevState x₀ x k) = -staggeredStepMatrix m dt dz p :=
    fun k ↦ coordJacobian_staggeredStep_z m dt dz _ _ p
  simp_rw [hB, hA, Matrix.transpose_one, Matrix.one_mulVec, Matrix.transpose_neg, Matrix.neg_mulVec]
  have hT := (staggeredStepMatrix_transpose m dt dz p).2
  have hsplit : ∀ a b : Fin (n + 1),
      (fun s ↦ lam (a, s)) + -((staggeredStepMatrix m dt dz p)ᵀ *ᵥ fun s ↦ lam (b, s)) =
        (fun s ↦ -partialGradX J x p (a, s)) ↔
      (fun i ↦ lam (a, Sum.inl i)) =
        (1 + dt ^ 2 • staggeredSpatialOp m dz p) *ᵥ (fun i ↦ lam (b, Sum.inl i)) +
          (dt • staggeredSpatialOp m dz p) *ᵥ (fun i ↦ lam (b, Sum.inr i)) -
          (fun i ↦ partialGradX J x p (a, Sum.inl i)) ∧
      (fun i ↦ lam (a, Sum.inr i)) =
        dt • (fun i ↦ lam (b, Sum.inl i)) + (fun i ↦ lam (b, Sum.inr i)) -
          (fun i ↦ partialGradX J x p (a, Sum.inr i)) := fun a b ↦ by
    rw [hT, show (fun s ↦ lam (b, s)) =
      Sum.elim (fun i ↦ lam (b, Sum.inl i)) (fun i ↦ lam (b, Sum.inr i)) by ext s; cases s <;> rfl,
      Matrix.fromBlocks_mulVec]
    simp only [Matrix.one_mulVec, Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hlin : ∀ x y z : ℝ, x + -y = -z ↔ x = y - z := fun _ _ _ ↦ by
      constructor <;> intro h <;> linarith
    simp only [funext_iff, Sum.forall, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Sum.elim_inl,
      Sum.elim_inr, hlin]
  constructor
  · rintro ⟨hterm, hstep⟩; refine ⟨?_, fun k ↦ ?_⟩
    · have hlast := hterm (Fin.last n) (by simp)
      constructor <;> ext i <;> [exact congrFun hlast (Sum.inl i); exact congrFun hlast (Sum.inr i)]
    · have hk : k.castSucc.1 + 1 < n + 1 := by
        rw [Fin.val_castSucc]; exact Nat.succ_lt_succ k.isLt
      have hs := hstep k.castSucc hk
      rw [show (⟨k.castSucc.1 + 1, hk⟩ : Fin (n + 1)) = k.succ from
        Fin.ext (by simp [Fin.val_castSucc])] at hs
      exact (hsplit k.castSucc k.succ).mp hs
  · rintro ⟨⟨htU, htV⟩, hstep⟩; refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [show k = Fin.last n from Fin.ext (by simp; omega)]
      ext s; cases s <;> [exact congrFun htU _; exact congrFun htV _]
    · let k' : Fin n := ⟨k.1, by omega⟩
      obtain ⟨hsU, hsV⟩ := hstep k'
      rw [show k'.castSucc = k from Fin.ext (by simp [k']),
        show k'.succ = ⟨k.1 + 1, hk⟩ from Fin.ext (by simp [k'])] at hsU hsV
      exact (hsplit k ⟨k.1 + 1, hk⟩).mpr ⟨hsU, hsV⟩

/-- Repaired general two-stage reverse sweep (`Aᵀ = A₁ᵀ A₂ᵀ`): form intermediate velocity adjoint
`lamVTilde = Δt λ_u^{k+1} + λ_v^{k+1/2}`, propagate `λ_u^k`, and subtract `∂J/∂v^{k-1/2}`. -/
theorem isFirstOrderAdjoint_staggeredResidual_iff_twoStage {n m : ℕ} (dt dz : ℝ)
    (J : (Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) → (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ)
    (p : Fin (m + 1) → ℝ) (lam : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) :
    IsFirstOrderAdjoint J (staggeredResidual (n + 1) m dt dz x₀) x p lam ↔
      ((fun i ↦ lam (Fin.last n, Sum.inl i)) =
          -(fun i ↦ partialGradX J x p (Fin.last n, Sum.inl i)) ∧
        (fun i ↦ lam (Fin.last n, Sum.inr i)) =
          -(fun i ↦ partialGradX J x p (Fin.last n, Sum.inr i))) ∧
      (∀ k : Fin n,
        let lamU_next := fun i ↦ lam (k.succ, Sum.inl i)
        let lamV_next := fun i ↦ lam (k.succ, Sum.inr i)
        let lamVTilde := dt • lamU_next + lamV_next
        let gradU := fun i ↦ partialGradX J x p (k.castSucc, Sum.inl i)
        let gradV := fun i ↦ partialGradX J x p (k.castSucc, Sum.inr i)
        (fun i ↦ lam (k.castSucc, Sum.inl i)) =
          lamU_next + dt • (staggeredSpatialOp m dz p *ᵥ lamVTilde) - gradU ∧
        (fun i ↦ lam (k.castSucc, Sum.inr i)) = lamVTilde - gradV) := by
  rw [isFirstOrderAdjoint_staggeredResidual_iff_components]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ and_congr_left fun _ ↦ ?_
  simp [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, smul_smul, sq, add_assoc]

/-- Specialization of the staggered adjoint recursion to
`quadMisfitObj (sensorObsMatrix (n + 1) m S)`: terminal velocity adjoints vanish and every
backward velocity adjoint satisfies `∂J/∂v = 0`. -/
theorem isFirstOrderAdjoint_staggeredResidual_quadMisfit_iff {n m : ℕ}
    (dt dz : ℝ) (S : Finset (Fin m)) (d : Fin (n + 1) × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (Fin (m + 1) → ℝ) → ℝ) (x₀ : Fin m ⊕ Fin m → ℝ) (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ)
    (p : Fin (m + 1) → ℝ) (lam : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) :
    IsFirstOrderAdjoint (quadMisfitObj (sensorObsMatrix (n + 1) m S) d β R)
        (staggeredResidual (n + 1) m dt dz x₀) x p lam ↔
      ((∀ i : Fin m, lam (Fin.last n, Sum.inl i) =
          if hi : i ∈ S then -(x (Fin.last n, Sum.inl i) - d (Fin.last n, ⟨i, hi⟩)) else 0) ∧
        (fun i ↦ lam (Fin.last n, Sum.inr i)) = 0) ∧
      (∀ k : Fin n,
        let lamU_next := fun i ↦ lam (k.succ, Sum.inl i)
        let lamV_next := fun i ↦ lam (k.succ, Sum.inr i)
        let gradU : Fin m → ℝ := fun i ↦
          if hi : i ∈ S then x (k.castSucc, Sum.inl i) - d (k.castSucc, ⟨i, hi⟩) else 0
        (fun i ↦ lam (k.castSucc, Sum.inr i)) = dt • lamU_next + lamV_next ∧
        (fun i ↦ lam (k.castSucc, Sum.inl i)) =
          lamU_next + dt • (staggeredSpatialOp m dz p *ᵥ (fun i ↦ lam (k.castSucc, Sum.inr i))) -
            gradU) := by
  let J := quadMisfitObj (sensorObsMatrix (n + 1) m S) d β R
  have hgradU : ∀ k : Fin (n + 1), (fun i : Fin m ↦ partialGradX J x p (k, Sum.inl i)) =
      fun i ↦ if hi : i ∈ S then x (k, Sum.inl i) - d (k, ⟨i, hi⟩) else 0 := by
    intro k; ext i; split_ifs with hi
    · exact partialGradX_quadMisfitObj_sensor_observed (n + 1) m S d β R x p k hi
    · exact partialGradX_quadMisfitObj_sensor_unobserved (n + 1) m S d β R x p k hi
  have hgradV : ∀ k : Fin (n + 1), (fun i : Fin m ↦ partialGradX J x p (k, Sum.inr i)) = 0 :=
    fun k ↦ funext (partialGradX_quadMisfitObj_sensor_velocity (n + 1) m S d β R x p k)
  rw [isFirstOrderAdjoint_staggeredResidual_iff_twoStage]
  refine and_congr (and_congr ?_ ?_) (forall_congr' fun k ↦ ?_)
  · rw [hgradU (Fin.last n)]
    refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ by rw [h i, Pi.neg_apply]; split_ifs <;> simp⟩
    have hi := congrFun h i; dsimp only [Pi.neg_apply] at hi; rw [hi]; split_ifs <;> simp
  · rw [hgradV, neg_zero]
  · dsimp only
    change (_ ∧ (fun i ↦ lam (k.castSucc, Sum.inr i)) =
      _ - (fun i ↦ partialGradX J x p (k.castSucc, Sum.inr i))) ↔ _
    rw [hgradV k.castSucc, sub_zero]
    change ((fun i ↦ lam (k.castSucc, Sum.inl i)) =
      _ - (fun i ↦ partialGradX J x p (k.castSucc, Sum.inl i)) ∧ _) ↔ _
    rw [hgradU k.castSucc]
    exact ⟨fun ⟨hU, hV⟩ ↦ ⟨hV, by rw [hU, hV]⟩, fun ⟨hV, hU⟩ ↦ ⟨by rw [hU, hV], hV⟩⟩

/-- **Compiled-source note (Section 6.2, paragraph *Backward recursion in components*)**:
substituting (`eq:lam-v-stag`)
directly into `λ_u^k = λ_u^{k+1} + Δt L_stag λ_v^{k-1/2} - ∂J/∂u^k` differs from the exact
eliminated recursion `\eqref{eq:lam-u-stag}` by `-Δt L_stag (∂J/∂v^{k-1/2})`. -/
theorem staggeredAdjoint_subst_defect (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (lamU_next lamV_next gradU gradV : Fin m → ℝ) :
    let L := staggeredSpatialOp m dz p; let lamV := dt • lamU_next + lamV_next - gradV
    let lamU_subst := lamU_next + dt • (L *ᵥ lamV) - gradU
    let lamU_true := (1 + dt ^ 2 • L) *ᵥ lamU_next + (dt • L) *ᵥ lamV_next - gradU
    lamU_subst - lamU_true = -(dt • (L *ᵥ gradV)) := by
  intro L lamV lamU_subst lamU_true; dsimp only [lamU_subst, lamU_true, lamV]
  rw [sub_eq_add_neg (dt • lamU_next + lamV_next) gradV, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_smul, smul_add, smul_add, smul_neg, smul_smul,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← sq]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Repaired conditional equivalence: direct substitution of `\eqref{eq:lam-v-stag}` into
`λ_u^k = λ_u^{k+1} + Δt L_stag λ_v^{k-1/2} - ∂J/∂u^k` reproduces `\eqref{eq:lam-u-stag}` if and
only if `Δt L_stag (∂J/∂v^{k-1/2}) = 0` (in particular whenever `∂J/∂v^{k-1/2} = 0`). -/
theorem staggeredAdjoint_subst_eq_iff (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (lamU_next lamV_next gradU gradV : Fin m → ℝ) :
    let L := staggeredSpatialOp m dz p
    let lamV := dt • lamU_next + lamV_next - gradV
    lamU_next + dt • (L *ᵥ lamV) - gradU =
      (1 + dt ^ 2 • L) *ᵥ lamU_next + (dt • L) *ᵥ lamV_next - gradU ↔
      dt • (L *ᵥ gradV) = 0 := by
  have hdef := staggeredAdjoint_subst_defect m dt dz p lamU_next lamV_next gradU gradV
  dsimp only at hdef ⊢; rw [← sub_eq_zero, hdef, neg_eq_zero]

/-- Compiling counterexample (`m = 5`, `N = 3`, `Δt = 1/4`, `Δz = 1`, `p ≡ 1`, plucked data, smooth
velocity objective): the exact adjoint strictly differs from the substituted formula. -/
theorem staggered_subst_counterexample :
    let m : ℕ := 5; let N : ℕ := 3; let dt : ℝ := 1 / 4; let dz : ℝ := 1
    let p : Fin 6 → ℝ := fun _ ↦ 1
    let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (pluckedInitialGrid 6 2 2 5) 0
    let x := staggeredForwardTraj N m dt dz x0 p
    let J : (Fin 3 × (Fin 5 ⊕ Fin 5) → ℝ) → (Fin 6 → ℝ) → ℝ :=
      fun x' _ ↦ (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i : Fin 5, (x' (k, Sum.inr i)) ^ 2
    let lam := firstOrderAdjoint J (staggeredResidual N m dt dz x0) x p
    let lamU0 := fun i : Fin 5 ↦ lam (0, Sum.inl i); let lamV0 := fun i : Fin 5 ↦ lam (0, Sum.inr i)
    let lamU1 := fun i : Fin 5 ↦ lam (1, Sum.inl i)
    let gradU0 := fun i : Fin 5 ↦ partialGradX J x p (0, Sum.inl i)
    let lamU0_subst := lamU1 + dt • (staggeredSpatialOp m dz p *ᵥ lamV0) - gradU0
    0 < dt ∧ 0 < dz ∧ (∀ j, 0 < p j) ∧
      staggeredResidual N m dt dz x0 x p = 0 ∧
      ContDiff ℝ ⊤ (Function.uncurry J) ∧
      IsFirstOrderAdjoint J (staggeredResidual N m dt dz x0) x p lam ∧
      lamU0_subst - lamU0 =
        -(dt • (staggeredSpatialOp m dz p *ᵥ fun i ↦ partialGradX J x p (0, Sum.inr i))) ∧
      lamU0_subst ≠ lamU0 := by
  intro m N dt dz p x0 x J lam lamU0 lamV0 lamU1 gradU0 lamU0_subst
  let Hvel : Matrix (Fin 3 × Fin 5) (Fin 3 × (Fin 5 ⊕ Fin 5)) ℝ :=
    Matrix.of fun r c ↦ if c = (r.1, Sum.inr r.2) then 1 else 0
  have hmul_Hvel : ∀ y : Fin 3 × (Fin 5 ⊕ Fin 5) → ℝ, Hvel *ᵥ y = fun r ↦ y (r.1, Sum.inr r.2) := by
    intro y; ext ⟨k, i⟩; rw [Matrix.mulVec, dotProduct]; simp [Hvel, ite_mul]
  have hJ_eq : J = quadMisfitObj Hvel 0 0 (fun _ ↦ 0) := by
    ext x' _; rw [quadMisfitObj_def, hmul_Hvel, dotProduct, Fintype.sum_prod_type]; simp [J, sq]
  have hJ : ContDiff ℝ ⊤ (Function.uncurry J) := by
    rw [hJ_eq, contDiff_iff_contDiffAt]
    exact fun _ ↦ contDiffAt_quadMisfitObj Hvel 0 0 _ contDiffAt_const
  have hlam : IsFirstOrderAdjoint J (staggeredResidual N m dt dz x0) x p lam :=
    isFirstOrderAdjoint_firstOrderAdjoint (isUnit_partialJacX_staggeredResidual N m dt dz x0 x p)
  obtain ⟨hsU, hsV⟩ :=
    ((isFirstOrderAdjoint_staggeredResidual_iff_components dt dz J x0 x p lam).mp hlam).2 0
  have hdefect : lamU0_subst - lamU0 =
      -(dt • (staggeredSpatialOp m dz p *ᵥ fun i ↦ partialGradX J x p (0, Sum.inr i))) := by
    change lamU1 + dt • (staggeredSpatialOp m dz p *ᵥ lamV0) - gradU0 - lamU0 = _
    rw [show lamU0 = _ from hsU, show lamV0 = _ from hsV]
    exact staggeredAdjoint_subst_defect m dt dz p lamU1 (fun i ↦ lam (1, Sum.inr i)) gradU0
      (fun i ↦ partialGradX J x p (0, Sum.inr i))
  have hgradV : (fun i : Fin 5 ↦ partialGradX J x p (0, Sum.inr i)) = fun i ↦ x (0, Sum.inr i) := by
    ext i; rw [hJ_eq, partialGradX_quadMisfitObj, hmul_Hvel, sub_zero, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Finset.sum_eq_single 0] <;>
      [skip; (intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Hvel, hk.symm]); simp]
    rw [Finset.sum_eq_single i] <;> [simp [Hvel]; (intro j _ hj; simp [Hvel, hj.symm]); simp]
  have hgrid : ∀ i : Fin 5, pluckedInitialGrid 6 2 2 5 i =
      match i with | 0 => 1 | 1 => 2 | 2 => 3 / 2 | 3 => 1 | 4 => 1 / 2 := fun i ↦ by
    fin_cases i <;> simp only [pluckedInitialGrid_apply, pluckedInitialShape_def] <;> norm_num
  have hx0v : (fun i : Fin 5 ↦ x (0, Sum.inr i)) =
      fun i : Fin 5 ↦ match i with | 0 => 0 | 1 => -3 / 8 | 2 => 0 | 3 => 0 | 4 => 0 := by
    ext i
    rw [show x (0, Sum.inr i) = (staggeredStepMatrix m dt dz p *ᵥ x0) (Sum.inr i) from rfl,
      congrFun (staggeredStepMatrix_mulVec_inr m dt dz p x0) i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, x0, Sum.elim_inr,
      Sum.elim_inl, Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_five]
    fin_cases i <;> simp only [staggeredSpatialOp_entry, hgrid, p, dz, dt] <;> norm_num
  have hne : lamU0_subst ≠ lamU0 := fun heq ↦ by
    have h0 := congrFun (hdefect.symm.trans (sub_eq_zero.mpr heq)) 0
    rw [hgradV, hx0v] at h0
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h0
    rw [Fin.sum_univ_five] at h0; simp only [staggeredSpatialOp_entry, p, dz, dt] at h0
    norm_num at h0
  exact ⟨by norm_num, by norm_num, fun _ ↦ by norm_num,
    staggeredResidual_staggeredForwardTraj N m dt dz x0 p, hJ, hlam, hdefect, hne⟩

end StaggeredAdjoint

/-! ### 4. Parameter Derivative and Reduced Gradient -/

section ParameterGradient

/-- Parameter derivative `∂L_stag / ∂p_j = staggeredSpatialOp m dz (Pi.single j 1)` with respect to
the `j`-th half-node wave-speed squared `p_j = c²_{j+1/2}`. -/
noncomputable def staggeredSpatialOpDeriv (m : ℕ) (dz : ℝ) (j : Fin (m + 1)) :
    Matrix (Fin m) (Fin m) ℝ :=
  staggeredSpatialOp m dz (Pi.single j 1)
lemma staggeredSpatialOpDeriv_def (m : ℕ) (dz : ℝ) (j : Fin (m + 1)) :
    staggeredSpatialOpDeriv m dz j = staggeredSpatialOp m dz (Pi.single j 1) := rfl
@[simp, grind =] lemma staggeredSpatialOpDeriv_apply (m : ℕ) (dz : ℝ) (j : Fin (m + 1))
    (r c : Fin m) :
    staggeredSpatialOpDeriv m dz j r c = staggeredSpatialOp m dz (Pi.single j 1) r c := rfl

/-- Rank-1 outer-product form of `∂L_stag / ∂p_j`: `-(1 / Δz²) * (R_·j ⊗ R_·j)`. -/
theorem staggeredSpatialOpDeriv_eq_vecMulVec (m : ℕ) (dz : ℝ) (j : Fin (m + 1)) :
    staggeredSpatialOpDeriv m dz j =
      -(1 / dz ^ 2) • Matrix.vecMulVec
        (fun r ↦ Matrix.diffBidiagMatrix m r j) (fun c ↦ Matrix.diffBidiagMatrix m c j) := by
  ext r c; simp only [staggeredSpatialOpDeriv_apply, staggeredSpatialOp_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  congr 1; rw [Matrix.mul_apply, Finset.sum_eq_single j] <;>
    [simp [Matrix.mul_diagonal, Matrix.transpose_apply];
     (intro k _ hk; simp [Matrix.mul_diagonal, hk]); simp]

/-- Endpoint entry formula (`j = 0`): `∂L_stag / ∂p₀` has a single nonzero entry `-(1 / Δz²)`
at `(0, 0)`. -/
theorem staggeredSpatialOpDeriv_entry_zero {m : ℕ} (hm : 0 < m) (dz : ℝ) (r c : Fin m) :
    staggeredSpatialOpDeriv m dz 0 r c =
      if r = ⟨0, hm⟩ ∧ c = ⟨0, hm⟩ then -(1 / dz ^ 2) else 0 := by
  rw [staggeredSpatialOpDeriv_eq_vecMulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.diffBidiagMatrix_apply, Matrix.diffBidiagMatrix_apply]
  simp only [Fin.ext_iff]
  by_cases hr0 : r.1 = 0 <;> by_cases hc0 : c.1 = 0 <;> simp [hr0, hc0]

/-- Endpoint entry formula (`j = Fin.last m`): `∂L_stag / ∂p_m` has a single nonzero entry
`-(1 / Δz²)` at `(m - 1, m - 1)`. -/
theorem staggeredSpatialOpDeriv_entry_last {m : ℕ} (hm : 0 < m) (dz : ℝ) (r c : Fin m) :
    staggeredSpatialOpDeriv m dz (Fin.last m) r c =
      if r = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∧ c = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ then
        -(1 / dz ^ 2)
      else 0 := by
  rw [staggeredSpatialOpDeriv_eq_vecMulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.diffBidiagMatrix_apply, Matrix.diffBidiagMatrix_apply]
  simp only [Fin.ext_iff, Fin.val_last]
  have hr : r.1 ≠ m := by omega
  have hc : c.1 ≠ m := by omega
  by_cases hr1 : r.1 + 1 = m <;> by_cases hc1 : c.1 + 1 = m <;>
    simp [hr, hc, hr1, hc1] <;> omega

/-- Interior entry formula (`0 < j.1 < m`): `∂L_stag / ∂p_j` has `4` nonzero entries on the `2 × 2`
stencil block `{j - 1, j} × {j - 1, j}` (`-(1 / Δz²)` diagonal, `+(1 / Δz²)` off-diagonal). -/
theorem staggeredSpatialOpDeriv_entry_interior {m : ℕ} (dz : ℝ) {j : Fin (m + 1)}
    (hj0 : 0 < j.1) (hjm : j.1 < m) (r c : Fin m) :
    let jPrev : Fin m := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) hjm⟩
    let jCurr : Fin m := ⟨j.1, hjm⟩
    staggeredSpatialOpDeriv m dz j r c =
      if (r = jPrev ∧ c = jPrev) ∨ (r = jCurr ∧ c = jCurr) then -(1 / dz ^ 2)
      else if (r = jPrev ∧ c = jCurr) ∨ (r = jCurr ∧ c = jPrev) then 1 / dz ^ 2
      else 0 := by
  dsimp only; rw [staggeredSpatialOpDeriv_eq_vecMulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Matrix.diffBidiagMatrix_apply, Matrix.diffBidiagMatrix_apply]
  have hrp : (r = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) hjm⟩) ↔ (r.1 + 1 = j.1) := by
    rw [Fin.ext_iff]; dsimp; omega
  have hcp : (c = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) hjm⟩) ↔ (c.1 + 1 = j.1) := by
    rw [Fin.ext_iff]; dsimp; omega
  have hrc : (r = ⟨j.1, hjm⟩) ↔ (r.1 = j.1) := Fin.ext_iff
  have hcc : (c = ⟨j.1, hjm⟩) ↔ (c.1 = j.1) := Fin.ext_iff
  simp only [hrp, hcp, hrc, hcc]
  by_cases hr0 : r.1 = j.1 <;> by_cases hr1 : r.1 + 1 = j.1 <;>
    by_cases hc0 : c.1 = j.1 <;> by_cases hc1 : c.1 + 1 = j.1 <;> simp [hr0, hr1, hc0, hc1]

/-- Linearity expansion `L_stag(p) = ∑ j, p j • staggeredSpatialOpDeriv m dz j`. -/
theorem staggeredSpatialOp_eq_sum (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) :
    staggeredSpatialOp m dz p = ∑ j : Fin (m + 1), p j • staggeredSpatialOpDeriv m dz j := by
  ext r c; rw [staggeredSpatialOp_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, staggeredSpatialOpDeriv_eq_vecMulVec,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

private lemma hasFDerivAt_staggeredSpatialOp_mulVec (m : ℕ) (dz : ℝ) (u : Fin m → ℝ)
    (p : Fin (m + 1) → ℝ) (i : Fin m) :
    HasFDerivAt (fun p' ↦ (staggeredSpatialOp m dz p' *ᵥ u) i)
      (∑ k : Fin (m + 1), (staggeredSpatialOpDeriv m dz k *ᵥ u) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k) p := by
  let L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin (m + 1), (staggeredSpatialOpDeriv m dz k *ᵥ u) i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
  have heq : (fun p' : Fin (m + 1) → ℝ ↦ (staggeredSpatialOp m dz p' *ᵥ u) i) = L := by
    ext p'; rw [staggeredSpatialOp_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
    simp [L, Matrix.smul_mulVec, mul_comm]
  rw [heq]; exact L.hasFDerivAt

private lemma coordJacobian_staggeredStep_p_transpose_mulVec (m : ℕ) (dt dz : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin (m + 1) → ℝ) (lam : Fin m ⊕ Fin m → ℝ)
    (j : Fin (m + 1)) :
    ((coordJacobian (fun p' ↦ staggeredStep m dt dz xNext xCurr p') p)ᵀ *ᵥ lam) j =
      -dt * ((dt • (lam ∘ Sum.inl) + (lam ∘ Sum.inr)) ⬝ᵥ
        (staggeredSpatialOpDeriv m dz j *ᵥ (xCurr ∘ Sum.inl))) := by
  have hlin : ∀ (c₀ α : ℝ) (i : Fin m),
      fderiv ℝ (fun p' ↦ c₀ - α * (staggeredSpatialOp m dz p' *ᵥ (xCurr ∘ Sum.inl)) i) p
        (Pi.single j 1) = -(α * (staggeredSpatialOpDeriv m dz j *ᵥ (xCurr ∘ Sum.inl)) i) := by
    intro c₀ α i
    have hfd := (hasFDerivAt_const c₀ p).fun_sub
      ((hasFDerivAt_staggeredSpatialOp_mulVec m dz (xCurr ∘ Sum.inl) p i).const_mul α)
    rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]
  have hcol : ∀ s : Fin m ⊕ Fin m,
      coordJacobian (fun p' ↦ staggeredStep m dt dz xNext xCurr p') p s j =
        match s with
        | Sum.inl i => -(dt ^ 2 * (staggeredSpatialOpDeriv m dz j *ᵥ (xCurr ∘ Sum.inl)) i)
        | Sum.inr i => -(dt * (staggeredSpatialOpDeriv m dz j *ᵥ (xCurr ∘ Sum.inl)) i) := fun s ↦ by
    rw [coordJacobian_apply]
    cases s with
    | inl i =>
      rw [show (fun p' ↦ staggeredStep m dt dz xNext xCurr p' (Sum.inl i)) =
        fun p' ↦ (xNext (Sum.inl i) - (xCurr (Sum.inl i) + dt * xCurr (Sum.inr i))) -
          dt ^ 2 * (staggeredSpatialOp m dz p' *ᵥ (xCurr ∘ Sum.inl)) i from funext fun p' ↦ by
        have hi := congrFun (staggeredStepMatrix_mulVec_inl m dt dz p' xCurr) i
        simp only [staggeredStep_apply, hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Function.comp_apply]; ring, hlin]
    | inr i =>
      rw [show (fun p' ↦ staggeredStep m dt dz xNext xCurr p' (Sum.inr i)) =
        fun p' ↦ (xNext (Sum.inr i) - xCurr (Sum.inr i)) -
          dt * (staggeredSpatialOp m dz p' *ᵥ (xCurr ∘ Sum.inl)) i from funext fun p' ↦ by
        have hi := congrFun (staggeredStepMatrix_mulVec_inr m dt dz p' xCurr) i
        simp only [staggeredStep_apply, hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Function.comp_apply]; ring, hlin]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, hcol, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact reduced parameter gradient `\eqref{eq:grad-stag}` for the staggered leapfrog forward
trajectory: `(∇_p J)_j = ∂J/∂p_j - Δt ∑_k (Δt λ_u^{k+1} + λ_v^{k+1/2})ᵀ (∂L_stag / ∂p_j) u^k`. -/
theorem coordGrad_staggeredForwardTraj {N m : ℕ} (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ)
    (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin (m + 1) → ℝ) → ℝ) {p : Fin (m + 1) → ℝ}
    {lam : Fin N × (Fin m ⊕ Fin m) → ℝ}
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (staggeredForwardTraj N m dt dz x₀ p, p))
    (hlam : IsFirstOrderAdjoint J (staggeredResidual N m dt dz x₀)
      (staggeredForwardTraj N m dt dz x₀ p) p lam) (j : Fin (m + 1)) :
    coordGrad (fun p' ↦ J (staggeredForwardTraj N m dt dz x₀ p') p') p j =
      partialGradU J (staggeredForwardTraj N m dt dz x₀ p) p j - dt * ∑ k : Fin N,
        (dt • (fun i ↦ lam (k, Sum.inl i)) + (fun i ↦ lam (k, Sum.inr i))) ⬝ᵥ
          (staggeredSpatialOpDeriv m dz j *ᵥ
            (fun i ↦ timeMarchPrevState x₀ (staggeredForwardTraj N m dt dz x₀ p) k
              (Sum.inl i))) := by
  have hsweep := (isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep J
    (fun _ ↦ staggeredStep m dt dz) x₀ (staggeredForwardTraj N m dt dz x₀ p) p lam
    (fun k ↦ staggeredStep_uncurry_diff m dt dz p _ _)).mp hlam
  have hred := congrFun (coordGrad_reduced_timeMarchResidual J (fun _ ↦ staggeredStep m dt dz)
    x₀ (staggeredForwardTraj N m dt dz x₀) p (fun k s ↦ lam (k, s))
    (Filter.Eventually.of_forall (staggeredResidual_staggeredForwardTraj N m dt dz x₀))
    hJ (fun k ↦ staggeredStep_differentiableAt m dt dz _ _ _)
    ((differentiable_staggeredForwardTraj N m dt dz x₀).differentiableAt) hsweep) j
  rw [hred, Pi.add_apply, Finset.sum_apply]
  simp_rw [coordJacobian_staggeredStep_p_transpose_mulVec, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum, sub_eq_add_neg]
  rfl

/-- Specialization of `coordGrad_staggeredForwardTraj` to `firstOrderAdjoint`. -/
theorem coordGrad_staggeredForwardTraj_firstOrderAdjoint {N m : ℕ} (dt dz : ℝ)
    (x₀ : Fin m ⊕ Fin m → ℝ) (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin (m + 1) → ℝ) → ℝ)
    {p : Fin (m + 1) → ℝ}
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (staggeredForwardTraj N m dt dz x₀ p, p))
    (j : Fin (m + 1)) :
    let x := staggeredForwardTraj N m dt dz x₀ p
    let lam := firstOrderAdjoint J (staggeredResidual N m dt dz x₀) x p
    coordGrad (fun p' ↦ J (staggeredForwardTraj N m dt dz x₀ p') p') p j =
      partialGradU J x p j - dt * ∑ k : Fin N,
        (dt • (fun i ↦ lam (k, Sum.inl i)) + (fun i ↦ lam (k, Sum.inr i))) ⬝ᵥ
          (staggeredSpatialOpDeriv m dz j *ᵥ (fun i ↦ timeMarchPrevState x₀ x k (Sum.inl i))) :=
  coordGrad_staggeredForwardTraj dt dz x₀ J hJ
    (isFirstOrderAdjoint_firstOrderAdjoint
      (isUnit_partialJacX_staggeredResidual N m dt dz x₀ _ p)) j

end ParameterGradient

/-! ### 5. Modified Leapfrog Energy Conservation and CFL Barrier -/

section ModifiedEnergyAndCFL

/-- Modified discrete leapfrog energy
`E(u, v) = (1 / 2) (uᵀ K u - Δt uᵀ K v + vᵀ v)` with `K = -staggeredSpatialOp m dz p`. -/
noncomputable def staggeredModifiedEnergy (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  let K := -staggeredSpatialOp m dz p
  (1 / 2 : ℝ) * (z.1 ⬝ᵥ (K *ᵥ z.1) - dt * (z.1 ⬝ᵥ (K *ᵥ z.2)) + z.2 ⬝ᵥ z.2)
lemma staggeredModifiedEnergy_def (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : staggeredModifiedEnergy m dt dz p z =
      (1 / 2 : ℝ) * (z.1 ⬝ᵥ ((-staggeredSpatialOp m dz p) *ᵥ z.1) -
        dt * (z.1 ⬝ᵥ ((-staggeredSpatialOp m dz p) *ᵥ z.2)) + z.2 ⬝ᵥ z.2) := rfl
@[simp, grind =] lemma staggeredModifiedEnergy_mk (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (u v : Fin m → ℝ) : staggeredModifiedEnergy m dt dz p (u, v) =
      (1 / 2 : ℝ) * (u ⬝ᵥ ((-staggeredSpatialOp m dz p) *ᵥ u) -
        dt * (u ⬝ᵥ ((-staggeredSpatialOp m dz p) *ᵥ v)) + v ⬝ᵥ v) := rfl

private lemma isSymm_neg_staggeredSpatialOp (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ) :
    (-staggeredSpatialOp m dz p).IsSymm :=
  (isSymm_staggeredSpatialOp m dz p).neg

private lemma isSymm_dotProduct_mulVec {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (a b : n → ℝ) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

/-- Half-step velocity shift identity for `staggeredModifiedEnergy`:
setting `v_int = v + (Δt / 2) L_stag u`, the energy splits into a quadratic form in `u` plus
`(1 / 2) ‖v_int‖²`. -/
theorem staggeredModifiedEnergy_eq_halfStep (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    let K := -staggeredSpatialOp m dz p
    let vInt := z.2 + (dt / 2) • (staggeredSpatialOp m dz p *ᵥ z.1)
    staggeredModifiedEnergy m dt dz p z =
      (1 / 2 : ℝ) * (z.1 ⬝ᵥ (K *ᵥ z.1) - (dt ^ 2 / 4) * (z.1 ⬝ᵥ (K *ᵥ (K *ᵥ z.1))) +
        vInt ⬝ᵥ vInt) := by
  intro K vInt; have hK : K.IsSymm := isSymm_neg_staggeredSpatialOp m dz p
  have hvInt : vInt = z.2 - (dt / 2) • (K *ᵥ z.1) := by
    simp [vInt, K, Matrix.neg_mulVec, smul_neg, sub_eq_add_neg]
  have h1 : z.2 ⬝ᵥ (K *ᵥ z.1) = z.1 ⬝ᵥ (K *ᵥ z.2) := by
    rw [dotProduct_comm, isSymm_dotProduct_mulVec hK]
  rw [staggeredModifiedEnergy_def]
  change (1 / 2 : ℝ) * (z.1 ⬝ᵥ (K *ᵥ z.1) - dt * (z.1 ⬝ᵥ (K *ᵥ z.2)) + z.2 ⬝ᵥ z.2) = _
  rw [hvInt, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h1, isSymm_dotProduct_mulVec hK z.1 z.2, isSymm_dotProduct_mulVec hK z.1 (K *ᵥ z.1)]
  ring

/-- Exact one-step conservation of `staggeredModifiedEnergy` under `staggeredStepMatrix` for
arbitrary `p`, `dt`, `dz`, and `z`. -/
theorem staggeredModifiedEnergy_step (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    let next := staggeredStepMatrix m dt dz p *ᵥ Sum.elim z.1 z.2
    staggeredModifiedEnergy m dt dz p (next ∘ Sum.inl, next ∘ Sum.inr) =
      staggeredModifiedEnergy m dt dz p z := by
  intro next; let K := -staggeredSpatialOp m dz p
  have hK : K.IsSymm := isSymm_neg_staggeredSpatialOp m dz p
  let u₁ := next ∘ Sum.inl; let v₁ := next ∘ Sum.inr
  have hv₁ : v₁ = z.2 - dt • (K *ᵥ z.1) := by
    dsimp [v₁, next]; rw [staggeredStepMatrix_mulVec]
    ext i; simp [K, Matrix.neg_mulVec, sub_eq_add_neg]
  have hu₁ : u₁ = z.1 + dt • v₁ := by dsimp [u₁, v₁, next]; rw [staggeredStepMatrix_mulVec]; rfl
  change staggeredModifiedEnergy m dt dz p (u₁, v₁) = staggeredModifiedEnergy m dt dz p z
  rw [staggeredModifiedEnergy_mk, staggeredModifiedEnergy_def]
  have h12 : u₁ ⬝ᵥ (K *ᵥ u₁) - dt * (u₁ ⬝ᵥ (K *ᵥ v₁)) = u₁ ⬝ᵥ (K *ᵥ z.1) := by
    have hu_sub : u₁ - dt • v₁ = z.1 := by rw [hu₁]; simp
    calc u₁ ⬝ᵥ (K *ᵥ u₁) - dt * (u₁ ⬝ᵥ (K *ᵥ v₁))
        = u₁ ⬝ᵥ (K *ᵥ (u₁ - dt • v₁)) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = u₁ ⬝ᵥ (K *ᵥ z.1) := by rw [hu_sub]
  have h3 : u₁ ⬝ᵥ (K *ᵥ z.1) + v₁ ⬝ᵥ v₁ = z.1 ⬝ᵥ (K *ᵥ z.1) + v₁ ⬝ᵥ z.2 := by
    have hv_add : dt • (K *ᵥ z.1) + v₁ = z.2 := by rw [hv₁]; abel
    calc u₁ ⬝ᵥ (K *ᵥ z.1) + v₁ ⬝ᵥ v₁
        = (z.1 + dt • v₁) ⬝ᵥ (K *ᵥ z.1) + v₁ ⬝ᵥ v₁ := by rw [hu₁]
      _ = z.1 ⬝ᵥ (K *ᵥ z.1) + v₁ ⬝ᵥ (dt • (K *ᵥ z.1) + v₁) := by
          rw [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul]
          simp only [smul_eq_mul]; ring
      _ = z.1 ⬝ᵥ (K *ᵥ z.1) + v₁ ⬝ᵥ z.2 := by rw [hv_add]
  have h4 : v₁ ⬝ᵥ z.2 = z.2 ⬝ᵥ z.2 - dt * (z.1 ⬝ᵥ (K *ᵥ z.2)) := by
    rw [hv₁, sub_dotProduct, smul_dotProduct, smul_eq_mul, isSymm_dotProduct_mulVec hK z.1 z.2]
  change (1 / 2 : ℝ) * (u₁ ⬝ᵥ (K *ᵥ u₁) - dt * (u₁ ⬝ᵥ (K *ᵥ v₁)) + v₁ ⬝ᵥ v₁) =
    (1 / 2 : ℝ) * (z.1 ⬝ᵥ (K *ᵥ z.1) - dt * (z.1 ⬝ᵥ (K *ᵥ z.2)) + z.2 ⬝ᵥ z.2)
  rw [show u₁ ⬝ᵥ (K *ᵥ u₁) - dt * (u₁ ⬝ᵥ (K *ᵥ v₁)) + v₁ ⬝ᵥ v₁ =
    z.1 ⬝ᵥ (K *ᵥ z.1) - dt * (z.1 ⬝ᵥ (K *ᵥ z.2)) + z.2 ⬝ᵥ z.2 by rw [h12, h3, h4]; ring]

/-- Exact `k`-step conservation of `staggeredModifiedEnergy` along `staggeredForwardState`. -/
theorem staggeredModifiedEnergy_forwardState (m : ℕ) (dt dz : ℝ) (x₀ : Fin m ⊕ Fin m → ℝ)
    (p : Fin (m + 1) → ℝ) (k : ℕ) :
    let st := staggeredForwardState m dt dz x₀ p k
    staggeredModifiedEnergy m dt dz p (st ∘ Sum.inl, st ∘ Sum.inr) =
      staggeredModifiedEnergy m dt dz p (x₀ ∘ Sum.inl, x₀ ∘ Sum.inr) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := staggeredModifiedEnergy_step m dt dz p
      (staggeredForwardState m dt dz x₀ p k ∘ Sum.inl,
       staggeredForwardState m dt dz x₀ p k ∘ Sum.inr)
    dsimp only at hstep
    rw [show Sum.elim (staggeredForwardState m dt dz x₀ p k ∘ Sum.inl)
      (staggeredForwardState m dt dz x₀ p k ∘ Sum.inr) = staggeredForwardState m dt dz x₀ p k by
      ext s; cases s <;> rfl, ← staggeredForwardState_succ] at hstep
    exact hstep.trans ih

/-- Positive definiteness of `staggeredModifiedEnergy` under the discrete quadratic CFL
condition `Δt² uᵀ K² u < 4 uᵀ K u` for all nonzero `u`. -/
theorem staggeredModifiedEnergy_pos_of_cfl {m : ℕ} {dt dz : ℝ} {p : Fin (m + 1) → ℝ}
    (hcfl : ∀ u : Fin m → ℝ, u ≠ 0 →
      dt ^ 2 * (u ⬝ᵥ ((-staggeredSpatialOp m dz p) *ᵥ ((-staggeredSpatialOp m dz p) *ᵥ u))) <
        4 * (u ⬝ᵥ ((-staggeredSpatialOp m dz p) *ᵥ u)))
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hz : z ≠ 0) :
    0 < staggeredModifiedEnergy m dt dz p z := by
  rw [staggeredModifiedEnergy_eq_halfStep]
  set vInt := z.2 + (dt / 2) • (staggeredSpatialOp m dz p *ᵥ z.1)
  have hv_nonneg : 0 ≤ vInt ⬝ᵥ vInt := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (vInt i)
  by_cases hu : z.1 = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h2 ↦ hz (Prod.ext hu h2) : z.2 ≠ 0)
    rw [hu, show vInt = z.2 by simp [vInt, hu]]
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_self, zero_add]
    have hpos : 0 < z.2 ⬝ᵥ z.2 := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z.2 j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith
  · linarith [hcfl z.1 hu]

/-- Discrete DST-I eigenfrequency `ω_r = (c / Δz) √(λ_r(T_m))` for uniform wave speed `c`. -/
noncomputable def staggeredEigenFreq (m : ℕ) (dz c : ℝ) (r : Fin m) : ℝ :=
  (c / dz) * Real.sqrt (Matrix.poissonTridiagEig m r)
lemma staggeredEigenFreq_def (m : ℕ) (dz c : ℝ) (r : Fin m) :
    staggeredEigenFreq m dz c r = (c / dz) * Real.sqrt (Matrix.poissonTridiagEig m r) := rfl
@[simp, grind =] lemma staggeredEigenFreq_apply (m : ℕ) (dz c : ℝ) (r : Fin m) :
    staggeredEigenFreq m dz c r = (c / dz) * Real.sqrt (Matrix.poissonTridiagEig m r) := rfl

/-- Nonvanishing of `staggeredEigenFreq m dz c r` when `c ≠ 0` and `dz ≠ 0`. -/
theorem staggeredEigenFreq_ne_zero {m : ℕ} {dz c : ℝ} (hdz : dz ≠ 0) (hc : c ≠ 0) (r : Fin m) :
    staggeredEigenFreq m dz c r ≠ 0 := by
  rw [staggeredEigenFreq_apply]
  exact mul_ne_zero (div_ne_zero hc hdz) (Real.sqrt_ne_zero'.mpr (Matrix.poissonTridiagEig_pos m r))

private lemma dstOne_mulVec_neg_staggeredSpatialOp_const (m : ℕ) (dz c : ℝ) (u : Fin m → ℝ)
    (r : Fin m) :
    (Matrix.dstOneMatrix m *ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ u)) r =
      staggeredEigenFreq m dz c r ^ 2 * (Matrix.dstOneMatrix m *ᵥ u) r := by
  have hdiag : -staggeredSpatialOp m dz (fun _ ↦ c ^ 2) =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun r ↦ staggeredEigenFreq m dz c r ^ 2) *
        Matrix.dstOneMatrix m := by
    rw [staggeredSpatialOp_const, neg_smul, neg_neg,
      Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, ← smul_mul_assoc,
      ← mul_smul_comm, ← Matrix.diagonal_smul]
    rw [show (c ^ 2 • fun k ↦ (1 / dz ^ 2) * Matrix.poissonTridiagEig m k) =
      fun r ↦ staggeredEigenFreq m dz c r ^ 2 from funext fun k ↦ by
        rw [Pi.smul_apply, smul_eq_mul, staggeredEigenFreq_apply, mul_pow, div_pow,
          Real.sq_sqrt (Matrix.poissonTridiagEig_pos m k).le]; ring]
  have hmul : Matrix.dstOneMatrix m * (-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) =
      Matrix.diagonal (fun r ↦ staggeredEigenFreq m dz c r ^ 2) * Matrix.dstOneMatrix m := by
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.dstOneMatrix_mul_self, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

private lemma dstOne_dotProduct_orth (m : ℕ) (a b : Fin m → ℝ) :
    (Matrix.dstOneMatrix m *ᵥ a) ⬝ᵥ (Matrix.dstOneMatrix m *ᵥ b) = a ⬝ᵥ b := by
  rw [isSymm_dotProduct_mulVec (Matrix.isSymm_dstOneMatrix m) a (Matrix.dstOneMatrix m *ᵥ b),
    Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]

private lemma dotProduct_neg_staggeredSpatialOp_const (m : ℕ) (dz c : ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ u) =
      ∑ r : Fin m, staggeredEigenFreq m dz c r ^ 2 * ((Matrix.dstOneMatrix m *ᵥ u) r) ^ 2 ∧
    u ⬝ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ
        ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ u)) =
      ∑ r : Fin m, staggeredEigenFreq m dz c r ^ 4 * ((Matrix.dstOneMatrix m *ᵥ u) r) ^ 2 := by
  let K := -staggeredSpatialOp m dz (fun _ ↦ c ^ 2); refine ⟨?_, ?_⟩
  · rw [← dstOne_dotProduct_orth m u (K *ᵥ u), dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [dstOne_mulVec_neg_staggeredSpatialOp_const]; ring
  · rw [← isSymm_dotProduct_mulVec (isSymm_neg_staggeredSpatialOp m dz _) u (K *ᵥ u),
      ← dstOne_dotProduct_orth m (K *ᵥ u) (K *ᵥ u), dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [dstOne_mulVec_neg_staggeredSpatialOp_const]; ring

/-- Exact DST-I modal reduction of one staggered leapfrog step under uniform wave speed `c²` via the
half-step velocity shift `v^k = v^{k-1/2} + (Δt / 2) L_stag u^k`: each mode evolves by
`NumericalAnalysis.stormerVerletOscillatorStep dt (staggeredEigenFreq m dz c r)`. -/
theorem staggeredStep_const_dstOne_mode (m : ℕ) (dt dz c : ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ))
    (r : Fin m) :
    let L := staggeredSpatialOp m dz (fun _ ↦ c ^ 2); let Q := Matrix.dstOneMatrix m
    let vInt := z.2 + (dt / 2) • (L *ᵥ z.1)
    let next := staggeredStepMatrix m dt dz (fun _ ↦ c ^ 2) *ᵥ Sum.elim z.1 z.2
    let uNext := next ∘ Sum.inl; let vIntNext := (next ∘ Sum.inr) + (dt / 2) • (L *ᵥ uNext)
    ((Q *ᵥ uNext) r, (Q *ᵥ vIntNext) r) =
      NumericalAnalysis.stormerVerletOscillatorStep dt (staggeredEigenFreq m dz c r)
        ((Q *ᵥ z.1) r, (Q *ᵥ vInt) r) := by
  intro L Q vInt next uNext vIntNext
  have hQL : ∀ u : Fin m → ℝ,
      (Q *ᵥ (L *ᵥ u)) r = -staggeredEigenFreq m dz c r ^ 2 * (Q *ᵥ u) r := fun u ↦ by
    have h := congrArg Neg.neg (dstOne_mulVec_neg_staggeredSpatialOp_const m dz c u r)
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.neg_apply, neg_neg, ← neg_mul] at h
    exact h
  have hv1 : (next ∘ Sum.inr) = z.2 + dt • (L *ᵥ z.1) := by
    dsimp only [next]; rw [staggeredStepMatrix_mulVec]; rfl
  have hu1 : uNext = z.1 + dt • (next ∘ Sum.inr) := by
    dsimp only [uNext, next]; rw [staggeredStepMatrix_mulVec]; rfl
  have hQ_v1 : (Q *ᵥ (next ∘ Sum.inr)) r =
      (Q *ᵥ vInt) r - (dt / 2) * staggeredEigenFreq m dz c r ^ 2 * (Q *ᵥ z.1) r := by
    dsimp only [vInt]; rw [hv1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hQL]; ring
  have hQ_u1 : (Q *ᵥ uNext) r = (Q *ᵥ z.1) r + dt * (Q *ᵥ (next ∘ Sum.inr)) r := by
    rw [hu1, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  have hQ_vInt1 : (Q *ᵥ vIntNext) r =
      (Q *ᵥ (next ∘ Sum.inr)) r - (dt / 2) * staggeredEigenFreq m dz c r ^ 2 * (Q *ᵥ uNext) r := by
    dsimp only [vIntNext]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hQL]; ring
  rw [NumericalAnalysis.stormerVerletOscillatorStep_eq_kickDriftKick]
  ext <;> dsimp only <;> [rw [hQ_u1, hQ_v1]; rw [hQ_vInt1, hQ_u1, hQ_v1]]

/-- Modal energy decomposition at uniform speed `c²`: `staggeredModifiedEnergy` equals the sum of
`NumericalAnalysis.stormerVerletModifiedEnergy` across all `m` DST-I modes. -/
theorem staggeredModifiedEnergy_const_eq_sum_stormerVerlet (m : ℕ) (dt dz c : ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    let L := staggeredSpatialOp m dz (fun _ ↦ c ^ 2)
    let Q := Matrix.dstOneMatrix m
    let vInt := z.2 + (dt / 2) • (L *ᵥ z.1)
    staggeredModifiedEnergy m dt dz (fun _ ↦ c ^ 2) z =
      ∑ r : Fin m, NumericalAnalysis.stormerVerletModifiedEnergy dt (staggeredEigenFreq m dz c r)
        ((Q *ᵥ z.1) r, (Q *ᵥ vInt) r) := by
  intro L Q vInt
  obtain ⟨hK1, hK2⟩ := dotProduct_neg_staggeredSpatialOp_const m dz c z.1
  have hV : vInt ⬝ᵥ vInt = ∑ r : Fin m, ((Q *ᵥ vInt) r) ^ 2 := by
    rw [← dstOne_dotProduct_orth m vInt vInt, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [staggeredModifiedEnergy_eq_halfStep]
  change (1 / 2 : ℝ) * (z.1 ⬝ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ z.1) -
    (dt ^ 2 / 4) * (z.1 ⬝ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ
      ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ z.1))) + vInt ⬝ᵥ vInt) = _
  rw [hK1, hK2, hV, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [NumericalAnalysis.stormerVerletModifiedEnergy_mk]; ring

/-- Uniform-speed eigenmode CFL sufficiency: when `c ≠ 0`, `dz ≠ 0`, and
`∀ r, |dt * staggeredEigenFreq m dz c r| < 2`, the discrete quadratic CFL condition
`dt² uᵀ K² u < 4 uᵀ K u` holds for every nonzero `u`. -/
theorem staggeredCfl_of_const_eigenFreq {m : ℕ} {dt dz c : ℝ} (hdz : dz ≠ 0) (hc : c ≠ 0)
    (hcfl : ∀ r : Fin m, |dt * staggeredEigenFreq m dz c r| < 2) :
    ∀ u : Fin m → ℝ, u ≠ 0 →
      dt ^ 2 * (u ⬝ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ
          ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ u))) <
        4 * (u ⬝ᵥ ((-staggeredSpatialOp m dz (fun _ ↦ c ^ 2)) *ᵥ u)) := by
  let Q := Matrix.dstOneMatrix m
  intro u hu
  have hQu_ne : Q *ᵥ u ≠ 0 := fun h0 ↦ hu <| by
    calc u = (Q * Q) *ᵥ u := by rw [Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]
      _ = Q *ᵥ (Q *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hQu_ne
  obtain ⟨hK1, hK2⟩ := dotProduct_neg_staggeredSpatialOp_const m dz c u
  rw [hK1, hK2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · have hsq : (dt * staggeredEigenFreq m dz c r) ^ 2 < 2 ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (hcfl r) (abs_nonneg _) two_ne_zero
    calc dt ^ 2 * (staggeredEigenFreq m dz c r ^ 4 * ((Q *ᵥ u) r) ^ 2)
        = (dt * staggeredEigenFreq m dz c r) ^ 2 *
            (staggeredEigenFreq m dz c r ^ 2 * ((Q *ᵥ u) r) ^ 2) := by ring
      _ ≤ 4 * (staggeredEigenFreq m dz c r ^ 2 * ((Q *ᵥ u) r) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsq : (dt * staggeredEigenFreq m dz c r₀) ^ 2 < 2 ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (hcfl r₀) (abs_nonneg _) two_ne_zero
    have hpos : 0 < staggeredEigenFreq m dz c r₀ ^ 2 * ((Q *ᵥ u) r₀) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (staggeredEigenFreq_ne_zero hdz hc r₀)) (sq_pos_of_ne_zero hr₀)
    calc dt ^ 2 * (staggeredEigenFreq m dz c r₀ ^ 4 * ((Q *ᵥ u) r₀) ^ 2)
        = (dt * staggeredEigenFreq m dz c r₀) ^ 2 *
            (staggeredEigenFreq m dz c r₀ ^ 2 * ((Q *ᵥ u) r₀) ^ 2) := by ring
      _ < 4 * (staggeredEigenFreq m dz c r₀ ^ 2 * ((Q *ᵥ u) r₀) ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith) hpos

/-- Uniform modal orbit boundedness of `staggeredForwardState` under the uniform-speed eigenmode
CFL condition `∀ r, |dt * staggeredEigenFreq m dz c r| < 2`. -/
theorem staggeredForwardState_const_mode_bounded {m : ℕ} {dt dz c : ℝ} (hdz : dz ≠ 0) (hc : c ≠ 0)
    (hcfl : ∀ r : Fin m, |dt * staggeredEigenFreq m dz c r| < 2)
    (x₀ : Fin m ⊕ Fin m → ℝ) (r : Fin m) (k : ℕ) :
    let L := staggeredSpatialOp m dz (fun _ ↦ c ^ 2); let Q := Matrix.dstOneMatrix m
    let freq := staggeredEigenFreq m dz c r
    let vInt0 := (x₀ ∘ Sum.inr) + (dt / 2) • (L *ᵥ (x₀ ∘ Sum.inl))
    let st := staggeredForwardState m dt dz x₀ (fun _ ↦ c ^ 2) k
    let vIntk := (st ∘ Sum.inr) + (dt / 2) • (L *ᵥ (st ∘ Sum.inl))
    ((Q *ᵥ (st ∘ Sum.inl)) r) ^ 2 ≤
        2 * NumericalAnalysis.stormerVerletModifiedEnergy dt freq
            ((Q *ᵥ (x₀ ∘ Sum.inl)) r, (Q *ᵥ vInt0) r) /
          (freq ^ 2 * (1 - (dt * freq / 2) ^ 2)) ∧
      ((Q *ᵥ vIntk) r) ^ 2 ≤
        2 * NumericalAnalysis.stormerVerletModifiedEnergy dt freq
            ((Q *ᵥ (x₀ ∘ Sum.inl)) r, (Q *ᵥ vInt0) r) := by
  intro L Q freq vInt0 st vIntk
  have hiter : ∀ n : ℕ,
      let sn := staggeredForwardState m dt dz x₀ (fun _ ↦ c ^ 2) n
      let vn := (sn ∘ Sum.inr) + (dt / 2) • (L *ᵥ (sn ∘ Sum.inl))
      ((Q *ᵥ (sn ∘ Sum.inl)) r, (Q *ᵥ vn) r) =
        (NumericalAnalysis.stormerVerletOscillatorStep dt freq)^[n]
          ((Q *ᵥ (x₀ ∘ Sum.inl)) r, (Q *ᵥ vInt0) r) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      let sn := staggeredForwardState m dt dz x₀ (fun _ ↦ c ^ 2) n
      have hm := staggeredStep_const_dstOne_mode m dt dz c (sn ∘ Sum.inl, sn ∘ Sum.inr) r
      dsimp only at hm
      rwa [show Sum.elim (sn ∘ Sum.inl) (sn ∘ Sum.inr) = sn by ext s; cases s <;> rfl] at hm
  have hb := NumericalAnalysis.stormerVerletOscillatorStep_iterate_bounded
    (staggeredEigenFreq_ne_zero hdz hc r) (hcfl r) ((Q *ᵥ (x₀ ∘ Sum.inl)) r, (Q *ᵥ vInt0) r) k
  rw [← hiter k] at hb; exact hb

end ModifiedEnergyAndCFL

/-! ### 6. Concrete `m = 5`, `N = 3` Worked Example Witness -/

section Witness

private lemma staggered_fin6_cfl_bound (u : Fin 5 → ℝ) (hu : u ≠ 0) :
    let p : Fin 6 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    let K := -staggeredSpatialOp 5 1 p
    (1 / 4 : ℝ) ^ 2 * (u ⬝ᵥ (K *ᵥ (K *ᵥ u))) < 4 * (u ⬝ᵥ (K *ᵥ u)) := by
  intro p K
  let w : Fin 6 → ℝ := (Matrix.diffBidiagMatrix 5)ᵀ *ᵥ u
  have hw_ne : w ≠ 0 := fun h0 ↦ hu <| Matrix.diffBidiagMatrix_transpose_mulVec_injective 5 <| by
    simpa [w] using h0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
  have hKw : K *ᵥ u = Matrix.diffBidiagMatrix 5 *ᵥ (fun j ↦ p j * w j) := by
    have hK_eq : K =
        Matrix.diffBidiagMatrix 5 * Matrix.diagonal p * (Matrix.diffBidiagMatrix 5)ᵀ := by
      simp [K, staggeredSpatialOp_def]
    rw [hK_eq, ← Matrix.mulVec_mulVec u, ← Matrix.mulVec_mulVec w]
    congr 1; ext j; simp [w, Matrix.mulVec_diagonal]
  have huKu : u ⬝ᵥ (K *ᵥ u) = ∑ j : Fin 6, p j * (w j) ^ 2 := by
    rw [hKw, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change w ⬝ᵥ (fun j ↦ p j * w j) = _
    rw [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hKu_pos : 0 < u ⬝ᵥ (K *ᵥ u) := by
    rw [huKu]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (by dsimp [p]; positivity) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (by dsimp [p]; positivity) (sq_pos_of_ne_zero hj₀)⟩
  have hsq_le : u ⬝ᵥ (K *ᵥ (K *ᵥ u)) ≤ 24 * (u ⬝ᵥ (K *ᵥ u)) := by
    rw [huKu, ← isSymm_dotProduct_mulVec (isSymm_neg_staggeredSpatialOp 5 1 p) u (K *ᵥ u), hKw,
      dotProduct, Fin.sum_univ_five, Fin.sum_univ_six]
    simp only [diffBidiagMatrix_mulVec_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, p]
    norm_num
    nlinarith [sq_nonneg (w 0 + 2 * w 1), sq_nonneg (2 * w 1 + 3 * w 2),
      sq_nonneg (3 * w 2 + 4 * w 3), sq_nonneg (4 * w 3 + 5 * w 4), sq_nonneg (5 * w 4 + 6 * w 5),
      sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3), sq_nonneg (w 4),
      sq_nonneg (w 5)]
  nlinarith

/-- Concrete `m = 5`, `N = 3` witness (`p = ![1, 2, 3, 4, 5, 6]`, `pluckedInitialGrid`,
`quadMisfitObj`, `firstDiffSmoothness`) verifying residual satisfaction, invertibility, substep
non-commutativity, `\eqref{eq:grad-stag}`, and modified leapfrog energy conservation/positivity. -/
theorem exists_staggeredWitness_fin5_fin3 :
    let m : ℕ := 5; let N : ℕ := 3; let dt : ℝ := 1 / 4; let dz : ℝ := 1
    let p : Fin 6 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    let u0 := pluckedInitialGrid 6 2 2 5; let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim u0 0
    let S : Finset (Fin 5) := {1, 3}; let d : Fin 3 × {i : Fin 5 // i ∈ S} → ℝ := fun _ ↦ 0
    let R : (Fin 6 → ℝ) → ℝ := firstDiffSmoothness 1
    let J := quadMisfitObj (sensorObsMatrix N m S) d 2 R
    let x := staggeredForwardTraj N m dt dz x0 p
    let lam := firstOrderAdjoint J (staggeredResidual N m dt dz x0) x p
    staggeredResidual N m dt dz x0 x p = 0 ∧
      IsUnit (partialJacX (staggeredResidual N m dt dz x0) x p) ∧
      staggeredVelStepMatrix m dt dz p * staggeredDispStepMatrix m dt ≠
        staggeredDispStepMatrix m dt * staggeredVelStepMatrix m dt dz p ∧
      (∀ j : Fin 6, coordGrad (fun p' ↦ J (staggeredForwardTraj N m dt dz x0 p') p') p j =
        partialGradU J x p j - dt * ∑ k : Fin 3,
          (dt • (fun i ↦ lam (k, Sum.inl i)) + (fun i ↦ lam (k, Sum.inr i))) ⬝ᵥ
            (staggeredSpatialOpDeriv m dz j *ᵥ (fun i ↦ timeMarchPrevState x0 x k (Sum.inl i)))) ∧
      (∀ k : ℕ, let st := staggeredForwardState m dt dz x0 p k
        staggeredModifiedEnergy m dt dz p (st ∘ Sum.inl, st ∘ Sum.inr) =
          staggeredModifiedEnergy m dt dz p (u0, 0)) ∧
      0 < staggeredModifiedEnergy m dt dz p (u0, 0) := by
  intro m N dt dz p u0 x0 S d R J x lam
  have hp_pos : ∀ j : Fin 6, 0 < p j := fun j ↦ by dsimp [p]; positivity
  have hx0_ne : (u0, (0 : Fin 5 → ℝ)) ≠ 0 := fun h0 ↦
    (pluckedInitialGrid_pos (L := 6) (L₁ := 2) (h := 2) (by norm_num) (by norm_num)
      (by norm_num) 5 0).ne' (congrFun (congrArg Prod.fst h0) 0)
  have hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (x, p) :=
    differentiableAt_quadMisfitObj (sensorObsMatrix N m S) d 2 R
      ((differentiable_firstDiffSmoothness 1).differentiableAt)
  refine ⟨staggeredResidual_staggeredForwardTraj N m dt dz x0 p,
    isUnit_partialJacX_staggeredResidual N m dt dz x0 x p,
    staggeredVelStepMatrix_mul_staggeredDispStepMatrix_ne_of_pos (by norm_num) (by norm_num)
      (by norm_num) hp_pos,
    fun j ↦ coordGrad_staggeredForwardTraj_firstOrderAdjoint dt dz x0 J hJ_diff j,
    fun k ↦ by simpa [x0] using staggeredModifiedEnergy_forwardState m dt dz x0 p k,
    staggeredModifiedEnergy_pos_of_cfl staggered_fin6_cfl_bound hx0_ne⟩

end Witness


end DiscreteAdjoint

end Papers.arxiv_2610_04789
