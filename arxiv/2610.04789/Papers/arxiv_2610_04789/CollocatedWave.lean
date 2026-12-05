

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Solmaz Kia (https://arxiv.org/abs/2610.04789v1); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2610_04789/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.TimeIntegration.FilteredTrigonometric
public import Papers.arxiv_2610_04789.BackwardRecursion
public import Papers.arxiv_2610_04789.ProblemFormulation
import Mathlib.Analysis.Calculus.FDeriv.Pi
/-!
# Collocated Discretization of the 1D Wave Equation and Its Adjoint
Formalization of Section 6.1 (`sec:collocated`) and the forward-Euler
modal amplification remark of Section 6.3 (`sec:numerical-demonstration`) in Solmaz Kia, *From
Inverse
Problems to Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
Optimization* (`arXiv:2610.04789v1`, `Tutorial.tex`).
## Main declarations

* `DiscreteAdjoint.collocatedExtendedSpeed`, `DiscreteAdjoint.collocatedFaceCoeff`,
  `DiscreteAdjoint.collocatedSpatialOp`: extended squared wave-speed profile, face averages, and
  symmetric negative-definite spatial operator `L(c²) = -(1 / Δz²) R D Rᵀ`.
* `DiscreteAdjoint.collocatedSpatialOp_stencil_eq`,
  `DiscreteAdjoint.collocatedSpatialOp_mulVec_eq_stencil`,
  `DiscreteAdjoint.collocatedSpatialOp_entry`, `DiscreteAdjoint.collocatedSpatialOp_five`,
  `DiscreteAdjoint.isSymm_collocatedSpatialOp`, `DiscreteAdjoint.posDef_neg_collocatedSpatialOp`,
  `DiscreteAdjoint.collocatedSpatialOp_const`: boundary-coupled stencil, tridiagonal entries,
  `m = 5` concrete matrix, symmetry, negative definiteness, and constant-speed reduction.
* `DiscreteAdjoint.collocatedStepMatrix`, `DiscreteAdjoint.collocatedStep`,
  `DiscreteAdjoint.collocatedResidual`, `DiscreteAdjoint.collocatedForwardTraj`: forward-Euler
  step matrix `A(p)`, space-time residual `F(x, p) = 0`, unconditionally invertible state Jacobian,
  `ContDiff ℝ ⊤` / `Differentiable` forward trajectory, and uniqueness.
* `DiscreteAdjoint.collocatedAdjointSweep`,
  `DiscreteAdjoint.firstOrderAdjoint_collocatedResidual_eq_sweep`,
  `DiscreteAdjoint.isFirstOrderAdjoint_collocatedResidual_iff_components`,
  `DiscreteAdjoint.collocatedAdjointSweep_quadMisfitObj_last`: backward adjoint recursion in
  displacement/velocity components and terminal sensor-misfit specialization.
* `DiscreteAdjoint.collocatedSpatialOpDeriv`, `DiscreteAdjoint.collocatedSpatialOp_eq_add_sum`,
  `DiscreteAdjoint.coordGrad_reduced_collocated_of_adjoint`,
  `DiscreteAdjoint.coordGrad_reduced_collocated`: parameter derivative `∂L(c²)/∂p_j`, affine
  decomposition, and zero-lag cross-correlation reduced gradient formula.
* `DiscreteAdjoint.collocatedModalFreq`,
  `DiscreteAdjoint.collocatedStepMatrix_const_mulVec_discreteSineMode`,
  `DiscreteAdjoint.harmonicEnergy_collocated_forwardEuler_strict_growth`: discrete sine-mode
  reduction to `forwardEulerOscillatorStep` and `(1 + (Δt ω)²)^N` energy growth.
* `DiscreteAdjoint.exists_collocatedWave_fin3_fin5_witness`: concrete `m = 5`, `N = 3` witness.

## Source correspondence

Corresponds to `Tutorial.tex`:
* Section 6.1 (`sec:collocated`): `eq:L-stencil`,
  `eq:L-collocated`, `eq:A-collocated`, `eq:F-collocated`,
  `eq:adjoint-collocated`, and `eq:grad-collocated`.
* Section 6.3 (`sec:numerical-demonstration`): forward-Euler modal amplification `√(1 + ω² Δt²)
  > 1`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open AdjointSensitivity Filter Set Topology
open scoped Matrix

/-! ### 1. Collocated Spatial Operator and Boundary-Coupled Stencil -/

section CollocatedSpatialOp

private lemma fin_cons_snoc_apply {m : ℕ} (a b : ℝ) (v : Fin m → ℝ) (k : Fin (m + 2)) :
    (Fin.cons a (Fin.snoc v b) : Fin (m + 2) → ℝ) k =
      if h0 : k.1 = 0 then a else if hm : k.1 = m + 1 then b else v ⟨k.1 - 1, by omega⟩ := by
  refine Fin.cases (by simp) (fun r ↦ ?_) k
  rw [Fin.cons_succ]; refine Fin.lastCases (by simp) (fun i ↦ ?_) r; simp [i.isLt.ne]

/-- Extended squared wave-speed profile `[c₀², p₀, ..., p_{m-1}, c_{m+1}²]` on `Fin (m + 2)`
combining prescribed boundary speeds `c0Sq`, `cm1Sq` with interior parameter vector `p`. -/
def collocatedExtendedSpeed {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons c0Sq (Fin.snoc p cm1Sq)

lemma collocatedExtendedSpeed_def {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedExtendedSpeed c0Sq cm1Sq p = Fin.cons c0Sq (Fin.snoc p cm1Sq) := rfl

@[simp, grind =] lemma collocatedExtendedSpeed_apply {m : ℕ} (c0Sq cm1Sq : ℝ)
    (p : Fin m → ℝ) (k : Fin (m + 2)) :
    collocatedExtendedSpeed c0Sq cm1Sq p k =
      (Fin.cons c0Sq (Fin.snoc p cm1Sq) : Fin (m + 2) → ℝ) k := rfl

lemma collocatedExtendedSpeed_zero {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedExtendedSpeed c0Sq cm1Sq p 0 = c0Sq := rfl

lemma collocatedExtendedSpeed_succ_castSucc {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (i : Fin m) : collocatedExtendedSpeed c0Sq cm1Sq p i.castSucc.succ = p i := by
  rw [collocatedExtendedSpeed_apply, fin_cons_snoc_apply]; simp [i.isLt.ne]

lemma collocatedExtendedSpeed_last {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedExtendedSpeed c0Sq cm1Sq p (Fin.last (m + 1)) = cm1Sq := by
  rw [collocatedExtendedSpeed_apply, fin_cons_snoc_apply]; simp

lemma collocatedExtendedSpeed_const (m : ℕ) (cSq : ℝ) :
    collocatedExtendedSpeed (m := m) cSq cSq (fun _ ↦ cSq) = fun _ ↦ cSq := by
  ext k; rw [collocatedExtendedSpeed_apply, fin_cons_snoc_apply]; split_ifs <;> rfl

lemma collocatedExtendedSpeed_pos {m : ℕ} {c0Sq cm1Sq : ℝ} {p : Fin m → ℝ}
    (hc0 : 0 < c0Sq) (hcm1 : 0 < cm1Sq) (hp : ∀ i, 0 < p i) (k : Fin (m + 2)) :
    0 < collocatedExtendedSpeed c0Sq cm1Sq p k := by
  rw [collocatedExtendedSpeed_apply, fin_cons_snoc_apply]
  split_ifs; exacts [hc0, hcm1, hp _]

private lemma collocatedExtendedSpeed_single {m : ℕ} (j : Fin m) (k : Fin (m + 2)) :
    collocatedExtendedSpeed 0 0 (Pi.single j 1) k = if k.1 = j.1 + 1 then 1 else 0 := by
  rw [collocatedExtendedSpeed_apply, fin_cons_snoc_apply]
  by_cases h0 : k.1 = 0
  · simp [h0]
  · by_cases hm : k.1 = m + 1
    · simp [hm, j.isLt.ne.symm]
    · simp [h0, hm, Pi.single_apply, show (⟨k.1 - 1, by omega⟩ : Fin m) = j ↔ k.1 = j.1 + 1 by
        simp [Fin.ext_iff]; omega]

/-- Arithmetic face-averaged squared wave speed `(c²_{j} + c²_{j+1}) / 2` on the `m + 1` cell
interfaces `j : Fin (m + 1)`. -/
noncomputable def collocatedFaceCoeff {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    Fin (m + 1) → ℝ :=
  fun j ↦ (collocatedExtendedSpeed c0Sq cm1Sq p j.castSucc +
    collocatedExtendedSpeed c0Sq cm1Sq p j.succ) / 2

lemma collocatedFaceCoeff_def {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedFaceCoeff c0Sq cm1Sq p = fun j ↦ (collocatedExtendedSpeed c0Sq cm1Sq p j.castSucc +
      collocatedExtendedSpeed c0Sq cm1Sq p j.succ) / 2 := rfl

@[simp, grind =] lemma collocatedFaceCoeff_apply {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (j : Fin (m + 1)) :
    collocatedFaceCoeff c0Sq cm1Sq p j = (collocatedExtendedSpeed c0Sq cm1Sq p j.castSucc +
      collocatedExtendedSpeed c0Sq cm1Sq p j.succ) / 2 := rfl

lemma collocatedFaceCoeff_const (m : ℕ) (cSq : ℝ) :
    collocatedFaceCoeff (m := m) cSq cSq (fun _ ↦ cSq) = fun _ ↦ cSq := by
  ext j; rw [collocatedFaceCoeff_apply, collocatedExtendedSpeed_const]; ring

lemma collocatedFaceCoeff_pos {m : ℕ} {c0Sq cm1Sq : ℝ} {p : Fin m → ℝ}
    (hc0 : 0 < c0Sq) (hcm1 : 0 < cm1Sq) (hp : ∀ i, 0 < p i) (j : Fin (m + 1)) :
    0 < collocatedFaceCoeff c0Sq cm1Sq p j := by
  rw [collocatedFaceCoeff_apply]
  linarith [collocatedExtendedSpeed_pos hc0 hcm1 hp j.castSucc,
    collocatedExtendedSpeed_pos hc0 hcm1 hp j.succ]

private lemma collocatedExtendedSpeed_eq_add_sum {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedExtendedSpeed c0Sq cm1Sq p = collocatedExtendedSpeed c0Sq cm1Sq 0 +
      ∑ j : Fin m, p j • collocatedExtendedSpeed 0 0 (Pi.single j 1) := by
  ext k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    collocatedExtendedSpeed_single]
  rw [collocatedExtendedSpeed_apply, collocatedExtendedSpeed_apply,
    fin_cons_snoc_apply, fin_cons_snoc_apply]
  by_cases h0 : k.1 = 0
  · simp [h0]
  · by_cases hm : k.1 = m + 1
    · simp [hm, fun x : Fin m ↦ x.isLt.ne.symm]
    · simp only [h0, hm, ↓reduceDIte, Pi.zero_apply, zero_add, show ∀ j : Fin m,
        k.1 = j.1 + 1 ↔ j = ⟨k.1 - 1, by omega⟩ from fun j ↦ by simp [Fin.ext_iff]; omega,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma collocatedFaceCoeff_eq_add_sum {m : ℕ} (c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedFaceCoeff c0Sq cm1Sq p = collocatedFaceCoeff c0Sq cm1Sq 0 +
      ∑ j : Fin m, p j • collocatedFaceCoeff 0 0 (Pi.single j 1) := by
  ext r; rw [collocatedFaceCoeff_apply, collocatedExtendedSpeed_eq_add_sum c0Sq cm1Sq p]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, collocatedFaceCoeff_apply]
  rw [show (∑ x : Fin m, p x * ((collocatedExtendedSpeed 0 0 (Pi.single x 1) r.castSucc +
      collocatedExtendedSpeed 0 0 (Pi.single x 1) r.succ) / 2)) =
      (∑ x : Fin m, p x * collocatedExtendedSpeed 0 0 (Pi.single x 1) r.castSucc +
        ∑ x : Fin m, p x * collocatedExtendedSpeed 0 0 (Pi.single x 1) r.succ) / 2 by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

/-- Collocated second-order divergence-form spatial operator
`L(c²) = -(1 / Δz²) R_m diag(a) R_mᵀ` on `m` interior nodes with spacing `dz`, prescribed
boundary squared wave speeds `c0Sq`, `cm1Sq`, and interior squared wave speeds `p`. -/
noncomputable def collocatedSpatialOp (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -(1 / dz ^ 2) • (Matrix.diffBidiagMatrix m *
    Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq p) * (Matrix.diffBidiagMatrix m)ᵀ)

lemma collocatedSpatialOp_def (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedSpatialOp m dz c0Sq cm1Sq p = -(1 / dz ^ 2) • (Matrix.diffBidiagMatrix m *
      Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq p) * (Matrix.diffBidiagMatrix m)ᵀ) := rfl

@[simp, grind =] lemma collocatedSpatialOp_apply (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (i j : Fin m) :
    collocatedSpatialOp m dz c0Sq cm1Sq p i j = -(1 / dz ^ 2) * (Matrix.diffBidiagMatrix m *
      Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq p) * (Matrix.diffBidiagMatrix m)ᵀ) i j := rfl

/-- Symmetry of the collocated spatial operator `L(c²)`. -/
theorem isSymm_collocatedSpatialOp (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    (collocatedSpatialOp m dz c0Sq cm1Sq p).IsSymm := by
  rw [collocatedSpatialOp_def]
  exact (Matrix.isSymm_diffBidiag_mul_diagonal_mul_transpose m
    (collocatedFaceCoeff c0Sq cm1Sq p)).smul _

/-- `-L(c²)` is symmetric positive definite whenever `dz ≠ 0` and all node squared speeds are
strictly positive. -/
theorem posDef_neg_collocatedSpatialOp (m : ℕ) {dz c0Sq cm1Sq : ℝ} {p : Fin m → ℝ}
    (hdz : dz ≠ 0) (hc0 : 0 < c0Sq) (hcm1 : 0 < cm1Sq) (hp : ∀ j, 0 < p j) :
    (-collocatedSpatialOp m dz c0Sq cm1Sq p).PosDef := by
  rw [show -collocatedSpatialOp m dz c0Sq cm1Sq p = (1 / dz ^ 2) • (Matrix.diffBidiagMatrix m *
    Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq p) * (Matrix.diffBidiagMatrix m)ᵀ) by
    rw [collocatedSpatialOp_def, neg_smul, neg_neg]]
  exact (Matrix.posDef_diffBidiag_mul_diagonal_mul_transpose m
    (collocatedFaceCoeff_pos hc0 hcm1 hp)).smul (by positivity)

/-- Constant-speed reduction: when `c0Sq = cm1Sq = c²` and `p ≡ c²`, the collocated spatial
operator reduces to `-c² • dirichletLaplacian1D m dz`. -/
theorem collocatedSpatialOp_const (m : ℕ) (dz c : ℝ) :
    collocatedSpatialOp m dz (c ^ 2) (c ^ 2) (fun _ ↦ c ^ 2) =
      -(c ^ 2) • Matrix.dirichletLaplacian1D m dz := by
  rw [collocatedSpatialOp_def, collocatedFaceCoeff_const, Matrix.dirichletLaplacian1D_def]
  have hdiag : Matrix.diagonal (fun _ : Fin (m + 1) ↦ c ^ 2) = (c ^ 2) • 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.diffBidiagMatrix_mul_transpose, smul_smul, smul_smul]; congr 1; ring

private lemma diffBidiagMatrix_apply_eq_ite_sub (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    Matrix.diffBidiagMatrix m i j =
      (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) := by
  rw [Matrix.diffBidiagMatrix_apply]
  have hne : i.castSucc ≠ i.succ := fun h ↦ by
    have hv := congrArg Fin.val h; simp [Fin.val_castSucc] at hv
  by_cases h1 : j = i.castSucc
  · subst h1; simp [hne]
  · by_cases h2 : j = i.succ
    · subst h2; simp [h1]
    · simp [show i.1 ≠ j.1 from fun h ↦ h1 (Fin.ext h.symm),
        show i.1 + 1 ≠ j.1 from fun h ↦ h2 (Fin.ext (by simp [Fin.val_succ, h])), h1, h2]

private lemma diffBidiagMatrix_mulVec_apply (m : ℕ) (w : Fin (m + 1) → ℝ) (i : Fin m) :
    (Matrix.diffBidiagMatrix m *ᵥ w) i = w i.castSucc - w i.succ := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [show ∀ j : Fin (m + 1), Matrix.diffBidiagMatrix m i j * w j =
      (if j = i.castSucc then w j else 0) - (if j = i.succ then w j else 0) from fun j ↦ by
    rw [diffBidiagMatrix_apply_eq_ite_sub]; split_ifs <;> ring, Finset.sum_sub_distrib]; simp

private lemma diffBidiagMatrix_transpose_mulVec_apply (m : ℕ) (u : Fin m → ℝ) (j : Fin (m + 1)) :
    ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j =
      (Fin.cons 0 (Fin.snoc u 0) : Fin (m + 2) → ℝ) j.succ -
        (Fin.cons 0 (Fin.snoc u 0) : Fin (m + 2) → ℝ) j.castSucc := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ i : Fin m, (Matrix.diffBidiagMatrix m)ᵀ j i * u i =
      (if i.castSucc = j then u i else 0) - (if i.succ = j then u i else 0) := fun i ↦ by
    rw [Matrix.transpose_apply, diffBidiagMatrix_apply_eq_ite_sub]
    have hne : i.castSucc ≠ i.succ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [Fin.val_castSucc] at hv
    by_cases h1 : i.castSucc = j
    · subst h1; simp [hne, hne.symm]
    · by_cases h2 : i.succ = j
      · subst h2; simp [hne, hne.symm]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp_rw [hpt, Finset.sum_sub_distrib, fin_cons_snoc_apply]
  have hleft : (∑ i : Fin m, if i.castSucc = j then u i else 0) = if h0 : j.succ.1 = 0 then 0
      else if hm : j.succ.1 = m + 1 then 0 else u ⟨j.succ.1 - 1, by omega⟩ := by
    by_cases hj : j.1 < m
    · simp only [↓reduceDIte, show j.succ.1 ≠ m + 1 by simp; omega]
      rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp
      · intro i _ hi; simp [show i.castSucc ≠ j from fun h ↦ hi (Fin.ext (by
          have := congrArg Fin.val h; simpa [Fin.val_castSucc] using this))]
      · simp
    · simp only [↓reduceDIte, show j.succ.1 = m + 1 by simp; omega]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.castSucc ≠ j from fun h ↦ by
        have hv := congrArg Fin.val h; simp [Fin.val_castSucc] at hv; omega]
  have hright : (∑ i : Fin m, if i.succ = j then u i else 0) = if h0 : j.castSucc.1 = 0 then 0
      else if hm : j.castSucc.1 = m + 1 then 0 else u ⟨j.castSucc.1 - 1, by omega⟩ := by
    by_cases hj : 0 < j.1
    · simp only [show j.castSucc.1 ≠ 0 by simp only [Fin.val_castSucc]; omega, ↓reduceDIte,
        show j.castSucc.1 ≠ m + 1 by simp only [Fin.val_castSucc]; omega]
      rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · simp [Fin.ext_iff, Fin.val_castSucc]; omega
      · intro i _ hi; simp [show i.succ ≠ j from fun h ↦ hi (Fin.ext (by
          have := congrArg Fin.val h; simp only [Fin.val_succ] at this; dsimp; omega))]
      · simp
    · have hjz : j.1 = 0 := Nat.eq_zero_of_not_pos hj
      simp only [show j.castSucc.1 = 0 by simp [Fin.val_castSucc, hjz], ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show i.succ ≠ j from fun h ↦ by have hv := congrArg Fin.val h; simp [hjz] at hv]
  rw [hleft, hright]

/-- Centered finite-difference stencil `\eqref{eq:L-stencil}` for homogeneous boundary data
`u₀ = u_{m+1} = 0`: `(L(c²) u)_i` equals the exact conservative flux difference on the extended
vector `Fin.cons 0 (Fin.snoc u 0)`. -/
theorem collocatedSpatialOp_mulVec_eq_stencil (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p u : Fin m → ℝ)
    (i : Fin m) :
    let cExt := collocatedExtendedSpeed c0Sq cm1Sq p
    let uExt : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc u 0)
    (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ u) i =
      (1 / dz ^ 2) *
        (((cExt i.succ.succ + cExt i.succ.castSucc) / 2) *
            (uExt i.succ.succ - uExt i.succ.castSucc) -
          ((cExt i.castSucc.succ + cExt i.castSucc.castSucc) / 2) *
            (uExt i.castSucc.succ - uExt i.castSucc.castSucc)) := by
  intro cExt uExt
  rw [collocatedSpatialOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diffBidiagMatrix_mulVec_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, diffBidiagMatrix_transpose_mulVec_apply,
    diffBidiagMatrix_transpose_mulVec_apply]
  simp only [collocatedFaceCoeff_apply, cExt, uExt]; ring

private lemma fin_cons_snoc_sub_zero {m : ℕ} (u : Fin m → ℝ) (u0 uL : ℝ) (k : Fin (m + 2)) :
    (Fin.cons u0 (Fin.snoc u uL) : Fin (m + 2) → ℝ) k = (Fin.cons 0 (Fin.snoc u 0) :
      Fin (m + 2) → ℝ) k + (if k.1 = 0 then u0 else 0) + (if k.1 = m + 1 then uL else 0) := by
  simp only [fin_cons_snoc_apply]
  by_cases h0 : k.1 = 0
  · simp [h0]
  · by_cases hm : k.1 = m + 1 <;> simp [h0, hm]

/-- Explicit boundary-coupled stencil identity `\eqref{eq:L-stencil}` for arbitrary boundary
displacements `u0`, `uL`: the conservative finite-difference stencil equals `(L(c²) u)_i` plus the
explicit boundary terms `(c₀² + p₀) / (2 Δz²) * u₀` at `i = 0` and
`(p_{m-1} + c_{m+1}²) / (2 Δz²) * u_L` at `i = m - 1`, which vanish identically when
`u0 = 0` and `uL = 0`. -/
theorem collocatedSpatialOp_stencil_eq (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p u : Fin m → ℝ)
    (u0 uL : ℝ) (i : Fin m) :
    let cExt := collocatedExtendedSpeed c0Sq cm1Sq p
    let uExt : Fin (m + 2) → ℝ := Fin.cons u0 (Fin.snoc u uL)
    (1 / dz ^ 2) *
        (((cExt i.succ.succ + cExt i.succ.castSucc) / 2) *
            (uExt i.succ.succ - uExt i.succ.castSucc) -
          ((cExt i.castSucc.succ + cExt i.castSucc.castSucc) / 2) *
            (uExt i.castSucc.succ - uExt i.castSucc.castSucc)) =
      (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ u) i +
        (if i.1 = 0 then (c0Sq + p ⟨0, i.pos⟩) / (2 * dz ^ 2) * u0 else 0) +
        (if i.1 + 1 = m then
          (p ⟨m - 1, Nat.sub_lt i.pos Nat.one_pos⟩ + cm1Sq) / (2 * dz ^ 2) * uL else 0) := by
  intro cExt uExt; rw [collocatedSpatialOp_mulVec_eq_stencil]
  set uExt0 : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc u 0)
  have hu1 : uExt i.succ.succ = uExt0 i.succ.succ + (if i.1 + 1 = m then uL else 0) := by
    have hs := fin_cons_snoc_sub_zero u u0 uL i.succ.succ
    simpa [uExt, uExt0, show i.succ.succ.1 ≠ 0 by simp,
      show i.succ.succ.1 = m + 1 ↔ i.1 + 1 = m by simp] using hs
  have hu2 : uExt i.succ.castSucc = uExt0 i.succ.castSucc := by
    have hs := fin_cons_snoc_sub_zero u u0 uL i.succ.castSucc; simp [uExt, uExt0] at hs ⊢
  have hu3 : uExt i.castSucc.succ = uExt0 i.castSucc.succ := by
    have hs := fin_cons_snoc_sub_zero u u0 uL i.castSucc.succ; simp [uExt, uExt0] at hs ⊢
  have hu4 : uExt i.castSucc.castSucc =
      uExt0 i.castSucc.castSucc + (if i.1 = 0 then u0 else 0) := by
    have hs := fin_cons_snoc_sub_zero u u0 uL i.castSucc.castSucc
    simpa [uExt, uExt0, show i.castSucc.castSucc.1 = 0 ↔ i.1 = 0 by simp [Fin.val_castSucc],
      Fin.val_castSucc, show i.1 ≠ m + 1 by omega] using hs
  rw [show (1 / dz ^ 2) * (((cExt i.succ.succ + cExt i.succ.castSucc) / 2) *
      (uExt i.succ.succ - uExt i.succ.castSucc) -
      ((cExt i.castSucc.succ + cExt i.castSucc.castSucc) / 2) *
      (uExt i.castSucc.succ - uExt i.castSucc.castSucc)) =
      (1 / dz ^ 2) * (((cExt i.succ.succ + cExt i.succ.castSucc) / 2) *
        (uExt0 i.succ.succ - uExt0 i.succ.castSucc) -
        ((cExt i.castSucc.succ + cExt i.castSucc.castSucc) / 2) *
        (uExt0 i.castSucc.succ - uExt0 i.castSucc.castSucc)) +
      (if i.1 = 0 then (cExt i.castSucc.succ + cExt i.castSucc.castSucc) / (2 * dz ^ 2) * u0
        else 0) +
      (if i.1 + 1 = m then (cExt i.succ.succ + cExt i.succ.castSucc) / (2 * dz ^ 2) * uL
        else 0) by rw [hu1, hu2, hu3, hu4]; split_ifs <;> ring]
  have h0_eq : (if i.1 = 0 then
      (cExt i.castSucc.succ + cExt i.castSucc.castSucc) / (2 * dz ^ 2) * u0 else 0) =
      if i.1 = 0 then (c0Sq + p ⟨0, i.pos⟩) / (2 * dz ^ 2) * u0 else 0 := by
    split_ifs with hi0
    · dsimp only [cExt]
      rw [show i.castSucc.succ = (⟨0, i.pos⟩ : Fin m).castSucc.succ from
          Fin.ext (by simp [Fin.val_castSucc, hi0]),
        show i.castSucc.castSucc = 0 from Fin.ext (by simp [Fin.val_castSucc, hi0]),
        collocatedExtendedSpeed_zero, collocatedExtendedSpeed_succ_castSucc]; ring
    · rfl
  have hL_eq : (if i.1 + 1 = m then
      (cExt i.succ.succ + cExt i.succ.castSucc) / (2 * dz ^ 2) * uL else 0) =
      if i.1 + 1 = m then
        (p ⟨m - 1, Nat.sub_lt i.pos Nat.one_pos⟩ + cm1Sq) / (2 * dz ^ 2) * uL else 0 := by
    split_ifs with him
    · dsimp only [cExt]
      rw [show i.succ.succ = Fin.last (m + 1) from Fin.ext (by dsimp; omega),
        show i.succ.castSucc = (⟨m - 1, Nat.sub_lt i.pos Nat.one_pos⟩ : Fin m).castSucc.succ from
          Fin.ext (by simp [Fin.val_castSucc]; omega),
        collocatedExtendedSpeed_last, collocatedExtendedSpeed_succ_castSucc]; ring
    · rfl
  rw [h0_eq, hL_eq]

/-- Explicit tridiagonal matrix entry formula `\eqref{eq:L-collocated}` for `collocatedSpatialOp`:
diagonal `-(c_i² + 2 c_{i+1}² + c_{i+2}²) / (2 Δz²)`, super/sub-diagonal
`(c_{i+1}² + c_{i+2}²) / (2 Δz²)`, and `0` elsewhere. -/
theorem collocatedSpatialOp_entry (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) (i j : Fin m) :
    let cExt := collocatedExtendedSpeed c0Sq cm1Sq p
    collocatedSpatialOp m dz c0Sq cm1Sq p i j =
      if i = j then
        -(cExt ⟨i.1, by omega⟩ + 2 * cExt ⟨i.1 + 1, by omega⟩ + cExt ⟨i.1 + 2, by omega⟩) /
          (2 * dz ^ 2)
      else if i.1 + 1 = j.1 then
        (cExt ⟨i.1 + 1, by omega⟩ + cExt ⟨i.1 + 2, by omega⟩) / (2 * dz ^ 2)
      else if j.1 + 1 = i.1 then
        (cExt ⟨j.1 + 1, by omega⟩ + cExt ⟨j.1 + 2, by omega⟩) / (2 * dz ^ 2) else 0 := by
  intro cExt
  rw [show collocatedSpatialOp m dz c0Sq cm1Sq p i j =
    (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ Pi.single j 1) i by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply], collocatedSpatialOp_mulVec_eq_stencil]
  have hs : ∀ k : Fin (m + 2),
      (Fin.cons 0 (Fin.snoc (Pi.single (M := fun _ : Fin m ↦ ℝ) j 1) 0) : Fin (m + 2) → ℝ) k =
        if k.1 = j.1 + 1 then 1 else 0 := collocatedExtendedSpeed_single j
  dsimp only [cExt]
  rw [hs i.succ.succ, hs i.succ.castSucc, hs i.castSucc.succ, hs i.castSucc.castSucc]
  simp_rw [show i.succ.succ.1 = j.1 + 1 ↔ i.1 + 1 = j.1 by simp,
    show i.succ.castSucc.1 = j.1 + 1 ↔ i = j by simp [Fin.val_castSucc, Fin.ext_iff],
    show i.castSucc.succ.1 = j.1 + 1 ↔ i = j by simp [Fin.val_castSucc, Fin.ext_iff],
    show i.castSucc.castSucc.1 = j.1 + 1 ↔ j.1 + 1 = i.1 by simp [Fin.val_castSucc, eq_comm]]
  rw [show i.castSucc.castSucc = (⟨i.1, by omega⟩ : Fin (m + 2)) from
      Fin.ext (by simp [Fin.val_castSucc]),
    show i.castSucc.succ = (⟨i.1 + 1, by omega⟩ : Fin (m + 2)) from
      Fin.ext (by simp [Fin.val_castSucc]),
    show i.succ.castSucc = (⟨i.1 + 1, by omega⟩ : Fin (m + 2)) from
      Fin.ext (by simp [Fin.val_castSucc]),
    show i.succ.succ = (⟨i.1 + 2, by omega⟩ : Fin (m + 2)) from Fin.ext (by simp)]
  by_cases hij : i = j
  · subst hij; simp; ring
  · by_cases hsup : i.1 + 1 = j.1
    · simp [hij, hsup, show ¬(j.1 + 1 = i.1) by omega]; ring
    · by_cases hsub : j.1 + 1 = i.1
      · rw [show (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = ⟨i.1, by omega⟩ from Fin.ext hsub,
          show (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) = ⟨i.1 + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        simp [hij, hsup, hsub]; ring
      · simp [hij, hsup, hsub]

/-- Concrete `m = 5` matrix verification matching `\eqref{eq:L-collocated}` in full. -/
theorem collocatedSpatialOp_five (dz c0Sq cm1Sq : ℝ) (p : Fin 5 → ℝ) :
    collocatedSpatialOp 5 dz c0Sq cm1Sq p =
      Matrix.of fun i j : Fin 5 ↦
        match i, j with
        | 0, 0 => -(c0Sq + 2 * p 0 + p 1) / (2 * dz ^ 2)
        | 0, 1 => (p 0 + p 1) / (2 * dz ^ 2) | 1, 0 => (p 0 + p 1) / (2 * dz ^ 2)
        | 1, 1 => -(p 0 + 2 * p 1 + p 2) / (2 * dz ^ 2)
        | 1, 2 => (p 1 + p 2) / (2 * dz ^ 2) | 2, 1 => (p 1 + p 2) / (2 * dz ^ 2)
        | 2, 2 => -(p 1 + 2 * p 2 + p 3) / (2 * dz ^ 2)
        | 2, 3 => (p 2 + p 3) / (2 * dz ^ 2) | 3, 2 => (p 2 + p 3) / (2 * dz ^ 2)
        | 3, 3 => -(p 2 + 2 * p 3 + p 4) / (2 * dz ^ 2)
        | 3, 4 => (p 3 + p 4) / (2 * dz ^ 2) | 4, 3 => (p 3 + p 4) / (2 * dz ^ 2)
        | 4, 4 => -(p 3 + 2 * p 4 + cm1Sq) / (2 * dz ^ 2)
        | _, _ => 0 := by
  ext i j; rw [collocatedSpatialOp_entry]
  fin_cases i <;> fin_cases j <;> simp [fin_cons_snoc_apply]

end CollocatedSpatialOp

/-! ### 2. Collocated Step Matrix, Space-Time System, and Forward Trajectory -/

section CollocatedForward

/-- Collocated forward-Euler one-step transition matrix
`A(p) = [[I, Δt I], [Δt L(c²), I]]` on `Fin m ⊕ Fin m`. -/
noncomputable def collocatedStepMatrix (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (dt • 1) (dt • collocatedSpatialOp m dz c0Sq cm1Sq p) 1

lemma collocatedStepMatrix_def (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedStepMatrix m dt dz c0Sq cm1Sq p =
      Matrix.fromBlocks 1 (dt • 1) (dt • collocatedSpatialOp m dz c0Sq cm1Sq p) 1 := rfl

@[simp, grind =] lemma collocatedStepMatrix_apply (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (p : Fin m → ℝ) (a b : Fin m ⊕ Fin m) :
    collocatedStepMatrix m dt dz c0Sq cm1Sq p a b =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) (dt • 1)
        (dt • collocatedSpatialOp m dz c0Sq cm1Sq p) 1 a b := rfl

/-- Action of `collocatedStepMatrix` on a split displacement-velocity vector `Sum.elim u v`,
matching `u^{k+1} = u^k + Δt v^k` and `v^{k+1} = v^k + Δt L(c²) u^k`. -/
theorem collocatedStepMatrix_mulVec (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (u v : Fin m → ℝ) :
    collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ Sum.elim u v =
      Sum.elim (u + dt • v) (v + dt • (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ u)) := by
  rw [collocatedStepMatrix_def, Matrix.fromBlocks_mulVec]; simp [Matrix.smul_mulVec, add_comm]

/-- Transpose of `collocatedStepMatrix`, using the symmetry `L(c²)ᵀ = L(c²)`. -/
theorem collocatedStepMatrix_transpose (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    (collocatedStepMatrix m dt dz c0Sq cm1Sq p)ᵀ =
      Matrix.fromBlocks 1 (dt • collocatedSpatialOp m dz c0Sq cm1Sq p) (dt • 1) 1 := by
  simp [collocatedStepMatrix_def, Matrix.fromBlocks_transpose,
    (isSymm_collocatedSpatialOp m dz c0Sq cm1Sq p).eq]

/-- Action of `(collocatedStepMatrix)ᵀ` on split displacement-velocity adjoint blocks. -/
theorem collocatedStepMatrix_transpose_mulVec (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (lamU lamV : Fin m → ℝ) :
    (collocatedStepMatrix m dt dz c0Sq cm1Sq p)ᵀ *ᵥ Sum.elim lamU lamV =
      Sum.elim (lamU + dt • (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ lamV))
        (lamV + dt • lamU) := by
  rw [collocatedStepMatrix_transpose, Matrix.fromBlocks_mulVec]
  simp [Matrix.smul_mulVec, add_comm]

/-- One-step collocated residual `F_k(x_{k+1}, x_k, p) = x_{k+1} - A(p) x_k`. -/
noncomputable def collocatedStep (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) : Fin m ⊕ Fin m → ℝ :=
  xNext - collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ xCurr

lemma collocatedStep_def (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    collocatedStep m dt dz c0Sq cm1Sq xNext xCurr p =
      xNext - collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ xCurr := rfl

@[simp, grind =] lemma collocatedStep_apply (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) (s : Fin m ⊕ Fin m) :
    collocatedStep m dt dz c0Sq cm1Sq xNext xCurr p s =
      xNext s - (collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ xCurr) s := rfl

/-- Stacked collocated space-time residual `F(x, p) = 0` over `N` time steps starting from
prescribed initial state `x0`. -/
noncomputable def collocatedResidual (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) :
    (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → Fin N × (Fin m ⊕ Fin m) → ℝ :=
  timeMarchResidual (fun _ ↦ collocatedStep m dt dz c0Sq cm1Sq) x0

lemma collocatedResidual_def (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (x0 : Fin m ⊕ Fin m → ℝ) :
    collocatedResidual N m dt dz c0Sq cm1Sq x0 =
      timeMarchResidual (fun _ ↦ collocatedStep m dt dz c0Sq cm1Sq) x0 := rfl

@[simp, grind =] lemma collocatedResidual_apply (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ)
    (k : Fin N) (s : Fin m ⊕ Fin m) :
    collocatedResidual N m dt dz c0Sq cm1Sq x0 x p (k, s) =
      collocatedStep m dt dz c0Sq cm1Sq (fun j ↦ x (k, j)) (timeMarchPrevState x0 x k) p s := rfl

/-- Space-time linear system formulation `\eqref{eq:F-collocated}` of `collocatedResidual`. -/
theorem collocatedResidual_eq_blockLowerBidiag (n m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    collocatedResidual (n + 1) m dt dz c0Sq cm1Sq x0 x p =
      blockLowerBidiag (fun _ ↦ 1) (fun _ ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p) *ᵥ x -
        fun q ↦ if q.1 = 0 then (collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ x0) q.2 else 0 := by
  ext ⟨k, s⟩; refine Fin.cases ?_ (fun k' ↦ ?_) k
  · have hrow := congrFun (blockLowerBidiag_mulVec_zero
      (fun _ : Fin (n + 1) ↦ (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))
      (fun _ : Fin (n + 1) ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p) x) s
    rw [collocatedResidual_apply, collocatedStep_apply, timeMarchPrevState_zero, Pi.sub_apply]
    simp only [Matrix.one_mulVec] at hrow; rw [hrow]; simp
  · have hrow := congrFun (blockLowerBidiag_mulVec_succ
      (fun _ : Fin (n + 1) ↦ (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))
      (fun _ : Fin (n + 1) ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p) x k') s
    rw [collocatedResidual_apply, collocatedStep_apply, timeMarchPrevState_succ, Pi.sub_apply]
    simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.one_mulVec] at hrow
    rw [hrow]; simp only [Fin.succ_ne_zero, ↓reduceIte, sub_zero]; ring

private lemma collocatedSpatialOp_entry_eq_affine (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (i j : Fin m) :
    collocatedSpatialOp m dz c0Sq cm1Sq p i j = collocatedSpatialOp m dz c0Sq cm1Sq 0 i j +
      ∑ r : Fin m, p r * collocatedSpatialOp m dz 0 0 (Pi.single r 1) i j := by
  have hmat : collocatedSpatialOp m dz c0Sq cm1Sq p = collocatedSpatialOp m dz c0Sq cm1Sq 0 +
      ∑ r : Fin m, p r • collocatedSpatialOp m dz 0 0 (Pi.single r 1) := by
    let D0 := Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq (0 : Fin m → ℝ))
    let Dr := fun r : Fin m ↦ Matrix.diagonal (collocatedFaceCoeff (0 : ℝ) 0 (Pi.single r 1))
    have hdiag : Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq p) =
        D0 + ∑ r : Fin m, p r • Dr r := by
      rw [collocatedFaceCoeff_eq_add_sum]
      ext u v; by_cases huv : u = v <;> simp [D0, Dr, huv, Matrix.sum_apply]
    rw [collocatedSpatialOp_def, hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
      Matrix.sum_mul, smul_add, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [collocatedSpatialOp_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      mul_comm (-(1 / dz ^ 2)) (p r)]
  simpa [Matrix.sum_apply] using congrFun (congrFun hmat i) j

private lemma contDiff_collocatedStepMatrix_entry (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (a b : Fin m ⊕ Fin m) :
    ContDiff ℝ ⊤ (fun p : Fin m → ℝ ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p a b) := by
  have hL : ∀ i j : Fin m,
      ContDiff ℝ ⊤ (fun p : Fin m → ℝ ↦ collocatedSpatialOp m dz c0Sq cm1Sq p i j) := fun i j ↦ by
    rw [show (fun p : Fin m → ℝ ↦ collocatedSpatialOp m dz c0Sq cm1Sq p i j) =
      fun p ↦ collocatedSpatialOp m dz c0Sq cm1Sq 0 i j +
        ∑ r : Fin m, p r * collocatedSpatialOp m dz 0 0 (Pi.single r 1) i j from
      funext fun p ↦ collocatedSpatialOp_entry_eq_affine m dz c0Sq cm1Sq p i j]
    exact contDiff_const.add (ContDiff.sum fun r _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).contDiff.mul contDiff_const)
  cases a with
  | inl i => cases b <;> (simp only [collocatedStepMatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂]; exact contDiff_const)
  | inr i => cases b with
    | inl j =>
      simp only [collocatedStepMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        smul_eq_mul]
      exact contDiff_const.mul (hL i j)
    | inr j =>
      simp only [collocatedStepMatrix_apply, Matrix.fromBlocks_apply₂₂]; exact contDiff_const

/-- Joint differentiability of the collocated one-step residual `collocatedStep`. -/
theorem differentiableAt_collocatedStep (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    DifferentiableAt ℝ
      (fun q : (Fin m ⊕ Fin m → ℝ) × (Fin m ⊕ Fin m → ℝ) × (Fin m → ℝ) ↦
        collocatedStep m dt dz c0Sq cm1Sq q.1 q.2.1 q.2.2)
      (xNext, xCurr, p) := by
  rw [differentiableAt_pi]; intro s
  rw [show (fun q : (Fin m ⊕ Fin m → ℝ) × (Fin m ⊕ Fin m → ℝ) × (Fin m → ℝ) ↦
      collocatedStep m dt dz c0Sq cm1Sq q.1 q.2.1 q.2.2 s) = fun q ↦ q.1 s -
        ∑ t : Fin m ⊕ Fin m, collocatedStepMatrix m dt dz c0Sq cm1Sq q.2.2 s t * q.2.1 t by
    ext q; simp [collocatedStep_apply, Matrix.mulVec, dotProduct]]
  refine (DifferentiableAt.fun_comp' (f := Prod.fst)
    (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin m ↦ ℝ) s)
    (xNext, xCurr, p)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin m ↦ ℝ) s).differentiableAt
    differentiableAt_fst).sub (DifferentiableAt.fun_sum fun t _ ↦
    (DifferentiableAt.fun_comp' (f := fun q ↦ q.2.2)
      (g := fun p' ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p' s t) (xNext, xCurr, p)
      ((contDiff_collocatedStepMatrix_entry m dt dz c0Sq cm1Sq s t).differentiable
        (by simp)).differentiableAt
      (DifferentiableAt.fun_comp' (f := Prod.snd) (g := Prod.snd) (xNext, xCurr, p)
        differentiableAt_snd differentiableAt_snd)).mul
    (DifferentiableAt.fun_comp' (f := fun q ↦ q.2.1)
      (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin m ↦ ℝ) t)
      (xNext, xCurr, p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin m ↦ ℝ) t).differentiableAt
      (DifferentiableAt.fun_comp' (f := Prod.snd) (g := Prod.fst) (xNext, xCurr, p)
        differentiableAt_fst differentiableAt_snd)))

private lemma coordJacobian_collocatedStep_xNext (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    coordJacobian (fun y ↦ collocatedStep m dt dz c0Sq cm1Sq y xCurr p) xNext = 1 := by
  have heq : (fun y ↦ collocatedStep m dt dz c0Sq cm1Sq y xCurr p) =
      fun y ↦ y - collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ xCurr := rfl
  have hf : HasFDerivAt (fun y : Fin m ⊕ Fin m → ℝ ↦
      y - collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ xCurr)
      (ContinuousLinearMap.id ℝ (Fin m ⊕ Fin m → ℝ)) xNext := (hasFDerivAt_id xNext).sub_const _
  ext s t; rw [heq, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma coordJacobian_collocatedStep_xCurr (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    coordJacobian (fun z ↦ collocatedStep m dt dz c0Sq cm1Sq xNext z p) xCurr =
      -collocatedStepMatrix m dt dz c0Sq cm1Sq p := by
  ext s t
  let L : (Fin m ⊕ Fin m → ℝ) →L[ℝ] ℝ := ∑ r : Fin m ⊕ Fin m,
    (-collocatedStepMatrix m dt dz c0Sq cm1Sq p s r) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin m ↦ ℝ) r
  have heq : (fun z : Fin m ⊕ Fin m → ℝ ↦ collocatedStep m dt dz c0Sq cm1Sq xNext z p s) =
      fun z ↦ xNext s + L z := by
    ext z; simp only [L, collocatedStep_apply, Matrix.mulVec, dotProduct, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, sub_eq_add_neg]
    congr 1; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [coordJacobian_apply, (by rw [heq]; exact L.hasFDerivAt.const_add _ : HasFDerivAt
    (fun z : Fin m ⊕ Fin m → ℝ ↦ collocatedStep m dt dz c0Sq cm1Sq xNext z p s) L xCurr).fderiv]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.neg_apply]

private lemma collocatedStep_joint_diff (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    DifferentiableAt ℝ (Function.uncurry fun y z ↦ collocatedStep m dt dz c0Sq cm1Sq y z p)
      (xNext, xCurr) := by
  have hproj : DifferentiableAt ℝ
      (fun yz : (Fin m ⊕ Fin m → ℝ) × (Fin m ⊕ Fin m → ℝ) ↦ (yz.1, yz.2, p)) (xNext, xCurr) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const p))
  exact DifferentiableAt.comp (xNext, xCurr)
    (differentiableAt_collocatedStep m dt dz c0Sq cm1Sq xNext xCurr p) hproj

/-- State Jacobian of `collocatedResidual` equals `blockLowerBidiag (fun _ ↦ 1) (fun _ ↦ -A(p))`. -/
theorem partialJacX_collocatedResidual (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    partialJacX (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p =
      blockLowerBidiag (fun _ ↦ 1) (fun _ ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p) := by
  rw [collocatedResidual_def, partialJacX_timeMarchResidual _ x0 x p
    (fun _ ↦ collocatedStep_joint_diff m dt dz c0Sq cm1Sq _ _ p)]
  simp_rw [coordJacobian_collocatedStep_xNext, coordJacobian_collocatedStep_xCurr]

/-- Unconditional invertibility of the collocated state Jacobian `∂F/∂x`. -/
theorem isUnit_partialJacX_collocatedResidual (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    IsUnit (partialJacX (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p) := by
  rw [partialJacX_collocatedResidual, isUnit_blockLowerBidiag_iff]; intro _; exact isUnit_one

/-- Exact forward trajectory `x^1, ..., x^N` produced by iterating the collocated step matrix
`A(p)` from prescribed initial state `x0`. -/
noncomputable def collocatedForwardTraj (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) : Fin N × (Fin m ⊕ Fin m) → ℝ :=
  fun q ↦ ((fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[q.1.1 + 1] x0) q.2

lemma collocatedForwardTraj_def (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p =
      fun q ↦ ((fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[q.1.1 + 1] x0) q.2 := rfl

@[simp, grind =] lemma collocatedForwardTraj_apply (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) (k : Fin N) (s : Fin m ⊕ Fin m) :
    collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p (k, s) =
      ((fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[k.1 + 1] x0) s := rfl

lemma collocatedForwardTraj_zero {n : ℕ} (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    (fun s ↦ collocatedForwardTraj (n + 1) m dt dz c0Sq cm1Sq x0 p (0, s)) =
      collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ x0 := by
  ext s; simp [collocatedForwardTraj_apply]

lemma collocatedForwardTraj_succ {n : ℕ} (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) (k : Fin n) :
    (fun s ↦ collocatedForwardTraj (n + 1) m dt dz c0Sq cm1Sq x0 p (k.succ, s)) =
      collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ
        (fun s ↦ collocatedForwardTraj (n + 1) m dt dz c0Sq cm1Sq x0 p (k.castSucc, s)) := by
  ext s; simp only [collocatedForwardTraj_apply, Fin.val_succ, Fin.val_castSucc]
  rw [Function.iterate_succ_apply']

/-- The forward trajectory `collocatedForwardTraj` solves `collocatedResidual ... x p = 0`. -/
theorem collocatedResidual_collocatedForwardTraj (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) :
    collocatedResidual N m dt dz c0Sq cm1Sq x0
        (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p) p = 0 := by
  ext ⟨k, s⟩
  cases N with
  | zero => exact k.elim0
  | succ n =>
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · rw [collocatedResidual_apply, collocatedStep_apply, timeMarchPrevState_zero,
        congrFun (collocatedForwardTraj_zero m dt dz c0Sq cm1Sq x0 p) s, sub_self, Pi.zero_apply]
    · rw [collocatedResidual_apply, collocatedStep_apply, timeMarchPrevState_succ,
        congrFun (collocatedForwardTraj_succ m dt dz c0Sq cm1Sq x0 p k') s, sub_self,
        Pi.zero_apply]

/-- Uniqueness of the forward trajectory solving `collocatedResidual = 0`. -/
theorem eq_collocatedForwardTraj_of_collocatedResidual_eq_zero {N m : ℕ} {dt dz c0Sq cm1Sq : ℝ}
    {x0 : Fin m ⊕ Fin m → ℝ} {x : Fin N × (Fin m ⊕ Fin m) → ℝ} {p : Fin m → ℝ}
    (hres : collocatedResidual N m dt dz c0Sq cm1Sq x0 x p = 0) :
    x = collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p := by
  have hind : ∀ (r : ℕ) (hr : r < N), (fun s ↦ x (⟨r, hr⟩, s)) =
      (fun s ↦ collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p (⟨r, hr⟩, s)) := by
    intro r; induction r with
    | zero =>
      intro hr; ext s
      have h0 := congr_fun hres (⟨0, hr⟩, s)
      rw [collocatedResidual_apply, collocatedStep_apply, timeMarchPrevState_def] at h0
      simp only [↓reduceIte, Pi.zero_apply, sub_eq_zero] at h0
      rw [h0, collocatedForwardTraj_apply]; rfl
    | succ r ih =>
      intro hr; ext s
      have hprev_eq := ih (Nat.lt_of_succ_lt hr)
      have hs := congr_fun hres (⟨r + 1, hr⟩, s)
      rw [collocatedResidual_apply, collocatedStep_apply, timeMarchPrevState_def] at hs
      have hfin : (⟨(r + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le (r + 1) 1) hr⟩ : Fin N) =
          ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by simp)
      simp only [Nat.succ_ne_zero r, ↓reduceIte, hfin, Pi.zero_apply, sub_eq_zero] at hs
      have hprev' : (fun j ↦ x (⟨r, Nat.lt_of_succ_lt hr⟩, j)) =
          (fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[r + 1] x0 := by
        ext j; rw [congrFun hprev_eq j, collocatedForwardTraj_apply]
      rw [hs, hprev', collocatedForwardTraj_apply]; conv_rhs => rw [Function.iterate_succ_apply']
  ext ⟨k, s⟩; exact congrFun (hind k.1 k.isLt) s

/-- Equivalence characterizing solutions of `collocatedResidual = 0` as `collocatedForwardTraj`. -/
theorem collocatedResidual_eq_zero_iff (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    collocatedResidual N m dt dz c0Sq cm1Sq x0 x p = 0 ↔
      x = collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p :=
  ⟨eq_collocatedForwardTraj_of_collocatedResidual_eq_zero, fun h ↦
    h ▸ collocatedResidual_collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p⟩

/-- Global `ContDiff ℝ ⊤` smoothness of `p ↦ collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p`. -/
theorem contDiff_collocatedForwardTraj (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) :
    ContDiff ℝ ⊤ (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0) := by
  have hiter : ∀ t : ℕ, ContDiff ℝ ⊤
      (fun p : Fin m → ℝ ↦ (fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[t] x0) := by
    intro t; induction t with
    | zero => exact contDiff_const
    | succ t ih =>
      rw [contDiff_pi]; intro s
      rw [show (fun p : Fin m → ℝ ↦
          ((fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[t + 1] x0) s) =
          fun p ↦ ∑ r : Fin m ⊕ Fin m, collocatedStepMatrix m dt dz c0Sq cm1Sq p s r *
            ((fun v ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v)^[t] x0) r by
        ext p; rw [Function.iterate_succ_apply', Matrix.mulVec, dotProduct]]
      exact ContDiff.sum fun r _ ↦
        (contDiff_collocatedStepMatrix_entry m dt dz c0Sq cm1Sq s r).mul ((contDiff_pi.mp ih) r)
  rw [contDiff_pi]; rintro ⟨k, s⟩; exact (contDiff_pi.mp (hiter (k.1 + 1))) s

/-- Global differentiability of `p ↦ collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p`. -/
theorem differentiable_collocatedForwardTraj (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) :
    Differentiable ℝ (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0) :=
  (contDiff_collocatedForwardTraj N m dt dz c0Sq cm1Sq x0).differentiable (by simp)

end CollocatedForward

/-! ### 3. Backward Adjoint Recursion in Components -/

section CollocatedAdjoint

/-- Explicit backward adjoint sweep solver for the collocated wave residual, instantiated from
`backwardAdjointSweep`. -/
noncomputable def collocatedAdjointSweep (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) (k : Fin N) : Fin m ⊕ Fin m → ℝ :=
  backwardAdjointSweep (fun _ ↦ 1) (fun _ ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p)
    (fun k' s ↦ -partialGradX J x p (k', s)) k

lemma collocatedAdjointSweep_def (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) (k : Fin N) :
    collocatedAdjointSweep N m dt dz c0Sq cm1Sq J x p k =
      backwardAdjointSweep (fun _ ↦ 1) (fun _ ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p)
        (fun k' s ↦ -partialGradX J x p (k', s)) k := rfl

@[simp, grind =] lemma collocatedAdjointSweep_apply (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) (k : Fin N) (s : Fin m ⊕ Fin m) :
    collocatedAdjointSweep N m dt dz c0Sq cm1Sq J x p k s =
      backwardAdjointSweep (fun _ ↦ 1) (fun _ ↦ -collocatedStepMatrix m dt dz c0Sq cm1Sq p)
        (fun k' s' ↦ -partialGradX J x p (k', s')) k s := rfl

/-- Exact agreement between `AdjointSensitivity.firstOrderAdjoint` for `collocatedResidual` and
`collocatedAdjointSweep`. -/
theorem firstOrderAdjoint_collocatedResidual_eq_sweep (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    firstOrderAdjoint J (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p =
      Function.uncurry (collocatedAdjointSweep N m dt dz c0Sq cm1Sq J x p) := by
  have hB : ∀ k : Fin N, IsUnit (coordJacobian (fun y ↦ collocatedStep m dt dz c0Sq cm1Sq y
      (timeMarchPrevState x0 x k) p) (fun s ↦ x (k, s))) := fun _ ↦ by
    rw [coordJacobian_collocatedStep_xNext]; exact isUnit_one
  rw [collocatedResidual_def, firstOrderAdjoint_timeMarchResidual_eq_backwardSweep J
    (fun _ ↦ collocatedStep m dt dz c0Sq cm1Sq) x0 x p
    (fun _ ↦ collocatedStep_joint_diff m dt dz c0Sq cm1Sq _ _ p) hB]
  simp_rw [coordJacobian_collocatedStep_xNext, coordJacobian_collocatedStep_xCurr]; rfl

/-- Componentwise equivalence between `IsFirstOrderAdjoint J (collocatedResidual ...)` and the
collocated backward recursion `\eqref{eq:adjoint-collocated}` in `(λ_u, λ_v)`, using
`L(c²)ᵀ = L(c²)`. -/
theorem isFirstOrderAdjoint_collocatedResidual_iff_components {n m : ℕ}
    (dt dz c0Sq cm1Sq : ℝ) (x0 : Fin m ⊕ Fin m → ℝ)
    (J : (Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ)
    (lam : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) :
    IsFirstOrderAdjoint J (collocatedResidual (n + 1) m dt dz c0Sq cm1Sq x0) x p lam ↔
      ((fun i ↦ lam (Fin.last n, Sum.inl i)) =
        (fun i ↦ -partialGradX J x p (Fin.last n, Sum.inl i)) ∧
       (fun i ↦ lam (Fin.last n, Sum.inr i)) =
        (fun i ↦ -partialGradX J x p (Fin.last n, Sum.inr i))) ∧
      (∀ k : Fin n,
        (fun i ↦ lam (k.castSucc, Sum.inl i)) =
          (fun i ↦ lam (k.succ, Sum.inl i)) +
            dt • (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ
              fun i ↦ lam (k.succ, Sum.inr i)) -
            (fun i ↦ partialGradX J x p (k.castSucc, Sum.inl i)) ∧
        (fun i ↦ lam (k.castSucc, Sum.inr i)) =
          (fun i ↦ lam (k.succ, Sum.inr i)) +
            dt • (fun i ↦ lam (k.succ, Sum.inl i)) -
            (fun i ↦ partialGradX J x p (k.castSucc, Sum.inr i))) := by
  rw [collocatedResidual_def, isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep J _ x0 x p _
    (fun _ ↦ collocatedStep_joint_diff m dt dz c0Sq cm1Sq _ _ p)]
  simp_rw [coordJacobian_collocatedStep_xNext, coordJacobian_collocatedStep_xCurr,
    isBackwardAdjointSweep_iff, Matrix.transpose_one, Matrix.one_mulVec, Matrix.transpose_neg,
    Matrix.neg_mulVec, ← sub_eq_add_neg]
  constructor
  · intro ⟨hterm, hstep⟩; refine ⟨?_, fun k ↦ ?_⟩
    · have ht := hterm (Fin.last n) (by simp)
      exact ⟨funext fun i ↦ congrFun ht (Sum.inl i), funext fun i ↦ congrFun ht (Sum.inr i)⟩
    · have hk : k.castSucc.1 + 1 < n + 1 := by simp [Fin.val_castSucc]
      have hs := hstep k.castSucc hk
      rw [show (⟨k.castSucc.1 + 1, hk⟩ : Fin (n + 1)) = k.succ from
        Fin.ext (by simp [Fin.val_castSucc])] at hs
      have hvec : (fun s ↦ lam (k.castSucc, s)) =
          (collocatedStepMatrix m dt dz c0Sq cm1Sq p)ᵀ *ᵥ (fun s ↦ lam (k.succ, s)) -
            (fun s ↦ partialGradX J x p (k.castSucc, s)) := by
        ext s; have hs' := congrFun hs s; dsimp only [Pi.sub_apply] at hs' ⊢; linarith
      rw [show (fun s ↦ lam (k.succ, s)) = Sum.elim (fun i ↦ lam (k.succ, Sum.inl i))
        (fun i ↦ lam (k.succ, Sum.inr i)) from by ext s; cases s <;> rfl,
        collocatedStepMatrix_transpose_mulVec] at hvec
      exact ⟨funext fun i ↦ congrFun hvec (Sum.inl i), funext fun i ↦ congrFun hvec (Sum.inr i)⟩
  · rintro ⟨⟨htU, htV⟩, hstep⟩; refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hklast : k = Fin.last n := Fin.ext (by dsimp; omega)
      subst hklast; ext s
      cases s with | inl i => exact congrFun htU i | inr i => exact congrFun htV i
    · let k' : Fin n := ⟨k.1, by omega⟩
      have hs := hstep k'; rw [show k'.castSucc = k from Fin.ext rfl] at hs
      rw [show (⟨k.1 + 1, hk⟩ : Fin (n + 1)) = k'.succ from Fin.ext rfl,
        show (fun s ↦ lam (k'.succ, s)) = Sum.elim (fun i ↦ lam (k'.succ, Sum.inl i))
          (fun i ↦ lam (k'.succ, Sum.inr i)) from by ext s; cases s <;> rfl,
        collocatedStepMatrix_transpose_mulVec]
      ext s; cases s with
      | inl i =>
        have hi := congrFun hs.1 i
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl] at hi ⊢
        linarith
      | inr i =>
        have hi := congrFun hs.2 i
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr] at hi ⊢
        linarith

/-- Componentwise terminal and backward-step equations satisfied by `collocatedAdjointSweep`. -/
theorem collocatedAdjointSweep_components {n m : ℕ} (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (J : (Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    let lam := collocatedAdjointSweep (n + 1) m dt dz c0Sq cm1Sq J x p
    ((fun i ↦ lam (Fin.last n) (Sum.inl i)) =
      (fun i ↦ -partialGradX J x p (Fin.last n, Sum.inl i)) ∧
     (fun i ↦ lam (Fin.last n) (Sum.inr i)) =
      (fun i ↦ -partialGradX J x p (Fin.last n, Sum.inr i))) ∧
    (∀ k : Fin n,
      (fun i ↦ lam k.castSucc (Sum.inl i)) =
        (fun i ↦ lam k.succ (Sum.inl i)) +
          dt • (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ
            fun i ↦ lam k.succ (Sum.inr i)) -
          (fun i ↦ partialGradX J x p (k.castSucc, Sum.inl i)) ∧
      (fun i ↦ lam k.castSucc (Sum.inr i)) =
        (fun i ↦ lam k.succ (Sum.inr i)) +
          dt • (fun i ↦ lam k.succ (Sum.inl i)) -
          (fun i ↦ partialGradX J x p (k.castSucc, Sum.inr i))) := by
  have hadj : IsFirstOrderAdjoint J (collocatedResidual (n + 1) m dt dz c0Sq cm1Sq x0) x p
      (Function.uncurry (collocatedAdjointSweep (n + 1) m dt dz c0Sq cm1Sq J x p)) := by
    rw [← firstOrderAdjoint_collocatedResidual_eq_sweep (n + 1) m dt dz c0Sq cm1Sq J x0 x p]
    exact isFirstOrderAdjoint_firstOrderAdjoint
      (isUnit_partialJacX_collocatedResidual (n + 1) m dt dz c0Sq cm1Sq x0 x p)
  exact (isFirstOrderAdjoint_collocatedResidual_iff_components
    dt dz c0Sq cm1Sq x0 J x p _).mp hadj

/-- Terminal adjoint specialization to `quadMisfitObj (sensorObsMatrix (n + 1) m S) d β R`:
the terminal velocity adjoint vanishes identically, the terminal displacement adjoint vanishes at
unobserved nodes, and observed nodes carry the negated measurement misfit. -/
theorem collocatedAdjointSweep_quadMisfitObj_last {n m : ℕ} (dt dz c0Sq cm1Sq : ℝ)
    (S : Finset (Fin m)) (d : Fin (n + 1) × {i : Fin m // i ∈ S} → ℝ) (β : ℝ)
    (R : (Fin m → ℝ) → ℝ) (x : Fin (n + 1) × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ) :
    let J := quadMisfitObj (sensorObsMatrix (n + 1) m S) d β R
    let lam := collocatedAdjointSweep (n + 1) m dt dz c0Sq cm1Sq J x p
    let dLast : {i : Fin m // i ∈ S} → ℝ := fun i ↦ d (Fin.last n, i)
    lam (Fin.last n) = -(sensorObsStepMatrix m S)ᵀ *ᵥ
        (sensorObsStepMatrix m S *ᵥ (fun s ↦ x (Fin.last n, s)) - dLast) ∧
      (∀ j : Fin m, lam (Fin.last n) (Sum.inr j) = 0) ∧
      (∀ i : Fin m, i ∉ S → lam (Fin.last n) (Sum.inl i) = 0) ∧
      (∀ i : Fin m, (hi : i ∈ S) →
        lam (Fin.last n) (Sum.inl i) = -(x (Fin.last n, Sum.inl i) - d (Fin.last n, ⟨i, hi⟩))) := by
  intro J lam dLast
  have hcomp := collocatedAdjointSweep_components dt dz c0Sq cm1Sq 0 J x p
  have hfin := neg_partialGradX_quadMisfitObj_sensor_final (Nat.succ_pos n) m S d β R x p
  dsimp only at hfin
  have hlast_eq : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) =
      Fin.last n := Fin.ext (by simp)
  rw [show lam (Fin.last n) = fun s ↦ -partialGradX J x p (Fin.last n, s) by
    ext s; cases s with | inl i => exact congrFun hcomp.1.1 i | inr j => exact congrFun hcomp.1.2 j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [J, dLast]; rw [← hlast_eq]; exact hfin.1
  · intro j; dsimp only [J]; rw [← hlast_eq]; exact hfin.2.2.2.1 j
  · intro i hi; dsimp only [J]; rw [← hlast_eq]; exact hfin.2.2.2.2 i hi
  · intro i hi; dsimp only [J]
    rw [partialGradX_quadMisfitObj_sensor_observed (n + 1) m S d β R x p (Fin.last n) hi]

end CollocatedAdjoint

/-! ### 4. Parameter Derivative and Reduced Gradient -/

section CollocatedGradient

/-- Sensitivity matrix `∂L(c²)/∂p_j` of the collocated spatial operator with respect to the
`j`-th interior squared wave speed `p_j = c_{j+1}²`. -/
noncomputable def collocatedSpatialOpDeriv (m : ℕ) (dz : ℝ) (j : Fin m) :
    Matrix (Fin m) (Fin m) ℝ :=
  collocatedSpatialOp m dz 0 0 (Pi.single j 1)

lemma collocatedSpatialOpDeriv_def (m : ℕ) (dz : ℝ) (j : Fin m) :
    collocatedSpatialOpDeriv m dz j = collocatedSpatialOp m dz 0 0 (Pi.single j 1) := rfl

/-- Explicit sparse tridiagonal entry formula for `∂L(c²)/∂p_j`. -/
@[simp, grind =] theorem collocatedSpatialOpDeriv_apply (m : ℕ) (dz : ℝ) (j r c : Fin m) :
    collocatedSpatialOpDeriv m dz j r c = if r = c then
        if r = j then -(1 / dz ^ 2)
        else if r.1 + 1 = j.1 ∨ j.1 + 1 = r.1 then -(1 / (2 * dz ^ 2)) else 0
      else if (r.1 + 1 = c.1 ∨ c.1 + 1 = r.1) ∧ (r = j ∨ c = j) then 1 / (2 * dz ^ 2) else 0 := by
  rw [collocatedSpatialOpDeriv_def, collocatedSpatialOp_entry]
  simp only [collocatedExtendedSpeed_single]
  have h1 : (⟨r.1 + 1, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ r = j := by simp [Fin.ext_iff]
  have h0 : (⟨r.1, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ j.1 + 1 = r.1 := by simp [eq_comm]
  have h2 : (⟨r.1 + 2, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ r.1 + 1 = j.1 := by simp
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte, h0, h1, h2]
    by_cases hrj : r = j
    · subst hrj; simp; ring
    · by_cases h1j : r.1 + 1 = j.1
      · simp [hrj, h1j, show j.1 + 1 ≠ r.1 by omega]; ring
      · by_cases hj1 : j.1 + 1 = r.1 <;> simp [hrj, h1j, hj1]; ring
  · simp only [hrc, ↓reduceIte]
    by_cases hsup : r.1 + 1 = c.1
    · have ha : (⟨r.1 + 1, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ r.1 = j.1 := by simp
      have hb : (⟨r.1 + 2, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ c.1 = j.1 := by simp; omega
      simp_rw [ha, hb]; simp only [hsup, ↓reduceIte, true_or, true_and, Fin.ext_iff]
      by_cases hrj : r.1 = j.1 <;> by_cases hcj : c.1 = j.1 <;>
        first | (exfalso; omega) | simp [hrj, hcj]
    · by_cases hsub : c.1 + 1 = r.1
      · have ha : (⟨c.1 + 1, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ c.1 = j.1 := by simp
        have hb : (⟨c.1 + 2, by omega⟩ : Fin (m + 2)).1 = j.1 + 1 ↔ r.1 = j.1 := by simp; omega
        simp_rw [ha, hb]; simp only [hsup, hsub, ↓reduceIte, or_true, true_and, Fin.ext_iff]
        by_cases hrj : r.1 = j.1 <;> by_cases hcj : c.1 = j.1 <;>
          first | (exfalso; omega) | simp [hrj, hcj]
      · simp [hsup, hsub]

/-- Symmetry of the parameter derivative matrix `∂L(c²)/∂p_j`. -/
theorem isSymm_collocatedSpatialOpDeriv (m : ℕ) (dz : ℝ) (j : Fin m) :
    (collocatedSpatialOpDeriv m dz j).IsSymm :=
  isSymm_collocatedSpatialOp m dz 0 0 (Pi.single j 1)

/-- Affine decomposition of `collocatedSpatialOp` in terms of its parameter derivatives
`collocatedSpatialOpDeriv`. -/
theorem collocatedSpatialOp_eq_add_sum (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ) :
    collocatedSpatialOp m dz c0Sq cm1Sq p = collocatedSpatialOp m dz c0Sq cm1Sq 0 +
      ∑ j : Fin m, p j • collocatedSpatialOpDeriv m dz j := by
  ext i k
  simpa [Matrix.sum_apply, collocatedSpatialOpDeriv_def] using
    collocatedSpatialOp_entry_eq_affine m dz c0Sq cm1Sq p i k

/-- Directional derivative of `collocatedSpatialOp` along coordinate basis vector `e_j`. -/
theorem fderiv_collocatedSpatialOp_entry (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (j r c : Fin m) :
    fderiv ℝ (fun p' ↦ collocatedSpatialOp m dz c0Sq cm1Sq p' r c) p (Pi.single j 1) =
      collocatedSpatialOpDeriv m dz j r c := by
  let L : (Fin m → ℝ) →L[ℝ] ℝ := ∑ k : Fin m, collocatedSpatialOpDeriv m dz k r c •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k
  have heq : (fun p' : Fin m → ℝ ↦ collocatedSpatialOp m dz c0Sq cm1Sq p' r c) =
      fun p' ↦ collocatedSpatialOp m dz c0Sq cm1Sq 0 r c + L p' := by
    ext p'; rw [collocatedSpatialOp_entry_eq_affine]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [collocatedSpatialOpDeriv_def, mul_comm]
  rw [(by rw [heq]; exact L.hasFDerivAt.const_add _ :
    HasFDerivAt (fun p' ↦ collocatedSpatialOp m dz c0Sq cm1Sq p' r c) L p).fderiv]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Directional parameter derivative `∂A/∂p_j` of the collocated step matrix `A(p)`. -/
theorem fderiv_collocatedStepMatrix_entry (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (j : Fin m) (a b : Fin m ⊕ Fin m) :
    fderiv ℝ (fun p' ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p' a b) p (Pi.single j 1) =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0
        (dt • collocatedSpatialOpDeriv m dz j) 0 a b := by
  cases a with
  | inl i => cases b <;> simp [collocatedStepMatrix_apply]
  | inr i => cases b with
    | inl r =>
      have hd : DifferentiableAt ℝ (fun p' ↦ collocatedSpatialOp m dz c0Sq cm1Sq p' i r) p := by
        rw [show (fun p' : Fin m → ℝ ↦ collocatedSpatialOp m dz c0Sq cm1Sq p' i r) =
          fun p' ↦ collocatedSpatialOp m dz c0Sq cm1Sq 0 i r +
            ∑ k : Fin m, p' k * collocatedSpatialOp m dz 0 0 (Pi.single k 1) i r from
          funext fun p' ↦ collocatedSpatialOp_entry_eq_affine m dz c0Sq cm1Sq p' i r]
        exact ((differentiable_const _).add (Differentiable.fun_sum fun k _ ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).differentiable.mul_const
            _)) p
      rw [show (fun p' ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p' (Sum.inr i) (Sum.inl r)) =
        fun p' ↦ dt * collocatedSpatialOp m dz c0Sq cm1Sq p' i r by
          ext p'; simp [collocatedStepMatrix_apply], (hd.hasFDerivAt.const_mul dt).fderiv,
        smul_apply, smul_eq_mul, fderiv_collocatedSpatialOp_entry]; simp
    | inr r => simp [collocatedStepMatrix_apply]

/-- Parameter Jacobian column of `collocatedStep` at `j : Fin m`: vanishes on displacement rows
and equals `-Δt * (∂L/∂p_j *ᵥ uCurr)` on velocity rows. -/
theorem coordJacobian_collocatedStep_param_col (m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (xNext xCurr : Fin m ⊕ Fin m → ℝ) (p : Fin m → ℝ) (j : Fin m) :
    (fun s ↦ coordJacobian (fun p' ↦ collocatedStep m dt dz c0Sq cm1Sq xNext xCurr p') p s j) =
      Sum.elim (fun _ ↦ 0)
        (fun i ↦ -dt * (collocatedSpatialOpDeriv m dz j *ᵥ fun r ↦ xCurr (Sum.inl r)) i) := by
  ext s
  have hf : HasFDerivAt (fun p' ↦ collocatedStep m dt dz c0Sq cm1Sq xNext xCurr p' s)
      (-∑ b : Fin m ⊕ Fin m, xCurr b •
        fderiv ℝ (fun p' ↦ collocatedStepMatrix m dt dz c0Sq cm1Sq p' s b) p) p := by
    rw [show (fun p' ↦ collocatedStep m dt dz c0Sq cm1Sq xNext xCurr p' s) = fun p' ↦ xNext s -
        ∑ b : Fin m ⊕ Fin m, xCurr b • collocatedStepMatrix m dt dz c0Sq cm1Sq p' s b by
      ext p'; simp [collocatedStep_apply, Matrix.mulVec, dotProduct, mul_comm]]
    exact ((hasFDerivAt_const (xNext s) p).fun_sub (HasFDerivAt.fun_sum fun b _ ↦
      ((contDiff_collocatedStepMatrix_entry m dt dz c0Sq cm1Sq s b).differentiable (by simp)
        p).hasFDerivAt.const_smul (xCurr b))).congr_fderiv (by simp)
  rw [coordJacobian_apply, hf.fderiv, neg_apply, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_collocatedStepMatrix_entry]
  rw [Fintype.sum_sum_type]
  cases s with
  | inl i => simp
  | inr i =>
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.smul_apply, smul_eq_mul, Sum.elim_inr, Matrix.mulVec,
      dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exact reduced parameter gradient `\eqref{eq:grad-collocated}` for any adjoint multiplier `lam`
solving the collocated backward adjoint equation. -/
theorem coordGrad_reduced_collocated_of_adjoint (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (p : Fin m → ℝ) (lam : Fin N → Fin m ⊕ Fin m → ℝ)
    (hJ : DifferentiableAt ℝ (Function.uncurry J)
      (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p, p))
    (hadj : IsFirstOrderAdjoint J (collocatedResidual N m dt dz c0Sq cm1Sq x0)
      (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p) p (Function.uncurry lam))
    (j : Fin m) :
    coordGrad (fun p' ↦ J (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p') p') p j =
      partialGradU J (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p) p j -
        dt * ∑ k : Fin N, (fun i ↦ lam k (Sum.inr i)) ⬝ᵥ
          (collocatedSpatialOpDeriv m dz j *ᵥ
            (fun i ↦ timeMarchPrevState x0
              (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p) k (Sum.inl i))) := by
  let x := collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p
  have hsweep : IsBackwardAdjointSweep
      (fun k ↦ coordJacobian (fun y ↦ collocatedStep m dt dz c0Sq cm1Sq y
        (timeMarchPrevState x0 x k) p) (fun s ↦ x (k, s)))
      (fun k ↦ coordJacobian (fun z ↦ collocatedStep m dt dz c0Sq cm1Sq
        (fun s ↦ x (k, s)) z p) (timeMarchPrevState x0 x k))
      (fun k s ↦ -partialGradX J x p (k, s)) lam := by
    rw [collocatedResidual_def] at hadj
    exact (isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep J _ x0 x p _ fun _ ↦
      collocatedStep_joint_diff m dt dz c0Sq cm1Sq _ _ p).mp hadj
  have hred := congrFun (coordGrad_reduced_timeMarchResidual J
    (fun _ ↦ collocatedStep m dt dz c0Sq cm1Sq) x0
    (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0) p lam
    (Filter.Eventually.of_forall (collocatedResidual_collocatedForwardTraj N m dt dz c0Sq cm1Sq x0))
    hJ (fun _ ↦ differentiableAt_collocatedStep m dt dz c0Sq cm1Sq _ _ p)
    ((differentiable_collocatedForwardTraj N m dt dz c0Sq cm1Sq x0).differentiableAt) hsweep) j
  rw [hred, Pi.add_apply, Finset.sum_apply, sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcol := coordJacobian_collocatedStep_param_col m dt dz c0Sq cm1Sq
    (fun s ↦ x (k, s)) (timeMarchPrevState x0 x k) p j
  simp only [Matrix.transpose_apply]
  have h0 : (∑ a₁ : Fin m, coordJacobian (fun p' ↦ collocatedStep m dt dz c0Sq cm1Sq
      (fun m₁ ↦ collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p (k, m₁))
      (timeMarchPrevState x0 (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p) k) p')
      p (Sum.inl a₁) j * lam k (Sum.inl a₁)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi := congrFun hcol (Sum.inl i); dsimp only [x] at hi; rw [hi]; simp
  rw [h0, zero_add, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrFun hcol (Sum.inr i); dsimp only [x] at hi; rw [hi]
  simp only [Sum.elim_inr]; ring

/-- Exact reduced parameter gradient `\eqref{eq:grad-collocated}` evaluated at the backward sweep
`collocatedAdjointSweep`. -/
theorem coordGrad_reduced_collocated (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (p : Fin m → ℝ)
    (hJ : DifferentiableAt ℝ (Function.uncurry J)
      (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p, p))
    (j : Fin m) :
    let x := collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p
    let lam := collocatedAdjointSweep N m dt dz c0Sq cm1Sq J x p
    coordGrad (fun p' ↦ J (collocatedForwardTraj N m dt dz c0Sq cm1Sq x0 p') p') p j =
      partialGradU J x p j - dt * ∑ k : Fin N, (fun i ↦ lam k (Sum.inr i)) ⬝ᵥ
        (collocatedSpatialOpDeriv m dz j *ᵥ
          (fun i ↦ timeMarchPrevState x0 x k (Sum.inl i))) := by
  intro x lam
  have hadj : IsFirstOrderAdjoint J (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p
      (Function.uncurry lam) := by
    dsimp [lam]; rw [← firstOrderAdjoint_collocatedResidual_eq_sweep N m dt dz c0Sq cm1Sq J x0 x p]
    exact isFirstOrderAdjoint_firstOrderAdjoint
      (isUnit_partialJacX_collocatedResidual N m dt dz c0Sq cm1Sq x0 x p)
  exact coordGrad_reduced_collocated_of_adjoint N m dt dz c0Sq cm1Sq x0 J p lam hJ hadj j

end CollocatedGradient

/-! ### 5. Forward-Euler Modal Amplification (Section 6.3) -/

section ModalAmplification

/-- Discrete modal angular frequency `ω_r = (|c| / Δz) * 2 sin(((r + 1) π) / (2(m + 1)))`
associated with the `r`-th discrete sine mode on a constant-speed string. -/
noncomputable def collocatedModalFreq (m : ℕ) (dz c : ℝ) (r : Fin m) : ℝ :=
  (|c| / dz) * (2 * Real.sin (((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))))

lemma collocatedModalFreq_def (m : ℕ) (dz c : ℝ) (r : Fin m) :
    collocatedModalFreq m dz c r =
      (|c| / dz) * (2 * Real.sin (((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))) := rfl

@[simp, grind =] lemma collocatedModalFreq_apply (m : ℕ) (dz c : ℝ) (r : Fin m) :
    collocatedModalFreq m dz c r =
      (|c| / dz) * (2 * Real.sin (((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))) := rfl

/-- Strict positivity of `collocatedModalFreq` whenever `0 < dz` and `c ≠ 0`. -/
theorem collocatedModalFreq_pos (m : ℕ) {dz c : ℝ} (hdz : 0 < dz) (hc : c ≠ 0) (r : Fin m) :
    0 < collocatedModalFreq m dz c r := by
  rw [collocatedModalFreq_apply]
  have hpos : 0 < ((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) := by positivity
  have hlt : ((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hr : (r.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ r.isLt
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hcabs : 0 < |c| := abs_pos.mpr hc; positivity

/-- Squared frequency identity `ω_r² = c² * (1 / Δz²) * λ_r(T_m)`. -/
theorem collocatedModalFreq_sq (m : ℕ) (dz c : ℝ) (r : Fin m) :
    collocatedModalFreq m dz c r ^ 2 =
      c ^ 2 * ((1 / dz ^ 2) * Matrix.poissonTridiagEig m r) := by
  rw [collocatedModalFreq_apply, Matrix.poissonTridiagEig_def]
  have hsq : |c| ^ 2 = c ^ 2 := sq_abs c
  calc ((|c| / dz) * (2 * Real.sin (((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))))) ^ 2
      = (|c| ^ 2 / dz ^ 2) *
          (4 * Real.sin (((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2) := by ring
    _ = c ^ 2 * ((1 / dz ^ 2) *
          (4 * Real.sin (((r.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2)) := by rw [hsq]; ring

/-- Every discrete sine mode `discreteSineMode m r` is an exact eigenvector of the constant-speed
collocated spatial operator with eigenvalue `-ω_r²`. -/
theorem collocatedSpatialOp_const_mulVec_discreteSineMode (m : ℕ) (dz c : ℝ) (r : Fin m) :
    collocatedSpatialOp m dz (c ^ 2) (c ^ 2) (fun _ ↦ c ^ 2) *ᵥ Matrix.discreteSineMode m r =
      -(collocatedModalFreq m dz c r ^ 2) • Matrix.discreteSineMode m r := by
  rw [collocatedSpatialOp_const, Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_poissonTridiag_discreteSineMode, smul_smul, smul_smul,
    ← Matrix.poissonTridiagEig_def]
  congr 1; rw [collocatedModalFreq_sq]; ring

/-- On a constant-speed string, `collocatedStepMatrix` preserves the `r`-th discrete sine mode
subspace and advances its modal amplitudes `(u₀, v₀)` by `forwardEulerOscillatorStep dt ω_r`. -/
theorem collocatedStepMatrix_const_mulVec_discreteSineMode (m : ℕ) (dt dz c : ℝ) (r : Fin m)
    (u₀ v₀ : ℝ) :
    let ω := collocatedModalFreq m dz c r
    let z₁ := NumericalAnalysis.forwardEulerOscillatorStep dt ω (u₀, v₀)
    collocatedStepMatrix m dt dz (c ^ 2) (c ^ 2) (fun _ ↦ c ^ 2) *ᵥ
        Sum.elim (u₀ • Matrix.discreteSineMode m r) (v₀ • Matrix.discreteSineMode m r) =
      Sum.elim (z₁.1 • Matrix.discreteSineMode m r) (z₁.2 • Matrix.discreteSineMode m r) := by
  intro ω z₁
  rw [collocatedStepMatrix_mulVec, Matrix.mulVec_smul,
    collocatedSpatialOp_const_mulVec_discreteSineMode]
  ext s; cases s with
  | inl i => simp [z₁]; ring
  | inr i =>
    simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z₁,
      NumericalAnalysis.forwardEulerOscillatorStep_snd]
    dsimp only [ω]; ring

/-- Exact `N`-step modal evolution of `collocatedForwardTraj` on a constant-speed string
initialized in the `r`-th discrete sine mode. -/
theorem collocatedForwardTraj_const_discreteSineMode (N m : ℕ) (dt dz c : ℝ) (r : Fin m)
    (u₀ v₀ : ℝ) (k : Fin N) :
    let ω := collocatedModalFreq m dz c r
    let x0 := Sum.elim (u₀ • Matrix.discreteSineMode m r) (v₀ • Matrix.discreteSineMode m r)
    let zk := (NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[k.1 + 1] (u₀, v₀)
    (fun s ↦ collocatedForwardTraj N m dt dz (c ^ 2) (c ^ 2) x0 (fun _ ↦ c ^ 2) (k, s)) =
      Sum.elim (zk.1 • Matrix.discreteSineMode m r) (zk.2 • Matrix.discreteSineMode m r) := by
  intro ω x0 zk
  have hiter : ∀ t : ℕ,
      (fun v ↦ collocatedStepMatrix m dt dz (c ^ 2) (c ^ 2) (fun _ ↦ c ^ 2) *ᵥ v)^[t] x0 =
        Sum.elim
          (((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[t] (u₀, v₀)).1 •
            Matrix.discreteSineMode m r)
          (((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[t] (u₀, v₀)).2 •
            Matrix.discreteSineMode m r) := by
    intro t; induction t with
    | zero => simp [x0]
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        collocatedStepMatrix_const_mulVec_discreteSineMode]
  ext s; rw [collocatedForwardTraj_apply]; exact congrFun (hiter (k.1 + 1)) s

/-- **Strict Forward-Euler Modal Amplification** (Section 6.3): on a
constant-speed string (`0 < dz`, `c ≠ 0`), for any time step `dt ≠ 0`, any sine mode `r : Fin m`,
and any nonzero initial modal amplitude `(u₀, v₀) ≠ (0, 0)`, each step amplifies modal energy
norm by `√(1 + (dt * ω_r)²) > 1`, so after `N > 0` steps both `harmonicEnergy ω_r` and the
discrete wave energy of `collocatedForwardTraj` grow strictly by `(1 + (dt * ω_r)²)^N > 1`. -/
theorem harmonicEnergy_collocated_forwardEuler_strict_growth {N m : ℕ} (hN : 0 < N)
    {dt dz c : ℝ} (hdt : dt ≠ 0) (hdz : 0 < dz) (hc : c ≠ 0) (r : Fin m)
    {u₀ v₀ : ℝ} (hz : (u₀, v₀) ≠ (0, 0)) :
    let ω := collocatedModalFreq m dz c r
    let L := collocatedSpatialOp m dz (c ^ 2) (c ^ 2) (fun _ ↦ c ^ 2)
    let x0 := Sum.elim (u₀ • Matrix.discreteSineMode m r) (v₀ • Matrix.discreteSineMode m r)
    let xN := fun s ↦ collocatedForwardTraj N m dt dz (c ^ 2) (c ^ 2) x0
      (fun _ ↦ c ^ 2) (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, s)
    1 < Real.sqrt (1 + (dt * ω) ^ 2) ∧ 1 < (1 + (dt * ω) ^ 2) ^ N ∧
      NumericalAnalysis.harmonicEnergy ω
          ((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[N] (u₀, v₀)) =
        (1 + (dt * ω) ^ 2) ^ N * NumericalAnalysis.harmonicEnergy ω (u₀, v₀) ∧
      NumericalAnalysis.harmonicEnergy ω (u₀, v₀) <
        NumericalAnalysis.harmonicEnergy ω
          ((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[N] (u₀, v₀)) ∧
      ((1 / 2 : ℝ) * ((fun i ↦ xN (Sum.inl i)) ⬝ᵥ ((-L) *ᵥ (fun i ↦ xN (Sum.inl i))) +
          (fun i ↦ xN (Sum.inr i)) ⬝ᵥ (fun i ↦ xN (Sum.inr i))) = (1 + (dt * ω) ^ 2) ^ N *
          ((1 / 2 : ℝ) * ((u₀ • Matrix.discreteSineMode m r) ⬝ᵥ
              ((-L) *ᵥ (u₀ • Matrix.discreteSineMode m r)) +
            (v₀ • Matrix.discreteSineMode m r) ⬝ᵥ (v₀ • Matrix.discreteSineMode m r)))) ∧
      ((1 / 2 : ℝ) * ((u₀ • Matrix.discreteSineMode m r) ⬝ᵥ
            ((-L) *ᵥ (u₀ • Matrix.discreteSineMode m r)) +
          (v₀ • Matrix.discreteSineMode m r) ⬝ᵥ (v₀ • Matrix.discreteSineMode m r)) <
        (1 / 2 : ℝ) * ((fun i ↦ xN (Sum.inl i)) ⬝ᵥ ((-L) *ᵥ (fun i ↦ xN (Sum.inl i))) +
          (fun i ↦ xN (Sum.inr i)) ⬝ᵥ (fun i ↦ xN (Sum.inr i)))) := by
  intro ω L x0 xN
  have hω : 0 < ω := collocatedModalFreq_pos m hdz hc r
  have hdtω : 0 < (dt * ω) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hdt hω.ne')
  have hstep_gt : 1 < 1 + (dt * ω) ^ 2 := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + (dt * ω) ^ 2) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hstep_gt
  have hpow_gt : 1 < (1 + (dt * ω) ^ 2) ^ N := one_lt_pow₀ hstep_gt hN.ne'
  have hE_eq := NumericalAnalysis.harmonicEnergy_forwardEulerOscillatorStep_iterate dt ω N (u₀, v₀)
  have hne : NumericalAnalysis.harmonicEnergy ω (u₀, v₀) ≠ 0 := by
    rw [ne_eq, NumericalAnalysis.harmonicEnergy_eq_zero_iff hω.ne']; exact hz
  have hE_pos : 0 < NumericalAnalysis.harmonicEnergy ω (u₀, v₀) :=
    lt_of_le_of_ne (NumericalAnalysis.harmonicEnergy_nonneg ω (u₀, v₀)) hne.symm
  have hE_gt : NumericalAnalysis.harmonicEnergy ω (u₀, v₀) < NumericalAnalysis.harmonicEnergy ω
      ((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[N] (u₀, v₀)) := by
    rw [hE_eq]; nlinarith
  have hwave_eq : ∀ a b : ℝ, (1 / 2 : ℝ) * ((a • Matrix.discreteSineMode m r) ⬝ᵥ
      ((-L) *ᵥ (a • Matrix.discreteSineMode m r)) +
      (b • Matrix.discreteSineMode m r) ⬝ᵥ (b • Matrix.discreteSineMode m r)) =
      (((m : ℝ) + 1) / 2) * NumericalAnalysis.harmonicEnergy ω (a, b) := fun a b ↦ by
    have hLmode : (-L) *ᵥ Matrix.discreteSineMode m r = (ω ^ 2) • Matrix.discreteSineMode m r := by
      dsimp [L]
      rw [Matrix.neg_mulVec, collocatedSpatialOp_const_mulVec_discreteSineMode, neg_smul, neg_neg]
    rw [Matrix.mulVec_smul, hLmode, smul_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Matrix.dotProduct_discreteSineMode_self m r, NumericalAnalysis.harmonicEnergy_mk]; ring
  have hxN_eq := collocatedForwardTraj_const_discreteSineMode N m dt dz c r u₀ v₀
    ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  dsimp only at hxN_eq; rw [Nat.sub_add_cancel hN] at hxN_eq
  have hxN_inl : (fun i ↦ xN (Sum.inl i)) = ((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[N]
      (u₀, v₀)).1 • Matrix.discreteSineMode m r := by ext i; exact congrFun hxN_eq (Sum.inl i)
  have hxN_inr : (fun i ↦ xN (Sum.inr i)) = ((NumericalAnalysis.forwardEulerOscillatorStep dt ω)^[N]
      (u₀, v₀)).2 • Matrix.discreteSineMode m r := by ext i; exact congrFun hxN_eq (Sum.inr i)
  have hfull_eq : (1 / 2 : ℝ) * ((fun i ↦ xN (Sum.inl i)) ⬝ᵥ ((-L) *ᵥ (fun i ↦ xN (Sum.inl i))) +
      (fun i ↦ xN (Sum.inr i)) ⬝ᵥ (fun i ↦ xN (Sum.inr i))) = (1 + (dt * ω) ^ 2) ^ N *
      ((1 / 2 : ℝ) * ((u₀ • Matrix.discreteSineMode m r) ⬝ᵥ
          ((-L) *ᵥ (u₀ • Matrix.discreteSineMode m r)) +
        (v₀ • Matrix.discreteSineMode m r) ⬝ᵥ (v₀ • Matrix.discreteSineMode m r))) := by
    rw [hxN_inl, hxN_inr, hwave_eq, hwave_eq, hE_eq]; ring
  have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
  have hfull_lt : (1 / 2 : ℝ) * ((u₀ • Matrix.discreteSineMode m r) ⬝ᵥ
      ((-L) *ᵥ (u₀ • Matrix.discreteSineMode m r)) +
      (v₀ • Matrix.discreteSineMode m r) ⬝ᵥ (v₀ • Matrix.discreteSineMode m r)) <
      (1 / 2 : ℝ) * ((fun i ↦ xN (Sum.inl i)) ⬝ᵥ ((-L) *ᵥ (fun i ↦ xN (Sum.inl i))) +
        (fun i ↦ xN (Sum.inr i)) ⬝ᵥ (fun i ↦ xN (Sum.inr i))) := by
    rw [hfull_eq, hwave_eq]; nlinarith
  exact ⟨hsqrt_gt, hpow_gt, hE_eq, hE_gt, hfull_eq, hfull_lt⟩

end ModalAmplification

/-! ### 6. Concrete `m = 5`, `N = 3` Worked Example Witness -/

section Witness

private lemma pluckedInitialGrid_6_2_1_5 :
    pluckedInitialGrid 6 2 1 5 = ![1 / 2, 1, 3 / 4, 1 / 2, 1 / 4] := by
  ext i; fin_cases i
  · rw [pluckedInitialGrid_apply, pluckedInitialShape_of_le (by norm_num)]; norm_num
  · rw [pluckedInitialGrid_apply, pluckedInitialShape_of_le (by norm_num)]; norm_num
  · rw [pluckedInitialGrid_apply, pluckedInitialShape_of_lt (by norm_num)]; norm_num
  · rw [pluckedInitialGrid_apply, pluckedInitialShape_of_lt (by norm_num)]; norm_num
  · rw [pluckedInitialGrid_apply, pluckedInitialShape_of_lt (by norm_num)]; norm_num

private lemma witness_collocatedForwardTraj_vals :
    let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (pluckedInitialGrid 6 2 1 5) 0
    let p : Fin 5 → ℝ := fun _ ↦ 1
    let x := collocatedForwardTraj 3 5 1 1 1 1 x0 p
    (fun i ↦ x (0, Sum.inl i)) = ![1 / 2, 1, 3 / 4, 1 / 2, 1 / 4] ∧
      (fun i ↦ x (0, Sum.inr i)) = ![0, -3 / 4, 0, 0, 0] ∧
      (fun i ↦ x (1, Sum.inl i)) = ![1 / 2, 1 / 4, 3 / 4, 1 / 2, 1 / 4] ∧
      (fun i ↦ x (1, Sum.inr i)) = ![0, -3 / 2, 0, 0, 0] ∧
      (fun i ↦ x (2, Sum.inl i)) = ![1 / 2, -5 / 4, 3 / 4, 1 / 2, 1 / 4] ∧
      (fun i ↦ x (2, Sum.inr i)) = ![-3 / 4, -3 / 4, -3 / 4, 0, 0] := by
  intro x0 p x
  have hL : ∀ u : Fin 5 → ℝ, collocatedSpatialOp 5 1 1 1 p *ᵥ u = ![u 1 - 2 * u 0,
      u 0 - 2 * u 1 + u 2, u 1 - 2 * u 2 + u 3, u 2 - 2 * u 3 + u 4, u 3 - 2 * u 4] := fun u ↦ by
    ext i; rw [Matrix.mulVec, dotProduct, collocatedSpatialOp_five]
    fin_cases i <;> simp [Fin.sum_univ_five, p] <;> ring
  have hx0_eval : (fun s ↦ x (0, s)) =
      Sum.elim ![1 / 2, 1, 3 / 4, 1 / 2, 1 / 4] ![0, -3 / 4, 0, 0, 0] := by
    ext s; have h0 := congrFun (collocatedForwardTraj_zero (n := 2) 5 1 1 1 1 x0 p) s
    change x (0, s) = (collocatedStepMatrix 5 1 1 1 1 p *ᵥ x0) s at h0
    dsimp only [x0] at h0; rw [h0, pluckedInitialGrid_6_2_1_5, collocatedStepMatrix_mulVec, hL]
    cases s with | inl i => fin_cases i <;> simp | inr i => fin_cases i <;> simp; all_goals norm_num
  have hx1_eval : (fun s ↦ x (1, s)) =
      Sum.elim ![1 / 2, 1 / 4, 3 / 4, 1 / 2, 1 / 4] ![0, -3 / 2, 0, 0, 0] := by
    ext s; have h1 := congrFun (collocatedForwardTraj_succ (n := 2) 5 1 1 1 1 x0 p 0) s
    change x (1, s) = (collocatedStepMatrix 5 1 1 1 1 p *ᵥ fun r ↦ x (0, r)) s at h1
    rw [h1, hx0_eval, collocatedStepMatrix_mulVec, hL]
    cases s with | inl i => fin_cases i <;> simp; norm_num | inr i =>
      fin_cases i <;> simp; all_goals norm_num
  have hx2_eval : (fun s ↦ x (2, s)) =
      Sum.elim ![1 / 2, -5 / 4, 3 / 4, 1 / 2, 1 / 4] ![-3 / 4, -3 / 4, -3 / 4, 0, 0] := by
    ext s; have h2 := congrFun (collocatedForwardTraj_succ (n := 2) 5 1 1 1 1 x0 p 1) s
    change x (2, s) = (collocatedStepMatrix 5 1 1 1 1 p *ᵥ fun r ↦ x (1, r)) s at h2
    rw [h2, hx1_eval, collocatedStepMatrix_mulVec, hL]
    cases s with | inl i => fin_cases i <;> simp; norm_num | inr i =>
      fin_cases i <;> simp; all_goals norm_num
  exact ⟨funext fun i ↦ congrFun hx0_eval (Sum.inl i), funext fun i ↦ congrFun hx0_eval (Sum.inr i),
    funext fun i ↦ congrFun hx1_eval (Sum.inl i), funext fun i ↦ congrFun hx1_eval (Sum.inr i),
    funext fun i ↦ congrFun hx2_eval (Sum.inl i), funext fun i ↦ congrFun hx2_eval (Sum.inr i)⟩

/-- Concrete `m = 5`, `N = 3` worked example witness combining `pluckedInitialGrid 6 2 1 5`,
`quadMisfitObj (sensorObsMatrix 3 5 {1, 3})`, and `firstDiffSmoothness 1`: verifies exact
forward residual `= 0`, `IsUnit` state Jacobian, nonzero adjoint sweep with vanishing terminal
velocity adjoint, exact agreement of the reduced gradient with `\eqref{eq:grad-collocated}` (at
value `7 / 8 ≠ 0`), and strict forward-Euler modal growth on mode `r = 0`. -/
theorem exists_collocatedWave_fin3_fin5_witness :
    let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (pluckedInitialGrid 6 2 1 5) 0
    let p : Fin 5 → ℝ := fun _ ↦ 1
    let S : Finset (Fin 5) := {1, 3}
    let H := sensorObsMatrix 3 5 S
    let d : Fin 3 × {i : Fin 5 // i ∈ S} → ℝ := fun _ ↦ 0
    let J := quadMisfitObj H d 2 (firstDiffSmoothness 1)
    let x := collocatedForwardTraj 3 5 1 1 1 1 x0 p
    let lam := collocatedAdjointSweep 3 5 1 1 1 1 J x p
    let ω := collocatedModalFreq 5 1 1 0
    collocatedResidual 3 5 1 1 1 1 x0 x p = 0 ∧
      IsUnit (partialJacX (collocatedResidual 3 5 1 1 1 1 x0) x p) ∧
      (∀ j : Fin 5, lam (Fin.last 2) (Sum.inr j) = 0) ∧
      lam 0 (Sum.inr 1) = 9 / 4 ∧ lam 0 (Sum.inr 1) ≠ 0 ∧
      (∀ j : Fin 5, coordGrad (fun p' ↦ J (collocatedForwardTraj 3 5 1 1 1 1 x0 p') p') p j =
        partialGradU J x p j - 1 * ∑ k : Fin 3, (fun i ↦ lam k (Sum.inr i)) ⬝ᵥ
          (collocatedSpatialOpDeriv 5 1 j *ᵥ
            (fun i ↦ timeMarchPrevState x0 x k (Sum.inl i)))) ∧
      coordGrad (fun p' ↦ J (collocatedForwardTraj 3 5 1 1 1 1 x0 p') p') p 0 = 7 / 8 ∧
      coordGrad (fun p' ↦ J (collocatedForwardTraj 3 5 1 1 1 1 x0 p') p') p 0 ≠ 0 ∧
      NumericalAnalysis.harmonicEnergy ω (1, 0) < NumericalAnalysis.harmonicEnergy ω
        ((NumericalAnalysis.forwardEulerOscillatorStep 1 ω)^[3] (1, 0)) := by
  intro x0 p S H d J x lam ω
  have hres := collocatedResidual_collocatedForwardTraj 3 5 1 1 1 1 x0 p
  have hunit := isUnit_partialJacX_collocatedResidual 3 5 1 1 1 1 x0 x p
  have hlast := (collocatedAdjointSweep_quadMisfitObj_last 1 1 1 1 S d 2
    (firstDiffSmoothness 1) x p).2.1
  have hJdiff := differentiableAt_quadMisfitObj H d 2 (firstDiffSmoothness 1)
    (differentiable_firstDiffSmoothness 1 p) (x := x)
  have hgrad_eq : ∀ j : Fin 5,
      coordGrad (fun p' ↦ J (collocatedForwardTraj 3 5 1 1 1 1 x0 p') p') p j =
        partialGradU J x p j - 1 * ∑ k : Fin 3, (fun i ↦ lam k (Sum.inr i)) ⬝ᵥ
          (collocatedSpatialOpDeriv 5 1 j *ᵥ
            (fun i ↦ timeMarchPrevState x0 x k (Sum.inl i))) := fun j ↦
    coordGrad_reduced_collocated 3 5 1 1 1 1 x0 J p hJdiff j
  have hxvals := witness_collocatedForwardTraj_vals; dsimp only at hxvals
  have hcomp := collocatedAdjointSweep_components 1 1 1 1 x0 J x p; dsimp only at hcomp
  have hgJ : ∀ k : Fin 3, ∀ i : Fin 5,
      partialGradX J x p (k, Sum.inl i) = if i ∈ S then x (k, Sum.inl i) else 0 := fun k i ↦ by
    dsimp only [J, H]
    by_cases hi : i ∈ S
    · rw [partialGradX_quadMisfitObj_sensor_observed 3 5 S d 2 (firstDiffSmoothness 1) x p k hi]
      simp [hi, d]
    · rw [partialGradX_quadMisfitObj_sensor_unobserved 3 5 S d 2 (firstDiffSmoothness 1) x p k hi]
      simp [hi]
  have hgV : ∀ k : Fin 3, ∀ i : Fin 5, partialGradX J x p (k, Sum.inr i) = 0 := fun k i ↦
    partialGradX_quadMisfitObj_sensor_velocity 3 5 S d 2 (firstDiffSmoothness 1) x p k i
  have h2last : (2 : Fin 3) = Fin.last 2 := rfl
  have hlam2_u : (fun i ↦ lam 2 (Sum.inl i)) = ![0, 5 / 4, 0, -1 / 2, 0] := by
    ext i; have hcomp2 := congrFun hcomp.1.1 i
    change lam (Fin.last 2) (Sum.inl i) = -partialGradX J x p (Fin.last 2, Sum.inl i) at hcomp2
    rw [← h2last] at hcomp2; rw [hcomp2, hgJ 2 i]
    have hx21 : x (2, Sum.inl 1) = -5 / 4 := congrFun hxvals.2.2.2.2.1 1
    have hx23 : x (2, Sum.inl 3) = 1 / 2 := congrFun hxvals.2.2.2.2.1 3
    fin_cases i <;> simp [S, hx21, hx23]; all_goals norm_num
  have hlam1_v : (fun i ↦ lam 1 (Sum.inr i)) = ![0, 5 / 4, 0, -1 / 2, 0] := by
    ext i; have h1 := congrFun (hcomp.2 1).2 i
    change lam 1 (Sum.inr i) = lam (Fin.last 2) (Sum.inr i) +
      1 * lam (Fin.last 2) (Sum.inl i) - partialGradX J x p (1, Sum.inr i) at h1
    have hlast_i := hlast i; change lam (Fin.last 2) (Sum.inr i) = 0 at hlast_i
    rw [h1, hlast_i, hgV 1 i, ← h2last, congrFun hlam2_u i]; fin_cases i <;> simp
  have hlam1_u : (fun i ↦ lam 1 (Sum.inl i)) = ![0, 1, 0, -1, 0] := by
    ext i; have h1 := congrFun (hcomp.2 1).1 i
    change lam 1 (Sum.inl i) = lam (Fin.last 2) (Sum.inl i) +
      1 * (collocatedSpatialOp 5 1 1 1 p *ᵥ fun r ↦ lam (Fin.last 2) (Sum.inr r)) i -
      partialGradX J x p (1, Sum.inl i) at h1
    have hlam2_v0 : (fun r ↦ lam (Fin.last 2) (Sum.inr r)) = 0 := funext hlast
    rw [h1, hlam2_v0, Matrix.mulVec_zero, hgJ 1 i, ← h2last, congrFun hlam2_u i]
    have hx11 : x (1, Sum.inl 1) = 1 / 4 := congrFun hxvals.2.2.1 1
    have hx13 : x (1, Sum.inl 3) = 1 / 2 := congrFun hxvals.2.2.1 3
    fin_cases i <;> simp [S, hx11, hx13]; all_goals norm_num
  have hlam0_v : (fun i ↦ lam 0 (Sum.inr i)) = ![0, 9 / 4, 0, -3 / 2, 0] := by
    ext i; have h0 := congrFun (hcomp.2 0).2 i
    change lam 0 (Sum.inr i) = lam 1 (Sum.inr i) + 1 * lam 1 (Sum.inl i) -
      partialGradX J x p (0, Sum.inr i) at h0
    rw [h0, hgV 0 i, congrFun hlam1_v i, congrFun hlam1_u i]; fin_cases i <;> simp
    all_goals norm_num
  have hlam01 : lam 0 (Sum.inr 1) = 9 / 4 := by simpa using congrFun hlam0_v 1
  have hreg0 : partialGradU J x p 0 = 0 := by
    dsimp only [J]; rw [partialGradU_quadMisfitObj H d 2 (firstDiffSmoothness 1) x
      (differentiable_firstDiffSmoothness 1 p), Pi.smul_apply, coordGrad_firstDiffSmoothness]
    simp [p]
  have hdL0 : ∀ u : Fin 5 → ℝ, (collocatedSpatialOpDeriv 5 1 0 *ᵥ u) =
      ![-u 0 + (1 / 2) * u 1, (1 / 2) * u 0 - (1 / 2) * u 1, 0, 0, 0] := fun u ↦ by
    ext i; rw [Matrix.mulVec, dotProduct]; fin_cases i <;> simp [Fin.sum_univ_five]; ring
  have hprev0 : (fun i ↦ timeMarchPrevState x0 x 0 (Sum.inl i)) =
      ![1 / 2, 1, 3 / 4, 1 / 2, 1 / 4] := by
    ext i; rw [timeMarchPrevState_zero]; exact congrFun pluckedInitialGrid_6_2_1_5 i
  have hprev1 : (fun i ↦ timeMarchPrevState x0 x 1 (Sum.inl i)) =
      ![1 / 2, 1, 3 / 4, 1 / 2, 1 / 4] := by
    ext i; rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, timeMarchPrevState_succ]
    exact congrFun hxvals.1 i
  have hgrad0 :
      coordGrad (fun p' ↦ J (collocatedForwardTraj 3 5 1 1 1 1 x0 p') p') p 0 = 7 / 8 := by
    rw [hgrad_eq 0, hreg0, Fin.sum_univ_three]
    change 0 - 1 * (((fun i ↦ lam 0 (Sum.inr i)) ⬝ᵥ (collocatedSpatialOpDeriv 5 1 0 *ᵥ
      fun i ↦ timeMarchPrevState x0 x 0 (Sum.inl i))) + ((fun i ↦ lam 1 (Sum.inr i)) ⬝ᵥ
      (collocatedSpatialOpDeriv 5 1 0 *ᵥ fun i ↦ timeMarchPrevState x0 x 1 (Sum.inl i))) +
      ((fun i ↦ lam 2 (Sum.inr i)) ⬝ᵥ (collocatedSpatialOpDeriv 5 1 0 *ᵥ
      fun i ↦ timeMarchPrevState x0 x 2 (Sum.inl i)))) = 7 / 8
    have h2zero : (fun i ↦ lam 2 (Sum.inr i)) = 0 := by ext i; rw [h2last]; exact hlast i
    rw [hdL0, hdL0, hlam0_v, hlam1_v, h2zero, zero_dotProduct]
    simp [congrFun hprev0, congrFun hprev1, dotProduct, Fin.sum_univ_five]; norm_num
  have hgrowth := (harmonicEnergy_collocated_forwardEuler_strict_growth (N := 3) (m := 5)
    (by omega) one_ne_zero one_pos one_ne_zero (0 : Fin 5) (u₀ := 1) (v₀ := 0) (by simp)).2.2.2.1
  refine ⟨hres, hunit, hlast, hlam01, by rw [hlam01]; norm_num, hgrad_eq, hgrad0,
    by rw [hgrad0]; norm_num, hgrowth⟩

end Witness

end DiscreteAdjoint

end Papers.arxiv_2610_04789
