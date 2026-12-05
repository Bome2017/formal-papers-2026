/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.DomainAndProblem

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local vs. Global Ellipticity and the Planar Rotational Example

Formalizes the local-versus-global ellipticity remark and Section 3 planar rotational example of
`arXiv:2604.05578`, showing that pointwise nonzero positive semidefiniteness guarantees local
linear elliptic potentials near every point while failing to guarantee a global `C¹` potential
even for smooth bounded matrix fields on domains containing the unit circle, together with a
concrete bridge to `IsGlobalElliptic` and the Section 3 statement-discrepancy counterexamples.

## Main declarations

* `Papers.«arxiv-2604.05578».IsPotentialElliptic`,
  `Papers.«arxiv-2604.05578».exists_linear_potential_pos_nhds_of_posSemidef_ne_zero`,
  `Papers.«arxiv-2604.05578».isPotentialElliptic_of_grad_pos_eigenvector`,
  `Papers.«arxiv-2604.05578».isPotentialElliptic_of_posSemidef_grad_ne_zero_eigenvector`: local
  linear potential existence and gradient-eigenvector sufficiency for potential ellipticity.
* `Papers.«arxiv-2604.05578».rotMatrix`, `Papers.«arxiv-2604.05578».circleProjMatrix`,
  `Papers.«arxiv-2604.05578».radialUnitVec`, `Papers.«arxiv-2604.05578».tangentUnitVec`: planar
  rotation matrix, circle projection matrix `A(θ)`, and radial/tangential unit eigenvectors.
* `Papers.«arxiv-2604.05578».planarRotationalMatrix`,
  `Papers.«arxiv-2604.05578».planarRotationalMatrix_eq_circleProjMatrix`,
  `Papers.«arxiv-2604.05578».contDiff_planarRotationalMatrix`,
  `Papers.«arxiv-2604.05578».planarRotationalMatrix_posSemidef`,
  `Papers.«arxiv-2604.05578».planarRotationalMatrix_ne_zero`,
  `Papers.«arxiv-2604.05578».bddAbove_norm_planarRotationalMatrix`,
  `Papers.«arxiv-2604.05578».radialCutoff`,
  `Papers.«arxiv-2604.05578».not_exists_c1_potential_pos_on_domain_containing_unitCircle`: smooth
  bounded extension `A(x)` on `ℝ²` and obstruction on any domain whose closure contains `∂B_1(0)`.
* `Papers.«arxiv-2604.05578».planarRotationalFactor`,
  `Papers.«arxiv-2604.05578».not_isGlobalElliptic_planarRotationalFactor`: concrete `C^∞` diffusion
  factor showing failure of `IsLimitGlobalElliptic`, `IsGlobalEllipticQuad`, and
  `IsGlobalElliptic`.
* `Papers.«arxiv-2604.05578».counterexample_section3_circle_half_period`,
  `Papers.«arxiv-2604.05578».planarRotationalMatrix_eq_one_on_ball_half`,
  `Papers.«arxiv-2604.05578».not_continuousAt_zero_circleProjMatrix`: compiled-source discrepancies
  counterexamples for Section 3.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 1 (`\label{rem-A-positive}`, `\label{A-positive}`, `\label{A-positive*}`): local vs.
  global ellipticity.
* Section 3 (`\label{example}`, `\label{280326}`): gradient-eigenvector sufficiency and the
  planar rotational counterexample on `∂B_1(0)` and `ℝ²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Local Linear Potentials and Gradient-Eigenvector Sufficiency -/

section LocalAndEigenvector

/-- Global `C¹` potential ellipticity condition `⟪A(x) ∇ s(x), ∇ s(x)⟫_ℝ > 0` on `closure Ω`. -/
def IsPotentialElliptic {N : ℕ} (Ω : Set (SpatialVec N))
    (A : SpatialVec N → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 1 s (closure Ω) ∧
    ∀ x ∈ closure Ω, 0 < ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ

/-- Unfolding equality for `IsPotentialElliptic`. -/
theorem isPotentialElliptic_def {N : ℕ} (Ω : Set (SpatialVec N))
    (A : SpatialVec N → Matrix (Fin N) (Fin N) ℝ) :
    IsPotentialElliptic Ω A = (∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 1 s (closure Ω) ∧
      ∀ x ∈ closure Ω, 0 < ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ) := by
  rw [IsPotentialElliptic]

@[simp, grind =]
theorem isPotentialElliptic_iff {N : ℕ} {Ω : Set (SpatialVec N)}
    {A : SpatialVec N → Matrix (Fin N) (Fin N) ℝ} :
    IsPotentialElliptic Ω A ↔ ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 1 s (closure Ω) ∧
      ∀ x ∈ closure Ω, 0 < ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ := by
  rw [IsPotentialElliptic]

private lemma gradient_inner_left {N : ℕ} (ξ x : SpatialVec N) :
    ∇ (fun z : SpatialVec N ↦ ⟪ξ, z⟫_ℝ) x = ξ := by
  have hfd : HasFDerivAt (fun z : SpatialVec N ↦ ⟪ξ, z⟫_ℝ)
      (InnerProductSpace.toDual ℝ (SpatialVec N) ξ) x :=
    ((innerSL ℝ ξ).hasFDerivAt (x := x)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply])
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma exists_inner_pos_of_posSemidef_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hpsd : A.PosSemidef) (hne : A ≠ 0) :
    ∃ ξ : SpatialVec N, 0 < ⟪Matrix.toEuclideanLin A ξ, ξ⟫_ℝ := by
  have htr_ne : A.trace ≠ 0 := mt hpsd.trace_eq_zero_iff.mp hne
  have htr_pos : 0 < A.trace := lt_of_le_of_ne hpsd.trace_nonneg htr_ne.symm
  have hex : ∃ i : Fin N, 0 < A i i := by
    by_contra! hnonpos
    have hle : A.trace ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnonpos i
    linarith
  obtain ⟨i, hii⟩ := hex
  refine ⟨EuclideanSpace.single i 1, ?_⟩
  rw [EuclideanSpace.inner_single_right]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.ofLp_single]
  rw [Finset.sum_eq_single i]
  · simpa using hii
  · intro b _ hbi; simp [hbi.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- If `A` is continuous on `closure Ω` and takes nonzero positive semidefinite values at every
point of `closure Ω`, then around every `y ∈ closure Ω` there exists a linear function `s_y`
satisfying the strict quadratic positivity condition on `closure Ω` in a neighborhood of `y`. -/
theorem exists_linear_potential_pos_nhds_of_posSemidef_ne_zero {N : ℕ}
    {Ω : Set (SpatialVec N)} {A : SpatialVec N → Matrix (Fin N) (Fin N) ℝ}
    (hA_cont : ContinuousOn A (closure Ω))
    (hA_pos : ∀ x ∈ closure Ω, (A x).PosSemidef ∧ A x ≠ 0) :
    ∀ y ∈ closure Ω, ∃ ξ : SpatialVec N, ∃ U : Set (SpatialVec N), IsOpen U ∧ y ∈ U ∧
      let s : SpatialVec N → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ
      ∀ x ∈ closure Ω ∩ U, 0 < ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ := by
  intro y hy
  obtain ⟨hpsd, hne⟩ := hA_pos y hy
  obtain ⟨ξ, hξ_pos⟩ := exists_inner_pos_of_posSemidef_ne_zero hpsd hne
  let q : SpatialVec N → ℝ := fun x ↦ ⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫_ℝ
  have hq_cont : ContinuousOn q (closure Ω) := by
    have hquad_cont : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦
        ⟪Matrix.toEuclideanLin M ξ, ξ⟫_ℝ := by
      have hid : (fun M : Matrix (Fin N) (Fin N) ℝ ↦ ⟪Matrix.toEuclideanLin M ξ, ξ⟫_ℝ) =
          fun M ↦ ⟪(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M) ξ, ξ⟫_ℝ := rfl
      rw [hid]
      exact (((ContinuousLinearMap.apply ℝ (SpatialVec N) ξ).continuous.comp
        Matrix.continuous_toEuclideanCLM).inner continuous_const)
    exact hquad_cont.comp_continuousOn hA_cont
  have hev : ∀ᶠ x in 𝓝[closure Ω] y, 0 < q x :=
    (hq_cont y hy).eventually (Ioi_mem_nhds hξ_pos)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨ξ, Metric.ball y r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, ?_⟩
  intro s x ⟨hx_cl, hx_ball⟩
  have hx_pos : 0 < q x := hr_sub (Metric.mem_ball.mp hx_ball) hx_cl
  simpa only [s, gradient_inner_left] using hx_pos

/-- If `s` is `C¹` on an open neighborhood of `closure Ω` and at every point `x ∈ closure Ω`,
`∇ s x` is a nonzero eigenvector of `A x` with positive eigenvalue `λ x > 0`, then `s` satisfies
the strict quadratic positivity condition on `closure Ω`. -/
theorem isPotentialElliptic_of_grad_pos_eigenvector {N : ℕ}
    {Ω : Set (SpatialVec N)} {A : SpatialVec N → Matrix (Fin N) (Fin N) ℝ}
    {s : SpatialVec N → ℝ} {lam : SpatialVec N → ℝ}
    (hs : IsContDiffOnClosure 1 s (closure Ω))
    (heig : ∀ x ∈ closure Ω,
      Matrix.toEuclideanLin (A x) (∇ s x) = lam x • ∇ s x ∧ 0 < lam x ∧ ∇ s x ≠ 0) :
    IsPotentialElliptic Ω A ∧
      ∀ x ∈ closure Ω, 0 < ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ := by
  have hpos : ∀ x ∈ closure Ω, 0 < ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ := by
    intro x hx
    obtain ⟨hAx, hlam, hgrad⟩ := heig x hx
    rw [hAx, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos hlam (pow_pos (norm_pos_iff.mpr hgrad) 2)
  exact ⟨isPotentialElliptic_iff.mpr ⟨s, hs, hpos⟩, hpos⟩

/-- If `A x` is positive semidefinite on `closure Ω`, `s` is `C¹` on an open neighborhood of
`closure Ω`, and `∇ s x` is a nonzero eigenvector of `A x` with nonzero eigenvalue `λ x ≠ 0` at
every `x ∈ closure Ω`, then `λ x > 0` on `closure Ω` and `s` satisfies the strict quadratic
positivity condition. -/
theorem isPotentialElliptic_of_posSemidef_grad_ne_zero_eigenvector {N : ℕ}
    {Ω : Set (SpatialVec N)} {A : SpatialVec N → Matrix (Fin N) (Fin N) ℝ}
    {s : SpatialVec N → ℝ} {lam : SpatialVec N → ℝ}
    (hA_psd : ∀ x ∈ closure Ω, (A x).PosSemidef)
    (hs : IsContDiffOnClosure 1 s (closure Ω))
    (heig : ∀ x ∈ closure Ω,
      Matrix.toEuclideanLin (A x) (∇ s x) = lam x • ∇ s x ∧ lam x ≠ 0 ∧ ∇ s x ≠ 0) :
    (∀ x ∈ closure Ω, 0 < lam x) ∧ IsPotentialElliptic Ω A := by
  have hlam_pos : ∀ x ∈ closure Ω, 0 < lam x := by
    intro x hx
    obtain ⟨hAx, hne, hgrad⟩ := heig x hx
    have hnn : 0 ≤ ⟪Matrix.toEuclideanLin (A x) (∇ s x), ∇ s x⟫_ℝ := by
      simpa [RCLike.re_to_real] using
        (Matrix.isPositive_toEuclideanLin_iff.mpr (hA_psd x hx)).re_inner_nonneg_left (∇ s x)
    rw [hAx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnn
    have hsq : 0 < ‖∇ s x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hgrad) 2
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnn hsq) hne.symm
  refine ⟨hlam_pos, (isPotentialElliptic_of_grad_pos_eigenvector (lam := lam) hs fun x hx ↦ ?_).1⟩
  obtain ⟨hAx, _, hgrad⟩ := heig x hx
  exact ⟨hAx, hlam_pos x hx, hgrad⟩

end LocalAndEigenvector

/-! ### Section 2: Planar Rotational Matrices and the Unit Circle Obstruction -/

section PlanarRotationalCircle

/-- Planar rotation matrix `R(θ)` in `ℝ²`. -/
def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Unfolding equality for `rotMatrix`. -/
theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  rw [rotMatrix]

@[simp, grind =]
theorem rotMatrix_apply_zero_zero (θ : ℝ) : rotMatrix θ 0 0 = Real.cos θ := by
  rw [rotMatrix_def]; rfl

@[simp, grind =]
theorem rotMatrix_apply_zero_one (θ : ℝ) : rotMatrix θ 0 1 = -Real.sin θ := by
  rw [rotMatrix_def]; rfl

@[simp, grind =]
theorem rotMatrix_apply_one_zero (θ : ℝ) : rotMatrix θ 1 0 = Real.sin θ := by
  rw [rotMatrix_def]; rfl

@[simp, grind =]
theorem rotMatrix_apply_one_one (θ : ℝ) : rotMatrix θ 1 1 = Real.cos θ := by
  rw [rotMatrix_def]; rfl

/-- Orthogonality identity `R(θ) R(θ)ᵀ = I₂`. -/
theorem rotMatrix_mul_transpose (θ : ℝ) : rotMatrix θ * (rotMatrix θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, rotMatrix_apply_zero_zero, rotMatrix_apply_zero_one,
      rotMatrix_apply_one_zero, rotMatrix_apply_one_one, Matrix.one_apply, Fin.reduceEq,
      ↓reduceIte]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Orthogonality identity `R(θ)ᵀ R(θ) = I₂`. -/
theorem rotMatrix_transpose_mul (θ : ℝ) : (rotMatrix θ)ᵀ * rotMatrix θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, rotMatrix_apply_zero_zero, rotMatrix_apply_zero_one,
      rotMatrix_apply_one_zero, rotMatrix_apply_one_one, Matrix.one_apply, Fin.reduceEq,
      ↓reduceIte]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- The inverse of `rotMatrix θ` equals its transpose. -/
theorem rotMatrix_inv (θ : ℝ) : (rotMatrix θ)⁻¹ = (rotMatrix θ)ᵀ :=
  Matrix.inv_eq_right_inv (rotMatrix_mul_transpose θ)

/-- Tangential rank-one projection matrix `A(θ) = R(θ) diag(0, 1) R(θ)ᵀ` on `∂B_1(0)`. -/
def circleProjMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMatrix θ * Matrix.of ![![0, 0], ![0, 1]] * (rotMatrix θ)ᵀ

/-- Unfolding equality for `circleProjMatrix`. -/
theorem circleProjMatrix_def (θ : ℝ) :
    circleProjMatrix θ = rotMatrix θ * Matrix.of ![![0, 0], ![0, 1]] * (rotMatrix θ)ᵀ := by
  rw [circleProjMatrix]

/-- Expresses `circleProjMatrix θ` via `(rotMatrix θ)⁻¹`. -/
theorem circleProjMatrix_eq_mul_inv (θ : ℝ) :
    circleProjMatrix θ = rotMatrix θ * Matrix.of ![![0, 0], ![0, 1]] * (rotMatrix θ)⁻¹ := by
  rw [circleProjMatrix_def, rotMatrix_inv]

@[simp, grind =]
theorem circleProjMatrix_apply_zero_zero (θ : ℝ) :
    circleProjMatrix θ 0 0 = Real.sin θ ^ 2 := by
  rw [circleProjMatrix_def]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp, grind =]
theorem circleProjMatrix_apply_zero_one (θ : ℝ) :
    circleProjMatrix θ 0 1 = -(Real.sin θ * Real.cos θ) := by
  rw [circleProjMatrix_def]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem circleProjMatrix_apply_one_zero (θ : ℝ) :
    circleProjMatrix θ 1 0 = -(Real.sin θ * Real.cos θ) := by
  rw [circleProjMatrix_def]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp, grind =]
theorem circleProjMatrix_apply_one_one (θ : ℝ) :
    circleProjMatrix θ 1 1 = Real.cos θ ^ 2 := by
  rw [circleProjMatrix_def]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Symmetry of `circleProjMatrix θ`. -/
theorem circleProjMatrix_isSymm (θ : ℝ) : (circleProjMatrix θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive semidefiniteness of `circleProjMatrix θ`. -/
theorem circleProjMatrix_posSemidef (θ : ℝ) : (circleProjMatrix θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (circleProjMatrix_isSymm θ) fun x ↦ ?_
  have hid : star x ⬝ᵥ circleProjMatrix θ *ᵥ x = (-Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      circleProjMatrix_apply_zero_zero, circleProjMatrix_apply_zero_one,
      circleProjMatrix_apply_one_zero, circleProjMatrix_apply_one_one]
    ring
  rw [hid]; exact sq_nonneg _

/-- Non-vanishing of `circleProjMatrix θ`. -/
theorem circleProjMatrix_ne_zero (θ : ℝ) : circleProjMatrix θ ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
  simp only [circleProjMatrix_apply_zero_zero, circleProjMatrix_apply_one_one, Matrix.zero_apply]
    at h00 h11
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Radial unit vector `v(θ) = (cos θ, sin θ)` at angle `θ`. -/
def radialUnitVec (θ : ℝ) : SpatialVec 2 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Unfolding equality for `radialUnitVec`. -/
theorem radialUnitVec_def (θ : ℝ) :
    radialUnitVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rw [radialUnitVec]

@[simp, grind =]
theorem radialUnitVec_apply_zero (θ : ℝ) : radialUnitVec θ 0 = Real.cos θ := by
  rw [radialUnitVec_def]; rfl

@[simp, grind =]
theorem radialUnitVec_apply_one (θ : ℝ) : radialUnitVec θ 1 = Real.sin θ := by
  rw [radialUnitVec_def]; rfl

/-- Tangential unit vector `w(θ) = (-sin θ, cos θ)` at angle `θ`. -/
def tangentUnitVec (θ : ℝ) : SpatialVec 2 :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Unfolding equality for `tangentUnitVec`. -/
theorem tangentUnitVec_def (θ : ℝ) :
    tangentUnitVec θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by
  rw [tangentUnitVec]

@[simp, grind =]
theorem tangentUnitVec_apply_zero (θ : ℝ) : tangentUnitVec θ 0 = -Real.sin θ := by
  rw [tangentUnitVec_def]; rfl

@[simp, grind =]
theorem tangentUnitVec_apply_one (θ : ℝ) : tangentUnitVec θ 1 = Real.cos θ := by
  rw [tangentUnitVec_def]; rfl

/-- Evaluation of `radialUnitVec` at `θ = 0`. -/
theorem radialUnitVec_zero : radialUnitVec 0 = WithLp.toLp 2 ![1, 0] := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- Evaluation of `radialUnitVec` at `θ = π`. -/
theorem radialUnitVec_pi : radialUnitVec Real.pi = WithLp.toLp 2 ![-1, 0] := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- `2π`-periodicity identity `radialUnitVec (2 * π) = radialUnitVec 0`. -/
theorem radialUnitVec_two_mul_pi : radialUnitVec (2 * Real.pi) = radialUnitVec 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- Evaluation of `radialUnitVec` at `θ = π / 2`. -/
theorem radialUnitVec_pi_div_two : radialUnitVec (Real.pi / 2) = WithLp.toLp 2 ![0, 1] := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- Unit norm of `radialUnitVec θ`. -/
theorem norm_radialUnitVec (θ : ℝ) : ‖radialUnitVec θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [radialUnitVec_apply_zero, radialUnitVec_apply_one, Real.norm_eq_abs, sq_abs, one_pow]
  rw [Real.cos_sq_add_sin_sq]

/-- Unit norm of `tangentUnitVec θ`. -/
theorem norm_tangentUnitVec (θ : ℝ) : ‖tangentUnitVec θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [tangentUnitVec_apply_zero, tangentUnitVec_apply_one, Real.norm_eq_abs, sq_abs,
    neg_sq, one_pow]
  rw [add_comm, Real.cos_sq_add_sin_sq]

/-- Non-vanishing of `radialUnitVec θ`. -/
theorem radialUnitVec_ne_zero (θ : ℝ) : radialUnitVec θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_radialUnitVec]; exact one_ne_zero)

/-- Non-vanishing of `tangentUnitVec θ`. -/
theorem tangentUnitVec_ne_zero (θ : ℝ) : tangentUnitVec θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_tangentUnitVec]; exact one_ne_zero)

/-- Orthogonality of `radialUnitVec θ` and `tangentUnitVec θ`. -/
theorem inner_radialUnitVec_tangentUnitVec (θ : ℝ) :
    ⟪radialUnitVec θ, tangentUnitVec θ⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    radialUnitVec_apply_zero, radialUnitVec_apply_one, tangentUnitVec_apply_zero,
    tangentUnitVec_apply_one]
  ring

/-- Derivative of `radialUnitVec` with respect to `θ` equals `tangentUnitVec θ`. -/
theorem hasDerivAt_radialUnitVec (θ : ℝ) : HasDerivAt radialUnitVec (tangentUnitVec θ) θ := by
  let e₀ : SpatialVec 2 := EuclideanSpace.single 0 1
  let e₁ : SpatialVec 2 := EuclideanSpace.single 1 1
  have hrad : radialUnitVec = fun t : ℝ ↦ Real.cos t • e₀ + Real.sin t • e₁ := by
    ext t i; fin_cases i <;> simp [e₀, e₁]
  have htan : tangentUnitVec θ = (-Real.sin θ) • e₀ + Real.cos θ • e₁ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hrad, htan]
  exact ((Real.hasDerivAt_cos θ).smul_const e₀).add ((Real.hasDerivAt_sin θ).smul_const e₁)

/-- Action of `circleProjMatrix θ` as orthogonal projection onto `tangentUnitVec θ`. -/
theorem toEuclideanLin_circleProjMatrix_apply (θ : ℝ) (p : SpatialVec 2) :
    Matrix.toEuclideanLin (circleProjMatrix θ) p = ⟪tangentUnitVec θ, p⟫_ℝ • tangentUnitVec θ := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.mulVec, dotProduct]
  fin_cases i <;> simp <;> ring

/-- `radialUnitVec θ` is an eigenvector of `circleProjMatrix θ` with eigenvalue `0`. -/
theorem toEuclideanLin_circleProjMatrix_radialUnitVec (θ : ℝ) :
    Matrix.toEuclideanLin (circleProjMatrix θ) (radialUnitVec θ) = 0 := by
  rw [toEuclideanLin_circleProjMatrix_apply, real_inner_comm, inner_radialUnitVec_tangentUnitVec,
    zero_smul]

/-- `tangentUnitVec θ` is an eigenvector of `circleProjMatrix θ` with eigenvalue `1`. -/
theorem toEuclideanLin_circleProjMatrix_tangentUnitVec (θ : ℝ) :
    Matrix.toEuclideanLin (circleProjMatrix θ) (tangentUnitVec θ) = tangentUnitVec θ := by
  rw [toEuclideanLin_circleProjMatrix_apply, real_inner_self_eq_norm_sq, norm_tangentUnitVec,
    one_pow, one_smul]

/-- Quadratic form of `circleProjMatrix θ` equals `⟪tangentUnitVec θ, p⟫_ℝ ^ 2`. -/
theorem inner_toEuclideanLin_circleProjMatrix (θ : ℝ) (p : SpatialVec 2) :
    ⟪Matrix.toEuclideanLin (circleProjMatrix θ) p, p⟫_ℝ = ⟪tangentUnitVec θ, p⟫_ℝ ^ 2 := by
  rw [toEuclideanLin_circleProjMatrix_apply, real_inner_smul_left, real_inner_comm p, sq]

/-- Every unit vector in `SpatialVec 2` has the form `radialUnitVec θ` for some angle `θ : ℝ`. -/
theorem exists_theta_eq_radialUnitVec_of_norm_eq_one {x : SpatialVec 2} (hx : ‖x‖ = 1) :
    ∃ θ : ℝ, x = radialUnitVec θ := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      have h1 : ‖z‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [h1, ← h2, hx, one_pow]
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  refine ⟨Complex.arg z, ?_⟩
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · simp [Complex.cos_arg hz_ne, hz_norm, z]
  · simp [Complex.sin_arg z, hz_norm, z]

/-- Every `C¹` function on an open neighborhood of the unit circle `∂B_1(0)` has a point
`x(θ₀)` (`θ₀ ∈ (0, 2π)`) where `∇ s (x(θ₀))` is orthogonal to `w(θ₀)` (hence radial) and lies in
the kernel of `A(θ₀)`. -/
theorem exists_theta_inner_tangentUnitVec_eq_zero_of_isContDiffOnClosure
    {s : SpatialVec 2 → ℝ} (hs : IsContDiffOnClosure 1 s (Metric.sphere (0 : SpatialVec 2) 1)) :
    ∃ θ₀ ∈ Ioo 0 (2 * Real.pi),
      ⟪∇ s (radialUnitVec θ₀), tangentUnitVec θ₀⟫_ℝ = 0 ∧
      (∃ r : ℝ, ∇ s (radialUnitVec θ₀) = r • radialUnitVec θ₀) ∧
      Matrix.toEuclideanLin (circleProjMatrix θ₀) (∇ s (radialUnitVec θ₀)) = 0 := by
  obtain ⟨U, hU_open, hsub, hsU⟩ := isContDiffOnClosure_iff.mp hs
  have hmem : ∀ θ : ℝ, radialUnitVec θ ∈ U := fun θ ↦
    hsub (mem_sphere_zero_iff_norm.mpr (norm_radialUnitVec θ))
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (s ∘ radialUnitVec) (⟪∇ s (radialUnitVec θ), tangentUnitVec θ⟫_ℝ) θ := by
    intro θ
    have hdiff : DifferentiableAt ℝ s (radialUnitVec θ) :=
      (hsU.contDiffAt (hU_open.mem_nhds (hmem θ))).differentiableAt one_ne_zero
    have hfd : HasFDerivAt s (InnerProductSpace.toDual ℝ (SpatialVec 2) (∇ s (radialUnitVec θ)))
        (radialUnitVec θ) := hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    simpa [InnerProductSpace.toDual_apply_apply] using
      hfd.comp_hasDerivAt θ (hasDerivAt_radialUnitVec θ)
  have hcont : ContinuousOn (s ∘ radialUnitVec) (Icc 0 (2 * Real.pi)) :=
    fun θ _ ↦ (hderiv θ).continuousAt.continuousWithinAt
  have hper : (s ∘ radialUnitVec) 0 = (s ∘ radialUnitVec) (2 * Real.pi) := by
    simp [radialUnitVec_two_mul_pi]
  obtain ⟨θ₀, hθ₀, hzero⟩ := exists_hasDerivAt_eq_zero (by positivity : (0 : ℝ) < 2 * Real.pi)
    hcont hper fun θ _ ↦ hderiv θ
  refine ⟨θ₀, hθ₀, hzero, ?_, ?_⟩
  · let g := ∇ s (radialUnitVec θ₀)
    have hg : ∇ s (radialUnitVec θ₀) = g := rfl
    rw [hg]
    refine ⟨⟪g, radialUnitVec θ₀⟫_ℝ, ?_⟩
    have horth : -Real.sin θ₀ * g 0 + Real.cos θ₀ * g 1 = 0 := by
      have hz : ⟪g, tangentUnitVec θ₀⟫_ℝ = 0 := hzero
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hz
      simp only [RCLike.inner_apply, conj_trivial, tangentUnitVec_apply_zero,
        tangentUnitVec_apply_one] at hz
      linarith
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        radialUnitVec_apply_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, radialUnitVec_apply_one]
      linear_combination -(g 0) * Real.cos_sq_add_sin_sq θ₀ - Real.sin θ₀ * horth
    · simp only [Fin.mk_one, Fin.isValue, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        radialUnitVec_apply_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, radialUnitVec_apply_zero]
      linear_combination -(g 1) * Real.cos_sq_add_sin_sq θ₀ + Real.cos θ₀ * horth
  · rw [toEuclideanLin_circleProjMatrix_apply, real_inner_comm, hzero, zero_smul]

end PlanarRotationalCircle

/-! ### Section 3: Smooth Global Extension on `ℝ²` and Global Potential Obstruction -/

section PlanarRotationalGlobal

/-- Smooth global planar extension `A(x) = I₂ + ((χ ‖x‖ - 1) / ‖x‖²) (x ⊗ x)` agreeing with
`R(θ) diag(χ(r), 1) R(θ)ᵀ` for `x = r(cos θ, sin θ)` (`r > 0`) and with `I₂` at `x = 0`. -/
def planarRotationalMatrix (χ : ℝ → ℝ) (x : SpatialVec 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + ((χ ‖x‖ - 1) / ‖x‖ ^ 2) • Matrix.of fun i j : Fin 2 ↦ x i * x j

/-- Unfolding equality for `planarRotationalMatrix`. -/
theorem planarRotationalMatrix_def (χ : ℝ → ℝ) (x : SpatialVec 2) :
    planarRotationalMatrix χ x =
      1 + ((χ ‖x‖ - 1) / ‖x‖ ^ 2) • Matrix.of fun i j : Fin 2 ↦ x i * x j := by
  rw [planarRotationalMatrix]

@[simp]
theorem planarRotationalMatrix_zero (χ : ℝ → ℝ) : planarRotationalMatrix χ 0 = 1 := by
  rw [planarRotationalMatrix_def]
  have hzero : Matrix.of (fun i j : Fin 2 ↦ (0 : SpatialVec 2) i * (0 : SpatialVec 2) j) = 0 := by
    ext i j; simp
  rw [hzero, smul_zero, add_zero]

/-- On `B_{1/2}(0)`, `planarRotationalMatrix χ` equals the identity matrix whenever `χ = 1` on
`(-∞, 1/2)`. -/
theorem planarRotationalMatrix_eq_one_of_norm_lt_half {χ : ℝ → ℝ}
    (hχ : ∀ r < 1 / 2, χ r = 1) {x : SpatialVec 2} (hx : ‖x‖ < 1 / 2) :
    planarRotationalMatrix χ x = 1 := by
  rw [planarRotationalMatrix_def, hχ ‖x‖ hx, sub_self, zero_div, zero_smul, add_zero]

/-- Polar-coordinate factorization `planarRotationalMatrix χ (r • radialUnitVec θ) =
R(θ) diag(χ(r), 1) R(θ)ᵀ` for `r > 0`. -/
theorem planarRotationalMatrix_smul_radialUnitVec (χ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    planarRotationalMatrix χ (r • radialUnitVec θ) =
      rotMatrix θ * Matrix.of ![![χ r, 0], ![0, 1]] * (rotMatrix θ)ᵀ := by
  have hnorm : ‖r • radialUnitVec θ‖ = r := by
    rw [norm_smul, norm_radialUnitVec, mul_one, Real.norm_of_nonneg hr.le]
  rw [planarRotationalMatrix_def, hnorm]
  ext i j
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, PiLp.smul_apply, radialUnitVec_apply_zero,
      radialUnitVec_apply_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      rotMatrix_apply_zero_zero, rotMatrix_apply_zero_one, rotMatrix_apply_one_zero,
      rotMatrix_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq,
      ↓reduceIte] <;>
    field_simp [hr2]
  · linear_combination -Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination -Real.cos_sq_add_sin_sq θ

/-- Restriction of `planarRotationalMatrix χ` to `radialUnitVec θ` when `χ 1 = 0`. -/
theorem planarRotationalMatrix_radialUnitVec {χ : ℝ → ℝ} (hχ : χ 1 = 0) (θ : ℝ) :
    planarRotationalMatrix χ (radialUnitVec θ) = circleProjMatrix θ := by
  have h := planarRotationalMatrix_smul_radialUnitVec χ zero_lt_one θ
  rw [one_smul, hχ, ← circleProjMatrix_def] at h
  exact h

/-- On the unit sphere `‖x‖ = 1`, when `χ 1 = 0`, `planarRotationalMatrix χ x` equals
`circleProjMatrix θ` for the angle `θ` with `x = radialUnitVec θ`. -/
theorem planarRotationalMatrix_eq_circleProjMatrix {χ : ℝ → ℝ} (hχ : χ 1 = 0)
    {x : SpatialVec 2} (hx : x ∈ Metric.sphere (0 : SpatialVec 2) 1) :
    ∃ θ : ℝ, x = radialUnitVec θ ∧ planarRotationalMatrix χ x = circleProjMatrix θ := by
  obtain ⟨θ, rfl⟩ := exists_theta_eq_radialUnitVec_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hx)
  exact ⟨θ, rfl, planarRotationalMatrix_radialUnitVec hχ θ⟩

/-- Symmetry of `planarRotationalMatrix χ x` for every `x : SpatialVec 2`. -/
theorem planarRotationalMatrix_isSymm (χ : ℝ → ℝ) (x : SpatialVec 2) :
    (planarRotationalMatrix χ x).IsSymm := by
  rw [planarRotationalMatrix_def]
  ext i j
  simp [Matrix.add_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Positive semidefiniteness of `planarRotationalMatrix χ x` when `0 ≤ χ ‖x‖`. -/
theorem planarRotationalMatrix_posSemidef {χ : ℝ → ℝ} {x : SpatialVec 2} (hχ : 0 ≤ χ ‖x‖) :
    (planarRotationalMatrix χ x).PosSemidef := by
  by_cases hx : x = 0
  · subst hx; rw [planarRotationalMatrix_zero]; exact Matrix.PosSemidef.one
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (planarRotationalMatrix_isSymm χ x)
      fun y ↦ ?_
    have hr2_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hid : star y ⬝ᵥ planarRotationalMatrix χ x *ᵥ y =
        ((x 0 * y 1 - x 1 * y 0) ^ 2 + χ ‖x‖ * (x 0 * y 0 + x 1 * y 1) ^ 2) / ‖x‖ ^ 2 := by
      rw [planarRotationalMatrix_def]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, zero_add]
      field_simp [hr2_pos.ne']
      rw [hnorm_sq]; ring
    rw [hid]
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hχ (sq_nonneg _))) hr2_pos.le

/-- At every point `x : SpatialVec 2`, `1` is an eigenvalue of `planarRotationalMatrix χ x`. -/
theorem planarRotationalMatrix_has_eigenvalue_one (χ : ℝ → ℝ) (x : SpatialVec 2) :
    ∃ v : SpatialVec 2, v ≠ 0 ∧ Matrix.toEuclideanLin (planarRotationalMatrix χ x) v = v := by
  by_cases hx : x = 0
  · refine ⟨WithLp.toLp 2 ![1, 0], ?_, ?_⟩
    · intro h0
      have := congrArg (fun u : SpatialVec 2 ↦ u 0) h0
      simp at this
    · subst hx
      rw [planarRotationalMatrix_zero]
      apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toEuclideanLin]
  · let v : SpatialVec 2 := WithLp.toLp 2 ![-x 1, x 0]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hx
      apply WithLp.ofLp_injective 2; ext i
      have h0 := congrArg (fun u : SpatialVec 2 ↦ u 0) hv0
      have h1 := congrArg (fun u : SpatialVec 2 ↦ u 1) hv0
      simp only [v, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      fin_cases i
      · exact h1
      · change x 1 = 0; linarith
    refine ⟨v, hv_ne, ?_⟩
    rw [planarRotationalMatrix_def]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, zero_add,
        v, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring

/-- Non-vanishing of `planarRotationalMatrix χ x` at every point `x : SpatialVec 2`. -/
theorem planarRotationalMatrix_ne_zero (χ : ℝ → ℝ) (x : SpatialVec 2) :
    planarRotationalMatrix χ x ≠ 0 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := planarRotationalMatrix_has_eigenvalue_one χ x
  intro h0
  rw [h0, map_zero, LinearMap.zero_apply] at hv_eig
  exact hv_ne hv_eig.symm

/-- Frobenius norm squared of `planarRotationalMatrix χ x` equals `χ ‖x‖ ^ 2 + 1` for `x ≠ 0`. -/
theorem norm_sq_planarRotationalMatrix_of_ne_zero (χ : ℝ → ℝ) {x : SpatialVec 2} (hx : x ≠ 0) :
    ‖planarRotationalMatrix χ x‖ ^ 2 = χ ‖x‖ ^ 2 + 1 := by
  have hnn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖planarRotationalMatrix χ x i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one,
    Real.rpow_two, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  have hr2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  rw [planarRotationalMatrix_def]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add]
  field_simp [hr2]
  have hsq4 : (x 0 ^ 2 + x 1 ^ 2) ^ 2 = ‖x‖ ^ 4 := by rw [← hnorm_sq]; ring
  linear_combination (χ ‖x‖ - 1) ^ 2 * hsq4 + 2 * ‖x‖ ^ 2 * (χ ‖x‖ - 1) * hnorm_sq.symm

/-- Uniform Frobenius norm bound on `planarRotationalMatrix χ` across `ℝ²` whenever `χ` is
continuous on `[0, 1]` and vanishes on `[1, ∞)`. -/
theorem bddAbove_norm_planarRotationalMatrix {χ : ℝ → ℝ}
    (hχ_cont : ContinuousOn χ (Icc 0 1)) (hχ_zero : ∀ r ≥ 1, χ r = 0) :
    ∃ C > 0, ∀ x : SpatialVec 2, ‖planarRotationalMatrix χ x‖ ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ_cont
  let C : ℝ := Real.sqrt (max (M ^ 2 + 1) 2)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [planarRotationalMatrix_zero]
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
      have hc := congrArg (fun y : NNReal ↦ (y : ℝ))
        (Matrix.frobenius_nnNorm_one (n := Fin 2) (α := ℝ))
      simpa [NNReal.coe_mul] using hc
    rw [h1]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  · rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarRotationalMatrix_of_ne_zero χ hx]
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ (le_max_left _ _)
    rcases le_or_gt ‖x‖ 1 with hle | hgt
    · have hbd : |χ ‖x‖| ≤ M := by
        simpa [Real.norm_eq_abs] using hM ‖x‖ ⟨norm_nonneg x, hle⟩
      have hsq : χ ‖x‖ ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (χ ‖x‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      linarith
    · rw [hχ_zero ‖x‖ hgt.le, zero_pow two_ne_zero, zero_add]
      nlinarith [sq_nonneg M]

/-- Smoothness of `planarRotationalMatrix χ` on all of `ℝ²` whenever `χ` is `C^n` and equals `1`
on `(-∞, 1/2)`. -/
theorem contDiff_planarRotationalMatrix {n : ℕ∞} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ n χ) (hχ_one : ∀ r < 1 / 2, χ r = 1) :
    ContDiff ℝ n (planarRotationalMatrix χ) := by
  let outerProd : SpatialVec 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ Matrix.of fun i j : Fin 2 ↦ x i * x j
  have houter_eq : outerProd = fun x : SpatialVec 2 ↦
      ∑ i : Fin 2, ∑ j : Fin 2, (x i * x j) • Matrix.single i j (1 : ℝ) := by
    ext x a b
    simp only [outerProd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  have houter_cd : ContDiff ℝ n outerProd := by
    rw [houter_eq]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have hi : ContDiff ℝ n (fun x : SpatialVec 2 ↦ x i) :=
      (EuclideanSpace.proj i : StrongDual ℝ (SpatialVec 2)).contDiff
    have hj : ContDiff ℝ n (fun x : SpatialVec 2 ↦ x j) :=
      (EuclideanSpace.proj j : StrongDual ℝ (SpatialVec 2)).contDiff
    exact (hi.mul hj).smul contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ (1 / 2) with hx | hx
  · have hev : planarRotationalMatrix χ =ᶠ[𝓝 x] fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      exact planarRotationalMatrix_eq_one_of_norm_lt_half hχ_one (mem_ball_zero_iff.mp hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hnorm_cd : ContDiffAt ℝ n (fun y : SpatialVec 2 ↦ ‖y‖) x := contDiffAt_norm ℝ hx_ne
    have hnorm_sq_cd : ContDiffAt ℝ n (fun y : SpatialVec 2 ↦ ‖y‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hnorm_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
    have hcoeff_cd : ContDiffAt ℝ n (fun y : SpatialVec 2 ↦ (χ ‖y‖ - 1) / ‖y‖ ^ 2) x :=
      ((hχ.contDiffAt.comp x hnorm_cd).sub contDiffAt_const).div hnorm_sq_cd hnorm_sq_ne
    have hsum : planarRotationalMatrix χ =
        fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((χ ‖y‖ - 1) / ‖y‖ ^ 2) • outerProd y := by
      ext y i j; rw [planarRotationalMatrix_def]
    rw [hsum]
    exact contDiffAt_const.add (hcoeff_cd.smul houter_cd.contDiffAt)

/-- Canonical `C^∞` radial cutoff `χ` satisfying `0 ≤ χ ≤ 1`, `χ(r) = 1` for `r < 1/2`, and
`χ(r) = 0` for `r ≥ 1`. -/
def radialCutoff (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * r - 1)

private lemma radialCutoff_eq (r : ℝ) :
    radialCutoff r = 1 - Real.smoothTransition (2 * r - 1) := rfl

/-- `C^∞` smoothness of `radialCutoff`. -/
theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff := by
  have h : radialCutoff = fun r ↦ 1 - Real.smoothTransition (2 * r - 1) := by
    ext r; rw [radialCutoff_eq]
  rw [h]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Nonnegativity `0 ≤ radialCutoff r`. -/
theorem radialCutoff_nonneg (r : ℝ) : 0 ≤ radialCutoff r := by
  rw [radialCutoff_eq, sub_nonneg]; exact Real.smoothTransition.le_one _

/-- Upper bound `radialCutoff r ≤ 1`. -/
theorem radialCutoff_le_one (r : ℝ) : radialCutoff r ≤ 1 := by
  rw [radialCutoff_eq, sub_le_self_iff]; exact Real.smoothTransition.nonneg _

/-- `radialCutoff r = 1` for `r < 1 / 2`. -/
theorem radialCutoff_eq_one_of_lt_half {r : ℝ} (hr : r < 1 / 2) : radialCutoff r = 1 := by
  rw [radialCutoff_eq, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- `radialCutoff r = 0` for `r ≥ 1`. -/
theorem radialCutoff_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : radialCutoff r = 0 := by
  rw [radialCutoff_eq, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Uniform Frobenius norm bound `‖planarRotationalMatrix radialCutoff x‖ ≤ √2`. -/
theorem norm_planarRotationalMatrix_radialCutoff_le (x : SpatialVec 2) :
    ‖planarRotationalMatrix radialCutoff x‖ ≤ Real.sqrt 2 := by
  by_cases hx : x = 0
  · subst hx
    rw [planarRotationalMatrix_zero]
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
      have hc := congrArg (fun y : NNReal ↦ (y : ℝ))
        (Matrix.frobenius_nnNorm_one (n := Fin 2) (α := ℝ))
      simpa [NNReal.coe_mul] using hc
    exact h1.le
  · rw [← Real.sqrt_sq (norm_nonneg _),
      norm_sq_planarRotationalMatrix_of_ne_zero radialCutoff hx]
    apply Real.sqrt_le_sqrt
    have h0 := radialCutoff_nonneg ‖x‖
    have h1 := radialCutoff_le_one ‖x‖
    nlinarith

/-- On any domain `Ω ⊆ ℝ²` whose closure contains the unit circle `∂B_1(0)`, and for any radial
profile `χ` with `χ 1 = 0`, there is no `C¹` function `s` on an open neighborhood of `closure Ω`
satisfying `⟪A(x) ∇ s(x), ∇ s(x)⟫ > 0` everywhere on `closure Ω`. -/
theorem not_exists_c1_potential_pos_on_domain_containing_unitCircle
    {Ω : Set (SpatialVec 2)} (hΩ : Metric.sphere (0 : SpatialVec 2) 1 ⊆ closure Ω)
    {χ : ℝ → ℝ} (hχ_one : χ 1 = 0) :
    ¬ IsPotentialElliptic Ω (planarRotationalMatrix χ) := by
  rintro ⟨s, hs, hpos⟩
  have hs_sphere : IsContDiffOnClosure 1 s (Metric.sphere (0 : SpatialVec 2) 1) := by
    obtain ⟨U, hU_open, hsub, hsU⟩ := isContDiffOnClosure_iff.mp hs
    exact isContDiffOnClosure_iff.mpr ⟨U, hU_open, hΩ.trans hsub, hsU⟩
  obtain ⟨θ₀, _, _, _, hker⟩ :=
    exists_theta_inner_tangentUnitVec_eq_zero_of_isContDiffOnClosure hs_sphere
  have hx₀_cl : radialUnitVec θ₀ ∈ closure Ω :=
    hΩ (mem_sphere_zero_iff_norm.mpr (norm_radialUnitVec θ₀))
  have hlt := hpos (radialUnitVec θ₀) hx₀_cl
  rw [planarRotationalMatrix_radialUnitVec hχ_one θ₀, hker, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt

end PlanarRotationalGlobal

/-! ### Section 4: Connection to `IsGlobalElliptic` in `DomainAndProblem` -/

section GlobalEllipticBridge

/-- Embeds a `2 × 2` spatial matrix field into a `2 × 3` thin-domain diffusion factor `σ(x, y)`
by padding the third column with zero. -/
def planarRotationalFactor (ψ : ℝ → ℝ) (z : ThinVec 2) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i : Fin 2 ↦ fun j : Fin 3 ↦
    Fin.lastCases 0 (fun k : Fin 2 ↦ planarRotationalMatrix ψ z.fst i k) j

/-- Unfolding equality for `planarRotationalFactor`. -/
theorem planarRotationalFactor_def (ψ : ℝ → ℝ) (z : ThinVec 2) :
    planarRotationalFactor ψ z = Matrix.of fun i : Fin 2 ↦ fun j : Fin 3 ↦
      Fin.lastCases 0 (fun k : Fin 2 ↦ planarRotationalMatrix ψ z.fst i k) j := by
  rw [planarRotationalFactor]

@[simp, grind =]
theorem planarRotationalFactor_castSucc (ψ : ℝ → ℝ) (z : ThinVec 2) (i k : Fin 2) :
    planarRotationalFactor ψ z i k.castSucc = planarRotationalMatrix ψ z.fst i k := by
  rw [planarRotationalFactor_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem planarRotationalFactor_last (ψ : ℝ → ℝ) (z : ThinVec 2) (i : Fin 2) :
    planarRotationalFactor ψ z i (Fin.last 2) = 0 := by
  rw [planarRotationalFactor_def, Matrix.of_apply, Fin.lastCases_last]

private lemma planarRotationalMatrix_mul_self (ψ : ℝ → ℝ) (x : SpatialVec 2) :
    (planarRotationalMatrix ψ x)ᵀ * planarRotationalMatrix ψ x =
      planarRotationalMatrix (fun r ↦ ψ r ^ 2) x := by
  rw [(planarRotationalMatrix_isSymm ψ x).eq]
  by_cases hx : x = 0
  · subst hx
    rw [planarRotationalMatrix_zero, planarRotationalMatrix_zero, mul_one]
  · have hr2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    ext a b
    rw [planarRotationalMatrix_def, planarRotationalMatrix_def]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Fin.reduceEq, ↓reduceIte, zero_add] <;>
      field_simp [hr2]
    · linear_combination ((ψ ‖x‖ - 1) ^ 2 * x 0 ^ 2) * hnorm_sq.symm
    · linear_combination ((ψ ‖x‖ - 1) ^ 2 * x 0 * x 1) * hnorm_sq.symm
    · linear_combination ((ψ ‖x‖ - 1) ^ 2 * x 0 * x 1) * hnorm_sq.symm
    · linear_combination ((ψ ‖x‖ - 1) ^ 2 * x 1 ^ 2) * hnorm_sq.symm

/-- Gram product `(planarRotationalFactor ψ z)ᵀ * planarRotationalFactor ψ z` equals the upper-left
block extension of `planarRotationalMatrix (fun r ↦ ψ r ^ 2) z.fst`. -/
theorem planarRotationalFactor_transpose_mul_self (ψ : ℝ → ℝ) (z : ThinVec 2) :
    (planarRotationalFactor ψ z)ᵀ * planarRotationalFactor ψ z =
      upperLeftBlockMat (planarRotationalMatrix (fun r ↦ ψ r ^ 2) z.fst) := by
  ext a b
  rw [upperLeftBlockMat_def, Matrix.mul_apply, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
  · rw [Fin.lastCases_last]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.transpose_apply, planarRotationalFactor_last, zero_mul]
  · rw [Fin.lastCases_last]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.transpose_apply, planarRotationalFactor_last, zero_mul]
  · rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [planarRotationalFactor_last, mul_zero]
  · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    have hm : ∑ x : Fin 2, (planarRotationalFactor ψ z)ᵀ a'.castSucc x *
        planarRotationalFactor ψ z x b'.castSucc =
        ((planarRotationalMatrix ψ z.fst)ᵀ * planarRotationalMatrix ψ z.fst) a' b' := by
      simp [Matrix.mul_apply]
    rw [hm, planarRotationalMatrix_mul_self]

/-- Limit diffusion matrix of `planarRotationalFactor ψ` with `γ₀ = 0` equals
`planarRotationalMatrix (fun r ↦ ψ r ^ 2)`. -/
theorem limitDiffMat_planarRotationalFactor (ψ : ℝ → ℝ) (x : SpatialVec 2) :
    limitDiffMat (fun (_ _ : Unit) ↦ planarRotationalFactor ψ) 0 () () x =
      planarRotationalMatrix (fun r ↦ ψ r ^ 2) x := by
  rw [limitDiffMat_def]
  have hf : (rowVecToThin x 0).fst = x := by rw [rowVecToThin_apply]; rfl
  rw [planarRotationalFactor_transpose_mul_self, hf]
  ext i j
  rw [upperLeftBlockMat_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc,
    obliqueProjMat_castSucc, obliqueProjMat_last, Matrix.of_apply,
    Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> simp

/-- Frobenius norm bound `‖planarRotationalFactor radialCutoff z‖ ≤ √2`. -/
theorem norm_planarRotationalFactor_radialCutoff_le (z : ThinVec 2) :
    ‖planarRotationalFactor radialCutoff z‖ ≤ Real.sqrt 2 := by
  rw [Matrix.frobenius_norm_def]
  have hle : ∑ i : Fin 2, ∑ j : Fin 3, ‖planarRotationalFactor radialCutoff z i j‖ ^ (2 : ℝ) ≤
      2 := by
    have heq : ∑ i : Fin 2, ∑ j : Fin 3, ‖planarRotationalFactor radialCutoff z i j‖ ^ (2 : ℝ) =
        ‖planarRotationalMatrix radialCutoff z.fst‖ ^ 2 := by
      have hnn2 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
          ‖planarRotationalMatrix radialCutoff z.fst i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn2]
      simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_two]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc, planarRotationalFactor_last]
      simp [planarRotationalFactor_castSucc]
    rw [heq]
    have hbd := norm_planarRotationalMatrix_radialCutoff_le z.fst
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  calc (∑ i : Fin 2, ∑ j : Fin 3, ‖planarRotationalFactor radialCutoff z i j‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ)
      = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 3,
          ‖planarRotationalFactor radialCutoff z i j‖ ^ (2 : ℝ)) := by rw [Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hle

/-- Global `C^∞` smoothness of `planarRotationalFactor radialCutoff` on `ThinVec 2`. -/
theorem contDiff_planarRotationalFactor_radialCutoff :
    ContDiff ℝ ∞ (planarRotationalFactor radialCutoff) := by
  have hsum : planarRotationalFactor radialCutoff = fun z : ThinVec 2 ↦
      ∑ i : Fin 2, ∑ k : Fin 2,
        (planarRotationalMatrix radialCutoff z.fst i k) • Matrix.single i k.castSucc (1 : ℝ) := by
    ext z a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · rw [planarRotationalFactor_last]
      refine (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_).symm
      rw [Matrix.single_apply_of_col_ne _ _ (Fin.castSucc_ne_last k), mul_zero]
    · rw [planarRotationalFactor_castSucc]
      fin_cases a <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  rw [hsum]
  have hmat_cd : ContDiff ℝ ∞ (fun z : ThinVec 2 ↦ planarRotationalMatrix radialCutoff z.fst) :=
    (contDiff_planarRotationalMatrix contDiff_radialCutoff
      fun _ hr ↦ radialCutoff_eq_one_of_lt_half hr).comp
      (WithLp.fstL 2 ℝ (SpatialVec 2) ℝ).contDiff
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦ ?_
  let entryLM : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i k
      map_add' := fun A B ↦ rfl
      map_smul' := fun c A ↦ rfl }
  let entryCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    entryLM.mkContinuous 1 (fun M ↦ by
      change ‖M i k‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i k)
  have hentry_cd :
      ContDiff ℝ ∞ (fun z : ThinVec 2 ↦ planarRotationalMatrix radialCutoff z.fst i k) :=
    entryCLM.contDiff.comp hmat_cd
  exact hentry_cd.smul contDiff_const

/-- Concrete `C^∞` bounded diffusion factor `σ = planarRotationalFactor radialCutoff` whose limit
diffusion matrix `limitDiffMat σ 0 () () x` is everywhere positive semidefinite and nonzero, yet
fails `IsLimitGlobalElliptic`, `IsGlobalEllipticQuad`, and `IsGlobalElliptic` on every domain
`Ω` with `∂B_1(0) ⊆ closure Ω`. -/
theorem not_isGlobalElliptic_planarRotationalFactor
    {Ω : Set (SpatialVec 2)} (hΩ : Metric.sphere (0 : SpatialVec 2) 1 ⊆ closure Ω) :
    let σ : Unit → Unit → ThinVec 2 → Matrix (Fin 2) (Fin 3) ℝ :=
      fun _ _ ↦ planarRotationalFactor radialCutoff
    (∀ x ∈ closure Ω,
      (limitDiffMat σ 0 () () x).PosSemidef ∧ limitDiffMat σ 0 () () x ≠ 0) ∧
    ¬ IsLimitGlobalElliptic Ω σ 0 ∧
    ¬ IsGlobalEllipticQuad Ω σ 0 ∧
    ¬ IsGlobalElliptic Ω σ 0 := by
  intro σ
  have hpsd_ne : ∀ x ∈ closure Ω,
      (limitDiffMat σ 0 () () x).PosSemidef ∧ limitDiffMat σ 0 () () x ≠ 0 := by
    intro x _
    rw [limitDiffMat_planarRotationalFactor]
    exact ⟨planarRotationalMatrix_posSemidef (sq_nonneg _),
      planarRotationalMatrix_ne_zero _ x⟩
  have hnot_lim : ¬ IsLimitGlobalElliptic Ω σ 0 := by
    rw [isLimitGlobalElliptic_iff]
    rintro ⟨s, hs, hpt⟩
    apply not_exists_c1_potential_pos_on_domain_containing_unitCircle hΩ
      (χ := fun r ↦ radialCutoff r ^ 2)
      (by rw [radialCutoff_eq_zero_of_one_le le_rfl, zero_pow two_ne_zero])
    rw [isPotentialElliptic_iff]
    refine ⟨s, ?_, fun x hx ↦ ?_⟩
    · obtain ⟨U, hU_open, hsub, hsU⟩ := isContDiffOnClosure_iff.mp hs
      exact isContDiffOnClosure_iff.mpr ⟨U, hU_open, hsub, hsU.of_le (by norm_num)⟩
    · obtain ⟨c₀, hc₀, hle⟩ := hpt x hx
      have h1 := hle () ()
      rw [limitDiffMat_planarRotationalFactor] at h1
      exact lt_of_lt_of_le hc₀ h1
  have hnot_quad : ¬ IsGlobalEllipticQuad Ω σ 0 := fun h ↦
    hnot_lim (isGlobalEllipticQuad_iff_limit.mp h)
  have hnot_glob : ¬ IsGlobalElliptic Ω σ 0 := by
    intro h
    have hbd : ∀ x ∈ closure Ω, ∀ (_ _ : Unit), ‖σ () () (rowVecToThin x 0)‖ ≤ (2 : ℝ) := by
      intro x _ _ _
      refine (norm_planarRotationalFactor_radialCutoff_le _).trans ?_
      have hsq : (Real.sqrt 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact hnot_quad ((isGlobalElliptic_iff_quad (by norm_num : (0 : ℝ) < 2) hbd).mp h)
  exact ⟨hpsd_ne, hnot_lim, hnot_quad, hnot_glob⟩

end GlobalEllipticBridge

/-! ### Section 5: Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Smooth coordinate projection `s(x) = x₀` satisfying `s(x(0)) = 1 ≠ -1 = s(x(π))`, whereas
`2π`-periodicity yields `f(x(0)) = f(x(2π))` for every function `f : SpatialVec 2 → ℝ`. -/
theorem counterexample_section3_circle_half_period :
    let s : SpatialVec 2 → ℝ := fun x ↦ x 0
    ContDiff ℝ ∞ s ∧
      s (radialUnitVec 0) ≠ s (radialUnitVec Real.pi) ∧
      ∀ f : SpatialVec 2 → ℝ, f (radialUnitVec 0) = f (radialUnitVec (2 * Real.pi)) := by
  intro s
  refine ⟨(EuclideanSpace.proj 0 : StrongDual ℝ (SpatialVec 2)).contDiff, ?_, fun f ↦ ?_⟩
  · simp only [s, radialUnitVec_apply_zero, Real.cos_zero, Real.cos_pi]; norm_num
  · rw [radialUnitVec_two_mul_pi]

/-- When `χ(r) = 1` for `r < 1/2`, `planarRotationalMatrix χ x` equals the identity `I₂` on
`B_{1/2}(0)` and differs from `diag(0, 1)` at every point of `B_{1/2}(0)`. -/
theorem planarRotationalMatrix_eq_one_on_ball_half {χ : ℝ → ℝ}
    (hχ : ∀ r < 1 / 2, χ r = 1) {x : SpatialVec 2}
    (hx : x ∈ Metric.ball (0 : SpatialVec 2) (1 / 2)) :
    planarRotationalMatrix χ x = 1 ∧
      planarRotationalMatrix χ x ≠ Matrix.of ![![0, 0], ![0, 1]] := by
  have hone := planarRotationalMatrix_eq_one_of_norm_lt_half hχ (mem_ball_zero_iff.mp hx)
  refine ⟨hone, fun hdiag ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hone.symm.trans hdiag)
  simp at h00

/-- Any matrix field `B : ℝ² → M₂(ℝ)` agreeing with `R(θ) diag(0, 1) R(θ)⁻¹` along the punctured
coordinate rays `(t, 0)` and `(0, t)` for `0 < t < 1/2` fails to be continuous at `0`. -/
theorem not_continuousAt_zero_circleProjMatrix
    {B : SpatialVec 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hray0 : ∀ t : ℝ, 0 < t → t < 1 / 2 → B (WithLp.toLp 2 ![t, 0]) = circleProjMatrix 0)
    (hray1 : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      B (WithLp.toLp 2 ![0, t]) = circleProjMatrix (Real.pi / 2)) :
    ¬ ContinuousAt B 0 := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let t : ℝ := min (1 / 4) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_half : t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_delta : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let p₀ : SpatialVec 2 := WithLp.toLp 2 ![t, 0]
  let p₁ : SpatialVec 2 := WithLp.toLp 2 ![0, t]
  have hp₀_norm : ‖p₀‖ = t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ht_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p₀, Real.norm_eq_abs]
  have hp₁_norm : ‖p₁‖ = t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ht_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p₁, Real.norm_eq_abs]
  have hdist0 : ‖B p₀ - B 0‖ < 1 / 2 := by
    simpa only [dist_eq_norm, sub_zero] using hδ (by simpa [dist_eq_norm, hp₀_norm] using ht_delta)
  have hdist1 : ‖B p₁ - B 0‖ < 1 / 2 := by
    simpa only [dist_eq_norm, sub_zero] using hδ (by simpa [dist_eq_norm, hp₁_norm] using ht_delta)
  have h00_0 : |B p₀ 0 0 - B 0 0 0| < 1 / 2 := by
    simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
      (Matrix.norm_apply_le_frobenius_norm (B p₀ - B 0) 0 0).trans_lt hdist0
  have h00_1 : |B p₁ 0 0 - B 0 0 0| < 1 / 2 := by
    simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
      (Matrix.norm_apply_le_frobenius_norm (B p₁ - B 0) 0 0).trans_lt hdist1
  rw [hray0 t ht_pos ht_half, circleProjMatrix_apply_zero_zero, Real.sin_zero, zero_pow two_ne_zero]
    at h00_0
  rw [hray1 t ht_pos ht_half, circleProjMatrix_apply_zero_zero, Real.sin_pi_div_two, one_pow]
    at h00_1
  have htri : (1 : ℝ) ≤ |0 - B 0 0 0| + |1 - B 0 0 0| := by
    have h := abs_add_le (B 0 0 0 - 0) (1 - B 0 0 0)
    rw [abs_sub_comm 0 (B 0 0 0)]
    have h1 : B 0 0 0 - 0 + (1 - B 0 0 0) = 1 := by ring
    rw [h1, abs_one] at h
    exact h
  linarith

/-- If a radial profile `χ` vanishes on `(0, 1/2)`, then `planarRotationalMatrix χ` is
discontinuous at the origin. -/
theorem not_continuousAt_zero_planarRotationalMatrix_of_zero {χ : ℝ → ℝ}
    (hχ : ∀ r ∈ Ioo 0 (1 / 2), χ r = 0) :
    ¬ ContinuousAt (planarRotationalMatrix χ) 0 := by
  refine not_continuousAt_zero_circleProjMatrix ?_ ?_
  · intro t ht0 hth
    have hvec : WithLp.toLp 2 ![t, 0] = t • radialUnitVec 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    rw [hvec, planarRotationalMatrix_smul_radialUnitVec χ ht0 0, hχ t ⟨ht0, hth⟩,
      ← circleProjMatrix_def]
  · intro t ht0 hth
    have hvec : WithLp.toLp 2 ![0, t] = t • radialUnitVec (Real.pi / 2) := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    rw [hvec, planarRotationalMatrix_smul_radialUnitVec χ ht0 (Real.pi / 2), hχ t ⟨ht0, hth⟩,
      ← circleProjMatrix_def]

end ErrataCounterexamples

end Papers.arxiv_2604_05578
