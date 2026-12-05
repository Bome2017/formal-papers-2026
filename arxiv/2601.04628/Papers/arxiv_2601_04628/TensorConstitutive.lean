module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah,
"An HHT-alpha-based finite element framework for wave propagation in constitutively
nonlinear elastic materials", arXiv:2601.04628v1 (2026), https://arxiv.org/abs/2601.04628.
Original paper copyright (c) 2026 S. M. Mallikarjunaiah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Polar

/-!
# Multi-D Kinematics, Implicit Isotropic Constitutive Theory, and Strain-Limiting Elasticity

This module formalizes Section 2.1–2.3 of S. M. Mallikarjunaiah,
*"An HHT-$\alpha$-based finite element framework for wave propagation in constitutively nonlinear
elastic materials"* (`arXiv:2601.04628v1`):

1. **Multi-dimensional kinematics, polar decomposition, and left Cauchy–Green linearization**:
   the left Cauchy–Green tensor $\mathbf{B} = \mathbf{F}\mathbf{F}^\top$
   (`leftCauchyGreen`), symmetry and positive (semi)definiteness, existence and uniqueness
   of right and left polar decompositions $\mathbf{F} = \mathbf{R}\mathbf{U} = \mathbf{V}\mathbf{R}$
   with $\mathbf{R} \in \mathrm{SO}(d)$ and positive-definite stretches $\mathbf{U}, \mathbf{V}$
   when $\det \mathbf{F} > 0$, and the small-displacement-gradient expansion
   $\mathbf{B}(\mathbf{I} + \mathbf{H}) = \mathbf{I} + 2\boldsymbol{\varepsilon}(\mathbf{H}) +
   \mathbf{H}\mathbf{H}^\top$ with quadratic Frobenius error bound $\|\mathbf{H}\|_F^2$.
2. **Implicit isotropic tensor polynomial and small-strain nonlinear stress expansion**:
   the nine-generator Rivlin–Ericksen isotropic tensor polynomial
   (`isotropicImplicitPoly`), symmetry preservation, full $\mathrm{O}(n)$-conjugation
   equivariance, and the small-strain quadratic stress-strain relation
   $\boldsymbol{\varepsilon}(\mathbf{H}) = \hat{\chi}_0\mathbf{I} + \hat{\chi}_1\mathbf{T} +
   \hat{\chi}_2\mathbf{T}^2 - \frac{1}{2}\mathbf{H}\mathbf{H}^\top$ with Frobenius remainder
   bounded by $\frac{1}{2}\|\mathbf{H}\|_F^2$.
3. **Multi-dimensional Rajagopal strain-limiting response and properties (i)–(iv)**:
   the symmetric tensor space `SymMatrix`, the compliance-based strain-limiting operator
   $\mathbf{F}(\mathbf{T}) = (1 + (b\|\mathbb{K}^{1/2}\mathbf{T}\|)^a)^{-1/a}\mathbb{K}\mathbf{T}$
   (`strainLimitingOp`) with threshold parameter
   $\beta = b / \|\mathbb{K}^{1/2}\|$ (`limitingStrainBeta`), its symmetric square-root
   radial factorization, and complete proofs of:
   - **(i) Boundedness and exact supremum**: $\|\mathbf{F}(\mathbf{T})\| \le \|\mathbb{K}^{1/2}\|/b
     = 1/\beta$ and $\sup_{\mathbf{T}} \|\mathbf{F}(\mathbf{T})\| = 1/\beta$;
   - **(ii) Global strict monotonicity**:
     $\langle \mathbf{F}(\mathbf{T}_1) - \mathbf{F}(\mathbf{T}_2),
     \mathbf{T}_1 - \mathbf{T}_2 \rangle > 0$
     for $\mathbf{T}_1 \ne \mathbf{T}_2$;
   - **(iii) Sharp global Lipschitz continuity**:
     $\|\mathbf{F}(\mathbf{T}_1) - \mathbf{F}(\mathbf{T}_2)\| \le
     \|\mathbb{K}\|\,\|\mathbf{T}_1 - \mathbf{T}_2\|$;
   - **(iv) Coercivity**: strict positivity away from zero, uniform quadratic strong monotonicity on
     bounded balls, and global linear-growth ($L^1$) coercivity
     $\langle \mathbf{F}(\mathbf{T}), \mathbf{T} \rangle \ge c_1 \|\mathbf{T}\| - c_2$;
   instantiated concretely on `SymMatrix 3` via the three-dimensional isotropic Lamé
   compliance tensor (`lameCompliance`).

## Main declarations

- `leftCauchyGreen`, `isSymm_leftCauchyGreen`, `posSemidef_leftCauchyGreen`,
  `posDef_leftCauchyGreen_of_isUnit`.
- `exists_polarDecomposition_of_det_pos`,
  `existsUnique_rightPolarDecomposition_of_det_pos`,
  `existsUnique_leftPolarDecomposition_of_det_pos`,
  `rightPolarDecomposition_unique`, `leftPolarDecomposition_unique`.
- `leftCauchyGreen_one_add`, `frobenius_norm_leftCauchyGreen_sub_linearized_le`.
- `isotropicImplicitPoly`, `isSymm_isotropicImplicitPoly`,
  `isotropicImplicitPoly_conj_of_mem_orthogonalGroup`,
  `isotropicImplicitPoly_orthogonalConj`,
  `leftCauchyGreen_sub_one_of_isotropicImplicitPoly_eq_zero`,
  `infinitesimalStrain_eq_stressQuadratic_sub`,
  `frobenius_norm_infinitesimalStrain_sub_stressQuadratic_le`.
- `SymMatrix`, `radialLimiter`, `strainLimitingOp`,
  `limitingStrainBeta`, `strainLimitingOp_eq_posPow_radialLimiter`,
  `norm_posPow_half_sq_eq_norm`.
- `norm_strainLimitingOp_le`, `norm_strainLimitingOp_le_one_div_beta`,
  `iSup_norm_strainLimitingOp_eq`, `inner_strainLimitingOp_sub_pos`,
  `norm_strainLimitingOp_sub_le`, `lipschitzWith_strainLimitingOp`,
  `inner_strainLimitingOp_pos`, `exists_coercive_strainLimitingOp`,
  `exists_strongMonotone_ball_strainLimitingOp`.
- `symmIdentity`, `symmTraceCLM`, `lameCompliance`,
  `isSymmetric_lameCompliance`, `inner_lameCompliance_pos`,
  `exists_lameStrainLimitingOp_threeDim_witness`.

## Source correspondence

- `WaveSLM-draft.tex`, Section 2:
  - Section 2.1 (lines 229–236, Eq. (1)): `leftCauchyGreen`, polar decomposition theorems,
    `leftCauchyGreen_one_add`, `frobenius_norm_leftCauchyGreen_sub_linearized_le`.
  - Section 2.2 (lines 237–252, Eq. (2) `\label{eq:general_implicit}` and Eq. (3)):
    `isotropicImplicitPoly`, orthogonal equivariance, and small-strain quadratic stress
    expansion theorems.
  - Section 2.3 (lines 253–272, Eq. (4) `\label{eq:specific_F}`, Eq. (5), properties (i)–(iv)):
    `SymMatrix`, `strainLimitingOp`, `limitingStrainBeta`,
    properties (i)–(iv), and isotropic Lamé compliance instantiation on `SymMatrix 3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_04628

open Matrix
open scoped Matrix MatrixOrder

section LeftCauchyGreen

/-- The left Cauchy–Green (Finger) deformation tensor `F * Fᵀ` of a square real matrix `F`. -/
def leftCauchyGreen {n : Type*} [Fintype n] (F : Matrix n n ℝ) : Matrix n n ℝ := F * Fᵀ

theorem leftCauchyGreen_def {n : Type*} [Fintype n] (F : Matrix n n ℝ) :
    leftCauchyGreen F = F * Fᵀ := by rfl

@[simp, grind =]
theorem leftCauchyGreen_apply {n : Type*} [Fintype n] (F : Matrix n n ℝ) (i j : n) :
    leftCauchyGreen F i j = ∑ k : n, F i k * F j k := by
  simp only [leftCauchyGreen_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =]
theorem leftCauchyGreen_zero {n : Type*} [Fintype n] :
    leftCauchyGreen (0 : Matrix n n ℝ) = 0 := by
  simp [leftCauchyGreen_def]

@[simp, grind =]
theorem leftCauchyGreen_one {n : Type*} [Fintype n] [DecidableEq n] :
    leftCauchyGreen (1 : Matrix n n ℝ) = 1 := by
  simp [leftCauchyGreen_def]

/-- `leftCauchyGreen F` coincides with `rightCauchyGreen Fᵀ`. -/
theorem leftCauchyGreen_eq_rightCauchyGreen_transpose {n : Type*} [Fintype n]
    (F : Matrix n n ℝ) :
    leftCauchyGreen F = rightCauchyGreen Fᵀ := by
  rw [leftCauchyGreen_def, rightCauchyGreen_def, transpose_transpose]

/-- The left Cauchy–Green tensor `F * Fᵀ` is symmetric. -/
theorem isSymm_leftCauchyGreen {n : Type*} [Fintype n] (F : Matrix n n ℝ) :
    (leftCauchyGreen F).IsSymm := by
  rw [leftCauchyGreen_eq_rightCauchyGreen_transpose]
  exact isSymm_rightCauchyGreen Fᵀ

/-- The left Cauchy–Green tensor `F * Fᵀ` is positive semidefinite. -/
theorem posSemidef_leftCauchyGreen {n : Type*} [Fintype n] (F : Matrix n n ℝ) :
    (leftCauchyGreen F).PosSemidef := by
  rw [leftCauchyGreen_eq_rightCauchyGreen_transpose]
  exact posSemidef_rightCauchyGreen Fᵀ

/-- `leftCauchyGreen F` is positive definite iff `F.det ≠ 0`. -/
theorem posDef_leftCauchyGreen_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} : (leftCauchyGreen F).PosDef ↔ F.det ≠ 0 := by
  rw [leftCauchyGreen_eq_rightCauchyGreen_transpose, posDef_rightCauchyGreen_iff_det_ne_zero,
    det_transpose]

/-- For an invertible square real matrix `IsUnit F`, `leftCauchyGreen F` is positive definite. -/
theorem posDef_leftCauchyGreen_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : IsUnit F) : (leftCauchyGreen F).PosDef := by
  rw [posDef_leftCauchyGreen_iff_det_ne_zero]
  exact ((isUnit_iff_isUnit_det F).mp hF).ne_zero

private lemma mul_transpose_self_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma transpose_mul_self_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

/-- Right-orthogonal invariance of the left Cauchy–Green tensor: `leftCauchyGreen (F * Q) =
leftCauchyGreen F` for `Q ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem leftCauchyGreen_mul_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    leftCauchyGreen (F * Q) = leftCauchyGreen F := by
  have hQQ : Q * Qᵀ = 1 := mul_transpose_self_of_mem_orthogonalGroup hQ
  rw [leftCauchyGreen_def, leftCauchyGreen_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ Fᵀ, hQQ, Matrix.one_mul]

/-- Spatial frame-indifference (objectivity) of the left Cauchy–Green tensor: left-multiplying
`F` by `Q` conjugates `leftCauchyGreen F` to `Q * leftCauchyGreen F * Qᵀ`. -/
theorem leftCauchyGreen_mul_left {n : Type*} [Fintype n] (Q F : Matrix n n ℝ) :
    leftCauchyGreen (Q * F) = Q * leftCauchyGreen F * Qᵀ := by
  rw [leftCauchyGreen_def, leftCauchyGreen_def, transpose_mul]
  simp only [Matrix.mul_assoc]

end LeftCauchyGreen

section PolarDecomposition

/-- Uniqueness of the right polar decomposition: if `R₁, R₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ`
and positive-definite `U₁, U₂` satisfy `R₁ * U₁ = R₂ * U₂`, then `R₁ = R₂` and `U₁ = U₂`. -/
theorem rightPolarDecomposition_unique {d : ℕ}
    {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ} {U₁ U₂ : Matrix (Fin d) (Fin d) ℝ}
    (hR₁ : R₁ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hR₂ : R₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hU₁ : U₁.PosDef) (hU₂ : U₂.PosDef) (heq : R₁ * U₁ = R₂ * U₂) :
    R₁ = R₂ ∧ U₁ = U₂ := by
  have hsym₁ : U₁ᵀ = U₁ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hU₁.isHermitian.eq
  have hsym₂ : U₂ᵀ = U₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hU₂.isHermitian.eq
  have horth₁ : R₁ᵀ * R₁ = 1 := transpose_mul_self_of_mem_orthogonalGroup hR₁
  have horth₂ : R₂ᵀ * R₂ = 1 := transpose_mul_self_of_mem_orthogonalGroup hR₂
  have hsq₁ : U₁ * U₁ = (R₁ * U₁)ᵀ * (R₁ * U₁) := by
    rw [transpose_mul, hsym₁, Matrix.mul_assoc, ← Matrix.mul_assoc R₁ᵀ R₁ U₁, horth₁,
      Matrix.one_mul]
  have hsq₂ : U₂ * U₂ = (R₁ * U₁)ᵀ * (R₁ * U₁) := by
    rw [heq, transpose_mul, hsym₂, Matrix.mul_assoc, ← Matrix.mul_assoc R₂ᵀ R₂ U₂, horth₂,
      Matrix.one_mul]
  have hUeq : U₁ = U₂ := by
    have h1 := CFC.sqrt_unique hsq₁ hU₁.posSemidef.nonneg
    have h2 := CFC.sqrt_unique hsq₂ hU₂.posSemidef.nonneg
    exact h1.symm.trans h2
  subst hUeq
  have hUunit : IsUnit U₁ := (isUnit_iff_isUnit_det U₁).mpr hU₁.det_pos.ne'.isUnit
  exact ⟨hUunit.mul_right_cancel heq, rfl⟩

/-- Uniqueness of the left polar decomposition: if `R₁, R₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ`
and positive-definite `V₁, V₂` satisfy `V₁ * R₁ = V₂ * R₂`, then `V₁ = V₂` and `R₁ = R₂`. -/
theorem leftPolarDecomposition_unique {d : ℕ}
    {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ} {V₁ V₂ : Matrix (Fin d) (Fin d) ℝ}
    (hR₁ : R₁ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hR₂ : R₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV₁ : V₁.PosDef) (hV₂ : V₂.PosDef) (heq : V₁ * R₁ = V₂ * R₂) :
    V₁ = V₂ ∧ R₁ = R₂ := by
  have hsym₁ : V₁ᵀ = V₁ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV₁.isHermitian.eq
  have hsym₂ : V₂ᵀ = V₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV₂.isHermitian.eq
  have horth₁ : R₁ * R₁ᵀ = 1 := mul_transpose_self_of_mem_orthogonalGroup hR₁
  have horth₂ : R₂ * R₂ᵀ = 1 := mul_transpose_self_of_mem_orthogonalGroup hR₂
  have hsq₁ : V₁ * V₁ = (V₁ * R₁) * (V₁ * R₁)ᵀ := by
    rw [transpose_mul, hsym₁, Matrix.mul_assoc, ← Matrix.mul_assoc R₁ R₁ᵀ V₁, horth₁,
      Matrix.one_mul]
  have hsq₂ : V₂ * V₂ = (V₁ * R₁) * (V₁ * R₁)ᵀ := by
    rw [heq, transpose_mul, hsym₂, Matrix.mul_assoc, ← Matrix.mul_assoc R₂ R₂ᵀ V₂, horth₂,
      Matrix.one_mul]
  have hVeq : V₁ = V₂ := by
    have h1 := CFC.sqrt_unique hsq₁ hV₁.posSemidef.nonneg
    have h2 := CFC.sqrt_unique hsq₂ hV₂.posSemidef.nonneg
    exact h1.symm.trans h2
  subst hVeq
  have hVunit : IsUnit V₁ := (isUnit_iff_isUnit_det V₁).mpr hV₁.det_pos.ne'.isUnit
  exact ⟨rfl, hVunit.mul_left_cancel heq⟩

/-- **Simultaneous right and left polar decomposition for orientation-preserving matrices.**
Every `F : Matrix (Fin d) (Fin d) ℝ` with `0 < F.det` admits a rotation
`R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ` and positive-definite right and left stretch tensors
`U, V : Matrix (Fin d) (Fin d) ℝ` satisfying `F = R.1 * U`, `F = V * R.1`,
`rightCauchyGreen F = U * U`, and `leftCauchyGreen F = V * V`. -/
theorem exists_polarDecomposition_of_det_pos {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : 0 < F.det) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ∃ U V : Matrix (Fin d) (Fin d) ℝ,
        U.PosDef ∧ V.PosDef ∧
        F = R.1 * U ∧ F = V * R.1 ∧
        rightCauchyGreen F = U * U ∧ leftCauchyGreen F = V * V := by
  let A : GL (Fin d) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero F hF.ne'
  have hcoe : (A : Matrix (Fin d) (Fin d) ℝ) = F := rfl
  let V : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt ((A : Matrix (Fin d) (Fin d) ℝ) *
    star (A : Matrix (Fin d) (Fin d) ℝ))
  let R₀ : unitaryGroup (Fin d) ℝ := Units.polarUnitary A
  have hV : V.PosDef := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A
  have hVR : V * R₀.1 = F := Units.sqrt_mul_star_mul_polarUnitary A
  have hRdet : R₀.1.det = 1 := by
    have hd := Matrix.GeneralLinearGroup.det_polarUnitary A
    simpa [hcoe, Real.norm_eq_abs, abs_of_pos hF, hF.ne'] using hd
  let R : Matrix.specialOrthogonalGroup (Fin d) ℝ := ⟨R₀.1, R₀.2, hRdet⟩
  let U : Matrix (Fin d) (Fin d) ℝ := R.1ᵀ * V * R.1
  have hRunit : IsUnit R.1 :=
    (isUnit_iff_isUnit_det R.1).mpr (by rw [show R.1.det = 1 from hRdet]; simp)
  have hU : U.PosDef := by
    have hstar : star R.1 = R.1ᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    simpa only [U, hstar] using (Matrix.IsUnit.posDef_star_left_conjugate_iff hRunit).mpr hV
  have hRR' : R.1 * R.1ᵀ = 1 := mul_transpose_self_of_mem_orthogonalGroup R₀.2
  have hR'R : R.1ᵀ * R.1 = 1 := transpose_mul_self_of_mem_orthogonalGroup R₀.2
  have hRU : F = R.1 * U := by
    dsimp only [U]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR', Matrix.one_mul, hVR]
  have hVsym : Vᵀ = V := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  have hUsym : Uᵀ = U := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hU.isHermitian.eq
  have hC : rightCauchyGreen F = U * U := by
    rw [rightCauchyGreen_def, hRU, transpose_mul, hUsym, Matrix.mul_assoc,
      ← Matrix.mul_assoc R.1ᵀ R.1 U, hR'R, Matrix.one_mul]
  have hB : leftCauchyGreen F = V * V := by
    rw [leftCauchyGreen_def, ← hVR, transpose_mul, hVsym, Matrix.mul_assoc,
      ← Matrix.mul_assoc R.1 R.1ᵀ V, hRR', Matrix.one_mul]
  exact ⟨R, U, V, hU, hV, hRU, hVR.symm, hC, hB⟩

/-- **Existence and uniqueness of the right polar decomposition** `F = R.1 * U` with
`R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ` and `U.PosDef` whenever `0 < F.det`. -/
theorem existsUnique_rightPolarDecomposition_of_det_pos {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : 0 < F.det) :
    ∃! RU : Matrix.specialOrthogonalGroup (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      RU.2.PosDef ∧ F = RU.1.1 * RU.2 := by
  obtain ⟨R, U, _, hU, -, hRU, -, -, -⟩ := exists_polarDecomposition_of_det_pos hF
  refine ⟨(R, U), ⟨hU, hRU⟩, ?_⟩
  rintro ⟨R', U'⟩ ⟨hU', hRU'⟩
  obtain ⟨hReq, hUeq⟩ := rightPolarDecomposition_unique R'.2.1 R.2.1 hU' hU (hRU'.symm.trans hRU)
  exact Prod.ext (Subtype.ext hReq) hUeq

/-- **Existence and uniqueness of the left polar decomposition** `F = V * R.1` with
`R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ` and `V.PosDef` whenever `0 < F.det`. -/
theorem existsUnique_leftPolarDecomposition_of_det_pos {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : 0 < F.det) :
    ∃! VR : Matrix (Fin d) (Fin d) ℝ × Matrix.specialOrthogonalGroup (Fin d) ℝ,
      VR.1.PosDef ∧ F = VR.1 * VR.2.1 := by
  obtain ⟨R, _, V, -, hV, -, hVR, -, -⟩ := exists_polarDecomposition_of_det_pos hF
  refine ⟨(V, R), ⟨hV, hVR⟩, ?_⟩
  rintro ⟨V', R'⟩ ⟨hV', hVR'⟩
  obtain ⟨hVeq, hReq⟩ := leftPolarDecomposition_unique R'.2.1 R.2.1 hV' hV (hVR'.symm.trans hVR)
  exact Prod.ext hVeq (Subtype.ext hReq)

end PolarDecomposition

section LeftCauchyGreenLinearization

/-- Exact expansion of the left Cauchy–Green tensor around the identity deformation gradient:
`leftCauchyGreen (1 + H) = 1 + (2 : ℝ) • infinitesimalStrain H + H * Hᵀ`. -/
theorem leftCauchyGreen_one_add {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) :
    leftCauchyGreen (1 + H) =
      1 + (2 : ℝ) • Matrix.infinitesimalStrain H + H * Hᵀ := by
  rw [leftCauchyGreen_def, infinitesimalStrain_def, smul_smul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, transpose_add, transpose_one,
    add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Exact quadratic remainder of the left Cauchy–Green linearization:
`leftCauchyGreen (1 + H) - (1 + (2 : ℝ) • infinitesimalStrain H) = H * Hᵀ`. -/
theorem leftCauchyGreen_one_add_sub_linearized {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) :
    leftCauchyGreen (1 + H) - (1 + (2 : ℝ) • Matrix.infinitesimalStrain H) =
      H * Hᵀ := by
  rw [leftCauchyGreen_one_add, add_sub_cancel_left]

open scoped Matrix.Norms.Frobenius in
/-- Quantitative Frobenius-norm error bound for linearizing `leftCauchyGreen (1 + H)`:
`‖leftCauchyGreen (1 + H) - (1 + (2 : ℝ) • infinitesimalStrain H)‖ ≤ ‖H‖ ^ 2`. -/
theorem frobenius_norm_leftCauchyGreen_sub_linearized_le {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) :
    ‖leftCauchyGreen (1 + H) - (1 + (2 : ℝ) • Matrix.infinitesimalStrain H)‖ ≤
      ‖H‖ ^ 2 := by
  rw [leftCauchyGreen_one_add_sub_linearized]
  calc ‖H * Hᵀ‖
      ≤ ‖H‖ * ‖Hᵀ‖ := frobenius_norm_mul H Hᵀ
    _ = ‖H‖ ^ 2 := by rw [frobenius_norm_transpose, sq]

end LeftCauchyGreenLinearization

/-! ### Implicit Isotropic Tensor Polynomial and Small-Strain Nonlinear Stress Expansion -/

section IsotropicImplicitPoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- General nine-term isotropic tensor polynomial in two square real tensors `T` and `B`:
`χ 0 • 1 + χ 1 • T + χ 2 • B + χ 3 • (T * T) + χ 4 • (B * B) + χ 5 • (T * B + B * T) +
χ 6 • (T * T * B + B * (T * T)) + χ 7 • (T * (B * B) + B * B * T) +
χ 8 • (T * T * (B * B) + B * B * (T * T))`. -/
def isotropicImplicitPoly (χ : Fin 9 → ℝ) (T B : Matrix n n ℝ) : Matrix n n ℝ :=
  χ 0 • 1 + χ 1 • T + χ 2 • B + χ 3 • (T * T) + χ 4 • (B * B) +
    χ 5 • (T * B + B * T) + χ 6 • (T * T * B + B * (T * T)) +
    χ 7 • (T * (B * B) + B * B * T) + χ 8 • (T * T * (B * B) + B * B * (T * T))

theorem isotropicImplicitPoly_def (χ : Fin 9 → ℝ) (T B : Matrix n n ℝ) :
    isotropicImplicitPoly χ T B =
      χ 0 • 1 + χ 1 • T + χ 2 • B + χ 3 • (T * T) + χ 4 • (B * B) +
        χ 5 • (T * B + B * T) + χ 6 • (T * T * B + B * (T * T)) +
        χ 7 • (T * (B * B) + B * B * T) + χ 8 • (T * T * (B * B) + B * B * (T * T)) := by rfl

@[simp, grind =]
theorem isotropicImplicitPoly_apply (χ : Fin 9 → ℝ) (T B : Matrix n n ℝ) (i j : n) :
    isotropicImplicitPoly χ T B i j =
      χ 0 * (1 : Matrix n n ℝ) i j + χ 1 * T i j + χ 2 * B i j +
        χ 3 * (T * T) i j + χ 4 * (B * B) i j +
        χ 5 * ((T * B) i j + (B * T) i j) +
        χ 6 * ((T * T * B) i j + (B * (T * T)) i j) +
        χ 7 * ((T * (B * B)) i j + (B * B * T) i j) +
        χ 8 * ((T * T * (B * B)) i j + (B * B * (T * T)) i j) := by
  simp only [isotropicImplicitPoly_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- If `T` and `B` are symmetric matrices, `isotropicImplicitPoly χ T B` is symmetric. -/
theorem isSymm_isotropicImplicitPoly (χ : Fin 9 → ℝ) {T B : Matrix n n ℝ}
    (hT : T.IsSymm) (hB : B.IsSymm) :
    (isotropicImplicitPoly χ T B).IsSymm := by
  rw [IsSymm, isotropicImplicitPoly_def]
  simp only [transpose_add, transpose_smul, transpose_one, transpose_mul, hT.eq, hB.eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
  ring

private lemma orthogonal_conj_mul {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ)
    (X Y : Matrix n n ℝ) :
    (Q * X * Qᵀ) * (Q * Y * Qᵀ) = Q * (X * Y) * Qᵀ := by
  have hQ' : Qᵀ * Q = 1 := transpose_mul_self_of_mem_orthogonalGroup hQ
  calc (Q * X * Qᵀ) * (Q * Y * Qᵀ)
      = Q * X * (Qᵀ * Q) * Y * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (X * Y) * Qᵀ := by rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Orthogonal-group equivariance of `isotropicImplicitPoly`: for every orthogonal matrix
`Q ∈ Matrix.orthogonalGroup n ℝ`, conjugating `isotropicImplicitPoly χ T B` by `Q` equals
evaluating `isotropicImplicitPoly χ` at the conjugated arguments `Q * T * Qᵀ` and `Q * B * Qᵀ`. -/
theorem isotropicImplicitPoly_conj_of_mem_orthogonalGroup (χ : Fin 9 → ℝ)
    (T B : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    Q * isotropicImplicitPoly χ T B * Qᵀ =
      isotropicImplicitPoly χ (Q * T * Qᵀ) (Q * B * Qᵀ) := by
  have hQQ : Q * 1 * Qᵀ = 1 := by
    rw [Matrix.mul_one]; exact mul_transpose_self_of_mem_orthogonalGroup hQ
  have hm := orthogonal_conj_mul hQ
  rw [isotropicImplicitPoly_def, isotropicImplicitPoly_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQQ, hm]

/-- Bundled-subgroup form of orthogonal equivariance for `Q : Matrix.orthogonalGroup n ℝ`. -/
theorem isotropicImplicitPoly_orthogonalConj (χ : Fin 9 → ℝ)
    (T B : Matrix n n ℝ) (Q : Matrix.orthogonalGroup n ℝ) :
    Q.1 * isotropicImplicitPoly χ T B * Q.1ᵀ =
      isotropicImplicitPoly χ (Q.1 * T * Q.1ᵀ) (Q.1 * B * Q.1ᵀ) :=
  isotropicImplicitPoly_conj_of_mem_orthogonalGroup χ T B Q.2

/-- When `χ 2 ≠ 0` and the higher mixed/quadratic-in-`B` generators `χ 4 = … = χ 8 = 0` vanish,
the implicit relation `isotropicImplicitPoly χ T B = 0` solves explicitly for `B - 1` as a
quadratic polynomial in `T`. -/
theorem leftCauchyGreen_sub_one_of_isotropicImplicitPoly_eq_zero {χ : Fin 9 → ℝ}
    {T H : Matrix n n ℝ} (hχ2 : χ 2 ≠ 0)
    (h4 : χ 4 = 0) (h5 : χ 5 = 0) (h6 : χ 6 = 0) (h7 : χ 7 = 0) (h8 : χ 8 = 0)
    (hrel : isotropicImplicitPoly χ T (leftCauchyGreen (1 + H)) = 0) :
    leftCauchyGreen (1 + H) - 1 =
      (2 : ℝ) • ((-((χ 0 + χ 2) / (2 * χ 2))) • (1 : Matrix n n ℝ) +
        (-(χ 1 / (2 * χ 2))) • T + (-(χ 3 / (2 * χ 2))) • (T * T)) := by
  rw [isotropicImplicitPoly_def, h4, h5, h6, h7, h8] at hrel
  simp only [zero_smul, add_zero] at hrel
  ext i j
  have hij := congrArg (fun M : Matrix n n ℝ ↦ M i j) hrel
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul] at hij ⊢
  have h2ne : 2 * χ 2 ≠ 0 := mul_ne_zero two_ne_zero hχ2
  field_simp [hχ2, h2ne]
  linarith

/-- Small-strain nonlinear stress-strain identity: if
`leftCauchyGreen (1 + H) - 1 = (2 : ℝ) • (χ₀ • 1 + χ₁ • T + χ₂ • (T * T))`, then
`infinitesimalStrain H = (χ₀ • 1 + χ₁ • T + χ₂ • (T * T)) - (1 / 2 : ℝ) • (H * Hᵀ)`. -/
theorem infinitesimalStrain_eq_stressQuadratic_sub {χ₀ χ₁ χ₂ : ℝ} {T H : Matrix n n ℝ}
    (hB : leftCauchyGreen (1 + H) - 1 =
      (2 : ℝ) • (χ₀ • 1 + χ₁ • T + χ₂ • (T * T))) :
    Matrix.infinitesimalStrain H =
      (χ₀ • 1 + χ₁ • T + χ₂ • (T * T)) - (1 / 2 : ℝ) • (H * Hᵀ) := by
  have hexp : leftCauchyGreen (1 + H) - 1 =
      (2 : ℝ) • Matrix.infinitesimalStrain H + H * Hᵀ := by
    rw [leftCauchyGreen_one_add]
    abel
  rw [hexp] at hB
  have htwo : (2 : ℝ) • Matrix.infinitesimalStrain H =
      (2 : ℝ) • (χ₀ • 1 + χ₁ • T + χ₂ • (T * T)) - H * Hᵀ :=
    eq_sub_of_add_eq hB
  have hsc := congrArg ((1 / 2 : ℝ) • ·) htwo
  simpa only [smul_sub, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hsc

open scoped Matrix.Norms.Frobenius in
/-- Small-strain quadratic Frobenius remainder bound for the nonlinear stress-strain expansion:
if `leftCauchyGreen (1 + H) - 1 = (2 : ℝ) • (χ₀ • 1 + χ₁ • T + χ₂ • (T * T))`, then
`‖infinitesimalStrain H - (χ₀ • 1 + χ₁ • T + χ₂ • (T * T))‖ ≤ (1 / 2) * ‖H‖ ^ 2`. -/
theorem frobenius_norm_infinitesimalStrain_sub_stressQuadratic_le
    {χ₀ χ₁ χ₂ : ℝ} {T H : Matrix n n ℝ}
    (hB : leftCauchyGreen (1 + H) - 1 =
      (2 : ℝ) • (χ₀ • 1 + χ₁ • T + χ₂ • (T * T))) :
    ‖Matrix.infinitesimalStrain H - (χ₀ • 1 + χ₁ • T + χ₂ • (T * T))‖ ≤
      (1 / 2 : ℝ) * ‖H‖ ^ 2 := by
  rw [infinitesimalStrain_eq_stressQuadratic_sub hB, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖H * Hᵀ‖
      ≤ (1 / 2 : ℝ) * (‖H‖ * ‖Hᵀ‖) := by gcongr; exact frobenius_norm_mul H Hᵀ
    _ = (1 / 2 : ℝ) * ‖H‖ ^ 2 := by rw [frobenius_norm_transpose, sq]

end IsotropicImplicitPoly

/-! ### Multi-Dimensional Rajagopal Strain-Limiting Operator and Properties (i)–(iv) -/

open Filter
open scoped InnerProductSpace Matrix Topology

section SymMatrixCarrier

/-- Canonical finite-dimensional real inner product space of `d × d` real symmetric matrices,
realized as `selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)` equipped with the Frobenius
inner product `⟪A, B⟫_ℝ = (A.1ᵀ * B.1).trace = (A.1 * B.1).trace`. -/
abbrev SymMatrix (d : ℕ) : Type := ↥(selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))

/-- Every `A : SymMatrix d` is a symmetric matrix (`A.1.IsSymm`). -/
theorem SymMatrix.isSymm_coe {d : ℕ} (A : SymMatrix d) : A.1.IsSymm :=
  selfAdjoint.transpose_coe A

/-- On `SymMatrix d`, the Frobenius inner product equals `(A.1 * B.1).trace`. -/
theorem SymMatrix.inner_eq_trace_mul {d : ℕ} (A B : SymMatrix d) :
    ⟪A, B⟫_ℝ = (A.1 * B.1).trace := by
  rw [selfAdjoint.inner_eq_trace_mul, Matrix.trace_mul_comm]

/-- On `SymMatrix d`, the Frobenius inner product equals `(A.1ᵀ * B.1).trace`. -/
theorem SymMatrix.inner_eq_trace_transpose_mul {d : ℕ} (A B : SymMatrix d) :
    ⟪A, B⟫_ℝ = (A.1ᵀ * B.1).trace := by
  rw [selfAdjoint.transpose_coe, SymMatrix.inner_eq_trace_mul]

/-- `SymMatrix d` is nontrivial whenever `0 < d`. -/
theorem SymMatrix.nontrivial_of_pos {d : ℕ} (hd : 0 < d) : Nontrivial (SymMatrix d) := by
  refine ⟨⟨0, Submodule.zero_mem _⟩, ⟨1, IsSelfAdjoint.one _⟩, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : SymMatrix d ↦ M.1 ⟨0, hd⟩ ⟨0, hd⟩) h
  simp at h00

/-- Local nontriviality of `SymMatrix d` for positive dimension `[NeZero d]`. -/
local instance instNontrivialSymMatrix {d : ℕ} [NeZero d] : Nontrivial (SymMatrix d) :=
  SymMatrix.nontrivial_of_pos (NeZero.pos d)

end SymMatrixCarrier

/-! #### Scalar Radial Limiter Calculus -/

section ScalarLimiter

private noncomputable def limiterPsi (a b r : ℝ) : ℝ :=
  (1 + (b * r) ^ a) ^ (-(1 / a))

private noncomputable def limiterPhi (a b r : ℝ) : ℝ :=
  r * limiterPsi a b r

private lemma one_le_one_add_rpow {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (a : ℝ) :
    1 ≤ 1 + (b * r) ^ a := by
  linarith [Real.rpow_nonneg (mul_nonneg hb hr) a]

private lemma one_add_rpow_pos {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (a : ℝ) :
    0 < 1 + (b * r) ^ a :=
  zero_lt_one.trans_le (one_le_one_add_rpow hb hr a)

private lemma limiterPsi_pos {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 < limiterPsi a b r :=
  Real.rpow_pos_of_pos (one_add_rpow_pos hb hr a) _

private lemma limiterPsi_le_one {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    limiterPsi a b r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_rpow hb hr a)
    (neg_nonpos.mpr (by positivity))

private lemma limiterPsi_antitone {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    limiterPsi a b r₂ ≤ limiterPsi a b r₁ := by
  refine Real.rpow_le_rpow_of_nonpos (one_add_rpow_pos hb hr₁ a) ?_
    (neg_nonpos.mpr (by positivity))
  linarith [Real.rpow_le_rpow (mul_nonneg hb hr₁) (mul_le_mul_of_nonneg_left hle hb) ha.le]

private lemma limiterPhi_nonneg {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 ≤ limiterPhi a b r :=
  mul_nonneg hr (limiterPsi_pos hb hr).le

private lemma limiterPhi_zero (a b : ℝ) : limiterPhi a b 0 = 0 := by
  simp [limiterPhi]

private lemma limiterPhi_lt_one_div {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    limiterPhi a b r < 1 / b := by
  rcases eq_or_lt_of_le hr with rfl | hr'
  · rw [limiterPhi_zero]; positivity
  · have hbr : 0 < b * r := mul_pos hb hr'
    have hw : 0 < 1 + (b * r) ^ a := one_add_rpow_pos hb.le hr a
    have hlt : b * r < (1 + (b * r) ^ a) ^ (1 / a) := by
      have h1 : (b * r) ^ a < 1 + (b * r) ^ a := by linarith
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hbr.le a) h1 (one_div_pos.mpr ha)
      rwa [← Real.rpow_mul hbr.le, mul_one_div_cancel ha.ne', Real.rpow_one] at h2
    have hpsi : limiterPsi a b r = ((1 + (b * r) ^ a) ^ (1 / a))⁻¹ :=
      Real.rpow_neg hw.le (1 / a)
    rw [limiterPhi, hpsi, ← div_eq_mul_inv, div_lt_div_iff₀ (hbr.trans hlt) hb, one_mul, mul_comm]
    exact hlt

private lemma limiterPhi_eq_inv_form {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    limiterPhi a b r = (1 / b) * (1 + (b * r) ^ (-a)) ^ (-(1 / a)) := by
  have hbr : 0 < b * r := mul_pos hb hr
  have hbra : 0 < (b * r) ^ a := Real.rpow_pos_of_pos hbr a
  have h1 : 1 + (b * r) ^ a = (b * r) ^ a * (1 + (b * r) ^ (-a)) := by
    rw [mul_add, mul_one, ← Real.rpow_add hbr, add_neg_cancel, Real.rpow_zero, add_comm]
  have hpos2 : 0 < 1 + (b * r) ^ (-a) := by linarith [Real.rpow_pos_of_pos hbr (-a)]
  rw [limiterPhi, limiterPsi, h1, Real.mul_rpow hbra.le hpos2.le, ← Real.rpow_mul hbr.le,
    mul_neg, mul_one_div_cancel ha.ne', Real.rpow_neg_one, ← mul_assoc]
  congr 1
  field_simp [hb.ne', hr.ne']

private lemma tendsto_limiterPhi_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (limiterPhi a b) atTop (𝓝 (1 / b)) := by
  have hmul : Tendsto (fun r : ℝ ↦ b * r) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop hb
  have hrpow : Tendsto (fun r : ℝ ↦ (b * r) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp hmul
  have hinner : Tendsto (fun r : ℝ ↦ 1 + (b * r) ^ (-a)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrpow
  have houter : Tendsto (fun r : ℝ ↦ (1 + (b * r) ^ (-a)) ^ (-(1 / a))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (-(1 / a))) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hinner
  have hlim : Tendsto (fun r : ℝ ↦ (1 / b) * (1 + (b * r) ^ (-a)) ^ (-(1 / a))) atTop
      (𝓝 (1 / b)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul houter
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (limiterPhi_eq_inv_form ha hb hr).symm

private lemma continuousOn_limiterPhi {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ContinuousOn (limiterPhi a b) (Set.Ici 0) := by
  refine continuousOn_id.mul ?_
  intro r hr
  have hbr : ContinuousAt (fun x : ℝ ↦ (b * x) ^ a) r :=
    ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr ha.le).continuousAt
  have hw : ContinuousAt (fun x : ℝ ↦ 1 + (b * x) ^ a) r := continuousAt_const.add hbr
  exact (hw.rpow_const (Or.inl (one_add_rpow_pos hb hr a).ne')).continuousWithinAt

private lemma hasDerivAt_limiterPhi {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) :
    HasDerivAt (limiterPhi a b) ((1 + (b * r) ^ a) ^ (-(1 + 1 / a))) r := by
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have hcongr : limiterPhi a 0 = fun x : ℝ ↦ x := by
      ext x
      simp [limiterPhi, limiterPsi, Real.zero_rpow ha.ne']
    rw [hcongr, zero_mul, Real.zero_rpow ha.ne', add_zero, Real.one_rpow]
    exact hasDerivAt_id' r
  · have hbr : 0 < b * r := mul_pos hb' hr
    have hw_pos : 0 < 1 + (b * r) ^ a := one_add_rpow_pos hb'.le hr.le a
    have hd1 : HasDerivAt (fun x : ℝ ↦ b * x) b r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul b
    have hd2 : HasDerivAt (fun x : ℝ ↦ (b * x) ^ a) (b * a * (b * r) ^ (a - 1)) r :=
      hd1.rpow_const (Or.inl hbr.ne')
    have hd3 : HasDerivAt (fun x : ℝ ↦ 1 + (b * x) ^ a) (b * a * (b * r) ^ (a - 1)) r :=
      hd2.const_add 1
    have hdpsi : HasDerivAt (limiterPsi a b)
        ((b * a * (b * r) ^ (a - 1)) * (-(1 / a)) *
          (1 + (b * r) ^ a) ^ (-(1 / a) - 1)) r :=
      hd3.rpow_const (Or.inl hw_pos.ne')
    have hdphi := (hasDerivAt_id' r).mul hdpsi
    refine hdphi.congr_deriv ?_
    have hpow_br : r * (b * (b * r) ^ (a - 1)) = (b * r) ^ a := by
      rw [← mul_assoc, mul_comm r b, Real.rpow_sub_one hbr.ne' a]
      field_simp [hbr.ne']
    have hpow_w : (1 + (b * r) ^ a) ^ (-(1 / a)) =
        (1 + (b * r) ^ a) * (1 + (b * r) ^ a) ^ (-(1 / a) - 1) := by
      conv_lhs => rw [show -(1 / a) = 1 + (-(1 / a) - 1) by ring]
      rw [Real.rpow_add hw_pos, Real.rpow_one]
    simp only [limiterPsi, one_mul]
    have hmul : r * (b * a * (b * r) ^ (a - 1) * -(1 / a) *
        (1 + (b * r) ^ a) ^ (-(1 / a) - 1)) =
        -((b * r) ^ a) * (1 + (b * r) ^ a) ^ (-(1 / a) - 1) := by
      calc r * (b * a * (b * r) ^ (a - 1) * -(1 / a) *
              (1 + (b * r) ^ a) ^ (-(1 / a) - 1))
          = (r * (b * (b * r) ^ (a - 1))) * (a * -(1 / a)) *
              (1 + (b * r) ^ a) ^ (-(1 / a) - 1) := by ring
        _ = -((b * r) ^ a) * (1 + (b * r) ^ a) ^ (-(1 / a) - 1) := by
            rw [hpow_br, mul_neg, mul_one_div_cancel ha.ne', mul_neg, mul_one]
    rw [hmul, hpow_w, show -(1 + 1 / a) = -(1 / a) - 1 by ring]
    ring

private lemma limiterPhi_mvt_bounds {a b r₁ r₂ M : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) (hM : r₂ ≤ M) :
    (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * (r₂ - r₁) ≤ limiterPhi a b r₂ - limiterPhi a b r₁ ∧
      limiterPhi a b r₂ - limiterPhi a b r₁ ≤ r₂ - r₁ := by
  have hcont : ContinuousOn (limiterPhi a b) (Set.Icc r₁ r₂) :=
    (continuousOn_limiterPhi ha hb).mono fun x hx ↦ hr₁.trans hx.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (limiterPhi a b)
    (fun x ↦ (1 + (b * x) ^ a) ^ (-(1 + 1 / a))) hlt hcont
    (fun x hx ↦ hasDerivAt_limiterPhi ha hb (hr₁.trans_lt hx.1))
  have hc0 : 0 ≤ c := hr₁.trans hc.1.le
  have hdiff : 0 < r₂ - r₁ := sub_pos.mpr hlt
  have heq : limiterPhi a b r₂ - limiterPhi a b r₁ =
      (1 + (b * c) ^ a) ^ (-(1 + 1 / a)) * (r₂ - r₁) :=
    ((eq_div_iff hdiff.ne').mp hslope).symm
  rw [heq]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hdiff.le, ?_⟩
  · refine Real.rpow_le_rpow_of_nonpos (one_add_rpow_pos hb hc0 a) ?_
      (neg_nonpos.mpr (by positivity))
    have hcM : c ≤ M := hc.2.le.trans hM
    linarith [Real.rpow_le_rpow (mul_nonneg hb hc0) (mul_le_mul_of_nonneg_left hcM hb) ha.le]
  · have hle1 : (1 + (b * c) ^ a) ^ (-(1 + 1 / a)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_rpow hb hc0 a)
        (neg_nonpos.mpr (by positivity))
    nlinarith

private lemma limiterPhi_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    StrictMonoOn (limiterPhi a b) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hlt
  have h := (limiterPhi_mvt_bounds ha hb hr₁ hlt le_rfl).1
  have hpos : 0 < (1 + (b * r₂) ^ a) ^ (-(1 + 1 / a)) * (r₂ - r₁) :=
    mul_pos (Real.rpow_pos_of_pos (one_add_rpow_pos hb (hr₁.trans hlt.le) a) _) (sub_pos.mpr hlt)
  linarith

private lemma sq_limiterPhi_sub_le {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (limiterPhi a b r₁ - limiterPhi a b r₂) ^ 2 ≤ (r₁ - r₂) ^ 2 := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · obtain ⟨hlo, hhi⟩ := limiterPhi_mvt_bounds ha hb hr₁ hlt le_rfl
    have hnn : 0 ≤ limiterPhi a b r₂ - limiterPhi a b r₁ := by
      have : 0 ≤ (1 + (b * r₂) ^ a) ^ (-(1 + 1 / a)) * (r₂ - r₁) :=
        mul_nonneg (Real.rpow_nonneg (one_add_rpow_pos hb hr₂ a).le _) (sub_pos.mpr hlt).le
      linarith
    nlinarith
  · simp
  · obtain ⟨hlo, hhi⟩ := limiterPhi_mvt_bounds ha hb hr₂ hgt le_rfl
    have hnn : 0 ≤ limiterPhi a b r₁ - limiterPhi a b r₂ := by
      have : 0 ≤ (1 + (b * r₁) ^ a) ^ (-(1 + 1 / a)) * (r₁ - r₂) :=
        mul_nonneg (Real.rpow_nonneg (one_add_rpow_pos hb hr₁ a).le _) (sub_pos.mpr hgt).le
      linarith
    nlinarith

private lemma limiterPhi_sub_mul_ge_on_ball {a b r₁ r₂ M : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hM₁ : r₁ ≤ M) (hM₂ : r₂ ≤ M) :
    (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * (r₁ - r₂) ^ 2 ≤
      (limiterPhi a b r₁ - limiterPhi a b r₂) * (r₁ - r₂) := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have h := (limiterPhi_mvt_bounds ha hb hr₁ hlt hM₂).1
    have hmul := mul_le_mul_of_nonneg_right h (sub_pos.mpr hlt).le
    nlinarith
  · simp
  · have h := (limiterPhi_mvt_bounds ha hb hr₂ hgt hM₁).1
    have hmul := mul_le_mul_of_nonneg_right h (sub_pos.mpr hgt).le
    nlinarith

private lemma limiterPhi_mul_self_ge_linear {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    limiterPhi a b (1 / b) * r - limiterPhi a b (1 / b) * (1 / b) ≤ limiterPhi a b r * r := by
  have hr0 : 0 < 1 / b := one_div_pos.mpr hb
  have hm : 0 < limiterPhi a b (1 / b) := mul_pos hr0 (limiterPsi_pos hb.le hr0.le)
  rcases le_or_gt (1 / b) r with hge | hlt
  · have hmono : limiterPhi a b (1 / b) ≤ limiterPhi a b r :=
      (limiterPhi_strictMonoOn ha hb.le).monotoneOn hr0.le hr hge
    have hprod : limiterPhi a b (1 / b) * r ≤ limiterPhi a b r * r :=
      mul_le_mul_of_nonneg_right hmono hr
    linarith [mul_pos hm hr0]
  · have hnn : 0 ≤ limiterPhi a b r * r := mul_nonneg (limiterPhi_nonneg hb.le hr) hr
    nlinarith

end ScalarLimiter

/-! #### Vector Radial Limiter on Inner Product Spaces -/

section RadialLimiter

/-- Radial strain-limiting map `y ↦ (1 + (b * ‖y‖) ^ a) ^ (-(1 / a)) • y` on a real normed space. -/
noncomputable def radialLimiter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (y : F) : F :=
  ((1 + (b * ‖y‖) ^ a) ^ (-(1 / a))) • y

theorem radialLimiter_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (y : F) :
    radialLimiter a b y = ((1 + (b * ‖y‖) ^ a) ^ (-(1 / a))) • y := by rfl

@[simp, grind =]
theorem radialLimiter_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) :
    radialLimiter a b (0 : F) = 0 := by
  simp [radialLimiter_def]

@[simp, grind =]
theorem radialLimiter_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (y : F) :
    radialLimiter a b (-y) = -radialLimiter a b y := by
  simp [radialLimiter_def]

/-- Norm of `radialLimiter a b y` when `0 < a` and `0 < b`. -/
theorem norm_radialLimiter_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : F) :
    ‖radialLimiter a b y‖ ≤ 1 / b := by
  have hpsi : 0 < limiterPsi a b ‖y‖ := limiterPsi_pos hb.le (norm_nonneg y)
  have heq : ‖radialLimiter a b y‖ = limiterPhi a b ‖y‖ := by
    change ‖limiterPsi a b ‖y‖ • y‖ = limiterPhi a b ‖y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpsi, limiterPhi, mul_comm]
  rw [heq]
  exact (limiterPhi_lt_one_div ha hb (norm_nonneg y)).le

section InnerProductRadial

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma inner_radialLimiter_sub_eq (a b : ℝ) (y₁ y₂ : F) :
    ⟪radialLimiter a b y₁ - radialLimiter a b y₂, y₁ - y₂⟫_ℝ =
      (limiterPhi a b ‖y₁‖ - limiterPhi a b ‖y₂‖) * (‖y₁‖ - ‖y₂‖) +
        (limiterPsi a b ‖y₁‖ + limiterPsi a b ‖y₂‖) * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) := by
  change ⟪limiterPsi a b ‖y₁‖ • y₁ - limiterPsi a b ‖y₂‖ • y₂, y₁ - y₂⟫_ℝ = _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y₂ y₁]
  simp only [limiterPhi]
  ring

private lemma norm_radialLimiter_sub_sq_eq (a b : ℝ) (y₁ y₂ : F) :
    ‖radialLimiter a b y₁ - radialLimiter a b y₂‖ ^ 2 =
      (limiterPhi a b ‖y₁‖ - limiterPhi a b ‖y₂‖) ^ 2 +
        2 * limiterPsi a b ‖y₁‖ * limiterPsi a b ‖y₂‖ * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) := by
  change ‖limiterPsi a b ‖y₁‖ • y₁ - limiterPsi a b ‖y₂‖ • y₂‖ ^ 2 = _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [limiterPhi]
  ring

/-- Global strict monotonicity of `radialLimiter` on any real inner product space. -/
theorem inner_radialLimiter_sub_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {y₁ y₂ : F}
    (hy : y₁ ≠ y₂) :
    0 < ⟪radialLimiter a b y₁ - radialLimiter a b y₂, y₁ - y₂⟫_ℝ := by
  rw [inner_radialLimiter_sub_eq]
  have hcs : 0 ≤ ‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm y₁ y₂)
  have hpsi_sum : 0 < limiterPsi a b ‖y₁‖ + limiterPsi a b ‖y₂‖ :=
    add_pos (limiterPsi_pos hb (norm_nonneg y₁)) (limiterPsi_pos hb (norm_nonneg y₂))
  by_cases hr : ‖y₁‖ = ‖y₂‖
  · have hpos_diff : 0 < ‖y₁ - y₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
    rw [norm_sub_sq_real, hr] at hpos_diff
    have hcs_pos : 0 < ‖y₂‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ := by nlinarith
    have hterm2 : 0 < (limiterPsi a b ‖y₂‖ + limiterPsi a b ‖y₂‖) *
        (‖y₂‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) := by
      rw [← hr] at hpsi_sum ⊢
      exact mul_pos hpsi_sum (by rwa [hr])
    rw [hr, sub_self, zero_mul, zero_add]
    exact hterm2
  · have hterm1 : 0 < (limiterPhi a b ‖y₁‖ - limiterPhi a b ‖y₂‖) * (‖y₁‖ - ‖y₂‖) := by
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hphi := limiterPhi_strictMonoOn ha hb (norm_nonneg y₁) (norm_nonneg y₂) hlt
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hphi) (sub_neg.mpr hlt)
      · have hphi := limiterPhi_strictMonoOn ha hb (norm_nonneg y₂) (norm_nonneg y₁) hgt
        exact mul_pos (sub_pos.mpr hphi) (sub_pos.mpr hgt)
    exact add_pos_of_pos_of_nonneg hterm1 (mul_nonneg hpsi_sum.le hcs)

/-- Quantitative quadratic strong monotonicity of `radialLimiter` on bounded balls. -/
theorem inner_radialLimiter_sub_ge_on_ball {a b : ℝ} (M : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    {y₁ y₂ : F} (hy₁ : ‖y₁‖ ≤ M) (hy₂ : ‖y₂‖ ≤ M) :
    (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * ‖y₁ - y₂‖ ^ 2 ≤
      ⟪radialLimiter a b y₁ - radialLimiter a b y₂, y₁ - y₂⟫_ℝ := by
  have hM : 0 ≤ M := (norm_nonneg y₁).trans hy₁
  rw [inner_radialLimiter_sub_eq]
  have hcs : 0 ≤ ‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm y₁ y₂)
  have h1 := limiterPhi_sub_mul_ge_on_ball ha hb (norm_nonneg y₁) (norm_nonneg y₂) hy₁ hy₂
  have hpsi_ge (y : F) (hy : ‖y‖ ≤ M) :
      (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) ≤ limiterPsi a b ‖y‖ := by
    calc (1 + (b * M) ^ a) ^ (-(1 + 1 / a))
        ≤ (1 + (b * M) ^ a) ^ (-(1 / a)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_one_add_rpow hb hM a) (by linarith)
      _ ≤ limiterPsi a b ‖y‖ := limiterPsi_antitone ha hb (norm_nonneg y) hy
  have h2 : 2 * (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) ≤
      (limiterPsi a b ‖y₁‖ + limiterPsi a b ‖y₂‖) * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [hpsi_ge y₁ hy₁, hpsi_ge y₂ hy₂]) hcs
  have hident : (‖y₁‖ - ‖y₂‖) ^ 2 + 2 * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) = ‖y₁ - y₂‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  linarith [show (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * ‖y₁ - y₂‖ ^ 2 =
      (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * (‖y₁‖ - ‖y₂‖) ^ 2 +
        2 * (1 + (b * M) ^ a) ^ (-(1 + 1 / a)) * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) by
    rw [← hident]; ring]

/-- `radialLimiter a b` is globally `1`-Lipschitz (nonexpansive) on any real inner product space. -/
theorem norm_radialLimiter_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (y₁ y₂ : F) :
    ‖radialLimiter a b y₁ - radialLimiter a b y₂‖ ≤ ‖y₁ - y₂‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_radialLimiter_sub_sq_eq]
  have hcs : 0 ≤ ‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm y₁ y₂)
  have h1 := sq_limiterPhi_sub_le ha hb (norm_nonneg y₁) (norm_nonneg y₂)
  have hprod : limiterPsi a b ‖y₁‖ * limiterPsi a b ‖y₂‖ ≤ 1 := by
    calc limiterPsi a b ‖y₁‖ * limiterPsi a b ‖y₂‖
        ≤ 1 * 1 := mul_le_mul (limiterPsi_le_one ha hb (norm_nonneg y₁))
          (limiterPsi_le_one ha hb (norm_nonneg y₂))
          (limiterPsi_pos hb (norm_nonneg y₂)).le zero_le_one
      _ = 1 := one_mul 1
  have h2 : 2 * limiterPsi a b ‖y₁‖ * limiterPsi a b ‖y₂‖ * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) ≤
      2 * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) := by
    nlinarith
  have hident : (‖y₁‖ - ‖y₂‖) ^ 2 + 2 * (‖y₁‖ * ‖y₂‖ - ⟪y₁, y₂⟫_ℝ) = ‖y₁ - y₂‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  linarith

end InnerProductRadial

end RadialLimiter

/-! #### Rajagopal Compliance-Based Strain-Limiting Operator and Properties (i)–(iv) -/

section StrainLimitingOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Multi-dimensional Rajagopal compliance-based strain-limiting response operator
`T ↦ ((1 + (b * ‖K.posPow hsym (1 / 2) T‖) ^ a) ^ (-(1 / a))) • K T` for a symmetric compliance
operator `K : E →L[ℝ] E`. -/
noncomputable def strainLimitingOp (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (a b : ℝ) (T : E) : E :=
  ((1 + (b * ‖K.posPow hsym (1 / 2) T‖) ^ a) ^ (-(1 / a))) • K T

theorem strainLimitingOp_def (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (a b : ℝ) (T : E) :
    strainLimitingOp K hsym a b T =
      ((1 + (b * ‖K.posPow hsym (1 / 2) T‖) ^ a) ^ (-(1 / a))) • K T := by rfl

/-- Limiting strain threshold parameter `β = b / ‖K.posPow hsym (1 / 2)‖` governing the uniform
strain bound `‖strainLimitingOp K hsym a b T‖ ≤ 1 / β`. -/
noncomputable def limitingStrainBeta (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (b : ℝ) : ℝ :=
  b / ‖K.posPow hsym (1 / 2)‖

theorem limitingStrainBeta_def (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric) (b : ℝ) :
    limitingStrainBeta K hsym b = b / ‖K.posPow hsym (1 / 2)‖ := by rfl

@[simp, grind =]
theorem strainLimitingOp_zero_right (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (a b : ℝ) :
    strainLimitingOp K hsym a b 0 = 0 := by
  simp [strainLimitingOp_def]

@[simp, grind =]
theorem strainLimitingOp_neg (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (a b : ℝ) (T : E) :
    strainLimitingOp K hsym a b (-T) = -strainLimitingOp K hsym a b T := by
  simp [strainLimitingOp_def]

/-- Linear elastic reduction at `b = 0`: when `0 < a`, `strainLimitingOp K hsym a 0 T = K T`. -/
@[simp, grind =]
theorem strainLimitingOp_zero_b (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    {a : ℝ} (ha : 0 < a) (T : E) :
    strainLimitingOp K hsym a 0 T = K T := by
  rw [strainLimitingOp_def, zero_mul, Real.zero_rpow ha.ne', add_zero, Real.one_rpow, one_smul]

/-- Quotient-power form of `strainLimitingOp` for `0 ≤ b`. -/
theorem strainLimitingOp_eq_inv_rpow (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    {a b : ℝ} (hb : 0 ≤ b) (T : E) :
    strainLimitingOp K hsym a b T =
      ((1 + b ^ a * ‖K.posPow hsym (1 / 2) T‖ ^ a) ^ (1 / a))⁻¹ • K T := by
  rw [strainLimitingOp_def, ← Real.mul_rpow hb (norm_nonneg _),
    Real.rpow_neg (one_add_rpow_pos hb (norm_nonneg _) a).le]

/-- Symmetry of the canonical positive square root `S = K.posPow hsym (1 / 2)`:
`⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ`. -/
theorem inner_posPow_half_left (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric) (x y : E) :
    ⟪K.posPow hsym (1 / 2) x, y⟫_ℝ = ⟪x, K.posPow hsym (1 / 2) y⟫_ℝ :=
  K.isSymmetric_posPow hsym (1 / 2) x y

/-- Square-root composition identity `(K.posPow hsym (1 / 2)).comp (K.posPow hsym (1 / 2)) = K`
for a strictly positive symmetric operator `K`. -/
theorem posPow_half_comp_self (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) :
    (K.posPow hsym (1 / 2)).comp (K.posPow hsym (1 / 2)) = K := by
  rw [← K.posPow_add hsym hpos, add_halves, K.posPow_one]

/-- Symmetric square-root factorization of `strainLimitingOp`:
`strainLimitingOp K hsym a b T = S (radialLimiter a b (S T))` where `S = K.posPow hsym (1 / 2)`. -/
theorem strainLimitingOp_eq_posPow_radialLimiter (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ)
    (a b : ℝ) (T : E) :
    strainLimitingOp K hsym a b T =
      K.posPow hsym (1 / 2) (radialLimiter a b (K.posPow hsym (1 / 2) T)) := by
  rw [radialLimiter_def, map_smul, ← ContinuousLinearMap.comp_apply,
    posPow_half_comp_self K hsym hpos, strainLimitingOp_def]

/-- Operator-norm C*-square identity for the positive square root:
`‖K.posPow hsym (1 / 2)‖ ^ 2 = ‖K‖` when `K` is symmetric and strictly positive. -/
theorem norm_posPow_half_sq_eq_norm (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) :
    ‖K.posPow hsym (1 / 2)‖ ^ 2 = ‖K‖ := by
  set S := K.posPow hsym (1 / 2)
  have hSS : S.comp S = K := posPow_half_comp_self K hsym hpos
  refine le_antisymm ?_ ?_
  · have hle : ‖S‖ ≤ Real.sqrt ‖K‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg K), ← real_inner_self_eq_norm_sq,
        inner_posPow_half_left K hsym x (S x), ← ContinuousLinearMap.comp_apply, hSS]
      calc ⟪x, K x⟫_ℝ
          ≤ ‖x‖ * ‖K x‖ := real_inner_le_norm x (K x)
        _ ≤ ‖x‖ * (‖K‖ * ‖x‖) := mul_le_mul_of_nonneg_left (K.le_opNorm x) (norm_nonneg x)
        _ = ‖K‖ * ‖x‖ ^ 2 := by ring
    exact (pow_le_pow_left₀ (norm_nonneg S) hle 2).trans_eq (Real.sq_sqrt (norm_nonneg K))
  · calc ‖K‖ = ‖S.comp S‖ := by rw [hSS]
      _ ≤ ‖S‖ * ‖S‖ := S.opNorm_comp_le S
      _ = ‖S‖ ^ 2 := (sq ‖S‖).symm

/-- On a nontrivial space, `0 < ‖K.posPow hsym α‖` for any strictly positive symmetric `K`. -/
theorem norm_posPow_pos_of_nontrivial [Nontrivial E] (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) (α : ℝ) :
    0 < ‖K.posPow hsym α‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hinner := K.posPow_pos hsym hpos α v hv
  have hne : K.posPow hsym α v ≠ 0 := fun h0 ↦ by simp [h0] at hinner
  exact norm_pos_iff.mpr fun h0 ↦ hne (by simp [h0])

/-- Strict positivity of `limitingStrainBeta K hsym b` when `[Nontrivial E]` and `0 < b`. -/
theorem limitingStrainBeta_pos [Nontrivial E] (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ)
    {b : ℝ} (hb : 0 < b) :
    0 < limitingStrainBeta K hsym b :=
  div_pos hb (norm_posPow_pos_of_nontrivial K hsym hpos (1 / 2))

/-- Exact reciprocal formula `1 / limitingStrainBeta K hsym b = ‖K.posPow hsym (1 / 2)‖ / b`. -/
theorem one_div_limitingStrainBeta (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (b : ℝ) :
    1 / limitingStrainBeta K hsym b = ‖K.posPow hsym (1 / 2)‖ / b := by
  rw [limitingStrainBeta_def, one_div_div]

/-- Existence of a top unit eigenvector `u₀` of `K` achieving the operator norm of
`K.posPow hsym (1 / 2)`. -/
theorem exists_unit_eigenvector_posPow_half [Nontrivial E] (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) :
    ∃ u₀ : E, ‖u₀‖ = 1 ∧
      K.posPow hsym (1 / 2) u₀ = ‖K.posPow hsym (1 / 2)‖ • u₀ ∧
      K u₀ = (‖K.posPow hsym (1 / 2)‖ ^ 2) • u₀ := by
  set n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let e := hsym.eigenvectorBasis rfl
  let μ : Fin n → ℝ := fun i ↦ (hsym.eigenvalues rfl i) ^ (1 / 2 : ℝ)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ μ hne
  have hμ_pos (i : Fin n) : 0 < μ i :=
    Real.rpow_pos_of_pos (K.eigenvalues_pos_of_isSymmetric_pos hsym hpos rfl i) _
  set S := K.posPow hsym (1 / 2)
  have hS_eig (i : Fin n) : S (e i) = μ i • e i :=
    K.posPow_apply_eigenvectorBasis hsym rfl (1 / 2) i
  have hnorm_u : ‖e i₀‖ = 1 := e.orthonormal.norm_eq_one i₀
  have hS_norm : ‖S‖ = μ i₀ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (hμ_pos i₀).le fun x ↦ ?_
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hμ_pos i₀).le (norm_nonneg x)) ?_
      have hparseval_S : ‖S x‖ ^ 2 = ∑ i : Fin n, ⟪e i, S x⟫_ℝ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right (S x)).symm
      have hparseval_x : ‖x‖ ^ 2 = ∑ i : Fin n, ⟪e i, x⟫_ℝ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right x).symm
      rw [mul_pow, hparseval_S, hparseval_x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ⟪e i, S x⟫_ℝ = μ i * ⟪e i, x⟫_ℝ := by
        rw [← inner_posPow_half_left K hsym (e i) x, hS_eig i, inner_smul_left,
          RCLike.conj_to_real]
      rw [hcoord, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hμ_pos i).le (hi₀ i (Finset.mem_univ i)) 2) (sq_nonneg _)
    · have hle := S.le_opNorm (e i₀)
      rwa [hS_eig i₀, norm_smul, hnorm_u, mul_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (hμ_pos i₀)] at hle
  refine ⟨e i₀, hnorm_u, ?_, ?_⟩
  · rw [hS_norm]; exact hS_eig i₀
  · rw [← posPow_half_comp_self K hsym hpos, ContinuousLinearMap.comp_apply, hS_eig i₀,
      map_smul, hS_eig i₀, smul_smul, hS_norm, sq]

/-- **(i) Uniform strain bound**: for `0 < a`, `0 < b`, and strictly positive symmetric `K`,
`‖strainLimitingOp K hsym a b T‖ ≤ ‖K.posPow hsym (1 / 2)‖ / b` for every `T : E`. -/
theorem norm_strainLimitingOp_le (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (T : E) :
    ‖strainLimitingOp K hsym a b T‖ ≤ ‖K.posPow hsym (1 / 2)‖ / b := by
  rw [strainLimitingOp_eq_posPow_radialLimiter K hsym hpos]
  calc ‖K.posPow hsym (1 / 2) (radialLimiter a b (K.posPow hsym (1 / 2) T))‖
      ≤ ‖K.posPow hsym (1 / 2)‖ * ‖radialLimiter a b (K.posPow hsym (1 / 2) T)‖ :=
        (K.posPow hsym (1 / 2)).le_opNorm _
    _ ≤ ‖K.posPow hsym (1 / 2)‖ * (1 / b) :=
        mul_le_mul_of_nonneg_left (norm_radialLimiter_le ha hb _) (norm_nonneg _)
    _ = ‖K.posPow hsym (1 / 2)‖ / b := mul_one_div _ _

/-- **(i) Threshold form of uniform boundedness**:
`‖strainLimitingOp K hsym a b T‖ ≤ 1 / limitingStrainBeta K hsym b` for all `T : E`. -/
theorem norm_strainLimitingOp_le_one_div_beta (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (T : E) :
    ‖strainLimitingOp K hsym a b T‖ ≤ 1 / limitingStrainBeta K hsym b := by
  rw [one_div_limitingStrainBeta K hsym b]
  exact norm_strainLimitingOp_le K hsym hpos ha hb T

/-- The range of `T ↦ ‖strainLimitingOp K hsym a b T‖` is bounded above whenever `0 < a` and
`0 < b`. -/
theorem bddAbove_range_norm_strainLimitingOp (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BddAbove (Set.range fun T : E ↦ ‖strainLimitingOp K hsym a b T‖) :=
  ⟨‖K.posPow hsym (1 / 2)‖ / b, by
    rintro _ ⟨T, rfl⟩; exact norm_strainLimitingOp_le K hsym hpos ha hb T⟩

/-- **(i) Exact supremum of the strain-limiting operator**: on any nontrivial finite-dimensional
real inner product space, for `0 < a` and `0 < b`,
`⨆ T : E, ‖strainLimitingOp K hsym a b T‖ = 1 / limitingStrainBeta K hsym b`, attained
asymptotically along a top unit eigenvector of `K`. -/
theorem iSup_norm_strainLimitingOp_eq [Nontrivial E] (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (⨆ T : E, ‖strainLimitingOp K hsym a b T‖) = 1 / limitingStrainBeta K hsym b := by
  have hbdd := bddAbove_range_norm_strainLimitingOp K hsym hpos ha hb
  refine le_antisymm
    (ciSup_le fun T ↦ norm_strainLimitingOp_le_one_div_beta K hsym hpos ha hb T) ?_
  obtain ⟨u₀, hu₀_norm, hu₀_S, hu₀_K⟩ := exists_unit_eigenvector_posPow_half K hsym hpos
  set s := ‖K.posPow hsym (1 / 2)‖
  have hs : 0 < s := norm_posPow_pos_of_nontrivial K hsym hpos (1 / 2)
  have hray (t : ℝ) (ht : 0 < t) :
      ‖strainLimitingOp K hsym a b (t • u₀)‖ = s * limiterPhi a b (t * s) := by
    have hSt : ‖K.posPow hsym (1 / 2) (t • u₀)‖ = t * s := by
      rw [map_smul, hu₀_S, smul_smul, norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (mul_pos ht hs)]
    have hKt : K (t • u₀) = (t * s ^ 2) • u₀ := by
      rw [map_smul, hu₀_K, smul_smul]
    have hpsi : 0 < limiterPsi a b (t * s) := limiterPsi_pos hb.le (mul_pos ht hs).le
    rw [strainLimitingOp_def, hSt, hKt, smul_smul, norm_smul, hu₀_norm, mul_one]
    change |limiterPsi a b (t * s) * (t * s ^ 2)| = s * limiterPhi a b (t * s)
    rw [abs_of_pos (mul_pos hpsi (mul_pos ht (sq_pos_of_pos hs))), limiterPhi]
    ring
  have htend : Tendsto (fun t : ℝ ↦ ‖strainLimitingOp K hsym a b (t • u₀)‖) atTop
      (𝓝 (1 / limitingStrainBeta K hsym b)) := by
    have hscale : Tendsto (fun t : ℝ ↦ t * s) atTop atTop :=
      Filter.tendsto_id.atTop_mul_const hs
    have hphi_lim : Tendsto (fun t : ℝ ↦ s * limiterPhi a b (t * s)) atTop
        (𝓝 (s * (1 / b))) :=
      tendsto_const_nhds.mul ((tendsto_limiterPhi_atTop ha hb).comp hscale)
    rw [one_div_limitingStrainBeta K hsym b, ← mul_one_div]
    refine hphi_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hray t ht).symm
  exact le_of_tendsto htend
    (Eventually.of_forall fun t ↦ le_ciSup hbdd (t • u₀))

/-- **(ii) Global strict monotonicity**: for `0 < a`, `0 ≤ b`, and strictly positive symmetric `K`,
`0 < ⟪strainLimitingOp K hsym a b T₁ - strainLimitingOp K hsym a b T₂, T₁ - T₂⟫_ℝ` whenever
`T₁ ≠ T₂`. -/
theorem inner_strainLimitingOp_sub_pos (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {T₁ T₂ : E} (hT : T₁ ≠ T₂) :
    0 < ⟪strainLimitingOp K hsym a b T₁ - strainLimitingOp K hsym a b T₂, T₁ - T₂⟫_ℝ := by
  set S := K.posPow hsym (1 / 2)
  have hS_ne : S T₁ ≠ S T₂ := fun heq ↦ by
    have h0 : S (T₁ - T₂) = 0 := by rw [map_sub, heq, sub_self]
    have hK0 : K (T₁ - T₂) = 0 := by
      rw [← posPow_half_comp_self K hsym hpos, ContinuousLinearMap.comp_apply, h0, map_zero]
    have hpos_diff := hpos (T₁ - T₂) (sub_ne_zero.mpr hT)
    rw [hK0, inner_zero_left] at hpos_diff
    exact lt_irrefl 0 hpos_diff
  rw [strainLimitingOp_eq_posPow_radialLimiter K hsym hpos a b T₁,
    strainLimitingOp_eq_posPow_radialLimiter K hsym hpos a b T₂, ← map_sub,
    inner_posPow_half_left K hsym, map_sub]
  exact inner_radialLimiter_sub_pos ha hb hS_ne

/-- **(iii) Sharp global Lipschitz continuity**: for `0 < a`, `0 ≤ b`, and strictly positive
symmetric `K`, `‖strainLimitingOp K hsym a b T₁ - strainLimitingOp K hsym a b T₂‖ ≤
‖K‖ * ‖T₁ - T₂‖` for all `T₁, T₂ : E`. -/
theorem norm_strainLimitingOp_sub_le (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (T₁ T₂ : E) :
    ‖strainLimitingOp K hsym a b T₁ - strainLimitingOp K hsym a b T₂‖ ≤
      ‖K‖ * ‖T₁ - T₂‖ := by
  set S := K.posPow hsym (1 / 2)
  rw [strainLimitingOp_eq_posPow_radialLimiter K hsym hpos a b T₁,
    strainLimitingOp_eq_posPow_radialLimiter K hsym hpos a b T₂, ← map_sub]
  calc ‖S (radialLimiter a b (S T₁) - radialLimiter a b (S T₂))‖
      ≤ ‖S‖ * ‖radialLimiter a b (S T₁) - radialLimiter a b (S T₂)‖ := S.le_opNorm _
    _ ≤ ‖S‖ * ‖S T₁ - S T₂‖ :=
        mul_le_mul_of_nonneg_left (norm_radialLimiter_sub_le ha hb (S T₁) (S T₂)) (norm_nonneg S)
    _ = ‖S‖ * ‖S (T₁ - T₂)‖ := by rw [map_sub]
    _ ≤ ‖S‖ * (‖S‖ * ‖T₁ - T₂‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm (T₁ - T₂)) (norm_nonneg S)
    _ = ‖S‖ ^ 2 * ‖T₁ - T₂‖ := by ring
    _ = ‖K‖ * ‖T₁ - T₂‖ := by rw [norm_posPow_half_sq_eq_norm K hsym hpos]

/-- **(iii) Bundled `LipschitzWith` global regularity**: `strainLimitingOp K hsym a b` is globally
Lipschitz with sharp constant `‖K‖₊` whenever `0 < a` and `0 ≤ b`. -/
theorem lipschitzWith_strainLimitingOp (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    LipschitzWith ‖K‖₊ (strainLimitingOp K hsym a b) := by
  refine LipschitzWith.of_dist_le_mul fun T₁ T₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
  exact norm_strainLimitingOp_sub_le K hsym hpos ha hb T₁ T₂

/-- **(iv) Strict positivity away from zero**: for `0 < a`, `0 ≤ b`, and `T ≠ 0`,
`0 < ⟪strainLimitingOp K hsym a b T, T⟫_ℝ`. -/
theorem inner_strainLimitingOp_pos (K : E →L[ℝ] E) (hsym : K.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {T : E} (hT : T ≠ 0) :
    0 < ⟪strainLimitingOp K hsym a b T, T⟫_ℝ := by
  simpa using inner_strainLimitingOp_sub_pos K hsym hpos ha hb (T₂ := 0) hT

/-- **(iv) Uniform quadratic strong monotonicity on bounded balls**: on any nontrivial
finite-dimensional real inner product space, for `0 < a`, `0 ≤ b`, and any radius `R ≥ 0`, there
exists `μ_R > 0` such that `μ_R * ‖T₁ - T₂‖ ^ 2 ≤
⟪strainLimitingOp K hsym a b T₁ - strainLimitingOp K hsym a b T₂, T₁ - T₂⟫_ℝ` for all
`‖T₁‖ ≤ R` and `‖T₂‖ ≤ R`. -/
theorem exists_strongMonotone_ball_strainLimitingOp [Nontrivial E] (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ)
    {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 ≤ R) :
    ∃ μ_R > 0, ∀ T₁ T₂ : E, ‖T₁‖ ≤ R → ‖T₂‖ ≤ R →
      μ_R * ‖T₁ - T₂‖ ^ 2 ≤
        ⟪strainLimitingOp K hsym a b T₁ - strainLimitingOp K hsym a b T₂, T₁ - T₂⟫_ℝ := by
  set S := K.posPow hsym (1 / 2)
  set Sinv := K.posPow hsym (-(1 / 2))
  have hSinv_pos : 0 < ‖Sinv‖ := norm_posPow_pos_of_nontrivial K hsym hpos (-(1 / 2))
  set γ : ℝ := ‖Sinv‖⁻¹
  have hγ : 0 < γ := inv_pos.mpr hSinv_pos
  have hlower (v : E) : γ * ‖v‖ ≤ ‖S v‖ := by
    have hv : Sinv (S v) = v := by
      rw [← ContinuousLinearMap.comp_apply, K.posPow_neg_comp hsym hpos (1 / 2),
        ContinuousLinearMap.id_apply]
    have hle : ‖v‖ ≤ ‖Sinv‖ * ‖S v‖ := by
      calc ‖v‖ = ‖Sinv (S v)‖ := congrArg norm hv.symm
        _ ≤ ‖Sinv‖ * ‖S v‖ := Sinv.le_opNorm (S v)
    exact (inv_mul_le_iff₀ hSinv_pos).mpr hle
  set M := ‖S‖ * R
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg S) hR
  set cM := (1 + (b * M) ^ a) ^ (-(1 + 1 / a))
  have hcM : 0 < cM := Real.rpow_pos_of_pos (one_add_rpow_pos hb hM a) _
  refine ⟨cM * γ ^ 2, mul_pos hcM (sq_pos_of_pos hγ), fun T₁ T₂ hT₁ hT₂ ↦ ?_⟩
  have hST₁ : ‖S T₁‖ ≤ M := (S.le_opNorm T₁).trans (mul_le_mul_of_nonneg_left hT₁ (norm_nonneg S))
  have hST₂ : ‖S T₂‖ ≤ M := (S.le_opNorm T₂).trans (mul_le_mul_of_nonneg_left hT₂ (norm_nonneg S))
  rw [strainLimitingOp_eq_posPow_radialLimiter K hsym hpos a b T₁,
    strainLimitingOp_eq_posPow_radialLimiter K hsym hpos a b T₂, ← map_sub,
    inner_posPow_half_left K hsym, map_sub]
  have hball := inner_radialLimiter_sub_ge_on_ball M ha hb hST₁ hST₂
  have hnorm_sq : (γ * ‖T₁ - T₂‖) ^ 2 ≤ ‖S T₁ - S T₂‖ ^ 2 := by
    rw [← map_sub]
    exact pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) (hlower (T₁ - T₂)) 2
  calc cM * γ ^ 2 * ‖T₁ - T₂‖ ^ 2
      = cM * (γ * ‖T₁ - T₂‖) ^ 2 := by ring
    _ ≤ cM * ‖S T₁ - S T₂‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq hcM.le
    _ ≤ ⟪radialLimiter a b (S T₁) - radialLimiter a b (S T₂), S T₁ - S T₂⟫_ℝ := hball

/-- **(iv) Global linear-growth ($L^1$) coercivity**: on any nontrivial finite-dimensional real
inner product space, for `0 < a`, `0 < b`, and strictly positive symmetric `K`, there exist
`c₁ > 0` and `c₂ ≥ 0` such that `c₁ * ‖T‖ - c₂ ≤ ⟪strainLimitingOp K hsym a b T, T⟫_ℝ` for all
`T : E`. -/
theorem exists_coercive_strainLimitingOp [Nontrivial E] (K : E →L[ℝ] E)
    (hsym : K.toLinearMap.IsSymmetric) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪K v, v⟫_ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c₁ > 0, ∃ c₂ ≥ 0, ∀ T : E,
      c₁ * ‖T‖ - c₂ ≤ ⟪strainLimitingOp K hsym a b T, T⟫_ℝ := by
  set S := K.posPow hsym (1 / 2)
  set Sinv := K.posPow hsym (-(1 / 2))
  have hSinv_pos : 0 < ‖Sinv‖ := norm_posPow_pos_of_nontrivial K hsym hpos (-(1 / 2))
  set γ : ℝ := ‖Sinv‖⁻¹
  have hγ : 0 < γ := inv_pos.mpr hSinv_pos
  have hlower (T : E) : γ * ‖T‖ ≤ ‖S T‖ := by
    have hv : Sinv (S T) = T := by
      rw [← ContinuousLinearMap.comp_apply, K.posPow_neg_comp hsym hpos (1 / 2),
        ContinuousLinearMap.id_apply]
    have hle : ‖T‖ ≤ ‖Sinv‖ * ‖S T‖ := by
      calc ‖T‖ = ‖Sinv (S T)‖ := congrArg norm hv.symm
        _ ≤ ‖Sinv‖ * ‖S T‖ := Sinv.le_opNorm (S T)
    exact (inv_mul_le_iff₀ hSinv_pos).mpr hle
  set m := limiterPhi a b (1 / b)
  have hm : 0 < m := mul_pos (one_div_pos.mpr hb) (limiterPsi_pos hb.le (one_div_pos.mpr hb).le)
  refine ⟨m * γ, mul_pos hm hγ, m * (1 / b), mul_nonneg hm.le (one_div_pos.mpr hb).le, fun T ↦ ?_⟩
  have hident : ⟪strainLimitingOp K hsym a b T, T⟫_ℝ = limiterPhi a b ‖S T‖ * ‖S T‖ := by
    rw [strainLimitingOp_def, inner_smul_left, RCLike.conj_to_real,
      ← K.norm_posPow_half_sq hsym hpos T]
    change limiterPsi a b ‖S T‖ * ‖S T‖ ^ 2 = limiterPhi a b ‖S T‖ * ‖S T‖
    rw [limiterPhi]
    ring
  rw [hident]
  have hlin := limiterPhi_mul_self_ge_linear ha hb (norm_nonneg (S T))
  have hmon : m * (γ * ‖T‖) ≤ m * ‖S T‖ := mul_le_mul_of_nonneg_left (hlower T) hm.le
  linarith

end StrainLimitingOp

/-! ### Isotropic Lamé Compliance on `SymMatrix d` and 3D Concrete Instantiation -/

section LameCompliance

local instance instNontrivialSymMatrixThree : Nontrivial (SymMatrix 3) :=
  SymMatrix.nontrivial_of_pos (by decide)

/-- The symmetric identity tensor `I` in `SymMatrix d`. -/
def symmIdentity (d : ℕ) : SymMatrix d := ⟨1, IsSelfAdjoint.one _⟩

theorem symmIdentity_def (d : ℕ) : symmIdentity d = ⟨1, IsSelfAdjoint.one _⟩ := by rfl

@[simp, grind =]
theorem coe_symmIdentity (d : ℕ) :
    ((symmIdentity d : SymMatrix d) : Matrix (Fin d) (Fin d) ℝ) = 1 := by rfl

/-- The matrix trace functional `T ↦ T.1.trace` as a continuous linear functional on
`SymMatrix d`, represented via the Frobenius inner product with `symmIdentity d`. -/
noncomputable def symmTraceCLM (d : ℕ) : SymMatrix d →L[ℝ] ℝ :=
  innerSL ℝ (symmIdentity d)

theorem symmTraceCLM_def (d : ℕ) : symmTraceCLM d = innerSL ℝ (symmIdentity d) := by rfl

@[simp, grind =]
theorem symmTraceCLM_apply (d : ℕ) (T : SymMatrix d) :
    symmTraceCLM d T = T.1.trace := by
  rw [symmTraceCLM_def, innerSL_apply_apply, SymMatrix.inner_eq_trace_mul, coe_symmIdentity,
    Matrix.one_mul]

/-- The isotropic Lamé linear compliance operator on `SymMatrix d`:
`T ↦ (1 / (2 * μ)) • T - (lam / (2 * μ * (2 * μ + d * lam))) • T.1.trace • I`,
which inverts Hooke's stiffness law `ε ↦ 2 * μ • ε + lam • ε.1.trace • I` when `0 < μ` and
`0 < 2 * μ + d * lam`. -/
noncomputable def lameCompliance (d : ℕ) (μ lam : ℝ) : SymMatrix d →L[ℝ] SymMatrix d :=
  (1 / (2 * μ)) • ContinuousLinearMap.id ℝ (SymMatrix d) -
    (lam / (2 * μ * (2 * μ + (d : ℝ) * lam))) • (symmTraceCLM d).smulRight (symmIdentity d)

theorem lameCompliance_def (d : ℕ) (μ lam : ℝ) :
    lameCompliance d μ lam =
      (1 / (2 * μ)) • ContinuousLinearMap.id ℝ (SymMatrix d) -
        (lam / (2 * μ * (2 * μ + (d : ℝ) * lam))) •
          (symmTraceCLM d).smulRight (symmIdentity d) := by rfl

@[simp, grind =]
theorem lameCompliance_apply (d : ℕ) (μ lam : ℝ) (T : SymMatrix d) :
    lameCompliance d μ lam T =
      (1 / (2 * μ)) • T -
        (lam / (2 * μ * (2 * μ + (d : ℝ) * lam))) • (T.1.trace • symmIdentity d) := by
  simp only [lameCompliance_def, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, symmTraceCLM_apply]

/-- Matrix coercion of `lameCompliance d μ lam T`. -/
@[grind =]
theorem coe_lameCompliance_apply (d : ℕ) (μ lam : ℝ) (T : SymMatrix d) :
    ((lameCompliance d μ lam T : SymMatrix d) : Matrix (Fin d) (Fin d) ℝ) =
      (1 / (2 * μ)) • T.1 -
        (lam / (2 * μ * (2 * μ + (d : ℝ) * lam))) • T.1.trace • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp only [lameCompliance_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    coe_symmIdentity]

/-- `lameCompliance d μ lam` is symmetric with respect to the Frobenius inner product for all
dimension and Lamé parameter values. -/
theorem isSymmetric_lameCompliance (d : ℕ) (μ lam : ℝ) :
    (lameCompliance d μ lam).toLinearMap.IsSymmetric := fun S T ↦ by
  change ⟪lameCompliance d μ lam S, T⟫_ℝ = ⟪S, lameCompliance d μ lam T⟫_ℝ
  have hId_right (X : SymMatrix d) : ⟪symmIdentity d, X⟫_ℝ = X.1.trace := by
    rw [SymMatrix.inner_eq_trace_mul, coe_symmIdentity, Matrix.one_mul]
  have hId_left (X : SymMatrix d) : ⟪X, symmIdentity d⟫_ℝ = X.1.trace := by
    rw [real_inner_comm, hId_right]
  simp only [lameCompliance_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hId_right, hId_left]
  ring

/-- Orthogonal hydrostatic-deviatoric energy decomposition of `⟪lameCompliance d μ lam T, T⟫_ℝ`
when `0 < d`, `μ ≠ 0`, and `2 * μ + d * lam ≠ 0`. -/
theorem inner_lameCompliance_eq_dev_add_trace {d : ℕ} (hd : 0 < d) {μ lam : ℝ}
    (hμ : μ ≠ 0) (hκ : 2 * μ + (d : ℝ) * lam ≠ 0) (T : SymMatrix d) :
    ⟪lameCompliance d μ lam T, T⟫_ℝ =
      (1 / (2 * μ)) * ‖T - (T.1.trace / (d : ℝ)) • symmIdentity d‖ ^ 2 +
        (1 / ((d : ℝ) * (2 * μ + (d : ℝ) * lam))) * T.1.trace ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hId_sq : ⟪symmIdentity d, symmIdentity d⟫_ℝ = (d : ℝ) := by
    rw [SymMatrix.inner_eq_trace_mul, coe_symmIdentity, Matrix.one_mul]
    simp
  have hId_T : ⟪symmIdentity d, T⟫_ℝ = T.1.trace := by
    rw [SymMatrix.inner_eq_trace_mul, coe_symmIdentity, Matrix.one_mul]
  have hdev_sq : ‖T - (T.1.trace / (d : ℝ)) • symmIdentity d‖ ^ 2 =
      ‖T‖ ^ 2 - T.1.trace ^ 2 / (d : ℝ) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq (symmIdentity d), hId_sq, inner_smul_right,
      real_inner_comm (symmIdentity d) T, hId_T]
    field_simp
    ring
  rw [lameCompliance_apply, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    hId_T, hdev_sq]
  have hκ'' : 2 * μ + lam * (d : ℝ) ≠ 0 := by intro h0; exact hκ (by linarith)
  field_simp
  ring

/-- Strict positive-definiteness of the isotropic Lamé compliance operator `lameCompliance d μ lam`
under the thermodynamic stability conditions `0 < d`, `0 < μ`, and `0 < 2 * μ + d * lam`. -/
theorem inner_lameCompliance_pos {d : ℕ} (hd : 0 < d) {μ lam : ℝ}
    (hμ : 0 < μ) (hκ : 0 < 2 * μ + (d : ℝ) * lam) {T : SymMatrix d} (hT : T ≠ 0) :
    0 < ⟪lameCompliance d μ lam T, T⟫_ℝ := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [inner_lameCompliance_eq_dev_add_trace hd hμ.ne' hκ.ne' T]
  have hc1 : 0 < 1 / (2 * μ) := by positivity
  have hc2 : 0 < 1 / ((d : ℝ) * (2 * μ + (d : ℝ) * lam)) := by positivity
  by_cases htr : T.1.trace = 0
  · rw [htr, zero_div, zero_smul, sub_zero]
    simpa using mul_pos hc1 (sq_pos_of_pos (norm_pos_iff.mpr hT))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc1.le (sq_nonneg _))
      (mul_pos hc2 (sq_pos_of_ne_zero htr))

/-- **Concrete 3D isotropic Lamé instantiation of the Rajagopal strain-limiting model on
`SymMatrix 3`.**
For three-dimensional Lamé parameters `μ = 1`, `lam = 1` and strain-limiting parameters
`a = 2`, `b = 1`, the compliance tensor `K = lameCompliance 3 1 1` on the 6-dimensional real
inner product space `SymMatrix 3` is symmetric and strictly positive-definite, and its associated
Rajagopal strain-limiting operator simultaneously satisfies:
- positive limiting strain threshold `0 < β` and exact supremum `⨆ T, ‖F T‖ = 1 / β`;
- global strict monotonicity `0 < ⟪F T₁ - F T₂, T₁ - T₂⟫_ℝ` for all `T₁ ≠ T₂` (with explicit
  distinct hydrostatic and off-diagonal pure-shear stress tensors in `SymMatrix 3`);
- sharp global `‖K‖₊`-Lipschitz continuity; and
- global linear-growth ($L^1$) coercivity `c₁ * ‖T‖ - c₂ ≤ ⟪F T, T⟫_ℝ`. -/
theorem exists_lameStrainLimitingOp_threeDim_witness :
    let K : SymMatrix 3 →L[ℝ] SymMatrix 3 := lameCompliance 3 1 1
    let hsym : K.toLinearMap.IsSymmetric := isSymmetric_lameCompliance 3 1 1
    let F : SymMatrix 3 → SymMatrix 3 := strainLimitingOp K hsym 2 1
    let β : ℝ := limitingStrainBeta K hsym 1
    (∀ T : SymMatrix 3, T ≠ 0 → 0 < ⟪K T, T⟫_ℝ) ∧
      0 < β ∧
      (∀ T : SymMatrix 3, ‖F T‖ ≤ 1 / β) ∧
      (⨆ T : SymMatrix 3, ‖F T‖) = 1 / β ∧
      (∀ T₁ T₂ : SymMatrix 3, T₁ ≠ T₂ → 0 < ⟪F T₁ - F T₂, T₁ - T₂⟫_ℝ) ∧
      (∃ T_hyd T_shear : SymMatrix 3, T_hyd ≠ T_shear ∧ T_shear.1.trace = 0 ∧ T_shear ≠ 0 ∧
        0 < ⟪F T_hyd - F T_shear, T_hyd - T_shear⟫_ℝ) ∧
      LipschitzWith ‖K‖₊ F ∧
      (∃ c₁ > 0, ∃ c₂ ≥ 0, ∀ T : SymMatrix 3, c₁ * ‖T‖ - c₂ ≤ ⟪F T, T⟫_ℝ) := by
  intro K hsym F β
  have hpos : ∀ T : SymMatrix 3, T ≠ 0 → 0 < ⟪K T, T⟫_ℝ := fun T hT ↦
    inner_lameCompliance_pos (by decide) zero_lt_one (by norm_num) hT
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (0 : ℝ) < 1 := zero_lt_one
  let M_shear : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.single 0 1 1 + Matrix.single 1 0 1
  have hM_sa : IsSelfAdjoint M_shear := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [M_shear]
    rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
  let T_shear : SymMatrix 3 := ⟨M_shear, hM_sa⟩
  have hshear_coe : T_shear.1 = M_shear := rfl
  have hshear_tr : T_shear.1.trace = 0 := by
    rw [hshear_coe]
    simp only [M_shear, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.single_apply,
      Fin.sum_univ_three]
    norm_num
  have hshear_ne : T_shear ≠ 0 := by
    intro h0
    have h01 := congrArg (fun S : SymMatrix 3 ↦ S.1 0 1) h0
    rw [hshear_coe] at h01
    simp [M_shear] at h01
  have hhyd_ne_shear : symmIdentity 3 ≠ T_shear := by
    intro heq
    have h00 := congrArg (fun S : SymMatrix 3 ↦ S.1 0 0) heq
    rw [coe_symmIdentity, hshear_coe] at h00
    simp [M_shear] at h00
  refine ⟨hpos,
    limitingStrainBeta_pos K hsym hpos hb,
    fun T ↦ norm_strainLimitingOp_le_one_div_beta K hsym hpos ha hb T,
    iSup_norm_strainLimitingOp_eq K hsym hpos ha hb,
    fun T₁ T₂ hne ↦ inner_strainLimitingOp_sub_pos K hsym hpos ha hb.le hne,
    ⟨symmIdentity 3, T_shear, hhyd_ne_shear, hshear_tr, hshear_ne,
      inner_strainLimitingOp_sub_pos K hsym hpos ha hb.le hhyd_ne_shear⟩,
    lipschitzWith_strainLimitingOp K hsym hpos ha hb.le,
    exists_coercive_strainLimitingOp K hsym hpos ha hb⟩

end LameCompliance

end Papers.arxiv_2601_04628
