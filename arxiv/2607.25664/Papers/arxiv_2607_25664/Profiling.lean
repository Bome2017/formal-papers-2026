module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Forouhesh, "Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail", arXiv:2607.25664 (v1, 2026),
https://arxiv.org/abs/2607.25664v1. Original paper copyright (c) 2026 Mohammad Forouhesh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_25664.Convexity

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail

/-!
# Profiled Lasso Reduction and Smoothing Bias Bounds

Formalization of the symmetric positive-semidefinite matrix square root, the Tikhonov smoothing
matrix $S_\lambda = (I + \lambda_s L^\top L)^{-1}$, the profiling projection $P = I - S_\lambda$
and profiled design $M = P^{1/2} A$, the exact profiling lemma reducing joint optimization of
`cdObjective` over `(xBase, xSpec)` to a profiled Lasso problem in `xSpec` alone, the effective
noise decomposition, and the quadratic smoothing-bias and contraction bounds from
Mohammad Forouhesh, *Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail* (`arXiv:2607.25664v1`).

## Main declarations

- **Positive-semidefinite square root and profiling matrices**:
  `Papers.arxiv_2607_25664.psdSqrt`, `Papers.arxiv_2607_25664.psdSqrt_def`,
  `Papers.arxiv_2607_25664.psdSqrt_isHermitian`, `Papers.arxiv_2607_25664.psdSqrt_transpose`,
  `Papers.arxiv_2607_25664.psdSqrt_mul_self`, `Papers.arxiv_2607_25664.posSemidef_psdSqrt`,
  `Papers.arxiv_2607_25664.norm_psdSqrt_mulVec_sq`,
  `Papers.arxiv_2607_25664.smootherMatrix`, `Papers.arxiv_2607_25664.smootherMatrix_def`,
  `Papers.arxiv_2607_25664.smootherMatrix_isHermitian`,
  `Papers.arxiv_2607_25664.posDef_smootherMatrix`,
  `Papers.arxiv_2607_25664.posSemidef_smootherMatrix`,
  `Papers.arxiv_2607_25664.profileProjMatrix`, `Papers.arxiv_2607_25664.profileProjMatrix_def`,
  `Papers.arxiv_2607_25664.posSemidef_profileProjMatrix`,
  `Papers.arxiv_2607_25664.profileProjSqrt`, `Papers.arxiv_2607_25664.profileProjSqrt_def`,
  `Papers.arxiv_2607_25664.profileProjSqrt_isHermitian`,
  `Papers.arxiv_2607_25664.profileProjSqrt_transpose`,
  `Papers.arxiv_2607_25664.profileProjSqrt_mul_self`,
  `Papers.arxiv_2607_25664.profiledDesign`, `Papers.arxiv_2607_25664.profiledDesign_def`.
- **Exact profiling reduction (`\label{lem:profile}`, `\eqref{eq:profiled}`)**:
  `Papers.arxiv_2607_25664.profiledLassoObjective`,
  `Papers.arxiv_2607_25664.profiledLassoObjective_def`,
  `Papers.arxiv_2607_25664.cdObjective_eq_profiledLassoObjective_add`,
  `Papers.arxiv_2607_25664.cdObjective_profiled_min_val`,
  `Papers.arxiv_2607_25664.cdObjective_profiled_le_and_eq_iff`,
  `Papers.arxiv_2607_25664.isMinOn_cdObjective_iff_profiled`.
- **Effective noise and smoothing bias bounds (`\eqref{eq:effective-noise}`, `\eqref{eq:hbound}`)**:
  `Papers.arxiv_2607_25664.effectiveNoise_decomp`,
  `Papers.arxiv_2607_25664.norm_profileProjSqrt_mulVec_sq_le_smooth`,
  `Papers.arxiv_2607_25664.norm_profileProjSqrt_mulVec_le_sqrt_mul`,
  `Papers.arxiv_2607_25664.smoothingBias_norm_le`,
  `Papers.arxiv_2607_25664.norm_profileProjSqrt_mulVec_le`,
  `Papers.arxiv_2607_25664.norm_profileProjMatrix_mulVec_le`,
  `Papers.arxiv_2607_25664.norm_smootherMatrix_mulVec_le`,
  `Papers.arxiv_2607_25664.l2_opNorm_smootherMatrix_le_one`,
  `Papers.arxiv_2607_25664.l2_opNorm_profileProjSqrt_le_one`.

## Source correspondence

Read against `arXiv:2607.25664v1`:
- `sections/appendix.tex`, Subsection `\ref{app:theory-setup}`, Lemma `\ref{lem:profile}`,
  Equations `\eqref{eq:profiled}` and `\eqref{eq:effective-noise}`:
  `Papers.arxiv_2607_25664.smootherMatrix`, `Papers.arxiv_2607_25664.profileProjMatrix`,
  `Papers.arxiv_2607_25664.profileProjSqrt`, `Papers.arxiv_2607_25664.profiledDesign`,
  `Papers.arxiv_2607_25664.profiledLassoObjective`,
  `Papers.arxiv_2607_25664.cdObjective_eq_profiledLassoObjective_add`,
  `Papers.arxiv_2607_25664.cdObjective_profiled_min_val`,
  `Papers.arxiv_2607_25664.cdObjective_profiled_le_and_eq_iff`,
  `Papers.arxiv_2607_25664.isMinOn_cdObjective_iff_profiled`,
  `Papers.arxiv_2607_25664.effectiveNoise_decomp`.
- `sections/appendix.tex`, Step 1 of Theorem `\ref{thm:identifiability}`,
  Equation `\eqref{eq:hbound}`:
  `Papers.arxiv_2607_25664.norm_profileProjSqrt_mulVec_sq_le_smooth`,
  `Papers.arxiv_2607_25664.norm_profileProjSqrt_mulVec_le_sqrt_mul`,
  `Papers.arxiv_2607_25664.smoothingBias_norm_le`,
  `Papers.arxiv_2607_25664.norm_profileProjSqrt_mulVec_le`,
  `Papers.arxiv_2607_25664.norm_profileProjMatrix_mulVec_le`,
  `Papers.arxiv_2607_25664.norm_smootherMatrix_mulVec_le`,
  `Papers.arxiv_2607_25664.l2_opNorm_smootherMatrix_le_one`,
  `Papers.arxiv_2607_25664.l2_opNorm_profileProjSqrt_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25664

open Matrix
open scoped RealInnerProductSpace

/-! ### Positive-semidefinite matrix square root and profiling operators -/

section MatrixSqrtAndProfiling

private lemma toEuclideanLin_mul_apply {m k n : ℕ}
    (M : Matrix (Fin m) (Fin k) ℝ) (N : Matrix (Fin k) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i
  simp [Matrix.mulVec_mulVec]

/-- Symmetric positive-semidefinite square root `B^{1/2} = U diag(√λ_i) Uᴴ` of a real
positive-semidefinite matrix `B`. -/
noncomputable def psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) : Matrix n n ℝ :=
  (hB.1.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hB.1.eigenvalues i)) *
    star (hB.1.eigenvectorUnitary : Matrix n n ℝ)

/-- Definitional unfolding of `Papers.arxiv_2607_25664.psdSqrt`. -/
theorem psdSqrt_def {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    psdSqrt hB = (hB.1.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i ↦ Real.sqrt (hB.1.eigenvalues i)) *
      star (hB.1.eigenvectorUnitary : Matrix n n ℝ) :=
  rfl

/-- `psdSqrt hB` is Hermitian. -/
theorem psdSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (psdSqrt hB).IsHermitian := by
  rw [psdSqrt_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hstar : (star (hB.1.eigenvectorUnitary : Matrix n n ℝ))ᴴ =
      (hB.1.eigenvectorUnitary : Matrix n n ℝ) := by
    rw [← star_eq_conjTranspose, star_star]
  have hU : (hB.1.eigenvectorUnitary : Matrix n n ℝ)ᴴ =
      star (hB.1.eigenvectorUnitary : Matrix n n ℝ) :=
    (star_eq_conjTranspose _).symm
  have hdiag : (Matrix.diagonal (fun i ↦ Real.sqrt (hB.1.eigenvalues i)))ᴴ =
      Matrix.diagonal (fun i ↦ Real.sqrt (hB.1.eigenvalues i)) := by
    simp
  rw [hstar, hdiag, hU, Matrix.mul_assoc]

/-- `psdSqrt hB` equals its own transpose. -/
theorem psdSqrt_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (psdSqrt hB)ᵀ = psdSqrt hB := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact psdSqrt_isHermitian hB

/-- Squaring `psdSqrt hB` recovers `B`. -/
@[simp, grind =]
theorem psdSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    psdSqrt hB * psdSqrt hB = B := by
  let U : Matrix n n ℝ := hB.1.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ Real.sqrt (hB.1.eigenvalues i)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
  have hdd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hB.1.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hB.eigenvalues_nonneg i)
  calc psdSqrt hB * psdSqrt hB
      = (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U) := rfl
    _ = U * (Matrix.diagonal d * ((star U * U) * Matrix.diagonal d)) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
          rw [hUU, Matrix.one_mul]
    _ = U * Matrix.diagonal hB.1.eigenvalues * star U := by
          rw [hdd]
    _ = B := by
          simpa [U, Unitary.conjStarAlgAut_apply] using hB.1.spectral_theorem.symm

/-- `psdSqrt hB` is positive semidefinite. -/
theorem posSemidef_psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (psdSqrt hB).PosSemidef := by
  let U : Matrix n n ℝ := hB.1.eigenvectorUnitary
  let Q : Matrix n n ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i))) * star U
  have hQ : Qᴴ * Q = psdSqrt hB := by
    have hU : (star U)ᴴ = U := by
      rw [← star_eq_conjTranspose, star_star]
    have hdiag :
        (Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i))))ᴴ =
          Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i))) := by
      simp
    have hdd :
        Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i))) *
          Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i))) =
          Matrix.diagonal (fun i ↦ Real.sqrt (hB.1.eigenvalues i)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
    calc Qᴴ * Q
        = U * (Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i))) *
            Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (hB.1.eigenvalues i)))) * star U := by
            simp only [Q, Matrix.conjTranspose_mul, hU, hdiag, Matrix.mul_assoc]
      _ = psdSqrt hB := by
            rw [hdd]
            rfl
  rw [← hQ]
  exact Matrix.posSemidef_conjTranspose_mul_self Q

/-- Quadratic form identity `‖(psdSqrt hB) v‖₂² = vᵀ B v`. -/
theorem norm_psdSqrt_mulVec_sq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) (v : EuclideanSpace ℝ n) :
    ‖(psdSqrt hB).toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  have htoLp : (psdSqrt hB).toEuclideanLin v = WithLp.toLp 2 (psdSqrt hB *ᵥ v.ofLp) := rfl
  rw [htoLp, PaperLib.Matrix.norm_toLp_mulVec_sq, psdSqrt_transpose hB, psdSqrt_mul_self hB]

/-- Tikhonov smoothing matrix `S_λ = (I + λ_s Lᵀ L)⁻¹`. -/
noncomputable def smootherMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (1 + lamSmooth • (Lᵀ * L))⁻¹

/-- Definitional unfolding of `Papers.arxiv_2607_25664.smootherMatrix`. -/
theorem smootherMatrix_def {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    smootherMatrix L lamSmooth = (1 + lamSmooth • (Lᵀ * L))⁻¹ :=
  rfl

/-- Positive definiteness of `smootherMatrix L lamSmooth` for `0 ≤ lamSmooth`. -/
theorem posDef_smootherMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (smootherMatrix L lamSmooth).PosDef :=
  (posDef_smoothPrior L hSmooth).inv

/-- Positive semidefiniteness of `smootherMatrix L lamSmooth` for `0 ≤ lamSmooth`. -/
theorem posSemidef_smootherMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (smootherMatrix L lamSmooth).PosSemidef :=
  (posDef_smootherMatrix L hSmooth).posSemidef

/-- Symmetry of `smootherMatrix L lamSmooth` for `0 ≤ lamSmooth`. -/
theorem smootherMatrix_isHermitian {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (smootherMatrix L lamSmooth).IsHermitian :=
  (posDef_smootherMatrix L hSmooth).1

/-- Transpose of `smootherMatrix L lamSmooth` equals itself for `0 ≤ lamSmooth`. -/
theorem smootherMatrix_transpose {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (smootherMatrix L lamSmooth)ᵀ = smootherMatrix L lamSmooth := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact smootherMatrix_isHermitian L hSmooth

/-- Left inverse identity `(I + λ_s Lᵀ L) * S_λ = I` for `0 ≤ lamSmooth`. -/
@[simp]
theorem one_add_mul_smootherMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (1 + lamSmooth • (Lᵀ * L)) * smootherMatrix L lamSmooth = 1 := by
  let _ := (posDef_smoothPrior L hSmooth).isUnit.invertible
  simp [smootherMatrix_def]

/-- Right inverse identity `S_λ * (I + λ_s Lᵀ L) = I` for `0 ≤ lamSmooth`. -/
@[simp]
theorem smootherMatrix_mul_one_add {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    smootherMatrix L lamSmooth * (1 + lamSmooth • (Lᵀ * L)) = 1 := by
  let _ := (posDef_smoothPrior L hSmooth).isUnit.invertible
  simp [smootherMatrix_def]

/-- Profiling projection matrix `P = I - S_λ`. -/
noncomputable def profileProjMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  1 - smootherMatrix L lamSmooth

/-- Definitional unfolding of `Papers.arxiv_2607_25664.profileProjMatrix`. -/
theorem profileProjMatrix_def {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    profileProjMatrix L lamSmooth = 1 - smootherMatrix L lamSmooth :=
  rfl

/-- Positive semidefiniteness of `profileProjMatrix L lamSmooth` for `0 ≤ lamSmooth`. -/
theorem posSemidef_profileProjMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (profileProjMatrix L lamSmooth).PosSemidef := by
  simpa [profileProjMatrix_def, smootherMatrix_def] using
    posSemidef_schurComplement (1 : Matrix (Fin T) (Fin T) ℝ) L hSmooth

/-- Symmetric PSD square root `P^{1/2}` of `P = I - S_λ`. -/
noncomputable def profileProjSqrt {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) : Matrix (Fin T) (Fin T) ℝ :=
  psdSqrt (posSemidef_profileProjMatrix L hSmooth)

/-- Definitional unfolding of `Papers.arxiv_2607_25664.profileProjSqrt`. -/
theorem profileProjSqrt_def {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    profileProjSqrt L hSmooth = psdSqrt (posSemidef_profileProjMatrix L hSmooth) :=
  rfl

/-- Symmetry of `profileProjSqrt L hSmooth`. -/
theorem profileProjSqrt_isHermitian {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (profileProjSqrt L hSmooth).IsHermitian :=
  psdSqrt_isHermitian _

/-- Transpose of `profileProjSqrt L hSmooth` equals itself. -/
theorem profileProjSqrt_transpose {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (profileProjSqrt L hSmooth)ᵀ = profileProjSqrt L hSmooth :=
  psdSqrt_transpose _

/-- Squaring `profileProjSqrt L hSmooth` recovers `profileProjMatrix L lamSmooth`. -/
@[simp, grind =]
theorem profileProjSqrt_mul_self {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    profileProjSqrt L hSmooth * profileProjSqrt L hSmooth = profileProjMatrix L lamSmooth :=
  psdSqrt_mul_self _

/-- Profiled design matrix `M = P^{1/2} A`. -/
noncomputable def profiledDesign {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    Matrix (Fin T) (Fin T) ℝ :=
  profileProjSqrt L hSmooth * A

/-- Definitional unfolding of `Papers.arxiv_2607_25664.profiledDesign`. -/
theorem profiledDesign_def {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    profiledDesign A L hSmooth = profileProjSqrt L hSmooth * A :=
  rfl

end MatrixSqrtAndProfiling

/-! ### Exact profiling reduction (`lem:profile`, `eq:profiled`) -/

section ExactProfiling

/-- Profiled Lasso objective `‖y - M xSpec‖₂² + lamSparse * ‖xSpec‖₁`. -/
noncomputable def profiledLassoObjective {T : ℕ} (y : EuclideanSpace ℝ (Fin T))
    (M : Matrix (Fin T) (Fin T) ℝ) (lamSparse : ℝ)
    (xSpec : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ‖y - M.toEuclideanLin xSpec‖ ^ 2 + lamSparse * ∑ i : Fin T, |xSpec i|

/-- Definitional unfolding of `Papers.arxiv_2607_25664.profiledLassoObjective`. -/
theorem profiledLassoObjective_def {T : ℕ} (y : EuclideanSpace ℝ (Fin T))
    (M : Matrix (Fin T) (Fin T) ℝ) (lamSparse : ℝ)
    (xSpec : EuclideanSpace ℝ (Fin T)) :
    profiledLassoObjective y M lamSparse xSpec =
      ‖y - M.toEuclideanLin xSpec‖ ^ 2 + lamSparse * ∑ i : Fin T, |xSpec i| :=
  rfl

private lemma smoother_inner_orthogonality {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth : ℝ) (S : Matrix (Fin T) (Fin T) ℝ)
    (hS : (1 + lamSmooth • (Lᵀ * L)) * S = 1) (r d : EuclideanSpace ℝ (Fin T)) :
    ⟪S.toEuclideanLin r - r, d⟫ +
      lamSmooth * ⟪L.toEuclideanLin (S.toEuclideanLin r), L.toEuclideanLin d⟫ = 0 := by
  let xStar : EuclideanSpace ℝ (Fin T) := S.toEuclideanLin r
  have hxStar_lp : xStar.ofLp = S *ᵥ r.ofLp := rfl
  have hEL : xStar.ofLp + lamSmooth • (Lᵀ *ᵥ (L *ᵥ xStar.ofLp)) = r.ofLp := by
    calc xStar.ofLp + lamSmooth • (Lᵀ *ᵥ (L *ᵥ xStar.ofLp))
        = (1 + lamSmooth • (Lᵀ * L)) *ᵥ (S *ᵥ r.ofLp) := by
            rw [hxStar_lp, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
              Matrix.mulVec_mulVec]
      _ = ((1 + lamSmooth • (Lᵀ * L)) * S) *ᵥ r.ofLp := by
            rw [Matrix.mulVec_mulVec]
      _ = r.ofLp := by
            rw [hS, Matrix.one_mulVec]
  have h1 : ⟪xStar - r, d⟫ = (xStar.ofLp - r.ofLp) ⬝ᵥ d.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have h2 : ⟪L.toEuclideanLin xStar, L.toEuclideanLin d⟫ =
      (Lᵀ *ᵥ (L *ᵥ xStar.ofLp)) ⬝ᵥ d.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (L *ᵥ xStar.ofLp) ⬝ᵥ (L *ᵥ d.ofLp) = (Lᵀ *ᵥ (L *ᵥ xStar.ofLp)) ⬝ᵥ d.ofLp
    rw [Matrix.dotProduct_mulVec]
    congr 1
    exact (Matrix.mulVec_transpose L (L *ᵥ xStar.ofLp)).symm
  change ⟪xStar - r, d⟫ + lamSmooth * ⟪L.toEuclideanLin xStar, L.toEuclideanLin d⟫ = 0
  rw [h1, h2, dotProduct_comm (Lᵀ *ᵥ (L *ᵥ xStar.ofLp)) d.ofLp, ← smul_eq_mul,
    ← dotProduct_smul, dotProduct_comm d.ofLp _, ← add_dotProduct]
  have hzero : (xStar.ofLp - r.ofLp) + lamSmooth • (Lᵀ *ᵥ (L *ᵥ xStar.ofLp)) = 0 := by
    ext i
    have hi := congr_fun hEL i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linarith
  rw [hzero, zero_dotProduct]

private lemma inner_quadratic_completion_raw {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth : ℝ) (S Psqrt : Matrix (Fin T) (Fin T) ℝ)
    (hS : (1 + lamSmooth • (Lᵀ * L)) * S = 1)
    (hP : Psqrtᵀ * Psqrt = 1 - S)
    (r xBase : EuclideanSpace ℝ (Fin T)) :
    ‖r - xBase‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin xBase‖ ^ 2 =
      ‖Psqrt.toEuclideanLin r‖ ^ 2 +
        (‖xBase - S.toEuclideanLin r‖ ^ 2 +
          lamSmooth * ‖L.toEuclideanLin (xBase - S.toEuclideanLin r)‖ ^ 2) := by
  let xStar : EuclideanSpace ℝ (Fin T) := S.toEuclideanLin r
  let d : EuclideanSpace ℝ (Fin T) := xBase - xStar
  have horth_d : ⟪xStar - r, d⟫ +
      lamSmooth * ⟪L.toEuclideanLin xStar, L.toEuclideanLin d⟫ = 0 :=
    smoother_inner_orthogonality L lamSmooth S hS r d
  have horth_x : ⟪xStar - r, xStar⟫ +
      lamSmooth * ⟪L.toEuclideanLin xStar, L.toEuclideanLin xStar⟫ = 0 :=
    smoother_inner_orthogonality L lamSmooth S hS r xStar
  have hP_quad : ‖Psqrt.toEuclideanLin r‖ ^ 2 = r.ofLp ⬝ᵥ ((1 - S) *ᵥ r.ofLp) := by
    have htoLp : Psqrt.toEuclideanLin r = WithLp.toLp 2 (Psqrt *ᵥ r.ofLp) := rfl
    rw [htoLp, PaperLib.Matrix.norm_toLp_mulVec_sq, hP]
  have hP_val : ‖Psqrt.toEuclideanLin r‖ ^ 2 =
      ‖r - xStar‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin xStar‖ ^ 2 := by
    rw [hP_quad, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hrr : r.ofLp ⬝ᵥ r.ofLp = ‖r‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    have hrx : r.ofLp ⬝ᵥ (S *ᵥ r.ofLp) = ⟪r, xStar⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have hrx_norm : ‖r - xStar‖ ^ 2 = ‖r‖ ^ 2 - 2 * ⟪r, xStar⟫ + ‖xStar‖ ^ 2 :=
      norm_sub_sq_real r xStar
    have hxx_norm : ‖xStar‖ ^ 2 = ⟪xStar, xStar⟫ := (real_inner_self_eq_norm_sq xStar).symm
    have hLxx_norm : ‖L.toEuclideanLin xStar‖ ^ 2 =
        ⟪L.toEuclideanLin xStar, L.toEuclideanLin xStar⟫ :=
      (real_inner_self_eq_norm_sq (L.toEuclideanLin xStar)).symm
    have hcomm : ⟪xStar - r, xStar⟫ = ⟪xStar, xStar⟫ - ⟪r, xStar⟫ := by
      rw [inner_sub_left]
    rw [hrr, hrx, hrx_norm, hxx_norm, hLxx_norm]
    linarith
  have hrxB : r - xBase = (r - xStar) - d := by
    simp only [d]
    abel
  have hxB : xBase = xStar + d := by
    simp only [d]
    abel
  have h1 : ‖r - xBase‖ ^ 2 = ‖r - xStar‖ ^ 2 - 2 * ⟪r - xStar, d⟫ + ‖d‖ ^ 2 := by
    rw [hrxB, norm_sub_sq_real]
  have h2 : ‖L.toEuclideanLin xBase‖ ^ 2 =
      ‖L.toEuclideanLin xStar‖ ^ 2 + 2 * ⟪L.toEuclideanLin xStar, L.toEuclideanLin d⟫ +
        ‖L.toEuclideanLin d‖ ^ 2 := by
    rw [hxB, map_add, norm_add_sq_real]
  have hneg : ⟪r - xStar, d⟫ = -⟪xStar - r, d⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [hP_val, h1, h2, hneg]
  change ‖r - xStar‖ ^ 2 - 2 * (-⟪xStar - r, d⟫) + ‖d‖ ^ 2 +
      lamSmooth * (‖L.toEuclideanLin xStar‖ ^ 2 + 2 * ⟪L.toEuclideanLin xStar, L.toEuclideanLin d⟫ +
        ‖L.toEuclideanLin d‖ ^ 2) =
    (‖r - xStar‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin xStar‖ ^ 2) +
      (‖d‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin d‖ ^ 2)
  linarith

private lemma cdObjective_eq_profiled_raw {T m : ℕ}
    (b : EuclideanSpace ℝ (Fin T)) (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth lamSparse : ℝ)
    (S Psqrt : Matrix (Fin T) (Fin T) ℝ)
    (hS : (1 + lamSmooth • (Lᵀ * L)) * S = 1)
    (hP : Psqrtᵀ * Psqrt = 1 - S)
    (xBase xSpec : EuclideanSpace ℝ (Fin T)) :
    cdObjective b A L lamSmooth lamSparse xBase xSpec =
      profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpec +
      (‖xBase - S.toEuclideanLin (b - A.toEuclideanLin xSpec)‖ ^ 2 +
        lamSmooth *
          ‖L.toEuclideanLin (xBase - S.toEuclideanLin (b - A.toEuclideanLin xSpec))‖ ^ 2) := by
  rw [cdObjective_def, cdSmoothPart_def, profiledLassoObjective_def]
  have hsub1 : b - (xBase + A.toEuclideanLin xSpec) = (b - A.toEuclideanLin xSpec) - xBase := by
    abel
  have hquad := inner_quadratic_completion_raw L lamSmooth S Psqrt hS hP
    (b - A.toEuclideanLin xSpec) xBase
  have hsub2 : Psqrt.toEuclideanLin (b - A.toEuclideanLin xSpec) =
      Psqrt.toEuclideanLin b - (Psqrt * A).toEuclideanLin xSpec := by
    rw [map_sub, toEuclideanLin_mul_apply]
  rw [hsub1, hquad, hsub2]
  ring

private lemma isMinOn_cdObjective_iff_profiled_raw {T m : ℕ}
    (b : EuclideanSpace ℝ (Fin T)) (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (lamSparse : ℝ) (S Psqrt : Matrix (Fin T) (Fin T) ℝ)
    (hS : (1 + lamSmooth • (Lᵀ * L)) * S = 1)
    (hP : Psqrtᵀ * Psqrt = 1 - S)
    (xBaseHat xSpecHat : EuclideanSpace ℝ (Fin T)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        cdObjective b A L lamSmooth lamSparse p.1 p.2) Set.univ (xBaseHat, xSpecHat) ↔
      IsMinOn (profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse)
        Set.univ xSpecHat ∧
      xBaseHat = S.toEuclideanLin (b - A.toEuclideanLin xSpecHat) := by
  let xBaseOf : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) :=
    fun xSpec ↦ S.toEuclideanLin (b - A.toEuclideanLin xSpec)
  have hmin_val : ∀ xSpec : EuclideanSpace ℝ (Fin T),
      cdObjective b A L lamSmooth lamSparse (xBaseOf xSpec) xSpec =
        profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpec := by
    intro xSpec
    rw [cdObjective_eq_profiled_raw b A L lamSmooth lamSparse S Psqrt hS hP (xBaseOf xSpec) xSpec]
    simp [xBaseOf]
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hopt : cdObjective b A L lamSmooth lamSparse xBaseHat xSpecHat ≤
        profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpecHat :=
      (hmin (xBaseOf xSpecHat, xSpecHat)).trans_eq (hmin_val xSpecHat)
    rw [cdObjective_eq_profiled_raw b A L lamSmooth lamSparse S Psqrt hS hP xBaseHat xSpecHat]
      at hopt
    set d : EuclideanSpace ℝ (Fin T) := xBaseHat - xBaseOf xSpecHat
    have hres_nonneg : 0 ≤ ‖d‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin d‖ ^ 2 := by positivity
    have hzero : ‖d‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin d‖ ^ 2 = 0 := by linarith
    have hnorm_le : ‖d‖ ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hSmooth (sq_nonneg ‖L.toEuclideanLin d‖)]
    have hd0 : d = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg ‖d‖)))
    have hxBase : xBaseHat = xBaseOf xSpecHat := sub_eq_zero.mp hd0
    refine ⟨fun xSpec ↦ ?_, hxBase⟩
    have h1 : cdObjective b A L lamSmooth lamSparse (xBaseOf xSpecHat) xSpecHat ≤
        cdObjective b A L lamSmooth lamSparse (xBaseOf xSpec) xSpec := by
      have hmin' := hmin (xBaseOf xSpec, xSpec)
      rwa [← hxBase]
    rwa [hmin_val xSpecHat, hmin_val xSpec] at h1
  · rintro ⟨hmin, hxBase⟩ ⟨xBase, xSpec⟩
    have hres_nonneg : 0 ≤ ‖xBase - xBaseOf xSpec‖ ^ 2 +
        lamSmooth * ‖L.toEuclideanLin (xBase - xBaseOf xSpec)‖ ^ 2 := by positivity
    have h1 : profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpecHat ≤
        profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpec :=
      hmin xSpec
    have h2 : profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpec ≤
        cdObjective b A L lamSmooth lamSparse xBase xSpec := by
      rw [cdObjective_eq_profiled_raw b A L lamSmooth lamSparse S Psqrt hS hP xBase xSpec]
      exact le_add_of_nonneg_right hres_nonneg
    have h3 : cdObjective b A L lamSmooth lamSparse xBaseHat xSpecHat =
        profiledLassoObjective (Psqrt.toEuclideanLin b) (Psqrt * A) lamSparse xSpecHat := by
      rw [hxBase]
      exact hmin_val xSpecHat
    exact h3.le.trans (h1.trans h2)

/-- Exact quadratic completion identity decomposing `cdObjective` into
`profiledLassoObjective (P^{1/2} b) M lamSparse xSpec` plus the nonnegative smoothing
residual `‖xBase - S_λ(b - A xSpec)‖₂² + λ_s ‖L(xBase - S_λ(b - A xSpec))‖₂²`. -/
theorem cdObjective_eq_profiledLassoObjective_add {T m : ℕ}
    (b : EuclideanSpace ℝ (Fin T)) (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (lamSparse : ℝ) (xBase xSpec : EuclideanSpace ℝ (Fin T)) :
    cdObjective b A L lamSmooth lamSparse xBase xSpec =
      profiledLassoObjective ((profileProjSqrt L hSmooth).toEuclideanLin b)
        (profiledDesign A L hSmooth) lamSparse xSpec +
      (‖xBase -
          (smootherMatrix L lamSmooth).toEuclideanLin (b - A.toEuclideanLin xSpec)‖ ^ 2 +
        lamSmooth *
          ‖L.toEuclideanLin
            (xBase -
              (smootherMatrix L lamSmooth).toEuclideanLin (b - A.toEuclideanLin xSpec))‖ ^ 2) :=
  cdObjective_eq_profiled_raw b A L lamSmooth lamSparse (smootherMatrix L lamSmooth)
    (profileProjSqrt L hSmooth) (one_add_mul_smootherMatrix L hSmooth)
    (by rw [profileProjSqrt_transpose, profileProjSqrt_mul_self, profileProjMatrix_def])
    xBase xSpec

/-- Exact profiling value (`lem:profile`, `eq:profiled`): evaluating `cdObjective` at
`xBase(xSpec) = S_λ (b - A xSpec)` yields `‖P^{1/2} b - M xSpec‖₂² + λ₁ ‖xSpec‖₁`. -/
theorem cdObjective_profiled_min_val {T m : ℕ}
    (b : EuclideanSpace ℝ (Fin T)) (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (lamSparse : ℝ) (xSpec : EuclideanSpace ℝ (Fin T)) :
    cdObjective b A L lamSmooth lamSparse
        ((smootherMatrix L lamSmooth).toEuclideanLin (b - A.toEuclideanLin xSpec)) xSpec =
      profiledLassoObjective ((profileProjSqrt L hSmooth).toEuclideanLin b)
        (profiledDesign A L hSmooth) lamSparse xSpec := by
  rw [cdObjective_eq_profiledLassoObjective_add b A L hSmooth lamSparse _ xSpec]
  simp

/-- Profiling optimality and uniqueness (`lem:profile`): for fixed `xSpec`, the profiled objective
`profiledLassoObjective (P^{1/2} b) M lamSparse xSpec` lower-bounds `cdObjective` over all
`xBase`, with equality if and only if `xBase = S_λ (b - A xSpec)`. -/
theorem cdObjective_profiled_le_and_eq_iff {T m : ℕ}
    (b : EuclideanSpace ℝ (Fin T)) (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (lamSparse : ℝ) (xBase xSpec : EuclideanSpace ℝ (Fin T)) :
    profiledLassoObjective ((profileProjSqrt L hSmooth).toEuclideanLin b)
        (profiledDesign A L hSmooth) lamSparse xSpec ≤
      cdObjective b A L lamSmooth lamSparse xBase xSpec ∧
    (cdObjective b A L lamSmooth lamSparse xBase xSpec =
      profiledLassoObjective ((profileProjSqrt L hSmooth).toEuclideanLin b)
        (profiledDesign A L hSmooth) lamSparse xSpec ↔
      xBase = (smootherMatrix L lamSmooth).toEuclideanLin (b - A.toEuclideanLin xSpec)) := by
  rw [cdObjective_eq_profiledLassoObjective_add b A L hSmooth lamSparse xBase xSpec]
  set d : EuclideanSpace ℝ (Fin T) :=
    xBase - (smootherMatrix L lamSmooth).toEuclideanLin (b - A.toEuclideanLin xSpec)
  have hres_nonneg : 0 ≤ ‖d‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin d‖ ^ 2 := by
    positivity
  refine ⟨le_add_of_nonneg_right hres_nonneg, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hzero : ‖d‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin d‖ ^ 2 = 0 :=
      add_eq_left.mp heq
    have hnorm_le : ‖d‖ ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hSmooth (sq_nonneg ‖L.toEuclideanLin d‖)]
    have hd0 : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg ‖d‖)))
    exact sub_eq_zero.mp hd0
  · simp [d, heq]

/-- Joint global minimization equivalence (`lem:profile`): `(xBaseHat, xSpecHat)` minimizes
`cdObjective` over `ℝ^T × ℝ^T` if and only if `xSpecHat` minimizes the profiled Lasso objective
and `xBaseHat = S_λ (b - A xSpecHat)`. -/
theorem isMinOn_cdObjective_iff_profiled {T m : ℕ}
    (b : EuclideanSpace ℝ (Fin T)) (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (lamSparse : ℝ) (xBaseHat xSpecHat : EuclideanSpace ℝ (Fin T)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        cdObjective b A L lamSmooth lamSparse p.1 p.2) Set.univ (xBaseHat, xSpecHat) ↔
      IsMinOn (profiledLassoObjective ((profileProjSqrt L hSmooth).toEuclideanLin b)
        (profiledDesign A L hSmooth) lamSparse) Set.univ xSpecHat ∧
      xBaseHat = (smootherMatrix L lamSmooth).toEuclideanLin (b - A.toEuclideanLin xSpecHat) :=
  isMinOn_cdObjective_iff_profiled_raw b A L hSmooth lamSparse
    (smootherMatrix L lamSmooth) (profileProjSqrt L hSmooth)
    (one_add_mul_smootherMatrix L hSmooth)
    (by rw [profileProjSqrt_transpose, profileProjSqrt_mul_self, profileProjMatrix_def])
    xBaseHat xSpecHat

end ExactProfiling

/-! ### Effective noise and smoothing bias (`eq:effective-noise`, `eq:hbound`) -/

section SmoothingBiasAndContraction

/-- Effective noise identity (`eq:effective-noise`): under
`b = xBaseStar + A xSpecStar + eps`,
`P^{1/2} b = M xSpecStar + (P^{1/2} eps + P^{1/2} xBaseStar)`. -/
theorem effectiveNoise_decomp {T m : ℕ}
    (xBaseStar xSpecStar eps : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (profileProjSqrt L hSmooth).toEuclideanLin
        (xBaseStar + A.toEuclideanLin xSpecStar + eps) =
      (profiledDesign A L hSmooth).toEuclideanLin xSpecStar +
        ((profileProjSqrt L hSmooth).toEuclideanLin eps +
          (profileProjSqrt L hSmooth).toEuclideanLin xBaseStar) := by
  rw [map_add, map_add, profiledDesign_def, toEuclideanLin_mul_apply]
  abel

/-- Quadratic smoothing bias bound (`eq:hbound`): `‖P^{1/2} v‖₂² ≤ λ_s ‖L v‖₂²`. -/
theorem norm_profileProjSqrt_mulVec_sq_le_smooth {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (v : EuclideanSpace ℝ (Fin T)) :
    ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ ^ 2 ≤
      lamSmooth * ‖L.toEuclideanLin v‖ ^ 2 := by
  have h := inner_quadratic_completion_raw L lamSmooth (smootherMatrix L lamSmooth)
    (profileProjSqrt L hSmooth) (one_add_mul_smootherMatrix L hSmooth)
    (by rw [profileProjSqrt_transpose, profileProjSqrt_mul_self, profileProjMatrix_def]) v v
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h
  have hnonneg :
      0 ≤ ‖v - (smootherMatrix L lamSmooth).toEuclideanLin v‖ ^ 2 +
        lamSmooth *
          ‖L.toEuclideanLin (v - (smootherMatrix L lamSmooth).toEuclideanLin v)‖ ^ 2 := by
    positivity
  linarith

/-- Euclidean smoothing bias bound (`eq:hbound`): `‖P^{1/2} v‖₂ ≤ √λ_s * ‖L v‖₂`. -/
theorem norm_profileProjSqrt_mulVec_le_sqrt_mul {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (v : EuclideanSpace ℝ (Fin T)) :
    ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ ≤
      Real.sqrt lamSmooth * ‖L.toEuclideanLin v‖ := by
  have hsq : ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ ^ 2 ≤
      (Real.sqrt lamSmooth * ‖L.toEuclideanLin v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hSmooth]
    exact norm_profileProjSqrt_mulVec_sq_le_smooth L hSmooth v
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Smoothing bias norm bound (`eq:hbound`): if `‖L xBaseStar‖₂ ≤ epsL`, then
`‖P^{1/2} xBaseStar‖₂ ≤ √λ_s * epsL`. -/
theorem smoothingBias_norm_le {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth epsL : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (xBaseStar : EuclideanSpace ℝ (Fin T)) (hL : ‖L.toEuclideanLin xBaseStar‖ ≤ epsL) :
    ‖(profileProjSqrt L hSmooth).toEuclideanLin xBaseStar‖ ≤ Real.sqrt lamSmooth * epsL := by
  refine (norm_profileProjSqrt_mulVec_le_sqrt_mul L hSmooth xBaseStar).trans ?_
  exact mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg _)

/-- Contraction bound `‖P^{1/2} v‖₂ ≤ ‖v‖₂`. -/
theorem norm_profileProjSqrt_mulVec_le {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (v : EuclideanSpace ℝ (Fin T)) :
    ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ ≤ ‖v‖ := by
  have h := inner_quadratic_completion_raw L lamSmooth (smootherMatrix L lamSmooth)
    (profileProjSqrt L hSmooth) (one_add_mul_smootherMatrix L hSmooth)
    (by rw [profileProjSqrt_transpose, profileProjSqrt_mul_self, profileProjMatrix_def]) v 0
  rw [sub_zero, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
  have hnonneg :
      0 ≤ ‖0 - (smootherMatrix L lamSmooth).toEuclideanLin v‖ ^ 2 +
        lamSmooth *
          ‖L.toEuclideanLin (0 - (smootherMatrix L lamSmooth).toEuclideanLin v)‖ ^ 2 := by
    positivity
  have hsq : ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Contraction bound `‖P v‖₂ ≤ ‖P^{1/2} v‖₂`. -/
theorem norm_profileProjMatrix_mulVec_le {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (v : EuclideanSpace ℝ (Fin T)) :
    ‖(profileProjMatrix L lamSmooth).toEuclideanLin v‖ ≤
      ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ := by
  have hP : (profileProjMatrix L lamSmooth).toEuclideanLin v =
      (profileProjSqrt L hSmooth).toEuclideanLin
        ((profileProjSqrt L hSmooth).toEuclideanLin v) := by
    rw [← profileProjSqrt_mul_self L hSmooth, toEuclideanLin_mul_apply]
  rw [hP]
  exact norm_profileProjSqrt_mulVec_le L hSmooth _

/-- Contraction bound `‖S_λ v‖₂ ≤ ‖v‖₂`. -/
theorem norm_smootherMatrix_mulVec_le {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (v : EuclideanSpace ℝ (Fin T)) :
    ‖(smootherMatrix L lamSmooth).toEuclideanLin v‖ ≤ ‖v‖ := by
  have h := inner_quadratic_completion_raw L lamSmooth (smootherMatrix L lamSmooth)
    (profileProjSqrt L hSmooth) (one_add_mul_smootherMatrix L hSmooth)
    (by rw [profileProjSqrt_transpose, profileProjSqrt_mul_self, profileProjMatrix_def]) v 0
  rw [sub_zero, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    zero_sub, norm_neg] at h
  have hnonneg :
      0 ≤ ‖(profileProjSqrt L hSmooth).toEuclideanLin v‖ ^ 2 +
        lamSmooth *
          ‖L.toEuclideanLin (-(smootherMatrix L lamSmooth).toEuclideanLin v)‖ ^ 2 := by
    positivity
  have hsq : ‖(smootherMatrix L lamSmooth).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Spectral norm bound `‖S_λ‖₂ ≤ 1` for `0 ≤ lamSmooth`. -/
theorem l2_opNorm_smootherMatrix_le_one {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    ‖smootherMatrix L lamSmooth‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact norm_smootherMatrix_mulVec_le L hSmooth v

/-- Spectral norm bound `‖P^{1/2}‖₂ ≤ 1` for `0 ≤ lamSmooth`. -/
theorem l2_opNorm_profileProjSqrt_le_one {T m : ℕ}
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    ‖profileProjSqrt L hSmooth‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact norm_profileProjSqrt_mulVec_le L hSmooth v

end L2OperatorNorm

end SmoothingBiasAndContraction

end Papers.arxiv_2607_25664

end
