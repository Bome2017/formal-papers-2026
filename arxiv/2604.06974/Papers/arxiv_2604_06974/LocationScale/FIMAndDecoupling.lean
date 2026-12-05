module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2604_06974.LocationScale.Model
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Score Vectors, Multivariate Chain Rule, FIM Decoupling, and Gaussian FIM Blocks

Formalization of Section IV-B, Equations (2)–(6), from Jean-Pierre Delmas and Habti Abeida,
*"The Gaussian data assumption does not always lead to the largest Cramér-Rao bound"*
(`arXiv:2604.06974v2`, `paper4.tex`). Covers `normalizedScore`, `scoreTheta1` (Eq. (2)),
`scoreTheta2`/`scoreTheta2Printed` (Eq. (3)), multivariate Fréchet chain-rule derivations
(`hasFDerivAt_log_locationScalePDF_theta1`, `hasFDerivAt_det_comp`,
`hasFDerivAt_log_locationScalePDF_theta2`), 1D Gaussian counterexamples, symmetry-based FIM
decoupling (`locationScaleBlockFIM`, Eq. (4)), and Slepian-Bangs Gaussian FIM blocks
(`gaussianFIM11`, `gaussianFIM22`, Eqs. (5)–(6)).
-/

public section

namespace Papers.arxiv_2604_06974

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Kronecker ENNReal NNReal

/-! ### 1. Finite-dimensional dot-product and matrix-vector continuous linear maps -/

section LinearCLMs

/-- Continuous linear functional `h ↦ v ⬝ᵥ h` on `q → ℝ`. -/
def dotProductCLM {q : Type*} [Fintype q] (v : q → ℝ) : (q → ℝ) →L[ℝ] ℝ :=
  ∑ k : q, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q ↦ ℝ) k

@[simp, grind =]
theorem dotProductCLM_apply {q : Type*} [Fintype q] (v h : q → ℝ) :
    dotProductCLM v h = v ⬝ᵥ h := by simp [dotProductCLM, dotProduct]

/-- Continuous linear map `h ↦ A *ᵥ h` from `q → ℝ` to `ι → ℝ`. -/
def mulVecCLM {ι q : Type*} [Fintype q] (A : Matrix ι q ℝ) : (q → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotProductCLM (A i)

@[simp, grind =]
theorem mulVecCLM_apply {ι q : Type*} [Fintype q] (A : Matrix ι q ℝ) (h : q → ℝ) :
    mulVecCLM A h = A *ᵥ h := by ext i; simp [mulVecCLM, Matrix.mulVec]

end LinearCLMs

/-! ### 2. Normalized score vector and standard Gaussian evaluation -/

section NormalizedScore

/-- Normalized location score $\boldsymbol{\xi}(\mathbf{y}) =
\frac{1}{p_y(\mathbf{y})}(\frac{dp_y(\mathbf{y})}{d\mathbf{y}})^T$ (line 225). -/
noncomputable def normalizedScore {ι : Type*} (py : (ι → ℝ) → ℝ) (dpy : (ι → ℝ) → (ι → ℝ))
    (y : ι → ℝ) : ι → ℝ := (py y)⁻¹ • dpy y

theorem normalizedScore_apply {ι : Type*} (py : (ι → ℝ) → ℝ) (dpy : (ι → ℝ) → (ι → ℝ))
    (y : ι → ℝ) (i : ι) : normalizedScore py dpy y i = (py y)⁻¹ * dpy y i := by rfl

/-- If `py` is even and its gradient `dpy` is odd, then `normalizedScore py dpy` is odd. -/
theorem normalizedScore_neg_of_even {ι : Type*} {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)}
    (hpy : ∀ y, py (-y) = py y) (hdpy : ∀ y, dpy (-y) = -dpy y) (y : ι → ℝ) :
    normalizedScore py dpy (-y) = -normalizedScore py dpy y := by
  ext i; simp [normalizedScore, hpy y, hdpy y]

variable {ι : Type*} [Fintype ι]

/-- Partial derivative of `stdGaussianNormalizedPDF` along coordinate `i`:
$\frac{\partial p_y(\mathbf{y})}{\partial y_i} = -y_i p_y(\mathbf{y})$. -/
theorem hasDerivAt_stdGaussianNormalizedPDF_coord [DecidableEq ι] (y : ι → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ stdGaussianNormalizedPDF (Function.update y i t))
      (-(stdGaussianNormalizedPDF y * y i)) (y i) := by
  have hsum : ∀ t : ℝ, Function.update y i t ⬝ᵥ Function.update y i t =
      (∑ j ∈ Finset.univ.erase i, y j * y j) + t ^ 2 := fun t ↦ by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl (g := fun j ↦ y j * y j) fun j hj ↦ by simp [Finset.ne_of_mem_erase hj],
      add_comm, sq]
  have hfun : (fun t ↦ stdGaussianNormalizedPDF (Function.update y i t)) =
      fun t ↦ (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
        Real.exp (-((∑ j ∈ Finset.univ.erase i, y j * y j) + t ^ 2) / 2) := by
    ext t; simp [stdGaussianNormalizedPDF_apply, hsum t]
  rw [hfun]
  have h2 : HasDerivAt (fun t : ℝ ↦ (∑ j ∈ Finset.univ.erase i, y j * y j) + t ^ 2)
      (2 * y i) (y i) := by
    simpa using (hasDerivAt_pow 2 (y i)).const_add (∑ j ∈ Finset.univ.erase i, y j * y j)
  have hquad : HasDerivAt (fun t : ℝ ↦ -((∑ j ∈ Finset.univ.erase i, y j * y j) + t ^ 2) / 2)
      (-y i) (y i) := by convert h2.neg.div_const (2 : ℝ) using 1; ring
  convert hquad.exp.const_mul ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2))) using 1
  have hyi := hsum (y i); rw [Function.update_eq_self] at hyi
  rw [stdGaussianNormalizedPDF_apply, hyi]; ring

/-- For the standard Gaussian normalized density with gradient $-p_y(\mathbf{y})\mathbf{y}$,
$\boldsymbol{\xi}(\mathbf{y}) = -\mathbf{y}$. -/
theorem normalizedScore_stdGaussianNormalizedPDF (y : ι → ℝ) :
    normalizedScore stdGaussianNormalizedPDF (fun z ↦ -(stdGaussianNormalizedPDF z • z)) y =
      -y := by
  ext i
  rw [normalizedScore_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, ← mul_assoc,
    inv_mul_cancel₀ (stdGaussianNormalizedPDF_pos y).ne', one_mul, Pi.neg_apply]

end NormalizedScore

/-! ### 3. Mean score vector `scoreTheta1` and multivariate chain rule (Equation (2)) -/

section ScoreTheta1

variable {ι q₁ : Type*} [Fintype ι]

/-- Mean score vector $s_x(\boldsymbol{\theta}_1) = -(d\mathbf{m}/d\boldsymbol{\theta}_1)^T
\mathbf{\Sigma}^{-1/2} \boldsymbol{\xi}(\mathbf{y})$ (`\label{eq:score theta1}`, Eq. (2)). -/
noncomputable def scoreTheta1 [DecidableEq ι] (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : q₁ → ℝ :=
  -(dmᵀ * Matrix.posDefInvSqrt S) *ᵥ ξ y

theorem scoreTheta1_def [DecidableEq ι] (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    scoreTheta1 dm S ξ y = -(dmᵀ * Matrix.posDefInvSqrt S) *ᵥ ξ y := by rfl

/-- Associative form `scoreTheta1 dm S ξ y = -(dmᵀ *ᵥ (posDefInvSqrt S *ᵥ ξ y))`. -/
theorem scoreTheta1_eq_neg_transpose_mulVec [DecidableEq ι] (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    scoreTheta1 dm S ξ y = -(dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ ξ y)) := by
  rw [scoreTheta1, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- Odd parity of `scoreTheta1` when $\boldsymbol{\xi}$ is odd (lines 229–230). -/
theorem scoreTheta1_neg_of_odd [DecidableEq ι] (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    {ξ : (ι → ℝ) → (ι → ℝ)} (hξ : ∀ y, ξ (-y) = -ξ y) (y : ι → ℝ) :
    scoreTheta1 dm S ξ (-y) = -scoreTheta1 dm S ξ y := by
  rw [scoreTheta1, scoreTheta1, hξ y, Matrix.mulVec_neg]

/-- 1D chain-rule derivation of `scoreTheta1` (`\label{eq:score theta1}`, Eq. (2)). -/
theorem hasDerivAt_log_univariateLocationScalePDF_mean
    {m : ℝ → ℝ} {py : ℝ → ℝ} {θ₁ dm' dpy' x σ : ℝ}
    (hσ : σ ≠ 0) (hpy_ne : py (σ⁻¹ * (x - m θ₁)) ≠ 0)
    (hm : HasDerivAt m dm' θ₁) (hpy : HasDerivAt py dpy' (σ⁻¹ * (x - m θ₁))) :
    HasDerivAt (fun t ↦ Real.log (σ⁻¹ * py (σ⁻¹ * (x - m t))))
      (-(dm' * σ⁻¹ * ((py (σ⁻¹ * (x - m θ₁)))⁻¹ * dpy'))) θ₁ := by
  have hy : HasDerivAt (fun t ↦ σ⁻¹ * (x - m t)) (σ⁻¹ * (-dm')) θ₁ :=
    (hm.const_sub x).const_mul σ⁻¹
  have hpdf : HasDerivAt (fun t ↦ σ⁻¹ * py (σ⁻¹ * (x - m t)))
      (σ⁻¹ * (dpy' * (σ⁻¹ * (-dm')))) θ₁ := (hpy.comp θ₁ hy).const_mul σ⁻¹
  convert hpdf.log (mul_ne_zero (inv_ne_zero hσ) hpy_ne) using 1; field_simp

/-- **Multivariate Fréchet chain-rule derivation of `scoreTheta1`** (`\label{eq:score theta1}`,
Eq. (2), line 209): when $\mathbf{m}$ has Jacobian `dm` at $\theta_1$, $\mathbf{\Sigma}$ is
positive definite, and $p_y$ has gradient `dpy y` and is nonzero at `y = normalizedVec (m θ₁) S x`,
the Fréchet derivative of $\boldsymbol{\theta}_1 \mapsto \ln p_x(\mathbf{x})$ is
`dotProductCLM (scoreTheta1 dm S (normalizedScore py dpy) y)`. -/
theorem hasFDerivAt_log_locationScalePDF_theta1 [DecidableEq ι] [Fintype q₁]
    {m : (q₁ → ℝ) → (ι → ℝ)} {dm : Matrix ι q₁ ℝ} {S : Matrix ι ι ℝ}
    {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} {θ₁ : q₁ → ℝ}
    (hS : S.PosDef) (hm : HasFDerivAt m (mulVecCLM dm) θ₁)
    (hpy : HasFDerivAt py (dotProductCLM (dpy (normalizedVec (m θ₁) S x)))
      (normalizedVec (m θ₁) S x))
    (hpy_ne : py (normalizedVec (m θ₁) S x) ≠ 0) :
    HasFDerivAt (fun η ↦ Real.log (locationScalePDF (m η) S py x))
      (dotProductCLM (scoreTheta1 dm S (normalizedScore py dpy) (normalizedVec (m θ₁) S x)))
      θ₁ := by
  set y := normalizedVec (m θ₁) S x
  have hsub : HasFDerivAt (fun η ↦ x - m η) (-mulVecCLM dm) θ₁ := by
    simpa using (hasFDerivAt_const x θ₁).sub hm
  have hy : HasFDerivAt (fun η ↦ normalizedVec (m η) S x)
      ((mulVecCLM (Matrix.posDefInvSqrt S)).comp (-mulVecCLM dm)) θ₁ := by
    have hfun : (fun η ↦ normalizedVec (m η) S x) =
        fun η ↦ mulVecCLM (Matrix.posDefInvSqrt S) (x - m η) := by
      ext η i; simp [normalizedVec_apply]
    rw [hfun]; exact (mulVecCLM (Matrix.posDefInvSqrt S)).hasFDerivAt.comp θ₁ hsub
  have hc_ne : S.det ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hS.det_pos _).ne'
  have hpdf : HasFDerivAt (fun η ↦ locationScalePDF (m η) S py x)
      ((S.det ^ (-(1 / 2 : ℝ))) • ((dotProductCLM (dpy y)).comp
        ((mulVecCLM (Matrix.posDefInvSqrt S)).comp (-mulVecCLM dm)))) θ₁ := by
    have hfun : (fun η ↦ locationScalePDF (m η) S py x) =
        fun η ↦ S.det ^ (-(1 / 2 : ℝ)) * py (normalizedVec (m η) S x) := by
      ext η; exact locationScalePDF_apply _ _ _ _
    rw [hfun]; exact (hpy.comp θ₁ hy).const_mul (S.det ^ (-(1 / 2 : ℝ)))
  have hpdf_ne : locationScalePDF (m θ₁) S py x ≠ 0 := by
    rw [locationScalePDF_apply]; exact mul_ne_zero hc_ne hpy_ne
  refine (hpdf.log hpdf_ne).congr_fderiv ?_; ext h
  simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply, dotProductCLM_apply,
    mulVecCLM_apply, smul_eq_mul, locationScalePDF_apply, _root_.mul_inv_rev]
  have hsym : (Matrix.posDefInvSqrt S)ᵀ = Matrix.posDefInvSqrt S := hS.isSymm_posDefInvSqrt.eq
  calc (py y)⁻¹ * (S.det ^ (-(1 / 2 : ℝ)))⁻¹ *
        (S.det ^ (-(1 / 2 : ℝ)) * (dpy y ⬝ᵥ (Matrix.posDefInvSqrt S *ᵥ -(dm *ᵥ h))))
    _ = ((py y)⁻¹ * ((S.det ^ (-(1 / 2 : ℝ)))⁻¹ * S.det ^ (-(1 / 2 : ℝ)))) *
          (dpy y ⬝ᵥ (Matrix.posDefInvSqrt S *ᵥ -(dm *ᵥ h))) := by ring
    _ = -(normalizedScore py dpy y ⬝ᵥ (Matrix.posDefInvSqrt S *ᵥ (dm *ᵥ h))) := by
        rw [inv_mul_cancel₀ hc_ne, mul_one, Matrix.mulVec_neg, dotProduct_neg, mul_neg,
          ← smul_eq_mul, ← smul_dotProduct]; rfl
    _ = -((Matrix.posDefInvSqrt S *ᵥ normalizedScore py dpy y) ⬝ᵥ (dm *ᵥ h)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
    _ = scoreTheta1 dm S (normalizedScore py dpy) y ⬝ᵥ h := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          scoreTheta1_eq_neg_transpose_mulVec, neg_dotProduct]

end ScoreTheta1

/-! ### 4. Scale score vector `scoreTheta2`, chain rule, and counterexamples (Equation (3)) -/

section ScoreTheta2

variable {ι q₂ : Type*} [Fintype ι]

/-- True chain-rule scale score vector $s_x(\boldsymbol{\theta}_2)$ substituting
$\mathbf{x} - \mathbf{m} = \mathbf{\Sigma}^{1/2}\mathbf{y}$ (`\label{eq:score theta2}`, Eq. (3)). -/
noncomputable def scoreTheta2 [DecidableEq ι] (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : q₂ → ℝ :=
  -((2 * S.det)⁻¹ • ddetS) +
    dvecInvSqrtSᵀ *ᵥ kroneckerIdentityVec (Matrix.covSqrt S *ᵥ y) (ξ y)

theorem scoreTheta2_def [DecidableEq ι] (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    scoreTheta2 S ddetS dvecInvSqrtS ξ y =
      -((2 * S.det)⁻¹ • ddetS) +
        dvecInvSqrtSᵀ *ᵥ kroneckerIdentityVec (Matrix.covSqrt S *ᵥ y) (ξ y) := by rfl

/-- Literal printed expression for $s_x(\boldsymbol{\theta}_2)$ in Equation (3) (line 221),
writing $\mathbf{\Sigma}^{-1/2}\mathbf{y}$ in place of $\mathbf{\Sigma}^{1/2}\mathbf{y}$. -/
noncomputable def scoreTheta2Printed [DecidableEq ι] (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : q₂ → ℝ :=
  -((2 * S.det)⁻¹ • ddetS) +
    dvecInvSqrtSᵀ *ᵥ kroneckerIdentityVec (Matrix.posDefInvSqrt S *ᵥ y) (ξ y)

theorem scoreTheta2Printed_def [DecidableEq ι] (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) (ξ : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    scoreTheta2Printed S ddetS dvecInvSqrtS ξ y =
      -((2 * S.det)⁻¹ • ddetS) +
        dvecInvSqrtSᵀ *ᵥ kroneckerIdentityVec (Matrix.posDefInvSqrt S *ᵥ y) (ξ y) := by rfl

/-- Even parity of `scoreTheta2` when $\boldsymbol{\xi}$ is odd (lines 229–230). -/
theorem scoreTheta2_neg_of_odd [DecidableEq ι] (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) {ξ : (ι → ℝ) → (ι → ℝ)}
    (hξ : ∀ y, ξ (-y) = -ξ y) (y : ι → ℝ) :
    scoreTheta2 S ddetS dvecInvSqrtS ξ (-y) = scoreTheta2 S ddetS dvecInvSqrtS ξ y := by
  rw [scoreTheta2, scoreTheta2, hξ y, Matrix.mulVec_neg, kroneckerIdentityVec_neg_neg]

/-- Even parity of `scoreTheta2Printed` when $\boldsymbol{\xi}$ is odd. -/
theorem scoreTheta2Printed_neg_of_odd [DecidableEq ι] (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) {ξ : (ι → ℝ) → (ι → ℝ)}
    (hξ : ∀ y, ξ (-y) = -ξ y) (y : ι → ℝ) :
    scoreTheta2Printed S ddetS dvecInvSqrtS ξ (-y) =
      scoreTheta2Printed S ddetS dvecInvSqrtS ξ y := by
  rw [scoreTheta2Printed, scoreTheta2Printed, hξ y, Matrix.mulVec_neg, kroneckerIdentityVec_neg_neg]

section DetChainRule

open scoped Matrix.Norms.Operator

/-- **Jacobi determinant chain rule**: if `S : (q₂ → ℝ) → Matrix ι ι ℝ` has partial derivatives
`dS : q₂ → Matrix ι ι ℝ` at `θ₂` and `(S θ₂).det` is invertible, then `η ↦ (S η).det` has Fréchet
derivative `dotProductCLM (fun k ↦ (S θ₂).det * ((S θ₂)⁻¹ * dS k).trace)`. -/
theorem hasFDerivAt_det_comp [DecidableEq ι] [Fintype q₂]
    {S : (q₂ → ℝ) → Matrix ι ι ℝ} {dS : q₂ → Matrix ι ι ℝ} {θ₂ : q₂ → ℝ}
    (hdet : IsUnit (S θ₂).det)
    (hS : HasFDerivAt S
      (∑ k : q₂, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q₂ ↦ ℝ) k).smulRight (dS k))
      θ₂) :
    HasFDerivAt (fun η ↦ (S η).det)
      (dotProductCLM fun k ↦ (S θ₂).det * ((S θ₂)⁻¹ * dS k).trace) θ₂ := by
  refine ((Matrix.hasFDerivAt_det hdet).comp θ₂ hS).congr_fderiv ?_; ext h
  dsimp [ContinuousLinearMap.comp]
  simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.coe_smulRight,
    ContinuousLinearMap.coe_proj, ContinuousLinearMap.coe_mk', LinearMap.coe_comp,
    LinearMap.coe_smul, ContinuousLinearMap.coe_coe, LinearMap.coe_sum, LinearMap.coe_smulRight,
    LinearMap.coe_proj, Function.eval, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
    map_sum, map_smul, ContinuousLinearMap.mul_apply', traceLinearMap_apply, smul_eq_mul,
    Finset.mul_sum, dotProductCLM_apply, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end DetChainRule

/-- **Multivariate Fréchet chain-rule derivation of `scoreTheta2`** (`\label{eq:score theta2}`,
Eq. (3), line 221): when `S θ₂` is positive definite, `η ↦ (S η).det` has gradient `ddetS`,
`η ↦ (Matrix.posDefInvSqrt (S η)).vec` has Jacobian `dvecInvSqrtS`, and `py` has gradient `dpy y`
and is nonzero at `y = normalizedVec m (S θ₂) x`, the Fréchet derivative of
`η ↦ Real.log (locationScalePDF m (S η) py x)` at `θ₂` is
`dotProductCLM (scoreTheta2 (S θ₂) ddetS dvecInvSqrtS (normalizedScore py dpy) y)`. -/
theorem hasFDerivAt_log_locationScalePDF_theta2 [DecidableEq ι] [Fintype q₂]
    {m : ι → ℝ} {S : (q₂ → ℝ) → Matrix ι ι ℝ} {ddetS : q₂ → ℝ} {dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ}
    {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} {θ₂ : q₂ → ℝ}
    (hS : (S θ₂).PosDef) (hdet : HasFDerivAt (fun η ↦ (S η).det) (dotProductCLM ddetS) θ₂)
    (hinvSqrt : HasFDerivAt (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec) (mulVecCLM dvecInvSqrtS) θ₂)
    (hpy : HasFDerivAt py (dotProductCLM (dpy (normalizedVec m (S θ₂) x)))
      (normalizedVec m (S θ₂) x))
    (hpy_ne : py (normalizedVec m (S θ₂) x) ≠ 0) :
    HasFDerivAt (fun η ↦ Real.log (locationScalePDF m (S η) py x))
      (dotProductCLM (scoreTheta2 (S θ₂) ddetS dvecInvSqrtS
        (normalizedScore py dpy) (normalizedVec m (S θ₂) x))) θ₂ := by
  set y := normalizedVec m (S θ₂) x
  let L : (ι × ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i ↦
    ∑ j : ι, (x - m) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × ι ↦ ℝ) (j, i)
  have hL : ∀ (w : ι × ι → ℝ) (i : ι), L w i = ∑ j : ι, (x - m) j * w (j, i) := fun w i ↦ by
    simp [L]
  have hy_deriv : HasFDerivAt (fun η ↦ normalizedVec m (S η) x)
      (L.comp (mulVecCLM dvecInvSqrtS)) θ₂ := by
    have hfun : (fun η ↦ normalizedVec m (S η) x) = fun η ↦ L (Matrix.posDefInvSqrt (S η)).vec := by
      ext η i; rw [normalizedVec_apply, mulVec_apply_eq_sum_vec, hL]
    rw [hfun]; exact L.hasFDerivAt.comp θ₂ hinvSqrt
  have hterm1 := (hdet.log hS.det_pos.ne').const_mul (-(1 / 2 : ℝ))
  have hpy_comp : HasFDerivAt (fun η ↦ py (normalizedVec m (S η) x))
      ((dotProductCLM (dpy y)).comp (L.comp (mulVecCLM dvecInvSqrtS))) θ₂ := hpy.comp θ₂ hy_deriv
  have hev_eq : (fun η ↦ Real.log (locationScalePDF m (S η) py x)) =ᶠ[nhds θ₂]
      fun η ↦ -(1 / 2 : ℝ) * Real.log (S η).det + Real.log (py (normalizedVec m (S η) x)) := by
    filter_upwards [hdet.continuousAt.eventually (isOpen_Ioi.mem_nhds hS.det_pos),
      hpy_comp.continuousAt.eventually (isOpen_ne.mem_nhds hpy_ne)] with η hdetη hpyη
    rw [locationScalePDF_apply, Real.log_mul (Real.rpow_pos_of_pos hdetη _).ne' hpyη,
      Real.log_rpow hdetη]
  refine ((hterm1.add (hpy_comp.log hpy_ne)).congr_of_eventuallyEq hev_eq).congr_fderiv ?_
  have hxm : x - m = Matrix.covSqrt (S θ₂) *ᵥ y := by
    have hloc := locationScaleVec_normalizedVec m hS x
    rw [locationScaleVec_def] at hloc; exact (eq_sub_of_add_eq' hloc).symm
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply,
    mulVecCLM_apply, smul_eq_mul, scoreTheta2_def, add_dotProduct, neg_dotProduct, smul_dotProduct]
  congr 1
  · ring
  · calc (py y)⁻¹ * (dpy y ⬝ᵥ L (dvecInvSqrtS *ᵥ h))
      _ = ∑ i : ι, (py y)⁻¹ * (dpy y i * ∑ j : ι, (x - m) j * (dvecInvSqrtS *ᵥ h) (j, i)) := by
          simp only [dotProduct, hL, Finset.mul_sum]
      _ = ∑ j : ι, ∑ i : ι, ((Matrix.covSqrt (S θ₂) *ᵥ y) j * normalizedScore py dpy y i) *
            (dvecInvSqrtS *ᵥ h) (j, i) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.mul_sum, normalizedScore_apply, hxm]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = kroneckerIdentityVec (Matrix.covSqrt (S θ₂) *ᵥ y) (normalizedScore py dpy y) ⬝ᵥ
            (dvecInvSqrtS *ᵥ h) := by
          rw [dotProduct, Fintype.sum_prod_type]; simp only [kroneckerIdentityVec_apply]
      _ = (dvecInvSqrtSᵀ *ᵥ
            kroneckerIdentityVec (Matrix.covSqrt (S θ₂) *ᵥ y) (normalizedScore py dpy y)) ⬝ᵥ h := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Exact derivative of the 1D Gaussian log-likelihood with respect to variance $v > 0$:
at $x = m + \sqrt{v}\,y$, $\frac{\partial \ln p_x}{\partial v} = -\frac{1}{2v} + \frac{y^2}{2v}$. -/
theorem hasDerivAt_log_gaussianPDF_var {m y v : ℝ} (hv : 0 < v) :
    let x := m + Real.sqrt v * y
    HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log w - (x - m) ^ 2 / (2 * w))
      (-(2 * v)⁻¹ + y ^ 2 / (2 * v)) v := by
  intro x
  have h1 := (hasDerivAt_const v (-(1 / 2 : ℝ) * Real.log (2 * Real.pi))).sub
    ((Real.hasDerivAt_log hv.ne').const_mul (1 / 2 : ℝ))
  have h2 := (hasDerivAt_inv hv.ne').const_mul ((x - m) ^ 2 / 2)
  have hfn : (fun w : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log w -
        (x - m) ^ 2 / (2 * w)) =
      ((fun w : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log w) -
        fun w : ℝ ↦ (x - m) ^ 2 / 2 * w⁻¹) := by ext w; simp only [Pi.sub_apply]; ring
  rw [hfn]; convert h1.sub h2 using 1
  have hxm : (x - m) ^ 2 = v * y ^ 2 := by
    dsimp [x]
    calc (m + Real.sqrt v * y - m) ^ 2 = (Real.sqrt v * Real.sqrt v) * y ^ 2 := by ring
      _ = v * y ^ 2 := by rw [Real.mul_self_sqrt hv.le]
  have hvne : v ≠ 0 := hv.ne'; rw [hxm]; field_simp; ring

/-- 1D Gaussian evaluation of `scoreTheta2` for variance $v > 0$. -/
theorem scoreTheta2_fin_one_gaussian {v : ℝ} (hv : 0 < v) (y : Fin 1 → ℝ) :
    scoreTheta2 (Matrix.diagonal fun _ : Fin 1 ↦ v) (fun _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ -(1 / 2 : ℝ) * (v * Real.sqrt v)⁻¹)
      (fun z ↦ -z) y 0 = -(2 * v)⁻¹ + (y 0) ^ 2 / (2 * v) := by
  have hsqrt := covSqrt_diagonal_of_pos (d := fun _ : Fin 1 ↦ v) fun _ ↦ hv
  have hdet : (Matrix.diagonal fun _ : Fin 1 ↦ v).det = v := by simp
  simp only [scoreTheta2, hdet, hsqrt, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fintype.sum_prod_type, Matrix.transpose_apply,
    Matrix.of_apply, kroneckerIdentityVec_apply, Matrix.diagonal_apply_eq]
  have hvne : v ≠ 0 := hv.ne'; have hsqrt_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp

/-- 1D Gaussian evaluation of the literal printed `scoreTheta2Printed` for variance $v > 0$. -/
theorem scoreTheta2Printed_fin_one_gaussian {v : ℝ} (hv : 0 < v) (y : Fin 1 → ℝ) :
    scoreTheta2Printed (Matrix.diagonal fun _ : Fin 1 ↦ v) (fun _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ -(1 / 2 : ℝ) * (v * Real.sqrt v)⁻¹)
      (fun z ↦ -z) y 0 = -(2 * v)⁻¹ + (y 0) ^ 2 / (2 * v ^ 2) := by
  have hinvsqrt := posDefInvSqrt_diagonal_of_pos (d := fun _ : Fin 1 ↦ v) fun _ ↦ hv
  have hdet : (Matrix.diagonal fun _ : Fin 1 ↦ v).det = v := by simp
  simp only [scoreTheta2Printed, hdet, hinvsqrt, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fintype.sum_prod_type,
    Matrix.transpose_apply, Matrix.of_apply, kroneckerIdentityVec_apply, Matrix.diagonal_apply_eq]
  have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  have hvne : v ≠ 0 := hv.ne'; have hsqrt_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp; nlinarith [hsq]

/-- Second moment of the standard 1D Gaussian measure: $\int y^2\,d\mathcal{N}(0,1)(y) = 1$. -/
theorem integral_sq_gaussianReal_zero_one : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

/-- **Explicit 1D Gaussian counterexample to the literal printed exponent in Equation (3)**
(line 221): for $v = 4$ at $y = 1$ and under $\mathcal{N}(0, 1)$, `scoreTheta2` gives $0$ with
mean $0$, whereas `scoreTheta2Printed` gives $-3/32$ with mean $-3/32$. -/
theorem scoreTheta2_printed_vs_true_counterexample :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (4 : ℝ)
    let ddetS : Fin 1 → ℝ := fun _ ↦ 1
    let dvecInvSqrtS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ -(1 / 2 : ℝ) * ((4 : ℝ) * Real.sqrt 4)⁻¹
    let y₁ : Fin 1 → ℝ := fun _ ↦ 1
    scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ 0 = 0 ∧
      scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ 0 = -(3 / 32 : ℝ) ∧
      scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ 0 ≠
        scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ 0 ∧
      ∫ u : ℝ, scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) (fun _ ↦ u) 0
          ∂gaussianReal 0 1 = 0 ∧
      ∫ u : ℝ, scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) (fun _ ↦ u) 0
          ∂gaussianReal 0 1 = -(3 / 32 : ℝ) := by
  intro S ddetS dvecInvSqrtS y₁
  have hv : (0 : ℝ) < 4 := by norm_num
  have htrue : ∀ u : ℝ, scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) (fun _ ↦ u) 0 =
      -(2 * (4 : ℝ))⁻¹ + u ^ 2 / (2 * (4 : ℝ)) := fun u ↦ scoreTheta2_fin_one_gaussian hv _
  have hprint : ∀ u : ℝ, scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) (fun _ ↦ u) 0 =
      -(2 * (4 : ℝ))⁻¹ + u ^ 2 / (2 * (4 : ℝ) ^ 2) :=
    fun u ↦ scoreTheta2Printed_fin_one_gaussian hv _
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_sq
  have h1 : scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ 0 = 0 := by rw [htrue 1]; norm_num
  have h2 : scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ 0 = -(3 / 32 : ℝ) := by
    rw [hprint 1]; norm_num
  refine ⟨h1, h2, by rw [h1, h2]; norm_num, ?_, ?_⟩
  · simp_rw [htrue]; rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const,
      probReal_univ, one_smul, integral_div, integral_sq_gaussianReal_zero_one]; norm_num
  · simp_rw [hprint]; rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const,
      probReal_univ, one_smul, integral_div, integral_sq_gaussianReal_zero_one]; norm_num

private lemma hasFDerivAt_stdGaussianNormalizedPDF_aux {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    HasFDerivAt stdGaussianNormalizedPDF
      (dotProductCLM (-(stdGaussianNormalizedPDF y • y))) y := by
  let pr := fun i : κ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i
  have hdot : HasFDerivAt (fun z : κ → ℝ ↦ z ⬝ᵥ z)
      (∑ i : κ, (y i • pr i + y i • pr i)) y := by
    have hfun : (fun z : κ → ℝ ↦ z ⬝ᵥ z) = fun z ↦ ∑ i : κ, pr i z * pr i z := by
      ext z; simp [dotProduct, pr]
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i _ ↦ (pr i).hasFDerivAt.mul (pr i).hasFDerivAt
  have hquad : HasFDerivAt (fun z : κ → ℝ ↦ -(z ⬝ᵥ z) / 2)
      ((-(2⁻¹ : ℝ)) • ∑ i : κ, (y i • pr i + y i • pr i)) y := by
    have hfun : (fun z : κ → ℝ ↦ -(z ⬝ᵥ z) / 2) = fun z ↦ -(2⁻¹ : ℝ) * (z ⬝ᵥ z) := by
      ext z; ring
    rw [hfun]
    exact hdot.const_mul (-(2⁻¹ : ℝ))
  have hpdf : (stdGaussianNormalizedPDF : (κ → ℝ) → ℝ) =
      fun z ↦ (2 * Real.pi) ^ (-((Fintype.card κ : ℝ) / 2)) * Real.exp (-(z ⬝ᵥ z) / 2) := by
    ext z; exact stdGaussianNormalizedPDF_apply z
  rw [hpdf]
  refine (hquad.exp.const_mul _).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, add_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, pr, dotProductCLM_apply, dotProduct, smul_eq_mul,
    Pi.neg_apply]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Direct Fréchet-derivative counterexample to `scoreTheta2Printed`** (`\label{eq:score theta2}`,
Eq. (3), line 221): for the 1D Gaussian model with `m = 0`, `S η = diagonal [4 + η 0]`, `θ₂ = 0`,
and `x = [2]` (`y = [1]`), `hasFDerivAt_log_locationScalePDF_theta2` yields Fréchet derivative
`dotProductCLM (scoreTheta2 ...)`, whereas `HasFDerivAt.unique` and
`scoreTheta2_printed_vs_true_counterexample` rule out `dotProductCLM (scoreTheta2Printed ...)`. -/
theorem scoreTheta2Printed_not_hasFDerivAt_counterexample :
    let S : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun η ↦ Matrix.diagonal fun _ ↦ 4 + η 0
    let x : Fin 1 → ℝ := fun _ ↦ 2
    let y : Fin 1 → ℝ := normalizedVec 0 (S 0) x
    let ddetS : Fin 1 → ℝ := fun _ ↦ 1
    let dvecInvSqrtS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ -(1 / 2 : ℝ) * ((4 : ℝ) * Real.sqrt 4)⁻¹
    let dpy : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z ↦ -(stdGaussianNormalizedPDF z • z)
    y = (fun _ ↦ 1) ∧
      HasFDerivAt
        (fun η : Fin 1 → ℝ ↦ Real.log (locationScalePDF 0 (S η) stdGaussianNormalizedPDF x))
        (dotProductCLM (scoreTheta2 (S 0) ddetS dvecInvSqrtS
          (normalizedScore stdGaussianNormalizedPDF dpy) y)) 0 ∧
      ¬ HasFDerivAt
        (fun η : Fin 1 → ℝ ↦ Real.log (locationScalePDF 0 (S η) stdGaussianNormalizedPDF x))
        (dotProductCLM (scoreTheta2Printed (S 0) ddetS dvecInvSqrtS
          (normalizedScore stdGaussianNormalizedPDF dpy) y)) 0 := by
  intro S x y ddetS dvecInvSqrtS dpy
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinvsqrt0 : Matrix.posDefInvSqrt (S 0) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (Real.sqrt 4)⁻¹) := by
    simpa [S] using posDefInvSqrt_diagonal_of_pos (d :=
      fun _ : Fin 1 ↦ (4 : ℝ)) (fun _ ↦ by norm_num)
  have hy : y = (fun _ ↦ 1) := by
    ext i; fin_cases i
    simp [y, x, normalizedVec_apply, hinvsqrt0, hsqrt4, Matrix.mulVec, dotProduct]
  have hS : (S 0).PosDef := Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    (x := (0 : Fin 1 → ℝ))
  have hdet : HasFDerivAt (fun η ↦ (S η).det) (dotProductCLM ddetS) 0 := by
    have hfn : (fun η : Fin 1 → ℝ ↦ (S η).det) = fun η ↦ 4 + η 0 := by
      ext η; simp [S]
    rw [hfn]
    refine (hp0.const_add (4 : ℝ)).congr_fderiv ?_
    ext h; simp [ddetS, dotProduct]
  have hinvSqrt : HasFDerivAt (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec)
      (mulVecCLM dvecInvSqrtS) 0 := by
    let g : (Fin 1 → ℝ) → (Fin 1 × Fin 1 → ℝ) := fun η _ ↦ (4 + η 0) ^ (-(1 / 2 : ℝ))
    have hev : (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec) =ᶠ[nhds (0 : Fin 1 → ℝ)] g := by
      have hopen : {η : Fin 1 → ℝ | -(4 : ℝ) < η 0} ∈ nhds (0 : Fin 1 → ℝ) :=
        (isOpen_Ioi.preimage (continuous_apply 0)).mem_nhds (by norm_num)
      filter_upwards [hopen] with η (hη : -(4 : ℝ) < η 0)
      have hpos : ∀ _ : Fin 1, (0 : ℝ) < 4 + η 0 := fun _ ↦ by linarith
      dsimp only [S]
      rw [posDefInvSqrt_diagonal_of_pos hpos]
      ext ⟨j, i⟩; fin_cases j; fin_cases i
      simp [g, Matrix.vec, Real.sqrt_eq_rpow, Real.rpow_neg (hpos 0).le]
    have hg : HasFDerivAt g (mulVecCLM dvecInvSqrtS) 0 := by
      rw [hasFDerivAt_pi']
      rintro ⟨j, i⟩; fin_cases j; fin_cases i
      have hrpow : HasFDerivAt (fun η : Fin 1 → ℝ ↦ (4 + η 0) ^ (-(1 / 2 : ℝ)))
          ((-(1 / 2 : ℝ) * (4 + (0 : Fin 1 → ℝ) 0) ^ (-(1 / 2 : ℝ) - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) 0 :=
        (hp0.const_add (4 : ℝ)).rpow_const (Or.inl (by norm_num))
      refine hrpow.congr_fderiv ?_
      have hpow4 : (4 : ℝ) ^ (-(1 / 2 : ℝ) - 1) = (4 * Real.sqrt 4)⁻¹ := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow, hsqrt4]
        norm_num
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
        mulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Pi.zero_apply, add_zero, smul_eq_mul, dvecInvSqrtS]
      rw [hpow4]
    exact hg.congr_of_eventuallyEq hev
  have hpy : HasFDerivAt stdGaussianNormalizedPDF (dotProductCLM (dpy y)) y := by
    simpa [dpy] using hasFDerivAt_stdGaussianNormalizedPDF_aux y
  have htrue : HasFDerivAt
      (fun η : Fin 1 → ℝ ↦ Real.log (locationScalePDF 0 (S η) stdGaussianNormalizedPDF x))
      (dotProductCLM (scoreTheta2 (S 0) ddetS dvecInvSqrtS
        (normalizedScore stdGaussianNormalizedPDF dpy) y)) 0 := by
    simpa [y] using hasFDerivAt_log_locationScalePDF_theta2 hS hdet hinvSqrt hpy
      (stdGaussianNormalizedPDF_pos _).ne'
  refine ⟨hy, htrue, fun hprint ↦ ?_⟩
  have heq := DFunLike.congr_fun (hprint.unique htrue) (fun _ : Fin 1 ↦ (1 : ℝ))
  have hξ : normalizedScore stdGaussianNormalizedPDF dpy = fun z ↦ -z :=
    funext normalizedScore_stdGaussianNormalizedPDF
  have hS0 : S 0 = Matrix.diagonal fun _ ↦ (4 : ℝ) := by ext a b; simp [S]
  have hcontra := scoreTheta2_printed_vs_true_counterexample.2.2.1
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_one, mul_one, hξ, hy, hS0] at heq
  exact hcontra heq

/-- **Explicit witness for the swapped parity prose in lines 229–230**: `scoreTheta1` is odd
(not even) and `scoreTheta2`/`scoreTheta2Printed` are even (not odd). -/
theorem score_parity_swap_witness :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (4 : ℝ)
    let dm : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ddetS : Fin 1 → ℝ := fun _ ↦ 1
    let dvecInvSqrtS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ -(1 / 2 : ℝ) * ((4 : ℝ) * Real.sqrt 4)⁻¹
    let y₁ : Fin 1 → ℝ := fun _ ↦ 1
    scoreTheta1 dm S (fun z ↦ -z) (-y₁) = -scoreTheta1 dm S (fun z ↦ -z) y₁ ∧
      scoreTheta1 dm S (fun z ↦ -z) (-y₁) ≠ scoreTheta1 dm S (fun z ↦ -z) y₁ ∧
      scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) (-y₁) =
        scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) y₁ ∧
      scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) (-(0 : Fin 1 → ℝ)) ≠
        -scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) (0 : Fin 1 → ℝ) ∧
      scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) (-(0 : Fin 1 → ℝ)) ≠
        -scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) (0 : Fin 1 → ℝ) := by
  intro S dm ddetS dvecInvSqrtS y₁
  have hv : (0 : ℝ) < 4 := by norm_num
  have hinvsqrt := posDefInvSqrt_diagonal_of_pos (d := fun _ : Fin 1 ↦ (4 : ℝ)) fun _ ↦ hv
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : scoreTheta1 dm S (fun z ↦ -z) y₁ 0 = (1 / 2 : ℝ) := by
    simp [scoreTheta1, dm, S, hinvsqrt, hsqrt4, y₁, Matrix.mulVec, dotProduct]
  have hs1_neg : scoreTheta1 dm S (fun z ↦ -z) (-y₁) 0 = -(1 / 2 : ℝ) := by
    rw [scoreTheta1_neg_of_odd dm S (fun _ ↦ rfl) y₁, Pi.neg_apply, hs1]
  have hs2_zero : scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) 0 0 = -(1 / 8 : ℝ) := by
    have h0 := scoreTheta2_fin_one_gaussian hv (0 : Fin 1 → ℝ)
    simp only [Pi.zero_apply] at h0; dsimp [S, ddetS, dvecInvSqrtS]; linarith [h0]
  have hs2p_zero : scoreTheta2Printed S ddetS dvecInvSqrtS (fun z ↦ -z) 0 0 = -(1 / 8 : ℝ) := by
    have h0 := scoreTheta2Printed_fin_one_gaussian hv (0 : Fin 1 → ℝ)
    simp only [Pi.zero_apply] at h0; dsimp [S, ddetS, dvecInvSqrtS]; linarith [h0]
  refine ⟨scoreTheta1_neg_of_odd dm S (fun _ ↦ rfl) y₁, ?_,
    scoreTheta2_neg_of_odd S ddetS dvecInvSqrtS (fun _ ↦ rfl) y₁, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; rw [hs1, hs1_neg] at h0; norm_num at h0
  · intro h; have h0 := congrFun h 0; simp [hs2_zero] at h0; norm_num at h0
  · intro h; have h0 := congrFun h 0; simp [hs2p_zero] at h0; norm_num at h0

end ScoreTheta2

/-! ### 5. Symmetry-based Fisher information decoupling and block inversion (Equation (4)) -/
section SymmetryDecoupling

/-- Under any negation-invariant measure `μ`, the integral of an odd `s₁`, even `s₂`, and even
`py` vanishes componentwise (lines 231–234). -/
theorem integral_odd_mul_even_mul_even_eq_zero {ι q₁ q₂ : Type*}
    (μ : Measure (ι → ℝ)) [μ.IsNegInvariant] {s₁ : (ι → ℝ) → (q₁ → ℝ)} {s₂ : (ι → ℝ) → (q₂ → ℝ)}
    {py : (ι → ℝ) → ℝ} (hs₁ : ∀ y, s₁ (-y) = -s₁ y) (hs₂ : ∀ y, s₂ (-y) = s₂ y)
    (hpy : ∀ y, py (-y) = py y) (i : q₁) (j : q₂) : ∫ y : ι → ℝ, s₁ y i * s₂ y j * py y ∂μ = 0 := by
  have hneg := integral_neg_eq_self (fun y : ι → ℝ ↦ s₁ y i * s₂ y j * py y) μ
  have hodd : ∀ y : ι → ℝ, s₁ (-y) i * s₂ (-y) j * py (-y) = -(s₁ y i * s₂ y j * py y) :=
    fun y ↦ by rw [hs₁ y, hs₂ y, hpy y, Pi.neg_apply, neg_mul, neg_mul]
  simp_rw [hodd, integral_neg] at hneg; linarith

variable {ι q₁ q₂ : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry-based FIM decoupling for `scoreTheta1` and `scoreTheta2` (lines 231–234). -/
theorem scoreTheta1_scoreTheta2_crossFIM_eq_zero (μ : Measure (ι → ℝ)) [μ.IsNegInvariant]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ) (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ)
    {ξ : (ι → ℝ) → (ι → ℝ)} {py : (ι → ℝ) → ℝ} (hξ : ∀ y, ξ (-y) = -ξ y)
    (hpy : ∀ y, py (-y) = py y) :
    Matrix.of (fun i j ↦ ∫ y : ι → ℝ,
        scoreTheta1 dm S ξ y i * scoreTheta2 S ddetS dvecInvSqrtS ξ y j * py y ∂μ) = 0 := by
  ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
  exact integral_odd_mul_even_mul_even_eq_zero μ (scoreTheta1_neg_of_odd dm S hξ)
    (scoreTheta2_neg_of_odd S ddetS dvecInvSqrtS hξ) hpy i j

/-- Symmetry-based FIM decoupling for `scoreTheta1` and `scoreTheta2Printed` (lines 231–234). -/
theorem scoreTheta1_scoreTheta2Printed_crossFIM_eq_zero (μ : Measure (ι → ℝ)) [μ.IsNegInvariant]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ) (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ)
    {ξ : (ι → ℝ) → (ι → ℝ)} {py : (ι → ℝ) → ℝ} (hξ : ∀ y, ξ (-y) = -ξ y)
    (hpy : ∀ y, py (-y) = py y) :
    Matrix.of (fun i j ↦ ∫ y : ι → ℝ,
        scoreTheta1 dm S ξ y i * scoreTheta2Printed S ddetS dvecInvSqrtS ξ y j * py y ∂μ) = 0 := by
  ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
  exact integral_odd_mul_even_mul_even_eq_zero μ (scoreTheta1_neg_of_odd dm S hξ)
    (scoreTheta2Printed_neg_of_odd S ddetS dvecInvSqrtS hξ) hpy i j

/-- Symmetry-based FIM decoupling under `densityMeasure py` when `py` is even (lines 231–234). -/
theorem scoreTheta1_scoreTheta2_crossFIM_densityMeasure_eq_zero
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ) (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ)
    {ξ : (ι → ℝ) → (ι → ℝ)} {py : (ι → ℝ) → ℝ} (hξ : ∀ y, ξ (-y) = -ξ y)
    (hpy : ∀ y, py (-y) = py y) :
    Matrix.of (fun i j ↦ ∫ y : ι → ℝ,
        scoreTheta1 dm S ξ y i * scoreTheta2 S ddetS dvecInvSqrtS ξ y j ∂densityMeasure py) =
          0 := by
  have : (densityMeasure py).IsNegInvariant := isNegInvariant_densityMeasure hpy
  ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
  simpa only [mul_one] using integral_odd_mul_even_mul_even_eq_zero (densityMeasure py)
    (scoreTheta1_neg_of_odd dm S hξ) (scoreTheta2_neg_of_odd S ddetS dvecInvSqrtS hξ)
    (py := fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl) i j

/-- The `(1,1)` mean score FIM block $\mathrm{E}[s_x(\boldsymbol{\theta}_1)
s_x^T(\boldsymbol{\theta}_1)]$ under `densityMeasure py`. -/
noncomputable def scoreTheta1FIM (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    (ξ : (ι → ℝ) → (ι → ℝ)) (py : (ι → ℝ) → ℝ) : Matrix q₁ q₁ ℝ :=
  Matrix.of fun i j ↦
    ∫ y : ι → ℝ, scoreTheta1 dm S ξ y i * scoreTheta1 dm S ξ y j ∂densityMeasure py

/-- The `(2,2)` scale score FIM block $\mathrm{E}[s_x(\boldsymbol{\theta}_2)
s_x^T(\boldsymbol{\theta}_2)]$ under `densityMeasure py`. -/
noncomputable def scoreTheta2FIM (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) (ξ : (ι → ℝ) → (ι → ℝ)) (py : (ι → ℝ) → ℝ) :
    Matrix q₂ q₂ ℝ :=
  Matrix.of fun i j ↦
    ∫ y : ι → ℝ,
      scoreTheta2 S ddetS dvecInvSqrtS ξ y i *
        scoreTheta2 S ddetS dvecInvSqrtS ξ y j ∂densityMeasure py

/-- Joint block Fisher information matrix $\mathbf{I}(\boldsymbol{\theta})$
under `densityMeasure py`. -/
noncomputable def locationScaleBlockFIM (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) (ξ : (ι → ℝ) → (ι → ℝ)) (py : (ι → ℝ) → ℝ) :
    Matrix (q₁ ⊕ q₂) (q₁ ⊕ q₂) ℝ :=
  let I₁₂ : Matrix q₁ q₂ ℝ := Matrix.of fun i j ↦ ∫ y : ι → ℝ,
    scoreTheta1 dm S ξ y i * scoreTheta2 S ddetS dvecInvSqrtS ξ y j ∂densityMeasure py
  Matrix.fromBlocks (scoreTheta1FIM dm S ξ py) I₁₂ I₁₂ᵀ (scoreTheta2FIM S ddetS dvecInvSqrtS ξ py)

/-- When `py` is even and `ξ` is odd, `locationScaleBlockFIM` is block-diagonal. -/
theorem locationScaleBlockFIM_eq_fromBlocks_of_even (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    (ddetS : q₂ → ℝ) (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) {ξ : (ι → ℝ) → (ι → ℝ)}
    {py : (ι → ℝ) → ℝ} (hξ : ∀ y, ξ (-y) = -ξ y) (hpy : ∀ y, py (-y) = py y) :
    locationScaleBlockFIM dm S ddetS dvecInvSqrtS ξ py = Matrix.fromBlocks
      (scoreTheta1FIM dm S ξ py) 0 0 (scoreTheta2FIM S ddetS dvecInvSqrtS ξ py) := by
  dsimp only [locationScaleBlockFIM]
  rw [scoreTheta1_scoreTheta2_crossFIM_densityMeasure_eq_zero dm S ddetS dvecInvSqrtS hξ hpy,
    Matrix.transpose_zero]

/-- **Mean-parameter CRB decoupling** (`\label{eq:CRB theta1 theta2}`, Eq. (4)):
`((locationScaleBlockFIM ...)⁻¹).toBlocks₁₁ = (scoreTheta1FIM dm S ξ py)⁻¹`. -/
theorem toBlocks₁₁_inv_locationScaleBlockFIM_of_even [Fintype q₁] [Fintype q₂]
    [DecidableEq q₁] [DecidableEq q₂] (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) {ξ : (ι → ℝ) → (ι → ℝ)} {py : (ι → ℝ) → ℝ}
    (hξ : ∀ y, ξ (-y) = -ξ y) (hpy : ∀ y, py (-y) = py y) (h₁ : (scoreTheta1FIM dm S ξ py).PosDef)
    (h₂ : (scoreTheta2FIM S ddetS dvecInvSqrtS ξ py).PosDef) :
    ((locationScaleBlockFIM dm S ddetS dvecInvSqrtS ξ py)⁻¹).toBlocks₁₁ =
      (scoreTheta1FIM dm S ξ py)⁻¹ := by
  rw [locationScaleBlockFIM_eq_fromBlocks_of_even dm S ddetS dvecInvSqrtS hξ hpy]
  exact toBlocks₁₁_inv_fromBlocks_zero_of_posDef h₁ h₂

/-- **Scale-parameter CRB decoupling** (`\label{eq:CRB theta1 theta2}`, Eq. (4)). -/
theorem toBlocks₂₂_inv_locationScaleBlockFIM_of_even [Fintype q₁] [Fintype q₂]
    [DecidableEq q₁] [DecidableEq q₂] (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (ddetS : q₂ → ℝ)
    (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ) {ξ : (ι → ℝ) → (ι → ℝ)} {py : (ι → ℝ) → ℝ}
    (hξ : ∀ y, ξ (-y) = -ξ y) (hpy : ∀ y, py (-y) = py y) (h₁ : (scoreTheta1FIM dm S ξ py).PosDef)
    (h₂ : (scoreTheta2FIM S ddetS dvecInvSqrtS ξ py).PosDef) :
    ((locationScaleBlockFIM dm S ddetS dvecInvSqrtS ξ py)⁻¹).toBlocks₂₂ =
      (scoreTheta2FIM S ddetS dvecInvSqrtS ξ py)⁻¹ := by
  rw [locationScaleBlockFIM_eq_fromBlocks_of_even dm S ddetS dvecInvSqrtS hξ hpy]
  exact toBlocks₂₂_inv_fromBlocks_zero_of_posDef h₁ h₂

end SymmetryDecoupling

/-! ### 6. Slepian-Bangs Gaussian Fisher information matrix blocks (Equations (5)–(6)) -/

section GaussianFIM

variable {ι q₁ q₂ : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian FIM `(1,1)` mean block (Slepian-Bangs, Eq. (5)). -/
noncomputable def gaussianFIM11 (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) : Matrix q₁ q₁ ℝ :=
  dmᵀ * S⁻¹ * dm

theorem gaussianFIM11_def (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) :
    gaussianFIM11 dm S = dmᵀ * S⁻¹ * dm := by rfl

/-- Factorization `gaussianFIM11 dm S = (posDefInvSqrt S * dm)ᵀ * (posDefInvSqrt S * dm)`. -/
theorem gaussianFIM11_eq_transpose_mul_self (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    gaussianFIM11 dm S = (Matrix.posDefInvSqrt S * dm)ᵀ * (Matrix.posDefInvSqrt S * dm) := by
  rw [gaussianFIM11, ← hS.posDefInvSqrt_mul_self, Matrix.transpose_mul, hS.isSymm_posDefInvSqrt.eq]
  simp [Matrix.mul_assoc]

/-- For positive-definite `S`, `gaussianFIM11 dm S` is positive semidefinite. -/
theorem posSemidef_gaussianFIM11 (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (gaussianFIM11 dm S).PosSemidef := by
  rw [gaussianFIM11_eq_transpose_mul_self dm hS]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- For positive-definite `S`, `gaussianFIM11 dm S` is symmetric. -/
theorem isSymm_gaussianFIM11 (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (gaussianFIM11 dm S).IsSymm := by
  have hSinv : S⁻¹ᵀ = S⁻¹ := hS.inv.isHermitian
  rw [gaussianFIM11, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hSinv, Matrix.mul_assoc]

/-- When `S` is positive definite and `dm.mulVec` is injective, `gaussianFIM11 dm S` is `PosDef`. -/
theorem posDef_gaussianFIM11 [Fintype q₁] {dm : Matrix ι q₁ ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hdm : Function.Injective dm.mulVec) : (gaussianFIM11 dm S).PosDef := by
  rw [gaussianFIM11]; exact hS.inv.conjTranspose_mul_mul_same hdm

/-- Gaussian FIM `(2,2)` covariance block (Slepian-Bangs, Eq. (6)). -/
noncomputable def gaussianFIM22 (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    Matrix q₂ q₂ ℝ := (1 / 2 : ℝ) • (dvecSᵀ * (S⁻¹ ⊗ₖ S⁻¹) * dvecS)

theorem gaussianFIM22_def (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    gaussianFIM22 dvecS S = (1 / 2 : ℝ) • (dvecSᵀ * (S⁻¹ ⊗ₖ S⁻¹) * dvecS) := by rfl

/-- Factorization `gaussianFIM22 dvecS S = (1/2) • (Mᵀ * M)`. -/
theorem gaussianFIM22_eq_smul_transpose_mul_self (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    gaussianFIM22 dvecS S = (1 / 2 : ℝ) •
      (((Matrix.posDefInvSqrt S ⊗ₖ Matrix.posDefInvSqrt S) * dvecS)ᵀ *
        ((Matrix.posDefInvSqrt S ⊗ₖ Matrix.posDefInvSqrt S) * dvecS)) := by
  rw [gaussianFIM22, ← hS.posDefInvSqrt_mul_self, Matrix.mul_kronecker_mul, Matrix.transpose_mul,
    ← Matrix.kroneckerMap_transpose, hS.isSymm_posDefInvSqrt.eq]; simp [Matrix.mul_assoc]

/-- For positive-definite `S`, `gaussianFIM22 dvecS S` is positive semidefinite. -/
theorem posSemidef_gaussianFIM22 (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (gaussianFIM22 dvecS S).PosSemidef := by
  rw [gaussianFIM22_eq_smul_transpose_mul_self dvecS hS]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)

/-- For positive-definite `S`, `gaussianFIM22 dvecS S` is symmetric. -/
theorem isSymm_gaussianFIM22 (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (gaussianFIM22 dvecS S).IsSymm := by
  have hSinv : S⁻¹ᵀ = S⁻¹ := hS.inv.isHermitian
  rw [gaussianFIM22, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.kroneckerMap_transpose, hSinv,
    Matrix.mul_assoc]

/-- Univariate i.i.d. Gaussian mean Fisher information $I(m) = n / \sigma^2$ (lines 267–272). -/
theorem gaussianFIM11_iid_univariate (n : ℕ) {v : ℝ} (hv : v ≠ 0) :
    let dm : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let S : Matrix (Fin n) (Fin n) ℝ := v • (1 : Matrix (Fin n) (Fin n) ℝ)
    gaussianFIM11 dm S 0 0 = (n : ℝ) / v := by
  intro dm S
  have hinv : S⁻¹ = v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    inv_eq_right_inv (by simp [S, smul_smul, inv_mul_cancel₀ hv])
  simp [gaussianFIM11, hinv, dm, Matrix.mul_apply, div_eq_mul_inv]

/-- Univariate i.i.d. Gaussian variance Fisher information $I(\sigma^2) = n / (2\sigma^4)$. -/
theorem gaussianFIM22_iid_univariate (n : ℕ) {v : ℝ} (hv : v ≠ 0) :
    let dvecS : Matrix (Fin n × Fin n) (Fin 1) ℝ :=
      Matrix.of fun ij _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ).vec ij
    let S : Matrix (Fin n) (Fin n) ℝ := v • (1 : Matrix (Fin n) (Fin n) ℝ)
    gaussianFIM22 dvecS S 0 0 = (n : ℝ) / (2 * v ^ 2) := by
  intro dvecS S
  have hinv : S⁻¹ = v⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    inv_eq_right_inv (by simp [S, smul_smul, inv_mul_cancel₀ hv])
  have h1 : (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      (1 : Matrix (Fin n) (Fin n) ℝ).vec) = (1 : Matrix (Fin n) (Fin n) ℝ).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
  have hprod : ((S⁻¹ ⊗ₖ S⁻¹) * dvecS) = (v ^ 2)⁻¹ • dvecS := by
    rw [hinv, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]; ext ij k
    have hcol : (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * dvecS) ij k =
        (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (1 : Matrix (Fin n) (Fin n) ℝ).vec) ij := rfl
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, hcol, h1]; simp [dvecS, sq]
  have htrace : (dvecSᵀ * dvecS) 0 0 = (n : ℝ) := by
    simp [dvecS, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.vec, Matrix.one_apply]
  calc gaussianFIM22 dvecS S 0 0
    _ = (1 / 2 : ℝ) * ((dvecSᵀ * ((S⁻¹ ⊗ₖ S⁻¹) * dvecS)) 0 0) := by
        simp [gaussianFIM22, Matrix.mul_assoc]
    _ = (1 / 2 : ℝ) * ((v ^ 2)⁻¹ * (n : ℝ)) := by
        rw [hprod, Matrix.mul_smul, Matrix.smul_apply, htrace, smul_eq_mul]
    _ = (n : ℝ) / (2 * v ^ 2) := by ring

/-- Exact 1D Gaussian evaluation of the `(2,2)` scale Fisher information block `scoreTheta2FIM`
for variance $v > 0$, proving `scoreTheta2FIM ... = gaussianFIM22 dvecS S` (`(2 * v ^ 2)⁻¹`). -/
theorem scoreTheta2FIM_fin_one_gaussian {v : ℝ} (hv : 0 < v) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ v
    let ddetS : Fin 1 → ℝ := fun _ ↦ 1
    let dvecInvSqrtS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ -(1 / 2 : ℝ) * (v * Real.sqrt v)⁻¹
    let dvecS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    scoreTheta2FIM S ddetS dvecInvSqrtS (fun z ↦ -z) stdGaussianNormalizedPDF =
      gaussianFIM22 dvecS S := by
  intro S ddetS dvecInvSqrtS dvecS
  have hvne : v ≠ 0 := hv.ne'
  have hinv : S⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ v⁻¹ :=
    inv_eq_right_inv (by ext a b; fin_cases a; fin_cases b; simp [S, hvne])
  have hRHS : gaussianFIM22 dvecS S 0 0 = (2 * v ^ 2)⁻¹ := by
    simp [gaussianFIM22, hinv, dvecS, Matrix.mul_apply, Fintype.sum_prod_type]
    field_simp
  have hscore : ∀ y : Fin 1 → ℝ,
      scoreTheta2 S ddetS dvecInvSqrtS (fun z ↦ -z) y 0 = -(2 * v)⁻¹ + (y 0) ^ 2 / (2 * v) :=
    fun y ↦ scoreTheta2_fin_one_gaussian hv y
  have hint4 : Integrable (fun u : ℝ ↦ u ^ 4) (gaussianReal 0 1) := by
    have hmem : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
      simpa using memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 4
    have hfn4 : (fun u : ℝ ↦ ‖u‖ ^ 4) = fun u ↦ u ^ 4 := by
      ext u; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    exact hfn4 ▸ hmem.integrable_norm_pow (by decide)
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_sq
  have hint42 : Integrable (fun u : ℝ ↦ u ^ 4 - 2 * u ^ 2) (gaussianReal 0 1) :=
    hint4.sub (hint2.const_mul 2)
  have hmom4 : ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hLHS : scoreTheta2FIM S ddetS dvecInvSqrtS (fun z ↦ -z) stdGaussianNormalizedPDF 0 0 =
      (2 * v ^ 2)⁻¹ := by
    simp only [scoreTheta2FIM, Matrix.of_apply]
    simp_rw [hscore, densityMeasure_stdGaussianNormalizedPDF_eq_pi (ι := Fin 1)]
    have hcomp := integral_comp_eval (μ := fun _ : Fin 1 ↦ gaussianReal 0 1) (i := (0 : Fin 1))
      (f := fun u : ℝ ↦ (-(2 * v)⁻¹ + u ^ 2 / (2 * v)) * (-(2 * v)⁻¹ + u ^ 2 / (2 * v)))
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [hcomp]
    have hpoly : (fun u : ℝ ↦ (-(2 * v)⁻¹ + u ^ 2 / (2 * v)) * (-(2 * v)⁻¹ + u ^ 2 / (2 * v))) =
        fun u ↦ (2 * v)⁻¹ ^ 2 * (u ^ 4 - 2 * u ^ 2 + 1) := by
      ext u; field_simp; ring
    rw [hpoly, integral_const_mul, integral_add hint42 (integrable_const 1),
      integral_sub hint4 (hint2.const_mul 2), integral_const_mul, integral_const, probReal_univ,
      one_smul, hmom4, integral_sq_gaussianReal_zero_one]
    field_simp; ring
  ext i j; fin_cases i; fin_cases j; exact hLHS.trans hRHS.symm

end GaussianFIM

end Papers.arxiv_2604_06974
