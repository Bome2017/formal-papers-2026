module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2606_16463.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Basis-Invariant Error Metrics and the $\mathrm{Gr}(2, 5)$ Numerical Example

This module formalizes Section 6 (Basis-Invariant Error Metrics) and Section 8 (Numerical Example
on $\mathrm{Gr}(2, 5)$) of Shingyu Leung, *"Geodesic Interpolation on the Grassmann Manifold:
GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».maxGrassmannError`,
  `Papers.«arxiv-2606.16463».l2GrassmannError`,
  `Papers.«arxiv-2606.16463».observedOrder`,
  `Papers.«arxiv-2606.16463».observedOrder_of_exact_power`: intrinsic $L^\infty$ and $L^2$
  Grassmann geodesic error functionals and the dyadic observed convergence rate $\rho_h$.
* `Papers.«arxiv-2606.16463».projError`,
  `Papers.«arxiv-2606.16463».projError_right_orth`,
  `Papers.«arxiv-2606.16463».inv_sqrt_two_mul_projError_eq_chordalDist`: projection-matrix
  Frobenius error $e_P(Y, \widehat{Y}) = \|Y Y^T - \widehat{Y}\widehat{Y}^T\|_F$, its right
  $O(r)$-invariance, and its chordal/principal-sine identity.
* `Papers.«arxiv-2606.16463».alignedError`,
  `Papers.«arxiv-2606.16463».alignedError_right_orth`,
  `Papers.«arxiv-2606.16463».alignedError_eq_svd_minimizer`,
  `Papers.«arxiv-2606.16463».alignedError_eq_sqrt_two_mul_sub_sum_singularValues`: orthogonal
  Procrustes aligned basis error $e_{\mathrm{align}}(Y, \widehat{Y})$, right $O(r)$-invariance,
  explicit SVD minimizer $R_\ast = V U^T$, and closed-form value
  $\sqrt{2r - 2\sum_{j=1}^r \sigma_j}$.
* `Papers.«arxiv-2606.16463».exYStar`, `Papers.«arxiv-2606.16463».exOmega1`,
  `Papers.«arxiv-2606.16463».exOmega2`, `Papers.«arxiv-2606.16463».exOmega3`,
  `Papers.«arxiv-2606.16463».exOmega`, `Papers.«arxiv-2606.16463».exQ`,
  `Papers.«arxiv-2606.16463».exY`, `Papers.«arxiv-2606.16463».exCurve`: the smooth non-geodesic
  test curve $\gamma(t) = \mathrm{span}(\exp(\Omega(t)) Y_\ast)$ on $\mathrm{Gr}(2, 5)$, together
  with `exYStar_orthonormal`, `exOmega_skewSymm`, `exQ_orthogonal`, `exY_orthonormal`,
  `contMDiff_exCurve`, and `exCurve_not_geodesic`.
* `Papers.«arxiv-2606.16463».gridNode`, `Papers.«arxiv-2606.16463».subgridNode`,
  `Papers.«arxiv-2606.16463».stencilStart`, `Papers.«arxiv-2606.16463».stencilStart_add_le`:
  uniform coarse grid nodes $t_i = i/N$, refined test nodes $t_{i,\ell} = t_i + \ell/(NK)$, and
  forward/right-boundary stencil selection.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 6 (`\label{sec:error}`): intrinsic $E_\infty(h)$, $E_2(h)$, observed rate $\rho_h$,
    projection-matrix error $e_P(Y, \widehat{Y})$, and Procrustes-aligned error
    $e_{\mathrm{align}}(Y, \widehat{Y})$.
  - Section 8 (`\label{sec:numerical_example}`): $\mathrm{Gr}(2, 5)$ test curve
    $Y(t) = \exp(\Omega(t)) Y_\ast$, smoothness, non-geodesic property, and stencil/grid formulas.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Intrinsic Grassmann Error Metrics and Observed Order (Section 6.1) -/

/-- Maximum intrinsic Grassmann geodesic error
$E_\infty = \sup_{t \in [a, b]} d_{\mathrm{Gr}}(\gamma(t), \widehat{\gamma}(t))$
between two Grassmann-valued curves on $[a, b]$. -/
@[expose] def maxGrassmannError {r m : ℕ} (γ γ_hat : ℝ → Grassmannian r m) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ dist (γ t) (γ_hat t)) '' Set.Icc a b)

theorem maxGrassmannError_def {r m : ℕ} (γ γ_hat : ℝ → Grassmannian r m) (a b : ℝ) :
    maxGrassmannError γ γ_hat a b = sSup ((fun t ↦ dist (γ t) (γ_hat t)) '' Set.Icc a b) :=
  rfl

/-- On a nonempty compact interval $[a, b]$ ($a \le b$), continuous Grassmannian curves attain
their maximum intrinsic error `maxGrassmannError γ γ_hat a b`. -/
theorem isGreatest_maxGrassmannError {r m : ℕ} {γ γ_hat : ℝ → Grassmannian r m} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (hγ_hat : ContinuousOn γ_hat (Set.Icc a b)) :
    IsGreatest ((fun t ↦ dist (γ t) (γ_hat t)) '' Set.Icc a b)
      (maxGrassmannError γ γ_hat a b) := by
  have hcont : ContinuousOn (fun t ↦ dist (γ t) (γ_hat t)) (Set.Icc a b) :=
    continuous_dist.comp_continuousOn (hγ.prodMk hγ_hat)
  have hcomp : IsCompact ((fun t ↦ dist (γ t) (γ_hat t)) '' Set.Icc a b) :=
    isCompact_Icc.image_of_continuousOn hcont
  have hne : ((fun t ↦ dist (γ t) (γ_hat t)) '' Set.Icc a b).Nonempty :=
    (Set.nonempty_Icc.2 hab).image _
  rw [maxGrassmannError]
  exact ⟨hcomp.sSup_mem hne, fun _ hx ↦ le_csSup hcomp.bddAbove hx⟩

/-- Integrated $L^2$ intrinsic Grassmann geodesic error
$E_2 = \left(\int_a^b d_{\mathrm{Gr}}(\gamma(t), \widehat{\gamma}(t))^2\,dt\right)^{1/2}$. -/
@[expose] def l2GrassmannError {r m : ℕ} (γ γ_hat : ℝ → Grassmannian r m) (a b : ℝ) : ℝ :=
  Real.sqrt (∫ t in a..b, dist (γ t) (γ_hat t) ^ 2)

theorem l2GrassmannError_def {r m : ℕ} (γ γ_hat : ℝ → Grassmannian r m) (a b : ℝ) :
    l2GrassmannError γ γ_hat a b = Real.sqrt (∫ t in a..b, dist (γ t) (γ_hat t) ^ 2) :=
  rfl

/-- For $a \le b$, the squared $L^2$ Grassmann error equals the interval integral of squared
geodesic distance. -/
theorem sq_l2GrassmannError {r m : ℕ} (γ γ_hat : ℝ → Grassmannian r m) {a b : ℝ} (hab : a ≤ b) :
    l2GrassmannError γ γ_hat a b ^ 2 = ∫ t in a..b, dist (γ t) (γ_hat t) ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)

/-- Dyadic observed convergence order $\rho_h = \log_2(E(h) / E(h / 2))$. -/
@[expose] def observedOrder (E : ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.logb 2 (E h / E (h / 2))

@[simp]
theorem observedOrder_def (E : ℝ → ℝ) (h : ℝ) :
    observedOrder E h = Real.logb 2 (E h / E (h / 2)) :=
  rfl

/-- If an error profile obeys an exact power law $E(s) = C s^p$ for all $s > 0$ with $C > 0$,
then the dyadic observed convergence order $\rho_h$ equals $p$ for every $h > 0$. -/
theorem observedOrder_of_exact_power {E : ℝ → ℝ} {C p h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hE : ∀ s : ℝ, 0 < s → E s = C * s ^ p) :
    observedOrder E h = p := by
  have hh2 : 0 < h / 2 := half_pos hh
  have hdiv : h / (h / 2) = 2 := by field_simp
  rw [observedOrder, hE h hh, hE (h / 2) hh2, mul_div_mul_left _ _ hC.ne',
    ← Real.div_rpow hh.le hh2.le, hdiv]
  exact Real.logb_rpow (by norm_num) (by norm_num)

/-! ### 2. Projection-Matrix Error and Orthogonal Procrustes Aligned Error (Sections 6.2–6.3) -/

/-- Projection-matrix Frobenius error $e_P(Y, \widehat{Y}) = \|Y Y^T - \widehat{Y}\widehat{Y}^T\|_F$
between two $m \times r$ matrix representatives. -/
@[expose] def projError {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  ‖Y * Yᵀ - Y_hat * Y_hatᵀ‖

theorem projError_def {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) :
    projError Y Y_hat = ‖Y * Yᵀ - Y_hat * Y_hatᵀ‖ :=
  rfl

/-- For orthonormal-column matrices $Y, \widehat{Y}$, `projError` equals the Frobenius distance
between the intrinsic Grassmann projectors `projMatrix`. -/
theorem projError_eq_norm_projMatrix_sub {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ)
    (hY : Yᵀ * Y = 1) (hY_hat : Y_hatᵀ * Y_hat = 1) :
    projError Y Y_hat =
      ‖projMatrix (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) -
        projMatrix (TauCeti.finiteGrassmannian.ofOrthonormalCols Y_hat hY_hat)‖ := by
  rw [projError, projMatrix_ofOrthonormalCols Y hY, projMatrix_ofOrthonormalCols Y_hat hY_hat]

/-- Right $O(r)$-invariance of the projection-matrix error:
$e_P(Y R_1, \widehat{Y} R_2) = e_P(Y, \widehat{Y})$ for $R_1, R_2 \in O(r)$. -/
theorem projError_right_orth {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ)
    (R₁ R₂ : Matrix.unitaryGroup (Fin r) ℝ) :
    projError (Y * (R₁ : Matrix (Fin r) (Fin r) ℝ))
      (Y_hat * (R₂ : Matrix (Fin r) (Fin r) ℝ)) = projError Y Y_hat := by
  have hR₁ : (R₁ : Matrix (Fin r) (Fin r) ℝ) * (R₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.1 R₁.2
  have hR₂ : (R₂ : Matrix (Fin r) (Fin r) ℝ) * (R₂ : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.1 R₂.2
  have hmul : ∀ (Z : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      R * Rᵀ = 1 → (Z * R) * (Z * R)ᵀ = Z * Zᵀ := fun Z R hR ↦ by
    calc (Z * R) * (Z * R)ᵀ = Z * (R * Rᵀ) * Zᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Z * Zᵀ := by rw [hR, Matrix.mul_one]
  rw [projError, projError, hmul Y _ hR₁, hmul Y_hat _ hR₂]

/-- Principal-sine / chordal identity for the projection-matrix error: for orthonormal
representatives $Y, \widehat{Y}$, $\frac{1}{\sqrt{2}} e_P(Y, \widehat{Y})$ equals the chordal
distance $(\sum_{j=1}^r \sin^2 \theta_j)^{1/2}$ between $\mathrm{span}(Y)$ and
$\mathrm{span}(\widehat{Y})$. -/
theorem inv_sqrt_two_mul_projError_eq_chordalDist {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ)
    (hY : Yᵀ * Y = 1) (hY_hat : Y_hatᵀ * Y_hat = 1) :
    (1 / √2) * projError Y Y_hat =
      TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y_hat hY_hat) := by
  have hY' : Yᴴ * Y = 1 := by simpa using hY
  have hY_hat' : Y_hatᴴ * Y_hat = 1 := by simpa using hY_hat
  rw [TauCeti.finiteGrassmannian.chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap,
    TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols Y hY',
    TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols Y_hat hY_hat']
  congr 1
  have hclm :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Y * Yᴴ) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Y_hat * Y_hatᴴ) :
            EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
              EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
        (Y * Yᵀ - Y_hat * Y_hatᵀ).toEuclideanLin := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Y * Yᴴ) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Y_hat * Y_hatᴴ) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← map_sub]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hclm, projError, Matrix.frobenius_norm_eq_tauCeti_frobenius]

/-- Orthogonal Procrustes aligned basis error
$e_{\mathrm{align}}(Y, \widehat{Y}) = \inf_{R \in O(r)} \|Y - \widehat{Y} R\|_F$. -/
@[expose] def alignedError {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  sInf ((fun R : Matrix (Fin r) (Fin r) ℝ ↦ ‖Y - Y_hat * R‖) '' {R | Rᵀ * R = 1})

theorem alignedError_def {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) :
    alignedError Y Y_hat =
      sInf ((fun R : Matrix (Fin r) (Fin r) ℝ ↦ ‖Y - Y_hat * R‖) '' {R | Rᵀ * R = 1}) :=
  rfl

/-- `alignedError Y Y_hat` is attained as a genuine minimum on $O(r)$ and equals
$\sqrt{\|Y\|_F^2 + \|\widehat{Y}\|_F^2 - 2\|Y^T \widehat{Y}\|_\ast}$. -/
theorem alignedError_eq_sqrt_frobenius_sub_nuclearNorm {m r : ℕ}
    (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) :
    alignedError Y Y_hat =
      Real.sqrt (‖Y‖ ^ 2 + ‖Y_hat‖ ^ 2 - 2 * Matrix.nuclearNorm (Yᵀ * Y_hat)) :=
  (Matrix.isLeast_frobenius_sub_orthogonal Y Y_hat).csInf_eq

/-- The infimum in `alignedError Y Y_hat` is a genuine minimum (`IsLeast`) over
$\{R \in \mathbb{R}^{r \times r} : R^T R = I_r\}$. -/
theorem isLeast_alignedError {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) :
    IsLeast ((fun R : Matrix (Fin r) (Fin r) ℝ ↦ ‖Y - Y_hat * R‖) '' {R | Rᵀ * R = 1})
      (alignedError Y Y_hat) := by
  rw [alignedError_eq_sqrt_frobenius_sub_nuclearNorm]
  exact Matrix.isLeast_frobenius_sub_orthogonal Y Y_hat

private theorem frobenius_norm_sq_mul_orth {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {R : Matrix (Fin r) (Fin r) ℝ} (hR : Rᵀ * R = 1) :
    ‖A * R‖ ^ 2 = ‖A‖ ^ 2 := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  calc ((A * R)ᵀ * (A * R)).trace = (Rᵀ * (Aᵀ * A) * R).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((R * Rᵀ) * (Aᵀ * A)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hR', Matrix.one_mul]

/-- Right $O(r)$-invariance of the aligned Procrustes error:
$e_{\mathrm{align}}(Y R_1, \widehat{Y} R_2) = e_{\mathrm{align}}(Y, \widehat{Y})$ for
$R_1, R_2 \in O(r)$. -/
theorem alignedError_right_orth {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ)
    (R₁ R₂ : Matrix.unitaryGroup (Fin r) ℝ) :
    alignedError (Y * (R₁ : Matrix (Fin r) (Fin r) ℝ))
      (Y_hat * (R₂ : Matrix (Fin r) (Fin r) ℝ)) = alignedError Y Y_hat := by
  set Q₁ : Matrix (Fin r) (Fin r) ℝ := (R₁ : Matrix (Fin r) (Fin r) ℝ)
  set Q₂ : Matrix (Fin r) (Fin r) ℝ := (R₂ : Matrix (Fin r) (Fin r) ℝ)
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := by
    simpa only [Q₁, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.1 R₁.2
  have hQ₂ : Q₂ᵀ * Q₂ = 1 := by
    simpa only [Q₂, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.1 R₂.2
  have hQ₁_tr : (Q₁ᵀ)ᵀ * Q₁ᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ₁
  rw [alignedError_eq_sqrt_frobenius_sub_nuclearNorm,
    alignedError_eq_sqrt_frobenius_sub_nuclearNorm,
    frobenius_norm_sq_mul_orth Y hQ₁, frobenius_norm_sq_mul_orth Y_hat hQ₂]
  have hmul : (Y * Q₁)ᵀ * (Y_hat * Q₂) = (Q₁ᵀ * (Yᵀ * Y_hat)) * Q₂ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, Matrix.nuclearNorm_mul_orthogonal hQ₂,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hQ₁_tr]

/-- **Procrustes SVD minimizer (compact SVD form)**: if $D : \mathrm{CompactSVD}\ r\ r\ r$ is a
compact SVD of $Y^T \widehat{Y}$, then $R_\ast = D.V D.U^T \in O(r)$ attains
$\|Y - \widehat{Y} R_\ast\|_F = e_{\mathrm{align}}(Y, \widehat{Y})$. -/
theorem alignedError_eq_compactSVD_minimizer {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix.CompactSVD r r r) (hD : D.IsCompactSVD (Yᵀ * Y_hat)) :
    D.V * D.Uᵀ ∈ Matrix.unitaryGroup (Fin r) ℝ ∧
      ‖Y - Y_hat * (D.V * D.Uᵀ)‖ = alignedError Y Y_hat := by
  obtain ⟨hU, hV, hs, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D (Yᵀ * Y_hat)).1 hD
  have hR : (D.V * D.Uᵀ)ᵀ * (D.V * D.Uᵀ) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D.Vᵀ D.V, hV, Matrix.one_mul, mul_eq_one_comm.mp hU]
  have hmem : D.V * D.Uᵀ ∈ Matrix.unitaryGroup (Fin r) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hR
  have hmax : D.V * D.Uᵀ ∈ Matrix.traceMaximizerSet (Yᵀ * Y_hat) :=
    Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hU hV hs heval
  have hsq := (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet Y Y_hat hR).2 hmax
  refine ⟨hmem, ?_⟩
  rw [alignedError_eq_sqrt_frobenius_sub_nuclearNorm, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Closed-form Procrustes aligned error (compact SVD form)**: for orthonormal matrices $Y$ and
$\widehat{Y}$ and any compact SVD $D : \mathrm{CompactSVD}\ r\ r\ r$ of $Y^T \widehat{Y}$,
$e_{\mathrm{align}}(Y, \widehat{Y}) = \sqrt{2r - 2\sum_{j=1}^r \sigma_j}$. -/
theorem alignedError_eq_sqrt_two_mul_sub_sum_compactSVD {m r : ℕ}
    (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1) (hY_hat : Y_hatᵀ * Y_hat = 1)
    (D : Matrix.CompactSVD r r r) (hD : D.IsCompactSVD (Yᵀ * Y_hat)) :
    alignedError Y Y_hat = Real.sqrt (2 * (r : ℝ) - 2 * ∑ j : Fin r, D.s j) := by
  have hY_sq : ‖Y‖ ^ 2 = (r : ℝ) := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hY, Matrix.trace_one,
      Fintype.card_fin]
  have hYh_sq : ‖Y_hat‖ ^ 2 = (r : ℝ) := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hY_hat, Matrix.trace_one,
      Fintype.card_fin]
  rw [alignedError_eq_sqrt_frobenius_sub_nuclearNorm, hY_sq, hYh_sq, hD.nuclearNorm_eq]
  ring_nf

/-- **Procrustes SVD minimizer (ordered thin SVD form)**: if $D$ is an ordered thin SVD of
$Y^T \widehat{Y}$, then $R_\ast = D.V D.U^T \in O(r)$ attains
$\|Y - \widehat{Y} R_\ast\|_F = e_{\mathrm{align}}(Y, \widehat{Y})$. -/
theorem alignedError_eq_svd_minimizer {m r : ℕ} (Y Y_hat : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix.CompactSVD r r (min r r)) (hD : D.IsOrderedThinSVD (Yᵀ * Y_hat)) :
    D.V * D.Uᵀ ∈ Matrix.unitaryGroup (Fin r) ℝ ∧
      ‖Y - Y_hat * (D.V * D.Uᵀ)‖ = alignedError Y Y_hat := by
  have hcast : (D.castRank (min_self r)).V * (D.castRank (min_self r)).Uᵀ = D.V * D.Uᵀ := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.CompactSVD.castRank_V,
      Matrix.CompactSVD.castRank_U, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv (finCongr (min_self r).symm) _ _ fun _ ↦ rfl
  simpa only [hcast] using
    alignedError_eq_compactSVD_minimizer Y Y_hat (D.castRank (min_self r))
      (hD.1.castRank (min_self r))

/-- **Closed-form Procrustes aligned error (ordered thin SVD form)**: if $Y^T Y = I_r$,
$\widehat{Y}^T \widehat{Y} = I_r$, and $D$ is an ordered thin SVD of $Y^T \widehat{Y}$, then
$e_{\mathrm{align}}(Y, \widehat{Y}) = \sqrt{2r - 2\sum_j D.s_j}$. -/
theorem alignedError_eq_sqrt_two_mul_sub_sum_singularValues {m r : ℕ}
    (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1) (hY_hat : Y_hatᵀ * Y_hat = 1)
    (D : Matrix.CompactSVD r r (min r r)) (hD : D.IsOrderedThinSVD (Yᵀ * Y_hat)) :
    alignedError Y Y_hat = Real.sqrt (2 * (r : ℝ) - 2 * ∑ j : Fin (min r r), D.s j) := by
  rw [alignedError_eq_sqrt_two_mul_sub_sum_compactSVD Y Y_hat hY hY_hat
    (D.castRank (min_self r)) (hD.1.castRank (min_self r))]
  congr 3
  exact Fintype.sum_equiv (finCongr (min_self r).symm) _ _ fun _ ↦ rfl

/-! ### 3. Numerical Example Curve on $\mathrm{Gr}(2, 5)$ (Section 8) -/

/-- Reference $5 \times 2$ orthonormal frame $Y_\ast = [e_1, e_2]$ on $\mathbb{R}^5$. -/
@[expose] def exYStar : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.single 0 0 1 + Matrix.single 1 1 1

theorem exYStar_def :
    exYStar = Matrix.single 0 0 1 + Matrix.single 1 1 1 :=
  rfl

@[simp]
theorem exYStar_col_zero : exYStar.col 0 = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [exYStar, Matrix.single]

@[simp]
theorem exYStar_col_one : exYStar.col 1 = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [exYStar, Matrix.single]

/-- The reference basis $Y_\ast = [e_1, e_2]$ has orthonormal columns ($Y_\ast^T Y_\ast = I_2$). -/
theorem exYStar_orthonormal : exYStarᵀ * exYStar = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exYStar, Matrix.mul_apply, Matrix.single, Function.swap]

/-- First skew-symmetric generator $\Omega_1 = (E_{31} - E_{13}) + \frac{1}{2}(E_{42} - E_{24})$
on $\mathbb{R}^5$. -/
@[expose] def exOmega1 : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.single 2 0 1 - Matrix.single 0 2 1) +
    (1 / 2 : ℝ) • (Matrix.single 3 1 1 - Matrix.single 1 3 1)

theorem exOmega1_def :
    exOmega1 = (Matrix.single 2 0 1 - Matrix.single 0 2 1) +
      (1 / 2 : ℝ) • (Matrix.single 3 1 1 - Matrix.single 1 3 1) :=
  rfl

/-- Second skew-symmetric generator $\Omega_2 = (E_{41} - E_{14}) + (E_{52} - E_{25})$ on
$\mathbb{R}^5$. -/
@[expose] def exOmega2 : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.single 3 0 1 - Matrix.single 0 3 1) +
    (Matrix.single 4 1 1 - Matrix.single 1 4 1)

theorem exOmega2_def :
    exOmega2 = (Matrix.single 3 0 1 - Matrix.single 0 3 1) +
      (Matrix.single 4 1 1 - Matrix.single 1 4 1) :=
  rfl

/-- Third skew-symmetric generator $\Omega_3 = (E_{51} - E_{15}) + \frac{7}{10}(E_{32} - E_{23})$
on $\mathbb{R}^5$. -/
@[expose] def exOmega3 : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.single 4 0 1 - Matrix.single 0 4 1) +
    (7 / 10 : ℝ) • (Matrix.single 2 1 1 - Matrix.single 1 2 1)

theorem exOmega3_def :
    exOmega3 = (Matrix.single 4 0 1 - Matrix.single 0 4 1) +
      (7 / 10 : ℝ) • (Matrix.single 2 1 1 - Matrix.single 1 2 1) :=
  rfl

/-- Time-dependent skew-symmetric generator
$\Omega(t) = \frac{1}{4}\sin(2\pi t)\Omega_1 + \frac{1}{5}\cos(3\pi t)\Omega_2 +
\frac{3}{20}t\,\Omega_3$. -/
@[expose] def exOmega (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * t)) • exOmega1 +
    ((1 / 5 : ℝ) * Real.cos (3 * Real.pi * t)) • exOmega2 +
    ((3 / 20 : ℝ) * t) • exOmega3

theorem exOmega_def (t : ℝ) :
    exOmega t = ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * t)) • exOmega1 +
      ((1 / 5 : ℝ) * Real.cos (3 * Real.pi * t)) • exOmega2 +
      ((3 / 20 : ℝ) * t) • exOmega3 :=
  rfl

private theorem exOmega1_skewSymm : exOmega1ᵀ = -exOmega1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [exOmega1, Matrix.single]

private theorem exOmega2_skewSymm : exOmega2ᵀ = -exOmega2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [exOmega2, Matrix.single]

private theorem exOmega3_skewSymm : exOmega3ᵀ = -exOmega3 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [exOmega3, Matrix.single]

/-- Skew-symmetry $\Omega(t)^T = -\Omega(t)$ for all $t \in \mathbb{R}$. -/
theorem exOmega_skewSymm : ∀ t, (exOmega t)ᵀ = -exOmega t := fun t ↦ by
  rw [exOmega, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_smul, exOmega1_skewSymm, exOmega2_skewSymm,
    exOmega3_skewSymm, smul_neg, smul_neg, smul_neg]
  abel

/-- Time-dependent orthogonal transformation $Q(t) = \exp(\Omega(t)) \in O(5)$. -/
@[expose] def exQ (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  NormedSpace.exp (exOmega t)

theorem exQ_def (t : ℝ) : exQ t = NormedSpace.exp (exOmega t) :=
  rfl

/-- Orthonormal frame curve $Y(t) = Q(t) Y_\ast \in \mathbb{R}^{5 \times 2}$. -/
@[expose] def exY (t : ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  exQ t * exYStar

theorem exY_def (t : ℝ) : exY t = exQ t * exYStar :=
  rfl

private theorem exp_orthogonal_of_skewSymm {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X) :
    (NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1 := by
  have hcomm : Commute (-X) X := Commute.neg_left rfl
  rw [← Matrix.exp_transpose, hX, ← Matrix.exp_add_of_commute (-X) X hcomm,
    neg_add_cancel, NormedSpace.exp_zero]

/-- $Q(t) = \exp(\Omega(t))$ is orthogonal ($Q(t)^T Q(t) = I_5$) for all $t \in \mathbb{R}$. -/
theorem exQ_orthogonal : ∀ t, (exQ t)ᵀ * exQ t = 1 := fun t ↦
  exp_orthogonal_of_skewSymm (exOmega_skewSymm t)

/-- $Y(t) = Q(t) Y_\ast$ has orthonormal columns ($Y(t)^T Y(t) = I_2$) for all
$t \in \mathbb{R}$. -/
theorem exY_orthonormal : ∀ t, (exY t)ᵀ * exY t = 1 := fun t ↦ by
  calc (exY t)ᵀ * exY t = exYStarᵀ * ((exQ t)ᵀ * exQ t) * exYStar := by
        simp only [exY, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = exYStarᵀ * exYStar := by rw [exQ_orthogonal t, Matrix.mul_one]
    _ = 1 := exYStar_orthonormal

/-- Exact smooth test curve $\gamma(t) = \mathrm{span}(Y(t))$ on $\mathrm{Gr}(2, 5)$. -/
@[expose] def exCurve (t : ℝ) : Grassmannian 2 5 :=
  TauCeti.finiteGrassmannian.ofOrthonormalCols (exY t) (exY_orthonormal t)

theorem exCurve_def (t : ℝ) :
    exCurve t = TauCeti.finiteGrassmannian.ofOrthonormalCols (exY t) (exY_orthonormal t) :=
  rfl

private theorem contDiff_exOmega : ContDiff ℝ ∞ exOmega := by
  have hc1 : ContDiff ℝ ∞ fun t : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * Real.pi * t) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hc2 : ContDiff ℝ ∞ fun t : ℝ ↦ (1 / 5 : ℝ) * Real.cos (3 * Real.pi * t) :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hc3 : ContDiff ℝ ∞ fun t : ℝ ↦ (3 / 20 : ℝ) * t :=
    contDiff_const.mul contDiff_id
  exact ((hc1.smul contDiff_const).add (hc2.smul contDiff_const)).add (hc3.smul contDiff_const)

private theorem contDiff_exY_entry (i : Fin 5) (j : Fin 2) :
    ContDiff ℝ ∞ fun t ↦ exY t i j := by
  have hQ : ContDiff ℝ ∞ exQ :=
    (NormedSpace.contDiff_exp ℝ (A := Matrix (Fin 5) (Fin 5) ℝ) (k := ∞)).comp contDiff_exOmega
  have hQ_entry : ∀ k : Fin 5, ContDiff ℝ ∞ fun t ↦ exQ t i k := fun k ↦ by
    let projCLM : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).comp
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ Fin 5 → ℝ) i))
    exact projCLM.contDiff.comp hQ
  simp only [exY, Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦ (hQ_entry k).mul contDiff_const

/-- The test curve `exCurve` is $C^\infty$-smooth on $\mathrm{Gr}(2, 5)$. -/
theorem contMDiff_exCurve : ContMDiff 𝓘(ℝ, ℝ) (GrassmannModel 2 5) ∞ exCurve :=
  contMDiff_ofOrthonormalCols exY exY_orthonormal contDiff_exY_entry

/-! ### 4. Proof That `exCurve` Is Not a Geodesic -/

private def exOmegaDeriv (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ((Real.pi / 2 : ℝ) * Real.cos (2 * Real.pi * t)) • exOmega1 -
    ((3 * Real.pi / 5 : ℝ) * Real.sin (3 * Real.pi * t)) • exOmega2 +
    (3 / 20 : ℝ) • exOmega3

private theorem hasDerivAt_exOmega (t : ℝ) : HasDerivAt exOmega (exOmegaDeriv t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * Real.pi * s))
      ((Real.pi / 2 : ℝ) * Real.cos (2 * Real.pi * t)) t := by
    have h := (((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).const_mul (1 / 4 : ℝ)
    exact h.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 5 : ℝ) * Real.cos (3 * Real.pi * s))
      (-((3 * Real.pi / 5 : ℝ) * Real.sin (3 * Real.pi * t))) t := by
    have h := (((hasDerivAt_id' t).const_mul (3 * Real.pi)).cos).const_mul (1 / 5 : ℝ)
    exact h.congr_deriv (by ring)
  have hd3 : HasDerivAt (fun s : ℝ ↦ (3 / 20 : ℝ) * s) (3 / 20 : ℝ) t :=
    ((hasDerivAt_id' t).mul_const (3 / 20 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ mul_comm (3 / 20 : ℝ) s) |>.congr_deriv (one_mul _)
  have hsum := ((hd1.smul_const exOmega1).add (hd2.smul_const exOmega2)).add
    (hd3.smul_const exOmega3)
  exact hsum.congr_deriv (by rw [neg_smul, ← sub_eq_add_neg]; rfl)

private theorem hasDerivAt_exQ (t : ℝ) :
    HasDerivAt exQ (TauCeti.expFDeriv ℝ (exOmega t) (exOmegaDeriv t)) t :=
  (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (exOmega t)).comp_hasDerivAt t (hasDerivAt_exOmega t)

private theorem deriv_exY_eq (t : ℝ) :
    deriv exY t = TauCeti.expFDeriv ℝ (exOmega t) (exOmegaDeriv t) * exYStar := by
  let B : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] Matrix (Fin 5) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * exYStar
        map_add' := fun M N ↦ Matrix.add_mul M N exYStar
        map_smul' := fun c M ↦ Matrix.smul_mul c M exYStar }
  exact (B.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exQ t)).deriv

private theorem frobenius_norm_orth_mul {n : ℕ} {Q : Matrix (Fin 5) (Fin 5) ℝ} (hQ : Qᵀ * Q = 1)
    (A : Matrix (Fin 5) (Fin n) ℝ) : ‖Q * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  calc ((Q * A)ᵀ * (Q * A)).trace = (Aᵀ * (Qᵀ * Q) * A).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hQ, Matrix.mul_one]

private theorem frobenius_norm_mul_orth {m : ℕ} (A : Matrix (Fin m) (Fin 5) ℝ)
    {Q : Matrix (Fin 5) (Fin 5) ℝ} (hQ : Qᵀ * Q = 1) : ‖A * Q‖ = ‖A‖ := by
  have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ
  rw [← Matrix.frobenius_norm_transpose (A * Q), Matrix.transpose_mul,
    frobenius_norm_orth_mul hQt, Matrix.frobenius_norm_transpose]

private theorem norm_exp_sub_one_le_of_skewSymm {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X))
      (NormedSpace.exp (u • X) * X) u := fun u ↦ hasDerivAt_exp_smul_const X u
  have hcont : Continuous fun u : ℝ ↦ NormedSpace.exp (u • X) * X :=
    ((NormedSpace.contDiff_exp ℝ (k := ∞)).continuous.comp
      (continuous_id.smul continuous_const)).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun u _ ↦ hderiv u) (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, NormedSpace.exp_zero] at hint
  rw [← hint]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖NormedSpace.exp (u • X) * X‖ ≤ ‖X‖ := fun u _ ↦ by
    have huX : (u • X)ᵀ = -(u • X) := by rw [Matrix.transpose_smul, hX, smul_neg]
    rw [frobenius_norm_orth_mul (exp_orthogonal_of_skewSymm huX)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by simp)

private theorem norm_expFDeriv_le_of_skewSymm {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X)
    (Y : Matrix (Fin 5) (Fin 5) ℝ) : ‖TauCeti.expFDeriv ℝ X Y‖ ≤ ‖Y‖ := by
  have heq : TauCeti.expFDeriv ℝ X Y =
      ∫ u in (0 : ℝ)..1, NormedSpace.exp ((1 - u) • X) * Y * NormedSpace.exp (u • X) := by
    rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ)]
    rfl
  rw [heq]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - u) • X) * Y * NormedSpace.exp (u • X)‖ ≤ ‖Y‖ := fun u _ ↦ by
    have h1 : ((1 - u) • X)ᵀ = -((1 - u) • X) := by rw [Matrix.transpose_smul, hX, smul_neg]
    have h2 : (u • X)ᵀ = -(u • X) := by rw [Matrix.transpose_smul, hX, smul_neg]
    rw [frobenius_norm_mul_orth _ (exp_orthogonal_of_skewSymm h2),
      frobenius_norm_orth_mul (exp_orthogonal_of_skewSymm h1)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by simp)

private theorem norm_expFDeriv_sub_self_le_of_skewSymm {X : Matrix (Fin 5) (Fin 5) ℝ}
    (hX : Xᵀ = -X) (Y : Matrix (Fin 5) (Fin 5) ℝ) :
    ‖TauCeti.expFDeriv ℝ X Y - Y‖ ≤ ‖X‖ * ‖Y‖ := by
  let g : ℝ → Matrix (Fin 5) (Fin 5) ℝ :=
    fun u ↦ NormedSpace.exp ((1 - u) • X) * Y * NormedSpace.exp (u • X)
  have hg_cont : Continuous g :=
    (((NormedSpace.contDiff_exp ℝ (k := ∞)).continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
      ((NormedSpace.contDiff_exp ℝ (k := ∞)).continuous.comp
        (continuous_id.smul continuous_const))
  have hsub : TauCeti.expFDeriv ℝ X Y - Y = ∫ u in (0 : ℝ)..1, (g u - Y) := by
    rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ)]
    have hi : ∫ u in (0 : ℝ)..1, (g u - Y) = (∫ u in (0 : ℝ)..1, g u) - (∫ _ in (0 : ℝ)..1, Y) :=
      intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 1) intervalIntegrable_const
    rw [hi, intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  rw [hsub]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖g u - Y‖ ≤ ‖X‖ * ‖Y‖ := fun u hu ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    have h1 : ((1 - u) • X)ᵀ = -((1 - u) • X) := by rw [Matrix.transpose_smul, hX, smul_neg]
    have h2 : (u • X)ᵀ = -(u • X) := by rw [Matrix.transpose_smul, hX, smul_neg]
    have hsplit : g u - Y =
        (NormedSpace.exp ((1 - u) • X) - 1) * (Y * NormedSpace.exp (u • X)) +
          Y * (NormedSpace.exp (u • X) - 1) := by
      simp only [g, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      abel
    rw [hsplit]
    calc ‖(NormedSpace.exp ((1 - u) • X) - 1) * (Y * NormedSpace.exp (u • X)) +
            Y * (NormedSpace.exp (u • X) - 1)‖
        ≤ ‖(NormedSpace.exp ((1 - u) • X) - 1) * (Y * NormedSpace.exp (u • X))‖ +
            ‖Y * (NormedSpace.exp (u • X) - 1)‖ := norm_add_le _ _
      _ ≤ ‖NormedSpace.exp ((1 - u) • X) - 1‖ * ‖Y * NormedSpace.exp (u • X)‖ +
            ‖Y‖ * ‖NormedSpace.exp (u • X) - 1‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ ≤ ‖(1 - u) • X‖ * ‖Y‖ + ‖Y‖ * ‖u • X‖ := by
          rw [frobenius_norm_mul_orth Y (exp_orthogonal_of_skewSymm h2)]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (norm_exp_sub_one_le_of_skewSymm h1) (norm_nonneg Y))
            (mul_le_mul_of_nonneg_left (norm_exp_sub_one_le_of_skewSymm h2) (norm_nonneg Y))
      _ = ‖X‖ * ‖Y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hu1, abs_of_nonneg hu0]
          ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by simp)

private theorem norm_mul_exYStar_le {m : ℕ} (M : Matrix (Fin m) (Fin 5) ℝ) :
    ‖M * exYStar‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc0 : (M * exYStar) i 0 = M i 0 := by
    simp [exYStar, Matrix.mul_apply, Matrix.single]
  have hc1 : (M * exYStar) i 1 = M i 1 := by
    simp [exYStar, Matrix.mul_apply, Matrix.single]
  rw [Fin.sum_univ_two, Fin.sum_univ_five, hc0, hc1]
  nlinarith [sq_nonneg (M i 2), sq_nonneg (M i 3), sq_nonneg (M i 4)]

private theorem norm_one_sub_proj_mul_le {Y M : Matrix (Fin 5) (Fin 2) ℝ} (hY : Yᵀ * Y = 1) :
    ‖(1 - Y * Yᵀ) * M‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  set P : Matrix (Fin 5) (Fin 5) ℝ := Y * Yᵀ
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP_idem : P * P = P := by
    calc (Y * Yᵀ) * (Y * Yᵀ) = Y * (Yᵀ * Y) * Yᵀ := by simp only [Matrix.mul_assoc]
      _ = Y * Yᵀ := by rw [hY, Matrix.mul_one]
  have horth : ⟪(1 - P) * M, P * M⟫ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
    have hzero : ((1 - P) * M)ᵀ * (P * M) = 0 := by
      calc ((1 - P) * M)ᵀ * (P * M)
          = Mᵀ * (1 - P)ᵀ * (P * M) := by rw [Matrix.transpose_mul]
        _ = Mᵀ * ((1 - P) * P) * M := by
            rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
            simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self, Matrix.mul_zero,
              Matrix.zero_mul]
    rw [hzero, Matrix.trace_zero]
  have hdecomp : M = (1 - P) * M + P * M := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
  have hpyth : ‖M‖ ^ 2 = ‖(1 - P) * M‖ ^ 2 + ‖P * M‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖P * M‖]

private theorem norm_curveVelocity_exCurve_eq (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (GrassmannModel 2 5) exCurve t‖ =
      ‖(1 - exY t * (exY t)ᵀ) * deriv exY t‖ := by
  have hmap := (tangentSpaceEquiv (exY t) (exY_orthonormal t)).norm_map
    (TauCeti.Manifold.curveVelocity (GrassmannModel 2 5) exCurve t)
  exact hmap.symm.trans ((HorizontalTangent.norm_eq_frobenius _).trans
    (congrArg norm (tangentSpaceEquiv_curveVelocity exY exY_orthonormal contDiff_exY_entry t)))

private theorem frobenius_smul_smul_eq_zero {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hAB : ⟪A, B⟫ = 0) (a b : ℝ) : ⟪a • A, b • B⟫ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul] at hAB ⊢
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc ∑ i : Fin m, ∑ j : Fin n, a * A i j * (b * B i j)
      = a * b * ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by rw [hAB, mul_zero]

private theorem norm_sq_exOmega_lincomb (a b c : ℝ) :
    ‖a • exOmega1 + b • exOmega2 + c • exOmega3‖ ^ 2 =
      (5 / 2 : ℝ) * a ^ 2 + 4 * b ^ 2 + (149 / 50 : ℝ) * c ^ 2 := by
  have h1_sq : ‖exOmega1‖ ^ 2 = 5 / 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_five, exOmega1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have h2_sq : ‖exOmega2‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_five, exOmega2, Matrix.add_apply, Matrix.sub_apply,
      Matrix.single, Fin.isValue]
    norm_num
  have h3_sq : ‖exOmega3‖ ^ 2 = 149 / 50 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_five, exOmega3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have h12 : ⟪exOmega1, exOmega2⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_five, exOmega1, exOmega2, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have h13 : ⟪exOmega1, exOmega3⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_five, exOmega1, exOmega3, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have h23 : ⟪exOmega2, exOmega3⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_five, exOmega2, exOmega3, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have h12' : ⟪a • exOmega1, b • exOmega2⟫ = 0 :=
    frobenius_smul_smul_eq_zero h12 a b
  have h12_3 : ⟪a • exOmega1 + b • exOmega2, c • exOmega3⟫ = 0 := by
    rw [inner_add_left, frobenius_smul_smul_eq_zero h13 a c,
      frobenius_smul_smul_eq_zero h23 b c, add_zero]
  rw [norm_add_sq_real, norm_add_sq_real, h12', h12_3, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
    sq_abs, sq_abs, sq_abs, h1_sq, h2_sq, h3_sq]
  ring

private theorem norm_sq_exProjOmega_lincomb (a b c : ℝ) :
    ‖(1 - exYStar * exYStarᵀ) * ((a • exOmega1 + b • exOmega2 + c • exOmega3) * exYStar)‖ ^ 2 =
      (5 / 4 : ℝ) * a ^ 2 + 2 * b ^ 2 + (149 / 100 : ℝ) * c ^ 2 := by
  let P : Matrix (Fin 5) (Fin 2) ℝ → Matrix (Fin 5) (Fin 2) ℝ :=
    fun X ↦ (1 - exYStar * exYStarᵀ) * X
  let Q1 : Matrix (Fin 5) (Fin 2) ℝ := P (exOmega1 * exYStar)
  let Q2 : Matrix (Fin 5) (Fin 2) ℝ := P (exOmega2 * exYStar)
  let Q3 : Matrix (Fin 5) (Fin 2) ℝ := P (exOmega3 * exYStar)
  have hlin : P ((a • exOmega1 + b • exOmega2 + c • exOmega3) * exYStar) =
      a • Q1 + b • Q2 + c • Q3 := by
    simp only [P, Q1, Q2, Q3, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]
  have hQ1_sq : ‖Q1‖ ^ 2 = 5 / 4 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q1, P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Fin.sum_univ_five,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, exYStar,
      exOmega1, Matrix.add_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have hQ2_sq : ‖Q2‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q2, P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Fin.sum_univ_five,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, exYStar,
      exOmega2, Matrix.add_apply, Matrix.single, Fin.isValue]
    norm_num
  have hQ3_sq : ‖Q3‖ ^ 2 = 149 / 100 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q3, P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Fin.sum_univ_five,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, exYStar,
      exOmega3, Matrix.add_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul, Fin.isValue]
    norm_num
  have hQ12 : ⟪Q1, Q2⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q1, Q2, P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Fin.sum_univ_five,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, exYStar,
      exOmega1, exOmega2, Matrix.add_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul,
      Fin.isValue]
    norm_num
  have hQ13 : ⟪Q1, Q3⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q1, Q3, P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Fin.sum_univ_five,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, exYStar,
      exOmega1, exOmega3, Matrix.add_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul,
      Fin.isValue]
    norm_num
  have hQ23 : ⟪Q2, Q3⟫ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Q2, Q3, P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Fin.sum_univ_five,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, exYStar,
      exOmega2, exOmega3, Matrix.add_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul,
      Fin.isValue]
    norm_num
  have h12' : ⟪a • Q1, b • Q2⟫ = 0 :=
    frobenius_smul_smul_eq_zero hQ12 a b
  have h12_3 : ⟪a • Q1 + b • Q2, c • Q3⟫ = 0 := by
    rw [inner_add_left, frobenius_smul_smul_eq_zero hQ13 a c,
      frobenius_smul_smul_eq_zero hQ23 b c, add_zero]
  change ‖P ((a • exOmega1 + b • exOmega2 + c • exOmega3) * exYStar)‖ ^ 2 = _
  rw [hlin, norm_add_sq_real, norm_add_sq_real, h12', h12_3, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
    sq_abs, sq_abs, sq_abs, hQ1_sq, hQ2_sq, hQ3_sq]
  ring

private theorem norm_curveVelocity_exCurve_one_third_lt :
    ‖TauCeti.Manifold.curveVelocity (GrassmannModel 2 5) exCurve (1 / 3)‖ < 17 / 10 := by
  rw [norm_curveVelocity_exCurve_eq, deriv_exY_eq]
  have hle1 : ‖(1 - exY (1 / 3) * (exY (1 / 3))ᵀ) *
      (TauCeti.expFDeriv ℝ (exOmega (1 / 3)) (exOmegaDeriv (1 / 3)) * exYStar)‖ ≤
      ‖exOmegaDeriv (1 / 3)‖ :=
    (norm_one_sub_proj_mul_le (exY_orthonormal (1 / 3))).trans <|
      (norm_mul_exYStar_le _).trans <|
        norm_expFDeriv_le_of_skewSymm (exOmega_skewSymm (1 / 3)) _
  have hcos : Real.cos (2 * Real.pi * (1 / 3)) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (3 * Real.pi * (1 / 3)) = 0 := by
    rw [show 3 * Real.pi * (1 / 3 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hd : exOmegaDeriv (1 / 3) = -(Real.pi / 4) • exOmega1 + (0 : ℝ) • exOmega2 +
      (3 / 20 : ℝ) • exOmega3 := by
    rw [exOmegaDeriv, hcos, hsin]
    simp only [mul_zero, zero_smul, sub_zero, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsq : ‖exOmegaDeriv (1 / 3)‖ ^ 2 = (5 / 32 : ℝ) * Real.pi ^ 2 + 1341 / 20000 := by
    rw [hd, norm_sq_exOmega_lincomb]
    ring
  have hpi4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have hsq_lt : ‖exOmegaDeriv (1 / 3)‖ ^ 2 < (17 / 10 : ℝ) ^ 2 := by linarith
  have hlt : ‖exOmegaDeriv (1 / 3)‖ < 17 / 10 := by
    nlinarith [norm_nonneg (exOmegaDeriv (1 / 3))]
  exact lt_of_le_of_lt hle1 hlt

private theorem norm_curveVelocity_exCurve_one_half_gt :
    17 / 10 < ‖TauCeti.Manifold.curveVelocity (GrassmannModel 2 5) exCurve (1 / 2)‖ := by
  rw [norm_curveVelocity_exCurve_eq, deriv_exY_eq]
  set Q := exQ (1 / 2)
  set D := TauCeti.expFDeriv ℝ (exOmega (1 / 2)) (exOmegaDeriv (1 / 2))
  set Ω' := exOmegaDeriv (1 / 2)
  have hQ : Qᵀ * Q = 1 := exQ_orthogonal (1 / 2)
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hQ'
  have hrot : Qᵀ * ((1 - exY (1 / 2) * (exY (1 / 2))ᵀ) * (D * exYStar)) =
      (1 - exYStar * exYStarᵀ) * ((Qᵀ * D) * exYStar) := by
    have hYYt : exY (1 / 2) * (exY (1 / 2))ᵀ = Q * (exYStar * exYStarᵀ) * Qᵀ := by
      simp only [exY, Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hYYt, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc Qᵀ * (Q * (exYStar * exYStarᵀ) * Qᵀ * (D * exYStar))
          = (Qᵀ * Q) * (exYStar * exYStarᵀ) * (Qᵀ * (D * exYStar)) := by
              simp only [Matrix.mul_assoc]
        _ = exYStar * exYStarᵀ * (Qᵀ * D * exYStar) := by
              rw [hQ, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
  have hnorm_rot :
      ‖(1 - exY (1 / 2) * (exY (1 / 2))ᵀ) * (D * exYStar)‖ =
        ‖(1 - exYStar * exYStarᵀ) * ((Qᵀ * D) * exYStar)‖ := by
    rw [← frobenius_norm_orth_mul hQt ((1 - exY (1 / 2) * (exY (1 / 2))ᵀ) * (D * exYStar)), hrot]
  rw [hnorm_rot]
  set L : Matrix (Fin 5) (Fin 2) ℝ := (1 - exYStar * exYStarᵀ) * (Ω' * exYStar)
  set R : Matrix (Fin 5) (Fin 2) ℝ := (1 - exYStar * exYStarᵀ) * ((Qᵀ * D - Ω') * exYStar)
  have hLR : (1 - exYStar * exYStarᵀ) * ((Qᵀ * D) * exYStar) = L + R := by
    simp only [L, R, ← Matrix.mul_add, ← Matrix.add_mul, add_sub_cancel]
  have hR_bound : ‖R‖ ≤ 2 * ‖exOmega (1 / 2)‖ * ‖Ω'‖ := by
    have h1 : ‖R‖ ≤ ‖Qᵀ * D - Ω'‖ :=
      (norm_one_sub_proj_mul_le exYStar_orthonormal).trans (norm_mul_exYStar_le _)
    have hsplit : Qᵀ * D - Ω' = Qᵀ * (D - Ω') + (Q - 1)ᵀ * Ω' := by
      rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
        Matrix.one_mul, sub_add_sub_cancel]
    have h2 : ‖Qᵀ * D - Ω'‖ ≤ 2 * ‖exOmega (1 / 2)‖ * ‖Ω'‖ := by
      rw [hsplit]
      calc ‖Qᵀ * (D - Ω') + (Q - 1)ᵀ * Ω'‖
          ≤ ‖Qᵀ * (D - Ω')‖ + ‖(Q - 1)ᵀ * Ω'‖ := norm_add_le _ _
        _ ≤ ‖D - Ω'‖ + ‖(Q - 1)ᵀ‖ * ‖Ω'‖ := by
            rw [frobenius_norm_orth_mul hQt]
            exact add_le_add le_rfl (Matrix.frobenius_norm_mul _ _)
        _ = ‖D - Ω'‖ + ‖Q - 1‖ * ‖Ω'‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ ‖exOmega (1 / 2)‖ * ‖Ω'‖ + ‖exOmega (1 / 2)‖ * ‖Ω'‖ :=
            add_le_add
              (norm_expFDeriv_sub_self_le_of_skewSymm (exOmega_skewSymm (1 / 2)) Ω')
              (mul_le_mul_of_nonneg_right
                (norm_exp_sub_one_le_of_skewSymm (exOmega_skewSymm (1 / 2))) (norm_nonneg Ω'))
        _ = 2 * ‖exOmega (1 / 2)‖ * ‖Ω'‖ := by ring
    exact h1.trans h2
  have hsin2 : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hcos2 : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hcos3 : Real.cos (3 * Real.pi * (1 / 2)) = 0 := by
    rw [show 3 * Real.pi * (1 / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi * (1 / 2)) = -1 := by
    rw [show 3 * Real.pi * (1 / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_pi]
  have hOm : exOmega (1 / 2) =
      (0 : ℝ) • exOmega1 + (0 : ℝ) • exOmega2 + (3 / 40 : ℝ) • exOmega3 := by
    rw [exOmega, hsin2, hcos3]
    simp only [mul_zero, zero_smul, add_zero]
    congr 1
    norm_num
  have hOm' : Ω' = -(Real.pi / 2) • exOmega1 + (3 * Real.pi / 5) • exOmega2 +
      (3 / 20 : ℝ) • exOmega3 := by
    dsimp only [Ω', exOmegaDeriv]
    rw [hcos2, hsin3]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hOm_norm : ‖exOmega (1 / 2)‖ < 7 / 50 := by
    have hsq : ‖exOmega (1 / 2)‖ ^ 2 = 2682 / 160000 := by
      rw [hOm, norm_sq_exOmega_lincomb]
      norm_num
    nlinarith [norm_nonneg (exOmega (1 / 2)), hsq]
  have hL_sq : ‖L‖ ^ 2 = (413 / 400 : ℝ) * Real.pi ^ 2 + 1341 / 40000 := by
    dsimp only [L]
    rw [hOm', norm_sq_exProjOmega_lincomb]
    ring
  have hOm'_sq : ‖Ω'‖ ^ 2 = 2 * ‖L‖ ^ 2 := by
    rw [hL_sq, hOm', norm_sq_exOmega_lincomb]
    ring
  have hL_gt : 3 < ‖L‖ := by
    have hpi9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [norm_nonneg L, hL_sq, hpi9]
  have hOm'_lt : ‖Ω'‖ < (3 / 2 : ℝ) * ‖L‖ := by
    have hsq_lt : ‖Ω'‖ ^ 2 < ((3 / 2 : ℝ) * ‖L‖) ^ 2 := by nlinarith [hOm'_sq, hL_gt]
    nlinarith [norm_nonneg Ω', norm_nonneg L, hsq_lt]
  have htri : ‖L‖ - ‖R‖ ≤ ‖L + R‖ := by
    have h := norm_sub_le (L + R) R
    rw [add_sub_cancel_right] at h
    linarith
  rw [hLR]
  have hR_lt : ‖R‖ < (21 / 50 : ℝ) * ‖L‖ := by
    have h1 : 2 * ‖exOmega (1 / 2)‖ * ‖Ω'‖ < 2 * (7 / 50 : ℝ) * ((3 / 2 : ℝ) * ‖L‖) := by
      have hpos : 0 < ‖L‖ := by linarith
      nlinarith [norm_nonneg (exOmega (1 / 2)), norm_nonneg Ω', hOm_norm, hOm'_lt, hpos]
    linarith [hR_bound]
  linarith [hL_gt, hR_lt, htri]

/-- The smooth test curve `exCurve` on $\mathrm{Gr}(2, 5)$ is **not** a Riemannian geodesic, as
its speed $\|\dot{\gamma}(t)\|$ varies strictly between $t = 1/3$ and $t = 1/2$. -/
theorem exCurve_not_geodesic :
    ¬ TauCeti.Manifold.IsGeodesicCurveOn (GrassmannModel 2 5) exCurve Set.univ := by
  intro hgeo
  have hconst : ‖TauCeti.Manifold.curveVelocity (GrassmannModel 2 5) exCurve (1 / 3)‖ =
      ‖TauCeti.Manifold.curveVelocity (GrassmannModel 2 5) exCurve (1 / 2)‖ := by
    simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using
      TauCeti.Manifold.IsGeodesicCurveOn.norm_curveVelocityWithin_eq hgeo isPreconnected_univ
        (Set.mem_univ (1 / 3)) (Set.mem_univ (1 / 2))
  linarith [norm_curveVelocity_exCurve_one_third_lt, norm_curveVelocity_exCurve_one_half_gt]

/-! ### 5. Uniform Coarse Grid, Refined Test Points, and Stencil Indexing (Section 8) -/

/-- Uniform coarse grid node $t_i = i / N$ on $[0, 1]$. -/
@[expose] def gridNode (N i : ℕ) : ℝ :=
  (i : ℝ) / (N : ℝ)

theorem gridNode_def (N i : ℕ) : gridNode N i = (i : ℝ) / (N : ℝ) :=
  rfl

/-- Refined test node $t_{i,\ell} = t_i + \ell / (N K)$ on the coarse interval $[t_i, t_{i+1}]$. -/
@[expose] def subgridNode (N K i l : ℕ) : ℝ :=
  gridNode N i + (l : ℝ) / ((N * K : ℕ) : ℝ)

theorem subgridNode_def (N K i l : ℕ) :
    subgridNode N K i l = gridNode N i + (l : ℝ) / ((N * K : ℕ) : ℝ) :=
  rfl

/-- At $\ell = 0$, the subgrid node coincides with the left coarse endpoint $t_i$. -/
@[simp]
theorem subgridNode_zero (N K i : ℕ) : subgridNode N K i 0 = gridNode N i := by
  simp [subgridNode]

/-- At $\ell = K$ (for $K > 0$), the subgrid node coincides with the right coarse endpoint
$t_{i+1}$. -/
theorem subgridNode_self {N K : ℕ} (hK : 0 < K) (i : ℕ) :
    subgridNode N K i K = gridNode N (i + 1) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  by_cases hN : N = 0
  · subst hN; simp [subgridNode, gridNode]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [subgridNode, gridNode, gridNode, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

/-- Forward / right-boundary stencil starting index: uses the forward stencil
$\{i, \ldots, i + n\}$ when $i + n \le N$, and shifts to the right-boundary stencil
$\{N - n, \ldots, N\}$ near the right endpoint. -/
@[expose] def stencilStart (N n i : ℕ) : ℕ :=
  if i + n ≤ N then i else N - n

theorem stencilStart_def (N n i : ℕ) :
    stencilStart N n i = if i + n ≤ N then i else N - n :=
  rfl

/-- Forward-stencil regime: when $i + n \le N$, the stencil starts at $i$. -/
theorem stencilStart_of_add_le {N n i : ℕ} (h : i + n ≤ N) :
    stencilStart N n i = i :=
  ite_eq_left_iff.2 fun h' ↦ (h' h).elim

/-- Boundary-stencil regime: when $N < i + n$, the stencil starts at $N - n$. -/
theorem stencilStart_of_lt_add {N n i : ℕ} (h : N < i + n) :
    stencilStart N n i = N - n :=
  ite_eq_right_iff.2 fun h' ↦ ((not_le.2 h) h').elim

/-- Whenever the stencil order satisfies $n \le N$, the selected stencil
$\{\mathrm{stencilStart}\ N\ n\ i, \ldots, \mathrm{stencilStart}\ N\ n\ i + n\}$ stays within
$\{0, \ldots, N\}$. -/
theorem stencilStart_add_le {N n i : ℕ} (hn : n ≤ N) :
    stencilStart N n i + n ≤ N := by
  rw [stencilStart]
  split_ifs with h
  · exact h
  · omega

/-- For every coarse subinterval $[t_i, t_{i+1}]$ ($i < N$) and every positive order
$1 \le n \le N$, the selected stencil brackets $[i, i + 1]$ (`s ≤ i` and `i + 1 ≤ s + n`). -/
theorem stencilStart_brackets_interval {N n i : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hi : i < N) :
    stencilStart N n i ≤ i ∧ i + 1 ≤ stencilStart N n i + n := by
  rw [stencilStart]
  split_ifs with h <;> omega

end Papers.arxiv_2606_16463
