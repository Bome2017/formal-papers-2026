module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Püschel, "Metric-Free Riemannian
   Optimization", arXiv:2606.09465v2, https://arxiv.org/abs/2606.09465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Dirichlet2DSpectral
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import PaperLib.Optimization.FirstOrder.RiemannianRetraction
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Sphere Eigenvalue Model Problem and Metric-Free Curvature Check

Formalization of Section 6.1 of Jonas Püschel, *Metric-Free Riemannian Optimization*
(`arXiv:2606.09465v2`), under standard Lean axioms: 1D/2D discrete Dirichlet Laplacians (reusing
`Matrix.poissonTridiag`, `Matrix.laplacian2D`, and `NumericalAnalysis.dirichletLaplacian2DMatrix`)
and smallest-eigenvalue decay, the Rayleigh minimization problem on $S^d$, Euclidean and `M`-metric
Riemannian gradients (`TauCeti.WithMetric`), classical vs. metric-free curvature checks, and an
`S^1` counterexample for the missing right-hand absolute value in the printed checks.

## Main declarations

* `Papers.arxiv_2606_09465.laplacian2D_one_eq_kroneckerSum`, `laplacian2DMatrix`,
  `modelLaplacian`: reuse of `Matrix.poissonTridiag` and `Matrix.laplacian2D` at unit spacing,
  positive definiteness, exact smallest eigenvalue (`laplacian2D_one_minEigenvalue_eq`),
  $O(1 / (m + 2)^2)$ upper bound (`laplacian2D_one_minEigenvalue_le`), and decay to `0`
  (`tendsto_modelLaplacian_minEigenvalue`).
* `Papers.arxiv_2606_09465.sphereEnergy`, `sphereEucGrad`, `sphereMGrad`, `sphereMetricM`:
  Rayleigh energy, critical-point and smallest-eigenvalue minimizer theorems
  (`sphereEucGrad_eq_zero_iff`, `mvfderiv_sphereEnergy_eq_zero_iff`,
  `half_minEigenvalue_le_sphereEnergy`, `sphereEnergy_eq_half_minEigenvalue_iff`,
  `isMinOn_sphereEnergy_iff_sphereEnergy_eq`, `isMinOn_sphereEnergy_iff`,
  `exists_isMinOn_sphereEnergy`), and `WithMetric` gradient
  (`mvfderiv_coe_mgradient_withMetric_sphereEnergy`).
* `Papers.arxiv_2606_09465.sphereProjRetraction`, `curvCheckClassicalPrinted`,
  `curvCheckMetricFreePrinted`, `curvCheckClassicalStrong`, `curvCheckMetricFreeStrong`: radial
  projection retraction, curvature checks, equivalence, and 1D derivative form
  (`curvCheckMetricFreeStrong_diffTransport_iff`).

## Source correspondence

Source: `arXiv:2606.09465v2`, Section 6.1.
* 1D/2D Laplace matrices and `λ_min → 0`: `Matrix.poissonTridiag`,
  `Matrix.laplacian2D`, `laplacian2D_one_eq_kroneckerSum`, `laplacian2DMatrix`,
  `laplacian2D_one_minEigenvalue_le`, `modelLaplacian`, `tendsto_modelLaplacian_minEigenvalue`.
* Sphere Rayleigh minimization (Equation (33)): `sphereEnergy`,
  `half_minEigenvalue_le_sphereEnergy`, `isMinOn_sphereEnergy_iff`, `exists_isMinOn_sphereEnergy`.
* Euclidean and `M`-metric gradients (Equations (34)–(35)): `sphereEucGrad`,
  `sphereEucGrad_eq_zero_iff`, `mvfderiv_sphereEnergy`, `mvfderiv_sphereEnergy_eq_zero_iff`,
  `sphereMGrad`, `sphereMetricM`, `mvfderiv_coe_mgradient_withMetric_sphereEnergy`.
* Curvature checks (Algorithms 3 and 4): `sphereProjRetraction`, `curvCheckClassicalPrinted`,
  `curvCheckMetricFreePrinted`, `curvCheckClassicalStrong`, `curvCheckMetricFreeStrong`,
  `curvCheckClassicalPrinted_iff_curvCheckMetricFreePrinted`,
  `curvCheckClassicalStrong_iff_curvCheckMetricFreeStrong`,
  `curvCheckMetricFreeStrong_diffTransport_iff`. The return conditions of Algorithms 3 and 4 omit
  the right-hand absolute-value bars (`≤ c₂ d^T M g` and `≤ c₂ d^T r` instead of `≤ c₂ |...|`,
  and Algorithm 3 also prints `\hat x M^{-1} \hat x` for `\hat x^T M^{-1} \hat x`); for any
  descent direction and `c₂ > 0` neither printed check can hold
  (`not_curvCheckMetricFreePrinted_of_descent`, `not_curvCheckClassicalPrinted_of_descent`,
  `sphere_printed_curvature_erratum_witness`), while both repaired strong-curvature checks succeed
  and are equivalent (`curvCheckClassicalStrong_iff_curvCheckMetricFreeStrong`).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_09465
open Bundle Matrix Metric TopologicalSpace
open scoped ContDiff Manifold MatrixOrder RealInnerProductSpace

local instance instFactFinrankEuclideanSpaceSucc (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact n

/-- Ambient Euclidean space $\mathbb{R}^{d + 1}$ hosting the unit sphere $S^d$. -/
abbrev SphereEuc (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
/-- The unit sphere $S^d \subset \mathbb{R}^{d + 1}$. -/
abbrev UnitSphere (d : ℕ) := sphere (0 : SphereEuc d) 1
/-- Real `(d + 1) × (d + 1)` square matrix on the ambient space of $S^d$. -/
abbrev SphereMat (d : ℕ) := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
/-- Pushforward along the inclusion $\iota : S^d \hookrightarrow \mathbb{R}^{d + 1}$. -/
abbrev spherePush {d : ℕ} (x : UnitSphere d) : TangentSpace (𝓡 d) x →L[ℝ] SphereEuc d :=
  mvfderiv (𝓡 d) ((↑) : UnitSphere d → SphereEuc d) x

section DiscreteLaplacian
/-- `Matrix.laplacian2D m 1` coincides with the Kronecker sum $L \otimes I_m + I_m \otimes L$ for
the 1D discrete Dirichlet Laplacian $L = \mathrm{Matrix.poissonTridiag}\;m$. -/
theorem laplacian2D_one_eq_kroneckerSum (m : ℕ) :
    Matrix.laplacian2D m 1 =
      Matrix.kroneckerSum (Matrix.poissonTridiag m) (Matrix.poissonTridiag m) := by
  rw [Matrix.laplacian2D_def, one_pow, inv_one, one_smul, Matrix.kroneckerSum_def]

/-- `Matrix.laplacian2D m 1` coincides with `NumericalAnalysis.dirichletLaplacian2DMatrix` at unit
grid spacing. -/
theorem laplacian2D_one_eq_dirichletLaplacian2DMatrix (m : ℕ) :
    Matrix.laplacian2D m 1 = NumericalAnalysis.dirichletLaplacian2DMatrix m m 1 1 := by
  rw [laplacian2D_one_eq_kroneckerSum, NumericalAnalysis.dirichletLaplacian2DMatrix_def,
    show Matrix.dirichletLaplacian1D m 1 = Matrix.poissonTridiag m by
      rw [Matrix.dirichletLaplacian1D_def]; norm_num]

/-- The flattened `m^2 × m^2` 2D discrete Dirichlet Laplacian matrix reindexed from
`Matrix.laplacian2D m 1`. -/
def laplacian2DMatrix (m : ℕ) : Matrix (Fin (m * m)) (Fin (m * m)) ℝ :=
  (Matrix.laplacian2D m 1).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
/-- Definitional expansion of `laplacian2DMatrix`. -/
theorem laplacian2DMatrix_def (m : ℕ) : laplacian2DMatrix m =
    (Matrix.laplacian2D m 1).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [laplacian2DMatrix]
/-- `laplacian2DMatrix m` is symmetric. -/
theorem laplacian2DMatrix_isSymm (m : ℕ) : (laplacian2DMatrix m).IsSymm := by
  ext i j; simp only [laplacian2DMatrix_def, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact (Matrix.isSymm_laplacian2D m 1).apply _ _
/-- `laplacian2DMatrix m` is positive definite for every `m : ℕ`. -/
theorem laplacian2DMatrix_posDef (m : ℕ) : (laplacian2DMatrix m).PosDef :=
  (Matrix.posDef_laplacian2D m one_ne_zero).submatrix finProdFinEquiv.symm.injective

private lemma minEigenvalue_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] {B : Matrix α α ℝ} (hB : B.IsSymm) (e : β ≃ α)
    (hBe : (B.submatrix e e).IsSymm) : hBe.minEigenvalue = hB.minEigenvalue := by
  classical
  have hq : ∀ u : β → ℝ,
      dotProduct u ((B.submatrix e e) *ᵥ u) = dotProduct (u ∘ e.symm) (B *ᵥ (u ∘ e.symm)) :=
    fun u ↦ by simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]; rw [← e.sum_comp]
               refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← e.sum_comp]; simp
  refine le_antisymm (hB.le_minEigenvalue_of_forall_dotProduct_le fun w ↦ ?_)
    (hBe.le_minEigenvalue_of_forall_dotProduct_le fun u ↦ ?_)
  · have hdot : dotProduct (w ∘ e) (w ∘ e) = dotProduct w w := by
      simpa [dotProduct] using e.sum_comp fun p ↦ w p * w p
    have hle := hBe.minEigenvalue_mul_dotProduct_le (w ∘ e)
    rwa [hdot, hq, show (w ∘ e) ∘ e.symm = w from funext fun _ ↦ by simp] at hle
  · have hdot : dotProduct (u ∘ e.symm) (u ∘ e.symm) = dotProduct u u := by
      simpa [dotProduct] using e.symm.sum_comp fun p ↦ u p * u p
    have hle := hB.minEigenvalue_mul_dotProduct_le (u ∘ e.symm); rw [hdot, ← hq] at hle; exact hle

/-- Exact smallest eigenvalue of `Matrix.laplacian2D (m + 1) 1`. -/
theorem laplacian2D_one_minEigenvalue_eq (m : ℕ) :
    (Matrix.isSymm_laplacian2D (m + 1) 1).minEigenvalue =
      8 * Real.sin (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ^ 2 := by
  have heq := laplacian2D_one_eq_dirichletLaplacian2DMatrix (m + 1)
  have hcongr : ∀ (A B : Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ)
      (hA : A.IsSymm) (hB : B.IsSymm), A = B → hA.minEigenvalue = hB.minEigenvalue := by
    rintro A _ hA hB rfl; rfl
  rw [hcongr _ _ _ (NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix (m + 1) (m + 1) 1 1) heq,
    NumericalAnalysis.minEigenvalue_dirichletLaplacian2DMatrix (m + 1) (m + 1)
      (Nat.succ_pos m) (Nat.succ_pos m) 1 1,
    NumericalAnalysis.dirichletLaplacian2DEig_eq]
  norm_num; ring

/-- `laplacian2DMatrix (m + 1)` and `Matrix.laplacian2D (m + 1) 1` have the same smallest
eigenvalue. -/
theorem laplacian2DMatrix_minEigenvalue_eq (m : ℕ) :
    (laplacian2DMatrix_isSymm (m + 1)).minEigenvalue =
      (Matrix.isSymm_laplacian2D (m + 1) 1).minEigenvalue := by
  simpa only [← laplacian2DMatrix_def] using minEigenvalue_submatrix_equiv
    (Matrix.isSymm_laplacian2D (m + 1) 1) finProdFinEquiv.symm
    (by simpa only [← laplacian2DMatrix_def] using laplacian2DMatrix_isSymm (m + 1))

/-- The smallest eigenvalue of `Matrix.laplacian2D (m + 1) 1` is strictly positive. -/
theorem laplacian2D_one_minEigenvalue_pos (m : ℕ) :
    0 < (Matrix.isSymm_laplacian2D (m + 1) 1).minEigenvalue :=
  (Matrix.posDef_laplacian2D (m + 1) one_ne_zero).isSymm_minEigenvalue_pos

/-- $O(1 / (m + 2)^2)$ upper bound on the smallest eigenvalue of `Matrix.laplacian2D (m + 1) 1`. -/
theorem laplacian2D_one_minEigenvalue_le (m : ℕ) :
    (Matrix.isSymm_laplacian2D (m + 1) 1).minEigenvalue ≤ 2 * Real.pi ^ 2 / ((m : ℝ) + 2) ^ 2 := by
  rw [laplacian2D_one_minEigenvalue_eq]
  have hθ_nn : 0 ≤ Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := by positivity
  have hsin : Real.sin (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ≤
      Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := Real.sin_le hθ_nn
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (div_le_self Real.pi_nonneg (by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; norm_num; linarith))
  have hsq : Real.sin (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ^ 2 ≤
      (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ^ 2 := sq_le_sq' (by linarith) hsin
  calc 8 * Real.sin (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ^ 2
      ≤ 8 * (Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))) ^ 2 := by linarith
    _ = 2 * Real.pi ^ 2 / ((m : ℝ) + 2) ^ 2 := by push_cast; field_simp; ring

/-- The smallest eigenvalue of `Matrix.laplacian2D (m + 1) 1` tends to `0` as `m → ∞`. -/
theorem tendsto_laplacian2D_one_minEigenvalue : Filter.Tendsto
    (fun m : ℕ ↦ (Matrix.isSymm_laplacian2D (m + 1) 1).minEigenvalue) Filter.atTop (nhds 0) :=
  squeeze_zero (fun m ↦ (laplacian2D_one_minEigenvalue_pos m).le) laplacian2D_one_minEigenvalue_le
    (tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)))

/-- The smallest eigenvalue of `laplacian2DMatrix (m + 1)` tends to `0` as `m → ∞`. -/
theorem tendsto_laplacian2DMatrix_minEigenvalue : Filter.Tendsto
    (fun m : ℕ ↦ (laplacian2DMatrix_isSymm (m + 1)).minEigenvalue) Filter.atTop (nhds 0) := by
  simpa only [laplacian2DMatrix_minEigenvalue_eq] using tendsto_laplacian2D_one_minEigenvalue
end DiscreteLaplacian

section SphereOptimization
variable {d : ℕ}
/-- The Rayleigh energy functional $E(x) = \frac{1}{2} x^T A x$ on the unit sphere $S^d$. -/
def sphereEnergy (A : SphereMat d) (x : UnitSphere d) : ℝ :=
  (1 / 2 : ℝ) * ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫
/-- Definitional expansion of `sphereEnergy`. -/
theorem sphereEnergy_def (A : SphereMat d) : sphereEnergy A = fun x : UnitSphere d ↦
    (1 / 2 : ℝ) * ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫ :=
  funext fun _ ↦ by rw [sphereEnergy]
/-- Evaluation of `sphereEnergy`. -/
@[simp, grind =] theorem sphereEnergy_apply (A : SphereMat d) (x : UnitSphere d) :
    sphereEnergy A x = (1 / 2 : ℝ) * ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫ := by
  rw [sphereEnergy]
/-- `sphereEnergy A` is analytic on the unit sphere. -/
theorem contMDiff_sphereEnergy (A : SphereMat d) : ContMDiff (𝓡 d) 𝓘(ℝ) ω (sphereEnergy A) := by
  let q : SphereEuc d → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫
  have hcomp : sphereEnergy A = q ∘ ((↑) : UnitSphere d → SphereEuc d) :=
    funext fun _ ↦ by simp [q]
  rw [hcomp]; exact (contDiff_const.mul
    (contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff)).contMDiff.comp
    (contMDiff_coe_sphere (n := d))
/-- `sphereEnergy A` is manifold differentiable on the unit sphere. -/
theorem mdifferentiable_sphereEnergy (A : SphereMat d) :
    MDifferentiable (𝓡 d) 𝓘(ℝ) (sphereEnergy A) :=
  (contMDiff_sphereEnergy A).mdifferentiable (by simp)

/-- The Euclidean Riemannian gradient $\mathrm{grad}_2 E(x) = A x - (x^T A x) x$. -/
def sphereEucGrad (A : SphereMat d) (x : UnitSphere d) : SphereEuc d :=
  A.toEuclideanLin (x : SphereEuc d) -
    ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫ • (x : SphereEuc d)
/-- Definitional expansion of `sphereEucGrad`. -/
theorem sphereEucGrad_def (A : SphereMat d) : sphereEucGrad A = fun x : UnitSphere d ↦
    A.toEuclideanLin (x : SphereEuc d) -
      ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫ • (x : SphereEuc d) :=
  funext fun _ ↦ by rw [sphereEucGrad]
/-- Evaluation of `sphereEucGrad`. -/
@[simp, grind =] theorem sphereEucGrad_apply (A : SphereMat d) (x : UnitSphere d) :
    sphereEucGrad A x = A.toEuclideanLin (x : SphereEuc d) -
      ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫ • (x : SphereEuc d) := by
  rw [sphereEucGrad]
/-- `sphereEucGrad A x` is orthogonal to `x`. -/
theorem inner_coe_sphereEucGrad (A : SphereMat d) (x : UnitSphere d) :
    ⟪(x : SphereEuc d), sphereEucGrad A x⟫ = 0 := by
  rw [sphereEucGrad_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self]
/-- `sphereEucGrad A x` lies in `(ℝ ∙ x)ᗮ`. -/
theorem sphereEucGrad_mem_orthogonal (A : SphereMat d) (x : UnitSphere d) :
    sphereEucGrad A x ∈ (ℝ ∙ (x : SphereEuc d))ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_coe_sphereEucGrad A x)
/-- `sphereEucGrad A x = 0` iff `x` is an eigenvector of `A` with eigenvalue `⟪x, A x⟫`. -/
theorem sphereEucGrad_eq_zero_iff (A : SphereMat d) (x : UnitSphere d) :
    sphereEucGrad A x = 0 ↔ A.toEuclideanLin (x : SphereEuc d) =
      ⟪(x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d)⟫ • (x : SphereEuc d) := by
  rw [sphereEucGrad_apply, sub_eq_zero]

/-- Differential of `sphereEnergy A` in terms of `sphereEucGrad A x` for symmetric `A`. -/
theorem mvfderiv_sphereEnergy {A : SphereMat d} (hA : A.IsSymm) (x : UnitSphere d)
    (v : TangentSpace (𝓡 d) x) :
    mvfderiv (𝓡 d) (sphereEnergy A) x v = ⟪sphereEucGrad A x, spherePush x v⟫ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let q : SphereEuc d → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, A.toEuclideanLin y⟫
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hEq : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ
      ((x : SphereEuc d), A.toEuclideanLin (x : SphereEuc d))).comp
      ((ContinuousLinearMap.id ℝ (SphereEuc d)).prod L)) =
      innerSL ℝ (A.toEuclideanLin (x : SphereEuc d)) := by
    ext w; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, smul_eq_mul, innerSL_apply_apply]
    change (1 / 2 : ℝ) * (⟪(x : SphereEuc d), A.toEuclideanLin w⟫ +
      ⟪w, A.toEuclideanLin (x : SphereEuc d)⟫) = ⟪A.toEuclideanLin (x : SphereEuc d), w⟫
    rw [← hSym (x : SphereEuc d) w, real_inner_comm w]; ring
  have hqDeriv : HasFDerivAt q (innerSL ℝ (A.toEuclideanLin (x : SphereEuc d)))
      (x : SphereEuc d) := by
    rw [← hEq]; exact ((hasFDerivAt_id (x : SphereEuc d)).inner ℝ L.hasFDerivAt).const_mul _
  have hcomp : sphereEnergy A = q ∘ ((↑) : UnitSphere d → SphereEuc d) :=
    funext fun _ ↦ by simp [q]
  have hcoe := (contMDiff_coe_sphere (n := d) (m := 1) x).mdifferentiableAt one_ne_zero
  have hval : mvfderiv (𝓡 d) (sphereEnergy A) x v =
      innerSL ℝ (A.toEuclideanLin (x : SphereEuc d)) (spherePush x v) := by
    rw [hcomp, mvfderiv_apply_eq_mfderiv_apply,
      (hqDeriv.hasMFDerivAt.comp x hcoe.hasMFDerivAt).mfderiv]; rfl
  rw [hval, innerSL_apply_apply, sphereEucGrad_apply, inner_sub_left, real_inner_smul_left,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x v, mul_zero, sub_zero]

/-- Critical points of `sphereEnergy A` on `S^d` satisfy `sphereEucGrad A x = 0`. -/
theorem mvfderiv_sphereEnergy_eq_zero_iff {A : SphereMat d} (hA : A.IsSymm) (x : UnitSphere d) :
    mvfderiv (𝓡 d) (sphereEnergy A) x = 0 ↔ sphereEucGrad A x = 0 := by
  refine ⟨fun hd ↦ ?_, fun hg ↦ ?_⟩
  · have hmem := sphereEucGrad_mem_orthogonal A x
    rw [← range_mvfderiv_subtypeVal (n := d) x] at hmem; obtain ⟨v, hv⟩ := hmem
    change spherePush x v = sphereEucGrad A x at hv
    have h0 : mvfderiv (𝓡 d) (sphereEnergy A) x v = 0 := by rw [hd]; rfl
    rwa [mvfderiv_sphereEnergy hA x v, hv, inner_self_eq_zero] at h0
  · ext v; rw [zero_apply, mvfderiv_sphereEnergy hA x v, hg, inner_zero_left]
private lemma minEigenvalue_mul_inner_self_le {A : SphereMat d} (hA : A.IsSymm)
    (y : SphereEuc d) : hA.minEigenvalue * ⟪y, y⟫ ≤ ⟪y, A.toEuclideanLin y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
  exact hA.minEigenvalue_mul_dotProduct_le y.ofLp
private lemma exists_sphere_eigenvector_minEigenvalue {A : SphereMat d} (hA : A.IsSymm) :
    ∃ x : UnitSphere d,
      A.toEuclideanLin (x : SphereEuc d) = hA.minEigenvalue • (x : SphereEuc d) := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  let y : SphereEuc d := WithLp.toLp 2 v
  have hsq : ‖y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial, hv1]
  refine ⟨⟨y, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg y])⟩, ?_⟩
  ext i; simp [y, Matrix.toLpLin_apply, heig]
/-- Rayleigh quotient lower bound: `(1 / 2) * λ_min(A) ≤ sphereEnergy A x` for symmetric `A`. -/
theorem half_minEigenvalue_le_sphereEnergy {A : SphereMat d} (hA : A.IsSymm) (x : UnitSphere d) :
    (1 / 2 : ℝ) * hA.minEigenvalue ≤ sphereEnergy A x := by
  have h := minEigenvalue_mul_inner_self_le hA (x : SphereEuc d)
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one] at h
  rw [sphereEnergy_apply]; linarith
/-- `sphereEnergy A x = (1 / 2) * λ_min(A)` iff `x ∈ S^d` is a `λ_min(A)`-eigenvector of `A`. -/
theorem sphereEnergy_eq_half_minEigenvalue_iff {A : SphereMat d} (hA : A.IsSymm)
    (x : UnitSphere d) : sphereEnergy A x = (1 / 2 : ℝ) * hA.minEigenvalue ↔
      A.toEuclideanLin (x : SphereEuc d) = hA.minEigenvalue • (x : SphereEuc d) := by
  refine ⟨fun hx ↦ ?_, fun heig ↦ ?_⟩
  · let y : SphereEuc d := (x : SphereEuc d)
    let L : SphereEuc d →ₗ[ℝ] SphereEuc d := A.toEuclideanLin - hA.minEigenvalue • LinearMap.id
    have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
    have hLsym : ∀ u w : SphereEuc d, ⟪L u, w⟫ = ⟪u, L w⟫ := fun u w ↦ by
      simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hSym u w]
    have hLnonneg : ∀ u : SphereEuc d, 0 ≤ ⟪u, L u⟫ := fun u ↦ by
      simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_right, real_inner_smul_right, sub_nonneg]
      exact minEigenvalue_mul_inner_self_le hA u
    have hy0 : ⟪y, L y⟫ = 0 := by
      rw [sphereEnergy_apply] at hx
      simp only [L, y, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x, one_pow, mul_one]; linarith
    let z : SphereEuc d := L y; let a : ℝ := ⟪z, z⟫; let b : ℝ := ⟪z, L z⟫
    have hu : 0 ≤ ⟪(b + 1) • y - a • z, L ((b + 1) • y - a • z)⟫ := hLnonneg _
    have hexp : ⟪(b + 1) • y - a • z, L ((b + 1) • y - a • z)⟫ = -a ^ 2 * (b + 2) := by
      have hyz : ⟪y, L z⟫ = a := (hLsym y z).symm
      have hzy : ⟪z, L y⟫ = a := rfl
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hy0, hyz, hzy]
      change (b + 1) * ((b + 1) * 0) - (b + 1) * (a * a) -
        (a * ((b + 1) * a) - a * (a * b)) = -a ^ 2 * (b + 2); ring
    have ha2 : a ^ 2 ≤ 0 := by nlinarith [hu, hexp, hLnonneg z, sq_nonneg a]
    exact sub_eq_zero.mp
      (inner_self_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))))
  · rw [sphereEnergy_apply, heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x, one_pow, mul_one]
/-- Global minimizers of `sphereEnergy A` on `S^d` attain `(1 / 2) * λ_min(A)`. -/
theorem isMinOn_sphereEnergy_iff_sphereEnergy_eq {A : SphereMat d} (hA : A.IsSymm)
    (x : UnitSphere d) : IsMinOn (sphereEnergy A) Set.univ x ↔
      sphereEnergy A x = (1 / 2 : ℝ) * hA.minEigenvalue := by
  refine ⟨fun hmin ↦ ?_, fun hx y _ ↦ hx.symm ▸ half_minEigenvalue_le_sphereEnergy hA y⟩
  obtain ⟨x₀, hx₀⟩ := exists_sphere_eigenvector_minEigenvalue hA
  exact le_antisymm (((sphereEnergy_eq_half_minEigenvalue_iff hA x₀).mpr hx₀) ▸
    hmin (Set.mem_univ x₀)) (half_minEigenvalue_le_sphereEnergy hA x)
/-- `x ∈ S^d` globally minimizes `sphereEnergy A` iff `x` is a `λ_min(A)`-eigenvector of `A`. -/
theorem isMinOn_sphereEnergy_iff {A : SphereMat d} (hA : A.IsSymm) (x : UnitSphere d) :
    IsMinOn (sphereEnergy A) Set.univ x ↔
      A.toEuclideanLin (x : SphereEuc d) = hA.minEigenvalue • (x : SphereEuc d) :=
  (isMinOn_sphereEnergy_iff_sphereEnergy_eq hA x).trans
    (sphereEnergy_eq_half_minEigenvalue_iff hA x)
/-- `sphereEnergy A` attains its global minimum on `S^d` at a unit `λ_min(A)`-eigenvector. -/
theorem exists_isMinOn_sphereEnergy {A : SphereMat d} (hA : A.IsSymm) :
    ∃ x : UnitSphere d, IsMinOn (sphereEnergy A) Set.univ x ∧
      A.toEuclideanLin (x : SphereEuc d) = hA.minEigenvalue • (x : SphereEuc d) := by
  obtain ⟨x, hx⟩ := exists_sphere_eigenvector_minEigenvalue hA
  exact ⟨x, (isMinOn_sphereEnergy_iff hA x).mpr hx, hx⟩

/-- Under the round metric, the Euclidean pushforward of `mgradient` of `sphereEnergy A` is
`sphereEucGrad A x`. -/
theorem mvfderiv_coe_mgradient_sphereEnergy {A : SphereMat d} (hA : A.IsSymm) (x : UnitSphere d) :
    spherePush x (TauCeti.Manifold.mgradient (𝓡 d) (sphereEnergy A) x) = sphereEucGrad A x := by
  let u : TangentSpace (𝓡 d) x :=
    (TauCeti.sphereTangentEquiv x).symm ⟨sphereEucGrad A x, sphereEucGrad_mem_orthogonal A x⟩
  have hu : spherePush x u = sphereEucGrad A x := by
    rw [spherePush, mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [(TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ by
    rw [TauCeti.inner_tangentSpace_sphere, hu, mvfderiv_sphereEnergy hA x v]).symm, hu]

/-- The `M`-metric Riemannian gradient of `sphereEnergy A` on the sphere. -/
def sphereMGrad (A M : SphereMat d) (x : UnitSphere d) : SphereEuc d :=
  let r := sphereEucGrad A x
  M⁻¹.toEuclideanLin r - (⟪(x : SphereEuc d), M⁻¹.toEuclideanLin r⟫ /
    ⟪(x : SphereEuc d), M⁻¹.toEuclideanLin (x : SphereEuc d)⟫) •
    M⁻¹.toEuclideanLin (x : SphereEuc d)
/-- Definitional expansion of `sphereMGrad`. -/
theorem sphereMGrad_def (A M : SphereMat d) : sphereMGrad A M = fun x : UnitSphere d ↦
    let r := sphereEucGrad A x
    M⁻¹.toEuclideanLin r - (⟪(x : SphereEuc d), M⁻¹.toEuclideanLin r⟫ /
      ⟪(x : SphereEuc d), M⁻¹.toEuclideanLin (x : SphereEuc d)⟫) •
      M⁻¹.toEuclideanLin (x : SphereEuc d) := funext fun _ ↦ by rw [sphereMGrad]
/-- Evaluation of `sphereMGrad`. -/
@[simp, grind =] theorem sphereMGrad_apply (A M : SphereMat d) (x : UnitSphere d) :
    sphereMGrad A M x = M⁻¹.toEuclideanLin (sphereEucGrad A x) -
      (⟪(x : SphereEuc d), M⁻¹.toEuclideanLin (sphereEucGrad A x)⟫ /
        ⟪(x : SphereEuc d), M⁻¹.toEuclideanLin (x : SphereEuc d)⟫) •
        M⁻¹.toEuclideanLin (x : SphereEuc d) := by rw [sphereMGrad]

private lemma posDef_inner_pos {M : SphereMat d} (hM : M.PosDef) {y : SphereEuc d} (hy : y ≠ 0) :
    0 < ⟪y, M.toEuclideanLin y⟫ := by
  have hof : y.ofLp ≠ 0 := fun h ↦ hy (WithLp.ofLp_injective _ (by simpa using h))
  change 0 < ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) M y⟫
  rw [Matrix.inner_toEuclideanCLM]; simpa using hM.re_dotProduct_pos hof

/-- For positive-definite `M` and `x ∈ S^d`, `0 < ⟪x, M⁻¹ x⟫`. -/
theorem inner_inv_self_sphere_pos {M : SphereMat d} (hM : M.PosDef) (x : UnitSphere d) :
    0 < ⟪(x : SphereEuc d), M⁻¹.toEuclideanLin (x : SphereEuc d)⟫ :=
  posDef_inner_pos hM.inv fun h ↦ by
    have hnorm := norm_eq_of_mem_sphere x; rw [h, norm_zero] at hnorm; norm_num at hnorm
/-- `sphereMGrad A M x` is orthogonal to `x` whenever `M` is positive definite. -/
theorem inner_coe_sphereMGrad (A : SphereMat d) {M : SphereMat d} (hM : M.PosDef)
    (x : UnitSphere d) : ⟪(x : SphereEuc d), sphereMGrad A M x⟫ = 0 := by
  rw [sphereMGrad_apply, inner_sub_right, real_inner_smul_right,
    div_mul_cancel₀ _ (inner_inv_self_sphere_pos hM x).ne', sub_self]
/-- `sphereMGrad A M x` lies in `(ℝ ∙ x)ᗮ`. -/
theorem sphereMGrad_mem_orthogonal (A : SphereMat d) {M : SphereMat d} (hM : M.PosDef)
    (x : UnitSphere d) : sphereMGrad A M x ∈ (ℝ ∙ (x : SphereEuc d))ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_coe_sphereMGrad A hM x)

private lemma m_mul_inv_toEuclideanLin {M : SphereMat d} (hM : M.PosDef) (w : SphereEuc d) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin w) = w := by
  let _ := hM.isUnit.invertible; change (M.toEuclideanLin ∘ₗ M⁻¹.toEuclideanLin) w = w
  rw [← Matrix.toLpLin_mul_same 2 M M⁻¹, Matrix.mul_inv_of_invertible M, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Fundamental `M`-metric duality identity: `⟪v, M (grad_M E(x))⟫ = ⟪v, grad_2 E(x)⟫`. -/
theorem inner_mvfderiv_toEuclideanLin_sphereMGrad (A : SphereMat d) {M : SphereMat d}
    (hM : M.PosDef) (x : UnitSphere d) (v : TangentSpace (𝓡 d) x) :
    ⟪spherePush x v, M.toEuclideanLin (sphereMGrad A M x)⟫ =
      ⟪spherePush x v, sphereEucGrad A x⟫ := by
  have h0 := (real_inner_comm (x : SphereEuc d) _).trans
    (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x v)
  rw [sphereMGrad_apply, map_sub, map_smul, m_mul_inv_toEuclideanLin hM,
    m_mul_inv_toEuclideanLin hM, inner_sub_right, real_inner_smul_right, h0, mul_zero, sub_zero]
/-- For symmetric `A` and positive-definite `M`, `⟪v, M (grad_M E(x))⟫ = dE_x(v)`. -/
theorem inner_mvfderiv_toEuclideanLin_sphereMGrad_eq_mvfderiv {A M : SphereMat d} (hA : A.IsSymm)
    (hM : M.PosDef) (x : UnitSphere d) (v : TangentSpace (𝓡 d) x) :
    ⟪spherePush x v, M.toEuclideanLin (sphereMGrad A M x)⟫ =
      mvfderiv (𝓡 d) (sphereEnergy A) x v := by
  rw [inner_mvfderiv_toEuclideanLin_sphereMGrad A hM x v, real_inner_comm,
    mvfderiv_sphereEnergy hA x v]

/-- Uniqueness of `sphereMGrad A M x` in `(ℝ ∙ x)ᗮ` under the `M`-metric duality identity. -/
theorem eq_sphereMGrad_of_orthogonal_of_forall_inner (A : SphereMat d) {M : SphereMat d}
    (hM : M.PosDef) {x : UnitSphere d} {g : SphereEuc d} (hg : g ∈ (ℝ ∙ (x : SphereEuc d))ᗮ)
    (hinner : ∀ v : TangentSpace (𝓡 d) x,
      ⟪spherePush x v, M.toEuclideanLin g⟫ = ⟪spherePush x v, sphereEucGrad A x⟫) :
    g = sphereMGrad A M x := by
  have hsub := Submodule.sub_mem _ hg (sphereMGrad_mem_orthogonal A hM x)
  rw [← range_mvfderiv_subtypeVal (n := d) x] at hsub; obtain ⟨w, hw⟩ := hsub
  change spherePush x w = g - sphereMGrad A M x at hw
  have h0 : ⟪g - sphereMGrad A M x, M.toEuclideanLin (g - sphereMGrad A M x)⟫ = 0 := by
    rw [map_sub, ← hw, inner_sub_right, hinner w,
      inner_mvfderiv_toEuclideanLin_sphereMGrad A hM x w, sub_self]
  by_contra hne; exact (posDef_inner_pos hM (sub_ne_zero.mpr hne)).ne' h0

private lemma sqrt_transpose_inner_eq {M : SphereMat d} (hM : M.PosDef) (y z : SphereEuc d) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ y,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ z⟫ = ⟪y, M.toEuclideanLin z⟫ := by
  have hsq : ((CFC.sqrt M)ᵀ)ᴴ * (CFC.sqrt M)ᵀ = M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hM.posSemidef.sqrt_mul_transpose_sqrt
  simp only [Matrix.toEuclideanCLM_apply]
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hsq]

private lemma sqrt_transpose_comp_contMDiff {M : SphereMat d} : ContMDiff (𝓡 d) 𝓘(ℝ, SphereEuc d)
    (ω + 1) (fun p : UnitSphere d ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ (p : SphereEuc d)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ).contMDiff.comp (contMDiff_coe_sphere (n := d))

private lemma sqrt_transpose_comp_mvfderiv_inj {M : SphereMat d} (hM : M.PosDef)
    (p : UnitSphere d) : Function.Injective (mvfderiv (𝓡 d) (fun q : UnitSphere d ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ (q : SphereEuc d)) p) := by
  intro v₁ v₂ hv; let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ
  have hLinj : Function.Injective L := fun y₁ y₂ hy ↦ by
    have h0 : ⟪y₁ - y₂, M.toEuclideanLin (y₁ - y₂)⟫ = 0 := by
      rw [← sqrt_transpose_inner_eq hM, map_sub, hy, sub_self, inner_zero_left]
    by_contra hne; exact (posDef_inner_pos hM (sub_ne_zero.mpr hne)).ne' h0
  have hcoe := (contMDiff_coe_sphere (n := d) (m := 1) p).mdifferentiableAt one_ne_zero
  have hcomp : (fun q : UnitSphere d ↦ L (q : SphereEuc d)) =
      L ∘ ((↑) : UnitSphere d → SphereEuc d) := rfl
  rw [hcomp, L.mvfderiv_comp_apply hcoe, L.mvfderiv_comp_apply hcoe] at hv
  exact injective_mvfderiv_subtypeVal_sphere p (hLinj hv)

/-- The analytic Riemannian metric `⟨v, w⟩_{M, x} = v^T M w` on `S^d`, via
`TauCeti.inducedRiemannianMetric` along `x ↦ (CFC.sqrt M)ᵀ x`. -/
def sphereMetricM {M : SphereMat d} (hM : M.PosDef) : ContMDiffRiemannianMetric (𝓡 d) ω
    (EuclideanSpace ℝ (Fin d)) (fun x : UnitSphere d ↦ TangentSpace (𝓡 d) x) :=
  TauCeti.inducedRiemannianMetric (n := ω)
    (fun p : UnitSphere d ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ (p : SphereEuc d))
    sqrt_transpose_comp_contMDiff (sqrt_transpose_comp_mvfderiv_inj hM)
/-- Evaluation of `(sphereMetricM hM).inner`: it equals `⟪dι_x v, M (dι_x w)⟫`. -/
@[simp] theorem sphereMetricM_inner {M : SphereMat d} (hM : M.PosDef) (x : UnitSphere d)
    (v w : TangentSpace (𝓡 d) x) :
    (sphereMetricM hM).inner x v w = ⟪spherePush x v, M.toEuclideanLin (spherePush x w)⟫ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)ᵀ
  have hcoe := (contMDiff_coe_sphere (n := d) (m := 1) x).mdifferentiableAt one_ne_zero
  rw [sphereMetricM, TauCeti.inducedRiemannianMetric_inner]
  have hmv : ∀ u : TangentSpace (𝓡 d) x,
      mvfderiv (𝓡 d) (fun p : UnitSphere d ↦ L (p : SphereEuc d)) x u = L (spherePush x u) :=
    fun u ↦ L.mvfderiv_comp_apply hcoe u
  rw [hmv v, hmv w]; exact sqrt_transpose_inner_eq hM _ _

/-- On `TauCeti.WithMetric (sphereMetricM hM)`, `mgradient` of `sphereEnergy A` pushed forward to
Euclidean space equals `sphereMGrad A M x`. -/
theorem mvfderiv_coe_mgradient_withMetric_sphereEnergy {A M : SphereMat d} (hA : A.IsSymm)
    (hM : M.PosDef) (x : TauCeti.WithMetric (sphereMetricM hM)) :
    mvfderiv (𝓡 d) (((↑) : UnitSphere d → SphereEuc d) ∘ TauCeti.WithMetric.ofWithMetric) x
        (TauCeti.Manifold.mgradient (𝓡 d) (sphereEnergy A ∘ TauCeti.WithMetric.ofWithMetric) x) =
      sphereMGrad A M x.ofWithMetric := by
  let gradW := TauCeti.Manifold.mgradient (𝓡 d)
    (sphereEnergy A ∘ TauCeti.WithMetric.ofWithMetric) x
  let g := mvfderiv (𝓡 d)
    (((↑) : UnitSphere d → SphereEuc d) ∘ TauCeti.WithMetric.ofWithMetric) x gradW
  have hg_eq : g = spherePush x.ofWithMetric
      (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric x gradW) :=
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply _ x _
  have hg_orth : g ∈ (ℝ ∙ (x.ofWithMetric : SphereEuc d))ᗮ := by
    rw [hg_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x.ofWithMetric _
  refine eq_sphereMGrad_of_orthogonal_of_forall_inner A hM hg_orth fun v ↦ ?_
  let v' : TangentSpace (𝓡 d) x := v
  have hv' := TauCeti.WithMetric.mfderiv_ofWithMetric_apply x v'
  calc ⟪spherePush x.ofWithMetric v, M.toEuclideanLin g⟫
      = (sphereMetricM hM).inner x.ofWithMetric
          (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric x v')
          (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric x gradW) := by
        rw [hv', hg_eq, sphereMetricM_inner hM x.ofWithMetric v _]
    _ = mvfderiv (𝓡 d) (sphereEnergy A ∘ TauCeti.WithMetric.ofWithMetric) x v' := by
        rw [← TauCeti.WithMetric.inner_def, TauCeti.Manifold.inner_mgradient_right]
    _ = ⟪spherePush x.ofWithMetric v, sphereEucGrad A x.ofWithMetric⟫ := by
        rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, hv',
          mvfderiv_sphereEnergy hA x.ofWithMetric v, real_inner_comm]

/-- Sphere dimension `(m + 1)^2 - 1` for the `(m + 1) × (m + 1)` 2D Dirichlet Laplacian. -/
abbrev modelLaplacianDim (m : ℕ) : ℕ := (m + 1) * (m + 1) - 1
/-- The `(m + 1)^2 × (m + 1)^2` 2D Laplacian indexed on `Fin (modelLaplacianDim m + 1)`. -/
def modelLaplacian (m : ℕ) : SphereMat (modelLaplacianDim m) :=
  let e := finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)))
  (laplacian2DMatrix (m + 1)).submatrix e e
/-- Definitional expansion of `modelLaplacian`. -/
theorem modelLaplacian_def (m : ℕ) : modelLaplacian m =
    (laplacian2DMatrix (m + 1)).submatrix
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))))
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)))) := by
  rw [modelLaplacian]
/-- `modelLaplacian m` is symmetric. -/
theorem modelLaplacian_isSymm (m : ℕ) : (modelLaplacian m).IsSymm := by
  ext i j; simp only [modelLaplacian_def, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact (laplacian2DMatrix_isSymm (m + 1)).apply _ _
/-- `modelLaplacian m` is positive definite. -/
theorem modelLaplacian_posDef (m : ℕ) : (modelLaplacian m).PosDef :=
  (laplacian2DMatrix_posDef (m + 1)).submatrix (finCongr _).injective
/-- The smallest eigenvalue of `modelLaplacian m` tends to `0` as `m → ∞`. -/
theorem tendsto_modelLaplacian_minEigenvalue : Filter.Tendsto
    (fun m : ℕ ↦ (modelLaplacian_isSymm m).minEigenvalue) Filter.atTop (nhds 0) := by
  have heq : ∀ m : ℕ, (modelLaplacian_isSymm m).minEigenvalue =
      (Matrix.isSymm_laplacian2D (m + 1) 1).minEigenvalue := fun m ↦ by
    simpa only [← modelLaplacian_def, laplacian2DMatrix_minEigenvalue_eq] using
      minEigenvalue_submatrix_equiv (laplacian2DMatrix_isSymm (m + 1))
        (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))))
        (by simpa only [← modelLaplacian_def] using modelLaplacian_isSymm m)
  simpa only [heq] using tendsto_laplacian2D_one_minEigenvalue
/-- `M`-metric gradient on `S^{(m + 1)^2 - 1}` specialized to `A = modelLaplacian m`. -/
theorem mvfderiv_coe_mgradient_withMetric_modelLaplacian (m : ℕ)
    {M : SphereMat (modelLaplacianDim m)} (hM : M.PosDef)
    (x : TauCeti.WithMetric (sphereMetricM hM)) :
    mvfderiv (𝓡 (modelLaplacianDim m))
        (((↑) : UnitSphere (modelLaplacianDim m) → SphereEuc (modelLaplacianDim m)) ∘
          TauCeti.WithMetric.ofWithMetric) x
        (TauCeti.Manifold.mgradient (𝓡 (modelLaplacianDim m))
          (sphereEnergy (modelLaplacian m) ∘ TauCeti.WithMetric.ofWithMetric) x) =
      sphereMGrad (modelLaplacian m) M x.ofWithMetric :=
  mvfderiv_coe_mgradient_withMetric_sphereEnergy (modelLaplacian_isSymm m) hM x
end SphereOptimization

section CurvatureAlgorithms
variable {d : ℕ}
private lemma sphere_add_mvfderiv_ne_zero (x : UnitSphere d) (v : TangentSpace (𝓡 d) x) :
    (x : SphereEuc d) + spherePush x v ≠ 0 := by
  intro h0; have hsq : ‖(x : SphereEuc d) + spherePush x v‖ ^ 2 =
      ‖(x : SphereEuc d)‖ ^ 2 + ‖spherePush x v‖ ^ 2 := by
    rw [norm_add_sq_real, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]; ring
  rw [h0, norm_zero, zero_pow two_ne_zero, norm_eq_of_mem_sphere x, one_pow] at hsq
  nlinarith [sq_nonneg ‖spherePush x v‖]

private def sphereProjFun (d : ℕ) (x : UnitSphere d) (v : TangentSpace (𝓡 d) x) : UnitSphere d :=
  ⟨NormedSpace.normalize ((x : SphereEuc d) + spherePush x v), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize_eq_one_iff.mpr (sphere_add_mvfderiv_ne_zero x v))⟩

private lemma sphereProjFun_contMDiff (d : ℕ) : ContMDiff (𝓡 d).tangent (𝓡 d) 1
    (fun p : TangentBundle (𝓡 d) (UnitSphere d) ↦ sphereProjFun d p.proj p.2) := by
  let U : Opens (SphereEuc d) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hg1 := (contMDiff_coe_sphere (E := SphereEuc d) (n := d) (m := 1)).comp
    (Bundle.contMDiff_proj (HB := EuclideanSpace ℝ (Fin d)) (IB := 𝓡 d)
      (B := UnitSphere d) (F := EuclideanSpace ℝ (Fin d)) (E := TangentSpace (𝓡 d)))
  have hg2 := (contMDiff_coe_sphere (E := SphereEuc d) (n := d) (m := 2)).contMDiff_mvfderiv_apply
    (m := 1) one_add_one_eq_two.le
  let g : TangentBundle (𝓡 d) (UnitSphere d) → U := fun p ↦
    ⟨(p.proj : SphereEuc d) + spherePush p.proj p.2, sphere_add_mvfderiv_ne_zero p.proj p.2⟩
  have hnorm := (TauCeti.contMDiff_normalize_sphere (E := SphereEuc d) (n := d) (m := 1)).comp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff U g).mp (hg1.add hg2))
  exact fun p ↦
    (hnorm p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ Subtype.ext rfl)

private lemma sphereProjFun_curveVelocity_zero (x : UnitSphere d) (v : TangentSpace (𝓡 d) x) :
    TauCeti.Manifold.curveVelocity (𝓡 d) (fun t : ℝ ↦ sphereProjFun d x (t • v)) 0 = v := by
  let w : SphereEuc d := spherePush x v
  let γ : ℝ → UnitSphere d := fun t ↦ sphereProjFun d x (t • v)
  have hγ_coe : ∀ t : ℝ,
      (γ t : SphereEuc d) = NormedSpace.normalize ((x : SphereEuc d) + t • w) :=
    fun t ↦ by simp [γ, sphereProjFun, w, map_smul]
  have hγ_diff : MDifferentiableAt 𝓘(ℝ) (𝓡 d) γ 0 := by
    let U : Opens (SphereEuc d) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    have hne : ∀ t : ℝ, (x : SphereEuc d) + t • w ≠ 0 := fun t ↦ by
      simpa [w, map_smul] using sphere_add_mvfderiv_ne_zero x (t • v)
    have hpath : ContMDiff 𝓘(ℝ) 𝓘(ℝ, SphereEuc d) 1
        (fun t : ℝ ↦ (⟨(x : SphereEuc d) + t • w, hne t⟩ : U)) :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    have hcomp : γ = (fun y : U ↦ (⟨NormedSpace.normalize (y : SphereEuc d),
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr y.2)⟩ :
          UnitSphere d)) ∘ (fun t : ℝ ↦ ⟨(x : SphereEuc d) + t • w, hne t⟩) :=
      funext fun t ↦ Subtype.ext (hγ_coe t)
    rw [hcomp]
    exact ((TauCeti.contMDiff_normalize_sphere (E := SphereEuc d) (n := d) (m := 1)).comp
      hpath 0).mdifferentiableAt one_ne_zero
  have hcoe_diff := (contMDiff_coe_sphere (n := d) (m := 1) (γ 0)).mdifferentiableAt one_ne_zero
  have hγ0 : γ 0 = x := Subtype.ext (by
    rw [hγ_coe, zero_smul, add_zero, NormedSpace.normalize, norm_eq_of_mem_sphere x,
      inv_one, one_smul])
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hcoe_diff uniqueDiffWithinAt_univ
    hγ_diff.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ,
    TauCeti.Manifold.curveVelocity_eq_deriv] at hmap
  have hval : (fun t : ℝ ↦ (γ t : SphereEuc d)) =
      fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2))⁻¹ • ((x : SphereEuc d) + t • w) :=
    funext fun t ↦ by
      have hsq : ‖(x : SphereEuc d) + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_eq_of_mem_sphere x, one_pow, real_inner_smul_right,
          TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]; ring
      rw [hγ_coe, NormedSpace.normalize, ← Real.sqrt_sq (norm_nonneg _), hsq]
  have hd_rad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖w‖ ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add 1
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2))⁻¹) 0 0 := by
    convert (hd_rad.sqrt (by norm_num)).inv (by norm_num) using 1; norm_num
  have hd_vec : HasDerivAt (fun t : ℝ ↦ (x : SphereEuc d) + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x : SphereEuc d)
  have hd_all : HasDerivAt (fun t : ℝ ↦ (γ t : SphereEuc d)) w 0 := by
    rw [hval]; convert hd_inv.smul hd_vec using 1; simp
  have hmvf : spherePush (γ 0) (TauCeti.Manifold.curveVelocity (𝓡 d) γ 0) = w := by
    rw [spherePush, mvfderiv_apply_eq_mfderiv_apply, ← hmap]; exact hd_all.deriv
  have hcast : ∀ (y : UnitSphere d) (_ : γ 0 = y) (u : TangentSpace (𝓡 d) (γ 0))
      (v' : TangentSpace (𝓡 d) y), spherePush (γ 0) u = spherePush y v' → u ≍ v' :=
    fun y hy _ _ huv ↦ by
      subst hy; exact heq_of_eq (injective_mvfderiv_subtypeVal_sphere (γ 0) huv)
  exact eq_of_heq (hcast x hγ0 (TauCeti.Manifold.curveVelocity (𝓡 d) γ 0) v hmvf)

/-- Radial projection retraction $R_x(v) = (x + d\iota_x v) / \|x + d\iota_x v\|$ on $S^d$. -/
def sphereProjRetraction (d : ℕ) : Optimization.Retraction (𝓡 d) (UnitSphere d) where
  toFun := sphereProjFun d; contMDiff := sphereProjFun_contMDiff d
  apply_zero x := Subtype.ext (by dsimp [sphereProjFun]; rw [map_zero, add_zero,
    NormedSpace.normalize, norm_eq_of_mem_sphere x, inv_one, one_smul])
  curveVelocity_zero := sphereProjFun_curveVelocity_zero
/-- Evaluation of `sphereProjRetraction`. -/
@[simp, grind =] theorem sphereProjRetraction_coe_apply (x : UnitSphere d)
    (v : TangentSpace (𝓡 d) x) : (sphereProjRetraction d x v : SphereEuc d) =
      NormedSpace.normalize ((x : SphereEuc d) + spherePush x v) := by
  rw [sphereProjRetraction]; dsimp [sphereProjFun]

/-- Classical `M`-metric curvature check with unguarded right-hand directional inner product. -/
def curvCheckClassicalPrinted (A M : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) : Prop :=
  |⟪spherePush (R x (α • dir)) (T x (α • dir) dir),
      M.toEuclideanLin (sphereMGrad A M (R x (α • dir)))⟫| ≤
    c₂ * ⟪spherePush x dir, M.toEuclideanLin (sphereMGrad A M x)⟫
/-- Unfolding `curvCheckClassicalPrinted`. -/
@[simp, grind =] theorem curvCheckClassicalPrinted_iff (A M : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) :
    curvCheckClassicalPrinted A M R T x dir α c₂ ↔
      |⟪spherePush (R x (α • dir)) (T x (α • dir) dir),
          M.toEuclideanLin (sphereMGrad A M (R x (α • dir)))⟫| ≤
        c₂ * ⟪spherePush x dir, M.toEuclideanLin (sphereMGrad A M x)⟫ := by
  rw [curvCheckClassicalPrinted]
/-- Metric-free curvature check with unguarded right-hand directional inner product. -/
def curvCheckMetricFreePrinted (A : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) : Prop :=
  |⟪spherePush (R x (α • dir)) (T x (α • dir) dir), sphereEucGrad A (R x (α • dir))⟫| ≤
    c₂ * ⟪spherePush x dir, sphereEucGrad A x⟫
/-- Unfolding `curvCheckMetricFreePrinted`. -/
@[simp, grind =] theorem curvCheckMetricFreePrinted_iff (A : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) :
    curvCheckMetricFreePrinted A R T x dir α c₂ ↔
      |⟪spherePush (R x (α • dir)) (T x (α • dir) dir), sphereEucGrad A (R x (α • dir))⟫| ≤
        c₂ * ⟪spherePush x dir, sphereEucGrad A x⟫ := by rw [curvCheckMetricFreePrinted]
/-- Classical `M`-metric strong-curvature check. -/
def curvCheckClassicalStrong (A M : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) : Prop :=
  |⟪spherePush (R x (α • dir)) (T x (α • dir) dir),
      M.toEuclideanLin (sphereMGrad A M (R x (α • dir)))⟫| ≤
    c₂ * |⟪spherePush x dir, M.toEuclideanLin (sphereMGrad A M x)⟫|
/-- Unfolding `curvCheckClassicalStrong`. -/
@[simp, grind =] theorem curvCheckClassicalStrong_iff (A M : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) :
    curvCheckClassicalStrong A M R T x dir α c₂ ↔
      |⟪spherePush (R x (α • dir)) (T x (α • dir) dir),
          M.toEuclideanLin (sphereMGrad A M (R x (α • dir)))⟫| ≤
        c₂ * |⟪spherePush x dir, M.toEuclideanLin (sphereMGrad A M x)⟫| := by
  rw [curvCheckClassicalStrong]
/-- Metric-free strong-curvature check. -/
def curvCheckMetricFreeStrong (A : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) : Prop :=
  |⟪spherePush (R x (α • dir)) (T x (α • dir) dir), sphereEucGrad A (R x (α • dir))⟫| ≤
    c₂ * |⟪spherePush x dir, sphereEucGrad A x⟫|
/-- Unfolding `curvCheckMetricFreeStrong`. -/
@[simp, grind =] theorem curvCheckMetricFreeStrong_iff (A : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) :
    curvCheckMetricFreeStrong A R T x dir α c₂ ↔
      |⟪spherePush (R x (α • dir)) (T x (α • dir) dir), sphereEucGrad A (R x (α • dir))⟫| ≤
        c₂ * |⟪spherePush x dir, sphereEucGrad A x⟫| := by rw [curvCheckMetricFreeStrong]

/-- Equivalence of the classical `M`-metric and metric-free unguarded curvature checks. -/
theorem curvCheckClassicalPrinted_iff_curvCheckMetricFreePrinted (A : SphereMat d)
    {M : SphereMat d} (hM : M.PosDef) (R : Optimization.Retraction (𝓡 d) (UnitSphere d))
    (T : Optimization.VectorTransport R) (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x)
    (α c₂ : ℝ) : curvCheckClassicalPrinted A M R T x dir α c₂ ↔
      curvCheckMetricFreePrinted A R T x dir α c₂ := by
  simp only [curvCheckClassicalPrinted_iff, curvCheckMetricFreePrinted_iff,
    inner_mvfderiv_toEuclideanLin_sphereMGrad A hM]
/-- Equivalence of the classical `M`-metric and metric-free strong-curvature checks. -/
theorem curvCheckClassicalStrong_iff_curvCheckMetricFreeStrong (A : SphereMat d) {M : SphereMat d}
    (hM : M.PosDef) (R : Optimization.Retraction (𝓡 d) (UnitSphere d))
    (T : Optimization.VectorTransport R) (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x)
    (α c₂ : ℝ) : curvCheckClassicalStrong A M R T x dir α c₂ ↔
      curvCheckMetricFreeStrong A R T x dir α c₂ := by
  simp only [curvCheckClassicalStrong_iff, curvCheckMetricFreeStrong_iff,
    inner_mvfderiv_toEuclideanLin_sphereMGrad A hM]

/-- With `R.diffTransport` and symmetric `A`, `curvCheckMetricFreeStrong` equals the 1D strong
curvature condition along `t ↦ E(R_x(t • dir))`. -/
theorem curvCheckMetricFreeStrong_diffTransport_iff {A : SphereMat d} (hA : A.IsSymm)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (x : UnitSphere d)
    (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) :
    curvCheckMetricFreeStrong A R R.diffTransport x dir α c₂ ↔
      |deriv (fun t : ℝ ↦ sphereEnergy A (R x (t • dir))) α| ≤
        c₂ * |deriv (fun t : ℝ ↦ sphereEnergy A (R x (t • dir))) 0| := by
  have h0 : deriv (fun t : ℝ ↦ sphereEnergy A (R x (t • dir))) 0 =
      ⟪spherePush x dir, sphereEucGrad A x⟫ := by
    rw [(Optimization.hasDerivAt_comp_retraction_line_zero R
      ((mdifferentiable_sphereEnergy A) x)).deriv, mvfderiv_sphereEnergy hA x dir,
      real_inner_comm]
  have hα : deriv (fun t : ℝ ↦ sphereEnergy A (R x (t • dir))) α =
      ⟪spherePush (R x (α • dir)) (R.diffTransport x (α • dir) dir),
        sphereEucGrad A (R x (α • dir))⟫ := by
    rw [Optimization.deriv_comp_retraction_line R
      ((mdifferentiable_sphereEnergy A) (R x (α • dir))),
      mvfderiv_sphereEnergy hA (R x (α • dir)) _, real_inner_comm]
  rw [curvCheckMetricFreeStrong_iff, h0, hα]

/-- Impossibility of the unguarded metric-free curvature check along any descent direction. -/
theorem not_curvCheckMetricFreePrinted_of_descent (A : SphereMat d)
    (R : Optimization.Retraction (𝓡 d) (UnitSphere d)) (T : Optimization.VectorTransport R)
    (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x) (α c₂ : ℝ) (hc₂ : 0 < c₂)
    (hdesc : ⟪spherePush x dir, sphereEucGrad A x⟫ < 0) :
    ¬ curvCheckMetricFreePrinted A R T x dir α c₂ := by
  rw [curvCheckMetricFreePrinted_iff]; intro h
  linarith [mul_neg_of_pos_of_neg hc₂ hdesc,
    abs_nonneg ⟪spherePush (R x (α • dir)) (T x (α • dir) dir), sphereEucGrad A (R x (α • dir))⟫]
/-- Impossibility of the unguarded classical `M`-metric curvature check along any descent
direction. -/
theorem not_curvCheckClassicalPrinted_of_descent (A : SphereMat d) {M : SphereMat d}
    (hM : M.PosDef) (R : Optimization.Retraction (𝓡 d) (UnitSphere d))
    (T : Optimization.VectorTransport R) (x : UnitSphere d) (dir : TangentSpace (𝓡 d) x)
    (α c₂ : ℝ) (hc₂ : 0 < c₂)
    (hdesc : ⟪spherePush x dir, M.toEuclideanLin (sphereMGrad A M x)⟫ < 0) :
    ¬ curvCheckClassicalPrinted A M R T x dir α c₂ := by
  rw [curvCheckClassicalPrinted_iff_curvCheckMetricFreePrinted A hM]
  rw [inner_mvfderiv_toEuclideanLin_sphereMGrad A hM] at hdesc
  exact not_curvCheckMetricFreePrinted_of_descent A R T x dir α c₂ hc₂ hdesc

/-- Concrete counterexample on `S^1` with `A = diag(1, 2)`, `M = I₂`, `sphereProjRetraction 1`,
`x = (3/5, 4/5)`, descent direction `u = (4/5, -3/5)`, `α = 4/3`, and `c₂ = 1/5`, where both
unguarded curvature checks fail while both strong-curvature checks succeed. -/
theorem sphere_printed_curvature_erratum_witness :
    let A : SphereMat 1 := Matrix.diagonal ![1, 2]; let M : SphereMat 1 := 1
    let R := sphereProjRetraction 1; let T := R.diffTransport
    let xVec : SphereEuc 1 := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let uVec : SphereEuc 1 := WithLp.toLp 2 ![4 / 5, -3 / 5]
    have hx : xVec ∈ UnitSphere 1 := by
      have hsq : ‖xVec‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [xVec]
      rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg xVec]
    let x : UnitSphere 1 := ⟨xVec, hx⟩
    have hu : uVec ∈ (ℝ ∙ (x : SphereEuc 1))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [x, xVec, uVec]
    let dir : TangentSpace (𝓡 1) x := (TauCeti.sphereTangentEquiv x).symm ⟨uVec, hu⟩
    A.IsSymm ∧ A.PosDef ∧ M.PosDef ∧ ⟪spherePush x dir, sphereEucGrad A x⟫ = -12 / 25 ∧
      (R x ((4 / 3 : ℝ) • dir) : SphereEuc 1) = WithLp.toLp 2 ![1, 0] ∧
      ¬ curvCheckClassicalPrinted A M R T x dir (4 / 3) (1 / 5) ∧
      ¬ curvCheckMetricFreePrinted A R T x dir (4 / 3) (1 / 5) ∧
      curvCheckClassicalStrong A M R T x dir (4 / 3) (1 / 5) ∧
      curvCheckMetricFreeStrong A R T x dir (4 / 3) (1 / 5) := by
  intro A M R T xVec uVec hx x hu dir
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hMpos : M.PosDef := Matrix.PosDef.one
  have hApos : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdir : spherePush x dir = uVec := by
    rw [spherePush, mvfderiv_apply_eq_mfderiv_apply,
      ← TauCeti.coe_sphereTangentEquiv_apply (n := 1), LinearIsometryEquiv.apply_symm_apply]
  have hAx : A.toEuclideanLin (x : SphereEuc 1) = WithLp.toLp 2 ![3 / 5, 8 / 5] := by
    ext i; fin_cases i <;>
      simp [A, x, xVec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hdotx : ⟪(x : SphereEuc 1), WithLp.toLp 2 ![3 / 5, 8 / 5]⟫ = 41 / 25 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x, xVec]
  have hrx : sphereEucGrad A x = WithLp.toLp 2 ![-48 / 125, 36 / 125] := by
    rw [sphereEucGrad_apply, hAx, hdotx]; ext i; fin_cases i <;> simp [x, xVec] <;> norm_num
  have hudot : ⟪spherePush x dir, sphereEucGrad A x⟫ = -12 / 25 := by
    rw [hdir, hrx, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [uVec]
  have hxhat : (R x ((4 / 3 : ℝ) • dir) : SphereEuc 1) = WithLp.toLp 2 ![1, 0] := by
    rw [sphereProjRetraction_coe_apply, map_smul, hdir]
    have hsum : (x : SphereEuc 1) + (4 / 3 : ℝ) • uVec = WithLp.toLp 2 ![5 / 3, 0] := by
      ext i; fin_cases i <;> simp [x, xVec, uVec] <;> norm_num
    have hnorm : ‖(WithLp.toLp 2 ![5 / 3, 0] : SphereEuc 1)‖ = 5 / 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]; norm_num
    rw [hsum]; simp only [NormedSpace.normalize, hnorm]; ext i; fin_cases i <;> simp
  have hrhat : sphereEucGrad A (R x ((4 / 3 : ℝ) • dir)) = 0 := by
    have hAxhat : A.toEuclideanLin (R x ((4 / 3 : ℝ) • dir) : SphereEuc 1) =
        WithLp.toLp 2 ![1, 0] := by
      rw [hxhat]; ext i; fin_cases i <;>
        simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hdot1 : ⟪(WithLp.toLp 2 ![1, 0] : SphereEuc 1), WithLp.toLp 2 ![1, 0]⟫ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    rw [sphereEucGrad_apply, hAxhat, hxhat, hdot1, one_smul, sub_self]
  have hnot_mf := not_curvCheckMetricFreePrinted_of_descent A R T x dir (4 / 3) (1 / 5)
    (by norm_num) (by linarith [hudot])
  have hstr_mf : curvCheckMetricFreeStrong A R T x dir (4 / 3) (1 / 5) := by
    rw [curvCheckMetricFreeStrong_iff, hrhat, inner_zero_right, abs_zero, hudot]; norm_num
  exact ⟨Matrix.isSymm_diagonal _, hApos, hMpos, hudot, hxhat,
    fun h ↦ hnot_mf ((curvCheckClassicalPrinted_iff_curvCheckMetricFreePrinted A hMpos ..).mp h),
    hnot_mf,
    (curvCheckClassicalStrong_iff_curvCheckMetricFreeStrong A hMpos ..).mpr hstr_mf, hstr_mf⟩
end CurvatureAlgorithms
end Papers.arxiv_2606_09465
