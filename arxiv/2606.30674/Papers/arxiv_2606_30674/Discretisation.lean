module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2606_30674.StressAndTangentModuli

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Isogeometric Subdivision Discretisation and Kinematic Strain Variations

Formalizes Sections 3.1 and 3.2 of `arXiv:2606.30674`
(`arXiv:2606.30674v1`) under standard Lean axioms: bi-cubic B-spline regular-patch bases,
control-mesh mid-surface interpolation, discretised Kirchhoff–Love kinematic fields, translation
and `SO(3)` rotation invariance, and exact first and second Fréchet variations of membrane and
bending strains. Integrated constitutive tangent operators and consistent finite element residual
and tangent stiffness matrices continue in `Papers.arxiv_2606_30674.FiniteElementFormulation`.

## Main declarations

- `bicubicSpline1D`, `bicubicTensorBasis`, `sum_bicubicTensorBasis_eq_one`, `interpMidSurface`,
  `interpMidSurface_eq_nurbsPoint`, `surfPartial_interpMidSurface`.
- `nodalVec`, `nodalVecCLM`, `discreteMidSurface`, `midSurfaceTangent_discreteMidSurface`,
  `discreteMembraneStrain`, `discreteBendingStrain`, `areaThicknessStretch`,
  `discreteThicknessStretch`.
- `discreteMembraneStrain_add_constShift`, `discreteBendingStrain_add_constShift`,
  `discreteThicknessStretch_add_constShift`, `crossVec3_matVecMul`, `discreteKinematics_matVecMul`.
- `discreteTangentMap`, `discreteMembraneStrainDeriv`, `discreteMembraneStrainSecondDeriv`,
  `hasFDerivAt_discreteMembraneStrain`, `hasFDerivAt_discreteMembraneStrainDeriv`,
  `contDiffAt_discreteBendingStrain_entry`, `contDiffAt_discreteBendingStrain`,
  `isSymmSndFDerivAt_discreteBendingStrain`.

## Source correspondence

Corresponds to `dielectric_shells.tex`, Section 3
(`\label{sec:implementation}`, lines 927–962): Sec. 3.1 (`\label{sec:discretisation}`, lines
933–947) and Sec. 3.2 (lines 948–962, Eqs. (951),
(955)–(956), (960)).

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2606_30674

open Filter Matrix
open EuclideanGeometry (matVecMul)
open TauCeti.PDE (crossVec3 crossVec3_apply_zero crossVec3_apply_one crossVec3_apply_two)
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable section

/-! ### Bi-cubic B-spline basis and control-mesh interpolation -/

/-- Univariate clamped uniform cubic B-spline basis on `[a, b]` with `n + 1` control points. -/
def bicubicSpline1D (n : ℕ) (a b : ℝ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  BSpline.clampedBasis (BSpline.clampedUniformKnot n 3 a b) 3 n i.1 t
theorem bicubicSpline1D_def (n : ℕ) (a b : ℝ) (i : Fin (n + 1)) : bicubicSpline1D n a b i =
    fun t ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot n 3 a b) 3 n i.1 t := by rfl
@[simp, grind =] theorem bicubicSpline1D_apply (n : ℕ) (a b : ℝ) (i : Fin (n + 1)) (t : ℝ) :
    bicubicSpline1D n a b i t =
      BSpline.clampedBasis (BSpline.clampedUniformKnot n 3 a b) 3 n i.1 t := by rfl
theorem bicubicSpline1D_nonneg (n : ℕ) {a b : ℝ} (hab : a ≤ b) (i : Fin (n + 1)) (t : ℝ) :
    0 ≤ bicubicSpline1D n a b i t :=
  BSpline.clampedBasis_nonneg (BSpline.monotone_clampedUniformKnot n 3 hab) 3 n i.1 t
theorem bicubicSpline1D_le_one (n : ℕ) {a b : ℝ} (hab : a ≤ b) (i : Fin (n + 1)) (t : ℝ) :
    bicubicSpline1D n a b i t ≤ 1 :=
  BSpline.clampedBasis_le_one (BSpline.monotone_clampedUniformKnot n 3 hab) 3 n i.1 t
theorem sum_bicubicSpline1D_eq_one {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (hab : a < b) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : ∑ i : Fin (n + 1), bicubicSpline1D n a b i t = 1 :=
  BSpline.sum_clampedBasis_clampedUniformKnot_eq_one hn hab ht

/-- Regular-patch bi-cubic B-spline tensor-product basis on `[a₁, b₁] × [a₂, b₂]`. -/
def bicubicTensorBasis (nx ny : ℕ) (a1 b1 a2 b2 : ℝ) (A : Fin (nx + 1) × Fin (ny + 1))
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  BSpline.tensorBasis (bicubicSpline1D nx a1 b1) (bicubicSpline1D ny a2 b2) A (θ 0, θ 1)
theorem bicubicTensorBasis_def (nx ny : ℕ) (a1 b1 a2 b2 : ℝ) (A : Fin (nx + 1) × Fin (ny + 1)) :
    bicubicTensorBasis nx ny a1 b1 a2 b2 A = fun θ ↦ BSpline.tensorBasis
      (bicubicSpline1D nx a1 b1) (bicubicSpline1D ny a2 b2) A (θ 0, θ 1) := by rfl
@[simp, grind =] theorem bicubicTensorBasis_apply (nx ny : ℕ) (a1 b1 a2 b2 : ℝ)
    (A : Fin (nx + 1) × Fin (ny + 1)) (θ : EuclideanSpace ℝ (Fin 2)) :
    bicubicTensorBasis nx ny a1 b1 a2 b2 A θ =
      bicubicSpline1D nx a1 b1 A.1 (θ 0) * bicubicSpline1D ny a2 b2 A.2 (θ 1) := by rfl
theorem bicubicTensorBasis_nonneg (nx ny : ℕ) {a1 b1 a2 b2 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (A : Fin (nx + 1) × Fin (ny + 1)) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ bicubicTensorBasis nx ny a1 b1 a2 b2 A θ :=
  BSpline.tensorBasis_nonneg (fun i₁ ↦ bicubicSpline1D_nonneg nx h1 i₁ (θ 0))
    (fun i₂ ↦ bicubicSpline1D_nonneg ny h2 i₂ (θ 1)) A
theorem bicubicTensorBasis_le_one (nx ny : ℕ) {a1 b1 a2 b2 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (A : Fin (nx + 1) × Fin (ny + 1)) (θ : EuclideanSpace ℝ (Fin 2)) :
    bicubicTensorBasis nx ny a1 b1 a2 b2 A θ ≤ 1 :=
  BSpline.tensorBasis_le_one (fun i₁ ↦ bicubicSpline1D_le_one nx h1 i₁ (θ 0))
    (fun i₂ ↦ bicubicSpline1D_nonneg ny h2 i₂ (θ 1))
    (fun i₂ ↦ bicubicSpline1D_le_one ny h2 i₂ (θ 1)) A
theorem sum_bicubicTensorBasis_eq_one {nx ny : ℕ} (hx : 3 ≤ nx) (hy : 3 ≤ ny) {a1 b1 a2 b2 : ℝ}
    (h1 : a1 < b1) (h2 : a2 < b2) {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : θ 0 ∈ Set.Icc a1 b1)
    (hθ1 : θ 1 ∈ Set.Icc a2 b2) :
    ∑ A : Fin (nx + 1) × Fin (ny + 1), bicubicTensorBasis nx ny a1 b1 a2 b2 A θ = 1 :=
  BSpline.sum_tensorBasis_eq_one (sum_bicubicSpline1D_eq_one hx h1 hθ0)
    (sum_bicubicSpline1D_eq_one hy h2 hθ1)

section
variable {ι : Type*} [Fintype ι]

/-- Control-mesh surface interpolation `∑ A, N A θ • X A` in `EuclideanSpace ℝ (Fin 3)`. -/
def interpMidSurface (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (X : ι → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := ∑ A, N A θ • X A
theorem interpMidSurface_def (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) :
    interpMidSurface N X = fun θ ↦ ∑ A, N A θ • X A := by rfl
@[simp, grind =] theorem interpMidSurface_apply (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    interpMidSurface N X θ = ∑ A, N A θ • X A := by rfl
theorem interpMidSurface_zero (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    interpMidSurface N (0 : ι → EuclideanSpace ℝ (Fin 3)) θ = 0 := by simp
theorem interpMidSurface_eq_nurbsPoint (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) {θ : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : c ≠ 0)
    (hsum : ∑ A, N A θ = 1) :
    interpMidSurface N X θ = NURBS.point (fun _ ↦ c) (fun A ↦ N A θ) X :=
  (NURBS.point_const_weights_eq hc hsum X).symm
theorem interpMidSurface_const (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hsum : ∑ A, N A θ = 1) (c : EuclideanSpace ℝ (Fin 3)) :
    interpMidSurface N (fun _ ↦ c) θ = c := by
  rw [interpMidSurface_apply, ← Finset.sum_smul, hsum, one_smul]
theorem interpMidSurface_add (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (X Y : ι → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    interpMidSurface N (fun A ↦ X A + Y A) θ =
      interpMidSurface N X θ + interpMidSurface N Y θ := by
  simp only [interpMidSurface_apply, smul_add, Finset.sum_add_distrib]
theorem interpMidSurface_smul (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    interpMidSurface N (fun A ↦ c • X A) θ = c • interpMidSurface N X θ := by
  simp only [interpMidSurface_apply, smul_comm c, Finset.smul_sum]
theorem differentiableAt_interpMidSurface {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) : DifferentiableAt ℝ (interpMidSurface N X) θ := by
  rw [interpMidSurface_def]; exact DifferentiableAt.fun_sum fun A _ ↦ (hN A).smul_const (X A)
theorem contDiffAt_interpMidSurface {m : WithTop ℕ∞} {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ m (N A) θ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) : ContDiffAt ℝ m (interpMidSurface N X) θ := by
  rw [interpMidSurface_def]; exact ContDiffAt.sum fun A _ ↦ (hN A).smul contDiffAt_const
theorem surfPartial_interpMidSurface {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) (α : Fin 2) :
    surfPartial (interpMidSurface N X) α θ = ∑ A, surfScalarPartial (N A) α θ • X A := by
  rw [surfPartial_def, interpMidSurface_def,
    fderiv_fun_sum fun A _ ↦ (hN A).smul_const (X A), FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [((hN A).hasFDerivAt.smul_const (X A)).fderiv, ContinuousLinearMap.smulRight_apply,
    surfScalarPartial_def]
theorem surfPartial_midSurfaceTangent_interpMidSurface {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (X : ι → EuclideanSpace ℝ (Fin 3)) (α β : Fin 2) :
    surfPartial (midSurfaceTangent (interpMidSurface N X) α) β θ =
      ∑ A, surfScalarPartial (surfScalarPartial (N A) α) β θ • X A := by
  have hall : ∀ᶠ θ' in 𝓝 θ, ∀ A, DifferentiableAt ℝ (N A) θ' := Filter.eventually_all.mpr
    fun A ↦ ((hN A).eventually (by norm_num)).mono fun θ' hθ' ↦ hθ'.differentiableAt (by norm_num)
  have hev : midSurfaceTangent (interpMidSurface N X) α =ᶠ[𝓝 θ]
      fun θ' ↦ ∑ A, surfScalarPartial (N A) α θ' • X A :=
    hall.mono fun θ' hθ' ↦ by rw [midSurfaceTangent_def, surfPartial_interpMidSurface hθ' X α]
  have hd_part : ∀ A, DifferentiableAt ℝ (fun θ' ↦ surfScalarPartial (N A) α θ') θ := fun A ↦ by
    have hD : DifferentiableAt ℝ (fderiv ℝ (N A)) θ :=
      ((hN A).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    simpa only [surfScalarPartial_def] using hD.clm_apply (differentiableAt_const _)
  rw [surfPartial_def, hev.fderiv_eq, fderiv_fun_sum fun A _ ↦ (hd_part A).smul_const (X A),
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [((hd_part A).hasFDerivAt.smul_const (X A)).fderiv, ContinuousLinearMap.smulRight_apply,
    surfScalarPartial_def]

end

/-! ### Discretised kinematics, rigid-body invariance, and Fréchet variations -/

/-- Control-point displacement `u^A ∈ ℝ³` extracted from global DOFs `u : ι × Fin 3 → ℝ`. -/
def nodalVec {ι : Type*} (u : ι × Fin 3 → ℝ) (A : ι) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ u (A, k)
theorem nodalVec_def {ι : Type*} (u : ι × Fin 3 → ℝ) (A : ι) :
    nodalVec u A = WithLp.toLp 2 fun k ↦ u (A, k) := by rfl
@[simp, grind =] theorem nodalVec_apply {ι : Type*} (u : ι × Fin 3 → ℝ) (A : ι) (k : Fin 3) :
    nodalVec u A k = u (A, k) := by rfl
@[simp] theorem nodalVec_zero {ι : Type*} (A : ι) :
    nodalVec (0 : ι × Fin 3 → ℝ) A = 0 := by ext k; simp
@[simp] theorem nodalVec_add {ι : Type*} (u v : ι × Fin 3 → ℝ) (A : ι) :
    nodalVec (u + v) A = nodalVec u A + nodalVec v A := by ext k; simp
@[simp] theorem nodalVec_sub {ι : Type*} (u v : ι × Fin 3 → ℝ) (A : ι) :
    nodalVec (u - v) A = nodalVec u A - nodalVec v A := by ext k; simp
@[simp] theorem nodalVec_smul {ι : Type*} (c : ℝ) (u : ι × Fin 3 → ℝ) (A : ι) :
    nodalVec (c • u) A = c • nodalVec u A := by ext k; simp
theorem nodalVec_single {ι : Type*} [DecidableEq ι] (A B : ι) (p : Fin 3) :
    nodalVec (Pi.single (A, p) (1 : ℝ)) B = if B = A then EuclideanSpace.single p 1 else 0 := by
  ext k; by_cases hB : B = A <;> simp [hB, Pi.single_apply, PiLp.single_apply]

/-- Continuous linear map extracting nodal displacement `u^A` from `u : ι × Fin 3 → ℝ`. -/
def nodalVecCLM {ι : Type*} (A : ι) : (ι × Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : (ι × Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦ nodalVec u A, map_add' := fun u v ↦ nodalVec_add u v A,
      map_smul' := fun c u ↦ nodalVec_smul c u A }
  ⟨f, (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun k ↦ continuous_apply (A, k))⟩
theorem nodalVecCLM_def {ι : Type*} (A : ι) :
    (nodalVecCLM A : (ι × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) = fun u ↦ nodalVec u A := by rfl
@[simp, grind =] theorem nodalVecCLM_apply {ι : Type*} (A : ι) (u : ι × Fin 3 → ℝ) :
    nodalVecCLM A u = nodalVec u A := by rfl

section
variable {ι : Type*} [Fintype ι] (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
  (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u : ι × Fin 3 → ℝ) (θ : EuclideanSpace ℝ (Fin 2))

/-- Discretised deformed mid-surface `x(θ) = x̄(θ) + u(θ)` interpolated on control points. -/
def discreteMidSurface : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  deformedMidSurface (interpMidSurface N Xbar) (interpMidSurface N (nodalVec u))
theorem discreteMidSurface_def : discreteMidSurface N Xbar u =
    deformedMidSurface (interpMidSurface N Xbar) (interpMidSurface N (nodalVec u)) := by rfl
@[simp, grind =] theorem discreteMidSurface_apply : discreteMidSurface N Xbar u θ =
    interpMidSurface N Xbar θ + interpMidSurface N (nodalVec u) θ := by
  rw [discreteMidSurface, deformedMidSurface_apply]
@[simp] theorem discreteMidSurface_zero :
    discreteMidSurface N Xbar 0 = interpMidSurface N Xbar := by ext θ k; simp
theorem discreteMidSurface_eq_interpMidSurface :
    discreteMidSurface N Xbar u θ = interpMidSurface N (fun A ↦ Xbar A + nodalVec u A) θ := by
  rw [discreteMidSurface_apply, interpMidSurface_add]

/-- Discretised Green–Lagrange membrane strain tensor `ε_{αβ}` in nodal DOFs `u`. -/
def discreteMembraneStrain : Matrix (Fin 2) (Fin 2) ℝ :=
  membraneStrain (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ
theorem discreteMembraneStrain_def : discreteMembraneStrain N Xbar u =
    fun θ ↦ membraneStrain (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ := by rfl
@[simp, grind =] theorem discreteMembraneStrain_apply (α β : Fin 2) :
    discreteMembraneStrain N Xbar u θ α β =
      membraneStrain (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ α β := by rfl

/-- Discretised Green–Lagrange bending strain tensor `κ_{αβ}` in nodal DOFs `u`. -/
def discreteBendingStrain : Matrix (Fin 2) (Fin 2) ℝ :=
  bendingStrain (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ
theorem discreteBendingStrain_def : discreteBendingStrain N Xbar u =
    fun θ ↦ bendingStrain (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ := by rfl
@[simp, grind =] theorem discreteBendingStrain_apply (α β : Fin 2) :
    discreteBendingStrain N Xbar u θ α β =
      bendingStrain (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ α β := by rfl

end

/-- Deformed covariant mid-surface tangent vector `a_α = ā_α + ∑ A, N^A_{,α} u^A`. -/
theorem midSurfaceTangent_discreteMidSurface {ι : Type*} [Fintype ι]
    {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hN : ∀ A, DifferentiableAt ℝ (N A) θ) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
    (u : ι × Fin 3 → ℝ) (α : Fin 2) :
    midSurfaceTangent (discreteMidSurface N Xbar u) α θ =
      midSurfaceTangent (interpMidSurface N Xbar) α θ +
        ∑ A, surfScalarPartial (N A) α θ • nodalVec u A := by
  rw [discreteMidSurface_def, midSurfaceTangent_deformedMidSurface
    (differentiableAt_interpMidSurface hN Xbar)
    (differentiableAt_interpMidSurface hN (nodalVec u)) α,
    surfPartial_interpMidSurface hN (nodalVec u) α]

/-- Surface-area thickness stretch ratio `λ₃ = J̄ / J = |ā₁ × ā₂| / |a₁ × a₂|`. -/
def areaThicknessStretch (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := midSurfaceJacobian xbar θ / midSurfaceJacobian x θ
theorem areaThicknessStretch_def (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    areaThicknessStretch xbar x =
      fun θ ↦ midSurfaceJacobian xbar θ / midSurfaceJacobian x θ := by rfl
@[simp, grind =] theorem areaThicknessStretch_apply
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    areaThicknessStretch xbar x θ =
      midSurfaceJacobian xbar θ / midSurfaceJacobian x θ := by rfl

section
variable {ι : Type*} [Fintype ι] (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
  (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u : ι × Fin 3 → ℝ) (θ : EuclideanSpace ℝ (Fin 2))

/-- Discretised thickness stretch ratio `λ₃ = J̄ / J` in nodal DOFs `u`. -/
def discreteThicknessStretch : ℝ :=
  areaThicknessStretch (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ
theorem discreteThicknessStretch_def : discreteThicknessStretch N Xbar u = fun θ ↦
    areaThicknessStretch (interpMidSurface N Xbar) (discreteMidSurface N Xbar u) θ := by rfl
@[simp, grind =] theorem discreteThicknessStretch_apply :
    discreteThicknessStretch N Xbar u θ =
      midSurfaceJacobian (interpMidSurface N Xbar) θ /
        midSurfaceJacobian (discreteMidSurface N Xbar u) θ := by rfl

end

/-! #### Rigid-body translation and `SO(3)` rotation invariance -/

section
variable (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
  (c : EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2))

theorem surfPartial_add_const (α : Fin 2) :
    surfPartial (fun θ' ↦ x θ' + c) α θ = surfPartial x α θ := by
  rw [surfPartial_def, surfPartial_def]
  by_cases hx : DifferentiableAt ℝ x θ
  · rw [(hx.hasFDerivAt.add_const c).fderiv]
  · have hxc : ¬ DifferentiableAt ℝ (fun θ' ↦ x θ' + c) θ := fun h ↦
      hx (by simpa using h.sub_const c)
    rw [fderiv_zero_of_not_differentiableAt hx, fderiv_zero_of_not_differentiableAt hxc]
theorem midSurfaceTangent_add_const (α : Fin 2) :
    midSurfaceTangent (fun θ' ↦ x θ' + c) α θ = midSurfaceTangent x α θ := by
  rw [midSurfaceTangent_def, midSurfaceTangent_def, surfPartial_add_const]
theorem midSurfaceJacobian_add_const :
    midSurfaceJacobian (fun θ' ↦ x θ' + c) θ = midSurfaceJacobian x θ := by
  simp only [midSurfaceJacobian_def, midSurfaceTangent_add_const]
theorem midSurfaceNormal_add_const :
    midSurfaceNormal (fun θ' ↦ x θ' + c) θ = midSurfaceNormal x θ := by
  simp only [midSurfaceNormal_def, midSurfaceJacobian_add_const, midSurfaceTangent_add_const]
theorem midSurfaceMetric2D_add_const :
    midSurfaceMetric2D (fun θ' ↦ x θ' + c) θ = midSurfaceMetric2D x θ := by
  ext α β; simp only [midSurfaceMetric2D_apply, midSurfaceTangent_add_const]
theorem secondFundamentalForm_add_const :
    secondFundamentalForm (fun θ' ↦ x θ' + c) θ = secondFundamentalForm x θ := by
  ext α β
  have hfun : midSurfaceTangent (fun θ' ↦ x θ' + c) α = midSurfaceTangent x α :=
    funext fun θ' ↦ midSurfaceTangent_add_const x c θ' α
  simp only [secondFundamentalForm_apply, hfun, midSurfaceNormal_add_const]

end

section
variable (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
  (cbar c : EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2))

theorem membraneStrain_add_const :
    membraneStrain (fun θ' ↦ xbar θ' + cbar) (fun θ' ↦ x θ' + c) θ =
      membraneStrain xbar x θ := by simp only [membraneStrain_def, midSurfaceMetric2D_add_const]
theorem bendingStrain_add_const :
    bendingStrain (fun θ' ↦ xbar θ' + cbar) (fun θ' ↦ x θ' + c) θ =
      bendingStrain xbar x θ := by simp only [bendingStrain_def, secondFundamentalForm_add_const]
theorem areaThicknessStretch_add_const :
    areaThicknessStretch (fun θ' ↦ xbar θ' + cbar) (fun θ' ↦ x θ' + c) θ =
      areaThicknessStretch xbar x θ := by
  simp only [areaThicknessStretch_apply, midSurfaceJacobian_add_const]

end

section
variable {ι : Type*} [Fintype ι] {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
  {θ : EuclideanSpace ℝ (Fin 2)} (hsum : ∀ᶠ θ' in 𝓝 θ, ∑ A, N A θ' = 1)
  (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u : ι × Fin 3 → ℝ) (c : EuclideanSpace ℝ (Fin 3))
include hsum

private lemma discreteMidSurface_add_constShift_eventuallyEq :
    discreteMidSurface N Xbar (fun i ↦ u i + c i.2) =ᶠ[𝓝 θ]
      fun θ' ↦ discreteMidSurface N Xbar u θ' + c := by
  filter_upwards [hsum] with θ' hθ'
  have hnodal : nodalVec (fun i ↦ u i + c i.2) = fun A ↦ nodalVec u A + c := by ext A k; simp
  rw [discreteMidSurface_apply, hnodal, interpMidSurface_add, interpMidSurface_const N hθ' c,
    discreteMidSurface_apply]; abel
theorem midSurfaceTangent_discreteMidSurface_add_constShift (α : Fin 2) :
    midSurfaceTangent (discreteMidSurface N Xbar (fun i ↦ u i + c i.2)) α θ =
      midSurfaceTangent (discreteMidSurface N Xbar u) α θ := by
  have hev := discreteMidSurface_add_constShift_eventuallyEq hsum Xbar u c
  rw [midSurfaceTangent_def, surfPartial_def, hev.fderiv_eq, ← surfPartial_def,
    surfPartial_add_const, ← midSurfaceTangent_def]
theorem midSurfaceNormal_discreteMidSurface_add_constShift :
    midSurfaceNormal (discreteMidSurface N Xbar (fun i ↦ u i + c i.2)) θ =
      midSurfaceNormal (discreteMidSurface N Xbar u) θ := by
  simp only [midSurfaceNormal_def, midSurfaceJacobian_def,
    midSurfaceTangent_discreteMidSurface_add_constShift hsum]
theorem secondFundamentalForm_discreteMidSurface_add_constShift :
    secondFundamentalForm (discreteMidSurface N Xbar (fun i ↦ u i + c i.2)) θ =
      secondFundamentalForm (discreteMidSurface N Xbar u) θ := by
  have hev := discreteMidSurface_add_constShift_eventuallyEq hsum Xbar u c
  have h1 : ∀ α : Fin 2, midSurfaceTangent (discreteMidSurface N Xbar (fun i ↦ u i + c i.2)) α
      =ᶠ[𝓝 θ] midSurfaceTangent (discreteMidSurface N Xbar u) α := fun α ↦ by
    filter_upwards [hev.eventually_nhds] with θ' hθ'
    rw [midSurfaceTangent_def, surfPartial_def, Filter.EventuallyEq.fderiv_eq hθ',
      ← surfPartial_def, surfPartial_add_const, ← midSurfaceTangent_def]
  ext α β
  rw [secondFundamentalForm_apply, secondFundamentalForm_apply, surfPartial_def, surfPartial_def,
    (h1 α).fderiv_eq, midSurfaceNormal_discreteMidSurface_add_constShift hsum]
/-- Translation invariance of `discreteMembraneStrain` under constant nodal shifts. -/
theorem discreteMembraneStrain_add_constShift :
    discreteMembraneStrain N Xbar (fun i ↦ u i + c i.2) θ = discreteMembraneStrain N Xbar u θ := by
  ext α β; simp only [discreteMembraneStrain_apply, membraneStrain_apply, midSurfaceMetric2D_apply,
    midSurfaceTangent_discreteMidSurface_add_constShift hsum]
/-- Translation invariance of `discreteBendingStrain` under constant nodal shifts. -/
theorem discreteBendingStrain_add_constShift :
    discreteBendingStrain N Xbar (fun i ↦ u i + c i.2) θ = discreteBendingStrain N Xbar u θ := by
  simp only [discreteBendingStrain_def, bendingStrain_def,
    secondFundamentalForm_discreteMidSurface_add_constShift hsum]
/-- Translation invariance of `discreteThicknessStretch` under constant nodal shifts. -/
theorem discreteThicknessStretch_add_constShift :
    discreteThicknessStretch N Xbar (fun i ↦ u i + c i.2) θ =
      discreteThicknessStretch N Xbar u θ := by
  simp only [discreteThicknessStretch_apply, midSurfaceJacobian_def,
    midSurfaceTangent_discreteMidSurface_add_constShift hsum]

end

private lemma dotProduct_mulVec_crossProduct (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v w : Fin 3 → ℝ) :
    dotProduct (Q *ᵥ u) (crossProduct (Q *ᵥ v) (Q *ᵥ w)) =
      Q.det * dotProduct u (crossProduct v w) := by
  let M : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun a b c ↦ (Matrix.of ![a, b, c])ᵀ
  have hmul : Q * M u v w = M (Q *ᵥ u) (Q *ᵥ v) (Q *ᵥ w) := by
    ext i j; fin_cases j <;> simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hdetM : ∀ a b c, (M a b c).det = dotProduct a (crossProduct b c) := fun a b c ↦ by
    rw [Matrix.det_transpose, Matrix.det_fin_three]
    simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring
  rw [← hdetM (Q *ᵥ u) (Q *ᵥ v) (Q *ᵥ w), ← hmul, Matrix.det_mul, hdetM u v w]

theorem inner_matVecMul_matVecMul {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQTQ : Qᵀ * Q = 1)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (matVecMul Q v) (matVecMul Q w) = inner ℝ v w := by
  rw [EuclideanGeometry.inner_matVecMul_left, ← EuclideanGeometry.matVecMul_mul, hQTQ,
    EuclideanGeometry.matVecMul_one]
theorem norm_matVecMul {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQTQ : Qᵀ * Q = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖matVecMul Q v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_matVecMul_matVecMul hQTQ]
/-- `SO(3)` equivariance of the 3D cross product: `(Qv) × (Qw) = Q (v × w)`. -/
theorem crossVec3_matVecMul {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQTQ : Qᵀ * Q = 1) (hdet : Q.det = 1)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (matVecMul Q v) (matVecMul Q w) = matVecMul Q (crossVec3 v w) := by
  have hQQT : Q * Qᵀ = 1 := by
    rw [← Matrix.inv_eq_left_inv hQTQ]
    exact Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr (by rw [hdet]; exact one_ne_zero))
  ext i
  have hdot := dotProduct_mulVec_crossProduct Q (Qᵀ *ᵥ Pi.single i (1 : ℝ)) v.ofLp w.ofLp
  have hL : dotProduct (Q *ᵥ (Qᵀ *ᵥ Pi.single i (1 : ℝ)))
      (crossProduct (Q *ᵥ v.ofLp) (Q *ᵥ w.ofLp)) =
      crossVec3 (matVecMul Q v) (matVecMul Q w) i := by
    rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    fin_cases i <;> simp [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      EuclideanGeometry.matVecMul_apply, crossProduct, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hR : Q.det * dotProduct (Qᵀ *ᵥ Pi.single i (1 : ℝ)) (crossProduct v.ofLp w.ofLp) =
      matVecMul Q (crossVec3 v w) i := by
    rw [hdet, one_mul, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    fin_cases i <;>
      simp [EuclideanGeometry.matVecMul_apply, crossVec3_apply_zero, crossVec3_apply_one,
        crossVec3_apply_two, crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← hL, ← hR]; exact hdot

section
variable {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQTQ : Qᵀ * Q = 1)
  (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2))
include hQTQ

theorem surfPartial_matVecMul (α : Fin 2) :
    surfPartial (fun θ' ↦ matVecMul Q (x θ')) α θ = matVecMul Q (surfPartial x α θ) := by
  rw [surfPartial_def, surfPartial_def]
  have hclm : (fun θ' ↦ matVecMul Q (x θ')) = ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) Q) ∘ x := by
    ext θ' i; rfl
  by_cases hx : DifferentiableAt ℝ x θ
  · have hfd : fderiv ℝ (⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) Q) ∘ x) θ =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).comp (fderiv ℝ x θ) :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).hasFDerivAt.comp θ hx.hasFDerivAt).fderiv
    rw [hclm, hfd, ContinuousLinearMap.comp_apply, ← EuclideanGeometry.matVecMul_def]
  · have hQx : ¬ DifferentiableAt ℝ (fun θ' ↦ matVecMul Q (x θ')) θ := fun h ↦ by
      have hcomp := (Matrix.toEuclideanCLM (𝕜 := ℝ) Qᵀ).differentiableAt.comp θ h
      have heq : ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) Qᵀ) ∘ (fun θ' ↦ matVecMul Q (x θ')) = x :=
        funext fun θ' ↦ by
          rw [Function.comp_apply, ← EuclideanGeometry.matVecMul_def,
            ← EuclideanGeometry.matVecMul_mul, hQTQ, EuclideanGeometry.matVecMul_one]
      rw [heq] at hcomp; exact hx hcomp
    rw [fderiv_zero_of_not_differentiableAt hx, fderiv_zero_of_not_differentiableAt hQx]; simp
theorem midSurfaceTangent_matVecMul (α : Fin 2) :
    midSurfaceTangent (fun θ' ↦ matVecMul Q (x θ')) α θ =
      matVecMul Q (midSurfaceTangent x α θ) := by
  rw [midSurfaceTangent_def, midSurfaceTangent_def, surfPartial_matVecMul hQTQ]
theorem midSurfaceJacobian_matVecMul (hdet : Q.det = 1) :
    midSurfaceJacobian (fun θ' ↦ matVecMul Q (x θ')) θ = midSurfaceJacobian x θ := by
  rw [midSurfaceJacobian_def, midSurfaceJacobian_def, midSurfaceTangent_matVecMul hQTQ,
    midSurfaceTangent_matVecMul hQTQ, crossVec3_matVecMul hQTQ hdet, norm_matVecMul hQTQ]
theorem midSurfaceNormal_matVecMul (hdet : Q.det = 1) :
    midSurfaceNormal (fun θ' ↦ matVecMul Q (x θ')) θ = matVecMul Q (midSurfaceNormal x θ) := by
  rw [midSurfaceNormal_def, midSurfaceNormal_def, midSurfaceJacobian_matVecMul hQTQ _ _ hdet,
    midSurfaceTangent_matVecMul hQTQ, midSurfaceTangent_matVecMul hQTQ,
    crossVec3_matVecMul hQTQ hdet, EuclideanGeometry.matVecMul_smul]
theorem midSurfaceMetric2D_matVecMul :
    midSurfaceMetric2D (fun θ' ↦ matVecMul Q (x θ')) θ = midSurfaceMetric2D x θ := by
  ext α β; simp only [midSurfaceMetric2D_apply, midSurfaceTangent_matVecMul hQTQ,
    inner_matVecMul_matVecMul hQTQ]
theorem secondFundamentalForm_matVecMul (hdet : Q.det = 1) :
    secondFundamentalForm (fun θ' ↦ matVecMul Q (x θ')) θ = secondFundamentalForm x θ := by
  ext α β
  have hfun : midSurfaceTangent (fun θ' ↦ matVecMul Q (x θ')) α =
      fun θ' ↦ matVecMul Q (midSurfaceTangent x α θ') :=
    funext fun θ' ↦ midSurfaceTangent_matVecMul hQTQ x θ' α
  rw [secondFundamentalForm_apply, secondFundamentalForm_apply, hfun,
    surfPartial_matVecMul hQTQ, midSurfaceNormal_matVecMul hQTQ _ _ hdet,
    inner_matVecMul_matVecMul hQTQ]

end

section
variable {Qbar Q : Matrix (Fin 3) (Fin 3) ℝ} (hQbar : Qbarᵀ * Qbar = 1) (hQ : Qᵀ * Q = 1)
  (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2))
include hQbar hQ

theorem membraneStrain_matVecMul :
    membraneStrain (fun θ' ↦ matVecMul Qbar (xbar θ')) (fun θ' ↦ matVecMul Q (x θ')) θ =
      membraneStrain xbar x θ := by
  simp only [membraneStrain_def, midSurfaceMetric2D_matVecMul hQbar,
    midSurfaceMetric2D_matVecMul hQ]
theorem bendingStrain_matVecMul (hdetbar : Qbar.det = 1) (hdet : Q.det = 1) :
    bendingStrain (fun θ' ↦ matVecMul Qbar (xbar θ')) (fun θ' ↦ matVecMul Q (x θ')) θ =
      bendingStrain xbar x θ := by
  simp only [bendingStrain_def, secondFundamentalForm_matVecMul hQbar _ _ hdetbar,
    secondFundamentalForm_matVecMul hQ _ _ hdet]
theorem areaThicknessStretch_matVecMul (hdetbar : Qbar.det = 1) (hdet : Q.det = 1) :
    areaThicknessStretch (fun θ' ↦ matVecMul Qbar (xbar θ')) (fun θ' ↦ matVecMul Q (x θ')) θ =
      areaThicknessStretch xbar x θ := by
  simp only [areaThicknessStretch_apply, midSurfaceJacobian_matVecMul hQbar _ _ hdetbar,
    midSurfaceJacobian_matVecMul hQ _ _ hdet]

end

private lemma matrix2_eq_sum_single (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = ∑ α : Fin 2, ∑ β : Fin 2, M α β • Matrix.single α β (1 : ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

section
variable {ι : Type*} [Fintype ι]

private lemma interpMidSurface_matVecMul (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (X : ι → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    interpMidSurface N (fun A ↦ matVecMul Q (X A)) θ = matVecMul Q (interpMidSurface N X θ) := by
  simp only [interpMidSurface_apply, EuclideanGeometry.matVecMul_def, map_sum, map_smul]
private lemma discreteMidSurface_rotate (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u uRot : ι × Fin 3 → ℝ)
    (hu : ∀ A, nodalVec uRot A = matVecMul Q (nodalVec u A)) :
    discreteMidSurface N (fun A ↦ matVecMul Q (Xbar A)) uRot =
      fun θ' ↦ matVecMul Q (discreteMidSurface N Xbar u θ') := by
  ext θ' k
  have hnodal : nodalVec uRot = fun A ↦ matVecMul Q (nodalVec u A) := funext hu
  rw [discreteMidSurface_apply, hnodal, interpMidSurface_matVecMul, interpMidSurface_matVecMul,
    ← EuclideanGeometry.matVecMul_add, discreteMidSurface_apply]
/-- `SO(3)` invariance of discretised membrane strain, bending strain, and thickness stretch. -/
theorem discreteKinematics_matVecMul (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQTQ : Qᵀ * Q = 1) (hdet : Q.det = 1)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u uRot : ι × Fin 3 → ℝ)
    (hu : ∀ A, nodalVec uRot A = matVecMul Q (nodalVec u A)) (θ : EuclideanSpace ℝ (Fin 2)) :
    discreteMembraneStrain N (fun A ↦ matVecMul Q (Xbar A)) uRot θ =
        discreteMembraneStrain N Xbar u θ ∧
      discreteBendingStrain N (fun A ↦ matVecMul Q (Xbar A)) uRot θ =
        discreteBendingStrain N Xbar u θ ∧
      discreteThicknessStretch N (fun A ↦ matVecMul Q (Xbar A)) uRot θ =
        discreteThicknessStretch N Xbar u θ := by
  have hxbar : interpMidSurface N (fun A ↦ matVecMul Q (Xbar A)) =
      fun θ' ↦ matVecMul Q (interpMidSurface N Xbar θ') :=
    funext fun θ' ↦ interpMidSurface_matVecMul N Q Xbar θ'
  have hx := discreteMidSurface_rotate N Q Xbar u uRot hu
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteMembraneStrain, hxbar, hx]; exact membraneStrain_matVecMul hQTQ hQTQ _ _ θ
  · rw [discreteBendingStrain, hxbar, hx]; exact bendingStrain_matVecMul hQTQ hQTQ _ _ θ hdet hdet
  · rw [discreteThicknessStretch, hxbar, hx]
    exact areaThicknessStretch_matVecMul hQTQ hQTQ _ _ θ hdet hdet

/-! #### Exact Fréchet variations of discretised membrane and bending strains -/

/-- Continuous linear map `v ↦ ∑ A, N^A_{,α}(θ) v^A` giving the variation of `a_α`. -/
def discreteTangentMap (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2)
    (θ : EuclideanSpace ℝ (Fin 2)) : (ι × Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ A : ι, surfScalarPartial (N A) α θ • nodalVecCLM A
theorem discreteTangentMap_def (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (discreteTangentMap N α θ : (ι × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) =
      fun v ↦ ∑ A : ι, surfScalarPartial (N A) α θ • nodalVec v A := by
  ext v k; simp [discreteTangentMap]
@[simp, grind =] theorem discreteTangentMap_apply (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (v : ι × Fin 3 → ℝ) :
    discreteTangentMap N α θ v = ∑ A : ι, surfScalarPartial (N A) α θ • nodalVec v A := by
  simp [discreteTangentMap]
theorem discreteTangentMap_single [DecidableEq ι] (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (A : ι) (p : Fin 3) :
    discreteTangentMap N α θ (Pi.single (A, p) 1) =
      surfScalarPartial (N A) α θ • EuclideanSpace.single p 1 := by
  rw [discreteTangentMap_apply]; simp [nodalVec_single, smul_ite]
theorem hasFDerivAt_midSurfaceTangent_discreteMidSurface {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u₀ : ι × Fin 3 → ℝ) (α : Fin 2) :
    HasFDerivAt (fun u ↦ midSurfaceTangent (discreteMidSurface N Xbar u) α θ)
      (discreteTangentMap N α θ) u₀ := by
  have hfun : (fun u ↦ midSurfaceTangent (discreteMidSurface N Xbar u) α θ) =
      fun u ↦ midSurfaceTangent (interpMidSurface N Xbar) α θ + discreteTangentMap N α θ u := by
    ext u k; rw [midSurfaceTangent_discreteMidSurface hN Xbar u α, discreteTangentMap_apply]
  rw [hfun]; exact (discreteTangentMap N α θ).hasFDerivAt.const_add _

private def symmTangentBilinCLM (f : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (g : Fin 2 → (ι × Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let h : (ι × Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun v ↦ Matrix.of fun α β ↦
        (1 / 2 : ℝ) * (inner ℝ (f α) (g β v) + inner ℝ (g α v) (f β))
      map_add' := fun v₁ v₂ ↦ by
        ext α β; simp only [Matrix.of_apply, Matrix.add_apply, map_add, inner_add_left,
          inner_add_right]; ring
      map_smul' := fun c v ↦ by
        ext α β; simp only [Matrix.of_apply, Matrix.smul_apply, map_smul, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, smul_eq_mul, RingHom.id_apply]; ring }
  ⟨h, h.continuous_of_finiteDimensional⟩

/-- First Fréchet derivative `D_u ε(u, θ)` of `discreteMembraneStrain` wrt nodal DOFs `u`. -/
def discreteMembraneStrainDeriv (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u : ι × Fin 3 → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  symmTangentBilinCLM (fun α ↦ midSurfaceTangent (discreteMidSurface N Xbar u) α θ)
    (fun α ↦ discreteTangentMap N α θ)
theorem discreteMembraneStrainDeriv_def (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u : ι × Fin 3 → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    (discreteMembraneStrainDeriv N Xbar u θ : (ι × Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) =
      fun v ↦ Matrix.of fun α β ↦ (1 / 2 : ℝ) *
        (inner ℝ (midSurfaceTangent (discreteMidSurface N Xbar u) α θ)
            (discreteTangentMap N β θ v) +
          inner ℝ (discreteTangentMap N α θ v)
            (midSurfaceTangent (discreteMidSurface N Xbar u) β θ)) := by rfl
@[simp, grind =] theorem discreteMembraneStrainDeriv_apply
    (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
    (u : ι × Fin 3 → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (v : ι × Fin 3 → ℝ) (α β : Fin 2) :
    discreteMembraneStrainDeriv N Xbar u θ v α β = (1 / 2 : ℝ) *
      (inner ℝ (midSurfaceTangent (discreteMidSurface N Xbar u) α θ)
          (discreteTangentMap N β θ v) +
        inner ℝ (discreteTangentMap N α θ v)
          (midSurfaceTangent (discreteMidSurface N Xbar u) β θ)) := by rfl

private def membraneSecondDerivCLM (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (w : ι × Fin 3 → ℝ) :
    (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  symmTangentBilinCLM (fun α ↦ discreteTangentMap N α θ w) (fun α ↦ discreteTangentMap N α θ)
private lemma membraneSecondDerivCLM_apply (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (w v : ι × Fin 3 → ℝ) (α β : Fin 2) :
    membraneSecondDerivCLM N θ w v α β =
      (1 / 2 : ℝ) * (inner ℝ (discreteTangentMap N α θ w) (discreteTangentMap N β θ v) +
        inner ℝ (discreteTangentMap N α θ v) (discreteTangentMap N β θ w)) := rfl

/-- Second Fréchet derivative `D²_u ε(u, θ)` of `discreteMembraneStrain` wrt nodal DOFs `u`. -/
def discreteMembraneStrainSecondDeriv (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (ι × Fin 3 → ℝ) →L[ℝ] (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let f1 : (ι × Fin 3 → ℝ) →ₗ[ℝ] ((ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
    { toFun := fun w ↦ membraneSecondDerivCLM N θ w
      map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        ext α β; simp only [add_apply, Matrix.add_apply, membraneSecondDerivCLM_apply, map_add,
          inner_add_left, inner_add_right]; ring
      map_smul' := fun c w ↦ ContinuousLinearMap.ext fun v ↦ by
        ext α β; simp only [smul_apply, Matrix.smul_apply, membraneSecondDerivCLM_apply, map_smul,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, smul_eq_mul,
          RingHom.id_apply]; ring }
  ⟨f1, f1.continuous_of_finiteDimensional⟩
theorem discreteMembraneStrainSecondDeriv_def (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (w : ι × Fin 3 → ℝ) :
    (discreteMembraneStrainSecondDeriv N θ w : (ι × Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) =
      fun v ↦ Matrix.of fun α β ↦ (1 / 2 : ℝ) *
        (inner ℝ (discreteTangentMap N α θ w) (discreteTangentMap N β θ v) +
          inner ℝ (discreteTangentMap N α θ v) (discreteTangentMap N β θ w)) := by rfl
@[simp, grind =] theorem discreteMembraneStrainSecondDeriv_apply
    (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (w v : ι × Fin 3 → ℝ)
    (α β : Fin 2) :
    discreteMembraneStrainSecondDeriv N θ w v α β = (1 / 2 : ℝ) *
      (inner ℝ (discreteTangentMap N α θ w) (discreteTangentMap N β θ v) +
        inner ℝ (discreteTangentMap N α θ v) (discreteTangentMap N β θ w)) := by rfl
theorem discreteMembraneStrainSecondDeriv_comm (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (w v : ι × Fin 3 → ℝ) :
    discreteMembraneStrainSecondDeriv N θ w v = discreteMembraneStrainSecondDeriv N θ v w := by
  ext α β; simp only [discreteMembraneStrainSecondDeriv_apply]; ring

/-- Exact first Fréchet derivative of `discreteMembraneStrain` with respect to `u`. -/
theorem hasFDerivAt_discreteMembraneStrain {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u₀ : ι × Fin 3 → ℝ) :
    HasFDerivAt (fun u ↦ discreteMembraneStrain N Xbar u θ)
      (discreteMembraneStrainDeriv N Xbar u₀ θ) u₀ := by
  let a := fun α u ↦ midSurfaceTangent (discreteMidSurface N Xbar u) α θ
  have ha : ∀ α, HasFDerivAt (a α) (discreteTangentMap N α θ) u₀ := fun α ↦
    hasFDerivAt_midSurfaceTangent_discreteMidSurface hN Xbar u₀ α
  have hcomp : ∀ α β : Fin 2, HasFDerivAt (fun u ↦ discreteMembraneStrain N Xbar u θ α β)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (a α u₀, a β u₀)).comp
        ((discreteTangentMap N α θ).prod (discreteTangentMap N β θ)))) u₀ := fun α β ↦ by
    have hfun : (fun u ↦ discreteMembraneStrain N Xbar u θ α β) = fun u ↦ (1 / 2 : ℝ) *
        (inner ℝ (a α u) (a β u) - midSurfaceMetric2D (interpMidSurface N Xbar) θ α β) := by
      ext u; simp [a, discreteMembraneStrain_apply, membraneStrain_apply, midSurfaceMetric2D_apply]
    rw [hfun]; exact (((ha α).inner ℝ (ha β)).sub_const _).const_mul (1 / 2 : ℝ)
  have hcomp_eval : ∀ (α β : Fin 2) (v : ι × Fin 3 → ℝ),
      (((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (a α u₀, a β u₀)).comp
        ((discreteTangentMap N α θ).prod (discreteTangentMap N β θ)))) v) =
      discreteMembraneStrainDeriv N Xbar u₀ θ v α β := fun α β v ↦ by
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_eq_mul, discreteMembraneStrainDeriv_apply, a]
  have hsum : HasFDerivAt (fun u ↦ ∑ α : Fin 2, ∑ β : Fin 2,
        discreteMembraneStrain N Xbar u θ α β • Matrix.single α β (1 : ℝ))
      (∑ α : Fin 2, ∑ β : Fin 2, (((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (a α u₀, a β u₀)).comp
        ((discreteTangentMap N α θ).prod (discreteTangentMap N β θ)))).smulRight
        (Matrix.single α β (1 : ℝ)))) u₀ :=
    HasFDerivAt.fun_sum fun α _ ↦ HasFDerivAt.fun_sum fun β _ ↦
      (hcomp α β).smul_const (Matrix.single α β (1 : ℝ))
  have hfun_mat : (fun u ↦ discreteMembraneStrain N Xbar u θ) = fun u ↦ ∑ α : Fin 2, ∑ β : Fin 2,
      discreteMembraneStrain N Xbar u θ α β • Matrix.single α β (1 : ℝ) :=
    funext fun u ↦ matrix2_eq_sum_single _
  rw [hfun_mat]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); ext α β
  simp only [FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply,
    ContinuousLinearMap.smulRight_apply, Matrix.smul_apply, smul_eq_mul, hcomp_eval,
    Matrix.single_apply]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two]

/-- Exact directional second Fréchet derivative of `discreteMembraneStrain`. -/
theorem hasFDerivAt_discreteMembraneStrainDeriv {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u₀ v : ι × Fin 3 → ℝ) :
    HasFDerivAt (fun u ↦ discreteMembraneStrainDeriv N Xbar u θ v)
      (discreteMembraneStrainSecondDeriv N θ v) u₀ := by
  let d0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun α β ↦ (1 / 2 : ℝ) *
    (inner ℝ (midSurfaceTangent (interpMidSurface N Xbar) α θ) (discreteTangentMap N β θ v) +
      inner ℝ (discreteTangentMap N α θ v) (midSurfaceTangent (interpMidSurface N Xbar) β θ))
  have hfun : (fun u ↦ discreteMembraneStrainDeriv N Xbar u θ v) =
      fun u ↦ discreteMembraneStrainSecondDeriv N θ v u + d0 := by
    ext u α β
    simp only [Matrix.add_apply, discreteMembraneStrainDeriv_apply,
      discreteMembraneStrainSecondDeriv_apply, midSurfaceTangent_discreteMidSurface hN Xbar u,
      ← discreteTangentMap_apply, inner_add_left, inner_add_right, d0, Matrix.of_apply]; ring
  rw [hfun]; exact (discreteMembraneStrainSecondDeriv N θ v).hasFDerivAt.add_const d0

end

private lemma contDiffAt_inner_euclidean3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y ↦ inner ℝ (f y) (g y)) x := by
  have hcomp : ∀ i : Fin 3, ContDiffAt ℝ m (fun y ↦ f y i * g y i) x := fun i ↦
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp x hf).mul
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp x hg)
  have hfun : (fun y ↦ inner ℝ (f y) (g y)) = fun y ↦ ∑ i : Fin 3, f y i * g y i := by
    ext y; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hfun]; exact ContDiffAt.sum fun i _ ↦ hcomp i

private lemma contDiffAt_crossVec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y ↦ crossVec3 (f y) (g y)) x := by
  rw [contDiffAt_euclidean]; intro i
  have hf_c := contDiffAt_euclidean.mp hf; have hg_c := contDiffAt_euclidean.mp hg
  fin_cases i
  · simpa only [Fin.zero_eta, crossVec3_apply_zero] using
      ((hf_c 1).mul (hg_c 2)).sub ((hf_c 2).mul (hg_c 1))
  · simpa only [Fin.mk_one, crossVec3_apply_one] using
      ((hf_c 2).mul (hg_c 0)).sub ((hf_c 0).mul (hg_c 2))
  · simpa only [Fin.reduceFinMk, crossVec3_apply_two] using
      ((hf_c 0).mul (hg_c 1)).sub ((hf_c 1).mul (hg_c 0))

section
variable {ι : Type*} [Fintype ι]

/-- Entrywise `C²` regularity of `discreteBendingStrain` wrt nodal DOFs `u` when `J(u₀, θ) ≠ 0`. -/
theorem contDiffAt_discreteBendingStrain_entry {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) (α β : Fin 2) :
    ContDiffAt ℝ 2 (fun u ↦ discreteBendingStrain N Xbar u θ α β) u₀ := by
  have hN1 : ∀ A, DifferentiableAt ℝ (N A) θ := fun A ↦ (hN A).differentiableAt (by norm_num)
  have hall : ∀ᶠ θ' in 𝓝 θ, ∀ A, DifferentiableAt ℝ (N A) θ' := Filter.eventually_all.mpr
    fun A ↦ ((hN A).eventually (by norm_num)).mono fun θ' hθ' ↦ hθ'.differentiableAt (by norm_num)
  let a := fun (γ : Fin 2) (u : ι × Fin 3 → ℝ) ↦
    midSurfaceTangent (interpMidSurface N Xbar) γ θ + discreteTangentMap N γ θ u
  have ha_eq : ∀ γ u, midSurfaceTangent (discreteMidSurface N Xbar u) γ θ = a γ u := fun γ u ↦ by
    simp only [a, discreteTangentMap_apply, midSurfaceTangent_discreteMidSurface hN1 Xbar u γ]
  have ha_cd : ∀ γ, ContDiffAt ℝ 2 (a γ) u₀ := fun γ ↦
    contDiffAt_const.add (discreteTangentMap N γ θ).contDiff.contDiffAt
  let secLin : Fin 2 → Fin 2 → (ι × Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun γ δ ↦
    ∑ A : ι, surfScalarPartial (surfScalarPartial (N A) γ) δ θ • nodalVecCLM A
  let da := fun (γ δ : Fin 2) (u : ι × Fin 3 → ℝ) ↦
    surfPartial (midSurfaceTangent (interpMidSurface N Xbar) γ) δ θ + secLin γ δ u
  have hda_eq : ∀ γ δ u, surfPartial (midSurfaceTangent (discreteMidSurface N Xbar u) γ) δ θ =
      da γ δ u := fun γ δ u ↦ by
    have hev : midSurfaceTangent (discreteMidSurface N Xbar u) γ =ᶠ[𝓝 θ]
        fun θ' ↦ midSurfaceTangent (interpMidSurface N Xbar) γ θ' +
          interpMidSurface (fun A θ'' ↦ surfScalarPartial (N A) γ θ'') (nodalVec u) θ' :=
      hall.mono fun θ' hθ' ↦ by
        rw [midSurfaceTangent_discreteMidSurface hθ' Xbar u γ]; simp only [interpMidSurface_apply]
    have hdiff_bar : DifferentiableAt ℝ (midSurfaceTangent (interpMidSurface N Xbar) γ) θ :=
      diffAt_midSurfaceTangent_of_contDiffAt_two (contDiffAt_interpMidSurface hN Xbar) γ
    have hd_part : ∀ A, DifferentiableAt ℝ (fun θ' ↦ surfScalarPartial (N A) γ θ') θ :=
        fun A ↦ by
      have hD : DifferentiableAt ℝ (fderiv ℝ (N A)) θ :=
        ((hN A).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      simpa only [surfScalarPartial_def] using hD.clm_apply (differentiableAt_const _)
    rw [surfPartial_def, hev.fderiv_eq, fderiv_fun_add hdiff_bar
      (differentiableAt_interpMidSurface hd_part (nodalVec u)), add_apply,
      ← surfPartial_def, ← surfPartial_def, surfPartial_interpMidSurface hd_part (nodalVec u) δ]
    simp [da, secLin]
  have hda_cd : ContDiffAt ℝ 2 (da α β) u₀ :=
    contDiffAt_const.add (secLin α β).contDiff.contDiffAt
  let c := fun u ↦ crossVec3 (a 0 u) (a 1 u)
  have hc_cd : ContDiffAt ℝ 2 c u₀ := contDiffAt_crossVec3 (ha_cd 0) (ha_cd 1)
  have hc_ne : c u₀ ≠ 0 := by
    rw [← norm_ne_zero_iff]; rw [midSurfaceJacobian_def] at hJ; simpa only [c, ha_eq] using hJ
  have hn_cd : ContDiffAt ℝ 2 (fun u ↦ midSurfaceNormal (discreteMidSurface N Xbar u) θ) u₀ := by
    have hn_eq : (fun u ↦ midSurfaceNormal (discreteMidSurface N Xbar u) θ) =
        fun u ↦ ‖c u‖⁻¹ • c u := by
      ext u k; simp [midSurfaceNormal_def, midSurfaceJacobian_def, c, ha_eq]
    rw [hn_eq]; exact ((hc_cd.norm ℝ hc_ne).inv (norm_ne_zero_iff.mpr hc_ne)).smul hc_cd
  have hfun : (fun u ↦ discreteBendingStrain N Xbar u θ α β) = fun u ↦
      -inner ℝ (da α β u) (midSurfaceNormal (discreteMidSurface N Xbar u) θ) +
        secondFundamentalForm (interpMidSurface N Xbar) θ α β := by
    ext u; simp [discreteBendingStrain_apply, bendingStrain_apply, secondFundamentalForm_apply,
      hda_eq]
  rw [hfun]; exact (contDiffAt_inner_euclidean3 hda_cd hn_cd).neg.add contDiffAt_const

/-- `C²` regularity of `discreteBendingStrain` wrt nodal DOFs `u` when `J(u₀, θ) ≠ 0`. -/
theorem contDiffAt_discreteBendingStrain {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) :
    ContDiffAt ℝ 2 (fun u ↦ discreteBendingStrain N Xbar u θ) u₀ := by
  have hfun : (fun u ↦ discreteBendingStrain N Xbar u θ) = fun u ↦ ∑ α : Fin 2, ∑ β : Fin 2,
      discreteBendingStrain N Xbar u θ α β • Matrix.single α β (1 : ℝ) :=
    funext fun u ↦ matrix2_eq_sum_single _
  rw [hfun]
  exact ContDiffAt.sum fun α _ ↦ ContDiffAt.sum fun β _ ↦
    (contDiffAt_discreteBendingStrain_entry hN Xbar hJ α β).smul contDiffAt_const
/-- Hessian symmetry (`IsSymmSndFDerivAt`) of `discreteBendingStrain` wrt nodal DOFs `u`. -/
theorem isSymmSndFDerivAt_discreteBendingStrain {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) :
    IsSymmSndFDerivAt ℝ (fun u ↦ discreteBendingStrain N Xbar u θ) u₀ :=
  (contDiffAt_discreteBendingStrain hN Xbar hJ).isSymmSndFDerivAt (by norm_num)
theorem fderiv_fderiv_discreteBendingStrain_comm {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) (v w : ι × Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ fun u ↦ discreteBendingStrain N Xbar u θ) u₀ v w =
      fderiv ℝ (fderiv ℝ fun u ↦ discreteBendingStrain N Xbar u θ) u₀ w v :=
  (isSymmSndFDerivAt_discreteBendingStrain hN Xbar hJ).eq v w

end

end

end Papers.arxiv_2606_30674

end
