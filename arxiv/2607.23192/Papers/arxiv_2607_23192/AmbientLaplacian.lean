module

public import PaperLib.Geometry.Riemannian.GaussEquation
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ambient Connection Laplacian, Gauss–Weingarten Decomposition, and Diffusion Generators

Under standard Lean axioms, this module formalizes Section 3 of Alvaro Almeida Gomez and
Jorge Duque Franco, *Data-Driven Diffusion Processes on Differential Forms via the Projected
Ambient Connection Laplacian* (`arXiv:2607.23192`).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Real Set
  Topology
open scoped Bundle ContDiff Convolution InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_2607_23192.AmbientDiffusion

/-! ### 1. Ambient connection Laplacian on trivial bundles -/

private theorem cmdiff_trivial_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    CMDiff ∞ (T% (f : Π y : M, Bundle.Trivial M F y)) := fun y ↦ by
  simp only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply]
  exact hf y

section AmbientConnectionLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **ambient connection Laplacian** $\Delta_{\bar{\nabla}} f = \mathrm{tr}_g(\bar{\nabla}^2 f)$
of a map $f : M \to F$ viewed as a section of the trivial bundle $M \times F$ equipped with the
canonical flat connection $\bar{\nabla}$ (`CovariantDerivative.trivial`) and the Levi-Civita
connection $\nabla$ on $TM$. Since `CovariantDerivative.roughLaplacian` is
$-\mathrm{tr}_g \nabla^2$, this equals its negation. -/
def ambientConnectionLaplacian (f : M → F) (x : M) : F :=
  -(CovariantDerivative.trivial (I := I) (M := M) F).roughLaplacian
    (CovariantDerivative.leviCivitaConnection I M) f x

/-- The **ambient rough Laplacian**
$\bar{\nabla}^*\bar{\nabla} f = -\mathrm{tr}_g(\bar{\nabla}^2 f)$ on the trivial bundle
$M \times F$ (the positive-semidefinite geometric sign convention, equal to
`-ambientConnectionLaplacian I f x`). -/
def ambientRoughLaplacian (f : M → F) (x : M) : F :=
  (CovariantDerivative.trivial (I := I) (M := M) F).roughLaplacian
    (CovariantDerivative.leviCivitaConnection I M) f x

/-- Unfolding identity for `ambientConnectionLaplacian`. -/
theorem ambientConnectionLaplacian_def (f : M → F) (x : M) :
    ambientConnectionLaplacian I f x =
      -(CovariantDerivative.trivial (I := I) (M := M) F).roughLaplacian
        (CovariantDerivative.leviCivitaConnection I M) f x := by
  rfl

/-- Unfolding identity for `ambientRoughLaplacian`. -/
theorem ambientRoughLaplacian_def (f : M → F) (x : M) :
    ambientRoughLaplacian I f x =
      (CovariantDerivative.trivial (I := I) (M := M) F).roughLaplacian
        (CovariantDerivative.leviCivitaConnection I M) f x := by
  rfl

@[simp]
theorem ambientRoughLaplacian_eq_neg_ambientConnectionLaplacian (f : M → F) (x : M) :
    ambientRoughLaplacian I f x = -ambientConnectionLaplacian I f x := by
  rw [ambientRoughLaplacian_def, ambientConnectionLaplacian_def, neg_neg]

/-- Orthonormal-basis trace formula for `ambientConnectionLaplacian`:
$\Delta_{\bar{\nabla}} f(x) = \sum_i (\bar{\nabla}^2 f)_x(b_i, b_i)$. -/
theorem ambientConnectionLaplacian_eq_sum (f : M → F) (x : M) {ι₀ : Type*} [Fintype ι₀]
    (b : OrthonormalBasis ι₀ ℝ (TangentSpace I x)) :
    ambientConnectionLaplacian I f x =
      ∑ i, (CovariantDerivative.trivial (I := I) (M := M) F).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) f x (b i) (b i) := by
  rw [ambientConnectionLaplacian_def, roughLaplacian_eq_sum _ _ f x b, neg_neg]

/-- Orthonormal-basis trace formula for `ambientRoughLaplacian`:
$\bar{\nabla}^*\bar{\nabla} f(x) = -\sum_i (\bar{\nabla}^2 f)_x(b_i, b_i)$. -/
theorem ambientRoughLaplacian_eq_sum (f : M → F) (x : M) {ι₀ : Type*} [Fintype ι₀]
    (b : OrthonormalBasis ι₀ ℝ (TangentSpace I x)) :
    ambientRoughLaplacian I f x =
      -∑ i, (CovariantDerivative.trivial (I := I) (M := M) F).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) f x (b i) (b i) :=
  roughLaplacian_eq_sum _ _ f x b

@[simp]
theorem ambientConnectionLaplacian_zero (x : M) :
    ambientConnectionLaplacian I (0 : M → F) x = 0 := by
  rw [ambientConnectionLaplacian_def, roughLaplacian_zero, neg_zero]

theorem ambientRoughLaplacian_zero (x : M) :
    ambientRoughLaplacian I (0 : M → F) x = 0 :=
  roughLaplacian_zero _ _ x

/-- Additivity of `ambientConnectionLaplacian` on smooth maps $M \to F$. -/
theorem ambientConnectionLaplacian_add {f g : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) (x : M) :
    ambientConnectionLaplacian I (f + g) x =
      ambientConnectionLaplacian I f x + ambientConnectionLaplacian I g x := by
  rw [ambientConnectionLaplacian_def, ambientConnectionLaplacian_def,
    ambientConnectionLaplacian_def,
    roughLaplacian_add _ _ (cmdiff_trivial_section hf) (cmdiff_trivial_section hg) x, neg_add]

/-- Scalar homogeneity of `ambientConnectionLaplacian`. -/
@[simp]
theorem ambientConnectionLaplacian_smul (c : ℝ) (f : M → F) (x : M) :
    ambientConnectionLaplacian I (c • f) x = c • ambientConnectionLaplacian I f x := by
  rw [ambientConnectionLaplacian_def, ambientConnectionLaplacian_def,
    roughLaplacian_const_smul, smul_neg]

/-- Negation equivariance of `ambientConnectionLaplacian`. -/
@[simp]
theorem ambientConnectionLaplacian_neg (f : M → F) (x : M) :
    ambientConnectionLaplacian I (-f) x = -ambientConnectionLaplacian I f x := by
  rw [ambientConnectionLaplacian_def, ambientConnectionLaplacian_def, roughLaplacian_neg]

/-- Subtraction preservation for `ambientConnectionLaplacian` on smooth maps $M \to F$. -/
theorem ambientConnectionLaplacian_sub {f g : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) (x : M) :
    ambientConnectionLaplacian I (f - g) x =
      ambientConnectionLaplacian I f x - ambientConnectionLaplacian I g x := by
  rw [ambientConnectionLaplacian_def, ambientConnectionLaplacian_def,
    ambientConnectionLaplacian_def,
    roughLaplacian_sub _ _ (cmdiff_trivial_section hf) (cmdiff_trivial_section hg) x]
  abel

/-- A continuous linear map $L : F \to_L[\mathbb{R}] G$ commutes with the trivial-bundle second
covariant derivative of any smooth map $f : M \to F$. -/
theorem map_secondCovariantDerivative_trivial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (x : M)
    (u v : TangentSpace I x) :
    L ((CovariantDerivative.trivial (I := I) (M := M) F).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) f x u v) =
      (CovariantDerivative.trivial (I := I) (M := M) G).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) (L ∘ f) x u v := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hf_sec := cmdiff_trivial_section hf
  have hLf : ContMDiff I 𝓘(ℝ, G) ∞ (L ∘ f) := L.contDiff.contMDiff.comp hf
  have hLf_sec := cmdiff_trivial_section hLf
  rw [secondCovariantDerivative_apply _ _ hf_sec x hY u,
    secondCovariantDerivative_apply _ _ hLf_sec x hY u]
  simp only [trivial_apply, map_sub]
  have hfd : ∀ y, MDifferentiableAt I 𝓘(ℝ, F) f y := fun y ↦ (hf y).mdifferentiableAt (by simp)
  have h1 : (fun y ↦ mvfderiv I (L ∘ f) y (Y y)) = (L ∘ fun y ↦ mvfderiv I f y (Y y)) :=
    funext fun y ↦ L.mvfderiv_comp_apply (hfd y) (Y y)
  have hdfY : ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (Y y)) :=
    (hf.contMDiff_mvfderiv_apply le_rfl).comp hY
  rw [h1, L.mvfderiv_comp_apply (hfd x),
    L.mvfderiv_comp_apply ((hdfY x).mdifferentiableAt (by simp)) u]

/-- A continuous linear map $L : F \to_L[\mathbb{R}] G$ commutes with
`ambientConnectionLaplacian` on smooth maps $f : M \to F$. -/
theorem map_ambientConnectionLaplacian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (x : M) :
    L (ambientConnectionLaplacian I f x) = ambientConnectionLaplacian I (L ∘ f) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [ambientConnectionLaplacian_eq_sum I f x b, ambientConnectionLaplacian_eq_sum I (L ∘ f) x b,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_secondCovariantDerivative_trivial I L hf x (b i) (b i)

/-- **Componentwise evaluation of the ambient connection Laplacian.** For a smooth map
$f : M \to \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota_0$ on a Riemannian manifold $M$, the $i$-th
coordinate of $\Delta_{\bar{\nabla}} f(x)$ equals the scalar Laplace–Beltrami operator
$\Delta_M(f_i)(x)$. -/
theorem ambientConnectionLaplacian_apply_coord
    {ι₀ : Type*} [Fintype ι₀] {f : M → EuclideanSpace ℝ ι₀}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι₀) ∞ f) (x : M) (i : ι₀) :
    ambientConnectionLaplacian I f x i =
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ f y i) x := by
  let proj_i : EuclideanSpace ℝ ι₀ →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj := map_ambientConnectionLaplacian I proj_i hf x
  have hfi : ContMDiff I 𝓘(ℝ) ∞ (proj_i ∘ f) := proj_i.contDiff.contMDiff.comp hf
  rw [ambientConnectionLaplacian_def I (proj_i ∘ f) x, roughLaplacian_trivial hfi x,
    neg_neg] at hproj
  exact hproj

end AmbientConnectionLaplacian

/-! ### 2. Gauss–Weingarten decomposition of the projected ambient connection Laplacian -/

section TangentProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Orthogonal projection `tangentProj I ι x` from the ambient Euclidean space $\mathbb{R}^n$
onto the tangent subspace $\mathrm{range}(d\iota_x) \subset \mathbb{R}^n$. -/
def tangentProj {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (x : M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.range (mvfderiv I ι x).toLinearMap).starProjection

/-- Unfolding identity for `tangentProj`. -/
theorem tangentProj_def {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (x : M) :
    tangentProj I ι x =
      (LinearMap.range (mvfderiv I ι x).toLinearMap).starProjection := by
  rfl

theorem tangentProj_mvfderiv_self {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (x : M)
    (v : TangentSpace I x) :
    tangentProj I ι x (mvfderiv I ι x v) = mvfderiv I ι x v :=
  Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ v)

theorem inner_tangentProj_mvfderiv {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (x : M)
    (z : EuclideanSpace ℝ (Fin n)) (w : TangentSpace I x) :
    ⟪tangentProj I ι x z, mvfderiv I ι x w⟫_ℝ = ⟪z, mvfderiv I ι x w⟫_ℝ := by
  have h := Submodule.starProjection_inner_eq_zero z (mvfderiv I ι x w)
    (LinearMap.mem_range_self (mvfderiv I ι x).toLinearMap w)
  rw [inner_sub_left] at h
  rw [tangentProj_def]
  linarith

end TangentProjection

section GaussWeingarten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **shape operator** $S_\nu : T_x M \to T_x M$ associated with an ambient vector
$\nu \in \mathbb{R}^n$, characterized by
$\langle S_\nu u, v \rangle_g = \langle \mathrm{II}_x(u, v), \nu \rangle_{\mathbb{R}^n}$. -/
def shapeOp [IsManifold I 2 M] {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (x : M)
    (ν : EuclideanSpace ℝ (Fin n)) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u :=
    ∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i), ν⟫_ℝ •
      stdOrthonormalBasis ℝ (TangentSpace I x) i
  map_add' u₁ u₂ := by
    simp only [TauCeti.Manifold.secondFundamentalForm_add_left, inner_add_left, add_smul,
      Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [TauCeti.Manifold.secondFundamentalForm_smul_left, real_inner_smul_left, mul_smul,
      ← Finset.smul_sum, RingHom.id_apply]

/-- Defining inner-product characterization of `shapeOp`: for a `C²` map $\iota$ at $x$,
$\langle S_\nu u, v \rangle_g = \langle \mathrm{II}_x(u, v), \nu \rangle_{\mathbb{R}^n}$. -/
@[simp]
theorem inner_shapeOp_eq_inner_secondFundamentalForm [IsManifold I 2 M] {n : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} {x : M}
    (hι : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ι x)
    (ν : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace I x) :
    ⟪shapeOp I ι x ν u, v⟫_ℝ =
      ⟪TauCeti.Manifold.secondFundamentalForm I ι x u v, ν⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let L : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ TauCeti.Manifold.secondFundamentalForm I ι x u w
      map_add' := TauCeti.Manifold.secondFundamentalForm_add_right I hι u
      map_smul' := fun c w ↦ TauCeti.Manifold.secondFundamentalForm_smul_right I hι c u w }
  have hII : TauCeti.Manifold.secondFundamentalForm I ι x u v =
      ∑ i, ⟪b i, v⟫_ℝ • TauCeti.Manifold.secondFundamentalForm I ι x u (b i) := by
    have h1 := congrArg L (b.sum_repr' v).symm
    rw [map_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ L.map_smul _ _)
  change ⟪∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x u (b i), ν⟫_ℝ • b i, v⟫_ℝ = _
  rw [sum_inner, hII, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, mul_comm]

/-- Self-adjointness (symmetry) of the shape operator $S_\nu$ on $(T_x M, g)$. -/
theorem shapeOp_isSymmetric [IsManifold I 2 M] {n : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} {x : M}
    (hι : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ι x)
    (ν : EuclideanSpace ℝ (Fin n)) :
    (shapeOp I ι x ν).IsSymmetric := fun u v ↦ by
  change ⟪shapeOp I ι x ν u, v⟫_ℝ = ⟪u, shapeOp I ι x ν v⟫_ℝ
  rw [inner_shapeOp_eq_inner_secondFundamentalForm I hι,
    real_inner_comm (shapeOp I ι x ν v) u, inner_shapeOp_eq_inner_secondFundamentalForm I hι,
    TauCeti.Manifold.secondFundamentalForm_symm I hι]

/-- The **extrinsic curvature operator** $\mathcal{A}_x : T_x M \to T_x M$ determined by the
second fundamental form, characterized by
$\langle \mathcal{A}_x u, v \rangle_g = \sum_i \langle \mathrm{II}_x(b_i, u),
\mathrm{II}_x(b_i, v) \rangle_{\mathbb{R}^n}$ for any orthonormal basis $b$ of $T_x M$. -/
def extrinsicCurvOp [IsManifold I 2 M] {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u :=
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    ∑ j, (∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x u (b i),
      TauCeti.Manifold.secondFundamentalForm I ι x (b j) (b i)⟫_ℝ) • b j
  map_add' u₁ u₂ := by
    simp only [TauCeti.Manifold.secondFundamentalForm_add_left, inner_add_left,
      Finset.sum_add_distrib, add_smul]
  map_smul' c u := by
    simp only [TauCeti.Manifold.secondFundamentalForm_smul_left, real_inner_smul_left,
      ← Finset.mul_sum, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- Orthonormal-basis inner-product formula for `extrinsicCurvOp`: for any orthonormal basis `b`
of $T_x M$ and any `C²` map $\iota$ at $x$,
$\langle \mathcal{A}_x u, v \rangle_g = \sum_i \langle \mathrm{II}_x(b_i, u),
\mathrm{II}_x(b_i, v) \rangle_{\mathbb{R}^n}$. -/
theorem inner_extrinsicCurvOp [IsManifold I 2 M] {n : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} {x : M}
    (hι : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ι x)
    {ι₀ : Type*} [Fintype ι₀] (b : OrthonormalBasis ι₀ ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ⟪extrinsicCurvOp I ι x u, v⟫_ℝ =
      ∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
        TauCeti.Manifold.secondFundamentalForm I ι x (b i) v⟫_ℝ := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I x)
  let hlin (z : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ TauCeti.Manifold.secondFundamentalForm I ι x z w
      map_add' := TauCeti.Manifold.secondFundamentalForm_add_right I hι z
      map_smul' := fun c w ↦ TauCeti.Manifold.secondFundamentalForm_smul_right I hι c z w }
  have hv_II (w : TangentSpace I x) :
      TauCeti.Manifold.secondFundamentalForm I ι x w v =
        ∑ j, ⟪b₀ j, v⟫_ℝ • TauCeti.Manifold.secondFundamentalForm I ι x w (b₀ j) := by
    have h1 := congrArg (hlin w) (b₀.sum_repr' v).symm
    rw [map_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun j _ ↦ (hlin w).map_smul _ _)
  have step1 : ⟪extrinsicCurvOp I ι x u, v⟫_ℝ =
      ∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b₀ i) u,
        TauCeti.Manifold.secondFundamentalForm I ι x (b₀ i) v⟫_ℝ := by
    change ⟪∑ j, (∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x u (b₀ i),
      TauCeti.Manifold.secondFundamentalForm I ι x (b₀ j) (b₀ i)⟫_ℝ) • b₀ j, v⟫_ℝ = _
    rw [sum_inner]
    simp only [real_inner_smul_left]
    calc ∑ j, (∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x u (b₀ i),
          TauCeti.Manifold.secondFundamentalForm I ι x (b₀ j) (b₀ i)⟫_ℝ) * ⟪b₀ j, v⟫_ℝ
        = ∑ i, ∑ j, ⟪b₀ j, v⟫_ℝ * ⟪TauCeti.Manifold.secondFundamentalForm I ι x u (b₀ i),
            TauCeti.Manifold.secondFundamentalForm I ι x (b₀ j) (b₀ i)⟫_ℝ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b₀ i) u,
            TauCeti.Manifold.secondFundamentalForm I ι x (b₀ i) v⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TauCeti.Manifold.secondFundamentalForm_symm I hι (b₀ i) u,
            hv_II (b₀ i), inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_right,
            TauCeti.Manifold.secondFundamentalForm_symm I hι (b₀ i) (b₀ j)]
  rw [step1]
  let hlinL (z : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ TauCeti.Manifold.secondFundamentalForm I ι x w z
      map_add' := fun w₁ w₂ ↦ TauCeti.Manifold.secondFundamentalForm_add_left I ι x w₁ w₂ z
      map_smul' := fun c w ↦ TauCeti.Manifold.secondFundamentalForm_smul_left I ι x c w z }
  have hchg (i₀) : TauCeti.Manifold.secondFundamentalForm I ι x (b₀ i₀) =
      fun z ↦ ∑ i, ⟪b i, b₀ i₀⟫_ℝ • TauCeti.Manifold.secondFundamentalForm I ι x (b i) z := by
    funext z
    have h1 := congrArg (hlinL z) (b.sum_repr' (b₀ i₀)).symm
    rw [map_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ (hlinL z).map_smul _ _)
  simp_rw [hchg]
  calc ∑ x_1, ⟪∑ i, ⟪b i, b₀ x_1⟫_ℝ • TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
        ∑ i, ⟪b i, b₀ x_1⟫_ℝ • TauCeti.Manifold.secondFundamentalForm I ι x (b i) v⟫_ℝ
      = ∑ x_1, ∑ i, ∑ j, (⟪b i, b₀ x_1⟫_ℝ * ⟪b j, b₀ x_1⟫_ℝ) *
          ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
            TauCeti.Manifold.secondFundamentalForm I ι x (b j) v⟫_ℝ := by
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
    _ = ∑ i, ∑ j, (∑ x_1, ⟪b i, b₀ x_1⟫_ℝ * ⟪b₀ x_1, b j⟫_ℝ) *
          ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
            TauCeti.Manifold.secondFundamentalForm I ι x (b j) v⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [real_inner_comm (b j) (b₀ x_1)]
    _ = ∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
          TauCeti.Manifold.secondFundamentalForm I ι x (b i) v⟫_ℝ := by
        classical
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum_ij (j : ι₀) :
            ∑ x_1, ⟪b i, b₀ x_1⟫_ℝ * ⟪b₀ x_1, b j⟫_ℝ = if i = j then 1 else 0 := by
          rw [b₀.sum_inner_mul_inner]
          exact orthonormal_iff_ite.mp b.orthonormal i j
        simp_rw [hsum_ij, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Normal-frame representation of the extrinsic curvature operator:** for any orthonormal basis
$\nu$ of the normal space $(\mathrm{range}(d\iota_x))^\perp$,
$\mathcal{A}_x = \sum_\alpha S_{\nu_\alpha}^2$. -/
theorem extrinsicCurvOp_eq_sum_shapeOp_sq [IsManifold I 2 M] {n : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} {x : M}
    (hι : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ι x)
    {κ : Type*} [Fintype κ]
    (ν : OrthonormalBasis κ ℝ
      (LinearMap.range (mvfderiv I ι x).toLinearMap)ᗮ) :
    extrinsicCurvOp I ι x = ∑ α, (shapeOp I ι x (ν α : EuclideanSpace ℝ (Fin n))) ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_extrinsicCurvOp I hι b u v, LinearMap.sum_apply, sum_inner]
  calc ∑ i, ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
        TauCeti.Manifold.secondFundamentalForm I ι x (b i) v⟫_ℝ
      = ∑ i, ∑ α, ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
          (ν α : EuclideanSpace ℝ (Fin n))⟫_ℝ *
            ⟪(ν α : EuclideanSpace ℝ (Fin n)),
              TauCeti.Manifold.secondFundamentalForm I ι x (b i) v⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let IIu : (LinearMap.range (mvfderiv I ι x).toLinearMap)ᗮ :=
          ⟨TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
            TauCeti.Manifold.secondFundamentalForm_mem_orthogonal_range I ι x (b i) u⟩
        let IIv : (LinearMap.range (mvfderiv I ι x).toLinearMap)ᗮ :=
          ⟨TauCeti.Manifold.secondFundamentalForm I ι x (b i) v,
            TauCeti.Manifold.secondFundamentalForm_mem_orthogonal_range I ι x (b i) v⟩
        simpa [IIu, IIv] using (ν.sum_inner_mul_inner IIu IIv).symm
    _ = ∑ α, ∑ i, ⟪shapeOp I ι x (ν α) u, b i⟫_ℝ * ⟪b i, shapeOp I ι x (ν α) v⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) u,
            (ν α : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪shapeOp I ι x (ν α) u, b i⟫_ℝ := by
          rw [TauCeti.Manifold.secondFundamentalForm_symm I hι (b i) u,
            ← inner_shapeOp_eq_inner_secondFundamentalForm I hι]
        have h2 : ⟪(ν α : EuclideanSpace ℝ (Fin n)),
            TauCeti.Manifold.secondFundamentalForm I ι x (b i) v⟫_ℝ =
            ⟪b i, shapeOp I ι x (ν α) v⟫_ℝ := by
          rw [real_inner_comm (TauCeti.Manifold.secondFundamentalForm I ι x (b i) v) (ν α),
            TauCeti.Manifold.secondFundamentalForm_symm I hι (b i) v,
            ← inner_shapeOp_eq_inner_secondFundamentalForm I hι (ν α) v (b i),
            real_inner_comm (b i) (shapeOp I ι x (ν α) v)]
        rw [h1, h2]
    _ = ∑ α, ⟪((shapeOp I ι x (ν α)) ^ 2) u, v⟫_ℝ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [b.sum_inner_mul_inner, sq, mul_apply_eq_comp,
          shapeOp_isSymmetric I hι (ν α) ((shapeOp I ι x (ν α)) u) v]

/-- Global smooth extension of a tangent vector $u \in T_x M$ with vanishing Levi-Civita covariant
derivative at $x$. -/
private theorem exists_contMDiff_section_parallel_at
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) (u : TangentSpace I x) :
    ∃ Y : ∀ y : M, TangentSpace I y, CMDiff ∞ (T% Y) ∧ Y x = u ∧
      CovariantDerivative.leviCivitaConnection I M Y x = 0 := by
  obtain ⟨r, _, hnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) x
  let U := Metric.ball (0 : TangentSpace I x) r
  have hU_nhds : TauCeti.Manifold.riemannianExp I M x '' U ∈ 𝓝 x :=
    hnorm.isOpen_image.mem_nhds hnorm.self_mem_image
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hU_nhds
  let Yloc : ∀ y : M, TangentSpace I y := TauCeti.Manifold.normalCoordinateField I M x U u
  let Y : ∀ y : M, TangentSpace I y := (ρ : M → ℝ) • Yloc
  have hY : CMDiff ∞ (T% Y) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hnorm.isOpen_image hρ_supp
      (hnorm.contMDiffOn_normalCoordinateField u)
  have hY_ev : Y =ᶠ[𝓝 x] Yloc := by
    filter_upwards [ρ.eventuallyEq_one] with y hy
    change (ρ : M → ℝ) y • Yloc y = Yloc y
    rw [hy, Pi.one_apply, one_smul]
  refine ⟨Y, hY, (hY_ev.eq_of_nhds).trans (hnorm.normalCoordinateField_self u), ?_⟩
  rw [(CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq
      (hY.mdifferentiable (by simp) x)
      (hnorm.mdifferentiableAt_normalCoordinateField u hnorm.self_mem_image)
      univ_mem hY_ev,
    hnorm.leviCivitaConnection_normalCoordinateField_self u]

private theorem inner_mvfderiv_secondFundamentalForm_eq
    [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    {X Y W : ∀ y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W))
    (x : M) (u : TangentSpace I x)
    (hN_md : MDiffAt (fun y ↦ TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)) x) :
    ⟪mvfderiv I (fun y ↦ TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)) x u,
      mvfderiv I ι x (W x)⟫_ℝ =
      -⟪TauCeti.Manifold.secondFundamentalForm I ι x (Y x) (X x),
        TauCeti.Manifold.secondFundamentalForm I ι x u (W x)⟫_ℝ := by
  let lc := CovariantDerivative.leviCivitaConnection I M
  have hι2 := hι.of_le (r' := 2) (by norm_num)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
  have hdιW_cmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun y ↦ mvfderiv I ι y (W y)) :=
    (hι.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp hW
  have hdιW_md : MDiffAt (fun y ↦ mvfderiv I ι y (W y)) x :=
    (hdιW_cmd x).mdifferentiableAt (by simp)
  have hprod := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hN_md hdιW_md u
  have horth_zero :
      (fun y ↦ ⟪TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y),
        mvfderiv I ι y (W y)⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ TauCeti.Manifold.inner_secondFundamentalForm_mvfderiv_eq_zero I ι y
      (Y y) (X y) (W y)
  rw [horth_zero, mvfderiv_const, zero_apply] at hprod
  have hDW_eq : mvfderiv I (fun y ↦ mvfderiv I ι y (W y)) x u =
      mvfderiv I ι x (lc W x u) + TauCeti.Manifold.secondFundamentalForm I ι x u (W x) := by
    rw [TauCeti.Manifold.secondFundamentalForm_eq_sub_leviCivita I hι2 hWd u]
    abel
  rw [hDW_eq, inner_add_right,
    TauCeti.Manifold.inner_secondFundamentalForm_mvfderiv_eq_zero I ι x (Y x) (X x) (lc W x u),
    zero_add] at hprod
  linarith

private theorem secondCovariantDerivative_trivial_mvfderiv_eq
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (x : M) (u : TangentSpace I x) :
    ∃ Y : ∀ y : M, TangentSpace I y,
      CMDiff ∞ (T% Y) ∧ Y x = u ∧
      (CovariantDerivative.leviCivitaConnection I M).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) X x u u =
        CovariantDerivative.leviCivitaConnection I M
          (fun y ↦ CovariantDerivative.leviCivitaConnection I M X y (Y y)) x u ∧
      ((CovariantDerivative.trivial (I := I) (M := M)
        (EuclideanSpace ℝ (Fin n))).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M)
        (fun y ↦ mvfderiv I ι y (X y)) x u u =
        mvfderiv I
          (fun y ↦ mvfderiv I ι y (CovariantDerivative.leviCivitaConnection I M X y (Y y))) x u +
          mvfderiv I (fun y ↦ TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)) x u) := by
  set lc := CovariantDerivative.leviCivitaConnection I M
  set triv := CovariantDerivative.trivial (I := I) (M := M) (EuclideanSpace ℝ (Fin n))
  have hι2 := hι.of_le (r' := 2) (by norm_num)
  obtain ⟨Y, hY, hYx, hlcY⟩ := exists_contMDiff_section_parallel_at I x u
  have hlcY_x : lc Y x u = 0 := by rw [hlcY, zero_apply]
  have hXd : ∀ y, MDiffAt (T% X) y := fun y ↦ hX.mdifferentiable (by simp) y
  let f : M → EuclideanSpace ℝ (Fin n) := fun y ↦ mvfderiv I ι y (X y)
  have hf_cmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f :=
    (hι.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp hX
  have hsec_triv := secondCovariantDerivative_apply triv lc (cmdiff_trivial_section hf_cmd) x hY u
  rw [hYx, hlcY_x, map_zero, sub_zero] at hsec_triv
  dsimp only [triv] at hsec_triv
  simp only [trivial_apply] at hsec_triv
  have hsec_lc := secondCovariantDerivative_apply lc lc hX x hY u
  rw [hYx, hlcY_x, map_zero, sub_zero] at hsec_lc
  let Tpart : M → EuclideanSpace ℝ (Fin n) := fun y ↦ mvfderiv I ι y (lc X y (Y y))
  let Npart : M → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)
  have hDf_eq : (fun y ↦ mvfderiv I f y (Y y)) = Tpart + Npart := by
    funext y
    change mvfderiv I (fun z ↦ mvfderiv I ι z (X z)) y (Y y) =
      mvfderiv I ι y (lc X y (Y y)) + TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)
    rw [TauCeti.Manifold.secondFundamentalForm_eq_sub_leviCivita I hι2 (hXd y) (Y y)]
    abel
  have hlcXY_cmd : CMDiff ∞ (T% (fun y ↦ lc X y (Y y))) := lc.contMDiff_apply hY hX
  have hTpart_md : MDiffAt Tpart x :=
    (((hι.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp hlcXY_cmd) x).mdifferentiableAt (by simp)
  have hDf_md : MDiffAt (fun y ↦ mvfderiv I f y (Y y)) x :=
    (((hf_cmd.contMDiff_mvfderiv_apply le_rfl).comp hY) x).mdifferentiableAt (by simp)
  have hNpart_md : MDiffAt Npart x := by
    have hsub : Npart = (fun y ↦ mvfderiv I f y (Y y)) - Tpart := by
      funext y
      change Npart y = mvfderiv I f y (Y y) - Tpart y
      rw [congrFun hDf_eq y, Pi.add_apply, add_sub_cancel_left]
    rw [hsub]
    exact hDf_md.sub hTpart_md
  refine ⟨Y, hY, hYx, hsec_lc, ?_⟩
  rw [hsec_triv, hDf_eq, mvfderiv_add hTpart_md hNpart_md, add_apply]

/-- **Pointwise Gauss–Weingarten identity for the second covariant derivative of a pushed-forward
tangent vector field.** For a $C^\infty$ isometric immersion $\iota : M \to \mathbb{R}^n$ on a
boundaryless Hausdorff smooth Riemannian manifold $M$ and a smooth tangent vector field $X$, at
every $x \in M$ and $u, w \in T_x M$,
$$\langle (\bar{\nabla}^2 (d\iota(X)))_x(u, u), d\iota_x w \rangle_{\mathbb{R}^n}
  = \langle (\nabla^2 X)_x(u, u), w \rangle_g
    - \langle \mathrm{II}_x(u, X_x), \mathrm{II}_x(u, w) \rangle_{\mathbb{R}^n}.$$ -/
theorem inner_secondCovariantDerivative_trivial_mvfderiv_self
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (x : M) (u w : TangentSpace I x) :
    ⟪(CovariantDerivative.trivial (I := I) (M := M)
        (EuclideanSpace ℝ (Fin n))).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M)
        (fun y ↦ mvfderiv I ι y (X y)) x u u,
      mvfderiv I ι x w⟫_ℝ =
      ⟪(CovariantDerivative.leviCivitaConnection I M).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) X x u u, w⟫_ℝ -
        ⟪TauCeti.Manifold.secondFundamentalForm I ι x u (X x),
          TauCeti.Manifold.secondFundamentalForm I ι x u w⟫_ℝ := by
  set lc := CovariantDerivative.leviCivitaConnection I M
  have hlc := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hι2 := hι.of_le (r' := 2) (by norm_num)
  have hg : ∀ y (a b : TangentSpace I y),
      ⟪a, b⟫_ℝ = ⟪mvfderiv I ι y a, mvfderiv I ι y b⟫_ℝ := fun y a b ↦ by
    rw [← TauCeti.inner_mfderiv_eq_inner_mvfderiv, hι.inner_mfderiv]
  obtain ⟨Y, hY, hYx, hsec_lc, hsec_triv⟩ :=
    secondCovariantDerivative_trivial_mvfderiv_eq I hι hX x u
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hlcXY_cmd : CMDiff ∞ (T% (fun y ↦ lc X y (Y y))) := lc.contMDiff_apply hY hX
  have hNpart_md :
      MDiffAt (fun y ↦ TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)) x := by
    have hsub : (fun y ↦ TauCeti.Manifold.secondFundamentalForm I ι y (Y y) (X y)) =
        (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I ι z (X z)) y (Y y) -
          mvfderiv I ι y (lc X y (Y y))) := by
      funext y
      rw [TauCeti.Manifold.secondFundamentalForm_eq_sub_leviCivita I hι2
        (hX.mdifferentiable (by simp) y) (Y y)]
    rw [hsub]
    have hf_cmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun z ↦ mvfderiv I ι z (X z)) :=
      (hι.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp hX
    have hd1 : MDiffAt (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I ι z (X z)) y (Y y)) x :=
      (((hf_cmd.contMDiff_mvfderiv_apply le_rfl).comp hY) x).mdifferentiableAt (by simp)
    have hd2 : MDiffAt (fun y ↦ mvfderiv I ι y (lc X y (Y y))) x :=
      (((hι.contMDiff.contMDiff_mvfderiv_apply le_rfl).comp hlcXY_cmd) x).mdifferentiableAt
        (by simp)
    exact hd1.sub hd2
  have hT_inner : ⟪mvfderiv I (fun y ↦ mvfderiv I ι y (lc X y (Y y))) x u,
      mvfderiv I ι x (W x)⟫_ℝ =
      ⟪lc (fun y ↦ lc X y (Y y)) x u, W x⟫_ℝ := by
    have h1 := hlc.inner_apply_eq_inner_mvfderiv (hι2.contMDiff x) hg
      (hY.mdifferentiable (by simp) x) (hlcXY_cmd.mdifferentiable (by simp) x) (W x)
    rw [hYx] at h1
    exact h1.symm
  have hN_inner := inner_mvfderiv_secondFundamentalForm_eq I hι hW x u hNpart_md
  rw [hYx] at hN_inner
  rw [← hWx, hsec_triv, inner_add_left, hT_inner, hN_inner, hsec_lc]
  ring

/-- **Gauss–Weingarten decomposition of the projected ambient connection Laplacian (`k = 1`).**
For a $C^\infty$ isometric immersion $\iota : M \to \mathbb{R}^n$ of a boundaryless Hausdorff
smooth Riemannian manifold $M$ and any smooth tangent vector field $X$, letting
$f(y) = d\iota_y(X_y)$, the orthogonal projection of $\Delta_{\bar{\nabla}} f(x)$ onto
$\mathrm{range}(d\iota_x)$ satisfies
$$\mathbf{P}_{T_x M}(\Delta_{\bar{\nabla}} f(x))
  = d\iota_x\bigl(-\nabla^*\nabla X(x) - \mathcal{A}_x(X_x)\bigr).$$ -/
theorem tangentProj_ambientConnectionLaplacian_mvfderiv
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    tangentProj I ι x
        (ambientConnectionLaplacian I (fun y ↦ mvfderiv I ι y (X y)) x) =
      mvfderiv I ι x
        (-(CovariantDerivative.leviCivitaConnection I M).roughLaplacian
            (CovariantDerivative.leviCivitaConnection I M) X x -
          extrinsicCurvOp I ι x (X x)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let f : M → EuclideanSpace ℝ (Fin n) := fun y ↦ mvfderiv I ι y (X y)
  have hg : ∀ (a c : TangentSpace I x), ⟪mvfderiv I ι x a, mvfderiv I ι x c⟫_ℝ = ⟪a, c⟫_ℝ :=
    fun a c ↦ by rw [← TauCeti.inner_mfderiv_eq_inner_mvfderiv, hι.inner_mfderiv]
  have hmem₁ : tangentProj I ι x (ambientConnectionLaplacian I f x) ∈
      LinearMap.range (mvfderiv I ι x).toLinearMap :=
    Submodule.starProjection_apply_mem _ _
  have hmem₂ : mvfderiv I ι x
      (-(CovariantDerivative.leviCivitaConnection I M).roughLaplacian
          (CovariantDerivative.leviCivitaConnection I M) X x -
        extrinsicCurvOp I ι x (X x)) ∈
      LinearMap.range (mvfderiv I ι x).toLinearMap :=
    LinearMap.mem_range_self _ _
  suffices hdiff : tangentProj I ι x (ambientConnectionLaplacian I f x) -
      mvfderiv I ι x
        (-(CovariantDerivative.leviCivitaConnection I M).roughLaplacian
            (CovariantDerivative.leviCivitaConnection I M) X x -
          extrinsicCurvOp I ι x (X x)) = 0 from sub_eq_zero.mp hdiff
  obtain ⟨z, hz⟩ := Submodule.sub_mem _ hmem₁ hmem₂
  have hz0 : z = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, ← hg z w]
    change ⟪(mvfderiv I ι x).toLinearMap z, mvfderiv I ι x w⟫_ℝ = 0
    rw [hz, inner_sub_left, inner_tangentProj_mvfderiv, hg,
      ambientConnectionLaplacian_eq_sum I f x b, sum_inner]
    have hsum_eq :
        ∑ i, ⟪((CovariantDerivative.trivial (I := I) (M := M)
          (EuclideanSpace ℝ (Fin n))).secondCovariantDerivative
            (CovariantDerivative.leviCivitaConnection I M) f x (b i)) (b i),
          mvfderiv I ι x w⟫_ℝ =
        ∑ i, (⟪(CovariantDerivative.leviCivitaConnection I M).secondCovariantDerivative
          (CovariantDerivative.leviCivitaConnection I M) X x (b i) (b i), w⟫_ℝ -
          ⟪TauCeti.Manifold.secondFundamentalForm I ι x (b i) (X x),
            TauCeti.Manifold.secondFundamentalForm I ι x (b i) w⟫_ℝ) :=
      Finset.sum_congr rfl fun i _ ↦
        inner_secondCovariantDerivative_trivial_mvfderiv_self I hι hX x (b i) w
    have hι2x : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ι x :=
      (hι.of_le (r' := 2) (by norm_num)).contMDiff x
    rw [hsum_eq, Finset.sum_sub_distrib, ← inner_extrinsicCurvOp I hι2x b (X x) w,
      roughLaplacian_eq_sum _ _ X x b, neg_neg, inner_sub_left, sum_inner]
    ring
  rw [← hz, hz0, map_zero]

/-- Alias of `tangentProj_ambientConnectionLaplacian_mvfderiv` written with `mfderiv` via
`NormedSpace.fromTangentSpace` (`mvfderiv_apply_eq_mfderiv_apply`). -/
theorem tangentProj_ambientConnectionLaplacian_mfderiv
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    tangentProj I ι x
        (ambientConnectionLaplacian I
          (fun y ↦ NormedSpace.fromTangentSpace (ι y)
            (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι y (X y))) x) =
      NormedSpace.fromTangentSpace (ι x)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x
          (-(CovariantDerivative.leviCivitaConnection I M).roughLaplacian
              (CovariantDerivative.leviCivitaConnection I M) X x -
            extrinsicCurvOp I ι x (X x))) := by
  simp_rw [← mvfderiv_apply_eq_mfderiv_apply]
  exact tangentProj_ambientConnectionLaplacian_mvfderiv I hι hX x

/-- **Gauss–Weingarten decomposition in the positive-semidefinite sign convention (`k = 1`).**
For the projected ambient rough Laplacian $\tilde{\Delta}_{\bar{\nabla}}^+ =
\mathbf{P}_{T_x M} \circ (-\mathrm{tr}_g \bar{\nabla}^2)$,
$$\mathbf{P}_{T_x M}(\bar{\nabla}^*\bar{\nabla}(d\iota(X))(x))
  = d\iota_x\bigl(\nabla^*\nabla X(x) + \mathcal{A}_x(X_x)\bigr),$$
with $+\mathcal{A}_x$ rather than $-\mathcal{A}_x$. -/
theorem tangentProj_ambientRoughLaplacian_mvfderiv
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {ι : M → EuclideanSpace ℝ (Fin n)}
    (hι : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    {X : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    tangentProj I ι x
        (ambientRoughLaplacian I (fun y ↦ mvfderiv I ι y (X y)) x) =
      mvfderiv I ι x
        ((CovariantDerivative.leviCivitaConnection I M).roughLaplacian
            (CovariantDerivative.leviCivitaConnection I M) X x +
          extrinsicCurvOp I ι x (X x)) := by
  rw [ambientRoughLaplacian_eq_neg_ambientConnectionLaplacian, map_neg,
    tangentProj_ambientConnectionLaplacian_mvfderiv I hι hX x, ← map_neg]
  congr 1
  abel

end GaussWeingarten

end Papers.arxiv_2607_23192.AmbientDiffusion
end
