module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Bellorin, "Quasi-Einstein metrics
   from Horava gravity", arXiv:2609.38605 (v1), https://arxiv.org/abs/2609.38605. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Definitions for Quasi-Einstein Metrics and Hořava Gravity

This module formalizes the geometric and field-theoretic definitions from Jorge Bellorín's
preprint *"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`):

1. **Section 1 definitions**: the Einstein metric condition (`IsEinsteinMetric`, Eq. (1.1)),
   the $m$-Bakry–Émery quasi-Einstein metric condition (`IsQuasiEinstein`, Eqs. (1.3)–(1.4), for
   $0 < m < \infty$), together with its $m \to \infty$ limit to gradient Ricci solitons
   (`TauCeti.Manifold.IsGradientRicciSoliton`).
2. **Section 2 Hořava gravity definitions**: the DeWitt supermetric (`supermetric`,
   `supermetricContract`, Eq. (2.2)), ADM extrinsic curvature (`extrinsicCurvature`, Eq. (2.3)),
   large-distance effective Lagrangian density (`horavaLagrangianDensity`, Eq. (2.1)), full
   time-dependent vacuum field equations (`IsTimeDependentMetricEom`,
   `IsTimeDependentHamiltonianConstraint`, `IsTimeDependentMomentumConstraint`, Eqs. (2.4)–(2.6)),
   static-orthogonal reduction (`StaticMetricEom`, `StaticHamiltonianConstraint`, Eqs. (2.7)–(2.8)),
   and the 3D equivalent reduced system (`LapseHelmholtzEq`, `ReducedHamiltonianEq`,
   `ReducedMetricEq`, `PotentialLaplaceEq`, `horavaGamma`, `horavaDimParam`, Eqs. (2.9)–(2.16)).

## Main declarations

- `Papers.«arxiv-2609.38605».IsEinsteinMetric`: Einstein condition $\mathrm{Ric} = k g$.
- `Papers.«arxiv-2609.38605».IsQuasiEinstein`: $m$-Bakry–Émery quasi-Einstein condition
  $\mathrm{Ric}_f^m = k g$ with $0 < m < \infty$ and smooth $f$.
- `Papers.«arxiv-2609.38605».supermetric`, `Papers.«arxiv-2609.38605».supermetricContract`:
  DeWitt supermetric contraction and operator.
- `Papers.«arxiv-2609.38605».extrinsicCurvature`,
  `Papers.«arxiv-2609.38605».horavaLagrangianDensity`: ADM extrinsic curvature and effective
  Lagrangian density.
- `Papers.«arxiv-2609.38605».IsTimeDependentHoravaSolution`,
  `Papers.«arxiv-2609.38605».IsStaticOrthogonalHoravaSolution`: full time-dependent and
  static-orthogonal Hořava field equations.
- `Papers.«arxiv-2609.38605».horavaGamma`, `Papers.«arxiv-2609.38605».horavaDimParam`,
  `Papers.«arxiv-2609.38605».LapseHelmholtzEq`, `Papers.«arxiv-2609.38605».ReducedMetricEq`,
  `Papers.«arxiv-2609.38605».PotentialLaplaceEq`: reduced 3D system and logarithmic potential
  equations.

## Source correspondence

- `\label{EinsteinCondition}` (`quasiEinstein.tex:75`): `IsEinsteinMetric`
- `\label{quasiEinsteindef}` (`quasiEinstein.tex:85-97`): `IsQuasiEinstein`,
  `bakryEmeryRicciDim_tendsto_bakryEmeryRicci`
- `\label{lagrangianaction}` (`quasiEinstein.tex:113-126`): `supermetric`,
  `supermetricContract`, `extrinsicCurvature`, `horavaLagrangianDensity`
- `\label{einstein}` (`quasiEinstein.tex:128-142`): `IsTimeDependentMetricEom`
- `\label{hamiltonianconstrainlagrange}` (`quasiEinstein.tex:144-147`):
  `IsTimeDependentHamiltonianConstraint`
- `\label{momentunconstrainlagrange}` (`quasiEinstein.tex:149-150`):
  `IsTimeDependentMomentumConstraint`
- `\label{eisnteinstatic}` (`quasiEinstein.tex:159-165`): `StaticMetricEom`
- `\label{hamiltoniancstatic}` (`quasiEinstein.tex:167-170`): `StaticHamiltonianConstraint`
- `\label{nablaN}` (`quasiEinstein.tex:178-180`): `LapseHelmholtzEq`
- `\label{gamma}` (`quasiEinstein.tex:184`): `horavaGamma`
- `\label{hamiltonianfin}` (`quasiEinstein.tex:189-191`): `ReducedHamiltonianEq`
- `\label{eomstaticlag}` (`quasiEinstein.tex:195-197`): `ReducedMetricEq`
- `\label{m}` (`quasiEinstein.tex:209`): `horavaDimParam`
- `\label{eqf}` (`quasiEinstein.tex:216-217`): `PotentialLaplaceEq`

## Formalization notes

Section 1 (Eq. (1.3), `quasiEinstein.tex:90`) defines ${R_f^m}_{ij}$ strictly for
$0 < m \le \infty$, whereas Section 2 (`quasiEinstein.tex:207-212`) states the forward
quasi-Einstein conclusion for static-orthogonal solutions without imposing $\alpha / \beta < 1$
(or $\alpha = \beta$ for the $m = \infty$ gradient Ricci soliton limit). `IsQuasiEinstein` enforces
$0 < m$ per Eq. (1.3); the companion `README.md#formalization-notes` and `Witnesses.lean` record the
$\mathbb{R} \times S^2$ counterexample for $\alpha / \beta > 1$ ($m = -2 < 0$).
-/

public section

noncomputable section

open Bundle CovariantDerivative LinearMap.BilinForm TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2609_38605

/-! ### 1. Einstein and Quasi-Einstein Metrics (Section 1) -/

section QuasiEinsteinDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Einstein metric condition** (Eq. (1.1), `\label{EinsteinCondition}`): the Ricci tensor
satisfies $\mathrm{Ric} = k\, g$ everywhere on $M$ for $k \in \mathbb{R}$. -/
def IsEinsteinMetric (k : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x u v = k * inner ℝ u v

/-- Pointwise characterization of `IsEinsteinMetric`. -/
@[simp]
theorem isEinsteinMetric_iff {k : ℝ} :
    IsEinsteinMetric I (M := M) k ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v = k * inner ℝ u v :=
  Iff.rfl

/-- An Einstein metric with constant $k$ is a gradient Ricci soliton with any constant
potential. -/
theorem isEinsteinMetric_iff_isGradientRicciSoliton_const {k : ℝ} (c : ℝ) :
    IsEinsteinMetric I (M := M) k ↔ IsGradientRicciSoliton I (fun _ : M ↦ c) k := by
  rw [isEinsteinMetric_iff, isGradientRicciSoliton_const_iff]

/-- The scalar curvature of an Einstein metric with $\mathrm{Ric} = k g$ is $(\dim M)\, k$. -/
theorem IsEinsteinMetric.scalarCurvature_eq {k : ℝ} (h : IsEinsteinMetric I (M := M) k)
    (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = (Module.finrank ℝ E : ℝ) * k := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [scalarCurvature_eq_sum _ x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).ricciTensor x (b i) (b i) = k := by
    rw [h x (b i) (b i), b.inner_eq_one, mul_one]
  simp [hterm, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]

/-- **Quasi-Einstein metric condition** (Eqs. (1.3)–(1.4), `\label{quasiEinsteindef}`): for a
finite parameter $0 < m < \infty$ and smooth potential $f \in C^\infty(M)$, the $m$-Bakry–Émery
Ricci tensor satisfies $\mathrm{Ric}_f^m = k\, g$ on $M$ for $k \in \mathbb{R}$. -/
structure IsQuasiEinstein (f : M → ℝ) (m k : ℝ) : Prop where
  /-- Positivity of the synthetic Bakry–Émery dimension parameter $m > 0$ (Eq. (1.3)). -/
  m_pos : 0 < m
  /-- Smoothness of the potential function $f : M \to \mathbb{R}$. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Proportionality $\mathrm{Ric}_f^m(u, v) = k \langle u, v \rangle$ at every tangent space. -/
  bakryEmeryRicciDim_eq : ∀ (x : M) (u v : TangentSpace I x),
    bakryEmeryRicciDim I f m x u v = k * inner ℝ u v

/-- Unpacked characterization of `IsQuasiEinstein`. -/
@[simp]
theorem isQuasiEinstein_iff {f : M → ℝ} {m k : ℝ} :
    IsQuasiEinstein I f m k ↔
      0 < m ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ (x : M) (u v : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v -
            m⁻¹ * (mvfderiv I f x u * mvfderiv I f x v) = k * inner ℝ u v := by
  constructor
  · rintro ⟨hm, hf, h⟩
    refine ⟨hm, hf, fun x u v ↦ ?_⟩
    simpa only [bakryEmeryRicciDim_apply, bakryEmeryRicci_apply] using h x u v
  · rintro ⟨hm, hf, h⟩
    refine ⟨hm, hf, fun x u v ↦ ?_⟩
    simpa only [bakryEmeryRicciDim_apply, bakryEmeryRicci_apply] using h x u v

/-- For any constant potential $f \equiv c$ and $m > 0$, `IsQuasiEinstein` reduces to
`IsEinsteinMetric`. -/
theorem isQuasiEinstein_const_iff {m k : ℝ} (hm : 0 < m) (c : ℝ) :
    IsQuasiEinstein I (fun _ : M ↦ c) m k ↔ IsEinsteinMetric I (M := M) k := by
  simp [isQuasiEinstein_iff, hm, contMDiff_const, hessian_const, mvfderiv_const]

/-- As $m \to \infty$, the $m$-Bakry–Émery Ricci tensor $\mathrm{Ric}_f^m$ converges pointwise
to the $\infty$-Bakry–Émery Ricci tensor $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\, f$,
recovering the gradient Ricci soliton equation (`IsGradientRicciSoliton`) in Eq. (1.4). -/
theorem bakryEmeryRicciDim_tendsto_bakryEmeryRicci (f : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    Filter.Tendsto (fun m : ℝ ↦ bakryEmeryRicciDim I f m x u v) Filter.atTop
      (𝓝 (bakryEmeryRicci I f x u v)) := by
  have hinv : Filter.Tendsto (fun m : ℝ ↦ m⁻¹ * (mvfderiv I f x u * mvfderiv I f x v))
      Filter.atTop (𝓝 (0 * (mvfderiv I f x u * mvfderiv I f x v))) :=
    tendsto_inv_atTop_zero.mul_const _
  rw [zero_mul] at hinv
  have hsub := tendsto_const_nhds (x := bakryEmeryRicci I f x u v) |>.sub hinv
  simpa only [bakryEmeryRicciDim_apply, sub_zero] using hsub

end QuasiEinsteinDefs

/-! ### 2. DeWitt Supermetric, ADM Extrinsic Curvature, and Field Equations (Section 2) -/

section Supermetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **DeWitt supermetric** contraction of two `(0,2)`-bilinear forms `A, B` at `x`:
$G^{ijkl} A_{ij} B_{kl} = \frac{1}{2}(g^{ik}g^{jl} + g^{il}g^{jk}) A_{ij} B_{kl} -
\lambda (\mathrm{tr}_g A)(\mathrm{tr}_g B)$ (Eq. (2.2)). -/
def supermetric (lam : ℝ) (x : M)
    (A B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : ℝ :=
  (1 / 2 : ℝ) * (hilbertSchmidtInner A B + hilbertSchmidtInner A B.flip) -
    lam * (bilinFormTrace A * bilinFormTrace B)

/-- Definitional unfolding of `supermetric`. -/
theorem supermetric_def (lam : ℝ) (x : M)
    (A B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    supermetric I lam x A B =
      (1 / 2 : ℝ) * (hilbertSchmidtInner A B + hilbertSchmidtInner A B.flip) -
        lam * (bilinFormTrace A * bilinFormTrace B) :=
  (rfl)

/-- Orthonormal-basis formula for the DeWitt supermetric contraction `supermetric`. -/
theorem supermetric_eq_sum {ι : Type*} [Fintype ι] (lam : ℝ) (x : M)
    (A B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    supermetric I lam x A B =
      (1 / 2 : ℝ) * ((∑ i, ∑ j, A (b i) (b j) * B (b i) (b j)) +
        ∑ i, ∑ j, A (b i) (b j) * B (b j) (b i)) -
      lam * ((∑ i, A (b i) (b i)) * ∑ j, B (b j) (b j)) := by
  rw [supermetric_def, hilbertSchmidtInner_eq_sum _ _ b, hilbertSchmidtInner_eq_sum _ _ b,
    bilinFormTrace_eq_sum _ b, bilinFormTrace_eq_sum _ b]
  simp only [LinearMap.flip_apply]

@[simp]
theorem supermetric_zero_left (lam : ℝ) (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    supermetric I lam x 0 B = 0 := by
  simp [supermetric_def]

@[simp]
theorem supermetric_zero_right (lam : ℝ) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    supermetric I lam x A 0 = 0 := by
  have hflip : (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ).flip = 0 := by
    ext u v; simp
  simp [supermetric_def, hflip]

/-- **DeWitt supermetric applied to one `(0,2)`-tensor** (Eq. (2.2)):
$(G A)_{ij} = G_{ij}{}^{kl} A_{kl} = \frac{1}{2}(A_{ij} + A_{ji}) -
\lambda (\mathrm{tr}_g A)\, g_{ij}$. -/
def supermetricContract (lam : ℝ) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (A + A.flip) - (lam * bilinFormTrace A) • innerₗ (TangentSpace I x)

/-- Pointwise evaluation of `supermetricContract`. -/
@[simp]
theorem supermetricContract_apply (lam : ℝ) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (u v : TangentSpace I x) :
    supermetricContract I lam x A u v =
      (1 / 2 : ℝ) * (A u v + A v u) - lam * bilinFormTrace A * inner ℝ u v := by
  simp only [supermetricContract, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.flip_apply, smul_eq_mul, innerₗ_apply_apply]

@[simp]
theorem supermetricContract_zero (lam : ℝ) (x : M) :
    supermetricContract I lam x 0 = 0 := by
  ext u v; simp

/-- Pairing `supermetricContract I lam x A` with `B` via the Hilbert–Schmidt inner product
recovers `supermetric I lam x A B`. -/
theorem hilbertSchmidtInner_supermetricContract (lam : ℝ) (x : M)
    (A B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    hilbertSchmidtInner (supermetricContract I lam x A) B = supermetric I lam x A B := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [hilbertSchmidtInner_eq_sum _ _ b, supermetric_eq_sum I lam x A B b]
  have htr : ∑ i, ∑ j, inner ℝ (b i) (b j) * B (b i) (b j) = ∑ j, B (b j) (b j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [orthonormal_iff_ite.mp b.orthonormal]
  have hflip : ∑ i, ∑ j, A (b j) (b i) * B (b i) (b j) =
      ∑ i, ∑ j, A (b i) (b j) * B (b j) (b i) :=
    Finset.sum_comm
  simp only [supermetricContract_apply, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [htr, hflip, bilinFormTrace_eq_sum A b]

end Supermetric

section BilinCLM

/-- Convert a continuous bilinear form `B : W →L[ℝ] W →L[ℝ] ℝ` to a `LinearMap` bilinear form. -/
def clmToBilinForm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ B u v)
    (fun u₁ u₂ v ↦ by simp) (fun c u v ↦ by simp)
    (fun u v₁ v₂ ↦ by simp) (fun c u v ↦ by simp)

/-- Convert a `LinearMap` bilinear form `B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ` on a finite-dimensional real
normed space to a continuous bilinear form `W →L[ℝ] W →L[ℝ] ℝ`. -/
def bilinFormToCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (B u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun c u ↦ by ext v; simp }

@[simp]
theorem clmToBilinForm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (u v : W) : clmToBilinForm B u v = B u v := (rfl)

@[simp]
theorem bilinFormToCLM_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v : W) :
    bilinFormToCLM B u v = B u v := by
  simp [bilinFormToCLM]

@[simp]
theorem bilinFormToCLM_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : bilinFormToCLM (0 : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  ext u v; simp

end BilinCLM

section MetricTimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Time derivative $\dot{g}_{ij}(t, x)$ of a one-parameter family of smooth Riemannian metrics
`g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I)` at `(t, x)`. -/
def metricTimeDeriv
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  let _ := Classical.propDecidable
  if hg : ∀ u v : TangentSpace I x, DifferentiableAt ℝ (fun τ ↦ (g τ).inner x u v) t then
    LinearMap.mk₂ ℝ (fun u v ↦ deriv (fun τ ↦ (g τ).inner x u v) t)
      (fun u₁ u₂ v ↦ by
        have hfun : (fun τ ↦ (g τ).inner x (u₁ + u₂) v) =
            (fun τ ↦ (g τ).inner x u₁ v) + (fun τ ↦ (g τ).inner x u₂ v) := by
          ext τ; simp
        rw [hfun, deriv_add (hg u₁ v) (hg u₂ v)])
      (fun c u v ↦ by
        have hfun : (fun τ ↦ (g τ).inner x (c • u) v) =
            fun τ ↦ c * (g τ).inner x u v := by
          ext τ; simp [smul_eq_mul]
        rw [hfun, deriv_const_mul c (hg u v), smul_eq_mul])
      (fun u v₁ v₂ ↦ by
        have hfun : (fun τ ↦ (g τ).inner x u (v₁ + v₂)) =
            (fun τ ↦ (g τ).inner x u v₁) + (fun τ ↦ (g τ).inner x u v₂) := by
          ext τ; simp
        rw [hfun, deriv_add (hg u v₁) (hg u v₂)])
      (fun c u v ↦ by
        have hfun : (fun τ ↦ (g τ).inner x u (c • v)) =
            fun τ ↦ c * (g τ).inner x u v := by
          ext τ; simp [smul_eq_mul]
        rw [hfun, deriv_const_mul c (hg u v), smul_eq_mul])
  else 0

/-- Evaluation of `metricTimeDeriv` when all metric inner products are differentiable in `t`. -/
theorem metricTimeDeriv_apply
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {t : ℝ} {x : M}
    (hg : ∀ u v : TangentSpace I x, DifferentiableAt ℝ (fun τ ↦ (g τ).inner x u v) t)
    (u v : TangentSpace I x) :
    metricTimeDeriv g t x u v = deriv (fun τ ↦ (g τ).inner x u v) t := by
  let _ := Classical.propDecidable
  rw [metricTimeDeriv, dite_eq_left hg]
  rfl

/-- For a time-independent metric family, `metricTimeDeriv` vanishes identically. -/
@[simp]
theorem metricTimeDeriv_const
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) :
    metricTimeDeriv (I := I) (fun _ ↦ g₀) t x = 0 := by
  ext u v
  rw [metricTimeDeriv_apply (fun u v ↦ differentiableAt_const _)]
  simp

end MetricTimeDeriv

section TimeDependentHorava

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **ADM extrinsic curvature** (Eq. (2.3)):
$K_{ij} = \frac{1}{2N}(\dot{g}_{ij} - 2 \nabla_{(i} N_{j)}) =
\frac{1}{2N}(\dot{g}_{ij} - (\mathcal{L}_{\vec{N}} g)_{ij})$ at `(t, x)` with metric `g t`. -/
def extrinsicCurvature
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    (t : ℝ) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  (2 * N t x)⁻¹ •
    (metricTimeDeriv g t x - clmToBilinForm (lieDerivMetric I (shift t) x))

/-- Pointwise evaluation of `extrinsicCurvature`. -/
@[simp]
theorem extrinsicCurvature_apply
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    {t : ℝ} {x : M} (u v : TangentSpace I x) :
    extrinsicCurvature I g N shift t x u v =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      (2 * N t x)⁻¹ * (metricTimeDeriv g t x u v - lieDerivMetric I (shift t) x u v) :=
  (rfl)

private def relVolDensity
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t τ : ℝ) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  Real.sqrt (Matrix.det (Matrix.of fun i j ↦ (g τ).inner x (b i) (b j)))

private def supermetricContractAt
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (lam : ℝ) (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    (τ : ℝ) (x : M) (w₁ w₂ : TangentSpace I x) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g τ).toRiemannianMetric⟩
  supermetricContract I lam x (extrinsicCurvature I g N shift τ x) w₁ w₂

private def raisedSupermetricMomentum
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (lam : ℝ) (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    (t τ : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Ginv := (Matrix.of fun i j ↦ (g τ).inner x (b i) (b j))⁻¹
  ∑ i, ∑ j, ∑ a, ∑ c,
    Ginv i a * Ginv j c *
      supermetricContractAt I g lam N shift τ x (b a) (b c) *
      inner ℝ u (b i) * inner ℝ v (b j)

private theorem raisedSupermetricMomentum_eq_zero_of_extrinsicCurvature_eq_zero
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (lam : ℝ) (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    {τ : ℝ} (hK : extrinsicCurvature I g N shift τ = 0)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    raisedSupermetricMomentum I g lam N shift t τ x u v = 0 := by
  have hP : ∀ w₁ w₂ : TangentSpace I x,
      supermetricContractAt I g lam N shift τ x w₁ w₂ = 0 := by
    intro w₁ w₂
    dsimp only [supermetricContractAt]
    rw [hK, Pi.zero_apply, supermetricContract_zero]
    rfl
  simp [raisedSupermetricMomentum, hP]

/-- Time-derivative density term $\frac{1}{\sqrt{g}}\frac{\partial}{\partial t}
(\sqrt{g}\, G^{ijkl} K_{kl})$ lowered to `T_x M` at `(t, x, u, v)`. -/
def horavaTimeDensityDeriv (lam : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    (t : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  deriv (fun τ ↦ relVolDensity I g t τ x *
    raisedSupermetricMomentum I g lam N shift t τ x u v) t

/-- When the extrinsic curvature vanishes identically in time, `horavaTimeDensityDeriv` is
identically `0`. -/
theorem horavaTimeDensityDeriv_eq_zero_of_extrinsicCurvature_eq_zero (lam : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hK : ∀ τ, extrinsicCurvature I g N shift τ = 0)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    horavaTimeDensityDeriv I lam g N shift t x u v = 0 := by
  have hfun : (fun τ ↦ relVolDensity I g t τ x *
      raisedSupermetricMomentum I g lam N shift t τ x u v) = fun _ ↦ 0 := by
    ext τ
    rw [raisedSupermetricMomentum_eq_zero_of_extrinsicCurvature_eq_zero
      I g lam N shift (hK τ), mul_zero]
  rw [horavaTimeDensityDeriv, hfun, deriv_const]

/-- Quadratic extrinsic curvature term $2N(K^{ik} K_k{}^j - \lambda K K^{ij})$ lowered at
`(t, x, u, v)`. -/
def quadraticExtrinsicTerm (lam : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    (t : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let K := extrinsicCurvature I g N shift t x
  2 * N t x * ((∑ k, K u (b k) * K (b k) v) - lam * bilinFormTrace K * K u v)

/-- Shift covariant divergence contribution
$2\nabla_k (G^{kmn(i} K_{mn} N^{j)}) - \nabla_k (G^{mnij} K_{mn} N^k)$ lowered at `(t, x, u, v)`
expanded by the covariant Leibniz rule. -/
def shiftDivergenceTerm (lam : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x)
    (t : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let PCont : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
    bilinFormToCLM (supermetricContract I lam y (extrinsicCurvature I g N shift t y))
  let QCont : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
    let K := extrinsicCurvature I g N shift t y
    bilinFormToCLM (((1 / 2 : ℝ) - lam) • K + ((1 / 2 : ℝ) * bilinFormTrace K) •
      innerₗ (TangentSpace I y))
  let divQ (w : TangentSpace I x) : ℝ := ∑ k, cov.derivBilinearTensor QCont x (b k) w (b k)
  let gradShiftContract (w₁ w₂ : TangentSpace I x) : ℝ :=
    ∑ k, QCont x (b k) w₁ * inner ℝ (cov (shift t) x (b k)) w₂
  (divQ u * inner ℝ (shift t x) v + gradShiftContract u v) +
    (divQ v * inner ℝ (shift t x) u + gradShiftContract v u) -
    (cov.derivBilinearTensor PCont x u v (shift t x) +
      PCont x u v * divergence I (shift t) x)

/-- Helper identity: when `shift t = 0` and `extrinsicCurvature = 0` everywhere, the quadratic and
shift-divergence terms in `IsTimeDependentMetricEom` vanish. -/
theorem quadratic_and_shift_terms_eq_zero (lam : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hshift : ∀ t x, shift t x = 0)
    (hK : ∀ t, extrinsicCurvature I g N shift t = 0)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    quadraticExtrinsicTerm I lam g N shift t x u v = 0 ∧
      shiftDivergenceTerm I lam g N shift t x u v = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  refine ⟨?_, ?_⟩
  · dsimp only [quadraticExtrinsicTerm]
    simp only [hK t, Pi.zero_apply, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
      map_zero, sub_self]
  · have hsh : shift t = 0 := funext (hshift t)
    dsimp only [shiftDivergenceTerm]
    rw [(isMetricCompatible_leviCivitaConnection I).derivBilinearTensor_eq_zero_of_eq_mul_inner 0
      (fun y w₁ w₂ ↦ by simp [hK t]) x]
    rw [(isMetricCompatible_leviCivitaConnection I).derivBilinearTensor_eq_zero_of_eq_mul_inner 0
      (fun y w₁ w₂ ↦ by simp [hK t]) x]
    simp only [hsh, Pi.zero_apply, inner_zero_left, mul_zero, bilinFormToCLM_apply, hK t,
      supermetricContract_zero, smul_zero, map_zero, zero_smul, add_zero, LinearMap.zero_apply,
      _root_.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]

/-- **Full time-dependent momentum constraint** (Eq. (2.6), `\label{momentunconstrainlagrange}`):
$\nabla_i (G^{ijkl} K_{kl}) = 0$. -/
def IsTimeDependentMomentumConstraint (lam : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) : Prop :=
  ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let cov := leviCivitaConnection I M
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    let PCont : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      bilinFormToCLM (supermetricContract I lam y (extrinsicCurvature I g N shift t y))
    ∑ i, cov.derivBilinearTensor PCont x (b i) v (b i) = 0

/-- Definitional unfolding of `IsTimeDependentMomentumConstraint`. -/
theorem isTimeDependentMomentumConstraint_def (lam : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) :
    IsTimeDependentMomentumConstraint I lam g N shift ↔
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        let cov := leviCivitaConnection I M
        let b := stdOrthonormalBasis ℝ (TangentSpace I x)
        let PCont : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
          bilinFormToCLM (supermetricContract I lam y (extrinsicCurvature I g N shift t y))
        ∑ i, cov.derivBilinearTensor PCont x (b i) v (b i) = 0 :=
  Iff.rfl

section CurvatureTerms

variable [T2Space M]

/-- **Large-distance effective Lagrangian density of nonprojectable Hořava gravity** (Eq. (2.1),
`\label{lagrangianaction}`): the factor multiplying $\sqrt{g}\,dt\,d^3x$ in the action,
$N(G^{ijkl} K_{ij} K_{kl} + \beta(R - 2\Lambda) + \alpha N^{-2}\nabla_i N \nabla^i N)$. -/
def horavaLagrangianDensity (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) (t : ℝ) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let K := extrinsicCurvature I g N shift t x
  N t x * (supermetric I lam x K K + β * ((g t).scalarCurvature x - 2 * Λ) +
    α * (N t x ^ 2)⁻¹ * ‖mgradient I (N t) x‖ ^ 2)

/-- Definitional unfolding of `horavaLagrangianDensity`. -/
theorem horavaLagrangianDensity_def (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) (t : ℝ) (x : M) :
    horavaLagrangianDensity I α β lam Λ g N shift t x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      N t x * (supermetric I lam x (extrinsicCurvature I g N shift t x)
        (extrinsicCurvature I g N shift t x) +
        β * ((g t).scalarCurvature x - 2 * Λ) +
        α * (N t x ^ 2)⁻¹ * ‖mgradient I (N t) x‖ ^ 2) :=
  (rfl)

/-- **Full time-dependent vacuum metric equation of motion** (Eq. (2.4), `\label{einstein}`),
evaluated on `u, v : TangentSpace I x` at `(t, x)` via the metric `g t`. -/
def IsTimeDependentMetricEom (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) : Prop :=
  ∀ (t : ℝ) (x : M) (u v : TangentSpace I x),
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let cov := leviCivitaConnection I M
    let K := extrinsicCurvature I g N shift t x
    horavaTimeDensityDeriv I lam g N shift t x u v +
      quadraticExtrinsicTerm I lam g N shift t x u v -
      (1 / 2 : ℝ) * N t x * supermetric I lam x K K * inner ℝ u v +
      shiftDivergenceTerm I lam g N shift t x u v +
      β * N t x * (cov.ricciTensor x u v - (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ u v +
        Λ * inner ℝ u v) -
      β * (hessian I (N t) x u v - laplaceBeltrami I (N t) x * inner ℝ u v) +
      α * (N t x)⁻¹ * (mvfderiv I (N t) x u * mvfderiv I (N t) x v -
        (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2 * inner ℝ u v) = 0

/-- Definitional unfolding of `IsTimeDependentMetricEom`. -/
theorem isTimeDependentMetricEom_def (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) :
    IsTimeDependentMetricEom I α β lam Λ g N shift ↔
      ∀ (t : ℝ) (x : M) (u v : TangentSpace I x),
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        let cov := leviCivitaConnection I M
        let K := extrinsicCurvature I g N shift t x
        horavaTimeDensityDeriv I lam g N shift t x u v +
          quadraticExtrinsicTerm I lam g N shift t x u v -
          (1 / 2 : ℝ) * N t x * supermetric I lam x K K * inner ℝ u v +
          shiftDivergenceTerm I lam g N shift t x u v +
          β * N t x * (cov.ricciTensor x u v - (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ u v +
            Λ * inner ℝ u v) -
          β * (hessian I (N t) x u v - laplaceBeltrami I (N t) x * inner ℝ u v) +
          α * (N t x)⁻¹ * (mvfderiv I (N t) x u * mvfderiv I (N t) x v -
            (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2 * inner ℝ u v) = 0 :=
  Iff.rfl

/-- **Full time-dependent Hamiltonian constraint** (Eq. (2.5),
`\label{hamiltonianconstrainlagrange}`):
$G^{ijkl} K_{ij} K_{kl} - \beta(R - 2\Lambda) + 2\alpha N^{-2}(N \nabla^2 N -
\frac{1}{2} \nabla_i N \nabla^i N) = 0$. -/
def IsTimeDependentHamiltonianConstraint (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) : Prop :=
  ∀ (t : ℝ) (x : M),
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let cov := leviCivitaConnection I M
    let K := extrinsicCurvature I g N shift t x
    supermetric I lam x K K - β * (cov.scalarCurvature x - 2 * Λ) +
      2 * α * (N t x ^ 2)⁻¹ *
        (N t x * laplaceBeltrami I (N t) x - (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2) = 0

/-- Definitional unfolding of `IsTimeDependentHamiltonianConstraint`. -/
theorem isTimeDependentHamiltonianConstraint_def (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) :
    IsTimeDependentHamiltonianConstraint I α β lam Λ g N shift ↔
      ∀ (t : ℝ) (x : M),
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        let cov := leviCivitaConnection I M
        let K := extrinsicCurvature I g N shift t x
        supermetric I lam x K K - β * (cov.scalarCurvature x - 2 * Λ) +
          2 * α * (N t x ^ 2)⁻¹ *
            (N t x * laplaceBeltrami I (N t) x - (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2) = 0 :=
  Iff.rfl

/-- **Time-dependent vacuum Hořava solution**: system of field equations (2.4)–(2.6). -/
structure IsTimeDependentHoravaSolution (α β lam Λ : ℝ)
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) : Prop where
  metric_eom : IsTimeDependentMetricEom I α β lam Λ g N shift
  hamiltonian_constraint : IsTimeDependentHamiltonianConstraint I α β lam Λ g N shift
  momentum_constraint : IsTimeDependentMomentumConstraint I lam g N shift

end CurvatureTerms

end TimeDependentHorava

section FoliationConditions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Staticity condition** (Section 2, line 154): all ADM field variables are independent of time.
-/
def IsStaticConfig [IsManifold I ∞ M]
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) : Prop :=
  (∀ t, g t = g 0) ∧ (∀ t, N t = N 0) ∧ (∀ t, shift t = shift 0)

/-- Pointwise characterization of `IsStaticConfig`. -/
@[simp]
theorem isStaticConfig_iff [IsManifold I ∞ M]
    (g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (N : ℝ → M → ℝ) (shift : ℝ → Π x : M, TangentSpace I x) :
    IsStaticConfig I g N shift ↔ (∀ t, g t = g 0) ∧ (∀ t, N t = N 0) ∧ (∀ t, shift t = shift 0) :=
  Iff.rfl

/-- **Orthogonality of the foliation** (Section 2, line 154): vanishing shift vector $N^i = 0$. -/
def IsOrthogonalConfig (shift : ℝ → Π x : M, TangentSpace I x) : Prop :=
  ∀ t x, shift t x = 0

/-- Pointwise characterization of `IsOrthogonalConfig`. -/
@[simp]
theorem isOrthogonalConfig_iff (shift : ℝ → Π x : M, TangentSpace I x) :
    IsOrthogonalConfig I shift ↔ ∀ t x, shift t x = 0 :=
  Iff.rfl

end FoliationConditions

section StaticHoravaDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Effective cosmological parameter** $\gamma \equiv 2\beta\Lambda / (2\beta - \alpha)$
(Eq. (2.11), `\label{gamma}`). -/
def horavaGamma (α β Λ : ℝ) : ℝ :=
  2 * β * Λ / (2 * β - α)

/-- Unfolding identity for `horavaGamma`. -/
theorem horavaGamma_def (α β Λ : ℝ) :
    horavaGamma α β Λ = 2 * β * Λ / (2 * β - α) :=
  (rfl)

/-- **Bakry–Émery dimension parameter** $m = (1 - \alpha / \beta)^{-1}$ from Hořava couplings
(Eq. (2.15), `\label{m}`). -/
def horavaDimParam (α β : ℝ) : ℝ :=
  (1 - α / β)⁻¹

/-- Unfolding identity for `horavaDimParam`. -/
theorem horavaDimParam_def (α β : ℝ) :
    horavaDimParam α β = (1 - α / β)⁻¹ :=
  (rfl)

/-- When $\beta \ne 0$ and $\alpha / \beta < 1$, we have `0 < horavaDimParam α β` and
`2 * β - α ≠ 0`. -/
theorem horavaDimParam_pos_of_div_lt_one {α β : ℝ} (hβ : β ≠ 0) (hαβ : α / β < 1) :
    0 < horavaDimParam α β ∧ 2 * β - α ≠ 0 := by
  have h1 : 0 < 1 - α / β := sub_pos.mpr hαβ
  refine ⟨inv_pos.mpr h1, ?_⟩
  intro h2
  have hdiv : (2 * β - α) / β = 0 := by rw [h2, zero_div]
  have hsub : 2 - α / β = 0 := by
    calc 2 - α / β = (2 * β - α) / β := by field_simp [hβ]
      _ = 0 := hdiv
  linarith

/-- **Lapse Helmholtz equation** (Eq. (2.10), `\label{nablaN}`):
$\nabla^2 N = -\gamma N$. -/
def LapseHelmholtzEq (γ : ℝ) (N : M → ℝ) (x : M) : Prop :=
  laplaceBeltrami I N x = -γ * N x

@[simp]
theorem lapseHelmholtzEq_iff (γ : ℝ) (N : M → ℝ) (x : M) :
    LapseHelmholtzEq I γ N x ↔ laplaceBeltrami I N x = -γ * N x :=
  Iff.rfl

/-- **Logarithmic potential equation** (Eq. (2.16), `\label{eqf}`):
$\nabla^2 f - |\nabla f|^2 = \gamma$. -/
def PotentialLaplaceEq (γ : ℝ) (f : M → ℝ) (x : M) : Prop :=
  laplaceBeltrami I f x - ‖mgradient I f x‖ ^ 2 = γ

@[simp]
theorem potentialLaplaceEq_iff (γ : ℝ) (f : M → ℝ) (x : M) :
    PotentialLaplaceEq I γ f x ↔ laplaceBeltrami I f x - ‖mgradient I f x‖ ^ 2 = γ :=
  Iff.rfl

variable [T2Space M]

/-- **Static-orthogonal metric field equation** (Eq. (2.7), `\label{eisnteinstatic}`):
$\beta N (R_{ij} - \frac{1}{2} g_{ij} R + g_{ij} \Lambda) - \beta(\nabla_{ij} N -
g_{ij} \nabla^2 N) + \alpha N^{-1}(\nabla_i N \nabla_j N - \frac{1}{2} g_{ij}|\nabla N|^2) = 0$. -/
def StaticMetricEom (α β Λ : ℝ) (N : M → ℝ) (x : M) (u v : TangentSpace I x) : Prop :=
  let cov := leviCivitaConnection I M
  β * N x * (cov.ricciTensor x u v - (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ u v +
      Λ * inner ℝ u v) -
    β * (hessian I N x u v - laplaceBeltrami I N x * inner ℝ u v) +
    α * (N x)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v -
      (1 / 2 : ℝ) * ‖mgradient I N x‖ ^ 2 * inner ℝ u v) = 0

@[simp]
theorem staticMetricEom_iff (α β Λ : ℝ) (N : M → ℝ) (x : M) (u v : TangentSpace I x) :
    StaticMetricEom I α β Λ N x u v ↔
      let cov := leviCivitaConnection I M
      β * N x * (cov.ricciTensor x u v - (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ u v +
          Λ * inner ℝ u v) -
        β * (hessian I N x u v - laplaceBeltrami I N x * inner ℝ u v) +
        α * (N x)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v -
          (1 / 2 : ℝ) * ‖mgradient I N x‖ ^ 2 * inner ℝ u v) = 0 :=
  Iff.rfl

/-- **Static-orthogonal Hamiltonian constraint** (Eq. (2.8), `\label{hamiltoniancstatic}`):
$\beta(R - 2\Lambda) - \alpha(2 N^{-1}\nabla^2 N - N^{-2}|\nabla N|^2) = 0$. -/
def StaticHamiltonianConstraint (α β Λ : ℝ) (N : M → ℝ) (x : M) : Prop :=
  let cov := leviCivitaConnection I M
  β * (cov.scalarCurvature x - 2 * Λ) -
    α * (2 * (N x)⁻¹ * laplaceBeltrami I N x - (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2) = 0

@[simp]
theorem staticHamiltonianConstraint_iff (α β Λ : ℝ) (N : M → ℝ) (x : M) :
    StaticHamiltonianConstraint I α β Λ N x ↔
      let cov := leviCivitaConnection I M
      β * (cov.scalarCurvature x - 2 * Λ) -
        α * (2 * (N x)⁻¹ * laplaceBeltrami I N x - (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2) = 0 :=
  Iff.rfl

/-- **Static-orthogonal solution of the large-distance Hořava effective action**
(Eqs. (2.7)–(2.8)) with smooth nonvanishing lapse $N$. -/
structure IsStaticOrthogonalHoravaSolution (α β Λ : ℝ) (N : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ N
  lapse_ne_zero : ∀ x, N x ≠ 0
  metric_eom : ∀ (x : M) (u v : TangentSpace I x), StaticMetricEom I α β Λ N x u v
  hamiltonian_constraint : ∀ x, StaticHamiltonianConstraint I α β Λ N x

/-- **Trace equation** (Eq. (2.9)):
$\beta(R - 6\Lambda) - 4\beta N^{-1}\nabla^2 N + \alpha N^{-2}|\nabla N|^2 = 0$. -/
def StaticMetricTraceEq (α β Λ : ℝ) (N : M → ℝ) (x : M) : Prop :=
  let cov := leviCivitaConnection I M
  β * (cov.scalarCurvature x - 6 * Λ) - 4 * β * (N x)⁻¹ * laplaceBeltrami I N x +
    α * (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 = 0

@[simp]
theorem staticMetricTraceEq_iff (α β Λ : ℝ) (N : M → ℝ) (x : M) :
    StaticMetricTraceEq I α β Λ N x ↔
      let cov := leviCivitaConnection I M
      β * (cov.scalarCurvature x - 6 * Λ) - 4 * β * (N x)⁻¹ * laplaceBeltrami I N x +
        α * (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 = 0 :=
  Iff.rfl

/-- **Reduced Hamiltonian relation** (Eq. (2.12), `\label{hamiltonianfin}`):
$\beta R + \alpha N^{-2} |\nabla N|^2 = -(3\alpha - 2\beta)\gamma$. -/
def ReducedHamiltonianEq (α β γ : ℝ) (N : M → ℝ) (x : M) : Prop :=
  let cov := leviCivitaConnection I M
  β * cov.scalarCurvature x + α * (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 = -(3 * α - 2 * β) * γ

@[simp]
theorem reducedHamiltonianEq_iff (α β γ : ℝ) (N : M → ℝ) (x : M) :
    ReducedHamiltonianEq I α β γ N x ↔
      let cov := leviCivitaConnection I M
      β * cov.scalarCurvature x + α * (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 = -(3 * α - 2 * β) * γ :=
  Iff.rfl

/-- **Reduced static-orthogonal metric equation** (Eq. (2.13), `\label{eomstaticlag}`):
$\beta R_{ij} - \beta N^{-1} \nabla_{ij} N + \alpha N^{-2} \nabla_i N \nabla_j N =
-(\alpha - \beta)\gamma g_{ij}$. -/
def ReducedMetricEq (α β γ : ℝ) (N : M → ℝ) (x : M) (u v : TangentSpace I x) : Prop :=
  let cov := leviCivitaConnection I M
  β * cov.ricciTensor x u v - β * (N x)⁻¹ * hessian I N x u v +
    α * (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v) = -(α - β) * γ * inner ℝ u v

@[simp]
theorem reducedMetricEq_iff (α β γ : ℝ) (N : M → ℝ) (x : M) (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ N x u v ↔
      let cov := leviCivitaConnection I M
      β * cov.ricciTensor x u v - β * (N x)⁻¹ * hessian I N x u v +
        α * (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v) = -(α - β) * γ * inner ℝ u v :=
  Iff.rfl

end StaticHoravaDefs

end Papers.arxiv_2609_38605
