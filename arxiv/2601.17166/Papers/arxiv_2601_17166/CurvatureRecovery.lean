module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17166.ConnectionAndMeasure
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Recovering Bakry–Émery Ricci and Riemann Curvature from Diffusion

This module formalizes Section 4.2 (`subsec:recover-curvature`, Theorem 4.6
`\label{thm:recover-curvature}`) of Amandip Sangha, *Recovering Riemannian Geometry from
Diffusion* (`arXiv:2601.17166v1`):

1. **Hilbert–Schmidt Hessian inner product (`hessianHSInner`)**: bilinear inner product
   `⟨∇²f, ∇²g⟩_{HS, g}` in any `g`-orthonormal basis of `T_x M`, basis-independence, symmetry,
   bilinearity on `C^2` functions, and diagonal norm squared `‖∇²f‖²_{HS, g}`.
2. **Weighted Bochner and polarized Bochner identities (`\eqref{eq:Bochner-BE}`,
   `\eqref{eq:Bochner-weighted}`, `\eqref{eq:Bochner-polarized}`)**: pointwise identities
   `Γ_2(f) = ‖∇²f‖²_{HS, g} + Ric_μ(∇f, ∇f)` and
   `Γ_2(f, g) = ⟨∇²f, ∇²g⟩_{HS, g} + Ric_μ(∇f, ∇g)` for
   `Ric_μ = bakryEmeryRicci I (-Real.log ∘ ρ) = Ric_g - ∇² log ρ`.
3. **Smooth 2-jet realization**: for every `x ∈ M` and `v ∈ T_x M`, existence of `f ∈ C_c^∞(M)`
   with `f(x) = 0`, `∇f(x) = v`, and `∇²f(x) = 0`.
4. **Theorem 4.6 (`thm:recover-curvature`)**: pointwise recovery `Ric_μ(v, v) = Γ_2(f)(x)` and
   `Ric_μ(v, w) = Γ_2(f, g)(x)` using vanishing-Hessian test functions, uniqueness of `Ric_μ` from
   `Γ_2`, and reduction `Ric_μ = Ric_g` when the density `ρ` is constant.
5. **From Ricci to full Riemann curvature (`lines 844–856`)**: recovery of the curvature
   operator `R(X, Y) ∇f = (∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]) ∇f` and uniqueness of the full `(1, 3)`
   Riemann curvature tensor on gradient vector fields.

## Main declarations

* `Papers.arxiv_2601_17166.hessianHSInner`
* `Papers.arxiv_2601_17166.iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci`
* `Papers.arxiv_2601_17166.bakryEmeryRicci_neg_log_recoveredMeasureDensity_apply`
* `Papers.arxiv_2601_17166.polarizedIteratedCarreDuChamp_eq_hessianHSInner_add_bakryEmeryRicci`
* `Papers.arxiv_2601_17166.exists_contMDiff_hasCompactSupport_mgradient_eq_hessian_eq_zero`
* `Papers.arxiv_2601_17166.bakryEmeryRicci_eq_iteratedCarreDuChamp_of_hessian_eq_zero`
* `Papers.arxiv_2601_17166.bakryEmeryRicci_eq_polarizedIteratedCarreDuChamp_of_hessian_eq_zero`
* `Papers.arxiv_2601_17166.bakryEmeryRicci_recovered_unique`
* `Papers.arxiv_2601_17166.bakryEmeryRicci_eq_ricciTensor_of_const_density`
* `Papers.arxiv_2601_17166.recoveredConnection_curvatureOperator_mgradient`
* `Papers.arxiv_2601_17166.recoveredConnection_curvatureTensor_unique_on_mgradient`

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`), Section 4.2 (lines 774–1093):
  * `\eqref{eq:Bochner-BE}` (lines 790–796), `\eqref{eq:Bochner-weighted}` (lines 1061–1066):
    `iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci`,
    `bakryEmeryRicci_neg_log_recoveredMeasureDensity_apply`.
  * `\eqref{eq:Bochner-polarized}` (lines 1068–1083):
    `hessianHSInner`, `polarizedIteratedCarreDuChamp_eq_hessianHSInner_add_bakryEmeryRicci`,
    `polarizedIteratedCarreDuChamp_eq_hessianHSInner_of_mvfderiv_eq_zero`.
  * Vanishing-Hessian test functions (lines 817–823, 1084–1086):
    `exists_contMDiff_hasCompactSupport_mgradient_eq_hessian_eq_zero`.
  * Theorem 4.6 (`\label{thm:recover-curvature}`, lines 830–842, 930–1093):
    `bakryEmeryRicci_eq_iteratedCarreDuChamp_of_hessian_eq_zero`,
    `bakryEmeryRicci_eq_polarizedIteratedCarreDuChamp_of_hessian_eq_zero`,
    `bakryEmeryRicci_recovered_unique`, `bakryEmeryRicci_eq_ricciTensor_of_const_density`.
  * Curvature from connection & gradients (lines 844–856):
    `recoveredConnection_curvatureOperator_mgradient`,
    `recoveredConnection_curvatureTensor_unique_on_mgradient`.

## Formalization notes

* Section 4.2 (`\eqref{eq:Bochner-BE}` line 795, line 832, Theorem 4.6
  `\label{thm:recover-curvature}` line 935, line 1057, `\eqref{eq:Bochner-weighted}` line 1063,
  line 1066): with reference measure `μ = ρ dvol_g` and generator
  `L = Δ_g + ⟨∇ log ρ, ∇·⟩_g = Δ_{-log ρ}`, the Bakry–Émery Ricci tensor appearing in
  `Γ_2(f) = ‖∇²f‖²_{HS, g} + Ric_μ(∇f, ∇f)` is `Ric_μ = Ric_g - ∇² log ρ` (corresponding to
  weight potential `-log ρ`), rather than `Ric_g + ∇² log ρ`. In `main.tex` lines 1033–1048, the
  coordinate calculation inserts a sign error on `-(∂_j f)(∂_j ∂_i log ρ)(∂_i f)` while also
  omitting the commutator `Ric_g(∇f, ∇f)` term. When `ρ` is locally constant, `∇² log ρ = 0` and
  both formulas agree with `Ric_g`.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Hilbert–Schmidt Hessian inner product and norm squared -/

section HessianHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- The Hilbert–Schmidt inner product `⟨∇²f, ∇²g⟩_{HS, g}` of the Hessians of two functions at
`x : M`, evaluated in an orthonormal basis `b` of `T_x M` with respect to
`recoveredMetric C hpos`. -/
def hessianHSInner (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f g : M → ℝ) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  ∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) *
    TauCeti.Manifold.hessian I g x (b i) (b j)

/-- Unfolding lemma for `hessianHSInner`. -/
theorem hessianHSInner_def (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hessianHSInner C hpos x b = fun f g ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      ∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) *
        TauCeti.Manifold.hessian I g x (b i) (b j) := by
  rfl

/-- Pointwise evaluation of `hessianHSInner`. -/
@[simp]
theorem hessianHSInner_apply (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f g : M → ℝ) :
    hessianHSInner C hpos x b f g =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      ∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) *
        TauCeti.Manifold.hessian I g x (b i) (b j) := by
  rfl

/-- Symmetry of `hessianHSInner`. -/
theorem hessianHSInner_comm (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f g : M → ℝ) :
    hessianHSInner C hpos x b f g = hessianHSInner C hpos x b g f := by
  simp only [hessianHSInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Diagonal specialization: `⟨∇²f, ∇²f⟩_{HS, g} = ∑ i, ∑ j, Hess f(b_i, b_j) ^ 2`. -/
theorem hessianHSInner_self (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f : M → ℝ) :
    hessianHSInner C hpos x b f f =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      ∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) ^ 2 := by
  simp only [hessianHSInner_apply, sq]

/-- Nonnegativity of the squared Hilbert–Schmidt Hessian norm. -/
theorem hessianHSInner_self_nonneg (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f : M → ℝ) :
    0 ≤ hessianHSInner C hpos x b f f := by
  rw [hessianHSInner_self]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Vanishing of `hessianHSInner` when the first function is constant. -/
theorem hessianHSInner_const_left (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (c : ℝ) (g : M → ℝ) :
    hessianHSInner C hpos x b (fun _ ↦ c) g = 0 := by
  simp

/-- Vanishing of `hessianHSInner` when the second function is constant. -/
theorem hessianHSInner_const_right (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f : M → ℝ) (c : ℝ) :
    hessianHSInner C hpos x b f (fun _ ↦ c) = 0 := by
  simp

/-- Additivity of `hessianHSInner` in the first function for `C^2` functions. -/
theorem hessianHSInner_add_left (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff I 𝓘(ℝ) 2 f₂)
    (g : M → ℝ) :
    hessianHSInner C hpos x b (f₁ + f₂) g =
      hessianHSInner C hpos x b f₁ g + hessianHSInner C hpos x b f₂ g := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp only [hessianHSInner_apply, TauCeti.Manifold.hessian_add I hf₁ hf₂, add_mul,
    Finset.sum_add_distrib]

/-- Additivity of `hessianHSInner` in the second function for `C^2` functions. -/
theorem hessianHSInner_add_right (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f : M → ℝ) {g₁ g₂ : M → ℝ} (hg₁ : ContMDiff I 𝓘(ℝ) 2 g₁)
    (hg₂ : ContMDiff I 𝓘(ℝ) 2 g₂) :
    hessianHSInner C hpos x b f (g₁ + g₂) =
      hessianHSInner C hpos x b f g₁ + hessianHSInner C hpos x b f g₂ := by
  rw [hessianHSInner_comm, hessianHSInner_add_left C hpos x b hg₁ hg₂ f,
    hessianHSInner_comm C hpos x b g₁ f, hessianHSInner_comm C hpos x b g₂ f]

/-- Scalar homogeneity of `hessianHSInner` in the first function for `C^2` functions. -/
theorem hessianHSInner_smul_left (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (g : M → ℝ) :
    hessianHSInner C hpos x b (c • f) g = c * hessianHSInner C hpos x b f g := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  simp only [hessianHSInner_apply, TauCeti.Manifold.hessian_smul I c hf, mul_assoc,
    Finset.mul_sum]

/-- Scalar homogeneity of `hessianHSInner` in the second function for `C^2` functions. -/
theorem hessianHSInner_smul_right (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (c : ℝ) (f : M → ℝ) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    hessianHSInner C hpos x b f (c • g) = c * hessianHSInner C hpos x b f g := by
  rw [hessianHSInner_comm, hessianHSInner_smul_left C hpos x b c hg f, hessianHSInner_comm]

/-- Negation of `hessianHSInner` in the first function for `C^2` functions. -/
theorem hessianHSInner_neg_left (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (g : M → ℝ) :
    hessianHSInner C hpos x b (-f) g = -hessianHSInner C hpos x b f g := by
  rw [← neg_one_smul ℝ f, hessianHSInner_smul_left C hpos x b (-1) hf g, neg_one_mul]

/-- Negation of `hessianHSInner` in the second function for `C^2` functions. -/
theorem hessianHSInner_neg_right (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f : M → ℝ) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    hessianHSInner C hpos x b f (-g) = -hessianHSInner C hpos x b f g := by
  rw [← neg_one_smul ℝ g, hessianHSInner_smul_right C hpos x b (-1) f hg, neg_one_mul]

/-- Subtraction in the first argument of `hessianHSInner` for `C^2` functions. -/
theorem hessianHSInner_sub_left (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff I 𝓘(ℝ) 2 f₂)
    (g : M → ℝ) :
    hessianHSInner C hpos x b (f₁ - f₂) g =
      hessianHSInner C hpos x b f₁ g - hessianHSInner C hpos x b f₂ g := by
  have hneg : ContMDiff I 𝓘(ℝ) 2 (-f₂) := hf₂.neg
  rw [sub_eq_add_neg, hessianHSInner_add_left C hpos x b hf₁ hneg g,
    hessianHSInner_neg_left C hpos x b hf₂ g, sub_eq_add_neg]

/-- Subtraction in the second argument of `hessianHSInner` for `C^2` functions. -/
theorem hessianHSInner_sub_right (hpos : HasPosDefCometric C) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (f : M → ℝ) {g₁ g₂ : M → ℝ} (hg₁ : ContMDiff I 𝓘(ℝ) 2 g₁)
    (hg₂ : ContMDiff I 𝓘(ℝ) 2 g₂) :
    hessianHSInner C hpos x b f (g₁ - g₂) =
      hessianHSInner C hpos x b f g₁ - hessianHSInner C hpos x b f g₂ := by
  have hneg : ContMDiff I 𝓘(ℝ) 2 (-g₂) := hg₂.neg
  rw [sub_eq_add_neg, hessianHSInner_add_right C hpos x b f hg₁ hneg,
    hessianHSInner_neg_right C hpos x b f hg₂, sub_eq_add_neg]

private lemma hessianHSInner_eq_trace (hpos : HasPosDefCometric C) (x : M) {κ : Type*}
    [Fintype κ]
    (e : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis κ ℝ (TangentSpace I x))
    (f g : M → ℝ) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    hessianHSInner C hpos x e f g =
      LinearMap.trace ℝ (TangentSpace I x)
        ((CovariantDerivative.leviCivitaConnection I M
              (TauCeti.Manifold.mgradient I f) x).adjoint.toLinearMap.comp
          (CovariantDerivative.leviCivitaConnection I M
            (TauCeti.Manifold.mgradient I g) x).toLinearMap) := by
  intro _ _ _
  let Tf := CovariantDerivative.leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) x
  let Tg := CovariantDerivative.leviCivitaConnection I M (TauCeti.Manifold.mgradient I g) x
  have h1 : hessianHSInner C hpos x e f g = ∑ i, inner ℝ (Tf (e i)) (Tg (e i)) := by
    rw [hessianHSInner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (j : κ) :
        TauCeti.Manifold.hessian I f x (e i) (e j) *
            TauCeti.Manifold.hessian I g x (e i) (e j) =
          inner ℝ (Tf (e i)) (e j) * inner ℝ (e j) (Tg (e i)) := by
      rw [TauCeti.Manifold.hessian_def I, TauCeti.Manifold.hessian_def I,
        real_inner_comm (CovariantDerivative.leviCivitaConnection I M _ x (e i)) (e j)]
    simp_rw [hterm]
    exact e.sum_inner_mul_inner (Tf (e i)) (Tg (e i))
  rw [h1, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (ContinuousLinearMap.adjoint_inner_right Tf (e i) (Tg (e i))).symm

/-- Basis independence of `hessianHSInner`: its value does not depend on the choice of
`g`-orthonormal basis of `T_x M`. -/
theorem hessianHSInner_eq_of_orthonormalBasis (hpos : HasPosDefCometric C) (x : M)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (b' : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι' ℝ (TangentSpace I x))
    (f g : M → ℝ) :
    hessianHSInner C hpos x b f g = hessianHSInner C hpos x b' f g :=
  (hessianHSInner_eq_trace C hpos x b f g).trans
    (hessianHSInner_eq_trace C hpos x b' f g).symm

end HessianHS

/-! ### 2. Weighted and polarized Bochner identities (`\eqref{eq:Bochner-BE}`–`-polarized`) -/

section WeightedBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

private lemma contMDiff_log_recoveredMeasureDensity (hpos : HasPosDefCometric C) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) := fun y ↦
  (Real.contDiffAt_log.2 (recoveredMeasureDensity_pos C hpos y).ne').comp_contMDiffAt
    (contMDiff_recoveredMeasureDensity C hpos y)

private lemma contMDiff_neg_log_recoveredMeasureDensity (hpos : HasPosDefCometric C) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) :=
  (contMDiff_log_recoveredMeasureDensity C hpos).neg

/-- **Weighted Bochner identity (`\eqref{eq:Bochner-BE}`, `\eqref{eq:Bochner-weighted}`, with
corrected sign on `∇² log ρ`):** for all `f ∈ C^∞(M)`, `x ∈ M`, and any `g`-orthonormal basis
`b` of `T_x M`,
`Γ_2(f)(x) = ‖∇²f‖²_{HS, g}(x) + Ric_{-log ρ}(∇f(x), ∇f(x))`. -/
theorem iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci (hpos : HasPosDefCometric C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    iteratedCarreDuChamp C f x =
      (∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) ^ 2) +
        TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x
          (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I f x) := by
  intro _
  let φ : M → ℝ := fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_neg_log_recoveredMeasureDensity C hpos
  have hgamma_norm :
      C.gamma f f = fun y ↦ ‖TauCeti.Manifold.mgradient I f y‖ ^ 2 := funext fun y ↦
    (gamma_eq_inner_mgradient_recoveredMetric C hpos hf hf y).trans
      (real_inner_self_eq_norm_sq _)
  have hgen_f : P.generator f = TauCeti.Manifold.weightedLaplacian I φ f :=
    funext (generator_eq_weightedLaplacian C hpos hf)
  have hL1 : P.generator (C.gamma f f) x =
      TauCeti.Manifold.weightedLaplacian I φ
        (fun y ↦ ‖TauCeti.Manifold.mgradient I f y‖ ^ 2) x := by
    rw [hgamma_norm]
    exact generator_eq_weightedLaplacian C hpos (C.gamma_smooth hf hf |> fun _ ↦ by
      have : (fun y ↦ ‖TauCeti.Manifold.mgradient I f y‖ ^ 2) = C.gamma f f := hgamma_norm.symm
      rw [this]; exact C.gamma_smooth hf hf) x
  have hL2 : C.gamma f (P.generator f) x =
      inner ℝ (TauCeti.Manifold.mgradient I f x)
        (TauCeti.Manifold.mgradient I (TauCeti.Manifold.weightedLaplacian I φ f) x) := by
    rw [gamma_eq_inner_mgradient_recoveredMetric C hpos hf (P.generator_smooth hf) x, hgen_f]
  have hboch := TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient hφ hf x b
  rw [iteratedCarreDuChamp_apply, hL1, hL2, hboch]
  ring

/-- **Expanded form of the weighted Bakry–Émery Ricci tensor (with repaired sign):**
`Ric_{-log ρ}(u, v) = Ric_g(u, v) - ∇²(log ρ)(u, v)`. See `Formalization notes` in the module
docstring. -/
theorem bakryEmeryRicci_neg_log_recoveredMeasureDensity_apply (hpos : HasPosDefCometric C)
    (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    ∀ u v : TangentSpace I x,
      TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x u v =
        (recoveredConnection C hpos).ricciTensor x u v -
          TauCeti.Manifold.hessian I
            (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x u v := by
  intro _ _ u v
  have hlog : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) :=
    (contMDiff_log_recoveredMeasureDensity C hpos).of_le (by simp)
  rw [TauCeti.Manifold.bakryEmeryRicci_apply]
  have hhess : TauCeti.Manifold.hessian I
        (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x u v =
      -TauCeti.Manifold.hessian I
        (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) x u v := by
    have hfun : (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) =
        (-1 : ℝ) • (fun y ↦ Real.log (recoveredMeasureDensity C hpos y)) := by
      ext y; simp
    rw [hfun, TauCeti.Manifold.hessian_smul I (-1) hlog x u v, neg_one_mul]
  have hric : (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      (recoveredConnection C hpos).ricciTensor x u v := by
    simp_rw [recoveredConnection_def]
  rw [hric, hhess, sub_eq_add_neg]

/-- Symmetry of the recovered Bakry–Émery Ricci tensor `Ric_{-log ρ}` at every `x ∈ M`. -/
theorem bakryEmeryRicci_neg_log_recoveredMeasureDensity_comm (hpos : HasPosDefCometric C)
    (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    ∀ u v : TangentSpace I x,
      TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x u v =
        TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x v u := by
  intro _ u v
  exact TauCeti.Manifold.bakryEmeryRicci_comm
    ((contMDiff_neg_log_recoveredMeasureDensity C hpos).of_le (by simp) x) u v

/-- **Polarized Bochner identity (`\eqref{eq:Bochner-polarized}`):** for all `f, g ∈ C^∞(M)`,
`x ∈ M`, and any `g`-orthonormal basis `b` of `T_x M`,
`Γ_2(f, g)(x) = ⟨∇²f, ∇²g⟩_{HS, g}(x) + Ric_{-log ρ}(∇f(x), ∇g(x))`. -/
theorem polarizedIteratedCarreDuChamp_eq_hessianHSInner_add_bakryEmeryRicci
    (hpos : HasPosDefCometric C) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    polarizedIteratedCarreDuChamp C f g x =
      hessianHSInner C hpos x b f g +
        TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x
          (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x) := by
  intro _
  let φ : M → ℝ := fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have hg2 : ContMDiff I 𝓘(ℝ) 2 g := hg.of_le (by simp)
  have hf1 : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hg1 : MDifferentiable I 𝓘(ℝ) g := hg.mdifferentiable (by simp)
  have hfg_add : ContMDiff I 𝓘(ℝ) ∞ (f + g) := hf.add hg
  have hfg_sub : ContMDiff I 𝓘(ℝ) ∞ (f - g) := hf.sub hg
  have hadd_g2 := iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci C hpos hfg_add x b
  have hsub_g2 := iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci C hpos hfg_sub x b
  dsimp only at hadd_g2 hsub_g2
  rw [← hessianHSInner_self C hpos x b (f + g)] at hadd_g2
  rw [← hessianHSInner_self C hpos x b (f - g)] at hsub_g2
  have hHS_add : hessianHSInner C hpos x b (f + g) (f + g) =
      hessianHSInner C hpos x b f f + 2 * hessianHSInner C hpos x b f g +
        hessianHSInner C hpos x b g g := by
    rw [hessianHSInner_add_left C hpos x b hf2 hg2 (f + g),
      hessianHSInner_add_right C hpos x b f hf2 hg2,
      hessianHSInner_add_right C hpos x b g hf2 hg2,
      hessianHSInner_comm C hpos x b g f]
    ring
  have hHS_sub : hessianHSInner C hpos x b (f - g) (f - g) =
      hessianHSInner C hpos x b f f - 2 * hessianHSInner C hpos x b f g +
        hessianHSInner C hpos x b g g := by
    rw [hessianHSInner_sub_left C hpos x b hf2 hg2 (f - g),
      hessianHSInner_sub_right C hpos x b f hf2 hg2,
      hessianHSInner_sub_right C hpos x b g hf2 hg2,
      hessianHSInner_comm C hpos x b g f]
    ring
  have hgrad_add : TauCeti.Manifold.mgradient I (f + g) x =
      TauCeti.Manifold.mgradient I f x + TauCeti.Manifold.mgradient I g x := by
    rw [TauCeti.Manifold.mgradient_add hf1 hg1, Pi.add_apply]
  have hgrad_sub : TauCeti.Manifold.mgradient I (f - g) x =
      TauCeti.Manifold.mgradient I f x - TauCeti.Manifold.mgradient I g x := by
    rw [sub_eq_add_neg, TauCeti.Manifold.mgradient_add hf1 hg1.neg, Pi.add_apply,
      TauCeti.Manifold.mgradient_neg, sub_eq_add_neg]
  let R := TauCeti.Manifold.bakryEmeryRicci I φ x
  have hsymm : R (TauCeti.Manifold.mgradient I g x) (TauCeti.Manifold.mgradient I f x) =
      R (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x) :=
    bakryEmeryRicci_neg_log_recoveredMeasureDensity_comm C hpos x _ _
  have hR_add :
      R (TauCeti.Manifold.mgradient I (f + g) x) (TauCeti.Manifold.mgradient I (f + g) x) =
        R (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I f x) +
          2 * R (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x) +
          R (TauCeti.Manifold.mgradient I g x) (TauCeti.Manifold.mgradient I g x) := by
    simp only [hgrad_add, map_add, LinearMap.add_apply, hsymm]; ring
  have hR_sub :
      R (TauCeti.Manifold.mgradient I (f - g) x) (TauCeti.Manifold.mgradient I (f - g) x) =
        R (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I f x) -
          2 * R (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x) +
          R (TauCeti.Manifold.mgradient I g x) (TauCeti.Manifold.mgradient I g x) := by
    simp only [hgrad_sub, map_sub, LinearMap.sub_apply, hsymm]; ring
  rw [polarizedIteratedCarreDuChamp_apply, hadd_g2, hsub_g2, hHS_add, hHS_sub]
  change (1 / 4 : ℝ) * (_ + R (TauCeti.Manifold.mgradient I (f + g) x) _ -
      (_ + R (TauCeti.Manifold.mgradient I (f - g) x) _)) = _
  rw [hR_add, hR_sub]
  ring

/-- When `df_x = 0` (`mgradient I f x = 0`), the Ricci term drops out of the polarized Bochner
identity and `Γ_2(f, g)(x) = ⟨∇²f, ∇²g⟩_{HS, g}(x)` (`main.tex` lines 1082–1083). -/
theorem polarizedIteratedCarreDuChamp_eq_hessianHSInner_of_mvfderiv_eq_zero
    (hpos : HasPosDefCometric C) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {x : M} (hdf : mvfderiv I f x = 0) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    polarizedIteratedCarreDuChamp C f g x = hessianHSInner C hpos x b f g := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  rw [polarizedIteratedCarreDuChamp_eq_hessianHSInner_add_bakryEmeryRicci C hpos hf hg x b,
    TauCeti.Manifold.mgradient_eq_zero_iff.2 hdf, map_zero, LinearMap.zero_apply, add_zero]

end WeightedBochner

/-! ### 3. Smooth 2-jet realization (`∇f(x) = v` and `∇²f(x) = 0`) -/

section TwoJetRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- **Smooth 2-jet realization (`main.tex` lines 817–823, 1084–1086):** for every `x ∈ M` and
`v ∈ T_x M`, there exists `f ∈ C_c^∞(M)` with `f(x) = 0`, `∇f(x) = v`, and `∇²f(x) = 0`. -/
theorem exists_contMDiff_hasCompactSupport_mgradient_eq_hessian_eq_zero
    (hpos : HasPosDefCometric C) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    ∀ v : TangentSpace I x, ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ f x = 0 ∧
        TauCeti.Manifold.mgradient I f x = v ∧
        ∀ u w : TangentSpace I x, TauCeti.Manifold.hessian I f x u w = 0 := by
  intro _ v
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let φ := extChartAt I x
  let z₀ := φ x
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) x
  let cov := CovariantDerivative.leviCivitaConnection I M
  let Γ₀ : E →L[ℝ] E →L[ℝ] E :=
    TauCeti.Manifold.christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) x
  let αT : TangentSpace I x →L[ℝ] ℝ := (recoveredMetric C hpos).inner x v
  let α : E →L[ℝ] ℝ := αT.comp (e.symmL ℝ x)
  have hα_apply (w : TangentSpace I x) : α w = inner ℝ v w := by
    let wE : E := w
    change αT (e.symmL ℝ x wE) = inner ℝ v wE
    dsimp only [e]
    rw [TauCeti.Manifold.symmL_trivializationAt_self]
    rfl
  let q : E → ℝ := fun z ↦ α (z - z₀) + (1 / 2 : ℝ) * α (Γ₀ (z - z₀) (z - z₀))
  have hΓ_symm (a c : E) : Γ₀ a c = Γ₀ c a :=
    TauCeti.Manifold.christoffelMap_comm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I))
      b x (mem_extChartAt_source x) a c
  have hq_sm : ContDiff ℝ ∞ q := by
    have hdiff : ContDiff ℝ ∞ (fun z : E ↦ z - z₀) := contDiff_id.sub contDiff_const
    have hquad : ContDiff ℝ ∞ (fun z : E ↦ Γ₀ (z - z₀) (z - z₀)) :=
      (contDiff_const.clm_apply hdiff).clm_apply hdiff
    exact (α.contDiff.comp hdiff).add (contDiff_const.mul (α.contDiff.comp hquad))
  have htarget : φ.target ∈ 𝓝 z₀ := extChartAt_target_mem_nhds (I := I) x
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp htarget
  let bump : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hbump_sub : closedBall z₀ bump.rOut ⊆ φ.target :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  let w : E → ℝ := fun z ↦ bump z * q z
  have hw_sm : ContDiff ℝ ∞ w := bump.contDiff.mul hq_sm
  have hw_supp : tsupport w ⊆ closedBall z₀ bump.rOut :=
    (tsupport_mul_subset_left (f := bump) (g := q)).trans (bump.tsupport_eq ▸ Subset.rfl)
  have hw_cpct : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ bump.rOut)
      ((subset_tsupport w).trans hw_supp)
  obtain ⟨f, hf_sm, hf_cpct, _, hf_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x)
      hw_sm hw_cpct (hw_supp.trans hbump_sub)
  have hx_src : x ∈ φ.source := mem_extChartAt_source x
  have hfx : f x = 0 := by
    have hzx : φ.symm z₀ = x := φ.left_inv hx_src
    rw [← hzx, hf_eq z₀ (φ.map_source hx_src)]
    simp [w, q]
  have hev : f ∘ φ.symm =ᶠ[𝓝 z₀] q := by
    have h_in : ball z₀ bump.rIn ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self bump.rIn_pos)
    filter_upwards [h_in] with z hz
    have hz_tgt : z ∈ φ.target :=
      hbump_sub (ball_subset_closedBall (ball_subset_ball bump.rIn_lt_rOut.le hz))
    dsimp only [Function.comp_apply]
    rw [hf_eq z hz_tgt]
    simp [w, bump.one_of_mem_closedBall (ball_subset_closedBall hz)]
  let Dq : E → E →L[ℝ] ℝ := fun z ↦ α + α.comp (Γ₀ (z - z₀))
  have hDq (z : E) : HasFDerivAt q (Dq z) z := by
    have hd1 : HasFDerivAt (fun y : E ↦ α (y - z₀)) α z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        α.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)
    have hA : HasFDerivAt (fun y : E ↦ Γ₀ (y - z₀)) Γ₀ z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        Γ₀.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)
    have hB : HasFDerivAt (fun y : E ↦ y - z₀) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).sub_const z₀
    have hAB := hA.clm_apply hB
    have hαAB := (α.hasFDerivAt.comp z hAB).const_mul (1 / 2 : ℝ)
    have hsimp :
        (1 / 2 : ℝ) •
            α.comp (Γ₀ (z - z₀) ∘SL ContinuousLinearMap.id ℝ E + Γ₀.flip (z - z₀)) =
          α.comp (Γ₀ (z - z₀)) := by
      ext h
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_id', id_eq]
      rw [hΓ_symm h (z - z₀), ← two_smul ℝ (Γ₀ (z - z₀) h), map_smul, smul_eq_mul]
      ring
    rw [hsimp] at hαAB
    exact hd1.add hαAB
  have hfderiv_q (z : E) : fderiv ℝ q z = Dq z := (hDq z).fderiv
  have hmv_x : ∀ w₀ : TangentSpace I x, mvfderiv I f x w₀ = inner ℝ v w₀ := by
    intro w₀
    have heq_f : fderiv ℝ (f ∘ φ.symm) z₀ = α := by
      rw [hev.fderiv_eq, hfderiv_q z₀]
      ext h
      simp [Dq]
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, heq_f]
    exact hα_apply w₀
  have hgrad : TauCeti.Manifold.mgradient I f x = v :=
    ((TauCeti.Manifold.eq_mgradient_iff).2 fun w₀ ↦ (hmv_x w₀).symm).symm
  refine ⟨f, hf_sm, hf_cpct, hfx, hgrad, fun u w₁ ↦ ?_⟩
  let uE : E := u
  let wE : E := w₁
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hf_sm.of_le (by simp)).contMDiffAt
  let U : (y : M) → TangentSpace I y := FiberBundle.extend E u
  let W : (y : M) → TangentSpace I y := FiberBundle.extend E w₁
  have hW_md : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w₁
  have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hf2 U W hW_md
  dsimp only [U, W] at hhess
  rw [FiberBundle.extend_apply_self E u, FiberBundle.extend_apply_self E w₁] at hhess
  have hev_ext :
      (fun y ↦ mvfderiv I f y (W y)) =ᶠ[𝓝 x]
        (fun z ↦ fderiv ℝ (f ∘ (extChartAt I x).symm) z wE) ∘ (extChartAt I x : M → E) :=
    TauCeti.Manifold.mvfderiv_extend_eventuallyEq (hf_sm.of_le (by simp)).contMDiffAt w₁
  have hφ_cont : ContinuousAt (extChartAt I x : M → E) x :=
    (continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds hx_src)
  have hev_fderiv :
      (fun z ↦ fderiv ℝ (f ∘ (extChartAt I x).symm) z wE) =ᶠ[𝓝 z₀] fun z : E ↦ Dq z wE := by
    have hfderiv_ev : fderiv ℝ (f ∘ (extChartAt I x).symm) =ᶠ[𝓝 z₀] fderiv ℝ q := hev.fderiv
    filter_upwards [hfderiv_ev] with z hz
    rw [hz, hfderiv_q z]
  have hev_lhs :
      (fun y ↦ mvfderiv I f y (W y)) =ᶠ[𝓝 x]
        (fun z : E ↦ Dq z wE) ∘ (extChartAt I x : M → E) :=
    hev_ext.trans (hev_fderiv.comp_tendsto hφ_cont)
  have hDq_aff : HasFDerivAt (fun z : E ↦ Dq z wE) (α.comp (Γ₀.flip wE)) z₀ := by
    have hfun : (fun z : E ↦ Dq z wE) =
        fun z : E ↦ α wE + (α.comp (Γ₀.flip wE)) (z - z₀) := by
      ext z
      simp only [Dq, add_apply, ContinuousLinearMap.comp_apply, map_sub, sub_apply,
        ContinuousLinearMap.flip_apply]
    have hlin : HasFDerivAt (fun z : E ↦ (α.comp (Γ₀.flip wE)) (z - z₀))
        (α.comp (Γ₀.flip wE)) z₀ := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (α.comp (Γ₀.flip wE)).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)
    have hsum := (hasFDerivAt_const (α wE) z₀).add hlin
    rw [zero_add] at hsum
    rwa [hfun]
  have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x : M → E) x :=
    mdifferentiableAt_extChartAt (mem_chart_source H x)
  have hmv_φ : mvfderiv I (extChartAt I x : M → E) x u = uE := by
    rw [mvfderiv_apply_eq_mfderiv_apply,
      ← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x)]
    exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x u
  have hterm1 : mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x u = α (Γ₀ uE wE) := by
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I)
      (g := (extChartAt I x : M → E)) (φ := fun z : E ↦ Dq z wE)
      hDq_aff.differentiableAt hφ_md u
    rw [hev_lhs.mvfderiv_eq]
    change mvfderiv I ((fun z : E ↦ Dq z wE) ∘ (extChartAt I x : M → E)) x u = _
    rw [hcomp, hDq_aff.fderiv, hmv_φ]
    rfl
  have hterm2 : mvfderiv I f x (cov W x u) = α (Γ₀ wE uE) := by
    let gwu : TangentSpace I x := Γ₀ wE uE
    have hcw : cov W x u = gwu :=
      TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap b u w₁
    rw [hcw, hmv_x gwu, ← hα_apply gwu]
  rw [hhess, hterm1, hterm2, hΓ_symm uE wE, sub_self]

end TwoJetRealization

/-! ### 4. Theorem 4.6: recovering `Ric_μ` and `Ric_g` -/

section Theorem46

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- **Pointwise quadratic recovery of `Ric_μ` (`\eqref{eq:Ricmu-recovery}`):** if `f ∈ C^∞(M)`
satisfies `∇f(x) = v` and `∇²f(x) = 0`, then `Ric_{-log ρ}(v, v) = Γ_2(f)(x)`. -/
theorem bakryEmeryRicci_eq_iteratedCarreDuChamp_of_hessian_eq_zero
    (hpos : HasPosDefCometric C) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    ∀ {v : TangentSpace I x}, TauCeti.Manifold.mgradient I f x = v →
      (∀ u w : TangentSpace I x, TauCeti.Manifold.hessian I f x u w = 0) →
      TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x v v =
        iteratedCarreDuChamp C f x := by
  intro _ v hv hhess
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hboch := iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci C hpos hf x b
  simp only [hhess, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, hv] at hboch
  exact hboch.symm

/-- **Pointwise bilinear recovery of `Ric_μ` (Theorem 4.6):** if `f, g ∈ C^∞(M)` satisfy
`∇f(x) = v`, `∇g(x) = w`, `∇²f(x) = 0`, and `∇²g(x) = 0`, then
`Ric_{-log ρ}(v, w) = Γ_2(f, g)(x)`. -/
theorem bakryEmeryRicci_eq_polarizedIteratedCarreDuChamp_of_hessian_eq_zero
    (hpos : HasPosDefCometric C) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {x : M} :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    ∀ {v w : TangentSpace I x},
      TauCeti.Manifold.mgradient I f x = v → TauCeti.Manifold.mgradient I g x = w →
      (∀ u₁ u₂ : TangentSpace I x, TauCeti.Manifold.hessian I f x u₁ u₂ = 0) →
      (∀ u₁ u₂ : TangentSpace I x, TauCeti.Manifold.hessian I g x u₁ u₂ = 0) →
      TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x v w =
        polarizedIteratedCarreDuChamp C f g x := by
  intro _ v w hfv hgw hhf _
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hpol :=
    polarizedIteratedCarreDuChamp_eq_hessianHSInner_add_bakryEmeryRicci C hpos hf hg x b
  dsimp only at hpol
  have hhs : hessianHSInner C hpos x b f g = 0 := by
    rw [hessianHSInner_apply]
    simp [hhf]
  rw [hhs, zero_add, hfv, hgw] at hpol
  exact hpol.symm

/-- **Theorem 4.6 (`\label{thm:recover-curvature}`, uniqueness of `Ric_μ` from `Γ_2`):** any
symmetric bilinear form `R` on `T_x M` satisfying the weighted Bochner identity
`Γ_2(f)(x) = ‖∇²f‖²_{HS, g}(x) + R(∇f(x), ∇f(x))` for all `f ∈ C^∞(M)` coincides with
`bakryEmeryRicci I (-Real.log ∘ recoveredMeasureDensity C hpos) x`. -/
theorem bakryEmeryRicci_recovered_unique (hpos : HasPosDefCometric C) (x : M) {ι : Type*}
    [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (R : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hR_symm : ∀ u v : TangentSpace I x, R u v = R v u)
    (hR : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f →
        iteratedCarreDuChamp C f x =
          (∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) ^ 2) +
            R (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I f x)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    R = TauCeti.Manifold.bakryEmeryRicci I
      (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x := by
  intro _
  have hdiag (u : TangentSpace I x) :
      R u u = TauCeti.Manifold.bakryEmeryRicci I
        (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x u u := by
    obtain ⟨f, hf_sm, _, _, hgrad, hhess⟩ :=
      exists_contMDiff_hasCompactSupport_mgradient_eq_hessian_eq_zero C hpos x u
    have h1 := hR hf_sm
    simp only [hhess, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add, hgrad] at h1
    rw [← h1]
    exact (bakryEmeryRicci_eq_iteratedCarreDuChamp_of_hessian_eq_zero C hpos hf_sm hgrad
      hhess).symm
  ext u v
  have hR_pol : 4 * R u v = R (u + v) (u + v) - R (u - v) (u - v) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hR_symm v u]; ring
  have hB_pol :
      4 * TauCeti.Manifold.bakryEmeryRicci I
          (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x u v =
        TauCeti.Manifold.bakryEmeryRicci I
            (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x (u + v) (u + v) -
          TauCeti.Manifold.bakryEmeryRicci I
            (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x (u - v) (u - v) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      bakryEmeryRicci_neg_log_recoveredMeasureDensity_comm C hpos x v u]
    ring
  linarith [hdiag (u + v), hdiag (u - v)]

/-- **Theorem 4.6, constant-density reduction (`Ric_μ = Ric_g`):** when
`recoveredMeasureDensity C hpos` is locally constant near `x` (in particular, globally constant),
`bakryEmeryRicci I (-Real.log ∘ ρ) x` coincides with `(recoveredConnection C hpos).ricciTensor x`.
-/
theorem bakryEmeryRicci_eq_ricciTensor_of_const_density (hpos : HasPosDefCometric C) {x : M}
    (hconst : ∃ c : ℝ, recoveredMeasureDensity C hpos =ᶠ[𝓝 x] fun _ ↦ c) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    TauCeti.Manifold.bakryEmeryRicci I
        (fun y ↦ -Real.log (recoveredMeasureDensity C hpos y)) x =
      (recoveredConnection C hpos).ricciTensor x := by
  intro _ _
  obtain ⟨c, hc⟩ := hconst
  let logρ : M → ℝ := fun y ↦ Real.log (recoveredMeasureDensity C hpos y)
  have hlog_const : logρ =ᶠ[𝓝 x] fun _ ↦ Real.log c := hc.mono fun y hy ↦ by simp [logρ, hy]
  have hgrad_zero :
      (fun y ↦ TauCeti.Manifold.mgradient I logρ y) =ᶠ[𝓝 x]
        (0 : (y : M) → TangentSpace I y) := by
    filter_upwards [hlog_const.eventually_nhds] with y hy
    have hy' : logρ =ᶠ[𝓝 y] fun _ ↦ Real.log c := hy
    exact (TauCeti.Manifold.mgradient_eq_zero_iff).2 (by rw [hy'.mvfderiv_eq, mvfderiv_const])
  have hlog_sm : ContMDiff I 𝓘(ℝ) 2 logρ :=
    (contMDiff_log_recoveredMeasureDensity C hpos).of_le (by simp)
  have hgrad_md : MDiffAt (T% (TauCeti.Manifold.mgradient I logρ)) x :=
    TauCeti.Manifold.mdifferentiable_mgradient hlog_sm x
  have hcov_zero : CovariantDerivative.leviCivitaConnection I M
      (TauCeti.Manifold.mgradient I logρ) x = 0 := by
    have h0 := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    have hz : MDiffAt (T% (0 : (y : M) → TangentSpace I y)) x :=
      mdifferentiableAt_zeroSection ..
    rw [h0.congr_of_eventuallyEq hgrad_md hz Filter.univ_mem hgrad_zero,
      h0.zero (mem_univ x)]
  ext u v
  rw [bakryEmeryRicci_neg_log_recoveredMeasureDensity_apply C hpos x u v,
    TauCeti.Manifold.hessian_def, hcov_zero, zero_apply, inner_zero_left, sub_zero]

/-- **Theorem 4.6, unweighted Bochner identity:** when `recoveredMeasureDensity C hpos` is locally
constant near `x`, `Γ_2(f)(x) = ‖∇²f‖²_{HS, g}(x) + Ric_g(∇f(x), ∇f(x))` for all `f ∈ C^∞(M)`.
-/
theorem iteratedCarreDuChamp_eq_hessianHS_add_ricciTensor_of_const_density
    (hpos : HasPosDefCometric C) {x : M}
    (hconst : ∃ c : ℝ, recoveredMeasureDensity C hpos =ᶠ[𝓝 x] fun _ ↦ c)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    iteratedCarreDuChamp C f x =
      (∑ i, ∑ j, TauCeti.Manifold.hessian I f x (b i) (b j) ^ 2) +
        (recoveredConnection C hpos).ricciTensor x
          (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I f x) := by
  intro _ _
  rw [iteratedCarreDuChamp_eq_hessianHS_add_bakryEmeryRicci C hpos hf x b,
    bakryEmeryRicci_eq_ricciTensor_of_const_density C hpos hconst]

end Theorem46

/-! ### 5. Full Riemann curvature from connection and gradients (`main.tex` lines 844–856) -/

section FullCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- **Riemann curvature commutator identity on gradients (`main.tex` lines 847–856):** for all
smooth vector fields `X, Y` and smooth `f ∈ C^∞(M)`,
`R(X, Y)(∇f)(x) = ((∇_X ∇_Y - ∇_Y ∇_X - ∇_{[X,Y]}) ∇f)(x)`. -/
theorem recoveredConnection_curvatureOperator_mgradient (hpos : HasPosDefCometric C)
    (X Y : (y : M) → TangentSpace I y) (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    let _ : CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    (recoveredConnection C hpos).curvatureOperator X Y (TauCeti.Manifold.mgradient I f) x =
      (recoveredConnection C hpos).curvatureTensor x (X x) (Y x)
        (TauCeti.Manifold.mgradient I f x) ∧
    (recoveredConnection C hpos).curvatureTensor x (X x) (Y x)
        (TauCeti.Manifold.mgradient I f x) =
      (recoveredConnection C hpos)
          (fun y ↦ (recoveredConnection C hpos) (TauCeti.Manifold.mgradient I f) y (Y y))
          x (X x) -
        (recoveredConnection C hpos)
          (fun y ↦ (recoveredConnection C hpos) (TauCeti.Manifold.mgradient I f) y (X y))
          x (Y x) -
        (recoveredConnection C hpos) (TauCeti.Manifold.mgradient I f) x
          (VectorField.mlieBracket I X Y x) := by
  intro _ _
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : ContMDiff I I.tangent ∞ (T% (TauCeti.Manifold.mgradient I f)) :=
    TauCeti.Manifold.contMDiff_mgradient hf
  have htensor := CovariantDerivative.curvatureTensor_apply (recoveredConnection C hpos) x
    hX hY hgrad
  refine ⟨htensor.symm, ?_⟩
  rw [htensor, CovariantDerivative.curvatureOperator_apply]

/-- **Uniqueness of the full Riemann curvature tensor from gradient commutators:** any trilinear
map `R : T_x M →ₗ T_x M →ₗ T_x M →ₗ T_x M` agreeing with
`(recoveredConnection C hpos).curvatureOperator X Y (∇f) x` for all smooth `X, Y` and
`f ∈ C^∞(M)` equals `(recoveredConnection C hpos).curvatureTensor x`. -/
theorem recoveredConnection_curvatureTensor_unique_on_mgradient (hpos : HasPosDefCometric C)
    (x : M)
    (R : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hR : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      ∀ (X Y : (y : M) → TangentSpace I y) (f : M → ℝ),
        ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
        ContMDiff I 𝓘(ℝ) ∞ f →
        R (X x) (Y x) (TauCeti.Manifold.mgradient I f x) =
          (recoveredConnection C hpos).curvatureOperator X Y
            (TauCeti.Manifold.mgradient I f) x) :
    let _ : CovariantDerivative.ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    R = (recoveredConnection C hpos).curvatureTensor x := by
  intro _
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  ext u v w
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨f, hf_sm, _, _, hgrad, _⟩ :=
    exists_contMDiff_hasCompactSupport_mgradient_eq_hessian_eq_zero C hpos x w
  have h1 := hR X Y f hX hY hf_sm
  have h2 := (recoveredConnection_curvatureOperator_mgradient C hpos X Y hX hY hf_sm x).1
  rw [hgrad] at h1 h2
  exact h1.trans h2

end FullCurvature

end Papers.arxiv_2601_17166

end
