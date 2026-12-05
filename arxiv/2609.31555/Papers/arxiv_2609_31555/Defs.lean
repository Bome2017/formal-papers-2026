module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Boundary Value Correction for the Boundary Element Method", arXiv:2609.31555,
   https://arxiv.org/abs/2609.31555. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.CalderonForm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Core Definitions for Boundary Value Correction in the Boundary Element Method

Foundational definitions and API lemmas for Erik Burman, Peter Hansbo, and Mats G. Larson,
*Boundary Value Correction for the Boundary Element Method* (`arXiv:2609.31555`):

1. **Fundamental solutions and layer potentials** (Section 2.1): 2D and 3D Laplace Green's
   functions `laplaceGreen2D` and `laplaceGreen3D`, single- and double-layer potentials
   `singleLayerPotential` and `doubleLayerPotential`, interior representation
   `harmonicRepresentation`, and discrete potential reconstruction `discreteReconstruction`.
2. **Trace and energy error norms** (Sections 2.3, 4.1, 5): product trace norm `traceSpaceNorm`,
   weighted $L^2$ multiplication `weightMulLp` and norm `weightedL2Norm`, corrected
   Calderón--penalty norm `correctedErrorNorm`, and reduced flux norm `reducedFluxNorm`.
3. **Corrected and reduced variational formulations** (Sections 3.2, 5, 6.6, Appendix A.4):
   corrected Dirichlet penalty form `dirichletPenaltyForm`, load `dirichletLoad`, full bilinear
   form `correctedCalderonForm`, discrete variational condition `IsDiscreteCorrectedSolution`,
   alternative penalty variant `altDirichletPenaltyForm` / `altDirichletLoad` /
   `altCorrectedCalderonForm`, exact-solution residuals `exactResidualOne` / `exactResidualTwo`,
   inconsistent half-coefficient diagnostic `halfPenaltyForm`, and reduced formulation
   `reducedForm` / `reducedLoad` / `reducedDirichletRecovery` / `IsDiscreteReducedSolution`.
4. **Surrogate normal-ray geometry and Taylor remainder** (Section 3.1): normal-ray lift
   `normalRayLift`, surrogate exact traces `surrogateDirichletTrace` and `surrogateNormalFlux`,
   lifted boundary datum `liftedBoundaryData`, and 1D normal Taylor integral remainder
   `normalTaylorRemainder`.

## Main declarations

* `Papers.arxiv_2609_31555.laplaceGreen2D`, `Papers.arxiv_2609_31555.laplaceGreen3D`
* `Papers.arxiv_2609_31555.singleLayerPotential`,
  `Papers.arxiv_2609_31555.doubleLayerPotential`
* `Papers.arxiv_2609_31555.harmonicRepresentation`,
  `Papers.arxiv_2609_31555.discreteReconstruction`
* `Papers.arxiv_2609_31555.traceSpaceNorm`, `Papers.arxiv_2609_31555.weightedL2Norm`,
  `Papers.arxiv_2609_31555.weightMulLp`, `Papers.arxiv_2609_31555.correctedErrorNorm`,
  `Papers.arxiv_2609_31555.reducedFluxNorm`
* `Papers.arxiv_2609_31555.dirichletPenaltyForm`, `Papers.arxiv_2609_31555.dirichletLoad`,
  `Papers.arxiv_2609_31555.correctedCalderonForm`,
  `Papers.arxiv_2609_31555.IsDiscreteCorrectedSolution`
* `Papers.arxiv_2609_31555.altDirichletPenaltyForm`,
  `Papers.arxiv_2609_31555.altDirichletLoad`,
  `Papers.arxiv_2609_31555.altCorrectedCalderonForm`,
  `Papers.arxiv_2609_31555.exactResidualOne`, `Papers.arxiv_2609_31555.exactResidualTwo`,
  `Papers.arxiv_2609_31555.halfPenaltyForm`
* `Papers.arxiv_2609_31555.reducedForm`, `Papers.arxiv_2609_31555.reducedLoad`,
  `Papers.arxiv_2609_31555.reducedDirichletRecovery`,
  `Papers.arxiv_2609_31555.IsDiscreteReducedSolution`
* `Papers.arxiv_2609_31555.normalRayLift`,
  `Papers.arxiv_2609_31555.surrogateDirichletTrace`,
  `Papers.arxiv_2609_31555.surrogateNormalFlux`,
  `Papers.arxiv_2609_31555.liftedBoundaryData`,
  `Papers.arxiv_2609_31555.normalTaylorRemainder`

## Source correspondence

* `boundary_operators_v5.tex` (–)
* `method_v5.tex` (–)
* `analysis_v5.tex`
* `remark_reduced.tex`
  (–)
* `numerical_experiments_v7.tex`
* `technical_results_v5.tex`
  (–)

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2609_31555

/-! ### 1. Fundamental Solutions and Layer Potentials -/

section LayerPotentials

/-- Two-dimensional Laplace Green's function $G_0(x, y) = -\frac{1}{2\pi}\log\|x - y\|$. -/
noncomputable def laplaceGreen2D (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.log ‖x - y‖

/-- Definitional unfolding of `laplaceGreen2D`. -/
theorem laplaceGreen2D_def (x y : EuclideanSpace ℝ (Fin 2)) :
    laplaceGreen2D x y = -(1 / (2 * Real.pi)) * Real.log ‖x - y‖ := by
  rw [laplaceGreen2D]

/-- `laplaceGreen2D` coincides with `BoundaryElement.singleLayerKernel`. -/
theorem laplaceGreen2D_eq_singleLayerKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    laplaceGreen2D x y = BoundaryElement.singleLayerKernel x y := by
  rw [laplaceGreen2D_def, BoundaryElement.singleLayerKernel_def]

/-- Three-dimensional Laplace Green's function $G_0(x, y) = \frac{1}{4\pi\|x - y\|}$. -/
noncomputable def laplaceGreen3D (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi * ‖x - y‖)⁻¹

/-- Definitional unfolding of `laplaceGreen3D`. -/
theorem laplaceGreen3D_def (x y : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D x y = (4 * Real.pi * ‖x - y‖)⁻¹ := by
  rw [laplaceGreen3D]

/-- `laplaceGreen3D` coincides with `TauCeti.newtonianKernel 3 (x - y)`. -/
theorem laplaceGreen3D_eq_newtonianKernel (x y : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D x y = TauCeti.newtonianKernel 3 (x - y) := by
  rw [laplaceGreen3D_def, TauCeti.newtonianKernel_three]

/-- Single-layer potential $(\Psi^0_{SL}\phi)(x) = \int_\Gamma G_0(x, y)\,\phi(y)\,dS(y)$ on a
surface $\Gamma$ with surface measure $\mu_\Gamma$. -/
noncomputable def singleLayerPotential {Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (green : EuclideanSpace ℝ (Fin 3) → Γ → ℝ)
    (φ : Γ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, green x y * φ y ∂μΓ

/-- Definitional unfolding of `singleLayerPotential`. -/
theorem singleLayerPotential_def {Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (green : EuclideanSpace ℝ (Fin 3) → Γ → ℝ)
    (φ : Γ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    singleLayerPotential μΓ green φ x = ∫ y, green x y * φ y ∂μΓ := by
  rw [singleLayerPotential]

/-- Double-layer potential
$(\Psi^0_{DL}\phi)(x) = \int_\Gamma \gamma_{N,y}G_0(x, y)\,\phi(y)\,dS(y)$ on a surface $\Gamma$
with surface measure $\mu_\Gamma$. -/
noncomputable def doubleLayerPotential {Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (normalGreen : EuclideanSpace ℝ (Fin 3) → Γ → ℝ)
    (φ : Γ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, normalGreen x y * φ y ∂μΓ

/-- Definitional unfolding of `doubleLayerPotential`. -/
theorem doubleLayerPotential_def {Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (normalGreen : EuclideanSpace ℝ (Fin 3) → Γ → ℝ)
    (φ : Γ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential μΓ normalGreen φ x = ∫ y, normalGreen x y * φ y ∂μΓ := by
  rw [doubleLayerPotential]

/-- Interior harmonic representation formula
$u_{\mathrm{rep}}(x) = -\Psi^0_{DL}(\gamma_D u)(x) + \Psi^0_{SL}(\gamma_N u)(x)$. -/
noncomputable def harmonicRepresentation {Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (green normalGreen : EuclideanSpace ℝ (Fin 3) → Γ → ℝ)
    (dirTrace neuTrace : Γ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -doubleLayerPotential μΓ normalGreen dirTrace x +
    singleLayerPotential μΓ green neuTrace x

/-- Definitional unfolding of `harmonicRepresentation`. -/
theorem harmonicRepresentation_def {Γ : Type*} [MeasurableSpace Γ]
    (μΓ : Measure Γ) (green normalGreen : EuclideanSpace ℝ (Fin 3) → Γ → ℝ)
    (dirTrace neuTrace : Γ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    harmonicRepresentation μΓ green normalGreen dirTrace neuTrace x =
      -doubleLayerPotential μΓ normalGreen dirTrace x +
        singleLayerPotential μΓ green neuTrace x := by
  rw [harmonicRepresentation]

/-- Discrete potential reconstruction in $\Omega_h$ from surrogate boundary traces
$(\lambda_h, u_h)$:
$\tilde{u}_h(x) = -\Psi^0_{DL,\Gamma_h} u_h(x) + \Psi^0_{SL,\Gamma_h} \lambda_h(x)$. -/
noncomputable def discreteReconstruction {Γh : Type*} [MeasurableSpace Γh]
    (μΓh : Measure Γh) (green normalGreen : EuclideanSpace ℝ (Fin 3) → Γh → ℝ)
    (lamh uh : Γh → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -doubleLayerPotential μΓh normalGreen uh x +
    singleLayerPotential μΓh green lamh x

/-- Definitional unfolding of `discreteReconstruction`. -/
theorem discreteReconstruction_def {Γh : Type*} [MeasurableSpace Γh]
    (μΓh : Measure Γh) (green normalGreen : EuclideanSpace ℝ (Fin 3) → Γh → ℝ)
    (lamh uh : Γh → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteReconstruction μΓh green normalGreen lamh uh x =
      -doubleLayerPotential μΓh normalGreen uh x +
        singleLayerPotential μΓh green lamh x := by
  rw [discreteReconstruction]

end LayerPotentials

/-! ### 2. Trace Norms and Weighted $L^2(\Gamma_h)$ Operations -/

section TraceSpaceNorm

variable {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedAddCommGroup Hhalf]

/-- Product trace norm
$\lvert\!\lvert\!\lvert (\lambda, w) \rvert\!\rvert\!\rvert_{\mathcal{V}_\Gamma}
= \|\lambda\|_{H^{-1/2}(\Gamma)} + \|w\|_{H^{1/2}(\Gamma)}$. -/
def traceSpaceNorm (p : HminusHalf × Hhalf) : ℝ :=
  BoundaryElement.traceProductNorm p

/-- Definitional unfolding of `traceSpaceNorm`. -/
theorem traceSpaceNorm_def (p : HminusHalf × Hhalf) :
    traceSpaceNorm p = ‖p.1‖ + ‖p.2‖ := by
  rw [traceSpaceNorm, BoundaryElement.traceProductNorm_def]

/-- Evaluation lemma for `traceSpaceNorm`. -/
@[simp, grind =]
theorem traceSpaceNorm_apply (lam : HminusHalf) (w : Hhalf) :
    traceSpaceNorm (lam, w) = ‖lam‖ + ‖w‖ := by
  rw [traceSpaceNorm_def]

end TraceSpaceNorm

section NormsAndWeights

variable {Γh : Type*} [MeasurableSpace Γh] {μΓh : Measure Γh}
  {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedSpace ℝ HminusHalf]
  [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]

private lemma memLp_mul_of_ae_bdd {ρ : Γh → ℝ} {δ : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (f : Lp ℝ 2 μΓh) :
    MemLp (fun x ↦ ρ x * f x) 2 μΓh := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ρ x * f x) μΓh :=
    hρ_meas.mul (Lp.aestronglyMeasurable f)
  rw [memLp_two_iff_integrable_sq hmeas]
  have hf_sq : Integrable (fun x ↦ (f x) ^ 2) μΓh :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  set D : ℝ := max δ 0
  refine (hf_sq.const_mul (D ^ 2)).mono' (hmeas.pow 2) ?_
  filter_upwards [hρ_bdd] with x hx
  rw [Real.norm_eq_abs] at hx
  rw [Real.norm_eq_abs, abs_pow, abs_mul]
  have hρD : |ρ x| ≤ D := hx.trans (le_max_left δ 0)
  have hD : 0 ≤ D := le_max_right δ 0
  calc (|ρ x| * |f x|) ^ 2
    _ = |ρ x| ^ 2 * |f x| ^ 2 := mul_pow _ _ _
    _ ≤ D ^ 2 * |f x| ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρD 2) (sq_nonneg _)
    _ = D ^ 2 * (f x) ^ 2 := by rw [sq_abs]

/-- Pointwise multiplication by an essentially bounded measurable weight
$\rho : \Gamma_h \to \mathbb{R}$ as a bounded linear map on `Lp ℝ 2 μΓh`. -/
noncomputable def weightMulLp {ρ : Γh → ℝ} {δ : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ) :
    Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh where
  toFun f := (memLp_mul_of_ae_bdd hρ_meas hρ_bdd f).toLp (fun x ↦ ρ x * f x)
  map_add' f g := by
    ext1
    have h1 := memLp_mul_of_ae_bdd hρ_meas hρ_bdd f
    have h2 := memLp_mul_of_ae_bdd hρ_meas hρ_bdd g
    filter_upwards [(memLp_mul_of_ae_bdd hρ_meas hρ_bdd (f + g)).coeFn_toLp,
      h1.coeFn_toLp, h2.coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add (h1.toLp _) (h2.toLp _)] with x hfg hf hg hadd1 hadd2
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hfg, hadd2, hf, hg, hadd1, mul_add]
  map_smul' c f := by
    ext1
    simp only [RingHom.id_apply]
    have h1 := memLp_mul_of_ae_bdd hρ_meas hρ_bdd f
    filter_upwards [(memLp_mul_of_ae_bdd hρ_meas hρ_bdd (c • f)).coeFn_toLp,
      h1.coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (h1.toLp _)] with x hcf hf hsmul1 hsmul2
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul1 hsmul2
    rw [hcf, hsmul2, hf, hsmul1]
    ring

/-- Almost-everywhere representative of `weightMulLp`. -/
theorem coeFn_weightMulLp {ρ : Γh → ℝ} {δ : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (f : Lp ℝ 2 μΓh) :
    (weightMulLp hρ_meas hρ_bdd f : Γh → ℝ) =ᵐ[μΓh] fun x ↦ ρ x * f x := by
  rw [weightMulLp]
  exact (memLp_mul_of_ae_bdd hρ_meas hρ_bdd f).coeFn_toLp

/-- Inner product identity `⟪weightMulLp hρ_meas hρ_bdd f, g⟫_ℝ = ∫ x, ρ x * f x * g x ∂μΓh`. -/
theorem inner_weightMulLp_left {ρ : Γh → ℝ} {δ : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ μΓh)
    (hρ_bdd : ∀ᵐ x ∂μΓh, ‖ρ x‖ ≤ δ)
    (f g : Lp ℝ 2 μΓh) :
    ⟪weightMulLp hρ_meas hρ_bdd f, g⟫_ℝ = ∫ x, ρ x * f x * g x ∂μΓh := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightMulLp hρ_meas hρ_bdd f] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

/-- Weighted $L^2(\Gamma_h)$ norm $\big(\int_{\Gamma_h} w(x)\,|f(x)|^2\,dS(x)\big)^{1/2}$
for a weight $w : \Gamma_h \to \mathbb{R}$ and $f \in L^2(\Gamma_h)$. -/
noncomputable def weightedL2Norm (μΓh : Measure Γh) (w : Γh → ℝ) (f : Lp ℝ 2 μΓh) : ℝ :=
  Real.sqrt (∫ x, w x * (f x) ^ 2 ∂μΓh)

/-- Definitional unfolding of `weightedL2Norm`. -/
theorem weightedL2Norm_def (μΓh : Measure Γh) (w : Γh → ℝ) (f : Lp ℝ 2 μΓh) :
    weightedL2Norm μΓh w f = Real.sqrt (∫ x, w x * (f x) ^ 2 ∂μΓh) := by
  rw [weightedL2Norm]

/-- Nonnegativity of `weightedL2Norm`. -/
theorem weightedL2Norm_nonneg (μΓh : Measure Γh) (w : Γh → ℝ) (f : Lp ℝ 2 μΓh) :
    0 ≤ weightedL2Norm μΓh w f := by
  rw [weightedL2Norm_def]
  exact Real.sqrt_nonneg _

/-- Squared `weightedL2Norm` equals the weighted $L^2$ integral when the weight is nonnegative
almost everywhere. -/
theorem weightedL2Norm_sq_eq {w : Γh → ℝ} (hw : ∀ᵐ x ∂μΓh, 0 ≤ w x) (f : Lp ℝ 2 μΓh) :
    weightedL2Norm μΓh w f ^ 2 = ∫ x, w x * (f x) ^ 2 ∂μΓh := by
  rw [weightedL2Norm_def]
  refine Real.sq_sqrt (integral_nonneg_of_ae ?_)
  filter_upwards [hw] with x hx
  exact mul_nonneg hx (sq_nonneg _)

/-- Corrected Calderón--penalty energy norm on $\tilde{\mathcal{V}}_{\Gamma_h} =
L^2(\Gamma_h) \times H^{1/2}(\Gamma_h)$:
$\lvert\!\lvert\!\lvert (\mu, v) \rvert\!\rvert\!\rvert_{\mathcal{B}} =
\|\iota_{-1/2}\mu\|_{H^{-1/2}(\Gamma_h)} + \|v\|_{H^{1/2}(\Gamma_h)} +
\gamma^{1/2}\|\iota_{1/2}v\|_{L^2(\Gamma_h)} + \|\rho^{1/2}\mu\|_{L^2(\Gamma_h)}$. -/
noncomputable def correctedErrorNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  ‖ιMinus p.1‖ + ‖p.2‖ + Real.sqrt γ * ‖ιHalf p.2‖ + weightedL2Norm μΓh ρ p.1

/-- Definitional unfolding of `correctedErrorNorm`. -/
theorem correctedErrorNorm_def
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    correctedErrorNorm ιMinus ιHalf γ ρ p =
      ‖ιMinus p.1‖ + ‖p.2‖ + Real.sqrt γ * ‖ιHalf p.2‖ + weightedL2Norm μΓh ρ p.1 := by
  rw [correctedErrorNorm]

/-- Evaluation lemma for `correctedErrorNorm`. -/
@[simp, grind =]
theorem correctedErrorNorm_apply
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    correctedErrorNorm ιMinus ιHalf γ ρ (mu, v) =
      ‖ιMinus mu‖ + ‖v‖ + Real.sqrt γ * ‖ιHalf v‖ + weightedL2Norm μΓh ρ mu := by
  rw [correctedErrorNorm_def]

/-- Nonnegativity of `correctedErrorNorm`. -/
theorem correctedErrorNorm_nonneg
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    0 ≤ correctedErrorNorm ιMinus ιHalf γ ρ p := by
  rw [correctedErrorNorm_def]
  have h1 := norm_nonneg (ιMinus p.1)
  have h2 := norm_nonneg p.2
  have h3 := mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf p.2))
  have h4 := weightedL2Norm_nonneg μΓh ρ p.1
  linarith

/-- First-component $H^{-1/2}$ bound by `correctedErrorNorm`. -/
theorem norm_ιMinus_fst_le_correctedErrorNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    ‖ιMinus p.1‖ ≤ correctedErrorNorm ιMinus ιHalf γ ρ p := by
  rw [correctedErrorNorm_def]
  have h2 := norm_nonneg p.2
  have h3 := mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf p.2))
  have h4 := weightedL2Norm_nonneg μΓh ρ p.1
  linarith

/-- Second-component $H^{1/2}$ bound by `correctedErrorNorm`. -/
theorem norm_snd_le_correctedErrorNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    ‖p.2‖ ≤ correctedErrorNorm ιMinus ιHalf γ ρ p := by
  rw [correctedErrorNorm_def]
  have h1 := norm_nonneg (ιMinus p.1)
  have h3 := mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf p.2))
  have h4 := weightedL2Norm_nonneg μΓh ρ p.1
  linarith

/-- Weighted Dirichlet $L^2$ bound by `correctedErrorNorm`. -/
theorem sqrt_gamma_mul_norm_ιHalf_snd_le_correctedErrorNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    Real.sqrt γ * ‖ιHalf p.2‖ ≤ correctedErrorNorm ιMinus ιHalf γ ρ p := by
  rw [correctedErrorNorm_def]
  have h1 := norm_nonneg (ιMinus p.1)
  have h2 := norm_nonneg p.2
  have h4 := weightedL2Norm_nonneg μΓh ρ p.1
  linarith

/-- Weighted flux $L^2$ bound by `correctedErrorNorm`. -/
theorem weightedL2Norm_fst_le_correctedErrorNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    weightedL2Norm μΓh ρ p.1 ≤ correctedErrorNorm ιMinus ιHalf γ ρ p := by
  rw [correctedErrorNorm_def]
  have h1 := norm_nonneg (ιMinus p.1)
  have h2 := norm_nonneg p.2
  have h3 := mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf p.2))
  linarith

/-- Definiteness of `correctedErrorNorm` when `ιMinus` is injective. -/
theorem correctedErrorNorm_eq_zero_iff
    {ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf}
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (hιM_inj : Function.Injective ιMinus)
    (γ : ℝ) (ρ : Γh → ℝ)
    (p : Lp ℝ 2 μΓh × Hhalf) :
    correctedErrorNorm ιMinus ιHalf γ ρ p = 0 ↔ p = 0 := by
  constructor
  · intro h0
    rw [correctedErrorNorm_def] at h0
    have h1 := norm_nonneg (ιMinus p.1)
    have h2 := norm_nonneg p.2
    have h3 := mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (ιHalf p.2))
    have h4 := weightedL2Norm_nonneg μΓh ρ p.1
    have hp1_norm : ‖ιMinus p.1‖ = 0 := by linarith
    have hp2_norm : ‖p.2‖ = 0 := by linarith
    refine Prod.ext ?_ (norm_eq_zero.mp hp2_norm)
    exact hιM_inj ((norm_eq_zero.mp hp1_norm).trans (map_zero ιMinus).symm)
  · rintro rfl
    rw [correctedErrorNorm_def, weightedL2Norm_def]
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero, mul_zero, add_zero, zero_add]
    have h0 : (∫ x, ρ x * ((0 : Lp ℝ 2 μΓh) x) ^ 2 ∂μΓh) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 μΓh] with x hx
      rw [hx]
      simp
    rw [h0, Real.sqrt_zero]

/-- Reduced flux norm $\lvert\!\lvert\!\lvert \lambda \rvert\!\rvert\!\rvert_\rho =
\|\iota_{-1/2}\lambda\|_{H^{-1/2}(\Gamma_h)} + \|\rho^{1/2}\lambda\|_{L^2(\Gamma_h)}$ for the
reduced formulation eliminating the hypersingular operator. -/
noncomputable def reducedFluxNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ρ : Γh → ℝ) (lam : Lp ℝ 2 μΓh) : ℝ :=
  ‖ιMinus lam‖ + weightedL2Norm μΓh ρ lam

/-- Definitional unfolding of `reducedFluxNorm`. -/
theorem reducedFluxNorm_def
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ρ : Γh → ℝ) (lam : Lp ℝ 2 μΓh) :
    reducedFluxNorm ιMinus ρ lam = ‖ιMinus lam‖ + weightedL2Norm μΓh ρ lam := by
  rw [reducedFluxNorm]

/-- Nonnegativity of `reducedFluxNorm`. -/
theorem reducedFluxNorm_nonneg
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ρ : Γh → ℝ) (lam : Lp ℝ 2 μΓh) :
    0 ≤ reducedFluxNorm ιMinus ρ lam := by
  rw [reducedFluxNorm_def]
  exact add_nonneg (norm_nonneg _) (weightedL2Norm_nonneg _ _ _)

/-- First term bound by `reducedFluxNorm`. -/
theorem norm_ιMinus_le_reducedFluxNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ρ : Γh → ℝ) (lam : Lp ℝ 2 μΓh) :
    ‖ιMinus lam‖ ≤ reducedFluxNorm ιMinus ρ lam := by
  rw [reducedFluxNorm_def]
  exact le_add_of_nonneg_right (weightedL2Norm_nonneg _ _ _)

/-- Second term bound by `reducedFluxNorm`. -/
theorem weightedL2Norm_le_reducedFluxNorm
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ρ : Γh → ℝ) (lam : Lp ℝ 2 μΓh) :
    weightedL2Norm μΓh ρ lam ≤ reducedFluxNorm ιMinus ρ lam := by
  rw [reducedFluxNorm_def]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- `reducedFluxNorm` is the flux component of `correctedErrorNorm`. -/
theorem reducedFluxNorm_eq_correctedErrorNorm_zero
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (ρ : Γh → ℝ) (lam : Lp ℝ 2 μΓh) :
    reducedFluxNorm ιMinus ρ lam = correctedErrorNorm ιMinus ιHalf γ ρ (lam, 0) := by
  simp [reducedFluxNorm_def, correctedErrorNorm_def]

end NormsAndWeights

/-! ### 3. Corrected, Alternative, and Reduced Variational Formulations -/

section VariationalForms

variable {Γh : Type*} [MeasurableSpace Γh] {μΓh : Measure Γh}
  {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedSpace ℝ HminusHalf]
  [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]

/-- Corrected Dirichlet penalty bilinear form $\mathcal{B}_D$ on
$\tilde{\mathcal{V}}_{\Gamma_h} = L^2(\Gamma_h) \times H^{1/2}(\Gamma_h)$:
$\mathcal{B}_D[(\lambda, w), (\mu, v)] =
-\tfrac{1}{2}\langle \lambda, v \rangle_{\Gamma_h} +
\tfrac{1}{2}\langle w, \mu \rangle_{\Gamma_h} +
\langle \gamma(w + \rho\lambda), v \rangle_{\Gamma_h} +
\langle \rho\lambda, \mu \rangle_{\Gamma_h}$. -/
noncomputable def dirichletPenaltyForm
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  -(1 / 2 : ℝ) * ⟪p.1, ιHalf q.2⟫_ℝ + (1 / 2 : ℝ) * ⟪ιHalf p.2, q.1⟫_ℝ +
    γ * ⟪ιHalf p.2 + mulρ p.1, ιHalf q.2⟫_ℝ + ⟪mulρ p.1, q.1⟫_ℝ

/-- Definitional unfolding of `dirichletPenaltyForm`. -/
theorem dirichletPenaltyForm_def
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) :
    dirichletPenaltyForm ιHalf γ mulρ p q =
      -(1 / 2 : ℝ) * ⟪p.1, ιHalf q.2⟫_ℝ + (1 / 2 : ℝ) * ⟪ιHalf p.2, q.1⟫_ℝ +
        γ * ⟪ιHalf p.2 + mulρ p.1, ιHalf q.2⟫_ℝ + ⟪mulρ p.1, q.1⟫_ℝ := by
  rw [dirichletPenaltyForm]

/-- Evaluation lemma for `dirichletPenaltyForm`. -/
@[simp, grind =]
theorem dirichletPenaltyForm_apply
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (lam mu : Lp ℝ 2 μΓh) (w v : Hhalf) :
    dirichletPenaltyForm ιHalf γ mulρ (lam, w) (mu, v) =
      -(1 / 2 : ℝ) * ⟪lam, ιHalf v⟫_ℝ + (1 / 2 : ℝ) * ⟪ιHalf w, mu⟫_ℝ +
        γ * ⟪ιHalf w + mulρ lam, ιHalf v⟫_ℝ + ⟪mulρ lam, mu⟫_ℝ := by
  rw [dirichletPenaltyForm_def]

/-- Corrected linear load functional $\mathcal{L}_D(\mu, v) =
\langle g_h, \gamma v + \mu \rangle_{\Gamma_h}$. -/
noncomputable def dirichletLoad
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (gh : Lp ℝ 2 μΓh)
    (q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  ⟪gh, γ • ιHalf q.2 + q.1⟫_ℝ

/-- Definitional unfolding of `dirichletLoad`. -/
theorem dirichletLoad_def
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (gh : Lp ℝ 2 μΓh)
    (q : Lp ℝ 2 μΓh × Hhalf) :
    dirichletLoad ιHalf γ gh q = ⟪gh, γ • ιHalf q.2 + q.1⟫_ℝ := by
  rw [dirichletLoad]

/-- Evaluation lemma for `dirichletLoad`. -/
@[simp, grind =]
theorem dirichletLoad_apply
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (gh mu : Lp ℝ 2 μΓh) (v : Hhalf) :
    dirichletLoad ιHalf γ gh (mu, v) = ⟪gh, γ • ιHalf v + mu⟫_ℝ := by
  rw [dirichletLoad_def]

/-- Full corrected Calder\'on--penalty bilinear form
$\mathcal{A}_h((\lambda, w), (\mu, v)) =
\tilde{\mathcal{C}}_{\Gamma_h}[(\iota_{-1/2}\lambda, w), (\iota_{-1/2}\mu, v)] +
\mathcal{B}_D[(\lambda, w), (\mu, v)]$. -/
noncomputable def correctedCalderonForm
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  BoundaryElement.skewCalderonForm duality V K K' D (ιMinus p.1, p.2) (ιMinus q.1, q.2) +
    dirichletPenaltyForm ιHalf γ mulρ p q

/-- Definitional unfolding of `correctedCalderonForm`. -/
theorem correctedCalderonForm_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) :
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q =
      BoundaryElement.skewCalderonForm duality V K K' D (ιMinus p.1, p.2) (ιMinus q.1, q.2) +
        dirichletPenaltyForm ιHalf γ mulρ p q := by
  rw [correctedCalderonForm]

/-- Discrete variational problem: $x_h \in \mathcal{V}_h$ solves
$\mathcal{A}_h(x_h, z_h) = \mathcal{L}_D(z_h)$ for all $z_h \in \mathcal{V}_h$. -/
def IsDiscreteCorrectedSolution
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf))
    (xh : Lp ℝ 2 μΓh × Hhalf) : Prop :=
  xh ∈ Vh ∧ ∀ zh ∈ Vh,
    correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ xh zh =
      dirichletLoad ιHalf γ gh zh

/-- Definitional unfolding of `IsDiscreteCorrectedSolution`. -/
theorem isDiscreteCorrectedSolution_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (Vh : Submodule ℝ (Lp ℝ 2 μΓh × Hhalf))
    (xh : Lp ℝ 2 μΓh × Hhalf) :
    IsDiscreteCorrectedSolution duality V K K' D ιMinus ιHalf γ mulρ gh Vh xh ↔
      xh ∈ Vh ∧ ∀ zh ∈ Vh,
        correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ xh zh =
          dirichletLoad ιHalf γ gh zh := by
  rw [IsDiscreteCorrectedSolution]

/-- Alternative Dirichlet penalty bilinear form $\mathcal{B}_D^{(2)}$ testing with the corrected
trace $v + \rho\mu$:
$\mathcal{B}_D^{(2)}[(\lambda, w), (\mu, v)] =
-\tfrac{1}{2}\langle \lambda, v \rangle_{\Gamma_h} +
\tfrac{1}{2}\langle w, \mu \rangle_{\Gamma_h} +
\langle \gamma(w + \rho\lambda), v + \rho\mu \rangle_{\Gamma_h} +
\langle \rho\lambda, \mu \rangle_{\Gamma_h}$. -/
noncomputable def altDirichletPenaltyForm
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  -(1 / 2 : ℝ) * ⟪p.1, ιHalf q.2⟫_ℝ + (1 / 2 : ℝ) * ⟪ιHalf p.2, q.1⟫_ℝ +
    γ * ⟪ιHalf p.2 + mulρ p.1, ιHalf q.2 + mulρ q.1⟫_ℝ + ⟪mulρ p.1, q.1⟫_ℝ

/-- Definitional unfolding of `altDirichletPenaltyForm`. -/
theorem altDirichletPenaltyForm_def
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) :
    altDirichletPenaltyForm ιHalf γ mulρ p q =
      -(1 / 2 : ℝ) * ⟪p.1, ιHalf q.2⟫_ℝ + (1 / 2 : ℝ) * ⟪ιHalf p.2, q.1⟫_ℝ +
        γ * ⟪ιHalf p.2 + mulρ p.1, ιHalf q.2 + mulρ q.1⟫_ℝ + ⟪mulρ p.1, q.1⟫_ℝ := by
  rw [altDirichletPenaltyForm]

/-- Alternative load functional $\mathcal{L}_D^{(2)}(\mu, v) =
\langle g_h, \gamma(v + \rho\mu) + \mu \rangle_{\Gamma_h}$. -/
noncomputable def altDirichletLoad
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  ⟪gh, γ • (ιHalf q.2 + mulρ q.1) + q.1⟫_ℝ

/-- Definitional unfolding of `altDirichletLoad`. -/
theorem altDirichletLoad_def
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (q : Lp ℝ 2 μΓh × Hhalf) :
    altDirichletLoad ιHalf γ mulρ gh q = ⟪gh, γ • (ιHalf q.2 + mulρ q.1) + q.1⟫_ℝ := by
  rw [altDirichletLoad]

/-- Full bilinear form $\mathcal{A}_h^{(2)} = \tilde{\mathcal{C}}_{\Gamma_h} + \mathcal{B}_D^{(2)}$
for the alternative Dirichlet penalty variant. -/
noncomputable def altCorrectedCalderonForm
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  BoundaryElement.skewCalderonForm duality V K K' D (ιMinus p.1, p.2) (ιMinus q.1, q.2) +
    altDirichletPenaltyForm ιHalf γ mulρ p q

/-- Definitional unfolding of `altCorrectedCalderonForm`. -/
theorem altCorrectedCalderonForm_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) :
    altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ p q =
      BoundaryElement.skewCalderonForm duality V K K' D (ιMinus p.1, p.2) (ιMinus q.1, q.2) +
        altDirichletPenaltyForm ιHalf γ mulρ p q := by
  rw [altCorrectedCalderonForm]

/-- Exact-solution consistency residual $\mathcal{R}_h^{(1)}(z) =
\mathcal{A}_h^{(1)}(x, z) - \mathcal{L}_h^{(1)}(z)$ for the primary variant. -/
noncomputable def exactResidualOne
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (x z : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ x z -
    dirichletLoad ιHalf γ gh z

/-- Definitional unfolding of `exactResidualOne`. -/
theorem exactResidualOne_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (x z : Lp ℝ 2 μΓh × Hhalf) :
    exactResidualOne duality V K K' D ιMinus ιHalf γ mulρ gh x z =
      correctedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ x z -
        dirichletLoad ιHalf γ gh z := by
  rw [exactResidualOne]

/-- Exact-solution consistency residual $\mathcal{R}_h^{(2)}(z) =
\mathcal{A}_h^{(2)}(x, z) - \mathcal{L}_h^{(2)}(z)$ for the alternative variant. -/
noncomputable def exactResidualTwo
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (x z : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ x z -
    altDirichletLoad ιHalf γ mulρ gh z

/-- Definitional unfolding of `exactResidualTwo`. -/
theorem exactResidualTwo_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (K : Hhalf →L[ℝ] Hhalf)
    (K' : HminusHalf →L[ℝ] HminusHalf)
    (D : Hhalf →L[ℝ] HminusHalf)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (x z : Lp ℝ 2 μΓh × Hhalf) :
    exactResidualTwo duality V K K' D ιMinus ιHalf γ mulρ gh x z =
      altCorrectedCalderonForm duality V K K' D ιMinus ιHalf γ mulρ x z -
        altDirichletLoad ιHalf γ mulρ gh z := by
  rw [exactResidualTwo]

/-- Deliberately inconsistent half-coefficient penalty diagnostic form
$\mathcal{B}_D^{\mathrm{half}}[(\lambda, w), (\mu, v)] =
\mathcal{B}_D[(\lambda, w), (\mu, v)] -
\tfrac{1}{2}\langle \gamma\rho\lambda, v \rangle_{\Gamma_h}$. -/
noncomputable def halfPenaltyForm
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) : ℝ :=
  dirichletPenaltyForm ιHalf γ mulρ p q - (1 / 2 : ℝ) * γ * ⟪mulρ p.1, ιHalf q.2⟫_ℝ

/-- Definitional unfolding of `halfPenaltyForm`. -/
theorem halfPenaltyForm_def
    (ιHalf : Hhalf →L[ℝ] Lp ℝ 2 μΓh)
    (γ : ℝ) (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (p q : Lp ℝ 2 μΓh × Hhalf) :
    halfPenaltyForm ιHalf γ mulρ p q =
      dirichletPenaltyForm ιHalf γ mulρ p q - (1 / 2 : ℝ) * γ * ⟪mulρ p.1, ιHalf q.2⟫_ℝ := by
  rw [halfPenaltyForm]

/-- Reduced formulation bilinear form $a_\rho(\lambda, \mu) =
\langle V\lambda, \mu \rangle_{\Gamma_h} +
\langle (\tfrac{1}{2}I + K)(\rho\lambda), \mu \rangle_{\Gamma_h}$ on $L^2(\Gamma_h)$. -/
noncomputable def reducedForm
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (lam mu : Lp ℝ 2 μΓh) : ℝ :=
  duality (ιMinus mu) (V (ιMinus lam)) +
    ⟪(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam), mu⟫_ℝ

/-- Definitional unfolding of `reducedForm`. -/
theorem reducedForm_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh)
    (lam mu : Lp ℝ 2 μΓh) :
    reducedForm duality V KL2 ιMinus mulρ lam mu =
      duality (ιMinus mu) (V (ιMinus lam)) +
        ⟪(1 / 2 : ℝ) • mulρ lam + KL2 (mulρ lam), mu⟫_ℝ := by
  rw [reducedForm]

/-- Reduced formulation load functional $\ell_\rho(\mu) =
\langle (\tfrac{1}{2}I + K)g_h, \mu \rangle_{\Gamma_h}$. -/
noncomputable def reducedLoad
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (gh mu : Lp ℝ 2 μΓh) : ℝ :=
  ⟪(1 / 2 : ℝ) • gh + KL2 gh, mu⟫_ℝ

/-- Definitional unfolding of `reducedLoad`. -/
theorem reducedLoad_def
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (gh mu : Lp ℝ 2 μΓh) :
    reducedLoad KL2 gh mu = ⟪(1 / 2 : ℝ) • gh + KL2 gh, mu⟫_ℝ := by
  rw [reducedLoad]

/-- Post-processed Dirichlet trace $u_h = g_h - \rho\lambda_h$ for the reduced formulation. -/
noncomputable def reducedDirichletRecovery
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh lamh : Lp ℝ 2 μΓh) : Lp ℝ 2 μΓh :=
  gh - mulρ lamh

/-- Definitional unfolding of `reducedDirichletRecovery`. -/
theorem reducedDirichletRecovery_def
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh lamh : Lp ℝ 2 μΓh) :
    reducedDirichletRecovery mulρ gh lamh = gh - mulρ lamh := by
  rw [reducedDirichletRecovery]

/-- Discrete variational problem for the reduced formulation: find $\lambda_h \in \Lambda_{k-1}$
such that $a_\rho(\lambda_h, \mu_h) = \ell_\rho(\mu_h)$ for all $\mu_h \in \Lambda_{k-1}$. -/
def IsDiscreteReducedSolution
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (Λh : Submodule ℝ (Lp ℝ 2 μΓh))
    (lamh : Lp ℝ 2 μΓh) : Prop :=
  lamh ∈ Λh ∧ ∀ muh ∈ Λh,
    reducedForm duality V KL2 ιMinus mulρ lamh muh = reducedLoad KL2 gh muh

/-- Definitional unfolding of `IsDiscreteReducedSolution`. -/
theorem isDiscreteReducedSolution_def
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (V : HminusHalf →L[ℝ] Hhalf)
    (KL2 : Lp ℝ 2 μΓh →L[ℝ] Lp ℝ 2 μΓh)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (mulρ : Lp ℝ 2 μΓh →ₗ[ℝ] Lp ℝ 2 μΓh) (gh : Lp ℝ 2 μΓh)
    (Λh : Submodule ℝ (Lp ℝ 2 μΓh))
    (lamh : Lp ℝ 2 μΓh) :
    IsDiscreteReducedSolution duality V KL2 ιMinus mulρ gh Λh lamh ↔
      lamh ∈ Λh ∧ ∀ muh ∈ Λh,
        reducedForm duality V KL2 ιMinus mulρ lamh muh = reducedLoad KL2 gh muh := by
  rw [IsDiscreteReducedSolution]

end VariationalForms

/-! ### 4. Normal-Ray Geometry and Taylor Remainder -/

section NormalRayGeometry

/-- Normal-ray lift $p(x) = x + \rho(x)\,\mathbf{n}_h(x)$ from $\Gamma_h$ to $\Gamma$. -/
noncomputable def normalRayLift
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + ρ x • nh x

/-- Definitional unfolding of `normalRayLift`. -/
theorem normalRayLift_def
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    normalRayLift ρ nh x = x + ρ x • nh x := by
  rw [normalRayLift]

/-- Exact Dirichlet trace $u^\Gamma(x) = u(x)$ on $\Gamma_h$. -/
def surrogateDirichletTrace
    (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u x

/-- Definitional unfolding of `surrogateDirichletTrace`. -/
theorem surrogateDirichletTrace_def
    (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    surrogateDirichletTrace u x = u x := by
  rw [surrogateDirichletTrace]

/-- Exact surrogate normal flux $\lambda^\Gamma(x) = \langle \nabla u(x), \mathbf{n}_h(x) \rangle$
on $\Gamma_h$. -/
noncomputable def surrogateNormalFlux
    (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪gradient u x, nh x⟫_ℝ

/-- Definitional unfolding of `surrogateNormalFlux`. -/
theorem surrogateNormalFlux_def
    (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    surrogateNormalFlux u nh x = ⟪gradient u x, nh x⟫_ℝ := by
  rw [surrogateNormalFlux]

/-- Lifted Dirichlet boundary data $g_h(x) = g_D(p(x))$ on $\Gamma_h$. -/
noncomputable def liftedBoundaryData
    (gD : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  gD (normalRayLift ρ nh x)

/-- Definitional unfolding of `liftedBoundaryData`. -/
theorem liftedBoundaryData_def
    (gD : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    liftedBoundaryData gD ρ nh x = gD (normalRayLift ρ nh x) := by
  rw [liftedBoundaryData]

/-- Integral remainder in the first-order Taylor expansion along the panel normal ray:
$r_h(x) = \int_0^{\rho(x)} (\rho(x) - t)\,
D^2 u(x + t\mathbf{n}_h(x))[\mathbf{n}_h(x), \mathbf{n}_h(x)]\,dt$. -/
noncomputable def normalTaylorRemainder
    (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..ρ x,
    (ρ x - t) * fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)

/-- Definitional unfolding of `normalTaylorRemainder`. -/
theorem normalTaylorRemainder_def
    (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    normalTaylorRemainder u ρ nh x =
      ∫ t in (0 : ℝ)..ρ x,
        (ρ x - t) * fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x) := by
  rw [normalTaylorRemainder]

end NormalRayGeometry

end Papers.arxiv_2609_31555
