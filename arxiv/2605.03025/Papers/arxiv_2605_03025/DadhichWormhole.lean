module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03025.PerturbativeLove
public import Papers.arxiv_2605_03025.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2605_03025.WormholeCurvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Scalar-Flat Dadhich Wormhole Solution, Conservation, and Energy Conditions

Formalizes Section 2 of `main.tex` (`arXiv:2605.03025v2`):

- Anisotropic fluid stress-energy tensor `T^μ_ν = diag(-ρ, p_r, p_t, p_t)` (`main.tex:95`) and
  covariant conservation `(div_g T)(∂_r) = 0`.
- Derivation of `b(r) = 2M` from `ρ = 0` (`G^t_t = 0`) and throat condition `b(2M) = 2M`.
- Integration of the scalar-flatness equation `R = 0` to `f(r) = (κ + λ √(1 - 2M/r))²`
  (`\label{Dadhich}`, `main.tex:96–98`) and time rescaling (`\label{g-tt}`, `main.tex:99–102`).
- Verification that `dadhichMetric` is Lorentzian `(3, 1)`, scalar-flat (`IsScalarFlat`), a
  traversable asymptotically flat wormhole (`IsWormholeSpacetime`) for `p > 0` (while the
  Schwarzschild limit `p = 0` fails both the no-horizon and redshift-continuity conditions),
  solves Einstein's equations for `(ρ = 0, dadhichPr, dadhichPt)` (`\label{TEM}`,
  `main.tex:105–108`), satisfies covariant conservation `∇_μ T^μ_r = 0`, violates the null and
  weak energy conditions for `p > 0` (`main.tex:109`), and is inhabited at `M = 1, p = 1/2`.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 2 (`\label{sec-2}`,
`main.tex:84–110`), `\label{Dadhich}` (`main.tex:96–98`), `\label{g-tt}` (`main.tex:99–102`),
and `\label{TEM}` (`main.tex:105–108`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Anisotropic Fluid Stress-Energy Tensor and Covariant Divergence -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Coordinate bilinear form `T_{μν}` of an anisotropic fluid `T^μ_ν = diag(-ρ, p_r, p_t, p_t)`
for the static spherically symmetric metric `(f, g)`. -/
def anisotropicFluidBilin (f g ρ pr pt : ℝ → ℝ) (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (f (x 1) * ρ (x 1)) • coordBilin 0 0 + (pr (x 1) / g (x 1)) • coordBilin 1 1 +
    (pt (x 1) * (x 1) ^ 2) • coordBilin 2 2 +
    (pt (x 1) * (x 1) ^ 2 * Real.sin (x 2) ^ 2) • coordBilin 3 3

theorem anisotropicFluidBilin_def (f g ρ pr pt : ℝ → ℝ) (x : E4) :
    anisotropicFluidBilin f g ρ pr pt x =
      (f (x 1) * ρ (x 1)) • coordBilin 0 0 + (pr (x 1) / g (x 1)) • coordBilin 1 1 +
        (pt (x 1) * (x 1) ^ 2) • coordBilin 2 2 +
        (pt (x 1) * (x 1) ^ 2 * Real.sin (x 2) ^ 2) • coordBilin 3 3 := by rfl

@[simp]
theorem anisotropicFluidBilin_apply (f g ρ pr pt : ℝ → ℝ) (x u v : E4) :
    anisotropicFluidBilin f g ρ pr pt x u v =
      f (x 1) * ρ (x 1) * (u 0 * v 0) + pr (x 1) / g (x 1) * (u 1 * v 1) +
        pt (x 1) * (x 1) ^ 2 * (u 2 * v 2) +
        pt (x 1) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 * (u 3 * v 3) := by
  simp [anisotropicFluidBilin_def]

theorem isSymm_anisotropicFluidBilin (f g ρ pr pt : ℝ → ℝ) (x : E4) :
    (anisotropicFluidBilin f g ρ pr pt x).toBilinForm.IsSymm := by
  constructor
  intro u v
  simp only [ContinuousLinearMap.toBilinForm_apply, anisotropicFluidBilin_apply]
  ring

theorem contDiffAt_anisotropicFluidBilin {f g ρ pr pt : ℝ → ℝ} {x : E4}
    (hf : ContDiffAt ℝ ∞ f (x 1)) (hg : ContDiffAt ℝ ∞ g (x 1))
    (hρ : ContDiffAt ℝ ∞ ρ (x 1)) (hpr : ContDiffAt ℝ ∞ pr (x 1))
    (hpt : ContDiffAt ℝ ∞ pt (x 1)) (hg0 : g (x 1) ≠ 0) :
    ContDiffAt ℝ ∞ (anisotropicFluidBilin f g ρ pr pt) x := by
  have h1 : ContDiffAt ℝ ∞ (fun z : E4 ↦ coordCLM 1 z) x := (coordCLM 1).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : E4 ↦ coordCLM 2 z) x := (coordCLM 2).contDiff.contDiffAt
  have hf_x : ContDiffAt ℝ ∞ f (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hf
  have hg_x : ContDiffAt ℝ ∞ g (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hg
  have hρ_x : ContDiffAt ℝ ∞ ρ (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hρ
  have hpr_x : ContDiffAt ℝ ∞ pr (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hpr
  have hpt_x : ContDiffAt ℝ ∞ pt (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hpt
  have hg0_x : g (coordCLM 1 x) ≠ 0 := (coordCLM_apply 1 x).symm ▸ hg0
  have h00 : ContDiffAt ℝ ∞ (fun z : E4 ↦ f (coordCLM 1 z) * ρ (coordCLM 1 z)) x :=
    (hf_x.comp x h1).mul (hρ_x.comp x h1)
  have h11 : ContDiffAt ℝ ∞ (fun z : E4 ↦ pr (coordCLM 1 z) / g (coordCLM 1 z)) x :=
    (hpr_x.comp x h1).div (hg_x.comp x h1) hg0_x
  have h22 : ContDiffAt ℝ ∞ (fun z : E4 ↦ pt (coordCLM 1 z) * (coordCLM 1 z) ^ 2) x :=
    (hpt_x.comp x h1).mul (h1.pow 2)
  have h33 : ContDiffAt ℝ ∞
      (fun z : E4 ↦ pt (coordCLM 1 z) * (coordCLM 1 z) ^ 2 * Real.sin (coordCLM 2 z) ^ 2) x :=
    h22.mul ((Real.contDiff_sin.contDiffAt.comp x h2).pow 2)
  refine contDiffAt_add4_smul_const (coordBilin 0 0) (coordBilin 1 1)
    (coordBilin 2 2) (coordBilin 3 3) (fun z ↦ ?_) h00 h11 h22 h33
  simp only [anisotropicFluidBilin_def, coordCLM_apply]

/-- Anisotropic fluid stress-energy bilinear tensor field `T_{μν}` on `U : Opens E4`. -/
def anisotropicFluidTensor (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (x : U) :
    TangentSpace I4 x →L[ℝ] TangentSpace I4 x →L[ℝ] ℝ :=
  restrictOpenTangentSpaceBilinear (e4TangentBilin (anisotropicFluidBilin f g ρ pr pt)) U x

theorem anisotropicFluidTensor_def (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (x : U) :
    anisotropicFluidTensor U f g ρ pr pt x =
      restrictOpenTangentSpaceBilinear (e4TangentBilin (anisotropicFluidBilin f g ρ pr pt))
        U x := by rfl

@[simp]
theorem anisotropicFluidTensor_apply (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (x : U)
    (u v : TangentSpace I4 x) :
    anisotropicFluidTensor U f g ρ pr pt x u v =
      anisotropicFluidBilin f g ρ pr pt x.1 (tangentSpaceOpenEquiv (I := I4) x u)
        (tangentSpaceOpenEquiv (I := I4) x v) := by
  change restrictOpenTangentSpaceBilinear (e4TangentBilin (anisotropicFluidBilin f g ρ pr pt))
    U x u v = _
  rw [restrictOpenTangentSpaceBilinear_apply, e4TangentBilin_apply]

/-- Mixed anisotropic fluid stress-energy operator `T^μ_ν = diag(-ρ, p_r, p_t, p_t)` on `T_x U`,
defined metric-compatibly by raising the first index of `anisotropicFluidTensor`. -/
def anisotropicFluidOp (U : Opens E4) (f g ρ pr pt : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    TangentSpace I4 x →ₗ[ℝ] TangentSpace I4 x :=
  let G := wormholeMetric U f g hf hg hreg
  (G x).toBilinForm.metricOp (G.nondegenerate x)
    (anisotropicFluidTensor U f g ρ pr pt x).toBilinForm

theorem anisotropicFluidOp_def (U : Opens E4) (f g ρ pr pt : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    anisotropicFluidOp U f g ρ pr pt hf hg hreg x =
      let G := wormholeMetric U f g hf hg hreg
      (G x).toBilinForm.metricOp (G.nondegenerate x)
        (anisotropicFluidTensor U f g ρ pr pt x).toBilinForm := by rfl

theorem anisotropicFluidOp_repr (U : Opens E4) (f g ρ pr pt : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (i k : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    B.repr (anisotropicFluidOp U f g ρ pr pt hf hg hreg x (B i)) k =
      Matrix.diagonal ![-(ρ r), pr r, pt r, pt r] i k := by
  intro e B r
  set G := wormholeMetric U f g hf hg hreg
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have happ : G x (B k) (anisotropicFluidOp U f g ρ pr pt hf hg hreg x (B i)) =
      anisotropicFluidTensor U f g ρ pr pt x (B i) (B k) := by
    rw [G.apply_comm x, anisotropicFluidOp_def]
    exact LinearMap.BilinForm.apply_metricOp_apply (G x).toBilinForm (G.nondegenerate x) _ _ _
  have hLHS : G x (B k) (anisotropicFluidOp U f g ρ pr pt hf hg hreg x (B i)) =
      B.repr (anisotropicFluidOp U f g ρ pr pt hf hg hreg x (B i)) k * G x (B k) (B k) := by
    conv_lhs => rw [← B.sum_repr (anisotropicFluidOp U f g ρ pr pt hf hg hreg x (B i))]
    rw [map_sum]
    have hbas (a b : Fin 4) (hab : a ≠ b) : G x (B a) (B b) = 0 := by
      rw [wormholeMetric_apply, tangentSpaceOpenEquiv_basisAt_e4Basis,
        tangentSpaceOpenEquiv_basisAt_e4Basis, wormholeBilin_apply]
      fin_cases a <;> fin_cases b <;> simp_all
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun a _ hak ↦ by rw [hbas k a (Ne.symm hak), mul_zero])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  have hGk : G x (B k) (B k) ≠ 0 := by
    rw [wormholeMetric_apply, tangentSpaceOpenEquiv_basisAt_e4Basis, wormholeBilin_apply]
    fin_cases k
    · simpa using neg_ne_zero.mpr hr.2.2.1
    · simpa using inv_ne_zero hr.2.2.2
    · simpa using pow_ne_zero 2 hr.1
    · simpa using mul_ne_zero (pow_ne_zero 2 hr.1) (pow_ne_zero 2 hr.2.1)
  rw [hLHS] at happ
  have hT : anisotropicFluidTensor U f g ρ pr pt x (B i) (B k) =
      Matrix.diagonal ![-(ρ r), pr r, pt r, pt r] i k * G x (B k) (B k) := by
    rw [anisotropicFluidTensor_apply, wormholeMetric_apply,
      tangentSpaceOpenEquiv_basisAt_e4Basis, tangentSpaceOpenEquiv_basisAt_e4Basis,
      anisotropicFluidBilin_apply, wormholeBilin_apply]
    fin_cases i <;> fin_cases k <;> simp [r] <;> ring
  rw [hT] at happ
  exact mul_right_cancel₀ hGk happ

private def fluidDiagCoeff (f0 g0 r θ : ℝ) (k : Fin 4) : ℝ :=
  ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] k

private lemma fluidDiagCoeff_ne_zero {f0 g0 r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (k : Fin 4) :
    fluidDiagCoeff f0 g0 r θ k ≠ 0 := by
  fin_cases k <;> simp [fluidDiagCoeff, hf0, hg0, hr, hsin]

private lemma wormholeMetric_localFrame_christoffelSymbol (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (i j k : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let G := wormholeMetric U f g hf hg hreg
    christoffelSymbol I4 e4Basis e G.leviCivitaConnection i j k x =
      wormholeGamma (f (x.1 1)) (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1))
        (x.1 1) (x.1 2) i j k := by
  intro e G
  have hx_src : x ∈ (extChartAt I4 x).source := mem_extChartAt_source x
  have hx_int : extChartAt I4 x x ∈ interior (range I4) := by simp
  have hlc := G.isLeviCivitaConnection_leviCivitaConnection
  rw [hlc.christoffelSymbol_eq_christoffelOfJet e4Basis hx_src hx_int i j k]
  have hev := opens_e4_chartMetric_eventuallyEq U (wormholeBilin f g) G
    (wormholeMetric_apply U f g hf hg hreg) x
  have heq : G.chartMetric x (extChartAt I4 x x) = wormholeBilin f g x.1 := by
    rw [opens_extChartAt_apply]; exact hev.self_of_nhds
  have hev_d1 (u v : Fin 4) :
      (fun z ↦ G.chartMetric x z (e4Basis u) (e4Basis v)) =ᶠ[𝓝 (x : E4)]
        (fun z ↦ wormholeBilin f g z (e4Basis u) (e4Basis v)) :=
    hev.mono fun z hz ↦ by simp only [hz]
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hjetf : HasDerivAt f (deriv f (x.1 1)) (x.1 1) :=
    ((hf x.1 x.2).differentiableAt (by simp)).hasDerivAt
  have hjetg : HasDerivAt g (deriv g (x.1 1)) (x.1 1) :=
    ((hg x.1 x.2).differentiableAt (by simp)).hasDerivAt
  have hmat : LinearMap.toMatrix₂ e4Basis e4Basis (wormholeBilin f g x.1).toBilinForm =
      Matrix.diagonal ![-f (x.1 1), (g (x.1 1))⁻¹, (x.1 1) ^ 2,
        (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2] := wormholeBilin_toMatrix f g x.1
  have hd1 : (fun q u v ↦ fderiv ℝ (fun z ↦ wormholeBilin f g z (e4Basis u) (e4Basis v))
      (x : E4) (e4Basis q)) = wormholeJetD1 (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1))
        (x.1 1) (x.1 2) := by
    funext q u v
    exact fderiv_wormholeBilin_eq_wormholeJetD1 hjetf hjetg hr.2.2.2 q u v
  rw [heq, hmat]
  have hd1' : (fun q u v ↦ fderiv ℝ (fun z ↦ G.chartMetric x z (e4Basis u) (e4Basis v))
      (extChartAt I4 x x) (e4Basis q)) =
      wormholeJetD1 (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1)) (x.1 1) (x.1 2) := by
    funext q u v
    rw [opens_extChartAt_apply, (hev_d1 u v).fderiv_eq]
    exact congrFun (congrFun (congrFun hd1 q) u) v
  rw [hd1']
  exact christoffelOfJet_wormhole hr.2.2.1 hr.2.2.2 hr.1 hr.2.1 i j k

private lemma opens_e4_coord_contMDiffAt (U : Opens E4) (k : Fin 4) (x : U) :
    ContMDiffAt I4 𝓘(ℝ) ∞ (fun y : U ↦ (y : E4) k) x := by
  have hk : (fun z : E4 ↦ z k) = coordCLM k := funext fun z ↦ (coordCLM_apply k z).symm
  have hc : ContDiff ℝ ∞ (fun z : E4 ↦ z k) := by
    rw [hk]; exact (coordCLM k).contDiff
  have hsub : ContMDiff I4 I4 ∞ ((↑) : U → E4) := contMDiff_subtype_val
  exact (hc.contMDiff.comp hsub).contMDiffAt

/-- Intrinsic Levi-Civita covariant divergence of the anisotropic fluid stress-energy tensor along
`∂_r`: `(div_G T)(∂_r) = p_r' + (f' / (2 f)) (ρ + p_r) + (2 / r) (p_r - p_t)`. -/
theorem divBilin_anisotropicFluidTensor (U : Opens E4) (f g ρ pr pt : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ (x 1)) (hpr : ∀ x ∈ U, ContDiffAt ℝ ∞ pr (x 1))
    (hpt : ∀ x ∈ U, ContDiffAt ℝ ∞ pt (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    let G := wormholeMetric U f g hf hg hreg
    G.divBilin G.leviCivitaConnection (anisotropicFluidTensor U f g ρ pr pt) x (B 1) =
      deriv pr r + deriv f r / (2 * f r) * (ρ r + pr r) + 2 / r * (pr r - pt r) := by
  intro e B r G
  have hx_base : x ∈ e.baseSet := mem_baseSet_trivializationAt E4 _ x
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  let T := anisotropicFluidTensor U f g ρ pr pt
  let dCoeff := fluidDiagCoeff (f r) (g r) r (x.1 2)
  have hTdiff : ∀ ⦃σ τ : Π y : U, TangentSpace I4 y⦄,
      MDifferentiableAt I4 I4.tangent (fun y : U ↦ TotalSpace.mk' E4 y (σ y)) x →
      MDifferentiableAt I4 I4.tangent (fun y : U ↦ TotalSpace.mk' E4 y (τ y)) x →
      MDifferentiableAt I4 𝓘(ℝ) (fun y ↦ T y (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    have hTcm : ContMDiffAt I4 (I4.prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
        (fun y : U ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
          (E := fun z : U ↦ TangentSpace I4 z →L[ℝ] TangentSpace I4 z →L[ℝ] ℝ) y (T y)) x :=
      contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiffAt_e4Bilin (contDiffAt_anisotropicFluidBilin (hf x.1 x.2) (hg x.1 x.2)
          (hρ x.1 x.2) (hpr x.1 x.2) (hpt x.1 x.2) hr.2.2.2))
    have h := (hTcm.mdifferentiableAt (by simp)).clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := fun _ : U ↦ ℝ) hσ hτ
    simpa [mdifferentiableAt_section] using h
  have hframe (j : Fin 4) : ContMDiffOn I4 I4.tangent ∞
      (fun y : U ↦ TotalSpace.mk' E4 y (e.localFrame e4Basis j y)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ e4Basis j
  have hfrm_diff (j : Fin 4) : MDifferentiableAt I4 I4.tangent
      (fun y : U ↦ TotalSpace.mk' E4 y (e.localFrame e4Basis j y)) x :=
    ((hframe j).mdifferentiableOn (by simp)).mdifferentiableAt (e.open_baseSet.mem_nhds hx_base)
  have hdual_eq : ((G x).toBilinForm.dualBasis (G.nondegenerate x) B : Fin 4 → _) =
      fun i ↦ (dCoeff i)⁻¹ • B i := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff (G.nondegenerate x) B _).mpr fun i j ↦ ?_
    change G x ((dCoeff i)⁻¹ • B i) (B j) = if j = i then 1 else 0
    rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul,
      wormholeMetric_apply, tangentSpaceOpenEquiv_basisAt_e4Basis,
      tangentSpaceOpenEquiv_basisAt_e4Basis, wormholeBilin_apply]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [dCoeff, fluidDiagCoeff, e4Basis_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, add_zero, zero_add] <;>
      (dsimp only [r]; field_simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])
  rw [G.divBilin_eq_sum_dualBasis G.leviCivitaConnection T x B (B 1), hdual_eq, Fin.sum_univ_four]
  have hB (j : Fin 4) : B j = e.localFrame e4Basis j x :=
    (e.localFrame_apply_of_mem_baseSet e4Basis hx_base).symm
  have hnabla (i j : Fin 4) :
      G.leviCivitaConnection (e.localFrame e4Basis j) x (B i) =
        ∑ k, wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i j k • B k := by
    rw [hB i]
    rw [covariantDerivative_localFrame_eq_sum_christoffelSymbol e4Basis i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hB k, wormholeMetric_localFrame_christoffelSymbol]
  have hTev (i j : Fin 4) : ∀ᶠ y in 𝓝 x,
      T y (e.localFrame e4Basis i y) (e.localFrame e4Basis j y) =
        anisotropicFluidBilin f g ρ pr pt y.1 (e4Basis i) (e4Basis j) := by
    filter_upwards [e.open_baseSet.mem_nhds hx_base] with y hy
    rw [anisotropicFluidTensor_apply]
    have hyb (a : Fin 4) :
        tangentSpaceOpenEquiv (I := I4) y (e.localFrame e4Basis a y) = e4Basis a := by
      have := congrArg (tangentSpaceOpenEquiv (I := I4) y)
        (e.localFrame_apply_of_mem_baseSet e4Basis hy (i := a))
      rw [this]
      exact tangentSpaceOpenEquiv_basisAt_e4Basis U y a
    rw [hyb i, hyb j]
  have hTbas (i j : Fin 4) : T x (B i) (B j) =
      anisotropicFluidBilin f g ρ pr pt x.1 (e4Basis i) (e4Basis j) := by
    rw [anisotropicFluidTensor_apply, tangentSpaceOpenEquiv_basisAt_e4Basis,
      tangentSpaceOpenEquiv_basisAt_e4Basis]
  have hmv_zero {a : Fin 4} (ha : a ≠ 1) :
      mvfderiv I4 (fun y ↦ T y (e.localFrame e4Basis a y) (e.localFrame e4Basis 1 y)) x
        ((dCoeff a)⁻¹ • B a) = 0 := by
    have h0 : (fun y ↦ T y (e.localFrame e4Basis a y) (e.localFrame e4Basis 1 y)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) :=
      (hTev a 1).mono fun y hy ↦ by
        dsimp only
        rw [hy, anisotropicFluidBilin_apply]
        rcases fin4_cases a with rfl | rfl | rfl | rfl
        · simp
        · exact (ha rfl).elim
        · simp
        · simp
    rw [h0.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hmv_one :
      mvfderiv I4 (fun y ↦ T y (e.localFrame e4Basis 1 y) (e.localFrame e4Basis 1 y)) x
        ((dCoeff 1)⁻¹ • B 1) =
        (dCoeff 1)⁻¹ * (deriv pr r / g r - pr r * deriv g r / g r ^ 2) := by
    rw [map_smul, smul_eq_mul]
    have h1fn : (fun y ↦ T y (e.localFrame e4Basis 1 y) (e.localFrame e4Basis 1 y)) =ᶠ[𝓝 x]
        fun y ↦ pr (y.1 1) / g (y.1 1) :=
      (hTev 1 1).mono fun y hy ↦ by dsimp only; rw [hy, anisotropicFluidBilin_apply]; simp
    have hdiv : HasDerivAt (fun s ↦ pr s / g s)
        ((deriv pr r * g r - pr r * deriv g r) / g r ^ 2) r :=
      ((hpr x.1 x.2).differentiableAt (by simp)).hasDerivAt.fun_div
        ((hg x.1 x.2).differentiableAt (by simp)).hasDerivAt hr.2.2.2
    have h1_coord : HasMFDerivAt I4 𝓘(ℝ) (fun y : U ↦ (y : E4) 1) x
        ((coordCLM 1).comp ((tangentSpaceOpenEquiv (I := I4) x).toContinuousLinearMap)) := by
      have hcomp : (fun y : U ↦ (y : E4) 1) = (coordCLM 1 : E4 → ℝ) ∘ ((↑) : U → E4) := by
        funext y; exact (coordCLM_apply 1 y.1).symm
      have hdU : HasMFDerivAt I4 I4 (Subtype.val : U → E4) x
          ((tangentSpaceOpenEquiv (I := I4) x).toContinuousLinearMap) := by
        rw [← mfderiv_subtype_val (I := I4) (U := U) x]
        exact (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).hasMFDerivAt
      rw [hcomp]
      exact (coordCLM 1).hasMFDerivAt.comp x hdU
    have htot := hdiv.hasFDerivAt.hasMFDerivAt.comp x h1_coord
    have hcomp_eq : (fun y : U ↦ pr (y.1 1) / g (y.1 1)) =
        (fun s ↦ pr s / g s) ∘ (fun y : U ↦ (y : E4) 1) := rfl
    rw [h1fn.mvfderiv_eq, hcomp_eq, mvfderiv_apply_eq_mfderiv_apply, htot.mfderiv]
    change (dCoeff 1)⁻¹ * (ContinuousLinearMap.toSpanSingleton ℝ
      ((deriv pr r * g r - pr r * deriv g r) / g r ^ 2)
      (coordCLM 1 (tangentSpaceOpenEquiv (I := I4) x (B 1)))) = _
    rw [tangentSpaceOpenEquiv_basisAt_e4Basis, coordCLM_apply]
    simp only [e4Basis_apply, ↓reduceIte, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    congr 1; field_simp [hr.2.2.2]
  have hcomp (i : Fin 4) :
      G.leviCivitaConnection.derivBilinearTensor T x (B i) (B 1) ((dCoeff i)⁻¹ • B i) =
        (mvfderiv I4 (fun y ↦ T y (e.localFrame e4Basis i y) (e.localFrame e4Basis 1 y)) x
          ((dCoeff i)⁻¹ • B i)) -
          (dCoeff i)⁻¹ *
            (wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i i 1 *
              T x (B 1) (B 1)) -
          (dCoeff i)⁻¹ *
            (wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i 1 i *
              T x (B i) (B i)) := by
    have hsum1 :
        ∑ k : Fin 4, wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i i k *
            T x (B k) (B 1) =
          wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i i 1 *
            T x (B 1) (B 1) := by
      refine Finset.sum_eq_single 1 (fun k _ hk1 ↦ ?_) (fun h ↦ (h (Finset.mem_univ 1)).elim)
      rw [hTbas, anisotropicFluidBilin_apply]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp at hk1 ⊢
    have hsum2 :
        ∑ k : Fin 4, wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i 1 k *
            T x (B i) (B k) =
          wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r (x.1 2) i 1 i *
            T x (B i) (B i) := by
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)
      rw [hTbas, anisotropicFluidBilin_apply]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp at hki ⊢
    rw [map_smul, smul_eq_mul, hB i, hB 1,
      G.leviCivitaConnection.derivBilinearTensor_apply hTdiff (hfrm_diff i) (hfrm_diff 1),
      ← hB i, ← hB 1, hnabla i i, hnabla i 1, map_sum, sum_apply, map_sum]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hsum1, hsum2]
    ring
  rw [hcomp 0, hcomp 1, hcomp 2, hcomp 3,
    hmv_zero (by decide), hmv_one, hmv_zero (by decide), hmv_zero (by decide)]
  simp only [hTbas, anisotropicFluidBilin_apply, e4Basis_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, mul_zero, mul_one, add_zero, zero_add]
  simp only [wormholeGamma_one, wormholeGamma_zero, wormholeGamma_two, wormholeGamma_three,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, or_false, false_or]
  dsimp [dCoeff, fluidDiagCoeff]
  have hr_eq : (x : E4) 1 = r := rfl
  rw [hr_eq]
  have hr0 : r ≠ 0 := hr.1
  have hf0 : f r ≠ 0 := hr.2.2.1
  have hg0 : g r ≠ 0 := hr.2.2.2
  simp only [inv_eq_one_div]
  field_simp [hr0, hr.2.1, hf0, hg0]
  ring

/-! ### 2. Derivation of `b(r) = 2M` and `f(r) = (κ + λ √(1 - 2M/r))²` -/

/-- From Einstein's `G^t_t = -b'(r)/r² = 0` (`ρ = 0`) and throat condition `b(r₀) = r₀`
(`r₀ > 0`), the shape function is identically `b(r) = r₀` for all `r ≥ r₀`. In particular,
for `r₀ = 2 * M`, `b(r) = 2 * M` (`\label{sec-2}`, `main.tex:92, 95`). -/
theorem shape_eq_const_of_einstein_tt_zero {r₀ : ℝ} {b : ℝ → ℝ} (hr₀ : 0 < r₀)
    (hb_cont : ContinuousOn b (Ici r₀))
    (hb_diff : ∀ r ∈ Ioi r₀, DifferentiableAt ℝ b r)
    (hbt : b r₀ = r₀)
    (hGtt : ∀ r ∈ Ioi r₀, -(deriv b r / r ^ 2) = 0) :
    ∀ r ≥ r₀, b r = r₀ := by
  have hderiv : Set.EqOn (deriv b) 0 (Ioi r₀) := by
    intro r hr
    have hr_pos : r ≠ 0 := (hr₀.trans hr).ne'
    have h0 := hGtt r hr
    rw [neg_eq_zero, div_eq_zero_iff] at h0
    exact h0.resolve_right (pow_ne_zero 2 hr_pos)
  have hconst : ∀ {x y : ℝ}, x ∈ Ioi r₀ → y ∈ Ioi r₀ → b x = b y := fun {x y} hx hy ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hb_diff r hr).differentiableWithinAt) hderiv hx hy
  have hr1 : r₀ + 1 ∈ Ioi r₀ := by simp
  have hlim1 : Tendsto b (𝓝[>] r₀) (𝓝 (b r₀)) :=
    (hb_cont r₀ self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlim2 : Tendsto b (𝓝[>] r₀) (𝓝 (b (r₀ + 1))) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hy ↦ (hconst hy hr1).symm)
  have hbr : b (r₀ + 1) = r₀ := (tendsto_nhds_unique hlim1 hlim2).symm.trans hbt
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact hbt
  · exact (hconst hlt hr1).trans hbr

private lemma hasDerivAt_dadhichG {M r : ℝ} (hr0 : r ≠ 0) :
    HasDerivAt (dadhichG M) (2 * M / r ^ 2) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ 2 * M / t) (-(2 * M) / r ^ 2) r := by
    convert (hasDerivAt_const r (2 * M)).fun_div (hasDerivAt_id' r) hr0 using 1
    ring
  have hfun : dadhichG M = fun t : ℝ ↦ 1 - 2 * M / t := funext (dadhichG_def M)
  rw [hfun]
  convert (hasDerivAt_const r (1 : ℝ)).fun_sub hdiv using 1
  ring

/-- On `g(r) = 1 - 2M/r` and positive `f = y²`, the scalar curvature of `wormholeMetric` takes the
exact divergence form `R = -(2 √g / (r² √f)) (d/dr)(r² √g (d/dr)√f)`. -/
theorem scalarCurvature_dadhichG_eq (U : Opens E4) (M : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hreg : IsRegularMetricDomain f (dadhichG M) U)
    (hf_pos : ∀ x ∈ U, 0 < f (x 1)) (hg_pos : ∀ x ∈ U, 0 < dadhichG M (x 1))
    (x : U) :
    let r := (x : E4) 1
    let s := fun t : ℝ ↦ Real.sqrt (dadhichG M t)
    let y := fun t : ℝ ↦ Real.sqrt (f t)
    metricScalarCurvature
        (wormholeMetric U f (dadhichG M) hf
          (fun z hz ↦ contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id
            ((isRegularMetricDomain_iff f (dadhichG M) U).mp hreg z hz).1)) hreg) x =
      -(2 * s r / (r ^ 2 * y r)) * deriv (fun t ↦ t ^ 2 * s t * deriv y t) r := by
  intro r s y
  have hr_reg := (isRegularMetricDomain_iff f (dadhichG M) U).mp hreg x.1 x.2
  have hf_p : 0 < f r := hf_pos x.1 x.2
  have hg_p : 0 < dadhichG M r := hg_pos x.1 x.2
  have hs_pos : 0 < s r := Real.sqrt_pos.mpr hg_p
  have hy_pos : 0 < y r := Real.sqrt_pos.mpr hf_p
  have hf_cd := hf x.1 x.2
  have hjetf := radialJetAt_of_contDiffAt hf_cd
  have hg_d1 : HasDerivAt (dadhichG M) (2 * M / r ^ 2) r := hasDerivAt_dadhichG hr_reg.1
  have hs_d1 : HasDerivAt s (M / (r ^ 2 * s r)) r := by
    have hsq := hg_d1.sqrt hg_p.ne'
    refine hsq.congr_deriv ?_
    change 2 * M / r ^ 2 / (2 * s r) = M / (r ^ 2 * s r)
    field_simp [hr_reg.1, hs_pos.ne']
  have hy_cd : ContDiffAt ℝ ∞ y r := hf_cd.sqrt hf_p.ne'
  have hjety := radialJetAt_of_contDiffAt hy_cd
  have hy_d1 : HasDerivAt y (deriv f r / (2 * y r)) r := hjetf.hasDerivAt_self.sqrt hf_p.ne'
  have hy''_eq : deriv (deriv y) r =
      (2 * f r * deriv (deriv f) r - deriv f r ^ 2) / (4 * f r * y r) := by
    have hev : deriv y =ᶠ[𝓝 r] fun t ↦ deriv f t / (2 * y t) := by
      have hf_pos_ev : ∀ᶠ t in 𝓝 r, f t ≠ 0 :=
        hjetf.hasDerivAt_self.continuousAt.eventually_ne hf_p.ne'
      filter_upwards [hjetf.eventually_diff, hf_pos_ev] with t htf htp
      exact (htf.hasDerivAt.sqrt htp).deriv
    have hq : HasDerivAt (fun t ↦ deriv f t / (2 * y t))
        ((deriv (deriv f) r * (2 * y r) - deriv f r * (2 * (deriv f r / (2 * y r)))) /
          (2 * y r) ^ 2) r :=
      hjetf.hasDerivAt_deriv.fun_div (hy_d1.const_mul 2) (mul_ne_zero two_ne_zero hy_pos.ne')
    rw [hev.deriv_eq, hq.deriv]
    have hysq : y r ^ 2 = f r := Real.sq_sqrt hf_p.le
    field_simp [hy_pos.ne', hf_p.ne']
    nlinarith [hysq]
  have hprod : HasDerivAt (fun t ↦ t ^ 2 * s t * deriv y t)
      ((2 * r * s r + r ^ 2 * (M / (r ^ 2 * s r))) * deriv y r +
        r ^ 2 * s r * deriv (deriv y) r) r := by
    have h1 : HasDerivAt (fun t ↦ t ^ 2 * s t) (2 * r * s r + r ^ 2 * (M / (r ^ 2 * s r))) r := by
      convert (hasDerivAt_pow 2 r).fun_mul hs_d1 using 1; ring
    exact h1.fun_mul hjety.hasDerivAt_deriv
  rw [scalarCurvature_wormholeMetric U f (dadhichG M) hf
      (fun z hz ↦ contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id
        ((isRegularMetricDomain_iff f (dadhichG M) U).mp hreg z hz).1)) hreg x,
    hprod.deriv, hy_d1.deriv, hy''_eq, hg_d1.deriv]
  have hssq : s r ^ 2 = dadhichG M r := Real.sq_sqrt hg_p.le
  have hysq : y r ^ 2 = f r := Real.sq_sqrt hf_p.le
  have hr_eq : (x : E4) 1 = r := rfl
  have hr0 : r ≠ 0 := hr_reg.1
  rw [hr_eq]
  field_simp [hr0, hf_p.ne', hg_p.ne', hs_pos.ne', hy_pos.ne']
  rw [hssq, hysq, dadhichG_def]
  field_simp [hr0]
  ring

/-- Integration of `R = 0` on `(2 * M, ∞)` for `g(r) = 1 - 2M/r`: any `C^∞` positive metric
function `f` yielding zero scalar curvature satisfies `f(r) = (κ + λ √(1 - 2M/r))²` for some
constants `κ, λ : ℝ` (`\label{Dadhich}`, `main.tex:96–98`). -/
theorem dadhich_eq92_of_scalarFlat {M : ℝ} (hM : 0 < M) (f : ℝ → ℝ)
    (hf_cd : ∀ r > 2 * M, ContDiffAt ℝ ∞ f r)
    (hf_pos : ∀ r > 2 * M, 0 < f r)
    (hflat : ∀ r > 2 * M, -(dadhichG M r) * deriv (deriv f) r / f r +
        dadhichG M r * deriv f r ^ 2 / (2 * f r ^ 2) -
        deriv (dadhichG M) r * deriv f r / (2 * f r) -
        2 * dadhichG M r * deriv f r / (r * f r) - 2 * deriv (dadhichG M) r / r +
        2 * (1 - dadhichG M r) / r ^ 2 = 0) :
    ∃ κ lam : ℝ, ∀ r > 2 * M, f r = (κ + lam * Real.sqrt (1 - 2 * M / r)) ^ 2 := by
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (dadhichG M t)
  let y : ℝ → ℝ := fun t ↦ Real.sqrt (f t)
  let flux : ℝ → ℝ := fun t ↦ t ^ 2 * s t * deriv y t
  have hg_pos : ∀ r ∈ Ioi (2 * M), 0 < dadhichG M r := fun r hr ↦ by
    have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
    rw [dadhichG_def, sub_pos, div_lt_one hr0]; exact hr
  have hs_d1 : ∀ r ∈ Ioi (2 * M), HasDerivAt s (M / (r ^ 2 * s r)) r := fun r hr ↦ by
    have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
    have hg_d : HasDerivAt (dadhichG M) (2 * M / r ^ 2) r := hasDerivAt_dadhichG hr0.ne'
    have hsp : 0 < s r := Real.sqrt_pos.mpr (hg_pos r hr)
    refine (hg_d.sqrt (hg_pos r hr).ne').congr_deriv ?_
    change 2 * M / r ^ 2 / (2 * s r) = M / (r ^ 2 * s r)
    field_simp [hr0.ne', hsp.ne']
  have hy_cd : ∀ r ∈ Ioi (2 * M), ContDiffAt ℝ ∞ y r := fun r hr ↦
    (hf_cd r hr).sqrt (hf_pos r hr).ne'
  have hflux_diff : ∀ r ∈ Ioi (2 * M), DifferentiableAt ℝ flux r := fun r hr ↦ by
    have h1 : DifferentiableAt ℝ (fun t ↦ t ^ 2 * s t) r :=
      (differentiableAt_pow 2).mul (hs_d1 r hr).differentiableAt
    have h2 : DifferentiableAt ℝ (deriv y) r :=
      (radialJetAt_of_contDiffAt (hy_cd r hr)).hasDerivAt_deriv.differentiableAt
    exact h1.mul h2
  have hflux_deriv : Set.EqOn (deriv flux) 0 (Ioi (2 * M)) := by
    intro r hr
    have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
    have hg_p := hg_pos r hr
    have hf_p := hf_pos r hr
    have hs_p : 0 < s r := Real.sqrt_pos.mpr hg_p
    have hy_p : 0 < y r := Real.sqrt_pos.mpr hf_p
    have hf_c := hf_cd r hr
    have hjetf := radialJetAt_of_contDiffAt hf_c
    have hjety := radialJetAt_of_contDiffAt (hy_cd r hr)
    have hy_d1 : HasDerivAt y (deriv f r / (2 * y r)) r := hjetf.hasDerivAt_self.sqrt hf_p.ne'
    have hy''_eq : deriv (deriv y) r =
        (2 * f r * deriv (deriv f) r - deriv f r ^ 2) / (4 * f r * y r) := by
      have hev : deriv y =ᶠ[𝓝 r] fun t ↦ deriv f t / (2 * y t) := by
        have hf_pos_ev : ∀ᶠ t in 𝓝 r, f t ≠ 0 :=
          hjetf.hasDerivAt_self.continuousAt.eventually_ne hf_p.ne'
        filter_upwards [hjetf.eventually_diff, hf_pos_ev] with t htf htp
        exact (htf.hasDerivAt.sqrt htp).deriv
      have hq := hjetf.hasDerivAt_deriv.fun_div (hy_d1.const_mul 2)
        (mul_ne_zero two_ne_zero hy_p.ne')
      rw [hev.deriv_eq, hq.deriv]
      have hysq : y r ^ 2 = f r := Real.sq_sqrt hf_p.le
      field_simp [hy_p.ne', hf_p.ne']; nlinarith [hysq]
    have hprod : HasDerivAt flux
        ((2 * r * s r + r ^ 2 * (M / (r ^ 2 * s r))) * deriv y r +
          r ^ 2 * s r * deriv (deriv y) r) r := by
      refine (((hasDerivAt_pow 2 r).fun_mul (hs_d1 r hr)).fun_mul
        hjety.hasDerivAt_deriv).congr_deriv ?_
      norm_num
    have hg_d1 : deriv (dadhichG M) r = 2 * M / r ^ 2 := (hasDerivAt_dadhichG hr0.ne').deriv
    have hfl := hflat r hr
    rw [hg_d1] at hfl
    have hssq : s r ^ 2 = dadhichG M r := Real.sq_sqrt hg_p.le
    have hysq : y r ^ 2 = f r := Real.sq_sqrt hf_p.le
    rw [hprod.deriv, hy_d1.deriv, hy''_eq]
    have h_alg : -(2 * s r / (r ^ 2 * y r)) *
          ((2 * r * s r + r ^ 2 * (M / (r ^ 2 * s r))) * (deriv f r / (2 * y r)) +
            r ^ 2 * s r * ((2 * f r * deriv (deriv f) r - deriv f r ^ 2) / (4 * f r * y r))) =
        0 := by
      have h1 : -(2 * s r / (r ^ 2 * y r)) *
            ((2 * r * s r + r ^ 2 * (M / (r ^ 2 * s r))) * (deriv f r / (2 * y r)) +
              r ^ 2 * s r * ((2 * f r * deriv (deriv f) r - deriv f r ^ 2) / (4 * f r * y r))) =
          -(dadhichG M r) * deriv (deriv f) r / f r +
            dadhichG M r * deriv f r ^ 2 / (2 * f r ^ 2) -
            2 * M / r ^ 2 * deriv f r / (2 * f r) -
            2 * dadhichG M r * deriv f r / (r * f r) -
            2 * (2 * M / r ^ 2) / r + 2 * (1 - dadhichG M r) / r ^ 2 := by
        field_simp [hr0.ne', hs_p.ne', hy_p.ne', hf_p.ne', hg_p.ne']
        rw [hssq, hysq, dadhichG_def]
        field_simp [hr0.ne']
        ring
      rw [h1]; exact hfl
    exact (mul_eq_zero.mp h_alg).resolve_left
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hs_p.ne')
        (mul_ne_zero (pow_ne_zero 2 hr0.ne') hy_p.ne')))
  have hflux_const : ∀ {x y : ℝ}, x ∈ Ioi (2 * M) → y ∈ Ioi (2 * M) → flux x = flux y :=
    fun {x y} hx hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hflux_diff r hr).differentiableWithinAt) hflux_deriv hx hy
  set r₁ := 3 * M
  have hr₁ : r₁ ∈ Ioi (2 * M) := by change 2 * M < 3 * M; linarith
  set lam : ℝ := flux r₁ / M
  let w : ℝ → ℝ := fun t ↦ y t - lam * s t
  have hw_deriv : Set.EqOn (deriv w) 0 (Ioi (2 * M)) := by
    intro r hr
    have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
    have hs_p : 0 < s r := Real.sqrt_pos.mpr (hg_pos r hr)
    have hfl_eq : flux r = flux r₁ := hflux_const hr hr₁
    have hy'_d : HasDerivAt y (deriv y r) r :=
      ((hy_cd r hr).differentiableAt (by simp)).hasDerivAt
    have hw_d : HasDerivAt w (deriv y r - lam * (M / (r ^ 2 * s r))) r :=
      hy'_d.fun_sub ((hs_d1 r hr).const_mul lam)
    rw [hw_d.deriv]
    dsimp [lam]
    rw [show flux r₁ = r ^ 2 * s r * deriv y r from hfl_eq.symm]
    field_simp [hr0.ne', hs_p.ne', hM.ne']
    ring
  have hw_diff : ∀ r ∈ Ioi (2 * M), DifferentiableAt ℝ w r := fun r hr ↦
    ((hy_cd r hr).differentiableAt (by simp)).sub
      ((hs_d1 r hr).differentiableAt.const_mul lam)
  have hw_const : ∀ {x y : ℝ}, x ∈ Ioi (2 * M) → y ∈ Ioi (2 * M) → w x = w y := fun {x y} hx hy ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hw_diff r hr).differentiableWithinAt) hw_deriv hx hy
  refine ⟨w r₁, lam, fun r hr ↦ ?_⟩
  have hwr : w r = w r₁ := hw_const hr hr₁
  have hy_eq : y r = w r₁ + lam * s r := by dsimp [w] at hwr; linarith
  have hsq : y r ^ 2 = f r := Real.sq_sqrt (hf_pos r hr).le
  rw [← hsq, hy_eq]; rfl

/-- Time-coordinate rescaling reducing `\label{Dadhich}` (`main.tex:96–98`) to
`dadhichF M p r` (`\label{g-tt}`, `main.tex:99–102`). -/
theorem dadhich_time_rescale {κ lam M r : ℝ} (hlam : lam ≠ 0) (hkl : κ + lam ≠ 0) :
    (κ + lam * Real.sqrt (1 - 2 * M / r)) ^ 2 / (κ + lam) ^ 2 =
      ((κ / lam) + Real.sqrt (1 - 2 * M / r)) ^ 2 / ((κ / lam) + 1) ^ 2 := by
  field_simp [hlam, hkl]

/-! ### 3. The Dadhich Wormhole Metric, `IsWormholeSpacetime`, and Einstein Equations -/

/-- Dadhich wormhole temporal metric component
`f(r) = (p + √(1 - 2M/r))² / (p + 1)²` (`\label{g-tt}`, `main.tex:100–102`). -/
def dadhichF (M p r : ℝ) : ℝ :=
  (p + Real.sqrt (1 - 2 * M / r)) ^ 2 / (p + 1) ^ 2

theorem dadhichF_def (M p r : ℝ) :
    dadhichF M p r = (p + Real.sqrt (1 - 2 * M / r)) ^ 2 / (p + 1) ^ 2 := by rfl

/-- Dadhich redshift function `Φ(r) = log ((p + √(1 - 2M/r)) / (p + 1))`. -/
def dadhichPhi (M p r : ℝ) : ℝ :=
  Real.log ((p + Real.sqrt (1 - 2 * M / r)) / (p + 1))

theorem dadhichPhi_def (M p r : ℝ) :
    dadhichPhi M p r = Real.log ((p + Real.sqrt (1 - 2 * M / r)) / (p + 1)) := by rfl

theorem dadhichF_pos {M p r : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hr : 2 * M < r) :
    0 < dadhichF M p r := by
  have hr0 : 0 < r := by linarith
  have hg : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  have hs : 0 < Real.sqrt (1 - 2 * M / r) := Real.sqrt_pos.mpr hg
  exact div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))

theorem dadhichG_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) : 0 < dadhichG M r := by
  have hr0 : 0 < r := by linarith
  rw [dadhichG_def, sub_pos, div_lt_one hr0]; exact hr

theorem exp_two_mul_dadhichPhi {M p r : ℝ} (hp : 0 < p) :
    Real.exp (2 * dadhichPhi M p r) = dadhichF M p r := by
  have hpos : 0 < (p + Real.sqrt (1 - 2 * M / r)) / (p + 1) :=
    div_pos (add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)) (by linarith)
  rw [dadhichPhi_def, show 2 * Real.log ((p + Real.sqrt (1 - 2 * M / r)) / (p + 1)) =
      ((2 : ℕ) : ℝ) * Real.log ((p + Real.sqrt (1 - 2 * M / r)) / (p + 1)) by norm_num,
    Real.exp_nat_mul, Real.exp_log hpos, div_pow, dadhichF_def]

/-- For `M > 0` and `p > 0`, the Dadhich solution satisfies every traversability, no-horizon,
throat, and asymptotic flatness condition of `IsWormholeSpacetime`
(`\label{sec-2}`, `main.tex:86–102`). -/
theorem isWormholeSpacetime_dadhich {M p : ℝ} (hM : 0 < M) (hp : 0 < p) :
    IsWormholeSpacetime (2 * M) (dadhichF M p) (dadhichPhi M p) (fun _ ↦ 2 * M) where
  throat_pos := by linarith
  redshift_eq _ _ := (exp_two_mul_dadhichPhi hp).symm
  no_horizon r _ := by
    rw [dadhichF_def]
    have hnum : 0 < p + Real.sqrt (1 - 2 * M / r) :=
      add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)
    have hden : 0 < p + 1 := by linarith
    exact (div_pos (sq_pos_of_pos hnum) (sq_pos_of_pos hden)).ne'
  continuous_redshift := by
    have hfun :
        dadhichPhi M p = fun r ↦ Real.log ((p + Real.sqrt (1 - 2 * M / r)) / (p + 1)) :=
      funext (dadhichPhi_def M p)
    rw [hfun]
    intro r hr
    have hr0 : r ≠ 0 := by linarith [mem_Ici.mp hr]
    have hc_div : ContinuousAt (fun t : ℝ ↦ 2 * M / t) r :=
      continuousAt_const.div continuousAt_id hr0
    have hc_sqrt : ContinuousAt (fun t : ℝ ↦ Real.sqrt (1 - 2 * M / t)) r :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub hc_div)
    have hc_rat : ContinuousAt (fun t : ℝ ↦ (p + Real.sqrt (1 - 2 * M / t)) / (p + 1)) r :=
      (continuousAt_const.add hc_sqrt).div_const (p + 1)
    have hpos : (p + Real.sqrt (1 - 2 * M / r)) / (p + 1) ≠ 0 := by
      have hnum : 0 < p + Real.sqrt (1 - 2 * M / r) :=
        add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)
      have hden : 0 < p + 1 := by linarith
      exact (div_pos hnum hden).ne'
    exact (hc_rat.log hpos).continuousWithinAt
  throat_eq := rfl
  shape_bound r hr := by
    have hr0 : 0 < r := by linarith
    exact (div_le_one hr0).mpr hr
  asymp_redshift := by
    have hdiv : Tendsto (fun r : ℝ ↦ 2 * M / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Tendsto (fun r : ℝ ↦ 1 - 2 * M / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    rw [sub_zero] at hsub
    have hsq : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - 2 * M / r)) atTop (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsub
    rw [Real.sqrt_one] at hsq
    have hratio : Tendsto (fun r : ℝ ↦ (p + Real.sqrt (1 - 2 * M / r)) / (p + 1)) atTop
        (𝓝 ((p + 1) / (p + 1))) :=
      (tendsto_const_nhds.add hsq).div_const (p + 1)
    rw [div_self (by linarith)] at hratio
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have hfun : dadhichPhi M p = fun r ↦ Real.log ((p + Real.sqrt (1 - 2 * M / r)) / (p + 1)) :=
      funext (dadhichPhi_def M p)
    rw [hfun, ← Real.log_one]
    exact hlog
  asymp_shape := tendsto_const_nhds.div_atTop tendsto_id

/-- In the Schwarzschild limit `p = 0`, `dadhichF M 0 (2 * M) = 0`, contradicting the
no-horizon condition of `IsWormholeSpacetime` (`\label{g-tt}`, `main.tex:91, 100–102`). -/
theorem not_isWormholeSpacetime_dadhich_zero {M : ℝ} (hM : 0 < M) (Φ : ℝ → ℝ) :
    ¬ IsWormholeSpacetime (2 * M) (dadhichF M 0) Φ (fun _ ↦ 2 * M) := by
  intro hw
  have hne : dadhichF M 0 (2 * M) ≠ 0 := hw.no_horizon (2 * M) le_rfl
  have heq : dadhichF M 0 (2 * M) = 0 := by
    rw [dadhichF_def, div_self (mul_ne_zero two_ne_zero hM.ne'), sub_self, Real.sqrt_zero]
    norm_num
  exact hne heq

/-- In the Schwarzschild limit `p = 0`, `dadhichPhi M 0` diverges to `-∞` as `r → (2 * M)⁺`
while taking the totalized value `dadhichPhi M 0 (2 * M) = Real.log 0 = 0`, so it is not
continuous on `[2 * M, ∞)` (`\label{g-tt}`, `main.tex:91, 100–102`). -/
theorem not_continuousOn_dadhichPhi_zero {M : ℝ} (hM : 0 < M) :
    ¬ ContinuousOn (dadhichPhi M 0) (Set.Ici (2 * M)) := by
  intro hcont
  have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM.ne'
  have hval : dadhichPhi M 0 (2 * M) = 0 := by
    rw [dadhichPhi_def, div_self h2M, sub_self, Real.sqrt_zero, zero_add, zero_add, div_one,
      Real.log_zero]
  have hlim : Tendsto (dadhichPhi M 0) (𝓝[>] (2 * M)) (𝓝 (dadhichPhi M 0 (2 * M))) :=
    (hcont (2 * M) self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [hval] at hlim
  have hdiv : Tendsto (fun r : ℝ ↦ 2 * M / r) (𝓝[>] (2 * M)) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ 2 * M / r) (2 * M) :=
      continuousAt_const.div continuousAt_id h2M
    rw [← div_self h2M]
    exact hc.continuousWithinAt
  have hsub : Tendsto (fun r : ℝ ↦ 1 - 2 * M / r) (𝓝[>] (2 * M)) (𝓝 0) := by
    rw [← sub_self (1 : ℝ)]
    exact tendsto_const_nhds.sub hdiv
  have hsq : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - 2 * M / r)) (𝓝[>] (2 * M)) (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hsub
  have hpos : ∀ᶠ r in 𝓝[>] (2 * M), Real.sqrt (1 - 2 * M / r) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
    exact Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hr0]; exact hr)
  have hsq_gt : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - 2 * M / r)) (𝓝[>] (2 * M)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsq, hpos⟩
  have hbot : Tendsto (dadhichPhi M 0) (𝓝[>] (2 * M)) atBot := by
    have hfun : dadhichPhi M 0 = fun r ↦ Real.log (Real.sqrt (1 - 2 * M / r)) := by
      ext r
      rw [dadhichPhi_def, zero_add, zero_add, div_one]
    rw [hfun]
    exact Real.tendsto_log_nhdsGT_zero.comp hsq_gt
  have : (𝓝[>] (2 * M)).NeBot := nhdsGT_neBot (2 * M)
  exact not_tendsto_nhds_of_tendsto_atBot hbot 0 hlim

/-- In the Schwarzschild limit `p = 0`, no metric function `f` pairs with `dadhichPhi M 0` to
form an `IsWormholeSpacetime` (`\label{g-tt}`, `main.tex:91, 100–102`). -/
theorem not_isWormholeSpacetime_dadhichPhi_zero {M : ℝ} (hM : 0 < M) (f : ℝ → ℝ) :
    ¬ IsWormholeSpacetime (2 * M) f (dadhichPhi M 0) (fun _ ↦ 2 * M) :=
  fun hw ↦ not_continuousOn_dadhichPhi_zero hM hw.continuous_redshift

/-- Open exterior coordinate patch `r > 2 M, θ ∈ (0, π)` on `E4` for the Dadhich wormhole. -/
def dadhichExterior (M : ℝ) : Opens E4 where
  carrier := {x : E4 | 2 * M < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi}
  is_open' := by
    have h1c : (fun x : E4 ↦ x 1) = coordCLM 1 := funext fun x ↦ (coordCLM_apply 1 x).symm
    have h2c : (fun x : E4 ↦ x 2) = coordCLM 2 := funext fun x ↦ (coordCLM_apply 2 x).symm
    have hc1 : Continuous (fun x : E4 ↦ x 1) := by rw [h1c]; exact (coordCLM 1).continuous
    have hc2 : Continuous (fun x : E4 ↦ x 2) := by rw [h2c]; exact (coordCLM 2).continuous
    have h1 : IsOpen {x : E4 | 2 * M < x 1} := isOpen_lt continuous_const hc1
    have h2 : IsOpen {x : E4 | 0 < x 2} := isOpen_lt continuous_const hc2
    have h3 : IsOpen {x : E4 | x 2 < Real.pi} := isOpen_lt hc2 continuous_const
    exact h1.inter (h2.inter h3)

theorem mem_dadhichExterior_iff {M : ℝ} {x : E4} :
    x ∈ dadhichExterior M ↔ 2 * M < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi := Iff.rfl

lemma contDiffAt_dadhichF {M p r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    ContDiffAt ℝ ∞ (dadhichF M p) r := by
  have hr0 : 0 < r := by linarith
  have hg : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  have hg_cd : ContDiffAt ℝ ∞ (fun t ↦ 1 - 2 * M / t) r :=
    contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0.ne')
  have hs_cd : ContDiffAt ℝ ∞ (fun t ↦ Real.sqrt (1 - 2 * M / t)) r := hg_cd.sqrt hg.ne'
  have hfun : dadhichF M p = fun t ↦ (p + Real.sqrt (1 - 2 * M / t)) ^ 2 / (p + 1) ^ 2 :=
    funext (dadhichF_def M p)
  rw [hfun]
  exact ((contDiffAt_const.add hs_cd).pow 2).div_const ((p + 1) ^ 2)

lemma contDiffAt_dadhichG {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    ContDiffAt ℝ ∞ (dadhichG M) r := by
  have hr0 : 0 < r := by linarith
  have hfun : dadhichG M = fun t ↦ 1 - 2 * M / t := funext (dadhichG_def M)
  rw [hfun]
  exact contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0.ne')

lemma isRegularMetricDomain_dadhich (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p) :
    IsRegularMetricDomain (dadhichF M p) (dadhichG M) (dadhichExterior M) := by
  rw [isRegularMetricDomain_iff]
  intro x hx
  rw [mem_dadhichExterior_iff] at hx
  have hr0 : 0 < x 1 := by linarith [hx.1]
  have hsin : Real.sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2).ne'
  exact ⟨hr0.ne', hsin, (dadhichF_pos hM hp hx.1).ne', (dadhichG_pos hM hx.1).ne'⟩

/-- Smooth Lorentzian `(3, 1)` metric of the Dadhich scalar-flat wormhole on `dadhichExterior M`. -/
def dadhichMetric (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p) :
    ContMDiffNondegenerateMetric (I := I4) (M := dadhichExterior M) :=
  wormholeMetric (dadhichExterior M) (dadhichF M p) (dadhichG M)
    (fun _ hx ↦ contDiffAt_dadhichF hM ((mem_dadhichExterior_iff.mp hx).1))
    (fun _ hx ↦ contDiffAt_dadhichG hM ((mem_dadhichExterior_iff.mp hx).1))
    (isRegularMetricDomain_dadhich M p hM hp)

theorem dadhichMetric_def (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p) :
    dadhichMetric M p hM hp =
      wormholeMetric (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ hx ↦ contDiffAt_dadhichF hM ((mem_dadhichExterior_iff.mp hx).1))
        (fun _ hx ↦ contDiffAt_dadhichG hM ((mem_dadhichExterior_iff.mp hx).1))
        (isRegularMetricDomain_dadhich M p hM hp) := by rfl

/-- `dadhichMetric` is Lorentzian of signature `(3, 1)`. -/
theorem isLorentzianMetric_dadhichMetric (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p) :
    IsLorentzianMetric 3 (dadhichMetric M p hM hp) := by
  rw [dadhichMetric_def]
  refine isLorentzianMetric_wormholeMetric _ _ _ _ _ _ fun x hx ↦ ?_
  have hr := (mem_dadhichExterior_iff.mp hx).1
  exact ⟨dadhichF_pos hM hp hr, dadhichG_pos hM hr⟩

private theorem dadhichF_derivs {M p r : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hr : 2 * M < r) :
    let s := Real.sqrt (1 - 2 * M / r)
    deriv (dadhichF M p) r = 2 * M * (p + s) / ((p + 1) ^ 2 * r ^ 2 * s) ∧
      deriv (deriv (dadhichF M p)) r =
        2 * M * (M * s - (p + s) * (2 * r * s ^ 2 + M)) /
          ((p + 1) ^ 2 * r ^ 4 * s ^ 3) := by
  intro s
  have hr0 : 0 < r := by linarith
  have hg : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hg
  have hs_d : ∀ t : ℝ, 2 * M < t →
      HasDerivAt (fun z ↦ Real.sqrt (1 - 2 * M / z))
        (M / (t ^ 2 * Real.sqrt (1 - 2 * M / t))) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hgt : 0 < 1 - 2 * M / t := by rw [sub_pos, div_lt_one ht0]; exact ht
    have hst : Real.sqrt (1 - 2 * M / t) ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
    have hfun : (fun z ↦ 1 - 2 * M / z) = dadhichG M := funext fun z ↦ (dadhichG_def M z).symm
    have hg_d : HasDerivAt (fun z ↦ 1 - 2 * M / z) (2 * M / t ^ 2) t := by
      rw [hfun]; exact hasDerivAt_dadhichG ht0.ne'
    refine (hg_d.sqrt hgt.ne').congr_deriv ?_
    field_simp [ht0.ne', hst]
  have hf_d : ∀ t : ℝ, 2 * M < t →
      HasDerivAt (dadhichF M p)
        (2 * M * (p + Real.sqrt (1 - 2 * M / t)) /
          ((p + 1) ^ 2 * t ^ 2 * Real.sqrt (1 - 2 * M / t))) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hgt : 0 < 1 - 2 * M / t := by rw [sub_pos, div_lt_one ht0]; exact ht
    have hst : Real.sqrt (1 - 2 * M / t) ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
    have hadd : HasDerivAt (fun z ↦ p + Real.sqrt (1 - 2 * M / z))
        (M / (t ^ 2 * Real.sqrt (1 - 2 * M / t))) t :=
      ((hasDerivAt_const t p).fun_add (hs_d t ht)).congr_deriv (by rw [zero_add])
    have hsq := (hadd.fun_pow 2).div_const ((p + 1) ^ 2)
    have hffun : dadhichF M p = fun z ↦ (p + Real.sqrt (1 - 2 * M / z)) ^ 2 / (p + 1) ^ 2 :=
      funext (dadhichF_def M p)
    rw [hffun]
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [ht0.ne', hst, hp1]
  refine ⟨(hf_d r hr).deriv, ?_⟩
  have hev : deriv (dadhichF M p) =ᶠ[𝓝 r] fun t ↦
      2 * M * (p + Real.sqrt (1 - 2 * M / t)) /
        ((p + 1) ^ 2 * t ^ 2 * Real.sqrt (1 - 2 * M / t)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hf_d t ht).deriv
  have hnum : HasDerivAt (fun t ↦ 2 * M * (p + Real.sqrt (1 - 2 * M / t)))
      (2 * M * (M / (r ^ 2 * s))) r :=
    (((hasDerivAt_const r p).fun_add (hs_d r hr)).congr_deriv (by rw [zero_add])).const_mul (2 * M)
  have hden : HasDerivAt (fun t ↦ (p + 1) ^ 2 * t ^ 2 * Real.sqrt (1 - 2 * M / t))
      ((p + 1) ^ 2 * (2 * r * s + r ^ 2 * (M / (r ^ 2 * s)))) r := by
    have hfun_den : (fun t ↦ (p + 1) ^ 2 * t ^ 2 * Real.sqrt (1 - 2 * M / t)) =
        fun t ↦ (p + 1) ^ 2 * (t ^ 2 * Real.sqrt (1 - 2 * M / t)) := funext fun t ↦ by ring
    have ht2s : HasDerivAt (fun t ↦ t ^ 2 * Real.sqrt (1 - 2 * M / t))
        (2 * r * s + r ^ 2 * (M / (r ^ 2 * s))) r := by
      refine ((hasDerivAt_pow 2 r).fun_mul (hs_d r hr)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; rfl
    rw [hfun_den]
    exact ht2s.const_mul ((p + 1) ^ 2)
  have hden_ne : (p + 1) ^ 2 * r ^ 2 * s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith)) (pow_ne_zero 2 hr0.ne')) hs_pos.ne'
  have hq := hnum.fun_div hden hden_ne
  rw [hev.deriv_eq, hq.deriv]
  dsimp only [s] at hs_pos ⊢
  generalize Real.sqrt (1 - 2 * M / r) = sr at hs_pos ⊢
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp [hr0.ne', hs_pos.ne', hp1]

/-- Scalar curvature of `dadhichMetric` vanishes pointwise on `dadhichExterior M` (`Sec. 2`). -/
theorem metricScalarCurvature_dadhichMetric_eq_zero (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p)
    (x : dadhichExterior M) :
    metricScalarCurvature (dadhichMetric M p hM hp) x = 0 := by
  rw [dadhichMetric_def, scalarCurvature_wormholeMetric]
  have hx := (mem_dadhichExterior_iff.mp x.2).1
  have hr0 : 0 < x.1 1 := by linarith
  have hg : 0 < 1 - 2 * M / x.1 1 := by rw [sub_pos, div_lt_one hr0]; exact hx
  set s := Real.sqrt (1 - 2 * M / x.1 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hg
  have hs_sq : s ^ 2 = 1 - 2 * M / x.1 1 := Real.sq_sqrt hg.le
  obtain ⟨hf1, hf2⟩ := dadhichF_derivs hM hp hx
  have hg1 : deriv (dadhichG M) (x.1 1) = 2 * M / (x.1 1) ^ 2 :=
    (hasDerivAt_dadhichG hr0.ne').deriv
  rw [hf1, hf2, hg1, dadhichF_def, dadhichG_def]
  dsimp only [s] at hs_pos hs_sq ⊢
  generalize Real.sqrt (1 - 2 * M / x.1 1) = sr at hs_pos hs_sq ⊢
  have hp1 : p + 1 ≠ 0 := by linarith
  have hps : p + sr ≠ 0 := by linarith
  have hsr2 : x.1 1 * sr ^ 2 = x.1 1 - 2 * M := by
    rw [hs_sq]; field_simp [hr0.ne']
  field_simp [hr0.ne', hs_pos.ne', hp1, hps]
  have hsub : x.1 1 - 2 * M - x.1 1 * sr ^ 2 = 0 := sub_eq_zero.mpr hsr2.symm
  calc
    2 * (M * (((x.1 1 - 2 * M) * (-(M * sr - (p + sr) * (2 * x.1 1 * sr ^ 2 + M)) + M * sr) -
          M * x.1 1 * sr ^ 2 * (p + sr)) -
          2 * x.1 1 * (x.1 1 - 2 * M) * sr ^ 2 * (p + sr) -
          2 * x.1 1 ^ 2 * sr ^ 3 * (p + sr) ^ 2) +
        x.1 1 ^ 2 * sr ^ 3 * (p + sr) ^ 2 * (x.1 1 - (x.1 1 - 2 * M))) =
      2 * M ^ 2 * (p + sr) * (x.1 1 - 2 * M - x.1 1 * sr ^ 2) := by ring
    _ = x.1 1 ^ 5 * sr ^ 3 * (p + sr) ^ 2 * 0 := by rw [hsub, mul_zero, mul_zero]

/-- The Dadhich wormhole metric `dadhichMetric` is scalar-flat (`R = 0`) everywhere on
`dadhichExterior M` (`\label{sec-2}`, `main.tex:95`). -/
theorem isScalarFlat_dadhichMetric (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p) :
    @ContMDiffNondegenerateMetric.IsScalarFlat E4 _ _ _ E4 _ I4 (dadhichExterior M) _ _ _ _
      (dadhichMetric M p hM hp) (dadhichMetric M p hM hp).leviCivitaConnection
      ((dadhichMetric M p hM hp).isLeviCivitaConnection_leviCivitaConnection
        |>.contMDiffCovariantDerivative le_rfl) := by
  rw [@ContMDiffNondegenerateMetric.isScalarFlat_iff E4 _ _ _ E4 _ I4 (dadhichExterior M) _ _ _ _
    (dadhichMetric M p hM hp) (dadhichMetric M p hM hp).leviCivitaConnection
    ((dadhichMetric M p hM hp).isLeviCivitaConnection_leviCivitaConnection
      |>.contMDiffCovariantDerivative le_rfl)]
  intro x
  rw [← metricScalarCurvature_def]
  exact metricScalarCurvature_dadhichMetric_eq_zero M p hM hp x

/-- Einstein tensor of `dadhichMetric` equals `8π T^μ_ν` for `ρ = 0`, `p_r = dadhichPr M p`,
and `p_t = dadhichPt M p` (`\label{TEM}`, `main.tex:105–108`). -/
theorem einsteinOp_dadhichMetric (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p)
    (x : dadhichExterior M) :
    einsteinOp (dadhichMetric M p hM hp) x =
      (8 * Real.pi) • anisotropicFluidOp (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p)
        (fun _ hz ↦ contDiffAt_dadhichF hM ((mem_dadhichExterior_iff.mp hz).1))
        (fun _ hz ↦ contDiffAt_dadhichG hM ((mem_dadhichExterior_iff.mp hz).1))
        (isRegularMetricDomain_dadhich M p hM hp) x := by
  let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x
  let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
  apply B.ext
  intro i
  apply B.repr.injective
  ext k
  simp only [LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hr0 : 0 < x.1 1 := by linarith
  have hg : 0 < 1 - 2 * M / x.1 1 := by rw [sub_pos, div_lt_one hr0]; exact hr
  set s := Real.sqrt (1 - 2 * M / x.1 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hg
  have hs_sq : s ^ 2 = 1 - 2 * M / x.1 1 := Real.sq_sqrt hg.le
  obtain ⟨hf1, hf2⟩ := dadhichF_derivs hM hp hr
  have hg1 : deriv (dadhichG M) (x.1 1) = 2 * M / (x.1 1) ^ 2 :=
    (hasDerivAt_dadhichG hr0.ne').deriv
  rw [dadhichMetric_def, anisotropicFluidOp_repr]
  by_cases hik : k = i
  · subst hik
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · rw [einsteinOp_tt, hg1, dadhichG_def, Matrix.diagonal_apply_eq]
      rw [show (![-(0 : ℝ), dadhichPr M p (x.1 1), dadhichPt M p (x.1 1),
        dadhichPt M p (x.1 1)] : Fin 4 → ℝ) 0 = 0 by simp]
      field_simp [hr0.ne']
      ring
    · rw [einsteinOp_rr, hf1, dadhichF_def, dadhichG_def, Matrix.diagonal_apply_eq]
      rw [show (![-(0 : ℝ), dadhichPr M p (x.1 1), dadhichPt M p (x.1 1),
        dadhichPt M p (x.1 1)] : Fin 4 → ℝ) 1 = dadhichPr M p (x.1 1) from rfl, dadhichPr_def]
      dsimp only [s] at hs_pos hs_sq ⊢
      generalize Real.sqrt (1 - 2 * M / x.1 1) = sr at hs_pos hs_sq ⊢
      have hp1 : p + 1 ≠ 0 := by linarith
      have hps : p + sr ≠ 0 := by linarith
      have hsr2 : x.1 1 * sr ^ 2 = x.1 1 - 2 * M := by
        rw [hs_sq]; field_simp [hr0.ne']
      field_simp [hr0.ne', hs_pos.ne', hp1, hps, Real.pi_ne_zero]
      have hsub : x.1 1 - 2 * M - x.1 1 * sr ^ 2 = 0 := sub_eq_zero.mpr hsr2.symm
      nlinarith [hsr2, hsub]
    · rw [einsteinOp_thetatheta, hf1, hf2, hg1, dadhichF_def, dadhichG_def,
        Matrix.diagonal_apply_eq]
      rw [show (![-(0 : ℝ), dadhichPr M p (x.1 1), dadhichPt M p (x.1 1),
        dadhichPt M p (x.1 1)] : Fin 4 → ℝ) 2 = dadhichPt M p (x.1 1) from rfl, dadhichPt_def]
      dsimp only [s] at hs_pos hs_sq ⊢
      generalize Real.sqrt (1 - 2 * M / x.1 1) = sr at hs_pos hs_sq ⊢
      have hp1 : p + 1 ≠ 0 := by linarith
      have hps : p + sr ≠ 0 := by linarith
      have hsr2 : x.1 1 * sr ^ 2 = x.1 1 - 2 * M := by
        rw [hs_sq]; field_simp [hr0.ne']
      field_simp [hr0.ne', hs_pos.ne', hp1, hps, Real.pi_ne_zero]
      have hsub : x.1 1 - 2 * M - x.1 1 * sr ^ 2 = 0 := sub_eq_zero.mpr hsr2.symm
      nlinarith [hsr2, hsub, congrArg (fun z ↦ sr * z) hsr2,
        congrArg (fun z ↦ p * z) hsr2]
    · rw [einsteinOp_phiphi_eq_thetatheta, einsteinOp_thetatheta, hf1, hf2, hg1,
        dadhichF_def, dadhichG_def, Matrix.diagonal_apply_eq]
      rw [show (![-(0 : ℝ), dadhichPr M p (x.1 1), dadhichPt M p (x.1 1),
        dadhichPt M p (x.1 1)] : Fin 4 → ℝ) 3 = dadhichPt M p (x.1 1) from rfl, dadhichPt_def]
      dsimp only [s] at hs_pos hs_sq ⊢
      generalize Real.sqrt (1 - 2 * M / x.1 1) = sr at hs_pos hs_sq ⊢
      have hp1 : p + 1 ≠ 0 := by linarith
      have hps : p + sr ≠ 0 := by linarith
      have hsr2 : x.1 1 * sr ^ 2 = x.1 1 - 2 * M := by
        rw [hs_sq]; field_simp [hr0.ne']
      field_simp [hr0.ne', hs_pos.ne', hp1, hps, Real.pi_ne_zero]
      have hsub : x.1 1 - 2 * M - x.1 1 * sr ^ 2 = 0 := sub_eq_zero.mpr hsr2.symm
      nlinarith [hsr2, hsub, congrArg (fun z ↦ sr * z) hsr2,
        congrArg (fun z ↦ p * z) hsr2]
  · rw [einsteinOp_offDiag _ _ _ _ _ _ x hik, Matrix.diagonal_apply_ne _ (Ne.symm hik), mul_zero]

private theorem contDiffAt_dadhichPr {M p r : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hr : 2 * M < r) :
    ContDiffAt ℝ ∞ (dadhichPr M p) r := by
  have hr0 : 0 < r := by linarith
  have hg : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  have hs_pos : 0 < Real.sqrt (1 - 2 * M / r) := Real.sqrt_pos.mpr hg
  have hs_cd : ContDiffAt ℝ ∞ (fun t ↦ Real.sqrt (1 - 2 * M / t)) r :=
    (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0.ne')).sqrt hg.ne'
  have hden : 8 * Real.pi * r ^ 3 * (p + Real.sqrt (1 - 2 * M / r)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) (pow_ne_zero 3 hr0.ne'))
      (by linarith)
  have hfn : dadhichPr M p = fun t ↦ -(2 * p * M) / (8 * Real.pi * t ^ 3 *
      (p + Real.sqrt (1 - 2 * M / t))) := funext fun t ↦ dadhichPr_def M p t
  rw [hfn]
  exact contDiffAt_const.div
    ((contDiffAt_const.mul (contDiffAt_id.pow 3)).mul (contDiffAt_const.add hs_cd)) hden

private theorem contDiffAt_dadhichPt {M p r : ℝ} (hM : 0 < M) (hp : 0 ≤ p) (hr : 2 * M < r) :
    ContDiffAt ℝ ∞ (dadhichPt M p) r := by
  have hr0 : 0 < r := by linarith
  have hg : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  have hs_pos : 0 < Real.sqrt (1 - 2 * M / r) := Real.sqrt_pos.mpr hg
  have hs_cd : ContDiffAt ℝ ∞ (fun t ↦ Real.sqrt (1 - 2 * M / t)) r :=
    (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0.ne')).sqrt hg.ne'
  have hden : 8 * Real.pi * r ^ 3 * (p + Real.sqrt (1 - 2 * M / r)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) (pow_ne_zero 3 hr0.ne'))
      (by linarith)
  have hfn : dadhichPt M p = fun t ↦ p * M / (8 * Real.pi * t ^ 3 *
      (p + Real.sqrt (1 - 2 * M / t))) := funext fun t ↦ dadhichPt_def M p t
  rw [hfn]
  exact contDiffAt_const.div
    ((contDiffAt_const.mul (contDiffAt_id.pow 3)).mul (contDiffAt_const.add hs_cd)) hden

/-- Covariant conservation `∇_μ T^μ_r = 0` holds identically on the Dadhich wormhole
(`\label{sec-2}`, `main.tex:95`). -/
theorem divBilin_dadhich_anisotropicFluid (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p)
    (x : dadhichExterior M) :
    let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    (dadhichMetric M p hM hp).divBilin (dadhichMetric M p hM hp).leviCivitaConnection
      (anisotropicFluidTensor (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p)) x (B 1) = 0 := by
  intro e B
  rw [dadhichMetric_def, divBilin_anisotropicFluidTensor (dadhichExterior M) (dadhichF M p)
    (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p)
    (fun _ hz ↦ contDiffAt_dadhichF hM ((mem_dadhichExterior_iff.mp hz).1))
    (fun _ hz ↦ contDiffAt_dadhichG hM ((mem_dadhichExterior_iff.mp hz).1))
    (fun _ _ ↦ contDiffAt_const)
    (fun _ hz ↦ contDiffAt_dadhichPr hM hp ((mem_dadhichExterior_iff.mp hz).1))
    (fun _ hz ↦ contDiffAt_dadhichPt hM hp ((mem_dadhichExterior_iff.mp hz).1))
    (isRegularMetricDomain_dadhich M p hM hp) x]
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hr0 : 0 < x.1 1 := by linarith
  have hg : 0 < 1 - 2 * M / x.1 1 := by rw [sub_pos, div_lt_one hr0]; exact hr
  set s := Real.sqrt (1 - 2 * M / x.1 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hg
  obtain ⟨hf1, -⟩ := dadhichF_derivs hM hp hr
  have hpr1 : deriv (dadhichPr M p) (x.1 1) =
      2 * p * M * (3 * (p + s) * (x.1 1) * s + M) /
        (8 * Real.pi * (x.1 1) ^ 5 * s * (p + s) ^ 2) := by
    have hgf : (fun t ↦ 1 - 2 * M / t) = dadhichG M := funext fun t ↦ (dadhichG_def M t).symm
    have hd_in : HasDerivAt (fun t ↦ 1 - 2 * M / t) (2 * M / (x.1 1) ^ 2) (x.1 1) := by
      rw [hgf]; exact hasDerivAt_dadhichG hr0.ne'
    have hs_d : HasDerivAt (fun t ↦ Real.sqrt (1 - 2 * M / t)) (M / ((x.1 1) ^ 2 * s)) (x.1 1) := by
      refine (hd_in.sqrt hg.ne').congr_deriv ?_
      change 2 * M / (x.1 1) ^ 2 / (2 * s) = _
      field_simp [hr0.ne', hs_pos.ne']
    have hden_d : HasDerivAt
        (fun t ↦ 8 * Real.pi * t ^ 3 * (p + Real.sqrt (1 - 2 * M / t)))
        (8 * Real.pi * (3 * (x.1 1) ^ 2 * (p + s) +
          (x.1 1) ^ 3 * (M / ((x.1 1) ^ 2 * s)))) (x.1 1) := by
      have hm := ((hasDerivAt_pow 3 (x.1 1)).const_mul (8 * Real.pi)).fun_mul
        (((hasDerivAt_const (x.1 1) p).fun_add hs_d).congr_deriv (by rw [zero_add]))
      refine hm.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring
    have hden_ne : 8 * Real.pi * (x.1 1) ^ 3 * (p + s) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero)
        (pow_ne_zero 3 hr0.ne')) (by linarith)
    have hq := (hasDerivAt_const (x.1 1) (-(2 * p * M))).fun_div hden_d hden_ne
    have hfn : dadhichPr M p = fun t ↦ -(2 * p * M) / (8 * Real.pi * t ^ 3 *
        (p + Real.sqrt (1 - 2 * M / t))) := funext fun t ↦ dadhichPr_def M p t
    rw [hfn, hq.deriv]
    dsimp only [s] at hs_pos ⊢
    generalize Real.sqrt (1 - 2 * M / x.1 1) = sr at hs_pos ⊢
    have hps : p + sr ≠ 0 := by linarith
    field_simp [hr0.ne', hs_pos.ne', hps, Real.pi_ne_zero]; ring
  dsimp only
  rw [hpr1, hf1, dadhichF_def, dadhichPr_def, dadhichPt_def]
  dsimp only [s] at hs_pos ⊢
  generalize Real.sqrt (1 - 2 * M / x.1 1) = sr at hs_pos ⊢
  have hp1 : p + 1 ≠ 0 := by linarith
  have hps : p + sr ≠ 0 := by linarith
  field_simp [hr0.ne', hs_pos.ne', hp1, hps, Real.pi_ne_zero]
  ring

/-! ### 4. Null and Weak Energy Condition Violations & Non-Vacuity Witness (`main.tex:109`) -/

private lemma dadhichMetric_radial_eval (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p)
    (x : dadhichExterior M) (a b : ℝ) :
    let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    dadhichMetric M p hM hp x (a • B 0 + b • B 1) (a • B 0 + b • B 1) =
      -(dadhichF M p (x.1 1)) * a ^ 2 + (dadhichG M (x.1 1))⁻¹ * b ^ 2 := by
  intro e B
  have hB0 : tangentSpaceOpenEquiv (I := I4) x (B 0) = e4Basis 0 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M) x 0
  have hB1 : tangentSpaceOpenEquiv (I := I4) x (B 1) = e4Basis 1 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M) x 1
  simp only [dadhichMetric_def, map_add, ContinuousLinearMap.map_smul,
    add_apply, smul_apply, smul_eq_mul,
    wormholeMetric_apply, hB0, hB1, wormholeBilin_apply,
    e4Basis_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, add_zero, zero_add]
  ring

private lemma dadhichFluid_radial_eval (M p : ℝ) (x : dadhichExterior M) (a b : ℝ) :
    let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    anisotropicFluidTensor (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) x (a • B 0 + b • B 1) (a • B 0 + b • B 1) =
      dadhichPr M p (x.1 1) / dadhichG M (x.1 1) * b ^ 2 := by
  intro e B
  have hB0 : tangentSpaceOpenEquiv (I := I4) x (B 0) = e4Basis 0 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M) x 0
  have hB1 : tangentSpaceOpenEquiv (I := I4) x (B 1) = e4Basis 1 :=
    tangentSpaceOpenEquiv_basisAt_e4Basis (dadhichExterior M) x 1
  simp only [anisotropicFluidTensor_apply, map_add, ContinuousLinearMap.map_smul,
    add_apply, smul_apply, smul_eq_mul,
    hB0, hB1, anisotropicFluidBilin_apply, e4Basis_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, add_zero, zero_add]
  ring

/-- Null energy condition (NEC) violation: for `M > 0, p > 0`, at every exterior point there exists
a radial lightlike vector `k` (`IsLightlikeVector`) with `T(k, k) < 0`
(`\label{sec-2}`, `main.tex:109`). -/
theorem nec_violation_dadhich (M p : ℝ) (hM : 0 < M) (hp : 0 < p) (x : dadhichExterior M) :
    ∃ k : TangentSpace I4 x,
      IsLightlikeVector (dadhichMetric M p hM hp.le) x k ∧
        anisotropicFluidTensor (dadhichExterior M) (dadhichF M p) (dadhichG M)
          (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) x k k < 0 := by
  let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x
  let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
  set r := (x : E4) 1
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hf_p : 0 < dadhichF M p r := dadhichF_pos hM hp.le hr
  have hg_p : 0 < dadhichG M r := dadhichG_pos hM hr
  let k : TangentSpace I4 x := (Real.sqrt (dadhichF M p r))⁻¹ • B 0 + Real.sqrt (dadhichG M r) • B 1
  refine ⟨k, ?_, ?_⟩
  · rw [isLightlikeVector_iff]
    refine ⟨?_, ?_⟩
    · rw [dadhichMetric_radial_eval]
      have hk0 : Real.sqrt (dadhichF M p r) ^ 2 = dadhichF M p r := Real.sq_sqrt hf_p.le
      have hk1 : Real.sqrt (dadhichG M r) ^ 2 = dadhichG M r := Real.sq_sqrt hg_p.le
      rw [inv_pow, hk0, hk1]
      dsimp only [r] at hf_p hg_p ⊢
      field_simp [hf_p.ne', hg_p.ne']
      ring
    · intro hk_zero
      have h1 := congrArg (fun v ↦ B.repr v 1) hk_zero
      simp only [k, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, zero_add, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      exact (Real.sqrt_pos.mpr hg_p).ne' h1
  · rw [dadhichFluid_radial_eval]
    have hk1 : Real.sqrt (dadhichG M r) ^ 2 = dadhichG M r := Real.sq_sqrt hg_p.le
    dsimp only [r] at hk1 hg_p ⊢
    rw [hk1, div_mul_cancel₀ _ hg_p.ne', dadhichPr_def]
    have hr0 : 0 < x.1 1 := by linarith
    have hs : 0 ≤ Real.sqrt (1 - 2 * M / x.1 1) := Real.sqrt_nonneg _
    have hden : 0 < 8 * Real.pi * x.1 1 ^ 3 * (p + Real.sqrt (1 - 2 * M / x.1 1)) := by
      have : 0 < p + Real.sqrt (1 - 2 * M / x.1 1) := by linarith
      positivity [Real.pi_pos]
    exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- Weak energy condition (WEC) violation: for `M > 0, p > 0`, at every exterior point there exists
a timelike vector `v` (`IsTimelikeVector`) with `T(v, v) < 0` (`\label{sec-2}`, `main.tex:109`). -/
theorem wec_violation_dadhich (M p : ℝ) (hM : 0 < M) (hp : 0 < p) (x : dadhichExterior M) :
    ∃ v : TangentSpace I4 x,
      IsTimelikeVector (dadhichMetric M p hM hp.le) x v ∧
        anisotropicFluidTensor (dadhichExterior M) (dadhichF M p) (dadhichG M)
          (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) x v v < 0 := by
  let e := trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x
  let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
  set r := (x : E4) 1
  have hr := (mem_dadhichExterior_iff.mp x.2).1
  have hf_p : 0 < dadhichF M p r := dadhichF_pos hM hp.le hr
  have hg_p : 0 < dadhichG M r := dadhichG_pos hM hr
  let v : TangentSpace I4 x :=
    (2 * (Real.sqrt (dadhichF M p r))⁻¹) • B 0 + Real.sqrt (dadhichG M r) • B 1
  refine ⟨v, ?_, ?_⟩
  · rw [isTimelikeVector_iff, dadhichMetric_radial_eval]
    have hk0 : Real.sqrt (dadhichF M p r) ^ 2 = dadhichF M p r := Real.sq_sqrt hf_p.le
    have hk1 : Real.sqrt (dadhichG M r) ^ 2 = dadhichG M r := Real.sq_sqrt hg_p.le
    dsimp only [r] at hk0 hk1 hf_p hg_p ⊢
    have hcalc : -(dadhichF M p (x.1 1)) * (2 * (Real.sqrt (dadhichF M p (x.1 1)))⁻¹) ^ 2 +
        (dadhichG M (x.1 1))⁻¹ * Real.sqrt (dadhichG M (x.1 1)) ^ 2 = -3 := by
      rw [mul_pow, inv_pow, hk0, hk1]
      field_simp [hf_p.ne', hg_p.ne']
      ring
    rw [hcalc]
    norm_num
  · rw [dadhichFluid_radial_eval]
    have hk1 : Real.sqrt (dadhichG M r) ^ 2 = dadhichG M r := Real.sq_sqrt hg_p.le
    dsimp only [r] at hk1 hg_p ⊢
    rw [hk1, div_mul_cancel₀ _ hg_p.ne', dadhichPr_def]
    have hr0 : 0 < x.1 1 := by linarith
    have hden : 0 < 8 * Real.pi * x.1 1 ^ 3 * (p + Real.sqrt (1 - 2 * M / x.1 1)) := by
      have : 0 < p + Real.sqrt (1 - 2 * M / x.1 1) := by
        linarith [Real.sqrt_nonneg (1 - 2 * M / x.1 1)]
      positivity [Real.pi_pos]
    exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- Joint non-vacuity witness at `M = 1, p = 1/2`, `x = (0, 4, π/2, 0)`: simultaneously inhabits
`dadhichExterior 1`, Lorentzian `(3, 1)` signature, scalar-flatness, `IsWormholeSpacetime`,
Einstein's equations, radial conservation, and NEC/WEC violations. -/
theorem dadhich_nonvacuity_witness :
    ∃ (x : dadhichExterior 1),
      let G := dadhichMetric 1 (1 / 2) one_pos (by norm_num)
      IsLorentzianMetric 3 G ∧
        @ContMDiffNondegenerateMetric.IsScalarFlat E4 _ _ _ E4 _ I4 (dadhichExterior 1) _ _ _ _
          G G.leviCivitaConnection
          (G.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) ∧
        IsWormholeSpacetime 2 (dadhichF 1 (1 / 2)) (dadhichPhi 1 (1 / 2)) (fun _ ↦ 2) ∧
        (∃ k : TangentSpace I4 x, IsLightlikeVector G x k ∧
          anisotropicFluidTensor (dadhichExterior 1) (dadhichF 1 (1 / 2)) (dadhichG 1)
            (fun _ ↦ 0) (dadhichPr 1 (1 / 2)) (dadhichPt 1 (1 / 2)) x k k < 0) ∧
        (∃ w : TangentSpace I4 x, IsTimelikeVector G x w ∧
          anisotropicFluidTensor (dadhichExterior 1) (dadhichF 1 (1 / 2)) (dadhichG 1)
            (fun _ ↦ 0) (dadhichPr 1 (1 / 2)) (dadhichPt 1 (1 / 2)) x w w < 0) := by
  have hx : mkPt 0 4 (Real.pi / 2) 0 ∈ dadhichExterior 1 := by
    rw [mem_dadhichExterior_iff, mkPt_apply_one, mkPt_apply_two]
    exact ⟨by norm_num, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  refine ⟨⟨mkPt 0 4 (Real.pi / 2) 0, hx⟩,
    isLorentzianMetric_dadhichMetric 1 (1 / 2) one_pos (by norm_num),
    isScalarFlat_dadhichMetric 1 (1 / 2) one_pos (by norm_num), ?_,
    nec_violation_dadhich 1 (1 / 2) one_pos (by norm_num) ⟨mkPt 0 4 (Real.pi / 2) 0, hx⟩,
    wec_violation_dadhich 1 (1 / 2) one_pos (by norm_num) ⟨mkPt 0 4 (Real.pi / 2) 0, hx⟩⟩
  simpa using isWormholeSpacetime_dadhich (M := 1) (p := 1 / 2) one_pos (by norm_num)

end Papers.arxiv_2605_03025
