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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Static Spherically Symmetric Wormhole Spacetime and Curvature Jet Bridge

Formalizes the 4D coordinate spacetime `(t, r, θ, φ)` on `Opens E4`, the static spherically
symmetric metric ansatz `ds² = -f(r) dt² + g(r)⁻¹ dr² + r² (dθ² + sin² θ dφ²)` as a smooth
Lorentzian `(3, 1)` `ContMDiffNondegenerateMetric`, the traversability and asymptotic-flatness
conditions (`IsWormholeSpacetime`), and the intrinsic Levi-Civita Ricci/Einstein tensor bridge to
`TauCeti.Manifold.riemannOfJet`.

## Main declarations

- `E4`, `I4`, `mkPt`, `e4Basis`, `coordCLM`, `coordBilin`: 4D spacetime coordinates and frame.
- `wormholeBilin`, `wormholeAnsatzBilin`, `IsRegularMetricDomain`, `wormholeMetric`,
  `isLorentzianMetric_wormholeMetric`: smooth Lorentzian `(3, 1)` metric on `U : Opens E4`.
- `IsWormholeSpacetime`: traversability, no-horizon, throat, and asymptotic-flatness conditions.
- `leviCivitaRicci`, `metricScalarCurvature`, `einsteinTensor`, `einsteinOp`,
  `opens_e4_ricciTensor_eq_sum_riemannOfJet`: intrinsic Levi-Civita curvature and jet bridge.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 2 (`\label{sec-2}`,
`main.tex:84–95`): `\label{wormhole metric ansatz}` (`main.tex:86–88`), no-horizon, throat, and
asymptotic-flatness items (`main.tex:90–94`).

## Source notes

Line 93 of `main.tex` writes `b(r)/r → 0` as `r → 0` for asymptotic
flatness; the physical asymptotic-flatness limit `r → ∞` is used in `IsWormholeSpacetime` and the
`r → 0` misprint is documented with a compiling counterexample in `ErrataCounterexamples.lean` and
`README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. 4D Spacetime Coordinate Space and Wormhole Metric Carrier -/

/-- Four-dimensional spacetime coordinate space `(t, r, θ, φ)` modelled on
`EuclideanSpace ℝ (Fin 4)`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Smooth model with corners on `E4`. -/
abbrev I4 : ModelWithCorners ℝ E4 E4 := 𝓘(ℝ, E4)

/-- Construct a spacetime point `(t, r, θ, φ) : E4`. -/
def mkPt (t r θ φ : ℝ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![t, r, θ, φ]

@[simp]
theorem mkPt_apply_zero (t r θ φ : ℝ) : mkPt t r θ φ 0 = t := by
  dsimp [mkPt]

@[simp]
theorem mkPt_apply_one (t r θ φ : ℝ) : mkPt t r θ φ 1 = r := by
  dsimp [mkPt]

@[simp]
theorem mkPt_apply_two (t r θ φ : ℝ) : mkPt t r θ φ 2 = θ := by
  dsimp [mkPt]

@[simp]
theorem mkPt_apply_three (t r θ φ : ℝ) : mkPt t r θ φ 3 = φ := by
  dsimp [mkPt]

/-- Standard orthonormal basis of `E4` corresponding to `(∂_t, ∂_r, ∂_θ, ∂_φ)`. -/
def e4Basis : Basis (Fin 4) ℝ E4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

@[simp]
theorem e4Basis_apply (i j : Fin 4) : e4Basis i j = if i = j then (1 : ℝ) else 0 := by
  change EuclideanSpace.basisFun (Fin 4) ℝ i j = _
  simp [EuclideanSpace.basisFun_apply]
  aesop

/-- Continuous coordinate functional `v ↦ v i` on `E4`. -/
def coordCLM (i : Fin 4) : E4 →L[ℝ] ℝ :=
  (e4Basis.coord i).toContinuousLinearMap

@[simp]
theorem coordCLM_apply (i : Fin 4) (v : E4) : coordCLM i v = v i := by
  change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.coord i v = v i
  simp [Basis.coord_apply, EuclideanSpace.basisFun_repr]

/-- Constant elementary coordinate tensor `dx^i ⊗ dx^j` on `E4`. -/
def coordBilin (i j : Fin 4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (coordCLM i).smulRight (coordCLM j)

@[simp]
theorem coordBilin_apply (i j : Fin 4) (u v : E4) :
    coordBilin i j u v = u i * v j := by
  simp [coordBilin]

/-- Bilinear form of the static spherically symmetric metric
`ds² = -f(r) dt² + g(r)⁻¹ dr² + r² (dθ² + sin² θ dφ²)` at coordinate point `x`. -/
def wormholeBilin (f g : ℝ → ℝ) (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (-f (x 1)) • coordBilin 0 0 + (g (x 1))⁻¹ • coordBilin 1 1 +
    ((x 1) ^ 2) • coordBilin 2 2 + ((x 1) ^ 2 * Real.sin (x 2) ^ 2) • coordBilin 3 3

theorem wormholeBilin_def (f g : ℝ → ℝ) (x : E4) :
    wormholeBilin f g x =
      (-f (x 1)) • coordBilin 0 0 + (g (x 1))⁻¹ • coordBilin 1 1 +
        ((x 1) ^ 2) • coordBilin 2 2 + ((x 1) ^ 2 * Real.sin (x 2) ^ 2) • coordBilin 3 3 := by
  rfl

@[simp]
theorem wormholeBilin_apply (f g : ℝ → ℝ) (x u v : E4) :
    wormholeBilin f g x u v =
      (-f (x 1)) * (u 0 * v 0) + (g (x 1))⁻¹ * (u 1 * v 1) +
        (x 1) ^ 2 * (u 2 * v 2) + (x 1) ^ 2 * Real.sin (x 2) ^ 2 * (u 3 * v 3) := by
  simp [wormholeBilin_def]

/-- Wormhole metric ansatz parameterized by redshift `Φ` and shape function `b`
(`\label{wormhole metric ansatz}`, `main.tex:86–88`):
`f(r) = exp (2 Φ r)` and `g(r) = 1 - b r / r`. -/
def wormholeAnsatzBilin (Φ b : ℝ → ℝ) : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  wormholeBilin (fun r ↦ Real.exp (2 * Φ r)) (fun r ↦ 1 - b r / r)

theorem wormholeAnsatzBilin_def (Φ b : ℝ → ℝ) :
    wormholeAnsatzBilin Φ b = wormholeBilin (fun r ↦ Real.exp (2 * Φ r)) (fun r ↦ 1 - b r / r) := by
  rfl

theorem wormholeAnsatzBilin_apply (Φ b : ℝ → ℝ) (x u v : E4) :
    wormholeAnsatzBilin Φ b x u v =
      -(Real.exp (2 * Φ (x 1))) * (u 0 * v 0) +
        (1 - b (x 1) / (x 1))⁻¹ * (u 1 * v 1) +
        (x 1) ^ 2 * (u 2 * v 2) + (x 1) ^ 2 * Real.sin (x 2) ^ 2 * (u 3 * v 3) := by
  simp [wormholeAnsatzBilin_def]

theorem isSymm_wormholeBilin (f g : ℝ → ℝ) (x : E4) :
    (wormholeBilin f g x).toBilinForm.IsSymm := by
  constructor
  intro u v
  simp only [ContinuousLinearMap.toBilinForm_apply, wormholeBilin_apply]
  ring

theorem wormholeBilin_toMatrix (f g : ℝ → ℝ) (x : E4) :
    LinearMap.toMatrix₂ e4Basis e4Basis (wormholeBilin f g x).toBilinForm =
      Matrix.diagonal ![-f (x 1), (g (x 1))⁻¹, (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2] := by
  ext i j
  rw [LinearMap.toMatrix₂_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

theorem nondegenerate_wormholeBilin {f g : ℝ → ℝ} {x : E4}
    (hf : f (x 1) ≠ 0) (hg : g (x 1) ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    (wormholeBilin f g x).toBilinForm.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e4Basis]
  change (LinearMap.toMatrix₂ e4Basis e4Basis (wormholeBilin f g x).toBilinForm).det ≠ 0
  rw [wormholeBilin_toMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_four, hf, hg, hr, hsin]

theorem contDiffAt_smul_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : F) {c : E → ℝ} {x : E}
    (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun z : E ↦ c z • k) x := by
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight k
  exact L.contDiff.contDiffAt.comp x hc

theorem contDiffAt_add2_smul_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → F} {c0 c1 : E → ℝ} {x : E} (k0 k1 : F)
    (hw_eq : ∀ z, w z = c0 z • k0 + c1 z • k1)
    (h0 : ContDiffAt ℝ ∞ c0 x) (h1 : ContDiffAt ℝ ∞ c1 x) :
    ContDiffAt ℝ ∞ w x := by
  have : w = fun z ↦ c0 z • k0 + c1 z • k1 := funext hw_eq
  rw [this]
  exact (contDiffAt_smul_const k0 h0).add (contDiffAt_smul_const k1 h1)

theorem contDiffAt_add4_smul_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → F} {c0 c1 c2 c3 : E → ℝ} {x : E}
    (k0 k1 k2 k3 : F)
    (hw_eq : ∀ z, w z = c0 z • k0 + c1 z • k1 + c2 z • k2 + c3 z • k3)
    (h0 : ContDiffAt ℝ ∞ c0 x) (h1 : ContDiffAt ℝ ∞ c1 x)
    (h2 : ContDiffAt ℝ ∞ c2 x) (h3 : ContDiffAt ℝ ∞ c3 x) :
    ContDiffAt ℝ ∞ w x := by
  have : w = fun z ↦ c0 z • k0 + c1 z • k1 + c2 z • k2 + c3 z • k3 := funext hw_eq
  rw [this]
  exact (((contDiffAt_smul_const k0 h0).add (contDiffAt_smul_const k1 h1)).add
    (contDiffAt_smul_const k2 h2)).add (contDiffAt_smul_const k3 h3)

theorem contDiffAt_add_add2_smul_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w w0 : E → F} {c0 c1 : E → ℝ} {x : E}
    (k0 k1 : F) (hw_eq : ∀ z, w z = w0 z + (c0 z • k0 + c1 z • k1))
    (hw0 : ContDiffAt ℝ ∞ w0 x) (h0 : ContDiffAt ℝ ∞ c0 x) (h1 : ContDiffAt ℝ ∞ c1 x) :
    ContDiffAt ℝ ∞ w x := by
  have : w = fun z ↦ w0 z + (c0 z • k0 + c1 z • k1) := funext hw_eq
  rw [this]
  exact hw0.add (contDiffAt_add2_smul_const k0 k1 (fun _ ↦ rfl) h0 h1)

theorem contDiffAt_wormholeBilin {f g : ℝ → ℝ} {x : E4}
    (hf : ContDiffAt ℝ ∞ f (x 1)) (hg : ContDiffAt ℝ ∞ g (x 1)) (hg0 : g (x 1) ≠ 0) :
    ContDiffAt ℝ ∞ (wormholeBilin f g) x := by
  have h1 : ContDiffAt ℝ ∞ (fun z : E4 ↦ coordCLM 1 z) x := (coordCLM 1).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : E4 ↦ coordCLM 2 z) x := (coordCLM 2).contDiff.contDiffAt
  have hf_x : ContDiffAt ℝ ∞ f (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hf
  have hg_x : ContDiffAt ℝ ∞ g (coordCLM 1 x) := (coordCLM_apply 1 x).symm ▸ hg
  have hg0_x : g (coordCLM 1 x) ≠ 0 := (coordCLM_apply 1 x).symm ▸ hg0
  have hf' : ContDiffAt ℝ ∞ (fun z : E4 ↦ -f (coordCLM 1 z)) x := (hf_x.comp x h1).neg
  have hg' : ContDiffAt ℝ ∞ (fun z : E4 ↦ (g (coordCLM 1 z))⁻¹) x := (hg_x.comp x h1).inv hg0_x
  have hr2 : ContDiffAt ℝ ∞ (fun z : E4 ↦ (coordCLM 1 z) ^ 2) x := h1.pow 2
  have hs2 : ContDiffAt ℝ ∞ (fun z : E4 ↦ (coordCLM 1 z) ^ 2 * Real.sin (coordCLM 2 z) ^ 2) x :=
    hr2.mul ((Real.contDiff_sin.contDiffAt.comp x h2).pow 2)
  refine contDiffAt_add4_smul_const (coordBilin 0 0) (coordBilin 1 1)
    (coordBilin 2 2) (coordBilin 3 3) (fun z ↦ ?_) hf' hg' hr2 hs2
  simp only [wormholeBilin_def, coordCLM_apply]

/-- View a bilinear form field `E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ` on the tangent bundle of `E4`. -/
def e4TangentBilin (b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ) (y : E4) :
    TangentSpace I4 y →L[ℝ] TangentSpace I4 y →L[ℝ] ℝ :=
  b y

@[simp]
theorem e4TangentBilin_apply (b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ) (y : E4)
    (u v : TangentSpace I4 y) :
    e4TangentBilin b y u v = b y u v := by
  rfl

/-- Any smooth bilinear-form field `b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ` at `x : E4` defines a smooth
section of the tangent bilinear-form bundle around `x`. -/
theorem contMDiffAt_e4Bilin {b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} {x : E4}
    (hb : ContDiffAt ℝ ∞ b x) :
    ContMDiffAt I4 (I4.prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun y : E4 ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (E := fun z : E4 ↦ TangentSpace I4 z →L[ℝ] TangentSpace I4 z →L[ℝ] ℝ)
        y (e4TangentBilin b y)) x := by
  rw [contMDiffAt_section_iff]
  have heq : (fun y : E4 ↦ ((trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (fun z : E4 ↦ TangentSpace I4 z →L[ℝ] TangentSpace I4 z →L[ℝ] ℝ) x)
        ⟨y, e4TangentBilin b y⟩).2) = b := by
    funext y
    ext u v
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    have hsymm (w : E4) :
        (trivializationAt E4 (TangentSpace I4) x).symm y w = w := by
      rw [← (trivializationAt E4 (TangentSpace I4) x).symmL_apply (R := ℝ) (by simp) w,
        TangentBundle.symmL_model_space]
      rfl
    rw [hsymm u, hsymm v]
    rfl
  rw [heq]
  exact hb.contMDiffAt

/-- Regular coordinate condition on an open spacetime subset `U : Opens E4` for metric functions
`(f, g)`: radial coordinate nonzero, away from poles `sin θ ≠ 0`, and nonvanishing `f, g`. -/
def IsRegularMetricDomain (f g : ℝ → ℝ) (U : Opens E4) : Prop :=
  ∀ x ∈ U, x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0 ∧ f (x 1) ≠ 0 ∧ g (x 1) ≠ 0

theorem isRegularMetricDomain_iff (f g : ℝ → ℝ) (U : Opens E4) :
    IsRegularMetricDomain f g U ↔
      ∀ x ∈ U, x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0 ∧ f (x 1) ≠ 0 ∧ g (x 1) ≠ 0 :=
  Iff.rfl

/-- Smooth symmetric nondegenerate metric on an open spacetime domain `U : Opens E4` defined by
the static spherically symmetric line element `wormholeBilin f g`. -/
def wormholeMetric (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) :
    ContMDiffNondegenerateMetric (I := I4) (M := U) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (e4TangentBilin (wormholeBilin f g)) U, fun x ↦ by
      refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
      exact contMDiffAt_e4Bilin (contDiffAt_wormholeBilin (hf x.1 x.2) (hg x.1 x.2)
        ((isRegularMetricDomain_iff f g U).mp hreg x.1 x.2).2.2.2)⟩
  symm x := by
    constructor
    intro u v
    change restrictOpenTangentSpaceBilinear (e4TangentBilin (wormholeBilin f g)) U x u v =
      restrictOpenTangentSpaceBilinear (e4TangentBilin (wormholeBilin f g)) U x v u
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply,
      e4TangentBilin_apply, e4TangentBilin_apply]
    exact (isSymm_wormholeBilin f g x.1).eq _ _
  nondegenerate x := by
    have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
    have hnd := nondegenerate_wormholeBilin hr.2.2.1 hr.2.2.2 hr.1 hr.2.1
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hu' : ∀ w : E4,
          (wormholeBilin f g x.1).toBilinForm (tangentSpaceOpenEquiv (I := I4) x u) w = 0 := by
        intro w
        let w' : TangentSpace I4 x.1 := w
        have hw := hu ((tangentSpaceOpenEquiv (I := I4) x).symm w')
        change (restrictOpenTangentSpaceBilinear (e4TangentBilin (wormholeBilin f g)) U x u
          ((tangentSpaceOpenEquiv (I := I4) x).symm w')) = 0 at hw
        rw [restrictOpenTangentSpaceBilinear_apply, ContinuousLinearEquiv.apply_symm_apply,
          e4TangentBilin_apply] at hw
        exact hw
      have h0 : (tangentSpaceOpenEquiv (I := I4) x u : E4) = 0 :=
        hnd.1 (tangentSpaceOpenEquiv (I := I4) x u) hu'
      exact (tangentSpaceOpenEquiv (I := I4) x).injective
        (h0.trans (map_zero (tangentSpaceOpenEquiv (I := I4) x)).symm)
    · have hv' : ∀ w : E4,
          (wormholeBilin f g x.1).toBilinForm w (tangentSpaceOpenEquiv (I := I4) x v) = 0 := by
        intro w
        let w' : TangentSpace I4 x.1 := w
        have hw := hv ((tangentSpaceOpenEquiv (I := I4) x).symm w')
        change (restrictOpenTangentSpaceBilinear (e4TangentBilin (wormholeBilin f g)) U
          x ((tangentSpaceOpenEquiv (I := I4) x).symm w') v) = 0 at hw
        rw [restrictOpenTangentSpaceBilinear_apply, ContinuousLinearEquiv.apply_symm_apply,
          e4TangentBilin_apply] at hw
        exact hw
      have h0 : (tangentSpaceOpenEquiv (I := I4) x v : E4) = 0 :=
        hnd.2 (tangentSpaceOpenEquiv (I := I4) x v) hv'
      exact (tangentSpaceOpenEquiv (I := I4) x).injective
        (h0.trans (map_zero (tangentSpaceOpenEquiv (I := I4) x)).symm)

@[simp]
theorem wormholeMetric_apply (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (u v : TangentSpace I4 x) :
    wormholeMetric U f g hf hg hreg x u v =
      wormholeBilin f g x.1 (tangentSpaceOpenEquiv (I := I4) x u)
        (tangentSpaceOpenEquiv (I := I4) x v) := by
  change restrictOpenTangentSpaceBilinear (e4TangentBilin (wormholeBilin f g)) U x u v = _
  rw [restrictOpenTangentSpaceBilinear_apply, e4TangentBilin_apply]

/-- Whenever `f > 0` and `g > 0` on `U`, `wormholeMetric` is Lorentzian of signature `(3, 1)`
(`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_wormholeMetric (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U)
    (hpos : ∀ x ∈ U, 0 < f (x 1) ∧ 0 < g (x 1)) :
    IsLorentzianMetric 3 (wormholeMetric U f g hf hg hreg) := by
  rw [isLorentzianMetric_iff]
  intro x
  let G := wormholeMetric U f g hf hg hreg
  let B := (G x).toBilinForm
  have hnd : B.Nondegenerate := G.nondegenerate x
  have hsymm : B.IsSymm := G.symm x
  let b' : Fin 4 → TangentSpace I4 x.1 := fun i ↦ e4Basis i
  let e : Fin 4 → TangentSpace I4 x := fun i ↦
    (tangentSpaceOpenEquiv (I := I4) x).symm (b' i)
  have he (i j : Fin 4) :
      G x (e i) (e j) = wormholeBilin f g x.1 (e4Basis i) (e4Basis j) := by
    rw [wormholeMetric_apply]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hx := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hf_pos : 0 < f (x.1 1) := (hpos x.1 x.2).1
  have hg_pos : 0 < g (x.1 1) := (hpos x.1 x.2).2
  have hr_sq : 0 < (x.1 1) ^ 2 := sq_pos_of_ne_zero hx.1
  have hs_sq : 0 < Real.sin (x.1 2) ^ 2 := sq_pos_of_ne_zero hx.2.1
  have horth : B.iIsOrtho e := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    change G x (e i) (e j) = 0
    rw [he, wormholeBilin_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  have hneg : ∀ i : Fin 1, B (![e 0] i) (![e 0] i) < 0 := by
    intro i
    fin_cases i
    change G x (e 0) (e 0) < 0
    rw [he, wormholeBilin_apply]
    simpa using hf_pos
  have horth_neg : B.iIsOrtho (![e 0] : Fin 1 → TangentSpace I4 x) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    fin_cases i; fin_cases j; exact (hij rfl).elim
  have hle_neg : 1 ≤ sigNeg B.toQuadraticMap := by
    simpa using LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B horth_neg hneg
  let ePos : Fin 3 → TangentSpace I4 x := fun i ↦ e i.succ
  have horth_pos : B.iIsOrtho ePos := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    exact horth (Fin.succ_inj.ne.mpr hij)
  have hpos_sq : ∀ i : Fin 3, 0 < B (ePos i) (ePos i) := by
    intro i
    fin_cases i
    · change 0 < G x (e 1) (e 1)
      rw [he, wormholeBilin_apply]
      simpa using inv_pos.mpr hg_pos
    · change 0 < G x (e 2) (e 2)
      rw [he, wormholeBilin_apply]
      simpa using hr_sq
    · change 0 < G x (e 3) (e 3)
      rw [he, wormholeBilin_apply]
      simpa using mul_pos hr_sq hs_sq
  have hle_pos : 3 ≤ sigPos B.toQuadraticMap := by
    simpa using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B horth_pos hpos_sq
  have hsum : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = 4 := by
    have hs := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
      (hnd.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hsymm))
    have hrank : Module.finrank ℝ (TangentSpace I4 x) = 4 := finrank_euclideanSpace_fin
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos B.toQuadraticMap = 3; omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]; change sigNeg B.toQuadraticMap = 1; omega

/-- Standard traversable, asymptotically flat wormhole conditions (`\label{sec-2}`,
`main.tex:86–94`):
1. Redshift coupling and no-horizon: `f r = exp (2 Φ r)` and `f r ≠ 0` on `[r₀, ∞)`, with `Φ`
   continuous on `[r₀, ∞)` (ruling out horizon singularities masked by `Real.log 0`).
2. Throat at `r₀ > 0`: `b r₀ = r₀` and `b r / r ≤ 1` for all `r ≥ r₀`.
3. Asymptotic flatness as `r → ∞`: `Φ r → 0` and `b r / r → 0` at `atTop` (using the physical
   `r → ∞` limit in place of `main.tex:93`'s `r → 0` misprint). -/
structure IsWormholeSpacetime (r₀ : ℝ) (f Φ b : ℝ → ℝ) : Prop where
  throat_pos : 0 < r₀
  redshift_eq : ∀ r ≥ r₀, f r = Real.exp (2 * Φ r)
  no_horizon : ∀ r ≥ r₀, f r ≠ 0
  continuous_redshift : ContinuousOn Φ (Set.Ici r₀)
  throat_eq : b r₀ = r₀
  shape_bound : ∀ r ≥ r₀, b r / r ≤ 1
  asymp_redshift : Tendsto Φ atTop (𝓝 0)
  asymp_shape : Tendsto (fun r ↦ b r / r) atTop (𝓝 0)

/-! ### 2. Intrinsic Curvature Jet Bridge on `Opens E4` -/

lemma opens_extChartAt_apply (U : Opens E4) (x y : U) :
    extChartAt I4 x y = (y : E4) := by
  simp [extChartAt, Opens.chartAt_eq]

private lemma opens_extChartAt_symm_mem_eventuallyEq (U : Opens E4) (x : U) :
    ∀ᶠ z in 𝓝 (x : E4), z ∈ (extChartAt I4 x).target ∧
      ((extChartAt I4 x).symm z : E4) = z := by
  have hmem : (extChartAt I4 x).target ∈ 𝓝 (extChartAt I4 x x) := by
    have hxint : extChartAt I4 x x ∈ interior (range I4) := by simp
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hxint)]
    exact extChartAt_target_mem_nhdsWithin' (mem_extChartAt_source x)
  rw [opens_extChartAt_apply] at hmem
  filter_upwards [hmem] with z hz
  refine ⟨hz, ?_⟩
  have hL : extChartAt I4 x ((extChartAt I4 x).symm z) = z := (extChartAt I4 x).right_inv hz
  simpa only [opens_extChartAt_apply] using hL

/-- On any `U : Opens E4`, the chart metric of a restricted smooth bilinear field `B` agrees on a
neighborhood of `x.1` with `B`. -/
theorem opens_e4_chartMetric_eventuallyEq
    (U : Opens E4) (B : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U))
    (hg : ∀ (y : U) (u v : TangentSpace I4 y),
      g y u v = B (y : E4) (tangentSpaceOpenEquiv (I := I4) y u)
        (tangentSpaceOpenEquiv (I := I4) y v))
    (x : U) :
    g.chartMetric x =ᶠ[𝓝 (x : E4)] B := by
  have hsymm_eq : (extChartAt I4 x).symm (x : E4) = x := by
    rw [← opens_extChartAt_apply U x x, (extChartAt I4 x).left_inv (mem_extChartAt_source x)]
  have hsymm_tend : Tendsto (extChartAt I4 x).symm (𝓝 (x : E4)) (𝓝 x) := by
    have h1 : ContinuousAt ((extChartAt I4 x).symm : E4 → U) (x : E4) := by
      have h0 := continuousAt_extChartAt_symm (I := I4) x
      rwa [opens_extChartAt_apply] at h0
    simpa only [ContinuousAt, hsymm_eq] using h1
  have h1 : ∀ᶠ z in 𝓝 (x : E4),
      ∀ u : E4, tangentSpaceOpenEquiv (I := I4) ((extChartAt I4 x).symm z)
        ((trivializationAt E4 (TangentSpace I4 : U → Type _) x).symmL ℝ
          ((extChartAt I4 x).symm z) u) =
        (trivializationAt E4 (TangentSpace I4 : E4 → Type _) (x : E4)).symmL ℝ
          ((extChartAt I4 x).symm z : E4) u :=
    hsymm_tend.eventually (eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq x)
  filter_upwards [opens_extChartAt_symm_mem_eventuallyEq U x, h1] with z ⟨hz_tgt, hz_val⟩ hz_triv
  ext u v
  rw [g.chartMetric_apply hz_tgt]
  have hbase : (extChartAt I4 x).symm z ∈
      (trivializationAt E4 (TangentSpace I4 : U → Type _) x).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I4 x).map_target hz_tgt
  rw [← (trivializationAt E4 (TangentSpace I4 : U → Type _) x).symmL_apply (R := ℝ) hbase u,
    ← (trivializationAt E4 (TangentSpace I4 : U → Type _) x).symmL_apply (R := ℝ) hbase v,
    hg, hz_triv u, hz_triv v, hz_val]
  simp only [TangentBundle.symmL_model_space]
  rfl

/-- Intrinsic Levi-Civita Ricci tensor of a smooth nondegenerate metric `g` on `U : Opens E4`. -/
def leviCivitaRicci {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    TangentSpace I4 x →ₗ[ℝ] TangentSpace I4 x →ₗ[ℝ] ℝ :=
  @CovariantDerivative.ricciTensor E4 _ _ _ E4 _ I4 U _ _ _ _
    g.leviCivitaConnection
    (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x

lemma leviCivitaRicci_def {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    leviCivitaRicci g x =
      @CovariantDerivative.ricciTensor E4 _ _ _ E4 _ I4 U _ _ _ _
        g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x := by
  rfl

/-- Intrinsic Levi-Civita scalar curvature of `g` on `U : Opens E4`. -/
def metricScalarCurvature {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) : ℝ :=
  @ContMDiffNondegenerateMetric.scalarCurvature E4 _ _ _ E4 _ I4 U _ _ _ _ g
    g.leviCivitaConnection
    (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x

lemma metricScalarCurvature_def {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    metricScalarCurvature g x =
      @ContMDiffNondegenerateMetric.scalarCurvature E4 _ _ _ E4 _ I4 U _ _ _ _ g
        g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x := by
  rfl

/-- Intrinsic Einstein tensor `G = Ric - (1/2) R g` on `U : Opens E4`. -/
def einsteinTensor {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    TangentSpace I4 x →ₗ[ℝ] TangentSpace I4 x →ₗ[ℝ] ℝ :=
  leviCivitaRicci g x - ((2 : ℝ)⁻¹ * metricScalarCurvature g x) • (g x).toBilinForm

lemma einsteinTensor_def {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    einsteinTensor g x =
      leviCivitaRicci g x - ((2 : ℝ)⁻¹ * metricScalarCurvature g x) • (g x).toBilinForm := by
  rfl

@[simp]
theorem einsteinTensor_apply {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U)
    (u v : TangentSpace I4 x) :
    einsteinTensor g x u v =
      leviCivitaRicci g x u v - (2 : ℝ)⁻¹ * metricScalarCurvature g x * g x u v := by
  rw [einsteinTensor_def]
  simp [smul_eq_mul, mul_assoc]

/-- Intrinsic mixed Einstein operator `G^μ_ν` on `T_x U`, raising the first index of
`einsteinTensor g x` via `g`. -/
def einsteinOp {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    TangentSpace I4 x →ₗ[ℝ] TangentSpace I4 x :=
  (g x).toBilinForm.metricOp (g.nondegenerate x) (einsteinTensor g x)

lemma einsteinOp_def {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) :
    einsteinOp g x = (g x).toBilinForm.metricOp (g.nondegenerate x) (einsteinTensor g x) := by
  rfl

@[simp]
theorem apply_einsteinOp_apply {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U)
    (u v : TangentSpace I4 x) :
    g x (einsteinOp g x u) v = einsteinTensor g x u v := by
  rw [einsteinOp_def]
  exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
    (einsteinTensor g x) u v

/-- Frame-component formula identifying `leviCivitaRicci g x` in the chart frame at `x` with
contraction of `TauCeti.Manifold.riemannOfJet` of the ambient bilinear field `B`. -/
theorem opens_e4_ricciTensor_eq_sum_riemannOfJet
    (U : Opens E4) (B : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U))
    (hg : ∀ (y : U) (u v : TangentSpace I4 y),
      g y u v = B (y : E4) (tangentSpaceOpenEquiv (I := I4) y u)
        (tangentSpaceOpenEquiv (I := I4) y v))
    (b : Basis (Fin 4) ℝ E4) (x : U) (j k : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B_tan := e.basisAt b (mem_baseSet_trivializationAt E4 _ x)
    leviCivitaRicci g x (B_tan j) (B_tan k) =
      ∑ i, riemannOfJet
        (LinearMap.toMatrix₂ b b (B (x : E4)).toBilinForm)
        (fun q u v ↦ fderiv ℝ (fun z ↦ B z (b u) (b v)) (x : E4) (b q))
        (fun r q u v ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ B z' (b u) (b v)) z (b q))
          (x : E4) (b r))
        i j k i := by
  intro e B_tan
  let cov := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have : ContMDiffCovariantDerivative cov ∞ := hlc.contMDiffCovariantDerivative le_rfl
  have : ContMDiffCovariantDerivative cov (1 : ℕ∞) := hlc.contMDiffCovariantDerivative (by simp)
  have : ContMDiffCovariantDerivativeOn E4 (1 : ℕ∞) cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen cov e.open_baseSet
  have hx_src : x ∈ (extChartAt I4 x).source := mem_extChartAt_source x
  have hx_base : x ∈ e.baseSet := mem_baseSet_trivializationAt E4 _ x
  have hx_int : extChartAt I4 x x ∈ interior (range I4) := by simp
  have hB (a : Fin 4) : B_tan a = e.localFrame b a x :=
    (e.localFrame_apply_of_mem_baseSet b hx_base).symm
  have hframe (a : Fin 4) : ContMDiffOn I4 I4.tangent ∞
      (fun y : U ↦ TotalSpace.mk' E4 y (e.localFrame b a y)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  change cov.ricciTensor x (B_tan j) (B_tan k) = _
  rw [cov.ricciTensor_eq_sum x B_tan]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB i, hB j, hB k,
    CovariantDerivative.curvatureTensor_apply_of_contMDiffOn cov x e.open_baseSet hx_base
      (hframe i) (hframe j) (hframe k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I4) b hx_base,
    hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hx_src hx_int]
  have hev := opens_e4_chartMetric_eventuallyEq U B g hg x
  have hev_eq : g.chartMetric x (extChartAt I4 x x) = B (x : E4) := by
    rw [opens_extChartAt_apply]; exact hev.self_of_nhds
  have hev_d1 (u v : Fin 4) :
      (fun z ↦ g.chartMetric x z (b u) (b v)) =ᶠ[𝓝 (x : E4)] (fun z ↦ B z (b u) (b v)) :=
    hev.mono fun z hz ↦ by simp only [hz]
  have hev_d2 (q u v : Fin 4) :
      (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x z' (b u) (b v)) z (b q)) =ᶠ[𝓝 (x : E4)]
        (fun z ↦ fderiv ℝ (fun z' ↦ B z' (b u) (b v)) z (b q)) := by
    filter_upwards [(hev_d1 u v).eventually_nhds] with z hz
    rw [Filter.EventuallyEq.fderiv_eq hz]
  rw [hev_eq]
  congr 1 <;> ext
  · rw [opens_extChartAt_apply, Filter.EventuallyEq.fderiv_eq (hev_d1 _ _)]
  · rw [opens_extChartAt_apply, Filter.EventuallyEq.fderiv_eq (hev_d2 _ _ _)]

/-- Basis vector `basisAt e4Basis` at `x : U` equals `e4Basis j` as a model vector under
`tangentSpaceOpenEquiv`. -/
theorem tangentSpaceOpenEquiv_basisAt_e4Basis (U : Opens E4) (x : U) (j : Fin 4) :
    tangentSpaceOpenEquiv (I := I4) x
        ((trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
          (mem_baseSet_trivializationAt E4 _ x) j) = e4Basis j := by
  let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E4 _ x
  rw [← e.localFrame_apply_of_mem_baseSet e4Basis hx,
    localFrame_trivializationAt_self e4Basis x j]
  exact tangentSpaceOpenEquiv_apply x (e4Basis j)

lemma fderiv_comp_coordCLM {h : ℝ → ℝ} {h' : ℝ} {k : Fin 4} {x : E4}
    (hh : HasDerivAt h h' (x k)) (q : Fin 4) :
    fderiv ℝ (fun z : E4 ↦ h (z k)) x (e4Basis q) = if q = k then h' else 0 := by
  have hfd : HasFDerivAt (fun z : E4 ↦ h (z k))
      ((ContinuousLinearMap.toSpanSingleton ℝ h').comp (coordCLM k)) x :=
    hh.hasFDerivAt.comp x (coordCLM k).hasFDerivAt
  rw [hfd.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, eq_comm]

end Papers.arxiv_2605_03025
