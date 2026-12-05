module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bosquez, Erick Pastén, Mauricio
   Cataldo, Norman Cruz, "On the geometrical and dynamical distinction between Unimodular and
   General Relativistic wormholes", arXiv:2607.19657 (v2), https://arxiv.org/abs/2607.19657.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2607_19657.WormholeParameters
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Static Spherically Symmetric 4D Wormhole Spacetime, Curvature, and Trace-Free Field Equations

This module formalizes the 4-dimensional static spherically symmetric spacetime geometry and the
trace-free unimodular gravity (UG) field equations of Sections 2 and 3 of `arXiv:2607.19657v2`:

1. **Open-chart bilinear bundle helpers** on `Opens (EuclideanSpace ℝ (Fin d))` and diagonal
   bilinear forms on `E₄ := EuclideanSpace ℝ (Fin 4)` with coordinates `(0=t, 1=r, 2=θ, 3=φ)`.
2. **General static spherically symmetric spacetime** `staticSphericalMetric U f hU hf` with
   signature `(1, 3)` (`+,-,-,-`) and negated Lorentzian metric `negStaticSphericalMetric`
   satisfying `IsLorentzianMetric 3`.
3. **Smooth pseudo-orthonormal tetrad** `(E₀, E₁, E₂, E₃)`, Lie brackets `[Eᵢ, Eⱼ]`, Koszul
   Levi-Civita covariant derivatives `∇_{Eᵢ} Eⱼ`, and Killing fields `∂_t` and `∂_φ`.
4. **Curvature tensor** `R(Eₐ, E_b) E_c`, Ricci tensor `Ric`, scalar curvature `R`, and Einstein
   tensor `G = Ric - (1/2) R g` for general `f(r)` and shape function `b(r) = r(1 - f(r))`.
5. **Anisotropic fluid stress-energy tensor** `anisotropicFluidStressEnergy`, `wormholeChart r₀`,
   `wormholeMetric`, explicit barotropic curvature formulas, and the trace-free UG field equation
   `wormholeMetric_traceFreeEinstein`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2607_19657

/-! ### 1. Open-Chart Bilinear Helpers and Coordinate Calculus -/

/-- Four-dimensional Euclidean coordinate space with `(0 = t, 1 = r, 2 = θ, 3 = φ)`. -/
abbrev E₄ := EuclideanSpace ℝ (Fin 4)

section OpenChartBilin

variable {d : ℕ}

/-- Restrict an ambient field of continuous bilinear forms on `EuclideanSpace ℝ (Fin d)` to an
open subset `U`. -/
def openChartBilin (U : Opens (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x →L[ℝ] ℝ :=
  let b' : Π y : EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ] ℝ := fun y ↦ b y
  restrictOpenTangentSpaceBilinear b' U x

@[simp]
theorem openChartBilin_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    openChartBilin U b x v w = b x.1 v w := by
  let b' : Π y : EuclideanSpace ℝ (Fin d),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y →L[ℝ] ℝ := fun y ↦ b y
  have h := restrictOpenTangentSpaceBilinear_apply b' U x v w
  rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply] at h
  exact h

theorem contMDiffAt_openChartBilin {U : Opens (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {n : ℕ∞ω} {x : U} (hb : ContDiffAt ℝ n b x.1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      n
      (fun y : U ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          y (openChartBilin U b y))
      x := by
  let E := EuclideanSpace ℝ (Fin d)
  let b' : Π y : E, TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
    fun y ↦ b y
  change ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (restrictOpenTangentSpaceBilinear b' U y)) x
  refine contMDiffAt_restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E)) (b := b') (U := U) (x := x) ?_
  rw [contMDiffAt_section_iff (x₀ := x.1)]
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n b x.1 :=
    contMDiffAt_iff_contDiffAt.mpr hb
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  have hsymm (u : E) : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1).symm y u = u := by
    have h := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1).symm_apply_apply_mk
      (by simp : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1).baseSet)
      (u : TangentSpace 𝓘(ℝ, E) y)
    rwa [trivializationAt_model_space_apply] at h
  rw [hsymm v, hsymm w]
  rfl

theorem contMDiff_openChartBilin {U : Opens (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {n : ℕ∞ω} (hb : ∀ x ∈ U, ContDiffAt ℝ n b x) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      n
      (fun y : U ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          y (openChartBilin U b y)) :=
  fun x ↦ contMDiffAt_openChartBilin (hb x.1 x.2)

end OpenChartBilin

/-- Standard orthonormal coordinate basis vector `i` of `E₄`. -/
abbrev basis4 (i : Fin 4) : E₄ := EuclideanSpace.basisFun (Fin 4) ℝ i

/-- Canonical continuous linear equivalence `TangentSpace 𝓘(ℝ, E₄) x ≃L[ℝ] E₄` for `x : U`. -/
abbrev ts4Equiv {U : Opens E₄} (x : U) : TangentSpace 𝓘(ℝ, E₄) x ≃L[ℝ] E₄ :=
  tangentSpaceCastModel 𝓘(ℝ, E₄) x

theorem ts4Equiv_symm_apply {U : Opens E₄} (x : U) (v : E₄) :
    (ts4Equiv x).symm v = v := by
  rfl

theorem basis4_apply (i j : Fin 4) : basis4 i j = if i = j then 1 else 0 := by
  simp only [basis4, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

/-- Pointwise diagonal continuous bilinear form `∑ i, cᵢ(y) uᵢ vᵢ` on `E₄`. -/
def diagBilin4 (c₀ c₁ c₂ c₃ : E₄ → ℝ) (y : E₄) : E₄ →L[ℝ] E₄ →L[ℝ] ℝ :=
  let p (i : Fin 4) : E₄ →L[ℝ] ℝ := EuclideanSpace.proj i
  c₀ y • (p 0).smulRight (p 0) + c₁ y • (p 1).smulRight (p 1) +
    c₂ y • (p 2).smulRight (p 2) + c₃ y • (p 3).smulRight (p 3)

theorem diagBilin4_def (c₀ c₁ c₂ c₃ : E₄ → ℝ) (y : E₄) :
    diagBilin4 c₀ c₁ c₂ c₃ y =
      c₀ y • (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj 0) +
        c₁ y • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj 1) +
        c₂ y • (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.proj 2) +
        c₃ y • (EuclideanSpace.proj (𝕜 := ℝ) 3).smulRight (EuclideanSpace.proj 3) := by rfl

@[simp]
theorem diagBilin4_apply (c₀ c₁ c₂ c₃ : E₄ → ℝ) (y u v : E₄) :
    diagBilin4 c₀ c₁ c₂ c₃ y u v =
      c₀ y * (u 0 * v 0) + c₁ y * (u 1 * v 1) +
        c₂ y * (u 2 * v 2) + c₃ y * (u 3 * v 3) := by
  simp only [diagBilin4_def, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, EuclideanSpace.coe_proj]

private theorem openChartBilin_diagBilin4_apply {U : Opens E₄} (c₀ c₁ c₂ c₃ : E₄ → ℝ)
    (x : U) (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃) x u v =
      c₀ x.1 * (ts4Equiv x u 0 * ts4Equiv x v 0) +
        c₁ x.1 * (ts4Equiv x u 1 * ts4Equiv x v 1) +
        c₂ x.1 * (ts4Equiv x u 2 * ts4Equiv x v 2) +
        c₃ x.1 * (ts4Equiv x u 3 * ts4Equiv x v 3) := by
  rw [openChartBilin_apply]
  exact diagBilin4_apply c₀ c₁ c₂ c₃ x.1 (ts4Equiv x u) (ts4Equiv x v)

theorem contDiffAt_diagBilin4 {c₀ c₁ c₂ c₃ : E₄ → ℝ} {n : ℕ∞ω} {y : E₄}
    (h₀ : ContDiffAt ℝ n c₀ y) (h₁ : ContDiffAt ℝ n c₁ y)
    (h₂ : ContDiffAt ℝ n c₂ y) (h₃ : ContDiffAt ℝ n c₃ y) :
    ContDiffAt ℝ n (diagBilin4 c₀ c₁ c₂ c₃) y := by
  have hb (i : Fin 4) {c : E₄ → ℝ} (hc : ContDiffAt ℝ n c y) :
      ContDiffAt ℝ n
        (fun z ↦ c z •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i))) y := by
    let L : E₄ →L[ℝ] E₄ →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hlin : IsBoundedLinearMap ℝ (fun t : ℝ ↦ t • L) :=
      { map_add := fun a b ↦ add_smul a b L
        map_smul := fun a b ↦ mul_smul a b L
        bound := ⟨‖L‖ + 1, by positivity, fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)⟩ }
    exact hlin.contDiff.contDiffAt.comp y hc
  exact (((hb 0 h₀).add (hb 1 h₁)).add (hb 2 h₂)).add (hb 3 h₃)

private theorem contDiffAt_coord (i : Fin 4) {φ : ℝ → ℝ} {n : ℕ∞ω} {y : E₄}
    (h : ContDiffAt ℝ n φ (y i)) :
    ContDiffAt ℝ n (fun z : E₄ ↦ φ (z i)) y :=
  h.comp y (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

private def mkDiagOpenChartMetric (U : Opens E₄) (c₀ c₁ c₂ c₃ : E₄ → ℝ)
    (hc : ∀ x ∈ U, ContDiffAt ℝ ∞ c₀ x ∧ ContDiffAt ℝ ∞ c₁ x ∧
      ContDiffAt ℝ ∞ c₂ x ∧ ContDiffAt ℝ ∞ c₃ x)
    (hne : ∀ x ∈ U, c₀ x ≠ 0 ∧ c₁ x ≠ 0 ∧ c₂ x ≠ 0 ∧ c₃ x ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E₄)) (M := U) where
  toContMDiffSection :=
    ⟨openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃), contMDiff_openChartBilin fun x hx ↦
      let ⟨h0, h1, h2, h3⟩ := hc x hx
      contDiffAt_diagBilin4 h0 h1 h2 h3⟩
  symm x := ⟨fun u v ↦ by
    change openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃) x u v =
      openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃) x v u
    rw [openChartBilin_diagBilin4_apply, openChartBilin_diagBilin4_apply]
    ring⟩
  nondegenerate x := by
    obtain ⟨h0, h1, h2, h3⟩ := hne x.1 x.2
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, E₄) x,
        (∀ v : TangentSpace 𝓘(ℝ, E₄) x,
          openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃) x u v = 0) → u = 0 := by
      intro u hu
      have hi (i : Fin 4) : ts4Equiv x u i = 0 := by
        have h := hu ((ts4Equiv x).symm (basis4 i))
        rw [openChartBilin_diagBilin4_apply, ContinuousLinearEquiv.apply_symm_apply] at h
        fin_cases i <;> simp at h
        · exact h.resolve_left h0
        · exact h.resolve_left h1
        · exact h.resolve_left h2
        · exact h.resolve_left h3
      exact (ts4Equiv x).injective (by rw [map_zero]; exact PiLp.ext hi)
    refine ⟨fun u hu ↦ hsep u hu, fun v hv ↦ hsep v fun u ↦ ?_⟩
    have h := hv u
    change openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃) x u v = 0 at h
    change openChartBilin U (diagBilin4 c₀ c₁ c₂ c₃) x v u = 0
    rw [openChartBilin_diagBilin4_apply] at h ⊢
    linear_combination h

/-- Negate a smooth symmetric nondegenerate metric fibrewise (`(-g)(u, v) = -g(u, v)`). -/
def negNondegenerateMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := -g.toContMDiffSection
  symm x := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      neg_apply, neg_inj]
    exact g.apply_comm x u v⟩
  nondegenerate x := by
    constructor
    · intro u hu
      exact (g.nondegenerate x).1 u fun v ↦ by
        have h := hu v
        simp only [ContinuousLinearMap.toBilinForm_apply, ContMDiffSection.coe_neg,
          Pi.neg_apply, neg_apply, neg_eq_zero] at h
        exact h
    · intro v hv
      exact (g.nondegenerate x).2 v fun u ↦ by
        have h := hv u
        simp only [ContinuousLinearMap.toBilinForm_apply, ContMDiffSection.coe_neg,
          Pi.neg_apply, neg_apply, neg_eq_zero] at h
        exact h

theorem negNondegenerateMetric_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (negNondegenerateMetric g).toContMDiffSection = -g.toContMDiffSection := by rfl

@[simp]
theorem negNondegenerateMetric_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    negNondegenerateMetric g x u v = -(g x u v) := by rfl

theorem negNondegenerateMetric_signature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (negNondegenerateMetric g).signature x = ((g.signature x).2, (g.signature x).1) := by
  have hQ : (negNondegenerateMetric g x).toBilinForm.toQuadraticMap =
      -(g x).toBilinForm.toQuadraticMap := by
    ext v
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      neg_apply, negNondegenerateMetric_apply]
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, ContMDiffNondegenerateMetric.signature_snd,
      hQ, sigPos_neg]
  · rw [ContMDiffNondegenerateMetric.signature_snd, ContMDiffNondegenerateMetric.signature_fst,
      hQ, sigNeg_neg]

/-! ### 2. General Static Spherically Symmetric Spacetime -/

/-- General static spherically symmetric spacetime metric
`ds² = dt² - dr² / f(r) - r² (dθ² + sin²θ dφ²)` of signature `(1, 3)` (`+,-,-,-`) on an
open chart `U ⊆ E₄`. -/
def staticSphericalMetric (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E₄)) (M := U) :=
  mkDiagOpenChartMetric U
    (fun _ ↦ 1)
    (fun y ↦ -(1 / f (y 1)))
    (fun y ↦ -(y 1) ^ 2)
    (fun y ↦ -(y 1) ^ 2 * (Real.sin (y 2)) ^ 2)
    (fun x hx ↦ by
      obtain ⟨_, _, hfpos⟩ := hU x hx
      have hfx : ContDiffAt ℝ ∞ (fun y : E₄ ↦ f (y 1)) x := contDiffAt_coord 1 (hf x hx)
      have hx1 : ContDiffAt ℝ ∞ (fun y : E₄ ↦ y 1) x :=
        (EuclideanSpace.proj (1 : Fin 4) : E₄ →L[ℝ] ℝ).contDiff.contDiffAt
      have hsin : ContDiffAt ℝ ∞ (fun y : E₄ ↦ Real.sin (y 2)) x :=
        contDiffAt_coord 2 Real.contDiff_sin.contDiffAt
      refine ⟨contDiffAt_const, ?_, ?_, ?_⟩
      · simpa only [Function.comp_def, one_div] using
          contDiff_neg.contDiffAt.comp x ((contDiffAt_inv ℝ hfpos.ne').comp x hfx)
      · simpa only [Function.comp_def] using contDiff_neg.contDiffAt.comp x (hx1.pow 2)
      · exact (contDiff_neg.contDiffAt.comp x (hx1.pow 2)).mul (hsin.pow 2))
    (fun x hx ↦ by
      obtain ⟨hr, hth, hfpos⟩ := hU x hx
      have hsin : 0 < Real.sin (x 2) := Real.sin_pos_of_mem_Ioo hth
      refine ⟨one_ne_zero, ?_, ?_, ?_⟩
      · exact neg_ne_zero.mpr (one_div_ne_zero hfpos.ne')
      · exact neg_ne_zero.mpr (pow_ne_zero 2 hr.ne')
      · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hr.ne')) (pow_ne_zero 2 hsin.ne'))

@[simp]
theorem staticSphericalMetric_apply (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (x : U) (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    staticSphericalMetric U f hU hf x u v =
      ts4Equiv x u 0 * ts4Equiv x v 0 -
        (1 / f (x.1 1)) * ts4Equiv x u 1 * ts4Equiv x v 1 -
        (x.1 1) ^ 2 * ts4Equiv x u 2 * ts4Equiv x v 2 -
        (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 * ts4Equiv x u 3 * ts4Equiv x v 3 := by
  change openChartBilin U
    (diagBilin4 (fun _ ↦ 1) (fun y ↦ -(1 / f (y 1))) (fun y ↦ -(y 1) ^ 2)
      (fun y ↦ -(y 1) ^ 2 * (Real.sin (y 2)) ^ 2)) x u v = _
  rw [openChartBilin_diagBilin4_apply]
  ring

/-- Negated static spherically symmetric metric `-g` of Lorentzian signature `(3, 1)`
(`-,+,+,+`). -/
def negStaticSphericalMetric (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E₄)) (M := U) :=
  negNondegenerateMetric (staticSphericalMetric U f hU hf)

@[simp]
theorem negStaticSphericalMetric_apply (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (x : U) (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    negStaticSphericalMetric U f hU hf x u v =
      -(staticSphericalMetric U f hU hf x u v) := by rfl

/-! ### 3. Pseudo-Orthonormal Tetrad Frame, Basis, and Signature -/

/-- Ambient Euclidean tetrad vector fields `(E₀, E₁, E₂, E₃)` with
`E₀ = ∂_t`, `E₁ = √(f r) ∂_r`, `E₂ = (1/r) ∂_θ`, `E₃ = (1/(r sin θ)) ∂_φ`. -/
def tetradVec (f : ℝ → ℝ) (i : Fin 4) (x : E₄) : E₄ :=
  match i with
  | 0 => basis4 0
  | 1 => Real.sqrt (f (x 1)) • basis4 1
  | 2 => (1 / x 1) • basis4 2
  | 3 => (1 / (x 1 * Real.sin (x 2))) • basis4 3

@[simp] theorem tetradVec_zero (f : ℝ → ℝ) (x : E₄) : tetradVec f 0 x = basis4 0 := by rfl
@[simp] theorem tetradVec_one (f : ℝ → ℝ) (x : E₄) :
    tetradVec f 1 x = Real.sqrt (f (x 1)) • basis4 1 := by rfl
@[simp] theorem tetradVec_two (f : ℝ → ℝ) (x : E₄) :
    tetradVec f 2 x = (1 / x 1) • basis4 2 := by rfl
@[simp] theorem tetradVec_three (f : ℝ → ℝ) (x : E₄) :
    tetradVec f 3 x = (1 / (x 1 * Real.sin (x 2))) • basis4 3 := by rfl

/-- Smooth pseudo-orthonormal tetrad frame on `U`. -/
def tetradFrame (U : Opens E₄) (f : ℝ → ℝ) (i : Fin 4) :
    Π x : U, TangentSpace 𝓘(ℝ, E₄) x :=
  openChartVecField U (tetradVec f i)

@[simp]
theorem tetradFrame_apply (U : Opens E₄) (f : ℝ → ℝ) (i : Fin 4) (x : U) :
    tetradFrame U f i x = tetradVec f i x.1 :=
  openChartVecField_apply U (tetradVec f i) x

theorem ts4Equiv_tetradFrame (U : Opens E₄) (f : ℝ → ℝ) (i : Fin 4) (x : U) :
    ts4Equiv x (tetradFrame U f i x) = tetradVec f i x.1 := by
  rw [tetradFrame_apply]
  rfl

theorem contMDiff_tetradFrame (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (i : Fin 4) :
    ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄).tangent ∞ (T% (tetradFrame U f i)) := by
  refine contMDiff_openChartVecField fun x hx ↦ ?_
  obtain ⟨hr, hth, hfpos⟩ := hU x hx
  have hx1 : ContDiffAt ℝ ∞ (fun y : E₄ ↦ y 1) x :=
    (EuclideanSpace.proj (1 : Fin 4) : E₄ →L[ℝ] ℝ).contDiff.contDiffAt
  have hsin : ContDiffAt ℝ ∞ (fun y : E₄ ↦ Real.sin (y 2)) x :=
    contDiffAt_coord 2 Real.contDiff_sin.contDiffAt
  fin_cases i
  · exact contDiffAt_const
  · have hsq : ContDiffAt ℝ ∞ (fun y : E₄ ↦ Real.sqrt (f (y 1))) x :=
      (Real.contDiffAt_sqrt hfpos.ne').comp x (contDiffAt_coord 1 (hf x hx))
    exact hsq.smul contDiffAt_const
  · have hinv : ContDiffAt ℝ ∞ (fun y : E₄ ↦ 1 / y 1) x := by
      simpa only [Function.comp_def, one_div] using (contDiffAt_inv ℝ hr.ne').comp x hx1
    exact hinv.smul contDiffAt_const
  · have hprod : ContDiffAt ℝ ∞ (fun y : E₄ ↦ y 1 * Real.sin (y 2)) x := hx1.mul hsin
    have hne : x 1 * Real.sin (x 2) ≠ 0 :=
      mul_ne_zero hr.ne' (Real.sin_pos_of_mem_Ioo hth).ne'
    have hinv : ContDiffAt ℝ ∞ (fun y : E₄ ↦ 1 / (y 1 * Real.sin (y 2))) x := by
      simpa only [Function.comp_def, one_div] using (contDiffAt_inv ℝ hne).comp x hprod
    exact hinv.smul contDiffAt_const

/-- Signature weights `ε = (1, -1, -1, -1)` for `staticSphericalMetric`. -/
def tetradEps : Fin 4 → ℝ := ![1, -1, -1, -1]

@[simp] theorem tetradEps_zero : tetradEps 0 = 1 := by rfl
@[simp] theorem tetradEps_one : tetradEps 1 = -1 := by rfl
@[simp] theorem tetradEps_two : tetradEps 2 = -1 := by rfl
@[simp] theorem tetradEps_three : tetradEps 3 = -1 := by rfl

theorem tetradEps_sq (i : Fin 4) : tetradEps i ^ 2 = 1 := by
  fin_cases i <;> norm_num

theorem staticSphericalMetric_tetradFrame (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (x : U) (i j : Fin 4) :
    staticSphericalMetric U f hU hf x (tetradFrame U f i x) (tetradFrame U f j x) =
      if i = j then tetradEps i else 0 := by
  obtain ⟨hr, hth, hfpos⟩ := hU x.1 x.2
  have hsin : Real.sin (x.1 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo hth).ne'
  have hsq : Real.sqrt (f (x.1 1)) * Real.sqrt (f (x.1 1)) = f (x.1 1) :=
    Real.mul_self_sqrt hfpos.le
  have h11 : (f (x.1 1))⁻¹ * Real.sqrt (f (x.1 1)) * Real.sqrt (f (x.1 1)) = 1 := by
    rw [mul_assoc, hsq, inv_mul_cancel₀ hfpos.ne']
  have h22 : x.1 1 ^ 2 * (x.1 1)⁻¹ * (x.1 1)⁻¹ = 1 := by field_simp [hr.ne']
  have h33 : x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * ((Real.sin (x.1 2))⁻¹ * (x.1 1)⁻¹) *
      ((Real.sin (x.1 2))⁻¹ * (x.1 1)⁻¹) = 1 := by
    field_simp [hr.ne', hsin]
  rw [staticSphericalMetric_apply, ts4Equiv_tetradFrame, ts4Equiv_tetradFrame]
  fin_cases i <;> fin_cases j <;> simp [tetradVec, tetradEps, h11, h22, h33]

/-- Pointwise vector-space basis of `TangentSpace 𝓘(ℝ, E₄) x` formed by the tetrad. -/
def tetradBasis (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1)) (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E₄) x) :=
  let a : Fin 4 → ℝ :=
    ![1, Real.sqrt (f (x.1 1)), 1 / x.1 1, 1 / (x.1 1 * Real.sin (x.1 2))]
  have ha : ∀ i, a i ≠ 0 := by
    obtain ⟨hr, hth, hfpos⟩ := hU x.1 x.2
    have hsin := Real.sin_pos_of_mem_Ioo hth
    intro i; fin_cases i
    · exact one_ne_zero
    · exact (Real.sqrt_pos.mpr hfpos).ne'
    · exact one_div_ne_zero hr.ne'
    · exact one_div_ne_zero (mul_ne_zero hr.ne' hsin.ne')
  let u : Fin 4 → ℝˣ := fun i ↦ Units.mk0 (a i) (ha i)
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul u).map (ts4Equiv x).symm.toLinearEquiv

@[simp]
theorem tetradBasis_apply (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (x : U) (i : Fin 4) :
    tetradBasis U f hU x i = tetradFrame U f i x := by
  apply (ts4Equiv x).injective
  rw [ts4Equiv_tetradFrame]
  simp only [tetradBasis, Module.Basis.map_apply, Module.Basis.unitsSMul_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
    OrthonormalBasis.coe_toBasis, Units.smul_def, Units.val_mk0]
  fin_cases i <;> simp [tetradVec, basis4]

theorem staticSphericalMetric_signature (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (x : U) :
    (staticSphericalMetric U f hU hf).signature x = (1, 3) := by
  let g := staticSphericalMetric U f hU hf
  let b := tetradBasis U f hU x
  let Q := (g x).toBilinForm.toQuadraticMap
  let Q₀ := QuadraticMap.weightedSumSquares ℝ tetradEps
  have he : Q₀.IsometryEquiv Q :=
    { toLinearEquiv := b.equivFun.symm
      map_app' := fun c ↦ by
        change Q (b.equivFun.symm c) = Q₀ c
        have hrepr : b.equivFun.symm c = ∑ i : Fin 4, c i • tetradFrame U f i x := by
          rw [Module.Basis.equivFun_symm_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [tetradBasis_apply]
        rw [hrepr]
        simp only [Q, g, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
        simp_rw [staticSphericalMetric_tetradFrame]
        simp only [Q₀, QuadraticMap.weightedSumSquares_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hpos : {i : Fin 4 | 0 < tetradEps i}.ncard = 1 := by
    have hs : {i : Fin 4 | 0 < tetradEps i} = ({(0 : Fin 4)} : Finset (Fin 4)) := by
      ext i; fin_cases i <;> norm_num [tetradEps]
    rw [hs, Set.ncard_coe_finset, Finset.card_singleton]
  have hneg : {i : Fin 4 | tetradEps i < 0}.ncard = 3 := by
    have hs : {i : Fin 4 | tetradEps i < 0} = ({(1 : Fin 4), 2, 3} : Finset (Fin 4)) := by
      ext i; fin_cases i <;> norm_num [tetradEps]
    rw [hs, Set.ncard_coe_finset]
    decide
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      (QuadraticMap.Equivalent.symm ⟨he⟩).sigPos_eq, QuadraticForm.sigPos_weightedSumSquares, hpos]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      (QuadraticMap.Equivalent.symm ⟨he⟩).sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares, hneg]

theorem negStaticSphericalMetric_signature (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (x : U) :
    (negStaticSphericalMetric U f hU hf).signature x = (3, 1) := by
  rw [negStaticSphericalMetric, negNondegenerateMetric_signature,
    staticSphericalMetric_signature]

theorem isLorentzianMetric_negStaticSphericalMetric (U : Opens E₄) (f : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) :
    IsLorentzianMetric 3 (negStaticSphericalMetric U f hU hf) :=
  (isLorentzianMetric_iff 3 _).mpr (negStaticSphericalMetric_signature U f hU hf)

end Papers.arxiv_2607_19657
