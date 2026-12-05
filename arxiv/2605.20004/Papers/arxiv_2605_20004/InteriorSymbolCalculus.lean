module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSemigroup.Domination
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import Papers.arxiv_2605_20004.BoundaryAndExpectation
public import Papers.arxiv_2605_20004.SmoothOnClosure
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Pseudodifferential.Kernel
import TauCeti.Analysis.Pseudodifferential.Recovery
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localized Interior Pseudodifferential Support Bridges and $H^0$ Complexification

Test-function bridges to Schwartz space, interior compact-support smooth cutoffs on opens
$\Omega \subseteq \mathbb{R}^n$, and complexification of bounded real $L^2(\Omega)$ operators
to $H^0(\mathbb{R}^n; \mathbb{C})$ in Lean with standard axioms for Cătălin I. Cârstea, *"A note
on several inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* **Test-function bridges and cutoffs**: `testToSchwartzC`, `hasCompactSupport_testToSchwartzC`,
  `tsupport_testToSchwartzC_subset`, `mulSmoothSchwartz`, `hasCompactSupport_mulSmoothSchwartz`,
  `tsupport_mulSmoothSchwartz_subset_tsupport`, `schwartzReToTest`, `schwartzImToTest`,
  `exists_interior_cutoff_of_compact`, `exists_interior_cutoffs_at`.
* **Complexification of $L^2(\Omega)$ operators**: `extendComplexOp`, `extendComplexOp_toLp`,
  `inner_extendComplexOp_left`, `extendComplexOp_comp`,
  `toLp_extendComplexOp_toBesselPotentialSpaceCLM_of_tsupport_subset`,
  `extendComplexOp_mulL2_eq_smulLeftCLM`, `smulLeftCLM_comp_extendComplexOp_mulL2`.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: interior localization cutoffs
  $\chi, \psi \in C_c^\infty(\Omega)$ with $\psi = 1$ near $\mathrm{supp}\,\chi$ and
  complexification of real $L^2(\Omega)$ Green's and multiplication operators to
  $H^0(\mathbb{R}^n; \mathbb{C})$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Test-Function Bridges, Cutoffs, and Complexification -/

section BridgesAndCutoffs

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)}

/-- Embed a real compactly supported test function `φ ∈ C_c^∞(Ω, ℝ)` into complex Schwartz
space `𝓢(ℝ^n, ℂ)`. -/
def testToSchwartzC (φ : 𝓓(Ω, ℝ)) : 𝓢(CoordinateSpace n, ℂ) :=
  (φ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

/-- Definitional expansion of `testToSchwartzC`. -/
theorem testToSchwartzC_def (φ : 𝓓(Ω, ℝ)) :
    testToSchwartzC φ =
      (φ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp φ.contDiff) := by rfl

@[simp, grind =]
theorem testToSchwartzC_apply (φ : 𝓓(Ω, ℝ)) (x : CoordinateSpace n) :
    testToSchwartzC φ x = (φ x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

@[simp]
theorem testToSchwartzC_zero : testToSchwartzC (0 : 𝓓(Ω, ℝ)) = 0 := by
  ext x; simp

theorem testToSchwartzC_add (φ ψ : 𝓓(Ω, ℝ)) :
    testToSchwartzC (φ + ψ) = testToSchwartzC φ + testToSchwartzC ψ := by
  ext x; simp

theorem testToSchwartzC_sub (φ ψ : 𝓓(Ω, ℝ)) :
    testToSchwartzC (φ - ψ) = testToSchwartzC φ - testToSchwartzC ψ := by
  ext x; simp

theorem testToSchwartzC_smul (c : ℝ) (φ : 𝓓(Ω, ℝ)) :
    testToSchwartzC (c • φ) = (c : ℂ) • testToSchwartzC φ := by
  ext x; simp

/-- The Schwartz embedding `testToSchwartzC φ` has compact support. -/
theorem hasCompactSupport_testToSchwartzC (φ : 𝓓(Ω, ℝ)) :
    HasCompactSupport (testToSchwartzC φ : CoordinateSpace n → ℂ) :=
  HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- The topological support of `testToSchwartzC φ` is contained in `Ω`. -/
theorem tsupport_testToSchwartzC_subset (φ : 𝓓(Ω, ℝ)) :
    tsupport (testToSchwartzC φ : CoordinateSpace n → ℂ) ⊆ Ω := by
  refine (closure_minimal (fun x hx ↦ subset_tsupport _ ?_)
    (isClosed_tsupport _)).trans φ.tsupport_subset
  simpa using hx

private lemma contDiff_mulSmooth (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ∞ fun x ↦ k.eval x * η x :=
  (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
    k.contDiffOn_eval η.contDiff.contDiffOn Ω.isOpen η.tsupport_subset

private lemma hasCompactSupport_mulSmooth (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) :
    HasCompactSupport fun x ↦ k.eval x * η x :=
  HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport.isCompact fun x hx ↦
    subset_tsupport _ fun hη ↦ hx (by simp [hη])

/-- Multiply `k : SmoothOnClosure Ω` by a real cutoff `η ∈ C_c^∞(Ω, ℝ)` and view the product as
a complex Schwartz function `x ↦ (k.eval x * η x : ℂ)`. -/
def mulSmoothSchwartz (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) : 𝓢(CoordinateSpace n, ℂ) :=
  ((hasCompactSupport_mulSmooth k η).comp_left
    (g := Complex.ofRealCLM) (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_mulSmooth k η))

@[simp, grind =]
theorem mulSmoothSchwartz_apply (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) (x : CoordinateSpace n) :
    mulSmoothSchwartz k η x = ((k.eval x * η x : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- `mulSmoothSchwartz k η` has compact support. -/
theorem hasCompactSupport_mulSmoothSchwartz (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) :
    HasCompactSupport (mulSmoothSchwartz k η : CoordinateSpace n → ℂ) :=
  HasCompactSupport.intro η.hasCompactSupport.isCompact fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- The topological support of `mulSmoothSchwartz k η` is contained in `tsupport η`. -/
theorem tsupport_mulSmoothSchwartz_subset_tsupport (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ)) :
    tsupport (mulSmoothSchwartz k η : CoordinateSpace n → ℂ) ⊆
      tsupport (η : CoordinateSpace n → ℝ) :=
  closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport _)

/-- Extract the real part of a compactly supported complex Schwartz function supported inside `Ω`
as a real test function in `𝓓(Ω, ℝ)`. -/
def schwartzReToTest (u : 𝓢(CoordinateSpace n, ℂ))
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n))) : 𝓓(Ω, ℝ) where
  toFun := Complex.reCLM ∘ u
  contDiff' := Complex.reCLM.contDiff.comp (u.smooth ⊤)
  hasCompactSupport' := hu.comp_left Complex.reCLM.map_zero
  tsupport_subset' :=
    (closure_mono (Function.support_comp_subset Complex.reCLM.map_zero u)).trans huΩ

@[simp, grind =]
theorem schwartzReToTest_apply (u : 𝓢(CoordinateSpace n, ℂ))
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)))
    (x : CoordinateSpace n) :
    schwartzReToTest u hu huΩ x = (u x).re := by rfl

/-- Extract the imaginary part of a compactly supported complex Schwartz function supported inside
`Ω` as a real test function in `𝓓(Ω, ℝ)`. -/
def schwartzImToTest (u : 𝓢(CoordinateSpace n, ℂ))
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n))) : 𝓓(Ω, ℝ) where
  toFun := Complex.imCLM ∘ u
  contDiff' := Complex.imCLM.contDiff.comp (u.smooth ⊤)
  hasCompactSupport' := hu.comp_left Complex.imCLM.map_zero
  tsupport_subset' :=
    (closure_mono (Function.support_comp_subset Complex.imCLM.map_zero u)).trans huΩ

@[simp, grind =]
theorem schwartzImToTest_apply (u : 𝓢(CoordinateSpace n, ℂ))
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)))
    (x : CoordinateSpace n) :
    schwartzImToTest u hu huΩ x = (u x).im := by rfl

/-- Given a compact subset `K ⊆ Ω`, there exists a smooth compactly supported cutoff `η ∈ 𝓓(Ω, ℝ)`
taking values in `[0, 1]` and equal to `1` near every point of `K`. -/
theorem exists_interior_cutoff_of_compact {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (CoordinateSpace n))) :
    ∃ η : 𝓓(Ω, ℝ), (∀ x ∈ K, ∀ᶠ y in 𝓝 x, η y = 1) ∧ ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨η₀, hη_sm, hη_rng, hη_one, hη_supp, hη_tsupp⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hKΩ
  exact ⟨⟨η₀, hη_sm, hη_supp, hη_tsupp⟩, hη_one, fun x ↦ hη_rng (mem_range_self x)⟩

/-- At any interior point `x₀ ∈ Ω`, there exists a nested cutoff pair `χ, ψ ∈ 𝓓(Ω, ℝ)` with
`χ = 1` near `x₀` and `ψ = 1` near `tsupport χ`. -/
theorem exists_interior_cutoffs_at {x₀ : CoordinateSpace n} (hx₀ : x₀ ∈ Ω) :
    ∃ χ ψ : 𝓓(Ω, ℝ),
      (∀ᶠ y in 𝓝 x₀, χ y = 1) ∧
        (∀ x ∈ tsupport (χ : CoordinateSpace n → ℝ), ∀ᶠ y in 𝓝 x, ψ y = 1) := by
  obtain ⟨χ, hχ1, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx₀)
  obtain ⟨ψ, hψ1, -⟩ := exists_interior_cutoff_of_compact χ.hasCompactSupport.isCompact
    χ.tsupport_subset
  exact ⟨χ, ψ, hχ1 x₀ rfl, hψ1⟩

end BridgesAndCutoffs

section Complexification

variable {n : ℕ}

private lemma smulLeftCLM_toBesselPotentialSpaceCLM (s : ℝ) (φ ψ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM ℂ (φ : CoordinateSpace n → ℂ) ψ) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]

private lemma norm_sq_re_add_im {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : Lp ℂ 2 μ) :
    ‖Complex.reCLM.compLp f‖ ^ 2 + ‖Complex.imCLM.compLp f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ), ‖L.compLp f‖ ^ 2 = ∫ x, (L (f x)) ^ 2 ∂μ := fun L ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [L.coeFn_compLp f] with x hx
    simp [hx, sq]
  have hf : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hre : (inner ℂ f f).re = ‖f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
      simp [sq]
    rw [← hre, L2.inner_def]
    change Complex.reCLM (∫ x, inner ℂ (f x) (f x) ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (inner ℂ (f x) (f x)).re = ‖f x‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
    simp [sq]
  have hint : ∀ (L : ℂ →L[ℝ] ℝ), Integrable (fun x ↦ (L (f x)) ^ 2) μ := fun L ↦
    ((Lp.memLp (L.compLp f)).integrable_norm_pow two_ne_zero).congr
      (by filter_upwards [L.coeFn_compLp f] with x hx; simp [hx])
  rw [hpart Complex.reCLM, hpart Complex.imCLM, hf,
    ← integral_add (hint Complex.reCLM) (hint Complex.imCLM)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, sq, ← Complex.normSq_apply,
    Complex.normSq_eq_norm_sq]

private lemma reCLM_compLp_ofReal_add_I_smul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (u v : Lp ℝ 2 μ) :
    Complex.reCLM.compLp (Complex.ofRealCLM.compLp u + Complex.I • Complex.ofRealCLM.compLp v) =
      u := by
  refine Lp.ext ?_
  filter_upwards [Complex.reCLM.coeFn_compLp _, Lp.coeFn_add (Complex.ofRealCLM.compLp u)
    (Complex.I • Complex.ofRealCLM.compLp v), Complex.ofRealCLM.coeFn_compLp u,
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp v),
    Complex.ofRealCLM.coeFn_compLp v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5]
  simp

private lemma imCLM_compLp_ofReal_add_I_smul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (u v : Lp ℝ 2 μ) :
    Complex.imCLM.compLp (Complex.ofRealCLM.compLp u + Complex.I • Complex.ofRealCLM.compLp v) =
      v := by
  refine Lp.ext ?_
  filter_upwards [Complex.imCLM.coeFn_compLp _, Lp.coeFn_add (Complex.ofRealCLM.compLp u)
    (Complex.I • Complex.ofRealCLM.compLp v), Complex.ofRealCLM.coeFn_compLp u,
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp v),
    Complex.ofRealCLM.coeFn_compLp v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5]
  simp

private lemma compLp_add_apply {E F G : Type*} [MeasurableSpace E] {μ : Measure E} {p : ℝ≥0∞}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f g : Lp F p μ) :
    L.compLp (f + g) = L.compLp f + L.compLp g := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (f + g), Lp.coeFn_add f g,
    Lp.coeFn_add (L.compLp f) (L.compLp g), L.coeFn_compLp f, L.coeFn_compLp g] with
      x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, map_add]

private lemma compLp_smul_apply {E F G : Type*} [MeasurableSpace E] {μ : Measure E} {p : ℝ≥0∞}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (c : ℝ) (f : Lp F p μ) :
    L.compLp (c • f) = c • L.compLp f := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul c (L.compLp f), L.coeFn_compLp f] with x h1 h2 h3 h4
  simp [h1, h2, h3, h4]

private lemma reCLM_compLp_csmul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (c : ℂ) (f : Lp ℂ 2 μ) :
    Complex.reCLM.compLp (c • f) =
      c.re • Complex.reCLM.compLp f - c.im • Complex.imCLM.compLp f := by
  refine Lp.ext ?_
  filter_upwards [Complex.reCLM.coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_sub (c.re • Complex.reCLM.compLp f) (c.im • Complex.imCLM.compLp f),
    Lp.coeFn_smul c.re (Complex.reCLM.compLp f), Lp.coeFn_smul c.im (Complex.imCLM.compLp f),
    Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, h3, h4, h5, h6, h7, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re]

private lemma imCLM_compLp_csmul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (c : ℂ) (f : Lp ℂ 2 μ) :
    Complex.imCLM.compLp (c • f) =
      c.re • Complex.imCLM.compLp f + c.im • Complex.reCLM.compLp f := by
  refine Lp.ext ?_
  filter_upwards [Complex.imCLM.coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_add (c.re • Complex.imCLM.compLp f) (c.im • Complex.reCLM.compLp f),
    Lp.coeFn_smul c.re (Complex.imCLM.compLp f), Lp.coeFn_smul c.im (Complex.reCLM.compLp f),
    Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, h3, h4, h5, h6, h7, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im]

private lemma lp_complex_decomp {E : Type*} [MeasurableSpace E] (μ : Measure E) (w : Lp ℂ 2 μ) :
    w = Complex.ofRealCLM.compLp (Complex.reCLM.compLp w) +
      Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp w) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp w))
    (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)),
    Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp w),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)),
    Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp w),
    Complex.reCLM.coeFn_compLp w, Complex.imCLM.coeFn_compLp w] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, h5, h6]
  apply Complex.ext <;> simp

private lemma eq_of_re_im_compLp_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {f g : Lp ℂ 2 μ} (hre : Complex.reCLM.compLp f = Complex.reCLM.compLp g)
    (him : Complex.imCLM.compLp f = Complex.imCLM.compLp g) : f = g := by
  rw [lp_complex_decomp μ f, lp_complex_decomp μ g, hre, him]

private lemma norm_restrictLp_apply_le (Ω : Opens (CoordinateSpace n))
    (f : Lp ℝ 2 (volume : Measure (CoordinateSpace n))) :
    ‖restrictLp Ω 2 f‖ ≤ ‖f‖ := by
  have hsq : ‖restrictLp Ω 2 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hr : ‖restrictLp Ω 2 f‖ ^ 2 = ∫ x in (Ω : Set (CoordinateSpace n)), (f x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_restrictLp Ω 2 f] with x hx
      simp [hx, sq]
    have hf : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
    rw [hr, hf]
    exact setIntegral_le_integral
      ((Lp.memLp f).integrable_norm_pow two_ne_zero |>.congr (.of_forall fun x ↦ by simp))
      (.of_forall fun x ↦ sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mp hsq

private def extendRealLp (Ω : Opens (CoordinateSpace n)) (T : L2Space Ω →L[ℝ] L2Space Ω) :
    Lp ℝ 2 (volume : Measure (CoordinateSpace n)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
  extendZeroLp Ω 2 ∘L T ∘L restrictLp Ω 2

private lemma norm_extendRealLp_apply_le (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (u : Lp ℝ 2 (volume : Measure (CoordinateSpace n))) :
    ‖extendRealLp Ω T u‖ ≤ ‖T‖ * ‖u‖ := by
  simp only [extendRealLp, ContinuousLinearMap.comp_apply, norm_extendZeroLp]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_restrictLp_apply_le Ω u) (norm_nonneg T))

private def extendComplexLpFun (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  Complex.ofRealCLM.compLp (extendRealLp Ω T (Complex.reCLM.compLp f)) +
    Complex.I • Complex.ofRealCLM.compLp (extendRealLp Ω T (Complex.imCLM.compLp f))

private lemma reCLM_compLp_extendComplexLpFun (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    Complex.reCLM.compLp (extendComplexLpFun Ω T f) =
      extendRealLp Ω T (Complex.reCLM.compLp f) :=
  reCLM_compLp_ofReal_add_I_smul _ _

private lemma imCLM_compLp_extendComplexLpFun (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    Complex.imCLM.compLp (extendComplexLpFun Ω T f) =
      extendRealLp Ω T (Complex.imCLM.compLp f) :=
  imCLM_compLp_ofReal_add_I_smul _ _

private lemma norm_extendComplexLpFun_le (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ‖extendComplexLpFun Ω T f‖ ≤ ‖T‖ * ‖f‖ := by
  have hsq : ‖extendComplexLpFun Ω T f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
    rw [extendComplexLpFun, ← norm_sq_re_add_im volume,
      reCLM_compLp_ofReal_add_I_smul, imCLM_compLp_ofReal_add_I_smul]
    calc ‖extendRealLp Ω T (Complex.reCLM.compLp f)‖ ^ 2 +
          ‖extendRealLp Ω T (Complex.imCLM.compLp f)‖ ^ 2
        ≤ (‖T‖ * ‖Complex.reCLM.compLp f‖) ^ 2 + (‖T‖ * ‖Complex.imCLM.compLp f‖) ^ 2 :=
          add_le_add
            ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mpr
              (norm_extendRealLp_apply_le Ω T _))
            ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mpr
              (norm_extendRealLp_apply_le Ω T _))
      _ = ‖T‖ ^ 2 * (‖Complex.reCLM.compLp f‖ ^ 2 + ‖Complex.imCLM.compLp f‖ ^ 2) := by ring
      _ = (‖T‖ * ‖f‖) ^ 2 := by rw [norm_sq_re_add_im]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg f))).mp hsq

private def extendComplexLp (Ω : Opens (CoordinateSpace n)) (T : L2Space Ω →L[ℝ] L2Space Ω) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  LinearMap.mkContinuous
    { toFun := extendComplexLpFun Ω T
      map_add' := fun f g ↦ eq_of_re_im_compLp_eq volume
        (by rw [reCLM_compLp_extendComplexLpFun, compLp_add_apply, map_add, compLp_add_apply,
          reCLM_compLp_extendComplexLpFun, reCLM_compLp_extendComplexLpFun])
        (by rw [imCLM_compLp_extendComplexLpFun, compLp_add_apply, map_add, compLp_add_apply,
          imCLM_compLp_extendComplexLpFun, imCLM_compLp_extendComplexLpFun])
      map_smul' := fun c f ↦ eq_of_re_im_compLp_eq volume
        (by simp only [RingHom.id_apply, reCLM_compLp_extendComplexLpFun, reCLM_compLp_csmul,
          imCLM_compLp_extendComplexLpFun, map_sub, map_smul])
        (by simp only [RingHom.id_apply, imCLM_compLp_extendComplexLpFun, imCLM_compLp_csmul,
          reCLM_compLp_extendComplexLpFun, map_add, map_smul]) }
    ‖T‖ (norm_extendComplexLpFun_le Ω T)

private lemma extendComplexLp_add (Ω : Opens (CoordinateSpace n))
    (T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω) :
    extendComplexLp Ω (T₁ + T₂) = extendComplexLp Ω T₁ + extendComplexLp Ω T₂ := by
  ext1 f
  refine eq_of_re_im_compLp_eq volume ?_ ?_
  · change Complex.reCLM.compLp (extendComplexLpFun Ω (T₁ + T₂) f) =
      Complex.reCLM.compLp (extendComplexLpFun Ω T₁ f + extendComplexLpFun Ω T₂ f)
    rw [reCLM_compLp_extendComplexLpFun, compLp_add_apply,
      reCLM_compLp_extendComplexLpFun, reCLM_compLp_extendComplexLpFun]
    simp [extendRealLp]
  · change Complex.imCLM.compLp (extendComplexLpFun Ω (T₁ + T₂) f) =
      Complex.imCLM.compLp (extendComplexLpFun Ω T₁ f + extendComplexLpFun Ω T₂ f)
    rw [imCLM_compLp_extendComplexLpFun, compLp_add_apply,
      imCLM_compLp_extendComplexLpFun, imCLM_compLp_extendComplexLpFun]
    simp [extendRealLp]

private lemma extendComplexLp_smul (Ω : Opens (CoordinateSpace n)) (c : ℝ)
    (T : L2Space Ω →L[ℝ] L2Space Ω) :
    extendComplexLp Ω (c • T) = c • extendComplexLp Ω T := by
  ext1 f
  refine eq_of_re_im_compLp_eq volume ?_ ?_
  · change Complex.reCLM.compLp (extendComplexLpFun Ω (c • T) f) =
      Complex.reCLM.compLp (c • extendComplexLpFun Ω T f)
    rw [reCLM_compLp_extendComplexLpFun, compLp_smul_apply, reCLM_compLp_extendComplexLpFun]
    simp [extendRealLp]
  · change Complex.imCLM.compLp (extendComplexLpFun Ω (c • T) f) =
      Complex.imCLM.compLp (c • extendComplexLpFun Ω T f)
    rw [imCLM_compLp_extendComplexLpFun, compLp_smul_apply, imCLM_compLp_extendComplexLpFun]
    simp [extendRealLp]

private def extendComplexOpFun (Ω : Opens (CoordinateSpace n)) (T : L2Space Ω →L[ℝ] L2Space Ω) :
    H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
  let iso := BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2
  (iso.symm.toContinuousLinearEquiv : _ →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) ∘L
    extendComplexLp Ω T ∘L
    (iso.toContinuousLinearEquiv : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] _)

private lemma norm_extendComplexOpFun_le (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) :
    ‖extendComplexOpFun Ω T‖ ≤ 1 * ‖T‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
  let iso := BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2
  change ‖iso.symm (extendComplexLp Ω T (iso u))‖ ≤ ‖T‖ * ‖u‖
  rw [iso.symm.norm_map]
  refine ((extendComplexLp Ω T).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) (iso u)).trans ?_
  rw [iso.norm_map]

/-- Complexify a bounded real operator `T : L²(Ω; ℝ) →L[ℝ] L²(Ω; ℝ)` to a bounded complex-linear
operator `H⁰(ℝⁿ; ℂ) →L[ℂ] H⁰(ℝⁿ; ℂ)` via zero-extension outside `Ω`, restriction to `Ω`, and
conjugation by `BesselPotentialSpace.toLpₗᵢ`. -/
def extendComplexOp (Ω : Opens (CoordinateSpace n)) :
    (L2Space Ω →L[ℝ] L2Space Ω) →L[ℝ]
      (H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) :=
  LinearMap.mkContinuous
    { toFun := extendComplexOpFun Ω
      map_add' := fun T₁ T₂ ↦ by
        ext1 u
        simp only [extendComplexOpFun, ContinuousLinearMap.comp_apply, add_apply,
          extendComplexLp_add, map_add]
      map_smul' := fun c T ↦ by
        ext1 u
        simp only [extendComplexOpFun, ContinuousLinearMap.comp_apply, smul_apply,
          RingHom.id_apply, extendComplexLp_smul]
        rw [← algebraMap_smul ℂ c, ← algebraMap_smul ℂ c]
        exact map_smul ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).symm) (c : ℂ) _ }
    1 (norm_extendComplexOpFun_le Ω)

theorem extendComplexOp_toLp (Ω : Opens (CoordinateSpace n)) (T : L2Space Ω →L[ℝ] L2Space Ω)
    (u : H^{0}(CoordinateSpace n, ℂ)) :
    (extendComplexOp Ω T u).toLp =
      Complex.ofRealCLM.compLp
          (extendZeroLp Ω 2 (T (restrictLp Ω 2 (Complex.reCLM.compLp u.toLp)))) +
        Complex.I • Complex.ofRealCLM.compLp
          (extendZeroLp Ω 2 (T (restrictLp Ω 2 (Complex.imCLM.compLp u.toLp)))) := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply]
  change (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2)
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).symm
        (extendComplexLp Ω T (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2 u))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  rfl

private lemma inner_extendRealLp_left (Ω : Opens (CoordinateSpace n))
    {T : L2Space Ω →L[ℝ] L2Space Ω}
    (hT : ∀ f g : L2Space Ω, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ)
    (u v : Lp ℝ 2 (volume : Measure (CoordinateSpace n))) :
    ⟪extendRealLp Ω T u, v⟫_ℝ = ⟪u, extendRealLp Ω T v⟫_ℝ := by
  have helper : ∀ (f : L2Space Ω) (w : Lp ℝ 2 (volume : Measure (CoordinateSpace n))),
      ⟪extendZeroLp Ω 2 f, w⟫_ℝ = ⟪f, restrictLp Ω 2 w⟫_ℝ := fun f w ↦ by
    rw [L2.inner_def, L2.inner_def]
    have h1 : (fun x ↦ ⟪(extendZeroLp Ω 2 f : CoordinateSpace n → ℝ) x, w x⟫_ℝ) =ᵐ[volume]
        (Ω : Set (CoordinateSpace n)).indicator (fun x ↦ ⟪f x, w x⟫_ℝ) := by
      filter_upwards [coeFn_extendZeroLp Ω 2 f] with x hx
      by_cases hxΩ : x ∈ (Ω : Set (CoordinateSpace n)) <;> simp [hx, hxΩ]
    have h2 : (fun x ↦ ⟪f x, w x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set (CoordinateSpace n))]
        (fun x ↦ ⟪f x, (restrictLp Ω 2 w : CoordinateSpace n → ℝ) x⟫_ℝ) := by
      filter_upwards [coeFn_restrictLp Ω 2 w] with x hx; rw [hx]
    rw [integral_congr_ae h1, MeasureTheory.integral_indicator Ω.isOpen.measurableSet,
      integral_congr_ae h2]
  simp only [extendRealLp, ContinuousLinearMap.comp_apply]
  rw [helper, hT, real_inner_comm, ← helper, real_inner_comm]

/-- Symmetry of a real $L^2(\Omega)$ operator lifts to symmetry of its complexification on
`H⁰(ℝⁿ; ℂ)`. -/
theorem inner_extendComplexOp_left (Ω : Opens (CoordinateSpace n))
    {T : L2Space Ω →L[ℝ] L2Space Ω}
    (hT : ∀ f g : L2Space Ω, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ)
    (u v : H^{0}(CoordinateSpace n, ℂ)) :
    inner ℂ (extendComplexOp Ω T u) v = inner ℂ u (extendComplexOp Ω T v) := by
  rw [← BesselPotentialSpace.inner_toLp_toLp, ← BesselPotentialSpace.inner_toLp_toLp,
    extendComplexOp_toLp, extendComplexOp_toLp]
  have hinner : ∀ (a₁ a₂ b₁ b₂ : Lp ℝ 2 (volume : Measure (CoordinateSpace n))),
      inner ℂ (Complex.ofRealCLM.compLp a₁ + Complex.I • Complex.ofRealCLM.compLp a₂)
        (Complex.ofRealCLM.compLp b₁ + Complex.I • Complex.ofRealCLM.compLp b₂) =
        ((⟪a₁, b₁⟫_ℝ + ⟪a₂, b₂⟫_ℝ : ℝ) : ℂ) +
          Complex.I * ((⟪a₁, b₂⟫_ℝ - ⟪a₂, b₁⟫_ℝ : ℝ) : ℂ) := fun a₁ a₂ b₁ b₂ ↦ by
    have hsplit : ∀ (p q : Lp ℝ 2 (volume : Measure (CoordinateSpace n))),
        inner ℂ (Complex.ofRealCLM.compLp p) (Complex.ofRealCLM.compLp q) = (⟪p, q⟫_ℝ : ℂ) :=
      fun p q ↦ by
        rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLp p,
          Complex.ofRealCLM.coeFn_compLp q] with x hp hq
        simp [hp, hq, mul_comm]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hsplit, hsplit, hsplit, hsplit]
    simp only [Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  conv_lhs => rhs; rw [lp_complex_decomp volume v.toLp]
  conv_rhs => lhs; rw [lp_complex_decomp volume u.toLp]
  rw [hinner, hinner]
  change (((⟪extendRealLp Ω T _, _⟫_ℝ + ⟪extendRealLp Ω T _, _⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪extendRealLp Ω T _, _⟫_ℝ - ⟪extendRealLp Ω T _, _⟫_ℝ : ℝ) : ℂ)) =
    (((⟪_, extendRealLp Ω T _⟫_ℝ + ⟪_, extendRealLp Ω T _⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪_, extendRealLp Ω T _⟫_ℝ - ⟪_, extendRealLp Ω T _⟫_ℝ : ℝ) : ℂ))
  rw [inner_extendRealLp_left Ω hT, inner_extendRealLp_left Ω hT,
    inner_extendRealLp_left Ω hT, inner_extendRealLp_left Ω hT]

/-- Complexification preserves composition of bounded operators on $L^2(\Omega)$. -/
theorem extendComplexOp_comp (Ω : Opens (CoordinateSpace n))
    (T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω) :
    extendComplexOp Ω (T₁ ∘L T₂) = extendComplexOp Ω T₁ ∘L extendComplexOp Ω T₂ := by
  ext1 u
  apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).injective
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  refine eq_of_re_im_compLp_eq volume ?_ ?_
  · rw [extendComplexOp_toLp, extendComplexOp_toLp, reCLM_compLp_ofReal_add_I_smul,
      reCLM_compLp_ofReal_add_I_smul, extendComplexOp_toLp, reCLM_compLp_ofReal_add_I_smul,
      ContinuousLinearMap.comp_apply, restrictLp_extendZeroLp]
  · rw [extendComplexOp_toLp, extendComplexOp_toLp, imCLM_compLp_ofReal_add_I_smul,
      imCLM_compLp_ofReal_add_I_smul, extendComplexOp_toLp, imCLM_compLp_ofReal_add_I_smul,
      ContinuousLinearMap.comp_apply, restrictLp_extendZeroLp]

private lemma restrictLp_compLp_toLp_eq {Ω : Opens (CoordinateSpace n)}
    (u : 𝓢(CoordinateSpace n, ℂ)) (φ : 𝓓(Ω, ℝ)) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ x, L (u x) = φ x) :
    restrictLp Ω 2 (L.compLp (u.toLp 2 volume)) = testFunctionLp 2 φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrictLp Ω 2 (L.compLp (u.toLp 2 volume)),
    (L.coeFn_compLp (u.toLp 2 volume)).filter_mono (ae_mono Measure.restrict_le_self),
    (u.coeFn_toLp 2 volume).filter_mono (ae_mono Measure.restrict_le_self),
    testFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, hL]

/-- On a compactly supported Schwartz function `u` with `tsupport u ⊆ Ω`, the complexified operator
`extendComplexOp Ω T` acts componentwise on `testFunctionLp 2 (schwartzReToTest ...)` and
`testFunctionLp 2 (schwartzImToTest ...)`. -/
theorem toLp_extendComplexOp_toBesselPotentialSpaceCLM_of_tsupport_subset
    {Ω : Opens (CoordinateSpace n)} (T : L2Space Ω →L[ℝ] L2Space Ω)
    {u : 𝓢(CoordinateSpace n, ℂ)} (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n))) :
    (extendComplexOp Ω T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toLp =
      Complex.ofRealCLM.compLp
          (extendZeroLp Ω 2 (T (testFunctionLp 2 (schwartzReToTest u hu huΩ)))) +
        Complex.I • Complex.ofRealCLM.compLp
          (extendZeroLp Ω 2 (T (testFunctionLp 2 (schwartzImToTest u hu huΩ)))) := by
  rw [extendComplexOp_toLp, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    restrictLp_compLp_toLp_eq u (schwartzReToTest u hu huΩ) Complex.reCLM (fun _ ↦ rfl),
    restrictLp_compLp_toLp_eq u (schwartzImToTest u hu huΩ) Complex.imCLM (fun _ ↦ rfl)]

private lemma coeFn_extendZeroLp_mulL2_restrictLp {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n))))
    (L : ℂ →L[ℝ] ℝ) (v : 𝓢(CoordinateSpace n, ℂ)) :
    (extendZeroLp Ω 2 (mulL2 hk (restrictLp Ω 2 (L.compLp (v.toLp 2 volume)))) :
      CoordinateSpace n → ℝ) =ᵐ[volume]
      (Ω : Set (CoordinateSpace n)).indicator (fun y ↦ k.eval y * L (v y)) := by
  have h_in : (mulL2 hk (restrictLp Ω 2 (L.compLp (v.toLp 2 volume))) :
      CoordinateSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set (CoordinateSpace n))]
      fun y ↦ k.eval y * L (v y) := by
    filter_upwards [coeFn_mulL2 hk (restrictLp Ω 2 (L.compLp (v.toLp 2 volume))),
      coeFn_restrictLp Ω 2 (L.compLp (v.toLp 2 volume)),
      (L.coeFn_compLp (v.toLp 2 volume)).filter_mono (ae_mono Measure.restrict_le_self),
      (v.coeFn_toLp 2 volume).filter_mono (ae_mono Measure.restrict_le_self)] with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, hy3, hy4]
  have h_ind : (Ω : Set (CoordinateSpace n)).indicator
      (mulL2 hk (restrictLp Ω 2 (L.compLp (v.toLp 2 volume))) : CoordinateSpace n → ℝ) =ᵐ[volume]
      (Ω : Set (CoordinateSpace n)).indicator (fun y ↦ k.eval y * L (v y)) := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp h_in] with y hy
    by_cases hyΩ : y ∈ (Ω : Set (CoordinateSpace n)) <;> simp [hyΩ, hy]
  exact (coeFn_extendZeroLp Ω 2 _).trans h_ind

/-- Precomposing complexified $L^2(\Omega)$ multiplication by `k : SmoothOnClosure Ω` with a real
interior cutoff `η ∈ 𝓓(Ω, ℝ)` equals multiplication by `mulSmoothSchwartz k η` on `H⁰`. -/
theorem extendComplexOp_mulL2_eq_smulLeftCLM {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n)))) (η : 𝓓(Ω, ℝ)) :
    extendComplexOp Ω (mulL2 hk) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) =
      BesselPotentialSpace.smulLeftCLM 0 (mulSmoothSchwartz k η) := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).injective
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  rw [smulLeftCLM_toBesselPotentialSpaceCLM, smulLeftCLM_toBesselPotentialSpaceCLM,
    extendComplexOp_toLp, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  set v := SchwartzMap.smulLeftCLM ℂ (testToSchwartzC η : CoordinateSpace n → ℂ) u
  set w := SchwartzMap.smulLeftCLM ℂ (mulSmoothSchwartz k η : CoordinateSpace n → ℂ) u
  let vRe := Complex.ofRealCLM.compLp
    (extendZeroLp Ω 2 (mulL2 hk (restrictLp Ω 2 (Complex.reCLM.compLp (v.toLp 2 volume)))))
  let vIm := Complex.ofRealCLM.compLp
    (extendZeroLp Ω 2 (mulL2 hk (restrictLp Ω 2 (Complex.imCLM.compLp (v.toLp 2 volume)))))
  change vRe + Complex.I • vIm = w.toLp 2 volume
  refine Lp.ext ?_
  have hk_mul : ∀ x,
      (((Ω : Set (CoordinateSpace n)).indicator (fun y ↦ k.eval y * (v y).re) x : ℝ) : ℂ) +
      Complex.I * (((Ω : Set (CoordinateSpace n)).indicator
        (fun y ↦ k.eval y * (v y).im) x : ℝ) : ℂ) = w x := fun x ↦ by
    have hvx : v x = (η x : ℂ) * u x := by
      simp [v, SchwartzMap.smulLeftCLM_apply_apply (testToSchwartzC η).hasTemperateGrowth]
    have hwx : w x = ((k.eval x * η x : ℝ) : ℂ) * u x := by
      simp [w, SchwartzMap.smulLeftCLM_apply_apply (mulSmoothSchwartz k η).hasTemperateGrowth]
    by_cases hxΩ : x ∈ (Ω : Set (CoordinateSpace n))
    · simp only [Set.indicator_of_mem hxΩ, hvx, hwx, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
      apply Complex.ext <;> simp <;> ring
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ hxΩ (η.tsupport_subset hx)
      simp [Set.indicator_of_notMem hxΩ, hwx, hη0]
  filter_upwards [Lp.coeFn_add vRe (Complex.I • vIm),
    Complex.ofRealCLM.coeFn_compLp
      (extendZeroLp Ω 2 (mulL2 hk (restrictLp Ω 2 (Complex.reCLM.compLp (v.toLp 2 volume))))),
    Lp.coeFn_smul Complex.I vIm,
    Complex.ofRealCLM.coeFn_compLp
      (extendZeroLp Ω 2 (mulL2 hk (restrictLp Ω 2 (Complex.imCLM.compLp (v.toLp 2 volume))))),
    coeFn_extendZeroLp_mulL2_restrictLp k hk Complex.reCLM v,
    coeFn_extendZeroLp_mulL2_restrictLp k hk Complex.imCLM v,
    w.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6 h7
  simp only [vRe, vIm, h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, Complex.ofRealCLM_apply,
    smul_eq_mul, h5, h6, h7, Complex.reCLM_apply, Complex.imCLM_apply]
  exact hk_mul x

/-- Postcomposing complexified $L^2(\Omega)$ multiplication by `k : SmoothOnClosure Ω` with a real
interior cutoff `η ∈ 𝓓(Ω, ℝ)` also equals multiplication by `mulSmoothSchwartz k η` on `H⁰`. -/
theorem smulLeftCLM_comp_extendComplexOp_mulL2 {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n)))) (η : 𝓓(Ω, ℝ)) :
    BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) ∘L
        extendComplexOp Ω (mulL2 hk) =
      BesselPotentialSpace.smulLeftCLM 0 (mulSmoothSchwartz k η) := by
  have hmul : ∀ φ : 𝓢(CoordinateSpace n, ℂ), ∀ a b : H^{0}(CoordinateSpace n, ℂ),
      (∀ x, (φ x).im = 0) →
      inner ℂ (BesselPotentialSpace.smulLeftCLM 0 φ a) b =
        inner ℂ a (BesselPotentialSpace.smulLeftCLM 0 φ b) := by
    intro φ a b hφ
    have hschwartz : ∀ a₀ b₀ : 𝓢(CoordinateSpace n, ℂ),
        inner ℂ (BesselPotentialSpace.smulLeftCLM 0 φ
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 a₀))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 b₀) =
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 a₀)
          (BesselPotentialSpace.smulLeftCLM 0 φ
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 b₀)) := by
      intro a₀ b₀
      rw [smulLeftCLM_toBesselPotentialSpaceCLM, smulLeftCLM_toBesselPotentialSpaceCLM,
        ← BesselPotentialSpace.inner_toLp_toLp, ← BesselPotentialSpace.inner_toLp_toLp,
        L2.inner_def, L2.inner_def, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      refine integral_congr_ae ?_
      filter_upwards [(SchwartzMap.smulLeftCLM ℂ (φ : CoordinateSpace n → ℂ) a₀).coeFn_toLp 2
          volume, b₀.coeFn_toLp 2 volume, a₀.coeFn_toLp 2 volume,
        (SchwartzMap.smulLeftCLM ℂ (φ : CoordinateSpace n → ℂ) b₀).coeFn_toLp 2 volume] with
          x h1 h2 h3 h4
      have hconj : starRingEnd ℂ (φ x) = φ x := by apply Complex.ext <;> simp [hφ x]
      simp [h1, h2, h3, h4, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, hconj]
      ring
    have ha : ∀ a₀ : 𝓢(CoordinateSpace n, ℂ),
        inner ℂ (BesselPotentialSpace.smulLeftCLM 0 φ
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 a₀)) b =
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 a₀)
          (BesselPotentialSpace.smulLeftCLM 0 φ b) := fun a₀ ↦
      congrFun
        ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ)
          (p := 2) 0 ENNReal.ofNat_ne_top).equalizer
          (continuous_const.inner continuous_id)
          (continuous_const.inner (BesselPotentialSpace.smulLeftCLM 0 φ).continuous)
          (funext (hschwartz a₀))) b
    exact congrFun
      ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ)
        (p := 2) 0 ENNReal.ofNat_ne_top).equalizer
        ((BesselPotentialSpace.smulLeftCLM 0 φ).continuous.inner continuous_const)
        (continuous_id.inner continuous_const) (funext ha)) a
  ext1 u
  refine ext_inner_right ℂ fun v ↦ ?_
  have hv := DFunLike.congr_fun (extendComplexOp_mulL2_eq_smulLeftCLM k hk η) v
  simp only [ContinuousLinearMap.comp_apply] at hv ⊢
  rw [hmul (testToSchwartzC η) _ _ (fun x ↦ by simp),
    inner_extendComplexOp_left Ω (inner_mulL2_left hk), hv,
    ← hmul (mulSmoothSchwartz k η) _ _ (fun x ↦ by simp)]

end Complexification

end Papers.arxiv_2605_20004
