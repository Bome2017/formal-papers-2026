module

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.Analysis.PlanarElasticScattering.BettiKupradze
public import PaperLib.Analysis.PlanarElasticScattering.GunterCalculus
public import PaperLib.Geometry.SmoothBoundary.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar $\mathrm{TE}_z$ Time-Harmonic Maxwell System, Lorentz Reciprocity, and Adjoint Identity

This module formalizes the two-dimensional $\mathrm{TE}_z$ time-harmonic Maxwell system
($e^{+j\omega t}$ convention), its exact equivalence with $z$-invariant solutions of the
three-dimensional Maxwell equations, the boundary normal electric field formula from tangential
magnetic derivatives, piecewise metasurface permittivity and volume equivalence sources, both the
PDE Gauss--Green and reciprocal Green-kernel forms of Lorentz reciprocity, and the observation
similarity functional with its exact adjoint representation over the symmetric-difference regions.

## Main declarations

- **$\mathrm{TE}_z$ Maxwell system and 3D bridge**: `Papers.arxiv_2603_15210.SatisfiesTEzMaxwell`,
  `Papers.arxiv_2603_15210.projXY`, `Papers.arxiv_2603_15210.liftTEzElectric3DC`,
  `Papers.arxiv_2603_15210.liftTEzMagnetic3DC`,
  `Papers.arxiv_2603_15210.satisfiesTEzMaxwell_iff_satisfiesComplexMaxwellEquations`,
  `Papers.arxiv_2603_15210.satisfiesTEzMaxwell_add`,
  `Papers.arxiv_2603_15210.satisfiesTEzMaxwell_sub`,
  `Papers.arxiv_2603_15210.satisfiesTEzMaxwell_smul`.
- **Boundary normal electric field and displacement continuity**:
  `Papers.arxiv_2603_15210.realVecToComplex2`,
  `Papers.arxiv_2603_15210.planarBilinDot_normal_eq_tangentialDerivScalar_magnetic`,
  `planarBilinDot_boundaryOutwardUnitNormal_eq_tangentialDerivScalar_magnetic`,
  `Papers.arxiv_2603_15210.tangentialDerivScalar_eq_of_eq_on_frontier`,
  `Papers.arxiv_2603_15210.normal_displacement_continuity_of_magnetic_trace`.
- **Metasurface permittivity and volume equivalence**:
  `Papers.arxiv_2603_15210.metasurfacePermittivity`,
  `Papers.arxiv_2603_15210.metasurfacePermittivity_of_mem`,
  `Papers.arxiv_2603_15210.metasurfacePermittivity_of_notMem`,
  `Papers.arxiv_2603_15210.perturbationRegionA`,
  `Papers.arxiv_2603_15210.perturbationRegionB`, `Papers.arxiv_2603_15210.equivCurrentSource`,
  `Papers.arxiv_2603_15210.satisfiesTEzMaxwell_sub_equivCurrentSource`.
- **Lorentz reciprocity (PDE Gauss--Green and Green-kernel forms)**:
  `Papers.arxiv_2603_15210.tezReciprocityVec`,
  `Papers.arxiv_2603_15210.planarDiv_tezReciprocityVec`,
  `Papers.arxiv_2603_15210.integral_tezReciprocity_domain`,
  `Papers.arxiv_2603_15210.IsTEzRadiating`,
  `Papers.arxiv_2603_15210.exists_ne_zero_isTEzRadiating`,
  `Papers.arxiv_2603_15210.not_isTEzRadiating_const`,
  `Papers.arxiv_2603_15210.lorentz_reciprocity_wholePlane_pde`,
  `Papers.arxiv_2603_15210.planarMatMulVec`,
  `Papers.arxiv_2603_15210.IsReciprocalGreenKernel`,
  `Papers.arxiv_2603_15210.greenRadiatedField`,
  `Papers.arxiv_2603_15210.lorentz_reciprocity_greenKernel`.
- **Observation functionals and adjoint identity**:
  `Papers.arxiv_2603_15210.obsInner`, `Papers.arxiv_2603_15210.obsNormSq`,
  `Papers.arxiv_2603_15210.obsNorm`,
  `Papers.arxiv_2603_15210.similarityFn`, `Papers.arxiv_2603_15210.similarityFn_eq_obsInner`,
  `Papers.arxiv_2603_15210.exitSegmentMeasure`,
  `Papers.arxiv_2603_15210.instIsFiniteMeasureExitSegmentMeasure`,
  `Papers.arxiv_2603_15210.integral_exitSegmentMeasure`,
  `Papers.arxiv_2603_15210.similarityFn_sub`,
  `Papers.arxiv_2603_15210.similarityFn_sub_eq_sdiff_integral_greenKernel`.

## Source correspondence

Corresponds to Sections `\ref{sec_adj_prob}`, `\ref{sec_num}`, and the observation inner-product
definitions in `Main_ArXiv.tex` (`arXiv:2603.15210`):
- `\label{eqn_en}` (`Main_ArXiv.tex`, line 572):
  `Papers.arxiv_2603_15210.planarBilinDot_normal_eq_tangentialDerivScalar_magnetic`,
  `planarBilinDot_boundaryOutwardUnitNormal_eq_tangentialDerivScalar_magnetic`,
  `Papers.arxiv_2603_15210.normal_displacement_continuity_of_magnetic_trace`.
- `\label{eqn:source}` (`Main_ArXiv.tex`, lines 227--240):
  `Papers.arxiv_2603_15210.metasurfacePermittivity`,
  `Papers.arxiv_2603_15210.perturbationRegionA`,
  `Papers.arxiv_2603_15210.perturbationRegionB`, `Papers.arxiv_2603_15210.equivCurrentSource`,
  `Papers.arxiv_2603_15210.satisfiesTEzMaxwell_sub_equivCurrentSource`.
- `\label{eqn_lor_th}` (`Main_ArXiv.tex`, line 244):
  `Papers.arxiv_2603_15210.planarDiv_tezReciprocityVec`,
  `Papers.arxiv_2603_15210.integral_tezReciprocity_domain`,
  `Papers.arxiv_2603_15210.lorentz_reciprocity_wholePlane_pde`,
  `Papers.arxiv_2603_15210.lorentz_reciprocity_greenKernel`.
- `\label{eqn:f}`, `\label{eqn:adj_prob}` (`Main_ArXiv.tex`, lines 208--252,
  412--417): `Papers.arxiv_2603_15210.obsInner`, `Papers.arxiv_2603_15210.obsNormSq`,
  `Papers.arxiv_2603_15210.obsNorm`, `Papers.arxiv_2603_15210.similarityFn`,
  `Papers.arxiv_2603_15210.similarityFn_eq_obsInner`,
  `Papers.arxiv_2603_15210.exitSegmentMeasure`,
  `Papers.arxiv_2603_15210.similarityFn_sub`,
  `Papers.arxiv_2603_15210.similarityFn_sub_eq_sdiff_integral_greenKernel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_15210

open Electromagnetism

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace InnerProductSpace RealInnerProductSpace Topology

/-! ### 2D $\mathrm{TE}_z$ Time-Harmonic Maxwell System and 3D Bridge -/

section TEzMaxwellSystem

/-- Two-dimensional $\mathrm{TE}_z$ time-harmonic Maxwell system ($e^{+j\omega t}$ convention) on
`U ⊆ ℝ²` with complex permittivity `ε`, real permeability `μ₀`, electric current source `J`, and
angular frequency `ω`: $\partial_0 E_1 - \partial_1 E_0 = -i\omega\mu_0 H$ and
$(\partial_1 H, -\partial_0 H) = i\omega \varepsilon E + J$. -/
def SatisfiesTEzMaxwell (U : Set (EuclideanSpace ℝ (Fin 2)))
    (ε : EuclideanSpace ℝ (Fin 2) → ℂ) (μ₀ : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∀ x ∈ U,
    Elasticity.planarCurl E x = -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * H x ∧
    Elasticity.planarRotGrad H x = (Complex.I * (ω : ℂ) * ε x) • E x + J x

/-- Definitional unfolding of `SatisfiesTEzMaxwell`. -/
lemma satisfiesTEzMaxwell_def (U : Set (EuclideanSpace ℝ (Fin 2)))
    (ε : EuclideanSpace ℝ (Fin 2) → ℂ) (μ₀ : ℝ)
    (J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H : EuclideanSpace ℝ (Fin 2) → ℂ) :
    SatisfiesTEzMaxwell U ε μ₀ J ω E H ↔
      ∀ x ∈ U,
        Elasticity.planarCurl E x = -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * H x ∧
        Elasticity.planarRotGrad H x = (Complex.I * (ω : ℂ) * ε x) • E x + J x :=
  Iff.rfl

@[simp, grind =] lemma satisfiesTEzMaxwell_iff {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ : ℝ}
    {J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {ω : ℝ}
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ} :
    SatisfiesTEzMaxwell U ε μ₀ J ω E H ↔
      ∀ x ∈ U,
        Elasticity.planarCurl E x = -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * H x ∧
        Elasticity.planarRotGrad H x = (Complex.I * (ω : ℂ) * ε x) • E x + J x :=
  Iff.rfl

/-- Orthogonal projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` from `Vec3R` to `EuclideanSpace ℝ (Fin 2)`. -/
def projXY (x : Vec3R) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]
lemma projXY_def (x : Vec3R) : projXY x = WithLp.toLp 2 ![x 0, x 1] := rfl
@[simp, grind =] lemma projXY_zero_apply (x : Vec3R) : projXY x 0 = x 0 := rfl
@[simp, grind =] lemma projXY_one_apply (x : Vec3R) : projXY x 1 = x 1 := rfl

/-- Lift of a planar electric or current vector field `(E₀, E₁)` to a $z$-invariant 3D vector
field `(E₀(x, y), E₁(x, y), 0)` on `Vec3R`. -/
def liftTEzElectric3DC (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : Vec3R) : Vec3C :=
  ![E (projXY x) 0, E (projXY x) 1, 0]
lemma liftTEzElectric3DC_def (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : Vec3R) : liftTEzElectric3DC E x = ![E (projXY x) 0, E (projXY x) 1, 0] := rfl
@[simp, grind =] lemma liftTEzElectric3DC_apply_zero
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : Vec3R) :
    liftTEzElectric3DC E x 0 = E (projXY x) 0 := rfl
@[simp, grind =] lemma liftTEzElectric3DC_apply_one
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : Vec3R) :
    liftTEzElectric3DC E x 1 = E (projXY x) 1 := rfl
@[simp, grind =] lemma liftTEzElectric3DC_apply_two
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : Vec3R) :
    liftTEzElectric3DC E x 2 = 0 := rfl

/-- Lift of a planar scalar magnetic field `H` to a $z$-polarized, $z$-invariant 3D vector field
`(0, 0, H(x, y))` on `Vec3R`. -/
def liftTEzMagnetic3DC (H : EuclideanSpace ℝ (Fin 2) → ℂ) (x : Vec3R) : Vec3C :=
  ![0, 0, H (projXY x)]
lemma liftTEzMagnetic3DC_def (H : EuclideanSpace ℝ (Fin 2) → ℂ) (x : Vec3R) :
    liftTEzMagnetic3DC H x = ![0, 0, H (projXY x)] := rfl
@[simp, grind =] lemma liftTEzMagnetic3DC_apply_zero (H : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : Vec3R) : liftTEzMagnetic3DC H x 0 = 0 := rfl
@[simp, grind =] lemma liftTEzMagnetic3DC_apply_one (H : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : Vec3R) : liftTEzMagnetic3DC H x 1 = 0 := rfl
@[simp, grind =] lemma liftTEzMagnetic3DC_apply_two (H : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : Vec3R) : liftTEzMagnetic3DC H x 2 = H (projXY x) := rfl

private def projXYCLM : Vec3R →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := projXY
      map_add' := fun _ _ ↦ Elasticity.euclideanRealFinTwo_ext rfl rfl
      map_smul' := fun _ _ ↦ Elasticity.euclideanRealFinTwo_ext rfl rfl }

private lemma partialDerivC_comp_projXY {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f (projXY x)) (i : Fin 3) :
    partialDerivC i (fun y ↦ f (projXY y)) x =
      fderiv ℝ f (projXY x) (projXY (stdBasisR i)) := by
  have hcomp : HasFDerivAt (fun y ↦ f (projXYCLM y)) ((fderiv ℝ f (projXY x)).comp projXYCLM) x :=
    hf.hasFDerivAt.comp x projXYCLM.hasFDerivAt
  rw [partialDerivC_def, show (fun y ↦ f (projXY y)) = fun y ↦ f (projXYCLM y) from rfl,
    hcomp.fderiv]
  rfl

private lemma partialDerivC_comp_projXY_zero {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f (projXY x)) :
    partialDerivC 0 (fun y ↦ f (projXY y)) x = Elasticity.planarPartial 0 f (projXY x) := by
  rw [partialDerivC_comp_projXY hf 0, Elasticity.planarPartial_def]
  congr 1; exact Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)

private lemma partialDerivC_comp_projXY_one {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f (projXY x)) :
    partialDerivC 1 (fun y ↦ f (projXY y)) x = Elasticity.planarPartial 1 f (projXY x) := by
  rw [partialDerivC_comp_projXY hf 1, Elasticity.planarPartial_def]
  congr 1; exact Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)

private lemma partialDerivC_comp_projXY_two {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f (projXY x)) :
    partialDerivC 2 (fun y ↦ f (projXY y)) x = 0 := by
  rw [partialDerivC_comp_projXY hf 2,
    show projXY (stdBasisR 2) = 0 from Elasticity.euclideanRealFinTwo_ext (by simp) (by simp),
    map_zero]

private lemma curl3DC_liftTEzElectric3DC {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : Vec3R} (hE : DifferentiableAt ℝ E (projXY x)) :
    curl3DC (liftTEzElectric3DC E) x = ![0, 0, Elasticity.planarCurl E (projXY x)] := by
  ext i; fin_cases i
  · simp [curl3DC_apply_zero, liftTEzElectric3DC_apply_two, liftTEzElectric3DC_apply_one,
      partialDerivC_comp_projXY_two (hE.coord 1)]
  · simp [curl3DC_apply_one, liftTEzElectric3DC_apply_zero, liftTEzElectric3DC_apply_two,
      partialDerivC_comp_projXY_two (hE.coord 0)]
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, liftTEzElectric3DC_apply_one,
      liftTEzElectric3DC_apply_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      partialDerivC_comp_projXY_zero (hE.coord 1), partialDerivC_comp_projXY_one (hE.coord 0),
      Elasticity.planarCurl_def]

private lemma curl3DC_liftTEzMagnetic3DC {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : Vec3R} (hH : DifferentiableAt ℝ H (projXY x)) :
    curl3DC (liftTEzMagnetic3DC H) x =
      ![Elasticity.planarRotGrad H (projXY x) 0, Elasticity.planarRotGrad H (projXY x) 1, 0] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, liftTEzMagnetic3DC_apply_two,
      liftTEzMagnetic3DC_apply_one, partialDerivC_const, sub_zero, Matrix.cons_val_zero,
      partialDerivC_comp_projXY_one hH, Elasticity.planarRotGrad_zero_apply]
  · simp only [Fin.mk_one, curl3DC_apply_one, liftTEzMagnetic3DC_apply_zero,
      liftTEzMagnetic3DC_apply_two, partialDerivC_const, zero_sub, Matrix.cons_val_one,
      Matrix.cons_val_zero, partialDerivC_comp_projXY_zero hH, Elasticity.planarRotGrad_one_apply]
  · simp [curl3DC_apply_two, liftTEzMagnetic3DC_apply_one, liftTEzMagnetic3DC_apply_zero]

/-- **Exact 2D--3D Maxwell Bridge**: for fields `E, H` differentiable on an open planar domain `U`,
`(E, H)` solves the 2D $\mathrm{TE}_z$ system (`e^{+jωt}` convention) with `(ε, μ₀, J, ω)` on `U`
if and only if its $z$-invariant 3D lift solves `SatisfiesComplexMaxwellEquations` on
`{x : Vec3R | projXY x ∈ U}` with scalar material tensors `ε • I`, `μ₀ • I`, current
`liftTEzElectric3DC J`, and frequency `-ω` (matching the opposite sign convention `e^{-iωt}`). -/
theorem satisfiesTEzMaxwell_iff_satisfiesComplexMaxwellEquations
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ : ℝ}
    {J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {ω : ℝ}
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE : DifferentiableOn ℝ E U) (hH : DifferentiableOn ℝ H U) :
    SatisfiesTEzMaxwell U ε μ₀ J ω E H ↔
      SatisfiesComplexMaxwellEquations {x : Vec3R | projXY x ∈ U}
        (fun x ↦ ε (projXY x) • 1) (fun _ ↦ (μ₀ : ℂ) • 1)
        (liftTEzElectric3DC J) (-ω) (liftTEzElectric3DC E) (liftTEzMagnetic3DC H) := by
  constructor
  · intro hmax x hx
    have hEx := hE.differentiableAt (hU.mem_nhds hx)
    have hHx := hH.differentiableAt (hU.mem_nhds hx)
    obtain ⟨hfar, hamp⟩ := hmax (projXY x) hx
    constructor
    · rw [curl3DC_liftTEzElectric3DC hEx, hfar]
      ext i; fin_cases i <;>
        simp [Matrix.smul_mulVec, Matrix.one_mulVec, liftTEzMagnetic3DC_def]
      ring
    · rw [curl3DC_liftTEzMagnetic3DC hHx, hamp]
      ext i; fin_cases i <;>
        simp [Matrix.smul_mulVec, Matrix.one_mulVec, liftTEzElectric3DC_def] <;> ring
  · intro hmax3 x hx
    let x3 : Vec3R := ![x 0, x 1, 0]
    have hproj : projXY x3 = x := Elasticity.euclideanRealFinTwo_ext rfl rfl
    have hx3 : x3 ∈ {y : Vec3R | projXY y ∈ U} := by simpa [hproj] using hx
    obtain ⟨hfar3, hamp3⟩ := hmax3 x3 hx3
    rw [curl3DC_liftTEzElectric3DC (hE.differentiableAt (hU.mem_nhds hx3))] at hfar3
    rw [curl3DC_liftTEzMagnetic3DC (hH.differentiableAt (hU.mem_nhds hx3))] at hamp3
    constructor
    · have h2 := congr_fun hfar3 2
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, liftTEzMagnetic3DC_apply_two, smul_eq_mul,
        Complex.ofReal_neg, hproj] at h2
      linear_combination h2
    · apply Elasticity.euclideanFinTwo_ext
      · have h0 := congr_fun hamp3 0
        simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, Matrix.smul_mulVec,
          Matrix.one_mulVec, liftTEzElectric3DC_apply_zero, smul_eq_mul, Complex.ofReal_neg,
          PiLp.add_apply, PiLp.smul_apply, hproj] at h0 ⊢
        linear_combination h0
      · have h1 := congr_fun hamp3 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
          Matrix.smul_mulVec, Matrix.one_mulVec, liftTEzElectric3DC_apply_one, smul_eq_mul,
          Complex.ofReal_neg, PiLp.add_apply, PiLp.smul_apply, hproj] at h1 ⊢
        linear_combination h1

/-- Additivity of `SatisfiesTEzMaxwell` on an open set `U` for differentiable field pairs. -/
theorem satisfiesTEzMaxwell_add {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {J₁ J₂ E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE₁ : DifferentiableOn ℝ E₁ U) (hE₂ : DifferentiableOn ℝ E₂ U)
    (hH₁ : DifferentiableOn ℝ H₁ U) (hH₂ : DifferentiableOn ℝ H₂ U)
    (h₁ : SatisfiesTEzMaxwell U ε μ₀ J₁ ω E₁ H₁)
    (h₂ : SatisfiesTEzMaxwell U ε μ₀ J₂ ω E₂ H₂) :
    SatisfiesTEzMaxwell U ε μ₀ (J₁ + J₂) ω (E₁ + E₂) (H₁ + H₂) := by
  intro x hx
  obtain ⟨hf₁, ha₁⟩ := h₁ x hx
  obtain ⟨hf₂, ha₂⟩ := h₂ x hx
  refine ⟨?_, ?_⟩
  · change Elasticity.planarCurl (fun y ↦ E₁ y + E₂ y) x = _
    rw [Elasticity.planarCurl_add (hE₁.differentiableAt (hU.mem_nhds hx))
      (hE₂.differentiableAt (hU.mem_nhds hx)), hf₁, hf₂, Pi.add_apply]; ring
  · change Elasticity.planarRotGrad (fun y ↦ H₁ y + H₂ y) x = _
    rw [Elasticity.planarRotGrad_add (hH₁.differentiableAt (hU.mem_nhds hx))
      (hH₂.differentiableAt (hU.mem_nhds hx)), ha₁, ha₂]
    apply Elasticity.euclideanFinTwo_ext <;>
      simp only [Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Subtractivity of `SatisfiesTEzMaxwell` on an open set `U` for differentiable field pairs. -/
theorem satisfiesTEzMaxwell_sub {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {J₁ J₂ E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE₁ : DifferentiableOn ℝ E₁ U) (hE₂ : DifferentiableOn ℝ E₂ U)
    (hH₁ : DifferentiableOn ℝ H₁ U) (hH₂ : DifferentiableOn ℝ H₂ U)
    (h₁ : SatisfiesTEzMaxwell U ε μ₀ J₁ ω E₁ H₁)
    (h₂ : SatisfiesTEzMaxwell U ε μ₀ J₂ ω E₂ H₂) :
    SatisfiesTEzMaxwell U ε μ₀ (J₁ - J₂) ω (E₁ - E₂) (H₁ - H₂) := by
  intro x hx
  obtain ⟨hf₁, ha₁⟩ := h₁ x hx
  obtain ⟨hf₂, ha₂⟩ := h₂ x hx
  refine ⟨?_, ?_⟩
  · change Elasticity.planarCurl (fun y ↦ E₁ y - E₂ y) x = _
    rw [Elasticity.planarCurl_sub (hE₁.differentiableAt (hU.mem_nhds hx))
      (hE₂.differentiableAt (hU.mem_nhds hx)), hf₁, hf₂, Pi.sub_apply]; ring
  · change Elasticity.planarRotGrad (fun y ↦ H₁ y - H₂ y) x = _
    rw [Elasticity.planarRotGrad_sub (hH₁.differentiableAt (hU.mem_nhds hx))
      (hH₂.differentiableAt (hU.mem_nhds hx)), ha₁, ha₂]
    apply Elasticity.euclideanFinTwo_ext <;>
      simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      ring

/-- Complex scalar linearity of `SatisfiesTEzMaxwell`. -/
theorem satisfiesTEzMaxwell_smul {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {J E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ} (c : ℂ)
    (h : SatisfiesTEzMaxwell U ε μ₀ J ω E H) :
    SatisfiesTEzMaxwell U ε μ₀ (c • J) ω (c • E) (c • H) := by
  intro x hx
  obtain ⟨hf, ha⟩ := h x hx
  refine ⟨?_, ?_⟩
  · change Elasticity.planarCurl (fun y ↦ c • E y) x = _
    rw [Elasticity.planarCurl_const_smul, hf, Pi.smul_apply, smul_eq_mul]; ring
  · change Elasticity.planarRotGrad (fun y ↦ c * H y) x = _
    rw [Elasticity.planarRotGrad_const_mul, ha]
    apply Elasticity.euclideanFinTwo_ext <;>
      simp only [Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

end TEzMaxwellSystem

/-! ### Boundary Normal Electric Field from Tangential Magnetic Derivative -/

section BoundaryNormalElectric

/-- Coordinatewise embedding `(v₀, v₁) ↦ (v₀, v₁)` from `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℂ (Fin 2)`. -/
def realVecToComplex2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk (v 0 : ℂ) (v 1 : ℂ)
lemma realVecToComplex2_def (v : EuclideanSpace ℝ (Fin 2)) :
    realVecToComplex2 v = Elasticity.planarVecMk (v 0 : ℂ) (v 1 : ℂ) := rfl
@[simp, grind =] lemma realVecToComplex2_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    realVecToComplex2 v i = (v i : ℂ) := by fin_cases i <;> rfl
@[simp, grind =] lemma realVecToComplex2_zero : realVecToComplex2 0 = 0 :=
  Elasticity.euclideanFinTwo_ext (by simp) (by simp)

/-- **Normal Electric Field from Tangential Magnetic Derivative**: for a source-free
$\mathrm{TE}_z$ solution `(E, H)` at `x ∈ U` with `ω ≠ 0` and `ε x ≠ 0`, and any planar direction
`ν ∈ ℝ²`, `E(x) · ν = (i ω ε(x))⁻¹ ∂_t H(x)`, where `∂_t = ∂_{ν^⊥}` is the counterclockwise
tangential derivative. -/
theorem planarBilinDot_normal_eq_tangentialDerivScalar_magnetic
    {U : Set (EuclideanSpace ℝ (Fin 2))} {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hmax : SatisfiesTEzMaxwell U ε μ₀ 0 ω E H)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (hω : ω ≠ 0) (hε : ε x ≠ 0) (ν : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarBilinDot (E x) (realVecToComplex2 ν) =
      (Complex.I * (ω : ℂ) * ε x)⁻¹ * Elasticity.tangentialDerivScalar ν H x := by
  have hamp := (hmax x hx).2
  have h0 : Elasticity.planarPartial 1 H x = Complex.I * (ω : ℂ) * ε x * E x 0 := by
    simpa [Elasticity.planarRotGrad_zero_apply] using
      congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hamp
  have h1 : -Elasticity.planarPartial 0 H x = Complex.I * (ω : ℂ) * ε x * E x 1 := by
    simpa [Elasticity.planarRotGrad_one_apply] using
      congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hamp
  have hcoeff : Complex.I * (ω : ℂ) * ε x ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)) hε
  have htan : Elasticity.tangentialDerivScalar ν H x =
      Complex.I * (ω : ℂ) * ε x * Elasticity.planarBilinDot (E x) (realVecToComplex2 ν) := by
    rw [Elasticity.tangentialDerivScalar_eq, Elasticity.planarBilinDot_def,
      realVecToComplex2_apply, realVecToComplex2_apply]
    linear_combination (ν 0 : ℂ) * h0 + (ν 1 : ℂ) * h1
  rw [htan, inv_mul_cancel_left₀ hcoeff]

/-- Specialization of `planarBilinDot_normal_eq_tangentialDerivScalar_magnetic` to the outward unit
normal `TauCeti.PDE.boundaryOutwardUnitNormal Ω x` of a planar domain `Ω`. -/
theorem planarBilinDot_boundaryOutwardUnitNormal_eq_tangentialDerivScalar_magnetic
    {U Ω : Set (EuclideanSpace ℝ (Fin 2))} {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hmax : SatisfiesTEzMaxwell U ε μ₀ 0 ω E H)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (hω : ω ≠ 0) (hε : ε x ≠ 0) :
    Elasticity.planarBilinDot (E x)
        (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) =
      (Complex.I * (ω : ℂ) * ε x)⁻¹ *
        Elasticity.tangentialDerivScalar (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) H x :=
  planarBilinDot_normal_eq_tangentialDerivScalar_magnetic hmax hx hω hε
    (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)

/-- Two scalar fields that are differentiable at a boundary point `x ∈ frontier Ω` of a compact
smooth planar domain `Ω` and agree along `frontier Ω` have equal tangential derivatives at `x`. -/
theorem tangentialDerivScalar_eq_of_eq_on_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier Ω) (hH₁ : DifferentiableAt ℝ H₁ x) (hH₂ : DifferentiableAt ℝ H₂ x)
    (heq : ∀ y ∈ frontier Ω, H₁ y = H₂ y) :
    Elasticity.tangentialDerivScalar (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) H₁ x =
      Elasticity.tangentialDerivScalar (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) H₂ x := by
  have hx_int : x ∈ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
  have hin := TauCeti.PDE.hasInwardUnitNormalAt_boundaryInwardUnitNormal (n := 2) le_rfl
    hΩ.isSmoothBoundedDomain_interior hx_int
  have htan := (TauCeti.PDE.hasInwardUnitNormalAt_iff.mp hin).2.2.2
  set ν := TauCeti.PDE.boundaryOutwardUnitNormal Ω x
  have horth : inner ℝ (Elasticity.orthogVec ν) (TauCeti.PDE.boundaryInwardUnitNormal Ω x) = 0 := by
    rw [← TauCeti.PDE.neg_boundaryOutwardUnitNormal, inner_neg_right, real_inner_comm]
    simp [ν]
  obtain ⟨γ, hγ0, hγderiv, hγfr⟩ := htan (Elasticity.orthogVec ν) horth
  have hcomp₁ : HasDerivAt (fun r ↦ H₁ (γ r)) (fderiv ℝ H₁ x (Elasticity.orthogVec ν)) 0 := by
    have h1 := (hγ0 ▸ hH₁.hasFDerivAt).comp_hasDerivAt 0 hγderiv
    rw [hγ0] at h1
    exact h1
  have hcomp₂ : HasDerivAt (fun r ↦ H₂ (γ r)) (fderiv ℝ H₂ x (Elasticity.orthogVec ν)) 0 := by
    have h2 := (hγ0 ▸ hH₂.hasFDerivAt).comp_hasDerivAt 0 hγderiv
    rw [hγ0] at h2
    exact h2
  have hev : (fun r ↦ H₁ (γ r)) =ᶠ[𝓝 (0 : ℝ)] (fun r ↦ H₂ (γ r)) :=
    hγfr.mono fun r hr ↦ heq (γ r) (hΩ.frontier_interior ▸ hr)
  have hd_eq : deriv (fun r ↦ H₁ (γ r)) 0 = deriv (fun r ↦ H₂ (γ r)) 0 := hev.deriv_eq
  rw [hcomp₁.deriv, hcomp₂.deriv] at hd_eq
  simpa [Elasticity.tangentialDerivScalar_def, Elasticity.normalDerivScalar_def, ν] using hd_eq

/-- **Normal Electric Displacement Continuity across a Smooth Dielectric Interface**: if
`(E_air, H_air)` and `(E_die, H_die)` solve the source-free $\mathrm{TE}_z$ equations at a boundary
point `x ∈ frontier Ω` with permittivities `ε₀` and `ε_d` (`ω ≠ 0`, `ε₀ ≠ 0`, `ε_d ≠ 0`), and the
magnetic traces coincide along `frontier Ω`, then `ε₀ (E_air(x) · ν) = ε_d (E_die(x) · ν)`. -/
theorem normal_displacement_continuity_of_magnetic_trace
    {Ω U_air U_die : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {ε₀ ε_d : ℂ} {μ₀ ω : ℝ}
    {E_air E_die : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H_air H_die : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier Ω)
    (hx_air : x ∈ U_air) (hx_die : x ∈ U_die)
    (hH_air : DifferentiableAt ℝ H_air x) (hH_die : DifferentiableAt ℝ H_die x)
    (hmax_air : SatisfiesTEzMaxwell U_air (fun _ ↦ ε₀) μ₀ 0 ω E_air H_air)
    (hmax_die : SatisfiesTEzMaxwell U_die (fun _ ↦ ε_d) μ₀ 0 ω E_die H_die)
    (htrace : ∀ y ∈ frontier Ω, H_air y = H_die y)
    (hω : ω ≠ 0) (hε₀ : ε₀ ≠ 0) (hε_d : ε_d ≠ 0) :
    ε₀ * Elasticity.planarBilinDot (E_air x)
        (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) =
      ε_d * Elasticity.planarBilinDot (E_die x)
        (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) := by
  have hair := planarBilinDot_boundaryOutwardUnitNormal_eq_tangentialDerivScalar_magnetic
    (Ω := Ω) hmax_air hx_air hω hε₀
  have hdie := planarBilinDot_boundaryOutwardUnitNormal_eq_tangentialDerivScalar_magnetic
    (Ω := Ω) hmax_die hx_die hω hε_d
  have htan := tangentialDerivScalar_eq_of_eq_on_frontier hΩ hx hH_air hH_die htrace
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [hair, hdie, htan]; field_simp [hIω, hε₀, hε_d]

end BoundaryNormalElectric

/-! ### Piecewise Metasurface Permittivity and Volume Equivalence Source -/

section VolumeEquivalence

/-- Piecewise-constant permittivity profile of an `N`-meta-atom metasurface with background
permittivity `ε₀`, meta-atom permittivities `ε i`, and cross-sections `Ω i`. -/
def metasurfacePermittivity {N : ℕ} (ε₀ : ℂ) (ε : Fin N → ℂ)
    (Ω : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : ℂ := by
  classical
  exact ε₀ + ∑ i : Fin N, if x ∈ Ω i then (ε i - ε₀) else 0

lemma metasurfacePermittivity_def {N : ℕ} (ε₀ : ℂ) (ε : Fin N → ℂ)
    (Ω : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    metasurfacePermittivity ε₀ ε Ω x =
      by classical exact ε₀ + ∑ i : Fin N, if x ∈ Ω i then (ε i - ε₀) else 0 := rfl

/-- Inside the `i`-th meta-atom of a pairwise-disjoint metasurface, `metasurfacePermittivity`
equals `ε i`. -/
theorem metasurfacePermittivity_of_mem {N : ℕ} {ε₀ : ℂ} {ε : Fin N → ℂ}
    {Ω : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise fun i j ↦ Disjoint (Ω i) (Ω j))
    {i : Fin N} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω i) :
    metasurfacePermittivity ε₀ ε Ω x = ε i := by
  classical
  rw [metasurfacePermittivity_def, Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hji
    simp [Disjoint.notMem_of_mem_left (hdisj hji.symm) hx]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Outside all meta-atoms, `metasurfacePermittivity` equals the background permittivity `ε₀`. -/
theorem metasurfacePermittivity_of_notMem {N : ℕ} {ε₀ : ℂ} {ε : Fin N → ℂ}
    {Ω : Fin N → Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i : Fin N, x ∉ Ω i) :
    metasurfacePermittivity ε₀ ε Ω x = ε₀ := by
  classical
  rw [metasurfacePermittivity_def]; simp [hx]

/-- Added-material perturbation region `χ_a = Ω' \ Ω`. -/
def perturbationRegionA (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω' \ Ω
lemma perturbationRegionA_def (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))) :
    perturbationRegionA Ω Ω' = Ω' \ Ω := rfl
@[simp, grind =] lemma mem_perturbationRegionA {Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ perturbationRegionA Ω Ω' ↔ x ∈ Ω' ∧ x ∉ Ω := Iff.rfl

/-- Removed-material perturbation region `χ_b = Ω \ Ω'`. -/
def perturbationRegionB (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω \ Ω'
lemma perturbationRegionB_def (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))) :
    perturbationRegionB Ω Ω' = Ω \ Ω' := rfl
@[simp, grind =] lemma mem_perturbationRegionB {Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ perturbationRegionB Ω Ω' ↔ x ∈ Ω ∧ x ∉ Ω' := Iff.rfl

/-- Volume equivalence electric current density `J_eq` induced by perturbing a single meta-atom
cross-section from `Ω_i` to `Ω_i'` with permittivity contrast `ε_i - ε₀`:
`i ω (ε_i - ε₀) E_f'` on `Ω_i' \ Ω_i`, `-i ω (ε_i - ε₀) E_f'` on `Ω_i \ Ω_i'`, and `0`
elsewhere. -/
def equivCurrentSource (ω : ℝ) (ε₀ ε_i : ℂ) (Ω_i Ω_i' : Set (EuclideanSpace ℝ (Fin 2)))
    (E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := by
  classical
  exact if x ∈ perturbationRegionA Ω_i Ω_i' then
      (Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' x
    else if x ∈ perturbationRegionB Ω_i Ω_i' then
      -(Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' x
    else 0

lemma equivCurrentSource_def (ω : ℝ) (ε₀ ε_i : ℂ) (Ω_i Ω_i' : Set (EuclideanSpace ℝ (Fin 2)))
    (E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f' x =
      by classical
         exact if x ∈ perturbationRegionA Ω_i Ω_i' then
             (Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' x
           else if x ∈ perturbationRegionB Ω_i Ω_i' then
             -(Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' x
           else 0 := rfl

lemma equivCurrentSource_of_mem_A (ω : ℝ) (ε₀ ε_i : ℂ)
    {Ω_i Ω_i' : Set (EuclideanSpace ℝ (Fin 2))}
    (E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ perturbationRegionA Ω_i Ω_i') :
    equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f' x =
      (Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' x := by
  classical
  simp [equivCurrentSource_def, hx]

lemma equivCurrentSource_of_mem_B (ω : ℝ) (ε₀ ε_i : ℂ)
    {Ω_i Ω_i' : Set (EuclideanSpace ℝ (Fin 2))}
    (E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ perturbationRegionB Ω_i Ω_i') :
    equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f' x =
      -(Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' x := by
  classical
  have hnotA : x ∉ perturbationRegionA Ω_i Ω_i' := fun hA ↦ hA.2 hx.1
  simp [equivCurrentSource_def, hnotA, hx]

lemma equivCurrentSource_of_notMem (ω : ℝ) (ε₀ ε_i : ℂ)
    {Ω_i Ω_i' : Set (EuclideanSpace ℝ (Fin 2))}
    (E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hA : x ∉ perturbationRegionA Ω_i Ω_i')
    (hB : x ∉ perturbationRegionB Ω_i Ω_i') :
    equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f' x = 0 := by
  classical
  simp [equivCurrentSource_def, hA, hB]

private lemma metasurfacePermittivity_sub_single {N : ℕ} (ε₀ : ℂ) (ε : Fin N → ℂ)
    {Ω Ω' : Fin N → Set (EuclideanSpace ℝ (Fin 2))} {i : Fin N}
    (hother : ∀ k ≠ i, Ω' k = Ω k) (x : EuclideanSpace ℝ (Fin 2)) :
    metasurfacePermittivity ε₀ ε Ω' x - metasurfacePermittivity ε₀ ε Ω x =
      by classical
         exact if x ∈ perturbationRegionA (Ω i) (Ω' i) then ε i - ε₀
           else if x ∈ perturbationRegionB (Ω i) (Ω' i) then -(ε i - ε₀)
           else 0 := by
  classical
  rw [metasurfacePermittivity_def, metasurfacePermittivity_def, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · by_cases hx' : x ∈ Ω' i <;> by_cases hx : x ∈ Ω i <;>
      simp [mem_perturbationRegionA, mem_perturbationRegionB, hx', hx]
  · intro k _ hki; rw [hother k hki, sub_self]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Volume Equivalence Principle for Single-Meta-Atom Perturbation**: if `(E_f, H_f)` and
`(E_f', H_f')` are differentiable $\mathrm{TE}_z$ solutions on an open set `U` for the same
incident current `J_inc` in metasurface geometries `Ω` and `Ω'` differing only at scatterer `i`,
then the field difference `(E_f' - E_f, H_f' - H_f)` solves the $\mathrm{TE}_z$ Maxwell system in
the unperturbed medium `Ω` driven by `equivCurrentSource ω ε₀ (ε i) (Ω i) (Ω' i) E_f'`. -/
theorem satisfiesTEzMaxwell_sub_equivCurrentSource {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {ε₀ : ℂ} {ε : Fin N → ℂ} {μ₀ ω : ℝ}
    {Ω Ω' : Fin N → Set (EuclideanSpace ℝ (Fin 2))} {i : Fin N}
    (hother : ∀ k ≠ i, Ω' k = Ω k)
    {J_inc E_f E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H_f H_f' : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hEf : DifferentiableOn ℝ E_f U) (hEf' : DifferentiableOn ℝ E_f' U)
    (hHf : DifferentiableOn ℝ H_f U) (hHf' : DifferentiableOn ℝ H_f' U)
    (hsol : SatisfiesTEzMaxwell U (metasurfacePermittivity ε₀ ε Ω) μ₀ J_inc ω E_f H_f)
    (hsol' : SatisfiesTEzMaxwell U (metasurfacePermittivity ε₀ ε Ω') μ₀ J_inc ω E_f' H_f') :
    SatisfiesTEzMaxwell U (metasurfacePermittivity ε₀ ε Ω) μ₀
      (equivCurrentSource ω ε₀ (ε i) (Ω i) (Ω' i) E_f') ω (E_f' - E_f) (H_f' - H_f) := by
  intro x hx
  obtain ⟨hf, ha⟩ := hsol x hx
  obtain ⟨hf', ha'⟩ := hsol' x hx
  refine ⟨?_, ?_⟩
  · change Elasticity.planarCurl (fun y ↦ E_f' y - E_f y) x = _
    rw [Elasticity.planarCurl_sub (hEf'.differentiableAt (hU.mem_nhds hx))
      (hEf.differentiableAt (hU.mem_nhds hx)), hf', hf, Pi.sub_apply]; ring
  · change Elasticity.planarRotGrad (fun y ↦ H_f' y - H_f y) x = _
    rw [Elasticity.planarRotGrad_sub (hHf'.differentiableAt (hU.mem_nhds hx))
      (hHf.differentiableAt (hU.mem_nhds hx)), ha', ha]
    have hJe : equivCurrentSource ω ε₀ (ε i) (Ω i) (Ω' i) E_f' x =
        (Complex.I * (ω : ℂ) *
          (metasurfacePermittivity ε₀ ε Ω' x - metasurfacePermittivity ε₀ ε Ω x)) • E_f' x := by
      classical
      rw [equivCurrentSource_def, metasurfacePermittivity_sub_single ε₀ ε hother x]
      split_ifs
      · rfl
      · rw [mul_neg, neg_smul]
      · simp
    rw [hJe]
    apply Elasticity.euclideanFinTwo_ext <;>
      simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      ring

end VolumeEquivalence

/-! ### Lorentz Reciprocity Theorem (PDE Gauss--Green and Green-Kernel Forms) -/

section LorentzReciprocity

/-- Planar Lorentz reciprocity current vector `(E₁ × H₂ - E₂ × H₁)_{xy}` for two $\mathrm{TE}_z$
field pairs `(E₁, H₁)` and `(E₂, H₂)`:
`(E₁,₁ H₂ - E₂,₁ H₁, -E₁,₀ H₂ + E₂,₀ H₁)`. -/
def tezReciprocityVec
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk
    (E₁ x 1 * H₂ x - E₂ x 1 * H₁ x) (-E₁ x 0 * H₂ x + E₂ x 0 * H₁ x)
lemma tezReciprocityVec_def
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tezReciprocityVec E₁ E₂ H₁ H₂ x = Elasticity.planarVecMk
      (E₁ x 1 * H₂ x - E₂ x 1 * H₁ x) (-E₁ x 0 * H₂ x + E₂ x 0 * H₁ x) := rfl
@[simp, grind =] lemma tezReciprocityVec_zero_apply
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tezReciprocityVec E₁ E₂ H₁ H₂ x 0 = E₁ x 1 * H₂ x - E₂ x 1 * H₁ x := rfl
@[simp, grind =] lemma tezReciprocityVec_one_apply
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tezReciprocityVec E₁ E₂ H₁ H₂ x 1 = -E₁ x 0 * H₂ x + E₂ x 0 * H₁ x := rfl

/-- Normal contraction of `tezReciprocityVec` along a real vector `ν ∈ ℝ²` equals the tangential
bilinear flux `(E₁ · ν^⊥) H₂ - (E₂ · ν^⊥) H₁`. -/
theorem planarBilinDot_tezReciprocityVec_real
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ν x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarBilinDot (tezReciprocityVec E₁ E₂ H₁ H₂ x) (realVecToComplex2 ν) =
      Elasticity.planarBilinDot (E₁ x) (realVecToComplex2 (Elasticity.orthogVec ν)) * H₂ x -
        Elasticity.planarBilinDot (E₂ x) (realVecToComplex2 (Elasticity.orthogVec ν)) * H₁ x := by
  simp only [Elasticity.planarBilinDot_def, tezReciprocityVec_zero_apply,
    tezReciprocityVec_one_apply, realVecToComplex2_apply, Elasticity.orthogVec_zero_apply,
    Elasticity.orthogVec_one_apply, Complex.ofReal_neg]; ring

/-- **Pointwise Lorentz Reciprocity Divergence Identity**: for two differentiable $\mathrm{TE}_z$
solutions `(E₁, H₁)` and `(E₂, H₂)` in the same medium `(ε, μ₀, ω)` driven by `J₁` and `J₂`,
`div (tezReciprocityVec E₁ E₂ H₁ H₂)(x) = J₁(x) · E₂(x) - J₂(x) · E₁(x)`. -/
theorem planarDiv_tezReciprocityVec {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {J₁ J₂ E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (hE₁ : DifferentiableAt ℝ E₁ x) (hE₂ : DifferentiableAt ℝ E₂ x)
    (hH₁ : DifferentiableAt ℝ H₁ x) (hH₂ : DifferentiableAt ℝ H₂ x)
    (h₁ : SatisfiesTEzMaxwell U ε μ₀ J₁ ω E₁ H₁)
    (h₂ : SatisfiesTEzMaxwell U ε μ₀ J₂ ω E₂ H₂) :
    Elasticity.planarDiv (tezReciprocityVec E₁ E₂ H₁ H₂) x =
      Elasticity.planarBilinDot (J₁ x) (E₂ x) - Elasticity.planarBilinDot (J₂ x) (E₁ x) := by
  obtain ⟨hf₁, ha₁⟩ := h₁ x hx
  obtain ⟨hf₂, ha₂⟩ := h₂ x hx
  have h1_eq : (fun y ↦ tezReciprocityVec E₁ E₂ H₁ H₂ y 1) =
      fun y ↦ -(E₁ y 0 * H₂ y) + E₂ y 0 * H₁ y := by ext y; simp [tezReciprocityVec_one_apply]
  rw [Elasticity.planarDiv_def, show (fun y ↦ tezReciprocityVec E₁ E₂ H₁ H₂ y 0) =
      fun y ↦ E₁ y 1 * H₂ y - E₂ y 1 * H₁ y from rfl, h1_eq,
    Elasticity.planarPartial_sub 0 ((hE₁.coord 1).fun_mul hH₂) ((hE₂.coord 1).fun_mul hH₁),
    Elasticity.planarPartial_add 1 ((hE₁.coord 0).fun_mul hH₂).fun_neg
      ((hE₂.coord 0).fun_mul hH₁),
    Elasticity.planarPartial_neg,
    Elasticity.planarPartial_mul 0 (hE₁.coord 1) hH₂,
    Elasticity.planarPartial_mul 0 (hE₂.coord 1) hH₁,
    Elasticity.planarPartial_mul 1 (hE₁.coord 0) hH₂,
    Elasticity.planarPartial_mul 1 (hE₂.coord 0) hH₁]
  have ha₁0 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) ha₁
  have ha₁1 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) ha₁
  have ha₂0 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) ha₂
  have ha₂1 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) ha₂
  simp only [Elasticity.planarRotGrad_zero_apply, Elasticity.planarRotGrad_one_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha₁0 ha₁1 ha₂0 ha₂1
  rw [Elasticity.planarCurl_def] at hf₁ hf₂
  rw [Elasticity.planarBilinDot_def, Elasticity.planarBilinDot_def]
  linear_combination H₂ x * hf₁ - H₁ x * hf₂ + E₂ x 0 * ha₁0 + E₂ x 1 * ha₁1 -
    E₁ x 0 * ha₂0 - E₁ x 1 * ha₂1

private def realPartVec2CLM : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Elasticity.planarRealVecMk (v 0).re (v 1).re
      map_add' := fun u v ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
      map_smul' := fun c v ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp) }

private def imagPartVec2CLM : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Elasticity.planarRealVecMk (v 0).im (v 1).im
      map_add' := fun u v ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
      map_smul' := fun c v ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp) }

private lemma divVec_realPartVec2 {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x) :
    TauCeti.PDE.divVec (fun y ↦ realPartVec2CLM (F y)) x = (Elasticity.planarDiv F x).re := by
  have hre : DifferentiableAt ℝ (fun y ↦ realPartVec2CLM (F y)) x :=
    realPartVec2CLM.differentiableAt.comp x hF
  rw [TauCeti.PDE.divVec_eq_sum_single hre, Fin.sum_univ_two, Elasticity.planarDiv_def,
    Complex.add_re]
  have hc : ∀ j : Fin 2, fderiv ℝ (fun y ↦ realPartVec2CLM (F y) j) x (EuclideanSpace.single j 1) =
      (Elasticity.planarPartial j (fun y ↦ F y j) x).re := fun j ↦ by
    have hcomp : HasFDerivAt (fun y ↦ (F y j).re)
        (Complex.reCLM.comp (fderiv ℝ (fun y ↦ F y j) x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hF.coord j).hasFDerivAt
    have heq : (fun y ↦ realPartVec2CLM (F y) j) = fun y ↦ (F y j).re := by
      ext y; fin_cases j <;> rfl
    rw [heq, hcomp.fderiv, Elasticity.planarPartial_def, Elasticity.planarBasis_def]; rfl
  rw [hc 0, hc 1]

private lemma divVec_imagPartVec2 {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x) :
    TauCeti.PDE.divVec (fun y ↦ imagPartVec2CLM (F y)) x = (Elasticity.planarDiv F x).im := by
  have him : DifferentiableAt ℝ (fun y ↦ imagPartVec2CLM (F y)) x :=
    imagPartVec2CLM.differentiableAt.comp x hF
  rw [TauCeti.PDE.divVec_eq_sum_single him, Fin.sum_univ_two, Elasticity.planarDiv_def,
    Complex.add_im]
  have hc : ∀ j : Fin 2, fderiv ℝ (fun y ↦ imagPartVec2CLM (F y) j) x (EuclideanSpace.single j 1) =
      (Elasticity.planarPartial j (fun y ↦ F y j) x).im := fun j ↦ by
    have hcomp : HasFDerivAt (fun y ↦ (F y j).im)
        (Complex.imCLM.comp (fderiv ℝ (fun y ↦ F y j) x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hF.coord j).hasFDerivAt
    have heq : (fun y ↦ imagPartVec2CLM (F y) j) = fun y ↦ (F y j).im := by
      ext y; fin_cases j <;> rfl
    rw [heq, hcomp.fderiv, Elasticity.planarPartial_def, Elasticity.planarBasis_def]; rfl
  rw [hc 0, hc 1]

private lemma inner_realPartVec2_eq_re (w : EuclideanSpace ℂ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 2)) :
    ⟪realPartVec2CLM w, ν⟫_ℝ = (Elasticity.planarBilinDot w (realVecToComplex2 ν)).re := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Elasticity.planarBilinDot_def]
  simp only [RCLike.inner_apply, conj_trivial, realVecToComplex2_apply,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  change ν 0 * (w 0).re + ν 1 * (w 1).re = _; ring

private lemma inner_imagPartVec2_eq_im (w : EuclideanSpace ℂ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 2)) :
    ⟪imagPartVec2CLM w, ν⟫_ℝ = (Elasticity.planarBilinDot w (realVecToComplex2 ν)).im := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Elasticity.planarBilinDot_def]
  simp only [RCLike.inner_apply, conj_trivial, realVecToComplex2_apply,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  change ν 0 * (w 0).im + ν 1 * (w 1).im = _; ring

private lemma contDiffOn_tezReciprocityVec {W : Set (EuclideanSpace ℝ (Fin 2))}
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE₁ : ContDiffOn ℝ 1 E₁ W) (hE₂ : ContDiffOn ℝ 1 E₂ W)
    (hH₁ : ContDiffOn ℝ 1 H₁ W) (hH₂ : ContDiffOn ℝ 1 H₂ W) :
    ContDiffOn ℝ 1 (tezReciprocityVec E₁ E₂ H₁ H₂) W := by
  have hc : ∀ (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)),
      ContDiffOn ℝ 1 E W → ∀ i : Fin 2, ContDiffOn ℝ 1 (fun y ↦ E y i) W := fun E hE i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i).contDiff.comp_contDiffOn hE
  have hrep : tezReciprocityVec E₁ E₂ H₁ H₂ = fun x ↦
      (E₁ x 1 * H₂ x - E₂ x 1 * H₁ x) • Elasticity.planarVecMk 1 0 +
      (-E₁ x 0 * H₂ x + E₂ x 0 * H₁ x) • Elasticity.planarVecMk 0 1 := by
    ext x i; fin_cases i <;> simp [tezReciprocityVec_def]
  rw [hrep]
  exact ((((hc E₁ hE₁ 1).mul hH₂).sub ((hc E₂ hE₂ 1).mul hH₁)).smul contDiffOn_const).add
    (((((hc E₁ hE₁ 0).neg).mul hH₂).add ((hc E₂ hE₂ 0).mul hH₁)).smul contDiffOn_const)

private lemma integral_planarDiv_eq_surfaceIntegral {D W : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : TauCeti.PDE.IsCompactSmoothDomain D) (hW : IsOpen W) (hsub : D ⊆ W)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hF : ContDiffOn ℝ 1 F W) :
    ∫ x in D, Elasticity.planarDiv F x =
      ∫ x, Elasticity.planarBilinDot (F x)
        (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal D x))
        ∂TauCeti.PDE.surfaceMeasure D := by
  have hgg_re := TauCeti.PDE.gaussGreen_outward (n := 2) le_rfl hD hW hsub
    (realPartVec2CLM.contDiff.comp_contDiffOn hF)
  have hgg_im := TauCeti.PDE.gaussGreen_outward (n := 2) le_rfl hD hW hsub
    (imagPartVec2CLM.contDiff.comp_contDiffOn hF)
  have hdiv_re : ∀ x ∈ D, TauCeti.PDE.divVec (fun y ↦ realPartVec2CLM (F y)) x =
      (Elasticity.planarDiv F x).re := fun x hx ↦
    divVec_realPartVec2 ((hF.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx)))
  have hdiv_im : ∀ x ∈ D, TauCeti.PDE.divVec (fun y ↦ imagPartVec2CLM (F y)) x =
      (Elasticity.planarDiv F x).im := fun x hx ↦
    divVec_imagPartVec2 ((hF.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx)))
  have hcont_div : ContinuousOn (Elasticity.planarDiv F) D := by
    have hcomp : ∀ i : Fin 2, ContinuousOn (Elasticity.planarPartial i (fun y ↦ F y i)) W := by
      intro i
      have hci : ContDiffOn ℝ 1 (fun y ↦ F y i) W :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i).contDiff.comp_contDiffOn hF
      have hfd : ContinuousOn (fderiv ℝ (fun y ↦ F y i)) W :=
        (hci.continuousOn_fderivWithin hW.uniqueDiffOn le_rfl).congr fun x hx ↦
          (fderivWithin_of_isOpen hW hx).symm
      exact (hfd.clm_apply continuousOn_const).congr fun _ _ ↦ rfl
    rw [show Elasticity.planarDiv F = fun x ↦
        Elasticity.planarPartial 0 (fun y ↦ F y 0) x +
          Elasticity.planarPartial 1 (fun y ↦ F y 1) x from funext (Elasticity.planarDiv_def F)]
    exact ((hcomp 0).add (hcomp 1)).mono hsub
  have hint_vol : IntegrableOn (Elasticity.planarDiv F) D :=
    hcont_div.integrableOn_compact hD.isCompact
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure D) := by
    rw [← hD.surfaceMeasure_interior]
    exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure (n := 2) le_rfl
      hD.isSmoothBoundedDomain_interior
  obtain ⟨N, hN_cd, -, -, hN_eq⟩ := TauCeti.PDE.exists_smoothOutwardNormalExtension
    (n := 2) le_rfl hD.isSmoothBoundedDomain_interior
  have hcont_bd_N : ContinuousOn (fun x ↦ Elasticity.planarBilinDot (F x) (realVecToComplex2 (N x)))
      (frontier D) := by
    have hF_fr := hF.continuousOn.mono (hD.frontier_subset.trans hsub)
    have hN_fr : ContinuousOn N (frontier D) := hN_cd.continuous.continuousOn
    have hterm : ∀ i : Fin 2, ContinuousOn (fun x ↦ F x i * (N x i : ℂ)) (frontier D) := fun i ↦
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i).continuous.comp_continuousOn hF_fr)
        |>.mul (Complex.continuous_ofReal.comp_continuousOn
          ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).continuous.comp_continuousOn
            hN_fr))
    exact ((hterm 0).add (hterm 1)).congr fun x _ ↦ by
      simp [Elasticity.planarBilinDot_def, realVecToComplex2_apply]
  have hae_bd : (fun x ↦ Elasticity.planarBilinDot (F x)
      (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal D x))) =ᵐ[
      TauCeti.PDE.surfaceMeasure D]
      fun x ↦ Elasticity.planarBilinDot (F x) (realVecToComplex2 (N x)) := by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier D] with x hx
    rw [hN_eq x (hD.frontier_interior.symm ▸ hx)]
  have hint_surf : Integrable (fun x ↦ Elasticity.planarBilinDot (F x)
      (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal D x)))
      (TauCeti.PDE.surfaceMeasure D) := by
    obtain ⟨C, hC⟩ := (hD.isCompact.of_isClosed_subset isClosed_frontier
      hD.frontier_subset).exists_bound_of_continuousOn hcont_bd_N
    have haesm : AEStronglyMeasurable
        (fun x ↦ Elasticity.planarBilinDot (F x) (realVecToComplex2 (N x)))
        (TauCeti.PDE.surfaceMeasure D) := by
      rw [TauCeti.PDE.surfaceMeasure_def]
      exact hcont_bd_N.aestronglyMeasurable isClosed_frontier.measurableSet
    refine (Integrable.of_bound haesm C ?_).congr hae_bd.symm
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier D] with x hx
    exact hC x hx
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_vol,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_surf]
    change ∫ x in D, (Elasticity.planarDiv F x).re = _
    rw [← setIntegral_congr_fun hD.isClosed.measurableSet hdiv_re]
    change ∫ x in D, TauCeti.PDE.divVec (realPartVec2CLM ∘ F) x = _
    rw [hgg_re]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      inner_realPartVec2_eq_re (F x) (TauCeti.PDE.boundaryOutwardUnitNormal D x))
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_vol,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_surf]
    change ∫ x in D, (Elasticity.planarDiv F x).im = _
    rw [← setIntegral_congr_fun hD.isClosed.measurableSet hdiv_im]
    change ∫ x in D, TauCeti.PDE.divVec (imagPartVec2CLM ∘ F) x = _
    rw [hgg_im]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      inner_imagPartVec2_eq_im (F x) (TauCeti.PDE.boundaryOutwardUnitNormal D x))

/-- **Domain Lorentz Reciprocity Identity via Outward Gauss--Green**: for two $C^1$ $\mathrm{TE}_z$
solutions `(E₁, H₁)` and `(E₂, H₂)` on an open neighborhood `W` of a compact smooth planar domain
`D`, with integrable reaction densities `J₁ · E₂` and `J₂ · E₁` on `D`,
`(∫_D J₁ · E₂) - (∫_D J₂ · E₁) = ∫_{∂D} ((E₁ · i_t) H₂ - (E₂ · i_t) H₁) dσ`. -/
theorem integral_tezReciprocity_domain {D W : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : TauCeti.PDE.IsCompactSmoothDomain D) (hW : IsOpen W) (hsub : D ⊆ W)
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ}
    {J₁ J₂ E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE₁ : ContDiffOn ℝ 1 E₁ W) (hE₂ : ContDiffOn ℝ 1 E₂ W)
    (hH₁ : ContDiffOn ℝ 1 H₁ W) (hH₂ : ContDiffOn ℝ 1 H₂ W)
    (h₁ : SatisfiesTEzMaxwell W ε μ₀ J₁ ω E₁ H₁)
    (h₂ : SatisfiesTEzMaxwell W ε μ₀ J₂ ω E₂ H₂)
    (hInt₁ : IntegrableOn (fun x ↦ Elasticity.planarBilinDot (J₁ x) (E₂ x)) D)
    (hInt₂ : IntegrableOn (fun x ↦ Elasticity.planarBilinDot (J₂ x) (E₁ x)) D) :
    (∫ x in D, Elasticity.planarBilinDot (J₁ x) (E₂ x)) -
        (∫ x in D, Elasticity.planarBilinDot (J₂ x) (E₁ x)) =
      ∫ x, (Elasticity.planarBilinDot (E₁ x)
            (realVecToComplex2 (Elasticity.orthogVec (TauCeti.PDE.boundaryOutwardUnitNormal D x))) *
          H₂ x -
        Elasticity.planarBilinDot (E₂ x)
            (realVecToComplex2 (Elasticity.orthogVec (TauCeti.PDE.boundaryOutwardUnitNormal D x))) *
          H₁ x) ∂TauCeti.PDE.surfaceMeasure D := by
  rw [← integral_sub hInt₁ hInt₂]
  have hdiv : ∀ x ∈ D,
      Elasticity.planarBilinDot (J₁ x) (E₂ x) - Elasticity.planarBilinDot (J₂ x) (E₁ x) =
        Elasticity.planarDiv (tezReciprocityVec E₁ E₂ H₁ H₂) x := fun x hx ↦
    (planarDiv_tezReciprocityVec (hsub hx)
      ((hE₁.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx)))
      ((hE₂.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx)))
      ((hH₁.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx)))
      ((hH₂.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hsub hx)))
      h₁ h₂).symm
  rw [setIntegral_congr_fun hD.isClosed.measurableSet hdiv,
    integral_planarDiv_eq_surfaceIntegral hD hW hsub
      (contDiffOn_tezReciprocityVec hE₁ hE₂ hH₁ hH₂)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    planarBilinDot_tezReciprocityVec_real E₁ E₂ H₁ H₂ (TauCeti.PDE.boundaryOutwardUnitNormal D x) x)

/-- Two-dimensional $\mathrm{TE}_z$ Silver--Müller outgoing radiation condition with free-space
impedance `η₀`: `√‖x‖ (E(x) · x̂^⊥ + η₀ H(x)) → 0` and `√‖x‖ ‖H(x)‖` remains bounded as `‖x‖ → ∞`
along the cocompact filter on `ℝ²`, where `x̂ = ‖x‖⁻¹ • x`. -/
def IsTEzRadiating (η₀ : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖Elasticity.planarBilinDot (E x)
        (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H x‖)
    (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
  ∃ C : ℝ, ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), Real.sqrt ‖x‖ * ‖H x‖ ≤ C

lemma isTEzRadiating_def (η₀ : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (H : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsTEzRadiating η₀ E H ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖Elasticity.planarBilinDot (E x)
            (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      ∃ C : ℝ, ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), Real.sqrt ‖x‖ * ‖H x‖ ≤ C :=
  Iff.rfl

@[simp, grind =] lemma isTEzRadiating_iff {η₀ : ℂ}
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsTEzRadiating η₀ E H ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖Elasticity.planarBilinDot (E x)
            (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      ∃ C : ℝ, ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), Real.sqrt ‖x‖ * ‖H x‖ ≤ C :=
  Iff.rfl

/-- Any compactly supported field pair `(E, H)` vanishing for `‖x‖ > R` satisfies
`IsTEzRadiating`. -/
theorem isTEzRadiating_of_eq_zero_of_lt_norm (η₀ : ℂ) (R : ℝ)
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE : ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → E x = 0)
    (hH : ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → H x = 0) :
    IsTEzRadiating η₀ E H := by
  have hev : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), R < ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)
  refine ⟨tendsto_const_nhds.congr'
      (hev.mono fun x hx ↦ by dsimp only; rw [hE x hx, hH x hx]; simp),
    ⟨0, hev.mono fun x hx ↦ by rw [hH x hx]; simp⟩⟩

/-- Positive non-vacuity witness for `IsTEzRadiating`: for every impedance `η₀`, there exist
nonzero compactly supported fields `(E, H)` satisfying `IsTEzRadiating η₀ E H`. -/
theorem exists_ne_zero_isTEzRadiating (η₀ : ℂ) :
    ∃ (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → ℂ),
      E ≠ 0 ∧ H ≠ 0 ∧ IsTEzRadiating η₀ E H := by
  let E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun x ↦ if ‖x‖ < 1 then Elasticity.planarVecMk 1 0 else 0
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ if ‖x‖ < 1 then 1 else 0
  refine ⟨E, H, ?_, ?_, isTEzRadiating_of_eq_zero_of_lt_norm η₀ 1
    (fun x hx ↦ by simp [E, not_lt_of_gt hx]) (fun x hx ↦ by simp [H, not_lt_of_gt hx])⟩
  · intro h0; have := congr_arg (fun f : _ → EuclideanSpace ℂ (Fin 2) ↦ f 0 0) h0; simp [E] at this
  · intro h0; have := congr_fun h0 0; simp [H] at this

/-- Negative non-tautology witness for `IsTEzRadiating`: no constant field `(E, fun _ ↦ c)` with
`c ≠ 0` satisfies `IsTEzRadiating η₀`, because `√‖x‖ ‖c‖ → +∞` along the cocompact filter. -/
theorem not_isTEzRadiating_const (η₀ : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {c : ℂ} (hc : c ≠ 0) :
    ¬ IsTEzRadiating η₀ E (fun _ ↦ c) := by
  rintro ⟨-, C, hC⟩
  have hgt : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), C < Real.sqrt ‖x‖ * ‖c‖ :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_norm_cocompact_atTop).atTop_mul_const
      (norm_pos_iff.mpr hc)).eventually (eventually_gt_atTop C)
  have hbot : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), False := by
    filter_upwards [hC, hgt] with x hx₁ hx₂; linarith
  have hne : (cocompact (EuclideanSpace ℝ (Fin 2))).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot_eq
    have hempty : (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∈ cocompact (EuclideanSpace ℝ (Fin 2)) := by
      rw [hbot_eq]; exact Filter.mem_bot
    obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hempty
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
    have hnot : (max R 0 + 1) • Elasticity.planarBasis 0 ∉ K := fun hmem ↦ by
      have h1 : ‖(max R 0 + 1) • Elasticity.planarBasis 0‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hnb : ‖Elasticity.planarBasis 0‖ = 1 := by rw [Elasticity.planarBasis_def]; simp
      rw [norm_smul, Real.norm_of_nonneg (by linarith [le_max_right R 0]), hnb, mul_one] at h1
      linarith [le_max_left R 0]
    exact hKsub hnot
  exact hne.ne (Filter.eventually_false_iff_eq_bot.mp hbot)

/-- **Whole-Plane PDE Lorentz Reciprocity Theorem**: for two globally $C^1$ $\mathrm{TE}_z$
solutions `(E₁, H₁)` and `(E₂, H₂)` in the same medium `(ε, μ₀, ω)` satisfying the 2D
Silver--Müller radiation condition `IsTEzRadiating η₀` and driven by compactly supported currents
`J₁, J₂` whose reaction densities `J₁ · E₂` and `J₂ · E₁` are integrable,
`∫ J₁(x) · E₂(x) dx = ∫ J₂(x) · E₁(x) dx`. -/
theorem lorentz_reciprocity_wholePlane_pde
    {ε : EuclideanSpace ℝ (Fin 2) → ℂ} {μ₀ ω : ℝ} {η₀ : ℂ}
    {J₁ J₂ E₁ E₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hE₁ : ContDiff ℝ 1 E₁) (hE₂ : ContDiff ℝ 1 E₂)
    (hH₁ : ContDiff ℝ 1 H₁) (hH₂ : ContDiff ℝ 1 H₂)
    (h₁ : SatisfiesTEzMaxwell Set.univ ε μ₀ J₁ ω E₁ H₁)
    (h₂ : SatisfiesTEzMaxwell Set.univ ε μ₀ J₂ ω E₂ H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hrad₁ : IsTEzRadiating η₀ E₁ H₁) (hrad₂ : IsTEzRadiating η₀ E₂ H₂)
    (hInt₁ : Integrable (fun x ↦ Elasticity.planarBilinDot (J₁ x) (E₂ x)))
    (hInt₂ : Integrable (fun x ↦ Elasticity.planarBilinDot (J₂ x) (E₁ x))) :
    ∫ x, Elasticity.planarBilinDot (J₁ x) (E₂ x) =
      ∫ x, Elasticity.planarBilinDot (J₂ x) (E₁ x) := by
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hJ₁.isBounded
  obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hJ₂.isBounded
  obtain ⟨hlim₁, C₁, hC₁⟩ := hrad₁
  obtain ⟨hlim₂, C₂, hC₂⟩ := hrad₂
  let M : ℝ := max (max C₁ C₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hbd_ev : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
      Real.sqrt ‖x‖ * ‖H₁ x‖ ≤ M ∧ Real.sqrt ‖x‖ * ‖H₂ x‖ ≤ M := by
    filter_upwards [hC₁, hC₂] with x hx₁ hx₂
    exact ⟨hx₁.trans ((le_max_left C₁ C₂).trans (le_max_left _ 0)),
      hx₂.trans ((le_max_right C₁ C₂).trans (le_max_left _ 0))⟩
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  refine le_of_forall_pos_le_add fun ε_tol hε_tol ↦ ?_
  rw [zero_add]
  let δ : ℝ := ε_tol / (4 * (M + 1) * (V₁ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hcomb : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
      Real.sqrt ‖x‖ * ‖Elasticity.planarBilinDot (E₁ x)
        (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H₁ x‖ < δ ∧
      Real.sqrt ‖x‖ * ‖Elasticity.planarBilinDot (E₂ x)
        (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H₂ x‖ < δ ∧
      Real.sqrt ‖x‖ * ‖H₁ x‖ ≤ M ∧ Real.sqrt ‖x‖ * ‖H₂ x‖ ≤ M := by
    filter_upwards [hlim₁.eventually (Metric.ball_mem_nhds 0 hδ_pos),
      hlim₂.eventually (Metric.ball_mem_nhds 0 hδ_pos), hbd_ev] with x hx₁ hx₂ ⟨hb₁, hb₂⟩
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hx₁,
      by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hx₂,
      hb₁, hb₂⟩
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.mem_cocompact.mp hcomb
  obtain ⟨RK, hRK⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK_cpt.isBounded
  set R : ℝ := max (max (max R₁ R₂) RK) 0 + 1
  have hR_pos : 0 < R := by linarith [le_max_right (max (max R₁ R₂) RK) 0]
  have hR₁_le : R₁ ≤ R := ((le_max_left R₁ R₂).trans (le_max_left _ RK)).trans
    ((le_max_left _ 0).trans (by linarith))
  have hR₂_le : R₂ ≤ R := ((le_max_right R₁ R₂).trans (le_max_left _ RK)).trans
    ((le_max_left _ 0).trans (by linarith))
  have hRK_lt : RK < R := ((le_max_right _ RK).trans (le_max_left _ 0)).trans_lt (by linarith)
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  have hD := TauCeti.PDE.isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR_pos
  have hsupp₁ : ∀ x ∉ D, Elasticity.planarBilinDot (J₁ x) (E₂ x) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport J₁ := fun ht ↦
      hx (Metric.closedBall_subset_closedBall hR₁_le (hR₁ ht))
    rw [image_eq_zero_of_notMem_tsupport hnot, Elasticity.planarBilinDot_zero_left]
  have hsupp₂ : ∀ x ∉ D, Elasticity.planarBilinDot (J₂ x) (E₁ x) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport J₂ := fun ht ↦
      hx (Metric.closedBall_subset_closedBall hR₂_le (hR₂ ht))
    rw [image_eq_zero_of_notMem_tsupport hnot, Elasticity.planarBilinDot_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp₁,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp₂,
    integral_tezReciprocity_domain hD isOpen_univ (Set.subset_univ D)
      hE₁.contDiffOn hE₂.contDiffOn hH₁.contDiffOn hH₂.contDiffOn
      h₁ h₂ hInt₁.integrableOn hInt₂.integrableOn]
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure D) := by
    rw [← hD.surfaceMeasure_interior]
    exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure (n := 2) le_rfl
      hD.isSmoothBoundedDomain_interior
  have hae_bound : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure D,
      ‖Elasticity.planarBilinDot (E₁ x) (realVecToComplex2
          (Elasticity.orthogVec (TauCeti.PDE.boundaryOutwardUnitNormal D x))) * H₂ x -
        Elasticity.planarBilinDot (E₂ x) (realVecToComplex2
          (Elasticity.orthogVec (TauCeti.PDE.boundaryOutwardUnitNormal D x))) * H₁ x‖ ≤
        2 * δ * M / R := by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier D] with x hxfr
    have hxsph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
      rwa [TauCeti.PDE.frontier_closedBall_eq_sphere (by norm_num) 0 hR_pos] at hxfr
    have hxnorm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hxsph
    have hxnotK : x ∉ K := fun hxK ↦ by
      have hle : ‖x‖ ≤ RK := by simpa [Metric.mem_closedBall, dist_zero_right] using hRK hxK
      linarith
    obtain ⟨hs₁, hs₂, hb₁, hb₂⟩ := hK_sub hxnotK
    rw [TauCeti.PDE.boundaryOutwardUnitNormal_closedBall (n := 2) le_rfl hR_pos hxsph,
      sub_zero, ← hxnorm]
    set t₁ := Elasticity.planarBilinDot (E₁ x)
        (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H₁ x
    set t₂ := Elasticity.planarBilinDot (E₂ x)
        (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) + η₀ * H₂ x
    have hid : Elasticity.planarBilinDot (E₁ x)
          (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) * H₂ x -
        Elasticity.planarBilinDot (E₂ x)
          (realVecToComplex2 (Elasticity.orthogVec (‖x‖⁻¹ • x))) * H₁ x =
        t₁ * H₂ x - t₂ * H₁ x := by dsimp only [t₁, t₂]; ring
    rw [hid]
    have hsq : Real.sqrt ‖x‖ * Real.sqrt ‖x‖ = R := by
      rw [Real.mul_self_sqrt (norm_nonneg x), hxnorm]
    have htri : ‖t₁ * H₂ x - t₂ * H₁ x‖ ≤ ‖t₁‖ * ‖H₂ x‖ + ‖t₂‖ * ‖H₁ x‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    have hm₁ : R * (‖t₁‖ * ‖H₂ x‖) ≤ δ * M := by
      rw [← hsq]; calc (Real.sqrt ‖x‖ * Real.sqrt ‖x‖) * (‖t₁‖ * ‖H₂ x‖)
          = (Real.sqrt ‖x‖ * ‖t₁‖) * (Real.sqrt ‖x‖ * ‖H₂ x‖) := by ring
        _ ≤ δ * M := mul_le_mul hs₁.le hb₂
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hδ_pos.le
    have hm₂ : R * (‖t₂‖ * ‖H₁ x‖) ≤ δ * M := by
      rw [← hsq]; calc (Real.sqrt ‖x‖ * Real.sqrt ‖x‖) * (‖t₂‖ * ‖H₁ x‖)
          = (Real.sqrt ‖x‖ * ‖t₂‖) * (Real.sqrt ‖x‖ * ‖H₁ x‖) := by ring
        _ ≤ δ * M := mul_le_mul hs₂.le hb₁
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hδ_pos.le
    have hmul : ‖t₁ * H₂ x - t₂ * H₁ x‖ * R ≤ 2 * δ * M := by
      have h1 : R * ‖t₁ * H₂ x - t₂ * H₁ x‖ ≤ R * (‖t₁‖ * ‖H₂ x‖ + ‖t₂‖ * ‖H₁ x‖) :=
        mul_le_mul_of_nonneg_left htri hR_pos.le
      linarith
    rw [hxnorm]
    exact (le_div_iff₀ hR_pos).mpr hmul
  have hmeas : (TauCeti.PDE.surfaceMeasure D).real Set.univ = 2 * R * V₁ := by
    rw [Measure.real_def, TauCeti.PDE.surfaceMeasure_closedBall (n := 2) le_rfl 0 hR_pos]
    simp only [Nat.reduceSub, pow_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_pos.le, V₁]
    norm_num
  calc ‖∫ x, (Elasticity.planarBilinDot (E₁ x) (realVecToComplex2
            (Elasticity.orthogVec (TauCeti.PDE.boundaryOutwardUnitNormal D x))) * H₂ x -
          Elasticity.planarBilinDot (E₂ x) (realVecToComplex2
            (Elasticity.orthogVec (TauCeti.PDE.boundaryOutwardUnitNormal D x))) * H₁ x)
          ∂TauCeti.PDE.surfaceMeasure D‖
      ≤ (2 * δ * M / R) * (TauCeti.PDE.surfaceMeasure D).real Set.univ :=
        norm_integral_le_of_norm_le_const hae_bound
    _ = 4 * δ * M * V₁ := by rw [hmeas]; field_simp [hR_pos.ne']; ring
    _ ≤ 4 * δ * (M + 1) * (V₁ + 1) := by nlinarith [hδ_pos]
    _ = ε_tol := by
        dsimp only [δ]
        have hden : 4 * (M + 1) * (V₁ + 1) ≠ 0 := by positivity
        field_simp [hden]

/-- Matrix-vector product of a complex $2 \times 2$ dyadic Green kernel matrix with a planar
complex vector `v ∈ EuclideanSpace ℂ (Fin 2)`. -/
def planarMatMulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk (M 0 0 * v 0 + M 0 1 * v 1) (M 1 0 * v 0 + M 1 1 * v 1)
lemma planarMatMulVec_def (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    planarMatMulVec M v =
      Elasticity.planarVecMk (M 0 0 * v 0 + M 0 1 * v 1) (M 1 0 * v 0 + M 1 1 * v 1) := rfl
@[simp, grind =] lemma planarMatMulVec_zero_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) : planarMatMulVec M v 0 = M 0 0 * v 0 + M 0 1 * v 1 := rfl
@[simp, grind =] lemma planarMatMulVec_one_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) : planarMatMulVec M v 1 = M 1 0 * v 0 + M 1 1 * v 1 := rfl
@[simp, grind =] lemma planarMatMulVec_zero_vec (M : Matrix (Fin 2) (Fin 2) ℂ) :
    planarMatMulVec M 0 = 0 := Elasticity.euclideanFinTwo_ext (by simp) (by simp)

/-- Pointwise transpose duality for `planarBilinDot` and `planarMatMulVec`:
`u · (M v) = v · (Mᵀ u)`. -/
lemma planarBilinDot_planarMatMulVec (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : EuclideanSpace ℂ (Fin 2)) :
    Elasticity.planarBilinDot u (planarMatMulVec M v) =
      Elasticity.planarBilinDot v (planarMatMulVec M.transpose u) := by
  simp only [Elasticity.planarBilinDot_def, planarMatMulVec_zero_apply, planarMatMulVec_one_apply,
    Matrix.transpose_apply]; ring

/-- Reciprocity symmetry `G(x, y)ᵀ = G(y, x)` for a planar $2 \times 2$ dyadic Green kernel. -/
def IsReciprocalGreenKernel
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x y, (G x y).transpose = G y x
lemma isReciprocalGreenKernel_def
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    IsReciprocalGreenKernel G ↔ ∀ x y, (G x y).transpose = G y x := Iff.rfl
@[simp, grind =] lemma isReciprocalGreenKernel_iff
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} :
    IsReciprocalGreenKernel G ↔ ∀ x y, (G x y).transpose = G y x := Iff.rfl

/-- Electric field radiated by a current density `J` supported on a measure `μ` via the dyadic
Green kernel `G`: `E(x) = ∫ G(x, y) J(y) dμ(y)`. -/
def greenRadiatedField
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  ∫ y, planarMatMulVec (G x y) (J y) ∂μ
lemma greenRadiatedField_def
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    greenRadiatedField G μ J x = ∫ y, planarMatMulVec (G x y) (J y) ∂μ := rfl

private def planarBilinDotCLM (u : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Elasticity.planarBilinDot u v
      map_add' := fun v₁ v₂ ↦ Elasticity.planarBilinDot_add_right u v₁ v₂
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, Complex.real_smul,
          Elasticity.planarBilinDot_def, PiLp.smul_apply]; ring }

private lemma planarBilinDot_integral_right {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (u : EuclideanSpace ℂ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hf : Integrable f μ) :
    Elasticity.planarBilinDot u (∫ y, f y ∂μ) = ∫ y, Elasticity.planarBilinDot u (f y) ∂μ :=
  ((planarBilinDotCLM u).integral_comp_comm hf).symm

/-- **Measure / Reciprocal Green-Kernel Lorentz Reciprocity**: if `G` is reciprocal
(`(G x y)ᵀ = G y x`), `μ₁, μ₂` are `SFinite`, the product kernel `(x, y) ↦ J₁(x) · (G(x, y) J₂(y))`
is integrable under `μ₁.prod μ₂`, and the fiber integrands `y ↦ G(x, y) J₂(y)` (for `μ₁`-a.e. `x`)
and `x ↦ G(y, x) J₁(x)` (for `μ₂`-a.e. `y`) are Bochner-integrable, then
`∫ x, J₁(x) · E₂(x) dμ₁ = ∫ y, J₂(y) · E₁(y) dμ₂`. -/
theorem lorentz_reciprocity_greenKernel
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ₁] [SFinite μ₂]
    {J₁ J₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (J₁ p.1) (planarMatMulVec (G p.1 p.2) (J₂ p.2)))
      (μ₁.prod μ₂))
    (hfiber₂ : ∀ᵐ x ∂μ₁, Integrable (fun y ↦ planarMatMulVec (G x y) (J₂ y)) μ₂)
    (hfiber₁ : ∀ᵐ y ∂μ₂, Integrable (fun x ↦ planarMatMulVec (G y x) (J₁ x)) μ₁) :
    ∫ x, Elasticity.planarBilinDot (J₁ x) (greenRadiatedField G μ₂ J₂ x) ∂μ₁ =
      ∫ y, Elasticity.planarBilinDot (J₂ y) (greenRadiatedField G μ₁ J₁ y) ∂μ₂ := by
  have hL : ∫ x, Elasticity.planarBilinDot (J₁ x) (greenRadiatedField G μ₂ J₂ x) ∂μ₁ =
      ∫ x, ∫ y, Elasticity.planarBilinDot (J₁ x) (planarMatMulVec (G x y) (J₂ y)) ∂μ₂ ∂μ₁ := by
    refine integral_congr_ae (hfiber₂.mono fun x hx ↦ ?_)
    dsimp only
    rw [greenRadiatedField_def, planarBilinDot_integral_right (J₁ x) hx]
  have hR : ∫ y, Elasticity.planarBilinDot (J₂ y) (greenRadiatedField G μ₁ J₁ y) ∂μ₂ =
      ∫ y, ∫ x, Elasticity.planarBilinDot (J₂ y) (planarMatMulVec (G y x) (J₁ x)) ∂μ₁ ∂μ₂ := by
    refine integral_congr_ae (hfiber₁.mono fun y hy ↦ ?_)
    dsimp only
    rw [greenRadiatedField_def, planarBilinDot_integral_right (J₂ y) hy]
  rw [hL, hR, ← integral_prod _ hprod, integral_prod_symm _ hprod]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [planarBilinDot_planarMatMulVec, hG x y]

end LorentzReciprocity

/-! ### Observation Inner Product, Similarity Functional, and Exact Adjoint Identity -/

section SimilarityAndAdjoint

/-- Observation-plane Hermitian inner product `⟨u, v⟩_S = ∫_S ⟪u(x), v(x)⟫_ℂ dμ_S(x)`. -/
def obsInner (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∫ x, ⟪u x, v x⟫_ℂ ∂μ_S
lemma obsInner_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    obsInner μ_S u v = ∫ x, ⟪u x, v x⟫_ℂ ∂μ_S := rfl

/-- Squared observation-plane $L^2$ norm `‖u‖_S^2 = ∫_S ‖u(x)‖^2 dμ_S(x)`. -/
def obsNormSq (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ x, ‖u x‖ ^ 2 ∂μ_S
lemma obsNormSq_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    obsNormSq μ_S u = ∫ x, ‖u x‖ ^ 2 ∂μ_S := rfl

/-- Observation-plane $L^2$ norm `‖u‖_S = √(∫_S ‖u(x)‖^2 dμ_S(x))`. -/
def obsNorm (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  Real.sqrt (obsNormSq μ_S u)
lemma obsNorm_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    obsNorm μ_S u = Real.sqrt (obsNormSq μ_S u) := rfl

/-- Similarity functional `M_w(E_f) = ∫_S w(x)^* · E_f(x) dμ_S(x)` measuring the projection of the
forward electric field `E_f` along the weighting field `w` on the observation surface `S`. -/
def similarityFn (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (w E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∫ x, Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f x) ∂μ_S
lemma similarityFn_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (w E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    similarityFn μ_S w E_f =
      ∫ x, Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f x) ∂μ_S := rfl

/-- The similarity functional coincides identically with the observation Hermitian inner product
`obsInner μ_S w E_f`. -/
@[simp, grind =] theorem similarityFn_eq_obsInner (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (w E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    similarityFn μ_S w E_f = obsInner μ_S w E_f := by
  rw [similarityFn_def, obsInner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hcc : Elasticity.conjPlanarVec (Elasticity.conjPlanarVec (w x)) = w x := by
    apply Elasticity.euclideanFinTwo_ext <;> simp [Elasticity.conjPlanarVec_apply]
  rw [← Elasticity.inner_conjPlanarVec_left, hcc]

/-- Arc-length line measure on the straight exit-plane segment connecting `a` to `b` in `ℝ²`,
defined as the pushforward of one-dimensional Lebesgue measure on `[0, ‖b - a‖]` under the
unit-speed parametrization `s ↦ a + (s / ‖b - a‖) • (b - a)`. -/
def exitSegmentMeasure (a b : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map (fun s : ℝ ↦ a + (s / ‖b - a‖) • (b - a)) (volume.restrict (Set.Icc 0 ‖b - a‖))
lemma exitSegmentMeasure_def (a b : EuclideanSpace ℝ (Fin 2)) :
    exitSegmentMeasure a b =
      Measure.map (fun s : ℝ ↦ a + (s / ‖b - a‖) • (b - a))
        (volume.restrict (Set.Icc 0 ‖b - a‖)) := rfl

/-- The exit-segment arc-length measure is finite for every pair of endpoints `a, b ∈ ℝ²`. -/
instance instIsFiniteMeasureExitSegmentMeasure (a b : EuclideanSpace ℝ (Fin 2)) :
    IsFiniteMeasure (exitSegmentMeasure a b) := by
  rw [exitSegmentMeasure_def]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) ‖b - a‖)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact Measure.isFiniteMeasure_map (volume.restrict (Set.Icc (0 : ℝ) ‖b - a‖)) _

/-- Integration against `exitSegmentMeasure a b` evaluates to the arc-length integral over
`[0, ‖b - a‖]`. -/
theorem integral_exitSegmentMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : EuclideanSpace ℝ (Fin 2)) {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : AEStronglyMeasurable f (exitSegmentMeasure a b)) :
    ∫ x, f x ∂exitSegmentMeasure a b =
      ∫ s in Set.Icc (0 : ℝ) ‖b - a‖, f (a + (s / ‖b - a‖) • (b - a)) := by
  have hcont : Continuous (fun s : ℝ ↦ a + (s / ‖b - a‖) • (b - a)) := by fun_prop
  rw [exitSegmentMeasure_def] at hf ⊢
  exact integral_map hcont.measurable.aemeasurable hf

/-- Variation of the similarity functional under a field perturbation `E_f' - E_f`:
`M_w(E_f') - M_w(E_f) = ∫_S w^* · (E_f' - E_f) dμ_S`. -/
theorem similarityFn_sub {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {w E_f E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hInt' : Integrable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f' x)) μ_S)
    (hInt : Integrable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f x)) μ_S) :
    similarityFn μ_S w E_f' - similarityFn μ_S w E_f =
      ∫ x, Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f' x - E_f x) ∂μ_S := by
  rw [similarityFn_def, similarityFn_def, ← integral_sub hInt' hInt]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    (Elasticity.planarBilinDot_sub_right (Elasticity.conjPlanarVec (w x)) (E_f' x) (E_f x)).symm)

/-- **Exact Adjoint Identity for Similarity-Function Variation**: under a reciprocal Green kernel
`G`, if the field variation `E_f' - E_f` equals the field radiated by the volume equivalence source
`equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f'` for `μ_S`-a.e. `x`, and `E_a` is the adjoint field
radiated by `w^*` on `μ_S`, then
`M_w(E_f') - M_w(E_f) = i ω (ε_i - ε₀) (∫_{Ω_i' \ Ω_i} E_a · E_f' - ∫_{Ω_i \ Ω_i'} E_a · E_f')`. -/
theorem similarityFn_sub_eq_sdiff_integral_greenKernel
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G)
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {Ω_i Ω_i' : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_i : MeasurableSet Ω_i) (hΩ_i' : MeasurableSet Ω_i')
    {w E_f E_f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hInt' : Integrable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f' x)) μ_S)
    (hInt : Integrable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f x)) μ_S)
    (hrep : ∀ᵐ x ∂μ_S,
      E_f' x - E_f x =
        greenRadiatedField G volume (equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f') x)
    (hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1))
          (planarMatMulVec (G p.1 p.2) (equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f' p.2)))
      (μ_S.prod volume))
    (hfiber_eq : ∀ᵐ x ∂μ_S,
      Integrable (fun y ↦ planarMatMulVec (G x y) (equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f' y))
        volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA : IntegrableOn
      (fun y ↦ Elasticity.planarBilinDot
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f' y))
      (Ω_i' \ Ω_i))
    (hIntB : IntegrableOn
      (fun y ↦ Elasticity.planarBilinDot
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f' y))
      (Ω_i \ Ω_i')) :
    similarityFn μ_S w E_f' - similarityFn μ_S w E_f =
      Complex.I * (ω : ℂ) * (ε_i - ε₀) *
        ((∫ y in Ω_i' \ Ω_i,
            Elasticity.planarBilinDot
              (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f' y)) -
          ∫ y in Ω_i \ Ω_i',
            Elasticity.planarBilinDot
              (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f' y)) := by
  let E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))
  let J_eq : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    equivCurrentSource ω ε₀ ε_i Ω_i Ω_i' E_f'
  have hstep1 : similarityFn μ_S w E_f' - similarityFn μ_S w E_f =
      ∫ x, Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x))
        (greenRadiatedField G volume J_eq x) ∂μ_S := by
    rw [similarityFn_sub hInt' hInt]
    exact integral_congr_ae (hrep.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hstep1, lorentz_reciprocity_greenKernel hG hprod hfiber_eq hfiber_adj]
  have hA_meas : MeasurableSet (Ω_i' \ Ω_i) := hΩ_i'.diff hΩ_i
  have hB_meas : MeasurableSet (Ω_i \ Ω_i') := hΩ_i.diff hΩ_i'
  have hdisj : Disjoint (Ω_i' \ Ω_i) (Ω_i \ Ω_i') :=
    Set.disjoint_left.mpr fun _ hyA hyB ↦ hyA.2 hyB.1
  have hcompl : ∀ y ∉ (Ω_i' \ Ω_i) ∪ (Ω_i \ Ω_i'),
      Elasticity.planarBilinDot (J_eq y) (E_a y) = 0 := fun y hy ↦ by
    dsimp only [J_eq]
    rw [equivCurrentSource_of_notMem ω ε₀ ε_i E_f' (fun hA ↦ hy (Or.inl hA))
      (fun hB ↦ hy (Or.inr hB)), Elasticity.planarBilinDot_zero_left]
  have hcongrA : ∀ y ∈ Ω_i' \ Ω_i, Elasticity.planarBilinDot (J_eq y) (E_a y) =
      Complex.I * (ω : ℂ) * (ε_i - ε₀) * Elasticity.planarBilinDot (E_a y) (E_f' y) := fun y hy ↦ by
    dsimp only [J_eq]
    rw [equivCurrentSource_of_mem_A ω ε₀ ε_i E_f' hy, Elasticity.planarBilinDot_smul_left,
      Elasticity.planarBilinDot_comm]
  have hcongrB : ∀ y ∈ Ω_i \ Ω_i', Elasticity.planarBilinDot (J_eq y) (E_a y) =
      -(Complex.I * (ω : ℂ) * (ε_i - ε₀) * Elasticity.planarBilinDot (E_a y) (E_f' y)) :=
    fun y hy ↦ by
      dsimp only [J_eq]
      rw [equivCurrentSource_of_mem_B ω ε₀ ε_i E_f' hy, neg_smul,
        show Elasticity.planarBilinDot (-((Complex.I * (ω : ℂ) * (ε_i - ε₀)) • E_f' y)) (E_a y) =
            -(Complex.I * (ω : ℂ) * (ε_i - ε₀) * Elasticity.planarBilinDot (E_f' y) (E_a y)) by
          simp [Elasticity.planarBilinDot_def]; ring,
        Elasticity.planarBilinDot_comm]
  have hIntA' : IntegrableOn (fun y ↦ Elasticity.planarBilinDot (J_eq y) (E_a y)) (Ω_i' \ Ω_i) :=
    IntegrableOn.congr_fun (hIntA.const_mul (Complex.I * (ω : ℂ) * (ε_i - ε₀)))
      (fun y hy ↦ (hcongrA y hy).symm) hA_meas
  have hIntB' : IntegrableOn (fun y ↦ Elasticity.planarBilinDot (J_eq y) (E_a y)) (Ω_i \ Ω_i') :=
    IntegrableOn.congr_fun (hIntB.const_mul (Complex.I * (ω : ℂ) * (ε_i - ε₀))).neg
      (fun y hy ↦ (hcongrB y hy).symm) hB_meas
  change ∫ y, Elasticity.planarBilinDot (J_eq y) (E_a y) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    setIntegral_union hdisj hB_meas hIntA' hIntB',
    setIntegral_congr_fun hA_meas hcongrA, setIntegral_congr_fun hB_meas hcongrB,
    integral_neg, integral_const_mul, integral_const_mul]
  ring

end SimilarityAndAdjoint

end Papers.arxiv_2603_15210
