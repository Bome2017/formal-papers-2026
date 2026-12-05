module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aarif A, Soumya Chakrabarti,
   "Conformal Symmetry and Non-Singular Scalar field Collapse", arXiv:2605.28246 (v1),
   https://arxiv.org/abs/2605.28246. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28246.ConformalEinstein

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Matter Sectors, Field Equations, Klein--Gordon Equation, and Pressure Isotropy

Formalizes Section 2 (up to Eq. `evoluf`, `main.tex:55--113`) for the conformally flat spherically
symmetric metric `radialTimeMetric U A hA hAne`:
- Comoving 4-velocity `comovingVelocity`, perfect fluid EMT `perfectFluidEMT` (`EMT`,
  `trace = ρ - 3p`), and minimally coupled scalar field EMT `scalarEMT` (`minimallyscalar`,
  `trace = -A² φ̇² + 4V`).
- Einstein field equations `fe1`--`fe4` (both coordinate-by-coordinate equivalence and `G_01`
  general relation `2Ȧ'/A = φ̇φ'`) and homogeneous Klein--Gordon equivalence `wave` ↔ `wave2` via
  `g.dalembertian`.
- Pressure isotropy `isotropy` (`A''/A - A'/(rA) = 0`) and separable integration `evolution` /
  `evoluf` (`A(t, r) = β(t) - γ₀ r²`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace
open VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma contDiff_deriv_one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have h0 : ContDiff ℝ ∞ (Function.uncurry fun t _ : ℝ ↦ f t) := hf.comp contDiff_fst
  have heq : deriv f = fun t ↦ (Function.uncurry fun x (_ : ℝ) ↦ deriv (fun s ↦ f s) x)
      (t, (0 : ℝ)) := by ext t; rfl
  rw [heq]
  exact (contDiff_deriv_fst h0).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))

private lemma rankOne_metricTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α : TangentSpace I x →ₗ[ℝ] ℝ) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (α.smulRight α) =
      g x (g.sharp x α) (g.sharp x α) := by
  let v := g.sharp x α
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x := α.smulRight v
  have hsymm : (g x).toBilinForm.IsSymm := g.symm x
  have hB : α.smulRight α = (g x).toBilinForm.compRight L := by
    ext u w
    simp only [LinearMap.smulRight_apply, LinearMap.BilinForm.compRight_apply,
      LinearMap.smul_apply, smul_eq_mul, L]
    change α u * α w = g x u (α w • v)
    rw [map_smul, smul_eq_mul, g.apply_comm x u v, g.apply_sharp_apply]
    exact mul_comm _ _
  rw [hB, LinearMap.BilinForm.metricTrace_compRight hsymm (g.nondegenerate x) L,
    LinearMap.trace_smulRight]
  exact (g.apply_sharp_apply x α v).symm

private lemma bilinear_apply_fin4_ext {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B₁ B₂ : LinearMap.BilinForm ℝ V} (b : Fin 4 → V) (hb : Submodule.span ℝ (Set.range b) = ⊤)
    (h : ∀ i j : Fin 4, B₁ (b i) (b j) = B₂ (b i) (b j)) : B₁ = B₂ := by
  ext u v
  have hu : u ∈ Submodule.span ℝ (Set.range b) := hb ▸ Submodule.mem_top
  have hv : v ∈ Submodule.span ℝ (Set.range b) := hb ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      induction hv using Submodule.span_induction with
      | mem y hy => rcases hy with ⟨j, rfl⟩; exact h i j
      | zero => simp
      | add y z _ _ hy hz => simp [map_add, hy, hz]
      | smul c y _ hy => simp [map_smul, hy]
  | zero => simp
  | add x y _ _ hx hy => simp [LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp [LinearMap.smul_apply, hx]

private lemma span_openCoordField {U : Opens SphericalDom} (x : U) :
    Submodule.span ℝ (Set.range (fun i : Fin 4 ↦ openCoordField U i x)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : toOpenVec x v ∈ Submodule.span ℝ (Set.range coordVec) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ toOpenVec x v i, ?_⟩
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [Fin.sum_univ_four, coordVec_apply]
  rw [Submodule.mem_span_range_iff_exists_fun] at hv ⊢
  rcases hv with ⟨c, hc⟩
  refine ⟨c, (toOpenVec x).injective ?_⟩
  simp only [map_sum, map_smul, toOpenVec_openCoordField]
  exact hc

/-! ### 1. Comoving Velocity, Perfect Fluid EMT, and Minimally Coupled Scalar EMT -/

section MatterSectors

/-- Comoving unit 4-velocity `u^μ = (A(t, r), 0, 0, 0)` for `ds² = A⁻² (dt² - dr² - r² dΩ²)`. -/
def comovingVelocity (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  A (openPt x 0) (openPt x 1) • openCoordField U 0 x

lemma comovingVelocity_def (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) :
    comovingVelocity U A x = A (openPt x 0) (openPt x 1) • openCoordField U 0 x := by
  unfold comovingVelocity; rfl

@[simp] lemma comovingVelocity_apply (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) :
    toOpenVec x (comovingVelocity U A x) =
      A (openPt x 0) (openPt x 1) • coordVec 0 := by
  rw [comovingVelocity_def, map_smul, toOpenVec_openCoordField]

/-- The comoving 4-velocity has unit timelike norm `g(u, u) = 1` in `(+, -, -, -)`. -/
theorem radialTimeMetric_comovingVelocity_self (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    radialTimeMetric U A hA hAne x (comovingVelocity U A x) (comovingVelocity U A x) = 1 := by
  simp only [comovingVelocity_def, map_smul, smul_apply, smul_eq_mul,
    radialTimeMetric_openCoordField, Fin.isValue]
  have ha0 : A (openPt x 0) (openPt x 1) ≠ 0 := hAne x
  field_simp [ha0]

section GeneralEMTDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Perfect fluid stress-energy tensor `T^{(m)}_{αβ} = (ρ + p) u_α u_β - p g_{αβ}`
(`main.tex:68`). -/
def perfectFluidEMT (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π x : M, TangentSpace I x) (ρ p : M → ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (ρ x + p x) • ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) -
    p x • (g x).toBilinForm

lemma perfectFluidEMT_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π x : M, TangentSpace I x) (ρ p : M → ℝ) (x : M) :
    perfectFluidEMT g u ρ p x =
      (ρ x + p x) • ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) -
        p x • (g x).toBilinForm := by
  unfold perfectFluidEMT; rfl

@[simp] lemma perfectFluidEMT_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π x : M, TangentSpace I x) (ρ p : M → ℝ) (x : M) (v w : TangentSpace I x) :
    perfectFluidEMT g u ρ p x v w =
      (ρ x + p x) * (g x (u x) v * g x (u x) w) - p x * g x v w := by
  rw [perfectFluidEMT_def]
  simp [smul_eq_mul]

section ScalarEMTDef

variable [FiniteDimensional ℝ E]

/-- Minimally coupled scalar-field stress-energy tensor
`T^φ_{μν} = ∂_μφ ∂_νφ - g_{μν} (½ g^{αβ} ∂_αφ ∂_βφ - V(φ))` (`main.tex:63`). -/
def scalarEMT (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (V : ℝ → ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (mvfderiv I φ x).toLinearMap.smulRight (mvfderiv I φ x).toLinearMap -
    ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x) - V (φ x)) • (g x).toBilinForm

lemma scalarEMT_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (V : ℝ → ℝ) (x : M) :
    scalarEMT g φ V x =
      (mvfderiv I φ x).toLinearMap.smulRight (mvfderiv I φ x).toLinearMap -
        ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x) - V (φ x)) •
          (g x).toBilinForm := by
  unfold scalarEMT; rfl

@[simp] lemma scalarEMT_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (V : ℝ → ℝ) (x : M) (v w : TangentSpace I x) :
    scalarEMT g φ V x v w =
      mvfderiv I φ x v * mvfderiv I φ x w -
        ((1 / 2 : ℝ) * g x (lorentzGrad g φ x) (lorentzGrad g φ x) - V (φ x)) * g x v w := by
  rw [scalarEMT_def]; rfl

end ScalarEMTDef

end GeneralEMTDef

section GeneralEMTTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Trace of the perfect-fluid EMT in 4D for a unit timelike 4-velocity:
`T_m = ρ - 3p` (`main.tex:212`). -/
theorem trace_perfectFluidEMT_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π x : M, TangentSpace I x) (ρ p : M → ℝ)
    (hdim : Module.finrank ℝ E = 4) (x : M) (hu : g x (u x) (u x) = 1) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (perfectFluidEMT g u ρ p x) =
      ρ x - 3 * p x := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (g x (u x)).toLinearMap.smulRight (u x)
  have hsymm : (g x).toBilinForm.IsSymm := g.symm x
  have hB : ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) =
      (g x).toBilinForm.compRight L := by
    ext v w
    simp only [LinearMap.smulRight_apply, LinearMap.BilinForm.compRight_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, L]
    change g x (u x) v * g x (u x) w = g x v (g x (u x) w • u x)
    rw [map_smul, smul_eq_mul, g.apply_comm x v (u x)]
    exact mul_comm _ _
  rw [perfectFluidEMT_def, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul, hB,
    LinearMap.BilinForm.metricTrace_compRight hsymm (g.nondegenerate x) L,
    LinearMap.trace_smulRight, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim]
  simp only [ContinuousLinearMap.coe_coe]
  rw [hu]
  ring

/-- Trace of the minimally coupled scalar-field EMT in 4D:
`T_φ = -g^{αβ} ∂_αφ ∂_βφ + 4 V(φ)` (`main.tex:219`). -/
theorem trace_scalarEMT_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (V : ℝ → ℝ) (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (scalarEMT g φ V x) =
      -g x (lorentzGrad g φ x) (lorentzGrad g φ x) + 4 * V (φ x) := by
  rw [scalarEMT_def, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    rankOne_metricTrace g x (mvfderiv I φ x).toLinearMap, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim, lorentzGrad_def]
  ring

end GeneralEMTTrace

/-- Coordinate components of `perfectFluidEMT` in the `openCoordField` frame. -/
theorem perfectFluidEMT_radialTime_openCoordField (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (ρ p : U → ℝ) (x : U) (i j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1)
    let r := openPt x 1
    let θ := openPt x 2
    let g := radialTimeMetric U A hA hAne
    perfectFluidEMT g (comovingVelocity U A) ρ p x (openCoordField U i x)
        (openCoordField U j x) =
      match i, j with
      | 0, 0 => a⁻¹ ^ 2 * ρ x
      | 1, 1 => a⁻¹ ^ 2 * p x
      | 2, 2 => r ^ 2 * a⁻¹ ^ 2 * p x
      | 3, 3 => (r * Real.sin θ) ^ 2 * a⁻¹ ^ 2 * p x
      | _, _ => 0 := by
  intro a r θ g
  have ha0 : a ≠ 0 := hAne x
  dsimp only [a, r, θ, g] at ha0 ⊢
  simp only [perfectFluidEMT_apply, comovingVelocity_def, map_smul, smul_apply, smul_eq_mul]
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp only [radialTimeMetric_openCoordField, Fin.isValue, mul_zero, zero_mul, sub_zero] <;>
    field_simp [ha0] <;> ring

/-- Coordinate components of `lorentzGrad g φ` for homogeneous `φ(t, r, θ, φ) = φt(t)`. -/
theorem lorentzGrad_homogeneous_radialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (x : U) :
    let g := radialTimeMetric U A hA hAne
    lorentzGrad g (fun y : U ↦ φt (openPt y 0)) x =
      (A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0)) • openCoordField U 0 x := by
  intro g
  have hdiff : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
      g x (lorentzGrad g (fun y : U ↦ φt (openPt y 0)) x -
        (A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0)) • openCoordField U 0 x)
          w = 0 := by
    have hbasis (i : Fin 4) :
        g x (lorentzGrad g (fun y : U ↦ φt (openPt y 0)) x -
          (A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0)) • openCoordField U 0 x)
          (openCoordField U i x) = 0 := by
      rw [map_sub, map_smul, _root_.sub_apply, smul_apply, apply_lorentzGrad_apply]
      have hfd := mvfderiv_radialTime_openCoordField U (f := fun t _ : ℝ ↦ φt t)
        (hφ.comp contDiff_fst) x i
      dsimp only at hfd
      rw [hfd, smul_eq_mul]
      have ha0 : A (openPt x 0) (openPt x 1) ≠ 0 := hAne x
      induction i using fin4_elim <;>
        simp only [g, radialTimeMetric_openCoordField, Fin.isValue, deriv_const', mul_zero,
          sub_self]
      field_simp [ha0]; ring
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range (fun i : Fin 4 ↦ openCoordField U i x)) :=
      span_openCoordField x ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; exact hbasis i
    | zero => exact map_zero _
    | add y z _ _ hy hz =>
        rw [map_add, hy, hz, add_zero]
    | smul c y _ hy =>
        rw [map_smul, smul_eq_mul, hy, mul_zero]
  exact sub_eq_zero.mp ((g.nondegenerate x).1 _ hdiff)

/-- Kinetic squared norm `g^{αβ} ∂_αφ ∂_βφ = A² φ̇²` for homogeneous `φ(t)`. -/
theorem gradNormSq_homogeneous_radialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (x : U) :
    let g := radialTimeMetric U A hA hAne
    g x (lorentzGrad g (fun y : U ↦ φt (openPt y 0)) x)
        (lorentzGrad g (fun y : U ↦ φt (openPt y 0)) x) =
      A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0) ^ 2 := by
  intro g
  rw [lorentzGrad_homogeneous_radialTime U A hA hAne hφ x]
  simp only [g, map_smul, smul_apply, smul_eq_mul, radialTimeMetric_openCoordField]
  have ha0 : A (openPt x 0) (openPt x 1) ≠ 0 := hAne x
  field_simp [ha0]

/-- Trace of the scalar-field EMT for homogeneous `φ(t)`: `T_φ = -A² φ̇² + 4 V(φ)`
(`main.tex:219`). -/
theorem trace_scalarEMT_homogeneous_radialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (V : ℝ → ℝ) (x : U) :
    let g := radialTimeMetric U A hA hAne
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x) =
      -(A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0) ^ 2) +
        4 * V (φt (openPt x 0)) := by
  dsimp only
  rw [trace_scalarEMT_eq _ _ _ finrank_euclideanSpace_fin x,
    gradNormSq_homogeneous_radialTime U A hA hAne hφ x]

/-- Coordinate components of `scalarEMT` for homogeneous `φ(t)` (`main.tex:73--88`). -/
theorem scalarEMT_homogeneous_radialTime_openCoordField (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (V : ℝ → ℝ) (x : U) (i j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1)
    let phid := deriv φt (openPt x 0)
    let r := openPt x 1
    let θ := openPt x 2
    let g := radialTimeMetric U A hA hAne
    scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x (openCoordField U i x)
        (openCoordField U j x) =
      match i, j with
      | 0, 0 => a⁻¹ ^ 2 * (1 / 2 * a ^ 2 * phid ^ 2 + V (φt (openPt x 0)))
      | 1, 1 => a⁻¹ ^ 2 * (1 / 2 * a ^ 2 * phid ^ 2 - V (φt (openPt x 0)))
      | 2, 2 => r ^ 2 * a⁻¹ ^ 2 * (1 / 2 * a ^ 2 * phid ^ 2 - V (φt (openPt x 0)))
      | 3, 3 => (r * Real.sin θ) ^ 2 * a⁻¹ ^ 2 * (1 / 2 * a ^ 2 * phid ^ 2 - V (φt (openPt x 0)))
      | _, _ => 0 := by
  intro a phid r θ g
  have ha0 : a ≠ 0 := hAne x
  dsimp only [a, phid, r, θ, g] at ha0 ⊢
  have hfd (k : Fin 4) := mvfderiv_radialTime_openCoordField U (f := fun t _ : ℝ ↦ φt t)
    (hφ.comp contDiff_fst) x k
  dsimp only at hfd
  rw [scalarEMT_apply, gradNormSq_homogeneous_radialTime U A hA hAne hφ x]
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp only [hfd 0, hfd 1, hfd 2, hfd 3, radialTimeMetric_openCoordField, Fin.isValue,
      deriv_const', mul_zero, zero_mul, sub_zero] <;>
    field_simp [ha0] <;> ring

end MatterSectors

/-! ### 2. Einstein Field Equations `fe1`--`fe4` and Klein--Gordon `wave` / `wave2` -/

section FieldEquations

/-- The `(0, 1)` field equation `2 Ȧ' / A = φ̇ φ'` for a general `(t, r)` scalar field `φ(t, r)`
(`main.tex:88`). -/
theorem fe4_general_of_einstein (U : Opens SphericalDom) (A φ : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (ρ p : U → ℝ) (V : ℝ → ℝ) (x : U)
    (hE : einsteinTensor (radialTimeMetric U A hA hAne) x =
      perfectFluidEMT (radialTimeMetric U A hA hAne) (comovingVelocity U A) ρ p x +
        scalarEMT (radialTimeMetric U A hA hAne)
          (fun y : U ↦ φ (openPt y 0) (openPt y 1)) V x) :
    2 * deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0) /
        A (openPt x 0) (openPt x 1) =
      deriv (fun t ↦ φ t (openPt x 1)) (openPt x 0) *
        deriv (fun r ↦ φ (openPt x 0) r) (openPt x 1) := by
  have h := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
    B (openCoordField U 0 x) (openCoordField U 1 x)) hE
  simp only [LinearMap.add_apply, einsteinTensor_radialTimeMetric_openCoordField,
    perfectFluidEMT_radialTime_openCoordField, scalarEMT_apply,
    radialTimeMetric_openCoordField, Fin.isValue, mul_zero, sub_zero, zero_add] at h
  rw [mvfderiv_radialTime_openCoordField U hφ x 0,
    mvfderiv_radialTime_openCoordField U hφ x 1] at h
  exact h

/-- Complete equivalence between `G_{μν} = T^{(m)}_{μν} + T^{(φ)}_{μν}` on `radialTimeMetric`
(with homogeneous `φ = φ(t)`) and Eqs. `fe1`--`fe4` (`main.tex:73, 78, 83, 88`). -/
theorem einsteinTensor_eq_totalEMT_iff (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (ρ p : U → ℝ) (V : ℝ → ℝ) (x : U) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let addot := deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0)
    let adp := deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0)
    let app := deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1)
    let phid := deriv φt (openPt x 0)
    let r := openPt x 1
    let g := radialTimeMetric U A hA hAne
    (einsteinTensor g x =
      perfectFluidEMT g (comovingVelocity U A) ρ p x +
        scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x) ↔
      (3 * ad ^ 2 - 3 * ap ^ 2 + 2 * a * app + 4 * a * ap / r =
          ρ x + 1 / 2 * a ^ 2 * phid ^ 2 + V (φt (openPt x 0))) ∧
        (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 4 * a * ap / r =
          p x + 1 / 2 * a ^ 2 * phid ^ 2 - V (φt (openPt x 0))) ∧
        (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 2 * a * ap / r - 2 * a * app =
          p x + 1 / 2 * a ^ 2 * phid ^ 2 - V (φt (openPt x 0))) ∧
        (2 * adp / a = 0) := by
  intro a ad ap addot adp app phid r g
  have ha0 : a ≠ 0 := hAne x
  have hr0 : r ≠ 0 := (openPt_r_pos x).ne'
  constructor
  · intro hE
    have h00 := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
      B (openCoordField U 0 x) (openCoordField U 0 x)) hE
    have h11 := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
      B (openCoordField U 1 x) (openCoordField U 1 x)) hE
    have h22 := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
      B (openCoordField U 2 x) (openCoordField U 2 x)) hE
    have h01 := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
      B (openCoordField U 0 x) (openCoordField U 1 x)) hE
    dsimp only [g] at h00 h11 h22 h01
    simp only [LinearMap.add_apply, einsteinTensor_radialTimeMetric_openCoordField,
      perfectFluidEMT_radialTime_openCoordField,
      scalarEMT_homogeneous_radialTime_openCoordField (hφ := hφ), Fin.isValue, add_zero]
      at h00 h11 h22 h01
    refine ⟨?_, ?_, ?_, h01⟩
    · have h00' := congrArg (fun z ↦ a ^ 2 * z) h00
      dsimp only [a, ad, ap, addot, adp, app, phid, r] at ha0 hr0 h00' ⊢
      field_simp [ha0, hr0] at h00'
      field_simp [hr0]
      linarith
    · have h11' := congrArg (fun z ↦ a ^ 2 * z) h11
      dsimp only [a, ad, ap, addot, adp, app, phid, r] at ha0 hr0 h11' ⊢
      field_simp [ha0, hr0] at h11'
      field_simp [hr0]
      linarith
    · have h22' := congrArg (fun z ↦ (a ^ 2 / r ^ 2) * z) h22
      dsimp only [a, ad, ap, addot, adp, app, phid, r] at ha0 hr0 h22' ⊢
      field_simp [ha0, hr0] at h22'
      field_simp [hr0]
      linarith
  · rintro ⟨hfe1, hfe2, hfe3, hfe4⟩
    refine bilinear_apply_fin4_ext (fun i ↦ openCoordField U i x) (span_openCoordField x)
      fun i j ↦ ?_
    dsimp only [g]
    simp only [LinearMap.add_apply, einsteinTensor_radialTimeMetric_openCoordField,
      perfectFluidEMT_radialTime_openCoordField,
      scalarEMT_homogeneous_radialTime_openCoordField (hφ := hφ)]
    induction i using fin4_elim <;> induction j using fin4_elim <;>
      simp only [Fin.isValue, add_zero]
    · dsimp only [a, ad, ap, addot, adp, app, phid, r] at hfe1 ⊢; rw [hfe1]; ring
    · exact hfe4
    · exact hfe4
    · dsimp only [a, ad, ap, addot, adp, app, phid, r] at hfe2 ⊢; rw [hfe2]; ring
    · dsimp only [a, ad, ap, addot, adp, app, phid, r] at hfe3 ⊢; rw [hfe3]; ring
    · dsimp only [a, ad, ap, addot, adp, app, phid, r] at hfe3 ⊢; rw [hfe3]; ring

/-- Exact coordinate formula for the d'Alembertian of a homogeneous scalar field `φ(t)`:
`□_g φ = A² (φ̈ - 2 (Ȧ / A) φ̇)` (`main.tex:94, 99`). -/
theorem dalembertian_homogeneous_radialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (x : U) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let phid := deriv φt (openPt x 0)
    let phiddot := deriv (deriv φt) (openPt x 0)
    (radialTimeMetric U A hA hAne).dalembertian (fun y : U ↦ φt (openPt y 0)) x =
      a ^ 2 * (phiddot - 2 * (ad / a) * phid) := by
  intro a ad phid phiddot
  let g := radialTimeMetric U A hA hAne
  let ψ : U → ℝ := fun y ↦ φt (openPt y 0)
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ ψ :=
    contMDiff_radialTime U (f := fun t _ : ℝ ↦ φt t) (hφ.comp contDiff_fst)
  have hd (k : Fin 4) (y : U) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ y (openCoordField U k y) =
        match k with | 0 => deriv φt (openPt y 0) | _ => 0 := by
    have h := mvfderiv_radialTime_openCoordField U (f := fun t _ : ℝ ↦ φt t)
      (hφ.comp contDiff_fst) y k
    fin_cases k <;> simpa [deriv_const'] using h
  have hhess (k : Fin 4) :
      g.hessian ψ x (openCoordField U k x) (openCoordField U k x) =
        match k with
        | 0 => phiddot + (ad / a) * phid
        | 1 => (ad / a) * phid
        | 2 => (openPt x 1 ^ 2 * ad / a) * phid
        | 3 => (openPt x 1 ^ 2 * Real.sin (openPt x 2) ^ 2 * ad / a) * phid := by
    rw [g.hessian_apply_eq_mvfderiv_sub hψ (openCoordField U k)
      (mdifferentiableAt_openCoordField U k x)]
    have hlc := leviCivitaConnection_radialTimeMetric_openCoordField U A hA hAne x k k
    have hsub0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ y (openCoordField U k y)) x
        (openCoordField U k x) = if k = 0 then phiddot else 0 := by
      induction k using fin4_elim
      · have heq : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ y
            (openCoordField U 0 y)) = fun y : U ↦ deriv φt (openPt y 0) :=
          funext fun y ↦ hd 0 y
        rw [heq]
        simpa using mvfderiv_radialTime_openCoordField U (f := fun t _ : ℝ ↦ deriv φt t)
          ((contDiff_deriv_one hφ).comp contDiff_fst) x 0
      · have heq : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ y
            (openCoordField U 1 y)) = fun _ : U ↦ (0 : ℝ) := funext fun y ↦ hd 1 y
        rw [heq, mvfderiv_const, _root_.zero_apply]; rfl
      · have heq : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ y
            (openCoordField U 2 y)) = fun _ : U ↦ (0 : ℝ) := funext fun y ↦ hd 2 y
        rw [heq, mvfderiv_const, _root_.zero_apply]; rfl
      · have heq : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ y
            (openCoordField U 3 y)) = fun _ : U ↦ (0 : ℝ) := funext fun y ↦ hd 3 y
        rw [heq, mvfderiv_const, _root_.zero_apply]; rfl
    rw [hsub0, hlc]
    induction k using fin4_elim <;>
      simp only [Fin.isValue, map_add, map_sub, map_smul, hd 0 x, hd 1 x, hd 2 x, smul_eq_mul,
        mul_zero, sub_zero] <;> norm_num <;> ring
  rw [← g.metricTrace_hessian_eq_dalembertian ψ x]
  change (radialTimeMetric U A hA hAne x).toBilinForm.metricTrace
    ((radialTimeMetric U A hA hAne).nondegenerate x) (g.hessian ψ x) = _
  rw [metricTrace_radialTimeMetric, hhess 0, hhess 1, hhess 2, hhess 3]
  have hr0 : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  have hs0 : Real.sin (openPt x 2) ≠ 0 := (openPt_sin_pos x).ne'
  have ha0 : a ≠ 0 := hAne x
  field_simp [hr0, hs0, ha0]
  ring

/-- Equivalence between `□_g φ + V'(φ) = 0` (`wave`, `main.tex:94`) and
`φ̈ - 2 (Ȧ / A) φ̇ + V'(φ) / A² = 0` (`wave2`, `main.tex:99`). -/
theorem kleinGordon_homogeneous_iff (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (V : ℝ → ℝ) (x : U) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let phid := deriv φt (openPt x 0)
    let phiddot := deriv (deriv φt) (openPt x 0)
    ((radialTimeMetric U A hA hAne).dalembertian (fun y : U ↦ φt (openPt y 0)) x +
        deriv V (φt (openPt x 0)) = 0) ↔
      phiddot - 2 * (ad / a) * phid + deriv V (φt (openPt x 0)) / a ^ 2 = 0 := by
  intro a ad phid phiddot
  rw [dalembertian_homogeneous_radialTime U A hA hAne hφ x]
  have ha0 : a ≠ 0 := hAne x
  have hrel : phiddot - 2 * (ad / a) * phid + deriv V (φt (openPt x 0)) / a ^ 2 =
      (a ^ 2 * (phiddot - 2 * (ad / a) * phid) + deriv V (φt (openPt x 0))) / a ^ 2 := by
    field_simp [ha0]
  constructor
  · intro h
    rw [hrel, h, zero_div]
  · intro h
    rw [hrel] at h
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 ha0)

end FieldEquations

/-! ### 3. Pressure Isotropy and Separable Conformal Factor (`A = β(t) - γ₀ r²`) -/

section IsotropyAndSeparability

/-- Pressure isotropy `A''/A - A'/(rA) = 0` (`main.tex:104`) from radial/angular field equations
`fe2` (`main.tex:78`) and `fe3` (`main.tex:83`). -/
theorem isotropy_of_fe2_fe3 (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (p : U → ℝ) (V : ℝ → ℝ) (x : U)
    (hE2 : einsteinTensor (radialTimeMetric U A hA hAne) x
        (openCoordField U 1 x) (openCoordField U 1 x) =
      (perfectFluidEMT (radialTimeMetric U A hA hAne) (comovingVelocity U A) (fun _ ↦ 0) p x +
        scalarEMT (radialTimeMetric U A hA hAne) (fun y : U ↦ φt (openPt y 0)) V x)
        (openCoordField U 1 x) (openCoordField U 1 x))
    (hE3 : einsteinTensor (radialTimeMetric U A hA hAne) x
        (openCoordField U 2 x) (openCoordField U 2 x) =
      (perfectFluidEMT (radialTimeMetric U A hA hAne) (comovingVelocity U A) (fun _ ↦ 0) p x +
        scalarEMT (radialTimeMetric U A hA hAne) (fun y : U ↦ φt (openPt y 0)) V x)
        (openCoordField U 2 x) (openCoordField U 2 x)) :
    let a := A (openPt x 0) (openPt x 1)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let app := deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1)
    let r := openPt x 1
    app / a - ap / (r * a) = 0 ∧ app - ap / r = 0 := by
  intro a ap app r
  have ha0 : a ≠ 0 := hAne x
  have hr0 : r ≠ 0 := (openPt_r_pos x).ne'
  simp only [LinearMap.add_apply, einsteinTensor_radialTimeMetric_openCoordField,
    perfectFluidEMT_radialTime_openCoordField,
    scalarEMT_homogeneous_radialTime_openCoordField (hφ := hφ), Fin.isValue] at hE2 hE3
  have h2' := congrArg (fun z ↦ a ^ 2 * z) hE2
  have h3' := congrArg (fun z ↦ (a ^ 2 / r ^ 2) * z) hE3
  dsimp only [a, ap, app, r] at ha0 hr0 h2' h3'
  field_simp [ha0, hr0] at h2' h3'
  have hsub : 2 * a * (r * app - ap) = 0 := by
    dsimp only [a, ap, app, r]
    linarith
  have hlin : r * app - ap = 0 := by
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd h (mul_ne_zero two_ne_zero ha0)
    · exact h
  constructor
  · dsimp only [a, ap, app, r]; field_simp [ha0, hr0]; linarith
  · dsimp only [a, ap, app, r]; field_simp [hr0]; linarith

private lemma eq_of_deriv_eq_zero_on_open_convex {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : Differentiable ℝ f) (hzero : ∀ x ∈ s, deriv f x = 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  refine hs_conv.is_const_of_fderivWithin_eq_zero hf.differentiableOn ?_ hx hy
  intro z hz
  rw [((hf z).hasDerivAt.hasFDerivAt.hasFDerivWithinAt).fderivWithin
    (hs_open.uniqueDiffWithinAt hz), hzero z hz]
  simp

/-- Integration of the pressure isotropy ODE `A''(t, r) = A'(t, r) / r` on an open convex
radial interval `I_r ⊆ (0, ∞)` (`evolution`, `main.tex:108`):
`A(t, r) = γ(t) r² + β(t)` with smooth coefficient functions `γ, β : ℝ → ℝ`. -/
theorem evolution_of_isotropy (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {I_t I_r : Set ℝ} (hIr_open : IsOpen I_r) (hIr_conv : Convex ℝ I_r)
    (hIr_pos : ∀ r ∈ I_r, 0 < r) {r₀ : ℝ} (hr₀ : r₀ ∈ I_r)
    (hiso : ∀ t ∈ I_t, ∀ r ∈ I_r,
      deriv (fun s ↦ deriv (fun u ↦ A t u) s) r -
        deriv (fun u ↦ A t u) r / r = 0) :
    let γ : ℝ → ℝ := fun t ↦ deriv (fun r ↦ A t r) r₀ / (2 * r₀)
    let β : ℝ → ℝ := fun t ↦ A t r₀ - γ t * r₀ ^ 2
    ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ β ∧
      ∀ t ∈ I_t, ∀ r ∈ I_r, A t r = γ t * r ^ 2 + β t := by
  intro γ β
  have hAp_cd : ContDiff ℝ ∞ (Function.uncurry fun t r ↦ deriv (fun u ↦ A t u) r) :=
    contDiff_deriv_snd hA
  have hAp_t (r : ℝ) : ContDiff ℝ ∞ (fun t ↦ deriv (fun u ↦ A t u) r) :=
    hAp_cd.comp (contDiff_id.prodMk (contDiff_const (c := r)))
  have hA_t (r : ℝ) : ContDiff ℝ ∞ (fun t ↦ A t r) :=
    hA.comp (contDiff_id.prodMk (contDiff_const (c := r)))
  have hγ_cd : ContDiff ℝ ∞ γ := (hAp_t r₀).div_const (2 * r₀)
  have hβ_cd : ContDiff ℝ ∞ β := (hA_t r₀).sub (hγ_cd.mul contDiff_const)
  refine ⟨hγ_cd, hβ_cd, fun t ht r hr ↦ ?_⟩
  have hA_r : ContDiff ℝ ∞ (fun u ↦ A t u) :=
    hA.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hAp_r : ContDiff ℝ ∞ (fun u ↦ deriv (fun s ↦ A t s) u) := contDiff_deriv_one hA_r
  have hq : ∀ s ∈ I_r, deriv (fun u ↦ deriv (fun v ↦ A t v) u / u) s = 0 := by
    intro s hs
    have hs0 : s ≠ 0 := (hIr_pos s hs).ne'
    have hd1 : HasDerivAt (fun u ↦ deriv (fun v ↦ A t v) u)
        (deriv (fun u ↦ deriv (fun v ↦ A t v) u) s) s :=
      ((hAp_r.differentiable (by simp)) s).hasDerivAt
    have hd2 : HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id s
    change deriv ((fun u ↦ deriv (fun v ↦ A t v) u) / fun u ↦ u) s = 0
    rw [(hd1.div hd2 hs0).deriv]
    have hsi : deriv (fun u ↦ deriv (fun v ↦ A t v) u) s = deriv (fun v ↦ A t v) s / s :=
      sub_eq_zero.mp (hiso t ht s hs)
    rw [hsi]
    field_simp [hs0]
    ring
  let g_q : ℝ → ℝ := fun u ↦ deriv (fun v ↦ A t v) u / u
  have hq_at : ∀ s ∈ I_r, DifferentiableAt ℝ g_q s := fun s hs ↦
    ((hAp_r.differentiable (by simp)) s).div differentiableAt_id (hIr_pos s hs).ne'
  have hq_const : ∀ s ∈ I_r, g_q s = g_q r₀ := by
    intro s hs
    refine hIr_conv.is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hq_at u hu).differentiableWithinAt) (fun u hu ↦ ?_) hs hr₀
    rw [((hq_at u hu).hasDerivAt.hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (hIr_open.uniqueDiffWithinAt hu), hq u hu]
    simp
  have hAp_formula : ∀ s ∈ I_r, deriv (fun v ↦ A t v) s = 2 * γ t * s := by
    intro s hs
    have hs0 : s ≠ 0 := (hIr_pos s hs).ne'
    have hr₀0 : r₀ ≠ 0 := (hIr_pos r₀ hr₀).ne'
    have hcs := hq_const s hs
    dsimp only [g_q, γ] at hcs ⊢
    field_simp [hs0, hr₀0] at hcs ⊢
    linarith
  let h : ℝ → ℝ := fun u ↦ A t u - (γ t * u ^ 2 + β t)
  have hh_diff : Differentiable ℝ h :=
    (hA_r.differentiable (by simp)).sub
      ((differentiable_const _ |>.mul (differentiable_pow 2)).add (differentiable_const _))
  have hh_zero : h r = h r₀ := by
    refine eq_of_deriv_eq_zero_on_open_convex hIr_open hIr_conv hh_diff (fun s hs ↦ ?_) hr hr₀
    have hd1 : HasDerivAt (fun u ↦ A t u) (deriv (fun v ↦ A t v) s) s :=
      ((hA_r.differentiable (by simp)) s).hasDerivAt
    have hd2 : HasDerivAt (fun u ↦ γ t * u ^ 2 + β t) (2 * γ t * s) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
      simpa using ((hsq.const_mul (γ t)).add_const (β t)).congr_deriv (by ring)
    change deriv ((fun u ↦ A t u) - fun u ↦ γ t * u ^ 2 + β t) s = 0
    rw [(hd1.sub hd2).deriv, hAp_formula s hs, sub_self]
  have hr₀_zero : h r₀ = 0 := by simp [h, β]
  rw [hr₀_zero] at hh_zero
  linarith [show h r = A t r - (γ t * r ^ 2 + β t) from rfl]

/-- Separable conformal factor `A(t, r) = β(t) - γ₀ r²` (`evoluf`, `main.tex:112`) from pressure
isotropy together with the mixed field equation `Ȧ' = 0` (`fe4`, `main.tex:88`). -/
theorem evoluf_of_isotropy_fe4 (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {I_t I_r : Set ℝ} (hIt_open : IsOpen I_t) (hIt_conv : Convex ℝ I_t)
    (hIr_open : IsOpen I_r) (hIr_conv : Convex ℝ I_r) (hIr_pos : ∀ r ∈ I_r, 0 < r)
    {t₀ r₀ : ℝ} (ht₀ : t₀ ∈ I_t) (hr₀ : r₀ ∈ I_r)
    (hiso : ∀ t ∈ I_t, ∀ r ∈ I_r,
      deriv (fun s ↦ deriv (fun u ↦ A t u) s) r -
        deriv (fun u ↦ A t u) r / r = 0)
    (hfe4 : ∀ t ∈ I_t, ∀ r ∈ I_r,
      deriv (fun s ↦ deriv (fun u ↦ A s u) r) t = 0) :
    let γ₀ : ℝ := -(deriv (fun r ↦ A t₀ r) r₀ / (2 * r₀))
    let β : ℝ → ℝ := fun t ↦ A t r₀ + γ₀ * r₀ ^ 2
    ContDiff ℝ ∞ β ∧ ∀ t ∈ I_t, ∀ r ∈ I_r, A t r = β t - γ₀ * r ^ 2 := by
  intro γ₀ β
  obtain ⟨hγ_cd, _, hev⟩ := evolution_of_isotropy A hA hIr_open hIr_conv hIr_pos hr₀ hiso
  have hγ_const : ∀ t ∈ I_t, deriv (fun r ↦ A t r) r₀ / (2 * r₀) = -γ₀ := by
    intro t ht
    have hconst : (fun u ↦ deriv (fun r ↦ A u r) r₀ / (2 * r₀)) t =
        (fun u ↦ deriv (fun r ↦ A u r) r₀ / (2 * r₀)) t₀ := by
      refine eq_of_deriv_eq_zero_on_open_convex hIt_open hIt_conv
        (hγ_cd.differentiable (by simp)) (fun s hs ↦ ?_) ht ht₀
      rw [deriv_div_const, hfe4 s hs r₀ hr₀, zero_div]
    simpa [γ₀] using hconst
  have hA_t (r : ℝ) : ContDiff ℝ ∞ (fun t ↦ A t r) :=
    hA.comp (contDiff_id.prodMk (contDiff_const (c := r)))
  refine ⟨(hA_t r₀).add contDiff_const, fun t ht r hr ↦ ?_⟩
  have hev' := hev t ht r hr
  dsimp only at hev'
  rw [hev', hγ_const t ht]
  dsimp only [β]
  ring

end IsotropyAndSeparability

end Papers.arxiv_2605_28246

end
