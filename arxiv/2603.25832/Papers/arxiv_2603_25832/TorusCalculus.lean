module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Ilin, Jingwei Hu, "A Neural
   Score-Based Particle Method for the Vlasov-Maxwell-Landau System", arXiv:2603.25832 (v1),
   https://arxiv.org/abs/2603.25832v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.NonlinearKineticDecoupling.VlasovGevrey
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact

/-!
# Periodic 3-Torus Differential Calculus and Steady-State PDE Identities

This module develops periodic spatial vector calculus on the three-dimensional unit torus
$\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$ (`UnitAddTorus (Fin 3)`), building directly on the
canonical quotient projection `MeasureTheory.toUnitAddTorus`, tangent Fréchet derivative
`MeasureTheory.torusFDeriv`, gradient `MeasureTheory.unitTorusGrad`, and Laplacian
`MeasureTheory.unitTorusLaplacian` together with the Euclidean cross product
`TauCeti.PDE.crossProduct3D`.

## Main declarations

- **Differential operators and regularity**: `torusPartial`, `torusDiv`, `torusCurl`, `IsTorusC1`,
  `IsTorusC2`, and coordinate/linearity/product/Schwarz-commutativity lemmas.
- **Volume and integration by parts**: `volume_unitAddTorus_three`,
  `volume_real_unitAddTorus_three`, `integral_torusPartial_eq_zero`, `integral_torusPartial_mul`,
  `integral_torusDiv_eq_zero`, `integral_torusCurl_eq_zero`, and `torusDiv_cross_const_right`.
- **Zero-gradient constancy**: `eq_const_of_torusPartial_eq_zero` and
  `eq_const_of_unitTorusGrad_eq_zero`.
- **Extremum Laplacian tests and Poisson–Boltzmann maximum principle**:
  `unitTorusLaplacian_nonpos_of_isMax`, `unitTorusLaplacian_nonneg_of_isMin`, and
  `eq_const_of_unitTorusLaplacian_log_eq_sub`.
- **Harmonic vector-field constancy**: `eq_const_of_torusDiv_eq_zero_of_torusCurl_eq_zero`.

## Source correspondence

- `\label{eq:maxwell_full}`, `\label{eq:vpl_2}`: `torusPartial`, `torusDiv`, `torusCurl`,
  `IsTorusC1`, `IsTorusC2`.
- `\label{thm:equilibrium}` (Step 4, Ampère-law cross-divergence identity):
  `torusDiv_cross_const_right`, `integral_torusDiv_eq_zero`.
- `\label{thm:equilibrium}`, `\label{thm:equilibrium_vpl}` (Step 5, `\label{eq:poisson_boltzmann}`
  maximum principle): `unitTorusLaplacian_nonpos_of_isMax`, `unitTorusLaplacian_nonneg_of_isMin`,
  `eq_const_of_unitTorusLaplacian_log_eq_sub`.
- `\label{thm:equilibrium}` (Step 6, divergence-curl magnetic uniformity):
  `eq_const_of_torusDiv_eq_zero_of_torusCurl_eq_zero`.
- `\label{thm:equilibrium}` (Step 7, Faraday mean-magnetic-field conservation):
  `integral_torusCurl_eq_zero`, `volume_unitAddTorus_three`, `volume_real_unitAddTorus_three`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2603_25832

/-! ### Section 1: Spatial Partial Derivatives, Divergence, Curl, and Toroidal Regularity -/

section Definitions

/-- Coordinate partial derivative $\partial_{x_i} u(x)$ on $\mathbb{T}^3$ along the $i$-th
standard basis direction `EuclideanSpace.single i 1`. -/
noncomputable def torusPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (u : UnitAddTorus (Fin 3) → F) (x : UnitAddTorus (Fin 3)) : F :=
  MeasureTheory.torusFDeriv u x (EuclideanSpace.single i 1)

lemma torusPartial_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (u : UnitAddTorus (Fin 3) → F) (x : UnitAddTorus (Fin 3)) :
    torusPartial i u x = MeasureTheory.torusFDeriv u x (EuclideanSpace.single i 1) := rfl

lemma unitTorusGrad_apply_eq_torusPartial (u : UnitAddTorus (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3) :
    MeasureTheory.unitTorusGrad u x i = torusPartial i u x := rfl

lemma unitTorusLaplacian_eq_sum_torusPartial (u : UnitAddTorus (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) :
    MeasureTheory.unitTorusLaplacian u x =
      ∑ i : Fin 3, torusPartial i (torusPartial i u) x := rfl

/-- Spatial divergence $\nabla_x \cdot F(x) = \sum_{i=0}^2 \partial_{x_i} F_i(x)$ of a vector field
$F : \mathbb{T}^3 \to \mathbb{R}^3$. -/
noncomputable def torusDiv (F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) : ℝ :=
  ∑ i : Fin 3, torusPartial i (fun y ↦ F y i) x

lemma torusDiv_def (F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) :
    torusDiv F x = ∑ i : Fin 3, torusPartial i (fun y ↦ F y i) x := rfl

/-- Spatial curl $\nabla_x \times F(x) \in \mathbb{R}^3$ of a vector field
$F : \mathbb{T}^3 \to \mathbb{R}^3$. -/
noncomputable def torusCurl (F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![torusPartial 1 (fun y ↦ F y 2) x - torusPartial 2 (fun y ↦ F y 1) x,
      torusPartial 2 (fun y ↦ F y 0) x - torusPartial 0 (fun y ↦ F y 2) x,
      torusPartial 0 (fun y ↦ F y 1) x - torusPartial 1 (fun y ↦ F y 0) x]

@[simp, grind =]
lemma torusCurl_apply_zero (F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) :
    torusCurl F x 0 =
      torusPartial 1 (fun y ↦ F y 2) x - torusPartial 2 (fun y ↦ F y 1) x := rfl

@[simp, grind =]
lemma torusCurl_apply_one (F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) :
    torusCurl F x 1 =
      torusPartial 2 (fun y ↦ F y 0) x - torusPartial 0 (fun y ↦ F y 2) x := rfl

@[simp, grind =]
lemma torusCurl_apply_two (F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) :
    torusCurl F x 2 =
      torusPartial 0 (fun y ↦ F y 1) x - torusPartial 1 (fun y ↦ F y 0) x := rfl

/-- Continuous first-order differentiability ($C^1$) on $\mathbb{T}^3$, defined via local
Euclidean lifts $h \mapsto u(x_0 + h \bmod \mathbb{Z}^3)$. -/
def IsTorusC1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : UnitAddTorus (Fin 3) → F) : Prop :=
  ∀ x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin 3) ↦ u (x₀ + MeasureTheory.toUnitAddTorus h))

/-- Continuous second-order differentiability ($C^2$) on $\mathbb{T}^3$, defined via local
Euclidean lifts $h \mapsto u(x_0 + h \bmod \mathbb{Z}^3)$. -/
def IsTorusC2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : UnitAddTorus (Fin 3) → F) : Prop :=
  ∀ x₀, ContDiff ℝ 2 (fun h : EuclideanSpace ℝ (Fin 3) ↦ u (x₀ + MeasureTheory.toUnitAddTorus h))

/-- Every $C^2$ function on $\mathbb{T}^3$ is $C^1$. -/
lemma IsTorusC2.isTorusC1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC2 u) : IsTorusC1 u :=
  fun x₀ ↦ (hu x₀).of_le (by norm_num)

end Definitions

/-! ### Section 2: Quotient Topology, Regularity Propagation, and Partial-Derivative Calculus -/

section RegularityAndPartials

private lemma isQuotientMap_toUnitAddTorus :
    Topology.IsQuotientMap
      (MeasureTheory.toUnitAddTorus : EuclideanSpace ℝ (Fin 3) → UnitAddTorus (Fin 3)) := by
  have hpi : IsOpenQuotientMap
      (Pi.map fun _ : Fin 3 ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  have hlp : Topology.IsQuotientMap
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.isQuotientMap
  have hcomp : (Pi.map fun _ : Fin 3 ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle)) ∘
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph =
      (MeasureTheory.toUnitAddTorus : EuclideanSpace ℝ (Fin 3) → UnitAddTorus (Fin 3)) := rfl
  rw [← hcomp]
  exact hpi.isQuotientMap.comp hlp

private lemma continuous_iff_comp_toUnitAddTorus {X : Type*} [TopologicalSpace X]
    (u : UnitAddTorus (Fin 3) → X) :
    Continuous u ↔ Continuous (u ∘ MeasureTheory.toUnitAddTorus) :=
  isQuotientMap_toUnitAddTorus.continuous_iff (g := u)

/-- Every $C^1$ map on $\mathbb{T}^3$ is continuous. -/
lemma IsTorusC1.continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC1 u) : Continuous u := by
  rw [continuous_iff_comp_toUnitAddTorus]
  have h0 : (u ∘ MeasureTheory.toUnitAddTorus) =
      fun h : EuclideanSpace ℝ (Fin 3) ↦ u (0 + MeasureTheory.toUnitAddTorus h) := by
    ext h; simp
  rw [h0]
  exact (hu 0).continuous

/-- Every $C^2$ map on $\mathbb{T}^3$ is continuous. -/
lemma IsTorusC2.continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC2 u) : Continuous u :=
  hu.isTorusC1.continuous

private lemma torusFDeriv_add_toUnitAddTorus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC1 u)
    (x₀ : UnitAddTorus (Fin 3)) (h : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.torusFDeriv u (x₀ + MeasureTheory.toUnitAddTorus h) =
      fderiv ℝ (fun k : EuclideanSpace ℝ (Fin 3) ↦ u (x₀ + MeasureTheory.toUnitAddTorus k)) h := by
  let g : EuclideanSpace ℝ (Fin 3) → F := fun k ↦ u (x₀ + MeasureTheory.toUnitAddTorus k)
  have hg : DifferentiableAt ℝ g h := (hu x₀).differentiable one_ne_zero h
  have hshift : (fun k : EuclideanSpace ℝ (Fin 3) ↦
      u ((x₀ + MeasureTheory.toUnitAddTorus h) + MeasureTheory.toUnitAddTorus k)) =
      g ∘ (fun k ↦ h + k) := by
    ext k
    simp only [Function.comp_apply, g, MeasureTheory.toUnitAddTorus_add, add_assoc]
  have hlin : HasFDerivAt (fun k : EuclideanSpace ℝ (Fin 3) ↦ h + k)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
    simpa using (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).const_add h
  have hg0 : HasFDerivAt g (fderiv ℝ g h) (h + 0) := by
    simpa using hg.hasFDerivAt
  have hcomp : HasFDerivAt (g ∘ fun k ↦ h + k) (fderiv ℝ g h) 0 := by
    simpa using hg0.comp (0 : EuclideanSpace ℝ (Fin 3)) hlin
  rw [MeasureTheory.torusFDeriv_def, hshift, hcomp.fderiv]

/-- Coordinate partial derivatives of a $C^1$ map on $\mathbb{T}^3$ are continuous. -/
lemma IsTorusC1.continuous_torusPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC1 u) (i : Fin 3) :
    Continuous (torusPartial i u) := by
  rw [continuous_iff_comp_toUnitAddTorus]
  have hcomp : (torusPartial i u ∘ MeasureTheory.toUnitAddTorus) = fun h ↦
      fderiv ℝ (fun k : EuclideanSpace ℝ (Fin 3) ↦ u (0 + MeasureTheory.toUnitAddTorus k)) h
        (EuclideanSpace.single i 1) := by
    ext h
    simp only [Function.comp_apply, torusPartial_def]
    rw [← zero_add (MeasureTheory.toUnitAddTorus h), torusFDeriv_add_toUnitAddTorus hu 0 h]
  rw [hcomp]
  exact ((hu 0).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Coordinate partial derivatives of a $C^2$ map on $\mathbb{T}^3$ are $C^1$. -/
lemma IsTorusC2.isTorusC1_torusPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC2 u) (i : Fin 3) :
    IsTorusC1 (torusPartial i u) := by
  intro x₀
  have heq : (fun h : EuclideanSpace ℝ (Fin 3) ↦
      torusPartial i u (x₀ + MeasureTheory.toUnitAddTorus h)) = fun h ↦
      fderiv ℝ (fun k : EuclideanSpace ℝ (Fin 3) ↦ u (x₀ + MeasureTheory.toUnitAddTorus k)) h
        (EuclideanSpace.single i 1) := by
    ext h
    simp only [torusPartial_def, torusFDeriv_add_toUnitAddTorus hu.isTorusC1 x₀ h]
  rw [heq]
  exact ((hu x₀).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Schwarz symmetry of mixed second partial derivatives on $\mathbb{T}^3$ for $C^2$ maps. -/
lemma torusPartial_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC2 u) (i j : Fin 3)
    (x : UnitAddTorus (Fin 3)) :
    torusPartial i (torusPartial j u) x = torusPartial j (torusPartial i u) x := by
  let g : EuclideanSpace ℝ (Fin 3) → F := fun k ↦ u (x + MeasureTheory.toUnitAddTorus k)
  have hg2 : ContDiff ℝ 2 g := hu x
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg2.fderiv_right (m := 1) (by norm_num)
  have hstep (a b : Fin 3) :
      torusPartial a (torusPartial b u) x =
        fderiv ℝ (fderiv ℝ g) 0 (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have heq : (fun h : EuclideanSpace ℝ (Fin 3) ↦
        torusPartial b u (x + MeasureTheory.toUnitAddTorus h)) =
        fun h ↦ fderiv ℝ g h (EuclideanSpace.single b 1) := by
      ext h
      simp only [torusPartial_def, torusFDeriv_add_toUnitAddTorus hu.isTorusC1 x h]
      rfl
    rw [torusPartial_def, MeasureTheory.torusFDeriv_def, heq,
      fderiv_clm_apply (hg1.differentiable one_ne_zero 0) (differentiableAt_const _)]
    simp
  rw [hstep i j, hstep j i]
  exact hg2.contDiffAt.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

/-- Each Euclidean coordinate of a $C^1$ vector field on $\mathbb{T}^3$ is $C^1$. -/
lemma IsTorusC1.coord {F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTorusC1 F) (j : Fin 3) : IsTorusC1 (fun x ↦ F x j) :=
  fun x₀ ↦ by simpa [Function.comp_def] using (EuclideanSpace.proj j).contDiff.comp (hF x₀)

/-- Each Euclidean coordinate of a $C^2$ vector field on $\mathbb{T}^3$ is $C^2$. -/
lemma IsTorusC2.coord {F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTorusC2 F) (j : Fin 3) : IsTorusC2 (fun x ↦ F x j) :=
  fun x₀ ↦ by simpa [Function.comp_def] using (EuclideanSpace.proj j).contDiff.comp (hF x₀)

/-- Pointwise product of two $C^1$ scalar functions on $\mathbb{T}^3$ is $C^1$. -/
lemma IsTorusC1.mul {u v : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u) (hv : IsTorusC1 v) :
    IsTorusC1 (fun x ↦ u x * v x) :=
  fun x₀ ↦ (hu x₀).mul (hv x₀)

/-- Logarithm of a strictly positive $C^2$ scalar function on $\mathbb{T}^3$ is $C^2$. -/
lemma IsTorusC2.log {ρ : UnitAddTorus (Fin 3) → ℝ} (hρ : IsTorusC2 ρ) (hpos : ∀ x, 0 < ρ x) :
    IsTorusC2 (fun x ↦ Real.log (ρ x)) :=
  fun x₀ ↦ (hρ x₀).log fun k ↦ (hpos (x₀ + MeasureTheory.toUnitAddTorus k)).ne'

private lemma IsTorusC1.differentiableAt_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : UnitAddTorus (Fin 3) → F} (hu : IsTorusC1 u) (x : UnitAddTorus (Fin 3)) :
    DifferentiableAt ℝ
      (fun h : EuclideanSpace ℝ (Fin 3) ↦ u (x + MeasureTheory.toUnitAddTorus h)) 0 :=
  (hu x).differentiable one_ne_zero 0

lemma torusPartial_sub {u v : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u) (hv : IsTorusC1 v)
    (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    torusPartial i (fun y ↦ u y - v y) x = torusPartial i u x - torusPartial i v x := by
  simp only [torusPartial_def, MeasureTheory.torusFDeriv_def]
  rw [fderiv_fun_sub (hu.differentiableAt_lift x) (hv.differentiableAt_lift x), sub_apply]

lemma torusPartial_mul_const {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u) (c : ℝ)
    (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    torusPartial i (fun y ↦ u y * c) x = torusPartial i u x * c := by
  simp only [torusPartial_def, MeasureTheory.torusFDeriv_def]
  rw [fderiv_mul_const (hu.differentiableAt_lift x), smul_apply, smul_eq_mul, mul_comm]

lemma torusPartial_mul {u v : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u) (hv : IsTorusC1 v)
    (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    torusPartial i (fun y ↦ u y * v y) x =
      torusPartial i u x * v x + u x * torusPartial i v x := by
  simp only [torusPartial_def, MeasureTheory.torusFDeriv_def]
  rw [fderiv_fun_mul (hu.differentiableAt_lift x) (hv.differentiableAt_lift x)]
  simp only [add_apply, smul_apply, smul_eq_mul, add_zero, MeasureTheory.toUnitAddTorus_zero]
  ring

lemma torusPartial_neg {u : UnitAddTorus (Fin 3) → ℝ} (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    torusPartial i (fun y ↦ -u y) x = -torusPartial i u x := by
  simp only [torusPartial_def, MeasureTheory.torusFDeriv_def, fderiv_fun_neg, neg_apply]

end RegularityAndPartials

/-! ### Section 3: Torus Volume, Fundamental Theorem of Calculus, and Integration by Parts -/

section Integration

/-- The Haar volume of the three-dimensional unit torus $\mathbb{T}^3$ is $1$. -/
theorem volume_unitAddTorus_three :
    (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 3))) Set.univ = 1 :=
  measure_univ

/-- The real Haar volume of the three-dimensional unit torus $\mathbb{T}^3$ is $1$. -/
theorem volume_real_unitAddTorus_three :
    MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))) = 1 := by
  simp [Measure.real]

private lemma hasDerivAt_torusSlice {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u)
    (x₀ : UnitAddTorus (Fin 3)) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (x₀ + MeasureTheory.toUnitAddTorus (s • EuclideanSpace.single i 1)))
      (torusPartial i u (x₀ + MeasureTheory.toUnitAddTorus (t • EuclideanSpace.single i 1))) t := by
  let xt := x₀ + MeasureTheory.toUnitAddTorus (t • EuclideanSpace.single i 1)
  have hshift :
      (fun r : ℝ ↦ u (x₀ + MeasureTheory.toUnitAddTorus ((t + r) • EuclideanSpace.single i 1))) =
      fun r ↦ u (xt + MeasureTheory.toUnitAddTorus (r • EuclideanSpace.single i 1)) := by
    ext r
    simp only [xt, add_smul, MeasureTheory.toUnitAddTorus_add, add_assoc]
  have hline : HasDerivAt (fun r : ℝ ↦ r • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hd : HasFDerivAt
      (fun h : EuclideanSpace ℝ (Fin 3) ↦ u (xt + MeasureTheory.toUnitAddTorus h))
      (MeasureTheory.torusFDeriv u xt) ((fun r : ℝ ↦ r • EuclideanSpace.single i (1 : ℝ)) 0) := by
    simpa [MeasureTheory.torusFDeriv_def] using (hu.differentiableAt_lift xt).hasFDerivAt
  have hcomp : HasDerivAt
      ((fun h : EuclideanSpace ℝ (Fin 3) ↦ u (xt + MeasureTheory.toUnitAddTorus h)) ∘
        (fun r : ℝ ↦ r • EuclideanSpace.single i (1 : ℝ)))
      (torusPartial i u xt) 0 :=
    hd.comp_hasDerivAt 0 hline
  rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp ⊢
  have hshift' (r : ℝ) := congr_fun hshift r
  simp_rw [hshift']
  simpa [Function.comp_def, xt] using hcomp

private lemma piFinSuccAbove_symm_coe_eq_add (i : Fin 3)
    (y : Fin 2 → UnitAddCircle) (t : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) i).symm
      ((t : UnitAddCircle), y) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) i).symm (0, y) +
        MeasureTheory.toUnitAddTorus (t • EuclideanSpace.single i 1) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [hj]

/-- Fundamental Theorem of Calculus on $\mathbb{T}^3$: the integral of any coordinate partial
derivative of a $C^1$ periodic function vanishes. -/
theorem integral_torusPartial_eq_zero {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u)
    (i : Fin 3) :
    ∫ x : UnitAddTorus (Fin 3), torusPartial i u x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) i
  have hint : Integrable (torusPartial i u) volume :=
    (hu.continuous_torusPartial i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_prod : Integrable (fun p : UnitAddCircle × (Fin 2 → UnitAddCircle) ↦
      torusPartial i u (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  have hsplit : ∫ x : UnitAddTorus (Fin 3), torusPartial i u x =
      ∫ p : UnitAddCircle × (Fin 2 → UnitAddCircle),
        torusPartial i u (e.symm p) ∂(volume.prod volume) := by
    have hc := hmp.integral_comp' (fun p : UnitAddCircle × (Fin 2 → UnitAddCircle) ↦
      torusPartial i u (e.symm p))
    simp only [e.symm_apply_apply] at hc
    convert hc.symm
    exact hc.symm
  rw [hsplit, MeasureTheory.integral_prod_symm _ hint_prod]
  have hinner : ∀ y : Fin 2 → UnitAddCircle,
      ∫ θ : UnitAddCircle, torusPartial i u (e.symm (θ, y)) = 0 := by
    intro y
    let x₀ := e.symm (0, y)
    let φ : ℝ → ℝ := fun t ↦
      u (x₀ + MeasureTheory.toUnitAddTorus (t • EuclideanSpace.single i 1))
    have hderiv : ∀ t : ℝ, deriv φ t = torusPartial i u (e.symm ((t : UnitAddCircle), y)) := by
      intro t
      rw [piFinSuccAbove_symm_coe_eq_add i y t]
      exact (hasDerivAt_torusSlice hu x₀ i t).deriv
    rw [← UnitAddCircle.integral_preimage 0]
    simp_rw [← hderiv]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 0 + 1)]
    have hcont_deriv : Continuous (deriv φ) :=
      ((hu.continuous_torusPartial i).comp (Continuous.add continuous_const
        (MeasureTheory.continuous_toUnitAddTorus.comp
          (continuous_id.smul continuous_const)))).congr
        fun t ↦ (hasDerivAt_torusSlice hu x₀ i t).deriv.symm
    have hint_φ : IntervalIntegrable (deriv φ) volume 0 (0 + 1) :=
      hcont_deriv.intervalIntegrable 0 (0 + 1)
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ (hasDerivAt_torusSlice hu x₀ i t).differentiableAt) hint_φ]
    have h1 : ((1 : ℝ) : UnitAddCircle) = 0 :=
      AddCircle.coe_period 1
    have hto1 : MeasureTheory.toUnitAddTorus ((1 : ℝ) • EuclideanSpace.single i 1) = 0 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj]
    rw [zero_add, hto1, zero_smul, MeasureTheory.toUnitAddTorus_zero, add_zero, sub_self]
  simp [hinner]

/-- Integration by parts on $\mathbb{T}^3$ along coordinate $i$:
$\int_{\mathbb{T}^3} (\partial_{x_i} u)\, v \, dx =
-\int_{\mathbb{T}^3} u\, (\partial_{x_i} v) \, dx$. -/
theorem integral_torusPartial_mul {u v : UnitAddTorus (Fin 3) → ℝ}
    (hu : IsTorusC1 u) (hv : IsTorusC1 v) (i : Fin 3) :
    ∫ x : UnitAddTorus (Fin 3), torusPartial i u x * v x =
      - ∫ x : UnitAddTorus (Fin 3), u x * torusPartial i v x := by
  have hprod := integral_torusPartial_eq_zero (hu.mul hv) i
  simp_rw [torusPartial_mul hu hv i] at hprod
  have hint1 : Integrable (fun x ↦ torusPartial i u x * v x) volume :=
    ((hu.continuous_torusPartial i).mul hv.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ u x * torusPartial i v x) volume :=
    (hu.continuous.mul (hv.continuous_torusPartial i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2] at hprod
  linarith

/-- Divergence theorem on $\mathbb{T}^3$: the integral of the divergence of any $C^1$ vector field
vanishes. -/
theorem integral_torusDiv_eq_zero {F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTorusC1 F) :
    ∫ x : UnitAddTorus (Fin 3), torusDiv F x = 0 := by
  simp only [torusDiv_def, Fin.sum_univ_three]
  have hint (i : Fin 3) : Integrable (torusPartial i (fun y ↦ F y i)) volume :=
    ((hF.coord i).continuous_torusPartial i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (f := fun x ↦ torusPartial 0 (fun y ↦ F y 0) x +
        torusPartial 1 (fun y ↦ F y 1) x) (g := torusPartial 2 (fun y ↦ F y 2))
      ((hint 0).add (hint 1)) (hint 2),
    integral_add (f := torusPartial 0 (fun y ↦ F y 0)) (g := torusPartial 1 (fun y ↦ F y 1))
      (hint 0) (hint 1),
    integral_torusPartial_eq_zero (hF.coord 0) 0,
    integral_torusPartial_eq_zero (hF.coord 1) 1,
    integral_torusPartial_eq_zero (hF.coord 2) 2]
  ring

/-- The integral of the curl of any $C^1$ vector field on $\mathbb{T}^3$ vanishes. -/
theorem integral_torusCurl_eq_zero {E : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsTorusC1 E) :
    ∫ x : UnitAddTorus (Fin 3), torusCurl E x = 0 := by
  ext i
  have hint : Integrable (torusCurl E) volume := by
    have hcont : Continuous (torusCurl E) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun j ↦ ?_)
      fin_cases j <;>
        exact ((hE.coord _).continuous_torusPartial _).sub ((hE.coord _).continuous_torusPartial _)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hproj : (∫ x : UnitAddTorus (Fin 3), torusCurl E x) i =
      ∫ x : UnitAddTorus (Fin 3), torusCurl E x i :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integral_comp_comm hint).symm
  rw [hproj, PiLp.zero_apply]
  have hsub (a b : Fin 3) :
      ∫ x : UnitAddTorus (Fin 3),
        (torusPartial a (fun y ↦ E y b) x - torusPartial b (fun y ↦ E y a) x) = 0 := by
    rw [integral_sub
      (((hE.coord b).continuous_torusPartial a).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hE.coord a).continuous_torusPartial b).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      integral_torusPartial_eq_zero (hE.coord b) a,
      integral_torusPartial_eq_zero (hE.coord a) b, sub_self]
  fin_cases i
  · exact hsub 1 2
  · exact hsub 2 0
  · exact hsub 0 1

/-- Vector-calculus identity $\nabla_x \cdot (B(x) \times u) = u \cdot (\nabla_x \times B(x))$
for a $C^1$ vector field $B : \mathbb{T}^3 \to \mathbb{R}^3$ and constant $u \in \mathbb{R}^3$. -/
theorem torusDiv_cross_const_right {B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsTorusC1 B) (u : EuclideanSpace ℝ (Fin 3)) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y ↦ PaperLib.PDE.crossProduct3D (B y) u) x = inner ℝ u (torusCurl B x) := by
  rw [torusDiv_def, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
  have h0 : (fun y ↦ PaperLib.PDE.crossProduct3D (B y) u 0) =
      fun y ↦ B y 1 * u 2 - B y 2 * u 1 := by
    ext y; simp [PaperLib.PDE.crossProduct3D_def, crossProduct]
  have h1 : (fun y ↦ PaperLib.PDE.crossProduct3D (B y) u 1) =
      fun y ↦ B y 2 * u 0 - B y 0 * u 2 := by
    ext y; simp [PaperLib.PDE.crossProduct3D_def, crossProduct]
  have h2 : (fun y ↦ PaperLib.PDE.crossProduct3D (B y) u 2) =
      fun y ↦ B y 0 * u 1 - B y 1 * u 0 := by
    ext y; simp [PaperLib.PDE.crossProduct3D_def, crossProduct]
  rw [h0, h1, h2]
  simp only [RCLike.inner_apply, conj_trivial,
    torusCurl_apply_zero, torusCurl_apply_one, torusCurl_apply_two]
  rw [torusPartial_sub ((hB.coord 1).mul (fun _ ↦ contDiff_const))
        ((hB.coord 2).mul (fun _ ↦ contDiff_const)) 0 x,
      torusPartial_sub ((hB.coord 2).mul (fun _ ↦ contDiff_const))
        ((hB.coord 0).mul (fun _ ↦ contDiff_const)) 1 x,
      torusPartial_sub ((hB.coord 0).mul (fun _ ↦ contDiff_const))
        ((hB.coord 1).mul (fun _ ↦ contDiff_const)) 2 x,
      torusPartial_mul_const (hB.coord 1) (u 2) 0 x,
      torusPartial_mul_const (hB.coord 2) (u 1) 0 x,
      torusPartial_mul_const (hB.coord 2) (u 0) 1 x,
      torusPartial_mul_const (hB.coord 0) (u 2) 1 x,
      torusPartial_mul_const (hB.coord 0) (u 1) 2 x,
      torusPartial_mul_const (hB.coord 1) (u 0) 2 x]
  ring

end Integration

/-! ### Section 4: Zero-Gradient Constancy and Extremum Maximum Principles -/

section ConstancyAndMaximumPrinciple

/-- A $C^1$ scalar function on $\mathbb{T}^3$ whose coordinate partial derivatives all vanish is
globally constant. -/
theorem eq_const_of_torusPartial_eq_zero {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u)
    (h0 : ∀ i x, torusPartial i u x = 0) : ∀ x y, u x = u y := by
  have hshift : ∀ x₀ (h : EuclideanSpace ℝ (Fin 3)),
      u (x₀ + MeasureTheory.toUnitAddTorus h) = u x₀ := by
    intro x₀ h
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun k ↦ u (x₀ + MeasureTheory.toUnitAddTorus k)
    have hg_diff : Differentiable ℝ g := (hu x₀).differentiable one_ne_zero
    have hg_fderiv : ∀ k, fderiv ℝ g k = 0 := by
      intro k
      ext v
      have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        rw [Fin.sum_univ_three]
        fin_cases j <;> simp [EuclideanSpace.single]
      rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul, zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpart : fderiv ℝ g k (EuclideanSpace.single i 1) =
          torusPartial i u (x₀ + MeasureTheory.toUnitAddTorus k) := by
        rw [torusPartial_def, torusFDeriv_add_toUnitAddTorus hu x₀ k]
      rw [hpart, h0 i _, mul_zero]
    simpa [g] using is_const_of_fderiv_eq_zero hg_diff hg_fderiv h 0
  intro x y
  obtain ⟨h, hh⟩ := isQuotientMap_toUnitAddTorus.surjective (y - x)
  have hy : y = x + MeasureTheory.toUnitAddTorus h := by
    rw [hh, add_sub_cancel]
  rw [hy, hshift x h]

/-- A $C^1$ scalar function on $\mathbb{T}^3$ with vanishing gradient is globally constant. -/
theorem eq_const_of_unitTorusGrad_eq_zero {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC1 u)
    (h0 : ∀ x, MeasureTheory.unitTorusGrad u x = 0) : ∀ x y, u x = u y := by
  refine eq_const_of_torusPartial_eq_zero hu fun i x ↦ ?_
  rw [← unitTorusGrad_apply_eq_torusPartial, h0 x, PiLp.zero_apply]

private lemma second_deriv_nonpos_of_isMax {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hmax : ∀ t : ℝ, φ t ≤ φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  have heq_fderiv : deriv φ = fun t ↦ fderiv ℝ φ t 1 :=
    funext fun t ↦ ((hφ.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt.deriv).symm
  have hφ1 : ContDiff ℝ 1 (deriv φ) := by
    rw [heq_fderiv]
    exact (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hloc : IsLocalMax φ 0 := Filter.Eventually.of_forall hmax
  have hd0 : deriv φ 0 = 0 := hloc.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have htend := (hφ1.differentiable one_ne_zero 0).hasDerivAt.tendsto_slope_zero
  rw [hd0] at htend
  simp only [zero_add, sub_zero, smul_eq_mul] at htend
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ * deriv φ t :=
    htend (Ioi_mem_nhds hpos)
  rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball ({0}ᶜ : Set ℝ)).eventually_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ hr_pos
    hφ.continuous.continuousOn (hφ.differentiable (by norm_num)).differentiableOn
  have hc_pos : 0 < deriv φ c := by
    have hc_ball : c ∈ Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ : Set ℝ) := by
      refine ⟨?_, hc_mem.1.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      have hr_eq : r = δ / 2 := rfl
      linarith [hc_mem.2]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc_mem.1)).mp (hδ hc_ball)
  have hslope_nonpos : (φ r - φ 0) / (r - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax r)) (sub_nonneg.mpr hr_pos.le)
  linarith

/-- At a global maximum $x_0 \in \mathbb{T}^3$ of a $C^2$ scalar function $u$, the Laplacian
satisfies $\Delta_x u(x_0) \le 0$. -/
theorem unitTorusLaplacian_nonpos_of_isMax {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC2 u)
    {x₀ : UnitAddTorus (Fin 3)} (hmax : ∀ x, u x ≤ u x₀) :
    MeasureTheory.unitTorusLaplacian u x₀ ≤ 0 := by
  rw [unitTorusLaplacian_eq_sum_torusPartial]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  let φ : ℝ → ℝ := fun t ↦
    u (x₀ + MeasureTheory.toUnitAddTorus (t • EuclideanSpace.single i 1))
  have hφ2 : ContDiff ℝ 2 φ :=
    (hu x₀).comp (contDiff_id.smul contDiff_const)
  have hderiv1 : deriv φ = fun t ↦
      torusPartial i u (x₀ + MeasureTheory.toUnitAddTorus (t • EuclideanSpace.single i 1)) :=
    funext fun t ↦ (hasDerivAt_torusSlice hu.isTorusC1 x₀ i t).deriv
  have hderiv2 : deriv (deriv φ) 0 = torusPartial i (torusPartial i u) x₀ := by
    rw [hderiv1]
    simpa using (hasDerivAt_torusSlice (hu.isTorusC1_torusPartial i) x₀ i 0).deriv
  rw [← hderiv2]
  refine second_deriv_nonpos_of_isMax hφ2 fun t ↦ ?_
  dsimp only [φ]
  exact (hmax _).trans_eq (by simp)

/-- At a global minimum $x_0 \in \mathbb{T}^3$ of a $C^2$ scalar function $u$, the Laplacian
satisfies $0 \le \Delta_x u(x_0)$. -/
theorem unitTorusLaplacian_nonneg_of_isMin {u : UnitAddTorus (Fin 3) → ℝ} (hu : IsTorusC2 u)
    {x₀ : UnitAddTorus (Fin 3)} (hmin : ∀ x, u x₀ ≤ u x) :
    0 ≤ MeasureTheory.unitTorusLaplacian u x₀ := by
  have hneg_c2 : IsTorusC2 (fun x ↦ -u x) := fun x₁ ↦ (hu x₁).neg
  have hle := unitTorusLaplacian_nonpos_of_isMax hneg_c2 (x₀ := x₀) fun x ↦ neg_le_neg (hmin x)
  rw [unitTorusLaplacian_eq_sum_torusPartial, Fin.sum_univ_three] at hle ⊢
  have hneg2 (i : Fin 3) :
      torusPartial i (torusPartial i (fun x ↦ -u x)) x₀ =
        -torusPartial i (torusPartial i u) x₀ := by
    have h1 : torusPartial i (fun x ↦ -u x) = fun x ↦ -torusPartial i u x :=
      funext fun x ↦ torusPartial_neg i x
    rw [h1, torusPartial_neg]
  rw [hneg2 0, hneg2 1, hneg2 2] at hle
  linarith

/-- Periodic Poisson–Boltzmann maximum principle: any strictly positive $C^2$ density $\rho$ on
$\mathbb{T}^3$ solving $T \Delta_x (\log \rho) = \rho - \rho_{\mathrm{ion}}$ with $T > 0$ equals
the uniform background density $\rho_{\mathrm{ion}}$ everywhere. -/
theorem eq_const_of_unitTorusLaplacian_log_eq_sub {T ρ_ion : ℝ} (hT : 0 < T)
    {ρ : UnitAddTorus (Fin 3) → ℝ} (hρ_pos : ∀ x, 0 < ρ x) (hρ_c2 : IsTorusC2 ρ)
    (hpde : ∀ x, T * MeasureTheory.unitTorusLaplacian (fun y ↦ Real.log (ρ y)) x = ρ x - ρ_ion) :
    ∀ x, ρ x = ρ_ion := by
  obtain ⟨xmax, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hρ_c2.continuous.continuousOn
  obtain ⟨xmin, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hρ_c2.continuous.continuousOn
  have hlog_c2 : IsTorusC2 (fun y ↦ Real.log (ρ y)) := hρ_c2.log hρ_pos
  have hlog_max : ∀ x, Real.log (ρ x) ≤ Real.log (ρ xmax) :=
    fun x ↦ Real.log_le_log (hρ_pos x) (hmax (Set.mem_univ x))
  have hlog_min : ∀ x, Real.log (ρ xmin) ≤ Real.log (ρ x) :=
    fun x ↦ Real.log_le_log (hρ_pos xmin) (hmin (Set.mem_univ x))
  have hlap_max := unitTorusLaplacian_nonpos_of_isMax hlog_c2 hlog_max
  have hlap_min := unitTorusLaplacian_nonneg_of_isMin hlog_c2 hlog_min
  have hupper : ρ xmax ≤ ρ_ion := by
    have hmul : T * MeasureTheory.unitTorusLaplacian (fun y ↦ Real.log (ρ y)) xmax ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hT.le hlap_max
    linarith [hpde xmax]
  have hlower : ρ_ion ≤ ρ xmin := by
    have hmul : 0 ≤ T * MeasureTheory.unitTorusLaplacian (fun y ↦ Real.log (ρ y)) xmin :=
      mul_nonneg hT.le hlap_min
    linarith [hpde xmin]
  intro x
  have hx_le : ρ x ≤ ρ xmax := hmax (Set.mem_univ x)
  have hx_ge : ρ xmin ≤ ρ x := hmin (Set.mem_univ x)
  linarith

end ConstancyAndMaximumPrinciple

/-! ### Section 5: Divergence-Curl Constancy for Harmonic Vector Fields on $\mathbb{T}^3$ -/

section DivCurlConstancy

private lemma integral_torusPartial_diag_mul_eq
    {B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsTorusC2 B) (i j : Fin 3) :
    ∫ x : UnitAddTorus (Fin 3),
        torusPartial i (fun y ↦ B y i) x * torusPartial j (fun y ↦ B y j) x =
      ∫ x : UnitAddTorus (Fin 3),
        torusPartial i (fun y ↦ B y j) x * torusPartial j (fun y ↦ B y i) x := by
  have hB1 := hB.isTorusC1
  have hstep1 := integral_torusPartial_mul (hB1.coord i) ((hB.coord j).isTorusC1_torusPartial j) i
  have hcomm : (fun x ↦ B x i * torusPartial i (torusPartial j (fun y ↦ B y j)) x) =
      fun x ↦ B x i * torusPartial j (torusPartial i (fun y ↦ B y j)) x := by
    ext x
    rw [torusPartial_comm (hB.coord j) i j x]
  have hstep2 := integral_torusPartial_mul (hB1.coord i) ((hB.coord j).isTorusC1_torusPartial i) j
  have hstep2' :
      -∫ x : UnitAddTorus (Fin 3), B x i * torusPartial j (torusPartial i (fun y ↦ B y j)) x =
        ∫ x : UnitAddTorus (Fin 3),
          torusPartial j (fun y ↦ B y i) x * torusPartial i (fun y ↦ B y j) x := by
    linarith [hstep2]
  rw [hstep1, hcomm, hstep2']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma div_sq_add_curl_norm_sq_eq (B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : UnitAddTorus (Fin 3)) :
    (torusDiv B x) ^ 2 + ‖torusCurl B x‖ ^ 2 =
      (∑ i : Fin 3, ∑ j : Fin 3, (torusPartial i (fun y ↦ B y j) x) ^ 2) +
        2 * ((torusPartial 0 (fun y ↦ B y 0) x * torusPartial 1 (fun y ↦ B y 1) x -
              torusPartial 0 (fun y ↦ B y 1) x * torusPartial 1 (fun y ↦ B y 0) x) +
             (torusPartial 0 (fun y ↦ B y 0) x * torusPartial 2 (fun y ↦ B y 2) x -
              torusPartial 0 (fun y ↦ B y 2) x * torusPartial 2 (fun y ↦ B y 0) x) +
             (torusPartial 1 (fun y ↦ B y 1) x * torusPartial 2 (fun y ↦ B y 2) x -
              torusPartial 1 (fun y ↦ B y 2) x * torusPartial 2 (fun y ↦ B y 1) x)) := by
  rw [EuclideanSpace.norm_sq_eq, torusDiv_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    torusCurl_apply_zero, torusCurl_apply_one, torusCurl_apply_two]
  ring

private lemma isOpenPosMeasure_volume_unitAddTorus_three :
    Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 3))) :=
  MeasureTheory.isOpenPosMeasure_of_addLeftInvariant_of_compact Set.univ isCompact_univ
    (by simp)

/-- Any $C^2$ vector field $B : \mathbb{T}^3 \to \mathbb{R}^3$ with $\nabla_x \cdot B = 0$ and
$\nabla_x \times B = 0$ is globally constant. -/
theorem eq_const_of_torusDiv_eq_zero_of_torusCurl_eq_zero
    {B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hB : IsTorusC2 B)
    (hdiv : ∀ x, torusDiv B x = 0) (hcurl : ∀ x, torusCurl B x = 0) :
    ∀ x y, B x = B y := by
  let gradSq : UnitAddTorus (Fin 3) → ℝ :=
    fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, (torusPartial i (fun y ↦ B y j) x) ^ 2
  have hB1 := hB.isTorusC1
  have hpart_cont (i j : Fin 3) : Continuous (torusPartial i (fun y ↦ B y j)) :=
    (hB1.coord j).continuous_torusPartial i
  have hgradSq_cont : Continuous gradSq := by
    simp only [gradSq, Fin.sum_univ_three]
    fun_prop
  have hgradSq_nonneg : ∀ x, 0 ≤ gradSq x :=
    fun x ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hcross_int_zero (i j : Fin 3) :
      ∫ x : UnitAddTorus (Fin 3),
        (torusPartial i (fun y ↦ B y i) x * torusPartial j (fun y ↦ B y j) x -
         torusPartial i (fun y ↦ B y j) x * torusPartial j (fun y ↦ B y i) x) = 0 := by
    have hi1 : Integrable (fun x : UnitAddTorus (Fin 3) ↦
        torusPartial i (fun y ↦ B y i) x * torusPartial j (fun y ↦ B y j) x) volume :=
      ((hpart_cont i i).mul (hpart_cont j j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : UnitAddTorus (Fin 3) ↦
        torusPartial i (fun y ↦ B y j) x * torusPartial j (fun y ↦ B y i) x) volume :=
      ((hpart_cont i j).mul (hpart_cont j i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2, integral_torusPartial_diag_mul_eq hB i j, sub_self]
  have hint_zero : ∫ x : UnitAddTorus (Fin 3), gradSq x = 0 := by
    have hlhs : ∫ x : UnitAddTorus (Fin 3), ((torusDiv B x) ^ 2 + ‖torusCurl B x‖ ^ 2) = 0 := by
      simp [hdiv, hcurl]
    simp_rw [div_sq_add_curl_norm_sq_eq B] at hlhs
    have hint_grad : Integrable gradSq volume :=
      hgradSq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let pairFn (a b : Fin 3) (x : UnitAddTorus (Fin 3)) : ℝ :=
      torusPartial a (fun y ↦ B y a) x * torusPartial b (fun y ↦ B y b) x -
      torusPartial a (fun y ↦ B y b) x * torusPartial b (fun y ↦ B y a) x
    have hint_pair (a b : Fin 3) : Integrable (pairFn a b) volume :=
      (((hpart_cont a a).mul (hpart_cont b b)).sub
        ((hpart_cont a b).mul (hpart_cont b a))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hlhs' : ∫ x : UnitAddTorus (Fin 3),
        (gradSq x + 2 * (pairFn 0 1 x + pairFn 0 2 x + pairFn 1 2 x)) = 0 := hlhs
    rw [integral_add (f := gradSq)
        (g := fun x ↦ 2 * (pairFn 0 1 x + pairFn 0 2 x + pairFn 1 2 x)) hint_grad
        (Integrable.const_mul
          (f := fun x ↦ pairFn 0 1 x + pairFn 0 2 x + pairFn 1 2 x)
          (((hint_pair 0 1).add (hint_pair 0 2)).add (hint_pair 1 2)) 2),
      integral_const_mul (f := fun x ↦ pairFn 0 1 x + pairFn 0 2 x + pairFn 1 2 x) 2,
      integral_add (f := fun x ↦ pairFn 0 1 x + pairFn 0 2 x) (g := pairFn 1 2)
        ((hint_pair 0 1).add (hint_pair 0 2)) (hint_pair 1 2),
      integral_add (f := pairFn 0 1) (g := pairFn 0 2) (hint_pair 0 1) (hint_pair 0 2),
      hcross_int_zero 0 1, hcross_int_zero 0 2, hcross_int_zero 1 2] at hlhs'
    linarith
  have hae : gradSq =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hgradSq_nonneg
      (hgradSq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      hint_zero
  have : Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 3))) :=
    isOpenPosMeasure_volume_unitAddTorus_three
  have hpoint : ∀ x, gradSq x = 0 :=
    fun x ↦ congr_fun ((hgradSq_cont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae) x
  have hpart0 : ∀ i j x, torusPartial i (fun y ↦ B y j) x = 0 := by
    intro i j x
    have hsum0 := hpoint x
    have hi0 : ∑ k : Fin 3, (torusPartial i (fun y ↦ B y k) x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hj0 : (torusPartial i (fun y ↦ B y j) x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj0
  intro x y
  ext j
  exact eq_const_of_torusPartial_eq_zero (hB1.coord j) (fun i z ↦ hpart0 i j z) x y

end DivCurlConstancy

end Papers.arxiv_2603_25832
