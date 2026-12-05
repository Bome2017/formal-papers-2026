module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of solution of Kolmogorov flow", arXiv:2603.04447 (v1), https://arxiv.org/abs/2603.04447,
   DOI: https://doi.org/10.1134/S0040577926080039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04447.PeriodicHarmonic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial Symmetry Invariance of 3D Periodic Incompressible Navier–Stokes Solutions

This module formalizes the Appendix (*Spatial symmetry invariance of solution of the
Navier–Stokes equations*) of `arXiv:2603.04447v1` under standard Lean axioms:

1. Coordinate inversion $x'_i = -x_i$ (`rot3D`) and half-period translation
   $x'_i = x_i + \pi$ (`trans3D`) on $\mathbb{R}^3 = \mathrm{EuclideanSpace}\ \mathbb{R}\
   (\mathrm{Fin}\ 3)$, together with the orientation sign `symmSign3D T` ($\mathbf{e}_i =
   -\mathbf{e}'_i$ for `rot3D` vs. $\mathbf{e}_i = \mathbf{e}'_i$ for `trans3D`) and
   vector pullback `symmPullbackVec3D T u x = symmSign3D T • u (T x)`.
2. **Lemma A** (`ns3D_lemmaA`): covariance of $\Delta$, $\nabla \cdot$,
   $\nabla$, and $(\mathbf{u} \cdot \nabla)\mathbf{v}$ under `IsNSSymmetry3D T`.
3. Classical $2\pi$-periodic 3D incompressible Navier–Stokes solutions (`IsNavierStokes3D`,
   `\label{eq:continuation}` and `\label{eq:u}`), the pressure Poisson equation
   (`ns3D_pressure_poisson`), and the higher-order temporal Taylor recurrences
   (`ns3D_taylorCoeff_momentum` `\label{eq:u:m}` and `ns3D_taylorCoeff_pressure`
   `\label{eq:p:m}`).
4. **Lemma B** (`ns3D_lemmaB_base`, `ns3D_lemmaB`), **Lemma C**
   (`ns3D_lemmaC`), and the **Main Appendix Theorem** (`ns3D_spatial_symmetry_invariance`,
   `ns3D_spatial_symmetry_invariance_both`).
5. Non-vacuity witness `periodicShear3D`: a nontrivial $2\pi$-periodic 3D shear flow satisfying
   all hypotheses of `ns3D_spatial_symmetry_invariance` simultaneously for `rot3D` and
   `trans3D`.

## Source correspondence

* `symmetry-NS-8.tex` (`arXiv:2603.04447v1`), Appendix:
  - 3D incompressible Navier–Stokes system: `\label{eq:continuation}`, `\label{eq:u}`
    (lines 423–427).
  - Scaled temporal Taylor coefficients: `\label{def:u[m]:p[m]}` (lines 432–439).
  - Pressure Poisson and higher-order hierarchy: `\label{eq:p}`,
    `\label{eq:p:m}` (lines 447–458).
  - Lemma A (`\label{Lemma:A}`, lines 476–502, orientation $\mathbf{e}_i = -\mathbf{e}'_i$ at
    line 492), Lemma B (`\label{symmetry:n}`, lines 505–554), Lemma C (lines 557–564), and
    Theorem of Spatial Symmetry Invariance of 3D NS equations (lines 567–588).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04447

open EuclideanSpace InnerProductSpace Set
open scoped ContDiff Laplacian Topology

/-! ### 1. Coordinate transformations, orientation sign, and Lemma A -/

section CoordinateSymmetries

/-- Three-dimensional coordinate inversion ("rotation") $x'_i = -x_i$ ($i = 0, 1, 2$) on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def rot3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -x

/-- Unfolding formula for `rot3D`. -/
lemma rot3D_def (x : EuclideanSpace ℝ (Fin 3)) : rot3D x = -x := rfl

/-- Evaluation formula for `rot3D`. -/
@[simp, grind =]
lemma rot3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : rot3D x i = -x i := rfl

/-- Three-dimensional half-period coordinate translation $x'_i = x_i + \pi$ ($i = 0, 1, 2$) on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def trans3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + Real.pi, x 1 + Real.pi, x 2 + Real.pi]

/-- Unfolding formula for `trans3D`. -/
lemma trans3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    trans3D x = WithLp.toLp 2 ![x 0 + Real.pi, x 1 + Real.pi, x 2 + Real.pi] := rfl

/-- Evaluation formula for `trans3D`. -/
@[simp, grind =]
lemma trans3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    trans3D x i = x i + Real.pi := by
  fin_cases i <;> rfl

/-- Predicate characterizing the two 3D spatial symmetry transformations $x'_i = -x_i$ (`rot3D`)
and $x'_i = x_i + \pi$ (`trans3D`). -/
def IsNSSymmetry3D (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  T = rot3D ∨ T = trans3D

/-- Unfolding characterization of `IsNSSymmetry3D`. -/
lemma isNSSymmetry3D_def (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsNSSymmetry3D T ↔ T = rot3D ∨ T = trans3D := Iff.rfl

/-- Orientation sign $\sigma(T) \in \{-1, 1\}$ relating primed and unprimed coordinate axes
($\mathbf{e}_i = -\mathbf{e}'_i$ for `rot3D` and $\mathbf{e}_i = \mathbf{e}'_i$ for
`trans3D`). -/
@[expose] noncomputable def symmSign3D
    (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical
  exact if T = rot3D then -1 else 1

/-- Unfolding formula for `symmSign3D`. -/
lemma symmSign3D_def (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    symmSign3D T = @ite ℝ (T = rot3D) (Classical.propDecidable _) (-1) 1 := rfl

/-- `rot3D` and `trans3D` are distinct transformations. -/
theorem rot3D_ne_trans3D : rot3D ≠ trans3D := by
  intro h
  have h0 : rot3D 0 0 = trans3D 0 0 := congrArg (fun f ↦ f 0 0) h
  simp only [rot3D_apply, trans3D_apply, PiLp.zero_apply, neg_zero, zero_add] at h0
  exact Real.pi_ne_zero h0.symm

/-- Orientation sign of `rot3D` is `-1`. -/
@[simp]
theorem symmSign3D_rot3D : symmSign3D rot3D = -1 := by
  classical
  rw [symmSign3D_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Orientation sign of `trans3D` is `1`. -/
@[simp]
theorem symmSign3D_trans3D : symmSign3D trans3D = 1 := by
  classical
  rw [symmSign3D_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h rot3D_ne_trans3D.symm

/-- Squared orientation sign equals `1` for every `IsNSSymmetry3D T`. -/
theorem symmSign3D_sq {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : IsNSSymmetry3D T) : (symmSign3D T) ^ 2 = 1 := by
  rcases hT with rfl | rfl <;> norm_num

/-- Vector-field pullback `(T^* u)(x) = symmSign3D T • u (T x)` in fixed coordinates. -/
@[expose] noncomputable def symmPullbackVec3D
    (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  symmSign3D T • u (T x)

/-- Unfolding formula for `symmPullbackVec3D`. -/
lemma symmPullbackVec3D_def
    (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    symmPullbackVec3D T u x = symmSign3D T • u (T x) := rfl

/-- Evaluation formula for `symmPullbackVec3D`. -/
@[simp, grind =]
lemma symmPullbackVec3D_apply
    (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    symmPullbackVec3D T u x = symmSign3D T • u (T x) := rfl

/-- Coordinate gradient $\nabla p(x) = (\partial_0 p(x), \partial_1 p(x), \partial_2 p(x))$ on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def gradCoord3D (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![partialCoord 0 p x, partialCoord 1 p x, partialCoord 2 p x]

/-- Unfolding formula for `gradCoord3D`. -/
lemma gradCoord3D_def (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradCoord3D p x = WithLp.toLp 2 ![partialCoord 0 p x, partialCoord 1 p x, partialCoord 2 p x] :=
  rfl

/-- Componentwise evaluation of `gradCoord3D`. -/
@[simp, grind =]
lemma gradCoord3D_apply (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    gradCoord3D p x i = partialCoord i p x := by
  fin_cases i <;> rfl

private lemma trans3D_eq_add :
    trans3D = fun y ↦ y + WithLp.toLp 2 ![Real.pi, Real.pi, Real.pi] := by
  ext y i
  fin_cases i <;> simp [trans3D_apply]

private lemma hasFDerivAt_symm3D
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : IsNSSymmetry3D T) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt T (symmSign3D T • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
  rcases hT with rfl | rfl
  · rw [symmSign3D_rot3D, neg_one_smul]
    exact (hasFDerivAt_id x).neg
  · rw [symmSign3D_trans3D, one_smul, trans3D_eq_add]
    exact (hasFDerivAt_id x).add_const _

private lemma contDiff_symm3D
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : IsNSSymmetry3D T) : ContDiff ℝ ∞ T := by
  rcases hT with rfl | rfl
  · exact contDiff_id.neg
  · rw [trans3D_eq_add]
    exact contDiff_id.add contDiff_const

private lemma partialCoord_comp_symm3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {g : EuclideanSpace ℝ (Fin 3) → F} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (T x)) (i : Fin 3) :
    partialCoord i (fun y ↦ g (T y)) x = symmSign3D T • partialCoord i g (T x) := by
  have hc : HasFDerivAt (g ∘ T)
      ((fderiv ℝ g (T x)).comp
        (symmSign3D T • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) x :=
    hg.hasFDerivAt.comp x (hasFDerivAt_symm3D hT x)
  rw [partialCoord_apply]
  change fderiv ℝ (g ∘ T) x (single i 1) = symmSign3D T • partialCoord i g (T x)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, partialCoord_apply]

private lemma partialCoord_smul_comp_symm3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    (c : ℝ) {g : EuclideanSpace ℝ (Fin 3) → F} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (T x)) (i : Fin 3) :
    partialCoord i (fun y ↦ c • g (T y)) x = (c * symmSign3D T) • partialCoord i g (T x) := by
  have hcomp : DifferentiableAt ℝ (fun y ↦ g (T y)) x :=
    hg.comp x (hasFDerivAt_symm3D hT x).differentiableAt
  rw [partialCoord_apply, fderiv_fun_const_smul hcomp c, FunLike.coe_smul, Pi.smul_apply,
    ← partialCoord_apply, partialCoord_comp_symm3D hT hg i, smul_smul]

private lemma partialCoord2_comp_symm3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {g : EuclideanSpace ℝ (Fin 3) → F} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiffAt ℝ 2 g (T x)) (i j : Fin 3) :
    partialCoord2 i j (fun y ↦ g (T y)) x = partialCoord2 i j g (T x) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hTxV⟩
  have hinner_eq : (fun y ↦ partialCoord j (fun z ↦ g (T z)) y) =ᶠ[𝓝 x]
      fun y ↦ symmSign3D T • partialCoord j g (T y) := by
    filter_upwards [((contDiff_symm3D hT).continuous.continuousAt).eventually
      (hV_open.mem_nhds hTxV)] with y hyV
    exact partialCoord_comp_symm3D hT
      (((hU_cd.mono hVU).differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hyV)) j
  rw [partialCoord2_apply, partialCoord_apply, hinner_eq.fderiv_eq, ← partialCoord_apply]
  have hpc_diff : DifferentiableAt ℝ (partialCoord j g) (T x) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  rw [partialCoord_smul_comp_symm3D hT (symmSign3D T) hpc_diff i, ← sq, symmSign3D_sq hT,
    one_smul, partialCoord2_apply]

/-- **Lemma A**: Under `IsNSSymmetry3D T` ($x'_i = -x_i$ or $x'_i = x_i + \pi$),
the scalar and vector Laplacians, divergence, coordinate gradient, and directional convection
transform covariantly with sign `symmSign3D T`. -/
theorem ns3D_lemmaA
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hp : ContDiffAt ℝ 2 p (T x)) (hu : ContDiffAt ℝ 2 u (T x)) (hv : DifferentiableAt ℝ v (T x)) :
    Δ (fun y ↦ p (T y)) x = Δ p (T x) ∧
    Δ (symmPullbackVec3D T u) x = symmSign3D T • Δ u (T x) ∧
    TauCeti.PDE.pointwiseDiv (symmPullbackVec3D T u) x = TauCeti.PDE.pointwiseDiv u (T x) ∧
    gradCoord3D (fun y ↦ p (T y)) x = symmSign3D T • gradCoord3D p (T x) ∧
    TauCeti.PDE.directionalConvection (symmPullbackVec3D T u) (symmPullbackVec3D T v) x =
      symmSign3D T • TauCeti.PDE.directionalConvection u v (T x) := by
  have hT_cd : ContDiff ℝ 2 T := (contDiff_symm3D hT).of_le (by simp)
  have hpT_cd : ContDiffAt ℝ 2 (fun y ↦ p (T y)) x := hp.comp x hT_cd.contDiffAt
  have huT_cd : ContDiffAt ℝ 2 (fun y ↦ u (T y)) x := hu.comp x hT_cd.contDiffAt
  have hpb_cd : ContDiffAt ℝ 2 (symmPullbackVec3D T u) x := by
    change ContDiffAt ℝ 2 (fun y ↦ symmSign3D T • u (T y)) x
    exact (contDiffAt_const (c := symmSign3D T)).smul huT_cd
  have hT_diff : DifferentiableAt ℝ T x := (hasFDerivAt_symm3D hT x).differentiableAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [laplacian_eq_sum_partialCoord2
      ((hpT_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),
      laplacian_eq_sum_partialCoord2
      ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
    exact Finset.sum_congr rfl fun i _ ↦ partialCoord2_comp_symm3D hT hp i i
  · rw [laplacian_eq_sum_partialCoord2
      ((hpb_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),
      laplacian_eq_sum_partialCoord2
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),
      Finset.smul_sum]
    obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn (m := 1) (by norm_num) (by simp)
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hTxV⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner_eq : (fun y ↦ partialCoord i (symmPullbackVec3D T u) y) =ᶠ[𝓝 x]
        fun y ↦ symmSign3D T • partialCoord i (fun z ↦ u (T z)) y := by
      filter_upwards [((contDiff_symm3D hT).continuous.continuousAt).eventually
        (hV_open.mem_nhds hTxV)] with y hyV
      have hy_diff : DifferentiableAt ℝ (fun z ↦ u (T z)) y :=
        (((hU_cd.mono hVU).differentiableOn one_ne_zero).differentiableAt
          (hV_open.mem_nhds hyV)).comp y (hasFDerivAt_symm3D hT y).differentiableAt
      change partialCoord i (fun z ↦ symmSign3D T • u (T z)) y = _
      rw [partialCoord_apply, fderiv_fun_const_smul hy_diff (symmSign3D T), FunLike.coe_smul,
        Pi.smul_apply, partialCoord_apply]
    have hpc_diff : DifferentiableAt ℝ (partialCoord i (fun y ↦ u (T y))) x :=
      ((huT_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    rw [partialCoord2_apply, partialCoord_apply, hinner_eq.fderiv_eq,
      fderiv_fun_const_smul hpc_diff (symmSign3D T), FunLike.coe_smul, Pi.smul_apply]
    change symmSign3D T • partialCoord2 i i (fun y ↦ u (T y)) x =
      symmSign3D T • partialCoord2 i i u (T x)
    rw [partialCoord2_comp_symm3D hT hu i i]
  · rw [pointwiseDiv_eq_sum_partialCoord (hpb_cd.differentiableAt (by norm_num)),
      pointwiseDiv_eq_sum_partialCoord (hu.differentiableAt (by norm_num))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_diff : DifferentiableAt ℝ (fun y ↦ u y i) (T x) :=
      (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp (T x)
        (hu.differentiableAt (by norm_num))
    change partialCoord i (fun y ↦ symmSign3D T • u (T y) i) x = _
    rw [partialCoord_smul_comp_symm3D hT (symmSign3D T) hui_diff i, smul_eq_mul, ← sq,
      symmSign3D_sq hT, one_mul]
  · ext i
    simp only [gradCoord3D_apply, PiLp.smul_apply, smul_eq_mul]
    rw [partialCoord_comp_symm3D hT (hp.differentiableAt (by norm_num)) i, smul_eq_mul]
  · have hvT_diff : DifferentiableAt ℝ (symmPullbackVec3D T v) x := by
      change DifferentiableAt ℝ (fun y ↦ symmSign3D T • v (T y)) x
      exact (hv.comp x hT_diff).const_smul (symmSign3D T)
    ext j
    rw [directionalConvection_apply_eq_sum_partialCoord hvT_diff j, PiLp.smul_apply,
      directionalConvection_apply_eq_sum_partialCoord hv j, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvj_diff : DifferentiableAt ℝ (fun y ↦ v y j) (T x) :=
      (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp (T x) hv
    change (symmSign3D T * u (T x) i) * partialCoord i (fun y ↦ symmSign3D T • v (T y) j) x = _
    rw [partialCoord_smul_comp_symm3D hT (symmSign3D T) hvj_diff i, smul_eq_mul, ← sq,
      symmSign3D_sq hT, one_mul]
    ring

end CoordinateSymmetries

/-! ### 2. 3D periodic Navier–Stokes equations, pressure Poisson, and Taylor recurrences -/

section NavierStokesEquations

/-- Spatial $2\pi$-periodicity of a scalar field on $\mathbb{R}^3$. -/
def IsPeriodic3DScalar (φ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), φ (x + (2 * Real.pi) • single i 1) = φ x

/-- Unfolding characterization of `IsPeriodic3DScalar`. -/
lemma isPeriodic3DScalar_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsPeriodic3DScalar φ ↔
      ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), φ (x + (2 * Real.pi) • single i 1) = φ x :=
  Iff.rfl

/-- Spatial $2\pi$-periodicity of a vector field on $\mathbb{R}^3$. -/
def IsPeriodic3DVec (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), u (x + (2 * Real.pi) • single i 1) = u x

/-- Unfolding characterization of `IsPeriodic3DVec`. -/
lemma isPeriodic3DVec_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsPeriodic3DVec u ↔
      ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), u (x + (2 * Real.pi) • single i 1) = u x :=
  Iff.rfl

/-- Classical smooth $2\pi$-periodic solution $(u, p)$ of the 3D incompressible Navier–Stokes
equations (`\label{eq:continuation}` and `\label{eq:u}`) with Reynolds number `Re` and
steady-state periodic external force `f` for $t \in [0, \infty)$. -/
structure IsNavierStokes3D (Re : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  smooth_u : ContDiff ℝ ∞ (Function.uncurry u)
  smooth_p : ContDiff ℝ ∞ (Function.uncurry p)
  smooth_f : ContDiff ℝ ∞ f
  periodic_u : ∀ t : ℝ, 0 ≤ t → IsPeriodic3DVec (fun y ↦ u y t)
  periodic_p : ∀ t : ℝ, 0 ≤ t → IsPeriodic3DScalar (fun y ↦ p y t)
  periodic_f : IsPeriodic3DVec f
  div_free : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin 3),
    TauCeti.PDE.pointwiseDiv (fun y ↦ u y t) x = 0
  momentum : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin 3),
    deriv (u x) t +
      TauCeti.PDE.directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x =
    -gradCoord3D (fun y ↦ p y t) x + Re⁻¹ • Δ (fun y ↦ u y t) x + f x

private lemma contDiff_space {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → G} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (t : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ ψ y t) :=
  hψ.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_time {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → G} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (ψ x) :=
  hψ.comp ((contDiff_const (c := x)).prodMk contDiff_id)

private lemma contDiff_iteratedDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m g) := by
  induction m with
  | zero => exact hg
  | succ r ihr =>
    rw [iteratedDeriv_succ]
    exact (ihr.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_partialCoord {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : EuclideanSpace ℝ (Fin 3) → G} (hV : ContDiff ℝ ∞ V) (i : Fin 3) :
    ContDiff ℝ ∞ (partialCoord i V) := by
  change ContDiff ℝ ∞ (fun y ↦ fderiv ℝ V y (single i 1))
  exact (hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_laplacian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : EuclideanSpace ℝ (Fin 3) → G} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (Δ V) := by
  have hfun : Δ V = fun y ↦ ∑ j : Fin 3, partialCoord2 j j V y := funext fun y ↦
    laplacian_eq_sum_partialCoord2
      ((hV.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y)
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ contDiff_partialCoord (contDiff_partialCoord hV j) j

private lemma contDiff_convection_space
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection V V) :=
  (hV.fderiv_right (m := ∞) (by simp)).clm_apply hV

private lemma contDiff_convection_uncurry
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun y s ↦
      TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y) := by
  have hfd : (Function.uncurry fun y s ↦
      TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y) =
      fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fderiv ℝ (Function.uncurry u) q (Function.uncurry u q, 0) := by
    ext q
    have hinj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z, q.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hc := (hu.differentiable (by simp) q).hasFDerivAt.comp q.1 hinj
    have hcomp_fun : Function.uncurry u ∘ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z, q.2)) =
        fun z ↦ u z q.2 := rfl
    rw [hcomp_fun] at hc
    have hcomp := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      L (u q.1 q.2)) hc.fderiv
    have h_app : Function.uncurry (fun y s ↦
        TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y) q =
        fderiv ℝ (fun z ↦ u z q.2) q.1 (u q.1 q.2) := rfl
    rw [h_app, hcomp]
    simp [ContinuousLinearMap.inl_apply, Function.uncurry]
  rw [hfd]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply (hu.prodMk contDiff_const)

private lemma iteratedDeriv_eq_zero_of_nonneg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} (hg : ContDiff ℝ ∞ g) (h0 : ∀ s : ℝ, 0 ≤ s → g s = 0)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv m g t = 0 := by
  have hpos : ∀ s : ℝ, 0 < s → iteratedDeriv m g s = 0 := fun s hs ↦ by
    have hev : g =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact h0 r (le_of_lt hr)
    rw [hev.iteratedDeriv_eq]
    simp
  rcases lt_or_eq_of_le ht with ht_pos | rfl
  · exact hpos t ht_pos
  · have htend : Filter.Tendsto (iteratedDeriv m g) (𝓝[>] (0 : ℝ))
        (𝓝 (iteratedDeriv m g 0)) :=
      (contDiff_iteratedDeriv hg m).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Filter.Tendsto (iteratedDeriv m g) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hpos s hs).symm)
    exact tendsto_nhds_unique htend htend0

private lemma taylorCoeff_eq_zero_of_nonneg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} (hg : ContDiff ℝ ∞ g) (h0 : ∀ s : ℝ, 0 ≤ s → g s = 0)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    taylorCoeff m g t = 0 := by
  rw [taylorCoeff_apply, iteratedDeriv_eq_zero_of_nonneg hg h0 m ht, smul_zero]

private lemma proj_iteratedDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (g : ℝ → E) (m : ℕ) (t : ℝ) (hg : ContDiff ℝ ∞ g) :
    L (iteratedDeriv m g t) = iteratedDeriv m (fun s ↦ L (g s)) t := by
  induction m generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : (fun s ↦ L (iteratedDeriv k g s)) = fun s ↦ iteratedDeriv k (fun r ↦ L (g r)) s :=
      funext ih
    have hk_diff : DifferentiableAt ℝ (iteratedDeriv k g) t :=
      (contDiff_iteratedDeriv hg k).differentiable (by simp) t
    have hc := L.hasFDerivAt.comp_hasDerivAt t hk_diff.hasDerivAt
    have hcomp_fun : L ∘ iteratedDeriv k g = fun s ↦ L (iteratedDeriv k g s) := rfl
    rw [← hc.deriv, hcomp_fun, hfun]

private lemma proj_taylorCoeff_eq (j : Fin 3) {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) (t : ℝ) :
    taylorCoeff n g t j = taylorCoeff n (fun s ↦ g s j) t := by
  simp only [taylorCoeff_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact proj_iteratedDeriv_eq (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) g n t hg

private lemma taylorCoeff_fun_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) {f g : ℝ → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    taylorCoeff m (fun s ↦ f s + g s) t = taylorCoeff m f t + taylorCoeff m g t :=
  taylorCoeff_add (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt

private lemma taylorCoeff_fun_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) {f g : ℝ → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    taylorCoeff m (fun s ↦ f s - g s) t = taylorCoeff m f t - taylorCoeff m g t :=
  taylorCoeff_sub (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt

private lemma taylorCoeff_fun_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℝ → G)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (t : ℝ) :
    taylorCoeff m (fun r ↦ ∑ i ∈ s, f i r) t = ∑ i ∈ s, taylorCoeff m (f i) t := by
  simp only [taylorCoeff_apply]
  rw [iteratedDeriv_fun_sum fun i hi ↦ ((hf i hi).of_le (by simp)).contDiffAt, Finset.smul_sum]

private lemma laplacian_coord_apply {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : ContDiff ℝ ∞ V) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (Δ V x) i = Δ (fun y ↦ V y i) x := by
  have hVi : ContDiff ℝ ∞ (fun y ↦ V y i) :=
    (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hV
  rw [laplacian_eq_sum_partialCoord2
      ((hV.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x),
      laplacian_eq_sum_partialCoord2
      ((hVi.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x),
      WithLp.ofLp_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_diff : DifferentiableAt ℝ (partialCoord j V) x :=
    (contDiff_partialCoord hV j).differentiable (by simp) x
  have hfun : partialCoord j (fun z ↦ V z i) = fun y ↦ partialCoord j V y i := funext fun y ↦ by
    rw [partialCoord_apply, partialCoord_apply,
      fderiv_coord_apply (hV.differentiable (by simp) y) i (single j 1)]
  change (partialCoord j (partialCoord j V) x).ofLp i =
    partialCoord j (partialCoord j (fun z ↦ V z i)) x
  rw [hfun, partialCoord_apply, partialCoord_apply, fderiv_coord_apply hj_diff i (single j 1)]

private lemma pointwiseDiv_laplacian_eq_zero
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : ContDiff ℝ ∞ V) (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv V y = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (Δ V) x = 0 := by
  rw [pointwiseDiv_eq_sum_partialCoord ((contDiff_laplacian hV).differentiable (by simp) x)]
  have hswap : ∀ i : Fin 3,
      partialCoord i (fun y ↦ Δ V y i) x =
        ∑ j : Fin 3, partialCoord2 j j (fun y ↦ partialCoord i (fun z ↦ V z i) y) x := by
    intro i
    have hVi : ContDiff ℝ ∞ (fun y ↦ V y i) :=
      (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hV
    have hfun : (fun y ↦ Δ V y i) =
        fun y ↦ ∑ j ∈ Finset.univ, partialCoord2 j j (fun z ↦ V z i) y := funext fun y ↦ by
      rw [laplacian_coord_apply hV y i,
        laplacian_eq_sum_partialCoord2
          ((hVi.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y)]
    have hfd := fderiv_fun_sum (u := Finset.univ) fun j _ ↦
      (contDiff_partialCoord (contDiff_partialCoord hVi j) j).differentiable (by simp) x
    rw [hfun, partialCoord_apply,
      show fderiv ℝ (fun y ↦ ∑ j, partialCoord2 j j (fun z ↦ V z i) y) x =
        ∑ j, fderiv ℝ (partialCoord2 j j (fun z ↦ V z i)) x from hfd,
      sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change partialCoord i (partialCoord j (partialCoord j (fun z ↦ V z i))) x =
      partialCoord2 j j (partialCoord i (fun z ↦ V z i)) x
    have h1 := partialCoord2_comm (x := x)
      ((contDiff_partialCoord hVi j).contDiffAt.of_le (by simp)) i j
    have h2 : partialCoord i (partialCoord j (fun z ↦ V z i)) =
        partialCoord j (partialCoord i (fun z ↦ V z i)) := funext fun y ↦
      partialCoord2_comm (hVi.contDiffAt.of_le (by simp)) i j
    exact h1.trans (congrArg (fun g ↦ partialCoord j g x) h2)
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hzero_j : ∀ j : Fin 3,
      ∑ i : Fin 3, partialCoord2 j j (fun y ↦ partialCoord i (fun z ↦ V z i) y) x = 0 := by
    intro j
    have hsum_zero : (fun y ↦ ∑ i : Fin 3, partialCoord i (fun z ↦ V z i) y) = fun _ ↦ 0 :=
      funext fun y ↦ by
        rw [← pointwiseDiv_eq_sum_partialCoord (hV.differentiable (by simp) y), hdiv y]
    have hpc_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ partialCoord i (fun z ↦ V z i) y) := fun i ↦
      contDiff_partialCoord ((proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hV) i
    have h1 : ∀ y,
        (∑ i : Fin 3, partialCoord j (fun z ↦ partialCoord i (fun w ↦ V w i) z) y) = 0 := by
      intro y
      have hfd := congrArg (fun g : EuclideanSpace ℝ (Fin 3) → ℝ ↦ fderiv ℝ g y (single j 1))
        hsum_zero
      rw [fderiv_fun_sum fun i _ ↦ (hpc_cd i).differentiable (by simp) y,
        sum_apply, fderiv_const_apply] at hfd
      exact hfd
    have h2 := congrArg (fun g : EuclideanSpace ℝ (Fin 3) → ℝ ↦ fderiv ℝ g x (single j 1))
      (funext h1)
    rw [fderiv_fun_sum fun i _ ↦
        (contDiff_partialCoord (hpc_cd i) j).differentiable (by simp) x,
      sum_apply, fderiv_const_apply] at h2
    exact h2
  simp_rw [hzero_j, Finset.sum_const_zero]

private lemma pointwiseDiv_add {A B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ A y + B y) x =
      TauCeti.PDE.pointwiseDiv A x + TauCeti.PDE.pointwiseDiv B x := by
  rw [pointwiseDiv_eq_sum_partialCoord ((hA.add hB).differentiable (by simp) x),
    pointwiseDiv_eq_sum_partialCoord (hA.differentiable (by simp) x),
    pointwiseDiv_eq_sum_partialCoord (hB.differentiable (by simp) x), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAi := (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp x
    (hA.differentiable (by simp) x)
  have hBi := (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp x
    (hB.differentiable (by simp) x)
  rw [partialCoord_apply, partialCoord_apply, partialCoord_apply]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (single i 1)) (fderiv_add hAi hBi)

/-- **Pressure Poisson equation**: taking the divergence of the 3D momentum
equation and using incompressibility yields
$\Delta p(\cdot, t)(x) = (\nabla \cdot \mathbf{f})(x) -
\nabla \cdot ((\mathbf{u}(\cdot, t) \cdot \nabla) \mathbf{u}(\cdot, t))(x)$ for all $t \ge 0$. -/
theorem ns3D_pressure_poisson {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y ↦ p y t) x =
      TauCeti.PDE.pointwiseDiv f x -
        TauCeti.PDE.pointwiseDiv
          (TauCeti.PDE.directionalConvection (fun y ↦ u y t) (fun y ↦ u y t)) x := by
  have hu_t := contDiff_space hns.smooth_u t
  have hp_t := contDiff_space hns.smooth_p t
  have hdt_cd : ContDiff ℝ ∞ (fun y ↦ deriv (u y) t) := by
    have hfun : (fun y ↦ deriv (u y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry u) (y, t) (0, (1 : ℝ)) := funext fun y ↦ by
      have hline : HasFDerivAt (fun s : ℝ ↦ (y, s))
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) t :=
        (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
      have hc :=
        ((hns.smooth_u.differentiable (by simp) (y, t)).hasFDerivAt.comp t hline).hasDerivAt
      have hcomp_fun : Function.uncurry u ∘ (fun s : ℝ ↦ (y, s)) = u y := rfl
      rw [hcomp_fun] at hc
      simpa [ContinuousLinearMap.inr_apply] using hc.deriv
    rw [hfun]
    exact ((hns.smooth_u.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hconv_cd := contDiff_convection_space hu_t
  have hgrad_cd : ContDiff ℝ ∞ (gradCoord3D (fun y ↦ p y t)) := by
    refine (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i <;> exact contDiff_partialCoord hp_t _
  have hlap_cd := contDiff_laplacian hu_t
  have hdiv_dt : TauCeti.PDE.pointwiseDiv (fun y ↦ deriv (u y) t) x = 0 := by
    rw [pointwiseDiv_eq_sum_partialCoord (hdt_cd.differentiable (by simp) x)]
    have hui_cd : ∀ i : Fin 3,
        ContDiff ℝ ∞ (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦ u y s i) :=
      fun i ↦ (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hns.smooth_u
    have hterm : ∀ i : Fin 3,
        partialCoord i (fun y ↦ deriv (u y) t i) x =
          deriv (fun s ↦ partialCoord i (fun y ↦ u y s i) x) t := fun i ↦ by
      have hfun : (fun y ↦ deriv (u y) t i) =
          fun y ↦ taylorCoeff 1 (fun s ↦ u y s i) t := funext fun y ↦ by
        have hproj := proj_iteratedDeriv_eq (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (u y) 1 t (contDiff_time hns.smooth_u y)
        rw [iteratedDeriv_one, iteratedDeriv_one] at hproj
        have hproj' : deriv (u y) t i = deriv (fun s ↦ u y s i) t := hproj
        rw [taylorCoeff_one, ← hproj']
      rw [hfun, ← taylorCoeff_one (fun s ↦ partialCoord i (fun y ↦ u y s i) x) t,
        taylorCoeff_partialCoord 1 i (hui_cd i) x t]
    simp_rw [hterm]
    have hd_i : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ partialCoord i (fun y ↦ u y s i) x) t :=
      fun i ↦ ((contDiff_uncurry_partialCoord i (hui_cd i)).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable (by simp) t
    have hdiv_sum : (fun s ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ u y s) x) =
        fun s ↦ ∑ i : Fin 3, partialCoord i (fun y ↦ u y s i) x := funext fun s ↦
      pointwiseDiv_eq_sum_partialCoord ((contDiff_space hns.smooth_u s).differentiable (by simp) x)
    rw [← deriv_fun_sum fun i _ ↦ hd_i i, ← congrArg (deriv · t) hdiv_sum, ← iteratedDeriv_one]
    refine iteratedDeriv_eq_zero_of_nonneg ?_ (fun s hs ↦ hns.div_free s hs x) 1 ht
    rw [hdiv_sum]
    exact ContDiff.sum fun i _ ↦ (contDiff_uncurry_partialCoord i (hui_cd i)).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)
  have hdiv_grad : TauCeti.PDE.pointwiseDiv (fun y ↦ -gradCoord3D (fun z ↦ p z t) y) x =
      -Δ (fun y ↦ p y t) x := by
    rw [pointwiseDiv_eq_sum_partialCoord (hgrad_cd.neg.differentiable (by simp) x),
      laplacian_eq_sum_partialCoord2
        ((hp_t.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun y ↦ (-gradCoord3D (fun z ↦ p z t) y) i) =
        fun y ↦ -partialCoord i (fun z ↦ p z t) y := funext fun y ↦ by simp
    rw [hfun, partialCoord_apply, fderiv_fun_neg, neg_apply, partialCoord2_apply,
      partialCoord_apply]
  have hdiv_lap : TauCeti.PDE.pointwiseDiv (fun y ↦ Re⁻¹ • Δ (fun z ↦ u z t) y) x = 0 := by
    rw [pointwiseDiv_eq_sum_partialCoord ((hlap_cd.const_smul Re⁻¹).differentiable (by simp) x)]
    have hterm : ∀ i : Fin 3,
        partialCoord i (fun y ↦ (Re⁻¹ • Δ (fun z ↦ u z t) y) i) x =
          Re⁻¹ * partialCoord i (fun y ↦ Δ (fun z ↦ u z t) y i) x := fun i ↦ by
      have hli := (proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp x
        (hlap_cd.differentiable (by simp) x)
      have hfun : (fun y ↦ (Re⁻¹ • Δ (fun z ↦ u z t) y) i) =
          fun y ↦ Re⁻¹ • Δ (fun z ↦ u z t) y i := funext fun y ↦ by simp
      rw [hfun, partialCoord_apply,
        fderiv_fun_const_smul (f := fun y ↦ Δ (fun z ↦ u z t) y i) hli Re⁻¹,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, partialCoord_apply]
    simp_rw [hterm, ← Finset.mul_sum,
      ← pointwiseDiv_eq_sum_partialCoord (hlap_cd.differentiable (by simp) x),
      pointwiseDiv_laplacian_eq_zero hu_t (hns.div_free t ht) x, mul_zero]
  have hdiv_eq := congrArg (fun V ↦ TauCeti.PDE.pointwiseDiv V x) (funext (hns.momentum t ht))
  rw [pointwiseDiv_add hdt_cd hconv_cd,
    pointwiseDiv_add (hgrad_cd.neg.add (hlap_cd.const_smul Re⁻¹)) hns.smooth_f,
    pointwiseDiv_add hgrad_cd.neg (hlap_cd.const_smul Re⁻¹),
    hdiv_dt, zero_add, hdiv_grad, hdiv_lap, add_zero] at hdiv_eq
  linarith

private lemma taylorCoeff_directionalConvection_self
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    taylorCoeff m (fun s ↦
        TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s) x) t =
      ∑ i ∈ Finset.range (m + 1),
        TauCeti.PDE.directionalConvection
          (fun y ↦ taylorCoeff i (u y) t) (fun y ↦ taylorCoeff (m - i) (u y) t) x := by
  have htm_u : ∀ k : ℕ, ContDiff ℝ ∞ (fun y ↦ taylorCoeff k (u y) t) := fun k ↦
    (contDiff_uncurry_taylorCoeff k hu).comp (contDiff_id.prodMk contDiff_const)
  ext j
  rw [proj_taylorCoeff_eq j (contDiff_time (contDiff_convection_uncurry hu) x) m t]
  have hcoord_s : (fun s : ℝ ↦
      TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s) x j) =
      fun s ↦ ∑ k : Fin 3, u x s k * partialCoord k (fun y ↦ u y s j) x := funext fun s ↦
    directionalConvection_apply_eq_sum_partialCoord
      ((contDiff_space hu s).differentiable (by simp) x) j
  have huj : ∀ k : Fin 3, ContDiff ℝ ∞ (fun s ↦ u x s k) := fun k ↦
    (proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (contDiff_time hu x)
  have huxj : ContDiff ℝ ∞ (Function.uncurry fun y s ↦ u y s j) :=
    (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hu
  have hpck : ∀ k : Fin 3, ContDiff ℝ ∞ (fun s ↦ partialCoord k (fun y ↦ u y s j) x) := fun k ↦
    (contDiff_uncurry_partialCoord k huxj).comp ((contDiff_const (c := x)).prodMk contDiff_id)
  rw [hcoord_s, taylorCoeff_fun_sum Finset.univ m _ (fun k _ ↦ (huj k).mul (hpck k)) t]
  have hterm : ∀ k : Fin 3,
      taylorCoeff m (fun s ↦ u x s k * partialCoord k (fun y ↦ u y s j) x) t =
      ∑ i ∈ Finset.range (m + 1),
        taylorCoeff i (u x) t k * partialCoord k (fun y ↦ taylorCoeff (m - i) (u y) t j) x := by
    intro k
    have hmul : (fun s ↦ u x s k * partialCoord k (fun y ↦ u y s j) x) =
        (fun s ↦ u x s k) * fun s ↦ partialCoord k (fun y ↦ u y s j) x := rfl
    rw [hmul, taylorCoeff_mul ((huj k).of_le (by simp)).contDiffAt
      ((hpck k).of_le (by simp)).contDiffAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← proj_taylorCoeff_eq k (contDiff_time hu x) i t,
      taylorCoeff_partialCoord (m - i) k huxj x t,
      show (fun y ↦ taylorCoeff (m - i) (fun s ↦ u y s j) t) =
        fun y ↦ taylorCoeff (m - i) (u y) t j from funext fun y ↦
          (proj_taylorCoeff_eq j (contDiff_time hu y) (m - i) t).symm]
  simp_rw [hterm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1)), WithLp.ofLp_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [directionalConvection_apply_eq_sum_partialCoord
    ((htm_u (m - i)).differentiable (by simp) x) j]

/-- **Higher-order momentum Taylor recurrence**: for all $m \ge 1$ and $t \ge 0$,
$(m + 1) \mathbf{u}^{(m+1)}(\mathbf{x}, t) + \sum_{i=0}^m (\mathbf{u}^{(i)} \cdot \nabla)
\mathbf{u}^{(m-i)}(\mathbf{x}, t) = -\nabla p^{(m)}(\mathbf{x}, t) +
\frac{1}{Re} \Delta \mathbf{u}^{(m)}(\mathbf{x}, t)$. -/
theorem ns3D_taylorCoeff_momentum {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ((m + 1 : ℝ)) • taylorCoeff (m + 1) (u x) t +
      ∑ i ∈ Finset.range (m + 1),
        TauCeti.PDE.directionalConvection
          (fun y ↦ taylorCoeff i (u y) t) (fun y ↦ taylorCoeff (m - i) (u y) t) x =
      -gradCoord3D (fun y ↦ taylorCoeff m (p y) t) x +
        Re⁻¹ • Δ (fun y ↦ taylorCoeff m (u y) t) x := by
  have hdt_cd : ContDiff ℝ ∞ (deriv (u x)) :=
    ((contDiff_time hns.smooth_u x).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hconv_cd := contDiff_time (contDiff_convection_uncurry hns.smooth_u) x
  have hgrad_cd : ContDiff ℝ ∞ (fun s ↦ gradCoord3D (fun y ↦ p y s) x) := by
    refine (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i <;>
      exact (contDiff_uncurry_partialCoord _ hns.smooth_p).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)
  have hlap_cd : ContDiff ℝ ∞ (fun s ↦ Δ (fun y ↦ u y s) x) := by
    have hfun : (fun s ↦ Δ (fun y ↦ u y s) x) =
        fun s ↦ ∑ k : Fin 3, partialCoord2 k k (fun y ↦ u y s) x := funext fun s ↦
      laplacian_eq_sum_partialCoord2
        (((contDiff_space hns.smooth_u s).fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero x)
    rw [hfun]
    exact ContDiff.sum fun k _ ↦
      (contDiff_uncurry_partialCoord k (contDiff_uncurry_partialCoord k hns.smooth_u)).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)
  let R : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    (deriv (u x) s + TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s) x) -
      ((-gradCoord3D (fun y ↦ p y s) x + Re⁻¹ • Δ (fun y ↦ u y s) x) + f x)
  have hR_cd : ContDiff ℝ ∞ R :=
    (hdt_cd.add hconv_cd).sub ((hgrad_cd.neg.add (hlap_cd.const_smul Re⁻¹)).add contDiff_const)
  have hR_taylor := taylorCoeff_eq_zero_of_nonneg hR_cd
    (fun s hs ↦ sub_eq_zero.mpr (hns.momentum s hs x)) m ht
  have hneg_grad : taylorCoeff m (fun s ↦ -gradCoord3D (fun y ↦ p y s) x) t =
      -gradCoord3D (fun y ↦ taylorCoeff m (p y) t) x := by
    rw [taylorCoeff_apply, iteratedDeriv_fun_neg, smul_neg]
    congr 1
    ext i
    rw [← taylorCoeff_apply, proj_taylorCoeff_eq i hgrad_cd m t, gradCoord3D_apply]
    have hfun : (fun s ↦ gradCoord3D (fun y ↦ p y s) x i) =
        fun s ↦ partialCoord i (fun y ↦ p y s) x := funext fun s ↦ by simp
    rw [hfun, taylorCoeff_partialCoord m i hns.smooth_p x t]
  have hsmul_lap : taylorCoeff m (fun s ↦ Re⁻¹ • Δ (fun y ↦ u y s) x) t =
      Re⁻¹ • Δ (fun y ↦ taylorCoeff m (u y) t) x := by
    have hfun : (fun s ↦ Re⁻¹ • Δ (fun y ↦ u y s) x) =
        Re⁻¹ • fun s ↦ Δ (fun y ↦ u y s) x := rfl
    rw [hfun, taylorCoeff_const_smul, taylorCoeff_laplacian m hns.smooth_u x t]
  rw [taylorCoeff_fun_sub m (hdt_cd.add hconv_cd)
      ((hgrad_cd.neg.add (hlap_cd.const_smul Re⁻¹)).add contDiff_const) t,
    taylorCoeff_fun_add m hdt_cd hconv_cd t,
    taylorCoeff_fun_add m (hgrad_cd.neg.add (hlap_cd.const_smul Re⁻¹)) contDiff_const t,
    taylorCoeff_fun_add m hgrad_cd.neg (hlap_cd.const_smul Re⁻¹) t,
    ← natSucc_smul_taylorCoeff_succ m (u x) t,
    taylorCoeff_directionalConvection_self hns.smooth_u m x t,
    taylorCoeff_const_of_pos (Nat.succ_le_iff.mp hm) (f x) t, add_zero, hneg_grad,
    hsmul_lap] at hR_taylor
  exact sub_eq_zero.mp hR_taylor

/-- **Higher-order pressure Taylor recurrence**: for all $m \ge 1$ and $t \ge 0$,
$\Delta p^{(m)}(\cdot, t)(\mathbf{x}) = -\sum_{i=0}^m \nabla \cdot
\left[(\mathbf{u}^{(i)} \cdot \nabla) \mathbf{u}^{(m-i)}\right](\mathbf{x}, t)$. -/
theorem ns3D_taylorCoeff_pressure {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y ↦ taylorCoeff m (p y) t) x =
      - ∑ i ∈ Finset.range (m + 1),
        TauCeti.PDE.pointwiseDiv
          (TauCeti.PDE.directionalConvection
            (fun y ↦ taylorCoeff i (u y) t) (fun y ↦ taylorCoeff (m - i) (u y) t)) x := by
  have hconv_joint := contDiff_convection_uncurry hns.smooth_u
  have hlap_cd : ContDiff ℝ ∞ (fun s ↦ Δ (fun y ↦ p y s) x) := by
    have hfun : (fun s ↦ Δ (fun y ↦ p y s) x) =
        fun s ↦ ∑ k : Fin 3, partialCoord2 k k (fun y ↦ p y s) x := funext fun s ↦
      laplacian_eq_sum_partialCoord2
        (((contDiff_space hns.smooth_p s).fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero x)
    rw [hfun]
    exact ContDiff.sum fun k _ ↦
      (contDiff_uncurry_partialCoord k (contDiff_uncurry_partialCoord k hns.smooth_p)).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)
  have hconv_k : ∀ k : Fin 3, ContDiff ℝ ∞ (Function.uncurry fun y s ↦
      TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y k) := fun k ↦
    (proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hconv_joint
  have hdiv_fun : (fun s ↦ TauCeti.PDE.pointwiseDiv
      (TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s)) x) =
      fun s ↦ ∑ k : Fin 3, partialCoord k (fun y ↦
        TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y k) x :=
    funext fun s ↦ pointwiseDiv_eq_sum_partialCoord
      ((contDiff_convection_space (contDiff_space hns.smooth_u s)).differentiable (by simp) x)
  have hpc_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (fun s ↦ partialCoord k (fun y ↦
      TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y k) x) := fun k ↦
    (contDiff_uncurry_partialCoord k (hconv_k k)).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)
  have hdiv_conv_cd : ContDiff ℝ ∞ (fun s ↦ TauCeti.PDE.pointwiseDiv
      (TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s)) x) := by
    rw [hdiv_fun]
    exact ContDiff.sum fun k _ ↦ hpc_cd k
  let Q : ℝ → ℝ := fun s ↦
    (Δ (fun y ↦ p y s) x + TauCeti.PDE.pointwiseDiv
      (TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s)) x) -
      TauCeti.PDE.pointwiseDiv f x
  have hQ_taylor := taylorCoeff_eq_zero_of_nonneg ((hlap_cd.add hdiv_conv_cd).sub contDiff_const)
    (fun s hs ↦ by
      change (Δ (fun y ↦ p y s) x + TauCeti.PDE.pointwiseDiv
        (TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s)) x) -
        TauCeti.PDE.pointwiseDiv f x = 0
      rw [ns3D_pressure_poisson hns hs x]
      ring) m ht
  have hconv_i_cd : ∀ i : ℕ, ContDiff ℝ ∞
      (TauCeti.PDE.directionalConvection
        (fun z ↦ taylorCoeff i (u z) t) (fun z ↦ taylorCoeff (m - i) (u z) t)) := fun i ↦
    let hi : ContDiff ℝ ∞ (fun z ↦ taylorCoeff i (u z) t) :=
      (contDiff_uncurry_taylorCoeff i hns.smooth_u).comp (contDiff_id.prodMk contDiff_const)
    let hmi : ContDiff ℝ ∞ (fun z ↦ taylorCoeff (m - i) (u z) t) :=
      (contDiff_uncurry_taylorCoeff (m - i) hns.smooth_u).comp (contDiff_id.prodMk contDiff_const)
    (hmi.fderiv_right (m := ∞) (by simp)).clm_apply hi
  have hdiv_taylor : taylorCoeff m (fun s ↦ TauCeti.PDE.pointwiseDiv
      (TauCeti.PDE.directionalConvection (fun y ↦ u y s) (fun y ↦ u y s)) x) t =
      ∑ i ∈ Finset.range (m + 1), TauCeti.PDE.pointwiseDiv
        (TauCeti.PDE.directionalConvection
          (fun y ↦ taylorCoeff i (u y) t) (fun y ↦ taylorCoeff (m - i) (u y) t)) x := by
    rw [hdiv_fun, taylorCoeff_fun_sum Finset.univ m _ (fun k _ ↦ hpc_cd k) t]
    have hterm_k : ∀ k : Fin 3,
        taylorCoeff m (fun s ↦ partialCoord k (fun y ↦
          TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y k) x) t =
        ∑ i ∈ Finset.range (m + 1), partialCoord k (fun y ↦ TauCeti.PDE.directionalConvection
          (fun z ↦ taylorCoeff i (u z) t) (fun z ↦ taylorCoeff (m - i) (u z) t) y k) x := by
      intro k
      rw [taylorCoeff_partialCoord m k (hconv_k k) x t]
      have hfun_y : (fun y ↦ taylorCoeff m (fun s ↦
          TauCeti.PDE.directionalConvection (fun z ↦ u z s) (fun z ↦ u z s) y k) t) =
          fun y ↦ ∑ i ∈ Finset.range (m + 1), TauCeti.PDE.directionalConvection
            (fun z ↦ taylorCoeff i (u z) t) (fun z ↦ taylorCoeff (m - i) (u z) t) y k :=
        funext fun y ↦ by
          rw [← proj_taylorCoeff_eq k (contDiff_time hconv_joint y) m t,
            taylorCoeff_directionalConvection_self hns.smooth_u m y t, WithLp.ofLp_sum,
            Finset.sum_apply]
      have hfd := fderiv_fun_sum (u := Finset.range (m + 1)) fun i _ ↦
        (proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp x
          ((hconv_i_cd i).differentiable (by simp) x)
      rw [hfun_y, partialCoord_apply]
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (single k 1)) hfd).trans
        (sum_apply _ _ _)
    simp_rw [hterm_k]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (pointwiseDiv_eq_sum_partialCoord ((hconv_i_cd i).differentiable (by simp) x)).symm
  rw [taylorCoeff_fun_sub m (hlap_cd.add hdiv_conv_cd) contDiff_const t,
    taylorCoeff_fun_add m hlap_cd hdiv_conv_cd t,
    taylorCoeff_laplacian m hns.smooth_p x t, hdiv_taylor,
    taylorCoeff_const_of_pos (Nat.succ_le_iff.mp hm) (TauCeti.PDE.pointwiseDiv f x) t,
    sub_zero] at hQ_taylor
  linarith

end NavierStokesEquations

/-! ### 3. Lemma B, Lemma C, and the Main Appendix Theorem -/

section SymmetryInvariance

private lemma symmSign3D_smul_eq_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {a b : F} :
    symmSign3D T • a = b ↔ a = symmSign3D T • b := by
  constructor <;> intro h
  · rw [← h, smul_smul, ← sq, symmSign3D_sq hT, one_smul]
  · rw [h, smul_smul, ← sq, symmSign3D_sq hT, one_smul]

private lemma symmPullback_eq_self_iff
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (∀ x, v (T x) = symmSign3D T • v x) ↔ symmPullbackVec3D T v = v := by
  constructor
  · intro hv
    ext x
    rw [symmPullbackVec3D_apply, hv x, smul_smul, ← sq, symmSign3D_sq hT, one_smul]
  · intro hv x
    have h := congrArg (fun w ↦ symmSign3D T • w x) hv
    rw [symmPullbackVec3D_apply, smul_smul, ← sq, symmSign3D_sq hT, one_smul] at h
    exact h

private lemma isPeriodic3DScalar_comp_symm3D {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hper : IsPeriodic3DScalar φ)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T) :
    IsPeriodic3DScalar (fun y ↦ φ (T y)) := by
  intro i x
  rcases hT with rfl | rfl
  · have hshift : rot3D (x + (2 * Real.pi) • single i 1) + (2 * Real.pi) • single i 1 =
        rot3D x := by
      ext j
      simp [rot3D_apply]
    have h1 := hper i (rot3D (x + (2 * Real.pi) • single i 1))
    dsimp only
    rw [← h1, hshift]
  · have hshift : trans3D (x + (2 * Real.pi) • single i 1) =
        trans3D x + (2 * Real.pi) • single i 1 := by
      ext j
      simp [trans3D_apply]
      ring
    dsimp only
    rw [hshift, hper i]

private lemma involutive3D_of_periodic {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hper : IsPeriodic3DScalar φ)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    (x : EuclideanSpace ℝ (Fin 3)) :
    φ (T (T x)) = φ x := by
  rcases hT with rfl | rfl
  · exact congrArg φ (neg_neg x)
  · have hstep : trans3D (trans3D x) =
        ((x + (2 * Real.pi) • single 0 1) + (2 * Real.pi) • single 1 1) +
          (2 * Real.pi) • single 2 1 := by
      ext i
      fin_cases i <;> simp [trans3D_apply] <;> ring
    rw [hstep, hper 2, hper 1, hper 0]

private lemma periodic_taylorCoeff_pressure {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p) (m : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsPeriodic3DScalar (fun y ↦ taylorCoeff m (p y) t₀) := by
  intro i x
  have hdiff := taylorCoeff_eq_zero_of_nonneg
    ((contDiff_time hns.smooth_p (x + (2 * Real.pi) • single i 1)).sub
      (contDiff_time hns.smooth_p x))
    (fun s hs ↦ sub_eq_zero.mpr (hns.periodic_p s hs i x)) m ht₀
  rw [taylorCoeff_fun_sub m (contDiff_time hns.smooth_p _) (contDiff_time hns.smooth_p x) t₀]
    at hdiff
  exact sub_eq_zero.mp hdiff

private lemma symm_ops_of_inv {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : IsNSSymmetry3D T) (x : EuclideanSpace ℝ (Fin 3)) :
    (∀ {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ v → symmPullbackVec3D T v = v →
      Δ v (T x) = symmSign3D T • Δ v x ∧
      TauCeti.PDE.pointwiseDiv v (T x) = TauCeti.PDE.pointwiseDiv v x) ∧
    (∀ {φ : EuclideanSpace ℝ (Fin 3) → ℝ},
      ContDiff ℝ ∞ φ → (∀ y, φ (T y) = φ y) →
      gradCoord3D φ (T x) = symmSign3D T • gradCoord3D φ x) ∧
    (∀ {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ v₁ → ContDiff ℝ ∞ v₂ →
      symmPullbackVec3D T v₁ = v₁ → symmPullbackVec3D T v₂ = v₂ →
      TauCeti.PDE.directionalConvection v₁ v₂ (T x) =
        symmSign3D T • TauCeti.PDE.directionalConvection v₁ v₂ x ∧
      TauCeti.PDE.pointwiseDiv (TauCeti.PDE.directionalConvection v₁ v₂) (T x) =
        TauCeti.PDE.pointwiseDiv (TauCeti.PDE.directionalConvection v₁ v₂) x) := by
  have hp0 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) (T x) :=
    contDiffAt_const
  have hv0 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      (T x) := contDiffAt_const
  refine ⟨fun {v} hv hpb ↦ ?_, fun {φ} hφ hinv ↦ ?_, fun {v₁ v₂} hv₁ hv₂ hp₁ hp₂ ↦ ?_⟩
  · have hL :=
      ns3D_lemmaA hT hp0 (hv.contDiffAt.of_le (by simp)) (hv.differentiable (by simp) (T x))
    rw [hpb] at hL
    exact ⟨(symmSign3D_smul_eq_iff hT).mp hL.2.1.symm, hL.2.2.1.symm⟩
  · have hL := (ns3D_lemmaA hT (hφ.contDiffAt.of_le (by simp)) hv0
      (differentiableAt_const (0 : EuclideanSpace ℝ (Fin 3)))).2.2.2.1
    rw [show (fun y ↦ φ (T y)) = φ from funext hinv] at hL
    exact (symmSign3D_smul_eq_iff hT).mp hL.symm
  · have hconv_pb : symmPullbackVec3D T (TauCeti.PDE.directionalConvection v₁ v₂) =
        TauCeti.PDE.directionalConvection v₁ v₂ := funext fun y ↦ by
      have hL := (ns3D_lemmaA hT (contDiffAt_const (c := (0 : ℝ)))
        (hv₁.contDiffAt.of_le (by simp)) (hv₂.differentiable (by simp) (T y))).2.2.2.2
      rw [hp₁, hp₂] at hL
      rw [symmPullbackVec3D_apply, hL]
    have hconv_cd : ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection v₁ v₂) :=
      (hv₂.fderiv_right (m := ∞) (by simp)).clm_apply hv₁
    have hLdiv := (ns3D_lemmaA hT hp0 (hconv_cd.contDiffAt.of_le (by simp))
      (hconv_cd.differentiable (by simp) (T x))).2.2.1
    rw [hconv_pb] at hLdiv
    have hconv_at := congrArg (fun g ↦ g x) hconv_pb
    rw [symmPullbackVec3D_apply] at hconv_at
    exact ⟨(symmSign3D_smul_eq_iff hT).mp hconv_at, hLdiv.symm⟩

/-- **Lemma B, base case $m = 0$**: if $\mathbf{u}(T\mathbf{x}, t_0) =
\sigma(T)\mathbf{u}(\mathbf{x}, t_0)$ and $\mathbf{f}(T\mathbf{x}) =
\sigma(T)\mathbf{f}(\mathbf{x})$, then $p(T\mathbf{x}, t_0) = p(\mathbf{x}, t_0)$ and
$\mathbf{u}^{(1)}(T\mathbf{x}, t_0) = \sigma(T)\mathbf{u}^{(1)}(\mathbf{x}, t_0)$. -/
theorem ns3D_lemmaB_base {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hu0 : ∀ x, u (T x) t₀ = symmSign3D T • u x t₀)
    (hf : ∀ x, f (T x) = symmSign3D T • f x) :
    (∀ x, taylorCoeff 0 (p (T x)) t₀ = taylorCoeff 0 (p x) t₀) ∧
    (∀ x, taylorCoeff 1 (u (T x)) t₀ = symmSign3D T • taylorCoeff 1 (u x) t₀) := by
  have hu0_pb : symmPullbackVec3D T (fun y ↦ u y t₀) = fun y ↦ u y t₀ :=
    (symmPullback_eq_self_iff hT (fun y ↦ u y t₀)).mp hu0
  have hf_pb : symmPullbackVec3D T f = f := (symmPullback_eq_self_iff hT f).mp hf
  have hp_t₀ := contDiff_space hns.smooth_p t₀
  have hu_t₀ := contDiff_space hns.smooth_u t₀
  have hlap_p : ∀ x, Δ (fun y ↦ p (T y) t₀) x = Δ (fun y ↦ p y t₀) x := fun x ↦ by
    obtain ⟨hvec, _, hconv⟩ := symm_ops_of_inv hT x
    have hL := (ns3D_lemmaA hT (hp_t₀.contDiffAt.of_le (by simp))
      (hu_t₀.contDiffAt.of_le (by simp)) (hu_t₀.differentiable (by simp) (T x))).1
    rw [hL, ns3D_pressure_poisson hns ht₀ (T x), ns3D_pressure_poisson hns ht₀ x,
      (hvec hns.smooth_f hf_pb).2, (hconv hu_t₀ hu_t₀ hu0_pb hu0_pb).2]
  have hp_eq : ∀ x, p (T x) t₀ = p x t₀ :=
    eq_comp_of_laplacian_sub_eq_zero_of_involutive3D
      (hp_t₀.of_le (by simp)) ((hp_t₀.comp (contDiff_symm3D hT)).of_le (by simp))
      (hns.periodic_p t₀ ht₀) (isPeriodic3DScalar_comp_symm3D (hns.periodic_p t₀ ht₀) hT)
      (involutive3D_of_periodic (hns.periodic_p t₀ ht₀) hT) hlap_p
  refine ⟨fun x ↦ by simp [hp_eq x], fun x ↦ ?_⟩
  rw [taylorCoeff_one, taylorCoeff_one]
  obtain ⟨hvec, hgrad, hconv⟩ := symm_ops_of_inv hT x
  have hm_Tx := hns.momentum t₀ ht₀ (T x)
  have hsmul_x := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ symmSign3D T • w)
    (hns.momentum t₀ ht₀ x)
  rw [smul_add, smul_add, smul_add, smul_neg, smul_comm (symmSign3D T) Re⁻¹,
    ← (hconv hu_t₀ hu_t₀ hu0_pb hu0_pb).1, ← hgrad hp_t₀ hp_eq, ← (hvec hu_t₀ hu0_pb).1,
    ← hf x, ← hm_Tx] at hsmul_x
  exact (add_right_cancel hsmul_x).symm

/-- **Lemma B**: for all $m \ge 0$, if $\mathbf{u}(T\mathbf{x}, t_0) =
\sigma(T)\mathbf{u}(\mathbf{x}, t_0)$ and
$\mathbf{f}(T\mathbf{x}) = \sigma(T)\mathbf{f}(\mathbf{x})$, then
$p^{(m)}(T\mathbf{x}, t_0) = p^{(m)}(\mathbf{x}, t_0)$ and
$\mathbf{u}^{(m+1)}(T\mathbf{x}, t_0) = \sigma(T)\mathbf{u}^{(m+1)}(\mathbf{x}, t_0)$. -/
theorem ns3D_lemmaB {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hu0 : ∀ x, u (T x) t₀ = symmSign3D T • u x t₀)
    (hf : ∀ x, f (T x) = symmSign3D T • f x) :
    ∀ m : ℕ,
      (∀ x, taylorCoeff m (p (T x)) t₀ = taylorCoeff m (p x) t₀) ∧
      (∀ x, taylorCoeff (m + 1) (u (T x)) t₀ = symmSign3D T • taylorCoeff (m + 1) (u x) t₀) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ns3D_lemmaB_base hns hT ht₀ hu0 hf
    | succ n =>
      have hu_le : ∀ i ≤ n + 1, ∀ x,
          taylorCoeff i (u (T x)) t₀ = symmSign3D T • taylorCoeff i (u x) t₀ := by
        intro i hi x
        cases i with
        | zero => simpa using hu0 x
        | succ k => exact (ih k (Nat.lt_succ_of_le (Nat.succ_le_succ_iff.mp hi))).2 x
      have hu_pb_le : ∀ i ≤ n + 1,
          symmPullbackVec3D T (fun y ↦ taylorCoeff i (u y) t₀) =
            fun y ↦ taylorCoeff i (u y) t₀ := fun i hi ↦
        (symmPullback_eq_self_iff hT (fun y ↦ taylorCoeff i (u y) t₀)).mp (hu_le i hi)
      have hp_cd : ContDiff ℝ ∞ (fun y ↦ taylorCoeff (n + 1) (p y) t₀) :=
        (contDiff_uncurry_taylorCoeff (n + 1) hns.smooth_p).comp (contDiff_id.prodMk contDiff_const)
      have hu_cd : ∀ i : ℕ, ContDiff ℝ ∞ (fun y ↦ taylorCoeff i (u y) t₀) := fun i ↦
        (contDiff_uncurry_taylorCoeff i hns.smooth_u).comp (contDiff_id.prodMk contDiff_const)
      have hlap_pn : ∀ x,
          Δ (fun y ↦ taylorCoeff (n + 1) (p (T y)) t₀) x =
            Δ (fun y ↦ taylorCoeff (n + 1) (p y) t₀) x := fun x ↦ by
        obtain ⟨_, _, hconv⟩ := symm_ops_of_inv hT x
        have hL := (ns3D_lemmaA hT (hp_cd.contDiffAt.of_le (by simp))
          ((hu_cd 0).contDiffAt.of_le (by simp)) ((hu_cd 0).differentiable (by simp) (T x))).1
        rw [hL, ns3D_taylorCoeff_pressure hns (Nat.le_add_left 1 n) ht₀ (T x),
          ns3D_taylorCoeff_pressure hns (Nat.le_add_left 1 n) ht₀ x]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (hconv (hu_cd i) (hu_cd (n + 1 - i))
          (hu_pb_le i hin) (hu_pb_le (n + 1 - i) (Nat.sub_le (n + 1) i))).2
      have hper_pn := periodic_taylorCoeff_pressure hns (n + 1) ht₀
      have hpn_eq : ∀ x, taylorCoeff (n + 1) (p (T x)) t₀ = taylorCoeff (n + 1) (p x) t₀ :=
        eq_comp_of_laplacian_sub_eq_zero_of_involutive3D
          (hp_cd.of_le (by simp)) ((hp_cd.comp (contDiff_symm3D hT)).of_le (by simp))
          hper_pn (isPeriodic3DScalar_comp_symm3D hper_pn hT)
          (involutive3D_of_periodic hper_pn hT) hlap_pn
      refine ⟨hpn_eq, fun x ↦ ?_⟩
      obtain ⟨hvec, hgrad, hconv⟩ := symm_ops_of_inv hT x
      have hconv_sum :
          (∑ i ∈ Finset.range (n + 1 + 1), TauCeti.PDE.directionalConvection
            (fun y ↦ taylorCoeff i (u y) t₀) (fun y ↦ taylorCoeff (n + 1 - i) (u y) t₀) (T x)) =
          symmSign3D T • ∑ i ∈ Finset.range (n + 1 + 1), TauCeti.PDE.directionalConvection
            (fun y ↦ taylorCoeff i (u y) t₀) (fun y ↦ taylorCoeff (n + 1 - i) (u y) t₀) x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (hconv (hu_cd i) (hu_cd (n + 1 - i))
          (hu_pb_le i hin) (hu_pb_le (n + 1 - i) (Nat.sub_le (n + 1) i))).1
      have hm_Tx := ns3D_taylorCoeff_momentum hns (Nat.le_add_left 1 n) ht₀ (T x)
      have hsmul_x := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ symmSign3D T • w)
        (ns3D_taylorCoeff_momentum hns (Nat.le_add_left 1 n) ht₀ x)
      rw [smul_add, smul_add, smul_neg, smul_comm (symmSign3D T) Re⁻¹,
        ← hconv_sum, ← hgrad hp_cd hpn_eq, ← (hvec (hu_cd (n + 1)) (hu_pb_le (n + 1) le_rfl)).1,
        ← hm_Tx] at hsmul_x
      have hcoeff_eq := (add_right_cancel hsmul_x).symm
      rw [smul_comm (symmSign3D T)] at hcoeff_eq
      have hnonzero : (((n + 1 : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
      have hdiv := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ (((n + 1 : ℕ) + 1 : ℝ))⁻¹ • w)
        hcoeff_eq
      rw [smul_smul, inv_mul_cancel₀ hnonzero, one_smul, smul_smul,
        inv_mul_cancel₀ hnonzero, one_smul] at hdiv
      exact hdiv

/-- **Lemma C**: if $\mathbf{u}(T\mathbf{x}, t_0) = \sigma(T)\mathbf{u}(\mathbf{x}, t_0)$ at
$t_0 \ge 0$, $\mathbf{f}(T\mathbf{x}) = \sigma(T)\mathbf{f}(\mathbf{x})$, and the temporal Taylor
series of $\mathbf{u}$ at $t_0$ converges on $|t - t_0| < \rho$ ($\rho > 0$), then
$\mathbf{u}(T\mathbf{x}, t) = \sigma(T)\mathbf{u}(\mathbf{x}, t)$ for all
$t \in [t_0, t_0 + \rho)$. -/
theorem ns3D_lemmaC {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (_hρ : 0 < ρ)
    (hu0 : ∀ x, u (T x) t₀ = symmSign3D T • u x t₀)
    (hf : ∀ x, f (T x) = symmSign3D T • f x)
    (htaylor : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), |t - t₀| < ρ →
      HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (u x) t₀) (u x t)) :
    ∀ t ∈ Set.Ico t₀ (t₀ + ρ), ∀ x : EuclideanSpace ℝ (Fin 3),
      u (T x) t = symmSign3D T • u x t := by
  intro t ht x
  have hlt : |t - t₀| < ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hs1 := htaylor (T x) t hlt
  have hs2 : HasSum
      (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (symmSign3D T • u x) t₀)
      (symmSign3D T • u x t) := by
    have hsmul := (htaylor x t hlt).const_smul (symmSign3D T)
    convert hsmul using 1
    ext m i
    rw [taylorCoeff_const_smul, smul_comm]
  refine eq_of_hasSum_taylorCoeff_eq hs1 hs2 fun m ↦ ?_
  rw [taylorCoeff_const_smul]
  cases m with
  | zero => simpa using hu0 x
  | succ k => exact (ns3D_lemmaB hns hT ht₀ hu0 hf k).2 x

/-- **Theorem of Spatial Symmetry Invariance of 3D Navier–Stokes Equations** (Appendix of
`arXiv:2603.04447v1`): if a classical $2\pi$-periodic 3D incompressible Navier–Stokes solution
$\mathbf{u}$ has spatial symmetry $\mathbf{u}(T\mathbf{x}, 0) = \sigma(T)\mathbf{u}(\mathbf{x}, 0)$
at $t = 0$ and $\mathbf{f}(T\mathbf{x}) = \sigma(T)\mathbf{f}(\mathbf{x})$ for
$T \in \{\mathrm{rot3D}, \mathrm{trans3D}\}$, and its temporal Taylor series at every $t_0 \ge 0$
has a positive radius of convergence $\rho(t_0) > 0$, then
$\mathbf{u}(T\mathbf{x}, t) = \sigma(T)\mathbf{u}(\mathbf{x}, t)$ for all $t \ge 0$ (and in
particular all $t > 0$). -/
theorem ns3D_spatial_symmetry_invariance {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsNSSymmetry3D T)
    (hu0 : ∀ x, u (T x) 0 = symmSign3D T • u x 0)
    (hf : ∀ x, f (T x) = symmSign3D T • f x)
    (htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (u x) t₀) (u x t)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin 3),
      u (T x) t = symmSign3D T • u x t := by
  let P : ℝ → Prop := fun t ↦ ∀ x : EuclideanSpace ℝ (Fin 3), u (T x) t = symmSign3D T • u x t
  have hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ P t} := by
    have heq : {t : ℝ | 0 ≤ t ∧ P t} =
        Set.Ici (0 : ℝ) ∩ ⋂ x : EuclideanSpace ℝ (Fin 3),
          {t : ℝ | u (T x) t = symmSign3D T • u x t} := by
      ext t
      simp [P]
    rw [heq]
    refine isClosed_Ici.inter (isClosed_iInter fun x ↦ ?_)
    exact isClosed_eq (contDiff_time hns.smooth_u (T x)).continuous
      (Continuous.const_smul (contDiff_time hns.smooth_u x).continuous (symmSign3D T))
  exact forall_nonneg_of_isClosed_of_local_right hu0 hclosed fun t₀ ht₀ hPt₀ ↦ by
    obtain ⟨ρ, hρ, hconv⟩ := htaylor t₀ ht₀
    exact ⟨ρ, hρ, fun t ht1 ht2 ↦ ns3D_lemmaC hns hT ht₀ hρ hPt₀ hf hconv t ⟨ht1, ht2⟩⟩

/-- Combined spatial symmetry invariance under both coordinate inversion (`rot3D`, $x'_i = -x_i$)
and half-period translation (`trans3D`, $x'_i = x_i + \pi$). -/
theorem ns3D_spatial_symmetry_invariance_both {Re : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hns : IsNavierStokes3D Re f u p)
    (hu0_rot : ∀ x, u (-x) 0 = -u x 0)
    (hu0_trans : ∀ x, u (trans3D x) 0 = u x 0)
    (hf_rot : ∀ x, f (-x) = -f x)
    (hf_trans : ∀ x, f (trans3D x) = f x)
    (htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (u x) t₀) (u x t)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin 3),
      u (-x) t = -u x t ∧ u (trans3D x) t = u x t := by
  have hrot := ns3D_spatial_symmetry_invariance hns (Or.inl rfl)
    (fun x ↦ by simpa [rot3D_def, symmSign3D_rot3D] using hu0_rot x)
    (fun x ↦ by simpa [rot3D_def, symmSign3D_rot3D] using hf_rot x) htaylor
  have htrans := ns3D_spatial_symmetry_invariance hns (Or.inr rfl)
    (fun x ↦ by simpa [symmSign3D_trans3D] using hu0_trans x)
    (fun x ↦ by simpa [symmSign3D_trans3D] using hf_trans x) htaylor
  intro t ht x
  exact ⟨by simpa [rot3D_def, symmSign3D_rot3D] using hrot t ht x,
    by simpa [symmSign3D_trans3D] using htrans t ht x⟩

end SymmetryInvariance

/-! ### 4. Non-vacuity witness: 3D periodic shear flow -/

section NonVacuityWitness

/-- Velocity field $\mathbf{u}(\mathbf{x}, t) = (\sin(2 x_1), 0, 0)$ of the 3D periodic shear
flow witness. -/
@[expose] noncomputable def periodicShear3DVel (x : EuclideanSpace ℝ (Fin 3)) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (2 * x 1), 0, 0]

/-- Unfolding formula for `periodicShear3DVel`. -/
lemma periodicShear3DVel_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    periodicShear3DVel x t = WithLp.toLp 2 ![Real.sin (2 * x 1), 0, 0] := rfl

/-- Component evaluation of `periodicShear3DVel`. -/
@[simp, grind =]
lemma periodicShear3DVel_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    periodicShear3DVel x t i = if i = 0 then Real.sin (2 * x 1) else 0 := by
  fin_cases i <;> rfl

/-- Zero pressure field $p(\mathbf{x}, t) = 0$ for the 3D periodic shear flow witness. -/
@[expose] def periodicShear3DPress (_x : EuclideanSpace ℝ (Fin 3)) (_t : ℝ) : ℝ := 0

/-- Unfolding formula for `periodicShear3DPress`. -/
lemma periodicShear3DPress_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    periodicShear3DPress x t = 0 := rfl

/-- Evaluation formula for `periodicShear3DPress`. -/
@[simp, grind =]
lemma periodicShear3DPress_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    periodicShear3DPress x t = 0 := rfl

/-- Steady-state periodic force $\mathbf{f}(\mathbf{x}) = (4 Re^{-1} \sin(2 x_1), 0, 0)$ for the
3D periodic shear flow witness. -/
@[expose] noncomputable def periodicShear3DForce (Re : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![4 * Re⁻¹ * Real.sin (2 * x 1), 0, 0]

/-- Unfolding formula for `periodicShear3DForce`. -/
lemma periodicShear3DForce_def (Re : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    periodicShear3DForce Re x = WithLp.toLp 2 ![4 * Re⁻¹ * Real.sin (2 * x 1), 0, 0] := rfl

/-- Component evaluation of `periodicShear3DForce`. -/
@[simp, grind =]
lemma periodicShear3DForce_apply (Re : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    periodicShear3DForce Re x i = if i = 0 then 4 * Re⁻¹ * Real.sin (2 * x 1) else 0 := by
  fin_cases i <;> rfl

private lemma partialCoord_sin_two_x1 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialCoord i (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (2 * y 1)) x =
      if i = 1 then 2 * Real.cos (2 * x 1) else 0 := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 1)
      ((2 : ℝ) • (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    ((proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul 2
  have hcomp : HasFDerivAt (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 1)
      (Real.cos (2 * x 1) • ((2 : ℝ) • (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
      x :=
    (Real.hasDerivAt_sin (2 * x 1)).comp_hasFDerivAt x hlin
  have hcomp_fun : (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 1) =
      fun y ↦ Real.sin (2 * y 1) := rfl
  rw [partialCoord_apply, ← hcomp_fun, hcomp.fderiv]
  fin_cases i <;> simp [mul_comm]

private lemma partialCoord2_sin_two_x1 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialCoord2 i i (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (2 * y 1)) x =
      if i = 1 then -4 * Real.sin (2 * x 1) else 0 := by
  have hfun : partialCoord i (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (2 * y 1)) =
      fun y ↦ if i = 1 then 2 * Real.cos (2 * y 1) else 0 :=
    funext (partialCoord_sin_two_x1 i)
  rw [partialCoord2_apply, hfun]
  by_cases hi : i = 1
  · subst hi
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 1)
        ((2 : ℝ) • (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
      ((proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul 2
    have hcos0 : HasFDerivAt (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 1)
        ((-Real.sin (2 * x 1)) •
          ((2 : ℝ) • (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x :=
      (Real.hasDerivAt_cos (2 * x 1)).comp_hasFDerivAt x hlin
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.cos (2 * y 1))
        ((2 : ℝ) • ((-Real.sin (2 * x 1)) •
          ((2 : ℝ) • (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))) x :=
      hcos0.const_mul (2 : ℝ)
    have hite : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        if (1 : Fin 3) = 1 then 2 * Real.cos (2 * y 1) else 0) =
        fun y ↦ 2 * Real.cos (2 * y 1) := funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hp11 : (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (single 1 1) = 1 := by simp
    rw [partialCoord_apply, hite, hcos.fderiv, smul_apply, smul_apply, smul_apply, hp11,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [↓reduceIte]
    ring
  · have hite : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        if i = 1 then 2 * Real.cos (2 * y 1) else 0) = fun _ ↦ 0 :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
    rw [partialCoord_apply, hite, fderiv_const_apply]
    simp [hi]

/-- The 3D periodic shear flow `(periodicShear3DVel, periodicShear3DPress, periodicShear3DForce Re)`
is a smooth $2\pi$-periodic incompressible Navier–Stokes solution for every `Re : ℝ`. -/
theorem isNavierStokes3D_periodicShear3D (Re : ℝ) :
    IsNavierStokes3D Re (periodicShear3DForce Re) periodicShear3DVel periodicShear3DPress := by
  have hsin_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (2 * y 1)) :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry periodicShear3DVel) := by
    refine (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i <;> [exact hsin_cd.comp contDiff_fst; exact contDiff_const; exact contDiff_const]
  have hf_cd : ContDiff ℝ ∞ (periodicShear3DForce Re) := by
    refine (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i <;> [exact contDiff_const.mul hsin_cd; exact contDiff_const; exact contDiff_const]
  have hsin_per (z : ℝ) : Real.sin (2 * (z + 2 * Real.pi)) = Real.sin (2 * z) := by
    have harg : 2 * (z + 2 * Real.pi) = 2 * z + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hcomp0 (t : ℝ) : (fun y ↦ periodicShear3DVel y t 0) = fun y ↦ Real.sin (2 * y 1) :=
    funext fun y ↦ by simp
  have hcomp_pos (t : ℝ) {j : Fin 3} (hj : j ≠ 0) :
      (fun y ↦ periodicShear3DVel y t j) = fun _ ↦ 0 := funext fun y ↦ by simp [hj]
  refine
    { smooth_u := hu_cd
      smooth_p := contDiff_const
      smooth_f := hf_cd
      periodic_u := fun t _ i x ↦ by
        ext j
        fin_cases i <;> fin_cases j <;> simp [periodicShear3DVel_apply, hsin_per]
      periodic_p := fun _ _ _ _ ↦ rfl
      periodic_f := fun i x ↦ by
        ext j
        fin_cases i <;> fin_cases j <;> simp [periodicShear3DForce_apply, hsin_per]
      div_free := fun t _ x ↦ by
        rw [pointwiseDiv_eq_sum_partialCoord
          ((contDiff_space hu_cd t).differentiable (by simp) x), Fin.sum_univ_three]
        change partialCoord 0 (fun y ↦ periodicShear3DVel y t 0) x +
          partialCoord 1 (fun y ↦ periodicShear3DVel y t 1) x +
          partialCoord 2 (fun y ↦ periodicShear3DVel y t 2) x = 0
        rw [hcomp0 t, hcomp_pos t (by decide), hcomp_pos t (by decide), partialCoord_sin_two_x1 0 x]
        simp [partialCoord_apply]
      momentum := fun t _ x ↦ by
        have hdt : deriv (periodicShear3DVel x) t = 0 := deriv_const t (periodicShear3DVel x 0)
        have hconv : TauCeti.PDE.directionalConvection
            (fun y ↦ periodicShear3DVel y t) (fun y ↦ periodicShear3DVel y t) x = 0 := by
          ext j
          rw [directionalConvection_apply_eq_sum_partialCoord
            ((contDiff_space hu_cd t).differentiable (by simp) x) j, Fin.sum_univ_three]
          by_cases hj : j = 0
          · subst hj
            change periodicShear3DVel x t 0 * partialCoord 0 (fun y ↦ periodicShear3DVel y t 0) x +
              periodicShear3DVel x t 1 * partialCoord 1 (fun y ↦ periodicShear3DVel y t 0) x +
              periodicShear3DVel x t 2 * partialCoord 2 (fun y ↦ periodicShear3DVel y t 0) x = 0
            rw [hcomp0 t, partialCoord_sin_two_x1 0 x]
            simp
          · change periodicShear3DVel x t 0 * partialCoord 0 (fun y ↦ periodicShear3DVel y t j) x +
              periodicShear3DVel x t 1 * partialCoord 1 (fun y ↦ periodicShear3DVel y t j) x +
              periodicShear3DVel x t 2 * partialCoord 2 (fun y ↦ periodicShear3DVel y t j) x = 0
            rw [hcomp_pos t hj]
            simp [partialCoord_apply]
        have hgrad : gradCoord3D (fun y ↦ periodicShear3DPress y t) x = 0 := by
          ext j
          fin_cases j <;> simp [gradCoord3D_apply, partialCoord_apply]
        have hlap : Δ (fun y ↦ periodicShear3DVel y t) x =
            WithLp.toLp 2 ![-4 * Real.sin (2 * x 1), 0, 0] := by
          ext j
          have hj_cd : ContDiff ℝ ∞ (fun y ↦ periodicShear3DVel y t j) :=
            (proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (contDiff_space hu_cd t)
          rw [laplacian_coord_apply (contDiff_space hu_cd t) x j,
            laplacian_vec3_eq
              ((hj_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
          by_cases hj : j = 0
          · subst hj
            change partialCoord2 0 0 (fun y ↦ periodicShear3DVel y t 0) x +
                partialCoord2 1 1 (fun y ↦ periodicShear3DVel y t 0) x +
                partialCoord2 2 2 (fun y ↦ periodicShear3DVel y t 0) x =
              -4 * Real.sin (2 * x 1)
            rw [hcomp0 t, partialCoord2_sin_two_x1 0 x, partialCoord2_sin_two_x1 1 x,
              partialCoord2_sin_two_x1 2 x]
            simp
          · have hpc0 (k : Fin 3) :
                partialCoord2 k k (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x = 0 := by
              rw [partialCoord2_apply, partialCoord_apply,
                show partialCoord k (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) = fun _ ↦ 0 from
                  funext fun _ ↦ by rw [partialCoord_apply, fderiv_const_apply]; simp,
                fderiv_const_apply]
              simp
            rw [hcomp_pos t hj, hpc0 0, hpc0 1, hpc0 2]
            fin_cases j <;> simp at hj ⊢
        rw [hdt, hconv, hgrad, hlap]
        ext j
        fin_cases j <;> simp [periodicShear3DForce_apply]
        ring }

/-- Joint non-vacuity of `ns3D_spatial_symmetry_invariance` and
`ns3D_spatial_symmetry_invariance_both` on the nontrivial 3D periodic shear flow witness. -/
theorem periodicShear3D_satisfies_symmetry_hypotheses (Re : ℝ) :
    IsNavierStokes3D Re (periodicShear3DForce Re) periodicShear3DVel periodicShear3DPress ∧
    (∀ x, periodicShear3DVel (-x) 0 = -periodicShear3DVel x 0) ∧
    (∀ x, periodicShear3DVel (trans3D x) 0 = periodicShear3DVel x 0) ∧
    (∀ x, periodicShear3DForce Re (-x) = -periodicShear3DForce Re x) ∧
    (∀ x, periodicShear3DForce Re (trans3D x) = periodicShear3DForce Re x) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (periodicShear3DVel x) t₀)
          (periodicShear3DVel x t)) ∧
    periodicShear3DVel (WithLp.toLp 2 ![0, Real.pi / 4, 0]) 0 0 = 1 := by
  refine ⟨isNavierStokes3D_periodicShear3D Re, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; ext j; fin_cases j <;> simp [periodicShear3DVel_apply, mul_neg, Real.sin_neg]
  · intro x; ext j
    fin_cases j <;> simp [periodicShear3DVel_apply, trans3D_apply, mul_add, Real.sin_add_two_pi]
  · intro x; ext j; fin_cases j <;> simp [periodicShear3DForce_apply, mul_neg, Real.sin_neg]
  · intro x; ext j
    fin_cases j <;> simp [periodicShear3DForce_apply, trans3D_apply, mul_add, Real.sin_add_two_pi]
  · intro t₀ _
    refine ⟨1, zero_lt_one, fun x t _ ↦ ?_⟩
    have hsingle : (fun m : ℕ ↦
        ((t - t₀) ^ m) • taylorCoeff m (periodicShear3DVel x) t₀) =
        Pi.single 0 (periodicShear3DVel x t) := funext fun m ↦ by
      rcases m with _ | k
      · simp [periodicShear3DVel_def]
      · have hconst : periodicShear3DVel x = fun _ : ℝ ↦ periodicShear3DVel x 0 := rfl
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), hconst,
          taylorCoeff_const_of_pos (Nat.succ_pos k), smul_zero]
    rw [hsingle]
    exact hasSum_single 0 fun m hm ↦ Pi.single_eq_of_ne hm _
  · simp only [periodicShear3DVel_apply, ↓reduceIte]
    have hpi : (2 : ℝ) * (WithLp.toLp 2 ![0, Real.pi / 4, 0] : EuclideanSpace ℝ (Fin 3)) 1 =
        Real.pi / 2 := by
      change 2 * (Real.pi / 4) = Real.pi / 2; ring
    rw [hpi, Real.sin_pi_div_two]
end NonVacuityWitness

end Papers.arxiv_2603_04447
