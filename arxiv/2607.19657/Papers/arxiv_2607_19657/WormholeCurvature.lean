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

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2607_19657.WormholeParameters
public import Papers.arxiv_2607_19657.WormholeSpacetime
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# 4D Wormhole Curvature, Einstein Tensor, and Trace-Free Unimodular Field Equations

Formalization of Sections 2 and 3 of `arXiv:2607.19657v2` (`main.tex` Eqs. `(1)-(7)`, `(19)`,
`(21)`): tetrad Lie brackets and Levi-Civita connection coefficients, curvature/Ricci/scalar
curvature/Einstein tensors for `staticSphericalMetric`, anisotropic fluid stress-energy,
`wormholeChart`, `wormholeMetric`, and the trace-free unimodular field equation.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2607_19657

/-! ### 1. Ambient Frame Regularity, Directional Derivatives, and Lie Brackets -/

private def tetradCoeffA (f : ℝ → ℝ) (y : E₄) : ℝ := Real.sqrt (f (y 1)) / y 1

private def tetradCoeffC (y : E₄) : ℝ := Real.cos (y 2) / (y 1 * Real.sin (y 2))

private abbrev proj4 (i : Fin 4) : E₄ →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma hasFDerivAt_prod_coord (φ ψ : ℝ → ℝ) {d₁ d₂ : ℝ} {y : E₄}
    (hφ : HasDerivAt φ d₁ (y 1)) (hψ : HasDerivAt ψ d₂ (y 2)) :
    HasFDerivAt (fun z : E₄ ↦ φ (z 1) * ψ (z 2))
      ((φ (y 1) * d₂) • proj4 2 + (ψ (y 2) * d₁) • proj4 1) y :=
  ((hφ.comp_hasFDerivAt y (proj4 1).hasFDerivAt).mul
    (hψ.comp_hasFDerivAt y (proj4 2).hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp [add_apply, smul_apply, smul_eq_mul]; ring)

private lemma fderiv_tetradVec_zero (f : ℝ → ℝ) (y w : E₄) :
    fderiv ℝ (tetradVec f 0) y w = 0 := by
  rw [show tetradVec f 0 = fun _ ↦ basis4 0 from funext (tetradVec_zero f),
    fderiv_const_apply, zero_apply]

section Tetrad

variable (U : Opens E₄) (f : ℝ → ℝ)
  (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
include U hU

private lemma contMDiff_tetradCoeffC :
    ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ) ∞ (fun y : U ↦ tetradCoeffC y.1) :=
  contMDiff_openChartScalar fun y hy ↦ let ⟨hr, hth, _⟩ := hU y hy
    (Real.contDiff_cos.contDiffAt.comp y (proj4 2).contDiff.contDiffAt).div
      ((proj4 1).contDiff.contDiffAt.mul
        (Real.contDiff_sin.contDiffAt.comp y (proj4 2).contDiff.contDiffAt))
      (mul_ne_zero hr.ne' (Real.sin_pos_of_mem_Ioo hth).ne')

private lemma mvfderiv_tetradCoeffC (x : U) (v : TangentSpace 𝓘(ℝ, E₄) x) :
    mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦ tetradCoeffC y.1) x v =
      -(ts4Equiv x v 1) * (Real.cos (x.1 2) / (x.1 1 ^ 2 * Real.sin (x.1 2))) -
        ts4Equiv x v 2 / (x.1 1 * Real.sin (x.1 2) ^ 2) := by
  obtain ⟨hr, hth, _⟩ := hU x.1 x.2; have hsin := (Real.sin_pos_of_mem_Ioo hth).ne'
  have hfd := hasFDerivAt_prod_coord (fun r ↦ 1 / r) (fun θ ↦ Real.cos θ / Real.sin θ)
    ((hasDerivAt_const (x.1 1) (1 : ℝ)).div (hasDerivAt_id (x.1 1)) hr.ne')
    ((Real.hasDerivAt_cos (x.1 2)).div (Real.hasDerivAt_sin (x.1 2)) hsin)
  rw [show tetradCoeffC = fun z ↦ (1 / z 1) * (Real.cos (z 2) / Real.sin (z 2)) from
    funext fun z ↦ by dsimp [tetradCoeffC]; ring, mvfderiv_openChartScalar hfd.differentiableAt v]
  refine (DFunLike.congr_fun hfd.fderiv (ts4Equiv x v)).trans ?_
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  field_simp [hr.ne', hsin]
  linear_combination -(ts4Equiv x v 2 * x.1 1 * Real.sin_sq_add_cos_sq (x.1 2))

private lemma hasFDerivAt_tetradVec_two (x : U) :
    HasFDerivAt (tetradVec f 2)
      (((-(1 / x.1 1 ^ 2)) • proj4 1).smulRight (basis4 2)) x.1 := by
  have hfd := (((hasDerivAt_const (x.1 1) (1 : ℝ)).div (hasDerivAt_id (x.1 1))
    (hU x.1 x.2).1.ne').comp_hasFDerivAt x.1 (proj4 1).hasFDerivAt).smul_const (basis4 2)
  rw [show tetradVec f 2 = fun z ↦ (1 / z 1) • basis4 2 from funext (tetradVec_two f)]
  exact hfd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul, zero_mul, mul_one, id_eq]
    congr 1; ring)

private lemma hasFDerivAt_tetradVec_three (x : U) :
    HasFDerivAt (tetradVec f 3)
      ((-(1 / (x.1 1 ^ 2 * Real.sin (x.1 2))) • proj4 1 -
        (Real.cos (x.1 2) / (x.1 1 * Real.sin (x.1 2) ^ 2)) • proj4 2).smulRight
          (basis4 3)) x.1 := by
  obtain ⟨hr, hth, _⟩ := hU x.1 x.2; have hsin := (Real.sin_pos_of_mem_Ioo hth).ne'
  have hfd := (hasFDerivAt_prod_coord (fun r ↦ 1 / r) (fun θ ↦ 1 / Real.sin θ)
    ((hasDerivAt_const (x.1 1) (1 : ℝ)).div (hasDerivAt_id (x.1 1)) hr.ne')
    ((hasDerivAt_const (x.1 2) (1 : ℝ)).div (Real.hasDerivAt_sin (x.1 2)) hsin)).smul_const
    (basis4 3)
  rw [show tetradVec f 3 = fun z ↦ ((1 / z 1) * (1 / Real.sin (z 2))) • basis4 3 from
    funext fun z ↦ by rw [tetradVec_three]; congr 1; ring]
  exact hfd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.smulRight_apply, sub_apply, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    congr 1; field_simp [hr.ne', hsin]; ring)

variable (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
include f hf

private lemma contMDiff_tetradCoeffA :
    ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ) ∞ (fun y : U ↦ tetradCoeffA f y.1) :=
  contMDiff_openChartScalar fun y hy ↦ let ⟨hr, _, hfpos⟩ := hU y hy
    ((Real.contDiffAt_sqrt hfpos.ne').comp y
      ((hf y hy).comp y (proj4 1).contDiff.contDiffAt)).div
      (proj4 1).contDiff.contDiffAt hr.ne'

private lemma hasDerivAt_sqrt_f {x : U} :
    HasDerivAt (fun r ↦ Real.sqrt (f r))
      (deriv f (x.1 1) / (2 * Real.sqrt (f (x.1 1)))) (x.1 1) :=
  ((hf x.1 x.2).differentiableAt (by simp)).hasDerivAt.sqrt (hU x.1 x.2).2.2.ne'

private lemma mvfderiv_tetradCoeffA (x : U) (v : TangentSpace 𝓘(ℝ, E₄) x) :
    mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦ tetradCoeffA f y.1) x v =
      ts4Equiv x v 1 * ((deriv f (x.1 1) / (2 * Real.sqrt (f (x.1 1))) * x.1 1 -
        Real.sqrt (f (x.1 1))) / x.1 1 ^ 2) := by
  have hfd := ((hasDerivAt_sqrt_f U f hU hf).div (hasDerivAt_id (x.1 1))
    (hU x.1 x.2).1.ne').comp_hasFDerivAt x.1 (proj4 1).hasFDerivAt
  rw [show (fun y : U ↦ tetradCoeffA f y.1) =
    (fun y : U ↦ (((fun r ↦ Real.sqrt (f r)) / id) ∘ proj4 1) y.1) from rfl,
    mvfderiv_openChartScalar hfd.differentiableAt v]
  refine (DFunLike.congr_fun hfd.fderiv (ts4Equiv x v)).trans ?_
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, mul_one,
    mul_comm (ts4Equiv x v 1)]; rfl

private lemma hasFDerivAt_tetradVec_one (x : U) :
    HasFDerivAt (tetradVec f 1)
      (((deriv f (x.1 1) / (2 * Real.sqrt (f (x.1 1)))) • proj4 1).smulRight (basis4 1)) x.1 := by
  rw [show tetradVec f 1 = fun z ↦ Real.sqrt (f (z 1)) • basis4 1 from funext (tetradVec_one f)]
  exact ((hasDerivAt_sqrt_f U f hU hf).comp_hasFDerivAt x.1
    (proj4 1).hasFDerivAt).smul_const (basis4 1)

private lemma differentiableAt_tetradVec (x : U) (i : Fin 4) :
    DifferentiableAt ℝ (tetradVec f i) x.1 := by
  match i with
  | 0 => rw [show tetradVec f 0 = fun _ ↦ basis4 0 from funext (tetradVec_zero f)]
         exact differentiableAt_const _
  | 1 => exact (hasFDerivAt_tetradVec_one U f hU hf x).differentiableAt
  | 2 => exact (hasFDerivAt_tetradVec_two U f hU x).differentiableAt
  | 3 => exact (hasFDerivAt_tetradVec_three U f hU x).differentiableAt

private lemma ts4Equiv_mlieBracket_tetradFrame (x : U) (i j : Fin 4) :
    ts4Equiv x (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f j) x) =
      fderiv ℝ (tetradVec f j) x.1 (tetradVec f i x.1) -
        fderiv ℝ (tetradVec f i) x.1 (tetradVec f j x.1) := by
  have hD (k : Fin 4) := (contMDiff_tetradFrame U f hU hf k).mdifferentiable (by simp) x
  have hV (k : Fin 4) :
      (fun y : U ↦ (tetradFrame U f k y : E₄)) = fun y : U ↦ tetradVec f k y.1 :=
    funext fun y ↦ tetradFrame_apply U f k y
  rw [show ts4Equiv x _ = (_ : E₄) from rfl, mlieBracket_openChart_eq (hD i) (hD j), hV, hV,
    mvfderiv_openChartScalar (differentiableAt_tetradVec U f hU hf x j),
    mvfderiv_openChartScalar (differentiableAt_tetradVec U f hU hf x i),
    tetradFrame_apply, tetradFrame_apply]; rfl

private lemma mlieBracket_tetradFrame_of_eq (x : U) {i j k : Fin 4} {c : ℝ}
    (hc : fderiv ℝ (tetradVec f j) x.1 (tetradVec f i x.1) -
      fderiv ℝ (tetradVec f i) x.1 (tetradVec f j x.1) = c • tetradVec f k x.1) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f j) x =
      c • tetradFrame U f k x :=
  (ts4Equiv x).injective <| by
    rw [map_smul, ts4Equiv_tetradFrame, ts4Equiv_mlieBracket_tetradFrame U f hU hf, hc]

theorem mlieBracket_tetradFrame_zero_left (x : U) (j : Fin 4) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 0) (tetradFrame U f j) x = 0 := by
  apply (ts4Equiv x).injective
  rw [map_zero, ts4Equiv_mlieBracket_tetradFrame U f hU hf, fderiv_tetradVec_zero, sub_zero]
  match j with
  | 0 => exact fderiv_tetradVec_zero f x.1 _
  | 1 => rw [(hasFDerivAt_tetradVec_one U f hU hf x).fderiv]; simp
  | 2 => rw [(hasFDerivAt_tetradVec_two U f hU x).fderiv]; simp
  | 3 => rw [(hasFDerivAt_tetradVec_three U f hU x).fderiv]; simp

theorem mlieBracket_tetradFrame_zero_right (x : U) (i : Fin 4) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f 0) x = 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_tetradFrame_zero_left U f hU hf x i, neg_zero]

theorem mlieBracket_tetradFrame_one_two (x : U) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 1) (tetradFrame U f 2) x =
      -(Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 2 x := by
  refine mlieBracket_tetradFrame_of_eq U f hU hf x ?_
  rw [(hasFDerivAt_tetradVec_one U f hU hf x).fderiv, (hasFDerivAt_tetradVec_two U f hU x).fderiv]
  simp only [tetradVec_one, tetradVec_two, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, PiLp.smul_apply, basis4_apply, Fin.reduceEq, ↓reduceIte, mul_zero,
    mul_one, smul_eq_mul, zero_smul, sub_zero, smul_smul]
  congr 1; ring

theorem mlieBracket_tetradFrame_two_one (x : U) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 2) (tetradFrame U f 1) x =
      (Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 2 x := by
  rw [mlieBracket_swap_apply, mlieBracket_tetradFrame_one_two U f hU hf x, neg_smul, neg_neg]

theorem mlieBracket_tetradFrame_one_three (x : U) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 1) (tetradFrame U f 3) x =
      -(Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 3 x := by
  refine mlieBracket_tetradFrame_of_eq U f hU hf x ?_
  rw [(hasFDerivAt_tetradVec_one U f hU hf x).fderiv,
    (hasFDerivAt_tetradVec_three U f hU x).fderiv]
  simp only [tetradVec_one, tetradVec_three, ContinuousLinearMap.smulRight_apply, sub_apply,
    smul_apply, EuclideanSpace.coe_proj, PiLp.smul_apply, basis4_apply, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one, smul_eq_mul, sub_zero, zero_smul, smul_smul]
  congr 1; ring

theorem mlieBracket_tetradFrame_three_one (x : U) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 3) (tetradFrame U f 1) x =
      (Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 3 x := by
  rw [mlieBracket_swap_apply, mlieBracket_tetradFrame_one_three U f hU hf x, neg_smul, neg_neg]

theorem mlieBracket_tetradFrame_two_three (x : U) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 2) (tetradFrame U f 3) x =
      -(Real.cos (x.1 2) / (x.1 1 * Real.sin (x.1 2))) • tetradFrame U f 3 x := by
  refine mlieBracket_tetradFrame_of_eq U f hU hf x ?_
  rw [(hasFDerivAt_tetradVec_three U f hU x).fderiv, (hasFDerivAt_tetradVec_two U f hU x).fderiv]
  simp only [tetradVec_two, tetradVec_three, ContinuousLinearMap.smulRight_apply, sub_apply,
    smul_apply, EuclideanSpace.coe_proj, PiLp.smul_apply, basis4_apply, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one, smul_eq_mul, zero_sub, zero_smul, sub_zero, smul_smul]
  congr 1; ring

theorem mlieBracket_tetradFrame_three_two (x : U) :
    mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 3) (tetradFrame U f 2) x =
      (Real.cos (x.1 2) / (x.1 1 * Real.sin (x.1 2))) • tetradFrame U f 3 x := by
  rw [mlieBracket_swap_apply, mlieBracket_tetradFrame_two_three U f hU hf x, neg_smul, neg_neg]

/-! ### 2. Frame Expansion and Levi-Civita Connection -/

theorem eq_tetradFrame_expansion (x : U) (v : TangentSpace 𝓘(ℝ, E₄) x) :
    v = ∑ k : Fin 4,
      (tetradEps k * staticSphericalMetric U f hU hf x v (tetradFrame U f k x)) •
        tetradFrame U f k x := by
  let b := tetradBasis U f hU x
  have hv : v = ∑ j : Fin 4, b.repr v j • tetradFrame U f j x := by
    conv_lhs => rw [← b.sum_repr v]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tetradBasis_apply]
  conv_lhs => rw [hv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : staticSphericalMetric U f hU hf x v (tetradFrame U f k x) =
      b.repr v k * tetradEps k := by
    conv_lhs => rw [hv]
    simp [-tetradFrame_apply, staticSphericalMetric_tetradFrame U f hU hf x]
  rw [hcomp, show tetradEps k * (b.repr v k * tetradEps k) =
    b.repr v k * tetradEps k ^ 2 by ring, tetradEps_sq k, mul_one]

theorem two_apply_leviCivita_tetradFrame (x : U) (i j k : Fin 4) :
    2 * staticSphericalMetric U f hU hf x
        ((staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f j) x
          (tetradFrame U f i x)) (tetradFrame U f k x) =
      staticSphericalMetric U f hU hf x
          (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f j) x) (tetradFrame U f k x) -
        staticSphericalMetric U f hU hf x
          (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f k) x) (tetradFrame U f j x) -
        staticSphericalMetric U f hU hf x
          (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f j) (tetradFrame U f k) x)
          (tetradFrame U f i x) := by
  have h2 := (staticSphericalMetric U f hU hf).isLeviCivitaConnection_leviCivitaConnection
    |>.two_apply_eq_koszul ((contMDiff_tetradFrame U f hU hf i).mdifferentiable (by simp) x)
    ((contMDiff_tetradFrame U f hU hf j).mdifferentiable (by simp) x)
    ((contMDiff_tetradFrame U f hU hf k).mdifferentiable (by simp) x)
  have hc (a b : Fin 4) :
      (fun y ↦ staticSphericalMetric U f hU hf y (tetradFrame U f a y) (tetradFrame U f b y)) =
        fun _ ↦ if a = b then tetradEps a else 0 :=
    funext fun y ↦ staticSphericalMetric_tetradFrame U f hU hf y a b
  rw [(staticSphericalMetric U f hU hf).koszul_apply, hc, hc, hc] at h2
  simpa only [mvfderiv_const, zero_apply, add_zero, sub_zero, zero_add] using h2

private lemma leviCivita_tetradFrame_eq_sum (x : U) (i j : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f j) x
        (tetradFrame U f i x) =
      ∑ k : Fin 4, (tetradEps k *
        (staticSphericalMetric U f hU hf x
            (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f j) x)
            (tetradFrame U f k x) -
          staticSphericalMetric U f hU hf x
            (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f k) x)
            (tetradFrame U f j x) -
          staticSphericalMetric U f hU hf x
            (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f j) (tetradFrame U f k) x)
            (tetradFrame U f i x)) / 2) • tetradFrame U f k x := by
  conv_lhs => rw [eq_tetradFrame_expansion U f hU hf x
    ((staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f j) x
      (tetradFrame U f i x))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  linear_combination (tetradEps k / 2) * two_apply_leviCivita_tetradFrame U f hU hf x i j k

private lemma g_mlieBracket_tetradFrame (x : U) (a b c : Fin 4) :
    staticSphericalMetric U f hU hf x
        (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f a) (tetradFrame U f b) x) (tetradFrame U f c x) =
      if a = 1 ∧ b = 2 ∧ c = 2 then tetradCoeffA f x.1
      else if a = 2 ∧ b = 1 ∧ c = 2 then -tetradCoeffA f x.1
      else if a = 1 ∧ b = 3 ∧ c = 3 then tetradCoeffA f x.1
      else if a = 3 ∧ b = 1 ∧ c = 3 then -tetradCoeffA f x.1
      else if a = 2 ∧ b = 3 ∧ c = 3 then tetradCoeffC x.1
      else if a = 3 ∧ b = 2 ∧ c = 3 then -tetradCoeffC x.1 else 0 := by
  have hz {v : TangentSpace 𝓘(ℝ, E₄) x} (h : v = 0) :
      staticSphericalMetric U f hU hf x v (tetradFrame U f c x) = 0 := by
    rw [h, map_zero, zero_apply]
  have hs (r : ℝ) (m : Fin 4) :
      staticSphericalMetric U f hU hf x (r • tetradFrame U f m x) (tetradFrame U f c x) =
        r * if m = c then tetradEps m else 0 := by
    rw [map_smul, smul_apply, smul_eq_mul, staticSphericalMetric_tetradFrame]
  match a, b with
  | 0, j => exact hz (mlieBracket_tetradFrame_zero_left U f hU hf x j)
  | 1, 0 | 2, 0 | 3, 0 => exact hz (mlieBracket_tetradFrame_zero_right U f hU hf x _)
  | 1, 1 | 2, 2 | 3, 3 => exact hz (congrFun mlieBracket_self x)
  | 1, 2 =>
    rw [mlieBracket_tetradFrame_one_two U f hU hf x, hs]; fin_cases c <;> simp [tetradCoeffA]
  | 2, 1 =>
    rw [mlieBracket_tetradFrame_two_one U f hU hf x, hs]; fin_cases c <;> simp [tetradCoeffA]
  | 1, 3 =>
    rw [mlieBracket_tetradFrame_one_three U f hU hf x, hs]; fin_cases c <;> simp [tetradCoeffA]
  | 3, 1 =>
    rw [mlieBracket_tetradFrame_three_one U f hU hf x, hs]; fin_cases c <;> simp [tetradCoeffA]
  | 2, 3 =>
    rw [mlieBracket_tetradFrame_two_three U f hU hf x, hs]; fin_cases c <;> simp [tetradCoeffC]
  | 3, 2 =>
    rw [mlieBracket_tetradFrame_three_two U f hU hf x, hs]; fin_cases c <;> simp [tetradCoeffC]

private lemma leviCivita_tetradFrame_of_torsion (x : U) (i j : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f j) x
        (tetradFrame U f i x) =
      (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f i) x
          (tetradFrame U f j x) +
        mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f j) x := by
  have ht := (torsion_eq_zero_iff (staticSphericalMetric U f hU hf).leviCivitaConnection).1
    (staticSphericalMetric U f hU hf).isLeviCivitaConnection_leviCivitaConnection.torsion
    ((contMDiff_tetradFrame U f hU hf i).mdifferentiable (by simp) x)
    ((contMDiff_tetradFrame U f hU hf j).mdifferentiable (by simp) x)
  rw [← ht]; abel

theorem leviCivita_tetradFrame_zero_left (x : U) (j : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f j) x
      (tetradFrame U f 0 x) = 0 := by
  rw [leviCivita_tetradFrame_eq_sum]; simp_rw [g_mlieBracket_tetradFrame U f hU hf]
  simp [-tetradFrame_apply]

theorem leviCivita_tetradFrame_zero_right (x : U) (i : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 0) x
      (tetradFrame U f i x) = 0 := by
  rw [leviCivita_tetradFrame_of_torsion, leviCivita_tetradFrame_zero_left U f hU hf,
    mlieBracket_tetradFrame_zero_right U f hU hf, zero_add]

theorem leviCivita_tetradFrame_one_left (x : U) (j : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f j) x
      (tetradFrame U f 1 x) = 0 := by
  rw [leviCivita_tetradFrame_eq_sum]; simp_rw [g_mlieBracket_tetradFrame U f hU hf]
  match j with | 0 | 1 | 2 | 3 => simp [-tetradFrame_apply]

theorem leviCivita_tetradFrame_two_one (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 1) x
        (tetradFrame U f 2 x) = (Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 2 x := by
  rw [leviCivita_tetradFrame_of_torsion, leviCivita_tetradFrame_one_left U f hU hf,
    mlieBracket_tetradFrame_two_one U f hU hf, zero_add]

theorem leviCivita_tetradFrame_two_two (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 2) x
        (tetradFrame U f 2 x) = -(Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 1 x := by
  rw [leviCivita_tetradFrame_eq_sum]; simp_rw [g_mlieBracket_tetradFrame U f hU hf]
  rw [Fin.sum_univ_four]; simp [-tetradFrame_apply, tetradCoeffA]

theorem leviCivita_tetradFrame_two_three (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 3) x
      (tetradFrame U f 2 x) = 0 := by
  rw [leviCivita_tetradFrame_eq_sum]; simp_rw [g_mlieBracket_tetradFrame U f hU hf]
  simp [-tetradFrame_apply]

theorem leviCivita_tetradFrame_three_one (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 1) x
        (tetradFrame U f 3 x) = (Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 3 x := by
  rw [leviCivita_tetradFrame_of_torsion, leviCivita_tetradFrame_one_left U f hU hf,
    mlieBracket_tetradFrame_three_one U f hU hf, zero_add]

theorem leviCivita_tetradFrame_three_two (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 2) x
        (tetradFrame U f 3 x) =
      (Real.cos (x.1 2) / (x.1 1 * Real.sin (x.1 2))) • tetradFrame U f 3 x := by
  rw [leviCivita_tetradFrame_of_torsion, leviCivita_tetradFrame_two_three U f hU hf,
    mlieBracket_tetradFrame_three_two U f hU hf, zero_add]

theorem leviCivita_tetradFrame_three_three (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 3) x
        (tetradFrame U f 3 x) =
      -(Real.sqrt (f (x.1 1)) / x.1 1) • tetradFrame U f 1 x -
        (Real.cos (x.1 2) / (x.1 1 * Real.sin (x.1 2))) • tetradFrame U f 2 x := by
  rw [leviCivita_tetradFrame_eq_sum]; simp_rw [g_mlieBracket_tetradFrame U f hU hf]
  rw [Fin.sum_univ_four]; simp [-tetradFrame_apply, tetradCoeffA, tetradCoeffC, sub_eq_add_neg]

/-! ### 3. Curvature Tensor, Ricci Tensor, Scalar Curvature, and Einstein Tensor -/

private lemma leviCivita_smul_tetradFrame {α : U → ℝ} {x : U}
    (hα : MDifferentiableAt 𝓘(ℝ, E₄) 𝓘(ℝ) α x) (m : Fin 4) (v : TangentSpace 𝓘(ℝ, E₄) x) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection (α • tetradFrame U f m) x v =
      mvfderiv 𝓘(ℝ, E₄) α x v • tetradFrame U f m x +
        α x • (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f m) x v := by
  rw [(staticSphericalMetric U f hU hf).leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
    ((contMDiff_tetradFrame U f hU hf m).mdifferentiable (by simp) x) hα (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; rw [add_comm]

private lemma curvatureTensor_tetradFrame_apply (x : U) (i j k : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f i x) (tetradFrame U f j x) (tetradFrame U f k x) =
      (staticSphericalMetric U f hU hf).leviCivitaConnection
          (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
            (tetradFrame U f k) y (tetradFrame U f j y)) x (tetradFrame U f i x) -
        (staticSphericalMetric U f hU hf).leviCivitaConnection
          (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
            (tetradFrame U f k) y (tetradFrame U f i y)) x (tetradFrame U f j x) -
        (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f k) x
          (mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f i) (tetradFrame U f j) x) := by
  let cov := (staticSphericalMetric U f hU hf).leviCivitaConnection
  rw [cov.curvatureTensor_apply x (contMDiff_tetradFrame U f hU hf i)
    (contMDiff_tetradFrame U f hU hf j) (contMDiff_tetradFrame U f hU hf k),
    cov.curvatureOperator_apply]

private lemma leviCivita_cov_tetradFrame_zero (x : U) (j k : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection
      (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f k) y
        (tetradFrame U f j y)) x (tetradFrame U f 0 x) = 0 := by
  let cov := (staticSphericalMetric U f hU hf).leviCivitaConnection
  have hA := (contMDiff_tetradCoeffA U f hU hf).mdifferentiable (by simp) x
  have hC := (contMDiff_tetradCoeffC U f hU).mdifferentiable (by simp) x
  have hA0 : mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦ tetradCoeffA f y.1) x (tetradFrame U f 0 x) = 0 := by
    rw [mvfderiv_tetradCoeffA U f hU hf, ts4Equiv_tetradFrame]; simp
  have hC0 : mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦ tetradCoeffC y.1) x (tetradFrame U f 0 x) = 0 := by
    rw [mvfderiv_tetradCoeffC U f hU, ts4Equiv_tetradFrame]; simp
  have hz {V : Π y : U, TangentSpace 𝓘(ℝ, E₄) y} (hV : ∀ y, V y = 0) :
      cov V x (tetradFrame U f 0 x) = 0 := by
    rw [show V = 0 from funext hV, cov.zero, Pi.zero_apply, zero_apply]
  have hs {c : U → ℝ} (hc : MDifferentiableAt 𝓘(ℝ, E₄) 𝓘(ℝ) c x)
      (hc0 : mvfderiv 𝓘(ℝ, E₄) c x (tetradFrame U f 0 x) = 0) (m : Fin 4) :
      cov (c • tetradFrame U f m) x (tetradFrame U f 0 x) = 0 := by
    rw [leviCivita_smul_tetradFrame U f hU hf hc, hc0, leviCivita_tetradFrame_zero_left U f hU hf]
    simp only [zero_smul, smul_zero, add_zero]
  match j, k with
  | 0, k' => exact hz fun y ↦ leviCivita_tetradFrame_zero_left U f hU hf y k'
  | 1, k' => exact hz fun y ↦ leviCivita_tetradFrame_one_left U f hU hf y k'
  | 2, 0 => exact hz fun y ↦ leviCivita_tetradFrame_zero_right U f hU hf y 2
  | 2, 1 =>
    rw [show (fun y ↦ cov (tetradFrame U f 1) y (tetradFrame U f 2 y)) =
      (fun y : U ↦ tetradCoeffA f y.1) • tetradFrame U f 2 from
      funext fun y ↦ leviCivita_tetradFrame_two_one U f hU hf y]
    exact hs hA hA0 2
  | 2, 2 =>
    rw [show (fun y ↦ cov (tetradFrame U f 2) y (tetradFrame U f 2 y)) =
      (-fun y : U ↦ tetradCoeffA f y.1) • tetradFrame U f 1 from
      funext fun y ↦ leviCivita_tetradFrame_two_two U f hU hf y]
    exact hs hA.neg (by rw [mvfderiv_neg, neg_apply, hA0, neg_zero]) 1
  | 2, 3 => exact hz fun y ↦ leviCivita_tetradFrame_two_three U f hU hf y
  | 3, 0 => exact hz fun y ↦ leviCivita_tetradFrame_zero_right U f hU hf y 3
  | 3, 1 =>
    rw [show (fun y ↦ cov (tetradFrame U f 1) y (tetradFrame U f 3 y)) =
      (fun y : U ↦ tetradCoeffA f y.1) • tetradFrame U f 3 from
      funext fun y ↦ leviCivita_tetradFrame_three_one U f hU hf y]
    exact hs hA hA0 3
  | 3, 2 =>
    rw [show (fun y ↦ cov (tetradFrame U f 2) y (tetradFrame U f 3 y)) =
      (fun y : U ↦ tetradCoeffC y.1) • tetradFrame U f 3 from
      funext fun y ↦ leviCivita_tetradFrame_three_two U f hU hf y]
    exact hs hC hC0 3
  | 3, 3 =>
    have hd1 :=
      hA.neg.smul_section ((contMDiff_tetradFrame U f hU hf 1).mdifferentiable (by simp) x)
    have hd2 := hC.smul_section ((contMDiff_tetradFrame U f hU hf 2).mdifferentiable (by simp) x)
    rw [show (fun y ↦ cov (tetradFrame U f 3) y (tetradFrame U f 3 y)) =
        ((-fun y : U ↦ tetradCoeffA f y.1) • tetradFrame U f 1) -
          ((fun y : U ↦ tetradCoeffC y.1) • tetradFrame U f 2) from
        funext fun y ↦ leviCivita_tetradFrame_three_three U f hU hf y,
      cov.isCovariantDerivativeOnUniv.sub hd1 hd2, sub_apply,
      hs hA.neg (by rw [mvfderiv_neg, neg_apply, hA0, neg_zero]) 1, hs hC hC0 2, sub_self]

theorem curvatureTensor_tetradFrame_zero_first (x : U) (j k : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f 0 x) (tetradFrame U f j x) (tetradFrame U f k x) = 0 := by
  rw [curvatureTensor_tetradFrame_apply, leviCivita_cov_tetradFrame_zero U f hU hf x j k,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f k) y (tetradFrame U f 0 y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_zero_left U f hU hf y k,
    mlieBracket_tetradFrame_zero_left U f hU hf x j, CovariantDerivative.zero, Pi.zero_apply,
    zero_apply, map_zero, sub_self, zero_sub, neg_zero]

theorem curvatureTensor_tetradFrame_zero_second (x : U) (i k : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f i x) (tetradFrame U f 0 x) (tetradFrame U f k x) = 0 := by
  rw [(staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor_antisymm,
    LinearMap.neg_apply, curvatureTensor_tetradFrame_zero_first U f hU hf x i k, neg_zero]

theorem curvatureTensor_tetradFrame_zero_third (x : U) (i j : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f i x) (tetradFrame U f j x) (tetradFrame U f 0 x) = 0 := by
  have hz (v : TangentSpace 𝓘(ℝ, E₄) x) :
      (staticSphericalMetric U f hU hf).leviCivitaConnection (tetradFrame U f 0) x v = 0 := by
    conv_lhs => rw [eq_tetradFrame_expansion U f hU hf x v]
    simp only [map_sum, map_smul, leviCivita_tetradFrame_zero_right U f hU hf x, smul_zero,
      Finset.sum_const_zero]
  rw [curvatureTensor_tetradFrame_apply,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 0) y (tetradFrame U f j y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_zero_right U f hU hf y j,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 0) y (tetradFrame U f i y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_zero_right U f hU hf y i, hz,
    CovariantDerivative.zero, Pi.zero_apply, zero_apply, zero_apply, sub_self, sub_zero]

private lemma g_curvatureTensor_self_right (x : U) (u v w : TangentSpace 𝓘(ℝ, E₄) x) :
    staticSphericalMetric U f hU hf x
      ((staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x u v w) w = 0 := by
  have h1 := (staticSphericalMetric U f hU hf).isLeviCivitaConnection_leviCivitaConnection
    |>.apply_curvatureTensor_eq_neg x u v w w
  rw [(staticSphericalMetric U f hU hf).apply_comm x w] at h1; linarith

private lemma curvatureTensor_tetradFrame_one_ang_one (x : U) (j : Fin 4)
    (hj_cov : ∀ y, (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 1) y (tetradFrame U f j y) = tetradCoeffA f y.1 • tetradFrame U f j y)
    (hj_br : mlieBracket 𝓘(ℝ, E₄) (tetradFrame U f 1) (tetradFrame U f j) x =
      -(tetradCoeffA f x.1) • tetradFrame U f j x) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 1 x) (tetradFrame U f j x) (tetradFrame U f 1 x) =
      (deriv f (x.1 1) / (2 * x.1 1)) • tetradFrame U f j x := by
  obtain ⟨hr, _, hfpos⟩ := hU x.1 x.2
  have hA := (contMDiff_tetradCoeffA U f hU hf).mdifferentiable (by simp) x
  rw [curvatureTensor_tetradFrame_apply,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 1) y (tetradFrame U f j y)) =
      (fun y : U ↦ tetradCoeffA f y.1) • tetradFrame U f j from funext hj_cov,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 1) y (tetradFrame U f 1 y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_one_left U f hU hf y 1,
    leviCivita_smul_tetradFrame U f hU hf hA, mvfderiv_tetradCoeffA U f hU hf,
    leviCivita_tetradFrame_one_left U f hU hf x j, hj_br, map_smul, hj_cov x,
    CovariantDerivative.zero, Pi.zero_apply, zero_apply]
  simp only [ts4Equiv_tetradFrame, tetradVec_one, PiLp.smul_apply, basis4_apply, ↓reduceIte,
    mul_one, smul_zero, add_zero, sub_zero, smul_eq_mul, smul_smul, tetradCoeffA]
  rw [sub_eq_add_neg, ← neg_smul, ← add_smul]
  congr 1; field_simp [hr.ne', (Real.sqrt_pos.mpr hfpos).ne']; rw [Real.sq_sqrt hfpos.le]; ring

private lemma curvatureTensor_tetradFrame_diag_of_opp (x : U) {a b : Fin 4}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) {c : ℝ}
    (h1 : (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f a x) (tetradFrame U f b x) (tetradFrame U f a x) = c • tetradFrame U f b x)
    (hother : ∀ k : Fin 4, k ≠ a → k ≠ b →
      (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f a x) (tetradFrame U f b x) (tetradFrame U f k x) = 0) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f a x) (tetradFrame U f b x) (tetradFrame U f b x) =
      (-c) • tetradFrame U f a x := by
  let g := staticSphericalMetric U f hU hf
  have heps (k : Fin 4) (hk : k ≠ 0) : tetradEps k = -1 := by fin_cases k <;> simp_all
  conv_lhs => rw [eq_tetradFrame_expansion U f hU hf x (g.leviCivitaConnection.curvatureTensor x
    (tetradFrame U f a x) (tetradFrame U f b x) (tetradFrame U f b x))]
  rw [Finset.sum_eq_single a]
  · rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x
      (tetradFrame U f a x) (tetradFrame U f b x) (tetradFrame U f b x) (tetradFrame U f a x),
      g.apply_comm x (tetradFrame U f b x), h1, map_smul, smul_apply, smul_eq_mul,
      staticSphericalMetric_tetradFrame, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      heps a ha0, heps b hb0]; congr 1; ring
  · intro k _ hka; by_cases hkb : k = b
    · subst hkb; rw [g_curvatureTensor_self_right, mul_zero, zero_smul]
    · rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x
        (tetradFrame U f a x) (tetradFrame U f b x) (tetradFrame U f b x) (tetradFrame U f k x),
        g.apply_comm x (tetradFrame U f b x), hother k hka hkb, map_zero, zero_apply, neg_zero,
        mul_zero, zero_smul]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

theorem curvatureTensor_tetradFrame_one_two_one (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 1 x) (tetradFrame U f 2 x) (tetradFrame U f 1 x) =
      (deriv f (x.1 1) / (2 * x.1 1)) • tetradFrame U f 2 x :=
  curvatureTensor_tetradFrame_one_ang_one U f hU hf x 2
    (fun y ↦ leviCivita_tetradFrame_two_one U f hU hf y)
    (mlieBracket_tetradFrame_one_two U f hU hf x)

theorem curvatureTensor_tetradFrame_one_two_three (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f 1 x) (tetradFrame U f 2 x) (tetradFrame U f 3 x) = 0 := by
  rw [curvatureTensor_tetradFrame_apply,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 3) y (tetradFrame U f 2 y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_two_three U f hU hf y,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 3) y (tetradFrame U f 1 y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_one_left U f hU hf y 3,
    mlieBracket_tetradFrame_one_two U f hU hf x, map_smul, leviCivita_tetradFrame_two_three,
    CovariantDerivative.zero, Pi.zero_apply, zero_apply, zero_apply, smul_zero, sub_self, sub_zero]

theorem curvatureTensor_tetradFrame_one_two_two (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 1 x) (tetradFrame U f 2 x) (tetradFrame U f 2 x) =
      -(deriv f (x.1 1) / (2 * x.1 1)) • tetradFrame U f 1 x :=
  curvatureTensor_tetradFrame_diag_of_opp U f hU hf x (by decide) (by decide)
    (curvatureTensor_tetradFrame_one_two_one U f hU hf x) fun k hk1 hk2 ↦ by
      fin_cases k
      · exact curvatureTensor_tetradFrame_zero_third U f hU hf x _ _
      · exact absurd rfl hk1
      · exact absurd rfl hk2
      · exact curvatureTensor_tetradFrame_one_two_three U f hU hf x

theorem curvatureTensor_tetradFrame_one_three_one (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 1 x) (tetradFrame U f 3 x) (tetradFrame U f 1 x) =
      (deriv f (x.1 1) / (2 * x.1 1)) • tetradFrame U f 3 x :=
  curvatureTensor_tetradFrame_one_ang_one U f hU hf x 3
    (fun y ↦ leviCivita_tetradFrame_three_one U f hU hf y)
    (mlieBracket_tetradFrame_one_three U f hU hf x)

theorem curvatureTensor_tetradFrame_one_three_two (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f 1 x) (tetradFrame U f 3 x) (tetradFrame U f 2 x) = 0 := by
  have hC := (contMDiff_tetradCoeffC U f hU).mdifferentiable (by simp) x
  rw [curvatureTensor_tetradFrame_apply,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 2) y (tetradFrame U f 3 y)) =
      (fun y : U ↦ tetradCoeffC y.1) • tetradFrame U f 3 from
      funext fun y ↦ leviCivita_tetradFrame_three_two U f hU hf y,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 2) y (tetradFrame U f 1 y)) = 0 from
      funext fun y ↦ leviCivita_tetradFrame_one_left U f hU hf y 2,
    leviCivita_smul_tetradFrame U f hU hf hC, mvfderiv_tetradCoeffC U f hU,
    leviCivita_tetradFrame_one_left U f hU hf x 3, mlieBracket_tetradFrame_one_three U f hU hf x,
    map_smul, leviCivita_tetradFrame_three_two U f hU hf x,
    CovariantDerivative.zero, Pi.zero_apply, zero_apply]
  simp only [ts4Equiv_tetradFrame, tetradVec_one, PiLp.smul_apply, basis4_apply, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, smul_zero, add_zero, sub_zero, smul_eq_mul, zero_div,
    smul_smul]
  rw [sub_eq_add_neg, ← neg_smul, ← add_smul, ← zero_smul ℝ (tetradFrame U f 3 x)]
  congr 1; ring

theorem curvatureTensor_tetradFrame_one_three_three (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 1 x) (tetradFrame U f 3 x) (tetradFrame U f 3 x) =
      -(deriv f (x.1 1) / (2 * x.1 1)) • tetradFrame U f 1 x :=
  curvatureTensor_tetradFrame_diag_of_opp U f hU hf x (by decide) (by decide)
    (curvatureTensor_tetradFrame_one_three_one U f hU hf x) fun k hk1 hk3 ↦ by
      fin_cases k
      · exact curvatureTensor_tetradFrame_zero_third U f hU hf x _ _
      · exact absurd rfl hk1
      · exact curvatureTensor_tetradFrame_one_three_two U f hU hf x
      · exact absurd rfl hk3

theorem curvatureTensor_tetradFrame_two_three_one (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
      (tetradFrame U f 2 x) (tetradFrame U f 3 x) (tetradFrame U f 1 x) = 0 := by
  have hcyc := (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor_cyclic_eq_zero
    (staticSphericalMetric U f hU hf).isLeviCivitaConnection_leviCivitaConnection.torsion
    x (tetradFrame U f 1 x) (tetradFrame U f 2 x) (tetradFrame U f 3 x)
  rwa [curvatureTensor_tetradFrame_one_two_three U f hU hf x, zero_add,
    CovariantDerivative.curvatureTensor_antisymm _ x (tetradFrame U f 3 x) (tetradFrame U f 1 x),
    LinearMap.neg_apply, curvatureTensor_tetradFrame_one_three_two U f hU hf x,
    neg_zero, add_zero] at hcyc

theorem curvatureTensor_tetradFrame_two_three_two (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 2 x) (tetradFrame U f 3 x) (tetradFrame U f 2 x) =
      ((f (x.1 1) - 1) / x.1 1 ^ 2) • tetradFrame U f 3 x := by
  obtain ⟨hr, hth, hfpos⟩ := hU x.1 x.2; have hsin := (Real.sin_pos_of_mem_Ioo hth).ne'
  have hA := (contMDiff_tetradCoeffA U f hU hf).mdifferentiable (by simp) x
  have hC := (contMDiff_tetradCoeffC U f hU).mdifferentiable (by simp) x
  rw [curvatureTensor_tetradFrame_apply,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 2) y (tetradFrame U f 3 y)) =
      (fun y : U ↦ tetradCoeffC y.1) • tetradFrame U f 3 from
      funext fun y ↦ leviCivita_tetradFrame_three_two U f hU hf y,
    show (fun y ↦ (staticSphericalMetric U f hU hf).leviCivitaConnection
      (tetradFrame U f 2) y (tetradFrame U f 2 y)) =
      (-fun y : U ↦ tetradCoeffA f y.1) • tetradFrame U f 1 from
      funext fun y ↦ leviCivita_tetradFrame_two_two U f hU hf y,
    leviCivita_smul_tetradFrame U f hU hf hC, leviCivita_smul_tetradFrame U f hU hf hA.neg,
    mvfderiv_neg, neg_apply, mvfderiv_tetradCoeffC U f hU, mvfderiv_tetradCoeffA U f hU hf,
    leviCivita_tetradFrame_two_three U f hU hf x, leviCivita_tetradFrame_three_one U f hU hf x,
    mlieBracket_tetradFrame_two_three U f hU hf x, map_smul,
    leviCivita_tetradFrame_three_two U f hU hf x]
  simp only [Pi.neg_apply, ts4Equiv_tetradFrame, tetradVec_two, tetradVec_three, PiLp.smul_apply,
    basis4_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, smul_eq_mul, zero_mul, neg_zero,
    zero_add, zero_smul, smul_zero, add_zero, smul_smul, tetradCoeffA]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
  congr 1; field_simp [hr.ne', hsin]; rw [Real.sq_sqrt hfpos.le]
  linear_combination Real.sin_sq_add_cos_sq (x.1 2)

theorem curvatureTensor_tetradFrame_two_three_three (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f 2 x) (tetradFrame U f 3 x) (tetradFrame U f 3 x) =
      ((1 - f (x.1 1)) / x.1 1 ^ 2) • tetradFrame U f 2 x := by
  have h := curvatureTensor_tetradFrame_diag_of_opp U f hU hf x (by decide) (by decide)
    (curvatureTensor_tetradFrame_two_three_two U f hU hf x) fun k hk2 hk3 ↦ by
      fin_cases k
      · exact curvatureTensor_tetradFrame_zero_third U f hU hf x _ _
      · exact curvatureTensor_tetradFrame_two_three_one U f hU hf x
      · exact absurd rfl hk2
      · exact absurd rfl hk3
  rw [h]; congr 1; ring

private lemma g_curvatureTensor_tetradFrame_zero (x : U) {a b : Fin 4} (hab : a ≠ b) (i : Fin 4) :
    staticSphericalMetric U f hU hf x
      ((staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
        (tetradFrame U f i x) (tetradFrame U f a x) (tetradFrame U f b x))
      (tetradFrame U f i x) = 0 := by
  let cov := (staticSphericalMetric U f hU hf).leviCivitaConnection
  by_cases hia : i = a
  · subst hia; rw [cov.curvatureTensor_self, LinearMap.zero_apply, map_zero, zero_apply]
  by_cases hib : i = b
  · subst hib; exact g_curvatureTensor_self_right U f hU hf x _ _ _
  have hz : cov.curvatureTensor x (tetradFrame U f i x) (tetradFrame U f a x)
      (tetradFrame U f b x) = 0 := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> dsimp only <;>
      first
      | exact absurd rfl hia | exact absurd rfl hib | exact absurd rfl hab
      | exact curvatureTensor_tetradFrame_zero_first U f hU hf x _ _
      | exact curvatureTensor_tetradFrame_zero_second U f hU hf x _ _
      | exact curvatureTensor_tetradFrame_zero_third U f hU hf x _ _
      | exact curvatureTensor_tetradFrame_one_two_three U f hU hf x
      | exact curvatureTensor_tetradFrame_one_three_two U f hU hf x
      | exact curvatureTensor_tetradFrame_two_three_one U f hU hf x
      | (rw [cov.curvatureTensor_antisymm, LinearMap.neg_apply]; first
         | erw [curvatureTensor_tetradFrame_one_two_three, neg_zero]
         | erw [curvatureTensor_tetradFrame_one_three_two, neg_zero]
         | erw [curvatureTensor_tetradFrame_two_three_one, neg_zero])
  rw [hz, map_zero, zero_apply]

private lemma ricciTensor_tetradFrame_eq_sum (x : U) (a b : Fin 4) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.ricciTensor x
        (tetradFrame U f a x) (tetradFrame U f b x) =
      ∑ i : Fin 4, tetradEps i *
        staticSphericalMetric U f hU hf x
          ((staticSphericalMetric U f hU hf).leviCivitaConnection.curvatureTensor x
            (tetradFrame U f i x) (tetradFrame U f a x) (tetradFrame U f b x))
          (tetradFrame U f i x) := by
  rw [(staticSphericalMetric U f hU hf).ricciTensor_eq_sum_pseudoOrthonormal
    (staticSphericalMetric U f hU hf).leviCivitaConnection x (tetradBasis U f hU x)
    tetradEps tetradEps_sq fun i j ↦ by
      simpa only [tetradBasis_apply] using staticSphericalMetric_tetradFrame U f hU hf x i j]
  simp_rw [tetradBasis_apply]

theorem ricciTensor_tetradFrame_zero_zero (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.ricciTensor x
      (tetradFrame U f 0 x) (tetradFrame U f 0 x) = 0 := by
  rw [ricciTensor_tetradFrame_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [curvatureTensor_tetradFrame_zero_second U f hU hf, map_zero, zero_apply, mul_zero]

theorem ricciTensor_tetradFrame_one_one (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.ricciTensor x
        (tetradFrame U f 1 x) (tetradFrame U f 1 x) = -deriv f (x.1 1) / x.1 1 := by
  rw [ricciTensor_tetradFrame_eq_sum, Fin.sum_univ_four,
    curvatureTensor_tetradFrame_zero_first U f hU hf, CovariantDerivative.curvatureTensor_self,
    CovariantDerivative.curvatureTensor_antisymm _ x (tetradFrame U f 2 x),
    CovariantDerivative.curvatureTensor_antisymm _ x (tetradFrame U f 3 x)]
  simp [-tetradFrame_apply, -staticSphericalMetric_apply,
    curvatureTensor_tetradFrame_one_two_one U f hU hf,
    curvatureTensor_tetradFrame_one_three_one U f hU hf, staticSphericalMetric_tetradFrame]; ring

theorem ricciTensor_tetradFrame_two_two (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.ricciTensor x
        (tetradFrame U f 2 x) (tetradFrame U f 2 x) =
      -deriv f (x.1 1) / (2 * x.1 1) + (1 - f (x.1 1)) / x.1 1 ^ 2 := by
  rw [ricciTensor_tetradFrame_eq_sum, Fin.sum_univ_four,
    curvatureTensor_tetradFrame_zero_first U f hU hf, CovariantDerivative.curvatureTensor_self,
    CovariantDerivative.curvatureTensor_antisymm _ x (tetradFrame U f 3 x)]
  simp [-tetradFrame_apply, -staticSphericalMetric_apply,
    curvatureTensor_tetradFrame_one_two_two U f hU hf,
    curvatureTensor_tetradFrame_two_three_two U f hU hf, staticSphericalMetric_tetradFrame]; ring

theorem ricciTensor_tetradFrame_three_three (x : U) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.ricciTensor x
        (tetradFrame U f 3 x) (tetradFrame U f 3 x) =
      -deriv f (x.1 1) / (2 * x.1 1) + (1 - f (x.1 1)) / x.1 1 ^ 2 := by
  rw [ricciTensor_tetradFrame_eq_sum, Fin.sum_univ_four,
    curvatureTensor_tetradFrame_zero_first U f hU hf, CovariantDerivative.curvatureTensor_self]
  simp [-tetradFrame_apply, -staticSphericalMetric_apply,
    curvatureTensor_tetradFrame_one_three_three U f hU hf,
    curvatureTensor_tetradFrame_two_three_three U f hU hf, staticSphericalMetric_tetradFrame]; ring

theorem ricciTensor_tetradFrame_of_ne (x : U) {i j : Fin 4} (hij : i ≠ j) :
    (staticSphericalMetric U f hU hf).leviCivitaConnection.ricciTensor x
      (tetradFrame U f i x) (tetradFrame U f j x) = 0 := by
  rw [ricciTensor_tetradFrame_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [g_curvatureTensor_tetradFrame_zero U f hU hf x hij k, mul_zero]

theorem staticSphericalMetric_scalarCurvature (x : U) :
    (staticSphericalMetric U f hU hf).scalarCurvature
        (staticSphericalMetric U f hU hf).leviCivitaConnection x =
      2 * (x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1) / x.1 1 ^ 2 := by
  rw [(staticSphericalMetric U f hU hf).scalarCurvature_eq_sum_pseudoOrthonormal
    (staticSphericalMetric U f hU hf).leviCivitaConnection x (tetradBasis U f hU x)
    tetradEps tetradEps_sq fun i j ↦ by
      simpa only [tetradBasis_apply] using staticSphericalMetric_tetradFrame U f hU hf x i j]
  simp only [Fin.sum_univ_four, tetradBasis_apply, tetradEps_zero, tetradEps_one, tetradEps_two,
    tetradEps_three, ricciTensor_tetradFrame_zero_zero, ricciTensor_tetradFrame_one_one,
    ricciTensor_tetradFrame_two_two, ricciTensor_tetradFrame_three_three]
  field_simp [(hU x.1 x.2).1.ne']; ring

end Tetrad

section EinsteinDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Einstein bilinear form `G = Ric - (1 / 2) R g` of a smooth nondegenerate metric `g`. -/
def sphericalEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  g.leviCivitaConnection.ricciTensor x -
    ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • (g x).toBilinForm

theorem sphericalEinstein_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    sphericalEinstein g x =
      g.leviCivitaConnection.ricciTensor x -
        ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • (g x).toBilinForm := by rfl

@[simp]
theorem sphericalEinstein_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    sphericalEinstein g x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v := by
  simp [sphericalEinstein_def, mul_assoc]

end EinsteinDef

section TetradEinstein

variable (U : Opens E₄) (f : ℝ → ℝ)
  (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
  (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
include U f hU hf

theorem sphericalEinstein_tetradFrame_zero_zero (x : U) :
    sphericalEinstein (staticSphericalMetric U f hU hf) x
        (tetradFrame U f 0 x) (tetradFrame U f 0 x) =
      -(x.1 1 * deriv f (x.1 1) + f (x.1 1) - 1) / x.1 1 ^ 2 := by
  rw [sphericalEinstein_apply, ricciTensor_tetradFrame_zero_zero,
    staticSphericalMetric_scalarCurvature, staticSphericalMetric_tetradFrame]; simp; ring

theorem sphericalEinstein_tetradFrame_one_one (x : U) :
    sphericalEinstein (staticSphericalMetric U f hU hf) x
        (tetradFrame U f 1 x) (tetradFrame U f 1 x) = (f (x.1 1) - 1) / x.1 1 ^ 2 := by
  rw [sphericalEinstein_apply, ricciTensor_tetradFrame_one_one,
    staticSphericalMetric_scalarCurvature, staticSphericalMetric_tetradFrame]
  simp; field_simp [(hU x.1 x.2).1.ne']; ring

theorem sphericalEinstein_tetradFrame_two_two (x : U) :
    sphericalEinstein (staticSphericalMetric U f hU hf) x
        (tetradFrame U f 2 x) (tetradFrame U f 2 x) = deriv f (x.1 1) / (2 * x.1 1) := by
  rw [sphericalEinstein_apply, ricciTensor_tetradFrame_two_two,
    staticSphericalMetric_scalarCurvature, staticSphericalMetric_tetradFrame]
  simp; field_simp [(hU x.1 x.2).1.ne']; ring

theorem sphericalEinstein_tetradFrame_three_three (x : U) :
    sphericalEinstein (staticSphericalMetric U f hU hf) x
        (tetradFrame U f 3 x) (tetradFrame U f 3 x) = deriv f (x.1 1) / (2 * x.1 1) := by
  rw [sphericalEinstein_apply, ricciTensor_tetradFrame_three_three,
    staticSphericalMetric_scalarCurvature, staticSphericalMetric_tetradFrame]
  simp; field_simp [(hU x.1 x.2).1.ne']; ring

theorem sphericalEinstein_tetradFrame_of_ne (x : U) {i j : Fin 4} (hij : i ≠ j) :
    sphericalEinstein (staticSphericalMetric U f hU hf) x
      (tetradFrame U f i x) (tetradFrame U f j x) = 0 := by
  rw [sphericalEinstein_apply, ricciTensor_tetradFrame_of_ne U f hU hf x hij,
    staticSphericalMetric_tetradFrame, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]; ring

end TetradEinstein

/-! ### 4. Anisotropic Fluid, `wormholeMetric`, and Trace-Free UG Field Equation -/

/-- Anisotropic fluid stress-energy tensor
`T = diag(ρ(r), p_r(r) / f(r), p_t(r) r², p_t(r) r² sin²θ)` on the open chart `U`. -/
def anisotropicFluidStressEnergy (U : Opens E₄) (f ρ pr pt : ℝ → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, E₄) x →L[ℝ] TangentSpace 𝓘(ℝ, E₄) x →L[ℝ] ℝ :=
  openChartBilin U
    (diagBilin4 (fun y ↦ ρ (y 1)) (fun y ↦ pr (y 1) / f (y 1))
      (fun y ↦ pt (y 1) * y 1 ^ 2)
      (fun y ↦ pt (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2)) x

theorem anisotropicFluidStressEnergy_def (U : Opens E₄) (f ρ pr pt : ℝ → ℝ) (x : U) :
    anisotropicFluidStressEnergy U f ρ pr pt x =
      openChartBilin U
        (diagBilin4 (fun y ↦ ρ (y 1)) (fun y ↦ pr (y 1) / f (y 1))
          (fun y ↦ pt (y 1) * y 1 ^ 2)
          (fun y ↦ pt (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2)) x := by rfl

@[simp]
theorem anisotropicFluidStressEnergy_apply (U : Opens E₄) (f ρ pr pt : ℝ → ℝ) (x : U)
    (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    anisotropicFluidStressEnergy U f ρ pr pt x u v =
      ρ (x.1 1) * (ts4Equiv x u 0 * ts4Equiv x v 0) +
        (pr (x.1 1) / f (x.1 1)) * (ts4Equiv x u 1 * ts4Equiv x v 1) +
        (pt (x.1 1) * x.1 1 ^ 2) * (ts4Equiv x u 2 * ts4Equiv x v 2) +
        (pt (x.1 1) * x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2) *
          (ts4Equiv x u 3 * ts4Equiv x v 3) := by
  rw [anisotropicFluidStressEnergy_def, openChartBilin_apply]
  exact diagBilin4_apply _ _ _ _ x.1 (ts4Equiv x u) (ts4Equiv x v)

theorem anisotropicFluidStressEnergy_tetradFrame (U : Opens E₄) (f ρ pr pt : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1)) (x : U) (i j : Fin 4) :
    anisotropicFluidStressEnergy U f ρ pr pt x (tetradFrame U f i x) (tetradFrame U f j x) =
      if i = j then ![ρ (x.1 1), pr (x.1 1), pt (x.1 1), pt (x.1 1)] i else 0 := by
  obtain ⟨hr, hth, hfpos⟩ := hU x.1 x.2; have hsin := (Real.sin_pos_of_mem_Ioo hth).ne'
  have h11 : pr (x.1 1) / f (x.1 1) * (Real.sqrt (f (x.1 1)) * Real.sqrt (f (x.1 1))) =
      pr (x.1 1) := by rw [Real.mul_self_sqrt hfpos.le, div_mul_cancel₀ _ hfpos.ne']
  have h22 : pt (x.1 1) * x.1 1 ^ 2 * ((x.1 1)⁻¹ * (x.1 1)⁻¹) = pt (x.1 1) := by field_simp [hr.ne']
  have h33 : pt (x.1 1) * x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 *
      (((Real.sin (x.1 2))⁻¹ * (x.1 1)⁻¹) * ((Real.sin (x.1 2))⁻¹ * (x.1 1)⁻¹)) =
      pt (x.1 1) := by field_simp [hr.ne', hsin]
  rw [anisotropicFluidStressEnergy_apply, ts4Equiv_tetradFrame, ts4Equiv_tetradFrame]
  fin_cases i <;> fin_cases j <;> simp [h11, h22, h33]

theorem metricTrace_anisotropicFluidStressEnergy (U : Opens E₄) (f ρ pr pt : ℝ → ℝ)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (x : U) :
    ((staticSphericalMetric U f hU hf x).toBilinForm.metricTrace
        ((staticSphericalMetric U f hU hf).nondegenerate x)
        (anisotropicFluidStressEnergy U f ρ pr pt x).toBilinForm) =
      ρ (x.1 1) - pr (x.1 1) - 2 * pt (x.1 1) := by
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _
    ((staticSphericalMetric U f hU hf).nondegenerate x) _ (tetradBasis U f hU x)
    tetradEps tetradEps_sq fun i j ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply, tetradBasis_apply] using
        staticSphericalMetric_tetradFrame U f hU hf x i j]
  simp only [Fin.sum_univ_four, ContinuousLinearMap.toBilinForm_apply, tetradBasis_apply,
    anisotropicFluidStressEnergy_tetradFrame U f ρ pr pt hU, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, tetradEps_zero, tetradEps_one, tetradEps_two,
    tetradEps_three]; ring

/-- Open exterior wormhole chart `{(t, r, θ, φ) ∈ E₄ | r₀ < r ∧ 0 < θ ∧ θ < π}`. -/
def wormholeChart (r₀ : ℝ) : Opens E₄ :=
  ⟨{x : E₄ | r₀ < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi},
    (isOpen_lt continuous_const (proj4 1).continuous).inter
      ((isOpen_Ioo (a := (0 : ℝ)) (b := Real.pi)).preimage (proj4 2).continuous)⟩

@[simp]
theorem mem_wormholeChart (r₀ : ℝ) (x : E₄) :
    x ∈ wormholeChart r₀ ↔ r₀ < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := Iff.rfl

theorem nonempty_wormholeChart (r₀ : ℝ) : (wormholeChart r₀ : Set E₄).Nonempty := by
  refine ⟨(r₀ + 1) • basis4 1 + (Real.pi / 2) • basis4 2, ?_⟩
  rw [SetLike.mem_coe, mem_wormholeChart]
  exact ⟨by simp,
    ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩⟩

private lemma wormholeChart_hU {r₀ α β : ℝ} (hr₀ : 0 < r₀) (hfl : FlaringOutInequality α β) :
    ∀ x ∈ wormholeChart r₀,
      0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < radialMetricFactor r₀ (xi α β) (x 1) := by
  refine fun x hx ↦ ⟨hr₀.trans hx.1, hx.2, ?_⟩
  rw [radialMetricFactor_def, sub_pos]
  simpa using Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hx.1) hfl.xi_neg

private lemma wormholeChart_hf {r₀ : ℝ} (hr₀ : 0 < r₀) (ξ : ℝ) :
    ∀ x ∈ wormholeChart r₀, ContDiffAt ℝ ∞ (radialMetricFactor r₀ ξ) (x 1) := by
  intro x hx
  rw [show radialMetricFactor r₀ ξ = fun s ↦ 1 - (s / r₀) ^ ξ from
    funext (radialMetricFactor_def r₀ ξ)]
  exact contDiffAt_const.sub ((contDiffAt_id.div_const r₀).rpow_const_of_ne
    (div_pos (hr₀.trans hx.1) hr₀).ne')

private lemma rpow_div_r_sq_eq {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    (r / r₀) ^ ξ / r ^ 2 = r₀ ^ (-ξ) * r ^ (ξ - 2) := by
  rw [Real.div_rpow hr.le hr₀.le, Real.rpow_sub hr, Real.rpow_two, Real.rpow_neg hr₀.le]; ring

section Wormhole

variable {r₀ : ℝ} (hr₀ : 0 < r₀) {α β : ℝ} (hfl : FlaringOutInequality α β)
include hr₀ hfl

/-- Static spherically symmetric barotropic wormhole spacetime metric on `wormholeChart r₀`. -/
def wormholeMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E₄)) (M := wormholeChart r₀) :=
  staticSphericalMetric (wormholeChart r₀) (radialMetricFactor r₀ (xi α β))
    (wormholeChart_hU hr₀ hfl) (wormholeChart_hf hr₀ (xi α β))

@[simp]
theorem wormholeMetric_apply (x : wormholeChart r₀) (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    wormholeMetric hr₀ hfl x u v =
      ts4Equiv x u 0 * ts4Equiv x v 0 -
        (1 / radialMetricFactor r₀ (xi α β) (x.1 1)) * ts4Equiv x u 1 * ts4Equiv x v 1 -
        (x.1 1) ^ 2 * ts4Equiv x u 2 * ts4Equiv x v 2 -
        (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 * ts4Equiv x u 3 * ts4Equiv x v 3 :=
  staticSphericalMetric_apply _ _ _ _ x u v

theorem wormholeMetric_ricciTensor_tetradFrame (x : wormholeChart r₀) (i j : Fin 4) :
    (wormholeMetric hr₀ hfl).leviCivitaConnection.ricciTensor x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) i x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) j x) =
      if i = j then
        ![0, xi α β * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2),
          (xi α β / 2 + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2),
          (xi α β / 2 + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2)] i
      else 0 := by
  have hr := hr₀.trans x.2.1
  have hder := (hasDerivAt_radialMetricFactor (ξ := xi α β) hr₀ hr).deriv
  have hrpow := rpow_div_r_sq_eq (ξ := xi α β) hr₀ hr
  have h23 : -deriv (radialMetricFactor r₀ (xi α β)) (x.1 1) / (2 * x.1 1) +
      (1 - radialMetricFactor r₀ (xi α β) (x.1 1)) / x.1 1 ^ 2 =
      (xi α β / 2 + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2) := by
    rw [hder, radialMetricFactor_def, show -(-xi α β * (x.1 1 / r₀) ^ xi α β / x.1 1) /
        (2 * x.1 1) + (1 - (1 - (x.1 1 / r₀) ^ xi α β)) / x.1 1 ^ 2 =
      (xi α β / 2 + 1) * ((x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2) by field_simp [hr.ne']; ring,
      hrpow]; ring
  dsimp only [wormholeMetric]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    match i with
    | 0 => exact ricciTensor_tetradFrame_zero_zero _ _ _ _ x
    | 1 => rw [ricciTensor_tetradFrame_one_one, hder,
             show -(-xi α β * (x.1 1 / r₀) ^ xi α β / x.1 1) / x.1 1 =
               xi α β * ((x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2) by field_simp [hr.ne'], hrpow]
           simp; ring
    | 2 => rw [ricciTensor_tetradFrame_two_two, h23]; simp
    | 3 => rw [ricciTensor_tetradFrame_three_three, h23]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    exact ricciTensor_tetradFrame_of_ne _ _ _ _ x hij

theorem wormholeMetric_scalarCurvature (x : wormholeChart r₀) :
    (wormholeMetric hr₀ hfl).scalarCurvature (wormholeMetric hr₀ hfl).leviCivitaConnection x =
      -2 * (xi α β + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2) := by
  have hr := hr₀.trans x.2.1
  have hder := (hasDerivAt_radialMetricFactor (ξ := xi α β) hr₀ hr).deriv
  have hrpow := rpow_div_r_sq_eq (ξ := xi α β) hr₀ hr
  dsimp only [wormholeMetric]
  rw [staticSphericalMetric_scalarCurvature, hder, radialMetricFactor_def,
    show 2 * (x.1 1 * (-xi α β * (x.1 1 / r₀) ^ xi α β / x.1 1) +
        (1 - (x.1 1 / r₀) ^ xi α β) - 1) / x.1 1 ^ 2 =
      -2 * (xi α β + 1) * ((x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2) by field_simp [hr.ne']; ring,
    hrpow]; ring

theorem wormholeMetric_einsteinTensor_tetradFrame (x : wormholeChart r₀) (i j : Fin 4) :
    sphericalEinstein (wormholeMetric hr₀ hfl) x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) i x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) j x) =
      if i = j then
        ![(xi α β + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2),
          -(r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2)),
          -(xi α β / 2) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2),
          -(xi α β / 2) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2)] i
      else 0 := by
  rw [sphericalEinstein_apply, wormholeMetric_ricciTensor_tetradFrame hr₀ hfl x i j,
    wormholeMetric_scalarCurvature hr₀ hfl x, show wormholeMetric hr₀ hfl x
      (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) i x)
      (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) j x) =
      if i = j then tetradEps i else 0 from staticSphericalMetric_tetradFrame _ _ _ _ x i j]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [tetradEps_zero, tetradEps_one, tetradEps_two, tetradEps_three] <;> ring
  · simp [hij]

theorem wormholeMetric_einsteinTensor_zero_zero_shapeFun (x : wormholeChart r₀) :
    sphericalEinstein (wormholeMetric hr₀ hfl) x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) 0 x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) 0 x) =
      deriv (shapeFun r₀ (xi α β)) (x.1 1) / x.1 1 ^ 2 := by
  rw [wormholeMetric_einsteinTensor_tetradFrame hr₀ hfl x 0 0,
    (hasDerivAt_shapeFun (ξ := xi α β) hr₀ (hr₀.trans x.2.1)).deriv,
    show (xi α β + 1) * (x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2 =
      (xi α β + 1) * ((x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2) by ring,
    rpow_div_r_sq_eq (ξ := xi α β) hr₀ (hr₀.trans x.2.1)]
  simp only [↓reduceIte, Matrix.cons_val_zero]; ring

theorem wormholeMetric_einsteinTensor_one_one_shapeFun (x : wormholeChart r₀) :
    sphericalEinstein (wormholeMetric hr₀ hfl) x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) 1 x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) 1 x) =
      -shapeFun r₀ (xi α β) (x.1 1) / x.1 1 ^ 3 := by
  have hr := hr₀.trans x.2.1
  rw [wormholeMetric_einsteinTensor_tetradFrame hr₀ hfl x 1 1, shapeFun_def,
    show -(x.1 1 * (x.1 1 / r₀) ^ xi α β) / x.1 1 ^ 3 =
      -((x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2) by field_simp [hr.ne'],
    rpow_div_r_sq_eq (ξ := xi α β) hr₀ hr]; simp

theorem wormholeMetric_einsteinTensor_two_two_shapeFun (x : wormholeChart r₀) :
    sphericalEinstein (wormholeMetric hr₀ hfl) x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) 2 x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) 2 x) =
      -(x.1 1 * deriv (shapeFun r₀ (xi α β)) (x.1 1) - shapeFun r₀ (xi α β) (x.1 1)) /
        (2 * x.1 1 ^ 3) := by
  have hr := hr₀.trans x.2.1
  rw [wormholeMetric_einsteinTensor_tetradFrame hr₀ hfl x 2 2,
    (hasDerivAt_shapeFun (ξ := xi α β) hr₀ hr).deriv, shapeFun_def,
    show -(x.1 1 * ((xi α β + 1) * (x.1 1 / r₀) ^ xi α β) -
        x.1 1 * (x.1 1 / r₀) ^ xi α β) / (2 * x.1 1 ^ 3) =
      -(xi α β / 2) * ((x.1 1 / r₀) ^ xi α β / x.1 1 ^ 2) by field_simp [hr.ne']; ring,
    rpow_div_r_sq_eq (ξ := xi α β) hr₀ hr]
  simp only [↓reduceIte, Matrix.cons_val]; ring

end Wormhole

private lemma xi_mul_two_alpha_beta {α β : ℝ} (hfl : FlaringOutInequality α β) :
    2 * α * β * xi α β = 2 * (α + 1) - xi α β * (1 - α) := by
  have hmul : xi α β * (1 + α * (2 * β - 1)) = 2 * (α + 1) := by
    rw [xi_def]; exact div_mul_cancel₀ _ hfl.denom_ne_zero
  linarith

private lemma traceFree_diag_eq {α β r₀ r κ ρ0 a b : ℝ} (c d : ℝ) (ha1 : α + 1 ≠ 0)
    (hkr : κ * ρ0 = xi α β / (α + 1) * r₀ ^ (-xi α β) * r ^ (xi α β - 2))
    (h1 : a = c * (r₀ ^ (-xi α β) * r ^ (xi α β - 2))) (h2 : b = d * (κ * ρ0))
    (hc : 4 * c * (α + 1) = 4 * d * xi α β) : a = b := by
  rw [h1, h2, hkr, show c = d * (xi α β / (α + 1)) from by field_simp [ha1]; linarith]; ring

section WormholeUG

variable {r₀ κ α β : ℝ} (hr₀ : 0 < r₀) (hκ : κ ≠ 0) (hfl : FlaringOutInequality α β)
include hr₀ hκ hfl

theorem wormholeMetric_lambdaInt (x : wormholeChart r₀) :
    let g := wormholeMetric hr₀ hfl
    let T := anisotropicFluidStressEnergy (wormholeChart r₀)
      (radialMetricFactor r₀ (xi α β)) (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β)
    let traceT := (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm
    (1 / 4 : ℝ) * (g.scalarCurvature g.leviCivitaConnection x + κ * traceT) =
      -(α * xi α β + α + 1) / (α + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2) := by
  dsimp only
  have htr : ((wormholeMetric hr₀ hfl x).toBilinForm.metricTrace
      ((wormholeMetric hr₀ hfl).nondegenerate x)
      (anisotropicFluidStressEnergy (wormholeChart r₀) (radialMetricFactor r₀ (xi α β))
        (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β) x).toBilinForm) =
      rho κ r₀ α β (x.1 1) - pr κ r₀ α β (x.1 1) - 2 * pt κ r₀ α β (x.1 1) :=
    metricTrace_anisotropicFluidStressEnergy _ _ _ _ _ _ _ x
  have hkr := kappa_mul_rho_eq_compact (κ := κ) (r₀ := r₀) (α := α) (β := β) (r := x.1 1)
    hκ hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ (hr₀.trans x.2.1)
  rw [htr, wormholeMetric_scalarCurvature hr₀ hfl x, pr_def, pt_def,
    show κ * (rho κ r₀ α β (x.1 1) - α * rho κ r₀ α β (x.1 1) -
        2 * (α * β * rho κ r₀ α β (x.1 1))) = (1 - α - 2 * α * β) * (κ * rho κ r₀ α β (x.1 1))
      by ring, hkr,
    show (1 / 4 : ℝ) * (-2 * (xi α β + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2) +
        (1 - α - 2 * α * β) * (xi α β / (α + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2))) =
      (-2 * (xi α β + 1) + (1 - α - 2 * α * β) * (xi α β / (α + 1))) / 4 *
        (r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2)) by ring,
    show -(α * xi α β + α + 1) / (α + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2) =
      (-(α * xi α β + α + 1) / (α + 1)) * (r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2)) by ring]
  congr 1; field_simp [hfl.alpha_add_one_ne_zero]; linarith [xi_mul_two_alpha_beta hfl]

theorem wormholeMetric_traceFreeEinstein (x : wormholeChart r₀) (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    let g := wormholeMetric hr₀ hfl
    let cov := g.leviCivitaConnection
    let T := anisotropicFluidStressEnergy (wormholeChart r₀)
      (radialMetricFactor r₀ (xi α β)) (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β)
    let traceT := (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm
    cov.ricciTensor x u v - (1 / 4 : ℝ) * g.scalarCurvature cov x * g x u v =
      κ * (T x u v - (1 / 4 : ℝ) * traceT * g x u v) := by
  intro g cov T traceT
  let f := radialMetricFactor r₀ (xi α β)
  let b := tetradBasis (wormholeChart r₀) f (wormholeChart_hU hr₀ hfl) x
  let L₁ : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E₄) x) :=
    cov.ricciTensor x - ((1 / 4 : ℝ) * g.scalarCurvature cov x) • (g x).toBilinForm
  let L₂ : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E₄) x) :=
    κ • ((T x).toBilinForm - ((1 / 4 : ℝ) * traceT) • (g x).toBilinForm)
  have htr : traceT = rho κ r₀ α β (x.1 1) - pr κ r₀ α β (x.1 1) - 2 * pt κ r₀ α β (x.1 1) :=
    metricTrace_anisotropicFluidStressEnergy _ _ _ _ _ _ _ x
  have hkr := kappa_mul_rho_eq_compact (κ := κ) (r₀ := r₀) (α := α) (β := β) (r := x.1 1)
    hκ hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ (hr₀.trans x.2.1)
  have hrel := xi_mul_two_alpha_beta hfl; have ha1 := hfl.alpha_add_one_ne_zero
  have hbilin (i j : Fin 4) : L₁ (b i) (b j) = L₂ (b i) (b j) := by
    simp only [L₁, L₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, b, tetradBasis_apply]
    have hT := anisotropicFluidStressEnergy_tetradFrame (wormholeChart r₀) f (rho κ r₀ α β)
      (pr κ r₀ α β) (pt κ r₀ α β) (wormholeChart_hU hr₀ hfl) x i j
    have hg : g x (tetradFrame (wormholeChart r₀) f i x)
        (tetradFrame (wormholeChart r₀) f j x) = if i = j then tetradEps i else 0 :=
      staticSphericalMetric_tetradFrame _ _ _ _ x i j
    rw [wormholeMetric_ricciTensor_tetradFrame hr₀ hfl x i j,
      wormholeMetric_scalarCurvature hr₀ hfl x, hT, htr, hg, pr_def, pt_def]
    by_cases hij : i = j
    · subst hij
      match i with
      | 0 =>
        simp only [↓reduceIte, tetradEps_zero, Matrix.cons_val_zero]
        exact traceFree_diag_eq ((xi α β + 1) / 2) ((3 + α + 2 * α * β) / 4) ha1 hkr
          (by ring) (by ring) (by linear_combination -hrel)
      | 1 =>
        simp only [↓reduceIte, tetradEps_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact traceFree_diag_eq ((xi α β - 1) / 2) ((1 + 3 * α - 2 * α * β) / 4) ha1 hkr
          (by ring) (by ring) (by linear_combination hrel)
      | 2 | 3 =>
        simp only [↓reduceIte, tetradEps_two, tetradEps_three, Matrix.cons_val]
        exact traceFree_diag_eq (1 / 2) ((1 - α + 2 * α * β) / 4) ha1 hkr
          (by ring) (by ring) (by linear_combination -hrel)
    · simp [hij]
  change L₁ u v = L₂ u v; rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbilin]

theorem wormholeMetric_einstein_plus_lambdaInt (x : wormholeChart r₀)
    (u v : TangentSpace 𝓘(ℝ, E₄) x) :
    let g := wormholeMetric hr₀ hfl
    let T := anisotropicFluidStressEnergy (wormholeChart r₀)
      (radialMetricFactor r₀ (xi α β)) (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β)
    let lambdaInt := -(α * xi α β + α + 1) / (α + 1) * r₀ ^ (-xi α β) * x.1 1 ^ (xi α β - 2)
    sphericalEinstein g x u v + lambdaInt * g x u v = κ * T x u v := by
  intro g T lambdaInt
  have htf := wormholeMetric_traceFreeEinstein hr₀ hκ hfl x u v
  have hlam := wormholeMetric_lambdaInt (κ := κ) hr₀ hκ hfl x
  dsimp only at htf hlam; dsimp only [g, T, lambdaInt]
  rw [sphericalEinstein_apply, ← hlam]; linear_combination htf

end WormholeUG

end Papers.arxiv_2607_19657
