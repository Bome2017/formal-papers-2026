module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.Hypergeometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Poincaré Ball Geometry, Busemann Function, and Spherical Slice Integration

This module formalizes Section 1 (the von Mises–Fisher density), Section 2.2.1 (Poincaré ball
conformal metric, hyperbolic geodesic distance, and orientation-preserving Möbius isometries), and
the radial/axial spherical slice integration formula for the Poincaré Busemann function on
`𝕊^{d-1}` from Section 2.2.2 of Vladimir Jaćimović, *Maximum entropy probability distributions on
spheres with fixed mean Busemann function and holomorphic-information-geometric model of cognition*
(`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.realSphereProbMeasure`,
  `Papers.arxiv_2609_20410.vonMisesFisherDensity`:
  normalized uniform probability measure on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` and
  the von Mises–Fisher baseline density.
* `Papers.arxiv_2609_20410.poincareMetricFactor`, `Papers.arxiv_2609_20410.poincareDist`,
  `Papers.arxiv_2609_20410.poincareRho`, `Papers.arxiv_2609_20410.poincareMobius`:
  Poincaré ball conformal metric factor, hyperbolic geodesic distance, Möbius denominator `ρ(x, b)`,
  and orientation-preserving Möbius isometries.
* `Papers.arxiv_2609_20410.one_sub_norm_sq_poincareMobius`,
  `Papers.arxiv_2609_20410.poincareMobius_mem_ball`,
  `Papers.arxiv_2609_20410.poincareMobius_mem_sphere`,
  `Papers.arxiv_2609_20410.poincareMobius_involution`,
  `Papers.arxiv_2609_20410.poincareDist_poincareMobius`,
  `Papers.arxiv_2609_20410.poincareJacobian_eq`:
  ball/sphere invariance, involution law, geodesic distance invariance, and Jacobian identity.
* `Papers.arxiv_2609_20410.poincareBusemann`,
  `Papers.arxiv_2609_20410.poincareBusemann_linearIsometryEquiv`,
  `Papers.arxiv_2609_20410.poincareNormConst`:
  Busemann function on `𝕊^{d-1}`, orthogonal invariance, and hypergeometric normalizing constant.
* `Papers.arxiv_2609_20410.integral_exp_poincareBusemann_eq_radial`,
  `Papers.arxiv_2609_20410.exp_mul_poincareBusemann_radial`,
  `Papers.arxiv_2609_20410.integral_realSphereProbMeasure_coord_zero`:
  orthogonal reduction to the first coordinate axis and one-dimensional Gegenbauer slice integral.

## Source correspondence

* Section 1 (`arXiv:2609.20410v1`, line 121): `vonMisesFisherDensity`.
* Section 2.2.1 (`arXiv:2609.20410v1`, `\label{Poincare_metric}`–`\label{Poincare_Jacobian}`,
  lines 254–304): `poincareMetricFactor`, `poincareDist`, `poincareRho`, `poincareMobius`,
  `one_sub_norm_sq_poincareMobius`, `poincareMobius_involution`, `poincareDist_poincareMobius`,
  `poincareJacobian_eq`.
* Section 2.2.2 (`arXiv:2609.20410v1`, `\label{Busemann_Poincare}`–
  `\label{normalizing_Poincare_sphere}`, lines 309–339): `poincareBusemann`, `poincareNormConst`,
  `integral_realSphereProbMeasure_coord_zero`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Pointwise

namespace Papers.arxiv_2609_20410

/-! ### Normalized Spherical Measure and von Mises–Fisher Density -/

section SphereMeasure

/-- Normalized uniform probability measure on the unit sphere `𝕊^{d-1}` in `ℝ^d` (`d ≥ 1`),
obtained by normalizing `MeasureTheory.volume.toSphere`. -/
noncomputable def realSphereProbMeasure (d : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.ofReal ((volume (α := EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ)⁻¹ •
    (volume (α := EuclideanSpace ℝ (Fin d))).toSphere

private lemma toSphere_real_univ_pos (d : ℕ) [NeZero d] :
    0 < (volume (α := EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ := by
  have hne : (volume (α := EuclideanSpace ℝ (Fin d))).toSphere ≠ 0 :=
    Measure.toSphere_ne_zero volume
  have huniv_ne : (volume (α := EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ 0 := by
    intro h0
    exact hne (Measure.measure_univ_eq_zero.mp h0)
  exact ENNReal.toReal_pos huniv_ne (measure_ne_top _ _)

instance instIsProbabilityMeasureRealSphereProbMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (realSphereProbMeasure d) where
  measure_univ := by
    have hpos := toSphere_real_univ_pos d
    rw [realSphereProbMeasure, smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- The total `ENNReal` measure of `Set.univ` under `realSphereProbMeasure d` is `1`. -/
lemma realSphereProbMeasure_univ (d : ℕ) [NeZero d] : realSphereProbMeasure d Set.univ = 1 :=
  measure_univ

/-- The total `ℝ`-valued measure of `Set.univ` under `realSphereProbMeasure d` is `1`. -/
lemma realSphereProbMeasure_real_univ (d : ℕ) [NeZero d] :
    (realSphereProbMeasure d).real Set.univ = 1 :=
  probReal_univ

/-- The von Mises–Fisher density `C_d(κ) exp(κ ⟨μ, x⟩)` on `𝕊^{d-1}` with concentration `kappa`,
mean direction `mu`, and normalizing constant `cd` (equation `\label{von Mises-Fisher}`). -/
noncomputable def vonMisesFisherDensity (d : ℕ) (cd kappa : ℝ)
    (mu x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cd * Real.exp (kappa * @inner ℝ _ _ mu x)

lemma vonMisesFisherDensity_def (d : ℕ) (cd kappa : ℝ) (mu x : EuclideanSpace ℝ (Fin d)) :
    vonMisesFisherDensity d cd kappa mu x = cd * Real.exp (kappa * @inner ℝ _ _ mu x) :=
  rfl

/-- Positivity of `vonMisesFisherDensity` when the normalizing constant `cd` is positive. -/
lemma vonMisesFisherDensity_pos {d : ℕ} {cd : ℝ} (hcd : 0 < cd) (kappa : ℝ)
    (mu x : EuclideanSpace ℝ (Fin d)) :
    0 < vonMisesFisherDensity d cd kappa mu x :=
  mul_pos hcd (Real.exp_pos _)

end SphereMeasure

/-! ### Poincaré Ball Geometry and Möbius Isometries -/

section PoincareBall

variable {d : ℕ}

/-- Conformal metric factor `4 / (1 - ‖x‖ ^ 2) ^ 2` of the Poincaré ball metric
`g_x = 4 g_E / (1 - ‖x‖^2)^2` (equation `\label{Poincare_metric}`). -/
noncomputable def poincareMetricFactor (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 / (1 - ‖x‖ ^ 2) ^ 2

lemma poincareMetricFactor_def (x : EuclideanSpace ℝ (Fin d)) :
    poincareMetricFactor x = 4 / (1 - ‖x‖ ^ 2) ^ 2 :=
  rfl

/-- Positivity of `poincareMetricFactor` on the open unit ball `Metric.ball 0 1`. -/
lemma poincareMetricFactor_pos {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < poincareMetricFactor x := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [poincareMetricFactor_def]
  positivity

/-- Hyperbolic geodesic distance `d_{Poin}(u, v)` on the `d`-dimensional Poincaré ball `𝔹^d`
(Section 2.2.1, line 275 of `arXiv:2609.20410v1`). -/
noncomputable def poincareDist (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.arcosh (1 + 2 * ‖u - v‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)))

lemma poincareDist_def (u v : EuclideanSpace ℝ (Fin d)) :
    poincareDist u v = Real.arcosh (1 + 2 * ‖u - v‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) :=
  rfl

/-- Self-distance in the Poincaré ball vanishes: `poincareDist u u = 0`. -/
lemma poincareDist_self (u : EuclideanSpace ℝ (Fin d)) : poincareDist u u = 0 := by
  simp [poincareDist_def]

/-- Symmetry of the Poincaré ball geodesic distance: `poincareDist u v = poincareDist v u`. -/
lemma poincareDist_symm (u v : EuclideanSpace ℝ (Fin d)) : poincareDist u v = poincareDist v u := by
  rw [poincareDist_def, poincareDist_def, norm_sub_rev, mul_comm (1 - ‖u‖ ^ 2)]

/-- Nonnegativity of `poincareDist u v` for points `u, v ∈ Metric.ball 0 1`. -/
lemma poincareDist_nonneg {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ poincareDist u v := by
  rw [Metric.mem_ball, dist_zero_right] at hu hv
  have h1u : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [poincareDist_def]
  apply Real.arcosh_nonneg
  have hquot : 0 ≤ 2 * ‖u - v‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by positivity
  linarith

/-- Möbius denominator `ρ(x, b) = ‖x - b‖ ^ 2 + (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2)`
(equation `\label{rho}`). -/
noncomputable def poincareRho (x b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - b‖ ^ 2 + (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2)

lemma poincareRho_def (x b : EuclideanSpace ℝ (Fin d)) :
    poincareRho x b = ‖x - b‖ ^ 2 + (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2) :=
  rfl

/-- Inner-product identity `ρ(x, b) = 1 - 2 ⟨x, b⟩ + ‖x‖ ^ 2 ‖b‖ ^ 2`. -/
theorem poincareRho_eq_inner (x b : EuclideanSpace ℝ (Fin d)) :
    poincareRho x b = 1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [poincareRho_def, norm_sub_sq_real]
  ring

/-- Symmetry `poincareRho x b = poincareRho b x`. -/
lemma poincareRho_symm (x b : EuclideanSpace ℝ (Fin d)) : poincareRho x b = poincareRho b x := by
  rw [poincareRho_eq_inner, poincareRho_eq_inner, real_inner_comm]
  ring

/-- Positivity of `poincareRho x b` whenever `‖b‖ < 1` and `‖x‖ ≤ 1` (in particular on the
closed unit ball `Metric.closedBall 0 1`, covering both `𝔹^d` and `𝕊^{d-1}`). -/
theorem poincareRho_pos {x b : EuclideanSpace ℝ (Fin d)} (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) :
    0 < poincareRho x b := by
  rw [poincareRho_eq_inner]
  have hcs : @inner ℝ _ _ x b ≤ ‖x‖ * ‖b‖ := real_inner_le_norm x b
  have hxb : ‖x‖ * ‖b‖ < 1 := by nlinarith [norm_nonneg x, norm_nonneg b]
  have hsq : 0 < (1 - ‖x‖ * ‖b‖) ^ 2 := sq_pos_of_pos (by linarith)
  nlinarith

/-- Orientation-preserving Möbius isometry of the Poincaré ball `𝔹^d`
(equation `\label{Poincare_isometry}`). -/
noncomputable def poincareMobius
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Q ((poincareRho x b)⁻¹ • (‖x - b‖ ^ 2 • b + (1 - ‖b‖ ^ 2) • (b - x)))

lemma poincareMobius_def
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b x : EuclideanSpace ℝ (Fin d)) :
    poincareMobius Q b x =
      Q ((poincareRho x b)⁻¹ • (‖x - b‖ ^ 2 • b + (1 - ‖b‖ ^ 2) • (b - x))) :=
  rfl

private lemma norm_sq_mobius_num (x b : EuclideanSpace ℝ (Fin d)) :
    ‖‖x - b‖ ^ 2 • b + (1 - ‖b‖ ^ 2) • (b - x)‖ ^ 2 =
      (poincareRho x b) ^ 2 - (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2) * poincareRho x b := by
  have hvec :
      ‖x - b‖ ^ 2 • b + (1 - ‖b‖ ^ 2) • (b - x) =
        (1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2) • b - (1 - ‖b‖ ^ 2) • x := by
    rw [norm_sub_sq_real]
    module
  rw [hvec, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, real_inner_comm x b, poincareRho_eq_inner]
  simp only [RCLike.conj_to_real, mul_pow, sq_abs]
  ring

/-- Conformal factor identity `1 - ‖h_b(x)‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2) / ρ(x, b)`
(Section 2.2.1, line 291 of `arXiv:2609.20410v1`). -/
theorem one_sub_norm_sq_poincareMobius
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {x b : EuclideanSpace ℝ (Fin d)} (hrho : poincareRho x b ≠ 0) :
    1 - ‖poincareMobius Q b x‖ ^ 2 =
      (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareRho x b := by
  rw [poincareMobius_def, Q.norm_map, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, norm_sq_mobius_num]
  field_simp [hrho]
  ring

/-- Möbius transformations `poincareMobius Q b` map the open Poincaré ball `Metric.ball 0 1` into
itself whenever `b ∈ Metric.ball 0 1`. -/
theorem poincareMobius_mem_ball
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {b x : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    poincareMobius Q b x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hb hx ⊢
  have hrho : 0 < poincareRho x b := poincareRho_pos hb hx.le
  have h1b : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hpos : 0 < 1 - ‖poincareMobius Q b x‖ ^ 2 := by
    rw [one_sub_norm_sq_poincareMobius Q hrho.ne']
    positivity
  nlinarith [norm_nonneg (poincareMobius Q b x)]

/-- Möbius transformations `poincareMobius Q b` preserve the boundary sphere `Metric.sphere 0 1`
whenever `b ∈ Metric.ball 0 1`. -/
theorem poincareMobius_mem_sphere
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {b y : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    poincareMobius Q b y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hb
  rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
  have hrho : 0 < poincareRho y b := poincareRho_pos hb hy.le
  have hzero : 1 - ‖poincareMobius Q b y‖ ^ 2 = 0 := by
    rw [one_sub_norm_sq_poincareMobius Q hrho.ne', hy]
    simp
  nlinarith [norm_nonneg (poincareMobius Q b y)]

/-- Pure Möbius inversion (`Q = LinearIsometryEquiv.refl ℝ _`) is an involution on
`Metric.ball 0 1`: `h_b(h_b(x)) = x`. -/
theorem poincareMobius_involution {b x : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    poincareMobius (LinearIsometryEquiv.refl ℝ _) b
      (poincareMobius (LinearIsometryEquiv.refl ℝ _) b x) = x := by
  let Q₀ := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
  have hb' : ‖b‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h1b : 1 - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
  have hrho : poincareRho x b ≠ 0 := (poincareRho_pos hb' hx'.le).ne'
  set w := poincareMobius Q₀ b x
  have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    poincareMobius_mem_ball Q₀ hb hx
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
  have hrho_w : poincareRho w b ≠ 0 := (poincareRho_pos hb' hw'.le).ne'
  have hw_eq :
      w = (poincareRho x b)⁻¹ •
        ((1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2) • b - (1 - ‖b‖ ^ 2) • x) := by
    dsimp only [w, Q₀]
    simp only [poincareMobius_def, LinearIsometryEquiv.coe_refl, id_eq, norm_sub_sq_real]
    congr 1
    module
  have hinner_wb :
      @inner ℝ _ _ w b =
        (poincareRho x b)⁻¹ *
          ((1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2) * ‖b‖ ^ 2 -
            (1 - ‖b‖ ^ 2) * @inner ℝ _ _ x b) := by
    rw [hw_eq, inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
  have hnorm_w :
      ‖w‖ ^ 2 = 1 - (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareRho x b := by
    have h1 := one_sub_norm_sq_poincareMobius Q₀ hrho
    dsimp only [w]
    linarith
  have hrho' : 1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2 * ‖b‖ ^ 2 ≠ 0 := by
    rwa [← poincareRho_eq_inner]
  have hrho_w_val : poincareRho w b = (1 - ‖b‖ ^ 2) ^ 2 / poincareRho x b := by
    rw [poincareRho_eq_inner, hinner_wb, hnorm_w, poincareRho_eq_inner]
    field_simp [hrho']
    ring
  have halpha_w :
      1 - 2 * @inner ℝ _ _ w b + ‖w‖ ^ 2 =
        (1 - ‖b‖ ^ 2) * (1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2) / poincareRho x b := by
    rw [hinner_wb, hnorm_w, poincareRho_eq_inner]
    field_simp [hrho']
    ring
  simp only [poincareMobius_def, LinearIsometryEquiv.coe_refl, id_eq, norm_sub_sq_real]
  have hnum_w :
      (‖w‖ ^ 2 - 2 * @inner ℝ _ _ w b + ‖b‖ ^ 2) • b + (1 - ‖b‖ ^ 2) • (b - w) =
        (1 - 2 * @inner ℝ _ _ w b + ‖w‖ ^ 2) • b - (1 - ‖b‖ ^ 2) • w := by
    module
  rw [hnum_w, hrho_w_val, halpha_w, hw_eq]
  simp only [smul_sub, smul_smul]
  set c₁ : ℝ := ((1 - ‖b‖ ^ 2) ^ 2 / poincareRho x b)⁻¹ *
    ((1 - ‖b‖ ^ 2) * (1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2) / poincareRho x b)
  set c₂ : ℝ := ((1 - ‖b‖ ^ 2) ^ 2 / poincareRho x b)⁻¹ *
    ((1 - ‖b‖ ^ 2) * ((poincareRho x b)⁻¹ * (1 - 2 * @inner ℝ _ _ x b + ‖x‖ ^ 2)))
  set c₃ : ℝ := ((1 - ‖b‖ ^ 2) ^ 2 / poincareRho x b)⁻¹ *
    ((1 - ‖b‖ ^ 2) * ((poincareRho x b)⁻¹ * (1 - ‖b‖ ^ 2)))
  have hc1 : c₁ - c₂ = 0 := by
    dsimp only [c₁, c₂]
    field_simp [hrho, h1b]
    ring
  have hc2 : c₃ = 1 := by
    dsimp only [c₃]
    field_simp [hrho, h1b]
  calc
    c₁ • b - (c₂ • b - c₃ • x) = (c₁ - c₂) • b + c₃ • x := by module
    _ = x := by rw [hc1, zero_smul, zero_add, hc2, one_smul]

/-- Chordal distance identity under Möbius transformations:
`‖h_b(u) - h_b(v)‖ ^ 2 = (1 - ‖b‖ ^ 2) ^ 2 * ‖u - v‖ ^ 2 / (ρ(u, b) * ρ(v, b))`. -/
theorem norm_sub_sq_poincareMobius
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {u v b : EuclideanSpace ℝ (Fin d)}
    (hrhou : poincareRho u b ≠ 0) (hrhov : poincareRho v b ≠ 0) :
    ‖poincareMobius Q b u - poincareMobius Q b v‖ ^ 2 =
      (1 - ‖b‖ ^ 2) ^ 2 * ‖u - v‖ ^ 2 / (poincareRho u b * poincareRho v b) := by
  let α : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ 1 - 2 * @inner ℝ _ _ z b + ‖z‖ ^ 2
  let β : ℝ := 1 - ‖b‖ ^ 2
  have hvec : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - b‖ ^ 2 • b + (1 - ‖b‖ ^ 2) • (b - z) = α z • b - β • z := by
    intro z
    dsimp only [α, β]
    rw [norm_sub_sq_real]
    module
  rw [poincareMobius_def, poincareMobius_def, ← map_sub, Q.norm_map, hvec u, hvec v]
  have hdiff :
      (poincareRho u b)⁻¹ • (α u • b - β • u) - (poincareRho v b)⁻¹ • (α v • b - β • v) =
        (poincareRho u b * poincareRho v b)⁻¹ •
          (((poincareRho v b * α u - poincareRho u b * α v) • b -
              (poincareRho v b * β) • u) + (poincareRho u b * β) • v) := by
    have c1 : (poincareRho u b * poincareRho v b)⁻¹ *
        (poincareRho v b * α u) = (poincareRho u b)⁻¹ * α u := by
      field_simp [hrhou, hrhov]
    have c2 : (poincareRho u b * poincareRho v b)⁻¹ *
        (poincareRho u b * α v) = (poincareRho v b)⁻¹ * α v := by
      field_simp [hrhou, hrhov]
    have c3 : (poincareRho u b * poincareRho v b)⁻¹ *
        (poincareRho v b * β) = (poincareRho u b)⁻¹ * β := by
      field_simp [hrhou, hrhov]
    have c4 : (poincareRho u b * poincareRho v b)⁻¹ *
        (poincareRho u b * β) = (poincareRho v b)⁻¹ * β := by
      field_simp [hrhou, hrhov]
    simp only [smul_add, smul_sub, sub_smul, smul_smul, c1, c2, c3, c4]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_comm u b, real_inner_comm v b, norm_sub_sq_real]
  dsimp only [α, β]
  simp only [RCLike.conj_to_real, mul_pow, sq_abs]
  field_simp [hrhou, hrhov]
  rw [poincareRho_eq_inner u b, poincareRho_eq_inner v b]
  ring

/-- Invariance of the Poincaré geodesic distance under orientation-preserving Möbius isometries
`poincareMobius Q b` for `u, v, b ∈ Metric.ball 0 1`. -/
theorem poincareDist_poincareMobius
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {b u v : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    poincareDist (poincareMobius Q b u) (poincareMobius Q b v) = poincareDist u v := by
  rw [Metric.mem_ball, dist_zero_right] at hb hu hv
  have hrhou : poincareRho u b ≠ 0 := (poincareRho_pos hb hu.le).ne'
  have hrhov : poincareRho v b ≠ 0 := (poincareRho_pos hb hv.le).ne'
  have h1b : 1 - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
  have h1u : 1 - ‖u‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg u]
  have h1v : 1 - ‖v‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg v]
  rw [poincareDist_def, poincareDist_def,
    norm_sub_sq_poincareMobius Q hrhou hrhov,
    one_sub_norm_sq_poincareMobius Q hrhou,
    one_sub_norm_sq_poincareMobius Q hrhov]
  congr 2
  field_simp [hrhou, hrhov, h1b, h1u, h1v]

/-- Jacobian determinant identity for `w = poincareMobius Q b x`
(equation `\label{Poincare_Jacobian}`, with repaired power `(1 - ‖b‖ ^ 2) ^ d`). -/
theorem poincareJacobian_eq
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {b x : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((1 - ‖poincareMobius Q b x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ d =
      (1 - ‖b‖ ^ 2) ^ d / (poincareRho x b) ^ d := by
  rw [Metric.mem_ball, dist_zero_right] at hb hx
  have hrho : poincareRho x b ≠ 0 := (poincareRho_pos hb hx.le).ne'
  have h1x : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
  rw [one_sub_norm_sq_poincareMobius Q hrho, ← div_pow]
  congr 1
  field_simp [hrho, h1x]

end PoincareBall

/-! ### Busemann Function and Spherical Slice Integration -/

section PoincareSlice

variable {d : ℕ}

/-- Busemann function `β_y(w) = log ((1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2)` on the boundary sphere
`y ∈ 𝕊^{d-1}` relative to an interior point `w ∈ 𝔹^d` (equation `\label{Busemann_Poincare}`). -/
noncomputable def poincareBusemann (y w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log ((1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2)

lemma poincareBusemann_def (y w : EuclideanSpace ℝ (Fin d)) :
    poincareBusemann y w = Real.log ((1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2) :=
  rfl

/-- At `w = 0`, the Busemann function vanishes identically on the unit sphere `‖y‖ = 1`. -/
lemma poincareBusemann_zero_w {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) :
    poincareBusemann y 0 = 0 := by
  simp [poincareBusemann_def, hy]

private lemma sphere_sub_ball_norm_sq_ne_zero {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖(y : EuclideanSpace ℝ (Fin d)) - w‖ ^ 2 ≠ 0 := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hyw : (y : EuclideanSpace ℝ (Fin d)) ≠ w := by
    intro heq
    rw [heq] at hy
    linarith
  exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyw))).ne'

/-- Continuity of `y ↦ poincareBusemann y w` on `Metric.sphere 0 1` for `‖w‖ < 1`. -/
lemma continuous_poincareBusemann {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      poincareBusemann (y : EuclideanSpace ℝ (Fin d)) w := by
  refine Real.continuousOn_log.comp_continuous
    (continuous_const.div (by fun_prop) (sphere_sub_ball_norm_sq_ne_zero hw)) fun y ↦ ?_
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hnorm : 0 < ‖(y : EuclideanSpace ℝ (Fin d)) - w‖ ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (sphere_sub_ball_norm_sq_ne_zero hw y).symm
  exact ne_of_gt (div_pos h1w hnorm)

/-- Measurability of `y ↦ poincareBusemann y w` on `Metric.sphere 0 1` for `‖w‖ < 1`. -/
lemma measurable_poincareBusemann {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    Measurable fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      poincareBusemann (y : EuclideanSpace ℝ (Fin d)) w :=
  (continuous_poincareBusemann hw).measurable

/-- Orthogonal invariance of the Poincaré Busemann function:
`poincareBusemann (Q y) (Q w) = poincareBusemann y w` for every linear isometry equivalence `Q`. -/
lemma poincareBusemann_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (y w : EuclideanSpace ℝ (Fin d)) :
    poincareBusemann (Q y) (Q w) = poincareBusemann y w := by
  simp only [poincareBusemann_def, ← map_sub, Q.norm_map]

/-- Hypergeometric normalizing constant
`Z(λ, r^2) = (1 - r^2)^λ * ₂F₁(λ, λ - (d - 2)/2; d/2; r^2)` on `𝕊^{d-1}`
(equation `\label{normalizing_Poincare_sphere}`). -/
noncomputable def poincareNormConst (d : ℕ) (lam rSq : ℝ) : ℝ :=
  (1 - rSq) ^ lam * ₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) rSq

lemma poincareNormConst_def (d : ℕ) (lam rSq : ℝ) :
    poincareNormConst d lam rSq =
      (1 - rSq) ^ lam * ₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) rSq :=
  rfl

private def sphereLinearIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]
    (Q : E₁ ≃ₗᵢ[ℝ] E₂) :
    Metric.sphere (0 : E₁) 1 ≃ₜ Metric.sphere (0 : E₂) 1 where
  toFun y := ⟨Q y.1, by simp [Q.norm_map]⟩
  invFun y := ⟨Q.symm y.1, by simp [Q.symm.norm_map]⟩
  left_inv y := Subtype.ext (Q.symm_apply_apply y.1)
  right_inv y := Subtype.ext (Q.apply_symm_apply y.1)
  continuous_toFun := (Q.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Q.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurePreserving_sphereLinearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Q : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereLinearIsometryEquiv Q)
      (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(sphereLinearIsometryEquiv Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereLinearIsometryEquiv Q).measurable hs,
    (volume : Measure E).toSphere_apply' ((sphereLinearIsometryEquiv Q).measurable hs),
    (volume : Measure E).toSphere_apply' hs]
  congr 1
  have hset :
      Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : E) 1 → E) ''
            ((sphereLinearIsometryEquiv Q) ⁻¹' s)) =
        Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨⟨y, hy1⟩, hys, rfl⟩, rfl⟩
      refine ⟨r, hr, Q y, ⟨⟨Q y, ?_⟩, hys, rfl⟩, (Q.map_smul r y).symm⟩
      simp only [Metric.mem_sphere, dist_zero_right] at hy1 ⊢
      rw [Q.norm_map]
      exact hy1
    · rintro ⟨r, hr, _, ⟨⟨z, hz1⟩, hzs, rfl⟩, hQx⟩
      have hz1' : Q.symm z ∈ Metric.sphere (0 : E) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right] at hz1 ⊢
        rw [Q.symm.norm_map]
        exact hz1
      have hmem_s :
          (⟨Q.symm z, hz1'⟩ : Metric.sphere (0 : E) 1) ∈ (sphereLinearIsometryEquiv Q) ⁻¹' s := by
        rw [Set.mem_preimage]
        have heq : sphereLinearIsometryEquiv Q ⟨Q.symm z, hz1'⟩ = ⟨z, hz1⟩ := by
          ext
          exact Q.apply_symm_apply z
        rw [heq]
        exact hzs
      refine ⟨r, hr, Q.symm z, ⟨⟨Q.symm z, hz1'⟩, hmem_s, rfl⟩, ?_⟩
      have h1 := congr_arg Q.symm hQx
      rw [Q.symm.map_smul, Q.symm_apply_apply] at h1
      exact h1
  rw [hset, (Q.measurePreserving).measure_preimage_emb Q.toHomeomorph.measurableEmbedding]

private lemma measurePreserving_realSphereProbMeasure (d : ℕ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (sphereLinearIsometryEquiv Q)
      (realSphereProbMeasure d) (realSphereProbMeasure d) :=
  (measurePreserving_sphereLinearIsometryEquiv Q).smul_measure _

private lemma exists_orth_map_eq_smul_single {d : ℕ} (hd : 1 ≤ d)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      Q w = ‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  · have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hwnorm]
    let s : Set (Fin d) := {i₀}
    let v : Fin d → EuclideanSpace ℝ (Fin d) := fun _ ↦ u
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i = j := by
        simp only [s, Set.mem_singleton_iff] at hi hj
        rw [hi, hj]
      subst hij
      simp [v, hu_norm]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
      simp
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
    refine ⟨b.repr, ?_⟩
    have hbi0 : b i₀ = u := hb i₀ (Set.mem_singleton i₀)
    have hru : b.repr u = EuclideanSpace.single i₀ (1 : ℝ) := by
      rw [← hbi0, b.repr_self]
    have hwu : w = ‖w‖ • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hwnorm, one_smul]
    calc
      b.repr w = b.repr (‖w‖ • u) := congr_arg b.repr hwu
      _ = ‖w‖ • b.repr u := b.repr.map_smul _ _
      _ = ‖w‖ • EuclideanSpace.single i₀ (1 : ℝ) := by rw [hru]

/-- Orthogonal invariance reduction of `∫ y, exp (lam * poincareBusemann y w) dσ(y)` to the
radial vector `‖w‖ • e₀` along the first coordinate axis. -/
lemma integral_exp_poincareBusemann_eq_radial {d : ℕ} (hd : 1 ≤ d) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Real.exp (lam * poincareBusemann y.1 w) ∂(realSphereProbMeasure d)) =
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Real.exp (lam * poincareBusemann y.1
        (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) ∂(realSphereProbMeasure d) := by
  obtain ⟨Q, hQw⟩ := exists_orth_map_eq_smul_single hd w
  have hmp := measurePreserving_realSphereProbMeasure d Q
  have h_inv :
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.exp (lam * poincareBusemann y.1 w)) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.exp (lam * poincareBusemann ((sphereLinearIsometryEquiv Q y).1)
          (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) := by
    ext y
    change Real.exp (lam * poincareBusemann y.1 w) =
      Real.exp (lam * poincareBusemann (Q y.1) (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)))
    rw [← hQw, poincareBusemann_linearIsometryEquiv]
  have he0 : ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hw_rad :
      ‖‖w‖ • (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ < 1 := by
    rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (norm_nonneg w)]
    exact hw
  have hcont : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.exp (lam * poincareBusemann y.1
        (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_poincareBusemann hw_rad))
  calc
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.exp (lam * poincareBusemann y.1 w) ∂(realSphereProbMeasure d))
      = ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (lam * poincareBusemann ((sphereLinearIsometryEquiv Q y).1)
            (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) ∂(realSphereProbMeasure d) := by
          rw [h_inv]
    _ = ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (lam * poincareBusemann z.1
            (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)))
          ∂((realSphereProbMeasure d).map (sphereLinearIsometryEquiv Q)) :=
          (integral_map (sphereLinearIsometryEquiv Q).measurable.aemeasurable
            hcont.aestronglyMeasurable).symm
    _ = ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.exp (lam * poincareBusemann y.1
            (‖w‖ • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) ∂(realSphereProbMeasure d) := by
          rw [hmp.map_eq]

/-- Closed-form evaluation of `Real.exp (lam * poincareBusemann y (r • e₀))` on the unit sphere in
terms of the first coordinate `y.1 ⟨0, hd⟩`. -/
lemma exp_mul_poincareBusemann_radial {d : ℕ} (hd : 1 ≤ d) (lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Real.exp (lam * poincareBusemann y.1 (r • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) =
      (1 - r ^ 2) ^ lam * (1 - 2 * r * y.1 ⟨0, hd⟩ + r ^ 2) ^ (-lam) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hy1 : ‖y.1‖ = 1 := by simp
  have hnorm_re0 : ‖r • e₀‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr0]
  have hinner : @inner ℝ _ _ y.1 (r • e₀) = r * y.1 ⟨0, hd⟩ := by
    rw [inner_smul_right, PiLp.inner_apply]
    simp [e₀]
  have hden_eq : ‖y.1 - r • e₀‖ ^ 2 = 1 - 2 * r * y.1 ⟨0, hd⟩ + r ^ 2 := by
    rw [norm_sub_sq_real, hy1, hnorm_re0, hinner]
    ring
  have hy_le1 : |y.1 ⟨0, hd⟩| ≤ 1 := by
    have hcomp : |y.1 ⟨0, hd⟩| ≤ ‖y.1‖ := PiLp.norm_apply_le y.1 ⟨0, hd⟩
    simpa [hy1] using hcomp
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - 2 * r * y.1 ⟨0, hd⟩ + r ^ 2 := by
    have h1 : 2 * r * y.1 ⟨0, hd⟩ ≤ 2 * r := by nlinarith [(abs_le.mp hy_le1).2]
    have h2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
    linarith [show 1 - 2 * r * y.1 ⟨0, hd⟩ + r ^ 2 =
      (1 - r) ^ 2 + 2 * (r - r * y.1 ⟨0, hd⟩) by ring]
  have hquot_pos : 0 < (1 - r ^ 2) / (1 - 2 * r * y.1 ⟨0, hd⟩ + r ^ 2) := div_pos h1r hden_pos
  rw [poincareBusemann_def, hnorm_re0, hden_eq, mul_comm lam,
    ← Real.rpow_def_of_pos hquot_pos, Real.div_rpow h1r.le hden_pos.le,
    Real.rpow_neg hden_pos.le, div_eq_mul_inv]

private noncomputable def splitFinSuccR (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1))) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)
  invFun p := WithLp.toLp 2 (Fin.cases (WithLp.ofLp p).1 (fun j ↦ (WithLp.ofLp p).2 j))
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext <;> simp
  norm_map' x := by
    have hsq :
        ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)‖ ^ 2 =
          ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp
    dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    nlinarith [norm_nonneg
      (WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin (k + 1) ↦ x j.succ)), norm_nonneg x]

/-- Axial slice integration formula on `𝕊^{k+1}` (`d = k + 2`): integrating a continuous
function of the first coordinate `y.1 0` against `realSphereProbMeasure (k + 2)` reduces to
`∫ θ in 0..π, g (cos θ) * sin θ ^ k` normalized by `∫ θ in 0..π, sin θ ^ k`. -/
lemma integral_realSphereProbMeasure_coord_zero (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1,
        g (y.1 0) ∂(realSphereProbMeasure (k + 2))) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ k := by
  let E := EuclideanSpace ℝ (Fin (k + 2))
  let Y := EuclideanSpace ℝ (Fin (k + 1))
  let S_E : ℝ := (volume : Measure E).toSphere.real Set.univ
  let R_E : ℝ := ∫ ρ : Set.Ioi (0 : ℝ), Real.exp (-ρ.1 ^ 2)
    ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  let S_Y : ℝ := (volume : Measure Y).toSphere.real Set.univ
  let R_Y : ℝ := ∫ R in Set.Ioi (0 : ℝ), R ^ (k + 1) * Real.exp (-R ^ 2)
  have hS_E_pos : 0 < S_E := toSphere_real_univ_pos (k + 2)
  have hR_E_pos : 0 < R_E := by
    dsimp only [R_E]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
        ((measurable_subtype_coe.pow_const (Module.finrank ℝ E - 1)).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun ρ : ℝ ↦ Real.toNNReal (ρ ^ (Module.finrank ℝ E - 1)) • Real.exp (-ρ ^ 2))]
    have hint_on : IntegrableOn
          (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2)) (Set.Ioi (0 : ℝ)) := by
      have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
      simpa [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs
    have hcongr :
        (∫ ρ in Set.Ioi (0 : ℝ),
          Real.toNNReal (ρ ^ (Module.finrank ℝ E - 1)) • Real.exp (-ρ ^ 2)) =
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hρ.out.le _), smul_eq_mul]
    rw [hcongr]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_on).mpr ?_
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun ρ hρ ↦ by
        have hρ0 : 0 ≤ ρ := le_of_lt hρ
        positivity
    · have hsupp : Function.support
          (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2)) ∩ Set.Ioi (0 : ℝ) =
          Set.Ioi (0 : ℝ) := by
        ext ρ
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦
          ⟨mul_ne_zero (pow_ne_zero _ h.ne') (Real.exp_pos _).ne', h⟩⟩
      rw [hsupp]
      simp
  let C_k : ℝ := (S_Y * R_Y) / (S_E * R_E)
  have h_slice : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ y : Metric.sphere (0 : E) 1, f (y.1 0) ∂(realSphereProbMeasure (k + 2))) =
        C_k * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ k := by
    intro f hf
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Set.Icc (-1 : ℝ) 1))
    let B : ℝ := max M 0
    have hB_nn : 0 ≤ B := le_max_right M 0
    have hf_bound : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B := fun t ht ↦
      (hM t (abs_le.mp ht)).trans (le_max_left M 0)
    let Φ_E : E → ℝ := fun x ↦ if x = 0 then 0 else f (x 0 / ‖x‖) * Real.exp (-‖x‖ ^ 2)
    let Φ_P : ℝ × Y → ℝ := fun p ↦
      if p = 0 then 0 else
        f (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) * Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2))
    have h_Φ_rel : ∀ x : E, Φ_E x = Φ_P (WithLp.ofLp (splitFinSuccR k x)) := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hp0 : WithLp.ofLp (splitFinSuccR k 0) = 0 := by
          ext <;> simp [splitFinSuccR]
        simp only [Φ_E, Φ_P, ↓reduceIte, hp0]
      · have hp_ne : WithLp.ofLp (splitFinSuccR k x) ≠ 0 := by
          intro h
          apply hx0
          apply (splitFinSuccR k).injective
          apply WithLp.ofLp_injective
          simpa using h
        have hnorm_sq : ‖x‖ ^ 2 =
            (WithLp.ofLp (splitFinSuccR k x)).1 ^ 2 +
              ‖(WithLp.ofLp (splitFinSuccR k x)).2‖ ^ 2 := by
          have h := congr_arg (· ^ 2) ((splitFinSuccR k).norm_map x)
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at h
          exact h.symm
        have hsqrt : Real.sqrt ((WithLp.ofLp (splitFinSuccR k x)).1 ^ 2 +
            ‖(WithLp.ofLp (splitFinSuccR k x)).2‖ ^ 2) = ‖x‖ := by
          rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg x)]
        simp only [Φ_E, Φ_P, hx0, hp_ne, ↓reduceIte, hsqrt]
        rw [← hnorm_sq]
        rfl
    let I_sph : ℝ := ∫ y : Metric.sphere (0 : E) 1, f (y.1 0) ∂(realSphereProbMeasure (k + 2))
    have h_way1 : ∫ x : E, Φ_E x = (S_E * R_E) * I_sph := by
      have hcompl : ∫ x : E, Φ_E x =
          ∫ x : ({(0 : E)}ᶜ : Set E), Φ_E x.1
            ∂(volume.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl Φ_E, restrict_compl_singleton]
      have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
      let g_sph : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ := fun q ↦
        f (q.1.1 0) * Real.exp (-q.2.1 ^ 2)
      have h_eq_comp :
          (fun x : ({(0 : E)}ᶜ : Set E) ↦ Φ_E x.1) =
            fun x ↦ g_sph (homeomorphUnitSphereProd E x) := by
        ext x
        have hx0 : x.1 ≠ 0 := x.2
        simp only [Φ_E, hx0, ↓reduceIte, g_sph,
          homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        congr 2
        rw [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hcompl, h_eq_comp,
        hmp.integral_comp (homeomorphUnitSphereProd E).measurableEmbedding g_sph]
      have h_sph_int : Integrable (fun y : Metric.sphere (0 : E) 1 ↦ f (y.1 0))
          (volume : Measure E).toSphere := by
        have hc : Continuous (fun y : Metric.sphere (0 : E) 1 ↦ f (y.1 0)) :=
          hf.comp ((continuous_apply 0).comp
            ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h_rad_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ Real.exp (-r.1 ^ 2))
          (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integrable_withDensity_iff_integrable_smul
          ((measurable_subtype_coe.pow_const (Module.finrank ℝ E - 1)).real_toNNReal)]
        change Integrable ((fun ρ : ℝ ↦
            Real.toNNReal (ρ ^ (Module.finrank ℝ E - 1)) • Real.exp (-ρ ^ 2)) ∘ Subtype.val)
          (Measure.comap Subtype.val volume)
        rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
        have hint_on : IntegrableOn
              (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2))
              (Set.Ioi (0 : ℝ)) := by
          have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
          simpa [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs
        refine hint_on.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioi
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hρ.out.le _), smul_eq_mul]
      have h_g_sph_int : Integrable g_sph
          ((volume : Measure E).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
        h_sph_int.mul_prod h_rad_int
      rw [integral_prod g_sph h_g_sph_int]
      dsimp only [g_sph]
      simp_rw [integral_const_mul]
      rw [integral_mul_const]
      have h_sph_eq :
          (∫ y : Metric.sphere (0 : E) 1, f (y.1 0) ∂(volume : Measure E).toSphere) =
          S_E * I_sph := by
        dsimp only [I_sph]
        rw [realSphereProbMeasure, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hS_E_pos.le), smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hS_E_pos.ne', one_mul]
      rw [h_sph_eq]
      dsimp only [R_E]
      ring
    have h_Φ_E_int : Integrable Φ_E volume := by
      have h_meas : Measurable Φ_E := by
        refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
        have hcoord : Measurable (fun x : E ↦ x 0 / ‖x‖) :=
          ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable.div measurable_norm
        exact (hf.measurable.comp hcoord).mul ((measurable_norm.pow_const 2).neg.exp)
      have h_dom : Integrable (fun x : E ↦ B * Real.exp (-‖x‖ ^ 2)) volume := by
        refine Integrable.const_mul ?_ B
        rw [integrable_fun_norm_addHaar (μ := volume) (f := fun r : ℝ ↦ Real.exp (-r ^ 2))]
        have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
        simpa [Real.rpow_natCast, smul_eq_mul] using
          integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs
      refine h_dom.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx0 : x = 0
      · subst hx0
        simp [Φ_E, hB_nn]
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hle1 : |x 0 / ‖x‖| ≤ 1 := by
          rw [abs_div, abs_of_pos hnorm_pos, div_le_one hnorm_pos]
          exact PiLp.norm_apply_le x 0
        simp only [Φ_E, hx0, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hf_bound _ hle1) (Real.exp_nonneg _)
    let emb : E ≃ᵐ ℝ × Y :=
      (splitFinSuccR k).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.toLp 2 (ℝ × Y)).symm
    have hmp_emb : MeasurePreserving emb volume volume :=
      (WithLp.volume_preserving_ofLp (U := ℝ) (V := Y)).comp
        (splitFinSuccR k).measurePreserving
    have h_E_eq_P : ∫ x : E, Φ_E x = ∫ p : ℝ × Y, Φ_P p := by
      have h_eq_comp : Φ_E = Φ_P ∘ emb := funext h_Φ_rel
      rw [h_eq_comp]
      exact hmp_emb.integral_comp' Φ_P
    have h_Φ_P_int : Integrable Φ_P (volume.prod volume) := by
      have h_eq : Φ_E = Φ_P ∘ emb := funext h_Φ_rel
      rw [h_eq] at h_Φ_E_int
      rw [← Measure.volume_eq_prod]
      exact (hmp_emb.integrable_comp_emb emb.measurableEmbedding).mp h_Φ_E_int
    have h_inner_Y : ∀ s : ℝ, s ≠ 0 →
        (∫ y' : Y, Φ_P (s, y')) =
          S_Y * ∫ ρ in Set.Ioi (0 : ℝ),
            ρ ^ k * f (s / Real.sqrt (s ^ 2 + ρ ^ 2)) * Real.exp (-(s ^ 2 + ρ ^ 2)) := by
      intro s hs0
      let h_rad : ℝ → ℝ := fun ρ ↦
        f (s / Real.sqrt (s ^ 2 + ρ ^ 2)) * Real.exp (-(s ^ 2 + ρ ^ 2))
      have h_eq_rad : (fun y' : Y ↦ Φ_P (s, y')) = fun y' : Y ↦ h_rad ‖y'‖ := by
        ext y'
        have hsy0 : (s, y') ≠ 0 := fun h ↦ hs0 (congr_arg Prod.fst h)
        simp only [Φ_P, hsy0, ↓reduceIte, h_rad]
      have h_dimY : Module.finrank ℝ Y = k + 1 := by simp [Y]
      have h_SY_eq :
          S_Y = ((Module.finrank ℝ Y : ℝ) * (volume : Measure Y).real (Metric.ball 0 1)) := by
        dsimp only [S_Y]
        rw [Measure.toSphere_real_apply_univ]
      rw [h_eq_rad, integral_fun_norm_addHaar (μ := volume) h_rad, nsmul_eq_mul]
      simp only [smul_eq_mul]
      rw [← mul_assoc, ← h_SY_eq, h_dimY, Nat.add_sub_cancel]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      dsimp only [h_rad]
      ring
    let h2 : ℝ × ℝ → ℝ := fun q ↦
      q.2 ^ k * f (q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))
    let H : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
    have hH_meas : MeasurableSet H := MeasurableSet.univ.prod measurableSet_Ioi
    have h2_int : IntegrableOn h2 H := by
      have h_meas : Measurable h2 := by
        dsimp only [h2]
        have harg : Measurable (fun q : ℝ × ℝ ↦ q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) :=
          measurable_fst.div (Real.continuous_sqrt.measurable.comp
            ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))
        exact (((measurable_snd.pow_const k).mul (hf.measurable.comp harg)).mul
          (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg.exp))
      have h1_int : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
        simpa using integrable_exp_neg_mul_sq zero_lt_one
      have h2_rad_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ k * Real.exp (-ρ ^ 2)) (Set.Ioi (0 : ℝ)) := by
        have hs : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        simpa [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs
      have h_dom : IntegrableOn
          (fun q : ℝ × ℝ ↦ B * (Real.exp (-q.1 ^ 2) * (q.2 ^ k * Real.exp (-q.2 ^ 2)))) H := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact (h1_int.mul_prod h2_rad_int).const_mul B
      refine h_dom.mono' h_meas.aestronglyMeasurable ?_
      rw [ae_restrict_iff' hH_meas]
      refine Filter.Eventually.of_forall fun q hq ↦ ?_
      have hρ_pos : 0 < q.2 := hq.2
      have hsum_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by positivity
      have hsqrt_pos : 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_pos.mpr hsum_pos
      have hle1 : |q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
        have hq1_le : |q.1| ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg q.2])
        exact hq1_le
      dsimp only [h2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hρ_pos.le k), abs_of_nonneg (Real.exp_nonneg _),
        neg_add, Real.exp_add]
      calc
        q.2 ^ k * |f (q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))| *
            (Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2))
          ≤ q.2 ^ k * B * (Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) := by
            gcongr; exact hf_bound _ hle1
        _ = B * (Real.exp (-q.1 ^ 2) * (q.2 ^ k * Real.exp (-q.2 ^ 2))) := by ring
    have h_polar :
        ∫ q in H, h2 q = R_Y * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ k := by
      let R_set : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi
      have hR_meas : MeasurableSet R_set := measurableSet_Ioi.prod measurableSet_Ioo
      rw [← integral_indicator hH_meas, ← integral_comp_polarCoord_symm (H.indicator h2)]
      have hR_sub : R_set ⊆ polarCoord.target := by
        intro q hq
        refine ⟨hq.1, ⟨?_, ?_⟩⟩
        · linarith [Real.pi_pos, hq.2.1]
        · exact hq.2.2
      have h_on_target :
          Set.EqOn (fun q : ℝ × ℝ ↦ q.1 • (H.indicator h2) (polarCoord.symm q))
            (R_set.indicator fun q : ℝ × ℝ ↦
              (q.1 ^ (k + 1) * Real.exp (-q.1 ^ 2)) * (f (Real.cos q.2) * Real.sin q.2 ^ k))
            polarCoord.target := by
        intro q hq
        have hR : 0 < q.1 := hq.1
        have hθ_pi : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
        have hmem_iff : polarCoord.symm q ∈ H ↔ q ∈ R_set := by
          simp only [polarCoord_symm_apply, H, R_set, Set.mem_prod, Set.mem_univ, true_and,
            Set.mem_Ioi, Set.mem_Ioo, mul_pos_iff_of_pos_left hR]
          constructor
          · intro hsin
            have hθ_pos : 0 < q.2 := by
              by_contra hle
              push Not at hle
              have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ_pi.1.le
              linarith
            exact ⟨hR, hθ_pos, hθ_pi.2⟩
          · rintro ⟨_, hθ_pos, hθ_lt⟩
            exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
        by_cases hqR : q ∈ R_set
        · have hqH : polarCoord.symm q ∈ H := hmem_iff.mpr hqR
          dsimp only
          rw [Set.indicator_of_mem hqH, Set.indicator_of_mem hqR]
          simp only [polarCoord_symm_apply, smul_eq_mul, h2]
          have hpyth : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
            calc
              (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 =
                  q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
              _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hR_ne : q.1 ≠ 0 := hR.ne'
          rw [hpyth, Real.sqrt_sq hR.le, mul_div_cancel_left₀ _ hR_ne, mul_pow, pow_succ']
          ring
        · have hqH : polarCoord.symm q ∉ H := fun h ↦ hqR (hmem_iff.mp h)
          dsimp only
          rw [Set.indicator_of_notMem hqH, Set.indicator_of_notMem hqR, smul_zero]
      rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_on_target,
        setIntegral_indicator hR_meas, Set.inter_eq_right.mpr hR_sub]
      dsimp only [R_set, R_Y]
      have hR_int : IntegrableOn (fun R : ℝ ↦ R ^ (k + 1) * Real.exp (-R ^ 2))
          (Set.Ioi (0 : ℝ)) := by
        have hs : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        convert integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs using 2 with R
        rw [Real.rpow_natCast, neg_one_mul]
      have hθ_int : IntegrableOn (fun θ : ℝ ↦ f (Real.cos θ) * Real.sin θ ^ k)
          (Set.Ioo (0 : ℝ) Real.pi) :=
        (((hf.comp Real.continuous_cos).mul
          (Real.continuous_sin.pow k)).integrableOn_Ioc).mono_set
          Set.Ioo_subset_Ioc_self
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod _ (hR_int.mul_prod hθ_int)]
      simp_rw [integral_const_mul]
      rw [integral_mul_const, integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h_way2 : ∫ x : E, Φ_E x =
        (S_Y * R_Y) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ k := by
      rw [h_E_eq_P, Measure.volume_eq_prod, integral_prod Φ_P h_Φ_P_int]
      have h_ae : (fun s : ℝ ↦ ∫ y' : Y, Φ_P (s, y')) =ᵐ[volume]
          fun s : ℝ ↦ S_Y * ∫ ρ in Set.Ioi (0 : ℝ), h2 (s, ρ) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs0
        exact h_inner_Y s hs0
      rw [integral_congr_ae h_ae, integral_const_mul]
      have h_fub :
          (∫ s : ℝ, ∫ ρ in Set.Ioi (0 : ℝ), h2 (s, ρ)) = ∫ q in H, h2 q := by
        have h2_eq : volume.restrict H = volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
          dsimp only [H]
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have h2_int' : Integrable h2 (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
          rwa [IntegrableOn, h2_eq] at h2_int
        rw [h2_eq]
        exact (integral_prod h2 h2_int').symm
      rw [h_fub, h_polar]
      ring
    have h_prod_ne : S_E * R_E ≠ 0 := (mul_pos hS_E_pos hR_E_pos).ne'
    have h_eq12 : (S_E * R_E) * I_sph =
        (S_Y * R_Y) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ k :=
      h_way1.symm.trans h_way2
    dsimp only [I_sph, C_k]
    rw [div_mul_eq_mul_div, eq_div_iff h_prod_ne]
    linarith
  have h1 := h_slice (fun _ ↦ 1) continuous_const
  have h_prob1 :
      (∫ y : Metric.sphere (0 : E) 1, (1 : ℝ) ∂(realSphereProbMeasure (k + 2))) = 1 := by
    simp
  simp only [h_prob1, one_mul] at h1
  have h_sin_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k := by
    refine intervalIntegral.integral_pos Real.pi_pos (Real.continuous_sin.pow k).continuousOn
      (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) k) ?_
    exact ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
  have hCk : C_k = (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1.symm
  rw [h_slice g hg, hCk]

end PoincareSlice

end Papers.arxiv_2609_20410
