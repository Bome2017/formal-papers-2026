module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.PolarCalculus
public import PaperLib.Geometry.Hyperbolic.TotallyGeodesic
public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import PaperLib.Geometry.Hyperbolic.PattersonSullivan.PoincareBall
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic

/-!
# Preliminaries on Real Hyperbolic Space and Totally Geodesic `k`-Planes

This module formalizes the geometric preliminaries on real hyperbolic space `ℍ^{m+1}`
(`TauCeti.Mostow.HypSpace m`) and its collection of `k`-dimensional totally geodesic submanifolds
`Ξ_k(ℍ^{m+1})` (`XiK m k`) from Section 2 of Datta, Deshmukh, and Kumar (`arXiv:2610.39502v1`),
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2610_39502.sphereArea`: surface area `|S^{d-1}|` of the unit sphere in `ℝ^d`.
* `Papers.arxiv_2610_39502.hypSpaceToHyperboloid`,
  `Papers.arxiv_2610_39502.poincareBallHomeomorph`: bridges from `HypSpace m` to the upper
  hyperboloid sheet and the open Poincaré unit ball `B(0, 1) ⊂ ℝ^{m+1}`.
* `Papers.arxiv_2610_39502.lintegral_hypSpace_polar`,
  `Papers.arxiv_2610_39502.integral_hypSpace_polar`,
  `Papers.arxiv_2610_39502.integral_hypSpace_polar_complex`: geodesic polar integration on
  `HypSpace m` centered at any basepoint `u`.
* `Papers.arxiv_2610_39502.IsTotallyGeodesic`, `Papers.arxiv_2610_39502.XiK`,
  `Papers.arxiv_2610_39502.xiKSet`, `Papers.arxiv_2610_39502.lorentzActXiK`,
  `Papers.arxiv_2610_39502.orthActXiK`: totally geodesic subsets of `HypSpace m`, the space
  `Ξ_k(ℍ^{m+1})` of `k`-dimensional totally geodesic submanifolds, and hyperboloid / Poincaré ball
  descriptions.
* `Papers.arxiv_2610_39502.originFoot`, `Papers.arxiv_2610_39502.footOfPerp`,
  `Papers.arxiv_2610_39502.distOriginXiK`: unique foot of the perpendicular onto `ξ ∈ Ξ_k`,
  orthogonality of the minimizing geodesic, and the right-angled hyperbolic Pythagorean law.

## Source correspondence

* Section 2 (`\label{HyperbolicSpacePreliminariesSection}`, lines 107–161):
  * Models of `ℍ^n` (`n = m + 1`): `hypSpaceToHyperboloid`, `poincareBallHomeomorph`.
  * Proposition 2.1 (`\label{PolarDecompositionTheorem}`, Eq. `(2.1)`):
    `lintegral_hypSpace_polar`, `integral_hypSpace_polar`, `integral_hypSpace_polar_complex`.
  * Definition 2.2: `IsTotallyGeodesic`.
  * Theorem 2.3 & Remark 2.4:
    `footOfPerp`, `existsUnique_dist_eq_infDist_xiK`, `hyperboloidAngle_footOfPerp_eq_pi_div_two`,
    `cosh_hypDist_eq_cosh_footOfPerp_mul`, `cosh_hypDist_origin_eq_cosh_distOriginXiK_mul`.
  * Proposition 2.5:
    `isHyperboloidSubspace_image_xiKSet`, `poincareBall_image_xiKSet_of_origin_mem`,
    `poincareBall_image_xiKSet_of_origin_notMem`.

## Formalization Notes

None in this module (in the informal Poincaré ball volume display on line 114, the Jacobian factor
carries exponent `n = m + 1` on `2 / (1 - ‖u‖^2)`; the exact geodesic polar decomposition of
Proposition 2.1 is used throughout).
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Euclidean Unit-Sphere Area -/

/-- Surface area `|S^{d-1}|` of the Euclidean unit sphere in `ℝ^d` under `Measure.toSphere`. -/
def sphereArea (d : ℕ) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal

theorem sphereArea_def (d : ℕ) :
    sphereArea d = ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal := by
  rfl

/-- Closed-form Gamma formula `|S^{d-1}| = 2 π^{d/2} / Γ(d/2)` (evaluating to `0` at `d = 0`). -/
theorem sphereArea_eq_gamma (d : ℕ) :
    sphereArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have h := TauCeti.toSphere_volume_apply_univ (E := EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h
  have hnn : 0 ≤ 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp [Real.Gamma_zero]
    · have hd2 : 0 < (d : ℝ) / 2 := by positivity
      exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos hd2).le
  rw [sphereArea_def, h, ENNReal.toReal_ofReal hnn]

theorem sphereArea_nonneg (d : ℕ) : 0 ≤ sphereArea d := ENNReal.toReal_nonneg

@[simp]
theorem ofReal_sphereArea (d : ℕ) :
    ENNReal.ofReal (sphereArea d) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ := by
  rw [sphereArea_def, ENNReal.ofReal_toReal (measure_lt_top _ _).ne]

theorem sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  rw [sphereArea_eq_gamma]
  have hd2 : 0 < (d : ℝ) / 2 := by positivity
  exact div_pos (by positivity) (Real.Gamma_pos_of_pos hd2)

@[simp]
theorem sphereArea_zero : sphereArea 0 = 0 := by
  rw [sphereArea_eq_gamma]; simp [Real.Gamma_zero]

@[simp]
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq_gamma]
  simp only [Nat.cast_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  exact mul_div_cancel_right₀ 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'

theorem sphereArea_succ (n : ℕ) : sphereArea (n + 1) = TauCeti.roundSphereVolume n := by
  rw [sphereArea_eq_gamma, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_add_one]

/-! ### 2. Hyperboloid and Poincaré Ball Model Bridges and Polar Integration -/

/-- Homeomorphism identifying `HypSpace m` (`ℍ^{m+1}`) with the upper sheet of the unit hyperboloid
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1)))` in `ℝ × ℝ^{m+1}`. -/
def hypSpaceToHyperboloid (m : ℕ) :
    HypSpace m ≃ₜ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) where
  toFun x := ⟨hypLift x.ofWithMetric, hypLift_mem_hyperboloid x.ofWithMetric⟩
  invFun p := WithMetric.toWithMetric (hypMetric m) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))).2
  left_inv x := by
    apply WithMetric.ofWithMetric_injective
    rw [WithMetric.ofWithMetric_toWithMetric, hypLift_snd]
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · rw [hypLift_fst, WithMetric.ofWithMetric_toWithMetric, hypTime_def,
        ← TauCeti.Hyperboloid.time_sq p, Real.sqrt_sq (TauCeti.Hyperboloid.time_pos p).le]
    · rw [hypLift_snd, WithMetric.ofWithMetric_toWithMetric]
  continuous_toFun := by
    have heq : (fun x : HypSpace m ↦ hypLift x.ofWithMetric) =
        fun x ↦ (hypTime x.ofWithMetric, x.ofWithMetric) :=
      funext fun x ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
    have hc : Continuous (fun x : HypSpace m ↦ hypLift x.ofWithMetric) := by
      rw [heq]
      exact (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).prodMk
        WithMetric.continuous_ofWithMetric
    exact hc.subtype_mk _
  continuous_invFun := by
    exact WithMetric.continuous_toWithMetric.comp (continuous_snd.comp continuous_subtype_val)

@[simp]
theorem coe_hypSpaceToHyperboloid_apply (m : ℕ) (x : HypSpace m) :
    (hypSpaceToHyperboloid m x : ℝ × EuclideanSpace ℝ (Fin (m + 1))) =
      hypLift x.ofWithMetric := by
  rfl

@[simp]
theorem hypSpaceToHyperboloid_symm_apply (m : ℕ)
    (p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1)))) :
    (hypSpaceToHyperboloid m).symm p =
      WithMetric.toWithMetric (hypMetric m) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))).2 := by
  rfl

theorem coe_hypSpaceToHyperboloid_hypOrigin (m : ℕ) :
    (hypSpaceToHyperboloid m (hypOrigin m) : ℝ × EuclideanSpace ℝ (Fin (m + 1))) = (1, 0) := by
  simp

@[simp]
theorem hyperboloidDist_hypSpaceToHyperboloid (m : ℕ) (x y : HypSpace m) :
    TauCeti.Hyperboloid.hyperboloidDist (hypSpaceToHyperboloid m x) (hypSpaceToHyperboloid m y) =
      hypDist x y := by
  refine Real.cosh_injOn (TauCeti.Hyperboloid.hyperboloidDist_nonneg _ _) (hypDist_nonneg x y) ?_
  rw [TauCeti.Hyperboloid.cosh_hyperboloidDist, coe_hypSpaceToHyperboloid_apply,
    coe_hypSpaceToHyperboloid_apply, cosh_hypDist]

private lemma poincare_toFun_mem_ball {m : ℕ} (x : HypSpace m) :
    (1 + hypTime x.ofWithMetric)⁻¹ • x.ofWithMetric ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  have hden : 0 < 1 + hypTime x.ofWithMetric := by linarith [hypTime_pos x.ofWithMetric]
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
    ← div_eq_inv_mul, div_lt_one hden]
  linarith [norm_lt_hypTime x.ofWithMetric]

private lemma one_sub_norm_sq_pos_of_mem_ball {m : ℕ}
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    0 < 1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ < 1 := mem_ball_zero_iff.mp u.2
  nlinarith [norm_nonneg (u : EuclideanSpace ℝ (Fin (m + 1)))]

/-- Canonical stereographic homeomorphism from `HypSpace m` (`ℍ^{m+1}`) onto the open Euclidean unit
ball `B(0, 1) ⊂ ℝ^{m+1}` (the Poincaré ball model). -/
def poincareBallHomeomorph (m : ℕ) :
    HypSpace m ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 where
  toFun x := ⟨(1 + hypTime x.ofWithMetric)⁻¹ • x.ofWithMetric, poincare_toFun_mem_ball x⟩
  invFun u := WithMetric.toWithMetric (hypMetric m)
    ((2 / (1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) •
      (u : EuclideanSpace ℝ (Fin (m + 1))))
  left_inv x := by
    apply WithMetric.ofWithMetric_injective
    set v := x.ofWithMetric
    have ht : 0 < 1 + hypTime v := by linarith [hypTime_pos v]
    have hsq : hypTime v ^ 2 = 1 + ‖v‖ ^ 2 := hypTime_sq v
    have hnsq : ‖(1 + hypTime v)⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / (1 + hypTime v) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul, div_pow]
    have h1 : 1 - ‖(1 + hypTime v)⁻¹ • v‖ ^ 2 = 2 / (1 + hypTime v) := by
      rw [hnsq]; field_simp [ht.ne']; nlinarith
    change (2 / (1 - ‖(1 + hypTime v)⁻¹ • v‖ ^ 2)) • ((1 + hypTime v)⁻¹ • v) = v
    rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ two_ne_zero, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul]
  right_inv u := by
    apply Subtype.ext
    set w : EuclideanSpace ℝ (Fin (m + 1)) := u.1
    have hden : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball u
    set v : EuclideanSpace ℝ (Fin (m + 1)) := (2 / (1 - ‖w‖ ^ 2)) • w
    have htime : hypTime v = (1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
      rw [hypTime_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
      have hid : 1 + (2 / (1 - ‖w‖ ^ 2)) ^ 2 * ‖w‖ ^ 2 =
          ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ^ 2 := by
        field_simp [hden.ne']; ring
      rw [hid, Real.sqrt_sq (by positivity)]
    change (1 + hypTime v)⁻¹ • v = w
    have h1 : 1 + hypTime v = 2 / (1 - ‖w‖ ^ 2) := by
      rw [htime]; field_simp [hden.ne']; ring
    rw [h1, smul_smul, inv_mul_cancel₀ (div_pos two_pos hden).ne', one_smul]
  continuous_toFun := by
    have hc : Continuous (fun x : HypSpace m ↦
        (1 + hypTime x.ofWithMetric)⁻¹ • x.ofWithMetric) :=
      (((continuous_const.add (contDiff_hypTime.continuous.comp
        WithMetric.continuous_ofWithMetric)).inv₀ fun x ↦
          (by linarith [hypTime_pos x.ofWithMetric] :
            0 < 1 + hypTime x.ofWithMetric).ne').smul WithMetric.continuous_ofWithMetric)
    exact hc.subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (2 / (1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) •
          (u : EuclideanSpace ℝ (Fin (m + 1)))) :=
      (continuous_const.div (continuous_const.sub (continuous_subtype_val.norm.pow 2))
        fun u ↦ (one_sub_norm_sq_pos_of_mem_ball u).ne').smul continuous_subtype_val
    exact WithMetric.continuous_toWithMetric.comp hc

@[simp]
theorem coe_poincareBallHomeomorph_apply (m : ℕ) (x : HypSpace m) :
    (poincareBallHomeomorph m x : EuclideanSpace ℝ (Fin (m + 1))) =
      (1 + hypTime x.ofWithMetric)⁻¹ • x.ofWithMetric := by rfl

@[simp]
theorem poincareBallHomeomorph_symm_apply (m : ℕ)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (poincareBallHomeomorph m).symm u =
      WithMetric.toWithMetric (hypMetric m)
        ((2 / (1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) •
          (u : EuclideanSpace ℝ (Fin (m + 1)))) := by rfl

@[simp]
theorem poincareBallHomeomorph_hypOrigin (m : ℕ) :
    poincareBallHomeomorph m (hypOrigin m) = ⟨0, by simp⟩ := by
  ext; simp

/-- Hyperboloid lift of `(poincareBallHomeomorph m).symm u` in terms of Poincaré coordinates `u`. -/
theorem hypLift_poincareBallHomeomorph_symm (m : ℕ)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    hypLift ((poincareBallHomeomorph m).symm u).ofWithMetric =
      (1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)⁻¹ •
        (1 + ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2,
          (2 : ℝ) • (u : EuclideanSpace ℝ (Fin (m + 1)))) := by
  set w : EuclideanSpace ℝ (Fin (m + 1)) := u.1
  have hden : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball u
  apply Prod.ext
  · rw [hypLift_fst, poincareBallHomeomorph_symm_apply, WithMetric.ofWithMetric_toWithMetric,
      hypTime_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have hid : 1 + (2 / (1 - ‖w‖ ^ 2)) ^ 2 * ‖w‖ ^ 2 =
        ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ^ 2 := by
      field_simp [hden.ne']; ring
    rw [hid, Real.sqrt_sq (by positivity), Prod.smul_fst, smul_eq_mul, div_eq_inv_mul]
  · rw [hypLift_snd, poincareBallHomeomorph_symm_apply, WithMetric.ofWithMetric_toWithMetric,
      Prod.smul_snd, smul_smul, inv_mul_eq_div]

/-- Euclidean norm in the Poincaré ball model equals `tanh (d(0, x) / 2)`. -/
theorem norm_poincareBallHomeomorph_eq_tanh_half (m : ℕ) (x : HypSpace m) :
    ‖(poincareBallHomeomorph m x : EuclideanSpace ℝ (Fin (m + 1)))‖ =
      Real.tanh (hypDist (hypOrigin m) x / 2) := by
  set d := hypDist (hypOrigin m) x
  have htime : hypTime x.ofWithMetric = Real.cosh d := by
    have h := cosh_hypDist_eq (hypOrigin m) x
    simpa [d] using h.symm
  have hnorm : ‖x.ofWithMetric‖ = Real.sinh d := (sinh_hypDist_hypOrigin x).symm
  have hden : 0 < 1 + Real.cosh d := by linarith [Real.cosh_pos d]
  rw [coe_poincareBallHomeomorph_apply, norm_smul, Real.norm_eq_abs, htime, hnorm,
    abs_of_pos (inv_pos.mpr hden), ← div_eq_inv_mul]
  have hd : d = 2 * (d / 2) := by ring
  have hs : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
    conv_lhs => rw [hd, Real.sinh_two_mul]
  have hc : 1 + Real.cosh d = 2 * Real.cosh (d / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (d / 2)
    have hcs := Real.cosh_sq_sub_sinh_sq (d / 2)
    rw [← hd] at h2; linarith
  rw [hs, hc, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (d / 2)).ne']

/-- Hyperbolic distance from the origin in Poincaré ball coordinates equals `2 artanh ‖u‖`. -/
theorem hypDist_hypOrigin_poincareBallHomeomorph_symm (m : ℕ)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    hypDist (hypOrigin m) ((poincareBallHomeomorph m).symm u) =
      2 * Real.artanh ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
  have h := norm_poincareBallHomeomorph_eq_tanh_half m ((poincareBallHomeomorph m).symm u)
  rw [(poincareBallHomeomorph m).apply_symm_apply] at h
  have key := congrArg Real.artanh h
  rw [Real.artanh_tanh] at key
  linarith

/-- **Hyperbolic polar integration formula** (lower Lebesgue integral, angular-outer order):
for any basepoint `u ∈ ℍ^{m+1}`, `∫⁻ x, F x dx = ∫⁻ ω ∈ S^m, ∫⁻ t > 0, F(exp_u(t ω))
sinh^m t dt dω`. -/
theorem lintegral_hypSpace_polar {m : ℕ} (u : HypSpace m) {F : HypSpace m → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        (∫⁻ t in Set.Ioi (0 : ℝ),
          F (hypPolarAt u t ω) * ENNReal.ofReal (Real.sinh t ^ m))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  let μr := ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
    (fun t ↦ ENNReal.ofReal (Real.sinh t ^ m))
  have : SFinite μr := inferInstance
  have hΦ : Measurable (fun p : ℝ × S ↦ hypPolarAt u p.1 p.2) :=
    (contMDiff_hypPolarAt u).continuous.measurable
  have hd : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.sinh t ^ m)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_sinh.pow m)).measurable
  rw [← map_hypPolarAt_eq_riemannianVolume u, lintegral_map hF hΦ]
  rw [lintegral_prod_symm (fun p : ℝ × S ↦ F (hypPolarAt u p.1 p.2))
    (hF.comp hΦ).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only
  refine (lintegral_withDensity_eq_lintegral_mul₀' hd.aemeasurable
    (hF.comp (hΦ.comp (measurable_id.prodMk measurable_const))).aemeasurable).trans ?_
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- **Hyperbolic polar integration formula** (Bochner integral, general Banach-space target):
for `f : HypSpace m → E` integrable on `ℍ^{m+1}` and any pole `u ∈ ℍ^{m+1}`,
`∫ x, f x dx = ∫ ω ∈ S^m, ∫ t > 0, sinh^m t • f (hypPolarAt u t ω) dt dω`. -/
theorem integral_hypSpace_polar {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : HypSpace m) {f : HypSpace m → E}
    (hf : Integrable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m))) :
    ∫ x, f x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        (∫ t in Set.Ioi (0 : ℝ), Real.sinh t ^ m • f (hypPolarAt u t ω))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  let μr := ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
    (fun t ↦ ENNReal.ofReal (Real.sinh t ^ m))
  have : SFinite μr := inferInstance
  have hΦ : Measurable (fun p : ℝ × S ↦ hypPolarAt u p.1 p.2) :=
    (contMDiff_hypPolarAt u).continuous.measurable
  have hd : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.sinh t ^ m)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_sinh.pow m)).measurable
  rw [← map_hypPolarAt_eq_riemannianVolume u] at hf ⊢
  rw [integral_map hΦ.aemeasurable hf.aestronglyMeasurable,
    integral_prod_symm (fun p : ℝ × S ↦ f (hypPolarAt u p.1 p.2))
      ((integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).1 hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg (Real.sinh_pos_iff.mpr ht).le m)]

/-- Complex-valued polar decomposition on `ℍ^{m+1}`. -/
theorem integral_hypSpace_polar_complex {m : ℕ} (u : HypSpace m) {f : HypSpace m → ℂ}
    (hf : Integrable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m))) :
    ∫ x, f x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        (∫ t in Set.Ioi (0 : ℝ), f (hypPolarAt u t ω) * (Real.sinh t ^ m : ℂ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  rw [integral_hypSpace_polar u hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
  rw [Complex.real_smul, mul_comm]; push_cast; rfl

/-! ### 3. Totally Geodesic Submanifolds, `Ξ_k(ℍ^{m+1})`, and Foot of the Perpendicular -/

/-- A subset `S ⊆ ℍ^{m+1}` is **totally geodesic** if every complete Riemannian geodesic curve in
`ℍ^{m+1}` passing through two distinct points of `S` lies entirely in `S`. -/
def IsTotallyGeodesic {m : ℕ} (S : Set (HypSpace m)) : Prop :=
  ∀ ⦃γ : ℝ → HypSpace m⦄, IsGeodesicCurve (𝓡 (m + 1)) γ →
    ∀ ⦃s t : ℝ⦄, γ s ≠ γ t → γ s ∈ S → γ t ∈ S → ∀ u : ℝ, γ u ∈ S

theorem isTotallyGeodesic_def {m : ℕ} (S : Set (HypSpace m)) :
    IsTotallyGeodesic S ↔ ∀ ⦃γ : ℝ → HypSpace m⦄, IsGeodesicCurve (𝓡 (m + 1)) γ →
      ∀ ⦃s t : ℝ⦄, γ s ≠ γ t → γ s ∈ S → γ t ∈ S → ∀ u : ℝ, γ u ∈ S := by rfl

/-- Every ambient geodesic `γ` of `HypSpace m` lies in a 2-plane `span {p₀, w₀}` in `ℝ × ℝ^{m+1}`
with `hypLift (γ u) = cosh (c * u) • p₀ + sinh (c * u) • w₀`. -/
private theorem hypLift_geodesic_eq {m : ℕ} {γ : ℝ → HypSpace m}
    (hγ : IsGeodesicCurve (𝓡 (m + 1)) γ) :
    ∃ (p₀ w₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ),
      ∀ u : ℝ, hypLift (γ u).ofWithMetric =
        Real.cosh (c * u) • p₀ + Real.sinh (c * u) • w₀ := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  let _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  obtain ⟨A, hA⟩ := LorentzGroup.exists_smul_hypOrigin_eq (γ 0)
  let η : ℝ → HypSpace m := fun u ↦ A⁻¹ • γ u
  have hη_geod : IsGeodesicCurve (𝓡 (m + 1)) η := by
    have hcomp : η = ⇑A⁻¹.toIsom ∘ γ := funext fun u ↦ (LorentzGroup.toIsom_apply A⁻¹ (γ u)).symm
    rw [hcomp]
    exact A⁻¹.toIsom.isGeodesicCurve_comp_iff.mpr hγ
  have hη0 : η 0 = hypOrigin m := by simp [η, ← hA]
  let v₀ : TangentSpace (𝓡 (m + 1)) (hypOrigin m) :=
    hη0 ▸ curveVelocity (𝓡 (m + 1)) η 0
  have hfrom : IsGeodesicCurveOnFrom (𝓡 (m + 1)) η Set.univ (hypOrigin m) v₀ := by
    refine ⟨isGeodesicCurveOn_univ.mpr hη_geod, mem_univ 0, ?_⟩
    rw [curveVelocityWithin_univ]
    refine TotalSpace.ext hη0 ?_
    dsimp only [v₀]
    exact (eqRec_heq hη0 (curveVelocity (𝓡 (m + 1)) η 0)).symm
  have hη_eq : ∀ u : ℝ, η u = riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) (u • v₀) := by
    intro u
    rw [riemannianExp_smul, hfrom.eq_maximalGeodesic_of_univ u]
  set vE : EuclideanSpace ℝ (Fin (m + 1)) := tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v₀
  by_cases hvE : vE = 0
  · refine ⟨A (1, 0), 0, 0, fun u ↦ ?_⟩
    have hγu : γ u = A • η u := by simp [η]
    have hηu : η u = hypOrigin m := by
      rw [hη_eq u, riemannianExp_hypOrigin, map_smul]
      apply WithMetric.ofWithMetric_injective
      rw [WithMetric.ofWithMetric_toWithMetric, ofWithMetric_hypOrigin]
      change (if u • vE = 0 then 0 else _) = 0
      simp [hvE]
    rw [hγu, hηu, LorentzGroup.hypLift_smul]
    simp
  · set c := ‖vE‖
    have hc : 0 < c := norm_pos_iff.mpr hvE
    let ω : EuclideanSpace ℝ (Fin (m + 1)) := c⁻¹ • vE
    have hω_def : ω = c⁻¹ • vE := rfl
    have hω : ‖ω‖ = 1 := by
      rw [hω_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
    refine ⟨A (1, 0), A (0, ω), c, fun u ↦ ?_⟩
    have hγu : γ u = A • η u := by simp [η]
    have hηu : (η u).ofWithMetric = Real.sinh (c * u) • ω := by
      rw [hη_eq u, riemannianExp_hypOrigin, map_smul]
      change (WithMetric.toWithMetric (hypMetric m)
        (if u • vE = 0 then 0 else (Real.sinh ‖u • vE‖ / ‖u • vE‖) • (u • vE))).ofWithMetric = _
      rw [WithMetric.ofWithMetric_toWithMetric]
      by_cases hu : u = 0
      · subst hu; simp
      · have hne : u • vE ≠ 0 := smul_ne_zero hu hvE
        split_ifs with h0
        · exact absurd h0 hne
        · rw [norm_smul, Real.norm_eq_abs]
          rcases lt_or_gt_of_ne hu with huneg | hupos
          · rw [abs_of_neg huneg, show -u * c = -(c * u) by ring, Real.sinh_neg, smul_smul,
              hω_def, smul_smul]
            congr 1; field_simp [hu, hc.ne']
          · rw [abs_of_pos hupos, show u * c = c * u by ring, smul_smul, hω_def, smul_smul]
            congr 1; field_simp [hu, hc.ne']
    have htime : hypTime (η u).ofWithMetric = Real.cosh (c * u) := by
      rw [hηu, hypTime_def, norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs]
      have hid : 1 + Real.sinh (c * u) ^ 2 = Real.cosh (c * u) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (c * u)]
      rw [hid, Real.sqrt_sq (Real.cosh_pos _).le]
    have hlift : hypLift (η u).ofWithMetric =
        Real.cosh (c * u) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) +
          Real.sinh (c * u) • ((0 : ℝ), ω) := by
      apply Prod.ext
      · rw [hypLift_fst, htime]; simp
      · rw [hypLift_snd, hηu]; simp
    rw [hγu, LorentzGroup.hypLift_smul, hlift, map_add, map_smul, map_smul]

/-- The space `Ξ_k(ℍ^{m+1})` of `k`-dimensional totally geodesic submanifolds of `ℍ^{m+1}`,
modeled canonically as `(k + 1)`-dimensional timelike linear subspaces of `ℝ × ℝ^{m+1}`. -/
abbrev XiK (m k : ℕ) : Type :=
  {W : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1))) //
    Module.finrank ℝ W = k + 1 ∧ TauCeti.Hyperboloid.IsTimelikeSubspace W}

/-- Underlying subset `ξ ⊆ ℍ^{m+1}` of a `k`-dimensional totally geodesic submanifold
`ξ ∈ Ξ_k(ℍ^{m+1})`. -/
def xiKSet {m k : ℕ} (ξ : XiK m k) : Set (HypSpace m) :=
  {x : HypSpace m | hypLift x.ofWithMetric ∈ ξ.1}

@[simp]
theorem mem_xiKSet_iff {m k : ℕ} {ξ : XiK m k} {x : HypSpace m} :
    x ∈ xiKSet ξ ↔ hypLift x.ofWithMetric ∈ ξ.1 := by rfl

theorem isClosed_xiKSet {m k : ℕ} (ξ : XiK m k) : IsClosed (xiKSet ξ) := by
  have heq : (fun x : HypSpace m ↦ hypLift x.ofWithMetric) =
      fun x ↦ (hypTime x.ofWithMetric, x.ofWithMetric) :=
    funext fun x ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
  have hc : Continuous (fun x : HypSpace m ↦ hypLift x.ofWithMetric) := by
    rw [heq]
    exact (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).prodMk
      WithMetric.continuous_ofWithMetric
  exact ξ.1.isClosed_of_finiteDimensional.preimage hc

/-- Every `ξ ∈ Ξ_k(ℍ^{m+1})` is totally geodesic in `ℍ^{m+1}`. -/
theorem isTotallyGeodesic_xiKSet {m k : ℕ} (ξ : XiK m k) : IsTotallyGeodesic (xiKSet ξ) := by
  intro γ hγ s t hne hs ht u
  obtain ⟨p₀, w₀, c, hform⟩ := hypLift_geodesic_eq hγ
  have hst : c * s ≠ c * t := by
    intro heq; apply hne; apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
    rw [coe_hypSpaceToHyperboloid_apply, coe_hypSpaceToHyperboloid_apply, hform s, hform t, heq]
  have hdet :
      Real.cosh (c * s) * Real.sinh (c * t) - Real.cosh (c * t) * Real.sinh (c * s) ≠ 0 := by
    have hsub := Real.sinh_sub (c * t) (c * s)
    have hct : c * t - c * s ≠ 0 := sub_ne_zero.mpr hst.symm
    have hs0 : Real.sinh (c * t - c * s) ≠ 0 := by
      intro h0
      have := Real.sinh_strictMono.injective (h0.trans Real.sinh_zero.symm)
      exact hct this
    intro h0; exact hs0 (by linarith)
  let vs := hypLift (γ s).ofWithMetric
  let vt := hypLift (γ t).ofWithMetric
  have hvs : vs = Real.cosh (c * s) • p₀ + Real.sinh (c * s) • w₀ := hform s
  have hvt : vt = Real.cosh (c * t) • p₀ + Real.sinh (c * t) • w₀ := hform t
  have hp₀ : p₀ = (Real.cosh (c * s) * Real.sinh (c * t) -
      Real.cosh (c * t) * Real.sinh (c * s))⁻¹ •
        (Real.sinh (c * t) • vs - Real.sinh (c * s) • vt) := by
    rw [hvs, hvt]; apply Prod.ext
    · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]; field_simp [hdet]; ring
    · ext i; simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; field_simp [hdet]; ring
  have hw₀ : w₀ = (Real.cosh (c * s) * Real.sinh (c * t) -
      Real.cosh (c * t) * Real.sinh (c * s))⁻¹ •
        (Real.cosh (c * s) • vt - Real.cosh (c * t) • vs) := by
    rw [hvs, hvt]; apply Prod.ext
    · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]; field_simp [hdet]; ring
    · ext i; simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; field_simp [hdet]; ring
  have hp_mem : p₀ ∈ ξ.1 := by
    rw [hp₀]; exact ξ.1.smul_mem _ (ξ.1.sub_mem (ξ.1.smul_mem _ hs) (ξ.1.smul_mem _ ht))
  have hw_mem : w₀ ∈ ξ.1 := by
    rw [hw₀]; exact ξ.1.smul_mem _ (ξ.1.sub_mem (ξ.1.smul_mem _ ht) (ξ.1.smul_mem _ hs))
  rw [mem_xiKSet_iff, hform u]
  exact ξ.1.add_mem (ξ.1.smul_mem _ hp_mem) (ξ.1.smul_mem _ hw_mem)

private lemma hypLift_mem_hyperboloidRadius_one {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hypLift x ∈ TauCeti.Hyperboloid.hyperboloidRadius (EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  have h := mem_hyperboloid.mp (hypLift_mem_hyperboloid x)
  rw [TauCeti.Hyperboloid.mem_hyperboloidRadius_iff, lorentzForm_self, neg_inj, one_pow]
  exact ⟨h.1, h.2⟩

/-- Map from `HypSpace m` to `TauCeti.Hyperboloid.hyperboloidRadius ℝ^{m+1} 1`. -/
def hypSpaceToHyperboloidRadius (m : ℕ) (x : HypSpace m) :
    TauCeti.Hyperboloid.hyperboloidRadius (EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨hypLift x.ofWithMetric, hypLift_mem_hyperboloidRadius_one x.ofWithMetric⟩

private lemma image_hypSpaceToHyperboloidRadius_xiKSet {m k : ℕ} (ξ : XiK m k) :
    hypSpaceToHyperboloidRadius m '' xiKSet ξ =
      {p : TauCeti.Hyperboloid.hyperboloidRadius (EuclideanSpace ℝ (Fin (m + 1))) 1 |
        (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ∈ ξ.1} := by
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hp
    have hmem : (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) := by
      have hp' := TauCeti.Hyperboloid.mem_hyperboloidRadius_iff.mp p.2
      rw [lorentzForm_self, neg_inj, one_pow] at hp'
      exact mem_hyperboloid.mpr hp'
    refine ⟨(hypSpaceToHyperboloid m).symm ⟨p.1, hmem⟩, ?_, ?_⟩
    · rw [mem_xiKSet_iff, ← coe_hypSpaceToHyperboloid_apply,
        (hypSpaceToHyperboloid m).apply_symm_apply]
      exact hp
    · apply Subtype.ext
      change hypLift ((hypSpaceToHyperboloid m).symm ⟨p.1, hmem⟩).ofWithMetric = p.1
      rw [← coe_hypSpaceToHyperboloid_apply, (hypSpaceToHyperboloid m).apply_symm_apply]

/-- Hyperboloid-model description: the image of `xiKSet ξ` in `hyperboloidRadius ℝ^{m+1} 1` is a
`k`-dimensional hyperboloid subspace `IsHyperboloidSubspace 1 k`. -/
theorem isHyperboloidSubspace_image_xiKSet {m k : ℕ} (ξ : XiK m k) :
    TauCeti.Hyperboloid.IsHyperboloidSubspace 1 k
      (hypSpaceToHyperboloidRadius m '' xiKSet ξ) := by
  rw [TauCeti.Hyperboloid.isHyperboloidSubspace_iff]
  exact ⟨ξ.1, ξ.2.1, ξ.2.2, image_hypSpaceToHyperboloidRadius_xiKSet ξ⟩

/-- Conversely, every `k`-dimensional hyperboloid subspace in `hyperboloidRadius ℝ^{m+1} 1` arises
from an element of `XiK m k`. -/
theorem exists_xiK_of_isHyperboloidSubspace {m k : ℕ}
    {S : Set (TauCeti.Hyperboloid.hyperboloidRadius (EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hS : TauCeti.Hyperboloid.IsHyperboloidSubspace 1 k S) :
    ∃ ξ : XiK m k, hypSpaceToHyperboloidRadius m '' xiKSet ξ = S := by
  rw [TauCeti.Hyperboloid.isHyperboloidSubspace_iff] at hS
  obtain ⟨W, hdim, htime, rfl⟩ := hS
  exact ⟨⟨W, hdim, htime⟩, image_hypSpaceToHyperboloidRadius_xiKSet ⟨W, hdim, htime⟩⟩

/-- Two elements of `XiK m k` with the same underlying point set in `HypSpace m` are equal. -/
theorem xiKSet_injective {m k : ℕ} : Function.Injective (xiKSet (m := m) (k := k)) := by
  intro ξ₁ ξ₂ h
  apply Subtype.ext
  have himg : Subtype.val '' (hypSpaceToHyperboloidRadius m '' xiKSet ξ₁) =
      Subtype.val '' (hypSpaceToHyperboloidRadius m '' xiKSet ξ₂) := by rw [h]
  rw [image_hypSpaceToHyperboloidRadius_xiKSet ξ₁,
    image_hypSpaceToHyperboloidRadius_xiKSet ξ₂] at himg
  rw [← TauCeti.Hyperboloid.span_hyperboloidRadius_inter zero_lt_one ξ₁.2.2, himg,
    TauCeti.Hyperboloid.span_hyperboloidRadius_inter zero_lt_one ξ₂.2.2]

/-- Action of the orthochronous Lorentz isometry group `LorentzGroup m` on `Ξ_k(ℍ^{m+1})`. -/
def lorentzActXiK {m k : ℕ} (A : LorentzGroup m) (ξ : XiK m k) : XiK m k :=
  ⟨ξ.1.map A.toLinearEquiv.toLinearMap,
    (ξ.1.equivMapOfInjective _ A.toLinearEquiv.injective).finrank_eq.symm.trans ξ.2.1,
    TauCeti.Hyperboloid.isTimelikeSubspace_iff.mpr <| by
      obtain ⟨v, hv, hneg⟩ := TauCeti.Hyperboloid.isTimelikeSubspace_iff.mp ξ.2.2
      exact ⟨A v, Submodule.mem_map_of_mem hv, by rwa [A.map_lorentzForm]⟩⟩

@[simp]
theorem coe_lorentzActXiK {m k : ℕ} (A : LorentzGroup m) (ξ : XiK m k) :
    (lorentzActXiK A ξ).1 = ξ.1.map A.toLinearEquiv.toLinearMap := by rfl

@[simp]
theorem lorentzActXiK_one {m k : ℕ} (ξ : XiK m k) : lorentzActXiK 1 ξ = ξ := by
  apply Subtype.ext; ext v
  simp only [coe_lorentzActXiK, Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hv ↦ ⟨v, hv, by simp⟩⟩

@[simp]
theorem lorentzActXiK_mul {m k : ℕ} (A B : LorentzGroup m) (ξ : XiK m k) :
    lorentzActXiK (A * B) ξ = lorentzActXiK A (lorentzActXiK B ξ) := by
  apply Subtype.ext; ext v
  simp only [coe_lorentzActXiK, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨B w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem mem_xiKSet_lorentzActXiK {m k : ℕ} (A : LorentzGroup m) (ξ : XiK m k) (x : HypSpace m) :
    x ∈ xiKSet (lorentzActXiK A ξ) ↔ A⁻¹ • x ∈ xiKSet ξ := by
  rw [mem_xiKSet_iff, mem_xiKSet_iff, coe_lorentzActXiK, LorentzGroup.hypLift_smul]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hAw : A⁻¹ (hypLift x.ofWithMetric) = w := by
      simpa using congrArg (fun u ↦ A⁻¹ u) heq.symm
    rwa [hAw]
  · intro h
    exact ⟨A⁻¹ (hypLift x.ofWithMetric), h, LorentzGroup.apply_inv_apply A _⟩

theorem xiKSet_lorentzActXiK {m k : ℕ} (A : LorentzGroup m) (ξ : XiK m k) :
    xiKSet (lorentzActXiK A ξ) = (fun x ↦ A • x) '' xiKSet ξ := by
  ext x; rw [mem_xiKSet_lorentzActXiK]
  exact ⟨fun h ↦ ⟨A⁻¹ • x, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

/-- Action of the Euclidean orthogonal group `O(m + 1)` on `Ξ_k(ℍ^{m+1})`, fixing the origin. -/
def orthActXiK {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) : XiK m k :=
  lorentzActXiK
    (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)) ξ

theorem orthActXiK_def {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    orthActXiK Q ξ =
      lorentzActXiK
        (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)) ξ := by rfl

/-! #### Horizontal Slice, Canonical Center Direction `z_ξ`, and Foot of the Perpendicular -/

/-- The `k`-dimensional spatial slice `{v ∈ ℝ^{m+1} | (0, v) ∈ ξ.1}` of `ξ ∈ Ξ_k(ℍ^{m+1})`. -/
def xiKSlice {m k : ℕ} (ξ : XiK m k) : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  ξ.1.comap (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))

@[simp]
theorem mem_xiKSlice_iff {m k : ℕ} {ξ : XiK m k} {v : EuclideanSpace ℝ (Fin (m + 1))} :
    v ∈ xiKSlice ξ ↔ ((0 : ℝ), v) ∈ ξ.1 := by rfl

theorem finrank_xiKSlice {m k : ℕ} (ξ : XiK m k) : Module.finrank ℝ (xiKSlice ξ) = k := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let f : ξ.1 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ E).comp ξ.1.subtype
  obtain ⟨v, hvW, hneg⟩ := TauCeti.Hyperboloid.isTimelikeSubspace_iff.mp ξ.2.2
  have hv1 : v.1 ≠ 0 := by
    intro h0
    rw [lorentzForm_apply, h0, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at hneg
    linarith [sq_nonneg ‖v.2‖]
  have hsurj : Function.Surjective f := fun r ↦
    ⟨⟨(r / v.1) • v, ξ.1.smul_mem _ hvW⟩, by simp [f, div_mul_cancel₀ r hv1]⟩
  have hrange : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  let e : LinearMap.ker f ≃ₗ[ℝ] xiKSlice ξ :=
    { toFun := fun x ↦ ⟨x.1.1.2, by
        have hx0 : x.1.1.1 = 0 := x.2
        have hpair : ((0 : ℝ), x.1.1.2) = x.1.1 := Prod.ext hx0.symm rfl
        rw [mem_xiKSlice_iff, hpair]; exact x.1.2⟩
      invFun := fun y ↦ ⟨⟨(0, y.1), y.2⟩, rfl⟩
      left_inv := fun x ↦ by ext1; ext1; exact Prod.ext x.2.symm rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, e.finrank_eq, ξ.2.1] at h
  omega

private theorem existsUnique_xiKNormalCoord {m k : ℕ} (ξ : XiK m k) :
    ∃! z : EuclideanSpace ℝ (Fin (m + 1)), ((1 : ℝ), z) ∈ ξ.1 ∧ z ∈ (xiKSlice ξ)ᗮ := by
  obtain ⟨v, hvW, hneg⟩ := TauCeti.Hyperboloid.isTimelikeSubspace_iff.mp ξ.2.2
  have hv1 : v.1 ≠ 0 := by
    intro h0
    rw [lorentzForm_apply, h0, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at hneg
    linarith [sq_nonneg ‖v.2‖]
  let w : ℝ × EuclideanSpace ℝ (Fin (m + 1)) := v.1⁻¹ • v
  have hwW : w ∈ ξ.1 := ξ.1.smul_mem _ hvW
  have hw1 : w.1 = 1 := inv_mul_cancel₀ hv1
  let P := (xiKSlice ξ).starProjection
  let z := P.orthCompl w.2
  have hz_orth : z ∈ (xiKSlice ξ)ᗮ := by
    change w.2 - P w.2 ∈ (xiKSlice ξ)ᗮ
    exact Submodule.sub_starProjection_mem_orthogonal w.2
  have hz_mem : ((1 : ℝ), z) ∈ ξ.1 := by
    have hP_mem : P w.2 ∈ xiKSlice ξ := by
      rw [← Submodule.range_starProjection (xiKSlice ξ)]
      exact ⟨w.2, rfl⟩
    have hPw : ((0 : ℝ), P w.2) ∈ ξ.1 := mem_xiKSlice_iff.mp hP_mem
    have hw_eq : ((1 : ℝ), z) = w - ((0 : ℝ), P w.2) :=
      Prod.ext (by simp [hw1]) (by simp [z])
    rw [hw_eq]
    exact ξ.1.sub_mem hwW hPw
  refine ⟨z, ⟨hz_mem, hz_orth⟩, fun z' ⟨hz'1, hz'2⟩ ↦ ?_⟩
  have hdiff_slice : z' - z ∈ xiKSlice ξ := by
    rw [mem_xiKSlice_iff]
    have heq : ((0 : ℝ), z' - z) = ((1 : ℝ), z') - ((1 : ℝ), z) := by ext <;> simp
    rw [heq]; exact ξ.1.sub_mem hz'1 hz_mem
  have hdiff_orth : z' - z ∈ (xiKSlice ξ)ᗮ := (xiKSlice ξ)ᗮ.sub_mem hz'2 hz_orth
  have hzero : z' - z = 0 :=
    Submodule.mem_bot ℝ |>.mp (by
      rw [← Submodule.inf_orthogonal_eq_bot (xiKSlice ξ)]
      exact ⟨hdiff_slice, hdiff_orth⟩)
  exact sub_eq_zero.mp hzero

private def xiKNormalCoord {m k : ℕ} (ξ : XiK m k) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (existsUnique_xiKNormalCoord ξ).choose

private lemma xiKNormalCoord_mem {m k : ℕ} (ξ : XiK m k) :
    ((1 : ℝ), xiKNormalCoord ξ) ∈ ξ.1 :=
  (existsUnique_xiKNormalCoord ξ).choose_spec.1.1

private lemma xiKNormalCoord_orth {m k : ℕ} (ξ : XiK m k) :
    xiKNormalCoord ξ ∈ (xiKSlice ξ)ᗮ :=
  (existsUnique_xiKNormalCoord ξ).choose_spec.1.2

private lemma eq_xiKNormalCoord_of_mem {m k : ℕ} {ξ : XiK m k}
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz1 : ((1 : ℝ), z) ∈ ξ.1)
    (hz2 : z ∈ (xiKSlice ξ)ᗮ) : z = xiKNormalCoord ξ :=
  (existsUnique_xiKNormalCoord ξ).choose_spec.2 z ⟨hz1, hz2⟩

private lemma xiK_decomp {m k : ℕ} {ξ : XiK m k} {w : ℝ × EuclideanSpace ℝ (Fin (m + 1))}
    (hw : w ∈ ξ.1) :
    w.2 - w.1 • xiKNormalCoord ξ ∈ xiKSlice ξ := by
  rw [mem_xiKSlice_iff]
  have heq : ((0 : ℝ), w.2 - w.1 • xiKNormalCoord ξ) =
      w - w.1 • ((1 : ℝ), xiKNormalCoord ξ) := by ext <;> simp
  rw [heq]
  exact ξ.1.sub_mem hw (ξ.1.smul_mem _ (xiKNormalCoord_mem ξ))

private lemma norm_xiKNormalCoord_lt_one {m k : ℕ} (ξ : XiK m k) :
    ‖xiKNormalCoord ξ‖ < 1 := by
  obtain ⟨w, hw, hneg⟩ := TauCeti.Hyperboloid.isTimelikeSubspace_iff.mp ξ.2.2
  set z := xiKNormalCoord ξ
  set u := w.2 - w.1 • z
  have hu : u ∈ xiKSlice ξ := xiK_decomp hw
  have horth : ⟪z, u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' (xiKSlice ξ) z).mp (xiKNormalCoord_orth ξ) u hu
  have horth' : ⟪u, z⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hw2 : w.2 = w.1 • z + u := by simp [u]
  have hlor : lorentzForm w w = w.1 ^ 2 * (‖z‖ ^ 2 - 1) + ‖u‖ ^ 2 := by
    rw [lorentzForm_apply, hw2, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, horth, horth']
    ring
  rw [hlor] at hneg
  have hsq : ‖z‖ ^ 2 < 1 := by
    by_contra hge; push Not at hge
    have : 0 ≤ w.1 ^ 2 * (‖z‖ ^ 2 - 1) + ‖u‖ ^ 2 :=
      add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg z]

private lemma one_sub_norm_xiKNormalCoord_sq_pos {m k : ℕ} (ξ : XiK m k) :
    0 < 1 - ‖xiKNormalCoord ξ‖ ^ 2 := by
  have h := norm_xiKNormalCoord_lt_one ξ
  nlinarith [norm_nonneg (xiKNormalCoord ξ)]

/-- Unique foot of the perpendicular `u_ξ ∈ ξ` from the hyperbolic origin `hypOrigin m` onto
`ξ ∈ Ξ_k(ℍ^{m+1})`. -/
def originFoot {m k : ℕ} (ξ : XiK m k) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m)
    ((Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2))⁻¹ • xiKNormalCoord ξ)

private lemma hypTime_originFoot {m k : ℕ} (ξ : XiK m k) :
    hypTime (originFoot ξ).ofWithMetric = (Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2))⁻¹ := by
  have hpos := one_sub_norm_xiKNormalCoord_sq_pos ξ
  have hspos : 0 < Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [originFoot, WithMetric.ofWithMetric_toWithMetric, hypTime_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hspos), mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  have hid : 1 + (1 - ‖xiKNormalCoord ξ‖ ^ 2)⁻¹ * ‖xiKNormalCoord ξ‖ ^ 2 =
      ((Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  rw [hid, Real.sqrt_sq (inv_pos.mpr hspos).le]

private lemma hypLift_originFoot {m k : ℕ} (ξ : XiK m k) :
    hypLift (originFoot ξ).ofWithMetric =
      (Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2))⁻¹ • ((1 : ℝ), xiKNormalCoord ξ) := by
  apply Prod.ext
  · rw [hypLift_fst, hypTime_originFoot, Prod.smul_fst, smul_eq_mul, mul_one]
  · rw [hypLift_snd]; rfl

theorem originFoot_mem_xiKSet {m k : ℕ} (ξ : XiK m k) : originFoot ξ ∈ xiKSet ξ := by
  rw [mem_xiKSet_iff, hypLift_originFoot]
  exact ξ.1.smul_mem _ (xiKNormalCoord_mem ξ)

theorem xiKSet_nonempty {m k : ℕ} (ξ : XiK m k) : (xiKSet ξ).Nonempty :=
  ⟨originFoot ξ, originFoot_mem_xiKSet ξ⟩

/-- Hyperbolic distance `d(0, ξ)` from `hypOrigin m` to `ξ ∈ Ξ_k(ℍ^{m+1})`. -/
def distOriginXiK {m k : ℕ} (ξ : XiK m k) : ℝ :=
  hypDist (hypOrigin m) (originFoot ξ)

theorem distOriginXiK_def {m k : ℕ} (ξ : XiK m k) :
    distOriginXiK ξ = hypDist (hypOrigin m) (originFoot ξ) := by rfl

theorem distOriginXiK_nonneg {m k : ℕ} (ξ : XiK m k) : 0 ≤ distOriginXiK ξ :=
  hypDist_nonneg _ _

private lemma cosh_distOriginXiK_eq_inv_sqrt {m k : ℕ} (ξ : XiK m k) :
    Real.cosh (distOriginXiK ξ) = (Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2))⁻¹ := by
  rw [distOriginXiK_def, cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul,
    inner_zero_left, sub_zero, hypTime_originFoot]

private lemma tanh_distOriginXiK_eq_norm {m k : ℕ} (ξ : XiK m k) :
    Real.tanh (distOriginXiK ξ) = ‖xiKNormalCoord ξ‖ := by
  have hpos := one_sub_norm_xiKNormalCoord_sq_pos ξ
  have hspos : 0 < Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [Real.tanh_eq_sinh_div_cosh, distOriginXiK_def, sinh_hypDist_hypOrigin, ← distOriginXiK_def,
    cosh_distOriginXiK_eq_inv_sqrt, originFoot, WithMetric.ofWithMetric_toWithMetric, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), div_eq_mul_inv, inv_inv,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]

/-- **Right-angled hyperbolic Pythagorean law at the origin**: for every `x ∈ ξ`,
`cosh d(0, x) = cosh d(0, ξ) * cosh d(u_ξ, x)`. -/
theorem cosh_hypDist_origin_eq_cosh_distOriginXiK_mul {m k : ℕ} (ξ : XiK m k)
    {x : HypSpace m} (hx : x ∈ xiKSet ξ) :
    Real.cosh (hypDist (hypOrigin m) x) =
      Real.cosh (distOriginXiK ξ) * Real.cosh (hypDist (originFoot ξ) x) := by
  set z := xiKNormalCoord ξ
  set s := (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹
  set t := hypTime x.ofWithMetric
  have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_xiKNormalCoord_sq_pos ξ
  set u := x.ofWithMetric - t • z
  have hu : u ∈ xiKSlice ξ := by
    have h1 := xiK_decomp (ξ := ξ) (w := hypLift x.ofWithMetric) hx
    rwa [hypLift_fst, hypLift_snd] at h1
  have horth : ⟪z, u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' (xiKSlice ξ) z).mp (xiKNormalCoord_orth ξ) u hu
  have hx_eq : x.ofWithMetric = t • z + u := by simp [u]
  have ht0 : Real.cosh (hypDist (hypOrigin m) x) = t := by
    rw [cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul, inner_zero_left, sub_zero]
  have hc1 : Real.cosh (distOriginXiK ξ) = s := cosh_distOriginXiK_eq_inv_sqrt ξ
  have hc2 : Real.cosh (hypDist (originFoot ξ) x) = s * t * (1 - ‖z‖ ^ 2) := by
    rw [cosh_hypDist_eq, hypTime_originFoot]
    change s * t - ⟪s • z, x.ofWithMetric⟫_ℝ = s * t * (1 - ‖z‖ ^ 2)
    rw [hx_eq, inner_add_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_smul_left, horth]
    simp only [conj_trivial]
    ring
  rw [ht0, hc1, hc2]
  have hs2 : s ^ 2 * (1 - ‖z‖ ^ 2) = 1 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  linear_combination -t * hs2

private lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a ≤ Real.cosh b ↔ a ≤ b :=
  Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)

/-- `originFoot ξ` minimizes `hypDist (hypOrigin m) ·` over `xiKSet ξ`. -/
theorem distOriginXiK_le_hypDist {m k : ℕ} (ξ : XiK m k) {x : HypSpace m} (hx : x ∈ xiKSet ξ) :
    distOriginXiK ξ ≤ hypDist (hypOrigin m) x := by
  rw [← cosh_le_cosh_of_nonneg (distOriginXiK_nonneg ξ) (hypDist_nonneg _ _),
    cosh_hypDist_origin_eq_cosh_distOriginXiK_mul ξ hx]
  exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)

theorem hypDist_origin_eq_distOriginXiK_iff {m k : ℕ} (ξ : XiK m k) {x : HypSpace m}
    (hx : x ∈ xiKSet ξ) :
    hypDist (hypOrigin m) x = distOriginXiK ξ ↔ x = originFoot ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hcosh := cosh_hypDist_origin_eq_cosh_distOriginXiK_mul ξ hx
  rw [h] at hcosh
  have hc1 : Real.cosh (hypDist (originFoot ξ) x) = 1 :=
    mul_left_cancel₀ (Real.cosh_pos (distOriginXiK ξ)).ne' (by linarith)
  have hd0 : hypDist (originFoot ξ) x = 0 :=
    Real.cosh_injOn (hypDist_nonneg _ _) le_rfl (hc1.trans Real.cosh_zero.symm)
  exact (hypDist_eq_zero.mp hd0).symm

@[simp]
theorem distOriginXiK_eq_zero_iff {m k : ℕ} {ξ : XiK m k} :
    distOriginXiK ξ = 0 ↔ hypOrigin m ∈ xiKSet ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have horig : hypOrigin m = originFoot ξ := hypDist_eq_zero.mp h
    rw [horig]; exact originFoot_mem_xiKSet ξ
  · have hle := distOriginXiK_le_hypDist ξ h
    rw [hypDist_self] at hle
    exact le_antisymm hle (distOriginXiK_nonneg ξ)

/-- Unique foot of the perpendicular from any point `p ∈ ℍ^{m+1}` onto `ξ ∈ Ξ_k(ℍ^{m+1})`. -/
def footOfPerp {m k : ℕ} (ξ : XiK m k) (p : HypSpace m) : HypSpace m :=
  LorentzGroup.boostTo p.ofWithMetric •
    originFoot (lorentzActXiK (LorentzGroup.boostTo p.ofWithMetric)⁻¹ ξ)

@[simp]
theorem footOfPerp_hypOrigin {m k : ℕ} (ξ : XiK m k) :
    footOfPerp ξ (hypOrigin m) = originFoot ξ := by
  simp [footOfPerp]

theorem footOfPerp_mem_xiKSet {m k : ℕ} (ξ : XiK m k) (p : HypSpace m) :
    footOfPerp ξ p ∈ xiKSet ξ := by
  have h := originFoot_mem_xiKSet (lorentzActXiK (LorentzGroup.boostTo p.ofWithMetric)⁻¹ ξ)
  rw [mem_xiKSet_lorentzActXiK, inv_inv] at h
  exact h

/-- **Right-angled hyperbolic Pythagorean law** around `footOfPerp ξ p`: for every `x ∈ ξ`,
`cosh d(p, x) = cosh d(p, footOfPerp ξ p) * cosh d(footOfPerp ξ p, x)`. -/
theorem cosh_hypDist_eq_cosh_footOfPerp_mul {m k : ℕ} (ξ : XiK m k) (p : HypSpace m)
    {x : HypSpace m} (hx : x ∈ xiKSet ξ) :
    Real.cosh (hypDist p x) =
      Real.cosh (hypDist p (footOfPerp ξ p)) * Real.cosh (hypDist (footOfPerp ξ p) x) := by
  let B := LorentzGroup.boostTo p.ofWithMetric
  have hp : B • hypOrigin m = p := by
    apply WithMetric.ofWithMetric_injective
    rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.ofWithMetric_toWithMetric]
  have hx' : B⁻¹ • x ∈ xiKSet (lorentzActXiK B⁻¹ ξ) := by
    rw [mem_xiKSet_lorentzActXiK, inv_inv, smul_inv_smul]; exact hx
  have h0 := cosh_hypDist_origin_eq_cosh_distOriginXiK_mul (lorentzActXiK B⁻¹ ξ) hx'
  have hd1 : hypDist (hypOrigin m) (B⁻¹ • x) = hypDist p x := by
    rw [← hypDist_smul B, hp, smul_inv_smul]
  have hd2 : distOriginXiK (lorentzActXiK B⁻¹ ξ) = hypDist p (footOfPerp ξ p) := by
    rw [distOriginXiK_def, ← hypDist_smul B, hp]; rfl
  have hd3 : hypDist (originFoot (lorentzActXiK B⁻¹ ξ)) (B⁻¹ • x) =
      hypDist (footOfPerp ξ p) x := by
    rw [← hypDist_smul B, smul_inv_smul]; rfl
  rwa [hd1, hd2, hd3] at h0

/-- **Existence and uniqueness of the distance-minimizing foot of the perpendicular** onto any
totally geodesic submanifold `ξ ∈ Ξ_k(ℍ^{m+1})`. -/
theorem existsUnique_dist_eq_infDist_xiK {m k : ℕ} (ξ : XiK m k) (p : HypSpace m) :
    ∃! q : HypSpace m, q ∈ xiKSet ξ ∧ ∀ y ∈ xiKSet ξ, hypDist p q ≤ hypDist p y := by
  refine ⟨footOfPerp ξ p, ⟨footOfPerp_mem_xiKSet ξ p, fun y hy ↦ ?_⟩, fun q ⟨hq, hmin⟩ ↦ ?_⟩
  · rw [← cosh_le_cosh_of_nonneg (hypDist_nonneg _ _) (hypDist_nonneg _ _),
      cosh_hypDist_eq_cosh_footOfPerp_mul ξ p hy]
    exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
  · have hle1 : hypDist p q ≤ hypDist p (footOfPerp ξ p) := hmin _ (footOfPerp_mem_xiKSet ξ p)
    have hle2 : hypDist p (footOfPerp ξ p) ≤ hypDist p q := by
      rw [← cosh_le_cosh_of_nonneg (hypDist_nonneg _ _) (hypDist_nonneg _ _),
        cosh_hypDist_eq_cosh_footOfPerp_mul ξ p hq]
      exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
    have heq := le_antisymm hle1 hle2
    have hcosh := cosh_hypDist_eq_cosh_footOfPerp_mul ξ p hq
    rw [heq] at hcosh
    have hc1 : Real.cosh (hypDist (footOfPerp ξ p) q) = 1 :=
      (mul_left_cancel₀ (Real.cosh_pos (hypDist p (footOfPerp ξ p))).ne'
        (by simpa [mul_one] using hcosh)).symm
    have hd0 : hypDist (footOfPerp ξ p) q = 0 :=
      Real.cosh_injOn (hypDist_nonneg _ _) le_rfl (hc1.trans Real.cosh_zero.symm)
    exact (hypDist_eq_zero.mp hd0).symm

/-- **Orthogonality of the minimizing geodesic to `ξ`**: for `p ∉ ξ` and every `x ∈ ξ` with
`x ≠ footOfPerp ξ p`, the hyperbolic angle at `footOfPerp ξ p` between `p` and `x` is `π / 2`. -/
theorem hyperboloidAngle_footOfPerp_eq_pi_div_two {m k : ℕ} (ξ : XiK m k) {p x : HypSpace m}
    (hp : p ∉ xiKSet ξ) (hx : x ∈ xiKSet ξ) (hne : x ≠ footOfPerp ξ p) :
    TauCeti.Hyperboloid.hyperboloidAngle
      (hypSpaceToHyperboloid m (footOfPerp ξ p))
      (hypSpaceToHyperboloid m p)
      (hypSpaceToHyperboloid m x) = Real.pi / 2 := by
  have hqp : hypSpaceToHyperboloid m p ≠ hypSpaceToHyperboloid m (footOfPerp ξ p) := by
    intro h
    exact hp (((hypSpaceToHyperboloid m).injective h) ▸ footOfPerp_mem_xiKSet ξ p)
  have hrx : hypSpaceToHyperboloid m x ≠ hypSpaceToHyperboloid m (footOfPerp ξ p) := by
    intro h
    exact hne ((hypSpaceToHyperboloid m).injective h)
  rw [TauCeti.Hyperboloid.hyperboloidAngle_eq_pi_div_two_iff hqp hrx,
    hyperboloidDist_hypSpaceToHyperboloid, hyperboloidDist_hypSpaceToHyperboloid,
    hyperboloidDist_hypSpaceToHyperboloid, hypDist_comm (footOfPerp ξ p) p]
  exact cosh_hypDist_eq_cosh_footOfPerp_mul ξ p hx

/-- **Poincaré ball description (origin case)**: if `0 ∈ ξ`, then the image of `xiKSet ξ` in the
Poincaré unit ball `B(0, 1)` is `B(0, 1) ∩ V` for the `k`-dimensional vector subspace
`V = xiKSlice ξ` of `ℝ^{m+1}`. -/
theorem poincareBall_image_xiKSet_of_origin_mem {m k : ℕ} {ξ : XiK m k}
    (h0 : hypOrigin m ∈ xiKSet ξ) :
    poincareBallHomeomorph m '' xiKSet ξ =
      {u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ xiKSlice ξ} := by
  have h10 : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) ∈ ξ.1 := by
    have h0' := mem_xiKSet_iff.mp h0
    rwa [ofWithMetric_hypOrigin, hypLift_zero] at h0'
  have hz0 : xiKNormalCoord ξ = 0 := (eq_xiKNormalCoord_of_mem h10 (Submodule.zero_mem _)).symm
  ext u
  have himg : u ∈ poincareBallHomeomorph m '' xiKSet ξ ↔
      (poincareBallHomeomorph m).symm u ∈ xiKSet ξ :=
    ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
      fun h ↦ ⟨_, h, (poincareBallHomeomorph m).apply_symm_apply u⟩⟩
  rw [himg]
  have hden : 0 < 1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 :=
    one_sub_norm_sq_pos_of_mem_ball u
  rw [mem_xiKSet_iff, hypLift_poincareBallHomeomorph_symm]
  constructor
  · intro hmem
    have hpair : (1 + ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2,
        (2 : ℝ) • (u : EuclideanSpace ℝ (Fin (m + 1)))) ∈ ξ.1 := by
      have h1 := ξ.1.smul_mem (1 - ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) hmem
      rwa [smul_smul, mul_inv_cancel₀ hden.ne', one_smul] at h1
    have hdec := xiK_decomp hpair
    simp only [hz0, smul_zero, sub_zero] at hdec
    have hhalf := (xiKSlice ξ).smul_mem (2⁻¹ : ℝ) hdec
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hhalf
  · intro hu_slice
    refine ξ.1.smul_mem _ ?_
    have h02u : ((0 : ℝ), (2 : ℝ) • (u : EuclideanSpace ℝ (Fin (m + 1)))) ∈ ξ.1 :=
      (xiKSlice ξ).smul_mem 2 hu_slice
    have heq : (1 + ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2,
        (2 : ℝ) • (u : EuclideanSpace ℝ (Fin (m + 1)))) =
        (1 + ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) • ((1 : ℝ), 0) +
          ((0 : ℝ), (2 : ℝ) • (u : EuclideanSpace ℝ (Fin (m + 1)))) := by
      ext <;> simp
    rw [heq]
    exact ξ.1.add_mem (ξ.1.smul_mem _ h10) h02u

/-- **Poincaré ball description (off-origin case)**: if `0 ∉ ξ`, then there exist a
`(k + 1)`-dimensional linear subspace `E' ≤ ℝ^{m+1}`, a center `c ∈ E'`, and a radius `R > 0`
satisfying the orthogonality relation `‖c‖² = 1 + R²` (`∀ y ∈ sphere c R ∩ sphere 0 1,
⟪y, y - c⟫ = 0`) such that `poincareBallHomeomorph m '' xiKSet ξ = B(0, 1) ∩ (E' ∩ sphere c R)`. -/
theorem poincareBall_image_xiKSet_of_origin_notMem {m k : ℕ} {ξ : XiK m k}
    (h0 : hypOrigin m ∉ xiKSet ξ) :
    ∃ (E' : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))))
      (c : EuclideanSpace ℝ (Fin (m + 1))) (R : ℝ),
      Module.finrank ℝ E' = k + 1 ∧ c ∈ E' ∧ 0 < R ∧ ‖c‖ ^ 2 = 1 + R ^ 2 ∧
      (∀ y ∈ Metric.sphere c R ∩ Metric.sphere 0 1, ⟪y, y - c⟫_ℝ = 0) ∧
      poincareBallHomeomorph m '' xiKSet ξ =
        {u : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
          (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ E' ∧
            (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Metric.sphere c R} := by
  set z := xiKNormalCoord ξ
  have hz_ne : z ≠ 0 := by
    intro hz0; apply h0
    rw [mem_xiKSet_iff, ofWithMetric_hypOrigin, hypLift_zero, ← hz0]
    exact xiKNormalCoord_mem ξ
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_xiKNormalCoord_sq_pos ξ
  let E' : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := xiKSlice ξ ⊔ (ℝ ∙ z)
  have hdisj : Disjoint (xiKSlice ξ) (ℝ ∙ z) := by
    refine Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv2
    have horth : ⟪r • z, r • z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
        ((xiKSlice ξ)ᗮ.smul_mem r (xiKNormalCoord_orth ξ)) _ hv1
    exact inner_self_eq_zero.mp horth
  have hdimE' : Module.finrank ℝ E' = k + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (xiKSlice ξ) (ℝ ∙ z)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_xiKSlice ξ,
      finrank_span_singleton hz_ne] at h
    exact h
  set c : EuclideanSpace ℝ (Fin (m + 1)) := (‖z‖ ^ 2)⁻¹ • z
  set R : ℝ := Real.sqrt (1 - ‖z‖ ^ 2) / ‖z‖
  have hcE' : c ∈ E' :=
    Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hpos) hznorm_pos
  have hcR : ‖c‖ ^ 2 = 1 + R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hpos.le]
    field_simp [hznorm_pos.ne']; ring
  refine ⟨E', c, R, hdimE', hcE', hR_pos, hcR, fun y ⟨hyR, hy1⟩ ↦ ?_, ?_⟩
  · have h1 : ‖y - c‖ ^ 2 = R ^ 2 := by rw [mem_sphere_iff_norm.mp hyR]
    have h2 : ‖y‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hy1, one_pow]
    have hexp : ‖y - c‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, c⟫_ℝ + ‖c‖ ^ 2 := norm_sub_sq_real y c
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  · ext u
    set w : EuclideanSpace ℝ (Fin (m + 1)) := u.1
    have hden : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball u
    have himg : u ∈ poincareBallHomeomorph m '' xiKSet ξ ↔
        (poincareBallHomeomorph m).symm u ∈ xiKSet ξ :=
      ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
        fun h ↦ ⟨_, h, (poincareBallHomeomorph m).apply_symm_apply u⟩⟩
    rw [himg, mem_xiKSet_iff, hypLift_poincareBallHomeomorph_symm]
    have hsph : w ∈ Metric.sphere c R ↔ 2 * ⟪z, w⟫_ℝ = (1 + ‖w‖ ^ 2) * ‖z‖ ^ 2 := by
      rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hR_pos.le, norm_sub_sq_real, hcR]
      have hwc : ⟪w, c⟫_ℝ = (‖z‖ ^ 2)⁻¹ * ⟪z, w⟫_ℝ := by
        rw [real_inner_comm, inner_smul_left]; simp
      rw [hwc]
      constructor <;> intro h
      · have h' : 2 * ((‖z‖ ^ 2)⁻¹ * ⟪z, w⟫_ℝ) = 1 + ‖w‖ ^ 2 := by linarith
        have hmul := congrArg (· * ‖z‖ ^ 2) h'
        field_simp [hznorm_pos.ne'] at hmul ⊢
        linarith
      · have h' : 2 * ((‖z‖ ^ 2)⁻¹ * ⟪z, w⟫_ℝ) = 1 + ‖w‖ ^ 2 := by
          field_simp [hznorm_pos.ne']; linarith
        linarith
    constructor
    · intro hmem
      have hpair : (1 + ‖w‖ ^ 2, (2 : ℝ) • w) ∈ ξ.1 := by
        have h1 := ξ.1.smul_mem (1 - ‖w‖ ^ 2) hmem
        rwa [smul_smul, mul_inv_cancel₀ hden.ne', one_smul] at h1
      have hdec : (2 : ℝ) • w - (1 + ‖w‖ ^ 2) • z ∈ xiKSlice ξ := xiK_decomp hpair
      have horth : ⟪z, (2 : ℝ) • w - (1 + ‖w‖ ^ 2) • z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' (xiKSlice ξ) z).mp (xiKNormalCoord_orth ξ) _ hdec
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at horth
      have hwE' : w ∈ E' := by
        have h2w : (2 : ℝ) • w ∈ E' := by
          have heq : (2 : ℝ) • w =
              ((2 : ℝ) • w - (1 + ‖w‖ ^ 2) • z) + (1 + ‖w‖ ^ 2) • z := by abel
          rw [heq]
          exact E'.add_mem (Submodule.mem_sup_left hdec)
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
        simpa [smul_smul] using E'.smul_mem (2⁻¹ : ℝ) h2w
      exact ⟨hwE', hsph.mpr (by linarith)⟩
    · rintro ⟨hwE', hwR⟩
      obtain ⟨v, hv, z', hz', hu_eq⟩ := Submodule.mem_sup.mp hwE'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz'
      have horth_vz : ⟪z, v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' (xiKSlice ξ) z).mp (xiKNormalCoord_orth ξ) v hv
      have hzw : 2 * ⟪z, w⟫_ℝ = (1 + ‖w‖ ^ 2) * ‖z‖ ^ 2 := hsph.mp hwR
      have hzw' : 2 * ⟪z, v + a • z⟫_ℝ = (1 + ‖w‖ ^ 2) * ‖z‖ ^ 2 := by
        simpa [w, hu_eq] using hzw
      rw [inner_add_right, horth_vz, zero_add, inner_smul_right,
        real_inner_self_eq_norm_sq] at hzw'
      have h2a : 2 * a = 1 + ‖w‖ ^ 2 :=
        mul_right_cancel₀ (pow_ne_zero 2 hznorm_pos.ne') (by linarith)
      refine ξ.1.smul_mem _ ?_
      have heq : (1 + ‖w‖ ^ 2, (2 : ℝ) • w) =
          (1 + ‖w‖ ^ 2) • ((1 : ℝ), z) + ((0 : ℝ), (2 : ℝ) • v) := by
        ext1
        · simp
        · simp only [Prod.smul_snd, Prod.snd_add, w, ← hu_eq, smul_add, smul_smul]
          have h2a' : 2 * a = 1 + ‖v + a • z‖ ^ 2 := by simpa [w, ← hu_eq] using h2a
          rw [← h2a']; abel
      rw [heq]
      exact ξ.1.add_mem (ξ.1.smul_mem _ (xiKNormalCoord_mem ξ)) ((xiKSlice ξ).smul_mem 2 hv)

/-- The spatial coordinate of `originFoot ξ` is orthogonal to `xiKSlice ξ`. -/
theorem originFoot_ofWithMetric_mem_slice_orth {m k : ℕ} (ξ : XiK m k) :
    (originFoot ξ).ofWithMetric ∈ (xiKSlice ξ)ᗮ := by
  rw [originFoot, WithMetric.ofWithMetric_toWithMetric]
  exact (xiKSlice ξ)ᗮ.smul_mem _ (xiKNormalCoord_orth ξ)

/-- Recovery of `ξ.1` from `originFoot ξ` and `xiKSlice ξ`:
`ξ.1 = span {hypLift (originFoot ξ).ofWithMetric} ⊔ ({0} × xiKSlice ξ)`. -/
theorem xiK_eq_span_originFoot_sup_slice {m k : ℕ} (ξ : XiK m k) :
    ξ.1 = (ℝ ∙ hypLift (originFoot ξ).ofWithMetric) ⊔
      (xiKSlice ξ).map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := by
  apply le_antisymm
  · intro w hw
    have hpos := one_sub_norm_xiKNormalCoord_sq_pos ξ
    have hspos : 0 < Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2) := Real.sqrt_pos.mpr hpos
    have h1z : ((1 : ℝ), xiKNormalCoord ξ) =
        Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2) • hypLift (originFoot ξ).ofWithMetric := by
      rw [hypLift_originFoot, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
    have hw_decomp : w = (w.1 * Real.sqrt (1 - ‖xiKNormalCoord ξ‖ ^ 2)) •
        hypLift (originFoot ξ).ofWithMetric + ((0 : ℝ), w.2 - w.1 • xiKNormalCoord ξ) := by
      rw [← smul_smul, ← h1z]
      ext1 <;> simp
    rw [hw_decomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ⟨w.2 - w.1 • xiKNormalCoord ξ, xiK_decomp hw, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_xiKSet_iff.mp (originFoot_mem_xiKSet ξ)
    · rintro _ ⟨v, hv, rfl⟩
      exact mem_xiKSlice_iff.mp hv

/-- Two elements of `Ξ_k(ℍ^{m+1})` with the same spatial slice and origin foot coincide. -/
theorem eq_of_xiKSlice_eq_of_originFoot_eq {m k : ℕ} {ξ₁ ξ₂ : XiK m k}
    (hslice : xiKSlice ξ₁ = xiKSlice ξ₂) (hfoot : originFoot ξ₁ = originFoot ξ₂) :
    ξ₁ = ξ₂ := by
  apply Subtype.ext
  rw [xiK_eq_span_originFoot_sup_slice ξ₁, xiK_eq_span_originFoot_sup_slice ξ₂, hslice, hfoot]

@[simp]
theorem xiKSlice_orthActXiK {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    xiKSlice (orthActXiK Q ξ) =
      (xiKSlice ξ).map (MeasureTheory.orthToLinearIsometryEquiv Q).toLinearMap := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  ext v
  simp only [mem_xiKSlice_iff, orthActXiK, coe_lorentzActXiK, Submodule.mem_map,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, hw, heq⟩
    have heq' : (w.1, U w.2) = ((0 : ℝ), v) := by
      have h0 : (LorentzGroup.ofOrthogonal U).toLinearEquiv (w.1, w.2) = (w.1, U w.2) :=
        LorentzGroup.ofOrthogonal_apply U w.1 w.2
      change (LorentzGroup.ofOrthogonal U).toLinearEquiv w = (0, v) at heq
      rw [← h0, Prod.mk.eta]
      exact heq
    have hw1 : w.1 = 0 := congrArg Prod.fst heq'
    have hw_eq : ((0 : ℝ), w.2) = w := Prod.ext hw1.symm rfl
    refine ⟨w.2, ?_, ?_⟩
    · rw [hw_eq]; exact hw
    · exact congrArg Prod.snd heq'
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(0, w), mem_xiKSlice_iff.mp hw, ?_⟩
    exact LorentzGroup.ofOrthogonal_apply U 0 w

@[simp]
theorem originFoot_orthActXiK {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    originFoot (orthActXiK Q ξ) =
      LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • originFoot ξ := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hz_mem : ((1 : ℝ), U (xiKNormalCoord ξ)) ∈ (orthActXiK Q ξ).1 := by
    rw [orthActXiK, coe_lorentzActXiK]
    exact ⟨((1 : ℝ), xiKNormalCoord ξ), xiKNormalCoord_mem ξ,
      LorentzGroup.ofOrthogonal_apply U 1 (xiKNormalCoord ξ)⟩
  have hz_orth : U (xiKNormalCoord ξ) ∈ (xiKSlice (orthActXiK Q ξ))ᗮ := by
    rw [xiKSlice_orthActXiK, Submodule.mem_orthogonal']
    rintro _ ⟨v, hv, rfl⟩
    change ⟪U (xiKNormalCoord ξ), U v⟫_ℝ = 0
    rw [U.inner_map_map]
    exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp (xiKNormalCoord_orth ξ) v hv
  have hz_eq : xiKNormalCoord (orthActXiK Q ξ) = U (xiKNormalCoord ξ) :=
    (eq_xiKNormalCoord_of_mem hz_mem hz_orth).symm
  apply WithMetric.ofWithMetric_injective
  rw [LorentzGroup.ofOrthogonal_smul, originFoot, WithMetric.ofWithMetric_toWithMetric,
    originFoot, WithMetric.ofWithMetric_toWithMetric, hz_eq, U.norm_map, map_smul]

@[simp]
theorem distOriginXiK_orthActXiK {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    distOriginXiK (orthActXiK Q ξ) = distOriginXiK ξ := by
  rw [distOriginXiK_def, distOriginXiK_def, originFoot_orthActXiK]
  have h0 : LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • hypOrigin m =
      hypOrigin m := by
    apply WithMetric.ofWithMetric_injective
    rw [LorentzGroup.ofOrthogonal_smul, ofWithMetric_hypOrigin, map_zero]
  conv_lhs => rw [← h0, hypDist_smul]

end Papers.arxiv_2610_39502
