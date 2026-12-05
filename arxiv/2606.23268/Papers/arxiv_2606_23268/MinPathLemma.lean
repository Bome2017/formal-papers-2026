module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Nikolai Nikolov, "On
   Ulam's Segment Motion Problem", arXiv:2606.23268, https://arxiv.org/abs/2606.23268. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23268.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Minimum Path Outside a Ball, 2D Minkowski Integral Inequality, and Spherical Height Bound

This module formalizes three analytical ingredients from Dragomir Grozev and Nikolai Nikolov,
*"On Ulam's Segment Motion Problem"* (`arXiv:2606.23268`), under standard Lean axioms:

1. **2D Minkowski integral inequality** (`sqrt_sq_integral_add_sq_integral_le`,
   `On_Ulam_s_segment_motion_problem.tex:590`).
2. **Lemma 5** (, `On_Ulam_s_segment_motion_problem.tex:596-692`):
   lower bound (`minPathLength_le_trajectoryLength`), attainment in dimension $d \ge 3$
   (`exists_curve_trajectoryLength_eq_minPathLength`), combined `IsLeast` characterization
   (`isLeast_trajectoryLength_outside_ball`), and equivalence with `planarMinLength`
   (`minPathLength_sqrt_one_sub_sq`).
3. **Spherical height lower bound** (`On_Ulam_s_segment_motion_problem.tex:732-747`):
   the pure spherical angle sum inequality (`spherical_height_angle_sum_ge`) and its
   arc-length integral consequence (`sphericalHeightBound_le_integral_norm_deriv`).
-/

namespace Papers.arxiv_2606_23268

open Set MeasureTheory Metric InnerProductGeometry
open scoped ENNReal NNReal RealInnerProductSpace

public section

/-! ### 2D Minkowski Integral Inequality -/

/-- Two-dimensional Minkowski integral inequality:
$\sqrt{(\int_a^b f)^2 + (\int_a^b g)^2} \le \int_a^b \sqrt{f^2 + g^2}$ for $a \le b$. -/
theorem sqrt_sq_integral_add_sq_integral_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hg_int : IntervalIntegrable g volume a b)
    (hfg_int : IntervalIntegrable (fun t ↦ √(f t ^ 2 + g t ^ 2)) volume a b) :
    √((∫ t in a..b, f t) ^ 2 + (∫ t in a..b, g t) ^ 2) ≤
      ∫ t in a..b, √(f t ^ 2 + g t ^ 2) := by
  set X : ℝ := ∫ t in a..b, f t
  set Y : ℝ := ∫ t in a..b, g t
  set R : ℝ := √(X ^ 2 + Y ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hR_nn with hR0 | hRpos
  · rw [← hR0]; exact intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _
  · have hR_sq : R ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
    have hpt : ∀ t ∈ Icc a b, X * f t + Y * g t ≤ R * √(f t ^ 2 + g t ^ 2) := fun t _ ↦ by
      have hcs : (X * f t + Y * g t) ^ 2 ≤ (R * √(f t ^ 2 + g t ^ 2)) ^ 2 := by
        rw [mul_pow, hR_sq, Real.sq_sqrt (by positivity)]
        nlinarith only [sq_nonneg (X * g t - Y * f t)]
      nlinarith only [hcs, mul_nonneg hR_nn (Real.sqrt_nonneg (f t ^ 2 + g t ^ 2))]
    have hmono := intervalIntegral.integral_mono_on hab
      ((hf_int.const_mul X).add (hg_int.const_mul Y)) (hfg_int.const_mul R) hpt
    rw [intervalIntegral.integral_add (hf_int.const_mul X) (hg_int.const_mul Y),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    exact le_of_mul_le_mul_left (by nlinarith only [hR_sq, hmono]) hRpos

/-! ### Common Helpers -/

private lemma inner_eq_cos_angle_of_unit {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = Real.cos (angle u v) := by
  have h := cos_angle u v; rw [hu, hv, mul_one, div_one] at h; exact h.symm

private lemma sin_angle_nonneg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Real.sin (angle u v) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg u v) (angle_le_pi u v)

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hac hdb)

private lemma norm_sub_eq_two_mul_sin_half_angle {n : ℕ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    ‖u₁ - u₀‖ = 2 * Real.sin (angle u₀ u₁ / 2) := by
  have hsin_nn : 0 ≤ Real.sin (angle u₀ u₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg u₀ u₁])
      (by linarith [angle_le_pi u₀ u₁, Real.pi_pos])
  have hsq : ‖u₁ - u₀‖ ^ 2 = (2 * Real.sin (angle u₀ u₁ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hu₀, hu₁, real_inner_comm, inner_eq_cos_angle_of_unit hu₀ hu₁]
    have h2 := Real.cos_two_mul' (angle u₀ u₁ / 2)
    rw [show 2 * (angle u₀ u₁ / 2) = angle u₀ u₁ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (angle u₀ u₁ / 2)]
  nlinarith only [hsq, hsin_nn, norm_nonneg (u₁ - u₀)]

/-! ### Helper Lemmas for the Minimum-Path Lower Bound -/

private lemma minPathLength_mono_radius {θ r m : ℝ}
    (hr0 : 0 < r) (hrm : r ≤ m) (hm1 : m ≤ 1) (hθ : 2 * Real.arccos r < θ) :
    minPathLength θ r ≤ minPathLength θ m := by
  have hθm : 2 * Real.arccos m < θ := by linarith [Real.arccos_le_arccos hrm]
  rw [minPathLength_def, minPathLength_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hθ h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hθm h).elim]
  rcases eq_or_lt_of_le hrm with rfl | hlt
  · exact le_rfl
  let g : ℝ → ℝ := fun x ↦ 2 * √(1 - x ^ 2) + x * (θ - 2 * Real.arccos x)
  have hg_deriv : ∀ x ∈ Ioo r m, HasDerivAt g (θ - 2 * Real.arccos x) x := fun x hx ↦ by
    have hx0 : 0 < x := lt_trans hr0 hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hm1
    have hpos : 0 < 1 - x ^ 2 := by nlinarith only [hx0, hx1]
    have hsq_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun t ↦ 1 - t ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t ↦ 2 * √(1 - t ^ 2)) (-(2 * x) / √(1 - x ^ 2)) x := by
      have h := (h1.sqrt hpos.ne').const_mul 2
      rwa [show 2 * (-(2 * x) / (2 * √(1 - x ^ 2))) = -(2 * x) / √(1 - x ^ 2) by
        field_simp [hsq_pos.ne']] at h
    have harc : HasDerivAt (fun t ↦ θ - 2 * Real.arccos t) (2 / √(1 - x ^ 2)) x := by
      have h := ((Real.hasDerivAt_arccos (by linarith : x ≠ -1) hx1.ne).const_mul 2).const_sub θ
      rwa [show -(2 * -(1 / √(1 - x ^ 2))) = 2 / √(1 - x ^ 2) by ring] at h
    have hsum : HasDerivAt g (-(2 * x) / √(1 - x ^ 2) +
        (1 * (θ - 2 * Real.arccos x) + x * (2 / √(1 - x ^ 2)))) x :=
      h2.add ((hasDerivAt_id' x).mul harc)
    rwa [show -(2 * x) / √(1 - x ^ 2) + (1 * (θ - 2 * Real.arccos x) +
        x * (2 / √(1 - x ^ 2))) = θ - 2 * Real.arccos x by field_simp [hsq_pos.ne']; ring] at hsum
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ θ - 2 * Real.arccos x)
    hlt (by fun_prop : Continuous g).continuousOn hg_deriv
  have hsub_pos : 0 < m - r := sub_pos.mpr hlt
  have hmul := mul_nonneg (by linarith [Real.arccos_le_arccos hc.1.le] :
    0 ≤ θ - 2 * Real.arccos c) hsub_pos.le
  rw [hslope, div_mul_cancel₀ _ hsub_pos.ne'] at hmul
  exact sub_nonneg.mp hmul

private noncomputable def auxPsi (m ρ : ℝ) : ℝ :=
  √(ρ ^ 2 - m ^ 2) - m * Real.arccos (m / ρ)

private lemma hasDerivAt_auxPsi {m ρ : ℝ} (hm : 0 < m) (hρ : m < ρ) :
    HasDerivAt (auxPsi m) (√(ρ ^ 2 - m ^ 2) / ρ) ρ := by
  have hρ_pos : 0 < ρ := lt_trans hm hρ
  have hdiff_pos : 0 < ρ ^ 2 - m ^ 2 := by nlinarith only [hm, hρ]
  have hsq_pos : 0 < √(ρ ^ 2 - m ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  have hdiv_lt : m / ρ < 1 := (div_lt_one hρ_pos).mpr hρ
  have h1 : HasDerivAt (fun t ↦ √(t ^ 2 - m ^ 2)) (ρ / √(ρ ^ 2 - m ^ 2)) ρ := by
    have h := (by simpa using (hasDerivAt_pow 2 ρ).sub_const (m ^ 2) :
      HasDerivAt (fun t ↦ t ^ 2 - m ^ 2) (2 * ρ) ρ).sqrt hdiff_pos.ne'
    rwa [show 2 * ρ / (2 * √(ρ ^ 2 - m ^ 2)) = ρ / √(ρ ^ 2 - m ^ 2) by
      field_simp [hsq_pos.ne']] at h
  have h2 : HasDerivAt (fun t ↦ m / t) (-(m / ρ ^ 2)) ρ := by
    have h := (hasDerivAt_inv hρ_pos.ne').const_mul m
    rwa [show (fun t ↦ m * t⁻¹) = fun t ↦ m / t from funext fun t ↦ (div_eq_mul_inv m t).symm,
      show m * -(ρ ^ 2)⁻¹ = -(m / ρ ^ 2) by ring] at h
  have h3 : HasDerivAt (fun t ↦ Real.arccos (m / t)) (m / (ρ * √(ρ ^ 2 - m ^ 2))) ρ := by
    have hc : HasDerivAt (fun t ↦ Real.arccos (m / t))
        (-(1 / √(1 - (m / ρ) ^ 2)) * -(m / ρ ^ 2)) ρ :=
      (Real.hasDerivAt_arccos (by linarith [div_pos hm hρ_pos] : m / ρ ≠ -1) hdiv_lt.ne).comp ρ h2
    have hsq_eq : √(1 - (m / ρ) ^ 2) = √(ρ ^ 2 - m ^ 2) / ρ := by
      have hmul_sq : (√(1 - (m / ρ) ^ 2) * ρ) ^ 2 = √(ρ ^ 2 - m ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith only [hdiv_lt, div_pos hm hρ_pos]),
          Real.sq_sqrt hdiff_pos.le]; field_simp [hρ_pos.ne']
      exact (eq_div_iff hρ_pos.ne').mpr (by
        nlinarith only [hmul_sq, mul_nonneg (Real.sqrt_nonneg (1 - (m / ρ) ^ 2)) hρ_pos.le,
          hsq_pos])
    rwa [show -(1 / √(1 - (m / ρ) ^ 2)) * -(m / ρ ^ 2) = m / (ρ * √(ρ ^ 2 - m ^ 2)) by
      rw [hsq_eq]; field_simp [hρ_pos.ne', hsq_pos.ne']] at hc
  have hsub := h1.sub (h3.const_mul m)
  rwa [show ρ / √(ρ ^ 2 - m ^ 2) - m * (m / (ρ * √(ρ ^ 2 - m ^ 2))) = √(ρ ^ 2 - m ^ 2) / ρ by
    have hsq := Real.sq_sqrt hdiff_pos.le; field_simp [hρ_pos.ne', hsq_pos.ne']; linarith] at hsub

private lemma auxPsi_sub_bounds {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hxy : x ≤ y) :
    0 ≤ auxPsi m y - auxPsi m x ∧ auxPsi m y - auxPsi m x ≤ y - x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hcont : ContinuousOn (auxPsi m) (Icc x y) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hm (le_trans hx ht.1)
    exact ((by fun_prop : ContinuousAt (fun s ↦ √(s ^ 2 - m ^ 2)) t).sub
      (continuousAt_const.mul (Real.continuous_arccos.continuousAt.comp
        (continuousAt_const.div continuousAt_id ht_pos.ne')))).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (auxPsi m)
    (fun t ↦ √(t ^ 2 - m ^ 2) / t) hlt hcont
    (fun t ht ↦ hasDerivAt_auxPsi hm (lt_of_le_of_lt hx ht.1))
  have hc_pos : 0 < c := lt_of_lt_of_le hm (le_trans hx hc.1.le)
  have hsub_pos : 0 < y - x := sub_pos.mpr hlt
  have hhi : √(c ^ 2 - m ^ 2) / c ≤ 1 := by
    rw [div_le_one hc_pos]
    have h1 : √(c ^ 2 - m ^ 2) ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hm])
    rwa [Real.sqrt_sq hc_pos.le] at h1
  have hdiff : auxPsi m y - auxPsi m x = (√(c ^ 2 - m ^ 2) / c) * (y - x) := by
    rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
  rw [hdiff]
  exact ⟨mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hc_pos.le) hsub_pos.le,
    by nlinarith only [hhi, hsub_pos]⟩

private lemma lipschitzOnWith_auxPsi {m : ℝ} (hm : 0 < m) :
    LipschitzOnWith 1 (auxPsi m) (Ici m) := fun x hx y hy ↦ by
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total x y with hxy | hyx
  · have ⟨h1, h2⟩ := auxPsi_sub_bounds hm hx hxy
    rwa [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · have ⟨h1, h2⟩ := auxPsi_sub_bounds hm hy hyx
    rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hyx)]

private lemma inner_self_deriv_eq_zero_of_unit {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ = 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ u t) : ⟪u t, deriv u t⟫ = 0 := by
  have h1 : HasDerivAt (fun s ↦ ⟪u s, u s⟫) (2 * ⟪u t, deriv u t⟫) t := by
    have h := hd.hasDerivAt.inner ℝ hd.hasDerivAt
    rwa [show ⟪u t, deriv u t⟫ + ⟪deriv u t, u t⟫ = 2 * ⟪u t, deriv u t⟫ by
      rw [real_inner_comm (deriv u t) (u t)]; ring] at h
  have hconst : (fun s ↦ ⟪u s, u s⟫) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [real_inner_self_eq_norm_sq, hu s hs, one_pow]
  linarith [h1.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst)]

private lemma lipschitzOnWith_inv_norm_smul {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {m : ℝ} (hm : 0 < m)
    (hγ_lip : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    (hγ_ge : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖γ t‖) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ (‖γ t‖)⁻¹ • γ t) (Icc (0 : ℝ) 1) := by
  rcases hγ_lip with ⟨Kγ, hKγ⟩
  set C : ℝ≥0 := ⟨2 / m, div_nonneg (by norm_num) hm.le⟩
  refine ⟨C * Kγ, fun x hx y hy ↦ ?_⟩
  have hnx : 0 < ‖γ x‖ := lt_of_lt_of_le hm (hγ_ge x hx)
  have hny : 0 < ‖γ y‖ := lt_of_lt_of_le hm (hγ_ge y hy)
  have hdiff : ‖(‖γ x‖)⁻¹ • γ x - (‖γ y‖)⁻¹ • γ y‖ ≤ (2 / m) * ‖γ x - γ y‖ := by
    have h1 : ‖(‖γ x‖)⁻¹ • (γ x - γ y)‖ ≤ m⁻¹ * ‖γ x - γ y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hm (hγ_ge x hx)) (norm_nonneg _)
    have h2 : ‖((‖γ x‖)⁻¹ - (‖γ y‖)⁻¹) • γ y‖ ≤ m⁻¹ * ‖γ x - γ y‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show |(‖γ x‖)⁻¹ - (‖γ y‖)⁻¹| * ‖γ y‖ = (‖γ x‖)⁻¹ * |‖γ x‖ - ‖γ y‖| by
          rw [show (‖γ x‖)⁻¹ - (‖γ y‖)⁻¹ = (‖γ y‖ - ‖γ x‖) / (‖γ x‖ * ‖γ y‖) by
            field_simp [hnx.ne', hny.ne'], abs_div, abs_of_pos (mul_pos hnx hny), abs_sub_comm]
          field_simp [hnx.ne', hny.ne']]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ hm (hγ_ge x hx)) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (γ x) (γ y)) (inv_nonneg.mpr hm.le))
    rw [show (‖γ x‖)⁻¹ • γ x - (‖γ y‖)⁻¹ • γ y =
      (‖γ x‖)⁻¹ • (γ x - γ y) + ((‖γ x‖)⁻¹ - (‖γ y‖)⁻¹) • γ y by rw [smul_sub, sub_smul]; abel]
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have h2m : m⁻¹ * ‖γ x - γ y‖ + m⁻¹ * ‖γ x - γ y‖ = (2 / m) * ‖γ x - γ y‖ := by ring
    linarith
  have hxy := hKγ hx hy; rw [edist_dist, dist_eq_norm] at hxy ⊢
  calc ENNReal.ofReal ‖(‖γ x‖)⁻¹ • γ x - (‖γ y‖)⁻¹ • γ y‖
      ≤ ENNReal.ofReal ((2 / m) * ‖γ x - γ y‖) := ENNReal.ofReal_le_ofReal hdiff
    _ = ENNReal.ofReal (2 / m) * ENNReal.ofReal ‖γ x - γ y‖ :=
        ENNReal.ofReal_mul (div_nonneg (by norm_num) hm.le)
    _ ≤ ENNReal.ofReal (2 / m) * (Kγ * edist x y) := by gcongr
    _ = ↑(C * Kγ) * edist x y := by
        rw [ENNReal.ofReal_eq_coe_nnreal (div_nonneg (by norm_num) hm.le),
          ENNReal.coe_mul, mul_assoc]; rfl

private lemma minPathLength_le_trajectoryLength_of_min {n : ℕ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ_lip : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    (hγ₀ : γ 0 = u₀) (hγ₁ : γ 1 = u₁)
    {m t_star : ℝ} (hm : 0 < m) (ht_star : t_star ∈ Icc (0 : ℝ) 1)
    (hm_eq : ‖γ t_star‖ = m) (hγ_ge : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖γ t‖)
    (hθ : 2 * Real.arccos m < angle u₀ u₁) :
    minPathLength (angle u₀ u₁) m ≤ trajectoryLength γ := by
  let ρ : ℝ → ℝ := fun t ↦ ‖γ t‖
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (ρ t)⁻¹ • γ t
  let f : ℝ → ℝ := auxPsi m ∘ ρ
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℝ≥0, LipschitzOnWith Kf f (Icc (0 : ℝ) 1) := by
    rcases hγ_lip with ⟨Kγ, hKγ⟩
    have hKρ : LipschitzOnWith Kγ ρ (Icc (0 : ℝ) 1) := fun x hx y hy ↦ by
      have hxy := hKγ hx hy; rw [edist_dist, dist_eq_norm] at hxy
      rw [edist_dist, Real.dist_eq]
      exact (ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le (γ x) (γ y))).trans hxy
    exact ⟨1 * Kγ, (lipschitzOnWith_auxPsi hm).comp hKρ fun t ht ↦ hγ_ge t ht⟩
  have hu_lip := lipschitzOnWith_inv_norm_smul hm hγ_lip hγ_ge
  have hu_unit : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1 := fun t ht ↦ by
    have hpos : 0 < ρ t := lt_of_lt_of_le hm (hγ_ge t ht)
    simp [u, ρ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t →
      |deriv f t| + m * ‖deriv u t‖ ≤ ‖deriv γ t‖ := fun t ht hdγ ↦ by
    have ht_icc := Ioo_subset_Icc_self ht
    have hρ_pos : 0 < ρ t := lt_of_lt_of_le hm (hγ_ge t ht_icc)
    have hdρ : DifferentiableAt ℝ ρ t := hdγ.norm ℝ (norm_ne_zero_iff.mp hρ_pos.ne')
    have hdu : DifferentiableAt ℝ u t := (hdρ.inv hρ_pos.ne').smul hdγ
    have hγ_eq : γ =ᶠ[nhds t] fun s ↦ ρ s • u s := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      simp [u, ρ, smul_smul, mul_inv_cancel₀ (lt_of_lt_of_le hm (hγ_ge s hs)).ne']
    have hpyth : ‖deriv γ t‖ ^ 2 = deriv ρ t ^ 2 + (ρ t) ^ 2 * ‖deriv u t‖ ^ 2 := by
      rw [((hdρ.hasDerivAt.smul hdu.hasDerivAt).congr_of_eventuallyEq hγ_eq).deriv,
        norm_add_sq_real, norm_smul (ρ t), norm_smul (deriv ρ t),
        hu_unit t ht_icc, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (u t) (deriv u t),
        inner_self_deriv_eq_zero_of_unit hu_unit ht hdu]; ring
    have hdf_le : |deriv f t| ≤ (√(ρ t ^ 2 - m ^ 2) / ρ t) * |deriv ρ t| := by
      rcases eq_or_lt_of_le (hγ_ge t ht_icc) with hmin | hgt
      · have hloc : IsLocalMin f t := by
          filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
          change auxPsi m (ρ t) ≤ auxPsi m (ρ s)
          have hft : auxPsi m (ρ t) = 0 := by simp [auxPsi, ρ, ← hmin, div_self hm.ne']
          have hm0 : auxPsi m m = 0 := by simp [auxPsi, div_self hm.ne']
          linarith [(auxPsi_sub_bounds hm le_rfl (hγ_ge s hs)).1]
        rw [IsLocalMin.deriv_eq_zero hloc, abs_zero]
        exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hρ_pos.le) (abs_nonneg _)
      · rw [((hasDerivAt_auxPsi hm hgt).comp t hdρ.hasDerivAt).deriv, abs_mul,
          abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hρ_pos.le)]
    set a : ℝ := √(ρ t ^ 2 - m ^ 2) / ρ t; set b : ℝ := m / ρ t
    set x : ℝ := |deriv ρ t|; set y : ℝ := ρ t * ‖deriv u t‖
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have hsq := Real.sq_sqrt (by nlinarith only [hm, hγ_ge t ht_icc] : 0 ≤ ρ t ^ 2 - m ^ 2)
      dsimp [a, b]; field_simp [hρ_pos.ne']; linarith
    have hxy : x ^ 2 + y ^ 2 = ‖deriv γ t‖ ^ 2 := by rw [hpyth]; dsimp [x, y]; rw [sq_abs]; ring
    have hcs : a * x + b * y ≤ ‖deriv γ t‖ := by
      have hid : (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 =
          (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
      nlinarith only [hid, hab, hxy, sq_nonneg (a * y - b * x), norm_nonneg (deriv γ t)]
    have hby : b * y = m * ‖deriv u t‖ := by dsimp [b, y]; field_simp [hρ_pos.ne']
    linarith
  have hae_main : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 →
      |deriv f t| + m * ‖deriv u t‖ ≤ ‖deriv γ t‖ := by
    have hbv_γ : BoundedVariationOn γ (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact boundedVariationOn_of_lipschitz hγ_lip
    filter_upwards [hbv_γ.ae_differentiableAt_of_mem_uIcc,
      (volume : Measure ℝ).ae_ne (0 : ℝ), (volume : Measure ℝ).ae_ne (1 : ℝ)]
      with t hdγ ht0 ht1 ht_icc
    exact hpt t ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 ht1⟩
      (hdγ (by rwa [uIcc_of_le zero_le_one]))
  have hac_fl : AbsolutelyContinuousOnInterval f 0 t_star := by
    have hsub : uIcc (0 : ℝ) t_star ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht_star.1]; exact Icc_subset_Icc_right ht_star.2
    exact (hKf.mono hsub).absolutelyContinuousOnInterval
  have hac_fr : AbsolutelyContinuousOnInterval f t_star 1 := by
    have hsub : uIcc t_star (1 : ℝ) ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht_star.2]; exact Icc_subset_Icc_left ht_star.1
    exact (hKf.mono hsub).absolutelyContinuousOnInterval
  have hint_u : IntervalIntegrable (fun t ↦ ‖deriv u t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      hu_lip).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_γ : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      hγ_lip).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_ul := intervalIntegrable_mono_Icc hint_u zero_le_one ht_star.1 le_rfl ht_star.2
  have hint_ur := intervalIntegrable_mono_Icc hint_u zero_le_one ht_star.2 ht_star.1 le_rfl
  have hint_γl := intervalIntegrable_mono_Icc hint_γ zero_le_one ht_star.1 le_rfl ht_star.2
  have hint_γr := intervalIntegrable_mono_Icc hint_γ zero_le_one ht_star.2 ht_star.1 le_rfl
  have hfl_neg : IntervalIntegrable (fun t ↦ -deriv f t) volume 0 t_star :=
    hac_fl.intervalIntegrable_deriv.neg
  have hleft_int := intervalIntegral.integral_mono_ae_restrict ht_star.1
    (hfl_neg.add (hint_ul.const_mul m)) hint_γl (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_main] with t ht ht_l
      linarith [ht ⟨ht_l.1, le_trans ht_l.2 ht_star.2⟩, neg_le_abs (deriv f t)])
  have hright_int := intervalIntegral.integral_mono_ae_restrict ht_star.2
    (hac_fr.intervalIntegrable_deriv.add (hint_ur.const_mul m)) hint_γr (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_main] with t ht ht_r
      linarith [ht ⟨le_trans ht_star.1 ht_r.1, ht_r.2⟩, le_abs_self (deriv f t)])
  rw [intervalIntegral.integral_add hfl_neg (hint_ul.const_mul m), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, hac_fl.integral_deriv_eq_sub,
    show f 0 = auxPsi m 1 by simp [f, ρ, hγ₀, hu₀],
    show f t_star = 0 by simp [f, ρ, hm_eq, auxPsi, div_self hm.ne']] at hleft_int
  rw [intervalIntegral.integral_add hac_fr.intervalIntegrable_deriv (hint_ur.const_mul m),
    intervalIntegral.integral_const_mul, hac_fr.integral_deriv_eq_sub,
    show f 1 = auxPsi m 1 by simp [f, ρ, hγ₁, hu₁],
    show f t_star = 0 by simp [f, ρ, hm_eq, auxPsi, div_self hm.ne']] at hright_int
  have hsum_γ := intervalIntegral.integral_add_adjacent_intervals hint_γl hint_γr
  have hmul_u : m * (∫ t in (0 : ℝ)..t_star, ‖deriv u t‖) +
      m * (∫ t in t_star..1, ‖deriv u t‖) = m * ∫ t in (0 : ℝ)..1, ‖deriv u t‖ := by
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals hint_ul hint_ur]
  have hang : angle u₀ u₁ ≤ ∫ t in (0 : ℝ)..1, ‖deriv u t‖ := by
    rw [show u₀ = u 0 by simp [u, ρ, hγ₀, hu₀], show u₁ = u 1 by simp [u, ρ, hγ₁, hu₁]]
    exact angle_le_integral_norm_deriv_of_unit zero_le_one hu_lip hu_unit
  rw [minPathLength_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hθ h).elim,
    trajectoryLength_eq_integral_norm_deriv hγ_lip, mul_sub]
  have hpsi1 : auxPsi m 1 = √(1 - m ^ 2) - m * Real.arccos m := by simp [auxPsi]
  linarith [mul_le_mul_of_nonneg_left hang hm.le]

/-! ### Lemma 5: Minimum Path Length Outside an Open Ball -/

/-- Any Lipschitz curve in $\mathbb{R}^n$ joining unit vectors $u_0, u_1$ outside the open ball of
radius $r \ge 0$ has length at least `minPathLength (angle u₀ u₁) r`. -/
theorem minPathLength_le_trajectoryLength {n : ℕ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    {r : ℝ} (hr0 : 0 ≤ r)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ_lip : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    (hγ₀ : γ 0 = u₀) (hγ₁ : γ 1 = u₁)
    (hγ_out : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖) :
    minPathLength (angle u₀ u₁) r ≤ trajectoryLength γ := by
  by_cases hle : angle u₀ u₁ ≤ 2 * Real.arccos r
  · rw [minPathLength_def, ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
      ← norm_sub_eq_two_mul_sin_half_angle hu₀ hu₁, ← hγ₀, ← hγ₁]
    exact norm_sub_le_trajectoryLength (boundedVariationOn_of_lipschitz hγ_lip)
  · push Not at hle
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ by
      rw [← h0, Real.arccos_zero] at hle; linarith [angle_le_pi u₀ u₁]
    obtain ⟨t_star, ht_star, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ (continuousOn_of_lipschitz hγ_lip).norm
    set m : ℝ := ‖γ t_star‖
    have hrm : r ≤ m := hγ_out t_star ht_star
    have hm1 : m ≤ 1 := by simpa [m, hγ₀, hu₀] using hmin (left_mem_Icc.mpr zero_le_one)
    exact (minPathLength_mono_radius hr_pos hrm hm1 hle).trans
      (minPathLength_le_trajectoryLength_of_min hu₀ hu₁ hγ_lip hγ₀ hγ₁
        (lt_of_lt_of_le hr_pos hrm) ht_star rfl (fun t ht ↦ hmin ht)
        (by linarith [Real.arccos_le_arccos hrm]))

/-! ### Attainment in Lemma 5 -/

private lemma exists_orthonormal_pair_spanning {d : ℕ} (hd : 3 ≤ d)
    {u₀ u₁ : EuclideanSpace ℝ (Fin (d - 1))} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    ∃ e₂ : EuclideanSpace ℝ (Fin (d - 1)),
      ‖e₂‖ = 1 ∧ ⟪u₀, e₂⟫ = 0 ∧
      u₁ = Real.cos (angle u₀ u₁) • u₀ + Real.sin (angle u₀ u₁) • e₂ := by
  set θ : ℝ := angle u₀ u₁
  have hcos : ⟪u₀, u₁⟫ = Real.cos θ := inner_eq_cos_angle_of_unit hu₀ hu₁
  set w : EuclideanSpace ℝ (Fin (d - 1)) := u₁ - Real.cos θ • u₀
  have hw_orth : ⟪u₀, w⟫ = 0 := by
    dsimp [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀, hcos]
    ring
  have hw_norm : ‖w‖ = Real.sin θ := by
    have hsq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
      dsimp [w]
      rw [norm_sub_sq_real, hu₁, norm_smul, hu₀, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, real_inner_comm u₀ u₁, hcos]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith only [hsq, norm_nonneg w, sin_angle_nonneg u₀ u₁]
  by_cases hw0 : w = 0
  · set W : Submodule ℝ (EuclideanSpace ℝ (Fin (d - 1))) := Submodule.span ℝ {u₀}
    have hW_le : Module.finrank ℝ W ≤ 1 := by
      simpa [W] using finrank_span_le_card ({u₀} : Set (EuclideanSpace ℝ (Fin (d - 1))))
    have hWorth_pos : 0 < Module.finrank ℝ Wᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin] at hsum; omega
    obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hWorth_pos
    have hnv : 0 < ‖(v : EuclideanSpace ℝ (Fin (d - 1)))‖ :=
      norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv_ne)
    refine ⟨‖(v : EuclideanSpace ℝ (Fin (d - 1)))‖⁻¹ • (v : EuclideanSpace ℝ (Fin (d - 1))),
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne'],
      by rw [real_inner_smul_right,
          (Submodule.mem_orthogonal W _).mp v.2 u₀ (Submodule.subset_span rfl), mul_zero], ?_⟩
    rw [show Real.sin θ = 0 by rw [← hw_norm, hw0, norm_zero], zero_smul, add_zero]
    exact sub_eq_zero.mp hw0
  · have hsin_pos : 0 < Real.sin θ := by rw [← hw_norm]; exact norm_pos_iff.mpr hw0
    refine ⟨(Real.sin θ)⁻¹ • w,
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hw_norm,
        inv_mul_cancel₀ hsin_pos.ne'],
      by rw [real_inner_smul_right, hw_orth, mul_zero],
      by rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]; simp [w]⟩

private lemma lipschitzOnWith_Icc_union {α : Type*} [PseudoMetricSpace α]
    {f : ℝ → α} {K : ℝ≥0} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : LipschitzOnWith K f (Icc a c)) (h2 : LipschitzOnWith K f (Icc c b)) :
    LipschitzOnWith K f (Icc a b) := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x y]; exact this hy hx (le_of_not_ge hxy)
  by_cases hyc : y ≤ c
  · exact h1 ⟨hx.1, le_trans hxy hyc⟩ ⟨hy.1, hyc⟩
  · by_cases hxc : x ≤ c
    · have hed : edist x c + edist c y = edist x y := by
        rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hxc), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hyc)),
          abs_of_nonpos (sub_nonpos.mpr hxy), ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      calc edist (f x) (f y)
          ≤ edist (f x) (f c) + edist (f c) (f y) := edist_triangle _ _ _
        _ ≤ K * edist x c + K * edist c y :=
            add_le_add (h1 ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩)
              (h2 ⟨le_rfl, hcb⟩ ⟨le_of_not_ge hyc, hy.2⟩)
        _ = K * edist x y := by rw [← mul_add, hed]
    · exact h2 ⟨le_of_not_ge hxc, hx.2⟩ ⟨le_of_not_ge hyc, hy.2⟩

private lemma inner_rot_rot {n : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin n)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (φ₁ φ₂ : ℝ) :
    ⟪Real.cos φ₁ • e₁ + Real.sin φ₁ • e₂, Real.cos φ₂ • e₁ + Real.sin φ₂ • e₂⟫ =
      Real.cos (φ₁ - φ₂) := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁,
    real_inner_smul_left, real_inner_smul_right, horth,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm e₁ e₂, horth,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₂, Real.cos_sub]
  ring

private lemma tangent_seg_props {n : ℕ} {u T : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : ‖u‖ = 1) (hT : ‖T‖ = r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (horth : ⟪T, u - T⟫ = 0) :
    ‖u - T‖ = √(1 - r ^ 2) ∧ ∀ s : ℝ, r ≤ ‖T + s • (u - T)‖ := by
  have hsq : ‖u - T‖ ^ 2 = 1 - r ^ 2 := by
    have h := congrArg (fun v ↦ ‖v‖ ^ 2) (show u = T + (u - T) by abel)
    rw [hu, norm_add_sq_real, hT, horth] at h; linarith
  refine ⟨by nlinarith only [hsq, Real.sq_sqrt (by nlinarith only [hr0, hr1] : 0 ≤ 1 - r ^ 2),
      norm_nonneg (u - T), Real.sqrt_nonneg (1 - r ^ 2)], fun s ↦ ?_⟩
  have hs : ‖T + s • (u - T)‖ ^ 2 = r ^ 2 + s ^ 2 * ‖u - T‖ ^ 2 := by
    rw [norm_add_sq_real, hT, real_inner_smul_right, horth, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  nlinarith only [hs, hr0, norm_nonneg (T + s • (u - T)),
    mul_nonneg (sq_nonneg s) (sq_nonneg ‖u - T‖)]

private lemma hasDerivAt_affine_seg {n : ℕ} (P Q : EuclideanSpace ℝ (Fin n)) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - (a * s + b)) • P + (a * s + b) • Q) (a • (Q - P)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hsum : HasDerivAt (fun s : ℝ ↦ (1 - (a * s + b)) • P + (a * s + b) • Q)
      ((-a) • P + a • Q) t := ((ha.const_sub 1).smul_const P).add (ha.smul_const Q)
  rwa [show (-a) • P + a • Q = a • (Q - P) by module] at hsum

private lemma lipschitzOnWith_of_eqOn_deriv {n : ℕ} {γ η : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} {K₁ K : ℝ≥0} (hK : K₁ ≤ K) (heq : ∀ t ∈ s, γ t = η t)
    (hd : ∀ t, DifferentiableAt ℝ η t) (hb : ∀ t, ‖deriv η t‖ ≤ K₁) :
    LipschitzOnWith K γ s := fun x hx y hy ↦ by
  rw [heq x hx, heq y hy]
  have hgl : LipschitzWith K₁ η := lipschitzWith_of_nnNorm_deriv_le hd fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hb t
  exact (hgl.lipschitzOnWith.weaken hK) hx hy

private lemma integral_norm_deriv_eq_const_mul {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = c) :
    ∫ t in a..b, ‖deriv γ t‖ = (b - a) * c := by
  have hcongr : ∫ t in a..b, ‖deriv γ t‖ = ∫ _ in a..b, c := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne b] with t ht hmem
    rw [uIoc_of_le hab] at hmem; exact h t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- In dimension $d \ge 3$ (so $\mathbb{R}^{d-1}$ has dimension at least $2$), there exists a
Lipschitz curve joining unit vectors $u_0$ and $u_1$ outside the open ball of radius $r \in [0, 1]$
whose length equals `minPathLength (angle u₀ u₁) r`. -/
theorem exists_curve_trajectoryLength_eq_minPathLength {d : ℕ} (hd : 3 ≤ d)
    {u₀ u₁ : EuclideanSpace ℝ (Fin (d - 1))} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin (d - 1)),
      (∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1)) ∧
      γ 0 = u₀ ∧ γ 1 = u₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖) ∧
      trajectoryLength γ = minPathLength (angle u₀ u₁) r := by
  set θ : ℝ := angle u₀ u₁
  have hθ0 : 0 ≤ θ := angle_nonneg u₀ u₁
  have hθπ : θ ≤ Real.pi := angle_le_pi u₀ u₁
  by_cases hle : θ ≤ 2 * Real.arccos r
  · let γ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun t ↦ (1 - t) • u₀ + t • u₁
    have hderiv : ∀ t, HasDerivAt γ (u₁ - u₀) t := fun t ↦ by
      simpa [γ] using hasDerivAt_affine_seg u₀ u₁ 1 0 t
    have hlip : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1) :=
      ⟨‖u₁ - u₀‖₊, lipschitzOnWith_of_eqOn_deriv le_rfl (fun _ _ ↦ rfl)
        (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by rw [(hderiv t).deriv]; rfl⟩
    have hout : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖ := fun t _ ↦ by
      have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have h := Real.cos_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
      have hsq : ‖γ t‖ ^ 2 =
          Real.cos (θ / 2) ^ 2 + (1 - 2 * t) ^ 2 * (1 - Real.cos (θ / 2) ^ 2) := by
        dsimp [γ]
        rw [norm_add_sq_real, norm_smul, norm_smul, hu₀, hu₁, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, inner_eq_cos_angle_of_unit hu₀ hu₁, hcos2]; ring
      have hcos_ge : r ≤ Real.cos (θ / 2) := by
        have h := Real.strictAntiOn_cos.antitoneOn (a := θ / 2) (b := Real.arccos r)
          ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨Real.arccos_nonneg r, Real.arccos_le_pi r⟩ (by linarith)
        rwa [Real.cos_arccos (by linarith) hr1] at h
      have hcos_le1 : Real.cos (θ / 2) ^ 2 ≤ 1 := by
        nlinarith only [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.sin (θ / 2))]
      nlinarith only [hsq, hcos_ge, hcos_le1, hr0, sq_nonneg (1 - 2 * t), norm_nonneg (γ t)]
    refine ⟨γ, hlip, by simp [γ], by simp [γ], hout, ?_⟩
    rw [trajectoryLength_eq_integral_norm_deriv hlip, minPathLength_def,
      ite_eq_left_iff.mpr fun h ↦ (h hle).elim, ← norm_sub_eq_two_mul_sin_half_angle hu₀ hu₁]
    simp [fun t ↦ (hderiv t).deriv]
  · push Not at hle
    obtain ⟨e₂, he₂, horth, hu₁_eq⟩ := exists_orthonormal_pair_spanning hd hu₀ hu₁
    set α : ℝ := Real.arccos r
    have hcos_α : Real.cos α = r := Real.cos_arccos (by linarith) hr1
    let rot : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun φ ↦ Real.cos φ • u₀ + Real.sin φ • e₂
    have hrot_norm : ∀ φ, ‖rot φ‖ = 1 := fun φ ↦ by
      have hsq : ‖rot φ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_rot_rot hu₀ he₂ horth φ φ, sub_self, Real.cos_zero]
      nlinarith only [hsq, norm_nonneg (rot φ)]
    set T₁ : EuclideanSpace ℝ (Fin (d - 1)) := r • rot α
    set T₂ : EuclideanSpace ℝ (Fin (d - 1)) := r • rot (θ - α)
    have hnorm_T₁ : ‖T₁‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0, hrot_norm, mul_one]
    have hnorm_T₂ : ‖T₂‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0, hrot_norm, mul_one]
    have hT₁_orth : ⟪T₁, u₀ - T₁⟫ = 0 := by
      rw [inner_sub_right, show u₀ = rot 0 by simp [rot], real_inner_smul_left,
        inner_rot_rot hu₀ he₂ horth α 0, sub_zero, hcos_α, real_inner_self_eq_norm_sq, hnorm_T₁]
      ring
    have hT₂_orth : ⟪T₂, u₁ - T₂⟫ = 0 := by
      rw [inner_sub_right, show u₁ = rot θ from hu₁_eq, real_inner_smul_left,
        inner_rot_rot hu₀ he₂ horth (θ - α) θ, show θ - α - θ = -α by ring, Real.cos_neg,
        hcos_α, real_inner_self_eq_norm_sq, hnorm_T₂]; ring
    obtain ⟨hnorm_seg1, hseg1_ge⟩ := tangent_seg_props hu₀ hnorm_T₁ hr0 hr1 hT₁_orth
    obtain ⟨hnorm_seg3, hseg3_ge⟩ := tangent_seg_props hu₁ hnorm_T₂ hr0 hr1 hT₂_orth
    let φ : ℝ → ℝ := fun t ↦ α + (3 * t - 1) * (θ - 2 * α)
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun t ↦ (1 - (3 * t + 0)) • u₀ + (3 * t + 0) • T₁
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun t ↦ r • rot (φ t)
    let γ₃ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun t ↦ (1 - (3 * t + (-2))) • T₂ + (3 * t + (-2)) • u₁
    let γ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun t ↦
      if t ≤ 1 / 3 then γ₁ t else if t ≤ 2 / 3 then γ₂ t else γ₃ t
    have hγ_eq₁ : ∀ t ≤ 1 / 3, γ t = γ₁ t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    have hγ_eq₂ : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), γ t = γ₂ t := fun t ht ↦ by
      dsimp [γ]; rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
        dsimp [γ₁, γ₂]; rw [show φ (1 / 3) = α by dsimp [φ]; ring]; module
      · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim]
    have hγ_eq₃ : ∀ t ∈ Icc (2 / 3 : ℝ) 1, γ t = γ₃ t := fun t ht ↦ by
      dsimp [γ]; have hgt13 : ¬(t ≤ 1 / 3) := by linarith [ht.1]
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ (hgt13 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
        dsimp [γ₂, γ₃]; rw [show φ (2 / 3) = θ - α by dsimp [φ]; ring]; module
      · rw [ite_eq_right_iff.mpr fun h ↦ (hgt13 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
    have hderiv₁ : ∀ t, HasDerivAt γ₁ ((3 : ℝ) • (T₁ - u₀)) t := hasDerivAt_affine_seg u₀ T₁ 3 0
    have hderiv₃ : ∀ t, HasDerivAt γ₃ ((3 : ℝ) • (u₁ - T₂)) t :=
      hasDerivAt_affine_seg T₂ u₁ 3 (-2)
    have hderiv₂ : ∀ t, HasDerivAt γ₂ ((3 * r * (θ - 2 * α)) • rot (φ t + Real.pi / 2)) t :=
      fun t ↦ by
        have hφ_d : HasDerivAt φ (3 * (θ - 2 * α)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s - 1) 3 t := by
            simpa using ((hasDerivAt_id t).const_mul 3).sub_const (1 : ℝ)
          simpa [φ] using (h1.mul_const (θ - 2 * α)).const_add α
        have hsum : HasDerivAt γ₂ (r • ((-Real.sin (φ t) * (3 * (θ - 2 * α))) • u₀ +
            (Real.cos (φ t) * (3 * (θ - 2 * α))) • e₂)) t :=
          (((Real.hasDerivAt_cos (φ t)).comp t hφ_d).smul_const u₀ |>.add
            (((Real.hasDerivAt_sin (φ t)).comp t hφ_d).smul_const e₂)).const_smul r
        rwa [show r • ((-Real.sin (φ t) * (3 * (θ - 2 * α))) • u₀ +
            (Real.cos (φ t) * (3 * (θ - 2 * α))) • e₂) =
            (3 * r * (θ - 2 * α)) • rot (φ t + Real.pi / 2) by
          dsimp [rot]; rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; module] at hsum
    have hnd₁ : ∀ t, ‖deriv γ₁ t‖ = 3 * √(1 - r ^ 2) := fun t ↦ by
      rw [(hderiv₁ t).deriv, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_sub_rev, hnorm_seg1]
    have hnd₂ : ∀ t, ‖deriv γ₂ t‖ = 3 * r * (θ - 2 * α) := fun t ↦ by
      rw [(hderiv₂ t).deriv, norm_smul, Real.norm_of_nonneg (by nlinarith only [hr0, hle]),
        hrot_norm, mul_one]
    have hnd₃ : ∀ t, ‖deriv γ₃ t‖ = 3 * √(1 - r ^ 2) := fun t ↦ by
      rw [(hderiv₃ t).deriv, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_seg3]
    set K₁ : ℝ≥0 := ⟨3 * √(1 - r ^ 2), by positivity⟩
    set K₂ : ℝ≥0 := ⟨3 * r * (θ - 2 * α), by nlinarith only [hr0, hle]⟩
    have hlip : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1) :=
      ⟨max K₁ K₂, lipschitzOnWith_Icc_union (by norm_num) (by norm_num)
        (lipschitzOnWith_Icc_union (by norm_num) (by norm_num)
          (lipschitzOnWith_of_eqOn_deriv (le_max_left K₁ K₂) (fun t ht ↦ hγ_eq₁ t ht.2)
            (fun t ↦ (hderiv₁ t).differentiableAt) fun t ↦ (hnd₁ t).le)
          (lipschitzOnWith_of_eqOn_deriv (le_max_right K₁ K₂) hγ_eq₂
            (fun t ↦ (hderiv₂ t).differentiableAt) fun t ↦ (hnd₂ t).le))
        (lipschitzOnWith_of_eqOn_deriv (le_max_left K₁ K₂) hγ_eq₃
          (fun t ↦ (hderiv₃ t).differentiableAt) fun t ↦ (hnd₃ t).le)⟩
    have hout : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖ := fun t ht ↦ by
      by_cases h1 : t ≤ 1 / 3
      · rw [hγ_eq₁ t h1, show γ₁ t = T₁ + (1 - 3 * t) • (u₀ - T₁) by dsimp [γ₁]; module]
        exact hseg1_ge (1 - 3 * t)
      · by_cases h2 : t ≤ 2 / 3
        · rw [hγ_eq₂ t ⟨le_of_not_ge h1, h2⟩]; dsimp [γ₂]
          rw [norm_smul, Real.norm_of_nonneg hr0, hrot_norm, mul_one]
        · rw [hγ_eq₃ t ⟨le_of_not_ge h2, ht.2⟩,
            show γ₃ t = T₂ + (3 * t - 2) • (u₁ - T₂) by dsimp [γ₃]; module]
          exact hseg3_ge (3 * t - 2)
    refine ⟨γ, hlip, by rw [hγ_eq₁ 0 (by norm_num)]; dsimp [γ₁]; module,
      by rw [hγ_eq₃ 1 ⟨by norm_num, le_rfl⟩]; dsimp [γ₃]; module, hout, ?_⟩
    rw [trajectoryLength_eq_integral_norm_deriv hlip, minPathLength_def,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hle h).elim]
    have hint_all : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume 0 1 :=
      (absolutelyContinuousOnInterval_of_lipschitz
        hlip).intervalIntegrable_deriv_of_finiteDimensional.norm
    have hint₁ := intervalIntegrable_mono_Icc hint_all zero_le_one
      (by norm_num : (0 : ℝ) ≤ 1 / 3) le_rfl (by norm_num)
    have hint₂ := intervalIntegrable_mono_Icc hint_all zero_le_one
      (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) (by norm_num) (by norm_num)
    have hint₃ := intervalIntegrable_mono_Icc hint_all zero_le_one
      (by norm_num : (2 / 3 : ℝ) ≤ 1) (by norm_num) le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint₁.trans hint₂) hint₃,
      ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
      integral_norm_deriv_eq_const_mul (by norm_num) fun t ht ↦ by
        have heq : γ =ᶠ[nhds t] γ₁ := by
          filter_upwards [Iio_mem_nhds ht.2] with s hs; exact hγ_eq₁ s hs.le
        rw [((hderiv₁ t).congr_of_eventuallyEq heq).deriv, ← (hderiv₁ t).deriv, hnd₁ t],
      integral_norm_deriv_eq_const_mul (by norm_num) fun t ht ↦ by
        have heq : γ =ᶠ[nhds t] γ₂ := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hγ_eq₂ s ⟨hs.1.le, hs.2.le⟩
        rw [((hderiv₂ t).congr_of_eventuallyEq heq).deriv, ← (hderiv₂ t).deriv, hnd₂ t],
      integral_norm_deriv_eq_const_mul (by norm_num) fun t ht ↦ by
        have heq : γ =ᶠ[nhds t] γ₃ := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hγ_eq₃ s ⟨hs.1.le, hs.2.le⟩
        rw [((hderiv₃ t).congr_of_eventuallyEq heq).deriv, ← (hderiv₃ t).deriv, hnd₃ t]]
    ring

/-- `minPathLength (angle u₀ u₁) r` is the least length of a Lipschitz curve in
$\mathbb{R}^{d-1}$ ($d \ge 3$) joining unit vectors $u_0, u_1$ outside the open ball of radius
$r \in [0, 1]$. -/
theorem isLeast_trajectoryLength_outside_ball {d : ℕ} (hd : 3 ≤ d)
    {u₀ u₁ : EuclideanSpace ℝ (Fin (d - 1))} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsLeast
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin (d - 1)),
        (∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1)) ∧
        γ 0 = u₀ ∧ γ 1 = u₁ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖) ∧
        trajectoryLength γ = L}
      (minPathLength (angle u₀ u₁) r) := by
  refine ⟨exists_curve_trajectoryLength_eq_minPathLength hd hu₀ hu₁ hr0 hr1, ?_⟩
  rintro L ⟨γ, hlip, h0, h1, hout, rfl⟩
  exact minPathLength_le_trajectoryLength hu₀ hu₁ hr0 hlip h0 h1 hout

/-! ### Bridge to `planarMinLength` -/

/-- Substitution $r = \sqrt{1 - z^2}$ identifies `minPathLength θ √(1 - z^2)` with
`planarMinLength θ z` for $\theta \in [0, \pi]$ and $z \in [0, 1]$. -/
theorem minPathLength_sqrt_one_sub_sq {θ z : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    minPathLength θ √(1 - z ^ 2) = planarMinLength θ z := by
  have harccos_eq : Real.arccos √(1 - z ^ 2) = Real.arcsin z := by
    rw [← Real.cos_arcsin]
    exact Real.arccos_cos (Real.arcsin_nonneg.mpr hz0)
      (le_trans (Real.arcsin_le_pi_div_two z) (by linarith [Real.pi_pos]))
  have hsqrt_eq : √(1 - √(1 - z ^ 2) ^ 2) = z := by
    rw [Real.sq_sqrt (by nlinarith only [hz0, hz1]), show 1 - (1 - z ^ 2) = z ^ 2 by ring,
      Real.sqrt_sq hz0]
  have hiff : z ≤ Real.sin (θ / 2) ↔ 2 * Real.arcsin z ≤ θ :=
    ⟨fun h ↦ by
      have h1 := Real.arcsin_le_arcsin h
      rw [Real.arcsin_sin (by linarith) (by linarith)] at h1; linarith,
     fun h ↦ by
      have h1 := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.arcsin_nonneg.mpr hz0, Real.pi_pos], Real.arcsin_le_pi_div_two z⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith : Real.arcsin z ≤ θ / 2)
      rwa [Real.sin_arcsin (by linarith) hz1] at h1⟩
  rw [minPathLength_def, planarMinLength_def, abs_of_nonneg hθ0, harccos_eq, hsqrt_eq]
  by_cases h1 : θ ≤ 2 * Real.arcsin z
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
    by_cases h2 : z ≤ Real.sin (θ / 2)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim, le_antisymm h1 (hiff.mp h2),
        show 2 * Real.arcsin z / 2 = Real.arcsin z by ring,
        Real.sin_arcsin (by linarith) hz1]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr (le_of_not_ge h1))).elim]

/-! ### Spherical Height Lower Bound -/

/-- Pure spherical angle sum lower bound: for unit vectors $u_0, u_1 \perp e_z$ and any unit
vector $v$, `sphericalHeightBound (angle u₀ u₁) |⟪ez, v⟫| ≤ angle u₀ v + angle v u₁`. -/
theorem spherical_height_angle_sum_ge {d : ℕ}
    {ez u₀ u₁ v : EuclideanSpace ℝ (Fin d)}
    (hez : ‖ez‖ = 1) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hv : ‖v‖ = 1)
    (h0 : ⟪ez, u₀⟫ = 0) (h1 : ⟪ez, u₁⟫ = 0) :
    sphericalHeightBound (angle u₀ u₁) |⟪ez, v⟫| ≤ angle u₀ v + angle v u₁ := by
  set θ : ℝ := angle u₀ u₁; set z : ℝ := |⟪ez, v⟫|; set r : ℝ := √(1 - z ^ 2)
  set A : ℝ := angle u₀ v; set B : ℝ := angle v u₁
  have hz1 : z ≤ 1 := by simpa [hez, hv] using abs_real_inner_le_norm ez v
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith only [abs_nonneg ⟪ez, v⟫, hz1])
  have hcos_half_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg u₀ u₁, Real.pi_pos],
      by linarith [angle_le_pi u₀ u₁]⟩
  rw [sphericalHeightBound_def]
  by_cases hpi : Real.pi ≤ A + B
  · have harc := Real.arccos_le_arccos (mul_nonneg hr0 hcos_half_nn)
    rw [Real.arccos_zero] at harc; linarith
  · push Not at hpi
    set vP : EuclideanSpace ℝ (Fin d) := v - ⟪ez, v⟫ • ez
    have hvP_norm : ‖vP‖ = r := by
      have hsq : ‖vP‖ ^ 2 = r ^ 2 := by
        dsimp [vP]
        rw [norm_sub_sq_real, hv, norm_smul, hez, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm ez v, hr_sq,
          show z ^ 2 = ⟪ez, v⟫ ^ 2 from sq_abs _]
        ring
      nlinarith only [hsq, norm_nonneg vP, hr0]
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun hr_eq ↦ by
      have hv_eq : v = ⟪ez, v⟫ • ez := sub_eq_zero.mp (norm_eq_zero.mp (hvP_norm.trans hr_eq.symm))
      have hA : A = Real.pi / 2 := by
        dsimp [A]; rw [angle, hv_eq, real_inner_smul_right, real_inner_comm ez u₀, h0]
        simp [Real.arccos_zero]
      have hB : B = Real.pi / 2 := by
        dsimp [B]; rw [angle, hv_eq, real_inner_smul_left, h1]; simp [Real.arccos_zero]
      linarith
    set w : EuclideanSpace ℝ (Fin d) := r⁻¹ • vP
    have hw : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hvP_norm,
        inv_mul_cancel₀ hr_pos.ne']
    set φ₀ : ℝ := angle u₀ w; set φ₁ : ℝ := angle w u₁
    have htri : θ ≤ φ₀ + φ₁ := angle_le_angle_add_angle u₀ w u₁
    have hcosA : Real.cos A = r * Real.cos φ₀ := by
      rw [← inner_eq_cos_angle_of_unit hu₀ hv, ← inner_eq_cos_angle_of_unit hu₀ hw]
      dsimp [w, vP]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm ez u₀, h0,
        mul_zero, sub_zero, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hcosB : Real.cos B = r * Real.cos φ₁ := by
      rw [← inner_eq_cos_angle_of_unit hv hu₁, ← inner_eq_cos_angle_of_unit hw hu₁]
      dsimp [w, vP]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero,
        ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hsin_prod : 1 - r ^ 2 + r ^ 2 * (Real.sin φ₀ * Real.sin φ₁) ≤
        Real.sin A * Real.sin B := by
      set a : ℝ := 1 - r ^ 2; set p : ℝ := r * Real.sin φ₀; set q : ℝ := r * Real.sin φ₁
      have ha_nn : 0 ≤ a := by dsimp [a]; rw [hr_sq]; nlinarith only [sq_nonneg z]
      have hA_sq : Real.sin A ^ 2 = a + p ^ 2 := by
        dsimp [a, p]; linear_combination Real.sin_sq_add_cos_sq A -
          r ^ 2 * Real.sin_sq_add_cos_sq φ₀ - (Real.cos A + r * Real.cos φ₀) * hcosA
      have hB_sq : Real.sin B ^ 2 = a + q ^ 2 := by
        dsimp [a, q]; linear_combination Real.sin_sq_add_cos_sq B -
          r ^ 2 * Real.sin_sq_add_cos_sq φ₁ - (Real.cos B + r * Real.cos φ₁) * hcosB
      have hsq_le : (a + p * q) ^ 2 ≤ (Real.sin A * Real.sin B) ^ 2 := by
        rw [mul_pow, hA_sq, hB_sq]
        have hid : (a + p ^ 2) * (a + q ^ 2) - (a + p * q) ^ 2 = a * (p - q) ^ 2 := by ring
        linarith [mul_nonneg ha_nn (sq_nonneg (p - q))]
      have h1' : a + p * q ≤ Real.sin A * Real.sin B := by
        have hpq_nn : 0 ≤ p * q :=
          mul_nonneg (mul_nonneg hr0 (sin_angle_nonneg u₀ w))
            (mul_nonneg hr0 (sin_angle_nonneg w u₁))
        nlinarith only [hsq_le, add_nonneg ha_nn hpq_nn,
          mul_nonneg (sin_angle_nonneg u₀ v) (sin_angle_nonneg v u₁)]
      dsimp [a, p, q] at h1'; linarith
    have hcos_sum_le : 1 + Real.cos (A + B) ≤ r ^ 2 * (1 + Real.cos (φ₀ + φ₁)) := by
      rw [Real.cos_add, Real.cos_add, hcosA, hcosB]; linarith
    have hhalf_sq : Real.cos ((A + B) / 2) ^ 2 ≤ (r * Real.cos ((φ₀ + φ₁) / 2)) ^ 2 := by
      have h1' := Real.cos_two_mul ((A + B) / 2); have h2' := Real.cos_two_mul ((φ₀ + φ₁) / 2)
      rw [show 2 * ((A + B) / 2) = A + B by ring] at h1'
      rw [show 2 * ((φ₀ + φ₁) / 2) = φ₀ + φ₁ by ring] at h2'
      nlinarith only [hcos_sum_le, h1', h2']
    have hcosAB_pos : 0 < Real.cos ((A + B) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg u₀ v, angle_nonneg v u₁, Real.pi_pos],
        by linarith⟩
    have hcosφ_pos : 0 < Real.cos ((φ₀ + φ₁) / 2) := by
      have hposAB : 0 < Real.cos A + Real.cos B := by
        have hdiff := Real.cos_pos_of_mem_Ioo (x := (A - B) / 2)
          ⟨by linarith [angle_nonneg u₀ v], by linarith [angle_nonneg v u₁]⟩
        nlinarith only [Real.cos_add_cos A B, hcosAB_pos, hdiff]
      rw [hcosA, hcosB] at hposAB
      have hpos_sum : 0 < Real.cos φ₀ + Real.cos φ₁ := by nlinarith only [hposAB, hr_pos]
      have hdiff_nn : 0 ≤ Real.cos ((φ₀ - φ₁) / 2) := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [angle_nonneg u₀ w, angle_le_pi w u₁],
          by linarith [angle_le_pi u₀ w, angle_nonneg w u₁]⟩
      nlinarith only [hpos_sum, Real.cos_add_cos φ₀ φ₁, hdiff_nn]
    have hφ_lt_pi : φ₀ + φ₁ < Real.pi := by
      by_contra hge; push Not at hge
      have hle0 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [angle_le_pi u₀ w, angle_le_pi w u₁]⟩
        (by linarith : Real.pi / 2 ≤ (φ₀ + φ₁) / 2)
      rw [Real.cos_pi_div_two] at hle0; linarith
    have hcos_mono : Real.cos ((φ₀ + φ₁) / 2) ≤ Real.cos (θ / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [angle_nonneg u₀ u₁], by linarith [angle_le_pi u₀ u₁, Real.pi_pos]⟩
        ⟨by linarith [angle_nonneg u₀ w, angle_nonneg w u₁], by linarith [Real.pi_pos]⟩
        (by linarith)
    have hcos_le : Real.cos ((A + B) / 2) ≤ r * Real.cos (θ / 2) :=
      (by nlinarith only [hhalf_sq, hcosAB_pos, mul_pos hr_pos hcosφ_pos] :
        Real.cos ((A + B) / 2) ≤ r * Real.cos ((φ₀ + φ₁) / 2)).trans
        (mul_le_mul_of_nonneg_left hcos_mono hr0)
    have harc := Real.arccos_le_arccos hcos_le
    rw [Real.arccos_cos (by linarith [angle_nonneg u₀ v, angle_nonneg v u₁])
      (by linarith [Real.pi_pos])] at harc
    linarith

/-- If $u : [0, 1] \to S^{d-1}$ is a Lipschitz unit-vector curve with $u(0), u(1) \perp e_z$,
then for any $t_m \in [0, 1]$,
`sphericalHeightBound (angle (u 0) (u 1)) |⟪ez, u tm⟫| ≤ ∫_0^1 ‖u'(t)‖`. -/
theorem sphericalHeightBound_le_integral_norm_deriv {d : ℕ}
    {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1)
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlip : ∃ K : ℝ≥0, LipschitzOnWith K u (Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1)
    (h0 : ⟪ez, u 0⟫ = 0) (h1 : ⟪ez, u 1⟫ = 0)
    {tm : ℝ} (htm : tm ∈ Icc (0 : ℝ) 1) :
    sphericalHeightBound (angle (u 0) (u 1)) |⟪ez, u tm⟫| ≤
      ∫ t in (0 : ℝ)..1, ‖deriv u t‖ := by
  have h1' := spherical_height_angle_sum_ge hez
    (hunit 0 ⟨le_rfl, zero_le_one⟩) (hunit 1 ⟨zero_le_one, le_rfl⟩) (hunit tm htm) h0 h1
  rcases hlip with ⟨Ku, hKu⟩
  have hleft := angle_le_integral_norm_deriv_of_unit htm.1
    ⟨Ku, hKu.mono (Icc_subset_Icc_right htm.2)⟩ (fun t ht ↦ hunit t ⟨ht.1, le_trans ht.2 htm.2⟩)
  have hright := angle_le_integral_norm_deriv_of_unit htm.2
    ⟨Ku, hKu.mono (Icc_subset_Icc_left htm.1)⟩ (fun t ht ↦ hunit t ⟨le_trans htm.1 ht.1, ht.2⟩)
  have hint_all : IntervalIntegrable (fun t ↦ ‖deriv u t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      ⟨Ku, hKu⟩).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc hint_all zero_le_one htm.1 le_rfl htm.2)
    (intervalIntegrable_mono_Icc hint_all zero_le_one htm.2 htm.1 le_rfl)
  linarith

end

end Papers.arxiv_2606_23268
