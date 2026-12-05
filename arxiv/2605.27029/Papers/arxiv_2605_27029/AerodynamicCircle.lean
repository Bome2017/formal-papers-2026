module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_27029.GeodesicSurface

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tangent-Circle Aerodynamics, Admissibility Barriers, and Truncated Loxodromes

Explicit aerodynamic resistance of circular arcs and cone-tangent circles in the Euclidean plane,
ill-posedness of Newton's minimal resistance problem in unconstrained and non-monotone admissible
profile classes on Riemannian surfaces $ds^2 = du^2 + f(u)^2\,dv^2$, and optimal junction synthesis
within the class of truncated loxodromes.

## Main declarations

- **Circular arcs and cone-tangent circles in $\mathbb{R}^2$**:
  `Papers.arxiv_2605_27029.circularArc`,
  `Papers.arxiv_2605_27029.tangentCircleUpper`, `Papers.arxiv_2605_27029.tangentCircleLower`,
  `Papers.arxiv_2605_27029.tangentCircleUpper_polar_eq`,
  `Papers.arxiv_2605_27029.tangentCircleLower_polar_eq`,
  `Papers.arxiv_2605_27029.resistance_circularArc`,
  `Papers.arxiv_2605_27029.resistance_tangentCircleUpper`,
  `Papers.arxiv_2605_27029.resistance_tangentCircleLower`,
  `Papers.arxiv_2605_27029.tendsto_tangentCircle_ratio_zero`,
  `Papers.arxiv_2605_27029.tendsto_tangentCircle_ratio_pi_div_two`,
  `Papers.arxiv_2605_27029.obtuse_sector_cot_formula_neg`.
- **Unconstrained initial-value admissibility and polar segments**:
  `Papers.arxiv_2605_27029.polarSegment`,
  `Papers.arxiv_2605_27029.polarSegment_mem_admissibleInitial`,
  `Papers.arxiv_2605_27029.resistance_polarSegment`,
  `Papers.arxiv_2605_27029.tendsto_resistance_polarSegment_atTop`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_pos_of_mem_admissibleInitial`,
  `Papers.arxiv_2605_27029.expSpiral_mem_admissibleInitial`,
  `Papers.arxiv_2605_27029.resistance_expSpiral`,
  `Papers.arxiv_2605_27029.tendsto_resistance_expSpiral_atTop`,
  `Papers.arxiv_2605_27029.sInf_resistance_euclidean_admissibleInitial`,
  `Papers.arxiv_2605_27029.no_global_minimizer_euclidean_admissibleInitial`.
- **Oscillating profiles and non-existence of minimizer without monotonicity**:
  `Papers.arxiv_2605_27029.GeodesicSurface.oscillatingProfile`,
  `Papers.arxiv_2605_27029.GeodesicSurface.hasDerivAt_oscillatingProfile_pi_div_two`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_oscillatingProfile_pi_div_two`,
  `Papers.arxiv_2605_27029.GeodesicSurface.oscillatingProfile_odd_mem_admissibleBounded`,
  `Papers.arxiv_2605_27029.GeodesicSurface.tendsto_resistance_oscillatingProfile_odd`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_pos_of_mem_admissibleBounded`,
  `Papers.arxiv_2605_27029.GeodesicSurface.sInf_resistance_admissibleBounded`,
  `Papers.arxiv_2605_27029.GeodesicSurface.no_global_minimizer_admissibleBounded`.
- **Truncated loxodrome optimization and smooth-loxodrome non-optimality**:
  `Papers.arxiv_2605_27029.GeodesicSurface.TruncatedLoxodromeClass`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_loxodromeProfile`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_truncatedLoxodrome`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_truncatedLoxodrome_sub_opt`,
  `Papers.arxiv_2605_27029.GeodesicSurface.optimal_truncatedLoxodrome`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodromeProfile_not_minimizer_of_lt_amplitude`.

## Source correspondence

Corresponds to the end of Section 3 and all of Section 4 of Rafael López,
*Generalization of Newton's minimal resistance problem to Riemannian surfaces*,
`arXiv:2605.27029v1`:
- Section 3, Proposition 3.10: `circularArc`, `tangentCircleUpper`,
  `tangentCircleLower`, `resistance_circularArc`, `resistance_tangentCircleUpper`,
  `resistance_tangentCircleLower`, `tendsto_tangentCircle_ratio_zero`, and
  `tendsto_tangentCircle_ratio_pi_div_two`.
- Section 4, unconstrained class $\mathcal{C}_0$ and polar segments: `polarSegment`,
  `resistance_polarSegment`, `tendsto_resistance_polarSegment_atTop`, `resistance_expSpiral`, and
  `no_global_minimizer_euclidean_admissibleInitial`.
- Section 4, Example 4.1 and Corollary 4.2: `GeodesicSurface.oscillatingProfile`,
  `GeodesicSurface.hasDerivAt_oscillatingProfile_pi_div_two`,
  `GeodesicSurface.resistance_oscillatingProfile_pi_div_two`,
  `GeodesicSurface.tendsto_resistance_oscillatingProfile_odd`,
  `GeodesicSurface.sInf_resistance_admissibleBounded`, and
  `GeodesicSurface.no_global_minimizer_admissibleBounded`.
- Section 4, Definition 4.3, Theorem 4.4, and
  Corollary 4.5: `GeodesicSurface.TruncatedLoxodromeClass`,
  `GeodesicSurface.resistance_loxodromeProfile`, `GeodesicSurface.resistance_truncatedLoxodrome`,
  `GeodesicSurface.optimal_truncatedLoxodrome`, and
  `GeodesicSurface.loxodromeProfile_not_minimizer_of_lt_amplitude`.

## Formalization Notes

- **Acute-sector domain restriction in Proposition 3.10 (`\label{ec}`, `arXiv:2605.27029v1`)**:
  Proposition 3.10 states $0 < v_0 < \pi$ for the tangent-circle resistance formula
  $\mathcal{R}[C_{\mathrm{tan}}] = \cot v_0 + v_0(1 - \cot^2 v_0)$ associated to a circle centered
  at $(u_c, 0)$ ($u_c > 0$) tangent to the rays $v = \pm v_0$. Geometrically, a circle centered on
  the positive $x$-axis can be tangent to $v = \pm v_0$ in the sector $[-v_0, v_0]$ only when
  $0 < v_0 < \pi / 2$: for $\pi / 2 < v_0 < \pi$, the discriminant $\cos^2 v - \cos^2 v_0$ is
  strictly negative at $v = \pi / 2 \in [-v_0, v_0]$, and the closed-form expression
  $\cot v_0 + v_0(1 - \cot^2 v_0)$ can take negative values (for instance $-1$ at
  $v_0 = 3\pi / 4$) despite nonnegativity of the resistance functional
  (`Papers.arxiv_2605_27029.obtuse_sector_cot_formula_neg`). Accordingly,
  `Papers.arxiv_2605_27029.resistance_tangentCircleUpper` and
  `Papers.arxiv_2605_27029.resistance_tangentCircleLower` impose the sharp acute-sector
  hypothesis $v_0 \in (0, \pi / 2)$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_27029

/-! ### Circular arcs and cone-tangent circles in the Euclidean plane -/

section AerodynamicCircle

/-- Origin-centered circular arc $u(v) = R$ in polar coordinates on $\mathbb{R}^2$. -/
def circularArc (R : ℝ) (_ : ℝ) : ℝ := R
theorem circularArc_def (R : ℝ) : circularArc R = fun _ ↦ R := rfl
@[simp, grind =] theorem circularArc_apply (R v : ℝ) : circularArc R v = R := rfl

/-- Outer polar branch $u(v) = u_c(\cos v + \sqrt{\cos^2 v - \cos^2 v_0})$ of the circle centered
at $(u_c, 0)$ tangent to the rays $v = \pm v_0$. -/
def tangentCircleUpper (uc v₀ v : ℝ) : ℝ :=
  uc * (Real.cos v + √(Real.cos v ^ 2 - Real.cos v₀ ^ 2))
theorem tangentCircleUpper_def (uc v₀ : ℝ) :
    tangentCircleUpper uc v₀ = fun v ↦ uc * (Real.cos v + √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) :=
  rfl
@[simp, grind =] theorem tangentCircleUpper_apply (uc v₀ v : ℝ) :
    tangentCircleUpper uc v₀ v = uc * (Real.cos v + √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) := rfl

/-- Inner polar branch $u(v) = u_c(\cos v - \sqrt{\cos^2 v - \cos^2 v_0})$ of the circle centered
at $(u_c, 0)$ tangent to the rays $v = \pm v_0$. -/
def tangentCircleLower (uc v₀ v : ℝ) : ℝ :=
  uc * (Real.cos v - √(Real.cos v ^ 2 - Real.cos v₀ ^ 2))
theorem tangentCircleLower_def (uc v₀ : ℝ) :
    tangentCircleLower uc v₀ = fun v ↦ uc * (Real.cos v - √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) :=
  rfl
@[simp, grind =] theorem tangentCircleLower_apply (uc v₀ v : ℝ) :
    tangentCircleLower uc v₀ v = uc * (Real.cos v - √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) := rfl

private lemma cos_pos_and_disc_nonneg {v₀ v : ℝ} (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Icc (-v₀) v₀) :
    0 < Real.cos v₀ ∧ 0 < Real.cos v ∧ 0 ≤ Real.cos v ^ 2 - Real.cos v₀ ^ 2 := by
  have hcos₀ : 0 < Real.cos v₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hv₀.1, Real.pi_pos], hv₀.2⟩
  have habs : |v| ≤ v₀ := abs_le.mpr hv
  have hv_Icc : |v| ∈ Icc 0 Real.pi := ⟨abs_nonneg v, by linarith [habs, hv₀.2, Real.pi_pos]⟩
  have hv₀_Icc : v₀ ∈ Icc 0 Real.pi := ⟨hv₀.1.le, by linarith [hv₀.2, Real.pi_pos]⟩
  have hle : Real.cos v₀ ≤ Real.cos v :=
    Real.cos_abs v ▸ Real.strictAntiOn_cos.antitoneOn hv_Icc hv₀_Icc habs
  exact ⟨hcos₀, hcos₀.trans_le hle, sub_nonneg.mpr (pow_le_pow_left₀ hcos₀.le hle 2)⟩

private lemma disc_pos_of_mem_Ioo {v₀ v : ℝ} (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Ioo (-v₀) v₀) : 0 < Real.cos v ^ 2 - Real.cos v₀ ^ 2 := by
  obtain ⟨hcos₀, -, -⟩ := cos_pos_and_disc_nonneg hv₀ (Ioo_subset_Icc_self hv)
  have habs : |v| < v₀ := abs_lt.mpr hv
  have hv_Icc : |v| ∈ Icc 0 Real.pi := ⟨abs_nonneg v, by linarith [habs, hv₀.2, Real.pi_pos]⟩
  have hv₀_Icc : v₀ ∈ Icc 0 Real.pi := ⟨hv₀.1.le, by linarith [hv₀.2, Real.pi_pos]⟩
  have hlt : Real.cos v₀ < Real.cos v :=
    Real.cos_abs v ▸ Real.strictAntiOn_cos hv_Icc hv₀_Icc habs
  exact sub_pos.mpr (pow_lt_pow_left₀ hlt hcos₀.le two_ne_zero)

/-- Strict positivity of `tangentCircleUpper uc v₀` across the sector `[-v₀, v₀]`. -/
theorem tangentCircleUpper_pos {uc v₀ v : ℝ} (huc : 0 < uc) (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Icc (-v₀) v₀) : 0 < tangentCircleUpper uc v₀ v := by
  obtain ⟨-, hcosv, -⟩ := cos_pos_and_disc_nonneg hv₀ hv
  rw [tangentCircleUpper_apply]
  exact mul_pos huc (add_pos_of_pos_of_nonneg hcosv (Real.sqrt_nonneg _))

/-- Strict positivity of `tangentCircleLower uc v₀` across the sector `[-v₀, v₀]`. -/
theorem tangentCircleLower_pos {uc v₀ v : ℝ} (huc : 0 < uc) (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Icc (-v₀) v₀) : 0 < tangentCircleLower uc v₀ v := by
  obtain ⟨hcos₀, hcosv, hdisc⟩ := cos_pos_and_disc_nonneg hv₀ hv
  rw [tangentCircleLower_apply]
  have hsqrt : √(Real.cos v ^ 2 - Real.cos v₀ ^ 2) < Real.cos v :=
    (Real.sqrt_lt_sqrt hdisc (by linarith [sq_pos_of_pos hcos₀])).trans_eq (Real.sqrt_sq hcosv.le)
  exact mul_pos huc (sub_pos.mpr hsqrt)

/-- Radial-domain membership of `tangentCircleUpper uc v₀` in `euclideanGeodesicSurface`. -/
theorem tangentCircleUpper_mem_radialDomain {uc v₀ v : ℝ} (huc : 0 < uc)
    (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2)) (hv : v ∈ Icc (-v₀) v₀) :
    tangentCircleUpper uc v₀ v ∈ euclideanGeodesicSurface.radialDomain :=
  euclideanGeodesicSurface_radialDomain ▸ tangentCircleUpper_pos huc hv₀ hv
/-- Radial-domain membership of `tangentCircleLower uc v₀` in `euclideanGeodesicSurface`. -/
theorem tangentCircleLower_mem_radialDomain {uc v₀ v : ℝ} (huc : 0 < uc)
    (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2)) (hv : v ∈ Icc (-v₀) v₀) :
    tangentCircleLower uc v₀ v ∈ euclideanGeodesicSurface.radialDomain :=
  euclideanGeodesicSurface_radialDomain ▸ tangentCircleLower_pos huc hv₀ hv

/-- Polar circle equation $u^2 - 2 u u_c \cos v + u_c^2 \cos^2 v_0 = 0$ for `tangentCircleUpper`. -/
theorem tangentCircleUpper_polar_eq {uc v₀ v : ℝ} (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Icc (-v₀) v₀) :
    (tangentCircleUpper uc v₀ v) ^ 2 - 2 * (tangentCircleUpper uc v₀ v) * uc * Real.cos v +
      uc ^ 2 * Real.cos v₀ ^ 2 = 0 := by
  rw [tangentCircleUpper_apply]
  linear_combination uc ^ 2 * Real.sq_sqrt (cos_pos_and_disc_nonneg hv₀ hv).2.2
/-- Polar circle equation $u^2 - 2 u u_c \cos v + u_c^2 \cos^2 v_0 = 0$ for `tangentCircleLower`. -/
theorem tangentCircleLower_polar_eq {uc v₀ v : ℝ} (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Icc (-v₀) v₀) :
    (tangentCircleLower uc v₀ v) ^ 2 - 2 * (tangentCircleLower uc v₀ v) * uc * Real.cos v +
      uc ^ 2 * Real.cos v₀ ^ 2 = 0 := by
  rw [tangentCircleLower_apply]
  linear_combination uc ^ 2 * Real.sq_sqrt (cos_pos_and_disc_nonneg hv₀ hv).2.2

/-- Left tangency radius `tangentCircleUpper uc v₀ (-v₀) = uc * cos v₀`. -/
theorem tangentCircleUpper_neg_self (uc v₀ : ℝ) :
    tangentCircleUpper uc v₀ (-v₀) = uc * Real.cos v₀ := by simp
/-- Right tangency radius `tangentCircleUpper uc v₀ v₀ = uc * cos v₀`. -/
theorem tangentCircleUpper_self (uc v₀ : ℝ) :
    tangentCircleUpper uc v₀ v₀ = uc * Real.cos v₀ := by simp
/-- Left tangency radius `tangentCircleLower uc v₀ (-v₀) = uc * cos v₀`. -/
theorem tangentCircleLower_neg_self (uc v₀ : ℝ) :
    tangentCircleLower uc v₀ (-v₀) = uc * Real.cos v₀ := by simp
/-- Right tangency radius `tangentCircleLower uc v₀ v₀ = uc * cos v₀`. -/
theorem tangentCircleLower_self (uc v₀ : ℝ) :
    tangentCircleLower uc v₀ v₀ = uc * Real.cos v₀ := by simp

/-- Resistance $\mathcal{R}[C_{\mathrm{arc}}] = 2 v_0$ of a circular arc of radius $R > 0$ on
$[-v_0, v_0]$ in $\mathbb{R}^2$. -/
theorem resistance_circularArc {R : ℝ} (hR : 0 < R) (v₀ : ℝ) :
    euclideanGeodesicSurface.resistance (circularArc R) (-v₀) v₀ = 2 * v₀ := by
  rw [GeodesicSurface.resistance_def]
  have hcongr : ∀ v : ℝ,
      euclideanGeodesicSurface.graphLagrangian (circularArc R v) (deriv (circularArc R) v) = 1 :=
    fun v ↦ by
      rw [GeodesicSurface.graphLagrangian_apply, circularArc_def, deriv_const,
        euclideanGeodesicSurface_warping]
      simp [pow_ne_zero 2 hR.ne']
  simp_rw [hcongr]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma hasDerivAt_sqrt_cos_sq_sub {v₀ v : ℝ} (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2))
    (hv : v ∈ Ioo (-v₀) v₀) :
    HasDerivAt (fun t ↦ √(Real.cos t ^ 2 - Real.cos v₀ ^ 2))
      (-Real.cos v * Real.sin v / √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) v := by
  have hdisc := disc_pos_of_mem_Ioo hv₀ hv
  have hcos2 : HasDerivAt (fun t ↦ Real.cos t ^ 2 - Real.cos v₀ ^ 2)
      (2 * Real.cos v * (-Real.sin v)) v := by
    convert ((Real.hasDerivAt_cos v).fun_pow 2).sub_const (Real.cos v₀ ^ 2) using 1; ring
  convert hcos2.sqrt hdisc.ne' using 1
  field_simp [Real.sqrt_ne_zero'.mpr hdisc]

private lemma integral_cos_sq_sub_div_sin_sq {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2)) :
    ∫ v in (-v₀)..v₀, (Real.cos v ^ 2 - Real.cos v₀ ^ 2) / Real.sin v₀ ^ 2 =
      Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2) := by
  have hs0_ne : Real.sin v₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hv₀.1 (by linarith [hv₀.2, Real.pi_pos])).ne'
  let F : ℝ → ℝ := fun v ↦
    (v * (1 - 2 * Real.cos v₀ ^ 2) + Real.sin v * Real.cos v) / (2 * Real.sin v₀ ^ 2)
  have hderiv : ∀ v ∈ uIcc (-v₀) v₀,
      HasDerivAt F ((Real.cos v ^ 2 - Real.cos v₀ ^ 2) / Real.sin v₀ ^ 2) v := fun v _ ↦ by
    have h1 := (hasDerivAt_id' v).mul_const (1 - 2 * Real.cos v₀ ^ 2)
    have h2 := (Real.hasDerivAt_sin v).fun_mul (Real.hasDerivAt_cos v)
    convert (h1.fun_add h2).div_const (2 * Real.sin v₀ ^ 2) using 1
    field_simp [hs0_ne]; ring_nf; rw [Real.sin_sq]; ring
  have hint : IntervalIntegrable
      (fun v ↦ (Real.cos v ^ 2 - Real.cos v₀ ^ 2) / Real.sin v₀ ^ 2) volume (-v₀) v₀ :=
    (((Real.continuous_cos.pow 2).sub continuous_const).div_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.cot_eq_cos_div_sin]
  simp only [F, Real.sin_neg, Real.cos_neg]
  field_simp [hs0_ne]; rw [Real.cos_sq']; ring

private lemma resistance_of_tangent_circle_branch {u : ℝ → ℝ} {v₀ ε : ℝ}
    (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2)) (hε : ε ^ 2 = 1) (hpos : ∀ v ∈ Ioo (-v₀) v₀, 0 < u v)
    (hderiv : ∀ v ∈ Ioo (-v₀) v₀,
      HasDerivAt u (ε * (Real.sin v / √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) * u v) v) :
    euclideanGeodesicSurface.resistance u (-v₀) v₀ =
      Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2) := by
  have hv_le : -v₀ ≤ v₀ := by linarith [hv₀.1]
  have hs0_ne : Real.sin v₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hv₀.1 (by linarith [hv₀.2, Real.pi_pos])).ne'
  rw [GeodesicSurface.resistance_def]
  have hae : ∀ᵐ v ∂volume.restrict (uIoc (-v₀) v₀),
      euclideanGeodesicSurface.graphLagrangian (u v) (deriv u v) =
        (Real.cos v ^ 2 - Real.cos v₀ ^ 2) / Real.sin v₀ ^ 2 := by
    rw [uIoc_of_le hv_le, ae_restrict_iff' measurableSet_Ioc]
    refine Filter.mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton v₀)) fun v hv_ne hv_mem ↦
      ?_
    have hv_Ioo : v ∈ Ioo (-v₀) v₀ :=
      ⟨hv_mem.1, lt_of_le_of_ne hv_mem.2 fun h ↦ hv_ne (mem_singleton_iff.mpr h)⟩
    have hdisc := disc_pos_of_mem_Ioo hv₀ hv_Ioo
    have huv_ne : u v ≠ 0 := (hpos v hv_Ioo).ne'
    rw [(hderiv v hv_Ioo).deriv, GeodesicSurface.graphLagrangian_apply,
      euclideanGeodesicSurface_warping]
    have hden : (ε * (Real.sin v / √(Real.cos v ^ 2 - Real.cos v₀ ^ 2)) * u v) ^ 2 + (u v) ^ 2 =
        (Real.sin v₀ ^ 2 / (Real.cos v ^ 2 - Real.cos v₀ ^ 2)) * (u v) ^ 2 := by
      rw [mul_pow, mul_pow, hε, one_mul, div_pow, Real.sq_sqrt hdisc.le]
      field_simp [hdisc.ne']; rw [Real.sin_sq v, Real.sin_sq v₀]; ring
    rw [hden]; field_simp [huv_ne, hdisc.ne', hs0_ne]
  rw [intervalIntegral.integral_congr_ae_restrict hae]
  exact integral_cos_sq_sub_div_sin_sq hv₀

/-- Resistance $\mathcal{R}[C_{\mathrm{tan}}] = \cot v_0 + v_0(1 - \cot^2 v_0)$ of the outer
cone-tangent circular arc `tangentCircleUpper uc v₀` on $[-v_0, v_0]$ ($0 < v_0 < \pi / 2$). -/
theorem resistance_tangentCircleUpper {uc v₀ : ℝ} (huc : 0 < uc)
    (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2)) :
    euclideanGeodesicSurface.resistance (tangentCircleUpper uc v₀) (-v₀) v₀ =
      Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2) := by
  refine resistance_of_tangent_circle_branch (ε := -1) hv₀ (by norm_num)
    (fun v hv ↦ tangentCircleUpper_pos huc hv₀ (Ioo_subset_Icc_self hv)) fun v hv ↦ ?_
  have hsqrt_ne := Real.sqrt_ne_zero'.mpr (disc_pos_of_mem_Ioo hv₀ hv)
  convert ((Real.hasDerivAt_cos v).fun_add (hasDerivAt_sqrt_cos_sq_sub hv₀ hv)).const_mul uc using 1
  · exact tangentCircleUpper_def uc v₀
  · rw [tangentCircleUpper_apply]; field_simp [hsqrt_ne]; ring

/-- Resistance $\mathcal{R}[C_{\mathrm{tan}}] = \cot v_0 + v_0(1 - \cot^2 v_0)$ of the inner
cone-tangent circular arc `tangentCircleLower uc v₀` on $[-v_0, v_0]$ ($0 < v_0 < \pi / 2$). -/
theorem resistance_tangentCircleLower {uc v₀ : ℝ} (huc : 0 < uc)
    (hv₀ : v₀ ∈ Ioo 0 (Real.pi / 2)) :
    euclideanGeodesicSurface.resistance (tangentCircleLower uc v₀) (-v₀) v₀ =
      Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2) := by
  refine resistance_of_tangent_circle_branch (ε := 1) hv₀ (by norm_num)
    (fun v hv ↦ tangentCircleLower_pos huc hv₀ (Ioo_subset_Icc_self hv)) fun v hv ↦ ?_
  have hsqrt_ne := Real.sqrt_ne_zero'.mpr (disc_pos_of_mem_Ioo hv₀ hv)
  convert ((Real.hasDerivAt_cos v).fun_sub (hasDerivAt_sqrt_cos_sq_sub hv₀ hv)).const_mul uc using 1
  · exact tangentCircleLower_def uc v₀
  · rw [tangentCircleLower_apply]; field_simp [hsqrt_ne]; ring

/-- Narrow-sector asymptotic ratio
$\lim_{v_0 \to 0^+} \frac{\cot v_0 + v_0(1 - \cot^2 v_0)}{2 v_0} = \frac{2}{3}$. -/
theorem tendsto_tangentCircle_ratio_zero :
    Tendsto (fun v₀ ↦ (Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2)) / (2 * v₀))
      (𝓝[>] 0) (𝓝 (2 / 3)) := by
  let num : ℝ → ℝ := fun x ↦ (Real.sin (2 * x) / 2 - x * Real.cos (2 * x)) / x ^ 3
  let den : ℝ → ℝ := fun x ↦ 2 * (Real.sin x / x) ^ 2
  have hsq0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto num (𝓝[>] 0) (𝓝 (4 / 3)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hsq0
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_pos : 0 < x := hx.1
    have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3
    have habs2_eq : |2 * x| = 2 * x := abs_of_pos (by linarith)
    have habs2 : |2 * x| ≤ 1 := by linarith [hx.2]
    have hsb := Real.sin_bound habs2
    have hcb := Real.cos_bound habs2
    rw [habs2_eq] at hsb hcb
    have hsplit : num x - 4 / 3 =
        ((Real.sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)) / 2 -
          x * (Real.cos (2 * x) - (1 - (2 * x) ^ 2 / 2))) / x ^ 3 := by
      simp only [num]; field_simp [hx_pos.ne']; ring
    rw [Real.norm_eq_abs, hsplit, abs_div, abs_of_pos hx3_pos, div_le_iff₀ hx3_pos]
    have htri : |(Real.sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)) / 2 -
          x * (Real.cos (2 * x) - (1 - (2 * x) ^ 2 / 2))| ≤
        |Real.sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)| / 2 +
          x * |Real.cos (2 * x) - (1 - (2 * x) ^ 2 / 2)| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two, abs_mul, abs_of_pos hx_pos]
    have h1 : |Real.sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)| / 2 ≤ 4 / 25 * x ^ 5 := by linarith
    have h2 : x * |Real.cos (2 * x) - (1 - (2 * x) ^ 2 / 2)| ≤ 5 / 6 * x ^ 5 := by
      linarith [mul_le_mul_of_nonneg_left hcb hx_pos.le]
    linarith [pow_nonneg hx_pos.le 5]
  have hsinc : Tendsto (fun x ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have hden : Tendsto den (𝓝[>] 0) (𝓝 2) := by simpa [den] using (hsinc.pow 2).const_mul 2
  have hdiv := hnum.div hden two_ne_zero
  rw [show (4 / 3 : ℝ) / 2 = 2 / 3 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_le_one hx.1 hx.2.le).ne'
  simp only [Pi.div_apply, num, den, Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.cos_two_mul']
  field_simp [hx.1.ne', hsin_ne]; ring

/-- Half-plane asymptotic ratio
$\lim_{v_0 \to (\pi/2)^-} \frac{\cot v_0 + v_0(1 - \cot^2 v_0)}{2 v_0} = \frac{1}{2}$. -/
theorem tendsto_tangentCircle_ratio_pi_div_two :
    Tendsto (fun v₀ ↦ (Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2)) / (2 * v₀))
      (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2)) := by
  have hsin_ne : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hden_ne : 2 * (Real.pi / 2) ≠ 0 := mul_ne_zero two_ne_zero (half_pos Real.pi_pos).ne'
  have hcot_cont : ContinuousAt Real.cot (Real.pi / 2) := by
    rw [funext Real.cot_eq_cos_div_sin]
    exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin_ne
  have hcont : ContinuousAt
      (fun v₀ ↦ (Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2)) / (2 * v₀)) (Real.pi / 2) :=
    (hcot_cont.add (continuousAt_id.mul (continuousAt_const.sub (hcot_cont.pow 2)))).div
      (continuousAt_const.mul continuousAt_id) hden_ne
  have hval : (Real.cot (Real.pi / 2) + (Real.pi / 2) * (1 - Real.cot (Real.pi / 2) ^ 2)) /
      (2 * (Real.pi / 2)) = 1 / 2 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    field_simp [Real.pi_ne_zero]; ring
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Obtuse-sector sharpness witness at $v_0 = 3\pi / 4 \in (0, \pi)$: the expression
$\cot v_0 + v_0(1 - \cot^2 v_0)$ equals $-1 < 0$ whereas `euclideanGeodesicSurface.resistance` is
nonnegative for every profile on $[-v_0, v_0]$, and the tangent-circle discriminant
$\cos^2(\pi / 2) - \cos^2 v_0$ is negative inside $[-v_0, v_0]$. -/
theorem obtuse_sector_cot_formula_neg :
    let v₀ := 3 * Real.pi / 4
    (0 < v₀ ∧ v₀ < Real.pi) ∧
      Real.cot v₀ + v₀ * (1 - Real.cot v₀ ^ 2) = -1 ∧
      (∀ u : ℝ → ℝ, 0 ≤ euclideanGeodesicSurface.resistance u (-v₀) v₀) ∧
      Real.pi / 2 ∈ Icc (-v₀) v₀ ∧
      Real.cos (Real.pi / 2) ^ 2 - Real.cos v₀ ^ 2 < 0 := by
  intro v₀
  have hsub : v₀ = Real.pi - Real.pi / 4 := by dsimp [v₀]; ring
  have hcos : Real.cos v₀ = -(√2 / 2) := by rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin v₀ = √2 / 2 := by rw [hsub, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcot : Real.cot v₀ = -1 := by
    rw [Real.cot_eq_cos_div_sin, hcos, hsin, neg_div_self (by positivity)]
  refine ⟨⟨by dsimp [v₀]; positivity, by dsimp [v₀]; linarith [Real.pi_pos]⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcot]; ring
  · intro u; rw [GeodesicSurface.resistance_def]
    refine intervalIntegral.integral_nonneg (by dsimp [v₀]; linarith [Real.pi_pos]) fun v _ ↦ ?_
    rw [GeodesicSurface.graphLagrangian_apply]; positivity
  · constructor <;> dsimp [v₀] <;> linarith [Real.pi_pos]
  · rw [Real.cos_pi_div_two, hcos, neg_sq, div_pow, Real.sq_sqrt zero_le_two]; norm_num

end AerodynamicCircle

/-! ### Unconstrained initial-value admissibility and polar segments -/

section PolarSegmentAndUnconstrained

/-- Polar parametrization $u(v) = \frac{u_1}{u_1 \cos v + \sin v}$ of the Euclidean line segment
joining $(1, 0)$ to $(u_1, \pi / 2)$ across $[0, \pi / 2]$. -/
def polarSegment (u₁ v : ℝ) : ℝ := u₁ / (u₁ * Real.cos v + Real.sin v)
theorem polarSegment_def (u₁ : ℝ) :
    polarSegment u₁ = fun v ↦ u₁ / (u₁ * Real.cos v + Real.sin v) := rfl
@[simp, grind =] theorem polarSegment_apply (u₁ v : ℝ) :
    polarSegment u₁ v = u₁ / (u₁ * Real.cos v + Real.sin v) := rfl

private lemma polarSegment_denom_pos {u₁ v : ℝ} (hu₁ : 0 < u₁) (hv : v ∈ Icc 0 (Real.pi / 2)) :
    0 < u₁ * Real.cos v + Real.sin v := by
  have hcos : 0 ≤ Real.cos v :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have hsin : 0 ≤ Real.sin v :=
    Real.sin_nonneg_of_mem_Icc ⟨hv.1, by linarith [hv.2, Real.pi_pos]⟩
  by_cases hs0 : Real.sin v = 0
  · have hc2 : Real.cos v ^ 2 = 1 := by rw [Real.cos_sq', hs0]; ring
    rw [hs0, add_zero]; exact mul_pos hu₁ (by nlinarith)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hu₁.le hcos) (lt_of_le_of_ne hsin (Ne.symm hs0))

/-- Right-endpoint evaluation `polarSegment u₁ (π / 2) = u₁`. -/
theorem polarSegment_pi_div_two (u₁ : ℝ) : polarSegment u₁ (Real.pi / 2) = u₁ := by
  simp [polarSegment_apply]

/-- Admissibility `polarSegment u₁ ∈ euclideanGeodesicSurface.AdmissibleInitial 1 0 (π / 2)` for
`0 < u₁`. -/
theorem polarSegment_mem_admissibleInitial {u₁ : ℝ} (hu₁ : 0 < u₁) :
    polarSegment u₁ ∈ euclideanGeodesicSurface.AdmissibleInitial 1 0 (Real.pi / 2) := by
  rw [GeodesicSurface.mem_admissibleInitial_iff]
  have hcd : ContDiffOn ℝ 1 (polarSegment u₁) (Icc 0 (Real.pi / 2)) :=
    contDiffOn_const.div
      ((contDiff_const.mul Real.contDiff_cos).add Real.contDiff_sin).contDiffOn
      fun v hv ↦ (polarSegment_denom_pos hu₁ hv).ne'
  refine ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le (half_pos Real.pi_pos).le]),
    fun v hv ↦ ?_, by simp [polarSegment_apply, hu₁.ne']⟩
  rw [euclideanGeodesicSurface_radialDomain, mem_Ioi, polarSegment_apply]
  exact div_pos hu₁ (polarSegment_denom_pos hu₁ hv)

/-- Resistance $\mathcal{R}[u] = \frac{\pi}{4} + \frac{u_1}{1 + u_1^2}$ of `polarSegment u₁` on
$[0, \pi / 2]$ for $u_1 > 0$. -/
theorem resistance_polarSegment {u₁ : ℝ} (hu₁ : 0 < u₁) :
    euclideanGeodesicSurface.resistance (polarSegment u₁) 0 (Real.pi / 2) =
      Real.pi / 4 + u₁ / (1 + u₁ ^ 2) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have h1u : 1 + u₁ ^ 2 ≠ 0 := by positivity
  rw [GeodesicSurface.resistance_def]
  have hcongr : EqOn
      (fun v ↦ euclideanGeodesicSurface.graphLagrangian (polarSegment u₁ v)
        (deriv (polarSegment u₁) v))
      (fun v ↦ (u₁ * Real.cos v + Real.sin v) ^ 2 / (1 + u₁ ^ 2)) (uIcc 0 (Real.pi / 2)) := by
    rw [uIcc_of_le hpi2]; intro v hv; dsimp only
    have hD_ne : u₁ * Real.cos v + Real.sin v ≠ 0 := (polarSegment_denom_pos hu₁ hv).ne'
    have hdD := ((Real.hasDerivAt_cos v).const_mul u₁).fun_add (Real.hasDerivAt_sin v)
    have hd : HasDerivAt (polarSegment u₁)
        (-(u₁ * (u₁ * (-Real.sin v) + Real.cos v)) / (u₁ * Real.cos v + Real.sin v) ^ 2) v := by
      convert (hasDerivAt_const v u₁).fun_div hdD hD_ne using 1
      · ext y; simp [polarSegment_apply, div_eq_mul_inv]
      · ring
    rw [hd.deriv, GeodesicSurface.graphLagrangian_apply, euclideanGeodesicSurface_warping,
      polarSegment_apply]
    have hsum : (-(u₁ * (u₁ * (-Real.sin v) + Real.cos v)) /
          (u₁ * Real.cos v + Real.sin v) ^ 2) ^ 2 +
        (u₁ / (u₁ * Real.cos v + Real.sin v)) ^ 2 =
        u₁ ^ 2 * (1 + u₁ ^ 2) / (u₁ * Real.cos v + Real.sin v) ^ 4 := by
      field_simp [hD_ne]; ring_nf; rw [Real.sin_sq]; ring
    rw [hsum]; field_simp [hD_ne, hu₁.ne', h1u]
  rw [intervalIntegral.integral_congr hcongr]
  let G : ℝ → ℝ := fun v ↦
    ((1 + u₁ ^ 2) * v / 2 + (u₁ ^ 2 - 1) * (Real.sin v * Real.cos v) / 2 +
      u₁ * Real.sin v ^ 2) / (1 + u₁ ^ 2)
  have hG_deriv : ∀ v ∈ uIcc 0 (Real.pi / 2),
      HasDerivAt G ((u₁ * Real.cos v + Real.sin v) ^ 2 / (1 + u₁ ^ 2)) v := fun v _ ↦ by
    have h1 := ((hasDerivAt_id' v).const_mul (1 + u₁ ^ 2)).div_const 2
    have h2 := (((Real.hasDerivAt_sin v).fun_mul (Real.hasDerivAt_cos v)).const_mul
      (u₁ ^ 2 - 1)).div_const 2
    have h3 := ((Real.hasDerivAt_sin v).fun_pow 2).const_mul u₁
    convert ((h1.fun_add h2).fun_add h3).div_const (1 + u₁ ^ 2) using 1
    field_simp [h1u]; ring_nf; rw [Real.sin_sq]; ring
  have hint : IntervalIntegrable
      (fun v ↦ (u₁ * Real.cos v + Real.sin v) ^ 2 / (1 + u₁ ^ 2)) volume 0 (Real.pi / 2) :=
    ((((continuous_const.mul Real.continuous_cos).add Real.continuous_sin).pow 2).div_const
      _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
  simp only [G, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two,
    Real.cos_pi_div_two, one_pow, zero_pow two_ne_zero, add_zero]
  field_simp [h1u]; ring

/-- Large-height limit $\lim_{u_1 \to \infty} \mathcal{R}[\mathrm{polarSegment}(u_1)] = \pi / 4$. -/
theorem tendsto_resistance_polarSegment_atTop :
    Tendsto (fun u₁ ↦ euclideanGeodesicSurface.resistance (polarSegment u₁) 0 (Real.pi / 2))
      atTop (𝓝 (Real.pi / 4)) := by
  have htail : Tendsto (fun u₁ : ℝ ↦ u₁ / (1 + u₁ ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun u₁ hu₁ ↦ by positivity)
      (eventually_gt_atTop 0 |>.mono fun u₁ hu₁ ↦ ?_) tendsto_inv_atTop_zero
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hu₁]; nlinarith
  have hsum : Tendsto (fun u₁ : ℝ ↦ Real.pi / 4 + u₁ / (1 + u₁ ^ 2)) atTop (𝓝 (Real.pi / 4)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  exact hsum.congr' (eventually_gt_atTop 0 |>.mono fun u₁ hu₁ ↦ (resistance_polarSegment hu₁).symm)

namespace GeodesicSurface

/-- Strict positivity $0 < \mathcal{R}[u]$ for every profile $u \in \mathcal{C}_0$ on a non-trivial
interval $v_0 < v_1$. -/
theorem resistance_pos_of_mem_admissibleInitial (S : GeodesicSurface) {u : ℝ → ℝ}
    {u₀ v₀ v₁ : ℝ} (hv : v₀ < v₁) (hu : u ∈ S.AdmissibleInitial u₀ v₀ v₁) :
    0 < S.resistance u v₀ v₁ := by
  rw [mem_admissibleInitial_iff] at hu
  obtain ⟨hu_pw, hdom, hu₀_eq⟩ := hu
  have hu₀ : u₀ ∈ S.radialDomain := hu₀_eq ▸ hdom v₀ ⟨le_rfl, hv.le⟩
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
  have hy_pw := S.isPiecewiseC1On_radialPotential_comp hv.le hu_pw hu₀ hdom
  rw [S.resistance_eq_potential_integral hv.le hu_pw hu₀ hdom]
  obtain ⟨M, hM_pos, hM⟩ := hy_pw.isBounded_image_deriv.exists_pos_norm_le
  have hbound : ∀ v ∈ Icc v₀ v₁, |deriv y v| ≤ M := fun v hv_mem ↦ by
    simpa only [Real.norm_eq_abs] using hM (deriv y v) ⟨v, (uIcc_of_le hv.le).symm ▸ hv_mem, rfl⟩
  have hψ : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity
  have hint : IntervalIntegrable (fun v ↦ 1 / (1 + (deriv y v) ^ 2)) volume v₀ v₁ := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hψ.comp_aestronglyMeasurable
        hy_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc)
      (.of_forall fun v ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg (deriv y v)]) (by positivity)
  have hmono : ∫ _v in v₀..v₁, 1 / (1 + M ^ 2) ≤ ∫ v in v₀..v₁, 1 / (1 + (deriv y v) ^ 2) := by
    refine intervalIntegral.integral_mono_on hv.le intervalIntegrable_const hint fun v hv_mem ↦ ?_
    have hsq := sq_le_sq.mpr ((hbound v hv_mem).trans_eq (abs_of_pos hM_pos).symm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (mul_pos (sub_pos.mpr hv) (by positivity)).trans_le hmono

end GeodesicSurface

/-- Admissibility of logarithmic spirals $v \mapsto u_0 e^{k(v - v_0)}$ in
`euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁` for $u_0 > 0$. -/
theorem expSpiral_mem_admissibleInitial {u₀ : ℝ} (hu₀ : 0 < u₀) (k v₀ v₁ : ℝ) :
    (fun v ↦ u₀ * Real.exp (k * (v - v₀))) ∈
      euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁ := by
  rw [GeodesicSurface.mem_admissibleInitial_iff]
  have hcd : ContDiff ℝ 1 (fun v ↦ u₀ * Real.exp (k * (v - v₀))) :=
    contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn hcd.contDiffOn, fun v _ ↦ ?_, by simp⟩
  rw [euclideanGeodesicSurface_radialDomain, mem_Ioi]; exact mul_pos hu₀ (Real.exp_pos _)

/-- Resistance $\mathcal{R}[u_k] = \frac{v_1 - v_0}{1 + k^2}$ of the logarithmic spiral
$u_k(v) = u_0 e^{k(v - v_0)}$ in $\mathbb{R}^2$ ($u_0 > 0$). -/
theorem resistance_expSpiral {u₀ : ℝ} (hu₀ : 0 < u₀) (k v₀ v₁ : ℝ) :
    euclideanGeodesicSurface.resistance (fun v ↦ u₀ * Real.exp (k * (v - v₀))) v₀ v₁ =
      (v₁ - v₀) / (1 + k ^ 2) := by
  rw [GeodesicSurface.resistance_def]
  have hcongr : ∀ v : ℝ,
      euclideanGeodesicSurface.graphLagrangian (u₀ * Real.exp (k * (v - v₀)))
          (deriv (fun t ↦ u₀ * Real.exp (k * (t - v₀))) v) = 1 / (1 + k ^ 2) := fun v ↦ by
    have hlin := ((hasDerivAt_id' v).sub_const v₀).const_mul k
    have hd : HasDerivAt (fun t ↦ u₀ * Real.exp (k * (t - v₀)))
        (k * (u₀ * Real.exp (k * (v - v₀)))) v := by
      convert ((Real.hasDerivAt_exp (k * (v - v₀))).comp v hlin).const_mul u₀ using 1
      · ext t; simp [Function.comp_apply]
      · ring
    rw [hd.deriv, GeodesicSurface.graphLagrangian_apply, euclideanGeodesicSurface_warping]
    field_simp [(mul_pos hu₀ (Real.exp_pos _)).ne', show 1 + k ^ 2 ≠ 0 by positivity]; ring
  simp_rw [hcongr]; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]

/-- Vanishing high-slope limit
$\lim_{k \to \infty} \mathcal{R}[v \mapsto u_0 e^{k(v - v_0)}] = 0$ in $\mathbb{R}^2$. -/
theorem tendsto_resistance_expSpiral_atTop {u₀ : ℝ} (hu₀ : 0 < u₀) (v₀ v₁ : ℝ) :
    Tendsto
      (fun k ↦ euclideanGeodesicSurface.resistance (fun v ↦ u₀ * Real.exp (k * (v - v₀))) v₀ v₁)
      atTop (𝓝 0) := by
  simp_rw [resistance_expSpiral hu₀]
  have hinv : Tendsto (fun k : ℝ ↦ (1 + k ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_id))
  simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv

/-- Zero infimum $\inf_{u \in \mathcal{C}_0} \mathcal{R}[u] = 0$ on
`euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁` ($u_0 > 0$, $v_0 < v_1$). -/
theorem sInf_resistance_euclidean_admissibleInitial {u₀ v₀ v₁ : ℝ} (hu₀ : 0 < u₀) (hv : v₀ < v₁) :
    sInf ((fun u ↦ euclideanGeodesicSurface.resistance u v₀ v₁) ''
      euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁) = 0 := by
  let A := (fun u ↦ euclideanGeodesicSurface.resistance u v₀ v₁) ''
    euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁
  have hpos_le : ∀ r ∈ A, 0 ≤ r := by
    rintro _ ⟨u, hu, rfl⟩
    exact (euclideanGeodesicSurface.resistance_pos_of_mem_admissibleInitial hv hu).le
  refine le_antisymm ?_
    (le_csInf (Set.Nonempty.image _ ⟨_, expSpiral_mem_admissibleInitial hu₀ 1 v₀ v₁⟩) hpos_le)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_resistance_expSpiral_atTop hu₀ v₀ v₁) fun k ↦
      csInf_le ⟨0, hpos_le⟩ ⟨_, expSpiral_mem_admissibleInitial hu₀ k v₀ v₁, rfl⟩

/-- Non-existence of a global resistance minimizer in the unconstrained initial-value class
`euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁` ($u_0 > 0$, $v_0 < v_1$). -/
theorem no_global_minimizer_euclidean_admissibleInitial {u₀ v₀ v₁ : ℝ} (hu₀ : 0 < u₀)
    (hv : v₀ < v₁) :
    ¬ ∃ u ∈ euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁,
      ∀ w ∈ euclideanGeodesicSurface.AdmissibleInitial u₀ v₀ v₁,
        euclideanGeodesicSurface.resistance u v₀ v₁ ≤
          euclideanGeodesicSurface.resistance w v₀ v₁ := by
  rintro ⟨u, hu, hmin⟩
  have hpos := euclideanGeodesicSurface.resistance_pos_of_mem_admissibleInitial hv hu
  obtain ⟨k, hk⟩ :=
    ((tendsto_resistance_expSpiral_atTop hu₀ v₀ v₁).eventually (gt_mem_nhds hpos)).exists
  exact hk.not_ge (hmin _ (expSpiral_mem_admissibleInitial hu₀ k v₀ v₁))

end PolarSegmentAndUnconstrained

namespace GeodesicSurface

/-! ### Oscillating profiles and non-existence of minimizer in `AdmissibleBounded` -/

section OscillatingProfiles

variable (S : GeodesicSurface)

/-- Rapidly oscillating smooth profile
$w_m(v) = \Phi_{u_0}^{-1}\!\left(\frac{L}{2}\bigl(1 - \cos(\pi m (v - v_0) / \Delta v)\bigr)\right)$
interpolating radially between $u_0$ and $u_1$. -/
def oscillatingProfile (u₀ u₁ v₀ v₁ : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  S.invRadialPotential u₀
    ((S.radialDistance u₀ u₁ / 2) * (1 - Real.cos (Real.pi * (m : ℝ) * (v - v₀) / (v₁ - v₀))))
theorem oscillatingProfile_def (u₀ u₁ v₀ v₁ : ℝ) (m : ℕ) (v : ℝ) :
    S.oscillatingProfile u₀ u₁ v₀ v₁ m v = S.invRadialPotential u₀
      ((S.radialDistance u₀ u₁ / 2) *
        (1 - Real.cos (Real.pi * (m : ℝ) * (v - v₀) / (v₁ - v₀)))) := rfl

private lemma oscillating_arg_mem_Icc {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (v₀ v₁ : ℝ) (m : ℕ) (v : ℝ) :
    (S.radialDistance u₀ u₁ / 2) * (1 - Real.cos (Real.pi * (m : ℝ) * (v - v₀) / (v₁ - v₀))) ∈
      Icc 0 (S.radialDistance u₀ u₁) := by
  have hL := S.radialDistance_nonneg hu₀ hu₁ hu
  have hc1 := Real.cos_le_one (Real.pi * (m : ℝ) * (v - v₀) / (v₁ - v₀))
  have hc2 := Real.neg_one_le_cos (Real.pi * (m : ℝ) * (v - v₀) / (v₁ - v₀))
  exact ⟨by nlinarith, by nlinarith⟩

private lemma oscillatingProfile_mem_Icc {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (v₀ v₁ : ℝ) (m : ℕ) (v : ℝ) :
    S.oscillatingProfile u₀ u₁ v₀ v₁ m v ∈ Icc u₀ u₁ :=
  S.invRadialPotential_mem_Icc hu₀ hu₁ hu (S.oscillating_arg_mem_Icc hu₀ hu₁ hu v₀ v₁ m v)

private lemma hasDerivAt_oscillatingProfile {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (m : ℕ) (v : ℝ) :
    HasDerivAt (S.oscillatingProfile u₀ u₁ v₀ v₁ m)
      ((S.radialDistance u₀ u₁ * Real.pi * (m : ℝ) / (2 * (v₁ - v₀))) *
        S.warping (S.oscillatingProfile u₀ u₁ v₀ v₁ m v) *
        Real.sin (Real.pi * (m : ℝ) * (v - v₀) / (v₁ - v₀))) v := by
  have hy := S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu
    (S.oscillating_arg_mem_Icc hu₀ hu₁ hu v₀ v₁ m v)
  have hθ := (((hasDerivAt_id' v).sub_const v₀).const_mul (Real.pi * (m : ℝ))).div_const (v₁ - v₀)
  have hcos := ((hasDerivAt_const v (1 : ℝ)).fun_sub
    ((Real.hasDerivAt_cos _).comp v hθ)).const_mul (S.radialDistance u₀ u₁ / 2)
  convert (S.hasDerivAt_invRadialPotential hu₀ hy).comp v hcos using 1
  · ext t; simp [oscillatingProfile_def]
  · rw [oscillatingProfile_def, ← div_div]; ring

/-- Left-endpoint initial condition `S.oscillatingProfile u₀ u₁ v₀ v₁ m v₀ = u₀`. -/
@[simp] theorem oscillatingProfile_left {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) (u₁ v₀ v₁ : ℝ)
    (m : ℕ) : S.oscillatingProfile u₀ u₁ v₀ v₁ m v₀ = u₀ := by
  simp [oscillatingProfile_def, S.invRadialPotential_zero hu₀]

/-- Exact initial-value differential equation
$w_m'(v) = m L f(w_m(v)) \sin(2 m v)$ on $[0, \pi / 2]$ for `oscillatingProfile`. -/
theorem hasDerivAt_oscillatingProfile_pi_div_two {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (m : ℕ) (v : ℝ) :
    HasDerivAt (S.oscillatingProfile u₀ u₁ 0 (Real.pi / 2) m)
      ((m : ℝ) * S.radialDistance u₀ u₁ *
        S.warping (S.oscillatingProfile u₀ u₁ 0 (Real.pi / 2) m v) *
        Real.sin (2 * (m : ℝ) * v)) v := by
  convert S.hasDerivAt_oscillatingProfile hu₀ hu₁ hu m v using 1
  have harg : Real.pi * (m : ℝ) * (v - 0) / (Real.pi / 2 - 0) = 2 * (m : ℝ) * v := by
    field_simp [Real.pi_ne_zero]; ring
  rw [harg]; field_simp [Real.pi_ne_zero]; ring

/-- Resistance integral formula
$\mathcal{R}[w_m] = \int_0^{\pi / 2} \frac{1}{1 + m^2 L^2 \sin^2(2 m v)}\,dv$ on $[0, \pi / 2]$. -/
theorem resistance_oscillatingProfile_pi_div_two {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (m : ℕ) :
    S.resistance (S.oscillatingProfile u₀ u₁ 0 (Real.pi / 2) m) 0 (Real.pi / 2) =
      ∫ v in (0 : ℝ)..(Real.pi / 2),
        1 / (1 + (m : ℝ) ^ 2 * (S.radialDistance u₀ u₁) ^ 2 * Real.sin (2 * (m : ℝ) * v) ^ 2) := by
  rw [resistance_def]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hw_dom : S.oscillatingProfile u₀ u₁ 0 (Real.pi / 2) m v ∈ S.radialDomain :=
    S.Icc_subset_radialDomain hu₀ hu₁ hu
      (S.oscillatingProfile_mem_Icc hu₀ hu₁ hu 0 (Real.pi / 2) m v)
  rw [(S.hasDerivAt_oscillatingProfile_pi_div_two hu₀ hu₁ hu m v).deriv, graphLagrangian_apply]
  field_simp [S.warping_ne_zero hw_dom]; ring

/-- Admissibility `S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1) ∈ S.AdmissibleBounded u₀ u₁ v₀ v₁`
for every odd oscillation frequency $m = 2n + 1$. -/
theorem oscillatingProfile_odd_mem_admissibleBounded {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (hv : v₀ < v₁)
    (n : ℕ) :
    S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1) ∈ S.AdmissibleBounded u₀ u₁ v₀ v₁ := by
  rw [mem_admissibleBounded_iff]
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hφ_cd : ContDiff ℝ 1 (fun v ↦ (S.radialDistance u₀ u₁ / 2) *
      (1 - Real.cos (Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (v - v₀) / (v₁ - v₀)))) :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)))
  have hcd : ContDiffOn ℝ 1 (S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1)) (uIcc v₀ v₁) :=
    ((S.contDiffOn_invRadialPotential hu₀).of_le h1).comp hφ_cd.contDiffOn fun v _ ↦
      S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu
        (S.oscillating_arg_mem_Icc hu₀ hu₁ hu v₀ v₁ (2 * n + 1) v)
  refine ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn hcd, fun v _ ↦ ?_,
    S.oscillatingProfile_left hu₀ u₁ v₀ v₁ (2 * n + 1), ?_⟩
  · have hmem := S.oscillatingProfile_mem_Icc hu₀ hu₁ hu v₀ v₁ (2 * n + 1) v
    exact ⟨S.Icc_subset_radialDomain hu₀ hu₁ hu hmem, hmem.1, hmem.2⟩
  · rw [oscillatingProfile_def]
    have harg : Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (v₁ - v₀) / (v₁ - v₀) =
        Real.pi + (n : ℝ) * (2 * Real.pi) := by push_cast; field_simp [(sub_pos.mpr hv).ne']; ring
    have hcos : Real.cos (Real.pi + (n : ℝ) * (2 * Real.pi)) = -1 := by
      simpa only [Real.cos_pi] using Real.cos_periodic.nat_mul n Real.pi
    rw [show (S.radialDistance u₀ u₁ / 2) *
      (1 - Real.cos (Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (v₁ - v₀) / (v₁ - v₀))) =
      S.radialDistance u₀ u₁ by rw [harg, hcos]; ring, S.invRadialPotential_radialDistance hu₀ hu₁]

/-- Vanishing resistance limit
$\lim_{n \to \infty} \mathcal{R}[w_{2n+1}] = 0$ for odd-frequency oscillating profiles when
$u_0 < u_1$ and $v_0 < v_1$. -/
theorem tendsto_resistance_oscillatingProfile_odd {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁) :
    Tendsto (fun n : ℕ ↦ S.resistance (S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1)) v₀ v₁)
      atTop (𝓝 0) := by
  have hdv : 0 < v₁ - v₀ := sub_pos.mpr hv
  have hL : 0 < S.radialDistance u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  let c : ℕ → ℝ := fun n ↦
    S.radialDistance u₀ u₁ * Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * (v₁ - v₀))
  let g : ℕ → ℝ → ℝ := fun n θ ↦ 1 / (1 + (c n) ^ 2 * Real.sin θ ^ 2)
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    continuous_const.div (continuous_const.add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun θ ↦ by positivity
  have hres_eq : ∀ n : ℕ,
      S.resistance (S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1)) v₀ v₁ =
        ((v₁ - v₀) / Real.pi) * ∫ θ in Ioc 0 Real.pi, g n θ := fun n ↦ by
    have hm_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * n)
    let α : ℝ := Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (v₁ - v₀)
    have hα_pos : 0 < α := div_pos (mul_pos Real.pi_pos hm_pos) hdv
    rw [resistance_def]
    have hcongr : ∀ v : ℝ,
        S.graphLagrangian (S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1) v)
            (deriv (S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1)) v) =
          g n (α * (v - v₀)) := fun v ↦ by
      have hw_dom : S.oscillatingProfile u₀ u₁ v₀ v₁ (2 * n + 1) v ∈ S.radialDomain :=
        S.Icc_subset_radialDomain hu₀ hu₁ hu.le
          (S.oscillatingProfile_mem_Icc hu₀ hu₁ hu.le v₀ v₁ (2 * n + 1) v)
      have harg : Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (v - v₀) / (v₁ - v₀) = α * (v - v₀) := by
        dsimp [α]; ring
      rw [(S.hasDerivAt_oscillatingProfile hu₀ hu₁ hu.le (2 * n + 1) v).deriv,
        graphLagrangian_apply, harg]
      dsimp only [g, c]; field_simp [S.warping_ne_zero hw_dom, hdv.ne']; ring
    simp_rw [hcongr]
    have hsub_int : ∫ v in v₀..v₁, g n (α * (v - v₀)) =
        α⁻¹ * ∫ θ in (0 : ℝ)..(((2 * n + 1 : ℕ) : ℝ) * Real.pi), g n θ := by
      have heq : (fun v ↦ g n (α * (v - v₀))) = fun v ↦ g n (α * v - α * v₀) := by ext v; ring_nf
      rw [heq, intervalIntegral.integral_comp_mul_sub (g n) hα_pos.ne' (α * v₀), smul_eq_mul,
        sub_self]
      have h1 : α * v₁ - α * v₀ = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [α]; field_simp [hdv.ne']
      rw [h1]
    have hper : Periodic (g n) Real.pi := fun θ ↦ by simp only [g, Real.sin_add_pi, neg_sq]
    have hper_int : ∫ θ in (0 : ℝ)..(((2 * n + 1 : ℕ) : ℝ) * Real.pi), g n θ =
        ((2 * n + 1 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, g n θ := by
      simpa only [zero_add, Int.cast_natCast, zsmul_eq_mul] using
        hper.intervalIntegral_add_zsmul_eq ((2 * n + 1 : ℕ) : ℤ) 0
          fun a b ↦ (hg_cont n).intervalIntegrable a b
    rw [hsub_int, hper_int, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    dsimp [α]; field_simp [Real.pi_ne_zero, hm_pos.ne', hdv.ne']
  simp_rw [hres_eq]
  have hc_top : Tendsto c atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1
        (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)).congr
          fun n ↦ by push_cast; rfl
    exact Tendsto.atTop_div_const (by positivity)
      (Tendsto.const_mul_atTop (mul_pos hL Real.pi_pos) hlin)
  have hint_tendsto : Tendsto (fun n : ℕ ↦ ∫ θ in Ioc 0 Real.pi, g n θ) atTop
      (𝓝 (∫ _θ in Ioc 0 Real.pi, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hg_cont n).aestronglyMeasurable) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ ae_of_all _ fun θ ↦ ?_) ?_
    · dsimp only [g]; rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀
        (by linarith [mul_nonneg (sq_nonneg (c n)) (sq_nonneg (Real.sin θ))]) (by positivity)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton Real.pi))
        fun θ hθ_ne hθ_mem ↦ ?_
      have hθ_Ioo : θ ∈ Ioo 0 Real.pi :=
        ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 fun h ↦ hθ_ne (mem_singleton_iff.mpr h)⟩
      have hsin_sq := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2)
      have hden_top : Tendsto (fun n : ℕ ↦ 1 + (c n) ^ 2 * Real.sin θ ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ 1
          (Tendsto.atTop_mul_const hsin_sq ((tendsto_pow_atTop two_ne_zero).comp hc_top))
      exact (tendsto_inv_atTop_zero.comp hden_top).congr fun n ↦ by simp [g]
  rw [integral_zero] at hint_tendsto
  simpa only [mul_zero] using tendsto_const_nhds.mul hint_tendsto

/-- Strict positivity $0 < \mathcal{R}[u]$ for every radially bounded admissible profile
$u \in \mathcal{C}_{0,1}$ when $v_0 < v_1$. -/
theorem resistance_pos_of_mem_admissibleBounded {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (hu : u ∈ S.AdmissibleBounded u₀ u₁ v₀ v₁) : 0 < S.resistance u v₀ v₁ :=
  S.resistance_pos_of_mem_admissibleInitial hv
    (S.admissibleBounded_subset_admissibleInitial u₀ u₁ v₀ v₁ hu)

/-- Zero infimum $\inf_{u \in \mathcal{C}_{0,1}} \mathcal{R}[u] = 0$ on `S.AdmissibleBounded`
when $u_0 < u_1$ and $v_0 < v_1$. -/
theorem sInf_resistance_admissibleBounded {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁) :
    sInf ((fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleBounded u₀ u₁ v₀ v₁) = 0 := by
  let A := (fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleBounded u₀ u₁ v₀ v₁
  have hpos_le : ∀ r ∈ A, 0 ≤ r := by
    rintro _ ⟨u, hu_mem, rfl⟩
    exact (S.resistance_pos_of_mem_admissibleBounded hv hu_mem).le
  have hne : A.Nonempty :=
    Set.Nonempty.image _ ⟨_, S.oscillatingProfile_odd_mem_admissibleBounded hu₀ hu₁ hu.le hv 0⟩
  refine le_antisymm ?_ (le_csInf hne hpos_le)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (S.tendsto_resistance_oscillatingProfile_odd hu₀ hu₁ hu hv) fun n ↦
      csInf_le ⟨0, hpos_le⟩ ⟨_, S.oscillatingProfile_odd_mem_admissibleBounded hu₀ hu₁ hu.le hv n,
        rfl⟩

/-- Non-existence of a global resistance minimizer in `S.AdmissibleBounded u₀ u₁ v₀ v₁`
($\mathcal{C}_{0,1}$) when $u_0 < u_1$ and $v_0 < v_1$. -/
theorem no_global_minimizer_admissibleBounded {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁) :
    ¬ ∃ u ∈ S.AdmissibleBounded u₀ u₁ v₀ v₁, ∀ w ∈ S.AdmissibleBounded u₀ u₁ v₀ v₁,
      S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁ := by
  rintro ⟨u, hu_mem, hmin⟩
  have hpos := S.resistance_pos_of_mem_admissibleBounded hv hu_mem
  obtain ⟨n, hn⟩ :=
    ((S.tendsto_resistance_oscillatingProfile_odd hu₀ hu₁ hu hv).eventually
      (gt_mem_nhds hpos)).exists
  exact hn.not_ge (hmin _ (S.oscillatingProfile_odd_mem_admissibleBounded hu₀ hu₁ hu.le hv n))

end OscillatingProfiles

/-! ### Truncated loxodromes and optimal junction synthesis -/

section TruncatedLoxodromes

variable (S : GeodesicSurface)

/-- Class $\mathcal{C}_{0,1}^{\mathrm{trunc}} =
\{\gamma_{\mathrm{trunc}}^{v_c} : v_c \in (v_0, v_1)\}$ of truncated loxodromes connecting
$(u_0, v_0)$ to $(u_1, v_1)$ with an interior junction $v_c \in (v_0, v_1)$. -/
def TruncatedLoxodromeClass (u₀ u₁ v₀ v₁ : ℝ) : Set (ℝ → ℝ) :=
  {u | ∃ vc ∈ Ioo v₀ v₁, u = S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc}
theorem truncatedLoxodromeClass_def (u₀ u₁ v₀ v₁ : ℝ) :
    S.TruncatedLoxodromeClass u₀ u₁ v₀ v₁ =
      {u | ∃ vc ∈ Ioo v₀ v₁, u = S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc} := rfl
@[simp, grind =] theorem mem_truncatedLoxodromeClass_iff {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} :
    u ∈ S.TruncatedLoxodromeClass u₀ u₁ v₀ v₁ ↔
      ∃ vc ∈ Ioo v₀ v₁, u = S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc := Iff.rfl

/-- Resistance $\mathcal{R}[u_{\mathrm{lox}}] = \frac{(v_1 - v_0)^3}{(v_1 - v_0)^2 + L^2}$ of the
smooth loxodrome connecting $(u_0, v_0)$ and $(u_1, v_1)$ ($u_0 \le u_1$, $v_0 < v_1$). -/
theorem resistance_loxodromeProfile {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (hv : v₀ < v₁) :
    S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ =
      (v₁ - v₀) ^ 3 / ((v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2) := by
  have hdv : 0 < v₁ - v₀ := sub_pos.mpr hv
  have hden : (v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2 ≠ 0 := by positivity
  obtain ⟨-, hdom, -, -, -⟩ := S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu hv
  rw [resistance_def]
  have hcongr : EqOn
      (fun v ↦ S.graphLagrangian (S.loxodromeProfile u₀ u₁ v₀ v₁ v)
        (deriv (S.loxodromeProfile u₀ u₁ v₀ v₁) v))
      (fun _ ↦ (v₁ - v₀) ^ 2 / ((v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2))
      (uIcc v₀ v₁) := by
    rw [uIcc_of_le hv.le]; intro v hv_mem; dsimp only
    rw [(S.hasDerivAt_loxodromeProfile hu₀ hu₁ hu hv hv_mem).deriv, graphLagrangian_apply]
    field_simp [S.warping_ne_zero (hdom v hv_mem), hdv.ne', hden]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hden]

/-- Resistance $\mathcal{R}[\gamma_{\mathrm{trunc}}^{v_c}] =
\frac{(v_c - v_0)^3}{(v_c - v_0)^2 + L^2} + v_1 - v_c$ of a truncated loxodrome with junction
$v_c \in (v_0, v_1)$. -/
theorem resistance_truncatedLoxodrome {u₀ u₁ v₀ v₁ vc : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (hvc : vc ∈ Ioo v₀ v₁) :
    S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc) v₀ v₁ =
      (vc - v₀) ^ 3 / ((vc - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2) + v₁ - vc := by
  obtain ⟨hpw, hdom, -, -, -⟩ := S.truncatedLoxodrome_mem_admissibleMonotone hu₀ hu₁ hu hvc
  rw [S.resistance_split hpw hdom hvc.1.le hvc.2.le]
  have heq₁ : EqOn (S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc) (S.loxodromeProfile u₀ u₁ v₀ vc)
      (Icc v₀ vc) := fun v hv ↦ by
    rw [truncatedLoxodrome_def, loxodromeProfile_def, ite_eq_left hv.2]
  have heq₂ : EqOn (S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc) (fun _ ↦ u₁) (Icc vc v₁) := fun v hv ↦ by
    rw [truncatedLoxodrome_def]; split_ifs with hle
    · rw [le_antisymm hle hv.1, ← loxodromeProfile_def]
      exact S.loxodromeProfile_right hu₀ hu₁ hvc.1.ne
    · rfl
  have hconst : S.resistance (fun _ ↦ u₁) vc v₁ = v₁ - vc := by
    rw [resistance_def, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun v _ ↦ by
      dsimp only; rw [deriv_const, graphLagrangian_apply]; simp [(S.warping_sq_pos hu₁).ne']]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [S.resistance_congr heq₁ hvc.1.le, S.resistance_loxodromeProfile hu₀ hu₁ hu hvc.1,
    S.resistance_congr heq₂ hvc.2.le, hconst]; ring

/-- Quadratic excess factorization
$\mathcal{R}[\gamma_{\mathrm{trunc}}^{v_c}] - (\Delta v - L / 2) =
\frac{L ((v_c - v_0) - L)^2}{2 ((v_c - v_0)^2 + L^2)}$ for $v_c \in (v_0, v_1)$. -/
theorem resistance_truncatedLoxodrome_sub_opt {u₀ u₁ v₀ v₁ vc : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁) (hvc : vc ∈ Ioo v₀ v₁) :
    S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc) v₀ v₁ -
        ((v₁ - v₀) - S.radialDistance u₀ u₁ / 2) =
      S.radialDistance u₀ u₁ * ((vc - v₀) - S.radialDistance u₀ u₁) ^ 2 /
        (2 * ((vc - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2)) := by
  have hvc_pos : 0 < vc - v₀ := sub_pos.mpr hvc.1
  have hden : (vc - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2 ≠ 0 := by positivity
  rw [S.resistance_truncatedLoxodrome hu₀ hu₁ hu hvc]; field_simp [hden]; ring

/-- **Unique global minimization of resistance among truncated loxodromes.** When $u_0 < u_1$ and
the angular amplitude exceeds the conformal radial distance ($L = \Phi_{u_0}(u_1) < v_1 - v_0$),
the resistance on `S.TruncatedLoxodromeClass u₀ u₁ v₀ v₁` achieves its strict global minimum
$(v_1 - v_0) - L / 2$ uniquely at the junction $V = v_0 + L$, where the loxodromic slope equals
$k = 1$. -/
theorem optimal_truncatedLoxodrome {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) :
    let V := v₀ + S.radialDistance u₀ u₁
    V ∈ Ioo v₀ v₁ ∧
      S.truncatedLoxodrome u₀ u₁ v₀ v₁ V ∈ S.TruncatedLoxodromeClass u₀ u₁ v₀ v₁ ∧
      S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) v₀ v₁ =
        (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ∧
      S.radialDistance u₀ u₁ / (V - v₀) = 1 ∧
      (∀ u ∈ S.TruncatedLoxodromeClass u₀ u₁ v₀ v₁,
        S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) v₀ v₁ ≤ S.resistance u v₀ v₁) ∧
      (∀ vc ∈ Ioo v₀ v₁,
        S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ vc) v₀ v₁ =
          S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) v₀ v₁ ↔ vc = V) := by
  intro V
  have hL : 0 < S.radialDistance u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  have hV_mem : V ∈ Ioo v₀ v₁ := ⟨by dsimp [V]; linarith, by dsimp [V]; linarith⟩
  have hres_V : S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) v₀ v₁ =
      (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
    have hex := S.resistance_truncatedLoxodrome_sub_opt hu₀ hu₁ hu.le hV_mem
    rw [show (V - v₀) - S.radialDistance u₀ u₁ = 0 by dsimp [V]; ring] at hex
    linarith [show S.radialDistance u₀ u₁ * 0 ^ 2 /
      (2 * ((V - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2)) = 0 by simp]
  refine ⟨hV_mem, ⟨V, hV_mem, rfl⟩, hres_V, ?_, ?_, ?_⟩
  · rw [show V - v₀ = S.radialDistance u₀ u₁ by dsimp [V]; ring, div_self hL.ne']
  · rintro _ ⟨vc, hvc, rfl⟩
    rw [hres_V, ← sub_nonneg, S.resistance_truncatedLoxodrome_sub_opt hu₀ hu₁ hu.le hvc]; positivity
  · intro vc hvc
    rw [hres_V, ← sub_eq_zero, S.resistance_truncatedLoxodrome_sub_opt hu₀ hu₁ hu.le hvc]
    have hden_pos : 0 < 2 * ((vc - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2) := by positivity
    rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Or.inr (by rw [h]; dsimp [V]; ring))⟩
    rcases h with (hL0 | hdiff) | hden0
    · exact absurd hL0 hL.ne'
    · dsimp [V]; linarith
    · exact absurd hden0 hden_pos.ne'

/-- **Non-optimality of the smooth loxodrome for large angular amplitude.** When $u_0 < u_1$ and
$\Phi_{u_0}(u_1) < v_1 - v_0$, the optimal truncated loxodrome achieves strictly smaller resistance
than `S.loxodromeProfile u₀ u₁ v₀ v₁`, so the smooth loxodrome is not a global minimizer in
`S.AdmissibleMonotone u₀ u₁ v₀ v₁`. -/
theorem loxodromeProfile_not_minimizer_of_lt_amplitude {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) :
    S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ (v₀ + S.radialDistance u₀ u₁)) v₀ v₁ <
        S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ∧
      ¬ ∀ w ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
        S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ≤ S.resistance w v₀ v₁ := by
  have hL : 0 < S.radialDistance u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  have hv : v₀ < v₁ := sub_pos.mp (hL.trans hΔ)
  obtain ⟨hV_mem, -, hres_V, -, -, -⟩ := S.optimal_truncatedLoxodrome hu₀ hu₁ hu hΔ
  have hlt : S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ (v₀ + S.radialDistance u₀ u₁)) v₀ v₁ <
      S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ := by
    rw [hres_V, S.resistance_loxodromeProfile hu₀ hu₁ hu.le hv, ← sub_pos]
    have hden_pos : 0 < (v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2 := by positivity
    rw [show (v₁ - v₀) ^ 3 / ((v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2) -
        ((v₁ - v₀) - S.radialDistance u₀ u₁ / 2) =
      S.radialDistance u₀ u₁ * ((v₁ - v₀) - S.radialDistance u₀ u₁) ^ 2 /
        (2 * ((v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2)) by field_simp [hden_pos.ne']; ring]
    have hdiff_pos : 0 < (v₁ - v₀) - S.radialDistance u₀ u₁ := sub_pos.mpr hΔ
    positivity
  exact ⟨hlt, fun hmin ↦
    hlt.not_ge (hmin _ (S.truncatedLoxodrome_mem_admissibleMonotone hu₀ hu₁ hu.le hV_mem))⟩

end TruncatedLoxodromes

end GeodesicSurface

end Papers.arxiv_2605_27029
