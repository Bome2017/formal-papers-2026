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

public import Papers.arxiv_2605_27029.AerodynamicCircle
public import Papers.arxiv_2605_27029.Extremals

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Convex-Envelope Relaxation and Global Minimizers for Newton's Resistance Functional

Lower convex envelope $g^{**}$ of the conformal resistance integrand $g(p) = (1 + p^2)^{-1}$,
integral Jensen relaxation on the monotone admissible profile class $\mathcal{C}_{0,1}^m$, complete
global minimizer classification across small and large angular amplitudes on Riemannian surfaces
with geodesic coordinates $ds^2 = du^2 + f(u)^2\,dv^2$, explicit conformal radial potentials on the
two-dimensional space forms $\mathbb{S}^2$, $\mathbb{R}^2$, and $\mathbb{H}^2$, and concrete
endpoint benchmarks.

## Main declarations

- **Normalized potential integrand & lower convex envelope**:
  `Papers.arxiv_2605_27029.potentialIntegrand`, `Papers.arxiv_2605_27029.convexEnvelope`,
  `Papers.arxiv_2605_27029.convexEnvelopeSlope`,
  `Papers.arxiv_2605_27029.potentialIntegrand_sub_affine`,
  `Papers.arxiv_2605_27029.affine_le_potentialIntegrand`,
  `Papers.arxiv_2605_27029.affine_eq_potentialIntegrand_iff`,
  `Papers.arxiv_2605_27029.convexEnvelope_le_potentialIntegrand`,
  `Papers.arxiv_2605_27029.convexEnvelope_eq_potentialIntegrand_iff`,
  `Papers.arxiv_2605_27029.potentialIntegrand_supporting_line`,
  `Papers.arxiv_2605_27029.potentialIntegrand_supporting_line_le`,
  `Papers.arxiv_2605_27029.convexEnvelope_supporting_line`,
  `Papers.arxiv_2605_27029.continuous_convexEnvelope`,
  `Papers.arxiv_2605_27029.convexOn_convexEnvelope`,
  `Papers.arxiv_2605_27029.le_convexEnvelope_of_convexOn_minorant`,
  `Papers.arxiv_2605_27029.concaveOn_potentialIntegrand_Icc`,
  `Papers.arxiv_2605_27029.convexOn_potentialIntegrand_Ici`,
  `Papers.arxiv_2605_27029.not_convexOn_potentialIntegrand_Icc`,
  `Papers.arxiv_2605_27029.not_concaveOn_potentialIntegrand_Icc`.
- **Integral Jensen lower bound & global minimizer classification**:
  `Papers.arxiv_2605_27029.GeodesicSurface.convexEnvelope_mul_le_resistance`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_sub_affine_bound`,
  `Papers.arxiv_2605_27029.GeodesicSurface.admissibleMonotone_eq_min_iff_ae_deriv_zero_or_one`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le`,
  `Papers.arxiv_2605_27029.GeodesicSurface.truncatedLoxodrome_isGlobalMin_of_lt_amplitude`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isGlobalMin_iff_ae_deriv_zero_or_one_of_lt_amplitude`,
  `Papers.arxiv_2605_27029.GeodesicSurface.delayedTruncatedLoxodrome`,
  `Papers.arxiv_2605_27029.GeodesicSurface.delayedTruncatedLoxodrome_mem_admissibleMonotone`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_delayedTruncatedLoxodrome`,
  `Papers.arxiv_2605_27029.GeodesicSurface.exists_ne_globalMin_of_lt_amplitude`,
  `Papers.arxiv_2605_27029.GeodesicSurface.sInf_resistance_admissibleMonotone`,
  `Papers.arxiv_2605_27029.GeodesicSurface.global_minimizer_dichotomy`.
- **Space-form conformal potentials & concrete benchmarks**:
  `Papers.arxiv_2605_27029.radialPotential_euclideanGeodesicSurface`,
  `Papers.arxiv_2605_27029.radialPotential_euclideanGeodesicSurface_one`,
  `Papers.arxiv_2605_27029.radialPotential_sphereGeodesicSurface`,
  `Papers.arxiv_2605_27029.sphereGeodesicSurface_unshifted_log_tan_neg`,
  `Papers.arxiv_2605_27029.radialPotential_hyperbolicGeodesicSurface`,
  `Papers.arxiv_2605_27029.euclidean_globalMin_benchmark_truncated_two_pi_div_three`,
  `Papers.arxiv_2605_27029.euclidean_globalMin_benchmark_smooth_half`,
  `Papers.arxiv_2605_27029.euclidean_globalMin_benchmark_critical_log_two`,
  `Papers.arxiv_2605_27029.sphere_globalMin_benchmarks`,
  `Papers.arxiv_2605_27029.hyperbolic_globalMin_benchmarks`.

## Source correspondence

Corresponds to Section 1 (global classification summary), Section 4 (space-form conformal radial
potentials), and all of Section 6 of Rafael López, *Generalization of Newton's
minimal resistance problem to Riemannian surfaces*, `arXiv:2605.27029v1`:
- Section 1 (summary classification): `GeodesicSurface.global_minimizer_dichotomy`,
  `GeodesicSurface.sInf_resistance_admissibleMonotone`.
- Section 4 and Section 6 (conformal radial potentials $\Phi(u)$ in $\mathbb{M}^2(c)$ and Figure 2
  endpoints): `radialPotential_euclideanGeodesicSurface`,
  `radialPotential_euclideanGeodesicSurface_one`, `radialPotential_sphereGeodesicSurface`,
  `radialPotential_hyperbolicGeodesicSurface`,
  `euclidean_globalMin_benchmark_truncated_two_pi_div_three`,
  `euclidean_globalMin_benchmark_smooth_half`,
  `euclidean_globalMin_benchmark_critical_log_two`, `sphere_globalMin_benchmarks`, and
  `hyperbolic_globalMin_benchmarks`.
- Section 6 (`\label{t61}`, and Remark 6.3): `potentialIntegrand`,
  `convexEnvelope`, `le_convexEnvelope_of_convexOn_minorant`,
  `GeodesicSurface.convexEnvelope_mul_le_resistance`,
  `GeodesicSurface.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le`,
  `GeodesicSurface.truncatedLoxodrome_isGlobalMin_of_lt_amplitude`,
  `GeodesicSurface.admissibleMonotone_eq_min_iff_ae_deriv_zero_or_one`,
  `GeodesicSurface.isGlobalMin_iff_ae_deriv_zero_or_one_of_lt_amplitude`,
  `GeodesicSurface.delayedTruncatedLoxodrome`, and
  `GeodesicSurface.exists_ne_globalMin_of_lt_amplitude`.

## Formalization Notes

- **Inflection point vs. convex-envelope transition of $g(p) = (1 + p^2)^{-1}$ (Section 6, proof of
  `\label{t61}`, `arXiv:2605.27029v1`)**: The proof prose remarks that $g$ is concave on $[0, 1)$
  and convex on $(1, \infty)$. Since $g''(p) = 2(3p^2 - 1)(1 + p^2)^{-3}$, the inflection point is
  $p = 1 / \sqrt{3}$ (`Papers.arxiv_2605_27029.concaveOn_potentialIntegrand_Icc`,
  `Papers.arxiv_2605_27029.convexOn_potentialIntegrand_Ici`,
  `Papers.arxiv_2605_27029.not_convexOn_potentialIntegrand_Icc`,
  `Papers.arxiv_2605_27029.not_concaveOn_potentialIntegrand_Icc`), while $g^{**}$ on $[0, \infty)$
  still transitions at the tangency point $p = 1$
  (`Papers.arxiv_2605_27029.le_convexEnvelope_of_convexOn_minorant`).
- **Spherical latitude shift in $\Phi(u)$ (Section 4, `arXiv:2605.27029v1`)**: Under geographical
  latitude $u \in (-\pi / 2, \pi / 2)$ with $f(u) = \cos u$, $\int_{u_0}^{u_1} (\cos s)^{-1}\,ds$
  equals $\log \tan((u_1 + \pi / 2) / 2) - \log \tan((u_0 + \pi / 2) / 2)$
  (`Papers.arxiv_2605_27029.radialPotential_sphereGeodesicSurface`), whereas $\log \tan(u / 2)$
  is the colatitude expression
  (`Papers.arxiv_2605_27029.sphereGeodesicSurface_unshifted_log_tan_neg`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_27029

/-! ### Normalized potential integrand and lower convex envelope -/

section ConvexEnvelope

/-- Normalized resistance integrand $g(p) = \frac{1}{1 + p^2}$ in conformal radial potential
coordinates. -/
def potentialIntegrand (p : ℝ) : ℝ := 1 / (1 + p ^ 2)
theorem potentialIntegrand_def : potentialIntegrand = fun p ↦ 1 / (1 + p ^ 2) := rfl
@[simp, grind =] theorem potentialIntegrand_apply (p : ℝ) :
    potentialIntegrand p = 1 / (1 + p ^ 2) := rfl

/-- Continuity of `potentialIntegrand` on $\mathbb{R}$. -/
theorem continuous_potentialIntegrand : Continuous potentialIntegrand := by
  rw [potentialIntegrand_def]
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun p ↦ by positivity

/-- Lower convex envelope $g^{**}(p)$ of $g(p) = \frac{1}{1 + p^2}$ on $[0, \infty)$, equal to
$1 - \frac{p}{2}$ for $p \le 1$ and $\frac{1}{1 + p^2}$ for $p > 1$. -/
def convexEnvelope (p : ℝ) : ℝ := if p ≤ 1 then 1 - p / 2 else 1 / (1 + p ^ 2)
theorem convexEnvelope_def :
    convexEnvelope = fun p ↦ if p ≤ 1 then 1 - p / 2 else 1 / (1 + p ^ 2) := rfl
theorem convexEnvelope_apply (p : ℝ) :
    convexEnvelope p = if p ≤ 1 then 1 - p / 2 else 1 / (1 + p ^ 2) := rfl

/-- Evaluation of `convexEnvelope` on $(-\infty, 1]$. -/
theorem convexEnvelope_of_le_one {p : ℝ} (hp : p ≤ 1) : convexEnvelope p = 1 - p / 2 := by
  rw [convexEnvelope_apply, ite_eq_left hp]

/-- Evaluation of `convexEnvelope` on $[1, \infty)$, including agreement at $p = 1$. -/
theorem convexEnvelope_of_one_le {p : ℝ} (hp : 1 ≤ p) : convexEnvelope p = 1 / (1 + p ^ 2) := by
  rw [convexEnvelope_apply]; split_ifs with hle
  · rw [le_antisymm hle hp]; norm_num
  · rfl

/-- Supporting slope (first derivative) of `convexEnvelope`: $-\frac{1}{2}$ for $k \le 1$ and
$-\frac{2k}{(1 + k^2)^2}$ for $k > 1$. -/
def convexEnvelopeSlope (k : ℝ) : ℝ := if k ≤ 1 then -(1 / 2) else -(2 * k / (1 + k ^ 2) ^ 2)
theorem convexEnvelopeSlope_def :
    convexEnvelopeSlope = fun k ↦ if k ≤ 1 then -(1 / 2) else -(2 * k / (1 + k ^ 2) ^ 2) := rfl
theorem convexEnvelopeSlope_apply (k : ℝ) :
    convexEnvelopeSlope k = if k ≤ 1 then -(1 / 2) else -(2 * k / (1 + k ^ 2) ^ 2) := rfl

/-- Rational excess identity
$g(p) - \left(1 - \frac{p}{2}\right) = \frac{p(p - 1)^2}{2(1 + p^2)}$. -/
theorem potentialIntegrand_sub_affine (p : ℝ) :
    potentialIntegrand p - (1 - p / 2) = p * (p - 1) ^ 2 / (2 * (1 + p ^ 2)) := by
  have hden : 1 + p ^ 2 ≠ 0 := by positivity
  rw [potentialIntegrand_apply]; field_simp [hden]; ring

/-- On $[0, \infty)$, the affine tangent line $1 - \frac{p}{2}$ minorizes `potentialIntegrand`. -/
theorem affine_le_potentialIntegrand {p : ℝ} (hp : 0 ≤ p) :
    1 - p / 2 ≤ potentialIntegrand p := by
  rw [← sub_nonneg, potentialIntegrand_sub_affine]; positivity

/-- The affine line $1 - \frac{p}{2}$ coincides with `potentialIntegrand p` if and only if
$p = 0$ or $p = 1$. -/
theorem affine_eq_potentialIntegrand_iff {p : ℝ} :
    1 - p / 2 = potentialIntegrand p ↔ p = 0 ∨ p = 1 := by
  have hden : (0 : ℝ) < 2 * (1 + p ^ 2) := by positivity
  rw [eq_comm, ← sub_eq_zero, potentialIntegrand_sub_affine, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · rcases mul_eq_zero.mp (h.resolve_right hden.ne') with hp0 | hp1
    · exact Or.inl hp0
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hp1))
  · rcases h with rfl | rfl <;> ring

/-- Pointwise minorant bound $g^{**}(p) \le g(p)$ for all $p \ge 0$. -/
theorem convexEnvelope_le_potentialIntegrand {p : ℝ} (hp : 0 ≤ p) :
    convexEnvelope p ≤ potentialIntegrand p := by
  rw [convexEnvelope_apply]; split_ifs with hle
  · exact affine_le_potentialIntegrand hp
  · rw [potentialIntegrand_apply]

/-- Equality $g^{**}(p) = g(p)$ holds if and only if $p = 0$ or $1 \le p$. -/
theorem convexEnvelope_eq_potentialIntegrand_iff {p : ℝ} :
    convexEnvelope p = potentialIntegrand p ↔ p = 0 ∨ 1 ≤ p := by
  by_cases hle : p ≤ 1
  · rw [convexEnvelope_of_le_one hle, affine_eq_potentialIntegrand_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun hp1 ↦ Or.inr hp1.ge,
      fun h ↦ h.elim Or.inl fun hp1 ↦ Or.inr (le_antisymm hle hp1)⟩
  · push Not at hle
    rw [convexEnvelope_of_one_le hle.le, potentialIntegrand_apply]
    exact ⟨fun _ ↦ Or.inr hle.le, fun _ ↦ rfl⟩

/-- Exact first-order Taylor remainder factorization for `potentialIntegrand` around any slope
$k \in \mathbb{R}$:
$g(p) - \left(g(k) - \frac{2k}{(1 + k^2)^2}(p - k)\right) =
\frac{(p - k)^2 (k^2 + 2kp - 1)}{(1 + p^2)(1 + k^2)^2}$. -/
theorem potentialIntegrand_supporting_line (k p : ℝ) :
    potentialIntegrand p - (potentialIntegrand k - (2 * k / (1 + k ^ 2) ^ 2) * (p - k)) =
      (p - k) ^ 2 * (k ^ 2 + 2 * k * p - 1) / ((1 + p ^ 2) * (1 + k ^ 2) ^ 2) := by
  have hp2 : 1 + p ^ 2 ≠ 0 := by positivity
  have hk2 : 1 + k ^ 2 ≠ 0 := by positivity
  rw [potentialIntegrand_apply, potentialIntegrand_apply]
  field_simp [hp2, hk2]; ring

/-- Supporting-line inequality for `potentialIntegrand` at any slope $k \ge 1$ evaluated at any
$p \ge 0$. -/
theorem potentialIntegrand_supporting_line_le {k p : ℝ} (hk : 1 ≤ k) (hp : 0 ≤ p) :
    potentialIntegrand k - (2 * k / (1 + k ^ 2) ^ 2) * (p - k) ≤ potentialIntegrand p := by
  rw [← sub_nonneg, potentialIntegrand_supporting_line]
  have hnum : 0 ≤ k ^ 2 + 2 * k * p - 1 := by nlinarith
  positivity

/-- Global subgradient supporting-line inequality
$g^{**}(k) + (g^{**})'(k)(p - k) \le g^{**}(p)$ for `convexEnvelope` on $[0, \infty)$. -/
theorem convexEnvelope_supporting_line {k p : ℝ} (hk0 : 0 ≤ k) (hp0 : 0 ≤ p) :
    convexEnvelope k + convexEnvelopeSlope k * (p - k) ≤ convexEnvelope p := by
  by_cases hk : k ≤ 1
  · rw [convexEnvelope_of_le_one hk, convexEnvelopeSlope_apply, ite_eq_left hk]
    have hlin : 1 - k / 2 + -(1 / 2) * (p - k) = 1 - p / 2 := by ring
    rw [hlin]
    by_cases hp : p ≤ 1
    · rw [convexEnvelope_of_le_one hp]
    · push Not at hp
      rw [convexEnvelope_of_one_le hp.le, ← potentialIntegrand_apply]
      exact affine_le_potentialIntegrand hp0
  · push Not at hk
    rw [convexEnvelope_of_one_le hk.le, convexEnvelopeSlope_apply, ite_eq_right (not_le.mpr hk)]
    by_cases hp : 1 ≤ p
    · rw [convexEnvelope_of_one_le hp]
      simpa only [potentialIntegrand_apply, sub_eq_add_neg, neg_mul] using
        potentialIntegrand_supporting_line_le hk.le hp0
    · push Not at hp
      rw [convexEnvelope_of_le_one hp.le, ← sub_nonneg]
      have hk2 : 1 + k ^ 2 ≠ 0 := by positivity
      have hex : 1 - p / 2 - (1 / (1 + k ^ 2) + -(2 * k / (1 + k ^ 2) ^ 2) * (p - k)) =
          ((k - 1) ^ 2 * (k ^ 2 + 2 * k - 1) +
            (1 - p) * (k - 1) * (k ^ 3 + k ^ 2 + 3 * k - 1)) /
            (2 * (1 + k ^ 2) ^ 2) := by field_simp [hk2]; ring
      rw [hex]
      have h1 : 0 ≤ k ^ 2 + 2 * k - 1 := by nlinarith
      have h2 : 0 ≤ k ^ 3 + k ^ 2 + 3 * k - 1 := by nlinarith [hk0]
      have h3 : 0 ≤ (1 - p) * (k - 1) := mul_nonneg (by linarith) (by linarith)
      exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h1) (mul_nonneg h3 h2))
        (by positivity)

private lemma convex_comb_supporting (f : ℝ → ℝ) (c x y a b : ℝ) (hab : a + b = 1) :
    a * (f (a * x + b * y) + c * (x - (a * x + b * y))) +
      b * (f (a * x + b * y) + c * (y - (a * x + b * y))) = f (a * x + b * y) := by
  calc a * (f (a * x + b * y) + c * (x - (a * x + b * y))) +
        b * (f (a * x + b * y) + c * (y - (a * x + b * y)))
      = (a + b) * f (a * x + b * y) + c * ((a * x + b * y) - (a + b) * (a * x + b * y)) := by ring
    _ = f (a * x + b * y) := by rw [hab]; ring

/-- Continuity of `convexEnvelope` on $\mathbb{R}$. -/
theorem continuous_convexEnvelope : Continuous convexEnvelope := by
  rw [convexEnvelope_def]
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.sub (continuous_id.div_const 2)).continuousOn
    continuous_potentialIntegrand.continuousOn fun p hp ↦ ?_
  subst hp; norm_num

/-- Convexity of `convexEnvelope` on $[0, \infty)$. -/
theorem convexOn_convexEnvelope : ConvexOn ℝ (Ici 0) convexEnvelope := by
  refine ⟨convex_Ici 0, fun x hx0 y hy0 a b ha hb hab ↦ ?_⟩
  let k : ℝ := a * x + b * y
  have hk0 : 0 ≤ k := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have hx := mul_le_mul_of_nonneg_left (convexEnvelope_supporting_line hk0 hx0) ha
  have hy := mul_le_mul_of_nonneg_left (convexEnvelope_supporting_line hk0 hy0) hb
  have hsum := convex_comb_supporting convexEnvelope (convexEnvelopeSlope k) x y a b hab
  simpa only [smul_eq_mul] using hsum ▸ add_le_add hx hy

/-- **Greatest convex minorant characterization of `convexEnvelope`.** Every function
$h : \mathbb{R} \to \mathbb{R}$ that is convex on $[0, \infty)$ and satisfies $h(p) \le g(p)$ for
all $p \ge 0$ satisfies $h(p) \le g^{**}(p)$ for all $p \ge 0$. -/
theorem le_convexEnvelope_of_convexOn_minorant {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) h)
    (hmin : ∀ p, 0 ≤ p → h p ≤ potentialIntegrand p) {p : ℝ} (hp : 0 ≤ p) :
    h p ≤ convexEnvelope p := by
  by_cases hp1 : p ≤ 1
  · rw [convexEnvelope_of_le_one hp1]
    have hcomb := hconv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show (1 : ℝ) ∈ Ici 0 by norm_num)
      (sub_nonneg.mpr hp1) hp (sub_add_cancel 1 p)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomb
    have h0 : h 0 ≤ 1 := (hmin 0 le_rfl).trans_eq (by norm_num)
    have h1 : h 1 ≤ 1 / 2 := (hmin 1 zero_le_one).trans_eq (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp1), mul_le_mul_of_nonneg_left h1 hp]
  · push Not at hp1
    rw [convexEnvelope_of_one_le hp1.le, ← potentialIntegrand_apply]
    exact hmin p hp

/-- Concavity of `potentialIntegrand` on $[0, 1 / \sqrt{3}]$. -/
theorem concaveOn_potentialIntegrand_Icc :
    ConcaveOn ℝ (Icc 0 (1 / √3)) potentialIntegrand := by
  refine ⟨convex_Icc 0 (1 / √3), fun x hx y hy a b ha hb hab ↦ ?_⟩
  let k : ℝ := a * x + b * y
  have hk_mem : k ∈ Icc 0 (1 / √3) := by
    simpa only [smul_eq_mul] using (convex_Icc 0 (1 / √3)) hx hy ha hb hab
  have hsq3 : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsupp : ∀ p ∈ Icc 0 (1 / √3),
      potentialIntegrand p ≤ potentialIntegrand k - (2 * k / (1 + k ^ 2) ^ 2) * (p - k) := by
    intro p hp; rw [← sub_nonpos, potentialIntegrand_supporting_line]
    have hk2 : k ^ 2 ≤ 1 / 3 := hsq3 ▸ pow_le_pow_left₀ hk_mem.1 hk_mem.2 2
    have hkp : k * p ≤ 1 / 3 :=
      (mul_le_mul hk_mem.2 hp.2 hp.1 (by positivity)).trans_eq (by linarith [hsq3])
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (by positivity)
  have hx' := mul_le_mul_of_nonneg_left (hsupp x hx) ha
  have hy' := mul_le_mul_of_nonneg_left (hsupp y hy) hb
  have hsum := convex_comb_supporting potentialIntegrand (-(2 * k / (1 + k ^ 2) ^ 2)) x y a b hab
  simp only [neg_mul, ← sub_eq_add_neg] at hsum
  simpa only [smul_eq_mul] using (add_le_add hx' hy').trans_eq hsum

/-- Convexity of `potentialIntegrand` on $[1 / \sqrt{3}, \infty)$. -/
theorem convexOn_potentialIntegrand_Ici :
    ConvexOn ℝ (Ici (1 / √3)) potentialIntegrand := by
  refine ⟨convex_Ici (1 / √3), fun x hx y hy a b ha hb hab ↦ ?_⟩
  let k : ℝ := a * x + b * y
  have hk_mem : k ∈ Ici (1 / √3) := by
    simpa only [smul_eq_mul] using (convex_Ici (1 / √3)) hx hy ha hb hab
  have hc_pos : (0 : ℝ) ≤ 1 / √3 := by positivity
  have hsq3 : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsupp : ∀ p ∈ Ici (1 / √3),
      potentialIntegrand k - (2 * k / (1 + k ^ 2) ^ 2) * (p - k) ≤ potentialIntegrand p := by
    intro p hp; rw [← sub_nonneg, potentialIntegrand_supporting_line]
    have hk2 : 1 / 3 ≤ k ^ 2 := hsq3 ▸ pow_le_pow_left₀ hc_pos hk_mem 2
    have hkp : 1 / 3 ≤ k * p :=
      (show (1 / 3 : ℝ) = (1 / √3) * (1 / √3) by linarith [hsq3]).trans_le
        (mul_le_mul hk_mem hp hc_pos (hc_pos.trans hk_mem))
    have hnum : 0 ≤ k ^ 2 + 2 * k * p - 1 := by linarith
    positivity
  have hx' := mul_le_mul_of_nonneg_left (hsupp x hx) ha
  have hy' := mul_le_mul_of_nonneg_left (hsupp y hy) hb
  have hsum := convex_comb_supporting potentialIntegrand (-(2 * k / (1 + k ^ 2) ^ 2)) x y a b hab
  simp only [neg_mul, ← sub_eq_add_neg] at hsum
  simpa only [smul_eq_mul] using hsum ▸ add_le_add hx' hy'

/-- Failure of convexity of `potentialIntegrand` on $[0, 1]$. -/
theorem not_convexOn_potentialIntegrand_Icc : ¬ ConvexOn ℝ (Icc 0 1) potentialIntegrand := by
  intro hconv
  have h := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, potentialIntegrand_apply] at h; norm_num at h

/-- Failure of concavity of `potentialIntegrand` on $[0, 1]$. -/
theorem not_concaveOn_potentialIntegrand_Icc : ¬ ConcaveOn ℝ (Icc 0 1) potentialIntegrand := by
  intro hconc
  have h := hconc.2 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, potentialIntegrand_apply] at h; norm_num at h

end ConvexEnvelope

namespace GeodesicSurface

/-! ### Integral Jensen relaxation and global minimizers on `AdmissibleMonotone` -/

section GlobalMinimizers

variable (S : GeodesicSurface)

private lemma potentialComp_props {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁)
    (hmem : u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁) :
    let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
    u₀ ∈ S.radialDomain ∧ u₁ ∈ S.radialDomain ∧ u₀ ≤ u₁ ∧
      TauCeti.IsPiecewiseC1On y v₀ v₁ ∧
      (∀ᵐ v ∂volume.restrict (Icc v₀ v₁), 0 ≤ deriv y v) ∧
      (∫ v in v₀..v₁, deriv y v = S.radialDistance u₀ u₁) ∧
      S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
  obtain ⟨hu_pw, hdom, hmono, hu0, hu1⟩ := S.mem_admissibleMonotone_iff.mp hmem
  have hu₀ : u₀ ∈ S.radialDomain := hu0 ▸ hdom v₀ ⟨le_rfl, hv⟩
  have hu₁ : u₁ ∈ S.radialDomain := hu1 ▸ hdom v₁ ⟨hv, le_rfl⟩
  have hu₀₁ : u₀ ≤ u₁ := hu0 ▸ hu1 ▸ hmono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
  have hy_pw : TauCeti.IsPiecewiseC1On y v₀ v₁ :=
    S.isPiecewiseC1On_radialPotential_comp hv hu_pw hu₀ hdom
  have hy_mono : MonotoneOn y (Icc v₀ v₁) := fun x hx z hz hxz ↦
    (S.strictMonoOn_radialPotential hu₀).monotoneOn (hdom x hx) (hdom z hz) (hmono hx hz hxz)
  have hae_nonneg := IsPiecewiseC1On.ae_deriv_nonneg_of_monotoneOn hv hy_pw hy_mono
  have hint_deriv : ∫ v in v₀..v₁, deriv y v = S.radialDistance u₀ u₁ := by
    rw [IsPiecewiseC1On.integral_deriv_eq_sub hv hy_pw]
    simp [y, Function.comp_apply, hu0, hu1, S.radialDistance_def]
  have hres : S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
    simpa only [potentialIntegrand_apply] using
      S.resistance_eq_potential_integral hv hu_pw hu₀ hdom
  exact ⟨hu₀, hu₁, hu₀₁, hy_pw, hae_nonneg, hint_deriv, hres⟩

private lemma intervalIntegrable_potentialIntegrand_deriv {y : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hy_pw : TauCeti.IsPiecewiseC1On y v₀ v₁) :
    IntervalIntegrable (fun v ↦ potentialIntegrand (deriv y v)) volume v₀ v₁ := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (continuous_potentialIntegrand.comp_aestronglyMeasurable
      hy_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [potentialIntegrand_apply, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (deriv y v)]) (by positivity)

/-- **Integral Jensen lower bound via the lower convex envelope.** For $u_0 \le u_1$ in
`S.radialDomain`, $v_0 < v_1$, and any monotone admissible profile $u \in \mathcal{C}_{0,1}^m$ on
$[v_0, v_1]$,
$(v_1 - v_0)\,g^{**}\!\left(\frac{\Phi_{u_0}(u_1)}{v_1 - v_0}\right) \le \mathcal{R}[u]$. -/
theorem convexEnvelope_mul_le_resistance {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ ≤ u₁)
    (hv : v₀ < v₁) (hmem : u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁) :
    (v₁ - v₀) * convexEnvelope (S.radialDistance u₀ u₁ / (v₁ - v₀)) ≤
      S.resistance u v₀ v₁ := by
  obtain ⟨-, -, -, hy_pw, hae_nonneg, hint_deriv, hres⟩ := S.potentialComp_props hv.le hmem
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
  let k : ℝ := S.radialDistance u₀ u₁ / (v₁ - v₀)
  have hk_nonneg : 0 ≤ k := div_nonneg (S.radialDistance_nonneg hu₀ hu₁ hu) (sub_pos.mpr hv).le
  have hdv : v₁ - v₀ ≠ 0 := (sub_pos.mpr hv).ne'
  have hint_supp : IntervalIntegrable
      (fun v ↦ convexEnvelope k + convexEnvelopeSlope k * (deriv y v - k)) volume v₀ v₁ :=
    intervalIntegrable_const.add
      ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).const_mul _)
  have hint_pot := intervalIntegrable_potentialIntegrand_deriv hy_pw
  have hae_le : ∀ᵐ v ∂volume.restrict (Ioc v₀ v₁),
      convexEnvelope k + convexEnvelopeSlope k * (deriv y v - k) ≤
        potentialIntegrand (deriv y v) := by
    refine (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_nonneg).mono fun v hv0 ↦
      (convexEnvelope_supporting_line hk_nonneg hv0).trans
        (convexEnvelope_le_potentialIntegrand hv0)
  have hmono : ∫ v in v₀..v₁, (convexEnvelope k + convexEnvelopeSlope k * (deriv y v - k)) ≤
      ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
    rw [intervalIntegral.integral_of_le hv.le, intervalIntegral.integral_of_le hv.le]
    exact setIntegral_mono_ae_restrict hint_supp.1 hint_pot.1 hae_le
  have hlin_int : ∫ v in v₀..v₁, (convexEnvelope k + convexEnvelopeSlope k * (deriv y v - k)) =
      (v₁ - v₀) * convexEnvelope k := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hy_pw.intervalIntegrable_deriv intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, hint_deriv,
      smul_eq_mul, smul_eq_mul]
    have hk_mul : (v₁ - v₀) * k = S.radialDistance u₀ u₁ := mul_div_cancel₀ _ hdv
    rw [hk_mul, sub_self, mul_zero, add_zero]
  rw [hres]
  exact hlin_int ▸ hmono

/-- **Exact affine excess integral representation.** For every $u \in \mathcal{C}_{0,1}^m$ on
$[v_0, v_1]$ ($v_0 \le v_1$) with $y = \Phi_{u_0} \circ u$,
$\mathcal{R}[u] - \left((v_1 - v_0) - \frac{\Phi_{u_0}(u_1)}{2}\right) =
\int_{v_0}^{v_1} \frac{y'(v)(y'(v) - 1)^2}{2(1 + y'(v)^2)}\,dv$. -/
theorem resistance_sub_affine_bound {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hv : v₀ ≤ v₁) (hmem : u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁) :
    S.resistance u v₀ v₁ - ((v₁ - v₀) - S.radialDistance u₀ u₁ / 2) =
      ∫ v in v₀..v₁,
        deriv (S.radialPotential u₀ ∘ u) v * (deriv (S.radialPotential u₀ ∘ u) v - 1) ^ 2 /
          (2 * (1 + (deriv (S.radialPotential u₀ ∘ u) v) ^ 2)) := by
  obtain ⟨-, -, -, hy_pw, -, hint_deriv, hres⟩ := S.potentialComp_props hv hmem
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
  have hint_pot := intervalIntegrable_potentialIntegrand_deriv hy_pw
  have hint_aff : IntervalIntegrable (fun v ↦ 1 - deriv y v / 2) volume v₀ v₁ :=
    intervalIntegrable_const.sub (hy_pw.intervalIntegrable_deriv.div_const 2)
  have haff_val : ∫ v in v₀..v₁, (1 - deriv y v / 2) =
      (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hy_pw.intervalIntegrable_deriv.div_const 2),
      intervalIntegral.integral_const, intervalIntegral.integral_div, hint_deriv, smul_eq_mul,
      mul_one]
  rw [hres, ← haff_val, ← intervalIntegral.integral_sub hint_pot hint_aff]
  exact intervalIntegral.integral_congr fun v _ ↦ potentialIntegrand_sub_affine (deriv y v)

private lemma affine_excess_eq_iff_ae_deriv_zero_or_one {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hv : v₀ ≤ v₁) (hmem : u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁) :
    S.resistance u v₀ v₁ = (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ↔
      ∀ᵐ v ∂volume.restrict (Icc v₀ v₁),
        deriv (S.radialPotential u₀ ∘ u) v = 0 ∨ deriv (S.radialPotential u₀ ∘ u) v = 1 := by
  obtain ⟨-, -, -, hy_pw, hae_nonneg, -, -⟩ := S.potentialComp_props hv hmem
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
  let φ : ℝ → ℝ := fun v ↦ deriv y v * (deriv y v - 1) ^ 2 / (2 * (1 + (deriv y v) ^ 2))
  have hint_φ : IntegrableOn φ (Ioc v₀ v₁) volume := by
    have hφ_eq : φ = fun v ↦ potentialIntegrand (deriv y v) - (1 - deriv y v / 2) :=
      funext fun v ↦ (potentialIntegrand_sub_affine (deriv y v)).symm
    rw [← uIoc_of_le hv, ← intervalIntegrable_iff, hφ_eq]
    exact (intervalIntegrable_potentialIntegrand_deriv hy_pw).sub
      (intervalIntegrable_const.sub (hy_pw.intervalIntegrable_deriv.div_const 2))
  have hae_Ioc_nonneg : ∀ᵐ v ∂volume.restrict (Ioc v₀ v₁), 0 ≤ φ v :=
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_nonneg).mono fun v hv0 ↦
      div_nonneg (mul_nonneg hv0 (sq_nonneg _)) (by positivity)
  rw [← sub_eq_zero, S.resistance_sub_affine_bound hv hmem,
    intervalIntegral.integral_of_le hv, integral_eq_zero_iff_of_nonneg_ae hae_Ioc_nonneg hint_φ,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine ⟨fun hae ↦ hae.mono fun v hv0 ↦ ?_, fun hae ↦ hae.mono fun v h01 ↦ ?_⟩
  · dsimp only [φ, Pi.zero_apply] at hv0
    have hden : (0 : ℝ) < 2 * (1 + (deriv y v) ^ 2) := by positivity
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hv0).resolve_right hden.ne') with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
  · dsimp only [φ, y, Pi.zero_apply]
    rcases h01 with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring

/-- **Characterization of global minimizers attaining the affine resistance bound.** When
$u_0 < u_1$ in `S.radialDomain`, $v_0 < v_1$, $\Phi_{u_0}(u_1) < v_1 - v_0$, and
$u \in \mathcal{C}_{0,1}^m$ on $[v_0, v_1]$, the equality
$\mathcal{R}[u] = (v_1 - v_0) - \frac{1}{2}\Phi_{u_0}(u_1)$ holds if and only if
$(\Phi_{u_0} \circ u)'(v) \in \{0, 1\}$ almost everywhere on $[v_0, v_1]$. -/
theorem admissibleMonotone_eq_min_iff_ae_deriv_zero_or_one {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) (hmem : u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁) :
    S.resistance u v₀ v₁ = (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ↔
      ∀ᵐ v ∂volume.restrict (Icc v₀ v₁),
        deriv (S.radialPotential u₀ ∘ u) v = 0 ∨ deriv (S.radialPotential u₀ ∘ u) v = 1 := by
  have hlb := S.convexEnvelope_mul_le_resistance hu₀ hu₁ hu.le hv hmem
  rw [convexEnvelope_of_le_one ((div_le_one (sub_pos.mpr hv)).mpr hΔ.le)] at hlb
  have hlin : (v₁ - v₀) * (1 - S.radialDistance u₀ u₁ / (v₁ - v₀) / 2) =
      (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by field_simp [(sub_pos.mpr hv).ne']
  rw [hlin] at hlb
  exact ⟨fun h ↦ (S.affine_excess_eq_iff_ae_deriv_zero_or_one hv.le hmem).mp
      (le_antisymm h.le hlb),
    (S.affine_excess_eq_iff_ae_deriv_zero_or_one hv.le hmem).mpr⟩

/-- **Unique global minimization by the smooth loxodrome for small angular amplitude.** When
$u_0 < u_1$ in `S.radialDomain`, $v_0 < v_1$, and $v_1 - v_0 \le \Phi_{u_0}(u_1)$, the smooth
loxodrome `S.loxodromeProfile u₀ u₁ v₀ v₁` belongs to `S.AdmissibleMonotone u₀ u₁ v₀ v₁`, has
resistance $\frac{v_1 - v_0}{1 + (\Phi_{u_0}(u_1) / (v_1 - v_0))^2}$, minimizes resistance across
all monotone admissible profiles, and is the unique global minimizer on $[v_0, v_1]$ (including at
the critical slope boundary $v_1 - v_0 = \Phi_{u_0}(u_1)$). -/
theorem loxodromeProfile_isUniqueGlobalMin_of_amplitude_le {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hΔ : v₁ - v₀ ≤ S.radialDistance u₀ u₁) :
    S.loxodromeProfile u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ∧
      S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ =
        (v₁ - v₀) / (1 + (S.radialDistance u₀ u₁ / (v₁ - v₀)) ^ 2) ∧
      (∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
        S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ≤ S.resistance u v₀ v₁) ∧
      (∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
        S.resistance u v₀ v₁ = S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ↔
          EqOn u (S.loxodromeProfile u₀ u₁ v₀ v₁) (Icc v₀ v₁)) := by
  have hdv_pos : 0 < v₁ - v₀ := sub_pos.mpr hv
  let k : ℝ := S.radialDistance u₀ u₁ / (v₁ - v₀)
  have hk : 1 ≤ k := (one_le_div hdv_pos).mpr hΔ
  have hlox_mem := S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu.le hv
  have hlox_res : S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ =
      (v₁ - v₀) / (1 + k ^ 2) := by
    rw [S.resistance_loxodromeProfile hu₀ hu₁ hu.le hv]
    have hden1 : (v₁ - v₀) ^ 2 + (S.radialDistance u₀ u₁) ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + k ^ 2 ≠ 0 := by positivity
    dsimp only [k]; field_simp [hdv_pos.ne', hden1, hden2]
  have hmin : ∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
      S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ≤ S.resistance u v₀ v₁ := by
    intro u hmem
    have hj := S.convexEnvelope_mul_le_resistance hu₀ hu₁ hu.le hv hmem
    rw [convexEnvelope_of_one_le hk, mul_one_div] at hj
    exact hlox_res ▸ hj
  refine ⟨hlox_mem, hlox_res, hmin, fun u hmem ↦ ⟨fun heq_res ↦ ?_,
    fun heq ↦ S.resistance_congr heq hv.le⟩⟩
  obtain ⟨-, -, -, hy_pw, hae_nonneg, hint_deriv, hres⟩ := S.potentialComp_props hv.le hmem
  obtain ⟨-, hdom, -, hu0, -⟩ := S.mem_admissibleMonotone_iff.mp hmem
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ u
  have hae_deriv_eq : ∀ᵐ v ∂volume.restrict (Icc v₀ v₁), deriv y v = k := by
    rcases hk.eq_or_lt with hk_eq | hk_gt
    · have hL_eq : S.radialDistance u₀ u₁ = v₁ - v₀ := by
        have := (div_eq_one_iff_eq hdv_pos.ne').mp hk_eq.symm; linarith
      have hres_aff : S.resistance u v₀ v₁ = (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
        rw [heq_res, hlox_res, ← hk_eq, hL_eq]; ring
      have hae01 := (S.affine_excess_eq_iff_ae_deriv_zero_or_one hv.le hmem).mp hres_aff
      have hae_sub_nonneg : ∀ᵐ v ∂volume.restrict (Ioc v₀ v₁), 0 ≤ 1 - deriv y v := by
        refine (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae01).mono fun v h01 ↦ ?_
        rcases h01 with h0 | h1 <;> linarith
      have hint_sub : IntegrableOn (fun v ↦ 1 - deriv y v) (Ioc v₀ v₁) volume := by
        simpa only [uIoc_of_le hv.le] using
          (intervalIntegrable_const.sub hy_pw.intervalIntegrable_deriv).1
      have hint_zero : ∫ v in Ioc v₀ v₁, (1 - deriv y v) = 0 := by
        rw [← intervalIntegral.integral_of_le hv.le,
          intervalIntegral.integral_sub intervalIntegrable_const hy_pw.intervalIntegrable_deriv,
          intervalIntegral.integral_const, hint_deriv, hL_eq, smul_eq_mul, mul_one, sub_self]
      have hae_one : ∀ᵐ v ∂volume.restrict (Icc v₀ v₁), 1 - deriv y v = 0 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact (integral_eq_zero_iff_of_nonneg_ae hae_sub_nonneg hint_sub).mp hint_zero
      exact hae_one.mono fun v hv1 ↦ by linarith [hk_eq]
    · let c : ℝ := 2 * k / (1 + k ^ 2) ^ 2
      let ψ : ℝ → ℝ := fun v ↦
        potentialIntegrand (deriv y v) - (potentialIntegrand k - c * (deriv y v - k))
      have hint_lin : IntervalIntegrable (fun v ↦ potentialIntegrand k - c * (deriv y v - k))
          volume v₀ v₁ :=
        intervalIntegrable_const.sub
          ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).const_mul c)
      have hint_ψ : IntegrableOn ψ (Ioc v₀ v₁) volume := by
        simpa only [uIoc_of_le hv.le] using
          ((intervalIntegrable_potentialIntegrand_deriv hy_pw).sub hint_lin).1
      have hae_ψ_nonneg : ∀ᵐ v ∂volume.restrict (Ioc v₀ v₁), 0 ≤ ψ v := by
        refine (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_nonneg).mono
          fun v hv0 ↦ sub_nonneg.mpr (potentialIntegrand_supporting_line_le hk hv0)
      have hint_ψ_zero : ∫ v in Ioc v₀ v₁, ψ v = 0 := by
        rw [← intervalIntegral.integral_of_le hv.le,
          intervalIntegral.integral_sub (intervalIntegrable_potentialIntegrand_deriv hy_pw)
            hint_lin,
          intervalIntegral.integral_sub intervalIntegrable_const
            ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).const_mul c),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hy_pw.intervalIntegrable_deriv intervalIntegrable_const,
          intervalIntegral.integral_const, intervalIntegral.integral_const, hint_deriv,
          ← hres, heq_res, hlox_res, potentialIntegrand_apply, smul_eq_mul, smul_eq_mul]
        have hk_mul : (v₁ - v₀) * k = S.radialDistance u₀ u₁ := mul_div_cancel₀ _ hdv_pos.ne'
        rw [hk_mul, sub_self, mul_zero, sub_zero, mul_one_div, sub_self]
      have hae_ψ_zero : ∀ᵐ v ∂volume.restrict (Icc v₀ v₁), ψ v = 0 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact (integral_eq_zero_iff_of_nonneg_ae hae_ψ_nonneg hint_ψ).mp hint_ψ_zero
      refine (hae_nonneg.and hae_ψ_zero).mono fun v ⟨hv0, hψ0⟩ ↦ ?_
      dsimp only [ψ, c, Pi.zero_apply] at hψ0
      rw [potentialIntegrand_supporting_line] at hψ0
      have hden : (0 : ℝ) < (1 + (deriv y v) ^ 2) * (1 + k ^ 2) ^ 2 := by positivity
      have hpos_fac : 0 < k ^ 2 + 2 * k * deriv y v - 1 := by nlinarith
      have hsq0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hψ0).resolve_right hden.ne')).resolve_right
        hpos_fac.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hy_aff := IsPiecewiseC1On.eq_affine_of_ae_deriv_eq_const hv.le hy_pw hae_deriv_eq
  have hy0 : y v₀ = 0 := by simp [y, Function.comp_apply, hu0]
  intro v hv_mem
  have hyv : y v = k * (v - v₀) := by linarith [hy_aff v hv_mem]
  have hu_eq := S.invRadialPotential_radialPotential hu₀ (hdom v hv_mem)
  rw [← hu_eq, show S.radialPotential u₀ (u v) = y v from rfl, hyv, S.loxodromeProfile_def]

/-- **Global minimization by the optimal truncated loxodrome for large angular amplitude.** When
$u_0 < u_1$ in `S.radialDomain`, $v_0 < v_1$, and $\Phi_{u_0}(u_1) < v_1 - v_0$, the truncated
loxodrome with junction $V = v_0 + \Phi_{u_0}(u_1)$ lies in `S.AdmissibleMonotone u₀ u₁ v₀ v₁` and
attains the global minimum resistance $(v_1 - v_0) - \frac{1}{2}\Phi_{u_0}(u_1)$ across all
monotone admissible profiles. -/
theorem truncatedLoxodrome_isGlobalMin_of_lt_amplitude {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) :
    let V := v₀ + S.radialDistance u₀ u₁
    S.truncatedLoxodrome u₀ u₁ v₀ v₁ V ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ∧
      S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) v₀ v₁ =
        (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ∧
      (∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
        (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ≤ S.resistance u v₀ v₁) ∧
      sInf ((fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleMonotone u₀ u₁ v₀ v₁) =
        (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
  intro V
  obtain ⟨hV_mem, -, hres_V, -, -, -⟩ := S.optimal_truncatedLoxodrome hu₀ hu₁ hu hΔ
  have htrunc_mem := S.truncatedLoxodrome_mem_admissibleMonotone hu₀ hu₁ hu.le hV_mem
  have hdv_pos : 0 < v₁ - v₀ := sub_pos.mpr hv
  have hk_le : S.radialDistance u₀ u₁ / (v₁ - v₀) ≤ 1 := (div_le_one hdv_pos).mpr hΔ.le
  have hlb : ∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
      (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ≤ S.resistance u v₀ v₁ := by
    intro u hmem
    have hj := S.convexEnvelope_mul_le_resistance hu₀ hu₁ hu.le hv hmem
    rw [convexEnvelope_of_le_one hk_le] at hj
    have hlin : (v₁ - v₀) * (1 - S.radialDistance u₀ u₁ / (v₁ - v₀) / 2) =
        (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
      field_simp [hdv_pos.ne']
    exact hlin ▸ hj
  have hsInf : sInf ((fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleMonotone u₀ u₁ v₀ v₁) =
      (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
    let A := (fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleMonotone u₀ u₁ v₀ v₁
    have hbdd : ∀ r ∈ A, (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ≤ r := by
      rintro _ ⟨u, hmem, rfl⟩; exact hlb u hmem
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ ⟨_, htrunc_mem⟩) hbdd)
    exact hres_V ▸ csInf_le ⟨_, hbdd⟩ ⟨_, htrunc_mem, rfl⟩
  exact ⟨htrunc_mem, hres_V, hlb, hsInf⟩

/-- **Global-minimizer characterization in the large-amplitude regime.** When $u_0 < u_1$ in
`S.radialDomain`, $v_0 < v_1$, and $\Phi_{u_0}(u_1) < v_1 - v_0$, a monotone admissible profile
$u \in \mathcal{C}_{0,1}^m$ minimizes `S.resistance` over $\mathcal{C}_{0,1}^m$ if and only if
$(\Phi_{u_0} \circ u)'(v) \in \{0, 1\}$ almost everywhere on $[v_0, v_1]$. -/
theorem isGlobalMin_iff_ae_deriv_zero_or_one_of_lt_amplitude {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) (hmem : u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁) :
    (∀ w ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁, S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁) ↔
      ∀ᵐ v ∂volume.restrict (Icc v₀ v₁),
        deriv (S.radialPotential u₀ ∘ u) v = 0 ∨ deriv (S.radialPotential u₀ ∘ u) v = 1 := by
  obtain ⟨htrunc_mem, hres_V, hlb, -⟩ :=
    S.truncatedLoxodrome_isGlobalMin_of_lt_amplitude hu₀ hu₁ hu hv hΔ
  rw [← S.admissibleMonotone_eq_min_iff_ae_deriv_zero_or_one hu₀ hu₁ hu hv hΔ hmem]
  exact ⟨fun hmin ↦ le_antisymm (hres_V ▸ hmin _ htrunc_mem) (hlb u hmem),
    fun heq w hw ↦ heq ▸ hlb w hw⟩

/-- Delayed truncated loxodrome profile starting with a constant-radius arc $u(v) = u_0$ on
$[v_0, v_1 - \Phi_{u_0}(u_1)]$ followed by a unit-conformal-slope loxodrome reaching $u_1$ at
$v_1$. -/
def delayedTruncatedLoxodrome (u₀ u₁ _v₀ v₁ v : ℝ) : ℝ :=
  if v ≤ v₁ - S.radialDistance u₀ u₁ then u₀
  else S.invRadialPotential u₀ (v - (v₁ - S.radialDistance u₀ u₁))

theorem delayedTruncatedLoxodrome_def (u₀ u₁ v₀ v₁ v : ℝ) :
    S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁ v =
      if v ≤ v₁ - S.radialDistance u₀ u₁ then u₀
      else S.invRadialPotential u₀ (v - (v₁ - S.radialDistance u₀ u₁)) := rfl

private lemma delayedTruncatedLoxodrome_eq_ite_loxodrome {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (v₀ v₁ v : ℝ) :
    S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁ v =
      if v ≤ v₁ - S.radialDistance u₀ u₁ then u₀
      else S.loxodromeProfile u₀ u₁ (v₁ - S.radialDistance u₀ u₁) v₁ v := by
  have hL : S.radialDistance u₀ u₁ ≠ 0 := (S.radialDistance_pos hu₀ hu₁ hu).ne'
  rw [delayedTruncatedLoxodrome_def, S.loxodromeProfile_def,
    show v₁ - (v₁ - S.radialDistance u₀ u₁) = S.radialDistance u₀ u₁ by ring,
    div_self hL, one_mul]

/-- Admissibility `S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁`
when $u_0 < u_1$ and $\Phi_{u_0}(u_1) < v_1 - v_0$. -/
theorem delayedTruncatedLoxodrome_mem_admissibleMonotone {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) :
    S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ := by
  have hL : 0 < S.radialDistance u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  let W : ℝ := v₁ - S.radialDistance u₀ u₁
  have hW : W ∈ Ioo v₀ v₁ := ⟨by dsimp [W]; linarith, by dsimp [W]; linarith⟩
  obtain ⟨hlox_pw, hlox_dom, hlox_mono, hlox_W, hlox_v1⟩ :=
    S.mem_admissibleMonotone_iff.mp
      (S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu.le hW.2)
  have hconst_pw : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ u₀) v₀ W :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  have heq_fn : S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁ =
      fun v ↦ if v ≤ W then u₀ else S.loxodromeProfile u₀ u₁ W v₁ v :=
    funext (S.delayedTruncatedLoxodrome_eq_ite_loxodrome hu₀ hu₁ hu v₀ v₁)
  rw [heq_fn, S.mem_admissibleMonotone_iff]
  refine ⟨hconst_pw.if_le hlox_pw hW.1.le hW.2.le hlox_W.symm, ?_, ?_, ?_, ?_⟩
  · intro v hv_mem; split_ifs with hle
    · exact hu₀
    · exact hlox_dom v ⟨le_of_not_ge hle, hv_mem.2⟩
  · intro x hx y hy hxy; dsimp only
    split_ifs with hx_le hy_le hy_le'
    · exact le_rfl
    · exact hlox_W.symm.trans_le
        (hlox_mono ⟨le_rfl, hW.2.le⟩ ⟨le_of_not_ge hy_le, hy.2⟩ (le_of_not_ge hy_le))
    · exact absurd (hxy.trans hy_le') hx_le
    · exact hlox_mono ⟨le_of_not_ge hx_le, hx.2⟩ ⟨le_of_not_ge hy_le', hy.2⟩ hxy
  · simp [hW.1.le]
  · simp [not_le.mpr hW.2, hlox_v1]

/-- Exact minimum resistance
$\mathcal{R}[u_{\mathrm{delay}}] = (v_1 - v_0) - \frac{1}{2}\Phi_{u_0}(u_1)$ of
`S.delayedTruncatedLoxodrome` when $u_0 < u_1$ and $\Phi_{u_0}(u_1) < v_1 - v_0$. -/
theorem resistance_delayedTruncatedLoxodrome {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) :
    S.resistance (S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁) v₀ v₁ =
      (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 := by
  have hL : 0 < S.radialDistance u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  let W : ℝ := v₁ - S.radialDistance u₀ u₁
  have hW : W ∈ Ioo v₀ v₁ := ⟨by dsimp [W]; linarith, by dsimp [W]; linarith⟩
  obtain ⟨hpw, hdom, -, -, -⟩ := S.mem_admissibleMonotone_iff.mp
    (S.delayedTruncatedLoxodrome_mem_admissibleMonotone hu₀ hu₁ hu hΔ)
  rw [S.resistance_split hpw hdom hW.1.le hW.2.le]
  have heq₁ : EqOn (S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁) (fun _ ↦ u₀) (Icc v₀ W) :=
    fun v hv_mem ↦ by rw [delayedTruncatedLoxodrome_def, ite_eq_left hv_mem.2]
  have heq₂ : EqOn (S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁)
      (S.loxodromeProfile u₀ u₁ W v₁) (Icc W v₁) := fun v hv_mem ↦ by
    rw [S.delayedTruncatedLoxodrome_eq_ite_loxodrome hu₀ hu₁ hu]
    split_ifs with hle
    · rw [le_antisymm hv_mem.1 hle, S.loxodromeProfile_left hu₀]
    · rfl
  have hconst : S.resistance (fun _ ↦ u₀) v₀ W = W - v₀ := by
    rw [S.resistance_def, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun v _ ↦ by
      dsimp only; rw [deriv_const, S.graphLagrangian_apply]; simp [(S.warping_sq_pos hu₀).ne']]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [S.resistance_congr heq₁ hW.1.le, hconst, S.resistance_congr heq₂ hW.2.le,
    S.resistance_loxodromeProfile hu₀ hu₁ hu.le hW.2,
    show v₁ - W = S.radialDistance u₀ u₁ by dsimp [W]; ring]
  have hden : (S.radialDistance u₀ u₁) ^ 2 + (S.radialDistance u₀ u₁) ^ 2 ≠ 0 := by positivity
  dsimp [W]; field_simp [hden]; ring

/-- **Non-uniqueness of global minimizers for large angular amplitude.** When $u_0 < u_1$ in
`S.radialDomain` and $\Phi_{u_0}(u_1) < v_1 - v_0$, `S.delayedTruncatedLoxodrome` is a second
monotone admissible global minimizer attaining $(v_1 - v_0) - \frac{1}{2}\Phi_{u_0}(u_1)$ that
differs from the canonical truncated loxodrome on $[v_0, v_1]$. -/
theorem exists_ne_globalMin_of_lt_amplitude {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁)
    (hΔ : S.radialDistance u₀ u₁ < v₁ - v₀) :
    S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ∧
      S.resistance (S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁) v₀ v₁ =
        (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ∧
      ¬ EqOn (S.delayedTruncatedLoxodrome u₀ u₁ v₀ v₁)
        (S.truncatedLoxodrome u₀ u₁ v₀ v₁ (v₀ + S.radialDistance u₀ u₁)) (Icc v₀ v₁) := by
  have hL : 0 < S.radialDistance u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  refine ⟨S.delayedTruncatedLoxodrome_mem_admissibleMonotone hu₀ hu₁ hu hΔ,
    S.resistance_delayedTruncatedLoxodrome hu₀ hu₁ hu hΔ, fun heq ↦ ?_⟩
  let vm : ℝ := min (v₀ + S.radialDistance u₀ u₁) (v₁ - S.radialDistance u₀ u₁)
  have hvm_gt : v₀ < vm := lt_min (by linarith) (by linarith)
  have hvm_le_V : vm ≤ v₀ + S.radialDistance u₀ u₁ := min_le_left _ _
  have hvm_le_W : vm ≤ v₁ - S.radialDistance u₀ u₁ := min_le_right _ _
  have hvm_Icc : vm ∈ Icc v₀ v₁ := ⟨hvm_gt.le, hvm_le_W.trans (by linarith)⟩
  have hval := heq hvm_Icc
  rw [delayedTruncatedLoxodrome_def, ite_eq_left hvm_le_W, S.truncatedLoxodrome_def,
    ite_eq_left hvm_le_V, show (v₀ + S.radialDistance u₀ u₁) - v₀ = S.radialDistance u₀ u₁ by ring,
    div_self hL.ne', one_mul] at hval
  have hsub := S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu.le
  have hlt := S.strictMonoOn_invRadialPotential hu₀ (hsub ⟨le_rfl, hL.le⟩)
    (hsub ⟨sub_nonneg.mpr hvm_gt.le, by linarith⟩) (sub_pos.mpr hvm_gt)
  rw [S.invRadialPotential_zero hu₀] at hlt
  exact hlt.ne hval

/-- **Unified convex-envelope infimum formula on `AdmissibleMonotone`.** Whenever $u_0 < u_1$ in
`S.radialDomain` and $v_0 < v_1$,
$\inf_{u \in \mathcal{C}_{0,1}^m} \mathcal{R}[u] =
(v_1 - v_0)\,g^{**}\!\left(\frac{\Phi_{u_0}(u_1)}{v_1 - v_0}\right)$. -/
theorem sInf_resistance_admissibleMonotone {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁) :
    sInf ((fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleMonotone u₀ u₁ v₀ v₁) =
      (v₁ - v₀) * convexEnvelope (S.radialDistance u₀ u₁ / (v₁ - v₀)) := by
  have hdv_pos : 0 < v₁ - v₀ := sub_pos.mpr hv
  rcases le_or_gt (v₁ - v₀) (S.radialDistance u₀ u₁) with hle | hgt
  · obtain ⟨hlox_mem, hlox_res, hmin, -⟩ :=
      S.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le hu₀ hu₁ hu hv hle
    have hk : 1 ≤ S.radialDistance u₀ u₁ / (v₁ - v₀) := (one_le_div hdv_pos).mpr hle
    rw [convexEnvelope_of_one_le hk, mul_one_div, ← hlox_res]
    let A := (fun u ↦ S.resistance u v₀ v₁) '' S.AdmissibleMonotone u₀ u₁ v₀ v₁
    have hbdd : ∀ r ∈ A, S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ≤ r := by
      rintro _ ⟨u, hmem, rfl⟩; exact hmin u hmem
    exact le_antisymm (csInf_le ⟨_, hbdd⟩ ⟨_, hlox_mem, rfl⟩)
      (le_csInf (Set.Nonempty.image _ ⟨_, hlox_mem⟩) hbdd)
  · obtain ⟨-, -, -, hsInf⟩ := S.truncatedLoxodrome_isGlobalMin_of_lt_amplitude hu₀ hu₁ hu hv hgt
    have hk_le : S.radialDistance u₀ u₁ / (v₁ - v₀) ≤ 1 := (div_le_one hdv_pos).mpr hgt.le
    rw [hsInf, convexEnvelope_of_le_one hk_le]
    field_simp [hdv_pos.ne']

/-- **Global minimizer classification dichotomy for Newton's resistance problem on Riemannian
surfaces.** Given $u_0 < u_1$ in `S.radialDomain` and $v_0 < v_1$ with conformal radial distance
$L = \Phi_{u_0}(u_1)$:
1. If $v_1 - v_0 \le L$, the smooth loxodrome `S.loxodromeProfile u₀ u₁ v₀ v₁` is the unique global
   minimizer in `S.AdmissibleMonotone u₀ u₁ v₀ v₁` (up to agreement on $[v_0, v_1]$).
2. If $L < v_1 - v_0$, the truncated loxodrome with junction $v_0 + L$ attains the global minimum
   $(v_1 - v_0) - L / 2$ in `S.AdmissibleMonotone u₀ u₁ v₀ v₁`, and global minimizers are not
   unique. -/
theorem global_minimizer_dichotomy {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁) :
    (v₁ - v₀ ≤ S.radialDistance u₀ u₁ →
      S.loxodromeProfile u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ∧
        S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ =
          (v₁ - v₀) / (1 + (S.radialDistance u₀ u₁ / (v₁ - v₀)) ^ 2) ∧
        (∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
          S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ≤ S.resistance u v₀ v₁) ∧
        (∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
          S.resistance u v₀ v₁ = S.resistance (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ↔
            EqOn u (S.loxodromeProfile u₀ u₁ v₀ v₁) (Icc v₀ v₁))) ∧
    (S.radialDistance u₀ u₁ < v₁ - v₀ →
      let V := v₀ + S.radialDistance u₀ u₁
      S.truncatedLoxodrome u₀ u₁ v₀ v₁ V ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ∧
        S.resistance (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) v₀ v₁ =
          (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ∧
        (∀ u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
          (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ≤ S.resistance u v₀ v₁) ∧
        (∃ w ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁,
          S.resistance w v₀ v₁ = (v₁ - v₀) - S.radialDistance u₀ u₁ / 2 ∧
            ¬ EqOn w (S.truncatedLoxodrome u₀ u₁ v₀ v₁ V) (Icc v₀ v₁))) := by
  refine ⟨fun hle ↦ S.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le hu₀ hu₁ hu hv hle,
    fun hgt ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := S.truncatedLoxodrome_isGlobalMin_of_lt_amplitude hu₀ hu₁ hu hv hgt
  obtain ⟨hw_mem, hw_res, hw_ne⟩ := S.exists_ne_globalMin_of_lt_amplitude hu₀ hu₁ hu hgt
  exact ⟨h1, h2, h3, _, hw_mem, hw_res, hw_ne⟩

end GlobalMinimizers

end GeodesicSurface

/-! ### Closed-form conformal potentials on two-dimensional space forms -/

section SpaceFormPotentials

/-- Closed-form conformal radial potential $\Phi_{u_0}(u_1) = \log u_1 - \log u_0$ on the
Euclidean polar surface `euclideanGeodesicSurface` ($u_0, u_1 > 0$). -/
theorem radialPotential_euclideanGeodesicSurface {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (hu₁ : 0 < u₁) :
    euclideanGeodesicSurface.radialPotential u₀ u₁ = Real.log u₁ - Real.log u₀ := by
  rw [GeodesicSurface.radialPotential_def, euclideanGeodesicSurface_warping]
  have hpos : ∀ s ∈ uIcc u₀ u₁, 0 < s := fun s hs ↦ by
    rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hderiv : ∀ s ∈ uIcc u₀ u₁, HasDerivAt Real.log s⁻¹ s :=
    fun s hs ↦ Real.hasDerivAt_log (hpos s hs).ne'
  have hint : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume u₀ u₁ :=
    (continuousOn_id.inv₀ fun s hs ↦ (hpos s hs).ne').intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Normalized Euclidean conformal potential $\Phi_1(u) = \log u$ for $u > 0$. -/
theorem radialPotential_euclideanGeodesicSurface_one {u : ℝ} (hu : 0 < u) :
    euclideanGeodesicSurface.radialPotential 1 u = Real.log u := by
  rw [radialPotential_euclideanGeodesicSurface zero_lt_one hu, Real.log_one, sub_zero]

/-- Closed-form conformal radial potential
$\Phi_{u_0}(u_1) = \log \tan\!\left(\frac{u_1 + \pi / 2}{2}\right) -
\log \tan\!\left(\frac{u_0 + \pi / 2}{2}\right)$ on the unit sphere `sphereGeodesicSurface` for
latitudes $u_0, u_1 \in (-\pi / 2, \pi / 2)$. -/
theorem radialPotential_sphereGeodesicSurface {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hu₁ : u₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    sphereGeodesicSurface.radialPotential u₀ u₁ =
      Real.log (Real.tan ((u₁ + Real.pi / 2) / 2)) -
        Real.log (Real.tan ((u₀ + Real.pi / 2) / 2)) := by
  rw [GeodesicSurface.radialPotential_def, sphereGeodesicSurface_warping]
  have hsub : uIcc u₀ u₁ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s hs ↦ by
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [hu₀.1, hu₁.1], by linarith [hu₀.2, hu₁.2]⟩
  let F : ℝ → ℝ := fun s ↦ Real.log (Real.tan ((s + Real.pi / 2) / 2))
  have hderiv : ∀ s ∈ uIcc u₀ u₁, HasDerivAt F (Real.cos s)⁻¹ s := fun s hs ↦ by
    have hs_Ioo := hsub hs
    let θ : ℝ := (s + Real.pi / 2) / 2
    have hθ_Ioo : θ ∈ Ioo 0 (Real.pi / 2) :=
      ⟨by dsimp [θ]; linarith [hs_Ioo.1], by dsimp [θ]; linarith [hs_Ioo.2]⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_Ioo.1, Real.pi_pos], hθ_Ioo.2⟩
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 (by linarith [hθ_Ioo.2, Real.pi_pos])
    have htan_ne : Real.tan θ ≠ 0 :=
      Real.tan_eq_sin_div_cos θ ▸ (div_pos hsin_pos hcos_pos).ne'
    have hdtan_θ : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := by
      refine (((Real.hasDerivAt_sin θ).fun_div (Real.hasDerivAt_cos θ)
        hcos_pos.ne').congr_of_eventuallyEq
        (Eventually.of_forall Real.tan_eq_sin_div_cos)).congr_deriv ?_
      have h1 : Real.cos θ * Real.cos θ - Real.sin θ * (-Real.sin θ) = 1 := by
        linear_combination Real.cos_sq_add_sin_sq θ
      rw [h1]
    have hdθ : HasDerivAt (fun t ↦ (t + Real.pi / 2) / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).add_const (Real.pi / 2)).div_const 2
    have hdtan := hdtan_θ.comp s hdθ
    refine ((Real.hasDerivAt_log htan_ne).comp s hdtan).congr_deriv ?_
    have hcos_s : Real.cos s = 2 * Real.sin θ * Real.cos θ := by
      have h2θ : 2 * θ = s + Real.pi / 2 := by dsimp [θ]; ring
      rw [← Real.sin_add_pi_div_two, ← h2θ, Real.sin_two_mul]
    rw [Real.tan_eq_sin_div_cos, hcos_s]
    field_simp [hcos_pos.ne', hsin_pos.ne']
  have hint : IntervalIntegrable (fun s ↦ (Real.cos s)⁻¹) volume u₀ u₁ :=
    (Real.continuous_cos.continuousOn.inv₀
      fun s hs ↦ (Real.cos_pos_of_mem_Ioo (hsub hs)).ne').intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Latitude-shift sharpness witness on `sphereGeodesicSurface`: at the equator $u_0 = 0$ and
latitude $u_1 = \pi / 3$ (both in $(-\pi / 2, \pi / 2)$ with $u_0 < u_1$), the conformal potential
`sphereGeodesicSurface.radialPotential 0 (π / 3)` is strictly positive whereas the unshifted
colatitude difference $\log \tan(\pi / 6) - \log \tan 0$ is strictly negative. -/
theorem sphereGeodesicSurface_unshifted_log_tan_neg :
    (0 : ℝ) ∈ sphereGeodesicSurface.radialDomain ∧
      Real.pi / 3 ∈ sphereGeodesicSurface.radialDomain ∧
      0 < sphereGeodesicSurface.radialPotential 0 (Real.pi / 3) ∧
      Real.log (Real.tan ((Real.pi / 3) / 2)) - Real.log (Real.tan (0 / 2)) < 0 := by
  have hu0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hu1 : Real.pi / 3 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨sphereGeodesicSurface_radialDomain ▸ hu0, sphereGeodesicSurface_radialDomain ▸ hu1,
    ?_, ?_⟩
  · exact sphereGeodesicSurface.radialDistance_pos
      (sphereGeodesicSurface_radialDomain ▸ hu0) (sphereGeodesicSurface_radialDomain ▸ hu1)
      (by positivity)
  · rw [zero_div, Real.tan_zero, Real.log_zero, sub_zero,
      show (Real.pi / 3) / 2 = Real.pi / 6 by ring, Real.tan_pi_div_six]
    have hsqrt : (1 : ℝ) < √3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact Real.log_neg (by positivity) (div_lt_one (by positivity) |>.mpr hsqrt)

/-- Closed-form conformal radial potential
$\Phi_{u_0}(u_1) = \log \tanh\!\left(\frac{u_1}{2}\right) - \log \tanh\!\left(\frac{u_0}{2}\right)$
on the hyperbolic plane `hyperbolicGeodesicSurface` ($u_0, u_1 > 0$). -/
theorem radialPotential_hyperbolicGeodesicSurface {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (hu₁ : 0 < u₁) :
    hyperbolicGeodesicSurface.radialPotential u₀ u₁ =
      Real.log (Real.tanh (u₁ / 2)) - Real.log (Real.tanh (u₀ / 2)) := by
  rw [GeodesicSurface.radialPotential_def, hyperbolicGeodesicSurface_warping]
  have hpos : ∀ s ∈ uIcc u₀ u₁, 0 < s := fun s hs ↦ by
    rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  let G : ℝ → ℝ := fun s ↦ Real.log (Real.tanh (s / 2))
  have hderiv : ∀ s ∈ uIcc u₀ u₁, HasDerivAt G (Real.sinh s)⁻¹ s := fun s hs ↦ by
    have hs_pos : 0 < s := hpos s hs
    have hsinh_pos : 0 < Real.sinh (s / 2) := Real.sinh_pos_iff.mpr (half_pos hs_pos)
    have hcosh_pos : 0 < Real.cosh (s / 2) := Real.cosh_pos (s / 2)
    have htanh_ne : Real.tanh (s / 2) ≠ 0 :=
      Real.tanh_eq_sinh_div_cosh (s / 2) ▸ (div_pos hsinh_pos hcosh_pos).ne'
    have hdtanh_y : HasDerivAt Real.tanh (1 / Real.cosh (s / 2) ^ 2) (s / 2) := by
      refine (((Real.hasDerivAt_sinh (s / 2)).fun_div (Real.hasDerivAt_cosh (s / 2))
        hcosh_pos.ne').congr_of_eventuallyEq
        (Eventually.of_forall Real.tanh_eq_sinh_div_cosh)).congr_deriv ?_
      have h1 : Real.cosh (s / 2) * Real.cosh (s / 2) -
          Real.sinh (s / 2) * Real.sinh (s / 2) = 1 := by
        linear_combination Real.cosh_sq_sub_sinh_sq (s / 2)
      rw [h1]
    have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have hdtanh := hdtanh_y.comp s hd_half
    refine ((Real.hasDerivAt_log htanh_ne).comp s hdtanh).congr_deriv ?_
    have hsinh_s : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by
      conv_lhs => rw [show s = 2 * (s / 2) by ring]
      exact Real.sinh_two_mul (s / 2)
    rw [Real.tanh_eq_sinh_div_cosh, hsinh_s]
    field_simp [hcosh_pos.ne', hsinh_pos.ne']
  have hint : IntervalIntegrable (fun s ↦ (Real.sinh s)⁻¹) volume u₀ u₁ :=
    (Real.continuous_sinh.continuousOn.inv₀
      fun s hs ↦ (Real.sinh_pos_iff.mpr (hpos s hs)).ne').intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

end SpaceFormPotentials

/-! ### Concrete intended-domain benchmarks across space forms and amplitude regimes -/

section ConcreteBenchmarks

private lemma exp_lt_inv_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp x < 1 / (1 - x) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx0.ne')
  rw [Real.exp_neg] at h
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul := mul_lt_mul_of_pos_right h hexp_pos
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  exact (lt_div_iff₀' (by linarith)).mpr (by linarith)

private lemma euclidean_one_two_props :
    (1 : ℝ) ∈ euclideanGeodesicSurface.radialDomain ∧
      (2 : ℝ) ∈ euclideanGeodesicSurface.radialDomain ∧
      euclideanGeodesicSurface.radialDistance 1 2 = Real.log 2 ∧
      1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  refine ⟨by rw [euclideanGeodesicSurface_radialDomain, mem_Ioi]; norm_num,
    by rw [euclideanGeodesicSurface_radialDomain, mem_Ioi]; norm_num, ?_,
    (Real.lt_log_iff_exp_lt zero_lt_two).mpr
      ((exp_lt_inv_one_sub (by norm_num) (by norm_num)).trans_eq (by norm_num)),
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])⟩
  rw [GeodesicSurface.radialDistance_def,
    radialPotential_euclideanGeodesicSurface_one zero_lt_two]

/-- **Euclidean large-amplitude benchmark ($A = (1, 0)$, $B = (2, 2\pi / 3)$).** On
`euclideanGeodesicSurface`, $L = \log 2 < 2\pi / 3$, the truncated loxodrome with junction
$V = \log 2$ attains the global minimum $\frac{2\pi}{3} - \frac{\log 2}{2}$ across
$\mathcal{C}_{0,1}^m$, and `delayedTruncatedLoxodrome` provides a distinct monotone global
minimizer. -/
theorem euclidean_globalMin_benchmark_truncated_two_pi_div_three :
    euclideanGeodesicSurface.radialDistance 1 2 = Real.log 2 ∧
      Real.log 2 < 2 * Real.pi / 3 ∧
      euclideanGeodesicSurface.truncatedLoxodrome 1 2 0 (2 * Real.pi / 3) (Real.log 2) ∈
        euclideanGeodesicSurface.AdmissibleMonotone 1 2 0 (2 * Real.pi / 3) ∧
      euclideanGeodesicSurface.resistance
          (euclideanGeodesicSurface.truncatedLoxodrome 1 2 0 (2 * Real.pi / 3) (Real.log 2))
          0 (2 * Real.pi / 3) = 2 * Real.pi / 3 - Real.log 2 / 2 ∧
      sInf ((fun u ↦ euclideanGeodesicSurface.resistance u 0 (2 * Real.pi / 3)) ''
          euclideanGeodesicSurface.AdmissibleMonotone 1 2 0 (2 * Real.pi / 3)) =
        2 * Real.pi / 3 - Real.log 2 / 2 ∧
      ¬ EqOn (euclideanGeodesicSurface.delayedTruncatedLoxodrome 1 2 0 (2 * Real.pi / 3))
        (euclideanGeodesicSurface.truncatedLoxodrome 1 2 0 (2 * Real.pi / 3) (Real.log 2))
        (Icc 0 (2 * Real.pi / 3)) := by
  obtain ⟨hu0, hu1, hL, -, hlog_lt1⟩ := euclidean_one_two_props
  have hlt : Real.log 2 < 2 * Real.pi / 3 := by linarith [Real.two_le_pi]
  have hΔ : euclideanGeodesicSurface.radialDistance 1 2 < 2 * Real.pi / 3 - 0 := by linarith
  obtain ⟨htrunc, hres, -, hsInf⟩ :=
    euclideanGeodesicSurface.truncatedLoxodrome_isGlobalMin_of_lt_amplitude hu0 hu1
      (by norm_num) (by positivity) hΔ
  obtain ⟨-, -, hne⟩ :=
    euclideanGeodesicSurface.exists_ne_globalMin_of_lt_amplitude hu0 hu1 (by norm_num) hΔ
  simp only [hL, zero_add, sub_zero] at htrunc hres hsInf hne
  exact ⟨hL, hlt, htrunc, hres, hsInf, hne⟩

/-- **Euclidean small-amplitude benchmark ($A = (1, 0)$, $C = (2, 1 / 2)$).** On
`euclideanGeodesicSurface`, $\Delta v = \frac{1}{2} < \log 2 = L$, and the smooth logarithmic
spiral `loxodromeProfile 1 2 0 (1 / 2)` is the unique global minimizer in $\mathcal{C}_{0,1}^m$
with minimum resistance $\frac{1 / 2}{1 + (2 \log 2)^2}$. -/
theorem euclidean_globalMin_benchmark_smooth_half :
    1 / 2 < euclideanGeodesicSurface.radialDistance 1 2 ∧
      euclideanGeodesicSurface.loxodromeProfile 1 2 0 (1 / 2) ∈
        euclideanGeodesicSurface.AdmissibleMonotone 1 2 0 (1 / 2) ∧
      euclideanGeodesicSurface.resistance
          (euclideanGeodesicSurface.loxodromeProfile 1 2 0 (1 / 2)) 0 (1 / 2) =
        (1 / 2) / (1 + (2 * Real.log 2) ^ 2) ∧
      ∀ u ∈ euclideanGeodesicSurface.AdmissibleMonotone 1 2 0 (1 / 2),
        euclideanGeodesicSurface.resistance u 0 (1 / 2) =
          euclideanGeodesicSurface.resistance
            (euclideanGeodesicSurface.loxodromeProfile 1 2 0 (1 / 2)) 0 (1 / 2) ↔
          EqOn u (euclideanGeodesicSurface.loxodromeProfile 1 2 0 (1 / 2)) (Icc 0 (1 / 2)) := by
  obtain ⟨hu0, hu1, hL, hhalf, -⟩ := euclidean_one_two_props
  obtain ⟨hlox, hres, -, huniq⟩ :=
    euclideanGeodesicSurface.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le
      (v₀ := 0) (v₁ := 1 / 2) hu0 hu1 (by norm_num) (by norm_num) (by linarith)
  refine ⟨hL ▸ hhalf, hlox, ?_, huniq⟩
  rw [hres, hL, sub_zero, show Real.log 2 / (1 / 2) = 2 * Real.log 2 by ring]

/-- **Euclidean critical-slope boundary benchmark ($A = (1, 0)$, $E = (2, \log 2)$).** At the
critical amplitude $\Delta v = \log 2 = L$ ($k = 1$), the smooth spiral `loxodromeProfile` remains
the unique global minimizer in $\mathcal{C}_{0,1}^m$, achieving resistance $\frac{\log 2}{2}$. -/
theorem euclidean_globalMin_benchmark_critical_log_two :
    euclideanGeodesicSurface.resistance
        (euclideanGeodesicSurface.loxodromeProfile 1 2 0 (Real.log 2)) 0 (Real.log 2) =
      Real.log 2 / 2 ∧
      ∀ u ∈ euclideanGeodesicSurface.AdmissibleMonotone 1 2 0 (Real.log 2),
        euclideanGeodesicSurface.resistance u 0 (Real.log 2) = Real.log 2 / 2 ↔
          EqOn u (euclideanGeodesicSurface.loxodromeProfile 1 2 0 (Real.log 2))
            (Icc 0 (Real.log 2)) := by
  obtain ⟨hu0, hu1, hL, hhalf, -⟩ := euclidean_one_two_props
  have hlog_pos : 0 < Real.log 2 := by linarith
  obtain ⟨-, hres, -, huniq⟩ :=
    euclideanGeodesicSurface.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le
      (v₀ := 0) (v₁ := Real.log 2) hu0 hu1 (by norm_num) hlog_pos (by linarith)
  have hval : euclideanGeodesicSurface.resistance
      (euclideanGeodesicSurface.loxodromeProfile 1 2 0 (Real.log 2)) 0 (Real.log 2) =
      Real.log 2 / 2 := by rw [hres, hL, sub_zero, div_self hlog_pos.ne']; ring
  exact ⟨hval, fun u hmem ↦ hval ▸ huniq u hmem⟩

/-- **Spherical benchmarks across both amplitude regimes ($u_0 = 0$, $u_1 = \pi / 6$).** On
`sphereGeodesicSurface`, $L = \Phi_0(\pi / 6) = \log \sqrt{3} \in (1 / 3, 1)$, yielding a unique
smooth spherical-loxodrome global minimizer on $[0, 1 / 3]$ and a truncated spherical-loxodrome
global minimizer of value $1 - \frac{1}{2}\log\sqrt{3}$ on $[0, 1]$. -/
theorem sphere_globalMin_benchmarks :
    sphereGeodesicSurface.radialDistance 0 (Real.pi / 6) = Real.log √3 ∧
      (∀ u ∈ sphereGeodesicSurface.AdmissibleMonotone 0 (Real.pi / 6) 0 (1 / 3),
        sphereGeodesicSurface.resistance
            (sphereGeodesicSurface.loxodromeProfile 0 (Real.pi / 6) 0 (1 / 3)) 0 (1 / 3) ≤
          sphereGeodesicSurface.resistance u 0 (1 / 3)) ∧
      (∀ u ∈ sphereGeodesicSurface.AdmissibleMonotone 0 (Real.pi / 6) 0 (1 / 3),
        sphereGeodesicSurface.resistance u 0 (1 / 3) =
          sphereGeodesicSurface.resistance
            (sphereGeodesicSurface.loxodromeProfile 0 (Real.pi / 6) 0 (1 / 3)) 0 (1 / 3) ↔
          EqOn u (sphereGeodesicSurface.loxodromeProfile 0 (Real.pi / 6) 0 (1 / 3))
            (Icc 0 (1 / 3))) ∧
      sInf ((fun u ↦ sphereGeodesicSurface.resistance u 0 1) ''
          sphereGeodesicSurface.AdmissibleMonotone 0 (Real.pi / 6) 0 1) =
        1 - Real.log √3 / 2 := by
  have hu0_Ioo : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hu1_Ioo : Real.pi / 6 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hu0 : (0 : ℝ) ∈ sphereGeodesicSurface.radialDomain :=
    sphereGeodesicSurface_radialDomain ▸ hu0_Ioo
  have hu1 : Real.pi / 6 ∈ sphereGeodesicSurface.radialDomain :=
    sphereGeodesicSurface_radialDomain ▸ hu1_Ioo
  have hL : sphereGeodesicSurface.radialDistance 0 (Real.pi / 6) = Real.log √3 := by
    rw [GeodesicSurface.radialDistance_def, radialPotential_sphereGeodesicSurface hu0_Ioo hu1_Ioo,
      show (0 + Real.pi / 2) / 2 = Real.pi / 4 by ring,
      show (Real.pi / 6 + Real.pi / 2) / 2 = Real.pi / 3 by ring,
      Real.tan_pi_div_four, Real.log_one, sub_zero, Real.tan_pi_div_three]
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hlow : 1 / 3 < Real.log √3 := by
    rw [Real.lt_log_iff_exp_lt hs3_pos]
    refine (exp_lt_inv_one_sub (by norm_num) (by norm_num)).trans ?_
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hhigh : Real.log √3 < 1 := by
    rw [Real.log_lt_iff_lt_exp hs3_pos]
    have hsq : (√3 : ℝ) < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  obtain ⟨-, -, hmin, huniq⟩ :=
    sphereGeodesicSurface.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le
      (v₀ := 0) (v₁ := 1 / 3) hu0 hu1 (by positivity) (by norm_num) (by linarith)
  obtain ⟨-, -, -, hsInf⟩ :=
    sphereGeodesicSurface.truncatedLoxodrome_isGlobalMin_of_lt_amplitude
      (v₀ := 0) (v₁ := 1) hu0 hu1 (by positivity) zero_lt_one (by linarith)
  rw [hL, sub_zero] at hsInf; exact ⟨hL, hmin, huniq, hsInf⟩

/-- **Hyperbolic benchmarks across both amplitude regimes ($u_0 = \log 4$, $u_1 = \log 9$).** On
`hyperbolicGeodesicSurface`, $L = \Phi_{\log 4}(\log 9) = \log(4 / 3) \in (1 / 4, 1)$, yielding a
unique smooth hyperbolic-loxodrome global minimizer on $[0, 1 / 4]$ and a truncated
hyperbolic-loxodrome global minimizer of value $1 - \frac{1}{2}\log(4 / 3)$ on $[0, 1]$. -/
theorem hyperbolic_globalMin_benchmarks :
    hyperbolicGeodesicSurface.radialDistance (Real.log 4) (Real.log 9) = Real.log (4 / 3) ∧
      (∀ u ∈ hyperbolicGeodesicSurface.AdmissibleMonotone (Real.log 4) (Real.log 9) 0 (1 / 4),
        hyperbolicGeodesicSurface.resistance
            (hyperbolicGeodesicSurface.loxodromeProfile (Real.log 4) (Real.log 9) 0 (1 / 4))
            0 (1 / 4) ≤
          hyperbolicGeodesicSurface.resistance u 0 (1 / 4)) ∧
      (∀ u ∈ hyperbolicGeodesicSurface.AdmissibleMonotone (Real.log 4) (Real.log 9) 0 (1 / 4),
        hyperbolicGeodesicSurface.resistance u 0 (1 / 4) =
          hyperbolicGeodesicSurface.resistance
            (hyperbolicGeodesicSurface.loxodromeProfile (Real.log 4) (Real.log 9) 0 (1 / 4))
            0 (1 / 4) ↔
          EqOn u (hyperbolicGeodesicSurface.loxodromeProfile (Real.log 4) (Real.log 9) 0 (1 / 4))
            (Icc 0 (1 / 4))) ∧
      sInf ((fun u ↦ hyperbolicGeodesicSurface.resistance u 0 1) ''
          hyperbolicGeodesicSurface.AdmissibleMonotone (Real.log 4) (Real.log 9) 0 1) =
        1 - Real.log (4 / 3) / 2 := by
  have hu0_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hu1_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hu0 : Real.log 4 ∈ hyperbolicGeodesicSurface.radialDomain :=
    hyperbolicGeodesicSurface_radialDomain ▸ hu0_pos
  have hu1 : Real.log 9 ∈ hyperbolicGeodesicSurface.radialDomain :=
    hyperbolicGeodesicSurface_radialDomain ▸ hu1_pos
  have hu_lt : Real.log 4 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have htanh_log :
      ∀ x : ℝ, 0 < x → Real.tanh (Real.log (x ^ 2) / 2) = (x ^ 2 - 1) / (x ^ 2 + 1) :=
    fun x hx ↦ by
      rw [Real.log_pow, show ((2 : ℕ) : ℝ) * Real.log x / 2 = Real.log x by ring,
        Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log hx]
      field_simp [hx.ne']
  have hL : hyperbolicGeodesicSurface.radialDistance (Real.log 4) (Real.log 9) =
      Real.log (4 / 3) := by
    rw [GeodesicSurface.radialDistance_def,
      radialPotential_hyperbolicGeodesicSurface hu0_pos hu1_pos,
      show (4 : ℝ) = 2 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
      htanh_log 2 zero_lt_two, htanh_log 3 (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hlow : 1 / 4 < Real.log (4 / 3) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    ((exp_lt_inv_one_sub (by norm_num) (by norm_num)).trans_eq (by norm_num))
  have hhigh : Real.log (4 / 3) < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  obtain ⟨-, -, hmin, huniq⟩ :=
    hyperbolicGeodesicSurface.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le
      (v₀ := 0) (v₁ := 1 / 4) hu0 hu1 hu_lt (by norm_num) (by linarith)
  obtain ⟨-, -, -, hsInf⟩ :=
    hyperbolicGeodesicSurface.truncatedLoxodrome_isGlobalMin_of_lt_amplitude
      (v₀ := 0) (v₁ := 1) hu0 hu1 hu_lt zero_lt_one (by linarith)
  rw [hL, sub_zero] at hsInf; exact ⟨hL, hmin, huniq, hsInf⟩

end ConcreteBenchmarks

end Papers.arxiv_2605_27029
