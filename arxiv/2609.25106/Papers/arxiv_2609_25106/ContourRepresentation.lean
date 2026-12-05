module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, Kalyan Barman, Soumon
   Roy, Ritam Sinha, "An Integral Representation of the Generalized Fibonacci Numbers",
   arXiv:2609.25106, https://arxiv.org/abs/2609.25106, DOI:
   https://doi.org/10.1080/00150517.2025.2540644. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25106.CharacteristicPolynomial
public import Papers.arxiv_2609_25106.GeneralizedFibonacci
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Contour Integral Representation and Binet Formula for $k$-Generalized Fibonacci Numbers

This module establishes the contour-integral representation of the $k$-generalized Fibonacci
numbers:
$$F_n^{(k)} = \frac{1}{2\pi i} \oint_{|z| = \phi^+} \frac{z^n}{z^k - z^{k-1} - \cdots - z - 1}\,dz
  = \frac{1}{2\pi i} \oint_{|z| = \phi^+} \frac{z^n (z - 1)}{z^{k+1} - 2 z^k + 1}\,dz$$
for any radius $\phi^+ > \phi_k = \mathrm{dominantRoot}\ k$, proves independence of the choice of
radius $\phi^+ > \phi_k$, and establishes the initial conditions, defining recurrence, Binet-type
formula, and two-term recurrence via contour integration.

## Main declarations

- `Papers.arxiv_2609_25106.generalizedFibIntegral`,
  `Papers.arxiv_2609_25106.generalizedFibIntegral_eq_simplified`,
  `Papers.arxiv_2609_25106.generalizedFibIntegral_congr_radius`: the contour integral
  representation, its simplified rational form, and radius invariance for
  $R > \mathrm{dominantRoot}\ k$.
- `Papers.arxiv_2609_25106.generalizedFibIntegral_eq_zero_of_le`: vanishing for
  $0 \le n \le k - 2$ via the $M$–$L$ inequality as $t \to \infty$.
- `Papers.arxiv_2609_25106.generalizedFibIntegral_pred_eq_one`: unit evaluation at $n = k - 1$
  via comparison with $\frac{1}{2\pi i} \oint_{|z|=t} z^{-1}\,dz = 1$ and the $M$–$L$ inequality.
- `Papers.arxiv_2609_25106.generalizedFibIntegral_rec`: order-$k$ recurrence for $n \ge k$ via
  Cauchy's theorem.
- `Papers.arxiv_2609_25106.generalizedFibIntegral_eq_generalizedFib`: equality between the
  contour integral and `(generalizedFib k n : ℂ)` for all $n \ge 0$.
- `Papers.arxiv_2609_25106.generalizedFib_eq_binet_sum`,
  `Papers.arxiv_2609_25106.fib_eq_binet_of_roots`: the $k$-generalized Binet-type formula proved
  via Cauchy's residue theorem, together with its $k = 2$ classical specialization.
- `Papers.arxiv_2609_25106.generalizedFibIntegral_two_term`,
  `Papers.arxiv_2609_25106.generalizedFib_add_eq_two_mul`: the two-term recurrence
  $F_n^{(k)} = 2 F_{n-1}^{(k)} - F_{n-k-1}^{(k)}$ for $n \ge k + 1$ via Cauchy's theorem.

## Source correspondence

- `Chakraborty.tex` (`arXiv:2609.25106v1`), Section 2:
  - Equation (2.1) (`\label{7o1}`, lines 126–130):
    `Papers.arxiv_2609_25106.generalizedFibIntegral`,
    `Papers.arxiv_2609_25106.generalizedFibIntegral_congr_radius`.
  - Equation (2.2) (`\label{7o2}`, lines 131–134):
    `Papers.arxiv_2609_25106.generalizedFibIntegral_eq_simplified`.
  - Theorem 2.2 (lines 135–154): `Papers.arxiv_2609_25106.generalizedFibIntegral_eq_zero_of_le`.
  - Theorem 2.3 (lines 155–175): `Papers.arxiv_2609_25106.generalizedFibIntegral_pred_eq_one`.
  - Theorem 2.4 (lines 176–198): `Papers.arxiv_2609_25106.generalizedFibIntegral_rec`,
    `Papers.arxiv_2609_25106.generalizedFibIntegral_eq_generalizedFib`.
  - Theorem 2.5 & $k = 2$ specialization (lines 200–219):
    `Papers.arxiv_2609_25106.generalizedFib_eq_binet_sum`,
    `Papers.arxiv_2609_25106.fib_eq_binet_of_roots`.
  - Theorem 2.6 (lines 220–242): `Papers.arxiv_2609_25106.generalizedFibIntegral_two_term`,
    `Papers.arxiv_2609_25106.generalizedFib_add_eq_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Polynomial Topology
open scoped BigOperators Real

namespace Papers.arxiv_2609_25106

/-- The contour-integral representation of the $n$-th $k$-generalized Fibonacci number over the
circle $|z| = R$:
$$\frac{1}{2\pi i} \oint_{|z| = R} \frac{z^n}{f_k(z)}\,dz.$$ -/
noncomputable def generalizedFibIntegral (k n : ℕ) (R : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), z ^ n / (charPoly k).eval z

/-- Definitional unfolding of `generalizedFibIntegral`. -/
theorem generalizedFibIntegral_def (k n : ℕ) (R : ℝ) :
    generalizedFibIntegral k n R =
      (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), z ^ n / (charPoly k).eval z :=
  rfl

/-- Nonvanishing of `charPoly k` outside the open disk of radius `dominantRoot k`: if `k ≥ 2` and
`dominantRoot k < ‖z‖`, then `(charPoly k).eval z ≠ 0`. -/
theorem eval_charPoly_ne_zero_of_dominantRoot_lt {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : dominantRoot k < ‖z‖) : (charPoly k).eval z ≠ 0 := by
  intro hev
  have hlt := norm_lt_dominantRoot_of_isRoot hk hev hz
  exact lt_irrefl ‖z‖ hlt

/-- For any `k ≥ 2` and `R > dominantRoot k`, `generalizedFibIntegral k n R` equals the simplified
rational contour integral
$$\frac{1}{2\pi i} \oint_{|z| = R} \frac{z^n (z - 1)}{z^{k+1} - 2 z^k + 1}\,dz.$$ -/
theorem generalizedFibIntegral_eq_simplified {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {R : ℝ}
    (hR : dominantRoot k < R) :
    generalizedFibIntegral k n R =
      (2 * Real.pi * I)⁻¹ *
        ∮ z in C(0, R), z ^ n * (z - 1) / (z ^ (k + 1) - 2 * z ^ k + 1) := by
  rw [generalizedFibIntegral_def]
  congr 1
  have hR_pos : 0 < R := (zero_lt_one.trans (one_lt_dominantRoot hk)).trans hR
  refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
  have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hzn
    linarith [one_lt_dominantRoot hk]
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [← sub_one_mul_eval_charPoly k z]
  have hev : (charPoly k).eval z ≠ 0 :=
    eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzn ▸ hR)
  field_simp

/-- Independence of radius: for `k ≥ 2` and any two radii `R₁, R₂ > dominantRoot k`,
`generalizedFibIntegral k n R₁ = generalizedFibIntegral k n R₂`. -/
theorem generalizedFibIntegral_congr_radius {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {R₁ R₂ : ℝ}
    (hR₁ : dominantRoot k < R₁) (hR₂ : dominantRoot k < R₂) :
    generalizedFibIntegral k n R₁ = generalizedFibIntegral k n R₂ := by
  have haux : ∀ {r R : ℝ}, dominantRoot k < r → r ≤ R →
      generalizedFibIntegral k n r = generalizedFibIntegral k n R := by
    intro r R hr hle
    have hr_pos : 0 < r := (zero_lt_one.trans (one_lt_dominantRoot hk)).trans hr
    rw [generalizedFibIntegral_def, generalizedFibIntegral_def]
    congr 1
    symm
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hr_pos hle Set.countable_empty ?_ ?_
    · refine ContinuousOn.div (continuous_pow n).continuousOn
        (charPoly k).continuous.continuousOn fun z hz ↦ ?_
      have hge : r ≤ ‖z‖ := by
        have hnot : z ∉ ball (0 : ℂ) r := hz.2
        simpa [mem_ball_zero_iff] using hnot
      exact eval_charPoly_ne_zero_of_dominantRoot_lt hk (lt_of_lt_of_le hr hge)
    · intro z hz
      have hgt : r < ‖z‖ := by
        have hnot : z ∉ closedBall (0 : ℂ) r := hz.1.2
        simpa [mem_closedBall_zero_iff] using hnot
      exact ((differentiableAt_id.pow n).div ((charPoly k).differentiableAt)
        (eval_charPoly_ne_zero_of_dominantRoot_lt hk (hr.trans hgt)))
  rcases le_total R₁ R₂ with hle | hle
  · exact haux hR₁ hle
  · exact (haux hR₂ hle).symm

/-- Lower reverse-triangle bound on `(charPoly k).eval z` for `‖z‖ = t`:
`t ^ k - ∑ j ∈ Finset.range k, t ^ j ≤ ‖(charPoly k).eval z‖`. -/
private lemma lower_bound_norm_eval_charPoly {k : ℕ} {t : ℝ} {z : ℂ} (hz : ‖z‖ = t) :
    t ^ k - (∑ j ∈ Finset.range k, t ^ j) ≤ ‖(charPoly k).eval z‖ := by
  rw [eval_charPoly]
  have h1 : ‖z ^ k‖ - ‖∑ j ∈ Finset.range k, z ^ j‖ ≤ ‖z ^ k - ∑ j ∈ Finset.range k, z ^ j‖ :=
    norm_sub_norm_le _ _
  have h2 : ‖∑ j ∈ Finset.range k, z ^ j‖ ≤ ∑ j ∈ Finset.range k, t ^ j := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_pow, hz]
  rw [norm_pow, hz] at h1
  linarith

private lemma geom_denom_pos {k : ℕ} {t : ℝ} (ht : 2 < t) :
    0 < t ^ k - ∑ j ∈ Finset.range k, t ^ j := by
  have ht1 : 0 < t - 1 := by linarith
  have hmul : (t - 1) * (t ^ k - ∑ j ∈ Finset.range k, t ^ j) = t ^ k * (t - 2) + 1 := by
    have hgeom : (t - 1) * ∑ j ∈ Finset.range k, t ^ j = t ^ k - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [mul_sub, hgeom]
    ring
  have hpos_rhs : 0 < t ^ k * (t - 2) + 1 := by
    have hpow : 0 < t ^ k := pow_pos (by linarith) k
    nlinarith
  nlinarith

private lemma half_pow_le_geom_denom {k : ℕ} {t : ℝ} (ht : 3 ≤ t) :
    t ^ k / 2 ≤ t ^ k - ∑ j ∈ Finset.range k, t ^ j := by
  have ht1 : 0 < t - 1 := by linarith
  have hmul : (t - 1) * (t ^ k - ∑ j ∈ Finset.range k, t ^ j) = t ^ k * (t - 2) + 1 := by
    have hgeom : (t - 1) * ∑ j ∈ Finset.range k, t ^ j = t ^ k - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [mul_sub, hgeom]
    ring
  have hpow : 0 < t ^ k := pow_pos (by linarith) k
  have hcmp : (t - 1) * (t ^ k / 2) ≤ (t - 1) * (t ^ k - ∑ j ∈ Finset.range k, t ^ j) := by
    rw [hmul]
    nlinarith
  exact le_of_mul_le_mul_left hcmp ht1

/-- For `k ≥ 2`, `0 ≤ n ≤ k - 2`, and `R > dominantRoot k`, `generalizedFibIntegral k n R = 0`. -/
theorem generalizedFibIntegral_eq_zero_of_le {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ k - 2)
    {R : ℝ} (hR : dominantRoot k < R) :
    generalizedFibIntegral k n R = 0 := by
  rw [← norm_le_zero_iff]
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.div_atTop h1
  refine ge_of_tendsto' hlim fun m ↦ ?_
  let t : ℝ := (m : ℝ) + 3
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht3 : 3 ≤ t := by dsimp [t]; linarith
  have ht_dom : dominantRoot k < t := (dominantRoot_lt_two (by omega)).trans_le (by linarith)
  rw [generalizedFibIntegral_congr_radius hk n hR ht_dom, generalizedFibIntegral_def]
  have hpi : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  rw [norm_mul, hpi]
  have hML : ‖∮ z in C(0, t), z ^ n / (charPoly k).eval z‖ ≤
      2 * Real.pi * t * (t ^ n / (t ^ k - ∑ j ∈ Finset.range k, t ^ j)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (by linarith) fun z hz ↦ ?_
    have hzt : ‖z‖ = t := by simpa [mem_sphere_iff_norm] using hz
    rw [norm_div, norm_pow, hzt]
    exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) n)
      (geom_denom_pos (by linarith)) (lower_bound_norm_eval_charPoly hzt)
  have hprod : (2 * Real.pi)⁻¹ * ‖∮ z in C(0, t), z ^ n / (charPoly k).eval z‖ ≤
      t ^ (n + 1) / (t ^ k - ∑ j ∈ Finset.range k, t ^ j) := by
    have hpos : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
    calc
      (2 * Real.pi)⁻¹ * ‖∮ z in C(0, t), z ^ n / (charPoly k).eval z‖
          ≤ (2 * Real.pi)⁻¹ *
              (2 * Real.pi * t * (t ^ n / (t ^ k - ∑ j ∈ Finset.range k, t ^ j))) :=
            mul_le_mul_of_nonneg_left hML hpos
      _ = t ^ (n + 1) / (t ^ k - ∑ j ∈ Finset.range k, t ^ j) := by
            have h2pi : (2 * Real.pi) ≠ 0 := by positivity
            rw [pow_succ']
            field_simp
  refine hprod.trans ?_
  have hhalf := half_pow_le_geom_denom (k := k) ht3
  have ht_pos : 0 < t := by linarith
  have hstep1 : t ^ (n + 1) / (t ^ k - ∑ j ∈ Finset.range k, t ^ j) ≤
      t ^ (n + 1) / (t ^ k / 2) :=
    div_le_div_of_nonneg_left (pow_nonneg ht_pos.le _) (by positivity) hhalf
  refine hstep1.trans ?_
  have hn_le : n + 2 ≤ k := by omega
  have hpow_le : t ^ (n + 1) * t ≤ t ^ k := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) hn_le
  rw [div_le_div_iff₀ (by positivity) ht_pos]
  dsimp [t] at *
  nlinarith

/-- For `k ≥ 2` and `R > dominantRoot k`, `generalizedFibIntegral k (k - 1) R = 1`. -/
theorem generalizedFibIntegral_pred_eq_one {k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    (hR : dominantRoot k < R) :
    generalizedFibIntegral k (k - 1) R = 1 := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have hlim : Tendsto (fun m : ℕ ↦ (4 : ℝ) / ((m : ℝ) + 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.div_atTop h1
  refine ge_of_tendsto' hlim fun m ↦ ?_
  let t : ℝ := (m : ℝ) + 3
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht3 : 3 ≤ t := by dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  have ht_dom : dominantRoot k < t := (dominantRoot_lt_two (by omega)).trans_le (by linarith)
  rw [generalizedFibIntegral_congr_radius hk (k - 1) hR ht_dom, generalizedFibIntegral_def]
  have hone : (1 : ℂ) = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, t), z⁻¹ := by
    have hc : (∮ z in C(0, t), (z - 0)⁻¹) = 2 * Real.pi * I :=
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self ht_pos)
    simp only [sub_zero] at hc
    rw [hc, inv_mul_cancel₀]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero
  have hint1 : CircleIntegrable (fun z : ℂ ↦ z ^ (k - 1) / (charPoly k).eval z) 0 t := by
    refine ContinuousOn.circleIntegrable ht_pos.le ?_
    refine ContinuousOn.div (continuous_pow (k - 1)).continuousOn
      (charPoly k).continuous.continuousOn fun z hz ↦ ?_
    have hzt : ‖z‖ = t := by simpa [mem_sphere_iff_norm] using hz
    exact eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzt ▸ ht_dom)
  have hint2 : CircleIntegrable (fun z : ℂ ↦ z⁻¹) 0 t := by
    refine ContinuousOn.circleIntegrable ht_pos.le ?_
    refine continuousOn_id.inv₀ fun z hz ↦ ?_
    have hzt : ‖z‖ = t := by simpa [mem_sphere_iff_norm] using hz
    intro h0
    have hz0 : z = 0 := h0
    rw [hz0, norm_zero] at hzt
    linarith
  have hdiff_eq :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, t), z ^ (k - 1) / (charPoly k).eval z) - 1 =
        (2 * Real.pi * I)⁻¹ *
          ∮ z in C(0, t), (z ^ (k - 1) / (charPoly k).eval z - z⁻¹) := by
    conv_lhs => rw [hone]
    rw [← mul_sub, ← circleIntegral.integral_sub hint1 hint2]
  rw [hdiff_eq, norm_mul]
  have hpi : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  rw [hpi]
  have hsum_ub : ∑ j ∈ Finset.range k, t ^ j ≤ 2 * t ^ (k - 1) := by
    have ht1 : 0 < t - 1 := by linarith
    have hgeom : (t - 1) * ∑ j ∈ Finset.range k, t ^ j = t ^ k - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hpow : t ^ k = t * t ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hcmp : (t - 1) * ∑ j ∈ Finset.range k, t ^ j ≤ (t - 1) * (2 * t ^ (k - 1)) := by
      rw [hgeom, hpow]
      have hpos_pow : 0 < t ^ (k - 1) := pow_pos ht_pos (k - 1)
      nlinarith
    exact le_of_mul_le_mul_left hcmp ht1
  have hML : ‖∮ z in C(0, t), (z ^ (k - 1) / (charPoly k).eval z - z⁻¹)‖ ≤
      2 * Real.pi * t *
        ((∑ j ∈ Finset.range k, t ^ j) / (t * (t ^ k - ∑ j ∈ Finset.range k, t ^ j))) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const ht_pos.le fun z hz ↦ ?_
    have hzt : ‖z‖ = t := by simpa [mem_sphere_iff_norm] using hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hzt
      linarith
    have hev : (charPoly k).eval z ≠ 0 :=
      eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzt ▸ ht_dom)
    have halg : z ^ (k - 1) / (charPoly k).eval z - z⁻¹ =
        (∑ j ∈ Finset.range k, z ^ j) / (z * (charPoly k).eval z) := by
      have hzk : z * z ^ (k - 1) = z ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hf_def : z ^ k - (charPoly k).eval z = ∑ j ∈ Finset.range k, z ^ j := by
        rw [eval_charPoly]
        ring
      rw [inv_eq_one_div, div_sub_div _ _ hev hz0, div_eq_div_iff (mul_ne_zero hev hz0)
        (mul_ne_zero hz0 hev)]
      linear_combination (z * (charPoly k).eval z) * (hf_def + hzk)
    rw [halg, norm_div, norm_mul, hzt]
    have hnum : ‖∑ j ∈ Finset.range k, z ^ j‖ ≤ ∑ j ∈ Finset.range k, t ^ j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_pow, hzt])
    have hden : t * (t ^ k - ∑ j ∈ Finset.range k, t ^ j) ≤ t * ‖(charPoly k).eval z‖ :=
      mul_le_mul_of_nonneg_left (lower_bound_norm_eval_charPoly hzt) ht_pos.le
    exact div_le_div₀ (Finset.sum_nonneg fun j _ ↦ pow_nonneg ht_pos.le j) hnum
      (mul_pos ht_pos (geom_denom_pos (by linarith))) hden
  have hprod :
      (2 * Real.pi)⁻¹ * ‖∮ z in C(0, t), (z ^ (k - 1) / (charPoly k).eval z - z⁻¹)‖ ≤
        (∑ j ∈ Finset.range k, t ^ j) / (t ^ k - ∑ j ∈ Finset.range k, t ^ j) := by
    calc
      (2 * Real.pi)⁻¹ * ‖∮ z in C(0, t), (z ^ (k - 1) / (charPoly k).eval z - z⁻¹)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * t *
              ((∑ j ∈ Finset.range k, t ^ j) / (t * (t ^ k - ∑ j ∈ Finset.range k, t ^ j)))) :=
            mul_le_mul_of_nonneg_left hML (inv_nonneg.mpr (by positivity))
      _ = (∑ j ∈ Finset.range k, t ^ j) / (t ^ k - ∑ j ∈ Finset.range k, t ^ j) := by
            have h2pi : (2 * Real.pi) ≠ 0 := by positivity
            field_simp
  refine hprod.trans ?_
  have hhalf := half_pow_le_geom_denom (k := k) ht3
  have hstep :
      (∑ j ∈ Finset.range k, t ^ j) / (t ^ k - ∑ j ∈ Finset.range k, t ^ j) ≤
        (2 * t ^ (k - 1)) / (t ^ k / 2) :=
    div_le_div₀ (by positivity) hsum_ub (by positivity) hhalf
  refine hstep.trans ?_
  have hpow : t ^ k = t * t ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpos_pow : 0 < t ^ (k - 1) := pow_pos ht_pos (k - 1)
  have hdiv_eq : (2 * t ^ (k - 1)) / (t * t ^ (k - 1) / 2) = 4 / t := by field_simp; ring
  rw [hpow, hdiv_eq]

/-- For `k ≥ 2`, `n ≥ k`, and `R > dominantRoot k`, `generalizedFibIntegral` satisfies the
order-`k` recurrence
$$F_n^{(k)} = \sum_{j=1}^k F_{n-j}^{(k)}.$$ -/
theorem generalizedFibIntegral_rec {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {R : ℝ}
    (hR : dominantRoot k < R) :
    generalizedFibIntegral k n R = ∑ j ∈ Finset.Icc 1 k, generalizedFibIntegral k (n - j) R := by
  have hR_pos : 0 < R := (zero_lt_one.trans (one_lt_dominantRoot hk)).trans hR
  have hint : ∀ m : ℕ, CircleIntegrable (fun z : ℂ ↦ z ^ m / (charPoly k).eval z) 0 R := by
    intro m
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    refine ContinuousOn.div (continuous_pow m).continuousOn
      (charPoly k).continuous.continuousOn fun z hz ↦ ?_
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    exact eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzn ▸ hR)
  have hsum_int :
      ∑ j ∈ Finset.Icc 1 k, generalizedFibIntegral k (n - j) R =
        (2 * Real.pi * I)⁻¹ *
          ∮ z in C(0, R), ∑ j ∈ Finset.Icc 1 k, z ^ (n - j) / (charPoly k).eval z := by
    simp only [generalizedFibIntegral_def, ← Finset.mul_sum]
    congr 1
    rw [← circleIntegral.integral_fun_sum (f := fun j z ↦ z ^ (n - j) / (charPoly k).eval z)
      (fun j _ ↦ hint (n - j))]
  suffices hdiff :
      generalizedFibIntegral k n R -
          ∑ j ∈ Finset.Icc 1 k, generalizedFibIntegral k (n - j) R = 0 by
    exact sub_eq_zero.mp hdiff
  rw [hsum_int, generalizedFibIntegral_def, ← mul_sub]
  have hint_sum :
      CircleIntegrable
        (fun z : ℂ ↦ ∑ j ∈ Finset.Icc 1 k, z ^ (n - j) / (charPoly k).eval z) 0 R :=
    CircleIntegrable.fun_sum (Finset.Icc 1 k)
      (f := fun j z ↦ z ^ (n - j) / (charPoly k).eval z) fun j _ ↦ hint (n - j)
  rw [← circleIntegral.integral_sub (hint n) hint_sum]
  have hcongr :
      (∮ z in C(0, R), (z ^ n / (charPoly k).eval z -
          ∑ j ∈ Finset.Icc 1 k, z ^ (n - j) / (charPoly k).eval z)) =
        ∮ z in C(0, R), z ^ (n - k) := by
    refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    have hev : (charPoly k).eval z ≠ 0 := eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzn ▸ hR)
    rw [← Finset.sum_div, ← sub_div, div_eq_iff hev]
    rw [eval_charPoly, mul_sub, ← pow_add, Nat.sub_add_cancel hn]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      omega
    · intro b hb
      have hb' := Finset.mem_range.mp hb
      exact ⟨k - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      rw [← pow_add]
      congr 1
      omega
  have hcauchy : (∮ z in C(0, R), z ^ (n - k)) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hR_pos.le ?_
    exact (differentiable_pow (n - k)).diffContOnCl
  rw [hcongr, hcauchy, mul_zero]

/-- For all `k ≥ 2`, `n : ℕ`, and `R > dominantRoot k`, `generalizedFibIntegral k n R` evaluates to
the $k$-generalized Fibonacci number `(generalizedFib k n : ℂ)`. -/
theorem generalizedFibIntegral_eq_generalizedFib {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {R : ℝ}
    (hR : dominantRoot k < R) :
    generalizedFibIntegral k n R = (generalizedFib k n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < k - 1
    · rw [generalizedFibIntegral_eq_zero_of_le hk (by omega) hR,
        generalizedFib_of_lt hk hlt, Nat.cast_zero]
    · by_cases heq : n = k - 1
      · subst heq
        rw [generalizedFibIntegral_pred_eq_one hk hR, generalizedFib_pred hk, Nat.cast_one]
      · have hge : k ≤ n := by omega
        rw [generalizedFibIntegral_rec hk hge hR, generalizedFib_rec hk hge, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact ih (n - j) (by omega)

/-- Binet-type formula for $k$-generalized Fibonacci numbers: for `k ≥ 2`, `n : ℕ`, and any
injective enumeration `α : Fin k → ℂ` of the roots of $z^k - z^{k-1} - \cdots - z - 1 = 0$,
$$F_n^{(k)} = \sum_{j \in \mathrm{Fin}\ k}
  \frac{\alpha_j^n}{\prod_{i \ne j} (\alpha_j - \alpha_i)}.$$ -/
theorem generalizedFib_eq_binet_sum {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (α : Fin k → ℂ)
    (hinj : Function.Injective α) (hroot : ∀ j : Fin k, (charPoly k).IsRoot (α j)) :
    (generalizedFib k n : ℂ) =
      ∑ j : Fin k, α j ^ n / ∏ i ∈ Finset.univ.erase j, (α j - α i) := by
  classical
  let R : ℝ := dominantRoot k + 1
  have hR : dominantRoot k < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := (zero_lt_one.trans (one_lt_dominantRoot hk)).trans hR
  rw [← generalizedFibIntegral_eq_generalizedFib hk n hR, generalizedFibIntegral_def]
  set f : ℂ → ℂ := fun z ↦ z ^ n / (charPoly k).eval z
  set S : Finset ℂ := Finset.univ.image α
  have hS_eq : S = (charPoly k).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((mem_roots (charPoly_ne_zero (by omega))).mpr (hroot j))
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Multiset.toFinset_card_of_nodup (nodup_roots_charPoly hk), card_roots_charPoly (by omega)]
  have hf_mero : MeromorphicOn f (closedBall 0 R) := by
    have hnum : MeromorphicOn (fun z : ℂ ↦ z ^ n) (closedBall 0 R) :=
      fun z _ ↦ (analyticAt_id.pow n).meromorphicAt
    have hden : MeromorphicOn (fun z : ℂ ↦ (charPoly k).eval z) (closedBall 0 R) :=
      fun z _ ↦ ((AnalyticOnNhd.eval_polynomial (charPoly k)) z (Set.mem_univ _)).meromorphicAt
    exact hnum.div hden
  have hS_ball : (S : Set ℂ) ⊆ ball 0 R := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, _, rfl⟩
    rw [mem_ball_zero_iff]
    exact norm_lt_dominantRoot_of_isRoot hk (hroot j) hR
  have hsupp : ∀ z ∈ closedBall 0 R, meromorphicOrderAt f z < 0 → z ∈ S := by
    intro z _ hneg
    by_contra hzS
    have hnot_root : (charPoly k).eval z ≠ 0 := by
      intro hev
      have hm : z ∈ (charPoly k).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots (charPoly_ne_zero (by omega))).mpr hev)
      exact hzS (hS_eq.symm ▸ hm)
    have hAn : AnalyticAt ℂ f z :=
      (analyticAt_id.pow n).div
        ((AnalyticOnNhd.eval_polynomial (charPoly k)) z (Set.mem_univ _)) hnot_root
    exact not_le_of_gt hneg hAn.meromorphicOrderAt_nonneg
  have hres_thm :=
    TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR_pos S
      hf_mero hS_ball hsupp
  rw [hres_thm]
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
  rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ n) (α j) := analyticAt_id.pow n
  have hh_an : AnalyticAt ℂ (fun z : ℂ ↦ (charPoly k).eval z) (α j) :=
    (AnalyticOnNhd.eval_polynomial (charPoly k)) (α j) (Set.mem_univ _)
  have hh0 : (charPoly k).eval (α j) = 0 := (hroot j).eq_zero
  have hderiv_eq : deriv (fun z : ℂ ↦ (charPoly k).eval z) (α j) =
      (charPoly k).derivative.eval (α j) := Polynomial.deriv (charPoly k)
  have hh' : deriv (fun z : ℂ ↦ (charPoly k).eval z) (α j) ≠ 0 := by
    rw [hderiv_eq]
    exact eval_derivative_charPoly_ne_zero hk hh0
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_an hh_an hh0 hh', hderiv_eq,
    eval_derivative_charPoly_eq_prod_of_enum hk α hinj hroot j]

/-- Classical $k = 2$ Binet formula specialization: if $\alpha, \beta \in \mathbb{C}$ are two
distinct zeros of $z^2 - z - 1 = 0$, then
$$F_n = \frac{\beta^n}{\beta - \alpha} + \frac{\alpha^n}{\alpha - \beta}
  = \frac{\beta^n - \alpha^n}{\beta - \alpha}.$$ -/
theorem fib_eq_binet_of_roots (n : ℕ) {α β : ℂ} (hne : α ≠ β)
    (hα : α ^ 2 - α - 1 = 0) (hβ : β ^ 2 - β - 1 = 0) :
    (Nat.fib n : ℂ) = β ^ n / (β - α) + α ^ n / (α - β) ∧
      β ^ n / (β - α) + α ^ n / (α - β) = (β ^ n - α ^ n) / (β - α) := by
  let enum : Fin 2 → ℂ := ![α, β]
  have hinj : Function.Injective enum := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  have hroot : ∀ j : Fin 2, (charPoly 2).IsRoot (enum j) := by
    intro j
    rw [IsRoot.def, charPoly_two]
    fin_cases j
    · simpa [enum] using hα
    · simpa [enum] using hβ
  have hbinet := generalizedFib_eq_binet_sum (by omega : 2 ≤ 2) n enum hinj hroot
  rw [generalizedFib_two_eq_fib] at hbinet
  rw [Fin.sum_univ_two] at hbinet
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton] at hbinet
  simp only [enum, Matrix.cons_val_zero, Matrix.cons_val_one] at hbinet
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨by rw [hbinet, add_comm], ?_⟩
  field_simp
  ring

/-- Two-term contour-integral recurrence: for `k ≥ 2`, `n ≥ k + 1`, and `R > dominantRoot k`,
$$F_n^{(k)} = 2 F_{n-1}^{(k)} - F_{n-k-1}^{(k)}.$$ -/
theorem generalizedFibIntegral_two_term {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) {R : ℝ}
    (hR : dominantRoot k < R) :
    generalizedFibIntegral k n R =
      2 * generalizedFibIntegral k (n - 1) R - generalizedFibIntegral k (n - k - 1) R := by
  have hR_pos : 0 < R := (zero_lt_one.trans (one_lt_dominantRoot hk)).trans hR
  have hint : ∀ m : ℕ, CircleIntegrable (fun z : ℂ ↦ z ^ m / (charPoly k).eval z) 0 R := by
    intro m
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    refine ContinuousOn.div (continuous_pow m).continuousOn
      (charPoly k).continuous.continuousOn fun z hz ↦ ?_
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    exact eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzn ▸ hR)
  suffices hdiff :
      generalizedFibIntegral k n R - 2 * generalizedFibIntegral k (n - 1) R +
          generalizedFibIntegral k (n - k - 1) R = 0 by
    linear_combination hdiff
  simp only [generalizedFibIntegral_def]
  have hlin :
      (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), z ^ n / (charPoly k).eval z) -
          2 * ((2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), z ^ (n - 1) / (charPoly k).eval z)) +
          (2 * Real.pi * I)⁻¹ * (∮ z in C(0, R), z ^ (n - k - 1) / (charPoly k).eval z) =
        (2 * Real.pi * I)⁻¹ *
          ∮ z in C(0, R),
            (z ^ n / (charPoly k).eval z - (2 : ℂ) • (z ^ (n - 1) / (charPoly k).eval z) +
              z ^ (n - k - 1) / (charPoly k).eval z) := by
    have hi2 : CircleIntegrable
        (fun z : ℂ ↦ (2 : ℂ) • (z ^ (n - 1) / (charPoly k).eval z)) 0 R :=
      CircleIntegrable.const_smul (a := (2 : ℂ)) (hint (n - 1))
    have h12 := circleIntegral.integral_sub (hint n) hi2
    have h123 := circleIntegral.integral_add ((hint n).sub hi2) (hint (n - k - 1))
    simp only [Pi.sub_apply] at h12 h123
    rw [h123, h12, circleIntegral.integral_smul]
    simp only [smul_eq_mul]
    ring
  rw [hlin]
  have hcongr :
      (∮ z in C(0, R),
          (z ^ n / (charPoly k).eval z - (2 : ℂ) • (z ^ (n - 1) / (charPoly k).eval z) +
            z ^ (n - k - 1) / (charPoly k).eval z)) =
        ∮ z in C(0, R), z ^ (n - k - 1) * (z - 1) := by
    refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    have hev : (charPoly k).eval z ≠ 0 := eval_charPoly_ne_zero_of_dominantRoot_lt hk (hzn ▸ hR)
    simp only [smul_eq_mul]
    have hcomb :
        z ^ n / (charPoly k).eval z - 2 * (z ^ (n - 1) / (charPoly k).eval z) +
            z ^ (n - k - 1) / (charPoly k).eval z =
          (z ^ n - 2 * z ^ (n - 1) + z ^ (n - k - 1)) / (charPoly k).eval z := by
      ring
    rw [hcomb, div_eq_iff hev]
    have h1 : z ^ n = z ^ (n - k - 1) * z ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : z ^ (n - 1) = z ^ (n - k - 1) * z ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hpoly := sub_one_mul_eval_charPoly k z
    rw [h1, h2]
    linear_combination -z ^ (n - k - 1) * hpoly
  have hcauchy : (∮ z in C(0, R), z ^ (n - k - 1) * (z - 1)) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hR_pos.le ?_
    exact ((differentiable_pow (n - k - 1)).mul (differentiable_id.sub_const 1)).diffContOnCl
  rw [hcongr, hcauchy, mul_zero]

/-- Natural-number two-term identity: for `k ≥ 2` and `n ≥ k + 1`,
`generalizedFib k n + generalizedFib k (n - k - 1) = 2 * generalizedFib k (n - 1)`. -/
theorem generalizedFib_add_eq_two_mul {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    generalizedFib k n + generalizedFib k (n - k - 1) = 2 * generalizedFib k (n - 1) := by
  let R : ℝ := dominantRoot k + 1
  have hR : dominantRoot k < R := by dsimp [R]; linarith
  have h := generalizedFibIntegral_two_term hk hn hR
  simp only [generalizedFibIntegral_eq_generalizedFib hk _ hR] at h
  have h' : ((generalizedFib k n + generalizedFib k (n - k - 1) : ℕ) : ℂ) =
      ((2 * generalizedFib k (n - 1) : ℕ) : ℂ) := by
    push_cast
    linear_combination h
  exact Nat.cast_injective h'

end Papers.arxiv_2609_25106
