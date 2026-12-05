module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Constants, Entropy Function, Spectrum, and Rate Function

Defines the weighted binary entropy `lampEntropy r u`, the cubic growth root `rho r` solving
`z^3 = z + r`, the quadratic growth rate `omega r = (1 + √(1 + 4r)) / 2` solving `z^2 = z + r`,
the critical lamp density `uCrit r = r / (r + rho r)`, the phase-transition threshold
`betaStar r = 1 / (1 + uCrit r)`, the ballistic peak `betaBar r = omega r ^ 2 / (omega r ^ 2 + r)`,
the closed-form directional growth spectrum `spectrum r β`, the large-deviation rate functions
`rateFunction r β` and `rateFunctionENN r β`, and the variational polytope `variationalPolytope β`
and functional `variationalFunctional r`.

## Main declarations

* `Papers.arxiv_2607_21658.lampEntropy`,
  `Papers.arxiv_2607_21658.lampEntropy_nat_eq_qaryEntropy`.
* `Papers.arxiv_2607_21658.rho`, `Papers.arxiv_2607_21658.one_lt_rho`,
  `Papers.arxiv_2607_21658.rho_cube`, `Papers.arxiv_2607_21658.rho_unique`.
* `Papers.arxiv_2607_21658.omega`, `Papers.arxiv_2607_21658.one_lt_omega`,
  `Papers.arxiv_2607_21658.omega_sq`, `Papers.arxiv_2607_21658.rho_lt_omega`,
  `Papers.arxiv_2607_21658.omega_one_eq_goldenRatio`.
* `Papers.arxiv_2607_21658.uCrit`, `Papers.arxiv_2607_21658.uBar`,
  `Papers.arxiv_2607_21658.betaStar`, `Papers.arxiv_2607_21658.betaBar`,
  `Papers.arxiv_2607_21658.half_lt_betaStar`, `Papers.arxiv_2607_21658.betaStar_lt_betaBar`.
* `Papers.arxiv_2607_21658.spectrum`, `Papers.arxiv_2607_21658.rateFunction`,
  `Papers.arxiv_2607_21658.rateFunctionENN`.
* `Papers.arxiv_2607_21658.variationalPolytope`,
  `Papers.arxiv_2607_21658.variationalFunctional`,
  `Papers.arxiv_2607_21658.variationalMax`, `Papers.arxiv_2607_21658.optPoint`.

## Source correspondence

Corresponds to Section 1 (lines 61–86, 103–104) and Section 3 (lines 215–231) of
`arXiv:2607.21658v1`.

## Formalization Notes

None for the definitions in this module.
-/

public section

open Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Weighted Lamp Entropy `h(u)` -/

/-- Weighted binary entropy `h_r(u) = -u log u - (1 - u) log(1 - u) + u log r` for `u ∈ [0, 1]`,
realized via `Real.binEntropy u + u * Real.log r`. -/
noncomputable def lampEntropy (r u : ℝ) : ℝ :=
  Real.binEntropy u + u * Real.log r

/-- Definitional unfolding of `lampEntropy`. -/
theorem lampEntropy_def (r u : ℝ) :
    lampEntropy r u = Real.binEntropy u + u * Real.log r := by rfl

/-- `lampEntropy r` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_lampEntropy (r : ℝ) : Continuous (lampEntropy r) := by
  unfold lampEntropy
  fun_prop

/-- For a natural number `r` and `u ∈ [0, 1]`, `lampEntropy r u` coincides with Mathlib's
`Real.qaryEntropy (r + 1) u`. -/
theorem lampEntropy_nat_eq_qaryEntropy {r : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    lampEntropy (r : ℝ) u = Real.qaryEntropy (r + 1) u := by
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun t ↦ lampEntropy (r : ℝ) t - Real.qaryEntropy (r + 1) t) x = 0 := by
    intro x hx
    have h1 : HasDerivAt (lampEntropy (r : ℝ)) (Real.log (1 - x) - Real.log x + Real.log r) x := by
      have heq : lampEntropy (r : ℝ) = fun t ↦ Real.binEntropy t + t * Real.log r :=
        funext (lampEntropy_def (r : ℝ))
      rw [heq]
      have ha := Real.hasDerivAt_binEntropy hx.1.ne' hx.2.ne
      have hb : HasDerivAt (fun t : ℝ ↦ t * Real.log r) (1 * Real.log r) x :=
        (hasDerivAt_id x).mul_const (Real.log r)
      simpa using ha.fun_add hb
    have h2 : HasDerivAt (Real.qaryEntropy (r + 1))
        (Real.log (((r + 1 : ℕ) : ℝ) - 1) + Real.log (1 - x) - Real.log x) x :=
      Real.hasDerivAt_qaryEntropy hx.1.ne' hx.2.ne
    have hsub := h1.fun_sub h2
    rw [hsub.deriv]
    have hr : (((r + 1 : ℕ) : ℝ) - 1) = (r : ℝ) := by push_cast; ring
    rw [hr]
    ring
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [lampEntropy_def]
  have hcont : ContinuousOn (fun t ↦ lampEntropy (r : ℝ) t - Real.qaryEntropy (r + 1) t)
      (Icc 0 u) :=
    ((continuous_lampEntropy (r : ℝ)).sub Real.qaryEntropy_continuous).continuousOn
  have hdiffOn : DifferentiableOn ℝ (fun t ↦ lampEntropy (r : ℝ) t - Real.qaryEntropy (r + 1) t)
      (Ioo 0 u) := by
    intro x hx
    have hx1 : x < 1 := hx.2.trans_le hu.2
    have h1 : DifferentiableAt ℝ (lampEntropy (r : ℝ)) x := by
      have heq : lampEntropy (r : ℝ) = fun t ↦ Real.binEntropy t + t * Real.log r :=
        funext (lampEntropy_def (r : ℝ))
      rw [heq]
      exact (Real.differentiableAt_binEntropy hx.1.ne' hx1.ne).fun_add
        ((differentiableAt_id).mul_const _)
    exact (h1.fun_sub (Real.differentiableAt_qaryEntropy hx.1.ne' hx1.ne)).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope _ hu0 hcont hdiffOn
  have hzero : deriv (fun t ↦ lampEntropy (r : ℝ) t - Real.qaryEntropy (r + 1) t) c = 0 :=
    hdiff c ⟨hc.1, hc.2.trans_le hu.2⟩
  rw [hzero] at hslope
  have hnum : (lampEntropy (r : ℝ) u - Real.qaryEntropy (r + 1) u) -
      (lampEntropy (r : ℝ) 0 - Real.qaryEntropy (r + 1) 0) = 0 := by
    have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hu0.ne')
    exact this
  have h0 : lampEntropy (r : ℝ) 0 - Real.qaryEntropy (r + 1) 0 = 0 := by
    simp [lampEntropy_def]
  linarith

/-- `lampEntropy r 0 = 0`. -/
@[simp]
theorem lampEntropy_zero (r : ℝ) : lampEntropy r 0 = 0 := by
  simp [lampEntropy_def]

/-- `lampEntropy r 1 = log r`. -/
@[simp]
theorem lampEntropy_one (r : ℝ) : lampEntropy r 1 = Real.log r := by
  simp [lampEntropy_def]

/-- Explicit logarithm formula for `lampEntropy r u`. -/
theorem lampEntropy_eq_neg_mul_log (r u : ℝ) :
    lampEntropy r u = -u * Real.log u - (1 - u) * Real.log (1 - u) + u * Real.log r := by
  rw [lampEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  ring

/-- `lampEntropy r` is strictly positive on `(0, 1)` for `r ≥ 1`. -/
theorem lampEntropy_pos {r u : ℝ} (hr : 1 ≤ r) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < lampEntropy r u := by
  rw [lampEntropy_def]
  have h1 : 0 < Real.binEntropy u := Real.binEntropy_pos hu0 hu1
  have h2 : 0 ≤ u * Real.log r := mul_nonneg hu0.le (Real.log_nonneg hr)
  linarith

/-- `lampEntropy r` is nonnegative on `[0, 1]` for `r ≥ 1`. -/
theorem lampEntropy_nonneg {r u : ℝ} (hr : 1 ≤ r) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ lampEntropy r u := by
  rw [lampEntropy_def]
  exact add_nonneg (Real.binEntropy_nonneg hu0 hu1) (mul_nonneg hu0 (Real.log_nonneg hr))

/-- Derivative of `lampEntropy r` on `ℝ \ {0, 1}`. -/
theorem hasDerivAt_lampEntropy {r u : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    HasDerivAt (lampEntropy r) (Real.log (1 - u) - Real.log u + Real.log r) u := by
  have heq : lampEntropy r = fun x ↦ Real.binEntropy x + x * Real.log r :=
    funext (lampEntropy_def r)
  rw [heq]
  have h1 := Real.hasDerivAt_binEntropy hu0 hu1
  have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.log r) (1 * Real.log r) u :=
    (hasDerivAt_id u).mul_const (Real.log r)
  simpa using h1.fun_add h2

/-- Compact log-ratio form of the derivative of `lampEntropy r` on `(0, 1)` for `r > 0`. -/
theorem hasDerivAt_lampEntropy_log_div {r u : ℝ} (hr : 0 < r) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (lampEntropy r) (Real.log (r * (1 - u) / u)) u := by
  have h := hasDerivAt_lampEntropy (r := r) hu0.ne' hu1.ne
  have heq : Real.log (1 - u) - Real.log u + Real.log r = Real.log (r * (1 - u) / u) := by
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    rw [Real.log_div (mul_pos hr h1u).ne' hu0.ne', Real.log_mul hr.ne' h1u.ne']
    ring
  rwa [heq] at h

/-- Second derivative of `lampEntropy r` on `(0, 1)`: `h''(u) = -1 / (u * (1 - u))`. -/
theorem hasDerivAt_deriv_lampEntropy {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (deriv (lampEntropy r)) (-1 / (u * (1 - u))) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hev : deriv (lampEntropy r) =ᶠ[𝓝 u]
      fun x ↦ Real.log (1 - x) - Real.log x + Real.log r := by
    filter_upwards [eventually_ne_nhds hu0.ne', eventually_ne_nhds hu1.ne] with x hx0 hx1
    exact (hasDerivAt_lampEntropy hx0 hx1).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    simpa [div_eq_mul_inv] using hsub.log h1u.ne'
  have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
  have hd3 : HasDerivAt (fun _ : ℝ ↦ Real.log r) 0 u := hasDerivAt_const u _
  have htot := (hd1.fun_sub hd2).fun_add hd3
  convert htot using 1
  field_simp [hu0.ne', h1u.ne']
  ring

/-- `deriv^[2] (lampEntropy r) u = -1 / (u * (1 - u))` for `u ∈ (0, 1)`. -/
theorem deriv2_lampEntropy {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    deriv^[2] (lampEntropy r) u = -1 / (u * (1 - u)) := by
  simpa [Function.iterate_succ, Function.iterate_zero] using
    (hasDerivAt_deriv_lampEntropy (r := r) hu0 hu1).deriv

/-! ### 2. The Cubic Root `ρ_r` and Quadratic Root `ω_r` -/

private theorem cubic_strictMonoOn : StrictMonoOn (fun z : ℝ ↦ z ^ 3 - z) (Ici 1) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hfac : (y ^ 3 - y) - (x ^ 3 - x) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by ring
  have hpos1 : 0 < y - x := sub_pos.mpr hxy
  have hpos2 : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by nlinarith
  linarith [mul_pos hpos1 hpos2]

/-- Existence and uniqueness of the root `z > 1` of `z^3 = z + r` for `r > 0`. -/
theorem existsUnique_rho {r : ℝ} (hr : 0 < r) : ∃! z : ℝ, 1 < z ∧ z ^ 3 = z + r := by
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ 3 - z) (Icc 1 (r + 2)) :=
    (by fun_prop : Continuous fun z : ℝ ↦ z ^ 3 - z).continuousOn
  have h1 : (1 : ℝ) ^ 3 - 1 = 0 := by norm_num
  have h2 : r ≤ (r + 2) ^ 3 - (r + 2) := by
    have : (r + 2) ^ 3 - (r + 2) - r = r ^ 3 + 6 * r ^ 2 + 10 * r + 6 := by ring
    nlinarith [sq_nonneg r, mul_nonneg hr.le (sq_nonneg r)]
  have hr_mem : r ∈ Icc ((1 : ℝ) ^ 3 - 1) ((r + 2) ^ 3 - (r + 2)) := ⟨by linarith, h2⟩
  obtain ⟨z, ⟨hz1, _⟩, hzeq⟩ :=
    intermediate_value_Icc (by linarith : (1 : ℝ) ≤ r + 2) hcont hr_mem
  have hz_gt : 1 < z := lt_of_le_of_ne hz1 fun h ↦ by subst h; norm_num at hzeq; linarith
  refine ⟨z, ⟨hz_gt, by linarith⟩, ?_⟩
  rintro w ⟨hw1, hweq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := cubic_strictMonoOn hw1.le hz_gt.le hlt
    linarith
  · have := cubic_strictMonoOn hz_gt.le hw1.le hgt
    linarith

/-- The critical cubic root `ρ_r > 1` solving `z^3 = z + r` (for `r > 0`, and `1` for `r ≤ 0`). -/
noncomputable def rho (r : ℝ) : ℝ :=
  if hr : 0 < r then (existsUnique_rho hr).exists.choose else 1

/-- For `r > 0`, `1 < rho r`. -/
theorem one_lt_rho {r : ℝ} (hr : 0 < r) : 1 < rho r := by
  unfold rho
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact (existsUnique_rho hr).exists.choose_spec.1

/-- For `r > 0`, `0 < rho r`. -/
theorem rho_pos {r : ℝ} (hr : 0 < r) : 0 < rho r :=
  zero_lt_one.trans (one_lt_rho hr)

/-- For `r > 0`, `0 < log (rho r)`. -/
theorem log_rho_pos {r : ℝ} (hr : 0 < r) : 0 < Real.log (rho r) :=
  Real.log_pos (one_lt_rho hr)

/-- For `r > 0`, `(rho r) ^ 3 = rho r + r`. -/
theorem rho_cube {r : ℝ} (hr : 0 < r) : rho r ^ 3 = rho r + r := by
  unfold rho
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact (existsUnique_rho hr).exists.choose_spec.2

/-- Uniqueness of `rho r`: any `z > 1` with `z^3 = z + r` equals `rho r`. -/
theorem rho_unique {r z : ℝ} (hr : 0 < r) (hz : 1 < z) (heq : z ^ 3 = z + r) : z = rho r :=
  (existsUnique_rho hr).unique ⟨hz, heq⟩ ⟨one_lt_rho hr, rho_cube hr⟩

/-- `rho` is strictly increasing on `(0, ∞)`. -/
theorem rho_strictMono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) : rho r₁ < rho r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans h
  by_contra hle
  push Not at hle
  have h1 : rho r₂ ^ 3 - rho r₂ ≤ rho r₁ ^ 3 - rho r₁ := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (cubic_strictMonoOn (one_lt_rho hr₂).le (one_lt_rho hr₁).le hlt).le
  linarith [rho_cube hr₁, rho_cube hr₂]

/-- The quadratic growth rate `ω_r = (1 + √(1 + 4r)) / 2` solving `z^2 = z + r`. -/
noncomputable def omega (r : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * r)) / 2

/-- Definitional unfolding of `omega`. -/
theorem omega_def (r : ℝ) : omega r = (1 + Real.sqrt (1 + 4 * r)) / 2 := by rfl

/-- For `r > 0`, `1 < omega r`. -/
theorem one_lt_omega {r : ℝ} (hr : 0 < r) : 1 < omega r := by
  rw [omega_def]
  have h1 : (1 : ℝ) < Real.sqrt (1 + 4 * r) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * r) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

/-- For `r > 0`, `0 < omega r`. -/
theorem omega_pos {r : ℝ} (hr : 0 < r) : 0 < omega r :=
  zero_lt_one.trans (one_lt_omega hr)

/-- For `r > 0`, `0 < log (omega r)`. -/
theorem log_omega_pos {r : ℝ} (hr : 0 < r) : 0 < Real.log (omega r) :=
  Real.log_pos (one_lt_omega hr)

/-- For `r ≥ 0`, `2 * omega r - 1 = √(1 + 4r)`. -/
theorem two_mul_omega_sub_one (r : ℝ) : 2 * omega r - 1 = Real.sqrt (1 + 4 * r) := by
  rw [omega_def]; ring

/-- For `r ≥ 0`, `(omega r) ^ 2 = omega r + r`. -/
theorem omega_sq {r : ℝ} (hr : 0 ≤ r) : omega r ^ 2 = omega r + r := by
  rw [omega_def]
  have hsq : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r := Real.sq_sqrt (by linarith)
  nlinarith

/-- Uniqueness of the positive root `omega r` of `z^2 = z + r`. -/
theorem omega_unique {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (heq : z ^ 2 = z + r) : z = omega r := by
  have hω := omega_sq hr.le
  have hfac : (z - omega r) * (z + omega r - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · linarith [one_lt_omega hr]

/-- For `r = 1`, `omega 1 = Real.goldenRatio`. -/
theorem omega_one_eq_goldenRatio : omega 1 = Real.goldenRatio := by
  rw [omega_def]
  change (1 + Real.sqrt (1 + 4 * 1)) / 2 = (1 + Real.sqrt 5) / 2
  norm_num

/-- For `r > 0`, `rho r < omega r`. -/
theorem rho_lt_omega {r : ℝ} (hr : 0 < r) : rho r < omega r := by
  have hω1 : 1 < omega r := one_lt_omega hr
  have hω2 : omega r ^ 2 = omega r + r := omega_sq hr.le
  have hval : rho r ^ 3 - rho r < omega r ^ 3 - omega r := by
    have h1 : rho r ^ 3 - rho r = r := by linarith [rho_cube hr]
    have h2 : omega r ^ 3 - omega r - r = omega r ^ 2 * (omega r - 1) := by nlinarith
    have hpos : 0 < omega r ^ 2 * (omega r - 1) := by positivity
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hval; exact lt_irrefl _ hval
  · exact (cubic_strictMonoOn hω1.le (one_lt_rho hr).le hlt).not_gt hval

/-- For `r > 0`, `log (rho r) < log (omega r)`. -/
theorem log_rho_lt_log_omega {r : ℝ} (hr : 0 < r) : Real.log (rho r) < Real.log (omega r) :=
  Real.log_lt_log (rho_pos hr) (rho_lt_omega hr)

/-! ### 3. Critical Densities and Phase-Transition Thresholds -/

/-- The critical subballistic lamp density `u_r = r / (r + ρ_r) ∈ (0, 1)`. -/
noncomputable def uCrit (r : ℝ) : ℝ :=
  r / (r + rho r)

/-- Definitional unfolding of `uCrit`. -/
theorem uCrit_def (r : ℝ) : uCrit r = r / (r + rho r) := by rfl

/-- `0 < uCrit r` for `r > 0`. -/
theorem uCrit_pos {r : ℝ} (hr : 0 < r) : 0 < uCrit r :=
  div_pos hr (add_pos hr (rho_pos hr))

/-- `uCrit r < 1` for `r > 0`. -/
theorem uCrit_lt_one {r : ℝ} (hr : 0 < r) : uCrit r < 1 := by
  rw [uCrit_def, div_lt_one (add_pos hr (rho_pos hr))]
  linarith [rho_pos hr]

/-- `1 - uCrit r = rho r / (r + rho r)`. -/
theorem one_sub_uCrit {r : ℝ} (hr : 0 < r) : 1 - uCrit r = rho r / (r + rho r) := by
  rw [uCrit_def]
  have hpos : r + rho r ≠ 0 := (add_pos hr (rho_pos hr)).ne'
  field_simp [hpos]
  ring

/-- `r * (1 - uCrit r) / uCrit r = rho r`. -/
theorem uCrit_ratio {r : ℝ} (hr : 0 < r) : r * (1 - uCrit r) / uCrit r = rho r := by
  rw [one_sub_uCrit hr, uCrit_def]
  have hpos : r + rho r ≠ 0 := (add_pos hr (rho_pos hr)).ne'
  field_simp [hr.ne', hpos]

/-- `lampEntropy r (uCrit r) = (2 + uCrit r) * log (rho r)`. -/
theorem lampEntropy_uCrit {r : ℝ} (hr : 0 < r) :
    lampEntropy r (uCrit r) = (2 + uCrit r) * Real.log (rho r) := by
  have hρ := rho_pos hr
  have hsum : 0 < r + rho r := add_pos hr hρ
  have h1u : 1 - uCrit r = rho r / (r + rho r) := one_sub_uCrit hr
  have hcube : r + rho r = rho r ^ 3 := by linarith [rho_cube hr]
  rw [lampEntropy_eq_neg_mul_log, h1u, uCrit_def]
  rw [Real.log_div hr.ne' hsum.ne', Real.log_div hρ.ne' hsum.ne', hcube, Real.log_pow]
  push_cast
  have hsum' : r + rho r ≠ 0 := hsum.ne'
  field_simp [hsum']
  rw [← hcube]
  ring

/-- The ballistic peak lamp density `ū_r = r / (r + ω_r) = r / ω_r^2 ∈ (0, 1)`. -/
noncomputable def uBar (r : ℝ) : ℝ :=
  r / (r + omega r)

/-- Definitional unfolding of `uBar`. -/
theorem uBar_def (r : ℝ) : uBar r = r / (r + omega r) := by rfl

/-- `0 < uBar r` for `r > 0`. -/
theorem uBar_pos {r : ℝ} (hr : 0 < r) : 0 < uBar r :=
  div_pos hr (add_pos hr (omega_pos hr))

/-- `uBar r < uCrit r` for `r > 0`. -/
theorem uBar_lt_uCrit {r : ℝ} (hr : 0 < r) : uBar r < uCrit r := by
  rw [uBar_def, uCrit_def]
  exact div_lt_div_of_pos_left hr (add_pos hr (rho_pos hr)) (by linarith [rho_lt_omega hr])

/-- `uBar r < 1` for `r > 0`. -/
theorem uBar_lt_one {r : ℝ} (hr : 0 < r) : uBar r < 1 :=
  (uBar_lt_uCrit hr).trans (uCrit_lt_one hr)

/-- `1 - uBar r = omega r / (r + omega r)`. -/
theorem one_sub_uBar {r : ℝ} (hr : 0 < r) : 1 - uBar r = omega r / (r + omega r) := by
  rw [uBar_def]
  have hpos : r + omega r ≠ 0 := (add_pos hr (omega_pos hr)).ne'
  field_simp [hpos]
  ring

/-- `uBar r * (1 - uBar r) = r / (omega r)^3`. -/
theorem uBar_mul_one_sub_uBar {r : ℝ} (hr : 0 < r) :
    uBar r * (1 - uBar r) = r / omega r ^ 3 := by
  rw [one_sub_uBar hr, uBar_def]
  have hsq : r + omega r = omega r ^ 2 := by linarith [omega_sq hr.le]
  rw [hsq]
  have hω : omega r ≠ 0 := (omega_pos hr).ne'
  field_simp [hω]

/-- `lampEntropy r (uBar r) = (1 + uBar r) * log (omega r)`. -/
theorem lampEntropy_uBar {r : ℝ} (hr : 0 < r) :
    lampEntropy r (uBar r) = (1 + uBar r) * Real.log (omega r) := by
  have hω := omega_pos hr
  have hsum : 0 < r + omega r := add_pos hr hω
  have hsq : r + omega r = omega r ^ 2 := by linarith [omega_sq hr.le]
  rw [lampEntropy_eq_neg_mul_log, one_sub_uBar hr, uBar_def]
  rw [Real.log_div hr.ne' hsum.ne', Real.log_div hω.ne' hsum.ne', hsq, Real.log_pow]
  push_cast
  have hsum' : r + omega r ≠ 0 := hsum.ne'
  field_simp [hsum']
  rw [← hsq]
  ring

/-- The phase-transition threshold `β*_r = 1 / (1 + u_r)`. -/
noncomputable def betaStar (r : ℝ) : ℝ :=
  1 / (1 + uCrit r)

/-- Definitional unfolding of `betaStar`. -/
theorem betaStar_def (r : ℝ) : betaStar r = 1 / (1 + uCrit r) := by rfl

/-- Equivalent closed form `β*_r = ρ_r^3 / (ρ_r^3 + r)`. -/
theorem betaStar_eq_rho_cube {r : ℝ} (hr : 0 < r) :
    betaStar r = rho r ^ 3 / (rho r ^ 3 + r) := by
  rw [betaStar_def, uCrit_def]
  have hsum : r + rho r ≠ 0 := (add_pos hr (rho_pos hr)).ne'
  have hcube : rho r ^ 3 = rho r + r := rho_cube hr
  have hden : 2 * r + rho r ≠ 0 := by linarith [rho_pos hr]
  rw [hcube]
  field_simp [hsum, hden]
  ring

/-- `1 / 2 < betaStar r` for `r > 0`. -/
theorem half_lt_betaStar {r : ℝ} (hr : 0 < r) : (1 : ℝ) / 2 < betaStar r := by
  rw [betaStar_def]
  have h1 : 0 < 1 + uCrit r := by linarith [uCrit_pos hr]
  have h2 : 1 + uCrit r < 2 := by linarith [uCrit_lt_one hr]
  rw [div_lt_div_iff₀ (by norm_num) h1]
  linarith

/-- `0 < betaStar r` for `r > 0`. -/
theorem betaStar_pos {r : ℝ} (hr : 0 < r) : 0 < betaStar r :=
  lt_trans (by norm_num) (half_lt_betaStar hr)

/-- `betaStar r < 1` for `r > 0`. -/
theorem betaStar_lt_one {r : ℝ} (hr : 0 < r) : betaStar r < 1 := by
  rw [betaStar_def, div_lt_one (by linarith [uCrit_pos hr])]
  linarith [uCrit_pos hr]

/-- `(1 - betaStar r) / betaStar r = uCrit r`. -/
theorem one_sub_betaStar_div_betaStar {r : ℝ} (hr : 0 < r) :
    (1 - betaStar r) / betaStar r = uCrit r := by
  rw [betaStar_def]
  have hpos : 1 + uCrit r ≠ 0 := by linarith [uCrit_pos hr]
  field_simp [hpos]
  ring

/-- The ballistic peak `β̄_r = ω_r^2 / (ω_r^2 + r)`. -/
noncomputable def betaBar (r : ℝ) : ℝ :=
  omega r ^ 2 / (omega r ^ 2 + r)

/-- Definitional unfolding of `betaBar`. -/
theorem betaBar_def (r : ℝ) : betaBar r = omega r ^ 2 / (omega r ^ 2 + r) := by rfl

/-- Equivalent closed form `β̄_r = 1 / (1 + ū_r)`. -/
theorem betaBar_eq_inv_one_add_uBar {r : ℝ} (hr : 0 < r) :
    betaBar r = 1 / (1 + uBar r) := by
  rw [betaBar_def, uBar_def]
  have hsq : omega r ^ 2 = omega r + r := omega_sq hr.le
  have hsum : r + omega r ≠ 0 := (add_pos hr (omega_pos hr)).ne'
  have hden : 2 * r + omega r ≠ 0 := by linarith [omega_pos hr]
  rw [hsq]
  field_simp [hsum, hden]
  ring

/-- Equivalent closed form `β̄_r = ω_r / (2 ω_r - 1)`. -/
theorem betaBar_eq_omega_div {r : ℝ} (hr : 0 < r) :
    betaBar r = omega r / (2 * omega r - 1) := by
  rw [betaBar_def]
  have hsq : omega r ^ 2 = omega r + r := omega_sq hr.le
  have h2 : 2 * omega r - 1 ≠ 0 := by linarith [one_lt_omega hr]
  have hden : omega r ^ 2 + r ≠ 0 := by positivity
  rw [div_eq_div_iff hden h2]
  nlinarith

/-- `betaStar r < betaBar r` for `r > 0`. -/
theorem betaStar_lt_betaBar {r : ℝ} (hr : 0 < r) : betaStar r < betaBar r := by
  rw [betaStar_def, betaBar_eq_inv_one_add_uBar hr]
  exact div_lt_div_of_pos_left zero_lt_one (by linarith [uBar_pos hr])
    (by linarith [uBar_lt_uCrit hr])

/-- `0 < betaBar r` for `r > 0`. -/
theorem betaBar_pos {r : ℝ} (hr : 0 < r) : 0 < betaBar r :=
  (betaStar_pos hr).trans (betaStar_lt_betaBar hr)

/-- `betaBar r < 1` for `r > 0`. -/
theorem betaBar_lt_one {r : ℝ} (hr : 0 < r) : betaBar r < 1 := by
  rw [betaBar_eq_inv_one_add_uBar hr, div_lt_one (by linarith [uBar_pos hr])]
  linarith [uBar_pos hr]

/-- `(1 - betaBar r) / betaBar r = uBar r`. -/
theorem one_sub_betaBar_div_betaBar {r : ℝ} (hr : 0 < r) :
    (1 - betaBar r) / betaBar r = uBar r := by
  rw [betaBar_eq_inv_one_add_uBar hr]
  have hpos : 1 + uBar r ≠ 0 := by linarith [uBar_pos hr]
  field_simp [hpos]
  ring

/-! ### 4. Closed-Form Spectrum `I_r` and Rate Function `J_r` -/

/-- The closed-form directional growth spectrum `I_r(β)` of `L_F`. -/
noncomputable def spectrum (r β : ℝ) : ℝ :=
  if |β| ≤ betaStar r then (1 + |β|) * Real.log (rho r)
  else |β| * lampEntropy r ((1 - |β|) / |β|)

/-- Definitional unfolding of `spectrum`. -/
theorem spectrum_def (r β : ℝ) :
    spectrum r β =
      if |β| ≤ betaStar r then (1 + |β|) * Real.log (rho r)
      else |β| * lampEntropy r ((1 - |β|) / |β|) := by rfl

/-- `spectrum r` is an even function of `β`. -/
@[simp]
theorem spectrum_neg (r β : ℝ) : spectrum r (-β) = spectrum r β := by
  simp [spectrum_def]

/-- `spectrum r` equals `(1 + |β|) log ρ_r` on `|β| ≤ β*_r`. -/
theorem spectrum_of_abs_le {r β : ℝ} (h : |β| ≤ betaStar r) :
    spectrum r β = (1 + |β|) * Real.log (rho r) := by
  simp [spectrum_def, h]

/-- Both branches of `spectrum r` agree at `|β| = β*_r`. -/
theorem spectrum_branch_eq_at_betaStar {r : ℝ} (hr : 0 < r) :
    (1 + betaStar r) * Real.log (rho r) =
      betaStar r * lampEntropy r ((1 - betaStar r) / betaStar r) := by
  rw [one_sub_betaStar_div_betaStar hr, lampEntropy_uCrit hr, betaStar_def]
  have hpos : 1 + uCrit r ≠ 0 := by linarith [uCrit_pos hr]
  field_simp [hpos]
  ring

/-- `spectrum r` equals `|β| h_r((1 - |β|)/|β|)` on `β*_r ≤ |β|`. -/
theorem spectrum_of_betaStar_le_abs {r β : ℝ} (hr : 0 < r) (h : betaStar r ≤ |β|) :
    spectrum r β = |β| * lampEntropy r ((1 - |β|) / |β|) := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [spectrum_of_abs_le heq.ge, ← heq, spectrum_branch_eq_at_betaStar hr]
  · simp [spectrum_def, not_le.mpr hlt]

/-- `spectrum r 0 = log (rho r)` for `r > 0`. -/
@[simp]
theorem spectrum_zero {r : ℝ} (hr : 0 < r) : spectrum r 0 = Real.log (rho r) := by
  rw [spectrum_of_abs_le (by simpa using (betaStar_pos hr).le)]
  simp

/-- `spectrum r 1 = 0` for `r > 0`. -/
@[simp]
theorem spectrum_one {r : ℝ} (hr : 0 < r) : spectrum r 1 = 0 := by
  rw [spectrum_of_betaStar_le_abs hr (by simpa using (betaStar_lt_one hr).le)]
  simp

/-- `spectrum r (-1) = 0` for `r > 0`. -/
theorem spectrum_neg_one {r : ℝ} (hr : 0 < r) : spectrum r (-1) = 0 := by
  rw [spectrum_neg, spectrum_one hr]

/-- `spectrum r (betaBar r) = log (omega r)` for `r > 0`. -/
theorem spectrum_betaBar {r : ℝ} (hr : 0 < r) :
    spectrum r (betaBar r) = Real.log (omega r) := by
  have hb0 := betaBar_pos hr
  rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hb0]; exact (betaStar_lt_betaBar hr).le),
    abs_of_pos hb0, one_sub_betaBar_div_betaBar hr, lampEntropy_uBar hr,
    betaBar_eq_inv_one_add_uBar hr]
  have hpos : 1 + uBar r ≠ 0 := by linarith [uBar_pos hr]
  field_simp [hpos]

/-- `spectrum r` is continuous on `ℝ` for every `r > 0`. -/
theorem continuous_spectrum {r : ℝ} (hr : 0 < r) : Continuous (spectrum r) := by
  have hf1 : Continuous (fun β : ℝ ↦ (1 + |β|) * Real.log (rho r)) := by fun_prop
  have hcont_pos : ContinuousOn (fun β : ℝ ↦ |β| * lampEntropy r ((1 - |β|) / |β|))
      {β : ℝ | betaStar r ≤ |β|} := by
    intro β hβ
    have hβne : |β| ≠ 0 := ((betaStar_pos hr).trans_le hβ).ne'
    have h1 : ContinuousAt (fun x : ℝ ↦ |x|) β := continuous_abs.continuousAt
    have h2 : ContinuousAt (fun x : ℝ ↦ (1 - |x|) / |x|) β :=
      (continuousAt_const.sub h1).div h1 hβne
    have h3 : ContinuousAt (fun x : ℝ ↦ lampEntropy r ((1 - |x|) / |x|)) β :=
      (continuous_lampEntropy r).continuousAt.comp h2
    exact (h1.mul h3).continuousWithinAt
  have hclosed1 : IsClosed {β : ℝ | |β| ≤ betaStar r} :=
    isClosed_le continuous_abs continuous_const
  have hclosed2 : IsClosed {β : ℝ | betaStar r ≤ |β|} :=
    isClosed_le continuous_const continuous_abs
  have hunion : {β : ℝ | |β| ≤ betaStar r} ∪ {β : ℝ | betaStar r ≤ |β|} = Set.univ := by
    ext β
    simp [le_total]
  have hcont_univ : ContinuousOn (spectrum r) Set.univ := by
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed1 hclosed2
    · exact hf1.continuousOn.congr fun β hβ ↦ spectrum_of_abs_le hβ
    · exact hcont_pos.congr fun β hβ ↦ spectrum_of_betaStar_le_abs hr hβ
  exact continuousOn_univ.mp hcont_univ

/-- The large-deviation rate function `J_r(β) = log ω_r - I_r(β)` on `ℝ`. -/
noncomputable def rateFunction (r β : ℝ) : ℝ :=
  Real.log (omega r) - spectrum r β

/-- Definitional unfolding of `rateFunction`. -/
theorem rateFunction_def (r β : ℝ) :
    rateFunction r β = Real.log (omega r) - spectrum r β := by rfl

/-- `rateFunction r` is even. -/
@[simp]
theorem rateFunction_neg (r β : ℝ) : rateFunction r (-β) = rateFunction r β := by
  simp [rateFunction_def]

/-- `rateFunction r (betaBar r) = 0`. -/
theorem rateFunction_betaBar {r : ℝ} (hr : 0 < r) : rateFunction r (betaBar r) = 0 := by
  simp [rateFunction_def, spectrum_betaBar hr]

/-- `rateFunction r (-betaBar r) = 0`. -/
theorem rateFunction_neg_betaBar {r : ℝ} (hr : 0 < r) : rateFunction r (-betaBar r) = 0 := by
  rw [rateFunction_neg, rateFunction_betaBar hr]

/-- `rateFunction r` is continuous on `ℝ` for `r > 0`. -/
theorem continuous_rateFunction {r : ℝ} (hr : 0 < r) : Continuous (rateFunction r) :=
  continuous_const.sub (continuous_spectrum hr)

/-- Extended nonnegative rate function on `ℝ` for `TauCeti.Probability.HasLDP`, taking value
`ENNReal.ofReal (rateFunction r β)` on `[-1, 1]` and `⊤` outside `[-1, 1]`. -/
noncomputable def rateFunctionENN (r β : ℝ) : ℝ≥0∞ :=
  if β ∈ Icc (-1 : ℝ) 1 then ENNReal.ofReal (rateFunction r β) else ⊤

/-- Definitional unfolding of `rateFunctionENN`. -/
theorem rateFunctionENN_def (r β : ℝ) :
    rateFunctionENN r β =
      if β ∈ Icc (-1 : ℝ) 1 then ENNReal.ofReal (rateFunction r β) else ⊤ := by rfl

/-- Evaluation of `rateFunctionENN` inside `[-1, 1]`. -/
@[simp]
theorem rateFunctionENN_of_mem {r β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    rateFunctionENN r β = ENNReal.ofReal (rateFunction r β) := by
  simp [rateFunctionENN_def, hβ]

/-- Evaluation of `rateFunctionENN` outside `[-1, 1]`. -/
@[simp]
theorem rateFunctionENN_of_notMem {r β : ℝ} (hβ : β ∉ Icc (-1 : ℝ) 1) :
    rateFunctionENN r β = ⊤ := by
  simp [rateFunctionENN_def, hβ]

/-! ### 5. The Variational Polytope `Δ_β`, Functional `Φ_r`, and Maximizer -/

/-- The admissible parameter polytope
`Δ_β = {(ℓ, μ) : β ≤ ℓ, 0 ≤ μ ≤ ℓ, μ + 2ℓ - β ≤ 1}` for `β ∈ [0, 1]`. -/
def variationalPolytope (β : ℝ) : Set (ℝ × ℝ) :=
  {p | β ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 + 2 * p.1 - β ≤ 1}

/-- Definitional unfolding of `variationalPolytope`. -/
theorem variationalPolytope_def (β : ℝ) :
    variationalPolytope β = {p | β ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 + 2 * p.1 - β ≤ 1} := by rfl

/-- Membership characterization for `variationalPolytope β`. -/
@[simp, grind =]
theorem mem_variationalPolytope_iff {β : ℝ} {p : ℝ × ℝ} :
    p ∈ variationalPolytope β ↔ β ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 + 2 * p.1 - β ≤ 1 := by rfl

/-- The entropy functional `(ℓ, μ) ↦ ℓ h_r(μ / ℓ)`, with the convention `0` at `ℓ = 0`. -/
noncomputable def variationalFunctional (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 0 else p.1 * lampEntropy r (p.2 / p.1)

/-- Definitional unfolding of `variationalFunctional`. -/
theorem variationalFunctional_def (r : ℝ) (p : ℝ × ℝ) :
    variationalFunctional r p = if p.1 = 0 then 0 else p.1 * lampEntropy r (p.2 / p.1) := by rfl

/-- Evaluation of `variationalFunctional` at `ℓ = 0`. -/
@[simp]
theorem variationalFunctional_zero_left (r μ : ℝ) :
    variationalFunctional r (0, μ) = 0 := by
  simp [variationalFunctional_def]

/-- Evaluation of `variationalFunctional` at `ℓ ≠ 0`. -/
theorem variationalFunctional_of_ne_zero {r ℓ μ : ℝ} (hℓ : ℓ ≠ 0) :
    variationalFunctional r (ℓ, μ) = ℓ * lampEntropy r (μ / ℓ) := by
  simp [variationalFunctional_def, hℓ]

/-- The variational supremum `Ψ_r(β) = sup_{(ℓ, μ) ∈ Δ_β} ℓ h_r(μ / ℓ)`. -/
noncomputable def variationalMax (r β : ℝ) : ℝ :=
  sSup (variationalFunctional r '' variationalPolytope β)

/-- Definitional unfolding of `variationalMax`. -/
theorem variationalMax_def (r β : ℝ) :
    variationalMax r β = sSup (variationalFunctional r '' variationalPolytope β) := by rfl

/-- The unique maximizer `(ℓ_β, μ_β)` on `Δ_β` for `β ∈ [0, 1]`. -/
noncomputable def optPoint (r β : ℝ) : ℝ × ℝ :=
  if β ≤ betaStar r then
    ((1 + β) / (2 + uCrit r), (1 + β) * uCrit r / (2 + uCrit r))
  else
    (β, 1 - β)

/-- Definitional unfolding of `optPoint`. -/
theorem optPoint_def (r β : ℝ) :
    optPoint r β =
      if β ≤ betaStar r then
        ((1 + β) / (2 + uCrit r), (1 + β) * uCrit r / (2 + uCrit r))
      else
        (β, 1 - β) := by rfl

/-- Evaluation of `optPoint` in the subballistic regime `β ≤ β*_r`. -/
theorem optPoint_of_le_betaStar {r β : ℝ} (h : β ≤ betaStar r) :
    optPoint r β = ((1 + β) / (2 + uCrit r), (1 + β) * uCrit r / (2 + uCrit r)) := by
  simp [optPoint_def, h]

/-- Both branches of `optPoint` agree at `β = β*_r`. -/
theorem optPoint_branch_eq_at_betaStar {r : ℝ} (hr : 0 < r) :
    ((1 + betaStar r) / (2 + uCrit r), (1 + betaStar r) * uCrit r / (2 + uCrit r)) =
      (betaStar r, 1 - betaStar r) := by
  have hu : 0 < uCrit r := uCrit_pos hr
  have h1 : 1 + uCrit r ≠ 0 := by linarith
  have h2 : 2 + uCrit r ≠ 0 := by linarith
  rw [betaStar_def]
  ext <;> dsimp <;> field_simp [h1, h2] <;> ring

/-- Evaluation of `optPoint` in the ballistic regime `β*_r ≤ β`. -/
theorem optPoint_of_betaStar_le {r β : ℝ} (hr : 0 < r) (h : betaStar r ≤ β) :
    optPoint r β = (β, 1 - β) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [optPoint_of_le_betaStar le_rfl, optPoint_branch_eq_at_betaStar hr]
  · simp [optPoint_def, not_le.mpr hlt]

end Papers.arxiv_2607_21658
