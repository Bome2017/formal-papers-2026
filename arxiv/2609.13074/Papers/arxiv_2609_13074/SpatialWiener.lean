module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Spatially Filtered Wiener Random Fields and Odd-Interface Variance Growth

This module formalizes the probability-theoretic spatio-temporal Wiener noise infrastructure and
the projected interface displacement variance theory for multi-population stochastic neural fields
on the angular orientation ring $[-180^\circ, 180^\circ]$, proved under standard Lean axioms:

1. **Spatial filter ring covariance and cross-covariance kernels (`filterRingCov`,
   `filterRingCrossCov`)**:
   interval-integral autocorrelation $\int_{-180}^{180} F(x - z) F(y - z)\,dz$ and two-filter
   cross-covariance $\int_{-180}^{180} F(x - z) G(y - z)\,dz$, with symmetry, nonnegativity,
   squared-difference identity, 360-degree periodic translation invariance, interface quadratic
   reduction $C(-a, -a) + C(a, a) - 2 C(-a, a) = 2 (C(0, 0) - C(2a, 0))$, and strict positivity
   criteria for non-constant periodic spatial filters.
2. **Spatially filtered and cross-correlated Wiener random fields (`IsSpatiallyFilteredWienerField`,
   `IsCorrelatedSpatialWienerField`)**:
   genuine probability-space characterizations of centered $L^2(P)$ spatio-temporal random fields
   $W_i(x, t)$ starting almost surely at $0$ with covariance $C_{ij}(x, y) \min(t, s)$ (and zero
   cross-population covariance for $i \ne j$ in the independent-population architecture), together
   with second-moment, variance, and odd threshold-interface increment identities.
3. **Weighted odd-interface displacement and linear variance growth (`interfaceProjectedNoise`,
   `scaledInterfaceDisplacement`)**:
   Fredholm adjoint projection $\sum_i \beta_i (W_i(-a_i, t) - W_i(a_i, t))$ and scaled bump
   displacement $c \sum_i \beta_i (W_i(-a_i, t) - W_i(a_i, t))$, with almost-sure vanishing at
   $t = 0$, zero mean, exact two-time covariance, stationary increment variance, and linear-in-time
   variance growth $2 c^2 \big(\sum_i \beta_i^2 (C_i(0, 0) - C_i(2 a_i, 0))\big) t$ (as well as
   the full double-sum cross-covariance generalization for correlated noise across populations).
4. **Constructive inhabitation on genuine Wiener path space
   (`exists_isSpatiallyFilteredWienerField`, `exists_indep_isSpatiallyFilteredWienerField`,
   `exists_isCorrelatedSpatialWienerField`, `threePop_vonMises_spatialWiener_benchmark`)**:
   Hilbert-basis expansion of $L^2((-180, 180])$ coupled to an infinite product of standard
   glued Wiener processes on `C(unitInterval, ℝ)`, yielding a nontrivial probability space and
   measurable processes realizing both independent-population and correlated-population spatially
   filtered Wiener fields, instantiated on a three-population cosine-exponential (von Mises)
   benchmark with strictly positive wandering variance.

## Main declarations

* `Papers.arxiv_2609_13074.filterRingCov`, `Papers.arxiv_2609_13074.filterRingCrossCov`:
  spatial autocorrelation and cross-covariance kernels on $[-180, 180]$.
* `Papers.arxiv_2609_13074.filterRingCov_symm`,
  `Papers.arxiv_2609_13074.filterRingCov_self_nonneg`,
  `Papers.arxiv_2609_13074.filterRingCov_sub_sq_eq`,
  `Papers.arxiv_2609_13074.filterRingCov_neg_self_eq`,
  `Papers.arxiv_2609_13074.filterRingCov_pos_self_eq`,
  `Papers.arxiv_2609_13074.filterRingCov_neg_pos_eq`,
  `Papers.arxiv_2609_13074.filterRingCov_interface_quad_eq`,
  `Papers.arxiv_2609_13074.filterRingCov_sub_two_mul_pos`: algebraic, periodic, and positivity
  identities for the spatial covariance kernel.
* `Papers.arxiv_2609_13074.IsCorrelatedSpatialWienerField`,
  `Papers.arxiv_2609_13074.IsSpatiallyFilteredWienerField`: genuine probability-space predicates
  for cross-correlated and population-independent spatially filtered Wiener fields.
* `Papers.arxiv_2609_13074.interfaceProjectedNoise`,
  `Papers.arxiv_2609_13074.scaledInterfaceDisplacement`: odd threshold-interface projected noise
  and scaled bump center displacement process.
* `Papers.arxiv_2609_13074.IsSpatiallyFilteredWienerField.integral_scaledInterfaceDisplacement`:
  zero mean, linear variance growth (`integral_sq_scaledInterfaceDisplacement`,
  `variance_scaledInterfaceDisplacement`), two-time Brownian covariance
  (`covariance_scaledInterfaceDisplacement`), and stationary increment variance
  (`variance_sub_scaledInterfaceDisplacement`) of the projected bump displacement.
* `Papers.arxiv_2609_13074.exists_isSpatiallyFilteredWienerField`,
  `Papers.arxiv_2609_13074.exists_indep_isSpatiallyFilteredWienerField`,
  `Papers.arxiv_2609_13074.exists_isCorrelatedSpatialWienerField`,
  `Papers.arxiv_2609_13074.threePop_vonMises_spatialWiener_benchmark`: constructive Wiener
  path-space inhabitation, finite-dimensional population independence, correlated-field realization,
  and three-population non-vacuity benchmark.

## Source correspondence

* `final_manuscript_submission.tex`:
  * `\label{sec:model}` and `\label{eq: fullmodel}` (lines 111–119): spatially filtered Wiener
    processes $dW_n(x, t) = \int_{-180^\circ}^{180^\circ} F(x - z)\,d\Upsilon_n(z, t)\,dz$,
    spatial covariance $C_{nn}(x - y) = \int_{-180^\circ}^{180^\circ} F(x - z) F(y - z)\,dz$,
    population independence $\langle dW_m(x, t) dW_n(y, s) \rangle = 0$ for $m \ne n$, and the
    cross-correlated generalization (`filterRingCov`, `filterRingCrossCov`,
    `IsSpatiallyFilteredWienerField`, `IsCorrelatedSpatialWienerField`,
    `exists_isSpatiallyFilteredWienerField`).
  * `\label{sec:wandering}`, and `\label{eq:wandereq2}` (lines 398–453):
    odd threshold-interface adjoint projection $\sum_n \beta_n (W_n(-a_n, t) - W_n(a_n, t))$,
    mean-zero displacement $\langle \Delta(t) \rangle = 0$, linear variance growth
    $\langle \Delta(t)^2 \rangle = \epsilon \mathscr{D} t$ with noise numerators
    $\beta_n^2 [C_{nn}(0) - C_{nn}(2 a_n)]$, and cross-population correlation terms
    (`interfaceProjectedNoise`, `scaledInterfaceDisplacement`,
    `integral_scaledInterfaceDisplacement`, `integral_sq_scaledInterfaceDisplacement`,
    `variance_scaledInterfaceDisplacement`,
    `integral_sq_scaledInterfaceDisplacement_of_crossFilter`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2609_13074

/-! ### 1. Spatial filter covariance and cross-covariance kernels on `[-180, 180]` -/

section FilterRingCovariance

/-- Spatial autocorrelation kernel on the orientation ring `[-180, 180]`, defined for a spatial
filter `F : ℝ → ℝ` by `∫ z in (-180 : ℝ)..180, F (x - z) * F (y - z)`. -/
def filterRingCov (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z in (-180 : ℝ)..180, F (x - z) * F (y - z)

/-- Definitional unfolding of `filterRingCov`. -/
theorem filterRingCov_def (F : ℝ → ℝ) (x y : ℝ) :
    filterRingCov F x y = ∫ z in (-180 : ℝ)..180, F (x - z) * F (y - z) := by rfl

/-- Two-filter spatial cross-covariance kernel on `[-180, 180]`, defined for filters
`F G : ℝ → ℝ` by `∫ z in (-180 : ℝ)..180, F (x - z) * G (y - z)`. -/
def filterRingCrossCov (F G : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z in (-180 : ℝ)..180, F (x - z) * G (y - z)

/-- Definitional unfolding of `filterRingCrossCov`. -/
theorem filterRingCrossCov_def (F G : ℝ → ℝ) (x y : ℝ) :
    filterRingCrossCov F G x y = ∫ z in (-180 : ℝ)..180, F (x - z) * G (y - z) := by rfl

@[simp, grind =]
theorem filterRingCrossCov_self (F : ℝ → ℝ) (x y : ℝ) :
    filterRingCrossCov F F x y = filterRingCov F x y := by rfl

@[simp, grind =]
theorem filterRingCov_zero_filter (x y : ℝ) :
    filterRingCov 0 x y = 0 := by simp [filterRingCov_def]

@[simp, grind =]
theorem filterRingCrossCov_zero_left (G : ℝ → ℝ) (x y : ℝ) :
    filterRingCrossCov 0 G x y = 0 := by simp [filterRingCrossCov_def]

@[simp, grind =]
theorem filterRingCrossCov_zero_right (F : ℝ → ℝ) (x y : ℝ) :
    filterRingCrossCov F 0 x y = 0 := by simp [filterRingCrossCov_def]

/-- Constant spatial filter `z ↦ c` has constant ring covariance `360 * c ^ 2`. -/
@[simp]
theorem filterRingCov_const (c x y : ℝ) :
    filterRingCov (fun _ ↦ c) x y = 360 * c ^ 2 := by
  rw [filterRingCov_def]
  simp only [← sq, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Scaling a spatial filter by `c` scales `filterRingCov` by `c ^ 2`. -/
theorem filterRingCov_const_mul (c : ℝ) (F : ℝ → ℝ) (x y : ℝ) :
    filterRingCov (fun z ↦ c * F z) x y = c ^ 2 * filterRingCov F x y := by
  rw [filterRingCov_def, filterRingCov_def]
  have hmul : (fun z : ℝ ↦ c * F (x - z) * (c * F (y - z))) =
      fun z : ℝ ↦ c ^ 2 * (F (x - z) * F (y - z)) := by ext z; ring
  rw [hmul, intervalIntegral.integral_const_mul]

/-- Symmetry of the two-filter cross-covariance kernel under swapping both filters and points. -/
theorem filterRingCrossCov_symm (F G : ℝ → ℝ) (x y : ℝ) :
    filterRingCrossCov F G x y = filterRingCrossCov G F y x := by
  rw [filterRingCrossCov_def, filterRingCrossCov_def]; congr 1 with z; exact mul_comm _ _

/-- Symmetry of the spatial filter covariance kernel:
`filterRingCov F x y = filterRingCov F y x`. -/
theorem filterRingCov_symm (F : ℝ → ℝ) (x y : ℝ) :
    filterRingCov F x y = filterRingCov F y x := filterRingCrossCov_symm F F x y

/-- Diagonal nonnegativity: `0 ≤ filterRingCov F x x` for any filter `F : ℝ → ℝ`. -/
theorem filterRingCov_self_nonneg (F : ℝ → ℝ) (x : ℝ) :
    0 ≤ filterRingCov F x x := by
  rw [filterRingCov_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun z _ ↦ mul_self_nonneg (F (x - z))

/-- Strict diagonal positivity: if `F` is continuous and nonzero at `x - z₀` for some
`z₀ ∈ [-180, 180]`, then `0 < filterRingCov F x x`. -/
theorem filterRingCov_self_pos {F : ℝ → ℝ} (hF : Continuous F) {x z₀ : ℝ}
    (hz₀ : z₀ ∈ Icc (-180 : ℝ) 180) (hne : F (x - z₀) ≠ 0) :
    0 < filterRingCov F x x := by
  rw [filterRingCov_def]
  have hcont : Continuous fun z : ℝ ↦ F (x - z) * F (x - z) :=
    (hF.comp (continuous_const.sub continuous_id)).mul
      (hF.comp (continuous_const.sub continuous_id))
  exact intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
    (fun z _ ↦ mul_self_nonneg (F (x - z))) ⟨z₀, hz₀, mul_self_pos.mpr hne⟩

private lemma intervalIntegrable_shift_mul {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (x y a b : ℝ) :
    IntervalIntegrable (fun z : ℝ ↦ F (x - z) * G (y - z)) volume a b :=
  ((hF.comp (continuous_const.sub continuous_id)).mul
    (hG.comp (continuous_const.sub continuous_id))).intervalIntegrable a b

/-- Squared-difference identity for continuous spatial filters:
`filterRingCov F x x + filterRingCov F y y - 2 * filterRingCov F x y` equals
`∫ z in (-180 : ℝ)..180, (F (x - z) - F (y - z)) ^ 2`. -/
theorem filterRingCov_sub_sq_eq {F : ℝ → ℝ} (hF : Continuous F) (x y : ℝ) :
    filterRingCov F x x + filterRingCov F y y - 2 * filterRingCov F x y =
      ∫ z in (-180 : ℝ)..180, (F (x - z) - F (y - z)) ^ 2 := by
  have hxx := intervalIntegrable_shift_mul hF hF x x (-180) 180
  have hyy := intervalIntegrable_shift_mul hF hF y y (-180) 180
  have hxy := intervalIntegrable_shift_mul hF hF x y (-180) 180
  rw [filterRingCov_def, filterRingCov_def, filterRingCov_def,
    ← intervalIntegral.integral_add hxx hyy, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hxx.add hyy) (hxy.const_mul 2)]
  congr 1 with z; ring

/-- Cauchy–Schwarz bound `2 * filterRingCov F x y ≤ filterRingCov F x x + filterRingCov F y y`
for continuous filters `F`. -/
theorem two_mul_filterRingCov_le_add {F : ℝ → ℝ} (hF : Continuous F) (x y : ℝ) :
    2 * filterRingCov F x y ≤ filterRingCov F x x + filterRingCov F y y := by
  have hdiff := filterRingCov_sub_sq_eq hF x y
  have hnonneg : 0 ≤ ∫ z in (-180 : ℝ)..180, (F (x - z) - F (y - z)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  linarith

/-- Simultaneous spatial translation invariance of `filterRingCrossCov` for 360-periodic filters
`F` and `G`. -/
theorem filterRingCrossCov_add_right {F G : ℝ → ℝ}
    (hperF : Function.Periodic F 360) (hperG : Function.Periodic G 360) (x y c : ℝ) :
    filterRingCrossCov F G (x + c) (y + c) = filterRingCrossCov F G x y := by
  rw [filterRingCrossCov_def, filterRingCrossCov_def]
  have hshift : (fun z : ℝ ↦ F (x + c - z) * G (y + c - z)) =
      fun z : ℝ ↦ F (x - (z - c)) * G (y - (z - c)) := by
    ext z; congr 1 <;> ring_nf
  rw [hshift, intervalIntegral.integral_comp_sub_right (fun u ↦ F (x - u) * G (y - u)) c]
  have hper_prod : Function.Periodic (fun u : ℝ ↦ F (x - u) * G (y - u)) 360 := fun u ↦ by
    dsimp only
    rw [show x - (u + 360) = x - u - 360 by ring, show y - (u + 360) = y - u - 360 by ring,
      hperF.sub_eq, hperG.sub_eq]
  have heq := hper_prod.intervalIntegral_add_eq (-180 - c) (-180)
  rwa [show -180 - c + 360 = 180 - c by ring, show (-180 : ℝ) + 360 = 180 by norm_num] at heq

/-- Simultaneous spatial translation invariance of `filterRingCov` for a 360-periodic filter `F`. -/
theorem filterRingCov_add_right {F : ℝ → ℝ} (hper : Function.Periodic F 360) (x y c : ℝ) :
    filterRingCov F (x + c) (y + c) = filterRingCov F x y :=
  filterRingCrossCov_add_right hper hper x y c

/-- Simultaneous spatial subtraction invariance of `filterRingCov` for a 360-periodic filter `F`. -/
theorem filterRingCov_sub_right {F : ℝ → ℝ} (hper : Function.Periodic F 360) (x y c : ℝ) :
    filterRingCov F (x - c) (y - c) = filterRingCov F x y := by
  simpa only [sub_eq_add_neg] using filterRingCov_add_right hper x y (-c)

/-- Difference-coordinate reduction `filterRingCov F x y = filterRingCov F (x - y) 0` for a
360-periodic filter `F`. -/
theorem filterRingCov_eq_sub_zero {F : ℝ → ℝ} (hper : Function.Periodic F 360) (x y : ℝ) :
    filterRingCov F x y = filterRingCov F (x - y) 0 := by
  simpa only [sub_self] using (filterRingCov_sub_right hper x y y).symm

/-- Evenness of `x ↦ filterRingCov F x 0` for any 360-periodic filter `F`. -/
theorem filterRingCov_neg_left_zero {F : ℝ → ℝ} (hper : Function.Periodic F 360) (x : ℝ) :
    filterRingCov F (-x) 0 = filterRingCov F x 0 := by
  calc
    filterRingCov F (-x) 0 = filterRingCov F (-x + x) (0 + x) :=
      (filterRingCov_add_right hper (-x) 0 x).symm
    _ = filterRingCov F 0 x := by ring_nf
    _ = filterRingCov F x 0 := filterRingCov_symm F 0 x

/-- At the left interface `-a`, a 360-periodic filter satisfies
`filterRingCov F (-a) (-a) = filterRingCov F 0 0`. -/
theorem filterRingCov_neg_self_eq {F : ℝ → ℝ} (hper : Function.Periodic F 360) (a : ℝ) :
    filterRingCov F (-a) (-a) = filterRingCov F 0 0 := by
  rw [filterRingCov_eq_sub_zero hper, sub_self]

/-- At the right interface `a`, a 360-periodic filter satisfies
`filterRingCov F a a = filterRingCov F 0 0`. -/
theorem filterRingCov_pos_self_eq {F : ℝ → ℝ} (hper : Function.Periodic F 360) (a : ℝ) :
    filterRingCov F a a = filterRingCov F 0 0 := by
  rw [filterRingCov_eq_sub_zero hper, sub_self]

/-- Cross-interface covariance identity `filterRingCov F (-a) a = filterRingCov F (2 * a) 0` for a
360-periodic filter `F`. -/
theorem filterRingCov_neg_pos_eq {F : ℝ → ℝ} (hper : Function.Periodic F 360) (a : ℝ) :
    filterRingCov F (-a) a = filterRingCov F (2 * a) 0 := by
  rw [filterRingCov_eq_sub_zero hper, show -a - a = -(2 * a) by ring,
    filterRingCov_neg_left_zero hper]

/-- Symmetric cross-interface covariance identity
`filterRingCov F a (-a) = filterRingCov F (2 * a) 0` for a 360-periodic filter `F`. -/
theorem filterRingCov_pos_neg_eq {F : ℝ → ℝ} (hper : Function.Periodic F 360) (a : ℝ) :
    filterRingCov F a (-a) = filterRingCov F (2 * a) 0 := by
  rw [filterRingCov_symm, filterRingCov_neg_pos_eq hper]

/-- Odd-interface quadratic covariance reduction for a 360-periodic filter `F`:
`filterRingCov F (-a) (-a) + filterRingCov F a a - 2 * filterRingCov F (-a) a` equals
`2 * (filterRingCov F 0 0 - filterRingCov F (2 * a) 0)`. -/
theorem filterRingCov_interface_quad_eq {F : ℝ → ℝ} (hper : Function.Periodic F 360) (a : ℝ) :
    filterRingCov F (-a) (-a) + filterRingCov F a a - 2 * filterRingCov F (-a) a =
      2 * (filterRingCov F 0 0 - filterRingCov F (2 * a) 0) := by
  rw [filterRingCov_neg_self_eq hper a, filterRingCov_pos_self_eq hper a,
    filterRingCov_neg_pos_eq hper a]
  ring

/-- Integral-of-squares representation of `2 * (filterRingCov F 0 0 - filterRingCov F (2 * a) 0)`
for a continuous 360-periodic filter `F`. -/
theorem filterRingCov_sub_two_mul_eq_integral_sq {F : ℝ → ℝ} (hF : Continuous F)
    (hper : Function.Periodic F 360) (a : ℝ) :
    2 * (filterRingCov F 0 0 - filterRingCov F (2 * a) 0) =
      ∫ z in (-180 : ℝ)..180, (F (-a - z) - F (a - z)) ^ 2 := by
  rw [← filterRingCov_interface_quad_eq hper, filterRingCov_sub_sq_eq hF (-a) a]

/-- Nonnegativity `0 ≤ filterRingCov F 0 0 - filterRingCov F (2 * a) 0` for any continuous
360-periodic filter `F`. -/
theorem filterRingCov_sub_two_mul_nonneg {F : ℝ → ℝ} (hF : Continuous F)
    (hper : Function.Periodic F 360) (a : ℝ) :
    0 ≤ filterRingCov F 0 0 - filterRingCov F (2 * a) 0 := by
  have heq := filterRingCov_sub_two_mul_eq_integral_sq hF hper a
  have hnonneg : 0 ≤ ∫ z in (-180 : ℝ)..180, (F (-a - z) - F (a - z)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  linarith

/-- Strict positivity `0 < filterRingCov F 0 0 - filterRingCov F (2 * a) 0` whenever `F` is
continuous, 360-periodic, and `F (2 * a) ≠ F 0`. -/
theorem filterRingCov_sub_two_mul_pos {F : ℝ → ℝ} (hF : Continuous F)
    (hper : Function.Periodic F 360) {a : ℝ} (hne : F (2 * a) ≠ F 0) :
    0 < filterRingCov F 0 0 - filterRingCov F (2 * a) 0 := by
  have hdiff := filterRingCov_sub_sq_eq hF (2 * a) 0
  rw [filterRingCov_pos_self_eq hper (2 * a)] at hdiff
  have hcont : Continuous fun z : ℝ ↦ (F (2 * a - z) - F (0 - z)) ^ 2 :=
    ((hF.comp (continuous_const.sub continuous_id)).sub
      (hF.comp (continuous_const.sub continuous_id))).pow 2
  have hpos : 0 < ∫ z in (-180 : ℝ)..180, (F (2 * a - z) - F (0 - z)) ^ 2 :=
    intervalIntegral.integral_pos (by norm_num) hcont.continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨0, ⟨by norm_num, by norm_num⟩, sq_pos_of_ne_zero (by simpa using sub_ne_zero.mpr hne)⟩
  linarith

/-- Reflection invariance `filterRingCrossCov F G (-x) (-y) = filterRingCrossCov F G x y` for even
spatial filters `F` and `G`. -/
theorem filterRingCrossCov_neg_neg {F G : ℝ → ℝ}
    (hevenF : Function.Even F) (hevenG : Function.Even G) (x y : ℝ) :
    filterRingCrossCov F G (-x) (-y) = filterRingCrossCov F G x y := by
  rw [filterRingCrossCov_def, filterRingCrossCov_def]
  have heq : (fun z : ℝ ↦ F (-x - z) * G (-y - z)) =
      fun z : ℝ ↦ (fun u ↦ F (x - u) * G (y - u)) (-z) := by
    ext z; dsimp only
    rw [show -x - z = -(x - -z) by ring, show -y - z = -(y - -z) by ring, hevenF _, hevenG _]
  rw [heq, intervalIntegral.integral_comp_neg (fun u ↦ F (x - u) * G (y - u))]
  norm_num

/-- Two-population odd-interface cross-covariance reduction for 360-periodic even filters `F` and
`G`: the four-point interface combination reduces to
`2 * (filterRingCrossCov F G (a - b) 0 - filterRingCrossCov F G (a + b) 0)`. -/
theorem filterRingCrossCov_interface_quad_eq {F G : ℝ → ℝ}
    (hperF : Function.Periodic F 360) (hperG : Function.Periodic G 360)
    (hevenF : Function.Even F) (hevenG : Function.Even G) (a b : ℝ) :
    filterRingCrossCov F G (-a) (-b) - filterRingCrossCov F G (-a) b -
        filterRingCrossCov F G a (-b) + filterRingCrossCov F G a b =
      2 * (filterRingCrossCov F G (a - b) 0 - filterRingCrossCov F G (a + b) 0) := by
  have h2 : filterRingCrossCov F G a b = filterRingCrossCov F G (a - b) 0 := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      (filterRingCrossCov_add_right hperF hperG a b (-b)).symm
  have h1 : filterRingCrossCov F G (-a) (-b) = filterRingCrossCov F G (a - b) 0 := by
    rw [filterRingCrossCov_neg_neg hevenF hevenG, h2]
  have h3 : filterRingCrossCov F G a (-b) = filterRingCrossCov F G (a + b) 0 := by
    simpa only [neg_add_cancel] using
      (filterRingCrossCov_add_right hperF hperG a (-b) b).symm
  have h4 : filterRingCrossCov F G (-a) b = filterRingCrossCov F G (a + b) 0 := by
    have hneg := filterRingCrossCov_neg_neg hevenF hevenG a (-b)
    rw [neg_neg] at hneg; rw [hneg, h3]
  linarith

end FilterRingCovariance

/-! ### 2. Spatially filtered and cross-correlated Wiener random field predicates -/

section SpatialWienerPredicates

/-- `IsCorrelatedSpatialWienerField crossCov W P` states that `(Ω, P)` is a probability space on
which `W : ι → ℝ → ℝ≥0 → Ω → ℝ` is a centered square-integrable spatio-temporal random field
vanishing almost surely at `t = 0` with cross-population covariance
`cov[W i x t, W j y s; P] = crossCov i j x y * (min t s : ℝ≥0)`. -/
structure IsCorrelatedSpatialWienerField {ι Ω : Type*} [MeasurableSpace Ω]
    (crossCov : ι → ι → ℝ → ℝ → ℝ) (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The underlying measure `P` is a probability measure on `Ω`. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Every space-time evaluation `W i x t` belongs to `L²(P)`. -/
  memLp_two : ∀ i x t, MemLp (W i x t) 2 P
  /-- At initial time `t = 0`, `W i x 0 = 0` almost surely under `P`. -/
  eval_zero_ae : ∀ i x, W i x 0 =ᵐ[P] 0
  /-- Every space-time evaluation `W i x t` has zero mean under `P`. -/
  integral_eq_zero : ∀ i x t, ∫ ω, W i x t ω ∂P = 0
  /-- Cross-population space-time covariance equals `crossCov i j x y * (min t s : ℝ≥0)`. -/
  covariance_eval : ∀ i j x y t s,
    ProbabilityTheory.covariance (W i x t) (W j y s) P = crossCov i j x y * (min t s : ℝ≥0)

/-- Characterization of `IsCorrelatedSpatialWienerField` via its five defining properties. -/
@[grind =]
theorem isCorrelatedSpatialWienerField_iff {ι Ω : Type*} [MeasurableSpace Ω]
    {crossCov : ι → ι → ℝ → ℝ → ℝ} {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsCorrelatedSpatialWienerField crossCov W P ↔
      IsProbabilityMeasure P ∧ (∀ i x t, MemLp (W i x t) 2 P) ∧ (∀ i x, W i x 0 =ᵐ[P] 0) ∧
      (∀ i x t, ∫ ω, W i x t ω ∂P = 0) ∧
      (∀ i j x y t s, ProbabilityTheory.covariance (W i x t) (W j y s) P =
        crossCov i j x y * (min t s : ℝ≥0)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- `IsSpatiallyFilteredWienerField F W P` states that `(Ω, P)` is a probability space on which
`W : ι → ℝ → ℝ≥0 → Ω → ℝ` is a centered square-integrable spatio-temporal Wiener random field
starting almost surely at `0`, with within-population covariance
`filterRingCov (F i) x y * (min t s : ℝ≥0)` and zero cross-population covariance for `i ≠ j`. -/
structure IsSpatiallyFilteredWienerField {ι Ω : Type*} [MeasurableSpace Ω]
    (F : ι → ℝ → ℝ) (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The underlying measure `P` is a probability measure on `Ω`. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Every space-time evaluation `W i x t` belongs to `L²(P)`. -/
  memLp_two : ∀ i x t, MemLp (W i x t) 2 P
  /-- At initial time `t = 0`, `W i x 0 = 0` almost surely under `P`. -/
  eval_zero_ae : ∀ i x, W i x 0 =ᵐ[P] 0
  /-- Every space-time evaluation `W i x t` has zero mean under `P`. -/
  integral_eq_zero : ∀ i x t, ∫ ω, W i x t ω ∂P = 0
  /-- Within population `i`, space-time covariance equals
  `filterRingCov (F i) x y * (min t s : ℝ≥0)`. -/
  covariance_same : ∀ i x y t s,
    ProbabilityTheory.covariance (W i x t) (W i y s) P = filterRingCov (F i) x y * (min t s : ℝ≥0)
  /-- Distinct populations `i ≠ j` have zero cross-covariance at all locations and times. -/
  covariance_ne : ∀ {i j}, i ≠ j → ∀ x y t s,
    ProbabilityTheory.covariance (W i x t) (W j y s) P = 0

/-- Characterization of `IsSpatiallyFilteredWienerField` via its six defining properties. -/
@[grind =]
theorem isSpatiallyFilteredWienerField_iff {ι Ω : Type*} [MeasurableSpace Ω]
    {F : ι → ℝ → ℝ} {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsSpatiallyFilteredWienerField F W P ↔
      IsProbabilityMeasure P ∧ (∀ i x t, MemLp (W i x t) 2 P) ∧ (∀ i x, W i x 0 =ᵐ[P] 0) ∧
      (∀ i x t, ∫ ω, W i x t ω ∂P = 0) ∧
      (∀ i x y t s, ProbabilityTheory.covariance (W i x t) (W i y s) P =
        filterRingCov (F i) x y * (min t s : ℝ≥0)) ∧
      (∀ {i j}, i ≠ j → ∀ x y t s, ProbabilityTheory.covariance (W i x t) (W j y s) P = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsCorrelatedSpatialWienerField

variable {ι Ω : Type*} [MeasurableSpace Ω] {crossCov : ι → ι → ℝ → ℝ → ℝ}
  {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Every space-time evaluation `W i x t` is integrable under `P`. -/
theorem integrable (hW : IsCorrelatedSpatialWienerField crossCov W P) (i : ι) (x : ℝ) (t : ℝ≥0) :
    Integrable (W i x t) P := by
  have := hW.isProbabilityMeasure
  exact (hW.memLp_two i x t).integrable one_le_two

/-- Every squared space-time evaluation `(W i x t) ^ 2` is integrable under `P`. -/
theorem integrable_sq (hW : IsCorrelatedSpatialWienerField crossCov W P) (i : ι) (x : ℝ)
    (t : ℝ≥0) : Integrable (fun ω ↦ (W i x t ω) ^ 2) P :=
  (hW.memLp_two i x t).integrable_sq

/-- Second cross-moment `∫ ω, W i x t ω * W j y s ω ∂P = crossCov i j x y * (min t s : ℝ≥0)`. -/
theorem integral_mul_eval (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (i j : ι) (x y : ℝ) (t s : ℝ≥0) :
    ∫ ω, W i x t ω * W j y s ω ∂P = crossCov i j x y * (min t s : ℝ≥0) := by
  have := hW.isProbabilityMeasure
  have hcov := covariance_eq_sub (hW.memLp_two i x t) (hW.memLp_two j y s)
  rw [hW.covariance_eval, hW.integral_eq_zero, hW.integral_eq_zero, mul_zero, sub_zero] at hcov
  simpa only [Pi.mul_apply] using hcov.symm

/-- Diagonal second moment `∫ ω, (W i x t ω) ^ 2 ∂P = crossCov i i x x * (t : ℝ)`. -/
theorem integral_sq_eval (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (i : ι) (x : ℝ) (t : ℝ≥0) :
    ∫ ω, (W i x t ω) ^ 2 ∂P = crossCov i i x x * (t : ℝ) := by
  simpa only [sq, min_self] using hW.integral_mul_eval i i x x t t

/-- Pointwise variance `Var[W i x t; P] = crossCov i i x x * (t : ℝ)`. -/
theorem variance_eval (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (i : ι) (x : ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (W i x t) P = crossCov i i x x * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  rw [variance_of_integral_eq_zero (hW.memLp_two i x t).aemeasurable (hW.integral_eq_zero i x t),
    hW.integral_sq_eval]

/-- The odd interface difference `ω ↦ W i (-a) t ω - W i a t ω` belongs to `L²(P)`. -/
theorem memLp_two_sub_interface (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (i : ι) (a : ℝ) (t : ℝ≥0) : MemLp (fun ω ↦ W i (-a) t ω - W i a t ω) 2 P :=
  (hW.memLp_two i (-a) t).sub (hW.memLp_two i a t)

/-- The odd interface difference `W i (-a) t - W i a t` has zero mean under `P`. -/
theorem integral_sub_interface_eq_zero (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (i : ι) (a : ℝ) (t : ℝ≥0) : ∫ ω, (W i (-a) t ω - W i a t ω) ∂P = 0 := by
  rw [integral_sub (hW.integrable i (-a) t) (hW.integrable i a t),
    hW.integral_eq_zero, hW.integral_eq_zero, sub_zero]

/-- Two-population interface cross-covariance at times `t` and `s`. -/
theorem covariance_sub_interface (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (i j : ι) (a b : ℝ) (t s : ℝ≥0) :
    ProbabilityTheory.covariance
        (fun ω ↦ W i (-a) t ω - W i a t ω) (fun ω ↦ W j (-b) s ω - W j b s ω) P =
      (crossCov i j (-a) (-b) - crossCov i j (-a) b -
        crossCov i j a (-b) + crossCov i j a b) * (min t s : ℝ≥0) := by
  have := hW.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub (hW.memLp_two i (-a) t) (hW.memLp_two i a t)
      (hW.memLp_two j (-b) s) (hW.memLp_two j b s),
    hW.covariance_eval, hW.covariance_eval, hW.covariance_eval, hW.covariance_eval]
  ring

end IsCorrelatedSpatialWienerField

namespace IsSpatiallyFilteredWienerField

variable {ι Ω : Type*} [MeasurableSpace Ω] {F : ι → ℝ → ℝ}
  {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Every `IsSpatiallyFilteredWienerField` is an `IsCorrelatedSpatialWienerField` with diagonal
spatial covariance kernel `if i = j then filterRingCov (F i) x y else 0`. -/
theorem toIsCorrelatedSpatialWienerField [DecidableEq ι]
    (hW : IsSpatiallyFilteredWienerField F W P) :
    IsCorrelatedSpatialWienerField
      (fun i j x y ↦ if i = j then filterRingCov (F i) x y else 0) W P where
  isProbabilityMeasure := hW.isProbabilityMeasure
  memLp_two := hW.memLp_two
  eval_zero_ae := hW.eval_zero_ae
  integral_eq_zero := hW.integral_eq_zero
  covariance_eval i j x y t s := by
    split_ifs with hij
    · subst hij; exact hW.covariance_same i x y t s
    · rw [hW.covariance_ne hij, zero_mul]

/-- Every space-time evaluation `W i x t` is integrable under `P`. -/
theorem integrable (hW : IsSpatiallyFilteredWienerField F W P) (i : ι) (x : ℝ) (t : ℝ≥0) :
    Integrable (W i x t) P := by
  classical exact hW.toIsCorrelatedSpatialWienerField.integrable i x t

/-- Every squared space-time evaluation `(W i x t) ^ 2` is integrable under `P`. -/
theorem integrable_sq (hW : IsSpatiallyFilteredWienerField F W P) (i : ι) (x : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (W i x t ω) ^ 2) P :=
  (hW.memLp_two i x t).integrable_sq

/-- Within population `i`, the second cross-moment equals
`filterRingCov (F i) x y * (min t s : ℝ≥0)`. -/
theorem integral_mul_same (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (x y : ℝ) (t s : ℝ≥0) :
    ∫ ω, W i x t ω * W i y s ω ∂P = filterRingCov (F i) x y * (min t s : ℝ≥0) := by
  classical simpa using hW.toIsCorrelatedSpatialWienerField.integral_mul_eval i i x y t s

/-- Across distinct populations `i ≠ j`, the product `W i x t * W j y s` has zero expectation. -/
theorem integral_mul_of_ne (hW : IsSpatiallyFilteredWienerField F W P)
    {i j : ι} (hij : i ≠ j) (x y : ℝ) (t s : ℝ≥0) :
    ∫ ω, W i x t ω * W j y s ω ∂P = 0 := by
  classical simpa [hij] using hW.toIsCorrelatedSpatialWienerField.integral_mul_eval i j x y t s

/-- Diagonal second moment `∫ ω, (W i x t ω) ^ 2 ∂P = filterRingCov (F i) x x * (t : ℝ)`. -/
theorem integral_sq_eval (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (x : ℝ) (t : ℝ≥0) :
    ∫ ω, (W i x t ω) ^ 2 ∂P = filterRingCov (F i) x x * (t : ℝ) := by
  simpa only [sq, min_self] using hW.integral_mul_same i x x t t

/-- Pointwise variance `Var[W i x t; P] = filterRingCov (F i) x x * (t : ℝ)`. -/
theorem variance_eval (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (x : ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (W i x t) P = filterRingCov (F i) x x * (t : ℝ) := by
  classical simpa using hW.toIsCorrelatedSpatialWienerField.variance_eval i x t

/-- The odd interface difference `ω ↦ W i (-a) t ω - W i a t ω` belongs to `L²(P)`. -/
theorem memLp_two_sub_interface (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (a : ℝ) (t : ℝ≥0) : MemLp (fun ω ↦ W i (-a) t ω - W i a t ω) 2 P :=
  (hW.memLp_two i (-a) t).sub (hW.memLp_two i a t)

/-- The odd interface difference `W i (-a) t - W i a t` has zero mean under `P`. -/
theorem integral_sub_interface_eq_zero (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (a : ℝ) (t : ℝ≥0) : ∫ ω, (W i (-a) t ω - W i a t ω) ∂P = 0 := by
  classical exact hW.toIsCorrelatedSpatialWienerField.integral_sub_interface_eq_zero i a t

/-- Exact second moment of a single population's odd interface difference:
`∫ ω, (W i (-a) t ω - W i a t ω) ^ 2 ∂P` equals
`(filterRingCov (F i) (-a) (-a) + filterRingCov (F i) a a - 2 * filterRingCov (F i) (-a) a) * t`. -/
theorem integral_sub_interface_sq (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (a : ℝ) (t : ℝ≥0) :
    ∫ ω, (W i (-a) t ω - W i a t ω) ^ 2 ∂P =
      (filterRingCov (F i) (-a) (-a) + filterRingCov (F i) a a -
        2 * filterRingCov (F i) (-a) a) * (t : ℝ) := by
  classical
  have := hW.isProbabilityMeasure
  have hcov := hW.toIsCorrelatedSpatialWienerField.covariance_sub_interface i i a a t t
  rw [covariance_self (hW.memLp_two_sub_interface i a t).aemeasurable,
    variance_of_integral_eq_zero (hW.memLp_two_sub_interface i a t).aemeasurable
      (hW.integral_sub_interface_eq_zero i a t)] at hcov
  simp only [↓reduceIte, min_self] at hcov
  rw [hcov, filterRingCov_symm (F i) a (-a)]; ring

/-- Variance of a single population's odd interface difference at time `t`. -/
theorem variance_sub_interface (hW : IsSpatiallyFilteredWienerField F W P)
    (i : ι) (a : ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (fun ω ↦ W i (-a) t ω - W i a t ω) P =
      (filterRingCov (F i) (-a) (-a) + filterRingCov (F i) a a -
        2 * filterRingCov (F i) (-a) a) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  rw [variance_of_integral_eq_zero (hW.memLp_two_sub_interface i a t).aemeasurable
    (hW.integral_sub_interface_eq_zero i a t), hW.integral_sub_interface_sq]

end IsSpatiallyFilteredWienerField

end SpatialWienerPredicates

/-! ### 3. Weighted odd-interface displacement process and linear variance growth -/

section InterfaceDisplacement

/-- Weighted odd-interface projected noise
`∑ i : ι, β i * (W i (-a i) t ω - W i (a i) t ω)`, representing the Fredholm pairing of the
spatio-temporal noise field `W` against the localized adjoint null vector
`φ_i(x) = β_i (δ(x + a_i) - δ(x - a_i))`. -/
def interfaceProjectedNoise {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (β a : ι → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : ι, β i * (W i (-a i) t ω - W i (a i) t ω)

/-- Definitional unfolding of `interfaceProjectedNoise`. -/
theorem interfaceProjectedNoise_def {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (β a : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    interfaceProjectedNoise W β a t ω = ∑ i : ι, β i * (W i (-a i) t ω - W i (a i) t ω) := by rfl

@[simp, grind =]
theorem interfaceProjectedNoise_zero_weights {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (a : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    interfaceProjectedNoise W 0 a t ω = 0 := by simp [interfaceProjectedNoise_def]

@[simp, grind =]
theorem interfaceProjectedNoise_zero_halfwidth {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (β : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    interfaceProjectedNoise W β 0 t ω = 0 := by simp [interfaceProjectedNoise_def]

/-- Scaled bump center displacement process `c * interfaceProjectedNoise W β a t ω`, obtained from
Fredholm solvability with scaling factor `c` (equal to `-√ε / (2 * denom)` in the weak-noise
wandering reduction). -/
def scaledInterfaceDisplacement {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  c * interfaceProjectedNoise W β a t ω

/-- Definitional unfolding of `scaledInterfaceDisplacement`. -/
theorem scaledInterfaceDisplacement_def {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledInterfaceDisplacement W c β a t ω = c * interfaceProjectedNoise W β a t ω := by rfl

@[simp, grind =]
theorem scaledInterfaceDisplacement_zero_scale {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (β a : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledInterfaceDisplacement W 0 β a t ω = 0 := by simp [scaledInterfaceDisplacement_def]

@[simp, grind =]
theorem scaledInterfaceDisplacement_one_scale {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (β a : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledInterfaceDisplacement W 1 β a t ω = interfaceProjectedNoise W β a t ω := by
  simp [scaledInterfaceDisplacement_def]

@[simp, grind =]
theorem scaledInterfaceDisplacement_zero_weights {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (c : ℝ) (a : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledInterfaceDisplacement W c 0 a t ω = 0 := by simp [scaledInterfaceDisplacement_def]

@[simp, grind =]
theorem scaledInterfaceDisplacement_zero_halfwidth {ι Ω : Type*} [Fintype ι]
    (W : ι → ℝ → ℝ≥0 → Ω → ℝ) (c : ℝ) (β : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledInterfaceDisplacement W c β 0 t ω = 0 := by simp [scaledInterfaceDisplacement_def]

namespace IsCorrelatedSpatialWienerField

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {crossCov : ι → ι → ℝ → ℝ → ℝ}
  {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- At `t = 0`, `interfaceProjectedNoise W β a 0` vanishes almost surely under `P`. -/
theorem interfaceProjectedNoise_zero_ae (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (β a : ι → ℝ) : interfaceProjectedNoise W β a 0 =ᵐ[P] 0 := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      (fun ω ↦ β i * (W i (-a i) 0 ω - W i (a i) 0 ω)) =ᵐ[P] (0 : Ω → ℝ) := fun i _ ↦ by
    filter_upwards [hW.eval_zero_ae i (-a i), hW.eval_zero_ae i (a i)] with ω h1 h2
    simp [h1, h2]
  filter_upwards [eventuallyEq_sum hterm] with ω hsum
  simpa [interfaceProjectedNoise_def] using hsum

/-- At `t = 0`, `scaledInterfaceDisplacement W c β a 0` vanishes almost surely under `P`. -/
theorem scaledInterfaceDisplacement_zero_ae (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (c : ℝ) (β a : ι → ℝ) : scaledInterfaceDisplacement W c β a 0 =ᵐ[P] 0 := by
  filter_upwards [hW.interfaceProjectedNoise_zero_ae β a] with ω hω
  simp [scaledInterfaceDisplacement_def, hω]

/-- `interfaceProjectedNoise W β a t` belongs to `L²(P)`. -/
theorem memLp_two_interfaceProjectedNoise (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (β a : ι → ℝ) (t : ℝ≥0) : MemLp (interfaceProjectedNoise W β a t) 2 P := by
  have heq : interfaceProjectedNoise W β a t =
      fun ω ↦ ∑ i ∈ Finset.univ, β i * (W i (-a i) t ω - W i (a i) t ω) := by
    ext ω; exact interfaceProjectedNoise_def W β a t ω
  rw [heq]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (hW.memLp_two_sub_interface i (a i) t).const_mul (β i)

/-- `scaledInterfaceDisplacement W c β a t` belongs to `L²(P)`. -/
theorem memLp_two_scaledInterfaceDisplacement (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) : MemLp (scaledInterfaceDisplacement W c β a t) 2 P :=
  (hW.memLp_two_interfaceProjectedNoise β a t).const_mul c

/-- `scaledInterfaceDisplacement W c β a t` is integrable under `P`. -/
theorem integrable_scaledInterfaceDisplacement (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) : Integrable (scaledInterfaceDisplacement W c β a t) P := by
  have := hW.isProbabilityMeasure
  exact (hW.memLp_two_scaledInterfaceDisplacement c β a t).integrable one_le_two

/-- `(scaledInterfaceDisplacement W c β a t) ^ 2` is integrable under `P`. -/
theorem integrable_sq_scaledInterfaceDisplacement
    (hW : IsCorrelatedSpatialWienerField crossCov W P) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (scaledInterfaceDisplacement W c β a t ω) ^ 2) P :=
  (hW.memLp_two_scaledInterfaceDisplacement c β a t).integrable_sq

/-- `interfaceProjectedNoise W β a t` has zero mean under `P`. -/
theorem integral_interfaceProjectedNoise (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (β a : ι → ℝ) (t : ℝ≥0) : ∫ ω, interfaceProjectedNoise W β a t ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  simp_rw [interfaceProjectedNoise_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((hW.memLp_two_sub_interface i (a i) t).const_mul (β i)).integrable one_le_two]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, hW.integral_sub_interface_eq_zero, mul_zero]

/-- `scaledInterfaceDisplacement W c β a t` has zero mean under `P`. -/
theorem integral_scaledInterfaceDisplacement (hW : IsCorrelatedSpatialWienerField crossCov W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) : ∫ ω, scaledInterfaceDisplacement W c β a t ω ∂P = 0 := by
  simp_rw [scaledInterfaceDisplacement_def]
  rw [integral_const_mul, hW.integral_interfaceProjectedNoise, mul_zero]

/-- Exact two-time covariance of `scaledInterfaceDisplacement` under correlated spatial noise. -/
theorem covariance_scaledInterfaceDisplacement_of_correlated
    (hW : IsCorrelatedSpatialWienerField crossCov W P) (c : ℝ) (β a : ι → ℝ) (t s : ℝ≥0) :
    ProbabilityTheory.covariance
        (scaledInterfaceDisplacement W c β a t) (scaledInterfaceDisplacement W c β a s) P =
      c ^ 2 *
        (∑ i : ι, ∑ j : ι, β i * β j *
          (crossCov i j (-a i) (-a j) - crossCov i j (-a i) (a j) -
            crossCov i j (a i) (-a j) + crossCov i j (a i) (a j))) *
        (min t s : ℝ≥0) := by
  have := hW.isProbabilityMeasure
  have heq_r (r : ℝ≥0) : scaledInterfaceDisplacement W c β a r =
      fun ω ↦ c * ∑ i : ι, β i * (W i (-a i) r ω - W i (a i) r ω) := by
    ext ω; rw [scaledInterfaceDisplacement_def, interfaceProjectedNoise_def]
  rw [heq_r t, heq_r s, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum
      (fun i ↦ (hW.memLp_two_sub_interface i (a i) t).const_mul (β i))
      (fun j ↦ (hW.memLp_two_sub_interface j (a j) s).const_mul (β j))]
  have hsum : (∑ i : ι, ∑ j : ι,
      ProbabilityTheory.covariance
        (fun ω ↦ β i * (W i (-a i) t ω - W i (a i) t ω))
        (fun ω ↦ β j * (W j (-a j) s ω - W j (a j) s ω)) P) =
      (∑ i : ι, ∑ j : ι, β i * β j *
        (crossCov i j (-a i) (-a j) - crossCov i j (-a i) (a j) -
          crossCov i j (a i) (-a j) + crossCov i j (a i) (a j))) * (min t s : ℝ≥0) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_sub_interface]; ring
  rw [hsum]; ring

/-- Exact variance of `scaledInterfaceDisplacement` under correlated spatial noise. -/
theorem variance_scaledInterfaceDisplacement_of_correlated
    (hW : IsCorrelatedSpatialWienerField crossCov W P) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (scaledInterfaceDisplacement W c β a t) P =
      c ^ 2 *
        (∑ i : ι, ∑ j : ι, β i * β j *
          (crossCov i j (-a i) (-a j) - crossCov i j (-a i) (a j) -
            crossCov i j (a i) (-a j) + crossCov i j (a i) (a j))) * (t : ℝ) := by
  rw [← covariance_self (hW.memLp_two_scaledInterfaceDisplacement c β a t).aemeasurable,
    hW.covariance_scaledInterfaceDisplacement_of_correlated, min_self]

/-- Exact second moment of `scaledInterfaceDisplacement` under correlated spatial noise. -/
theorem integral_sq_scaledInterfaceDisplacement_of_correlated
    (hW : IsCorrelatedSpatialWienerField crossCov W P) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    ∫ ω, (scaledInterfaceDisplacement W c β a t ω) ^ 2 ∂P =
      c ^ 2 *
        (∑ i : ι, ∑ j : ι, β i * β j *
          (crossCov i j (-a i) (-a j) - crossCov i j (-a i) (a j) -
            crossCov i j (a i) (-a j) + crossCov i j (a i) (a j))) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  rw [← variance_of_integral_eq_zero
    (hW.memLp_two_scaledInterfaceDisplacement c β a t).aemeasurable
    (hW.integral_scaledInterfaceDisplacement c β a t),
    hW.variance_scaledInterfaceDisplacement_of_correlated]

end IsCorrelatedSpatialWienerField

/-- When cross-population noise is generated by a shared spatial white noise filtered through
360-periodic even filters `F i`, the correlated displacement second moment reduces to
`2 * c ^ 2 * (∑ i, ∑ j, β i * β j * (C_{ij}(a_i - a_j, 0) - C_{ij}(a_i + a_j, 0))) * t`. -/
theorem integral_sq_scaledInterfaceDisplacement_of_crossFilter
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {F : ι → ℝ → ℝ}
    {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsCorrelatedSpatialWienerField (fun i j ↦ filterRingCrossCov (F i) (F j)) W P)
    (hper : ∀ i, Function.Periodic (F i) 360) (heven : ∀ i, Function.Even (F i))
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    ∫ ω, (scaledInterfaceDisplacement W c β a t ω) ^ 2 ∂P =
      2 * c ^ 2 *
        (∑ i : ι, ∑ j : ι, β i * β j *
          (filterRingCrossCov (F i) (F j) (a i - a j) 0 -
            filterRingCrossCov (F i) (F j) (a i + a j) 0)) * (t : ℝ) := by
  rw [hW.integral_sq_scaledInterfaceDisplacement_of_correlated]
  have hsum : (∑ i : ι, ∑ j : ι, β i * β j *
      (filterRingCrossCov (F i) (F j) (-a i) (-a j) -
        filterRingCrossCov (F i) (F j) (-a i) (a j) -
        filterRingCrossCov (F i) (F j) (a i) (-a j) +
        filterRingCrossCov (F i) (F j) (a i) (a j))) =
      2 * ∑ i : ι, ∑ j : ι, β i * β j *
        (filterRingCrossCov (F i) (F j) (a i - a j) 0 -
          filterRingCrossCov (F i) (F j) (a i + a j) 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [filterRingCrossCov_interface_quad_eq (hper i) (hper j) (heven i) (heven j)]; ring
  rw [hsum]; ring

/-- Correlated-filter variance formula matching
`integral_sq_scaledInterfaceDisplacement_of_crossFilter`. -/
theorem variance_scaledInterfaceDisplacement_of_crossFilter
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {F : ι → ℝ → ℝ}
    {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsCorrelatedSpatialWienerField (fun i j ↦ filterRingCrossCov (F i) (F j)) W P)
    (hper : ∀ i, Function.Periodic (F i) 360) (heven : ∀ i, Function.Even (F i))
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (scaledInterfaceDisplacement W c β a t) P =
      2 * c ^ 2 *
        (∑ i : ι, ∑ j : ι, β i * β j *
          (filterRingCrossCov (F i) (F j) (a i - a j) 0 -
            filterRingCrossCov (F i) (F j) (a i + a j) 0)) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  rw [variance_of_integral_eq_zero
    (hW.memLp_two_scaledInterfaceDisplacement c β a t).aemeasurable
    (hW.integral_scaledInterfaceDisplacement c β a t),
    integral_sq_scaledInterfaceDisplacement_of_crossFilter hW hper heven]

namespace IsSpatiallyFilteredWienerField

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {F : ι → ℝ → ℝ}
  {W : ι → ℝ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- At `t = 0`, `interfaceProjectedNoise W β a 0` vanishes almost surely under `P`. -/
theorem interfaceProjectedNoise_zero_ae (hW : IsSpatiallyFilteredWienerField F W P)
    (β a : ι → ℝ) : interfaceProjectedNoise W β a 0 =ᵐ[P] 0 := by
  classical exact hW.toIsCorrelatedSpatialWienerField.interfaceProjectedNoise_zero_ae β a

/-- At `t = 0`, `scaledInterfaceDisplacement W c β a 0` vanishes almost surely under `P`. -/
theorem scaledInterfaceDisplacement_zero_ae (hW : IsSpatiallyFilteredWienerField F W P)
    (c : ℝ) (β a : ι → ℝ) : scaledInterfaceDisplacement W c β a 0 =ᵐ[P] 0 := by
  classical exact hW.toIsCorrelatedSpatialWienerField.scaledInterfaceDisplacement_zero_ae c β a

/-- `interfaceProjectedNoise W β a t` belongs to `L²(P)`. -/
theorem memLp_two_interfaceProjectedNoise (hW : IsSpatiallyFilteredWienerField F W P)
    (β a : ι → ℝ) (t : ℝ≥0) : MemLp (interfaceProjectedNoise W β a t) 2 P := by
  classical exact hW.toIsCorrelatedSpatialWienerField.memLp_two_interfaceProjectedNoise β a t

/-- `scaledInterfaceDisplacement W c β a t` belongs to `L²(P)`. -/
theorem memLp_two_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) : MemLp (scaledInterfaceDisplacement W c β a t) 2 P := by
  classical exact hW.toIsCorrelatedSpatialWienerField.memLp_two_scaledInterfaceDisplacement c β a t

/-- `scaledInterfaceDisplacement W c β a t` is integrable under `P`. -/
theorem integrable_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) : Integrable (scaledInterfaceDisplacement W c β a t) P := by
  classical exact hW.toIsCorrelatedSpatialWienerField.integrable_scaledInterfaceDisplacement c β a t

/-- `(scaledInterfaceDisplacement W c β a t) ^ 2` is integrable under `P`. -/
theorem integrable_sq_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (scaledInterfaceDisplacement W c β a t ω) ^ 2) P := by
  classical
  exact hW.toIsCorrelatedSpatialWienerField.integrable_sq_scaledInterfaceDisplacement c β a t

/-- `interfaceProjectedNoise W β a t` has zero mean under `P`. -/
theorem integral_interfaceProjectedNoise (hW : IsSpatiallyFilteredWienerField F W P)
    (β a : ι → ℝ) (t : ℝ≥0) : ∫ ω, interfaceProjectedNoise W β a t ω ∂P = 0 := by
  classical exact hW.toIsCorrelatedSpatialWienerField.integral_interfaceProjectedNoise β a t

/-- **Mean-zero bump displacement**: `∫ ω, scaledInterfaceDisplacement W c β a t ω ∂P = 0`. -/
theorem integral_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) : ∫ ω, scaledInterfaceDisplacement W c β a t ω ∂P = 0 := by
  classical exact hW.toIsCorrelatedSpatialWienerField.integral_scaledInterfaceDisplacement c β a t

/-- General two-time covariance of `scaledInterfaceDisplacement` without assuming periodicity of
the spatial filters `F i`. -/
theorem covariance_scaledInterfaceDisplacement_raw (hW : IsSpatiallyFilteredWienerField F W P)
    (c : ℝ) (β a : ι → ℝ) (t s : ℝ≥0) :
    ProbabilityTheory.covariance
        (scaledInterfaceDisplacement W c β a t) (scaledInterfaceDisplacement W c β a s) P =
      c ^ 2 *
        (∑ i : ι, (β i) ^ 2 *
          (filterRingCov (F i) (-a i) (-a i) + filterRingCov (F i) (a i) (a i) -
            2 * filterRingCov (F i) (-a i) (a i))) * (min t s : ℝ≥0) := by
  classical
  rw [hW.toIsCorrelatedSpatialWienerField.covariance_scaledInterfaceDisplacement_of_correlated]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; rw [filterRingCov_symm (F i) (a i) (-a i)]; ring
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Two-time Brownian covariance of `scaledInterfaceDisplacement`**: when each `F i` is
360-periodic, `cov[Δ(t), Δ(s); P]` equals
`2 * c ^ 2 * (∑ i, (β i) ^ 2 * (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0))`
multiplied by `(min t s : ℝ≥0)`. -/
theorem covariance_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (hper : ∀ i, Function.Periodic (F i) 360) (c : ℝ) (β a : ι → ℝ) (t s : ℝ≥0) :
    ProbabilityTheory.covariance
        (scaledInterfaceDisplacement W c β a t) (scaledInterfaceDisplacement W c β a s) P =
      2 * c ^ 2 *
        (∑ i : ι, (β i) ^ 2 *
          (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0)) * (min t s : ℝ≥0) := by
  rw [hW.covariance_scaledInterfaceDisplacement_raw]
  have hsum : (∑ i : ι, (β i) ^ 2 *
      (filterRingCov (F i) (-a i) (-a i) + filterRingCov (F i) (a i) (a i) -
        2 * filterRingCov (F i) (-a i) (a i))) =
      2 * ∑ i : ι, (β i) ^ 2 *
        (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [filterRingCov_interface_quad_eq (hper i)]; ring
  rw [hsum]; ring

/-- **Exact linear-in-time variance growth of `scaledInterfaceDisplacement`**: when each `F i` is
360-periodic, `Var[scaledInterfaceDisplacement W c β a t; P]` equals
`2 * c ^ 2 * (∑ i, (β i) ^ 2 * (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0)) * t`. -/
theorem variance_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (hper : ∀ i, Function.Periodic (F i) 360) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (scaledInterfaceDisplacement W c β a t) P =
      2 * c ^ 2 *
        (∑ i : ι, (β i) ^ 2 *
          (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0)) * (t : ℝ) := by
  rw [← covariance_self (hW.memLp_two_scaledInterfaceDisplacement c β a t).aemeasurable,
    hW.covariance_scaledInterfaceDisplacement hper, min_self]

/-- **Exact linear-in-time second moment of `scaledInterfaceDisplacement`**: when each `F i` is
360-periodic, `∫ ω, (scaledInterfaceDisplacement W c β a t ω) ^ 2 ∂P` equals
`2 * c ^ 2 * (∑ i, (β i) ^ 2 * (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0)) * t`. -/
theorem integral_sq_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (hper : ∀ i, Function.Periodic (F i) 360) (c : ℝ) (β a : ι → ℝ) (t : ℝ≥0) :
    ∫ ω, (scaledInterfaceDisplacement W c β a t ω) ^ 2 ∂P =
      2 * c ^ 2 *
        (∑ i : ι, (β i) ^ 2 *
          (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0)) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  rw [← variance_of_integral_eq_zero
    (hW.memLp_two_scaledInterfaceDisplacement c β a t).aemeasurable
    (hW.integral_scaledInterfaceDisplacement c β a t),
    hW.variance_scaledInterfaceDisplacement hper]

/-- **Stationary increment variance of `scaledInterfaceDisplacement`**: for `s ≤ t` and
360-periodic filters `F i`, the increment `Δ(t) - Δ(s)` has variance proportional to `t - s`. -/
theorem variance_sub_scaledInterfaceDisplacement (hW : IsSpatiallyFilteredWienerField F W P)
    (hper : ∀ i, Function.Periodic (F i) 360) (c : ℝ) (β a : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    ProbabilityTheory.variance
        (fun ω ↦ scaledInterfaceDisplacement W c β a t ω -
          scaledInterfaceDisplacement W c β a s ω) P =
      2 * c ^ 2 *
        (∑ i : ι, (β i) ^ 2 *
          (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0)) * ((t : ℝ) - (s : ℝ)) := by
  have := hW.isProbabilityMeasure
  have hm_t := hW.memLp_two_scaledInterfaceDisplacement c β a t
  have hm_s := hW.memLp_two_scaledInterfaceDisplacement c β a s
  change ProbabilityTheory.variance
      (scaledInterfaceDisplacement W c β a t - scaledInterfaceDisplacement W c β a s) P = _
  rw [← covariance_self (hm_t.sub hm_s).aemeasurable, covariance_sub_sub hm_t hm_s hm_t hm_s,
    hW.covariance_scaledInterfaceDisplacement hper c β a t t,
    hW.covariance_scaledInterfaceDisplacement hper c β a t s,
    hW.covariance_scaledInterfaceDisplacement hper c β a s t,
    hW.covariance_scaledInterfaceDisplacement hper c β a s s,
    min_self, min_self, min_eq_right hst, min_eq_left hst]
  ring

/-- Strict positivity of the wandering variance at positive time `0 < t` whenever `c ≠ 0` and at
least one population `i₀` has `β i₀ ≠ 0` and `F i₀ (2 * a i₀) ≠ F i₀ 0`. -/
theorem variance_scaledInterfaceDisplacement_pos (hW : IsSpatiallyFilteredWienerField F W P)
    (hcont : ∀ i, Continuous (F i)) (hper : ∀ i, Function.Periodic (F i) 360)
    {c : ℝ} (hc : c ≠ 0) {β a : ι → ℝ} {i₀ : ι} (hβ : β i₀ ≠ 0)
    (hFa : F i₀ (2 * a i₀) ≠ F i₀ 0) {t : ℝ≥0} (ht : 0 < t) :
    0 < ProbabilityTheory.variance (scaledInterfaceDisplacement W c β a t) P := by
  rw [hW.variance_scaledInterfaceDisplacement hper]
  have hterm_pos :
      0 < (β i₀) ^ 2 * (filterRingCov (F i₀) 0 0 - filterRingCov (F i₀) (2 * a i₀) 0) :=
    mul_pos (sq_pos_of_ne_zero hβ) (filterRingCov_sub_two_mul_pos (hcont i₀) (hper i₀) hFa)
  have hsum_pos : 0 < ∑ i : ι,
      (β i) ^ 2 * (filterRingCov (F i) 0 0 - filterRingCov (F i) (2 * a i) 0) :=
    Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (filterRingCov_sub_two_mul_nonneg (hcont i) (hper i) _))
      ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  exact mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hc)) hsum_pos)
    (NNReal.coe_pos.mpr ht)

end IsSpatiallyFilteredWienerField

end InterfaceDisplacement

/-! ### 4. Constructive inhabitation on genuine Wiener path space -/

section ConstructiveInhabitation

private def ringMeasure : Measure ℝ := volume.restrict (Ioc (-180 : ℝ) 180)

private instance instIsFiniteMeasureRingMeasure : IsFiniteMeasure ringMeasure := by
  rw [ringMeasure]
  have : Fact (volume (Ioc (-180 : ℝ) 180) < ⊤) :=
    ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

private abbrev RingL2 : Type := Lp ℝ 2 ringMeasure
private def ringBasisSet : Set RingL2 := (exists_hilbertBasis ℝ RingL2).choose
private def ringBasis : HilbertBasis ringBasisSet ℝ RingL2 :=
  (exists_hilbertBasis ℝ RingL2).choose_spec.choose

private lemma nonempty_ringBasisSet : Nonempty ringBasisSet := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  let f1 : ℝ → ℝ := fun _ ↦ 1
  have hf1 : MemLp f1 2 ringMeasure := memLp_const 1
  let u1 : RingL2 := hf1.toLp f1
  have hzero : inner ℝ u1 u1 = 0 := by rw [← ringBasis.tsum_inner_mul_inner u1 u1]; simp
  have h360 : inner ℝ u1 u1 = 360 := by
    rw [L2.inner_def]
    have hae : (fun z : ℝ ↦ inner ℝ (u1 z) (u1 z)) =ᵐ[ringMeasure] f1 := by
      filter_upwards [hf1.coeFn_toLp] with z hz
      change u1 z * u1 z = 1; rw [hz]; norm_num [f1]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, ringMeasure,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
  linarith

private abbrev SinglePopWienerSpace : Type := ringBasisSet → ℕ → C(unitInterval, ℝ)
private def singlePopWienerMeasure : Measure SinglePopWienerSpace :=
  Measure.infinitePi fun _ : ringBasisSet ↦ ProbabilityTheory.stdWienerInfinitePi

private instance instIsProbabilityMeasureSinglePop :
    IsProbabilityMeasure singlePopWienerMeasure := by
  rw [singlePopWienerMeasure]; infer_instance

private instance instNontrivialSinglePopWienerSpace : Nontrivial SinglePopWienerSpace := by
  have := nonempty_ringBasisSet
  have hC : Nontrivial C(unitInterval, ℝ) :=
    ⟨ContinuousMap.const _ 0, ContinuousMap.const _ 1, fun h ↦
      zero_ne_one (congrArg (fun f : C(unitInterval, ℝ) ↦ f 0) h)⟩
  infer_instance

private def modeCoordProcess (k : ringBasisSet) (t : ℝ≥0) (ω : SinglePopWienerSpace) : ℝ :=
  ProbabilityTheory.gluedWienerProcess t (ω k)

private lemma measurePreserving_eval_singlePop (k : ringBasisSet) :
    MeasurePreserving (fun ω : SinglePopWienerSpace ↦ ω k)
      singlePopWienerMeasure ProbabilityTheory.stdWienerInfinitePi := by
  rw [singlePopWienerMeasure]; exact measurePreserving_eval_infinitePi _ k

private lemma hasLaw_modeCoordProcess (k : ringBasisSet) (t : ℝ≥0) :
    HasLaw (modeCoordProcess k t) (gaussianReal 0 t) singlePopWienerMeasure := by
  have hB : HasLaw (ProbabilityTheory.gluedWienerProcess t) (gaussianReal 0 t)
      ProbabilityTheory.stdWienerInfinitePi := by
    simpa [sub_zero] using ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.hasLaw_eval t
  exact hB.comp (measurePreserving_eval_singlePop k).hasLaw

private lemma memLp_modeCoordProcess (k : ringBasisSet) (t : ℝ≥0) :
    MemLp (modeCoordProcess k t) 2 singlePopWienerMeasure :=
  (hasLaw_modeCoordProcess k t).hasGaussianLaw.memLp_two

private lemma integral_modeCoordProcess (k : ringBasisSet) (t : ℝ≥0) :
    ∫ ω, modeCoordProcess k t ω ∂singlePopWienerMeasure = 0 := by
  rw [(hasLaw_modeCoordProcess k t).integral_eq, integral_id_gaussianReal]

private lemma integral_mul_modeCoordProcess_same (k : ringBasisSet) (t s : ℝ≥0) :
    ∫ ω, modeCoordProcess k t ω * modeCoordProcess k s ω ∂singlePopWienerMeasure =
      (min t s : ℝ≥0) := by
  have hcov := covariance_eq_sub (memLp_modeCoordProcess k t) (memLp_modeCoordProcess k s)
  rw [integral_modeCoordProcess, integral_modeCoordProcess, mul_zero, sub_zero] at hcov
  have hmp := (measurePreserving_eval_singlePop k).hasLaw
  have hcs : ProbabilityTheory.covariance (modeCoordProcess k t) (modeCoordProcess k s)
      singlePopWienerMeasure = (min t s : ℝ≥0) := by
    unfold modeCoordProcess
    rw [hmp.covariance_fun_comp (ProbabilityTheory.measurable_gluedWienerProcess t).aemeasurable
      (ProbabilityTheory.measurable_gluedWienerProcess s).aemeasurable,
      ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.covariance_eval, NNReal.coe_min]
  simpa only [Pi.mul_apply, hcs] using hcov.symm

private lemma integral_mul_modeCoordProcess_ne {k l : ringBasisSet} (hkl : k ≠ l) (t s : ℝ≥0) :
    ∫ ω, modeCoordProcess k t ω * modeCoordProcess l s ω ∂singlePopWienerMeasure = 0 := by
  have hcov := covariance_eq_sub (memLp_modeCoordProcess k t) (memLp_modeCoordProcess l s)
  rw [integral_modeCoordProcess, integral_modeCoordProcess, mul_zero, sub_zero] at hcov
  have hind : IndepFun (modeCoordProcess k t) (modeCoordProcess l s) singlePopWienerMeasure := by
    rw [singlePopWienerMeasure]
    exact ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ringBasisSet ↦ ProbabilityTheory.stdWienerInfinitePi)).indepFun hkl).comp
      (ProbabilityTheory.measurable_gluedWienerProcess t)
      (ProbabilityTheory.measurable_gluedWienerProcess s)
  simpa only [Pi.mul_apply, hind.covariance_eq_zero (memLp_modeCoordProcess k t)
    (memLp_modeCoordProcess l s)] using hcov.symm

private def unitModeLp (t : ℝ≥0) (k : ringBasisSet) : Lp ℝ 2 singlePopWienerMeasure :=
  ((memLp_modeCoordProcess k t).const_mul (1 / √(t : ℝ))).toLp
    (fun ω ↦ (1 / √(t : ℝ)) * modeCoordProcess k t ω)

private lemma coeFn_unitModeLp (t : ℝ≥0) (k : ringBasisSet) :
    (unitModeLp t k : SinglePopWienerSpace → ℝ) =ᵐ[singlePopWienerMeasure]
      fun ω ↦ (1 / √(t : ℝ)) * modeCoordProcess k t ω :=
  ((memLp_modeCoordProcess k t).const_mul (1 / √(t : ℝ))).coeFn_toLp

private lemma orthonormal_unitModeLp {t : ℝ≥0} (ht : t ≠ 0) :
    Orthonormal ℝ (unitModeLp t) := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [orthonormal_iff_ite]; intro k l; rw [L2.inner_def]
  have hae : (fun ω ↦ inner ℝ (unitModeLp t k ω) (unitModeLp t l ω)) =ᵐ[
      singlePopWienerMeasure]
      fun ω ↦ (1 / (t : ℝ)) * (modeCoordProcess k t ω * modeCoordProcess l t ω) := by
    filter_upwards [coeFn_unitModeLp t k, coeFn_unitModeLp t l] with ω hk hl
    change unitModeLp t l ω * unitModeLp t k ω = _; rw [hk, hl]
    have hsq : (1 / √(t : ℝ)) * (1 / √(t : ℝ)) = 1 / (t : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt ht_pos.le]
    calc (1 / √(t : ℝ)) * modeCoordProcess l t ω * ((1 / √(t : ℝ)) * modeCoordProcess k t ω)
        = ((1 / √(t : ℝ)) * (1 / √(t : ℝ))) *
            (modeCoordProcess k t ω * modeCoordProcess l t ω) := by ring
      _ = (1 / (t : ℝ)) * (modeCoordProcess k t ω * modeCoordProcess l t ω) := by rw [hsq]
  rw [integral_congr_ae hae, integral_const_mul]
  split_ifs with hkl
  · subst hkl
    rw [integral_mul_modeCoordProcess_same, min_self, one_div, inv_mul_cancel₀ ht_pos.ne']
  · rw [integral_mul_modeCoordProcess_ne hkl, mul_zero]

private lemma memLp_shift_ringMeasure {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    MemLp (fun z : ℝ ↦ f (x - z)) 2 ringMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.comp (continuous_const.sub continuous_id)).continuousOn
  refine MemLp.of_bound (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable C ?_
  rw [ringMeasure, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun z hz ↦ hC z (Ioc_subset_Icc_self hz)

private def shiftRingVec {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : RingL2 :=
  (memLp_shift_ringMeasure hf x).toLp (fun z : ℝ ↦ f (x - z))

private lemma inner_shiftRingVec_eq_filterRingCrossCov {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x y : ℝ) :
    inner ℝ (shiftRingVec hf x) (shiftRingVec hg y) = filterRingCrossCov f g x y := by
  rw [shiftRingVec, shiftRingVec, L2.inner_def]
  have hae : (fun z : ℝ ↦
      inner ℝ ((memLp_shift_ringMeasure hf x).toLp (fun z ↦ f (x - z)) z)
        ((memLp_shift_ringMeasure hg y).toLp (fun z ↦ g (y - z)) z)) =ᵐ[ringMeasure]
      fun z : ℝ ↦ f (x - z) * g (y - z) := by
    filter_upwards [(memLp_shift_ringMeasure hf x).coeFn_toLp,
      (memLp_shift_ringMeasure hg y).coeFn_toLp] with z hzx hzy
    simp [hzx, hzy, mul_comm]
  rw [integral_congr_ae hae, filterRingCrossCov_def,
    intervalIntegral.integral_of_le (by norm_num : (-180 : ℝ) ≤ 180), ringMeasure]

private def singlePopFieldLp {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    Lp ℝ 2 singlePopWienerMeasure :=
  if ht : t = 0 then 0
  else (orthonormal_unitModeLp ht).orthogonalFamily.linearIsometry
    (√(t : ℝ) • ringBasis.repr (shiftRingVec hf x))

private def singlePopField {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0)
    (ω : SinglePopWienerSpace) : ℝ :=
  if t = 0 then 0 else (singlePopFieldLp hf x t : SinglePopWienerSpace → ℝ) ω

private lemma measurable_singlePopField {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    Measurable (singlePopField hf x t) := by
  unfold singlePopField
  split_ifs
  · exact measurable_const
  · exact (Lp.stronglyMeasurable (singlePopFieldLp hf x t)).measurable

private lemma coeFn_singlePopField_ae {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    singlePopField hf x t =ᵐ[singlePopWienerMeasure]
      (singlePopFieldLp hf x t : SinglePopWienerSpace → ℝ) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : singlePopFieldLp hf x 0 = 0 := by simp [singlePopFieldLp]
    have hzero : singlePopField hf x 0 = (0 : SinglePopWienerSpace → ℝ) := by
      ext ω; simp [singlePopField]
    rw [h0, hzero]; exact (Lp.coeFn_zero ℝ 2 singlePopWienerMeasure).symm
  · exact Eventually.of_forall fun ω ↦ by simp [singlePopField, ht]

private lemma memLp_singlePopField {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    MemLp (singlePopField hf x t) 2 singlePopWienerMeasure :=
  (Lp.memLp (singlePopFieldLp hf x t)).ae_eq (coeFn_singlePopField_ae hf x t).symm

private lemma hasSum_singlePopFieldLp {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) {t : ℝ≥0}
    (ht : t ≠ 0) :
    HasSum
      (fun k : ringBasisSet ↦
        ringBasis.repr (shiftRingVec hf x) k •
          ((memLp_modeCoordProcess k t).toLp (modeCoordProcess k t)))
      (singlePopFieldLp hf x t) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hraw := (orthonormal_unitModeLp ht).orthogonalFamily.hasSum_linearIsometry
    (√(t : ℝ) • ringBasis.repr (shiftRingVec hf x))
  have hdef : singlePopFieldLp hf x t =
      (orthonormal_unitModeLp ht).orthogonalFamily.linearIsometry
        (√(t : ℝ) • ringBasis.repr (shiftRingVec hf x)) := by simp [singlePopFieldLp, ht]
  rw [hdef]
  refine hraw.congr_fun fun k ↦ ?_
  simp only [LinearIsometry.toSpanSingleton_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (ringBasis.repr (shiftRingVec hf x) k)
      ((memLp_modeCoordProcess k t).toLp (modeCoordProcess k t)),
    (memLp_modeCoordProcess k t).coeFn_toLp,
    Lp.coeFn_smul (√(t : ℝ) * ringBasis.repr (shiftRingVec hf x) k) (unitModeLp t k),
    coeFn_unitModeLp t k] with ω hs1 hm hs2 hu
  rw [hs1, Pi.smul_apply, smul_eq_mul, hm, hs2, Pi.smul_apply, smul_eq_mul, hu]
  have hsqrt : √(t : ℝ) * (1 / √(t : ℝ)) = 1 := mul_one_div_cancel (Real.sqrt_ne_zero'.mpr ht_pos)
  calc
    ringBasis.repr (shiftRingVec hf x) k * modeCoordProcess k t ω
        = (√(t : ℝ) * (1 / √(t : ℝ))) *
            (ringBasis.repr (shiftRingVec hf x) k * modeCoordProcess k t ω) := by
          rw [hsqrt, one_mul]
    _ = √(t : ℝ) * ringBasis.repr (shiftRingVec hf x) k *
          (1 / √(t : ℝ) * modeCoordProcess k t ω) := by ring

private lemma integral_singlePopField {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    ∫ ω, singlePopField hf x t ω ∂singlePopWienerMeasure = 0 := by
  let c1 : SinglePopWienerSpace → ℝ := fun _ ↦ 1
  have hc1 : MemLp c1 2 singlePopWienerMeasure := memLp_const 1
  let oneLp : Lp ℝ 2 singlePopWienerMeasure := hc1.toLp c1
  have hinner_one : ∀ u : Lp ℝ 2 singlePopWienerMeasure,
      inner ℝ oneLp u = ∫ ω, u ω ∂singlePopWienerMeasure := fun u ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hc1.coeFn_toLp] with ω h1
    change u ω * oneLp ω = u ω; rw [h1]; simp [c1]
  rw [integral_congr_ae (coeFn_singlePopField_ae hf x t), ← hinner_one]
  by_cases ht : t = 0
  · subst ht; simp [singlePopFieldLp]
  · have hsum := (hasSum_singlePopFieldLp hf x ht).mapL (innerSL ℝ oneLp)
    have hterm_zero : ∀ k : ringBasisSet,
        innerSL ℝ oneLp
          (ringBasis.repr (shiftRingVec hf x) k •
            (memLp_modeCoordProcess k t).toLp (modeCoordProcess k t)) = 0 := fun k ↦ by
      rw [innerSL_apply_apply, inner_smul_right, hinner_one,
        integral_congr_ae (memLp_modeCoordProcess k t).coeFn_toLp,
        integral_modeCoordProcess, mul_zero]
    simp_rw [hterm_zero] at hsum
    exact hsum.unique hasSum_zero

private lemma inner_modeCoordProcess_toLp (k l : ringBasisSet) (t s : ℝ≥0) :
    inner ℝ ((memLp_modeCoordProcess k t).toLp (modeCoordProcess k t))
        ((memLp_modeCoordProcess l s).toLp (modeCoordProcess l s)) =
      ∫ ω, modeCoordProcess k t ω * modeCoordProcess l s ω ∂singlePopWienerMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_modeCoordProcess k t).coeFn_toLp,
    (memLp_modeCoordProcess l s).coeFn_toLp] with ω ht' hs'
  simp [ht', hs', mul_comm]

private lemma integral_mul_singlePopField {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x y : ℝ) (t s : ℝ≥0) :
    ∫ ω, singlePopField hf x t ω * singlePopField hg y s ω ∂singlePopWienerMeasure =
      filterRingCrossCov f g x y * (min t s : ℝ≥0) := by
  classical
  by_cases ht : t = 0
  · subst ht; simp [singlePopField]
  by_cases hs : s = 0
  · subst hs; simp [singlePopField]
  have hinner : ∫ ω, singlePopField hf x t ω * singlePopField hg y s ω ∂singlePopWienerMeasure =
      inner ℝ (singlePopFieldLp hf x t) (singlePopFieldLp hg y s) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_singlePopField_ae hf x t, coeFn_singlePopField_ae hg y s] with ω hxt hys
    simp [hxt, hys, mul_comm]
  rw [hinner]
  have hlim_lhs : HasSum
      (fun k : ringBasisSet ↦
        (inner ℝ (shiftRingVec hf x) (ringBasis k) *
          inner ℝ (ringBasis k) (shiftRingVec hg y)) * ((min t s : ℝ≥0) : ℝ))
      (inner ℝ (singlePopFieldLp hf x t) (singlePopFieldLp hg y s)) := by
    have hraw := Tendsto.inner (𝕜 := ℝ) (hasSum_singlePopFieldLp hf x ht)
      (hasSum_singlePopFieldLp hg y hs)
    rw [HasSum, SummationFilter.unconditional_filter]
    refine hraw.congr fun S ↦ ?_
    rw [sum_inner]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, inner_modeCoordProcess_toLp,
        integral_mul_modeCoordProcess_same, ringBasis.repr_apply_apply, ringBasis.repr_apply_apply,
        real_inner_comm (ringBasis k) (shiftRingVec hf x)]
      simp [mul_assoc]
    · intro l _ hlk
      rw [inner_smul_left, inner_smul_right, inner_modeCoordProcess_toLp,
        integral_mul_modeCoordProcess_ne hlk.symm]; simp
    · intro hk'; exact (hk' hk).elim
  have hparseval : HasSum
      (fun k : ringBasisSet ↦
        (inner ℝ (shiftRingVec hf x) (ringBasis k) *
          inner ℝ (ringBasis k) (shiftRingVec hg y)) * ((min t s : ℝ≥0) : ℝ))
      (filterRingCrossCov f g x y * (min t s : ℝ≥0)) := by
    rw [← inner_shiftRingVec_eq_filterRingCrossCov hf hg]
    exact (ringBasis.hasSum_inner_mul_inner (shiftRingVec hf x) (shiftRingVec hg y)).mul_right _
  exact hlim_lhs.unique hparseval

private lemma covariance_singlePopField {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x y : ℝ) (t s : ℝ≥0) :
    ProbabilityTheory.covariance (singlePopField hf x t) (singlePopField hg y s)
        singlePopWienerMeasure =
      filterRingCrossCov f g x y * (min t s : ℝ≥0) := by
  rw [covariance_eq_sub (memLp_singlePopField hf x t) (memLp_singlePopField hg y s),
    integral_singlePopField, integral_singlePopField, mul_zero, sub_zero]
  simpa only [Pi.mul_apply] using integral_mul_singlePopField hf hg x y t s

private abbrev SpatialWienerSpace (ι : Type u) : Type u := Option ι → SinglePopWienerSpace

private def spatialWienerMeasure (ι : Type u) : Measure (SpatialWienerSpace ι) :=
  Measure.infinitePi fun _ : Option ι ↦ singlePopWienerMeasure

private instance instIsProbabilityMeasureSpatialWienerMeasure (ι : Type u) :
    IsProbabilityMeasure (spatialWienerMeasure ι) := by
  rw [spatialWienerMeasure]; infer_instance

private def spatialWienerField {ι : Type u} {F : ι → ℝ → ℝ} (hF : ∀ i, Continuous (F i))
    (i : ι) (x : ℝ) (t : ℝ≥0) (ω : SpatialWienerSpace ι) : ℝ :=
  singlePopField (hF i) x t (ω (some i))

private lemma measurePreserving_eval_spatialWienerMeasure {ι : Type u} (o : Option ι) :
    MeasurePreserving (fun ω : SpatialWienerSpace ι ↦ ω o)
      (spatialWienerMeasure ι) singlePopWienerMeasure := by
  rw [spatialWienerMeasure]; exact measurePreserving_eval_infinitePi _ o

private lemma iIndepFun_spatialWienerField_evalFinset {ι : Type u} {F : ι → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (S : Finset (ℝ × ℝ≥0)) :
    iIndepFun
      (fun (i : ι) (ω : SpatialWienerSpace ι) (p : S) ↦ spatialWienerField hF i p.1.1 p.1.2 ω)
      (spatialWienerMeasure ι) := by
  rw [spatialWienerMeasure]
  have hbase : iIndepFun (fun (i : ι) (ω : SpatialWienerSpace ι) ↦ ω (some i))
      (Measure.infinitePi fun _ : Option ι ↦ singlePopWienerMeasure) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Option ι ↦ singlePopWienerMeasure)).precomp (Option.some_injective ι)
  exact hbase.comp
    (fun i ω₁ (p : S) ↦ singlePopField (hF i) p.1.1 p.1.2 ω₁)
    (fun i ↦ Measurable.of_eval fun p ↦ measurable_singlePopField (hF i) p.1.1 p.1.2)

private lemma integral_comp_eval_spatialWienerMeasure {ι : Type u} (o : Option ι)
    {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    ∫ ω, singlePopField hf x t (ω o) ∂spatialWienerMeasure ι = 0 := by
  have hmp := measurePreserving_eval_spatialWienerMeasure (ι := ι) o
  have hmap := integral_map (μ := spatialWienerMeasure ι) (measurable_pi_apply o).aemeasurable
    (measurable_singlePopField hf x t).aestronglyMeasurable
  rw [hmp.map_eq, integral_singlePopField] at hmap
  exact hmap.symm

private lemma isSpatiallyFilteredWienerField_spatialWienerField {ι : Type u} {F : ι → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    IsSpatiallyFilteredWienerField F (spatialWienerField hF) (spatialWienerMeasure ι) where
  isProbabilityMeasure := inferInstance
  memLp_two i x t :=
    (memLp_singlePopField (hF i) x t).comp_measurePreserving
      (measurePreserving_eval_spatialWienerMeasure (some i))
  eval_zero_ae _ _ := Eventually.of_forall fun _ ↦ by simp [spatialWienerField, singlePopField]
  integral_eq_zero i x t := integral_comp_eval_spatialWienerMeasure (some i) (hF i) x t
  covariance_same i x y t s := by
    have hlaw := (measurePreserving_eval_spatialWienerMeasure (ι := ι) (some i)).hasLaw
    unfold spatialWienerField
    rw [hlaw.covariance_fun_comp (measurable_singlePopField (hF i) x t).aemeasurable
      (measurable_singlePopField (hF i) y s).aemeasurable,
      covariance_singlePopField (hF i) (hF i), filterRingCrossCov_self]
  covariance_ne {i j} hij x y t s := by
    have hind : IndepFun (spatialWienerField hF i x t) (spatialWienerField hF j y s)
        (spatialWienerMeasure ι) := by
      rw [spatialWienerMeasure]
      exact ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : Option ι ↦ singlePopWienerMeasure)).indepFun
          (fun h ↦ hij (Option.some_injective ι h))).comp
        (measurable_singlePopField (hF i) x t) (measurable_singlePopField (hF j) y s)
    exact hind.covariance_eq_zero
      ((memLp_singlePopField (hF i) x t).comp_measurePreserving
        (measurePreserving_eval_spatialWienerMeasure (some i)))
      ((memLp_singlePopField (hF j) y s).comp_measurePreserving
        (measurePreserving_eval_spatialWienerMeasure (some j)))

/-- **Constructive inhabitation theorem for spatially filtered Wiener random fields with
finite-dimensional population independence**: for any index type `ι` and any family of continuous
spatial filters `F : ι → ℝ → ℝ`, there exist a nontrivial measurable space `Ω`, a probability
measure `P` on `Ω`, and a measurable process `W : ι → ℝ → ℝ≥0 → Ω → ℝ` vanishing identically at
`t = 0` whose finite-dimensional marginals are mutually independent across `i : ι` and which
satisfies `IsSpatiallyFilteredWienerField F W P`. -/
theorem exists_indep_isSpatiallyFilteredWienerField {ι : Type u} {F : ι → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (W : ι → ℝ → ℝ≥0 → Ω → ℝ),
      (∀ i x ω, W i x 0 ω = 0) ∧ (∀ i x t, @Measurable Ω ℝ mΩ _ (W i x t)) ∧
      (∀ S : Finset (ℝ × ℝ≥0),
        @iIndepFun Ω ι mΩ _ _ (fun i ω (p : S) ↦ W i p.1.1 p.1.2 ω) P) ∧
      @IsSpatiallyFilteredWienerField ι Ω mΩ F W P :=
  ⟨SpatialWienerSpace ι, inferInstance, inferInstance, spatialWienerMeasure ι,
    spatialWienerField hF, fun _ _ _ ↦ by simp [spatialWienerField, singlePopField],
    fun i x t ↦ (measurable_singlePopField (hF i) x t).comp (measurable_pi_apply (some i)),
    iIndepFun_spatialWienerField_evalFinset hF,
    isSpatiallyFilteredWienerField_spatialWienerField hF⟩

/-- **Constructive inhabitation theorem for spatially filtered Wiener random fields**:
for any index type `ι` and any family of continuous spatial filters `F : ι → ℝ → ℝ`, there exist
a nontrivial measurable space `Ω`, a probability measure `P` on `Ω`, and a process
`W : ι → ℝ → ℝ≥0 → Ω → ℝ` vanishing identically at `t = 0` that satisfies
`IsSpatiallyFilteredWienerField F W P`. -/
theorem exists_isSpatiallyFilteredWienerField {ι : Type u} {F : ι → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (W : ι → ℝ → ℝ≥0 → Ω → ℝ),
      (∀ i x ω, W i x 0 ω = 0) ∧ @IsSpatiallyFilteredWienerField ι Ω mΩ F W P := by
  obtain ⟨Ω, mΩ, hΩ, P, W, hW0, _, _, hW⟩ := exists_indep_isSpatiallyFilteredWienerField hF
  exact ⟨Ω, mΩ, hΩ, P, W, hW0, hW⟩

/-- **Constructive inhabitation theorem for correlated multi-population Wiener fields**:
for any index type `ι` and any family of continuous spatial filters `F : ι → ℝ → ℝ`, driving all
populations by a common underlying spatial Wiener sheet yields a nontrivial probability space
`(Ω, P)` and process `W` vanishing identically at `t = 0` that satisfies
`IsCorrelatedSpatialWienerField (fun i j ↦ filterRingCrossCov (F i) (F j)) W P`. -/
theorem exists_isCorrelatedSpatialWienerField {ι : Type u} {F : ι → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (W : ι → ℝ → ℝ≥0 → Ω → ℝ),
      (∀ i x ω, W i x 0 ω = 0) ∧
      @IsCorrelatedSpatialWienerField ι Ω mΩ
        (fun i j ↦ filterRingCrossCov (F i) (F j)) W P := by
  refine ⟨SpatialWienerSpace ι, inferInstance, inferInstance, spatialWienerMeasure ι,
    fun i x t ω ↦ singlePopField (hF i) x t (ω none),
    fun _ _ _ ↦ by simp [singlePopField], ?_⟩
  refine
    { isProbabilityMeasure := inferInstance
      memLp_two := fun i x t ↦
        (memLp_singlePopField (hF i) x t).comp_measurePreserving
          (measurePreserving_eval_spatialWienerMeasure none)
      eval_zero_ae := fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp [singlePopField]
      integral_eq_zero := fun i x t ↦ integral_comp_eval_spatialWienerMeasure none (hF i) x t
      covariance_eval := fun i j x y t s ↦ ?_ }
  have hlaw := (measurePreserving_eval_spatialWienerMeasure (ι := ι) none).hasLaw
  rw [hlaw.covariance_fun_comp (measurable_singlePopField (hF i) x t).aemeasurable
    (measurable_singlePopField (hF j) y s).aemeasurable,
    covariance_singlePopField (hF i) (hF j)]

/-- **Three-population cosine-exponential (von Mises) benchmark**: on `Fin 3` (representing the
E, PV, and SST subpopulations) with unnormalized von Mises filter
`x ↦ exp (cos (x * π / 180))`, half-widths `(45, 30, 60)` degrees, unit excitatory interface
weight `β 0 = 1`, nonzero scaling `c ≠ 0`, and positive time `0 < t`, there exists a `[Nontrivial]`
probability space carrying a spatially filtered Wiener field whose scaled interface displacement
starts identically at `0`, has zero mean, and has strictly positive variance. -/
theorem threePop_vonMises_spatialWiener_benchmark
    (β : Fin 3 → ℝ) (hβ0 : β 0 = 1) {c : ℝ} (hc : c ≠ 0) {t : ℝ≥0} (ht : 0 < t) :
    let F : Fin 3 → ℝ → ℝ := fun _ x ↦ Real.exp (Real.cos (x * Real.pi / 180))
    let a : Fin 3 → ℝ := ![45, 30, 60]
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (W : Fin 3 → ℝ → ℝ≥0 → Ω → ℝ),
      (∀ i x ω, W i x 0 ω = 0) ∧
      @IsSpatiallyFilteredWienerField (Fin 3) Ω mΩ F W P ∧
      (@integral Ω ℝ _ _ mΩ P (scaledInterfaceDisplacement W c β a t) = 0) ∧
      0 < @ProbabilityTheory.variance Ω mΩ (scaledInterfaceDisplacement W c β a t) P := by
  intro F a
  have hcont : ∀ i : Fin 3, Continuous (F i) := fun _ ↦
    Real.continuous_exp.comp
      (Real.continuous_cos.comp ((continuous_id.mul continuous_const).div_const 180))
  have hper : ∀ i : Fin 3, Function.Periodic (F i) 360 := fun _ x ↦ by
    dsimp only [F]
    rw [show (x + 360) * Real.pi / 180 = x * Real.pi / 180 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  obtain ⟨Ω, mΩ, hΩ, P, W, hW0, hW⟩ := exists_isSpatiallyFilteredWienerField hcont
  have hFa0 : F 0 (2 * a 0) ≠ F 0 0 := by
    dsimp only [F, a]; simp only [Matrix.cons_val_zero]
    rw [show (2 : ℝ) * 45 * Real.pi / 180 = Real.pi / 2 by ring,
      show (0 : ℝ) * Real.pi / 180 = 0 by ring, Real.cos_pi_div_two, Real.cos_zero]
    exact ne_of_lt (Real.exp_lt_exp.mpr zero_lt_one)
  refine ⟨Ω, mΩ, hΩ, P, W, hW0, hW, hW.integral_scaledInterfaceDisplacement c β a t, ?_⟩
  exact hW.variance_scaledInterfaceDisplacement_pos hcont hper hc
    (by rw [hβ0]; exact one_ne_zero) hFa0 ht

end ConstructiveInhabitation

end Papers.arxiv_2609_13074
