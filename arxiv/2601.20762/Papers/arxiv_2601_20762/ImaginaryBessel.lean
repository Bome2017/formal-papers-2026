module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Macdonald Functions of Purely Imaginary Order

Self-contained Schläfli-integral definition and analytic properties of Macdonald's modified Bessel
function of purely imaginary order $K_{ir}(y)$ (`besselKImag r y`), built on `Real.besselK` from
`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind` for the exterior radial analysis
of G. Basti, D. Ferretti, and A. Teta, *A Zero-Range Model for the Efimov Effect in the
Born-Oppenheimer Approximation* (`arXiv:2601.20762v1`, Section 3).

## Main declarations

* `besselKImag`, `besselKImag_def`, `besselKImag_zero_left`, `besselKImag_neg_left`:
  Schläfli's cosine integral $K_{ir}(y) = \int_0^\infty e^{-y \cosh t} \cos(r t)\,dt$, order-zero
  identification $K_0(y)$, and evenness in the order $r$.
* `integrableOn_exp_neg_mul_cosh_mul_cos`, `abs_besselKImag_le_besselK_zero`,
  `besselK_zero_le_sqrt_pi_div_two_mul_exp_neg`, `abs_sqrt_mul_besselKImag_mul_le`:
  integrability for $y > 0$, domination $|K_{ir}(y)| \le K_0(y)$, and the Gaussian exponential
  decay bound $K_0(y) \le \sqrt{\pi / (2y)}\,e^{-y}$.
* `hasDerivAt_besselKImag`, `hasDerivAt_deriv_besselKImag`, `contDiffOn_besselKImag_Ioi`,
  `continuousOn_besselKImag_Ioi`: parametric differentiation of all orders and $C^\infty$
  regularity on $(0, \infty)$.
* `sq_mul_deriv_deriv_besselKImag_add`, `sq_mul_deriv_deriv_sqrt_mul_besselKImag`:
  imaginary-order modified Bessel differential equation and transformed radial exterior ODE for
  $y \mapsto \sqrt{y}\,K_{ir}(cy)$.
* `exists_besselKImag_pos_of_large`, `exists_pos_besselKImag_mul_ne_zero`: large-argument
  asymptotic positivity via dominated convergence and non-vanishing witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Real Topology

namespace Papers.arxiv_2601_20762

/-! ### Definition, Symmetry, Integrability, and Exponential Decay -/

/-- Macdonald's modified Bessel function of purely imaginary order
$K_{ir}(y) = \int_0^\infty e^{-y \cosh t} \cos(r t)\,dt$ (Schläfli's cosine integral). -/
@[pp_nodot]
def besselKImag (r y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cos (r * t)

/-- Unfolds `besselKImag` to Schläfli's integral on `(0, ∞)`. -/
theorem besselKImag_def (r y : ℝ) :
    besselKImag r y = ∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cos (r * t) := by
  rfl

/-- At order zero, `besselKImag 0 y` agrees with `Real.besselK 0 y`. -/
theorem besselKImag_zero_left (y : ℝ) : besselKImag 0 y = Real.besselK 0 y := by
  simp only [besselKImag_def, Real.besselK_def, zero_mul, Real.cos_zero, Real.cosh_zero]

/-- Evenness in the imaginary order: `besselKImag (-r) y = besselKImag r y`. -/
@[simp, grind =]
theorem besselKImag_neg_left (r y : ℝ) : besselKImag (-r) y = besselKImag r y := by
  simp only [besselKImag_def, neg_mul, Real.cos_neg]

private lemma one_le_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

private lemma one_add_sq_div_two_le_cosh_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hsinh : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := by
    let f₁ : ℝ → ℝ := fun x ↦ Real.sinh x - x
    have hf₁_mono : Monotone f₁ := by
      refine monotone_of_deriv_nonneg (by fun_prop) fun x ↦ ?_
      have hd : HasDerivAt f₁ (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [one_le_cosh x]
    intro u hu
    have h0 := hf₁_mono hu
    dsimp [f₁] at h0
    linarith [Real.sinh_zero]
  let f₂ : ℝ → ℝ := fun x ↦ Real.cosh x - (1 + x ^ 2 / 2)
  have hf₂_mono : MonotoneOn f₂ (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have hd : HasDerivAt f₂ (Real.sinh x - x) x := by
      have hsq : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).const_add 1
      exact (Real.hasDerivAt_cosh x).sub hsq
    rw [hd.deriv]
    linarith [hsinh x hx0]
  have h0 := hf₂_mono self_mem_Ici ht ht
  dsimp [f₂] at h0
  linarith [Real.cosh_zero]

private lemma one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  rcases le_or_gt 0 t with ht | ht
  · exact one_add_sq_div_two_le_cosh_nonneg ht
  · have h := one_add_sq_div_two_le_cosh_nonneg (by linarith : 0 ≤ -t)
    simpa [Real.cosh_neg] using h

private lemma exp_abs_le_two_mul_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
  · rw [abs_of_neg hu]; linarith [Real.exp_pos u]

private lemma cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
  · rw [abs_of_neg ht]
    linarith [Real.exp_le_exp.mpr (by linarith : t ≤ -t)]

private def schlafliDerivIntegrand (n : ℕ) (r y t : ℝ) : ℝ :=
  (-Real.cosh t) ^ n * Real.exp (-y * Real.cosh t) * Real.cos (r * t)

private lemma continuous_schlafliDerivIntegrand (n : ℕ) (r y : ℝ) :
    Continuous (schlafliDerivIntegrand n r y) := by
  unfold schlafliDerivIntegrand
  fun_prop

private lemma norm_schlafliDerivIntegrand_le (n : ℕ) (r y t : ℝ) :
    ‖schlafliDerivIntegrand n r y t‖ ≤
      2 * (Real.exp (-y * Real.cosh t) * Real.cosh ((n : ℝ) * t)) := by
  rw [schlafliDerivIntegrand, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_of_pos (Real.cosh_pos t), abs_of_pos (Real.exp_pos _)]
  have h1 : Real.cosh t ^ n * Real.exp (-y * Real.cosh t) * |Real.cos (r * t)| ≤
      Real.cosh t ^ n * Real.exp (-y * Real.cosh t) :=
    mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hpow : Real.cosh t ^ n ≤ 2 * Real.cosh ((n : ℝ) * t) := by
    calc Real.cosh t ^ n ≤ (Real.exp |t|) ^ n :=
          pow_le_pow_left₀ (Real.cosh_pos t).le (cosh_le_exp_abs t) n
      _ = Real.exp ((n : ℝ) * |t|) := by rw [← Real.exp_nat_mul]
      _ = Real.exp |(n : ℝ) * t| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      _ ≤ 2 * Real.cosh ((n : ℝ) * t) := exp_abs_le_two_mul_cosh ((n : ℝ) * t)
  calc Real.cosh t ^ n * Real.exp (-y * Real.cosh t) * |Real.cos (r * t)|
      ≤ Real.cosh t ^ n * Real.exp (-y * Real.cosh t) := h1
    _ ≤ (2 * Real.cosh ((n : ℝ) * t)) * Real.exp (-y * Real.cosh t) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = 2 * (Real.exp (-y * Real.cosh t) * Real.cosh ((n : ℝ) * t)) := by ring

private lemma integrableOn_schlafliDerivIntegrand (n : ℕ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (schlafliDerivIntegrand n r y) (Ioi 0) := by
  refine ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh n hy).const_mul 2).mono' ?_ ?_
  · exact (continuous_schlafliDerivIntegrand n r y).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ norm_schlafliDerivIntegrand_le n r y t

/-- Integrability of Schläfli's cosine integrand `t ↦ exp (-y * cosh t) * cos (r * t)` on
`(0, ∞)` whenever `0 < y`. -/
theorem integrableOn_exp_neg_mul_cosh_mul_cos {r y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-y * Real.cosh t) * Real.cos (r * t)) (Ioi 0) := by
  refine (integrableOn_schlafliDerivIntegrand 0 r hy).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [schlafliDerivIntegrand]

/-- Domination by the order-zero Macdonald function: `|besselKImag r y| ≤ Real.besselK 0 y` for
`0 < y`. -/
theorem abs_besselKImag_le_besselK_zero (r : ℝ) {y : ℝ} (hy : 0 < y) :
    |besselKImag r y| ≤ Real.besselK 0 y := by
  rw [besselKImag_def, Real.besselK_def]
  calc |∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cos (r * t)|
      ≤ ∫ t in Ioi (0 : ℝ), |Real.exp (-y * Real.cosh t) * Real.cos (r * t)| := by
        simp_rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cosh (0 * t) := by
        refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cos hy).abs
          (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hy) measurableSet_Ioi fun t _ ↦ ?_
        rw [zero_mul, Real.cosh_zero, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Gaussian exponential upper bound `K_0(y) ≤ √(π / (2 * y)) * exp (-y)` for `0 < y`. -/
theorem besselK_zero_le_sqrt_pi_div_two_mul_exp_neg {y : ℝ} (hy : 0 < y) :
    Real.besselK 0 y ≤ Real.sqrt (Real.pi / (2 * y)) * Real.exp (-y) := by
  have hy2 : 0 < y / 2 := half_pos hy
  have hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-y) * Real.exp (-(y / 2) * t ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hy2).integrableOn).const_mul (Real.exp (-y))
  rw [Real.besselK_def]
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cosh (0 * t)
      ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-y) * Real.exp (-(y / 2) * t ^ 2) := by
        refine setIntegral_mono_on (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hy)
          hg_int measurableSet_Ioi fun t _ ↦ ?_
        rw [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [one_add_sq_div_two_le_cosh t]
    _ = Real.exp (-y) * ∫ t in Ioi (0 : ℝ), Real.exp (-(y / 2) * t ^ 2) := integral_const_mul _ _
    _ = Real.exp (-y) * (Real.sqrt (Real.pi / (y / 2)) / 2) := by
        rw [integral_gaussian_Ioi]
    _ = Real.sqrt (Real.pi / (2 * y)) * Real.exp (-y) := by
        have hsq : Real.sqrt (Real.pi / (y / 2)) / 2 = Real.sqrt (Real.pi / (2 * y)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.pi / (y / 2)) / 2),
            Real.sqrt_inj (by positivity) (by positivity), div_pow,
            Real.sq_sqrt (by positivity)]
          field_simp [hy.ne']
        rw [hsq, mul_comm]

/-- Exponential decay bound for the scaled exterior function `√y * K_{ir}(c * y)` when `0 < c`
and `0 < y`. -/
theorem abs_sqrt_mul_besselKImag_mul_le (r c : ℝ) {y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    |Real.sqrt y * besselKImag r (c * y)| ≤ Real.sqrt (Real.pi / (2 * c)) * Real.exp (-c * y) := by
  have hcy : 0 < c * y := mul_pos hc hy
  have h1 : |Real.sqrt y * besselKImag r (c * y)| ≤ Real.sqrt y * Real.besselK 0 (c * y) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)]
    exact mul_le_mul_of_nonneg_left (abs_besselKImag_le_besselK_zero r hcy) (Real.sqrt_nonneg y)
  have h2 : Real.sqrt y * Real.besselK 0 (c * y) ≤
      Real.sqrt y * (Real.sqrt (Real.pi / (2 * (c * y))) * Real.exp (-c * y)) := by
    have hb := besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hcy
    rw [← neg_mul] at hb
    exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg y)
  have hsqrt :
      Real.sqrt y * Real.sqrt (Real.pi / (2 * (c * y))) = Real.sqrt (Real.pi / (2 * c)) := by
    rw [← Real.sqrt_mul hy.le]
    congr 1
    field_simp [hy.ne', hc.ne']
  calc |Real.sqrt y * besselKImag r (c * y)|
      ≤ Real.sqrt y * Real.besselK 0 (c * y) := h1
    _ ≤ Real.sqrt y * (Real.sqrt (Real.pi / (2 * (c * y))) * Real.exp (-c * y)) := h2
    _ = (Real.sqrt y * Real.sqrt (Real.pi / (2 * (c * y)))) * Real.exp (-c * y) := by ring
    _ = Real.sqrt (Real.pi / (2 * c)) * Real.exp (-c * y) := by rw [hsqrt]

/-! ### Parametric Differentiation and $C^\infty$ Smoothness -/

private lemma hasDerivAt_integral_schlafliDerivIntegrand (n : ℕ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand n r z t)
      (∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand (n + 1) r y t) y := by
  have hy2 : 0 < y / 2 := half_pos hy
  let bound : ℝ → ℝ := fun t ↦
    2 * (Real.exp (-(y / 2) * Real.cosh t) * Real.cosh (((n + 1 : ℕ) : ℝ) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ((n + 1 : ℕ) : ℝ) hy2).const_mul 2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (y / 2))
    (F := fun z t ↦ schlafliDerivIntegrand n r z t)
    (F' := fun z t ↦ schlafliDerivIntegrand (n + 1) r z t)
    (bound := bound)
    (Ioi_mem_nhds (half_lt_self hy))
    (Eventually.of_forall fun z ↦
      (continuous_schlafliDerivIntegrand n r z).aestronglyMeasurable)
    (integrableOn_schlafliDerivIntegrand n r hy)
    (continuous_schlafliDerivIntegrand (n + 1) r y).aestronglyMeasurable
    (Eventually.of_forall fun t z (hz : y / 2 < z) ↦ ?_)
    hb_int
    (Eventually.of_forall fun t z _ ↦ ?_)).2
  · refine (norm_schlafliDerivIntegrand_le (n + 1) r z t).trans ?_
    dsimp [bound]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
    nlinarith [Real.cosh_pos t]
  · dsimp only [schlafliDerivIntegrand]
    have h1 : HasDerivAt (fun w : ℝ ↦ -w * Real.cosh t) (-Real.cosh t) z :=
      ((hasDerivAt_id z).neg.mul_const (Real.cosh t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w * Real.cosh t))
        (-Real.cosh t * Real.exp (-z * Real.cosh t)) z :=
      h1.exp.congr_deriv (by ring)
    refine ((h2.const_mul ((-Real.cosh t) ^ n)).mul_const (Real.cos (r * t))).congr_deriv ?_
    rw [pow_succ']
    ring

/-- First derivative of `besselKImag r` on `(0, ∞)`:
`d/dy K_{ir}(y) = -∫_0^∞ e^{-y cosh t} cosh t cos(r t) dt`. -/
theorem hasDerivAt_besselKImag (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (besselKImag r)
      (-∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cos (r * t)) y := by
  have hd := hasDerivAt_integral_schlafliDerivIntegrand 0 r hy
  have hfn : (fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand 0 r z t) = besselKImag r := by
    ext z
    simp [besselKImag_def, schlafliDerivIntegrand]
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  have hcongr : (fun t : ℝ ↦ schlafliDerivIntegrand 1 r y t) =
      fun t ↦ -(Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cos (r * t)) := by
    ext t
    dsimp [schlafliDerivIntegrand]
    ring
  rw [hcongr, integral_neg]

/-- Second derivative of `besselKImag r` on `(0, ∞)`:
`HasDerivAt (deriv (besselKImag r)) (∫_0^∞ e^{-y cosh t} cosh^2 t cos(r t) dt) y`. -/
theorem hasDerivAt_deriv_besselKImag (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (besselKImag r))
      (∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t) * Real.cosh t ^ 2 * Real.cos (r * t)) y := by
  have hev : deriv (besselKImag r) =ᶠ[𝓝 y]
      fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand 1 r z t := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    rw [(hasDerivAt_besselKImag r hz).deriv, ← integral_neg]
    congr 1
    ext t
    dsimp [schlafliDerivIntegrand]
    ring
  have hd := (hasDerivAt_integral_schlafliDerivIntegrand 1 r hy).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  congr 1
  ext t
  dsimp [schlafliDerivIntegrand]
  ring

private lemma contDiffOn_nat_integral_schlafliDerivIntegrand (k : ℕ) (r : ℝ) :
    ∀ n : ℕ, ContDiffOn ℝ k (fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand n r z t)
      (Ioi 0) := by
  induction k with
  | zero =>
    intro n
    exact contDiffOn_zero.mpr fun y hy ↦
      (hasDerivAt_integral_schlafliDerivIntegrand n r hy).continuousAt.continuousWithinAt
  | succ k ih =>
    intro n y (hy : 0 < y)
    refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
    let g : ℝ → ℝ := fun z ↦ ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand (n + 1) r z t
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hg : ContDiffAt ℝ k g y := (ih (n + 1)).contDiffAt (isOpen_Ioi.mem_nhds hy)
    refine ⟨fun z ↦ L (g z), ⟨Ioi 0, isOpen_Ioi.mem_nhds hy, fun z hz ↦ ?_⟩,
      L.contDiff.contDiffAt.comp y hg⟩
    exact (hasDerivAt_integral_schlafliDerivIntegrand n r hz).hasFDerivAt

/-- Smoothness of `besselKImag r`: `ContDiffOn ℝ ∞ (besselKImag r) (Ioi 0)`. -/
@[fun_prop]
theorem contDiffOn_besselKImag_Ioi (r : ℝ) : ContDiffOn ℝ ∞ (besselKImag r) (Ioi 0) := by
  have hfn : (fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand 0 r z t) = besselKImag r := by
    ext z
    simp [besselKImag_def, schlafliDerivIntegrand]
  rw [← hfn]
  exact contDiffOn_infty.mpr fun k ↦ contDiffOn_nat_integral_schlafliDerivIntegrand k r 0

/-- Continuity of `besselKImag r` on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_besselKImag_Ioi (r : ℝ) : ContinuousOn (besselKImag r) (Ioi 0) :=
  (contDiffOn_besselKImag_Ioi r).continuousOn

/-! ### Imaginary-Order Modified Bessel Differential Equation -/

private lemma tendsto_exp_neg_mul_cosh_mul_poly {y A B : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ Real.exp (-y * Real.cosh t) * (A * Real.exp t + B)) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ ↦ (y / 2) * Real.exp t) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (half_pos hy)
  have hnorm : Tendsto (fun t : ℝ ↦
      Real.exp (-((y / 2) * Real.exp t)) * (|A| * Real.exp t + |B|)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ ↦ Real.exp (-u) * (2 / y * |A| * u + |B|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) :=
        by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have hsum : Tendsto (fun u : ℝ ↦ (2 / y * |A|) * (u * Real.exp (-u)) + |B| * Real.exp (-u))
          atTop (𝓝 ((2 / y * |A|) * 0 + |B| * 0)) :=
        (h1.const_mul _).add (h2.const_mul _)
      rw [mul_zero, mul_zero, add_zero] at hsum
      refine hsum.congr (fun u ↦ by ring)
    refine (hlim.comp hu).congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def]
    field_simp [hy.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm
  refine Eventually.of_forall fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-y * Real.cosh t) ≤ Real.exp (-((y / 2) * Real.exp t)) := by
    refine Real.exp_le_exp.mpr ?_
    have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    nlinarith
  have habs : |A * Real.exp t + B| ≤ |A| * Real.exp t + |B| := by
    calc |A * Real.exp t + B| ≤ |A * Real.exp t| + |B| := abs_add_le _ _
      _ = |A| * Real.exp t + |B| := by rw [abs_mul, abs_of_pos (Real.exp_pos t)]
  exact mul_le_mul hexp habs (abs_nonneg _) (Real.exp_pos _).le

/-- **Imaginary-order modified Bessel differential equation** for `besselKImag r` on `(0, ∞)`:
$y^2 K_{ir}''(y) + y K_{ir}'(y) - (y^2 - r^2) K_{ir}(y) = 0$. -/
theorem sq_mul_deriv_deriv_besselKImag_add (r : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ 2 * deriv (deriv (besselKImag r)) y + y * deriv (besselKImag r) y -
      (y ^ 2 - r ^ 2) * besselKImag r y = 0 := by
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-y * Real.cosh t) * (-y * Real.sinh t * Real.cos (r * t) + r * Real.sin (r * t))
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (-y * Real.cosh t) * Real.cos (r * t) *
      (y ^ 2 * Real.cosh t ^ 2 - y * Real.cosh t - (y ^ 2 - r ^ 2))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-y * Real.cosh u))
        ((-y * Real.sinh t) * Real.exp (-y * Real.cosh t)) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ -y * Real.cosh u) (-y * Real.sinh t) t :=
        ((Real.hasDerivAt_cosh t).const_mul (-y)).congr_deriv (by ring)
      exact hc.exp.congr_deriv (by ring)
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (r * u)) (-r * Real.sin (r * t)) t :=
      ((Real.hasDerivAt_cos (r * t)).comp t ((hasDerivAt_id t).const_mul r)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (r * u)) (r * Real.cos (r * t)) t :=
      ((Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ -y * Real.sinh u * Real.cos (r * u) + r * Real.sin (r * u))
        (-y * Real.cosh t * Real.cos (r * t) + (-y * Real.sinh t) * (-r * Real.sin (r * t)) +
          r * (r * Real.cos (r * t))) t := by
      have hp1 : HasDerivAt (fun u : ℝ ↦ -y * Real.sinh u) (-y * Real.cosh t) t :=
        (Real.hasDerivAt_sinh t).const_mul (-y)
      exact ((hp1.mul hcos).add (hsin.const_mul r)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    linear_combination -y ^ 2 * Real.exp (-y * Real.cosh t) * Real.cos (r * t) *
      Real.cosh_sq_sub_sinh_sq t
  have h0_int : IntegrableOn (schlafliDerivIntegrand 0 r y) (Ioi 0) :=
    integrableOn_schlafliDerivIntegrand 0 r hy
  have h1_int : IntegrableOn (schlafliDerivIntegrand 1 r y) (Ioi 0) :=
    integrableOn_schlafliDerivIntegrand 1 r hy
  have h2_int : IntegrableOn (schlafliDerivIntegrand 2 r y) (Ioi 0) :=
    integrableOn_schlafliDerivIntegrand 2 r hy
  have hg'_eq : g' = fun t ↦ y ^ 2 * schlafliDerivIntegrand 2 r y t +
      y * schlafliDerivIntegrand 1 r y t - (y ^ 2 - r ^ 2) * schlafliDerivIntegrand 0 r y t := by
    ext t
    simp only [g', schlafliDerivIntegrand]
    ring
  have hg'_int : IntegrableOn g' (Ioi 0) := by
    rw [hg'_eq]
    exact ((h2_int.const_mul (y ^ 2)).add (h1_int.const_mul y)).sub
      (h0_int.const_mul (y ^ 2 - r ^ 2))
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_exp_neg_mul_cosh_mul_poly (y := y) (A := y) (B := |r|) hy)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hsinh : |Real.sinh t| ≤ Real.exp t := by
      have h1 : |Real.sinh t| ≤ Real.cosh t := by
        have hsq : |Real.sinh t| ≤ |Real.cosh t| :=
          sq_le_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq t])
        rwa [abs_of_pos (Real.cosh_pos t)] at hsq
      have h2 := cosh_le_exp_abs t
      rw [abs_of_nonneg ht] at h2
      exact h1.trans h2
    calc |-y * Real.sinh t * Real.cos (r * t) + r * Real.sin (r * t)|
        ≤ |-y * Real.sinh t * Real.cos (r * t)| + |r * Real.sin (r * t)| := abs_add_le _ _
      _ = y * |Real.sinh t| * |Real.cos (r * t)| + |r| * |Real.sin (r * t)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hy, abs_mul]
      _ ≤ y * Real.exp t * 1 + |r| * 1 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hsinh hy.le) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg r)
      _ = y * Real.exp t + |r| := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), g' t =
      y ^ 2 * deriv (deriv (besselKImag r)) y + y * deriv (besselKImag r) y -
        (y ^ 2 - r ^ 2) * besselKImag r y := by
    have hg'_pw : ∀ t : ℝ, g' t = y ^ 2 * schlafliDerivIntegrand 2 r y t +
        y * schlafliDerivIntegrand 1 r y t - (y ^ 2 - r ^ 2) * schlafliDerivIntegrand 0 r y t :=
      fun t ↦ congrFun hg'_eq t
    have hsub := integral_sub ((h2_int.const_mul (y ^ 2)).add (h1_int.const_mul y))
      (h0_int.const_mul (y ^ 2 - r ^ 2))
    have hadd := integral_add (h2_int.const_mul (y ^ 2)) (h1_int.const_mul y)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hg'_pw t, hsub, hadd,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hi0 : ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand 0 r y t = besselKImag r y := by
      simp [besselKImag_def, schlafliDerivIntegrand]
    have hi1 : ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand 1 r y t =
        deriv (besselKImag r) y := by
      rw [(hasDerivAt_besselKImag r hy).deriv, ← integral_neg]
      congr 1; ext t; dsimp [schlafliDerivIntegrand]; ring
    have hi2 : ∫ t in Ioi (0 : ℝ), schlafliDerivIntegrand 2 r y t =
        deriv (deriv (besselKImag r)) y := by
      rw [(hasDerivAt_deriv_besselKImag r hy).deriv]
      congr 1; ext t; dsimp [schlafliDerivIntegrand]; ring
    rw [hi0, hi1, hi2]
  linarith

/-- Transformed exterior radial ODE for `u ↦ √u * K_{ir}(c u)` on `(0, ∞)`:
$y^2 (u''(y) - c^2 u(y)) + (r^2 + 1/4) u(y) = 0$. -/
theorem sq_mul_deriv_deriv_sqrt_mul_besselKImag (r : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    y ^ 2 * (deriv (deriv (fun u ↦ Real.sqrt u * besselKImag r (c * u))) y -
        c ^ 2 * (Real.sqrt y * besselKImag r (c * y))) +
      (r ^ 2 + 1 / 4) * (Real.sqrt y * besselKImag r (c * y)) = 0 := by
  let w : ℝ → ℝ := fun u ↦ Real.sqrt u * besselKImag r (c * u)
  let w' : ℝ → ℝ := fun u ↦
    1 / (2 * Real.sqrt u) * besselKImag r (c * u) +
      c * Real.sqrt u * deriv (besselKImag r) (c * u)
  have hw'_eq : ∀ u : ℝ, 0 < u → HasDerivAt w (w' u) u := by
    intro u hu
    have hcu : 0 < c * u := mul_pos hc hu
    have hk : HasDerivAt (fun s : ℝ ↦ besselKImag r (c * s))
        (c * deriv (besselKImag r) (c * u)) u := by
      have h := (hasDerivAt_besselKImag r hcu).differentiableAt.hasDerivAt
      exact (h.comp u ((hasDerivAt_id u).const_mul c)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_sqrt hu.ne').mul hk).congr_deriv (by dsimp [w']; ring)
  have hev : deriv w =ᶠ[𝓝 y] w' := by
    filter_upwards [eventually_gt_nhds hy] with u hu using (hw'_eq u hu).deriv
  have hcy : 0 < c * y := mul_pos hc hy
  have hs0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hs2 : 2 * Real.sqrt y ≠ 0 := mul_ne_zero two_ne_zero hs0
  have hd_inv : HasDerivAt (fun u : ℝ ↦ 1 / (2 * Real.sqrt u))
      (-1 / (4 * y * Real.sqrt y)) y := by
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt u) (2 * (1 / (2 * Real.sqrt y))) y :=
      (Real.hasDerivAt_sqrt hy.ne').const_mul 2
    refine ((hasDerivAt_const y (1 : ℝ)).div hden hs2).congr_deriv ?_
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    field_simp [hs0, hy.ne']
    linarith
  have hd_k : HasDerivAt (fun u : ℝ ↦ besselKImag r (c * u))
      (c * deriv (besselKImag r) (c * y)) y := by
    have h := (hasDerivAt_besselKImag r hcy).differentiableAt.hasDerivAt
    exact (h.comp y ((hasDerivAt_id y).const_mul c)).congr_deriv (by ring)
  have hd_dk : HasDerivAt (fun u : ℝ ↦ deriv (besselKImag r) (c * u))
      (c * deriv (deriv (besselKImag r)) (c * y)) y := by
    have h := (hasDerivAt_deriv_besselKImag r hcy).differentiableAt.hasDerivAt
    exact (h.comp y ((hasDerivAt_id y).const_mul c)).congr_deriv (by ring)
  have hd_term1 := hd_inv.mul hd_k
  have hd_term2 := ((Real.hasDerivAt_sqrt hy.ne').const_mul c).mul hd_dk
  have hd_w' : HasDerivAt w'
      (-1 / (4 * y * Real.sqrt y) * besselKImag r (c * y) +
        c / Real.sqrt y * deriv (besselKImag r) (c * y) +
        c ^ 2 * Real.sqrt y * deriv (deriv (besselKImag r)) (c * y)) y := by
    refine (hd_term1.add hd_term2).congr_deriv ?_
    have h1 : 1 / (2 * Real.sqrt y) * (c * deriv (besselKImag r) (c * y)) +
        c * (1 / (2 * Real.sqrt y)) * deriv (besselKImag r) (c * y) =
        c / Real.sqrt y * deriv (besselKImag r) (c * y) := by
      field_simp [hs0]
      ring
    linarith [show c * Real.sqrt y * (c * deriv (deriv (besselKImag r)) (c * y)) =
      c ^ 2 * Real.sqrt y * deriv (deriv (besselKImag r)) (c * y) by ring]
  have hd2 := hd_w'.congr_of_eventuallyEq hev
  change y ^ 2 * (deriv (deriv w) y - c ^ 2 * (Real.sqrt y * besselKImag r (c * y))) +
    (r ^ 2 + 1 / 4) * (Real.sqrt y * besselKImag r (c * y)) = 0
  rw [hd2.deriv]
  have hode := sq_mul_deriv_deriv_besselKImag_add r hcy
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  field_simp [hs0, hy.ne']
  rw [hsq]
  ring_nf at hode ⊢
  linear_combination 4 * y * hode

/-! ### Large-Argument Positivity and Non-Vanishing Witnesses -/

private lemma cosh_sub_one_eq_two_mul_sinh_sq (s : ℝ) :
    Real.cosh s - 1 = 2 * Real.sinh (s / 2) ^ 2 := by
  have he : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2]
  linear_combination he

private lemma tendsto_sinh_div_zero :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  rw [Real.cosh_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ ?_)
  simp [Real.sinh_zero, div_eq_inv_mul]

private lemma tendsto_scaled_besselKImag_atTop (r : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.exp y * Real.sqrt y * besselKImag r y) atTop
      (𝓝 (Real.sqrt (Real.pi / 2))) := by
  let G : ℝ → ℝ → ℝ := fun y u ↦
    Real.exp (-y * (Real.cosh (u / Real.sqrt y) - 1)) * Real.cos (r * u / Real.sqrt y)
  have hcov : ∀ y : ℝ, 0 < y →
      Real.exp y * Real.sqrt y * besselKImag r y = ∫ u in Ioi (0 : ℝ), G y u := by
    intro y hy
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    let φ : ℝ → ℝ := fun t ↦ Real.sqrt y * t
    have himg : φ '' Ioi 0 = Ioi (0 : ℝ) := by
      ext u
      simp only [φ, mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact mul_pos hsy ht
      · intro hu; exact ⟨u / Real.sqrt y, div_pos hu hsy, mul_div_cancel₀ u hsy.ne'⟩
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (Real.sqrt y) (Ioi 0) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul (Real.sqrt y)).congr_deriv (mul_one _)).hasDerivWithinAt
    have hinj : InjOn φ (Ioi 0) := fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hsy.ne' h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hcongr : (fun t : ℝ ↦ |Real.sqrt y| • G y (φ t)) =
        fun t ↦ (Real.exp y * Real.sqrt y) * (Real.exp (-y * Real.cosh t) * Real.cos (r * t)) := by
      ext t
      dsimp only [φ, G]
      rw [smul_eq_mul, abs_of_pos hsy, mul_div_cancel_left₀ t hsy.ne',
        show r * (Real.sqrt y * t) / Real.sqrt y = r * t by field_simp [hsy.ne'],
        show -y * (Real.cosh t - 1) = y + -y * Real.cosh t by ring, Real.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hcongr t),
      integral_const_mul, besselKImag_def]
  have hlim_int : Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), G y u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2) * u ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ Real.exp (-(1 / 2) * u ^ 2))
      ?_ ?_ (integrable_exp_neg_mul_sq (by norm_num)).integrableOn ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      exact (show Continuous (G y) by dsimp only [G]; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      refine ae_of_all _ fun u ↦ ?_
      have hy0 : 0 < y := by linarith
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
      refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
      have hc := one_add_sq_div_two_le_cosh (u / Real.sqrt y)
      have h1 : (u / Real.sqrt y) ^ 2 / 2 ≤ Real.cosh (u / Real.sqrt y) - 1 := by linarith
      have h2 : y * ((u / Real.sqrt y) ^ 2 / 2) = (1 / 2) * u ^ 2 := by
        rw [div_pow, hsq]; field_simp [hy0.ne']
      nlinarith
    · refine ae_of_all _ fun u ↦ ?_
      have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨max b 0 ^ 2, fun y hy ↦ ?_⟩
        calc b ≤ max b 0 := le_max_left b 0
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
      have hdiv_zero : Tendsto (fun y : ℝ ↦ u / Real.sqrt y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      have hexp_lim : Tendsto (fun y : ℝ ↦ Real.exp (-y * (Real.cosh (u / Real.sqrt y) - 1)))
          atTop (𝓝 (Real.exp (-(1 / 2) * u ^ 2))) := by
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        have harg : Tendsto (fun y : ℝ ↦ y * (Real.cosh (u / Real.sqrt y) - 1))
            atTop (𝓝 ((1 / 2) * u ^ 2)) := by
          by_cases hu : u = 0
          · subst hu; simp [Real.cosh_zero]
          · have hhalf : Tendsto (fun y : ℝ ↦ u / (2 * Real.sqrt y)) atTop (𝓝[≠] 0) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · have := hdiv_zero.const_mul (1 / 2 : ℝ)
                simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
              · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
                exact div_ne_zero hu (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hy).ne')
            have hratio : Tendsto (fun y : ℝ ↦
                2 * (u / 2) ^ 2 * (Real.sinh (u / (2 * Real.sqrt y)) / (u / (2 * Real.sqrt y))) ^ 2)
                atTop (𝓝 (2 * (u / 2) ^ 2 * 1 ^ 2)) :=
              ((tendsto_sinh_div_zero.comp hhalf).pow 2).const_mul (2 * (u / 2) ^ 2)
            rw [show 2 * (u / 2) ^ 2 * (1 : ℝ) ^ 2 = (1 / 2) * u ^ 2 by ring] at hratio
            refine hratio.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
            have hs0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
            have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
            rw [cosh_sub_one_eq_two_mul_sinh_sq]
            have hhalf_div : (u / Real.sqrt y) / 2 = u / (2 * Real.sqrt y) := by ring
            rw [hhalf_div]
            field_simp [hu, hs0]
            rw [hsq]
        simpa [neg_mul] using harg.neg
      have hcos_lim : Tendsto (fun y : ℝ ↦ Real.cos (r * u / Real.sqrt y)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun y : ℝ ↦ r * u / Real.sqrt y) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hsqrt_top
        simpa [Real.cos_zero, Function.comp_def] using
          Real.continuous_cos.continuousAt.tendsto.comp h0
      simpa [G, mul_one] using hexp_lim.mul hcos_lim
  have hgauss : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2) * u ^ 2) = Real.sqrt (Real.pi / 2) := by
    rw [integral_gaussian_Ioi]
    have hsq : Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 = Real.sqrt (Real.pi / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2),
        Real.sqrt_inj (by positivity) (by positivity), div_pow, Real.sq_sqrt (by positivity)]
      ring
    exact hsq
  rw [hgauss] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact (hcov y hy).symm

/-- For every `r : ℝ`, `besselKImag r y` is strictly positive for all sufficiently large `y`. -/
theorem exists_besselKImag_pos_of_large (r : ℝ) : ∃ Y > 0, ∀ y ≥ Y, 0 < besselKImag r y := by
  have hlim := tendsto_scaled_besselKImag_atTop r
  have hpos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hev : ∀ᶠ y : ℝ in atTop, 0 < Real.exp y * Real.sqrt y * besselKImag r y :=
    hlim.eventually (Ioi_mem_nhds hpos)
  rcases eventually_atTop.mp (hev.and (eventually_gt_atTop (0 : ℝ))) with ⟨Y, hY⟩
  refine ⟨max Y 1, by positivity, fun y hy ↦ ?_⟩
  have hyY : Y ≤ y := (le_max_left Y 1).trans hy
  have ⟨hprod, hy0⟩ := hY y hyY
  have hfac : 0 < Real.exp y * Real.sqrt y := mul_pos (Real.exp_pos y) (Real.sqrt_pos.mpr hy0)
  exact pos_of_mul_pos_right hprod hfac.le

/-- Non-vanishing witness: for every `r : ℝ` and `c > 0`, there exists `y > 0` such that
`besselKImag r (c * y) ≠ 0`. -/
theorem exists_pos_besselKImag_mul_ne_zero (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ y : ℝ, 0 < y ∧ besselKImag r (c * y) ≠ 0 := by
  rcases exists_besselKImag_pos_of_large r with ⟨Y, hY, hpos⟩
  refine ⟨Y / c, div_pos hY hc, ?_⟩
  rw [mul_div_cancel₀ Y hc.ne']
  exact (hpos Y le_rfl).ne'

end Papers.arxiv_2601_20762

end
