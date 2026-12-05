module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_16144.Basic

import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Edgeworth
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Quantized Gaussian Moments and Poisson Summation Bounds

Formalizes Section 3 (*Quantized Gaussian moments*) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`):

## Main declarations

* `Papers.arxiv_2608_16144.summable_lattice_of_isBigO`,
  `Papers.arxiv_2608_16144.summable_fourierIntegral_lattice_of_isBigO`,
  `Papers.arxiv_2608_16144.poisson_summation_lattice`:
  scaled Poisson summation (`eq:poisson sum`).
* `Papers.arxiv_2608_16144.stdGaussianPDF_rpow_fourierIntegral`,
  `Papers.arxiv_2608_16144.integral_stdGaussianPDF_pow`:
  Fourier transform and integral of `φ ^ ℓ`.
* `Papers.arxiv_2608_16144.summable_stdGaussianPDF_pow_sub`,
  `Papers.arxiv_2608_16144.abs_sum_stdGaussianPDF_pow_sub_integral_le`,
  `Papers.arxiv_2608_16144.sum_stdGaussianPDF_sub_le`,
  `Papers.arxiv_2608_16144.abs_quantizedGaussianMassSum_sub_one_le`,
  `Papers.arxiv_2608_16144.tendsto_quantizedGaussianMassSum_one`: Gaussian moment errors and
  `Q_n → 1` (`eq:gaussian-moment`, `eq:translation`, `eq:normalizing-const`).
* `Papers.arxiv_2608_16144.norm_sum_stdGaussianPDF_mul_cexp_sub_le`: uniform modulated Gaussian
  summation bound (`lem:uniform-gaussian-summation`).
* `Papers.arxiv_2608_16144.integrable_eval_mul_stdGaussianPDF`,
  `Papers.arxiv_2608_16144.summable_eval_mul_quantizedGaussianWeight`,
  `Papers.arxiv_2608_16144.exists_abs_sum_eval_mul_quantizedGaussianWeight_sub_integral_le`:
  repaired polynomial Gaussian moment estimate (`lem:gaussian-moment-a`).
* `Papers.arxiv_2608_16144.strictAntiOn_pow_mul_stdGaussianPDF`,
  `Papers.arxiv_2608_16144.integrable_abs_pow_mul_stdGaussianPDF`,
  `Papers.arxiv_2608_16144.summable_abs_pow_mul_quantizedGaussianWeight`,
  `Papers.arxiv_2608_16144.abs_tsum_abs_pow_mul_quantizedGaussianWeight_upper_tail_le`,
  `Papers.arxiv_2608_16144.abs_tsum_abs_pow_mul_quantizedGaussianWeight_lower_tail_le`,
  `Papers.arxiv_2608_16144.abs_tsum_abs_pow_mul_quantizedGaussianWeight_tail_le`: upper, lower,
  and two-sided tail moment bounds (`lem:gaussian-moment-tail`).

## Source correspondence

* Section 3 (`sec:quantized gaussian moments`, lines 796–1011) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

* Section 3 (`lem:gaussian-moment-a`, `Renyi_CLT.tex` lines 910 and 945 of `arXiv:2608.16144`):
  line 910 states `O(e^{-\pi^2 n / h})` and line 945 writes `1 - e^{-\pi^2 n / h}` in the
  denominator instead of `O(e^{-\pi^2 n / h^2})` and `1 - e^{-\pi^2 n / h^2}` (matching line 949);
  `exists_abs_sum_eval_mul_quantizedGaussianWeight_sub_integral_le` proves the repaired bound.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped FourierTransform Pointwise Topology

namespace Papers.arxiv_2608_16144

/-! ### 0. Decay and Geometric Tail Helpers -/

private lemma abs_pow_mul_exp_neg_sq_le (k : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |x| ^ k * Real.exp (-c * x ^ 2) ≤ 1 + (k.factorial : ℝ) / c ^ k := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have h2 : Real.exp (-c * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    linarith [mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one,
      div_nonneg hfac.le (pow_nonneg hc.le k)]
  · have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
      rw [← sq_abs x, ← pow_mul]; exact pow_le_pow_right₀ (lt_of_not_ge hx).le (by omega)
    have hexp := Real.pow_div_factorial_le_exp (c * x ^ 2) (mul_nonneg hc.le (sq_nonneg x)) k
    rw [mul_pow, div_le_iff₀ hfac] at hexp
    have hle : (x ^ 2) ^ k * Real.exp (-c * x ^ 2) ≤ (k.factorial : ℝ) / c ^ k := by
      rw [le_div_iff₀ (pow_pos hc k), show -c * x ^ 2 = -(c * x ^ 2) by ring, Real.exp_neg]
      calc (x ^ 2) ^ k * (Real.exp (c * x ^ 2))⁻¹ * c ^ k
          = (c ^ k * (x ^ 2) ^ k) * (Real.exp (c * x ^ 2))⁻¹ := by ring
        _ ≤ (Real.exp (c * x ^ 2) * (k.factorial : ℝ)) * (Real.exp (c * x ^ 2))⁻¹ := by gcongr
        _ = (k.factorial : ℝ) := by
          rw [mul_comm (Real.exp _), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans (by linarith)

private lemma isBigO_ofReal_left {f g : ℝ → ℝ} {l : Filter ℝ} (h : f =O[l] g) :
    (fun x : ℝ ↦ (f x : ℂ)) =O[l] g :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by rw [one_mul, Complex.norm_real])).trans h

private lemma isBigO_pow_mul_exp_neg_sq_cocompact (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ |x| ^ k * Real.exp (-c * x ^ 2)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound (1 + ((k + 2).factorial : ℝ) / c ^ (k + 2)) ?_
  filter_upwards [(isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact] with x hx
  have hx1 : 1 < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  have hx0 : 0 < |x| := zero_lt_one.trans hx1
  have hnorm : ‖|x| ^ (-2 : ℝ)‖ = (|x| ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le]; norm_cast
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le), hnorm]
  calc |x| ^ k * Real.exp (-c * x ^ 2)
      = (|x| ^ (k + 2) * Real.exp (-c * x ^ 2)) * (|x| ^ 2)⁻¹ := by field_simp [hx0.ne']; ring
    _ ≤ (1 + ((k + 2).factorial : ℝ) / c ^ (k + 2)) * (|x| ^ 2)⁻¹ := by
        gcongr; exact abs_pow_mul_exp_neg_sq_le (k + 2) hc x

private lemma isBigO_exp_neg_mul_sq_shift_cocompact {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (fun x : ℝ ↦ Real.exp (-c * (x + s) ^ 2)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.trans ?_ (isBigO_pow_mul_exp_neg_sq_cocompact 0 (by positivity : 0 < c / 4))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [(isCompact_closedBall (0 : ℝ) (2 * |s| + 1)).compl_mem_cocompact] with x hx
  have hgt : 2 * |s| + 1 < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  have htri : |x| - |s| ≤ |x + s| := by
    simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub x (-s)
  have hsq : x ^ 2 / 4 ≤ (x + s) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2) (by linarith : |x| / 2 ≤ |x + s|) 2
    rw [sq_abs (x + s), div_pow, sq_abs x] at h1; linarith
  simp only [pow_zero, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma norm_tsum_sub_zero_le_geom {g : ℤ → ℂ} (hg : Summable g)
    {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbPos : ∀ m : ℕ, ‖g ((m : ℤ) + 1)‖ ≤ A * r ^ m)
    (hbNeg : ∀ m : ℕ, ‖g (-((m : ℤ) + 1))‖ ≤ A * r ^ m) :
    ‖(∑' k : ℤ, g k) - g 0‖ ≤ 2 * A / (1 - r) := by
  have hg₁ : Summable fun m : ℕ ↦ g ((m : ℤ) + 1) := hg.comp_injective fun _ _ h ↦ by omega
  have hg₂ : Summable fun m : ℕ ↦ g (-((m : ℤ) + 1)) := hg.comp_injective fun _ _ h ↦ by omega
  have hs : Summable fun m : ℕ ↦ A * r ^ m := (summable_geometric_of_lt_one hr0 hr1).mul_left A
  have hsum : ∑' m : ℕ, A * r ^ m = A / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hbd : ∀ (u : ℕ → ℂ), Summable u → (∀ m, ‖u m‖ ≤ A * r ^ m) →
      ‖∑' m : ℕ, u m‖ ≤ A / (1 - r) := fun u hu hle ↦
    (norm_tsum_le_tsum_norm hu.norm).trans ((Summable.tsum_le_tsum hle hu.norm hs).trans_eq hsum)
  rw [tsum_of_add_one_of_neg_add_one hg₁ hg₂, add_assoc, add_comm (g 0), ← add_assoc,
    add_sub_cancel_right]
  exact (norm_add_le _ _).trans
    ((add_le_add (hbd _ hg₁ hbPos) (hbd _ hg₂ hbNeg)).trans_eq (by ring))

private lemma two_pi_mul_div_latticeSpanN (h : ℝ) (n : ℕ) (k : ℤ) :
    2 * Real.pi * (k : ℝ) / latticeSpanN h n = 2 * Real.pi * (k : ℝ) * Real.sqrt n / h := by
  rw [latticeSpanN_def, div_div_eq_mul_div]

private lemma norm_cexp_neg_I_mul (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma natAbs_sub_one_add_one_le_sq {s : ℤ} (hs : s ≠ 0) :
    ((s.natAbs - 1 : ℕ) : ℝ) + 1 ≤ (s : ℝ) ^ 2 := by
  have hpos : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs
  have hcast : ((s.natAbs - 1 : ℕ) : ℝ) + 1 = (s.natAbs : ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]
  have hsq : (s.natAbs : ℝ) ^ 2 = (s : ℝ) ^ 2 := by
    rw [show (s.natAbs : ℝ) = |(s : ℝ)| by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast], sq_abs]
  nlinarith [show (1 : ℝ) ≤ s.natAbs by exact_mod_cast hpos]

/-! ### 1. Scaled Poisson Summation Formula (`eq:poisson sum`) -/

private lemma isBigO_rpow_neg_two_comp_add_mul (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (fun x : ℝ ↦ |a₀ + x * δ| ^ (-2 : ℝ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound ((δ / 2) ^ (-2 : ℝ)) ?_
  filter_upwards [(isCompact_closedBall (0 : ℝ) (2 * |a₀| / δ + 1)).compl_mem_cocompact] with x hx
  have hgt : 2 * |a₀| / δ + 1 < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  have htri : |x| * δ - |a₀| ≤ |a₀ + x * δ| := by
    have h1 := abs_sub_abs_le_abs_sub (x * δ) (-a₀)
    rwa [sub_neg_eq_add, abs_neg, add_comm (x * δ) a₀, abs_mul, abs_of_pos hδ] at h1
  have hpos : |x| * (δ / 2) ≤ |a₀ + x * δ| := by
    have h1 := mul_lt_mul_of_pos_right hgt hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h1; linarith
  have hx0 : 0 < |x| := by linarith [div_nonneg (mul_nonneg two_pos.le (abs_nonneg a₀)) hδ.le]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |a₀ + x * δ| ^ (-2 : ℝ)
      ≤ (|x| * (δ / 2)) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hpos (by norm_num)
    _ = (δ / 2) ^ (-2 : ℝ) * |x| ^ (-2 : ℝ) := by
        rw [Real.mul_rpow (abs_nonneg x) (by positivity), mul_comm]

private lemma isBigO_rpow_neg_two_comp_mul_left (c : ℝ) :
    (fun x : ℝ ↦ |c * x| ^ (-2 : ℝ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound (|c| ^ (-2 : ℝ)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]

/-- Summability of `k ↦ f (a₀ + k * δ)` for functions decaying like `|x| ^ (-2 : ℝ)`. -/
theorem summable_lattice_of_isBigO {f : ℝ → ℂ} (hf : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)))
    (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : Summable fun k : ℤ ↦ f (a₀ + (k : ℝ) * δ) := by
  have ht : Tendsto (fun x : ℝ ↦ a₀ + x * δ) (cocompact ℝ) (cocompact ℝ) :=
    ((Homeomorph.mulRight₀ δ hδ.ne').trans (Homeomorph.addLeft a₀)).map_cocompact.le
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (((hf.comp_tendsto ht).trans (isBigO_rpow_neg_two_comp_add_mul a₀ hδ)).comp_tendsto
      Int.tendsto_coe_cofinite)

/-- Summability of the dual Fourier series on `2 * π * k / δ` under `|t| ^ (-2 : ℝ)` decay. -/
theorem summable_fourierIntegral_lattice_of_isBigO {f : ℝ → ℂ}
    (hfHat : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)))
    (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun k : ℤ ↦
      (∫ x : ℝ, f x * Complex.exp (Complex.I * ((2 * Real.pi * k / δ : ℝ) : ℂ) * x)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * k * a₀ / δ : ℝ) : ℂ)) := by
  let c : ℝ := 2 * Real.pi / δ
  have h1 : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
    (hfHat.comp_tendsto (Homeomorph.mulLeft₀ c (by positivity)).map_cocompact.le).trans
      (isBigO_rpow_neg_two_comp_mul_left c)
  have hnorm : (fun k : ℤ ↦ (∫ x : ℝ, f x * Complex.exp (Complex.I * ((c * k : ℝ) : ℂ) * x)) *
      Complex.exp (-Complex.I * ((2 * Real.pi * k * a₀ / δ : ℝ) : ℂ)))
      =O[cofinite] (fun k : ℤ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * ((c * k : ℝ) : ℂ) * x)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun k : ℤ ↦ by
      rw [norm_mul, norm_cexp_neg_I_mul, mul_one, one_mul])
  have hc_eq : ∀ k : ℤ, c * (k : ℝ) = 2 * Real.pi * (k : ℝ) / δ := fun k ↦ by dsimp only [c]; ring
  simpa only [hc_eq] using summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (hnorm.trans (h1.comp_tendsto Int.tendsto_coe_cofinite))

/-- Scaled Poisson summation formula (`eq:poisson sum`) on a shifted lattice `a₀ + ℤ * δ`. -/
theorem poisson_summation_lattice {f : ℝ → ℂ} (hc : Continuous f)
    (hf : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)))
    (hfHat : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)))
    (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (δ : ℂ) * ∑' k : ℤ, f (a₀ + (k : ℝ) * δ) =
      ∑' k : ℤ,
        (∫ x : ℝ, f x * Complex.exp (Complex.I * ((2 * Real.pi * k / δ : ℝ) : ℂ) * x)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * k * a₀ / δ : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦ f (δ * u)
  have hg_bigO : g =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
    (hf.comp_tendsto (Homeomorph.mulLeft₀ δ hδ.ne').map_cocompact.le).trans
      (isBigO_rpow_neg_two_comp_mul_left δ)
  have hFg_eq : ∀ t : ℝ, 𝓕 g t = (δ : ℂ)⁻¹ *
      ∫ x : ℝ, f x * Complex.exp (Complex.I * ((-2 * Real.pi * t / δ : ℝ) : ℂ) * x) := by
    intro t; rw [Real.fourier_real_eq_integral_exp_smul]
    have hfun : (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * t) * Complex.I) • g u) =
        fun u : ℝ ↦
          (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ((-2 * Real.pi * t / δ : ℝ) : ℂ) * x))
            (δ * u) := by
      ext u; dsimp only [g]; rw [smul_eq_mul, mul_comm (Complex.exp _)]
      congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
    rw [hfun, Measure.integral_comp_mul_left
      (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ((-2 * Real.pi * t / δ : ℝ) : ℂ) * x)) δ,
      Complex.real_smul, abs_of_pos (inv_pos.mpr hδ), Complex.ofReal_inv]
  have hFg_bigO : (𝓕 g) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    let c : ℝ := -2 * Real.pi / δ
    have h1 : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) * x))
        =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
      (hfHat.comp_tendsto (Homeomorph.mulLeft₀ c (by positivity)).map_cocompact.le).trans
        (isBigO_rpow_neg_two_comp_mul_left c)
    refine (h1.const_mul_left (δ : ℂ)⁻¹).congr' (Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [hFg_eq t, show c * t = -2 * Real.pi * t / δ by dsimp only [c]; ring]
  have hg_cont : Continuous g := hc.comp (continuous_const.mul continuous_id)
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont
    one_lt_two hg_bigO hFg_bigO (a₀ / δ)
  have hlhs : (∑' k : ℤ, g (a₀ / δ + k)) = ∑' k : ℤ, f (a₀ + (k : ℝ) * δ) :=
    tsum_congr fun k ↦ by dsimp only [g]; congr 1; field_simp [hδ.ne']
  rw [hlhs] at hps
  rw [hps, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Equiv.neg_apply, hFg_eq, fourier_coe_apply, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne'), one_mul]
  congr 2
  · ext x; congr 2; push_cast; ring
  · push_cast; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']

private lemma norm_mul_tsum_lattice_sub_integral_le {f : ℝ → ℂ} (hc : Continuous f)
    (hf : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)))
    (hfHat : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)))
    (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbd : ∀ s : ℤ, s ≠ 0 →
      ‖∫ x : ℝ, f x * Complex.exp (Complex.I * ((2 * Real.pi * s / δ : ℝ) : ℂ) * x)‖ ≤
        A * r ^ (s.natAbs - 1)) :
    ‖(δ : ℂ) * ∑' k : ℤ, f (a₀ + (k : ℝ) * δ) - ∫ x : ℝ, f x‖ ≤ 2 * A / (1 - r) := by
  have hterm0 : (∫ x : ℝ, f x * Complex.exp (Complex.I * ((2 * Real.pi * (0 : ℤ) / δ : ℝ) : ℂ) *
      x)) * Complex.exp (-Complex.I * ((2 * Real.pi * (0 : ℤ) * a₀ / δ : ℝ) : ℂ)) =
      ∫ x : ℝ, f x := by
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      mul_one]
  have hbd_step : ∀ (s : ℤ) (_ : s ≠ 0) (m : ℕ), s.natAbs - 1 = m →
      ‖(∫ x : ℝ, f x * Complex.exp (Complex.I * ((2 * Real.pi * s / δ : ℝ) : ℂ) * x)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * s * a₀ / δ : ℝ) : ℂ))‖ ≤ A * r ^ m := by
    intro s hs m hm; rw [norm_mul, norm_cexp_neg_I_mul, mul_one, ← hm]; exact hbd s hs
  have hnorm := norm_tsum_sub_zero_le_geom (summable_fourierIntegral_lattice_of_isBigO hfHat a₀ hδ)
    hr0 hr1 (fun m ↦ hbd_step ((m : ℤ) + 1) (by omega) m (by omega))
    (fun m ↦ hbd_step (-((m : ℤ) + 1)) (by omega) m (by omega))
  rwa [← poisson_summation_lattice hc hf hfHat a₀ hδ, hterm0] at hnorm

/-! ### 2. Gaussian Power Fourier Transform -/

/-- Fourier transform of `x ↦ (stdGaussianPDF x) ^ ℓ` for `ℓ ≥ 1`. -/
theorem stdGaussianPDF_rpow_fourierIntegral {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℝ) :
    ∫ x : ℝ, ((stdGaussianPDF x) ^ ℓ : ℂ) * Complex.exp (Complex.I * t * x) =
      (((ℓ : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi)) ^ (ℓ - 1 : ℕ) *
        Real.exp (-(t ^ 2 / (2 * (ℓ : ℝ)))) : ℝ) : ℂ) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrew : (fun x : ℝ ↦ ((stdGaussianPDF x) ^ ℓ : ℂ) * Complex.exp (Complex.I * t * x)) =
      fun x : ℝ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ ^ ℓ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * x) *
          Complex.exp (-(((ℓ : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
    ext x
    rw [← Complex.ofReal_pow, stdGaussianPDF_eq, mul_pow, ← Real.exp_nat_mul,
      show (ℓ : ℝ) * -(x ^ 2 / 2) = -((ℓ : ℝ) / 2 * x ^ 2) by ring]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    rw [show -(↑((ℓ : ℝ) / 2) * (x : ℂ) ^ 2) = -(((ℓ : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 by ring]
    ring
  rw [hrew, integral_const_mul,
    fourierIntegral_gaussian (by rw [Complex.ofReal_re]; positivity :
      (0 : ℝ) < (((ℓ : ℝ) / 2 : ℝ) : ℂ).re) (t : ℂ)]
  have hcpow : ((Real.pi : ℂ) / (((ℓ : ℝ) / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / (((ℓ : ℝ) / 2 : ℝ) : ℂ) = ((2 * Real.pi / ℓ : ℝ) : ℂ) by
      push_cast; ring, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1; rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ℓ,
      Real.rpow_neg hℓ_pos.le, div_eq_mul_inv]
  have hexp : Complex.exp (-(t : ℂ) ^ 2 / (4 * (((ℓ : ℝ) / 2 : ℝ) : ℂ))) =
      ((Real.exp (-(t ^ 2 / (2 * (ℓ : ℝ)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hpow : (Real.sqrt (2 * Real.pi))⁻¹ ^ ℓ * Real.sqrt (2 * Real.pi) =
      ((Real.sqrt (2 * Real.pi)) ^ (ℓ - 1 : ℕ))⁻¹ := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', mul_one, inv_pow]
  rw [hcpow, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [← mul_assoc, ← mul_assoc, hpow, div_eq_mul_inv]; ring

/-- Exact integral of `(stdGaussianPDF x) ^ ℓ` over `ℝ` for `ℓ ≥ 1`. -/
theorem integral_stdGaussianPDF_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ x : ℝ, stdGaussianPDF x ^ ℓ =
      (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi)) ^ (ℓ - 1 : ℕ) := by
  have h0 := stdGaussianPDF_rpow_fourierIntegral hℓ 0
  have hlhs : (∫ x : ℝ, ((stdGaussianPDF x) ^ ℓ : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * x)) =
      ((∫ x : ℝ, stdGaussianPDF x ^ ℓ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using
      (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ stdGaussianPDF x ^ ℓ))
  rw [hlhs] at h0; simpa using Complex.ofReal_inj.mp h0

/-! ### 3. Quantized Gaussian Moments and Normalizing Constant -/

private lemma isBigO_ofReal_stdGaussianPDF_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun x : ℝ ↦ ((stdGaussianPDF x ^ ℓ : ℝ) : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have hrew : (fun x : ℝ ↦ ((stdGaussianPDF x ^ ℓ : ℝ) : ℂ)) = fun x : ℝ ↦
      (((Real.sqrt (2 * Real.pi))⁻¹ ^ ℓ : ℝ) : ℂ) *
        (((|x| ^ 0 * Real.exp (-((ℓ : ℝ) / 2) * x ^ 2) : ℝ) : ℂ)) := by
    ext x; rw [stdGaussianPDF_eq, mul_pow, ← Real.exp_nat_mul, pow_zero, one_mul]
    simp only [Complex.ofReal_mul]; congr 3; ring
  rw [hrew]
  exact (isBigO_ofReal_left
    (isBigO_pow_mul_exp_neg_sq_cocompact 0 (by positivity : (0 : ℝ) < (ℓ : ℝ) / 2))).const_mul_left
    _

/-- Summability of `(stdGaussianPDF (latticePoint a h n k - b)) ^ ℓ` for `1 ≤ ℓ`, `1 ≤ n`. -/
theorem summable_stdGaussianPDF_pow_sub (a b : ℝ) {h : ℝ} (hh : 0 < h)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    Summable fun k : ℤ ↦ stdGaussianPDF (latticePoint a h n k - b) ^ ℓ := by
  have hsum := Complex.summable_ofReal.mp (summable_lattice_of_isBigO
    (isBigO_ofReal_stdGaussianPDF_pow hℓ) ((n : ℝ) * a / Real.sqrt n - b)
    (latticeSpanN_pos hh hn))
  exact hsum.congr fun k ↦ by rw [latticePoint_eq_add]; congr 2; ring

/-- Quantized Gaussian power approximation (`eq:gaussian-moment`, `eq:translation`) on shifted
lattices `x_{n,k} - b` for `1 ≤ ℓ`, `1 ≤ n`, `0 < h`. -/
theorem abs_sum_stdGaussianPDF_pow_sub_integral_le (a b : ℝ) {h : ℝ} (hh : 0 < h)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    |latticeSpanN h n * ∑' k : ℤ, (stdGaussianPDF (latticePoint a h n k - b)) ^ ℓ -
        ∫ x : ℝ, (stdGaussianPDF x) ^ ℓ| ≤
      (2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi)) ^ (ℓ - 1 : ℕ)) *
        (Real.exp (-2 * Real.pi ^ 2 * n / (ℓ * h ^ 2)) /
          (1 - Real.exp (-2 * Real.pi ^ 2 * n / (ℓ * h ^ 2)))) := by
  let f : ℝ → ℂ := fun x ↦ ((stdGaussianPDF x ^ ℓ : ℝ) : ℂ)
  let δ : ℝ := latticeSpanN h n
  let C₀ : ℝ := (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi)) ^ (ℓ - 1 : ℕ)
  let r : ℝ := Real.exp (-2 * Real.pi ^ 2 * n / (ℓ * h ^ 2))
  have hc : Continuous f := by
    have hfun : f = fun x : ℝ ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) ^ ℓ := by
      ext x; dsimp only [f]; rw [stdGaussianPDF_eq, Complex.ofReal_pow]
    rw [hfun]; fun_prop
  have hhat_eq : ∀ t : ℝ, ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x) =
      ((C₀ * Real.exp (-(t ^ 2 / (2 * (ℓ : ℝ)))) : ℝ) : ℂ) := fun t ↦ by
    simpa [f, C₀, Complex.ofReal_pow] using stdGaussianPDF_rpow_fourierIntegral hℓ t
  have hfHat : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    simp_rw [hhat_eq]
    have hrew : (fun t : ℝ ↦ ((C₀ * Real.exp (-(t ^ 2 / (2 * (ℓ : ℝ)))) : ℝ) : ℂ)) =
        fun t : ℝ ↦ (C₀ : ℂ) * (((|t| ^ 0 * Real.exp (-((2 * (ℓ : ℝ))⁻¹) * t ^ 2) : ℝ) : ℂ)) := by
      ext t; simp only [pow_zero, one_mul, Complex.ofReal_mul]; congr 3; ring
    rw [hrew]
    exact (isBigO_ofReal_left
      (isBigO_pow_mul_exp_neg_sq_cocompact 0 (by positivity))).const_mul_left _
  have hC₀ : 0 ≤ C₀ := by positivity
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2) =
      -(2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2)) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have hnorm := norm_mul_tsum_lattice_sub_integral_le hc (isBigO_ofReal_stdGaussianPDF_pow hℓ)
    hfHat ((n : ℝ) * a / Real.sqrt n - b) (latticeSpanN_pos hh hn) (Real.exp_pos _).le hr1
    (A := C₀ * r) fun s hs ↦ by
      rw [hhat_eq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le)]
      change C₀ * Real.exp (-((2 * Real.pi * (s : ℝ) / δ) ^ 2 / (2 * (ℓ : ℝ)))) ≤
        (C₀ * r) * r ^ (s.natAbs - 1)
      rw [mul_assoc C₀ r (r ^ (s.natAbs - 1))]
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      dsimp only [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq := natAbs_sub_one_add_one_le_sq hs
      have hδ_sq : (2 * Real.pi * (s : ℝ) / δ) ^ 2 / (2 * (ℓ : ℝ)) =
          (2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2)) * (s : ℝ) ^ 2 := by
        dsimp only [δ]; rw [two_pi_mul_div_latticeSpanN, div_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity :
        0 ≤ 2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2))
      rw [hδ_sq]
      linarith [show -2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2) +
        ((s.natAbs - 1 : ℕ) : ℝ) * (-2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2)) =
        -(2 * Real.pi ^ 2 * (n : ℝ) / ((ℓ : ℝ) * h ^ 2) * (((s.natAbs - 1 : ℕ) : ℝ) + 1)) by ring]
  have hts : (δ : ℂ) * ∑' k : ℤ, f ((n : ℝ) * a / Real.sqrt n - b + (k : ℝ) * δ) =
      ((latticeSpanN h n * ∑' k : ℤ, stdGaussianPDF (latticePoint a h n k - b) ^ ℓ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul]; congr 2; refine tsum_congr fun k ↦ ?_
    rw [latticePoint_eq_add]; dsimp only [δ]; congr 2; ring
  have hint : ∫ x : ℝ, f x = ((∫ x : ℝ, stdGaussianPDF x ^ ℓ : ℝ) : ℂ) := integral_ofReal
  rw [hts, hint, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq (by dsimp only [C₀, r]; ring)

/-- Upper bound for the `ℓ = 1` shifted Gaussian lattice sum (`eq:translation`). -/
theorem sum_stdGaussianPDF_sub_le (a b : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) :
    latticeSpanN h n * ∑' k : ℤ, stdGaussianPDF (latticePoint a h n k - b) ≤
      1 + 2 * Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) /
        (1 - Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2)) := by
  have h1 := abs_sum_stdGaussianPDF_pow_sub_integral_le a b hh hn (ℓ := 1) le_rfl
  rw [show ∫ x : ℝ, stdGaussianPDF x ^ 1 = 1 by
    simpa using integral_stdGaussianPDF_pow (ℓ := 1) le_rfl] at h1
  simp only [pow_one, Nat.cast_one, Real.one_rpow, mul_one, Nat.sub_self, pow_zero, div_one,
    one_mul, ← mul_div_assoc] at h1
  linarith [le_abs_self
    (latticeSpanN h n * ∑' k : ℤ, stdGaussianPDF (latticePoint a h n k - b) - 1)]

/-- Quantitative bound `|Q_n - 1| ≤ 2 * e^{-2π² n / h²} / (1 - e^{-2π² n / h²})`
(`eq:normalizing-const`). -/
theorem abs_quantizedGaussianMassSum_sub_one_le (a : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    |quantizedGaussianMassSum a h n - 1| ≤
      2 * Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) /
        (1 - Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2)) := by
  have h1 := abs_sum_stdGaussianPDF_pow_sub_integral_le a 0 hh hn (ℓ := 1) le_rfl
  have hQ : quantizedGaussianMassSum a h n =
      latticeSpanN h n * ∑' k : ℤ, (stdGaussianPDF (latticePoint a h n k - 0)) ^ 1 := by
    rw [quantizedGaussianMassSum_def]; simp_rw [quantizedGaussianWeight_def, sub_zero, pow_one]
    rw [tsum_mul_left]
  rw [← hQ, show ∫ x : ℝ, stdGaussianPDF x ^ 1 = 1 by
    simpa using integral_stdGaussianPDF_pow (ℓ := 1) le_rfl] at h1
  simp only [Nat.cast_one, Real.one_rpow, mul_one, Nat.sub_self, pow_zero, div_one, one_mul] at h1
  exact h1.trans_eq (by ring)

/-- Convergence of the normalizing constant `Q_n → 1` as `n → ∞`. -/
theorem tendsto_quantizedGaussianMassSum_one (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (quantizedGaussianMassSum a h) atTop (𝓝 1) := by
  let r : ℝ := Real.exp (-2 * Real.pi ^ 2 / h ^ 2)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -2 * Real.pi ^ 2 / h ^ 2 = -(2 * Real.pi ^ 2 / h ^ 2) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr1
  have hlim : Tendsto (fun n : ℕ ↦ 2 * r ^ n / (1 - r ^ n)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (hpow.const_mul 2).div (tendsto_const_nhds.sub hpow) (by norm_num)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrn : Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) = r ^ n := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.norm_eq_abs, ← hrn]; exact abs_quantizedGaussianMassSum_sub_one_le a hh hn

/-! ### 4. Uniform Modulated Gaussian Summation (`lem:uniform-gaussian-summation`) -/

/-- Uniform modulated Gaussian summation bound (`lem:uniform-gaussian-summation`) for
`|u| ≤ π / h`, `1 ≤ n`, `0 < h`. -/
theorem norm_sum_stdGaussianPDF_mul_cexp_sub_le (a b u : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) (hu : |u| ≤ Real.pi / h) :
    ‖(latticeSpanN h n : ℂ) *
        ∑' k : ℤ, (stdGaussianPDF (latticePoint a h n k - b) : ℂ) *
          Complex.exp (Complex.I * Real.sqrt n * u * (latticePoint a h n k - b)) -
        Complex.exp (-((n : ℝ) * u ^ 2 / 2 : ℝ))‖ ≤
      (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
        Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)) := by
  let f : ℝ → ℂ := fun x ↦
    (stdGaussianPDF (x - b) : ℂ) * Complex.exp (Complex.I * Real.sqrt n * u * (x - b))
  have hc : Continuous f := by
    have hfun : f = fun x : ℝ ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - b) ^ 2 / 2)) : ℂ) *
          Complex.exp (Complex.I * Real.sqrt n * u * (x - b)) := by
      ext x; dsimp only [f]; rw [stdGaussianPDF_eq]; push_cast; rfl
    rw [hfun]; fun_prop
  have hf : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine (IsBigO.of_bound (Real.sqrt (2 * Real.pi))⁻¹ (Eventually.of_forall fun x ↦ ?_)).trans
      (isBigO_exp_neg_mul_sq_shift_cocompact (c := 1 / 2) (by norm_num) (-b))
    dsimp only [f]
    rw [norm_mul, ← Complex.ofReal_sub,
      show Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * ((x - b : ℝ) : ℂ) =
        ((Real.sqrt n * u * (x - b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, stdGaussianPDF_eq,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_of_eq (by ring_nf)
  have hhat_eq : ∀ t : ℝ, ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x) =
      Complex.exp (Complex.I * t * b) *
        Complex.exp (-(((t + Real.sqrt n * u) ^ 2 / 2 : ℝ) : ℂ)) := by
    intro t; rw [← integral_add_right_eq_self _ b]
    have hrew : (fun y : ℝ ↦ f (y + b) * Complex.exp (Complex.I * t * ↑(y + b))) =
        fun y : ℝ ↦ Complex.exp (Complex.I * t * b) * (((stdGaussianPDF y) ^ 1 : ℂ) *
          Complex.exp (Complex.I * ((t + Real.sqrt n * u : ℝ) : ℂ) * y)) := by
      ext y; dsimp only [f]; rw [add_sub_cancel_right, pow_one, mul_assoc (stdGaussianPDF y : ℂ),
        ← Complex.exp_add, show Complex.I * Real.sqrt n * u * (↑(y + b) - ↑b) +
          Complex.I * t * ↑(y + b) =
          Complex.I * t * b + Complex.I * ((t + Real.sqrt n * u : ℝ) : ℂ) * y by push_cast; ring,
        Complex.exp_add, mul_left_comm]
    rw [hrew, integral_const_mul, stdGaussianPDF_rpow_fourierIntegral le_rfl (t + Real.sqrt n * u)]
    simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, pow_zero, div_one, one_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, mul_one]
  have hfHat : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    simp_rw [hhat_eq]
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)).trans
      (isBigO_exp_neg_mul_sq_shift_cocompact (c := 1 / 2) (by norm_num) (Real.sqrt n * u))
    rw [one_mul, norm_mul,
      show Complex.I * (t : ℂ) * (b : ℂ) = ((t * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Complex.neg_re,
      Complex.ofReal_re, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_of_eq (by ring_nf)
  let δ : ℝ := latticeSpanN h n
  let r : ℝ := Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2)
  let A : ℝ := Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -(n : ℝ) * Real.pi ^ 2 / h ^ 2 = -((n : ℝ) * Real.pi ^ 2 / h ^ 2) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have hnorm := norm_mul_tsum_lattice_sub_integral_le hc hf hfHat ((n : ℝ) * a / Real.sqrt n)
    (latticeSpanN_pos hh hn) (Real.exp_pos _).le hr1 (A := A) fun s hs ↦ by
      rw [hhat_eq, norm_mul,
        show Complex.I * ((2 * Real.pi * s / δ : ℝ) : ℂ) * (b : ℂ) =
          ((2 * Real.pi * s / δ * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re]
      dsimp only [A, r]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq_eq : (2 * Real.pi * (s : ℝ) / δ + Real.sqrt n * u) ^ 2 / 2 =
          (n : ℝ) / 2 * (2 * Real.pi * (s : ℝ) / h + u) ^ 2 := by
        rw [show 2 * Real.pi * (s : ℝ) / δ + Real.sqrt n * u =
          Real.sqrt n * (2 * Real.pi * (s : ℝ) / h + u) by
            dsimp only [δ]; rw [two_pi_mul_div_latticeSpanN]; ring,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hcast_m : ((s.natAbs - 1 : ℕ) : ℝ) + 1 = (s.natAbs : ℝ) := by
        rw [Nat.cast_sub (Int.natAbs_pos.mpr hs), Nat.cast_one, sub_add_cancel]
      have hs_abs : |(s : ℝ)| = (s.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have htri : |2 * Real.pi * (s : ℝ) / h| - |u| ≤ |2 * Real.pi * (s : ℝ) / h + u| := by
        simpa [sub_neg_eq_add, abs_neg] using
          abs_sub_abs_le_abs_sub (2 * Real.pi * (s : ℝ) / h) (-u)
      have habs_s : |2 * Real.pi * (s : ℝ) / h| = 2 * Real.pi * (s.natAbs : ℝ) / h := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, hs_abs,
          abs_of_pos hh]
      have hlower : (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * Real.pi / h ≤
          |2 * Real.pi * (s : ℝ) / h + u| := by
        linarith [show (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * Real.pi / h =
          2 * Real.pi * (s.natAbs : ℝ) / h - Real.pi / h by rw [← hcast_m]; ring]
      have hsq_ge : (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * Real.pi ^ 2 / h ^ 2 ≤
          (2 * Real.pi * (s : ℝ) / h + u) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlower 2
        rw [sq_abs] at h1
        have h2 : 2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1 ≤ (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (s.natAbs - 1)]
        calc (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * Real.pi ^ 2 / h ^ 2
            = (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * (Real.pi ^ 2 / h ^ 2) := by ring
          _ ≤ (2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) ^ 2 * (Real.pi ^ 2 / h ^ 2) := by gcongr
          _ = ((2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * Real.pi / h) ^ 2 := by ring
          _ ≤ (2 * Real.pi * (s : ℝ) / h + u) ^ 2 := h1
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ (n : ℝ) / 2)
      rw [hsq_eq]
      linarith [show -(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2) +
        ((s.natAbs - 1 : ℕ) : ℝ) * (-(n : ℝ) * Real.pi ^ 2 / h ^ 2) =
        -((n : ℝ) / 2 * ((2 * ((s.natAbs - 1 : ℕ) : ℝ) + 1) * Real.pi ^ 2 / h ^ 2)) by ring]
  have hlhs : (δ : ℂ) * ∑' k : ℤ, f ((n : ℝ) * a / Real.sqrt n + (k : ℝ) * δ) =
      (latticeSpanN h n : ℂ) * ∑' k : ℤ, (stdGaussianPDF (latticePoint a h n k - b) : ℂ) *
        Complex.exp (Complex.I * Real.sqrt n * u * (latticePoint a h n k - b)) := by
    congr 1; refine tsum_congr fun k ↦ ?_; dsimp only [f, δ]; rw [← latticePoint_eq_add]
  have hint0 : ∫ x : ℝ, f x = Complex.exp (-((n : ℝ) * u ^ 2 / 2 : ℝ)) := by
    have h0 := hhat_eq 0
    have hsqn : (0 + Real.sqrt n * u) ^ 2 / 2 = (n : ℝ) * u ^ 2 / 2 := by
      rw [zero_add, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one,
      hsqn] at h0
    exact h0
  rw [hlhs, hint0] at hnorm; exact hnorm.trans_eq (by dsimp only [A, r]; ring)

/-! ### 5. Repaired Polynomial Gaussian Moments (`lem:gaussian-moment-a`) -/

private lemma integrable_pow_mul_stdGaussianPDF (r : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ r * stdGaussianPDF x) := by
  have hr := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    (s := (r : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  refine (hr.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [stdGaussianPDF_eq, Real.rpow_natCast]
  rw [show -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 by ring]; ring

/-- Integrability of `x ↦ f.eval x * stdGaussianPDF x` for any polynomial `f : Polynomial ℝ`. -/
theorem integrable_eval_mul_stdGaussianPDF (f : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ f.eval x * stdGaussianPDF x) := by
  have hrew : (fun x : ℝ ↦ f.eval x * stdGaussianPDF x) = fun x : ℝ ↦
      ∑ r ∈ Finset.range (f.natDegree + 1), f.coeff r * (x ^ r * stdGaussianPDF x) := by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  exact integrable_finsetSum _ fun r _ ↦ (integrable_pow_mul_stdGaussianPDF r).const_mul _

private lemma isBigO_ofReal_pow_mul_stdGaussianPDF (r : ℕ) :
    (fun x : ℝ ↦ ((x ^ r * stdGaussianPDF x : ℝ) : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have h1 := (isBigO_ofReal_left (isBigO_pow_mul_exp_neg_sq_cocompact r
    (by norm_num : (0 : ℝ) < 1 / 2))).const_mul_left (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
  refine IsBigO.trans ?_ h1
  refine IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
  rw [one_mul, ← Complex.ofReal_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, stdGaussianPDF_eq, abs_mul, abs_pow, abs_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_nonneg (Real.exp_pos _).le]
  exact le_of_eq (by rw [show -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 by ring]; ring)

private lemma summable_pow_mul_quantizedGaussianWeight (a : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    Summable fun k : ℤ ↦ latticePoint a h n k ^ r * quantizedGaussianWeight a h n k := by
  have hsum := Complex.summable_ofReal.mp (summable_lattice_of_isBigO
    (isBigO_ofReal_pow_mul_stdGaussianPDF r) ((n : ℝ) * a / Real.sqrt n)
    (latticeSpanN_pos hh hn))
  refine (hsum.mul_left (latticeSpanN h n)).congr fun k ↦ ?_
  rw [quantizedGaussianWeight_def, latticePoint_eq_add]; ring

/-- Summability of `k ↦ f.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k`
for any polynomial `f : Polynomial ℝ`, `0 < h`, `1 ≤ n`. -/
theorem summable_eval_mul_quantizedGaussianWeight (f : Polynomial ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : ℤ ↦ f.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k := by
  have hrew : (fun k : ℤ ↦ f.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k) =
      fun k : ℤ ↦ ∑ r ∈ Finset.range (f.natDegree + 1),
        f.coeff r * (latticePoint a h n k ^ r * quantizedGaussianWeight a h n k) := by
    ext k; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  exact summable_sum fun r _ ↦ (summable_pow_mul_quantizedGaussianWeight a hh hn r).mul_left _

private lemma exists_abs_sum_pow_mul_quantizedGaussianWeight_sub_integral_le (r : ℕ) :
    ∃ M ≥ 0, ∀ (a h : ℝ), 0 < h → ∀ n : ℕ, 1 ≤ n →
      |∑' k : ℤ, latticePoint a h n k ^ r * quantizedGaussianWeight a h n k -
          ∫ x : ℝ, x ^ r * stdGaussianPDF x| ≤
        M * (Real.exp (-Real.pi ^ 2 * n / h ^ 2) / (1 - Real.exp (-Real.pi ^ 2 * n / h ^ 2))) := by
  let H : Polynomial ℝ := (Polynomial.hermite r).map (algebraMap ℤ ℝ)
  let M₀ : ℝ := ∑ j ∈ Finset.range (H.natDegree + 1),
    |H.coeff j| * (1 + (j.factorial : ℝ) / (1 / 4 : ℝ) ^ j)
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (by positivity)
  have hH_bd : ∀ t : ℝ, |H.eval t| * Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤ M₀ := fun t ↦ by
    have hev : |H.eval t| ≤ ∑ j ∈ Finset.range (H.natDegree + 1), |H.coeff j| * |t| ^ j := by
      rw [Polynomial.eval_eq_sum_range]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow])
    calc |H.eval t| * Real.exp (-(1 / 4 : ℝ) * t ^ 2)
        ≤ (∑ j ∈ Finset.range (H.natDegree + 1), |H.coeff j| * |t| ^ j) *
            Real.exp (-(1 / 4 : ℝ) * t ^ 2) := mul_le_mul_of_nonneg_right hev (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range (H.natDegree + 1),
            |H.coeff j| * (|t| ^ j * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ M₀ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (abs_pow_mul_exp_neg_sq_le j (by norm_num) t) (abs_nonneg _)
  refine ⟨2 * M₀, by positivity, fun a h hh n hn ↦ ?_⟩
  let g : ℝ → ℂ := fun x ↦ ((x ^ r * stdGaussianPDF x : ℝ) : ℂ)
  have hc : Continuous g := by
    have hfun : g = fun x : ℝ ↦
        ((x ^ r * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) : ℝ) : ℂ) := by
      ext x; dsimp only [g]; rw [stdGaussianPDF_eq]
    rw [hfun]; fun_prop
  have hhat_eq : ∀ t : ℝ, ∫ x : ℝ, g x * Complex.exp (Complex.I * t * x) =
      Complex.I ^ r * ((H.eval t : ℝ) : ℂ) * Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := fun t ↦ by
    have hg_eq : (fun x : ℝ ↦ g x * Complex.exp (Complex.I * t * x)) = fun x : ℝ ↦
        ((x ^ r * gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (Complex.I * t * x) := by
      ext x; dsimp only [g]; rw [stdGaussianPDF_def]
    rw [hg_eq, integral_pow_mul_gaussianPDFReal_cexp r t]
    congr 2; dsimp only [H]; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hhat_norm : ∀ t : ℝ, ‖∫ x : ℝ, g x * Complex.exp (Complex.I * t * x)‖ ≤
      M₀ * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := fun t ↦ by
    rw [hhat_eq, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      show Real.exp (-(t ^ 2 / 2)) =
        Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hH_bd t) (Real.exp_pos _).le
  have hfHat : (fun t : ℝ ↦ ∫ x : ℝ, g x * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    have hbd : IsBigO (cocompact ℝ) (fun t : ℝ ↦ ∫ x : ℝ, g x * Complex.exp (Complex.I * t * x))
        fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
      IsBigO.of_bound M₀ (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hhat_norm t)
    have h2 := isBigO_pow_mul_exp_neg_sq_cocompact 0 (by norm_num : (0 : ℝ) < 1 / 4)
    simp only [pow_zero, one_mul] at h2; exact hbd.trans h2
  let δ : ℝ := latticeSpanN h n
  let q : ℝ := Real.exp (-Real.pi ^ 2 * n / h ^ 2)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -Real.pi ^ 2 * (n : ℝ) / h ^ 2 = -(Real.pi ^ 2 * (n : ℝ) / h ^ 2) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have hnorm := norm_mul_tsum_lattice_sub_integral_le hc (isBigO_ofReal_pow_mul_stdGaussianPDF r)
    hfHat ((n : ℝ) * a / Real.sqrt n) (latticeSpanN_pos hh hn) (Real.exp_pos _).le hq1
    (A := M₀ * q) fun s hs ↦ by
      refine (hhat_norm (2 * Real.pi * s / δ)).trans ?_
      rw [mul_assoc M₀ q (q ^ (s.natAbs - 1))]
      refine mul_le_mul_of_nonneg_left ?_ hM₀
      dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq := natAbs_sub_one_add_one_le_sq hs
      have hquad : -(1 / 4 : ℝ) * (2 * Real.pi * (s : ℝ) / δ) ^ 2 =
          -(Real.pi ^ 2 * (n : ℝ) / h ^ 2) * (s : ℝ) ^ 2 := by
        dsimp only [δ]; rw [two_pi_mul_div_latticeSpanN, div_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity :
        0 ≤ Real.pi ^ 2 * (n : ℝ) / h ^ 2)
      rw [hquad]
      linarith [show -Real.pi ^ 2 * (n : ℝ) / h ^ 2 +
        ((s.natAbs - 1 : ℕ) : ℝ) * (-Real.pi ^ 2 * (n : ℝ) / h ^ 2) =
        -(Real.pi ^ 2 * (n : ℝ) / h ^ 2 * (((s.natAbs - 1 : ℕ) : ℝ) + 1)) by ring]
  have hts : (δ : ℂ) * ∑' k : ℤ, g ((n : ℝ) * a / Real.sqrt n + (k : ℝ) * δ) =
      ((∑' k : ℤ, latticePoint a h n k ^ r * quantizedGaussianWeight a h n k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [quantizedGaussianWeight_def, latticePoint_eq_add]; dsimp only [δ]; ring
  have hint : ∫ x : ℝ, g x = ((∫ x : ℝ, x ^ r * stdGaussianPDF x : ℝ) : ℂ) := integral_ofReal
  rw [hts, hint, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq (by dsimp only [q]; ring)

/-- Repaired polynomial Gaussian moment bound (`lem:gaussian-moment-a`). -/
theorem exists_abs_sum_eval_mul_quantizedGaussianWeight_sub_integral_le
    (f : Polynomial ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n →
      |∑' k : ℤ, f.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k -
          ∫ x : ℝ, f.eval x * stdGaussianPDF x| ≤
        C * (Real.exp (-Real.pi ^ 2 * n / h ^ 2) / (1 - Real.exp (-Real.pi ^ 2 * n / h ^ 2))) := by
  choose M hM_nn hM_bd using exists_abs_sum_pow_mul_quantizedGaussianWeight_sub_integral_le
  refine ⟨∑ r ∈ Finset.range (f.natDegree + 1), |f.coeff r| * M r,
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (hM_nn r), fun n hn ↦ ?_⟩
  have htsum_eq : ∑' k : ℤ, f.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k =
      ∑ r ∈ Finset.range (f.natDegree + 1), f.coeff r *
        ∑' k : ℤ, latticePoint a h n k ^ r * quantizedGaussianWeight a h n k := by
    have hfun : (fun k : ℤ ↦ f.eval (latticePoint a h n k) * quantizedGaussianWeight a h n k) =
        fun k : ℤ ↦ ∑ r ∈ Finset.range (f.natDegree + 1),
          f.coeff r * (latticePoint a h n k ^ r * quantizedGaussianWeight a h n k) := by
      ext k; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, Summable.tsum_finsetSum fun r _ ↦
      (summable_pow_mul_quantizedGaussianWeight a hh hn r).mul_left _]
    exact Finset.sum_congr rfl fun r _ ↦ tsum_mul_left
  have hint_eq : ∫ x : ℝ, f.eval x * stdGaussianPDF x =
      ∑ r ∈ Finset.range (f.natDegree + 1), f.coeff r * ∫ x : ℝ, x ^ r * stdGaussianPDF x := by
    have hfun : (fun x : ℝ ↦ f.eval x * stdGaussianPDF x) = fun x : ℝ ↦
        ∑ r ∈ Finset.range (f.natDegree + 1), f.coeff r * (x ^ r * stdGaussianPDF x) := by
      ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun r _ ↦ (integrable_pow_mul_stdGaussianPDF r).const_mul _]
    exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
  rw [htsum_eq, hint_eq, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM_bd r a h hh n hn) (abs_nonneg _)

/-! ### 6. Gaussian Tail Moment Approximation (`lem:gaussian-moment-tail`) -/

/-- The map `x ↦ x ^ ℓ * stdGaussianPDF x` is strictly antitone on `[√ℓ, ∞)`. -/
theorem strictAntiOn_pow_mul_stdGaussianPDF (ℓ : ℕ) :
    StrictAntiOn (fun x : ℝ ↦ x ^ ℓ * stdGaussianPDF x) (Set.Ici (Real.sqrt ℓ)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · intro x hx y hy hxy
    simp only [pow_zero, one_mul, stdGaussianPDF_eq]
    rw [Nat.cast_zero, Real.sqrt_zero, Set.mem_Ici] at hx hy
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith))
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
    · rw [show (fun x : ℝ ↦ x ^ ℓ * stdGaussianPDF x) = fun x : ℝ ↦
          x ^ ℓ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) from
        funext fun x ↦ by rw [stdGaussianPDF_eq]]
      fun_prop
    · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
      have hsq_ge1 : 1 ≤ Real.sqrt ℓ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hℓ)
      have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx.le
      have hsq : (ℓ : ℝ) < x ^ 2 := by
        rw [← Real.sq_sqrt (Nat.cast_nonneg ℓ)]
        exact pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) two_ne_zero
      have hpdf : HasDerivAt stdGaussianPDF (-x * stdGaussianPDF x) x := by
        rw [funext stdGaussianPDF_eq]
        convert ((((hasDerivAt_pow 2 x).div_const 2).neg).exp).const_mul
          (Real.sqrt (2 * Real.pi))⁻¹ using 1
        simp only [Pi.neg_apply]; ring
      have hderiv : HasDerivAt (fun y : ℝ ↦ y ^ ℓ * stdGaussianPDF y)
          (x ^ (ℓ - 1) * ((ℓ : ℝ) - x ^ 2) * stdGaussianPDF x) x := by
        refine ((hasDerivAt_pow ℓ x).mul hpdf).congr_deriv ?_
        have hpow : x ^ ℓ = x ^ (ℓ - 1) * x := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
        rw [hpow]; ring
      rw [hderiv.deriv]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (pow_pos hx_pos _) (sub_neg.mpr hsq)) (stdGaussianPDF_pos x)

/-- Integrability of `x ↦ |x| ^ ℓ * stdGaussianPDF x` on `ℝ` for every `ℓ : ℕ`. -/
theorem integrable_abs_pow_mul_stdGaussianPDF (ℓ : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ ℓ * stdGaussianPDF x) := by
  refine (integrable_pow_mul_stdGaussianPDF ℓ).norm.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (stdGaussianPDF_nonneg x)]

/-- Summability of `k ↦ |x_{n,k}| ^ ℓ * q_{n,k}` for every `ℓ : ℕ`, `1 ≤ n`, `0 < h`. -/
theorem summable_abs_pow_mul_quantizedGaussianWeight (a : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    Summable fun k : ℤ ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k := by
  have h1 := (isBigO_ofReal_left (isBigO_pow_mul_exp_neg_sq_cocompact ℓ
    (by norm_num : (0 : ℝ) < 1 / 2))).const_mul_left (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
  have hf : (fun x : ℝ ↦ ((|x| ^ ℓ * stdGaussianPDF x : ℝ) : ℂ))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine h1.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [stdGaussianPDF_eq, ← Complex.ofReal_mul]
    congr 1; rw [show -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 by ring]; ring
  have hsum := Complex.summable_ofReal.mp (summable_lattice_of_isBigO hf
    ((n : ℝ) * a / Real.sqrt n) (latticeSpanN_pos hh hn))
  refine (hsum.mul_left (latticeSpanN h n)).congr fun k ↦ ?_
  rw [quantizedGaussianWeight_def, latticePoint_eq_add]; ring

/-- Upper-ray quantized Gaussian tail moment bound (`lem:gaussian-moment-tail`, `x_{n,k} ≥ M`). -/
theorem abs_tsum_abs_pow_mul_quantizedGaussianWeight_upper_tail_le
    (a : ℝ) {h M : ℝ} (hh : 0 < h) {n ℓ : ℕ} (hn : 1 ≤ n) (hM : Real.sqrt ℓ < M) :
    |∑' k : ℤ, Set.indicator {k : ℤ | M ≤ latticePoint a h n k}
          (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k -
        ∫ x in Set.Ici M, |x| ^ ℓ * stdGaussianPDF x| ≤
      latticeSpanN h n * M ^ ℓ * stdGaussianPDF M := by
  let g : ℝ → ℝ := fun x ↦ |x| ^ ℓ * stdGaussianPDF x
  let δ : ℝ := latticeSpanN h n
  have hδ : 0 < δ := latticeSpanN_pos hh hn
  have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) ℓ)
    (stdGaussianPDF_nonneg x)
  have hg_anti : AntitoneOn g (Set.Ici M) := fun x hx y hy hxy ↦ by
    have hx_le : Real.sqrt ℓ ≤ x := hM.le.trans hx
    have hy_le : Real.sqrt ℓ ≤ y := hM.le.trans hy
    dsimp only [g]
    rw [abs_of_nonneg ((Real.sqrt_nonneg _).trans hx_le),
      abs_of_nonneg ((Real.sqrt_nonneg _).trans hy_le)]
    exact (strictAntiOn_pow_mul_stdGaussianPDF ℓ).antitoneOn hx_le hy_le hxy
  let k₀ : ℤ := ⌈(M * Real.sqrt n - (n : ℝ) * a) / h⌉
  let u : ℕ → ℝ := fun m ↦ latticePoint a h n (k₀ + m)
  have hmem_iff : ∀ k : ℤ, M ≤ latticePoint a h n k ↔ k₀ ≤ k := fun k ↦ by
    have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [latticePoint_def, le_div_iff₀ hsqn, ← sub_le_iff_le_add', ← div_le_iff₀ hh]
    exact Int.ceil_le.symm
  have hu0_ge : M ≤ u 0 := by
    dsimp only [u]; rw [Nat.cast_zero, add_zero]; exact (hmem_iff k₀).mpr le_rfl
  have hu0_lt : u 0 < M + δ := by
    have hmul := mul_lt_mul_of_pos_right
      (Int.ceil_lt_add_one ((M * Real.sqrt n - (n : ℝ) * a) / h)) hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hmul
    have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    dsimp only [u, δ]
    rw [Nat.cast_zero, add_zero, latticePoint_def, latticeSpanN_def,
      ← show (M * Real.sqrt n + h) / Real.sqrt n = M + h / Real.sqrt n by field_simp [hsqn.ne'],
      div_lt_div_iff_of_pos_right hsqn]
    linarith
  have hu_step : ∀ m : ℕ, u (m + 1) - u m = δ := fun m ↦ by
    dsimp only [u, δ]; push_cast; rw [← add_assoc, latticePoint_succ_sub]
  have hu_eq : ∀ m : ℕ, u m = u 0 + (m : ℝ) * δ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => push_cast; linarith [hu_step m]
  have hu_mono : StrictMono u := fun m₁ m₂ hm ↦ by
    rw [hu_eq m₁, hu_eq m₂]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm) hδ]
  have hu_le : ∀ m : ℕ, M ≤ u m := fun m ↦ hu0_ge.trans (hu_mono.monotone (Nat.zero_le m))
  have hIci_eq : Set.Ici M = Set.Ico M (u 0) ∪ ⋃ m : ℕ, Set.Ico (u m) (u (m + 1)) := by
    ext x; constructor
    · intro hx
      by_cases hxu : x < u 0
      · exact Or.inl ⟨hx, hxu⟩
      · refine Or.inr (Set.mem_iUnion.mpr ?_)
        have hx0 : u 0 ≤ x := le_of_not_gt hxu
        let m : ℕ := Nat.floor ((x - u 0) / δ)
        refine ⟨m, ?_, ?_⟩
        · rw [hu_eq m]
          linarith [(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx0) hδ.le))]
        · rw [hu_eq (m + 1)]; push_cast
          linarith [(div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x - u 0) / δ))]
    · rintro (⟨hx1, _⟩ | hx)
      · exact hx1
      · obtain ⟨m, hm1, _⟩ := Set.mem_iUnion.mp hx; exact (hu_le m).trans hm1
  have hdisj_head : Disjoint (Set.Ico M (u 0)) (⋃ m : ℕ, Set.Ico (u m) (u (m + 1))) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    obtain ⟨m, hm1, _⟩ := Set.mem_iUnion.mp hx2
    linarith [hx1.2, hu_mono.monotone (Nat.zero_le m), hm1]
  have hdisj_tail : Pairwise (Disjoint on fun m : ℕ ↦ Set.Ico (u m) (u (m + 1))) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx1 hx2
    linarith [hx1.2, hx2.1, hu_mono.monotone (by omega : m₁ + 1 ≤ m₂)]
  have hg_int := integrable_abs_pow_mul_stdGaussianPDF ℓ
  have hsum_int : HasSum (fun m : ℕ ↦ ∫ x in Set.Ico (u m) (u (m + 1)), g x)
      (∫ x in ⋃ m : ℕ, Set.Ico (u m) (u (m + 1)), g x) :=
    hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj_tail hg_int.integrableOn
  have hI_split : ∫ x in Set.Ici M, g x =
      (∫ x in Set.Ico M (u 0), g x) + ∑' m : ℕ, ∫ x in Set.Ico (u m) (u (m + 1)), g x := by
    rw [hIci_eq, setIntegral_union hdisj_head (MeasurableSet.iUnion fun _ ↦ measurableSet_Ico)
      hg_int.integrableOn hg_int.integrableOn, hsum_int.tsum_eq]
  have hsum_full := summable_abs_pow_mul_quantizedGaussianWeight a hh hn ℓ
  have hinj : Function.Injective (fun m : ℕ ↦ k₀ + (m : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)
  have hS_nat : (∑' k : ℤ, Set.indicator {k : ℤ | M ≤ latticePoint a h n k}
      (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k) =
      ∑' m : ℕ, g (u m) * δ := by
    have hsupp : Function.support (Set.indicator {k : ℤ | M ≤ latticePoint a h n k}
        (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k)) ⊆
        Set.range (fun m : ℕ ↦ k₀ + (m : ℤ)) := by
      intro k hk; by_contra hnot; apply hk; apply Set.indicator_of_notMem
      rw [Set.mem_ofPred_eq, hmem_iff]; intro hle
      exact hnot ⟨(k - k₀).toNat, by dsimp only; rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle),
        add_sub_cancel]⟩
    rw [← hinj.tsum_eq hsupp]; refine tsum_congr fun m ↦ ?_
    rw [Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hmem_iff]; omega)]
    dsimp only [g, u, δ]; rw [quantizedGaussianWeight_def]; ring
  have hS_summ : Summable fun m : ℕ ↦ g (u m) * δ :=
    (hsum_full.comp_injective hinj).congr fun m ↦ by
      dsimp only [Function.comp_apply, g, u, δ]; rw [quantizedGaussianWeight_def]; ring
  have hint_const : ∀ a₁ b₁ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c) (Set.Ico a₁ b₁) := fun _ _ _ ↦
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hvol_cell : ∀ (m : ℕ) (c : ℝ), ∫ _ in Set.Ico (u m) (u (m + 1)), c = c * δ := fun m c ↦ by
    rw [setIntegral_const, Real.volume_real_Ico_of_le (hu_mono.monotone (Nat.le_succ m)),
      smul_eq_mul, hu_step m, mul_comm]
  have hcell_le : ∀ m : ℕ, ∫ x in Set.Ico (u m) (u (m + 1)), g x ≤ g (u m) * δ := fun m ↦
    (setIntegral_mono_on hg_int.integrableOn (hint_const _ _ _) measurableSet_Ico fun x hx ↦
      hg_anti (hu_le m) ((hu_le m).trans hx.1) hx.1).trans_eq (hvol_cell m (g (u m)))
  have hcell_ge : ∀ m : ℕ, g (u (m + 1)) * δ ≤ ∫ x in Set.Ico (u m) (u (m + 1)), g x := fun m ↦
    (hvol_cell m (g (u (m + 1)))).symm.trans_le (setIntegral_mono_on (hint_const _ _ _)
      hg_int.integrableOn measurableSet_Ico fun x hx ↦
      hg_anti ((hu_le m).trans hx.1) (hu_le (m + 1)) hx.2.le)
  have hhead_nn : 0 ≤ ∫ x in Set.Ico M (u 0), g x :=
    setIntegral_nonneg measurableSet_Ico fun x _ ↦ hg_nn x
  have hhead_le : ∫ x in Set.Ico M (u 0), g x ≤ g M * δ := by
    have hvol : ∫ _ in Set.Ico M (u 0), g M = g M * (u 0 - M) := by
      rw [setIntegral_const, Real.volume_real_Ico_of_le hu0_ge, smul_eq_mul, mul_comm]
    have hmono : ∫ x in Set.Ico M (u 0), g x ≤ g M * (u 0 - M) :=
      (setIntegral_mono_on hg_int.integrableOn (hint_const _ _ _) measurableSet_Ico
        fun x hx ↦ hg_anti Set.self_mem_Ici hx.1 hx.1).trans_eq hvol
    exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (hg_nn M))
  have htail_le : ∑' m : ℕ, ∫ x in Set.Ico (u m) (u (m + 1)), g x ≤ ∑' m : ℕ, g (u m) * δ :=
    Summable.tsum_le_tsum hcell_le hsum_int.summable hS_summ
  have htail_ge : (∑' m : ℕ, g (u m) * δ) - g M * δ ≤
      ∑' m : ℕ, ∫ x in Set.Ico (u m) (u (m + 1)), g x := by
    have hS_shift := hS_summ.tsum_eq_zero_add
    have hge_shift : ∑' m : ℕ, g (u (m + 1)) * δ ≤
        ∑' m : ℕ, ∫ x in Set.Ico (u m) (u (m + 1)), g x :=
      Summable.tsum_le_tsum hcell_ge ((summable_nat_add_iff 1).mpr hS_summ) hsum_int.summable
    linarith [mul_le_mul_of_nonneg_right (hg_anti Set.self_mem_Ici hu0_ge hu0_ge) hδ.le]
  have hgM_eq : g M * δ = latticeSpanN h n * M ^ ℓ * stdGaussianPDF M := by
    dsimp only [g, δ]; rw [abs_of_pos hM_pos]; ring
  rw [hS_nat, hI_split, ← hgM_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lower-ray quantized Gaussian tail moment bound (`lem:gaussian-moment-tail` for
`x_{n,k} ≤ -M`). -/
theorem abs_tsum_abs_pow_mul_quantizedGaussianWeight_lower_tail_le
    (a : ℝ) {h M : ℝ} (hh : 0 < h) {n ℓ : ℕ} (hn : 1 ≤ n) (hM : Real.sqrt ℓ < M) :
    |∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k ≤ -M}
          (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k -
        ∫ x in Set.Iic (-M), |x| ^ ℓ * stdGaussianPDF x| ≤
      latticeSpanN h n * M ^ ℓ * stdGaussianPDF M := by
  have hup := abs_tsum_abs_pow_mul_quantizedGaussianWeight_upper_tail_le (-a) hh hn hM
  have hpt : ∀ k : ℤ, latticePoint a h n (-k) = -latticePoint (-a) h n k := fun k ↦ by
    rw [latticePoint_def, latticePoint_def]; push_cast; ring
  have hwt : ∀ k : ℤ, quantizedGaussianWeight a h n (-k) = quantizedGaussianWeight (-a) h n k :=
    fun k ↦ by
      rw [quantizedGaussianWeight_def, quantizedGaussianWeight_def, hpt, stdGaussianPDF_neg]
  have hsum_eq : (∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k ≤ -M}
      (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k) =
      ∑' k : ℤ, Set.indicator {k : ℤ | M ≤ latticePoint (-a) h n k}
        (fun k ↦ |latticePoint (-a) h n k| ^ ℓ * quantizedGaussianWeight (-a) h n k) k := by
    rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun k ↦ ?_; rw [Equiv.neg_apply]
    by_cases hk : M ≤ latticePoint (-a) h n k
    · have hk' : latticePoint a h n (-k) ≤ -M := by rw [hpt]; linarith
      rw [Set.indicator_of_mem (by simpa using hk'), Set.indicator_of_mem (by simpa using hk),
        hpt, abs_neg, hwt]
    · have hk' : ¬(latticePoint a h n (-k) ≤ -M) := by rw [hpt]; linarith
      rw [Set.indicator_of_notMem (by simpa using hk'), Set.indicator_of_notMem (by simpa using hk)]
  have hint_eq : ∫ x in Set.Iic (-M), |x| ^ ℓ * stdGaussianPDF x =
      ∫ x in Set.Ici M, |x| ^ ℓ * stdGaussianPDF x := by
    have hsmul : (-1 : ℝ) • Set.Iic (-M) = Set.Ici M := by
      ext y; simp only [Set.mem_smul_set, smul_eq_mul, neg_mul, one_mul, Set.mem_Iic, Set.mem_Ici]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, neg_neg y⟩⟩
    have hs := Measure.setIntegral_comp_smul (μ := (volume : Measure ℝ))
      (fun x : ℝ ↦ |x| ^ ℓ * stdGaussianPDF x) (Set.Iic (-M)) (by norm_num : (-1 : ℝ) ≠ 0)
    simp only [Module.finrank_self, pow_one, inv_neg, inv_one, abs_neg, abs_one, one_smul,
      neg_smul, hsmul] at hs
    rw [← hs]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp [stdGaussianPDF_neg]
  rwa [hsum_eq, hint_eq]

/-- Two-sided quantized Gaussian tail moment bound (`lem:gaussian-moment-tail` for `|x_{n,k}| ≥ M`,
`M > √ℓ`). -/
theorem abs_tsum_abs_pow_mul_quantizedGaussianWeight_tail_le
    (a : ℝ) {h M : ℝ} (hh : 0 < h) {n ℓ : ℕ} (hn : 1 ≤ n) (hM : Real.sqrt ℓ < M) :
    |∑' k : ℤ, Set.indicator {k : ℤ | M ≤ |latticePoint a h n k|}
          (fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k) k -
        ∫ x in {x : ℝ | M ≤ |x|}, |x| ^ ℓ * stdGaussianPDF x| ≤
      2 * latticeSpanN h n * M ^ ℓ * stdGaussianPDF M := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM
  let g_k : ℤ → ℝ := fun k ↦ |latticePoint a h n k| ^ ℓ * quantizedGaussianWeight a h n k
  have hsum_full := summable_abs_pow_mul_quantizedGaussianWeight a hh hn ℓ
  have hset_k : {k : ℤ | M ≤ |latticePoint a h n k|} =
      {k : ℤ | M ≤ latticePoint a h n k} ∪ {k : ℤ | latticePoint a h n k ≤ -M} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs']; tauto
  have hdisj_k : Disjoint {k : ℤ | M ≤ latticePoint a h n k}
      {k : ℤ | latticePoint a h n k ≤ -M} := by
    rw [Set.disjoint_left]; intro k hk1 hk2; simp only [Set.mem_ofPred_eq] at hk1 hk2; linarith
  have htsum_split : (∑' k : ℤ, Set.indicator {k : ℤ | M ≤ |latticePoint a h n k|} g_k k) =
      (∑' k : ℤ, Set.indicator {k : ℤ | M ≤ latticePoint a h n k} g_k k) +
        ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k ≤ -M} g_k k := by
    simp_rw [hset_k, Set.indicator_union_of_disjoint hdisj_k g_k]
    exact Summable.tsum_add (hsum_full.indicator _) (hsum_full.indicator _)
  have hset_x : {x : ℝ | M ≤ |x|} = Set.Ici M ∪ Set.Iic (-M) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']; tauto
  have hdisj_x : Disjoint (Set.Ici M) (Set.Iic (-M)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ici, Set.mem_Iic] at hx1 hx2; linarith
  have hint_full := integrable_abs_pow_mul_stdGaussianPDF ℓ
  have hint_split : ∫ x in {x : ℝ | M ≤ |x|}, |x| ^ ℓ * stdGaussianPDF x =
      (∫ x in Set.Ici M, |x| ^ ℓ * stdGaussianPDF x) +
        ∫ x in Set.Iic (-M), |x| ^ ℓ * stdGaussianPDF x := by
    rw [hset_x, setIntegral_union hdisj_x measurableSet_Iic hint_full.integrableOn
      hint_full.integrableOn]
  rw [htsum_split, hint_split,
    show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) from fun _ _ _ _ ↦
      by ring]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (abs_tsum_abs_pow_mul_quantizedGaussianWeight_upper_tail_le a hh hn hM)
    (abs_tsum_abs_pow_mul_quantizedGaussianWeight_lower_tail_le a hh hn hM)).trans_eq (by ring)

end Papers.arxiv_2608_16144
