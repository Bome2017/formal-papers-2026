module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact Small-Circle Block Midpoint Optimality and Strict Discrete Convexity

This file proves exact midpoint optimality and strict discrete convexity of the small-circle
block distortion `smallCircleBlockDist φ₀ (2 * π / N) s` for all latitudes `φ₀ ∈ [0, π / 2)` and
all contiguous block sizes `1 ≤ s ≤ N`, establishing the small-circle block optimality results
needed for Models II and III of `arXiv:2605.00006` without relying on global convexity of
`σ(φ₀, ·)²` (which fails near `Δθ = π` for `φ₀ > 0`).

## Main declarations

- `smallCircle_blockShift_strictMonoOn`: strict monotonicity of the shifted block distortion
  on `[0, π / N]` for all `φ₀ ∈ [0, π / 2)` and `1 ≤ s ≤ N`.
- `smallCircle_midpoint_le`: global optimality of the block midpoint for all `θ₀, θ ∈ ℝ`.
- `smallCircle_midpoint_eq_iff`: exact characterization of minimizers for proper blocks `s < N`.
- `smallCircle_midpoint_eq_iff_full`: exact characterization of minimizers for full circles
  `s = N`.
- `smallCircleBlockDist_strict_discrete_convex`: strict discrete convexity of
  `smallCircleBlockDist φ₀ (2 * π / N)` on `1 ≤ s < N`.
-/

namespace Papers.arxiv_2605_00006

noncomputable section

public section

/-! ### Section 1: Power series of `(arcsin x)^2` and `sigma φ₀ t ^ 2` -/

private def arcsinSqCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      (2 * ((m : ℝ) + 1) ^ 2 / (((m : ℝ) + 2) * (2 * (m : ℝ) + 3))) * arcsinSqCoeff m

private lemma arcsinSqCoeff_pos : ∀ m : ℕ, 0 < arcsinSqCoeff m
  | 0 => by simp [arcsinSqCoeff]
  | m + 1 => by have := arcsinSqCoeff_pos m; rw [arcsinSqCoeff]; positivity

private lemma arcsinSqCoeff_le_one : ∀ m : ℕ, arcsinSqCoeff m ≤ 1
  | 0 => by simp [arcsinSqCoeff]
  | m + 1 => by
      rw [arcsinSqCoeff]
      have h : 2 * ((m : ℝ) + 1) ^ 2 / (((m : ℝ) + 2) * (2 * (m : ℝ) + 3)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      nlinarith [arcsinSqCoeff_pos m, arcsinSqCoeff_le_one m]

private lemma summable_succ_pow_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * q ^ m) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hshift := (summable_pow_mul_geometric_of_norm_lt_one k hnorm).comp_injective
    Nat.succ_injective
  by_cases hq : q = 0
  · subst hq
    exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [zero_pow (Finset.mem_singleton.not.mp hm)]
  · exact (hshift.mul_left q⁻¹).congr fun m ↦ by
      simp only [Function.comp_apply, pow_succ, Nat.cast_succ]; field_simp [hq]

private def arcsinSqSeries (x : ℝ) : ℝ :=
  ∑' m : ℕ, arcsinSqCoeff m * x ^ (2 * (m + 1))

private def arcsinSqSeriesDeriv (x : ℝ) : ℝ :=
  ∑' m : ℕ, (2 * ((m : ℝ) + 1)) * arcsinSqCoeff m * x ^ (2 * m + 1)

private def arcsinSqSeriesDeriv2 (x : ℝ) : ℝ :=
  ∑' m : ℕ, (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) * arcsinSqCoeff m * x ^ (2 * m)

private lemma norm_arcsinSqDeriv_le {r y : ℝ} (hr1 : r < 1) (hy : |y| ≤ r) (m : ℕ) :
    ‖(2 * ((m : ℝ) + 1)) * arcsinSqCoeff m * y ^ (2 * m + 1)‖ ≤
      2 * (((m : ℝ) + 1) ^ 1 * (r ^ 2) ^ m) := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg y) hy
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1)), abs_of_pos (arcsinSqCoeff_pos m)]
  have hpow : |y| ^ (2 * m + 1) ≤ (r ^ 2) ^ m := by
    have h1 : |y| ^ (2 * m + 1) ≤ r ^ (2 * m + 1) := by gcongr
    have h2 : r ^ (2 * m + 1) ≤ (r ^ 2) ^ m := by
      rw [pow_succ, pow_mul]; nlinarith [pow_nonneg (sq_nonneg r) m]
    linarith
  have h1 : 2 * ((m : ℝ) + 1) * arcsinSqCoeff m ≤ 2 * ((m : ℝ) + 1) := by
    nlinarith [arcsinSqCoeff_le_one m]
  have := mul_le_mul h1 hpow (by positivity) (by positivity)
  linarith [pow_one ((m : ℝ) + 1)]

private lemma norm_arcsinSqDeriv2_le {r y : ℝ} (hy : |y| ≤ r) (m : ℕ) :
    ‖(2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) * arcsinSqCoeff m * y ^ (2 * m)‖ ≤
      4 * (((m : ℝ) + 1) ^ 2 * (r ^ 2) ^ m) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)),
    abs_of_pos (arcsinSqCoeff_pos m)]
  have hpow : |y| ^ (2 * m) ≤ (r ^ 2) ^ m := by rw [← pow_mul]; gcongr
  have hcoef : 2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * arcsinSqCoeff m ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
    have : 2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ 4 * ((m : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [arcsinSqCoeff_pos m, arcsinSqCoeff_le_one m]
  have := mul_le_mul hcoef hpow (by positivity) (by positivity); linarith

private lemma hasDerivAt_arcsinSqSeries {x : ℝ} (hx : |x| < 1) :
    HasDerivAt arcsinSqSeries (arcsinSqSeriesDeriv x) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
    ((summable_succ_pow_geom (sq_nonneg r) (by nlinarith) 1).mul_left 2) isOpen_Ioo
    isPreconnected_Ioo (fun m y _ ↦ ?_)
    (fun m y hy ↦ norm_arcsinSqDeriv_le hr1 (abs_lt.mpr hy).le m)
    (y₀ := 0) ⟨by linarith, hr0⟩ (summable_zero.congr fun m ↦ by simp)
    (abs_lt.mp (by dsimp only [r]; linarith))
  have hd := (hasDerivAt_pow (2 * (m + 1)) y).const_mul (arcsinSqCoeff m)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hd; convert hd using 1; push_cast; ring

private lemma hasDerivAt_arcsinSqSeriesDeriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt arcsinSqSeriesDeriv (arcsinSqSeriesDeriv2 x) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
    ((summable_succ_pow_geom (sq_nonneg r) (by nlinarith) 2).mul_left 4) isOpen_Ioo
    isPreconnected_Ioo (fun m y _ ↦ ?_) (fun m y hy ↦ norm_arcsinSqDeriv2_le (abs_lt.mpr hy).le m)
    (y₀ := 0) ⟨by linarith, hr0⟩ (summable_zero.congr fun m ↦ by simp)
    (abs_lt.mp (by dsimp only [r]; linarith))
  have hd := (hasDerivAt_pow (2 * m + 1) y).const_mul ((2 * ((m : ℝ) + 1)) * arcsinSqCoeff m)
  rw [show 2 * m + 1 - 1 = 2 * m by omega] at hd; convert hd using 1; push_cast; ring

private lemma arcsinSqSeries_ode {x : ℝ} (hx : |x| < 1) :
    (1 - x ^ 2) * arcsinSqSeriesDeriv2 x - x * arcsinSqSeriesDeriv x = 2 := by
  have hax2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  have hs1 : Summable (fun m : ℕ ↦ (2 * ((m : ℝ) + 1)) * arcsinSqCoeff m * x ^ (2 * m + 1)) :=
    Summable.of_norm_bounded ((summable_succ_pow_geom (sq_nonneg |x|) hax2 1).mul_left 2)
      fun m ↦ norm_arcsinSqDeriv_le hx le_rfl m
  have hs2 : Summable (fun m : ℕ ↦
      (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) * arcsinSqCoeff m * x ^ (2 * m)) :=
    Summable.of_norm_bounded ((summable_succ_pow_geom (sq_nonneg |x|) hax2 2).mul_left 4)
      fun m ↦ norm_arcsinSqDeriv2_le (r := |x|) le_rfl m
  have hsplit : arcsinSqSeriesDeriv2 x = 2 +
      ∑' m : ℕ, (4 * ((m : ℝ) + 1) ^ 2) * arcsinSqCoeff m * x ^ (2 * (m + 1)) := by
    rw [arcsinSqSeriesDeriv2, hs2.tsum_eq_zero_add]; congr 1
    · simp [arcsinSqCoeff]
    · refine tsum_congr fun m ↦ ?_
      rw [arcsinSqCoeff]; push_cast
      have h1 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have h2 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
  have hcomb : x ^ 2 * arcsinSqSeriesDeriv2 x + x * arcsinSqSeriesDeriv x =
      ∑' m : ℕ, (4 * ((m : ℝ) + 1) ^ 2) * arcsinSqCoeff m * x ^ (2 * (m + 1)) := by
    rw [arcsinSqSeriesDeriv2, arcsinSqSeriesDeriv, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs2.mul_left (x ^ 2)).tsum_add (hs1.mul_left x)]
    refine tsum_congr fun m ↦ ?_
    have hp1 : x ^ (2 * (m + 1)) = x ^ 2 * x ^ (2 * m) := by rw [← pow_add]; ring_nf
    have hp2 : x * x ^ (2 * m + 1) = x ^ 2 * x ^ (2 * m) := by rw [← pow_succ', ← hp1]; ring_nf
    rw [hp1, show x * (2 * ((m : ℝ) + 1) * arcsinSqCoeff m * x ^ (2 * m + 1)) =
      2 * ((m : ℝ) + 1) * arcsinSqCoeff m * (x * x ^ (2 * m + 1)) by ring, hp2]; ring
  linarith

private lemma arcsin_sq_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Real.arcsin x ^ 2 = arcsinSqSeries x := by
  let g : ℝ → ℝ := fun y ↦ √(1 - y ^ 2) * arcsinSqSeriesDeriv y - 2 * Real.arcsin y
  have hg_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 y := fun y hy ↦ by
    have hyabs : |y| < 1 := abs_lt.mpr hy
    have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1y).ne'
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)
    have hsqrt : HasDerivAt (fun t ↦ √(1 - t ^ 2)) (-(2 * y) / (2 * √(1 - y ^ 2))) y := by
      simpa [div_eq_mul_inv, mul_comm] using hinner.sqrt h1y.ne'
    convert (hsqrt.fun_mul (hasDerivAt_arcsinSqSeriesDeriv hyabs)).fun_sub
      ((Real.hasDerivAt_arcsin hy.1.ne' hy.2.ne).const_mul 2) using 1
    have hode := arcsinSqSeries_ode hyabs
    field_simp [hsq]; simp only [Real.sq_sqrt h1y.le]; linarith
  have hg0 : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, g y = 0 := fun y hy ↦
    (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg_deriv t ht).deriv) hy (y := 0) ⟨by norm_num, by norm_num⟩).trans
      (by simp [g, arcsinSqSeriesDeriv])
  let d : ℝ → ℝ := fun y ↦ Real.arcsin y ^ 2 - arcsinSqSeries y
  have hd_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt d 0 y := fun y hy ↦ by
    have hyabs : |y| < 1 := abs_lt.mpr hy
    have hsq : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
    have harcsq : HasDerivAt (fun t ↦ Real.arcsin t ^ 2)
        (2 * Real.arcsin y * (1 / √(1 - y ^ 2))) y := by
      convert (Real.hasDerivAt_arcsin hy.1.ne' hy.2.ne).pow 2 using 1; ring
    convert harcsq.fun_sub (hasDerivAt_arcsinSqSeries hyabs) using 1
    have hgy : √(1 - y ^ 2) * arcsinSqSeriesDeriv y = 2 * Real.arcsin y := sub_eq_zero.mp (hg0 y hy)
    field_simp [hsq]; linarith
  have hd_eq := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun t ht ↦ (hd_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd_deriv t ht).deriv) (abs_lt.mp hx) (y := 0) ⟨by norm_num, by norm_num⟩
  exact sub_eq_zero.mp (hd_eq.trans (by simp [d, arcsinSqSeries]))

private lemma sigma_sq_eq_tsum {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) (t : ℝ) :
    sigma φ₀ t ^ 2 =
      4 * ∑' m : ℕ, arcsinSqCoeff m * Real.cos φ₀ ^ (2 * (m + 1)) *
        Real.sin (t / 2) ^ (2 * (m + 1)) := by
  have hcos_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hcos_lt : Real.cos φ₀ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨h0.le, by linarith⟩ h0
  let u : ℝ := Real.cos φ₀ * |Real.sin (t / 2)|
  have hu0 : 0 ≤ u := mul_nonneg hcos_pos.le (abs_nonneg _)
  have hu1 : u < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcos_pos.le) (by linarith)
  have hsig : sigma φ₀ t = 2 * Real.arcsin u := by
    rw [sigma_def]
    have harg : Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos t = Real.cos (2 * Real.arcsin u) := by
      have hsc_a := Real.sin_sq_add_cos_sq (Real.arcsin u)
      rw [Real.sin_arcsin (by linarith) hu1.le] at hsc_a
      rw [Real.cos_two_mul', Real.sin_arcsin (by linarith) hu1.le]
      have hct : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h := Real.cos_two_mul' (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have hu_sq : u ^ 2 = Real.cos φ₀ ^ 2 * Real.sin (t / 2) ^ 2 := by
        simp only [u, mul_pow, sq_abs]
      rw [hct]; nlinarith [Real.sin_sq_add_cos_sq φ₀, hu_sq, hsc_a]
    rw [harg, Real.arccos_cos (by linarith [Real.arcsin_nonneg.mpr hu0])
      (by linarith [Real.arcsin_le_pi_div_two u])]
  have habs_sq : Real.arcsin u ^ 2 = Real.arcsin (Real.cos φ₀ * Real.sin (t / 2)) ^ 2 := by
    rcases le_or_gt 0 (Real.sin (t / 2)) with hs | hs
    · simp [u, abs_of_nonneg hs]
    · simp [u, abs_of_neg hs, Real.arcsin_neg]
  have habs : |Real.cos φ₀ * Real.sin (t / 2)| < 1 := by rwa [abs_mul, abs_of_pos hcos_pos]
  rw [hsig, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, habs_sq, arcsin_sq_eq_tsum habs,
    arcsinSqSeries]
  congr 1; exact tsum_congr fun m ↦ by rw [mul_pow]; ring

/-! ### Section 2: Complete homogeneous polynomials and Lagrange–Schur identity -/

private def completeHomog : ℕ → List ℝ → ℝ
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, z :: zs => z * completeHomog k (z :: zs) + completeHomog (k + 1) zs

private lemma completeHomog_nonneg :
    ∀ (k : ℕ) (zs : List ℝ), (∀ z ∈ zs, 0 ≤ z) → 0 ≤ completeHomog k zs
  | 0, _, _ => by simp [completeHomog]
  | _ + 1, [], _ => by simp [completeHomog]
  | k + 1, z :: zs, h => by
      rw [completeHomog]
      have hz := h z (List.mem_cons_self ..)
      have h1 := completeHomog_nonneg k (z :: zs) h
      have h2 := completeHomog_nonneg (k + 1) zs fun w hw ↦ h w (List.mem_cons_of_mem z hw)
      positivity

private lemma completeHomog_pos_of_head_pos :
    ∀ (k : ℕ) {z : ℝ} {zs : List ℝ},
      0 < z → (∀ w ∈ zs, 0 ≤ w) → 0 < completeHomog k (z :: zs)
  | 0, _, _, _, _ => by simp [completeHomog]
  | k + 1, z, zs, hz, hzs => by
      rw [completeHomog]
      have h1 := completeHomog_pos_of_head_pos k hz hzs
      have h2 := completeHomog_nonneg (k + 1) zs hzs
      positivity

private lemma completeHomog_singleton (z : ℝ) : ∀ k : ℕ, completeHomog k [z] = z ^ k
  | 0 => by simp [completeHomog]
  | k + 1 => by rw [completeHomog, completeHomog_singleton z k, completeHomog, add_zero, pow_succ']

private lemma completeHomog_cons (z : ℝ) (zs : List ℝ) :
    ∀ k : ℕ, completeHomog k (z :: zs) =
      ∑ a ∈ Finset.range (k + 1), z ^ a * completeHomog (k - a) zs
  | 0 => by simp [completeHomog]
  | k + 1 => by
      rw [completeHomog, completeHomog_cons z zs k, Finset.mul_sum,
        Finset.sum_range_succ' (fun a ↦ z ^ a * completeHomog (k + 1 - a) zs) (k + 1)]
      simp only [Nat.sub_zero, pow_zero, one_mul]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.succ_sub_succ, pow_succ', mul_assoc]

private lemma completeHomog_map_mul (c : ℝ) :
    ∀ (k : ℕ) (zs : List ℝ),
      completeHomog k (zs.map (fun w ↦ c * w)) = c ^ k * completeHomog k zs
  | 0, _ => by simp [completeHomog]
  | _ + 1, [] => by simp [completeHomog]
  | k + 1, z :: zs => by
      have ih1 := completeHomog_map_mul c k (z :: zs)
      have ih2 := completeHomog_map_mul c (k + 1) zs
      simp only [List.map_cons] at ih1 ⊢
      rw [completeHomog, completeHomog, ih1, ih2, pow_succ']; ring

private def nodalProd (zs : List ℝ) (z : ℝ) : ℝ :=
  (zs.map (fun w ↦ z - w)).prod

private lemma list_map_prod_eq_finset_prod {zs : List ℝ} (hnd : zs.Nodup) (g : ℝ → ℝ) :
    (zs.map g).prod = ∏ w ∈ zs.toFinset, g w := by
  induction zs with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa using hnd.1), ih hnd.2]

private lemma list_map_sum_eq_finset_sum {zs : List ℝ} (hnd : zs.Nodup) (g : ℝ → ℝ) :
    (zs.map g).sum = ∑ w ∈ zs.toFinset, g w := by
  induction zs with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma sum_inv_nodalProd_eq_zero {zs : List ℝ} (hnd : zs.Nodup) (hlen : 2 ≤ zs.length) :
    (zs.map (fun z ↦ 1 / nodalProd (zs.erase z) z)).sum = 0 := by
  set s : Finset ℝ := zs.toFinset
  have hcard : s.card = zs.length := List.toFinset_card_of_nodup hnd
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcoeff := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (s.card - 1))
    (Lagrange.sum_basis (Set.injOn_id (s : Set ℝ)) hne)
  have h0 : (1 : Polynomial ℝ).coeff (s.card - 1) = 0 := by
    rw [Polynomial.coeff_one]; split_ifs
    · omega
    · rfl
  rw [h0, Polynomial.finsetSum_coeff] at hcoeff
  rw [list_map_sum_eq_finset_sum hnd, ← hcoeff]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← Lagrange.natDegree_basis (Set.injOn_id (s : Set ℝ)) hz, ← Polynomial.leadingCoeff,
    Lagrange.leadingCoeff_basis (Set.injOn_id (s : Set ℝ)) hz, one_div]
  congr 1
  rw [nodalProd, list_map_prod_eq_finset_prod (hnd.erase z),
    show (zs.erase z).toFinset = s.erase z by ext w; simp [s, hnd.mem_erase_iff]]; rfl

private lemma lagrangeSchur_sum :
    ∀ (zs : List ℝ), zs.Nodup → zs ≠ [] → ∀ r : ℕ,
      (zs.map (fun z ↦ z ^ r / nodalProd (zs.erase z) z)).sum =
        if r + 1 < zs.length then 0 else completeHomog (r + 1 - zs.length) zs
  | [], _, hne, _ => absurd rfl hne
  | [z₀], _, _, r => by simp [nodalProd, completeHomog_singleton]
  | z₀ :: z₁ :: zs', hnd, _, r => by
      set tl : List ℝ := z₁ :: zs'
      have hnd_cons : z₀ ∉ tl ∧ tl.Nodup := List.nodup_cons.mp hnd
      have hzero : (z₀ ^ r) *
          ((z₀ :: tl).map (fun z ↦ 1 / nodalProd ((z₀ :: tl).erase z) z)).sum = 0 := by
        rw [sum_inv_nodalProd_eq_zero hnd (by simp [tl]), mul_zero]
      have hdiff :
          ((z₀ :: tl).map (fun z ↦ z ^ r / nodalProd ((z₀ :: tl).erase z) z)).sum =
          (tl.map (fun z ↦ (z ^ r - z₀ ^ r) / ((z - z₀) * nodalProd (tl.erase z) z))).sum := by
        have hsub :
            ((z₀ :: tl).map (fun z ↦ z ^ r / nodalProd ((z₀ :: tl).erase z) z)).sum -
              (z₀ ^ r) * ((z₀ :: tl).map (fun z ↦ 1 / nodalProd ((z₀ :: tl).erase z) z)).sum =
            ((z₀ :: tl).map (fun z ↦ (z ^ r - z₀ ^ r) /
              nodalProd ((z₀ :: tl).erase z) z)).sum := by
          rw [list_map_sum_eq_finset_sum hnd, list_map_sum_eq_finset_sum hnd,
            list_map_sum_eq_finset_sum hnd, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hzero, sub_zero] at hsub
        rw [hsub, List.map_cons, List.sum_cons, sub_self, zero_div, zero_add]
        congr 1; refine List.map_congr_left fun z hz ↦ ?_
        have hne_z : z ≠ z₀ := fun heq ↦ hnd_cons.1 (heq ▸ hz)
        rw [show (z₀ :: tl).erase z = z₀ :: tl.erase z by simp [Ne.symm hne_z], nodalProd,
          List.map_cons, List.prod_cons, ← nodalProd]
      have hfactor :
          (tl.map (fun z ↦ (z ^ r - z₀ ^ r) / ((z - z₀) * nodalProd (tl.erase z) z))).sum =
          ∑ a ∈ Finset.range r, z₀ ^ a *
            (tl.map (fun z ↦ z ^ (r - 1 - a) / nodalProd (tl.erase z) z)).sum := by
        rw [list_map_sum_eq_finset_sum hnd_cons.2]
        have hterm : ∀ z ∈ tl.toFinset,
            (z ^ r - z₀ ^ r) / ((z - z₀) * nodalProd (tl.erase z) z) =
              ∑ a ∈ Finset.range r, z₀ ^ a * (z ^ (r - 1 - a) / nodalProd (tl.erase z) z) := by
          intro z hz
          have hne_z : z - z₀ ≠ 0 :=
            sub_ne_zero.mpr (fun heq ↦ hnd_cons.1 (heq ▸ List.mem_toFinset.mp hz))
          have hgeom : z ^ r - z₀ ^ r =
              (z - z₀) * ∑ a ∈ Finset.range r, z₀ ^ a * z ^ (r - 1 - a) := by
            linarith [geom_sum₂_mul z₀ z r]
          rw [hgeom, mul_div_mul_left _ _ hne_z, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.mul_sum, list_map_sum_eq_finset_sum hnd_cons.2]
      rw [hdiff, hfactor]
      have hih : ∀ a ∈ Finset.range r,
          (tl.map (fun z ↦ z ^ (r - 1 - a) / nodalProd (tl.erase z) z)).sum =
            if r - a < tl.length then 0 else completeHomog (r - a - tl.length) tl := fun a ha ↦ by
        have har : a < r := Finset.mem_range.mp ha
        have hstep := lagrangeSchur_sum tl hnd_cons.2 (List.cons_ne_nil z₁ zs') (r - 1 - a)
        rwa [show r - 1 - a + 1 = r - a by omega] at hstep
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [hih a ha]]
      have hlen_eq : (z₀ :: tl).length = tl.length + 1 := rfl
      have htl_pos : 1 ≤ tl.length := by simp [tl]
      by_cases hlt : r + 1 < (z₀ :: tl).length
      · simp only [hlt, ↓reduceIte]
        exact Finset.sum_eq_zero fun a _ ↦ by simp [show r - a < tl.length by omega]
      · simp only [hlt, ↓reduceIte]
        set k : ℕ := r - tl.length
        rw [show r + 1 - (z₀ :: tl).length = k by omega, completeHomog_cons,
          ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ r))]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          simp [show ¬ (r - a < tl.length) by omega, show r - a - tl.length = k - a by omega]
        · intro a ha hnot
          have har : a < r := Finset.mem_range.mp ha
          have hak : k < a := by rw [Finset.mem_range] at hnot; omega
          simp [show r - a < tl.length by omega]

private lemma one_sub_mul_sum_completeHomog (q : ℝ) (qs : List ℝ) :
    ∀ k : ℕ,
      (1 - q) * (∑ a ∈ Finset.range (k + 1), completeHomog a (q :: qs)) =
        (∑ a ∈ Finset.range (k + 1), completeHomog a qs) - q * completeHomog k (q :: qs)
  | 0 => by simp [completeHomog]
  | k + 1 => by
      rw [Finset.sum_range_succ (fun a ↦ completeHomog a (q :: qs)) (k + 1), mul_add,
        one_sub_mul_sum_completeHomog q qs k,
        Finset.sum_range_succ (fun a ↦ completeHomog a qs) (k + 1)]
      have hrec : completeHomog (k + 1) (q :: qs) =
          q * completeHomog k (q :: qs) + completeHomog (k + 1) qs := by rw [completeHomog]
      linarith

private lemma sum_completeHomog_le_inv_prod :
    ∀ (qs : List ℝ), (∀ q ∈ qs, 0 ≤ q ∧ q < 1) → ∀ k : ℕ,
      (∑ a ∈ Finset.range (k + 1), completeHomog a qs) ≤ (qs.map (fun q ↦ 1 - q)).prod⁻¹
  | [], _, k => by rw [Finset.sum_range_succ']; simp [completeHomog]
  | q :: qs, h, k => by
      have hq := h q (List.mem_cons_self ..)
      have hqs : ∀ w ∈ qs, 0 ≤ w ∧ w < 1 := fun w hw ↦ h w (List.mem_cons_of_mem q hw)
      have hle : (1 - q) * (∑ a ∈ Finset.range (k + 1), completeHomog a (q :: qs)) ≤
          (qs.map (fun w ↦ 1 - w)).prod⁻¹ := by
        nlinarith [one_sub_mul_sum_completeHomog q qs k,
          sum_completeHomog_le_inv_prod qs hqs k,
          completeHomog_nonneg k (q :: qs) fun w hw ↦ (h w hw).1]
      rw [List.map_cons, List.prod_cons, mul_inv]
      simpa [mul_comm] using (le_inv_mul_iff₀ (by linarith : 0 < 1 - q)).mpr hle

private lemma sum_completeHomog_lt_inv_prod :
    ∀ (qs : List ℝ), (∀ q ∈ qs, 0 ≤ q ∧ q < 1) → (∃ q ∈ qs, 0 < q) → ∀ k : ℕ,
      (∑ a ∈ Finset.range (k + 1), completeHomog a qs) < (qs.map (fun q ↦ 1 - q)).prod⁻¹
  | [], _, ⟨_, hm, _⟩, _ => absurd hm List.not_mem_nil
  | q :: qs, h, hpos, k => by
      have hq := h q (List.mem_cons_self ..)
      have hqs : ∀ w ∈ qs, 0 ≤ w ∧ w < 1 := fun w hw ↦ h w (List.mem_cons_of_mem q hw)
      have htel := one_sub_mul_sum_completeHomog q qs k
      have hlt : (1 - q) * (∑ a ∈ Finset.range (k + 1), completeHomog a (q :: qs)) <
          (qs.map (fun w ↦ 1 - w)).prod⁻¹ := by
        rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
        · obtain ⟨w, hw_mem, hw_pos⟩ := hpos
          rcases List.mem_cons.mp hw_mem with rfl | hw_tl
          · exact absurd hw_pos (lt_irrefl 0)
          · linarith [sum_completeHomog_lt_inv_prod qs hqs ⟨w, hw_tl, hw_pos⟩ k]
        · have hch_pos := completeHomog_pos_of_head_pos k hq_pos fun w hw ↦ (hqs w hw).1
          nlinarith [sum_completeHomog_le_inv_prod qs hqs k]
      rw [List.map_cons, List.prod_cons, mul_inv]
      simpa [mul_comm] using (lt_inv_mul_iff₀ (by linarith : 0 < 1 - q)).mpr hlt

private lemma lagrangeSchur_head_gt {z₀ : ℝ} {zs : List ℝ} (hz₀ : 0 < z₀) (hne : zs ≠ [])
    (hzs : ∀ z ∈ zs, 0 < z ∧ z < z₀) (r : ℕ) :
    (if r + 1 < zs.length + 1 then 0
      else completeHomog (r + 1 - (zs.length + 1)) (z₀ :: zs)) <
      z₀ ^ r / nodalProd zs z₀ := by
  have hprod_pos : 0 < nodalProd zs z₀ := List.prod_pos fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; linarith [(hzs z hz).2]
  by_cases hlt : r + 1 < zs.length + 1
  · simp only [hlt, ↓reduceIte]; exact div_pos (pow_pos hz₀ r) hprod_pos
  · simp only [hlt, ↓reduceIte]
    set k : ℕ := r - zs.length
    rw [show r + 1 - (zs.length + 1) = k by omega]
    set qs : List ℝ := zs.map (fun z ↦ z / z₀)
    have hqs_mem : ∀ q ∈ qs, 0 ≤ q ∧ q < 1 := fun q hq ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
      exact ⟨div_nonneg (hzs z hz).1.le hz₀.le, (div_lt_one hz₀).mpr (hzs z hz).2⟩
    have hqs_pos : ∃ q ∈ qs, 0 < q := by
      rcases List.exists_mem_of_ne_nil zs hne with ⟨z, hz⟩
      exact ⟨z / z₀, List.mem_map_of_mem hz, div_pos (hzs z hz).1 hz₀⟩
    have hscale : z₀ :: zs = (1 :: qs).map (fun q ↦ z₀ * q) := by
      simp only [List.map_cons, mul_one, qs, List.map_map]; congr 1; symm
      exact (List.map_congr_left fun z _ ↦ mul_div_cancel₀ z hz₀.ne').trans (List.map_id _)
    have hch_eq : completeHomog k (z₀ :: zs) =
        z₀ ^ k * ∑ a ∈ Finset.range (k + 1), completeHomog a qs := by
      rw [hscale, completeHomog_map_mul, completeHomog_cons]; congr 1
      simpa using Finset.sum_range_reflect (fun a ↦ completeHomog a qs) (k + 1)
    have hprod_eq : nodalProd zs z₀ = z₀ ^ zs.length * (qs.map (fun q ↦ 1 - q)).prod := by
      have haux : ∀ l : List ℝ, (l.map (fun z ↦ z₀ - z)).prod =
            z₀ ^ l.length * ((l.map (fun z ↦ z / z₀)).map (fun q ↦ 1 - q)).prod := fun l ↦ by
        induction l with
        | nil => simp
        | cons z tl ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            rw [ih, show z₀ - z = z₀ * (1 - z / z₀) by field_simp [hz₀.ne']]; ring
      exact haux zs
    have hdiv : z₀ ^ r / nodalProd zs z₀ = z₀ ^ k * (qs.map (fun q ↦ 1 - q)).prod⁻¹ := by
      rw [show r = k + zs.length by omega, pow_add, hprod_eq, mul_comm (z₀ ^ k),
        mul_div_mul_left _ _ (pow_pos hz₀ _).ne', div_eq_mul_inv]
    rw [hch_eq, hdiv]
    exact mul_lt_mul_of_pos_left (sum_completeHomog_lt_inv_prod qs hqs_mem hqs_pos k)
      (pow_pos hz₀ k)

/-! ### Section 3: Chebyshev polynomials and derivatives for `s = N` and `s = N - 1` -/

private def sinPowSum (m N s : ℕ) (u : ℝ) : ℝ :=
  ∑ j : Fin s,
    Real.sin ((((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - u) / 2) ^ (2 * m)

private def chebyScaled (N : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ) ^ (2 * N - 1))⁻¹ *
    ((Polynomial.Chebyshev.T ℝ N).comp (Polynomial.C 2 * Polynomial.X - Polynomial.C 1))

private lemma deg_two_X_sub_one :
    (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C 1).natDegree = 1 ∧
    (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C 1).leadingCoeff = 2 := by
  have h1 : (Polynomial.C (2 : ℝ) * Polynomial.X).degree = ↑(1 : ℕ) :=
    Polynomial.degree_C_mul_X (by norm_num)
  have hlt : (Polynomial.C (1 : ℝ)).degree < (Polynomial.C (2 : ℝ) * Polynomial.X).degree := by
    rw [h1]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  refine ⟨Polynomial.natDegree_eq_of_degree_eq_some
    (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, h1]), ?_⟩
  rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]

private lemma chebyScaled_natDegree_monic {N : ℕ} (hN : 1 ≤ N) :
    (chebyScaled N).natDegree = N ∧ (chebyScaled N).Monic := by
  obtain ⟨hlin_deg, hlin_lc⟩ := deg_two_X_sub_one
  have hcomp_deg :
      ((Polynomial.Chebyshev.T ℝ N).comp
        (Polynomial.C 2 * Polynomial.X - Polynomial.C 1)).natDegree = N := by
    rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast,
      hlin_deg, mul_one]
  have hnd : (chebyScaled N).natDegree = N := by
    rw [chebyScaled, Polynomial.natDegree_C_mul (by positivity), hcomp_deg]
  refine ⟨hnd, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, chebyScaled, Polynomial.coeff_C_mul]
  nth_rw 3 [← hcomp_deg]
  rw [Polynomial.coeff_natDegree,
    Polynomial.leadingCoeff_comp (by rw [hlin_deg]; norm_num),
    Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, hlin_lc,
    Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast, ← pow_add,
    show (N - 1) + N = 2 * N - 1 by omega, inv_mul_cancel₀ (by positivity)]

private lemma chebyScaled_eval_cos_sq (N : ℕ) (θ : ℝ) :
    (chebyScaled N).eval (Real.cos θ ^ 2) =
      ((2 : ℝ) ^ (2 * N - 1))⁻¹ * Real.cos ((N : ℝ) * (2 * θ)) := by
  have h2 : (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C 1).eval (Real.cos θ ^ 2) =
      Real.cos (2 * θ) := by simp [Real.cos_two_mul]
  rw [chebyScaled, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, h2,
    Polynomial.Chebyshev.T_real_cos]
  simp

private lemma chebyScaled_deriv_eval_eq_nodalProd {N : ℕ} (hN : 1 ≤ N)
    {v : Fin N → ℝ} (hv_inj : Function.Injective v) {c : ℝ}
    (heval : ∀ k : Fin N, (chebyScaled N).eval (v k) = c) (k : Fin N) :
    (chebyScaled N).derivative.eval (v k) = nodalProd ((List.ofFn v).erase (v k)) (v k) := by
  obtain ⟨hnd, hmonic⟩ := chebyScaled_natDegree_monic hN
  set p : Polynomial ℝ := chebyScaled N - Polynomial.C c
  set q : Polynomial ℝ := ∏ j : Fin N, (Polynomial.X - Polynomial.C (v j))
  have hdeg1 : (chebyScaled N).degree = N := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hnd]
  have hdeg2 : (Polynomial.C c).degree < (chebyScaled N).degree := by
    rw [hdeg1]; exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hN)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hq_deg : q.degree = N := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp
  have hpq : p = q := by
    refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hv_inj.injOn
      (by simp [p, Polynomial.degree_sub_eq_left_of_degree_lt hdeg2, hdeg1])
      (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg2, hdeg1, hq_deg])
      (by rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg2, hmonic.leadingCoeff,
        hq_monic.leadingCoeff]) fun j _ ↦ ?_
    have h0 : q.eval (v j) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    simp [p, heval j, h0]
  have hderiv : (chebyScaled N).derivative = q.derivative := by
    simpa [p] using congr_arg Polynomial.derivative hpq
  rw [hderiv, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single k]
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [nodalProd, list_map_prod_eq_finset_prod ((List.nodup_ofFn.mpr hv_inj).erase (v k))]
    have herase : ((List.ofFn v).erase (v k)).toFinset = (Finset.univ.erase k).image v := by
      ext w
      simp only [List.mem_toFinset, (List.nodup_ofFn.mpr hv_inj).mem_erase_iff, List.mem_ofFn,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨hne, j, hj⟩ ↦ ⟨j, fun hjk ↦ hne (hj ▸ congr_arg v hjk), hj⟩,
        fun ⟨j, hjk, hj⟩ ↦ ⟨fun h ↦ hjk (hv_inj (hj.trans h)), j, hj⟩⟩
    rw [herase, Finset.prod_image (fun _ _ _ _ hab ↦ hv_inj hab)]
  · intro j _ hjk
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (by simp), zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma hasDerivAt_cheby_nodes {N : ℕ} (hN : 1 ≤ N) {v : Fin N → ℝ → ℝ}
    {c : ℝ → ℝ} {c' u : ℝ} (hv_inj : Function.Injective (fun j ↦ v j u))
    (hcheby : ∀ j t, (chebyScaled N).eval (v j t) = c t)
    (hv_diff : ∀ j, DifferentiableAt ℝ (v j) u) (hc : HasDerivAt c c' u) (k : Fin N) :
    HasDerivAt (v k) (c' / nodalProd ((List.ofFn (fun j ↦ v j u)).erase (v k u)) (v k u)) u := by
  have hvk := (hv_diff k).hasDerivAt
  have hcomp := ((chebyScaled N).hasDerivAt (v k u)).comp u hvk
  rw [show ((fun x ↦ (chebyScaled N).eval x) ∘ v k) = c from funext (hcheby k)] at hcomp
  have huniq := hcomp.unique hc
  rw [chebyScaled_deriv_eval_eq_nodalProd hN hv_inj (fun j ↦ hcheby j u) k] at huniq
  have hnd := List.nodup_ofFn.mpr hv_inj
  have hnod_ne : nodalProd ((List.ofFn (fun j ↦ v j u)).erase (v k u)) (v k u) ≠ 0 := by
    rw [nodalProd]
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨w, hw, hsub⟩ := List.mem_map.mp h0
    exact (hnd.mem_erase_iff.mp hw).1 (sub_eq_zero.mp hsub).symm
  have hval := eq_div_of_mul_eq hnod_ne (by linarith :
    deriv (v k) u * nodalProd ((List.ofFn (fun j ↦ v j u)).erase (v k u)) (v k u) = c')
  rwa [hval] at hvk

private lemma not_int_eq_scaled_u {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 < u)
    (huπ : u < Real.pi / (N : ℝ)) (m : ℤ) : (m : ℝ) ≠ (N : ℝ) * u / Real.pi := by
  intro h
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgt0 : 0 < (N : ℝ) * u / Real.pi := by positivity
  have hlt1 : (N : ℝ) * u / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]; exact (lt_div_iff₀' hNpos).mp huπ
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (h ▸ hgt0)
  have hm1 : m < 1 := by exact_mod_cast (h ▸ hlt1)
  omega

private lemma cos_ne_zero_of_grid {N : ℕ} (hN : 1 ≤ N) {u θ : ℝ} (hu0 : 0 < u)
    (huπ : u < Real.pi / (N : ℝ)) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {m : ℤ} (hm : 2 * θ = (m : ℝ) * (Real.pi / (N : ℝ)) - u) : Real.cos θ ≠ 0 := by
  intro h0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpi2 : θ = Real.pi / 2 := Real.injOn_cos ⟨hθ0.le, hθπ.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [h0, Real.cos_pi_div_two])
  rw [hpi2] at hm
  apply not_int_eq_scaled_u hN hu0 huπ (m - (N : ℤ))
  push_cast; field_simp [hNpos.ne', Real.pi_pos.ne'] at hm ⊢; linarith

private lemma cos_sq_ne_of_grid {N : ℕ} (hN : 1 ≤ N) {u θ₁ θ₂ : ℝ} (hu0 : 0 < u)
    (huπ : u < Real.pi / (N : ℝ)) (h10 : 0 < θ₁) (h1π : θ₁ < Real.pi)
    (h20 : 0 < θ₂) (h2π : θ₂ < Real.pi) (hne : θ₁ ≠ θ₂)
    {m : ℤ} (hm : θ₁ + θ₂ = (m : ℝ) * (Real.pi / (N : ℝ)) - u) :
    Real.cos θ₁ ^ 2 ≠ Real.cos θ₂ ^ 2 := by
  intro heq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · exact hne (Real.injOn_cos ⟨h10.le, h1π.le⟩ ⟨h20.le, h2π.le⟩ h)
  · rw [← Real.cos_pi_sub] at h
    have hsum : θ₁ + θ₂ = Real.pi := by
      linarith [Real.injOn_cos ⟨h10.le, h1π.le⟩ ⟨by linarith, by linarith⟩ h]
    rw [hsum] at hm
    apply not_int_eq_scaled_u hN hu0 huπ (m - (N : ℤ))
    push_cast; field_simp [hNpos.ne', Real.pi_pos.ne'] at hm ⊢; linarith

private lemma deriv_sinPowSum_full {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 < u) (huπ : u < Real.pi / (N : ℝ)) :
    0 ≤ deriv (sinPowSum m N N) u ∧ (N ≤ m → 0 < deriv (sinPowSum m N N) u) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  let θ : Fin N → ℝ → ℝ := fun j t ↦ (((j : ℝ) + 1 / 2) * Δ - t) / 2
  let y : Fin N → ℝ → ℝ := fun j t ↦ Real.cos (θ j t) ^ 2
  have hfun : sinPowSum m N N = fun t ↦ ∑ j : Fin N, y j t ^ m := by
    ext t; rw [sinPowSum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hang : (((j : ℝ) - ((N : ℝ) - 1) / 2) * Δ - t) / 2 = θ j t - Real.pi / 2 := by
      dsimp only [θ, Δ]; field_simp [hNpos.ne']; ring
    rw [hang, Real.sin_sub_pi_div_two, pow_mul, neg_sq]
  have hθ_bd : ∀ j : Fin N, 0 < θ j u ∧ θ j u < Real.pi := fun j ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    have hdiv : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
    dsimp only [θ, Δ]
    exact ⟨by have : Real.pi / (N : ℝ) ≤ ((j : ℝ) + 1 / 2) * (2 * Real.pi / (N : ℝ)) := by
                field_simp [hNpos.ne']; nlinarith [Real.pi_pos]
              linarith,
           by have : ((j : ℝ) + 1 / 2) * (2 * Real.pi / (N : ℝ)) ≤
                  2 * Real.pi - Real.pi / (N : ℝ) := by
                field_simp [hNpos.ne']; nlinarith [Real.pi_pos]
              linarith⟩
  have hy_pos : ∀ j : Fin N, 0 < y j u := fun j ↦ sq_pos_of_ne_zero <|
    cos_ne_zero_of_grid hN hu0 huπ (hθ_bd j).1 (hθ_bd j).2 (m := 2 * (j : ℤ) + 1) (by
      dsimp only [θ, Δ]; push_cast; field_simp [hNpos.ne'])
  have hy_inj : Function.Injective (fun j : Fin N ↦ y j u) := fun i j hij ↦ by
    by_contra hne
    have hθ_ne : θ i u ≠ θ j u := fun h ↦ hne <| Fin.ext <| by
      dsimp only [θ, Δ] at h
      have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
      exact_mod_cast (show (i : ℝ) = (j : ℝ) by nlinarith)
    exact cos_sq_ne_of_grid hN hu0 huπ (hθ_bd i).1 (hθ_bd i).2 (hθ_bd j).1 (hθ_bd j).2 hθ_ne
      (m := (i : ℤ) + (j : ℤ) + 1)
      (by dsimp only [θ, Δ]; push_cast; field_simp [hNpos.ne']; ring) hij
  let cy : ℝ → ℝ := fun t ↦ -((2 : ℝ) ^ (2 * N - 1))⁻¹ * Real.cos ((N : ℝ) * t)
  have hcheby : ∀ j : Fin N, ∀ t : ℝ, (chebyScaled N).eval (y j t) = cy t := fun j t ↦ by
    rw [chebyScaled_eval_cos_sq]
    have hang : (N : ℝ) * (2 * θ j t) = (Real.pi - (N : ℝ) * t) + (j : ℤ) * (2 * Real.pi) := by
      dsimp only [θ, Δ]; push_cast; field_simp [hNpos.ne']; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]; dsimp only [cy]; ring
  let A : ℝ := ((2 : ℝ) ^ (2 * N - 1))⁻¹ * (N : ℝ) * Real.sin ((N : ℝ) * u)
  have hcy_deriv : HasDerivAt cy A u := by
    have h1 : HasDerivAt (fun t ↦ Real.cos ((N : ℝ) * t))
        (-Real.sin ((N : ℝ) * u) * (N : ℝ)) u := by
      simpa using ((hasDerivAt_id u).const_mul (N : ℝ)).cos
    convert h1.const_mul (-((2 : ℝ) ^ (2 * N - 1))⁻¹) using 1; dsimp only [A]; ring
  have hA_pos : 0 < A := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hNpos hu0) ((lt_div_iff₀' hNpos).mp huπ)
    dsimp only [A]; positivity
  have hy_diff : ∀ j : Fin N, DifferentiableAt ℝ (y j) u := fun j ↦
    (((differentiableAt_const _).sub differentiableAt_id).div_const 2).cos.pow 2
  let ys : List ℝ := List.ofFn (fun j : Fin N ↦ y j u)
  have hys_nd : ys.Nodup := List.nodup_ofFn.mpr hy_inj
  have hys_ne : ys ≠ [] := fun h ↦ by
    have : ys.length = 0 := by rw [h]; rfl
    simp [ys] at this; omega
  have hF_deriv : HasDerivAt (sinPowSum m N N)
      ((m : ℝ) * A * (ys.map (fun z ↦ z ^ (m - 1) / nodalProd (ys.erase z) z)).sum) u := by
    rw [hfun]
    convert HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_cheby_nodes hN hy_inj hcheby hy_diff hcy_deriv j).pow m using 1
    rw [show ys = List.ofFn (fun j : Fin N ↦ y j u) from rfl, List.map_ofFn, List.sum_ofFn,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply]; ring
  rw [hF_deriv.deriv, lagrangeSchur_sum ys hys_nd hys_ne (m - 1),
    show ys.length = N from List.length_ofFn, show m - 1 + 1 = m by omega]
  have hys_pos : ∀ w ∈ ys, 0 < w := fun w hw ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; exact hy_pos j
  constructor
  · by_cases hlt : m < N
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hch := completeHomog_nonneg (m - N) ys fun w hw ↦ (hys_pos w hw).le
      positivity
  · intro hmN
    simp only [show ¬ (m < N) by omega, ↓reduceIte]
    rcases List.exists_cons_of_ne_nil hys_ne with ⟨y₀, tl, hcons⟩
    rw [hcons]
    have hch := completeHomog_pos_of_head_pos (m - N)
      (hys_pos y₀ (by rw [hcons]; exact List.mem_cons_self ..))
      (fun w hw ↦ (hys_pos w (by rw [hcons]; exact List.mem_cons_of_mem y₀ hw)).le)
    positivity

private lemma deriv_sinPowSum_pred {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    {u : ℝ} (hu0 : 0 < u) (huπ : u < Real.pi / (N : ℝ)) :
    0 < deriv (sinPowSum m N (N - 1)) u := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  let ψ : Fin N → ℝ → ℝ := fun k t ↦ ((k : ℝ) * Δ - t) / 2
  let z : Fin N → ℝ → ℝ := fun k t ↦ Real.cos (ψ k t) ^ 2
  have hfun : sinPowSum m N (N - 1) =
      fun t ↦ (∑ k : Fin N, z k t ^ m) - z ⟨0, by omega⟩ t ^ m := by
    ext t; rw [sinPowSum]
    cases N with
    | zero => omega
    | succ n =>
        rw [Fin.sum_univ_succ (fun k : Fin (n + 1) ↦ z k t ^ m),
          show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hang : (((j : ℝ) - (((n + 1 - 1 : ℕ) : ℝ) - 1) / 2) * Δ - t) / 2 =
            ψ j.succ t - Real.pi / 2 := by
          simp only [Nat.add_sub_cancel, ψ, Δ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          field_simp [hNpos.ne']; ring
        rw [hang, Real.sin_sub_pi_div_two, pow_mul, neg_sq]
  have hz0_eq : z ⟨0, by omega⟩ u = Real.cos (u / 2) ^ 2 := by
    simp only [z, ψ, Nat.cast_zero, zero_mul, zero_sub, neg_div, Real.cos_neg]
  have hu2_lt : u / 2 < Real.pi / 2 := by
    linarith [div_le_self Real.pi_pos.le (by exact_mod_cast hN1 : (1 : ℝ) ≤ (N : ℝ))]
  have hcos_u : 0 < Real.cos (u / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2_lt⟩
  have hz0_pos : 0 < z ⟨0, by omega⟩ u := by rw [hz0_eq]; exact sq_pos_of_pos hcos_u
  have hψ_bd : ∀ k : Fin N, k.1 ≠ 0 → u / 2 < ψ k u ∧ ψ k u < Real.pi - u / 2 := fun k hk0 ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hΔ_eq : 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) := by ring
    dsimp only [ψ, Δ]
    have hlo : 2 * Real.pi / (N : ℝ) ≤ (k : ℝ) * (2 * Real.pi / (N : ℝ)) := by
      nlinarith [div_pos Real.pi_pos hNpos]
    have hhi : (k : ℝ) * (2 * Real.pi / (N : ℝ)) ≤ 2 * Real.pi - 2 * Real.pi / (N : ℝ) := by
      field_simp [hNpos.ne']; nlinarith [Real.pi_pos]
    exact ⟨by linarith, by linarith [div_pos Real.pi_pos hNpos]⟩
  have hz_tail : ∀ k : Fin N, k.1 ≠ 0 → 0 < z k u ∧ z k u < z ⟨0, by omega⟩ u := fun k hk0 ↦ by
    have hb := hψ_bd k hk0
    refine ⟨sq_pos_of_ne_zero <| cos_ne_zero_of_grid hN1 hu0 huπ (by linarith) (by linarith)
      (m := 2 * (k : ℤ)) (by dsimp only [ψ, Δ]; push_cast; field_simp [hNpos.ne']), ?_⟩
    rw [hz0_eq]
    have habs : |Real.cos (ψ k u)| < Real.cos (u / 2) := by
      rw [abs_lt]
      refine ⟨?_, Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hb.1⟩
      have h1 := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hb.2
      rw [Real.cos_pi_sub] at h1; linarith
    nlinarith [sq_abs (Real.cos (ψ k u)), abs_nonneg (Real.cos (ψ k u))]
  have hz_inj : Function.Injective (fun k : Fin N ↦ z k u) := fun i j hij ↦ by
    by_contra hne
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0] at hij
      exact (hz_tail j (fun hj ↦ hne (Fin.ext (hi0.trans hj.symm)))).2.ne' hij
    · by_cases hj0 : j.1 = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0] at hij; exact (hz_tail i hi0).2.ne hij
      · have hψ_ne : ψ i u ≠ ψ j u := fun h ↦ hne <| Fin.ext <| by
          dsimp only [ψ, Δ] at h; have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
          exact_mod_cast (show (i : ℝ) = (j : ℝ) by nlinarith)
        have hbi := hψ_bd i hi0; have hbj := hψ_bd j hj0
        exact cos_sq_ne_of_grid hN1 hu0 huπ (by linarith) (by linarith) (by linarith) (by linarith)
          hψ_ne (m := (i : ℤ) + (j : ℤ))
          (by dsimp only [ψ, Δ]; push_cast; field_simp [hNpos.ne']; ring) hij
  let cz : ℝ → ℝ := fun t ↦ ((2 : ℝ) ^ (2 * N - 1))⁻¹ * Real.cos ((N : ℝ) * t)
  have hcheby : ∀ k : Fin N, ∀ t : ℝ, (chebyScaled N).eval (z k t) = cz t := fun k t ↦ by
    rw [chebyScaled_eval_cos_sq]
    have hang : (N : ℝ) * (2 * ψ k t) = -((N : ℝ) * t) + (k : ℤ) * (2 * Real.pi) := by
      dsimp only [ψ, Δ]; push_cast; field_simp [hNpos.ne']; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  let A : ℝ := ((2 : ℝ) ^ (2 * N - 1))⁻¹ * (N : ℝ) * Real.sin ((N : ℝ) * u)
  have hcz_deriv : HasDerivAt cz (-A) u := by
    convert (((hasDerivAt_id u).const_mul (N : ℝ)).cos.const_mul ((2 : ℝ) ^ (2 * N - 1))⁻¹) using 1
    · ext t; simp [cz]
    · dsimp only [A]; simp only [id_eq]; ring
  have hA_pos : 0 < A := by
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos hNpos hu0) ((lt_div_iff₀' hNpos).mp huπ)
    dsimp only [A]; positivity
  have hz_diff : ∀ k : Fin N, DifferentiableAt ℝ (z k) u := fun k ↦
    (((differentiableAt_const _).sub differentiableAt_id).div_const 2).cos.pow 2
  let zs : List ℝ := List.ofFn (fun k : Fin N ↦ z k u)
  have hzs_nd : zs.Nodup := List.nodup_ofFn.mpr hz_inj
  have hzs_cons : ∃ tl : List ℝ, zs = z ⟨0, by omega⟩ u :: tl ∧
      tl ≠ [] ∧ ∀ w ∈ tl, 0 < w ∧ w < z ⟨0, by omega⟩ u := by
    cases N with
    | zero => omega
    | succ n =>
        refine ⟨List.ofFn (fun j : Fin n ↦ z j.succ u),
          List.ofFn_succ (f := fun k : Fin (n + 1) ↦ z k u), fun h ↦ ?_, fun w hw ↦ ?_⟩
        · have : (List.ofFn (fun j : Fin n ↦ z j.succ u)).length = 0 := by rw [h]; rfl
          simp at this; omega
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; exact hz_tail j.succ (Nat.succ_ne_zero j.1)
  obtain ⟨tl, hzs_eq, htl_ne, htl_mem⟩ := hzs_cons
  have hF_deriv : HasDerivAt (sinPowSum m N (N - 1))
      ((m : ℝ) * A * (z ⟨0, by omega⟩ u ^ (m - 1) / nodalProd tl (z ⟨0, by omega⟩ u) -
        (zs.map (fun w ↦ w ^ (m - 1) / nodalProd (zs.erase w) w)).sum)) u := by
    rw [hfun]
    have hz_d := fun k ↦ hasDerivAt_cheby_nodes hN1 hz_inj hcheby hz_diff hcz_deriv k
    convert (HasDerivAt.fun_sum fun k _ ↦ (hz_d k).pow m).fun_sub
      ((hz_d ⟨0, by omega⟩).pow m) using 1
    have herase0 : zs.erase (z ⟨0, by omega⟩ u) = tl := by rw [hzs_eq]; simp
    rw [herase0, show zs = List.ofFn (fun k : Fin N ↦ z k u) from rfl, List.map_ofFn,
      List.sum_ofFn, mul_sub, Finset.mul_sum]
    have hsum_eq :
        ∑ k : Fin N, (m : ℝ) * z k u ^ (m - 1) * (-A / nodalProd (zs.erase (z k u)) (z k u)) =
        -(∑ k : Fin N, (m : ℝ) * A *
          ((fun w ↦ w ^ (m - 1) / nodalProd (zs.erase w) w) ∘ fun k ↦ z k u) k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Function.comp_apply]; ring
    rw [hsum_eq]; ring
  rw [hF_deriv.deriv, lagrangeSchur_sum zs hzs_nd (by rw [hzs_eq]; simp) (m - 1), hzs_eq]
  simp only [List.length_cons]
  have hdiff_pos := sub_pos.mpr (lagrangeSchur_head_gt hz0_pos htl_ne htl_mem (m - 1))
  positivity

/-! ### Section 4: Discrete unimodality in `s` (by steps of `2`) -/

private def sinPowTerm (m : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t / 2) ^ (2 * m)

private def sinPowTermDeriv (m : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ) * Real.sin (t / 2) ^ (2 * m - 1) * Real.cos (t / 2)

private lemma hasDerivAt_sinPowTerm (m : ℕ) (t : ℝ) :
    HasDerivAt (sinPowTerm m) (sinPowTermDeriv m t) t := by
  have h2 := ((hasDerivAt_id t).div_const 2).sin.pow (2 * m)
  convert h2 using 1
  · ext x; simp [sinPowTerm]
  · simp only [sinPowTermDeriv, id_eq]; push_cast; ring

private lemma hasDerivAt_sinPowTermDeriv {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (sinPowTermDeriv m)
      (((m : ℝ) / 2) * Real.sin (t / 2) ^ (2 * m - 2) *
        (2 * (m : ℝ) * Real.cos (t / 2) ^ 2 - 1)) t := by
  have h1 : HasDerivAt (fun x ↦ x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hprod := ((h1.sin.pow (2 * m - 1)).const_mul (m : ℝ)).mul h1.cos
  convert hprod using 1
  · ext x; simp [sinPowTermDeriv]
  · have h2m1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hexp1 : Real.sin (t / 2) ^ (2 * m - 1) * Real.sin (t / 2) =
        Real.sin (t / 2) ^ (2 * m - 2) * Real.sin (t / 2) ^ 2 := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    simp only [Pi.pow_apply, h2m1, show 2 * m - 1 - 1 = 2 * m - 2 by omega]
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    linear_combination ((m : ℝ) / 2) * Real.sin (t / 2) ^ (2 * m - 2) * hsc +
      ((m : ℝ) / 2) * hexp1

private lemma sinPowTermDeriv_unimodal {m : ℕ} (hm : 1 ≤ m) :
    ∃ tm ∈ Set.Ioo (0 : ℝ) Real.pi,
      StrictMonoOn (sinPowTermDeriv m) (Set.Icc 0 tm) ∧
      StrictAntiOn (sinPowTermDeriv m) (Set.Icc tm Real.pi) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let c : ℝ := 1 / √(2 * (m : ℝ))
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact (Real.lt_sqrt zero_le_one).mpr (by nlinarith)
  have hcsq : c ^ 2 = 1 / (2 * (m : ℝ)) := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
  let tm : ℝ := 2 * Real.arccos c
  have harc0 : 0 < Real.arccos c := Real.arccos_pos.mpr hc1
  have harc1 : Real.arccos c < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc0
  refine ⟨tm, ⟨by dsimp only [tm]; linarith, by dsimp only [tm]; linarith⟩, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 tm)
      (fun t _ ↦ (hasDerivAt_sinPowTermDeriv hm t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hasDerivAt_sinPowTermDeriv hm t).deriv]
    have ht2 : t / 2 < Real.arccos c := by dsimp only [tm] at ht; linarith [ht.2]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1] : 0 < t / 2) (by linarith)
    have hcos_gt : c < Real.cos (t / 2) := by
      simpa [Real.cos_arccos (by linarith) hc1.le] using
        Real.strictAntiOn_cos ⟨by linarith [ht.1], by linarith⟩ ⟨harc0.le, by linarith⟩ ht2
    have hsq : 1 / (2 * (m : ℝ)) < Real.cos (t / 2) ^ 2 := by
      rw [← hcsq]; exact sq_lt_sq' (by linarith) hcos_gt
    have hfac : 0 < 2 * (m : ℝ) * Real.cos (t / 2) ^ 2 - 1 := by
      have := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr hsq
      rw [mul_one_div_cancel (by positivity)] at this; linarith
    exact mul_pos (mul_pos (by positivity) (pow_pos hsin _)) hfac
  · refine strictAntiOn_of_deriv_neg (convex_Icc tm Real.pi)
      (fun t _ ↦ (hasDerivAt_sinPowTermDeriv hm t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hasDerivAt_sinPowTermDeriv hm t).deriv]
    have ht1 : Real.arccos c < t / 2 := by dsimp only [tm] at ht; linarith [ht.1]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t / 2) (by linarith [ht.2])
    have hcos_pos : 0 < Real.cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ht.2]⟩
    have hcos_lt : Real.cos (t / 2) < c := by
      simpa [Real.cos_arccos (by linarith) hc1.le] using
        Real.strictAntiOn_cos ⟨harc0.le, by linarith⟩ ⟨by linarith, by linarith [ht.2]⟩ ht1
    have hsq : Real.cos (t / 2) ^ 2 < 1 / (2 * (m : ℝ)) := by
      rw [← hcsq]; exact sq_lt_sq' (by linarith) hcos_lt
    have hfac : 2 * (m : ℝ) * Real.cos (t / 2) ^ 2 - 1 < 0 := by
      have := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr hsq
      rw [mul_one_div_cancel (by positivity)] at this; linarith
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (pow_pos hsin _)) hfac

private lemma deriv_sinPowSum_step_two (m N s : ℕ) (u : ℝ) :
    deriv (sinPowSum m N (s + 2)) u - deriv (sinPowSum m N s) u =
      sinPowTermDeriv m (((s : ℝ) + 1) / 2 * (2 * Real.pi / (N : ℝ)) + u) -
        sinPowTermDeriv m (((s : ℝ) + 1) / 2 * (2 * Real.pi / (N : ℝ)) - u) := by
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  let β : ℝ := ((s : ℝ) + 1) / 2 * Δ
  have hstep : ∀ t : ℝ, sinPowSum m N (s + 2) t - sinPowSum m N s t =
      sinPowTerm m (β + t) + sinPowTerm m (β - t) := fun t ↦ by
    rw [sinPowSum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hmid : (∑ j : Fin s, Real.sin (((((j.castSucc.succ : Fin (s + 2)) : ℝ) -
        (((s + 2 : ℕ) : ℝ) - 1) / 2) * Δ - t) / 2) ^ (2 * m)) = sinPowSum m N s t := by
      rw [sinPowSum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Δ]; congr 2; push_cast; ring
    have hleft : Real.sin (((((0 : Fin (s + 2)) : ℝ) - (((s + 2 : ℕ) : ℝ) - 1) / 2) * Δ - t) / 2) ^
        (2 * m) = sinPowTerm m (β + t) := by
      rw [sinPowTerm, show ((((0 : Fin (s + 2)) : ℝ) - (((s + 2 : ℕ) : ℝ) - 1) / 2) * Δ - t) / 2 =
        -((β + t) / 2) by simp only [Fin.val_zero, β]; push_cast; ring,
        Real.sin_neg, pow_mul, neg_sq, ← pow_mul]
    have hright : Real.sin ((((((Fin.last s).succ : Fin (s + 2)) : ℝ) -
        (((s + 2 : ℕ) : ℝ) - 1) / 2) * Δ - t) / 2) ^ (2 * m) = sinPowTerm m (β - t) := by
      rw [sinPowTerm]; congr 2; simp only [Fin.val_succ, Fin.val_last, β]; push_cast; ring
    rw [hmid, hleft, hright]; ring
  have hd : ∀ k : ℕ, DifferentiableAt ℝ (sinPowSum m N k) u := fun k ↦
    DifferentiableAt.fun_sum fun _ _ ↦
      (((differentiableAt_const _).sub differentiableAt_id).div_const 2).sin.pow (2 * m)
  have hdiff := (hd (s + 2)).hasDerivAt.fun_sub (hd s).hasDerivAt
  have h1 : HasDerivAt (fun t ↦ sinPowTerm m (β + t)) (sinPowTermDeriv m (β + u)) u := by
    simpa [Function.comp_def] using
      (hasDerivAt_sinPowTerm m (β + u)).comp u ((hasDerivAt_const u β).fun_add (hasDerivAt_id u))
  have h2 : HasDerivAt (fun t ↦ sinPowTerm m (β - t)) (-sinPowTermDeriv m (β - u)) u := by
    simpa [Function.comp_def] using
      (hasDerivAt_sinPowTerm m (β - u)).comp u ((hasDerivAt_const u β).fun_sub (hasDerivAt_id u))
  rw [show (fun t ↦ sinPowSum m N (s + 2) t - sinPowSum m N s t) =
      fun t ↦ sinPowTerm m (β + t) + sinPowTerm m (β - t) from funext hstep] at hdiff
  exact hdiff.unique (by simpa [sub_eq_add_neg] using h1.fun_add h2)

private lemma strict_interior_min_of_step_neg {K : ℕ} {a : ℕ → ℝ}
    (hstep : ∀ r₁ r₂, r₁ < r₂ → r₂ < K → a (r₁ + 1) - a r₁ ≤ 0 → a (r₂ + 1) - a r₂ < 0)
    {r : ℕ} (hr0 : 0 < r) (hrK : r < K) : min (a 0) (a K) < a r := by
  by_cases hneg : a r - a (r - 1) ≤ 0
  · have hdec : ∀ j, r ≤ j → j < K → a (j + 1) < a j := fun j hrj hjK ↦ by
      linarith [hstep (r - 1) j (by omega) hjK (by rwa [Nat.sub_add_cancel hr0])]
    have hltK : ∀ d : ℕ, r + d ≤ K → 1 ≤ d → a (r + d) < a r := fun d ↦ by
      induction d with
      | zero => omega
      | succ d ih =>
          intro hle _; rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
          · exact hdec r le_rfl (by omega)
          · have h1 := hdec (r + d) (by omega) (by omega)
            rw [Nat.add_assoc] at h1; linarith [ih (by omega) hd]
    have hK := hltK (K - r) (by omega) (by omega)
    rw [Nat.add_sub_of_le hrK.le] at hK; exact lt_of_le_of_lt (min_le_right _ _) hK
  · push Not at hneg
    have hinc : ∀ i, i < r → a i < a (i + 1) := fun i hir ↦ by
      rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hir) with hi | hi
      · have heq : i = r - 1 := by omega
        subst heq; rw [Nat.sub_add_cancel hr0]; linarith
      · by_contra hle; push Not at hle
        have hbad := hstep i (r - 1) (by omega) (by omega) (by linarith)
        rw [Nat.sub_add_cancel hr0] at hbad; linarith
    have hgt0 : ∀ d : ℕ, d ≤ r → 1 ≤ d → a 0 < a d := fun d ↦ by
      induction d with
      | zero => omega
      | succ d ih =>
          intro hdr _; rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
          · exact hinc 0 hr0
          · linarith [hinc d (by omega), ih (by omega) hd]
    exact lt_of_le_of_lt (min_le_left _ _) (hgt0 r le_rfl hr0)

private lemma deriv_sinPowSum_one_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 < u) (huπ : u < Real.pi / (N : ℝ)) :
    0 < deriv (sinPowSum m N 1) u := by
  have h1 : sinPowSum m N 1 = sinPowTerm m := by
    ext t
    simp only [sinPowSum, sinPowTerm, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, Nat.cast_one,
      sub_self, zero_div, zero_sub, zero_mul, neg_div, Real.sin_neg]
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [h1, (hasDerivAt_sinPowTerm m u).deriv, sinPowTermDeriv]
  have hu2_lt : u / 2 < Real.pi / 2 := by
    linarith [div_le_self Real.pi_pos.le (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))]
  have hsin : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (u / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2_lt⟩
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hm) (pow_pos hsin _)) hcos

private lemma deriv_sinPowSum_nonneg_and_pos {m N s : ℕ} (hm : 1 ≤ m) (hs1 : 1 ≤ s)
    (hsN : s ≤ N) {u : ℝ} (hu0 : 0 < u) (huπ : u < Real.pi / (N : ℝ)) :
    0 ≤ deriv (sinPowSum m N s) u ∧ (s < N ∨ N ≤ m → 0 < deriv (sinPowSum m N s) u) := by
  have hN1 : 1 ≤ N := le_trans hs1 hsN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rcases eq_or_lt_of_le hsN with rfl | hs_lt
  · have hf := deriv_sinPowSum_full hm hN1 hu0 huπ
    exact ⟨hf.1, fun h ↦ hf.2 (h.resolve_left (lt_irrefl _))⟩
  have hN2 : 2 ≤ N := by omega
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hs_lt) with rfl | hs_lt_pred
  · have hp := deriv_sinPowSum_pred hm hN2 hu0 huπ; exact ⟨hp.le, fun _ ↦ hp⟩
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · have h1 := deriv_sinPowSum_one_pos hm hN1 hu0 huπ; exact ⟨h1.le, fun _ ↦ h1⟩
  obtain ⟨tm, ⟨htm0, htmπ⟩, hmono, hanti⟩ := sinPowTermDeriv_unimodal hm
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  let p : ℕ := s % 2; let r : ℕ := s / 2; let K : ℕ := (N - p) / 2
  have hsr : s = p + 2 * r := by omega
  let a : ℕ → ℝ := fun k ↦ deriv (sinPowSum m N (p + 2 * k)) u
  have ha_step : ∀ r₁ r₂, r₁ < r₂ → r₂ < K → a (r₁ + 1) - a r₁ ≤ 0 → a (r₂ + 1) - a r₂ < 0 := by
    intro r₁ r₂ h12 h2K hle
    have hrew : ∀ k, p + 2 * (k + 1) = (p + 2 * k) + 2 := fun _ ↦ by ring
    dsimp only [a] at hle ⊢
    rw [hrew r₁, deriv_sinPowSum_step_two m N (p + 2 * r₁) u] at hle
    rw [hrew r₂, deriv_sinPowSum_step_two m N (p + 2 * r₂) u]
    have hbd : ∀ k < K, 0 < (((p + 2 * k : ℕ) : ℝ) + 1) / 2 * Δ - u ∧
        (((p + 2 * k : ℕ) : ℝ) + 1) / 2 * Δ + u < Real.pi := fun k hk ↦ by
      have h1 : Real.pi / (N : ℝ) ≤ (((p + 2 * k : ℕ) : ℝ) + 1) / 2 * Δ := by
        dsimp only [Δ]; field_simp [hNpos.ne']; nlinarith [Real.pi_pos]
      have h2 : (((p + 2 * k : ℕ) : ℝ) + 1) / 2 * Δ ≤ Real.pi - Real.pi / (N : ℝ) := by
        dsimp only [Δ]; field_simp [hNpos.ne']
        have hkN : (((p + 2 * k : ℕ) : ℝ) + 2) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : p + 2 * k + 2 ≤ N)
        nlinarith [Real.pi_pos]
      exact ⟨by linarith, by linarith⟩
    set α₁ : ℝ := (((p + 2 * r₁ : ℕ) : ℝ) + 1) / 2 * Δ
    set α₂ : ℝ := (((p + 2 * r₂ : ℕ) : ℝ) + 1) / 2 * Δ
    have hb1 : 0 < α₁ - u ∧ α₁ + u < Real.pi := hbd r₁ (lt_trans h12 h2K)
    have hb2 : 0 < α₂ - u ∧ α₂ + u < Real.pi := hbd r₂ h2K
    have hle' : sinPowTermDeriv m (α₁ + u) - sinPowTermDeriv m (α₁ - u) ≤ 0 := hle
    change sinPowTermDeriv m (α₂ + u) - sinPowTermDeriv m (α₂ - u) < 0
    have htm_lt : tm < α₁ + u := by
      by_contra h; push Not at h
      linarith [hmono ⟨hb1.1.le, by linarith⟩ ⟨by linarith, h⟩ (by linarith)]
    have hgap : 2 * (Real.pi / (N : ℝ)) ≤ α₂ - α₁ := by
      have hle12 : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast h12
      have hΔpos : 0 < Δ := by positivity
      rw [show 2 * (Real.pi / (N : ℝ)) = Δ by dsimp only [Δ]; ring]
      dsimp only [α₁, α₂]; push_cast; nlinarith
    have htm_le2 : tm ≤ α₂ - u := by linarith
    linarith [hanti ⟨htm_le2, by linarith⟩ ⟨by linarith, hb2.2.le⟩ (by linarith)]
  have ha0 : 0 ≤ a 0 := by
    rcases (by omega : p = 0 ∨ p = 1) with hp | hp
    · have h0 : sinPowSum m N (p + 2 * 0) = fun _ ↦ 0 := by ext; simp [sinPowSum, hp]
      dsimp only [a]; rw [h0, deriv_const]
    · dsimp only [a]; rw [hp]; exact (deriv_sinPowSum_one_pos hm hN1 hu0 huπ).le
  have haK : 0 ≤ a K := by
    dsimp only [a]
    rcases (by omega : p + 2 * K = N ∨ p + 2 * K = N - 1) with hEq | hEq
    · rw [hEq]; exact (deriv_sinPowSum_full hm hN1 hu0 huπ).1
    · rw [hEq]; exact (deriv_sinPowSum_pred hm hN2 hu0 huπ).le
  have hpos : 0 < deriv (sinPowSum m N s) u := by
    rw [hsr]
    exact lt_of_le_of_lt (le_min ha0 haK)
      (strict_interior_min_of_step_neg ha_step (by omega) (by omega))
  exact ⟨hpos.le, fun _ ↦ hpos⟩

/-! ### Section 5: Main theorems on small-circle midpoint optimality and discrete convexity -/

private def blockShiftDist (φ₀ : ℝ) (N s : ℕ) (u : ℝ) : ℝ :=
  ∑ j : Fin s, sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - u) ^ 2

private lemma fin_rev_cast {s : ℕ} (j : Fin s) :
    ((Fin.rev j : Fin s) : ℝ) = (s : ℝ) - 1 - (j : ℝ) := by
  simp only [Fin.val_rev]; rw [Nat.cast_sub j.isLt, Nat.cast_succ]; ring

private lemma blockShiftDist_zero (φ₀ : ℝ) (N s : ℕ) :
    blockShiftDist φ₀ N s 0 = smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s := by
  simp [blockShiftDist, smallCircleBlockDist_def]

private lemma blockShiftDist_neg (φ₀ : ℝ) (N s : ℕ) (u : ℝ) :
    blockShiftDist φ₀ N s (-u) = blockShiftDist φ₀ N s u := by
  rw [blockShiftDist, blockShiftDist]
  refine (Equiv.sum_comp (Fin.revPerm (n := s)) _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Fin.revPerm_apply]
  rw [show (((Fin.rev j : Fin s) : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - (-u) =
    -((((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - u)) by rw [fin_rev_cast]; ring,
    sigma_neg_right]

private lemma blockShiftDist_abs (φ₀ : ℝ) (N s : ℕ) (u : ℝ) :
    blockShiftDist φ₀ N s |u| = blockShiftDist φ₀ N s u := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, blockShiftDist_neg]

private lemma blockShiftDist_add_int_mul_two_pi (φ₀ : ℝ) (N s : ℕ) (u : ℝ) (k : ℤ) :
    blockShiftDist φ₀ N s (u + (k : ℝ) * (2 * Real.pi)) = blockShiftDist φ₀ N s u := by
  rw [blockShiftDist, blockShiftDist]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - (u + (k : ℝ) * (2 * Real.pi)) =
    (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - u) +
      ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, sigma_add_int_mul_two_pi]

private lemma sum_eq_blockShiftDist (φ₀ : ℝ) (N s : ℕ) (θ₀ θ : ℝ) :
    (∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ) ^ 2) =
      blockShiftDist φ₀ N s (θ - (θ₀ + ((s : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)))) := by
  rw [blockShiftDist]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

private lemma blockShiftDist_step_diff (φ₀ : ℝ) {N s : ℕ} (hs1 : 1 ≤ s) (v : ℝ) :
    blockShiftDist φ₀ N s (v + Real.pi / (N : ℝ)) -
        blockShiftDist φ₀ N s (v - Real.pi / (N : ℝ)) =
      sigma φ₀ ((s : ℝ) * Real.pi / (N : ℝ) + v) ^ 2 -
        sigma φ₀ ((s : ℝ) * Real.pi / (N : ℝ) - v) ^ 2 := by
  cases s with
  | zero => omega
  | succ m =>
      rw [blockShiftDist, blockShiftDist, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hmid :
          (∑ i : Fin m, sigma φ₀ (((i.succ : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (N : ℝ)) - (v + Real.pi / (N : ℝ))) ^ 2) =
          ∑ i : Fin m, sigma φ₀ (((i.castSucc : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (N : ℝ)) - (v - Real.pi / (N : ℝ))) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by
          congr 2; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      have h0 : sigma φ₀ ((((0 : Fin (m + 1)) : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (N : ℝ)) - (v + Real.pi / (N : ℝ))) =
          sigma φ₀ (((m + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) + v) := by
        rw [← sigma_neg_right]; congr 1
        simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
      have hl : sigma φ₀ ((((Fin.last m : Fin (m + 1)) : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (N : ℝ)) - (v - Real.pi / (N : ℝ))) =
          sigma φ₀ (((m + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) - v) := by
        congr 1; simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
      rw [hmid, h0, hl]; ring

/-- Exact strict monotonicity of the shifted small-circle block distortion on `[0, π / N]` for all
latitudes `φ₀ ∈ [0, π / 2)` and all contiguous block sizes `1 ≤ s ≤ N`. -/
theorem smallCircle_blockShift_strictMonoOn {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    StrictMonoOn
      (fun u ↦ ∑ j : Fin s,
        sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) - u) ^ 2)
      (Set.Icc 0 (Real.pi / (N : ℝ))) := by
  have hN1 : 1 ≤ N := le_trans hs1 hsN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  rcases eq_or_lt_of_le h0 with rfl | h0_pos
  · intro u₁ hu₁ u₂ hu₂ hlt
    have heq : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / (N : ℝ)),
        blockShiftDist 0 N s u =
        (∑ j : Fin s, (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2) + (s : ℝ) * u ^ 2 := fun u hu ↦ by
      have hterm : ∀ j : Fin s,
          sigma 0 (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u) ^ 2 =
            (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u) ^ 2 := fun j ↦ by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        have hj1 : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast j.isLt
        have hsN' : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
        have hΔpos : 0 < Δ := by positivity
        have h2 : ((s : ℝ) - 1) / 2 * Δ + Real.pi / (N : ℝ) ≤ Real.pi := by
          dsimp only [Δ]; field_simp [hNpos.ne']; nlinarith [Real.pi_pos]
        rw [sigma_zero_left (by nlinarith [hu.2]) (by nlinarith [hu.1, div_pos Real.pi_pos hNpos]),
          sq_abs]
      have hlin : ∑ j : Fin s, ((j : ℝ) - ((s : ℝ) - 1) / 2) = 0 := by
        have hrev : ∑ j : Fin s, ((j : ℝ) - ((s : ℝ) - 1) / 2) =
            ∑ j : Fin s, (((Fin.rev j : Fin s) : ℝ) - ((s : ℝ) - 1) / 2) := by
          simpa only [Fin.revPerm_apply] using (Equiv.sum_comp (Fin.revPerm (n := s))
            (fun j : Fin s ↦ ((j : ℝ) - ((s : ℝ) - 1) / 2))).symm
        have hsum0 : ∑ j : Fin s, (((j : ℝ) - ((s : ℝ) - 1) / 2) +
            (((Fin.rev j : Fin s) : ℝ) - ((s : ℝ) - 1) / 2)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [fin_rev_cast]; ring
        rw [Finset.sum_add_distrib, ← hrev] at hsum0; linarith
      rw [blockShiftDist, Finset.sum_congr rfl fun j _ ↦ hterm j]
      have hexp : ∑ j : Fin s, (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u) ^ 2 =
          (∑ j : Fin s, (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2) -
            2 * u * Δ * (∑ j : Fin s, ((j : ℝ) - ((s : ℝ) - 1) / 2)) + ∑ _j : Fin s, u ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hlin]; simp
    change blockShiftDist 0 N s u₁ < blockShiftDist 0 N s u₂
    rw [heq u₁ hu₁, heq u₂ hu₂]; nlinarith [sq_lt_sq' (by linarith [hu₁.1]) hlt]
  · have hcos_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
    have hcos_lt : Real.cos φ₀ < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨h0_pos.le, by linarith⟩ h0_pos
    have hterm_summ : ∀ t : ℝ, Summable (fun m : ℕ ↦
        arcsinSqCoeff m * Real.cos φ₀ ^ (2 * (m + 1)) * Real.sin (t / 2) ^ (2 * (m + 1))) := by
      intro t
      refine Summable.of_norm_bounded
        (summable_geometric_of_lt_one (sq_nonneg (Real.cos φ₀)) (by nlinarith)) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (arcsinSqCoeff_pos m),
        abs_of_pos (pow_pos hcos_pos _), abs_pow]
      have hcpow : Real.cos φ₀ ^ (2 * (m + 1)) ≤ (Real.cos φ₀ ^ 2) ^ m := by
        have hq1 : Real.cos φ₀ ^ 2 < 1 := by nlinarith
        rw [pow_mul, pow_succ]; nlinarith [pow_nonneg (sq_nonneg (Real.cos φ₀)) m]
      have h1 : |Real.sin (t / 2)| ^ (2 * (m + 1)) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have := mul_le_mul (mul_le_mul (arcsinSqCoeff_le_one m) hcpow (by positivity) zero_le_one)
        h1 (by positivity) (by positivity)
      linarith
    have hsumm : ∀ u : ℝ, Summable (fun m : ℕ ↦
        arcsinSqCoeff m * Real.cos φ₀ ^ (2 * (m + 1)) * sinPowSum (m + 1) N s u) := fun u ↦
      (summable_sum (s := Finset.univ) fun (j : Fin s) _ ↦
        hterm_summ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u)).congr fun m ↦ by
        simp only [sinPowSum, Finset.mul_sum, Δ]
    have hrepr : ∀ u : ℝ, blockShiftDist φ₀ N s u =
        4 * ∑' m : ℕ,
          arcsinSqCoeff m * Real.cos φ₀ ^ (2 * (m + 1)) * sinPowSum (m + 1) N s u := fun u ↦ by
      rw [blockShiftDist, Finset.sum_congr rfl fun j _ ↦ sigma_sq_eq_tsum h0_pos hπ _,
        ← Finset.mul_sum, ← Summable.tsum_finsetSum fun j _ ↦ hterm_summ _]
      congr 1; exact tsum_congr fun _ ↦ by rw [← Finset.mul_sum, sinPowSum]
    intro u₁ hu₁ u₂ hu₂ hlt
    change blockShiftDist φ₀ N s u₁ < blockShiftDist φ₀ N s u₂
    rw [hrepr u₁, hrepr u₂]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num : (0 : ℝ) < 4)
    have hdiff_F : ∀ k : ℕ, Differentiable ℝ (sinPowSum k N s) := fun k u ↦
      DifferentiableAt.fun_sum fun _ _ ↦
        (((differentiableAt_const _).sub differentiableAt_id).div_const 2).sin.pow (2 * k)
    refine (hsumm u₁).tsum_lt_tsum (i := N - 1) (fun m ↦ ?_) ?_ (hsumm u₂)
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / (N : ℝ)))
        (hdiff_F (m + 1)).continuous.continuousOn (hdiff_F (m + 1)).differentiableOn
        fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (deriv_sinPowSum_nonneg_and_pos (Nat.succ_pos m) hs1 hsN hu.1 hu.2).1
      exact mul_le_mul_of_nonneg_left (hmono hu₁ hu₂ hlt.le)
        (mul_nonneg (arcsinSqCoeff_pos m).le (pow_nonneg hcos_pos.le _))
    · have hstrict := strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / (N : ℝ)))
        (hdiff_F (N - 1 + 1)).continuous.continuousOn fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (deriv_sinPowSum_nonneg_and_pos (Nat.succ_pos _) hs1 hsN hu.1 hu.2).2
            (Or.inr (by omega))
      exact mul_lt_mul_of_pos_left (hstrict hu₁ hu₂ hlt)
        (mul_pos (arcsinSqCoeff_pos _) (pow_pos hcos_pos _))

private lemma blockShiftDist_gt_zero_of_pos_le_pi {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N) {u : ℝ} (hu0 : 0 < u) (huπ : u ≤ Real.pi) :
    blockShiftDist φ₀ N s 0 < blockShiftDist φ₀ N s u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hc : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  let h : ℝ := Real.pi / (N : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos hNpos
  have hstep : ∀ w : ℝ, h < w → w ≤ Real.pi →
      blockShiftDist φ₀ N s (w - 2 * h) < blockShiftDist φ₀ N s w := fun w hw1 hw2 ↦ by
    let v : ℝ := w - h
    have hv0 : 0 < v := sub_pos.mpr hw1
    have hvπ : v < Real.pi := by dsimp only [v]; linarith
    have hAπ : (s : ℝ) * h < Real.pi := by
      dsimp only [h]; rw [← mul_div_assoc, div_lt_iff₀ hNpos]
      nlinarith [Real.pi_pos, (by exact_mod_cast hsN : (s : ℝ) < (N : ℝ))]
    have hcos_lt : Real.cos ((s : ℝ) * h + v) < Real.cos ((s : ℝ) * h - v) := by
      rw [Real.cos_add ((s : ℝ) * h) v, Real.cos_sub ((s : ℝ) * h) v]
      nlinarith [Real.sin_pos_of_pos_of_lt_pi (by positivity) hAπ,
        Real.sin_pos_of_pos_of_lt_pi hv0 hvπ]
    have harg : ∀ t : ℝ, Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos t ∈ Set.Icc (-1 : ℝ) 1 :=
      fun t ↦
        ⟨by nlinarith [Real.sin_sq_add_cos_sq φ₀, Real.neg_one_le_cos t, sq_nonneg (Real.cos φ₀)],
         by nlinarith [Real.sin_sq_add_cos_sq φ₀, Real.cos_le_one t, sq_nonneg (Real.cos φ₀)]⟩
    have hsig_lt : sigma φ₀ ((s : ℝ) * h - v) < sigma φ₀ ((s : ℝ) * h + v) := by
      rw [sigma_def, sigma_def]
      exact Real.strictAntiOn_arccos (harg _) (harg _) (by nlinarith [sq_pos_of_pos hc])
    have hsq_lt : sigma φ₀ ((s : ℝ) * h - v) ^ 2 < sigma φ₀ ((s : ℝ) * h + v) ^ 2 :=
      sq_lt_sq' (by linarith [sigma_nonneg φ₀ ((s : ℝ) * h - v),
        sigma_nonneg φ₀ ((s : ℝ) * h + v)]) hsig_lt
    have hdiff := blockShiftDist_step_diff φ₀ (N := N) hs1 v
    rw [show v + Real.pi / (N : ℝ) = w by dsimp only [v, h]; ring,
      show v - Real.pi / (N : ℝ) = w - 2 * h by dsimp only [v, h]; ring,
      show (s : ℝ) * Real.pi / (N : ℝ) = (s : ℝ) * h by dsimp only [h]; ring] at hdiff
    linarith
  have hind : ∀ n : ℕ, ∀ w : ℝ, 0 < w → w ≤ Real.pi → w ≤ (2 * (n : ℝ) + 1) * h →
      blockShiftDist φ₀ N s 0 < blockShiftDist φ₀ N s w := fun n ↦ by
    induction n with
    | zero =>
        intro w hw0 _ hle
        exact smallCircle_blockShift_strictMonoOn h0 hπ hs1 hsN.le
          ⟨le_rfl, hh_pos.le⟩ ⟨hw0.le, by simpa using hle⟩ hw0
    | succ n ih =>
        intro w hw0 hwπ hle
        by_cases hws : w ≤ h
        · exact smallCircle_blockShift_strictMonoOn h0 hπ hs1 hsN.le
            ⟨le_rfl, hh_pos.le⟩ ⟨hw0.le, hws⟩ hw0
        · push Not at hws
          have hlt_step : blockShiftDist φ₀ N s |w - 2 * h| < blockShiftDist φ₀ N s w := by
            rw [blockShiftDist_abs]; exact hstep w hws hwπ
          by_cases hw1s : |w - 2 * h| ≤ h
          · rcases eq_or_lt_of_le (abs_nonneg (w - 2 * h)) with heq | hpos
            · rwa [← heq] at hlt_step
            · exact lt_trans (smallCircle_blockShift_strictMonoOn h0 hπ hs1 hsN.le
                ⟨le_rfl, hh_pos.le⟩ ⟨hpos.le, hw1s⟩ hpos) hlt_step
          · push Not at hw1s
            have hnonneg : 0 ≤ w - 2 * h := by
              by_contra hneg; push Not at hneg; rw [abs_of_neg hneg] at hw1s; linarith
            rw [abs_of_nonneg hnonneg] at hw1s hlt_step
            exact lt_trans (ih _ (lt_trans hh_pos hw1s) (by linarith)
              (by push_cast at hle; linarith)) hlt_step
  exact hind N u hu0 huπ (by
    have : Real.pi ≤ (2 * (N : ℝ) + 1) * h := by
      dsimp only [h]; field_simp [hNpos.ne']; nlinarith [Real.pi_pos]
    linarith)

private lemma blockShiftDist_full_add_int_mul_step (φ₀ : ℝ) {N : ℕ} (hN : 1 ≤ N) (u : ℝ) (k : ℤ) :
    blockShiftDist φ₀ N N (u + (k : ℝ) * (2 * Real.pi / (N : ℝ))) = blockShiftDist φ₀ N N u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  have hstep1 : ∀ w : ℝ, blockShiftDist φ₀ N N (w + Δ) = blockShiftDist φ₀ N N w := fun w ↦ by
    have hdiff := blockShiftDist_step_diff φ₀ (N := N) hN (w + Real.pi / (N : ℝ))
    rw [show w + Real.pi / (N : ℝ) + Real.pi / (N : ℝ) = w + Δ by dsimp only [Δ]; ring,
      show w + Real.pi / (N : ℝ) - Real.pi / (N : ℝ) = w by ring,
      show (N : ℝ) * Real.pi / (N : ℝ) = Real.pi by field_simp [hNpos.ne']] at hdiff
    have hsig : sigma φ₀ (Real.pi + (w + Real.pi / (N : ℝ))) =
        sigma φ₀ (Real.pi - (w + Real.pi / (N : ℝ))) := by
      nth_rw 2 [← sigma_neg_right]
      rw [show -(Real.pi - (w + Real.pi / (N : ℝ))) =
        (Real.pi + (w + Real.pi / (N : ℝ))) + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        sigma_add_int_mul_two_pi]
    rw [hsig, sub_self] at hdiff; exact sub_eq_zero.mp hdiff
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [show u + (((n : ℤ) + 1 : ℤ) : ℝ) * Δ = (u + ((n : ℤ) : ℝ) * Δ) + Δ by push_cast; ring,
        hstep1, ih]
  | pred n ih =>
      have hsub := (hstep1 ((u + ((-n : ℤ) : ℝ) * Δ) - Δ)).symm
      rw [sub_add_cancel] at hsub
      rw [show u + (((-n : ℤ) - 1 : ℤ) : ℝ) * Δ = (u + ((-n : ℤ) : ℝ) * Δ) - Δ by push_cast; ring,
        hsub, ih]

private lemma exists_int_sub_abs_le {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∃ k : ℤ, |u - (k : ℝ) * T| ≤ T / 2 := by
  set k : ℤ := ⌊u / T + 1 / 2⌋
  have h1 : (k : ℝ) ≤ u / T + 1 / 2 := Int.floor_le _
  have h2 : u / T + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : (u / T - (k : ℝ)) * T = u - (k : ℝ) * T := by field_simp [hT.ne']
  exact ⟨k, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Global midpoint optimality on a small circle: for all `φ₀ ∈ [0, π / 2)`, `1 ≤ s ≤ N`, and any
codepoint longitude `θ ∈ ℝ`, the squared geodesic distortion of a contiguous `s`-point block is
minimized at the block midpoint. -/
theorem smallCircle_midpoint_le {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) (θ₀ θ : ℝ) :
    smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s ≤
      ∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ) ^ 2 := by
  rw [sum_eq_blockShiftDist, ← blockShiftDist_zero φ₀ N s]
  set u : ℝ := θ - (θ₀ + ((s : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_trans hs1 hsN)
  rcases eq_or_lt_of_le hsN with rfl | hs_lt
  · let Δ : ℝ := 2 * Real.pi / (s : ℝ)
    obtain ⟨k, hk⟩ := exists_int_sub_abs_le (by positivity : 0 < Δ) u
    have hk' : |u - (k : ℝ) * Δ| ≤ Real.pi / (s : ℝ) := by
      linarith [show Δ / 2 = Real.pi / (s : ℝ) by dsimp only [Δ]; ring]
    rw [show u = (u - (k : ℝ) * Δ) + (k : ℝ) * Δ by ring,
      blockShiftDist_full_add_int_mul_step φ₀ hs1 _ k]
    nth_rw 2 [← blockShiftDist_abs]
    rcases eq_or_lt_of_le (abs_nonneg (u - (k : ℝ) * Δ)) with heq | hpos
    · rw [← heq]
    · exact (smallCircle_blockShift_strictMonoOn h0 hπ hs1 le_rfl
        ⟨le_rfl, (div_pos Real.pi_pos hNpos).le⟩ ⟨hpos.le, hk'⟩ hpos).le
  · obtain ⟨k, hk⟩ := exists_int_sub_abs_le (by positivity : (0 : ℝ) < 2 * Real.pi) u
    rw [show u = (u - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) by ring,
      blockShiftDist_add_int_mul_two_pi]
    nth_rw 2 [← blockShiftDist_abs]
    rcases eq_or_lt_of_le (abs_nonneg (u - (k : ℝ) * (2 * Real.pi))) with heq | hpos
    · rw [← heq]
    · exact (blockShiftDist_gt_zero_of_pos_le_pi h0 hπ hs1 hs_lt hpos (by linarith)).le

/-- Exact uniqueness of the optimal codepoint longitude modulo `2π` for every proper contiguous
block `1 ≤ s < N` on a small circle at latitude `φ₀ ∈ [0, π / 2)`. -/
theorem smallCircle_midpoint_eq_iff {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N) (θ₀ θ : ℝ) :
    (∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ) ^ 2 =
        smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s) ↔
      ∃ k : ℤ, θ - (θ₀ + ((s : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ))) = k * (2 * Real.pi) := by
  rw [sum_eq_blockShiftDist, ← blockShiftDist_zero φ₀ N s]
  set u : ℝ := θ - (θ₀ + ((s : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)))
  refine ⟨fun heq ↦ ?_, fun ⟨k, hk⟩ ↦ by
    rw [hk, show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      blockShiftDist_add_int_mul_two_pi]⟩
  obtain ⟨k, hk⟩ := exists_int_sub_abs_le (by positivity : (0 : ℝ) < 2 * Real.pi) u
  rw [show u = (u - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) by ring,
    blockShiftDist_add_int_mul_two_pi] at heq
  nth_rw 1 [← blockShiftDist_abs] at heq
  have hr0 : u - (k : ℝ) * (2 * Real.pi) = 0 := by
    by_contra hne
    exact (blockShiftDist_gt_zero_of_pos_le_pi h0 hπ hs1 hsN (abs_pos.mpr hne)
      (by linarith)).ne' heq
  exact ⟨k, by linarith⟩

/-- Exact characterization of optimal codepoint longitudes for a full regular `N`-gon (`s = N`)
on a small circle at latitude `φ₀ ∈ [0, π / 2)`: equality holds iff `θ` lies at one of the `N`
adjacent-point midpoints modulo `2π / N`. -/
theorem smallCircle_midpoint_eq_iff_full {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N : ℕ} (hN : 1 ≤ N) (θ₀ θ : ℝ) :
    (∑ j : Fin N, sigma φ₀ (θ₀ + (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ) ^ 2 =
        smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) N) ↔
      ∃ k : ℤ,
        θ - (θ₀ + ((N : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ))) =
          k * (2 * Real.pi / (N : ℝ)) := by
  rw [sum_eq_blockShiftDist, ← blockShiftDist_zero φ₀ N N]
  set u : ℝ := θ - (θ₀ + ((N : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)))
  let Δ : ℝ := 2 * Real.pi / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun heq ↦ ?_, fun ⟨k, hk⟩ ↦ by
    rw [hk, show (k : ℝ) * Δ = 0 + (k : ℝ) * Δ by ring,
      blockShiftDist_full_add_int_mul_step φ₀ hN 0 k]⟩
  obtain ⟨k, hk⟩ := exists_int_sub_abs_le (by positivity : 0 < Δ) u
  have hk' : |u - (k : ℝ) * Δ| ≤ Real.pi / (N : ℝ) := by
    linarith [show Δ / 2 = Real.pi / (N : ℝ) by dsimp only [Δ]; ring]
  rw [show u = (u - (k : ℝ) * Δ) + (k : ℝ) * Δ by ring,
    blockShiftDist_full_add_int_mul_step φ₀ hN _ k] at heq
  nth_rw 1 [← blockShiftDist_abs] at heq
  have hr0 : u - (k : ℝ) * Δ = 0 := by
    by_contra hne
    exact (smallCircle_blockShift_strictMonoOn h0 hπ hN le_rfl
      ⟨le_rfl, (div_pos Real.pi_pos hNpos).le⟩ ⟨(abs_pos.mpr hne).le, hk'⟩
      (abs_pos.mpr hne)).ne' heq
  exact ⟨k, by linarith⟩

/-- Strict discrete convexity of the small-circle block distortion
`s ↦ smallCircleBlockDist φ₀ (2π / N) s` for all `φ₀ ∈ [0, π / 2)` and `1 ≤ s < N`. -/
theorem smallCircleBlockDist_strict_discrete_convex {φ₀ : ℝ} (h0 : 0 ≤ φ₀)
    (hπ : φ₀ < Real.pi / 2) {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N) :
    2 * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s <
      smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (s + 1) +
        smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (s - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_succ : smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (s + 1) =
      blockShiftDist φ₀ N s (Real.pi / (N : ℝ)) +
        sigma φ₀ ((s : ℝ) * Real.pi / (N : ℝ)) ^ 2 := by
    rw [smallCircleBlockDist_def, Fin.sum_univ_castSucc, blockShiftDist]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        congr 2; simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    · congr 2; simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
  have hF_split : blockShiftDist φ₀ N s (Real.pi / (N : ℝ)) =
      sigma φ₀ ((s : ℝ) * Real.pi / (N : ℝ)) ^ 2 +
        smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (s - 1) := by
    cases s with
    | zero => omega
    | succ m =>
        rw [blockShiftDist, Fin.sum_univ_succ, smallCircleBlockDist_def]
        congr 1
        · rw [← sigma_neg_right]; congr 2
          simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by
            congr 2; simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have hlt : blockShiftDist φ₀ N s 0 < blockShiftDist φ₀ N s (Real.pi / (N : ℝ)) :=
    smallCircle_blockShift_strictMonoOn h0 hπ hs1 hsN.le
      ⟨le_rfl, (div_pos Real.pi_pos hNpos).le⟩ ⟨(div_pos Real.pi_pos hNpos).le, le_rfl⟩
      (div_pos Real.pi_pos hNpos)
  rw [blockShiftDist_zero] at hlt
  linarith [hS_succ, hF_split]

end

end

end Papers.arxiv_2605_00006
