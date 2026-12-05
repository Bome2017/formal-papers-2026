module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.MultiSiteExclusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# M-SSEP Half-Filling Taylor Expansion and Saddle-Point Quartic Analysis

Companion module to `Papers.arxiv_2607_14073.MultiSiteExclusion` establishing the exact
half-filling Taylor expansion of `chiMssepAnnealed (1 / 2) (1 / 2)`, the quenched half-filling
kernel `chiMssepQuenchedHalf`, existence of the exact annealed and quenched saddle-point curves
for `mssepCurrentTrial`, and the full $O(\lambda^4)$ saddle-point counterexample
`erratum_line325_saddle_scgf_counterexample` to `letter.tex` line 325 (`arXiv:2607.14073v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real Asymptotics
open scoped Interval

private lemma abs_half_sub_erfcHalf_le (x : ℝ) : |1 / 2 - erfcHalf x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [erfcHalf_lt_one x], by linarith [erfcHalf_pos x]⟩

private lemma ball_le_nhds {r : ℝ} (hr : 0 < r) : ∀ᶠ x in 𝓝 (0 : ℝ), |x| ≤ r :=
  Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hr) fun _ h ↦
    (by rwa [Real.dist_eq, sub_zero] at h : |_| < r).le

/-! ## Exact Half-Filling Taylor Expansion & Derivative Identifications -/

private lemma half_exp_ratio_eq (B : ℝ) :
    (1 + (1 / 2 : ℝ) * (Real.exp (-B) - 1)) / (1 + (1 / 2 : ℝ) * (Real.exp B - 1)) =
      Real.exp (-B) := by
  have h1 : 1 + (1 / 2 : ℝ) * (Real.exp (-B) - 1) = (Real.exp (-B) * (1 + Real.exp B)) / 2 := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
  rw [h1, show 1 + (1 / 2 : ℝ) * (Real.exp B - 1) = (1 + Real.exp B) / 2 by ring]
  field_simp [(by positivity : (0 : ℝ) < 1 + Real.exp B).ne']

/-- Exact simplification of `chiMssepAnnealed` at uniform half-filling $\bar{r}_- = \bar{r}_+ =
1/2$: the logarithmic prefactor collapses to $-\frac{1}{2}\xi B$. -/
theorem chiMssepAnnealed_half_eq (ξ B : ℝ) :
    chiMssepAnnealed (1 / 2) (1 / 2) ξ B =
      -(1 / 2) * ξ * B -
        ∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) B) ^ (k + 1) * mssepIn (k + 1) ξ / (k + 1 : ℝ) := by
  rw [chiMssepAnnealed_def, half_exp_ratio_eq, Real.log_exp]; ring

private lemma summable_of_abs_le_geom (f : ℕ → ℝ) {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ k, |f k| ≤ A * q ^ k) : Summable f :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left A)
    fun k ↦ by simpa [Real.norm_eq_abs] using hf k
private lemma tsum_abs_le_of_geom (f : ℕ → ℝ) {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ k, |f k| ≤ A * q ^ k) : |∑' k, f k| ≤ A / (1 - q) := by
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hs : Summable fun k ↦ ‖f k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hf k) hg
  calc |∑' k, f k| = ‖∑' k, f k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, A * q ^ k := hs.tsum_le_tsum (fun k ↦ by simpa using hf k) hg
    _ = A / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
private lemma tsum_sub_abs_le_of_geom (f g : ℕ → ℝ) {A B q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ k, |f k| ≤ A * q ^ k) (hg : ∀ k, |g k| ≤ A * q ^ k)
    (hd : ∀ k, |f k - g k| ≤ B * (1 / 2 : ℝ) ^ k) : |(∑' k, f k) - (∑' k, g k)| ≤ 2 * B := by
  rw [← (summable_of_abs_le_geom f hq0 hq1 hf).tsum_sub (summable_of_abs_le_geom g hq0 hq1 hg)]
  exact (tsum_abs_le_of_geom _ (by norm_num) (by norm_num) hd).trans_eq (by ring)
private lemma bound_of_deriv_le (f f' : ℝ → ℝ) {R : ℝ} (C C' : ℝ) (n : ℕ) (hR : 0 ≤ R)
    (hf0 : f 0 = 0) (hC : C / (n + 1 : ℝ) = C') (hd : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) R, 0 ≤ f' t ∧ f' t ≤ C * t ^ n) :
    ∀ t ∈ Icc (0 : ℝ) R, 0 ≤ f t ∧ f t ≤ C' * t ^ (n + 1) := by
  have hgd : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt (fun s ↦ C' * s ^ (n + 1) - f s)
      (C * t ^ n - f' t) t := fun t ht ↦ (((hasDerivAt_pow (n + 1) t).const_mul C').sub
    (hd t ht)).congr_deriv (by rw [← hC]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                               field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)])
  have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hb t (interior_subset ht)).1)
  have h2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
    (fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hgd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ sub_nonneg.mpr (hb t (interior_subset ht)).2)
  intro t ht; have a := h1 ⟨le_rfl, hR⟩ ht ht.1; have b := h2 ⟨le_rfl, hR⟩ ht ht.1
  simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, hf0, sub_zero] at a b
  exact ⟨a, sub_nonneg.mp b⟩
private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)] at h; linarith

/-- Quantitative quadratic and quartic Taylor bounds for $\omega_{1/2}(B) =
\frac{1}{4}(\mathrm{e}^B + \mathrm{e}^{-B} - 2)$ on $|B| \le 1/2$. -/
theorem mssepOmega_half_bounds {B : ℝ} (hB : |B| ≤ 1 / 2) :
    (0 ≤ mssepOmega (1 / 2) (1 / 2) B ∧ mssepOmega (1 / 2) (1 / 2) B ≤ 1 / 2 * B ^ 2) ∧
    |mssepOmega (1 / 2) (1 / 2) B - 1 / 4 * B ^ 2 - 1 / 48 * B ^ 4| ≤ 1 / 720 * B ^ 6 ∧
    |(1 / 4 : ℝ) * (Real.exp B - Real.exp (-B))| ≤ |B| ∧
    |(1 / 4 : ℝ) * (Real.exp B - Real.exp (-B)) - 1 / 2 * B| ≤ 1 / 6 * |B| ^ 3 := by
  wlog hB0 : 0 ≤ B generalizing B
  · have h := this (B := -B) (by simpa using hB) (by linarith)
    rw [abs_neg, neg_sq, show (-B) ^ 4 = B ^ 4 by ring, show (-B) ^ 6 = B ^ 6 by ring,
      show mssepOmega (1 / 2) (1 / 2) (-B) = mssepOmega (1 / 2) (1 / 2) B by
        rw [mssepOmega_uniform, mssepOmega_uniform, neg_neg]; ring,
      show (1 / 4 : ℝ) * (Real.exp (-B) - Real.exp (- -B)) =
        -((1 / 4 : ℝ) * (Real.exp B - Real.exp (-B))) by rw [neg_neg]; ring,
      show -((1 / 4 : ℝ) * (Real.exp B - Real.exp (-B))) - 1 / 2 * -B =
        -((1 / 4 : ℝ) * (Real.exp B - Real.exp (-B)) - 1 / 2 * B) by ring, abs_neg, abs_neg] at h
    exact h
  let ds := fun x ↦ Real.exp x - Real.exp (-x); let da := fun x ↦ Real.exp x + Real.exp (-x)
  have hds : ∀ s, HasDerivAt ds (da s) s := fun s ↦ ((Real.hasDerivAt_exp s).sub
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).congr_deriv (by dsimp [da]; ring)
  have hda : ∀ s, HasDerivAt da (ds s) s := fun s ↦ ((Real.hasDerivAt_exp s).add
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).congr_deriv (by dsimp [ds]; ring)
  have h1 := bound_of_deriv_le (R := 1 / 2) ds da 4 4 0 (by norm_num) (by simp [ds]) (by norm_num)
    (fun s _ ↦ hds s) fun s hs ↦ ⟨by dsimp [da]; positivity, by
      have := (Real.exp_le_exp.mpr hs.2).trans exp_half_le_two
      have := Real.exp_le_one_iff.mpr (by linarith [hs.1] : -s ≤ 0)
      dsimp [da]; simp only [pow_zero, mul_one]; linarith⟩
  have h2 := bound_of_deriv_le (R := 1 / 2) (fun s ↦ da s - 2) _ 4 2 1 (by norm_num)
    (by simp [da]; norm_num) (by norm_num) (fun s _ ↦ (hda s).sub_const 2) h1
  have h3 := bound_of_deriv_le (R := 1 / 2) (fun s ↦ ds s - 2 * s) _ 2 (2 / 3) 2 (by norm_num)
    (by simp [ds]) (by norm_num)
    (fun s _ ↦ ((hds s).sub ((hasDerivAt_id s).const_mul 2)).congr_deriv (by ring)) h2
  have h4 := bound_of_deriv_le (R := 1 / 2) (fun s ↦ da s - 2 - s ^ 2) _ (2 / 3) (1 / 6) 3
    (by norm_num) (by simp [da]; norm_num) (by norm_num)
    (fun s _ ↦ (((hda s).sub_const 2).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)) h3
  have h5 := bound_of_deriv_le (R := 1 / 2) (fun s ↦ ds s - 2 * s - s ^ 3 / 3) _ (1 / 6) (1 / 30) 4
    (by norm_num) (by simp [ds]) (by norm_num) (fun s _ ↦ ((((hds s).sub
      ((hasDerivAt_id s).const_mul 2)).sub ((hasDerivAt_pow 3 s).div_const 3))).congr_deriv
      (by ring)) h4
  have h6 := bound_of_deriv_le (R := 1 / 2) (fun s ↦ da s - 2 - s ^ 2 - s ^ 4 / 12) _ (1 / 30)
    (1 / 180) 5 (by norm_num) (by simp [da]; norm_num) (by norm_num)
      (fun s _ ↦ (((((hda s).sub_const
      2).sub (hasDerivAt_pow 2 s)).sub ((hasDerivAt_pow 4 s).div_const 12))).congr_deriv
      (by ring)) h5
  rw [abs_of_nonneg hB0] at hB ⊢; have hm : B ∈ Icc (0 : ℝ) (1 / 2) := ⟨hB0, hB⟩
  have hb1 := h1 B hm; have hb2 := h2 B hm; have hb3 := h3 B hm; have hb6 := h6 B hm
  dsimp [ds, da] at hb1 hb2 hb3 hb6; simp only [pow_one] at hb1 hb2 hb3 hb6
  rw [mssepOmega_uniform]
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma mssepOmega_half_le_one_eighth {B : ℝ} (hB : |B| ≤ 1 / 2) :
    |mssepOmega (1 / 2) (1 / 2) B| ≤ 1 / 2 * B ^ 2 ∧ |mssepOmega (1 / 2) (1 / 2) B| ≤ 1 / 8 := by
  have h := (mssepOmega_half_bounds hB).1
  rw [abs_of_nonneg h.1]; exact ⟨h.2, by nlinarith [sq_abs B, abs_nonneg B]⟩

/-- Exact value $I_n(0) = \frac{1}{\sqrt{n\pi}}$ for all $n \ge 1$. -/
theorem mssepIn_zero {n : ℕ} (hn : 0 < n) : mssepIn n 0 = 1 / √(n * π) := by
  rw [mssepIn_eq hn, abs_zero, zero_div, zero_add, mul_zero, erfcHalfTail_zero,
    Real.sqrt_mul (Nat.cast_nonneg n), div_div, mul_comm]
theorem mssepIn_one_zero : mssepIn 1 0 = 1 / √π := by simpa using mssepIn_zero (n := 1) one_pos
theorem mssepIn_two_zero : mssepIn 2 0 = 1 / √(2 * π) := by
  simpa using mssepIn_zero (n := 2) (by norm_num)
theorem hasDerivAt_mssepIn_zero {n : ℕ} (hn : 0 < n) : HasDerivAt (mssepIn n) 0 0 := by
  simpa using hasDerivAt_mssepIn hn 0

/-- Exact second derivative $I_n''(\xi) = \frac{\sqrt{n}}{2\sqrt{\pi}}
\mathrm{e}^{-n\xi^2 / 4}$ for all $n \ge 1$. -/
theorem hasDerivAt_deriv_mssepIn {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    HasDerivAt (deriv (mssepIn n)) (√n / (2 * √π) * Real.exp (-(n : ℝ) * ξ ^ 2 / 4)) ξ := by
  rw [show deriv (mssepIn n) = fun x ↦ 1 / 2 - erfcHalf (√n * x) from
    funext fun x ↦ (hasDerivAt_mssepIn hn x).deriv]
  refine (((hasDerivAt_erfcHalf (√n * ξ)).comp ξ
    ((hasDerivAt_id ξ).const_mul (√n))).const_sub (1 / 2 : ℝ)).congr_deriv ?_
  rw [show -(√n * ξ) ^ 2 / 4 = -(n : ℝ) * ξ ^ 2 / 4 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring]; ring
theorem hasDerivAt_deriv_mssepIn_one_zero :
    HasDerivAt (deriv (mssepIn 1)) (1 / (2 * √π)) 0 := by
  simpa using hasDerivAt_deriv_mssepIn (n := 1) one_pos 0

/-- Global quadratic Taylor bound for $I_n(\xi)$ around $\xi = 0$. -/
theorem mssepIn_quad_bound {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    |mssepIn n ξ - (1 / √(n * π) + √n / (4 * √π) * ξ ^ 2)| ≤ √n * n / (96 * √π) * ξ ^ 4 ∧
    0 ≤ mssepIn n ξ - 1 / √(n * π) ∧ mssepIn n ξ - 1 / √(n * π) ≤ √n / (4 * √π) * ξ ^ 2 := by
  have hd_e : ∀ t : ℝ, HasDerivAt (fun x ↦ 1 / 2 - erfcHalf (√n * x))
      (√n / (2 * √π) * Real.exp (-(n : ℝ) * t ^ 2 / 4)) t := fun t ↦
    (hasDerivAt_deriv_mssepIn hn t).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (hasDerivAt_mssepIn hn x).deriv.symm)
  have h1 := bound_of_deriv_le (R := |ξ|) (fun x ↦ √n / (2 * √π) * x - (1 / 2 - erfcHalf (√n * x)))
    (fun t ↦ √n / (2 * √π) * (1 - Real.exp (-(n : ℝ) * t ^ 2 / 4)))
    (√n * n / (8 * √π)) (√n * n / (24 * √π)) 2 (abs_nonneg ξ) (by simp) (by push_cast; ring)
    (fun t _ ↦ (((hasDerivAt_id t).const_mul _).sub (hd_e t)).congr_deriv (by ring)) fun t _ ↦ by
      have he1 := Real.exp_le_one_iff.mpr (show -(n : ℝ) * t ^ 2 / 4 ≤ 0 by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg t])
      have he2 := Real.add_one_le_exp (-(n : ℝ) * t ^ 2 / 4)
      exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr he1), by
        linarith [mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(n : ℝ) * t ^ 2 / 4) ≤
          (n : ℝ) * t ^ 2 / 4 by linarith) (by positivity : (0 : ℝ) ≤ √n / (2 * √π)),
          show √n / (2 * √π) * ((n : ℝ) * t ^ 2 / 4) = √n * n / (8 * √π) * t ^ 2 by ring]⟩
  have h2 := bound_of_deriv_le (R := |ξ|)
    (fun x ↦ √n / (4 * √π) * x ^ 2 - (mssepIn n x - 1 / √(n * π))) _
    (√n * n / (24 * √π)) (√n * n / (96 * √π)) 3 (abs_nonneg ξ) (by simp [mssepIn_zero hn])
    (by push_cast; ring) (fun t _ ↦ (((hasDerivAt_pow 2 t).const_mul _).sub
      ((hasDerivAt_mssepIn hn t).sub_const _)).congr_deriv (by ring))
    h1 |ξ| ⟨abs_nonneg ξ, le_rfl⟩
  have hge : mssepIn n 0 ≤ mssepIn n |ξ| := (monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 |ξ|) (fun t _ ↦ (hasDerivAt_mssepIn hn t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_mssepIn hn t).hasDerivWithinAt) (fun t ht ↦ by
      linarith [erfcHalf_zero, strictAnti_erfcHalf.antitone
        (mul_nonneg (by positivity : (0 : ℝ) ≤ √n) (interior_subset ht).1)]))
    ⟨le_rfl, abs_nonneg ξ⟩ ⟨abs_nonneg ξ, le_rfl⟩ (abs_nonneg ξ)
  have hev : mssepIn n |ξ| = mssepIn n ξ := by
    rcases le_total 0 ξ with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, mssepIn_neg hn] ]
  rw [mssepIn_zero hn, hev] at hge
  rw [sq_abs, show |ξ| ^ 4 = ξ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs,
    ← pow_mul], hev] at h2
  exact ⟨abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩,
    sub_nonneg.mpr hge, by linarith [h2.1]⟩

/-- Geometric tail bound for the $k \ge 2$ ($n \ge 3$) terms of `chiMssepAnnealed (1/2) (1/2)`. -/
theorem chiMssepAnnealed_half_tail_bound {ξ B : ℝ} (hω : |mssepOmega (1 / 2) (1 / 2) B| ≤ 1 / 2) :
    |∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) B) ^ (k + 3) * mssepIn (k + 3) ξ / (k + 3 : ℝ)| ≤
      (|ξ| + 2 / √π) * |mssepOmega (1 / 2) (1 / 2) B| ^ 3 := by
  let ω := mssepOmega (1 / 2) (1 / 2) B; let C := |ξ| / 2 + 1 / √π
  refine (tsum_abs_le_of_geom _ (A := C * |ω| ^ 3) (q := 1 / 2) (by norm_num) (by norm_num)
    fun k ↦ ?_).trans_eq (by dsimp [C]; ring)
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (mssepIn_pos (by omega) ξ),
    abs_of_pos (by positivity : (0 : ℝ) < k + 3)]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mssepIn_le (by omega) ξ)
    (pow_nonneg (abs_nonneg _) _)) zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
    (by rw [div_one, pow_add]; exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hω k) (by positivity)).trans_eq' (by ring))

private lemma mssepG_sub_first_le {ξ b : ℝ} (hb : |b| ≤ 1 / 2) :
    |(∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) b) ^ k * mssepIn (k + 1) ξ) - mssepIn 1 ξ| ≤
      2 * (|ξ| / 2 + 1 / √π) * |mssepOmega (1 / 2) (1 / 2) b| := by
  let ω := mssepOmega (1 / 2) (1 / 2) b; let C := |ξ| / 2 + 1 / √π
  have hω := mssepOmega_half_le_one_eighth hb
  have hsum := summable_of_abs_le_geom (fun k ↦ (-ω) ^ k * mssepIn (k + 1) ξ) (A := C) (q := 1 / 8)
    (by norm_num) (by norm_num) fun k ↦ by
      rw [abs_mul, abs_pow, abs_neg, abs_of_pos (mssepIn_pos (Nat.succ_pos k) ξ)]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hω.2 k) (mssepIn_le (Nat.succ_pos k) ξ)
        (mssepIn_pos (Nat.succ_pos k) ξ).le (by positivity)).trans_eq (mul_comm _ _)
  rw [hsum.tsum_eq_zero_add]; simp only [pow_zero, one_mul, zero_add, add_sub_cancel_left]
  refine (tsum_abs_le_of_geom _ (A := C * |ω|) (q := 1 / 2) (by norm_num) (by norm_num)
    fun k ↦ ?_).trans_eq (by dsimp [C, ω]; ring)
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (mssepIn_pos (by omega) ξ), pow_succ]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (hω.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)) k) (abs_nonneg _))
    (mssepIn_le (by omega) ξ) (mssepIn_pos (by omega) ξ).le (by positivity)).trans_eq (by ring)
private lemma hasDerivAt_chiMssepAnnealed_half_B {ξ b : ℝ} (hb : |b| ≤ 1 / 2) :
    HasDerivAt (fun t ↦ chiMssepAnnealed (1 / 2) (1 / 2) ξ t)
      (-(1 / 2) * ξ + (1 / 4) * (Real.exp b - Real.exp (-b)) *
        ∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) b) ^ k * mssepIn (k + 1) ξ) b := by
  refine (hasDerivAt_chiMssepAnnealed_B (by linarith [Real.exp_pos b])
    (by linarith [Real.exp_pos (-b)])
    (by linarith [(mssepOmega_half_le_one_eighth hb).2])).congr_deriv ?_
  have he : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlog : -(1 / 2 : ℝ) * Real.exp (-b) / (1 + (1 / 2 : ℝ) * (Real.exp (-b) - 1)) -
      (1 / 2 : ℝ) * Real.exp b / (1 + (1 / 2 : ℝ) * (Real.exp b - 1)) = -1 := by
    rw [show 1 + (1 / 2 : ℝ) * (Real.exp b - 1) = (1 + Real.exp b) / 2 by ring,
      show 1 + (1 / 2 : ℝ) * (Real.exp (-b) - 1) = (1 + Real.exp (-b)) / 2 by ring]
    field_simp [(by positivity : (1 + Real.exp b) ≠ 0),
      (by positivity : (1 + Real.exp (-b)) ≠ 0)]; linarith
  rw [hlog]; ring
private lemma isBigO_of_abs_le_ev {f g : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), |f x| ≤ C * |g x|) : f =O[𝓝 0] g :=
  isBigO_iff.mpr ⟨C, by simpa only [Real.norm_eq_abs] using h⟩
private lemma isLittleO_pow_of_isBigO_pow_add {f : ℝ → ℝ} {m k : ℕ} (hk : 0 < k)
    (h : f =O[𝓝 (0 : ℝ)] fun lam ↦ lam ^ (m + k)) : f =o[𝓝 0] fun lam ↦ lam ^ m :=
  h.trans_isLittleO (isLittleO_iff.mpr fun c hc ↦
    (ball_le_nhds (lt_min one_pos hc)).mono fun lam hb ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_add, mul_comm c]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (abs_nonneg _)
        (hb.trans (min_le_left _ _)) hk).trans (by simpa using hb.trans (min_le_right _ _)))
        (by positivity))

/-- Exact second $B$-derivative of `chiMssepAnnealed (1/2) (1/2)` at $B = 0$:
$\partial_B^2 \chi_{\mathcal{A}}(1/2, 1/2; \xi, 0) = \frac{1}{2} I_1(\xi)$. -/
theorem hasDerivAt_deriv_chiMssepAnnealed_half_B_zero (ξ : ℝ) :
    HasDerivAt (fun b ↦ deriv (fun t ↦ chiMssepAnnealed (1 / 2) (1 / 2) ξ t) b)
      ((1 / 2) * mssepIn 1 ξ) 0 := by
  let g := fun b ↦ ∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) b) ^ k * mssepIn (k + 1) ξ
  have hg_tend : Tendsto g (𝓝 0) (𝓝 (mssepIn 1 ξ)) := tendsto_sub_nhds_zero_iff.mp <|
    (isBigO_of_abs_le_ev (C := |ξ| / 2 + 1 / √π)
      ((ball_le_nhds (r := 1 / 2) (by norm_num)).mono fun b hb ↦ by
        rw [abs_of_nonneg (sq_nonneg b)]
        exact ((mssepG_sub_first_le hb).trans (mul_le_mul_of_nonneg_left
          (mssepOmega_half_le_one_eighth hb).1 (by positivity))).trans_eq (by ring)) :
      (fun b ↦ g b - mssepIn 1 ξ) =O[𝓝 0] fun b ↦ b ^ 2).trans_tendsto
      (by simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto)
  have hd : HasDerivAt (fun b : ℝ ↦ (1 / 4 : ℝ) * (Real.exp b - Real.exp (-b))) (1 / 2) 0 := by
    simpa using ((((Real.hasDerivAt_exp 0).sub ((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0
      (hasDerivAt_neg 0))).const_mul (1 / 4 : ℝ)).congr_deriv (by norm_num))
  have hprod : HasDerivAt (fun b ↦ (1 / 4) * (Real.exp b - Real.exp (-b)) * g b)
      ((1 / 2) * mssepIn 1 ξ) 0 := hasDerivAt_iff_tendsto_slope_zero.mpr <|
    ((by simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd :
        Tendsto (fun t : ℝ ↦ ((1 / 4 : ℝ) * (Real.exp t - Real.exp (-t))) / t)
          (𝓝[≠] 0) (𝓝 (1 / 2))).mul (hg_tend.mono_left nhdsWithin_le_nhds)).congr'
      (Eventually.of_forall fun t ↦ by simp [div_eq_inv_mul, mul_assoc, mul_comm])
  exact (hprod.const_add (-(1 / 2) * ξ)).congr_of_eventuallyEq
    ((ball_le_nhds (r := 1 / 2) (by norm_num)).mono fun b hb ↦
      (hasDerivAt_chiMssepAnnealed_half_B hb).deriv)

/-- Exact Taylor identification $a_2^{\mathcal{A}} = \frac{1}{4\sqrt{\pi}}$. -/
theorem chiMssepAnnealed_half_a2_eq :
    (1 / 2) * deriv (fun b ↦ deriv (fun t ↦ chiMssepAnnealed (1 / 2) (1 / 2) 0 t) b) 0 =
      1 / (4 * √π) := by
  rw [(hasDerivAt_deriv_chiMssepAnnealed_half_B_zero 0).deriv, mssepIn_one_zero]; ring

/-- Exact mixed Taylor identification $a_{22}^{\mathcal{A}} = \frac{1}{16\sqrt{\pi}}$. -/
theorem chiMssepAnnealed_half_a22_eq :
    (1 / 2) * deriv (fun x ↦ deriv (fun y ↦
      (1 / 2) * deriv (fun b ↦ deriv (fun t ↦ chiMssepAnnealed (1 / 2) (1 / 2) y t) b) 0) x) 0 =
      1 / (16 * √π) := by
  have h1 : (fun y ↦ (1 / 2) * deriv (fun b ↦ deriv (fun t ↦
      chiMssepAnnealed (1 / 2) (1 / 2) y t) b) 0) = fun y ↦ (1 / 4) * mssepIn 1 y :=
    funext fun y ↦ by rw [(hasDerivAt_deriv_chiMssepAnnealed_half_B_zero y).deriv]; ring
  have h2 : deriv (fun y ↦ (1 / 4 : ℝ) * mssepIn 1 y) = fun y ↦ (1 / 4) * deriv (mssepIn 1) y :=
    funext fun y ↦ ((hasDerivAt_mssepIn one_pos y).const_mul (1 / 4 : ℝ)).deriv.trans
      (by rw [(hasDerivAt_mssepIn one_pos y).deriv])
  rw [h1, h2, (hasDerivAt_deriv_mssepIn_one_zero.const_mul (1 / 4 : ℝ)).deriv]; ring

/-- Exact 4th-order asymptotic expansion of `chiMssepAnnealed (1/2) (1/2)` along any curves
$\xi(\lambda) = O(\lambda)$ and $\beta(\lambda) = O(\lambda)$ near $\lambda = 0$. -/
theorem chiMssepAnnealed_half_quartic_expansion {ξ β : ℝ → ℝ}
    (hξ : ξ =O[𝓝 0] id) (hβ : β =O[𝓝 0] id) :
    (fun lam ↦ chiMssepAnnealed (1 / 2) (1 / 2) (ξ lam) (β lam) -
      (-(1 / 2) * ξ lam * β lam + (1 / (4 * √π)) * (β lam) ^ 2 +
        (1 / (16 * √π)) * (ξ lam) ^ 2 * (β lam) ^ 2 +
        (1 / (48 * √π) - 1 / (32 * √(2 * π))) * (β lam) ^ 4)) =o[𝓝 0]
      fun lam ↦ lam ^ 4 := by
  let ω := fun lam ↦ mssepOmega (1 / 2) (1 / 2) (β lam)
  let tail := fun lam ↦ ∑' k : ℕ, (-ω lam) ^ (k + 3) * mssepIn (k + 3) (ξ lam) / (k + 3 : ℝ)
  have hβh := (hβ.trans_tendsto tendsto_id).eventually (ball_le_nhds (r := 1 / 2) (by norm_num))
  have hξ1 := (hξ.trans_tendsto tendsto_id).eventually (ball_le_nhds one_pos)
  have hpeel : (fun lam ↦ chiMssepAnnealed (1 / 2) (1 / 2) (ξ lam) (β lam) -
      (-(1 / 2) * ξ lam * β lam + (1 / (4 * √π)) * (β lam) ^ 2 +
        (1 / (16 * √π)) * (ξ lam) ^ 2 * (β lam) ^ 2 +
        (1 / (48 * √π) - 1 / (32 * √(2 * π))) * (β lam) ^ 4)) =ᶠ[𝓝 0]
      fun lam ↦ (ω lam - (1 / 4 * β lam ^ 2 + 1 / 48 * β lam ^ 4)) *
          (1 / √π + 1 / (4 * √π) * ξ lam ^ 2) +
        ω lam * (mssepIn 1 (ξ lam) - (1 / √π + 1 / (4 * √π) * ξ lam ^ 2)) +
        1 / (192 * √π) * (ξ lam ^ 2 * β lam ^ 4) -
        (1 / (2 * √(2 * π))) * ((ω lam - 1 / 4 * β lam ^ 2) * (ω lam + 1 / 4 * β lam ^ 2)) -
        (1 / 2) * (ω lam ^ 2 * (mssepIn 2 (ξ lam) - 1 / √(2 * π))) - tail lam :=
    hβh.mono fun lam hb ↦ by
      have hsum := summable_chiMssepAnnealed (rMinus := 1 / 2) (rPlus := 1 / 2) (ξ := ξ lam)
        (by linarith [(mssepOmega_half_le_one_eighth hb).2])
      have hrew : (∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) (β lam)) ^ (k + 1 + 1) *
          mssepIn (k + 1 + 1) (ξ lam) / ((k + 1 : ℕ) + 1 : ℝ)) =
          (-ω lam) ^ 2 * mssepIn 2 (ξ lam) / 2 + tail lam := by
        rw [((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]; dsimp [tail, ω]
        congr 1; · norm_num
        · congr 1; ext k; simp only [Nat.cast_add, Nat.cast_one]; ring_nf
      dsimp only; rw [chiMssepAnnealed_half_eq, hsum.tsum_eq_zero_add, hrew]
      simp only [zero_add, pow_one, Nat.cast_zero, div_one]; dsimp [ω]; ring
  have hβ2 : (fun lam ↦ β lam ^ 2) =O[𝓝 0] fun lam ↦ lam ^ 2 := by simpa using hβ.pow 2
  have hβ4 : (fun lam ↦ β lam ^ 4) =O[𝓝 0] fun lam ↦ lam ^ 4 := by simpa using hβ.pow 4
  have hβ6 : (fun lam ↦ β lam ^ 6) =O[𝓝 0] fun lam ↦ lam ^ 6 := by simpa using hβ.pow 6
  have hξ2 : (fun lam ↦ ξ lam ^ 2) =O[𝓝 0] fun lam ↦ lam ^ 2 := by simpa using hξ.pow 2
  have hωO : ω =O[𝓝 0] fun lam ↦ lam ^ 2 :=
    (isBigO_of_abs_le_ev (g := fun lam ↦ β lam ^ 2) (C := 1 / 2) (hβh.mono fun lam hb ↦ by
      rw [abs_of_nonneg (sq_nonneg (β lam))]; exact (mssepOmega_half_le_one_eighth hb).1)).trans hβ2
  have hδ1O : (fun lam ↦ ω lam - (1 / 4 * β lam ^ 2 + 1 / 48 * β lam ^ 4)) =O[𝓝 0]
      fun lam ↦ lam ^ 6 :=
    (isBigO_of_abs_le_ev (g := fun lam ↦ β lam ^ 6) (C := 1 / 720) (hβh.mono fun lam hb ↦ by
      rw [abs_of_nonneg (by positivity : 0 ≤ β lam ^ 6)]
      simpa [ω, sub_sub] using (mssepOmega_half_bounds hb).2.1)).trans hβ6
  have hωqO : (fun lam ↦ ω lam - 1 / 4 * β lam ^ 2) =O[𝓝 0] fun lam ↦ lam ^ 4 :=
    ((isLittleO_pow_of_isBigO_pow_add (m := 4) (k := 2) (by norm_num) hδ1O).isBigO.add
      (hβ4.const_mul_left (1 / 48))).congr_left fun _ ↦ by ring
  have hI1O : (fun lam ↦ mssepIn 1 (ξ lam) - (1 / √π + 1 / (4 * √π) * ξ lam ^ 2)) =O[𝓝 0]
      fun lam ↦ lam ^ 4 :=
    (isBigO_of_abs_le_ev (g := fun lam ↦ ξ lam ^ 4) (C := 1 / (96 * √π))
      (Eventually.of_forall fun lam ↦ by
        rw [abs_of_nonneg (by positivity : 0 ≤ ξ lam ^ 4)]
        simpa using (mssepIn_quad_bound (n := 1) one_pos (ξ lam)).1)).trans
      (by simpa using hξ.pow 4)
  have hI2O : (fun lam ↦ mssepIn 2 (ξ lam) - 1 / √(2 * π)) =O[𝓝 0] fun lam ↦ lam ^ 2 :=
    (isBigO_of_abs_le_ev (g := fun lam ↦ ξ lam ^ 2) (C := √2 / (4 * √π))
      (Eventually.of_forall fun lam ↦ by
        have h := (mssepIn_quad_bound (n := 2) (by norm_num) (ξ lam)).2
        rw [abs_of_nonneg (sq_nonneg (ξ lam)), abs_of_nonneg (by simpa using h.1)]
        simpa using h.2)).trans hξ2
  have htailO : tail =O[𝓝 0] fun lam ↦ lam ^ 6 :=
    (isBigO_of_abs_le_ev (g := fun lam ↦ β lam ^ 6) (C := (1 + 2 / √π) * (1 / 8)) (by
      filter_upwards [hβh, hξ1] with lam hb hx
      have hωe := mssepOmega_half_le_one_eighth hb
      rw [abs_of_nonneg (by positivity : 0 ≤ β lam ^ 6)]
      exact (chiMssepAnnealed_half_tail_bound (ξ := ξ lam) (B := β lam) (by linarith [hωe.2])).trans
        ((mul_le_mul (show |ξ lam| + 2 / √π ≤ 1 + 2 / √π by linarith)
          (pow_le_pow_left₀ (abs_nonneg _) hωe.1 3) (by positivity) (by positivity)).trans_eq
          (by ring)))).trans hβ6
  have hbd1 : (fun lam ↦ (1 / √π + 1 / (4 * √π) * ξ lam ^ 2)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    isBigO_of_abs_le_ev (C := 2 / √π) (hξ1.mono fun lam hx ↦ by
      have hsq : ξ lam ^ 2 ≤ 1 := by nlinarith [sq_abs (ξ lam), abs_nonneg (ξ lam)]
      rw [abs_one, mul_one, abs_of_nonneg (by positivity),
        show 1 / (4 * √π) = 1 / 4 * (1 / √π) by ring, show 2 / √π = 2 * (1 / √π) by ring]
      nlinarith [show 0 ≤ 1 / √π by positivity])
  refine isLittleO_pow_of_isBigO_pow_add (m := 4) (k := 2) (by norm_num)
    ((((((((hδ1O.mul hbd1).congr_right fun _ ↦ by ring).add
      ((hωO.mul hI1O).congr_right fun _ ↦ by ring)).add
      (((hξ2.mul hβ4).const_mul_left (1 / (192 * √π))).congr_right fun _ ↦ by ring)).sub
      (((hωqO.mul (hωO.add (hβ2.const_mul_left (1 / 4)))).const_mul_left
        (1 / (2 * √(2 * π)))).congr_right fun _ ↦ by ring)).sub
      ((((hωO.pow 2).congr_right (g₂ := fun lam ↦ lam ^ 4) fun _ ↦ by ring).mul hI2O
        |>.const_mul_left (1 / 2)).congr_right fun _ ↦ by ring)).sub htailO).congr'
      hpeel.symm EventuallyEq.rfl)

/-! ## Saddle-Point Quartic Expansion & Half-Filling Saddle Curves -/

/-- Quenched half-filling SSEP local-height SCGF
$\chi_{\mathcal{Q}}(\xi, B) = -\frac{1}{2}\xi B + \frac{1}{\sqrt{2}}
\chi_{\mathcal{A}}(1/2, 1/2; 0, B)$. -/
def chiMssepQuenchedHalf (ξ B : ℝ) : ℝ :=
  -(1 / 2) * ξ * B + (1 / √2) * chiMssepAnnealed (1 / 2) (1 / 2) 0 B
theorem chiMssepQuenchedHalf_def (ξ B : ℝ) : chiMssepQuenchedHalf ξ B =
    -(1 / 2) * ξ * B + (1 / √2) * chiMssepAnnealed (1 / 2) (1 / 2) 0 B := by
  rw [chiMssepQuenchedHalf]

theorem chiMssepQuenchedHalf_quartic_expansion {ξ β : ℝ → ℝ} (hβ : β =O[𝓝 0] id) :
    (fun lam ↦ chiMssepQuenchedHalf (ξ lam) (β lam) -
      (-(1 / 2) * ξ lam * β lam + (1 / (4 * √(2 * π))) * (β lam) ^ 2 +
        0 * (ξ lam) ^ 2 * (β lam) ^ 2 +
        ((1 / (48 * √π) - 1 / (32 * √(2 * π))) / √2) * (β lam) ^ 4)) =o[𝓝 0]
      fun lam ↦ lam ^ 4 :=
  ((chiMssepAnnealed_half_quartic_expansion (ξ := fun _ ↦ 0) (isBigO_zero _ _) hβ).const_mul_left
    (1 / √2)).congr_left fun lam ↦ by
      rw [chiMssepQuenchedHalf_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- General saddle-point quartic theorem: along any near-saddle curves
$\xi(\lambda) = \frac{8 M a_2}{(M + 2)^2}\lambda + o(\lambda^2)$ and
$B(\lambda) = \frac{1}{M + 2}\lambda + o(\lambda^2)$, the quartic coefficient of
`mssepCurrentTrial χ M lam` is `mssepHalfCurrentQuarticCoeff M a₂ a₂₂ a₄`. -/
theorem mssepCurrentTrial_saddle_quartic {χ : ℝ → ℝ → ℝ} {M a₂ a₂₂ a₄ : ℝ}
    (hM2 : M + 2 ≠ 0) {ξ B : ℝ → ℝ}
    (hξ : (fun lam ↦ ξ lam - (8 * M * a₂ / (M + 2) ^ 2) * lam) =o[𝓝 0] fun lam ↦ lam ^ 2)
    (hB : (fun lam ↦ B lam - (1 / (M + 2)) * lam) =o[𝓝 0] fun lam ↦ lam ^ 2)
    (hχ : (fun lam ↦ χ (ξ lam) (lam - M * B lam) -
        (-(1 / 2) * ξ lam * (lam - M * B lam) + a₂ * (lam - M * B lam) ^ 2 +
          a₂₂ * (ξ lam) ^ 2 * (lam - M * B lam) ^ 2 + a₄ * (lam - M * B lam) ^ 4)) =o[𝓝 0]
        fun lam ↦ lam ^ 4) :
    (fun lam ↦ mssepCurrentTrial χ M lam (ξ lam) (B lam) -
      ((4 * a₂ / (M + 2) ^ 2) * lam ^ 2 +
        mssepHalfCurrentQuarticCoeff M a₂ a₂₂ a₄ * lam ^ 4)) =o[𝓝 0]
      fun lam ↦ lam ^ 4 := by
  let ξ₀ := fun lam ↦ (8 * M * a₂ / (M + 2) ^ 2) * lam
  let β₀ := fun lam ↦ (2 / (M + 2)) * lam; let β := fun lam ↦ lam - M * B lam
  have h21 : (fun lam : ℝ ↦ lam ^ 2) =O[𝓝 0] id :=
    (isLittleO_pow_of_isBigO_pow_add (m := 1) (k := 1) one_pos
      (isBigO_refl _ _)).isBigO.congr_right fun _ ↦ by simp [id]
  have h32 : (fun lam : ℝ ↦ lam ^ 3) =O[𝓝 0] fun lam ↦ lam ^ 2 :=
    (isLittleO_pow_of_isBigO_pow_add (m := 2) (k := 1) one_pos (isBigO_refl _ _)).isBigO
  have hξ₀O : ξ₀ =O[𝓝 0] id := (isBigO_refl id (𝓝 0)).const_mul_left _
  have hβ₀O : β₀ =O[𝓝 0] id := (isBigO_refl id (𝓝 0)).const_mul_left _
  have hξO : ξ =O[𝓝 0] id := by simpa [ξ₀] using (hξ.isBigO.trans h21).add hξ₀O
  have hδβ : (fun lam ↦ β lam - β₀ lam) =o[𝓝 0] fun lam ↦ lam ^ 2 :=
    (hB.const_mul_left (-M)).congr_left fun lam ↦ by dsimp [β, β₀]; field_simp [hM2]; ring
  have hβO : β =O[𝓝 0] id := by simpa [β₀] using (hδβ.isBigO.trans h21).add hβ₀O
  refine ((((hχ.add (((hξ.mul hB).const_mul_left ((M + 2) / 2)).congr_right fun _ ↦ by ring)).add
    (((hB.mul hB).const_mul_left (a₂ * M ^ 2)).congr_right fun _ ↦ by ring)).add
    ((((hξ.mul_isBigO ((((hξO.add hξ₀O).mul (hβO.pow 2)).congr_right (g₂ := fun lam ↦ lam ^ 3)
      fun _ ↦ by dsimp [id]; ring).trans h32)).const_mul_left a₂₂).congr_right fun _ ↦ by ring).add
    (((hδβ.mul_isBigO ((((hξ₀O.pow 2).mul (hβO.add hβ₀O)).congr_right (g₂ := fun lam ↦ lam ^ 3)
      fun _ ↦ by dsimp [id]; ring).trans h32)).const_mul_left a₂₂).congr_right
      fun _ ↦ by ring))).add
    (((hδβ.mul_isBigO ((((hβO.add hβ₀O).mul ((hβO.pow 2).add (hβ₀O.pow 2))).congr_right
      (g₂ := fun lam ↦ lam ^ 3) fun _ ↦ by dsimp [id]; ring).trans h32)).const_mul_left
      a₄).congr_right fun _ ↦ by ring)).congr_left fun lam ↦ ?_
  rw [mssepCurrentTrial_def, mssepHalfCurrentQuarticCoeff_def]
  dsimp [ξ₀, β₀, β]; field_simp [hM2]; ring

private def mssepSxi (ξ β : ℝ) : ℝ :=
  -∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) β) ^ (k + 1) *
    (1 / 2 - erfcHalf (√(k + 1 : ℕ) * ξ)) / (k + 1 : ℝ)
private def mssepSbeta (ξ β : ℝ) : ℝ :=
  (1 / 4) * (Real.exp β - Real.exp (-β)) *
    ∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) β) ^ k * mssepIn (k + 1) ξ
private lemma hasDerivAt_chiMssepAnnealed_half_xi {ξ β : ℝ} (hβ : |β| ≤ 1 / 2) :
    HasDerivAt (fun x ↦ chiMssepAnnealed (1 / 2) (1 / 2) x β) (-(1 / 2) * β + mssepSxi ξ β) ξ :=
  (hasDerivAt_chiMssepAnnealed_xi (by linarith [(mssepOmega_half_le_one_eighth hβ).2])).congr_deriv
    (by rw [half_exp_ratio_eq, Real.log_exp, mssepSxi]; ring)
private lemma pow_sub_pow_abs_le {a b q : ℝ} (ha : |a| ≤ q) (hb : |b| ≤ q) :
    ∀ n : ℕ, |a ^ n - b ^ n| ≤ (n : ℝ) * q ^ (n - 1) * |a - b|
  | 0 => by simp
  | n + 1 => by
    have hq : 0 ≤ q := (abs_nonneg a).trans ha; have ih := pow_sub_pow_abs_le ha hb n
    rw [show a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b by ring]
    have h0 : |a ^ n * (a - b) + (a ^ n - b ^ n) * b| ≤
        q ^ n * |a - b| + (n : ℝ) * q ^ (n - 1) * |a - b| * q :=
      (by simpa [abs_mul, abs_pow] using abs_add_le (a ^ n * (a - b)) ((a ^ n - b ^ n) * b) :
        _ ≤ |a| ^ n * |a - b| + |a ^ n - b ^ n| * |b|).trans (by gcongr)
    exact h0.trans_eq (by cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring)
private lemma nat_mul_one_eighth_pow_le :
    ∀ k : ℕ, (k : ℝ) * (1 / 8 : ℝ) ^ (k - 1) ≤ 2 * (1 / 2 : ℝ) ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := nat_mul_one_eighth_pow_le (k + 1)
    change ((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ k ≤ _ at ih; change _ * (1 / 8 : ℝ) ^ (k + 1) ≤ _
    have : ((k + 2 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1) ≤
        (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ k) := by
      rw [pow_succ]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) k]
    linarith [show (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ (k + 1)) = 2 * (1 / 2 : ℝ) ^ (k + 2) by
      rw [pow_succ]; ring]
private lemma mssep_lip_helpers {R : ℝ} (hR : R ≤ 1 / 2) :
    (∀ x y : ℝ, ∀ {n : ℕ}, 0 < n → |mssepIn n x - mssepIn n y| ≤ (1 / 2) * |x - y|) ∧
    (∀ x y : ℝ, ∀ {n : ℕ}, 0 < n →
      |(1 / 2 - erfcHalf (√n * x)) - (1 / 2 - erfcHalf (√n * y))| ≤ √n / (2 * √π) * |x - y|) ∧
    (∀ b1 b2 : ℝ, |b1| ≤ R → |b2| ≤ R →
      |mssepOmega (1 / 2) (1 / 2) b1 - mssepOmega (1 / 2) (1 / 2) b2| ≤ R * |b1 - b2|) ∧
    (∀ b1 b2 : ℝ, |b1| ≤ 1 / 2 → |b2| ≤ 1 / 2 →
      |(1 / 4 : ℝ) * (Real.exp b1 - Real.exp (-b1)) -
        (1 / 4 : ℝ) * (Real.exp b2 - Real.exp (-b2))| ≤ |b1 - b2|) := by
  have mvt : ∀ (f f' : ℝ → ℝ) (s : Set ℝ) (C : ℝ), Convex ℝ s → (∀ t ∈ s, HasDerivAt f (f' t) t) →
      (∀ t ∈ s, |f' t| ≤ C) → ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * |x - y| :=
    fun _ _ _ _ hs hd hb _ hx _ hy ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hd t ht).hasDerivWithinAt)
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hb t ht) hs hy hx
  refine ⟨fun x y {n} hn ↦ mvt (mssepIn n) _ univ (1 / 2) convex_univ
      (fun t _ ↦ hasDerivAt_mssepIn hn t) (fun _ _ ↦ abs_half_sub_erfcHalf_le _)
      x (mem_univ _) y (mem_univ _),
    fun x y {n} hn ↦ mvt (fun t ↦ 1 / 2 - erfcHalf (√n * t)) _ univ (√n / (2 * √π)) convex_univ
      (fun t _ ↦ (hasDerivAt_deriv_mssepIn hn t).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (hasDerivAt_mssepIn hn z).deriv.symm))
      (fun t _ ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg t])) (by positivity)).trans_eq
          (mul_one _)) x (mem_univ _) y (mem_univ _),
    fun b1 b2 hb1 hb2 ↦ mvt (mssepOmega (1 / 2) (1 / 2)) _ (Icc (-R) R) R (convex_Icc _ _)
      (fun b _ ↦ (hasDerivAt_mssepOmega (1 / 2) (1 / 2) b).congr_deriv (by ring))
      (fun b hb ↦ (mssepOmega_half_bounds ((abs_le.mpr hb).trans hR)).2.2.1.trans (abs_le.mpr hb))
      b1 (abs_le.mp hb1) b2 (abs_le.mp hb2),
    fun b1 b2 hb1 hb2 ↦ (by
      simpa using mvt (fun b ↦ (1 / 4 : ℝ) * (Real.exp b - Real.exp (-b)))
        (fun b ↦ (1 / 4 : ℝ) * (Real.exp b + Real.exp (-b))) (Icc (-(1 / 2 : ℝ)) (1 / 2)) 1
        (convex_Icc _ _) (fun b _ ↦ (((Real.hasDerivAt_exp b).sub ((Real.hasDerivAt_exp (-b)).comp
          b (hasDerivAt_neg b))).const_mul (1 / 4 : ℝ)).congr_deriv (by ring))
        (fun b hb ↦ by
          rw [abs_of_pos (by positivity)]
          have := (Real.exp_le_exp.mpr hb.2).trans exp_half_le_two
          have := (Real.exp_le_exp.mpr (show -b ≤ 1 / 2 by linarith [hb.1])).trans exp_half_le_two
          linarith) b1 (abs_le.mp hb1) b2 (abs_le.mp hb2))⟩
private lemma tsum_omega_lip {m : ℕ} {f : ℕ → ℝ → ℝ} {R A L ξ₁ ξ₂ β₁ β₂ : ℝ}
    (hR : R ≤ 1 / 2) (hβ1 : |β₁| ≤ R) (hβ2 : |β₂| ≤ R)
    (hfA : ∀ k, |f k ξ₁| ≤ A ∧ |f k ξ₂| ≤ A) (hfL : ∀ k, |f k ξ₁ - f k ξ₂| ≤ L * |ξ₁ - ξ₂|) :
    |(∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) β₁) ^ (k + m) * f k ξ₁) -
      ∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) β₂) ^ (k + m) * f k ξ₂| ≤
      2 * |mssepOmega (1 / 2) (1 / 2) β₁| ^ m * L * |ξ₁ - ξ₂| + 4 * A * R * |β₁ - β₂| := by
  have hR0 : 0 ≤ R := (abs_nonneg β₁).trans hβ1
  let w₁ := -mssepOmega (1 / 2) (1 / 2) β₁; let w₂ := -mssepOmega (1 / 2) (1 / 2) β₂
  have hw1 : |w₁| ≤ 1 / 8 := by rw [abs_neg]; exact (mssepOmega_half_le_one_eighth (hβ1.trans hR)).2
  have hw2 : |w₂| ≤ 1 / 8 := by rw [abs_neg]; exact (mssepOmega_half_le_one_eighth (hβ2.trans hR)).2
  have hwd : |w₁ - w₂| ≤ R * |β₁ - β₂| := by
    rw [show w₁ - w₂ = -(mssepOmega (1 / 2) (1 / 2) β₁ - mssepOmega (1 / 2) (1 / 2) β₂) by ring,
      abs_neg]; exact (mssep_lip_helpers hR).2.2.1 β₁ β₂ hβ1 hβ2
  have htm : ∀ (w ξ : ℝ), |w| ≤ 1 / 8 → (∀ k, |f k ξ| ≤ A) → ∀ k,
      |w ^ (k + m) * f k ξ| ≤ A * (1 / 8 : ℝ) ^ k := fun w ξ hw hfa k ↦ by
    rw [abs_mul, abs_pow, pow_add]
    exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw k)
      ((pow_le_pow_left₀ (abs_nonneg _) (hw.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) m).trans_eq
        (one_pow m)) (by positivity) (by positivity)) (hfa k) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  refine (tsum_sub_abs_le_of_geom _ _ (A := A)
    (B := |w₁| ^ m * L * |ξ₁ - ξ₂| + 2 * A * R * |β₁ - β₂|) (q := 1 / 8) (by norm_num) (by norm_num)
    (htm w₁ ξ₁ hw1 fun k ↦ (hfA k).1) (htm w₂ ξ₂ hw2 fun k ↦ (hfA k).2) fun k ↦ ?_).trans_eq
    (by dsimp [w₁]; rw [abs_neg]; ring)
  rw [show w₁ ^ (k + m) * f k ξ₁ - w₂ ^ (k + m) * f k ξ₂ =
    w₁ ^ (k + m) * (f k ξ₁ - f k ξ₂) + (w₁ ^ (k + m) - w₂ ^ (k + m)) * f k ξ₂ by ring]
  have t1 : |w₁ ^ (k + m) * (f k ξ₁ - f k ξ₂)| ≤ |w₁| ^ m * L * |ξ₁ - ξ₂| * (1 / 2 : ℝ) ^ k := by
    rw [abs_mul, abs_pow, pow_add]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (hw1.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)) k) (by positivity)) (hfL k) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hkm : ((k + m : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + m - 1) ≤ 2 * (1 / 2 : ℝ) ^ k :=
    (nat_mul_one_eighth_pow_le (k + m)).trans (by
      rw [pow_add]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)) (by positivity))
        (by norm_num)).trans_eq (by ring))
  have t2 : |(w₁ ^ (k + m) - w₂ ^ (k + m)) * f k ξ₂| ≤ 2 * A * R * |β₁ - β₂| * (1 / 2 : ℝ) ^ k := by
    rw [abs_mul]; exact (mul_le_mul (((pow_sub_pow_abs_le hw1 hw2 (k + m)).trans
      (mul_le_mul_of_nonneg_left hwd (by positivity))).trans
      (mul_le_mul_of_nonneg_right hkm (by positivity))) (hfA k).2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  linarith [abs_add_le (w₁ ^ (k + m) * (f k ξ₁ - f k ξ₂)) ((w₁ ^ (k + m) - w₂ ^ (k + m)) * f k ξ₂)]
private lemma mssepSxi_bounds {R ξ₁ ξ₂ β₁ β₂ : ℝ} (hR : R ≤ 1 / 2)
    (hβ1 : |β₁| ≤ R) (hβ2 : |β₂| ≤ R) :
    let Kπ := 1 + 1 / √π
    |mssepSxi ξ₁ β₁| ≤ Kπ * β₁ ^ 2 * |ξ₁| ∧
    |mssepSxi ξ₁ β₁ - mssepSxi ξ₂ β₂| ≤ Kπ * R ^ 2 * |ξ₁ - ξ₂| + 2 * R * |β₁ - β₂| := by
  intro Kπ; have hKπ : 1 / √π ≤ Kπ := by dsimp [Kπ]; linarith
  have hmain : ∀ x y b₁ b₂, |b₁| ≤ R → |b₂| ≤ R →
      |mssepSxi x b₁ - mssepSxi y b₂| ≤ Kπ * b₁ ^ 2 * |x - y| + 2 * R * |b₁ - b₂| := by
    intro x y b₁ b₂ hb1 hb2
    rw [mssepSxi, mssepSxi, neg_sub_neg, abs_sub_comm]; simp_rw [mul_div_assoc]
    have hbd : ∀ z k, |(1 / 2 - erfcHalf (√(k + 1 : ℕ) * z)) / (k + 1 : ℝ)| ≤ 1 / 2 := fun z k ↦ by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
      exact (div_le_div₀ (by norm_num) (abs_half_sub_erfcHalf_le _) zero_lt_one
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans_eq (div_one _)
    have hlip := tsum_omega_lip (m := 1) (f := fun k z ↦ (1 / 2 - erfcHalf (√(k + 1 : ℕ) * z)) /
        (k + 1 : ℝ)) (A := 1 / 2) (L := 1 / (2 * √π)) hR hb1 hb2 (fun k ↦ ⟨hbd x k, hbd y k⟩)
      fun k ↦ by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
        have hsqn : √((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
          (Real.sqrt_le_iff.mpr ⟨by positivity, by
            nlinarith [show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_pos k]⟩)
        exact (((div_le_div_of_nonneg_right ((mssep_lip_helpers hR).2.1 x y (Nat.succ_pos k))
          (by positivity)).trans_eq (by push_cast; ring)).trans
          (show (1 / (2 * √π) * |x - y|) * (√((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
            (1 / (2 * √π) * |x - y|) * 1 by gcongr)).trans_eq (mul_one _)
    have hω1 := (mssepOmega_half_le_one_eighth (hb1.trans hR)).1
    refine hlip.trans (by
      simp only [pow_one]
      have h1 : 2 * |mssepOmega (1 / 2) (1 / 2) b₁| * (1 / (2 * √π)) * |x - y| ≤
          Kπ * b₁ ^ 2 * |x - y| :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω1
          two_pos.le) (by positivity)) (abs_nonneg _)).trans_eq (by ring : _ = (1 / 2 * (1 / √π)) *
          (b₁ ^ 2 * |x - y|))).trans (by
            rw [mul_assoc Kπ]
            have hπ0 : (0 : ℝ) ≤ 1 / √π := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      linarith)
  have hβ1sq : β₁ ^ 2 ≤ R ^ 2 := by rw [← sq_abs β₁]; exact pow_le_pow_left₀ (abs_nonneg _) hβ1 2
  refine ⟨?_, (hmain ξ₁ ξ₂ β₁ β₂ hβ1 hβ2).trans (by gcongr)⟩
  simpa [show mssepSxi 0 β₁ = 0 by dsimp [mssepSxi]; simp [erfcHalf_zero] ] using
    hmain ξ₁ 0 β₁ β₁ hβ1 hβ1
private lemma mssepSbeta_bounds {R ξ₁ ξ₂ β₁ β₂ : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2)
    (hξ1 : |ξ₁| ≤ 1) (hξ2 : |ξ₂| ≤ 1) (hβ1 : |β₁| ≤ R) (hβ2 : |β₂| ≤ R) :
    let Kπ := 1 + 1 / √π
    |mssepSbeta ξ₁ β₁| ≤ 2 * Kπ * |β₁| ∧
    |mssepSbeta ξ₁ β₁ - mssepSbeta ξ₂ β₂| ≤ Kπ * R * |ξ₁ - ξ₂| + 10 * Kπ * |β₁ - β₂| ∧
    |mssepSbeta ξ₁ β₁ - (1 / (2 * √π)) * β₁| ≤ 2 * Kπ * (|β₁| ^ 3 + |β₁| * ξ₁ ^ 2) := by
  intro Kπ
  have hKπ : 1 / √π ≤ Kπ ∧ 1 ≤ Kπ ∧ 0 < Kπ :=
    ⟨by dsimp [Kπ]; linarith, by dsimp [Kπ]; linarith [show 0 ≤ 1 / √π by positivity],
      by dsimp [Kπ]; positivity⟩
  let g := fun ξ β ↦ ∑' k : ℕ, (-mssepOmega (1 / 2) (1 / 2) β) ^ k * mssepIn (k + 1) ξ
  let h := fun β ↦ (1 / 4) * (Real.exp β - Real.exp (-β))
  have hI : ∀ ξ, |ξ| ≤ 1 → ∀ k : ℕ, |mssepIn (k + 1) ξ| ≤ Kπ := fun ξ hx k ↦ by
    rw [abs_of_pos (mssepIn_pos (Nat.succ_pos k) ξ)]
    exact (mssepIn_le (Nat.succ_pos k) ξ).trans (by dsimp [Kπ]; linarith)
  have hg_le : ∀ ξ β, |ξ| ≤ 1 → |β| ≤ 1 / 2 → |g ξ β| ≤ 2 * Kπ := fun ξ β hx hb ↦
    (tsum_abs_le_of_geom _ (A := Kπ) (q := 1 / 8) (by norm_num) (by norm_num) fun k ↦ by
      rw [abs_mul, abs_pow, abs_neg]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (mssepOmega_half_le_one_eighth hb).2 k)
        (hI ξ hx k) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)).trans
      (by rw [show Kπ / (1 - 1 / 8 : ℝ) = 8 / 7 * Kπ by ring]; linarith)
  have hb1 := hβ1.trans hR; have hb2 := hβ2.trans hR
  have hh1 : |h β₁| ≤ |β₁| := (mssepOmega_half_bounds hb1).2.2.1
  refine ⟨by rw [mssepSbeta, abs_mul]; exact (mul_le_mul hh1 (hg_le ξ₁ β₁ hξ1 hb1) (abs_nonneg _)
    (abs_nonneg _)).trans_eq (by ring), ?_, ?_⟩
  · have hg_d : |g ξ₁ β₁ - g ξ₂ β₂| ≤ |ξ₁ - ξ₂| + 4 * Kπ * R * |β₁ - β₂| := by
      simpa [g] using tsum_omega_lip (m := 0) (f := fun k z ↦ mssepIn (k + 1) z) (A := Kπ)
        (L := 1 / 2) hR hβ1 hβ2 (fun k ↦ ⟨hI ξ₁ hξ1 k, hI ξ₂ hξ2 k⟩)
        fun k ↦ (mssep_lip_helpers hR).1 ξ₁ ξ₂ (Nat.succ_pos k)
    rw [show mssepSbeta ξ₁ β₁ - mssepSbeta ξ₂ β₂ = h β₁ * (g ξ₁ β₁ - g ξ₂ β₂) +
      (h β₁ - h β₂) * g ξ₂ β₂ by dsimp [mssepSbeta, h, g]; ring]
    have t1 : |h β₁ * (g ξ₁ β₁ - g ξ₂ β₂)| ≤ Kπ * R * |ξ₁ - ξ₂| + 2 * Kπ * |β₁ - β₂| := by
      rw [abs_mul]; have : R ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [mul_le_mul (hh1.trans hβ1) hg_d (abs_nonneg _) hR0, hKπ.2.1,
        mul_nonneg hR0 (abs_nonneg (ξ₁ - ξ₂)), mul_nonneg hKπ.2.2.le (abs_nonneg (β₁ - β₂))]
    have t2 : |(h β₁ - h β₂) * g ξ₂ β₂| ≤ 2 * Kπ * |β₁ - β₂| := by
      rw [abs_mul]; linarith [mul_le_mul ((mssep_lip_helpers hR).2.2.2 β₁ β₂ hb1 hb2)
        (hg_le ξ₂ β₂ hξ2 hb2) (abs_nonneg _) (abs_nonneg _)]
    linarith [abs_add_le (h β₁ * (g ξ₁ β₁ - g ξ₂ β₂)) ((h β₁ - h β₂) * g ξ₂ β₂),
      mul_nonneg hKπ.2.2.le (abs_nonneg (β₁ - β₂))]
  · rw [show mssepSbeta ξ₁ β₁ - 1 / (2 * √π) * β₁ = (h β₁ - 1 / 2 * β₁) * (1 / √π) +
      h β₁ * (mssepIn 1 ξ₁ - 1 / √π) + h β₁ * (g ξ₁ β₁ - mssepIn 1 ξ₁) by
        dsimp [mssepSbeta, h, g]; ring]
    have t1 : |(h β₁ - 1 / 2 * β₁) * (1 / √π)| ≤ 1 / 6 * Kπ * |β₁| ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / √π)]
      exact (mul_le_mul (mssepOmega_half_bounds hb1).2.2.2 hKπ.1 (by positivity)
        (by positivity)).trans_eq (by ring)
    have t2 : |h β₁ * (mssepIn 1 ξ₁ - 1 / √π)| ≤ 1 / 4 * Kπ * (|β₁| * ξ₁ ^ 2) := by
      have hI1 := (mssepIn_quad_bound (n := 1) one_pos ξ₁).2
      simp only [Nat.cast_one, one_mul, Real.sqrt_one] at hI1; rw [abs_mul, abs_of_nonneg hI1.1]
      exact (mul_le_mul hh1 hI1.2 hI1.1 (abs_nonneg _)).trans (by
        rw [show |β₁| * (1 / (4 * √π) * ξ₁ ^ 2) = 1 / 4 * (1 / √π) * (|β₁| * ξ₁ ^ 2) by ring]
        gcongr; exact hKπ.1)
    have t3 : |h β₁ * (g ξ₁ β₁ - mssepIn 1 ξ₁)| ≤ Kπ * |β₁| ^ 3 := by
      have hg1 : |g ξ₁ β₁ - mssepIn 1 ξ₁| ≤ Kπ * β₁ ^ 2 := (mssepG_sub_first_le hb1).trans
        ((mul_le_mul (by dsimp [Kπ]; linarith : 2 * (|ξ₁| / 2 + 1 / √π) ≤ 2 * Kπ)
          (mssepOmega_half_le_one_eighth hb1).1 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      rw [abs_mul]
      exact (mul_le_mul hh1 hg1 (abs_nonneg _) (abs_nonneg _)).trans_eq (by rw [← sq_abs β₁]; ring)
    linarith [abs_add_le ((h β₁ - 1 / 2 * β₁) * (1 / √π) + h β₁ * (mssepIn 1 ξ₁ - 1 / √π))
      (h β₁ * (g ξ₁ β₁ - mssepIn 1 ξ₁)), abs_add_le ((h β₁ - 1 / 2 * β₁) * (1 / √π))
      (h β₁ * (mssepIn 1 ξ₁ - 1 / √π)), mul_nonneg hKπ.2.2.le (pow_nonneg (abs_nonneg β₁) 3),
      mul_nonneg hKπ.2.2.le (mul_nonneg (abs_nonneg β₁) (sq_nonneg ξ₁))]

/-- Closed-form quenched half-filling saddle curve $(ξ_{\mathcal{Q}}(\lambda),
B_{\mathcal{Q}}(\lambda))$ for `mssepCurrentTrial chiMssepQuenchedHalf M lam`, its exact
criticality near $\lambda = 0$, and its 4th-order SCGF expansion. -/
theorem mssepQuenchedHalf_saddle {M : ℝ} (hM2 : M + 2 ≠ 0) :
    let B_Q : ℝ → ℝ := fun lam ↦ lam / (M + 2)
    let ξ_Q : ℝ → ℝ := fun lam ↦ (2 * M / (M + 2)) * (1 / √2) *
      deriv (fun b ↦ chiMssepAnnealed (1 / 2) (1 / 2) 0 b) (2 * lam / (M + 2))
    (∀ᶠ lam in 𝓝 (0 : ℝ),
      HasDerivAt (fun x ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam x (B_Q lam)) 0 (ξ_Q lam) ∧
      HasDerivAt (fun b ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam (ξ_Q lam) b) 0 (B_Q lam)) ∧
    ((fun lam ↦ ξ_Q lam - (8 * M * (1 / (4 * √(2 * π))) / (M + 2) ^ 2) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3) ∧
    ((fun lam ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam (ξ_Q lam) (B_Q lam) -
      ((4 * (1 / (4 * √(2 * π))) / (M + 2) ^ 2) * lam ^ 2 +
        mssepHalfCurrentQuarticCoeff M (1 / (4 * √(2 * π))) 0
          ((1 / (48 * √π) - 1 / (32 * √(2 * π))) / √2) * lam ^ 4)) =o[𝓝 0]
      fun lam ↦ lam ^ 4) := by
  intro B_Q ξ_Q
  have hβ_eq : ∀ lam, lam - M * B_Q lam = 2 * lam / (M + 2) := fun lam ↦ by
    dsimp [B_Q]; field_simp [hM2]; ring
  have hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      HasDerivAt (fun x ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam x (B_Q lam)) 0 (ξ_Q lam) ∧
      HasDerivAt (fun b ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam (ξ_Q lam) b) 0
        (B_Q lam) := (ball_le_nhds (by positivity : 0 < |M + 2| / 4)).mono fun lam h ↦ by
    have hdb := hasDerivAt_chiMssepAnnealed_half_B (ξ := 0) (b := 2 * lam / (M + 2))
      (by rw [abs_div, abs_mul, abs_of_pos two_pos, div_le_iff₀ (abs_pos.mpr hM2)]; linarith)
    rw [← hβ_eq lam] at hdb; have hlin := ((hasDerivAt_id (B_Q lam)).const_mul M).const_sub lam
    refine ⟨((((hasDerivAt_id (ξ_Q lam)).mul_const (B_Q lam)).add
        ((((hasDerivAt_id (ξ_Q lam)).const_mul (-(1 / 2 : ℝ))).mul_const
          (lam - M * B_Q lam)).add_const
          ((1 / √2) * chiMssepAnnealed (1 / 2) (1 / 2) 0
            (lam - M * B_Q lam)))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply, id_eq]
          rw [mssepCurrentTrial_def, chiMssepQuenchedHalf_def])).congr_deriv
        (by rw [hβ_eq]; dsimp [B_Q]; field_simp [hM2]; ring),
      ((((hasDerivAt_id (B_Q lam)).const_mul (ξ_Q lam)).add
          ((hlin.const_mul (-(1 / 2) * ξ_Q lam)).add
            ((hdb.comp (B_Q lam) hlin).const_mul (1 / √2)))).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ by simp [mssepCurrentTrial_def, chiMssepQuenchedHalf_def])
        ).congr_deriv (by dsimp [ξ_Q]; rw [← hβ_eq lam, hdb.deriv]; field_simp [hM2]; ring)⟩
  have hξ_O3 : (fun lam ↦ ξ_Q lam - (8 * M * (1 / (4 * √(2 * π))) / (M + 2) ^ 2) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3 := by
    have hdO3 : (fun b ↦ deriv (fun t ↦ chiMssepAnnealed (1 / 2) (1 / 2) 0 t) b -
        (1 / (2 * √π)) * b) =O[𝓝 0] fun b ↦ b ^ 3 := isBigO_of_abs_le_ev (C := 2 * (1 + 1 / √π))
      ((ball_le_nhds (r := 1 / 2) (by norm_num)).mono fun b hb ↦ by
        rw [(hasDerivAt_chiMssepAnnealed_half_B hb).deriv, abs_pow]
        simpa [mssepSbeta] using (mssepSbeta_bounds (R := 1 / 2) (ξ₁ := 0) (ξ₂ := 0) (by norm_num)
          le_rfl (by norm_num) (by norm_num) hb hb).2.2)
    refine (((hdO3.comp_tendsto (show Tendsto (fun lam : ℝ ↦ 2 * lam / (M + 2)) (𝓝 0) (𝓝 0) by
      simpa using ((by fun_prop : Continuous fun lam : ℝ ↦ 2 * lam / (M + 2)).continuousAt
        (x := 0)).tendsto)).trans (((isBigO_refl (fun lam : ℝ ↦ lam ^ 3) (𝓝 0)).const_mul_left
        ((2 / (M + 2)) ^ 3)).congr_left fun lam ↦ by dsimp [Function.comp]; ring)).const_mul_left
      ((2 * M / (M + 2)) * (1 / √2))).congr_left fun lam ↦ ?_
    dsimp [ξ_Q]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hM2]; ring
  exact ⟨hcrit, hξ_O3, mssepCurrentTrial_saddle_quartic hM2
    (isLittleO_pow_of_isBigO_pow_add (m := 2) (k := 1) one_pos hξ_O3)
    ((isLittleO_zero _ _).congr_left fun lam ↦ by dsimp [B_Q]; ring)
    (chiMssepQuenchedHalf_quartic_expansion (((isBigO_refl id (𝓝 0)).const_mul_left
      (2 / (M + 2))).congr_left fun lam ↦ by rw [hβ_eq]; dsimp [id]; ring))⟩

/-- Existence of the annealed half-filling saddle curve $(ξ_{\mathcal{A}}(\lambda),
B_{\mathcal{A}}(\lambda))$ near $\lambda = 0$ via Banach contraction, its $O(\lambda^3)$
deviation from the linear saddle, and its exact 4th-order SCGF expansion. -/
theorem exists_mssepAnnealedHalf_saddle {M : ℝ} (hM2 : M + 2 ≠ 0) :
    ∃ ξ_A B_A : ℝ → ℝ,
      (∀ᶠ lam in 𝓝 (0 : ℝ),
        HasDerivAt (fun x ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam x (B_A lam))
          0 (ξ_A lam) ∧
        HasDerivAt (fun b ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) b)
          0 (B_A lam)) ∧
      ((fun lam ↦ ξ_A lam - (8 * M * (1 / (4 * √π)) / (M + 2) ^ 2) * lam) =O[𝓝 0]
        fun lam ↦ lam ^ 3) ∧
      ((fun lam ↦ B_A lam - (1 / (M + 2)) * lam) =O[𝓝 0] fun lam ↦ lam ^ 3) ∧
      ((fun lam ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) (B_A lam) -
        ((4 * (1 / (4 * √π)) / (M + 2) ^ 2) * lam ^ 2 +
          mssepHalfCurrentQuarticCoeff M (1 / (4 * √π)) (1 / (16 * √π))
            (1 / (48 * √π) - 1 / (32 * √(2 * π))) * lam ^ 4)) =o[𝓝 0]
        fun lam ↦ lam ^ 4) := by
  let Kπ := 1 + 1 / √π; let KM := |2 * M / (M + 2)|; let LM := |2 / (M + 2)|
  have hKπ : 0 < Kπ := by dsimp [Kπ]; positivity
  let c := max 1 (40 * KM * Kπ * (|M| + 1))
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc_ge : 40 * KM * Kπ * (|M| + 1) ≤ c := le_max_right _ _
  let A0 := max (max c (|M| + 1))
    (max (KM * Kπ * (|M| + 1)) (LM * (Kπ * c + 2 * |M| + 1) * (|M| + 1)))
  let A := A0 + 1; let RB := 1 / (4 * A); let Rβ := (|M| + 1) * RB
  have hA : 0 < A := by dsimp [A, A0]; positivity
  have hRB : 0 < RB := by dsimp [RB]; positivity
  have hRβ0 : 0 ≤ Rβ := by dsimp [Rβ]; positivity
  have hleA : ∀ x, x ≤ A0 → x * RB ≤ 1 / 4 := fun x hx ↦ by
    rw [show x * RB = x / (4 * A) by dsimp [RB]; ring, div_le_iff₀ (by positivity)]
    dsimp [A]; linarith
  have hcRB : c * RB ≤ 1 :=
    (hleA _ (le_trans (le_max_left _ _) (le_max_left _ _))).trans (by norm_num)
  have hRβ_half : Rβ ≤ 1 / 2 :=
    (hleA _ (le_trans (le_max_right _ _) (le_max_left _ _))).trans (by norm_num)
  have hKM_Rβ : KM * Kπ * Rβ ≤ 1 / 4 := by
    rw [show KM * Kπ * Rβ = KM * Kπ * (|M| + 1) * RB by dsimp [Rβ]; ring]
    exact hleA _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hLM_Rβ : LM * (Kπ * Rβ ^ 2 * c + 2 * Rβ * |M|) ≤ 1 / 2 := by
    have h1 : LM * ((Kπ * c + 2 * |M| + 1) * Rβ) ≤ 1 / 4 := by
      rw [show LM * ((Kπ * c + 2 * |M| + 1) * Rβ) =
        LM * (Kπ * c + 2 * |M| + 1) * (|M| + 1) * RB by dsimp [Rβ]; ring]
      exact hleA _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have : Kπ * Rβ ^ 2 * c + 2 * Rβ * |M| ≤ (Kπ * c + 2 * |M| + 1) * Rβ := by
      nlinarith [mul_le_mul_of_nonneg_left (show Rβ ^ 2 ≤ Rβ by nlinarith) (by positivity : 0 ≤
        Kπ * c)]
    nlinarith [show 0 ≤ LM by positivity]
  let C0 := max ((1 / c) * KM * (2 * Kπ)) (1 / |M + 2|)
  have hC0 : 0 < C0 := lt_of_lt_of_le (one_div_pos.mpr (abs_pos.mpr hM2)) (le_max_right _ _)
  let δ₀ := min RB (RB / (2 * C0)); have hδ₀ : 0 < δ₀ := lt_min hRB (by positivity)
  let T : ℝ → ℝ × ℝ → ℝ × ℝ := fun lam p ↦
    ((1 / c) * (2 * M / (M + 2)) * mssepSbeta (c * p.1) (lam - M * p.2),
      lam / (M + 2) - (2 / (M + 2)) * mssepSxi (c * p.1) (lam - M * p.2))
  let s : Set (ℝ × ℝ) := Metric.closedBall ((0 : ℝ), (0 : ℝ)) RB
  have hmem_coord : ∀ lam, |lam| ≤ δ₀ → ∀ p ∈ s, |c * p.1| ≤ 1 ∧ |lam - M * p.2| ≤ Rβ := by
    intro lam hlam p hp; rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
    have hp1 : |p.1| ≤ RB := by simpa [Real.dist_eq] using hp.1
    have hp2 : |p.2| ≤ RB := by simpa [Real.dist_eq] using hp.2
    exact ⟨by
        rw [abs_mul, abs_of_pos hc_pos]
        exact (mul_le_mul_of_nonneg_left hp1 hc_pos.le).trans hcRB,
      (abs_sub _ _).trans (by
        rw [abs_mul]; dsimp [Rβ]
        nlinarith [hlam.trans (min_le_left _ _), abs_nonneg M])⟩
  have hcontr_pt : ∀ lam, |lam| ≤ δ₀ → ∀ p ∈ s, ∀ q ∈ s,
      dist (T lam p) (T lam q) ≤ (1 / 2 : ℝ) * dist p q := fun lam hlam p hp q hq ↦ by
    rcases hmem_coord lam hlam p hp with ⟨hx1, hβ1⟩; rcases hmem_coord lam hlam q hq with ⟨hx2, hβ2⟩
    have hSb := (mssepSbeta_bounds hRβ0 hRβ_half hx1 hx2 hβ1 hβ2).2.1
    have hSx := (mssepSxi_bounds (ξ₁ := c * p.1) (ξ₂ := c * q.1) hRβ_half hβ1 hβ2).2
    have hdp : |p.1 - q.1| ≤ dist p q ∧ |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact ⟨le_max_left _ _, le_max_right _ _⟩
    have hcabs : |c * p.1 - c * q.1| = c * |p.1 - q.1| := by
      rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    have hMabs : |(lam - M * p.2) - (lam - M * q.2)| = |M| * |p.2 - q.2| := by
      rw [show (lam - M * p.2) - (lam - M * q.2) = -(M * (p.2 - q.2)) by ring, abs_neg, abs_mul]
    rw [hcabs, hMabs] at hSb hSx
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]; constructor
    · dsimp [T]; rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc_pos)]
      have hM_le : (1 / c) * KM * (10 * Kπ * |M|) ≤ 1 / 4 := by
        rw [show (1 / c) * KM * (10 * Kπ * |M|) = (10 * KM * Kπ * |M|) / c by ring,
          div_le_iff₀ hc_pos]; nlinarith [show 0 ≤ KM * Kπ by positivity]
      exact ((mul_le_mul_of_nonneg_left hSb (by positivity)).trans_eq
        (by dsimp [KM, Kπ]; field_simp [hc_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne'])
        ).trans ((add_le_add (mul_le_mul hKM_Rβ hdp.1 (abs_nonneg _) (by norm_num))
          (mul_le_mul hM_le hdp.2 (abs_nonneg _) (by norm_num))).trans_eq (by ring))
    · dsimp [T]; rw [show (lam / (M + 2) - 2 / (M + 2) * mssepSxi (c * p.1) (lam - M * p.2)) -
          (lam / (M + 2) - 2 / (M + 2) * mssepSxi (c * q.1) (lam - M * q.2)) =
          -(2 / (M + 2) * (mssepSxi (c * p.1) (lam - M * p.2) -
            mssepSxi (c * q.1) (lam - M * q.2))) by ring, abs_neg, abs_mul]
      exact (((mul_le_mul_of_nonneg_left hSx (by positivity)).trans
        (show LM * (Kπ * Rβ ^ 2 * (c * |p.1 - q.1|) + 2 * Rβ * (|M| * |p.2 - q.2|)) ≤
          LM * (Kπ * Rβ ^ 2 * (c * dist p q) + 2 * Rβ * (|M| * dist p q)) by
            gcongr; exacts [hdp.1, hdp.2])).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hLM_Rβ dist_nonneg)
  have hT0 : ∀ lam, |lam| ≤ δ₀ → dist (T lam (0, 0)) (0, 0) ≤ C0 * |lam| := fun lam hlam ↦ by
    have h0β := (hmem_coord lam hlam (0, 0) (Metric.mem_closedBall_self hRB.le)).2
    have hSb0 := (mssepSbeta_bounds (ξ₁ := 0) (ξ₂ := 0) hRβ0 hRβ_half
      (by norm_num) (by norm_num) h0β h0β).1
    simp only [mul_zero, sub_zero] at hSb0
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]; dsimp [T]
    simp only [mul_zero, sub_zero,
      show mssepSxi 0 lam = 0 by dsimp [mssepSxi]; simp [erfcHalf_zero] ]
    exact ⟨by rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc_pos)]
              exact ((mul_le_mul_of_nonneg_left hSb0 (by positivity)).trans_eq (by ring)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      by rw [abs_div, div_eq_mul_inv, mul_comm, ← one_div]
         exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)⟩
  have hex : ∀ lam : ℝ, |lam| ≤ δ₀ → ∃ p ∈ s, Function.IsFixedPt (T lam) p := fun lam hlam ↦ by
    have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ s := Metric.mem_closedBall_self hRB.le
    have hmaps : MapsTo (T lam) s s := fun p hp ↦ by
      have hC0lam : C0 * |lam| ≤ RB / 2 := by
        have := mul_le_mul_of_nonneg_left (hlam.trans (min_le_right _ _)) hC0.le
        rwa [show C0 * (RB / (2 * C0)) = RB / 2 by field_simp [hC0.ne'] ] at this
      exact Metric.mem_closedBall.mpr ((dist_triangle (T lam p) (T lam (0, 0)) (0, 0)).trans
        ((add_le_add ((hcontr_pt lam hlam p hp (0, 0) h0mem).trans
          (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hp) (by norm_num)))
          ((hT0 lam hlam).trans hC0lam)).trans_eq (by ring)))
    rcases ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
        simpa [Subtype.dist_eq] using hcontr_pt lam hlam p.1 p.2 q.1 q.2⟩ :
        ContractingWith (1 / 2 : NNReal) (hmaps.restrict (T lam) s s))
      h0mem (edist_ne_top _ _) with ⟨y, hys, hfix, _⟩
    exact ⟨y, hys, hfix⟩
  let pA : ℝ → ℝ × ℝ := fun lam ↦ if h : |lam| ≤ δ₀ then (hex lam h).choose else (0, 0)
  let ξ_A := fun lam ↦ c * (pA lam).1; let B_A := fun lam ↦ (pA lam).2
  have hpA_spec : ∀ lam, |lam| ≤ δ₀ → pA lam ∈ s ∧ T lam (pA lam) = pA lam := fun lam h ↦ by
    dsimp [pA]; split_ifs; exact (hex lam h).choose_spec
  have hball : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| ≤ δ₀ := ball_le_nhds hδ₀
  have hcoords : ∀ lam, |lam| ≤ δ₀ → |ξ_A lam| ≤ 1 ∧ |lam - M * B_A lam| ≤ Rβ ∧
      ξ_A lam = (2 * M / (M + 2)) * mssepSbeta (ξ_A lam) (lam - M * B_A lam) ∧
      B_A lam = lam / (M + 2) - (2 / (M + 2)) * mssepSxi (ξ_A lam) (lam - M * B_A lam) := by
    intro lam hlam; rcases hpA_spec lam hlam with ⟨hmem, hfix⟩
    rcases hmem_coord lam hlam (pA lam) hmem with ⟨h1, h2⟩
    have hf1 := congrArg Prod.fst hfix; have hf2 := congrArg Prod.snd hfix; dsimp [T] at hf1 hf2
    refine ⟨h1, h2, ?_, hf2.symm⟩
    dsimp [ξ_A, B_A]; set sb := mssepSbeta (c * (pA lam).1) (lam - M * (pA lam).2)
    rw [← hf1]; field_simp [hc_pos.ne']
  have hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      HasDerivAt (fun x ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam x (B_A lam))
        0 (ξ_A lam) ∧
      HasDerivAt (fun b ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) b)
        0 (B_A lam) := hball.mono fun lam hlam ↦ by
    rcases hcoords lam hlam with ⟨_, hβ, hξeq, hBeq⟩; have hβh := hβ.trans hRβ_half
    refine ⟨((((hasDerivAt_id (ξ_A lam)).mul_const (B_A lam)).add
        (hasDerivAt_chiMssepAnnealed_half_xi (ξ := ξ_A lam) hβh)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [mssepCurrentTrial_def])).congr_deriv (by
          set sx := mssepSxi (ξ_A lam) (lam - M * B_A lam); rw [hBeq]; field_simp [hM2]; ring),
      ((((hasDerivAt_id (B_A lam)).const_mul (ξ_A lam)).add
        ((hasDerivAt_chiMssepAnnealed_half_B (ξ := ξ_A lam) hβh).comp (B_A lam)
          (((hasDerivAt_id (B_A lam)).const_mul M).const_sub lam))).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ by simp [mssepCurrentTrial_def])).congr_deriv (by
          change ξ_A lam * 1 + (-(1 / 2) * ξ_A lam + mssepSbeta (ξ_A lam) (lam - M * B_A lam)) *
            -(M * 1) = 0
          set sb := mssepSbeta (ξ_A lam) (lam - M * B_A lam); rw [hξeq]; field_simp [hM2]; ring)⟩
  have hO1 : ξ_A =O[𝓝 0] id ∧ B_A =O[𝓝 0] id ∧ (fun lam ↦ lam - M * B_A lam) =O[𝓝 0] id := by
    have hpO : ∀ᶠ lam in 𝓝 (0 : ℝ), max |(pA lam).1| |(pA lam).2| ≤ (2 * C0) * |lam| :=
      hball.mono fun lam hlam ↦ by
        rcases hpA_spec lam hlam with ⟨hmem, hfix⟩
        have hd_eq : dist (pA lam) (0, 0) = max |(pA lam).1| |(pA lam).2| := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        have htr := dist_triangle (T lam (pA lam)) (T lam (0, 0)) (0, 0)
        have hc := hcontr_pt lam hlam (pA lam) hmem (0, 0) (Metric.mem_closedBall_self hRB.le)
        rw [hfix] at htr hc; linarith [hT0 lam hlam]
    have hBO : B_A =O[𝓝 0] id := isBigO_of_abs_le_ev (hpO.mono fun _ h ↦ (le_max_right _ _).trans h)
    exact ⟨isBigO_of_abs_le_ev (C := c * (2 * C0)) (hpO.mono fun lam h ↦ by
        dsimp [ξ_A, id]; rw [abs_mul, abs_of_pos hc_pos]
        nlinarith [le_max_left |(pA lam).1| |(pA lam).2|]),
      hBO, (isBigO_refl id (𝓝 0)).sub (hBO.const_mul_left M)⟩
  have hB_O3 : (fun lam ↦ B_A lam - (1 / (M + 2)) * lam) =O[𝓝 0] fun lam ↦ lam ^ 3 :=
    (isBigO_of_abs_le_ev (g := fun lam ↦ (lam - M * B_A lam) ^ 2 * ξ_A lam) (C := LM * Kπ)
      (hball.mono fun lam hlam ↦ by
        rcases hcoords lam hlam with ⟨_, hβ, _, hBeq⟩
        have hdiff : B_A lam - 1 / (M + 2) * lam =
            -(2 / (M + 2) * mssepSxi (ξ_A lam) (lam - M * B_A lam)) := by
          linear_combination hBeq
        rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (lam - M * B_A lam))]
        exact (mul_le_mul_of_nonneg_left (mssepSxi_bounds (ξ₁ := ξ_A lam) (ξ₂ := ξ_A lam)
          hRβ_half hβ hβ).1 (abs_nonneg _)).trans_eq (by ring))).trans (by
      simpa [show ∀ lam : ℝ, lam ^ 2 * lam = lam ^ 3 by intro; ring] using
        (by simpa using hO1.2.2.pow 2 : (fun lam ↦ (lam - M * B_A lam) ^ 2) =O[𝓝 0]
          fun lam ↦ lam ^ 2).mul hO1.1)
  have hξ_O3 : (fun lam ↦ ξ_A lam - (8 * M * (1 / (4 * √π)) / (M + 2) ^ 2) * lam) =O[𝓝 0]
      fun lam ↦ lam ^ 3 := by
    have hSβ : (fun lam ↦ mssepSbeta (ξ_A lam) (lam - M * B_A lam) -
        1 / (2 * √π) * (lam - M * B_A lam)) =O[𝓝 0] fun lam ↦ lam ^ 3 :=
      (isBigO_of_abs_le_ev (g :=
        fun lam ↦ |lam - M * B_A lam| ^ 3 + |lam - M * B_A lam| * ξ_A lam ^ 2)
        (C := 2 * Kπ) (hball.mono fun lam hlam ↦ by
          rcases hcoords lam hlam with ⟨hx, hβ, _, _⟩
          rw [abs_of_nonneg (by positivity :
            0 ≤ |lam - M * B_A lam| ^ 3 + |lam - M * B_A lam| * ξ_A lam ^ 2)]
          exact (mssepSbeta_bounds hRβ0 hRβ_half hx hx hβ hβ).2.2)).trans
        ((by simpa [Real.norm_eq_abs] using hO1.2.2.norm_left.pow 3 :
          (fun lam ↦ |lam - M * B_A lam| ^ 3) =O[𝓝 0] fun lam ↦ lam ^ 3).add
          ((hO1.2.2.norm_left.mul (hO1.1.pow 2)).congr (fun _ ↦ by simp [Real.norm_eq_abs])
            (fun _ ↦ by dsimp [id]; ring)))
    have hβ_O3 : (fun lam ↦ (lam - M * B_A lam) - (2 / (M + 2)) * lam) =O[𝓝 0] fun lam ↦ lam ^ 3 :=
      (hB_O3.const_mul_left (-M)).congr_left fun lam ↦ by field_simp [hM2]; ring
    refine ((hSβ.add (hβ_O3.const_mul_left (1 / (2 * √π)))).const_mul_left
      (2 * M / (M + 2))).congr' (EventuallyEq.symm (hball.mono fun lam hlam ↦ by
        rcases hcoords lam hlam with ⟨_, _, hξeq, _⟩
        dsimp only; set sb := mssepSbeta (ξ_A lam) (lam - M * B_A lam)
        rw [hξeq]; field_simp [hM2]; ring)) EventuallyEq.rfl
  exact ⟨ξ_A, B_A, hcrit, hξ_O3, hB_O3, mssepCurrentTrial_saddle_quartic hM2
    (isLittleO_pow_of_isBigO_pow_add (m := 2) (k := 1) one_pos hξ_O3)
    (isLittleO_pow_of_isBigO_pow_add (m := 2) (k := 1) one_pos hB_O3)
    (chiMssepAnnealed_half_quartic_expansion hO1.1 hO1.2.2)⟩

/-- Full saddle-point $O(\lambda^4)$ counterexample to `letter.tex` line 325: for every $M \ne 0$
with $M + 2 \ne 0$, there exist exact saddle-point curves $(\xi_{\mathcal{A}}, B_{\mathcal{A}})$
and $(\xi_{\mathcal{Q}}, B_{\mathcal{Q}})$ for `mssepCurrentTrial` on `chiMssepAnnealed (1/2) (1/2)`
and `chiMssepQuenchedHalf` with $\mu_{\mathcal{A}}(\lambda) - \sqrt{2}\mu_{\mathcal{Q}}(\lambda) =
\frac{M^2}{(M + 2)^6 \pi \sqrt{\pi}}\lambda^4 + o(\lambda^4)$ and hence
$\sqrt{2}\mu_{\mathcal{Q}}(\lambda) < \mu_{\mathcal{A}}(\lambda)$ for small $\lambda \ne 0$. -/
theorem erratum_line325_saddle_scgf_counterexample {M : ℝ} (hM : M ≠ 0) (hM2 : M + 2 ≠ 0) :
    ∃ ξ_A B_A ξ_Q B_Q : ℝ → ℝ,
      (∀ᶠ lam in 𝓝 (0 : ℝ),
        HasDerivAt (fun x ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam x (B_A lam))
          0 (ξ_A lam) ∧
        HasDerivAt (fun b ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) b)
          0 (B_A lam)) ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ),
        HasDerivAt (fun x ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam x (B_Q lam))
          0 (ξ_Q lam) ∧
        HasDerivAt (fun b ↦ mssepCurrentTrial chiMssepQuenchedHalf M lam (ξ_Q lam) b)
          0 (B_Q lam)) ∧
      ((fun lam ↦ mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) (B_A lam) -
          √2 * mssepCurrentTrial chiMssepQuenchedHalf M lam (ξ_Q lam) (B_Q lam) -
          (M ^ 2 / ((M + 2) ^ 6 * π * √π)) * lam ^ 4) =o[𝓝 0]
        fun lam ↦ lam ^ 4) ∧
      (∀ᶠ lam in 𝓝[≠] (0 : ℝ),
        √2 * mssepCurrentTrial chiMssepQuenchedHalf M lam (ξ_Q lam) (B_Q lam) <
          mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) (B_A lam)) := by
  rcases exists_mssepAnnealedHalf_saddle hM2 with ⟨ξ_A, B_A, hcritA, _, _, hexpA⟩
  have hQ := mssepQuenchedHalf_saddle hM2
  have hqdiff := erratum_line325_quartic_scgf_counterexample hM hM2
    (a₄A := 1 / (48 * √π) - 1 / (32 * √(2 * π)))
    (a₄Q := (1 / (48 * √π) - 1 / (32 * √(2 * π))) / √2)
    (by rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne'])
  have hdiff_exp : (fun lam ↦
      mssepCurrentTrial (chiMssepAnnealed (1 / 2) (1 / 2)) M lam (ξ_A lam) (B_A lam) -
        √2 * mssepCurrentTrial chiMssepQuenchedHalf M lam ((2 * M / (M + 2)) * (1 / √2) *
          deriv (fun b ↦ chiMssepAnnealed (1 / 2) (1 / 2) 0 b) (2 * lam / (M + 2)))
          (lam / (M + 2)) - (M ^ 2 / ((M + 2) ^ 6 * π * √π)) * lam ^ 4) =o[𝓝 0]
      fun lam ↦ lam ^ 4 := (hexpA.sub (hQ.2.2.const_mul_left √2)).congr_left fun lam ↦ by
    have h2 : 4 * (1 / (4 * √π)) / (M + 2) ^ 2 -
        √2 * (4 * (1 / (4 * √(2 * π))) / (M + 2) ^ 2) = 0 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hM2]; ring
    rw [← hqdiff.1]; linear_combination -lam ^ 2 * h2
  refine ⟨ξ_A, B_A, _, _, hcritA, hQ.1, hdiff_exp, ?_⟩
  have hc₄ : 0 < M ^ 2 / ((M + 2) ^ 6 * π * √π) := by rw [← hqdiff.1]; exact hqdiff.2
  filter_upwards [nhdsWithin_le_nhds ((isLittleO_iff.mp hdiff_exp) (half_pos hc₄)),
    self_mem_nhdsWithin] with lam hlam hne
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ lam ^ 4)] at hlam
  have hlam4 : 0 < lam ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]; exact sq_pos_of_pos (sq_pos_of_ne_zero hne)
  nlinarith [(abs_le.mp hlam).1]

end Papers.arxiv_2607_14073
