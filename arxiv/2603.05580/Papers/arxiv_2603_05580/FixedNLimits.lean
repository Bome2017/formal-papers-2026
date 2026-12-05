module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Irene Sabadini, and
Daniele C. Struppa, "On the approximation of Weierstrass function via superoscillations",
arXiv:2603.05580 (v1), https://arxiv.org/abs/2603.05580.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_05580.CarnotEstimate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fixed-$n$ Divergence and Non-Commuting Iterated Limits

Formalization of Section 3 (`Divergence of Fixed-$n$ Limit`) of Colombo, Sabadini, and
Struppa (arXiv:2603.05580v1), *On the approximation of Weierstrass function via
superoscillations*.

## Main declarations

- `superWeierstrassTerm`, `superWeierstrassApprox_eq_sum_superWeierstrassTerm`:
  general term $a^m F_n(x; b^m \pi)$ of the fixed-$n$ superoscillating Weierstrass series
  and its partial-sum representation $\mathcal{W}_{N,n}(x)$.
- `hasSum_superWeierstrassTerm_zero`, `summable_norm_superWeierstrassTerm_zero`,
  `tendsto_superWeierstrassApprox_zero`:
  absolute convergence of $\mathcal{W}_{N,n}(0)$ to $\frac{1}{1-a}$ as $N \to \infty$ for
  $0 \le a < 1$.
- `tendsto_ratio_norm_superWeierstrassTerm`, `not_tendsto_superWeierstrassApprox_of_one_lt_pow`,
  `not_tendsto_superWeierstrassApprox_of_one_le_pow`,
  `not_cauchySeq_superWeierstrassApprox_of_one_lt_pow`,
  `not_summable_superWeierstrassTerm_of_one_lt_pow`,
  `not_tendsto_superWeierstrassApprox_of_one_lt_mul`,
  `not_summable_superWeierstrassTerm_of_one_lt_mul`,
  `not_tendsto_superWeierstrassApprox_weierstrass`,
  `superWeierstrassApprox_fixedN_dichotomy_weierstrass`:
  ratio limit $a b^n$, fixed-$n$ divergence on $[-M, M] \setminus \{0\}$ whenever
  $M < n \pi$ and $1 \le a b^n$ (in particular $1 < a b^n$, $1 < ab$, or under the standing
  Weierstrass assumptions), and the bundled dichotomy theorem at $x = 0$ vs.
  $[-M, M] \setminus \{0\}$.
- `summable_superWeierstrassTerm_counterexample`:
  counterexample showing that $0 < a < 1$ and $b > 1$ alone without $a b^n \ge 1$ do not
  force divergence ($a = 1/4$, $b = 2$, $n = 1$, $M = 2$, $x = 1$).
- `tendsto_iteratedLimit_superWeierstrassApprox`, `tendsto_limUnder_superWeierstrassApprox`,
  `not_commute_iterated_limits_superWeierstrassApprox`,
  `not_eventually_tendsto_superWeierstrassApprox`,
  `witness_fixedN_dichotomy_and_noncommute`:
  convergence of the iterated limit $\lim_{N \to \infty} (\lim_{n \to \infty}
  \mathcal{W}_{N,n}(x)) = W(x)$, non-commutativity with the reversed order of limits
  (including eventual $k \to \infty$ nonexistence), and joint-hypothesis witness.

## Source correspondence

- Section 3:
  `superWeierstrassTerm`, `superWeierstrassApprox_eq_sum_superWeierstrassTerm`,
  `hasSum_superWeierstrassTerm_zero`, `summable_norm_superWeierstrassTerm_zero`,
  `tendsto_superWeierstrassApprox_zero`, `tendsto_ratio_norm_superWeierstrassTerm`,
  `not_tendsto_superWeierstrassApprox_of_one_lt_pow`,
  `not_tendsto_superWeierstrassApprox_of_one_le_pow`,
  `not_cauchySeq_superWeierstrassApprox_of_one_lt_pow`,
  `not_summable_superWeierstrassTerm_of_one_lt_pow`,
  `not_tendsto_superWeierstrassApprox_of_one_lt_mul`,
  `not_summable_superWeierstrassTerm_of_one_lt_mul`,
  `not_tendsto_superWeierstrassApprox_weierstrass`,
  `superWeierstrassApprox_fixedN_dichotomy_weierstrass`,
  `summable_superWeierstrassTerm_counterexample`.
- Section 3 (Convergence of the Iterated Limit and Non-Commutativity of Limits, Remark 3.3):
  `tendsto_iteratedLimit_superWeierstrassApprox`, `tendsto_limUnder_superWeierstrassApprox`,
  `not_commute_iterated_limits_superWeierstrassApprox`,
  `not_eventually_tendsto_superWeierstrassApprox`,
  `witness_fixedN_dichotomy_and_noncommute`.

## Formalization notes

- In `arXiv:2603.05580v1`, the statement of `\label{thm:divergence}` (`Section 3`) states only
  $0 < a < 1$ and $b > 1$ while its proof invokes the paper's standing Weierstrass assumption
  $ab > 1 + \frac{3}{2}\pi$ to deduce $a b^n \ge ab > 1$. Without a lower bound ensuring
  $a b^n \ge 1$, the series converges at $a = 1/4$, $b = 2$, $n = 1$, $M = 2$, $x = 1$, as
  witnessed by `summable_superWeierstrassTerm_counterexample`. Both the sharp conditions
  ($1 < a b^n$ and the boundary case $1 \le a b^n$) and the standing-assumption
  specializations ($1 < ab$ and $1 + \frac{3}{2}\pi < ab$) are formalized here. Note also
  that $x \in [-M, M] \setminus \{0\}$ automatically entails $M > 0$, so $0 < M$ is omitted
  on the pointwise divergence theorems and retained in
  `superWeierstrassApprox_fixedN_dichotomy_weierstrass` to guarantee $([-M, M] \setminus
  \{0\})$ is nonempty.
-/

@[expose] public section

namespace Papers.arxiv_2603_05580

open Complex Filter Finset
open scoped Topology

/-! ### 1. General term of the fixed-$n$ superoscillating series -/

/-- General $m$-th term $a^m F_n(x; b^m \pi)$ of the fixed-$n$ superoscillating Weierstrass
series $\mathcal{W}_{N,n}(x)$. -/
noncomputable def superWeierstrassTerm (a b : ℝ) (n : ℕ) (x : ℝ) (m : ℕ) : ℂ :=
  (a : ℂ) ^ m * superoscillatingSeq n x (weierstrassFreq b m)

lemma superWeierstrassTerm_def (a b : ℝ) (n : ℕ) (x : ℝ) (m : ℕ) :
    superWeierstrassTerm a b n x m =
      (a : ℂ) ^ m * superoscillatingSeq n x (weierstrassFreq b m) :=
  rfl

@[simp]
lemma superWeierstrassTerm_zero_x (a b : ℝ) (n m : ℕ) :
    superWeierstrassTerm a b n 0 m = (a : ℂ) ^ m := by
  rw [superWeierstrassTerm_def, superoscillatingSeq_zero_x, mul_one]

/-- Partial-sum expression
$\mathcal{W}_{N,n}(x) = \sum_{m=0}^N a^m F_n(x; b^m \pi)$ in terms of
`superWeierstrassTerm`. -/
lemma superWeierstrassApprox_eq_sum_superWeierstrassTerm (a b : ℝ) (N n : ℕ) (x : ℝ) :
    superWeierstrassApprox a b N n x =
      ∑ m ∈ Finset.range (N + 1), superWeierstrassTerm a b n x m := by
  rw [superWeierstrassApprox_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [superWeierstrassTerm_def]

/-! ### 2. Convergence at $x = 0$ -/

/-- At $x = 0$, the fixed-$n$ superoscillating Weierstrass series has sum $(1 - a)^{-1}$ for
$0 \le a < 1$. -/
theorem hasSum_superWeierstrassTerm_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b : ℝ) (n : ℕ) :
    HasSum (superWeierstrassTerm a b n 0) (((1 - a : ℝ) : ℂ)⁻¹) := by
  have hnorm : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    exact ha1
  have hgeom : HasSum (fun m : ℕ ↦ (a : ℂ) ^ m) (1 - (a : ℂ))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hfun : superWeierstrassTerm a b n 0 = fun m : ℕ ↦ (a : ℂ) ^ m := by
    ext m
    exact superWeierstrassTerm_zero_x a b n m
  rw [hfun]
  simpa using hgeom

/-- At $x = 0$, the fixed-$n$ superoscillating Weierstrass series is absolutely summable for
$0 \le a < 1$. -/
theorem summable_norm_superWeierstrassTerm_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (b : ℝ) (n : ℕ) :
    Summable (fun m ↦ ‖superWeierstrassTerm a b n 0 m‖) := by
  have hfun : (fun m ↦ ‖superWeierstrassTerm a b n 0 m‖) = fun m : ℕ ↦ a ^ m := by
    ext m
    rw [superWeierstrassTerm_zero_x, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0]
  rw [hfun]
  exact summable_geometric_of_lt_one ha0 ha1

/-- At $x = 0$, the fixed-$n$ partial sums $\mathcal{W}_{N,n}(0)$ converge to
$\frac{1}{1 - a}$ as $N \to \infty$ for $0 \le a < 1$. -/
theorem tendsto_superWeierstrassApprox_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b : ℝ) (n : ℕ) :
    Tendsto (fun N ↦ superWeierstrassApprox a b N n 0) atTop (𝓝 (1 / (1 - (a : ℂ)))) := by
  have hsum := (hasSum_superWeierstrassTerm_zero ha0 ha1 b n).tendsto_sum_nat
  have hshift := hsum.comp (tendsto_add_atTop_nat 1)
  have hfun :
      (fun N ↦ superWeierstrassApprox a b N n 0) =
        fun N ↦ ∑ m ∈ Finset.range (N + 1), superWeierstrassTerm a b n 0 m := by
    ext N
    exact superWeierstrassApprox_eq_sum_superWeierstrassTerm a b N n 0
  rw [hfun]
  simpa [Function.comp_def, one_div] using hshift

/-! ### 3. Ratio test and divergence for $x \in [-M, M] \setminus \{0\}$ -/

private lemma norm_superoscillatingSeq_eq (n : ℕ) (x α : ℝ) :
    ‖superoscillatingSeq n x α‖ =
      (Real.sqrt (Real.cos (x / n) ^ 2 + α ^ 2 * Real.sin (x / n) ^ 2)) ^ n := by
  rw [superoscillatingSeq_def, norm_pow]
  congr 1
  set z : ℂ := (Real.cos (x / n) : ℂ) + I * (α : ℂ) * (Real.sin (x / n) : ℂ)
  have hz_re : z.re = Real.cos (x / n) := by
    dsimp [z]
    simp only [ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_zero, add_zero]
  have hz_im : z.im = α * Real.sin (x / n) := by
    dsimp [z]
    simp only [ofReal_im, mul_im, I_re, I_im, ofReal_re, one_mul, zero_add, mul_zero]
  have hsq : ‖z‖ ^ 2 = Real.cos (x / n) ^ 2 + α ^ 2 * Real.sin (x / n) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg z)]

private lemma sin_div_ne_zero_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    Real.sin (x / n) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have habs_x : |x| ≤ M := abs_le.mpr hx_mem
  have hlt_pi : |x / n| < Real.pi := by
    rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    linarith
  have hdiv_ne : x / n ≠ 0 := div_ne_zero hx_ne hn_pos.ne'
  rcases lt_or_gt_of_ne hdiv_ne with hneg | hpos
  · have hpos_neg : 0 < -(x / n) := neg_pos.mpr hneg
    have hlt_neg : -(x / n) < Real.pi := by linarith [(abs_lt.mp hlt_pi).1]
    have hsin_pos : 0 < Real.sin (-(x / n)) := Real.sin_pos_of_pos_of_lt_pi hpos_neg hlt_neg
    rw [Real.sin_neg] at hsin_pos
    linarith
  · have hlt_pos : x / n < Real.pi := (abs_lt.mp hlt_pi).2
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pos).ne'

private lemma norm_superWeierstrassTerm_pos {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {n : ℕ}
    (hn : 1 ≤ n) {M : ℝ} (hMn : M < (n : ℝ) * Real.pi) {x : ℝ}
    (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) (m : ℕ) :
    0 < ‖superWeierstrassTerm a b n x m‖ := by
  have hsin_ne : Real.sin (x / n) ≠ 0 := sin_div_ne_zero_of_mem_Icc hn hMn hx_mem hx_ne
  have hb_pos : 0 < b := zero_lt_one.trans hb
  rw [superWeierstrassTerm_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
    norm_superoscillatingSeq_eq]
  have hinner_pos :
      0 < Real.cos (x / n) ^ 2 + (weierstrassFreq b m) ^ 2 * Real.sin (x / n) ^ 2 := by
    have hsin_sq : 0 < Real.sin (x / n) ^ 2 := sq_pos_of_ne_zero hsin_ne
    have hfreq_pos : 0 < weierstrassFreq b m := by
      rw [weierstrassFreq_def]
      exact mul_pos (pow_pos hb_pos m) Real.pi_pos
    have hfreq_sq : 0 < (weierstrassFreq b m) ^ 2 := sq_pos_of_ne_zero hfreq_pos.ne'
    have hcos_nn : 0 ≤ Real.cos (x / n) ^ 2 := sq_nonneg _
    linarith [mul_pos hfreq_sq hsin_sq]
  exact mul_pos (pow_pos ha m) (pow_pos (Real.sqrt_pos.mpr hinner_pos) n)

/-- Limit of the ratio of consecutive term norms in the fixed-$n$ superoscillating series:
for $a > 0$, $b > 1$, $n \ge 1$, $M < n \pi$, and $x \in [-M, M] \setminus \{0\}$,
$\lVert u_{m+1}(x) \rVert / \lVert u_m(x) \rVert \to a b^n$ as $m \to \infty$. -/
theorem tendsto_ratio_norm_superWeierstrassTerm {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hMn : M < (n : ℝ) * Real.pi)
    {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    Tendsto
      (fun m ↦ ‖superWeierstrassTerm a b n x (m + 1)‖ / ‖superWeierstrassTerm a b n x m‖)
      atTop (𝓝 (a * b ^ n)) := by
  have hsin_ne : Real.sin (x / n) ≠ 0 := sin_div_ne_zero_of_mem_Icc hn hMn hx_mem hx_ne
  set c : ℝ := Real.cos (x / n) ^ 2
  set s : ℝ := Real.pi ^ 2 * Real.sin (x / n) ^ 2
  have hs_pos : 0 < s := mul_pos (sq_pos_of_ne_zero Real.pi_ne_zero) (sq_pos_of_ne_zero hsin_ne)
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb2_gt : 1 < b ^ 2 := by nlinarith
  have hinv_nn : 0 ≤ (b ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg b)
  have hinv_lt : (b ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb2_gt
  have hpow_zero : Tendsto (fun m : ℕ ↦ ((b ^ 2)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  have hnum_lim :
      Tendsto (fun m : ℕ ↦ c * ((b ^ 2)⁻¹) ^ m + b ^ 2 * s) atTop (𝓝 (b ^ 2 * s)) := by
    have h1 := hpow_zero.const_mul c
    simpa using h1.add_const (b ^ 2 * s)
  have hden_lim : Tendsto (fun m : ℕ ↦ c * ((b ^ 2)⁻¹) ^ m + s) atTop (𝓝 s) := by
    have h1 := hpow_zero.const_mul c
    simpa using h1.add_const s
  have hdiv_lim :
      Tendsto
        (fun m : ℕ ↦ (c * ((b ^ 2)⁻¹) ^ m + b ^ 2 * s) / (c * ((b ^ 2)⁻¹) ^ m + s))
        atTop (𝓝 (b ^ 2)) := by
    have hq := hnum_lim.div hden_lim hs_pos.ne'
    change Tendsto
      (fun m ↦ (c * ((b ^ 2)⁻¹) ^ m + b ^ 2 * s) / (c * ((b ^ 2)⁻¹) ^ m + s))
      atTop (𝓝 (b ^ 2 * s / s)) at hq
    rwa [mul_div_cancel_right₀ (b ^ 2) hs_pos.ne'] at hq
  have hsqrt_lim :
      Tendsto
        (fun m : ℕ ↦
          Real.sqrt ((c * ((b ^ 2)⁻¹) ^ m + b ^ 2 * s) / (c * ((b ^ 2)⁻¹) ^ m + s)))
        atTop (𝓝 b) := by
    have hs := hdiv_lim.sqrt
    simpa [Real.sqrt_sq hb_pos.le] using hs
  have hfull_lim :
      Tendsto
        (fun m : ℕ ↦
          a * (Real.sqrt ((c * ((b ^ 2)⁻¹) ^ m + b ^ 2 * s) /
            (c * ((b ^ 2)⁻¹) ^ m + s))) ^ n)
        atTop (𝓝 (a * b ^ n)) :=
    (hsqrt_lim.pow n).const_mul a
  refine hfull_lim.congr fun m ↦ ?_
  have hbm_ne : (b ^ 2) ^ m ≠ 0 := pow_ne_zero m (sq_pos_of_ne_zero hb_pos.ne').ne'
  have hterm_eq : ∀ k : ℕ,
      ‖superWeierstrassTerm a b n x k‖ =
        a ^ k * (Real.sqrt (c + (b ^ 2) ^ k * s)) ^ n := by
    intro k
    rw [superWeierstrassTerm_def, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le, norm_superoscillatingSeq_eq, weierstrassFreq_def]
    congr 3
    dsimp [c, s]
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    ring
  have hnum_nn : 0 ≤ c + (b ^ 2) ^ (m + 1) * s := by
    have hc_nn : 0 ≤ c := sq_nonneg _
    have hb2_nn : 0 ≤ (b ^ 2) ^ (m + 1) := pow_nonneg (sq_nonneg b) _
    exact add_nonneg hc_nn (mul_nonneg hb2_nn hs_pos.le)
  have hfrac_eq :
      (c * ((b ^ 2)⁻¹) ^ m + b ^ 2 * s) / (c * ((b ^ 2)⁻¹) ^ m + s) =
        (c + (b ^ 2) ^ (m + 1) * s) / (c + (b ^ 2) ^ m * s) := by
    rw [inv_pow, pow_succ']
    field_simp [hbm_ne]
    ring
  have hden_pos : 0 < c + (b ^ 2) ^ m * s := by
    have hc_nn : 0 ≤ c := sq_nonneg _
    have hbm_pos : 0 < (b ^ 2) ^ m := pow_pos (sq_pos_of_ne_zero hb_pos.ne') m
    linarith [mul_pos hbm_pos hs_pos]
  have hsqrt_ne : (Real.sqrt (c + (b ^ 2) ^ m * s)) ^ n ≠ 0 :=
    pow_ne_zero n (Real.sqrt_pos.mpr hden_pos).ne'
  rw [hterm_eq (m + 1), hterm_eq m, hfrac_eq, Real.sqrt_div hnum_nn, div_pow]
  field_simp [pow_ne_zero m ha.ne', hsqrt_ne]
  ring

private lemma not_tendsto_zero_of_ratio_gt_one {u : ℕ → ℂ} (hpos : ∀ m, 0 < ‖u m‖)
    {R : ℝ} (hR : 1 < R) (htend : Tendsto (fun m ↦ ‖u (m + 1)‖ / ‖u m‖) atTop (𝓝 R)) :
    ¬ Tendsto u atTop (𝓝 0) := by
  intro hu0
  have hev : ∀ᶠ m in atTop, 1 < ‖u (m + 1)‖ / ‖u m‖ := htend (lt_mem_nhds hR)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  have hmono : ∀ k : ℕ, ‖u m₀‖ ≤ ‖u (m₀ + k)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_gt : 1 < ‖u (m₀ + k + 1)‖ / ‖u (m₀ + k)‖ := hm₀ (m₀ + k) (Nat.le_add_right m₀ k)
      have hstep : ‖u (m₀ + k)‖ < ‖u (m₀ + k + 1)‖ :=
        (one_lt_div (hpos (m₀ + k))).mp hk_gt
      exact ih.trans hstep.le
  have hnorm0 : Tendsto (fun m ↦ ‖u m‖) atTop (𝓝 0) := by
    simpa using hu0.norm
  have hlt : ∀ᶠ m in atTop, ‖u m‖ < ‖u m₀‖ := hnorm0 (gt_mem_nhds (hpos m₀))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hlt
  set m : ℕ := max m₀ m₁
  have hm_ge0 : m₀ ≤ m := le_max_left _ _
  have hm_ge1 : m₁ ≤ m := le_max_right _ _
  have hge : ‖u m₀‖ ≤ ‖u m‖ := by
    have hadd : m₀ + (m - m₀) = m := Nat.add_sub_of_le hm_ge0
    simpa [hadd] using hmono (m - m₀)
  have hlt_m : ‖u m‖ < ‖u m₀‖ := hm₁ m hm_ge1
  linarith

/-- Nonexistence of the fixed-$n$ limit $\lim_{N \to \infty} \mathcal{W}_{N,n}(x)$ on
$[-M, M] \setminus \{0\}$ whenever $a > 0$, $b > 1$, $n \ge 1$, $M < n \pi$, and
$1 < a b^n$. -/
theorem not_tendsto_superWeierstrassApprox_of_one_lt_pow {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    {n : ℕ} (hn : 1 ≤ n) (habn : 1 < a * b ^ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox a b N n x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hshift : Tendsto (fun N ↦ superWeierstrassApprox a b (N + 1) n x) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hdiff :
      Tendsto (fun N ↦ superWeierstrassApprox a b (N + 1) n x - superWeierstrassApprox a b N n x)
        atTop (𝓝 (L - L)) :=
    hshift.sub hL
  have hterm :
      (fun N ↦ superWeierstrassApprox a b (N + 1) n x - superWeierstrassApprox a b N n x) =
        fun N ↦ superWeierstrassTerm a b n x (N + 1) := by
    ext N
    rw [superWeierstrassApprox_eq_sum_superWeierstrassTerm,
      superWeierstrassApprox_eq_sum_superWeierstrassTerm, Finset.sum_range_succ]
    ring
  rw [hterm, sub_self] at hdiff
  have hratio :
      Tendsto
        (fun m ↦
          ‖superWeierstrassTerm a b n x (m + 1 + 1)‖ / ‖superWeierstrassTerm a b n x (m + 1)‖)
        atTop (𝓝 (a * b ^ n)) :=
    (tendsto_ratio_norm_superWeierstrassTerm ha hb hn hMn hx_mem hx_ne).comp
      (tendsto_add_atTop_nat 1)
  exact not_tendsto_zero_of_ratio_gt_one
    (fun m ↦ norm_superWeierstrassTerm_pos ha hb hn hMn hx_mem hx_ne (m + 1)) habn hratio hdiff

/-- Nonexistence of the fixed-$n$ limit $\lim_{N \to \infty} \mathcal{W}_{N,n}(x)$ on
$[-M, M] \setminus \{0\}$ extending to the boundary case $1 \le a b^n$ whenever $a > 0$,
$b > 1$, $n \ge 1$, and $M < n \pi$. -/
theorem not_tendsto_superWeierstrassApprox_of_one_le_pow {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    {n : ℕ} (hn : 1 ≤ n) (habn : 1 ≤ a * b ^ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox a b N n x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hshift : Tendsto (fun N ↦ superWeierstrassApprox a b (N + 1) n x) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hdiff :
      Tendsto (fun N ↦ superWeierstrassApprox a b (N + 1) n x - superWeierstrassApprox a b N n x)
        atTop (𝓝 (L - L)) :=
    hshift.sub hL
  have hterm :
      (fun N ↦ superWeierstrassApprox a b (N + 1) n x - superWeierstrassApprox a b N n x) =
        fun N ↦ superWeierstrassTerm a b n x (N + 1) := by
    ext N
    rw [superWeierstrassApprox_eq_sum_superWeierstrassTerm,
      superWeierstrassApprox_eq_sum_superWeierstrassTerm, Finset.sum_range_succ]
    ring
  rw [hterm, sub_self] at hdiff
  have hsin_ne : Real.sin (x / n) ≠ 0 := sin_div_ne_zero_of_mem_Icc hn hMn hx_mem hx_ne
  set c : ℝ := (Real.pi * |Real.sin (x / n)|) ^ n
  have hc_pos : 0 < c := pow_pos (mul_pos Real.pi_pos (abs_pos.mpr hsin_ne)) n
  have hlower : ∀ m : ℕ, c ≤ ‖superWeierstrassTerm a b n x m‖ := by
    intro m
    rw [superWeierstrassTerm_def, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le, norm_superoscillatingSeq_eq, weierstrassFreq_def]
    have hinner :
        (b ^ m * Real.pi * |Real.sin (x / n)|) ^ 2 ≤
          Real.cos (x / n) ^ 2 + (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2 := by
      have hcos_nn : 0 ≤ Real.cos (x / n) ^ 2 := sq_nonneg _
      have hsq : (b ^ m * Real.pi * |Real.sin (x / n)|) ^ 2 =
          (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    have hsqrt_le :
        b ^ m * (Real.pi * |Real.sin (x / n)|) ≤
          Real.sqrt (Real.cos (x / n) ^ 2 + (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2) := by
      have hbm_nn : 0 ≤ b ^ m * (Real.pi * |Real.sin (x / n)|) :=
        mul_nonneg (pow_nonneg (zero_lt_one.trans hb).le m)
          (mul_nonneg Real.pi_pos.le (abs_nonneg _))
      have hbm_nn' : 0 ≤ b ^ m * Real.pi * |Real.sin (x / n)| := by
        simpa [mul_assoc] using hbm_nn
      calc
        b ^ m * (Real.pi * |Real.sin (x / n)|)
            = b ^ m * Real.pi * |Real.sin (x / n)| := by ring
        _ = Real.sqrt ((b ^ m * Real.pi * |Real.sin (x / n)|) ^ 2) :=
              (Real.sqrt_sq hbm_nn').symm
        _ ≤ Real.sqrt (Real.cos (x / n) ^ 2 + (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2) :=
              Real.sqrt_le_sqrt hinner
    have hpow_le :
        (b ^ m) ^ n * c ≤
          (Real.sqrt (Real.cos (x / n) ^ 2 +
            (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2)) ^ n := by
      calc
        (b ^ m) ^ n * c = (b ^ m * (Real.pi * |Real.sin (x / n)|)) ^ n := by
          dsimp [c]
          rw [← mul_pow]
        _ ≤ (Real.sqrt (Real.cos (x / n) ^ 2 +
            (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2)) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg (zero_lt_one.trans hb).le m)
            (mul_nonneg Real.pi_pos.le (abs_nonneg _))) hsqrt_le n
    have habn_pow : 1 ≤ a ^ m * (b ^ m) ^ n := by
      calc
        (1 : ℝ) = 1 ^ m := (one_pow m).symm
        _ ≤ (a * b ^ n) ^ m := pow_le_pow_left₀ zero_le_one habn m
        _ = a ^ m * (b ^ m) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm n m, pow_mul]
    calc
      c = 1 * c := (one_mul c).symm
      _ ≤ (a ^ m * (b ^ m) ^ n) * c := mul_le_mul_of_nonneg_right habn_pow hc_pos.le
      _ = a ^ m * ((b ^ m) ^ n * c) := by ring
      _ ≤ a ^ m *
            (Real.sqrt (Real.cos (x / n) ^ 2 +
              (b ^ m * Real.pi) ^ 2 * Real.sin (x / n) ^ 2)) ^ n :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg ha.le m)
  have hnorm0 : Tendsto (fun m ↦ ‖superWeierstrassTerm a b n x (m + 1)‖) atTop (𝓝 0) := by
    simpa using hdiff.norm
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hnorm0 (gt_mem_nhds hc_pos))
  have hlt : ‖superWeierstrassTerm a b n x (m + 1)‖ < c := hm m le_rfl
  linarith [hlower (m + 1), hlt]

/-- Non-Cauchy property of the fixed-$n$ partial sums $\mathcal{W}_{N,n}(x)$ on
$[-M, M] \setminus \{0\}$ whenever $a > 0$, $b > 1$, $n \ge 1$, $M < n \pi$, and
$1 < a b^n$. -/
theorem not_cauchySeq_superWeierstrassApprox_of_one_lt_pow {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    {n : ℕ} (hn : 1 ≤ n) (habn : 1 < a * b ^ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ CauchySeq (fun N ↦ superWeierstrassApprox a b N n x) := by
  intro hcauchy
  exact not_tendsto_superWeierstrassApprox_of_one_lt_pow ha hb hn habn hMn hx_mem hx_ne
    (cauchySeq_tendsto_of_complete hcauchy)

/-- Non-summability of the fixed-$n$ series on $[-M, M] \setminus \{0\}$ whenever $a > 0$,
$b > 1$, $n \ge 1$, $M < n \pi$, and $1 < a b^n$. -/
theorem not_summable_superWeierstrassTerm_of_one_lt_pow {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    {n : ℕ} (hn : 1 ≤ n) (habn : 1 < a * b ^ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ Summable (superWeierstrassTerm a b n x) := by
  intro hsum
  have hlim :
      Tendsto (fun N ↦ ∑ m ∈ Finset.range (N + 1), superWeierstrassTerm a b n x m) atTop
        (𝓝 (∑' m, superWeierstrassTerm a b n x m)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hfun :
      (fun N ↦ superWeierstrassApprox a b N n x) =
        fun N ↦ ∑ m ∈ Finset.range (N + 1), superWeierstrassTerm a b n x m := by
    ext N
    exact superWeierstrassApprox_eq_sum_superWeierstrassTerm a b N n x
  rw [← hfun] at hlim
  exact not_tendsto_superWeierstrassApprox_of_one_lt_pow ha hb hn habn hMn hx_mem hx_ne
    ⟨_, hlim⟩

/-- Fixed-$n$ divergence on $[-M, M] \setminus \{0\}$ under $a > 0$, $b > 1$, and $ab > 1$. -/
theorem not_tendsto_superWeierstrassApprox_of_one_lt_mul {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hab : 1 < a * b) {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox a b N n x) atTop (𝓝 L) := by
  have hb_pow : b ≤ b ^ n := le_self_pow₀ hb.le (Nat.one_le_iff_ne_zero.mp hn)
  have habn : 1 < a * b ^ n := by nlinarith
  exact not_tendsto_superWeierstrassApprox_of_one_lt_pow ha hb hn habn hMn hx_mem hx_ne

/-- Non-summability of the fixed-$n$ series on $[-M, M] \setminus \{0\}$ under $a > 0$,
$b > 1$, and $ab > 1$. -/
theorem not_summable_superWeierstrassTerm_of_one_lt_mul {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hab : 1 < a * b) {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ Summable (superWeierstrassTerm a b n x) := by
  have hb_pow : b ≤ b ^ n := le_self_pow₀ hb.le (Nat.one_le_iff_ne_zero.mp hn)
  have habn : 1 < a * b ^ n := by nlinarith
  exact not_summable_superWeierstrassTerm_of_one_lt_pow ha hb hn habn hMn hx_mem hx_ne

/-- Fixed-$n$ divergence on $[-M, M] \setminus \{0\}$ under the standing Weierstrass assumptions
$0 < a < 1$, $b$ an odd integer, and $ab > 1 + \frac{3}{2}\pi$. -/
theorem not_tendsto_superWeierstrassApprox_weierstrass {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {b : ℤ} (hb_odd : Odd b) (hab : 1 + 3 / 2 * Real.pi < a * b) {n : ℕ} (hn : 1 ≤ n)
    {M : ℝ} (hMn : M < (n : ℝ) * Real.pi) {x : ℝ}
    (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox a b N n x) atTop (𝓝 L) := by
  have hab_gt1 : 1 < a * (b : ℝ) := by linarith [Real.pi_pos]
  obtain ⟨k, rfl⟩ := hb_odd
  have hk_pos : (1 : ℤ) ≤ k := by
    by_contra hk_le
    have hk_le0 : k ≤ 0 := by omega
    have hb_le1 : ((2 * k + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ 1)
    have hmul_le : a * ((2 * k + 1 : ℤ) : ℝ) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left hb_le1 ha0.le
    linarith [ha1]
  have hb_gt1 : (1 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) < 2 * k + 1)
  exact not_tendsto_superWeierstrassApprox_of_one_lt_mul ha0 hb_gt1 hab_gt1 hn hMn hx_mem hx_ne

/-- Bundled fixed-$n$ convergence/divergence dichotomy under the standing Weierstrass assumptions:
for $0 < a < 1$, $b$ an odd integer, $ab > 1 + \frac{3}{2}\pi$, $n \ge 1$, and $0 < M < n\pi$,
(1) $[-M, M] \setminus \{0\}$ is nonempty, (2) at $x = 0$ the fixed-$n$ series converges
absolutely to $\frac{1}{1-a}$, and (3) for every $x \in [-M, M] \setminus \{0\}$ the partial
sums $\mathcal{W}_{N,n}(x)$ have no limit as $N \to \infty$. -/
theorem superWeierstrassApprox_fixedN_dichotomy_weierstrass {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {b : ℤ} (hb_odd : Odd b) (hab : 1 + 3 / 2 * Real.pi < a * b) {n : ℕ} (hn : 1 ≤ n)
    {M : ℝ} (hM : 0 < M) (hMn : M < (n : ℝ) * Real.pi) :
    (Set.Icc (-M) M \ {(0 : ℝ)}).Nonempty ∧
      Summable (fun m ↦ ‖superWeierstrassTerm a b n 0 m‖) ∧
      Tendsto (fun N ↦ superWeierstrassApprox a b N n 0) atTop (𝓝 (1 / (1 - (a : ℂ)))) ∧
      ∀ x ∈ Set.Icc (-M) M, x ≠ 0 →
        ¬ ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox a b N n x) atTop (𝓝 L) := by
  refine ⟨⟨M, ⟨by linarith, le_rfl⟩, hM.ne'⟩,
    summable_norm_superWeierstrassTerm_zero ha0.le ha1 b n,
    tendsto_superWeierstrassApprox_zero ha0.le ha1 b n, fun x hx hx_ne ↦ ?_⟩
  exact not_tendsto_superWeierstrassApprox_weierstrass ha0 ha1 hb_odd hab hn hMn hx hx_ne

/-- Counterexample showing that $0 < a < 1$ and $b > 1$ alone without $a b^n > 1$ do not force
fixed-$n$ divergence: at $a = 1/4$, $b = 2$, $n = 1$, $M = 2$, and $x = 1$, all hypotheses of
$0 < a < 1$, $b > 1$, $0 < M < n\pi$, and $x \in [-M, M] \setminus \{0\}$ hold, yet the
fixed-$n$ series is summable and $\mathcal{W}_{N,1}(1)$ converges as $N \to \infty$. -/
theorem summable_superWeierstrassTerm_counterexample :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧
      (2 : ℝ) < (1 : ℕ) * Real.pi ∧ (1 : ℝ) ∈ Set.Icc (-(2 : ℝ)) 2 ∧ (1 : ℝ) ≠ 0) ∧
    Summable (superWeierstrassTerm (1 / 4) 2 1 1) ∧
    ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox (1 / 4) 2 N 1 1) atTop (𝓝 L) := by
  have hhyps :
      0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧
        (2 : ℝ) < (1 : ℕ) * Real.pi ∧ (1 : ℝ) ∈ Set.Icc (-(2 : ℝ)) 2 ∧ (1 : ℝ) ≠ 0 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
    · have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      simpa using hpi
    · constructor <;> norm_num
  have hs : Summable (superWeierstrassTerm (1 / 4) 2 1 1) := by
    have hgeom : Summable (fun m : ℕ ↦ (1 + Real.pi) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 + Real.pi)
    refine Summable.of_norm_bounded hgeom fun m ↦ ?_
    rw [superWeierstrassTerm_def, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), norm_superoscillatingSeq_eq,
      pow_one, weierstrassFreq_def]
    have hcos_sq : Real.cos ((1 : ℝ) / (1 : ℕ)) ^ 2 ≤ 1 := by
      rw [← sq_abs (Real.cos _)]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsin_sq : Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2 ≤ 1 := by
      rw [← sq_abs (Real.sin _)]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    have hfreq_nn : 0 ≤ (2 : ℝ) ^ m * Real.pi := by positivity
    have hinside :
        Real.cos ((1 : ℝ) / (1 : ℕ)) ^ 2 + ((2 : ℝ) ^ m * Real.pi) ^ 2 *
          Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2 ≤ (1 + (2 : ℝ) ^ m * Real.pi) ^ 2 := by
      have hmul : ((2 : ℝ) ^ m * Real.pi) ^ 2 * Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2 ≤
          ((2 : ℝ) ^ m * Real.pi) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg _)
      calc
        Real.cos ((1 : ℝ) / (1 : ℕ)) ^ 2 +
            ((2 : ℝ) ^ m * Real.pi) ^ 2 * Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2
            ≤ 1 + ((2 : ℝ) ^ m * Real.pi) ^ 2 * 1 := add_le_add hcos_sq hmul
        _ ≤ (1 + (2 : ℝ) ^ m * Real.pi) ^ 2 := by nlinarith
    have hsqrt :
        Real.sqrt (Real.cos ((1 : ℝ) / (1 : ℕ)) ^ 2 +
          ((2 : ℝ) ^ m * Real.pi) ^ 2 * Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2) ≤
          1 + (2 : ℝ) ^ m * Real.pi := by
      calc
        Real.sqrt (Real.cos ((1 : ℝ) / (1 : ℕ)) ^ 2 +
            ((2 : ℝ) ^ m * Real.pi) ^ 2 * Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2)
            ≤ Real.sqrt ((1 + (2 : ℝ) ^ m * Real.pi) ^ 2) := Real.sqrt_le_sqrt hinside
        _ = 1 + (2 : ℝ) ^ m * Real.pi := Real.sqrt_sq (by linarith)
    have h14_le : (1 / 4 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m := by
      gcongr
      norm_num
    have h12_eq : (1 / 4 : ℝ) ^ m * (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    calc
      (1 / 4 : ℝ) ^ m *
          Real.sqrt (Real.cos ((1 : ℝ) / (1 : ℕ)) ^ 2 +
            ((2 : ℝ) ^ m * Real.pi) ^ 2 * Real.sin ((1 : ℝ) / (1 : ℕ)) ^ 2)
          ≤ (1 / 4 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * Real.pi) := by gcongr
      _ = (1 / 4 : ℝ) ^ m + ((1 / 4 : ℝ) ^ m * (2 : ℝ) ^ m) * Real.pi := by ring
      _ ≤ (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m * Real.pi := by rw [h12_eq]; gcongr
      _ = (1 + Real.pi) * (1 / 2 : ℝ) ^ m := by ring
  refine ⟨hhyps, hs, ?_⟩
  refine ⟨∑' m, superWeierstrassTerm (1 / 4) 2 1 1 m, ?_⟩
  have hlim := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hfun :
      (fun N ↦ superWeierstrassApprox (1 / 4) 2 N 1 1) =
        fun N ↦ ∑ m ∈ Finset.range (N + 1), superWeierstrassTerm (1 / 4) 2 1 1 m := by
    ext N
    exact superWeierstrassApprox_eq_sum_superWeierstrassTerm (1 / 4) 2 N 1 1
  rw [hfun]
  simpa [Function.comp_def] using hlim

/-! ### 4. Convergence of the iterated limit and non-commutativity -/

/-- Convergence of the iterated limit
$\lim_{N \to \infty} \left(\lim_{n \to \infty} \mathcal{W}_{N,n}(x)\right) = W(x)$ for
$0 \le a < 1$ and $b, x \in \mathbb{R}$ (in particular for $0 < a < 1$ and $b > 1$), stated
explicitly via inner and outer convergence. -/
theorem tendsto_iteratedLimit_superWeierstrassApprox {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (b x : ℝ) :
    (∀ N : ℕ,
      Tendsto (fun n ↦ superWeierstrassApprox a b N n x) atTop
        (𝓝 (truncatedWeierstrass a b N x))) ∧
    Tendsto (fun N ↦ truncatedWeierstrass a b N x) atTop (𝓝 (weierstrassFn a b x)) :=
  ⟨fun N ↦ tendsto_superWeierstrassApprox a b N x, tendsto_truncatedWeierstrass ha0 ha1 b x⟩

/-- Iterated-limit formulation via `Filter.limUnder`: for $0 \le a < 1$ and $b, x \in \mathbb{R}$,
$\lim_{N \to \infty} \mathrm{limUnder}_{n \to \infty} \mathcal{W}_{N,n}(x) = W(x)$. -/
theorem tendsto_limUnder_superWeierstrassApprox {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b x : ℝ) :
    Tendsto (fun N ↦ Filter.limUnder atTop (fun n ↦ superWeierstrassApprox a b N n x))
      atTop (𝓝 (weierstrassFn a b x)) := by
  have hfun :
      (fun N ↦ Filter.limUnder atTop (fun n ↦ superWeierstrassApprox a b N n x)) =
        fun N ↦ truncatedWeierstrass a b N x := by
    ext N
    exact (tendsto_superWeierstrassApprox a b N x).limUnder_eq
  rw [hfun]
  exact tendsto_truncatedWeierstrass ha0 ha1 b x

/-- Non-commutativity of the iterated limits: for $0 < a < 1 < b$, $ab > 1$, $n \ge 1$,
$M < n \pi$, and $x \in [-M, M] \setminus \{0\}$, the $n \to \infty$ then $N \to \infty$
limit equals $W(x)$, whereas the fixed-$n$ limit as $N \to \infty$ fails to exist (and hence
no sequence of inner $N \to \infty$ limits exists for $k \ge 1$ converging to $W(x)$). -/
theorem not_commute_iterated_limits_superWeierstrassApprox {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hab : 1 < a * b) {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hMn : M < (n : ℝ) * Real.pi) {x : ℝ} (hx_mem : x ∈ Set.Icc (-M) M) (hx_ne : x ≠ 0) :
    Tendsto (fun N ↦ Filter.limUnder atTop (fun k ↦ superWeierstrassApprox a b N k x))
        atTop (𝓝 (weierstrassFn a b x)) ∧
      (¬ ∃ L : ℂ, Tendsto (fun N ↦ superWeierstrassApprox a b N n x) atTop (𝓝 L)) ∧
      ¬ ∃ L : ℕ → ℂ,
        (∀ k : ℕ, 1 ≤ k → Tendsto (fun N ↦ superWeierstrassApprox a b N k x) atTop (𝓝 (L k))) ∧
          Tendsto L atTop (𝓝 (weierstrassFn a b x)) := by
  have hdiv := not_tendsto_superWeierstrassApprox_of_one_lt_mul ha0 hb hab hn hMn hx_mem hx_ne
  refine ⟨tendsto_limUnder_superWeierstrassApprox ha0.le ha1 b x, hdiv, ?_⟩
  rintro ⟨L, hL, _⟩
  exact hdiv ⟨L n, hL n hn⟩

/-- Strengthening of Remark 3.3: for $0 < a < 1 < b$, $ab > 1$, and $x \ne 0$, there is not even
an eventually defined sequence of fixed-$k$ limits $\lim_{N \to \infty} \mathcal{W}_{N,k}(x)$
converging to $W(x)$ as $k \to \infty$, since $|x| < k \pi$ for all sufficiently large $k$. -/
theorem not_eventually_tendsto_superWeierstrassApprox {a b : ℝ} (ha0 : 0 < a) (_ha1 : a < 1)
    (hb : 1 < b) (hab : 1 < a * b) {x : ℝ} (hx_ne : x ≠ 0) :
    ¬ ∃ L : ℕ → ℂ,
      (∀ᶠ k in atTop, Tendsto (fun N ↦ superWeierstrassApprox a b N k x) atTop (𝓝 (L k))) ∧
        Tendsto L atTop (𝓝 (weierstrassFn a b x)) := by
  rintro ⟨L, hL, _⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hL
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (|x| / Real.pi)
  set k : ℕ := max (max k₀ k₁) 1
  have hk_ge0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_ge1 : k₁ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_pos : 1 ≤ k := le_max_right _ _
  have hk_pi : |x| < (k : ℝ) * Real.pi := by
    have hlt : |x| / Real.pi < (k : ℝ) := lt_of_lt_of_le hk₁ (by exact_mod_cast hk_ge1)
    exact (div_lt_iff₀ Real.pi_pos).mp hlt
  have hx_mem : x ∈ Set.Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
  exact not_tendsto_superWeierstrassApprox_of_one_lt_mul ha0 hb hab hk_pos hk_pi hx_mem hx_ne
    ⟨L k, hk₀ k hk_ge0⟩

/-- Unconditional non-degenerate joint-hypothesis witness verifying that the standing Weierstrass
conditions ($0 < a < 1$, $b$ odd, $ab > 1 + \frac{3}{2}\pi$), the interval condition
$0 < M < n \pi$, and $x \in [-M, M] \setminus \{0\}$ of
`superWeierstrassApprox_fixedN_dichotomy_weierstrass` and
`not_commute_iterated_limits_superWeierstrassApprox` are jointly satisfied at
$(a, b, n, M, x) = (1/2, 15, 1, 1, 1/2)$. -/
theorem witness_fixedN_dichotomy_and_noncommute :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ Odd (15 : ℤ) ∧
      1 + 3 / 2 * Real.pi < (1 / 2 : ℝ) * ((15 : ℤ) : ℝ)) ∧
    (1 ≤ (1 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < ((1 : ℕ) : ℝ) * Real.pi ∧
      (1 / 2 : ℝ) ∈ Set.Icc (-(1 : ℝ)) 1 ∧ (1 / 2 : ℝ) ≠ 0) := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  refine ⟨⟨by norm_num, by norm_num, ⟨7, by norm_num⟩, ?_⟩,
    ⟨le_rfl, by norm_num, ?_, ?_, by norm_num⟩⟩
  · norm_num at *
    linarith
  · norm_num
    linarith
  · constructor <;> norm_num

end Papers.arxiv_2603_05580
