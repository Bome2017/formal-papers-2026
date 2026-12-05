module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Positivity of the Truncated 3D Poisson Kernel (`arXiv:2610.13793`)

Formalizes the truncated 3D Poisson kernel $K_N(r, t) = \sum_{n=0}^N (2n+1) r^n P_n(t)$ and its
angular form $\tilde{K}_N(r, \psi) = K_N(r, \cos \psi)$, the theoretical positivity radius
$r_N = 1 - \frac{2\ln(2(N+1))}{N+1}$, the exact Bonnet/Abel identity for
$(1 - 2rt + r^2) K_N(r, t)$, the generating-series tail bound, the strict positivity theorem
$K_N(r, t) > 0$ for all $N \ge 4$, $0 \le r \le r_N$, and $t \in [-1, 1]$, as well as the antipodal
closed form at $t = -1$ for odd $N$ and the Lambert $W$ threshold estimate.

## Main declarations

* `Papers.arxiv_2610_13793.truncatedPoissonKernel`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernelAngle`,
  `Papers.arxiv_2610_13793.theoreticalWidth`, `Papers.arxiv_2610_13793.theoreticalRadius`.
* `Papers.arxiv_2610_13793.two_mul_succ_lt_exp_half`,
  `Papers.arxiv_2610_13793.theoreticalWidth_lt_one_of_four_le`,
  `Papers.arxiv_2610_13793.theoreticalRadius_pos_of_four_le`,
  `Papers.arxiv_2610_13793.theoreticalRadius_lt_one`,
  `Papers.arxiv_2610_13793.two_lt_log_two_mul_succ`.
* `Papers.arxiv_2610_13793.one_sub_two_mul_add_sq_mul_truncatedPoissonKernel`,
  `Papers.arxiv_2610_13793.le_one_sub_two_mul_add_sq_mul_truncatedPoissonKernel`.
* `Papers.arxiv_2610_13793.truncatedPoissonKernel_pos_of_le_theoreticalRadius`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernelAngle_nonneg`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernelAngle_nonneg_of_odd`.
* `Papers.arxiv_2610_13793.antipodalClosedForm`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernel_neg_one_of_odd`,
  `Papers.arxiv_2610_13793.lambertW_four_sq_threshold`.
* `Papers.arxiv_2610_13793.truncatedPoissonKernel_zero`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernel_one`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernel_five_theoreticalRadius_neg_one_pos`.

## Source correspondence

* `main.tex` (Section 5.1, `\eqref{eqn:eqtk}`,
  `\eqref{eqn:mrs}`, `\eqref{eqn:ey}`, lines 396–513):
  - `truncatedPoissonKernel` and `truncatedPoissonKernelAngle` correspond to `\eqref{eqn:eqtk}`.
  - `theoreticalRadius` corresponds to $r_N$ in `\eqref{eqn:mrs}`.
  - `truncatedPoissonKernel_pos_of_le_theoreticalRadius`, `truncatedPoissonKernelAngle_nonneg`,
    and `truncatedPoissonKernelAngle_nonneg_of_odd` formalize `\label{thm:main}` (proved
    unconditionally for all $N \ge 4$ and all $t \in [-1, 1]$ via Bonnet's three-term recurrence
    and the Legendre generating series).
  - `antipodalClosedForm`, `truncatedPoissonKernel_neg_one_of_odd`, and
    `lambertW_four_sq_threshold` correspond to the antipodal closed form and Lambert $W$ estimate
    in `main.tex` lines 483–511.

## Formalization Notes

None for the formalized statements (`\label{thm:main}` and the antipodal/Lambert $W$ estimates
hold as stated; in fact, kernel positivity holds for every $N \ge 4$ and every $t \in [-1, 1]$,
proved directly via Bonnet's identity and the generating series without using the heuristic
global-minimum claim at $\psi = \pi$ in `main.tex` lines 473–482).
-/

@[expose] public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2610_13793

/-! ### Definitions and basic evaluation API -/

/-- The degree-`N` truncated 3D Poisson kernel
$K_N(r, t) = \sum_{n=0}^N (2n + 1) r^n P_n(t)$. -/
def truncatedPoissonKernel (N : ℕ) (r t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval t

lemma truncatedPoissonKernel_def :
    truncatedPoissonKernel = fun N r t ↦
      ∑ n ∈ Finset.range (N + 1), (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval t :=
  rfl

@[grind =]
lemma truncatedPoissonKernel_apply (N : ℕ) (r t : ℝ) :
    truncatedPoissonKernel N r t =
      ∑ n ∈ Finset.range (N + 1), (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval t :=
  rfl

/-- Degree-`0` truncated Poisson kernel witness: $K_0(r, t) = 1$. -/
@[simp, grind =]
theorem truncatedPoissonKernel_zero (r t : ℝ) : truncatedPoissonKernel 0 r t = 1 := by
  simp [truncatedPoissonKernel_apply]

/-- Degree-`1` truncated Poisson kernel witness: $K_1(r, t) = 1 + 3rt$. -/
@[simp, grind =]
theorem truncatedPoissonKernel_one (r t : ℝ) :
    truncatedPoissonKernel 1 r t = 1 + 3 * r * t := by
  simp only [truncatedPoissonKernel_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, one_mul, pow_zero, pow_one,
    Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.eval_one, Polynomial.eval_X]
  ring

/-- At the origin $r = 0$, the truncated Poisson kernel equals `1` for every degree `N`. -/
@[simp, grind =]
theorem truncatedPoissonKernel_zero_radius (N : ℕ) (t : ℝ) :
    truncatedPoissonKernel N 0 t = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [truncatedPoissonKernel_apply, Finset.sum_range_succ, ← truncatedPoissonKernel_apply, ih]
    simp

/-- Recurrence step `N ↦ N + 1` for `truncatedPoissonKernel`. -/
theorem truncatedPoissonKernel_succ (N : ℕ) (r t : ℝ) :
    truncatedPoissonKernel (N + 1) r t =
      truncatedPoissonKernel N r t +
        (2 * ((N : ℝ) + 1) + 1) * r ^ (N + 1) * (Polynomial.legendre (N + 1)).eval t := by
  rw [truncatedPoissonKernel_apply, Finset.sum_range_succ, ← truncatedPoissonKernel_apply]
  push_cast
  rfl

/-- Parity symmetry $K_N(r, -t) = K_N(-r, t)$ of the truncated Poisson kernel. -/
theorem truncatedPoissonKernel_neg (N : ℕ) (r t : ℝ) :
    truncatedPoissonKernel N r (-t) = truncatedPoissonKernel N (-r) t := by
  simp only [truncatedPoissonKernel_apply, Polynomial.legendre_eval_neg]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [neg_pow r n]
  ring

/-- Evaluation at $t = 1$: $K_N(r, 1) = \sum_{n=0}^N (2n + 1) r^n$. -/
theorem truncatedPoissonKernel_eval_one (N : ℕ) (r : ℝ) :
    truncatedPoissonKernel N r 1 = ∑ n ∈ Finset.range (N + 1), (2 * (n : ℝ) + 1) * r ^ n := by
  simp only [truncatedPoissonKernel_apply, Polynomial.legendre_eval_one, mul_one]

/-- Angular form of the truncated 3D Poisson kernel:
$\tilde{K}_N(r, \psi) = K_N(r, \cos \psi)$. -/
def truncatedPoissonKernelAngle (N : ℕ) (r ψ : ℝ) : ℝ :=
  truncatedPoissonKernel N r (Real.cos ψ)

lemma truncatedPoissonKernelAngle_def :
    truncatedPoissonKernelAngle = fun N r ψ ↦ truncatedPoissonKernel N r (Real.cos ψ) :=
  rfl

@[simp, grind =]
lemma truncatedPoissonKernelAngle_apply (N : ℕ) (r ψ : ℝ) :
    truncatedPoissonKernelAngle N r ψ = truncatedPoissonKernel N r (Real.cos ψ) :=
  rfl

/-- Evaluation of the angular kernel at $\psi = \pi$: $\tilde{K}_N(r, \pi) = K_N(r, -1)$. -/
theorem truncatedPoissonKernelAngle_pi (N : ℕ) (r : ℝ) :
    truncatedPoissonKernelAngle N r Real.pi = truncatedPoissonKernel N r (-1) := by
  simp only [truncatedPoissonKernelAngle_apply, Real.cos_pi]

/-- Evenness of the angular kernel in $\psi$: $\tilde{K}_N(r, -\psi) = \tilde{K}_N(r, \psi)$. -/
theorem truncatedPoissonKernelAngle_neg (N : ℕ) (r ψ : ℝ) :
    truncatedPoissonKernelAngle N r (-ψ) = truncatedPoissonKernelAngle N r ψ := by
  simp only [truncatedPoissonKernelAngle_apply, Real.cos_neg]

/-- Theoretical boundary-layer width $\delta_{\mathrm{th}}(N) = \frac{2 \ln(2(N+1))}{N+1}$. -/
def theoreticalWidth (N : ℕ) : ℝ :=
  2 * Real.log (2 * ((N : ℝ) + 1)) / ((N : ℝ) + 1)

lemma theoreticalWidth_def :
    theoreticalWidth = fun N : ℕ ↦ 2 * Real.log (2 * ((N : ℝ) + 1)) / ((N : ℝ) + 1) :=
  rfl

@[simp, grind =]
lemma theoreticalWidth_apply (N : ℕ) :
    theoreticalWidth N = 2 * Real.log (2 * ((N : ℝ) + 1)) / ((N : ℝ) + 1) :=
  rfl

/-- Theoretical positivity radius $r_N = 1 - \frac{2 \ln(2(N+1))}{N+1}$. -/
def theoreticalRadius (N : ℕ) : ℝ :=
  1 - theoreticalWidth N

lemma theoreticalRadius_def :
    theoreticalRadius = fun N : ℕ ↦ 1 - theoreticalWidth N :=
  rfl

@[simp, grind =]
lemma theoreticalRadius_apply (N : ℕ) :
    theoreticalRadius N = 1 - theoreticalWidth N :=
  rfl

/-! ### Radius positivity and logarithmic bounds for `N ≥ 4` -/

/-- Positivity of `theoreticalWidth N` for every `N : ℕ`. -/
theorem theoreticalWidth_pos (N : ℕ) : 0 < theoreticalWidth N := by
  rw [theoreticalWidth_apply]
  have harg : (1 : ℝ) < 2 * ((N : ℝ) + 1) := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  exact div_pos (mul_pos zero_lt_two (Real.log_pos harg)) (by positivity)

/-- Upper bound `theoreticalRadius N < 1` for every `N : ℕ`. -/
theorem theoreticalRadius_lt_one (N : ℕ) : theoreticalRadius N < 1 := by
  rw [theoreticalRadius_apply]
  linarith [theoreticalWidth_pos N]

/-- Exponential growth bound $2(N + 1) < e^{(N + 1)/2}$ for every $N \ge 4$. -/
theorem two_mul_succ_lt_exp_half {N : ℕ} (hN : 4 ≤ N) :
    2 * ((N : ℝ) + 1) < Real.exp (((N : ℝ) + 1) / 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hpow : (10 : ℝ) ^ 2 < (Real.exp ((4 + 1 : ℝ) / 2)) ^ 2 := by
      have hexp : (Real.exp ((4 + 1 : ℝ) / 2)) ^ 2 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        norm_num
      rw [hexp]
      have h1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (10 : ℝ) ^ 2 = 100 := by norm_num
        _ < (2.71 : ℝ) ^ 5 := by norm_num
        _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hlt := lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hpow
    linarith
  | succ k hk ih =>
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep : 2 * (((k + 1 : ℕ) : ℝ) + 1) ≤ (3 / 2 : ℝ) * (2 * ((k : ℝ) + 1)) := by
      push_cast
      linarith
    have hexp_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      have hsq : (3 / 2 : ℝ) ^ 2 < (Real.exp (1 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact lt_trans (by norm_num) Real.exp_one_gt_d9
      exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq
    have hexp_eq : Real.exp ((((k + 1 : ℕ) : ℝ) + 1) / 2) =
        Real.exp (1 / 2) * Real.exp (((k : ℝ) + 1) / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq]
    calc 2 * (((k + 1 : ℕ) : ℝ) + 1)
        ≤ (3 / 2 : ℝ) * (2 * ((k : ℝ) + 1)) := hstep
      _ < Real.exp (1 / 2) * Real.exp (((k : ℝ) + 1) / 2) :=
          mul_lt_mul' hexp_half.le ih (by positivity) (by positivity)

/-- For every $N \ge 4$, the theoretical width satisfies $\delta_{\mathrm{th}}(N) < 1$. -/
theorem theoreticalWidth_lt_one_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    theoreticalWidth N < 1 := by
  rw [theoreticalWidth_apply, div_lt_one (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
  have hlog : Real.log (2 * ((N : ℝ) + 1)) < ((N : ℝ) + 1) / 2 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (two_mul_succ_lt_exp_half hN)
  linarith

/-- For every $N \ge 4$, the theoretical radius is strictly positive: $0 < r_N$. -/
theorem theoreticalRadius_pos_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    0 < theoreticalRadius N := by
  rw [theoreticalRadius_apply]
  linarith [theoreticalWidth_lt_one_of_four_le hN]

/-- For every $N \ge 4$, $2 < \ln(2(N + 1))$. -/
theorem two_lt_log_two_mul_succ {N : ℕ} (hN : 4 ≤ N) :
    2 < Real.log (2 * ((N : ℝ) + 1)) := by
  rw [Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1))]
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  calc Real.exp 2 = (Real.exp 1) ^ 2 := hexp2
    _ < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    _ < 10 := by norm_num
    _ ≤ 2 * ((N : ℝ) + 1) := by linarith

/-! ### Exact Bonnet/Abel identity and generating-series tail bound -/

/-- Exact Bonnet/Abel identity for the truncated 3D Poisson kernel:
$$(1 - 2rt + r^2) K_N(r, t) = (1 - r^2) \sum_{n=0}^N r^n P_n(t)
  - 2(N + 1) r^{N+1} (P_{N+1}(t) - r P_N(t)).$$ -/
theorem one_sub_two_mul_add_sq_mul_truncatedPoissonKernel (N : ℕ) (r t : ℝ) :
    (1 - 2 * r * t + r ^ 2) * truncatedPoissonKernel N r t =
      (1 - r ^ 2) * (∑ n ∈ Finset.range (N + 1), r ^ n * (Polynomial.legendre n).eval t) -
        2 * ((N : ℝ) + 1) * r ^ (N + 1) *
          ((Polynomial.legendre (N + 1)).eval t - r * (Polynomial.legendre N).eval t) := by
  induction N with
  | zero =>
    simp [truncatedPoissonKernel_zero]
    ring
  | succ N ih =>
    rw [truncatedPoissonKernel_succ, mul_add, ih,
      show ∑ n ∈ Finset.range (N + 1 + 1), r ^ n * (Polynomial.legendre n).eval t =
          (∑ n ∈ Finset.range (N + 1), r ^ n * (Polynomial.legendre n).eval t) +
            r ^ (N + 1) * (Polynomial.legendre (N + 1)).eval t from
        Finset.sum_range_succ _ (N + 1),
      mul_add]
    have hrec := congr_arg (Polynomial.eval t) (Polynomial.legendre_three_term_recurrence N)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hrec
    push_cast
    linear_combination 2 * r ^ (N + 2) * hrec

/-- Generating-series tail rewrite for $|r| < 1$ and $t \in [-1, 1]$:
$$\sum_{n=0}^N r^n P_n(t) = (1 - 2rt + r^2)^{-1/2} - \sum_{k=0}^\infty r^{N+1+k} P_{N+1+k}(t).$$ -/
theorem sum_pow_mul_legendre_eq_inv_sqrt_sub_tsum {N : ℕ} {r t : ℝ}
    (hrabs : |r| < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ n ∈ Finset.range (N + 1), r ^ n * (Polynomial.legendre n).eval t) =
      (Real.sqrt (1 - 2 * r * t + r ^ 2))⁻¹ -
        ∑' k : ℕ, r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t := by
  have hsum := Polynomial.summable_pow_mul_legendre hrabs ht
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  simp_rw [Nat.add_comm _ (N + 1)] at hsplit
  rw [Polynomial.tsum_pow_mul_legendre hrabs ht] at hsplit
  linarith

private lemma tsum_pow_mul_legendre_tail_le (N : ℕ) {r t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' k : ℕ, r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t) ≤
      r ^ (N + 1) * (1 - r)⁻¹ := by
  have hrabs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hsum : Summable fun n : ℕ ↦ r ^ n * (Polynomial.legendre n).eval t :=
    Polynomial.summable_pow_mul_legendre hrabs ht
  have htail_sum :
      Summable fun k : ℕ ↦ r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t := by
    have h := (summable_nat_add_iff (N + 1)).mpr hsum
    simpa only [Nat.add_comm _ (N + 1)] using h
  have hgeom_base : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0 hr1
  have hgeom : Summable fun k : ℕ ↦ r ^ (N + 1) * r ^ k := hgeom_base.mul_left (r ^ (N + 1))
  calc (∑' k : ℕ, r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t)
      ≤ ∑' k : ℕ, r ^ (N + 1) * r ^ k := by
        refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hgeom
        have hP : (Polynomial.legendre (N + 1 + k)).eval t ≤ 1 :=
          (abs_le.mp (Polynomial.abs_legendre_eval_le_one (N + 1 + k) ht)).2
        calc r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t
            ≤ r ^ (N + 1 + k) * 1 := mul_le_mul_of_nonneg_left hP (pow_nonneg hr0 _)
          _ = r ^ (N + 1) * r ^ k := by rw [mul_one, pow_add]
    _ = r ^ (N + 1) * ∑' k : ℕ, r ^ k := tsum_mul_left
    _ = r ^ (N + 1) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]

/-- Elementary lower bound via the generating-series tail and $|P_n(t)| \le 1$:
for every $N \in \mathbb{N}$, $0 \le r < 1$, and $t \in [-1, 1]$,
$$(1 - r) - (2N + 3)(1 + r) r^{N+1} \le (1 - 2rt + r^2) K_N(r, t).$$ -/
theorem le_one_sub_two_mul_add_sq_mul_truncatedPoissonKernel (N : ℕ) {r t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - r) - (2 * (N : ℝ) + 3) * (1 + r) * r ^ (N + 1) ≤
      (1 - 2 * r * t + r ^ 2) * truncatedPoissonKernel N r t := by
  have hrabs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    exact mul_nonneg (by linarith only [hr1]) (by linarith only [hr0])
  have htail_le := tsum_pow_mul_legendre_tail_le N hr0 hr1 ht
  have htail_mul :
      (1 - r ^ 2) * (∑' k : ℕ, r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t) ≤
        (1 + r) * r ^ (N + 1) := by
    have h1 := mul_le_mul_of_nonneg_left htail_le h1r2_nn
    have h1mr : 1 - r ≠ 0 := by linarith only [hr1]
    have heq : (1 - r ^ 2) * (r ^ (N + 1) * (1 - r)⁻¹) = (1 + r) * r ^ (N + 1) := by
      calc (1 - r ^ 2) * (r ^ (N + 1) * (1 - r)⁻¹)
          = (1 + r) * r ^ (N + 1) * ((1 - r) * (1 - r)⁻¹) := by ring
        _ = (1 + r) * r ^ (N + 1) * 1 := by rw [mul_inv_cancel₀ h1mr]
        _ = (1 + r) * r ^ (N + 1) := mul_one _
    exact h1.trans_eq heq
  have hq_pos : 0 < 1 - 2 * r * t + r ^ 2 := by
    have hrt : r * t ≤ r := mul_le_of_le_one_right hr0 ht.2
    have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
    linarith only [hrt, hsq, show (1 - r) ^ 2 = 1 - 2 * r + r ^ 2 by ring]
  have hq_le : 1 - 2 * r * t + r ^ 2 ≤ (1 + r) ^ 2 := by
    have hrt : -r ≤ r * t := by
      simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left ht.1 hr0
    linarith only [hrt, show (1 + r) ^ 2 = 1 + 2 * r + r ^ 2 by ring]
  have hsqrt_le : Real.sqrt (1 - 2 * r * t + r ^ 2) ≤ 1 + r := by
    calc Real.sqrt (1 - 2 * r * t + r ^ 2)
        ≤ Real.sqrt ((1 + r) ^ 2) := Real.sqrt_le_sqrt hq_le
      _ = 1 + r := Real.sqrt_sq (by linarith only [hr0])
  have hinv_le : (1 + r)⁻¹ ≤ (Real.sqrt (1 - 2 * r * t + r ^ 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hq_pos) hsqrt_le
  have hmain_term :
      1 - r ≤ (1 - r ^ 2) * (Real.sqrt (1 - 2 * r * t + r ^ 2))⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le h1r2_nn
    have h1pr : 1 + r ≠ 0 := by linarith only [hr0]
    have heq : (1 - r ^ 2) * (1 + r)⁻¹ = 1 - r := by
      calc (1 - r ^ 2) * (1 + r)⁻¹
          = (1 - r) * ((1 + r) * (1 + r)⁻¹) := by ring
        _ = (1 - r) * 1 := by rw [mul_inv_cancel₀ h1pr]
        _ = 1 - r := mul_one _
    exact heq.symm.trans_le h1
  have hdiff_le :
      (Polynomial.legendre (N + 1)).eval t - r * (Polynomial.legendre N).eval t ≤ 1 + r := by
    have hP1 : (Polynomial.legendre (N + 1)).eval t ≤ 1 :=
      (abs_le.mp (Polynomial.abs_legendre_eval_le_one (N + 1) ht)).2
    have hP0 : -(Polynomial.legendre N).eval t ≤ 1 :=
      neg_le.mp (abs_le.mp (Polynomial.abs_legendre_eval_le_one N ht)).1
    have hrP0 : -(r * (Polynomial.legendre N).eval t) ≤ r := by
      simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hP0 hr0
    linarith only [hP1, hrP0]
  have hrem_mul :
      2 * ((N : ℝ) + 1) * r ^ (N + 1) *
          ((Polynomial.legendre (N + 1)).eval t - r * (Polynomial.legendre N).eval t) ≤
        2 * ((N : ℝ) + 1) * (1 + r) * r ^ (N + 1) := by
    have hcoeff : 0 ≤ 2 * ((N : ℝ) + 1) * r ^ (N + 1) := by positivity
    calc 2 * ((N : ℝ) + 1) * r ^ (N + 1) *
            ((Polynomial.legendre (N + 1)).eval t - r * (Polynomial.legendre N).eval t)
        ≤ 2 * ((N : ℝ) + 1) * r ^ (N + 1) * (1 + r) :=
          mul_le_mul_of_nonneg_left hdiff_le hcoeff
      _ = 2 * ((N : ℝ) + 1) * (1 + r) * r ^ (N + 1) := by ring
  rw [one_sub_two_mul_add_sq_mul_truncatedPoissonKernel,
    sum_pow_mul_legendre_eq_inv_sqrt_sub_tsum hrabs ht, mul_sub]
  have hcomb := sub_le_sub (sub_le_sub hmain_term htail_mul) hrem_mul
  calc (1 - r) - (2 * (N : ℝ) + 3) * (1 + r) * r ^ (N + 1)
      = (1 - r) - (1 + r) * r ^ (N + 1) - 2 * ((N : ℝ) + 1) * (1 + r) * r ^ (N + 1) := by ring
    _ ≤ (1 - r ^ 2) * (Real.sqrt (1 - 2 * r * t + r ^ 2))⁻¹ -
          (1 - r ^ 2) *
            (∑' k : ℕ, r ^ (N + 1 + k) * (Polynomial.legendre (N + 1 + k)).eval t) -
          2 * ((N : ℝ) + 1) * r ^ (N + 1) *
            ((Polynomial.legendre (N + 1)).eval t - r * (Polynomial.legendre N).eval t) :=
        hcomb

/-! ### Main positivity theorem (`thm:main`) -/

/-- Strict positivity of the elementary lower bound on $[0, r_N]$ for every $N \ge 4$. -/
theorem one_sub_sub_mul_pow_pos_of_le_theoreticalRadius {N : ℕ} (hN : 4 ≤ N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ theoreticalRadius N) :
    0 < (1 - r) - (2 * (N : ℝ) + 3) * (1 + r) * r ^ (N + 1) := by
  set rN : ℝ := theoreticalRadius N
  have hrN_pos : 0 < rN := theoreticalRadius_pos_of_four_le hN
  have hrN_lt : rN < 1 := theoreticalRadius_lt_one N
  have hmono :
      (1 - rN) - (2 * (N : ℝ) + 3) * (1 + rN) * rN ^ (N + 1) ≤
        (1 - r) - (2 * (N : ℝ) + 3) * (1 + r) * r ^ (N + 1) := by
    have h1 : 1 - rN ≤ 1 - r := by linarith
    have h2 : (2 * (N : ℝ) + 3) * (1 + r) * r ^ (N + 1) ≤
        (2 * (N : ℝ) + 3) * (1 + rN) * rN ^ (N + 1) := by
      have hadd : 1 + r ≤ 1 + rN := by linarith
      have hpow : r ^ (N + 1) ≤ rN ^ (N + 1) := pow_le_pow_left₀ hr0 hr (N + 1)
      have hcoeff : 0 ≤ 2 * (N : ℝ) + 3 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hadd hcoeff) hpow
        (pow_nonneg hr0 _) (by positivity)
    linarith
  have hexp_le : rN ≤ Real.exp (-theoreticalWidth N) := by
    rw [show rN = -theoreticalWidth N + 1 by simp [rN, theoreticalRadius_apply]; ring]
    exact Real.add_one_le_exp (-theoreticalWidth N)
  have hrN_pow : rN ^ (N + 1) ≤ (4 * ((N : ℝ) + 1) ^ 2)⁻¹ := by
    have h1 : rN ^ (N + 1) ≤ (Real.exp (-theoreticalWidth N)) ^ (N + 1) :=
      pow_le_pow_left₀ hrN_pos.le hexp_le (N + 1)
    have hx_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (Real.exp (-theoreticalWidth N)) ^ (N + 1) = (4 * ((N : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, mul_neg]
      have harg : -(((N + 1 : ℕ) : ℝ) * theoreticalWidth N) =
          -(2 * Real.log (2 * ((N : ℝ) + 1))) := by
        rw [theoreticalWidth_apply]
        push_cast
        field_simp [hx_pos.ne']
      rw [harg, Real.exp_neg,
        show (2 : ℝ) * Real.log (2 * ((N : ℝ) + 1)) =
            ((2 : ℕ) : ℝ) * Real.log (2 * ((N : ℝ) + 1)) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
      congr 1
      ring
    exact h1.trans_eq h2
  have hbound :
      (2 * (N : ℝ) + 3) * (1 + rN) * rN ^ (N + 1) ≤ 5 / (4 * ((N : ℝ) + 1)) := by
    have hx_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (2 * (N : ℝ) + 3) * (1 + rN) ≤ 5 * ((N : ℝ) + 1) := by
      have h2 : 1 + rN ≤ 2 := by linarith
      calc (2 * (N : ℝ) + 3) * (1 + rN) ≤ (2 * (N : ℝ) + 3) * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 5 * ((N : ℝ) + 1) := by linarith
    have h2 : (2 * (N : ℝ) + 3) * (1 + rN) * rN ^ (N + 1) ≤
        5 * ((N : ℝ) + 1) * (4 * ((N : ℝ) + 1) ^ 2)⁻¹ :=
      mul_le_mul h1 hrN_pow (pow_nonneg hrN_pos.le _) (by positivity)
    have h3 : 5 * ((N : ℝ) + 1) * (4 * ((N : ℝ) + 1) ^ 2)⁻¹ = 5 / (4 * ((N : ℝ) + 1)) := by
      field_simp [hx_pos.ne']
    exact h2.trans_eq h3
  have hwidth_gt : 5 / (4 * ((N : ℝ) + 1)) < 1 - rN := by
    have hx_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlog := two_lt_log_two_mul_succ hN
    rw [show 1 - rN = theoreticalWidth N by simp [rN, theoreticalRadius_apply],
      theoreticalWidth_apply, div_lt_div_iff₀ (by positivity) hx_pos]
    nlinarith
  linarith

/-- **Main positivity theorem** (`thm:main`, unconditional form):
for every $N \ge 4$, $0 \le r \le r_N$, and $t \in [-1, 1]$, the truncated 3D Poisson kernel is
strictly positive: $0 < K_N(r, t)$. -/
theorem truncatedPoissonKernel_pos_of_le_theoreticalRadius {N : ℕ} {r t : ℝ}
    (hN : 4 ≤ N) (hr0 : 0 ≤ r) (hr : r ≤ theoreticalRadius N)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < truncatedPoissonKernel N r t := by
  have hr1 : r < 1 := hr.trans_lt (theoreticalRadius_lt_one N)
  have hq_pos : 0 < 1 - 2 * r * t + r ^ 2 := by
    have hrt : r * t ≤ r := mul_le_of_le_one_right hr0 ht.2
    nlinarith [sq_pos_of_pos (show 0 < 1 - r by linarith)]
  have hlb_pos := one_sub_sub_mul_pow_pos_of_le_theoreticalRadius hN hr0 hr
  have hlb := le_one_sub_two_mul_add_sq_mul_truncatedPoissonKernel N hr0 hr1 ht
  exact pos_of_mul_pos_right (hlb_pos.trans_le hlb) hq_pos.le

/-- Angular form of `truncatedPoissonKernel_pos_of_le_theoreticalRadius`: for every $N \ge 4$,
$0 \le r \le r_N$, and $\psi \in \mathbb{R}$, $0 \le \tilde{K}_N(r, \psi)$. -/
theorem truncatedPoissonKernelAngle_nonneg {N : ℕ} {r : ℝ}
    (hN : 4 ≤ N) (hr0 : 0 ≤ r) (hr : r ≤ theoreticalRadius N) (ψ : ℝ) :
    0 ≤ truncatedPoissonKernelAngle N r ψ :=
  (truncatedPoissonKernel_pos_of_le_theoreticalRadius hN hr0 hr
    ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩).le

/-- Exact statement of Theorem `thm:main` in `arXiv:2610.13793`: for every odd $N \ge 4$,
$0 \le r \le r_N$, and $\psi \in [0, \pi]$, $\tilde{K}_N(r, \psi) \ge 0$. -/
theorem truncatedPoissonKernelAngle_nonneg_of_odd {N : ℕ} {r ψ : ℝ}
    (hN : 4 ≤ N) (hodd : Odd N) (hr0 : 0 ≤ r) (hr : r ≤ theoreticalRadius N)
    (hψ : ψ ∈ Set.Icc 0 Real.pi) :
    0 ≤ truncatedPoissonKernelAngle N r ψ := by
  obtain ⟨k, rfl⟩ := hodd
  have hcos : Real.cos ψ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← Real.cos_pi, ← Real.cos_zero]
    exact ⟨Real.strictAntiOn_cos.antitoneOn hψ ⟨Real.pi_pos.le, le_rfl⟩ hψ.2,
      Real.strictAntiOn_cos.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hψ hψ.1⟩
  exact (truncatedPoissonKernel_pos_of_le_theoreticalRadius hN hr0 hr hcos).le

/-! ### Antipodal closed form and Lambert $W$ threshold estimate -/

/-- Antipodal closed form of the truncated Poisson kernel at $t = -1$ for odd $N$:
$$\frac{1 - r - (2N + 3) r^{N+1} - (2N + 1) r^{N+2}}{(1 + r)^2}.$$ -/
def antipodalClosedForm (N : ℕ) (r : ℝ) : ℝ :=
  (1 - r - (2 * (N : ℝ) + 3) * r ^ (N + 1) - (2 * (N : ℝ) + 1) * r ^ (N + 2)) / (1 + r) ^ 2

lemma antipodalClosedForm_def :
    antipodalClosedForm = fun (N : ℕ) (r : ℝ) ↦
      (1 - r - (2 * (N : ℝ) + 3) * r ^ (N + 1) - (2 * (N : ℝ) + 1) * r ^ (N + 2)) /
        (1 + r) ^ 2 :=
  rfl

@[simp, grind =]
lemma antipodalClosedForm_apply (N : ℕ) (r : ℝ) :
    antipodalClosedForm N r =
      (1 - r - (2 * (N : ℝ) + 3) * r ^ (N + 1) - (2 * (N : ℝ) + 1) * r ^ (N + 2)) /
        (1 + r) ^ 2 :=
  rfl

/-- Polynomial identity for $(1 + r)^2 K_N(r, -1)$ valid for every `N : ℕ`. -/
theorem one_add_sq_mul_truncatedPoissonKernel_neg_one (N : ℕ) (r : ℝ) :
    (1 + r) ^ 2 * truncatedPoissonKernel N r (-1) =
      1 - r + (-1 : ℝ) ^ N * (2 * (N : ℝ) + 3) * r ^ (N + 1) +
        (-1 : ℝ) ^ N * (2 * (N : ℝ) + 1) * r ^ (N + 2) := by
  induction N with
  | zero =>
    simp [truncatedPoissonKernel_zero]
    ring
  | succ N ih =>
    rw [truncatedPoissonKernel_succ, Polynomial.legendre_eval_neg_one, mul_add, ih]
    rw [pow_succ (-1 : ℝ) N]
    push_cast
    ring

/-- Closed form of $K_N(r, -1)$ for odd `N` and `r ≠ -1`:
$K_N(r, -1) = \text{antipodalClosedForm } N r$. -/
theorem truncatedPoissonKernel_neg_one_of_odd {N : ℕ} {r : ℝ}
    (hodd : Odd N) (hr : r ≠ -1) :
    truncatedPoissonKernel N r (-1) = antipodalClosedForm N r := by
  have h1pr : 1 + r ≠ 0 := fun h ↦ hr (by linarith)
  have hsq : (1 + r) ^ 2 ≠ 0 := pow_ne_zero 2 h1pr
  have hid := one_add_sq_mul_truncatedPoissonKernel_neg_one N r
  rw [Odd.neg_one_pow hodd] at hid
  rw [antipodalClosedForm_apply, eq_div_iff hsq]
  linarith

/-- Comparison between the Lambert $W$ threshold width and `theoreticalWidth`:
$W_0(4(N+1)^2) / (N + 1) \le \delta_{\mathrm{th}}(N)$. -/
theorem lambertW_four_sq_div_le_theoreticalWidth (N : ℕ) :
    Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) / ((N : ℝ) + 1) ≤ theoreticalWidth N := by
  have hx_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hexp_le : Real.exp 1 ≤ 4 * ((N : ℝ) + 1) ^ 2 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hW : Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) ≤ 2 * Real.log (2 * ((N : ℝ) + 1)) := by
    calc Real.lambertW (4 * ((N : ℝ) + 1) ^ 2)
        ≤ Real.log (4 * ((N : ℝ) + 1) ^ 2) := Real.lambertW_le_log hexp_le
      _ = Real.log ((2 * ((N : ℝ) + 1)) ^ 2) := by congr 1; ring
      _ = 2 * Real.log (2 * ((N : ℝ) + 1)) := by rw [Real.log_pow]; norm_num
  rw [theoreticalWidth_apply]
  exact div_le_div_of_nonneg_right hW hx_pos.le

/-- Comparison between `theoreticalRadius N` and the Lambert $W$ antipodal radius bound. -/
theorem theoreticalRadius_le_one_sub_lambertW_four_sq (N : ℕ) :
    theoreticalRadius N ≤ 1 - Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) / ((N : ℝ) + 1) := by
  rw [theoreticalRadius_apply]
  linarith [lambertW_four_sq_div_le_theoreticalWidth N]

/-- Lambert $W$ threshold estimate (`main.tex` lines 496–511): for every $N \in \mathbb{N}$ and
$0 \le r \le 1 - W_0(4(N+1)^2)/(N+1)$, $1 - r - 4(N+1) r^{N+1} \ge 0$. -/
theorem lambertW_four_sq_threshold {N : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 - Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) / ((N : ℝ) + 1)) :
    0 ≤ 1 - r - 4 * ((N : ℝ) + 1) * r ^ (N + 1) := by
  set x : ℝ := (N : ℝ) + 1
  have hx_pos : 0 < x := by positivity
  set yTilde : ℝ := Real.lambertW (4 * x ^ 2) / x
  have h4x2_pos : 0 < 4 * x ^ 2 := by positivity
  have hW_ge : -Real.exp (-1) ≤ 4 * x ^ 2 := by
    linarith [Real.exp_pos (-1)]
  have hW_pos : 0 < Real.lambertW (4 * x ^ 2) := Real.lambertW_pos h4x2_pos
  have hyTilde_pos : 0 < yTilde := div_pos hW_pos hx_pos
  have hyTilde_le_one : yTilde ≤ 1 := by linarith
  have h1_sub_nn : 0 ≤ 1 - yTilde := by linarith
  have hmul_exp : yTilde = 4 * x * Real.exp (-(x * yTilde)) := by
    have hw := Real.lambertW_mul_exp hW_ge
    have hxW : x * yTilde = Real.lambertW (4 * x ^ 2) := by
      dsimp [yTilde]
      field_simp [hx_pos.ne']
    rw [hxW, Real.exp_neg]
    have hexp_ne : Real.exp (Real.lambertW (4 * x ^ 2)) ≠ 0 := Real.exp_ne_zero _
    rw [eq_mul_inv_iff_mul_eq₀ hexp_ne]
    calc yTilde * Real.exp (Real.lambertW (4 * x ^ 2))
        = (Real.lambertW (4 * x ^ 2) * Real.exp (Real.lambertW (4 * x ^ 2))) / x := by
          dsimp [yTilde]; ring
      _ = (4 * x ^ 2) / x := by rw [hw]
      _ = 4 * x := by field_simp [hx_pos.ne']
  have hpow_le : r ^ (N + 1) ≤ (1 - yTilde) ^ (N + 1) :=
    pow_le_pow_left₀ hr0 hr (N + 1)
  have hexp_bound : (1 - yTilde) ^ (N + 1) ≤ Real.exp (-(x * yTilde)) := by
    have h1 : 1 - yTilde ≤ Real.exp (-yTilde) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-yTilde)
    calc (1 - yTilde) ^ (N + 1)
        ≤ (Real.exp (-yTilde)) ^ (N + 1) := pow_le_pow_left₀ h1_sub_nn h1 (N + 1)
      _ = Real.exp (-(x * yTilde)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [x]
          push_cast
          ring
  have h4x_bound : 4 * x * r ^ (N + 1) ≤ yTilde := by
    calc 4 * x * r ^ (N + 1)
        ≤ 4 * x * (1 - yTilde) ^ (N + 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ 4 * x * Real.exp (-(x * yTilde)) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = yTilde := hmul_exp.symm
  linarith

/-- Strict positivity of `antipodalClosedForm N r` on $[0, 1 - W_0(4(N+1)^2)/(N+1)]$. -/
theorem antipodalClosedForm_pos_of_le_lambertW_threshold {N : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 - Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) / ((N : ℝ) + 1)) :
    0 < antipodalClosedForm N r := by
  have hx_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hW_pos : 0 < Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) :=
    Real.lambertW_pos (by positivity)
  have hdiv_pos : 0 < Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) / ((N : ℝ) + 1) :=
    div_pos hW_pos hx_pos
  have hr1 : r < 1 := by linarith
  have hden_pos : 0 < (1 + r) ^ 2 := sq_pos_of_pos (by linarith)
  have hnum_pos :
      0 < 1 - r - (2 * (N : ℝ) + 3) * r ^ (N + 1) - (2 * (N : ℝ) + 1) * r ^ (N + 2) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp
    · have hpow_lt : r ^ (N + 2) < r ^ (N + 1) := by
        rw [pow_succ]
        exact mul_lt_of_lt_one_right (pow_pos hr_pos _) hr1
      have hterm_lt : (2 * (N : ℝ) + 1) * r ^ (N + 2) < (2 * (N : ℝ) + 1) * r ^ (N + 1) :=
        mul_lt_mul_of_pos_left hpow_lt (by positivity)
      have hthr := lambertW_four_sq_threshold hr0 hr
      linarith
  rw [antipodalClosedForm_apply]
  exact div_pos hnum_pos hden_pos

/-- Strict positivity of $K_N(r, -1)$ for odd $N$ on the Lambert $W$ threshold interval
$[0, 1 - W_0(4(N+1)^2)/(N+1)]$. -/
theorem truncatedPoissonKernel_neg_one_pos_of_odd_of_le_lambertW_threshold {N : ℕ} {r : ℝ}
    (hodd : Odd N) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - Real.lambertW (4 * ((N : ℝ) + 1) ^ 2) / ((N : ℝ) + 1)) :
    0 < truncatedPoissonKernel N r (-1) := by
  have hr_ne : r ≠ -1 := by linarith
  rw [truncatedPoissonKernel_neg_one_of_odd hodd hr_ne]
  exact antipodalClosedForm_pos_of_le_lambertW_threshold hr0 hr

/-! ### Sanity and sharpness witnesses -/

/-- Positive benchmark witness: $0 < K_5(r_5, -1)$. -/
theorem truncatedPoissonKernel_five_theoreticalRadius_neg_one_pos :
    0 < truncatedPoissonKernel 5 (theoreticalRadius 5) (-1) :=
  truncatedPoissonKernel_pos_of_le_theoreticalRadius (by norm_num)
    (theoreticalRadius_pos_of_four_le (by norm_num)).le le_rfl ⟨by norm_num, by norm_num⟩

/-- Boundary oscillation witness: for $N = 1$ and $r = 1/2$, $K_1(1/2, -1) < 0$. -/
theorem truncatedPoissonKernel_one_half_neg_one_neg :
    truncatedPoissonKernel 1 (1 / 2) (-1) < 0 := by
  rw [truncatedPoissonKernel_one]
  norm_num

/-- Degree-threshold sharpness witness: for $N = 3$, the theoretical radius is negative. -/
theorem theoreticalRadius_three_neg : theoreticalRadius 3 < 0 := by
  rw [theoreticalRadius_apply, theoreticalWidth_apply]
  have hlog : 2 < Real.log (2 * ((3 : ℝ) + 1)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 2 = (Real.exp 1) ^ 2 := hexp2
      _ < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ < 2 * ((3 : ℝ) + 1) := by norm_num
  have hdiv : (1 : ℝ) < 2 * Real.log (2 * (((3 : ℕ) : ℝ) + 1)) / (((3 : ℕ) : ℝ) + 1) := by
    rw [one_lt_div (by norm_num)]
    norm_num at hlog ⊢
    linarith
  linarith

end Papers.arxiv_2610_13793

end
