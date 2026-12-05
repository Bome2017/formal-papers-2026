module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   k-free Dirichlet series and its analytical continuation", arXiv:2603.22775,
   https://arxiv.org/abs/2603.22775v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_22775.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.Positivity
import Papers.arxiv_2603_22775.AnalyticContinuation

/-!
# Formal Counterexamples for Source Discrepancies

This module establishes unconditional counterexamples (under standard Lean axioms) to three
erroneous claims in `arXiv:2603.22775v1`:

1. **Radius of convergence of the Laurent series around $s = 1$ (Section 1, Eq. (4))**:
   the paper asserts that the regular part of $\zeta(s)/\zeta(ks)$ is analytic on the open disk
   $|s - 1| < 1 + 2/k$. In fact, nontrivial zeros of $\zeta$ produce poles of $\zeta(s)/\zeta(ks)$
   in $\Re(s) > 0$ of the form $\rho_0 / k^m$ ($m \ge 1$), which lie strictly inside
   $|s - 1| < 1 + 2/k$ for all sufficiently large $k$.
2. **Error term $O(1/x)$ in the $k$-free harmonic sum (Section 1, Eqs. (10) and (12))**:
   for every $k \ge 2$ and every constant $c \in \mathbb{R}$,
   $\sum_{n \le x} \mu^{(k)}(n)/n - c - \zeta(k)^{-1}\log x$ cannot be $O(1/x)$ as $x \to \infty$,
   because such an estimate would force $Q_k(x) - x/\zeta(k) = O(\log x)$, contradicting the
   existence of a pole of $\zeta(s)/\zeta(ks)$ in $\Re(s) > 0$.
3. **Missing minus sign in the exponent of Eq. (53) (Section 4)**:
   the literal expression $(1 - 1/k) x^{1 - 1/k} \sum_{n \le x} \mu^{(k)}(n)/n^{1/k}$ diverges to
   $+\infty$ as $x \to \infty$ rather than converging to $1/\zeta(k)$.

## Main declarations

- `Papers.arxiv_2603_22775.exists_pole_kFreeZetaRatio_pos_re`: existence of a pole of
  $\zeta(s)/\zeta(ks)$ in $\Re(s) > 0$ of the form $\rho_0 / k^m$ ($m \ge 1$).
- `Papers.arxiv_2603_22775.exists_not_continuousOn_kFreeRegularPart_ball` and
  `Papers.arxiv_2603_22775.exists_not_analyticOnNhd_kFreeRegularPart_ball`: counterexample to
  analyticity of `kFreeRegularPart k` on `Metric.ball 1 (1 + 2 / k)` for all large $k$.
- `Papers.arxiv_2603_22775.not_kFreePartialLogSum_zero_sub_isBigO_inv`,
  `Papers.arxiv_2603_22775.not_eq12_isBigO_inv`, and
  `Papers.arxiv_2603_22775.not_eq10_isBigO_inv`: refutation of the $O(1/x)$ error term for
  every $k \ge 2$ and every constant $c$.
- `Papers.arxiv_2603_22775.tendsto_eq53_literal_atTop` and
  `Papers.arxiv_2603_22775.not_tendsto_eq53_literal`: divergence of the literal Eq. (53) limit.

## Source correspondence

- `k_free_mu_v1_22mar26_final2.tex`:
  - Section 1, line 66 (radius of convergence $R = 1 + 2/k$).
  - Section 1, Eqs. (10) and (12) ($O(1/x)$ error term).
  - Section 4, Eq. (53) (missing minus sign in $x^{1 - 1/k}$).
-/

public section

namespace Papers.arxiv_2603_22775

open Filter Finset MeasureTheory PaperLib
open scoped ArithmeticFunction Topology

/-! ### Shared Core Lemma: Poles of $\zeta(s)/\zeta(ks)$ in $\Re(s) > 0$ -/

private lemma natCast_pow_ne_zero {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : ((k : ℂ) ^ m) ≠ 0 :=
  pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))

private lemma div_natCast_pow_re (z : ℂ) (k m : ℕ) :
    (z / (k : ℂ) ^ m).re = z.re / (k : ℝ) ^ m := by
  have hcast : ((k : ℂ) ^ m) = (((k : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_re]

private lemma div_natCast_pow_im (z : ℂ) (k m : ℕ) :
    (z / (k : ℂ) ^ m).im = z.im / (k : ℝ) ^ m := by
  have hcast : ((k : ℂ) ^ m) = (((k : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_im]

/-- For every $k \ge 2$, $\zeta(s)/\zeta(ks)$ admits a pole $s_0$ in the open right half-plane
$\Re(s) > 0$ of the form $s_0 = \rho_0 / k^m$ ($m \ge 1$), where $\rho_0$ is the lowest critical
line zero of $\zeta$, satisfying $\zeta(ks_0) = 0$ and $\zeta(s_0) \ne 0$. -/
theorem exists_pole_kFreeZetaRatio_pos_re {k : ℕ} (hk : 2 ≤ k) :
    ∃ s₀ : ℂ, 0 < s₀.re ∧ s₀ ≠ 1 ∧ s₀ ≠ 1 / (k : ℂ) ∧
      riemannZeta ((k : ℂ) * s₀) = 0 ∧ riemannZeta s₀ ≠ 0 ∧
      ∃ m : ℕ, 1 ≤ m ∧ s₀ = riemannZetaCriticalLineZero 0 / (k : ℂ) ^ m := by
  classical
  let ρ : ℂ := riemannZetaCriticalLineZero 0
  let w : ℕ → ℂ := fun m ↦ ρ / (k : ℂ) ^ m
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hw_tendsto : Tendsto w atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv_lt1 : (1 : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hk_gt1
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1).const_mul ‖ρ‖
    rw [mul_zero] at hpow
    refine hpow.congr fun m ↦ ?_
    dsimp only [w]
    rw [norm_div, norm_pow, Complex.norm_natCast, one_div, inv_pow, div_eq_mul_inv]
  have hcont0 : ContinuousAt riemannZeta 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).continuousAt
  have hζ0_ne : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  have hev_ne : ∀ᶠ m in atTop, riemannZeta (w m) ≠ 0 :=
    (hcont0.tendsto.comp hw_tendsto).eventually (isOpen_ne.mem_nhds hζ0_ne)
  have hex : ∃ m : ℕ, riemannZeta (w m) ≠ 0 := hev_ne.exists
  let M : ℕ := Nat.find hex
  have hM_spec : riemannZeta (w M) ≠ 0 := Nat.find_spec hex
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    have hw0 : w M = ρ := by simp [w, hMeq]
    rw [hw0] at hM_spec
    exact hM_spec (riemannZeta_criticalLineZero_eq_zero 0)
  have hM_prev : riemannZeta (w (M - 1)) = 0 := by
    have hlt : M - 1 < M := by omega
    by_contra hne
    exact Nat.find_min hex hlt hne
  let s₀ : ℂ := w M
  have hk_mul : (k : ℂ) * s₀ = w (M - 1) := by
    have hpow : (k : ℂ) ^ M = (k : ℂ) * (k : ℂ) ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [s₀, w]
    rw [hpow, mul_div_assoc', mul_div_mul_left _ _ hk0]
  have hs₀_re : s₀.re = (1 / 2 : ℝ) / (k : ℝ) ^ M := by
    dsimp only [s₀, w]
    rw [div_natCast_pow_re, riemannZetaCriticalLineZero_re]
  have hs₀_im : s₀.im = riemannZetaCriticalLineOrdinate 0 / (k : ℝ) ^ M := by
    dsimp only [s₀, w]
    rw [div_natCast_pow_im, riemannZetaCriticalLineZero_im]
  have hre_pos : 0 < s₀.re := by
    rw [hs₀_re]
    positivity
  have hre_lt1 : s₀.re < 1 := by
    rw [hs₀_re]
    have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ M := one_le_pow₀ hk_gt1.le
    have hdiv_le : (1 / 2 : ℝ) / (k : ℝ) ^ M ≤ 1 / 2 :=
      div_le_self (by norm_num) hpow_ge1
    linarith
  have hs₀_ne_one : s₀ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hre_lt1
    linarith
  have him_pos : 0 < s₀.im := by
    rw [hs₀_im]
    exact div_pos (riemannZetaCriticalLineOrdinate_pos 0) (pow_pos hk_pos M)
  have hs₀_ne_inv : s₀ ≠ 1 / (k : ℂ) := by
    intro h
    have him := congrArg Complex.im h
    have h1k_im : (1 / (k : ℂ)).im = 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_im]
    rw [h1k_im] at him
    linarith
  refine ⟨s₀, hre_pos, hs₀_ne_one, hs₀_ne_inv, ?_, hM_spec, M, hM_pos, rfl⟩
  rw [hk_mul]
  exact hM_prev

/-! ### Erratum 1: Radius of Convergence $R = 1 + 2/k$ (Section 1, line 66) -/

private lemma eventually_riemannZeta_mul_ne_zero_of_im_pos {k : ℕ} (hk : 2 ≤ k) {s₀ : ℂ}
    (hs₀_im : 0 < s₀.im) :
    ∀ᶠ s in 𝓝[≠] s₀, riemannZeta ((k : ℂ) * s) ≠ 0 := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_add, one_mul]; exact hy
    · have h1 : 0 < a * x.im := mul_pos ha' hx
      have h2 : 0 ≤ b * y.im := mul_nonneg hb (le_of_lt hy)
      linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmul_ne1 : ∀ z ∈ U, (k : ℂ) * z ≠ 1 := by
    intro z hz h
    have him := congrArg Complex.im h
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      Complex.one_im] at him
    have : 0 < (k : ℝ) * z.im := mul_pos hk_pos hz
    linarith
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) U := fun z hz ↦
    ((differentiableAt_riemannZeta (hmul_ne1 z hz)).comp z
      (differentiableAt_id.const_mul (k : ℂ))).differentiableWithinAt
  have hanOn : AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) U :=
    hdiff.analyticOnNhd hU_open
  have hanAt : AnalyticAt ℂ (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) s₀ := hanOn s₀ hs₀_im
  rcases hanAt.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have heq : Set.EqOn (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) 0 U :=
      hanOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected hs₀_im hzero
    have hw_mem : (1 + Complex.I : ℂ) ∈ U := by
      change 0 < (1 + Complex.I).im
      simp
    have hw_zero : riemannZeta ((k : ℂ) * (1 + Complex.I)) = 0 := heq hw_mem
    have hw_re : 1 < ((k : ℂ) * (1 + Complex.I)).re := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.add_re, Complex.one_re, Complex.I_re, add_zero, mul_one]
      exact_mod_cast (by omega : 1 < k)
    exact riemannZeta_ne_zero_of_one_lt_re hw_re hw_zero
  · exact hne

/-- Counterexample to the Section 1 (line 66) radius-of-convergence claim: for all sufficiently
large $k$, `kFreeRegularPart k` is not continuous on the open disk $|s - 1| < 1 + 2/k$. -/
theorem exists_not_continuousOn_kFreeRegularPart_ball :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ¬ ContinuousOn (kFreeRegularPart k) (Metric.ball (1 : ℂ) (1 + 2 / (k : ℝ))) := by
  let ρ : ℂ := riemannZetaCriticalLineZero 0
  let K : ℕ := max 2 (Nat.ceil (‖ρ‖ ^ 2 / 4) + 1)
  refine ⟨K, le_max_left _ _, fun k hk hcont ↦ ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_gt_norm : ‖ρ‖ ^ 2 / 4 < (k : ℝ) := by
    have hceil : (Nat.ceil (‖ρ‖ ^ 2 / 4) : ℝ) < (k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hk))
    exact lt_of_le_of_lt (Nat.le_ceil _) hceil
  obtain ⟨s₀, hs₀_re, hs₀_ne1, hs₀_ne_inv, hζks₀, hζs₀, m, hm1, hs₀_eq⟩ :=
    exists_pole_kFreeZetaRatio_pos_re hk2
  have hs₀_im : 0 < s₀.im := by
    rw [hs₀_eq, div_natCast_pow_im, riemannZetaCriticalLineZero_im]
    exact div_pos (riemannZetaCriticalLineOrdinate_pos 0) (pow_pos hk_pos m)
  have hnorm_s₀_le : ‖s₀‖ ≤ ‖ρ‖ / (k : ℝ) := by
    rw [hs₀_eq, norm_div, norm_pow, Complex.norm_natCast]
    have hkm : (k : ℝ) ≤ (k : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ hk_gt1.le hm1
    exact div_le_div_of_nonneg_left (norm_nonneg ρ) hk_pos hkm
  have hs₀_ball : s₀ ∈ Metric.ball (1 : ℂ) (1 + 2 / (k : ℝ)) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsq_eq : ‖s₀ - 1‖ ^ 2 = 1 - 2 * s₀.re + ‖s₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      ring
    have hnorm_sq_le : ‖s₀‖ ^ 2 ≤ ‖ρ‖ ^ 2 / (k : ℝ) ^ 2 := by
      calc ‖s₀‖ ^ 2 ≤ (‖ρ‖ / (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_s₀_le 2
        _ = ‖ρ‖ ^ 2 / (k : ℝ) ^ 2 := div_pow _ _ 2
    have hfrac_lt : ‖ρ‖ ^ 2 / (k : ℝ) ^ 2 < 4 / (k : ℝ) := by
      have hk2_pos : 0 < (k : ℝ) ^ 2 := pow_pos hk_pos 2
      rw [div_lt_div_iff₀ hk2_pos hk_pos]
      nlinarith
    have hsq_lt : ‖s₀ - 1‖ ^ 2 < (1 + 2 / (k : ℝ)) ^ 2 := by
      have hpos4k2 : (0 : ℝ) < 4 / (k : ℝ) ^ 2 := by positivity
      have hrhs : (1 + 2 / (k : ℝ)) ^ 2 = 1 + 4 / (k : ℝ) + 4 / (k : ℝ) ^ 2 := by ring
      rw [hrhs, hsq_eq]
      linarith
    have hrad_nonneg : 0 ≤ 1 + 2 / (k : ℝ) := by positivity
    nlinarith [norm_nonneg (s₀ - 1)]
  have hcontAt : ContinuousAt (kFreeRegularPart k) s₀ :=
    hcont.continuousAt (Metric.isOpen_ball.mem_nhds hs₀_ball)
  have hks₀_ne1 : (k : ℂ) * s₀ ≠ 1 := by
    intro h
    apply hs₀_ne_inv
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact eq_div_of_mul_eq hk0 (by rwa [mul_comm])
  have hcont_ζk : ContinuousAt (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) s₀ :=
    (differentiableAt_riemannZeta hks₀_ne1).continuousAt.comp
      ((continuous_const.mul continuous_id).continuousAt)
  have hlim_lhs : Tendsto
      (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s) * kFreeRegularPart k s)
      (𝓝[≠] s₀) (𝓝 0) := by
    have hmul : ContinuousAt (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s) * kFreeRegularPart k s) s₀ :=
      hcont_ζk.mul hcontAt
    simpa [hζks₀] using hmul.tendsto.mono_left nhdsWithin_le_nhds
  have hζk_ne : riemannZeta (k : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by
      rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k))
  have hcont_rhs : ContinuousAt
      (fun s : ℂ ↦ riemannZeta s -
        riemannZeta ((k : ℂ) * s) / (riemannZeta (k : ℂ) * (s - 1))) s₀ := by
    refine (differentiableAt_riemannZeta hs₀_ne1).continuousAt.sub ?_
    refine hcont_ζk.div ?_ (mul_ne_zero hζk_ne (sub_ne_zero.mpr hs₀_ne1))
    exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
  have hlim_rhs : Tendsto
      (fun s : ℂ ↦ riemannZeta s -
        riemannZeta ((k : ℂ) * s) / (riemannZeta (k : ℂ) * (s - 1)))
      (𝓝[≠] s₀) (𝓝 (riemannZeta s₀)) := by
    simpa [hζks₀] using hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
  have hev_ne1 : ∀ᶠ s in 𝓝[≠] s₀, s ≠ 1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs₀_ne1)
  have hev_ζk : ∀ᶠ s in 𝓝[≠] s₀, riemannZeta ((k : ℂ) * s) ≠ 0 :=
    eventually_riemannZeta_mul_ne_zero_of_im_pos hk2 hs₀_im
  have hev_eq : (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s) * kFreeRegularPart k s) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ riemannZeta s -
        riemannZeta ((k : ℂ) * s) / (riemannZeta (k : ℂ) * (s - 1)) := by
    filter_upwards [hev_ne1, hev_ζk] with s hs1 hζks
    rw [kFreeRegularPart_of_ne_one hs1, kFreeZetaRatio_def, mul_sub,
      mul_div_cancel₀ _ hζks, mul_one_div]
  have hzero : (0 : ℂ) = riemannZeta s₀ :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)
  exact hζs₀ hzero.symm

/-- Corollary: for all sufficiently large $k$, `kFreeRegularPart k` is not analytic on the open
disk $|s - 1| < 1 + 2/k$. -/
theorem exists_not_analyticOnNhd_kFreeRegularPart_ball :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ¬ AnalyticOnNhd ℂ (kFreeRegularPart k) (Metric.ball (1 : ℂ) (1 + 2 / (k : ℝ))) := by
  obtain ⟨K, hK, hnot⟩ := exists_not_continuousOn_kFreeRegularPart_ball
  exact ⟨K, hK, fun k hk han ↦ hnot k hk han.continuousOn⟩

/-! ### Erratum 2: $O(1/x)$ Error Term in the $k$-Free Harmonic Sum (Section 1, Eqs. (10), (12)) -/

private lemma measurable_kFreePartialLogSum_zero (k : ℕ) :
    Measurable (kFreePartialLogSum k 0) := by
  have hfun : kFreePartialLogSum k 0 =
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n,
        (ArithmeticFunction.powerFreeInd k j : ℝ) * (Real.log j) ^ 0 / (j : ℝ)) ∘
        fun t : ℝ ↦ ⌊t⌋₊ := by
    ext t; exact kFreePartialLogSum_def k 0 t
  rw [hfun]
  exact measurable_from_top.comp Nat.measurable_floor

private lemma intervalIntegrable_kFreePartialLogSum_zero (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (kFreePartialLogSum k 0) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable (kFreePartialLogSum k 0) (volume.restrict (Set.Ioc a b)) :=
    (measurable_kFreePartialLogSum_zero k).aestronglyMeasurable
  let M : ℝ := (⌊b⌋₊ : ℝ)
  refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hnn : 0 ≤ kFreePartialLogSum k 0 t := by
    rw [kFreePartialLogSum_def]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, kFreePartialLogSum_def]
  calc ∑ j ∈ Finset.Icc 1 ⌊t⌋₊,
        (ArithmeticFunction.powerFreeInd k j : ℝ) * (Real.log j) ^ 0 / (j : ℝ)
      ≤ ∑ _j ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hpf : (ArithmeticFunction.powerFreeInd k j : ℝ) ≤ 1 := by
          exact_mod_cast ArithmeticFunction.powerFreeInd_le_one k j
        simp only [pow_zero, mul_one]
        exact (div_le_one (by linarith)).mpr (hpf.trans hj1)
    _ = (⌊t⌋₊ : ℝ) := by simp
    _ ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast Nat.floor_mono ht.2

private lemma integral_log_one_to {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, Real.log t = x * Real.log x - x + 1 := by
  have hF : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ y * Real.log y - y) (Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
    have hsub : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y)
        (1 * Real.log t + t * t⁻¹ - 1) t :=
      hmul.sub (hasDerivAt_id t)
    rwa [one_mul, mul_inv_cancel₀ ht_pos.ne', add_sub_cancel_right] at hsub
  have hci : IntervalIntegrable Real.log volume 1 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    exact (Real.continuousAt_log (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
  simp only [Real.log_one, mul_zero, zero_sub]
  ring

private lemma integral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t = Real.log b - Real.log a := by
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    simpa [one_div] using Real.hasDerivAt_log ht_pos.ne'
  have hci : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    exact (continuousAt_const.div continuousAt_id ht_pos.ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci

private lemma kFreeCount_eq_abel_kFreePartialLogSum (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Nat.kFreeCount k x : ℝ) =
      x * kFreePartialLogSum k 0 x - ∫ t in (1 : ℝ)..x, kFreePartialLogSum k 0 t := by
  let a : ℕ → ℝ := fun n ↦ (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun y : ℝ ↦ y) t :=
    fun t _ ↦ differentiableAt_id
  have hf_int : IntegrableOn (deriv (fun y : ℝ ↦ y)) (Set.Icc (1 : ℝ) x) := by
    have hderiv : deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) := by
      ext t; exact deriv_id t
    rw [hderiv]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have habel := sum_mul_eq_sub_integral_mul₀ a ha0 x hf_diff hf_int
  have hsum_a : ∀ y : ℝ, ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, a n = kFreePartialLogSum k 0 y := by
    intro y
    rw [kFreePartialLogSum_def]
    have hIcc : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ha0, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [a]
  have hlhs : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ) * a n = (Nat.kFreeCount k x : ℝ) := by
    rw [Nat.cast_kFreeCount_eq_sum_powerFreeInd]
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ha0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [a]
    exact mul_div_cancel₀ _ hn_ne
  rw [hlhs, hsum_a x] at habel
  rw [habel, intervalIntegral.integral_of_le hx]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [deriv_id'', one_mul, hsum_a t]

private lemma powerFreeError_isBigO_log_of_harmonic_isBigO {k : ℕ} (hk : 2 ≤ k) (c : ℝ)
    (hO : (fun x : ℝ ↦ kFreePartialLogSum k 0 x - c -
        Real.log x / (riemannZeta (k : ℂ)).re) =O[atTop] fun x : ℝ ↦ 1 / x) :
    Nat.powerFreeError k =O[atTop] Real.log := by
  let α : ℝ := (riemannZeta (k : ℂ)).re
  have hα_pos : 0 < α := zero_lt_one.trans (Nat.riemannZeta_natCast_re_gt_one hk)
  let E : ℝ → ℝ := fun t ↦ kFreePartialLogSum k 0 t - c - Real.log t / α
  have hE_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable E volume a b := by
    intro a b ha hab
    have h1 := intervalIntegrable_kFreePartialLogSum_zero k hab
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
    have h3 : IntervalIntegrable (fun t : ℝ ↦ Real.log t / α) volume a b := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      have ht_pos : 0 < t := zero_lt_one.trans_le (ha.trans ht.1)
      exact ((Real.continuousAt_log ht_pos.ne').div_const α).continuousWithinAt
    exact (h1.sub h2).sub h3
  have hErr_eq : ∀ x : ℝ, 1 ≤ x →
      Nat.powerFreeError k x = c - 1 / α + x * E x - ∫ t in (1 : ℝ)..x, E t := by
    intro x hx
    have hQ := kFreeCount_eq_abel_kFreePartialLogSum k hx
    have hA_eq : ∀ t : ℝ, kFreePartialLogSum k 0 t = c + Real.log t / α + E t := fun t ↦ by
      dsimp only [E]; ring
    have hlog_int : IntervalIntegrable (fun t : ℝ ↦ Real.log t / α) volume 1 x := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      exact ((Real.continuousAt_log (zero_lt_one.trans_le ht.1).ne').div_const α).continuousWithinAt
    have hint_split : ∫ t in (1 : ℝ)..x, kFreePartialLogSum k 0 t =
        c * (x - 1) + (x * Real.log x - x + 1) / α + ∫ t in (1 : ℝ)..x, E t := by
      have hfun : (fun t : ℝ ↦ kFreePartialLogSum k 0 t) =
          fun t : ℝ ↦ (c + Real.log t / α) + E t := by
        ext t; exact hA_eq t
      rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const.add hlog_int)
        (hE_int 1 x le_rfl hx),
        intervalIntegral.integral_add intervalIntegrable_const hlog_int,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (x - 1) c,
        intervalIntegral.integral_div, integral_log_one_to hx]
    rw [Nat.powerFreeError_def, hQ, hA_eq x, hint_split]
    dsimp only [α]
    ring
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨M₀, hM₀⟩ := hO
  rw [Filter.eventually_atTop] at hM₀
  obtain ⟨x₁, hx₁⟩ := hM₀
  let M : ℝ := max M₀ 0
  let x₀ : ℝ := max x₁ (Real.exp 1)
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hx₀_ge_e : Real.exp 1 ≤ x₀ := le_max_right _ _
  have hx₀_ge1 : 1 ≤ x₀ := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx₀_ge_e
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀_ge1
  have hE_bound : ∀ t : ℝ, x₀ ≤ t → |E t| ≤ M / t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht
    have hraw := hx₁ t ((le_max_left x₁ (Real.exp 1)).trans ht)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos ht_pos)] at hraw
    calc |E t| ≤ M₀ * (1 / t) := hraw
      _ ≤ M * (1 / t) := mul_le_mul_of_nonneg_right (le_max_left M₀ 0) (by positivity)
      _ = M / t := by ring
  let C₀ : ℝ := |∫ t in (1 : ℝ)..x₀, E t|
  let C : ℝ := |c - 1 / α| + M + C₀ + M
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩
  have hx1 : 1 ≤ x := hx₀_ge1.trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hlog_ge1 : 1 ≤ Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (hx₀_ge_e.trans hx)
  have hxE : |x * E x| ≤ M := by
    rw [abs_mul, abs_of_pos hx_pos]
    calc x * |E x| ≤ x * (M / x) := mul_le_mul_of_nonneg_left (hE_bound x hx) hx_pos.le
      _ = M := mul_div_cancel₀ M hx_pos.ne'
  have hint_tail : |∫ t in x₀..x, E t| ≤ M * Real.log x := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hx (f := E)
    have hci_norm : IntervalIntegrable (fun t : ℝ ↦ ‖E t‖) volume x₀ x :=
      (hE_int x₀ x hx₀_ge1 hx).norm
    have hci_bound : IntervalIntegrable (fun t : ℝ ↦ M * (1 / t)) volume x₀ x := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht.1
      exact (continuousAt_const.mul
        (continuousAt_const.div continuousAt_id ht_pos.ne')).continuousWithinAt
    have hmono : ∫ t in x₀..x, ‖E t‖ ≤ ∫ t in x₀..x, M * (1 / t) := by
      refine intervalIntegral.integral_mono_on hx hci_norm hci_bound fun t ht ↦ ?_
      rw [Real.norm_eq_abs, mul_one_div]
      exact hE_bound t ht.1
    have hlog_x0_nn : 0 ≤ Real.log x₀ := Real.log_nonneg hx₀_ge1
    calc |∫ t in x₀..x, E t| = ‖∫ t in x₀..x, E t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in x₀..x, ‖E t‖ := hnorm
      _ ≤ ∫ t in x₀..x, M * (1 / t) := hmono
      _ = M * (Real.log x - Real.log x₀) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_Icc hx₀_pos hx]
      _ ≤ M * Real.log x := by nlinarith
  have hint_all : |∫ t in (1 : ℝ)..x, E t| ≤ C₀ + M * Real.log x := by
    have hsplit : (∫ t in (1 : ℝ)..x₀, E t) + (∫ t in x₀..x, E t) = ∫ t in (1 : ℝ)..x, E t :=
      intervalIntegral.integral_add_adjacent_intervals (hE_int 1 x₀ le_rfl hx₀_ge1)
        (hE_int x₀ x hx₀_ge1 hx)
    rw [← hsplit]
    have h1 := abs_add_le (∫ t in (1 : ℝ)..x₀, E t) (∫ t in x₀..x, E t)
    dsimp only [C₀]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hlog_ge1),
    hErr_eq x hx1]
  have htri : |c - 1 / α + x * E x - ∫ t in (1 : ℝ)..x, E t| ≤
      |c - 1 / α| + |x * E x| + |∫ t in (1 : ℝ)..x, E t| := by
    have h1 := abs_sub (c - 1 / α + x * E x) (∫ t in (1 : ℝ)..x, E t)
    have h2 := abs_add_le (c - 1 / α) (x * E x)
    linarith
  have hC₀_nn : 0 ≤ C₀ := abs_nonneg _
  have hconst_nn : 0 ≤ |c - 1 / α| + M + C₀ := by positivity
  have hmul_log : (|c - 1 / α| + M + C₀) * 1 ≤ (|c - 1 / α| + M + C₀) * Real.log x :=
    mul_le_mul_of_nonneg_left hlog_ge1 hconst_nn
  dsimp only [C]
  linarith

/-- Refutation of the $O(1/x)$ error term in Section 1 (Eqs. (10) and (12)): for every $k \ge 2$
and every constant $c \in \mathbb{R}$,
$\sum_{n \le x} \mu^{(k)}(n)/n - c - \zeta(k)^{-1}\log x$ is not $O(1/x)$ as $x \to \infty$. -/
theorem not_kFreePartialLogSum_zero_sub_isBigO_inv {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    ¬ (fun x : ℝ ↦ kFreePartialLogSum k 0 x - c -
        Real.log x / (riemannZeta (k : ℂ)).re) =O[atTop] fun x : ℝ ↦ 1 / x := by
  intro hO
  have hErr_log : Nat.powerFreeError k =O[atTop] Real.log :=
    powerFreeError_isBigO_log_of_harmonic_isBigO hk c hO
  obtain ⟨s₀, hs₀_re, hs₀_ne1, hs₀_ne_inv, hζks₀, hζs₀, _⟩ :=
    exists_pole_kFreeZetaRatio_pos_re hk
  let θ : ℝ := min (s₀.re / 2) (1 / 2)
  have hθ_pos : 0 < θ := lt_min (half_pos hs₀_re) (by norm_num)
  have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hθ_lt_s₀ : θ < s₀.re := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₀_re)
  have hErr_pow : Nat.powerFreeError k =O[atTop] fun x : ℝ ↦ x ^ θ :=
    hErr_log.trans (isLittleO_log_rpow_atTop hθ_pos).isBigO
  have hζ1 := riemannZeta₁_eq_mul_continuation_of_isBigO hk hθ_lt1 hErr_pow hθ_lt_s₀ hs₀_ne_inv
  rw [hζks₀, zero_mul] at hζ1
  have hζs₀_zero : riemannZeta s₀ = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs₀_ne1, hζ1, mul_zero]
  exact hζs₀ hζs₀_zero

/-- Refutation of Eq. (12): for every $k \ge 2$,
$\sum_{n \le x} \mu^{(k)}(n)/n - \gamma_0^{M,k} - \zeta(k)^{-1}\log x$ is not $O(1/x)$. -/
theorem not_eq12_isBigO_inv {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun x : ℝ ↦ kFreePartialLogSum k 0 x - gammaMKReal k 0 -
        Real.log x / (riemannZeta (k : ℂ)).re) =O[atTop] fun x : ℝ ↦ 1 / x :=
  not_kFreePartialLogSum_zero_sub_isBigO_inv hk (gammaMKReal k 0)

/-- Refutation of Eq. (10) (the square-free case $k = 2$):
$\sum_{n \le x} \mu^{(2)}(n)/n - \gamma_0^{M,2} - \frac{6}{\pi^2}\log x$ is not $O(1/x)$. -/
theorem not_eq10_isBigO_inv :
    ¬ (fun x : ℝ ↦ kFreePartialLogSum 2 0 x - gammaMKReal 2 0 -
        (6 / Real.pi ^ 2) * Real.log x) =O[atTop] fun x : ℝ ↦ 1 / x := by
  have hre2 : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
    have hcast : (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [riemannZeta_two, hcast, Complex.ofReal_re]
  have hfun : (fun x : ℝ ↦ kFreePartialLogSum 2 0 x - gammaMKReal 2 0 -
      (6 / Real.pi ^ 2) * Real.log x) =
      fun x : ℝ ↦ kFreePartialLogSum 2 0 x - gammaMKReal 2 0 -
        Real.log x / (riemannZeta (2 : ℂ)).re := by
    ext x
    rw [hre2]
    ring
  rw [hfun]
  exact not_eq12_isBigO_inv (k := 2) (by norm_num)

/-! ### Erratum 3: Divergence of the Literal Eq. (53) Expression (Section 4) -/

/-- The literal expression in Section 4, Eq. (53), diverges to $+\infty$ as $x \to \infty$
for every $k \ge 2$ (due to the missing minus sign in the exponent $x^{1 - 1/k}$). -/
theorem tendsto_eq53_literal_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun x : ℝ ↦ (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k))
      atTop atTop := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hexp_pos : 0 < 1 - (1 : ℝ) / k := sub_pos.mpr ((div_lt_one hk_pos).mpr hk_gt1)
  have hlower : Tendsto (fun x : ℝ ↦ (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hexp_pos (tendsto_rpow_atTop hexp_pos)
  refine Filter.tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have h1_mem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa using hx)⟩
  have hsum_ge1 : 1 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) := by
    have h1_term : (ArithmeticFunction.powerFreeInd k 1 : ℝ) /
        ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / k) = 1 := by
      rw [ArithmeticFunction.powerFreeInd_one_right (by omega : 1 ≤ k)]
      simp
    calc (1 : ℝ) = (ArithmeticFunction.powerFreeInd k 1 : ℝ) /
            ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / k) := h1_term.symm
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) :=
          Finset.single_le_sum (f := fun n : ℕ ↦
            (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k))
            (fun n _ ↦ by positivity) h1_mem
  have hpref_nn : 0 ≤ (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k) := by
    exact mul_nonneg hexp_pos.le (Real.rpow_nonneg (zero_le_one.trans hx) _)
  calc (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k)
      = (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k) * 1 := (mul_one _).symm
    _ ≤ (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) :=
      mul_le_mul_of_nonneg_left hsum_ge1 hpref_nn

/-- Refutation of the literal Eq. (53) limit claim: for every $k \ge 2$, the expression in Eq. (53)
does not converge to $1/\zeta(k)$ as $x \to \infty$. -/
theorem not_tendsto_eq53_literal {k : ℕ} (hk : 2 ≤ k) :
    ¬ Tendsto
      (fun x : ℝ ↦ (1 - (1 : ℝ) / k) * x ^ (1 - (1 : ℝ) / k) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k))
      atTop (𝓝 (1 / (riemannZeta (k : ℂ)).re)) :=
  (tendsto_eq53_literal_atTop hk).not_tendsto (disjoint_nhds_atTop _).symm

end Papers.arxiv_2603_22775
