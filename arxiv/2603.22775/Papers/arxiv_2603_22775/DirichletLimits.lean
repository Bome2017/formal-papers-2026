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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2603_22775.AnalyticContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity

/-!
# Dirichlet Partial-Sum Limits, Conjecture Equivalence, and Euler–Maclaurin Formula

This module continues Section 3 (Eqs. (48)–(50)) of `arXiv:2603.22775v1`:

- the implication `Nat.PowerFreeErrorConjecture k → RiemannHypothesis` for $k \ge 2$,
- the Section 3 remainder identities (Eq. (48)) and explicit tail bound,
- unconditional ($\Re(s) > 1/k$) and conditional ($\Re(s) > 1/(2k)$) partial-sum limits (Eq. (49)),
- the converse Abel-summation implication and exact equivalence with `Nat.PowerFreeErrorConjecture`,
- the unconditional Euler–Maclaurin limit for $\zeta(s)$ on $\Re(s) > 0$, $s \ne 1$ (Eq. (50)).

## Main declarations

- `Papers.arxiv_2603_22775.powerFreeErrorConjecture_imp_riemannHypothesis`: proof that
  $f_k(x) = O_\varepsilon(x^{1/(2k) + \varepsilon})$ implies `RiemannHypothesis`.
- `Papers.arxiv_2603_22775.kFreeZetaRatioExt_eq_partial_sub_integral_of_isBigO` and
  `Papers.arxiv_2603_22775.kFreeZetaRatioExt_eq_partial_sub_counting_of_isBigO`: Eq. (48).
- `Papers.arxiv_2603_22775.tendsto_kFreePartialDirichlet_sub_unconditional` and
  `Papers.arxiv_2603_22775.tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture`:
  Eq. (49).
- `Papers.arxiv_2603_22775.powerFreeErrorConjecture_iff_tendsto_kFreePartialDirichlet`: exact
  equivalence between Eq. (49) on $\Re(s) > 1/(2k)$ and `Nat.PowerFreeErrorConjecture k`.
- `Papers.arxiv_2603_22775.tendsto_riemannZeta_eulerMaclaurin`: Eq. (50).

## Source correspondence

- `k_free_mu_v1_22mar26_final2.tex`:
  - Section 3 ("On analytical continuation of the Dirichlet series"), Eqs. (48)–(50).
-/

public section

namespace Papers.arxiv_2603_22775

open Filter Finset MeasureTheory PaperLib
open scoped ArithmeticFunction Topology

private lemma natCast_ne_zero_of_two_le' {k : ℕ} (hk : 2 ≤ k) : (k : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

private lemma inv_natCast_ne_one' {k : ℕ} (hk : 2 ≤ k) : (1 : ℂ) / (k : ℂ) ≠ 1 := by
  intro h
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le' hk
  have hk1 : (k : ℂ) = 1 := by
    have := congrArg (· * (k : ℂ)) h
    rw [div_mul_cancel₀ _ hk0, one_mul] at this
    exact this.symm
  have hre := congrArg Complex.re hk1
  rw [Complex.natCast_re, Complex.one_re] at hre
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma mul_ne_one_of_ne_inv' {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : s ≠ 1 / (k : ℂ)) :
    (k : ℂ) * s ≠ 1 := by
  intro h
  apply hs
  exact eq_div_of_mul_eq (natCast_ne_zero_of_two_le' hk) (by rwa [mul_comm])

private lemma riemannZeta_natCast_ne_zero'' {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k))

/-! ### Implication `Nat.PowerFreeErrorConjecture k → RiemannHypothesis` -/

/-- For every $k \ge 2$, the $k$-free counting error conjecture
$f_k(x) = O_\varepsilon(x^{1/(2k) + \varepsilon})$ implies the Riemann Hypothesis. -/
theorem powerFreeErrorConjecture_imp_riemannHypothesis {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_strip]
  intro ρ hρ0 hρ1 hζρ
  by_contra hne
  have hex : ∃ ρ₀ : ℂ, (1 / 2 : ℝ) < ρ₀.re ∧ ρ₀.re < 1 ∧ riemannZeta ρ₀ = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨1 - ρ, by simp; linarith, by simp; linarith, ?_⟩
      exact (riemannZeta_one_sub_eq_zero_iff hρ0 hρ1).mpr hζρ
    · exact ⟨ρ, hgt, hρ1, hζρ⟩
  obtain ⟨ρ₀, hρ₀_lo, hρ₀_hi, hζρ₀⟩ := hex
  let z : ℕ → ℂ := Nat.rec ρ₀ (fun _ prev ↦ 1 - prev / (k : ℂ))
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le' hk
  have hz_prop : ∀ n : ℕ, (1 / 2 : ℝ) < (z n).re ∧ (z n).re < 1 ∧ riemannZeta (z n) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hρ₀_lo, hρ₀_hi, hζρ₀⟩
    | succ n ih =>
      obtain ⟨hlo, hhi, hζ⟩ := ih
      let w : ℂ := z n / (k : ℂ)
      have hw_re : w.re = (z n).re / (k : ℝ) := by
        simp [w]
      have hw_lo : (1 : ℝ) / (2 * k) < w.re := by
        rw [show (1 : ℝ) / (2 * k) = (1 / 2 : ℝ) * (k : ℝ)⁻¹ by ring, hw_re, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_right hlo (inv_pos.mpr hk_pos)
      have hw_lt_inv : w.re < 1 / (k : ℝ) := by
        rw [hw_re]
        exact div_lt_div_of_pos_right hhi hk_pos
      have hw_pos : 0 < w.re := lt_trans (by positivity) hw_lo
      have hw_lt_half : w.re < 1 / 2 :=
        lt_of_lt_of_le hw_lt_inv (one_div_le_one_div_of_le (by norm_num) hk2)
      have hw_lt1 : w.re < 1 := by linarith
      have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw_lt1; linarith
      have hw_ne_inv : w ≠ 1 / (k : ℂ) := by
        intro h
        have hre := congrArg Complex.re h
        have h1k : ((1 : ℂ) / (k : ℂ)).re = 1 / (k : ℝ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
            Complex.ofReal_re]
        rw [h1k] at hre
        linarith
      let ε : ℝ := (w.re - 1 / (2 * k)) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hθ_lt_w : (1 : ℝ) / (2 * k) + ε < w.re := by dsimp only [ε]; linarith
      have hθ_lt1 : (1 : ℝ) / (2 * k) + ε < 1 := hθ_lt_w.trans hw_lt1
      have hcont := riemannZeta₁_eq_mul_continuation_of_isBigO hk hθ_lt1
        (Nat.powerFreeErrorConjecture_iff.mp hC ε hε) hθ_lt_w hw_ne_inv
      have hkw : (k : ℂ) * w = z n := mul_div_cancel₀ (z n) hk0
      rw [hkw, hζ, zero_mul] at hcont
      have hζw : riemannZeta w = 0 := by
        rw [riemannZeta_eq_inv_sub_mul hw_ne1, hcont, mul_zero]
      have hζnext : riemannZeta (1 - w) = 0 :=
        (riemannZeta_one_sub_eq_zero_iff hw_pos hw_lt1).mpr hζw
      refine ⟨?_, ?_, hζnext⟩
      · change (1 / 2 : ℝ) < (1 - w).re
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      · change (1 - w).re < 1
        simp only [Complex.sub_re, Complex.one_re]
        linarith
  let L : ℂ := (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hL_eq : L = (k : ℂ) / ((k : ℂ) + 1) := by
    simp [L]
  have hrec : ∀ n : ℕ, z n - L = (-(1 / (k : ℂ))) ^ n * (ρ₀ - L) := by
    intro n
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have hk10 : (k : ℂ) + 1 ≠ 0 := by
        have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      have hstep : 1 - z n / (k : ℂ) - L = (-(1 / (k : ℂ))) * (z n - L) := by
        rw [hL_eq]
        field_simp [hk0, hk10]
        ring
      change 1 - z n / (k : ℂ) - L = _
      rw [hstep, ih, pow_succ', mul_assoc]
  have hnorm_lt : ‖-(1 / (k : ℂ))‖ < 1 := by
    rw [norm_neg, norm_div, norm_one, Complex.norm_natCast]
    exact (div_lt_one hk_pos).mpr (by linarith)
  have hdiff_lim : Tendsto (fun n : ℕ ↦ z n - L) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt).mul_const (ρ₀ - L)
    rw [zero_mul] at hpow
    exact hpow.congr fun n ↦ (hrec n).symm
  have hz_lim : Tendsto z atTop (𝓝 L) := by
    simpa using hdiff_lim.add (tendsto_const_nhds (x := L))
  have hL_pos : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
  have hL_lt1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hL_ne1 : L ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [L, Complex.ofReal_re, Complex.one_re] at hre
    linarith
  have hζ_lim : Tendsto (fun n : ℕ ↦ riemannZeta (z n)) atTop (𝓝 (riemannZeta L)) :=
    ((differentiableAt_riemannZeta hL_ne1).continuousAt.tendsto).comp hz_lim
  have hζL : riemannZeta L = 0 :=
    tendsto_nhds_unique hζ_lim
      (tendsto_const_nhds.congr fun n ↦ (hz_prop n).2.2.symm)
  exact riemannZeta_ne_zero_of_real_mem_Ioo hL_pos hL_lt1 hζL

/-- Under `Nat.PowerFreeErrorConjecture k`, $\zeta(ks) \ne 0$ whenever $\Re(s) > 1/(2k)$ and
$s \ne 1/k$. -/
theorem riemannZeta_mul_ne_zero_of_powerFreeErrorConjecture {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) {s : ℂ} (hs : (1 : ℝ) / (2 * k) < s.re)
    (hsk : s ≠ 1 / (k : ℂ)) : riemannZeta ((k : ℂ) * s) ≠ 0 := by
  have hRH := powerFreeErrorConjecture_imp_riemannHypothesis hk hC
  refine riemannZeta_ne_zero_of_half_lt_re hRH ?_ (mul_ne_one_of_ne_inv' hk hsk)
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hkpos : (0 : ℝ) < k := by positivity
  have h := mul_lt_mul_of_pos_left hs hkpos
  have hsimp : (k : ℝ) * ((1 : ℝ) / (2 * k)) = 1 / 2 := by field_simp [hkpos.ne']
  linarith

/-! ### Section 3, Eqs. (48)–(49): remainder identities, tail bound, and convergence -/

/-- Section 3, Eq. (48) (first form, line 519): exact identity expressing
`kFreeZetaRatioExt k s` via the partial Dirichlet sum, main term, $f_k(x)/x^s$, and tail integral
over $(x, \infty)$. -/
theorem kFreeZetaRatioExt_eq_partial_sub_integral_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < 1) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1)
    (hζks : s = 1 / (k : ℂ) ∨ riemannZeta ((k : ℂ) * s) ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    kFreeZetaRatioExt k s =
      kFreePartialDirichlet k s x - (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)) -
        (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ s +
        s * ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have hbase := kFreeZetaRatioExt_eq_pole_add_integral_of_isBigO hk hθ hO hs hs1 hζks
  have hfin := kFreePartialDirichlet_sub_main_eq hk hs1 hx
  have hint_all := integrableOn_cpow_powerFreeError_of_isBigO hO hs
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) =
      (∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)) +
        ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
    rw [intervalIntegral.integral_of_le hx, ← setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hx)), Set.Ioc_union_Ioi_eq_Ioi hx]
  rw [hbase, hsplit, mul_add]
  linear_combination -hfin

/-- Section 3, Eq. (48) (second form, line 520): exact identity written in terms of the
counting function $Q_k(x)$ rather than $f_k(x)$. -/
theorem kFreeZetaRatioExt_eq_partial_sub_counting_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < 1) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1)
    (hζks : s = 1 / (k : ℂ) ∨ riemannZeta ((k : ℂ) * s) ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    kFreeZetaRatioExt k s =
      kFreePartialDirichlet k s x - s * (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)) -
        (Nat.kFreeCount k x : ℂ) / (x : ℂ) ^ s +
        s * ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have h1 := kFreeZetaRatioExt_eq_partial_sub_integral_of_isBigO hk hθ hO hs hs1 hζks hx
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hx).ne'
  have hζk : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero'' hk
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hxpow : (x : ℂ) / (x : ℂ) ^ s = (x : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hxne, Complex.cpow_one, Complex.cpow_neg,
      div_eq_mul_inv]
  have herr : (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ s =
      (Nat.kFreeCount k x : ℂ) / (x : ℂ) ^ s - (x : ℂ) ^ (1 - s) / riemannZeta (k : ℂ) := by
    have hq := ofReal_kFreeCount_eq hk x
    have hf : (Nat.powerFreeError k x : ℂ) =
        (Nat.kFreeCount k x : ℂ) - (x : ℂ) / riemannZeta (k : ℂ) := by
      linear_combination -hq
    rw [hf, sub_div, div_right_comm, hxpow]
  rw [h1, herr]
  field_simp [hζk, hs1']
  ring

/-- Explicit bound on the tail integral remainder in Eq. (48): if $|f_k(t)| \le C t^\theta$ for all
$t \ge x_0$, $\Re(s) > \theta$, and $x \ge \max(1, x_0)$, then
$\|s \int_x^\infty t^{-s-1} f_k(t)\,dt\| \le \frac{C \|s\|}{(\Re(s) - \theta) x^{\Re(s) - \theta}}$.
-/
theorem norm_mul_integral_tail_powerFreeError_le {k : ℕ} {θ C x₀ x : ℝ}
    (hbound : ∀ t : ℝ, x₀ ≤ t → |Nat.powerFreeError k t| ≤ C * t ^ θ)
    {s : ℂ} (hs : θ < s.re) (hx : max 1 x₀ ≤ x) :
    ‖s * ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)‖ ≤
      C * ‖s‖ / ((s.re - θ) * x ^ (s.re - θ)) := by
  have hx1 : 1 ≤ x := (le_max_left 1 x₀).trans hx
  have hx0 : x₀ ≤ x := (le_max_right 1 x₀).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hC_nn : 0 ≤ C := by
    have h0 := hbound x hx0
    have hpos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
    nlinarith [abs_nonneg (Nat.powerFreeError k x)]
  have hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, eventually_atTop.mpr ⟨max 1 x₀, fun t ht ↦ ?_⟩⟩
    have htpos : 0 < t := zero_lt_one.trans_le ((le_max_left 1 x₀).trans ht)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le θ)]
    exact hbound t ((le_max_right 1 x₀).trans ht)
  have hint := integrableOn_cpow_powerFreeError_Ioi_of_isBigO hxpos hO hs
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (θ - s.re - 1)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hxpos).const_mul C
  have hle : ‖∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)‖ ≤
      ∫ t in Set.Ioi x, C * t ^ (θ - s.re - 1) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := hxpos.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc t ^ (-s.re - 1) * |Nat.powerFreeError k t|
        ≤ t ^ (-s.re - 1) * (C * t ^ θ) :=
          mul_le_mul_of_nonneg_left (hbound t (hx0.trans (le_of_lt ht)))
            (Real.rpow_nonneg htpos.le _)
      _ = C * (t ^ (-s.re - 1) * t ^ θ) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add htpos, show -s.re - 1 + θ = θ - s.re - 1 by ring]
  have heval : ∫ t in Set.Ioi x, C * t ^ (θ - s.re - 1) =
      C / ((s.re - θ) * x ^ (s.re - θ)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hxpos]
    have h1 : θ - s.re - 1 + 1 = -(s.re - θ) := by ring
    rw [h1, Real.rpow_neg hxpos.le]
    have hdiff : s.re - θ ≠ 0 := (sub_pos.mpr hs).ne'
    have hxp : x ^ (s.re - θ) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
    field_simp [hdiff, hxp]
  rw [norm_mul]
  calc ‖s‖ * ‖∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)‖
      ≤ ‖s‖ * (C / ((s.re - θ) * x ^ (s.re - θ))) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq heval) (norm_nonneg s)
    _ = C * ‖s‖ / ((s.re - θ) * x ^ (s.re - θ)) := by ring

/-- Section 3, Eq. (49) under a general counting error bound $f_k(x) = O(x^\theta)$ ($\theta < 1$):
for $\Re(s) > \theta$, $s \ne 1$, and either $s = 1/k$ or $\zeta(ks) \ne 0$,
$\sum_{n \le x} \mu^{(k)}(n)/n^s - x^{1-s}/(\zeta(k)(1-s)) \to \text{kFreeZetaRatioExt } k\, s$. -/
theorem tendsto_kFreePartialDirichlet_sub_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : θ < 1)
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1)
    (hζks : s = 1 / (k : ℂ) ∨ riemannZeta ((k : ℂ) * s) ≠ 0) :
    Tendsto
      (fun x : ℝ ↦ kFreePartialDirichlet k s x -
        (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)))
      atTop (𝓝 (kFreeZetaRatioExt k s)) := by
  have htail : Tendsto
      (fun x : ℝ ↦ s * ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      atTop (𝓝 0) := by
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C, hC⟩ := hO
    rw [eventually_atTop] at hC
    obtain ⟨x₀, hx₀⟩ := hC
    have hbound : ∀ t : ℝ, max 1 x₀ ≤ t → |Nat.powerFreeError k t| ≤ C * t ^ θ := fun t ht ↦ by
      have htpos : 0 < t := zero_lt_one.trans_le ((le_max_left 1 x₀).trans ht)
      simpa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le θ)] using
        hx₀ t ((le_max_right 1 x₀).trans ht)
    have hrhs : Tendsto
        (fun x : ℝ ↦ (C * ‖s‖ / (s.re - θ)) * x ^ (-(s.re - θ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul (C * ‖s‖ / (s.re - θ))
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [eventually_ge_atTop (max 1 (max 1 x₀))] with x hx
    have h1 := norm_mul_integral_tail_powerFreeError_le hbound hs hx
    have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_left 1 _).trans hx)
    refine h1.trans_eq ?_
    rw [Real.rpow_neg hxpos.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
    ring
  have hlim := ((tendsto_const_nhds (x := kFreeZetaRatioExt k s)).add
    (tendsto_powerFreeError_div_cpow_zero hO hs)).sub htail
  simp only [add_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h48 := kFreeZetaRatioExt_eq_partial_sub_integral_of_isBigO hk hθ hO hs hs1 hζks hx
  rw [h48]
  ring

/-- Unconditional form of Section 3, Eq. (49): for $k \ge 2$, $\Re(s) > 1/k$, and $s \ne 1$,
$\sum_{n \le x} \mu^{(k)}(n)/n^s - x^{1-s}/(\zeta(k)(1-s)) \to \zeta(s)/\zeta(ks)$. -/
theorem tendsto_kFreePartialDirichlet_sub_unconditional {k : ℕ} (hk : 2 ≤ k)
    {s : ℂ} (hs : (1 : ℝ) / k < s.re) (hs1 : s ≠ 1) :
    Tendsto
      (fun x : ℝ ↦ kFreePartialDirichlet k s x -
        (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)))
      atTop (𝓝 (kFreeZetaRatio k s)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hθ : (1 : ℝ) / k < 1 := (div_lt_one hkpos).mpr (by linarith)
  have hsk : s ≠ 1 / (k : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    have h1k : ((1 : ℂ) / (k : ℂ)).re = 1 / (k : ℝ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [h1k] at hre
    linarith
  have hζks : riemannZeta ((k : ℂ) * s) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_lt_re ?_
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact (div_lt_iff₀' hkpos).mp hs
  rw [← kFreeZetaRatioExt_of_ne_inv hsk]
  exact tendsto_kFreePartialDirichlet_sub_of_isBigO hk hθ (Nat.isBigO_powerFreeError hk)
    hs hs1 (Or.inr hζks)

/-- Conditional form of Section 3, Eq. (49) under `Nat.PowerFreeErrorConjecture k`:
for $k \ge 2$, $\Re(s) > 1/(2k)$, and $s \ne 1$,
$\sum_{n \le x} \mu^{(k)}(n)/n^s - x^{1-s}/(\zeta(k)(1-s)) \to \text{kFreeZetaRatioExt } k\, s$. -/
theorem tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) {s : ℂ} (hs : (1 : ℝ) / (2 * k) < s.re) (hs1 : s ≠ 1) :
    Tendsto
      (fun x : ℝ ↦ kFreePartialDirichlet k s x -
        (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)))
      atTop (𝓝 (kFreeZetaRatioExt k s)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h12k_lt1 : (1 : ℝ) / (2 * k) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let ε : ℝ := min ((s.re - 1 / (2 * k)) / 2) ((1 - 1 / (2 * k)) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hθ1 : (1 : ℝ) / (2 * k) + ε < 1 := by
    have : ε ≤ (1 - 1 / (2 * k)) / 2 := min_le_right _ _
    linarith
  have hθs : (1 : ℝ) / (2 * k) + ε < s.re := by
    have : ε ≤ (s.re - 1 / (2 * k)) / 2 := min_le_left _ _
    linarith
  have hζks : s = 1 / (k : ℂ) ∨ riemannZeta ((k : ℂ) * s) ≠ 0 := by
    by_cases hsk : s = 1 / (k : ℂ)
    · exact Or.inl hsk
    · exact Or.inr (riemannZeta_mul_ne_zero_of_powerFreeErrorConjecture hk hC hs hsk)
  exact tendsto_kFreePartialDirichlet_sub_of_isBigO hk hθ1
    (Nat.powerFreeErrorConjecture_iff.mp hC ε hε) hθs hs1 hζks

/-- Specialization of Eq. (49) under `Nat.PowerFreeErrorConjecture k` away from $s = 1/k$:
the limit equals `kFreeZetaRatio k s`. -/
theorem tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture_of_ne_inv {k : ℕ}
    (hk : 2 ≤ k) (hC : Nat.PowerFreeErrorConjecture k) {s : ℂ} (hs : (1 : ℝ) / (2 * k) < s.re)
    (hs1 : s ≠ 1) (hsk : s ≠ 1 / (k : ℂ)) :
    Tendsto
      (fun x : ℝ ↦ kFreePartialDirichlet k s x -
        (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)))
      atTop (𝓝 (kFreeZetaRatio k s)) := by
  rw [← kFreeZetaRatioExt_of_ne_inv hsk]
  exact tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture hk hC hs hs1

/-- Specialization of Eq. (49) under `Nat.PowerFreeErrorConjecture k` at the removable zero
$s = 1/k$: the limit is $0$. -/
theorem tendsto_kFreePartialDirichlet_sub_inv_of_powerFreeErrorConjecture {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) :
    Tendsto
      (fun x : ℝ ↦ kFreePartialDirichlet k (1 / (k : ℂ)) x -
        (x : ℂ) ^ (1 - 1 / (k : ℂ)) / (riemannZeta (k : ℂ) * (1 - 1 / (k : ℂ))))
      atTop (𝓝 0) := by
  have hre : (1 : ℝ) / (2 * k) < ((1 : ℂ) / (k : ℂ)).re := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have hkpos : (0 : ℝ) < k := by positivity
    rw [div_lt_div_iff₀ (by positivity) hkpos]
    linarith
  simpa only [kFreeZetaRatioExt_inv] using
    tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture hk hC hre (inv_natCast_ne_one' hk)

/-! ### Converse and exact equivalence with `Nat.PowerFreeErrorConjecture k` -/

/-- Converse to Eq. (49) on the real axis: if for some $\sigma \in (0, 1)$ the regularized
partial sum converges as $x \to \infty$, then $f_k(x) = O(x^\sigma)$. -/
theorem isBigO_powerFreeError_of_tendsto_kFreePartialDirichlet_real {k : ℕ} (hk : 2 ≤ k)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {L : ℂ}
    (hlim : Tendsto
      (fun x : ℝ ↦ kFreePartialDirichlet k (σ : ℂ) x -
        (x : ℂ) ^ (1 - (σ : ℂ)) / (riemannZeta (k : ℂ) * (1 - (σ : ℂ))))
      atTop (𝓝 L)) :
    Nat.powerFreeError k =O[atTop] fun x : ℝ ↦ x ^ σ := by
  let α : ℝ := (riemannZeta (k : ℂ)).re
  have hα_pos : 0 < α := zero_lt_one.trans (Nat.riemannZeta_natCast_re_gt_one hk)
  let c : ℕ → ℝ := fun n ↦ (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ σ
  let A : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n
  let E : ℝ → ℝ := fun x ↦ A x - x ^ (1 - σ) / (α * (1 - σ))
  have hE_eq : ∀ x : ℝ, 1 ≤ x →
      E x = (kFreePartialDirichlet k (σ : ℂ) x -
        (x : ℂ) ^ (1 - (σ : ℂ)) / (riemannZeta (k : ℂ) * (1 - (σ : ℂ)))).re := by
    intro x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    rw [kFreePartialDirichlet_def, Complex.sub_re, Complex.re_sum]
    have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.powerFreeInd k n : ℂ) / (n : ℂ) ^ (σ : ℂ)).re = A x := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hn0, ← Complex.ofReal_div, Complex.ofReal_re]
    have hmain : ((x : ℂ) ^ (1 - (σ : ℂ)) / (riemannZeta (k : ℂ) * (1 - (σ : ℂ)))).re =
        x ^ (1 - σ) / (α * (1 - σ)) := by
      rw [Nat.riemannZeta_natCast_eq_ofReal_re hk, show (1 - (σ : ℂ)) = ((1 - σ : ℝ) : ℂ) by simp,
        ← Complex.ofReal_cpow hxpos.le, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hsum, hmain]
  have hE_lim : Tendsto E atTop (𝓝 L.re) := by
    refine ((Complex.continuous_re.continuousAt.tendsto).comp hlim).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (hE_eq x hx).symm
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hE_lim.eventually (Metric.ball_mem_nhds L.re zero_lt_one))
  let x₀ : ℝ := max 1 R
  let M : ℝ := max (|L.re| + 1) (x₀ + x₀ ^ (1 - σ) / (α * (1 - σ)))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hE_bound : ∀ t : ℝ, 1 ≤ t → |E t| ≤ M := fun t ht ↦ by
    rcases le_or_gt x₀ t with hge | hlt
    · have hb := hR t ((le_max_right 1 R).trans hge)
      rw [Real.dist_eq] at hb
      have htri : |E t| ≤ |E t - L.re| + |L.re| := by
        simpa [sub_add_cancel] using abs_add_le (E t - L.re) L.re
      exact (by linarith : |E t| ≤ |L.re| + 1).trans (le_max_left _ _)
    · have htpos : 0 < t := zero_lt_one.trans_le ht
      have hA_nn : 0 ≤ A t := Finset.sum_nonneg fun n _ ↦ by positivity
      have hA_le : A t ≤ x₀ := by
        calc A t ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                have hnum : (ArithmeticFunction.powerFreeInd k n : ℝ) ≤ 1 := by
                  exact_mod_cast ArithmeticFunction.powerFreeInd_le_one k n
                have hden : (1 : ℝ) ≤ (n : ℝ) ^ σ := Real.one_le_rpow hn1 hσ0.le
                exact (div_le_one (by positivity)).mpr (hnum.trans hden)
          _ = (⌊t⌋₊ : ℝ) := by simp
          _ ≤ t := Nat.floor_le htpos.le
          _ ≤ x₀ := hlt.le
      have hpow_le : t ^ (1 - σ) ≤ x₀ ^ (1 - σ) :=
        Real.rpow_le_rpow htpos.le hlt.le (by linarith)
      have hdiv_nn : 0 ≤ t ^ (1 - σ) / (α * (1 - σ)) := by
        have : 0 < α * (1 - σ) := mul_pos hα_pos (sub_pos.mpr hσ1)
        positivity
      have hdiv_le : t ^ (1 - σ) / (α * (1 - σ)) ≤ x₀ ^ (1 - σ) / (α * (1 - σ)) :=
        div_le_div_of_nonneg_right hpow_le (mul_pos hα_pos (sub_pos.mpr hσ1)).le
      have habs : |E t| ≤ A t + t ^ (1 - σ) / (α * (1 - σ)) := by
        calc |E t| ≤ |A t| + |t ^ (1 - σ) / (α * (1 - σ))| := abs_sub _ _
          _ = A t + t ^ (1 - σ) / (α * (1 - σ)) := by
              rw [abs_of_nonneg hA_nn, abs_of_nonneg hdiv_nn]
      exact (by linarith : |E t| ≤ x₀ + x₀ ^ (1 - σ) / (α * (1 - σ))).trans (le_max_right _ _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨σ / (α * (1 - σ)) + 2 * M, eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hc0 : c 0 = 0 := by simp [c]
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun y : ℝ ↦ y ^ σ) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht.1).ne')).differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc (1 : ℝ) x,
      deriv (fun y : ℝ ↦ y ^ σ) t = σ * t ^ (σ - 1) := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht.1).ne')).deriv
  have hf_int : IntegrableOn (deriv (fun y : ℝ ↦ y ^ σ)) (Set.Icc (1 : ℝ) x) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ σ * t ^ (σ - 1)) (Set.Icc (1 : ℝ) x) := by
      refine continuousOn_const.mul fun t ht ↦ ?_
      exact (Real.continuousAt_rpow_const t (σ - 1)
        (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    exact hcont.integrableOn_Icc.congr_fun (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x hf_diff hf_int
  have hsum_c : ∀ y : ℝ, ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n = A y := by
    intro y
    have hIcc : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, zero_add]
  have hlhs_Q : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, ((n : ℝ) ^ σ) * c n = (Nat.kFreeCount k x : ℝ) := by
    rw [Nat.cast_kFreeCount_eq_sum_powerFreeInd]
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    dsimp only [c]
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos σ).ne']
  rw [hlhs_Q, hsum_c x] at habel
  have hE_int : IntervalIntegrable (fun t : ℝ ↦ σ * t ^ (σ - 1) * E t) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    have hA_meas : Measurable A := by
      have : A = (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, c n) ∘ fun t : ℝ ↦ ⌊t⌋₊ := by
        ext t; rfl
      rw [this]
      exact measurable_from_top.comp Nat.measurable_floor
    have hE_meas : Measurable E :=
      hA_meas.sub ((measurable_id.pow_const (1 - σ)).div_const _)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ σ * t ^ (σ - 1) * E t)
        (volume.restrict (Set.Ioc 1 x)) :=
      ((measurable_const.mul (measurable_id.pow_const (σ - 1))).mul hE_meas).aestronglyMeasurable
    refine (integrableOn_const (C := σ * max 1 (x ^ (σ - 1)) * M)
      (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 < t := ht.1
    have htpos : 0 < t := zero_lt_one.trans ht1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hσ0,
      abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    have hpow_le : t ^ (σ - 1) ≤ max 1 (x ^ (σ - 1)) :=
      (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)).trans (le_max_left _ _)
    have hE_le : |E t| ≤ M := hE_bound t ht1.le
    calc σ * t ^ (σ - 1) * |E t|
        ≤ σ * max 1 (x ^ (σ - 1)) * |E t| := by gcongr
      _ ≤ σ * max 1 (x ^ (σ - 1)) * M := by gcongr
  have hint_split : ∫ t in Set.Ioc (1 : ℝ) x, deriv (fun y : ℝ ↦ y ^ σ) t *
        ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n =
      σ / (α * (1 - σ)) * (x - 1) + ∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t := by
    have hEq : Set.EqOn
        (fun t : ℝ ↦ deriv (fun y : ℝ ↦ y ^ σ) t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)
        (fun t : ℝ ↦ σ / (α * (1 - σ)) + σ * t ^ (σ - 1) * E t) (Set.Ioc 1 x) := by
      intro t ht
      dsimp only
      have htpos : 0 < t := zero_lt_one.trans ht.1
      rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), hsum_c t]
      have hA_eq : A t = t ^ (1 - σ) / (α * (1 - σ)) + E t := by dsimp only [E]; ring
      have hpow : t ^ (σ - 1) * t ^ (1 - σ) = 1 := by
        rw [← Real.rpow_add htpos, show σ - 1 + (1 - σ) = 0 by ring, Real.rpow_zero]
      rw [hA_eq, mul_add]
      congr 1
      calc σ * t ^ (σ - 1) * (t ^ (1 - σ) / (α * (1 - σ)))
          = σ / (α * (1 - σ)) * (t ^ (σ - 1) * t ^ (1 - σ)) := by ring
        _ = σ / (α * (1 - σ)) := by rw [hpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hEq, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_add intervalIntegrable_const hE_int,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hfk_eq : Nat.powerFreeError k x =
      σ / (α * (1 - σ)) + x ^ σ * E x - ∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t := by
    rw [Nat.powerFreeError_def, habel, hint_split]
    have hA_eq : A x = x ^ (1 - σ) / (α * (1 - σ)) + E x := by dsimp only [E]; ring
    have hpow : x ^ σ * x ^ (1 - σ) = x := by
      rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]
    rw [hA_eq, mul_add]
    have hmul : x ^ σ * (x ^ (1 - σ) / (α * (1 - σ))) = x / (α * (1 - σ)) := by
      rw [← mul_div_assoc, hpow]
    rw [hmul]
    have h1σ : 1 - σ ≠ 0 := (sub_pos.mpr hσ1).ne'
    change x / (α * (1 - σ)) + x ^ σ * E x -
        (σ / (α * (1 - σ)) * (x - 1) + ∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t) - x / α = _
    field_simp [hα_pos.ne', h1σ]
    ring
  have hint_bound : |∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t| ≤ M * x ^ σ := by
    have hrhs_int : IntervalIntegrable (fun t : ℝ ↦ M * (σ * t ^ (σ - 1))) volume 1 x := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
        (continuousOn_const.mul fun t ht ↦ ?_))
      rw [Set.uIcc_of_le hx] at ht
      exact (Real.continuousAt_rpow_const t (σ - 1)
        (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    have hle1 : |∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t| ≤
        ∫ t in (1 : ℝ)..x, M * (σ * t ^ (σ - 1)) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hx (Eventually.of_forall fun t ht ↦ ?_)
        hrhs_int
      have htpos : 0 < t := zero_lt_one.trans ht.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hσ0,
        abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      calc σ * t ^ (σ - 1) * |E t|
          ≤ σ * t ^ (σ - 1) * M :=
            mul_le_mul_of_nonneg_left (hE_bound t ht.1.le) (by positivity)
        _ = M * (σ * t ^ (σ - 1)) := by ring
    have heval : ∫ t in (1 : ℝ)..x, M * (σ * t ^ (σ - 1)) = M * (x ^ σ - 1) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hF : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun y : ℝ ↦ y ^ σ) (σ * t ^ (σ - 1)) t := by
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        exact Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht.1).ne')
      have hci : IntervalIntegrable (fun t : ℝ ↦ σ * t ^ (σ - 1)) volume 1 x := by
        refine ContinuousOn.intervalIntegrable (continuousOn_const.mul fun t ht ↦ ?_)
        rw [Set.uIcc_of_le hx] at ht
        exact (Real.continuousAt_rpow_const t (σ - 1)
          (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci, Real.one_rpow]
    have : M * (x ^ σ - 1) ≤ M * x ^ σ := by nlinarith
    exact (hle1.trans_eq heval).trans this
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le σ), hfk_eq]
  have h1le : 1 ≤ x ^ σ := Real.one_le_rpow hx hσ0.le
  have hconst_nn : 0 ≤ σ / (α * (1 - σ)) := by
    have : 0 < α * (1 - σ) := mul_pos hα_pos (sub_pos.mpr hσ1)
    positivity
  calc |σ / (α * (1 - σ)) + x ^ σ * E x - ∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t|
      ≤ |σ / (α * (1 - σ)) + x ^ σ * E x| + |∫ t in (1 : ℝ)..x, σ * t ^ (σ - 1) * E t| :=
        abs_sub _ _
    _ ≤ |σ / (α * (1 - σ))| + |x ^ σ * E x| + M * x ^ σ := by
        linarith [abs_add_le (σ / (α * (1 - σ))) (x ^ σ * E x)]
    _ = σ / (α * (1 - σ)) + x ^ σ * |E x| + M * x ^ σ := by
        rw [abs_of_nonneg hconst_nn, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxpos σ)]
    _ ≤ σ / (α * (1 - σ)) * x ^ σ + x ^ σ * M + M * x ^ σ := by
        have h1 : σ / (α * (1 - σ)) ≤ σ / (α * (1 - σ)) * x ^ σ :=
          le_mul_of_one_le_right hconst_nn h1le
        have h2 : x ^ σ * |E x| ≤ x ^ σ * M :=
          mul_le_mul_of_nonneg_left (hE_bound x hx) (Real.rpow_nonneg hxpos.le σ)
        linarith
    _ = (σ / (α * (1 - σ)) + 2 * M) * x ^ σ := by ring

/-- Exact equivalence between `Nat.PowerFreeErrorConjecture k` and convergence of Eq. (49)
to `kFreeZetaRatioExt k s` throughout the half-plane $\Re(s) > 1/(2k)$ ($s \ne 1$). -/
theorem powerFreeErrorConjecture_iff_tendsto_kFreePartialDirichlet {k : ℕ} (hk : 2 ≤ k) :
    Nat.PowerFreeErrorConjecture k ↔
      ∀ s : ℂ, (1 : ℝ) / (2 * k) < s.re → s ≠ 1 →
        Tendsto
          (fun x : ℝ ↦ kFreePartialDirichlet k s x -
            (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)))
          atTop (𝓝 (kFreeZetaRatioExt k s)) := by
  constructor
  · intro hC s hs hs1
    exact tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture hk hC hs hs1
  · intro hlim
    rw [Nat.powerFreeErrorConjecture_iff]
    intro ε hε
    by_cases hlt1 : (1 : ℝ) / (2 * k) + ε < 1
    · set σ : ℝ := (1 : ℝ) / (2 * k) + ε
      have hσ0 : 0 < σ := by positivity
      have hσ_gt : (1 : ℝ) / (2 * k) < (σ : ℂ).re := by
        rw [Complex.ofReal_re]; dsimp only [σ]; linarith
      have hσ_ne1 : (σ : ℂ) ≠ 1 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        linarith
      exact isBigO_powerFreeError_of_tendsto_kFreePartialDirichlet_real hk hσ0 hlt1
        (hlim (σ : ℂ) hσ_gt hσ_ne1)
    · push Not at hlt1
      have hbase := Nat.isBigO_powerFreeError hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h1k_le : (1 : ℝ) / k ≤ (1 : ℝ) / (2 * k) + ε := by
        have h1 : (1 : ℝ) / k ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      refine hbase.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
      exact Real.rpow_le_rpow_of_exponent_le hx h1k_le

/-! ### Section 3, Eq. (50): Euler–Maclaurin limit for $\zeta(s)$ -/

/-- Section 3, Eq. (50): unconditional Euler–Maclaurin limit for $\zeta(s)$ on $\Re(s) > 0$,
$s \ne 1$:
$\zeta(s) = \lim_{x \to \infty} \bigl(\sum_{n \le x} n^{-s} - \frac{x^{1-s}}{1-s}\bigr)$. -/
theorem tendsto_riemannZeta_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ) ^ s) -
        (x : ℂ) ^ (1 - s) / (1 - s))
      atTop (𝓝 (riemannZeta s)) := by
  have hfloor_top : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hrhs_zero : Tendsto
      (fun x : ℝ ↦ (1 + ‖s‖ / s.re) * (⌊x⌋₊ : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs).comp hfloor_top).const_mul (1 + ‖s‖ / s.re)
  have hdiff_zero : Tendsto
      (fun x : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ) ^ s) -
        (x : ℂ) ^ (1 - s) / (1 - s)) - riemannZeta s)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrhs_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
    have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr hN
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
    have hEM := RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral hN hs hs1
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ) ^ s := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.cpow_neg, one_div]
    rw [hsum_eq] at hEM
    have hdiv_neg : (⌊x⌋₊ : ℂ) ^ (1 - s) / (s - 1) = -((⌊x⌋₊ : ℂ) ^ (1 - s) / (1 - s)) := by
      have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      have hs1'' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hs1', hs1'']
      ring
    have hsplit : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ) ^ s) -
          (x : ℂ) ^ (1 - s) / (1 - s)) - riemannZeta s =
        -(((x : ℂ) ^ (1 - s) - (⌊x⌋₊ : ℂ) ^ (1 - s)) / (1 - s)) +
          s * ∫ t in Set.Ioi (⌊x⌋₊ : ℝ),
            ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [hEM, hdiv_neg]
      ring
    rw [hsplit]
    have hpiece1 : ‖-(((x : ℂ) ^ (1 - s) - (⌊x⌋₊ : ℂ) ^ (1 - s)) / (1 - s))‖ ≤
        (⌊x⌋₊ : ℝ) ^ (-s.re) := by
      rw [norm_neg]
      have hftc := integral_Icc_cpow_neg hs1 hNpos hNx
      rw [Complex.ofReal_natCast] at hftc
      rw [← hftc]
      have hbd : ∀ t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x, ‖(t : ℂ) ^ (-s)‖ ≤ (⌊x⌋₊ : ℝ) ^ (-s.re) := by
        intro t ht
        rw [Set.uIoc_of_le hNx] at ht
        have htpos : 0 < t := hNpos.trans ht.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.neg_re]
        exact Real.rpow_le_rpow_of_nonpos hNpos ht.1.le (neg_nonpos.mpr hs.le)
      have hlen : |x - (⌊x⌋₊ : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hNx)]
        linarith [Nat.lt_floor_add_one x]
      calc ‖∫ t in (⌊x⌋₊ : ℝ)..x, (t : ℂ) ^ (-s)‖
          ≤ (⌊x⌋₊ : ℝ) ^ (-s.re) * |x - (⌊x⌋₊ : ℝ)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ (⌊x⌋₊ : ℝ) ^ (-s.re) * 1 :=
            mul_le_mul_of_nonneg_left hlen (Real.rpow_nonneg hNpos.le _)
        _ = (⌊x⌋₊ : ℝ) ^ (-s.re) := mul_one _
    have hpiece2 : ‖s * ∫ t in Set.Ioi (⌊x⌋₊ : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        ‖s‖ / s.re * (⌊x⌋₊ : ℝ) ^ (-s.re) := by
      rw [norm_mul]
      have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (⌊x⌋₊ : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioi (⌊x⌋₊ : ℝ))) := by
        have hm1 : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
        refine hm1.aestronglyMeasurable.mul
          (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi)
        exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
          (Or.inr (hNpos.trans ht).ne')).continuousWithinAt
      have hpoint : ∀ t ∈ Set.Ioi (⌊x⌋₊ : ℝ),
          ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-(s.re + 1)) := by
        intro t ht
        have htpos : 0 < t := hNpos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le htpos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.neg_re, Complex.add_re,
          Complex.one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg htpos.le _)
          (by linarith [Nat.lt_floor_add_one t])
      have hint : IntegrableOn
          (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (Set.Ioi (⌊x⌋₊ : ℝ)) :=
        hdom.mono' hmeas (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpoint t ht)
      have hle_int : ‖∫ t in Set.Ioi (⌊x⌋₊ : ℝ),
            ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
          (⌊x⌋₊ : ℝ) ^ (-s.re) / s.re := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (setIntegral_mono_on hint.norm hdom measurableSet_Ioi hpoint).trans_eq ?_
        rw [integral_Ioi_rpow_of_lt (by linarith) hNpos]
        rw [show -(s.re + 1) + 1 = -s.re by ring]
        ring
      calc ‖s‖ * ‖∫ t in Set.Ioi (⌊x⌋₊ : ℝ),
            ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
          ≤ ‖s‖ * ((⌊x⌋₊ : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul_of_nonneg_left hle_int (norm_nonneg s)
        _ = ‖s‖ / s.re * (⌊x⌋₊ : ℝ) ^ (-s.re) := by ring
    calc ‖-(((x : ℂ) ^ (1 - s) - (⌊x⌋₊ : ℂ) ^ (1 - s)) / (1 - s)) +
            s * ∫ t in Set.Ioi (⌊x⌋₊ : ℝ),
              ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖-(((x : ℂ) ^ (1 - s) - (⌊x⌋₊ : ℂ) ^ (1 - s)) / (1 - s))‖ +
            ‖s * ∫ t in Set.Ioi (⌊x⌋₊ : ℝ),
              ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := norm_add_le _ _
      _ ≤ (⌊x⌋₊ : ℝ) ^ (-s.re) + ‖s‖ / s.re * (⌊x⌋₊ : ℝ) ^ (-s.re) :=
          add_le_add hpiece1 hpiece2
      _ = (1 + ‖s‖ / s.re) * (⌊x⌋₊ : ℝ) ^ (-s.re) := by ring
  simpa using hdiff_zero.add (tendsto_const_nhds (x := riemannZeta s))

end Papers.arxiv_2603_22775
